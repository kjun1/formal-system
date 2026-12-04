import FormalSystem.Behavior.Category
import FormalSystem.Structure.Pushout
import Mathlib.CategoryTheory.Opposites

set_option warningAsError true

namespace Holarchy

open CategoryTheory CategoryTheory.Limits

/-- Static structural identities and behavioral states remain distinct.
    Vertex observations relate the two without assuming that a state
    is an individual or that a structural edge is a transition. -/
structure ObservedSystem (A V : Type) where
  graph : IdentifiedGraph
  behavior : TransitionObject A
  observe : graph.Vertex → behavior.carrier → V

namespace ObservedSystem

variable {A V : Type}

/-- A structural extension has a contravariant behavioral restriction.
    Every observation of the smaller structure agrees after restriction.
    The map need not be an embedding or reflect transitions. -/
structure Hom (X Y : ObservedSystem A V) where
  structureMap : X.graph ⟶ Y.graph
  restriction : Y.behavior ⟶ X.behavior
  preserves : ∀ v s, X.observe v (restriction.state s) =
    Y.observe (structureMap.vertex v) s

namespace Hom

variable {X Y Z W : ObservedSystem A V}

theorem ext_maps {f g : Hom X Y}
    (hg : f.structureMap = g.structureMap)
    (hb : f.restriction = g.restriction) : f = g := by
  cases f
  cases g
  cases hg
  cases hb
  rfl

def identity (X : ObservedSystem A V) : Hom X X where
  structureMap := 𝟙 X.graph
  restriction := 𝟙 X.behavior
  preserves := fun _ _ => rfl

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  structureMap := f.structureMap ≫ g.structureMap
  restriction := g.restriction ≫ f.restriction
  preserves v s :=
    (f.preserves v (g.restriction.state s)).trans
      (g.preserves (f.structureMap.vertex v) s)

theorem identity_comp (f : Hom X Y) : (identity X).compose f = f := by
  apply ext_maps
  · exact Category.id_comp _
  · exact Category.comp_id _

theorem comp_identity (f : Hom X Y) : f.compose (identity Y) = f := by
  apply ext_maps
  · exact Category.comp_id _
  · exact Category.id_comp _

theorem comp_assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    (f.compose g).compose h = f.compose (g.compose h) := by
  apply ext_maps
  · exact Category.assoc _ _ _
  · exact (Category.assoc _ _ _).symm

theorem restricts_invariant (f : Hom X Y)
    {p : X.behavior.carrier → Prop} (inv : X.behavior.model.Invariant p) :
    Y.behavior.model.Invariant (fun s => p (f.restriction.state s)) :=
  fun _ hs => inv _ (f.restriction.map_reachable hs)

theorem acyclic_of_target (f : Hom X Y) (h : Y.graph.Acyclic) :
    X.graph.Acyclic :=
  f.structureMap.acyclic_of_target h

end Hom

instance : Category.{0} (ObservedSystem A V) where
  Hom := ObservedSystem.Hom
  id := Hom.identity
  comp := Hom.compose
  id_comp := Hom.identity_comp
  comp_id := Hom.comp_identity
  assoc := Hom.comp_assoc

def graphFunctor (A V : Type) : ObservedSystem A V ⥤ IdentifiedGraph where
  obj X := X.graph
  map f := f.structureMap
  map_id _ := rfl
  map_comp _ _ := rfl

def behaviorFunctor (A V : Type) :
    ObservedSystem A V ⥤ (TransitionObject A)ᵒᵖ where
  obj X := Opposite.op X.behavior
  map f := f.restriction.op
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C L R : ObservedSystem A V}

/-- Glue structural identities covariantly and synchronize behavioral
    states contravariantly over the entire specified common state.
    The observation descends because both component observations
    agree on each identified vertex at every compatible state. -/
def pushoutObject (f : C ⟶ L) (g : C ⟶ R) : ObservedSystem A V where
  graph := IdentifiedGraph.glue f.structureMap g.structureMap
  behavior := TransitionObject.pullbackObject f.restriction g.restriction
  observe v s :=
    CarrierGluing.descend f.structureMap.vertex g.structureMap.vertex
      (fun l => L.observe l s.val.1) (fun r => R.observe r s.val.2)
      (fun c =>
        (f.preserves c s.val.1).symm.trans
          ((congrArg (C.observe c) s.property).trans (g.preserves c s.val.2))) v

def includeLeft (f : C ⟶ L) (g : C ⟶ R) : L ⟶ pushoutObject f g where
  structureMap := IdentifiedGraph.inLeft f.structureMap g.structureMap
  restriction := TransitionObject.leftProjection f.restriction g.restriction
  preserves := fun _ _ => rfl

def includeRight (f : C ⟶ L) (g : C ⟶ R) : R ⟶ pushoutObject f g where
  structureMap := IdentifiedGraph.inRight f.structureMap g.structureMap
  restriction := TransitionObject.rightProjection f.restriction g.restriction
  preserves := fun _ _ => rfl

theorem span_commutes (f : C ⟶ L) (g : C ⟶ R) :
    f ≫ includeLeft f g = g ≫ includeRight f g := by
  apply Hom.ext_maps
  · exact IdentifiedGraph.span_commutes f.structureMap g.structureMap
  · exact TransitionObject.pullback_commutes f.restriction g.restriction

def pushoutCocone (f : C ⟶ L) (g : C ⟶ R) : PushoutCocone f g :=
  PushoutCocone.mk (includeLeft f g) (includeRight f g) (span_commutes f g)

def graphCocone (f : C ⟶ L) (g : C ⟶ R) (c : PushoutCocone f g) :
    PushoutCocone f.structureMap g.structureMap :=
  PushoutCocone.mk c.inl.structureMap c.inr.structureMap
    (congrArg (fun h : C ⟶ c.pt => h.structureMap) c.condition)

def behaviorCone (f : C ⟶ L) (g : C ⟶ R) (c : PushoutCocone f g) :
    PullbackCone f.restriction g.restriction :=
  PullbackCone.mk c.inl.restriction c.inr.restriction
    (congrArg (fun h : C ⟶ c.pt => h.restriction) c.condition)

def pushoutDescend (f : C ⟶ L) (g : C ⟶ R) (c : PushoutCocone f g) :
    pushoutObject f g ⟶ c.pt where
  structureMap :=
    IdentifiedGraph.descendGraph f.structureMap g.structureMap (graphCocone f g c)
  restriction :=
    TransitionObject.pullbackLift f.restriction g.restriction (behaviorCone f g c)
  preserves := by
    intro v s
    refine Quot.inductionOn v ?_
    intro x
    cases x with
    | inl l => exact c.inl.preserves l s
    | inr r => exact c.inr.preserves r s

/-- Universal property in the coupled category, not just separate
    universal properties on the graph and state carriers. -/
def pushoutIsColimit (f : C ⟶ L) (g : C ⟶ R) :
    IsColimit (pushoutCocone f g) := by
  unfold pushoutCocone
  refine PushoutCocone.IsColimit.mk (span_commutes f g) (pushoutDescend f g) ?_ ?_ ?_
  · intro c
    apply Hom.ext_maps
    · apply IdentifiedGraph.Hom.ext_maps <;> rfl
    · apply TransitionObject.Hom.ext_state
      rfl
  · intro c
    apply Hom.ext_maps
    · apply IdentifiedGraph.Hom.ext_maps <;> rfl
    · apply TransitionObject.Hom.ext_state
      rfl
  · intro c h hl hr
    apply Hom.ext_maps
    · apply IdentifiedGraph.Hom.ext_maps
      · exact CarrierGluing.descend_unique f.structureMap.vertex g.structureMap.vertex
          c.inl.structureMap.vertex c.inr.structureMap.vertex
          (fun x => congrArg (fun k : C ⟶ c.pt => k.structureMap.vertex x) c.condition)
          h.structureMap.vertex
          (fun x => congrArg (fun k : L ⟶ c.pt => k.structureMap.vertex x) hl)
          (fun x => congrArg (fun k : R ⟶ c.pt => k.structureMap.vertex x) hr)
      · exact CarrierGluing.descend_unique f.structureMap.edge g.structureMap.edge
          c.inl.structureMap.edge c.inr.structureMap.edge
          (fun x => congrArg (fun k : C ⟶ c.pt => k.structureMap.edge x) c.condition)
          h.structureMap.edge
          (fun x => congrArg (fun k : L ⟶ c.pt => k.structureMap.edge x) hl)
          (fun x => congrArg (fun k : R ⟶ c.pt => k.structureMap.edge x) hr)
    · apply TransitionObject.Hom.ext_state
      funext s
      apply Subtype.ext
      exact Prod.ext
        (congrArg (fun k : L ⟶ c.pt => k.restriction.state s) hl)
        (congrArg (fun k : R ⟶ c.pt => k.restriction.state s) hr)

-- Structural validity is an additional obligation, not an automatic
-- consequence of behavioral synchronization.
theorem pushout_acyclic_of_rank (f : C ⟶ L) (g : C ⟶ R)
    (p : L.graph.Vertex → Nat) (q : R.graph.Vertex → Nat)
    (compat : ∀ v, p (f.structureMap.vertex v) = q (g.structureMap.vertex v))
    (hl : ∀ e, p (L.graph.source e) < p (L.graph.target e))
    (hr : ∀ e, q (R.graph.source e) < q (R.graph.target e)) :
    (pushoutObject f g).graph.Acyclic :=
  IdentifiedGraph.glue_acyclic_of_rank f.structureMap g.structureMap p q compat hl hr

theorem pushout_invariants (f : C ⟶ L) (g : C ⟶ R)
    {p : L.behavior.carrier → Prop} {q : R.behavior.carrier → Prop}
    (hl : L.behavior.model.Invariant p) (hr : R.behavior.model.Invariant q) :
    (pushoutObject f g).behavior.model.Invariant
      (fun s => p s.val.1 ∧ q s.val.2) :=
  fun s hs =>
    ⟨(includeLeft f g).restricts_invariant hl s hs,
      (includeRight f g).restricts_invariant hr s hs⟩

theorem pushout_trace_refines (f : C ⟶ L) (g : C ⟶ R) :
    (pushoutObject f g).behavior.model.TraceRefines L.behavior.model ∧
      (pushoutObject f g).behavior.model.TraceRefines R.behavior.model :=
  ⟨(includeLeft f g).restriction.trace_refines,
    (includeRight f g).restriction.trace_refines⟩

/-- A permissive interface for compatibility of vertex observations.
    It is not a claim that every change of the shared observation is
    physically realizable by a common component. -/
def observationInterface (A V : Type) (G : IdentifiedGraph) : ObservedSystem A V where
  graph := G
  behavior :=
    { carrier := G.Vertex → V
      model := ⟨fun _ => True,fun _ _ _ => True⟩ }
  observe v x := x v

def restrictObservations {A V : Type} {G : IdentifiedGraph}
    {X : ObservedSystem A V} (f : G ⟶ X.graph) :
    observationInterface A V G ⟶ X where
  structureMap := f
  restriction :=
    { state := fun s v => X.observe (f.vertex v) s
      mapInitial := fun _ _ => trivial
      mapStep := fun _ _ _ _ => trivial }
  preserves := fun _ _ => rfl

end ObservedSystem
end Holarchy
