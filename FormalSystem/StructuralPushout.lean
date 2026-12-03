import FormalSystem.ModelCategory
import FormalSystem.History.Versioning
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

set_option warningAsError true

namespace Holarchy

open CategoryTheory CategoryTheory.Limits

-- Directed multigraphs retain edge identity, even for equal endpoints.
-- This is a structural slice, not an encoding of all temporal Core data.
structure IdentifiedGraph where
  Vertex : Type
  Edge : Type
  source : Edge → Vertex
  target : Edge → Vertex

namespace IdentifiedGraph

structure Hom (X Y : IdentifiedGraph) where
  vertex : X.Vertex → Y.Vertex
  edge : X.Edge → Y.Edge
  mapSource : ∀ e, Y.source (edge e) = vertex (X.source e)
  mapTarget : ∀ e, Y.target (edge e) = vertex (X.target e)

namespace Hom

variable {X Y Z W : IdentifiedGraph}

theorem ext_maps {f g : Hom X Y} (hv : f.vertex = g.vertex)
    (he : f.edge = g.edge) : f = g := by
  cases f
  cases g
  cases hv
  cases he
  rfl

def identity (X : IdentifiedGraph) : Hom X X where
  vertex := id
  edge := id
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  vertex := fun x => g.vertex (f.vertex x)
  edge := fun e => g.edge (f.edge e)
  mapSource := fun e => (g.mapSource (f.edge e)).trans (congrArg g.vertex (f.mapSource e))
  mapTarget := fun e => (g.mapTarget (f.edge e)).trans (congrArg g.vertex (f.mapTarget e))

theorem identity_comp (f : Hom X Y) : (identity X).compose f = f := by
  apply ext_maps <;> rfl

theorem comp_identity (f : Hom X Y) : f.compose (identity Y) = f := by
  apply ext_maps <;> rfl

theorem comp_assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    (f.compose g).compose h = f.compose (g.compose h) := by
  apply ext_maps <;> rfl

end Hom

instance : Category.{0} IdentifiedGraph where
  Hom := IdentifiedGraph.Hom
  id := Hom.identity
  comp := Hom.compose
  id_comp := Hom.identity_comp
  comp_id := Hom.comp_identity
  assoc := Hom.comp_assoc

def adj (G : IdentifiedGraph) (a b : G.Vertex) : Prop :=
  ∃ e, G.source e = a ∧ G.target e = b

def Acyclic (G : IdentifiedGraph) : Prop :=
  ∀ v, ¬ Path G.adj v v

theorem rank_acyclic (G : IdentifiedGraph) (rank : G.Vertex → Nat)
    (strict : ∀ e, rank (G.source e) < rank (G.target e)) : G.Acyclic := by
  apply ranked_acyclic rank
  intro a b h
  obtain ⟨e,ha,hb⟩ := h
  rw [← ha, ← hb]
  exact strict e

namespace Hom

variable {X Y : IdentifiedGraph}

theorem map_adj (f : Hom X Y) {a b : X.Vertex} (h : X.adj a b) :
    Y.adj (f.vertex a) (f.vertex b) := by
  obtain ⟨e,ha,hb⟩ := h
  exact ⟨f.edge e,(f.mapSource e).trans (congrArg f.vertex ha),
    (f.mapTarget e).trans (congrArg f.vertex hb)⟩

theorem map_path (f : Hom X Y) {a b : X.Vertex} (h : Path X.adj a b) :
    Path Y.adj (f.vertex a) (f.vertex b) := by
  induction h with
  | edge h => exact Path.edge (f.map_adj h)
  | join _ _ ih1 ih2 => exact Path.join ih1 ih2

theorem acyclic_of_target (f : Hom X Y) (h : Y.Acyclic) : X.Acyclic :=
  fun v p => h (f.vertex v) (f.map_path p)

end Hom

-- Retain the Relationship witness together with its ordered endpoints.
-- The vertex carrier is the registry; only actual Part-of edges occur.
def partSlice (m : Model) (t : m.Time) : IdentifiedGraph where
  Vertex := m.Individual
  Edge := { e : m.Relationship × (m.Individual × m.Individual) //
    m.relationshipExists e.1 t ∧ m.kind e.1 = m.partKind ∧
      m.endpoints e.1 t = some [(e.2.1,t),(e.2.2,t)] }
  source e := e.val.2.1
  target e := e.val.2.2

theorem partSlice_adj (m : Model) (t : m.Time) (a b : m.Individual) :
    (partSlice m t).adj a b ↔ m.part t a b := by
  constructor
  · intro h
    obtain ⟨e,ha,hb⟩ := h
    change e.val.2.1 = a at ha
    change e.val.2.2 = b at hb
    refine ⟨e.val.1,e.property.1,e.property.2.1,?_⟩
    exact e.property.2.2.trans (by rw [ha,hb])
  · intro h
    obtain ⟨q,hq,hk,he⟩ := h
    exact ⟨⟨(q,a,b),hq,hk,he⟩,rfl,rfl⟩

theorem partSlice_acyclic (m : Model) (valid : m.HolarchyValid) (t : m.Time) :
    (partSlice m t).Acyclic := by
  intro a h
  exact (holarchy_strict_order m valid t).1 a
    (path_mono (fun x y hxy => (partSlice_adj m t x y).mp hxy) h)

def mapPartSlice {sig : CoreSignature} {X Y : ModelOver sig}
    (f : ModelOver.Hom X Y) (t : X.Time) :
    Hom (partSlice X.toModel t) (partSlice Y.toModel (f.time t)) where
  vertex := f.individual
  edge e :=
    ⟨(f.relationship e.val.1,f.individual e.val.2.1,f.individual e.val.2.2),
      f.mapExists (.inr e.val.1) t e.property.1,
      (f.mapKind e.val.1).trans e.property.2.1,
      f.mapEndpoints e.val.1 t _ e.property.1 e.property.2.2⟩
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

end IdentifiedGraph

namespace CarrierGluing

variable {K L R X : Type}

-- The quotient identifies precisely the pairs specified by the common
-- carrier, modulo the equivalence closure inherent in Quot.
inductive GlueRel (f : K → L) (g : K → R) : Sum L R → Sum L R → Prop where
  | bridge (k : K) : GlueRel f g (.inl (f k)) (.inr (g k))

abbrev Carrier (f : K → L) (g : K → R) := Quot (GlueRel f g)

def left (f : K → L) (g : K → R) (l : L) : Carrier f g :=
  Quot.mk _ (.inl l)

def right (f : K → L) (g : K → R) (r : R) : Carrier f g :=
  Quot.mk _ (.inr r)

theorem agree (f : K → L) (g : K → R) (k : K) :
    left f g (f k) = right f g (g k) :=
  Quot.sound (GlueRel.bridge k)

def descend (f : K → L) (g : K → R) (p : L → X) (q : R → X)
    (agreeMaps : ∀ k, p (f k) = q (g k)) : Carrier f g → X :=
  Quot.lift (Sum.elim p q) (by
    intro a b h
    cases h with
    | bridge k => exact agreeMaps k)

theorem descend_unique (f : K → L) (g : K → R)
    (p : L → X) (q : R → X) (ag : ∀ k, p (f k) = q (g k))
    (h : Carrier f g → X)
    (hl : ∀ l, h (left f g l) = p l)
    (hr : ∀ r, h (right f g r) = q r) :
    h = descend f g p q ag := by
  funext x
  refine Quot.inductionOn x ?_
  intro y
  cases y with
  | inl l => exact hl l
  | inr r => exact hr r

end CarrierGluing

namespace IdentifiedGraph

open CarrierGluing

variable {C L R : IdentifiedGraph}

-- Glue vertex identities and edge identities separately; source and
-- target descend because both span maps preserve incidence.
def gluedSource (f : C ⟶ L) (g : C ⟶ R) :
    Carrier f.edge g.edge → Carrier f.vertex g.vertex :=
  descend f.edge g.edge
    (fun e => left f.vertex g.vertex (L.source e))
    (fun e => right f.vertex g.vertex (R.source e))
    (fun e =>
      (congrArg (left f.vertex g.vertex) (f.mapSource e)).trans
        ((agree f.vertex g.vertex (C.source e)).trans
          (congrArg (right f.vertex g.vertex) (g.mapSource e).symm)))

def gluedTarget (f : C ⟶ L) (g : C ⟶ R) :
    Carrier f.edge g.edge → Carrier f.vertex g.vertex :=
  descend f.edge g.edge
    (fun e => left f.vertex g.vertex (L.target e))
    (fun e => right f.vertex g.vertex (R.target e))
    (fun e =>
      (congrArg (left f.vertex g.vertex) (f.mapTarget e)).trans
        ((agree f.vertex g.vertex (C.target e)).trans
          (congrArg (right f.vertex g.vertex) (g.mapTarget e).symm)))

def glue (f : C ⟶ L) (g : C ⟶ R) : IdentifiedGraph where
  Vertex := Carrier f.vertex g.vertex
  Edge := Carrier f.edge g.edge
  source := gluedSource f g
  target := gluedTarget f g

def inLeft (f : C ⟶ L) (g : C ⟶ R) : L ⟶ glue f g where
  vertex := left f.vertex g.vertex
  edge := left f.edge g.edge
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

def inRight (f : C ⟶ L) (g : C ⟶ R) : R ⟶ glue f g where
  vertex := right f.vertex g.vertex
  edge := right f.edge g.edge
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

theorem span_commutes (f : C ⟶ L) (g : C ⟶ R) :
    f ≫ inLeft f g = g ≫ inRight f g := by
  apply Hom.ext_maps
  · funext v
    exact agree f.vertex g.vertex v
  · funext e
    exact agree f.edge g.edge e

def cocone (f : C ⟶ L) (g : C ⟶ R) : PushoutCocone f g :=
  PushoutCocone.mk (inLeft f g) (inRight f g) (span_commutes f g)

def descendGraph (f : C ⟶ L) (g : C ⟶ R)
    (c : PushoutCocone f g) : glue f g ⟶ c.pt where
  vertex := descend f.vertex g.vertex c.inl.vertex c.inr.vertex
    (fun v => congrArg (fun h : C ⟶ c.pt => h.vertex v) c.condition)
  edge := descend f.edge g.edge c.inl.edge c.inr.edge
    (fun e => congrArg (fun h : C ⟶ c.pt => h.edge e) c.condition)
  mapSource := by
    intro e
    refine Quot.inductionOn e ?_
    intro x
    cases x with
    | inl l => exact c.inl.mapSource l
    | inr r => exact c.inr.mapSource r
  mapTarget := by
    intro e
    refine Quot.inductionOn e ?_
    intro x
    cases x with
    | inl l => exact c.inl.mapTarget l
    | inr r => exact c.inr.mapTarget r

-- Universal property in the category of identified directed multigraphs.
-- It is not a colimit theorem for all of ModelOver.
def glueIsColimit (f : C ⟶ L) (g : C ⟶ R) : IsColimit (cocone f g) := by
  unfold cocone
  refine PushoutCocone.IsColimit.mk (span_commutes f g) (descendGraph f g) ?_ ?_ ?_
  · intro c
    apply Hom.ext_maps <;> rfl
  · intro c
    apply Hom.ext_maps <;> rfl
  · intro c h hl hr
    apply Hom.ext_maps
    · exact descend_unique f.vertex g.vertex c.inl.vertex c.inr.vertex
        (fun v => congrArg (fun k : C ⟶ c.pt => k.vertex v) c.condition) h.vertex
        (fun v => congrArg (fun k : L ⟶ c.pt => k.vertex v) hl)
        (fun v => congrArg (fun k : R ⟶ c.pt => k.vertex v) hr)
    · exact descend_unique f.edge g.edge c.inl.edge c.inr.edge
        (fun e => congrArg (fun k : C ⟶ c.pt => k.edge e) c.condition) h.edge
        (fun e => congrArg (fun k : L ⟶ c.pt => k.edge e) hl)
        (fun e => congrArg (fun k : R ⟶ c.pt => k.edge e) hr)

-- A shared ranking is a sufficient certificate of non-cyclic gluing.
-- Separate rankings need not agree on the overlap.
def gluedRank (f : C ⟶ L) (g : C ⟶ R)
    (p : L.Vertex → Nat) (q : R.Vertex → Nat)
    (compat : ∀ v, p (f.vertex v) = q (g.vertex v)) : (glue f g).Vertex → Nat :=
  descend f.vertex g.vertex p q compat

theorem glue_acyclic_of_rank (f : C ⟶ L) (g : C ⟶ R)
    (p : L.Vertex → Nat) (q : R.Vertex → Nat)
    (compat : ∀ v, p (f.vertex v) = q (g.vertex v))
    (hl : ∀ e, p (L.source e) < p (L.target e))
    (hr : ∀ e, q (R.source e) < q (R.target e)) :
    (glue f g).Acyclic := by
  apply rank_acyclic (glue f g) (gluedRank f g p q compat)
  intro e
  refine Quot.inductionOn e ?_
  intro x
  cases x with
  | inl l => exact hl l
  | inr r => exact hr r

end IdentifiedGraph
end Holarchy
