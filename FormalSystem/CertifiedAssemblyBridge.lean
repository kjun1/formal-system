import FormalSystem.ObservedSystem
import FormalSystem.SharedRecursiveSystem

set_option warningAsError true

namespace Holarchy

open CategoryTheory CategoryTheory.Limits

namespace ObservedSystem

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

namespace CertifiedSystem
namespace VertexView

variable {A V : Type} {s : CertifiedSystem A}

def concreteObserved (view : VertexView s V) : ObservedSystem A V :=
  ⟨s.topology.graph,⟨s.InnerState,s.inner⟩,view.inner⟩

def publicObserved (view : VertexView s V) : ObservedSystem A V :=
  ⟨s.topology.graph,⟨s.OuterState,s.outer⟩,view.outer⟩

/-- A certified projection is the behavioral restriction of an observed
    morphism precisely with the supplied observation-preservation witness. -/
def abstraction (view : VertexView s V) :
    view.publicObserved ⟶ view.concreteObserved where
  structureMap := 𝟙 s.topology.graph
  restriction := TransitionObject.Hom.ofSimulation
    (X := view.concreteObserved.behavior) (Y := view.publicObserved.behavior)
    s.project s.sound
  preserves v x := (view.preserves v x).symm

end VertexView

namespace SharedAssembly

variable {A V : Type} {L R : CertifiedSystem A}

def commonObserved (o : SharedAssembly L R V) : ObservedSystem A V :=
  ObservedSystem.observationInterface A V o.overlap.common

def concreteLeft (o : SharedAssembly L R V) :
    o.commonObserved ⟶ o.leftView.concreteObserved :=
  ObservedSystem.restrictObservations o.overlap.left

def concreteRight (o : SharedAssembly L R V) :
    o.commonObserved ⟶ o.rightView.concreteObserved :=
  ObservedSystem.restrictObservations o.overlap.right

def publicLeft (o : SharedAssembly L R V) :
    o.commonObserved ⟶ o.leftView.publicObserved :=
  ObservedSystem.restrictObservations o.overlap.left

def publicRight (o : SharedAssembly L R V) :
    o.commonObserved ⟶ o.rightView.publicObserved :=
  ObservedSystem.restrictObservations o.overlap.right

def concreteJoint (o : SharedAssembly L R V) : ObservedSystem A V :=
  ObservedSystem.pushoutObject o.concreteLeft o.concreteRight

def publicJoint (o : SharedAssembly L R V) : ObservedSystem A V :=
  ObservedSystem.pushoutObject o.publicLeft o.publicRight

-- These are the existing assembly carriers and transition relations,
-- not alternative implementations of the shared product.
theorem concrete_behavior (o : SharedAssembly L R V) :
    o.concreteJoint.behavior =
      (⟨o.ConcreteState,o.concrete (fun _ => True)⟩ : TransitionObject A) :=
  rfl

theorem public_behavior (o : SharedAssembly L R V) :
    o.publicJoint.behavior =
      (⟨o.PublicState,o.publicProduct (fun _ => True)⟩ : TransitionObject A) :=
  rfl

theorem concrete_graph (o : SharedAssembly L R V) :
    o.concreteJoint.graph = o.overlap.glued :=
  rfl

theorem public_graph (o : SharedAssembly L R V) :
    o.publicJoint.graph = o.overlap.glued :=
  rfl

def concreteIsColimit (o : SharedAssembly L R V) :
    IsColimit (ObservedSystem.pushoutCocone o.concreteLeft o.concreteRight) :=
  ObservedSystem.pushoutIsColimit o.concreteLeft o.concreteRight

def publicIsColimit (o : SharedAssembly L R V) :
    IsColimit (ObservedSystem.pushoutCocone o.publicLeft o.publicRight) :=
  ObservedSystem.pushoutIsColimit o.publicLeft o.publicRight

theorem concrete_acyclic (o : SharedAssembly L R V) :
    o.concreteJoint.graph.Acyclic :=
  o.overlap.valid

theorem public_acyclic (o : SharedAssembly L R V) :
    o.publicJoint.graph.Acyclic :=
  o.overlap.valid

/-- Component projections induce the same projection as the existing
    SharedAssembly.project, preserving all glued vertex observations. -/
def observedProjection (o : SharedAssembly L R V) :
    o.publicJoint ⟶ o.concreteJoint where
  structureMap := 𝟙 o.publicJoint.graph
  restriction := TransitionObject.Hom.ofSimulation
    (X := o.concreteJoint.behavior) (Y := o.publicJoint.behavior)
    o.project (o.sound (fun _ => True))
  preserves := by
    intro v x
    refine Quot.inductionOn v ?_
    intro z
    cases z with
    | inl l => exact (o.leftView.preserves l x.val.1).symm
    | inr r => exact (o.rightView.preserves r x.val.2).symm

theorem left_abstraction_square (o : SharedAssembly L R V) :
    ObservedSystem.includeLeft o.publicLeft o.publicRight ≫ o.observedProjection =
      o.leftView.abstraction ≫ ObservedSystem.includeLeft o.concreteLeft o.concreteRight := by
  apply ObservedSystem.Hom.ext_maps
  · apply IdentifiedGraph.Hom.ext_maps <;> rfl
  · apply TransitionObject.Hom.ext_state
    rfl

theorem right_abstraction_square (o : SharedAssembly L R V) :
    ObservedSystem.includeRight o.publicLeft o.publicRight ≫ o.observedProjection =
      o.rightView.abstraction ≫ ObservedSystem.includeRight o.concreteLeft o.concreteRight := by
  apply ObservedSystem.Hom.ext_maps
  · apply IdentifiedGraph.Hom.ext_maps <;> rfl
  · apply TransitionObject.Hom.ext_state
    rfl

-- Root attachment is separate from the coupled pushout. The old
-- vertices keep their observations; the new root gets a chosen value.
-- An export through the public abstraction needs the explicit
-- factorization condition for every glued vertex.
def rootedView (o : SharedAssembly L R V) {U : Type}
    (abstract : o.PublicState → U) (whole : Contract (List A))
    (ok : whole.Conforms (LTS.stateImage (o.publicProduct (fun _ => True)) abstract).FiniteTrace)
    (exportValue : o.overlap.glued.Vertex → U → V)
    (keep : ∀ v x, o.publicJoint.observe v x = exportValue v (abstract x))
    (rootValue : U → V) :
    VertexView (o.assemble (fun _ => True) abstract whole ok) V where
  inner v x :=
    match v with
    | none => rootValue (abstract (o.project x))
    | some u => o.concreteJoint.observe u x
  outer v x :=
    match v with
    | none => rootValue x
    | some u => exportValue u x
  preserves := by
    intro v x
    cases v with
    | none => rfl
    | some u =>
      exact (o.observedProjection.preserves u x).symm.trans (keep u (o.project x))

end SharedAssembly
end CertifiedSystem

end Holarchy
