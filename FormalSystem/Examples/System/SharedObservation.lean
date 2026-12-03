import FormalSystem.System.SharedObservation
import FormalSystem.Examples.System.Shared

set_option warningAsError true

namespace Holarchy
namespace SharedRecursiveExamples

open CategoryTheory CategoryTheory.Limits CertifiedSystem
open RecursiveExamples SemanticExamples

def exportObserved (_ : assembly.overlap.glued.Vertex) (b : Bool) : Bool := b

theorem export_all_observations (v : assembly.overlap.glued.Vertex)
    (x : assembly.PublicState) :
    assembly.publicJoint.observe v x = exportObserved v (abstractBit x) := by
  refine Quot.inductionOn v ?_
  intro u
  cases u with
  | inl _ => rfl
  | inr _ =>
    change x.val.2 = x.val.1
    exact (congrFun x.property ()).symm

-- Reuse the existing composed certified system, including the
-- structural overlap, exact public abstraction and checked contract.
def reexportedView : VertexView composed Bool :=
  assembly.rootedView abstractBit readContract composed.certified
    exportObserved export_all_observations id

theorem reexport_left (v : Bool) (x : composed.InnerState) :
    reexportedView.inner (overlap.leftChild.vertex v) x = view.inner v x.val.1 :=
  rfl

theorem reexport_right (v : Bool) (x : composed.InnerState) :
    reexportedView.inner (overlap.rightChild.vertex v) x = view.inner v x.val.2 :=
  rfl

theorem reexport_root (x : composed.InnerState) :
    reexportedView.inner composed.topology.root x = composed.project x :=
  rfl

theorem reexport_shared (x : composed.InnerState) :
    reexportedView.inner (overlap.leftChild.vertex false) x =
      reexportedView.inner (overlap.rightChild.vertex false) x := by
  rw [shared_child_identity]

def concreteJointLimit :
    IsColimit (ObservedSystem.pushoutCocone assembly.concreteLeft assembly.concreteRight) :=
  assembly.concreteIsColimit

theorem joint_concrete_trace :
    assembly.concreteJoint.behavior.model.FiniteTrace [true] :=
  concrete_run

-- The rooted assembly can be used again through the same observed
-- system interface as either child.
def recursiveObservedProjection :
    reexportedView.publicObserved ⟶ reexportedView.concreteObserved :=
  reexportedView.abstraction

theorem recursive_public_contract :
    composed.contract.Conforms reexportedView.concreteObserved.behavior.model.FiniteTrace :=
  composed.concrete_conforms

end SharedRecursiveExamples
end Holarchy
