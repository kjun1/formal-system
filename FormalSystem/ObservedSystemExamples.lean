import FormalSystem.ObservedSystem
import FormalSystem.BehaviorCategoryExamples
import FormalSystem.StructuralPushoutExamples

set_option warningAsError true

namespace Holarchy
namespace ObservedSystemExamples

open CategoryTheory CategoryTheory.Limits ObservedSystem

def commonGraph : IdentifiedGraph :=
  ⟨Unit,Empty,Empty.elim,Empty.elim⟩

def common : ObservedSystem Unit Bool where
  graph := commonGraph
  behavior := BehaviorCategoryExamples.common
  observe _ s := s

def leftSystem : ObservedSystem Unit Bool where
  graph := StructuralPushoutExamples.oneEdge false
  behavior := BehaviorCategoryExamples.leftModel
  observe v s := if v then s.1 else decide (0 < s.2)

def rightSystem : ObservedSystem Unit Bool where
  graph := StructuralPushoutExamples.oneEdge false
  behavior := BehaviorCategoryExamples.rightModel
  observe v s := if v then s.1 else s.2

def leftMap : common ⟶ leftSystem where
  structureMap :=
    { vertex := fun _ => true
      edge := Empty.elim
      mapSource e := nomatch e
      mapTarget e := nomatch e }
  restriction := BehaviorCategoryExamples.leftMap
  preserves := fun _ _ => rfl

def rightMap : common ⟶ rightSystem where
  structureMap :=
    { vertex := fun _ => true
      edge := Empty.elim
      mapSource e := nomatch e
      mapTarget e := nomatch e }
  restriction := BehaviorCategoryExamples.rightMap
  preserves := fun _ _ => rfl

def joint : ObservedSystem Unit Bool := pushoutObject leftMap rightMap

def start : joint.behavior.carrier := BehaviorCategoryExamples.start
def finish : joint.behavior.carrier := BehaviorCategoryExamples.finish

theorem joint_trace : joint.behavior.model.FiniteTrace [()] :=
  BehaviorCategoryExamples.joint_trace

theorem valid_joint : joint.graph.Acyclic := by
  apply pushout_acyclic_of_rank leftMap rightMap
    (fun v : Bool => if v then 1 else 0) (fun v : Bool => if v then 1 else 0)
  · intro _
    rfl
  · intro _
    change (0 : Nat) < 1
    decide
  · intro _
    change (0 : Nat) < 1
    decide

theorem common_vertex :
    (includeLeft leftMap rightMap).structureMap.vertex true =
      (includeRight leftMap rightMap).structureMap.vertex true :=
  CarrierGluing.agree leftMap.structureMap.vertex rightMap.structureMap.vertex ()

theorem shared_observation (s : joint.behavior.carrier) :
    joint.observe ((includeLeft leftMap rightMap).structureMap.vertex true) s =
      joint.observe ((includeRight leftMap rightMap).structureMap.vertex true) s := by
  rw [common_vertex]

theorem local_observations :
    joint.observe ((includeLeft leftMap rightMap).structureMap.vertex false) start = false ∧
      joint.observe ((includeLeft leftMap rightMap).structureMap.vertex false) finish = true ∧
      joint.observe ((includeRight leftMap rightMap).structureMap.vertex false) finish = true :=
  ⟨rfl,rfl,rfl⟩

def jointColimit : IsColimit (pushoutCocone leftMap rightMap) :=
  pushoutIsColimit leftMap rightMap

end ObservedSystemExamples
end Holarchy
