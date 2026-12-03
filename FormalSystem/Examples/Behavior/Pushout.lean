import FormalSystem.Behavior.Pushout

set_option warningAsError true

namespace Holarchy
namespace BehaviorPushoutExamples

open CategoryTheory CategoryTheory.Limits TransitionObject CarrierGluing

def common : TransitionObject Bool where
  carrier := Unit
  model := ⟨fun _ => False,fun _ _ _ => False⟩

def leftModel : TransitionObject Bool where
  carrier := Bool
  model :=
    { initial := fun s => s = false
      step := fun s a t => s = false ∧ a = false ∧ t = true }

def rightModel : TransitionObject Bool where
  carrier := Bool
  model :=
    { initial := fun s => s = true
      step := fun s a t => s = false ∧ a = true ∧ t = true }

def leftMap : common ⟶ leftModel where
  state := fun _ => true
  mapInitial := fun _ h => False.elim h
  mapStep := fun _ _ _ h => False.elim h

def rightMap : common ⟶ rightModel where
  state := fun _ => false
  mapInitial := fun _ h => False.elim h
  mapStep := fun _ _ _ h => False.elim h

def joint : TransitionObject Bool := pushoutObject leftMap rightMap

def start : joint.carrier := (pushoutLeft leftMap rightMap).state false
def middle : joint.carrier := (pushoutLeft leftMap rightMap).state true
def finish : joint.carrier := (pushoutRight leftMap rightMap).state true

theorem middle_shared : middle = (pushoutRight leftMap rightMap).state false :=
  agree leftMap.state rightMap.state ()

theorem start_initial : joint.model.initial start :=
  (pushoutLeft leftMap rightMap).mapInitial false rfl

theorem first_step : joint.model.step start false middle :=
  (pushoutLeft leftMap rightMap).mapStep false false true ⟨rfl,rfl,rfl⟩

theorem second_step : joint.model.step middle true finish := by
  rw [middle_shared]
  exact (pushoutRight leftMap rightMap).mapStep false true true ⟨rfl,rfl,rfl⟩

theorem joint_trace : joint.model.FiniteTrace [false,true] :=
  ⟨start,finish,start_initial,LTS.Runs.cons first_step
    (LTS.Runs.cons second_step (LTS.Runs.nil finish))⟩

theorem left_no_joint_trace : ¬ leftModel.model.FiniteTrace [false,true] := by
  rintro ⟨_,_,_,hr⟩
  cases hr with
  | cons _ tail =>
    cases tail with
    | cons hs _ =>
      have bad : true = false := hs.2.1
      cases bad

theorem right_no_joint_trace : ¬ rightModel.model.FiniteTrace [false,true] := by
  rintro ⟨_,_,_,hr⟩
  cases hr with
  | cons hs _ =>
    have bad : false = true := hs.2.1
    cases bad

-- The language of a state gluing can strictly exceed the union of
-- local languages because execution can continue through the overlap.
theorem new_joint_trace :
    joint.model.FiniteTrace [false,true] ∧
      ¬ (leftModel.model.FiniteTrace [false,true] ∨
        rightModel.model.FiniteTrace [false,true]) := by
  refine ⟨joint_trace,?_⟩
  intro h
  rcases h with hl | hr
  · exact left_no_joint_trace hl
  · exact right_no_joint_trace hr

-- The shared state is locally unreachable on the right, but becomes
-- reachable via the left component after gluing.
theorem right_middle_unreachable : ¬ rightModel.model.Reachable false := by
  rintro ⟨s,w,hi,hr⟩
  have htrue : s = true := hi
  subst s
  cases hr with
  | cons hs _ =>
    have bad : true = false := hs.1
    cases bad

theorem gluing_adds_reachability :
    joint.model.Reachable ((pushoutRight leftMap rightMap).state false) ∧
      ¬ rightModel.model.Reachable false := by
  constructor
  · rw [← middle_shared]
    exact LTS.reachable_step (LTS.reachable_initial start_initial) first_step
  · exact right_middle_unreachable

def jointColimit : IsColimit (pushoutCocone leftMap rightMap) :=
  pushoutIsColimit leftMap rightMap

end BehaviorPushoutExamples
end Holarchy
