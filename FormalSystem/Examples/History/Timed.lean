import FormalSystem.History.Timed
import FormalSystem.Core.Edits
import FormalSystem.Examples.Core.Basic
import FormalSystem.System.Dynamic.Binding

set_option warningAsError true

namespace Holarchy
namespace IntegrationExamples

-- Both individuals persist. A single Part-of Relationship is dissolved.
def temporalModel : Model where
  Individual := Bool
  Relationship := Unit
  Time := Nat
  Identifier := Sum Bool Unit
  Kind := Unit
  Classification := Unit
  Attribute := Unit
  Value := fun _ => Unit
  id := fun x => x
  le := Nat.le
  existsAt := fun x t => match x with
    | .inl _ => True
    | .inr _ => t = 0
  kind := fun _ => ()
  arity := fun _ => 2
  partKind := ()
  endpoints := fun _ t => some [(false,t),(true,t)]
  classified := fun _ _ _ => False
  attrValue := fun _ _ _ => none

theorem temporal_well_formed : temporalModel.WellFormed := by
  constructor
  · intro x y h
    exact h
  · intro t
    exact Nat.le_refl t
  · intro t u h k
    exact Nat.le_antisymm h k
  · intro t u v h k
    exact Nat.le_trans h k
  · intro _ t _
    exact ⟨[(false,t),(true,t)],rfl⟩
  · intro _
    change 0 < (2 : Nat)
    decide
  · intro _ t es _ he
    change some [(false,t),(true,t)] = some es at he
    have eq := Option.some.inj he
    rw [← eq]
    rfl
  · intro _ _ es _ _ e _
    change True
    trivial
  · rfl
  · intro _ t _ _
    exact ⟨false,true,rfl⟩

theorem temporal_part_iff (t : Nat) (a b : Bool) :
    temporalModel.part t a b ↔ t = 0 ∧ a = false ∧ b = true := by
  constructor
  · intro h
    obtain ⟨q,ha,_,he⟩ := h
    change t = 0 at ha
    change some [(false,t),(true,t)] = some [(a,t),(b,t)] at he
    have ab : a = false ∧ b = true := by
      cases a <;> cases b <;> simp_all
    exact ⟨ha,ab⟩
  · intro h
    obtain ⟨ht,rfl,rfl⟩ := h
    exact ⟨(),ht,rfl,rfl⟩

theorem temporal_valid : temporalModel.HolarchyValid := by
  refine ⟨temporal_well_formed,?_⟩
  intro t i _ hp
  have h : Relation.TransGen (CoreBasicExamples.exampleModel.part ()) i i :=
    Relation.TransGen.mono (fun a b e => (CoreBasicExamples.example_part () a b).mpr
      ((temporal_part_iff t a b).mp e).2) hp
  exact (CoreBasicExamples.exampleModel.holarchy_strict_order CoreBasicExamples.example_valid ()).1 i h

theorem detach_at : temporalModel.PartEditAt (0 : Nat) (1 : Nat) (.detach false true) := by
  refine ⟨?_ , ?_, ?_⟩
  · change (0 : Nat) ≤ 1
    decide
  · change ¬ (1 : Nat) ≤ 0
    decide
  · intro a b
    constructor
    · intro h
      have bad := (temporal_part_iff 1 a b).mp h
      omega
    · intro h
      exact False.elim (h.2 ((temporal_part_iff 0 a b).mp h.1).2)

def system : DynamicSystem Bool (fun _ => Unit) Unit Unit where
  initial := fun g _ => g = true
  normal := fun _ _ _ _ => True
  structural := fun g _ h => g = true ∧ h = false
  transfer := fun _ _ _ _ _ => True

def stateAt (t : Nat) : DynamicState Bool (fun _ => Unit) :=
  ⟨decide (t = 0),()⟩

def binding : StructureBinding temporalModel Bool where
  active := fun _ _ => True
  part := fun g a b => g = true ∧ a = false ∧ b = true

theorem binding_matches (t : Nat) : binding.Matches (stateAt t).1 t := by
  constructor
  · intro _
    exact Iff.rfl
  · intro a b
    change (decide (t = 0) = true ∧ a = false ∧ b = true) ↔
      temporalModel.part t a b
    rw [temporal_part_iff]
    simp

def recorded : List ((Sum Unit Unit) × temporalModel.Time) := [(.inr (), (1 : Nat))]

theorem observed_run :
    TimedRun temporalModel system.toLTS stateAt (0 : Nat) recorded (1 : Nat) := by
  change TimedRun temporalModel system.toLTS stateAt (0 : Nat)
    [(.inr (), (1 : Nat))] (1 : Nat)
  refine TimedRun.cons ?_ ?_ ?_ ?_
  · change (0 : Nat) ≤ 1
    decide
  · change ¬ (1 : Nat) ≤ 0
    decide
  · exact ⟨⟨rfl,rfl⟩,trivial⟩
  · exact TimedRun.nil (m := temporalModel) (b := system.toLTS) (stateAt := stateAt) (1 : Nat)

theorem recorded_trace : system.toLTS.FiniteTrace [Sum.inr ()] :=
  observed_run.initial_trace rfl

theorem detached_child_still_exists :
    temporalModel.individualExists false (1 : Nat) ∧
      ¬ temporalModel.part (1 : Nat) false true := by
  constructor
  · trivial
  · intro h
    have bad := (temporal_part_iff 1 false true).mp h
    omega

-- A normal step cannot implement the recorded change under this binding.
theorem detach_requires_reconfiguration :
    ¬ system.toLTS.step (stateAt 0) (.inl ()) (stateAt 1) := by
  intro h
  have unchanged := binding.normal_step_preserves_slice system
    (binding_matches 0) (binding_matches 1) h
  have oldPart : temporalModel.part (0 : Nat) false true :=
    (temporal_part_iff 0 false true).mpr ⟨rfl,rfl,rfl⟩
  exact detached_child_still_exists.2 ((unchanged.2 false true).mp oldPart)

end IntegrationExamples
end Holarchy
