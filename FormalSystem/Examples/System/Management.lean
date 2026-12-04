import FormalSystem.System.Management

set_option warningAsError true

namespace Holarchy
namespace ManagementExamples

def firstField : ConfigurationView (Bool × Bool) Bool where
  project := Prod.fst
  allowed := fun _ => True

theorem same_configuration_different_state :
    ¬ firstField.Changed (false,false) (false,true) ∧
    (false,false) ≠ (false,true) := by
  constructor
  · intro h
    exact h rfl
  · intro h
    have bad := congrArg Prod.snd h
    cases bad

def impossibleMigration : Migration Nat Nat where
  relates := fun _ _ => False

theorem preservation_not_executability :
    impossibleMigration.Preserves (fun n => n) (fun n => n) ∧
    ¬ impossibleMigration.Enabled 0 := by
  constructor
  · intro _ _ h
    exact False.elim h
  · intro h
    obtain ⟨_,hn⟩ := h
    exact hn

-- Standard relational operations retain the former migration predicates.
example {S T V : Type} (m : Migration S T) (s : S)
    (source : S → V) (target : T → V) :
    (m.Enabled s ↔ ∃ t, m.relates s t) ∧
      (m.Preserves source target ↔
        ∀ s t, m.relates s t → source s = target t) :=
  ⟨Iff.rfl, Iff.rfl⟩

-- Composition must not choose one output of a nondeterministic migration.
theorem composition_preserves_nondeterminism :
    let first : Migration Unit Bool := ⟨fun _ _ => True⟩
    let second : Migration Bool Bool := ⟨fun x y => !x = y⟩
    (first.compose second).relates () false ∧
      (first.compose second).relates () true :=
  ⟨⟨true,trivial,rfl⟩,⟨false,trivial,rfl⟩⟩

-- An empty relation remains empty when composed on either side.
theorem composition_with_empty (other : Migration Nat Nat) (s t : Nat) :
    ¬ (impossibleMigration.compose other).relates s t ∧
      ¬ (other.compose impossibleMigration).relates s t := by
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · rintro ⟨_,_,h⟩
    exact h

def copyLeft : SyncPolicy Nat Nat where
  consistent := fun s => s.1 = s.2
  repair := fun s => some (s.1,s.1)

theorem copy_sound : copyLeft.Sound := by
  intro s t h
  change some (s.1,s.1) = some t at h
  have he := Option.some.inj h
  subst t
  rfl

theorem copy_stable : copyLeft.Stable := by
  intro s hs
  cases s with
  | mk a b =>
    change a = b at hs
    subst b
    rfl

theorem copy_idempotent (s : Nat × Nat) :
    (copyLeft.repair s).bind copyLeft.repair = copyLeft.repair s :=
  copyLeft.repair_idempotent copy_sound copy_stable s

-- Restoring equality is not the same as preserving each replica's data.
theorem consistency_not_both_states_preserved :
    copyLeft.repair (5,9) = some (5,5) ∧
    (5 : Nat) ≠ 9 := by
  constructor
  · rfl
  · decide

end ManagementExamples
end Holarchy
