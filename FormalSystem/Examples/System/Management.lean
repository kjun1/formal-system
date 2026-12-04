import FormalSystem.System.Management
import FormalSystem.Examples.Representation.Codec
import FormalSystem.History.Replay

set_option warningAsError true

namespace Holarchy
namespace ManagementExamples

-- Versions 0 -> 1, 0 -> 2, and 1,2 -> 3. Two distinct branches have
-- identical content. Valid and recorded time are separate metadata.
def catalog : VersionCatalog Nat Unit Nat Nat Nat where
  identifier := fun v => v
  owner := fun _ => ()
  content := fun v => if v = 0 then 0 else if v = 3 then 9 else 5
  validTime := fun v => v
  recordedTime := fun v => v + 10
  parent := fun a b => (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨
    (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3)

theorem catalog_well_formed : catalog.WellFormed :=
  ⟨fun _ _ h => h, fun _ _ _ => rfl⟩

theorem catalog_lineage_valid : catalog.LineageValid := by
  apply catalog.ranked_lineage (fun v => v)
  intro a b h
  change (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨
    (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) at h
  omega

theorem branch_and_merge :
    catalog.parent 0 1 ∧ catalog.parent 0 2 ∧
    catalog.parent 1 3 ∧ catalog.parent 2 3 := by
  exact ⟨Or.inl ⟨rfl,rfl⟩, Or.inr (Or.inl ⟨rfl,rfl⟩),
    Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩

-- Different IDs can represent the same content.
theorem content_does_not_identify_version :
    catalog.SameContent 1 2 ∧ catalog.identifier 1 ≠ catalog.identifier 2 := by
  constructor
  · rfl
  · change (1 : Nat) ≠ 2
    decide

theorem selected_contents_reconstruct :
    RepresentationExamples.guardedDelta.historyCodec.decode
      (RepresentationExamples.guardedDelta.historyCodec.encode
        (catalog.selectedHistory 0 [1,3])) = some (0,[5,9]) := by
  exact catalog.selected_history_roundtrip RepresentationExamples.guardedDelta
    RepresentationExamples.guarded_correct 0 [1,3]

def noVersionRevision : RevisionLog Unit Nat Unit Nat where
  target := fun _ => ()
  before := fun _ => 5
  after := fun _ => 9
  input := fun _ v => v = 1
  produced := fun _ _ => False

theorem revision_without_new_version :
    noVersionRevision.Compatible catalog ∧
    noVersionRevision.before () ≠ noVersionRevision.after () ∧
    ¬ ∃ v, noVersionRevision.produced () v := by
  constructor
  · constructor
    · intro e v h
      change v = 1 at h
      subst v
      cases e
      exact ⟨rfl,rfl⟩
    · intro _ _ h
      exact False.elim h
  · constructor
    · change (5 : Nat) ≠ 9
      decide
    · intro h
      obtain ⟨_,hn⟩ := h
      exact hn

def coincident : Provenance Unit Bool where
  used := fun _ _ => True
  generated := fun _ _ => True
  contributes := fun _ _ _ => False

theorem participation_not_derivation :
    coincident.used () false ∧ coincident.generated () true ∧
    ¬ coincident.direct false true := by
  refine ⟨trivial,trivial,?_⟩
  intro h
  obtain ⟨_,_,_,hn⟩ := h
  exact hn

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
