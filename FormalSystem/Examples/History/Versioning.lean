import FormalSystem.History.Replay
import FormalSystem.Examples.Representation.Codec

set_option warningAsError true

namespace Holarchy
namespace VersioningExamples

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

end VersioningExamples
end Holarchy
