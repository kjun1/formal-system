import FormalSystem.Verification.Dependency

set_option warningAsError true

namespace Holarchy
namespace VerificationDependencyExamples

open VerificationDependency

def dep (x y : Nat) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

def oldState (_ : Nat) : Nat := 0
def changedInput (d : Nat) : Nat := if d = 2 then 1 else 0
def changedUnrelated (d : Nat) : Nat := if d = 3 then 1 else 0

theorem indirect_impact : Affected dep (Changed oldState changedInput) 0 := by
  refine ⟨2, Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single (Or.inl ⟨rfl,rfl⟩)) (Or.inr ⟨rfl,rfl⟩), ?_⟩
  change (0 : Nat) ≠ 1
  decide

theorem footprint_bound {d : Nat} (h : Footprint dep 0 d) : d ≤ 2 := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with he | hp
  · subst d
    decide
  · have bound : ∀ a b, Relation.TransGen dep a b → b ≤ 2 := by
      intro a b path
      induction path using Relation.TransGen.trans_induction_on with
      | base he =>
        change (_ = 0 ∧ _ = 1) ∨ (_ = 1 ∧ _ = 2) at he
        omega
      | ih _ _ _ ih2 => exact ih2
    exact bound 0 d hp

theorem unrelated_unaffected :
    ¬ Affected dep (Changed oldState changedUnrelated) 0 := by
  intro h
  obtain ⟨d,hf,hc⟩ := h
  have hb := footprint_bound hf
  have hn : d ≠ 3 := by omega
  apply hc
  simp [oldState,changedUnrelated,hn]

def claim (s : Nat → Nat) : Prop := s 2 = 0

theorem claim_local : LocalClaim dep 0 claim := by
  intro old next agree h
  have hf : Footprint dep 0 2 :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (Or.inl ⟨rfl,rfl⟩)) (Or.inr ⟨rfl,rfl⟩)
  exact (agree 2 hf).symm.trans h

theorem reuse_unrelated_change : claim changedUnrelated :=
  reuse_if_unaffected dep 0 claim_local unrelated_unaffected rfl

def emptyDep (_ _ : Nat) : Prop := False

theorem no_empty_path {a b : Nat} (p : Relation.TransGen emptyDep a b) : False := by
  induction p using Relation.TransGen.trans_induction_on with
  | base h => exact h
  | ih _ _ ih1 _ => exact ih1

-- CE-34: unchanged recorded dependencies cannot justify reuse when the
-- dependency footprint omits data on which the claim actually depends.
theorem incomplete_dependency_not_safe :
    ¬ Affected emptyDep (Changed oldState changedInput) 0 ∧
      claim oldState ∧ ¬ claim changedInput := by
  constructor
  · intro h
    obtain ⟨d,hf,hc⟩ := h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hf with eq | p
    · subst d
      exact hc rfl
    · exact no_empty_path p
  · constructor
    · rfl
    · intro h
      change (1 : Nat) = 0 at h
      omega

theorem incomplete_dependency_not_local :
    ¬ LocalClaim emptyDep 0 claim := by
  intro h
  exact incomplete_dependency_not_safe.2.2
    (reuse_if_unaffected emptyDep 0 h incomplete_dependency_not_safe.1
      incomplete_dependency_not_safe.2.1)

end VerificationDependencyExamples
end Holarchy
