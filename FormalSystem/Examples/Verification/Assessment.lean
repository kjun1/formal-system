import FormalSystem.Verification.Assessment
import FormalSystem.Verification.Dependency
import FormalSystem.Examples.Design.Allocation
import FormalSystem.Verification.Evidence
import FormalSystem.Verification.Validation

set_option warningAsError true

namespace Holarchy
namespace AssessmentExamples

-- A missing reading is not a failing measurement.
def check : Assessment Bool (Option Bool) Bool where
  observation := ⟨fun s o => o = none ∨ o = some s⟩
  measure := fun o => o
  accepts := fun b => b

theorem check_pass_sound : check.PassSound (fun s => s = true) := by
  intro s o v ho hm hv
  change o = none ∨ o = some s at ho
  change o = some v at hm
  change v = true at hv
  rcases ho with he | he
  · rw [he] at hm
    cases hm
  · rw [he] at hm
    exact (Option.some.inj hm).trans hv

theorem check_fail_sound : check.FailSound (fun s => s = true) := by
  intro s o v ho hm hv hp
  change o = none ∨ o = some s at ho
  change o = some v at hm
  change v = false at hv
  rcases ho with he | he
  · rw [he] at hm
    cases hm
  · rw [he] at hm
    have bad : true = false := hp.symm.trans ((Option.some.inj hm).trans hv)
    cases bad

theorem readings_distinguished :
    check.evaluate (some true) = .passed ∧
    check.evaluate (some false) = .failed ∧
    check.evaluate none = .unknown :=
  ⟨rfl,rfl,rfl⟩

-- CE-31: accepting a record and linking it to a claim does not make it true.
def unsoundEvidence : EvidenceModel Unit Unit Bool where
  accepted := fun _ => True
  applicable := fun _ _ => True
  supports := fun _ _ => True
  truth := fun _ s => s = true

theorem acceptance_not_truth :
    unsoundEvidence.Warranted () false ∧ ¬ unsoundEvidence.truth () false := by
  constructor
  · exact ⟨(),trivial,trivial,trivial⟩
  · intro h
    change false = true at h
    cases h

def obligation : VerificationObligation Bool where
  premise := fun _ => True
  promise := fun s => s = false

-- CE-32: passing a sample does not verify all applicable models.
theorem sample_not_verification :
    obligation.TestsPass (fun s => s = false) ∧ ¬ obligation.Verified := by
  constructor
  · intro _ hs _
    exact hs
  · intro h
    have bad : true = false := h true trivial trivial
    cases bad

-- Conditional truth alone does not establish applicability or discharge.
example (v : VerificationObligation Bool) :
    (v.Verified ↔ ∀ m, v.premise m → v.promise m) ∧
      (v.Applicable ↔ ∃ m, v.premise m) ∧
      (∀ m, v.DischargedAt m ↔ v.premise m ∧ v.promise m) := by
  constructor
  · exact ⟨fun h m hm => h m trivial hm,fun h m _ hm => h m hm⟩
  constructor
  · exact ⟨fun ⟨m,_,hm⟩ => ⟨m,hm⟩,fun ⟨m,hm⟩ => ⟨m,trivial,hm⟩⟩
  · intro m
    rfl

theorem vacuous_verification_not_discharge :
    let v : VerificationObligation Unit :=
      { premise := fun _ => False, promise := fun _ => False }
    v.Verified ∧ ¬ v.Applicable ∧ ¬ v.DischargedAt () := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ h
    exact False.elim h
  · rintro ⟨_,_,h⟩
    exact h
  · intro h
    exact h.1

-- Nontrivial abstract-test example: checking one representative per
-- first-field value suffices when the property depends only on that field.
def firstTrue : VerificationObligation (Bool × Bool) where
  premise := fun s => s.1 = true
  promise := fun s => s.1 = true

theorem abstract_test_verification : firstTrue.Verified := by
  apply firstTrue.verified_of_abstract_tests Prod.fst
    (sample := fun s => s.2 = false)
  · intro _ _ h
    exact h
  · intro s hs
    exact ⟨(s.1,false),rfl,hs,rfl⟩
  · intro s t he hs
    change s.1 = t.1 at he
    change s.1 = true at hs
    exact he.symm.trans hs

theorem adequate_design :
    Validation.FormallyAdequate DesignExamples.requirements (fun _ => True)
      (fun _ => True) DesignExamples.goal := by
  constructor
  · exact DesignExamples.requirements_sufficient
  · exact ⟨(true,true),trivial,
      DesignExamples.design_conforms (true,true) rfl⟩

-- CE-33: the model may satisfy its own goal while the target does not.
theorem model_goal_not_actual_goal :
    (fun _ : Bool => True) false ∧ ¬ (fun b : Bool => b = true) false := by
  constructor
  · trivial
  · intro h
    cases h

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

end AssessmentExamples
end Holarchy
