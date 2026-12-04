import FormalSystem.Verification.Evidence

set_option warningAsError true

namespace Holarchy
namespace EvidenceExamples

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

end EvidenceExamples
end Holarchy
