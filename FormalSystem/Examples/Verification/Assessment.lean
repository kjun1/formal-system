import FormalSystem.Verification.Assessment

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

end AssessmentExamples
end Holarchy
