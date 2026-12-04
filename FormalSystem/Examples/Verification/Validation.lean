import FormalSystem.Verification.Validation
import FormalSystem.Examples.Design.Allocation

set_option warningAsError true

namespace Holarchy
namespace ValidationExamples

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

end ValidationExamples
end Holarchy
