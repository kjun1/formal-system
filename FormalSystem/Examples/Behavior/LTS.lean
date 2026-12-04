import FormalSystem.Behavior.LTS

set_option warningAsError true

namespace Holarchy
namespace LTSExamples

def idleModel : LTS Unit Bool where
  initial := fun _ => True
  step := fun _ _ _ => False

def enabledModel : LTS Unit Bool where
  initial := fun _ => True
  step := fun _ a _ => a = true

-- CE-02: the same observed empty trace is compatible with distinct behaviors.
theorem observed_trace_does_not_determine_behavior :
    idleModel.FiniteTrace [] ∧ enabledModel.FiniteTrace [] ∧
    enabledModel.FiniteTrace [true] ∧ ¬ idleModel.FiniteTrace [true] := by
  refine ⟨⟨(), (), trivial, LTS.Runs.nil ()⟩,
    ⟨(), (), trivial, LTS.Runs.nil ()⟩, ?_, ?_⟩
  · exact ⟨(), (), trivial, LTS.Runs.cons rfl (LTS.Runs.nil ())⟩
  · intro h
    obtain ⟨i, t, _, hr⟩ := h
    cases hr with
    | cons hs _ => exact hs

end LTSExamples
end Holarchy
