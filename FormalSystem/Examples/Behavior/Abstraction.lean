import FormalSystem.Behavior.Abstraction

set_option warningAsError true

namespace Holarchy
namespace AbstractionExamples

open LTS

-- State images retain the original initial and step witnesses.
example {S A U : Type} (b : LTS S A) (f : S → U)
    (u v : U) (a : A) :
    ((stateImage b f).initial u ↔ ∃ s, b.initial s ∧ f s = u) ∧
      ((stateImage b f).step u a v ↔
        ∃ s t, b.step s a t ∧ f s = u ∧ f t = v) :=
  ⟨Iff.rfl, Iff.rfl⟩

-- Two concrete states share one abstract state; the transition is
-- available only at the noninitial representative.
def blocked : LTS Bool Unit where
  initial := fun b => b = false
  step := fun s _ t => s = true ∧ t = true

def forget (_ : Bool) : Unit := ()

theorem image_has_step : (stateImage blocked forget).FiniteTrace [()] := by
  refine ⟨(),(),⟨false,rfl,rfl⟩,?_⟩
  exact Runs.cons (t := ()) ⟨true,true,⟨rfl,rfl⟩,rfl,rfl⟩ (Runs.nil ())

theorem blocked_has_no_step : ¬ blocked.FiniteTrace [()] := by
  intro h
  obtain ⟨s,t,hi,hr⟩ := h
  cases hr with
  | cons hs _ =>
    have h0 : s = false := hi
    have h1 : s = true := hs.1
    have bad : false = true := h0.symm.trans h1
    cases bad

theorem spurious_trace : (stateImage blocked forget).FiniteTrace [()] ∧
    ¬ blocked.FiniteTrace [()] :=
  ⟨image_has_step,blocked_has_no_step⟩

theorem step_does_not_lift : ¬ StepLifts blocked forget := by
  intro h
  obtain ⟨t,hs,_⟩ := h false () () ⟨true,true,⟨rfl,rfl⟩,rfl,rfl⟩
  have bad : false = true := hs.1
  cases bad

end AbstractionExamples
end Holarchy
