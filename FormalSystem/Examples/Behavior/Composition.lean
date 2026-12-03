import FormalSystem.Behavior.Composition

set_option warningAsError true

namespace Holarchy
namespace ChoiceExample

inductive Action where
  | a | b | c
  deriving DecidableEq

inductive Late where
  | start | ready | done

inductive Early where
  | start | left | right | done

inductive LateStep : Late → Action → Late → Prop where
  | doA : LateStep .start .a .ready
  | doB : LateStep .ready .b .done
  | doC : LateStep .ready .c .done

inductive EarlyStep : Early → Action → Early → Prop where
  | doLeft : EarlyStep .start .a .left
  | doRight : EarlyStep .start .a .right
  | doB : EarlyStep .left .b .done
  | doC : EarlyStep .right .c .done

def late : LTS Late Action where
  initial := fun s => s = .start
  step := LateStep

def early : LTS Early Action where
  initial := fun s => s = .start
  step := EarlyStep

def CommonTrace (w : List Action) : Prop :=
  w = [] ∨ w = [.a] ∨ w = [.a,.b] ∨ w = [.a,.c]

theorem late_trace_cases {w : List Action} (h : late.FiniteTrace w) :
    CommonTrace w := by
  obtain ⟨i, t, hi, run⟩ := h
  change i = Late.start at hi
  subst i
  cases run with
  | nil => exact Or.inl rfl
  | cons hs rest =>
    change LateStep _ _ _ at hs
    cases hs
    cases rest with
    | nil => exact Or.inr (Or.inl rfl)
    | cons hs rest =>
      change LateStep _ _ _ at hs
      cases hs with
      | doB =>
        cases rest with
        | nil => exact Or.inr (Or.inr (Or.inl rfl))
        | cons impossible _ =>
          change LateStep _ _ _ at impossible
          cases impossible
      | doC =>
        cases rest with
        | nil => exact Or.inr (Or.inr (Or.inr rfl))
        | cons impossible _ =>
          change LateStep _ _ _ at impossible
          cases impossible

theorem early_trace_cases {w : List Action} (h : early.FiniteTrace w) :
    CommonTrace w := by
  obtain ⟨i, t, hi, run⟩ := h
  change i = Early.start at hi
  subst i
  cases run with
  | nil => exact Or.inl rfl
  | cons hs rest =>
    change EarlyStep _ _ _ at hs
    cases hs with
    | doLeft =>
      cases rest with
      | nil => exact Or.inr (Or.inl rfl)
      | cons hs rest =>
        change EarlyStep _ _ _ at hs
        cases hs
        cases rest with
        | nil => exact Or.inr (Or.inr (Or.inl rfl))
        | cons impossible _ =>
          change EarlyStep _ _ _ at impossible
          cases impossible
    | doRight =>
      cases rest with
      | nil => exact Or.inr (Or.inl rfl)
      | cons hs rest =>
        change EarlyStep _ _ _ at hs
        cases hs
        cases rest with
        | nil => exact Or.inr (Or.inr (Or.inr rfl))
        | cons impossible _ =>
          change EarlyStep _ _ _ at impossible
          cases impossible

theorem late_trace_of_common {w : List Action} (h : CommonTrace w) :
    late.FiniteTrace w := by
  rcases h with h | h | h | h <;> subst w
  · exact ⟨.start, .start, rfl, LTS.Runs.nil _⟩
  · exact ⟨.start, .ready, rfl, LTS.Runs.cons LateStep.doA (LTS.Runs.nil _)⟩
  · exact ⟨.start, .done, rfl, LTS.Runs.cons LateStep.doA
      (LTS.Runs.cons LateStep.doB (LTS.Runs.nil _))⟩
  · exact ⟨.start, .done, rfl, LTS.Runs.cons LateStep.doA
      (LTS.Runs.cons LateStep.doC (LTS.Runs.nil _))⟩

theorem early_trace_of_common {w : List Action} (h : CommonTrace w) :
    early.FiniteTrace w := by
  rcases h with h | h | h | h <;> subst w
  · exact ⟨.start, .start, rfl, LTS.Runs.nil _⟩
  · exact ⟨.start, .left, rfl, LTS.Runs.cons EarlyStep.doLeft (LTS.Runs.nil _)⟩
  · exact ⟨.start, .done, rfl, LTS.Runs.cons EarlyStep.doLeft
      (LTS.Runs.cons EarlyStep.doB (LTS.Runs.nil _))⟩
  · exact ⟨.start, .done, rfl, LTS.Runs.cons EarlyStep.doRight
      (LTS.Runs.cons EarlyStep.doC (LTS.Runs.nil _))⟩

theorem same_traces (w : List Action) :
    late.FiniteTrace w ↔ early.FiniteTrace w :=
  ⟨fun h => early_trace_of_common (late_trace_cases h),
   fun h => late_trace_of_common (early_trace_cases h)⟩

-- CE-06: same finite traces, but incompatible branching structures.
theorem not_bisimilar : ¬ late.Bisimilar early := by
  intro h
  obtain ⟨R, hr⟩ := h
  obtain ⟨t, ht, hstart⟩ := hr.forward.initialMatch Late.start rfl
  change t = Early.start at ht
  subst t
  obtain ⟨s, hs, hrel⟩ := hr.backward.stepMatch
    Early.start Late.start Action.a Early.left hstart EarlyStep.doLeft
  change LateStep Late.start Action.a s at hs
  cases hs
  obtain ⟨e, he, _⟩ := hr.forward.stepMatch
    Late.ready Early.left Action.c Late.done hrel LateStep.doC
  change EarlyStep Early.left Action.c e at he
  cases he

end ChoiceExample
end Holarchy
