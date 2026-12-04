import FormalSystem.Semantics.Behavior
import FormalSystem.Examples.Behavior.LTS

set_option warningAsError true

namespace Holarchy
namespace SemanticExamples

-- CE-11: conditional conformance with no applicable history is vacuous.
def impossiblePremise : Contract Unit where
  premise := fun _ => False
  promise := fun _ => False

theorem vacuous_conformance :
    impossiblePremise.Conforms (fun _ => True) ∧
    ¬ impossiblePremise.Applicable (fun _ => True) ∧
    ¬ impossiblePremise.WitnessRealizable (fun _ => True) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ h
    exact h
  · intro h
    obtain ⟨_, _, hfalse⟩ := h
    exact hfalse
  · intro h
    obtain ⟨_, _, hfalse, _⟩ := h
    exact hfalse

def impossibleGoal : Contract Unit where
  premise := fun _ => True
  promise := fun _ => False

-- A pair with both guarantees false can satisfy each other's implication.
-- This does not establish the global guarantee.
theorem circular_assumptions_not_sufficient :
    (∀ h, impossiblePremise.premise h ↔ impossiblePremise.promise h) ∧
    impossiblePremise.Conforms (fun _ => True) ∧
    ¬ impossibleGoal.Conforms (fun _ => True) := by
  refine ⟨fun _ => Iff.rfl, vacuous_conformance.1, ?_⟩
  intro h
  exact h () trivial trivial

def success : Contract Bool where
  premise := fun _ => True
  promise := fun h => h = true

def outcome (_ : Unit) (e h : Bool) : Prop := h = e

-- One successful outcome does not imply a policy works in every environment.
theorem witness_not_uniform :
    success.WitnessRealizable (fun h => ∃ (p : Unit) (e : Bool), outcome p e h) ∧
    ¬ success.UniformRealizable (fun _ : Bool => True) (fun _ : Unit => True) outcome := by
  constructor
  · exact ⟨true, ⟨(),true,rfl⟩, trivial,rfl⟩
  · intro h
    obtain ⟨_, p, _, all⟩ := h
    have bad : false = true := (all false trivial).2 false rfl |>.2
    cases bad

-- A concrete translation of Boolean predicates into predicates on pairs
-- retains satisfaction and admits expansion of all source models.
def boolSem : Semantics Bool (Bool → Prop) where
  holds := fun b f => f b

def pairSem : Semantics (Bool × Unit) ((Bool × Unit) → Prop) where
  holds := fun b f => f b

def pairTranslation : SemanticTranslation boolSem pairSem where
  sentence := fun f p => f p.1
  reduct := Prod.fst
  satisfaction := fun _ _ => Iff.rfl

def trueSpec : Specification (Bool → Prop) := fun f => ∀ b, f b ↔ b = true

theorem translated_spec_satisfiable :
    pairSem.Satisfiable (pairTranslation.translateSpec trueSpec) := by
  apply SemanticTranslation.satisfiable_expand pairTranslation
  · intro b
    exact ⟨(b,()), rfl⟩
  · refine ⟨true, ?_⟩
    intro f hf
    exact (hf true).mpr rfl

def allTrue (w : List Bool) : Prop := ∀ a ∈ w, a = true

def readContract : Contract (List Bool) where
  premise := fun _ => True
  promise := allTrue

theorem enabled_all_true {s t : Unit} {w : List Bool}
    (run : LTSExamples.enabledModel.Runs s w t) : allTrue w := by
  induction run with
  | nil _ =>
    intro a ha
    simp at ha
  | cons hs _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact hs
    · exact ih a h

theorem enabled_contract : readContract.Conforms LTSExamples.enabledModel.FiniteTrace := by
  intro w hw _
  obtain ⟨s,t,_,hr⟩ := hw
  exact enabled_all_true hr

theorem aligned_all_true {u v w : List Bool}
    {H : Bool → Prop} (al : LTS.Alignment H u v w) :
    allTrue u → allTrue v → allTrue w := by
  induction al with
  | nil =>
    intro _ _ a ha
    simp at ha
  | both _ _ ih =>
    intro hu hv a ha
    rcases List.mem_cons.mp ha with he | he
    · subst a
      exact hu _ (by simp)
    · exact ih (fun b hb => hu b (List.mem_cons_of_mem _ hb))
        (fun b hb => hv b (List.mem_cons_of_mem _ hb)) a he
  | left _ _ ih =>
    intro hu hv a ha
    rcases List.mem_cons.mp ha with he | he
    · subst a
      exact hu _ (by simp)
    · exact ih (fun b hb => hu b (List.mem_cons_of_mem _ hb)) hv a he
  | right _ _ ih =>
    intro hu hv a ha
    rcases List.mem_cons.mp ha with he | he
    · subst a
      exact hv _ (by simp)
    · exact ih hu (fun b hb => hv b (List.mem_cons_of_mem _ hb)) a he

-- Non-vacuous composition: all executions contain only true action labels,
-- and a nonempty synchronized execution actually exists.
theorem synchronized_contract :
    readContract.Conforms (LTS.syncProduct (fun _ : Bool => True) LTSExamples.enabledModel LTSExamples.enabledModel).FiniteTrace := by
  apply LTS.sync_contract (fun _ : Bool => True) LTSExamples.enabledModel LTSExamples.enabledModel
    readContract readContract readContract enabled_contract enabled_contract
  intro u v w hal _ hu hv
  exact aligned_all_true hal (hu trivial) (hv trivial)

theorem synchronized_nonempty_trace :
    (LTS.syncProduct (fun _ : Bool => True) LTSExamples.enabledModel LTSExamples.enabledModel).FiniteTrace [true] := by
  apply (LTS.sync_trace_iff (fun _ : Bool => True) LTSExamples.enabledModel LTSExamples.enabledModel [true]).mpr
  have hw : LTSExamples.enabledModel.FiniteTrace [true] :=
    ⟨(),(),trivial,LTS.Runs.cons rfl (LTS.Runs.nil ())⟩
  exact ⟨[true],[true],LTS.Alignment.both trivial LTS.Alignment.nil,hw,hw⟩

theorem synchronized_nonvacuous :
    readContract.Nonvacuous
      (LTS.syncProduct (fun _ : Bool => True) LTSExamples.enabledModel LTSExamples.enabledModel).FiniteTrace :=
  ⟨synchronized_contract, [true], synchronized_nonempty_trace, trivial⟩

end SemanticExamples
end Holarchy
