import FormalSystem.Profiles.Resources

set_option warningAsError true

namespace Holarchy
namespace ResourceCostExamples

open CostAccounting

def usage : Nat → Unit → Nat := fun s _ => s
def one : Unit → Nat := fun _ => 1

def cap : CapacityModel Nat Unit where
  demand := usage
  limit := one

theorem separate_not_joint :
    cap.Feasible 1 ∧ cap.Feasible 1 ∧
      ¬ (CapacityModel.joint usage usage one).Feasible (1,1) := by
  refine ⟨?_,?_,?_⟩
  · intro _
    change 1 ≤ 1
    decide
  · intro _
    change 1 ≤ 1
    decide
  · intro h
    have bad : 2 ≤ 1 := h ()
    omega

-- Allocation consumes one unit of budget; release frees instantaneous
-- capacity but never refunds the cumulative cost.
def allocation : LTS Nat Bool where
  initial s := s = 0
  step s a t := if a then t = s+1 else t = 0

def accounting : CostAccounting Nat Bool Unit where
  charge _ a _ _ := if a then 1 else 0

def emptyLedger : LedgerState Nat Unit := (0,fun _ => 0)
def allocatedLedger : LedgerState Nat Unit := (1,one)
def releasedLedger : LedgerState Nat Unit := (0,one)

theorem allocation_step : (accounting.metered allocation).step
    emptyLedger true allocatedLedger := by
  exact ⟨rfl,fun _ => rfl⟩

theorem release_step : (accounting.metered allocation).step
    allocatedLedger false releasedLedger := by
  exact ⟨rfl,fun _ => rfl⟩

theorem empty_ok : LedgerState.Admissible cap one emptyLedger := by
  constructor
  · intro _
    change 0 ≤ 1
    decide
  · intro _
    change 0 ≤ 1
    decide

theorem allocated_ok : LedgerState.Admissible cap one allocatedLedger := by
  constructor
  · intro _
    change 1 ≤ 1
    decide
  · intro _
    change 1 ≤ 1
    decide

theorem released_ok : LedgerState.Admissible cap one releasedLedger := by
  constructor
  · intro _
    change 0 ≤ 1
    decide
  · intro _
    change 1 ≤ 1
    decide

def released : Subtype (LedgerState.Admissible cap one) := ⟨releasedLedger,released_ok⟩

theorem allocation_release_trace :
    (accounting.constrained allocation cap one).FiniteTrace [true,false] := by
  apply (accounting.constrained_trace_iff allocation cap one [true,false]).mpr
  exact ⟨emptyLedger,releasedLedger,⟨rfl,fun _ => rfl⟩,
    LTS.RunsWithin.cons empty_ok allocation_step
      (LTS.RunsWithin.cons allocated_ok release_step (LTS.RunsWithin.nil released_ok))⟩

theorem release_does_not_refund :
    cap.Feasible released.val.1 ∧
      ¬ (∃ y, (accounting.constrained allocation cap one).step released true y) := by
  refine ⟨released.property.1,?_⟩
  intro h
  obtain ⟨t,_,_,hb⟩ :=
    (accounting.constrained_step_iff allocation cap one released true).mp h
  have bad : 2 ≤ 1 := hb ()
  omega

-- Two actual transitions with identical action labels can have
-- different charges. A label trace is not a complete accounting record.
def nondet : LTS Nat Unit where
  initial s := s = 0
  step _ _ _ := True

def byOutcome : CostAccounting Nat Unit Unit where
  charge _ _ t _ := t

theorem same_label_distinct_cost :
    byOutcome.ChargedRun nondet 0 [()] 1 (fun _ => 1) ∧
      byOutcome.ChargedRun nondet 0 [()] 2 (fun _ => 2) := by
  constructor
  · exact ChargedRun.cons (t := 1) trivial (ChargedRun.nil 1)
  · exact ChargedRun.cons (t := 2) trivial (ChargedRun.nil 2)

end ResourceCostExamples
end Holarchy
