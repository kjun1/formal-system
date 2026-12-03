import FormalSystem.Behavior.Liveness

set_option warningAsError true

namespace Holarchy
namespace LivenessExamples

open LTS

def goalBit (s : Bool) : Prop := s = true

-- The goal is reachable, and there is always an enabled action, but
-- an execution may repeatedly choose the idle action.
def delayable : LTS Bool Bool where
  initial s := s = false
  step s a t := if a then t = true else t = s

def progressAction (a : Bool) : Prop := a = true

theorem progress_enabled (s : Bool) :
    Execution.EnabledClass delayable progressAction s :=
  ⟨true,true,rfl,rfl⟩

theorem delayable_nonblocking : delayable.DeadlockFree :=
  fun _ _ => ⟨true,true,rfl⟩

theorem delayable_reachable : delayable.CanReachGoal goalBit := by
  have hi : delayable.initial false := rfl
  have hs : delayable.step false true true := rfl
  exact ⟨true,reachable_step (reachable_initial hi) hs,rfl⟩

def stalled : Execution delayable where
  state := fun _ => false
  label := fun _ => some false
  valid := fun _ => rfl

theorem stalled_not_goal : ¬ stalled.Eventually goalBit := by
  rintro ⟨n,h⟩
  have bad : false = true := h
  cases bad

theorem reachable_nonblocking_not_live :
    delayable.CanReachGoal goalBit ∧ delayable.DeadlockFree ∧ ¬ delayable.Live goalBit :=
  ⟨delayable_reachable,delayable_nonblocking,fun h => stalled_not_goal (h stalled rfl)⟩

theorem stalled_unfair : ¬ stalled.WeakFair progressAction := by
  intro fair
  obtain ⟨_,_,a,ha,hp⟩ := fair 0 (fun _ _ => progress_enabled false)
  have he : some false = some a := ha
  have ht : a = true := hp
  have bad : false = true := (Option.some.inj he).trans ht
  cases bad

theorem fair_progress (e : Execution delayable) (fair : e.WeakFair progressAction) :
    e.Eventually goalBit := by
  apply e.fair_eventually progressAction goalBit fair
  · intro n _
    exact progress_enabled (e.state n)
  · intro s a t ha ht
    have he : a = true := ha
    subst a
    exact ht

def progressing : Execution delayable where
  state
    | 0 => false
    | _+1 => true
  label := fun _ => some true
  valid := fun _ => rfl

theorem progressing_fair : progressing.WeakFair progressAction :=
  fun n _ => ⟨n,Nat.le_refl _,true,rfl,rfl⟩

theorem fair_initial_execution :
    ∃ e : Execution delayable, e.Initialized ∧ e.WeakFair progressAction ∧ e.Eventually goalBit :=
  ⟨progressing,rfl,progressing_fair,fair_progress progressing progressing_fair⟩

-- A ranking proof bounds every observed execution, including those
-- that terminate by becoming deadlocked at the goal.
def countdown : LTS Nat Unit where
  initial s := s = 3
  step s _ t := s = t+1

def zeroGoal (s : Nat) : Prop := s = 0

theorem countdown_enabled (s : Nat) (h : ¬ zeroGoal s) : countdown.Enabled s := by
  cases s with
  | zero => exact False.elim (h rfl)
  | succ n => exact ⟨(),n,rfl⟩

theorem countdown_decreases (s : Nat) (a : Unit) (t : Nat)
    (h : countdown.step s a t) : t < s := by
  have he : s = t+1 := h
  omega

theorem countdown_bound (e : Execution countdown) (hi : e.Initialized) :
    ∃ n, n ≤ 3 ∧ zeroGoal (e.state n) := by
  have initialRank : e.state 0 = 3 := hi
  obtain ⟨n,_,hn,hg⟩ := e.ranked_eventually (fun _ => True) zeroGoal id
    (fun _ => trivial) (fun s _ h => countdown_enabled s h)
    (fun s a t _ _ h => countdown_decreases s a t h) 3 0 (by
      change e.state 0 ≤ 3
      rw [initialRank] <;> exact Nat.le_refl _)
  exact ⟨n,by omega,hg⟩

theorem countdown_live : countdown.Live zeroGoal :=
  fun e hi => by
    obtain ⟨n,_,hg⟩ := countdown_bound e hi
    exact ⟨n,hg⟩

-- Finite trace refinement can discard the action needed for progress.
-- Thus it preserves universal safety contracts, not liveness in general.
def stopped : LTS Bool Unit where
  initial s := s = false
  step _ _ _ := False

def completes : LTS Bool Unit where
  initial s := s = false
  step s _ t := s = false ∧ t = true

def stoppedExecution : Execution stopped where
  state := fun _ => false
  label := fun _ => none
  valid := fun _ => ⟨(fun ⟨_,_,h⟩ => h),rfl⟩

theorem stopped_not_live : ¬ stopped.Live goalBit := by
  intro h
  obtain ⟨n,hg⟩ := h stoppedExecution rfl
  have bad : false = true := hg
  cases bad

theorem completes_live : completes.Live goalBit := by
  intro e hi
  have hs : e.state 0 = false := hi
  have h := e.valid 0
  cases he : e.label 0 with
  | none =>
    rw [he] at h
    exact False.elim (h.1 ⟨(),true,hs,rfl⟩)
  | some a =>
    rw [he] at h
    exact ⟨1,h.2⟩

theorem stopped_refines : stopped.TraceRefines completes := by
  intro w hw
  obtain ⟨s,t,hi,hr⟩ := hw
  cases hr with
  | nil _ => exact ⟨false,false,rfl,Runs.nil false⟩
  | cons hs _ => exact False.elim hs

theorem trace_refinement_not_liveness :
    stopped.TraceRefines completes ∧ completes.Live goalBit ∧ ¬ stopped.Live goalBit :=
  ⟨stopped_refines,completes_live,stopped_not_live⟩

end LivenessExamples
end Holarchy
