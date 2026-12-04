import FormalSystem.Behavior.LTS

set_option warningAsError true

namespace Holarchy
namespace LTS

variable {S A : Type}

def Enabled (b : LTS S A) (s : S) : Prop :=
  ∃ a t, b.step s a t

def Deadlocked (b : LTS S A) (s : S) : Prop :=
  ¬ b.Enabled s

def DeadlockFree (b : LTS S A) : Prop :=
  ∀ s, b.Reachable s → b.Enabled s

-- Totalize only terminal states. A none label represents observation
-- of an already deadlocked state, not an additional executable action.
def TotalStep (b : LTS S A) (s : S) (a : Option A) (t : S) : Prop :=
  match a with
  | some a => b.step s a t
  | none => b.Deadlocked s ∧ s = t

structure Execution (b : LTS S A) where
  state : Nat → S
  label : Nat → Option A
  valid : ∀ n, b.TotalStep (state n) (label n) (state (n+1))

-- Every finite terminal run can be regarded as an infinite observation
-- by repeating its deadlocked last state. At enabled states there is no
-- artificial stuttering.
theorem total_step_exists (b : LTS S A) (s : S) :
    ∃ a t, b.TotalStep s a t := by
  classical
  by_cases h : b.Enabled s
  · obtain ⟨a,t,ht⟩ := h
    exact ⟨some a,t,ht⟩
  · exact ⟨none,s,h,rfl⟩

-- Internal construction of one arbitrary execution witness.
private noncomputable def chooseStep (b : LTS S A) (s : S) :
    {p : Option A × S // b.TotalStep s p.1 p.2} :=
  Classical.choice (by
    obtain ⟨a,t,h⟩ := total_step_exists b s
    exact ⟨⟨(a,t),h⟩⟩)

private noncomputable def executionState (b : LTS S A) (s : S) : Nat → S
  | 0 => s
  | n+1 => (chooseStep b (executionState b s n)).val.2

noncomputable def executionFrom (b : LTS S A) (s : S) : Execution b where
  state := executionState b s
  label n := (chooseStep b (executionState b s n)).val.1
  valid n := (chooseStep b (executionState b s n)).property

theorem executionFrom_start (b : LTS S A) (s : S) :
    (b.executionFrom s).state 0 = s :=
  rfl

namespace Execution

variable {b : LTS S A}

def Initialized (e : Execution b) : Prop :=
  b.initial (e.state 0)

def Always (e : Execution b) (p : S → Prop) : Prop :=
  ∀ n, p (e.state n)

def Eventually (e : Execution b) (p : S → Prop) : Prop :=
  ∃ n, p (e.state n)

def InfinitelyOften (e : Execution b) (p : S → Prop) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ p (e.state m)

def LeadsTo (e : Execution b) (p q : S → Prop) : Prop :=
  ∀ n, p (e.state n) → ∃ m, n ≤ m ∧ q (e.state m)

theorem reachable (e : Execution b) (hi : e.Initialized) (n : Nat) :
    b.Reachable (e.state n) := by
  induction n with
  | zero => exact reachable_initial hi
  | succ n ih =>
    have h := e.valid n
    cases he : e.label n with
    | none =>
      rw [he] at h
      have eq : e.state n = e.state (n+1) := h.2
      rw [← eq]
      exact ih
    | some a =>
      rw [he] at h
      exact reachable_step ih h

theorem invariant_always (e : Execution b) (hi : e.Initialized)
    {p : S → Prop} (inv : b.Invariant p) : e.Always p :=
  fun n => inv _ (e.reachable hi n)

theorem deadlocked_stays (e : Execution b) (n : Nat)
    (h : b.Deadlocked (e.state n)) :
    e.state (n+1) = e.state n := by
  have hs := e.valid n
  cases he : e.label n with
  | none =>
    rw [he] at hs
    exact hs.2.symm
  | some a =>
    rw [he] at hs
    exact False.elim (h ⟨a,_,hs⟩)

-- A finite measure bounds the hitting time on every execution, not
-- merely on a favorable choice of successors.
theorem ranked_eventually (e : Execution b) (safe goal : S → Prop)
    (rank : S → Nat) (safeRun : e.Always safe)
    (enabled : ∀ s, safe s → ¬ goal s → b.Enabled s)
    (decrease : ∀ s a t, safe s → ¬ goal s → b.step s a t → rank t < rank s)
    (bound : Nat) :
    ∀ n, rank (e.state n) ≤ bound →
      ∃ m, n ≤ m ∧ m ≤ n + bound ∧ goal (e.state m) := by
  classical
  induction bound with
  | zero =>
    intro n hn
    by_cases hg : goal (e.state n)
    · exact ⟨n,Nat.le_refl _,by omega,hg⟩
    · have hs := e.valid n
      cases he : e.label n with
      | none =>
        rw [he] at hs
        exact False.elim (hs.1 (enabled _ (safeRun n) hg))
      | some a =>
        rw [he] at hs
        have hlt := decrease _ a _ (safeRun n) hg hs
        omega
  | succ k ih =>
    intro n hn
    by_cases hg : goal (e.state n)
    · exact ⟨n,Nat.le_refl _,by omega,hg⟩
    · have hs := e.valid n
      cases he : e.label n with
      | none =>
        rw [he] at hs
        exact False.elim (hs.1 (enabled _ (safeRun n) hg))
      | some a =>
        rw [he] at hs
        have hlt := decrease _ a _ (safeRun n) hg hs
        obtain ⟨m,hm,hb,hg'⟩ := ih (n+1) (by omega)
        exact ⟨m,by omega,by omega,hg'⟩

def EnabledClass (b : LTS S A) (actions : A → Prop) (s : S) : Prop :=
  ∃ a t, actions a ∧ b.step s a t

def Occurs (e : Execution b) (actions : A → Prop) (n : Nat) : Prop :=
  ∃ a, e.label n = some a ∧ actions a

-- Weak fairness: continuously enabled actions in the selected class
-- must eventually occur. Strong fairness uses recurrent enabling.
def WeakFair (e : Execution b) (actions : A → Prop) : Prop :=
  ∀ n, (∀ m, n ≤ m → EnabledClass b actions (e.state m)) →
    ∃ m, n ≤ m ∧ e.Occurs actions m

def StrongFair (e : Execution b) (actions : A → Prop) : Prop :=
  ∀ n, (∀ k, n ≤ k → ∃ m, k ≤ m ∧ EnabledClass b actions (e.state m)) →
    ∃ m, n ≤ m ∧ e.Occurs actions m

theorem strong_implies_weak (e : Execution b) (actions : A → Prop)
    (h : e.StrongFair actions) : e.WeakFair actions := by
  intro n he
  exact h n (fun k hk => ⟨k,Nat.le_refl _,he k hk⟩)

theorem fair_eventually (e : Execution b) (actions : A → Prop) (goal : S → Prop)
    (fair : e.WeakFair actions)
    (ready : ∀ n, ¬ goal (e.state n) → EnabledClass b actions (e.state n))
    (effect : ∀ s a t, actions a → b.step s a t → goal t) :
    e.Eventually goal := by
  classical
  apply Classical.byContradiction
  intro h
  have hn : ∀ n, ¬ goal (e.state n) := fun n hg => h ⟨n,hg⟩
  obtain ⟨m,_,a,ha,hclass⟩ := fair 0 (fun n _ => ready n (hn n))
  have hs := e.valid m
  rw [ha] at hs
  exact hn (m+1) (effect _ a _ hclass hs)

end Execution

def HasExecution (b : LTS S A) : Prop :=
  ∃ e : Execution b, e.Initialized

theorem hasExecution_iff (b : LTS S A) :
    b.HasExecution ↔ ∃ s, b.initial s := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e.state 0,he⟩
  · rintro ⟨s,hs⟩
    exact ⟨b.executionFrom s,hs⟩

def Live (b : LTS S A) (goal : S → Prop) : Prop :=
  ∀ e : Execution b, e.Initialized → e.Eventually goal

def CanReachGoal (b : LTS S A) (goal : S → Prop) : Prop :=
  ∃ s, b.Reachable s ∧ goal s

theorem live_implies_reachable (b : LTS S A) (goal : S → Prop)
    (nonempty : b.HasExecution) (live : b.Live goal) :
    b.CanReachGoal goal := by
  obtain ⟨e,hi⟩ := nonempty
  obtain ⟨n,hg⟩ := live e hi
  exact ⟨e.state n,e.reachable hi n,hg⟩

theorem ranked_live (b : LTS S A) (safe goal : S → Prop)
    (rank : S → Nat) (inv : b.Invariant safe)
    (enabled : ∀ s, safe s → ¬ goal s → b.Enabled s)
    (decrease : ∀ s a t, safe s → ¬ goal s → b.step s a t → rank t < rank s) :
    b.Live goal := by
  intro e hi
  obtain ⟨m,_,_,hg⟩ := e.ranked_eventually safe goal rank
    (e.invariant_always hi inv) enabled decrease (rank (e.state 0)) 0 (Nat.le_refl _)
  exact ⟨m,hg⟩

end LTS
end Holarchy
