import FormalSystem.Behavior.Shared

set_option warningAsError true

namespace Holarchy

/-- Instantaneous demand in a fixed unit for each resource index.
    Quantities of different resource kinds are never added together. -/
structure CapacityModel (S R : Type) where
  demand : S → R → Nat
  limit : R → Nat

namespace CapacityModel

variable {S T R : Type}

def Feasible (c : CapacityModel S R) (s : S) : Prop :=
  ∀ r, c.demand s r ≤ c.limit r

/-- Combine demands on a common capacity; do not duplicate that capacity
    into independently enforced per-component budgets. -/
def joint (left : S → R → Nat) (right : T → R → Nat)
    (limit : R → Nat) : CapacityModel (S × T) R where
  demand x r := left x.1 r + right x.2 r
  limit := limit

theorem joint_feasible_components
    (left : S → R → Nat) (right : T → R → Nat) (limit : R → Nat)
    {s : S} {t : T} (h : (joint left right limit).Feasible (s,t)) :
    (CapacityModel.mk left limit).Feasible s ∧
      (CapacityModel.mk right limit).Feasible t := by
  constructor
  · intro r
    have hr : left s r + right t r ≤ limit r := h r
    change left s r ≤ limit r
    omega
  · intro r
    have hr : left s r + right t r ≤ limit r := h r
    change right t r ≤ limit r
    omega

end CapacityModel

/-- Nonnegative charges depend on the actual transition, not merely on
    its label. Accounting is descriptive, separately from enforcement. -/
structure CostAccounting (S A R : Type) where
  charge : S → A → S → R → Nat

abbrev LedgerState (S R : Type) := S × (R → Nat)

namespace LedgerState

variable {S R : Type}

-- Capacity and budget admissibility describe the ledger state, not the charge rule.
def WithinBudget (budget spent : R → Nat) : Prop :=
  ∀ r, spent r ≤ budget r

def Admissible (capacity : CapacityModel S R) (budget : R → Nat)
    (x : LedgerState S R) : Prop :=
  capacity.Feasible x.1 ∧ WithinBudget budget x.2

end LedgerState

namespace CostAccounting

variable {S A R : Type}

def metered (c : CostAccounting S A R) (b : LTS S A) :
    LTS (LedgerState S R) A where
  initial x := b.initial x.1 ∧ ∀ r, x.2 r = 0
  step x a y := b.step x.1 a y.1 ∧
    ∀ r, y.2 r = x.2 r + c.charge x.1 a y.1 r

-- Accounting alone cannot restrict or add underlying behavior.
theorem metered_bisimulation (c : CostAccounting S A R) (b : LTS S A) :
    LTS.Bisimulation (c.metered b) b (fun x s => x.1 = s) := by
  constructor
  · constructor
    · intro x hx
      exact ⟨x.1,hx.1,rfl⟩
    · intro x s a y eq hs
      subst s
      exact ⟨y.1,hs.1,rfl⟩
  · constructor
    · intro s hs
      exact ⟨(s,fun _ => 0),⟨hs,fun _ => rfl⟩,rfl⟩
    · intro s x a t eq hs
      have step : b.step x.1 a t := by
        rw [eq]
        exact hs
      exact ⟨(t,fun r => x.2 r + c.charge x.1 a t r),
        ⟨step,fun _ => rfl⟩,rfl⟩

theorem metered_trace_iff (c : CostAccounting S A R) (b : LTS S A)
    (w : List A) :
    (c.metered b).FiniteTrace w ↔ b.FiniteTrace w :=
  LTS.Bisimilar.trace_iff ⟨_,c.metered_bisimulation b⟩ w

/-- A finite underlying run with its exact accumulated charge. Distinct
    witnesses of the same label sequence need not have equal charges. -/
inductive ChargedRun (c : CostAccounting S A R) (b : LTS S A) :
    S → List A → S → (R → Nat) → Prop where
  | nil (s : S) : ChargedRun c b s [] s (fun _ => 0)
  | cons {s t u : S} {a : A} {w : List A} {cost : R → Nat} :
      b.step s a t → ChargedRun c b t w u cost →
      ChargedRun c b s (a :: w) u (fun r => c.charge s a t r + cost r)

theorem charged_run_forget (c : CostAccounting S A R) (b : LTS S A)
    {s t : S} {w : List A} {cost : R → Nat} (h : c.ChargedRun b s w t cost) :
    b.Runs s w t := by
  induction h with
  | nil s => exact LTS.Runs.nil s
  | cons hs _ ih => exact LTS.Runs.cons hs ih

theorem run_accounted (c : CostAccounting S A R) (b : LTS S A)
    {x y : LedgerState S R} {w : List A} (h : (c.metered b).Runs x w y) :
    ∃ cost, c.ChargedRun b x.1 w y.1 cost ∧
      ∀ r, y.2 r = x.2 r + cost r := by
  induction h with
  | nil x =>
    exact ⟨fun _ => 0,ChargedRun.nil x.1,fun _ => (Nat.add_zero _).symm⟩
  | @cons x m y a w hs _ ih =>
    obtain ⟨cost,hc,he⟩ := ih
    change b.step x.1 a m.1 ∧
      (∀ r, m.2 r = x.2 r + c.charge x.1 a m.1 r) at hs
    refine ⟨_,ChargedRun.cons hs.1 hc,?_⟩
    intro r
    rw [he r,hs.2 r]
    omega

theorem charged_run_lift (c : CostAccounting S A R) (b : LTS S A)
    {s t : S} {w : List A} {cost : R → Nat}
    (h : c.ChargedRun b s w t cost) :
    ∀ before after : R → Nat, (∀ r, after r = before r + cost r) →
      (c.metered b).Runs (s,before) w (t,after) := by
  induction h with
  | nil s =>
    intro before after eq
    have he : after = before := by
      funext r
      exact (eq r).trans (Nat.add_zero _)
    subst after
    exact LTS.Runs.nil _
  | @cons s t u a w cost hs _ ih =>
    intro before after eq
    let mid : R → Nat := fun r => before r + c.charge s a t r
    have hm : ∀ r, after r = mid r + cost r := by
      intro r
      change after r = (before r + c.charge s a t r) + cost r
      exact (eq r).trans (Nat.add_assoc (before r) (c.charge s a t r) (cost r)).symm
    exact LTS.Runs.cons (t := (t,mid)) ⟨hs,fun _ => rfl⟩ (ih mid after hm)

theorem run_accounted_iff (c : CostAccounting S A R) (b : LTS S A)
    (x y : LedgerState S R) (w : List A) :
    (c.metered b).Runs x w y ↔
      ∃ cost, c.ChargedRun b x.1 w y.1 cost ∧
        ∀ r, y.2 r = x.2 r + cost r := by
  constructor
  · exact c.run_accounted b
  · rintro ⟨cost,hc,he⟩
    obtain ⟨s,before⟩ := x
    obtain ⟨t,after⟩ := y
    exact c.charged_run_lift b hc before after he

theorem run_spent_monotone (c : CostAccounting S A R) (b : LTS S A)
    {x y : LedgerState S R} {w : List A} (h : (c.metered b).Runs x w y) :
    ∀ r, x.2 r ≤ y.2 r := by
  obtain ⟨_,_,he⟩ := c.run_accounted b h
  intro r
  rw [he r]
  omega

-- The existing restriction operator constrains every visited state.
def constrained (c : CostAccounting S A R) (b : LTS S A)
    (capacity : CapacityModel S R) (budget : R → Nat) :
    LTS (Subtype (LedgerState.Admissible capacity budget)) A :=
  (c.metered b).restrictStates (LedgerState.Admissible capacity budget)

theorem constrained_trace_iff (c : CostAccounting S A R) (b : LTS S A)
    (capacity : CapacityModel S R) (budget : R → Nat) (w : List A) :
    (c.constrained b capacity budget).FiniteTrace w ↔
      ∃ x y, (c.metered b).initial x ∧
        LTS.RunsWithin (c.metered b) (LedgerState.Admissible capacity budget) x w y :=
  LTS.restrict_trace_iff _ _ _

theorem constrained_trace_refines (c : CostAccounting S A R) (b : LTS S A)
    (capacity : CapacityModel S R) (budget : R → Nat) :
    (c.constrained b capacity budget).TraceRefines b :=
  LTS.trace_refines_trans (LTS.restrict_trace_refines _ _)
    (c.metered_bisimulation b).forward.trace_refines

-- A step is available precisely when a real successor meets capacity
-- and the increment fits in the remaining budget. This does not
-- establish a scheduler or guarantee that there is such a successor.
theorem constrained_step_iff (c : CostAccounting S A R) (b : LTS S A)
    (capacity : CapacityModel S R) (budget : R → Nat)
    (x : Subtype (LedgerState.Admissible capacity budget)) (a : A) :
    (∃ y, (c.constrained b capacity budget).step x a y) ↔
      ∃ t, b.step x.val.1 a t ∧ capacity.Feasible t ∧
        ∀ r, x.val.2 r + c.charge x.val.1 a t r ≤ budget r := by
  constructor
  · rintro ⟨y,hy⟩
    change b.step x.val.1 a y.val.1 ∧
      (∀ r, y.val.2 r = x.val.2 r + c.charge x.val.1 a y.val.1 r) at hy
    refine ⟨y.val.1,hy.1,y.property.1,?_⟩
    intro r
    rw [← hy.2 r]
    exact y.property.2 r
  · rintro ⟨t,ht,hcap,hbudget⟩
    let next : LedgerState S R := (t,fun r => x.val.2 r + c.charge x.val.1 a t r)
    have feasible : LedgerState.Admissible capacity budget next := ⟨hcap,hbudget⟩
    exact ⟨⟨next,feasible⟩,⟨ht,fun _ => rfl⟩⟩

end CostAccounting

end Holarchy
