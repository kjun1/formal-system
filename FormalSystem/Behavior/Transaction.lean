import FormalSystem.Behavior.Recovery

set_option warningAsError true

namespace Holarchy

inductive TxState (S : Type) where
  | idle (now : S)
  | active (saved now : S)
  | failed (saved now : S)

namespace TxState

variable {S : Type}

def actual : TxState S → S
  | .idle s => s
  | .active _ s => s
  | .failed _ s => s

def checkpoint : TxState S → Option S
  | .idle _ => none
  | .active saved _ => some saved
  | .failed saved _ => some saved

end TxState

inductive TxLabel (A : Type) where
  | begin
  | work (a : A)
  | commit
  | fail
  | repair (a : A)
  | abort

-- The checkpoint records an actual state. The recovery relation
-- specifies the required guarantee, not a transition that restores it.
structure Transaction (S A : Type) where
  base : LTS S A
  commitOK : S → S → Prop
  restored : S → S → Prop
  repairAllowed : S → S → A → S → Prop

namespace Transaction

variable {S A : Type}

inductive Step (T : Transaction S A) : TxState S → TxLabel A → TxState S → Prop where
  | begin (s : S) : Step T (.idle s) .begin (.active s s)
  | work {saved s t : S} {a : A} : T.base.step s a t →
      Step T (.active saved s) (.work a) (.active saved t)
  | commit {saved s : S} : T.commitOK saved s →
      Step T (.active saved s) .commit (.idle s)
  | fail (saved s : S) : Step T (.active saved s) .fail (.failed saved s)
  | repair {saved s t : S} {a : A} : T.base.step s a t →
      T.repairAllowed saved s a t →
      Step T (.failed saved s) (.repair a) (.failed saved t)
  | abort {saved s : S} : T.restored saved s →
      Step T (.failed saved s) .abort (.idle s)

def toLTS (T : Transaction S A) : LTS (TxState S) (TxLabel A) where
  initial
    | .idle s => T.base.initial s
    | _ => False
  step := Step T

-- Protocol bookkeeping never mutates the modeled actual state.
theorem step_effect (T : Transaction S A) {x y : TxState S} {a : TxLabel A}
    (h : T.toLTS.step x a y) :
    x.actual = y.actual ∨ ∃ b, T.base.step x.actual b y.actual := by
  cases h with
  | begin _ => exact Or.inl rfl
  | work hs => exact Or.inr ⟨_,hs⟩
  | commit _ => exact Or.inl rfl
  | fail _ _ => exact Or.inl rfl
  | repair hs _ => exact Or.inr ⟨_,hs⟩
  | abort _ => exact Or.inl rfl

theorem actual_invariant (T : Transaction S A) (p : S → Prop)
    (base : ∀ s, T.base.initial s → p s)
    (closed : ∀ s a t, p s → T.base.step s a t → p t) :
    T.toLTS.Invariant (fun x => p x.actual) := by
  apply LTS.invariant_induction
  · intro x hx
    cases x with
    | idle s => exact base s hx
    | active _ _ => exact False.elim hx
    | failed _ _ => exact False.elim hx
  · intro x a y hp hs
    rcases T.step_effect hs with he | ⟨b,hb⟩
    · rw [← he]
      exact hp
    · exact closed x.actual b y.actual hp hb

theorem abort_requires_restoration (T : Transaction S A) {saved s : S} {y : TxState S}
    (h : T.toLTS.step (.failed saved s) .abort y) :
    T.restored saved s ∧ y = .idle s := by
  cases h with
  | abort hr => exact ⟨hr,rfl⟩

theorem exact_abort (T : Transaction S A)
    (exactRestore : ∀ saved s, T.restored saved s → s = saved)
    {saved s : S} {y : TxState S}
    (h : T.toLTS.step (.failed saved s) .abort y) :
    y = .idle saved := by
  obtain ⟨hr,he⟩ := T.abort_requires_restoration h
  exact he.trans (congrArg TxState.idle (exactRestore saved s hr))

theorem abort_observation (T : Transaction S A) {V : Type} (observe : S → V)
    (restoreView : ∀ saved s, T.restored saved s → observe s = observe saved)
    {saved s : S} {y : TxState S}
    (h : T.toLTS.step (.failed saved s) .abort y) :
    observe y.actual = observe saved := by
  obtain ⟨hr,he⟩ := T.abort_requires_restoration h
  subst y
  exact restoreView saved s hr

-- Reuse the checked underlying actions. A repair policy is relative
-- to the checkpoint and may choose compensation rather than inversion.
def repairModel (T : Transaction S A) (saved : S) : LTS S A where
  initial := fun s => s = saved
  step s a t := T.base.step s a t ∧ T.repairAllowed saved s a t

theorem repair_run (T : Transaction S A) (saved : S)
    {s t : S} {w : List A} (hr : (T.repairModel saved).Runs s w t) :
    T.toLTS.Runs (.failed saved s) (w.map TxLabel.repair) (.failed saved t) := by
  induction hr with
  | nil _ => exact LTS.Runs.nil _
  | cons hs _ ih => exact LTS.Runs.cons (Step.repair hs.1 hs.2) ih

theorem safe_repair_run (T : Transaction S A) (saved : S) (safe : S → Prop)
    {s t : S} {w : List A}
    (hr : LTS.RunsWithin (T.repairModel saved) safe s w t) :
    LTS.RunsWithin T.toLTS (fun x => safe x.actual)
      (.failed saved s) (w.map TxLabel.repair) (.failed saved t) := by
  induction hr with
  | nil hs => exact LTS.RunsWithin.nil hs
  | cons hs step _ ih => exact LTS.RunsWithin.cons hs (Step.repair step.1 step.2) ih

theorem recover_then_abort (T : Transaction S A) (saved s : S) (safe : S → Prop)
    (recover : (T.repairModel saved).Recoverable safe s (T.restored saved)) :
    ∃ (w : List A) (t : S), LTS.RunsWithin T.toLTS (fun x => safe x.actual)
      (.failed saved s) (w.map TxLabel.repair ++ [.abort]) (.idle t) ∧ T.restored saved t := by
  obtain ⟨w,t,hr,hg⟩ := recover
  refine ⟨w,t,?_,hg⟩
  exact LTS.runsWithin_append (T.safe_repair_run saved safe hr)
    (LTS.RunsWithin.cons hr.endpoints.2 (Step.abort hg) (LTS.RunsWithin.nil hr.endpoints.2))

end Transaction
end Holarchy
