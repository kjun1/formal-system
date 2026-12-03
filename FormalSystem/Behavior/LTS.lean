import FormalSystem.Core.Model

set_option warningAsError true

namespace Holarchy

-- An LTS describes allowed behavior, independently of an observed history.
structure LTS (S A : Type) where
  initial : S → Prop
  step : S → A → S → Prop

namespace LTS

variable {S A : Type}

-- Finite runs retain both endpoint states and action labels.
inductive Runs (b : LTS S A) : S → List A → S → Prop where
  | nil (s : S) : Runs b s [] s
  | cons {s t u : S} {a : A} {w : List A} :
      b.step s a t → Runs b t w u → Runs b s (a :: w) u

def Reachable (b : LTS S A) (s : S) : Prop :=
  ∃ i w, b.initial i ∧ b.Runs i w s

def FiniteTrace (b : LTS S A) (w : List A) : Prop :=
  ∃ i s, b.initial i ∧ b.Runs i w s

def Invariant (b : LTS S A) (p : S → Prop) : Prop :=
  ∀ s, b.Reachable s → p s

-- A visibility rule selects the action labels observable at a given boundary.
def ExternalTrace (b : LTS S A) (visible : A → Bool) (w : List A) : Prop :=
  ∃ v, b.FiniteTrace v ∧ v.filter visible = w

-- This is trace inclusion, not a claim about branching, progress or input readiness.
def TraceRefines (detail : LTS S A) {T : Type} (spec : LTS T A) : Prop :=
  ∀ w, detail.FiniteTrace w → spec.FiniteTrace w

theorem runs_append {b : LTS S A} {s t : S} {xs : List A}
    (h : b.Runs s xs t) :
    ∀ {ys : List A} {u : S}, b.Runs t ys u → b.Runs s (xs ++ ys) u := by
  induction h with
  | nil s =>
    intro ys u q
    exact q
  | cons hs _ ih =>
    intro ys u q
    exact Runs.cons hs (ih q)

theorem reachable_initial {b : LTS S A} {s : S} (h : b.initial s) :
    b.Reachable s :=
  ⟨s, [], h, Runs.nil s⟩

theorem reachable_step {b : LTS S A} {s t : S} {a : A}
    (h : b.Reachable s) (hs : b.step s a t) : b.Reachable t := by
  obtain ⟨i, w, hi, hr⟩ := h
  exact ⟨i, w ++ [a], hi, runs_append hr (Runs.cons hs (Runs.nil t))⟩

theorem run_preserves {b : LTS S A} {p : S → Prop}
    (closed : ∀ s a t, p s → b.step s a t → p t)
    {s t : S} {w : List A} (h : b.Runs s w t) : p s → p t := by
  induction h with
  | nil s =>
    intro hp
    exact hp
  | cons hs _ ih =>
    intro hp
    exact ih (closed _ _ _ hp hs)

-- Induction over finite reachable runs, without assuming every possible state is reachable.
theorem invariant_induction {b : LTS S A} {p : S → Prop}
    (base : ∀ s, b.initial s → p s)
    (closed : ∀ s a t, p s → b.step s a t → p t) :
    b.Invariant p := by
  intro s h
  obtain ⟨i, w, hi, hr⟩ := h
  exact run_preserves closed hr (base i hi)

theorem runs_prefix {b : LTS S A} (xs ys : List A) :
    ∀ {s t : S}, b.Runs s (xs ++ ys) t → ∃ u, b.Runs s xs u := by
  induction xs with
  | nil =>
    intro s t h
    exact ⟨s, Runs.nil s⟩
  | cons a xs ih =>
    intro s t h
    cases h with
    | cons hs rest =>
      obtain ⟨u, hu⟩ := ih rest
      exact ⟨u, Runs.cons hs hu⟩

theorem trace_prefix {b : LTS S A} {xs ys : List A}
    (h : b.FiniteTrace (xs ++ ys)) : b.FiniteTrace xs := by
  obtain ⟨i, t, hi, hr⟩ := h
  obtain ⟨u, hu⟩ := runs_prefix xs ys hr
  exact ⟨i, u, hi, hu⟩

theorem trace_refines_refl (b : LTS S A) : b.TraceRefines b :=
  fun _ h => h

theorem trace_refines_trans {T U : Type} {b : LTS S A}
    {c : LTS T A} {d : LTS U A}
    (h : b.TraceRefines c) (k : c.TraceRefines d) : b.TraceRefines d :=
  fun w hw => k w (h w hw)

theorem external_trace_refines {T : Type} {b : LTS S A} {c : LTS T A}
    (h : b.TraceRefines c) (visible : A → Bool) (w : List A) :
    b.ExternalTrace visible w → c.ExternalTrace visible w := by
  intro hw
  obtain ⟨v, hv, eq⟩ := hw
  exact ⟨v, h v hv, eq⟩

end LTS

-- A structure-dependent state space is still an ordinary LTS carrier.
abbrev DynamicState (G : Type) (LocalState : G → Type) := Sigma LocalState

def sameStructure {G : Type} {LocalState : G → Type}
    (x y : DynamicState G LocalState) : Prop := x.1 = y.1

end Holarchy
