import FormalSystem.Semantics.Contract
import FormalSystem.Behavior.Composition

set_option warningAsError true

namespace Holarchy
namespace LTS

variable {S T A : Type}

/-- Witness that a global action trace is an interleaving of two local
    traces, synchronizing exactly the actions in H. A local label outside
    H may be shared by name, so a deterministic projection is not assumed. -/
inductive Alignment (H : A → Prop) : List A → List A → List A → Prop where
  | nil : Alignment H [] [] []
  | both {a : A} {xs ys zs : List A} :
      H a → Alignment H xs ys zs → Alignment H (a :: xs) (a :: ys) (a :: zs)
  | left {a : A} {xs ys zs : List A} :
      ¬ H a → Alignment H xs ys zs → Alignment H (a :: xs) ys (a :: zs)
  | right {a : A} {xs ys zs : List A} :
      ¬ H a → Alignment H xs ys zs → Alignment H xs (a :: ys) (a :: zs)

theorem sync_runs_split (H : A → Prop) (b : LTS S A) (c : LTS T A)
    {x y : S × T} {w : List A} (run : (syncProduct H b c).Runs x w y) :
    ∃ u v, Alignment H u v w ∧ b.Runs x.1 u y.1 ∧ c.Runs x.2 v y.2 := by
  induction run with
  | nil s =>
    exact ⟨[], [], Alignment.nil, Runs.nil s.1, Runs.nil s.2⟩
  | cons hs _ ih =>
    obtain ⟨u, v, hal, hr1, hr2⟩ := ih
    rcases hs with ⟨hh, hs1, hs2⟩ | ⟨hh, hs1 | hs2⟩
    · exact ⟨_ :: u, _ :: v, Alignment.both hh hal, Runs.cons hs1 hr1, Runs.cons hs2 hr2⟩
    · obtain ⟨hstep, heq⟩ := hs1
      rw [heq] at hr2
      exact ⟨_ :: u, v, Alignment.left hh hal, Runs.cons hstep hr1, hr2⟩
    · obtain ⟨hstep, heq⟩ := hs2
      rw [heq] at hr1
      exact ⟨u, _ :: v, Alignment.right hh hal, hr1, Runs.cons hstep hr2⟩

private theorem sync_left_step (H : A → Prop) (b : LTS S A) (c : LTS T A)
    {s t : S} {p : T} {a : A} (hh : ¬ H a) (hs : b.step s a t) :
    (syncProduct H b c).step (s,p) a (t,p) :=
  Or.inr ⟨hh, Or.inl ⟨hs,rfl⟩⟩

private theorem sync_right_step (H : A → Prop) (b : LTS S A) (c : LTS T A)
    {s : S} {p q : T} {a : A} (hh : ¬ H a) (hs : c.step p a q) :
    (syncProduct H b c).step (s,p) a (s,q) :=
  Or.inr ⟨hh, Or.inr ⟨hs,rfl⟩⟩

theorem sync_runs_join (H : A → Prop) (b : LTS S A) (c : LTS T A)
    {u v w : List A} (al : Alignment H u v w) :
    ∀ {s t : S} {p q : T}, b.Runs s u t → c.Runs p v q →
      (syncProduct H b c).Runs (s,p) w (t,q) := by
  induction al with
  | nil =>
    intro s t p q hr1 hr2
    cases hr1
    cases hr2
    exact Runs.nil _
  | both hh _ ih =>
    intro s t p q hr1 hr2
    cases hr1 with
    | cons hs1 rest1 =>
      cases hr2 with
      | cons hs2 rest2 =>
        exact Runs.cons (Or.inl ⟨hh,hs1,hs2⟩) (ih rest1 rest2)
  | left hh _ ih =>
    intro s t p q hr1 hr2
    cases hr1 with
    | cons hs1 rest1 =>
      exact Runs.cons (sync_left_step H b c (p := p) hh hs1) (ih rest1 hr2)
  | right hh _ ih =>
    intro s t p q hr1 hr2
    cases hr2 with
    | cons hs2 rest2 =>
      exact Runs.cons (sync_right_step H b c (s := s) hh hs2) (ih hr1 rest2)

-- Exact finite-trace characterization of the fixed synchronization product.
theorem sync_trace_iff (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (w : List A) :
    (syncProduct H b c).FiniteTrace w ↔
      ∃ u v, Alignment H u v w ∧ b.FiniteTrace u ∧ c.FiniteTrace v := by
  constructor
  · intro hw
    obtain ⟨x, y, hi, hr⟩ := hw
    obtain ⟨u,v,hal,hr1,hr2⟩ := sync_runs_split H b c hr
    exact ⟨u,v,hal,⟨x.1,y.1,hi.1,hr1⟩,⟨x.2,y.2,hi.2,hr2⟩⟩
  · intro hw
    obtain ⟨u,v,hal,⟨s,t,hi1,hr1⟩,⟨p,q,hi2,hr2⟩⟩ := hw
    exact ⟨(s,p),(t,q),⟨hi1,hi2⟩,sync_runs_join H b c hal hr1 hr2⟩

-- T10 specialized to actual LTS synchronization, not just an assumed relation.
theorem sync_contract (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (k1 k2 whole : Contract (List A))
    (ok1 : k1.Conforms b.FiniteTrace) (ok2 : k2.Conforms c.FiniteTrace)
    (discharge : ∀ u v w, Alignment H u v w → whole.premise w →
      k1.Admits u → k2.Admits v → whole.promise w) :
    whole.Conforms (syncProduct H b c).FiniteTrace := by
  intro w hw ha
  obtain ⟨u,v,hal,hu,hv⟩ := (sync_trace_iff H b c w).mp hw
  exact discharge u v w hal ha (ok1 u hu) (ok2 v hv)

end LTS
end Holarchy
