import FormalSystem.Behavior.Simulation

set_option warningAsError true

namespace Holarchy
namespace LTS

variable {S T S' T' A B : Type}

/-- Fixed synchronization set H. Outside H, exactly one participant takes a step.
    Independent state carriers are assumed; shared state needs a separate consistency model. -/
def syncProduct (H : A → Prop) (b : LTS S A) (c : LTS T A) :
    LTS (S × T) A where
  initial := fun x => b.initial x.1 ∧ c.initial x.2
  step := fun x a y =>
    (H a ∧ b.step x.1 a y.1 ∧ c.step x.2 a y.2) ∨
    (¬ H a ∧
      ((b.step x.1 a y.1 ∧ y.2 = x.2) ∨
       (c.step x.2 a y.2 ∧ y.1 = x.1)))

def ProdRel (R : S → S' → Prop) (Q : T → T' → Prop)
    (x : S × T) (y : S' × T') : Prop :=
  R x.1 y.1 ∧ Q x.2 y.2

-- Simulation is a precongruence for this fixed synchronization operator.
theorem simulation_sync (H : A → Prop)
    {b : LTS S A} {c : LTS T A} {b' : LTS S' A} {c' : LTS T' A}
    {R : S → S' → Prop} {Q : T → T' → Prop}
    (h : Simulation b b' R) (k : Simulation c c' Q) :
    Simulation (syncProduct H b c) (syncProduct H b' c') (ProdRel R Q) := by
  constructor
  · intro x hx
    obtain ⟨u, hu, hr⟩ := h.initialMatch x.1 hx.1
    obtain ⟨v, hv, hq⟩ := k.initialMatch x.2 hx.2
    exact ⟨(u,v), ⟨hu,hv⟩, ⟨hr,hq⟩⟩
  · intro x y a x' hr hs
    rcases hs with ⟨hh, hs1, hs2⟩ | ⟨hh, hs1 | hs2⟩
    · obtain ⟨u, hu, hr'⟩ := h.stepMatch x.1 y.1 a x'.1 hr.1 hs1
      obtain ⟨v, hv, hq'⟩ := k.stepMatch x.2 y.2 a x'.2 hr.2 hs2
      exact ⟨(u,v), Or.inl ⟨hh,hu,hv⟩, ⟨hr',hq'⟩⟩
    · obtain ⟨hs1, heq⟩ := hs1
      obtain ⟨u, hu, hr'⟩ := h.stepMatch x.1 y.1 a x'.1 hr.1 hs1
      have hq' : Q x'.2 y.2 := by
        rw [heq]
        exact hr.2
      exact ⟨(u,y.2), Or.inr ⟨hh, Or.inl ⟨hu,rfl⟩⟩, ⟨hr',hq'⟩⟩
    · obtain ⟨hs2, heq⟩ := hs2
      obtain ⟨v, hv, hq'⟩ := k.stepMatch x.2 y.2 a x'.2 hr.2 hs2
      have hr' : R x'.1 y.1 := by
        rw [heq]
        exact hr.1
      exact ⟨(y.1,v), Or.inr ⟨hh, Or.inr ⟨hv,rfl⟩⟩, ⟨hr',hq'⟩⟩

-- T9: the product of local bisimulations is a bisimulation.
theorem bisimulation_sync (H : A → Prop)
    {b : LTS S A} {c : LTS T A} {b' : LTS S' A} {c' : LTS T' A}
    {R : S → S' → Prop} {Q : T → T' → Prop}
    (h : Bisimulation b b' R) (k : Bisimulation c c' Q) :
    Bisimulation (syncProduct H b c) (syncProduct H b' c') (ProdRel R Q) :=
  ⟨simulation_sync H h.forward k.forward, simulation_sync H h.backward k.backward⟩

theorem bisimilar_sync (H : A → Prop)
    {b : LTS S A} {c : LTS T A} {b' : LTS S' A} {c' : LTS T' A}
    (h : b.Bisimilar b') (k : c.Bisimilar c') :
    (syncProduct H b c).Bisimilar (syncProduct H b' c') := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨Q, hQ⟩ := k
  exact ⟨ProdRel R Q, bisimulation_sync H hR hQ⟩

theorem simulates_sync (H : A → Prop)
    {b : LTS S A} {c : LTS T A} {b' : LTS S' A} {c' : LTS T' A}
    (h : b.Simulates b') (k : c.Simulates c') :
    (syncProduct H b c).Simulates (syncProduct H b' c') := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨Q, hQ⟩ := k
  exact ⟨ProdRel R Q, simulation_sync H hR hQ⟩

-- Trace decomposition and composition.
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

-- Action relabeling and hiding.
/-- Relabeling retains transitions and their endpoints, including hidden ones. -/
def relabel (b : LTS S A) (f : A → B) : LTS S B where
  initial := b.initial
  step := fun s l t => ∃ a, f a = l ∧ b.step s a t

def hide (b : LTS S A) (hidden : A → Bool) : LTS S (Option A) :=
  relabel b (fun a => if hidden a then none else some a)

theorem simulation_relabel {b : LTS S A} {c : LTS T A}
    {R : S → T → Prop} (sim : Simulation b c R) (f : A → B) :
    Simulation (relabel b f) (relabel c f) R := by
  constructor
  · exact sim.initialMatch
  · intro s t l s' hr hs
    obtain ⟨a, ha, hs'⟩ := hs
    obtain ⟨t', ht, hr'⟩ := sim.stepMatch s t a s' hr hs'
    exact ⟨t', ⟨a,ha,ht⟩, hr'⟩

theorem bisimulation_relabel {b : LTS S A} {c : LTS T A}
    {R : S → T → Prop} (h : Bisimulation b c R) (f : A → B) :
    Bisimulation (relabel b f) (relabel c f) R :=
  ⟨simulation_relabel h.forward f, simulation_relabel h.backward f⟩

theorem bisimilar_hide {b : LTS S A} {c : LTS T A}
    (h : b.Bisimilar c) (hidden : A → Bool) :
    (hide b hidden).Bisimilar (hide c hidden) := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, bisimulation_relabel hR (fun a => if hidden a then none else some a)⟩

-- Relabeling hides distinctions in the action sequence, not in the
-- states reached by that sequence.
theorem relabel_runs_lift {S A B : Type} (b : LTS S A) (f : A → B)
    {s t : S} {w : List B} (h : (relabel b f).Runs s w t) :
    ∃ v, b.Runs s v t ∧ v.map f = w := by
  induction h with
  | nil s => exact ⟨[],Runs.nil s,rfl⟩
  | cons hs _ ih =>
    obtain ⟨a,ha,hs'⟩ := hs
    obtain ⟨v,hv,he⟩ := ih
    exact ⟨a :: v,Runs.cons hs' hv,by simp [ha,he]⟩

theorem relabel_invariant {S A B : Type} (b : LTS S A) (f : A → B)
    {p : S → Prop} (inv : b.Invariant p) :
    (relabel b f).Invariant p := by
  intro s hs
  obtain ⟨i,w,hi,hr⟩ := hs
  obtain ⟨v,hv,_⟩ := relabel_runs_lift b f hr
  exact inv s ⟨i,v,hi,hv⟩

end LTS
end Holarchy
