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

end LTS
end Holarchy
