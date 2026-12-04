import FormalSystem.Behavior.LTS
import Mathlib.Logic.Relation

set_option warningAsError true

namespace Holarchy
namespace LTS

section

variable {S T U A : Type}

/-- Forward strong simulation, including initial-state coverage. -/
structure Simulation (b : LTS S A) (c : LTS T A) (R : S → T → Prop) : Prop where
  initialMatch : ∀ s, b.initial s → ∃ t, c.initial t ∧ R s t
  stepMatch : ∀ s t a s', R s t → b.step s a s' →
    ∃ t', c.step t a t' ∧ R s' t'

/-- Both directions use the same relation, not two unrelated simulations. -/
structure Bisimulation (b : LTS S A) (c : LTS T A) (R : S → T → Prop) : Prop where
  forward : Simulation b c R
  backward : Simulation c b (flip R)

def Simulates (b : LTS S A) (c : LTS T A) : Prop :=
  ∃ R, Simulation b c R

def Bisimilar (b : LTS S A) (c : LTS T A) : Prop :=
  ∃ R, Bisimulation b c R

-- Simulation laws and preservation.
theorem Simulation.refl (b : LTS S A) : Simulation b b (fun s t => s = t) := by
  constructor
  · intro s hs
    exact ⟨s, hs, rfl⟩
  · intro s t a s' h hs
    subst t
    exact ⟨s', hs, rfl⟩

theorem Simulation.trans {b : LTS S A} {c : LTS T A} {d : LTS U A}
    {R : S → T → Prop} {Q : T → U → Prop}
    (h : Simulation b c R) (k : Simulation c d Q) :
    Simulation b d (Relation.Comp R Q) := by
  constructor
  · intro s hs
    obtain ⟨t, ht, hr⟩ := h.initialMatch s hs
    obtain ⟨u, hu, hq⟩ := k.initialMatch t ht
    exact ⟨u, hu, t, hr, hq⟩
  · intro s u a s' hrel hs
    obtain ⟨t, hr, hq⟩ := hrel
    obtain ⟨t', ht, hr'⟩ := h.stepMatch s t a s' hr hs
    obtain ⟨u', hu, hq'⟩ := k.stepMatch t u a t' hq ht
    exact ⟨u', hu, t', hr', hq'⟩

-- Compose functional simulations without losing the abstraction map.
theorem functional_simulation_comp {S T U A : Type}
    {b : LTS S A} {c : LTS T A} {d : LTS U A}
    {f : S → T} {g : T → U}
    (h : Simulation b c (fun s t => f s = t))
    (k : Simulation c d (fun t u => g t = u)) :
    Simulation b d (fun s u => g (f s) = u) := by
  simpa only [Relation.fun_eq_comp] using h.trans k

theorem Simulation.match_run {b : LTS S A} {c : LTS T A}
    {R : S → T → Prop} (sim : Simulation b c R)
    {s u : S} {w : List A} (run : b.Runs s w u) :
    ∀ t : T, R s t → ∃ v, c.Runs t w v ∧ R u v := by
  induction run with
  | nil s =>
    intro t hr
    exact ⟨t, Runs.nil t, hr⟩
  | cons hs _ ih =>
    intro t hr
    obtain ⟨t', ht, hr'⟩ := sim.stepMatch _ t _ _ hr hs
    obtain ⟨v, hv, hrv⟩ := ih t' hr'
    exact ⟨v, Runs.cons ht hv, hrv⟩

-- T8: simulation implies inclusion of finite action traces.
theorem Simulation.trace_refines {b : LTS S A} {c : LTS T A}
    {R : S → T → Prop} (sim : Simulation b c R) : b.TraceRefines c := by
  intro w hw
  obtain ⟨s, u, hi, run⟩ := hw
  obtain ⟨t, ht, hr⟩ := sim.initialMatch s hi
  obtain ⟨v, hv, _⟩ := sim.match_run run t hr
  exact ⟨t, v, ht, hv⟩

-- State predicates require an explicit preservation premise in addition to simulation.
theorem Simulation.invariant_transfer {b : LTS S A} {c : LTS T A}
    {R : S → T → Prop} (sim : Simulation b c R)
    {p : S → Prop} {q : T → Prop}
    (pres : ∀ s t, R s t → q t → p s)
    (inv : c.Invariant q) : b.Invariant p := by
  intro u hu
  obtain ⟨s, w, hi, run⟩ := hu
  obtain ⟨t, ht, hr⟩ := sim.initialMatch s hi
  obtain ⟨v, hv, hrv⟩ := sim.match_run run t hr
  exact pres u v hrv (inv v ⟨t, w, ht, hv⟩)

-- Bisimilarity and trace equivalence.
theorem Bisimilar.refl (b : LTS S A) : b.Bisimilar b := by
  refine ⟨fun s t => s = t, Simulation.refl b, ?_⟩
  constructor
  · intro t ht
    exact ⟨t, ht, rfl⟩
  · intro t s a t' h ht
    subst s
    exact ⟨t', ht, rfl⟩

theorem Bisimilar.symm {b : LTS S A} {c : LTS T A}
    (h : b.Bisimilar c) : c.Bisimilar b := by
  obtain ⟨R, hR⟩ := h
  exact ⟨flip R, hR.backward, hR.forward⟩

theorem Bisimilar.trans {b : LTS S A} {c : LTS T A} {d : LTS U A}
    (h : b.Bisimilar c) (k : c.Bisimilar d) : b.Bisimilar d := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨Q, hQ⟩ := k
  refine ⟨Relation.Comp R Q, hR.forward.trans hQ.forward, ?_⟩
  change Simulation d b (flip (Relation.Comp R Q))
  rw [Relation.flip_comp]
  exact hQ.backward.trans hR.backward

theorem Bisimilar.trace_iff {b : LTS S A} {c : LTS T A}
    (h : b.Bisimilar c) (w : List A) :
    b.FiniteTrace w ↔ c.FiniteTrace w := by
  obtain ⟨R, hR⟩ := h
  exact ⟨hR.forward.trace_refines w, hR.backward.trace_refines w⟩

end

section

variable {S T A : Type}

/-- The same transition rules, initialized at the actual cutover state. -/
def atState (b : LTS S A) (s : S) : LTS S A where
  initial := fun u => u = s
  step := b.step

-- Runtime substitution needs a related cutover state, not just model equivalence.
theorem bisimulation_at_states {b : LTS S A} {c : LTS T A}
    {rel : S → T → Prop} (h : Bisimulation b c rel)
    {s : S} {t : T} (hs : rel s t) :
    Bisimulation (b.atState s) (c.atState t) rel := by
  constructor
  · constructor
    · intro u hu
      change u = s at hu
      subst u
      exact ⟨t, rfl, hs⟩
    · exact h.forward.stepMatch
  · constructor
    · intro v hv
      change v = t at hv
      subst v
      exact ⟨s, rfl, hs⟩
    · exact h.backward.stepMatch

theorem cutover_trace_iff {b : LTS S A} {c : LTS T A}
    {rel : S → T → Prop} (h : Bisimulation b c rel)
    {s : S} {t : T} (hs : rel s t) (w : List A) :
    (b.atState s).FiniteTrace w ↔ (c.atState t).FiniteTrace w :=
  Bisimilar.trace_iff ⟨rel, bisimulation_at_states h hs⟩ w

end

end LTS

end Holarchy
