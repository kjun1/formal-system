import FormalSystem.Behavior.Observation
import FormalSystem.Behavior.Composition

set_option warningAsError true

namespace Holarchy

/-- The actual state is not available to the policy. The belief and memory
    are the controller's information state. Memory can include a policy
    version; a change to that version is a modeled adaptation. -/
structure FeedbackState (S M : Type) where
  actual : S
  belief : Belief S
  memory : M

-- Soundness is a property of the actual state and its belief, independent of the controller.
def FeedbackState.Sound {S M : Type} (z : FeedbackState S M) : Prop :=
  Belief.Sound z.belief z.actual

/-- A round consists of a plant step, observation, belief update, and
    controller-memory update. The action label is assumed observable.
    Environment steps are not subject to controller choice. -/
structure FeedbackController (S M U E O : Type) where
  initial : Belief S → M → Prop
  choose : M → Belief S → U → Prop
  observe : ObservationModel S O
  adapt : M → Belief S → Sum U E → O → M

namespace FeedbackController

variable {S M U E O : Type}

def gate (c : FeedbackController S M U E O)
    (z : FeedbackState S M) : Sum U E → Prop
  | .inl u => c.choose z.memory z.belief u
  | .inr _ => True

def toLTS (c : FeedbackController S M U E O) (plant : LTS S (Sum U E)) :
    LTS (FeedbackState S M) (Sum U E × O) where
  initial := fun z => plant.initial z.actual ∧ c.initial z.belief z.memory
  step := fun z ao z' =>
    c.gate z ao.1 ∧ plant.step z.actual ao.1 z'.actual ∧
      c.observe.compatible z'.actual ao.2 ∧
      z'.belief = Belief.update plant c.observe z.belief ao.1 ao.2 ∧
      z'.memory = c.adapt z.memory z'.belief ao.1 ao.2

theorem step_sound (c : FeedbackController S M U E O) (plant : LTS S (Sum U E))
    {z z' : FeedbackState S M} {ao : Sum U E × O}
    (hk : FeedbackState.Sound z) (hs : (c.toLTS plant).step z ao z') : FeedbackState.Sound z' := by
  change z'.belief z'.actual
  rw [hs.2.2.2.1]
  exact Belief.update_sound plant c.observe hk hs.2.1 hs.2.2.1

theorem belief_invariant (c : FeedbackController S M U E O) (plant : LTS S (Sum U E))
    (base : ∀ z, (c.toLTS plant).initial z → FeedbackState.Sound z) :
    (c.toLTS plant).Invariant FeedbackState.Sound := by
  apply LTS.invariant_induction base
  intro z ao z' hk hs
  exact c.step_sound plant hk hs

-- Safety requires both the permitted control choices and the uncontrolled
-- environment transitions to preserve the required state predicate.
theorem closed_loop_safe (c : FeedbackController S M U E O) (plant : LTS S (Sum U E))
    (safe : S → Prop)
    (baseBelief : ∀ z, (c.toLTS plant).initial z → FeedbackState.Sound z)
    (baseSafe : ∀ s, plant.initial s → safe s)
    (controlSafe : ∀ m k u, c.choose m k u →
      Belief.StepSafe plant k (.inl u) safe)
    (envSafe : ∀ s e t, safe s → plant.step s (.inr e) t → safe t) :
    (c.toLTS plant).Invariant (fun z => safe z.actual) := by
  have both : (c.toLTS plant).Invariant (fun z => FeedbackState.Sound z ∧ safe z.actual) := by
    apply LTS.invariant_induction
    · intro z hz
      exact ⟨baseBelief z hz,baseSafe z.actual hz.1⟩
    · intro z ao z' hz hs
      refine ⟨c.step_sound plant hz.1 hs,?_⟩
      obtain ⟨a,o⟩ := ao
      cases a with
      | inl u =>
        exact controlSafe z.memory z.belief u hs.1 z.actual z'.actual hz.1 hs.2.1
      | inr e =>
        exact envSafe z.actual e z'.actual hz.2 hs.2.1
  exact fun z hz => (both z hz).2

-- Observation totality is a separate model premise. Under it, an
-- environment transition has a closed-loop extension, regardless of policy.
theorem environment_step_available (c : FeedbackController S M U E O)
    (plant : LTS S (Sum U E)) (obsTotal : ∀ s, ∃ o, c.observe.compatible s o)
    {z : FeedbackState S M} {e : E} {t : S}
    (hs : plant.step z.actual (.inr e) t) :
    ∃ (o : O) (z' : FeedbackState S M),
      z'.actual = t ∧ (c.toLTS plant).step z (.inr e,o) z' := by
  obtain ⟨o,ho⟩ := obsTotal t
  let k := Belief.update plant c.observe z.belief (.inr e) o
  let z' : FeedbackState S M := ⟨t,k,c.adapt z.memory k (.inr e) o⟩
  exact ⟨o,z',rfl,trivial,hs,ho,rfl,rfl⟩

theorem chosen_step_available (c : FeedbackController S M U E O)
    (plant : LTS S (Sum U E)) (obsTotal : ∀ s, ∃ o, c.observe.compatible s o)
    {z : FeedbackState S M} {u : U}
    (hk : FeedbackState.Sound z) (choice : c.choose z.memory z.belief u)
    (enabled : Belief.EnabledForAll plant z.belief (.inl u)) :
    ∃ (o : O) (z' : FeedbackState S M),
      (c.toLTS plant).step z (.inl u,o) z' := by
  obtain ⟨t,ht⟩ := enabled z.actual hk
  obtain ⟨o,ho⟩ := obsTotal t
  let k := Belief.update plant c.observe z.belief (.inl u) o
  let z' : FeedbackState S M := ⟨t,k,c.adapt z.memory k (.inl u) o⟩
  exact ⟨o,z',choice,ht,ho,rfl,rfl⟩

-- This proves one-step nonblocking, not eventual scheduling or termination.
theorem nonblocking (c : FeedbackController S M U E O) (plant : LTS S (Sum U E))
    (obsTotal : ∀ s, ∃ o, c.observe.compatible s o)
    (beliefSound : (c.toLTS plant).Invariant FeedbackState.Sound)
    (available : ∀ z, (c.toLTS plant).Reachable z →
      ∃ u, c.choose z.memory z.belief u ∧ Belief.EnabledForAll plant z.belief (.inl u)) :
    ∀ z, (c.toLTS plant).Reachable z →
      ∃ ao z', (c.toLTS plant).step z ao z' := by
  intro z hz
  obtain ⟨u,hc,he⟩ := available z hz
  obtain ⟨o,z',hs⟩ := c.chosen_step_available plant obsTotal (beliefSound z hz) hc he
  exact ⟨(.inl u,o),z',hs⟩

-- The memory update may select a new policy version. An explicit
-- permitted-memory condition is preserved only when the update respects it.
theorem adaptation_invariant (c : FeedbackController S M U E O)
    (plant : LTS S (Sum U E)) (valid : M → Prop)
    (base : ∀ k m, c.initial k m → valid m)
    (closed : ∀ m k a o, valid m → valid (c.adapt m k a o)) :
    (c.toLTS plant).Invariant (fun z => valid z.memory) := by
  apply LTS.invariant_induction
  · intro z hz
    exact base z.belief z.memory hz.2
  · intro z ao z' hz hs
    rw [hs.2.2.2.2]
    exact closed z.memory z'.belief ao.1 ao.2 hz

-- Projection of the closed loop to plant actions is a strong simulation.
-- No closed-loop transition invents a plant transition.
theorem plant_simulation (c : FeedbackController S M U E O) (plant : LTS S (Sum U E)) :
    LTS.Simulation (LTS.relabel (c.toLTS plant) Prod.fst) plant
      (fun z s => z.actual = s) := by
  constructor
  · intro z hz
    exact ⟨z.actual,hz.1,rfl⟩
  · intro z s a z' hr hs
    obtain ⟨ao,heq,ht⟩ := hs
    subst s
    subst a
    exact ⟨z'.actual,ht.2.1,rfl⟩

theorem plant_trace_refinement (c : FeedbackController S M U E O)
    (plant : LTS S (Sum U E)) :
    (LTS.relabel (c.toLTS plant) Prod.fst).TraceRefines plant :=
  (c.plant_simulation plant).trace_refines

end FeedbackController
end Holarchy
