import FormalSystem.Control.Feedback
import FormalSystem.Control.Decision

set_option warningAsError true

namespace Holarchy
namespace ControlExamples

-- The plant can remain safe under control, but an environment event
-- may set an unsafe value. A controller cannot suppress that event.
def plant : LTS Bool (Sum Unit Unit) where
  initial := fun s => s = false
  step := fun s a t => match a with
    | .inl _ => t = s
    | .inr _ => t = true

def perfectObservation : ObservationModel Bool Bool where
  compatible := Eq

def controller : FeedbackController Bool Unit Unit Unit Bool where
  initial := fun k _ => ∀ s, k s ↔ s = false
  choose := fun _ _ _ => False
  observe := perfectObservation
  adapt := fun _ _ _ _ => ()

def start : FeedbackState Bool Unit :=
  ⟨false,fun s => s = false,()⟩

theorem start_initial : (controller.toLTS plant).initial start :=
  ⟨rfl,fun _ => Iff.rfl⟩

theorem sound_initial : ∀ z, (controller.toLTS plant).initial z →
    FeedbackController.Sound z := by
  intro z hz
  exact (hz.2 z.actual).mpr hz.1

theorem belief_sound_reachable :
    (controller.toLTS plant).Invariant FeedbackController.Sound :=
  controller.belief_invariant plant sound_initial

-- CE-27: disabling every controllable action cannot exclude an
-- uncontrolled environment transition.
theorem disabled_controls_not_safe :
    (∀ m k u, ¬ controller.choose m k u) ∧
    ¬ (controller.toLTS plant).Invariant (fun z => z.actual = false) := by
  constructor
  · intro _ _ _ h
    exact h
  · intro inv
    obtain ⟨o,z',heq,hs⟩ := controller.environment_step_available plant
      (fun s => ⟨s,rfl⟩) (z := start) (e := ()) (t := true) rfl
    have reachable := LTS.reachable_step (LTS.reachable_initial start_initial) hs
    have bad : true = false := heq.symm.trans (inv z' reachable)
    cases bad

-- CE-28: observing a constant does not reveal the exact state.
def coarseObservation : ObservationModel Bool Unit where
  compatible := fun _ _ => True

theorem ambiguous_observation :
    Belief.condition coarseObservation (fun _ => True) () false ∧
    Belief.condition coarseObservation (fun _ => True) () true :=
  ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩

-- CE-29: universal safety over an empty candidate set is vacuous.
theorem empty_belief_not_robust :
    Belief.StepSafe plant (fun _ => False) (.inl ()) (fun _ => False) ∧
    ¬ Belief.RobustAction plant (fun _ => False) (.inl ())
      (fun _ _ => True) (fun _ => False) := by
  constructor
  · intro _ _ h _
    exact h
  · intro h
    obtain ⟨_,hf⟩ := h.1
    exact hf

def noAuthority : ChoiceSpace Unit where
  candidate := fun _ => True
  feasible := fun _ => True
  authorized := fun _ => False
  compliant := fun _ => True

theorem no_authorized_decision {d : Option Unit} (h : noAuthority.DecisionSound d) :
    d = none :=
  noAuthority.empty_decision_none (fun _ hd => hd.2.2.1) h

-- In this plant the action has two outcomes, so an existential successful
-- run is not a robust plan.
def branching : LTS Bool Unit where
  initial := fun s => s = false
  step := fun _ _ _ => True

theorem possible_not_robust_plan :
    (∃ t, branching.Runs false [()] t ∧ t = true) ∧
    ¬ branching.RobustPlan (fun s => s = true) [()] false := by
  constructor
  · exact ⟨true,LTS.Runs.cons trivial (LTS.Runs.nil true),rfl⟩
  · intro h
    have bad : false = true := h.2 false trivial
    cases bad

-- A nonempty safe controller: only the controllable hold action is enabled.
def holdPlant : LTS Bool (Sum Unit Unit) where
  initial := fun s => s = false
  step := fun s a t => match a with
    | .inl _ => t = s
    | .inr _ => False

def holdController : FeedbackController Bool Unit Unit Unit Bool where
  initial := fun k _ => ∀ s, k s ↔ s = false
  choose := fun _ k _ => ∀ s, k s → s = false
  observe := perfectObservation
  adapt := fun _ _ _ _ => ()

theorem hold_safe :
    (holdController.toLTS holdPlant).Invariant (fun z => z.actual = false) := by
  apply holdController.closed_loop_safe holdPlant (fun s => s = false)
  · intro z hz
    exact (hz.2 z.actual).mpr hz.1
  · intro _ hs
    exact hs
  · intro m k u hc s t hk hs
    have eq : t = s := hs
    exact eq.trans (hc s hk)
  · intro _ _ _ _ hs
    exact False.elim hs

theorem hold_initial : (holdController.toLTS holdPlant).initial start :=
  ⟨rfl,fun _ => Iff.rfl⟩

theorem hold_can_step :
    ∃ (o : Bool) (z' : FeedbackState Bool Unit),
      (holdController.toLTS holdPlant).step start (.inl (),o) z' := by
  apply holdController.chosen_step_available holdPlant (fun s => ⟨s,rfl⟩)
  · rfl
  · intro s hs
    exact hs
  · intro s _
    exact ⟨s,rfl⟩

-- Prediction retains every related successor; conditioning only filters.
example {S A O : Type} (b : LTS S A) (m : ObservationModel S O)
    (k large : Belief S) (a : A) (o : O) (t : S) :
    (Belief.predict b k a t ↔ ∃ s, k s ∧ b.step s a t) ∧
      (Belief.condition m k o t ↔ k t ∧ m.compatible t o) ∧
      (Belief.Includes k large ↔ ∀ s, k s → large s) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

end ControlExamples
end Holarchy
