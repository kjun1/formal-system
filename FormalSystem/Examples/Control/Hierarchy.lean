import FormalSystem.HierarchicalControl
import FormalSystem.Examples.Control.Feedback

set_option warningAsError true

namespace Holarchy
namespace HierarchicalControlExamples

-- The existing lower controller rejects all controllable actions.
def lower : ControlHierarchy ControlExamples.plant :=
  (ControlHierarchy.base ControlExamples.plant).addLayer
    ControlExamples.controller (fun s => ⟨s,rfl⟩)

def upperController : FeedbackController lower.State Unit Unit Unit Unit where
  initial := fun _ _ => True
  choose := fun _ _ _ => True
  observe := ⟨fun _ _ => True⟩
  adapt := fun _ _ _ _ => ()

theorem upper_obs_total (s : lower.State) :
    ∃ o, upperController.observe.compatible s o :=
  ⟨(),trivial⟩

def upper : ControlHierarchy ControlExamples.plant :=
  lower.addLayer upperController upper_obs_total

def start : upper.State :=
  ⟨ControlExamples.start,fun _ => True,()⟩

theorem start_initial : upper.behavior.initial start := by
  change (ControlExamples.controller.toLTS ControlExamples.plant).initial
    ControlExamples.start ∧ True
  exact ⟨ControlExamples.start_initial,trivial⟩

theorem lower_refuses (x y : lower.State) :
    ¬ lower.behavior.step x (.inl ()) y := by
  intro h
  change ∃ ao : Sum Unit Unit × Bool, ao.1 = .inl () ∧
    (ControlExamples.controller.toLTS ControlExamples.plant).step x ao y at h
  obtain ⟨ao,he,hs⟩ := h
  have gate := hs.1
  rw [he] at gate
  exact gate

-- An upper choice cannot bypass a lower rejection.
theorem upper_cannot_override :
    upperController.choose start.memory start.belief () ∧
      ¬ (∃ y, upper.behavior.step start (.inl ()) y) := by
  constructor
  · trivial
  · intro h
    obtain ⟨_,t,hs⟩ :=
      (lower.layer_available_iff upperController upper_obs_total start ()).mp h
    exact lower_refuses start.actual t hs

-- Despite conflicting policies, uncontrollable transitions propagate
-- through both layers, with the original plant outcome intact.
theorem environment_survives :
    ∃ y, upper.behavior.step start (.inr ()) y ∧ upper.actual y = true :=
  upper.environmentLift start () true rfl

theorem environment_can_break_safety :
    ¬ upper.behavior.Invariant (fun x => upper.actual x = false) := by
  intro inv
  obtain ⟨y,hs,he⟩ := environment_survives
  have reachable := LTS.reachable_step (LTS.reachable_initial start_initial) hs
  have bad : true = false := he.symm.trans (inv y reachable)
  cases bad

theorem upper_refines_plant :
    upper.behavior.TraceRefines ControlExamples.plant :=
  upper.trace_refines

end HierarchicalControlExamples
end Holarchy
