import FormalSystem.History.Event
import FormalSystem.Examples.History.Timed
import FormalSystem.System.Dynamic.Binding

set_option warningAsError true

namespace Holarchy
namespace BindingExamples

open IntegrationExamples

def graph : GraphBinding temporalModel Bool where
  activeIndividual := fun _ _ => True
  activeRelationship := fun g _ => g = true
  kind := fun _ _ => ()
  endpointRefs := fun g _ => if g then some [(false,none),(true,none)] else none

theorem graph_matches (t : Nat) : graph.Matches (stateAt t).1 t := by
  constructor
  · intro _
    exact Iff.rfl
  · intro _
    change decide (t = 0) = true ↔ t = 0
    simp
  · intro _ _
    rfl
  · intro _ h
    change decide (t = 0) = true at h
    have ht : t = 0 := of_decide_eq_true h
    subst t
    change some [(false,none),(true,none)] =
      RelativeEndpoint.encode (m := temporalModel) (0 : Nat) (some [(false,(0 : Nat)),(true,(0 : Nat))])
    simp [RelativeEndpoint.encode,RelativeEndpoint.normalize_current]

theorem graph_part (t : Nat) (a b : Bool) :
    graph.part (stateAt t).1 a b ↔ temporalModel.part t a b :=
  graph.part_iff (graph_matches t) a b

-- Identical relative endpoints at different anchors do not imply equal
-- absolute timestamps.
theorem relative_anchor_advances :
    RelativeEndpoint.normalize (m := temporalModel) (0 : Nat) (false,(0 : Nat)) =
      RelativeEndpoint.normalize (m := temporalModel) (1 : Nat) (false,(1 : Nat)) := by
  simp only [RelativeEndpoint.normalize_current]

theorem historical_reference_retained :
    RelativeEndpoint.normalize (m := temporalModel) (1 : Nat) (false,(0 : Nat)) =
      (false,some (0 : Nat)) := by
  apply RelativeEndpoint.normalize_other
  change (0 : Nat) ≠ 1
  decide

theorem full_graph_detach_is_not_normal :
    ¬ system.toLTS.step (stateAt 0) (.inl ()) (stateAt 1) := by
  intro h
  have preserved := graph.normal_preserves_graph system
    (graph_matches 0) (graph_matches 1) h
  have before : temporalModel.relationshipExists () (0 : Nat) := rfl
  have after := (preserved.2.1 ()).mp before
  change (1 : Nat) = 0 at after
  omega

-- A conforming action sequence alone does not produce an event occurrence.
def noOccurrences : EventBinding temporalModel Unit (Sum Unit Unit) where
  individual := fun _ => false
  eventClass := ()
  action := fun _ => .inr ()
  occursAt := fun _ _ => False

theorem no_occurrences_well_formed : noOccurrences.WellFormed := by
  intro _ _ h
  exact False.elim h

theorem action_trace_not_event_log :
    system.toLTS.FiniteTrace [Sum.inr ()] ∧
      ¬ noOccurrences.ConformingLog system.toLTS stateAt (0 : Nat) [((),(1 : Nat))] (1 : Nat) := by
  constructor
  · exact recorded_trace
  · intro h
    exact h.1 ((),(1 : Nat)) (by simp)

end BindingExamples
end Holarchy
