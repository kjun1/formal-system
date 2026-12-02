import FormalSystem.EventBinding
import FormalSystem.IntegrationExamples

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
  · intro q h
    change decide (t = 0) = true at h
    have ht : t = 0 := of_decide_eq_true h
    subst t
    change some [(false,none),(true,none)] =
      RelativeEndpoint.encode (m := temporalModel) 0 (some [(false,0),(true,0)])
    simp [RelativeEndpoint.encode,RelativeEndpoint.normalize_current]

theorem graph_part (t : Nat) (a b : Bool) :
    graph.part (stateAt t).1 a b ↔ temporalModel.part t a b :=
  graph.part_iff (graph_matches t) a b

-- Identical relative endpoints at different anchors do not imply equal
-- absolute timestamps.
theorem relative_anchor_advances :
    RelativeEndpoint.normalize (m := temporalModel) (0 : Nat) (false,0) =
      RelativeEndpoint.normalize (m := temporalModel) (1 : Nat) (false,1) := by
  rw [RelativeEndpoint.normalize_current,RelativeEndpoint.normalize_current]

theorem historical_reference_retained :
    RelativeEndpoint.normalize (m := temporalModel) (1 : Nat) (false,0) =
      (false,some 0) := by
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
      ¬ noOccurrences.ConformingLog system.toLTS stateAt (0 : Nat) [((),1)] (1 : Nat) := by
  constructor
  · exact recorded_trace
  · intro h
    exact h.1 ((),1) (by simp)

end BindingExamples
end Holarchy
