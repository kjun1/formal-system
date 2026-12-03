import FormalSystem.History.Bound
import FormalSystem.Examples.Integration.StorageEvidence
import FormalSystem.Examples.History.Binding

set_option warningAsError true

namespace Holarchy
namespace IntegratedStorage

def fullBinding : ConfigurationBinding core Unit ControlState where
  configuration := fun _ => ()
  graph := graph
  metadata :=
    { classified := fun z x k => metadata.classified z.actual x k
      attrValue := fun a z x => metadata.attrValue a z.actual x }

theorem full_matches (t : Nat) : fullBinding.Matches (stateAt t) t := by
  refine ⟨graph_matches t,?_⟩
  constructor
  · exact (metadata_matches t).classifications
  · exact (metadata_matches t).attributes

theorem full_history :
    BoundHistory fullBinding writeEvent closedLoop stateAt
      (0 : Nat) eventLog (1 : Nat) :=
  ⟨core_valid,event_wellFormed,recorded_run,start_initial,fun v _ => full_matches v⟩

theorem full_event :
    writeEvent.occursAt () (1 : Nat) ∧
      fullBinding.graph.activeIndividual
        (fullBinding.configuration (stateAt (1 : Nat))) Node.writeEvent ∧
      fullBinding.metadata.classified (stateAt (1 : Nat)) (.inl Node.writeEvent) () ∧
      closedLoop.Reachable (stateAt (1 : Nat)) :=
  full_history.event_evidence (entry := ((),(1 : Nat))) (by simp [eventLog])

-- Identified relationships remain fixed while the storage attribute
-- changes. The common binding does not conflate graph and full state.
theorem fixed_graph_changed_attribute :
    fullBinding.configuration (stateAt (0 : Nat)) =
      fullBinding.configuration (stateAt (1 : Nat)) ∧
      core.attrValue false (.inl Node.storage) (0 : Nat) = some false ∧
      core.attrValue false (.inl Node.storage) (1 : Nat) = some true := by
  exact ⟨rfl,rfl,rfl⟩

theorem full_history_guarantee : traceGuarantee [writeLabel] :=
  full_history.guarantee contract trace_conforms trivial

end IntegratedStorage

namespace BindingExamples

open IntegrationExamples

def fullBinding : ConfigurationBinding temporalModel Bool
    (DynamicState Bool (fun _ => Unit)) where
  configuration := Sigma.fst
  graph := graph
  metadata := ⟨fun _ _ _ => False,fun _ _ _ => none⟩

theorem full_matches (t : Nat) : fullBinding.Matches (stateAt t) t :=
  ⟨graph_matches t,⟨fun _ _ _ => Iff.rfl,fun _ _ _ => rfl⟩⟩

-- Matching snapshots at all times and a conforming action run are
-- insufficient when the event occurrence evidence is absent.
theorem trace_and_snapshots_not_bound_history :
    system.toLTS.FiniteTrace [Sum.inr ()] ∧
      (∀ t : Nat, fullBinding.Matches (stateAt t) t) ∧
      ¬ BoundHistory fullBinding noOccurrences system.toLTS stateAt
        (0 : Nat) [((),(1 : Nat))] (1 : Nat) := by
  refine ⟨recorded_trace,full_matches,?_⟩
  intro h
  exact action_trace_not_event_log.2 h.conforms

end BindingExamples

end Holarchy
