import FormalSystem.History.Event
import Mathlib.Data.List.Basic
import FormalSystem.Core.Binding

set_option warningAsError true

namespace Holarchy

/-- A bounded evidence claim over one common Model, state trajectory and
    explicit event log. Behavioral conformance cannot create occurrences.
    Neither this certificate nor its projections claim global log
    completeness or validity at unobserved times. -/
structure BoundHistory {m : Model} {G S E A : Type}
    (binding : ConfigurationBinding m G S) (events : EventBinding m E A)
    (behavior : LTS S A) (stateAt : m.Time → S)
    (start : m.Time) (log : List (E × m.Time)) (finish : m.Time) : Prop where
  valid : m.HolarchyValid
  eventWellFormed : events.WellFormed
  conforms : events.ConformingLog behavior stateAt start log finish
  initial : behavior.initial (stateAt start)
  snapshotsMatch : ∀ v, v ∈ start :: (events.actionEntries log).map Prod.snd →
    binding.Matches (stateAt v) v

namespace BoundHistory

variable {m : Model} {G S E A : Type}
variable {binding : ConfigurationBinding m G S} {events : EventBinding m E A}
variable {behavior : LTS S A} {stateAt : m.Time → S}
variable {start finish : m.Time} {log : List (E × m.Time)}

theorem start_matches (h : BoundHistory binding events behavior stateAt start log finish) :
    binding.Matches (stateAt start) start :=
  h.snapshotsMatch start List.mem_cons_self

theorem finish_matches (h : BoundHistory binding events behavior stateAt start log finish) :
    binding.Matches (stateAt finish) finish :=
  h.snapshotsMatch finish h.conforms.2.end_visited

theorem visited_reachable (h : BoundHistory binding events behavior stateAt start log finish)
    {v : m.Time} (hv : v ∈ start :: (events.actionEntries log).map Prod.snd) :
    behavior.Reachable (stateAt v) :=
  h.conforms.2.reachable_visited (LTS.reachable_initial h.initial) v hv

theorem visited_structure (h : BoundHistory binding events behavior stateAt start log finish)
    {v : m.Time} (hv : v ∈ start :: (events.actionEntries log).map Prod.snd) :
    binding.toStructureBinding.Matches (stateAt v) v ∧
      ∀ i, ¬ Relation.TransGen (binding.toStructureBinding.part (stateAt v)) i i :=
  ⟨binding.projected_matches (h.snapshotsMatch v hv),
    binding.projected_acyclic h.valid (h.snapshotsMatch v hv)⟩

theorem event_visited (events : EventBinding m E A) (start : m.Time)
    {log : List (E × m.Time)} {entry : E × m.Time} (he : entry ∈ log) :
    entry.2 ∈ start :: (events.actionEntries log).map Prod.snd := by
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  refine ⟨(events.action entry.1,entry.2),?_,rfl⟩
  exact List.mem_map.mpr ⟨entry,he,rfl⟩

-- Occurrence, active identity, classification and reachable behavioral
-- state are established at the same recorded event time.
theorem event_evidence (h : BoundHistory binding events behavior stateAt start log finish)
    {entry : E × m.Time} (he : entry ∈ log) :
    events.occursAt entry.1 entry.2 ∧
      binding.graph.activeIndividual (binding.configuration (stateAt entry.2))
        (events.individual entry.1) ∧
      binding.metadata.classified (stateAt entry.2)
        (.inl (events.individual entry.1)) events.eventClass ∧
      behavior.Reachable (stateAt entry.2) := by
  have hv := event_visited events start he
  have hm := h.snapshotsMatch entry.2 hv
  obtain ⟨active,classified⟩ := events.log_member_exists h.eventWellFormed h.conforms he
  exact ⟨h.conforms.1 entry he,(hm.1.individuals _).mpr active,
    (hm.2.classifications _ _ active).mpr classified,h.visited_reachable hv⟩

theorem guarantee (h : BoundHistory binding events behavior stateAt start log finish)
    (contract : Contract (List A)) (ok : contract.Conforms behavior.FiniteTrace)
    (premise : contract.premise ((events.actionEntries log).map Prod.fst)) :
    contract.promise ((events.actionEntries log).map Prod.fst) :=
  events.log_guarantee h.conforms h.initial contract ok premise

end BoundHistory

end Holarchy
