import FormalSystem.History.Event
import Mathlib.Data.List.Basic

set_option warningAsError true

namespace Holarchy

/-- A single state view supplies the graph and metadata of the same Core
    slice. The configuration projection need not be injective: attributes
    and classifications may change without a structural reconfiguration. -/
structure ConfigurationBinding (m : Model) (G S : Type) where
  configuration : S → G
  graph : GraphBinding m G
  metadata : MetadataBinding m S

namespace ConfigurationBinding

variable {m : Model} {G S : Type}

def Matches (b : ConfigurationBinding m G S) (s : S) (t : m.Time) : Prop :=
  b.graph.Matches (b.configuration s) t ∧ b.metadata.Matches s t

def toStructureBinding (b : ConfigurationBinding m G S) : StructureBinding m S where
  active s := b.graph.activeIndividual (b.configuration s)
  part s := b.graph.part (b.configuration s)

theorem projected_matches (b : ConfigurationBinding m G S)
    {s : S} {t : m.Time} (h : b.Matches s t) :
    b.toStructureBinding.Matches s t :=
  b.graph.projected_matches h.1

theorem projected_acyclic (b : ConfigurationBinding m G S)
    (valid : m.HolarchyValid) {s : S} {t : m.Time} (h : b.Matches s t) :
    ∀ i, ¬ Path (b.toStructureBinding.part s) i i :=
  b.toStructureBinding.matches_acyclic valid (b.projected_matches h)

-- Endpoint existence uses the endpoint's own time, not the time anchor
-- of the relationship slice.
theorem endpoint_exists_at_reference (b : ConfigurationBinding m G S)
    (wf : m.WellFormed) {s : S} {t : m.Time} (h : b.Matches s t)
    {q : m.Relationship} (active : b.graph.activeRelationship (b.configuration s) q)
    {refs : List (RelativeEndpoint m)}
    (ends : b.graph.endpointRefs (b.configuration s) q = some refs)
    {e : RelativeEndpoint m} (member : e ∈ refs) :
    m.individualExists (RelativeEndpoint.resolve (m := m) t e).1
      (RelativeEndpoint.resolve (m := m) t e).2 := by
  have decoded := b.graph.endpoint_roundtrip h.1 active
  rw [ends] at decoded
  have exactEnds : m.endpoints q t =
      some (refs.map (RelativeEndpoint.resolve (m := m) t)) := decoded.symm
  exact wf.endpointExistence q t _ ((h.1.relationships q).mp active)
    exactEnds _ (List.mem_map.mpr ⟨e,member,rfl⟩)

theorem same_configuration_preserves_identities (b : ConfigurationBinding m G S)
    {s u : S} {t v : m.Time} (hs : b.Matches s t) (hu : b.Matches u v)
    (eq : b.configuration s = b.configuration u) :
    (∀ i, m.individualExists i t ↔ m.individualExists i v) ∧
      (∀ q, m.relationshipExists q t ↔ m.relationshipExists q v) := by
  constructor
  · intro i
    rw [← hs.1.individuals i, ← hu.1.individuals i, eq]
  · intro q
    rw [← hs.1.relationships q, ← hu.1.relationships q, eq]

theorem attribute_exact (b : ConfigurationBinding m G S)
    {s : S} {t : m.Time} (h : b.Matches s t)
    (a : m.Attribute) {x : Sum m.Individual m.Relationship} (active : m.existsAt x t) :
    b.metadata.attrValue a s x = m.attrValue a x t :=
  h.2.attributes a x active

end ConfigurationBinding

namespace TimedRun

variable {m : Model} {S A : Type} {b : LTS S A} {stateAt : m.Time → S}
variable {t u : m.Time} {entries : List (A × m.Time)}

-- A recorded finite run constrains the observed start and target times.
-- It does not constrain unobserved intermediate physical times.
theorem end_visited (run : TimedRun m b stateAt t entries u) :
    u ∈ t :: entries.map Prod.snd := by
  induction run with
  | nil t => exact List.mem_cons_self
  | cons _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem reachable_visited (run : TimedRun m b stateAt t entries u) :
    b.Reachable (stateAt t) →
      ∀ v, v ∈ t :: entries.map Prod.snd → b.Reachable (stateAt v) := by
  induction run with
  | nil t =>
    intro hr v hv
    have he : v = t := by simpa using hv
    subst v
    exact hr
  | @cons t next u a tail _ _ hs _ ih =>
    intro hr v hv
    rcases List.mem_cons.mp hv with he | hm
    · subst v
      exact hr
    · exact ih (LTS.reachable_step hr hs) v hm

end TimedRun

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
      ∀ i, ¬ Path (binding.toStructureBinding.part (stateAt v)) i i :=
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
