import FormalSystem.History.Timed
import FormalSystem.Semantics.Contract

set_option warningAsError true

namespace Holarchy

namespace TimedRun

variable {m : Model} {S A : Type} {b : LTS S A} {stateAt : m.Time → S}
variable {t u : m.Time} {entries : List (A × m.Time)}

theorem contract_of_run (run : TimedRun m b stateAt t entries u)
    (initial : b.initial (stateAt t)) (c : Contract (List A))
    (conforms : c.Conforms b.FiniteTrace)
    (premise : c.premise (entries.map Prod.fst)) :
    c.promise (entries.map Prod.fst) :=
  conforms _ (run.initial_trace initial) premise

end TimedRun

-- Events are Individuals with an event classification and occurrence
-- semantics. A recorded action label is not itself an occurrence.
structure EventBinding (m : Model) (E A : Type) where
  individual : E → m.Individual
  eventClass : m.Classification
  action : E → A
  occursAt : E → m.Time → Prop

namespace EventBinding

variable {m : Model} {E A S : Type}

def WellFormed (b : EventBinding m E A) : Prop :=
  ∀ e t, b.occursAt e t →
    m.individualExists (b.individual e) t ∧
    m.classified (.inl (b.individual e)) b.eventClass t

def actionEntries (b : EventBinding m E A) (log : List (E × m.Time)) :
    List (A × m.Time) :=
  log.map (fun e => (b.action e.1,e.2))

theorem event_visited (events : EventBinding m E A) (start : m.Time)
    {log : List (E × m.Time)} {entry : E × m.Time} (he : entry ∈ log) :
    entry.2 ∈ start :: (events.actionEntries log).map Prod.snd := by
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  refine ⟨(events.action entry.1,entry.2),?_,rfl⟩
  exact List.mem_map.mpr ⟨entry,he,rfl⟩

-- The occurrence premise is supplied separately from behavioral
-- conformance. This is an instantaneous, strictly ordered event profile.
def ConformingLog (b : EventBinding m E A) (behavior : LTS S A)
    (stateAt : m.Time → S) (t : m.Time) (log : List (E × m.Time)) (u : m.Time) : Prop :=
  (∀ e ∈ log, b.occursAt e.1 e.2) ∧
    TimedRun m behavior stateAt t (b.actionEntries log) u

theorem log_member_exists (b : EventBinding m E A)
    (wf : b.WellFormed) {behavior : LTS S A} {stateAt : m.Time → S}
    {t u : m.Time} {log : List (E × m.Time)}
    (h : b.ConformingLog behavior stateAt t log u)
    {e : E × m.Time} (he : e ∈ log) :
    m.individualExists (b.individual e.1) e.2 ∧
      m.classified (.inl (b.individual e.1)) b.eventClass e.2 :=
  wf e.1 e.2 (h.1 e he)

theorem log_trace (b : EventBinding m E A)
    {behavior : LTS S A} {stateAt : m.Time → S}
    {t u : m.Time} {log : List (E × m.Time)}
    (h : b.ConformingLog behavior stateAt t log u)
    (initial : behavior.initial (stateAt t)) :
    behavior.FiniteTrace ((b.actionEntries log).map Prod.fst) :=
  h.2.initial_trace initial

theorem log_guarantee (b : EventBinding m E A)
    {behavior : LTS S A} {stateAt : m.Time → S}
    {t u : m.Time} {log : List (E × m.Time)}
    (h : b.ConformingLog behavior stateAt t log u)
    (initial : behavior.initial (stateAt t)) (contract : Contract (List A))
    (ok : contract.Conforms behavior.FiniteTrace)
    (premise : contract.premise ((b.actionEntries log).map Prod.fst)) :
    contract.promise ((b.actionEntries log).map Prod.fst) :=
  ok _ (b.log_trace h initial) premise

end EventBinding
end Holarchy
