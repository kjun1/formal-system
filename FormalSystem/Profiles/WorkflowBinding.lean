import FormalSystem.Profiles.Workflow
import FormalSystem.History.Event
import FormalSystem.Core.Model

set_option warningAsError true

namespace Holarchy

-- Role bindings project a fixed activity graph from Core. The snapshot
-- binds activity identities, classifications and directed dependency
-- relationships without identifying precedence with Part-of.
structure ActivityBinding (m : Model) (T : Type) where
  individual : T → m.Individual
  activityClass : m.Classification
  dependencyKind : m.Kind

namespace ActivityBinding

variable {m : Model} {T : Type}

def Matches (b : ActivityBinding m T) (w : Workflow T) (t : m.Time) : Prop :=
  Function.Injective b.individual ∧ b.dependencyKind ≠ m.partKind ∧
    (∀ a, m.individualExists (b.individual a) t ∧
      m.classified (.inl (b.individual a)) b.activityClass t) ∧
    (∀ a c, w.precedes a c ↔ ∃ q, m.relationshipExists q t ∧
      m.kind q = b.dependencyKind ∧
      m.endpoints q t = some [(b.individual a,t),(b.individual c,t)])

end ActivityBinding

namespace EventBinding

variable {m : Model} {E T : Type} [DecidableEq T]

-- Completion in an initially empty, occurrence-backed conforming log
-- entails a recorded event with the corresponding action label.
-- A bare finite trace is insufficient for this conclusion.
theorem completed_has_occurrence (b : EventBinding m E T) (w : Workflow T)
    {stateAt : m.Time → Finset T} {t u : m.Time} {log : List (E × m.Time)}
    (h : b.ConformingLog w.toLTS stateAt t log u)
    (initial : w.toLTS.initial (stateAt t)) {a : T}
    (completed : a ∈ stateAt u) :
    ∃ e ∈ log, b.action e.1 = a ∧ b.occursAt e.1 e.2 := by
  rcases (w.run_mem_iff h.2.to_run a).mp completed with hs | hm
  · change stateAt t = ∅ at initial
    simp [initial] at hs
  · obtain ⟨entry,he,eq⟩ := List.mem_map.mp hm
    change entry ∈ log.map (fun e => (b.action e.1,e.2)) at he
    obtain ⟨e,he',eq'⟩ := List.mem_map.mp he
    have ha : b.action e.1 = a := (congrArg Prod.fst eq').trans eq
    exact ⟨e,he',ha,h.1 e he'⟩

end EventBinding

end Holarchy
