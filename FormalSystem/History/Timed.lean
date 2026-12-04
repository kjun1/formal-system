import FormalSystem.Core.Model
import FormalSystem.Behavior.LTS
import Mathlib.Data.List.Basic

set_option warningAsError true

namespace Holarchy

-- A timed run is an explicit conformance witness for a recorded sequence
-- of actions and target times. It is not a claim that a possible run
-- actually occurred. Each adjacent timestamp must be strictly ordered.
inductive TimedRun (m : Model) {S A : Type} (b : LTS S A)
    (stateAt : m.Time → S) : m.Time → List (A × m.Time) → m.Time → Prop where
  | nil (t : m.Time) : TimedRun m b stateAt t [] t
  | cons {t u v : m.Time} {a : A} {tail : List (A × m.Time)} :
      m.le t u → ¬ m.le u t →
      b.step (stateAt t) a (stateAt u) →
      TimedRun m b stateAt u tail v →
      TimedRun m b stateAt t ((a,u) :: tail) v

namespace TimedRun

variable {m : Model} {S A : Type} {b : LTS S A} {stateAt : m.Time → S}
variable {t u : m.Time} {entries : List (A × m.Time)}

theorem time_le (wf : m.WellFormed) (run : TimedRun m b stateAt t entries u) :
    m.le t u := by
  induction run with
  | nil _ => exact wf.timeRefl _
  | cons hle _ _ _ ih => exact wf.timeTrans _ _ _ hle ih

theorem strict_time (wf : m.WellFormed) (run : TimedRun m b stateAt t entries u)
    (nonempty : entries ≠ []) : m.le t u ∧ ¬ m.le u t := by
  cases run with
  | nil _ => exact False.elim (nonempty rfl)
  | cons hle hstrict _ tail =>
    have htail := time_le wf tail
    exact ⟨wf.timeTrans _ _ _ hle htail,
      fun hback => hstrict (wf.timeTrans _ _ _ htail hback)⟩

theorem to_run (run : TimedRun m b stateAt t entries u) :
    b.Runs (stateAt t) (entries.map Prod.fst) (stateAt u) := by
  induction run with
  | nil _ => exact LTS.Runs.nil _
  | cons _ _ hs _ ih => exact LTS.Runs.cons hs ih

theorem initial_trace (run : TimedRun m b stateAt t entries u)
    (initial : b.initial (stateAt t)) :
    b.FiniteTrace (entries.map Prod.fst) :=
  ⟨stateAt t,stateAt u,initial,run.to_run⟩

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
end Holarchy
