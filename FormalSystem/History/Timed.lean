import FormalSystem.Foundation.Relations
import FormalSystem.System.Dynamic.Model
import FormalSystem.Semantics.Contract

set_option warningAsError true

namespace Holarchy

namespace Model

-- InScope is a generic graph predicate. A model-level scope also requires
-- the root individual to exist at the selected time.
def activeScope (m : Model) (t : m.Time) (root member : m.Individual) : Prop :=
  m.individualExists root t ∧ InScope (m.part t) root member

theorem active_scope_member_exists (m : Model) (wf : m.WellFormed) (t : m.Time)
    {root member : m.Individual} (h : m.activeScope t root member) :
    m.individualExists member t := by
  cases h.2 with
  | inl eq =>
    subst member
    exact h.1
  | inr hp => exact (path_endpoints m wf t hp).1

theorem active_scope_trans (m : Model) (t : m.Time)
    {a b c : m.Individual} (hab : m.activeScope t b a)
    (hbc : m.activeScope t c b) : m.activeScope t c a :=
  ⟨hbc.1,scope_trans hab.2 hbc.2⟩

theorem absent_root_not_active (m : Model) (t : m.Time)
    (root : m.Individual) (absent : ¬ m.individualExists root t) :
    InScope (m.part t) root root ∧ ¬ m.activeScope t root root :=
  ⟨Or.inl rfl,fun h => absent h.1⟩

end Model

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

theorem contract_of_run (run : TimedRun m b stateAt t entries u)
    (initial : b.initial (stateAt t)) (c : Contract (List A))
    (conforms : c.Conforms b.FiniteTrace)
    (premise : c.premise (entries.map Prod.fst)) :
    c.promise (entries.map Prod.fst) :=
  conforms _ (run.initial_trace initial) premise

end TimedRun

-- This is a partial structural view, not a complete graph encoding.
-- The same Individual carrier is used for the Core and the configuration.
structure StructureBinding (m : Model) (G : Type) where
  active : G → m.Individual → Prop
  part : G → m.Individual → m.Individual → Prop

namespace StructureBinding

variable {m : Model} {G A R : Type} {Local : G → Type}

def Matches (binding : StructureBinding m G) (g : G) (t : m.Time) : Prop :=
  (∀ i, binding.active g i ↔ m.individualExists i t) ∧
  (∀ a b, binding.part g a b ↔ m.part t a b)

theorem matches_acyclic (binding : StructureBinding m G)
    (valid : m.HolarchyValid) {g : G} {t : m.Time}
    (hmatch : binding.Matches g t) :
    ∀ i, ¬ Path (binding.part g) i i := by
  intro i hp
  have hc : Path (m.part t) i i :=
    path_mono (fun a b h => (hmatch.2 a b).mp h) hp
  exact (holarchy_strict_order m valid t).1 i hc

-- Normal steps cannot change the matched active-individual or Part-of
-- projection. Other Relationship kinds are outside this view.
theorem normal_step_preserves_slice (binding : StructureBinding m G)
    (d : DynamicSystem G Local A R)
    {t u : m.Time} {x y : DynamicState G Local} {a : A}
    (hx : binding.Matches x.1 t) (hy : binding.Matches y.1 u)
    (hs : d.toLTS.step x (.inl a) y) :
    (∀ i, m.individualExists i t ↔ m.individualExists i u) ∧
      (∀ p q, m.part t p q ↔ m.part u p q) := by
  have he : x.1 = y.1 := d.normal_preserves_structure hs
  constructor
  · intro i
    rw [← hx.1 i, ← hy.1 i, he]
  · intro p q
    rw [← hx.2 p q, ← hy.2 p q, he]

end StructureBinding
end Holarchy
