import FormalSystem.Core.Model
import FormalSystem.Foundation.Relations

set_option warningAsError true

namespace Holarchy

namespace Model

-- Validity and the part-of order.
def HolarchyValid (m : Model) : Prop :=
  m.WellFormed ∧ ∀ t i, m.individualExists i t → ¬ Relation.TransGen (m.part t) i i

theorem path_endpoints (m : Model) (wf : m.WellFormed) (t : m.Time)
    {a b : m.Individual} (p : Relation.TransGen (m.part t) a b) :
    m.individualExists a t ∧ m.individualExists b t := by
  induction p using Relation.TransGen.trans_induction_on with
  | base h => exact m.part_exists wf t h
  | ih _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

-- T1: positive transitive closure is irreflexive and transitive.
theorem holarchy_strict_order (m : Model) (hv : m.HolarchyValid) (t : m.Time) :
    (∀ a : m.Individual, ¬ Relation.TransGen (m.part t) a a) ∧
    (∀ a b c : m.Individual, Relation.TransGen (m.part t) a b →
      Relation.TransGen (m.part t) b c → Relation.TransGen (m.part t) a c) := by
  constructor
  · intro a h
    exact hv.2 t a (path_endpoints m hv.1 t h).1 h
  · intro a b c h k
    exact Relation.TransGen.trans h k

-- InScope is a generic graph predicate. A model-level scope also requires
-- the root individual to exist at the selected time.
def activeScope (m : Model) (t : m.Time) (root member : m.Individual) : Prop :=
  m.individualExists root t ∧ InScope (m.part t) root member

theorem active_scope_member_exists (m : Model) (wf : m.WellFormed) (t : m.Time)
    {root member : m.Individual} (h : m.activeScope t root member) :
    m.individualExists member t := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h.2 with eq | hp
  · subst member
    exact h.1
  · exact (path_endpoints m wf t hp).1

theorem active_scope_trans (m : Model) (t : m.Time)
    {a b c : m.Individual} (hab : m.activeScope t b a)
    (hbc : m.activeScope t c b) : m.activeScope t c a :=
  ⟨hbc.1,scope_trans hab.2 hbc.2⟩

theorem absent_root_not_active (m : Model) (t : m.Time)
    (root : m.Individual) (absent : ¬ m.individualExists root t) :
    InScope (m.part t) root root ∧ ¬ m.activeScope t root root :=
  ⟨Relation.ReflTransGen.refl,fun h => absent h.1⟩

-- Contemporaneous relationship classification.
def contemporaneous (m : Model) (t : m.Time) (q : m.Relationship) : Prop :=
  m.relationshipExists q t ∧ ∃ es, m.endpoints q t = some es ∧
    ∀ e ∈ es, e.2 = t

def internal (m : Model) (t : m.Time) (root : m.Individual)
    (q : m.Relationship) : Prop :=
  m.relationshipExists q t ∧ ∃ es, m.endpoints q t = some es ∧
    ∀ e ∈ es, e.2 = t ∧ InScope (m.part t) root e.1

def external (m : Model) (t : m.Time) (root : m.Individual)
    (q : m.Relationship) : Prop :=
  m.relationshipExists q t ∧ ∃ es, m.endpoints q t = some es ∧
    ∀ e ∈ es, e.2 = t ∧ ¬ InScope (m.part t) root e.1

def crossing (m : Model) (t : m.Time) (root : m.Individual)
    (q : m.Relationship) : Prop :=
  m.relationshipExists q t ∧ ∃ es, m.endpoints q t = some es ∧
    (∀ e ∈ es, e.2 = t) ∧
    (∃ e ∈ es, InScope (m.part t) root e.1) ∧
    (∃ e ∈ es, ¬ InScope (m.part t) root e.1)

theorem internal_monotone (m : Model) (t : m.Time)
    {a b : m.Individual} {q : m.Relationship}
    (hab : InScope (m.part t) b a) (hq : m.internal t a q) : m.internal t b q := by
  obtain ⟨active, es, he, hends⟩ := hq
  refine ⟨active, es, he, ?_⟩
  intro e hm
  have h := hends e hm
  exact ⟨h.1, scope_trans h.2 hab⟩

-- Active contemporaneous relations have exactly one boundary class.
theorem boundary_partition (m : Model) (wf : m.WellFormed) (t : m.Time)
    (root : m.Individual) (q : m.Relationship)
    (hc : m.contemporaneous t q) :
    (m.internal t root q ∨ m.crossing t root q ∨ m.external t root q) ∧
    ¬ (m.internal t root q ∧ m.external t root q) ∧
    ¬ (m.internal t root q ∧ m.crossing t root q) ∧
    ¬ (m.external t root q ∧ m.crossing t root q) := by
  classical
  obtain ⟨active, es, ends, sameTime⟩ := hc
  have nonempty : es ≠ [] := by
    intro h
    have len := wf.endpointArity q t es active ends
    have pos := wf.positiveArity (m.kind q)
    rw [h] at len
    simp at len
    omega
  have witness : ∃ e, e ∈ es := by
    cases es with
    | nil => exact False.elim (nonempty rfl)
    | cons e tail => exact ⟨e, by simp⟩
  have insideOf : m.internal t root q →
      ∀ e ∈ es, InScope (m.part t) root e.1 := by
    intro hi
    obtain ⟨_, xs, eq, hs⟩ := hi
    have eq' : xs = es := Option.some.inj (eq.symm.trans ends)
    subst xs
    exact fun e he => (hs e he).2
  have outsideOf : m.external t root q →
      ∀ e ∈ es, ¬ InScope (m.part t) root e.1 := by
    intro ho
    obtain ⟨_, xs, eq, hs⟩ := ho
    have eq' : xs = es := Option.some.inj (eq.symm.trans ends)
    subst xs
    exact fun e he => (hs e he).2
  have crossOf : m.crossing t root q →
      (∃ e ∈ es, InScope (m.part t) root e.1) ∧
      (∃ e ∈ es, ¬ InScope (m.part t) root e.1) := by
    intro hx
    obtain ⟨_, xs, eq, _, hi, ho⟩ := hx
    have eq' : xs = es := Option.some.inj (eq.symm.trans ends)
    subst xs
    exact ⟨hi, ho⟩
  have cover : m.internal t root q ∨ m.crossing t root q ∨
      m.external t root q := by
    by_cases hi : ∀ e ∈ es, InScope (m.part t) root e.1
    · exact Or.inl ⟨active, es, ends, fun e he => ⟨sameTime e he, hi e he⟩⟩
    · by_cases ho : ∀ e ∈ es, ¬ InScope (m.part t) root e.1
      · exact Or.inr (Or.inr ⟨active, es, ends, fun e he => ⟨sameTime e he, ho e he⟩⟩)
      · have ei : ∃ e ∈ es, InScope (m.part t) root e.1 := by
          apply Classical.byContradiction
          intro hn
          apply ho
          intro e he hp
          exact hn ⟨e, he, hp⟩
        have eo : ∃ e ∈ es, ¬ InScope (m.part t) root e.1 := by
          apply Classical.byContradiction
          intro hn
          apply hi
          intro e he
          apply Classical.byContradiction
          intro hp
          exact hn ⟨e, he, hp⟩
        exact Or.inr (Or.inl ⟨active, es, ends, sameTime, ei, eo⟩)
  refine ⟨cover, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨e, he⟩ := witness
    exact outsideOf h.2 e he (insideOf h.1 e he)
  · intro h
    obtain ⟨e, he, hn⟩ := (crossOf h.2).2
    exact hn (insideOf h.1 e he)
  · intro h
    obtain ⟨e, he, hp⟩ := (crossOf h.2).1
    exact outsideOf h.1 e he hp

end Model

end Holarchy
