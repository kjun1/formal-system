import FormalSystem.Core.Structure

set_option warningAsError true

namespace Holarchy

theorem path_mono {α : Type} {r s : α → α → Prop}
    (incl : ∀ a b, r a b → s a b) {a b : α}
    (p : Path r a b) : Path s a b := by
  induction p with
  | edge h => exact Path.edge (incl _ _ h)
  | join _ _ ih1 ih2 => exact Path.join ih1 ih2

theorem path_asymmetric {α : Type} {r : α → α → Prop}
    (acyclic : ∀ a, ¬ Path r a a) {a b : α}
    (p : Path r a b) : ¬ Path r b a :=
  fun q => acyclic a (Path.join p q)

theorem path_endpoints (m : Model) (wf : m.WellFormed) (t : m.Time)
    {a b : m.Individual} (p : Path (m.part t) a b) :
    m.individualExists a t ∧ m.individualExists b t := by
  induction p with
  | edge h => exact m.part_exists wf t h
  | join _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

-- T1: positive transitive closure is irreflexive and transitive.
theorem holarchy_strict_order (m : Model) (hv : m.HolarchyValid) (t : m.Time) :
    (∀ a : m.Individual, ¬ Path (m.part t) a a) ∧
    (∀ a b c : m.Individual, Path (m.part t) a b →
      Path (m.part t) b c → Path (m.part t) a c) := by
  constructor
  · intro a h
    exact hv.2 t a (path_endpoints m hv.1 t h).1 h
  · intro a b c h k
    exact Path.join h k

def AddEdge {α : Type} (r : α → α → Prop) (a b : α) (x y : α) : Prop :=
  r x y ∨ (x = a ∧ y = b)

-- A path using the added edge has an old prefix to its source and
-- an old suffix from its target (either may be empty).
theorem path_add_cases {α : Type} {r : α → α → Prop}
    {a b x y : α} (h : Path (AddEdge r a b) x y) :
    Path r x y ∨ (InScope r a x ∧ InScope r y b) := by
  induction h with
  | edge e =>
    cases e with
    | inl old => exact Or.inl (Path.edge old)
    | inr new => exact Or.inr ⟨Or.inl new.1, Or.inl new.2.symm⟩
  | join _ _ ih1 ih2 =>
    cases ih1 with
    | inl p =>
      cases ih2 with
      | inl q => exact Or.inl (Path.join p q)
      | inr q => exact Or.inr ⟨scope_trans (Or.inr p) q.1, q.2⟩
    | inr p =>
      cases ih2 with
      | inl q => exact Or.inr ⟨p.1, scope_trans p.2 (Or.inr q)⟩
      | inr q => exact Or.inr ⟨p.1, q.2⟩

-- T11: exact criterion for one edge insertion in an acyclic relation.
theorem add_edge_acyclic_iff {α : Type} {r : α → α → Prop}
    (acyclic : ∀ x, ¬ Path r x x) (a b : α) :
    (∀ x, ¬ Path (AddEdge r a b) x x) ↔
      a ≠ b ∧ ¬ Path r b a := by
  constructor
  · intro h
    constructor
    · intro eq
      subst b
      exact h a (Path.edge (Or.inr ⟨rfl, rfl⟩))
    · intro p
      have q : Path (AddEdge r a b) b a :=
        path_mono (fun _ _ e => Or.inl e) p
      exact h a (Path.join (Path.edge (Or.inr ⟨rfl, rfl⟩)) q)
  · intro h x p
    cases path_add_cases p with
    | inl old => exact acyclic x old
    | inr new =>
      have back : InScope r a b := scope_trans new.2 new.1
      cases back with
      | inl eq => exact h.1 eq.symm
      | inr q => exact h.2 q

theorem edge_restriction_acyclic {α : Type} {r s : α → α → Prop}
    (acyclic : ∀ x, ¬ Path r x x)
    (incl : ∀ a b, s a b → r a b) :
    ∀ x, ¬ Path s x x :=
  fun x h => acyclic x (path_mono incl h)

namespace Model

def contemporaneous (m : Model) (t : m.Time) (q : m.Relationship) : Prop :=
  m.relationshipExists q t ∧ ∃ es, m.endpoints q t = some es ∧
    ∀ e ∈ es, e.2 = t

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
