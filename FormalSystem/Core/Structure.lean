import FormalSystem.Core.Model

set_option warningAsError true

namespace Holarchy

/- Nonempty finite paths (positive transitive closure). -/
inductive Path {α : Type} (r : α → α → Prop) : α → α → Prop where
  | edge {a b} : r a b → Path r a b
  | join {a b c} : Path r a b → Path r b c → Path r a c

def InScope {α : Type} (r : α → α → Prop) (root x : α) : Prop :=
  x = root ∨ Path r x root

def Restrict {α : Type} (r : α → α → Prop) (u : α → Prop) (x y : α) : Prop :=
  u x ∧ u y ∧ r x y

namespace Model

def HolarchyValid (m : Model) : Prop :=
  m.WellFormed ∧ ∀ t i, m.individualExists i t → ¬ Path (m.part t) i i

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

end Model

theorem scope_downward {α : Type} {r : α → α → Prop} {root a b : α}
    (hb : InScope r root b) (hab : r a b) : InScope r root a := by
  cases hb with
  | inl h =>
    subst b
    exact Or.inr (Path.edge hab)
  | inr h => exact Or.inr (Path.join (Path.edge hab) h)

theorem scope_trans {α : Type} {r : α → α → Prop} {a b c : α}
    (hab : InScope r b a) (hbc : InScope r c b) : InScope r c a := by
  cases hab with
  | inl h =>
    subst a
    exact hbc
  | inr p =>
    cases hbc with
    | inl h =>
      subst b
      exact Or.inr p
    | inr q => exact Or.inr (Path.join p q)

theorem proper_scope {α : Type} {r : α → α → Prop}
    (acyclic : ∀ x, ¬ Path r x x) {a b : α} (hab : Path r a b) :
    (∀ x, InScope r a x → InScope r b x) ∧
    InScope r b b ∧ ¬ InScope r a b := by
  constructor
  · intro x hx
    exact scope_trans hx (Or.inr hab)
  · constructor
    · exact Or.inl rfl
    · intro h
      cases h with
      | inl eq =>
        subst b
        exact acyclic a hab
      | inr p => exact acyclic a (Path.join hab p)

theorem restricted_path_forget {α : Type} {r : α → α → Prop}
    {u : α → Prop} {a b : α} (h : Path (Restrict r u) a b) : Path r a b := by
  induction h with
  | edge e => exact Path.edge e.2.2
  | join _ _ ih1 ih2 => exact Path.join ih1 ih2

theorem restricted_path_keep {α : Type} {r : α → α → Prop}
    {u : α → Prop} (down : ∀ a b, u b → r a b → u a)
    {a b : α} (h : Path r a b) : u b → u a ∧ Path (Restrict r u) a b := by
  induction h with
  | edge e =>
    intro hb
    have ha := down _ _ hb e
    exact ⟨ha, Path.edge ⟨ha,hb,e⟩⟩
  | join _ _ ih1 ih2 =>
    intro hc
    obtain ⟨hb, p2⟩ := ih2 hc
    obtain ⟨ha, p1⟩ := ih1 hb
    exact ⟨ha, Path.join p1 p2⟩

theorem nested_scope {α : Type} {r : α → α → Prop} {a b x : α}
    (hab : InScope r b a) :
    InScope (Restrict r (InScope r b)) a x ↔ InScope r a x := by
  constructor
  · intro h
    cases h with
    | inl eq => exact Or.inl eq
    | inr p => exact Or.inr (restricted_path_forget p)
  · intro h
    cases h with
    | inl eq => exact Or.inl eq
    | inr p =>
      have hp := restricted_path_keep (r := r) (u := InScope r b)
        (fun v w hw e => scope_downward hw e) p hab
      exact Or.inr hp.2

theorem internal_monotone (m : Model) (t : m.Time)
    {a b : m.Individual} {q : m.Relationship}
    (hab : InScope (m.part t) b a) (hq : m.internal t a q) : m.internal t b q := by
  obtain ⟨active, es, he, hends⟩ := hq
  refine ⟨active, es, he, ?_⟩
  intro e hm
  have h := hends e hm
  exact ⟨h.1, scope_trans h.2 hab⟩

end Holarchy
