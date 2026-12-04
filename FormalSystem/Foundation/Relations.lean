import Lean
import Mathlib.Logic.Relation

set_option warningAsError true

namespace Holarchy

def InScope {α : Type} (r : α → α → Prop) (root x : α) : Prop :=
  x = root ∨ Relation.TransGen r x root

def Restrict {α : Type} (r : α → α → Prop) (u : α → Prop) (x y : α) : Prop :=
  u x ∧ u y ∧ r x y

theorem scope_downward {α : Type} {r : α → α → Prop} {root a b : α}
    (hb : InScope r root b) (hab : r a b) : InScope r root a := by
  cases hb with
  | inl h =>
    subst b
    exact Or.inr (Relation.TransGen.single hab)
  | inr h => exact Or.inr (Relation.TransGen.trans (Relation.TransGen.single hab) h)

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
    | inr q => exact Or.inr (Relation.TransGen.trans p q)

theorem proper_scope {α : Type} {r : α → α → Prop}
    (acyclic : ∀ x, ¬ Relation.TransGen r x x) {a b : α} (hab : Relation.TransGen r a b) :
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
      | inr p => exact acyclic a (Relation.TransGen.trans hab p)

theorem restricted_path_forget {α : Type} {r : α → α → Prop}
    {u : α → Prop} {a b : α} (h : Relation.TransGen (Restrict r u) a b) : Relation.TransGen r a b := Relation.TransGen.mono (fun _ _ e => e.2.2) h

theorem restricted_path_keep {α : Type} {r : α → α → Prop}
    {u : α → Prop} (down : ∀ a b, u b → r a b → u a)
    {a b : α} (h : Relation.TransGen r a b) : u b → u a ∧ Relation.TransGen (Restrict r u) a b := by
  induction h using Relation.TransGen.trans_induction_on with
  | base e =>
    intro hb
    have ha := down _ _ hb e
    exact ⟨ha, Relation.TransGen.single ⟨ha,hb,e⟩⟩
  | ih _ _ ih1 ih2 =>
    intro hc
    obtain ⟨hb, p2⟩ := ih2 hc
    obtain ⟨ha, p1⟩ := ih1 hb
    exact ⟨ha, Relation.TransGen.trans p1 p2⟩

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

theorem path_asymmetric {α : Type} {r : α → α → Prop}
    (acyclic : ∀ a, ¬ Relation.TransGen r a a) {a b : α}
    (p : Relation.TransGen r a b) : ¬ Relation.TransGen r b a :=
  fun q => acyclic a (Relation.TransGen.trans p q)

def AddEdge {α : Type} (r : α → α → Prop) (a b : α) (x y : α) : Prop :=
  r x y ∨ (x = a ∧ y = b)

-- A path using the added edge has an old prefix to its source and
-- an old suffix from its target (either may be empty).
theorem path_add_cases {α : Type} {r : α → α → Prop}
    {a b x y : α} (h : Relation.TransGen (AddEdge r a b) x y) :
    Relation.TransGen r x y ∨ (InScope r a x ∧ InScope r y b) := by
  induction h using Relation.TransGen.trans_induction_on with
  | base e =>
    cases e with
    | inl old => exact Or.inl (Relation.TransGen.single old)
    | inr new => exact Or.inr ⟨Or.inl new.1, Or.inl new.2.symm⟩
  | ih _ _ ih1 ih2 =>
    cases ih1 with
    | inl p =>
      cases ih2 with
      | inl q => exact Or.inl (Relation.TransGen.trans p q)
      | inr q => exact Or.inr ⟨scope_trans (Or.inr p) q.1, q.2⟩
    | inr p =>
      cases ih2 with
      | inl q => exact Or.inr ⟨p.1, scope_trans p.2 (Or.inr q)⟩
      | inr q => exact Or.inr ⟨p.1, q.2⟩

-- T11: exact criterion for one edge insertion in an acyclic relation.
theorem add_edge_acyclic_iff {α : Type} {r : α → α → Prop}
    (acyclic : ∀ x, ¬ Relation.TransGen r x x) (a b : α) :
    (∀ x, ¬ Relation.TransGen (AddEdge r a b) x x) ↔
      a ≠ b ∧ ¬ Relation.TransGen r b a := by
  constructor
  · intro h
    constructor
    · intro eq
      subst b
      exact h a (Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩))
    · intro p
      have q : Relation.TransGen (AddEdge r a b) b a :=
        Relation.TransGen.mono (fun _ _ e => Or.inl e) p
      exact h a (Relation.TransGen.trans (Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩)) q)
  · intro h x p
    cases path_add_cases p with
    | inl old => exact acyclic x old
    | inr new =>
      have back : InScope r a b := scope_trans new.2 new.1
      cases back with
      | inl eq => exact h.1 eq.symm
      | inr q => exact h.2 q

theorem edge_restriction_acyclic {α : Type} {r s : α → α → Prop}
    (acyclic : ∀ x, ¬ Relation.TransGen r x x)
    (incl : ∀ a b, s a b → r a b) :
    ∀ x, ¬ Relation.TransGen s x x :=
  fun x h => acyclic x (Relation.TransGen.mono incl h)

-- A rank is an optional sufficient certificate of acyclicity, not calendar time.
theorem path_rank_increases {X : Type} {r : X → X → Prop}
    (rank : X → Nat) (strict : ∀ x y, r x y → rank x < rank y)
    {x y : X} (h : Relation.TransGen r x y) : rank x < rank y := by
  induction h using Relation.TransGen.trans_induction_on with
  | base h => exact strict _ _ h
  | ih _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem ranked_acyclic {X : Type} {r : X → X → Prop}
    (rank : X → Nat) (strict : ∀ x y, r x y → rank x < rank y) :
    ∀ x, ¬ Relation.TransGen r x x := by
  intro x h
  exact (Nat.lt_irrefl (rank x)) (path_rank_increases rank strict h)

theorem scope_iff_reflTransGen {X : Type} {r : X → X → Prop} {a b : X} :
    InScope r b a ↔ Relation.ReflTransGen r a b := by
  rw [Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  · intro h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h

end Holarchy
