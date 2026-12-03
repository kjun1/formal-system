import Lean
import Mathlib.Logic.Relation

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

-- A rank is an optional sufficient certificate of acyclicity, not calendar time.
theorem path_rank_increases {X : Type} {r : X → X → Prop}
    (rank : X → Nat) (strict : ∀ x y, r x y → rank x < rank y)
    {x y : X} (h : Path r x y) : rank x < rank y := by
  induction h with
  | edge h => exact strict _ _ h
  | join _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem ranked_acyclic {X : Type} {r : X → X → Prop}
    (rank : X → Nat) (strict : ∀ x y, r x y → rank x < rank y) :
    ∀ x, ¬ Path r x x := by
  intro x h
  exact (Nat.lt_irrefl (rank x)) (path_rank_increases rank strict h)

-- The existing positive closure and mathlib's standard closure describe
-- the same relation. Keep the domain-facing API while reusing library laws.
theorem path_iff_transGen {X : Type} {r : X → X → Prop} {a b : X} :
    Path r a b ↔ Relation.TransGen r a b := by
  constructor
  · intro h
    induction h with
    | edge h => exact Relation.TransGen.single h
    | join _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | single h => exact Path.edge h
    | tail _ hstep ih => exact Path.join ih (Path.edge hstep)

theorem path_eq_transGen {X : Type} (r : X → X → Prop) :
    Path r = Relation.TransGen r :=
  funext fun _ => funext fun _ => propext path_iff_transGen

theorem scope_iff_reflTransGen {X : Type} {r : X → X → Prop} {a b : X} :
    InScope r b a ↔ Relation.ReflTransGen r a b := by
  rw [Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (path_iff_transGen.mp h)
  · intro h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (path_iff_transGen.mpr h)

end Holarchy
