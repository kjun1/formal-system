import Mathlib.Logic.Relation
import Mathlib.Data.Rel

set_option warningAsError true

namespace Holarchy

-- A partial bijective correspondence; unmatched source and target
-- elements represent removal and addition, respectively.
structure PartialMatch (S T : Type) where
  relates : S → T → Prop
  forward : Relator.RightUnique relates
  backward : Relator.LeftUnique relates

namespace PartialMatch

variable {S T U V : Type}

def identity (S : Type) : PartialMatch S S where
  relates := Eq
  forward := by
    intro _ _ _ h k
    exact h.symm.trans k
  backward := by
    intro _ _ _ h k
    exact h.trans k.symm

def Removed (p : PartialMatch S T) (s : S) : Prop :=
  s ∉ Rel.dom p.relates

def Added (p : PartialMatch S T) (t : T) : Prop :=
  t ∉ Rel.codom p.relates

inductive SumRel (p : PartialMatch S T) (q : PartialMatch U V) :
    Sum S U → Sum T V → Prop where
  | left {s t} : p.relates s t → SumRel p q (.inl s) (.inl t)
  | right {u v} : q.relates u v → SumRel p q (.inr u) (.inr v)

def sum (p : PartialMatch S T) (q : PartialMatch U V) :
    PartialMatch (Sum S U) (Sum T V) where
  relates := SumRel p q
  forward := by
    intro s t u h k
    cases h with
    | left h =>
      cases k with
      | left k => exact congrArg Sum.inl (p.forward h k)
    | right h =>
      cases k with
      | right k => exact congrArg Sum.inr (q.forward h k)
  backward := by
    intro s t u h k
    cases h with
    | left h =>
      cases k with
      | left k => exact congrArg Sum.inl (p.backward h k)
    | right h =>
      cases k with
      | right k => exact congrArg Sum.inr (q.backward h k)

inductive OptionRel (p : PartialMatch S T) : Option S → Option T → Prop where
  | none : OptionRel p none none
  | some {s t} : p.relates s t → OptionRel p (some s) (some t)

def option (p : PartialMatch S T) : PartialMatch (Option S) (Option T) where
  relates := OptionRel p
  forward := by
    intro s t u h k
    cases h with
    | none => cases k; rfl
    | some h =>
      cases k with
      | some k => exact congrArg some (p.forward h k)
  backward := by
    intro s t u h k
    cases h with
    | none => cases k; rfl
    | some h =>
      cases k with
      | some k => exact congrArg some (p.backward h k)

-- Reuse the standard relational composition. Both uniqueness
-- properties survive composition, even when either domain is partial.
def compose (p : PartialMatch S T) (q : PartialMatch T U) :
    PartialMatch S U where
  relates := Relation.Comp p.relates q.relates
  forward := by
    intro s u v hu hv
    obtain ⟨t,ht,htu⟩ := hu
    obtain ⟨w,hw,hwv⟩ := hv
    have he := p.forward ht hw
    subst w
    exact q.forward htu hwv
  backward := by
    intro s t u hs ht
    obtain ⟨v,hsv,hvu⟩ := hs
    obtain ⟨w,htw,hwu⟩ := ht
    have he := q.backward hvu hwu
    subst w
    exact p.backward hsv htw

end PartialMatch

namespace PartialMatch

variable {S T : Type}

def reverse (p : PartialMatch S T) : PartialMatch T S where
  relates := flip p.relates
  forward := by
    intro _ _ _ h k
    exact p.backward h k
  backward := by
    intro _ _ _ h k
    exact p.forward h k

-- Reversing a correspondence recovers exactly its retained domain.
-- A deleted identity is not made continuously retained by recreating it.
theorem roundtrip_iff (p : PartialMatch S T) (s t : S) :
    (p.compose p.reverse).relates s t ↔ s = t ∧ ∃ u, p.relates s u := by
  constructor
  · rintro ⟨u,hs,ht⟩
    exact ⟨p.backward hs ht,u,hs⟩
  · rintro ⟨rfl,u,hu⟩
    exact ⟨u,hu,hu⟩

theorem removed_not_retained_on_roundtrip (p : PartialMatch S T) (s : S)
    (h : p.Removed s) : ¬ (p.compose p.reverse).relates s s :=
  fun hr => h ((p.roundtrip_iff s s).mp hr).2

end PartialMatch

namespace PartialMatch

variable {S T U V : Type}

theorem ext_relation {p q : PartialMatch S T} (h : p.relates = q.relates) :
    p = q := by
  cases p
  cases q
  cases h
  rfl

theorem compose_relates (p : PartialMatch S T) (q : PartialMatch T U)
    (s : S) (u : U) :
    (p.compose q).relates s u ↔ ∃ t, p.relates s t ∧ q.relates t u :=
  Iff.rfl

theorem identity_comp (p : PartialMatch S T) :
    (identity S).compose p = p :=
  ext_relation Relation.eq_comp

theorem comp_identity (p : PartialMatch S T) :
    p.compose (identity T) = p :=
  ext_relation Relation.comp_eq

theorem comp_assoc (p : PartialMatch S T) (q : PartialMatch T U)
    (r : PartialMatch U V) :
    (p.compose q).compose r = p.compose (q.compose r) :=
  ext_relation Relation.comp_assoc

-- Once a particular identity has no retained successor, no later
-- composition can supply a continuous identity witness for it.
theorem removed_comp (p : PartialMatch S T) (q : PartialMatch T U)
    {s : S} (h : p.Removed s) : (p.compose q).Removed s := by
  rintro ⟨u,t,ht,_⟩
  exact h ⟨t,ht⟩

theorem added_comp (p : PartialMatch S T) (q : PartialMatch T U)
    {u : U} (h : q.Added u) : (p.compose q).Added u := by
  rintro ⟨s,t,_,ht⟩
  exact h ⟨t,ht⟩

end PartialMatch

namespace PartialMatch

variable {S T : Type}

-- The common carrier contains exactly the selected retained pairs.
abbrev Matched (p : PartialMatch S T) :=
  { x : S × T // p.relates x.1 x.2 }

theorem matched_fst_injective (p : PartialMatch S T) :
    Function.Injective (fun x : p.Matched => x.val.1) := by
  intro x y he
  change x.val.1 = y.val.1 at he
  have hy : p.relates x.val.1 y.val.2 := by
    rw [he]
    exact y.property
  exact Subtype.ext (Prod.ext he (p.forward x.property hy))

theorem matched_snd_injective (p : PartialMatch S T) :
    Function.Injective (fun x : p.Matched => x.val.2) := by
  intro x y he
  change x.val.2 = y.val.2 at he
  have hy : p.relates y.val.1 x.val.2 := by
    rw [he]
    exact y.property
  exact Subtype.ext (Prod.ext (p.backward x.property hy) he)

end PartialMatch

end Holarchy
