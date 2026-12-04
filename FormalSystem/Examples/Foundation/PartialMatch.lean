import FormalSystem.Foundation.PartialMatch

set_option warningAsError true

namespace Holarchy
namespace PartialMatchExamples

-- The domain/codomain predicates retain their original existential meaning.
example {S T : Type} (p : PartialMatch S T) (s : S) (t : T) :
    (p.Removed s ↔ ¬ ∃ u, p.relates s u) ∧
      (p.Added t ↔ ¬ ∃ u, p.relates u t) :=
  ⟨Iff.rfl, Iff.rfl⟩

-- Lifting a correspondence keeps the two summands distinct.
example {S T U V : Type} (p : PartialMatch S T) (q : PartialMatch U V)
    (x : Sum S U) (y : Sum T V) :
    (p.sum q).relates x y ↔
      (match x, y with
       | .inl s, .inl t => p.relates s t
       | .inr u, .inr v => q.relates u v
       | _, _ => False) := by
  change Sum.LiftRel p.relates q.relates x y ↔ _
  cases x <;> cases y <;> simp

-- The optional lift adds only none-to-none, never a mixed correspondence.
example {S T : Type} (p : PartialMatch S T) (x : Option S) (y : Option T) :
    p.option.relates x y ↔
      (match x, y with
       | none, none => True
       | some s, some t => p.relates s t
       | _, _ => False) := by
  change Option.Rel p.relates x y ↔ _
  cases x <;> cases y
  · exact ⟨fun _ => True.intro, fun _ => Option.Rel.none⟩
  · constructor
    · intro h
      cases h
    · intro h
      exact False.elim h
  · constructor
    · intro h
      cases h
    · intro h
      exact False.elim h
  · constructor
    · intro h
      cases h with
      | some h => exact h
    · intro h
      exact Option.Rel.some h

-- A correspondence needs neither a total map nor an inhabited target.
theorem empty_target_correspondence :
    let p : PartialMatch Unit Empty :=
      { relates := fun _ _ => False
        forward := by
          intro _ _ _ h _
          exact False.elim h
        backward := by
          intro _ _ _ h _
          exact False.elim h }
    p.Removed () ∧ p.reverse.Added () ∧ ¬ Nonempty p.Matched ∧
      ¬ (p.compose p.reverse).relates () () := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨t,_⟩
    exact Empty.elim t
  · rintro ⟨t,_⟩
    exact Empty.elim t
  · rintro ⟨x⟩
    exact Empty.elim x.val.2
  · rintro ⟨t,_,_⟩
    exact Empty.elim t

end PartialMatchExamples
end Holarchy
