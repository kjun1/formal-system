import FormalSystem.Core.Structure

set_option warningAsError true

namespace Holarchy
namespace CoreBasicExamples

-- A nonempty witness: two individuals, one directed Part-of relation.
def exampleModel : Model where
  Individual := Bool
  Relationship := Unit
  Time := Unit
  Identifier := Sum Bool Unit
  Kind := Unit
  Classification := Unit
  Attribute := Unit
  Value := fun _ => Unit
  id := fun x => x
  le := fun _ _ => True
  existsAt := fun _ _ => True
  kind := fun _ => ()
  arity := fun _ => 2
  partKind := ()
  endpoints := fun _ t => some [(false, t), (true, t)]
  classified := fun _ _ _ => False
  attrValue := fun _ _ _ => none

theorem example_well_formed : exampleModel.WellFormed := by
  constructor
  · intro x y h
    exact h
  · intro t
    trivial
  · intro t u _ _
    cases t
    cases u
    rfl
  · intro t u v _ _
    trivial
  · intro q t _
    exact ⟨[(false, t), (true, t)], rfl⟩
  · intro k
    change 0 < (2 : Nat)
    decide
  · intro q t es _ h
    have h' : some [(false, t), (true, t)] = some es := h
    have eq := Option.some.inj h'
    rw [← eq]
    rfl
  · intro q t es _ _ e _
    trivial
  · rfl
  · intro q t _ _
    exact ⟨false, true, rfl⟩

theorem example_part (t : exampleModel.Time) (a b : exampleModel.Individual) :
    exampleModel.part t a b ↔ a = false ∧ b = true := by
  constructor
  · intro h
    obtain ⟨q, _, _, h⟩ := h
    change some [(false, t), (true, t)] = some [(a, t), (b, t)] at h
    cases a <;> cases b <;> simp_all
  · intro h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(), trivial, rfl, rfl⟩

theorem example_path (t : exampleModel.Time) {a b : exampleModel.Individual}
    (h : Relation.TransGen (exampleModel.part t) a b) : a = false ∧ b = true := by
  induction h using Relation.TransGen.trans_induction_on with
  | base h => exact (example_part t _ _).mp h
  | ih _ _ ih1 ih2 =>
    have bad : true = false := ih1.2.symm.trans ih2.1
    cases bad

theorem example_valid : exampleModel.HolarchyValid := by
  refine ⟨example_well_formed, ?_⟩
  intro t i _ h
  have eq := example_path t h
  have bad : false = true := eq.1.symm.trans eq.2
  cases bad

theorem example_nonempty :
    ∃ a b : exampleModel.Individual,
      a ≠ b ∧ exampleModel.part () a b := by
  refine ⟨false, true, ?_, ?_⟩
  · intro h
    change false = true at h
    cases h
  · exact (example_part () false true).mpr ⟨rfl, rfl⟩

-- CE-04: the opposite singleton edge is also acyclic, but their union is not.
def opposite (a b : Bool) : Prop := a = true ∧ b = false

theorem opposite_path {a b : Bool} (p : Relation.TransGen opposite a b) :
    a = true ∧ b = false := by
  induction p using Relation.TransGen.trans_induction_on with
  | base h => exact h
  | ih _ _ ih1 ih2 =>
    have bad : false = true := ih1.2.symm.trans ih2.1
    cases bad

theorem opposite_acyclic : ∀ a, ¬ Relation.TransGen opposite a a := by
  intro a p
  have h := opposite_path p
  have bad : true = false := h.1.symm.trans h.2
  cases bad

theorem union_cycle :
    Relation.TransGen (fun a b : Bool => exampleModel.part () a b ∨ opposite a b) false false := by
  apply Relation.TransGen.trans (b := true)
  · exact Relation.TransGen.single (Or.inl ((example_part () false true).mpr ⟨rfl, rfl⟩))
  · exact Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩)

end CoreBasicExamples
end Holarchy
