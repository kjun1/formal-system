import FormalSystem.Semantics.Composition

set_option warningAsError true

namespace Holarchy
namespace CompositionAbstractionExamples

open CompositionAbstraction

-- The coupling requires equal bits. The second local language requires
-- true. The abstraction forgets the second bit and all local bit values.
def correlation : CompositionAbstraction Bool (Bool × Bool) Bool
    (fun _ => Bool) (fun _ => Unit) where
  project := fun i x => if i then x.1 else x.2
  abstractProject := fun _ _ => ()
  abstract := Prod.fst
  localAbstract := fun _ _ => ()
  coupling := fun x => x.1 = x.2
  abstractCoupling := fun _ => True

def allowed (i b : Bool) : Prop := i = true ∨ b = true

theorem correlation_commutes : correlation.Commuting := by
  intro _ _
  rfl

theorem coupling_exact (y : Bool) :
    correlation.abstractCoupling y ↔ y ∈ Set.image correlation.abstract correlation.coupling := by
  constructor
  · intro _
    exact ⟨(y,y),rfl,rfl⟩
  · intro _
    trivial

theorem abstract_all (y : Bool) : correlation.composedAbstract allowed y :=
  ⟨trivial,fun _ => ⟨true,Or.inr rfl,rfl⟩⟩

theorem concrete_true : true ∈ Set.image correlation.abstract (correlation.concrete allowed) := by
  refine ⟨(true,true),⟨rfl,?_⟩,rfl⟩
  intro i
  cases i
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem concrete_not_false : false ∉ Set.image correlation.abstract (correlation.concrete allowed) := by
  intro h
  obtain ⟨x,hx,he⟩ := h
  have eq : x.1 = x.2 := hx.1
  have h0 : false = true ∨ x.2 = true := hx.2 false
  have h1 : x.2 = true := h0.resolve_left (by decide)
  have bad : false = true := he.symm.trans (eq.trans h1)
  cases bad

theorem not_joint_lift : ¬ correlation.JointLift allowed := by
  intro h
  exact concrete_not_false ((correlation.reverse_iff_jointLift allowed).mpr h false (abstract_all false))

-- Even exact abstraction of the coupling does not recover shared
-- witnesses lost in the local abstractions.
theorem strict_overapproximation :
    true ∈ Set.image correlation.abstract (correlation.concrete allowed) ∧
      correlation.composedAbstract allowed false ∧
      false ∉ Set.image correlation.abstract (correlation.concrete allowed) :=
  ⟨concrete_true,abstract_all false,concrete_not_false⟩

end CompositionAbstractionExamples
end Holarchy
