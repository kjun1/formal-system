import FormalSystem.Semantics.Composition
import FormalSystem.Behavior.Abstraction

set_option warningAsError true

namespace Holarchy
namespace AbstractionExamples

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

open LTS

-- State images retain the original initial and step witnesses.
example {S A U : Type} (b : LTS S A) (f : S → U)
    (u v : U) (a : A) :
    ((stateImage b f).initial u ↔ ∃ s, b.initial s ∧ f s = u) ∧
      ((stateImage b f).step u a v ↔
        ∃ s t, b.step s a t ∧ f s = u ∧ f t = v) :=
  ⟨Iff.rfl, Iff.rfl⟩

-- Two concrete states share one abstract state; the transition is
-- available only at the noninitial representative.
def blocked : LTS Bool Unit where
  initial := fun b => b = false
  step := fun s _ t => s = true ∧ t = true

def forget (_ : Bool) : Unit := ()

theorem image_has_step : (stateImage blocked forget).FiniteTrace [()] := by
  refine ⟨(),(),⟨false,rfl,rfl⟩,?_⟩
  exact Runs.cons (t := ()) ⟨true,true,⟨rfl,rfl⟩,rfl,rfl⟩ (Runs.nil ())

theorem blocked_has_no_step : ¬ blocked.FiniteTrace [()] := by
  intro h
  obtain ⟨s,t,hi,hr⟩ := h
  cases hr with
  | cons hs _ =>
    have h0 : s = false := hi
    have h1 : s = true := hs.1
    have bad : false = true := h0.symm.trans h1
    cases bad

theorem spurious_trace : (stateImage blocked forget).FiniteTrace [()] ∧
    ¬ blocked.FiniteTrace [()] :=
  ⟨image_has_step,blocked_has_no_step⟩

theorem step_does_not_lift : ¬ StepLifts blocked forget := by
  intro h
  obtain ⟨t,hs,_⟩ := h false () () ⟨true,true,⟨rfl,rfl⟩,rfl,rfl⟩
  have bad : false = true := hs.1
  cases bad

end AbstractionExamples
end Holarchy
