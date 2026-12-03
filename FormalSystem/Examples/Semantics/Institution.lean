import FormalSystem.Semantics.Institution
import FormalSystem.Examples.Semantics.Contracts

set_option warningAsError true

namespace Holarchy
namespace SemanticCategoryExamples

open CategoryTheory Opposite

def booleans : SemanticDomain :=
  ⟨Bool,Bool → Prop,SemanticExamples.boolSem⟩

def pairs : SemanticDomain :=
  ⟨Bool × Unit,(Bool × Unit) → Prop,SemanticExamples.pairSem⟩

def liftSentence : booleans ⟶ pairs := SemanticExamples.pairTranslation

theorem reduct_on_pair (p : Bool × Unit) :
    SemanticDomain.institution.model.map liftSentence.op p = p.1 := rfl

theorem translated_truth (s : Bool → Prop) (p : Bool × Unit) :
    SemanticDomain.institution.holds pairs p
      (SemanticDomain.institution.sentence.map liftSentence s) ↔
      SemanticDomain.institution.holds booleans p.1 s :=
  SemanticDomain.institution.satisfaction liftSentence p s

theorem translated_spec_has_model :
    (SemanticDomain.institution.semanticsAt pairs).Satisfiable
      ((SemanticDomain.institution.translation liftSentence).translateSpec
        SemanticExamples.trueSpec) :=
  SemanticExamples.translated_spec_satisfiable

-- A translation may preserve satisfaction while losing all source models
-- satisfying a particular sentence. Model expansions are extra data.
def singletonSem : Semantics Unit (Unit → Prop) where
  holds := fun m s => s m

def singleton : SemanticDomain := ⟨Unit,Unit → Prop,singletonSem⟩

def restrictFalse : booleans ⟶ singleton where
  sentence := fun s _ => s false
  reduct := fun _ => false
  satisfaction := fun _ _ => Iff.rfl

theorem source_true_satisfiable :
    booleans.sem.Satisfiable SemanticExamples.trueSpec := by
  refine ⟨true,?_⟩
  intro f hf
  exact (hf true).mpr rfl

theorem target_true_unsatisfiable :
    ¬ singleton.sem.Satisfiable (restrictFalse.translateSpec SemanticExamples.trueSpec) := by
  intro h
  obtain ⟨m,hm⟩ := h
  let sentence : Bool → Prop := fun b => b = true
  have hs : SemanticExamples.trueSpec sentence := fun _ => Iff.rfl
  have he := hm (restrictFalse.sentence sentence) ⟨sentence,hs,rfl⟩
  change false = true at he
  cases he

theorem expansion_not_automatic :
    ¬ Function.Surjective restrictFalse.reduct := by
  intro h
  obtain ⟨m,hm⟩ := h true
  change false = true at hm
  cases hm

end SemanticCategoryExamples
end Holarchy
