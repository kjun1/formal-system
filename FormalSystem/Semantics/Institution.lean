import FormalSystem.Semantics.Specification
import Mathlib.CategoryTheory.Types
import Mathlib.CategoryTheory.Opposites

set_option warningAsError true

namespace Holarchy

open CategoryTheory Opposite

namespace SemanticTranslation

variable {M N F G : Type}
variable {src : Semantics M F} {dst : Semantics N G}

theorem ext_maps {f g : SemanticTranslation src dst}
    (hs : f.sentence = g.sentence) (hm : f.reduct = g.reduct) : f = g := by
  cases f
  cases g
  cases hs
  cases hm
  rfl

end SemanticTranslation

-- Package the two existing mathematical carriers and their satisfaction
-- relation. The homs are the existing satisfaction-preserving translations.
structure SemanticDomain where
  ModelType : Type
  SentenceType : Type
  sem : Semantics ModelType SentenceType

namespace SemanticDomain

def Hom (X Y : SemanticDomain) := SemanticTranslation X.sem Y.sem

namespace Hom

variable {X Y Z W : SemanticDomain}

theorem identity_comp (f : Hom X Y) :
    (SemanticTranslation.identity X.sem).compose f = f := by
  apply SemanticTranslation.ext_maps <;> rfl

theorem comp_identity (f : Hom X Y) :
    f.compose (SemanticTranslation.identity Y.sem) = f := by
  apply SemanticTranslation.ext_maps <;> rfl

theorem comp_assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    (f.compose g).compose h = f.compose (g.compose h) := by
  apply SemanticTranslation.ext_maps <;> rfl

end Hom

instance : Category.{0} SemanticDomain where
  Hom := Hom
  id X := SemanticTranslation.identity X.sem
  comp := SemanticTranslation.compose
  id_comp := Hom.identity_comp
  comp_id := Hom.comp_identity
  assoc := Hom.comp_assoc

def sentenceFunctor : SemanticDomain ⥤ Type where
  obj X := X.SentenceType
  map f := asHom f.sentence
  map_id _ := rfl
  map_comp _ _ := rfl

def modelFunctor : SemanticDomainᵒᵖ ⥤ Type where
  obj X := X.unop.ModelType
  map f := asHom f.unop.reduct
  map_id _ := rfl
  map_comp _ _ := rfl

end SemanticDomain

universe u v

-- A contravariant Type-valued model functor induces a covariant functor
-- of predicates on models by precomposition with reducts.
def modelPredicates {C : Type u} [Category.{v} C]
    (M : Cᵒᵖ ⥤ Type) : C ⥤ Type where
  obj X := M.obj (op X) → Prop
  map f := asHom (fun p m => p (M.map f.op m))
  map_id X := by
    funext p m
    change p (M.map (𝟙 (op X)) m) = p m
    simp only [Functor.map_id, types_id_apply]
  map_comp f g := by
    funext p m
    change p (M.map (f ≫ g).op m) = p (M.map f.op (M.map g.op m))
    simp only [op_comp, Functor.map_comp, types_comp_apply]

/-- Object-level institution: arbitrary signature category, sentences and
    contravariant model reducts in Type, and the satisfaction condition.
    Model categories with nonidentity morphisms require a richer profile. -/
structure SetInstitution (C : Type u) [Category.{v} C] where
  sentence : C ⥤ Type
  model : Cᵒᵖ ⥤ Type
  holds : (X : C) → model.obj (op X) → sentence.obj X → Prop
  satisfaction : ∀ {X Y : C} (f : X ⟶ Y) (m : model.obj (op Y))
    (s : sentence.obj X),
    holds Y m (sentence.map f s) ↔ holds X (model.map f.op m) s

namespace SetInstitution

variable {C : Type u} [Category.{v} C]

def semanticsAt (I : SetInstitution C) (X : C) :
    Semantics (I.model.obj (op X)) (I.sentence.obj X) :=
  ⟨I.holds X⟩

def translation (I : SetInstitution C) {X Y : C} (f : X ⟶ Y) :
    SemanticTranslation (I.semanticsAt X) (I.semanticsAt Y) where
  sentence := I.sentence.map f
  reduct := I.model.map f.op
  satisfaction := I.satisfaction f

theorem translation_id (I : SetInstitution C) (X : C) :
    I.translation (𝟙 X) = SemanticTranslation.identity (I.semanticsAt X) := by
  apply SemanticTranslation.ext_maps
  · exact I.sentence.map_id X
  · change I.model.map (𝟙 (op X)) = id
    exact I.model.map_id (op X)

theorem translation_comp (I : SetInstitution C) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    I.translation (f ≫ g) = (I.translation f).compose (I.translation g) := by
  apply SemanticTranslation.ext_maps
  · exact I.sentence.map_comp f g
  · change I.model.map (g.op ≫ f.op) = I.model.map g.op ≫ I.model.map f.op
    exact I.model.map_comp g.op f.op

-- Satisfaction is exactly naturality of the interpretation of sentences
-- as predicates on models. No choice of goals or semantics is inferred.
def satisfactionNat (I : SetInstitution C) :
    NatTrans I.sentence (modelPredicates I.model) where
  app X := asHom (fun s m => I.holds X m s)
  naturality := by
    intro X Y f
    funext s m
    exact propext (I.satisfaction f m s)

def ofNatural (S : C ⥤ Type) (M : Cᵒᵖ ⥤ Type)
    (N : NatTrans S (modelPredicates M)) : SetInstitution C where
  sentence := S
  model := M
  holds X m s := N.app X s m
  satisfaction := by
    intro X Y f m s
    exact Iff.of_eq (congrFun (congrFun (N.naturality f) s) m)

theorem ofNatural_holds (I : SetInstitution C) (X : C)
    (m : I.model.obj (op X)) (s : I.sentence.obj X) :
    (ofNatural I.sentence I.model I.satisfactionNat).holds X m s ↔ I.holds X m s :=
  Iff.rfl

-- The old translation-level satisfaction theorem remains available for
-- every signature morphism and an arbitrary set of sentences.
theorem spec_satisfaction (I : SetInstitution C) {X Y : C} (f : X ⟶ Y)
    (m : I.model.obj (op Y)) (p : Specification (I.sentence.obj X)) :
    (I.semanticsAt Y).Satisfies m ((I.translation f).translateSpec p) ↔
      (I.semanticsAt X).Satisfies (I.model.map f.op m) p :=
  (I.translation f).satisfaction_iff m p

end SetInstitution

-- The category of semantic domains is itself a canonical instance of
-- this object-level institution profile.
def SemanticDomain.institution : SetInstitution SemanticDomain where
  sentence := SemanticDomain.sentenceFunctor
  model := SemanticDomain.modelFunctor
  holds X := X.sem.holds
  satisfaction f := f.satisfaction

end Holarchy
