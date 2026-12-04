import FormalSystem.Core.Category

set_option warningAsError true

namespace Holarchy
namespace ModelCategoryExamples

def sig : CoreSignature where
  Kind := Unit
  Classification := Unit
  Attribute := Unit
  Value := fun _ => Unit
  arity := fun _ => 2
  partKind := ()

-- Same registry, different active edges.
def model (active : Bool) : ModelOver sig where
  Individual := Unit
  Relationship := Unit
  Time := Unit
  Identifier := Sum Unit Unit
  id := fun x => x
  le := fun _ _ => True
  existsAt := fun x _ => match x with
    | .inl _ => True
    | .inr _ => active = true
  kind := fun _ => ()
  endpoints := fun _ _ => some [((),()),((),())]
  classified := fun _ _ _ => False
  attrValue := fun _ _ _ => none

theorem wellFormed (active : Bool) : (model active).toModel.WellFormed := by
  constructor
  · intro _ _ h
    exact h
  · intro _
    trivial
  · intro t u _ _
    cases t
    cases u
    rfl
  · intro _ _ _ _ _
    trivial
  · intro _ _ _
    exact ⟨[((),()),((),())],rfl⟩
  · intro _
    change 0 < (2 : Nat)
    decide
  · intro _ _ es _ he
    change some [((),()),((),())] = some es at he
    rw [← Option.some.inj he]
    rfl
  · intro _ _ _ _ _ _ _
    change True
    trivial
  · rfl
  · intro _ _ _ _
    exact ⟨(),(),rfl⟩

theorem no_part {a b : Unit} : ¬ (model false).toModel.part () a b := by
  intro h
  obtain ⟨_,ha,_,_⟩ := h
  change false = true at ha
  cases ha

theorem no_path {a b : Unit}
    (h : Relation.TransGen ((model false).toModel.part ()) a b) : False := by
  induction h using Relation.TransGen.trans_induction_on with
  | base he => exact no_part he
  | ih _ _ ih _ => exact ih

theorem source_valid : (model false).toModel.HolarchyValid := by
  refine ⟨wellFormed false,?_⟩
  intro t i _ h
  cases t
  exact no_path h

theorem target_invalid : ¬ (model true).toModel.HolarchyValid := by
  intro h
  have edge : (model true).toModel.part () () () :=
    ⟨(),rfl,rfl,rfl⟩
  exact h.2 () () trivial (Relation.TransGen.single edge)

-- An injective carrier map can embed a valid structure into a raw model
-- with an additional active cycle. Target validity is not implied.
def activate : ModelOver.Hom (model false) (model true) where
  individual := fun x => x
  relationship := fun x => x
  time := fun x => x
  identifier := fun x => x
  mapId := by
    intro x
    cases x <;> rfl
  mapTime := fun _ _ _ => trivial
  mapExists := by
    intro x _ _
    cases x with
    | inl _ => exact trivial
    | inr _ => rfl
  mapKind := fun _ => rfl
  mapEndpoints := by
    intro _ _ _ h _
    change false = true at h
    cases h
  mapClassification := by
    intro _ _ _ _ h
    exact False.elim h
  mapAttribute := by
    intro _ _ _ _ _ h
    change none = some _ at h
    cases h

theorem injective_activation : Function.Injective activate.entity :=
  activate.entity_injective (wellFormed false) (by intro x y h; exact h)

theorem valid_source_not_enough :
    ∃ f : ModelOver.Hom (model false) (model true),
      Function.Injective f.entity ∧
      (model false).toModel.HolarchyValid ∧ ¬ (model true).toModel.HolarchyValid :=
  ⟨activate,injective_activation,source_valid,target_invalid⟩

end ModelCategoryExamples
end Holarchy
