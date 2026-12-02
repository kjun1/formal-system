import FormalSystem.MathlibRelations
import Mathlib.CategoryTheory.Types

set_option warningAsError true

namespace Holarchy

-- Fix kind, arity, classification and attribute sorts. Entity, time and
-- identifier carriers can vary by model.
structure CoreSignature where
  Kind : Type
  Classification : Type
  Attribute : Type
  Value : Attribute → Type
  arity : Kind → Nat
  partKind : Kind

def Model.signature (m : Model) : CoreSignature :=
  ⟨m.Kind,m.Classification,m.Attribute,m.Value,m.arity,m.partKind⟩

structure ModelOver (sig : CoreSignature) where
  Individual : Type
  Relationship : Type
  Time : Type
  Identifier : Type
  id : Sum Individual Relationship → Identifier
  le : Time → Time → Prop
  existsAt : Sum Individual Relationship → Time → Prop
  kind : Relationship → sig.Kind
  endpoints : Relationship → Time → Option (List (Individual × Time))
  classified : Sum Individual Relationship → sig.Classification → Time → Prop
  attrValue : (a : sig.Attribute) → Sum Individual Relationship → Time → Option (sig.Value a)

namespace ModelOver

variable {sig : CoreSignature}

def toModel (m : ModelOver sig) : Model where
  Individual := m.Individual
  Relationship := m.Relationship
  Time := m.Time
  Identifier := m.Identifier
  Kind := sig.Kind
  Classification := sig.Classification
  Attribute := sig.Attribute
  Value := sig.Value
  id := m.id
  le := m.le
  existsAt := m.existsAt
  kind := m.kind
  arity := sig.arity
  partKind := sig.partKind
  endpoints := m.endpoints
  classified := m.classified
  attrValue := m.attrValue

def ofModel (m : Model) : ModelOver m.signature where
  Individual := m.Individual
  Relationship := m.Relationship
  Time := m.Time
  Identifier := m.Identifier
  id := m.id
  le := m.le
  existsAt := m.existsAt
  kind := m.kind
  endpoints := m.endpoints
  classified := m.classified
  attrValue := m.attrValue

theorem toModel_ofModel (m : Model) : (ofModel m).toModel = m := by
  cases m
  rfl

def entityMap {I Q J R : Type} (i : I → J) (q : Q → R) :
    Sum I Q → Sum J R
  | .inl x => .inl (i x)
  | .inr x => .inr (q x)

theorem entityMap_id {I Q : Type} (x : Sum I Q) :
    entityMap (fun i : I => i) (fun q : Q => q) x = x := by
  cases x <;> rfl

theorem entityMap_comp {I Q J R K V : Type}
    (i : I → J) (q : Q → R) (j : J → K) (r : R → V) (x : Sum I Q) :
    entityMap (fun a => j (i a)) (fun b => r (q b)) x =
      entityMap j r (entityMap i q x) := by
  cases x <;> rfl

-- Preserve positive facts on existing entities. Undefinedness, nonexistence
-- and absence of classifications need not be reflected. Identifier
-- transport is explicit; injectivity is a separate condition.
structure Hom (X Y : ModelOver sig) where
  individual : X.Individual → Y.Individual
  relationship : X.Relationship → Y.Relationship
  time : X.Time → Y.Time
  identifier : X.Identifier → Y.Identifier
  mapId : ∀ x, Y.id (entityMap individual relationship x) = identifier (X.id x)
  mapTime : ∀ t u, X.le t u → Y.le (time t) (time u)
  mapExists : ∀ x t, X.existsAt x t → Y.existsAt (entityMap individual relationship x) (time t)
  mapKind : ∀ q, Y.kind (relationship q) = X.kind q
  mapEndpoints : ∀ q t es, X.existsAt (.inr q) t → X.endpoints q t = some es →
    Y.endpoints (relationship q) (time t) =
      some (es.map (fun e => (individual e.1,time e.2)))
  mapClassification : ∀ x k t, X.existsAt x t → X.classified x k t →
    Y.classified (entityMap individual relationship x) k (time t)
  mapAttribute : ∀ a x t v, X.existsAt x t → X.attrValue a x t = some v →
    Y.attrValue a (entityMap individual relationship x) (time t) = some v

namespace Hom

variable {X Y Z W : ModelOver sig}

def entity (f : Hom X Y) : Sum X.Individual X.Relationship → Sum Y.Individual Y.Relationship :=
  entityMap f.individual f.relationship

theorem ext_maps {f g : Hom X Y}
    (hi : f.individual = g.individual)
    (hq : f.relationship = g.relationship)
    (ht : f.time = g.time)
    (hk : f.identifier = g.identifier) : f = g := by
  cases f
  cases g
  cases hi
  cases hq
  cases ht
  cases hk
  rfl

def identity (X : ModelOver sig) : Hom X X where
  individual := fun x => x
  relationship := fun x => x
  time := fun x => x
  identifier := fun x => x
  mapId := by
    intro x
    rw [entityMap_id]
  mapTime := fun _ _ h => h
  mapExists := by
    intro x t h
    rw [entityMap_id]
    exact h
  mapKind := fun _ => rfl
  mapEndpoints := by
    intro q t es _ he
    have h : ∀ xs : List (X.Individual × X.Time),
        xs.map (fun e => (e.1,e.2)) = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons e xs ih =>
        cases e
        simp only [List.map_cons,ih]
    rw [h es]
    exact he
  mapClassification := by
    intro x k t _ h
    rw [entityMap_id]
    exact h
  mapAttribute := by
    intro a x t v _ h
    rw [entityMap_id]
    exact h

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  individual := fun x => g.individual (f.individual x)
  relationship := fun q => g.relationship (f.relationship q)
  time := fun t => g.time (f.time t)
  identifier := fun k => g.identifier (f.identifier k)
  mapId := by
    intro x
    rw [entityMap_comp,g.mapId,f.mapId]
  mapTime := fun t u h => g.mapTime _ _ (f.mapTime t u h)
  mapExists := by
    intro x t h
    rw [entityMap_comp]
    exact g.mapExists _ _ (f.mapExists x t h)
  mapKind := fun q => (g.mapKind (f.relationship q)).trans (f.mapKind q)
  mapEndpoints := by
    intro q t es hq he
    have hm := g.mapEndpoints (f.relationship q) (f.time t) _
      (f.mapExists (.inr q) t hq) (f.mapEndpoints q t es hq he)
    rw [List.map_map] at hm
    exact hm
  mapClassification := by
    intro x k t hx hc
    rw [entityMap_comp]
    exact g.mapClassification _ _ _ (f.mapExists x t hx)
      (f.mapClassification x k t hx hc)
  mapAttribute := by
    intro a x t v hx ha
    rw [entityMap_comp]
    exact g.mapAttribute _ _ _ _ (f.mapExists x t hx)
      (f.mapAttribute a x t v hx ha)

theorem identity_comp (f : Hom X Y) : (identity X).compose f = f := by
  apply ext_maps <;> rfl

theorem comp_identity (f : Hom X Y) : f.compose (identity Y) = f := by
  apply ext_maps <;> rfl

theorem comp_assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    (f.compose g).compose h = f.compose (g.compose h) := by
  apply ext_maps <;> rfl

theorem entity_injective (f : Hom X Y) (wf : X.toModel.WellFormed)
    (ids : Function.Injective f.identifier) : Function.Injective f.entity := by
  intro x y he
  apply wf.idInjective
  apply ids
  have hx := f.mapId x
  have hy := f.mapId y
  change entityMap f.individual f.relationship x =
    entityMap f.individual f.relationship y at he
  exact hx.symm.trans ((congrArg Y.id he).trans hy)

theorem map_part (f : Hom X Y) {t : X.Time} {a b : X.Individual}
    (h : X.toModel.part t a b) :
    Y.toModel.part (f.time t) (f.individual a) (f.individual b) := by
  obtain ⟨q,hq,hk,he⟩ := h
  exact ⟨f.relationship q,f.mapExists (.inr q) t hq,
    (f.mapKind q).trans hk,f.mapEndpoints q t _ hq he⟩

theorem map_path (f : Hom X Y) {t : X.Time} {a b : X.Individual}
    (h : Path (X.toModel.part t) a b) :
    Path (Y.toModel.part (f.time t)) (f.individual a) (f.individual b) := by
  induction h with
  | edge h => exact Path.edge (f.map_part h)
  | join _ _ ih1 ih2 => exact Path.join ih1 ih2

theorem map_active_scope (f : Hom X Y) {t : X.Time} {root a : X.Individual}
    (h : X.toModel.activeScope t root a) :
    Y.toModel.activeScope (f.time t) (f.individual root) (f.individual a) := by
  refine ⟨f.mapExists (.inl root) t h.1,?_⟩
  rcases h.2 with he | hp
  · exact Or.inl (congrArg f.individual he)
  · exact Or.inr (f.map_path hp)

theorem acyclic_of_target (f : Hom X Y) (valid : Y.toModel.HolarchyValid) :
    ∀ t i, X.toModel.individualExists i t → ¬ Path (X.toModel.part t) i i := by
  intro t i hi hp
  exact valid.2 (f.time t) (f.individual i)
    (f.mapExists (.inl i) t hi) (f.map_path hp)

theorem valid_of_target (f : Hom X Y) (wf : X.toModel.WellFormed)
    (valid : Y.toModel.HolarchyValid) : X.toModel.HolarchyValid :=
  ⟨wf,f.acyclic_of_target valid⟩

end Hom

open CategoryTheory

instance : Category.{0} (ModelOver sig) where
  Hom := ModelOver.Hom
  id := Hom.identity
  comp := Hom.compose
  id_comp := Hom.identity_comp
  comp_id := Hom.comp_identity
  assoc := Hom.comp_assoc

-- Validity is a restriction on objects, not a hidden premise of every map.
abbrev Valid (sig : CoreSignature) := {m : ModelOver sig // m.toModel.HolarchyValid}

instance : Category.{0} (Valid sig) where
  Hom X Y := ModelOver.Hom X.val Y.val
  id X := Hom.identity X.val
  comp := Hom.compose
  id_comp := Hom.identity_comp
  comp_id := Hom.comp_identity
  assoc := Hom.comp_assoc

def includeValid (sig : CoreSignature) : Valid sig ⥤ ModelOver sig where
  obj X := X.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def individualFunctor (sig : CoreSignature) : ModelOver sig ⥤ Type where
  obj X := X.Individual
  map f := asHom f.individual
  map_id _ := rfl
  map_comp _ _ := rfl

def relationshipFunctor (sig : CoreSignature) : ModelOver sig ⥤ Type where
  obj X := X.Relationship
  map f := asHom f.relationship
  map_id _ := rfl
  map_comp _ _ := rfl

def timeFunctor (sig : CoreSignature) : ModelOver sig ⥤ Type where
  obj X := X.Time
  map f := asHom f.time
  map_id _ := rfl
  map_comp _ _ := rfl

def identifierFunctor (sig : CoreSignature) : ModelOver sig ⥤ Type where
  obj X := X.Identifier
  map f := asHom f.identifier
  map_id _ := rfl
  map_comp _ _ := rfl

end ModelOver
end Holarchy
