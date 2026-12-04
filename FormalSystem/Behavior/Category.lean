import FormalSystem.Behavior.Shared
import Mathlib.CategoryTheory.Types
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Set.Lattice

set_option warningAsError true

namespace Holarchy

open CategoryTheory CategoryTheory.Limits

namespace LTS

variable {S T K : Type}

def sharedFst (f : S → K) (g : T → K) :
    SharedState f g ⟶ S := fun x => x.val.1

def sharedSnd (f : S → K) (g : T → K) :
    SharedState f g ⟶ T := fun x => x.val.2

theorem shared_commutes (f : S → K) (g : T → K) :
    sharedFst f g ≫ asHom f = sharedSnd f g ≫ asHom g := by
  funext x
  exact x.property

def sharedCone (f : S → K) (g : T → K) :
    PullbackCone (asHom f) (asHom g) :=
  PullbackCone.mk (sharedFst f g) (sharedSnd f g) (shared_commutes f g)

def sharedLift (f : S → K) (g : T → K)
    (c : PullbackCone (asHom f) (asHom g)) : c.pt ⟶ SharedState f g :=
  fun x => ⟨(c.fst x,c.snd x),congrFun c.condition x⟩

-- Universal property of the actual shared state carrier in Type.
-- This does not assert that the synchronized LTS is a categorical
-- pullback of transition systems.
def sharedIsLimit (f : S → K) (g : T → K) :
    IsLimit (sharedCone f g) := by
  unfold sharedCone
  refine PullbackCone.IsLimit.mk (shared_commutes f g) (sharedLift f g) ?_ ?_ ?_
  · intro c
    rfl
  · intro c
    rfl
  · intro c m hl hr
    funext x
    apply Subtype.ext
    exact Prod.ext (congrFun hl x) (congrFun hr x)

end LTS

-- A thin category based on finite-trace refinement. Two distinct
-- models can be mutually refining; therefore this is a preorder.
structure TraceBehavior (A : Type) where
  carrier : Type
  model : LTS carrier A

namespace TraceBehavior

variable {A : Type}

def language (b : TraceBehavior A) : Set (List A) :=
  b.model.FiniteTrace

instance : Preorder (TraceBehavior A) where
  le := fun b c => b.model.TraceRefines c.model
  le_refl := fun b => LTS.trace_refines_refl b.model
  le_trans := fun _ _ _ h k => LTS.trace_refines_trans h k

theorem le_iff_language_inclusion (b c : TraceBehavior A) :
    b ≤ c ↔ b.language ⊆ c.language := by
  constructor
  · intro h w hw
    exact h w hw
  · intro h w hw
    exact h hw

theorem language_monotone : Monotone (language (A := A)) :=
  fun b c h => (le_iff_language_inclusion b c).mp h

def traceFunctor (A : Type) : TraceBehavior A ⥤ Set (List A) :=
  (language_monotone (A := A)).functor

theorem traceFunctor_obj (b : TraceBehavior A) :
    (traceFunctor A).obj b = b.language :=
  rfl

-- Simulation supplies a morphism in the refinement category, and its
-- image gives the corresponding language inclusion.
def homOfSimulation {b c : TraceBehavior A}
    {R : b.carrier → c.carrier → Prop} (h : LTS.Simulation b.model c.model R) :
    b ⟶ c :=
  homOfLE h.trace_refines

theorem traceFunctor_simulation {b c : TraceBehavior A}
    {R : b.carrier → c.carrier → Prop} (h : LTS.Simulation b.model c.model R) :
    b.language ⊆ c.language :=
  leOfHom ((traceFunctor A).map (homOfSimulation h))

end TraceBehavior

/-- A fixed-label transition system with a chosen state carrier.
    Unlike TraceBehavior, this category retains explicit state maps. -/
structure TransitionObject (A : Type) where
  carrier : Type
  model : LTS carrier A

namespace TransitionObject

variable {A : Type}

/-- Morphisms preserve initial states and labeled transitions. They do
    not necessarily reflect transitions or preserve input availability. -/
structure Hom (X Y : TransitionObject A) where
  state : X.carrier → Y.carrier
  mapInitial : ∀ s, X.model.initial s → Y.model.initial (state s)
  mapStep : ∀ s a t, X.model.step s a t → Y.model.step (state s) a (state t)

namespace Hom

variable {X Y Z W : TransitionObject A}

theorem ext_state {f g : Hom X Y} (h : f.state = g.state) : f = g := by
  cases f
  cases g
  cases h
  rfl

def identity (X : TransitionObject A) : Hom X X where
  state := id
  mapInitial := fun _ h => h
  mapStep := fun _ _ _ h => h

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  state s := g.state (f.state s)
  mapInitial s h := g.mapInitial _ (f.mapInitial s h)
  mapStep s a t h := g.mapStep _ a _ (f.mapStep s a t h)

theorem identity_comp (f : Hom X Y) : (identity X).compose f = f := by
  apply ext_state
  rfl

theorem comp_identity (f : Hom X Y) : f.compose (identity Y) = f := by
  apply ext_state
  rfl

theorem comp_assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    (f.compose g).compose h = f.compose (g.compose h) := by
  apply ext_state
  rfl

theorem toSimulation (f : Hom X Y) :
    LTS.Simulation X.model Y.model (fun s t => f.state s = t) := by
  constructor
  · intro s hs
    exact ⟨f.state s,f.mapInitial s hs,rfl⟩
  · intro s t a u he hs
    subst t
    exact ⟨f.state u,f.mapStep s a u hs,rfl⟩

def ofSimulation (f : X.carrier → Y.carrier)
    (sim : LTS.Simulation X.model Y.model (fun s t => f s = t)) : Hom X Y where
  state := f
  mapInitial := by
    intro s hs
    obtain ⟨t,ht,he⟩ := sim.initialMatch s hs
    rw [he]
    exact ht
  mapStep := by
    intro s a u hs
    obtain ⟨v,hv,he⟩ := sim.stepMatch s (f s) a u rfl hs
    rw [he]
    exact hv

theorem functional_simulation_iff (f : X.carrier → Y.carrier) :
    LTS.Simulation X.model Y.model (fun s t => f s = t) ↔
      (∀ s, X.model.initial s → Y.model.initial (f s)) ∧
      (∀ s a t, X.model.step s a t → Y.model.step (f s) a (f t)) := by
  constructor
  · intro h
    exact ⟨(ofSimulation f h).mapInitial,(ofSimulation f h).mapStep⟩
  · intro h
    exact (show Hom X Y from ⟨f,h.1,h.2⟩).toSimulation

theorem map_run (f : Hom X Y) {s t : X.carrier} {w : List A}
    (h : X.model.Runs s w t) : Y.model.Runs (f.state s) w (f.state t) := by
  induction h with
  | nil _ => exact LTS.Runs.nil _
  | cons hs _ ih => exact LTS.Runs.cons (f.mapStep _ _ _ hs) ih

theorem map_reachable (f : Hom X Y) {s : X.carrier}
    (h : X.model.Reachable s) : Y.model.Reachable (f.state s) := by
  obtain ⟨i,w,hi,hr⟩ := h
  exact ⟨f.state i,w,f.mapInitial i hi,f.map_run hr⟩

theorem trace_refines (f : Hom X Y) : X.model.TraceRefines Y.model :=
  f.toSimulation.trace_refines

end Hom

instance : Category.{0} (TransitionObject A) where
  Hom := TransitionObject.Hom
  id := Hom.identity
  comp := Hom.compose
  id_comp := Hom.identity_comp
  comp_id := Hom.comp_identity
  assoc := Hom.comp_assoc

def stateFunctor (A : Type) : TransitionObject A ⥤ Type where
  obj X := X.carrier
  map f := asHom f.state
  map_id _ := rfl
  map_comp _ _ := rfl

def reachableFunctor (A : Type) : TransitionObject A ⥤ Type where
  obj X := Subtype X.model.Reachable
  map f := asHom (fun x => ⟨f.state x.val,f.map_reachable x.property⟩)
  map_id _ := by
    funext x
    apply Subtype.ext
    rfl
  map_comp _ _ := by
    funext x
    apply Subtype.ext
    rfl

def traceObject (X : TransitionObject A) : TraceBehavior A :=
  ⟨X.carrier,X.model⟩

-- Forget the explicit state map but retain the direction of behavioral
-- refinement in the existing thin category.
def traceComparison (A : Type) : TransitionObject A ⥤ TraceBehavior A where
  obj := traceObject
  map {X Y} f := TraceBehavior.homOfSimulation
    (b := traceObject X) (c := traceObject Y) f.toSimulation
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def languageFunctor (A : Type) : TransitionObject A ⥤ Set (List A) :=
  traceComparison A ⋙ TraceBehavior.traceFunctor A

theorem language_obj (X : TransitionObject A) :
    (languageFunctor A).obj X = X.model.FiniteTrace :=
  rfl

section Pullback

variable {L R K : TransitionObject A}

/-- With every action synchronized, the shared product is the pullback
    of state-map morphisms. Arbitrary interleaving is not this limit. -/
def pullbackObject (f : L ⟶ K) (g : R ⟶ K) : TransitionObject A where
  carrier := LTS.SharedState f.state g.state
  model := LTS.sharedProduct (fun _ => True) L.model R.model f.state g.state

theorem pullback_initial_iff (f : L ⟶ K) (g : R ⟶ K)
    (x : (pullbackObject f g).carrier) :
    (pullbackObject f g).model.initial x ↔
      L.model.initial x.val.1 ∧ R.model.initial x.val.2 :=
  Iff.rfl

theorem pullback_step_iff (f : L ⟶ K) (g : R ⟶ K)
    (x : (pullbackObject f g).carrier) (a : A)
    (y : (pullbackObject f g).carrier) :
    (pullbackObject f g).model.step x a y ↔
      L.model.step x.val.1 a y.val.1 ∧ R.model.step x.val.2 a y.val.2 := by
  constructor
  · intro h
    rcases h with ⟨_,hl,hr⟩ | ⟨hn,_⟩
    · exact ⟨hl,hr⟩
    · exact False.elim (hn trivial)
  · intro h
    exact Or.inl ⟨trivial,h.1,h.2⟩

def leftProjection (f : L ⟶ K) (g : R ⟶ K) : pullbackObject f g ⟶ L where
  state x := x.val.1
  mapInitial x h := ((pullback_initial_iff f g x).mp h).1
  mapStep x a y h := ((pullback_step_iff f g x a y).mp h).1

def rightProjection (f : L ⟶ K) (g : R ⟶ K) : pullbackObject f g ⟶ R where
  state x := x.val.2
  mapInitial x h := ((pullback_initial_iff f g x).mp h).2
  mapStep x a y h := ((pullback_step_iff f g x a y).mp h).2

theorem pullback_commutes (f : L ⟶ K) (g : R ⟶ K) :
    leftProjection f g ≫ f = rightProjection f g ≫ g := by
  apply Hom.ext_state
  funext x
  exact x.property

def pullbackCone (f : L ⟶ K) (g : R ⟶ K) : PullbackCone f g :=
  PullbackCone.mk (leftProjection f g) (rightProjection f g) (pullback_commutes f g)

def pullbackLift (f : L ⟶ K) (g : R ⟶ K)
    (c : PullbackCone f g) : c.pt ⟶ pullbackObject f g where
  state x :=
    ⟨(c.fst.state x,c.snd.state x),
      congrArg (fun h : c.pt ⟶ K => h.state x) c.condition⟩
  mapInitial := by
    intro x hx
    exact ⟨c.fst.mapInitial x hx,c.snd.mapInitial x hx⟩
  mapStep := by
    intro x a y hs
    apply (pullback_step_iff f g _ a _).mpr
    exact ⟨c.fst.mapStep x a y hs,c.snd.mapStep x a y hs⟩

/-- Universal property in the category of LTS objects, not merely in
    Type. The unique lift preserves initial states and all transitions. -/
def pullbackIsLimit (f : L ⟶ K) (g : R ⟶ K) :
    IsLimit (pullbackCone f g) := by
  unfold pullbackCone
  refine PullbackCone.IsLimit.mk (pullback_commutes f g) (pullbackLift f g) ?_ ?_ ?_
  · intro c
    apply Hom.ext_state
    rfl
  · intro c
    apply Hom.ext_state
    rfl
  · intro c h hl hr
    apply Hom.ext_state
    funext x
    apply Subtype.ext
    exact Prod.ext
      (congrArg (fun q : c.pt ⟶ L => q.state x) hl)
      (congrArg (fun q : c.pt ⟶ R => q.state x) hr)

end Pullback

end TransitionObject

end Holarchy
