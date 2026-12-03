import FormalSystem.SharedComposition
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
end Holarchy
