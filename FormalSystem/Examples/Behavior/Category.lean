import FormalSystem.Behavior.Category
import FormalSystem.Examples.Behavior.Composition

set_option warningAsError true

namespace Holarchy
namespace BehaviorCategoryExamples

open CategoryTheory CategoryTheory.Limits
open TransitionObject

def common : TransitionObject Unit where
  carrier := Bool
  model :=
    { initial := fun s => s = false
      step := fun s _ t => t = !s }

def leftModel : TransitionObject Unit where
  carrier := Bool × Nat
  model :=
    { initial := fun s => s.1 = false ∧ s.2 = 0
      step := fun s _ t => t.1 = !s.1 ∧ t.2 = s.2 + 1 }

def rightModel : TransitionObject Unit where
  carrier := Bool × Bool
  model :=
    { initial := fun s => s.1 = false ∧ s.2 = false
      step := fun s _ t => t.1 = !s.1 ∧ t.2 = !s.2 }

def leftMap : leftModel ⟶ common where
  state := Prod.fst
  mapInitial := fun _ h => h.1
  mapStep := fun _ _ _ h => h.1

def rightMap : rightModel ⟶ common where
  state := Prod.fst
  mapInitial := fun _ h => h.1
  mapStep := fun _ _ _ h => h.1

def joint : TransitionObject Unit := pullbackObject leftMap rightMap

def start : joint.carrier := ⟨((false,0),(false,false)),rfl⟩

def finish : joint.carrier := ⟨((true,1),(true,true)),rfl⟩

theorem start_initial : joint.model.initial start :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem joint_step : joint.model.step start () finish :=
  (pullback_step_iff leftMap rightMap start () finish).mpr
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem joint_trace : joint.model.FiniteTrace [()] :=
  ⟨start,finish,start_initial,LTS.Runs.cons joint_step (LTS.Runs.nil finish)⟩

theorem projection_reaches_both :
    leftModel.model.Reachable (true,1) ∧ rightModel.model.Reachable (true,true) := by
  have hr := LTS.reachable_step (LTS.reachable_initial start_initial) joint_step
  exact ⟨(leftProjection leftMap rightMap).map_reachable hr,
    (rightProjection leftMap rightMap).map_reachable hr⟩

def jointLimit : IsLimit (pullbackCone leftMap rightMap) :=
  pullbackIsLimit leftMap rightMap

-- The trace-refinement view changes the morphisms, not the model data.
example {A : Type} (X : TransitionObject A) :
    (traceObject X).toTransitionObject = X :=
  rfl

example {A : Type} (X : TraceBehavior A) :
    traceObject X.toTransitionObject = X := by
  cases X
  rfl

example {A : Type} {X Y : TransitionObject A} (f : X ⟶ Y) :
    (traceComparison A).obj X = traceObject X ∧
      (traceComparison A).obj Y = traceObject Y ∧
      (languageFunctor A).obj X = X.model.FiniteTrace :=
  ⟨rfl,rfl,rfl⟩

-- Equal finite languages give mutual refinement, not equal objects.
theorem trace_view_preserves_branching_distinction :
    let X : TransitionObject ChoiceExample.Action := ⟨ChoiceExample.Late,ChoiceExample.late⟩
    let Y : TransitionObject ChoiceExample.Action := ⟨ChoiceExample.Early,ChoiceExample.early⟩
    traceObject X ≤ traceObject Y ∧ traceObject Y ≤ traceObject X ∧
      traceObject X ≠ traceObject Y := by
  intro X Y
  refine ⟨fun w h => (ChoiceExample.same_traces w).mp h,
    fun w h => (ChoiceExample.same_traces w).mpr h,?_⟩
  intro he
  have eq : X = Y := congrArg TraceBehavior.toTransitionObject he
  have related : X.model.Bisimilar Y.model := by
    rw [← eq]
    exact LTS.Bisimilar.refl X.model
  exact ChoiceExample.not_bisimilar related

-- The same shared carrier is used by behavior and the standard Type pullback.
example {S T K : Type} (f : S → K) (g : T → K) :
    (LTS.sharedCone f g).pt = LTS.SharedState f g :=
  rfl

example {S T K : Type} (f : S → K) (g : T → K)
    (x : LTS.SharedState f g) :
    (LTS.sharedCone f g).fst x = x.val.1 ∧
      (LTS.sharedCone f g).snd x = x.val.2 :=
  ⟨rfl,rfl⟩

-- The standard lift computes both projections of the same cone point.
example {S T K : Type} (f : S → K) (g : T → K)
    (c : PullbackCone (asHom f) (asHom g)) (x : c.pt) :
    ((LTS.sharedIsLimit f g).lift c x).val.1 = c.fst x ∧
      ((LTS.sharedIsLimit f g).lift c x).val.2 = c.snd x :=
  ⟨rfl,rfl⟩

-- A pair of initial states of the same local carrier type is not
-- sufficient for gluing: the common observations must agree.
theorem incompatible_pair_absent :
    ¬ ∃ x : joint.carrier, x.val = ((true,1),(false,false)) := by
  rintro ⟨x,hx⟩
  have he := x.property
  change x.val.1.1 = x.val.2.1 at he
  rw [hx] at he
  cases he

end BehaviorCategoryExamples
end Holarchy
