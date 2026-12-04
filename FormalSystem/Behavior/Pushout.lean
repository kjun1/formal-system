import FormalSystem.Behavior.Category
import FormalSystem.Foundation.Gluing
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

set_option warningAsError true

namespace Holarchy
namespace TransitionObject

open CategoryTheory CategoryTheory.Limits CarrierGluing

variable {A : Type} {C L R : TransitionObject A}

/-- Identify states along the common LTS. Initiality and transitions
    are the union of the component images. This is a gluing construction,
    not a synchronized product or a claim of local trace completeness. -/
def pushoutObject (f : C ⟶ L) (g : C ⟶ R) : TransitionObject A where
  carrier := Carrier f.state g.state
  model :=
    { initial := fun x =>
        (∃ s, L.model.initial s ∧ left f.state g.state s = x) ∨
        (∃ s, R.model.initial s ∧ right f.state g.state s = x)
      step := fun x a y =>
        (∃ s t, L.model.step s a t ∧
          left f.state g.state s = x ∧ left f.state g.state t = y) ∨
        (∃ s t, R.model.step s a t ∧
          right f.state g.state s = x ∧ right f.state g.state t = y) }

def pushoutLeft (f : C ⟶ L) (g : C ⟶ R) : L ⟶ pushoutObject f g where
  state := left f.state g.state
  mapInitial s h := Or.inl ⟨s,h,rfl⟩
  mapStep s _ t h := Or.inl ⟨s,t,h,rfl,rfl⟩

def pushoutRight (f : C ⟶ L) (g : C ⟶ R) : R ⟶ pushoutObject f g where
  state := right f.state g.state
  mapInitial s h := Or.inr ⟨s,h,rfl⟩
  mapStep s _ t h := Or.inr ⟨s,t,h,rfl,rfl⟩

theorem pushout_commutes (f : C ⟶ L) (g : C ⟶ R) :
    f ≫ pushoutLeft f g = g ≫ pushoutRight f g := by
  apply Hom.ext_state
  funext x
  exact agree f.state g.state x

def pushoutCocone (f : C ⟶ L) (g : C ⟶ R) : PushoutCocone f g :=
  PushoutCocone.mk (pushoutLeft f g) (pushoutRight f g) (pushout_commutes f g)

def pushoutDescend (f : C ⟶ L) (g : C ⟶ R)
    (c : PushoutCocone f g) : pushoutObject f g ⟶ c.pt where
  state := descend f.state g.state c.inl.state c.inr.state
    (fun x => congrArg (fun h : C ⟶ c.pt => h.state x) c.condition)
  mapInitial := by
    intro x hx
    rcases hx with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
    · exact c.inl.mapInitial s hs
    · exact c.inr.mapInitial s hs
  mapStep := by
    intro x a y hs
    rcases hs with ⟨s,t,ht,rfl,rfl⟩ | ⟨s,t,ht,rfl,rfl⟩
    · exact c.inl.mapStep s a t ht
    · exact c.inr.mapStep s a t ht

/-- The unique state map induced by a cocone also preserves initiality
    and labeled transitions, giving a colimit in the LTS category. -/
def pushoutIsColimit (f : C ⟶ L) (g : C ⟶ R) :
    IsColimit (pushoutCocone f g) := by
  unfold pushoutCocone
  refine PushoutCocone.IsColimit.mk (pushout_commutes f g) (pushoutDescend f g) ?_ ?_ ?_
  · intro c
    apply Hom.ext_state
    rfl
  · intro c
    apply Hom.ext_state
    rfl
  · intro c h hl hr
    apply Hom.ext_state
    exact descend_unique f.state g.state c.inl.state c.inr.state
      (fun x => congrArg (fun k : C ⟶ c.pt => k.state x) c.condition) h.state
      (fun x => congrArg (fun k : L ⟶ c.pt => k.state x) hl)
      (fun x => congrArg (fun k : R ⟶ c.pt => k.state x) hr)

/-- A predicate descends to the identified carrier when its truth
    agrees at every identified state of the common system. -/
def pushoutPredicate (f : C ⟶ L) (g : C ⟶ R)
    (p : L.carrier → Prop) (q : R.carrier → Prop)
    (compat : ∀ x, p (f.state x) ↔ q (g.state x)) :
    (pushoutObject f g).carrier → Prop :=
  descend f.state g.state p q (fun x => propext (compat x))

-- Local invariants restricted to local reachable states are not enough:
-- gluing may make formerly unreachable states reachable. Use closure
-- over all component steps and agreement on the overlap.
theorem pushout_invariant (f : C ⟶ L) (g : C ⟶ R)
    (p : L.carrier → Prop) (q : R.carrier → Prop)
    (compat : ∀ x, p (f.state x) ↔ q (g.state x))
    (initL : ∀ s, L.model.initial s → p s)
    (initR : ∀ s, R.model.initial s → q s)
    (closedL : ∀ s a t, p s → L.model.step s a t → p t)
    (closedR : ∀ s a t, q s → R.model.step s a t → q t) :
    (pushoutObject f g).model.Invariant (pushoutPredicate f g p q compat) := by
  apply LTS.invariant_induction
  · intro x hx
    rcases hx with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
    · exact initL s hs
    · exact initR s hs
  · intro x a y hp hs
    rcases hs with ⟨s,t,ht,rfl,rfl⟩ | ⟨s,t,ht,rfl,rfl⟩
    · exact closedL s a t hp ht
    · exact closedR s a t hp ht

theorem pushout_trace_inclusions (f : C ⟶ L) (g : C ⟶ R) :
    L.model.TraceRefines (pushoutObject f g).model ∧
      R.model.TraceRefines (pushoutObject f g).model :=
  ⟨(pushoutLeft f g).trace_refines,(pushoutRight f g).trace_refines⟩

end TransitionObject
end Holarchy
