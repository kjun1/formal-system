import FormalSystem.Semantics.Contract

set_option warningAsError true

namespace Holarchy

/-- Purpose is supplied by a subject in a context. A goal gives a
    predicate on outcomes; its appropriateness to a purpose is not
    determined by the predicate alone. -/
structure IntentModel (I P G C H : Type) where
  hasPurpose : I → I → P → C → Prop
  goalForPurpose : G → P → C → Prop
  goal : G → C → H → Prop
  domain : C → H → Prop

namespace IntentModel

variable {I P G C H : Type}

def AssociatedGoal (m : IntentModel I P G C H)
    (subject target : I) (g : G) (c : C) : Prop :=
  ∃ p, m.hasPurpose subject target p c ∧ m.goalForPurpose g p c

end IntentModel

namespace GoalLogic

variable {H J K : Type}

def EntailsUnder (domain detail goal : H → Prop) : Prop :=
  ∀ h, domain h → detail h → goal h

def Achievable (domain goal : H → Prop) : Prop :=
  ∃ h, domain h ∧ goal h

def allOf (selected : J → Prop) (child : J → H → Prop) (h : H) : Prop :=
  ∀ j, selected j → child j h

def anyOf (selected : J → Prop) (child : J → H → Prop) (h : H) : Prop :=
  ∃ j, selected j ∧ child j h

theorem entails_refl (domain p : H → Prop) : EntailsUnder domain p p :=
  fun _ _ hp => hp

theorem entails_trans {domain p q r : H → Prop}
    (hp : EntailsUnder domain p q) (hq : EntailsUnder domain q r) :
    EntailsUnder domain p r :=
  fun h hd hh => hq h hd (hp h hd hh)

theorem achievable_upwards {domain p q : H → Prop}
    (entails : EntailsUnder domain p q) (witness : Achievable domain p) :
    Achievable domain q := by
  obtain ⟨h, hd, hp⟩ := witness
  exact ⟨h, hd, entails h hd hp⟩

-- AND sufficiency does not assert that each child is necessary.
theorem and_refinement {domain goal : H → Prop}
    {selected : J → Prop} {child : J → H → Prop}
    (sufficient : EntailsUnder domain (allOf selected child) goal)
    {h : H} (hd : domain h) (children : ∀ j, selected j → child j h) :
    goal h :=
  sufficient h hd children

-- Each selected alternative is sufficient; exhaustiveness is separate.
theorem or_refinement {domain goal : H → Prop}
    {selected : J → Prop} {child : J → H → Prop}
    (sufficient : ∀ j, selected j → EntailsUnder domain (child j) goal) :
    EntailsUnder domain (anyOf selected child) goal := by
  intro h hd hh
  obtain ⟨j,hj,hc⟩ := hh
  exact sufficient j hj h hd hc

-- Refinement of every selected child preserves the parent sufficiency.
theorem and_refinement_nested {domain goal : H → Prop}
    {selected : J → Prop} {child : J → H → Prop}
    {selectedSub : J → K → Prop} {sub : J → K → H → Prop}
    (parent : EntailsUnder domain (allOf selected child) goal)
    (localOK : ∀ j, selected j →
      EntailsUnder domain (allOf (selectedSub j) (sub j)) (child j)) :
    EntailsUnder domain
      (fun h => ∀ j, selected j → ∀ k, selectedSub j k → sub j k h) goal := by
  intro h hd hh
  apply parent h hd
  intro j hj
  exact localOK j hj h hd (hh j hj)

end GoalLogic

/-- A requirement is normative; actual compliance is checked separately.
    The target is a role binding to an Individual. Conditions may encode
    context, time, scope, and other applicability information. -/
structure Requirement (I H : Type) where
  target : I
  condition : H → Prop
  required : H → Prop

namespace Requirement

variable {I H R : Type}

def Holds (r : Requirement I H) (h : H) : Prop :=
  r.condition h → r.required h

def toContract (r : Requirement I H) : Contract H where
  premise := r.condition
  promise := r.required

def SatisfiesAll (requirements : R → Requirement I H)
    (selected : R → Prop) (h : H) : Prop :=
  ∀ r, selected r → (requirements r).Holds h

def ConformsAll (requirements : R → Requirement I H)
    (selected : R → Prop) (language : H → Prop) : Prop :=
  ∀ h, language h → SatisfiesAll requirements selected h

def Sufficient (requirements : R → Requirement I H)
    (selected : R → Prop) (domain goal : H → Prop) : Prop :=
  GoalLogic.EntailsUnder domain (SatisfiesAll requirements selected) goal

theorem conforms_all_iff (requirements : R → Requirement I H)
    (selected : R → Prop) (language : H → Prop) :
    ConformsAll requirements selected language ↔
      ∀ r, selected r → (requirements r).toContract.Conforms language := by
  constructor
  · intro hall r hr h hh
    exact hall h hh r hr
  · intro hall h hh r hr
    exact hall r hr h hh

theorem goal_guaranteed {requirements : R → Requirement I H}
    {selected : R → Prop} {domain goal language : H → Prop}
    (sufficient : Sufficient requirements selected domain goal)
    (conforms : ConformsAll requirements selected language) :
    ∀ h, language h → domain h → goal h :=
  fun h hl hd => sufficient h hd (conforms h hl)

theorem goal_contract {requirements : R → Requirement I H}
    {selected : R → Prop} {domain goal language : H → Prop}
    (sufficient : Sufficient requirements selected domain goal)
    (conforms : ConformsAll requirements selected language) :
    (Contract.mk domain goal).Conforms language :=
  goal_guaranteed sufficient conforms

end Requirement

-- A capability is a possible result in a specified context, not an
-- assignment or an assertion that it can be forced in every environment.
structure CapabilityModel (I C H : Type) where
  possible : I → C → H → Prop

namespace CapabilityModel

variable {I C H : Type}

def Can (m : CapabilityModel I C H) (i : I) (c : C) (p : H → Prop) : Prop :=
  ∃ h, m.possible i c h ∧ p h

theorem can_weaken (m : CapabilityModel I C H)
    {i : I} {c : C} {p q : H → Prop}
    (h : m.Can i c p) (implies : ∀ x, p x → q x) :
    m.Can i c q := by
  obtain ⟨x,hx,hp⟩ := h
  exact ⟨x,hx,implies x hp⟩

end CapabilityModel

/-- A functional role describes an effect in a context, and associates
    it with a goal. Mathematical function application is a separate notion. -/
structure FunctionSpec (G C H : Type) where
  goal : G
  context : C
  effect : H → Prop

namespace FunctionSpec

variable {I P G C H : Type}

def Contributes (f : FunctionSpec G C H) (intent : IntentModel I P G C H) : Prop :=
  GoalLogic.EntailsUnder (intent.domain f.context) f.effect
    (intent.goal f.goal f.context)

def Realizable (f : FunctionSpec G C H) (intent : IntentModel I P G C H)
    (cap : CapabilityModel I C H) (i : I) : Prop :=
  cap.Can i f.context (fun h => intent.domain f.context h ∧ f.effect h)

def Fulfilled (f : FunctionSpec G C H) (intent : IntentModel I P G C H)
    (language : H → Prop) : Prop :=
  (Contract.mk (intent.domain f.context) f.effect).Nonvacuous language

theorem realizable_goal (f : FunctionSpec G C H) (intent : IntentModel I P G C H)
    (cap : CapabilityModel I C H) {i : I}
    (contributes : f.Contributes intent) (realizable : f.Realizable intent cap i) :
    cap.Can i f.context (fun h =>
      intent.domain f.context h ∧ intent.goal f.goal f.context h) := by
  obtain ⟨h,hp,hd,he⟩ := realizable
  exact ⟨h,hp,hd,contributes h hd he⟩

theorem fulfilled_goal (f : FunctionSpec G C H) (intent : IntentModel I P G C H)
    {language : H → Prop}
    (contributes : f.Contributes intent) (fulfilled : f.Fulfilled intent language) :
    (Contract.mk (intent.domain f.context) (intent.goal f.goal f.context)).Nonvacuous language := by
  constructor
  · intro h hl hd
    exact contributes h hd (fulfilled.1 h hl hd)
  · exact fulfilled.2

end FunctionSpec
end Holarchy
