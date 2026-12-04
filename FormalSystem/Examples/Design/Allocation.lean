import FormalSystem.Design.Allocation

set_option warningAsError true

namespace Holarchy
namespace DesignExamples

abbrev Outcome := Bool × Bool

-- Two separate desired effects: stored information and retrievability.
def goal (h : Outcome) : Prop := h.1 = true ∧ h.2 = true

def requirements (r : Bool) : Requirement Unit Outcome where
  target := ()
  premise := fun _ => True
  promise := fun h => if r then h.2 = true else h.1 = true

-- The same predicate pair does not identify the target of a requirement.
example (i j : Bool) (c : Contract Outcome) :
    let r : Requirement Bool Outcome := { toContract := c, target := i }
    let s : Requirement Bool Outcome := { toContract := c, target := j }
    r.toContract = s.toContract ∧ (r = s → i = j) := by
  dsimp only
  exact ⟨rfl,fun h => congrArg Requirement.target h⟩

def design : DesignTrace Bool Bool Unit Unit where
  refinedBy := Eq
  allocation := ⟨fun _ _ => True⟩
  checkedBy := fun _ _ => True

def effect (f : Bool) (h : Outcome) : Prop :=
  if f then h.2 = true else h.1 = true

def good (h : Outcome) : Prop := h = (true,true)

theorem design_covered : design.Covered (fun _ => True) := by
  intro r _
  exact ⟨⟨(),r,rfl,trivial⟩,(),trivial⟩

theorem requirements_sufficient :
    Requirement.Sufficient requirements (fun _ => True) (fun _ => True) goal := by
  intro h _ hr
  exact ⟨hr false trivial trivial,hr true trivial trivial⟩

theorem design_conforms :
    Requirement.ConformsAll requirements (fun _ => True) good := by
  apply design.requirements_from_functions requirements (fun _ => True) effect
    (fun (_ : Unit) f h => effect f h)
  · intro _ _ _ _
    exact ⟨(),trivial⟩
  · intro _ f h hh _
    change h = (true,true) at hh
    subst h
    cases f <;> rfl
  · intro _ _ _ h
    exact h
  · intro r h _ _ he
    exact he r rfl

theorem design_goal_contract : (Contract.mk (fun _ : Outcome => True) goal).Nonvacuous good := by
  constructor
  · exact Requirement.goal_contract requirements_sufficient design_conforms
  · exact ⟨(true,true),rfl,trivial⟩

-- CE-23: meeting an incomplete requirement set need not realize the goal.
theorem incomplete_requirements :
    Requirement.ConformsAll requirements (fun r => r = false)
      (fun h => h = (true,false)) ∧ ¬ goal (true,false) := by
  constructor
  · intro h hh r hr _
    change h = (true,false) at hh
    subst h
    subst r
    rfl
  · intro h
    have bad : false = true := h.2
    cases bad

-- CE-24: recorded allocation and verification links do not prove fulfillment.
theorem trace_coverage_not_conformance :
    design.Covered (fun _ => True) ∧
      ¬ Requirement.ConformsAll requirements (fun _ => True)
        (fun h => h = (false,false)) := by
  constructor
  · exact design_covered
  · intro h
    have bad : false = true := h (false,false) rfl false trivial trivial
    cases bad

def permissionOnly : AuthorityModel Unit Unit Unit where
  permitted := fun _ _ _ _ => True
  executable := fun _ _ _ _ => False

def abilityOnly : AuthorityModel Unit Unit Unit where
  permitted := fun _ _ _ _ => False
  executable := fun _ _ _ _ => True

-- CE-25: authorization and execution ability do not imply each other.
theorem authorization_independent :
    permissionOnly.permitted () () () () ∧
    ¬ permissionOnly.Admissible () () () () ∧
    abilityOnly.executable () () () () ∧
    ¬ abilityOnly.Admissible () () () () := by
  exact ⟨trivial,fun h => h.2,trivial,fun h => h.1⟩

-- CE-26: assignment does not establish capability.
theorem allocation_not_capability :
    design.allocation.Covered (fun _ => True) ∧
    ¬ design.allocation.Supported (fun _ => True) (fun _ _ => False) := by
  constructor
  · intro f _
    exact ⟨(),trivial⟩
  · intro h
    obtain ⟨_,_,hn⟩ := h false trivial
    exact hn

end DesignExamples
end Holarchy
