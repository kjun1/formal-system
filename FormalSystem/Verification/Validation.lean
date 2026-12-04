import FormalSystem.Design.Intent

set_option warningAsError true

namespace Holarchy

-- Formal validation checks stated goals and domain assumptions; it cannot
-- decide whether those goals are the right ones for the stakeholders.
namespace Validation

variable {H I R : Type}

def FormallyAdequate (requirements : R → Requirement I H)
    (selected : R → Prop) (domain goal : H → Prop) : Prop :=
  Requirement.Sufficient requirements selected domain goal ∧
  GoalLogic.Achievable domain (Requirement.SatisfiesAll requirements selected)

theorem goal_achievable {requirements : R → Requirement I H}
    {selected : R → Prop} {domain goal : H → Prop}
    (h : FormallyAdequate requirements selected domain goal) :
    GoalLogic.Achievable domain goal :=
  GoalLogic.achievable_upwards h.1 h.2

-- A model-level guarantee applies to the target only with an explicit
-- representation of the actual context and reflection of the goal.
theorem actual_goal {Actual : Type} {requirements : R → Requirement I H}
    {selected : R → Prop} {domain goal language : H → Prop}
    (view : Actual → H) (actualDomain actualGoal : Actual → Prop)
    (sufficient : Requirement.Sufficient requirements selected domain goal)
    (conforms : Requirement.ConformsAll requirements selected language)
    (domainSound : ∀ x, actualDomain x → domain (view x))
    (goalReflects : ∀ x, actualDomain x → goal (view x) → actualGoal x)
    {x : Actual} (hd : actualDomain x) (hl : language (view x)) :
    actualGoal x :=
  goalReflects x hd (Requirement.goal_guaranteed sufficient conforms
    (view x) hl (domainSound x hd))

end Validation

end Holarchy
