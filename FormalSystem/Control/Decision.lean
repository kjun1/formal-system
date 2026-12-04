import FormalSystem.Behavior.LTS

set_option warningAsError true

namespace Holarchy

/-- Decision constraints are independent predicates, evaluated before preference. -/
structure ChoiceSpace (U : Type) where
  candidate : U → Prop
  feasible : U → Prop
  authorized : U → Prop
  compliant : U → Prop

namespace ChoiceSpace

variable {U : Type}

def Admissible (c : ChoiceSpace U) (u : U) : Prop :=
  c.candidate u ∧ c.feasible u ∧ c.authorized u ∧ c.compliant u

def Empty (c : ChoiceSpace U) : Prop :=
  ∀ u, ¬ c.Admissible u

-- The preference relation is supplied; no total order is assumed.
def StrictlyBetter (atLeast : U → U → Prop) (u v : U) : Prop :=
  atLeast u v ∧ ¬ atLeast v u

def Maximal (c : ChoiceSpace U) (atLeast : U → U → Prop) (u : U) : Prop :=
  c.Admissible u ∧ ∀ v, c.Admissible v → ¬ StrictlyBetter atLeast v u

def Greatest (c : ChoiceSpace U) (atLeast : U → U → Prop) (u : U) : Prop :=
  c.Admissible u ∧ ∀ v, c.Admissible v → atLeast u v

theorem greatest_maximal (c : ChoiceSpace U) {atLeast : U → U → Prop} {u : U}
    (h : c.Greatest atLeast u) : c.Maximal atLeast u :=
  ⟨h.1,fun v hv hb => hb.2 (h.2 v hv)⟩

theorem empty_no_selection (c : ChoiceSpace U) (h : c.Empty) {u : U} :
    ¬ c.Admissible u := h u

-- A partial decision is allowed to decline to choose.
def DecisionSound (c : ChoiceSpace U) (selected : Option U) : Prop :=
  ∀ u, selected = some u → c.Admissible u

theorem sound_selection (c : ChoiceSpace U) {selected : Option U}
    (h : c.DecisionSound selected) {u : U} (hs : selected = some u) :
    c.Admissible u := h u hs

theorem empty_decision_none (c : ChoiceSpace U) {selected : Option U}
    (h : c.Empty) (ok : c.DecisionSound selected) : selected = none := by
  cases selected with
  | none => rfl
  | some u => exact False.elim (h u (ok u rfl))

end ChoiceSpace

namespace LTS

variable {S A : Type}

-- A finite open-loop plan is robust when every prescribed step has a
-- successor and every possible branch reaches a goal state.
def RobustPlan (b : LTS S A) (goal : S → Prop) : List A → S → Prop
  | [], s => goal s
  | a :: tail, s =>
    (∃ t, b.step s a t) ∧ ∀ t, b.step s a t → RobustPlan b goal tail t

theorem robust_plan_exists (b : LTS S A) (goal : S → Prop)
    (w : List A) {s : S} (h : b.RobustPlan goal w s) :
    ∃ t, b.Runs s w t ∧ goal t := by
  induction w generalizing s with
  | nil => exact ⟨s,Runs.nil s,h⟩
  | cons a tail ih =>
    obtain ⟨⟨u,hu⟩,all⟩ := h
    obtain ⟨t,hr,hg⟩ := ih (all u hu)
    exact ⟨t,Runs.cons hu hr,hg⟩

theorem robust_plan_all (b : LTS S A) (goal : S → Prop)
    {s t : S} {w : List A} (run : b.Runs s w t)
    (h : b.RobustPlan goal w s) : goal t := by
  induction run with
  | nil _ => exact h
  | cons hs _ ih => exact ih (h.2 _ hs)

end LTS
end Holarchy
