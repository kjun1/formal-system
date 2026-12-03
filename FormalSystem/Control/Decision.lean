import FormalSystem.Design.Allocation
import FormalSystem.Behavior.Composition

set_option warningAsError true

namespace Holarchy

abbrev Belief (S : Type) := S → Prop

/-- Observations constrain the set of candidate states. This relation
    may be nondeterministic or non-injective. -/
structure ObservationModel (S O : Type) where
  compatible : S → O → Prop

namespace Belief

variable {S A O : Type}

def Sound (k : Belief S) (actual : S) : Prop := k actual

def Includes (small large : Belief S) : Prop :=
  ∀ s, small s → large s

def predict (b : LTS S A) (k : Belief S) (a : A) : Belief S :=
  fun t => ∃ s, k s ∧ b.step s a t

def condition (m : ObservationModel S O) (k : Belief S) (o : O) : Belief S :=
  fun s => k s ∧ m.compatible s o

def update (b : LTS S A) (m : ObservationModel S O)
    (k : Belief S) (a : A) (o : O) : Belief S :=
  condition m (predict b k a) o

theorem predict_sound (b : LTS S A) {k : Belief S} {s t : S} {a : A}
    (hk : k.Sound s) (hs : b.step s a t) :
    (predict b k a).Sound t :=
  ⟨s,hk,hs⟩

theorem condition_sound (m : ObservationModel S O)
    {k : Belief S} {s : S} {o : O}
    (hk : k.Sound s) (ho : m.compatible s o) :
    (condition m k o).Sound s :=
  ⟨hk,ho⟩

theorem update_sound (b : LTS S A) (m : ObservationModel S O)
    {k : Belief S} {s t : S} {a : A} {o : O}
    (hk : k.Sound s) (hs : b.step s a t) (ho : m.compatible t o) :
    (update b m k a o).Sound t :=
  condition_sound m (predict_sound b hk hs) ho

theorem predict_mono (b : LTS S A) {small large : Belief S}
    (incl : Includes small large) (a : A) :
    Includes (predict b small a) (predict b large a) := by
  intro t ht
  obtain ⟨s,hk,hs⟩ := ht
  exact ⟨s,incl s hk,hs⟩

theorem condition_narrows (m : ObservationModel S O) (k : Belief S) (o : O) :
    Includes (condition m k o) k :=
  fun _ h => h.1

theorem update_mono (b : LTS S A) (m : ObservationModel S O)
    {small large : Belief S} (incl : Includes small large) (a : A) (o : O) :
    Includes (update b m small a o) (update b m large a o) :=
  fun s h => ⟨predict_mono b incl a s h.1,h.2⟩

-- Existence and safety must be checked separately for every candidate.
def EnabledForAll (b : LTS S A) (k : Belief S) (a : A) : Prop :=
  ∀ s, k s → ∃ t, b.step s a t

def StepSafe (b : LTS S A) (k : Belief S) (a : A) (safe : S → Prop) : Prop :=
  ∀ s t, k s → b.step s a t → safe t

def RobustAction (b : LTS S A) (k : Belief S) (a : A)
    (permitted : S → A → Prop) (safe : S → Prop) : Prop :=
  (∃ s, k s) ∧ EnabledForAll b k a ∧
    (∀ s, k s → permitted s a) ∧ StepSafe b k a safe

theorem robust_action_actual (b : LTS S A) {k : Belief S}
    {a : A} {permitted : S → A → Prop} {safe : S → Prop} {s : S}
    (h : RobustAction b k a permitted safe) (hk : k.Sound s) :
    permitted s a ∧ (∃ t, b.step s a t) ∧
      (∀ t, b.step s a t → safe t) :=
  ⟨h.2.2.1 s hk,h.2.1 s hk,fun t ht => h.2.2.2 s t hk ht⟩

theorem robust_action_narrows (b : LTS S A)
    {small large : Belief S} {a : A}
    {permitted : S → A → Prop} {safe : S → Prop}
    (incl : Includes small large) (nonempty : ∃ s, small s)
    (h : RobustAction b large a permitted safe) :
    RobustAction b small a permitted safe :=
  ⟨nonempty,fun s hs => h.2.1 s (incl s hs),
   fun s hs => h.2.2.1 s (incl s hs),
   fun s t hs ht => h.2.2.2 s t (incl s hs) ht⟩

end Belief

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
