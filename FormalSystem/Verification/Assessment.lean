import FormalSystem.Control.Decision
import FormalSystem.Design.Intent
import FormalSystem.Semantics.Specification

set_option warningAsError true

namespace Holarchy

inductive Verdict where
  | passed | failed | unknown
  deriving DecidableEq, Repr

/-- Observation, partial measurement and judgment have distinct roles.
    The criterion is supplied, not derived from the measurement. -/
structure Assessment (S O V : Type) where
  observation : ObservationModel S O
  measure : O → Option V
  accepts : V → Bool

namespace Assessment

variable {S O V : Type}

def evaluate (a : Assessment S O V) (o : O) : Verdict :=
  match a.measure o with
  | none => .unknown
  | some v => if a.accepts v then .passed else .failed

theorem unknown_iff (a : Assessment S O V) (o : O) :
    a.evaluate o = .unknown ↔ a.measure o = none := by
  cases hm : a.measure o with
  | none => simp [evaluate,hm]
  | some v => cases hj : a.accepts v <;> simp [evaluate,hm,hj]

theorem pass_iff (a : Assessment S O V) (o : O) :
    a.evaluate o = .passed ↔ ∃ v, a.measure o = some v ∧ a.accepts v = true := by
  cases hm : a.measure o with
  | none => simp [evaluate,hm]
  | some v => cases hj : a.accepts v <;> simp [evaluate,hm,hj]

theorem fail_iff (a : Assessment S O V) (o : O) :
    a.evaluate o = .failed ↔ ∃ v, a.measure o = some v ∧ a.accepts v = false := by
  cases hm : a.measure o with
  | none => simp [evaluate,hm]
  | some v => cases hj : a.accepts v <;> simp [evaluate,hm,hj]

-- A measurement or judgment is not evidence of a property without
-- a sound interpretation of the measurement in the target domain.
def PassSound (a : Assessment S O V) (property : S → Prop) : Prop :=
  ∀ s o v, a.observation.compatible s o → a.measure o = some v →
    a.accepts v = true → property s

def FailSound (a : Assessment S O V) (property : S → Prop) : Prop :=
  ∀ s o v, a.observation.compatible s o → a.measure o = some v →
    a.accepts v = false → ¬ property s

theorem pass_sound (a : Assessment S O V) {property : S → Prop}
    (sound : a.PassSound property) {s : S} {o : O}
    (compatible : a.observation.compatible s o) (passed : a.evaluate o = .passed) :
    property s := by
  obtain ⟨v,hm,hv⟩ := (a.pass_iff o).mp passed
  exact sound s o v compatible hm hv

theorem fail_sound (a : Assessment S O V) {property : S → Prop}
    (sound : a.FailSound property) {s : S} {o : O}
    (compatible : a.observation.compatible s o) (failed : a.evaluate o = .failed) :
    ¬ property s := by
  obtain ⟨v,hm,hv⟩ := (a.fail_iff o).mp failed
  exact sound s o v compatible hm hv

end Assessment

/-- Evidence records are not truth values. Acceptance, applicability to a
    particular model, and support for a claim are distinct predicates. -/
structure EvidenceModel (E C M : Type) where
  accepted : E → Prop
  applicable : E → M → Prop
  supports : E → C → Prop
  truth : C → M → Prop

namespace EvidenceModel

variable {E C M : Type}

def Warranted (e : EvidenceModel E C M) (c : C) (m : M) : Prop :=
  ∃ r, e.accepted r ∧ e.applicable r m ∧ e.supports r c

def Sound (e : EvidenceModel E C M) : Prop :=
  ∀ r c m, e.accepted r → e.applicable r m → e.supports r c → e.truth c m

theorem warranted_truth (e : EvidenceModel E C M) (sound : e.Sound)
    {c : C} {m : M} (h : e.Warranted c m) : e.truth c m := by
  obtain ⟨r,ha,hv,hs⟩ := h
  exact sound r c m ha hv hs

end EvidenceModel

/-- Conditional proof, applicability, and satisfaction in a concrete
    model are recorded separately. -/
structure VerificationObligation (M : Type) where
  assumption : M → Prop
  claim : M → Prop

namespace VerificationObligation

variable {M F : Type}

def Verified (v : VerificationObligation M) : Prop :=
  ∀ m, v.assumption m → v.claim m

def Applicable (v : VerificationObligation M) : Prop :=
  ∃ m, v.assumption m

def DischargedAt (v : VerificationObligation M) (m : M) : Prop :=
  v.assumption m ∧ v.claim m

def fromSpec (sem : Semantics M F) (domain : M → Prop)
    (spec : Specification F) : VerificationObligation M where
  assumption := domain
  claim := fun m => sem.Satisfies m spec

theorem discharge (v : VerificationObligation M) (h : v.Verified)
    {m : M} (ha : v.assumption m) : v.DischargedAt m :=
  ⟨ha,h m ha⟩

theorem verified_witness (v : VerificationObligation M) (h : v.Verified)
    (applicable : v.Applicable) : ∃ m, v.DischargedAt m := by
  obtain ⟨m,hm⟩ := applicable
  exact ⟨m,v.discharge h hm⟩

def TestsPass (v : VerificationObligation M) (sample : M → Prop) : Prop :=
  ∀ m, sample m → v.assumption m → v.claim m

theorem verified_tests (v : VerificationObligation M) (h : v.Verified)
    (sample : M → Prop) : v.TestsPass sample :=
  fun m _ hm => h m hm

-- Verification by tests needs coverage of the applicable domain, or
-- a proven abstraction whose equivalence classes are covered by tests.
theorem verified_of_covered_tests (v : VerificationObligation M)
    {sample : M → Prop} (passed : v.TestsPass sample)
    (covers : ∀ m, v.assumption m → sample m) : v.Verified :=
  fun m hm => passed m (covers m hm) hm

theorem verified_of_abstract_tests (v : VerificationObligation M)
    {X : Type} (view : M → X) {sample : M → Prop}
    (passed : v.TestsPass sample)
    (covers : ∀ m, v.assumption m →
      ∃ s, sample s ∧ v.assumption s ∧ view s = view m)
    (preserves : ∀ s m, view s = view m → v.claim s → v.claim m) :
    v.Verified := by
  intro m hm
  obtain ⟨s,hs,ha,he⟩ := covers m hm
  exact preserves s m he (passed s hs ha)

end VerificationObligation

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
