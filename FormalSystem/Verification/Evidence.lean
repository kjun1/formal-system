import FormalSystem.Semantics.Specification
import FormalSystem.Semantics.Contract
import FormalSystem.Verification.Dependency

set_option warningAsError true

namespace Holarchy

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
structure VerificationObligation (M : Type) extends Contract M

namespace VerificationObligation

variable {M F : Type}

def Verified (v : VerificationObligation M) : Prop :=
  v.toContract.Conforms (fun _ => True)

def Applicable (v : VerificationObligation M) : Prop :=
  v.toContract.Applicable (fun _ => True)

def DischargedAt (v : VerificationObligation M) (m : M) : Prop :=
  v.premise m ∧ v.promise m

def fromSpec (sem : Semantics M F) (domain : M → Prop)
    (spec : Specification F) : VerificationObligation M where
  premise := domain
  promise := fun m => sem.Satisfies m spec

theorem discharge (v : VerificationObligation M) (h : v.Verified)
    {m : M} (ha : v.premise m) : v.DischargedAt m :=
  ⟨ha,h m trivial ha⟩

theorem verified_witness (v : VerificationObligation M) (h : v.Verified)
    (applicable : v.Applicable) : ∃ m, v.DischargedAt m := by
  obtain ⟨m,_,hm⟩ := applicable
  exact ⟨m,v.discharge h hm⟩

def TestsPass (v : VerificationObligation M) (sample : M → Prop) : Prop :=
  v.toContract.Conforms sample

theorem verified_tests (v : VerificationObligation M) (h : v.Verified)
    (sample : M → Prop) : v.TestsPass sample :=
  Contract.conforms_mono (fun _ _ => trivial) h

-- Verification by tests needs coverage of the applicable domain, or
-- a proven abstraction whose equivalence classes are covered by tests.
theorem verified_of_covered_tests (v : VerificationObligation M)
    {sample : M → Prop} (passed : v.TestsPass sample)
    (covers : ∀ m, v.premise m → sample m) : v.Verified :=
  fun m _ hm => passed m (covers m hm) hm

theorem verified_of_abstract_tests (v : VerificationObligation M)
    {X : Type} (view : M → X) {sample : M → Prop}
    (passed : v.TestsPass sample)
    (covers : ∀ m, v.premise m →
      ∃ s, sample s ∧ v.premise s ∧ view s = view m)
    (preserves : ∀ s m, view s = view m → v.promise s → v.promise m) :
    v.Verified := by
  intro m _ hm
  obtain ⟨s,hs,ha,he⟩ := covers m hm
  exact preserves s m he (passed s hs ha)

end VerificationObligation

namespace VerificationDependency

variable {D V : Type}

-- Conditional proof reuse needs stability of the whole proposition,
-- including its assumptions. Applicability is checked at the new state.
theorem reuse_discharge (dep : D → D → Prop) (root : D)
    (v : VerificationObligation (D → V))
    (locality : LocalClaim dep root v.toContract.Admits)
    {old next : D → V} (unaffected : ¬ Affected dep (Changed old next) root)
    (proofOld : v.toContract.Admits old)
    (newAssumption : v.premise next) : v.DischargedAt next :=
  ⟨newAssumption,
    (reuse_if_unaffected dep root locality unaffected proofOld) newAssumption⟩

end VerificationDependency
end Holarchy
