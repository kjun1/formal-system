import FormalSystem.Verification.Assessment
import FormalSystem.Foundation.Relations

set_option warningAsError true

namespace Holarchy
namespace VerificationDependency

variable {D V : Type}

/- Edge direction is dependent -> prerequisite. The footprint includes the
   root itself, so changes to a verification target are not omitted. -/
def Footprint (dep : D → D → Prop) (root item : D) : Prop :=
  item = root ∨ Path dep root item

def Affected (dep : D → D → Prop) (changed : D → Prop) (root : D) : Prop :=
  ∃ item, Footprint dep root item ∧ changed item

theorem footprint_trans {dep : D → D → Prop} {root mid item : D}
    (h : Footprint dep root mid) (k : Footprint dep mid item) :
    Footprint dep root item := by
  cases h with
  | inl eq =>
    subst mid
    exact k
  | inr hp =>
    cases k with
    | inl eq =>
      subst item
      exact Or.inr hp
    | inr hq => exact Or.inr (Path.join hp hq)

theorem affected_propagates {dep : D → D → Prop} {changed : D → Prop}
    {root mid : D} (h : Footprint dep root mid) (k : Affected dep changed mid) :
    Affected dep changed root := by
  obtain ⟨item,hi,hc⟩ := k
  exact ⟨item,footprint_trans h hi,hc⟩

theorem affected_mono {dep : D → D → Prop} {small large : D → Prop}
    (incl : ∀ d, small d → large d) {root : D}
    (h : Affected dep small root) : Affected dep large root := by
  obtain ⟨item,hi,hc⟩ := h
  exact ⟨item,hi,incl item hc⟩

def Changed (old next : D → V) (item : D) : Prop :=
  old item ≠ next item

def AgreesOn (dep : D → D → Prop) (root : D) (old next : D → V) : Prop :=
  ∀ item, Footprint dep root item → old item = next item

theorem unaffected_iff_agrees (dep : D → D → Prop)
    (root : D) (old next : D → V) :
    ¬ Affected dep (Changed old next) root ↔ AgreesOn dep root old next := by
  classical
  constructor
  · intro h item hi
    apply Classical.byContradiction
    intro hn
    exact h ⟨item,hi,hn⟩
  · intro h ha
    obtain ⟨item,hi,hc⟩ := ha
    exact hc (h item hi)

-- Completeness of the relevant dependencies is a semantic obligation,
-- not a consequence of recording graph edges.
def LocalClaim (dep : D → D → Prop) (root : D)
    (claim : (D → V) → Prop) : Prop :=
  ∀ old next, AgreesOn dep root old next → claim old → claim next

theorem reuse_of_agreement (dep : D → D → Prop) (root : D)
    {claim : (D → V) → Prop} (locality : LocalClaim dep root claim)
    {old next : D → V} (agrees : AgreesOn dep root old next) (proofOld : claim old) :
    claim next :=
  locality old next agrees proofOld

theorem reuse_if_unaffected (dep : D → D → Prop) (root : D)
    {claim : (D → V) → Prop} (locality : LocalClaim dep root claim)
    {old next : D → V} (unaffected : ¬ Affected dep (Changed old next) root)
    (proofOld : claim old) : claim next :=
  reuse_of_agreement dep root locality
    ((unaffected_iff_agrees dep root old next).mp unaffected) proofOld

-- Conditional proof reuse needs stability of the whole proposition,
-- including its assumptions. Applicability is checked at the new state.
theorem reuse_discharge (dep : D → D → Prop) (root : D)
    (v : VerificationObligation (D → V))
    (locality : LocalClaim dep root (fun state => v.assumption state → v.claim state))
    {old next : D → V} (unaffected : ¬ Affected dep (Changed old next) root)
    (proofOld : v.assumption old → v.claim old)
    (newAssumption : v.assumption next) : v.DischargedAt next :=
  ⟨newAssumption,
    (reuse_if_unaffected dep root locality unaffected proofOld) newAssumption⟩

end VerificationDependency
end Holarchy
