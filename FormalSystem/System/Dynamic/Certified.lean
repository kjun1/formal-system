import FormalSystem.Structure.Retention
import FormalSystem.System.Certified
import FormalSystem.System.Dynamic.Model

set_option warningAsError true

namespace Holarchy

/-- A family of certified configurations with explicit cutover rules.
    Initial states belong to the family, not to an implicit restart of a
    component. The selected retention witness records the structural edit.
    Neither a local certificate nor structural validity implies progress. -/
structure CertifiedFamily (G A R : Type) where
  component : G → CertifiedSystem A
  initial : (g : G) → (component g).InnerState → Prop
  allowed : G → R → G → Prop
  retention : ∀ g h r, allowed g r h →
    RootedStructure.Retention (component g).topology (component h).topology
  transfer : (g h : G) → R → (component g).InnerState → (component h).InnerState → Prop
  publicTransfer : (g h : G) → R → (component g).OuterState → (component h).OuterState → Prop
  transferSound : ∀ g h r s t, allowed g r h → transfer g h r s t →
    publicTransfer g h r ((component g).project s) ((component h).project t)

namespace CertifiedFamily

variable {G A R : Type}

abbrev Inner (F : CertifiedFamily G A R) (g : G) := (F.component g).InnerState
abbrev Outer (F : CertifiedFamily G A R) (g : G) := (F.component g).OuterState

def concrete (F : CertifiedFamily G A R) : DynamicSystem G F.Inner A R where
  initial := F.initial
  normal g := (F.component g).inner.step
  structural := F.allowed
  transfer := F.transfer

def public (F : CertifiedFamily G A R) : DynamicSystem G F.Outer A R where
  initial g u := ∃ s, F.initial g s ∧ (F.component g).project s = u
  normal g := (F.component g).outer.step
  structural := F.allowed
  transfer := F.publicTransfer

def project (F : CertifiedFamily G A R) (x : DynamicState G F.Inner) :
    DynamicState G F.Outer :=
  ⟨x.1,(F.component x.1).project x.2⟩

theorem normal_sound (F : CertifiedFamily G A R) (g : G)
    {s t : F.Inner g} {a : A} (h : (F.component g).inner.step s a t) :
    (F.component g).outer.step ((F.component g).project s) a ((F.component g).project t) := by
  obtain ⟨u,hu,he⟩ := (F.component g).sound.stepMatch s ((F.component g).project s) a t rfl h
  rw [he]
  exact hu

theorem sound (F : CertifiedFamily G A R) :
    LTS.Simulation F.concrete.toLTS F.public.toLTS (fun x y => F.project x = y) := by
  constructor
  · intro x hx
    exact ⟨F.project x,⟨x.2,hx,rfl⟩,rfl⟩
  · intro x y a z he hs
    subst y
    refine ⟨F.project z,?_,rfl⟩
    cases a with
    | inl a =>
      obtain ⟨g,s,t,hx,hz,ht⟩ := hs
      subst x
      subst z
      exact ⟨g,(F.component g).project s,(F.component g).project t,rfl,rfl,F.normal_sound g ht⟩
    | inr r =>
      exact ⟨hs.1,F.transferSound x.1 z.1 r x.2 z.2 hs.1 hs.2⟩

theorem trace_refines (F : CertifiedFamily G A R) :
    F.concrete.toLTS.TraceRefines F.public.toLTS :=
  F.sound.trace_refines

theorem contract_transfer (F : CertifiedFamily G A R) (k : Contract (List (Sum A R)))
    (ok : k.Conforms F.public.toLTS.FiniteTrace) :
    k.Conforms F.concrete.toLTS.FiniteTrace :=
  LTS.trace_contract_of_simulation F.sound ok

theorem concrete_invariant (F : CertifiedFamily G A R)
    (p : (g : G) → F.Outer g → Prop)
    (base : ∀ g u, F.public.initial g u → p g u)
    (normal : ∀ g s a t, p g s → F.public.normal g s a t → p g t)
    (changeSafe : ∀ g h r s t, p g s → F.allowed g r h →
      F.publicTransfer g h r s t → p h t) :
    F.concrete.toLTS.Invariant (fun x => p x.1 ((F.component x.1).project x.2)) := by
  have inv := F.public.invariant_induction p base normal changeSafe
  exact F.sound.invariant_transfer
    (p := fun x => p x.1 ((F.component x.1).project x.2))
    (q := fun y => p y.1 y.2)
    (by
      intro x y he hp
      subst y
      exact hp) inv

-- Availability is a separate witness at the actual cutover state.
theorem enabled_change (F : CertifiedFamily G A R) {g h : G} {r : R}
    (s : F.Inner g) (allowed : F.allowed g r h)
    (available : ∃ t, F.transfer g h r s t) :
    ∃ t : F.Inner h, F.concrete.toLTS.step ⟨g,s⟩ (.inr r) ⟨h,t⟩ ∧
      F.public.toLTS.step ⟨g,(F.component g).project s⟩ (.inr r)
        ⟨h,(F.component h).project t⟩ := by
  obtain ⟨t,ht⟩ := available
  exact ⟨t,⟨allowed,ht⟩,⟨allowed,F.transferSound g h r s t allowed ht⟩⟩

/-- Global certification is distinct from configuration-local contracts.
    This contract covers histories containing reconfigurations. -/
structure Verified (F : CertifiedFamily G A R) where
  contract : Contract (List (Sum A R))
  publicOK : contract.Conforms F.public.toLTS.FiniteTrace

theorem Verified.concreteOK {F : CertifiedFamily G A R} (v : F.Verified) :
    v.contract.Conforms F.concrete.toLTS.FiniteTrace :=
  F.contract_transfer v.contract v.publicOK

variable {J : Type}

/-- Disjoint composition of two changing configuration families.
    Normal actions synchronize according to H. Reconfiguration is a
    synchronized transaction: both participants must accept the same R
    label, including an explicitly admitted stuttering edit if desired.
    Public states are products, without further lossy abstraction. -/
def combine (L : CertifiedFamily G A R) (Q : CertifiedFamily J A R)
    (H : A → Prop) (k : Contract (List A))
    (ok : ∀ g h, k.Conforms
      (LTS.stateImage (LTS.syncProduct H (L.component g).outer (Q.component h).outer) id).FiniteTrace) :
    CertifiedFamily (G × J) A R where
  component x := CertifiedSystem.compose (L.component x.1) (Q.component x.2) H id k (ok x.1 x.2)
  initial x s := L.initial x.1 s.1 ∧ Q.initial x.2 s.2
  allowed x r y := L.allowed x.1 r y.1 ∧ Q.allowed x.2 r y.2
  retention x y r h :=
    (L.retention x.1 y.1 r h.1).combine (Q.retention x.2 y.2 r h.2)
  transfer x y r s t :=
    L.transfer x.1 y.1 r s.1 t.1 ∧ Q.transfer x.2 y.2 r s.2 t.2
  publicTransfer x y r s t :=
    L.publicTransfer x.1 y.1 r s.1 t.1 ∧ Q.publicTransfer x.2 y.2 r s.2 t.2
  transferSound x y r s t ha ht :=
    ⟨L.transferSound x.1 y.1 r s.1 t.1 ha.1 ht.1,
      Q.transferSound x.2 y.2 r s.2 t.2 ha.2 ht.2⟩

-- Derive the local configuration certificates from the child contracts.
-- The identity state abstraction permits exact lifting.
def combineFromContracts (L : CertifiedFamily G A R) (Q : CertifiedFamily J A R)
    (H : A → Prop) (k : Contract (List A))
    (discharge : ∀ g h u v w, LTS.Alignment H u v w → k.premise w →
      (L.component g).contract.Admits u → (Q.component h).contract.Admits v → k.promise w) :
    CertifiedFamily (G × J) A R :=
  combine L Q H k (fun g h =>
    LTS.trace_contract_of_simulation
      (LTS.stateImage_bisimulation _ id
        (LTS.stepLifts_of_injective _ id (fun _ _ he => he))).backward
      (LTS.sync_contract H (L.component g).outer (Q.component h).outer
        (L.component g).contract (Q.component h).contract k
        (L.component g).certified (Q.component h).certified (discharge g h)))

end CertifiedFamily
end Holarchy
