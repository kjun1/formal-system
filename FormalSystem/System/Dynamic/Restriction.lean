import FormalSystem.System.Dynamic.Certified

set_option warningAsError true

namespace Holarchy
namespace CertifiedFamily

variable {G A R : Type}

-- A configuration policy restricts initialization and destination
-- configurations of structural edits. It does not claim that all
-- data-dependent invariants are preserved by normal transitions.
def guardConfigurations (F : CertifiedFamily G A R) (safe : G → Prop) :
    CertifiedFamily G A R where
  component := F.component
  initial g s := F.initial g s ∧ safe g
  allowed g r h := F.allowed g r h ∧ safe h
  retention g h r ok := F.retention g h r ok.1
  transfer := F.transfer
  publicTransfer := F.publicTransfer
  transferSound g h r s t ha ht := F.transferSound g h r s t ha.1 ht

theorem guarded_configurations_safe (F : CertifiedFamily G A R) (safe : G → Prop) :
    (F.guardConfigurations safe).concrete.toLTS.Invariant (fun x => safe x.1) := by
  apply DynamicSystem.invariant_induction (F.guardConfigurations safe).concrete (fun g _ => safe g)
  · intro _ _ hi
    exact hi.2
  · intro _ _ _ _ hp _
    exact hp
  · intro _ _ _ _ _ _ ha _
    exact ha.2

theorem guard_refines (F : CertifiedFamily G A R) (safe : G → Prop) :
    (F.guardConfigurations safe).concrete.toLTS.TraceRefines F.concrete.toLTS := by
  have sim : LTS.Simulation (F.guardConfigurations safe).concrete.toLTS F.concrete.toLTS
      (fun x y => x = y) := by
    constructor
    · intro x hi
      exact ⟨x,hi.1,rfl⟩
    · intro x y a z he hs
      subst y
      refine ⟨z,?_,rfl⟩
      cases a with
      | inl _ => exact hs
      | inr _ => exact ⟨hs.1.1,hs.2⟩
  exact sim.trace_refines

theorem guard_blocks_unsafe (F : CertifiedFamily G A R) (safe : G → Prop)
    {x y : DynamicState G F.Inner} {a : R} (bad : ¬ safe y.1) :
    ¬ (F.guardConfigurations safe).concrete.toLTS.step x (.inr a) y :=
  fun h => bad h.1.2

-- A full state predicate can instead restrict the carrier of the entire
-- dynamic LTS. RunsWithin records its truth at every intermediate state.
def safeRuntime (F : CertifiedFamily G A R) (safe : DynamicState G F.Inner → Prop) :
    LTS (Subtype safe) (Sum A R) :=
  F.concrete.toLTS.restrictStates safe

theorem safeRuntime_trace_iff (F : CertifiedFamily G A R)
    (safe : DynamicState G F.Inner → Prop) (w : List (Sum A R)) :
    (F.safeRuntime safe).FiniteTrace w ↔
      ∃ x y, F.concrete.toLTS.initial x ∧ LTS.RunsWithin F.concrete.toLTS safe x w y :=
  LTS.restrict_trace_iff _ _ _

theorem safeRuntime_contract (F : CertifiedFamily G A R)
    (safe : DynamicState G F.Inner → Prop) (k : Contract (List (Sum A R)))
    (ok : k.Conforms F.concrete.toLTS.FiniteTrace) :
    k.Conforms (F.safeRuntime safe).FiniteTrace :=
  LTS.trace_contract_of_refinement (LTS.restrict_trace_refines _ _) ok

end CertifiedFamily
end Holarchy
