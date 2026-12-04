import FormalSystem.System.Dynamic.Async
import FormalSystem.System.Dynamic.Restriction
import FormalSystem.Examples.System.Dynamic.Certified

set_option warningAsError true

namespace Holarchy
namespace AsyncReconfigurationExamples

open LTS CertifiedFamily
open DynamicCertifiedExamples RecursiveExamples SemanticExamples

def asynchronous : CertifiedFamily (Bool × Bool) Bool (Sum Unit Unit) :=
  (family false).combineAsyncFromContracts (family false) synchronize readContract
    (fun _ _ _ _ _ al _ hl hr => aligned_all_true al (hl trivial) (hr trivial))

def initial : DynamicState (Bool × Bool) asynchronous.Inner :=
  ⟨(false,false),((5 : Nat),(5 : Nat))⟩

def mixed : DynamicState (Bool × Bool) asynchronous.Inner :=
  ⟨(true,false),((5,()),(5 : Nat))⟩

def finalState : DynamicState (Bool × Bool) asynchronous.Inner :=
  ⟨(true,true),((5,()),(5,()))⟩

theorem initially : asynchronous.concrete.toLTS.initial initial :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem change_left : asynchronous.concrete.toLTS.step initial (.inr (.inl ())) mixed :=
  ⟨⟨⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩⟩

theorem change_right : asynchronous.concrete.toLTS.step mixed (.inr (.inr ())) finalState :=
  ⟨⟨⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩⟩

theorem mixed_reachable : asynchronous.concrete.toLTS.Reachable mixed :=
  reachable_step (reachable_initial initially) change_left

theorem final_reachable : asynchronous.concrete.toLTS.Reachable finalState :=
  reachable_step mixed_reachable change_right

theorem changes_then_read :
    asynchronous.concrete.toLTS.FiniteTrace [.inr (.inl ()),.inr (.inr ()),.inl true] := by
  refine ⟨initial,finalState,initially,?_⟩
  have read : asynchronous.concrete.toLTS.step finalState (.inl true) finalState :=
    ⟨(true,true),finalState.2,finalState.2,rfl,rfl,
      Or.inl ⟨trivial,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
  exact Runs.cons change_left (Runs.cons change_right (Runs.cons read (Runs.nil _)))

-- Both endpoint configurations are safe, but the asynchronous execution
-- visits a mixed configuration in which a compatibility rule is violated.
def compatible (g : Bool × Bool) : Prop := g.1 = g.2

theorem endpoints_safe : compatible initial.1 ∧ compatible finalState.1 :=
  ⟨rfl,rfl⟩

theorem mixed_unsafe : ¬ compatible mixed.1 := by
  change true ≠ false
  decide

theorem endpoints_do_not_imply_intermediate_safety :
    compatible initial.1 ∧ compatible finalState.1 ∧
      ¬ asynchronous.concrete.toLTS.Invariant (fun x => compatible x.1) :=
  ⟨endpoints_safe.1,endpoints_safe.2,fun h => mixed_unsafe (h mixed mixed_reachable)⟩

def guarded : CertifiedFamily (Bool × Bool) Bool (Sum Unit Unit) :=
  asynchronous.guardConfigurations compatible

theorem guarded_safe : guarded.concrete.toLTS.Invariant (fun x => compatible x.1) :=
  asynchronous.guarded_configurations_safe compatible

theorem blocked_first_change :
    ¬ guarded.concrete.toLTS.step initial (.inr (.inl ())) mixed :=
  asynchronous.guard_blocks_unsafe compatible mixed_unsafe

-- Guarding the intermediate configurations can eliminate every initial
-- reconfiguration, even though the unguarded target is reachable.
theorem no_initial_edit (a : Sum Unit Unit)
    (y : DynamicState (Bool × Bool) guarded.Inner) :
    ¬ guarded.concrete.toLTS.step initial (.inr a) y := by
  intro hs
  have hc : compatible y.1 := hs.1.2
  cases a with
  | inl r =>
    have ha : (false = false ∧ y.1.1 = true) ∧ false = y.1.2 := hs.1.1
    have bad : true = false := ha.1.2.symm.trans (hc.trans ha.2.symm)
    cases bad
  | inr r =>
    have ha : (false = false ∧ y.1.2 = true) ∧ false = y.1.1 := hs.1.1
    have bad : true = false := ha.1.2.symm.trans (hc.symm.trans ha.2.symm)
    cases bad

-- A synchronized atomic edit can connect the same safe endpoints.
def synchronizedGuarded : CertifiedFamily (Bool × Bool) Bool Unit :=
  paired.guardConfigurations compatible

theorem atomic_change_safe :
    synchronizedGuarded.concrete.toLTS.step pairedStart (.inr ()) pairedEnd :=
  ⟨⟨paired_change.1,rfl⟩,paired_change.2⟩

theorem atomic_reaches_safe_target :
    synchronizedGuarded.concrete.toLTS.Reachable pairedEnd := by
  have hi : synchronizedGuarded.concrete.toLTS.initial pairedStart :=
    ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,rfl⟩
  exact reachable_step (reachable_initial hi) atomic_change_safe

end AsyncReconfigurationExamples
end Holarchy
