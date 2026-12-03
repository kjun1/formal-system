import FormalSystem.Profiles.Operation

set_option warningAsError true

namespace Holarchy
namespace OperationExamples

def counterSpec : OperationSpec Nat Nat Nat where
  pre _ i := 0 < i
  post s i o t := t = s+i ∧ o = t

def increment : Operation Nat Nat Nat :=
  fun s i o t => t = s+i ∧ o = t

theorem counter_ok : counterSpec.ImplementsOn increment (fun _ => True) := by
  constructor
  · intro x hx _
    exact hx.2
  · intro s i _ _
    exact ⟨s+i,s+i,rfl,rfl⟩

-- Safety-only conformance and finite trace inclusion do not preserve
-- an interface's ability to accept admissible inputs.
def rejectAll : Operation Nat Nat Nat :=
  fun _ _ _ _ => False

theorem reject_conforms : counterSpec.ConformsOn rejectAll (fun _ => True) := by
  intro x hx _
  exact False.elim hx.2

theorem reject_unavailable : ¬ counterSpec.AvailableOn rejectAll (fun _ => True) := by
  intro h
  have legal : counterSpec.pre 0 1 := by
    change 0 < 1
    decide
  obtain ⟨_,_,hs⟩ := h 0 1 trivial legal
  exact hs

def initialCounter (s : Nat) : Prop := s = 0

theorem reject_refines_traces :
    (Operation.toLTS rejectAll initialCounter).TraceRefines
      (Operation.toLTS increment initialCounter) := by
  intro w hw
  obtain ⟨_,_,_,hr⟩ := hw
  cases hr with
  | nil _ => exact ⟨0,0,rfl,LTS.Runs.nil 0⟩
  | cons hs _ => exact False.elim hs

def unitIncrementSpec : OperationSpec Nat Nat Nat where
  pre _ i := i = 1
  post s _ o _ := s ≤ o

theorem counter_refines_unit : counterSpec.Refines unitIncrementSpec := by
  constructor
  · intro _ i hi
    change i = 1 at hi
    change 0 < i
    omega
  · intro s i o t _ hp
    change t = s+i ∧ o = t at hp
    change s ≤ o
    omega

theorem counter_unit_ok : unitIncrementSpec.ImplementsOn increment (fun _ => True) :=
  counter_refines_unit.implementation counter_ok

def consumerSpec : OperationSpec Unit Nat Bool where
  pre _ i := 0 < i
  post _ _ o _ := o = true

def consumer : Operation Unit Nat Bool :=
  fun _ i o _ => 0 < i ∧ o = true

theorem consumer_ok : consumerSpec.ImplementsOn consumer (fun _ => True) := by
  constructor
  · intro x hx _
    exact hx.2.2
  · intro s i _ hi
    exact ⟨true,s,hi,rfl⟩

theorem serial_legal (s i : Nat) (hi : 0 < i) :
    (counterSpec.serial consumerSpec).pre (s,()) i := by
  refine ⟨hi,?_⟩
  intro m t hp
  change t = s+i ∧ m = t at hp
  change 0 < m
  omega

theorem serial_ok :
    (counterSpec.serial consumerSpec).ImplementsOn
      (Operation.serial increment consumer) (fun _ => True ∧ True) :=
  OperationSpec.serial_implements counterSpec consumerSpec counter_ok consumer_ok

theorem serial_accepts (s i : Nat) (hi : 0 < i) :
    ∃ o t, Operation.serial increment consumer (s,()) i o t :=
  serial_ok.2 (s,()) i ⟨trivial,trivial⟩ (serial_legal s i hi)

-- Different exposed operations may have different request types.
inductive CounterCommand where
  | read
  | add

def CounterInput : CounterCommand → Type
  | .read => Unit
  | .add => Nat

def CounterOutput (_ : CounterCommand) : Type := Nat

def readSpec : OperationSpec Nat Unit Nat where
  pre _ _ := True
  post s _ o t := t = s ∧ o = s

def readOp : Operation Nat Unit Nat :=
  fun s _ o t => t = s ∧ o = s

theorem read_ok : readSpec.ImplementsOn readOp (fun _ => True) := by
  constructor
  · intro x hx _
    exact hx.2
  · intro s _ _ _
    exact ⟨s,s,rfl,rfl⟩

def counterInterface : InterfaceSpec Nat CounterCommand CounterInput CounterOutput where
  operation
    | .read => readSpec
    | .add => counterSpec

def counterOperations :
    (k : CounterCommand) → Operation Nat (CounterInput k) (CounterOutput k)
  | .read => readOp
  | .add => increment

def counterBehavior : LTS Nat (InterfaceCall CounterCommand CounterInput CounterOutput) :=
  InterfaceSpec.toLTS counterOperations initialCounter

theorem interface_ok : counterInterface.ImplementsOn counterBehavior (fun _ => True) := by
  intro k
  cases k
  · exact read_ok
  · exact counter_ok

theorem interface_reachable_ok : counterInterface.ImplementsReachable counterBehavior :=
  counterInterface.implements_mono (fun _ _ => trivial) interface_ok

theorem interface_accepts_read (s : Nat) (hs : counterBehavior.Reachable s) :
    ∃ o t, counterBehavior.step s ⟨.read,((),o)⟩ t :=
  counterInterface.accepts interface_reachable_ok .read () hs trivial

end OperationExamples
end Holarchy
