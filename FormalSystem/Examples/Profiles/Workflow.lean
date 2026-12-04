import FormalSystem.Profiles.WorkflowBinding

set_option warningAsError true

namespace Holarchy
namespace WorkflowExamples

open LTS

def chain : Workflow Bool where
  precedes p a := p = false ∧ a = true

theorem chain_wellFounded : WellFounded chain.precedes := by
  constructor
  intro a
  cases a
  · constructor
    intro p hp
    have bad : false = true := hp.2
    cases bad
  · constructor
    intro p hp
    have he : p = false := hp.1
    subst p
    constructor
    intro q hq
    have bad : false = true := hq.2
    cases bad

theorem first_ready : chain.Ready (∅ : Finset Bool) false := by
  refine ⟨by simp,?_⟩
  intro p hp
  have bad : false = true := hp.2
  cases bad

theorem second_ready : chain.Ready ({false} : Finset Bool) true := by
  refine ⟨by decide,?_⟩
  intro p hp
  have he : p = false := hp.1
  subst p
  simp

theorem cannot_skip_prerequisite :
    ¬ chain.toLTS.step (∅ : Finset Bool) true {true} := by
  intro h
  change chain.Ready ∅ true ∧ ({true} : Finset Bool) = insert true ∅ at h
  have hf := h.1.2 false ⟨rfl,rfl⟩
  simp at hf

theorem chain_trace : chain.toLTS.FiniteTrace [false,true] := by
  let last : Finset Bool := insert true {false}
  refine ⟨∅,last,rfl,?_⟩
  exact Runs.cons (t := ({false} : Finset Bool)) ⟨first_ready,by simp⟩
    (Runs.cons (t := last) ⟨second_ready,rfl⟩ (Runs.nil last))

theorem chain_live : chain.toLTS.Live Workflow.Complete :=
  chain.live chain_wellFounded

theorem chain_bound (e : Execution chain.toLTS) (hi : e.Initialized) :
    ∃ n, n ≤ (Finset.univ : Finset Bool).card ∧ Workflow.Complete (e.state n) :=
  chain.completion_bound chain_wellFounded e hi

def independent : Workflow Bool where
  precedes _ _ := False

theorem independent_ready (a : Bool) : independent.Ready (∅ : Finset Bool) a := by
  refine ⟨by simp,?_⟩
  intro _ hp
  exact False.elim hp

theorem two_orders :
    ∃ t, independent.toLTS.Runs ∅ [false,true] t ∧
      independent.toLTS.Runs ∅ [true,false] t :=
  independent.independent_orders (independent_ready false) (independent_ready true) (by decide)

def selfBlocking : Workflow Unit where
  precedes _ _ := True

theorem blocked : selfBlocking.toLTS.Deadlocked (∅ : Finset Unit) := by
  rintro ⟨a,t,h⟩
  change selfBlocking.Ready ∅ a ∧ t = insert a ∅ at h
  exact h.1.1 (h.1.2 a trivial)

def blockedExecution : Execution selfBlocking.toLTS where
  state := fun _ => ∅
  label := fun _ => none
  valid := fun _ => ⟨blocked,rfl⟩

theorem blocked_not_live : ¬ selfBlocking.toLTS.Live Workflow.Complete := by
  intro h
  obtain ⟨n,hc⟩ := h blockedExecution rfl
  have hm : () ∈ (∅ : Finset Unit) := hc ()
  simp at hm

-- A dependency is a distinct Core relationship kind, not a Part-of edge.
def chainCore : Model where
  Individual := Bool
  Relationship := Unit
  Time := Unit
  Identifier := Sum Bool Unit
  Kind := Bool
  Classification := Unit
  Attribute := Empty
  Value := fun _ => Unit
  id := fun x => x
  le := fun _ _ => True
  existsAt := fun _ _ => True
  kind := fun _ => true
  arity := fun _ => 2
  partKind := false
  endpoints := fun _ _ => some [(false,()),(true,())]
  classified := fun _ _ _ => True
  attrValue := fun _ _ _ => none

def chainBinding : ActivityBinding chainCore Bool where
  individual := id
  activityClass := ()
  dependencyKind := true

theorem chain_binding_matches : chainBinding.Matches chain () := by
  refine ⟨fun _ _ h => h,?_,?_,?_⟩
  · change true ≠ false
    decide
  · intro _
    exact ⟨trivial,trivial⟩
  · intro a b
    cases a <;> cases b <;>
      simp [chain,chainBinding,chainCore,Model.relationshipExists]

end WorkflowExamples
end Holarchy
