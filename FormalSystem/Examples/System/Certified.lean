import FormalSystem.System.Certified
import FormalSystem.Examples.Semantics.Contracts
import FormalSystem.Examples.Behavior.Abstraction

set_option warningAsError true

namespace Holarchy
namespace RecursiveExamples

open LTS CertifiedSystem RootedStructure SemanticExamples

def singletonGraph : IdentifiedGraph where
  Vertex := Unit
  Edge := Empty
  source := Empty.elim
  target := Empty.elim

theorem no_singleton_path {a b : Unit} (p : Relation.TransGen singletonGraph.adj a b) : False := by
  induction p using Relation.TransGen.trans_induction_on with
  | base h =>
    obtain ⟨e,_,_⟩ := h
    exact Empty.elim e
  | ih _ _ ih _ => exact ih

def singletonTopology : RootedStructure where
  graph := singletonGraph
  root := ()
  acyclic := fun _ p => no_singleton_path p
  covers := by
    intro v
    cases v
    exact Relation.ReflTransGen.refl

-- Each component has an actual hidden Boolean state. A read toggles
-- that state; only the read action is permitted.
def toggler : LTS Bool Bool where
  initial := fun s => s = false
  step := fun s a t => a = true ∧ t = !s

structure ReadProfile {S : Type} (b : LTS S Bool) : Prop where
  labels : ∀ s a t, b.step s a t → a = true
  ready : ∀ s, ∃ t, b.step s true t

theorem toggler_profile : ReadProfile toggler :=
  ⟨fun _ _ _ h => h.1,fun s => ⟨!s,rfl,rfl⟩⟩

theorem profile_run {S : Type} {b : LTS S Bool} (p : ReadProfile b)
    {s t : S} {w : List Bool} (h : b.Runs s w t) : allTrue w := by
  induction h with
  | nil _ =>
    intro a ha
    simp at ha
  | cons hs _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ht
    · subst a
      exact p.labels _ _ _ hs
    · exact ih a ht

theorem profile_contract {S : Type} {b : LTS S Bool} (p : ReadProfile b) :
    readContract.Conforms b.FiniteTrace := by
  intro w hw _
  obtain ⟨_,_,_,hr⟩ := hw
  exact profile_run p hr

def synchronize (_ : Bool) : Prop := True

theorem sync_profile {S T : Type} {b : LTS S Bool} {c : LTS T Bool}
    (p : ReadProfile b) (q : ReadProfile c) :
    ReadProfile (syncProduct synchronize b c) := by
  constructor
  · intro x a y hs
    rcases hs with ⟨_,hb,_⟩ | ⟨hn,_⟩
    · exact p.labels _ _ _ hb
    · exact False.elim (hn trivial)
  · intro x
    obtain ⟨s,hs⟩ := p.ready x.1
    obtain ⟨t,ht⟩ := q.ready x.2
    exact ⟨(s,t),Or.inl ⟨trivial,hs,ht⟩⟩

def collapse {S : Type} (_ : S) : Unit := ()

theorem collapse_lifts {S : Type} {b : LTS S Bool} (p : ReadProfile b) :
    StepLifts b (collapse (S := S)) := by
  intro s a v h
  obtain ⟨x,y,hs,_,_⟩ := h
  have he := p.labels x a y hs
  subst a
  obtain ⟨t,ht⟩ := p.ready s
  cases v
  exact ⟨t,ht,rfl⟩

theorem collapsed_profile {S : Type} {b : LTS S Bool} (p : ReadProfile b) (start : S) :
    ReadProfile (stateImage b (collapse (S := S))) := by
  constructor
  · intro _ a _ h
    obtain ⟨x,y,hs,_,_⟩ := h
    exact p.labels x a y hs
  · intro u
    cases u
    obtain ⟨t,ht⟩ := p.ready start
    exact ⟨(),start,t,ht,rfl,rfl⟩

def leaf : CertifiedSystem Bool :=
  atomic singletonTopology toggler readContract (profile_contract toggler_profile)

def pair : CertifiedSystem Bool :=
  composeExact leaf leaf synchronize collapse readContract
    (collapse_lifts (sync_profile toggler_profile toggler_profile))
    (fun _ _ _ al _ hl hr => aligned_all_true al (hl trivial) (hr trivial))

theorem pair_profile : ReadProfile pair.outer :=
  collapsed_profile (sync_profile toggler_profile toggler_profile) (false,false)

def whole : CertifiedSystem Bool :=
  composeExact pair leaf synchronize collapse readContract
    (collapse_lifts (sync_profile pair_profile toggler_profile))
    (fun _ _ _ al _ hl hr => aligned_all_true al (hl trivial) (hr trivial))

theorem leaf_trace : leaf.inner.FiniteTrace [true] := by
  change toggler.FiniteTrace [true]
  refine ⟨false,true,rfl,?_⟩
  exact Runs.cons (t := true) ⟨rfl,rfl⟩ (Runs.nil true)

theorem pair_trace : pair.inner.FiniteTrace [true] := by
  change (syncProduct synchronize leaf.inner leaf.inner).FiniteTrace [true]
  exact (sync_trace_iff synchronize leaf.inner leaf.inner [true]).mpr
    ⟨[true],[true],Alignment.both trivial Alignment.nil,leaf_trace,leaf_trace⟩

theorem whole_trace : whole.inner.FiniteTrace [true] := by
  change (syncProduct synchronize pair.inner leaf.inner).FiniteTrace [true]
  exact (sync_trace_iff synchronize pair.inner leaf.inner [true]).mpr
    ⟨[true],[true],Alignment.both trivial Alignment.nil,pair_trace,leaf_trace⟩

-- Nontrivial compression of two reachable implementation states.
theorem distinct_reachable_same_view :
    ∃ x y : pair.InnerState, pair.inner.Reachable x ∧ pair.inner.Reachable y ∧
      x ≠ y ∧ pair.project x = pair.project y := by
  refine ⟨(false,false),(true,true),?_,?_,?_,rfl⟩
  · exact ⟨(false,false),[],⟨rfl,rfl⟩,Runs.nil _⟩
  · refine ⟨(false,false),[true],⟨rfl,rfl⟩,?_⟩
    exact Runs.cons (t := (true,true))
      (Or.inl ⟨trivial,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩) (Runs.nil _)
  · intro he
    have bad : false = true := congrArg Prod.fst he
    cases bad

def grandchild : whole.topology.graph.Vertex :=
  (leftChild pair.topology leaf.topology).vertex
    ((leftChild leaf.topology leaf.topology).vertex leaf.topology.root)

theorem grandchild_in_whole :
    Relation.TransGen whole.topology.graph.adj grandchild whole.topology.root :=
  Relation.TransGen.trans ((leftChild pair.topology leaf.topology).map_path
    (Relation.TransGen.single (left_child_edge leaf.topology leaf.topology)))
    (Relation.TransGen.single (left_child_edge pair.topology leaf.topology))

theorem whole_nonvacuous : whole.contract.Nonvacuous whole.inner.FiniteTrace :=
  whole.concrete_nonvacuous ⟨[true],whole_trace,trivial⟩

theorem whole_guarantee (w : List Bool) (h : whole.inner.FiniteTrace w) : allTrue w :=
  whole.concrete_conforms w h trivial

-- Public applicability does not imply concrete applicability.
def oneStepContract : Contract (List Unit) :=
  ⟨fun w => w = [()],fun _ => True⟩

def spurious : CertifiedSystem Unit where
  topology := singletonTopology
  InnerState := Bool
  OuterState := Unit
  inner := AbstractionExamples.blocked
  outer := stateImage AbstractionExamples.blocked AbstractionExamples.forget
  project := AbstractionExamples.forget
  sound := stateImage_simulation _ _
  contract := oneStepContract
  certified := fun _ _ _ => trivial

theorem public_applicability_not_concrete :
    spurious.contract.Nonvacuous spurious.outer.FiniteTrace ∧
      ¬ spurious.contract.Applicable spurious.inner.FiniteTrace := by
  constructor
  · exact ⟨spurious.certified,[()],AbstractionExamples.image_has_step,rfl⟩
  · intro h
    obtain ⟨w,hw,he⟩ := h
    change w = [()] at he
    subst w
    exact AbstractionExamples.blocked_has_no_step hw

end RecursiveExamples
end Holarchy
