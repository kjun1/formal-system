import FormalSystem.System.Dynamic.Certified
import FormalSystem.Examples.System.Certified

set_option warningAsError true

namespace Holarchy
namespace DynamicCertifiedExamples

open LTS CertifiedFamily CertifiedSystem
open RecursiveExamples SemanticExamples

-- A persistent root with an optional subordinate Individual.
def topology : Bool → RootedStructure
  | false => singletonTopology
  | true => RootedStructure.combine singletonTopology singletonTopology

-- Preserve the root, remove or add the two child vertices and attachment
-- edges. No local child identity is asserted to survive this operation.
def retainRoot (x y : RootedStructure) : RootedStructure.Retention x y where
  vertex := {
    relates := fun a b => a = x.root ∧ b = y.root
    forward := by
      intro _ _ _ h k
      exact h.2.trans k.2.symm
    backward := by
      intro _ _ _ h k
      exact h.1.trans k.1.symm }
  edge := {
    relates := fun _ _ => False
    forward := by
      intro _ _ _ h _
      exact False.elim h
    backward := by
      intro _ _ _ h _
      exact False.elim h }
  root := ⟨rfl,rfl⟩
  source := fun _ _ h => False.elim h
  target := fun _ _ h => False.elim h

-- The extended implementation stores a redundant marker.
def State : Bool → Type
  | false => Nat
  | true => Nat × Unit

def value : (g : Bool) → State g → Nat
  | false, s => s
  | true, s => s.1

def localRead (g : Bool) : LTS (State g) Bool where
  initial := fun s => value g s = 0
  step := fun s a t => a = true ∧ t = s

theorem local_labels (g : Bool) {s t : State g} {w : List Bool}
    (hr : (localRead g).Runs s w t) : allTrue w := by
  induction hr with
  | nil _ =>
    intro _ h
    simp at h
  | cons hs _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact hs.1
    · exact ih a h

theorem local_contract (g : Bool) : readContract.Conforms (localRead g).FiniteTrace := by
  intro w hw _
  obtain ⟨_,_,_,hr⟩ := hw
  exact local_labels g hr

def configuration (g : Bool) : CertifiedSystem Bool :=
  atomic (topology g) (localRead g) readContract (local_contract g)

def family (reset : Bool) : CertifiedFamily Bool Bool Unit where
  component := configuration
  initial g s := g = false ∧ value g s = 5
  allowed g _ h := g = false ∧ h = true
  retention g h _ _ := retainRoot (topology g) (topology h)
  transfer g h _ s t := value h t = if reset then 0 else value g s
  publicTransfer g h _ s t := value h t = if reset then 0 else value g s
  transferSound := fun _ _ _ _ _ _ ht => ht

def start : DynamicState Bool (family false).Inner := ⟨false,(5 : Nat)⟩
def extended : DynamicState Bool (family false).Inner := ⟨true,(5,())⟩

theorem safe_change : (family false).concrete.toLTS.step start (.inr ()) extended :=
  ⟨⟨rfl,rfl⟩,rfl⟩

theorem safe_change_reachable : (family false).concrete.toLTS.Reachable extended :=
  reachable_step (reachable_initial ⟨rfl,rfl⟩) safe_change

theorem safe_data :
    (family false).concrete.toLTS.Invariant
      (fun x => value x.1 x.2 = 5) := by
  apply (family false).concrete_invariant (fun g s => value g s = 5)
  · intro g s h
    obtain ⟨t,ht,he⟩ := h
    change t = s at he
    subst s
    exact ht.2
  · intro g s a t hp hs
    have he : t = s := hs.2
    subst t
    exact hp
  · intro g h r s t hp _ ht
    change value h t = value g s at ht
    exact ht.trans hp

def resetStart : DynamicState Bool (family true).Inner := ⟨false,(5 : Nat)⟩
def resetEnd : DynamicState Bool (family true).Inner := ⟨true,(0,())⟩

theorem reset_reachable : (family true).concrete.toLTS.Reachable resetEnd := by
  have hi : (family true).concrete.toLTS.initial resetStart := ⟨rfl,rfl⟩
  have hs : (family true).concrete.toLTS.step resetStart (.inr ()) resetEnd :=
    ⟨⟨rfl,rfl⟩,rfl⟩
  exact reachable_step (reachable_initial hi) hs

-- Both families have the same local configuration certificates. They
-- nevertheless differ in migration safety.
theorem local_certificate_not_migration_safety :
    (∀ g, (configuration g).contract.Conforms (configuration g).outer.FiniteTrace) ∧
    ¬ (family true).concrete.toLTS.Invariant (fun x => value x.1 x.2 = 5) := by
  refine ⟨fun g => (configuration g).certified,?_⟩
  intro h
  have bad := h resetEnd reset_reachable
  change (0 : Nat) = 5 at bad
  omega

def paired : CertifiedFamily (Bool × Bool) Bool Unit :=
  (family false).combineFromContracts (family false) synchronize readContract
    (fun _ _ _ _ _ al _ hl hr => aligned_all_true al (hl trivial) (hr trivial))

def pairedStart : DynamicState (Bool × Bool) paired.Inner :=
  ⟨(false,false),((5 : Nat),(5 : Nat))⟩

def pairedEnd : DynamicState (Bool × Bool) paired.Inner :=
  ⟨(true,true),((5,()),(5,()))⟩

theorem paired_change :
    paired.concrete.toLTS.step pairedStart (.inr ()) pairedEnd :=
  ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨rfl,rfl⟩⟩

theorem paired_trace : paired.concrete.toLTS.FiniteTrace [.inr (),.inl true] := by
  refine ⟨pairedStart,pairedEnd,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,?_⟩
  have hr : paired.concrete.toLTS.step pairedEnd (.inl true) pairedEnd :=
    ⟨(true,true),pairedEnd.2,pairedEnd.2,rfl,rfl,
      Or.inl ⟨trivial,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
  exact Runs.cons paired_change (Runs.cons hr (Runs.nil _))

theorem parent_persists :
    (paired.retention (false,false) (true,true) ()
      ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩).vertex.relates
      (paired.component (false,false)).topology.root
      (paired.component (true,true)).topology.root :=
  (paired.retention _ _ _ ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩).root

-- Global histories may include both kinds of label. Certify the public
-- normal labels directly, including after cutover, without assuming that
-- the cutover state is an ordinary initial state of a local LTS.
def validLabel : Sum Bool Unit → Prop
  | .inl a => a = true
  | .inr _ => True

def globalContract : Contract (List (Sum Bool Unit)) :=
  ⟨fun _ => True,fun w => ∀ a ∈ w, validLabel a⟩

theorem paired_public_step {s t : DynamicState (Bool × Bool) paired.Outer}
    {a : Sum Bool Unit} (hs : paired.public.toLTS.step s a t) :
    validLabel a := by
  cases a with
  | inr _ => trivial
  | inl a =>
    obtain ⟨g,x,y,_,_,hr⟩ := hs
    obtain ⟨p,q,hpq,_,_⟩ := hr
    rcases hpq with ⟨_,hl,_⟩ | ⟨hn,_⟩
    · exact hl.1
    · exact False.elim (hn trivial)

theorem paired_public_run {s t : DynamicState (Bool × Bool) paired.Outer}
    {w : List (Sum Bool Unit)} (hr : paired.public.toLTS.Runs s w t) :
    ∀ a ∈ w, validLabel a := by
  induction hr with
  | nil _ =>
    intro _ h
    simp at h
  | cons hs _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ht
    · subst a
      exact paired_public_step hs
    · exact ih a ht

def pairedVerified : paired.Verified where
  contract := globalContract
  publicOK := by
    intro w hw _
    obtain ⟨_,_,_,hr⟩ := hw
    exact paired_public_run hr

theorem paired_nonvacuous : globalContract.Nonvacuous paired.concrete.toLTS.FiniteTrace :=
  ⟨pairedVerified.concreteOK,[.inr (),.inl true],paired_trace,trivial⟩

end DynamicCertifiedExamples
end Holarchy
