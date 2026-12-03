import FormalSystem.System.Dynamic.Certified

set_option warningAsError true

namespace Holarchy
namespace CertifiedFamily

variable {G J A R Q : Type}

-- Each edit explicitly identifies the participant being changed.
-- The other participant keeps both its configuration and its state.
def asyncAllowed (L : CertifiedFamily G A R) (B : CertifiedFamily J A Q)
    (x : G × J) (r : Sum R Q) (y : G × J) : Prop :=
  match r with
  | .inl a => L.allowed x.1 a y.1 ∧ x.2 = y.2
  | .inr b => B.allowed x.2 b y.2 ∧ x.1 = y.1

def asyncTransfer {S : G → Type} {T : J → Type}
    (l : (g h : G) → R → S g → S h → Prop)
    (r : (g h : J) → Q → T g → T h → Prop)
    (x y : G × J) (a : Sum R Q) (s : S x.1 × T x.2) (t : S y.1 × T y.2) : Prop :=
  match a with
  | .inl b => l x.1 y.1 b s.1 t.1 ∧
      (⟨x.2,s.2⟩ : DynamicState J T) = ⟨y.2,t.2⟩
  | .inr b => r x.2 y.2 b s.2 t.2 ∧
      (⟨x.1,s.1⟩ : DynamicState G S) = ⟨y.1,t.1⟩

def asyncRetention (L : CertifiedFamily G A R) (B : CertifiedFamily J A Q)
    (x y : G × J) (a : Sum R Q) (h : asyncAllowed L B x a y) :
    RootedStructure.Retention
      (RootedStructure.combine (L.component x.1).topology (B.component x.2).topology)
      (RootedStructure.combine (L.component y.1).topology (B.component y.2).topology) := by
  obtain ⟨g,j⟩ := x
  obtain ⟨g',j'⟩ := y
  cases a with
  | inl r =>
    obtain ⟨hl,he⟩ := h
    change j = j' at he
    subst j'
    exact (L.retention g g' r hl).combine
      (RootedStructure.Retention.identity (B.component j).topology)
  | inr r =>
    obtain ⟨hr,he⟩ := h
    change g = g' at he
    subst g'
    exact (RootedStructure.Retention.identity (L.component g).topology).combine
      (B.retention j j' r hr)

/-- Independent structural composition with unilateral edits.
    Normal actions still use the supplied synchronization predicate.
    Shared mutable state requires additional consistency constraints. -/
def combineAsync (L : CertifiedFamily G A R) (B : CertifiedFamily J A Q)
    (H : A → Prop) (k : Contract (List A))
    (ok : ∀ g j, k.Conforms
      (LTS.stateImage (LTS.syncProduct H (L.component g).outer (B.component j).outer) id).FiniteTrace) :
    CertifiedFamily (G × J) A (Sum R Q) where
  component x := CertifiedSystem.compose (L.component x.1) (B.component x.2) H id k (ok x.1 x.2)
  initial x s := L.initial x.1 s.1 ∧ B.initial x.2 s.2
  allowed := asyncAllowed L B
  retention := asyncRetention L B
  transfer := asyncTransfer L.transfer B.transfer
  publicTransfer := asyncTransfer L.publicTransfer B.publicTransfer
  transferSound := by
    intro x y a s t ha ht
    cases a with
    | inl r =>
      exact ⟨L.transferSound x.1 y.1 r s.1 t.1 ha.1 ht.1,
        congrArg B.project ht.2⟩
    | inr r =>
      exact ⟨B.transferSound x.2 y.2 r s.2 t.2 ha.1 ht.1,
        congrArg L.project ht.2⟩

def combineAsyncFromContracts (L : CertifiedFamily G A R) (B : CertifiedFamily J A Q)
    (H : A → Prop) (k : Contract (List A))
    (discharge : ∀ g j u v w, LTS.Alignment H u v w → k.premise w →
      (L.component g).contract.Admits u → (B.component j).contract.Admits v → k.promise w) :
    CertifiedFamily (G × J) A (Sum R Q) :=
  combineAsync L B H k (fun g j =>
    LTS.trace_contract_of_simulation
      (LTS.stateImage_bisimulation _ id
        (LTS.stepLifts_of_injective _ id (fun _ _ he => he))).backward
      (LTS.sync_contract H (L.component g).outer (B.component j).outer
        (L.component g).contract (B.component j).contract k
        (L.component g).certified (B.component j).certified (discharge g j)))

-- The stationary participant retains its complete dependent state,
-- not merely its externally visible observation.
theorem async_left_stays {L : CertifiedFamily G A R} {B : CertifiedFamily J A Q}
    {x y : G × J} {a : R} {s : L.Inner x.1 × B.Inner x.2}
    {t : L.Inner y.1 × B.Inner y.2}
    (h : asyncTransfer L.transfer B.transfer x y (.inl a) s t) :
    (⟨x.2,s.2⟩ : DynamicState J B.Inner) = ⟨y.2,t.2⟩ :=
  h.2

theorem async_right_stays {L : CertifiedFamily G A R} {B : CertifiedFamily J A Q}
    {x y : G × J} {a : Q} {s : L.Inner x.1 × B.Inner x.2}
    {t : L.Inner y.1 × B.Inner y.2}
    (h : asyncTransfer L.transfer B.transfer x y (.inr a) s t) :
    (⟨x.1,s.1⟩ : DynamicState G L.Inner) = ⟨y.1,t.1⟩ :=
  h.2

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
