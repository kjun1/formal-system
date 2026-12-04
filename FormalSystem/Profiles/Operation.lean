import FormalSystem.Semantics.Contract
import FormalSystem.Behavior.LTS

set_option warningAsError true

namespace Holarchy

/-- An atomic request/response operation. Nondeterminism and partiality
    are explicit in the relation. The state carrier is owned by the model. -/
abbrev Operation (S I O : Type) := S → I → O → S → Prop

namespace Operation

variable {S T I M O : Type}

def ofLTS (b : LTS S (I × O)) : Operation S I O :=
  fun s i o t => b.step s (i,o) t

def toLTS (op : Operation S I O) (initial : S → Prop) : LTS S (I × O) where
  initial := initial
  step s label t := op s label.1 label.2 t

theorem of_toLTS (op : Operation S I O) (initial : S → Prop) :
    ofLTS (toLTS op initial) = op := rfl

-- An atomic serial composition over disjoint state carriers. The
-- intermediate result is internal; intermediate side effects are not hidden
-- by any additional rollback or interference guarantee.
def serial (first : Operation S I M) (second : Operation T M O) :
    Operation (S × T) I O :=
  fun s i o t => ∃ m, first s.1 i m t.1 ∧ second s.2 m o t.2

end Operation

structure OperationOutcome (S I O : Type) where
  before : S
  input : I
  output : O
  after : S

structure OperationSpec (S I O : Type) where
  pre : S → I → Prop
  post : S → I → O → S → Prop

namespace OperationSpec

variable {S T I M O : Type}

def toContract (spec : OperationSpec S I O) : Contract (OperationOutcome S I O) where
  premise x := spec.pre x.before x.input
  promise x := spec.post x.before x.input x.output x.after

-- Safety is conditional on the caller satisfying the precondition.
-- A conforming operation can still reject every request.
def ConformsOn (spec : OperationSpec S I O) (op : Operation S I O)
    (domain : S → Prop) : Prop :=
  spec.toContract.Conforms (fun x =>
    domain x.before ∧ op x.before x.input x.output x.after)

-- Every admitted request at a selected state has at least one outcome.
-- This is atomic availability, not eventual scheduling of a request.
def AvailableOn (spec : OperationSpec S I O) (op : Operation S I O)
    (domain : S → Prop) : Prop :=
  ∀ s i, domain s → spec.pre s i → ∃ o t, op s i o t

def ImplementsOn (spec : OperationSpec S I O) (op : Operation S I O)
    (domain : S → Prop) : Prop :=
  spec.ConformsOn op domain ∧ spec.AvailableOn op domain

theorem conforming_step (spec : OperationSpec S I O)
    {op : Operation S I O} {domain : S → Prop}
    (ok : spec.ConformsOn op domain) {s t : S} {i : I} {o : O}
    (hs : domain s) (hp : spec.pre s i) (step : op s i o t) :
    spec.post s i o t :=
  ok ⟨s,i,o,t⟩ ⟨hs,step⟩ hp

theorem implements_mono (spec : OperationSpec S I O)
    {op : Operation S I O} {small large : S → Prop}
    (incl : ∀ s, small s → large s) (ok : spec.ImplementsOn op large) :
    spec.ImplementsOn op small := by
  constructor
  · intro x hx hp
    exact ok.1 x ⟨incl x.before hx.1,hx.2⟩ hp
  · intro s i hs hp
    exact ok.2 s i (incl s hs) hp

-- The weakening obligation is on inputs, independently of whether an
-- output exists. This is stronger than expressing only an implication
-- over complete outcomes when the output carrier may be empty.
structure Refines (detail abstract : OperationSpec S I O) : Prop where
  preWeakens : ∀ s i, abstract.pre s i → detail.pre s i
  postStrengthens : ∀ s i o t, abstract.pre s i →
    detail.post s i o t → abstract.post s i o t

theorem Refines.contract_refines {detail abstract : OperationSpec S I O}
    (h : detail.Refines abstract) : detail.toContract.Refines abstract.toContract :=
  ⟨fun x hp => h.preWeakens x.before x.input hp,
    fun x hp hq => h.postStrengthens x.before x.input x.output x.after hp hq⟩

theorem Refines.refl (spec : OperationSpec S I O) : spec.Refines spec :=
  ⟨fun _ _ h => h,fun _ _ _ _ _ h => h⟩

theorem Refines.trans {a b c : OperationSpec S I O}
    (h : a.Refines b) (k : b.Refines c) : a.Refines c :=
  ⟨fun s i hp => h.preWeakens s i (k.preWeakens s i hp),
    fun s i o t hp hq => k.postStrengthens s i o t hp
      (h.postStrengthens s i o t (k.preWeakens s i hp) hq)⟩

theorem Refines.implementation {detail abstract : OperationSpec S I O}
    (h : detail.Refines abstract) {op : Operation S I O} {domain : S → Prop}
    (ok : detail.ImplementsOn op domain) : abstract.ImplementsOn op domain := by
  constructor
  · exact h.contract_refines.conforms ok.1
  · intro s i hs hp
    exact ok.2 s i hs (h.preWeakens s i hp)

-- Compatibility must hold for every possible intermediate value and
-- first-component next state allowed by the first specification.
def CompatibleAt (first : OperationSpec S I M) (second : OperationSpec T M O)
    (s : S) (t : T) (i : I) : Prop :=
  ∀ m u, first.post s i m u → second.pre t m

def serial (first : OperationSpec S I M) (second : OperationSpec T M O) :
    OperationSpec (S × T) I O where
  pre s i := first.pre s.1 i ∧ first.CompatibleAt second s.1 s.2 i
  post s i o t := ∃ m, first.post s.1 i m t.1 ∧ second.post s.2 m o t.2

theorem serial_implements (first : OperationSpec S I M)
    (second : OperationSpec T M O)
    {op1 : Operation S I M} {op2 : Operation T M O}
    {d1 : S → Prop} {d2 : T → Prop}
    (h1 : first.ImplementsOn op1 d1) (h2 : second.ImplementsOn op2 d2) :
    (first.serial second).ImplementsOn (Operation.serial op1 op2)
      (fun s => d1 s.1 ∧ d2 s.2) := by
  constructor
  · intro x hx hp
    change (d1 x.before.1 ∧ d2 x.before.2) ∧
      Operation.serial op1 op2 x.before x.input x.output x.after at hx
    change first.pre x.before.1 x.input ∧
      first.CompatibleAt second x.before.1 x.before.2 x.input at hp
    obtain ⟨m,hm1,hm2⟩ := hx.2
    have post1 := first.conforming_step h1.1 hx.1.1 hp.1 hm1
    have pre2 := hp.2 m x.after.1 post1
    have post2 := second.conforming_step h2.1 hx.1.2 pre2 hm2
    exact ⟨m,post1,post2⟩
  · intro s i hs hp
    change d1 s.1 ∧ d2 s.2 at hs
    change first.pre s.1 i ∧ first.CompatibleAt second s.1 s.2 i at hp
    obtain ⟨m,t,hm⟩ := h1.2 s.1 i hs.1 hp.1
    have post1 := first.conforming_step h1.1 hs.1 hp.1 hm
    obtain ⟨o,u,hu⟩ := h2.2 s.2 m hs.2 (hp.2 m t post1)
    exact ⟨o,(t,u),m,hm,hu⟩

end OperationSpec

/-- Each exposed operation has its own input and output type. A label
    denotes an entire atomic call, not an asynchronous request event. -/
abbrev InterfaceCall (K : Type) (Input Output : K → Type) :=
  Sigma (fun k => Input k × Output k)

structure InterfaceSpec (S K : Type) (Input Output : K → Type) where
  operation : (k : K) → OperationSpec S (Input k) (Output k)

namespace InterfaceSpec

variable {S K : Type} {Input Output : K → Type}

def toLTS (ops : (k : K) → Operation S (Input k) (Output k))
    (initial : S → Prop) : LTS S (InterfaceCall K Input Output) where
  initial := initial
  step s call t := ops call.1 s call.2.1 call.2.2 t

def operationOf (b : LTS S (InterfaceCall K Input Output)) (k : K) :
    Operation S (Input k) (Output k) :=
  fun s i o t => b.step s ⟨k,(i,o)⟩ t

theorem operation_of_toLTS
    (ops : (k : K) → Operation S (Input k) (Output k))
    (initial : S → Prop) (k : K) :
    operationOf (toLTS ops initial) k = ops k := rfl

def ImplementsOn (spec : InterfaceSpec S K Input Output)
    (b : LTS S (InterfaceCall K Input Output)) (domain : S → Prop) : Prop :=
  ∀ k, (spec.operation k).ImplementsOn (operationOf b k) domain

def ImplementsReachable (spec : InterfaceSpec S K Input Output)
    (b : LTS S (InterfaceCall K Input Output)) : Prop :=
  spec.ImplementsOn b b.Reachable

def Refines (detail abstract : InterfaceSpec S K Input Output) : Prop :=
  ∀ k, (detail.operation k).Refines (abstract.operation k)

theorem implements_refines {detail abstract : InterfaceSpec S K Input Output}
    {b : LTS S (InterfaceCall K Input Output)} {domain : S → Prop}
    (h : detail.Refines abstract) (ok : detail.ImplementsOn b domain) :
    abstract.ImplementsOn b domain :=
  fun k => (h k).implementation (ok k)

theorem implements_mono (spec : InterfaceSpec S K Input Output)
    {b : LTS S (InterfaceCall K Input Output)} {small large : S → Prop}
    (incl : ∀ s, small s → large s) (ok : spec.ImplementsOn b large) :
    spec.ImplementsOn b small :=
  fun k => (spec.operation k).implements_mono incl (ok k)

theorem accepts (spec : InterfaceSpec S K Input Output)
    {b : LTS S (InterfaceCall K Input Output)} {domain : S → Prop}
    (ok : spec.ImplementsOn b domain) (k : K) {s : S} (i : Input k)
    (hs : domain s) (hp : (spec.operation k).pre s i) :
    ∃ o t, b.step s ⟨k,(i,o)⟩ t :=
  (ok k).2 s i hs hp

theorem step_post (spec : InterfaceSpec S K Input Output)
    {b : LTS S (InterfaceCall K Input Output)} {domain : S → Prop}
    (ok : spec.ImplementsOn b domain) (k : K) {s t : S}
    {i : Input k} {o : Output k} (hs : domain s)
    (hp : (spec.operation k).pre s i) (step : b.step s ⟨k,(i,o)⟩ t) :
    (spec.operation k).post s i o t :=
  (spec.operation k).conforming_step (ok k).1 hs hp step

end InterfaceSpec

end Holarchy
