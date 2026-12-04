import FormalSystem.Semantics.Specification
import FormalSystem.Semantics.Contract
import FormalSystem.Behavior.Composition
import FormalSystem.Behavior.Shared
import FormalSystem.Behavior.Abstraction

set_option warningAsError true

namespace Holarchy

namespace LTS

variable {S T A : Type}

def traceSemantics (S A : Type) : Semantics (LTS S A) (List A → Prop) where
  holds := fun b p => ∀ w, b.FiniteTrace w → p w

def stateSemantics (S A : Type) : Semantics (LTS S A) (S → Prop) where
  holds := fun b p => b.Invariant p

theorem trace_spec_of_refinement {b : LTS S A} {c : LTS T A}
    (h : b.TraceRefines c) {p : Specification (List A → Prop)}
    (hc : (traceSemantics T A).Satisfies c p) :
    (traceSemantics S A).Satisfies b p :=
  fun f hf w hw => hc f hf w (h w hw)

end LTS

namespace LTS

variable {S T A : Type}

theorem trace_contract_of_refinement {b : LTS S A} {c : LTS T A}
    {k : Contract (List A)} (h : b.TraceRefines c)
    (hc : k.Conforms c.FiniteTrace) : k.Conforms b.FiniteTrace :=
  Contract.conforms_mono h hc

theorem trace_contract_of_simulation {b : LTS S A} {c : LTS T A}
    {R : S → T → Prop} {k : Contract (List A)}
    (h : Simulation b c R) (hc : k.Conforms c.FiniteTrace) :
    k.Conforms b.FiniteTrace :=
  trace_contract_of_refinement h.trace_refines hc

end LTS

namespace LTS

variable {S T U K A : Type}

-- T10 specialized to actual LTS synchronization, not just an assumed relation.
theorem sync_contract (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (k1 k2 whole : Contract (List A))
    (ok1 : k1.Conforms b.FiniteTrace) (ok2 : k2.Conforms c.FiniteTrace)
    (discharge : ∀ u v w, Alignment H u v w → whole.premise w →
      k1.Admits u → k2.Admits v → whole.promise w) :
    whole.Conforms (syncProduct H b c).FiniteTrace := by
  intro w hw ha
  obtain ⟨u,v,hal,hu,hv⟩ := (sync_trace_iff H b c w).mp hw
  exact discharge u v w hal ha (ok1 u hu) (ok2 v hv)

-- A contract proved for the independent product remains sound for its
-- shared-state restriction. Applicability is a separate obligation.
theorem shared_contract (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (left : S → K) (right : T → K) (contract : Contract (List A))
    (ok : contract.Conforms (syncProduct H b c).FiniteTrace) :
    contract.Conforms (sharedProduct H b c left right).FiniteTrace :=
  trace_contract_of_refinement (shared_trace_refines H b c left right) ok

theorem stateImage_contract (b : LTS S A) (f : S → U)
    (c : Contract (List A)) (ok : c.Conforms (stateImage b f).FiniteTrace) :
    c.Conforms b.FiniteTrace :=
  trace_contract_of_refinement (stateImage_trace_refines b f) ok

end LTS
end Holarchy
