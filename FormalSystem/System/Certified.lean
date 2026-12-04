import FormalSystem.Structure.Rooted
import FormalSystem.Behavior.Abstraction
import FormalSystem.Semantics.Behavior

set_option warningAsError true

namespace Holarchy
/-- Static rooted structure and a concrete/public behavioral interface.
    The root represents the whole individual. A sound state abstraction
    is supplied, and the contract is certified on the public behavior.
    This does not assert temporal Core binding or shared mutable state. -/
structure CertifiedSystem (A : Type) where
  topology : RootedStructure
  InnerState : Type
  OuterState : Type
  inner : LTS InnerState A
  outer : LTS OuterState A
  project : InnerState → OuterState
  sound : LTS.Simulation inner outer (fun s t => project s = t)
  contract : Contract (List A)
  certified : contract.Conforms outer.FiniteTrace

namespace CertifiedSystem

open LTS

variable {A : Type}

/-- A view on identified Individuals. Only the selected observable value
    is required to survive abstraction, not the full local state. -/
structure VertexView (s : CertifiedSystem A) (V : Type) where
  inner : s.topology.graph.Vertex → s.InnerState → V
  outer : s.topology.graph.Vertex → s.OuterState → V
  preserves : ∀ v x, inner v x = outer v (s.project x)

theorem concrete_conforms (s : CertifiedSystem A) :
    s.contract.Conforms s.inner.FiniteTrace :=
  trace_contract_of_simulation s.sound s.certified

theorem concrete_invariant (s : CertifiedSystem A) (p : s.OuterState → Prop)
    (inv : s.outer.Invariant p) :
    s.inner.Invariant (fun x => p (s.project x)) := by
  exact s.sound.invariant_transfer
    (p := fun x => p (s.project x)) (q := p)
    (by
      intro x y he hp
      rw [he]
      exact hp) inv

-- A public witness may be spurious. Nonvacuity of the implementation
-- requires a concrete witness as a separate obligation.
theorem concrete_nonvacuous (s : CertifiedSystem A)
    (applicable : s.contract.Applicable s.inner.FiniteTrace) :
    s.contract.Nonvacuous s.inner.FiniteTrace :=
  ⟨s.concrete_conforms,applicable⟩

def atomic (topology : RootedStructure) {S : Type} (b : LTS S A)
    (k : Contract (List A)) (ok : k.Conforms b.FiniteTrace) :
    CertifiedSystem A where
  topology := topology
  InnerState := S
  OuterState := S
  inner := b
  outer := b
  project := id
  sound := Simulation.refl b
  contract := k
  certified := ok

-- Keep the concrete child states while exposing the abstract image of
-- their synchronized public behavior. Structural disjointness is part
-- of this profile; shared-state assembly needs its own compatibility.
def compose (L R : CertifiedSystem A) (H : A → Prop) {U : Type}
    (abstract : L.OuterState × R.OuterState → U)
    (whole : Contract (List A))
    (ok : whole.Conforms (stateImage (syncProduct H L.outer R.outer) abstract).FiniteTrace) :
    CertifiedSystem A where
  topology := RootedStructure.combine L.topology R.topology
  InnerState := L.InnerState × R.InnerState
  OuterState := U
  inner := syncProduct H L.inner R.inner
  outer := stateImage (syncProduct H L.outer R.outer) abstract
  project := fun x => abstract (Prod.map L.project R.project x)
  sound := functional_simulation_comp (functional_simulation_sync H L.sound R.sound)
    (stateImage_simulation (syncProduct H L.outer R.outer) abstract)
  contract := whole
  certified := ok

-- Exact abstract step lifting lets us derive the public guarantee from
-- the child contracts, rather than assume the abstract guarantee anew.
def composeExact (L R : CertifiedSystem A) (H : A → Prop) {U : Type}
    (abstract : L.OuterState × R.OuterState → U)
    (whole : Contract (List A))
    (lift : StepLifts (syncProduct H L.outer R.outer) abstract)
    (discharge : ∀ u v w, Alignment H u v w → whole.premise w →
      L.contract.Admits u → R.contract.Admits v → whole.promise w) :
    CertifiedSystem A :=
  compose L R H abstract whole
    (trace_contract_of_simulation
      (stateImage_bisimulation (syncProduct H L.outer R.outer) abstract lift).backward
      (sync_contract H L.outer R.outer L.contract R.contract whole
        L.certified R.certified discharge))

-- A concrete joint execution is built from child implementation traces,
-- not from independent abstract witnesses.
theorem compose_trace {L R : CertifiedSystem A} (H : A → Prop) {U : Type}
    (abstract : L.OuterState × R.OuterState → U) (whole : Contract (List A))
    (ok : whole.Conforms (stateImage (syncProduct H L.outer R.outer) abstract).FiniteTrace)
    {u v w : List A} (align : Alignment H u v w)
    (hu : L.inner.FiniteTrace u) (hv : R.inner.FiniteTrace v) :
    (compose L R H abstract whole ok).inner.FiniteTrace w :=
  (sync_trace_iff H L.inner R.inner w).mpr ⟨u,v,align,hu,hv⟩

end CertifiedSystem
end Holarchy
