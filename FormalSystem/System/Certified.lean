import FormalSystem.Structure.Rooted
import FormalSystem.Behavior.Abstraction
import FormalSystem.Semantics.Behavior

set_option warningAsError true

namespace Holarchy
namespace LTS

-- Compose functional simulations without losing the abstraction map.
theorem functional_simulation_comp {S T U A : Type}
    {b : LTS S A} {c : LTS T A} {d : LTS U A}
    {f : S → T} {g : T → U}
    (h : Simulation b c (fun s t => f s = t))
    (k : Simulation c d (fun t u => g t = u)) :
    Simulation b d (fun s u => g (f s) = u) := by
  constructor
  · intro s hs
    obtain ⟨t,ht,he⟩ := h.initialMatch s hs
    obtain ⟨u,hu,hf⟩ := k.initialMatch t ht
    exact ⟨u,hu,(congrArg g he).trans hf⟩
  · intro s u a s' he hs
    obtain ⟨t',ht',hf⟩ := h.stepMatch s (f s) a s' rfl hs
    obtain ⟨u',hu',hg⟩ := k.stepMatch (f s) u a t' he ht'
    exact ⟨u',hu',(congrArg g hf).trans hg⟩

theorem functional_simulation_sync {S T U V A : Type}
    (H : A → Prop) {b : LTS S A} {c : LTS T A}
    {b' : LTS U A} {c' : LTS V A} {f : S → U} {g : T → V}
    (h : Simulation b b' (fun s u => f s = u))
    (k : Simulation c c' (fun t v => g t = v)) :
    Simulation (syncProduct H b c) (syncProduct H b' c')
      (fun x y => pairMap f g x = y) := by
  have sim := simulation_sync H h k
  constructor
  · intro x hx
    obtain ⟨y,hy,hr⟩ := sim.initialMatch x hx
    exact ⟨y,hy,Prod.ext hr.1 hr.2⟩
  · intro x y a z he hs
    have hr : ProdRel (fun s u => f s = u) (fun t v => g t = v) x y :=
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    obtain ⟨z',hz',hr'⟩ := sim.stepMatch x y a z hr hs
    exact ⟨z',hz',Prod.ext hr'.1 hr'.2⟩

-- Injectivity is sufficient for step lifting; it is not necessary.
theorem stepLifts_of_injective {S T A : Type} (b : LTS S A) (f : S → T)
    (inj : Function.Injective f) : StepLifts b f := by
  intro s a v h
  obtain ⟨x,y,hxy,hx,hy⟩ := h
  have he : x = s := inj hx
  subst x
  exact ⟨y,hxy,hy⟩

end LTS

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
  project := fun x => abstract (pairMap L.project R.project x)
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
