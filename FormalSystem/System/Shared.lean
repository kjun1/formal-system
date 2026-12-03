import FormalSystem.System.Certified
import FormalSystem.SharedRootedComposition

set_option warningAsError true

namespace Holarchy
namespace LTS

variable {S T U V K A : Type}

-- The state map between compatible pairs retains a proof of consistency.
def mapShared (f : S → U) (g : T → V)
    (l : S → K) (r : T → K) (l' : U → K) (r' : V → K)
    (hl : ∀ s, l s = l' (f s)) (hr : ∀ t, r t = r' (g t)) :
    SharedState l r → SharedState l' r' :=
  fun x => ⟨(f x.val.1,g x.val.2),
    (hl x.val.1).symm.trans (x.property.trans (hr x.val.2))⟩

theorem functional_simulation_shared (H : A → Prop)
    {b : LTS S A} {c : LTS T A} {b' : LTS U A} {c' : LTS V A}
    {f : S → U} {g : T → V}
    (h : Simulation b b' (fun s u => f s = u))
    (k : Simulation c c' (fun t v => g t = v))
    (l : S → K) (r : T → K) (l' : U → K) (r' : V → K)
    (hl : ∀ s, l s = l' (f s)) (hr : ∀ t, r t = r' (g t)) :
    Simulation (sharedProduct H b c l r) (sharedProduct H b' c' l' r')
      (fun x y => mapShared f g l r l' r' hl hr x = y) := by
  have sim := simulation_shared H h k l r l' r'
    (fun s u he => (hl s).trans (congrArg l' he))
    (fun t v he => (hr t).trans (congrArg r' he))
  constructor
  · intro x hx
    obtain ⟨y,hy,he⟩ := sim.initialMatch x hx
    exact ⟨y,hy,Subtype.ext (Prod.ext he.1 he.2)⟩
  · intro x y a z he hs
    have eq := congrArg Subtype.val he
    have rel : ProdRel (fun s u => f s = u) (fun t v => g t = v) x.val y.val :=
      ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    obtain ⟨z',hz',rel'⟩ := sim.stepMatch x y a z rel hs
    exact ⟨z',hz',Subtype.ext (Prod.ext rel'.1 rel'.2)⟩

end LTS

namespace CertifiedSystem

variable {A : Type}

/-- A view on identified Individuals. Only the selected observable value
    is required to survive abstraction, not the full local state. -/
structure VertexView (s : CertifiedSystem A) (V : Type) where
  inner : s.topology.graph.Vertex → s.InnerState → V
  outer : s.topology.graph.Vertex → s.OuterState → V
  preserves : ∀ v x, inner v x = outer v (s.project x)

/-- Structural overlap and observations indexed by its vertices.
    This profile uses a single value type; it does not interpret every
    possible attribute of an Individual. -/
structure SharedAssembly (L R : CertifiedSystem A) (V : Type) where
  overlap : RootedStructure.Overlap L.topology R.topology
  leftView : VertexView L V
  rightView : VertexView R V

namespace SharedAssembly

open LTS

variable {L R : CertifiedSystem A} {V : Type}

def leftInner (o : SharedAssembly L R V) (x : L.InnerState) :
    o.overlap.common.Vertex → V :=
  fun v => o.leftView.inner (o.overlap.left.vertex v) x

def rightInner (o : SharedAssembly L R V) (x : R.InnerState) :
    o.overlap.common.Vertex → V :=
  fun v => o.rightView.inner (o.overlap.right.vertex v) x

def leftOuter (o : SharedAssembly L R V) (x : L.OuterState) :
    o.overlap.common.Vertex → V :=
  fun v => o.leftView.outer (o.overlap.left.vertex v) x

def rightOuter (o : SharedAssembly L R V) (x : R.OuterState) :
    o.overlap.common.Vertex → V :=
  fun v => o.rightView.outer (o.overlap.right.vertex v) x

theorem left_preserves (o : SharedAssembly L R V) (x : L.InnerState) :
    o.leftInner x = o.leftOuter (L.project x) :=
  funext (fun v => o.leftView.preserves (o.overlap.left.vertex v) x)

theorem right_preserves (o : SharedAssembly L R V) (x : R.InnerState) :
    o.rightInner x = o.rightOuter (R.project x) :=
  funext (fun v => o.rightView.preserves (o.overlap.right.vertex v) x)

abbrev ConcreteState (o : SharedAssembly L R V) :=
  SharedState o.leftInner o.rightInner

abbrev PublicState (o : SharedAssembly L R V) :=
  SharedState o.leftOuter o.rightOuter

def concrete (o : SharedAssembly L R V) (H : A → Prop) :
    LTS o.ConcreteState A :=
  sharedProduct H L.inner R.inner o.leftInner o.rightInner

def publicProduct (o : SharedAssembly L R V) (H : A → Prop) :
    LTS o.PublicState A :=
  sharedProduct H L.outer R.outer o.leftOuter o.rightOuter

def project (o : SharedAssembly L R V) : o.ConcreteState → o.PublicState :=
  mapShared L.project R.project o.leftInner o.rightInner o.leftOuter o.rightOuter
    o.left_preserves o.right_preserves

theorem sound (o : SharedAssembly L R V) (H : A → Prop) :
    Simulation (o.concrete H) (o.publicProduct H) (fun x y => o.project x = y) :=
  functional_simulation_shared H L.sound R.sound
    o.leftInner o.rightInner o.leftOuter o.rightOuter o.left_preserves o.right_preserves

theorem concrete_agreement (o : SharedAssembly L R V) (x : o.ConcreteState)
    (v : o.overlap.common.Vertex) :
    o.leftView.inner (o.overlap.left.vertex v) x.val.1 =
      o.rightView.inner (o.overlap.right.vertex v) x.val.2 :=
  congrFun x.property v

theorem public_agreement (o : SharedAssembly L R V) (x : o.PublicState)
    (v : o.overlap.common.Vertex) :
    o.leftView.outer (o.overlap.left.vertex v) x.val.1 =
      o.rightView.outer (o.overlap.right.vertex v) x.val.2 :=
  congrFun x.property v

-- A structurally identified vertex has equal observations at every
-- compatible state, not just on the images of a named common vertex.
theorem identified_agreement (o : SharedAssembly L R V) (x : o.ConcreteState)
    (a : L.topology.graph.Vertex) (b : R.topology.graph.Vertex)
    (he : o.overlap.leftChild.vertex a = o.overlap.rightChild.vertex b) :
    o.leftView.inner a x.val.1 = o.rightView.inner b x.val.2 := by
  obtain ⟨v,hl,hr⟩ := (o.overlap.same_vertex_iff a b).mp he
  rw [← hl,← hr]
  exact o.concrete_agreement x v

def sharedValue (o : SharedAssembly L R V) (x : o.PublicState) :
    o.overlap.common.Vertex → V :=
  o.leftOuter x.val.1

def concreteValue (o : SharedAssembly L R V) (x : o.ConcreteState) :
    o.overlap.common.Vertex → V :=
  o.leftInner x.val.1

theorem value_preserved (o : SharedAssembly L R V) (x : o.ConcreteState) :
    o.concreteValue x = o.sharedValue (o.project x) :=
  o.left_preserves x.val.1

/-- The resulting system has the same type as its components.
    Public-state abstraction and shared observation export are distinct. -/
def assemble (o : SharedAssembly L R V) (H : A → Prop) {U : Type}
    (abstract : o.PublicState → U) (whole : Contract (List A))
    (ok : whole.Conforms (stateImage (o.publicProduct H) abstract).FiniteTrace) :
    CertifiedSystem A where
  topology := o.overlap.combine
  InnerState := o.ConcreteState
  OuterState := U
  inner := o.concrete H
  outer := stateImage (o.publicProduct H) abstract
  project := fun x => abstract (o.project x)
  sound := functional_simulation_comp (o.sound H)
    (stateImage_simulation (o.publicProduct H) abstract)
  contract := whole
  certified := ok

-- Contract composition is first proved on the unconstrained product,
-- restricted to compatible states, and transferred through exact lifting.
def assembleExact (o : SharedAssembly L R V) (H : A → Prop) {U : Type}
    (abstract : o.PublicState → U) (whole : Contract (List A))
    (lift : StepLifts (o.publicProduct H) abstract)
    (discharge : ∀ u v w, Alignment H u v w → whole.premise w →
      L.contract.Admits u → R.contract.Admits v → whole.promise w) :
    CertifiedSystem A :=
  o.assemble H abstract whole
    (trace_contract_of_simulation
      (stateImage_bisimulation (o.publicProduct H) abstract lift).backward
      (shared_contract H L.outer R.outer o.leftOuter o.rightOuter whole
        (sync_contract H L.outer R.outer L.contract R.contract whole
          L.certified R.certified discharge)))

-- To reuse the shared observation at the next level, the new public
-- carrier must still determine it. This obligation is independent of
-- trace conformance and may fail for a sound behavioral abstraction.
theorem export_preserves (o : SharedAssembly L R V) (H : A → Prop) {U : Type}
    (abstract : o.PublicState → U) (whole : Contract (List A))
    (ok : whole.Conforms (stateImage (o.publicProduct H) abstract).FiniteTrace)
    (exportValue : U → o.overlap.common.Vertex → V)
    (keep : ∀ x, o.sharedValue x = exportValue (abstract x))
    (x : o.ConcreteState) :
    o.concreteValue x = exportValue ((o.assemble H abstract whole ok).project x) :=
  (o.value_preserved x).trans (keep (o.project x))

theorem assemble_trace_iff (o : SharedAssembly L R V) (H : A → Prop) {U : Type}
    (abstract : o.PublicState → U) (whole : Contract (List A))
    (ok : whole.Conforms (stateImage (o.publicProduct H) abstract).FiniteTrace)
    (w : List A) :
    (o.assemble H abstract whole ok).inner.FiniteTrace w ↔
      ∃ x y, (syncProduct H L.inner R.inner).initial x ∧
        RunsWithin (syncProduct H L.inner R.inner)
          (SharedCompatible o.leftInner o.rightInner) x w y :=
  shared_trace_iff H L.inner R.inner o.leftInner o.rightInner w

end SharedAssembly
end CertifiedSystem
end Holarchy
