import FormalSystem.System.Shared
import FormalSystem.Examples.System.Certified

set_option warningAsError true

namespace Holarchy
namespace SharedRecursiveExamples

open LTS IdentifiedGraph CertifiedSystem
open RecursiveExamples SemanticExamples

-- Each scope contains the shared child (false) and its own root (true).
def localGraph : IdentifiedGraph where
  Vertex := Bool
  Edge := Unit
  source := fun _ => false
  target := fun _ => true

def localRank (b : Bool) : Nat := if b then 1 else 0

def topology : RootedStructure where
  graph := localGraph
  root := true
  acyclic := rank_acyclic localGraph localRank (fun _ => by change (0 : Nat) < 1; decide)
  covers := by
    intro v
    cases v
    · exact Relation.ReflTransGen.single ⟨(),rfl,rfl⟩
    · exact Relation.ReflTransGen.refl

def common : IdentifiedGraph := RecursiveExamples.singletonGraph

def embed : Hom common localGraph where
  vertex := fun _ => false
  edge := Empty.elim
  mapSource e := nomatch e
  mapTarget e := nomatch e

def identifyBoth : (glue embed embed).Vertex → Bool :=
  CarrierGluing.descend embed.vertex embed.vertex id id (fun _ => rfl)

def distinguishLeft : (glue embed embed).Vertex → Bool :=
  CarrierGluing.descend embed.vertex embed.vertex id (fun _ => false) (fun _ => rfl)

def distinguishRight : (glue embed embed).Vertex → Bool :=
  CarrierGluing.descend embed.vertex embed.vertex (fun _ => false) id (fun _ => rfl)

def distinguishEdges : (glue embed embed).Edge → Bool :=
  CarrierGluing.descend embed.edge embed.edge (fun _ => false) (fun _ => true)
    (fun e => nomatch e)

def overlap : RootedStructure.Overlap topology topology where
  common := common
  left := embed
  right := embed
  valid := glue_acyclic_of_rank embed embed localRank localRank
    (fun _ => rfl) (fun _ => by change (0 : Nat) < 1; decide) (fun _ => by change (0 : Nat) < 1; decide)
  leftVertices := by
    intro a b h
    exact congrArg identifyBoth h
  rightVertices := by
    intro a b h
    exact congrArg identifyBoth h
  leftEdges := by
    intro a b _
    cases a
    cases b
    rfl
  rightEdges := by
    intro a b _
    cases a
    cases b
    rfl
  vertexOverlap := by
    intro a b
    constructor
    · intro h
      have ha : a = false := congrArg distinguishLeft h
      have hb : false = b := congrArg distinguishRight h
      exact ⟨(),ha.symm,hb⟩
    · rintro ⟨c,ha,hb⟩
      rw [← ha,← hb]
      exact CarrierGluing.agree embed.vertex embed.vertex c
  edgeOverlap := by
    intro a b
    constructor
    · intro h
      have bad : false = true := congrArg distinguishEdges h
      cases bad
    · rintro ⟨e,_,_⟩
      exact Empty.elim e

def component : CertifiedSystem Bool :=
  atomic topology toggler readContract (profile_contract toggler_profile)

def view : VertexView component Bool where
  inner := fun _ x => x
  outer := fun _ x => x
  preserves := fun _ _ => rfl

def assembly : SharedAssembly component component Bool :=
  ⟨overlap,view,view⟩

theorem shared_child_identity :
    overlap.leftChild.vertex false = overlap.rightChild.vertex false :=
  overlap.shared_vertex ()

theorem distinct_roots :
    overlap.leftChild.vertex true ≠ overlap.rightChild.vertex true := by
  intro h
  obtain ⟨c,he,_⟩ := (overlap.same_vertex_iff true true).mp h
  have bad : false = true := he
  cases bad

def sharedChild : overlap.combine.graph.Vertex :=
  overlap.leftChild.vertex false

theorem shared_has_two_parents :
    overlap.combine.graph.adj sharedChild (overlap.leftChild.vertex true) ∧
    overlap.combine.graph.adj sharedChild (overlap.rightChild.vertex true) := by
  constructor
  · exact overlap.leftChild.map_adj ⟨(),rfl,rfl⟩
  · unfold sharedChild
    rw [shared_child_identity]
    exact overlap.rightChild.map_adj ⟨(),rfl,rfl⟩

def concretePair (b : Bool) : assembly.ConcreteState :=
  ⟨(b,b),rfl⟩

def abstractBit (x : assembly.PublicState) : Bool := x.val.1

theorem abstractBit_injective : Function.Injective abstractBit := by
  intro x y h
  apply Subtype.ext
  have hx : x.val.1 = x.val.2 := congrFun x.property ()
  have hy : y.val.1 = y.val.2 := congrFun y.property ()
  exact Prod.ext h (hx.symm.trans (h.trans hy))

def composed : CertifiedSystem Bool :=
  assembly.assembleExact synchronize abstractBit readContract
    (stepLifts_of_injective (assembly.publicProduct synchronize) abstractBit abstractBit_injective)
    (fun _ _ _ al _ hl hr => aligned_all_true al (hl trivial) (hr trivial))

theorem concrete_run : composed.inner.FiniteTrace [true] := by
  refine ⟨concretePair false,concretePair true,⟨rfl,rfl⟩,?_⟩
  exact Runs.cons (t := concretePair true)
    (Or.inl ⟨trivial,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩) (Runs.nil _)

theorem composed_nonvacuous : composed.contract.Nonvacuous composed.inner.FiniteTrace :=
  composed.concrete_nonvacuous ⟨[true],concrete_run,trivial⟩

theorem cannot_disagree (x : composed.InnerState) : x.val.1 = x.val.2 :=
  assembly.identified_agreement x false false shared_child_identity

-- Re-export the bit from the composed interface. Its meaning refers to
-- the shared child in the composed topology, not to an invented copy.
def exported (b : Bool) : common.Vertex → Bool := fun _ => b

theorem exported_bit (x : composed.InnerState) :
    assembly.concreteValue x = exported (composed.project x) :=
  rfl

def composedView : VertexView composed Bool where
  inner := fun _ x => x.val.1
  outer := fun _ x => x
  preserves := fun _ _ => rfl

theorem exported_child_value (x : composed.InnerState) :
    composedView.inner sharedChild x = view.inner false x.val.1 :=
  rfl

end SharedRecursiveExamples
end Holarchy
