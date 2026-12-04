import FormalSystem.Structure.Pushout

set_option warningAsError true

namespace Holarchy
namespace StructuralPushoutExamples

open CategoryTheory IdentifiedGraph CarrierGluing

-- Both local graphs identify the same two vertices, but not their edges.
def overlap : IdentifiedGraph where
  Vertex := Bool
  Edge := Empty
  source := Empty.elim
  target := Empty.elim

def oneEdge (reverse : Bool) : IdentifiedGraph where
  Vertex := Bool
  Edge := Unit
  source := fun _ => reverse
  target := fun _ => !reverse

def includeVertices (reverse : Bool) : overlap ⟶ oneEdge reverse where
  vertex := id
  edge := Empty.elim
  mapSource e := nomatch e
  mapTarget e := nomatch e

theorem local_acyclic (reverse : Bool) : (oneEdge reverse).Acyclic := by
  apply rank_acyclic (oneEdge reverse)
    (fun v : Bool => if v = reverse then 0 else 1)
  intro e
  change (if reverse = reverse then 0 else 1) <
    (if (!reverse) = reverse then 0 else 1)
  cases reverse <;> decide

def oppositeGlue : IdentifiedGraph := glue (includeVertices false) (includeVertices true)

def vertexLeft (b : Bool) : oppositeGlue.Vertex :=
  (inLeft (includeVertices false) (includeVertices true)).vertex b

def vertexRight (b : Bool) : oppositeGlue.Vertex :=
  (inRight (includeVertices false) (includeVertices true)).vertex b

theorem vertices_agree (b : Bool) : vertexLeft b = vertexRight b :=
  agree (includeVertices false).vertex (includeVertices true).vertex b

theorem forward_edge : oppositeGlue.adj (vertexLeft false) (vertexLeft true) :=
  ⟨(inLeft (includeVertices false) (includeVertices true)).edge (),rfl,rfl⟩

theorem backward_edge : oppositeGlue.adj (vertexLeft true) (vertexLeft false) :=
  ⟨(inRight (includeVertices false) (includeVertices true)).edge (),
    (vertices_agree true).symm,(vertices_agree false).symm⟩

-- Even valid local DAGs can produce a cycle in their graph pushout.
theorem opposite_gluing_cycle :
    (oneEdge false).Acyclic ∧ (oneEdge true).Acyclic ∧ ¬ oppositeGlue.Acyclic :=
  ⟨local_acyclic false,local_acyclic true,
    fun h => h (vertexLeft false) (Relation.TransGen.trans (Relation.TransGen.single forward_edge) (Relation.TransGen.single backward_edge))⟩

-- With compatible orientations the common ranking certifies validity.
theorem parallel_gluing_acyclic :
    (glue (includeVertices false) (includeVertices false)).Acyclic := by
  apply glue_acyclic_of_rank (includeVertices false) (includeVertices false)
    (fun v : Bool => if v then 1 else 0) (fun v : Bool => if v then 1 else 0)
  · intro _
    rfl
  · intro _
    change (0 : Nat) < 1
    decide
  · intro _
    change (0 : Nat) < 1
    decide

end StructuralPushoutExamples
end Holarchy
