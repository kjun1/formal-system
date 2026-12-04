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

-- The standard quotient has exactly the former bridge generators.
example {K L R : Type} (f : K → L) (g : K → R) (a b : Sum L R) :
    Function.Coequalizer.Rel (@Sum.inl L R ∘ f) (@Sum.inr L R ∘ g) a b ↔
      ∃ k, a = Sum.inl (f k) ∧ b = Sum.inr (g k) := by
  constructor
  · intro h
    cases h with
    | intro k => exact ⟨k,rfl,rfl⟩
  · rintro ⟨k,rfl,rfl⟩
    exact Function.Coequalizer.Rel.intro k

-- Descending a compatible pair of maps still computes on both injections.
example {K L R X : Type} (f : K → L) (g : K → R)
    (p : L → X) (q : R → X) (ag : ∀ k, p (f k) = q (g k))
    (l : L) (r : R) :
    descend f g p q ag (left f g l) = p l ∧
      descend f g p q ag (right f g r) = q r :=
  ⟨rfl,rfl⟩

-- Gluing vertices does not collapse the two parallel Relationship witnesses.
theorem parallel_edges_distinct :
    (inLeft (includeVertices false) (includeVertices false)).edge () ≠
      (inRight (includeVertices false) (includeVertices false)).edge () := by
  intro h
  let distinguish : (glue (includeVertices false) (includeVertices false)).Edge → Bool :=
    descend (includeVertices false).edge (includeVertices false).edge
      (fun _ => false) (fun _ => true) (fun e => Empty.elim e)
  have bad : false = true := congrArg distinguish h
  cases bad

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
