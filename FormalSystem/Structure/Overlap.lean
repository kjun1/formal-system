import FormalSystem.Structure.Rooted
import FormalSystem.Structure.Pushout

set_option warningAsError true

namespace Holarchy
namespace RootedStructure

open IdentifiedGraph

/-- A compatible structural overlap. Vertex and edge identity are separate.
    The pushout must be acyclic; faithfulness of its local inclusions is
    an explicit certificate rather than a property of arbitrary quotients. -/
structure Overlap (L R : RootedStructure) where
  common : IdentifiedGraph
  left : Hom common L.graph
  right : Hom common R.graph
  valid : (glue left right).Acyclic
  leftVertices : Function.Injective (inLeft left right).vertex
  rightVertices : Function.Injective (inRight left right).vertex
  leftEdges : Function.Injective (inLeft left right).edge
  rightEdges : Function.Injective (inRight left right).edge
  vertexOverlap : ∀ a b, (inLeft left right).vertex a = (inRight left right).vertex b ↔
    ∃ c, left.vertex c = a ∧ right.vertex c = b
  edgeOverlap : ∀ a b, (inLeft left right).edge a = (inRight left right).edge b ↔
    ∃ c, left.edge c = a ∧ right.edge c = b

namespace Overlap

variable {L R : RootedStructure}

def glued (o : Overlap L R) : IdentifiedGraph :=
  glue o.left o.right

def roots (o : Overlap L R) : Bool → o.glued.Vertex
  | false => (inLeft o.left o.right).vertex L.root
  | true => (inRight o.left o.right).vertex R.root

def graph (o : Overlap L R) : IdentifiedGraph :=
  addRoot o.glued o.roots

theorem covers (o : Overlap L R) (v : o.graph.Vertex) :
    InScope o.graph.adj none v := by
  change InScope (addRoot o.glued o.roots).adj none v
  cases v with
  | none => exact Or.inl rfl
  | some v =>
    apply Or.inr
    refine Quot.inductionOn v ?_
    intro x
    cases x with
    | inl a =>
      apply path_to_parent o.glued o.roots false
      rcases L.covers a with he | hp
      · exact Or.inl (congrArg (inLeft o.left o.right).vertex he)
      · exact Or.inr ((inLeft o.left o.right).map_path hp)
    | inr b =>
      apply path_to_parent o.glued o.roots true
      rcases R.covers b with he | hp
      · exact Or.inl (congrArg (inRight o.left o.right).vertex he)
      · exact Or.inr ((inRight o.left o.right).map_path hp)

def combine (o : Overlap L R) : RootedStructure where
  graph := o.graph
  root := none
  acyclic := addRoot_acyclic o.glued o.roots o.valid
  covers := o.covers

def leftChild (o : Overlap L R) : Hom L.graph o.combine.graph :=
  (inLeft o.left o.right).compose (includeOld o.glued o.roots)

def rightChild (o : Overlap L R) : Hom R.graph o.combine.graph :=
  (inRight o.left o.right).compose (includeOld o.glued o.roots)

theorem left_child_edge (o : Overlap L R) :
    o.combine.graph.adj (o.leftChild.vertex L.root) o.combine.root :=
  attach_edge o.glued o.roots false

theorem right_child_edge (o : Overlap L R) :
    o.combine.graph.adj (o.rightChild.vertex R.root) o.combine.root :=
  attach_edge o.glued o.roots true

theorem left_child_vertices (o : Overlap L R) : Function.Injective o.leftChild.vertex := by
  intro a b h
  exact o.leftVertices (Option.some.inj h)

theorem right_child_vertices (o : Overlap L R) : Function.Injective o.rightChild.vertex := by
  intro a b h
  exact o.rightVertices (Option.some.inj h)

theorem left_child_edges (o : Overlap L R) : Function.Injective o.leftChild.edge := by
  intro a b h
  exact o.leftEdges (Sum.inl.inj h)

theorem right_child_edges (o : Overlap L R) : Function.Injective o.rightChild.edge := by
  intro a b h
  exact o.rightEdges (Sum.inl.inj h)

theorem same_vertex_iff (o : Overlap L R) (a : L.graph.Vertex) (b : R.graph.Vertex) :
    o.leftChild.vertex a = o.rightChild.vertex b ↔
      ∃ c, o.left.vertex c = a ∧ o.right.vertex c = b := by
  constructor
  · intro h
    exact (o.vertexOverlap a b).mp (Option.some.inj h)
  · intro h
    exact congrArg some ((o.vertexOverlap a b).mpr h)

theorem same_edge_iff (o : Overlap L R) (a : L.graph.Edge) (b : R.graph.Edge) :
    o.leftChild.edge a = o.rightChild.edge b ↔
      ∃ c, o.left.edge c = a ∧ o.right.edge c = b := by
  constructor
  · intro h
    exact (o.edgeOverlap a b).mp (Sum.inl.inj h)
  · intro h
    exact congrArg Sum.inl ((o.edgeOverlap a b).mpr h)

theorem shared_vertex (o : Overlap L R) (c : o.common.Vertex) :
    o.leftChild.vertex (o.left.vertex c) = o.rightChild.vertex (o.right.vertex c) :=
  (o.same_vertex_iff _ _).mpr ⟨c,rfl,rfl⟩

end Overlap
end RootedStructure
end Holarchy
