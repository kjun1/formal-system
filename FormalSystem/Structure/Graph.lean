import FormalSystem.Foundation.Relations
import Mathlib.CategoryTheory.Types

set_option warningAsError true

namespace Holarchy

open CategoryTheory

-- Directed multigraphs retain edge identity, even for equal endpoints.
-- This is a structural slice, not an encoding of all temporal Core data.
structure IdentifiedGraph where
  Vertex : Type
  Edge : Type
  source : Edge → Vertex
  target : Edge → Vertex

namespace IdentifiedGraph

-- Adjacency, acyclicity, and its ranking certificate.
def adj (G : IdentifiedGraph) (a b : G.Vertex) : Prop :=
  ∃ e, G.source e = a ∧ G.target e = b

def Acyclic (G : IdentifiedGraph) : Prop :=
  ∀ v, ¬ Relation.TransGen G.adj v v

theorem rank_acyclic (G : IdentifiedGraph) (rank : G.Vertex → Nat)
    (strict : ∀ e, rank (G.source e) < rank (G.target e)) : G.Acyclic := by
  apply ranked_acyclic rank
  intro a b h
  obtain ⟨e,ha,hb⟩ := h
  rw [← ha, ← hb]
  exact strict e

-- Incidence-preserving maps and their laws.
structure Hom (X Y : IdentifiedGraph) where
  vertex : X.Vertex → Y.Vertex
  edge : X.Edge → Y.Edge
  mapSource : ∀ e, Y.source (edge e) = vertex (X.source e)
  mapTarget : ∀ e, Y.target (edge e) = vertex (X.target e)

namespace Hom

variable {X Y Z W : IdentifiedGraph}

theorem ext_maps {f g : Hom X Y} (hv : f.vertex = g.vertex)
    (he : f.edge = g.edge) : f = g := by
  cases f
  cases g
  cases hv
  cases he
  rfl

def identity (X : IdentifiedGraph) : Hom X X where
  vertex := id
  edge := id
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  vertex := fun x => g.vertex (f.vertex x)
  edge := fun e => g.edge (f.edge e)
  mapSource := fun e => (g.mapSource (f.edge e)).trans (congrArg g.vertex (f.mapSource e))
  mapTarget := fun e => (g.mapTarget (f.edge e)).trans (congrArg g.vertex (f.mapTarget e))

theorem identity_comp (f : Hom X Y) : (identity X).compose f = f := by
  apply ext_maps <;> rfl

theorem comp_identity (f : Hom X Y) : f.compose (identity Y) = f := by
  apply ext_maps <;> rfl

theorem comp_assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    (f.compose g).compose h = f.compose (g.compose h) := by
  apply ext_maps <;> rfl

theorem map_adj (f : Hom X Y) {a b : X.Vertex} (h : X.adj a b) :
    Y.adj (f.vertex a) (f.vertex b) := by
  obtain ⟨e,ha,hb⟩ := h
  exact ⟨f.edge e,(f.mapSource e).trans (congrArg f.vertex ha),
    (f.mapTarget e).trans (congrArg f.vertex hb)⟩

theorem map_path (f : Hom X Y) {a b : X.Vertex} (h : Relation.TransGen X.adj a b) :
    Relation.TransGen Y.adj (f.vertex a) (f.vertex b) := Relation.TransGen.lift f.vertex (fun _ _ h => f.map_adj h) h

theorem acyclic_of_target (f : Hom X Y) (h : Y.Acyclic) : X.Acyclic :=
  fun v p => h (f.vertex v) (f.map_path p)

end Hom

instance : Category.{0} IdentifiedGraph where
  Hom := IdentifiedGraph.Hom
  id := Hom.identity
  comp := Hom.compose
  id_comp := Hom.identity_comp
  comp_id := Hom.comp_identity
  assoc := Hom.comp_assoc

end IdentifiedGraph

end Holarchy
