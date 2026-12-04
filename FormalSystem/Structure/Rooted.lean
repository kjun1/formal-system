import FormalSystem.Structure.Graph
import Mathlib.Data.Option.Basic
import Mathlib.Data.Sum.Basic

set_option warningAsError true

namespace Holarchy
namespace IdentifiedGraph

-- Disjoint structural composition does not identify either carrier.
def disjoint (L R : IdentifiedGraph) : IdentifiedGraph where
  Vertex := Sum L.Vertex R.Vertex
  Edge := Sum L.Edge R.Edge
  source := Sum.elim (fun e => .inl (L.source e)) (fun e => .inr (R.source e))
  target := Sum.elim (fun e => .inl (L.target e)) (fun e => .inr (R.target e))

def disjointLeft (L R : IdentifiedGraph) : Hom L (disjoint L R) where
  vertex := Sum.inl
  edge := Sum.inl
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

def disjointRight (L R : IdentifiedGraph) : Hom R (disjoint L R) where
  vertex := Sum.inr
  edge := Sum.inr
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

theorem disjoint_path_cases (L R : IdentifiedGraph)
    {x y : (disjoint L R).Vertex} (h : Relation.TransGen (disjoint L R).adj x y) :
    (∃ a b : L.Vertex, x = .inl a ∧ y = .inl b ∧ Relation.TransGen L.adj a b) ∨
      (∃ a b : R.Vertex, x = .inr a ∧ y = .inr b ∧ Relation.TransGen R.adj a b) := by
  induction h using Relation.TransGen.trans_induction_on with
  | base h =>
    obtain ⟨e,ha,hb⟩ := h
    cases e with
    | inl e =>
      exact Or.inl ⟨L.source e,L.target e,ha.symm,hb.symm,Relation.TransGen.single ⟨e,rfl,rfl⟩⟩
    | inr e =>
      exact Or.inr ⟨R.source e,R.target e,ha.symm,hb.symm,Relation.TransGen.single ⟨e,rfl,rfl⟩⟩
  | ih _ _ ih1 ih2 =>
    rcases ih1 with ⟨a,b,ha,hb,hp⟩ | ⟨a,b,ha,hb,hp⟩
    · rcases ih2 with ⟨c,d,hc,hd,hq⟩ | ⟨c,d,hc,hd,hq⟩
      · have he := Sum.inl.inj (hb.symm.trans hc)
        subst c
        exact Or.inl ⟨a,d,ha,hd,Relation.TransGen.trans hp hq⟩
      · have bad := hb.symm.trans hc
        cases bad
    · rcases ih2 with ⟨c,d,hc,hd,hq⟩ | ⟨c,d,hc,hd,hq⟩
      · have bad := hb.symm.trans hc
        cases bad
      · have he := Sum.inr.inj (hb.symm.trans hc)
        subst c
        exact Or.inr ⟨a,d,ha,hd,Relation.TransGen.trans hp hq⟩

theorem disjoint_acyclic (L R : IdentifiedGraph)
    (hl : L.Acyclic) (hr : R.Acyclic) : (disjoint L R).Acyclic := by
  intro v h
  rcases disjoint_path_cases L R h with ⟨a,b,ha,hb,hp⟩ | ⟨a,b,ha,hb,hp⟩
  · have he := Sum.inl.inj (ha.symm.trans hb)
    subst b
    exact hl a hp
  · have he := Sum.inr.inj (ha.symm.trans hb)
    subst b
    exact hr a hp

-- Attach designated child roots to a fresh parent Individual. Existing
-- edges remain unchanged. The new parent has no outgoing Part-of edge.
def addRoot (G : IdentifiedGraph) {J : Type} (attach : J → G.Vertex) : IdentifiedGraph where
  Vertex := Option G.Vertex
  Edge := Sum G.Edge J
  source := Sum.elim (fun e => some (G.source e)) (fun j => some (attach j))
  target := Sum.elim (fun e => some (G.target e)) (fun _ => none)

def includeOld (G : IdentifiedGraph) {J : Type} (attach : J → G.Vertex) :
    Hom G (addRoot G attach) where
  vertex := some
  edge := Sum.inl
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

theorem root_path_shape (G : IdentifiedGraph) {J : Type} (attach : J → G.Vertex)
    {x y : (addRoot G attach).Vertex} (h : Relation.TransGen (addRoot G attach).adj x y) :
    ∃ a : G.Vertex, x = some a ∧
      (y = none ∨ ∃ b : G.Vertex, y = some b ∧ Relation.TransGen G.adj a b) := by
  induction h using Relation.TransGen.trans_induction_on with
  | base h =>
    obtain ⟨e,ha,hb⟩ := h
    cases e with
    | inl e =>
      exact ⟨G.source e,ha.symm,Or.inr ⟨G.target e,hb.symm,Relation.TransGen.single ⟨e,rfl,rfl⟩⟩⟩
    | inr j =>
      exact ⟨attach j,ha.symm,Or.inl hb.symm⟩
  | ih _ _ ih1 ih2 =>
    obtain ⟨a,ha,hm⟩ := ih1
    obtain ⟨b,hb,hy⟩ := ih2
    refine ⟨a,ha,?_⟩
    rcases hm with hn | ⟨c,hc,hp⟩
    · have bad : (none : Option G.Vertex) = some b := hn.symm.trans hb
      cases bad
    · have he := Option.some.inj (hc.symm.trans hb)
      subst b
      rcases hy with hn | ⟨d,hd,hq⟩
      · exact Or.inl hn
      · exact Or.inr ⟨d,hd,Relation.TransGen.trans hp hq⟩

theorem addRoot_acyclic (G : IdentifiedGraph) {J : Type} (attach : J → G.Vertex)
    (valid : G.Acyclic) : (addRoot G attach).Acyclic := by
  intro x h
  obtain ⟨a,ha,hy⟩ := root_path_shape G attach h
  rcases hy with hn | ⟨b,hb,hp⟩
  · have bad : (none : Option G.Vertex) = some a := hn.symm.trans ha
    cases bad
  · have he := Option.some.inj (ha.symm.trans hb)
    subst b
    exact valid a hp

theorem attach_edge (G : IdentifiedGraph) {J : Type} (attach : J → G.Vertex) (j : J) :
    (addRoot G attach).adj (some (attach j)) none :=
  ⟨Sum.inr j,rfl,rfl⟩

theorem path_to_parent (G : IdentifiedGraph) {J : Type} (attach : J → G.Vertex)
    (j : J) {x : G.Vertex} (h : InScope G.adj (attach j) x) :
    Relation.TransGen (addRoot G attach).adj (some x) none := by
  have lifted : Relation.ReflTransGen (addRoot G attach).adj (some x) (some (attach j)) :=
    Relation.ReflTransGen.lift (includeOld G attach).vertex
      (fun _ _ e => (includeOld G attach).map_adj e) h
  exact Relation.TransGen.tail' lifted (attach_edge G attach j)

end IdentifiedGraph

/-- A chosen rooted, static Part-of scope. This is a profile of the Core
    structure: global models need not have a unique root. -/
structure RootedStructure where
  graph : IdentifiedGraph
  root : graph.Vertex
  acyclic : graph.Acyclic
  covers : ∀ v, InScope graph.adj root v

namespace RootedStructure

open IdentifiedGraph

def childRoots (L R : RootedStructure) : Bool → (disjoint L.graph R.graph).Vertex
  | false => .inl L.root
  | true => .inr R.root

def combinedGraph (L R : RootedStructure) : IdentifiedGraph :=
  addRoot (disjoint L.graph R.graph) (childRoots L R)

theorem combined_covers (L R : RootedStructure) (v : (combinedGraph L R).Vertex) :
    InScope (combinedGraph L R).adj none v := by
  cases v with
  | none => exact Relation.ReflTransGen.refl
  | some v =>
    apply Relation.TransGen.to_reflTransGen
    cases v with
    | inl a =>
      apply path_to_parent (disjoint L.graph R.graph) (childRoots L R) false
      exact Relation.ReflTransGen.lift (disjointLeft L.graph R.graph).vertex
        (fun _ _ e => (disjointLeft L.graph R.graph).map_adj e) (L.covers a)
    | inr b =>
      apply path_to_parent (disjoint L.graph R.graph) (childRoots L R) true
      exact Relation.ReflTransGen.lift (disjointRight L.graph R.graph).vertex
        (fun _ _ e => (disjointRight L.graph R.graph).map_adj e) (R.covers b)

def combine (L R : RootedStructure) : RootedStructure where
  graph := combinedGraph L R
  root := none
  acyclic := addRoot_acyclic _ _ (disjoint_acyclic L.graph R.graph L.acyclic R.acyclic)
  covers := combined_covers L R

def leftChild (L R : RootedStructure) : Hom L.graph (combine L R).graph :=
  (disjointLeft L.graph R.graph).compose (includeOld _ (childRoots L R))

def rightChild (L R : RootedStructure) : Hom R.graph (combine L R).graph :=
  (disjointRight L.graph R.graph).compose (includeOld _ (childRoots L R))

theorem left_child_edge (L R : RootedStructure) :
    (combine L R).graph.adj ((leftChild L R).vertex L.root) (combine L R).root :=
  attach_edge _ (childRoots L R) false

theorem right_child_edge (L R : RootedStructure) :
    (combine L R).graph.adj ((rightChild L R).vertex R.root) (combine L R).root :=
  attach_edge _ (childRoots L R) true

theorem children_distinct (L R : RootedStructure) (a : L.graph.Vertex) (b : R.graph.Vertex) :
    (leftChild L R).vertex a ≠ (rightChild L R).vertex b := by
  intro h
  change some (Sum.inl a : Sum L.graph.Vertex R.graph.Vertex) = some (Sum.inr b) at h
  have bad := Option.some.inj h
  cases bad

theorem left_child_injective (L R : RootedStructure) :
    Function.Injective (leftChild L R).vertex :=
  (Option.some_injective _).comp Sum.inl_injective

theorem right_child_injective (L R : RootedStructure) :
    Function.Injective (rightChild L R).vertex :=
  (Option.some_injective _).comp Sum.inr_injective

theorem left_child_not_parent (L R : RootedStructure) (a : L.graph.Vertex) :
    (leftChild L R).vertex a ≠ (combine L R).root := by
  intro h
  change some (Sum.inl a : Sum L.graph.Vertex R.graph.Vertex) = none at h
  cases h

theorem right_child_not_parent (L R : RootedStructure) (b : R.graph.Vertex) :
    (rightChild L R).vertex b ≠ (combine L R).root := by
  intro h
  change some (Sum.inr b : Sum L.graph.Vertex R.graph.Vertex) = none at h
  cases h

end RootedStructure
end Holarchy
