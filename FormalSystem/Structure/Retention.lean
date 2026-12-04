import FormalSystem.Structure.Rooted
import FormalSystem.Foundation.PartialMatch

set_option warningAsError true

namespace Holarchy

namespace RootedStructure

-- The parent Individual persists across the change. A retained edge
-- must have both endpoints retained; other edges may be added/removed.
-- The correspondence records the selected identity policy; it does not
-- independently establish the identity of real-world objects.
structure Retention (before after : RootedStructure) where
  vertex : PartialMatch before.graph.Vertex after.graph.Vertex
  edge : PartialMatch before.graph.Edge after.graph.Edge
  root : vertex.relates before.root after.root
  source : ∀ e e', edge.relates e e' →
    vertex.relates (before.graph.source e) (after.graph.source e')
  target : ∀ e e', edge.relates e e' →
    vertex.relates (before.graph.target e) (after.graph.target e')

namespace Retention

def identity (s : RootedStructure) : Retention s s where
  vertex := PartialMatch.identity _
  edge := PartialMatch.identity _
  root := rfl
  source := fun _ _ h => congrArg s.graph.source h
  target := fun _ _ h => congrArg s.graph.target h

def compose (p : Retention X Y) (q : Retention Y Z) : Retention X Z where
  vertex := p.vertex.compose q.vertex
  edge := p.edge.compose q.edge
  root := ⟨Y.root,p.root,q.root⟩
  source := by
    intro e f h
    obtain ⟨m,hm,hn⟩ := h
    exact ⟨Y.graph.source m,p.source _ _ hm,q.source _ _ hn⟩
  target := by
    intro e f h
    obtain ⟨m,hm,hn⟩ := h
    exact ⟨Y.graph.target m,p.target _ _ hm,q.target _ _ hn⟩

-- Child identities and parent attachment edges are kept separate.
-- The two child retention maps determine the combined map.
def combine {L L' R R' : RootedStructure}
    (l : Retention L L') (r : Retention R R') :
    Retention (RootedStructure.combine L R) (RootedStructure.combine L' R') where
  vertex := (l.vertex.sum r.vertex).option
  edge := (l.edge.sum r.edge).sum (PartialMatch.identity Bool)
  root := PartialMatch.OptionRel.none
  source := by
    intro e e' h
    change PartialMatch.SumRel (l.edge.sum r.edge) (PartialMatch.identity Bool) e e' at h
    cases h with
    | left h =>
      change PartialMatch.SumRel l.edge r.edge _ _ at h
      cases h with
      | left h => exact PartialMatch.OptionRel.some (PartialMatch.SumRel.left (l.source _ _ h))
      | right h => exact PartialMatch.OptionRel.some (PartialMatch.SumRel.right (r.source _ _ h))
    | right h =>
      change _ = _ at h
      cases h
      rename_i b
      cases b
      · exact PartialMatch.OptionRel.some (PartialMatch.SumRel.left l.root)
      · exact PartialMatch.OptionRel.some (PartialMatch.SumRel.right r.root)
  target := by
    intro e e' h
    change PartialMatch.SumRel (l.edge.sum r.edge) (PartialMatch.identity Bool) e e' at h
    cases h with
    | left h =>
      change PartialMatch.SumRel l.edge r.edge _ _ at h
      cases h with
      | left h => exact PartialMatch.OptionRel.some (PartialMatch.SumRel.left (l.target _ _ h))
      | right h => exact PartialMatch.OptionRel.some (PartialMatch.SumRel.right (r.target _ _ h))
    | right _ => exact PartialMatch.OptionRel.none

theorem combine_left_vertex {L L' R R' : RootedStructure}
    (l : Retention L L') (r : Retention R R')
    {a : L.graph.Vertex} {b : L'.graph.Vertex} (h : l.vertex.relates a b) :
    (l.combine r).vertex.relates ((leftChild L R).vertex a) ((leftChild L' R').vertex b) :=
  PartialMatch.OptionRel.some (PartialMatch.SumRel.left h)

theorem combine_right_vertex {L L' R R' : RootedStructure}
    (l : Retention L L') (r : Retention R R')
    {a : R.graph.Vertex} {b : R'.graph.Vertex} (h : r.vertex.relates a b) :
    (l.combine r).vertex.relates ((rightChild L R).vertex a) ((rightChild L' R').vertex b) :=
  PartialMatch.OptionRel.some (PartialMatch.SumRel.right h)

end Retention
end RootedStructure

namespace RootedStructure.Retention

variable {X Y : RootedStructure}

def reverse (p : Retention X Y) : Retention Y X where
  vertex := p.vertex.reverse
  edge := p.edge.reverse
  root := p.root
  source := fun _ _ h => p.source _ _ h
  target := fun _ _ h => p.target _ _ h

theorem roundtrip_root (p : Retention X Y) :
    (p.compose p.reverse).vertex.relates X.root X.root :=
  ⟨Y.root,p.root,p.root⟩

theorem roundtrip_vertex_iff (p : Retention X Y) (a b : X.graph.Vertex) :
    (p.compose p.reverse).vertex.relates a b ↔ a = b ∧ ∃ c, p.vertex.relates a c :=
  p.vertex.roundtrip_iff a b

theorem roundtrip_edge_iff (p : Retention X Y) (a b : X.graph.Edge) :
    (p.compose p.reverse).edge.relates a b ↔ a = b ∧ ∃ c, p.edge.relates a c :=
  p.edge.roundtrip_iff a b

end RootedStructure.Retention

open CategoryTheory

namespace RootedStructure.Retention

variable {before after : RootedStructure}

/-- The retained subgraph is a span of injective incidence-preserving
    maps, not an assertion that all before/after vertices are identical.
    No new retained identity is manufactured by behavioral equality. -/
def retainedGraph (k : Retention before after) : IdentifiedGraph where
  Vertex := k.vertex.Matched
  Edge := k.edge.Matched
  source e := ⟨(before.graph.source e.val.1,after.graph.source e.val.2),
    k.source _ _ e.property⟩
  target e := ⟨(before.graph.target e.val.1,after.graph.target e.val.2),
    k.target _ _ e.property⟩

def beforeMap (k : Retention before after) : k.retainedGraph ⟶ before.graph where
  vertex v := v.val.1
  edge e := e.val.1
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

def afterMap (k : Retention before after) : k.retainedGraph ⟶ after.graph where
  vertex v := v.val.2
  edge e := e.val.2
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

theorem before_vertices (k : Retention before after) :
    Function.Injective k.beforeMap.vertex :=
  k.vertex.matched_fst_injective

theorem after_vertices (k : Retention before after) :
    Function.Injective k.afterMap.vertex :=
  k.vertex.matched_snd_injective

theorem before_edges (k : Retention before after) :
    Function.Injective k.beforeMap.edge :=
  k.edge.matched_fst_injective

theorem after_edges (k : Retention before after) :
    Function.Injective k.afterMap.edge :=
  k.edge.matched_snd_injective

theorem retained_acyclic (k : Retention before after) : k.retainedGraph.Acyclic :=
  k.beforeMap.acyclic_of_target before.acyclic

def retainedRoot (k : Retention before after) : k.retainedGraph.Vertex :=
  ⟨(before.root,after.root),k.root⟩

def ObservationsAgree (k : Retention before after) {V : Type}
    (old : before.graph.Vertex → V) (new : after.graph.Vertex → V) : Prop :=
  ∀ v w, k.vertex.relates v w → old v = new w

-- Agreement is exactly equality of the restrictions to the common
-- carrier. It does not impose equality on added or removed vertices.
theorem agreement_iff_restrictions (k : Retention before after) {V : Type}
    (old : before.graph.Vertex → V) (new : after.graph.Vertex → V) :
    k.ObservationsAgree old new ↔
      (fun v : k.retainedGraph.Vertex => old (k.beforeMap.vertex v)) =
      (fun v : k.retainedGraph.Vertex => new (k.afterMap.vertex v)) := by
  constructor
  · intro h
    funext v
    exact h v.val.1 v.val.2 v.property
  · intro h v w hv
    exact congrFun h ⟨(v,w),hv⟩

end RootedStructure.Retention

namespace RootedStructure.Retention

variable {X Y Z W : RootedStructure}

theorem ext_matches {p q : Retention X Y}
    (hv : p.vertex = q.vertex) (he : p.edge = q.edge) : p = q := by
  cases p
  cases q
  cases hv
  cases he
  rfl

theorem identity_comp (p : Retention X Y) :
    (identity X).compose p = p :=
  ext_matches p.vertex.identity_comp p.edge.identity_comp

theorem comp_identity (p : Retention X Y) :
    p.compose (identity Y) = p :=
  ext_matches p.vertex.comp_identity p.edge.comp_identity

theorem comp_assoc (p : Retention X Y) (q : Retention Y Z)
    (r : Retention Z W) :
    (p.compose q).compose r = p.compose (q.compose r) :=
  ext_matches (p.vertex.comp_assoc q.vertex r.vertex)
    (p.edge.comp_assoc q.edge r.edge)

-- Observations compose along the selected identity witness, not along
-- arbitrary equal values or coincidentally equal endpoint identifiers.
theorem compose_agreement {V : Type} (p : Retention X Y) (q : Retention Y Z)
    {before : X.graph.Vertex → V} {middle : Y.graph.Vertex → V}
    {after : Z.graph.Vertex → V}
    (hp : p.ObservationsAgree before middle)
    (hq : q.ObservationsAgree middle after) :
    (p.compose q).ObservationsAgree before after := by
  intro v w h
  obtain ⟨u,hu,huw⟩ := h
  exact (hp v u hu).trans (hq u w huw)

end RootedStructure.Retention

-- Use a distinct category object wrapper: structural graph maps and
-- retained-identity correspondences have different semantics.
structure RetentionObject where
  topology : RootedStructure

namespace RetentionObject

open CategoryTheory

instance : Category.{0} RetentionObject where
  Hom X Y := RootedStructure.Retention X.topology Y.topology
  id X := RootedStructure.Retention.identity X.topology
  comp p q := p.compose q
  id_comp := RootedStructure.Retention.identity_comp
  comp_id := RootedStructure.Retention.comp_identity
  assoc := RootedStructure.Retention.comp_assoc

end RetentionObject

end Holarchy
