import FormalSystem.Core.Category
import FormalSystem.Structure.Graph

set_option warningAsError true

namespace Holarchy

namespace IdentifiedGraph

-- Retain the Relationship witness together with its ordered endpoints.
-- The vertex carrier is the registry; only actual Part-of edges occur.
def partSlice (m : Model) (t : m.Time) : IdentifiedGraph where
  Vertex := m.Individual
  Edge := { e : m.Relationship × (m.Individual × m.Individual) //
    m.relationshipExists e.1 t ∧ m.kind e.1 = m.partKind ∧
      m.endpoints e.1 t = some [(e.2.1,t),(e.2.2,t)] }
  source e := e.val.2.1
  target e := e.val.2.2

theorem partSlice_adj (m : Model) (t : m.Time) (a b : m.Individual) :
    (partSlice m t).adj a b ↔ m.part t a b := by
  constructor
  · intro h
    obtain ⟨e,ha,hb⟩ := h
    change e.val.2.1 = a at ha
    change e.val.2.2 = b at hb
    refine ⟨e.val.1,e.property.1,e.property.2.1,?_⟩
    exact e.property.2.2.trans (by rw [ha,hb])
  · intro h
    obtain ⟨q,hq,hk,he⟩ := h
    exact ⟨⟨(q,a,b),hq,hk,he⟩,rfl,rfl⟩

theorem partSlice_acyclic (m : Model) (valid : m.HolarchyValid) (t : m.Time) :
    (partSlice m t).Acyclic := by
  intro a h
  exact (holarchy_strict_order m valid t).1 a
    (Relation.TransGen.mono (fun x y hxy => (partSlice_adj m t x y).mp hxy) h)

def mapPartSlice {sig : CoreSignature} {X Y : ModelOver sig}
    (f : ModelOver.Hom X Y) (t : X.Time) :
    Hom (partSlice X.toModel t) (partSlice Y.toModel (f.time t)) where
  vertex := f.individual
  edge e :=
    ⟨(f.relationship e.val.1,f.individual e.val.2.1,f.individual e.val.2.2),
      f.mapExists (.inr e.val.1) t e.property.1,
      (f.mapKind e.val.1).trans e.property.2.1,
      f.mapEndpoints e.val.1 t _ e.property.1 e.property.2.2⟩
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

end IdentifiedGraph

/-- A snapshot-specific binding of an identified Part-of graph to the
    common Core registry. A local graph is only a selected scope: this
    does not assert surjectivity over all active Core identities. -/
structure PartIdentityMap (m : Model) (G : IdentifiedGraph) where
  individual : G.Vertex → m.Individual
  relationship : G.Edge → m.Relationship

namespace PartIdentityMap

variable {m : Model} {G : IdentifiedGraph}

structure MatchesAt (b : PartIdentityMap m G) (t : m.Time) : Prop where
  individualsInjective : Function.Injective b.individual
  relationshipsInjective : Function.Injective b.relationship
  activeIndividual : ∀ v, m.individualExists (b.individual v) t
  activeRelationship : ∀ e, m.relationshipExists (b.relationship e) t
  partKind : ∀ e, m.kind (b.relationship e) = m.partKind
  endpoints : ∀ e, m.endpoints (b.relationship e) t =
    some [(b.individual (G.source e),t),(b.individual (G.target e),t)]

def toPartSlice (b : PartIdentityMap m G) {t : m.Time}
    (h : b.MatchesAt t) : IdentifiedGraph.Hom G (IdentifiedGraph.partSlice m t) where
  vertex := b.individual
  edge e := ⟨(b.relationship e,b.individual (G.source e),b.individual (G.target e)),
    h.activeRelationship e,h.partKind e,h.endpoints e⟩
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

theorem part_preserved (b : PartIdentityMap m G) {t : m.Time}
    (h : b.MatchesAt t) {v w : G.Vertex} (edge : G.adj v w) :
    m.part t (b.individual v) (b.individual w) :=
  (IdentifiedGraph.partSlice_adj m t _ _).mp ((b.toPartSlice h).map_adj edge)

end PartIdentityMap

end Holarchy
