import FormalSystem.Core.Structure
import Mathlib.Data.List.Basic

set_option warningAsError true

namespace Holarchy

-- This is a partial structural view, not a complete graph encoding.
-- The same Individual carrier is used for the Core and the configuration.
structure StructureBinding (m : Model) (G : Type) where
  active : G → m.Individual → Prop
  part : G → m.Individual → m.Individual → Prop

namespace StructureBinding

variable {m : Model} {G : Type}

def Matches (binding : StructureBinding m G) (g : G) (t : m.Time) : Prop :=
  (∀ i, binding.active g i ↔ m.individualExists i t) ∧
  (∀ a b, binding.part g a b ↔ m.part t a b)

theorem matches_acyclic (binding : StructureBinding m G)
    (valid : m.HolarchyValid) {g : G} {t : m.Time}
    (hmatch : binding.Matches g t) :
    ∀ i, ¬ Relation.TransGen (binding.part g) i i := by
  intro i hp
  have hc : Relation.TransGen (m.part t) i i :=
    Relation.TransGen.mono (fun a b h => (hmatch.2 a b).mp h) hp
  exact (holarchy_strict_order m valid t).1 i hc

end StructureBinding

-- The same-time endpoint is relative to a slice. An absolute reference
-- identifies a different time in the common temporal carrier.
abbrev RelativeEndpoint (m : Model) := m.Individual × Option m.Time

namespace RelativeEndpoint

variable {m : Model}

def resolve (t : m.Time) (e : RelativeEndpoint m) : m.Individual × m.Time :=
  (e.1,e.2.getD t)

noncomputable def normalize (t : m.Time)
    (e : m.Individual × m.Time) : RelativeEndpoint m := by
  classical
  exact (e.1, if e.2 = t then none else some e.2)

theorem resolve_normalize (t : m.Time) (e : m.Individual × m.Time) :
    resolve (m := m) t (normalize (m := m) t e) = e := by
  classical
  rcases e with ⟨i,u⟩
  by_cases h : u = t
  · subst u
    simp [resolve,normalize]
  · simp [resolve,normalize,h]

theorem normalize_current (t : m.Time) (i : m.Individual) :
    normalize (m := m) t (i,t) = (i,none) := by
  classical
  simp [normalize]

theorem normalize_other (t u : m.Time) (i : m.Individual) (h : u ≠ t) :
    normalize (m := m) t (i,u) = (i,some u) := by
  classical
  simp [normalize,h]

def decode (t : m.Time) (es : Option (List (RelativeEndpoint m))) :
    Option (List (m.Individual × m.Time)) :=
  es.map (fun xs => xs.map (resolve (m := m) t))

noncomputable def encode (t : m.Time)
    (es : Option (List (m.Individual × m.Time))) :
    Option (List (RelativeEndpoint m)) :=
  es.map (fun xs => xs.map (normalize (m := m) t))

theorem decode_list (t : m.Time) (es : List (m.Individual × m.Time)) :
    (es.map (normalize (m := m) t)).map (resolve (m := m) t) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, resolve_normalize, ih]

theorem decode_encode (t : m.Time)
    (es : Option (List (m.Individual × m.Time))) :
    decode (m := m) t (encode (m := m) t es) = es := by
  cases es with
  | none => rfl
  | some xs =>
    change some ((xs.map (normalize (m := m) t)).map (resolve (m := m) t)) = some xs
    rw [decode_list]

theorem encode_injective (t : m.Time)
    {x y : Option (List (m.Individual × m.Time))}
    (h : encode (m := m) t x = encode (m := m) t y) : x = y := by
  calc
    x = decode (m := m) t (encode (m := m) t x) := (decode_encode (m := m) t x).symm
    _ = decode (m := m) t (encode (m := m) t y) := congrArg (decode (m := m) t) h
    _ = y := decode_encode (m := m) t y

end RelativeEndpoint

-- The registry and identifier map are owned by the common Core model.
-- Configuration views use exactly its Individual and Relationship carriers,
-- so parallel Relationship identities are not collapsed to endpoint pairs.
structure GraphBinding (m : Model) (G : Type) where
  activeIndividual : G → m.Individual → Prop
  activeRelationship : G → m.Relationship → Prop
  kind : G → m.Relationship → m.Kind
  endpointRefs : G → m.Relationship → Option (List (RelativeEndpoint m))

namespace GraphBinding

variable {m : Model} {G : Type}

structure Matches (b : GraphBinding m G) (g : G) (t : m.Time) : Prop where
  individuals : ∀ i, b.activeIndividual g i ↔ m.individualExists i t
  relationships : ∀ q, b.activeRelationship g q ↔ m.relationshipExists q t
  kinds : ∀ q, b.activeRelationship g q → b.kind g q = m.kind q
  endpoints : ∀ q, b.activeRelationship g q →
    b.endpointRefs g q = RelativeEndpoint.encode (m := m) t (m.endpoints q t)

def part (b : GraphBinding m G) (g : G) (a c : m.Individual) : Prop :=
  ∃ q, b.activeRelationship g q ∧ b.kind g q = m.partKind ∧
    b.endpointRefs g q = some [(a,none),(c,none)]

def toStructureBinding (b : GraphBinding m G) : StructureBinding m G where
  active := b.activeIndividual
  part := b.part

theorem part_iff (b : GraphBinding m G) {g : G} {t : m.Time}
    (hm : b.Matches g t) (a c : m.Individual) :
    b.part g a c ↔ m.part t a c := by
  constructor
  · intro h
    obtain ⟨q,hq,hk,he⟩ := h
    refine ⟨q,(hm.relationships q).mp hq,(hm.kinds q hq).symm.trans hk,?_⟩
    have hd := congrArg (RelativeEndpoint.decode (m := m) t) (hm.endpoints q hq)
    rw [RelativeEndpoint.decode_encode,he] at hd
    exact hd.symm
  · intro h
    obtain ⟨q,hq,hk,he⟩ := h
    have active := (hm.relationships q).mpr hq
    refine ⟨q,active,(hm.kinds q active).trans hk,?_⟩
    rw [hm.endpoints q active,he]
    simp [RelativeEndpoint.encode,RelativeEndpoint.normalize_current]

theorem projected_matches (b : GraphBinding m G) {g : G} {t : m.Time}
    (hm : b.Matches g t) : b.toStructureBinding.Matches g t :=
  ⟨hm.individuals,b.part_iff hm⟩

theorem projected_acyclic (b : GraphBinding m G) (valid : m.HolarchyValid)
    {g : G} {t : m.Time} (hm : b.Matches g t) :
    ∀ i, ¬ Relation.TransGen (b.part g) i i :=
  b.toStructureBinding.matches_acyclic valid (b.projected_matches hm)

-- A matching graph exposes resolved endpoint data exactly, including
-- absolute temporal references, not only the Part-of projection.
theorem endpoint_roundtrip (b : GraphBinding m G) {g : G} {t : m.Time}
    (hm : b.Matches g t) {q : m.Relationship}
    (hq : b.activeRelationship g q) :
    RelativeEndpoint.decode (m := m) t (b.endpointRefs g q) = m.endpoints q t := by
  rw [hm.endpoints q hq,RelativeEndpoint.decode_encode]

end GraphBinding

-- Attributes and classifications belong to the complete state view.
-- A normal transition may change them even with an unchanged graph.
structure MetadataBinding (m : Model) (S : Type) where
  classified : S → Sum m.Individual m.Relationship → m.Classification → Prop
  attrValue : (a : m.Attribute) → S → Sum m.Individual m.Relationship → Option (m.Value a)

namespace MetadataBinding

variable {m : Model} {S : Type}

structure Matches (b : MetadataBinding m S) (s : S) (t : m.Time) : Prop where
  classifications : ∀ x k, m.existsAt x t →
    (b.classified s x k ↔ m.classified x k t)
  attributes : ∀ a x, m.existsAt x t →
    b.attrValue a s x = m.attrValue a x t

theorem same_state_attribute (b : MetadataBinding m S) {s : S} {t u : m.Time}
    (ht : b.Matches s t) (hu : b.Matches s u)
    {x : Sum m.Individual m.Relationship} (hxt : m.existsAt x t)
    (hxu : m.existsAt x u) (a : m.Attribute) :
    m.attrValue a x t = m.attrValue a x u :=
  (ht.attributes a x hxt).symm.trans (hu.attributes a x hxu)

end MetadataBinding
/-- A single state view supplies the graph and metadata of the same Core
    slice. The configuration projection need not be injective: attributes
    and classifications may change without a structural reconfiguration. -/
structure ConfigurationBinding (m : Model) (G S : Type) where
  configuration : S → G
  graph : GraphBinding m G
  metadata : MetadataBinding m S

namespace ConfigurationBinding

variable {m : Model} {G S : Type}

def Matches (b : ConfigurationBinding m G S) (s : S) (t : m.Time) : Prop :=
  b.graph.Matches (b.configuration s) t ∧ b.metadata.Matches s t

def toStructureBinding (b : ConfigurationBinding m G S) : StructureBinding m S where
  active s := b.graph.activeIndividual (b.configuration s)
  part s := b.graph.part (b.configuration s)

theorem projected_matches (b : ConfigurationBinding m G S)
    {s : S} {t : m.Time} (h : b.Matches s t) :
    b.toStructureBinding.Matches s t :=
  b.graph.projected_matches h.1

theorem projected_acyclic (b : ConfigurationBinding m G S)
    (valid : m.HolarchyValid) {s : S} {t : m.Time} (h : b.Matches s t) :
    ∀ i, ¬ Relation.TransGen (b.toStructureBinding.part s) i i :=
  b.toStructureBinding.matches_acyclic valid (b.projected_matches h)

-- Endpoint existence uses the endpoint's own time, not the time anchor
-- of the relationship slice.
theorem endpoint_exists_at_reference (b : ConfigurationBinding m G S)
    (wf : m.WellFormed) {s : S} {t : m.Time} (h : b.Matches s t)
    {q : m.Relationship} (active : b.graph.activeRelationship (b.configuration s) q)
    {refs : List (RelativeEndpoint m)}
    (ends : b.graph.endpointRefs (b.configuration s) q = some refs)
    {e : RelativeEndpoint m} (member : e ∈ refs) :
    m.individualExists (RelativeEndpoint.resolve (m := m) t e).1
      (RelativeEndpoint.resolve (m := m) t e).2 := by
  have decoded := b.graph.endpoint_roundtrip h.1 active
  rw [ends] at decoded
  have exactEnds : m.endpoints q t =
      some (refs.map (RelativeEndpoint.resolve (m := m) t)) := decoded.symm
  exact wf.endpointExistence q t _ ((h.1.relationships q).mp active)
    exactEnds _ (List.mem_map.mpr ⟨e,member,rfl⟩)

theorem same_configuration_preserves_identities (b : ConfigurationBinding m G S)
    {s u : S} {t v : m.Time} (hs : b.Matches s t) (hu : b.Matches u v)
    (eq : b.configuration s = b.configuration u) :
    (∀ i, m.individualExists i t ↔ m.individualExists i v) ∧
      (∀ q, m.relationshipExists q t ↔ m.relationshipExists q v) := by
  constructor
  · intro i
    rw [← hs.1.individuals i, ← hu.1.individuals i, eq]
  · intro q
    rw [← hs.1.relationships q, ← hu.1.relationships q, eq]

theorem attribute_exact (b : ConfigurationBinding m G S)
    {s : S} {t : m.Time} (h : b.Matches s t)
    (a : m.Attribute) {x : Sum m.Individual m.Relationship} (active : m.existsAt x t) :
    b.metadata.attrValue a s x = m.attrValue a x t :=
  h.2.attributes a x active

end ConfigurationBinding

end Holarchy
