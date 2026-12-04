import FormalSystem.System.Dynamic.Model
import FormalSystem.Core.Binding

set_option warningAsError true

namespace Holarchy

namespace StructureBinding

variable {m : Model} {G A R : Type} {Local : G → Type}

-- Normal steps cannot change the matched active-individual or Part-of
-- projection. Other Relationship kinds are outside this view.
theorem normal_step_preserves_slice (binding : StructureBinding m G)
    (d : DynamicSystem G Local A R)
    {t u : m.Time} {x y : DynamicState G Local} {a : A}
    (hx : binding.Matches x.1 t) (hy : binding.Matches y.1 u)
    (hs : d.toLTS.step x (.inl a) y) :
    (∀ i, m.individualExists i t ↔ m.individualExists i u) ∧
      (∀ p q, m.part t p q ↔ m.part u p q) := by
  have he : x.1 = y.1 := d.normal_preserves_structure hs
  constructor
  · intro i
    rw [← hx.1 i, ← hy.1 i, he]
  · intro p q
    rw [← hx.2 p q, ← hy.2 p q, he]

end StructureBinding

namespace GraphBinding

variable {m : Model} {G A R : Type} {Local : G → Type}

-- A fixed configuration preserves active identities and relative
-- endpoint references, while the time anchor itself may advance.
theorem normal_preserves_graph (b : GraphBinding m G)
    (d : DynamicSystem G Local A R)
    {t u : m.Time} {x y : DynamicState G Local} {a : A}
    (hx : b.Matches x.1 t) (hy : b.Matches y.1 u)
    (hs : d.toLTS.step x (.inl a) y) :
    (∀ i, m.individualExists i t ↔ m.individualExists i u) ∧
    (∀ q, m.relationshipExists q t ↔ m.relationshipExists q u) ∧
    (∀ q, m.relationshipExists q t →
      RelativeEndpoint.encode (m := m) t (m.endpoints q t) =
        RelativeEndpoint.encode (m := m) u (m.endpoints q u)) := by
  have hg : x.1 = y.1 := d.normal_preserves_structure hs
  constructor
  · intro i
    rw [← hx.individuals i, ← hy.individuals i, hg]
  · constructor
    · intro q
      rw [← hx.relationships q, ← hy.relationships q, hg]
    · intro q hq
      have hqx := (hx.relationships q).mpr hq
      have hqy : b.activeRelationship y.1 q := by
        rw [← hg]
        exact hqx
      exact (hx.endpoints q hqx).symm.trans
        ((congrArg (fun g => b.endpointRefs g q) hg).trans (hy.endpoints q hqy))

end GraphBinding
end Holarchy
