import FormalSystem.Core.Structure
import Mathlib.Order.Defs.PartialOrder

set_option warningAsError true

namespace Holarchy

-- The current model supplies the order, rather than installing a
-- global order instance for an arbitrary mathematical carrier.
def Model.timePartialOrder (m : Model) (wf : m.WellFormed) :
    PartialOrder m.Time where
  le := m.le
  le_refl := wf.timeRefl
  le_trans := wf.timeTrans
  le_antisymm := wf.timeAntisymm

theorem Model.time_order_le (m : Model) (wf : m.WellFormed) (t u : m.Time) :
    @LE.le m.Time (m.timePartialOrder wf).toLE t u ↔ m.le t u :=
  Iff.rfl

-- Only active individuals are objects of the slice order. An absent
-- registry entry is not introduced by reflexivity.
def Model.ActiveIndividual (m : Model) (t : m.Time) :=
  { i : m.Individual // m.individualExists i t }

def Model.activePartOrder (m : Model) (hv : m.HolarchyValid) (t : m.Time) :
    PartialOrder (m.ActiveIndividual t) where
  le := fun a b => InScope (m.part t) b.val a.val
  le_refl := fun _ => Relation.ReflTransGen.refl
  le_trans := fun _ _ _ h k => scope_trans h k
  le_antisymm := by
    intro a b hab hba
    apply Subtype.ext
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with he | hp
    · exact he.symm
    · exact False.elim (hv.2 t a.val a.property (Relation.TransGen.trans_left hp hba))

theorem Model.active_part_le (m : Model) (hv : m.HolarchyValid) (t : m.Time)
    (a b : m.ActiveIndividual t) :
    letI := m.activePartOrder hv t
    a ≤ b ↔ m.activeScope t b.val a.val := by
  letI := m.activePartOrder hv t
  change InScope (m.part t) b.val a.val ↔
    m.individualExists b.val t ∧ InScope (m.part t) b.val a.val
  exact ⟨fun h => ⟨b.property,h⟩,fun h => h.2⟩

theorem Model.active_part_lt (m : Model) (hv : m.HolarchyValid) (t : m.Time)
    (a b : m.ActiveIndividual t) :
    letI := m.activePartOrder hv t
    a < b ↔ Relation.TransGen (m.part t) a.val b.val := by
  letI := m.activePartOrder hv t
  rw [lt_iff_le_not_le]
  change (InScope (m.part t) b.val a.val ∧
    ¬ InScope (m.part t) a.val b.val) ↔ Relation.TransGen (m.part t) a.val b.val
  constructor
  · intro h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h.1 with he | hp
    · exact False.elim (h.2 (Relation.reflTransGen_iff_eq_or_transGen.mpr (Or.inl he.symm)))
    · exact hp
  · intro hp
    refine ⟨hp.to_reflTransGen,?_⟩
    intro h
    exact hv.2 t a.val a.property (Relation.TransGen.trans_left hp h)

end Holarchy
