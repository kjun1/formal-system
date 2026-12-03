import FormalSystem.History.Timed
import FormalSystem.System.Management
import Mathlib.Logic.Relation
import Mathlib.Order.Defs.PartialOrder

set_option warningAsError true

namespace Holarchy

-- The existing positive closure and mathlib's standard closure describe
-- the same relation. Keep the domain-facing API while reusing library laws.
theorem path_iff_transGen {X : Type} {r : X → X → Prop} {a b : X} :
    Path r a b ↔ Relation.TransGen r a b := by
  constructor
  · intro h
    induction h with
    | edge h => exact Relation.TransGen.single h
    | join _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | single h => exact Path.edge h
    | tail _ hstep ih => exact Path.join ih (Path.edge hstep)

theorem path_eq_transGen {X : Type} (r : X → X → Prop) :
    Path r = Relation.TransGen r :=
  funext fun _ => funext fun _ => propext path_iff_transGen

theorem scope_iff_reflTransGen {X : Type} {r : X → X → Prop} {a b : X} :
    InScope r b a ↔ Relation.ReflTransGen r a b := by
  rw [Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (path_iff_transGen.mp h)
  · intro h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (path_iff_transGen.mpr h)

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
  le_refl := fun _ => Or.inl rfl
  le_trans := fun _ _ _ h k => scope_trans h k
  le_antisymm := by
    intro a b hab hba
    apply Subtype.ext
    rcases hab with he | hp
    · exact he
    · rcases hba with he | hq
      · exact he.symm
      · exact False.elim (hv.2 t a.val a.property (Path.join hp hq))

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
    a < b ↔ Path (m.part t) a.val b.val := by
  letI := m.activePartOrder hv t
  rw [lt_iff_le_not_le]
  change (InScope (m.part t) b.val a.val ∧
    ¬ InScope (m.part t) a.val b.val) ↔ Path (m.part t) a.val b.val
  constructor
  · intro h
    rcases h.1 with he | hp
    · exact False.elim (h.2 (Or.inl he.symm))
    · exact hp
  · intro hp
    refine ⟨Or.inr hp,?_⟩
    intro h
    rcases h with he | hq
    · exact hv.2 t a.val a.property (by simpa only [he] using hp)
    · exact hv.2 t a.val a.property (Path.join hp hq)

namespace Migration

variable {S T U V : Type}

theorem compose_relation (m : Migration S T) (n : Migration T U) :
    (m.compose n).relates = Relation.Comp m.relates n.relates :=
  rfl

theorem compose_assoc_relation (m : Migration S T) (n : Migration T U)
    (p : Migration U V) :
    ((m.compose n).compose p).relates = (m.compose (n.compose p)).relates :=
  Relation.comp_assoc

end Migration
end Holarchy
