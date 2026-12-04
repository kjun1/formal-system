import FormalSystem.Core.Structure

set_option warningAsError true

namespace Holarchy

/-- Edit of the projected Part-of relation, not an edit of a Relationship ID.
    Detach removes the pair from the projection (all supporting links must
    be handled by the concrete graph update). -/
inductive PartEdit (I : Type) where
  | attach : I → I → PartEdit I
  | detach : I → I → PartEdit I

namespace PartEdit

variable {I : Type}

def applyTo (edit : PartEdit I) (p : I → I → Prop) : I → I → Prop :=
  match edit with
  | .attach a b => AddEdge p a b
  | .detach a b => fun x y => p x y ∧ ¬ (x = a ∧ y = b)

def Safe (edit : PartEdit I) (p : I → I → Prop) : Prop :=
  match edit with
  | .attach a b => a ≠ b ∧ ¬ Relation.TransGen p b a
  | .detach _ _ => True

theorem preserves_acyclic (edit : PartEdit I) (p : I → I → Prop)
    (acyclic : ∀ x, ¬ Relation.TransGen p x x) (safe : edit.Safe p) :
    ∀ x, ¬ Relation.TransGen (edit.applyTo p) x x := by
  cases edit with
  | attach a b => exact (add_edge_acyclic_iff acyclic a b).mpr safe
  | detach a b =>
    exact edge_restriction_acyclic acyclic (fun _ _ h => h.1)

end PartEdit

namespace Model

def PartAcyclicAt (m : Model) (t : m.Time) : Prop :=
  ∀ i : m.Individual, ¬ Relation.TransGen (m.part t) i i

/-- A projected edit between strictly ordered slices of the same core model.
    This does not create/delete IDs or certify all endpoint/type constraints. -/
def PartEditAt (m : Model) (t u : m.Time) (edit : PartEdit m.Individual) : Prop :=
  m.le t u ∧ ¬ m.le u t ∧
    ∀ a b, m.part u a b ↔ edit.applyTo (m.part t) a b

theorem part_acyclic_of_valid (m : Model) (h : m.HolarchyValid) (t : m.Time) :
    m.PartAcyclicAt t :=
  (holarchy_strict_order m h t).1

theorem part_edit_at_preserves (m : Model) {t u : m.Time}
    {edit : PartEdit m.Individual}
    (before : m.PartAcyclicAt t) (safe : edit.Safe (m.part t))
    (step : m.PartEditAt t u edit) : m.PartAcyclicAt u := by
  intro i hp
  have h := edit.preserves_acyclic (m.part t) before safe
  exact h i (Relation.TransGen.mono (fun a b hab => (step.2.2 a b).mp hab) hp)

end Model
end Holarchy
