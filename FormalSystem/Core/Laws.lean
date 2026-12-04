import FormalSystem.Core.Structure

set_option warningAsError true

namespace Holarchy

/-- Independently addressable conditions of the current Core profile.
    They are predicates on raw models, not new foundational axioms. -/
inductive CoreLaw where
  | identity
  | timeReflexive
  | timeAntisymmetric
  | timeTransitive
  | endpointDefined
  | positiveArity
  | endpointArity
  | endpointExistence
  | partArity
  | partEndpoints
  | acyclic
  deriving DecidableEq, Repr

namespace CoreLaw

def Holds (law : CoreLaw) (m : Model) : Prop :=
  match law with
  | .identity => ∀ x y, m.id x = m.id y → x = y
  | .timeReflexive => ∀ t, m.le t t
  | .timeAntisymmetric => ∀ t u, m.le t u → m.le u t → t = u
  | .timeTransitive => ∀ t u v, m.le t u → m.le u v → m.le t v
  | .endpointDefined => ∀ q t, m.relationshipExists q t →
      ∃ es, m.endpoints q t = some es
  | .positiveArity => ∀ k, 0 < m.arity k
  | .endpointArity => ∀ q t es, m.relationshipExists q t →
      m.endpoints q t = some es → es.length = m.arity (m.kind q)
  | .endpointExistence => ∀ q t es, m.relationshipExists q t →
      m.endpoints q t = some es → ∀ e ∈ es, m.individualExists e.1 e.2
  | .partArity => m.arity m.partKind = 2
  | .partEndpoints => ∀ q t, m.relationshipExists q t → m.kind q = m.partKind →
      ∃ a b, m.endpoints q t = some [(a,t),(b,t)]
  | .acyclic => ∀ t i, m.individualExists i t → ¬ Relation.TransGen (m.part t) i i

def AllExcept (m : Model) (excluded : CoreLaw) : Prop :=
  ∀ law, excluded ≠ law → law.Holds m

def All (m : Model) : Prop :=
  ∀ law : CoreLaw, law.Holds m

/-- Independence is relative to the exact family of conditions above and
    the domain of all raw Core models, without extra inhabitedness rules. -/
def Independent (law : CoreLaw) : Prop :=
  ∃ m : Model, AllExcept m law ∧ ¬ law.Holds m

theorem wellFormed_iff (m : Model) :
    m.WellFormed ↔ AllExcept m .acyclic := by
  constructor
  · intro wf law hn
    cases law with
    | identity => exact wf.idInjective
    | timeReflexive => exact wf.timeRefl
    | timeAntisymmetric => exact wf.timeAntisymm
    | timeTransitive => exact wf.timeTrans
    | endpointDefined => exact wf.endpointDefined
    | positiveArity => exact wf.positiveArity
    | endpointArity => exact wf.endpointArity
    | endpointExistence => exact wf.endpointExistence
    | partArity => exact wf.partArity
    | partEndpoints => exact wf.partEndpoints
    | acyclic => exact False.elim (hn rfl)
  · intro h
    exact {
      idInjective := h .identity (by decide)
      timeRefl := h .timeReflexive (by decide)
      timeAntisymm := h .timeAntisymmetric (by decide)
      timeTrans := h .timeTransitive (by decide)
      endpointDefined := h .endpointDefined (by decide)
      positiveArity := h .positiveArity (by decide)
      endpointArity := h .endpointArity (by decide)
      endpointExistence := h .endpointExistence (by decide)
      partArity := h .partArity (by decide)
      partEndpoints := h .partEndpoints (by decide)
    }

theorem valid_iff (m : Model) : m.HolarchyValid ↔ All m := by
  constructor
  · intro hv law
    by_cases h : law = .acyclic
    · subst law
      exact hv.2
    · exact (wellFormed_iff m).mp hv.1 law (Ne.symm h)
  · intro h
    exact ⟨(wellFormed_iff m).mpr (fun law _ => h law), h .acyclic⟩

theorem acyclic_iff_global (m : Model) (wf : m.WellFormed) :
    CoreLaw.acyclic.Holds m ↔ ∀ t i, ¬ Relation.TransGen (m.part t) i i := by
  constructor
  · intro h t i hp
    exact h t i (m.path_endpoints wf t hp).1 hp
  · intro h t i _
    exact h t i

-- With an active instance, the arity of Part-of follows from its
-- endpoint shape and the general endpoint-arity condition.
theorem partArity_of_active (m : Model)
    (shape : CoreLaw.partEndpoints.Holds m)
    (arity : CoreLaw.endpointArity.Holds m)
    (active : ∃ q t, m.relationshipExists q t ∧ m.kind q = m.partKind) :
    CoreLaw.partArity.Holds m := by
  obtain ⟨q,t,hq,hk⟩ := active
  obtain ⟨a,b,he⟩ := shape q t hq hk
  have len := arity q t [(a,t),(b,t)] hq he
  rw [hk] at len
  exact len.symm

-- If every active relationship is a Part-of instance, its shape
-- condition also supplies the endpoint-definedness witness.
theorem defined_of_only_parts (m : Model)
    (shape : CoreLaw.partEndpoints.Holds m)
    (onlyParts : ∀ q t, m.relationshipExists q t → m.kind q = m.partKind) :
    CoreLaw.endpointDefined.Holds m := by
  intro q t hq
  obtain ⟨a,b,he⟩ := shape q t hq (onlyParts q t hq)
  exact ⟨[(a,t),(b,t)],he⟩

-- With inhabited kinds and nonempty endpoint lists, positive arity
-- follows from the endpoint-arity condition.
theorem positive_of_nonempty_instances (m : Model)
    (arity : CoreLaw.endpointArity.Holds m)
    (instances : ∀ k, ∃ q t es, m.relationshipExists q t ∧
      m.kind q = k ∧ m.endpoints q t = some es ∧ es ≠ []) :
    CoreLaw.positiveArity.Holds m := by
  intro k
  obtain ⟨q,t,es,hq,hk,he,hn⟩ := instances k
  have len := arity q t es hq he
  rw [hk] at len
  change 0 < m.arity k
  rw [← len]
  cases es with
  | nil => exact False.elim (hn rfl)
  | cons _ _ => simp

end CoreLaw
end Holarchy
