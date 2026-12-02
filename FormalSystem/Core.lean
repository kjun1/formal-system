import Lean

set_option warningAsError true

namespace Holarchy

/- Mathematical carriers represent distinct conceptual sorts. -/
structure Model where
  Individual : Type
  Relationship : Type
  Time : Type
  Identifier : Type
  Kind : Type
  Classification : Type
  Attribute : Type
  Value : Attribute → Type
  id : Sum Individual Relationship → Identifier
  le : Time → Time → Prop
  existsAt : Sum Individual Relationship → Time → Prop
  kind : Relationship → Kind
  arity : Kind → Nat
  partKind : Kind
  endpoints : Relationship → Time → Option (List (Individual × Time))
  classified : Sum Individual Relationship → Classification → Time → Prop
  attrValue : (a : Attribute) → Sum Individual Relationship → Time → Option (Value a)

namespace Model

def individualExists (m : Model) (i : m.Individual) (t : m.Time) : Prop :=
  m.existsAt (.inl i) t

def relationshipExists (m : Model) (q : m.Relationship) (t : m.Time) : Prop :=
  m.existsAt (.inr q) t

structure WellFormed (m : Model) : Prop where
  idInjective : ∀ x y, m.id x = m.id y → x = y
  timeRefl : ∀ t, m.le t t
  timeAntisymm : ∀ t u, m.le t u → m.le u t → t = u
  timeTrans : ∀ t u v, m.le t u → m.le u v → m.le t v
  endpointDefined : ∀ q t, m.relationshipExists q t →
    ∃ es, m.endpoints q t = some es
  positiveArity : ∀ k, 0 < m.arity k
  endpointArity : ∀ q t es, m.relationshipExists q t →
    m.endpoints q t = some es → es.length = m.arity (m.kind q)
  endpointExistence : ∀ q t es, m.relationshipExists q t →
    m.endpoints q t = some es → ∀ e ∈ es, m.individualExists e.1 e.2
  partArity : m.arity m.partKind = 2
  partEndpoints : ∀ q t, m.relationshipExists q t → m.kind q = m.partKind →
    ∃ a b, m.endpoints q t = some [(a,t),(b,t)]

def part (m : Model) (t : m.Time) (a b : m.Individual) : Prop :=
  ∃ q, m.relationshipExists q t ∧ m.kind q = m.partKind ∧
    m.endpoints q t = some [(a,t),(b,t)]

theorem part_exists (m : Model) (wf : m.WellFormed) (t : m.Time)
    {a b : m.Individual} (h : m.part t a b) :
    m.individualExists a t ∧ m.individualExists b t := by
  obtain ⟨q, active, _, ends⟩ := h
  constructor
  · exact wf.endpointExistence q t [(a,t),(b,t)] active ends (a,t) (by simp)
  · exact wf.endpointExistence q t [(a,t),(b,t)] active ends (b,t) (by simp)

end Model
end Holarchy
