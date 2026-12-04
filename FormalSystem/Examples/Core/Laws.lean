import FormalSystem.Core.Laws

set_option warningAsError true

namespace Holarchy
namespace CoreLawExamples

open CoreLaw

-- Small common carriers; the time carrier is Nat, not assumed finite.
-- Each parameter changes one law while retaining the other conditions.
def order (omitted : CoreLaw) (t u : Nat) : Prop :=
  match omitted with
  | .timeReflexive => t < u
  | .timeAntisymmetric => True
  | .timeTransitive => t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 2)
  | _ => t ≤ u

def active (omitted : CoreLaw) (x : Sum Bool Bool) : Prop :=
  match x with
  | .inl _ => omitted ≠ .endpointExistence
  | .inr q => q = true ∨ omitted = .partEndpoints ∨ omitted = .acyclic

def arity (omitted : CoreLaw) (k : Bool) : Nat :=
  if k then
    if omitted = .positiveArity then 0 else 1
  else
    if omitted = .partArity then 1 else 2

def endpointData (omitted : CoreLaw) (q : Bool) (t : Nat) :
    Option (List (Bool × Nat)) :=
  if q then
    if omitted = .endpointDefined then none
    else if omitted = .positiveArity ∨ omitted = .endpointArity then some []
    else some [(false,t)]
  else
    if omitted = .partEndpoints then some [(false,t),(true,t+1)]
    else some [(true,t),(true,t)]

def witnessModel (omitted : CoreLaw) : Model where
  Individual := Bool
  Relationship := Bool
  Time := Nat
  Identifier := Sum Bool Bool
  Kind := Bool
  Classification := Unit
  Attribute := Unit
  Value := fun _ => Unit
  id := fun x => if omitted = .identity then .inl false else x
  le := order omitted
  existsAt := fun x _ => active omitted x
  kind := fun q => q
  arity := arity omitted
  partKind := false
  endpoints := endpointData omitted
  classified := fun _ _ _ => False
  attrValue := fun _ _ _ => none

-- A time-shifted Part-of endpoint violates its shape but does not create
-- a projected same-time Part-of edge.
theorem no_part_except_cycle (omitted : CoreLaw) (hn : omitted ≠ .acyclic)
    (t : Nat) (a b : Bool) : ¬ (witnessModel omitted).part t a b := by
  intro h
  obtain ⟨q,hq,hk,he⟩ := h
  change q = false at hk
  subst q
  change false = true ∨ omitted = .partEndpoints ∨ omitted = .acyclic at hq
  have ho : omitted = .partEndpoints := by simpa [hn] using hq
  subst omitted
  change some [(false,t),(true,t+1)] = some [(a,t),(b,t)] at he
  have ht : t + 1 = t := by
    have hh := congrArg (fun xs : List (Bool × Nat) => xs.map Prod.snd)
      (Option.some.inj he)
    simp at hh
  omega

theorem no_cycle_except_cycle (omitted : CoreLaw) (hn : omitted ≠ .acyclic)
    (t : Nat) {a b : Bool} (p : Relation.TransGen ((witnessModel omitted).part t) a b) : False := by
  induction p using Relation.TransGen.trans_induction_on with
  | base h => exact no_part_except_cycle omitted hn t _ _ h
  | ih _ _ ih _ => exact ih

private theorem order_antisymm (omitted : CoreLaw)
    (different : omitted ≠ .timeAntisymmetric) (t u : Nat)
    (h : order omitted t u) (k : order omitted u t) : t = u := by
  cases omitted <;> simp_all [order] <;> omega

theorem satisfies_other_laws (omitted : CoreLaw) :
    AllExcept (witnessModel omitted) omitted := by
  intro law different
  cases law with
  | identity =>
    intro x y h
    change (if omitted = .identity then (Sum.inl false : Sum Bool Bool) else x) =
      (if omitted = .identity then (Sum.inl false : Sum Bool Bool) else y) at h
    simpa [different] using h
  | timeReflexive =>
    intro t
    change order omitted t t
    cases omitted <;> simp_all [order]
  | timeAntisymmetric =>
    intro t u h k
    exact order_antisymm omitted different t u h k
  | timeTransitive =>
    intro t u v h k
    change order omitted t u at h
    change order omitted u v at k
    change order omitted t v
    cases omitted <;> simp_all [order] <;> omega
  | endpointDefined =>
    intro q t hq
    change active omitted (.inr q) at hq
    change ∃ es, endpointData omitted q t = some es
    cases q <;> cases omitted <;> simp_all [active,endpointData]
  | positiveArity =>
    intro k
    change 0 < arity omitted k
    cases k <;> cases omitted <;> simp_all [arity]
  | endpointArity =>
    intro q t es hq he
    change active omitted (.inr q) at hq
    change endpointData omitted q t = some es at he
    change es.length = arity omitted q
    cases q <;> cases omitted <;> simp_all [active,endpointData,arity] <;> subst es <;> rfl
  | endpointExistence =>
    intro _ _ _ _ _ e _
    change omitted ≠ .endpointExistence
    exact different
  | partArity =>
    change arity omitted false = 2
    simp [arity,different]
  | partEndpoints =>
    intro q t _ hk
    change q = false at hk
    subst q
    change ∃ a b, endpointData omitted false t = some [(a,t),(b,t)]
    exact ⟨true,true,by simp [endpointData,different]⟩
  | acyclic =>
    intro t i _ hp
    exact no_cycle_except_cycle omitted different t hp

theorem violates_selected_law (omitted : CoreLaw) :
    ¬ omitted.Holds (witnessModel omitted) := by
  cases omitted with
  | identity =>
    intro h
    have he : (Sum.inl false : Sum Bool Bool) = Sum.inl true :=
      h (.inl false) (.inl true) rfl
    cases he
  | timeReflexive =>
    intro h
    have he := h (0 : Nat)
    change (0 : Nat) < 0 at he
    omega
  | timeAntisymmetric =>
    intro h
    have he : (0 : Nat) = 1 := h (0 : Nat) (1 : Nat) trivial trivial
    omega
  | timeTransitive =>
    intro h
    have h01 : order .timeTransitive 0 1 := Or.inr (Or.inl ⟨rfl,rfl⟩)
    have h12 : order .timeTransitive 1 2 := Or.inr (Or.inr ⟨rfl,rfl⟩)
    have he := h (0 : Nat) (1 : Nat) (2 : Nat) h01 h12
    change order .timeTransitive 0 2 at he
    simp [order] at he
  | endpointDefined =>
    intro h
    obtain ⟨es,he⟩ := h true (0 : Nat) (Or.inl rfl)
    change none = some es at he
    cases he
  | positiveArity =>
    intro h
    have he := h true
    change 0 < (0 : Nat) at he
    omega
  | endpointArity =>
    intro h
    have he := h true (0 : Nat) [] (Or.inl rfl) rfl
    change (0 : Nat) = 1 at he
    omega
  | endpointExistence =>
    intro h
    have he := h true (0 : Nat) [(false,(0 : Nat))] (Or.inl rfl) rfl
      (false,(0 : Nat)) (by simp)
    change CoreLaw.endpointExistence ≠ CoreLaw.endpointExistence at he
    exact he rfl
  | partArity =>
    intro h
    change (1 : Nat) = 2 at h
    omega
  | partEndpoints =>
    intro h
    obtain ⟨a,b,he⟩ := h false (0 : Nat) (Or.inr (Or.inl rfl)) rfl
    change some [(false,(0 : Nat)),(true,1)] = some [(a,0),(b,0)] at he
    have hh := congrArg (fun xs : List (Bool × Nat) => xs.map Prod.snd)
      (Option.some.inj he)
    simp at hh
  | acyclic =>
    intro h
    have hex : (witnessModel .acyclic).individualExists true (0 : Nat) := by
      change CoreLaw.acyclic ≠ CoreLaw.endpointExistence
      decide
    have edge : (witnessModel .acyclic).part (0 : Nat) true true :=
      ⟨false,Or.inr (Or.inr rfl),rfl,rfl⟩
    exact h (0 : Nat) true hex (Relation.TransGen.single edge)

/-- For every law there is a raw model satisfying all the other laws and
    failing exactly the selected law. -/
theorem all_independent (law : CoreLaw) : law.Independent :=
  ⟨witnessModel law,satisfies_other_laws law,violates_selected_law law⟩

-- The cycle witness satisfies every WellFormed field but is not a valid
-- holarchy. In particular, ordinary endpoint validity does not imply
-- acyclicity of the Part-of projection.
theorem cycle_well_formed :
    (witnessModel .acyclic).WellFormed :=
  (wellFormed_iff _).mpr (satisfies_other_laws .acyclic)

theorem cycle_not_valid :
    ¬ (witnessModel .acyclic).HolarchyValid :=
  fun h => violates_selected_law .acyclic ((valid_iff _).mp h .acyclic)

end CoreLawExamples
end Holarchy
