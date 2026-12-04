import FormalSystem.History.Tracked
import FormalSystem.Examples.System.Dynamic.Certified
import FormalSystem.Examples.Integration.Storage
import FormalSystem.System.Dynamic.Observation

set_option warningAsError true

namespace Holarchy
namespace TrackedHistoryExamples

open CertifiedFamily CertifiedSystem RecursiveExamples SemanticExamples
open DynamicCertifiedExamples (topology retainRoot)

def mixedFamily : CertifiedFamily Bool Bool Unit where
  component g := atomic (topology g) toggler readContract (profile_contract toggler_profile)
  initial g s := g = false ∧ s = false
  allowed g _ h := g = false ∧ h = true
  retention g h _ _ := retainRoot (topology g) (topology h)
  transfer _ _ _ s t := s = t
  publicTransfer _ _ _ s t := s = t
  transferSound := fun _ _ _ _ _ _ h => h

def start : DynamicState Bool mixedFamily.Inner := ⟨false,false⟩
def changed : DynamicState Bool mixedFamily.Inner := ⟨false,true⟩
def expanded : DynamicState Bool mixedFamily.Inner := ⟨true,true⟩

def kept : RootedStructure.Retention (topology false) (topology true) :=
  retainRoot (topology false) (topology true)

theorem mixed_run : RetainedRun mixedFamily start [.inl true,.inr ()] expanded
    ((RootedStructure.Retention.identity (topology false)).compose
      (kept.compose (RootedStructure.Retention.identity (topology true)))) := by
  have first : RetainedStep mixedFamily start (.inl true) changed
      (RootedStructure.Retention.identity (topology false)) :=
    RetainedStep.normal (F := mixedFamily) (g := false) (s := false) (t := true) ⟨rfl,rfl⟩
  have second : RetainedStep mixedFamily changed (.inr ()) expanded kept :=
    RetainedStep.reconfigure (F := mixedFamily) (g := false) (h := true) (r := ()) ⟨rfl,rfl⟩ rfl
  exact RetainedRun.cons first (RetainedRun.cons second (RetainedRun.nil expanded))

theorem mixed_trace :
    mixedFamily.concrete.toLTS.FiniteTrace [.inl true,.inr ()] :=
  ⟨start,expanded,⟨rfl,rfl⟩,mixed_run.run⟩

def views : mixedFamily.ViewFamily Bool :=
  fun _ => ⟨fun _ s => s,fun _ s => s,fun _ _ => rfl⟩

-- A normal action changes the retained root's observation, while
-- the subsequent cutover preserves it.
theorem root_retained_value_changed :
    ((RootedStructure.Retention.identity (topology false)).compose
      (kept.compose (RootedStructure.Retention.identity (topology true)))).vertex.relates
      (topology false).root (topology true).root ∧
    (views false).inner (topology false).root start.2 ≠
      (views true).inner (topology true).root expanded.2 := by
  constructor
  · exact ((RootedStructure.Retention.identity (topology false)).compose
      (kept.compose (RootedStructure.Retention.identity (topology true)))).root
  · change false ≠ true
    decide

-- Bind the two configuration slices into the existing Core storage
-- example. The larger registry can contain other active individuals
-- even when the current local scope is smaller.
open IntegratedStorage (Node core)

def encodeVertex : Option (Sum Unit Unit) → Node
  | none => .system
  | some (.inl _) => .storage
  | some (.inr _) => .controller

def decodeVertex : Node → Option (Sum Unit Unit)
  | .system => none
  | .storage => some (.inl ())
  | .controller => some (.inr ())
  | .writeEvent => none

theorem encodeVertex_injective : Function.Injective encodeVertex := by
  intro x y h
  have roundtrip : ∀ v, decodeVertex (encodeVertex v) = v := by
    intro v
    cases v with
    | none => rfl
    | some v =>
      cases v with
      | inl v => cases v; rfl
      | inr v => cases v; rfl
  exact (roundtrip x).symm.trans ((congrArg decodeVertex h).trans (roundtrip y))

def encodeEdge : Sum (Sum Empty Empty) Bool → Bool
  | .inl (.inl e) => nomatch e
  | .inl (.inr e) => nomatch e
  | .inr b => !b

theorem encodeEdge_injective : Function.Injective encodeEdge := by
  intro x y he
  cases x with
  | inl x => cases x with | inl e => exact Empty.elim e | inr e => exact Empty.elim e
  | inr x =>
    cases y with
    | inl y => cases y with | inl e => exact Empty.elim e | inr e => exact Empty.elim e
    | inr y =>
      cases x <;> cases y <;> simp_all [encodeEdge]

def identityAt : (g : Bool) → PartIdentityMap core (topology g).graph
  | false => ⟨fun _ => Node.system,Empty.elim⟩
  | true => ⟨encodeVertex,encodeEdge⟩

theorem identity_matches (g : Bool) (t : Nat) : (identityAt g).MatchesAt t := by
  cases g with
  | false =>
    constructor
    · intro x y _
      cases x
      cases y
      rfl
    · intro e _ _
      exact Empty.elim e
    · intro _
      trivial
    · intro e
      exact Empty.elim e
    · intro e
      exact Empty.elim e
    · intro e
      exact Empty.elim e
  | true =>
    constructor
    · exact encodeVertex_injective
    · exact encodeEdge_injective
    · intro _
      trivial
    · intro _
      trivial
    · intro _
      rfl
    · intro e
      change Sum (Sum Empty Empty) Bool at e
      cases e with
      | inl e => cases e with | inl e => exact Empty.elim e | inr e => exact Empty.elim e
      | inr b => cases b <;> rfl

def stateAt (t : Nat) : DynamicState Bool mixedFamily.Inner :=
  if t = 0 then start else if t = 1 then changed else expanded

def bindingAt (t : core.Time) :
    PartIdentityMap core (mixedFamily.component (stateAt t).1).topology.graph :=
  identityAt (stateAt t).1

-- The finite run can be recorded in the same temporal Core carrier.
theorem timed_mixed_run :
    TimedRun core mixedFamily.concrete.toLTS stateAt (0 : Nat)
      [(.inl true,(1 : Nat)),(.inr (),(2 : Nat))] (2 : Nat) := by
  refine TimedRun.cons ?_ ?_ ?_ (TimedRun.cons ?_ ?_ ?_ (TimedRun.nil _))
  · change (0 : Nat) ≤ 1
    decide
  · change ¬ (1 : Nat) ≤ 0
    decide
  · change mixedFamily.concrete.toLTS.step start (.inl true) changed
    exact ⟨false,false,true,rfl,rfl,rfl,rfl⟩
  · change (1 : Nat) ≤ 2
    decide
  · change ¬ (2 : Nat) ≤ 1
    decide
  · change mixedFamily.concrete.toLTS.step changed (.inr ()) expanded
    exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem cutover_identity_agreement :
    kept.IdentityAgrees (identityAt false) (identityAt true) := by
  constructor
  · intro v w h
    have hw : w = (topology true).root := h.2
    subst w
    rfl
  · intro e _ _
    exact Empty.elim e

theorem recorded_mixed :
    ∃ p, RecordedRetention core mixedFamily stateAt bindingAt (0 : Nat)
      [(.inl true,(1 : Nat)),(.inr (),(2 : Nat))] (2 : Nat) p := by
  have first : RetainedStep mixedFamily (stateAt 0) (.inl true) (stateAt 1)
      (RootedStructure.Retention.identity (topology false)) :=
    RetainedStep.normal (F := mixedFamily) (g := false) (s := false) (t := true) ⟨rfl,rfl⟩
  have second : RetainedStep mixedFamily (stateAt 1) (.inr ()) (stateAt 2) kept :=
    RetainedStep.reconfigure (F := mixedFamily) (g := false) (h := true) (r := ()) ⟨rfl,rfl⟩ rfl
  have agree1 : (RootedStructure.Retention.identity (topology false)).IdentityAgrees
      (bindingAt (0 : Nat)) (bindingAt (1 : Nat)) :=
    RootedStructure.Retention.identity_agrees _ (identityAt false)
  have agree2 : kept.IdentityAgrees (bindingAt (1 : Nat)) (bindingAt (2 : Nat)) := cutover_identity_agreement
  have tail := RecordedRetention.nil (m := core) (F := mixedFamily) (stateAt := stateAt)
    (binding := bindingAt) (2 : Nat) (identity_matches (stateAt 2).1 2)
  have h01 : core.le (0 : Nat) (1 : Nat) := by change (0 : Nat) ≤ 1; decide
  have h10 : ¬ core.le (1 : Nat) (0 : Nat) := by change ¬ (1 : Nat) ≤ 0; decide
  have h12 : core.le (1 : Nat) (2 : Nat) := by change (1 : Nat) ≤ 2; decide
  have h21 : ¬ core.le (2 : Nat) (1 : Nat) := by change ¬ (2 : Nat) ≤ 1; decide
  exact ⟨_,RecordedRetention.cons (m := core) (F := mixedFamily) (stateAt := stateAt) (binding := bindingAt) h01 h10 first agree1 (identity_matches (stateAt 0).1 0)
    (RecordedRetention.cons (m := core) (F := mixedFamily) (stateAt := stateAt) (binding := bindingAt) h12 h21 second agree2 (identity_matches (stateAt 1).1 1) tail)⟩

-- The same retained owner can have two recorded versions without
-- any parent link. Recording a conforming history does not invent
-- version lineage.
def endpointCatalog : VersionCatalog Bool core.Individual Bool
    (DynamicState Bool mixedFamily.Inner) core.Time where
  identifier := id
  owner := fun _ => Node.system
  content b := if b then expanded else start
  validTime b := if b then (2 : Nat) else (0 : Nat)
  recordedTime b := if b then (2 : Nat) else (0 : Nat)
  parent := fun _ _ => False

theorem endpoint_versions_match :
    mixedFamily.VersionMatches endpointCatalog (stateAt 0) (0 : Nat)
      (bindingAt (0 : Nat)) false ∧
    mixedFamily.VersionMatches endpointCatalog (stateAt 2) (2 : Nat)
      (bindingAt (2 : Nat)) true :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

theorem endpoint_catalog_well_formed : endpointCatalog.WellFormed :=
  ⟨fun _ _ h => h,fun _ _ h => False.elim h⟩

theorem no_endpoint_lineage {v w : Bool} (h : Relation.TransGen endpointCatalog.parent v w) :
    False := by
  induction h using Relation.TransGen.trans_induction_on with
  | base h => exact h
  | ih _ _ ih _ => exact ih

theorem endpoint_catalog_acyclic : endpointCatalog.LineageValid :=
  fun _ h => no_endpoint_lineage h

theorem retained_owner_distinct_versions_no_lineage :
    endpointCatalog.owner false = endpointCatalog.owner true ∧
    false ≠ true ∧ ¬ Relation.TransGen endpointCatalog.parent false true := by
  obtain ⟨p,h⟩ := recorded_mixed
  have nonempty : ([((.inl true : Sum Bool Unit),(1 : Nat)),
      (.inr (),(2 : Nat))] : List (Sum Bool Unit × core.Time)) ≠ [] := by
    intro e
    cases e
  exact ⟨recorded_versions_same_owner h endpointCatalog
      endpoint_versions_match.1 endpoint_versions_match.2,
    recorded_versions_distinct h IntegratedStorage.core_wellFormed nonempty
      endpointCatalog endpoint_versions_match.1 endpoint_versions_match.2,
    no_endpoint_lineage⟩

end TrackedHistoryExamples
end Holarchy
