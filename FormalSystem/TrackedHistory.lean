import FormalSystem.RetentionComposition
import FormalSystem.BoundHistory

set_option warningAsError true

namespace Holarchy

namespace CertifiedFamily

variable {G A R : Type}

/-- Each actual modeled step carries the selected structural identity
    correspondence. Ordinary transitions preserve the configuration,
    but may change observations. -/
inductive RetainedStep (F : CertifiedFamily G A R) :
    (x : DynamicState G F.Inner) → Sum A R →
    (y : DynamicState G F.Inner) →
    RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology → Prop where
  | normal {g : G} {s t : F.Inner g} {a : A}
      (h : (F.component g).inner.step s a t) :
      RetainedStep F ⟨g,s⟩ (.inl a) ⟨g,t⟩
        (RootedStructure.Retention.identity (F.component g).topology)
  | reconfigure {g h : G} {s : F.Inner g} {t : F.Inner h} {r : R}
      (allowed : F.allowed g r h) (moved : F.transfer g h r s t) :
      RetainedStep F ⟨g,s⟩ (.inr r) ⟨h,t⟩ (F.retention g h r allowed)

namespace RetainedStep

variable {F : CertifiedFamily G A R}
variable {x y : DynamicState G F.Inner} {a : Sum A R}
variable {p : RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology}

theorem step (h : RetainedStep F x a y p) : F.concrete.toLTS.step x a y := by
  cases h with
  | normal h => exact ⟨_,_,_,rfl,rfl,h⟩
  | reconfigure allowed moved => exact ⟨allowed,moved⟩

theorem of_step (h : F.concrete.toLTS.step x a y) :
    ∃ p, RetainedStep F x a y p := by
  cases a with
  | inl a =>
    obtain ⟨g,s,t,hx,hy,hs⟩ := h
    subst x
    subst y
    exact ⟨_,RetainedStep.normal (F := F) hs⟩
  | inr r =>
    obtain ⟨g,s⟩ := x
    obtain ⟨k,t⟩ := y
    have allowed : F.allowed g r k := h.1
    have moved : F.transfer g k r s t := h.2
    exact ⟨_,RetainedStep.reconfigure (F := F) allowed moved⟩

end RetainedStep

/-- A finite LTS run augmented by a composite retention witness. This
    is modeled conformance, not evidence of external event occurrence. -/
inductive RetainedRun (F : CertifiedFamily G A R) :
    (x : DynamicState G F.Inner) → List (Sum A R) →
    (y : DynamicState G F.Inner) →
    RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology → Prop where
  | nil (x : DynamicState G F.Inner) :
      RetainedRun F x [] x (RootedStructure.Retention.identity (F.component x.1).topology)
  | cons {x y z : DynamicState G F.Inner} {a : Sum A R} {w : List (Sum A R)}
      {p : RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology}
      {q : RootedStructure.Retention (F.component y.1).topology (F.component z.1).topology}
      (first : RetainedStep F x a y p) (tail : RetainedRun F y w z q) :
      RetainedRun F x (a :: w) z (p.compose q)

namespace RetainedRun

variable {F : CertifiedFamily G A R}
variable {x y : DynamicState G F.Inner} {w : List (Sum A R)}
variable {p : RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology}

theorem run (h : RetainedRun F x w y p) : F.concrete.toLTS.Runs x w y := by
  induction h with
  | nil x => exact LTS.Runs.nil x
  | cons first _ ih => exact LTS.Runs.cons first.step ih

theorem of_run (h : F.concrete.toLTS.Runs x w y) :
    ∃ p, RetainedRun F x w y p := by
  induction h with
  | nil x => exact ⟨_,RetainedRun.nil x⟩
  | cons hs _ ih =>
    obtain ⟨p,hp⟩ := RetainedStep.of_step (F := F) hs
    obtain ⟨q,hq⟩ := ih
    exact ⟨p.compose q,RetainedRun.cons hp hq⟩

theorem exists_iff : (∃ p, RetainedRun F x w y p) ↔ F.concrete.toLTS.Runs x w y :=
  ⟨fun ⟨_,h⟩ => h.run,of_run⟩

theorem public_run (h : RetainedRun F x w y p) :
    F.public.toLTS.Runs (F.project x) w (F.project y) := by
  obtain ⟨z,hz,he⟩ := F.sound.match_run h.run (F.project x) rfl
  rw [← he] at hz
  exact hz

end RetainedRun

end CertifiedFamily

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

namespace RootedStructure.Retention

variable {m : Model} {X Y Z : RootedStructure}

def IdentityAgrees (p : Retention X Y)
    (before : PartIdentityMap m X.graph) (after : PartIdentityMap m Y.graph) : Prop :=
  (∀ v w, p.vertex.relates v w → before.individual v = after.individual w) ∧
  (∀ e f, p.edge.relates e f → before.relationship e = after.relationship f)

theorem identity_agrees (X : RootedStructure) (b : PartIdentityMap m X.graph) :
    (identity X).IdentityAgrees b b := by
  constructor
  · intro _ _ h
    exact congrArg b.individual h
  · intro _ _ h
    exact congrArg b.relationship h

theorem compose_identity_agreement (p : Retention X Y) (q : Retention Y Z)
    {before : PartIdentityMap m X.graph} {middle : PartIdentityMap m Y.graph}
    {after : PartIdentityMap m Z.graph}
    (hp : p.IdentityAgrees before middle) (hq : q.IdentityAgrees middle after) :
    (p.compose q).IdentityAgrees before after := by
  constructor
  · intro v w h
    obtain ⟨u,hu,hw⟩ := h
    exact (hp.1 v u hu).trans (hq.1 u w hw)
  · intro e f h
    obtain ⟨u,hu,hf⟩ := h
    exact (hp.2 e u hu).trans (hq.2 u f hf)

end RootedStructure.Retention

namespace CertifiedFamily

variable {G A R : Type}

/-- A finite timed retention witness over the same stateAt used by
    TimedRun. Identity maps depend on the recorded time, not merely
    the configuration index or value of the state. -/
inductive RecordedRetention (m : Model) (F : CertifiedFamily G A R)
    (stateAt : m.Time → DynamicState G F.Inner)
    (binding : (t : m.Time) → PartIdentityMap m (F.component (stateAt t).1).topology.graph) :
    (t : m.Time) → List (Sum A R × m.Time) → (u : m.Time) →
    RootedStructure.Retention (F.component (stateAt t).1).topology
      (F.component (stateAt u).1).topology → Prop where
  | nil (t : m.Time) (valid : (binding t).MatchesAt t) :
      RecordedRetention m F stateAt binding t [] t
        (RootedStructure.Retention.identity (F.component (stateAt t).1).topology)
  | cons {t u v : m.Time} {a : Sum A R} {entries : List (Sum A R × m.Time)}
      {p : RootedStructure.Retention (F.component (stateAt t).1).topology
        (F.component (stateAt u).1).topology}
      {q : RootedStructure.Retention (F.component (stateAt u).1).topology
        (F.component (stateAt v).1).topology}
      (le : m.le t u) (strict : ¬ m.le u t)
      (first : RetainedStep F (stateAt t) a (stateAt u) p)
      (agree : p.IdentityAgrees (binding t) (binding u))
      (valid : (binding t).MatchesAt t)
      (tail : RecordedRetention m F stateAt binding u entries v q) :
      RecordedRetention m F stateAt binding t ((a,u) :: entries) v (p.compose q)

namespace RecordedRetention

variable {m : Model} {F : CertifiedFamily G A R}
variable {stateAt : m.Time → DynamicState G F.Inner}
variable {binding : (t : m.Time) → PartIdentityMap m (F.component (stateAt t).1).topology.graph}
variable {t u : m.Time} {entries : List (Sum A R × m.Time)}
variable {p : RootedStructure.Retention (F.component (stateAt t).1).topology
  (F.component (stateAt u).1).topology}

theorem timed_run (h : RecordedRetention m F stateAt binding t entries u p) :
    TimedRun m F.concrete.toLTS stateAt t entries u := by
  induction h with
  | nil _ _ => exact TimedRun.nil _
  | cons le strict first _ _ _ ih => exact TimedRun.cons le strict first.step ih

theorem retained_run (h : RecordedRetention m F stateAt binding t entries u p) :
    RetainedRun F (stateAt t) (entries.map Prod.fst) (stateAt u) p := by
  induction h with
  | nil _ _ => exact RetainedRun.nil _
  | cons _ _ first _ _ _ ih => exact RetainedRun.cons first ih

theorem snapshot_matches (h : RecordedRetention m F stateAt binding t entries u p) :
    ∀ v, v ∈ t :: entries.map Prod.snd → (binding v).MatchesAt v := by
  induction h with
  | nil t valid =>
    intro v hv
    have he : v = t := by simpa using hv
    subst v
    exact valid
  | cons _ _ _ _ valid _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with he | ht
    · subst v
      exact valid
    · exact ih v ht

theorem endpoint_agreement (h : RecordedRetention m F stateAt binding t entries u p) :
    p.IdentityAgrees (binding t) (binding u) := by
  induction h with
  | nil t _ => exact RootedStructure.Retention.identity_agrees _ (binding t)
  | cons _ _ _ agree _ _ ih => exact RootedStructure.Retention.compose_identity_agreement _ _ agree ih

theorem root_identity (h : RecordedRetention m F stateAt binding t entries u p) :
    (binding t).individual (F.component (stateAt t).1).topology.root =
      (binding u).individual (F.component (stateAt u).1).topology.root :=
  h.endpoint_agreement.1 _ _ p.root

-- Combine with the existing event evidence without inferring occurrence
-- from the timed run itself.
theorem conforming_log (h : RecordedRetention m F stateAt binding t entries u p)
    {E : Type} (events : EventBinding m E (Sum A R)) (log : List (E × m.Time))
    (labels : events.actionEntries log = entries)
    (occurred : ∀ e ∈ log, events.occursAt e.1 e.2) :
    events.ConformingLog F.concrete.toLTS stateAt t log u :=
  ⟨occurred,by rw [labels]; exact h.timed_run⟩

-- A retained history and a full configuration/event history can be
-- certified together on the very same trajectory and timed entries.
-- The scope map alone supplies neither complete metadata nor occurrence.
theorem bound_history (h : RecordedRetention m F stateAt binding t entries u p)
    {K E : Type}
    (config : ConfigurationBinding m K (DynamicState G F.Inner))
    (events : EventBinding m E (Sum A R)) (log : List (E × m.Time))
    (valid : m.HolarchyValid) (eventWF : events.WellFormed)
    (initial : F.concrete.toLTS.initial (stateAt t))
    (labels : events.actionEntries log = entries)
    (occurred : ∀ e ∈ log, events.occursAt e.1 e.2)
    (snapshots : ∀ v, v ∈ t :: entries.map Prod.snd →
      config.Matches (stateAt v) v) :
    BoundHistory config events F.concrete.toLTS stateAt t log u :=
  ⟨valid,eventWF,h.conforming_log events log labels occurred,initial,
    by
      intro v hv
      rw [labels] at hv
      exact snapshots v hv⟩

end RecordedRetention

-- A version record describes one selected snapshot of the root. It
-- does not establish a new version, its lineage, or an occurrence.
def VersionMatches {m : Model} (F : CertifiedFamily G A R)
    {V K : Type}
    (catalog : VersionCatalog V m.Individual K (DynamicState G F.Inner) m.Time)
    (x : DynamicState G F.Inner) (t : m.Time)
    (binding : PartIdentityMap m (F.component x.1).topology.graph) (v : V) : Prop :=
  catalog.owner v = binding.individual (F.component x.1).topology.root ∧
    catalog.content v = x ∧ catalog.validTime v = t

theorem recorded_versions_same_owner {m : Model} {F : CertifiedFamily G A R}
    {stateAt : m.Time → DynamicState G F.Inner}
    {binding : (t : m.Time) → PartIdentityMap m (F.component (stateAt t).1).topology.graph}
    {t u : m.Time} {entries : List (Sum A R × m.Time)}
    {p : RootedStructure.Retention (F.component (stateAt t).1).topology
      (F.component (stateAt u).1).topology}
    (h : RecordedRetention m F stateAt binding t entries u p)
    {V K : Type}
    (catalog : VersionCatalog V m.Individual K (DynamicState G F.Inner) m.Time)
    {v w : V} (hv : F.VersionMatches catalog (stateAt t) t (binding t) v)
    (hw : F.VersionMatches catalog (stateAt u) u (binding u) w) :
    catalog.owner v = catalog.owner w :=
  hv.1.trans (h.root_identity.trans hw.1.symm)

-- Version identity is independent of continuous owner identity. Under
-- the explicit valid-time binding, nonempty strictly timed histories
-- cannot use the very same version at both endpoints.
theorem recorded_versions_distinct {m : Model} {F : CertifiedFamily G A R}
    {stateAt : m.Time → DynamicState G F.Inner}
    {binding : (t : m.Time) → PartIdentityMap m (F.component (stateAt t).1).topology.graph}
    {t u : m.Time} {entries : List (Sum A R × m.Time)}
    {p : RootedStructure.Retention (F.component (stateAt t).1).topology
      (F.component (stateAt u).1).topology}
    (h : RecordedRetention m F stateAt binding t entries u p)
    (wf : m.WellFormed) (nonempty : entries ≠ [])
    {V K : Type}
    (catalog : VersionCatalog V m.Individual K (DynamicState G F.Inner) m.Time)
    {v w : V} (hv : F.VersionMatches catalog (stateAt t) t (binding t) v)
    (hw : F.VersionMatches catalog (stateAt u) u (binding u) w) :
    v ≠ w := by
  intro eq
  have sameTime : t = u := hv.2.2.symm.trans
    ((congrArg catalog.validTime eq).trans hw.2.2)
  have strict := h.timed_run.strict_time wf nonempty
  apply strict.2
  rw [sameTime]
  exact wf.timeRefl u

end CertifiedFamily
end Holarchy
