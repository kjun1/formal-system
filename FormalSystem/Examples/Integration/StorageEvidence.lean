import FormalSystem.Examples.Integration.Storage
import FormalSystem.Representation.Replay
import FormalSystem.Verification.Dependency
import FormalSystem.History.Replay
import FormalSystem.Verification.Evidence

set_option warningAsError true

namespace Holarchy
namespace IntegratedStorage

def writeEvent : EventBinding core Unit Label where
  individual := fun _ => Node.writeEvent
  eventClass := ()
  action := fun _ => writeLabel
  occursAt := fun _ t => t = (1 : Nat)

theorem event_wellFormed : writeEvent.WellFormed := by
  intro _ _ _
  exact ⟨trivial,rfl⟩

def eventLog : List (Unit × core.Time) := [((),(1 : Nat))]

theorem recorded_run :
    writeEvent.ConformingLog closedLoop stateAt (0 : Nat) eventLog (1 : Nat) := by
  constructor
  · intro e he
    have eq : e = ((),(1 : Nat)) := by simpa [eventLog] using he
    subst e
    rfl
  · change TimedRun core closedLoop stateAt (0 : Nat)
      [(writeLabel,(1 : Nat))] (1 : Nat)
    refine TimedRun.cons ?_ ?_ ?_ ?_
    · change (0 : Nat) ≤ 1
      decide
    · change ¬ (1 : Nat) ≤ 0
      decide
    · change closedLoop.step start writeLabel finish
      exact start_write
    · exact TimedRun.nil (m := core) (b := closedLoop) (stateAt := stateAt) (1 : Nat)

theorem recorded_event_exists :
    core.individualExists Node.writeEvent (1 : Nat) ∧
      core.classified (.inl Node.writeEvent) () (1 : Nat) :=
  writeEvent.log_member_exists event_wellFormed recorded_run
    (e := ((),(1 : Nat))) (by simp [eventLog])

theorem recorded_trace : closedLoop.FiniteTrace [writeLabel] :=
  writeEvent.log_trace recorded_run start_initial

def traceGuarantee (w : List Label) : Prop :=
  ∀ ao ∈ w, ao.1 = Sum.inl () → goal ao.2

theorem step_label_goal {z y : ControlState} {ao : Label}
    (hs : closedLoop.step z ao y) (hw : ao.1 = Sum.inl ()) : goal ao.2 := by
  obtain ⟨a,o⟩ := ao
  change a = Sum.inl () at hw
  subst a
  exact write_observation_goal hs

theorem run_guarantee {z y : ControlState} {w : List Label}
    (hr : closedLoop.Runs z w y) : traceGuarantee w := by
  induction hr with
  | nil _ =>
    intro ao ha _
    simp at ha
  | cons hs _ ih =>
    intro ao ha hw
    rcases List.mem_cons.mp ha with he | ht
    · subst ao
      exact step_label_goal hs hw
    · exact ih ao ht hw

def contract : Contract (List Label) :=
  ⟨fun _ => True,traceGuarantee⟩

theorem trace_conforms : contract.Conforms closedLoop.FiniteTrace := by
  intro w hw _
  obtain ⟨_,_,_,hr⟩ := hw
  exact run_guarantee hr

theorem recorded_guarantee : traceGuarantee [writeLabel] :=
  writeEvent.log_guarantee recorded_run start_initial contract trace_conforms trivial

def checker : Assessment StoreState StoreState Bool where
  observation := observation
  measure := fun s => some (s.1 && s.2)
  accepts := fun b => b

theorem checker_sound : checker.PassSound goal := by
  intro s o v ho hm hv
  change s = o at ho
  subst o
  change some (s.1 && s.2) = some v at hm
  change v = true at hv
  have eq := (Option.some.inj hm).trans hv
  cases s with
  | mk a b =>
    cases a <;> cases b <;> simp_all [goal,integrity]

theorem write_measurement_passes : checker.evaluate writeLabel.2 = .passed := rfl

theorem measured_goal : goal finish.actual :=
  checker.pass_sound checker_sound
    (s := finish.actual) (o := writeLabel.2) rfl write_measurement_passes

-- Versions are snapshots of the same managed Individual at distinct times.
def catalog : VersionCatalog Bool Node Bool StoreState Nat where
  identifier := fun v => v
  owner := fun _ => .storage
  content := fun v => contentAt (if v then 1 else 0)
  validTime := fun v => if v then 1 else 0
  recordedTime := fun v => if v then 1 else 0
  parent := fun v w => v = false ∧ w = true

theorem catalog_wellFormed : catalog.WellFormed :=
  ⟨fun _ _ h => h,fun _ _ _ => rfl⟩

theorem catalog_lineage : catalog.LineageValid := by
  apply catalog.ranked_lineage (fun v => if v then 1 else 0)
  intro v w h
  change v = false ∧ w = true at h
  obtain ⟨rfl,rfl⟩ := h
  decide

theorem version_matches_state (v : Bool) :
    catalog.content v = (stateAt (catalog.validTime v)).actual :=
  (actual_matches_content (catalog.validTime v)).symm

def revision : RevisionLog Unit Bool Node StoreState where
  target := fun _ => .storage
  before := fun _ => start.actual
  after := fun _ => finish.actual
  input := fun _ v => v = false
  produced := fun _ v => v = true

theorem revision_compatible : revision.Compatible catalog := by
  constructor
  · intro e v hv
    change v = false at hv
    subst v
    exact ⟨rfl,rfl⟩
  · intro e v hv
    change v = true at hv
    subst v
    exact ⟨rfl,rfl⟩

theorem revision_recorded : revision.RecordedLineage catalog :=
  fun _ _ _ hi ho => ⟨hi,ho⟩

theorem revision_lineage : Relation.TransGen catalog.parent false true ∧ false ≠ true :=
  revision.recorded_revision_has_lineage catalog revision_recorded catalog_lineage
    (e := ()) (v := false) (w := true) rfl rfl

def delta : DeltaCodec StoreState (StoreState × StoreState) where
  diff := fun s t => (s,t)
  applyDelta := fun s d => if s = d.1 then some d.2 else none

theorem delta_correct : delta.Correct := by
  intro s t
  simp [delta]

theorem reconstructed_contents :
    delta.historyCodec.decode (delta.historyCodec.encode (catalog.selectedHistory false [true])) =
      some (cold,[hot]) :=
  catalog.selected_history_roundtrip delta delta_correct false [true]

-- Evidence is bound to the exact assessed version, not just its owner
-- or the name of the claim.
def evidence : EvidenceModel Bool Unit Bool where
  accepted := fun v => checker.evaluate (catalog.content v) = .passed
  applicable := fun record v => record = v
  supports := fun _ _ => True
  truth := fun _ v => goal (catalog.content v)

theorem evidence_sound : evidence.Sound := by
  intro record _ v ha happ _
  change record = v at happ
  subst v
  exact checker.pass_sound checker_sound rfl ha

theorem new_version_warranted : evidence.Warranted () true :=
  ⟨true,rfl,rfl,trivial⟩

theorem old_version_not_warranted : ¬ evidence.Warranted () false := by
  intro h
  obtain ⟨v,ha,he,_⟩ := h
  change v = false at he
  subst v
  change Verdict.failed = Verdict.passed at ha
  cases ha

theorem new_version_goal : goal (catalog.content true) :=
  evidence.warranted_truth evidence_sound new_version_warranted

-- All statements concern the concrete modeled execution, not an external
-- physical system. They share the same state, Individual and version.
theorem integrated_witness :
    core.HolarchyValid ∧
    graph.Matches () (1 : Nat) ∧
    metadata.Matches finish.actual (1 : Nat) ∧
    writeEvent.ConformingLog closedLoop stateAt (0 : Nat) eventLog (1 : Nat) ∧
    (Contract.mk (intent.domain ()) (intent.goal () ())).Nonvacuous completed ∧
    storedAt (1 : Nat) ∧
    checker.evaluate writeLabel.2 = .passed ∧
    catalog.LineageValid ∧
    evidence.Warranted () true ∧ ¬ evidence.Warranted () false :=
  ⟨core_valid,graph_matches 1,metadata_matches 1,recorded_run,goal_contract,
    completed_core_goal,write_measurement_passes,catalog_lineage,
    new_version_warranted,old_version_not_warranted⟩

end IntegratedStorage
end Holarchy
