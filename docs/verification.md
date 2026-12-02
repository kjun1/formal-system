# Verification obligations

| ID | Claim | Declaration / status |
| --- | --- | --- |
| VO-F01 | Well-typed core | Model, Model.WellFormed; CI required |
| VO-F02 | Core axioms satisfiable | example_valid; example_nonempty |
| T1 | Positive closure of acyclic part relation is strict partial order | holarchy_strict_order |
| T2 | Proper descendant scope is strictly included | proper_scope |
| T4 | Internal relationships remain internal to enclosing scope | internal_monotone |
| T11 | Adding part edge preserves acyclicity iff no self-edge or reverse path | add_edge_acyclic_iff |
| T16 | Scope downward closure | scope_downward |
| T17 | Recursive scope extraction | nested_scope (carrier/restricted relation) |
| VO-I02 | Active part endpoints exist | Model.part_exists |
| VO-I03 | Well-formed acyclic holarchy | Model.HolarchyValid; individual models must supply proof |
| VO-F03 | Boundary classification (exhaustive and disjoint) | Model.boundary_partition |
| CE-04 | Acyclic pieces may compose into a cycle | opposite_acyclic; example_valid; union_cycle |

A1–A3 constrain resolved models. A4 is required only for valid holarchies. Model assumptions appear as explicit predicates/hypotheses, not unconditional declarations. The core declarations passed PR #1, CI run 46887915594. New declarations require CI on the commit containing them.

## Behavioral Theory

| ID | Claim | Declaration |
| --- | --- | --- |
| VO-B01 | Sequential composition of runs | LTS.runs_append |
| VO-B02 | Initial states are reachable; reachability closed under steps | LTS.reachable_initial; LTS.reachable_step |
| VO-B03 | Inductive invariant preservation | LTS.run_preserves; LTS.invariant_induction |
| VO-B04 | Finite traces are prefix closed | LTS.trace_prefix |
| VO-B05 | Trace refinement is a preorder and preserves projection | LTS.trace_refines_refl; LTS.trace_refines_trans; LTS.external_trace_refines |
| CE-02 | Observed finite trace does not determine the possible behavior | observed_trace_does_not_determine_behavior |

Finite traces do not encode progress, branching or input readiness. DynamicState is the carrier only; structure-changing transitions and state transfer remain a later stage.

## Compositional Theory

| ID | Claim | Declaration |
| --- | --- | --- |
| T8 | Strong simulation implies finite trace inclusion | LTS.Simulation.trace_refines |
| VO-C08 | Simulation transports reachable state invariants with an explicit predicate preservation premise | LTS.Simulation.invariant_transfer |
| VO-C09 | Strong bisimilarity is an equivalence | LTS.Bisimilar.refl; symm; trans |
| VO-C10 | Simulation is preserved by a fixed synchronization product | LTS.simulation_sync; simulates_sync |
| T9 | Strong bisimilarity is a congruence for that product | LTS.bisimulation_sync; bisimilar_sync |
| VO-C11 | Common relabeling and hiding preserve strong bisimulation | LTS.bisimulation_relabel; bisimilar_hide |
| CE-06 | Finite trace equivalence does not imply strong bisimilarity | ChoiceExample.same_traces; not_bisimilar |

The product assumes independent state carriers and a common fixed synchronization predicate. Hiding relabels to Option.none; it does not delete transitions. Weak equivalence, divergence, input/output polarity, shared state, multi-party synchronization and dynamic configuration are not covered by these results. All new declarations require successful CI before acceptance.

## Dynamic Theory

| ID | Claim | Declaration |
| --- | --- | --- |
| VO-D01 | Normal steps preserve the configuration index | DynamicSystem.normal_preserves_structure |
| VO-D02 | Reconfiguration requires both a structural rule and a transfer relation | DynamicSystem.reconfig_iff |
| VO-D03 | Existence of a transfer result permits a reconfiguration | DynamicSystem.reconfig_enabled |
| T12 | Fiberwise invariant preservation under normal and reconfiguration steps | DynamicSystem.invariant_induction |
| VO-D04 | Explicit observation preservation for every allowed transfer | DynamicSystem.reconfig_preserves_observation |
| T13 | Local matching conditions yield strong simulation of dynamic systems | DynamicSystem.fiber_simulation; fiber_trace_refines |
| VO-D05 | Related cutover states preserve bisimulation and finite traces | LTS.bisimulation_at_states; cutover_trace_iff |
| VO-D06 | Guarded projected Part-of edits preserve acyclicity across temporal slices | PartEdit.preserves_acyclic; Model.part_edit_at_preserves |
| CE-08 | Static equivalence alone cannot justify a reset at runtime | StorageExample.static_equiv; reset_violates_invariant; cutover_not_equiv |
| VO-D07 | Nontrivial safe and unsafe migrations are reachable | StorageExample.safe_invariant; safe_migration_reachable; reset_migration_reachable |

Configuration types and fiber relations are parameters; reconfiguration rules are fixed at the meta-level. A reconfiguration may leave the configuration index unchanged. PartEdit changes only the projected binary Part-of relation, not relationship IDs or full typed endpoint records; Core validity and identity preservation must be checked independently. The example covers an atomic read-only storage cutover, not concurrent writes, in-flight requests, failure recovery, progress, or all contracts. No fairness or termination guarantee is inferred from finite traces. All new declarations require CI on the exact commit before acceptance.

## Semantic Integration

| ID | Claim | Declaration |
| --- | --- | --- |
| VO-S01 | Specification refinement is reflexive and transitive; sentence inclusion and union | Semantics.refines_refl; refines_trans; sentence_inclusion_refines; satisfies_union_iff |
| VO-S02 | Specification refinement preserves satisfiability upwards | Semantics.refinement_preserves_satisfiability_upwards |
| VO-S03 | Sentence translation preserves satisfaction and composes | SemanticTranslation.satisfaction_iff; compose; translate_compose_iff |
| VO-S04 | Refinement transfers under translation; existence of expansions is a separate condition | SemanticTranslation.translate_refinement; satisfiable_reduct; satisfiable_expand |
| VO-S05 | Trace specification and contract conformance transfer under refinement | LTS.trace_spec_of_refinement; trace_contract_of_refinement; trace_contract_of_simulation |
| VO-S06 | Sufficient assume–guarantee refinement preorder preserves conformance | Contract.Refines.refl; trans; admits; conforms |
| VO-S07 | Nonvacuous and uniform realizability imply an existential witness | Contract.nonvacuous_witness; uniform_implies_witness |
| T10 | Local contracts with explicit discharge imply a global contract | Contract.compose_sound; serial_sound |
| VO-S08 | Finite traces of the fixed synchronous product correspond exactly to aligned local traces | LTS.sync_runs_split; sync_runs_join; sync_trace_iff |
| VO-S09 | Contract composition for the actual synchronized LTS product | LTS.sync_contract |
| VO-S10 | Contract transport along a history map | Contract.conforms_pullback_iff |
| CE-11 | Conditional conformance does not imply applicability or realizability | SemanticExamples.vacuous_conformance |
| CE-12 | Circular assumptions do not establish a global guarantee | SemanticExamples.circular_assumptions_not_sufficient |
| CE-13 | An existential witness does not establish uniform policy realizability | SemanticExamples.witness_not_uniform |
| VO-S11 | Nontrivial translated specification and nonvacuous synchronized contract witnesses | SemanticExamples.translated_spec_satisfiable; synchronized_contract; synchronized_nonempty_trace; synchronized_nonvacuous |

The semantic layer operates on fixed typed model and sentence domains, not a fully formalized signature category or institution. A translation must supply satisfaction preservation; model expansion is an independent premise. Contracts are predicates on a chosen history domain. Finite action traces alone do not establish input receptiveness, liveness, absence of deadlock, or realizability of a causal policy. UniformRealizable is relative to a supplied nonempty environment domain, allowed policy space and outcome relation; it does not construct a controller. The synchronization theorem uses an alignment witness rather than an unjustified deterministic trace projection. General cyclic assume–guarantee reasoning and shared-state or dynamic contract composition remain open. New declarations require successful CI before acceptance.

## Representation Theory

| ID | Claim | Declaration |
| --- | --- | --- |
| T5 | Exact decoding implies injective encoding | Codec.lossless_injective |
| VO-R01 | Exact reconstruction implies observational preservation; observation agrees for collisions | Codec.lossless_preserves; collision_preserves_observation |
| VO-R02 | Exact codecs compose and include identity | Codec.compose_lossless; identity_lossless |
| VO-R03 | Transcoding retains the decoded model; canonicalization is idempotent | Codec.transcode_encoded; transcode_preserves_model; canonicalize_idempotent |
| VO-R04 | Exact reconstruction preserves satisfaction | Codec.satisfaction_preserved |
| VO-R05 | Replay composes over concatenated logs and successful state history has the expected length | Replay.final_append; states_length |
| VO-R06 | Sound event interpretation produces a model-level run | Replay.final_run |
| VO-R07 | Correct adjacent-state deltas reconstruct all states and give an exact finite-history codec | DeltaCodec.replay_reconstructs; history_lossless |
| CE-14 | Observational reconstruction need not be exact | RepresentationExamples.observed_not_lossless |
| CE-15 | Identical events require an interpretation to determine the result | RepresentationExamples.event_interpretation_matters |
| CE-16 | Initial/final states do not determine intermediate states | RepresentationExamples.endpoints_do_not_determine_history |
| VO-R08 | Guarded delta example reconstructs and rejects mismatched bases and reordering | RepresentationExamples.guarded_correct; guarded_history_lossless; wrong_base_rejected; ordered_deltas_reconstruct; reordered_deltas_rejected |

These are mathematical representations on fixed typed domains, not a persistence engine or a concrete wire format. Replay assumes an ordered finite sequence and a deterministic partial interpretation. Event identity, actual occurrence, effect-version metadata, environmental inputs, nondeterministic choices and timing must be supplied if required by the reconstruction target. A state-history codec does not by itself recover actual event histories or the full Behavior. All new declarations require successful CI before acceptance.

## Management Theory

| ID | Claim | Declaration |
| --- | --- | --- |
| VO-MG01 | Version identity and content equality are distinct; content equality is an equivalence | VersionCatalog.identifier_content; same_content_refl; same_content_symm; same_content_trans |
| VO-MG02 | Lineage preserves ownership under well-formedness; acyclic ancestry is asymmetric | VersionCatalog.lineage_preserves_owner; ancestor_asymmetric |
| VO-MG03 | Strict rank along edges is sufficient for acyclic lineage and provenance | path_rank_increases; ranked_acyclic; VersionCatalog.ranked_lineage; Provenance.ranked_derivation |
| VO-MG04 | Selected version content histories reconstruct via correct adjacent deltas | VersionCatalog.selected_history_roundtrip |
| VO-MG05 | Revision input/output compatibility and explicitly recorded lineage | RevisionLog.recorded_revision_matches; recorded_revision_has_lineage |
| VO-MG06 | Configuration changes imply state changes; configuration validity can be invariant | ConfigurationView.changed_implies_state_change; invariant_of_steps |
| T6 | Relational migrations compose while preserving a common observation | Migration.compose_preserves; identity_preserves |
| VO-MG07 | Totality requires explicit witnesses and compatible intermediate domains | Migration.compose_total_on; identity_total |
| VO-MG08 | Preserved observations preserve predicates; compatible model reducts preserve satisfaction | Migration.preserves_predicate; translated_satisfaction |
| VO-MG09 | Sound, stable repairs are idempotent; restoration requires existence | SyncPolicy.successful_repair_idempotent; repair_idempotent; restore_exists |
| VO-MG10 | Repair plus consistency-preserving ordinary actions preserves reachable consistency | SyncPolicy.consistency_invariant |
| VO-MG11 | Concrete branching/merging catalog, version-content replay, and idempotent repair | ManagementExamples.catalog_well_formed; catalog_lineage_valid; branch_and_merge; selected_contents_reconstruct; copy_idempotent |
| CE-17 | Content equality does not imply version identity | ManagementExamples.content_does_not_identify_version |
| CE-18 | A revision need not create a new version | ManagementExamples.revision_without_new_version |
| CE-19 | Shared event participation does not establish derivation | ManagementExamples.participation_not_derivation |
| CE-20 | Equal configuration does not imply equal state | ManagementExamples.same_configuration_different_state |
| CE-21 | Semantic preservation does not imply migration enabledness | ManagementExamples.preservation_not_executability |
| CE-22 | Consistency repair need not preserve both replicas' original data | ManagementExamples.consistency_not_both_states_preserved |

Version carriers and event carriers are distinct mathematical roles. They can be bound to the existing Individual and Event semantics; the generic catalog is not a replacement for Core. Parent edges are oriented from predecessor to successor and constrained to the same owner in this profile. Acyclicity is an explicit policy, and natural-number ranks are sufficient certificates, not a universal temporal assumption. Valid time and recorded time are independent metadata; no chronology of lineage is inferred from either. Revision association and provenance contributions require evidence supplied by a model; co-occurrence alone is insufficient. Replay reconstructs selected contents, not version IDs, event identities, or branch topology. Migration is relational and can be partial. Synchronization covers atomic deterministic partial repair, not distributed convergence, conflict-free merging, concurrent updates, or liveness. All new declarations require successful CI before acceptance.

## Design and Intent

| ID | Claim | Declaration |
| --- | --- | --- |
| VO-DI01 | Goal entailment under a fixed domain composes; sufficient achievable goals transfer witnesses | GoalLogic.entails_refl; entails_trans; achievable_upwards |
| VO-DI02 | AND/OR refinement and nested AND sufficiency | GoalLogic.and_refinement; or_refinement; and_refinement_nested |
| VO-DI03 | Requirement conformance equals individual contract conformance; sufficient requirements yield goal guarantee | Requirement.conforms_all_iff; goal_guaranteed; goal_contract |
| VO-DI04 | Possible capabilities transfer to weaker effects; functional contribution transfers realizability and nonvacuous fulfillment | CapabilityModel.can_weaken; FunctionSpec.realizable_goal; fulfilled_goal |
| VO-DI05 | Supported assignments imply coverage; coverage and discharge provide fulfilled witnesses | Allocation.supported_covered; covered_discharge |
| VO-DI06 | Responsibility feasibility needs a sufficient policy whose needed operations are authorized and executable | AuthorityModel.feasible_policy_admissible |
| VO-DI07 | Typed design links induce paths; coverage gives implementation and verification paths | DesignTrace.implementation_trace; covered_paths |
| VO-DI08 | Explicitly sufficient functional effects with evidence of implementation imply requirement conformance | DesignTrace.requirements_from_functions |
| VO-DI09 | Concrete end-to-end design from allocated effects through requirements to a nonvacuous goal contract | DesignExamples.design_covered; requirements_sufficient; design_conforms; design_goal_contract |
| CE-23 | Conformance to incomplete requirements need not realize the goal | DesignExamples.incomplete_requirements |
| CE-24 | Trace coverage does not imply conformance | DesignExamples.trace_coverage_not_conformance |
| CE-25 | Authorization and execution ability are independent | DesignExamples.authorization_independent |
| CE-26 | Allocation coverage does not imply capability | DesignExamples.allocation_not_capability |

Purpose associations and goal choices are supplied by the domain, not derived from logic. Role carriers denote definitions, individuals, or records and can be bound to Core; they are not new ontology primitives. Requirement conditions encode applicability; satisfying an implication does not imply an applicable execution. Goal refinements express sufficiency rather than necessary or exhaustive decompositions. Capability is existential and distinct from uniform realizability in Contract. The responsibility feasibility rule assumes a sound sufficient-policy predicate and a complete needed-operation description; individual operation enabledness does not guarantee joint or sequential execution. Design links record claims, not proof artifacts. Requirements-from-functions is a sufficient AND rule with explicit semantic evidence and allows multiple allocated subjects. General OR implementation allocation, architecture synthesis, temporal workflow, policy execution, resource constraints, and evidence lifecycle need further formalization. All new declarations require successful CI before acceptance.

## Decision and Control

| ID | Claim | Declaration |
| --- | --- | --- |
| VO-DC01 | Sound prediction and observation update retain the actual state | Belief.predict_sound; condition_sound; update_sound |
| VO-DC02 | Prediction/update are monotone; conditioning narrows the candidate set | Belief.predict_mono; condition_narrows; update_mono |
| VO-DC03 | Robust actions guarantee authorization, enabledness and safety at the actual state when belief is sound; nonempty narrowing preserves robustness | Belief.robust_action_actual; robust_action_narrows |
| VO-DC04 | Admissibility is separate from preference; greatest implies maximal; empty admissible set forces a sound partial decision to return none | ChoiceSpace.greatest_maximal; sound_selection; empty_decision_none |
| VO-DC05 | Robust finite open-loop plan has an execution and every execution reaches its goal | LTS.robust_plan_exists; robust_plan_all |
| VO-DC06 | Feedback update preserves belief soundness on reachable states with sound initialization | FeedbackController.step_sound; belief_invariant |
| VO-DC07 | Closed-loop safety requires control safety and environmental closure | FeedbackController.closed_loop_safe |
| VO-DC08 | Total observations permit environment steps independently of policy; robust chosen steps exist | FeedbackController.environment_step_available; chosen_step_available |
| VO-DC09 | One-step nonblocking under a sound belief and available control | FeedbackController.nonblocking |
| VO-DC10 | Permitted memory/policy-version adaptation is invariant under explicit closure | FeedbackController.adaptation_invariant |
| VO-DC11 | Projection to plant action labels strongly simulates the plant and refines its finite traces | FeedbackController.plant_simulation; plant_trace_refinement |
| CE-27 | Disabling all controllable actions does not ensure safety | ControlExamples.disabled_controls_not_safe |
| CE-28 | Observation need not identify the state | ControlExamples.ambiguous_observation |
| CE-29 | Vacuous safety of an empty belief does not imply robust action | ControlExamples.empty_belief_not_robust |
| CE-30 | Possible successful plan does not imply robust plan | ControlExamples.possible_not_robust_plan |
| VO-DC12 | Concrete safe, nonempty controller and rejection of unauthorized decision | ControlExamples.hold_safe; hold_initial; hold_can_step; no_authorized_decision |

Belief is a candidate-set predicate, not probabilistic confidence or fact. The feedback controller uses only its information state and observed action/observation labels; the actual state is used to define the plant semantics, not to select a control. The model assumes atomic rounds, observed action labels, a sound plant/observation abstraction and deterministic total memory update. Observation totality must be proved separately to avoid silently suppressing plant behavior. The safety proof requires environmental closure and all selected control choices to be safe; it does not synthesize a policy or ensure it is authorized unless separate action constraints are discharged. Nonblocking is one-step availability, not progress under fair scheduling. RobustPlan is finite open-loop termination in the modeled steps, not timed or contingent planning. Hierarchical control, resource budgets, probabilistic inference, causal model adequacy, general liveness and multi-agent adaptation are not covered. All new declarations require successful CI before acceptance.

## Assessment Theory

| ID | Claim | Declaration |
| --- | --- | --- |
| VO-AS01 | Missing measurements are unknown; pass and fail require measured values and criteria | Assessment.unknown_iff; pass_iff; fail_iff |
| VO-AS02 | Sound measurement interpretation justifies passing or failing a target property | Assessment.pass_sound; fail_sound |
| VO-AS03 | Warranted evidence entails truth only under an explicit soundness condition | EvidenceModel.warranted_truth |
| VO-AS04 | Verified obligations discharge applicable instances and have a witness only when applicable | VerificationObligation.discharge; verified_witness |
| VO-AS05 | Tests imply universal verification with full coverage or adequate abstraction and representative coverage | VerificationObligation.verified_tests; verified_of_covered_tests; verified_of_abstract_tests |
| VO-AS06 | Formal adequacy includes satisfiability; a model-level goal transfers to a target with sound context and goal reflection | Validation.goal_achievable; actual_goal |
| VO-AS07 | Transitive dependency impact propagates and is monotone in the change set | VerificationDependency.footprint_trans; affected_propagates; affected_mono |
| VO-AS08 | Absence of changes in a footprint is equivalent to agreement on that footprint | VerificationDependency.unaffected_iff_agrees |
| VO-AS09 | Reuse requires semantic locality, agreement, and new applicability for conditional claims | VerificationDependency.reuse_of_agreement; reuse_if_unaffected; reuse_discharge |
| VO-AS10 | Concrete sound measurement, covered abstract testing, sufficient design, indirect impact and safe reuse | AssessmentExamples.check_pass_sound; check_fail_sound; readings_distinguished; abstract_test_verification; adequate_design; indirect_impact; reuse_unrelated_change |
| CE-31 | Accepted applicable supporting evidence need not be true | AssessmentExamples.acceptance_not_truth |
| CE-32 | Passing a sample need not verify all models | AssessmentExamples.sample_not_verification |
| CE-33 | Model goal satisfaction need not imply target goal satisfaction | AssessmentExamples.model_goal_not_actual_goal |
| CE-34 | Unchanged recorded dependencies are insufficient for reuse if relevant dependencies are missing | AssessmentExamples.incomplete_dependency_not_safe; incomplete_dependency_not_local |

Observation, measurement, criteria, and truth are separate. Unknown denotes missing measurement in this profile, not failure or a complete epistemic logic. Evidence soundness is a supplied obligation, not inferred from acceptance or provenance. Verification is relative to stated assumptions and model semantics; formal adequacy cannot establish stakeholder intent or empirical model validity. The dependency graph points from dependent to prerequisite and includes the root in its footprint. The reuse theorem assumes a fixed graph and claim, complete semantic dependencies through LocalClaim, and equality on the footprint. Changing the graph, semantics, claims or proof assumptions must be modeled explicitly; absence of recorded links does not establish completeness. Affected denotes a candidate for review, not a proven failure. This is logical reuse of a proposition, not a Lean proof-cache implementation or an algorithm for extracting all proof dependencies. All new declarations require successful CI before acceptance.

## Integration audit: temporal and structural binding

| ID | Claim | Declaration |
| --- | --- | --- |
| VO-IA01 | Model-level scope excludes absent roots; its members exist under well-formedness; nested active scopes compose | Model.active_scope_member_exists; active_scope_trans; absent_root_not_active |
| VO-IA02 | Timed runs preserve temporal order and project to the existing LTS runs, finite traces and trace contracts | TimedRun.time_le; strict_time; to_run; initial_trace; contract_of_run |
| VO-IA03 | Matching structure projections inherit acyclicity; a normal step cannot change a matched active/Part-of slice | StructureBinding.matches_acyclic; normal_step_preserves_slice |
| VO-IA04 | Concrete valid temporal model, detachment, matching dynamic configuration, and recorded conforming run | IntegrationExamples.temporal_well_formed; temporal_valid; detach_at; binding_matches; observed_run; recorded_trace |
| CE-35 | Detachment need not destroy the Individual; a normal step cannot implement the recorded detachment with matching slices | IntegrationExamples.detached_child_still_exists; detach_requires_reconfiguration |

Strictly ordered timed runs are a restricted execution profile. The action/time sequence is supplied evidence; its conformance does not establish actual occurrence. StructureBinding matches active Individual membership and projected Part-of pairs only. Full graph/identity binding, semantic dependency completeness, and a cross-layer intent-to-assessment example remain open. CI also checks root import coverage and transitive foundational dependencies of project declarations.
