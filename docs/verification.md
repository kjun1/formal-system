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
