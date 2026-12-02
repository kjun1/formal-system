# Integration audit

## Baseline and method

Baseline: `fcd3c26c1aff194fdde2ab32678ad734d9bdff7c` (initial ten increments and roadmap closure). Every module explicitly imported by `FormalSystem.lean` at that commit was retrieved and inventoried. The figures below count physical source lines (excluding trailing empty lines) and explicit source-level declaration starts, not all kernel-generated constants, proof steps or distinct mathematical concepts. The root import file is excluded. They are not a completeness metric.

| Module | Lines | Explicit definitions/types | Explicit theorem/lemma declarations |
| --- | ---: | ---: | ---: |
| Core | 64 | 5 | 1 |
| Structure | 124 | 7 | 7 |
| StructuralFacts | 173 | 2 | 8 |
| Examples | 113 | 2 | 8 |
| Behavior | 121 | 9 | 10 |
| BehaviorExamples | 27 | 2 | 1 |
| Simulation | 122 | 4 | 9 |
| Composition | 108 | 4 | 7 |
| CompositionExamples | 143 | 8 | 6 |
| Dynamic | 178 | 6 | 9 |
| StructuralEdits | 62 | 5 | 3 |
| DynamicExamples | 106 | 9 | 6 |
| Specification | 157 | 11 | 11 |
| Contract | 162 | 10 | 12 |
| SyncContracts | 104 | 1 | 6 |
| SemanticExamples | 156 | 10 | 10 |
| Representation | 112 | 8 | 9 |
| Replay | 124 | 6 | 5 |
| RepresentationExamples | 67 | 4 | 9 |
| Versioning | 176 | 11 | 14 |
| Management | 167 | 14 | 12 |
| ManagementExamples | 150 | 6 | 13 |
| Intent | 208 | 18 | 12 |
| Design | 154 | 15 | 6 |
| DesignExamples | 110 | 8 | 8 |
| Decision | 177 | 18 | 14 |
| Control | 156 | 5 | 9 |
| ControlExamples | 141 | 9 | 11 |
| Assessment | 189 | 15 | 13 |
| VerificationDependency | 95 | 5 | 7 |
| AssessmentExamples | 192 | 10 | 16 |
| Total | 4138 | 247 | 272 |

The repository's existing verification table maps claimed properties to named declarations. A passing build proves the stated Lean propositions under their explicit hypotheses, not the correspondence of every mathematical carrier to a single Individual, every informal concept, or an empirical target.

## Findings and next obligations

| ID | Priority | Finding / acceptance condition | State |
| --- | --- | --- | --- |
| IA-01 | P0 | Inventory source modules, definitions, proofs, and tracked counterexamples; keep module coverage and kernel dependencies checked | Baseline inventory; CI guards added in this increment |
| IA-02 | P0 | Separate model axioms, profile constraints, theorem hypotheses, and Lean foundational dependencies; record actual kernel dependencies | Initial kernel allowlist check; semantic assumption matrix pending |
| IA-03 | P0 | Generic graph scope includes its root even when the root is absent in the temporal model. Provide explicit active-root scope and prove member existence | Active scope API and lemmas added; existing graph lemmas retained |
| IA-04a | P0 | Core has a temporal model, LTS has possible runs, and DynamicSystem has configuration indices; the relationship between these domains was implicit | TimedRun and partial StructureBinding added; concrete detachment witness |
| IA-04b | P0 | Bind all role carriers and Relationship IDs to a common Core model; preserve identity, time, endpoints, attributes and actual event occurrence | Open; partial binding does not cover this |
| IA-04c | P1 | Shared individuals must have one consistent state; product composition currently assumes independent carriers | Open; define shared-state composition and prove its laws |
| IA-05 | P1 | Determine independence, necessity and sufficiency of A1–A4 and their subconditions by witness models and countermodels | Open |
| IA-06 | P1 | Construct one integrated model connecting intent, structure, possible behavior, control, actual execution, measurement and versioned evidence | Partial temporal/dynamic witness; full example open |
| IA-07 | P1 | Inventory gaps relative to conceptual definitions: workflow/activity, event occurrence, resource constraints, interface direction, liveness, hierarchical control, complete categorical integration | Open |
| IA-08 | P2 | Freeze a coherent specification, theorem index and explicit assumption/profile boundaries after integration checks | Open |

## Decisions

- Keep Individual and Relationship as the only conceptual primitives. Generic mathematical carriers, time coordinates, actions, predicates and role records are not additional ontology primitives.
- Treat raw Core data, well-formedness, valid holarchy and conformance as separate predicates.
- Keep the generic graph scope predicate unchanged for existing proofs. Use activeScope when extracting a scope of an actually existing Individual.
- A timed run checks a supplied action/time sequence against a state view and a behavior; it does not infer real occurrence or identify the action with an Event Individual. Strictly ordered adjacent times are a restricted profile, not an additional Core law.
- StructureBinding currently binds only active Individual membership and projected Part-of pairs. Relationship identity, all kinds, temporal endpoints, and attributes are deliberately not claimed to be preserved by this binding.
- CI checks explicit root import coverage and collects transitive Lean foundational dependencies from project-module declarations. The initially accepted set is propext, Classical.choice and Quot.sound. This is separate from the domain assumptions represented as explicit parameters or predicates. Keep the existing lexical guard as a secondary check; it can flag innocent comments and is not itself a semantic audit.
- External Lean dependencies are permitted. Do not add them solely for breadth. Use existing library abstractions and proofs when they materially help (particularly mathematical structure and categorical integration), with pinned versions and the same CI acceptance conditions. No external dependency is required for the current bridge.

## Residual scope

The baseline has no general typed whole-system binding, proof of completeness or minimality, infinite-trace/liveness framework, full institution, category-theoretic universal-property library, or proof dependency extraction into the semantic dependency graph. The kernel dependency audit is not a semantic dependence analysis and does not establish empirical validity. Review the actual CI results for this increment before claiming verification.
