# Formalization roadmap

The framework separates domain concepts (Individual, Relationship) from mathematical carriers, model transformations, and representation. The intended progression is definition → proof obligation → Lean proof → CI → counterexample regression.

| Stage | Scope | Exit condition |
| --- | --- | --- |
| 1 | Core and Structure | Verified in PR #1, CI run 46887915594 |
| 2 | Behavioral Theory | Verified in PR #2, CI run 46888337114 |
| 3 | Compositional Theory | Verified in PR #3, CI run 46903347440 |
| 4 | Dynamic Theory | Verified in PR #4, CI run 46906604056 |
| 5 | Semantic Integration | Verified in PR #5, CI run 46912204437 |
| 6 | Extensions | Representation, management, design, decision, execution, evaluation |

All stages are incremental. CI success proves the checked Lean declarations, not the general completeness or validity of the domain theory. No unresolved proof placeholder may pass CI.

## Stage 6 increments

| Increment | Scope | Exit condition |
| --- | --- | --- |
| 6a | Representation | Exact and observational reconstruction; ordered replay and delta history |
| 6b | Management | Versions, identity, configuration, migration, synchronization |
| 6c | Design and intent | Goal, requirement, allocation, responsibility, traceability |
| 6d | Decision and control | Observation, feasible alternatives, policy, execution and adaptation |
| 6e | Assessment | Evidence, evaluation and verification dependencies |

These increments track scope, not estimated effort.
