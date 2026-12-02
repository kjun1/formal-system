# Formalization roadmap

The framework separates domain concepts (Individual, Relationship) from mathematical carriers, model transformations, and representation. The intended progression is definition → proof obligation → Lean proof → CI → counterexample regression.

| Stage | Scope | Exit condition |
| --- | --- | --- |
| 1 | Core and Structure | Verified in PR #1, CI run 46887915594 |
| 2 | Behavioral Theory | LTS, finite traces, reachability, inductive invariants, external action projection |
| 3 | Compositional Theory | Synchronization, simulation, bisimulation, congruence and counterexamples |
| 4 | Dynamic Theory | Structure-indexed states, reconfiguration, state transfer, invariant preservation |
| 5 | Semantic Integration | Specifications, contracts, satisfaction, semantic preservation |
| 6 | Extensions | Representation, management, design, decision, execution, evaluation |

All stages are incremental. CI success proves the checked Lean declarations, not the general completeness or validity of the domain theory. No unresolved proof placeholder may pass CI.
