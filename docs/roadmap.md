# Formalization roadmap

The framework separates domain concepts (Individual, Relationship) from mathematical carriers, model transformations, and representation. The intended progression is definition → proof obligation → Lean proof → CI → counterexample regression.

| Stage | Scope | Exit condition |
| --- | --- | --- |
| 1 | Core and Structure | Verified in PR #1, CI run 46887915594 |
| 2 | Behavioral Theory | Verified in PR #2, CI run 46888337114 |
| 3 | Compositional Theory | Verified in PR #3, CI run 46903347440 |
| 4 | Dynamic Theory | Verified in PR #4, CI run 46906604056 |
| 5 | Semantic Integration | Verified in PR #5, CI run 46912204437 |
| 6 | Extensions | Initial increments 6a–6e verified; see below |

All stages are incremental. CI success proves the checked Lean declarations, not the general completeness or validity of the domain theory. No unresolved proof placeholder may pass CI.

## Stage 6 increments

| Increment | Scope | Exit condition |
| --- | --- | --- |
| 6a | Representation | Verified in PR #6, CI run 46913016101 |
| 6b | Management | Verified in PR #7, CI run 46913913340 |
| 6c | Design and intent | Verified in PR #8, CI run 46914900026 |
| 6d | Decision and control | Verified in PR #9, CI run 46916022087 |
| 6e | Assessment | Verified in PR #10, CI run 46918900046 |

These increments track scope, not estimated effort.

The initial ten implementation increments are now verified and merged. This closes the first-pass roadmap, not the entire mathematical research program. The next phase is an integration audit: inventory assumptions and gaps, check module interfaces and proof dependencies, construct an end-to-end model, and distinguish verified fragments from unformalized concepts.

See [integration audit](integration-audit.md) for baseline inventory, priorities, and outstanding integration obligations.
