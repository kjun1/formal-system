# formal-system

A formal framework for recursive systems (holarchies), based on Individual and Relationship. Mathematical carriers and morphisms are not additional domain concepts.

## Build

Install Elan, then run `lake build`. The Lean version is pinned in `lean-toolchain`. GitHub Actions checks all imported modules on pull requests and main pushes. A failed proof or a placeholder is a build failure.

## Scope

- Core: temporal existence, identity, typed relationships and endpoint validity (A1–A3).
- Structure: positive transitive closure, scope, acyclicity (A4), nested extraction, internal relationships.
- Behavior: generic LTS, finite traces, reachability, invariant induction, observable trace projection, and a structure-dependent state carrier.
- Composition: fixed synchronization product, strong simulation and bisimulation, congruence, and label hiding.
- Dynamics: dependent configuration states, structural admissibility, state transfer, invariant preservation, dynamic simulation and cutover equivalence.
- Semantics: model/sentence satisfaction, specifications, satisfaction-preserving translation, assume–guarantee contracts, explicit realizability, and synchronized trace composition.
- Representation: partial decoding, lossless and observational reconstruction, transcoding, ordered event replay and delta history.
- Management: version identity and lineage, revisions and provenance, configuration projection, preserving migrations, and consistency repair.
- Design and intent: purpose associations, goal refinement, requirement sufficiency, capability and function, allocation, responsibility, authority, and typed traceability.
- Decision and control: relational observations, candidate-state beliefs, robust action selection and finite plans, feedback controllers, environment actions, and adaptation invariants.
- Assessment: partial measurements, judgments and evidence soundness, verification and formal validation, transitive dependency impact and conditional proof reuse. See the roadmap.

Raw models are separate from well-formed models and valid holarchies. Part-of points from part to whole; multiple parents are allowed. Only Part-of is required to be acyclic. Resolved historical references use the target time; Part-of is contemporaneous.

The previous finite Python checks are supporting evidence, not machine proofs of the Lean definitions. CI status is the authoritative record of compilation.

See [roadmap](docs/roadmap.md), [verification obligations](docs/verification.md), and [integration audit](docs/integration-audit.md).
