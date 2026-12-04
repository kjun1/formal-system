# formal-system

A Lean formalization of recursive systems (holarchies). Individual and Relationship are the conceptual primitives. Mathematical carriers, state spaces, and semantic roles are distinct from those primitives.

## Entry points

Import the module that owns the definitions and laws you need, for example:

```lean
import FormalSystem.Core.Model
import FormalSystem.Behavior.LTS
import FormalSystem.Semantics.Contract
```

Import `FormalSystem` for the complete library, including checked examples and integration witnesses. Its imports are grouped by source responsibility, not by a linear dependency hierarchy.

## Source layout

All library modules are under `FormalSystem/`.

| Area | Responsibility |
| --- | --- |
| `Foundation/` | Generic relations, partial correspondences, and carrier gluing |
| `Core/` | Individual and Relationship models, structural laws, orders, bindings, and graph interpretation |
| `Structure/` | Identified graphs, rooted structures, gluing, and retention |
| `Behavior/` | Transition systems, simulation, composition, abstraction, observation, recovery, and liveness |
| `Semantics/` | Specifications, contracts, semantic composition, and interpretation |
| `Representation/` | Codecs and replay |
| `Design/` | Intent, requirements, allocation, and design traces |
| `Control/` | Decision and feedback |
| `System/` | Certified and observed systems, shared composition, and dynamic systems |
| `History/` | Timed execution, event occurrence, retention, versioning, and replay |
| `Verification/` | Assessment, dependency, evidence, and validation |
| `Profiles/` | Workflow, operation, and resource interpretations |
| `Examples/` | Checked examples, counterexamples, and integration witnesses |

Raw models, well-formedness, valid holarchies, and behavioral conformance are distinct. Part-of edges point from part to whole and may have multiple parents; only the Part-of projection is required to be acyclic. Historical references use their specified endpoint times. Each theorem states its own assumptions.

## Build and verify

Install Elan and Python 3, then run:

```sh
lake exe cache get
python3 scripts/check_modules.py
python3 -m unittest discover -s scripts -p 'test_check_proof_sources.py'
python3 scripts/check_proof_sources.py
lake build
lake env lean audit/CheckAxioms.lean
```

The Lean version and dependency configuration are in `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. The pinned mathlib dependency provides standard mathematical structures and category-theory APIs. GitHub Actions runs the same verification checks.

## Contributing

Keep definitions and laws in their owning modules. Import their prerequisites explicitly; do not make ordinary library modules depend on Examples. Prefer established mathematical libraries and existing proof assets to reimplementing them. Adding dependencies is permitted when useful; pin compatible revisions and verify the integration under the existing build and foundational-dependency audit.

Examples and counterexamples live in descriptive example-specific namespaces rather than the ordinary `Holarchy` namespace. Shared example fixtures may be reused by other Examples modules; keep each independent witness with the responsibility it tests. Prefer selective ordinary imports for library clients; example names are not stable library APIs.

Keep semantic assumptions in theorem statements and relevant source comments. Add checked examples and counterexamples for distinct properties. Do not delete a meaningful law solely because it has no internal caller.

Keep the repository a codebase: do not commit completed work records, roadmaps, audit reports, or CI output. Track work and intentional API migrations in [Issues](https://github.com/kjun1/formal-system/issues) and pull requests.
