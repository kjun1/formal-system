# formal-system

A Lean formalization of recursive systems (holarchies). Individual and Relationship are the conceptual primitives. Mathematical carriers, state spaces, and semantic roles are distinct from those primitives.

## Build and verify

Install Elan, then run:

```sh
lake build
```

The Lean version and dependency configuration are in `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. Import `FormalSystem` for the library. GitHub Actions runs continuous verification.

## Source layout

- `FormalSystem/`: mathematical definitions, system semantics, theorems, and checked examples.
- `FormalSystem.lean`: library entry point.
- `.github/workflows/`: continuous verification.

Raw models, well-formedness, valid holarchies, and behavioral conformance are distinct. Part-of edges point from part to whole and may have multiple parents; only the Part-of projection is required to be acyclic. Historical references use their specified endpoint times. Each theorem states its own assumptions.

## Contributing

Keep specifications, assumptions, and semantic constraints in code and relevant source comments. Add checked examples and regression proofs for relevant changes. Do not retain completed work records, roadmaps, audit reports, or CI output in the source tree. Track outstanding work in [Issues](https://github.com/kjun1/formal-system/issues) and use pull requests and CI for review.
