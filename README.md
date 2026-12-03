# formal-system

A Lean formalization of recursive systems (holarchies). Individual and Relationship are the conceptual primitives. Mathematical carriers, state spaces, and semantic roles are distinct from those primitives.

## Build and verify

Install Elan and Python 3, then run:

```sh
lake exe cache get
lake build
python3 scripts/check_modules.py
lake env lean audit/CheckAxioms.lean
```

The Lean version and dependency configuration are in `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. The pinned mathlib dependency provides standard mathematical structures and category-theory APIs. Import `FormalSystem` for the library. GitHub Actions runs continuous verification.

## Source layout

- `FormalSystem/`: mathematical definitions, system semantics, theorems, and checked examples.
- `FormalSystem.lean`: library entry point.
- `audit/` and `scripts/`: executable verification checks.
- `.github/workflows/`: continuous verification.

Raw models, well-formedness, valid holarchies, and behavioral conformance are distinct. Part-of edges point from part to whole and may have multiple parents; only the Part-of projection is required to be acyclic. Historical references use their specified endpoint times. Each theorem states its own assumptions.

## Contributing

Prefer established mathematical libraries and existing proof assets to reimplementing them. Adding dependencies is permitted when useful; pin compatible revisions, record them in Lake's dependency configuration, and verify their integration under the existing build and foundational-dependency audit. Minimizing dependency count is not a goal in itself.

Keep specifications, assumptions, and semantic constraints in code and relevant source comments. Add checked examples and regression proofs for relevant changes. Do not retain completed work records, roadmaps, audit reports, or CI output in the source tree. Track outstanding work in [Issues](https://github.com/kjun1/formal-system/issues) and use pull requests and CI for review.
