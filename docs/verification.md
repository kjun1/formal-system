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

A1–A3 constrain resolved models. A4 is required only for valid holarchies. Model assumptions appear as explicit predicates/hypotheses, not unconditional declarations. The proof declarations listed here are pending verification until a successful CI run.
