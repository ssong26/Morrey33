# Rank-one convexity does not imply quasiconvexity in 3D isotropic hyperelasticity

Lean 4 / Mathlib formalizations of two results: in three dimensions there are isotropic stored
energies that are rank-one convex but not quasiconvex, one in the compressible setting and one in the
incompressible setting.

Paper: to be added.

## Contents

| Folder | Setting | Final theorem | File | Paper |
|---|---|---|---|---|
| [`compressible/`](compressible) | Compressible | `Morrey.compressible_counterexample` | [`Compressible/Final.lean`](compressible/Compressible/Final.lean) | Theorem 1.1 |
| [`incompressible/`](incompressible) | Incompressible (`det F = 1`) | `Morrey.incompressible_counterexample` | [`Morrey/MainFinal.lean`](incompressible/Morrey/MainFinal.lean) | Theorem 1.2 |

The two folders are separate Lean projects and do not depend on each other. The README in each folder
states exactly what is proved and describes the files.

Both theorems assert that suitable parameters exist; they give no numerical values for them.

## Versions

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## Building

With [elan](https://github.com/leanprover/elan) installed, run in `compressible/` or in
`incompressible/`:

```
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib files; without it Mathlib is compiled from source.

## Checking the axioms

After building, run in `compressible/`:

```
lake env lean Compressible/Audit.lean
```

and in `incompressible/`:

```
lake env lean Morrey/Audit.lean
```

The final theorems depend only on Lean's three standard axioms: `propext`, `Classical.choice` and
`Quot.sound`. The files contain no `sorry`, no additional axioms, and no use of `native_decide`.

The workflow [`verify.yml`](.github/workflows/verify.yml) builds both projects on GitHub and fails if
a final theorem depends on any other axiom.

## Authorship

The proofs and their formalization were produced by Claude (Anthropic).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
