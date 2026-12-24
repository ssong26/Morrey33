# Rank-one convexity does not imply quasiconvexity in 3D isotropic hyperelasticity

[![Verify Lean proofs](https://github.com/ssong26/Morrey33/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/ssong26/Morrey33/actions/workflows/verify.yml?query=branch%3Amain)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25591723-blue)](https://doi.org/10.5281/zenodo.25591723)

Lean 4 / Mathlib formalizations of two results: in three dimensions there are isotropic stored
energies that are rank-one convex but not quasiconvex, one in the compressible setting and one in the
incompressible setting.

Paper: Siyuan Song, "Rank-one convexity does not imply quasiconvexity for isotropic energies in three
dimensions: compressible and incompressible elasticity", Zenodo, version v1.0.0,
<https://doi.org/10.5281/zenodo.25591723>.

The paper is a preprint and has not been peer reviewed.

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

The author posed the problem, set the direction of the work and provided the prompts. Claude Opus 5.6
(Anthropic) found the constructions and proofs and wrote the Lean formalisations in this repository.
The full statement on the use of AI tools is in the paper.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
