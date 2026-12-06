# Eleven-point Heilbronn problem in Lean 4

This release contains the proof source from the LEAN2 checkpoint `f6f2ed1`. The paper establishes that the largest achievable minimum triangle area among eleven distinct points in the closed unit square is 1/27. The Lean project verifies parts of that argument and gives a conditional theorem for the value. [Versioned preprint and exact-arithmetic replay](https://doi.org/10.5281/zenodo.24876834)

## What Lean verifies

- `SplitTree.covers` and the three `valid_splits` theorems verify the full partition of the normalized supports into 3,685 original boxes. Each cut covers its parent with two closed children.
- `goldberg_attains` and `goldberg_equality` check all 165 triangles of Goldberg's configuration. The eleven points are distinct and in the closed unit square. At coordinates scaled by 18, the minimum absolute integer determinant is 24, attained by 28 triples. The minimum ordinary triangle area is therefore 1/27.
- `verified_exclusion_count` counts 618 box exclusions with kernel-checked direct certificates. The checker verifies determinant bounds, strip bounds, and both sides of any support subdivision. Applying the strip certificates uses the explicit seven- and eight-point hypotheses below.

| Family | Original boxes | Lean-checked exclusions | Open in Lean |
| --- | ---: | ---: | ---: |
| F4 | 240 | 7 | 233 |
| F5 | 838 | 272 | 566 |
| F6 | 2,607 | 339 | 2,268 |
| Total | 3,685 | 618 | 3,067 |

- `checkDirect_sound`, `LocalWitness.sound`, `checkGrid_sound` and `checkColorCertificate_sound` establish soundness of the direct, local, grid-search and root-coloring checkers. Only the completed direct checks on concrete boxes count toward the 618 exclusions.
- `checkShenTerminal_sound` verifies the relabeling, square symmetry and interval containment required to apply the isolation hypothesis. `radius_contact_orientation` proves a determinant lower bound of 83/2295 for the 28 oriented contacts within radius 1/85. `Facets.all_checks` and `ContactFacet.weighted_remainder_bound` check the 36 feasible signed facets and apply their quadratic remainder bound of 1268/15 to real contact displacements.

## Explicit hypotheses and remaining work

`Heilbronn.heilbronn_eleven_conditional` takes these five premises as arguments.

| Lean premise | Content |
| --- | --- |
| `AffineBoundaryReduction` | Reduces a strict counterexample to one of the normalized F4, F5 or F6 support families using the affine method and support order. See Correia §4 and Panorias §§3.2–3.4. |
| `ZengChenTheorem` | Gives the seven-point upper bound (2z² + 14z − 1)/38, where z is the least positive root of z³ + 5z² − 5z + 1. Lean derives 4193/50000 as a rational upper bound. |
| `DehbiZengTheorem` | Gives the eight-point upper bound (√13 − 1)/36. Lean derives 181/2500 as a rational upper bound. |
| `ShenIsolation` | Within the closed radius 1/120 around Goldberg's configuration, a distinct placement has a triangle of area below 1/27. |
| `RemainingExclusions` | Excludes strict normalized counterexamples in the 3,067 open boxes outside the neighborhoods obtained by relabeling and square symmetry. |

The paper's exact-arithmetic C++ checker and its independent re-execution cover the 3,067 remaining exclusions. The support-wall argument and per-box replay of the aggregate contact terminals remain open in Lean. `PanoriasTenPointComparison` states a separate hypothesis for the paper's ten-point comparison. [Panorias](https://doi.org/10.5281/zenodo.24186293) · [Zeng and Chen](https://doi.org/10.1007/978-3-642-21046-4_11) · [Dehbi and Zeng](https://doi.org/10.1007/s11424-022-1220-7) · [Shen's isolation proof](https://doi.org/10.5281/zenodo.24471446) · [Shen's facet data](https://doi.org/10.5281/zenodo.24464829)

## Reproduce the build and axiom audit

With Elan installed, run the following from the source directory. The toolchain pins Lean 4.33.1. The Lake manifest pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and pins its transitive dependencies.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env leanchecker -v Heilbronn
```

The split trees, direct witnesses, Goldberg coordinates and facet data are embedded as Lean definitions. The build reads these definitions directly, so it requires no separate data downloads. The partition and direct witnesses are in `Heilbronn/F4.lean`, `Heilbronn/F5.lean` and `Heilbronn/F6.lean`. The attainment and signed facet data are in `Heilbronn/Goldberg.lean` and `Heilbronn/Facets.lean`.

The `#print axioms` commands in the source run during a fresh build. Their output lists only `propext`, `Classical.choice` and `Quot.sound` across the audited declarations. The computations use `decide` or `decide +kernel`. The five mathematical premises are theorem arguments and remain visible in the statement.

```sh
lake env lean Heilbronn/Theorem.lean
```

Original code is licensed under Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
