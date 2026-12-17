# Structural Linear and Global Stability of Complex-Balanced Equilibria in Generalized Mass-Action Systems

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 1.0 (17 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25361541](https://doi.org/10.5281/zenodo.25361541) (Concept DOI: `10.5281/zenodo.25361540`)
- **Portfolio Page:** [www.tomdco.com/research/gmas-complex-balanced-stability](https://www.tomdco.com/research/gmas-complex-balanced-stability)
- **Classification:** Major Breakthrough (Cross-Family Audited)

## Main Results

Building directly on Boros, Müller, and Regensburger (2020) and Müller and Regensburger (*SIAM J. Appl. Dyn. Syst.* 23(1):325-350, 2024; `arXiv:2212.11039`), we establish four structural theorems for generalized mass-action systems (GMAS):

1. **Exact Finite Pairwise-Cycle Characterization for Arbitrary Rank-2 GMAS (Theorem 1):** Proves a general Carathéodory pairwise conic reduction theorem for `2 x 2` `P_0`-matrices (Lemma 3.3), yielding an exact, finite characterization of all-rates linear stability of complex-balanced equilibria (CBE) for every weakly reversible rank-2 GMAS of arbitrary species count `n >= 2` and arbitrary deficiency `delta >= 0`, completely eliminating sign-symmetry. Proposition 3.5 gives an explicit `4`-complex, `5`-reaction, `delta = delta_tilde = 1` planar saddle counterexample (`det(-J) = -32 < 0` from two strict `P`-matrix cycles), proving pairwise checks are strictly necessary.
2. **Rank-2 `delta = 0` Matrix-Tree Collapse, Comonotone Cut-Crossing, and Exact Equivalence of Proposition 14 (Theorem 2):** Proves matrix-tree collapse for rank-2 deficiency-zero networks, a comonotone cut-crossing identity across all directed cycles of arbitrary length, and via a 12-gon oriented-matroid arc proof shows that Müller and Regensburger's Proposition 14 on 3-complex planar networks is logically equivalent to triangle-orientation agreement plus species-wise comparable comonotonicity, yielding a strict four-level stability hierarchy with explicit rational witnesses.
3. **Rank-3 Sign-Symmetry Bypass and Supercritical Hopf Bifurcation Inside Proposition 14 (Theorem 3):** Derives an exact rank-3 Routh-Hurwitz feedback-cycle decomposition certifying all-rates stability without sign-symmetry in arbitrary dimension `n >= 3` (including an `R^4` conserved cascade), and constructs a 3-component, 6-complex, `delta = delta_tilde = 0` polynomial GMAS satisfying Proposition 14 on all 26 nonzero open orthants that undergoes a supercritical Hopf bifurcation at `gamma = 2` with exact first Lyapunov coefficient `l_1 = -sqrt(3)/7 < 0` (transversality `+1/2`), proving sign-symmetry in Theorem 15 of Müller-Regensburger (2024) cannot be dropped.
4. **Planar Deficiency-Zero Global Stability Dichotomy (Theorem 4):** Explicit monomial Bendixson-Dulac multipliers rule out all periodic orbits for universally linearly stable 2-component planar S-systems, whereas a 3-complex, 3-reaction, `delta = delta_tilde = 0` planar GMAS whose unique CBE is universally diagonally stable (`-J` a `P`-matrix for all `k > 0`) admits a hyperbolic unstable limit cycle via subcritical Hopf bifurcation with exact first Lyapunov coefficient `l_1(0) = +sqrt(2)/24 > 0` (transversality `-1`, canonical radius `2 sqrt(eps) + O(eps)`), refuting global asymptotic stability.

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_gmas_stability.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_gmas_stability.py
```

Both modes exit with code `0`, `0` bytes stderr, and byte-identical stdout (SHA-256 `05d5b708a994dd3f5fee5ab64e9920c0c48d704cc1f32a60851d17012e92c236`).
