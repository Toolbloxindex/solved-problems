# Verification Provenance: Valuated Delta-Matroids and Rank-One Hermitian Defects

- **Archive DOI:** [10.5281/zenodo.24988265](https://doi.org/10.5281/zenodo.24988265)
- **Canonical Page:** [tomdco.com/research/vinzant-valuated-delta-matroids](https://www.tomdco.com/research/vinzant-valuated-delta-matroids)
- **Target Conjectures:** Cheung, Chin, Liu, and Vinzant (*Algebraic Combinatorics* 9(5), 2026, `doi:10.5802/alco.512`), Conjectures 6.14, 6.17, and 7.3.
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 2,712 lines across 7 files (6 library modules and 1 audit script)
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial` in code.
- **`#print axioms` Verification:** All 23 audited declarations in `scripts/Audit.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Module Inventory

| Module | File | LOC | Contents |
| --- | --- | ---: | --- |
| Root | `verify/lean4/VinzantDeltaMatroids.lean` | 28 | Re-exports all 5 library submodules |
| Core Definitions | `verify/lean4/VinzantDeltaMatroids/Defs.lean` | 393 | `conjTransposeσ`, `principalMinor`, rank-at-most-one characterization via `2 × 2` minors, `IsDeltaMatroid`, `IsValuatedDeltaMatroid`, shift and flip invariance |
| Pivot and Residue | `verify/lean4/VinzantDeltaMatroids/PivotAndResidue.lean` | 570 | Lemmas 4, 5, and 6: principal pivot formula, Hermitian-defect congruence, entrywise integrality, residue involution, and residue symmetric exchange |
| Gauss Extension | `verify/lean4/VinzantDeltaMatroids/GaussExtension.lean` | 505 | Weighted real-valued Gauss valuation `gaussVal ν w` and valuation-preserving involution `gaussInvolution n σ` on `FractionRing (MvPolynomial (Fin n) K)` |
| Theorem 1 and Cor. 2 | `verify/lean4/VinzantDeltaMatroids/Theorem1AndCor2.lean` | 309 | `theorem1_rank_le_one_valuated_delta_matroid`, `corollary2_part1_conj_6_14`, `corollary2_part2_conj_6_17`, and `corollary2_part2_conj_6_17_artinSchreier` |
| Corollary 3 | `verify/lean4/VinzantDeltaMatroids/Corollary3.lean` | 662 | Odd-dimensional `(2n + 1)`-dimensional Hermitian Witt space, maximal independent coordinate selection, and Conjecture 7.3 under both chart conventions and arbitrary column permutations |
| Audit Script | `verify/lean4/scripts/Audit.lean` | 245 | `#print axioms` on 23 declarations and 4 concrete non-vacuity witnesses over `ℚ` and `𝔽_4` |
| **Total** | **7 files** | **2,712** | **0 sorry, 0 axiom, 0 native_decide, 0 warnings** |

## Headline Formalized Theorems

- `VinzantDeltaMatroids.theorem1_rank_le_one_valuated_delta_matroid`: for any field `K` (arbitrary characteristic), any real-valued nonarchimedean valuation `ν : AddValuation K (WithTop ℝ)`, any valuation-preserving automorphic involution `σ : K ≃+* K`, and any `n × n` matrix `A` with `rank(A + A*) ≤ 1`, the principal-minor valuation map `S ↦ ν(det A[S, S])` is a valuated delta-matroid.
- `VinzantDeltaMatroids.corollary2_part1_conj_6_14`: full resolution of Conjecture 6.14 (`A = B + C`, skew-Hermitian `B`, Hermitian `C` of rank at most `1`) in every characteristic and residue characteristic.
- `VinzantDeltaMatroids.corollary2_part2_conj_6_17` and `VinzantDeltaMatroids.corollary2_part2_conj_6_17_artinSchreier`: full resolution of Conjecture 6.17 in characteristic `2` with Artin-Schreier involution `σ ω = ω + 1`.
- `VinzantDeltaMatroids.corollary3_odd_hermitian_isotropic_FE`, `VinzantDeltaMatroids.corollary3_conj_7_3_odd_hermitian_isotropic`, and `VinzantDeltaMatroids.corollary3_conj_7_3_any_col_order`: full resolution of Conjecture 7.3 for maximal isotropic subspaces of `(2n + 1)`-dimensional nondegenerate Hermitian spaces, including arbitrary singular initial charts and arbitrary per-subset column permutations.

### Scope Boundary

No hypotheses are narrowed: valuations take values in `WithTop ℝ` (including irrational and `ℚ`-independent weights via `GaussExtension.lean`), fields have arbitrary characteristic and residue characteristic, and both trivial and nontrivial involutions are handled uniformly.

## One-Click Reproduction

```bash
cd research/vinzant-valuated-delta-matroids/verify/lean4
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside exact-arithmetic checks in [`REPLAY.md`](REPLAY.md).
- **Cross-Family AI Review:** Independent mathematical review, replay checks, and Lean 4 formalization completed across OpenAI GPT-6 and Google Gemini.
- **Human Refereeing:** Human specialist refereeing remains pending.
