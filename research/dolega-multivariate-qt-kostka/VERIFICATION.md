# Lean 4 Verification Report: Higher-Order Macdonald Positivity via Procesi Algebras

This directory contains a standalone Lean 4 (`v4.33.1`) formalization machine-checking the proof of Maciej Dołęga's Conjecture 1.6 (*Journal of Algebraic Combinatorics* 46, 2017) for all orders $r \ge 1$ and all input partitions $(\lambda_1, \ldots, \lambda_r)$.

## Toolchain and Build Summary

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Build flags:** `-DwarningAsError=true`
- **Library size:** `33,513` LOC across 16 library modules (`Dolega/*.lean`, `33,497` LOC) plus root `Dolega.lean` (`16` LOC), and `70` LOC in `scripts/Audit.lean` (`33,583` LOC total)
- **Build result:** `lake build Dolega` (`3,486` Lake jobs, exit code `0`, `0` errors, `0` warnings)
- **Audit result:** `lake env lean -DwarningAsError=true scripts/Audit.lean` (exit code `0`, `0` warnings; `50/50` audited headline declarations depend strictly on `[propext, Classical.choice, Quot.sound]`)
- **Static hygiene scan:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `set_option`.

## External Geometric Input (`HaimanProcesiBundle`)

Mark Haiman's (2001, *J. Amer. Math. Soc.* 14) Procesi-bundle input on $\mathrm{Hilb}^m(\mathbb{A}^2)$ is passed explicitly as a minimal 2-field Lean `structure` parameter `Dolega.HaimanProcesiBundle` (`perfect_pairing` and `frob_garsiaHaiman`) with zero global `axiom` declarations anywhere in the project. Arbitrary base change (`Dolega.procesiQuotBaseChangeEquiv`), finite-dimensionality, the $t$-degree bound `alpha.nStat`, and empty-fiber normalization are proved unconditionally. Furthermore, `Dolega/Examples.lean` establishes unconditional `HasPerfectPairing` non-vacuity witnesses directly on `ProcesiQuot` (rank 1 and rank 2 over any commutative ring `S`) and on `BlockProcesi` over `BaseRing r` for empty and single-box blocks.

## Module Inventory

| File | LOC | Role |
|---|---:|---|
| `Dolega.lean` | 16 | Root library export |
| `Dolega/Partitions.lean` | 1,418 | Integer partitions, set-partition lattice $\Pi_r$, Mobius function, Hall chain formula |
| `Dolega/SpechtFrobenius.lean` | 2,429 | Unconditional Young symmetrizers, Specht modules, Frobenius characteristic, Schur functions |
| `Dolega/SymmetricFunctions.lean` | 1,233 | Bigraded representations, plethystic substitution $f[X(1-t)]$, integral forms, normalized cumulants |
| `Dolega/DepthAcyclicity.lean` | 670 | Self-contained Koszul-resolution and `Ext` depth induction (Lemma 7) |
| `Dolega/ChainComplex.lean` | 1,600 | Augmented partition-chain complex $C^\bullet_{\mathrm{chain}}$, prism and cone homotopies (Lemma 6) |
| `Dolega/Procesi.lean` | 1,302 | Alternation quotient `ProcesiQuot`, arbitrary base change, disjoint-union splitting (Lemma 3) |
| `Dolega/CollisionFamilies.lean` | 3,531 | Centered base `BaseRing r`, `BlockTautAlg`, minimal `HaimanProcesiBundle`, `BlockProcesi`, `PartAlg` |
| `Dolega/PartAlgFreenessCore.lean` | 1,741 | Graded Nakayama, equivariant section, global freeness of `BlockProcesi` |
| `Dolega/PartAlgFreeness.lean` | 1,647 | Induction isomorphism, Frobenius characteristic of $A_\pi$, $t$-degree bound $N$ (Lemma 4) |
| `Dolega/CollisionInclusionsCore.lean` | 1,620 | CRT disjoint-union splitting after inverting $z_i - z_j$, localized Procesi splitting |
| `Dolega/CollisionInclusions.lean` | 1,989 | Functorial bigraded $S_n$-equivariant inclusions $\iota_{\tau,\pi}$ and stratum collapse (Lemma 5) |
| `Dolega/MainTheorem.lean` | 2,303 | `theorem_1_main`, `corollary_2_dolega_conjecture_1_6`, `remark_1_strong_factorization` |
| `Dolega/SrAction.lean` | 2,034 | Canonical bigraded $S_r \times S_n$-action for equal inputs (`remark_1_equal_inputs_Sr_Sn_action`) |
| `Dolega/OddFreeLie.lean` | 4,344 | Integral odd tensor algebra, splitting derivation, multilinear Lie spaces $W(\pi)$, cobar complex $D^\bullet_{\mathrm{Lie}}$, cochain map $\Phi$ |
| `Dolega/OddFreeLieQI.lean` | 3,480 | Open partition-lattice integral cohomology, skyscraper mapping cones, filtered quasi-isomorphism (Proposition 8) |
| `Dolega/Examples.lean` | 2,156 | Non-vacuity `HasPerfectPairing` witnesses, exact Bell/Stirling/odd-Lie/chain ranks ($r=2,3,4$), low-order Schur/Pieri/Example 1/Table 1 controls |
| `scripts/Audit.lean` | 70 | Independent `#print axioms` audit across 50 headline declarations |

## Audited Headline Declarations

1. `Dolega.theorem_1_main`: Existence of the finite-dimensional bigraded $S_n$-representation $M$ with $0 \le \deg_t \le \sum_i n(\lambda_i)$ and $\mathrm{Frob}_{q,t}(M)$ equal to the normalized modified Macdonald cumulant for all $r \ge 1$ and all tuples $(\lambda_1, \ldots, \lambda_r)$.
2. `Dolega.corollary_2_dolega_conjecture_1_6`: Unique plethystic Schur expansion of the normalized integral-form cumulant with every multivariate $(q, t)$-Kostka polynomial in $\mathbb{Z}_{\ge 0}[q, t]$ (Dołęga Conjecture 1.6, all $r \ge 1$).
3. `Dolega.remark_1_strong_factorization` and `Dolega.remark_1_equal_inputs_Sr_Sn_action`: Integral strong factorization divisibility and canonical bigraded $S_r \times S_n$-module structure for equal inputs.
4. `Dolega.proposition_8_filtered_qi`: Canonical integral filtered quasi-isomorphism $\Phi : C^\bullet_{\mathrm{chain}}(D) \to D^\bullet_{\mathrm{Lie}}(D)$ for all $r \ge 2$, all commutative rings $S$, and all contravariant diagrams $D$ on $\Pi_r$.

## Reproducing Locally

```bash
lake exe cache get
lake build Dolega
lake env lean -DwarningAsError=true scripts/Audit.lean
```
