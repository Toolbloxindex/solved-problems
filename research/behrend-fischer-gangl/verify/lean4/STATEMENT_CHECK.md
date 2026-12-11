# Statement Check: Formalization of Behrend-Fischer-Gangl (JCTA)

This document maps the main Lean 4 definitions and theorems in `BehrendGogMagog` to the statements in the paper proving Conjecture 6.6 of Gangl (2025) on the equinumerosity of Gog and Magog pentagons.

## 1. Combinatorial Objects and Parameter Domains (`BehrendGogMagog/Basic.lean`)

All array indices in Lean are 0-based (`Fin`), shifting 1-based paper coordinates `(i, j)` to `(i - 1, j - 1)`.

- `OrigDomain n l r` (line 26): Gangl's original admissible domain from eq. (1.1): `1 <= l <= n - 2`, `n - 2 < r <= 2n - 3`, `l + r < 2n - 2`, and `r - l > n - 3`.
- `WidthDomain n k l` (line 31): width-coordinate domain from eq. (1.2): `1 <= l <= k` and `k + l + 1 <= n`. The equivalence `origDomain_iff_widthDomain` (line 34) proves that these two domains match under `r = n + k - 2`.
- `cutoffVec k l` (line 44): the cutoff vector `f = (f_1, ..., f_k)` from eq. (2.1), with 0-based value `0` when `i + 1 <= k - l` and `i + l + 2 - k` otherwise.
- `GogTrapezoid n k` (line 356) and `GogPentagon n k L` (line 471): `(n, k)`-Gog trapezoids (strictly increasing rows, weakly increasing columns and SW-NE diagonals, entries in `{1, ..., n}`, right boundary `<= i + k`), restricted to `(n, k, L)`-Gog pentagons by `g_{i,j} = j + 1` on cells with 0-based `i + j + 1 <= L` (matching 1-based `i + j <= L + 1` in Gangl Def. 6.5).
- `MagogTrapezoid n k` (line 1378) and `MagogPentagon n k d` (line 1461): `(n, k, d)`-Magog pentagons on cells `(i, c)` satisfying `i + c < n` and `n + i <= c + d`, with positive integer entries weakly increasing along rows, weakly decreasing down columns, and top row bounded by `c + 1` (Gangl Def. 2.6).

## 2. Core Polynomials and Hyperoctahedral Action (`BehrendGogMagog/PolynomialCore.lean`)

- `WB k`, `wbAction`, `wbSign`, `antisym` (lines 40-196): the hyperoctahedral group `W(B_k) = S_k ⋉ {0, 1}^k` acting on `MvPolynomial (Fin k) R` by coordinate permutations and reflections `x_i -> 1 - x_i`, with signed antisymmetrizer `antisym`.
- `polyU`, `polyHf`, `polyH0`, `polyPhi` (lines 278-293): the Gog kernel polynomial `U`, its cutoff antisymmetrization `H_f = antisym (U * prod x_i^{f_i})`, `H_0 = H_{(0,...,0)}`, and `Phi_k = (-1)^k H_0`.
- `polyDelta`, `matrixDf`, `polyDf`, `polyV` (lines 296-315): the type-`B_k` Vandermonde discriminant `Delta`, the `k x k` deformed determinant `D_f` from eq. (1.3)/(2.2), and Zeilberger's polynomial `V`.

## 3. Main Theorems and Proof Architecture

| Lean Theorem | Module | Paper Reference | Statement Summary |
| :--- | :--- | :--- | :--- |
| `theorem_1_1_orig_domain` | `MainTheorem.lean` | Theorem 1.1, eq. (1.1) | For `OrigDomain n l r` and `k = r + 2 - n`, `card (MagogPentagon n k (r - l)) = card (GogPentagon n k (l + 1))` (Gangl Conjecture 6.6). |
| `theorem_1_1_width_domain` | `MainTheorem.lean` | Theorem 1.1, eq. (1.2) | For `WidthDomain n k l`, `card (GogPentagon n k (l + 1)) = card (MagogPentagon n k (n + k - 2 - l))`. |
| `theorem_1_2_determinant_identity` | `Theorem12.lean` | Theorem 1.2, eq. (1.3) | For `1 <= k` and `l <= k`, `polyDelta k * polyHf k (cutoffVec k l) = polyDf k (cutoffVec k l) * polyH0 k` in `Z[x_1, ..., x_k]`. |
| `polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV` | `MainTheorem.lean` | Section 3 reduction | Combines `theorem_1_2_determinant_identity` and `zeilberger_sublemma_1_5` to give `Phi_k * H_f = D_f * antisym V`. |
| `zeilberger_sublemma_1_5` | `ZeilbergerActVPart2.lean` | Section 3, eq. (3.2) | Zeilberger Sublemma 1.5: `polyDelta k * antisym (polyV k) = (-1)^k * polyH0 k ^ 2`. |
| `lemma_4_1_omega_deg` | `ZeilbergerActVPart2.lean` | Lemma 4.1, eq. (4.3) | `degreeOf j (polyOmega (k + 1)) <= k / 2` for every variable `j`. |
| `lemma_3_3_divisibility` | `PolynomialCore.lean` | Lemma 3.3 | `H_f` and `D_f` factor as `Delta * Q(z_1, ..., z_k)` with symmetric `Q` and `degreeOf j (evalZ Q_D) <= l + 1`. |
| `gog_pentagon_eq_iterRes` | `GogConstantTerm.lean` | Section 2.1, eq. (2.5) | Expresses `card (GogPentagon n k (l + 1))` as an iterated constant term / residue via anti-diagonal ASM reflection and the Behrend-Fischer-Konvalinka operator formula. |
| `card_magogPentagon_eq_sum_det` | `MagogPaths.lean` | Section 2.2 | Expresses `card (MagogPentagon n k (n + k - 2 - l))` as a sum of LGV path determinants via reflection principle and prefix-1 filling. |
| `magog_pentagon_eq_iterRes` | `MagogConstantTerm.lean` | Section 2.2, eq. (2.6) | Evaluates the LGV determinant sum into the Magog iterated residue via Littlewood antisymmetrization (`littlewood_antisym_identity`). |
| `prop_3_2_gog_averaging` / `prop_3_2_magog_averaging` | `WeightedAveraging.lean` | Proposition 3.2 | Proves `W(B_k)`-invariance of the Gog and Magog iterated residues from the 2-variable invariance `lemma_3_1_two_var_invariance` (Lemma 3.1). |

## 4. Non-Vacuity Controls (`BehrendGogMagog/MainTheorem.lean`)

To confirm that the domain predicates and pentagon types are non-vacuous and faithfully inhabited without computational trust assumptions, `MainTheorem.lean` proves directly by explicit finite bijections:
- `control_widthDomain_3_1_1` (`WidthDomain 3 1 1`) and `control_origDomain_3_1_2` (`OrigDomain 3 1 2`).
- `control_card_gog_3_1_2` (`card (GogPentagon 3 1 2) = 3`) and `control_card_magog_3_1_1` (`card (MagogPentagon 3 1 1) = 3`).
- `control_theorem_1_1_at_3_1_1`: verifies that both counts equal `3` at `(n, k, l) = (3, 1, 1)`.
