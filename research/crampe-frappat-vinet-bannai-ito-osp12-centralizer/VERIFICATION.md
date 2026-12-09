# Lean 4 Verification Report: Settling Conjecture 4.1 of Crampe, Frappat, and Vinet

## 1. Executive Summary

- **Source Paper:** Zenodo DOI [`10.5281/zenodo.25009459`](https://doi.org/10.5281/zenodo.25009459), settling Conjecture 4.1 of Nicolas Crampé, Luc Frappat, and Luc Vinet, *J. Phys. A: Math. Theor.* **52**(42), 2019, 424001 (`arXiv:1906.03936`).
- **Bundle Location:** `research/crampe-frappat-vinet-bannai-ito-osp12-centralizer/verify/lean4/`
- **Toolchain:** Lean `v4.33.1`, Mathlib rev `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Compiler Strictness:** `moreLeanArgs = ["-DwarningAsError=true"]` across the entire `CrampeFrappatVinet` library and `scripts/Audit.lean`.
- **Reproduce Command:** `cd verify/lean4 && lake exe cache get && lake build CrampeFrappatVinet && lake env lean -DwarningAsError=true scripts/Audit.lean`
- **Verification Status:** **PASS** (Exit code `0`, 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `set_option`, strictly `[propext, Classical.choice, Quot.sound]`).
- **Clean Rebuild Time (from `rm -rf .lake/build`):** `real 96.31s` (`user 305.10s`, `sys 10.10s`, 1783 Lake jobs, `LEAN_NUM_THREADS=2`).
- **Session Wall-Clock Time:** `2026-12-09T13:43:11Z` to `2026-12-09T15:20:18Z` (`97m 07s`).

---

## 2. File-by-File Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `CrampeFrappatVinet/AlgebraCore.lean` | 1,370 | Reusable finite-dimensional algebra infrastructure: two-sided ideal lifts, Lagrange spectral idempotents for split square-free polynomials, Peirce corners & central block decomposition, matrix units & Wedderburn-Peirce corner isomorphism, monotone path algebras with central backtracks, dual-number idempotent trace lemma. |
| `CrampeFrappatVinet/Spectra.lean` | 5,114 | Explicit `(2n+1) x (2n+1)` bosonic irreducible `V_n` of `osp(1|2)` (`P, N, R, H2` with `p_{2a} = -a`, `p_{2a+1} = n - a`), graded tensor coproduct on `V_n^{⊗ 3}`, exact Casimirs `Q_{12}, Q_{23}, Q_{13}, Q_{123}`, operators `X, Y, Z, ω ∈ C_n = End_{osp(1|2)}(V_n^{⊗ 3})`, twofold & threefold tensor decompositions, exact centralizer isomorphism `centralizerEquiv`, `finrank_C_n`, and verification of all 13 defining relations (anticommutators, centrality, equations (52)-(54)) inside `C_n`. |
| `CrampeFrappatVinet/BlockPath.lean` | 2,802 | Literal Conjecture 4.1 quotient `D_n` of `FreeAlgebra ℂ (Fin 4)` by `TwoSidedIdeal.span (relSetD n)`, canonical map `φ_n : D_n n →ₐ[ℂ] C_n n`, central element `F_n`, block splitting over `Spec(ω)`, backtrack identities (1), strict endpoint inequalities (2), `L = 0` (`s = n`) dual-number `δ = 0` elimination, finite-dimensionality `finite_D_n`, dimension bound `finrank ℂ (Q_n n) ≤ (n+1)^4 - n^4`, `φ_n_F_n`, and surjectivity `φ_n_surjective`. |
| `CrampeFrappatVinet/MainTheorem.lean` | 302 | Theorem 1 (`crampe_frappat_vinet_theorem_1`, `quotientEquivCentralizer`, `ker_φ_n_eq_span_F_n`) and Theorem 2 (`counterexampleSpin`, `χ_m`, `χ_m_F_n`, `χ_m_F_n_ne_zero`, `prod_φ_n_χ_m_surjective`, `crampe_frappat_vinet_theorem_2`, concrete `n = 7` witness `crampe_frappat_vinet_n7_counterexample`). |
| `CrampeFrappatVinet.lean` | 4 | Root library import aggregator. |
| `scripts/Audit.lean` | 48 | `#print axioms` audit on 10 headline declarations plus concrete non-vacuity checks at `n = 1, 2, 7, 22`. |
| **Total** | **9,640** | |

---

## 3. Exact Lean 4 Signatures of Headline Definitions & Theorems

### 3.1 Concrete Threefold Centralizer `C_n` (`CrampeFrappatVinet/Spectra.lean`)

```lean
def C_n (n : ℕ) : Subalgebra ℂ (Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ)

noncomputable def centralizerEquiv (n : ℕ) :
    C_n n ≃ₐ[ℂ]
      (∀ s : Fin (3 * n + 1), Matrix (Fin (blockDim n s.val)) (Fin (blockDim n s.val)) ℂ)

theorem finrank_C_n (n : ℕ) : Module.finrank ℂ (C_n n) = (n + 1) ^ 4 - n ^ 4
```

### 3.2 Literal Conjecture 4.1 Quotient `D_n`, Relator `F_n`, and Canonical Map `φ_n` (`CrampeFrappatVinet/BlockPath.lean`)

```lean
noncomputable def relSetD (n : ℕ) : Set (FreeAlgebra ℂ (Fin 4)) :=
  { fW * fX - fX * fW,
    fW * fY - fY * fW,
    fW * fZ - fZ * fW,
    fX * fY + fY * fX - (fX + fY + fZ + fW),
    fY * fZ + fZ * fY - (fY + fZ + fX + fW),
    fZ * fX + fX * fZ - (fZ + fX + fY + fW),
    Polynomial.aeval fX (specPolyX n),
    Polynomial.aeval fY (specPolyX n),
    Polynomial.aeval fZ (specPolyX n),
    Polynomial.aeval fW (specPolyW n),
    Polynomial.aeval (fX - fW) (bratteliPoly n),
    Polynomial.aeval (fY - fW) (bratteliPoly n),
    Polynomial.aeval (fZ - fW) (bratteliPoly n) }

abbrev D_n (n : ℕ) := FreeAlgebra ℂ (Fin 4) ⧸ (idealD n).asIdeal

noncomputable def F_n (n : ℕ) : D_n n :=
  K_dn n - t_dn n + (1 / 4 : ℂ) • (1 : D_n n) -
    ((1 / (qVal n : ℂ)) • t_dn n - (qVal n : ℂ) • (1 : D_n n)) ^ 2

noncomputable def φ_n (n : ℕ) : D_n n →ₐ[ℂ] C_n n

abbrev Q_n (n : ℕ) := D_n n ⧸ (TwoSidedIdeal.span ({F_n n} : Set (D_n n))).asIdeal

theorem finite_D_n (n : ℕ) : Module.Finite ℂ (D_n n)
theorem φ_n_F_n (n : ℕ) : φ_n n (F_n n) = 0
theorem φ_n_surjective (n : ℕ) : Function.Surjective (φ_n n)
```

### 3.3 Theorem 1 & Theorem 2 (`CrampeFrappatVinet/MainTheorem.lean`)

```lean
noncomputable def quotientEquivCentralizer (n : ℕ) : Q_n n ≃ₐ[ℂ] C_n n

theorem ker_φ_n_eq_span_F_n (n : ℕ) :
    TwoSidedIdeal.ker (φ_n n) = TwoSidedIdeal.span ({F_n n} : Set (D_n n)) ∧
    RingHom.ker (φ_n n).toRingHom = (TwoSidedIdeal.span ({F_n n} : Set (D_n n))).asIdeal

theorem crampe_frappat_vinet_theorem_1 (n : ℕ) (_hn : 1 ≤ n) :
    Function.Surjective (φ_n n) ∧
    (∀ u : D_n n, F_n n * u = u * F_n n) ∧
    TwoSidedIdeal.ker (φ_n n) = TwoSidedIdeal.span ({F_n n} : Set (D_n n)) ∧
    RingHom.ker (φ_n n).toRingHom = (TwoSidedIdeal.span ({F_n n} : Set (D_n n))).asIdeal ∧
    Nonempty (Q_n n ≃ₐ[ℂ] C_n n) ∧
    Module.finrank ℂ (C_n n) = (n + 1) ^ 4 - n ^ 4

def counterexampleSpin (m : ℕ) : ℕ := m * (4 * m + 3)

noncomputable def χ_m (m : ℕ) (hm : 1 ≤ m) : D_n (counterexampleSpin m) →ₐ[ℂ] ℂ

theorem crampe_frappat_vinet_theorem_2 (m : ℕ) (hm : 1 ≤ m) :
    let n := m * (4 * m + 3)
    χ_m m hm (X_dn n) = -(2 * (m : ℂ)) ∧
    χ_m m hm (Y_dn n) = -(2 * (m : ℂ)) ∧
    χ_m m hm (Z_dn n) = -(2 * (m : ℂ)) ∧
    χ_m m hm (omega_dn n) = 2 * (n : ℂ) ∧
    χ_m m hm (F_n n) = 4 * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) ∧
    χ_m m hm (F_n n) ≠ 0 ∧
    Function.Surjective (AlgHom.prod (φ_n n) (χ_m m hm)) ∧
    ¬ Function.Injective (φ_n n) ∧
    ¬ Function.Bijective (φ_n n) ∧
    Module.Finite ℂ (D_n n) ∧
    (n + 1) ^ 4 - n ^ 4 + 1 ≤ Module.finrank ℂ (D_n n)

theorem crampe_frappat_vinet_n7_counterexample :
    χ_m 1 (le_refl 1) (X_dn 7) = -2 ∧
    χ_m 1 (le_refl 1) (Y_dn 7) = -2 ∧
    χ_m 1 (le_refl 1) (Z_dn 7) = -2 ∧
    χ_m 1 (le_refl 1) (omega_dn 7) = 14 ∧
    χ_m 1 (le_refl 1) (F_n 7) = -192 ∧
    χ_m 1 (le_refl 1) (F_n 7) ≠ 0 ∧
    ¬ Function.Bijective (φ_n 7) ∧
    Module.finrank ℂ (C_n 7) = 1695 ∧
    1696 ≤ Module.finrank ℂ (D_n 7)
```

---

## 4. Verbatim `#print axioms` and Zero-Cheat Audit

Command: `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/Audit.lean` (Exit code `0`, 0 warnings):

```text
'CrampeFrappatVinet.centralizerEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeFrappatVinet.finrank_C_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeFrappatVinet.φ_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeFrappatVinet.φ_n_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeFrappatVinet.φ_n_F_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeFrappatVinet.finite_D_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeFrappatVinet.quotientEquivCentralizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeFrappatVinet.crampe_frappat_vinet_theorem_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeFrappatVinet.crampe_frappat_vinet_theorem_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeFrappatVinet.crampe_frappat_vinet_n7_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Zero-cheat static scan (`grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|set_option)\b' CrampeFrappatVinet.lean CrampeFrappatVinet/ scripts/`): **0 matches**.

Concrete non-vacuity checks verified in `scripts/Audit.lean`:
- `n = 1`: `finrank ℂ (C_n 1) = 15`, `φ_n 1` surjective, `ker (φ_n 1) = ⟨F_n 1⟩`.
- `n = 2`: `finrank ℂ (C_n 2) = 65`, `φ_n 2` surjective, `ker (φ_n 2) = ⟨F_n 2⟩`.
- `n = 7` (`m = 1`): `finrank ℂ (C_n 7) = 1695`, `¬ Function.Bijective (φ_n 7)`, `1696 ≤ finrank ℂ (D_n 7)`, `χ_1(F_7) = -192 ≠ 0`.
- `n = 22` (`m = 2`): `¬ Function.Bijective (φ_n 22)`, `45585 ≤ finrank ℂ (D_n 22)`.

---

## 5. Honest Assessment of `AlgebraCore.lean`

`CrampeFrappatVinet/AlgebraCore.lean` (1,370 LOC) contains **zero** references to `osp(1|2)`, Bannai-Ito algebras, Casimir operators, or any single-paper notation. Every lemma is stated over a general field `K` (or commutative ring `R`) and general associative `K`-algebras `A, B`.

1. **Genuinely reusable Mathlib-grade components:**
   - **Section 1 (Two-sided ideal quotients & dimension helpers, ~100 LOC):** Thin, clean wrappers around `TwoSidedIdeal.span` and `Ideal.Quotient.liftₐ` plus `bijective_of_surjective_of_finrank_le` and `finrank_pi_matrix`. Useful in any noncommutative quotient-algebra formalization.
   - **Section 2 (Split square-free polynomials & Lagrange spectral idempotents, ~140 LOC):** Given any `a : A` annihilated by a split square-free polynomial `∏ i ∈ s, (X - C (v i))`, constructs orthogonal central-when-`a`-is-central idempotents `lagrangeIdem s v a i` summing to `1` and satisfying `a * e_i = v i • e_i`. Broadly reusable across finite-dimensional representation theory, Hecke algebras, and association schemes.
   - **Section 3 (Peirce corners & central block decomposition, ~175 LOC):** Explicit `PeirceCorner e he` ring/algebra structure and `centralBlockEquiv : A ≃ₐ[K] ∀ i, PeirceCorner (e i) _`. Clean, general, and fills a real gap in Mathlib's noncommutative algebra API.
   - **Section 4 (Matrix units & Wedderburn-Peirce corner isomorphism, ~130 LOC):** `MatrixUnits A m` and `cornerMatrixEquiv : A ≃ₐ[K] Matrix (Fin m) (Fin m) (PeirceCorner (U.E 0 0) _)`. Textbook Artin-Wedderburn infrastructure directly reusable in any centralizer or Azumaya algebra formalization.
   - **Section 6 (Dual-number idempotent trace lemma, ~160 LOC):** Proves that in `Matrix n n (DualNumber K)` (or a `K`-algebra `R_0` with `δ^2 = 0`), a first-order nilpotent perturbation of a matrix idempotent has zero trace (`trace_first_order_eq_zero_of_idempotent`), and lifts this to split square-free polynomial spectral roots (`eq_zero_of_sq_zero_of_matrix_splitPoly`). Short, sharp, and reusable whenever one eliminates nilpotent parameters from deformed semisimple/matrix representations.
2. **Domain-patterned reusable component (honest caveat):**
   - **Section 5 (Monotone path algebras with central backtracks, ~615 LOC):** `PathData K A m`, `monoPath`, `toMatrixUnits`, and `pathSpan_isSubalgebra` abstract tridiagonal/nearest-neighbor path algebras (`p_i q_i = d - c_i`, `q_i p_i = d - c_i`) with a central parameter `d`. While completely free of `osp(1|2)` specifics and reusable for other tridiagonal / Leonard-pair / Racah / Askey-Wilson / Bannai-Ito centralizer algebras, its 615 LOC (roughly 45% of `AlgebraCore.lean`) is specifically tailored to the nearest-neighbor backtrack pattern rather than arbitrary associative algebras. For a general Mathlib PR, Sections 1-4 and 6 are immediate upstream candidates, while Section 5 belongs in a specialized Leonard-pair / tridiagonal-algebra module.
