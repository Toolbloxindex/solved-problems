# Verification Report: `BehrendGogMagog` (Lean 4.33.1)

This document records the reproducible build instructions, module inventory, hygiene audit, clean rebuild timing, and verbatim kernel axiom checks for the Lean 4 formalization of the Behrend-Fischer-Gangl (JCTA) proof of Conjecture 6.6 of Gangl (2025).

## 1. Environment and Reproducible Build Instructions

- **Lean toolchain:** `leanprover/lean4:v4.33.1` (pinned in `lean-toolchain`)
- **Mathlib revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (pinned in `lakefile.toml`)
- **Compiler options:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`

From the repository root, run a clean build and kernel axiom audit:

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build BehrendGogMagog
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

In an offline environment with pre-cached packages, append `--offline` to `lake build BehrendGogMagog`.

## 2. Build Timing and Hygiene Audit

- **Clean rebuild from scratch (`rm -rf .lake/build`, `LEAN_NUM_THREADS=2`):** 280 seconds (4m 40s), 3089 jobs, exit code 0, 0 errors, 0 warnings.
- **Axiom audit (`scripts/audit_axioms.lean` under `-DwarningAsError=true`):** exit code 0, 0 errors, 0 warnings.
- **Forbidden primitives across all Lean source files:** 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `implemented_by`, 0 `@[extern`, 0 `partial def`.
- **Kernel axioms across all 19 audited theorems and controls:** strictly `[propext, Classical.choice, Quot.sound]`.

## 3. Module Inventory and Line Counts

| File | LOC | Role |
| :--- | ---: | :--- |
| `BehrendGogMagog.lean` | 11 | Root library import aggregator |
| `BehrendGogMagog/Basic.lean` | 1,594 | Domains (`OrigDomain`, `WidthDomain`), `cutoffVec`, ASMs, Gog and Magog trapezoids/pentagons, anti-diagonal ASM reflection bijection |
| `BehrendGogMagog/PolynomialCore.lean` | 1,532 | Hyperoctahedral group `W(B_k)`, core polynomials (`polyU`, `polyHf`, `polyH0`, `polyPhi`, `polyDelta`, `polyDf`, `polyV`), Lemma 2.1 (`D_0 = Delta`), Lemma 3.3 divisibility |
| `BehrendGogMagog/ZeilbergerActV.lean` | 751 | Foundation for Zeilberger Sublemma 1.5 and `polyOmega` reciprocal specializations |
| `BehrendGogMagog/ZeilbergerActVPart2.lean` | 3,023 | Complete proofs of `zeilberger_sublemma_1_5` and `lemma_4_1_omega_deg` (Lemma 4.1) |
| `BehrendGogMagog/Theorem12.lean` | 1,042 | Complete proof of Theorem 1.2 (`theorem_1_2_determinant_identity`) via Laplace expansion and degree bounds |
| `BehrendGogMagog/AlgebraicResidue.lean` | 1,966 | Formal Laurent series iterated residue `iterRes` and 2-variable invariance (`lemma_3_1_two_var_invariance`, Lemma 3.1) |
| `BehrendGogMagog/WeightedAveraging.lean` | 3,407 | Multi-variable `W(B_k)`-invariance (`prop_3_2_gog_averaging`, `prop_3_2_magog_averaging`, Proposition 3.2) |
| `BehrendGogMagog/GogConstantTerm.lean` | 3,277 | Behrend-Fischer-Konvalinka operator formula and Gog constant-term theorem (`gog_pentagon_eq_iterRes`, eq. (2.5)) |
| `BehrendGogMagog/MagogPaths.lean` | 2,494 | Prefix-1 filling, lattice path bijection, reflection principle, LGV involution (`card_magogPentagon_eq_sum_det`) |
| `BehrendGogMagog/MagogConstantTerm.lean` | 1,582 | Littlewood antisymmetrization (`littlewood_antisym_identity`) and Magog constant-term theorem (`magog_pentagon_eq_iterRes`, eq. (2.6)) |
| `BehrendGogMagog/MainTheorem.lean` | 324 | End-to-end proofs of Theorem 1.1 (`theorem_1_1_width_domain`, `theorem_1_1_orig_domain`) and constructive non-vacuity controls |
| **Library Total** | **21,003** | **12 Lean library files** |
| `scripts/audit_axioms.lean` | 66 | Standalone type-signature and `#print axioms` audit script |
| **All Lean Total** | **21,069** | **13 Lean files** |

## 4. Verbatim `#print axioms` Output

Captured directly from `lake env lean -DwarningAsError=true scripts/audit_axioms.lean` after the clean rebuild:

```text
@BehrendGogMagog.theorem_1_1_orig_domain : ∀ {n : ℕ} {l r : ℤ},
  BehrendGogMagog.OrigDomain n l r →
    Fintype.card (BehrendGogMagog.MagogPentagon n (r + 2 - ↑n).toNat (r - l).toNat) =
      Fintype.card (BehrendGogMagog.GogPentagon n (r + 2 - ↑n).toNat (l + 1).toNat)
'BehrendGogMagog.theorem_1_1_orig_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
@BehrendGogMagog.theorem_1_1_width_domain : ∀ {n k l : ℕ},
  BehrendGogMagog.WidthDomain n k l →
    Fintype.card (BehrendGogMagog.GogPentagon n k (l + 1)) =
      Fintype.card (BehrendGogMagog.MagogPentagon n k (n + k - 2 - l))
'BehrendGogMagog.theorem_1_1_width_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.theorem_1_2_determinant_identity : ∀ (k l : ℕ),
  1 ≤ k →
    l ≤ k →
      BehrendGogMagog.polyDelta k * BehrendGogMagog.polyHf k (BehrendGogMagog.cutoffVec k l) =
        BehrendGogMagog.polyDf k (BehrendGogMagog.cutoffVec k l) * BehrendGogMagog.polyH0 k
'BehrendGogMagog.theorem_1_2_determinant_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV : ∀ (k l : ℕ),
  1 ≤ k →
    l ≤ k →
      BehrendGogMagog.polyPhi k * BehrendGogMagog.polyHf k (BehrendGogMagog.cutoffVec k l) =
        BehrendGogMagog.polyDf k (BehrendGogMagog.cutoffVec k l) * BehrendGogMagog.antisym (BehrendGogMagog.polyV k)
'BehrendGogMagog.polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@BehrendGogMagog.gog_pentagon_eq_iterRes : ∀ {n k l : ℕ},
  BehrendGogMagog.WidthDomain n k l →
    ↑(Fintype.card (BehrendGogMagog.GogPentagon n k (l + 1))) =
      BehrendGogMagog.iterRes
        (BehrendGogMagog.toRat (∏ i, MvPolynomial.X i ^ BehrendGogMagog.cutoffVec k l i) *
          BehrendGogMagog.gogIntegrand0 n k)
'BehrendGogMagog.gog_pentagon_eq_iterRes' depends on axioms: [propext, Classical.choice, Quot.sound]
@BehrendGogMagog.magog_pentagon_eq_iterRes : ∀ {n k l : ℕ},
  BehrendGogMagog.WidthDomain n k l →
    ↑(Fintype.card (BehrendGogMagog.MagogPentagon n k (n + k - 2 - l))) =
      BehrendGogMagog.iterRes
        (BehrendGogMagog.intPolyToRat (BehrendGogMagog.polyDf k (BehrendGogMagog.cutoffVec k l)) /
          ((∏ i, BehrendGogMagog.ratX i ^ (n + k - 1 - ↑i) * (1 - BehrendGogMagog.ratX i) ^ (n + k + 1)) *
            ∏ i, ∏ j with i < j, (1 - BehrendGogMagog.ratX i * BehrendGogMagog.ratX j)))
'BehrendGogMagog.magog_pentagon_eq_iterRes' depends on axioms: [propext, Classical.choice, Quot.sound]
@BehrendGogMagog.card_magogPentagon_eq_sum_det : ∀ {n k l : ℕ},
  BehrendGogMagog.WidthDomain n k l →
    ↑(Fintype.card (BehrendGogMagog.MagogPentagon n k (n + k - 2 - l))) =
      ∑ w,
        (Matrix.of fun i j =>
            (PowerSeries.coeff (↑w j))
              (↑(BehrendGogMagog.singleDfPoly k (BehrendGogMagog.cutoffVec k l i) ↑i) *
                (1 - PowerSeries.X)⁻¹ ^ (n + k))).det
'BehrendGogMagog.card_magogPentagon_eq_sum_det' depends on axioms: [propext, Classical.choice, Quot.sound]
@BehrendGogMagog.prop_3_2_gog_averaging : ∀ {n k D : ℕ},
  D + k ≤ n →
    ∀ (M : MvPolynomial (Fin k) ℚ),
      (∀ (i : Fin k), MvPolynomial.degreeOf i M ≤ D) →
        ∀ (g : BehrendGogMagog.WB k),
          BehrendGogMagog.iterRes
              ((BehrendGogMagog.wbRatAction g) (BehrendGogMagog.toRat M * BehrendGogMagog.gogIntegrand0 n k)) =
            BehrendGogMagog.iterRes (BehrendGogMagog.toRat M * BehrendGogMagog.gogIntegrand0 n k)
'BehrendGogMagog.prop_3_2_gog_averaging' depends on axioms: [propext, Classical.choice, Quot.sound]
@BehrendGogMagog.prop_3_2_magog_averaging : ∀ {n k D : ℕ},
  D + k ≤ n →
    ∀ (M : MvPolynomial (Fin k) ℚ),
      (∀ (i : Fin k), MvPolynomial.degreeOf i M ≤ D) →
        ∀ (g : BehrendGogMagog.WB k),
          BehrendGogMagog.iterRes
              ((BehrendGogMagog.wbRatAction g) (BehrendGogMagog.toRat M * BehrendGogMagog.magogIntegrand0 n k)) =
            BehrendGogMagog.iterRes (BehrendGogMagog.toRat M * BehrendGogMagog.magogIntegrand0 n k)
'BehrendGogMagog.prop_3_2_magog_averaging' depends on axioms: [propext, Classical.choice, Quot.sound]
@BehrendGogMagog.lemma_3_1_two_var_invariance : ∀ {a b c d p q : ℕ},
  1 ≤ a →
    1 ≤ b →
      1 ≤ c →
        1 ≤ d →
          p + c + 1 ≤ a + b →
            q + a + 1 ≤ c + d →
              ∀ (g : BehrendGogMagog.WB 2),
                BehrendGogMagog.iterRes ((BehrendGogMagog.wbRatAction g) (BehrendGogMagog.twoVarKernel a b c d p q)) =
                  BehrendGogMagog.iterRes (BehrendGogMagog.twoVarKernel a b c d p q)
'BehrendGogMagog.lemma_3_1_two_var_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.lemma_3_3_divisibility : ∀ (k l : ℕ),
  (∃ Q_H,
      Q_H.IsSymmetric ∧
        BehrendGogMagog.polyHf k (BehrendGogMagog.cutoffVec k l) =
          BehrendGogMagog.polyDelta k * BehrendGogMagog.evalZ Q_H) ∧
    ∃ Q_D,
      Q_D.IsSymmetric ∧
        BehrendGogMagog.polyDf k (BehrendGogMagog.cutoffVec k l) =
            BehrendGogMagog.polyDelta k * BehrendGogMagog.evalZ Q_D ∧
          ∀ (j : Fin k), MvPolynomial.degreeOf j (BehrendGogMagog.evalZ Q_D) ≤ l + 1
'BehrendGogMagog.lemma_3_3_divisibility' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.littlewood_antisym_identity : ∀ (k : ℕ),
  ∑ π,
      ↑↑(Equiv.Perm.sign π) * (BehrendGogMagog.wbRatAction (BehrendGogMagog.wbPerm π)) (BehrendGogMagog.littlewoodE k) =
    BehrendGogMagog.vandermondeRat k / BehrendGogMagog.littlewoodSymDenom k
'BehrendGogMagog.littlewood_antisym_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.zeilberger_sublemma_1_5 : ∀ (k : ℕ),
  BehrendGogMagog.polyDelta k * BehrendGogMagog.antisym (BehrendGogMagog.polyV k) =
    (-1) ^ k • BehrendGogMagog.polyH0 k ^ 2
'BehrendGogMagog.zeilberger_sublemma_1_5' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.lemma_4_1_omega_deg : ∀ (k : ℕ) (j : Fin (k + 1)),
  MvPolynomial.degreeOf j (BehrendGogMagog.polyOmega (k + 1)) ≤ k / 2
'BehrendGogMagog.lemma_4_1_omega_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.control_widthDomain_3_1_1 : BehrendGogMagog.WidthDomain 3 1 1
'BehrendGogMagog.control_widthDomain_3_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.control_origDomain_3_1_2 : BehrendGogMagog.OrigDomain 3 1 2
'BehrendGogMagog.control_origDomain_3_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.control_card_gog_3_1_2 : Fintype.card (BehrendGogMagog.GogPentagon 3 1 2) = 3
'BehrendGogMagog.control_card_gog_3_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.control_card_magog_3_1_1 : Fintype.card (BehrendGogMagog.MagogPentagon 3 1 1) = 3
'BehrendGogMagog.control_card_magog_3_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
BehrendGogMagog.control_theorem_1_1_at_3_1_1 : Fintype.card (BehrendGogMagog.GogPentagon 3 1 2) = 3 ∧
  Fintype.card (BehrendGogMagog.MagogPentagon 3 1 1) = 3
'BehrendGogMagog.control_theorem_1_1_at_3_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```
