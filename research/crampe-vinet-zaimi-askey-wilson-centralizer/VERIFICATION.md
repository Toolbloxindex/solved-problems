# Lean 4 Verification Report: Settling the Askey-Wilson and Classical Racah Centralizer Conjectures

## 1. Executive Summary

This Lean 4 formalization gives a complete, machine-checked, unconditional proof of all four headline theorems settling:

- **Conjectures 4.1 and 4.2** of Nicolas Crampe, Luc Vinet, and Meri Zaimi, *Temperley-Lieb, Birman-Murakami-Wenzl and Askey-Wilson algebras and other centralizers of $U_q(\mathfrak{sl}_2)$*, *Ann. Henri Poincare* **22** (2021), 3499-3528 (`arXiv:2008.04905`), and
- **Conjecture 2.1** of Nicolas Crampe, Loic Poulain d'Andecy, and Luc Vinet, *Temperley-Lieb, Brauer and Racah algebras and other centralizers of $\mathfrak{su}(2)$*, *Trans. Amer. Math. Soc.* **373** (2020), 1907-1932 (`arXiv:1905.06346`).

Reference manuscript: Zenodo DOI `10.5281/zenodo.25004900`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/Audit.lean` |
| Total Library LOC (11 `.lean` files) | `19,077` LOC (`19,194` LOC including `scripts/Audit.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `252.46s` (`2,280` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/Audit.lean`) | `3.60s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `256.06s` |
| Kernel Axioms (`#print axioms`, 21 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits |
| Domain-Agnostic Purity of `AlgebraCore.lean` | `0` domain-specific identifiers |

All four theorems are proved over literal `FreeAlgebra` quotient presentations matching the defining relations in the source papers verbatim, with no axiomatized representation theory or external classification theorems.

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build CrampeVinetZaimi --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean
```

Note: `lakefile.toml` specifies `moreLeanArgs = ["-DwarningAsError=true"]` on the `CrampeVinetZaimi` library target. If reproducing against a freshly fetched Mathlib cache instead of a local mirror, remove the `packagesDir` override in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `CrampeVinetZaimi/AlgebraCore.lean` | 2,052 | Domain-agnostic finite-dimensional algebra engine: two-sided ideal quotient lifts, split square-free Lagrange spectral idempotents, Peirce corners & central block decomposition (`centralBlockEquiv`), matrix units & Wedderburn-Peirce corner isomorphism (`cornerMatrixEquiv`), monotone path algebras with central backtracks (`PathData`, `toMatrixUnits`), dual-number idempotent trace elimination, and tridiagonal matrix primitives & character obstruction (Darboux charpoly factorization, diagonal similarity, surjectivity from distinct diagonal + nonzero off-diagonals, distinct-eigenvalue trace characterization). |
| `CrampeVinetZaimi/SpinCombinatorics.lean` | 379 | Doubled-spin combinatorics (`tj = 2j`), Clebsch-Gordan intervals `couple`, threefold `totalSpins`, intermediate channel sets `channelA/B/D`, `admissiblePairs`, `blockDim`, and parity/boundary lemmas. |
| `CrampeVinetZaimi/ClassicalRacah.lean` | 3,716 | Literal Conjecture 2.1 `FreeAlgebra` quotient `RacahQuotient` and equal-spin block `RacahBlock`, concrete tridiagonal Racah matrices (`racahMatA`, `racahMatB`, `racahMatC`), exact verification of all 11 defining relations and surjectivity of `φ_racah_block`/`φ_racah_full`, Pell sequence `(4s+2)+(2x+1)sqrt(3) = (2+sqrt(3))^n`, explicit 1D character `χ_racah_block`, **Theorem 3** (`crampe_poulain_dandecy_vinet_theorem_3`), and concrete `(s, x) = (6, 7)` witness (`racah_spin6_counterexample`). |
| `CrampeVinetZaimi/AskeyWilsonDef.lean` | 3,678 | Quantum parameters `chi q m = q^m + q^{-m}`, `Delta q`, `T q`, `q`-commutators, Askey-Wilson Casimir `awOmega`, literal `FreeAlgebra` presentations `AWBlock` (Def. 4.2), `AWBlockRepaired` (Def. 4.2 + (4.17)), and `AWFull` (Def. 4.1); concrete Racah/Askey-Wilson tridiagonal representations (`awMatA`, `awMatB`, `awMatD`, `awMatDp`), Darboux spectral factorizations, verification of all defining relations and (4.17), and surjectivity of `φ_aw_block`, `φ_aw_repaired`, and `φ_aw_full`. |
| `CrampeVinetZaimi/BlockStructure.lean` | 2,786 | Spectral decomposition of `AWBlock` and `AWBlockRepaired` into Lagrange idempotents, nearest-neighbor `PathData` construction with central backtrack parameter `ω = awOmega`, backtrack polynomial identities and strict endpoint separation, dual-number elimination of the nilpotent residual `δ` on the corner algebra, **Theorem 4 Part 1** (`awBlockRepaired_bijective`, `awBlockRepairedEquiv`), and abstract `AWBlock` structural decomposition. |
| `CrampeVinetZaimi/QuantumCounterexample.lean` | 1,138 | Analytic IVT root existence for `chi_R(q, 2m+2)^2 + T_R(q)*chi_R(q, 2m+2) - 2*chi_R(q, 2m+1)^2 = 0` at real `q > 1` for every `m >= 3`, explicit 1D character `awBlock_character` on `AWBlock`, exact Casimir discrepancy identity (`awBlock_character_casimir_discrepancy`), **Theorem 2** (`crampe_vinet_zaimi_theorem_2`), certified bracket `q in (6531/5000, 130621/100000)` at `m = 3` (`j = 7/2`), and **Theorem 4 Part 2** (`crampe_vinet_zaimi_separation_j72`: Conjecture 4.1 holds while Conjecture 4.2 fails at the exact same `q > 1`). |
| `CrampeVinetZaimi/GenericBlock.lean` | 946 | Abstract generic isomorphism theorem `awBlock_bijective_of_generic` for Definition 4.2 under explicit algebraic non-vanishing hypotheses on trace-sum and trace-squared polynomials. |
| `CrampeVinetZaimi/GenericFull.lean` | 2,919 | Abstract generic isomorphism theorem `awFull_bijective_of_generic` for Definition 4.1 (`AWFull`): central spectral decomposition over `Spec(K)`, sector-wise extra-root elimination using the joint-difference polynomials `(4.14)-(4.16)` and Casimir `(4.17)`, and exact bijectivity onto `Π k, Mat_{d_k}(K)`. |
| `CrampeVinetZaimi/GenericTheorem.lean` | 1,232 | Concrete Laurent/polynomial non-vanishing proofs over `ℂ[X]` and `RatFunc ℂ` (`qRF`), explicit finite exceptional set `badSet tj₁ tj₂ tj₃ : Finset ℂ`, and **Theorem 1** both over `ℂ(q) = RatFunc ℂ` (`crampe_vinet_zaimi_theorem_1_ratFunc`) and for all complex non-roots of unity outside `badSet` (`crampe_vinet_zaimi_theorem_1_cofinite`). |
| `CrampeVinetZaimi/MainTheorems.lean` | 221 | Unified public export of Theorems 1, 2, 3, and 4 together with concrete non-vacuity witnesses (`j = 1/2` over `RatFunc ℂ`, `m = 3`/`j = 7/2` quantum witness, `s = 6` classical Racah witness, `j = 1/2` and `j = 1` Casimir repair witnesses at `q = 2`). |
| `CrampeVinetZaimi.lean` | 10 | Root library aggregator importing all 10 modules. |
| `scripts/Audit.lean` | 117 | Independent `#print axioms` audit on 21 declarations plus 6 concrete non-vacuity `example` checks. |
| **Total** | **19,194** | (`19,077` library LOC + `117` audit script LOC) |

---

## 4. Literal `FreeAlgebra` Quotient Presentations

Every algebra in the formalization is defined directly as a quotient of `FreeAlgebra` by `TwoSidedIdeal.span` of the literal relations from the papers:

### 4.1 Classical Racah Conjecture 2.1 (`CrampeVinetZaimi/ClassicalRacah.lean`)

```lean
noncomputable def relSetRacah (tj₁ tj₂ tj₃ : ℕ) : Set (FreeAlgebra ℂ (Fin 3)) :=
  let α₁ := clEig tj₁
  let α₂ := clEig tj₂
  let α₃ := clEig tj₃
  let σ := α₁ + α₂ + α₃
  let fD := rGenC + σ • (1 : FreeAlgebra ℂ (Fin 3)) - rGenA - rGenB
  { rGenC * rGenA - rGenA * rGenC,
    rGenC * rGenB - rGenB * rGenC,
    ringComm rGenA (ringComm rGenB rGenA) -
      ((-2 : ℂ) • (rGenA * rGenA) - (2 : ℂ) • (rGenA * rGenB + rGenB * rGenA) +
        (2 : ℂ) • ((σ • (1 : FreeAlgebra ℂ (Fin 3)) + rGenC) * rGenA) +
        (2 * (α₁ - α₂)) • (α₃ • (1 : FreeAlgebra ℂ (Fin 3)) - rGenC)),
    ringComm rGenB (ringComm rGenA rGenB) -
      ((-2 : ℂ) • (rGenB * rGenB) - (2 : ℂ) • (rGenA * rGenB + rGenB * rGenA) +
        (2 : ℂ) • ((σ • (1 : FreeAlgebra ℂ (Fin 3)) + rGenC) * rGenB) +
        (2 * (α₃ - α₂)) • (α₁ • (1 : FreeAlgebra ℂ (Fin 3)) - rGenC)),
    Polynomial.aeval rGenC (splitPoly (totalSpins tj₁ tj₂ tj₃) clEig),
    Polynomial.aeval rGenA (splitPoly (couple tj₁ tj₂) clEig),
    Polynomial.aeval rGenB (splitPoly (couple tj₂ tj₃) clEig),
    Polynomial.aeval fD (splitPoly (couple tj₁ tj₃) clEig),
    Polynomial.aeval (rGenC - rGenA) (splitPoly (clDiffSet tj₁ tj₂ tj₃) id),
    Polynomial.aeval (rGenC - rGenB) (splitPoly (clDiffSet tj₂ tj₃ tj₁) id),
    Polynomial.aeval (rGenA + rGenB - σ • (1 : FreeAlgebra ℂ (Fin 3)))
      (splitPoly (clDiffSet tj₁ tj₃ tj₂) id) }

abbrev RacahQuotient (tj₁ tj₂ tj₃ : ℕ) :=
  FreeAlgebra ℂ (Fin 3) ⧸ (TwoSidedIdeal.span (relSetRacah tj₁ tj₂ tj₃)).asIdeal

abbrev RacahBlock (s : ℕ) :=
  RacahQuotient (2 * s) (2 * s) (2 * s) ⧸
    (TwoSidedIdeal.span ({rqC (2 * s) (2 * s) (2 * s) - clEig (2 * s) • 1} :
      Set (RacahQuotient (2 * s) (2 * s) (2 * s)))).asIdeal
```

### 4.2 Quantum Askey-Wilson Conjecture 4.2, Repaired Block, and Conjecture 4.1 (`CrampeVinetZaimi/AskeyWilsonDef.lean`)

```lean
noncomputable def relSetAWBlock (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : Set (FreeAlgebra K (Fin 4)) :=
  let A := awGenA K; let B := awGenB K; let D := awGenD K; let Dp := awGenDp K
  let a₀ := awA0 q tj₁ tj₂ tj₃ tk
  let b₀ := awB0 q tj₁ tj₂ tj₃ tk
  let c₀ := awC0 q tj₁ tj₂ tj₃ tk
  { A + (Delta q)⁻¹ • qComm q B D - (a₀ / T q) • 1,
    B + (Delta q)⁻¹ • qComm q D A - (b₀ / T q) • 1,
    D + (Delta q)⁻¹ • qComm q A B - (c₀ / T q) • 1,
    Dp + (Delta q)⁻¹ • qComm q B A - (c₀ / T q) • 1,
    Polynomial.aeval A (splitPoly (channelA tj₁ tj₂ tj₃ tk) (chi q)),
    Polynomial.aeval B (splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q)),
    Polynomial.aeval D (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)),
    Polynomial.aeval Dp (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)) }

abbrev AWBlock (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :=
  FreeAlgebra K (Fin 4) ⧸ (TwoSidedIdeal.span (relSetAWBlock K q tj₁ tj₂ tj₃ tk)).asIdeal

noncomputable def relSetAWBlockRepaired (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Set (FreeAlgebra K (Fin 4)) :=
  insert
    (awOmega q (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk)
      (awGenA K) (awGenB K) (awGenD K) - awOmegaVal q tj₁ tj₂ tj₃ tk • 1)
    (relSetAWBlock K q tj₁ tj₂ tj₃ tk)

abbrev AWBlockRepaired (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :=
  FreeAlgebra K (Fin 4) ⧸
    (TwoSidedIdeal.span (relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)).asIdeal

abbrev AWFull (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :=
  FreeAlgebra K (Fin 5) ⧸ (TwoSidedIdeal.span (relSetAWFull K q tj₁ tj₂ tj₃)).asIdeal
```

---

## 5. Exact Headline Theorem Signatures (`CrampeVinetZaimi/MainTheorems.lean`)

### Theorem 1 (Generic Presentations of Conjectures 4.1 and 4.2)

```lean
theorem theorem_1_generic_ratFunc (tj₁ tj₂ tj₃ : ℕ) :
    Function.Bijective (φ_aw_full notRootOfUnity_qRF tj₁ tj₂ tj₃) ∧
    (∀ tk (hk : tk ∈ totalSpins tj₁ tj₂ tj₃),
      Function.Bijective (φ_aw_block notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk))

theorem theorem_1_generic_cofinite (tj₁ tj₂ tj₃ : ℕ)
    {q : ℂˣ} (hq : NotRootOfUnity q) (hgood : (q : ℂ) ∉ badSet tj₁ tj₂ tj₃) :
    Function.Bijective (φ_aw_full hq tj₁ tj₂ tj₃) ∧
    (∀ tk (hk : tk ∈ totalSpins tj₁ tj₂ tj₃),
      Function.Bijective (φ_aw_block hq tj₁ tj₂ tj₃ tk hk))

theorem theorem_1_concrete_spin_half_ratFunc :
    1 ∈ totalSpins 1 1 1 ∧
    blockDim 1 1 1 1 = 2 ∧
    Function.Bijective (φ_aw_full notRootOfUnity_qRF 1 1 1) ∧
    Function.Bijective
      (φ_aw_block notRootOfUnity_qRF 1 1 1 1 (equal_spin_mem_totalSpins 1))
```

### Theorem 2 (Infinite-Family Disproof of Quantum Conjecture 4.2 at Real `q > 1`)

```lean
theorem theorem_2_quantum_conjecture_4_2_disproof (m : ℕ) (hm : 3 ≤ m) :
    ∃ (q : ℝ) (hq : 1 < q),
      let qU := realUnits hq
      let hnu := notRootOfUnity_realUnits hq
      let tj := 2 * m + 1
      let hk := equal_halfint_mem_totalSpins m
      blockDim tj tj tj tj = 2 * m + 2 ∧
      (∃ χ : AWBlock ℂ qU tj tj tj tj →ₐ[ℂ] ℂ, χ (awbA ℂ qU tj tj tj tj) = chi qU (2 * m + 2)) ∧
      ¬ Function.Injective (φ_aw_block hnu tj tj tj tj hk) ∧
      (2 * m + 2) ^ 2 < Module.finrank ℂ (AWBlock ℂ qU tj tj tj tj)

theorem theorem_2_concrete_witness_m3 :
    ∃ (q : ℝ) (hq : 1 < q),
      (6531 / 5000 : ℝ) < q ∧ q < (130621 / 100000 : ℝ) ∧
      (∃ χ : AWBlock ℂ (realUnits hq) 7 7 7 7 →ₐ[ℂ] ℂ,
        χ (awbA ℂ (realUnits hq) 7 7 7 7) = chi (realUnits hq) 8 ∧
        χ (awOmega (realUnits hq)
            (awA0 (realUnits hq) 7 7 7 7)
            (awB0 (realUnits hq) 7 7 7 7)
            (awC0 (realUnits hq) 7 7 7 7)
            (awbA ℂ (realUnits hq) 7 7 7 7)
            (awbB ℂ (realUnits hq) 7 7 7 7)
            (awbD ℂ (realUnits hq) 7 7 7 7)) ≠
          awOmegaVal (realUnits hq) 7 7 7 7) ∧
      ¬ Function.Injective
          (φ_aw_block (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3)) ∧
      64 < Module.finrank ℂ (AWBlock ℂ (realUnits hq) 7 7 7 7)
```

### Theorem 3 (Infinite-Family Disproof of Classical Racah Conjecture 2.1)

```lean
theorem theorem_3_classical_racah_conjecture_2_1_disproof (n : ℕ) (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    let k := (n - 1) / 2
    let s := pellSpin k
    let x := pellInter k
    0 < s ∧ 0 < x ∧
    (4 * (s : ℝ) + 2) + (2 * (x : ℝ) + 1) * Real.sqrt 3 = (2 + Real.sqrt 3) ^ n ∧
    3 * x * (x + 1) = 4 * s * (s + 1) ∧
    Function.Surjective (φ_racah_block s) ∧
    Function.Surjective (φ_racah_full (2 * s) (2 * s) (2 * s)) ∧
    ¬ Function.Injective (φ_racah_block s) ∧
    ¬ Function.Injective (φ_racah_full (2 * s) (2 * s) (2 * s)) ∧
    Module.Finite ℂ (RacahBlock s) ∧
    (2 * s + 1) ^ 2 < Module.finrank ℂ (RacahBlock s)

theorem theorem_3_concrete_witness_s6 :
    pellSpin 1 = 6 ∧ pellInter 1 = 7 ∧
    χ_racah_block 1 (le_refl 1) (rbA 6) = 56 ∧
    χ_racah_block 1 (le_refl 1) (rbB 6) = 56 ∧
    χ_racah_block 1 (le_refl 1) (rbC 6) = 42 ∧
    ¬ Function.Injective (φ_racah_block 6) ∧
    ¬ Function.Injective (φ_racah_full 12 12 12) ∧
    169 < Module.finrank ℂ (RacahBlock 6)
```

### Theorem 4 (Exact Casimir Repair `(4.17)` at All Non-Roots of Unity & `j = 7/2` Separation)

```lean
theorem theorem_4_exact_casimir_repair {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    Function.Bijective (φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk)

theorem theorem_4_separation_conjecture_4_1_vs_4_2 :
    ∃ (q : ℝ) (hq : 1 < q),
      (6531 / 5000 : ℝ) < q ∧ q < (130621 / 100000 : ℝ) ∧
      Function.Bijective (φ_aw_full (notRootOfUnity_realUnits hq) 7 7 7) ∧
      ¬ Function.Injective
          (φ_aw_block (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3)) ∧
      64 < Module.finrank ℂ (AWBlock ℂ (realUnits hq) 7 7 7 7) ∧
      Function.Bijective
          (φ_aw_repaired (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3))

theorem theorem_4_concrete_repair_spin_half :
    let hq2 : (1 : ℝ) < 2 := by norm_num
    blockDim 1 1 1 1 = 2 ∧
    Function.Bijective
      (φ_aw_repaired (notRootOfUnity_realUnits hq2) 1 1 1 1 (equal_spin_mem_totalSpins 1))

theorem theorem_4_concrete_repair_spin_one :
    let hq2 : (1 : ℝ) < 2 := by norm_num
    blockDim 2 2 2 2 = 3 ∧
    Function.Bijective
      (φ_aw_repaired (notRootOfUnity_realUnits hq2) 2 2 2 2 (equal_spin_mem_totalSpins 2))
```

---

## 6. Verbatim `#print axioms` Output & Clean Rebuild Log

After `rm -rf .lake/build`, running `LEAN_NUM_THREADS=2 lake build CrampeVinetZaimi --offline` (`252.46s`, `2,280` jobs) followed by `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean` (`3.60s`) exited with code `0`, `0` errors, and `0` warnings:

```text
Build completed successfully (2280 jobs).
'CrampeVinetZaimi.theorem_1_generic_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.theorem_1_generic_cofinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.theorem_1_concrete_spin_half_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.theorem_2_quantum_conjecture_4_2_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.theorem_2_concrete_witness_m3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.theorem_3_classical_racah_conjecture_2_1_disproof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CrampeVinetZaimi.theorem_3_concrete_witness_s6' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.theorem_4_exact_casimir_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.theorem_4_separation_conjecture_4_1_vs_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.theorem_4_concrete_repair_spin_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.theorem_4_concrete_repair_spin_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.crampe_vinet_zaimi_theorem_1_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.crampe_vinet_zaimi_theorem_1_cofinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.awBlock_bijective_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.awFull_bijective_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.crampe_vinet_zaimi_theorem_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.awBlock_character_casimir_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.crampe_poulain_dandecy_vinet_theorem_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.racah_spin6_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.awBlockRepairedEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrampeVinetZaimi.crampe_vinet_zaimi_separation_j72' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Concrete non-vacuity checks compiled inside `scripts/Audit.lean`:
- **Classical Racah `s = 6` (`n = 3`, `x = 7`):** `χ(A) = χ(B) = 56`, `χ(C) = 42`, `¬ Injective φ_racah_block 6`, `¬ Injective φ_racah_full 12 12 12`, `169 < finrank ℂ (RacahBlock 6)`.
- **Quantum `m = 3` (`j = 7/2`, `Mat_8(ℂ)`):** `q ∈ (6531/5000, 130621/100000)` with 1D character `χ(A) = χ_8`, explicit Casimir discrepancy `χ(Ω) ≠ Ω_val`, `¬ Injective φ_aw_block`, `64 < finrank ℂ (AWBlock ℂ q 7 7 7 7)`, while `φ_aw_full` (Conjecture 4.1) and `φ_aw_repaired` (Theorem 4 repair) are simultaneously bijective.
- **Small-spin Casimir repairs at `q = 2`:** `blockDim 1 1 1 1 = 2` (`j = 1/2`) and `blockDim 2 2 2 2 = 3` (`j = 1`) with `Bijective φ_aw_repaired`.
- **Generic `RatFunc ℂ` check at `j = 1/2`:** `Bijective φ_aw_full` and `Bijective φ_aw_block` over `ℂ(q)`.

---

## 7. Reusable Algebra Infrastructure (`AlgebraCore.lean`)

`CrampeVinetZaimi/AlgebraCore.lean` (2,052 LOC) is strictly domain-agnostic and contains zero references to Askey-Wilson, Racah, or spin-chain terminology. It organizes the shared algebraic engine into seven sections:

1. Two-sided ideal quotient lifting and finite-dimensional dimension bounds (`TwoSidedIdeal.lift`, `bijective_of_surjective_of_finrank_le`).
2. Split square-free polynomials and Lagrange spectral idempotents (`splitPoly`, `lagrangeIdem`).
3. Peirce corners and central block decomposition (`PeirceCorner`, `centralBlockEquiv`).
4. Matrix units and the Wedderburn-Peirce corner isomorphism (`MatrixUnits`, `cornerMatrixEquiv`).
5. Monotone path algebras with central backtracks (`PathData`, `toMatrixUnits`, `pathSpan_isSubalgebra`).
6. Dual-number idempotent trace lemma (`trace_first_order_eq_zero_of_idempotent`, `eq_zero_of_sq_zero_of_matrix_splitPoly`).
7. Tridiagonal matrix primitives and character obstruction (`tridiagMatrix`, `charpoly_of_darboux_factorization`, `tridiag_charpoly_eq_of_prod_eq`, `tridiag_surjective_of_distinct_diag`, `tridiag_trace_mem_subset_sum`, `finrank_matrix_add_one_le_of_character`, `prod_surjective_of_pi_matrix_character`).

Across the downstream Askey-Wilson and Racah modules, 74 of 80 named declarations (92.5%; 83 of 89 including the 9 `PeirceCorner` typeclass instances, or 93.3%) and 1,923 of 1,994 declaration-span LOC (96.4%) of `AlgebraCore.lean` are actively exercised.
