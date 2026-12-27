module

public import CrampeVinetZaimi.ClassicalRacah
public import CrampeVinetZaimi.BlockStructure
public import CrampeVinetZaimi.QuantumCounterexample
public import CrampeVinetZaimi.GenericTheorem

@[expose] public section

/-!
# MainTheorems: Unified Headline Theorems for the Askey-Wilson and Racah Centralizer Conjectures

This module collects the four headline theorems and concrete non-vacuity witnesses settling:
- Conjectures 4.1 and 4.2 of N. Crampe, L. Vinet, and M. Zaimi,
  *Ann. Henri Poincare* **22** (2021), 3499-3528 (`arXiv:2008.04905`), and
- Conjecture 2.1 of N. Crampe, L. Poulain d'Andecy, and L. Vinet,
  *Trans. Amer. Math. Soc.* **373** (2020), 1907-1932 (`arXiv:1905.06346`).

All four theorems are proved unconditionally over literal `FreeAlgebra` quotient presentations
using only the standard Lean 4 kernel foundations `[propext, Classical.choice, Quot.sound]`.
-/

namespace CrampeVinetZaimi

/-! ## Theorem 1: Generic Presentations of Conjectures 4.1 and 4.2 -/

/-- **Theorem 1 (Part A: Rational Function Field `ℂ(q)` = `RatFunc ℂ`):**
Over `RatFunc ℂ` with the indeterminate quantum parameter `qRF`, BOTH Conjecture 4.1 (`AWFull`)
and Conjecture 4.2 (`AWBlock`) hold unconditionally for every triple of spins `(tj₁, tj₂, tj₃)`. -/
theorem theorem_1_generic_ratFunc (tj₁ tj₂ tj₃ : ℕ) :
    Function.Bijective (φ_aw_full notRootOfUnity_qRF tj₁ tj₂ tj₃) ∧
    (∀ tk (hk : tk ∈ totalSpins tj₁ tj₂ tj₃),
      Function.Bijective (φ_aw_block notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk)) :=
  crampe_vinet_zaimi_theorem_1_ratFunc tj₁ tj₂ tj₃

/-- **Theorem 1 (Part B: Co-Finite Complex Non-Roots of Unity):**
For every triple of spins `(tj₁, tj₂, tj₃)`, there is an explicit finite exceptional set
`badSet tj₁ tj₂ tj₃ : Finset ℂ` such that for every complex non-root of unity `q : ℂˣ` with
`(q : ℂ) ∉ badSet tj₁ tj₂ tj₃`, BOTH Conjecture 4.1 (`AWFull`) and Conjecture 4.2 (`AWBlock`)
hold unconditionally. -/
theorem theorem_1_generic_cofinite (tj₁ tj₂ tj₃ : ℕ)
    {q : ℂˣ} (hq : NotRootOfUnity q) (hgood : (q : ℂ) ∉ badSet tj₁ tj₂ tj₃) :
    Function.Bijective (φ_aw_full hq tj₁ tj₂ tj₃) ∧
    (∀ tk (hk : tk ∈ totalSpins tj₁ tj₂ tj₃),
      Function.Bijective (φ_aw_block hq tj₁ tj₂ tj₃ tk hk)) :=
  crampe_vinet_zaimi_theorem_1_cofinite tj₁ tj₂ tj₃ hq hgood

/-- Concrete non-vacuity witness for Theorem 1 (`j₁ = j₂ = j₃ = k = 1/2`, `blockDim = 2`)
over `RatFunc ℂ`. -/
theorem theorem_1_concrete_spin_half_ratFunc :
    1 ∈ totalSpins 1 1 1 ∧
    blockDim 1 1 1 1 = 2 ∧
    Function.Bijective (φ_aw_full notRootOfUnity_qRF 1 1 1) ∧
    Function.Bijective
      (φ_aw_block notRootOfUnity_qRF 1 1 1 1 (equal_spin_mem_totalSpins 1)) := by
  have h1 := theorem_1_generic_ratFunc 1 1 1
  exact ⟨equal_spin_mem_totalSpins 1, by decide, h1.1,
    h1.2 1 (equal_spin_mem_totalSpins 1)⟩

/-! ## Theorem 2: Infinite-Family Disproof of Quantum Conjecture 4.2 at Real `q > 1` -/

/-- **Theorem 2 (Quantum Askey-Wilson Conjecture 4.2 Infinite-Family Disproof):**
For every integer `m ≥ 3`, there exists a positive real `q > 1` (hence a non-root of unity
in `ℂˣ`) at which the equal-spin `j₁ = j₂ = j₃ = m + 1/2`, total-spin `k = m + 1/2` block
of Definition 4.2 admits a 1-dimensional character above `Mat_{2m+2}(ℂ)`, so `φ_aw_block` is
NOT injective and `(2 * m + 2)^2 < Module.finrank ℂ (AWBlock ℂ q (2m+1) (2m+1) (2m+1) (2m+1))`. -/
theorem theorem_2_quantum_conjecture_4_2_disproof (m : ℕ) (hm : 3 ≤ m) :
    ∃ (q : ℝ) (hq : 1 < q),
      let qU := realUnits hq
      let hnu := notRootOfUnity_realUnits hq
      let tj := 2 * m + 1
      let hk := equal_halfint_mem_totalSpins m
      blockDim tj tj tj tj = 2 * m + 2 ∧
      (∃ χ : AWBlock ℂ qU tj tj tj tj →ₐ[ℂ] ℂ, χ (awbA ℂ qU tj tj tj tj) = chi qU (2 * m + 2)) ∧
      ¬ Function.Injective (φ_aw_block hnu tj tj tj tj hk) ∧
      (2 * m + 2) ^ 2 < Module.finrank ℂ (AWBlock ℂ qU tj tj tj tj) :=
  crampe_vinet_zaimi_theorem_2 m hm

/-- Concrete first quantum witness (`m = 3`, `j₁ = j₂ = j₃ = k = 7/2`, `Mat_8(ℂ)`):
existence of `q ∈ (6531/5000, 130621/100000)` with 1D character, explicit Casimir discrepancy
`χ(Ω) ≠ Ω_val`, non-injective `φ_aw_block`, and `64 < finrank ℂ (AWBlock ℂ q 7 7 7 7)`. -/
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
      64 < Module.finrank ℂ (AWBlock ℂ (realUnits hq) 7 7 7 7) := by
  obtain ⟨q, hl, hh, hroot⟩ := exists_j72_root
  have hq : 1 < q := by linarith
  have hnu := notRootOfUnity_realUnits hq
  let qU := realUnits hq
  have hrootC : chi qU (2 * 3 + 2) ^ 2 + T qU * chi qU (2 * 3 + 2) - 2 * chi qU (2 * 3 + 1) ^ 2 = 0 := by
    rw [chi_realUnits hq (2 * 3 + 2), T_realUnits hq, chi_realUnits hq (2 * 3 + 1)]
    exact_mod_cast hroot
  let χ := awBlock_character hnu 3 hrootC
  have hχA : χ (awbA ℂ qU 7 7 7 7) = chi qU 8 := by
    change FreeAlgebra.lift ℂ (fun _ : Fin 4 => chi qU 8) (awGenA ℂ) = chi qU 8
    simp [awGenA]
  have hχB : χ (awbB ℂ qU 7 7 7 7) = chi qU 8 := by
    change FreeAlgebra.lift ℂ (fun _ : Fin 4 => chi qU 8) (awGenB ℂ) = chi qU 8
    simp [awGenB]
  have hχD : χ (awbD ℂ qU 7 7 7 7) = chi qU 8 := by
    change FreeAlgebra.lift ℂ (fun _ : Fin 4 => chi qU 8) (awGenD ℂ) = chi qU 8
    simp [awGenD]
  have hdisc : χ (awOmega qU (awA0 qU 7 7 7 7) (awB0 qU 7 7 7 7) (awC0 qU 7 7 7 7)
      (awbA ℂ qU 7 7 7 7) (awbB ℂ qU 7 7 7 7) (awbD ℂ qU 7 7 7 7)) ≠ awOmegaVal qU 7 7 7 7 := by
    intro heq
    have hmap : χ (awOmega qU (awA0 qU 7 7 7 7) (awB0 qU 7 7 7 7) (awC0 qU 7 7 7 7)
        (awbA ℂ qU 7 7 7 7) (awbB ℂ qU 7 7 7 7) (awbD ℂ qU 7 7 7 7)) =
        awOmega qU (awA0 qU 7 7 7 7) (awB0 qU 7 7 7 7) (awC0 qU 7 7 7 7)
          (chi qU 8) (chi qU 8) (chi qU 8) := by
      simp only [awOmega, map_add, map_sub, map_mul, map_smul, hχA, hχB, hχD]
    rw [hmap] at heq
    have hd := awBlock_character_casimir_discrepancy 3 hrootC
    dsimp only at hd
    rw [heq, sub_self, mul_zero] at hd
    have hX_ne_T : chi qU 8 - T qU ≠ 0 := by
      intro h0
      have h0' : chi qU 8 = chi qU 0 := sub_eq_zero.mp h0
      exact (by omega : (8 : ℕ) ≠ 0) (chi_injective hnu h0')
    have hX_gt_2 : (2 : ℝ) < chiR q 8 := chiR_gt_two hq 8
    have hX2_ne : chi qU 8 ^ 2 - 4 ≠ 0 := by
      rw [chi_realUnits hq 8]
      intro h0
      have hR : chiR q 8 ^ 2 - 4 = 0 := by exact_mod_cast h0
      nlinarith
    have hrhs_ne : -((chi qU 8 - T qU) ^ 2) * (chi qU 8 ^ 2 - 4) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hX_ne_T)) hX2_ne
    exact hrhs_ne hd.symm
  obtain ⟨_, hninj, hgt⟩ := awBlock_counterexample_of_root (m := 3) hq hroot
  exact ⟨q, hq, hl, hh, ⟨χ, hχA, hdisc⟩, hninj, by simpa using hgt⟩

/-! ## Theorem 3: Infinite-Family Disproof of Classical Racah Conjecture 2.1 -/

/-- **Theorem 3 (Classical Racah Conjecture 2.1 Infinite-Family Disproof):**
For every odd integer `n ≥ 3`, defining `(4s + 2) + (2x + 1)√3 = (2 + √3)^n`, both `s` and `x`
are positive integers (`s ≥ 6, x ≥ 7`), the literal Conjecture 2.1 Racah quotient and its
total-spin-`s` block possess a 1D character above `Mat_{2s+1}(ℂ)`, hence the canonical Casimir
map is NOT injective and `(2s + 1)^2 < Module.finrank ℂ (RacahBlock s)`. -/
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
    (2 * s + 1) ^ 2 < Module.finrank ℂ (RacahBlock s) :=
  crampe_poulain_dandecy_vinet_theorem_3 n hn3 hodd

/-- Concrete first classical witness (`n = 3`, `(s, x) = (6, 7)`, `Mat_{13}(ℂ)`). -/
theorem theorem_3_concrete_witness_s6 :
    pellSpin 1 = 6 ∧ pellInter 1 = 7 ∧
    χ_racah_block 1 (le_refl 1) (rbA 6) = 56 ∧
    χ_racah_block 1 (le_refl 1) (rbB 6) = 56 ∧
    χ_racah_block 1 (le_refl 1) (rbC 6) = 42 ∧
    ¬ Function.Injective (φ_racah_block 6) ∧
    ¬ Function.Injective (φ_racah_full 12 12 12) ∧
    169 < Module.finrank ℂ (RacahBlock 6) :=
  racah_spin6_counterexample

/-! ## Theorem 4: Exact Casimir Repair (4.17) and `j = 7/2` Separation -/

/-- **Theorem 4 (Part 1: Exact Casimir Repair at ALL Non-Roots of Unity):**
Over any field `K`, for every non-root of unity `q : Kˣ` and every admissible quadruple of
spins `(tj₁, tj₂, tj₃, tk)`, adjoining the Askey-Wilson Casimir relation `(4.17)` to
Definition 4.2 gives an exact `K`-algebra isomorphism
`AWBlockRepaired K q tj₁ tj₂ tj₃ tk ≃ₐ[K] Mat_{d_k}(K)`. -/
theorem theorem_4_exact_casimir_repair {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    Function.Bijective (φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk) :=
  awBlockRepaired_bijective hq tj₁ tj₂ tj₃ tk hk

/-- **Theorem 4 (Part 2: Explicit `j = 7/2` Separation of Conjecture 4.1 vs Conjecture 4.2):**
There exists a positive real `q ∈ (6531/5000, 130621/100000)` at which, for three spin-`7/2`
factors (`tj₁ = tj₂ = tj₃ = 7`):
1. Conjecture 4.1 HOLDS (`φ_aw_full` is bijective),
2. Conjecture 4.2 FAILS in the `k = 7/2` block (`φ_aw_block` is NOT injective, `64 < finrank`),
3. Adjoining the Casimir relation `(4.17)` REPAIRS the same block (`φ_aw_repaired` is bijective). -/
theorem theorem_4_separation_conjecture_4_1_vs_4_2 :
    ∃ (q : ℝ) (hq : 1 < q),
      (6531 / 5000 : ℝ) < q ∧ q < (130621 / 100000 : ℝ) ∧
      Function.Bijective (φ_aw_full (notRootOfUnity_realUnits hq) 7 7 7) ∧
      ¬ Function.Injective
          (φ_aw_block (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3)) ∧
      64 < Module.finrank ℂ (AWBlock ℂ (realUnits hq) 7 7 7 7) ∧
      Function.Bijective
          (φ_aw_repaired (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3)) := by
  obtain ⟨q, hq, hl, hh, hfull, hninj, hdim⟩ := crampe_vinet_zaimi_separation_j72
  exact ⟨q, hq, hl, hh, hfull, hninj, hdim,
    awBlockRepaired_bijective (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3)⟩

/-- Concrete non-vacuity witness for Theorem 4 (`j₁ = j₂ = j₃ = k = 1/2` at `q = 2 ∈ ℂˣ`, `Mat_2(ℂ)`). -/
theorem theorem_4_concrete_repair_spin_half :
    let hq2 : (1 : ℝ) < 2 := by norm_num
    blockDim 1 1 1 1 = 2 ∧
    Function.Bijective
      (φ_aw_repaired (notRootOfUnity_realUnits hq2) 1 1 1 1 (equal_spin_mem_totalSpins 1)) := by
  exact ⟨by decide, awBlockRepaired_bijective (notRootOfUnity_realUnits (by norm_num : (1 : ℝ) < 2))
    1 1 1 1 (equal_spin_mem_totalSpins 1)⟩

/-- Concrete non-vacuity witness for Theorem 4 (`j₁ = j₂ = j₃ = k = 1` at `q = 2 ∈ ℂˣ`, `Mat_3(ℂ)`). -/
theorem theorem_4_concrete_repair_spin_one :
    let hq2 : (1 : ℝ) < 2 := by norm_num
    blockDim 2 2 2 2 = 3 ∧
    Function.Bijective
      (φ_aw_repaired (notRootOfUnity_realUnits hq2) 2 2 2 2 (equal_spin_mem_totalSpins 2)) := by
  exact ⟨by decide, awBlockRepaired_bijective (notRootOfUnity_realUnits (by norm_num : (1 : ℝ) < 2))
    2 2 2 2 (equal_spin_mem_totalSpins 2)⟩

end CrampeVinetZaimi
