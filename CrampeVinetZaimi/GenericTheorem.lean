module

public import CrampeVinetZaimi.GenericBlock
public import CrampeVinetZaimi.GenericFull
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# GenericTheorem: Theorem 1 over `ℂ(q)` (`RatFunc ℂ`) and Co-Finite Complex Non-Roots of Unity

This module proves **Theorem 1** of the campaign unconditionally with zero external axioms:

1. **Function field `ℂ(q)` (`crampe_vinet_zaimi_theorem_1_ratFunc`):**
   Over `RatFunc ℂ` with the indeterminate unit `qRF := RatFunc.X`, BOTH
   - Conjecture 4.1 (`φ_aw_full` is an isomorphism `AWFull (RatFunc ℂ) qRF tj₁ tj₂ tj₃ ≃ₐ ∀ k, Mat_{d_k}`), AND
   - Conjecture 4.2 (`φ_aw_block` is an isomorphism `AWBlock (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk ≃ₐ Mat_{d_k}`)
   hold for every spin triple `(tj₁, tj₂, tj₃)` and every admissible total spin `tk`.
2. **Co-finite complex non-roots of unity (`crampe_vinet_zaimi_theorem_1_cofinite`):**
   For every spin triple `(tj₁, tj₂, tj₃)`, there is an explicit finite set `badSet tj₁ tj₂ tj₃ : Finset ℂ`
   such that for every complex non-root of unity `q : ℂˣ` with `(q : ℂ) ∉ badSet tj₁ tj₂ tj₃`, BOTH
   Conjecture 4.1 AND Conjecture 4.2 hold.

Every scalar nonvanishing hypothesis required by `awBlock_bijective_of_generic` and
`awFull_bijective_of_generic` is reduced to a finite collection of explicit nonzero polynomials in `ℂ[X]`:
- `diffPoly`: distinctness of nonzero differences `χ_{k₁} - χ_{j₁}` (proved nonzero via `Polynomial.coeff`),
- `sValDiffPoly`: distinctness of backtrack parameters `sVal r` (proved nonzero by evaluating at
  the explicit root of unity `ζ = exp(2πi / (L + M₂))`),
- `traceSumPoly` and `traceSqPoly`: paired `(B, D)` trace obstruction at `lowA = 0` (proved nonzero
  purely via exact monic `Polynomial.natDegree` gaps).
-/

open scoped BigOperators
open Polynomial

namespace CrampeVinetZaimi

open AlgebraCore

/-! ## 1. Function Field Unit `qRF : (RatFunc ℂ)ˣ` and Uniform `ℂ[X]` Evaluation Bridge -/

section FunctionFieldBridge

/-- The indeterminate `q = X` as a unit in the rational function field `RatFunc ℂ` (`ℂ(q)`). -/
noncomputable def qRF : (RatFunc ℂ)ˣ :=
  Units.mk0 (algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X)
    (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)

theorem qRF_val : (qRF : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X := rfl

/-- `qRF` is not a root of unity in `RatFunc ℂ`. -/
theorem notRootOfUnity_qRF : NotRootOfUnity qRF := by
  intro n hn hpow
  rw [qRF_val, ← map_pow, ← map_one (algebraMap ℂ[X] (RatFunc ℂ))] at hpow
  have hX : (Polynomial.X : ℂ[X]) ^ n = 1 := RatFunc.algebraMap_injective ℂ hpow
  have hdeg := congrArg Polynomial.natDegree hX
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega

/-- Over `RatFunc ℂ`, evaluating `P : ℂ[X]` at `qRF` agrees with `algebraMap ℂ[X] (RatFunc ℂ) P`. -/
theorem aeval_qRF_eq_algebraMap (P : ℂ[X]) :
    Polynomial.aeval (qRF : RatFunc ℂ) P = algebraMap ℂ[X] (RatFunc ℂ) P := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, qRF_val]
    congr 1

/-- Nonzero polynomials `P : ℂ[X]` evaluate to nonzero elements at `qRF : (RatFunc ℂ)ˣ`. -/
theorem aeval_qRF_ne_zero {P : ℂ[X]} (hP : P ≠ 0) :
    Polynomial.aeval (qRF : RatFunc ℂ) P ≠ 0 := by
  rw [aeval_qRF_eq_algebraMap]
  exact RatFunc.algebraMap_ne_zero hP

/-- Nonzero polynomials `P : ℂ[X]` evaluate to nonzero elements at every `z ∉ P.roots.toFinset`. -/
theorem aeval_complex_ne_zero {P : ℂ[X]} (hP : P ≠ 0) {z : ℂ} (hz : z ∉ P.roots.toFinset) :
    Polynomial.aeval z P ≠ 0 := by
  change P.eval z ≠ 0
  intro h
  exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h))

end FunctionFieldBridge

/-! ## 2. Basic Cleared Laurent Polynomials and Evaluation Identities -/

section ClearedLaurent

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- Cleared `mu`: `muPoly N n = X^(N + n) + X^(N - n)` represents `q^N * mu q n` for `n ≤ N`. -/
noncomputable def muPoly (N n : ℕ) : ℂ[X] :=
  X ^ (N + n) + X ^ (N - n)

/-- Cleared `qBr`: `brPoly N n = X^(N + n) - X^(N - n)` represents `q^N * qBr q n` for `n ≤ N`. -/
noncomputable def brPoly (N n : ℕ) : ℂ[X] :=
  X ^ (N + n) - X ^ (N - n)

/-- Cleared `chi`: `chiPoly N n = muPoly N (n + 1)` represents `q^N * chi q n` for `n + 1 ≤ N`. -/
noncomputable def chiPoly (N n : ℕ) : ℂ[X] :=
  muPoly N (n + 1)

private theorem monic_X_pow_add_of_natDegree_lt {n : ℕ} {p : ℂ[X]} (hp : p.natDegree < n) :
    (X ^ n + p : ℂ[X]).Monic := by
  refine (Polynomial.monic_X_pow n).add_of_left ?_
  rw [Polynomial.degree_X_pow]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hp)

private theorem mu_sub_eq_mu_absDiff {K : Type*} [Field K] (q : Kˣ) (a b : ℕ) :
    mu q ((a : ℤ) - (b : ℤ)) = mu q (absDiff a b : ℤ) := by
  simp only [absDiff, Nat.max_def, Nat.min_def]
  split_ifs with h
  · rw [show (a : ℤ) - (b : ℤ) = -((b - a : ℕ) : ℤ) by omega, mu_neg]
  · rw [show (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) by omega]

theorem aeval_muPoly (q : Kˣ) {N n : ℕ} (hn : n ≤ N) :
    Polynomial.aeval (q : K) (muPoly N n) = (q : K) ^ N * mu q (n : ℤ) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  simp only [muPoly, mu, map_add, map_pow, Polynomial.aeval_X, zpow_natCast, zpow_neg]
  rw [mul_add, ← pow_add]
  congr 1
  have h1 : (q : K) ^ (N - n) = (q : K) ^ N * ((q : K) ^ n)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n hq0), ← pow_add, Nat.sub_add_cancel hn]
  exact h1

theorem aeval_brPoly (q : Kˣ) {N n : ℕ} (hn : n ≤ N) :
    Polynomial.aeval (q : K) (brPoly N n) = (q : K) ^ N * qBr q n := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  simp only [brPoly, qBr, qBrZ, map_sub, map_pow, Polynomial.aeval_X, zpow_natCast, zpow_neg]
  rw [mul_sub, ← pow_add]
  congr 1
  have h1 : (q : K) ^ (N - n) = (q : K) ^ N * ((q : K) ^ n)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n hq0), ← pow_add, Nat.sub_add_cancel hn]
  exact h1

theorem aeval_chiPoly (q : Kˣ) {N n : ℕ} (hn : n + 1 ≤ N) :
    Polynomial.aeval (q : K) (chiPoly N n) = (q : K) ^ N * chi q n := by
  simpa [chiPoly, chi, Nat.cast_add, Nat.cast_one] using aeval_muPoly q hn

theorem muPoly_monic {N n : ℕ} (hn : 0 < n) (hle : n ≤ N) : (muPoly N n).Monic :=
  monic_X_pow_add_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; omega)

theorem muPoly_natDegree {N n : ℕ} (hn : 0 < n) (hle : n ≤ N) :
    (muPoly N n).natDegree = N + n := by
  have hlt : (X ^ (N - n) : ℂ[X]).natDegree < (X ^ (N + n) : ℂ[X]).natDegree := by
    simp only [Polynomial.natDegree_X_pow]; omega
  rw [muPoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem chiPoly_monic {N n : ℕ} (hle : n + 1 ≤ N) : (chiPoly N n).Monic :=
  muPoly_monic (by omega) hle

theorem chiPoly_natDegree {N n : ℕ} (hle : n + 1 ≤ N) :
    (chiPoly N n).natDegree = N + n + 1 := by
  have h := muPoly_natDegree (N := N) (n := n + 1) (by omega) hle
  simpa [chiPoly, add_assoc] using h

end ClearedLaurent

/-! ## 3. Condition (H3): Distinct Nonzero Differences `χ_{k₁} - χ_{j₁}` -/

section DiffPoly

/-- Cleared `ℂ[X]` polynomial for `(χ_{k₁} - χ_{j₁}) - (χ_{k₂} - χ_{j₂})`. -/
noncomputable def diffPoly (k₁ j₁ k₂ j₂ : ℕ) : ℂ[X] :=
  let M := max (max k₁ j₁) (max k₂ j₂) + 1
  (chiPoly M k₁ - chiPoly M j₁) - (chiPoly M k₂ - chiPoly M j₂)

theorem aeval_diffPoly {K : Type*} [Field K] [Algebra ℂ K] (q : Kˣ) (k₁ j₁ k₂ j₂ : ℕ) :
    Polynomial.aeval (q : K) (diffPoly k₁ j₁ k₂ j₂) =
      (q : K) ^ (max (max k₁ j₁) (max k₂ j₂) + 1) *
        ((chi q k₁ - chi q j₁) - (chi q k₂ - chi q j₂)) := by
  simp only [diffPoly, map_sub]
  rw [aeval_chiPoly q (by omega), aeval_chiPoly q (by omega),
    aeval_chiPoly q (by omega), aeval_chiPoly q (by omega)]
  ring

theorem diffPoly_ne_zero {k₁ j₁ k₂ j₂ : ℕ} (h1 : k₁ ≠ j₁) (h2 : ¬(k₁ = k₂ ∧ j₁ = j₂)) :
    diffPoly k₁ j₁ k₂ j₂ ≠ 0 := by
  let M := max (max k₁ j₁) (max k₂ j₂) + 1
  have hcoeff : ∀ n : ℕ, (diffPoly k₁ j₁ k₂ j₂).coeff (M + n + 1) =
      (if k₁ = n then (1 : ℂ) else 0) - (if j₁ = n then 1 else 0) -
      ((if k₂ = n then 1 else 0) - (if j₂ = n then 1 else 0)) := by
    intro n
    have hchi_c : ∀ a : ℕ, a + 1 ≤ M →
        (chiPoly M a).coeff (M + n + 1) = if a = n then (1 : ℂ) else 0 := by
      intro a ha
      simp only [chiPoly, muPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow]
      have hne_neg : M + n + 1 ≠ M - (a + 1) := by omega
      rw [ite_eq_right hne_neg, add_zero]
      by_cases h : a = n
      · subst h; rw [ite_eq_left (by omega), ite_eq_left rfl]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    simp only [diffPoly, Polynomial.coeff_sub]
    rw [hchi_c k₁ (by omega), hchi_c j₁ (by omega), hchi_c k₂ (by omega), hchi_c j₂ (by omega)]
  intro h0
  by_cases hk : k₁ = k₂
  · have hj : j₁ ≠ j₂ := fun h => h2 ⟨hk, h⟩
    have hc := hcoeff j₁
    rw [h0, Polynomial.coeff_zero, ite_eq_right h1, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right hj.symm] at hc
    norm_num at hc
  · have hc := hcoeff k₁
    rw [h0, Polynomial.coeff_zero, ite_eq_left rfl, ite_eq_right h1.symm, ite_eq_right (Ne.symm hk)] at hc
    split_ifs at hc <;> norm_num at hc

end DiffPoly

/-! ## 4. Condition (H1): Distinct Backtrack Parameters `sVal r` -/

section SValDiffPoly

/-- Cleared `awP4` polynomial representing `q^(2*N) * awP4 q a b M`. -/
noncomputable def p4Poly (N a b M : ℕ) : ℂ[X] :=
  (muPoly N (a + b + 2) - muPoly N M) * (muPoly N M - muPoly N (absDiff a b))

theorem aeval_p4Poly {K : Type*} [Field K] [Algebra ℂ K] (q : Kˣ) {N a b M : ℕ}
    (h1 : a + b + 2 ≤ N) (h2 : M ≤ N) (h3 : absDiff a b ≤ N) :
    Polynomial.aeval (q : K) (p4Poly N a b M) = (q : K) ^ (2 * N) * awP4 q a b (M : ℤ) := by
  simp only [p4Poly, map_mul, map_sub]
  rw [aeval_muPoly q h1, aeval_muPoly q h2, aeval_muPoly q h3]
  simp only [awP4, mu_sub_eq_mu_absDiff, Nat.cast_add, Nat.cast_ofNat]
  rw [show 2 * N = N + N by omega, pow_add]; ring

/-- Cleared `awRhoNum` polynomial representing `q^(4*N) * awRhoNum q tj₁ tj₂ tj₃ tk M`. -/
noncomputable def rhoNumPoly (N tj₁ tj₂ tj₃ tk M : ℕ) : ℂ[X] :=
  p4Poly N tj₁ tj₂ M * p4Poly N tj₃ tk M

theorem aeval_rhoNumPoly {K : Type*} [Field K] [Algebra ℂ K] (q : Kˣ) {N tj₁ tj₂ tj₃ tk M : ℕ}
    (h1 : tj₁ + tj₂ + 2 ≤ N) (h2 : tj₃ + tk + 2 ≤ N) (h3 : M ≤ N)
    (h4 : absDiff tj₁ tj₂ ≤ N) (h5 : absDiff tj₃ tk ≤ N) :
    Polynomial.aeval (q : K) (rhoNumPoly N tj₁ tj₂ tj₃ tk M) =
      (q : K) ^ (4 * N) * awRhoNum q tj₁ tj₂ tj₃ tk (M : ℤ) := by
  simp only [rhoNumPoly, map_mul, awRhoNum]
  rw [aeval_p4Poly q h1 h3 h4, aeval_p4Poly q h2 h3 h5]
  rw [show 4 * N = 2 * N + 2 * N by omega, pow_add]; ring

/-- Cleared `ℂ[X]` polynomial for `sVal r₁ - sVal r₂`. -/
noncomputable def sValDiffPoly (tj₁ tj₂ tj₃ tk r₁ r₂ : ℕ) : ℂ[X] :=
  let lo := lowA tj₁ tj₂ tj₃ tk
  let M₁ := lo + 2 * r₁ + 2
  let M₂ := lo + 2 * r₂ + 2
  let N := max (max (tj₁ + tj₂ + 2) (tj₃ + tk + 2)) (max M₁ M₂) + 1
  rhoNumPoly N tj₁ tj₂ tj₃ tk M₁ * (brPoly N M₂) ^ 2 -
    rhoNumPoly N tj₁ tj₂ tj₃ tk M₂ * (brPoly N M₁) ^ 2

theorem aeval_sValDiffPoly {K : Type*} [Field K] [Algebra ℂ K] (q : Kˣ)
    (tj₁ tj₂ tj₃ tk r₁ r₂ : ℕ) :
    let lo := lowA tj₁ tj₂ tj₃ tk
    let M₁ := lo + 2 * r₁ + 2
    let M₂ := lo + 2 * r₂ + 2
    let N := max (max (tj₁ + tj₂ + 2) (tj₃ + tk + 2)) (max M₁ M₂) + 1
    Polynomial.aeval (q : K) (sValDiffPoly tj₁ tj₂ tj₃ tk r₁ r₂) =
      (q : K) ^ (6 * N) *
        (awRhoNum q tj₁ tj₂ tj₃ tk (M₁ : ℤ) * qBr q M₂ ^ 2 -
         awRhoNum q tj₁ tj₂ tj₃ tk (M₂ : ℤ) * qBr q M₁ ^ 2) := by
  dsimp only
  let lo := lowA tj₁ tj₂ tj₃ tk
  let M₁ := lo + 2 * r₁ + 2
  let M₂ := lo + 2 * r₂ + 2
  let N := max (max (tj₁ + tj₂ + 2) (tj₃ + tk + 2)) (max M₁ M₂) + 1
  have hab1 : absDiff tj₁ tj₂ ≤ N := by simp only [N, absDiff, Nat.max_def, Nat.min_def]; split_ifs <;> omega
  have hab2 : absDiff tj₃ tk ≤ N := by simp only [N, absDiff, Nat.max_def, Nat.min_def]; split_ifs <;> omega
  simp only [sValDiffPoly, map_sub, map_mul, map_pow]
  rw [aeval_rhoNumPoly q (by omega) (by omega) (by omega) hab1 hab2,
    aeval_rhoNumPoly q (by omega) (by omega) (by omega) hab1 hab2,
    aeval_brPoly q (by omega), aeval_brPoly q (by omega)]
  have h6 : (q : K) ^ (6 * N) = (q : K) ^ (4 * N) * ((q : K) ^ N) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [h6]; ring

/-- Primitive root-of-unity non-vanishing: `exp(2πi / D)^m ≠ 1` for `0 < m < D`. -/
private theorem exp_two_pi_I_div_pow_ne_one {D m : ℕ} (hm0 : 0 < m) (hmD : m < D) :
    (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) ^ m ≠ 1 := by
  rw [← Complex.exp_natCast_mul]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
      Complex.I_ne_zero
  have hrat : (m : ℂ) / (D : ℂ) = (k : ℂ) := by
    have h1 : ((m : ℂ) / (D : ℂ)) * (2 * Real.pi * Complex.I) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        ((m : ℂ) / (D : ℂ)) * (2 * Real.pi * Complex.I)
            = (m : ℂ) * (2 * Real.pi * Complex.I / (D : ℂ)) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
    exact mul_right_cancel₀ h2piI h1
  have hmul : (m : ℂ) = (k : ℂ) * (D : ℂ) := (div_eq_iff hD_ne).mp hrat
  have hZ : (m : ℤ) = k * (D : ℤ) := by
    have hcast : ((m : ℤ) : ℂ) = ((k * (D : ℤ) : ℤ) : ℂ) := by push_cast; exact hmul
    exact Int.cast_injective hcast
  have hk_pos : 0 < k := by nlinarith
  nlinarith

/-- Every distinct pair `r₁ < r₂` (`r₂ + 1 < blockDim`) gives a nonzero `sValDiffPoly`,
proved by evaluating at `ζ = exp(2πi / (L + M₂))` where `L = max (tj₁ + tj₂ + 2) (tj₃ + tk + 2)`. -/
theorem sValDiffPoly_ne_zero {tj₁ tj₂ tj₃ tk r₁ r₂ : ℕ}
    (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) (h12 : r₁ < r₂) (hr₂ : r₂ + 1 < blockDim tj₁ tj₂ tj₃ tk) :
    sValDiffPoly tj₁ tj₂ tj₃ tk r₁ r₂ ≠ 0 := by
  let lo := lowA tj₁ tj₂ tj₃ tk
  let hi := highA tj₁ tj₂ tj₃ tk
  let M₁ := lo + 2 * r₁ + 2
  let M₂ := lo + 2 * r₂ + 2
  let L := max (tj₁ + tj₂ + 2) (tj₃ + tk + 2)
  have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
  have hev := highA_sub_lowA_even hk
  have hM₂_le_hi : M₂ ≤ hi := by
    simp only [blockDim, lo, hi, M₂] at hr₂ ⊢; omega
  have hhi_lt_L : hi < L := by
    simp only [hi, highA, L]; omega
  have hD_pos : 0 < L + M₂ := by omega
  let ζC : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((L + M₂ : ℕ) : ℂ))
  have hζ_ne : ζC ≠ 0 := Complex.exp_ne_zero _
  let ζ : ℂˣ := Units.mk0 ζC hζ_ne
  have hζ_pow : ζC ^ (L + M₂) = 1 := by
    simp only [ζC, ← Complex.exp_natCast_mul]
    have hD_ne : ((L + M₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((L + M₂ : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((L + M₂ : ℕ) : ℂ)) =
        2 * Real.pi * Complex.I := by field_simp [hD_ne]
    rw [hmul]; exact Complex.exp_two_pi_mul_I
  -- Helper: `mu ζ a - mu ζ b ≠ 0` whenever `a ≠ b` and `0 < a + b < L + M₂`.
  have hmu_ne : ∀ a b : ℕ, a ≠ b → 0 < a + b → a + b < L + M₂ →
      mu ζ (a : ℤ) - mu ζ (b : ℤ) ≠ 0 := by
    intro a b hab hpos hlt h0
    have hfac : mu ζ (a : ℤ) - mu ζ (b : ℤ) =
        (ζC ^ a - ζC ^ b) * (1 - (ζC ^ (a + b))⁻¹) := by
      simp only [mu, ζ, Units.val_mk0, zpow_natCast, zpow_neg, pow_add]
      field_simp [hζ_ne]; ring
    rw [hfac, mul_eq_zero] at h0
    rcases h0 with h1 | h2
    · rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
      · have hpow1 : ζC ^ (b - a) = 1 := by
          have : ζC ^ a * ζC ^ (b - a) = ζC ^ a := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt_ab)]; exact (sub_eq_zero.mp h1).symm
          exact mul_left_cancel₀ (pow_ne_zero a hζ_ne) (by simpa using this)
        exact exp_two_pi_I_div_pow_ne_one (D := L + M₂) (m := b - a) (by omega) (by omega) hpow1
      · have hpow1 : ζC ^ (a - b) = 1 := by
          have : ζC ^ b * ζC ^ (a - b) = ζC ^ b := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt_ab)]; exact sub_eq_zero.mp h1
          exact mul_left_cancel₀ (pow_ne_zero b hζ_ne) (by simpa using this)
        exact exp_two_pi_I_div_pow_ne_one (D := L + M₂) (m := a - b) (by omega) (by omega) hpow1
    · have hpow1 : ζC ^ (a + b) = 1 := inv_eq_one.mp (sub_eq_zero.mp h2).symm
      exact exp_two_pi_I_div_pow_ne_one (D := L + M₂) (m := a + b) hpos hlt hpow1
  -- Show `awRhoNum ζ ... M₂ = 0` because `mu ζ L = mu ζ M₂`.
  have hmu_eq : mu ζ (L : ℤ) = mu ζ (M₂ : ℤ) := by
    have hL_inv : ζC ^ L = (ζC ^ M₂)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact hζ_pow)
    simp only [mu, ζ, Units.val_mk0, zpow_natCast, zpow_neg, hL_inv, inv_inv, add_comm]
  have hrho2_zero : awRhoNum ζ tj₁ tj₂ tj₃ tk (M₂ : ℤ) = 0 := by
    simp only [awRhoNum, awP4]
    by_cases hL : tj₃ + tk + 2 ≤ tj₁ + tj₂ + 2
    · have hLeq : L = tj₁ + tj₂ + 2 := max_eq_left hL
      rw [← show ((L : ℕ) : ℤ) = (tj₁ : ℤ) + tj₂ + 2 by omega, hmu_eq, sub_self, zero_mul, zero_mul]
    · have hLeq : L = tj₃ + tk + 2 := max_eq_right (by omega)
      rw [← show ((L : ℕ) : ℤ) = (tj₃ : ℤ) + tk + 2 by omega, hmu_eq, sub_self, zero_mul, mul_zero]
  -- Show `awRhoNum ζ ... M₁ ≠ 0` and `qBr ζ M₂ ≠ 0`.
  have hab1_le : absDiff tj₁ tj₂ ≤ lo := le_max_left _ _
  have hab2_le : absDiff tj₃ tk ≤ lo := le_max_right _ _
  have hrho1_ne : awRhoNum ζ tj₁ tj₂ tj₃ tk (M₁ : ℤ) ≠ 0 := by
    simp only [awRhoNum, awP4, mu_sub_eq_mu_absDiff]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
    · simpa only [Nat.cast_add, Nat.cast_ofNat] using
        hmu_ne (tj₁ + tj₂ + 2) M₁ (by simp only [hi, highA] at hM₂_le_hi; omega) (by omega)
          (by simp only [L]; omega)
    · exact hmu_ne M₁ (absDiff tj₁ tj₂) (by omega) (by omega) (by omega)
    · simpa only [Nat.cast_add, Nat.cast_ofNat] using
        hmu_ne (tj₃ + tk + 2) M₁ (by simp only [hi, highA] at hM₂_le_hi; omega) (by omega)
          (by simp only [L]; omega)
    · exact hmu_ne M₁ (absDiff tj₃ tk) (by omega) (by omega) (by omega)
  have hqbr2_ne : qBr ζ M₂ ≠ 0 := by
    intro h0
    simp only [qBr, qBrZ, ζ, Units.val_mk0, zpow_natCast, zpow_neg, sub_eq_zero] at h0
    have hpow2 : ζC ^ (2 * M₂) = 1 := by
      calc
        ζC ^ (2 * M₂) = ζC ^ M₂ * ζC ^ M₂ := by rw [two_mul, pow_add]
        _ = ζC ^ M₂ * (ζC ^ M₂)⁻¹ := by conv_lhs => rhs; rw [h0]
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hζ_ne)
    exact exp_two_pi_I_div_pow_ne_one (D := L + M₂) (m := 2 * M₂) (by omega) (by omega) hpow2
  -- Evaluate `sValDiffPoly` at `ζC`: nonzero!
  intro hP0
  have hev := aeval_sValDiffPoly ζ tj₁ tj₂ tj₃ tk r₁ r₂
  dsimp only at hev
  rw [hP0, map_zero] at hev
  change (0 : ℂ) = ζC ^ _ * (awRhoNum ζ tj₁ tj₂ tj₃ tk (M₁ : ℤ) * qBr ζ M₂ ^ 2 -
    awRhoNum ζ tj₁ tj₂ tj₃ tk (M₂ : ℤ) * qBr ζ M₁ ^ 2) at hev
  rw [hrho2_zero, zero_mul, sub_zero] at hev
  exact mul_ne_zero (pow_ne_zero _ hζ_ne) (mul_ne_zero hrho1_ne (pow_ne_zero 2 hqbr2_ne)) hev.symm

end SValDiffPoly

/-! ## 5. Condition (H2): Paired `(B, D)` Trace Obstruction at `lowA = 0` -/

section TraceObstructionPolys

/-- Monic denominator `den0 = X^2 + 1` representing `q * T q`. -/
noncomputable def den0 : ℂ[X] := X ^ 2 + 1

/-- Monic denominator `denI i = X^(4i+2) + X^(2i+2) + X^(2i) + 1` representing `q^(2i+1) * (chi (2i) + T)`. -/
noncomputable def denI (i : ℕ) : ℂ[X] :=
  X ^ (4 * i + 2) + X ^ (2 * i + 2) + X ^ (2 * i) + 1

/-- Combined denominator `Pden r = den0 * ∏_{i=1}^r denI i`. -/
noncomputable def Pden (r : ℕ) : ℂ[X] :=
  den0 * ∏ i ∈ Finset.Ico 1 (r + 1), denI i

noncomputable def PdenPos (r : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.Ico 1 (r + 1), denI i

noncomputable def PdenWithout (r i : ℕ) : ℂ[X] :=
  den0 * ∏ j ∈ (Finset.Ico 1 (r + 1)).erase i, denI j

private theorem den0_monic : den0.Monic :=
  monic_X_pow_add_of_natDegree_lt (by simp)

private theorem den0_natDegree : den0.natDegree = 2 := by
  have hlt : (1 : ℂ[X]).natDegree < (X ^ 2 : ℂ[X]).natDegree := by simp
  rw [den0, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem denI_monic {i : ℕ} (hi : 1 ≤ i) : (denI i).Monic := by
  have hlt : (X ^ (2 * i + 2) + X ^ (2 * i) + 1 : ℂ[X]).natDegree < 4 * i + 2 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (by simp))
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · simp; omega
    · simp; omega
  have hrew : denI i = X ^ (4 * i + 2) + (X ^ (2 * i + 2) + X ^ (2 * i) + 1) := by
    simp only [denI]; ring
  rw [hrew]
  exact monic_X_pow_add_of_natDegree_lt hlt

private theorem denI_natDegree {i : ℕ} (hi : 1 ≤ i) : (denI i).natDegree = 4 * i + 2 := by
  have hlt : (X ^ (2 * i + 2) + X ^ (2 * i) + 1 : ℂ[X]).natDegree <
      (X ^ (4 * i + 2) : ℂ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (by simp))
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · simp; omega
    · simp; omega
  have hrew : denI i = X ^ (4 * i + 2) + (X ^ (2 * i + 2) + X ^ (2 * i) + 1) := by
    simp only [denI]; ring
  rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem PdenPos_monic (r : ℕ) : (PdenPos r).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ hi => denI_monic (Finset.mem_Ico.mp hi).1

private theorem Pden_monic (r : ℕ) : (Pden r).Monic :=
  den0_monic.mul (PdenPos_monic r)

private theorem PdenWithout_monic {r i : ℕ} : (PdenWithout r i).Monic :=
  den0_monic.mul (Polynomial.monic_prod_of_monic _ _ fun _ hj =>
    denI_monic (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)).1)

private theorem Pden_eq_den0_mul_PdenPos (r : ℕ) : Pden r = den0 * PdenPos r := rfl

private theorem Pden_eq_PdenWithout_mul_denI {r i : ℕ} (hi : i ∈ Finset.Ico 1 (r + 1)) :
    Pden r = PdenWithout r i * denI i := by
  simp only [Pden, PdenWithout, mul_assoc, Finset.prod_erase_mul _ _ hi]

private theorem Pden_natDegree_eq_add_2 (r : ℕ) :
    (Pden r).natDegree = 2 + (PdenPos r).natDegree := by
  rw [Pden_eq_den0_mul_PdenPos, Polynomial.Monic.natDegree_mul den0_monic (PdenPos_monic r),
    den0_natDegree]

private theorem Pden_natDegree_eq_without {r i : ℕ} (hi : i ∈ Finset.Ico 1 (r + 1)) :
    (Pden r).natDegree = (PdenWithout r i).natDegree + (4 * i + 2) := by
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  rw [Pden_eq_PdenWithout_mul_denI hi,
    Polynomial.Monic.natDegree_mul PdenWithout_monic (denI_monic hi1), denI_natDegree hi1]

theorem aeval_den0 {K : Type*} [Field K] [Algebra ℂ K] (q : Kˣ) :
    Polynomial.aeval (q : K) den0 = (q : K) * T q := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  simp only [den0, T_eq, map_add, map_pow, map_one, Polynomial.aeval_X]
  field_simp [hq0]

theorem aeval_denI {K : Type*} [Field K] [Algebra ℂ K] (q : Kˣ) (i : ℕ) :
    Polynomial.aeval (q : K) (denI i) = (q : K) ^ (2 * i + 1) * (chi q (2 * i) + T q) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  simp only [denI, chi, mu, T_eq, map_add, map_pow, map_one, Polynomial.aeval_X, zpow_neg]
  have h1 : (q : K) ^ (((2 * i : ℕ) : ℤ) + 1) = (q : K) ^ (2 * i + 1) := by
    rw [← zpow_natCast]; congr 1
  rw [h1]
  have hpow : (q : K) ^ (4 * i + 2) = (q : K) ^ (2 * i + 1) * (q : K) ^ (2 * i + 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (q : K) ^ (2 * i + 2) = (q : K) ^ (2 * i + 1) * (q : K) := pow_succ _ _
  have hpow3 : (q : K) ^ (2 * i + 1) = (q : K) ^ (2 * i) * (q : K) := pow_succ _ _
  rw [hpow, hpow2, hpow3]
  field_simp [hq0]; ring

theorem aeval_Pden_ne_zero {K : Type*} [Field K] [Algebra ℂ K] {q : Kˣ} (hq : NotRootOfUnity q)
    (r : ℕ) : Polynomial.aeval (q : K) (Pden r) ≠ 0 := by
  simp only [Pden, map_mul, map_prod, aeval_den0]
  refine mul_ne_zero (mul_ne_zero q.ne_zero (T_ne_zero hq))
    (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
  rw [aeval_denI]
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  refine mul_ne_zero (pow_ne_zero _ q.ne_zero) ?_
  have hsq : chi q (2 * i) ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero hq (by omega)
  intro h0; apply hsq; linear_combination (chi q (2 * i) - T q) * h0

/-- Cleared numerator `chiAB a b = (X^(2a+2) + 1) * (X^(2b+2) + 1)` representing `q^(a+b+2) * chi a * chi b`. -/
noncomputable def chiAB (a b : ℕ) : ℂ[X] :=
  (X ^ (2 * a + 2) + 1) * (X ^ (2 * b + 2) + 1)

private theorem chiAB_monic (a b : ℕ) : (chiAB a b).Monic :=
  (monic_X_pow_add_of_natDegree_lt (by simp)).mul (monic_X_pow_add_of_natDegree_lt (by simp))

private theorem chiAB_natDegree (a b : ℕ) : (chiAB a b).natDegree = 2 * a + 2 * b + 4 := by
  have h1m : (X ^ (2 * a + 2) + 1 : ℂ[X]).Monic := monic_X_pow_add_of_natDegree_lt (by simp)
  have h2m : (X ^ (2 * b + 2) + 1 : ℂ[X]).Monic := monic_X_pow_add_of_natDegree_lt (by simp)
  have h1d : (X ^ (2 * a + 2) + 1 : ℂ[X]).natDegree = 2 * a + 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have h2d : (X ^ (2 * b + 2) + 1 : ℂ[X]).natDegree = 2 * b + 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  rw [chiAB, Polynomial.Monic.natDegree_mul h1m h2m, h1d, h2d]; omega

private theorem aeval_chiAB {K : Type*} [Field K] [Algebra ℂ K] (q : Kˣ) (a b : ℕ) :
    Polynomial.aeval (q : K) (chiAB a b) = (q : K) ^ (a + b + 2) * (chi q a * chi q b) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  simp only [chiAB, chi, mu, map_mul, map_add, map_pow, map_one, Polynomial.aeval_X, zpow_neg]
  have ha : (q : K) ^ ((a : ℤ) + 1) = (q : K) ^ (a + 1) := by rw [← zpow_natCast]; congr 1
  have hb : (q : K) ^ ((b : ℤ) + 1) = (q : K) ^ (b + 1) := by rw [← zpow_natCast]; congr 1
  rw [ha, hb]
  have h2a : (q : K) ^ (2 * a + 2) = (q : K) ^ (a + 1) * (q : K) ^ (a + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2b : (q : K) ^ (2 * b + 2) = (q : K) ^ (b + 1) * (q : K) ^ (b + 1) := by
    rw [← pow_add]; congr 1; omega
  have hab : (q : K) ^ (a + b + 2) = (q : K) ^ (a + 1) * (q : K) ^ (b + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h2a, h2b, hab]; field_simp [hq0]

/-- Cleared numerators for `β_0` and `β_i` (`i ≥ 1`) when `tj₁ = tj₂ = a, tj₃ = tk = b`. -/
noncomputable def beta0Num (a b r : ℕ) : ℂ[X] :=
  X * PdenPos r * chiAB a b

noncomputable def betaINum (a b r i : ℕ) : ℂ[X] :=
  C 2 * X ^ (2 * i + 1) * PdenWithout r i * chiAB a b

private theorem beta0Num_monic (a b r : ℕ) : (beta0Num a b r).Monic :=
  (Polynomial.monic_X.mul (PdenPos_monic r)).mul (chiAB_monic a b)

private theorem beta0Num_natDegree (a b r : ℕ) :
    (beta0Num a b r).natDegree = (Pden r).natDegree + (a + b + 2) + a + b + 1 := by
  have hm1 : (X * PdenPos r : ℂ[X]).Monic := Polynomial.monic_X.mul (PdenPos_monic r)
  have hd1 : (X * PdenPos r : ℂ[X]).natDegree = 1 + (PdenPos r).natDegree := by
    rw [Polynomial.Monic.natDegree_mul Polynomial.monic_X (PdenPos_monic r), Polynomial.natDegree_X]
  rw [beta0Num, Polynomial.Monic.natDegree_mul hm1 (chiAB_monic a b), hd1, chiAB_natDegree,
    Pden_natDegree_eq_add_2]; omega

private theorem betaINum_natDegree_le {a b r i : ℕ} (hi : i ∈ Finset.Ico 1 (r + 1)) :
    (betaINum a b r i).natDegree ≤ (Pden r).natDegree + (a + b + 2) + a + b - 1 := by
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have h1 : (C (2 : ℂ) * X ^ (2 * i + 1)).natDegree ≤ 2 * i + 1 := by
    calc
      (C (2 : ℂ) * X ^ (2 * i + 1)).natDegree
          ≤ (C (2 : ℂ)).natDegree + (X ^ (2 * i + 1) : ℂ[X]).natDegree := Polynomial.natDegree_mul_le
      _ = 2 * i + 1 := by simp
  have h2 : (betaINum a b r i).natDegree ≤
      (2 * i + 1) + (PdenWithout r i).natDegree + (2 * a + 2 * b + 4) := by
    calc
      (betaINum a b r i).natDegree
          ≤ (C (2 : ℂ) * X ^ (2 * i + 1) * PdenWithout r i).natDegree + (chiAB a b).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ ((C (2 : ℂ) * X ^ (2 * i + 1)).natDegree + (PdenWithout r i).natDegree) +
            (chiAB a b).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ (2 * i + 1) + (PdenWithout r i).natDegree + (2 * a + 2 * b + 4) := by
            rw [chiAB_natDegree]; omega
  have hP := Pden_natDegree_eq_without hi
  omega

private theorem aeval_beta0Num {K : Type*} [Field K] [Algebra ℂ K] {q : Kˣ} (hq : NotRootOfUnity q)
    (a b r : ℕ) :
    Polynomial.aeval (q : K) (beta0Num a b r) =
      Polynomial.aeval (q : K) (Pden r) * ((q : K) ^ (a + b + 2) * awDiagB q a a b b 0) := by
  have hT : T q ≠ 0 := T_ne_zero hq
  simp only [beta0Num, Pden, map_mul, Polynomial.aeval_X, aeval_den0, aeval_chiAB, PdenPos,
    awDiagB, ↓reduceIte]
  field_simp [hT]

private theorem aeval_betaINum {K : Type*} [Field K] [Algebra ℂ K] {q : Kˣ} (hq : NotRootOfUnity q)
    {a b r i : ℕ} (hi : i ∈ Finset.Ico 1 (r + 1)) :
    Polynomial.aeval (q : K) (betaINum a b r i) =
      Polynomial.aeval (q : K) (Pden r) * ((q : K) ^ (a + b + 2) * awDiagB q a a b b (2 * i)) := by
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have h2i_ne : (2 * i : ℕ) ≠ 0 := by omega
  have hsq : chi q (2 * i) ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero hq (by omega)
  have hdiag : awDiagB q a a b b (2 * i) = 2 * chi q a * chi q b / (chi q (2 * i) + T q) := by
    simp only [awDiagB, h2i_ne, ↓reduceIte, awB0, awC0]
    have hsum_ne : chi q (2 * i) + T q ≠ 0 := by
      intro h0; apply hsq; linear_combination (chi q (2 * i) - T q) * h0
    field_simp [hsq, hsum_ne]; ring
  have hsum_ne : chi q (2 * i) + T q ≠ 0 := by
    intro h0; apply hsq; linear_combination (chi q (2 * i) - T q) * h0
  rw [Pden_eq_PdenWithout_mul_denI hi, hdiag]
  simp only [betaINum, map_mul, map_pow, Polynomial.aeval_X, aeval_denI, aeval_chiAB, map_ofNat]
  field_simp [hsum_ne]

/-- **Case 2a polynomial (`a + b ∉ T_B`):** clears `∑_{T_B} chi + ∑_{T_D} chi - 2 * ∑_{i=0}^r β_i`. -/
noncomputable def traceSumPoly (a b r : ℕ) (T_B T_D : Finset ℕ) : ℂ[X] :=
  let N := a + b + 2
  Pden r * (∑ x ∈ T_B, chiPoly N x + ∑ y ∈ T_D, chiPoly N y) -
    C 2 * (beta0Num a b r + ∑ i ∈ Finset.Ico 1 (r + 1), betaINum a b r i)

theorem aeval_traceSumPoly {K : Type*} [Field K] [Algebra ℂ K] {q : Kˣ} (hq : NotRootOfUnity q)
    {a b r : ℕ} {T_B T_D : Finset ℕ}
    (hTB : ∀ x ∈ T_B, x ≤ a + b) (hTD : ∀ y ∈ T_D, y ≤ a + b) :
    Polynomial.aeval (q : K) (traceSumPoly a b r T_B T_D) =
      Polynomial.aeval (q : K) (Pden r) * (q : K) ^ (a + b + 2) *
        (∑ x ∈ T_B, chi q x + ∑ y ∈ T_D, chi q y -
          2 * ∑ i ∈ Finset.range (r + 1), awDiagB q a a b b (2 * i)) := by
  have hrange : ∑ i ∈ Finset.range (r + 1), awDiagB q a a b b (2 * i) =
      awDiagB q a a b b 0 + ∑ i ∈ Finset.Ico 1 (r + 1), awDiagB q a a b b (2 * i) := by
    have hsplit : Finset.range (r + 1) = insert 0 (Finset.Ico 1 (r + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
  simp only [traceSumPoly, map_sub, map_mul, map_add, map_sum, map_ofNat]
  have h1 : ∑ x ∈ T_B, Polynomial.aeval (q : K) (chiPoly (a + b + 2) x) =
      (q : K) ^ (a + b + 2) * ∑ x ∈ T_B, chi q x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => aeval_chiPoly q (by have := hTB x hx; omega)
  have h2 : ∑ y ∈ T_D, Polynomial.aeval (q : K) (chiPoly (a + b + 2) y) =
      (q : K) ^ (a + b + 2) * ∑ y ∈ T_D, chi q y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => aeval_chiPoly q (by have := hTD y hy; omega)
  have h3 : ∑ i ∈ Finset.Ico 1 (r + 1), Polynomial.aeval (q : K) (betaINum a b r i) =
      Polynomial.aeval (q : K) (Pden r) * ((q : K) ^ (a + b + 2) *
        ∑ i ∈ Finset.Ico 1 (r + 1), awDiagB q a a b b (2 * i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => by rw [aeval_betaINum hq hi]
  rw [h1, h2, aeval_beta0Num hq a b r, h3, hrange]; ring

theorem traceSumPoly_ne_zero {a b r : ℕ} {T_B T_D : Finset ℕ}
    (hTB_sub : T_B ⊆ channelB a a b b) (hTD_sub : T_D ⊆ channelD a a b b)
    (hnot : a + b ∉ T_B) :
    traceSumPoly a b r T_B T_D ≠ 0 := by
  let N := a + b + 2
  let Dtop := (Pden r).natDegree + N + a + b + 1
  -- Check coefficient at `Dtop`: every term except `y = a + b` in `T_D` and `beta0Num` has `natDegree < Dtop`!
  have hchi_lt : ∀ x ∈ channelB a a b b, x ≠ a + b →
      (Pden r * chiPoly N x).natDegree < Dtop := by
    intro x hx hne
    rw [channelB, mem_channelA_iff] at hx
    have hhi : highA a b a b = a + b := by simp [highA]
    have hx_le : x ≤ a + b - 2 := by omega
    rw [Polynomial.Monic.natDegree_mul (Pden_monic r) (chiPoly_monic (by omega)),
      chiPoly_natDegree (by omega)]
    simp only [Dtop, N]; omega
  have hchiD_lt : ∀ y ∈ channelD a a b b, y ≠ a + b →
      (Pden r * chiPoly N y).natDegree < Dtop := by
    intro y hy hne
    rw [channelD, mem_channelA_iff] at hy
    have hhi : highA a b a b = a + b := by simp [highA]
    have hy_le : y ≤ a + b - 2 := by omega
    rw [Polynomial.Monic.natDegree_mul (Pden_monic r) (chiPoly_monic (by omega)),
      chiPoly_natDegree (by omega)]
    simp only [Dtop, N]; omega
  have hcoeff_TB : (Pden r * ∑ x ∈ T_B, chiPoly N x).coeff Dtop = 0 := by
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun x hx => Polynomial.coeff_eq_zero_of_natDegree_lt
      (hchi_lt x (hTB_sub hx) (fun heq => hnot (heq ▸ hx)))
  have hcoeff_TD : (Pden r * ∑ y ∈ T_D, chiPoly N y).coeff Dtop =
      if a + b ∈ T_D then 1 else 0 := by
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    by_cases hmem : a + b ∈ T_D
    · rw [ite_eq_left hmem, Finset.sum_eq_single (a + b)]
      · have hmon : (Pden r * chiPoly N (a + b)).Monic :=
          (Pden_monic r).mul (chiPoly_monic (by omega))
        have hdeg : (Pden r * chiPoly N (a + b)).natDegree = Dtop := by
          rw [Polynomial.Monic.natDegree_mul (Pden_monic r) (chiPoly_monic (by omega)),
            chiPoly_natDegree (by omega)]; simp only [Dtop, N]; omega
        rw [← hdeg]; exact hmon.leadingCoeff
      · intro y hy hne
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hchiD_lt y (hTD_sub hy) hne)
      · intro h; exact (h hmem).elim
    · rw [ite_eq_right hmem]
      exact Finset.sum_eq_zero fun y hy => Polynomial.coeff_eq_zero_of_natDegree_lt
        (hchiD_lt y (hTD_sub hy) (fun heq => hmem (heq ▸ hy)))
  have hcoeff_b0 : (C (2 : ℂ) * beta0Num a b r).coeff Dtop = 2 := by
    rw [Polynomial.coeff_C_mul]
    have hdeg : (beta0Num a b r).natDegree = Dtop := beta0Num_natDegree a b r
    rw [← hdeg, (beta0Num_monic a b r).coeff_natDegree, mul_one]
  have hcoeff_bI : (C (2 : ℂ) * ∑ i ∈ Finset.Ico 1 (r + 1), betaINum a b r i).coeff Dtop = 0 := by
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have h0 : ∑ i ∈ Finset.Ico 1 (r + 1), (betaINum a b r i).coeff Dtop = 0 :=
      Finset.sum_eq_zero fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (betaINum_natDegree_le hi) (by simp only [Dtop, N]; omega))
    rw [h0, mul_zero]
  intro h0
  have hc := congrArg (fun p : ℂ[X] => p.coeff Dtop) h0
  dsimp only [N] at hcoeff_TB hcoeff_TD
  simp only [traceSumPoly, mul_add, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_zero, hcoeff_TB, hcoeff_TD, hcoeff_b0, hcoeff_bI] at hc
  split_ifs at hc <;> norm_num at hc

/-- **Case 2b helpers (`a + b ∈ T_B`):** cleared diagonal `awP4` and `awRhoNum`, and `traceSqPoly`. -/
noncomputable def p4DiagPoly (a M : ℕ) : ℂ[X] :=
  (X ^ (4 * a + 4) + 1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M))) *
    (X ^ (2 * M) + 1 - C 2 * X ^ M)

noncomputable def rhoDiagPoly (a b M : ℕ) : ℂ[X] :=
  p4DiagPoly a M * p4DiagPoly b M

private theorem p4DiagPoly_monic {a M : ℕ} (hM0 : 0 < M) (hMle : M ≤ 2 * a) :
    (p4DiagPoly a M).Monic := by
  have h1 : (X ^ (4 * a + 4) + 1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M)) : ℂ[X]).Monic := by
    have hrew : (X ^ (4 * a + 4) + 1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M)) : ℂ[X]) =
        X ^ (4 * a + 4) + (1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M))) := by ring
    rw [hrew]
    refine monic_X_pow_add_of_natDegree_lt ?_
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by simp) ?_)
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_) <;> simp <;> omega
  have h2 : (X ^ (2 * M) + 1 - C (2 : ℂ) * X ^ M : ℂ[X]).Monic := by
    have hrew : (X ^ (2 * M) + 1 - C (2 : ℂ) * X ^ M : ℂ[X]) =
        X ^ (2 * M) + (1 - C 2 * X ^ M) := by ring
    rw [hrew]
    refine monic_X_pow_add_of_natDegree_lt ?_
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by simp; omega) ?_)
    calc
      (C (2 : ℂ) * X ^ M).natDegree ≤ (C (2 : ℂ)).natDegree + (X ^ M : ℂ[X]).natDegree :=
        Polynomial.natDegree_mul_le
      _ < 2 * M := by simp; omega
  exact h1.mul h2

private theorem p4DiagPoly_natDegree {a M : ℕ} (hM0 : 0 < M) (hMle : M ≤ 2 * a) :
    (p4DiagPoly a M).natDegree = 4 * a + 4 + 2 * M := by
  have h1m : (X ^ (4 * a + 4) + 1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M)) : ℂ[X]).Monic := by
    have hrew : (X ^ (4 * a + 4) + 1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M)) : ℂ[X]) =
        X ^ (4 * a + 4) + (1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M))) := by ring
    rw [hrew]; refine monic_X_pow_add_of_natDegree_lt ?_
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by simp) ?_)
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_) <;> simp <;> omega
  have h2m : (X ^ (2 * M) + 1 - C (2 : ℂ) * X ^ M : ℂ[X]).Monic := by
    have hrew : (X ^ (2 * M) + 1 - C (2 : ℂ) * X ^ M : ℂ[X]) =
        X ^ (2 * M) + (1 - C 2 * X ^ M) := by ring
    rw [hrew]; refine monic_X_pow_add_of_natDegree_lt ?_
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by simp; omega) ?_)
    calc
      (C (2 : ℂ) * X ^ M).natDegree ≤ (C (2 : ℂ)).natDegree + (X ^ M : ℂ[X]).natDegree :=
        Polynomial.natDegree_mul_le
      _ < 2 * M := by simp; omega
  have h1d : (X ^ (4 * a + 4) + 1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M)) : ℂ[X]).natDegree =
      4 * a + 4 := by
    have hrew : (X ^ (4 * a + 4) + 1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M)) : ℂ[X]) =
        X ^ (4 * a + 4) + (1 - (X ^ (2 * a + 2 + M) + X ^ (2 * a + 2 - M))) := by ring
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by simp) ?_)
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_) <;> simp <;> omega
  have h2d : (X ^ (2 * M) + 1 - C (2 : ℂ) * X ^ M : ℂ[X]).natDegree = 2 * M := by
    have hrew : (X ^ (2 * M) + 1 - C (2 : ℂ) * X ^ M : ℂ[X]) =
        X ^ (2 * M) + (1 - C 2 * X ^ M) := by ring
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by simp; omega) ?_)
    calc
      (C (2 : ℂ) * X ^ M).natDegree ≤ (C (2 : ℂ)).natDegree + (X ^ M : ℂ[X]).natDegree :=
        Polynomial.natDegree_mul_le
      _ < 2 * M := by simp; omega
  rw [p4DiagPoly, Polynomial.Monic.natDegree_mul h1m h2m, h1d, h2d]

private theorem aeval_p4DiagPoly {K : Type*} [Field K] [Algebra ℂ K] (q : Kˣ) {a M : ℕ}
    (hMle : M ≤ 2 * a) :
    Polynomial.aeval (q : K) (p4DiagPoly a M) =
      (q : K) ^ (2 * a + 2 + M) * awP4 q a a (M : ℤ) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  simp only [p4DiagPoly, awP4, sub_self, mu_zero, map_mul, map_sub, map_add, map_pow,
    map_one, Polynomial.aeval_X, map_ofNat]
  have hf1 : (q : K) ^ (4 * a + 4) + 1 - ((q : K) ^ (2 * a + 2 + M) + (q : K) ^ (2 * a + 2 - M)) =
      (q : K) ^ (2 * a + 2) * (mu q ((a : ℤ) + a + 2) - mu q (M : ℤ)) := by
    simp only [mu, zpow_neg]
    have e1 : (q : K) ^ ((a : ℤ) + a + 2) = (q : K) ^ (2 * a + 2) := by
      rw [← zpow_natCast]; congr 1; omega
    have e2 : (q : K) ^ (M : ℤ) = (q : K) ^ M := zpow_natCast _ _
    rw [e1, e2]
    have h4 : (q : K) ^ (4 * a + 4) = (q : K) ^ (2 * a + 2) * (q : K) ^ (2 * a + 2) := by
      rw [← pow_add]; congr 1; omega
    have hp : (q : K) ^ (2 * a + 2 + M) = (q : K) ^ (2 * a + 2) * (q : K) ^ M := pow_add _ _ _
    have hm : (q : K) ^ (2 * a + 2) = (q : K) ^ (2 * a + 2 - M) * (q : K) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h4, hp, mul_sub, mul_add, mul_add]
    have hinv1 : (q : K) ^ (2 * a + 2) * ((q : K) ^ (2 * a + 2))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ hq0)
    have hinv2 : (q : K) ^ (2 * a + 2) * ((q : K) ^ M)⁻¹ = (q : K) ^ (2 * a + 2 - M) := by
      rw [hm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]
    rw [hinv1, hinv2]
  have hf2 : (q : K) ^ (2 * M) + 1 - 2 * (q : K) ^ M =
      (q : K) ^ M * (mu q (M : ℤ) - 2) := by
    simp only [mu, zpow_natCast, zpow_neg]
    have h2m : (q : K) ^ (2 * M) = (q : K) ^ M * (q : K) ^ M := by rw [← pow_add]; congr 1; omega
    rw [h2m]; field_simp [hq0]
  rw [hf1, hf2, pow_add]; ring

/-- **Case 2b polynomial (`a + b ∈ T_B`):** clears `(∑_{T_B} chi - ∑ β_i)^2 - sVal r / tq^2`. -/
noncomputable def traceSqPoly (a b r : ℕ) (T_B : Finset ℕ) : ℂ[X] :=
  let N := a + b + 2
  let M := 2 * r + 2
  let diffNum := Pden r * (∑ x ∈ T_B, chiPoly N x) -
    (beta0Num a b r + ∑ i ∈ Finset.Ico 1 (r + 1), betaINum a b r i)
  let qbrDen : ℂ[X] := (X ^ (2 * M) - 1) ^ 2 * (X ^ 2 - 1) ^ 2
  qbrDen * diffNum ^ 2 - X ^ 2 * Pden r ^ 2 * rhoDiagPoly a b M

theorem aeval_traceSqPoly {K : Type*} [Field K] [Algebra ℂ K] {q : Kˣ} (hq : NotRootOfUnity q)
    {a b r : ℕ} {T_B : Finset ℕ} (ha : r + 1 ≤ a) (hb : r + 1 ≤ b)
    (hTB : ∀ x ∈ T_B, x ≤ a + b) :
    let M := 2 * r + 2
    Polynomial.aeval (q : K) (traceSqPoly a b r T_B) =
      (q : K) ^ (2 * (a + b + 2) + 2 * M + 2) *
        Polynomial.aeval (q : K) (Pden r) ^ 2 * (qBr q M ^ 2 * tq q ^ 2) *
        ((∑ x ∈ T_B, chi q x - ∑ i ∈ Finset.range (r + 1), awDiagB q a a b b (2 * i)) ^ 2 -
          (awRhoNum q a a b b (M : ℤ) / qBr q M ^ 2) / tq q ^ 2) := by
  dsimp only
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hqbrM : qBr q (2 * r + 2) ≠ 0 := qBr_ne_zero hq (by omega)
  have htq : tq q ≠ 0 := tq_ne_zero hq
  have hrange : ∑ i ∈ Finset.range (r + 1), awDiagB q a a b b (2 * i) =
      awDiagB q a a b b 0 + ∑ i ∈ Finset.Ico 1 (r + 1), awDiagB q a a b b (2 * i) := by
    have hsplit : Finset.range (r + 1) = insert 0 (Finset.Ico 1 (r + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
  have hdiff : Polynomial.aeval (q : K) (Pden r * (∑ x ∈ T_B, chiPoly (a + b + 2) x) -
      (beta0Num a b r + ∑ i ∈ Finset.Ico 1 (r + 1), betaINum a b r i)) =
      Polynomial.aeval (q : K) (Pden r) * (q : K) ^ (a + b + 2) *
        (∑ x ∈ T_B, chi q x - ∑ i ∈ Finset.range (r + 1), awDiagB q a a b b (2 * i)) := by
    simp only [map_sub, map_mul, map_add, map_sum]
    have h1 : ∑ x ∈ T_B, Polynomial.aeval (q : K) (chiPoly (a + b + 2) x) =
        (q : K) ^ (a + b + 2) * ∑ x ∈ T_B, chi q x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => aeval_chiPoly q (by have := hTB x hx; omega)
    have h3 : ∑ i ∈ Finset.Ico 1 (r + 1), Polynomial.aeval (q : K) (betaINum a b r i) =
        Polynomial.aeval (q : K) (Pden r) * ((q : K) ^ (a + b + 2) *
          ∑ i ∈ Finset.Ico 1 (r + 1), awDiagB q a a b b (2 * i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => by rw [aeval_betaINum hq hi]
    rw [h1, aeval_beta0Num hq a b r, h3, hrange]; ring
  have hqbrDen : Polynomial.aeval (q : K) (((X ^ (2 * (2 * r + 2)) - 1) ^ 2 * (X ^ 2 - 1) ^ 2 : ℂ[X])) =
      (q : K) ^ (2 * (2 * r + 2) + 2) * (qBr q (2 * r + 2) ^ 2 * tq q ^ 2) := by
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X, qBr, qBrZ, tq_eq,
      zpow_natCast, zpow_neg]
    have h2M : (q : K) ^ (2 * (2 * r + 2)) = (q : K) ^ (2 * r + 2) * (q : K) ^ (2 * r + 2) := by
      rw [← pow_add]; congr 1; omega
    have h2Mp2 : (q : K) ^ (2 * (2 * r + 2) + 2) =
        ((q : K) ^ (2 * r + 2)) ^ 2 * (q : K) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [h2M, h2Mp2]; field_simp [hq0]
  have hrho : Polynomial.aeval (q : K) (rhoDiagPoly a b (2 * r + 2)) =
      (q : K) ^ (2 * (a + b + 2) + 2 * (2 * r + 2)) * awRhoNum q a a b b ((2 * r + 2 : ℕ) : ℤ) := by
    simp only [rhoDiagPoly, awRhoNum, map_mul]
    rw [aeval_p4DiagPoly q (by omega), aeval_p4DiagPoly q (by omega)]
    rw [← mul_assoc, mul_right_comm ((q : K) ^ (2 * a + 2 + (2 * r + 2))), ← pow_add]
    have hexp : (2 * a + 2 + (2 * r + 2)) + (2 * b + 2 + (2 * r + 2)) =
        2 * (a + b + 2) + 2 * (2 * r + 2) := by omega
    rw [hexp]; ring
  dsimp only [traceSqPoly]
  rw [map_sub, map_mul, map_pow, hqbrDen, hdiff, map_mul, map_mul, map_pow, map_pow,
    Polynomial.aeval_X, hrho]
  have hpow_tot : (q : K) ^ (2 * (a + b + 2) + 2 * (2 * r + 2) + 2) =
      (q : K) ^ 2 * (q : K) ^ (2 * (a + b + 2) + 2 * (2 * r + 2)) := by
    rw [← pow_add]; congr 1; omega
  field_simp [hqbrM, htq]
  have hexp_eq : (q : K) ^ (2 * (2 * r + 2) + 2) * ((q : K) ^ (a + b + 2)) ^ 2 =
      (q : K) ^ 2 * (q : K) ^ (2 * (a + b + 2) + 2 * (2 * r + 2)) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  rw [hpow_tot, ← hexp_eq]; ring

theorem traceSqPoly_ne_zero {a b r : ℕ} {T_B : Finset ℕ}
    (ha : r + 1 ≤ a) (hb : r + 1 ≤ b)
    (hTB_sub : T_B ⊆ channelB a a b b) (hmem : a + b ∈ T_B) :
    traceSqPoly a b r T_B ≠ 0 := by
  let N := a + b + 2
  let M := 2 * r + 2
  let diffNum := Pden r * (∑ x ∈ T_B, chiPoly N x) -
    (beta0Num a b r + ∑ i ∈ Finset.Ico 1 (r + 1), betaINum a b r i)
  let qbrDen : ℂ[X] := (X ^ (2 * M) - 1) ^ 2 * (X ^ 2 - 1) ^ 2
  let T1 := qbrDen * diffNum ^ 2
  let T2 := X ^ 2 * Pden r ^ 2 * rhoDiagPoly a b M
  -- Step 1: Bound `diffNum.natDegree ≤ (Pden r).natDegree + 2*a + 2*b + 1` via top cancellation!
  have hcancel_deg : (Pden r * chiPoly N (a + b) - beta0Num a b r).natDegree ≤
      (Pden r).natDegree + 2 * a + 2 * b + 1 := by
    have hfac : Pden r * chiPoly N (a + b) - beta0Num a b r =
        PdenPos r * (den0 * chiPoly N (a + b) - X * chiAB a b) := by
      simp only [Pden_eq_den0_mul_PdenPos, beta0Num]; ring
    have hdiff_eq : den0 * chiPoly N (a + b) - X * chiAB a b =
        (X ^ (2 * a + 2 * b + 3) + X ^ 3) - (X ^ (2 * a + 3) + X ^ (2 * b + 3)) := by
      simp only [den0, chiPoly, muPoly, chiAB, N]
      have h1 : a + b + 2 + (a + b + 1) = 2 * a + 2 * b + 3 := by omega
      have h2 : a + b + 2 - (a + b + 1) = 1 := by omega
      rw [h1, h2]
      have p1 : (X : ℂ[X]) ^ 2 * X ^ (2 * a + 2 * b + 3) = X ^ (2 * a + 2 * b + 5) := by
        rw [← pow_add]; congr 1; omega
      have p2 : (X : ℂ[X]) * X ^ (2 * a + 2) * X ^ (2 * b + 2) = X ^ (2 * a + 2 * b + 5) := by
        rw [show (X : ℂ[X]) * X ^ (2 * a + 2) * X ^ (2 * b + 2) =
          X ^ 1 * X ^ (2 * a + 2) * X ^ (2 * b + 2) by simp, ← pow_add, ← pow_add]; congr 1; omega
      have p3 : (X : ℂ[X]) * X ^ (2 * a + 2) = X ^ (2 * a + 3) := by
        rw [show (X : ℂ[X]) * X ^ (2 * a + 2) = X ^ 1 * X ^ (2 * a + 2) by simp, ← pow_add]; congr 1; omega
      have p4 : (X : ℂ[X]) * X ^ (2 * b + 2) = X ^ (2 * b + 3) := by
        rw [show (X : ℂ[X]) * X ^ (2 * b + 2) = X ^ 1 * X ^ (2 * b + 2) by simp, ← pow_add]; congr 1; omega
      have p5 : (X : ℂ[X]) ^ 2 * X ^ 1 = X ^ 3 := by rw [← pow_add]
      calc
        (X ^ 2 + 1) * (X ^ (2 * a + 2 * b + 3) + X ^ 1) -
            X * ((X ^ (2 * a + 2) + 1) * (X ^ (2 * b + 2) + 1))
            = (X ^ 2 * X ^ (2 * a + 2 * b + 3) + X ^ 2 * X ^ 1 + X ^ (2 * a + 2 * b + 3) + X ^ 1) -
              (X * X ^ (2 * a + 2) * X ^ (2 * b + 2) + X * X ^ (2 * a + 2) + X * X ^ (2 * b + 2) + X) := by
              ring
        _ = (X ^ (2 * a + 2 * b + 5) + X ^ 3 + X ^ (2 * a + 2 * b + 3) + X) -
              (X ^ (2 * a + 2 * b + 5) + X ^ (2 * a + 3) + X ^ (2 * b + 3) + X) := by
              rw [p1, p2, p3, p4, p5, pow_one]
        _ = (X ^ (2 * a + 2 * b + 3) + X ^ 3) - (X ^ (2 * a + 3) + X ^ (2 * b + 3)) := by ring
    have hd_sub : (den0 * chiPoly N (a + b) - X * chiAB a b).natDegree ≤ 2 * a + 2 * b + 3 := by
      rw [hdiff_eq]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_) <;> simp
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_) <;> simp
    rw [hfac]
    calc
      (PdenPos r * (den0 * chiPoly N (a + b) - X * chiAB a b)).natDegree
          ≤ (PdenPos r).natDegree + (den0 * chiPoly N (a + b) - X * chiAB a b).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ (PdenPos r).natDegree + (2 * a + 2 * b + 3) := Nat.add_le_add_left hd_sub _
      _ = (Pden r).natDegree + 2 * a + 2 * b + 1 := by rw [Pden_natDegree_eq_add_2]; omega
  have hdiff_deg : diffNum.natDegree ≤ (Pden r).natDegree + 2 * a + 2 * b + 1 := by
    have hsplit : diffNum = (Pden r * chiPoly N (a + b) - beta0Num a b r) +
        (Pden r * ∑ x ∈ T_B.erase (a + b), chiPoly N x -
          ∑ i ∈ Finset.Ico 1 (r + 1), betaINum a b r i) := by
      have hsum := Finset.add_sum_erase T_B (fun x => chiPoly N x) hmem
      simp only [diffNum]; rw [← hsum, mul_add]; ring
    rw [hsplit]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hcancel_deg ?_)
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [Finset.mul_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
      have hx_mem := Finset.mem_of_mem_erase hx
      have hx_ne := Finset.ne_of_mem_erase hx
      have hx_ch := hTB_sub hx_mem
      rw [channelB, mem_channelA_iff] at hx_ch
      have hhi : highA a b a b = a + b := by simp [highA]
      have hx_le : x ≤ a + b - 2 := by omega
      rw [Polynomial.Monic.natDegree_mul (Pden_monic r) (chiPoly_monic (by omega)),
        chiPoly_natDegree (by omega)]
      simp only [N]; omega
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      have := betaINum_natDegree_le (a := a) (b := b) hi
      omega
  -- Step 2: Upper bound `T1.natDegree` and exact value of `T2.natDegree`!
  have hqbr_deg : qbrDen.natDegree ≤ 4 * M + 4 := by
    have h1 : (X ^ (2 * M) - 1 : ℂ[X]).natDegree ≤ 2 * M := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    have h2 : (X ^ 2 - 1 : ℂ[X]).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    calc
      qbrDen.natDegree ≤ ((X ^ (2 * M) - 1) ^ 2 : ℂ[X]).natDegree + ((X ^ 2 - 1) ^ 2 : ℂ[X]).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 2 * (X ^ (2 * M) - 1 : ℂ[X]).natDegree + 2 * (X ^ 2 - 1 : ℂ[X]).natDegree :=
        Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
      _ ≤ 4 * M + 4 := by omega
  have hT1_deg : T1.natDegree ≤ 4 * M + 2 * (Pden r).natDegree + 4 * a + 4 * b + 6 := by
    calc
      T1.natDegree ≤ qbrDen.natDegree + (diffNum ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (4 * M + 4) + 2 * diffNum.natDegree :=
        Nat.add_le_add hqbr_deg Polynomial.natDegree_pow_le
      _ ≤ 4 * M + 2 * (Pden r).natDegree + 4 * a + 4 * b + 6 := by omega
  have hT2_deg : T2.natDegree = 4 * M + 2 * (Pden r).natDegree + 4 * a + 4 * b + 10 := by
    have hrho_m : (rhoDiagPoly a b M).Monic :=
      (p4DiagPoly_monic (by omega) (by omega)).mul (p4DiagPoly_monic (by omega) (by omega))
    have hrho_d : (rhoDiagPoly a b M).natDegree = 4 * a + 4 * b + 8 + 4 * M := by
      rw [rhoDiagPoly, Polynomial.Monic.natDegree_mul (p4DiagPoly_monic (by omega) (by omega))
        (p4DiagPoly_monic (by omega) (by omega)), p4DiagPoly_natDegree (by omega) (by omega),
        p4DiagPoly_natDegree (by omega) (by omega)]; omega
    have hP2_m : (Pden r ^ 2).Monic := (Pden_monic r).pow 2
    have hP2_d : (Pden r ^ 2).natDegree = 2 * (Pden r).natDegree :=
      (Pden_monic r).natDegree_pow 2
    have hm1 : (X ^ 2 * Pden r ^ 2).Monic := (Polynomial.monic_X_pow 2).mul hP2_m
    have hd1 : (X ^ 2 * Pden r ^ 2).natDegree = 2 + 2 * (Pden r).natDegree := by
      rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_pow 2) hP2_m,
        Polynomial.natDegree_X_pow, hP2_d]
    rw [show T2 = (X ^ 2 * Pden r ^ 2) * rhoDiagPoly a b M from rfl,
      Polynomial.Monic.natDegree_mul hm1 hrho_m, hd1, hrho_d]; omega
  intro h0
  have hEq : T1 = T2 := sub_eq_zero.mp h0
  have hdegEq := congrArg Polynomial.natDegree hEq
  omega

end TraceObstructionPolys

/-! ## 6. Theorem 1: Generic Presentations over `RatFunc ℂ` and Co-Finite `ℂ` -/

section Theorem1

/-- The explicit finite set of exceptional complex parameters excluded in Theorem 1 for a spin
triple `(tj₁, tj₂, tj₃)`: the union of roots of all finitely many nonzero obstruction polynomials
`diffPoly`, `sValDiffPoly`, `traceSumPoly`, and `traceSqPoly`. -/
noncomputable def badSet (tj₁ tj₂ tj₃ : ℕ) : Finset ℂ := by
  classical
  let N := tj₁ + tj₂ + tj₃
  let idx := Finset.range (N + 1)
  let badDiff : Finset ℂ :=
    idx.biUnion fun k₁ => idx.biUnion fun j₁ => idx.biUnion fun k₂ => idx.biUnion fun j₂ =>
      if k₁ ≠ j₁ ∧ ¬(k₁ = k₂ ∧ j₁ = j₂) then (diffPoly k₁ j₁ k₂ j₂).roots.toFinset else ∅
  let badSVal : Finset ℂ :=
    (totalSpins tj₁ tj₂ tj₃).biUnion fun tk =>
      let m := blockDim tj₁ tj₂ tj₃ tk
      (Finset.range m).biUnion fun r₁ => (Finset.range m).biUnion fun r₂ =>
        if r₁ < r₂ ∧ r₂ + 1 < m then (sValDiffPoly tj₁ tj₂ tj₃ tk r₁ r₂).roots.toFinset else ∅
  let badTrace : Finset ℂ :=
    (totalSpins tj₁ tj₂ tj₃).biUnion fun tk =>
      if lowA tj₁ tj₂ tj₃ tk = 0 then
        let m := blockDim tj₁ tj₂ tj₃ tk
        (Finset.range m).biUnion fun r =>
          if r + 1 < m then
            ((channelB tj₁ tj₂ tj₃ tk).powersetCard (r + 1)).biUnion fun T_B =>
              ((channelD tj₁ tj₂ tj₃ tk).powersetCard (r + 1)).biUnion fun T_D =>
                if tj₁ + tj₃ ∈ T_B then
                  (traceSqPoly tj₁ tj₃ r T_B).roots.toFinset
                else
                  (traceSumPoly tj₁ tj₃ r T_B T_D).roots.toFinset
          else ∅
      else ∅
  exact badDiff ∪ badSVal ∪ badTrace

/-- Helper: verify all 3 generic hypotheses from `P.aeval q ≠ 0` for all obstruction polynomials. -/
private theorem generic_conditions_of_eval_ne_zero {K : Type*} [Field K] [Algebra ℂ K]
    {q : Kˣ} (hq : NotRootOfUnity q) (tj₁ tj₂ tj₃ : ℕ)
    (hdiffP : ∀ k₁ j₁ k₂ j₂, k₁ ≤ tj₁ + tj₂ + tj₃ → j₁ ≤ tj₁ + tj₂ + tj₃ →
      k₂ ≤ tj₁ + tj₂ + tj₃ → j₂ ≤ tj₁ + tj₂ + tj₃ →
      k₁ ≠ j₁ → ¬(k₁ = k₂ ∧ j₁ = j₂) → Polynomial.aeval (q : K) (diffPoly k₁ j₁ k₂ j₂) ≠ 0)
    (hsValP : ∀ tk ∈ totalSpins tj₁ tj₂ tj₃, ∀ r₁ r₂, r₁ < r₂ → r₂ + 1 < blockDim tj₁ tj₂ tj₃ tk →
      Polynomial.aeval (q : K) (sValDiffPoly tj₁ tj₂ tj₃ tk r₁ r₂) ≠ 0)
    (htraceSumP : ∀ tk ∈ totalSpins tj₁ tj₂ tj₃, lowA tj₁ tj₂ tj₃ tk = 0 →
      ∀ r, r + 1 < blockDim tj₁ tj₂ tj₃ tk →
      ∀ T_B ⊆ channelB tj₁ tj₂ tj₃ tk, T_B.card = r + 1 →
      ∀ T_D ⊆ channelD tj₁ tj₂ tj₃ tk, T_D.card = r + 1 →
      tj₁ + tj₃ ∉ T_B → Polynomial.aeval (q : K) (traceSumPoly tj₁ tj₃ r T_B T_D) ≠ 0)
    (htraceSqP : ∀ tk ∈ totalSpins tj₁ tj₂ tj₃, lowA tj₁ tj₂ tj₃ tk = 0 →
      ∀ r, r + 1 < blockDim tj₁ tj₂ tj₃ tk →
      ∀ T_B ⊆ channelB tj₁ tj₂ tj₃ tk, T_B.card = r + 1 →
      tj₁ + tj₃ ∈ T_B → Polynomial.aeval (q : K) (traceSqPoly tj₁ tj₃ r T_B) ≠ 0) :
    Function.Bijective (φ_aw_full hq tj₁ tj₂ tj₃) ∧
    (∀ tk (hk : tk ∈ totalSpins tj₁ tj₂ tj₃), Function.Bijective (φ_aw_block hq tj₁ tj₂ tj₃ tk hk)) := by
  have h2_ne : (2 : K) ≠ 0 := by
    intro h
    have h1 : algebraMap ℂ K (2 : ℂ) = 0 := by rw [map_ofNat]; exact h
    exact (by norm_num : (2 : ℂ) ≠ 0) ((algebraMap ℂ K).injective (by rwa [map_zero]))
  constructor
  · -- Conjecture 4.1 (`AWFull`)
    refine awFull_bijective_of_generic hq h2_ne tj₁ tj₂ tj₃ ?_
    intro k₁ j₁ k₂ j₂ hk₁ hj₁ hk₂ hj₂ hne heq
    by_contra hnot
    have hP := hdiffP k₁ j₁ k₂ j₂ hk₁ hj₁ hk₂ hj₂ hne hnot
    rw [aeval_diffPoly, heq, sub_self, mul_zero] at hP
    exact hP rfl
  · -- Conjecture 4.2 (`AWBlock`)
    intro tk hk
    refine awBlock_bijective_of_generic hq tj₁ tj₂ tj₃ tk hk ?_ ?_
    · intro r₁ r₂ h12 hr₂ heq
      have hP := hsValP tk hk r₁ r₂ h12 hr₂
      rw [aeval_sValDiffPoly] at hP
      have hs1 := (awBlockSectorData hq tj₁ tj₂ tj₃ tk hk).sVal_eq r₁
      have hs2 := (awBlockSectorData hq tj₁ tj₂ tj₃ tk hk).sVal_eq r₂
      dsimp only [AWSectorData.lo] at hs1 hs2
      rw [hs1, hs2] at heq
      have hq1 : qBr q (lowA tj₁ tj₂ tj₃ tk + 2 * r₁ + 2) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (qBr_ne_zero hq (by omega))
      have hq2 : qBr q (lowA tj₁ tj₂ tj₃ tk + 2 * r₂ + 2) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (qBr_ne_zero hq (by omega))
      have hcross : awRhoNum q tj₁ tj₂ tj₃ tk ((lowA tj₁ tj₂ tj₃ tk + 2 * r₁ + 2 : ℕ) : ℤ) *
            qBr q (lowA tj₁ tj₂ tj₃ tk + 2 * r₂ + 2) ^ 2 -
          awRhoNum q tj₁ tj₂ tj₃ tk ((lowA tj₁ tj₂ tj₃ tk + 2 * r₂ + 2 : ℕ) : ℤ) *
            qBr q (lowA tj₁ tj₂ tj₃ tk + 2 * r₁ + 2) ^ 2 = 0 := by
        have h1 : ((lowA tj₁ tj₂ tj₃ tk + 2 * r₁ : ℕ) : ℤ) + 2 =
            ((lowA tj₁ tj₂ tj₃ tk + 2 * r₁ + 2 : ℕ) : ℤ) := by omega
        have h2 : ((lowA tj₁ tj₂ tj₃ tk + 2 * r₂ : ℕ) : ℤ) + 2 =
            ((lowA tj₁ tj₂ tj₃ tk + 2 * r₂ + 2 : ℕ) : ℤ) := by omega
        rw [h1, h2] at heq
        rw [div_eq_div_iff hq1 hq2] at heq
        exact sub_eq_zero.mpr heq
      rw [hcross, mul_zero] at hP
      exact hP rfl
    · intro hlo0 r hr T_B hTB_sub hTB_card T_D hTD_sub hTD_card hsum hsq
      have h12 : tj₁ = tj₂ := by
        have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₁ tj₂ ≤ lowA tj₁ tj₂ tj₃ tk at this
        simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
      have h3k : tj₃ = tk := by
        have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk at this
        simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
      have hhi_le : 2 * r + 2 ≤ highA tj₁ tj₂ tj₃ tk := by
        have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
        have hev := highA_sub_lowA_even hk
        simp only [blockDim, hlo0] at hr ⊢; omega
      have ha : r + 1 ≤ tj₁ := by simp only [highA, h12, h3k] at hhi_le; omega
      have hb : r + 1 ≤ tj₃ := by simp only [highA, h12, h3k] at hhi_le; omega
      have hTB_le : ∀ x ∈ T_B, x ≤ tj₁ + tj₃ := fun x hx => by
        have h := hTB_sub hx; rw [channelB, mem_channelA_iff] at h
        have := h.2.1; simp only [highA, h12, h3k] at this; omega
      have hTD_le : ∀ y ∈ T_D, y ≤ tj₁ + tj₃ := fun y hy => by
        have h := hTD_sub hy; rw [channelD, mem_channelA_iff] at h
        have := h.2.1; simp only [highA, h12, h3k] at this; omega
      by_cases hmem : tj₁ + tj₃ ∈ T_B
      · have hP := htraceSqP tk hk hlo0 r hr T_B hTB_sub hTB_card hmem
        rw [aeval_traceSqPoly hq ha hb hTB_le] at hP
        have hsVal := (awBlockSectorData hq tj₁ tj₂ tj₃ tk hk).sVal_eq r
        dsimp only [AWSectorData.lo] at hsVal
        simp only [hlo0, zero_add] at hsVal
        rw [hsVal, ← h12, ← h3k] at hsq
        have hexp : ((2 * r : ℕ) : ℤ) + 2 = ((2 * r + 2 : ℕ) : ℤ) := by omega
        rw [hexp] at hsq
        rw [hsq, sub_self, mul_zero] at hP
        exact hP rfl
      · have hP := htraceSumP tk hk hlo0 r hr T_B hTB_sub hTB_card T_D hTD_sub hTD_card hmem
        rw [aeval_traceSumPoly hq hTB_le hTD_le] at hP
        simp only [← h12, ← h3k] at hsum
        rw [hsum, sub_self, mul_zero] at hP
        exact hP rfl

/-- **Theorem 1 (Part A: Rational Function Field `ℂ(q)` = `RatFunc ℂ`):**
Over `RatFunc ℂ` with the indeterminate quantum parameter `qRF`, BOTH Conjecture 4.1 (`AWFull`)
and Conjecture 4.2 (`AWBlock`) hold unconditionally for every triple of spins `(tj₁, tj₂, tj₃)`. -/
theorem crampe_vinet_zaimi_theorem_1_ratFunc (tj₁ tj₂ tj₃ : ℕ) :
    Function.Bijective (φ_aw_full notRootOfUnity_qRF tj₁ tj₂ tj₃) ∧
    (∀ tk (hk : tk ∈ totalSpins tj₁ tj₂ tj₃),
      Function.Bijective (φ_aw_block notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk)) := by
  refine generic_conditions_of_eval_ne_zero notRootOfUnity_qRF tj₁ tj₂ tj₃ ?_ ?_ ?_ ?_
  · intro k₁ j₁ k₂ j₂ _ _ _ _ h1 h2
    exact aeval_qRF_ne_zero (diffPoly_ne_zero h1 h2)
  · intro tk hk r₁ r₂ h12 hr₂
    exact aeval_qRF_ne_zero (sValDiffPoly_ne_zero hk h12 hr₂)
  · intro tk hk hlo0 r hr T_B hTB_sub _ T_D hTD_sub _ hnot
    have h12 : tj₁ = tj₂ := by
      have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₁ tj₂ ≤ lowA tj₁ tj₂ tj₃ tk at this
      simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
    have h3k : tj₃ = tk := by
      have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk at this
      simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
    exact aeval_qRF_ne_zero (traceSumPoly_ne_zero (by simpa [← h12, ← h3k] using hTB_sub)
      (by simpa [← h12, ← h3k] using hTD_sub) hnot)
  · intro tk hk hlo0 r hr T_B hTB_sub _ hmem
    have h12 : tj₁ = tj₂ := by
      have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₁ tj₂ ≤ lowA tj₁ tj₂ tj₃ tk at this
      simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
    have h3k : tj₃ = tk := by
      have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk at this
      simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
    have hhi_le : 2 * r + 2 ≤ highA tj₁ tj₂ tj₃ tk := by
      have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
      have hev := highA_sub_lowA_even hk
      simp only [blockDim, hlo0] at hr ⊢; omega
    have ha : r + 1 ≤ tj₁ := by simp only [highA, h12, h3k] at hhi_le; omega
    have hb : r + 1 ≤ tj₃ := by simp only [highA, h12, h3k] at hhi_le; omega
    exact aeval_qRF_ne_zero (traceSqPoly_ne_zero ha hb (by simpa [← h12, ← h3k] using hTB_sub) hmem)

/-- **Theorem 1 (Part B: Co-Finite Complex Non-Roots of Unity):**
For every triple of spins `(tj₁, tj₂, tj₃)` and every complex non-root of unity `q : ℂˣ` outside
the explicit finite set `badSet tj₁ tj₂ tj₃`, BOTH Conjecture 4.1 (`AWFull`) and Conjecture 4.2
(`AWBlock`) hold unconditionally. -/
theorem crampe_vinet_zaimi_theorem_1_cofinite (tj₁ tj₂ tj₃ : ℕ)
    {q : ℂˣ} (hq : NotRootOfUnity q) (hgood : (q : ℂ) ∉ badSet tj₁ tj₂ tj₃) :
    Function.Bijective (φ_aw_full hq tj₁ tj₂ tj₃) ∧
    (∀ tk (hk : tk ∈ totalSpins tj₁ tj₂ tj₃),
      Function.Bijective (φ_aw_block hq tj₁ tj₂ tj₃ tk hk)) := by
  classical
  refine generic_conditions_of_eval_ne_zero hq tj₁ tj₂ tj₃ ?_ ?_ ?_ ?_
  · intro k₁ j₁ k₂ j₂ hk₁ hj₁ hk₂ hj₂ h1 h2
    refine aeval_complex_ne_zero (diffPoly_ne_zero h1 h2) fun hmem => hgood ?_
    simp only [badSet, Finset.mem_union]
    left; left
    refine Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_range.mpr (by omega), ?_⟩⟩⟩⟩
    simpa [h1, h2] using hmem
  · intro tk hk r₁ r₂ h12 hr₂
    refine aeval_complex_ne_zero (sValDiffPoly_ne_zero hk h12 hr₂) fun hmem => hgood ?_
    simp only [badSet, Finset.mem_union]
    left; right
    refine Finset.mem_biUnion.mpr ⟨tk, hk,
      Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_range.mpr (by omega), ?_⟩⟩⟩
    simpa [h12, hr₂] using hmem
  · intro tk hk hlo0 r hr T_B hTB_sub hTB_card T_D hTD_sub hTD_card hnot
    have h12 : tj₁ = tj₂ := by
      have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₁ tj₂ ≤ lowA tj₁ tj₂ tj₃ tk at this
      simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
    have h3k : tj₃ = tk := by
      have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk at this
      simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
    refine aeval_complex_ne_zero
      (traceSumPoly_ne_zero (by simpa [← h12, ← h3k] using hTB_sub)
        (by simpa [← h12, ← h3k] using hTD_sub) hnot) fun hmem => hgood ?_
    simp only [badSet, Finset.mem_union]
    right
    refine Finset.mem_biUnion.mpr ⟨tk, hk, ?_⟩
    rw [ite_eq_left hlo0]
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_left hr]
    refine Finset.mem_biUnion.mpr ⟨T_B, Finset.mem_powersetCard.mpr ⟨hTB_sub, hTB_card⟩,
      Finset.mem_biUnion.mpr ⟨T_D, Finset.mem_powersetCard.mpr ⟨hTD_sub, hTD_card⟩, ?_⟩⟩
    simpa [hnot] using hmem
  · intro tk hk hlo0 r hr T_B hTB_sub hTB_card hmem_TB
    have h12 : tj₁ = tj₂ := by
      have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₁ tj₂ ≤ lowA tj₁ tj₂ tj₃ tk at this
      simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
    have h3k : tj₃ = tk := by
      have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk at this
      simp only [hlo0, absDiff, Nat.max_def, Nat.min_def] at this; split_ifs at this <;> omega
    have hhi_le : 2 * r + 2 ≤ highA tj₁ tj₂ tj₃ tk := by
      have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
      have hev := highA_sub_lowA_even hk
      simp only [blockDim, hlo0] at hr ⊢; omega
    have ha : r + 1 ≤ tj₁ := by simp only [highA, h12, h3k] at hhi_le; omega
    have hb : r + 1 ≤ tj₃ := by simp only [highA, h12, h3k] at hhi_le; omega
    refine aeval_complex_ne_zero
      (traceSqPoly_ne_zero ha hb (by simpa [← h12, ← h3k] using hTB_sub) hmem_TB) fun hmem => hgood ?_
    simp only [badSet, Finset.mem_union]
    right
    refine Finset.mem_biUnion.mpr ⟨tk, hk, ?_⟩
    rw [ite_eq_left hlo0]
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_left hr]
    have hTD_ex : ∃ T_D ∈ (channelD tj₁ tj₂ tj₃ tk).powersetCard (r + 1), True := by
      have hcard : r + 1 ≤ (channelD tj₁ tj₂ tj₃ tk).card := by
        rw [card_channelD hk]; omega
      obtain ⟨T_D, hsub, hc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨T_D, Finset.mem_powersetCard.mpr ⟨hsub, hc⟩, trivial⟩
    rcases hTD_ex with ⟨T_D, hTD_mem, _⟩
    refine Finset.mem_biUnion.mpr ⟨T_B, Finset.mem_powersetCard.mpr ⟨hTB_sub, hTB_card⟩,
      Finset.mem_biUnion.mpr ⟨T_D, hTD_mem, ?_⟩⟩
    simpa [hmem_TB] using hmem

end Theorem1

end CrampeVinetZaimi
