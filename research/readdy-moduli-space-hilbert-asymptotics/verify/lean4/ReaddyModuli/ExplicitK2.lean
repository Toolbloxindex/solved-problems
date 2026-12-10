import ReaddyModuli.PositiveReplacement
import Mathlib.Tactic

namespace ReaddyModuli

open Finset PowerSeries MvPolynomial

/-! ## Section 1: Explicit Low-Order Values of `pPoly`, `ellPoly`, `epsShift`, and `cHat` -/

private theorem eq_zero_of_shift_diff_zero {Q : Polynomial ℚ}
    (hdiff : Q.comp (Polynomial.X + 1) - Q = 0) (h2 : Q.eval 2 = 0) : Q = 0 := by
  have hnat : ∀ n : ℕ, Q.eval ((n + 2 : ℕ) : ℚ) = 0 := by
    intro n
    induction n with
    | zero => simpa using h2
    | succ n ih =>
      have h := congrArg (Polynomial.eval ((n + 2 : ℕ) : ℚ)) hdiff
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at h
      have hcast : ((n + 2 : ℕ) : ℚ) + 1 = ((n + 1 + 2 : ℕ) : ℚ) := by push_cast; ring
      rw [hcast, ih, sub_zero] at h
      exact h
  by_contra hne
  have hsub : ∀ N : ℕ, (Finset.range N).image (fun n : ℕ => ((n + 2 : ℕ) : ℚ)) ⊆ Q.roots.toFinset := by
    intro N x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hnat n
  have hcard : ∀ N : ℕ, N ≤ Q.roots.toFinset.card := fun N => by
    have hinj : Set.InjOn (fun n : ℕ => ((n + 2 : ℕ) : ℚ)) (Finset.range N : Set ℕ) := by
      intro a _ b _ hab
      dsimp only at hab
      have h1 : (a + 2 : ℕ) = b + 2 := by exact_mod_cast hab
      omega
    calc
      N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image (fun n : ℕ => ((n + 2 : ℕ) : ℚ))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card (hsub N)
  have := hcard (Q.roots.toFinset.card + 1)
  omega

theorem pPoly_one :
    pPoly 1 = Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 -
      Polynomial.C (3 / 2 : ℚ) * Polynomial.X + 1 := by
  let P : Polynomial ℚ :=
    Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 - Polynomial.C (3 / 2 : ℚ) * Polynomial.X + 1
  suffices h0 : pPoly 1 - P = 0 from sub_eq_zero.mp h0
  apply eq_zero_of_shift_diff_zero
  · rw [Polynomial.sub_comp]
    have hP : P.comp (Polynomial.X + 1) - P = Polynomial.X - 1 := by
      dsimp only [P]
      simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
      have h12 : (Polynomial.C (1 / 2 : ℚ) : Polynomial ℚ) * 2 = 1 := by
        rw [show (2 : Polynomial ℚ) = Polynomial.C 2 by rw [map_ofNat], ← map_mul]
        norm_num
      have h32 : (Polynomial.C (3 / 2 : ℚ) : Polynomial ℚ) - Polynomial.C (1 / 2 : ℚ) = 1 := by
        rw [← map_sub]; norm_num
      linear_combination Polynomial.X * h12 - h32
    have hp : (pPoly 1).comp (Polynomial.X + 1) - pPoly 1 = Polynomial.X - 1 := by
      simpa [pPoly_zero] using pPoly_diff 0
    linear_combination hp - hP
  · rw [Polynomial.eval_sub, pPoly_eval_two 0]
    dsimp only [P]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num

theorem ellPoly_three :
    ellPoly 3 = Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X := by
  unfold ellPoly
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, neg_one_sq, one_smul,
    Polynomial.smul_eq_C_mul, Nat.cast_ofNat]
  have h13 : (Polynomial.C ((3 : ℚ)⁻¹) : Polynomial ℚ) = Polynomial.C (1 / 3 : ℚ) := by
    congr 1; norm_num
  have h3 : (Polynomial.C (1 / 3 : ℚ) : Polynomial ℚ) * 3 = 1 := by
    rw [show (3 : Polynomial ℚ) = Polynomial.C 3 by rw [map_ofNat], ← map_mul]
    norm_num
  rw [h13]
  linear_combination (Polynomial.X ^ 2 + Polynomial.X) * h3

theorem ellPoly_four :
    ellPoly 4 = -(Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 4) - Polynomial.X ^ 3 -
      Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (1 / 2 : ℚ) := by
  unfold ellPoly
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Polynomial.smul_eq_C_mul,
    Nat.cast_ofNat]
  have hneg : ((-1 : ℚ) ^ 3 : ℚ) = -1 := by norm_num
  have h14 : (Polynomial.C ((4 : ℚ)⁻¹) : Polynomial ℚ) = Polynomial.C (1 / 4 : ℚ) := by
    congr 1; norm_num
  have h4 : (Polynomial.C (1 / 4 : ℚ) : Polynomial ℚ) * 4 = 1 := by
    rw [show (4 : Polynomial ℚ) = Polynomial.C 4 by rw [map_ofNat], ← map_mul]
    norm_num
  have h6 : (Polynomial.C (1 / 4 : ℚ) : Polynomial ℚ) * 6 = Polynomial.C (3 / 2 : ℚ) := by
    rw [show (6 : Polynomial ℚ) = Polynomial.C 6 by rw [map_ofNat], ← map_mul]
    congr 1; norm_num
  have h2 : (Polynomial.C (1 / 4 : ℚ) : Polynomial ℚ) * 2 = Polynomial.C (1 / 2 : ℚ) := by
    rw [show (2 : Polynomial ℚ) = Polynomial.C 2 by rw [map_ofNat], ← map_mul]
    congr 1; norm_num
  rw [hneg, map_neg, map_one, h14]
  linear_combination -(Polynomial.X ^ 3 + Polynomial.X) * h4 - Polynomial.X ^ 2 * h6 - h2

theorem epsShift_two_two :
    epsShift 2 2 = Polynomial.C (3 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ) := by
  have h3 : (ellPoly 3).coeff 2 = 1 := by
    rw [ellPoly_three]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, ↓reduceIte]
    norm_num
  have h2 : (ellPoly 2).coeff 2 = -(1 / 2 : ℚ) := by
    rw [ellPoly_two]
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  unfold epsShift epsPoly
  simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, false_and, or_self, h3, h2]
  have h12 : (Polynomial.C (-(1 / 2 : ℚ)) : Polynomial ℚ) = -Polynomial.C (1 / 2 : ℚ) := map_neg _ _
  have h32 : (1 : Polynomial ℚ) + Polynomial.C (1 / 2 : ℚ) = Polynomial.C (3 / 2 : ℚ) := by
    rw [← map_one Polynomial.C, ← map_add]; congr 1; norm_num
  rw [map_one, h12]
  linear_combination Polynomial.X * h32

theorem epsShift_three_four : epsShift 3 4 = Polynomial.C (-(1 / 4 : ℚ)) := by
  unfold epsShift
  have htop := coeff_ellPoly_top 4 (by omega)
  norm_num at htop
  simp [htop]

/-- Helper to evaluate `[w^0]`, `[w^1]`, `[w^2]` of `PhiHat` and `EHat`. -/
private theorem coeff_zero_PhiHat : PowerSeries.coeff 0 PhiHat = 1 := by
  simp [PhiHat, pPoly_zero]

private theorem coeff_one_PhiHat : PowerSeries.coeff 1 PhiHat = 0 := by
  simp [PhiHat]

private theorem coeff_two_PhiHat :
    PowerSeries.coeff 2 PhiHat = Polynomial.monomial 1 (-pPoly 1) := by
  simp [PhiHat]

private theorem coeff_zero_EHat : PowerSeries.coeff 0 EHat = 0 := by
  simp [EHat]

private theorem coeff_one_EHat :
    PowerSeries.coeff 1 EHat =
      Polynomial.monomial 1 (-(2 * Polynomial.X - 1)) +
        Polynomial.monomial 2 (Polynomial.C (1 / 3 : ℚ)) := by
  simp only [EHat, PowerSeries.coeff_mk, Nat.one_ne_zero, ↓reduceIte]
  have hIcc : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp only [show (1 : ℕ) ≤ 2 * 1 by omega, show (1 : ℕ) ≤ 2 * 2 by omega, ↓reduceIte,
    show 2 * 1 - 1 = 1 by omega, show 2 * 2 - 1 = 3 by omega, epsShift_one_one, epsShift_two_three]

private theorem coeff_two_EHat :
    PowerSeries.coeff 2 EHat =
      Polynomial.monomial 1 (-(Polynomial.X ^ 2)) +
        Polynomial.monomial 2 (Polynomial.C (3 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ)) +
        Polynomial.monomial 3 (Polynomial.C (-(1 / 4 : ℚ))) := by
  simp only [EHat, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte]
  have hIcc : Finset.Icc 1 (2 + 1) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp only [show (2 : ℕ) ≤ 2 * 1 by omega, show (2 : ℕ) ≤ 2 * 2 by omega,
    show (2 : ℕ) ≤ 2 * 3 by omega, ↓reduceIte, show 2 * 1 - 2 = 0 by omega,
    show 2 * 2 - 2 = 2 by omega, show 2 * 3 - 2 = 4 by omega,
    epsShift_one_zero, epsShift_two_two, epsShift_three_four]
  abel

private theorem coeff_zero_exp_EHat :
    PowerSeries.coeff 0 ((PowerSeries.exp DefectCoeff).subst EHat) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_exp_subst constantCoeff_EHat]

private theorem coeff_one_exp_EHat :
    PowerSeries.coeff 1 ((PowerSeries.exp DefectCoeff).subst EHat) = PowerSeries.coeff 1 EHat := by
  have hhs : PowerSeries.HasSubst EHat := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_EHat
  rw [PowerSeries.coeff_subst' hhs, finsum_eq_sum_of_support_subset _ (s := range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [PowerSeries.coeff_exp, PowerSeries.coeff_one]
  · intro r hr
    rw [Function.mem_support] at hr; rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge; push Not at hge
    exact hr (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])

private theorem coeff_two_exp_EHat :
    PowerSeries.coeff 2 ((PowerSeries.exp DefectCoeff).subst EHat) =
      PowerSeries.coeff 2 EHat +
        (1 / 2 : ℚ) • (PowerSeries.coeff 1 EHat * PowerSeries.coeff 1 EHat) := by
  have hhs : PowerSeries.HasSubst EHat := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_EHat
  rw [PowerSeries.coeff_subst' hhs, finsum_eq_sum_of_support_subset _ (s := range 3)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : PowerSeries.coeff 2 (EHat ^ 0) = 0 := by rw [pow_zero, PowerSeries.coeff_one]; simp
    have h1 : PowerSeries.coeff 2 (EHat ^ 1) = PowerSeries.coeff 2 EHat := by rw [pow_one]
    have h2 : PowerSeries.coeff 2 (EHat ^ 2) = PowerSeries.coeff 1 EHat * PowerSeries.coeff 1 EHat := by
      rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [coeff_zero_EHat]
    rw [h0, h1, h2, PowerSeries.coeff_exp, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, map_one, one_smul, smul_zero, zero_add,
      Nat.factorial_two, Nat.cast_ofNat]
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
  · intro r hr
    rw [Function.mem_support] at hr; rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge; push Not at hge
    exact hr (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])

private theorem coeff_zero_FHat : PowerSeries.coeff 0 FHat = 1 := by
  unfold FHat
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one]
  simp [coeff_zero_PhiHat, coeff_zero_exp_EHat]

private theorem coeff_one_FHat :
    PowerSeries.coeff 1 FHat =
      Polynomial.monomial 1 (-(2 * Polynomial.X - 1)) +
        Polynomial.monomial 2 (Polynomial.C (1 / 3 : ℚ)) := by
  unfold FHat
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_zero_PhiHat, coeff_one_PhiHat, coeff_one_exp_EHat, coeff_one_EHat]

private theorem coeff_two_FHat :
    PowerSeries.coeff 2 FHat =
      Polynomial.monomial 1
          (-(Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2) +
            Polynomial.C (3 / 2 : ℚ) * Polynomial.X - 1) +
        Polynomial.monomial 2 (2 * Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) +
        Polynomial.monomial 3 (Polynomial.C (1 / 12 : ℚ) - Polynomial.C (2 / 3 : ℚ) * Polynomial.X) +
        Polynomial.monomial 4 (Polynomial.C (1 / 18 : ℚ)) := by
  unfold FHat
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by omega, coeff_zero_PhiHat,
    coeff_one_PhiHat, coeff_two_PhiHat, coeff_zero_exp_EHat, coeff_two_exp_EHat, one_mul, zero_mul,
    mul_one, add_zero, coeff_two_EHat, coeff_one_EHat]
  have hsq :
      (Polynomial.monomial 1 (-(2 * Polynomial.X - 1)) +
          Polynomial.monomial 2 (Polynomial.C (1 / 3 : ℚ))) *
        (Polynomial.monomial 1 (-(2 * Polynomial.X - 1)) +
          Polynomial.monomial 2 (Polynomial.C (1 / 3 : ℚ))) =
      Polynomial.monomial 2 ((2 * Polynomial.X - 1) ^ 2) +
        Polynomial.monomial 3 (-(Polynomial.C (2 / 3 : ℚ) * (2 * Polynomial.X - 1))) +
        Polynomial.monomial 4 (Polynomial.C (1 / 9 : ℚ)) := by
    rw [add_mul, mul_add, mul_add, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
      Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
    have h1 : (-(2 * Polynomial.X - 1) : Polynomial ℚ) * -(2 * Polynomial.X - 1) =
        (2 * Polynomial.X - 1) ^ 2 := by ring
    have h2 : Polynomial.monomial 3 (-(2 * Polynomial.X - 1) * Polynomial.C (1 / 3 : ℚ)) +
        Polynomial.monomial 3 (Polynomial.C (1 / 3 : ℚ) * -(2 * Polynomial.X - 1)) =
        Polynomial.monomial 3 (-(Polynomial.C (2 / 3 : ℚ) * (2 * Polynomial.X - 1))) := by
      rw [← map_add]
      congr 1
      have hc : (Polynomial.C (1 / 3 : ℚ) : Polynomial ℚ) + Polynomial.C (1 / 3 : ℚ) =
          Polynomial.C (2 / 3 : ℚ) := by rw [← map_add]; congr 1; norm_num
      linear_combination -(2 * Polynomial.X - 1) * hc
    have h3 : (Polynomial.C (1 / 3 : ℚ) : Polynomial ℚ) * Polynomial.C (1 / 3 : ℚ) =
        Polynomial.C (1 / 9 : ℚ) := by rw [← map_mul]; congr 1; norm_num
    rw [h1, h3]
    linear_combination h2
  rw [hsq, smul_add, smul_add]
  have hsmul_mono : ∀ (c : ℚ) (n : ℕ) (P : Polynomial ℚ),
      c • Polynomial.monomial n P = Polynomial.monomial n (Polynomial.C c * P) := by
    intro c n P
    apply Polynomial.ext; intro m
    rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs
    · rw [Polynomial.smul_eq_C_mul]
    · simp
  rw [hsmul_mono, hsmul_mono, hsmul_mono]
  apply Polynomial.ext; intro a
  simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
  match a with
  | 0 => simp
  | 1 =>
    simp [pPoly_one]
    have h12 : (1 : Polynomial ℚ) + Polynomial.C (2 : ℚ)⁻¹ = Polynomial.C (3 / 2 : ℚ) := by
      rw [← map_one Polynomial.C, ← map_add]; congr 1; norm_num
    linear_combination -Polynomial.X ^ 2 * h12
  | 2 =>
    simp
    have h4 : (Polynomial.C (2 : ℚ)⁻¹ : Polynomial ℚ) * 4 = 2 := by
      rw [show (4 : Polynomial ℚ) = Polynomial.C 4 by rw [map_ofNat], ← map_mul,
        show (2 : Polynomial ℚ) = Polynomial.C 2 by rw [map_ofNat]]
      congr 1; norm_num
    have h32 : Polynomial.C (3 / 2 : ℚ) - (Polynomial.C (2 : ℚ)⁻¹ : Polynomial ℚ) * 4 =
        -Polynomial.C (2 : ℚ)⁻¹ := by
      rw [h4, show (2 : Polynomial ℚ) = Polynomial.C 2 by rw [map_ofNat], ← map_sub, ← map_neg]
      congr 1; norm_num
    linear_combination Polynomial.X ^ 2 * h4 + Polynomial.X * h32
  | 3 =>
    simp
    have h12 : -(Polynomial.C (4 : ℚ)⁻¹ : Polynomial ℚ) +
        Polynomial.C (2 : ℚ)⁻¹ * Polynomial.C (2 / 3 : ℚ) = Polynomial.C (12 : ℚ)⁻¹ := by
      rw [← map_neg, ← map_mul, ← map_add]; congr 1; norm_num
    have h23 : (Polynomial.C (2 : ℚ)⁻¹ : Polynomial ℚ) * Polynomial.C (2 / 3 : ℚ) * 2 =
        Polynomial.C (2 / 3 : ℚ) := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 by rw [map_ofNat], ← map_mul, ← map_mul]
      congr 1; norm_num
    linear_combination h12 - Polynomial.X * h23
  | 4 =>
    simp
    rw [← map_mul]; congr 1; norm_num
  | k + 5 =>
    simp

theorem cHat_0_0 : cHat 0 0 = 1 := by
  unfold cHat; rw [coeff_zero_FHat]; simp

theorem cHat_0_1 : cHat 0 1 = 0 := by
  unfold cHat; rw [coeff_one_FHat]; simp [Polynomial.coeff_monomial]

theorem cHat_1_1 : cHat 1 1 = -(2 * Polynomial.X - 1) := by
  unfold cHat; rw [coeff_one_FHat]; simp [Polynomial.coeff_monomial]

theorem cHat_2_1 : cHat 2 1 = Polynomial.C (1 / 3 : ℚ) := by
  unfold cHat; rw [coeff_one_FHat]; simp [Polynomial.coeff_monomial]

theorem cHat_0_2 : cHat 0 2 = 0 := by
  unfold cHat; rw [coeff_two_FHat]; simp [Polynomial.coeff_monomial]

theorem cHat_1_2 :
    cHat 1 2 = -(Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2) +
      Polynomial.C (3 / 2 : ℚ) * Polynomial.X - 1 := by
  unfold cHat; rw [coeff_two_FHat]; simp [Polynomial.coeff_monomial]

theorem cHat_2_2 :
    cHat 2 2 = 2 * Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by
  unfold cHat; rw [coeff_two_FHat]; simp [Polynomial.coeff_monomial]

theorem cHat_3_2 :
    cHat 3 2 = Polynomial.C (1 / 12 : ℚ) - Polynomial.C (2 / 3 : ℚ) * Polynomial.X := by
  unfold cHat; rw [coeff_two_FHat]; simp [Polynomial.coeff_monomial]

theorem cHat_4_2 : cHat 4 2 = Polynomial.C (1 / 18 : ℚ) := by
  unfold cHat; rw [coeff_two_FHat]; simp [Polynomial.coeff_monomial]

/-! ## Section 2: Closed Forms for `R_poly 0`, `R_poly 1`, and `R_poly 2` -/

private theorem fallingMvAt_zero (L : MvPolynomial (Fin 2) ℚ) : fallingMvAt L 0 = 1 := by
  simp [fallingMvAt]

private theorem fallingMvAt_succ (L : MvPolynomial (Fin 2) ℚ) (n : ℕ) :
    fallingMvAt L (n + 1) = fallingMvAt L n * (L - (n : MvPolynomial (Fin 2) ℚ)) := by
  unfold fallingMvAt
  rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast]

private theorem fallingMvAt_one (L : MvPolynomial (Fin 2) ℚ) : fallingMvAt L 1 = L := by
  simp [fallingMvAt_succ, fallingMvAt_zero]

private theorem fallingMvAt_two (L : MvPolynomial (Fin 2) ℚ) :
    fallingMvAt L 2 = L * (L - 1) := by
  rw [fallingMvAt_succ, fallingMvAt_one, Nat.cast_one]

private theorem fallingMvAt_three (L : MvPolynomial (Fin 2) ℚ) :
    fallingMvAt L 3 = L * (L - 1) * (L - 2) := by
  rw [fallingMvAt_succ, fallingMvAt_two, Nat.cast_ofNat]

private theorem fallingMvAt_four (L : MvPolynomial (Fin 2) ℚ) :
    fallingMvAt L 4 = L * (L - 1) * (L - 2) * (L - 3) := by
  rw [fallingMvAt_succ, fallingMvAt_three, Nat.cast_ofNat]

private theorem fallingMv_eq_fallingMvAt (v : Fin 2) (m : ℕ) :
    fallingMv v m = fallingMvAt (MvPolynomial.X v) m := rfl

private theorem inner_sum_0 (k : ℕ) :
    (∑ a ∈ range (2 * 0 + 1),
        MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
          Polynomial.aeval (MvPolynomial.X 1) (cHat a 0)) =
      (MvPolynomial.X 1) ^ k := by
  simp [cHat_0_0, fallingMv_eq_fallingMvAt, fallingMvAt_zero]

private theorem inner_sum_1 (k : ℕ) :
    (∑ a ∈ range (2 * 1 + 1),
        MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
          Polynomial.aeval (MvPolynomial.X 1) (cHat a 1)) =
      (MvPolynomial.X 1) ^ k *
        ((-2) * MvPolynomial.X 0 * (-(2 * MvPolynomial.X 1 - 1)) +
          4 * MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) * MvPolynomial.C (1 / 3 : ℚ)) := by
  rw [show 2 * 1 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [cHat_0_1, cHat_1_1, cHat_2_1]
  simp only [fallingMv_eq_fallingMvAt, fallingMvAt_zero, fallingMvAt_one, fallingMvAt_two,
    map_zero, map_one, map_neg, map_sub, map_mul, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq, pow_one, mul_zero, zero_add]
  have hp2 : (MvPolynomial.C ((-2 : ℚ) ^ 2) : MvPolynomial (Fin 2) ℚ) = 4 := by
    rw [show ((-2 : ℚ) ^ 2) = 4 by norm_num, map_ofNat]
  rw [hp2]
  ring

private theorem inner_sum_2 (k : ℕ) :
    (∑ a ∈ range (2 * 2 + 1),
        MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
          Polynomial.aeval (MvPolynomial.X 1) (cHat a 2)) =
      (MvPolynomial.X 1) ^ k *
        ((-2) * MvPolynomial.X 0 *
            (-(MvPolynomial.C (3 / 2 : ℚ) * (MvPolynomial.X 1) ^ 2) +
              MvPolynomial.C (3 / 2 : ℚ) * MvPolynomial.X 1 - 1) +
          4 * MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) *
            (2 * (MvPolynomial.X 1) ^ 2 - MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 1) +
          (-8) * MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 - 2) *
            (MvPolynomial.C (1 / 12 : ℚ) - MvPolynomial.C (2 / 3 : ℚ) * MvPolynomial.X 1) +
          16 * MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 - 2) *
            (MvPolynomial.X 0 - 3) * MvPolynomial.C (1 / 18 : ℚ)) := by
  rw [show 2 * 2 + 1 = 5 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [cHat_0_2, cHat_1_2, cHat_2_2, cHat_3_2, cHat_4_2]
  simp only [fallingMv_eq_fallingMvAt, fallingMvAt_zero, fallingMvAt_one, fallingMvAt_two,
    fallingMvAt_three, fallingMvAt_four, map_zero, map_one, map_neg, map_sub, map_add, map_mul,
    map_pow, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    pow_one, mul_zero, zero_add]
  ring

/-- Exact closed form `R_0(s, t) = 1` (recovers Readdy Theorem 2.7). -/
theorem R_poly_zero_closed : R_poly 0 = 1 := by
  unfold R_poly
  rw [Finset.sum_range_one, inner_sum_0]
  simp [chooseMvAt, fallingMvAt_zero]

/-- Exact closed form `R_1(s, t) = (2/3) s t (5 s + 9 t - 8)` (recovers Readdy Theorem 2.9). -/
theorem R_poly_one_closed :
    R_poly 1 =
      MvPolynomial.C (2 / 3 : ℚ) * MvPolynomial.X 0 * MvPolynomial.X 1 *
        (5 * MvPolynomial.X 0 + 9 * MvPolynomial.X 1 - 8) := by
  unfold R_poly
  rw [Finset.sum_range_succ, Finset.sum_range_one, inner_sum_0, inner_sum_1]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, map_zero, sub_zero, pow_one,
    chooseMvAt, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
    fallingMvAt_zero, fallingMvAt_one]
  have h13 : (MvPolynomial.C (1 / 3 : ℚ) : MvPolynomial (Fin 2) ℚ) * 4 =
      MvPolynomial.C (2 / 3 : ℚ) * 2 := by
    rw [show (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 4 by rw [map_ofNat],
      show (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 2 by rw [map_ofNat],
      ← map_mul, ← map_mul]
    congr 1; norm_num
  have h2 : (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (2 / 3 : ℚ) * 3 := by
    rw [show (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 2 by rw [map_ofNat],
      show (3 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 3 by rw [map_ofNat], ← map_mul]
    congr 1; norm_num
  have h4 : (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (2 / 3 : ℚ) * 6 := by
    rw [show (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 4 by rw [map_ofNat],
      show (6 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 6 by rw [map_ofNat], ← map_mul]
    congr 1; norm_num
  linear_combination (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) * MvPolynomial.X 1) * h13 +
    (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1 - 2)) * h2 +
    (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) * h4

/-- Theorem 2(c) part 1: exact closed form for `R_poly 2` (degree 6). -/
theorem R_poly_two_closed :
    R_poly 2 =
      MvPolynomial.C (1 / 9 : ℚ) * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 *
        (50 * (MvPolynomial.X 0) ^ 3 + 180 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 -
         213 * (MvPolynomial.X 0) ^ 2 + 162 * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 -
         414 * MvPolynomial.X 0 * MvPolynomial.X 1 + 271 * MvPolynomial.X 0 -
         90 * (MvPolynomial.X 1 - 1) ^ 2) := by
  let S : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let T : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  have hexp :
      R_poly 2 =
        MvPolynomial.C (1 / 2 : ℚ) * (S + T - 1) * (S + T - 2) * (2 * S) * (2 * S - 1) * T ^ 2 +
        (S + T - 1) * (2 * S - 1) * T ^ 2 *
          ((-2) * S * (-(2 * T - 1)) + 4 * S * (S - 1) * MvPolynomial.C (1 / 3 : ℚ)) +
        T ^ 2 *
          ((-2) * S * (-(MvPolynomial.C (3 / 2 : ℚ) * T ^ 2) + MvPolynomial.C (3 / 2 : ℚ) * T - 1) +
           4 * S * (S - 1) * (2 * T ^ 2 - MvPolynomial.C (1 / 2 : ℚ) * T) +
           (-8) * S * (S - 1) * (S - 2) * (MvPolynomial.C (1 / 12 : ℚ) - MvPolynomial.C (2 / 3 : ℚ) * T) +
           16 * S * (S - 1) * (S - 2) * (S - 3) * MvPolynomial.C (1 / 18 : ℚ)) := by
    unfold R_poly
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      inner_sum_0, inner_sum_1, inner_sum_2]
    simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, Nat.cast_zero, Nat.cast_one,
      map_zero, map_one, sub_zero, chooseMvAt, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, inv_one, one_mul,
      fallingMvAt_zero, fallingMvAt_one, fallingMvAt_two]
    have hinv2 : (MvPolynomial.C ((2 : ℚ)⁻¹) : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.C (1 / 2 : ℚ) := by
      congr 1; norm_num
    rw [hinv2]
    dsimp only [S, T]
    ring
  rw [hexp]
  -- Multiply both sides by `9` (in `MvPolynomial (Fin 2) ℚ`, where `9 = C 9` is non-zero-divisor)!
  have hmul9 : ∀ P Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.C (9 : ℚ) * P = MvPolynomial.C (9 : ℚ) * Q → P = Q := by
    intro P Q h
    have h1 := congrArg (MvPolynomial.C (1 / 9 : ℚ) * ·) h
    simp only [← mul_assoc, ← map_mul] at h1
    norm_num at h1
    simpa using h1
  apply hmul9
  have hC19 : (MvPolynomial.C (9 : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C (1 / 9 : ℚ) = 1 := by
    rw [← map_mul]; norm_num
  have hC12 : (MvPolynomial.C (9 : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C (1 / 2 : ℚ) * 2 = 9 := by
    rw [show (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 2 by rw [map_ofNat], ← map_mul, ← map_mul]
    norm_num; exact map_ofNat _ _
  have hC13 : (MvPolynomial.C (9 : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C (1 / 3 : ℚ) = 3 := by
    rw [← map_mul]; norm_num; exact map_ofNat _ _
  have hC32 : (MvPolynomial.C (9 : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C (3 / 2 : ℚ) * 2 = 27 := by
    rw [show (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 2 by rw [map_ofNat], ← map_mul, ← map_mul]
    norm_num; exact map_ofNat _ _
  have hC112 : (MvPolynomial.C (9 : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C (1 / 12 : ℚ) * 8 = 6 := by
    rw [show (8 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 8 by rw [map_ofNat], ← map_mul, ← map_mul]
    norm_num; exact map_ofNat _ _
  have hC23 : (MvPolynomial.C (9 : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C (2 / 3 : ℚ) = 6 := by
    rw [← map_mul]; norm_num; exact map_ofNat _ _
  have hC118 : (MvPolynomial.C (9 : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C (1 / 18 : ℚ) * 16 = 8 := by
    rw [show (16 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 16 by rw [map_ofNat], ← map_mul, ← map_mul]
    norm_num; exact map_ofNat _ _
  have hC9 : (MvPolynomial.C (9 : ℚ) : MvPolynomial (Fin 2) ℚ) = 9 := by rw [map_ofNat]
  -- Eliminate all `C (p/q)` constants simultaneously via `linear_combination`!
  change MvPolynomial.C (9 : ℚ) * _ =
    MvPolynomial.C (9 : ℚ) * (MvPolynomial.C (1 / 9 : ℚ) * S * T ^ 2 *
      (50 * S ^ 3 + 180 * S ^ 2 * T - 213 * S ^ 2 + 162 * S * T ^ 2 -
       414 * S * T + 271 * S - 90 * (T - 1) ^ 2))
  linear_combination
    (S * (S + T - 1) * (S + T - 2) * (2 * S - 1) * T ^ 2 -
      2 * S * (S - 1) * T ^ 3) * hC12 +
    (4 * S * (S - 1) * (S + T - 1) * (2 * S - 1) * T ^ 2) * hC13 +
    (S * T ^ 2 * (T ^ 2 - T)) * hC32 +
    (-(S * (S - 1) * (S - 2) * T ^ 2)) * hC112 +
    (8 * S * (S - 1) * (S - 2) * T ^ 3) * hC23 +
    (S * (S - 1) * (S - 2) * (S - 3) * T ^ 2) * hC118 +
    ((S + T - 1) * (2 * S - 1) * T ^ 2 * (-2 * S * -(2 * T - 1)) +
      T ^ 2 * (2 * S + 8 * S * (S - 1) * T ^ 2)) * hC9 -
    (S * T ^ 2 * (50 * S ^ 3 + 180 * S ^ 2 * T - 213 * S ^ 2 + 162 * S * T ^ 2 -
      414 * S * T + 271 * S - 90 * (T - 1) ^ 2)) * hC19

/-! ## Section 3: Partial-Fraction Formula Along `t = 2` and Irreducible Prime-Pole Witness -/

/-- Exact evaluation `Q_2(s, 2) = (50 s^2 + 197 s + 288)/18 + 11/(s - 1)` for all `s ≥ 2`. -/
theorem Q2_line_t2 (s : ℕ) (hs : 2 ≤ s) :
    HasExpPolyCoeff (fSeries (s + 1)) (2 * s - 2) 2
      (readdyScale 2 s 2 *
        (((50 * (s : ℚ) ^ 2 + 197 * (s : ℚ) + 288) / 18) + 11 / ((s : ℚ) - 1))) := by
  have hbase := R_poly_hasExpPolyCoeff 2 s 2 (by omega) (by omega)
  have hst : s + 2 - 1 = s + 1 := by omega
  rw [hst] at hbase
  have heq :
      unshiftedScale 2 s 2 * evalNat (R_poly 2) s 2 =
      readdyScale 2 s 2 *
        (((50 * (s : ℚ) ^ 2 + 197 * (s : ℚ) + 288) / 18) + 11 / ((s : ℚ) - 1)) := by
    rw [R_poly_two_closed]
    unfold unshiftedScale readdyScale evalNat
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      map_one, map_mul, map_add, map_sub, map_pow, map_ofNat, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hfac : (s.factorial : ℚ) = (s : ℚ) * ((s : ℚ) - 1) * ((s - 2).factorial : ℚ) := by
      have hnat : s.factorial = s * (s - 1) * (s - 2).factorial := by
        have h1 : s = (s - 2) + 2 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
        have h2 : s - 2 + 1 = s - 1 := by omega
        have h3 : s - 1 + 1 = s := by omega
        rw [h2, h3]
        ring
      have hcast : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hq : (s.factorial : ℚ) = (s : ℚ) * ((s - 1 : ℕ) : ℚ) * ((s - 2).factorial : ℚ) := by
        exact_mod_cast hnat
      rw [hq, hcast]
    have h2pow : (2 : ℚ) ^ s = (2 : ℚ) ^ (s - 2) * 4 := by
      have h1 : s = (s - 2) + 2 := by omega
      conv_lhs => rw [h1, pow_add]
      norm_num
    have hs0 : (s : ℚ) ≠ 0 := by positivity
    have hs1 : ((s : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
      linarith
    have hsf : ((s - 2).factorial : ℚ) ≠ 0 := by positivity
    have h2s : (2 : ℚ) ^ (s - 2) ≠ 0 := by positivity
    rw [hfac, h2pow]
    field_simp [hs0, hs1, hsf, h2s]
    ring
  rwa [heq] at hbase

/-- Theorem 2(c) part 3: Irreducible prime-pole witness.
    For every prime `p ∉ {2, 3, 11}`, `p` divides the reduced denominator of `Q_2(p + 1, 2)`. -/
theorem Q2_prime_pole_witness (p : ℕ) (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp11 : p ≠ 11) :
    let q : ℚ := ((50 * ((p + 1 : ℕ) : ℚ) ^ 2 + 197 * ((p + 1 : ℕ) : ℚ) + 288) / 18) +
                  11 / (((p + 1 : ℕ) : ℚ) - 1)
    p ∣ q.den := by
  intro q
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq_eq : q = (((p : ℤ) * (50 * (p : ℤ) ^ 2 + 297 * (p : ℤ) + 535) + 198 : ℤ) : ℚ) /
      ((18 * (p : ℤ) : ℤ) : ℚ) := by
    dsimp only [q]
    push_cast
    field_simp [hp0]
    ring
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcross_q : (q.num : ℚ) * ((18 * (p : ℤ) : ℤ) : ℚ) =
      (((p : ℤ) * (50 * (p : ℤ) ^ 2 + 297 * (p : ℤ) + 535) + 198 : ℤ) : ℚ) * (q.den : ℚ) := by
    have hrat := (Rat.num_div_den q).trans hq_eq
    have h18p : ((18 * (p : ℤ) : ℤ) : ℚ) ≠ 0 := by
      push_cast; exact mul_ne_zero (by norm_num) hp0
    exact (div_eq_div_iff hden_ne h18p).mp hrat
  have hcross : q.num * (18 * (p : ℤ)) =
      ((p : ℤ) * (50 * (p : ℤ) ^ 2 + 297 * (p : ℤ) + 535) + 198) * (q.den : ℤ) := by
    exact_mod_cast hcross_q
  have hp_dvd_prod : (p : ℤ) ∣ 198 * (q.den : ℤ) := by
    refine ⟨q.num * 18 - (50 * (p : ℤ) ^ 2 + 297 * (p : ℤ) + 535) * (q.den : ℤ), ?_⟩
    linarith
  have hp_dvd_nat : p ∣ 198 * q.den := by exact_mod_cast hp_dvd_prod
  rcases hp.dvd_mul.mp hp_dvd_nat with hp_dvd_198 | hp_dvd_den
  · exfalso
    have h198 : (198 : ℕ) = 2 * (3 * (3 * 11)) := by norm_num
    rw [h198] at hp_dvd_198
    rcases hp.dvd_mul.mp hp_dvd_198 with h2 | hrest
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · rcases hp.dvd_mul.mp hrest with h3 | hrest2
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
      · rcases hp.dvd_mul.mp hrest2 with h3' | h11
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3')
        · exact hp11 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h11)
  · exact hp_dvd_den

end ReaddyModuli
