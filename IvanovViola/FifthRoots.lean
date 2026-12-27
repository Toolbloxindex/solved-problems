module

public import IvanovViola.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Fifth Roots of Unity and the Golden Ratio

This module proves the algebraic and geometric identities for the golden ratio
`g = (1 + sqrt 5) / 2`, `h = g - 1`, and the primitive fifth root of unity
`z = exp(2 * pi * i / 5)`, including:
- `2 * Re(z) = h` and `2 * Re(z^2) = -g`,
- the adjacent-skip identity `z^k + z^{k+2} = h * z^{k+1}`,
- the exact powers `(1 + z)^n = (1 + z^4)^n = g^n` and `(1 + z^2)^n = (1 + z^3)^n = h^n`
  whenever `10 ∣ n`,
- conjugation of `Qsum` under bitwise complementation whenever `5 ∣ n`, and
- fifth-root orthogonality.
-/

@[expose] public section


namespace IvanovViola

open scoped BigOperators

section GoldenRatio

/-- Golden ratio `g = (1 + sqrt 5) / 2`. -/
noncomputable def goldenG : ℝ := (1 + Real.sqrt 5) / 2

/-- Conjugate ratio `h = g - 1 = (sqrt 5 - 1) / 2`. -/
noncomputable def goldenH : ℝ := goldenG - 1

lemma goldenH_eq : goldenH = (Real.sqrt 5 - 1) / 2 := by
  unfold goldenH goldenG
  ring

lemma sq_sqrt_five : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

lemma goldenG_sq : goldenG ^ 2 = goldenG + 1 := by
  unfold goldenG
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt_five
  nlinarith

lemma goldenG_sq_eq_two_add_h : goldenG ^ 2 = 2 + goldenH := by
  unfold goldenH
  linarith [goldenG_sq]

lemma goldenH_sq : goldenH ^ 2 = 1 - goldenH := by
  unfold goldenH
  nlinarith [goldenG_sq]

lemma goldenG_mul_goldenH : goldenG * goldenH = 1 := by
  unfold goldenH
  nlinarith [goldenG_sq]

lemma goldenG_sub_goldenH : goldenG - goldenH = 1 := by
  unfold goldenH
  ring

lemma goldenG_add_goldenH : goldenG + goldenH = Real.sqrt 5 := by
  unfold goldenH goldenG
  ring

lemma sqrt_five_gt : (222 : ℝ) / 100 < Real.sqrt 5 := by
  have hsq : ((222 : ℝ) / 100) ^ 2 < 5 := by norm_num
  have hpos : (0 : ℝ) ≤ (222 : ℝ) / 100 := by norm_num
  nlinarith [sq_sqrt_five, Real.sqrt_nonneg 5]

lemma sqrt_five_lt : Real.sqrt 5 < (224 : ℝ) / 100 := by
  have hsq : (5 : ℝ) < ((224 : ℝ) / 100) ^ 2 := by norm_num
  have hpos : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith [sq_sqrt_five]

lemma goldenG_gt : (161 : ℝ) / 100 < goldenG := by
  unfold goldenG
  linarith [sqrt_five_gt]

lemma goldenG_lt : goldenG < (162 : ℝ) / 100 := by
  unfold goldenG
  linarith [sqrt_five_lt]

lemma goldenH_gt : (61 : ℝ) / 100 < goldenH := by
  unfold goldenH
  linarith [goldenG_gt]

lemma goldenH_lt : goldenH < (62 : ℝ) / 100 := by
  unfold goldenH
  linarith [goldenG_lt]

lemma goldenG_pos : 0 < goldenG := by linarith [goldenG_gt]

lemma goldenH_pos : 0 < goldenH := by linarith [goldenH_gt]

lemma goldenH_div_goldenG : goldenH / goldenG = 1 / goldenG ^ 2 := by
  have hg : goldenG ≠ 0 := ne_of_gt goldenG_pos
  field_simp [hg]
  linarith [goldenG_mul_goldenH]

end GoldenRatio

section FifthRoot

lemma zeta5_eq_exp_mul_I :
    zeta5 = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
  unfold zeta5
  congr 1
  push_cast
  ring

lemma zeta5_pow_eq_exp (k : ℕ) :
    zeta5 ^ k = Complex.exp ((((k : ℝ) * (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
  rw [zeta5_eq_exp_mul_I, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  rw [zeta5_pow_eq_exp 5]
  have h : ((((5 : ℕ) : ℝ) * (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma zeta5_pow_mod (k : ℕ) : zeta5 ^ k = zeta5 ^ (k % 5) := by
  conv_lhs => rw [← Nat.div_add_mod k 5]
  rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]

lemma zeta5_pow_zmod5 (k : ℕ) : zeta5 ^ k = zeta5 ^ ((k : ZMod 5).val) := by
  rw [ZMod.val_natCast, zeta5_pow_mod]

lemma zeta5_pow_of_dvd {n : ℕ} (h : 5 ∣ n) : zeta5 ^ n = 1 := by
  rcases h with ⟨m, rfl⟩
  rw [pow_mul, zeta5_pow_five, one_pow]

lemma zeta5_re_eq_cos : zeta5.re = Real.cos (2 * Real.pi / 5) := by
  rw [zeta5_eq_exp_mul_I, Complex.exp_ofReal_mul_I_re]

lemma zeta5_im_eq_sin : zeta5.im = Real.sin (2 * Real.pi / 5) := by
  rw [zeta5_eq_exp_mul_I, Complex.exp_ofReal_mul_I_im]

lemma zeta5_re_pos : 0 < zeta5.re := by
  rw [zeta5_re_eq_cos]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

lemma zeta5_im_pos : 0 < zeta5.im := by
  rw [zeta5_im_eq_sin]
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

lemma zeta5_ne_one : zeta5 ≠ 1 := by
  intro h
  have him : zeta5.im = (1 : ℂ).im := congrArg Complex.im h
  simp only [Complex.one_im] at him
  linarith [zeta5_im_pos]

lemma zeta5_geom_sum : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  have hmul : (zeta5 - 1) * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = 0 := by
    have hpow := zeta5_pow_five
    linear_combination hpow
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr zeta5_ne_one)

lemma star_zeta5 : starRingEnd ℂ zeta5 = zeta5 ^ 4 := by
  have h1 : zeta5 * starRingEnd ℂ zeta5 = 1 := by
    rw [Complex.mul_conj', norm_zeta5]
    norm_num
  have h2 : zeta5 * zeta5 ^ 4 = 1 := by
    calc
      zeta5 * zeta5 ^ 4 = zeta5 ^ 5 := by ring
      _ = 1 := zeta5_pow_five
  have hne : zeta5 ≠ 0 := by
    intro h0
    have hn := norm_zeta5
    rw [h0, norm_zero] at hn
    norm_num at hn
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma star_zeta5_pow (k : ℕ) : starRingEnd ℂ (zeta5 ^ k) = zeta5 ^ (4 * k) := by
  rw [map_pow, star_zeta5, ← pow_mul]

lemma star_zeta5_sq : starRingEnd ℂ (zeta5 ^ 2) = zeta5 ^ 3 := by
  rw [star_zeta5_pow 2, zeta5_pow_mod]

lemma star_zeta5_cube : starRingEnd ℂ (zeta5 ^ 3) = zeta5 ^ 2 := by
  rw [star_zeta5_pow 3, zeta5_pow_mod]

lemma star_zeta5_four : starRingEnd ℂ (zeta5 ^ 4) = zeta5 := by
  rw [star_zeta5_pow 4, zeta5_pow_mod]
  simp

lemma zeta5_add_pow_four : zeta5 + zeta5 ^ 4 = ((2 * zeta5.re : ℝ) : ℂ) := by
  rw [← star_zeta5, Complex.add_conj]

lemma zeta5_sq_add_cube : zeta5 ^ 2 + zeta5 ^ 3 = ((2 * (zeta5 ^ 2).re : ℝ) : ℂ) := by
  rw [← star_zeta5_sq, Complex.add_conj]

lemma two_mul_zeta5_re : 2 * zeta5.re = goldenH := by
  set c : ℝ := 2 * zeta5.re
  set d : ℝ := 2 * (zeta5 ^ 2).re
  have hsum_c : (1 : ℂ) + (c : ℂ) + (d : ℂ) = 0 := by
    have h1 : (c : ℂ) = zeta5 + zeta5 ^ 4 := zeta5_add_pow_four.symm
    have h2 : (d : ℂ) = zeta5 ^ 2 + zeta5 ^ 3 := zeta5_sq_add_cube.symm
    rw [h1, h2]
    linear_combination zeta5_geom_sum
  have hsum : 1 + c + d = 0 := by
    have hre := congrArg Complex.re hsum_c
    simpa using hre
  have hsq_c : (c : ℂ) ^ 2 = 2 + (d : ℂ) := by
    have h1 : (c : ℂ) = zeta5 + zeta5 ^ 4 := zeta5_add_pow_four.symm
    have h2 : (d : ℂ) = zeta5 ^ 2 + zeta5 ^ 3 := zeta5_sq_add_cube.symm
    rw [h1, h2]
    have hp := zeta5_pow_five
    calc
      (zeta5 + zeta5 ^ 4) ^ 2
          = zeta5 ^ 2 + 2 * zeta5 ^ 5 + zeta5 ^ 3 * zeta5 ^ 5 := by ring
      _ = zeta5 ^ 2 + 2 * 1 + zeta5 ^ 3 * 1 := by rw [hp]
      _ = 2 + (zeta5 ^ 2 + zeta5 ^ 3) := by ring
  have hsq : c ^ 2 = 2 + d := by
    have hre := congrArg Complex.re hsq_c
    simpa [sq] using hre
  have hquad : (2 * c + 1) ^ 2 = 5 := by nlinarith
  have hcpos : 0 < c := by
    dsimp [c]
    linarith [zeta5_re_pos]
  have h2c : 2 * c + 1 = Real.sqrt 5 := by
    have hnonneg : 0 ≤ 2 * c + 1 := by linarith
    have hsqrt := congrArg Real.sqrt hquad
    rw [Real.sqrt_sq hnonneg] at hsqrt
    exact hsqrt
  rw [goldenH_eq]
  linarith

lemma two_mul_zeta5_sq_re : 2 * (zeta5 ^ 2).re = -goldenG := by
  have hsum_c :
      (1 : ℂ) + ((2 * zeta5.re : ℝ) : ℂ) + ((2 * (zeta5 ^ 2).re : ℝ) : ℂ) = 0 := by
    rw [← zeta5_add_pow_four, ← zeta5_sq_add_cube]
    linear_combination zeta5_geom_sum
  have hsum : 1 + 2 * zeta5.re + 2 * (zeta5 ^ 2).re = 0 := by
    have hre := congrArg Complex.re hsum_c
    simpa using hre
  rw [two_mul_zeta5_re] at hsum
  unfold goldenH at hsum
  linarith

lemma zeta5_add_pow_four_eq_goldenH : zeta5 + zeta5 ^ 4 = (goldenH : ℂ) := by
  rw [zeta5_add_pow_four, two_mul_zeta5_re]

lemma zeta5_sq_add_cube_eq_neg_goldenG : zeta5 ^ 2 + zeta5 ^ 3 = (-goldenG : ℂ) := by
  rw [zeta5_sq_add_cube, two_mul_zeta5_sq_re]
  push_cast
  ring

lemma zeta5_re : zeta5.re = goldenH / 2 := by
  linarith [two_mul_zeta5_re]

lemma zeta5_sq_re : (zeta5 ^ 2).re = -goldenG / 2 := by
  linarith [two_mul_zeta5_sq_re]

lemma zeta5_cube_re : (zeta5 ^ 3).re = -goldenG / 2 := by
  rw [← star_zeta5_sq, Complex.conj_re, zeta5_sq_re]

lemma zeta5_four_re : (zeta5 ^ 4).re = goldenH / 2 := by
  rw [← star_zeta5, Complex.conj_re, zeta5_re]

/-- Key geometric identity: `z^k + z^{k+2} = h * z^{k+1}` for all `k`. -/
lemma zeta5_step_two (k : ℕ) :
    zeta5 ^ k + zeta5 ^ (k + 2) = (goldenH : ℂ) * zeta5 ^ (k + 1) := by
  rw [← zeta5_add_pow_four_eq_goldenH]
  have hp := zeta5_pow_five
  calc
    zeta5 ^ k + zeta5 ^ (k + 2)
        = zeta5 ^ k * 1 + zeta5 ^ (k + 2) := by ring
    _ = zeta5 ^ k * zeta5 ^ 5 + zeta5 ^ (k + 2) := by rw [hp]
    _ = (zeta5 + zeta5 ^ 4) * zeta5 ^ (k + 1) := by ring

lemma one_add_zeta5_eq : 1 + zeta5 = (-goldenG : ℂ) * zeta5 ^ 3 := by
  rw [← zeta5_sq_add_cube_eq_neg_goldenG]
  have hp := zeta5_pow_five
  calc
    1 + zeta5 = zeta5 ^ 5 + zeta5 * zeta5 ^ 5 := by rw [hp]; ring
    _ = (zeta5 ^ 2 + zeta5 ^ 3) * zeta5 ^ 3 := by ring

lemma one_add_zeta5_ne_zero : 1 + zeta5 ≠ 0 := by
  rw [one_add_zeta5_eq]
  apply mul_ne_zero
  · have hg : (goldenG : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt goldenG_pos)
    exact neg_ne_zero.mpr hg
  · apply pow_ne_zero
    intro h0
    have hn := norm_zeta5
    rw [h0, norm_zero] at hn
    norm_num at hn

lemma one_add_zeta5_sq_eq : 1 + zeta5 ^ 2 = (goldenH : ℂ) * zeta5 := by
  rw [← zeta5_add_pow_four_eq_goldenH]
  have hp := zeta5_pow_five
  calc
    1 + zeta5 ^ 2 = zeta5 ^ 5 + zeta5 ^ 2 := by rw [hp]
    _ = (zeta5 + zeta5 ^ 4) * zeta5 := by ring

lemma one_add_zeta5_cube_eq : 1 + zeta5 ^ 3 = (goldenH : ℂ) * zeta5 ^ 4 := by
  have h := congrArg (starRingEnd ℂ) one_add_zeta5_sq_eq
  simpa [star_zeta5_sq, star_zeta5] using h

lemma one_add_zeta5_four_eq : 1 + zeta5 ^ 4 = (-goldenG : ℂ) * zeta5 ^ 2 := by
  have h := congrArg (starRingEnd ℂ) one_add_zeta5_eq
  simpa [star_zeta5, star_zeta5_cube] using h

lemma one_add_zeta5_pow_of_ten_dvd {n : ℕ} (h : 10 ∣ n) :
    (1 + zeta5) ^ n = ((goldenG ^ n : ℝ) : ℂ) := by
  rcases h with ⟨m, rfl⟩
  rw [one_add_zeta5_eq, mul_pow, pow_mul, pow_mul]
  have h1 : ((-goldenG : ℂ) ^ 10) = (((goldenG ^ 10 : ℝ) : ℂ)) := by
    have heven : Even 10 := ⟨5, rfl⟩
    rw [heven.neg_pow]
    push_cast
    rfl
  have h2 : (zeta5 ^ 3) ^ 10 = 1 := by
    rw [← pow_mul]
    exact zeta5_pow_of_dvd (by decide)
  rw [h1, h2, one_pow, mul_one, ← Complex.ofReal_pow, ← pow_mul]

lemma one_add_zeta5_four_pow_of_ten_dvd {n : ℕ} (h : 10 ∣ n) :
    (1 + zeta5 ^ 4) ^ n = ((goldenG ^ n : ℝ) : ℂ) := by
  have hconj := congrArg (starRingEnd ℂ) (one_add_zeta5_pow_of_ten_dvd h)
  simpa [star_zeta5] using hconj

lemma one_add_zeta5_sq_pow_of_ten_dvd {n : ℕ} (h : 10 ∣ n) :
    (1 + zeta5 ^ 2) ^ n = ((goldenH ^ n : ℝ) : ℂ) := by
  rcases h with ⟨m, rfl⟩
  rw [one_add_zeta5_sq_eq, mul_pow, pow_mul, pow_mul]
  have h2 : zeta5 ^ 10 = 1 := zeta5_pow_of_dvd (by decide)
  rw [h2, one_pow, mul_one]
  push_cast
  rw [← pow_mul]

lemma one_add_zeta5_cube_pow_of_ten_dvd {n : ℕ} (h : 10 ∣ n) :
    (1 + zeta5 ^ 3) ^ n = ((goldenH ^ n : ℝ) : ℂ) := by
  have hconj := congrArg (starRingEnd ℂ) (one_add_zeta5_sq_pow_of_ten_dvd h)
  simpa [star_zeta5_sq] using hconj

lemma Qsum_zero_of_ten_dvd {n : ℕ} (h : 10 ∣ n) :
    Qsum (fun _ : Fin n → Bool => (0 : ZMod 2)) = ((goldenG ^ n : ℝ) : ℂ) := by
  rw [Qsum_zero_eq_pow, one_add_zeta5_pow_of_ten_dvd h]

lemma zeta5_pow_sub_of_five_dvd {n k : ℕ} (h5 : 5 ∣ n) (hk : k ≤ n) :
    zeta5 ^ (n - k) = starRingEnd ℂ (zeta5 ^ k) := by
  have hne : zeta5 ^ k ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have hn := norm_zeta5
    rw [h0, norm_zero] at hn
    norm_num at hn
  apply mul_right_cancel₀ hne
  have h1 : zeta5 ^ (n - k) * zeta5 ^ k = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hk, zeta5_pow_of_dvd h5]
  have h2 : starRingEnd ℂ (zeta5 ^ k) * zeta5 ^ k = 1 := by
    rw [mul_comm, Complex.mul_conj', norm_pow, norm_zeta5, one_pow]
    norm_num
  exact h1.trans h2.symm

/-- Complementing all input bits conjugates `Q(p)` whenever `5 ∣ n`. -/
lemma Qsum_compCube {n : ℕ} (h5 : 5 ∣ n) (p : (Fin n → Bool) → ZMod 2) :
    Qsum (fun x => p (compCube x)) = starRingEnd ℂ (Qsum p) := by
  unfold Qsum
  rw [map_sum]
  refine Fintype.sum_equiv (compCubeEquiv n) _ _ fun x => ?_
  change signZ2 (p (compCube x)) * zeta5 ^ weight x =
    starRingEnd ℂ (signZ2 (p (compCube x)) * zeta5 ^ weight (compCube x))
  rw [map_mul]
  have hsign : starRingEnd ℂ (signZ2 (p (compCube x))) = signZ2 (p (compCube x)) := by
    rcases zmod2_eq_zero_or_one (p (compCube x)) with h | h <;> simp [h]
  rw [hsign]
  congr 1
  rw [weight_compCube, zeta5_pow_sub_of_five_dvd h5 (weight_le x), starRingEnd_self_apply]

lemma norm_Qsum_compCube {n : ℕ} (h5 : 5 ∣ n) (p : (Fin n → Bool) → ZMod 2) :
    ‖Qsum (fun x => p (compCube x))‖ = ‖Qsum p‖ := by
  rw [Qsum_compCube h5, Complex.norm_conj]

lemma correlation_compCube {n : ℕ} (h5 : 5 ∣ n) (p : (Fin n → Bool) → ZMod 2) :
    correlation (fun x => p (compCube x)) = correlation p := by
  simp [correlation, norm_Qsum_compCube h5]

lemma zeta5_pow_ne_one_of_not_dvd {d : ℕ} (hd : ¬5 ∣ d) : zeta5 ^ d ≠ 1 := by
  rw [zeta5_pow_mod]
  have hlt : d % 5 < 5 := Nat.mod_lt d (by decide)
  have hne0 : d % 5 ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
  have hcases : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases hcases with h | h | h | h
  · rw [h, pow_one]
    exact zeta5_ne_one
  · rw [h]
    intro heq
    have hre := congrArg Complex.re heq
    rw [zeta5_sq_re, Complex.one_re] at hre
    linarith [goldenG_pos]
  · rw [h]
    intro heq
    have hre := congrArg Complex.re heq
    rw [zeta5_cube_re, Complex.one_re] at hre
    linarith [goldenG_pos]
  · rw [h]
    intro heq
    have hre := congrArg Complex.re heq
    rw [zeta5_four_re, Complex.one_re] at hre
    linarith [goldenH_lt]

/-- Orthogonality of fifth roots of unity. -/
lemma sum_zeta5_pow_fin5 (d : ℕ) :
    (∑ l : Fin 5, (zeta5 ^ d) ^ l.val) = if 5 ∣ d then (5 : ℂ) else 0 := by
  by_cases hd : 5 ∣ d
  · rw [ite_eq_left hd, zeta5_pow_of_dvd hd]
    simp
  · rw [ite_eq_right hd]
    have hne : zeta5 ^ d ≠ 1 := zeta5_pow_ne_one_of_not_dvd hd
    have hsum :
        (zeta5 ^ d - 1) * (∑ l : Fin 5, (zeta5 ^ d) ^ l.val) = (zeta5 ^ d) ^ 5 - 1 := by
      rw [Fin.sum_univ_five]
      change (zeta5 ^ d - 1) * ((zeta5 ^ d) ^ 0 + (zeta5 ^ d) ^ 1 + (zeta5 ^ d) ^ 2 +
        (zeta5 ^ d) ^ 3 + (zeta5 ^ d) ^ 4) = (zeta5 ^ d) ^ 5 - 1
      ring
    have hpow : (zeta5 ^ d) ^ 5 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]
    rw [hpow, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hne)

end FifthRoot

end IvanovViola
