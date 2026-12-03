import OMAStatements.S_mo_395566

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open OMA.S_mo_395566

namespace OMA

private lemma mo395566_ae_half : ∀ᵐ x ∂halfLineMeasure, 0 ≤ x :=
  ae_restrict_mem measurableSet_Ici

private lemma mo395566_gamma (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ x, Real.exp (-(c * x)) * x ^ n ∂halfLineMeasure) =
      (n.factorial : ℝ) / c ^ (n + 1) := by
  have hbase : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ n) =
      (n.factorial : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  have hs := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x) * x ^ n) 0 hc
  simp only [mul_zero, smul_eq_mul] at hs
  rw [hbase] at hs
  simp only [halfLineMeasure, integral_Ici_eq_integral_Ioi]
  have hpoint : (fun x : ℝ => Real.exp (-(c * x)) * x ^ n) =
      fun x => (c ^ n)⁻¹ * (Real.exp (-(c * x)) * (c * x) ^ n) := by
    funext x
    rw [mul_pow]
    field_simp
  rw [hpoint, integral_const_mul, hs, pow_succ]
  field_simp

private lemma mo395566_gamma_integrable (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => Real.exp (-(c * x)) * x ^ n) halfLineMeasure := by
  by_contra h
  have heq := mo395566_gamma n hc
  rw [integral_undef h] at heq
  have hpos : (0 : ℝ) < (n.factorial : ℝ) / c ^ (n + 1) := by positivity
  linarith

private lemma mo395566_laguerre_laplace (n : ℕ) {s : ℝ} (hs : 0 < s + 1 / 2) :
    laguerreCoefficient (fun x => Real.exp (-(s * x))) n =
      (s - 1 / 2) ^ n / (s + 1 / 2) ^ (n + 1) := by
  let c : ℝ := s + 1 / 2
  have hc : 0 < c := hs
  have hfun : (fun x => Real.exp (-(s * x)) * laguerreFunction n x) =
      fun x => ∑ k ∈ Finset.range (n + 1), (laguerrePolynomialCoeff n k : ℝ) *
        (Real.exp (-(c * x)) * x ^ k) := by
    funext x
    unfold laguerreFunction
    rw [mul_comm (∑ k ∈ Finset.range (n + 1), (laguerrePolynomialCoeff n k : ℝ) * x ^ k),
      ← mul_assoc, ← Real.exp_add, Finset.mul_sum]
    congr 1
    ext k
    rw [show -(s * x) + -x / 2 = -(c * x) by dsimp [c]; ring]
    ring
  unfold laguerreCoefficient
  rw [hfun, integral_finsetSum _ (fun k _ => (mo395566_gamma_integrable k hc).const_mul _)]
  simp_rw [integral_const_mul, mo395566_gamma _ hc]
  rw [show s - 1 / 2 = c - 1 by dsimp [c]; ring]
  change _ = (c - 1) ^ n / c ^ (n + 1)
  rw [sub_eq_add_neg, add_comm c (-1), add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [laguerrePolynomialCoeff, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_natCast]
  rw [show n + 1 = k + 1 + (n - k) by omega, pow_add]
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

-- On the half-line these functions are Poisson probabilities in k, each with integral 1/c in x.
private noncomputable def mo395566_poisson (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(c * x)) * (c * x)^k / k.factorial

private lemma mo395566_poisson_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ mo395566_poisson c k x := by
  unfold mo395566_poisson
  positivity

private lemma mo395566_poisson_mass {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (∫ x, mo395566_poisson c k x ∂halfLineMeasure) = c⁻¹ := by
  have hpoint : (fun x => mo395566_poisson c k x) =
      fun x => (c ^ k / k.factorial) * (Real.exp (-(c * x)) * x ^ k) := by
    funext x
    unfold mo395566_poisson
    rw [mul_pow]
    ring
  rw [hpoint, integral_const_mul, mo395566_gamma k hc, pow_succ]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private noncomputable def mo395566_regularize (c q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (q ^ k * (c * ∫ y, mo395566_poisson c k y * f y ∂halfLineMeasure)) *
    mo395566_poisson c k x

private lemma mo395566_regularize_nonneg {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {f : ℝ → ℝ} (hf : ∀ᵐ x ∂halfLineMeasure, 0 ≤ f x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mo395566_regularize c q f x := by
  apply tsum_nonneg
  intro k
  have h : 0 ≤ ∫ y, mo395566_poisson c k y * f y ∂halfLineMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards [hf, mo395566_ae_half] with y hy hy'
    exact mul_nonneg (mo395566_poisson_nonneg hc hy' k) hy
  exact mul_nonneg (mul_nonneg (pow_nonneg hq _) (mul_nonneg hc h))
    (mo395566_poisson_nonneg hc hx k)

private lemma mo395566_exp_series (z : ℝ) :
    HasSum (fun k : ℕ => z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
  have h := NormedSpace.expSeries_summable (𝕂 := ℝ) z
  simp only [NormedSpace.expSeries_apply_eq, smul_eq_mul, ← div_eq_inv_mul] at h
  have he : Real.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    simp only [smul_eq_mul, ← div_eq_inv_mul]
  rw [he]
  exact h.hasSum

private lemma mo395566_poisson_sum (c x : ℝ) :
    HasSum (fun k => mo395566_poisson c k x) 1 := by
  have h := (mo395566_exp_series (c*x)).mul_left (Real.exp (-(c*x)))
  simpa only [mo395566_poisson, mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using h

private lemma mo395566_poisson_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (k : ℕ) :
    mo395566_poisson c k x ≤ 1 := by
  have h := mo395566_poisson_sum c x
  rw [← h.tsum_eq]
  exact h.summable.le_tsum k (fun j _ => mo395566_poisson_nonneg hc hx j)

private lemma mo395566_monomial_memLp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    MemLp (fun x => Real.exp (-(c*x)) * x^n) 2 halfLineMeasure := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  convert mo395566_gamma_integrable (n+n) (c := c+c) (by linarith) using 1
  funext x
  rw [pow_add, add_mul, neg_add, Real.exp_add]
  ring

private lemma mo395566_poisson_memLp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    MemLp (mo395566_poisson c k) 2 halfLineMeasure := by
  convert (mo395566_monomial_memLp k hc).const_mul (c^k / k.factorial) using 1
  funext x
  unfold mo395566_poisson
  rw [mul_pow]
  ring

private lemma mo395566_exp_memLp {s : ℝ} (hs : 0 < s) :
    MemLp (fun x => Real.exp (-(s*x))) 2 halfLineMeasure := by
  simpa only [pow_zero, mul_one] using mo395566_monomial_memLp 0 hs

private lemma mo395566_laguerre_memLp (n : ℕ) :
    MemLp (laguerreFunction n) 2 halfLineMeasure := by
  have h : laguerreFunction n = fun x =>
      ∑ k ∈ Finset.range (n+1), (laguerrePolynomialCoeff n k : ℝ) *
        (Real.exp (-((1/2:ℝ)*x)) * x^k) := by
    funext x
    unfold laguerreFunction
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show -(1 / 2 * x) = -x / 2 by ring]
    ring
  rw [h]
  let u := fun (k : ℕ) (x : ℝ) => (laguerrePolynomialCoeff n k : ℝ) *
    (Real.exp (-((1/2:ℝ)*x)) * x^k)
  have he : (fun x => ∑ k ∈ Finset.range (n+1), u k x) = ∑ k ∈ Finset.range (n+1), u k := by
    funext x
    simp only [Finset.sum_apply]
  change MemLp (fun x => ∑ k ∈ Finset.range (n+1), u k x) 2 halfLineMeasure
  rw [he]
  exact memLp_finsetSum' _ fun k _ =>
    (mo395566_monomial_memLp k (by norm_num : (0:ℝ) < 1/2)).const_mul _

private lemma mo395566_poisson_laplace (k : ℕ) {c s : ℝ} (hcs : 0 < c+s) :
    (∫ y, mo395566_poisson c k y * Real.exp (-(s*y)) ∂halfLineMeasure) =
      (c/(c+s))^k / (c+s) := by
  have h : (fun y => mo395566_poisson c k y * Real.exp (-(s*y))) =
      fun y => (c^k / k.factorial) * (Real.exp (-((c+s)*y)) * y^k) := by
    funext y
    unfold mo395566_poisson
    rw [add_mul, neg_add, Real.exp_add, mul_pow]
    ring
  rw [h, integral_const_mul, mo395566_gamma k hcs, div_pow, pow_succ]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma mo395566_regularize_exp {c q s : ℝ} (hcs : 0 < c+s) (x : ℝ) :
    mo395566_regularize c q (fun y => Real.exp (-(s*y))) x =
      (c/(c+s)) * Real.exp (-(c * (1-q*(c/(c+s))) * x)) := by
  unfold mo395566_regularize
  simp_rw [mo395566_poisson_laplace _ hcs]
  have h := ((mo395566_exp_series (q*(c/(c+s))*(c*x))).mul_left
    (c/(c+s) * Real.exp (-(c*x)))).tsum_eq
  rw [mul_assoc (c/(c+s)), ← Real.exp_add, show -(c*x) + q*(c/(c+s))*(c*x) =
    -(c * (1 - q * (c/(c+s))) * x) by ring] at h
  rw [← h]
  congr 1
  ext k
  unfold mo395566_poisson
  simp only [mul_pow]
  ring

private noncomputable abbrev mo395566_H := Lp ℝ 2 halfLineMeasure

private noncomputable def mo395566_W (c : ℝ) (hc : 0 < c) (k : ℕ) : mo395566_H :=
  (mo395566_poisson_memLp k hc).toLp (mo395566_poisson c k)

private lemma mo395566_W_pair {c : ℝ} (hc : 0 < c) (k : ℕ) (f : mo395566_H) :
    inner ℝ (mo395566_W c hc k) f =
      ∫ x, mo395566_poisson c k x * f x ∂halfLineMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(mo395566_poisson_memLp k hc).coeFn_toLp] with x hx
  simp [mo395566_W, hx, mul_comm]

private lemma mo395566_poisson_integrable {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (mo395566_poisson c k) halfLineMeasure := by
  by_contra h
  have heq := mo395566_poisson_mass hc k
  rw [integral_undef h] at heq
  exact (ne_of_gt (inv_pos.mpr hc)) heq.symm

private lemma mo395566_W_norm {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ‖mo395566_W c hc k‖ ^ 2 ≤ c⁻¹ := by
  rw [← real_inner_self_eq_norm_sq, mo395566_W_pair, ← mo395566_poisson_mass hc k]
  have hw := mo395566_poisson_memLp k hc
  apply integral_mono_ae
  · exact hw.integrable_mul (Lp.memLp _)
  · exact mo395566_poisson_integrable hc k
  filter_upwards [mo395566_ae_half, hw.coeFn_toLp] with x hx hxe
  change mo395566_poisson c k x * mo395566_W c hc k x ≤ mo395566_poisson c k x
  rw [show mo395566_W c hc k x = mo395566_poisson c k x from hxe]
  exact mul_le_of_le_one_right (mo395566_poisson_nonneg hc.le hx k)
    (mo395566_poisson_le hc.le hx k)

private lemma mo395566_weighted_sq_integrable {c : ℝ} (hc : 0 < c)
    (k : ℕ) (f : mo395566_H) :
    Integrable (fun x => mo395566_poisson c k x * (f x)^2) halfLineMeasure := by
  have h : AEStronglyMeasurable (mo395566_poisson c k) halfLineMeasure :=
    (mo395566_poisson_memLp k hc).aestronglyMeasurable
  have hf := (Lp.memLp f).integrable_sq
  refine hf.mono' (f := fun x => mo395566_poisson c k x * (f x)^2)
    (h.mul hf.aestronglyMeasurable) ?_
  filter_upwards [mo395566_ae_half] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mo395566_poisson_nonneg hc.le hx k)
    (sq_nonneg (f x)))]
  exact mul_le_of_le_one_left (sq_nonneg _) (mo395566_poisson_le hc.le hx k)

private lemma mo395566_jensen {c : ℝ} (hc : 0 < c) (k : ℕ) (f : mo395566_H) :
    c * (inner ℝ (mo395566_W c hc k) f)^2 ≤
      ∫ x, mo395566_poisson c k x * (f x)^2 ∂halfLineMeasure := by
  rw [mo395566_W_pair]
  let w := mo395566_poisson c k
  let a := ∫ x, w x * f x ∂halfLineMeasure
  have hi : Integrable (fun x => w x * f x) halfLineMeasure :=
    (mo395566_poisson_memLp k hc).integrable_mul (Lp.memLp f)
  have he : (fun x => w x * (f x - c*a)^2) = fun x =>
      w x * (f x)^2 - (2*c*a) * (w x * f x) + (c*a)^2 * w x := by
    funext x
    ring
  have hnn : 0 ≤ ∫ x, w x * (f x - c*a)^2 ∂halfLineMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards [mo395566_ae_half] with x hx
    exact mul_nonneg (mo395566_poisson_nonneg hc.le hx k) (sq_nonneg _)
  let u := fun x => w x * (f x)^2
  let v := fun x => (2*c*a) * (w x * f x)
  let z := fun x => (c*a)^2 * w x
  have hu : Integrable u halfLineMeasure := mo395566_weighted_sq_integrable hc k f
  have hv : Integrable v halfLineMeasure := hi.const_mul _
  have hz : Integrable z halfLineMeasure := (mo395566_poisson_integrable hc k).const_mul _
  rw [he] at hnn
  change 0 ≤ ∫ x, (u x - v x) + z x ∂halfLineMeasure at hnn
  have huvz : (∫ x, (u x - v x) + z x ∂halfLineMeasure) =
      (∫ x, u x - v x ∂halfLineMeasure) + ∫ x, z x ∂halfLineMeasure :=
    integral_add (hu.sub hv) hz
  rw [huvz, integral_sub hu hv] at hnn
  simp only [u, v, z, integral_const_mul, show (∫ x, w x ∂halfLineMeasure) = c⁻¹ from
      mo395566_poisson_mass hc k] at hnn
  change 0 ≤ (∫ x, w x * (f x)^2 ∂halfLineMeasure) - (2*c*a)*a +
    (c*a)^2 * c⁻¹ at hnn
  change c * a ^ 2 ≤ ∫ x, w x * (f x)^2 ∂halfLineMeasure
  have hcancel : (c*a)^2 * c⁻¹ = c * a^2 := by field_simp
  rw [hcancel] at hnn
  nlinarith

private lemma mo395566_analysis_bound {c : ℝ} (hc : 0 < c) (s : Finset ℕ)
    (f : mo395566_H) :
    ∑ k ∈ s, c * (inner ℝ (mo395566_W c hc k) f)^2 ≤ ‖f‖^2 := by
  calc
    _ ≤ ∑ k ∈ s, ∫ x, mo395566_poisson c k x * (f x)^2 ∂halfLineMeasure :=
      Finset.sum_le_sum fun k _ => mo395566_jensen hc k f
    _ ≤ ∫ x, (f x)^2 ∂halfLineMeasure := by
      rw [← integral_finsetSum s (fun k _ => mo395566_weighted_sq_integrable hc k f)]
      apply integral_mono_ae (integrable_finsetSum _ (fun k _ =>
        mo395566_weighted_sq_integrable hc k f)) (Lp.memLp f).integrable_sq
      filter_upwards [mo395566_ae_half] with x hx
      rw [← Finset.sum_mul]
      have h := mo395566_poisson_sum c x
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        rw [← h.tsum_eq]
        exact h.summable.sum_le_tsum s (fun k _ => mo395566_poisson_nonneg hc.le hx k))
    _ = ‖f‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Real.inner_apply, pow_two]

-- The regularization is a sum of symmetric rank-one operators with geometric weights.
private noncomputable def mo395566_term {c : ℝ} (hc : 0 < c) (q : ℝ)
    (f : mo395566_H) (k : ℕ) : mo395566_H :=
  (q^k * c * inner ℝ (mo395566_W c hc k) f) • mo395566_W c hc k

private lemma mo395566_term_norm {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (f : mo395566_H) (k : ℕ) :
    ‖mo395566_term hc q f k‖ ≤ q^k * ‖f‖ := by
  rw [mo395566_term, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg hq _), abs_of_pos hc]
  calc
    _ ≤ (q^k * c * (‖mo395566_W c hc k‖ * ‖f‖)) * ‖mo395566_W c hc k‖ := by
      gcongr
      exact abs_real_inner_le_norm _ _
    _ = (q^k * ‖f‖) * (c * ‖mo395566_W c hc k‖^2) := by ring
    _ ≤ q^k * ‖f‖ := by
      apply mul_le_of_le_one_right (by positivity)
      calc
        _ ≤ c * c⁻¹ := mul_le_mul_of_nonneg_left (mo395566_W_norm hc k) hc.le
        _ = 1 := mul_inv_cancel₀ hc.ne'

private lemma mo395566_term_summable {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (hq' : q < 1)
    (f : mo395566_H) : Summable (fun k => ‖mo395566_term hc q f k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mo395566_term_norm hc hq f)
  have hx : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  exact (summable_geometric_of_norm_lt_one hx).mul_right ‖f‖

private noncomputable def mo395566_T {c : ℝ} (hc : 0 < c) (q : ℝ) (f : mo395566_H) :
    mo395566_H := ∑' k, mo395566_term hc q f k

private lemma mo395566_T_ae {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (hq' : q < 1)
    (f : mo395566_H) :
    (mo395566_T hc q f : ℝ → ℝ) =ᵐ[halfLineMeasure] mo395566_regularize c q f := by
  have hs := mo395566_term_summable hc hq hq' f
  have hne : (∑' k, ‖mo395566_term hc q f k‖ₑ) ≠ ∞ := by
    have hh := ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg (mo395566_term hc q f k)) hs
    simp only [ofReal_norm] at hh
    rw [← hh]
    exact ENNReal.ofReal_ne_top
  refine (Lp.coeFn_tsum hne).trans ?_
  have hw : ∀ k, (mo395566_term hc q f k : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun x => (q^k * (c * ∫ y, mo395566_poisson c k y * f y ∂halfLineMeasure)) *
        mo395566_poisson c k x := by
    intro k
    unfold mo395566_term
    rw [mo395566_W_pair]
    filter_upwards [Lp.coeFn_smul (q^k * c *
        ∫ y, mo395566_poisson c k y * f y ∂halfLineMeasure) (mo395566_W c hc k),
      (mo395566_poisson_memLp k hc).coeFn_toLp] with x hx hx'
    rw [hx]
    change (q^k * c * (∫ y, mo395566_poisson c k y * f y ∂halfLineMeasure)) *
        mo395566_W c hc k x = _
    simp only [show mo395566_W c hc k x = mo395566_poisson c k x from hx', mul_assoc]
  filter_upwards [ae_all_iff.2 hw] with x hx
  exact tsum_congr hx

private lemma mo395566_T_pair {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (hq' : q < 1)
    (f g : mo395566_H) :
    inner ℝ g (mo395566_T hc q f) =
      ∑' k, q^k * c * (inner ℝ (mo395566_W c hc k) f) *
        (inner ℝ (mo395566_W c hc k) g) := by
  change (innerSL ℝ g) (∑' k, mo395566_term hc q f k) = _
  rw [(innerSL ℝ g).map_tsum (mo395566_term_summable hc hq hq' f).of_norm]
  apply tsum_congr
  intro k
  change inner ℝ g (mo395566_term hc q f k) = _
  rw [mo395566_term, real_inner_smul_right, real_inner_comm g (mo395566_W c hc k)]

private lemma mo395566_T_symm {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (hq' : q < 1)
    (f g : mo395566_H) :
    inner ℝ (mo395566_T hc q f) g = inner ℝ f (mo395566_T hc q g) := by
  rw [show inner ℝ (mo395566_T hc q f) g = inner ℝ g (mo395566_T hc q f) from
    real_inner_comm _ _, mo395566_T_pair hc hq hq', mo395566_T_pair hc hq hq']
  apply tsum_congr
  intro k
  ring

private lemma mo395566_T_contract {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (hq' : q < 1)
    (f : mo395566_H) :
    ‖mo395566_T hc q f‖ ≤ ‖f‖ := by
  let g := mo395566_T hc q f
  let a := fun k => Real.sqrt c * inner ℝ (mo395566_W c hc k) f
  let b := fun k => Real.sqrt c * inner ℝ (mo395566_W c hc k) g
  have hp : ∀ s : Finset ℕ,
      (∑ k ∈ s, q^k * c * inner ℝ (mo395566_W c hc k) f *
        inner ℝ (mo395566_W c hc k) g)^2 ≤ ‖f‖^2 * ‖g‖^2 := by
    intro s
    have hsplit : (fun k : ℕ => q^k * c * inner ℝ (mo395566_W c hc k) f *
        inner ℝ (mo395566_W c hc k) g) = fun k => (q^k * a k) * b k := by
      funext k
      dsimp [a, b]
      calc
        _ = q^k * (Real.sqrt c)^2 * inner ℝ (mo395566_W c hc k) f *
            inner ℝ (mo395566_W c hc k) g := by rw [Real.sq_sqrt hc.le]
        _ = _ := by ring
    simp_rw [hsplit]
    refine (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans ?_
    have ha : ∑ k ∈ s, (q^k * a k)^2 ≤ ‖f‖^2 := by
      calc
        _ ≤ ∑ k ∈ s, (a k)^2 := Finset.sum_le_sum fun k _ => by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (n := 2) (pow_nonneg hq _) (pow_le_one₀ hq hq'.le))
        _ ≤ _ := by
          simpa only [a, mul_pow, Real.sq_sqrt hc.le] using mo395566_analysis_bound hc s f
    have hb : ∑ k ∈ s, (b k)^2 ≤ ‖g‖^2 := by
      simpa only [b, mul_pow, Real.sq_sqrt hc.le] using mo395566_analysis_bound hc s g
    exact mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hsum : HasSum (fun k => inner ℝ g (mo395566_term hc q f k))
      (inner ℝ g g) :=
    ((mo395566_term_summable hc hq hq' f).of_norm.hasSum).map
      (innerSL ℝ g) (innerSL ℝ g).continuous
  simp only [mo395566_term, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsum
  have hsum' : HasSum (fun k => q^k * c * inner ℝ (mo395566_W c hc k) f *
        inner ℝ (mo395566_W c hc k) g) (‖g‖^2) := by
    have hcomm (k : ℕ) : inner ℝ g (mo395566_W c hc k) =
        inner ℝ (mo395566_W c hc k) g := real_inner_comm _ _
    simpa only [hcomm] using hsum
  have hlim := le_of_tendsto' (hsum'.tendsto_sum_nat.pow 2) (fun n => hp (Finset.range n))
  change (‖g‖^2)^2 ≤ ‖f‖^2 * ‖g‖^2 at hlim
  change ‖g‖ ≤ ‖f‖
  by_contra! h
  have hg : 0 < ‖g‖ := (norm_nonneg f).trans_lt h
  have hh : ‖f‖^2 < ‖g‖^2 := by
    nlinarith [norm_nonneg f, mul_pos (sub_pos.mpr h) (show 0 < ‖g‖ + ‖f‖ by positivity)]
  have he := mul_lt_mul_of_pos_right hh (pow_pos hg 2)
  rw [pow_two (‖g‖ ^ 2)] at hlim
  exact (not_lt_of_ge hlim) he

private noncomputable def mo395566_T_linear {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (hq' : q < 1) : mo395566_H →ₗ[ℝ] mo395566_H where
  toFun := mo395566_T hc q
  map_add' f g := by
    unfold mo395566_T
    have hf := (mo395566_term_summable hc hq hq' f).of_norm
    have hg := (mo395566_term_summable hc hq hq' g).of_norm
    rw [← hf.tsum_add hg]
    apply tsum_congr
    intro k
    simp only [mo395566_term, inner_add_right, mul_add, add_smul]
  map_smul' r f := by
    unfold mo395566_T
    have h := (mo395566_term_summable hc hq hq' f).of_norm
    rw [RingHom.id_apply, ← h.tsum_const_smul r]
    apply tsum_congr
    intro k
    simp only [mo395566_term, real_inner_smul_right, smul_smul]
    congr 1
    ring

private noncomputable def mo395566_E (s : ℝ) (hs : 0 < s) : mo395566_H :=
  (mo395566_exp_memLp hs).toLp (fun x => Real.exp (-(s*x)))

private noncomputable def mo395566_L (n : ℕ) : mo395566_H :=
  (mo395566_laguerre_memLp n).toLp (laguerreFunction n)

private lemma mo395566_L_pair (f : mo395566_H) (n : ℕ) :
    inner ℝ f (mo395566_L n) = laguerreCoefficient f n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(mo395566_laguerre_memLp n).coeFn_toLp] with x hx
  rw [Real.inner_apply, show mo395566_L n x = laguerreFunction n x from hx]

private lemma mo395566_E_L_pair (s : ℝ) (hs : 0 < s) (n : ℕ) :
    inner ℝ (mo395566_E s hs) (mo395566_L n) =
      (s - 1/2)^n / (s + 1/2)^(n+1) := by
  rw [mo395566_L_pair, ← mo395566_laguerre_laplace n (by linarith : 0 < s + 1/2)]
  apply integral_congr_ae
  filter_upwards [(mo395566_exp_memLp hs).coeFn_toLp] with x hx
  exact congrArg (fun z => z * laguerreFunction n x) hx

-- This choice of weight makes the Laplace action diagonal on the Laguerre coordinates.
private noncomputable def mo395566_q (c : ℝ) : ℝ := 1 - 1/(4*c^2)

private lemma mo395566_q_nonneg {c : ℝ} (hc : 1/2 ≤ c) : 0 ≤ mo395566_q c := by
  have hc' : 0 < c := by linarith
  unfold mo395566_q
  have h : (1:ℝ) ≤ 4*c^2 := by nlinarith
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by simpa using h))

private lemma mo395566_q_lt_one {c : ℝ} (hc : 0 < c) : mo395566_q c < 1 :=
  sub_lt_self _ (by positivity)

private noncomputable def mo395566_t (c s : ℝ) : ℝ := (c*s + 1/4)/(c+s)

private lemma mo395566_t_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    0 < mo395566_t c s := by unfold mo395566_t; positivity

private lemma mo395566_regularize_congr {f g : ℝ → ℝ}
    (h : f =ᵐ[halfLineMeasure] g) (c q : ℝ) :
    mo395566_regularize c q f = mo395566_regularize c q g := by
  funext x
  apply tsum_congr
  intro k
  have hi : (∫ y, mo395566_poisson c k y * f y ∂halfLineMeasure) =
      ∫ y, mo395566_poisson c k y * g y ∂halfLineMeasure := by
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
  rw [hi]

private lemma mo395566_T_E {c s : ℝ} (hc : 0 < c) (hc' : 1/2 ≤ c) (hs : 0 < s) :
    mo395566_T hc (mo395566_q c) (mo395566_E s hs) =
      (c/(c+s)) • mo395566_E (mo395566_t c s) (mo395566_t_pos hc hs) := by
  apply Lp.ext
  have ht := mo395566_T_ae hc (mo395566_q_nonneg hc') (mo395566_q_lt_one hc)
    (mo395566_E s hs)
  have he : (mo395566_E s hs : ℝ → ℝ) =ᵐ[halfLineMeasure] fun x => Real.exp (-(s*x)) :=
    (mo395566_exp_memLp hs).coeFn_toLp
  rw [mo395566_regularize_congr he] at ht
  have hcs : 0 < c+s := add_pos hc hs
  have hval : c*(1-mo395566_q c*(c/(c+s))) = mo395566_t c s := by
    unfold mo395566_q mo395566_t
    field_simp
    ring
  filter_upwards [ht, Lp.coeFn_smul (c/(c+s)) (mo395566_E (mo395566_t c s)
      (mo395566_t_pos hc hs)),
    (mo395566_exp_memLp (mo395566_t_pos hc hs)).coeFn_toLp] with x hx hy hz
  rw [hx, hy, mo395566_regularize_exp hcs, hval]
  change _ = (c/(c+s)) * mo395566_E (mo395566_t c s) (mo395566_t_pos hc hs) x
  rw [show mo395566_E (mo395566_t c s) (mo395566_t_pos hc hs) x =
    Real.exp (-(mo395566_t c s * x)) from hz]

private noncomputable def mo395566_multiplier (c : ℝ) (n : ℕ) : ℝ :=
  (c/(c+1/2)) * ((c-1/2)/(c+1/2))^n

private lemma mo395566_T_E_L {c s : ℝ} (hc : 0 < c) (hc' : 1/2 ≤ c) (hs : 0 < s)
    (n : ℕ) :
    inner ℝ (mo395566_T hc (mo395566_q c) (mo395566_E s hs)) (mo395566_L n) =
      mo395566_multiplier c n * inner ℝ (mo395566_E s hs) (mo395566_L n) := by
  rw [mo395566_T_E hc hc' hs, real_inner_smul_left, mo395566_E_L_pair,
    mo395566_E_L_pair, mo395566_multiplier]
  have hplus : mo395566_t c s + 1/2 = (c+1/2)*(s+1/2)/(c+s) := by
    unfold mo395566_t
    field_simp
    ring
  have hminus : mo395566_t c s - 1/2 = (c-1/2)*(s-1/2)/(c+s) := by
    unfold mo395566_t
    field_simp
    ring
  rw [hplus, hminus]
  simp only [div_pow, mul_pow, pow_succ _ n]
  field_simp

private def mo395566_expSet : Set mo395566_H :=
  {f | ∃ s : ℝ, ∃ hs : 0 < s, f = mo395566_E s hs}

private lemma mo395566_sq_norm (f : mo395566_H) :
    ‖f‖^2 = ∫ x, (f x)^2 ∂halfLineMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

private lemma mo395566_E_norm : ‖mo395566_E 1 one_pos‖ ≤ 1 := by
  have he : ‖mo395566_E 1 one_pos‖ ^ 2 = 1/2 := by
    rw [mo395566_sq_norm]
    have h := mo395566_gamma 0 (by norm_num : (0:ℝ) < 2)
    simp only [pow_zero, mul_one, Nat.zero_add, pow_one, Nat.factorial_zero, Nat.cast_one] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards [(mo395566_exp_memLp one_pos).coeFn_toLp] with x hx
    rw [show mo395566_E 1 one_pos x = _ from hx, ← Real.exp_nat_mul]
    congr 1
    ring
  nlinarith [norm_nonneg (mo395566_E 1 one_pos)]

-- Approximate compactly supported tests by polynomials in exp(-x) times exp(-x).
-- The extra exponential turns the uniform approximation into an L² bound.
private lemma mo395566_dense_exp : Dense (↑(Submodule.span ℝ mo395566_expSet) : Set mo395566_H) := by
  intro f
  apply Metric.mem_closure_iff.2
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  letI : IsFiniteMeasureOnCompacts halfLineMeasure := by
    unfold halfLineMeasure
    infer_instance
  have hd : Dense {f : mo395566_H | ∃ g, (f : ℝ → ℝ) =ᵐ[halfLineMeasure] g ∧
      HasCompactSupport g ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g} :=
    Lp.dense_hasCompactSupport_contDiff ENNReal.ofNat_ne_top
  obtain ⟨f₀, ⟨g, hg, hgc, hgs⟩, hclose⟩ := Metric.mem_closure_iff.1 (hd f) δ hδ
  obtain ⟨R, hR, hzero⟩ := hgc.exists_pos_le_norm
  let η := Real.exp (-R)
  have hη : 0 < η := Real.exp_pos _
  let M := fun t : ℝ => max t η
  have hM : Continuous M := continuous_id.max continuous_const
  have hMpos (t : ℝ) : 0 < M t := hη.trans_le (le_max_right _ _)
  have hlog : Continuous (fun t => Real.log (M t)) :=
    continuous_iff_continuousAt.2 fun t =>
      (Real.continuousAt_log (hMpos t).ne').comp hM.continuousAt
  let G : C(↑(Icc (0:ℝ) 1), ℝ) :=
    ⟨fun t => g (-Real.log (M t)) / M t,
      ((hgs.continuous.comp hlog.neg).div hM (fun t => (hMpos t).ne')).comp
        continuous_subtype_val⟩
  have hpoint (x : ℝ) (hx : 0 ≤ x) :
      g x = Real.exp (-x) * G ⟨Real.exp (-x), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩ := by
    change g x = Real.exp (-x) * (g (-Real.log (max (Real.exp (-x)) η)) /
      max (Real.exp (-x)) η)
    by_cases h : Real.exp (-x) ≤ η
    · have hRx : R ≤ x := by exact neg_le_neg_iff.mp (Real.exp_le_exp.mp h)
      rw [max_eq_right h, show Real.log η = -R from Real.log_exp _, neg_neg,
        hzero x (by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hRx),
        hzero R (by simp [Real.norm_eq_abs, abs_of_pos hR]), zero_div, mul_zero]
    · rw [max_eq_left (le_of_not_ge h), Real.log_exp, neg_neg]
      field_simp [Real.exp_ne_zero]
  have hG := continuousMap_mem_polynomialFunctions_closure 0 1 G
  change G ∈ closure (↑(polynomialFunctions (Icc (0:ℝ) 1)) : Set C(↑(Icc (0:ℝ) 1), ℝ)) at hG
  obtain ⟨P, hP, hPclose⟩ := Metric.mem_closure_iff.1 hG δ hδ
  rw [polynomialFunctions_coe] at hP
  obtain ⟨p, rfl⟩ := hP
  let s := Finset.range (p.natDegree + 1)
  let v : mo395566_H := ∑ i ∈ s, p.coeff i • mo395566_E ((i:ℝ)+1) (by positivity)
  have hv : v ∈ Submodule.span ℝ mo395566_expSet := by
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)
  have hv_ae : (v : ℝ → ℝ) =ᵐ[halfLineMeasure] fun x =>
      Real.exp (-x) * p.eval (Real.exp (-x)) := by
    have hh (i : ℕ) : ((p.coeff i • mo395566_E ((i:ℝ)+1) (by positivity) : mo395566_H) :
        ℝ → ℝ) =ᵐ[halfLineMeasure] fun x => p.coeff i * Real.exp (-x) * (Real.exp (-x))^i := by
      filter_upwards [Lp.coeFn_smul (p.coeff i) (mo395566_E ((i:ℝ)+1) (by positivity)),
        (mo395566_exp_memLp (by positivity : 0 < (i:ℝ)+1)).coeFn_toLp] with x hx hy
      rw [hx]
      change p.coeff i * mo395566_E ((i:ℝ)+1) _ x = _
      rw [show mo395566_E ((i:ℝ)+1) _ x = _ from hy, ← Real.exp_nat_mul,
        mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hfin (t : Finset ℕ) : ((∑ i ∈ t, p.coeff i •
        mo395566_E ((i:ℝ)+1) (by positivity) : mo395566_H) : ℝ → ℝ) =ᵐ[halfLineMeasure]
        fun x => ∑ i ∈ t, p.coeff i * Real.exp (-x) * (Real.exp (-x))^i := by
      classical
      induction t using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := halfLineMeasure)] with x hx
        simpa only [Finset.sum_empty, Pi.zero_apply] using hx
      | @insert i t hi ih =>
        rw [Finset.sum_insert hi]
        filter_upwards [ih, hh i, Lp.coeFn_add (p.coeff i •
          mo395566_E ((i:ℝ)+1) (by positivity)) (∑ j ∈ t, p.coeff j •
          mo395566_E ((j:ℝ)+1) (by positivity))] with x hx hy hz
        simpa only [Pi.add_apply, hx, hy, Finset.sum_insert hi] using hz
    filter_upwards [hfin s] with x hx
    rw [show v x = _ from hx, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnorm : ‖f₀ - v‖ ≤ ‖δ • mo395566_E 1 one_pos‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mo395566_ae_half, hg, hv_ae, Lp.coeFn_sub f₀ v,
      Lp.coeFn_smul δ (mo395566_E 1 one_pos),
      (mo395566_exp_memLp one_pos).coeFn_toLp] with x hx hf₀ hvx hsub hsm he
    rw [hsub, hsm]
    change |f₀ x - v x| ≤ |δ * mo395566_E 1 one_pos x|
    rw [show f₀ x = g x from hf₀, show v x = _ from hvx,
      show mo395566_E 1 one_pos x = _ from he, one_mul, hpoint x hx, ← mul_sub,
      abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : 0 ≤ δ * Real.exp (-x)),
      mul_comm δ]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    have hle := ContinuousMap.norm_coe_le_norm
      (G - Polynomial.toContinuousMapOnAlgHom (Icc (0:ℝ) 1) p)
      ⟨Real.exp (-x), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
    exact hle.trans (by simpa only [dist_eq_norm] using hPclose.le)
  refine ⟨v, hv, (dist_triangle f f₀ v).trans_lt ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at hnorm
  have hv' : dist f₀ v ≤ δ := by
    rw [dist_eq_norm]
    exact hnorm.trans (mul_le_of_le_one_right hδ.le mo395566_E_norm)
  dsimp [δ] at hclose hv'
  linarith

private lemma mo395566_T_L {c : ℝ} (hc : 0 < c) (hc' : 1/2 ≤ c) (n : ℕ) :
    mo395566_T hc (mo395566_q c) (mo395566_L n) = mo395566_multiplier c n • mo395566_L n := by
  let v := mo395566_T hc (mo395566_q c) (mo395566_L n) - mo395566_multiplier c n • mo395566_L n
  let K := (innerSL ℝ v).ker
  have he : mo395566_expSet ⊆ K := by
    rintro f ⟨s, hs, rfl⟩
    change inner ℝ v (mo395566_E s hs) = 0
    rw [show inner ℝ v (mo395566_E s hs) = inner ℝ (mo395566_E s hs) v from
      real_inner_comm _ _, show v = _ from rfl, inner_sub_right, real_inner_smul_right,
      ← mo395566_T_symm hc (mo395566_q_nonneg hc') (mo395566_q_lt_one hc),
      mo395566_T_E_L hc hc' hs, sub_self]
  have hclosed : IsClosed (↑K : Set mo395566_H) := (innerSL ℝ v).isClosed_ker
  have hv : v ∈ K := closure_minimal (Submodule.span_le.2 he) hclosed (mo395566_dense_exp v)
  have hv' : v = 0 := inner_self_eq_zero.1 (show inner ℝ v v = 0 from hv)
  exact sub_eq_zero.1 hv'

private noncomputable def mo395566_G (c : ℝ) (A : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k, A k * (c*x)^k / k.factorial

private noncomputable def mo395566_F (c : ℝ) (A : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(c*x)) * mo395566_G c A x

private lemma mo395566_G_abs_term {c q B : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {A : ℕ → ℝ} (hA : ∀ k, |A k| ≤ B * q^k) (k : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    |A k * (c*x)^k / (k.factorial : ℝ)| ≤ B * ((q*c*R)^k / k.factorial) := by
  have hB : 0 ≤ B := by simpa using (abs_nonneg (A 0)).trans (hA 0)
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ k.factorial by positivity),
    abs_mul, abs_pow, abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ (B*q^k) * (c*R)^k / (k.factorial : ℝ) := by
      gcongr
      exact hA k
    _ = _ := by
      rw [mul_assoc q c R, mul_pow]
      ring

private lemma mo395566_G_summable {c q B : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {A : ℕ → ℝ} (hA : ∀ k, |A k| ≤ B * q^k) (x : ℝ) :
    Summable (fun k => A k * (c*x)^k / (k.factorial : ℝ)) :=
  Summable.of_norm_bounded ((mo395566_exp_series (q*c*|x|)).summable.mul_left B)
    (fun k => mo395566_G_abs_term hc hq hA k le_rfl)

private lemma mo395566_F_bound {c q B : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {A : ℕ → ℝ} (hA : ∀ k, |A k| ≤ B * q^k) {x : ℝ} (hx : 0 ≤ x) :
    |mo395566_F c A x| ≤ B * Real.exp (-(c*(1-q)*x)) := by
  have hb (k : ℕ) := mo395566_G_abs_term hc hq hA k (le_of_eq (abs_of_nonneg hx))
  have hs : Summable (fun k => |A k * (c*x)^k / (k.factorial : ℝ)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb
      ((mo395566_exp_series (q*c*x)).summable.mul_left B)
  have hg : |mo395566_G c A x| ≤ B * Real.exp (q*c*x) := calc
    _ ≤ ∑' k, |A k * (c*x)^k / (k.factorial : ℝ)| := by
      exact norm_tsum_le_tsum_norm (f := fun k => A k * (c*x)^k / (k.factorial : ℝ)) hs
    _ ≤ ∑' k, B * ((q*c*x)^k / (k.factorial : ℝ)) := by
      exact Summable.tsum_le_tsum hb
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb
          ((mo395566_exp_series (q*c*x)).summable.mul_left B))
        ((mo395566_exp_series (q*c*x)).summable.mul_left B)
    _ = _ := ((mo395566_exp_series (q*c*x)).mul_left B).tsum_eq
  unfold mo395566_F
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(c*x)) * (B * Real.exp (q*c*x)) :=
      mul_le_mul_of_nonneg_left hg (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

private lemma mo395566_G_deriv {c q B : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {A : ℕ → ℝ} (hA : ∀ k, |A k| ≤ B * q^k) (x : ℝ) :
    HasDerivAt (mo395566_G c A) (c * mo395566_G c (fun k => A (k+1)) x) x := by
  let R := |x| + 1
  let D : ℕ → ℝ → ℝ := fun k => match k with
    | 0 => fun _ => 0
    | k+1 => fun y => c * (A (k+1) * (c*y)^k / k.factorial)
  have hshift (k : ℕ) : |A (k+1)| ≤ (B*q)*q^k := by
    simpa only [pow_succ, mul_assoc, mul_comm (q^k) q] using hA (k+1)
  have hterm (k : ℕ) (y : ℝ) : HasDerivAt
      (fun z => A k * (c*z)^k / (k.factorial : ℝ)) (D k y) y := by
    cases k with
    | zero => simpa [D] using hasDerivAt_const y (A 0)
    | succ k =>
      have hh := ((((hasDerivAt_id y).const_mul c).pow (k+1)).const_mul
        (A (k+1))).div_const (↑(k+1).factorial : ℝ)
      convert hh using 1 <;> try rfl
      all_goals first
        | funext z; rfl
        | simp only [D, id_eq, Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_succ, Nat.succ_eq_add_one]
          have hk : (↑k + 1 : ℝ) ≠ 0 := by positivity
          have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp <;> ring
  let u : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | k+1 => c * ((B*q) * ((q*c*R)^k / k.factorial))
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).mp
    exact (((mo395566_exp_series (q*c*R)).summable.mul_left (B*q)).mul_left c)
  have hdBound (k : ℕ) (y : ℝ) (hy : y ∈ Ioo (-R) R) : ‖D k y‖ ≤ u k := by
    cases k with
    | zero => simp [D, u]
    | succ k =>
      change |c * (A (k+1) * (c*y)^k / (k.factorial : ℝ))| ≤ _
      rw [abs_mul, abs_of_nonneg hc]
      apply mul_le_mul_of_nonneg_left _ hc
      exact mo395566_G_abs_term hc hq hshift k (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
  have hx : x ∈ Ioo (-R) R := by
    have hh := (abs_le.mp (le_rfl : |x| ≤ |x|))
    constructor <;> dsimp [R] <;> linarith [hh.1, hh.2]
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected (fun k y _ => hterm k y)
    hdBound hx (mo395566_G_summable hc hq hA x) hx
  have hsum : Summable (fun k => D k x) := by
    apply (summable_nat_add_iff 1).mp
    exact (mo395566_G_summable hc hq hshift x).mul_left c
  rw [hsum.tsum_eq_zero_add, show D 0 x = 0 by rfl, zero_add] at h
  change HasDerivAt (mo395566_G c A)
    (∑' k, c * (A (k+1) * (c*x)^k / (k.factorial : ℝ))) x at h
  rw [tsum_mul_left] at h
  exact h

-- Differentiating a normalized exponential generating series shifts its coefficients.
private lemma mo395566_F_deriv {c q B : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {A : ℕ → ℝ} (hA : ∀ k, |A k| ≤ B * q^k) (x : ℝ) :
    HasDerivAt (mo395566_F c A)
      (mo395566_F c (fun k => c*(A (k+1) - A k)) x) x := by
  have hd := (((hasDerivAt_id x).const_mul c).neg.exp).mul (mo395566_G_deriv hc hq hA x)
  have hshift (k : ℕ) : |A (k+1)| ≤ (B*q)*q^k := by
    simpa only [pow_succ, mul_assoc, mul_comm (q^k) q] using hA (k+1)
  change HasDerivAt (mo395566_F c A) _ x at hd
  convert hd using 1 <;> try rfl
  simp only [id_eq, Pi.neg_apply, mul_one, mo395566_F, mo395566_G]
  have he (k : ℕ) : c * (A (k+1) - A k) * (c*x)^k / (k.factorial : ℝ) =
      c * (A (k+1) * (c*x)^k / k.factorial - A k * (c*x)^k / k.factorial) := by ring
  simp_rw [he, tsum_mul_left, (mo395566_G_summable hc hq hshift x).tsum_sub
    (mo395566_G_summable hc hq hA x)]
  ring

private lemma mo395566_F_iterated {c q B : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {A : ℕ → ℝ} (hA : ∀ k, |A k| ≤ B * q^k) (n : ℕ) :
    ∃ B' : ℝ, ∃ A' : ℕ → ℝ, (∀ k, |A' k| ≤ B' * q^k) ∧
      iteratedDeriv n (mo395566_F c A) = mo395566_F c A' := by
  induction n with
  | zero => exact ⟨B, A, hA, iteratedDeriv_zero⟩
  | succ n ih =>
    obtain ⟨B', A', hA', hiter⟩ := ih
    refine ⟨c * (B'*q+B'), fun k => c*(A' (k+1) - A' k), ?_, ?_⟩
    · intro k
      rw [abs_mul, abs_of_nonneg hc]
      calc
        _ ≤ c * (|A' (k+1)| + |A' k|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hc
        _ ≤ c * (B' * q^(k+1) + B' * q^k) :=
          mul_le_mul_of_nonneg_left (add_le_add (hA' _) (hA' _)) hc
        _ = _ := by rw [pow_succ]; ring
    · rw [iteratedDeriv_succ, hiter]
      funext x
      exact (mo395566_F_deriv hc hq hA' x).deriv

private def mo395566_c (n : ℕ) : ℝ := (n : ℝ) + 1

private lemma mo395566_c_pos (n : ℕ) : 0 < mo395566_c n := by unfold mo395566_c; positivity

private lemma mo395566_c_ge (n : ℕ) : 1/2 ≤ mo395566_c n := by
  unfold mo395566_c
  have hn : 0 ≤ (n:ℝ) := by positivity
  linarith

private noncomputable def mo395566_Tn (n : ℕ) : mo395566_H →ₗ[ℝ] mo395566_H :=
  mo395566_T_linear (mo395566_c_pos n) (mo395566_q_nonneg (mo395566_c_ge n))
    (mo395566_q_lt_one (mo395566_c_pos n))

private lemma mo395566_E_pair {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    inner ℝ (mo395566_E s hs) (mo395566_E t ht) = 1/(s+t) := by
  rw [L2.inner_def]
  have h := mo395566_gamma 0 (add_pos hs ht)
  simp only [pow_zero, mul_one, Nat.zero_add, pow_one, Nat.factorial_zero, Nat.cast_one] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [(mo395566_exp_memLp hs).coeFn_toLp, (mo395566_exp_memLp ht).coeFn_toLp]
    with x hxa hxb
  simp only [Real.inner_apply, show mo395566_E s hs x = _ from hxa,
    show mo395566_E t ht x = _ from hxb, ← Real.exp_add, add_mul, neg_add]

private lemma mo395566_E_tendsto {t : ℕ → ℝ} {s : ℝ} (ht : ∀ n, 0 < t n) (hs : 0 < s)
    (h : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => mo395566_E (t n) (ht n)) atTop (𝓝 (mo395566_E s hs)) := by
  have he (n : ℕ) : ‖mo395566_E (t n) (ht n) - mo395566_E s hs‖^2 =
      1/(t n+t n) - 1/(t n+s) - (1/(s+t n) - 1/(s+s)) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [mo395566_E_pair]
  have hn : s+s ≠ 0 := (add_pos hs hs).ne'
  have hu : Tendsto (fun n => 1/(t n+t n) - 1/(t n+s) - (1/(s+t n) - 1/(s+s)))
      atTop (𝓝 0) := by
    simpa only [sub_self, Pi.div_apply] using (((tendsto_const_nhds.div (h.add h) hn).sub
      (tendsto_const_nhds.div (h.add tendsto_const_nhds) hn)).sub
        ((tendsto_const_nhds.div (tendsto_const_nhds.add h) hn).sub tendsto_const_nhds) :
          Tendsto _ _ (𝓝 (1/(s+s) - 1/(s+s) - (1/(s+s) - 1/(s+s)))))
  simp_rw [← he] at hu
  have hl := Real.continuous_sqrt.continuousAt.tendsto.comp hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun n => Real.sqrt (‖mo395566_E (t n) (ht n) -
    mo395566_E s hs‖^2)) atTop (𝓝 (Real.sqrt 0)) at hl
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hl

private lemma mo395566_Tn_exp {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => mo395566_Tn n (mo395566_E s hs)) atTop (𝓝 (mo395566_E s hs)) := by
  have hc : Tendsto (fun n => mo395566_c n + s) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [mo395566_c]
    linarith
  have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hc
  change Tendsto (fun n => (mo395566_c n + s)⁻¹) atTop (𝓝 0) at hinv
  have ht : Tendsto (fun n => mo395566_t (mo395566_c n) s) atTop (𝓝 s) := by
    have hp : Tendsto (fun n => s + (1/4 - s^2) * (mo395566_c n + s)⁻¹)
        atTop (𝓝 s) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := s)).add
        ((tendsto_const_nhds (x := (1/4 - s^2))).mul hinv)
    convert hp using 1
    funext n
    unfold mo395566_t
    have hne := (add_pos (mo395566_c_pos n) hs).ne'
    field_simp
    ring
  have hr : Tendsto (fun n => mo395566_c n / (mo395566_c n + s)) atTop (𝓝 1) := by
    have hp : Tendsto (fun n => 1 - s * (mo395566_c n + s)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.mul hinv)
    convert hp using 1
    funext n
    have hne := (add_pos (mo395566_c_pos n) hs).ne'
    field_simp
    ring
  have hEt := mo395566_E_tendsto (fun n => mo395566_t_pos (mo395566_c_pos n) hs) hs ht
  have h := hr.smul hEt
  simp only [one_smul] at h
  convert h using 1
  funext n
  exact mo395566_T_E (mo395566_c_pos n) (mo395566_c_ge n) hs

private lemma mo395566_Tn_tendsto (f : mo395566_H) :
    Tendsto (fun n => mo395566_Tn n f) atTop (𝓝 f) := by
  have hspan (g : mo395566_H) (hg : g ∈ Submodule.span ℝ mo395566_expSet) :
      Tendsto (fun n => mo395566_Tn n g) atTop (𝓝 g) := by
    refine Submodule.span_induction (p := fun g _ => Tendsto (fun n => mo395566_Tn n g)
      atTop (𝓝 g)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨s, hs, rfl⟩
      exact mo395566_Tn_exp hs
    · simpa only [map_zero] using (tendsto_const_nhds (x := (0 : mo395566_H)))
    · intro x y _ _ hx hy
      simpa only [map_add] using hx.add hy
    · intro r x _ hx
      simpa only [map_smul] using (tendsto_const_nhds (x := r)).smul hx
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 (mo395566_dense_exp f) (ε/3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hspan g hg) (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hfg : dist (mo395566_Tn n f) (mo395566_Tn n g) ≤ dist f g := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact mo395566_T_contract (mo395566_c_pos n) (mo395566_q_nonneg (mo395566_c_ge n))
      (mo395566_q_lt_one (mo395566_c_pos n)) (f-g)
  have h₁ := dist_triangle (mo395566_Tn n f) (mo395566_Tn n g) f
  have h₂ := dist_triangle (mo395566_Tn n g) g f
  rw [dist_comm g f] at h₂
  linarith [hN n hn]

private lemma mo395566_F_smooth {c q B : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {A : ℕ → ℝ} (hA : ∀ k, |A k| ≤ B * q^k) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mo395566_F c A) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing A B with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact (fun x => (mo395566_F_deriv hc hq hA x).continuousAt) |> continuous_iff_continuousAt.2
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (mo395566_F_deriv hc hq hA x).differentiableAt, by simp, ?_⟩
    have hd : deriv (mo395566_F c A) = mo395566_F c (fun k => c*(A (k+1) - A k)) :=
      funext fun x => (mo395566_F_deriv hc hq hA x).deriv
    rw [hd]
    apply ih (B := c*(B*q+B))
    intro k
    rw [abs_mul, abs_of_nonneg hc]
    calc
      _ ≤ c * (|A (k+1)| + |A k|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hc
      _ ≤ c * (B*q^(k+1)+B*q^k) := mul_le_mul_of_nonneg_left (add_le_add (hA _) (hA _)) hc
      _ = _ := by rw [pow_succ]; ring

-- A smooth cutoff extends the regularization across zero while retaining decay at infinity.
private lemma mo395566_schwartz_F {c q B : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (hq' : q < 1) {A : ℕ → ℝ} (hA : ∀ k, |A k| ≤ B * q^k) :
    ∃ g : SchwartzMap ℝ ℝ, ∀ x ≥ 0, g x = mo395566_F c A x := by
  let g : ℝ → ℝ := fun x => Real.smoothTransition (x+1) * mo395566_F c A x
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := (Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const)).mul (mo395566_F_smooth hc.le hq hA)
  have hge (x : ℝ) (hx : 0 ≤ x) : g x = mo395566_F c A x := by
    simp [g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1)]
  refine ⟨⟨g, hg, ?_⟩, hge⟩
  intro m n
  obtain ⟨B', A', hA', hiter⟩ := mo395566_F_iterated hc.le hq hA n
  have hB : 0 ≤ B' := by simpa using (abs_nonneg (A' 0)).trans (hA' 0)
  let d := c*(1-q)
  have hd : 0 < d := mul_pos hc (sub_pos.mpr hq')
  have hn : (↑n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hcont : Continuous fun x => ‖x‖^m * ‖iteratedDeriv n g x‖ :=
    (continuous_norm.pow _).mul ((hg.continuous_iteratedDeriv n hn).norm)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (-1:ℝ) 0) hcont.continuousOn
  refine ⟨max C (max 0 (B' * ((m.factorial:ℝ)/d^m))), fun x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hx : 0 < x
  · have heq : g =ᶠ[𝓝 x] mo395566_F c A := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hge y hy.le
    rw [heq.iteratedDeriv_eq n, hiter, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx]
    have hpow : x^m * Real.exp (-(d*x)) ≤ (m.factorial:ℝ) / d^m := by
      have hh := Real.pow_div_factorial_le_exp (d*x) (mul_nonneg hd.le hx.le) m
      have hf : 0 < (m.factorial:ℝ) := by positivity
      have hh' := (div_le_iff₀ hf).mp hh
      rw [mul_pow] at hh'
      apply (le_div_iff₀ (pow_pos hd _)).2
      calc
        _ = (d^m * x^m) * Real.exp (-(d*x)) := by ring
        _ ≤ (Real.exp (d*x) * m.factorial) * Real.exp (-(d*x)) :=
          mul_le_mul_of_nonneg_right hh' (Real.exp_nonneg _)
        _ = _ := by rw [mul_comm (Real.exp (d*x)), mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, mul_one]
    calc
      _ ≤ x^m * (B' * Real.exp (-(d*x))) :=
        mul_le_mul_of_nonneg_left (mo395566_F_bound hc.le hq hA' hx.le) (pow_nonneg hx.le _)
      _ = B' * (x^m * Real.exp (-(d*x))) := by ring
      _ ≤ B' * ((m.factorial:ℝ)/d^m) := mul_le_mul_of_nonneg_left hpow hB
      _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)
  · by_cases hx' : x < -1
    · have heq : g =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [Iio_mem_nhds hx'] with y hy
        change y < -1 at hy
        simp [g, Real.smoothTransition.zero_of_nonpos (by linarith : y+1 ≤ 0)]
      rw [heq.iteratedDeriv_eq n]
      simp only [iteratedDeriv_const, ite_self, norm_zero, mul_zero]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · apply (hC (mem_image_of_mem _ ⟨le_of_not_gt hx', le_of_not_gt hx⟩)).trans
      exact le_max_left _ _

private lemma mo395566_schwartz_T {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (hq' : q < 1) (f : mo395566_H) :
    ∃ g : SchwartzMap ℝ ℝ, ∀ x ≥ 0, g x = mo395566_regularize c q f x := by
  let A := fun k => q^k * (c * inner ℝ (mo395566_W c hc k) f)
  have hA (k : ℕ) : |A k| ≤ (c * (1+c⁻¹) * ‖f‖) * q^k := by
    have hw : ‖mo395566_W c hc k‖ ≤ 1+c⁻¹ := by
      nlinarith [mo395566_W_norm hc k, sq_nonneg (‖mo395566_W c hc k‖ - 1),
        inv_nonneg.mpr hc.le]
    dsimp [A]
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq _), abs_of_pos hc]
    calc
      _ ≤ q^k * (c * (‖mo395566_W c hc k‖ * ‖f‖)) := by
        gcongr
        exact abs_real_inner_le_norm _ _
      _ ≤ q^k * (c * ((1+c⁻¹) * ‖f‖)) := by gcongr
      _ = _ := by ring
  obtain ⟨g, hg⟩ := mo395566_schwartz_F hc hq hq' hA
  refine ⟨g, fun x hx => (hg x hx).trans ?_⟩
  rw [mo395566_F, mo395566_G, ← tsum_mul_left, mo395566_regularize]
  apply tsum_congr
  intro k
  dsimp only [A]
  rw [mo395566_W_pair]
  change _ = _ * (Real.exp (-(c*x)) * (c*x)^k / (k.factorial : ℝ))
  ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_395566.main := by
  intro f hf hpos hcoeff ε hε
  let F : mo395566_H := hf.toLp f
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (mo395566_Tn_tendsto F) ε hε
  let c := mo395566_c N
  let q := mo395566_q c
  have hc : 0 < c := mo395566_c_pos N
  have hc' : 1/2 ≤ c := mo395566_c_ge N
  have hq : 0 ≤ q := mo395566_q_nonneg hc'
  have hq' : q < 1 := mo395566_q_lt_one hc
  let V := mo395566_T hc q F
  have hnorm : ‖F - V‖ < ε := by
    have hh := hN N le_rfl
    change dist V F < ε at hh
    rwa [dist_comm, dist_eq_norm] at hh
  obtain ⟨g, hg⟩ := mo395566_schwartz_T hc hq hq' F
  have hae : (V : ℝ → ℝ) =ᵐ[halfLineMeasure] g := by
    filter_upwards [mo395566_T_ae hc hq hq' F, mo395566_ae_half] with x hx hx'
    exact hx.trans (hg x hx').symm
  have hF : (F : ℝ → ℝ) =ᵐ[halfLineMeasure] f := hf.coeFn_toLp
  have hFpos : ∀ᵐ x ∂halfLineMeasure, 0 ≤ F x := by
    filter_upwards [hF, hpos] with x hx hx'
    rwa [hx]
  refine ⟨g, fun x hx => ?_, fun n => ?_, ?_⟩
  · rw [hg x hx]
    exact mo395566_regularize_nonneg hc.le hq hFpos hx
  · have h₁ : laguerreCoefficient g n = laguerreCoefficient V n := by
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      exact congrArg (fun z => z * laguerreFunction n x) hx.symm
    have h₂ : laguerreCoefficient F n = laguerreCoefficient f n := by
      apply integral_congr_ae
      filter_upwards [hF] with x hx
      exact congrArg (fun z => z * laguerreFunction n x) hx
    rw [h₁, ← mo395566_L_pair, mo395566_T_symm hc hq hq',
      mo395566_T_L hc hc', real_inner_smul_right, mo395566_L_pair, h₂]
    exact mul_nonneg (by unfold mo395566_multiplier; positivity) (hcoeff n)
  · have hsub : ((F-V : mo395566_H) : ℝ → ℝ) =ᵐ[halfLineMeasure]
        fun x => f x - g x := by
      filter_upwards [Lp.coeFn_sub F V, hF, hae] with x hx hy hz
      simpa only [Pi.sub_apply, hy, hz] using hx
    rw [← eLpNorm_congr_ae hsub, ← ENNReal.ofReal_toReal (Lp.memLp (F-V)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hnorm
