import OMAStatements.S_mo_147419
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable def mo147419_pair (v : NNReal) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))

instance mo147419_pair_probability (v : NNReal) : IsProbabilityMeasure (mo147419_pair v) := by
  unfold mo147419_pair
  infer_instance

def mo147419_c (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

def mo147419_monomial (m n : ℕ) (p : ℝ × ℝ) : ℂ :=
  star (mo147419_c p) ^ m * mo147419_c p ^ n

lemma mo147419_c_re (p : ℝ × ℝ) :
    mo147419_c p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [mo147419_c, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

lemma mo147419_continuous (m n : ℕ) : Continuous (mo147419_monomial m n) := by
  unfold mo147419_monomial
  simp_rw [mo147419_c_re]
  fun_prop

lemma mo147419_integrable (v : NNReal) (m n : ℕ) :
    Integrable (mo147419_monomial m n) (mo147419_pair v) := by
  let μ := gaussianReal 0 (v / 2)
  let r := m + n
  have hg : Integrable (fun x : ℝ => ‖x‖ ^ r) μ := by
    by_cases hr : r = 0
    · simp [hr]
    · have hLp : MemLp (id : ℝ → ℝ) (r : ENNReal) μ := by
        simpa using (memLp_id_gaussianReal (μ := 0) (v := v / 2) (r : NNReal))
      exact hLp.integrable_norm_pow hr
  have H := ((hg.comp_fst μ).add (hg.comp_snd μ)).const_mul ((2 : ℝ) ^ r)
  apply H.mono' (mo147419_continuous m n).aestronglyMeasurable
  filter_upwards [] with p
  change ‖mo147419_monomial m n p‖ ≤ 2 ^ r * (‖p.1‖ ^ r + ‖p.2‖ ^ r)
  rw [mo147419_monomial, norm_mul, norm_pow, norm_pow, norm_star, ← pow_add]
  have hnorm : ‖mo147419_c p‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    rw [mo147419_c_re]
    calc
      _ ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = _ := by simp
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · have hh : ‖mo147419_c p‖ ≤ 2 * ‖p.2‖ := by linarith
    calc
      _ ≤ (2 * ‖p.2‖) ^ r := pow_le_pow_left₀ (norm_nonneg _) hh _
      _ = _ := mul_pow _ _ _
      _ ≤ 2 ^ r * (‖p.1‖ ^ r + ‖p.2‖ ^ r) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have hh : ‖mo147419_c p‖ ≤ 2 * ‖p.1‖ := by linarith
    calc
      _ ≤ (2 * ‖p.1‖) ^ r := pow_le_pow_left₀ (norm_nonneg _) hh _
      _ = _ := mul_pow _ _ _
      _ ≤ 2 ^ r * (‖p.1‖ ^ r + ‖p.2‖ ^ r) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma mo147419_odd (v : NNReal) (m n : ℕ) (h : Odd (m + n)) :
    ∫ p, mo147419_monomial m n p ∂mo147419_pair v = 0 := by
  let e := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  let μ := gaussianReal 0 (v / 2)
  have he : MeasurePreserving (MeasurableEquiv.neg ℝ) μ μ :=
    ⟨(MeasurableEquiv.neg ℝ).measurable, by
      change Measure.map (fun x : ℝ => -x) μ = μ
      simpa only [μ, neg_zero] using
        (gaussianReal_map_neg (μ := 0) (v := v / 2))⟩
  have hp : MeasurePreserving e (mo147419_pair v) (mo147419_pair v) := he.prod he
  have hn (p : ℝ × ℝ) : mo147419_c (e p) = -mo147419_c p := by
    apply Complex.ext <;> rfl
  have hf (p : ℝ × ℝ) : mo147419_monomial m n (e p) = -mo147419_monomial m n p := by
    rw [mo147419_monomial, hn, star_neg]
    conv_lhs =>
      congr
      · rw [neg_pow]
      · rw [neg_pow]
    rw [show (-1 : ℂ) ^ m * star (mo147419_c p) ^ m *
        ((-1 : ℂ) ^ n * mo147419_c p ^ n) =
        (-1 : ℂ) ^ (m + n) * mo147419_monomial m n p by
      rw [pow_add, mo147419_monomial]
      ring]
    rw [h.neg_one_pow, neg_one_mul]
  have hh := hp.integral_comp e.measurableEmbedding (mo147419_monomial m n)
  simp_rw [hf, integral_neg] at hh
  generalize (∫ p, mo147419_monomial m n p ∂mo147419_pair v) = y at hh ⊢
  have hz : y + y = 0 := (congrArg (fun t => y + t) hh.symm).trans (add_neg_cancel y)
  rw [← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

open scoped BigOperators
open OMA.S_mo_147419

-- Expand a matrix power as a sum over walks with prescribed endpoints.
lemma mo147419_walk_expand {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (k : ℕ) (i j : Fin d) :
    (A ^ k) i j = ∑ a : Fin (k + 1) → Fin d,
      if a 0 = i ∧ a (Fin.last k) = j then
        ∏ q : Fin k, A (a q.castSucc) (a q.succ) else 0 := by
  classical
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Fin.last_zero, Finset.univ_eq_empty,
      Finset.prod_empty]
    rw [Finset.sum_eq_single (fun _ => i)]
    · simp
    · intro a _ ha
      apply if_neg
      intro h
      apply ha
      funext t
      have ht : t = 0 := Fin.eq_zero t
      simpa only [ht] using h.1
    · simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    let e := Fin.consEquiv (fun _ : Fin (k + 2) => Fin d)
    conv_rhs => rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (a 0), Finset.sum_eq_single i]
    · dsimp only [e, Fin.consEquiv_apply]
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, ← Fin.succ_last]
      by_cases h : a (Fin.last k) = j <;> simp [h]
    · intro b _ hb
      simp [e, hb]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

def mo147419_count {d k : ℕ} (a : Fin k → Fin d) (l : Fin d) : ℕ :=
  (Finset.univ.filter (fun t => a t = l)).card

-- The initial and final vertices account for the difference between the two counts.
lemma mo147419_count_shift {d k : ℕ} (a : Fin (k + 1) → Fin d) (l : Fin d) :
    mo147419_count (fun q => a q.castSucc) l + (if a (Fin.last k) = l then 1 else 0) =
    mo147419_count (fun q => a q.succ) l + (if a 0 = l then 1 else 0) := by
  simp only [mo147419_count, Finset.card_filter]
  rw [← Fin.sum_univ_castSucc (fun t => if a t = l then 1 else 0),
    Fin.sum_univ_succ]
  omega

lemma mo147419_count_sum {d k : ℕ} (a : Fin k → Fin d) :
    ∑ l, mo147419_count a l = k := by
  simp only [mo147419_count, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

lemma mo147419_prod_counts {d k : ℕ} (a : Fin k → Fin d) (f : Fin d → ℂ) :
    ∏ q, f (a q) = ∏ l, f l ^ mo147419_count a l := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ a (fun q => f (a q))]
  apply Finset.prod_congr rfl
  intro l _
  rw [mo147419_count, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro q hq
  rw [(Finset.mem_filter.mp hq).2]
open Set

lemma mo147419_radial (w : ℝ) (hw : 0 < w) (m : ℕ) :
    (∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1) * Real.exp (-(r ^ 2) / w)) =
      w ^ (m + 1) * (m.factorial : ℝ) / 2 := by
  let f (t : ℝ) := t ^ m * Real.exp (-(w⁻¹ * t))
  have hs : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact pow_pos (show 0 < r from hr) _
    · intro ht
      exact ⟨Real.sqrt t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  have hd (r : ℝ) (_ : r ∈ Ioi 0) :
      HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * r) (Ioi 0) r := by
    simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi (0 : ℝ))
  have hinj : InjOn (fun r : ℝ => r ^ 2) (Ioi 0) := by
    intro x hx y hy hxy
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hxy).resolve_right (by
      have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      intro h
      linarith)
  have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj f
  rw [hs] at hc
  have hrad : (∫ r in Ioi (0 : ℝ), |2 * r| • f (r ^ 2)) =
      2 * ∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1) * Real.exp (-(r ^ 2) / w) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    dsimp only [f]
    rw [abs_of_pos (by positivity : 0 < 2 * r), smul_eq_mul]
    have hpow : (r ^ 2) ^ m * r = r ^ (2 * m + 1) := by
      rw [pow_succ r (2 * m), pow_mul]
    rw [← hpow, show -(w⁻¹ * r ^ 2) = -(r ^ 2) / w by rw [div_eq_mul_inv]; ring]
    ring
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1)
    (r := w⁻¹) (by positivity) (inv_pos.mpr hw)
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial,
    one_div, inv_inv] at hgamma
  rw [← Nat.cast_succ, Real.rpow_natCast] at hgamma
  change (∫ r in Ioi (0 : ℝ), f r) = _ at hgamma
  rw [hc, hrad] at hgamma
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  exact hgamma

lemma mo147419_pdf (v : NNReal) (p : ℝ × ℝ) :
    gaussianPDFReal 0 (v / 2) p.1 * gaussianPDFReal 0 (v / 2) p.2 =
      (gaussianPDFReal 0 (v / 2) 0) ^ 2 *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (v : ℝ)) := by
  simp only [gaussianPDFReal, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [show 2 * ((v / 2 : NNReal) : ℝ) = (v : ℝ) by push_cast; ring]
  rw [show -(p.1 ^ 2 + p.2 ^ 2) / (v : ℝ) =
    -(p.1 ^ 2) / (v : ℝ) + -(p.2 ^ 2) / (v : ℝ) by ring, Real.exp_add]
  ring

lemma mo147419_realMoment_pos (v : NNReal) (hv : v ≠ 0) (m : ℕ) :
    (∫ p, (p.1 ^ 2 + p.2 ^ 2) ^ m ∂mo147419_pair v) =
      (v : ℝ) ^ m * (m.factorial : ℝ) := by
  let B := ∫ t in Ioo (-Real.pi) Real.pi, (1 : ℝ)
  let C := (gaussianPDFReal 0 (v / 2) 0) ^ 2
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hd : v / 2 ≠ 0 := div_ne_zero hv (by norm_num)
  have hm := measurable_gaussianPDF 0 (v / 2)
  have hform (n : ℕ) :
      (∫ p, (p.1 ^ 2 + p.2 ^ 2) ^ n ∂mo147419_pair v) =
        C * ((v : ℝ) ^ (n + 1) * (n.factorial : ℝ) / 2) * B := by
    rw [mo147419_pair, gaussianReal_of_var_ne_zero 0 hd, prod_withDensity hm hm]
    let ρ (p : ℝ × ℝ) := gaussianPDF 0 (v / 2) p.1 * gaussianPDF 0 (v / 2) p.2
    have hρ : Measurable ρ := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
    have hfinite : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, ρ p < ⊤ :=
      Filter.Eventually.of_forall (fun _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    change (∫ p, (p.1 ^ 2 + p.2 ^ 2) ^ n
      ∂((volume : Measure ℝ).prod volume).withDensity ρ) = _
    rw [integral_withDensity_eq_integral_toReal_smul hρ hfinite]
    simp only [ρ, gaussianPDF, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
    simp_rw [mo147419_pdf]
    let F (p : ℝ × ℝ) :=
      C * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (v : ℝ)) * (p.1 ^ 2 + p.2 ^ 2) ^ n
    change (∫ p, F p) = _
    rw [← integral_comp_polarCoord_symm F, polarCoord_target]
    have hpolar (p : ℝ × ℝ) :
        p.1 • F (polarCoord.symm p) =
          C * (p.1 ^ (2 * n + 1) * Real.exp (-(p.1 ^ 2) / (v : ℝ))) := by
      have hs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
      simp only [F, polarCoord_symm_apply, hs, smul_eq_mul]
      rw [pow_succ p.1 (2 * n), pow_mul]
      ring
    simp_rw [hpolar, integral_const_mul]
    rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
      ← Measure.prod_restrict]
    have hprod := integral_prod_mul
      (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (ν := (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi))
      (fun r : ℝ => r ^ (2 * n + 1) * Real.exp (-(r ^ 2) / (v : ℝ)))
      (fun _ : ℝ => (1 : ℝ))
    simp only [mul_one] at hprod
    rw [hprod, mo147419_radial _ hv']
    dsimp only [B]
    ring
  -- Normalize the common angular and density factors using the zeroth moment.
  have hzero := hform 0
  simp only [pow_zero, integral_const, probReal_univ, one_smul,
    pow_one, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add] at hzero
  rw [hform, pow_succ]
  linear_combination - ((v : ℝ) ^ m * (m.factorial : ℝ)) * hzero

lemma mo147419_realMoment (v : NNReal) (m : ℕ) :
    (∫ p, (p.1 ^ 2 + p.2 ^ 2) ^ m ∂mo147419_pair v) =
      (v : ℝ) ^ m * (m.factorial : ℝ) := by
  by_cases hv : v = 0
  · subst v
    rw [mo147419_pair, zero_div, gaussianReal_zero_var, Measure.prod_dirac, Measure.map_dirac]
    cases m <;> simp [integral_dirac]
  · exact mo147419_realMoment_pos v hv m

lemma mo147419_even (v : NNReal) (m : ℕ) :
    (∫ p, mo147419_monomial m m p ∂mo147419_pair v) =
      ((v : ℝ) : ℂ) ^ m * (m.factorial : ℂ) := by
  have hf (p : ℝ × ℝ) :
      mo147419_monomial m m p = (((p.1 ^ 2 + p.2 ^ 2) ^ m : ℝ) : ℂ) := by
    rw [mo147419_monomial, ← mul_pow, mul_comm, Complex.ofReal_pow]
    change ((mo147419_c p) * (starRingEnd ℂ) (mo147419_c p)) ^ m = _
    rw [Complex.mul_conj]
    simp only [Complex.normSq_apply, mo147419_c, pow_two]
  have hi : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ m) (mo147419_pair v) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, hf, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp (mo147419_integrable v m m)
  simp_rw [hf]
  change (∫ p, Complex.ofRealCLM ((p.1 ^ 2 + p.2 ^ 2) ^ m) ∂mo147419_pair v) = _
  rw [Complex.ofRealCLM.integral_comp_comm hi, mo147419_realMoment]
  change (((v : ℝ) ^ m * (m.factorial : ℝ) : ℝ) : ℂ) = _
  push_cast
  rfl
open OMA.S_mo_147419

-- Group the two independent real coordinates at each vertex.
def mo147419_equiv (d : ℕ) : Samples d ≃ᵐ (Fin d → ℝ × ℝ) where
  toFun x i := (x (i, 0), x (i, 1))
  invFun p q := if q.2 = 0 then (p q.1).1 else (p q.1).2
  left_inv x := by
    funext q
    obtain ⟨i, t⟩ := q
    fin_cases t <;> simp
  right_inv p := by
    funext i
    simp
  measurable_toFun := by
    refine measurable_pi_lambda _ (fun i => ?_)
    exact (measurable_pi_apply (i, 0)).prodMk (measurable_pi_apply (i, 1))
  measurable_invFun := by
    refine measurable_pi_lambda _ (fun q => ?_)
    change Measurable (fun p : Fin d → ℝ × ℝ => if q.2 = 0 then (p q.1).1 else (p q.1).2)
    have hp : Measurable (fun p : Fin d → ℝ × ℝ => p q.1) := measurable_pi_apply q.1
    by_cases h : q.2 = 0
    · simp only [if_pos h]
      exact measurable_fst.comp hp
    · simp only [if_neg h]
      exact measurable_snd.comp hp

lemma mo147419_preserving (d : ℕ) (v : NNReal) :
    MeasurePreserving (mo147419_equiv d) (sampleMeasure d v)
      (Measure.pi (fun _ : Fin d => mo147419_pair v)) := by
  let e := mo147419_equiv d
  have he : MeasurePreserving e.symm (Measure.pi (fun _ : Fin d => mo147419_pair v))
      (sampleMeasure d v) := by
    refine ⟨e.symm.measurable, ?_⟩
    unfold sampleMeasure
    symm
    apply Measure.pi_eq
    intro S hS
    have hpre : e.symm ⁻¹' (Set.univ.pi S) =
        Set.univ.pi (fun l : Fin d => S (l, 0) ×ˢ S (l, 1)) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall, Fin.forall_fin_two,
        Set.mem_prod]
      rfl
    rw [Measure.map_apply e.symm.measurable
      (MeasurableSet.pi Set.countable_univ (fun q _ => hS q)), hpre, Measure.pi_pi,
      Fintype.prod_prod_type]
    simp only [mo147419_pair, Measure.prod_prod, Fin.prod_univ_two]
  exact MeasurePreserving.symm e.symm he

lemma mo147419_walk_factor {d k : ℕ} (T : Matrix (Fin d) (Fin d) ℂ)
    (a : Fin (k + 1) → Fin d) (p : Fin d → ℝ × ℝ) :
    (∏ q : Fin k, scaled d T ((mo147419_equiv d).symm p) (a q.castSucc) (a q.succ)) =
      (∏ q : Fin k, T (a q.castSucc) (a q.succ)) *
        ∏ l, mo147419_monomial (mo147419_count (fun q => a q.castSucc) l)
          (mo147419_count (fun q => a q.succ) l) (p l) := by
  have hz (l : Fin d) : z d ((mo147419_equiv d).symm p) l = mo147419_c (p l) := rfl
  simp only [scaled, hz]
  calc
    _ = (∏ q : Fin k, T (a q.castSucc) (a q.succ)) *
          (∏ q : Fin k, star (mo147419_c (p (a q.castSucc)))) *
          (∏ q : Fin k, mo147419_c (p (a q.succ))) := by
      simp only [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q _
      ring
    _ = _ := by
      rw [mo147419_prod_counts (fun q => a q.castSucc) (fun l => star (mo147419_c (p l))),
        mo147419_prod_counts (fun q => a q.succ) (fun l => mo147419_c (p l)), mul_assoc,
        ← Finset.prod_mul_distrib]
      rfl

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_147419.main := by
  classical
  intro d k T v i j
  let e := mo147419_equiv d
  let μ := Measure.pi (fun _ : Fin d => mo147419_pair v)
  let W := Finset.univ.filter (fun a : Fin (k + 1) → Fin d => a 0 = i ∧ a (Fin.last k) = j)
  let f (p : Fin d → ℝ × ℝ) := ((scaled d T (e.symm p)) ^ k) i j
  have htrans := (mo147419_preserving d v).integral_comp e.measurableEmbedding f
  simp only [f, e, MeasurableEquiv.symm_apply_apply] at htrans
  rw [htrans]
  change (∫ p, (scaled d T (e.symm p) ^ k) i j ∂μ) = _
  simp_rw [mo147419_walk_expand, ← Finset.sum_filter]
  change (∫ p, ∑ a ∈ W, ∏ q : Fin k, scaled d T (e.symm p) (a q.castSucc) (a q.succ) ∂μ) = _
  let w (a : Fin (k + 1) → Fin d) := ∏ q : Fin k, T (a q.castSucc) (a q.succ)
  let H (a : Fin (k + 1) → Fin d) (l : Fin d) :=
    mo147419_monomial (mo147419_count (fun q => a q.castSucc) l)
      (mo147419_count (fun q => a q.succ) l)
  let G (a : Fin (k + 1) → Fin d) (p : Fin d → ℝ × ℝ) :=
    w a * ∏ l, H a l (p l)
  let K (a : Fin (k + 1) → Fin d) (l : Fin d) :=
    ∫ p, H a l p ∂mo147419_pair v
  have heq : (fun p => ∑ a ∈ W, ∏ q : Fin k,
      scaled d T (e.symm p) (a q.castSucc) (a q.succ)) = (fun p => ∑ a ∈ W, G a p) := by
    funext p
    exact Finset.sum_congr rfl (fun a _ => mo147419_walk_factor T a p)
  rw [heq, integral_finsetSum]
  · have hInt (a : Fin (k + 1) → Fin d) :
        (∫ p, G a p ∂μ) = w a * ∏ l, K a l := by
      calc
        (∫ p, G a p ∂μ) = w a * ∫ p, (∏ l, H a l (p l)) ∂μ :=
          integral_const_mul (μ := μ) (w a) (fun p => ∏ l, H a l (p l))
        _ = _ := congrArg (fun t => w a * t)
          (integral_fintype_prod_eq_prod (μ := fun _ : Fin d => mo147419_pair v) (H a))
    simp_rw [hInt]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, closedWalkMoment, Finset.mul_sum]
      change (∑ a ∈ W, _) = ∑ a ∈ W, _
      apply Finset.sum_congr rfl
      intro a ha
      have hends : a 0 = i ∧ a (Fin.last k) = i := (Finset.mem_filter.mp ha).2
      have hc (l : Fin d) :
          mo147419_count (fun q => a q.succ) l =
            mo147419_count (fun q => a q.castSucc) l := by
        have h := mo147419_count_shift a l
        rw [hends.1, hends.2] at h
        omega
      change w a * (∏ l, K a l) = ((v : ℝ) : ℂ) ^ k *
        (w a * ∏ l, (Nat.factorial (mo147419_count (fun q => a q.castSucc) l) : ℂ))
      simp_rw [K, H, hc, mo147419_even, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, mo147419_count_sum]
      ring
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro a ha
      have hends : a 0 = i ∧ a (Fin.last k) = j := (Finset.mem_filter.mp ha).2
      have h := mo147419_count_shift a i
      rw [hends.1, hends.2, if_pos rfl, if_neg (Ne.symm hij)] at h
      have hh : Odd (mo147419_count (fun q => a q.castSucc) i +
          mo147419_count (fun q => a q.succ) i) :=
        ⟨mo147419_count (fun q => a q.succ) i, by omega⟩
      have hz : K a i = 0 := mo147419_odd v _ _ hh
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
  · intro a _
    exact (Integrable.fintype_prod (fun l => mo147419_integrable v
      (mo147419_count (fun q => a q.castSucc) l)
      (mo147419_count (fun q => a q.succ) l))).const_mul (w a)
