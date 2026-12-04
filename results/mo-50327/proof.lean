import OMAStatements.S_mo_50327

open Filter Topology BigOperators MeasureTheory Asymptotics FourierTransform
open scoped FourierTransform
open OMA.S_mo_50327

namespace OMA.P_mo_50327

def Good (z : ℂ) : Prop := ∀ n : ℕ, n ≠ 0 → z ≠ -(n : ℂ)

lemma good_div {z : ℂ} (hz : Good z) {n : ℕ} (hn : n ≠ 0) :
    Good (z / (n : ℂ)) := by
  intro m hm he
  apply hz (m * n) (mul_ne_zero hm hn)
  have he' := (div_eq_iff (by exact_mod_cast hn : (n : ℂ) ≠ 0)).mp he
  push_cast
  linear_combination he'

-- The logarithmic remainder in Euler’s approximation to Gamma.
noncomputable def logTerm (w : ℂ) (n : ℕ) : ℂ :=
  w / (n : ℂ) - Complex.log (1 + w / (n : ℂ))

lemma logTerm_zero (w : ℂ) : logTerm w 0 = 0 := by
  simp [logTerm]

lemma logTerm_zero_left (n : ℕ) : logTerm 0 n = 0 := by
  simp [logTerm]

lemma logTerm_div (z : ℂ) (n m : ℕ) :
    logTerm (z / (n : ℂ)) m = logTerm z (n * m) := by
  simp only [logTerm, Nat.cast_mul, div_div]

lemma sum_shift (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ j ∈ Finset.range N, f (j + 1) := by
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

lemma prod_shift (f : ℕ → ℂ) (N : ℕ) :
    (∏ n ∈ Finset.Icc 1 N, f n) = ∏ j ∈ Finset.range N, f (j + 1) := by
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega, Finset.prod_Ico_eq_prod_range]
  simp [Nat.add_comm]

lemma tendsto_sum_Icc {f : ℕ → ℂ} (hs : Summable f) (h0 : f 0 = 0) :
    Tendsto (fun N => ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 (∑' n, f n)) := by
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => ?_
    omega
  have ht := hs.hasSum.tendsto_sum_nat.comp hsucc
  refine ht.congr (fun N => ?_)
  change (∑ i ∈ Finset.range (N + 1), f i) = _
  rw [Finset.sum_range_succ', h0, add_zero, sum_shift]

noncomputable def invSq (n : ℕ) : ℝ := ((n : ℝ) ^ 2)⁻¹

lemma summable_invSq : Summable invSq := by
  exact Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))

lemma invSq_nonneg (n : ℕ) : 0 ≤ invSq n := by
  unfold invSq
  positivity

lemma logTerm_bound (z : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖logTerm z n‖ ≤ C * invSq n := by
  have hd : Tendsto (fun n : ℕ => z / (n : ℂ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_zero, mul_zero, div_eq_mul_inv] using tendsto_const_nhds.mul hc
  have hnorm : Tendsto (fun n : ℕ => ‖z / (n : ℂ)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hd.norm
  have he : ∀ᶠ n : ℕ in atTop, ‖z / (n : ℂ)‖ ≤ (1 : ℝ) / 2 :=
    hnorm.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let B : ℝ := ‖z‖ ^ 2
  let C : ℝ := B + ∑ n ∈ Finset.range N, ‖logTerm z n‖ * (n : ℝ) ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBC : B ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨C, hB.trans hBC, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [logTerm_zero, invSq]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : ‖logTerm z n‖ * (n : ℝ) ^ 2 ≤ C := by
    by_cases h : N ≤ n
    · have hhalf := hN n h
      have hlog := Complex.norm_log_one_add_sub_self_le (hhalf.trans_lt (by norm_num))
      have hinv : (1 - ‖z / (n : ℂ)‖)⁻¹ ≤ 2 := by
        have hle : (1 : ℝ) / 2 ≤ 1 - ‖z / (n : ℂ)‖ := by linarith
        have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hle
        norm_num [one_div] at hdiv
        simpa only [norm_div, Complex.norm_natCast] using hdiv
      have hbase : ‖logTerm z n‖ ≤ B * invSq n := by
        unfold logTerm
        rw [norm_sub_rev]
        calc
          _ ≤ ‖z / (n : ℂ)‖ ^ 2 * (1 - ‖z / (n : ℂ)‖)⁻¹ / 2 := hlog
          _ ≤ ‖z / (n : ℂ)‖ ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖z / (n : ℂ)‖)]
          _ = _ := by rw [norm_div, Complex.norm_natCast, div_pow, div_eq_mul_inv]; rfl
      have hh := mul_le_mul_of_nonneg_right hbase (sq_nonneg (n : ℝ))
      have heq : B * invSq n * (n : ℝ) ^ 2 = B := by
        unfold invSq
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hnR.ne'), mul_one]
      rw [heq] at hh
      exact hh.trans hBC
    · exact (Finset.single_le_sum (f := fun k : ℕ => ‖logTerm z k‖ * (k : ℝ) ^ 2)
        (fun k _ => by positivity) (Finset.mem_range.mpr (by omega))).trans
          (le_add_of_nonneg_left hB)
  simpa only [invSq, div_eq_mul_inv] using (le_div_iff₀ (sq_pos_of_pos hnR)).mpr hh

lemma logTerm_summable (z : ℂ) : Summable (logTerm z) := by
  obtain ⟨C, _, hC⟩ := logTerm_bound z
  exact Summable.of_norm_bounded (summable_invSq.mul_left C) hC

lemma factorial_prod (N : ℕ) :
    (∏ j ∈ Finset.range N, ((j : ℂ) + 1)) = (N.factorial : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

lemma one_add_ne_zero {w : ℂ} (hw : Good w) {n : ℕ} (hn : n ≠ 0) :
    1 + w / (n : ℂ) ≠ 0 := by
  have h := good_div hw hn 1 (by decide)
  simpa only [Nat.cast_one] using (show 1 + w / (n : ℂ) ≠ 0 from fun e => h (by linear_combination e))

lemma exp_sum_logTerm {w : ℂ} (hw : Good w) (N : ℕ) :
    Complex.exp (∑ n ∈ Finset.Icc 1 N, logTerm w n) =
      Complex.exp (w * (harmonic N : ℂ)) /
        ∏ n ∈ Finset.Icc 1 N, (1 + w / (n : ℂ)) := by
  unfold logTerm
  rw [Finset.sum_sub_distrib, Complex.exp_sub, Complex.exp_sum _ (fun n : ℕ => Complex.log (1 + w / (n : ℂ)))]
  congr 1
  · congr 1
    rw [sum_shift, harmonic]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [div_eq_mul_inv]
  · apply Finset.prod_congr rfl
    intro n hn
    exact Complex.exp_log (one_add_ne_zero hw (by have := (Finset.mem_Icc.mp hn).1; omega))

lemma gammaSeq_mul {w : ℂ} (hw : Good w) (hw0 : w ≠ 0) {N : ℕ} (hN : 0 < N) :
    Complex.exp (∑ n ∈ Finset.Icc 1 N, logTerm w n) =
      (w * Complex.GammaSeq w N) * Complex.exp (w * (Real.eulerMascheroniSeq' N : ℂ)) := by
  rw [exp_sum_logTerm hw, Complex.GammaSeq, Finset.prod_range_succ']
  have hp : (∏ j ∈ Finset.range N, (w + ((j + 1 : ℕ) : ℂ))) =
      (N.factorial : ℂ) * ∏ n ∈ Finset.Icc 1 N, (1 + w / (n : ℂ)) := by
    rw [prod_shift, ← factorial_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hn : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    push_cast
    field_simp
    ring
  simp only [Nat.cast_zero, add_zero]
  rw [hp, Real.eulerMascheroniSeq', if_neg hN.ne', Complex.ofReal_sub]
  have hcast : ((↑(↑(harmonic N) : ℝ)) : ℂ) = (harmonic N : ℂ) := by push_cast; rfl
  rw [hcast, mul_sub, Complex.exp_sub]
  have hnr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hnc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Complex.cpow_def_of_ne_zero hnc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hnr.le, mul_comm ((Real.log (N : ℝ) : ℝ) : ℂ) w]
  have hfac : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero N)
  have hprod : (∏ n ∈ Finset.Icc 1 N, (1 + w / (n : ℂ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro n hn
    apply one_add_ne_zero hw
    have := (Finset.mem_Icc.mp hn).1
    omega
  push_cast
  field_simp [hw0, hfac, hprod, Complex.exp_ne_zero]

lemma exp_tsum_logTerm {w : ℂ} (hw : Good w) :
    Complex.exp (∑' n, logTerm w n) =
      Complex.Gamma (1 + w) * Complex.exp (w * (Real.eulerMascheroniConstant : ℂ)) := by
  by_cases hw0 : w = 0
  · simp [hw0, logTerm_zero_left, Complex.Gamma_one]
  have hl := Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_sum_Icc (logTerm_summable w) (logTerm_zero w))
  have hg : Tendsto (fun N => w * Complex.GammaSeq w N) atTop
      (𝓝 (Complex.Gamma (1 + w))) := by
    rw [add_comm, Complex.Gamma_add_one w hw0]
    exact tendsto_const_nhds.mul (Complex.GammaSeq_tendsto_Gamma w)
  have hc : Tendsto (fun N => (Real.eulerMascheroniSeq' N : ℂ)) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_eulerMascheroniSeq'
  have hr := hg.mul (Complex.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x := w)).mul hc))
  apply tendsto_nhds_unique hl
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (gammaSeq_mul hw hw0 hN).symm


noncomputable def mobiusLog (z : ℂ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.moebius n : ℂ) * ∑' m, logTerm (z / (n : ℂ)) m

lemma mobius_norm_le (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

lemma mobiusLog_sums (z : ℂ) : HasSum (mobiusLog z) (logTerm z 1) := by
  let f : ℕ × ℕ → ℂ := fun p => (ArithmeticFunction.moebius p.1 : ℂ) * logTerm z (p.1 * p.2)
  obtain ⟨C, hC, hbound⟩ := logTerm_bound z
  have hd : Summable (fun p : ℕ × ℕ => (C * invSq p.1) * invSq p.2) :=
    (summable_invSq.mul_left C).mul_of_nonneg summable_invSq
      (fun n => mul_nonneg hC (invSq_nonneg n)) invSq_nonneg
  have hf : Summable f := by
    refine Summable.of_norm_bounded hd fun p => ?_
    have he : invSq (p.1 * p.2) = invSq p.1 * invSq p.2 := by
      simp only [invSq, Nat.cast_mul, mul_pow, mul_inv_rev, mul_comm]
    calc
      ‖f p‖ = ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ * ‖logTerm z (p.1 * p.2)‖ :=
        norm_mul _ _
      _ ≤ ‖logTerm z (p.1 * p.2)‖ := by
        simpa using mul_le_mul_of_nonneg_right (mobius_norm_le p.1) (norm_nonneg _)
      _ ≤ C * invSq (p.1 * p.2) := hbound _
      _ = _ := by rw [he, mul_assoc]
  have hrow : (fun n => ∑' m, f (n, m)) = mobiusLog z := by
    funext n
    simp only [f, mobiusLog, logTerm_div, tsum_mul_left]
  have hsum : Summable (mobiusLog z) := by
    rw [← hrow]
    apply (hf.hasSum.tsum_fiberwise Prod.fst).summable.congr
    intro n
    let eqv : ℕ ≃ ↑((Prod.fst : ℕ × ℕ → ℕ) ⁻¹' {n}) :=
      { toFun := fun m => ⟨(n, m), rfl⟩
        invFun := fun p => p.val.2
        left_inv := fun _ => rfl
        right_inv := fun p => by
          apply Subtype.ext
          exact Prod.ext p.property.symm rfl }
    exact (eqv.tsum_eq (fun p => f p)).symm
  suffices hh : (∑' n, mobiusLog z n) = logTerm z 1 by
    rw [← hh]
    exact hsum.hasSum
  rw [← hrow, ← hf.tsum_prod' hf.prod_factor]
  let g : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hgroup := hf.hasSum.tsum_fiberwise g
  rw [← hgroup.tsum_eq]
  have hconv : ∀ k, (∑' p : ↑(g ⁻¹' {k}), f p) =
      if k = 1 then logTerm z 1 else 0 := by
    intro k
    by_cases hk : k = 0
    · subst k
      have hh (p : ↑(g ⁻¹' {0})) : f p = 0 := by
        have hp : p.val.1 * p.val.2 = 0 := p.property
        simp [f, hp, logTerm_zero]
      simp [hh]
    have hi (p : ℕ × ℕ) :
        (g ⁻¹' {k} : Set (ℕ × ℕ)).indicator f p =
          if p ∈ k.divisorsAntidiagonal then f p else 0 := by
      simp [Set.indicator, g, Nat.mem_divisorsAntidiagonal, hk]
    rw [tsum_subtype]
    rw [tsum_eq_sum (s := k.divisorsAntidiagonal) (fun p hp => by simp [hi, hp])]
    simp only [hi]
    have hh : (∑ p ∈ k.divisorsAntidiagonal, (if p ∈ k.divisorsAntidiagonal then f p else 0)) =
        ∑ p ∈ k.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) * logTerm z k := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [if_pos hp]
      change (ArithmeticFunction.moebius p.1 : ℂ) * logTerm z (p.1 * p.2) = _
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    rw [hh, ← Finset.sum_mul]
    have hmu := congrArg (fun a : ArithmeticFunction ℤ => a k)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply] at hmu
    change (∑ p ∈ k.divisorsAntidiagonal,
      ArithmeticFunction.moebius p.1 * (ArithmeticFunction.zeta p.2 : ℤ)) = _ at hmu
    have hzeta : ∀ p ∈ k.divisorsAntidiagonal, (ArithmeticFunction.zeta p.2 : ℤ) = 1 := by
      intro p hp
      have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hne : p.2 ≠ 0 := by rintro hzero; simp [hzero] at h; exact hk h.symm
      simp [ArithmeticFunction.zeta_apply_ne hne]
    have hmu' : (∑ p ∈ k.divisorsAntidiagonal, ArithmeticFunction.moebius p.1) =
        if k = 1 then 1 else 0 := by
      rw [← ArithmeticFunction.one_apply]
      convert hmu using 1
      apply Finset.sum_congr rfl
      intro p hp
      rw [hzeta p hp, mul_one]
    rw [← Int.cast_sum, hmu']
    split_ifs with he
    · subst k
      simp
    · simp
  simp_rw [hconv]
  simp

lemma corrected_as_exp {z : ℂ} (hz : Good z) (N : ℕ) :
    correctedProduct z N =
      (1 + z) * Complex.exp (∑ n ∈ Finset.Icc 1 N, mobiusLog z n) := by
  rw [correctedProduct, gammaProduct, mul_assoc, Complex.exp_sum]
  congr 1
  have hs : (Real.eulerMascheroniConstant : ℂ) * z * (mobiusPartial N : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) *
        (z / (n : ℂ) * (Real.eulerMascheroniConstant : ℂ)) := by
    unfold mobiusPartial
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hs, Complex.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp only [mobiusLog, Complex.exp_int_mul, exp_tsum_logTerm (good_div hz hn0),
    mul_zpow]

lemma corrected_limit {z : ℂ} (hz : Good z) :
    Tendsto (correctedProduct z) atTop (𝓝 (Complex.exp z)) := by
  have hh : mobiusLog z 0 = 0 := by simp [mobiusLog]
  have ht := (tendsto_const_nhds (x := 1 + z)).mul (Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_sum_Icc (mobiusLog_sums z).summable hh))
  have he : (1 + z) * Complex.exp (logTerm z 1) = Complex.exp z := by
    simp only [logTerm, Nat.cast_one, div_one, Complex.exp_sub,
      Complex.exp_log (by simpa using one_add_ne_zero hz (n := 1) (by decide))]
    have hne : 1 + z ≠ 0 := by simpa using one_add_ne_zero hz (n := 1) (by decide)
    rw [← mul_div_assoc, mul_comm (1 + z), mul_div_cancel_right₀ _ hne]
  rw [(mobiusLog_sums z).tsum_eq, he] at ht
  exact ht.congr (fun N => (corrected_as_exp hz N).symm)


lemma gamma_limit_of_mobius (z : ℂ)
    (hc : Tendsto (correctedProduct z) atTop (𝓝 (Complex.exp z)))
    (hm : Tendsto mobiusPartial atTop (𝓝 0)) :
    Tendsto (gammaProduct z) atTop (𝓝 (Complex.exp z)) := by
  have he : Tendsto (fun N => Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z *
      (mobiusPartial N : ℂ))) atTop (𝓝 1) := by
    have hcst : Tendsto (fun N : ℕ => (mobiusPartial N : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hm
    simpa only [Function.comp_def, mul_zero, Complex.exp_zero] using
      Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hcst)
  have ht := hc.div he one_ne_zero
  simp only [div_one] at ht
  apply ht.congr
  intro N
  exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)

lemma mobius_limit_of_gamma (x : ℝ) (hx : x ≠ 0)
    (hc : Tendsto (correctedProduct (x : ℂ)) atTop (𝓝 (Complex.exp (x : ℂ))))
    (hu : Tendsto (gammaProduct (x : ℂ)) atTop (𝓝 (Complex.exp (x : ℂ)))) :
    Tendsto mobiusPartial atTop (𝓝 0) := by
  have ht := hc.div hu (Complex.exp_ne_zero _)
  rw [div_self (Complex.exp_ne_zero _)] at ht
  have he : Tendsto (fun N => Complex.exp ((Real.eulerMascheroniConstant : ℂ) * (x : ℂ) *
      (mobiusPartial N : ℂ))) atTop (𝓝 1) := by
    refine ht.congr' ?_
    filter_upwards [hu.eventually_ne (Complex.exp_ne_zero _)] with N hN
    change (gammaProduct (x : ℂ) N *
      Complex.exp ((Real.eulerMascheroniConstant : ℂ) * (x : ℂ) *
        (mobiusPartial N : ℂ))) / gammaProduct (x : ℂ) N = _
    rw [mul_comm, mul_div_cancel_right₀ _ hN]
  have hr : Tendsto (fun N => Real.exp (Real.eulerMascheroniConstant * x * mobiusPartial N))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re]
      using Complex.continuous_re.continuousAt.tendsto.comp he
  have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  simp only [Function.comp_def, Real.log_exp, Real.log_one] at hl
  have hne : Real.eulerMascheroniConstant * x ≠ 0 :=
    mul_ne_zero (ne_of_gt (by linarith [Real.one_half_lt_eulerMascheroniConstant])) hx
  simpa only [zero_div, mul_comm (Real.eulerMascheroniConstant * x),
    mul_div_cancel_right₀ _ hne] using hl.div_const (Real.eulerMascheroniConstant * x)

lemma input_good (z : ℂ) (hz : ∀ n : ℕ, z ≠ -((n : ℂ) + 1)) : Good z := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simpa only [Nat.cast_succ] using hz k

lemma real_good {x : ℝ} (hx : -1 < x) : Good (x : ℂ) := by
  intro n hn he
  have hre := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith


noncomputable def logPartial (t : ℝ) : ℂ := mobiusPartial ⌊Real.exp t⌋₊

lemma harmonic_step (n : ℕ) :
    mobiusPartial (n + 1) - mobiusPartial n =
      (ArithmeticFunction.moebius (n + 1) : ℝ) / (n + 1 : ℝ) := by
  have he : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold mobiusPartial
  rw [he, Finset.sum_insert (by simp)]
  push_cast
  ring

lemma log_estimate_nat {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    |mobiusPartial b - mobiusPartial a| ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast ha.trans_le hab
    have hc : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb hc)
    rw [Real.log_div hb.ne' hc.ne'] at hlog
    have hdiv : 1 - (b : ℝ) / ((b : ℝ) + 1) = 1 / ((b : ℝ) + 1) := by
      field_simp
      ring
    have hineq : 1 / ((b : ℝ) + 1) ≤ Real.log ((b : ℝ) + 1) - Real.log (b : ℝ) := by
      rw [← hdiv]
      linarith
    have hμ : |(ArithmeticFunction.moebius (b + 1) : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := b + 1))
    rw [show mobiusPartial (b + 1) - mobiusPartial a =
      (mobiusPartial (b + 1) - mobiusPartial b) + (mobiusPartial b - mobiusPartial a) by ring]
    rw [harmonic_step, Nat.cast_succ]
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_of_pos hc]
    linarith [div_le_div_of_nonneg_right hμ hc.le, hineq]

lemma logPartial_zero {t : ℝ} (_ht : t < 0) : logPartial t = 0 := by
  have he : Real.exp t < 1 := by simpa using Real.exp_lt_exp.mpr _ht
  change (mobiusPartial ⌊Real.exp t⌋₊ : ℂ) = 0
  rw [Nat.floor_eq_zero.mpr he]
  simp [mobiusPartial]

lemma logPartial_measurable : Measurable logPartial := by
  unfold logPartial
  exact (Measurable.of_discrete (f := fun n : ℕ => (mobiusPartial n : ℂ))).comp
    ((show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_mono h).measurable.comp
      Real.continuous_exp.measurable)

lemma logPartial_increment {t u : ℝ} (htu : t ≤ u) (_ht : 0 ≤ t) :
    ‖logPartial u - logPartial t‖ ≤ (u - t) + Real.exp (-t) := by
  let a := ⌊Real.exp t⌋₊
  let b := ⌊Real.exp u⌋₊
  have hab : a ≤ b := Nat.floor_mono (Real.exp_le_exp.mpr htu)
  have he : Real.exp t < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : (b : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos _).le
  change ‖(mobiusPartial b : ℂ) - (mobiusPartial a : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases hab' : a = b
  · rw [hab', sub_self, abs_zero]
    positivity
  have hac : a + 1 ≤ b := by omega
  have h := log_estimate_nat (Nat.succ_pos a) hac
  have hn : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hstep : |mobiusPartial (a + 1) - mobiusPartial a| ≤ Real.exp (-t) := by
    rw [harmonic_step, abs_div, abs_of_pos hn, Real.exp_neg]
    have hμ : |(ArithmeticFunction.moebius (a + 1) : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a + 1))
    exact (div_le_div_of_nonneg_right hμ hn.le).trans (by simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos t) he.le)
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlog := Real.log_le_log hb' hb
  have hlog' := Real.log_le_log (Real.exp_pos t) he.le
  rw [Real.log_exp] at hlog hlog'
  rw [show mobiusPartial b - mobiusPartial a =
    (mobiusPartial b - mobiusPartial (a + 1)) + (mobiusPartial (a + 1) - mobiusPartial a) by ring]
  push_cast at h
  linarith [abs_add_le (mobiusPartial b - mobiusPartial (a + 1))
    (mobiusPartial (a + 1) - mobiusPartial a)]

lemma logPartial_growth (t : ℝ) : ‖logPartial t‖ ≤ |t| + 2 := by
  by_cases ht : 0 ≤ t
  · have h := logPartial_increment ht (le_refl 0)
    have hzero : logPartial 0 = 1 := by norm_num [logPartial, mobiusPartial, ArithmeticFunction.moebius]
    rw [hzero, sub_zero, neg_zero, Real.exp_zero] at h
    have hh := norm_add_le (logPartial t - 1) 1
    rw [sub_add_cancel, norm_one] at hh
    linarith [le_abs_self t]
  · rw [logPartial_zero (lt_of_not_ge ht), norm_zero]
    positivity


-- Abel summation identifies the Laplace transform of the weighted Möbius sums.
noncomputable def zetaRegular : ℂ → ℂ :=
  Function.update (fun s => s * riemannZeta (1 + s)) 0 1

lemma zetaRegular_continuous : Continuous zetaRegular := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    rw [zetaRegular, continuousAt_update_same]
    have hshift : Tendsto (fun s : ℂ => 1 + s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun s : ℂ => 1 + s) 0 :=
          (continuous_const.add continuous_id).continuousAt
        simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
        exact fun e => hs (by linear_combination e)
    have h := riemannZeta_residue_one.comp hshift
    simpa only [Function.comp_def, add_sub_cancel_left] using h
  · rw [zetaRegular, continuousAt_update_of_ne hs]
    have hne : 1 + s ≠ 1 := fun e => hs (by linear_combination e)
    exact continuousAt_id.mul ((differentiableAt_riemannZeta hne).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt)

lemma zetaRegular_ne_zero {s : ℂ} (hs : 0 ≤ s.re) : zetaRegular s ≠ 0 := by
  by_cases h : s = 0
  · simp [zetaRegular, h]
  rw [zetaRegular, Function.update_of_ne h]
  exact mul_ne_zero h (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))

noncomputable def laplaceBoundary (s : ℂ) : ℂ := (zetaRegular s)⁻¹

lemma laplaceBoundary_continuous {s : ℂ} (hs : 0 ≤ s.re) :
    ContinuousAt laplaceBoundary s :=
  zetaRegular_continuous.continuousAt.inv₀ (zetaRegular_ne_zero hs)

noncomputable def weightedMobius (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ) / (n : ℂ)

lemma weightedMobius_partial (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, weightedMobius k) = (mobiusPartial n : ℂ) := by
  simp only [mobiusPartial, weightedMobius, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_intCast, Complex.ofReal_natCast]

lemma LSeries_weightedMobius (s : ℂ) :
    LSeries weightedMobius s = LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) := by
  unfold LSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [LSeries.term, hn, if_false, weightedMobius, Complex.cpow_add _ _ hnc, Complex.cpow_one]
  rw [div_div, mul_comm (n : ℂ)]

lemma LSeriesSummable_weightedMobius {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable weightedMobius s := by
  have hh : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [ArithmeticFunction.abscissaOfAbsConv_moebius]
    exact_mod_cast (show (1 : ℝ) < (s + 1).re by simp; linarith)
  unfold LSeriesSummable at *
  apply hh.congr
  intro n
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [LSeries.term, hn, if_false, weightedMobius, Complex.cpow_add _ _ hnc, Complex.cpow_one]
  rw [div_div, mul_comm (n : ℂ)]

lemma weightedMobius_growth {r : ℝ} (hr : 0 < r) :
    (fun n => ∑ k ∈ Finset.Icc 1 n, weightedMobius k) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ r) := by
  have hlog := (isLittleO_log_rpow_atTop hr).isBigO.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hone : (fun _ : ℕ => (2 : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ r) := by
    apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hp := Real.one_le_rpow h hr.le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  have h := (hlog.add hone)
  apply Asymptotics.IsBigO.trans (g := fun n : ℕ => Real.log (n : ℝ) + 2) _ h
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [weightedMobius_partial]
  have hb := logPartial_growth (Real.log (n : ℝ))
  have he : logPartial (Real.log (n : ℝ)) = (mobiusPartial n : ℂ) := by
    simp [logPartial, Real.exp_log hnp]
  rw [he, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))] at hb
  simpa only [Function.comp_def, one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ Real.log (n : ℝ) + 2)]
    using hb


lemma laplace_integral {s : ℂ} (hs : 0 < s.re) :
    (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * logPartial t) = laplaceBoundary s := by
  let g : ℝ → ℂ := fun u => (mobiusPartial ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(s + 1))
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have ha := LSeries_eq_mul_integral weightedMobius (r := s.re / 2) (by linarith)
    (by linarith) (LSeriesSummable_weightedMobius hs) (weightedMobius_growth (by linarith : 0 < s.re / 2))
  simp only [weightedMobius_partial] at ha
  change LSeries weightedMobius s = s * ∫ u in Set.Ioi 1, g u at ha
  have hζ := LSeries_one_mul_Lseries_moebius (s := s + 1) (by simp; linarith)
  rw [LSeries_one_eq_riemannZeta (by simp; linarith), ← LSeries_weightedMobius, ha] at hζ
  have hre : 1 ≤ (1 + s).re := by simp; linarith
  have hz := riemannZeta_ne_zero_of_one_le_re hre
  rw [add_comm s 1] at hζ
  have hvale : (∫ u in Set.Ioi 1, g u) = laplaceBoundary s := by
    rw [laplaceBoundary, zetaRegular, Function.update_of_ne hs0]
    rw [inv_eq_one_div]
    apply (eq_div_iff (mul_ne_zero hs0 hz)).mpr
    linear_combination hζ
  rw [← hvale]
  have himg : Real.exp '' Set.Ioi 0 = Set.Ioi 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using Real.exp_lt_exp.mpr ht
    · intro hx
      exact ⟨Real.log x, Real.log_pos hx, Real.exp_log (lt_trans zero_lt_one hx)⟩
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
    measurableSet_Ioi (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [himg] at hcv
  rw [hcv, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  have hAE : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hAE] with t ht
  by_cases ht' : 0 < t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht')]
    have hexp : ((Real.exp t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
    have hcp : ((Real.exp t : ℝ) : ℂ) ^ (-(s + 1)) =
        Complex.exp ((t : ℂ) * (-(s + 1))) := by
      rw [Complex.cpow_def_of_ne_zero hexp, ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
    rw [abs_of_pos (Real.exp_pos t)]
    change Complex.exp (-s * (t : ℂ)) * (mobiusPartial ⌊Real.exp t⌋₊ : ℂ) =
      (Real.exp t : ℂ) * ((mobiusPartial ⌊Real.exp t⌋₊ : ℂ) *
        (Real.exp t : ℂ) ^ (-(s + 1)))
    have hex : Complex.exp ((t : ℂ) + (t : ℂ) * -(s + 1)) =
        Complex.exp (-s * (t : ℂ)) := by congr 1; ring
    rw [hcp, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add, hex, mul_comm]
  · have hlt : t < 0 := lt_of_le_of_ne (le_of_not_gt ht') ht
    rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht'), logPartial_zero hlt, mul_zero]



-- A compactly supported Fourier multiplier gives smoothing at every positive scale.
noncomputable def mollifierBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def band : SchwartzMap ℝ ℂ :=
  (mollifierBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp mollifierBump.contDiff)

noncomputable def kernel : SchwartzMap ℝ ℂ := 𝓕⁻ band

lemma band_zero : band 0 = 1 := by
  change (mollifierBump 0 : ℂ) = _
  rw [mollifierBump.one_of_mem_closedBall (Metric.mem_closedBall_self mollifierBump.rIn_pos.le)]
  norm_num

lemma band_support : ∀ t : ℝ, 1 ≤ |t| → band t = 0 := by
  intro t ht
  change (mollifierBump t : ℂ) = _
  rw [mollifierBump.zero_of_le_dist (by simpa [mollifierBump, Real.dist_eq] using ht)]
  norm_num

lemma kernel_mass : (∫ x, kernel x) = 1 := by
  have hfour : (𝓕 (⇑kernel)) 0 = ∫ x, kernel x := by
    rw [Real.fourier_eq]
    simp
  rw [← hfour, ← SchwartzMap.fourier_coe]
  change (𝓕 (𝓕⁻ band)) 0 = _
  rw [FourierTransform.fourier_fourierInv_eq]
  exact band_zero

noncomputable def phase (x ξ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * ξ : ℝ) * Complex.I * (x : ℂ))

lemma phase_norm (x ξ : ℝ) : ‖phase x ξ‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

lemma phase_add (x y ξ : ℝ) : phase (x + y) ξ = phase x ξ * phase y ξ := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma phase_continuous : Continuous (fun p : ℝ × ℝ => phase p.1 p.2) := by
  unfold phase
  fun_prop

lemma fourierInv_phase (g : ℝ → ℂ) (x : ℝ) :
    (𝓕⁻ g) x = ∫ ξ, phase x ξ * g ξ := by
  rw [Real.fourierInv_eq]
  apply integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  change (↑(Real.fourierChar (inner ℝ ξ x)) : ℂ) * g ξ = _
  rw [Real.fourierChar_apply]
  unfold phase
  congr 2
  simp [RCLike.inner_apply]
  ring

lemma kernel_phase (x : ℝ) :
    kernel x = ∫ ξ, phase x ξ * band ξ := by
  rw [kernel, SchwartzMap.fourierInv_coe, fourierInv_phase]



lemma integral_affine_real (x h : ℝ) (hh : h ≠ 0) (g : ℝ → ℂ) :
    (∫ y : ℝ, g (x + h * y)) = |h|⁻¹ • (∫ y : ℝ, g y) := by
  have hc := integral_image_eq_integral_abs_deriv_smul (s := Set.univ)
    MeasurableSet.univ
    (fun t _ => ((hasDerivAt_const t x).add ((hasDerivAt_id t).const_mul h)).hasDerivWithinAt)
    (show Set.InjOn (fun y : ℝ => x + h * y) Set.univ from
      fun u _ v _ e => mul_left_cancel₀ hh (add_left_cancel e)) g
  have himg : (fun y : ℝ => x + h * y) '' Set.univ = Set.univ := by
    ext z
    constructor
    · simp
    · intro _
      refine ⟨(z - x) / h, Set.mem_univ _, ?_⟩
      field_simp
      ring
  change (∫ y in (fun y : ℝ => x + h * y) '' Set.univ, g y) =
    ∫ y in Set.univ, |0 + h * 1| • g (x + h * y) at hc
  rw [himg] at hc
  simp only [Measure.restrict_univ] at hc
  simp only [zero_add, mul_one, integral_smul] at hc
  rw [hc, smul_smul, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_smul]

noncomputable def damped (f : ℝ → ℂ) (a t : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * (t : ℂ)) * f t

lemma damped_norm (f : ℝ → ℂ) (a t : ℝ) :
    ‖damped f a t‖ = Real.exp (-a * t) * ‖f t‖ := by
  simp [damped, Complex.norm_exp, Complex.mul_re]

lemma damped_integrable {f : ℝ → ℂ} (hf : Measurable f)
    (hf0 : ∀ t < 0, f t = 0) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ t, ‖f t‖ ≤ C * (|t| + 1)) {a : ℝ} (ha : 0 < a) :
    Integrable (damped f a) := by
  let b := a / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hlim : IntegrableOn (fun t : ℝ => Real.exp (-b * t)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hn : -b < 0 := neg_neg_of_pos hb
    exact integrableOn_exp_mul_Ioi hn _
  have hI := hlim.integrable_indicator measurableSet_Ici
  have hm : Measurable (damped f a) := by unfold damped; fun_prop
  apply Integrable.mono' (hI.const_mul (C * (b⁻¹ + 1))) hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [damped_norm]
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ici (0 : ℝ) from ht)]
    have he := Real.add_one_le_exp (b * t)
    have he' : 1 ≤ Real.exp (b * t) := Real.one_le_exp (by positivity)
    have hbe : t ≤ b⁻¹ * Real.exp (b * t) := by
      apply (le_inv_mul_iff₀ hb).mpr
      linarith
    have hh : t + 1 ≤ (b⁻¹ + 1) * Real.exp (b * t) := by
      rw [add_mul, one_mul]
      linarith
    have hg' := (hg t).trans (mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg ht] using hh) hC)
    refine (mul_le_mul_of_nonneg_left hg' (Real.exp_pos _).le).trans (le_of_eq ?_)
    have hex : Real.exp (-a * t) * Real.exp (b * t) = Real.exp (-b * t) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [b]
      ring
    calc
      _ = C * (b⁻¹ + 1) * (Real.exp (-a * t) * Real.exp (b * t)) := by ring
      _ = _ := by rw [hex]
  · rw [hf0 t (lt_of_not_ge ht), norm_zero, mul_zero, Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht), mul_zero]

lemma laplace_scaled {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * logPartial (h * t)) =
      (h⁻¹ : ℝ) • laplaceBoundary (s / (h : ℂ)) := by
  have hsc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hre : 0 < (s / (h : ℂ)).re := by
    rw [Complex.div_ofReal_re]
    positivity
  rw [← laplace_integral hre, show (h⁻¹ : ℝ) = |h|⁻¹ by rw [abs_of_pos hh],
    ← integral_affine_real 0 h hh.ne']
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [zero_add]
  congr 2
  push_cast
  field_simp


noncomputable def frequency (ξ : ℝ) : ℂ :=
  (2 * Real.pi * ξ : ℝ) * Complex.I

noncomputable def laplaceArg (a ξ : ℝ) : ℂ := (a : ℂ) + frequency ξ

lemma laplaceArg_re (a ξ : ℝ) : (laplaceArg a ξ).re = a := by
  simp [laplaceArg, frequency, Complex.mul_re]

lemma laplaceArg_div_re (a ξ h : ℝ) :
    (laplaceArg a ξ / (h : ℂ)).re = a / h := by
  rw [Complex.div_ofReal_re, laplaceArg_re]

lemma continuous_laplaceArg : Continuous (fun p : ℝ × ℝ => laplaceArg p.1 p.2) := by
  unfold laplaceArg frequency
  fun_prop

noncomputable def boundaryBand (h a ξ : ℝ) : ℂ :=
  band ξ * ((h⁻¹ : ℝ) • laplaceBoundary (laplaceArg a ξ / (h : ℂ)))

lemma boundaryBand_continuousAt {h a ξ : ℝ} (hh : 0 < h) (ha : 0 ≤ a) :
    ContinuousAt (fun p : ℝ × ℝ => boundaryBand h p.1 p.2) (a, ξ) := by
  have hre : 0 ≤ (laplaceArg a ξ / (h : ℂ)).re := by
    rw [laplaceArg_div_re]
    positivity
  unfold boundaryBand
  apply (band.continuous.comp continuous_snd).continuousAt.mul
  have harg : ContinuousAt
      (fun p : ℝ × ℝ => laplaceArg p.1 p.2 / (h : ℂ)) (a, ξ) :=
    (continuous_laplaceArg.div_const _).continuousAt
  have hcomp : ContinuousAt (fun p : ℝ × ℝ =>
      laplaceBoundary (laplaceArg p.1 p.2 / (h : ℂ))) (a, ξ) :=
    (laplaceBoundary_continuous hre).tendsto.comp harg.tendsto
  exact hcomp.const_smul (h⁻¹ : ℝ)

lemma damping_phase_formula {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (x : ℝ)
    (hin : Integrable (damped (fun t => logPartial (h * t)) a)) :
    (∫ y, kernel y * damped (fun t => logPartial (h * t)) a (x - y)) =
      (𝓕⁻ (boundaryBand h a)) x := by
  let f := damped (fun t => logPartial (h * t)) a
  have hfI : Integrable f := hin
  have hchange := integral_affine_real x (-1) (by norm_num)
    (fun t => kernel (x - t) * f t)
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, abs_neg, abs_one, inv_one, one_smul,
    sub_sub_cancel] at hchange
  change (∫ y, kernel y * f (x - y)) = _
  rw [hchange, fourierInv_phase]
  have hfm : Measurable f := by
    have hm : Measurable (fun t : ℝ => logPartial (h * t)) := logPartial_measurable.comp (by fun_prop)
    change Measurable (fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ)) * logPartial (h * t))
    fun_prop
  have hI : Integrable (Function.uncurry (fun t ξ => phase (x - t) ξ * (band ξ * f t)))
      (volume.prod volume) := by
    apply Integrable.mono' (hfI.norm.mul_prod band.integrable.norm)
    · apply (show Measurable (fun p : ℝ × ℝ => phase (x - p.1) p.2 * (band p.2 * f p.1)) from
        ((phase_continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).measurable).mul
          ((band.continuous.measurable.comp measurable_snd).mul (hfm.comp measurable_fst))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => by simp [Function.uncurry, phase_norm, mul_comm]
  calc
    (∫ t, kernel (x - t) * f t) = ∫ t, ∫ ξ, phase (x - t) ξ * (band ξ * f t) := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      rw [kernel_phase, ← integral_mul_const]
      apply integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    _ = ∫ ξ, ∫ t, phase (x - t) ξ * (band ξ * f t) := integral_integral_swap hI
    _ = ∫ ξ, phase x ξ * boundaryBand h a ξ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have hfct (t : ℝ) : phase (x - t) ξ * (band ξ * f t) =
          (phase x ξ * band ξ) *
            (Complex.exp (-(laplaceArg a ξ) * (t : ℂ)) * logPartial (h * t)) := by
        unfold f damped phase laplaceArg frequency
        push_cast
        let A : ℂ := 2 * ↑Real.pi * ↑ξ * Complex.I
        have hE : Complex.exp (A * ((x : ℂ) - (t : ℂ))) * Complex.exp (-(a : ℂ) * (t : ℂ)) =
            Complex.exp (A * (x : ℂ)) * Complex.exp (-((a : ℂ) + A) * (t : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        linear_combination (band ξ * logPartial (h * t)) * hE
      have hre : 0 < (laplaceArg a ξ).re := by rwa [laplaceArg_re]
      simp only [hfct, integral_const_mul, laplace_scaled hh hre]
      unfold boundaryBand
      ring

set_option maxHeartbeats 1200000 in
lemma logPartial_smoothing {h : ℝ} (hh : 0 < h) :
    Tendsto (fun x => ∫ y, kernel y * logPartial (h * (x - y))) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha1 (n : ℕ) : a n ≤ 1 := by
    have hn : (0 : ℝ) ≤ n := by positivity
    simpa [a, one_div] using one_div_le_one_div_of_le zero_lt_one (show (1 : ℝ) ≤ n + 1 by linarith)
  have halim : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let f : ℝ → ℂ := fun t => logPartial (h * t)
  have hf : Measurable f := logPartial_measurable.comp (by fun_prop)
  have hfMeas (r : ℝ) : Measurable (damped f r) := by unfold damped; fun_prop
  have hf0 : ∀ t < 0, f t = 0 := fun t ht => logPartial_zero (mul_neg_of_pos_of_neg hh ht)
  have hfG (t : ℝ) : ‖f t‖ ≤ (h + 2) * (|t| + 1) := by
    have hg := logPartial_growth (h * t)
    rw [abs_mul, abs_of_pos hh] at hg
    dsimp [f]
    nlinarith [abs_nonneg t]
  have hID (n : ℕ) : Integrable (damped f (a n)) :=
    damped_integrable hf hf0 (by positivity) hfG (ha n)
  have hmass (x : ℝ) :
      (∫ y, kernel y * f (x - y)) = (𝓕⁻ (boundaryBand h 0)) x := by
    have hml : Tendsto (fun n => ∫ y, kernel y * damped f (a n) (x - y)) atTop
        (𝓝 (∫ y, kernel y * f (x - y))) := by
      apply tendsto_integral_filter_of_dominated_convergence
        (fun y : ℝ => (h + 2) * (|x| + 1) * ‖kernel y‖ + (h + 2) * (|y| * ‖kernel y‖))
      · exact Filter.Eventually.of_forall fun n => (kernel.continuous.measurable.mul
          ((hfMeas (a n)).comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro n
        apply Filter.Eventually.of_forall
        intro y
        rw [norm_mul, damped_norm]
        have hg := hfG (x - y)
        by_cases hy : 0 ≤ x - y
        · have hb : Real.exp (-(a n) * (x - y)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [ha n]) hy)
          have hax : |x - y| ≤ |x| + |y| := abs_sub_le x 0 y |>.trans_eq (by simp)
          have hc := mul_le_mul_of_nonneg_left hax (show 0 ≤ h + 2 by positivity)
          have hm := mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hg) (norm_nonneg (kernel y))
          nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (kernel y))]
        · rw [hf0 _ (lt_of_not_ge hy), norm_zero, mul_zero, mul_zero]
          positivity
      · exact (kernel.integrable.norm.const_mul _).add
          ((by simpa [Real.norm_eq_abs] using kernel.integrable_pow_mul volume 1 :
            Integrable (fun y : ℝ => |y| * ‖kernel y‖)).const_mul _)
      · apply Filter.Eventually.of_forall
        intro y
        have hcont : Continuous fun r : ℝ => kernel y * damped f r (x - y) := by
          unfold damped
          fun_prop
        simpa [damped, Function.comp_def] using hcont.continuousAt.tendsto.comp halim
    have hmr : Tendsto (fun n => (𝓕⁻ (boundaryBand h (a n))) x) atTop
        (𝓝 ((𝓕⁻ (boundaryBand h 0)) x)) := by
      simp only [fourierInv_phase]
      let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc (-1) 1
      have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
      have hcont : ContinuousOn (fun p : ℝ × ℝ => ‖boundaryBand h p.1 p.2‖) S := by
        rintro ⟨r, ξ⟩ hp
        exact (boundaryBand_continuousAt hh hp.1.1).norm.continuousWithinAt
      obtain ⟨p, hp, hmax⟩ := hS.exists_isMaxOn (show S.Nonempty from ⟨(0, 0), by simp [S]⟩) hcont
      let C := ‖boundaryBand h p.1 p.2‖
      apply tendsto_integral_filter_of_dominated_convergence
        ((Set.Icc (-1 : ℝ) 1).indicator (fun _ => C))
      · apply Filter.Eventually.of_forall
        intro n
        apply Continuous.aestronglyMeasurable
        apply (phase_continuous.comp (continuous_const.prodMk continuous_id)).mul
        apply continuous_iff_continuousAt.mpr
        intro ξ
        exact (boundaryBand_continuousAt hh (ha n).le).comp (continuous_const.prodMk continuous_id).continuousAt
      · apply Filter.Eventually.of_forall
        intro n
        apply Filter.Eventually.of_forall
        intro ξ
        rw [norm_mul, phase_norm, one_mul]
        by_cases hξ : ξ ∈ Set.Icc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hξ]
          exact hmax (show (a n, ξ) ∈ S from ⟨⟨(ha n).le, ha1 n⟩, hξ⟩)
        · rw [Set.indicator_of_notMem hξ]
          have hb : 1 ≤ |ξ| := by
            simp only [Set.mem_Icc, not_and_or] at hξ
            rcases hξ with hξ | hξ <;> linarith [le_abs_self ξ, neg_le_abs ξ]
          simp [boundaryBand, band_support ξ hb]
      · rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (by simp)
      · apply Filter.Eventually.of_forall
        intro ξ
        have hpair : Tendsto (fun n : ℕ => (a n, ξ)) atTop (𝓝 ((0 : ℝ), ξ)) :=
          halim.prodMk_nhds tendsto_const_nhds
        have hbc : Tendsto (fun p : ℝ × ℝ => boundaryBand h p.1 p.2)
            (𝓝 ((0 : ℝ), ξ)) (𝓝 (boundaryBand h 0 ξ)) :=
          (boundaryBand_continuousAt (a := 0) (ξ := ξ) hh (le_refl 0)).tendsto
        have hbb := @Filter.Tendsto.comp ℕ (ℝ × ℝ) ℂ (fun n => (a n, ξ))
          (fun p => boundaryBand h p.1 p.2) atTop (𝓝 ((0 : ℝ), ξ))
          (𝓝 (boundaryBand h 0 ξ)) hbc hpair
        exact (tendsto_const_nhds (x := phase x ξ)).mul hbb
    exact tendsto_nhds_unique hml (hmr.congr (fun n => (damping_phase_formula hh (ha n) x (hID n)).symm))
  have hfourier (x : ℝ) : (𝓕⁻ (boundaryBand h 0)) x =
      (𝓕 (boundaryBand h 0)) (-x) := by
    rw [Real.fourierInv_eq, Real.fourier_eq]
    simp
  have ht := (Real.zero_at_infty_fourier (boundaryBand h 0)).comp
    (tendsto_neg_atTop_atBot.mono_right (atBot_le_cocompact : (atBot : Filter ℝ) ≤ cocompact ℝ))
  exact ht.congr (fun x => ((hmass x).trans (hfourier x)).symm)


lemma logPartial_increment_global (t u : ℝ) :
    ‖logPartial t - logPartial u‖ ≤ |t - u| + 2 := by
  wlog htu : u ≤ t generalizing t u
  · rw [norm_sub_rev, abs_sub_comm]
    exact this u t (le_of_not_ge htu)
  rw [abs_of_nonneg (sub_nonneg.mpr htu)]
  by_cases hu : 0 ≤ u
  · have h := logPartial_increment htu hu
    have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  by_cases ht : 0 ≤ t
  · rw [logPartial_zero (lt_of_not_ge hu), sub_zero]
    have h := logPartial_growth t
    rw [abs_of_nonneg ht] at h
    linarith
  · rw [logPartial_zero (lt_of_not_ge hu), logPartial_zero (lt_of_not_ge ht), sub_self, norm_zero]
    linarith

lemma mobiusPartial_of_logPartial
    (hf : Tendsto logPartial atTop (𝓝 0)) :
    Tendsto mobiusPartial atTop (𝓝 0) := by
  have ht := hf.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht' : Tendsto (fun n => (mobiusPartial n : ℂ)) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    simp [Function.comp_def, logPartial, Real.exp_log hn']
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
    Complex.continuous_re.continuousAt.tendsto.comp ht'

set_option maxHeartbeats 800000 in
lemma logPartial_of_smoothing (K : ℝ → ℂ) (hK : Integrable K)
    (hK1 : Integrable (fun y : ℝ => |y| * ‖K y‖)) (hMass : (∫ y, K y) = 1)
    (hSmooth : ∀ h : ℝ, 0 < h →
      Tendsto (fun x => ∫ y, K y * logPartial (h * (x - y))) atTop (𝓝 0)) :
    Tendsto logPartial atTop (𝓝 0) := by
  let M := ∫ y : ℝ, |y| * ‖K y‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let h := ε / (4 * (M + 1))
  have hh : 0 < h := by dsimp [h]; positivity
  have hsmall : h * M < ε / 2 := by
    dsimp [h]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le hM]
  let error : ℝ → ℝ → ℝ := fun x y =>
    ‖K y‖ * max (‖logPartial (h * x) - logPartial (h * (x - y))‖ - h * |y|) 0
  have hmeas (x : ℝ) : AEStronglyMeasurable (error x) := by
    have hfx : Measurable (fun y : ℝ => logPartial (h * (x - y))) :=
      logPartial_measurable.comp (by fun_prop)
    have hm : Measurable (fun y : ℝ =>
        max (‖logPartial (h * x) - logPartial (h * (x - y))‖ - h * |y|) 0) :=
      (((measurable_const.sub hfx).norm).sub
        (measurable_const.mul measurable_abs)).max measurable_const
    exact hK.aestronglyMeasurable.norm.mul hm.aestronglyMeasurable
  have hErr (x y : ℝ) : ‖error x y‖ ≤ 2 * ‖K y‖ := by
    have hg := logPartial_increment_global (h * x) (h * (x - y))
    rw [show h * x - h * (x - y) = h * y by ring, abs_mul, abs_of_pos hh] at hg
    unfold error
    rw [Real.norm_of_nonneg (by positivity), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by norm_num)) (norm_nonneg _)
  have he (y : ℝ) : Tendsto (fun x => error x y) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun x => ‖K y‖ * Real.exp (-(h * (x - max y 0))))
    · have htop : Tendsto (fun x : ℝ => h * (x - max y 0)) atTop atTop := by
        exact (tendsto_atTop_add_const_right atTop (-(max y 0)) tendsto_id).const_mul_atTop hh
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := ‖K y‖)).mul
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop))
    · exact Filter.Eventually.of_forall fun _ => by dsimp [error]; positivity
    · filter_upwards [eventually_ge_atTop (max y 0)] with x hx
      have hx0 : 0 ≤ x := (le_max_right y 0).trans hx
      have hxy : 0 ≤ x - y := sub_nonneg.mpr ((le_max_left y 0).trans hx)
      have hd : ‖logPartial (h * x) - logPartial (h * (x - y))‖ ≤
          h * |y| + Real.exp (-(h * (x - max y 0))) := by
        by_cases hy : 0 ≤ y
        · rw [max_eq_left hy, abs_of_nonneg hy]
          have hi := logPartial_increment
            (mul_le_mul_of_nonneg_left (by linarith : x - y ≤ x) hh.le) (mul_nonneg hh.le hxy)
          linarith
        · rw [max_eq_right (le_of_not_ge hy), sub_zero, abs_of_neg (lt_of_not_ge hy), norm_sub_rev]
          have hi := logPartial_increment
            (mul_le_mul_of_nonneg_left (by linarith : x ≤ x - y) hh.le) (mul_nonneg hh.le hx0)
          linarith
      unfold error
      exact mul_le_mul_of_nonneg_left (max_le (by linarith) (Real.exp_pos _).le) (norm_nonneg _)
  have hErrI (x : ℝ) : Integrable (error x) :=
    Integrable.mono' (hK.norm.const_mul 2) (hmeas x)
      (Filter.Eventually.of_forall (hErr x))
  have hi := tendsto_integral_filter_of_dominated_convergence (fun y => 2 * ‖K y‖)
    (Filter.Eventually.of_forall hmeas)
    (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall (hErr x))
    (hK.norm.const_mul 2) (Filter.Eventually.of_forall he)
  simp only [integral_zero] at hi
  have htot := (hSmooth h hh).norm.add hi
  simp only [norm_zero, zero_add] at htot
  have hevent := htot.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity)
  have hdist : ∀ x, ‖logPartial (h * x)‖ ≤
      ‖∫ y, K y * logPartial (h * (x - y))‖ + h * M + ∫ y, error x y := by
    intro x
    let d : ℝ → ℂ := fun y => K y * (logPartial (h * x) - logPartial (h * (x - y)))
    have hd (y : ℝ) : ‖d y‖ ≤ h * (|y| * ‖K y‖) + error x y := by
      rw [show ‖d y‖ = ‖K y‖ *
        ‖logPartial (h * x) - logPartial (h * (x - y))‖ from norm_mul _ _]
      unfold error
      have hmax := le_max_left
        (‖logPartial (h * x) - logPartial (h * (x - y))‖ - h * |y|) 0
      nlinarith [mul_le_mul_of_nonneg_left hmax (norm_nonneg (K y))]
    have hDom := (hK1.const_mul h).add (hErrI x)
    have hfx : Measurable (fun y : ℝ => logPartial (h * (x - y))) :=
      logPartial_measurable.comp (by fun_prop)
    have hdI : Integrable d :=
      Integrable.mono' hDom (hK.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.sub hfx.aestronglyMeasurable)) (Filter.Eventually.of_forall hd)
    have hKI := hK.mul_const (logPartial (h * x))
    have hgI : Integrable (fun y => K y * logPartial (h * (x - y))) := by
      convert hKI.sub hdI using 1
      ext y
      dsimp [d]
      ring
    have hsplit : (∫ y, d y) = logPartial (h * x) -
        ∫ y, K y * logPartial (h * (x - y)) := by
      calc
        (∫ y, d y) = (∫ y, K y * logPartial (h * x)) -
            ∫ y, K y * logPartial (h * (x - y)) := by
          rw [← integral_sub hKI hgI]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_sub ..)
        _ = _ := by rw [integral_mul_const, hMass, one_mul]
    have hbound := (norm_integral_le_integral_norm d).trans
      (integral_mono hdI.norm hDom hd)
    change ‖∫ y, d y‖ ≤ ∫ y : ℝ, h * (|y| * ‖K y‖) + error x y at hbound
    rw [integral_add (hK1.const_mul h) (hErrI x), integral_const_mul, hsplit] at hbound
    have htriangle := norm_add_le (logPartial (h * x) -
      ∫ y, K y * logPartial (h * (x - y))) (∫ y, K y * logPartial (h * (x - y)))
    rw [sub_add_cancel] at htriangle
    dsimp [M]
    linarith
  have hev : ∀ᶠ x in atTop, dist (logPartial (h * x)) 0 < ε := by
    filter_upwards [hevent] with x hx
    rw [dist_zero_right]
    linarith [hdist x]
  have htop : Tendsto (fun x : ℝ => x / h) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have hs : ∀ x : ℝ, h * (x / h) = x := by intro x; field_simp
  simpa only [hs] using htop.eventually hev


lemma mobiusPartial_limit : Tendsto mobiusPartial atTop (𝓝 0) := by
  apply mobiusPartial_of_logPartial
  refine logPartial_of_smoothing kernel kernel.integrable ?_ kernel_mass (fun _ hh => logPartial_smoothing hh)
  simpa only [Real.norm_eq_abs, pow_one] using kernel.integrable_pow_mul volume 1

end OMA.P_mo_50327

open OMA.P_mo_50327 in
theorem OMA.solution : type_of% @OMA.S_mo_50327.main := by
  have hm := mobiusPartial_limit
  refine ⟨?_, ?_⟩
  · intro z hz
    have hc := corrected_limit (input_good z hz)
    exact ⟨hc, gamma_limit_of_mobius z hc hm⟩
  · intro x hx hx0
    have hc := corrected_limit (real_good hx)
    exact ⟨mobius_limit_of_gamma x hx0 hc, gamma_limit_of_mobius (x : ℂ) hc⟩
