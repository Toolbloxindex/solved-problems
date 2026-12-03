import OMAStatements.S_mo_229789

open MeasureTheory
open scoped ENNReal FourierTransform
open OMA.S_mo_229789

def moSymbol (m : ℝ → ℂ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) m ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedDeriv n m x‖ ≤ C

theorem moSymbol.growth {m : ℝ → ℂ} (h : moSymbol m) :
    Function.HasTemperateGrowth m := by
  refine ⟨h.1, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.2 n
  exact ⟨0, C, by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, pow_zero, mul_one]⟩

theorem moSymbol.derivative {m : ℝ → ℂ} (h : moSymbol m) : moSymbol (deriv m) := by
  constructor
  · exact (contDiff_infty_iff_deriv.1 h.1).2
  · intro n
    rw [← iteratedDeriv_succ']
    exact h.2 (n + 1)

theorem moSymbol.bounded {m : ℝ → ℂ} (h : moSymbol m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖m x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.2 0
  simp only [iteratedDeriv_zero] at hC
  exact ⟨C, (norm_nonneg (m 0)).trans (hC 0), hC⟩

theorem mo_strip_symbol {m : ℂ → ℂ} {r C : ℝ} (hr : 0 < r)
    (han : AnalyticOnNhd ℂ m (strip r)) (hb : ∀ z ∈ strip r, ‖m z‖ ≤ C) :
    moSymbol (fun x : ℝ => m x) := by
  have real_mem (x : ℝ) : (x : ℂ) ∈ strip r := by
    change ((x : ℂ).im ∈ Set.Icc (-r) r)
    simp only [Complex.ofReal_im, Set.mem_Icc]
    exact ⟨by linarith, hr.le⟩
  have ha (n : ℕ) (x : ℝ) : AnalyticAt ℂ (iteratedDeriv n m) (x : ℂ) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using han _ (real_mem x)
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  have hd (n : ℕ) : iteratedDeriv n (fun x : ℝ => m x) =
      fun x : ℝ => iteratedDeriv n m (x : ℂ) := by
    induction n with
    | zero => simp only [iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      funext x
      exact ((ha n x).differentiableAt.hasDerivAt.comp_ofReal).deriv
  constructor
  · apply contDiff_of_differentiable_iteratedDeriv
    intro n hn x
    rw [hd]
    exact ((ha n x).differentiableAt.hasDerivAt.comp_ofReal).differentiableAt
  · intro n
    refine ⟨(n.factorial : ℝ) * C / r ^ n, fun x => ?_⟩
    rw [hd]
    have hball : Metric.closedBall (x : ℂ) r ⊆ strip r := by
      intro z hz
      have hz' : |z.im| ≤ r := by
        have h := (Complex.abs_im_le_norm (z - (x : ℂ))).trans
          (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz)
        simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h
      exact abs_le.mp hz'
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr ?_ ?_
    · apply DifferentiableOn.diffContOnCl
      intro z hz
      apply (han z (hball ?_)).differentiableAt.differentiableWithinAt
      exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hz
    · exact fun z hz => hb z (hball (Metric.sphere_subset_closedBall hz))

abbrev MoSchwartz := SchwartzMap ℝ ℂ

noncomputable abbrev moU (f : MoSchwartz) : UnweightedL2 := f.toLp 2 volume

noncomputable abbrev moF (m : ℝ → ℂ) := SchwartzMap.fourierMultiplierCLM ℂ m

noncomputable abbrev moMul (m : ℝ → ℂ) := SchwartzMap.smulLeftCLM ℂ m

theorem moMul_eval {m : ℝ → ℂ} (hm : Function.HasTemperateGrowth m)
    (f : MoSchwartz) (x : ℝ) : moMul m f x = m x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply hm f x

theorem moF_fourier (m : ℝ → ℂ) (f : MoSchwartz) :
    𝓕 (moF m f) = moMul m (𝓕 f) := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq]

theorem mo_of_pointwise (f g : MoSchwartz) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C * ‖g x‖) : ‖moU f‖ ≤ C * ‖moU g‖ := by
  have h' : ∀ᵐ x ∂(volume : Measure ℝ), ‖moU f x‖ ≤ ‖((C : ℂ) • moU g) x‖ := by
    filter_upwards [SchwartzMap.coeFn_toLp f 2 volume, SchwartzMap.coeFn_toLp g 2 volume,
      Lp.coeFn_smul (C : ℂ) (moU g)] with x hf hg hs
    rw [hf, hs, Pi.smul_apply, hg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
    exact h x
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] using
    (Lp.norm_le_norm_of_ae_le h')

theorem moF_bound {m : ℝ → ℂ} (hm : Function.HasTemperateGrowth m)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖m x‖ ≤ C) (f : MoSchwartz) :
    ‖moU (moF m f)‖ ≤ C * ‖moU f‖ := by
  rw [← Lp.norm_fourier_eq (moU (moF m f)), ← Lp.norm_fourier_eq (moU f)]
  simp only [SchwartzMap.toLp_fourier_eq, moF_fourier]
  apply mo_of_pointwise _ _ hC
  intro x
  rw [moMul_eval hm, norm_mul]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

noncomputable def moBase (x : ℝ) : ℝ := 1 + x ^ 2

noncomputable def moWeight (a b x : ℝ) : ℝ :=
  (moBase x) ^ (if x < 0 then a else b)

theorem moBase_one (x : ℝ) : 1 ≤ moBase x := by
  dsimp [moBase]
  linarith [sq_nonneg x]

theorem moBase_pos (x : ℝ) : 0 < moBase x :=
  lt_of_lt_of_le zero_lt_one (moBase_one x)

theorem moBase_diff (x y : ℝ) : moBase y ≤ 2 * moBase x * moBase (y - x) := by
  unfold moBase
  nlinarith [sq_nonneg (2 * x - y), mul_nonneg (sq_nonneg x) (sq_nonneg (y - x))]

theorem moBase_neg (x : ℝ) : moBase (-x) = moBase x := by
  unfold moBase
  ring

theorem moWeight_pos (a b x : ℝ) : 0 < moWeight a b x :=
  Real.rpow_pos_of_pos (moBase_pos x) _

theorem moWeight_moderate (a b : ℝ) (K : ℕ)
    (ha : |a| ≤ K) (hb : |b| ≤ K) (x y : ℝ) :
    moWeight a b y ≤ (2 : ℝ) ^ K * moWeight a b x * moBase (x - y) ^ (2 * K) := by
  have B : 1 ≤ moBase (x - y) := moBase_one _
  have B' : 0 < moBase (x - y) := moBase_pos _
  have hk : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hd : moBase (y - x) = moBase (x - y) := by
    rw [← moBase_neg (x-y)]
    congr 1
    ring
  have same (g : ℝ) (hg : |g| ≤ K) :
      moBase y ^ g ≤ (2 : ℝ) ^ K * moBase x ^ g * moBase (x - y) ^ (2 * K) := by
    have help (u v t : ℝ) (ht : 0 ≤ t) (hK : t ≤ K)
        (huv : moBase u ≤ 2 * moBase v * moBase (x - y)) :
        moBase u ^ t ≤ ((2 : ℝ) ^ K * moBase (x - y) ^ (2 * K)) * moBase v ^ t := by
      calc
        moBase u ^ t ≤ (2 * moBase v * moBase (x - y)) ^ t :=
          Real.rpow_le_rpow (le_of_lt (moBase_pos u)) huv ht
        _ = (2 : ℝ) ^ t * moBase v ^ t * moBase (x - y) ^ t := by
          rw [Real.mul_rpow (mul_nonneg (by norm_num) (le_of_lt (moBase_pos v))) (le_of_lt B'),
            Real.mul_rpow (by norm_num) (le_of_lt (moBase_pos v))]
        _ = ((2 : ℝ) ^ t * moBase (x - y) ^ t) * moBase v ^ t := by ring
        _ ≤ ((2 : ℝ) ^ K * moBase (x - y) ^ (2 * K)) * moBase v ^ t := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (moBase_pos v).le _)
          apply mul_le_mul _ _ (Real.rpow_nonneg B'.le _) (by positivity)
          · rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hK
          · rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le B
            push_cast
            linarith
    rcases le_total 0 g with hp | hn
    · convert help y x g hp ((le_abs_self g).trans hg) (hd ▸ moBase_diff x y) using 1
      ring
    · have h := help x y (-g) (neg_nonneg.mpr hn) ((neg_le_abs g).trans hg) (moBase_diff y x)
      rw [Real.rpow_neg (le_of_lt (moBase_pos x)),
        Real.rpow_neg (le_of_lt (moBase_pos y)), ← div_eq_mul_inv] at h
      have hxp := Real.rpow_pos_of_pos (moBase_pos x) g
      have hyp := Real.rpow_pos_of_pos (moBase_pos y) g
      have h' := (le_div_iff₀ hyp).mp h
      have h'' : moBase y ^ g / moBase x ^ g ≤
          (2 : ℝ) ^ K * moBase (x - y) ^ (2 * K) := by
        simpa only [div_eq_mul_inv, mul_comm] using h'
      simpa only [mul_assoc, mul_comm, mul_left_comm] using (div_le_iff₀ hxp).mp h''
  have opposite (g h : ℝ) (hg : |g| ≤ K) (hh : |h| ≤ K)
      (hx : moBase x ≤ moBase (x-y)) (hy : moBase y ≤ moBase (x-y)) :
      moBase y ^ h ≤ (2 : ℝ) ^ K * moBase x ^ g * moBase (x - y) ^ (2 * K) := by
    have aux (z t : ℝ) (hz : moBase z ≤ moBase (x-y)) (ht : |t| ≤ K) :
        moBase z ^ t ≤ moBase (x-y) ^ K := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (moBase_one z) ((le_abs_self t).trans ht)).trans
        (Real.rpow_le_rpow (le_of_lt (moBase_pos z)) hz hk)
    have h₁ := aux y h hy hh
    have h₂ := aux x (-g) hx (by rwa [abs_neg])
    have h₃ : moBase y ^ h * moBase x ^ (-g) ≤ moBase (x - y) ^ (2 * K) := by
      rw [Nat.mul_comm, pow_mul, pow_two]
      exact mul_le_mul h₁ h₂ (le_of_lt (Real.rpow_pos_of_pos (moBase_pos x) _)) (by positivity)
    have h₄ : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    have hxp := Real.rpow_pos_of_pos (moBase_pos x) g
    rw [Real.rpow_neg (le_of_lt (moBase_pos x)), ← div_eq_mul_inv, div_le_iff₀ hxp] at h₃
    calc
      _ ≤ moBase (x - y) ^ (2 * K) * moBase x ^ g := h₃
      _ ≤ (2 : ℝ) ^ K * moBase x ^ g * moBase (x - y) ^ (2 * K) := by
        calc
          _ ≤ 2 ^ K * (moBase (x - y) ^ (2 * K) * moBase x ^ g) :=
            le_mul_of_one_le_left (by positivity) h₄
          _ = _ := by ring
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp only [moWeight, hx, hy, if_true, if_false]
  · exact same a ha
  · apply opposite a b ha hb <;> unfold moBase <;>
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx.le (le_of_not_gt hy), sq_nonneg x, sq_nonneg y]
  · apply opposite b a hb ha <;> unfold moBase <;>
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hx) hy.le, sq_nonneg x, sq_nonneg y]
  · exact same b hb

theorem moCoord_growth (c : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ) - (c : ℂ)) := by
  exact Complex.ofRealCLM.hasTemperateGrowth.sub (Function.HasTemperateGrowth.const (c : ℂ))

noncomputable abbrev moX (c : ℝ) : MoSchwartz →L[ℂ] MoSchwartz :=
  moMul (fun x => (x : ℂ) - (c : ℂ))

noncomputable def moA : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)

theorem moA_ne : moA ≠ 0 := by
  unfold moA
  exact neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)

theorem moFourier_X (c : ℝ) (f : MoSchwartz) (x : ℝ) :
    (𝓕 (moX c f)) x = moA⁻¹ * deriv (⇑(𝓕 f : MoSchwartz)) x - (c : ℂ) * (𝓕 f) x := by
  have h0 : moX c f = moX 0 f - (c : ℂ) • f := by
    ext y
    rw [SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul]
    rw [moX, moMul_eval (moCoord_growth c)]
    change _ = moX 0 f y - _
    rw [moX, moMul_eval (moCoord_growth 0), Complex.ofReal_zero, sub_zero]
    ring
  have h1 : (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => inner ℝ y (1 : ℝ))) f =
      moX 0 f := by
    have hId : Function.HasTemperateGrowth (fun y : ℝ => y) :=
      (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
    have he : (fun y : ℝ => inner ℝ y (1 : ℝ)) = fun y : ℝ => y := by
      funext y
      simp [Real.inner_apply]
    rw [he, ← SchwartzMap.smulLeftCLM_ofReal ℂ hId]
    simp [moX]
  have h2 := SchwartzMap.lineDerivOp_fourier_eq f (1 : ℝ)
  rw [h1] at h2
  have h3 := congrArg (fun g : MoSchwartz => g x) h2
  rw [SchwartzMap.lineDerivOp_apply] at h3
  rw [((𝓕 f : MoSchwartz).differentiable x).hasFDerivAt.hasLineDerivAt (1 : ℝ) |>.lineDeriv] at h3
  rw [fderiv_apply_one_eq_deriv, FourierSMul.fourier_smul,
    SchwartzMap.smul_apply, smul_eq_mul] at h3
  change deriv (⇑(𝓕 f : MoSchwartz)) x = moA * (𝓕 (moX 0 f)) x at h3
  let F : MoSchwartz ≃L[ℂ] MoSchwartz := FourierTransform.fourierCLE ℂ MoSchwartz
  change F (moX c f) x = _
  rw [h0, map_sub, map_smul, SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul]
  change (𝓕 (moX 0 f) : MoSchwartz) x - (c : ℂ) * (𝓕 f : MoSchwartz) x = _
  rw [h3, ← mul_assoc, inv_mul_cancel₀ moA_ne, one_mul]

theorem moComm (m : ℝ → ℂ) (hm : moSymbol m) (c : ℝ) (f : MoSchwartz) :
    moX c (moF m f) = moF m (moX c f) + moA⁻¹ • moF (deriv m) f := by
  apply (SchwartzMap.fourierTransformCLE ℂ MoSchwartz).injective
  change (𝓕 (moX c (moF m f)) : MoSchwartz) = 𝓕 (moF m (moX c f) + moA⁻¹ • moF (deriv m) f)
  ext x
  rw [moFourier_X, FourierAdd.fourier_add, FourierSMul.fourier_smul, SchwartzMap.add_apply, SchwartzMap.smul_apply,
    smul_eq_mul, moF_fourier, moF_fourier, moF_fourier,
    moMul_eval hm.growth, moMul_eval hm.growth, moMul_eval hm.derivative.growth, moFourier_X]
  have h : (⇑(moMul m (𝓕 f))) = fun x => m x * (𝓕 f) x :=
    funext (moMul_eval hm.growth _)
  rw [h]
  change moA⁻¹ * deriv (m * ⇑(𝓕 f : MoSchwartz)) x - _ = _
  rw [deriv_mul ((hm.1.differentiable (by simp)) x) (((𝓕 f : MoSchwartz).differentiable) x)]
  ring

noncomputable def moXP (c : ℝ) : ℕ → MoSchwartz →L[ℂ] MoSchwartz
  | 0 => ContinuousLinearMap.id ℂ MoSchwartz
  | n + 1 => (moX c).comp (moXP c n)

theorem moXP_eval (c : ℝ) (n : ℕ) (f : MoSchwartz) (x : ℝ) :
    moXP c n f x = ((x : ℂ) - (c : ℂ)) ^ n * f x := by
  induction n with
  | zero => simp [moXP]
  | succ n ih =>
    simp only [moXP, ContinuousLinearMap.comp_apply, moX, moMul_eval (moCoord_growth _),
      ih, pow_succ']
    ring

theorem moXP_succ_right (c : ℝ) (n : ℕ) (f : MoSchwartz) :
    moXP c (n + 1) f = moXP c n (moX c f) := by
  ext x
  simp only [moXP_eval, moX, moMul_eval (moCoord_growth _), pow_succ]
  ring

theorem moMoment (n : ℕ) (m : ℝ → ℂ) (hm : moSymbol m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c f g, (∀ k ≤ n, ‖moU (moXP c k f)‖ ≤ ‖moU g‖) →
      ‖moU (moXP c n (moF m f))‖ ≤ C * ‖moU g‖ := by
  induction n generalizing m with
  | zero =>
    obtain ⟨C, hC, hCB⟩ := hm.bounded
    refine ⟨C, hC, fun c f g h => ?_⟩
    simp only [moXP, ContinuousLinearMap.id_apply] at h ⊢
    exact (moF_bound hm.growth hC hCB f).trans
      (mul_le_mul_of_nonneg_left (h 0 le_rfl) hC)
  | succ n ih =>
    obtain ⟨C, hC, hB⟩ := ih m hm
    obtain ⟨D, hD, hE⟩ := ih (deriv m) hm.derivative
    refine ⟨C + ‖moA⁻¹‖ * D, by positivity, fun c f g hg => ?_⟩
    rw [moXP_succ_right, moComm m hm, map_add, map_smul]
    change ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume
      (moXP c n (moF m (moX c f)) + moA⁻¹ • moXP c n (moF (deriv m) f))‖ ≤ _
    rw [map_add, map_smul, add_mul, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add (hB c (moX c f) g ?_) ?_)
    · intro k hk
      rw [← moXP_succ_right]
      exact hg _ (Nat.succ_le_succ hk)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hE c f g (fun k hk => hg k (by omega))) (norm_nonneg _)

noncomputable def moP (c : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  (1 + ((x : ℂ) - (c : ℂ)) ^ 2) ^ N

theorem moP_real (c : ℝ) (N : ℕ) (x : ℝ) :
    moP c N x = (↑(moBase (x-c) ^ N) : ℂ) := by
  simp only [moP, moBase, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_sub]

theorem moP_growth (c : ℝ) (N : ℕ) : Function.HasTemperateGrowth (moP c N) :=
  ((Function.HasTemperateGrowth.const (1 : ℂ)).add ((moCoord_growth c).pow 2)).pow N

theorem moQ_growth (c : ℝ) (N : ℕ) :
    Function.HasTemperateGrowth (fun x => (moP c N x)⁻¹) := by
  let p : ℂ → ℂ := fun z => 1 + (z - (c : ℂ)) ^ 2
  have hp (z : ℂ) (hz : z ∈ strip (1/2)) : (1/2 : ℝ) ≤ ‖p z‖ := by
    have hzi : |z.im| ≤ (1/2 : ℝ) := abs_le.mpr hz
    have hi : z.im ^ 2 ≤ (1/2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg z.im) hzi 2)
    have hpre : (1/2 : ℝ) ≤ (p z).re := by
      simp only [p, Complex.add_re, Complex.one_re, pow_two, Complex.mul_re,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      nlinarith [sq_nonneg (z.re - c)]
    exact hpre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hp0 (z : ℂ) (hz : z ∈ strip (1/2)) : p z ≠ 0 := by
    intro he
    have := hp z hz
    rw [he, norm_zero] at this
    norm_num at this
  have hpa (z : ℂ) : AnalyticAt ℂ p z := by
    dsimp [p]
    fun_prop
  have hs : moSymbol (fun x : ℝ => ((p x) ^ N)⁻¹) := by
    apply mo_strip_symbol (m := fun z => ((p z) ^ N)⁻¹) (r := 1/2) (C := 2 ^ N) (by norm_num)
    · exact fun z hz => ((hpa z).pow N).inv (pow_ne_zero _ (hp0 z hz))
    · intro z hz
      rw [norm_inv, norm_pow, ← inv_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hp0 z hz))]
      linarith [hp z hz]
  exact hs.growth

noncomputable abbrev moPos (c : ℝ) (N : ℕ) := moMul (moP c N)
noncomputable abbrev moNeg (c : ℝ) (N : ℕ) := moMul (fun x => (moP c N x)⁻¹)

theorem moPos_eval (c : ℝ) (N : ℕ) (f : MoSchwartz) (x : ℝ) :
    moPos c N f x = (↑(moBase (x-c) ^ N) : ℂ) * f x := by
  rw [moPos, moMul_eval (moP_growth c N), moP_real]

theorem moNeg_eval (c : ℝ) (N : ℕ) (f : MoSchwartz) (x : ℝ) :
    moNeg c N f x = (↑((moBase (x-c) ^ N)⁻¹) : ℂ) * f x := by
  rw [moNeg, moMul_eval (moQ_growth c N), moP_real, Complex.ofReal_inv]

theorem moPosNeg (c : ℝ) (N : ℕ) (f : MoSchwartz) : moPos c N (moNeg c N f) = f := by
  ext x
  rw [moPos_eval, moNeg_eval, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast (pow_pos (moBase_pos (x - c)) N).ne'

theorem moXP_le (c : ℝ) (N k : ℕ) (hk : k ≤ 2*N) (f : MoSchwartz) :
    ‖moU (moXP c k f)‖ ≤ ‖moU (moPos c N f)‖ := by
  refine (mo_of_pointwise _ _ (C := 1) zero_le_one ?_).trans_eq (one_mul _)
  · intro x
    rw [one_mul, moXP_eval, moPos_eval, norm_mul, norm_mul, norm_pow,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (pow_pos (moBase_pos (x-c)) N)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases h : |x - c| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (one_le_pow₀ (moBase_one _))
    · calc
        _ ≤ |x-c| ^ (2*N) := pow_le_pow_right₀ (le_of_not_ge h) hk
        _ = ((x-c)^2)^N := by rw [pow_mul, sq_abs]
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (by unfold moBase; linarith) _

theorem moPos_sum (c : ℝ) (N : ℕ) (f : MoSchwartz) :
    moPos c N f = ∑ k ∈ Finset.range (N+1), (N.choose k : ℂ) • moXP c (2*k) f := by
  ext x
  simp only [moPos, moMul_eval (moP_growth _ _), moP, SchwartzMap.sum_apply,
    SchwartzMap.smul_apply, smul_eq_mul, moXP_eval]
  rw [add_comm, add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [one_pow, mul_one, pow_mul]
  ring

theorem moPositive (N : ℕ) (m : ℝ → ℂ) (hm : moSymbol m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c f, ‖moU (moPos c N (moF m f))‖ ≤ C * ‖moU (moPos c N f)‖ := by
  classical
  choose A hA hB using fun j => moMoment j m hm
  refine ⟨∑ k ∈ Finset.range (N+1), (N.choose k : ℝ) * A (2*k),
    Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hA _)), fun c f => ?_⟩
  rw [moPos_sum]
  change ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume
    (∑ k ∈ Finset.range (N+1), (N.choose k : ℂ) • moXP c (2*k) (moF m f))‖ ≤ _
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
  rw [map_smul, norm_smul, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply hB (2*k) c f (moPos c N f)
  intro j hj
  apply moXP_le
  have hkn := Finset.mem_range.mp hk
  omega

theorem moSymbol.conjugate {m : ℝ → ℂ} (hm : moSymbol m) :
    moSymbol (fun x => (starRingEnd ℂ) (m x)) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have h (n : ℕ) : iteratedDeriv n (fun x => (starRingEnd ℂ) (m x)) =
      fun x => (starRingEnd ℂ) (iteratedDeriv n m x) := by
    induction n with
    | zero => simp only [iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      funext x
      have hd : HasDerivAt (iteratedDeriv n m) (deriv (iteratedDeriv n m) x) x :=
        ((contDiff_iff_iteratedDeriv.mp hm.1).2 n (by simp) x).hasDerivAt
      exact (L.hasFDerivAt.comp_hasDerivAt x hd).deriv
  refine ⟨L.contDiff.comp hm.1, fun n => ?_⟩
  rw [h]
  simpa only [Complex.norm_conj] using hm.2 n

theorem moInner (f g : MoSchwartz) :
    inner ℂ (moU f) (moU g) = ∫ x : ℝ, inner ℂ (f x) (g x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp f 2 volume, SchwartzMap.coeFn_toLp g 2 volume] with x hf hg
  rw [hf, hg]

theorem moAdjoint (m : ℝ → ℂ) (hm : moSymbol m) (f g : MoSchwartz) :
    inner ℂ (moU (moF m f)) (moU g) =
      inner ℂ (moU f) (moU (moF (fun x => (starRingEnd ℂ) (m x)) g)) := by
  rw [moInner, moInner, ← SchwartzMap.integral_inner_fourier_fourier,
    ← SchwartzMap.integral_inner_fourier_fourier f,
    moF_fourier, moF_fourier]
  congr 1
  funext x
  rw [moMul_eval hm.growth, moMul_eval hm.conjugate.growth, RCLike.inner_apply,
    RCLike.inner_apply, map_mul]
  ring

theorem moNeg_transfer (c : ℝ) (N : ℕ) (f g : MoSchwartz) :
    inner ℂ (moU (moNeg c N f)) (moU g) =
      inner ℂ (moU f) (moU (moNeg c N g)) := by
  rw [moInner, moInner]
  congr 1
  funext x
  simp only [moNeg_eval, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem moPos_transfer (c : ℝ) (N : ℕ) (f g : MoSchwartz) :
    inner ℂ (moU (moPos c N f)) (moU g) =
      inner ℂ (moU f) (moU (moPos c N g)) := by
  rw [moInner, moInner]
  congr 1
  funext x
  simp only [moPos_eval, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem moNegative (N : ℕ) (m : ℝ → ℂ) (hm : moSymbol m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c f, ‖moU (moNeg c N (moF m f))‖ ≤ C * ‖moU (moNeg c N f)‖ := by
  obtain ⟨C, hC, hB⟩ := moPositive N _ hm.conjugate
  refine ⟨C, hC, fun c f => ?_⟩
  let g := moNeg c N (moF m f)
  change ‖moU g‖ ≤ C * ‖moU (moNeg c N f)‖
  have hinner : inner ℂ (moU g) (moU g) =
      inner ℂ (moU (moNeg c N f))
        (moU (moPos c N (moF (fun x => (starRingEnd ℂ) (m x)) (moNeg c N g)))) := by
    change inner ℂ (moU (moNeg c N (moF m f))) (moU g) = _
    rw [moNeg_transfer, moAdjoint m hm, ← moPos_transfer, moPosNeg]
  have h := (norm_inner_le_norm (𝕜 := ℂ) (moU (moNeg c N f))
    (moU (moPos c N (moF (fun x => (starRingEnd ℂ) (m x)) (moNeg c N g))))).trans
      (mul_le_mul_of_nonneg_left (hB c (moNeg c N g)) (norm_nonneg _))
  rw [← hinner, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), moPosNeg] at h
  by_cases hg : 0 < ‖moU g‖
  · apply le_of_mul_le_mul_right _ hg
    simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using h
  · rw [le_antisymm (le_of_not_gt hg) (norm_nonneg _)]
    positivity

theorem moWeight_meas (a b : ℝ) : Measurable (moWeight a b) := by
  have hc : Continuous moBase := by unfold moBase; fun_prop
  have he : moWeight a b = fun x => if x < 0 then moBase x ^ a else moBase x ^ b := by
    funext x
    unfold moWeight
    split_ifs <;> rfl
  rw [he]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ ?_ <;>
    exact hc.measurable.pow_const _

noncomputable def moKer (N : ℕ) (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((moBase (x-y) ^ (2*N))⁻¹)

theorem moKer_meas (N : ℕ) : Measurable (fun z : ℝ × ℝ => moKer N z.1 z.2) := by
  unfold moKer moBase
  fun_prop

noncomputable def moAvg (a b : ℝ) (N : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : ℝ, ENNReal.ofReal (moWeight a b y) * moKer N x y

theorem moAvg_bounds (a b : ℝ) (K : ℕ) (ha : |a| ≤ K) (hb : |b| ≤ K) :
    ∃ L U : ℝ≥0∞, L ≠ 0 ∧ L ≠ ∞ ∧ U ≠ ∞ ∧
      ∀ x, L * ENNReal.ofReal (moWeight a b x) ≤ moAvg a b (K+1) x ∧
        moAvg a b (K+1) x ≤ U * ENNReal.ofReal (moWeight a b x) := by
  let A : ℝ := 2 ^ K
  let N := K+1
  let B : ℝ := A * 2 ^ (2*K) * 2 ^ (2*N)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let F : ℝ → ℝ := fun y => (moBase y ^ 2)⁻¹
  have hF : Integrable F (volume : Measure ℝ) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 4) (by simp)
    convert h using 1
    funext y
    rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
    norm_num [F, moBase, Real.norm_eq_abs, sq_abs]
  have hFm : Measurable (fun y => ENNReal.ofReal (F y)) := by
    dsimp [F, moBase]
    fun_prop
  let J := ∫⁻ y : ℝ, ENNReal.ofReal (F y)
  have hJ : J ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (le_abs_self (F y))))
    have hh := hF.hasFiniteIntegral
    change (∫⁻ y : ℝ, ‖F y‖ₑ) < ∞ at hh
    simpa only [← ofReal_norm, Real.norm_eq_abs] using hh
  refine ⟨ENNReal.ofReal B⁻¹, ENNReal.ofReal A * J, ?_, ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ, fun x => ⟨?_, ?_⟩⟩
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hB))
  · let I := Set.Icc x (x+1)
    have hI : volume I = 1 := by rw [Real.volume_Icc]; simp
    have hsmall (y : ℝ) (hy : y ∈ I) : moBase (x-y) ≤ 2 := by
      have hy' : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hs := pow_le_pow_left₀ (abs_nonneg _) hy' 2
      simpa only [moBase, sq_abs, one_pow, add_le_add_iff_left,
        show (2 : ℝ) = 1 + 1 by norm_num] using hs
    calc
      _ = ∫⁻ y in I, ENNReal.ofReal B⁻¹ * ENNReal.ofReal (moWeight a b x) := by
        rw [lintegral_const, Measure.restrict_apply_univ, hI, mul_one]
      _ ≤ ∫⁻ y in I, ENNReal.ofReal (moWeight a b y) * moKer N x y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet I)] with y hy
        have hbase := moBase_pos (x-y)
        rw [moKer, ← ENNReal.ofReal_mul (inv_nonneg.mpr hB.le),
          ← ENNReal.ofReal_mul (moWeight_pos a b y).le]
        apply ENNReal.ofReal_le_ofReal
        rw [← div_eq_inv_mul, ← div_eq_mul_inv, div_le_div_iff₀ hB (pow_pos hbase _)]
        have hneg : moBase (y-x) = moBase (x-y) := by
          unfold moBase
          ring
        have hm := moWeight_moderate a b K ha hb y x
        rw [hneg] at hm
        calc
          _ ≤ (A * moWeight a b y * moBase (x-y) ^ (2*K)) * moBase (x-y) ^ (2*N) :=
            mul_le_mul_of_nonneg_right hm (by positivity)
          _ ≤ (A * moWeight a b y * 2 ^ (2*K)) * 2 ^ (2*N) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase.le (hsmall y hy) _)
                (mul_nonneg hA.le (moWeight_pos a b y).le)
            · exact pow_le_pow_left₀ hbase.le (hsmall y hy) _
            · exact pow_nonneg hbase.le _
            · exact mul_nonneg (mul_nonneg hA.le (moWeight_pos a b y).le) (by positivity)
          _ = _ := by dsimp [B]; ring
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self (le_refl _)
  · calc
      moAvg a b N x ≤ ∫⁻ y : ℝ,
          (ENNReal.ofReal A * ENNReal.ofReal (moWeight a b x)) * ENNReal.ofReal (F (y-x)) := by
        unfold moAvg
        apply lintegral_mono
        intro y
        dsimp only
        have hbase := moBase_pos (x-y)
        have hneg : moBase (y-x) = moBase (x-y) := by
          unfold moBase
          ring
        have hcancel : moBase (x-y) ^ (2*K) * (moBase (x-y) ^ (2*N))⁻¹ =
            (moBase (x-y) ^ 2)⁻¹ := by
          rw [show 2*N = 2*K + 2 by dsimp [N]; omega, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hbase.ne'), one_mul]
        rw [moKer, ← ENNReal.ofReal_mul (moWeight_pos a b y).le,
          ← ENNReal.ofReal_mul hA.le,
          ← ENNReal.ofReal_mul (mul_nonneg hA.le (moWeight_pos a b x).le)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (A * moWeight a b x * moBase (x-y) ^ (2*K)) * (moBase (x-y) ^ (2*N))⁻¹ :=
            mul_le_mul_of_nonneg_right (moWeight_moderate a b K ha hb x y) (by positivity)
          _ = _ := by rw [mul_assoc, hcancel]; simp only [F, hneg]
      _ = _ := by
        have hshift : Measurable (fun y => ENNReal.ofReal (F (y-x))) :=
          hFm.comp (measurable_id.sub_const x)
        rw [lintegral_const_mul _ hshift]
        rw [show (∫⁻ y : ℝ, ENNReal.ofReal (F (y - x))) = J from
          lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (F y)) x]
        ac_rfl

noncomputable def moEnergy (μ : Measure ℝ) (f : MoSchwartz) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ

theorem moEnergy_eq (μ : Measure ℝ) [μ.HasTemperateGrowth] (f : MoSchwartz) :
    moEnergy μ f = ENNReal.ofReal ‖f.toLp 2 μ‖ ^ (2 : ℕ) := by
  rw [SchwartzMap.norm_toLp, ENNReal.ofReal_toReal (f.memLp 2 μ).eLpNorm_lt_top.ne,
    eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  change moEnergy μ f = (moEnergy μ f ^ (1 / (2 : ℝ))) ^ (2 : ℕ)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem moEnergy_weight (a b : ℝ) (f : MoSchwartz) :
    moEnergy (weightedMeasure a b) f =
      ∫⁻ x : ℝ, ENNReal.ofReal (moWeight a b x) * ‖f x‖ₑ ^ (2 : ℕ) := by
  exact lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp (moWeight_meas a b))
    (f.continuous.measurable.enorm.pow_const _)

theorem moEnergy_negative (c : ℝ) (N : ℕ) (f : MoSchwartz) :
    moEnergy volume (moNeg c N f) = ∫⁻ x : ℝ, moKer N x c * ‖f x‖ₑ ^ (2 : ℕ) := by
  unfold moEnergy
  apply lintegral_congr
  intro x
  rw [moNeg_eval, enorm_mul, mul_pow, moKer]
  congr 1
  have hnon : 0 ≤ (moBase (x-c) ^ N)⁻¹ := inv_nonneg.mpr (pow_nonneg (moBase_pos (x-c)).le N)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon,
    ← ENNReal.ofReal_pow hnon, ← inv_pow, ← pow_mul, mul_comm N 2, inv_pow]

theorem moSwap (w v : ℝ → ℝ≥0∞) (k : ℝ → ℝ → ℝ≥0∞)
    (hw : Measurable w) (hv : Measurable v)
    (hk : Measurable (fun z : ℝ × ℝ => k z.1 z.2)) :
    (∫⁻ c : ℝ, w c * (∫⁻ x : ℝ, k x c * v x)) =
      ∫⁻ x : ℝ, (∫⁻ c : ℝ, w c * k x c) * v x := by
  have h₁ (c : ℝ) : Measurable (fun x : ℝ => k x c * v x) :=
    (hk.comp (measurable_id.prodMk measurable_const)).mul hv
  have h₂ (x : ℝ) : Measurable (fun c : ℝ => w c * k x c) :=
    hw.mul (hk.comp (measurable_const.prodMk measurable_id))
  have h₃ : Measurable (fun z : ℝ × ℝ => (w z.1 * k z.2 z.1) * v z.2) :=
    ((hw.comp measurable_fst).mul (hk.comp (measurable_snd.prodMk measurable_fst))).mul
      (hv.comp measurable_snd)
  calc
    _ = ∫⁻ c : ℝ, ∫⁻ x : ℝ, (w c * k x c) * v x := by
      apply lintegral_congr
      intro c
      rw [← lintegral_const_mul _ (h₁ c)]
      simp only [mul_assoc]
    _ = ∫⁻ x : ℝ, ∫⁻ c : ℝ, (w c * k x c) * v x := lintegral_lintegral_swap h₃.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      exact lintegral_mul_const _ (h₂ x)

theorem moEnergy_avg (a b : ℝ) (N : ℕ) (f : MoSchwartz) :
    (∫⁻ c : ℝ, ENNReal.ofReal (moWeight a b c) * moEnergy volume (moNeg c N f)) =
      ∫⁻ x : ℝ, moAvg a b N x * ‖f x‖ₑ ^ (2 : ℕ) := by
  simp only [moEnergy_negative, moAvg]
  exact moSwap (fun c => ENNReal.ofReal (moWeight a b c)) (fun x => ‖f x‖ₑ ^ (2 : ℕ))
    (moKer N) (ENNReal.measurable_ofReal.comp (moWeight_meas a b))
    (f.continuous.measurable.enorm.pow_const _) (moKer_meas N)

theorem moEnergy_est (a b : ℝ) (m : ℝ → ℂ) (hm : moSymbol m) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f, moEnergy (weightedMeasure a b) (moF m f) ≤
      C * moEnergy (weightedMeasure a b) f := by
  obtain ⟨K, hK⟩ := exists_nat_ge (max |a| |b|)
  obtain ⟨L, U, hL, hLt, hU, hA⟩ := moAvg_bounds a b K
    ((le_max_left _ _).trans hK) ((le_max_right _ _).trans hK)
  let N := K+1
  obtain ⟨C, hC, hCB⟩ := moNegative N m hm
  let D := ENNReal.ofReal C ^ (2 : ℕ)
  have hD : D ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ⟨L⁻¹ * (D * U), ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hL)
    (ENNReal.mul_ne_top hD hU), fun f => ?_⟩
  have hN (c : ℝ) :
      moEnergy volume (moNeg c N (moF m f)) ≤ D * moEnergy volume (moNeg c N f) := by
    simp only [moEnergy_eq, D, ← mul_pow, ← ENNReal.ofReal_mul hC]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hCB c f)) _
  have hav (g : MoSchwartz) :
      L * moEnergy (weightedMeasure a b) g ≤
        (∫⁻ x : ℝ, moAvg a b N x * ‖g x‖ₑ ^ (2 : ℕ)) ∧
      (∫⁻ x : ℝ, moAvg a b N x * ‖g x‖ₑ ^ (2 : ℕ)) ≤
        U * moEnergy (weightedMeasure a b) g := by
    rw [moEnergy_weight, ← lintegral_const_mul L, ← lintegral_const_mul U]
    · constructor <;> apply lintegral_mono <;> intro x
      · change L * (_ * _) ≤ _
        rw [← mul_assoc]
        exact mul_le_mul' (hA x).1 le_rfl
      · change _ ≤ U * (_ * _)
        rw [← mul_assoc]
        exact mul_le_mul' (hA x).2 le_rfl
    all_goals
      have hw : Measurable (fun x : ℝ => ENNReal.ofReal (moWeight a b x)) :=
        ENNReal.measurable_ofReal.comp (moWeight_meas a b)
      exact hw.mul (g.continuous.measurable.enorm.pow_const (2 : ℕ))
  have htotal : L * moEnergy (weightedMeasure a b) (moF m f) ≤
      (D * U) * moEnergy (weightedMeasure a b) f := by
    calc
      _ ≤ ∫⁻ x : ℝ, moAvg a b N x * ‖moF m f x‖ₑ ^ (2 : ℕ) := (hav _).1
      _ ≤ D * ∫⁻ x : ℝ, moAvg a b N x * ‖f x‖ₑ ^ (2 : ℕ) := by
        rw [← moEnergy_avg a b N (moF m f), ← moEnergy_avg a b N f]
        have hme : Measurable (fun c : ℝ =>
            ENNReal.ofReal (moWeight a b c) * moEnergy volume (moNeg c N f)) := by
          simp_rw [moEnergy_negative]
          have hw : Measurable (fun x : ℝ => ENNReal.ofReal (moWeight a b x)) :=
            ENNReal.measurable_ofReal.comp (moWeight_meas a b)
          apply hw.mul
          apply Measurable.lintegral_prod_right
          exact ((moKer_meas N).comp (measurable_snd.prodMk measurable_fst)).mul
            ((f.continuous.measurable.enorm.pow_const (2 : ℕ)).comp measurable_snd)
        rw [← lintegral_const_mul _ hme]
        apply lintegral_mono
        intro c
        calc
          _ ≤ ENNReal.ofReal (moWeight a b c) * (D * moEnergy volume (moNeg c N f)) :=
            mul_le_mul' le_rfl (hN c)
          _ = _ := by ac_rfl
      _ ≤ D * (U * moEnergy (weightedMeasure a b) f) := mul_le_mul' le_rfl (hav _).2
      _ = _ := by rw [mul_assoc]
  have h := mul_le_mul' (le_refl L⁻¹) htotal
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hL hLt, one_mul, ← mul_assoc] at h

theorem moWeightGrowth (a b : ℝ) :
    (volume + weightedMeasure a b : Measure ℝ).HasTemperateGrowth := by
  obtain ⟨K, hK⟩ := exists_nat_ge (max |a| |b|)
  obtain ⟨n, hn⟩ := (inferInstance : (volume : Measure ℝ).HasTemperateGrowth).exists_integrable
  let N := 4*K+n
  let V : ℝ → ℝ := fun x => 1 + ‖x‖
  let f : ℝ → ℝ := fun x => V x ^ (-(N : ℝ))
  have hv (x : ℝ) : 0 < V x := by dsimp [V]; positivity
  have hf : Continuous f := by
    exact (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (hv x).ne')
  have hfpos (x : ℝ) : 0 < f x := Real.rpow_pos_of_pos (hv x) _
  have hb (x : ℝ) :
      moWeight a b x ≤ ((2 : ℝ)^K * moWeight a b 0) * V x ^ (4*K) := by
    have hh := moWeight_moderate a b K ((le_max_left _ _).trans hK) ((le_max_right _ _).trans hK) 0 x
    rw [zero_sub, moBase_neg] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by positivity) (moWeight_pos a b 0).le))
    have hx : moBase x ≤ V x ^ 2 := by
      unfold moBase V
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg x, sq_abs x]
    calc
      _ ≤ (V x ^ 2) ^ (2*K) := pow_le_pow_left₀ (moBase_pos x).le hx _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hfn (x : ℝ) : V x ^ (4*K) * f x = V x ^ (-(n : ℝ)) := by
    dsimp [f]
    rw [← Real.rpow_natCast, ← Real.rpow_add (hv x)]
    congr 1
    dsimp [N]
    push_cast
    ring
  refine ⟨⟨N, Integrable.add_measure ?_ ?_⟩⟩
  · apply hn.mono' hf.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hfpos x).le]
    apply Real.rpow_le_rpow_of_exponent_le
    · dsimp [V]
      exact le_add_of_nonneg_right (norm_nonneg x)
    · dsimp [N]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) K]
  · change Integrable f (volume.withDensity fun x => (Real.toNNReal (moWeight a b x) : ℝ≥0∞))
    apply (integrable_withDensity_iff_integrable_smul ((moWeight_meas a b).real_toNNReal)).2
    apply (hn.const_mul ((2 : ℝ)^K * moWeight a b 0)).mono'
    · have h : Measurable (fun x => moWeight a b x * f x) := (moWeight_meas a b).mul hf.measurable
      have he : (fun x => Real.toNNReal (moWeight a b x) • f x) =
          fun x => moWeight a b x * f x := by
        funext x
        simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (moWeight_pos a b x).le]
      rw [he]
      exact h.aestronglyMeasurable
    · filter_upwards with x
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (moWeight_pos a b x).le,
        Real.norm_of_nonneg (mul_nonneg (moWeight_pos a b x).le (hfpos x).le)]
      calc
        _ ≤ (((2 : ℝ)^K * moWeight a b 0) * V x ^ (4*K)) * f x :=
          mul_le_mul_of_nonneg_right (hb x) (hfpos x).le
        _ = _ := by rw [mul_assoc, hfn]

theorem moGrowth_mono {μ ν : Measure ℝ} (h : μ ≤ ν) [ν.HasTemperateGrowth] :
    μ.HasTemperateGrowth := by
  obtain ⟨n, hn⟩ := (inferInstance : ν.HasTemperateGrowth).exists_integrable
  exact ⟨⟨n, hn.mono_measure h⟩⟩

theorem moFiniteCompacts (μ : Measure ℝ) [μ.HasTemperateGrowth] :
    IsFiniteMeasureOnCompacts μ := by
  obtain ⟨n, hn⟩ := (inferInstance : μ.HasTemperateGrowth).exists_integrable
  constructor
  intro s hs
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  let B := max R 0
  let c : ℝ := (1+B) ^ (-(n : ℝ))
  have hB : 0 ≤ B := le_max_right _ _
  have hc : 0 < c := Real.rpow_pos_of_pos (by linarith) _
  have hcp : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have he : ENNReal.ofReal c * μ s < ∞ := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    have hh := hn.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hh
    refine lt_of_le_of_lt (le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := s)) (le_refl _))) hh
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right ((hR x hx).trans (le_max_left _ _)) 1) (neg_nonpos.mpr (Nat.cast_nonneg _))
  by_contra! h
  rw [top_le_iff.mp h, ENNReal.mul_top hcp] at he
  exact (lt_irrefl ∞) he

theorem moNormWeighted (a b : ℝ) [(weightedMeasure a b).HasTemperateGrowth]
    (m : ℝ → ℂ) (hm : moSymbol m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖(moF m f).toLp 2 (weightedMeasure a b)‖ ≤
      C * ‖f.toLp 2 (weightedMeasure a b)‖ := by
  obtain ⟨C, hC, h⟩ := moEnergy_est a b m hm
  let D := Real.sqrt C.toReal
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨D, hD, fun f => ?_⟩
  have hh := ENNReal.toReal_mono (b := C * moEnergy (weightedMeasure a b) f) (by
    rw [moEnergy_eq]
    exact ENNReal.mul_ne_top hC (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (h f)
  rw [moEnergy_eq, moEnergy_eq, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (norm_nonneg _)] at hh
  have hh' : D ^ 2 = C.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hD (norm_nonneg _))
  rwa [mul_pow, hh']

theorem moNormUnion (μ ν : Measure ℝ) [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    [(μ+ν).HasTemperateGrowth] (f : MoSchwartz) :
    ‖f.toLp 2 (μ+ν)‖ ^ 2 = ‖f.toLp 2 μ‖ ^ 2 + ‖f.toLp 2 ν‖ ^ 2 := by
  have h : moEnergy (μ+ν) f = moEnergy μ f + moEnergy ν f := lintegral_add_measure _ _ _
  have hh := congrArg ENNReal.toReal h
  rw [moEnergy_eq, moEnergy_eq, moEnergy_eq, ENNReal.toReal_add
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)] at hh
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _)] using hh

theorem moNormBoth (μ ν : Measure ℝ) [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    [(μ+ν).HasTemperateGrowth] (m : ℝ → ℂ) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hC : ∀ f, ‖(moF m f).toLp 2 μ‖ ≤ C * ‖f.toLp 2 μ‖)
    (hD : ∀ f, ‖(moF m f).toLp 2 ν‖ ≤ D * ‖f.toLp 2 ν‖) :
    ∃ A : ℝ, ∀ f, ‖(moF m f).toLp 2 (μ+ν)‖ ≤ A * ‖f.toLp 2 (μ+ν)‖ := by
  have hCD : 0 ≤ max C D := hc.trans (le_max_left _ _)
  refine ⟨max C D, fun f => ?_⟩
  have h₁ := (hC f).trans (mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg _))
  have h₂ := (hD f).trans (mul_le_mul_of_nonneg_right (le_max_right C D) (norm_nonneg _))
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hCD (norm_nonneg _))
  rw [mul_pow, moNormUnion, moNormUnion, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)

noncomputable abbrev moIncl (μ : Measure ℝ) [μ.HasTemperateGrowth] :=
  SchwartzMap.toLpCLM ℂ ℂ 2 μ

theorem moIncl_dense (μ : Measure ℝ) [μ.HasTemperateGrowth] :
    DenseRange (moIncl μ) := by
  letI := moFiniteCompacts μ
  exact SchwartzMap.denseRange_toLpCLM (p := 2) (μ := μ) (by norm_num)

noncomputable def moEnd (μ : Measure ℝ) [μ.HasTemperateGrowth] (m : ℝ → ℂ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ((moIncl μ).toLinearMap.comp (moF m).toLinearMap).extendOfNorm (moIncl μ).toLinearMap

theorem moEnd_eq (μ : Measure ℝ) [μ.HasTemperateGrowth] {m : ℝ → ℂ}
    (h : ∃ C : ℝ, ∀ f, ‖(moF m f).toLp 2 μ‖ ≤ C * ‖f.toLp 2 μ‖) (f : MoSchwartz) :
    moEnd μ m (f.toLp 2 μ) = (moF m f).toLp 2 μ :=
  LinearMap.extendOfNorm_eq (moIncl_dense μ) h f

noncomputable def moRestrFun {μ ν : Measure ℝ} (h : μ ≤ ν) (f : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  (MemLp.mono_measure h (Lp.memLp f)).toLp _

theorem moRestr_ae {μ ν : Measure ℝ} (h : μ ≤ ν) (f : Lp ℂ 2 ν) :
    (moRestrFun h f : ℝ → ℂ) =ᵐ[μ] (f : ℝ → ℂ) :=
  MemLp.coeFn_toLp _

noncomputable def moRestr {μ ν : Measure ℝ} (h : μ ≤ ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := moRestrFun h
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [moRestr_ae h (f+g), moRestr_ae h f, moRestr_ae h g,
          (Lp.coeFn_add f g).filter_mono (Measure.absolutelyContinuous_of_le h).ae_le,
          Lp.coeFn_add (moRestrFun h f) (moRestrFun h g)] with x h₁ h₂ h₃ h₄ h₅
        simpa only [h₁, h₅, Pi.add_apply, h₂, h₃] using h₄
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [moRestr_ae h (c • f), moRestr_ae h f,
          (Lp.coeFn_smul c f).filter_mono (Measure.absolutelyContinuous_of_le h).ae_le,
          Lp.coeFn_smul c (moRestrFun h f)] with x h₁ h₂ h₃ h₄
        simpa only [RingHom.id_apply, h₁, h₄, Pi.smul_apply, h₂] using h₃ }
    1 (fun f => by
      change ‖moRestrFun h f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have he := eLpNorm_congr_ae (p := 2) (moRestr_ae h f)
      rw [he]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ h))

theorem moRestr_incl {μ ν : Measure ℝ} [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    (h : μ ≤ ν) (f : MoSchwartz) :
    moRestr h (f.toLp 2 ν) = f.toLp 2 μ := by
  apply Lp.ext
  exact (moRestr_ae h _).trans (((f.coeFn_toLp 2 ν).filter_mono
    (Measure.absolutelyContinuous_of_le h).ae_le).trans (f.coeFn_toLp 2 μ).symm)

theorem moEnd_restrict {μ ν : Measure ℝ} [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    (h : μ ≤ ν) (m : ℝ → ℂ)
    (hμ : ∃ C : ℝ, ∀ f, ‖(moF m f).toLp 2 μ‖ ≤ C * ‖f.toLp 2 μ‖)
    (hν : ∃ C : ℝ, ∀ f, ‖(moF m f).toLp 2 ν‖ ≤ C * ‖f.toLp 2 ν‖)
    (u : Lp ℂ 2 ν) :
    moRestr h (moEnd ν m u) = moEnd μ m (moRestr h u) := by
  have hh := (moIncl_dense ν).equalizer ((moRestr h).continuous.comp (moEnd ν m).continuous)
    ((moEnd μ m).continuous.comp (moRestr h).continuous) (by
      funext f
      change moRestr h (moEnd ν m (f.toLp 2 ν)) = moEnd μ m (moRestr h (f.toLp 2 ν))
      rw [moEnd_eq ν hν, moRestr_incl, moRestr_incl, moEnd_eq μ hμ])
  exact congrFun hh u

theorem moF_inv (m n : ℝ → ℂ) (hm : moSymbol m) (hn : moSymbol n)
    (h : ∀ x, m x * n x = 1) (f : MoSchwartz) : moF m (moF n f) = f := by
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hm.growth hn.growth]
  have he : m * n = fun _ => (1 : ℂ) := funext h
  rw [he, SchwartzMap.fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply]

theorem moEnd_inv (μ : Measure ℝ) [μ.HasTemperateGrowth] (m n : ℝ → ℂ)
    (hm : moSymbol m) (hn : moSymbol n) (h : ∀ x, m x * n x = 1)
    (hM : ∃ C : ℝ, ∀ f, ‖(moF m f).toLp 2 μ‖ ≤ C * ‖f.toLp 2 μ‖)
    (hN : ∃ C : ℝ, ∀ f, ‖(moF n f).toLp 2 μ‖ ≤ C * ‖f.toLp 2 μ‖)
    (u : Lp ℂ 2 μ) : moEnd μ m (moEnd μ n u) = u := by
  have he := (moIncl_dense μ).equalizer ((moEnd μ m).continuous.comp (moEnd μ n).continuous)
    continuous_id (by
      funext f
      change moEnd μ m (moEnd μ n (f.toLp 2 μ)) = f.toLp 2 μ
      rw [moEnd_eq μ hN, moEnd_eq μ hM, moF_inv m n hm hn h])
  exact congrFun he u

theorem moUnweighted_eq (M : UnweightedL2 → UnweightedL2) (m : ℝ → ℂ)
    (hm : moSymbol m)
    (hM : ∀ u : UnweightedL2,
      (((𝓕 (M u) : UnweightedL2) : ℝ → ℂ) =ᵐ[volume]
        fun k => m k * (𝓕 u : UnweightedL2) k))
    (hU : ∃ C : ℝ, ∀ f, ‖moU (moF m f)‖ ≤ C * ‖moU f‖) :
    M = moEnd volume m := by
  let F : UnweightedL2 ≃L[ℂ] UnweightedL2 := FourierTransform.fourierCLE ℂ UnweightedL2
  obtain ⟨C, hC, hCB⟩ := hm.bounded
  have hnorm (u : UnweightedL2) : ‖M u‖ ≤ C * ‖u‖ := by
    rw [← Lp.norm_fourier_eq (M u), ← Lp.norm_fourier_eq u]
    have h : ∀ᵐ k ∂(volume : Measure ℝ), ‖(𝓕 (M u) : UnweightedL2) k‖ ≤
        ‖((C : ℂ) • (𝓕 u : UnweightedL2)) k‖ := by
      filter_upwards [hM u, Lp.coeFn_smul (C : ℂ) (𝓕 u : UnweightedL2)] with k h₁ h₂
      rw [h₁, h₂, Pi.smul_apply, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hCB k) (norm_nonneg _)
    simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] using
      (Lp.norm_le_norm_of_ae_le h)
  let A : UnweightedL2 →ₗ[ℂ] UnweightedL2 :=
    { toFun := M
      map_add' := fun u v => by
        apply F.injective
        rw [map_add]
        change (𝓕 (M (u+v)) : UnweightedL2) = 𝓕 (M u) + 𝓕 (M v)
        apply Lp.ext
        have h₁ : ∀ᵐ k ∂(volume : Measure ℝ), (𝓕 (u+v) : UnweightedL2) k =
            (𝓕 u : UnweightedL2) k + (𝓕 v : UnweightedL2) k := by
          rw [FourierAdd.fourier_add]
          exact Lp.coeFn_add _ _
        filter_upwards [hM (u+v), hM u, hM v, h₁,
          Lp.coeFn_add (𝓕 (M u) : UnweightedL2) (𝓕 (M v) : UnweightedL2)]
          with k ha hb hc hd he
        rw [ha, he, Pi.add_apply, hb, hc, hd, mul_add]
      map_smul' := fun c u => by
        apply F.injective
        rw [map_smul]
        change (𝓕 (M (c • u)) : UnweightedL2) = c • 𝓕 (M u)
        apply Lp.ext
        have h₁ : ∀ᵐ k ∂(volume : Measure ℝ), (𝓕 (c • u) : UnweightedL2) k =
            c * (𝓕 u : UnweightedL2) k := by
          rw [FourierSMul.fourier_smul]
          exact Lp.coeFn_smul _ _
        filter_upwards [hM (c • u), hM u, h₁,
          Lp.coeFn_smul c (𝓕 (M u) : UnweightedL2)] with k ha hb hc hd
        rw [ha, hd, Pi.smul_apply, smul_eq_mul, hb, hc]
        ring }
  let B : UnweightedL2 →L[ℂ] UnweightedL2 := A.mkContinuous C hnorm
  change ⇑B = ⇑(moEnd volume m)
  apply (moIncl_dense (volume : Measure ℝ)).equalizer B.continuous (moEnd volume m).continuous
  funext f
  change M (moU f) = moEnd volume m (moU f)
  rw [moEnd_eq volume hU]
  apply F.injective
  change (𝓕 (M (moU f)) : UnweightedL2) = 𝓕 (moU (moF m f))
  rw [SchwartzMap.toLp_fourier_eq, moF_fourier]
  apply Lp.ext
  have ha := hM (moU f)
  rw [SchwartzMap.toLp_fourier_eq] at ha
  filter_upwards [ha, SchwartzMap.coeFn_toLp (𝓕 f : MoSchwartz) 2 volume,
    SchwartzMap.coeFn_toLp (moMul m (𝓕 f)) 2 volume] with k h₁ h₂ h₃
  rw [h₁, h₂, h₃, moMul_eval hm.growth]

theorem OMA.solution : type_of% @OMA.S_mo_229789.main := by
  intro M m hM hm a b
  obtain ⟨r, hr, hA, hAi, C, D, hB⟩ := hm
  let s : ℝ → ℂ := fun x => m x
  let t : ℝ → ℂ := fun x => (m x)⁻¹
  have hs : moSymbol s := mo_strip_symbol hr hA (C := C) fun z hz => (hB z hz).2.1
  have ht : moSymbol t := mo_strip_symbol hr hAi (C := D) fun z hz => (hB z hz).2.2
  have hst (x : ℝ) : s x * t x = 1 := by
    have hx : (x : ℂ) ∈ strip r := by
      change ((x : ℂ).im ∈ Set.Icc (-r) r)
      simp only [Complex.ofReal_im, Set.mem_Icc]
      exact ⟨by linarith, hr.le⟩
    exact mul_inv_cancel₀ (hB _ hx).1
  have hts (x : ℝ) : t x * s x = 1 := by rw [mul_comm, hst]
  let μ := weightedMeasure a b
  let v₀ : Measure ℝ := volume
  letI : (v₀ + μ).HasTemperateGrowth := moWeightGrowth a b
  have h₁ : v₀ ≤ v₀ + μ := Measure.le_add_right le_rfl
  have h₂ : μ ≤ v₀ + μ := Measure.le_add_left le_rfl
  letI : μ.HasTemperateGrowth := moGrowth_mono h₂
  letI : v₀.HasTemperateGrowth := inferInstanceAs ((volume : Measure ℝ).HasTemperateGrowth)
  obtain ⟨U, hU, hUB⟩ := hs.bounded
  have hU₀ : ∀ f, ‖moU (moF s f)‖ ≤ U * ‖moU f‖ := moF_bound hs.growth hU hUB
  obtain ⟨V, hV, hVB⟩ := moNormWeighted a b s hs
  obtain ⟨W, _, hWB⟩ := moNormWeighted a b t ht
  have hBoth := moNormBoth v₀ μ s hU hV hU₀ hVB
  have hMU : M = moEnd v₀ s := moUnweighted_eq M s hs hM ⟨U, hU₀⟩
  let T : WeightedL2 a b ≃L[ℂ] WeightedL2 a b :=
    { toLinearEquiv := LinearEquiv.mk (moEnd μ s).toLinearMap (moEnd μ t)
        (moEnd_inv μ t s ht hs hts ⟨W, hWB⟩ ⟨V, hVB⟩)
        (moEnd_inv μ s t hs ht hst ⟨V, hVB⟩ ⟨W, hWB⟩)
      continuous_toFun := (moEnd μ s).continuous
      continuous_invFun := (moEnd μ t).continuous }
  refine ⟨T, fun u v huv => ?_⟩
  have he : ∀ᵐ x ∂μ, u x = v x :=
    huv.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hv : MemLp (⇑u) 2 μ := (memLp_congr_ae he).2 (Lp.memLp v)
  have hu := Lp.memLp u
  have hUV := hu.aestronglyMeasurable.add_measure hv.aestronglyMeasurable
  have hmem : MemLp (⇑u) 2 (v₀ + μ) :=
    (memLp_two_iff_integrable_sq_norm hUV).2
      (((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu).add_measure
        ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv))
  let w := hmem.toLp (⇑u)
  have hh₁ : moRestr h₁ w = u := by
    apply Lp.ext
    exact (moRestr_ae h₁ w).trans (hmem.coeFn_toLp.filter_mono
      (Measure.absolutelyContinuous_of_le h₁).ae_le)
  have hh₂ : moRestr h₂ w = v := by
    apply Lp.ext
    exact (moRestr_ae h₂ w).trans ((hmem.coeFn_toLp.filter_mono
      (Measure.absolutelyContinuous_of_le h₂).ae_le).trans he)
  let z := moEnd (v₀ + μ) s w
  have hleft : moRestr h₁ z = M u := by
    change moRestr h₁ (moEnd (v₀ + μ) s w) = _
    rw [moEnd_restrict h₁ s ⟨U, hU₀⟩ hBoth, hh₁, ← hMU]
  have hright : moRestr h₂ z = T v := by
    change moRestr h₂ (moEnd (v₀ + μ) s w) = moEnd μ s v
    rw [moEnd_restrict h₂ s ⟨V, hVB⟩ hBoth, hh₂]
  have hae : ∀ᵐ x ∂v₀, (moRestr h₂ z : ℝ → ℂ) x = z x := by
    have h := (ae_withDensity_iff (ENNReal.measurable_ofReal.comp (moWeight_meas a b))).1
      (moRestr_ae h₂ z)
    filter_upwards [h] with x hx
    exact hx (ENNReal.ofReal_pos.mpr (moWeight_pos a b x)).ne'
  rw [← hleft, ← hright]
  have hb : (z : ℝ → ℂ) =ᵐ[v₀] (moRestr h₂ z : ℝ → ℂ) := by
    filter_upwards [hae] with x hx
    exact hx.symm
  exact (moRestr_ae h₁ z).trans hb
