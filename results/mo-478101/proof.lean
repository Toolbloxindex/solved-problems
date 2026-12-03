import OMAStatements.S_mo_478101
open OMA.S_mo_478101
open Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace Convolution ENNReal
noncomputable section

-- The integer translates of this one-dimensional weight telescope.
def m478101_w (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1) - Real.smoothTransition t

lemma m478101_w_nonneg (t : ℝ) : 0 ≤ m478101_w t :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

lemma m478101_w_zero_left {t : ℝ} (h : t ≤ -1) : m478101_w t = 0 := by
  simp [m478101_w, Real.smoothTransition.zero_of_nonpos (show t + 1 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith)]

lemma m478101_w_zero_right {t : ℝ} (h : 1 ≤ t) : m478101_w t = 0 := by
  simp [m478101_w, Real.smoothTransition.one_of_one_le (show 1 ≤ t + 1 by linarith),
    Real.smoothTransition.one_of_one_le h]

def m478101_raw (n k : ℕ) (x : Domain n) : ℝ :=
  ∏ i : Fin n, m478101_w ((dyadicDenominator k : ℝ) * x i)

lemma m478101_dpos (k : ℕ) : 0 < (dyadicDenominator k : ℝ) := by
  unfold dyadicDenominator
  positivity

lemma m478101_raw_smooth (n k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m478101_raw n k) := by
  have hh (i : Fin n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Domain n => m478101_w ((dyadicDenominator k : ℝ) * x i)) := by
    have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : Domain n => (dyadicDenominator k : ℝ) * x i) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)
    exact (Real.smoothTransition.contDiff.comp (hc.add contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp hc)
  have hs (I : Finset (Fin n)) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Domain n => ∏ i ∈ I, m478101_w ((dyadicDenominator k : ℝ) * x i)) := by
    classical
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1 : ℝ)))
    | insert i I hi hI => simpa only [Finset.prod_insert hi] using (hh i).mul hI
  exact hs Finset.univ

lemma m478101_raw_nonneg (n k : ℕ) (x : Domain n) : 0 ≤ m478101_raw n k x :=
  Finset.prod_nonneg (fun _ _ => m478101_w_nonneg _)

lemma m478101_raw_at_zero (n k : ℕ) : m478101_raw n k 0 = 1 := by
  simp [m478101_raw, m478101_w]

lemma m478101_norm_bound {n : ℕ} (x : Domain n) {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, |x i| ≤ a) : ‖x‖ ≤ (n + 1 : ℝ) * a := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  calc
    ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, a ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = (n : ℝ) * a ^ 2 := by simp
    _ ≤ ((n + 1 : ℝ) * a) ^ 2 := by
      have hh : (n : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
      calc
        _ ≤ (n + 1 : ℝ) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
        _ = _ := by ring

lemma m478101_raw_radius {n k : ℕ} {x : Domain n} (hx : m478101_raw n k x ≠ 0) :
    ‖x‖ ≤ (n + 1 : ℝ) * (dyadicDenominator k : ℝ)⁻¹ := by
  apply m478101_norm_bound x (by positivity)
  intro i
  have hwi : m478101_w ((dyadicDenominator k : ℝ) * x i) ≠ 0 := by
    intro he
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) he)
  have hlo : -1 < (dyadicDenominator k : ℝ) * x i :=
    lt_of_not_ge (fun h => hwi (m478101_w_zero_left h))
  have hhi : (dyadicDenominator k : ℝ) * x i < 1 :=
    lt_of_not_ge (fun h => hwi (m478101_w_zero_right h))
  have hh : |(dyadicDenominator k : ℝ) * x i| ≤ 1 := abs_le.mpr ⟨hlo.le, hhi.le⟩
  rw [abs_mul, abs_of_pos (m478101_dpos k), mul_comm] at hh
  simpa only [one_div] using (le_div_iff₀ (m478101_dpos k)).mpr hh

lemma m478101_raw_compact (n k : ℕ) : HasCompactSupport (m478101_raw n k) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Domain n) ((n + 1 : ℝ) * (dyadicDenominator k : ℝ)⁻¹))
  intro x hx
  simpa [Metric.mem_closedBall, dist_zero_right] using m478101_raw_radius hx

def m478101_mass (n k : ℕ) : ℝ := ∫ x, m478101_raw n k x ∂volume

lemma m478101_mass_pos (n k : ℕ) : 0 < m478101_mass n k := by
  apply (m478101_raw_smooth n k).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (m478101_raw_compact n k) (m478101_raw_nonneg n k)
  exact show m478101_raw n k (0 : Domain n) ≠ 0 by simp [m478101_raw_at_zero]

def m478101_rho (n k : ℕ) : SmoothTest n where
  toFun := fun x => (m478101_mass n k)⁻¹ * m478101_raw n k x
  contDiff' := contDiff_const.mul (m478101_raw_smooth n k)
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Domain n) ((n + 1 : ℝ) * (dyadicDenominator k : ℝ)⁻¹))
    intro x hx
    have hr : m478101_raw n k x ≠ 0 := by
      intro hz
      exact hx (by simp [hz])
    simpa [Metric.mem_closedBall, dist_zero_right] using m478101_raw_radius hr
  tsupport_subset' := Set.subset_univ _

lemma m478101_tsum (b : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range b, m478101_w ((j : ℝ) + t) =
      Real.smoothTransition ((b : ℝ) + t) - Real.smoothTransition t := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, m478101_w, Nat.cast_succ]
    rw [show (b : ℝ) + 1 + t = (b : ℝ) + t + 1 by ring]
    ring

abbrev m478101_bound (k : ℕ) := (k + 1) * dyadicDenominator k

def m478101_pts (n k : ℕ) (j : Fin n → Fin (2 * m478101_bound k + 1)) : Domain n :=
  WithLp.toLp 2 (fun i => ((j i : ℕ) - (m478101_bound k : ℝ)) / (dyadicDenominator k : ℝ))

lemma m478101_pts_mem (n k : ℕ) (j : Fin n → Fin (2 * m478101_bound k + 1)) :
    m478101_pts n k j ∈ lattice n k := by
  intro i
  refine ⟨(j i : ℕ) - (m478101_bound k : ℤ), Finset.mem_image.mpr
    ⟨j i, Finset.mem_range.mpr (j i).isLt, rfl⟩, ?_⟩
  simp [m478101_pts]


lemma m478101_partition (n k : ℕ) (y : Domain n) (hy : ∀ i, |y i| ≤ (k + 1 : ℝ)) :
    ∑ j : (Fin n → Fin (2 * m478101_bound k + 1)),
      m478101_raw n k (m478101_pts n k j - y) = 1 := by
  classical
  let d : ℝ := dyadicDenominator k
  let b : ℕ := m478101_bound k
  have hd : 0 < d := m478101_dpos k
  have hb : (b : ℝ) = (k + 1 : ℝ) * d := by simp [b, d]
  change ∑ j : (Fin n → Fin (2 * b + 1)), _ = 1
  have hform (j : Fin n → Fin (2 * b + 1)) (i : Fin n) :
      d * ((m478101_pts n k j - y) i) = (j i : ℕ) + (-(b : ℝ) - d * y i) := by
    change d * (((j i : ℕ) - (b : ℝ)) / d - y i) = _
    field_simp [hd.ne']
    ring
  change (∑ j : (Fin n → Fin (2 * b + 1)), ∏ i : Fin n, m478101_w (d * (m478101_pts n k j - y) i)) = 1
  simp only [hform]
  rw [← show Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin (2 * b + 1)))) =
    (Finset.univ : Finset (Fin n → Fin (2 * b + 1))) by ext j; simp]
  rw [← Finset.prod_univ_sum
    (fun _ : Fin n => (Finset.univ : Finset (Fin (2 * b + 1))))
    (fun i j => m478101_w ((j : ℕ) + (-(b : ℝ) - d * y i)))]
  apply Finset.prod_eq_one
  intro i hi
  rw [Fin.sum_univ_eq_sum_range (fun j => m478101_w ((j : ℝ) + (-(b : ℝ) - d * y i)))
    (2 * b + 1), m478101_tsum]
  have h₁ : -(b : ℝ) - d * y i ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hy i)).1 hd.le
    rw [hb]
    nlinarith
  have h₂ : 1 ≤ ((2 * b + 1 : ℕ) : ℝ) + (-(b : ℝ) - d * y i) := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hy i)).2 hd.le
    push_cast
    rw [hb]
    nlinarith
  rw [Real.smoothTransition.zero_of_nonpos h₁, Real.smoothTransition.one_of_one_le h₂, sub_zero]
def m478101_rep (n : ℕ) (ρ : SmoothTest n) (x : Domain n) : L2 n :=
  ((ρ.continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
    (ρ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x))).toLp _

lemma m478101_rep_ae (n : ℕ) (ρ : SmoothTest n) (x : Domain n) :
    (m478101_rep n ρ x : Domain n → ℝ) =ᵐ[volume] fun y => ρ (x - y) :=
  MemLp.coeFn_toLp _

lemma m478101_pair (n : ℕ) (ρ : SmoothTest n) (f : L2 n) (x : Domain n) :
    convolution (ρ : Domain n → ℝ) (f : Domain n → ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ⟪m478101_rep n ρ x, f⟫_ℝ := by
  rw [L2.inner_def, convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards [m478101_rep_ae n ρ x] with y hy
  simp [hy, mul_comm]

def m478101_space (n k : ℕ) : Submodule ℝ (L2 n) :=
  Submodule.span ℝ (m478101_rep n (m478101_rho n k) '' lattice n k)

def m478101_V (n k : ℕ) : ClosedSubmodule ℝ (L2 n) :=
  ⟨(m478101_space n k).orthogonal, Submodule.isClosed_orthogonal _⟩

lemma m478101_V_mem (n k : ℕ) (f : L2 n) :
    f ∈ m478101_V n k ↔
      ∀ x ∈ lattice n k, convolution (m478101_rho n k : Domain n → ℝ)
        (f : Domain n → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume x = 0 := by
  change f ∈ (m478101_space n k).orthogonal ↔ _
  constructor
  · intro hf x hx
    rw [m478101_pair]
    exact (Submodule.mem_orthogonal _ _).mp hf _
      (Submodule.subset_span (by exact ⟨x, hx, rfl⟩))
  · intro hf
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      exact (m478101_pair n _ f x).symm.trans (hf x hx)
    | zero => simp
    | add u v hu hv ihu ihv => simp [inner_add_left, ihu, ihv]
    | smul a u hu ihu => simp [inner_smul_left, ihu]

-- The mass factor cancels the normalization of the evaluation representers.
def m478101_sample (n k : ℕ) (φ : Domain n → ℝ) : L2 n :=
  ∑ j : (Fin n → Fin (2 * m478101_bound k + 1)),
    (m478101_mass n k * φ (m478101_pts n k j)) •
      m478101_rep n (m478101_rho n k) (m478101_pts n k j)

lemma m478101_sample_mem (n k : ℕ) (φ : Domain n → ℝ) :
    m478101_sample n k φ ∈ m478101_space n k := by
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨_, m478101_pts_mem n k j, rfl⟩

lemma m478101_sample_ae (n k : ℕ) (φ : Domain n → ℝ) :
    (m478101_sample n k φ : Domain n → ℝ) =ᵐ[volume]
      fun y => ∑ j : (Fin n → Fin (2 * m478101_bound k + 1)),
        φ (m478101_pts n k j) * m478101_raw n k (m478101_pts n k j - y) := by
  classical
  unfold m478101_sample
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (j : Fin n → Fin (2 * m478101_bound k + 1)) :
      ((m478101_mass n k * φ (m478101_pts n k j)) •
          m478101_rep n (m478101_rho n k) (m478101_pts n k j) : L2 n) =ᵐ[volume]
        fun y => φ (m478101_pts n k j) * m478101_raw n k (m478101_pts n k j - y) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [m478101_rep_ae n (m478101_rho n k) (m478101_pts n k j)] with y hy
    simp only [Pi.smul_apply, hy, smul_eq_mul]
    change (m478101_mass n k * φ (m478101_pts n k j)) *
      ((m478101_mass n k)⁻¹ * m478101_raw n k (m478101_pts n k j - y)) = _
    field_simp [(m478101_mass_pos n k).ne']
  filter_upwards [Filter.eventually_all.mpr h] with y hy
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => hy j)

lemma m478101_radius_tendsto (n : ℕ) :
    Tendsto (fun k : ℕ => (n + 1 : ℝ) * (dyadicDenominator k : ℝ)⁻¹) atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hh (k : ℕ) : (n + 1 : ℝ) * (dyadicDenominator k : ℝ)⁻¹ =
      ((n + 1 : ℝ) * (2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) ^ k := by
    simp [dyadicDenominator, pow_succ, mul_assoc, mul_comm]
  simpa only [hh, mul_zero] using
    (tendsto_const_nhds (x := (n + 1 : ℝ) * (2 : ℝ)⁻¹)).mul hp

lemma m478101_coord_bound {n : ℕ} (x : Domain n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Real.le_sqrt (abs_nonneg _) (by positivity)]
  simpa only [Real.norm_eq_abs] using
    (Finset.single_le_sum (f := fun i : Fin n => ‖x.ofLp i‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))

lemma m478101_sample_error {n : ℕ} {φ : Domain n → ℝ} (hc : Continuous φ)
    (hφ : HasCompactSupport φ) :
    ∃ B : Set (Domain n), MeasurableSet B ∧ volume B < ∞ ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ y : Domain n,
        |(∑ j : (Fin n → Fin (2 * m478101_bound k + 1)),
          φ (m478101_pts n k j) * m478101_raw n k (m478101_pts n k j - y)) - φ y| ≤
          B.indicator (fun _ => ε) y := by
  classical
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport φ) from hφ).isBounded.subset_ball (0 : Domain n)
  let B := Metric.closedBall (0 : Domain n) (R + 1)
  refine ⟨B, Metric.isClosed_closedBall.measurableSet,
    (isCompact_closedBall _ _).measure_lt_top, ?_⟩
  intro ε hε
  have hu := Metric.uniformContinuous_iff.mp (hφ.uniformContinuous_of_continuous hc) ε hε
  obtain ⟨δ, hδ, hu⟩ := hu
  have hr := (m478101_radius_tendsto n).eventually_lt_const (show 0 < min δ 1 by positivity)
  have hk : ∀ᶠ k : ℕ in atTop, R + 1 ≤ (k + 1 : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (R + 1)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hh : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  filter_upwards [hr, hk] with k hr hk y
  have hrδ := lt_of_lt_of_le hr (min_le_left δ 1)
  have hr1 := lt_of_lt_of_le hr (min_le_right δ 1)
  let W := fun j : (Fin n → Fin (2 * m478101_bound k + 1)) =>
    m478101_raw n k (m478101_pts n k j - y)
  have hW (j) : 0 ≤ W j := m478101_raw_nonneg _ _ _
  have near (j) (hw : W j ≠ 0) :
      dist (m478101_pts n k j) y ≤ (n + 1 : ℝ) * (dyadicDenominator k : ℝ)⁻¹ := by
    simpa only [dist_eq_norm] using m478101_raw_radius hw
  change |(∑ j, φ (m478101_pts n k j) * W j) - φ y| ≤ _
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy]
    have hsum : ∑ j, W j = 1 :=
      m478101_partition n k y (fun i => (m478101_coord_bound y i).trans
        ((by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy : ‖y‖ ≤ R + 1).trans hk))
    have he (j) : |(φ (m478101_pts n k j) - φ y) * W j| ≤ ε * W j := by
      by_cases hw : W j = 0
      · simp [hw]
      · rw [abs_mul, abs_of_nonneg (hW j)]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.dist_eq] using (hu (lt_of_le_of_lt (near j hw) hrδ)).le) (hW j)
    calc
      _ = |∑ j, (φ (m478101_pts n k j) - φ y) * W j| := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ j, |(φ (m478101_pts n k j) - φ y) * W j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ε * W j := Finset.sum_le_sum (fun j _ => he j)
      _ = ε := by rw [← Finset.mul_sum, hsum, mul_one]
  · rw [Set.indicator_of_notMem hy]
    have hy' : R + 1 < dist y 0 := lt_of_not_ge hy
    have hzero : φ y = 0 := by
      by_contra hn
      have hh := hR (subset_tsupport _ hn)
      exact (not_lt_of_ge (by linarith : R ≤ dist y 0)) hh
    have ht (j) : φ (m478101_pts n k j) * W j = 0 := by
      by_contra hn
      have h₁ : φ (m478101_pts n k j) ≠ 0 := left_ne_zero_of_mul hn
      have h₂ : W j ≠ 0 := right_ne_zero_of_mul hn
      have h₃ : dist (m478101_pts n k j) 0 < R := hR (subset_tsupport _ h₁)
      have h₄ := dist_triangle y (m478101_pts n k j) 0
      rw [dist_comm y (m478101_pts n k j)] at h₄
      linarith [near j h₂]
    simp [hzero, ht]

lemma m478101_sample_tendsto {n : ℕ} {φ : Domain n → ℝ} (hc : Continuous φ)
    (hφ : HasCompactSupport φ) (g : L2 n) (hg : (g : Domain n → ℝ) =ᵐ[volume] φ) :
    Tendsto (fun k => m478101_sample n k φ) atTop (𝓝 g) := by
  obtain ⟨B, hB, hBv, h⟩ := m478101_sample_error hc hφ
  let b : L2 n := indicatorConstLp 2 hB hBv.ne (1 : ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (‖b‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [h δ hδ] with k hk
  rw [dist_eq_norm]
  have hb : (b : Domain n → ℝ) =ᵐ[volume] B.indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hh : ‖m478101_sample n k φ - g‖ ≤ ‖δ • b‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (m478101_sample n k φ) g, m478101_sample_ae n k φ,
      hg, Lp.coeFn_smul δ b, hb] with y hsub hsample hg hs hb
    simp only [hsub, Pi.sub_apply, hsample, hg, hs, Pi.smul_apply, hb, smul_eq_mul, Real.norm_eq_abs]
    have he := hk y
    by_cases hy : y ∈ B
    · simpa [Set.indicator_of_mem hy, abs_of_nonneg hδ.le] using he
    · simpa [Set.indicator_of_notMem hy] using he
  refine hh.trans_lt ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

lemma m478101_project_le (n k : ℕ) (f a : L2 n) (ha : a ∈ m478101_space n k) :
    ‖(m478101_V n k).toSubmodule.starProjection f‖ ≤ ‖f - a‖ := by
  let K := (m478101_V n k).toSubmodule
  have hz : K.starProjection a = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hw a ha
  have hnorm := mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le K)
    (norm_nonneg (f - a))
  rw [one_mul] at hnorm
  have h : ‖K.starProjection (f - a)‖ ≤ ‖f - a‖ :=
    (K.starProjection.le_opNorm _).trans hnorm
  simpa only [map_sub, hz, sub_zero, K] using h

lemma m478101_project_tendsto (n : ℕ) (f : L2 n) :
    Tendsto (fun k => (m478101_V n k).toSubmodule.starProjection f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd := Lp.dense_hasCompactSupport_contDiff (E := Domain n) (F := ℝ)
    (μ := volume) (p := 2) (by norm_num)
  obtain ⟨g, ⟨φ, hg, hφ, hc⟩, hfg⟩ :=
    Metric.mem_closure_iff.mp (hd f) (ε / 2) (by positivity)
  have ht := m478101_sample_tendsto hc.continuous hφ g hg
  filter_upwards [Metric.tendsto_nhds.mp ht (ε / 2) (by positivity)] with k hk
  rw [dist_zero_right]
  refine (m478101_project_le n k f _ (m478101_sample_mem n k φ)).trans_lt ?_
  rw [← dist_eq_norm]
  linarith [dist_triangle f g (m478101_sample n k φ),
    dist_comm (m478101_sample n k φ) g]

lemma m478101_weak (n : ℕ) (φ : SmoothTest n) :
    Tendsto (fun k => ∫ x, m478101_rho n k x * φ x ∂volume) atTop (𝓝 (φ 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hφ⟩ := Metric.continuousAt_iff.mp φ.continuous.continuousAt
    (ε / 2) (by positivity)
  filter_upwards [(m478101_radius_tendsto n).eventually_lt_const hδ] with k hk
  let ρ := m478101_rho n k
  have hn (x) : 0 ≤ ρ x :=
    mul_nonneg (inv_nonneg.mpr (m478101_mass_pos n k).le) (m478101_raw_nonneg n k x)
  have hρ : Integrable ρ volume :=
    ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport
  have hOne : ∫ x, ρ x ∂volume = 1 := by
    change (∫ x, (m478101_mass n k)⁻¹ * m478101_raw n k x ∂volume) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (m478101_mass_pos n k).ne'
  let u := fun x => ρ x * (φ x - φ 0)
  have hu : Integrable u volume := by
    apply (ρ.continuous.mul (φ.continuous.sub continuous_const)).integrable_of_hasCompactSupport
    exact ρ.hasCompactSupport.mul_right
  have hval :
      ∫ x, u x ∂volume = (∫ x, ρ x * φ x ∂volume) - φ 0 := by
    simp only [u, mul_sub]
    rw [integral_sub, integral_mul_const, hOne, one_mul]
    · exact (ρ.continuous.mul φ.continuous).integrable_of_hasCompactSupport
        ρ.hasCompactSupport.mul_right
    · exact hρ.mul_const _
  rw [Real.dist_eq, ← hval]
  refine abs_integral_le_integral_abs.trans_lt ?_
  have hpoint (x) : |u x| ≤ ρ x * (ε / 2) := by
    by_cases hx : ρ x = 0
    · simp [u, hx]
    · have hraw : m478101_raw n k x ≠ 0 := by
        intro h
        exact hx (by change (m478101_mass n k)⁻¹ * _ = 0; simp [h])
      have hnear : dist x 0 < δ := by
        rw [dist_zero_right]
        exact (m478101_raw_radius hraw).trans_lt hk
      rw [show |u x| = ρ x * |φ x - φ 0| by simp [u, abs_mul, abs_of_nonneg (hn x)]]
      apply mul_le_mul_of_nonneg_left _ (hn x)
      simpa only [Real.dist_eq] using (hφ hnear).le
  have hbound := integral_mono hu.abs (hρ.mul_const (ε / 2)) hpoint
  rw [integral_mul_const, hOne, one_mul] at hbound
  linarith

open scoped FourierTransform

abbrev m478101_CL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Domain n))

def m478101_mult (n : ℕ) (m : SchwartzMap (Domain n) ℂ) (f : m478101_CL2 n) :
    m478101_CL2 n := by
  let C := (SchwartzMap.seminorm ℂ 0 0) m
  have hC : 0 ≤ C := (norm_nonneg (m 0)).trans (m.norm_le_seminorm ℂ 0)
  have h : MemLp (fun x => m x * f x) 2 volume := by
    apply (Lp.memLp (C • f)).of_le
    · exact m.continuous.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable
    · filter_upwards [Lp.coeFn_smul C f] with x hx
      simp only [hx, Pi.smul_apply, norm_smul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (m.norm_le_seminorm ℂ x) (norm_nonneg _)
  exact h.toLp _

lemma m478101_mult_ae (n : ℕ) (m : SchwartzMap (Domain n) ℂ) (f : m478101_CL2 n) :
    (m478101_mult n m f : Domain n → ℂ) =ᵐ[volume] fun x => m x * f x := by
  unfold m478101_mult
  exact MemLp.coeFn_toLp _

lemma m478101_mult_continuous (n : ℕ) (m : SchwartzMap (Domain n) ℂ) :
    Continuous (m478101_mult n m) := by
  let C := (SchwartzMap.seminorm ℂ 0 0) m
  have hC : 0 ≤ C := (norm_nonneg (m 0)).trans (m.norm_le_seminorm ℂ 0)
  have hL : LipschitzWith ⟨C, hC⟩ (m478101_mult n m) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro f g
    simp only [dist_eq_norm]
    change ‖m478101_mult n m f - m478101_mult n m g‖ ≤ C * ‖f - g‖
    rw [← show ‖C • (f - g)‖ = C * ‖f - g‖ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (m478101_mult n m f) (m478101_mult n m g),
      m478101_mult_ae n m f, m478101_mult_ae n m g, Lp.coeFn_smul C (f - g),
      Lp.coeFn_sub f g] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, Pi.sub_apply, h₂, h₃, h₄, Pi.smul_apply, h₅, ← mul_sub, norm_mul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (m.norm_le_seminorm ℂ x) (norm_nonneg _)
  exact hL.continuous

lemma m478101_mult_dist (n : ℕ) (m : SchwartzMap (Domain n) ℂ) (f : m478101_CL2 n) :
    Lp.toTemperedDistribution (m478101_mult n m f) =
    TemperedDistribution.smulLeftCLM ℂ (m : Domain n → ℂ) (Lp.toTemperedDistribution f) := by
  ext u
  change (Lp.toTemperedDistribution (m478101_mult n m f)) u =
    (Lp.toTemperedDistribution f) (SchwartzMap.smulLeftCLM ℂ (m : Domain n → ℂ) u)
  simp only [Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply m.hasTemperateGrowth]
  apply integral_congr_ae
  filter_upwards [m478101_mult_ae n m f] with x hx
  simp only [hx, smul_eq_mul]
  ring

def m478101_fourierOp (n : ℕ) (m : SchwartzMap (Domain n) ℂ) (f : m478101_CL2 n) :
    m478101_CL2 n :=
  𝓕⁻ (m478101_mult n m (𝓕 f))

lemma m478101_fourierOp_continuous (n : ℕ) (m : SchwartzMap (Domain n) ℂ) :
    Continuous (m478101_fourierOp n m) := by
  let A := Lp.fourierTransformₗᵢ (Domain n) ℂ
  change Continuous (fun f => A.symm (m478101_mult n m (A f)))
  exact A.symm.continuous.comp ((m478101_mult_continuous n m).comp A.continuous)

lemma m478101_fourierOp_dist (n : ℕ) (m : SchwartzMap (Domain n) ℂ) (f : m478101_CL2 n) :
    Lp.toTemperedDistribution (m478101_fourierOp n m f) =
    TemperedDistribution.fourierMultiplierCLM ℂ (m : Domain n → ℂ) (Lp.toTemperedDistribution f) := by
  unfold m478101_fourierOp
  rw [← Lp.fourierInv_toTemperedDistribution_eq, m478101_mult_dist,
    ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourierMultiplierCLM_apply]

-- The Bessel weight times the Fourier transform of the kernel is still Schwartz.
lemma m478101_fourierOp_mem (n : ℕ) (m : SchwartzMap (Domain n) ℂ)
    (f : m478101_CL2 n) (s : ℝ) :
    TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution (m478101_fourierOp n m f)) := by
  let w : Domain n → ℂ := fun x => ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)
  have hw : w.HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Domain n) (s / 2))
  let m' := SchwartzMap.smulLeftCLM ℂ w m
  have hm' : (m' : Domain n → ℂ) = (m : Domain n → ℂ) * w := by
    rw [SchwartzMap.smulLeftCLM_apply hw]
    ext x
    exact mul_comm _ _
  refine ⟨m478101_fourierOp n m' f, ?_⟩
  rw [m478101_fourierOp_dist, m478101_fourierOp_dist]
  change TemperedDistribution.fourierMultiplierCLM ℂ w _ = _
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply m.hasTemperateGrowth hw, hm']

lemma m478101_conv_schwartz (n : ℕ) (r ψ : SchwartzMap (Domain n) ℂ) :
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) r ψ =
      SchwartzMap.fourierMultiplierCLM ℂ (𝓕 r : SchwartzMap (Domain n) ℂ) ψ := by
  let v := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) r ψ
  have hh : 𝓕 v = SchwartzMap.smulLeftCLM ℂ (𝓕 r : SchwartzMap (Domain n) ℂ) (𝓕 ψ) := by
    ext x
    have hv : (v : Domain n → ℂ) = convolution (r : Domain n → ℂ) (ψ : Domain n → ℂ)
        (ContinuousLinearMap.mul ℂ ℂ) volume := funext (SchwartzMap.convolution_apply _ _ _)
    change ((𝓕 v : SchwartzMap (Domain n) ℂ) : Domain n → ℂ) x = _
    rw [SchwartzMap.fourier_coe, hv, Real.fourier_mul_convolution_eq r.integrable ψ.integrable]
    rw [show ((SchwartzMap.smulLeftCLM ℂ (𝓕 r : SchwartzMap (Domain n) ℂ) (𝓕 ψ)) x) =
        (𝓕 r : SchwartzMap (Domain n) ℂ) x * (𝓕 ψ : SchwartzMap (Domain n) ℂ) x by
      exact congrFun (SchwartzMap.smulLeftCLM_apply
        (𝓕 r : SchwartzMap (Domain n) ℂ).hasTemperateGrowth (𝓕 ψ)) x]
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  rw [SchwartzMap.fourierMultiplierCLM_apply, ← hh]
  exact (FourierTransform.fourierInv_fourier_eq v).symm

lemma m478101_fourierOp_schwartz (n : ℕ) (r ψ : SchwartzMap (Domain n) ℂ) :
    m478101_fourierOp n (𝓕 r) (ψ.toLp 2 volume) =
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) r ψ).toLp 2 volume := by
  apply (LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (E := Domain n) (F := ℂ)
      (μ := volume) (p := 2)))
  change Lp.toTemperedDistribution _ = Lp.toTemperedDistribution _
  rw [m478101_fourierOp_dist, Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (𝓕 r : SchwartzMap (Domain n) ℂ).hasTemperateGrowth, m478101_conv_schwartz]

lemma m478101_conv_tendsto (n : ℕ) (r : SchwartzMap (Domain n) ℂ) (hr : HasCompactSupport r)
    (x : Domain n) :
    Continuous (fun f : m478101_CL2 n => convolution (r : Domain n → ℂ) (f : Domain n → ℂ)
      (ContinuousLinearMap.mul ℂ ℂ) volume x) := by
  let u := fun y => star (r (x - y))
  have hc : Continuous u := continuous_star.comp (r.continuous.comp (continuous_const.sub continuous_id))
  have hcomp : HasCompactSupport u := by
    have h := hr.comp_homeomorph (Homeomorph.subLeft x)
    refine HasCompactSupport.of_support_subset_isCompact h ?_
    intro y hy
    apply subset_tsupport
    intro hz
    exact hy (by change star (r (x - y)) = 0; rw [show r (x - y) = 0 from hz, star_zero])
  have hm : MemLp u 2 volume := hc.memLp_of_hasCompactSupport hcomp
  have he (f : m478101_CL2 n) :
      convolution (r : Domain n → ℂ) (f : Domain n → ℂ)
        (ContinuousLinearMap.mul ℂ ℂ) volume x = ⟪hm.toLp u, f⟫_ℂ := by
    rw [L2.inner_def, convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [hy]
    simp [u, mul_comm]
  simp_rw [he]
  exact continuous_const.inner continuous_id

lemma m478101_fourierOp_ae (n : ℕ) (r : SchwartzMap (Domain n) ℂ)
    (hr : HasCompactSupport r) (f : m478101_CL2 n) :
    (m478101_fourierOp n (𝓕 r) f : Domain n → ℂ) =ᵐ[volume]
      convolution (r : Domain n → ℂ) (f : Domain n → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume := by
  have hd : DenseRange (fun ψ : SchwartzMap (Domain n) ℂ => ψ.toLp 2 volume) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨seq, hseq, ht⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose ψ hψ using hseq
  have ht' : Tendsto (fun j => (ψ j).toLp 2 volume) atTop (𝓝 f) := by
    simpa only [hψ] using ht
  let a := fun j => m478101_fourierOp n (𝓕 r) ((ψ j).toLp 2 volume)
  let b := m478101_fourierOp n (𝓕 r) f
  have hab : Tendsto a atTop (𝓝 b) :=
    (m478101_fourierOp_continuous n (𝓕 r)).continuousAt.tendsto.comp ht'
  have hm : TendstoInMeasure volume (fun j x => a j x) atTop (fun x => b x) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun j => (Lp.memLp (a j)).aestronglyMeasurable) (Lp.memLp b).aestronglyMeasurable
    have he (j) : eLpNorm ((a j : Domain n → ℂ) - (b : Domain n → ℂ)) 2 volume = ‖a j - b‖ₑ := by
      rw [Lp.enorm_def]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (a j) b).symm
    simp_rw [he]
    have hs : Tendsto (fun j => a j - b) atTop (𝓝 0) := by
      simpa only [sub_self] using hab.sub (tendsto_const_nhds (x := b))
    simpa [Function.comp_def] using (continuous_enorm.tendsto (0 : m478101_CL2 n)).comp hs
  obtain ⟨seq', hmono, hae⟩ := hm.exists_seq_tendsto_ae
  have hcon (j) : (a j : Domain n → ℂ) =ᵐ[volume]
      convolution (r : Domain n → ℂ) (⇑((ψ j).toLp 2 volume))
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
    dsimp only [a]
    rw [m478101_fourierOp_schwartz]
    refine (SchwartzMap.coeFn_toLp _ _ _).trans (EventuallyEq.of_eq ?_)
    funext x
    rw [SchwartzMap.convolution_apply, convolution_eq_swap, convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp (ψ j) 2 volume] with y hy
    rw [hy]
  filter_upwards [hae, ae_all_iff.mpr hcon] with x hx hc
  apply tendsto_nhds_unique hx
  have hc' := (m478101_conv_tendsto n r hr x).continuousAt.tendsto.comp
    (ht'.comp hmono.tendsto_atTop)
  exact hc'.congr (fun i => (hc (seq' i)).symm)

lemma m478101_regularizes (n : ℕ) (ρ : SmoothTest n) (f : L2 n) (s : ℝ) :
    ∃ g : m478101_CL2 n, (fun x => Complex.ofReal
      (convolution (ρ : Domain n → ℝ) (f : Domain n → ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) volume x)) =ᵐ[volume] g ∧
      TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution g) := by
  let R : Domain n → ℂ := fun x => ρ x
  have hr : HasCompactSupport R := by
    refine HasCompactSupport.of_support_subset_isCompact ρ.hasCompactSupport ?_
    intro x hx
    apply subset_tsupport
    exact fun h => hx (by simp [R, h])
  have hR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R :=
    Complex.ofRealCLM.contDiff.comp ρ.contDiff
  let r := hr.toSchwartzMap hR
  let f' := Complex.ofRealCLM.compLp f
  refine ⟨m478101_fourierOp n (𝓕 r) f', ?_, m478101_fourierOp_mem n _ _ s⟩
  refine (EventuallyEq.of_eq (funext fun x => ?_)).trans (m478101_fourierOp_ae n r hr f').symm
  rw [convolution_eq_swap, convolution_eq_swap]
  have hρ' : MemLp (fun y => ρ (x - y)) 2 volume :=
    (ρ.continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
      (ρ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x))
  have hmul : Integrable (fun y => ρ (x - y) * f y) volume :=
    hρ'.integrable_mul (Lp.memLp f)
  change (Complex.ofRealCLM (∫ y, ρ (x - y) * f y ∂volume)) =
    ∫ y, r (x - y) * f' y ∂volume
  rw [← Complex.ofRealCLM.integral_comp_comm hmul]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with y hy
  change (↑(ρ (x - y) * f y) : ℂ) = (ρ (x - y) : ℂ) * f' y
  rw [Complex.ofReal_mul, hy]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_478101.main := by
  intro n s hs
  let hJ (k : ℕ) (f : L2 n) : Sobolev n s := by
    refine ⟨⟨convolution (m478101_rho n k : Domain n → ℝ) (f : Domain n → ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) volume, ?_⟩, ?_⟩
    · exact (m478101_rho n k).hasCompactSupport.continuous_convolution_left
        (ContinuousLinearMap.mul ℝ ℝ) (m478101_rho n k).continuous
        ((Lp.memLp f).locallyIntegrable (by norm_num))
    · exact m478101_regularizes n (m478101_rho n k) f s
  refine ⟨hJ, m478101_rho n, m478101_V n, m478101_weak n, ?_, ?_, m478101_project_tendsto n⟩
  · intro k f x
    rfl
  · intro k f
    exact m478101_V_mem n k f
