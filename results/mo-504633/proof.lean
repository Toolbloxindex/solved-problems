import OMAStatements.S_mo_504633

-- Credit: @Toolbloxindex

open MeasureTheory Metric
open scoped Pointwise

private theorem volume_affine_mo504633 {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) (ha : 0 ≤ a) :
    (volume ((fun x => a • x + v) '' K)).toReal = a ^ n * (volume K).toReal := by
  have heq : (fun x => a • x + v) '' K = v +ᵥ (a • K) := by
    rw [← Set.image_smul]
    change _ = (fun x : EuclideanSpace ℝ (Fin n) => v + x) '' ((fun x => a • x) '' K)
    rw [Set.image_image]
    simp only [add_comm]
  rw [heq, measure_vadd, Measure.addHaar_smul_of_nonneg volume ha, finrank_euclideanSpace,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha _)]

private theorem outer_dilation_mo504633 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n)} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hK : K ⊆ closedBall d R) :
    (fun x => (1 + r / R) • x + -((r / R) • d)) '' K ⊆ K + closedBall 0 r := by
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x - d‖ ≤ R := by
    simpa only [mem_closedBall, dist_eq_norm] using hK hx
  refine Set.mem_add.mpr ⟨x, hx, (r / R) • (x - d), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr hR.le)]
    calc
      (r / R) * ‖x - d‖ ≤ (r / R) * R := mul_le_mul_of_nonneg_left hxR (div_nonneg hr hR.le)
      _ = r := div_mul_cancel₀ _ hR.ne'
  · change x + (r / R) • (x - d) = (1 + r / R) • x + -((r / R) • d)
    rw [add_smul, one_smul, smul_sub]
    abel

private theorem inner_dilation_mo504633 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hK : Convex ℝ K) (hInner : closedBall c ρ ⊆ K) :
    K + closedBall 0 r ⊆ (fun x => (1 + r / ρ) • x + -((r / ρ) • c)) '' K := by
  intro z hz
  rcases Set.mem_add.mp hz with ⟨x, hx, b, hb, rfl⟩
  let t := r / ρ
  have ht : 0 < t := div_pos hr hρ
  have hs : 0 < 1 + t := by positivity
  have hi : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr hs.le
  have hp : c + t⁻¹ • b ∈ K := hInner (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht.le)]
    calc
      t⁻¹ * ‖b‖ ≤ t⁻¹ * r := mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp hb) (inv_nonneg.mpr ht.le)
      _ = ρ := by dsimp [t]; field_simp)
  have hsum : (1 + t)⁻¹ + t * (1 + t)⁻¹ = 1 := by
    calc
      _ = (1 + t) * (1 + t)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hs.ne'
  have hmul : (1 + t) * (t * (1 + t)⁻¹) = t := by
    rw [mul_left_comm, mul_inv_cancel₀ hs.ne', mul_one]
  refine ⟨(1 + t)⁻¹ • x + (t * (1 + t)⁻¹) • (c + t⁻¹ • b),
    hK hx hp hi (mul_nonneg ht.le hi) hsum, ?_⟩
  change (1 + t) • ((1 + t)⁻¹ • x + (t * (1 + t)⁻¹) • (c + t⁻¹ • b)) +
    -(t • c) = x + b
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
    hmul, smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hK hConv c d r ρ R hr hρ hR hInner hOuter
  dsimp only
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [closedBall_zero]
  have hlow := outer_dilation_mo504633 hr hR hOuter
  have hupp := inner_dilation_mo504633 hrpos hρ hConv hInner
  have hFatCompact : IsCompact (K + closedBall 0 r) := hK.add (isCompact_closedBall _ _)
  have hDilationCompact :
      IsCompact ((fun x => (1 + r / ρ) • x + -((r / ρ) • c)) '' K) :=
    hK.image (by fun_prop)
  have hL := ENNReal.toReal_mono (hFatCompact.measure_lt_top (μ := volume)).ne
    (measure_mono hlow)
  have hU := ENNReal.toReal_mono (hDilationCompact.measure_lt_top (μ := volume)).ne
    (measure_mono hupp)
  rw [volume_affine_mo504633 K _ _ (by positivity)] at hL
  rw [volume_affine_mo504633 K _ _ (by positivity)] at hU
  constructor
  · rw [sub_mul, one_mul]
    linarith only [hL]
  · rw [sub_mul, one_mul]
    linarith only [hU]
