module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import RandomizedMakespan1913.Defs

@[expose] public section

namespace RandomizedMakespan1913

/-!
# Piecewise Cap Flow, Explicit C^1 Transit Time, and Discrete Evolution

Formalizes the piecewise cap lower bound `G(u) = max(D u, min(e u, M))` and its
explicit `C^1` transit-time antiderivative `transitT z e M u` on `(z / D, ∞)`,
proving `HasDerivAt`, strict monotonicity, discrete step comparison, concavity
shift, threshold monotonicity, comparison against linear rates `C`, `D`, `e`,
and the discrete evolution lemma combining critical crossings and extra large jobs.
-/

noncomputable section

/-- Piecewise cap lower bound `G(u) = max(D u, min(e u, M))`. -/
def G_fn (e M u : ℝ) : ℝ := max (D_val * u) (min (e * u) M)

lemma D_val_pos : (0 : ℝ) < D_val := by unfold D_val; norm_num
lemma C_val_pos : (0 : ℝ) < C_val := by unfold C_val; norm_num
lemma c_val_pos : (0 : ℝ) < c_val := by unfold c_val; norm_num
lemma D_val_lt_C_val : D_val < C_val := by unfold D_val C_val; norm_num

lemma G_fn_mono {e M : ℝ} (he : 0 ≤ e) : Monotone (G_fn e M) := by
  intro u₁ u₂ hu
  unfold G_fn
  apply max_le_max
  · exact mul_le_mul_of_nonneg_left hu (le_of_lt D_val_pos)
  · exact min_le_min (mul_le_mul_of_nonneg_left hu he) le_rfl

lemma G_fn_ge_D (e M u : ℝ) : D_val * u ≤ G_fn e M u := le_max_left _ _

lemma G_fn_gt_z {z e M u : ℝ} (hu : z / D_val < u) : z < G_fn e M u := by
  have h1 : z < D_val * u := by
    rwa [div_lt_iff₀ D_val_pos, mul_comm] at hu
  exact lt_of_lt_of_le h1 (G_fn_ge_D e M u)

lemma G_fn_le_C {e M u : ℝ} (he : e ≤ C_val) (hu : 0 ≤ u) : G_fn e M u ≤ C_val * u := by
  unfold G_fn
  refine max_le ?_ ?_
  · exact mul_le_mul_of_nonneg_right (le_of_lt D_val_lt_C_val) hu
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right he hu)

lemma G_fn_eq_D {e M u : ℝ} (hM : M ≤ D_val * u) : G_fn e M u = D_val * u := by
  unfold G_fn
  exact max_eq_left ((min_le_right _ _).trans hM)

lemma G_fn_eq_M {e M u : ℝ} (h1 : M ≤ e * u) (h2 : D_val * u ≤ M) : G_fn e M u = M := by
  unfold G_fn
  rw [min_eq_right h1, max_eq_right h2]

lemma G_fn_eq_e {e M u : ℝ} (he : D_val ≤ e) (hu : 0 ≤ u) (h1 : e * u ≤ M) : G_fn e M u = e * u := by
  unfold G_fn
  rw [min_eq_left h1, max_eq_right (mul_le_mul_of_nonneg_right he hu)]

lemma G_fn_ge_M {e M u : ℝ} (h1 : M ≤ e * u) : M ≤ G_fn e M u := by
  unfold G_fn
  rw [min_eq_right h1]
  exact le_max_right _ _

/-- Explicit `C^1` transit-time function `T(u) = ∫ du / (G(u) - z)` on `(z / D, ∞)`. -/
def transitT (z e M u : ℝ) : ℝ :=
  if M ≤ D_val * u then
    (1 / D_val) * Real.log (D_val * u - z)
  else if M ≤ e * u then
    (1 / D_val) * Real.log (M - z) - (M / D_val - u) / (M - z)
  else
    (1 / D_val) * Real.log (M - z) - (M / D_val - M / e) / (M - z) +
      (1 / e) * (Real.log (e * u - z) - Real.log (M - z))

private def transitT_piece3 (z u : ℝ) : ℝ :=
  (1 / D_val) * Real.log (D_val * u - z)

private def transitT_piece2 (z M u : ℝ) : ℝ :=
  (1 / D_val) * Real.log (M - z) - (M / D_val - u) / (M - z)

private def transitT_piece1 (z e M u : ℝ) : ℝ :=
  (1 / D_val) * Real.log (M - z) - (M / D_val - M / e) / (M - z) +
    (1 / e) * (Real.log (e * u - z) - Real.log (M - z))

private lemma hasDerivAt_piece3 {z u : ℝ} (hu : z < D_val * u) :
    HasDerivAt (transitT_piece3 z) (1 / (D_val * u - z)) u := by
  unfold transitT_piece3
  have hne : D_val * u - z ≠ 0 := ne_of_gt (by linarith)
  have h1 : HasDerivAt (fun x => D_val * x - z) D_val u := by
    simpa using (hasDerivAt_id u |>.const_mul D_val).sub_const z
  have h2 : HasDerivAt (fun x => Real.log (D_val * x - z)) (D_val / (D_val * u - z)) u :=
    h1.log hne
  have h3 := h2.const_mul (1 / D_val)
  convert h3 using 1
  field_simp [ne_of_gt D_val_pos, hne]

private lemma hasDerivAt_piece2 {z M u : ℝ} (hMz : z < M) :
    HasDerivAt (transitT_piece2 z M) (1 / (M - z)) u := by
  unfold transitT_piece2
  have hne : M - z ≠ 0 := ne_of_gt (by linarith)
  have h1 : HasDerivAt (fun x => (M / D_val - x) / (M - z)) ((-1) / (M - z)) u := by
    have ha : HasDerivAt (fun x => M / D_val - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (M / D_val)
    exact ha.div_const (M - z)
  have h2 := (hasDerivAt_const u ((1 / D_val) * Real.log (M - z))).sub h1
  convert h2 using 1
  ring

private lemma hasDerivAt_piece1 {z e M u : ℝ} (he : 0 < e) (hu : z < e * u) :
    HasDerivAt (transitT_piece1 z e M) (1 / (e * u - z)) u := by
  unfold transitT_piece1
  have hne : e * u - z ≠ 0 := ne_of_gt (by linarith)
  have h1 : HasDerivAt (fun x => e * x - z) e u := by
    simpa using (hasDerivAt_id u |>.const_mul e).sub_const z
  have h2 : HasDerivAt (fun x => Real.log (e * x - z) - Real.log (M - z)) (e / (e * u - z)) u := by
    simpa using (h1.log hne).sub_const (Real.log (M - z))
  have h3 := (hasDerivAt_const u ((1 / D_val) * Real.log (M - z) - (M / D_val - M / e) / (M - z))).add
    (h2.const_mul (1 / e))
  convert h3 using 1
  field_simp [ne_of_gt he, hne]
  ring

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' u : ℝ}
    (hL : HasDerivWithinAt f f' (Set.Iic u) u)
    (hR : HasDerivWithinAt f f' (Set.Ici u) u) :
    HasDerivAt f f' u := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := u)]
  exact hL.union hR

/-- `transitT` is `C^1` on `(z / D, ∞)` with derivative `1 / (G_fn e M u - z)`. -/
theorem hasDerivAt_transitT {z e M u : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M)
    (hu : z / D_val < u) :
    HasDerivAt (transitT z e M) (1 / (G_fn e M u - z)) u := by
  have he_pos : 0 < e := lt_of_lt_of_le D_val_pos he
  have hDu_gt : z < D_val * u := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hu
  have hu_pos : 0 < u := by nlinarith [D_val_pos]
  have heu_gt : z < e * u := by nlinarith
  by_cases hgtD : M < D_val * u
  · rw [G_fn_eq_D (le_of_lt hgtD)]
    refine (hasDerivAt_piece3 hDu_gt).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (show M / D_val < u by rwa [div_lt_iff₀ D_val_pos, mul_comm])] with x hx
    have hDx : M ≤ D_val * x := by
      have := (div_lt_iff₀ D_val_pos).mp hx; linarith
    simp [transitT, transitT_piece3, hDx]
  by_cases heqD : M = D_val * u
  · rw [G_fn_eq_D (le_of_eq heqD), ← heqD]
    have hu_eq : u = M / D_val := by field_simp [ne_of_gt D_val_pos]; linarith
    apply hasDerivAt_of_Iic_Ici
    · by_cases heD : D_val = e
      · have hL : HasDerivWithinAt (transitT_piece1 z e M) (1 / (M - z)) (Set.Iic u) u := by
          convert (hasDerivAt_piece1 (M := M) he_pos heu_gt).hasDerivWithinAt (s := Set.Iic u) using 1
          rw [← heD, ← heqD]
        refine hL.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hxu_le : x ≤ u := hx
        by_cases hx_eq : M ≤ D_val * x
        · have hxu : x = u := by nlinarith [D_val_pos]
          subst hxu
          unfold transitT transitT_piece1
          simp only [le_of_eq heqD, ↓reduceIte]
          rw [← heD, ← heqD, sub_self, zero_div, sub_zero, sub_self, mul_zero, add_zero]
        · have hxe : ¬ M ≤ e * x := by rw [← heD]; exact hx_eq
          unfold transitT transitT_piece1
          simp only [hx_eq, hxe, ↓reduceIte]
      · have he_gt : D_val < e := lt_of_le_of_ne he heD
        have hM_lt_eu : M < e * u := by nlinarith
        have hL : HasDerivWithinAt (transitT_piece2 z M) (1 / (M - z)) (Set.Iic u) u :=
          (hasDerivAt_piece2 hMz).hasDerivWithinAt
        refine hL.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
        have hmem : Set.Ioi (M / e) ∈ nhds u :=
          Ioi_mem_nhds (by rwa [div_lt_iff₀ he_pos, mul_comm])
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx_gt hx_le
        have hxu_le : x ≤ u := hx_le
        have hx_eu : M ≤ e * x := by
          have := (div_lt_iff₀ he_pos).mp hx_gt; linarith
        by_cases hx_eq : M ≤ D_val * x
        · have hxu : x = u := by nlinarith [D_val_pos]
          subst hxu
          unfold transitT transitT_piece2
          simp only [le_of_eq heqD, ↓reduceIte]
          rw [← heqD, hu_eq, sub_self, zero_div, sub_zero]
        · unfold transitT transitT_piece2
          simp only [hx_eq, hx_eu, ↓reduceIte]
    · have hR : HasDerivWithinAt (transitT_piece3 z) (1 / (M - z)) (Set.Ici u) u := by
        have := (hasDerivAt_piece3 hDu_gt).hasDerivWithinAt (s := Set.Ici u)
        rwa [← heqD] at this
      refine hR.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hux_le : u ≤ x := hx
      have hDx : M ≤ D_val * x := by nlinarith [D_val_pos]
      unfold transitT transitT_piece3
      simp only [hDx, ↓reduceIte]
  have hltD : D_val * u < M := lt_of_le_of_ne (not_lt.mp hgtD) (Ne.symm heqD)
  by_cases hgte : M < e * u
  · rw [G_fn_eq_M (le_of_lt hgte) (le_of_lt hltD)]
    refine (hasDerivAt_piece2 hMz).congr_of_eventuallyEq ?_
    have h1 : Set.Iio (M / D_val) ∈ nhds u := Iio_mem_nhds (by rwa [lt_div_iff₀ D_val_pos, mul_comm])
    have h2 : Set.Ioi (M / e) ∈ nhds u := Ioi_mem_nhds (by rwa [div_lt_iff₀ he_pos, mul_comm])
    filter_upwards [Filter.inter_mem h1 h2] with x ⟨hx1, hx2⟩
    have hDx : ¬ M ≤ D_val * x := by
      have := (lt_div_iff₀ D_val_pos).mp hx1; linarith
    have hex : M ≤ e * x := by
      have := (div_lt_iff₀ he_pos).mp hx2; linarith
    unfold transitT transitT_piece2
    simp only [hDx, hex, ↓reduceIte]
  by_cases heqe : M = e * u
  · rw [G_fn_eq_M (le_of_eq heqe) (le_of_lt hltD)]
    have hu_eq : u = M / e := by field_simp [ne_of_gt he_pos]; linarith
    have h1 : Set.Iio (M / D_val) ∈ nhds u := Iio_mem_nhds (by rwa [lt_div_iff₀ D_val_pos, mul_comm])
    apply hasDerivAt_of_Iic_Ici
    · have hL : HasDerivWithinAt (transitT_piece1 z e M) (1 / (M - z)) (Set.Iic u) u := by
        convert (hasDerivAt_piece1 (M := M) he_pos heu_gt).hasDerivWithinAt (s := Set.Iic u) using 1
        rw [← heqe]
      refine hL.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx1 hx_le
      have hxu_le : x ≤ u := hx_le
      have hDx : ¬ M ≤ D_val * x := by
        have := (lt_div_iff₀ D_val_pos).mp hx1; linarith
      by_cases hex : M ≤ e * x
      · have hxu : x = u := by nlinarith
        subst hxu
        unfold transitT transitT_piece1
        simp only [hDx, le_of_eq heqe, ↓reduceIte]
        rw [← heqe, hu_eq, sub_self, mul_zero, add_zero]
      · unfold transitT transitT_piece1
        simp only [hDx, hex, ↓reduceIte]
    · have hR : HasDerivWithinAt (transitT_piece2 z M) (1 / (M - z)) (Set.Ici u) u :=
        (hasDerivAt_piece2 hMz).hasDerivWithinAt
      refine hR.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx1 hx_ge
      have hux_le : u ≤ x := hx_ge
      have hDx : ¬ M ≤ D_val * x := by
        have := (lt_div_iff₀ D_val_pos).mp hx1; linarith
      have hex : M ≤ e * x := by nlinarith
      unfold transitT transitT_piece2
      simp only [hDx, hex, ↓reduceIte]
  · have hlte : e * u < M := lt_of_le_of_ne (not_lt.mp hgte) (Ne.symm heqe)
    rw [G_fn_eq_e he (le_of_lt hu_pos) (le_of_lt hlte)]
    refine (hasDerivAt_piece1 (M := M) he_pos heu_gt).congr_of_eventuallyEq ?_
    have h1 : Set.Iio (M / D_val) ∈ nhds u := Iio_mem_nhds (by rwa [lt_div_iff₀ D_val_pos, mul_comm])
    have h2 : Set.Iio (M / e) ∈ nhds u := Iio_mem_nhds (by rwa [lt_div_iff₀ he_pos, mul_comm])
    filter_upwards [Filter.inter_mem h1 h2] with x ⟨hx1, hx2⟩
    have hDx : ¬ M ≤ D_val * x := by
      have := (lt_div_iff₀ D_val_pos).mp hx1; linarith
    have hex : ¬ M ≤ e * x := by
      have := (lt_div_iff₀ he_pos).mp hx2; linarith
    unfold transitT transitT_piece1
    simp only [hDx, hex, ↓reduceIte]

lemma continuousOn_transitT {z e M u₁ u₂ : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M)
    (hu₁ : z / D_val < u₁) :
    ContinuousOn (transitT z e M) (Set.Icc u₁ u₂) := fun _ hx =>
  (hasDerivAt_transitT hz he hMz (lt_of_lt_of_le hu₁ hx.1)).continuousAt.continuousWithinAt

/-- Strict monotonicity of `transitT` on `(z / D, ∞)`. -/
theorem transitT_strictMono {z e M : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M) :
    StrictMonoOn (transitT z e M) (Set.Ioi (z / D_val)) := by
  intro u₁ hu₁ u₂ _hu₂ hlt
  have hcont : ContinuousOn (transitT z e M) (Set.Icc u₁ u₂) := continuousOn_transitT hz he hMz hu₁
  have hderiv : ∀ x ∈ Set.Ioo u₁ u₂,
      HasDerivAt (transitT z e M) (1 / (G_fn e M x - z)) x :=
    fun x hx => hasDerivAt_transitT hz he hMz (lt_trans hu₁ hx.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (transitT z e M) (fun x => 1 / (G_fn e M x - z))
    hlt hcont hderiv
  have hpos : 0 < 1 / (G_fn e M c - z) := by
    apply div_pos one_pos
    linarith [G_fn_gt_z (z := z) (e := e) (M := M) (lt_trans hu₁ hc.1)]
  rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hpos
  linarith

theorem transitT_mono {z e M : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M)
    {u₁ u₂ : ℝ} (hu₁ : z / D_val < u₁) (hle : u₁ ≤ u₂) :
    transitT z e M u₁ ≤ transitT z e M u₂ :=
  (transitT_strictMono hz he hMz).monotoneOn hu₁ (lt_of_lt_of_le hu₁ hle) hle

/-- Discrete step inequality: `T(u₂) - T(u₁) ≥ (u₂ - u₁) / (G(u₂) - z)`. -/
theorem transitT_step_ge {z e M u₁ u₂ : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M)
    (hu₁ : z / D_val < u₁) (hle : u₁ ≤ u₂) :
    (u₂ - u₁) / (G_fn e M u₂ - z) ≤ transitT z e M u₂ - transitT z e M u₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont := continuousOn_transitT hz he hMz hu₁ (u₂ := u₂)
  have hderiv : ∀ x ∈ Set.Ioo u₁ u₂,
      HasDerivAt (transitT z e M) (1 / (G_fn e M x - z)) x :=
    fun x hx => hasDerivAt_transitT hz he hMz (lt_trans hu₁ hx.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (transitT z e M) (fun x => 1 / (G_fn e M x - z))
    hlt hcont hderiv
  have hG_le : G_fn e M c ≤ G_fn e M u₂ := G_fn_mono (le_of_lt (lt_of_lt_of_le D_val_pos he)) (le_of_lt hc.2)
  have hGc_pos : 0 < G_fn e M c - z := by linarith [G_fn_gt_z (z := z) (e := e) (M := M) (lt_trans hu₁ hc.1)]
  have hGu₂_pos : 0 < G_fn e M u₂ - z := by linarith
  have hinv : 1 / (G_fn e M u₂ - z) ≤ 1 / (G_fn e M c - z) :=
    one_div_le_one_div_of_le hGc_pos (by linarith)
  rw [hslope] at hinv
  have hmul := mul_le_mul_of_nonneg_right hinv (le_of_lt (sub_pos.mpr hlt))
  rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt)), one_div_mul_eq_div] at hmul
  exact hmul

/-- Concavity shift inequality: `T(u₂ + Δ) - T(u₁ + Δ) ≤ T(u₂) - T(u₁)` for `Δ ≥ 0`. -/
theorem transitT_shift_le {z e M u₁ u₂ Δ : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M)
    (hu₁ : z / D_val < u₁) (hle : u₁ ≤ u₂) (hΔ : 0 ≤ Δ) :
    transitT z e M (u₂ + Δ) - transitT z e M (u₁ + Δ) ≤ transitT z e M u₂ - transitT z e M u₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  let f : ℝ → ℝ := fun x => transitT z e M (x + Δ) - transitT z e M x
  have hderiv : ∀ x ∈ Set.Icc u₁ u₂,
      HasDerivAt f (1 / (G_fn e M (x + Δ) - z) - 1 / (G_fn e M x - z)) x := by
    intro x hx
    have hx_gt : z / D_val < x := lt_of_lt_of_le hu₁ hx.1
    have h1 := (hasDerivAt_transitT hz he hMz (by linarith : z / D_val < x + Δ)).comp x
      ((hasDerivAt_id x).add_const Δ)
    simp only [mul_one] at h1
    exact h1.sub (hasDerivAt_transitT hz he hMz hx_gt)
  have hcont : ContinuousOn f (Set.Icc u₁ u₂) := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
    (fun x => 1 / (G_fn e M (x + Δ) - z) - 1 / (G_fn e M x - z)) hlt hcont
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hGc_pos : 0 < G_fn e M c - z := by linarith [G_fn_gt_z (z := z) (e := e) (M := M) (lt_trans hu₁ hc.1)]
  have hG_le : G_fn e M c ≤ G_fn e M (c + Δ) :=
    G_fn_mono (le_of_lt (lt_of_lt_of_le D_val_pos he)) (by linarith)
  have hnonpos : (f u₂ - f u₁) / (u₂ - u₁) ≤ 0 := by
    rw [← hslope]
    have := one_div_le_one_div_of_le hGc_pos (show G_fn e M c - z ≤ G_fn e M (c + Δ) - z by linarith)
    linarith
  have hf_le : f u₂ ≤ f u₁ := by
    have := mul_nonpos_of_nonpos_of_nonneg hnonpos (le_of_lt (sub_pos.mpr hlt))
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))] at this
    linarith
  dsimp only [f] at hf_le
  linarith

/-- Threshold monotonicity: increasing `z` from `y` to `y₀` increases `T(u₂) - T(u₁)`. -/
theorem transitT_z_mono {y y₀ e M u₁ u₂ : ℝ} (hy : 0 < y) (hyy₀ : y ≤ y₀) (he : D_val ≤ e)
    (hMy₀ : y₀ < M) (hu₁ : y₀ / D_val < u₁) (hle : u₁ ≤ u₂) :
    transitT y e M u₂ - transitT y e M u₁ ≤ transitT y₀ e M u₂ - transitT y₀ e M u₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hy₀ : 0 < y₀ := lt_of_lt_of_le hy hyy₀
  have hMy : y < M := lt_of_le_of_lt hyy₀ hMy₀
  have hu₁y : y / D_val < u₁ := lt_of_le_of_lt (div_le_div_of_nonneg_right hyy₀ (le_of_lt D_val_pos)) hu₁
  let f : ℝ → ℝ := fun x => transitT y₀ e M x - transitT y e M x
  have hderiv : ∀ x ∈ Set.Icc u₁ u₂,
      HasDerivAt f (1 / (G_fn e M x - y₀) - 1 / (G_fn e M x - y)) x := fun x hx =>
    (hasDerivAt_transitT hy₀ he hMy₀ (lt_of_lt_of_le hu₁ hx.1)).sub
      (hasDerivAt_transitT hy he hMy (lt_of_lt_of_le hu₁y hx.1))
  have hcont : ContinuousOn f (Set.Icc u₁ u₂) := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
    (fun x => 1 / (G_fn e M x - y₀) - 1 / (G_fn e M x - y)) hlt hcont
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hpos : 0 < G_fn e M c - y₀ := by linarith [G_fn_gt_z (z := y₀) (e := e) (M := M) (lt_trans hu₁ hc.1)]
  have hnonneg : 0 ≤ (f u₂ - f u₁) / (u₂ - u₁) := by
    rw [← hslope]
    have := one_div_le_one_div_of_le hpos (show G_fn e M c - y₀ ≤ G_fn e M c - y by linarith)
    linarith
  have hf_ge : f u₁ ≤ f u₂ := by
    have := mul_nonneg hnonneg (le_of_lt (sub_pos.mpr hlt))
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))] at this
    linarith
  dsimp only [f] at hf_ge
  linarith

/-- Comparison with upper linear rate `C`: `T(u₂) - T(u₁) ≥ (1/C) log((C u₂ - y)/(C u₁ - y))`. -/
theorem transitT_ge_linear_C {y e M u₁ u₂ : ℝ} (hy : 0 < y) (he : D_val ≤ e) (heC : e ≤ C_val)
    (hMy : y < M) (hu₁ : y / D_val < u₁) (hle : u₁ ≤ u₂) :
    (1 / C_val) * Real.log ((C_val * u₂ - y) / (C_val * u₁ - y)) ≤
      transitT y e M u₂ - transitT y e M u₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hpos : 0 < C_val * u₁ - y := by
      have : y < D_val * u₁ := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hu₁
      have hu1_pos : 0 < u₁ := by nlinarith [D_val_pos]
      nlinarith [D_val_lt_C_val]
    rw [div_self (ne_of_gt hpos), Real.log_one, mul_zero, sub_self]
  have hu₁_pos : 0 < u₁ := lt_trans (div_pos hy D_val_pos) hu₁
  have hCu1 : 0 < C_val * u₁ - y := by
    have : y < D_val * u₁ := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hu₁
    nlinarith [D_val_lt_C_val]
  have hCu2 : 0 < C_val * u₂ - y := by nlinarith [C_val_pos]
  let f : ℝ → ℝ := fun x => transitT y e M x - (1 / C_val) * Real.log (C_val * x - y)
  have hderiv : ∀ x ∈ Set.Icc u₁ u₂,
      HasDerivAt f (1 / (G_fn e M x - y) - 1 / (C_val * x - y)) x := by
    intro x hx
    have hx_gt : y / D_val < x := lt_of_lt_of_le hu₁ hx.1
    have hx_pos : 0 < x := lt_of_lt_of_le hu₁_pos hx.1
    have hCx : C_val * x - y ≠ 0 := ne_of_gt (by nlinarith [C_val_pos, hx.1])
    have hlog : HasDerivAt (fun t => (1 / C_val) * Real.log (C_val * t - y)) (1 / (C_val * x - y)) x := by
      have h1 : HasDerivAt (fun t => C_val * t - y) C_val x := by
        simpa using (hasDerivAt_id x |>.const_mul C_val).sub_const y
      have h2 := (h1.log hCx).const_mul (1 / C_val)
      convert h2 using 1
      field_simp [ne_of_gt C_val_pos, hCx]
    exact (hasDerivAt_transitT hy he hMy hx_gt).sub hlog
  have hcont : ContinuousOn f (Set.Icc u₁ u₂) := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
    (fun x => 1 / (G_fn e M x - y) - 1 / (C_val * x - y)) hlt hcont
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hc_pos : 0 < c := lt_trans hu₁_pos hc.1
  have hGc_pos : 0 < G_fn e M c - y := by linarith [G_fn_gt_z (z := y) (e := e) (M := M) (lt_trans hu₁ hc.1)]
  have hGc_le : G_fn e M c ≤ C_val * c := G_fn_le_C heC (le_of_lt hc_pos)
  have hnonneg : 0 ≤ (f u₂ - f u₁) / (u₂ - u₁) := by
    rw [← hslope]
    have := one_div_le_one_div_of_le hGc_pos (show G_fn e M c - y ≤ C_val * c - y by linarith)
    linarith
  have hf_ge : f u₁ ≤ f u₂ := by
    have := mul_nonneg hnonneg (le_of_lt (sub_pos.mpr hlt))
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))] at this
    linarith
  dsimp only [f] at hf_ge
  rw [Real.log_div (ne_of_gt hCu2) (ne_of_gt hCu1)]
  linarith

/-- Comparison with lower linear rate `D` (holds everywhere on `(z / D, ∞)`!). -/
theorem transitT_le_linear_D {z e M u₁ u₂ : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M)
    (hu₁ : z / D_val < u₁) (hle : u₁ ≤ u₂) :
    transitT z e M u₂ - transitT z e M u₁ ≤
      (1 / D_val) * Real.log ((D_val * u₂ - z) / (D_val * u₁ - z)) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hpos : 0 < D_val * u₁ - z := by
      have : z < D_val * u₁ := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hu₁
      linarith
    rw [div_self (ne_of_gt hpos), Real.log_one, mul_zero, sub_self]
  have hDu1 : 0 < D_val * u₁ - z := by
    have : z < D_val * u₁ := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hu₁
    linarith
  have hDu2 : 0 < D_val * u₂ - z := by nlinarith [D_val_pos]
  let f : ℝ → ℝ := fun x => (1 / D_val) * Real.log (D_val * x - z) - transitT z e M x
  have hderiv : ∀ x ∈ Set.Icc u₁ u₂,
      HasDerivAt f (1 / (D_val * x - z) - 1 / (G_fn e M x - z)) x := by
    intro x hx
    have hx_gt : z / D_val < x := lt_of_lt_of_le hu₁ hx.1
    have hDx : z < D_val * x := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hx_gt
    exact (hasDerivAt_piece3 hDx).sub (hasDerivAt_transitT hz he hMz hx_gt)
  have hcont : ContinuousOn f (Set.Icc u₁ u₂) := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
    (fun x => 1 / (D_val * x - z) - 1 / (G_fn e M x - z)) hlt hcont
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hDc_pos : 0 < D_val * c - z := by
    have hDu1' : z < D_val * u₁ := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hu₁
    nlinarith [D_val_pos, hc.1]
  have hnonneg : 0 ≤ (f u₂ - f u₁) / (u₂ - u₁) := by
    rw [← hslope]
    have := one_div_le_one_div_of_le hDc_pos (show D_val * c - z ≤ G_fn e M c - z by linarith [G_fn_ge_D e M c])
    linarith
  have hf_ge : f u₁ ≤ f u₂ := by
    have := mul_nonneg hnonneg (le_of_lt (sub_pos.mpr hlt))
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))] at this
    linarith
  dsimp only [f] at hf_ge
  rw [Real.log_div (ne_of_gt hDu2) (ne_of_gt hDu1)]
  linarith

/-- Comparison with constant cap `M` on `[M / e, ∞)`: `T(u₂) - T(u₁) ≤ (u₂ - u₁) / (M - z)`. -/
theorem transitT_le_cap_M {z e M u₁ u₂ : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M)
    (hu₁ : z / D_val < u₁) (hMe : M ≤ e * u₁) (hle : u₁ ≤ u₂) :
    transitT z e M u₂ - transitT z e M u₁ ≤ (u₂ - u₁) / (M - z) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont := continuousOn_transitT hz he hMz hu₁ (u₂ := u₂)
  have hderiv : ∀ x ∈ Set.Ioo u₁ u₂,
      HasDerivAt (transitT z e M) (1 / (G_fn e M x - z)) x :=
    fun x hx => hasDerivAt_transitT hz he hMz (lt_trans hu₁ hx.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (transitT z e M) (fun x => 1 / (G_fn e M x - z))
    hlt hcont hderiv
  have he_pos : 0 < e := lt_of_lt_of_le D_val_pos he
  have hM_le_Gc : M ≤ G_fn e M c := G_fn_ge_M (by nlinarith [hc.1])
  have hinv : 1 / (G_fn e M c - z) ≤ 1 / (M - z) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [hslope] at hinv
  have hmul := mul_le_mul_of_nonneg_right hinv (le_of_lt (sub_pos.mpr hlt))
  rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt)), one_div_mul_eq_div] at hmul
  exact hmul

/-- Exact formula in regime 1 (`u₁ ≤ u₂ ≤ M / e`): `T(u₂) - T(u₁) = (1/e) log((e u₂ - z)/(e u₁ - z))`. -/
theorem transitT_eq_linear_e {z e M u₁ u₂ : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M)
    (hu₁ : z / D_val < u₁) (hle : u₁ ≤ u₂) (hu₂ : e * u₂ ≤ M) :
    transitT z e M u₂ - transitT z e M u₁ =
      (1 / e) * Real.log ((e * u₂ - z) / (e * u₁ - z)) := by
  have he_pos : 0 < e := lt_of_lt_of_le D_val_pos he
  have hu₁_pos : 0 < u₁ := lt_trans (div_pos hz D_val_pos) hu₁
  have hDu1 : z < D_val * u₁ := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hu₁
  have heu1 : 0 < e * u₁ - z := by nlinarith
  have heu2 : 0 < e * u₂ - z := by nlinarith
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [div_self (ne_of_gt heu1), Real.log_one, mul_zero, sub_self]
  let f : ℝ → ℝ := fun x => transitT z e M x - (1 / e) * Real.log (e * x - z)
  have hderiv : ∀ x ∈ Set.Ioo u₁ u₂, HasDerivAt f 0 x := by
    intro x hx
    have hx_gt : z / D_val < x := lt_trans hu₁ hx.1
    have hx_pos : 0 < x := lt_trans hu₁_pos hx.1
    have hex_le : e * x ≤ M := by nlinarith [hx.2]
    have hex_gt : z < e * x := by nlinarith [hx.1]
    have hT := hasDerivAt_transitT hz he hMz hx_gt
    rw [G_fn_eq_e he (le_of_lt hx_pos) hex_le] at hT
    have hlog : HasDerivAt (fun t => (1 / e) * Real.log (e * t - z)) (1 / (e * x - z)) x := by
      have h1 : HasDerivAt (fun t => e * t - z) e x := by
        simpa using (hasDerivAt_id x |>.const_mul e).sub_const z
      have h2 := (h1.log (ne_of_gt (by linarith))).const_mul (1 / e)
      convert h2 using 1
      field_simp [ne_of_gt he_pos, ne_of_gt (by linarith : 0 < e * x - z)]
    have hsub := hT.sub hlog
    rw [sub_self] at hsub
    exact hsub
  have hcont : ContinuousOn f (Set.Icc u₁ u₂) := by
    refine (continuousOn_transitT hz he hMz hu₁).sub ?_
    intro x hx
    have hcx : e * x - z ≠ 0 := ne_of_gt (by nlinarith [hx.1])
    have hc1 : ContinuousAt (fun t => e * t - z) x := (continuousAt_const.mul continuousAt_id).sub continuousAt_const
    exact (continuousAt_const.mul (hc1.log hcx)).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hderiv
  have hfeq : f u₂ = f u₁ := by
    have h0 : (f u₂ - f u₁) / (u₂ - u₁) = 0 := hslope.symm
    have := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt (sub_pos.mpr hlt))
    linarith
  dsimp only [f] at hfeq
  rw [Real.log_div (ne_of_gt heu2) (ne_of_gt heu1)]
  linarith

/-- Discrete evolution theorem combining critical crossings and distinct extra large jobs. -/
theorem lem_evolution {z e M : ℝ} (hz : 0 < z) (he : D_val ≤ e) (hMz : z < M)
    {m N : ℕ} (hm : 0 < m)
    (F : ℕ → ℝ) (C_steps L_steps : Finset (Fin N)) (hdisj : Disjoint C_steps L_steps)
    {w₀ Δ₀ : ℝ} (hw₀ : z / D_val < w₀) (hΔ₀ : 0 ≤ Δ₀)
    (hinit : w₀ + Δ₀ ≤ F 0)
    (hC : ∀ k : Fin N, k ∈ C_steps →
      F k.1 ≤ F (k.1 + 1) ∧
      (z / D_val < F k.1 → transitT z e M (F k.1) + 1 / (m : ℝ) ≤ transitT z e M (F (k.1 + 1))))
    (hL : ∀ k : Fin N, k ∈ L_steps → F k.1 + 1 / (2 * (m : ℝ)) ≤ F (k.1 + 1))
    (hmono : ∀ k : Fin N, F k.1 ≤ F (k.1 + 1)) :
    w₀ + Δ₀ + (L_steps.card : ℝ) / (2 * (m : ℝ)) ≤ F N ∧
    transitT z e M w₀ + (C_steps.card : ℝ) / (m : ℝ) ≤
      transitT z e M (F N - Δ₀ - (L_steps.card : ℝ) / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  -- Prove by induction on n ≤ N for prefixes of C_steps and L_steps
  suffices hind : ∀ n : ℕ, (hn : n ≤ N) →
      let Cn := C_steps.filter (fun k : Fin N => k.1 < n)
      let Ln := L_steps.filter (fun k : Fin N => k.1 < n)
      let Δn := Δ₀ + (Ln.card : ℝ) / (2 * (m : ℝ))
      w₀ + Δn ≤ F n ∧ transitT z e M w₀ + (Cn.card : ℝ) / (m : ℝ) ≤ transitT z e M (F n - Δn) by
    have hN := hind N le_rfl
    have hCN : C_steps.filter (fun k : Fin N => k.1 < N) = C_steps :=
      Finset.filter_true_of_mem (fun k _ => k.2)
    have hLN : L_steps.filter (fun k : Fin N => k.1 < N) = L_steps :=
      Finset.filter_true_of_mem (fun k _ => k.2)
    rw [hCN, hLN] at hN
    exact ⟨by linarith [hN.1], by rw [sub_sub]; exact hN.2⟩
  intro n
  induction n with
  | zero =>
    intro _
    have hC0 : (C_steps.filter (fun k : Fin N => k.1 < 0)).card = 0 := by simp
    have hL0 : (L_steps.filter (fun k : Fin N => k.1 < 0)).card = 0 := by simp
    simp only [hC0, hL0, Nat.cast_zero, zero_div, add_zero]
    refine ⟨hinit, transitT_mono hz he hMz hw₀ (by linarith)⟩
  | succ n ih =>
    intro hn
    have hn' : n ≤ N := Nat.le_of_succ_le hn
    obtain ⟨hFn, hTn⟩ := ih hn'
    let kn : Fin N := ⟨n, hn⟩
    let Cn := C_steps.filter (fun k : Fin N => k.1 < n)
    let Ln := L_steps.filter (fun k : Fin N => k.1 < n)
    let Cns := C_steps.filter (fun k : Fin N => k.1 < n + 1)
    let Lns := L_steps.filter (fun k : Fin N => k.1 < n + 1)
    have hC_step : Cns.card = Cn.card + if kn ∈ C_steps then 1 else 0 := by
      by_cases hk : kn ∈ C_steps
      · have heq : Cns = insert kn Cn := by
          ext k; simp only [Cns, Cn, Finset.mem_filter, Finset.mem_insert, kn]
          constructor
          · rintro ⟨hkC, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact Or.inr ⟨hkC, h1⟩
            · exact Or.inl (Fin.ext h2)
          · rintro (rfl | ⟨hkC, hlt⟩)
            · exact ⟨hk, Nat.lt_succ_self n⟩
            · exact ⟨hkC, Nat.lt_succ_of_lt hlt⟩
        have hnot : kn ∉ Cn := by simp [Cn, kn]
        rw [heq, Finset.card_insert_of_notMem hnot]
        simp only [hk, ↓reduceIte]
      · have heq : Cns = Cn := by
          ext k; simp only [Cns, Cn, Finset.mem_filter]
          constructor
          · rintro ⟨hkC, hlt⟩
            refine ⟨hkC, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact h1
            · exact absurd (show kn ∈ C_steps by convert hkC; exact Fin.ext h2.symm) hk
          · rintro ⟨hkC, hlt⟩; exact ⟨hkC, Nat.lt_succ_of_lt hlt⟩
        rw [heq]
        simp only [hk, ↓reduceIte, add_zero]
    have hL_step : Lns.card = Ln.card + if kn ∈ L_steps then 1 else 0 := by
      by_cases hk : kn ∈ L_steps
      · have heq : Lns = insert kn Ln := by
          ext k; simp only [Lns, Ln, Finset.mem_filter, Finset.mem_insert, kn]
          constructor
          · rintro ⟨hkL, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact Or.inr ⟨hkL, h1⟩
            · exact Or.inl (Fin.ext h2)
          · rintro (rfl | ⟨hkL, hlt⟩)
            · exact ⟨hk, Nat.lt_succ_self n⟩
            · exact ⟨hkL, Nat.lt_succ_of_lt hlt⟩
        have hnot : kn ∉ Ln := by simp [Ln, kn]
        rw [heq, Finset.card_insert_of_notMem hnot]
        simp only [hk, ↓reduceIte]
      · have heq : Lns = Ln := by
          ext k; simp only [Lns, Ln, Finset.mem_filter]
          constructor
          · rintro ⟨hkL, hlt⟩
            refine ⟨hkL, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact h1
            · exact absurd (show kn ∈ L_steps by convert hkL; exact Fin.ext h2.symm) hk
          · rintro ⟨hkL, hlt⟩; exact ⟨hkL, Nat.lt_succ_of_lt hlt⟩
        rw [heq]
        simp only [hk, ↓reduceIte, add_zero]
    have hΔn_nn : 0 ≤ Δ₀ + (Ln.card : ℝ) / (2 * (m : ℝ)) := by positivity
    have hun_gt : z / D_val < F n - (Δ₀ + (Ln.card : ℝ) / (2 * (m : ℝ))) := by linarith
    by_cases hkC : kn ∈ C_steps
    · have hkL : kn ∉ L_steps := Finset.disjoint_left.mp hdisj hkC
      have hC_card : (Cns.card : ℝ) = (Cn.card : ℝ) + 1 := by
        rw [hC_step]; simp only [hkC, ↓reduceIte]; push_cast; ring
      have hL_card : (Lns.card : ℝ) = (Ln.card : ℝ) := by
        rw [hL_step]; simp only [hkL, ↓reduceIte, add_zero]
      obtain ⟨hF_le, hT_step⟩ := hC kn hkC
      have hFn_gt : z / D_val < F n := by linarith
      have hT_inc : transitT z e M (F n) + 1 / (m : ℝ) ≤ transitT z e M (F (n + 1)) := hT_step hFn_gt
      set Δn := Δ₀ + (Ln.card : ℝ) / (2 * (m : ℝ))
      have hshift := transitT_shift_le hz he hMz hun_gt (show F n - Δn ≤ F (n + 1) - Δn by linarith) hΔn_nn
      have h1 : F n - Δn + Δn = F n := by ring
      have h2 : F (n + 1) - Δn + Δn = F (n + 1) := by ring
      rw [h1, h2] at hshift
      change w₀ + (Δ₀ + (Lns.card : ℝ) / (2 * (m : ℝ))) ≤ F (n + 1) ∧
        transitT z e M w₀ + (Cns.card : ℝ) / (m : ℝ) ≤
          transitT z e M (F (n + 1) - (Δ₀ + (Lns.card : ℝ) / (2 * (m : ℝ))))
      rw [hC_card, hL_card]
      refine ⟨by linarith, ?_⟩
      have hdiv : ((Cn.card : ℝ) + 1) / (m : ℝ) = (Cn.card : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by ring
      rw [hdiv]
      linarith
    · by_cases hkL : kn ∈ L_steps
      · have hC_card : (Cns.card : ℝ) = (Cn.card : ℝ) := by
          rw [hC_step]; simp only [hkC, ↓reduceIte, add_zero]
        have hL_card : (Lns.card : ℝ) = (Ln.card : ℝ) + 1 := by
          rw [hL_step]; simp only [hkL, ↓reduceIte]; push_cast; ring
        have hF_inc : F n + 1 / (2 * (m : ℝ)) ≤ F (n + 1) := hL kn hkL
        change w₀ + (Δ₀ + (Lns.card : ℝ) / (2 * (m : ℝ))) ≤ F (n + 1) ∧
          transitT z e M w₀ + (Cns.card : ℝ) / (m : ℝ) ≤
            transitT z e M (F (n + 1) - (Δ₀ + (Lns.card : ℝ) / (2 * (m : ℝ))))
        rw [hC_card, hL_card]
        have hdiv : ((Ln.card : ℝ) + 1) / (2 * (m : ℝ)) =
            (Ln.card : ℝ) / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) := by ring
        rw [hdiv]
        refine ⟨by linarith, hTn.trans (transitT_mono hz he hMz hun_gt (by linarith))⟩
      · have hC_card : (Cns.card : ℝ) = (Cn.card : ℝ) := by
          rw [hC_step]; simp only [hkC, ↓reduceIte, add_zero]
        have hL_card : (Lns.card : ℝ) = (Ln.card : ℝ) := by
          rw [hL_step]; simp only [hkL, ↓reduceIte, add_zero]
        have hF_le : F n ≤ F (n + 1) := hmono kn
        change w₀ + (Δ₀ + (Lns.card : ℝ) / (2 * (m : ℝ))) ≤ F (n + 1) ∧
          transitT z e M w₀ + (Cns.card : ℝ) / (m : ℝ) ≤
            transitT z e M (F (n + 1) - (Δ₀ + (Lns.card : ℝ) / (2 * (m : ℝ))))
        rw [hC_card, hL_card]
        exact ⟨by linarith, hTn.trans (transitT_mono hz he hMz hun_gt (by linarith))⟩

/-- Linear discrete evolution for schedule `A` (with linear cap `c * v`). -/
theorem lem_linear_evolution {c z : ℝ} (hc : 0 < c) {m N : ℕ} (hm : 0 < m)
    (F : ℕ → ℝ) (C_steps : Finset (Fin N))
    (h0 : z / c < F 0)
    (hmono : ∀ k : Fin N, F k.1 ≤ F (k.1 + 1))
    (hC : ∀ k : Fin N, k ∈ C_steps → (c * F (k.1 + 1) - z) / (m : ℝ) ≤ F (k.1 + 1) - F k.1) :
    z / c + (F 0 - z / c) * Real.exp (c * ((C_steps.card : ℝ) / (m : ℝ))) ≤ F N := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  suffices hind : ∀ n : ℕ, (hn : n ≤ N) →
      let Cn := C_steps.filter (fun k : Fin N => k.1 < n)
      z / c < F n ∧
      (1 / c) * Real.log (c * F 0 - z) + (Cn.card : ℝ) / (m : ℝ) ≤
        (1 / c) * Real.log (c * F n - z) by
    obtain ⟨hFN_gt, hlog⟩ := hind N le_rfl
    have hCN : C_steps.filter (fun k : Fin N => k.1 < N) = C_steps :=
      Finset.filter_true_of_mem (fun k _ => k.2)
    rw [hCN] at hlog
    have hF0_pos : 0 < c * F 0 - z := by
      have : z < c * F 0 := by rwa [div_lt_iff₀ hc, mul_comm] at h0
      linarith
    have hFN_pos : 0 < c * F N - z := by
      have : z < c * F N := by rwa [div_lt_iff₀ hc, mul_comm] at hFN_gt
      linarith
    have hmul : Real.log (c * F 0 - z) + c * ((C_steps.card : ℝ) / (m : ℝ)) ≤
        Real.log (c * F N - z) := by
      have := mul_le_mul_of_nonneg_left hlog (le_of_lt hc)
      field_simp [ne_of_gt hc] at this ⊢
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_add, Real.exp_log hF0_pos, Real.exp_log hFN_pos] at hexp
    have hdiv := div_le_div_of_nonneg_right hexp (le_of_lt hc)
    field_simp [ne_of_gt hc] at hdiv ⊢
    linarith
  intro n
  induction n with
  | zero =>
    intro _
    simp [h0]
  | succ n ih =>
    intro hn
    obtain ⟨hFn_gt, hlogn⟩ := ih (Nat.le_of_succ_le hn)
    let kn : Fin N := ⟨n, hn⟩
    let Cn := C_steps.filter (fun k : Fin N => k.1 < n)
    let Cns := C_steps.filter (fun k : Fin N => k.1 < n + 1)
    have hF_le : F n ≤ F (n + 1) := hmono kn
    have hFns_gt : z / c < F (n + 1) := lt_of_lt_of_le hFn_gt hF_le
    have hpos1 : 0 < c * F n - z := by
      have : z < c * F n := by rwa [div_lt_iff₀ hc, mul_comm] at hFn_gt
      linarith
    have hpos2 : 0 < c * F (n + 1) - z := by nlinarith
    by_cases hk : kn ∈ C_steps
    · have hcard : (Cns.card : ℝ) = (Cn.card : ℝ) + 1 := by
        have heq : Cns = insert kn Cn := by
          ext k; simp only [Cns, Cn, Finset.mem_filter, Finset.mem_insert, kn]
          constructor
          · rintro ⟨hkC, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact Or.inr ⟨hkC, h1⟩
            · exact Or.inl (Fin.ext h2)
          · rintro (rfl | ⟨hkC, hlt⟩)
            · exact ⟨hk, Nat.lt_succ_self n⟩
            · exact ⟨hkC, Nat.lt_succ_of_lt hlt⟩
        have hnot : kn ∉ Cn := by simp [Cn, kn]
        rw [heq, Finset.card_insert_of_notMem hnot]; push_cast; ring
      have hstep := hC kn hk
      -- Use 1 - 1/x ≤ log x with x = (c F_{n+1} - z)/(c F_n - z)
      have hlog_ineq : 1 - (c * F n - z) / (c * F (n + 1) - z) ≤
          Real.log ((c * F (n + 1) - z) / (c * F n - z)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at h
        rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
        linarith
      have hfrac : 1 - (c * F n - z) / (c * F (n + 1) - z) =
          c * (F (n + 1) - F n) / (c * F (n + 1) - z) := by
        field_simp [ne_of_gt hpos2]; ring
      rw [hfrac, Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)] at hlog_ineq
      have hc_div : c / (m : ℝ) ≤ c * (F (n + 1) - F n) / (c * F (n + 1) - z) := by
        rw [div_le_div_iff₀ hm_pos hpos2]
        have := (div_le_iff₀ hm_pos).mp hstep
        nlinarith
      have hstep_log : 1 / (m : ℝ) ≤
          (1 / c) * Real.log (c * F (n + 1) - z) - (1 / c) * Real.log (c * F n - z) := by
        have := div_le_div_of_nonneg_right (hc_div.trans hlog_ineq) (le_of_lt hc)
        field_simp [ne_of_gt hc, ne_of_gt hm_pos] at this ⊢
        linarith
      refine ⟨hFns_gt, ?_⟩
      change (1 / c) * Real.log (c * F 0 - z) + (Cns.card : ℝ) / (m : ℝ) ≤ _
      rw [hcard]
      have hdiv : ((Cn.card : ℝ) + 1) / (m : ℝ) = (Cn.card : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by ring
      rw [hdiv]
      linarith
    · have hcard : (Cns.card : ℝ) = (Cn.card : ℝ) := by
        have heq : Cns = Cn := by
          ext k; simp only [Cns, Cn, Finset.mem_filter]
          constructor
          · rintro ⟨hkC, hlt⟩
            refine ⟨hkC, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact h1
            · exact absurd (show kn ∈ C_steps by convert hkC; exact Fin.ext h2.symm) hk
          · rintro ⟨hkC, hlt⟩; exact ⟨hkC, Nat.lt_succ_of_lt hlt⟩
        rw [heq]
      refine ⟨hFns_gt, ?_⟩
      change (1 / c) * Real.log (c * F 0 - z) + (Cns.card : ℝ) / (m : ℝ) ≤ _
      rw [hcard]
      have hlog_mono : Real.log (c * F n - z) ≤ Real.log (c * F (n + 1) - z) :=
        Real.log_le_log hpos1 (by nlinarith)
      have hmul := mul_le_mul_of_nonneg_left hlog_mono (le_of_lt (one_div_pos.mpr hc))
      linarith

end

end RandomizedMakespan1913
