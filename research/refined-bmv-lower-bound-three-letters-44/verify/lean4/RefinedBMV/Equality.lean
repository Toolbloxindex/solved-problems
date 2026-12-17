module

public import RefinedBMV.Basic
public import RefinedBMV.Case33
public import RefinedBMV.Case44
public import RefinedBMV.SplitM3
public import RefinedBMV.UpperAnchorZ
public import RefinedBMV.LowerAnchorX
public import RefinedBMV.ALT

@[expose] public section

/-!
# Sharpness and Complete Equality Characterization (Section 9)

This file formalizes Section 9 of the paper:
- **Lemma 9.1 (`n >= 4`)**: linear independence of truncated positive parts `r ↦ (r - u_j)_+`
  on `[ε, 1]` (`posPart_linear_independent`), strict positive definiteness of `Z_ext`
  (`Z_ext_posDef`) and of the lower-node kernel `K_m3_ext` (`K_m3_lower_posDef`) on any finite
  set of distinct nodes in `[0, z)`.
- **Equality characterization for `m = 3`, all `n >= 3`** (`bmv_m3_eq_iff`): unified strong
  induction on dimension using `three_letter_anchor_kernel_diag`, Lemma 9.1, and
  `bmv_block_split`.
- **Frobenius commutator identity** (`trace_sq_sub_trace_comm_sq`) for the cases `n = 1, m >= 2`
  and `n = m = 1`.
- **Complete equality characterizations** for Theorem 1(i) (`bmv_E_eq_iff`) and Theorem 1(ii)
  (`bmv_L_eq_iff`).
-/

namespace RefinedBMV

noncomputable section

open scoped BigOperators ComplexOrder Topology Matrix
open Set Filter MeasureTheory

/-! ### Lemma 9.1 for `n >= 4`: strict positive definiteness on distinct lower nodes -/

/-- Elementary left-to-right peeling: if `0 ≤ u_0 < u_1 < ... < u_{r-1} < 1` and `ε ∈ (0, 1)`
lies strictly below every positive `u_i`, then `{r ↦ max (r - u_i) 0}` are linearly independent
on `[ε, 1]`. -/
lemma posPart_linear_independent {r : ℕ} {u : Fin r → ℝ} (hmono : StrictMono u)
    (hu : ∀ i, 0 ≤ u i ∧ u i < 1) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1)
    (hε_lt : ∀ i, 0 < u i → ε < u i)
    {c : Fin r → ℝ} (hsum : ∀ x ∈ Icc ε 1, ∑ i : Fin r, c i * max (x - u i) 0 = 0) :
    ∀ i : Fin r, c i = 0 := by
  -- Strong induction on the index `m < r`.
  suffices h : ∀ m : ℕ, (hm : m < r) → c ⟨m, hm⟩ = 0 by
    intro i; exact h i.1 i.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let hi : ℝ := if h' : m + 1 < r then u ⟨m + 1, h'⟩ else 1
    have hhi_le : hi ≤ 1 := by
      dsimp only [hi]
      split_ifs with h'
      · exact (hu ⟨m + 1, h'⟩).2.le
      · exact le_rfl
    have hum_lt_hi : u ⟨m, hm⟩ < hi := by
      dsimp only [hi]
      split_ifs with h'
      · exact hmono (by simp [Fin.lt_def])
      · exact (hu ⟨m, hm⟩).2
    have hε_lt_hi : ε < hi := by
      dsimp only [hi]
      split_ifs with h'
      · have hpos : 0 < u ⟨m + 1, h'⟩ :=
          lt_of_le_of_lt (hu ⟨m, hm⟩).1 (hmono (by simp [Fin.lt_def]))
        exact hε_lt ⟨m + 1, h'⟩ hpos
      · exact hε1
    set lo : ℝ := max ε (u ⟨m, hm⟩)
    have hlo_lt_hi : lo < hi := max_lt hε_lt_hi hum_lt_hi
    let x : ℝ := (lo + hi) / 2
    have hx_def : x = (lo + hi) / 2 := rfl
    have hx_mem : x ∈ Icc ε 1 := by
      have h1 : ε ≤ lo := le_max_left _ _
      constructor <;> linarith
    have hx_gt_um : u ⟨m, hm⟩ < x := by
      have h1 : u ⟨m, hm⟩ ≤ lo := le_max_right _ _
      linarith
    have hx_lt_hi : x < hi := by linarith
    have h0 := hsum x hx_mem
    have hother : ∀ j ∈ Finset.univ.erase (⟨m, hm⟩ : Fin r), c j * max (x - u j) 0 = 0 := by
      intro j hj
      have hne : j ≠ ⟨m, hm⟩ := (Finset.mem_erase.mp hj).1
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hcj : c j = 0 := by
          have := ih j.1 hlt j.2
          simpa using this
        rw [hcj, zero_mul]
      · have hgt' : m < j.1 := hgt
        have hjlt : j.1 < r := j.2
        have hm1 : m + 1 < r := by omega
        have hhi_eq : hi = u ⟨m + 1, hm1⟩ := by simp [hi, hm1]
        have hle : u ⟨m + 1, hm1⟩ ≤ u j := by
          rcases eq_or_lt_of_le (show m + 1 ≤ j.1 by omega) with heq | hlt'
          · have : (⟨m + 1, hm1⟩ : Fin r) = j := Fin.ext heq
            rw [this]
          · exact (hmono (by simp [Fin.lt_def, hlt'])).le
        have hxu : x - u j ≤ 0 := by linarith
        rw [max_eq_right hxu, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin r)),
      Finset.sum_eq_zero hother, add_zero, max_eq_left (sub_nonneg.mpr hx_gt_um.le)] at h0
    exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr hx_gt_um).ne'

/-- For `n >= 4` and any finite set of distinct nodes `u_i ∈ [0, 1)`, the matrix
`[Z_ext n (u_i) (u_j)]` is strictly positive definite. -/
lemma Z_ext_posDef {n : ℕ} (hn : 4 ≤ n) {r : ℕ} {u : Fin r → ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ u i < 1) (hinj : Function.Injective u) :
    (Matrix.of fun i j : Fin r => Z_ext n (u i) (u j)).PosDef := by
  have hsym : (Matrix.of fun i j : Fin r => Z_ext n (u i) (u j)).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact Z_ext_symm n (u j) (u i)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun c hc => ?_⟩
  -- Sort `u` strictly increasingly via `e := Tuple.sort u`.
  let e : Equiv.Perm (Fin r) := Tuple.sort u
  let v : Fin r → ℝ := u ∘ e
  have hv_mono : StrictMono v := fun i j hij =>
    lt_of_le_of_ne (Tuple.monotone_sort u hij.le) (fun h => hij.ne (e.injective (hinj h)))
  have hv_mem : ∀ i, 0 ≤ v i ∧ v i < 1 := fun i => hu (e i)
  -- Pick `ε ∈ (0, 1)` strictly smaller than every positive `v i`.
  let posSet : Finset (Fin r) := Finset.univ.filter fun i => 0 < v i
  let ε : ℝ := if h : posSet.Nonempty then (posSet.inf' h v) / 2 else 1 / 2
  have hε0 : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' h v
      have hpos : 0 < v i₀ := (Finset.mem_filter.mp hi₀).2
      rw [heq]; positivity
    · norm_num
  have hε1 : ε < 1 := by
    dsimp only [ε]
    split_ifs with h
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' h v
      have hlt : v i₀ < 1 := (hv_mem i₀).2
      rw [heq]; linarith
    · norm_num
  have hε_lt : ∀ i, 0 < v i → ε < v i := by
    intro i hi
    have hmem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hne : posSet.Nonempty := ⟨i, hmem⟩
    have hinf_le : posSet.inf' hne v ≤ v i := Finset.inf'_le v hmem
    have hinf_pos : 0 < posSet.inf' hne v := by
      obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hne v
      rw [heq]; exact (Finset.mem_filter.mp hi₀).2
    simp only [ε, hne, ↓reduceDIte]
    linarith
  -- Apply `Z_ext_sub_trunc_gram_isPSDKernel hn hε0 hε1`!
  let d : Fin r → ℝ := c ∘ e
  have hdiff_psd := Z_ext_sub_trunc_gram_isPSDKernel hn hε0 hε1
  have hquad_ge : 0 ≤ ∑ i : Fin r, ∑ j : Fin r,
      d i * (Z_ext n (v i) (v j) -
        NVal n * ∫ t in ε..1, max (t - v i) 0 * max (t - v j) 0 * jM_fn n t) * d j :=
    (isPSDKernel_iff_quadratic.mp hdiff_psd).2 r v d fun i => ⟨(hv_mem i).1, (hv_mem i).2.le⟩
  have hdot_eq : star c ⬝ᵥ ((Matrix.of fun i j => Z_ext n (u i) (u j)) *ᵥ c) =
      ∑ i : Fin r, ∑ j : Fin r, d i * Z_ext n (v i) (v j) * d j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => by simp only [d, v, Function.comp_apply]; ring
  -- Rewrite the truncated Gram quadratic form as `NVal n * ∫ t in ε..1, (∑ i, d i * max (t - v i) 0)^2 * jM_fn n t`.
  have hcont_jM : ContinuousOn (jM_fn n) (Icc ε 1) := jM_continuousOn hε0
  have hint_pair : ∀ i j : Fin r,
      IntervalIntegrable (fun t => d i * d j * (max (t - v i) 0 * max (t - v j) 0 * jM_fn n t))
        volume ε 1 := fun i j => by
    have hcont : ContinuousOn (fun t => d i * d j * (max (t - v i) 0 * max (t - v j) 0 * jM_fn n t))
        (Icc ε 1) :=
      continuousOn_const.mul
        (((((continuous_id.sub continuous_const).max continuous_const).mul
          ((continuous_id.sub continuous_const).max continuous_const)).continuousOn).mul hcont_jM)
    exact hcont.intervalIntegrable_of_Icc hε1.le
  have hgram_eq : ∑ i : Fin r, ∑ j : Fin r,
      d i * (NVal n * ∫ t in ε..1, max (t - v i) 0 * max (t - v j) 0 * jM_fn n t) * d j =
      NVal n * ∫ t in ε..1, (∑ i : Fin r, d i * max (t - v i) 0) ^ 2 * jM_fn n t := by
    have hfun : (fun t : ℝ => (∑ i : Fin r, d i * max (t - v i) 0) ^ 2 * jM_fn n t) =
        fun t => ∑ i : Fin r, ∑ j : Fin r, d i * d j * (max (t - v i) 0 * max (t - v j) 0 * jM_fn n t) := by
      funext t
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, intervalIntegral_finset_sum
      (f := fun i t => ∑ j : Fin r, d i * d j * (max (t - v i) 0 * max (t - v j) 0 * jM_fn n t))
      Finset.univ fun i _ => by
        have hsum_fn : (fun t => ∑ j : Fin r, d i * d j * (max (t - v i) 0 * max (t - v j) 0 * jM_fn n t)) =
            ∑ j : Fin r, fun t => d i * d j * (max (t - v i) 0 * max (t - v j) 0 * jM_fn n t) := by
          funext t; simp [Finset.sum_apply]
        rw [hsum_fn]
        exact IntervalIntegrable.sum Finset.univ fun j _ => hint_pair i j]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral_finset_sum
      (f := fun j t => d i * d j * (max (t - v i) 0 * max (t - v j) 0 * jM_fn n t))
      Finset.univ fun j _ => hint_pair i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  have hlower : NVal n * ∫ t in ε..1, (∑ i : Fin r, d i * max (t - v i) 0) ^ 2 * jM_fn n t ≤
      star c ⬝ᵥ ((Matrix.of fun i j => Z_ext n (u i) (u j)) *ᵥ c) := by
    rw [hdot_eq, ← hgram_eq]
    have hsplit : ∑ i : Fin r, ∑ j : Fin r,
        d i * (Z_ext n (v i) (v j) -
          NVal n * ∫ t in ε..1, max (t - v i) 0 * max (t - v j) 0 * jM_fn n t) * d j =
        (∑ i : Fin r, ∑ j : Fin r, d i * Z_ext n (v i) (v j) * d j) -
        (∑ i : Fin r, ∑ j : Fin r,
          d i * (NVal n * ∫ t in ε..1, max (t - v i) 0 * max (t - v j) 0 * jM_fn n t) * d j) := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    linarith
  -- Show the integral is STRICTLY POSITIVE!
  let g : ℝ → ℝ := fun t => (∑ i : Fin r, d i * max (t - v i) 0) ^ 2 * jM_fn n t
  have hg_cont : ContinuousOn g (Icc ε 1) :=
    (((continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).pow 2).continuousOn).mul
      hcont_jM
  have hg_nn : ∀ t ∈ Icc ε 1, 0 ≤ g t := fun t ht =>
    mul_nonneg (sq_nonneg _) (jM_nonneg_on_Ioc hn (hε0.trans_le ht.1) ht.2)
  have hint_pos : 0 < ∫ t in ε..1, g t := by
    have hint_nn : 0 ≤ ∫ t in ε..1, g t :=
      intervalIntegral.integral_nonneg hε1.le hg_nn
    rcases lt_or_eq_of_le hint_nn with hpos | hzero
    · exact hpos
    · exfalso
      -- Zero integral of continuous nonnegative `g` on `[ε, 1]` implies `g = 0` on `(ε, 1)`!
      have hg0_Ioo : ∀ t ∈ Ioo ε 1, g t = 0 := by
        intro t ht
        by_contra hne
        have hgt : 0 < g t := lt_of_le_of_ne (hg_nn t ⟨ht.1.le, ht.2.le⟩) (Ne.symm hne)
        -- By continuity of `g` at `t ∈ (ε, 1)`, `g ≥ g t / 2` on `[t - δ, t + δ] ⊆ [ε, 1]`.
        have hcont_at : ContinuousAt g t := hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
        have hball : ∀ᶠ y in 𝓝 t, g t / 2 < g y := hcont_at.eventually (lt_mem_nhds (by linarith))
        rw [Metric.eventually_nhds_iff] at hball
        obtain ⟨δ₁, hδ₁, hball⟩ := hball
        let δ : ℝ := min (min (δ₁ / 2) ((t - ε) / 2)) ((1 - t) / 2)
        have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by linarith [ht.1])) (by linarith [ht.2])
        have hε_le : ε ≤ t - δ := by
          have : δ ≤ (t - ε) / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith [ht.1]
        have h1_ge : t + δ ≤ 1 := by
          have : δ ≤ (1 - t) / 2 := min_le_right _ _
          linarith [ht.2]
        have hsub_le : t - δ ≤ t + δ := by linarith
        have hInt1 : IntervalIntegrable g volume ε (t - δ) :=
          (hg_cont.mono (fun x (hx : x ∈ Icc ε (t - δ)) => ⟨hx.1, hx.2.trans (hsub_le.trans h1_ge)⟩)).intervalIntegrable_of_Icc hε_le
        have hInt2 : IntervalIntegrable g volume (t - δ) (t + δ) :=
          (hg_cont.mono (fun x (hx : x ∈ Icc (t - δ) (t + δ)) => ⟨hε_le.trans hx.1, hx.2.trans h1_ge⟩)).intervalIntegrable_of_Icc hsub_le
        have hInt3 : IntervalIntegrable g volume (t + δ) 1 :=
          (hg_cont.mono (fun x (hx : x ∈ Icc (t + δ) 1) => ⟨(hε_le.trans hsub_le).trans hx.1, hx.2⟩)).intervalIntegrable_of_Icc h1_ge
        have hInt12 : IntervalIntegrable g volume ε (t + δ) :=
          (hg_cont.mono (fun x (hx : x ∈ Icc ε (t + δ)) => ⟨hx.1, hx.2.trans h1_ge⟩)).intervalIntegrable_of_Icc (hε_le.trans hsub_le)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt12 hInt3
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
        have hp1 : 0 ≤ ∫ x in ε..(t - δ), g x :=
          intervalIntegral.integral_nonneg hε_le fun x hx => hg_nn x ⟨hx.1, hx.2.trans (hsub_le.trans h1_ge)⟩
        have hp3 : 0 ≤ ∫ x in (t + δ)..1, g x :=
          intervalIntegral.integral_nonneg h1_ge fun x hx => hg_nn x ⟨(hε_le.trans hsub_le).trans hx.1, hx.2⟩
        have hp2 : δ * g t ≤ ∫ x in (t - δ)..(t + δ), g x := by
          have hconst : ∫ _x in (t - δ)..(t + δ), (g t / 2) = δ * g t := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [← hconst]
          refine intervalIntegral.integral_mono_on hsub_le intervalIntegrable_const hInt2 fun x hx => ?_
          have hdist : dist x t < δ₁ := by
            rw [Real.dist_eq, abs_lt]
            have hδ_le : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
            constructor <;> linarith [hx.1, hx.2]
          exact (hball hdist).le
        have hpos_int : 0 < δ * g t := mul_pos hδ0 hgt
        linarith
      -- Since `jM_fn n t > 0` on `(0, 1)`, `∑ d_i max (t - v_i) 0 = 0` on `(ε, 1)`, hence on `[ε, 1]` by continuity!
      have hlin_Ioo : ∀ t ∈ Ioo ε 1, ∑ i : Fin r, d i * max (t - v i) 0 = 0 := fun t ht => by
        have h0 := hg0_Ioo t ht
        have hjpos : 0 < jM_fn n t := jM_pos_on_Ioo hn (hε0.trans ht.1) ht.2
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hjpos.ne')
      have hlin_Icc : ∀ t ∈ Icc ε 1, ∑ i : Fin r, d i * max (t - v i) 0 = 0 := by
        have hcont_lin : Continuous (fun t : ℝ => ∑ i : Fin r, d i * max (t - v i) 0) :=
          continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
        have hcl : Icc ε 1 ⊆ closure (Ioo ε 1) := by
          rw [closure_Ioo hε1.ne]
        intro t ht
        have hclosed : IsClosed {t : ℝ | ∑ i : Fin r, d i * max (t - v i) 0 = 0} :=
          isClosed_eq hcont_lin continuous_const
        have hsub : closure (Ioo ε 1) ⊆ {t : ℝ | ∑ i : Fin r, d i * max (t - v i) 0 = 0} :=
          closure_minimal (fun x hx => hlin_Ioo x hx) hclosed
        exact hsub (hcl ht)
      have hd0 := posPart_linear_independent hv_mono hv_mem hε0 hε1 hε_lt hlin_Icc
      apply hc
      funext i
      have := hd0 (e.symm i)
      simpa [d] using this
  exact lt_of_lt_of_le (mul_pos (NVal_pos n) hint_pos) hlower

/-- Continuous extension of the lower-node kernel `K_m3 n z x y` to `[0, z) × [0, z)` for `z > 0`. -/
def K_m3_ext (n : ℕ) (z x y : ℝ) : ℝ :=
  (z ^ (((n : ℝ) + 2) / 2) / (z - x)) * (z ^ (((n : ℝ) + 2) / 2) / (z - y)) *
    Z_ext n ((x / z) ^ (2 * pVal n)) ((y / z) ^ (2 * pVal n))

/-- Continuity of `(z + ε, x + ε, y + ε) ↦ K_m3 n (z + ε) (x + ε) (y + ε)` down to `ε = 0+`
for `0 ≤ x < z` and `0 ≤ y < z`. -/
lemma tendsto_K_m3_to_ext {n : ℕ} (hn : 4 ≤ n) {z x y : ℝ} (hz : 0 < z)
    (hx : 0 ≤ x ∧ x < z) (hy : 0 ≤ y ∧ y < z) :
    Tendsto (fun ε : ℝ => K_m3 n (z + ε) (x + ε) (y + ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (K_m3_ext n z x y)) := by
  have hn1 : 1 ≤ n := by omega
  have hp : 0 < pVal n := pVal_pos hn1
  have h2p : 0 < 2 * pVal n := by positivity
  -- On `ε > 0`, `x + ε < z + ε` and `y + ε < z + ε`, so `K_m3` uses the `Z_ker` branch!
  have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      K_m3 n (z + ε) (x + ε) (y + ε) =
        ((z + ε) ^ (((n : ℝ) + 2) / 2) / (z - x)) * ((z + ε) ^ (((n : ℝ) + 2) / 2) / (z - y)) *
        Z_ker n (((x + ε) / (z + ε)) ^ (2 * pVal n)) (((y + ε) / (z + ε)) ^ (2 * pVal n)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    unfold K_m3
    have hnot : ¬ (z + ε < x + ε ∧ z + ε < y + ε) := fun h => by linarith [hx.2]
    have hlt1 : x + ε < z + ε := by linarith [hx.2]
    have hlt2 : y + ε < z + ε := by linarith [hy.2]
    simp only [hnot, hlt1, hlt2, and_self, ↓reduceIte]
    have hze : 0 < z + ε := by linarith
    have hpow : (z + ε) ^ (n + 2) = (z + ε) ^ (((n : ℝ) + 2) / 2) * (z + ε) ^ (((n : ℝ) + 2) / 2) := by
      rw [← Real.rpow_add hze, show ((n : ℝ) + 2) / 2 + ((n : ℝ) + 2) / 2 = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hsub1 : z + ε - (x + ε) = z - x := by ring
    have hsub2 : z + ε - (y + ε) = z - y := by ring
    rw [hpow, hsub1, hsub2]
    field_simp [(sub_pos.mpr hx.2).ne', (sub_pos.mpr hy.2).ne']
  rw [tendsto_congr' hrew]
  unfold K_m3_ext
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hz_lim : Tendsto (fun ε : ℝ => z + ε) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add hid
  have hpow_lim : Tendsto (fun ε : ℝ => (z + ε) ^ (((n : ℝ) + 2) / 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (z ^ (((n : ℝ) + 2) / 2))) :=
    ((Real.continuousAt_rpow_const z _ (Or.inl hz.ne')).tendsto).comp hz_lim
  have hu_lim : Tendsto (fun ε : ℝ => ((x + ε) / (z + ε)) ^ (2 * pVal n)) (𝓝[>] (0 : ℝ))
      (𝓝 ((x / z) ^ (2 * pVal n))) := by
    have hx_lim : Tendsto (fun ε : ℝ => x + ε) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add hid
    have hq : Tendsto (fun ε : ℝ => (x + ε) / (z + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (x / z)) :=
      hx_lim.div hz_lim hz.ne'
    exact ((Real.continuous_rpow_const h2p.le).continuousAt.tendsto).comp hq
  have hv_lim : Tendsto (fun ε : ℝ => ((y + ε) / (z + ε)) ^ (2 * pVal n)) (𝓝[>] (0 : ℝ))
      (𝓝 ((y / z) ^ (2 * pVal n))) := by
    have hy_lim : Tendsto (fun ε : ℝ => y + ε) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).add hid
    have hq : Tendsto (fun ε : ℝ => (y + ε) / (z + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (y / z)) :=
      hy_lim.div hz_lim hz.ne'
    exact ((Real.continuous_rpow_const h2p.le).continuousAt.tendsto).comp hq
  have hu_mem : (x / z) ^ (2 * pVal n) ∈ Icc 0 1 :=
    ⟨Real.rpow_nonneg (div_nonneg hx.1 hz.le) _,
     Real.rpow_le_one (div_nonneg hx.1 hz.le) ((div_le_one hz).mpr hx.2.le) h2p.le⟩
  have hv_mem : (y / z) ^ (2 * pVal n) ∈ Icc 0 1 :=
    ⟨Real.rpow_nonneg (div_nonneg hy.1 hz.le) _,
     Real.rpow_le_one (div_nonneg hy.1 hz.le) ((div_le_one hz).mpr hy.2.le) h2p.le⟩
  have hZ_lim : Tendsto (fun ε : ℝ =>
      Z_ker n (((x + ε) / (z + ε)) ^ (2 * pVal n)) (((y + ε) / (z + ε)) ^ (2 * pVal n)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Z_ext n ((x / z) ^ (2 * pVal n)) ((y / z) ^ (2 * pVal n)))) := by
    refine tendsto_Z_ker_to_Z_ext hn hu_mem hv_mem hu_lim hv_lim ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Real.rpow_pos_of_pos (div_pos (by linarith [hx.1]) (by linarith)) _
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Real.rpow_pos_of_pos (div_pos (by linarith [hy.1]) (by linarith)) _
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Real.rpow_le_one (div_nonneg (by linarith [hx.1]) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith [hx.2])) h2p.le
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Real.rpow_le_one (div_nonneg (by linarith [hy.1]) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith [hy.2])) h2p.le
  exact ((hpow_lim.div_const (z - x)).mul (hpow_lim.div_const (z - y))).mul hZ_lim

/-- **Lemma 9.1 (case `n >= 4`)**: For any anchor `z > 0`, the continuous extension `K_m3_ext n z`
on `[0, z)^2` has strictly positive definite sample matrix on any finite set of distinct nodes in `[0, z)`. -/
theorem K_m3_lower_posDef {n : ℕ} (hn : 4 ≤ n) {z : ℝ} (hz : 0 < z) {r : ℕ} {x : Fin r → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < z) (hinj : Function.Injective x) :
    (Matrix.of fun i j : Fin r => K_m3_ext n z (x i) (x j)).PosDef := by
  have hn1 : 1 ≤ n := by omega
  have h2p : 0 < 2 * pVal n := by have := pVal_pos hn1; positivity
  let u : Fin r → ℝ := fun i => (x i / z) ^ (2 * pVal n)
  have hu : ∀ i, 0 ≤ u i ∧ u i < 1 := fun i =>
    ⟨Real.rpow_nonneg (div_nonneg (hx i).1 hz.le) _,
     Real.rpow_lt_one (div_nonneg (hx i).1 hz.le) ((div_lt_one hz).mpr (hx i).2) h2p⟩
  have hu_inj : Function.Injective u := fun i j hij => by
    have hq : x i / z = x j / z := by
      have h1 := congr_arg (fun t : ℝ => t ^ (2 * pVal n)⁻¹) hij
      dsimp only [u] at h1
      rw [← Real.rpow_mul (div_nonneg (hx i).1 hz.le), ← Real.rpow_mul (div_nonneg (hx j).1 hz.le),
        mul_inv_cancel₀ h2p.ne', Real.rpow_one, Real.rpow_one] at h1
      exact h1
    exact hinj (by field_simp [hz.ne'] at hq; exact hq)
  have hZpd := Z_ext_posDef hn hu hu_inj
  have hsym : (Matrix.of fun i j : Fin r => K_m3_ext n z (x i) (x j)).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, K_m3_ext]
    rw [Z_ext_symm]; ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun c hc => ?_⟩
  let d : Fin r → ℝ := fun i => c i * (z ^ (((n : ℝ) + 2) / 2) / (z - x i))
  have hd_ne : d ≠ 0 := by
    intro h0; apply hc; funext i
    have hi := congr_fun h0 i
    have hfac : z ^ (((n : ℝ) + 2) / 2) / (z - x i) ≠ 0 :=
      div_ne_zero (Real.rpow_pos_of_pos hz _).ne' (sub_pos.mpr (hx i).2).ne'
    exact (mul_eq_zero.mp hi).resolve_right hfac
  have hquad : star c ⬝ᵥ ((Matrix.of fun i j => K_m3_ext n z (x i) (x j)) *ᵥ c) =
      star d ⬝ᵥ ((Matrix.of fun i j => Z_ext n (u i) (u j)) *ᵥ d) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, K_m3_ext, d, u]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hZpd).2 hd_ne

/-! ### Unified equality characterization for `m = 3`, all `n >= 3` -/

/-- If `M` is real symmetric positive definite, `B` is complex PSD, and the block Schur form
`∑_{p, q} M_{p q} ⟨w_p, B w_q⟩ = 0`, then `B *ᵥ w_p = 0` for every `p`. -/
lemma posDef_schur_vector_zero {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef)
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) (w : Fin r → ι → ℂ)
    (hzero : (∑ p : Fin r, ∑ q : Fin r, (M p q : ℂ) *
      ∑ j : ι, ∑ k : ι, star (w p j) * B j k * w q k).re = 0) :
    ∀ p : Fin r, B *ᵥ w p = 0 := by
  let R : Matrix ι ι ℂ := matRpow B (1 / 2)
  have hRherm : R.IsHermitian := matRpow_isHermitian hB.isHermitian (1 / 2)
  have hRR : R * R = B := by
    rw [← matRpow_add hB (by positivity) (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      matRpow_one hB]
  -- Spectral decomposition of real `PosDef` matrix `M = U * diag(λ) * Uᵀ`.
  let U : Matrix (Fin r) (Fin r) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let lam : Fin r → ℝ := hM.isHermitian.eigenvalues
  have hM_eq : ∀ p q : Fin r, M p q = ∑ s : Fin r, U p s * lam s * U q s := by
    intro p q
    have hsp := hM.isHermitian.spectral_theorem
    have hUeq : M = U * Matrix.diagonal lam * Uᴴ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hsp
    have hent := congr_fun (congr_fun hUeq p) q
    rw [Matrix.mul_apply] at hent
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial] at hent
    exact hent
  have hU_orth : U * Uᵀ = 1 := by
    have h1 : (U : Matrix (Fin r) (Fin r) ℝ) * Uᴴ = 1 :=
      Unitary.mul_star_self_of_mem hM.isHermitian.eigenvectorUnitary.2
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  let v : Fin r → ι → ℂ := fun p => R *ᵥ w p
  have hBquad : ∀ p q : Fin r,
      ∑ j : ι, ∑ k : ι, star (w p j) * B j k * w q k = ∑ m : ι, star (v p m) * v q m := by
    intro p q
    have hBjk : ∀ j k : ι, B j k = ∑ m : ι, star (R m j) * R m k := fun j k => by
      have h1 := congr_fun (congr_fun hRR.symm j) k
      simp only [Matrix.mul_apply] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hrm : R j m = star (R m j) := by
        have := congr_fun (congr_fun hRherm.eq j) m
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hrm]
    simp_rw [hBjk, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [v, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  -- Rewrite the LHS of `hzero` as `∑ s, lam s * ∑ m, ‖∑ p, (U p s : ℂ) * v p m‖^2`.
  have hsum_eq : (∑ p : Fin r, ∑ q : Fin r, (M p q : ℂ) *
      ∑ j : ι, ∑ k : ι, star (w p j) * B j k * w q k).re =
      ∑ s : Fin r, lam s * ∑ m : ι, ‖∑ p : Fin r, (U p s : ℂ) * v p m‖ ^ 2 := by
    simp_rw [hBquad, hM_eq, Complex.ofReal_sum, Complex.ofReal_mul]
    have hcomplex : ∑ p : Fin r, ∑ q : Fin r,
        (∑ s : Fin r, (U p s : ℂ) * (lam s : ℂ) * (U q s : ℂ)) * ∑ m : ι, star (v p m) * v q m =
        ∑ s : Fin r, (lam s : ℂ) * ∑ m : ι,
          star (∑ p : Fin r, (U p s : ℂ) * v p m) * (∑ q : Fin r, (U q s : ℂ) * v q m) := by
      have hL : (∑ p : Fin r, ∑ q : Fin r,
          (∑ s : Fin r, (U p s : ℂ) * (lam s : ℂ) * (U q s : ℂ)) * ∑ m : ι, star (v p m) * v q m) =
          ∑ p : Fin r, ∑ q : Fin r, ∑ s : Fin r, ∑ m : ι,
            (U p s : ℂ) * (lam s : ℂ) * (U q s : ℂ) * (star (v p m) * v q m) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [hL]
      calc
        ∑ p : Fin r, ∑ q : Fin r, ∑ s : Fin r, ∑ m : ι,
            (U p s : ℂ) * (lam s : ℂ) * (U q s : ℂ) * (star (v p m) * v q m)
          = ∑ p : Fin r, ∑ s : Fin r, ∑ q : Fin r, ∑ m : ι,
              (U p s : ℂ) * (lam s : ℂ) * (U q s : ℂ) * (star (v p m) * v q m) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ s : Fin r, ∑ p : Fin r, ∑ q : Fin r, ∑ m : ι,
              (U p s : ℂ) * (lam s : ℂ) * (U q s : ℂ) * (star (v p m) * v q m) :=
              Finset.sum_comm
        _ = ∑ s : Fin r, ∑ p : Fin r, ∑ m : ι, ∑ q : Fin r,
              (U p s : ℂ) * (lam s : ℂ) * (U q s : ℂ) * (star (v p m) * v q m) :=
              Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ s : Fin r, ∑ m : ι, ∑ p : Fin r, ∑ q : Fin r,
              (lam s : ℂ) * (star ((U p s : ℂ) * v p m) * ((U q s : ℂ) * v q m)) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ =>
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
              ring
        _ = ∑ s : Fin r, ∑ m : ι,
              (lam s : ℂ) * (star (∑ p : Fin r, (U p s : ℂ) * v p m) *
                (∑ q : Fin r, (U q s : ℂ) * v q m)) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => ?_
              simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    rw [hcomplex]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hnorm : ∀ m : ι,
        star (∑ p : Fin r, (U p s : ℂ) * v p m) * (∑ q : Fin r, (U q s : ℂ) * v q m) =
        ((‖∑ p : Fin r, (U p s : ℂ) * v p m‖ ^ 2 : ℝ) : ℂ) := fun m => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsum_eq] at hzero
  -- Every summand is `≥ 0` and `lam s > 0`, so `∑ p, (U p s : ℂ) * v p m = 0` for all `s, m`!
  have hUv0 : ∀ s : Fin r, ∀ m : ι, ∑ p : Fin r, (U p s : ℂ) * v p m = 0 := by
    intro s m
    have hs0 : lam s * ∑ m' : ι, ‖∑ p : Fin r, (U p s : ℂ) * v p m'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
        mul_nonneg (hM.eigenvalues_pos s').le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
        hzero s (Finset.mem_univ s)
    have hmsum0 : ∑ m' : ι, ‖∑ p : Fin r, (U p s : ℂ) * v p m'‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hs0).resolve_left (hM.eigenvalues_pos s).ne'
    have hm0 : ‖∑ p : Fin r, (U p s : ℂ) * v p m‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hmsum0 m (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm0)
  -- Invert `U` using `U * Uᵀ = 1` to get `v q m = 0` for all `q, m`, hence `B *ᵥ w q = R *ᵥ (R *ᵥ w q) = 0`!
  intro q
  have hv0 : v q = 0 := by
    funext m
    have hsum : ∑ s : Fin r, (U q s : ℂ) * (∑ p : Fin r, (U p s : ℂ) * v p m) = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [hUv0 s m, mul_zero]
    have hrew : ∑ s : Fin r, (U q s : ℂ) * (∑ p : Fin r, (U p s : ℂ) * v p m) = v q m := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have horth : ∀ p : Fin r, ∑ s : Fin r, (U q s : ℂ) * ((U p s : ℂ) * v p m) =
          (if q = p then (1 : ℂ) else 0) * v p m := fun p => by
        have hent := congr_fun (congr_fun hU_orth q) p
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hent
        calc
          ∑ s : Fin r, (U q s : ℂ) * ((U p s : ℂ) * v p m)
            = (∑ s : Fin r, ((U q s * U p s : ℝ) : ℂ)) * v p m := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s _ => by rw [Complex.ofReal_mul]; ring
          _ = (((∑ s : Fin r, U q s * U p s : ℝ) : ℂ)) * v p m := by rw [Complex.ofReal_sum]
          _ = ((if q = p then (1 : ℝ) else 0 : ℝ) : ℂ) * v p m := by rw [hent]
          _ = (if q = p then (1 : ℂ) else 0) * v p m := by split_ifs <;> simp
      simp_rw [horth]
      simp
    exact hrew.symm.trans hsum
  calc
    B *ᵥ w q = (R * R) *ᵥ w q := by rw [hRR]
    _ = R *ᵥ (R *ᵥ w q) := by rw [Matrix.mulVec_mulVec]
    _ = R *ᵥ 0 := by rw [show R *ᵥ w q = v q from rfl, hv0]
    _ = 0 := Matrix.mulVec_zero R

/-- Unified equality criterion for `m = 3` (`n >= 3`) from any lower-node positive definite
anchor kernel `(K, K_ext)`. -/
lemma bmv_m3_eq_iff_of_lower_pd.{u} {n : ℕ} (hn : 1 ≤ n)
    {K K_ext : ℝ → ℝ → ℝ → ℝ}
    (hK_psd : ∀ a > 0, IsPSDKernel (Ioi 0) (K a))
    (hK_split : ∀ x > 0, ∀ y > 0, ∀ z > 0,
      defectD n 3 ![x, y, z] = K x y z + K y z x + K z x y)
    (hK_zero_edge : ∀ a x y : ℝ, 0 < a → 0 < x → 0 < y → x ≤ a → y ≤ a →
      (x = a ∨ y = a) → K a x y = 0)
    (hK_lim : ∀ z x y : ℝ, 0 < z → 0 ≤ x → x < z → 0 ≤ y → y < z →
      Tendsto (fun ε : ℝ => K (z + ε) (x + ε) (y + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (K_ext z x y)))
    (hK_pd : ∀ z > 0, ∀ r : ℕ, ∀ u : Fin r → ℝ,
      (∀ i, 0 ≤ u i ∧ u i < z) → Function.Injective u →
      (Matrix.of fun i j : Fin r => K_ext z (u i) (u j)).PosDef) :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ},
      A.PosSemidef → B.PosSemidef →
      (wordAvg n 3 A B = altTrace n 3 A B ↔ A * B = B * A) := by
  -- First prove the diagonal `A` statement by strong induction on `Fintype.card ι`.
  have hdiag : ∀ (d : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι],
      Fintype.card ι = d →
      ∀ {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {B : Matrix ι ι ℂ} (hB : B.PosSemidef),
        wordAvg n 3 (Matrix.diagonal (Complex.ofReal ∘ a)) B =
          altTrace n 3 (Matrix.diagonal (Complex.ofReal ∘ a)) B →
        Matrix.diagonal (Complex.ofReal ∘ a) * B = B * Matrix.diagonal (Complex.ofReal ∘ a) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro ι _ _ hcard a ha B hB heq
      by_cases hempty : IsEmpty ι
      · ext i; exact (IsEmpty.false i).elim
      have : Nonempty ι := not_isEmpty_iff.mp hempty
      set A := Matrix.diagonal (Complex.ofReal ∘ a)
      obtain ⟨imax, _, hmax⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
      set z := a imax
      rcases eq_or_lt_of_le (ha imax) with hz0 | hz_pos
      · -- All `a i = 0`, so `A = 0` commutes with `B`.
        have ha0 : ∀ i, a i = 0 := fun i => le_antisymm (hz0 ▸ hmax i (Finset.mem_univ i)) (ha i)
        have hA0 : A = 0 := by ext i j; by_cases h : i = j <;> simp [A, h, ha0]
        rw [hA0, Matrix.zero_mul, Matrix.mul_zero]
      · -- `z > 0`: show `B i j = 0` whenever `a i = z` and `a j < z`!
        have hred : ∀ i j : ι, a i = z → a j ≠ z → B i j = 0 := by
          intro i j0 hi hj0_ne
          -- Step A: For every `ε > 0`, retain solely anchor `i` in `three_letter_anchor_kernel_diag` for `A + ε I`.
          have hge_eps : ∀ ε : ℝ, 0 < ε →
              0 ≤ (3 : ℝ) * (∑ j : ι, ∑ k : ι, B i j * B j k * B k i *
                ((K (z + ε) (a j + ε) (a k + ε) : ℝ) : ℂ)).re ∧
              (3 : ℝ) * (∑ j : ι, ∑ k : ι, B i j * B j k * B k i *
                ((K (z + ε) (a j + ε) (a k + ε) : ℝ) : ℂ)).re ≤
              ((compCount n 3 : ℂ) * (wordAvg n 3 (A + ε • 1) B - altTrace n 3 (A + ε • 1) B)).re := by
            intro ε hε
            have hAε : A + ε • 1 = Matrix.diagonal (Complex.ofReal ∘ fun l => a l + ε) := by
              ext u v
              by_cases h : u = v
              · subst h; simp [A, Complex.real_smul]
              · simp [A, h]
            have haε : ∀ l, 0 < a l + ε := fun l => by linarith [ha l]
            have hdiag := three_letter_anchor_kernel_diag (n := n) (K := K) hK_psd hK_split haε hB
            rw [hAε, hdiag.1]
            have hterm_nn := hdiag.2
            have hsingle := Finset.single_le_sum (fun l _ => hterm_nn l) (Finset.mem_univ i)
            have hre_mul : ((3 : ℂ) * ∑ l : ι, ∑ j : ι, ∑ k : ι,
                B l j * B j k * B k l * ((K (a l + ε) (a j + ε) (a k + ε) : ℝ) : ℂ)).re =
                (3 : ℝ) * ∑ l : ι, (∑ j : ι, ∑ k : ι,
                  B l j * B j k * B k l * ((K (a l + ε) (a j + ε) (a k + ε) : ℝ) : ℂ)).re := by
              rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
            rw [hre_mul]
            refine ⟨by linarith [hi ▸ hterm_nn i], ?_⟩
            have h1 := hi ▸ hsingle
            linarith
          -- Step B: Pass `ε → 0+`! On `A + ε I`, the gap converges to `0`; the anchor sum converges
          -- to the lower-node sum `∑_{a j < z, a k < z} B_{ij} B_{jk} B_{ki} K_ext z (a j) (a k)`.
          have hgap_lim : Tendsto (fun ε : ℝ =>
              ((compCount n 3 : ℂ) * (wordAvg n 3 (A + ε • 1) B - altTrace n 3 (A + ε • 1) B)).re)
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hA_psd : A.PosSemidef := by
              rw [Matrix.posSemidef_diagonal_iff]
              intro l; simp only [Function.comp_apply]; exact Complex.zero_le_real.mpr (ha l)
            have hadd : Tendsto (fun ε : ℝ => A + ε • (1 : Matrix ι ι ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
              have h0 : Tendsto (fun ε : ℝ => ε • (1 : Matrix ι ι ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
                simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).smul
                  (tendsto_const_nhds (x := (1 : Matrix ι ι ℂ)))
              simpa using tendsto_const_nhds.add h0
            have hword_cont : Continuous (fun X : Matrix ι ι ℂ => wordAvg n 3 X B) := by
              unfold wordAvg wordSum
              have htrace_c : Continuous (fun M : Matrix ι ι ℂ => M.trace) :=
                continuous_finsetSum _ fun u _ => continuous_apply_apply u u
              refine continuous_const.mul (htrace_c.comp (continuous_finsetSum _ fun S _ => ?_))
              unfold wordProd
              have hlist : ∀ l' : List (Fin (n + 3)),
                  Continuous (fun X : Matrix ι ι ℂ => (l'.map fun p => if p ∈ S then B else X).prod) := by
                intro l'
                induction l' with
                | nil => simpa using continuous_const
                | cons hd tl ih' =>
                  simp only [List.map_cons, List.prod_cons]
                  split_ifs
                  · exact continuous_const.mul ih'
                  · exact continuous_id.mul ih'
              exact hlist _
            have halt_lim : Tendsto (fun ε : ℝ => altTrace n 3 (A + ε • 1) B) (𝓝[>] (0 : ℝ))
                (𝓝 (altTrace n 3 A B)) := by
              unfold altTrace
              have hrpow := tendsto_matRpow_add_eps hA_psd (show (0 : ℝ) < (n : ℝ) / (3 : ℕ) by
                have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
                positivity)
              have htr_c : Continuous (fun M : Matrix ι ι ℂ => M.trace) :=
                continuous_finsetSum _ fun u _ => continuous_apply_apply u u
              exact (htr_c.continuousAt.tendsto).comp ((hrpow.mul tendsto_const_nhds).pow 3)
            have hdiff := (hword_cont.continuousAt.tendsto.comp hadd).sub halt_lim
            have hre := (Complex.continuous_re.continuousAt.tendsto).comp
              ((tendsto_const_nhds (x := (compCount n 3 : ℂ))).mul hdiff)
            simpa [heq, Function.comp_def] using hre
          let lowSet : Finset ι := Finset.univ.filter fun l => a l < z
          have hanchor_lim : Tendsto (fun ε : ℝ =>
              (3 : ℝ) * (∑ j : ι, ∑ k : ι, B i j * B j k * B k i *
                ((K (z + ε) (a j + ε) (a k + ε) : ℝ) : ℂ)).re)
              (𝓝[>] (0 : ℝ))
              (𝓝 ((3 : ℝ) * (∑ j ∈ lowSet, ∑ k ∈ lowSet, B i j * B j k * B k i *
                ((K_ext z (a j) (a k) : ℝ) : ℂ)).re)) := by
            -- Restrict each `(j, k)` sum to `lowSet × lowSet` using `hK_zero_edge`!
            have hrew_sum : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
                (3 : ℝ) * (∑ j : ι, ∑ k : ι, B i j * B j k * B k i *
                  ((K (z + ε) (a j + ε) (a k + ε) : ℝ) : ℂ)).re =
                (3 : ℝ) * (∑ j ∈ lowSet, ∑ k ∈ lowSet, B i j * B j k * B k i *
                  ((K (z + ε) (a j + ε) (a k + ε) : ℝ) : ℂ)).re := by
              filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
              congr 2
              rw [← Finset.sum_subset (Finset.filter_subset (fun l => a l < z) Finset.univ) (fun j _ hj => ?_)]
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_subset (Finset.filter_subset (fun l => a l < z) Finset.univ) (fun k _ hk => ?_)]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
                have hkz : a k = z := le_antisymm (hmax k (Finset.mem_univ k)) hk
                have hKz : K (z + ε) (a j + ε) (a k + ε) = 0 :=
                  hK_zero_edge _ _ _ (by linarith) (by linarith [ha j]) (by linarith [ha k])
                    (by linarith [hmax j (Finset.mem_univ j)])
                    (by linarith [hmax k (Finset.mem_univ k)])
                    (Or.inr (by rw [hkz]))
                rw [hKz, Complex.ofReal_zero, mul_zero]
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
                have hjz : a j = z := le_antisymm (hmax j (Finset.mem_univ j)) hj
                refine Finset.sum_eq_zero fun k _ => ?_
                have hKz : K (z + ε) (a j + ε) (a k + ε) = 0 :=
                  hK_zero_edge _ _ _ (by linarith) (by linarith [ha j]) (by linarith [ha k])
                    (by linarith [hmax j (Finset.mem_univ j)])
                    (by linarith [hmax k (Finset.mem_univ k)])
                    (Or.inl (by rw [hjz]))
                rw [hKz, Complex.ofReal_zero, mul_zero]
            rw [tendsto_congr' hrew_sum]
            refine tendsto_const_nhds.mul ((Complex.continuous_re.continuousAt.tendsto).comp ?_)
            refine tendsto_finsetSum _ fun j hj => tendsto_finsetSum _ fun k hk => ?_
            have hjlt : a j < z := (Finset.mem_filter.mp hj).2
            have hklt : a k < z := (Finset.mem_filter.mp hk).2
            exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.continuousAt.tendsto).comp
              (hK_lim z (a j) (a k) hz_pos (ha j) hjlt (ha k) hklt))
          have hlim_zero : (∑ j ∈ lowSet, ∑ k ∈ lowSet, B i j * B j k * B k i *
              ((K_ext z (a j) (a k) : ℝ) : ℂ)).re = 0 := by
            have hle0 : (3 : ℝ) * (∑ j ∈ lowSet, ∑ k ∈ lowSet, B i j * B j k * B k i *
                ((K_ext z (a j) (a k) : ℝ) : ℂ)).re ≤ 0 :=
              le_of_tendsto_of_tendsto hanchor_lim hgap_lim
                (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => (hge_eps ε hε).2)
            have hge0 : 0 ≤ (3 : ℝ) * (∑ j ∈ lowSet, ∑ k ∈ lowSet, B i j * B j k * B k i *
                ((K_ext z (a j) (a k) : ℝ) : ℂ)).re :=
              ge_of_tendsto hanchor_lim
                (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => (hge_eps ε hε).1)
            linarith
          -- Step C: Group `lowSet` by distinct eigenvalue values `vals := lowSet.image a` and apply `posDef_schur_vector_zero`!
          let vals : Finset ℝ := lowSet.image a
          let r : ℕ := vals.card
          let eVals : Fin r ≃ vals := (Fintype.equivFinOfCardEq (Fintype.card_coe vals)).symm
          let u : Fin r → ℝ := fun p => (eVals p).1
          have hu_mem : ∀ p, 0 ≤ u p ∧ u p < z := fun p => by
            obtain ⟨l, hl, hlu⟩ := Finset.mem_image.mp (eVals p).2
            change 0 ≤ (eVals p).1 ∧ (eVals p).1 < z
            rw [← hlu]
            exact ⟨ha l, (Finset.mem_filter.mp hl).2⟩
          have hu_inj : Function.Injective u := fun p q h =>
            eVals.injective (Subtype.ext h)
          have hMpd := hK_pd z hz_pos r u hu_mem hu_inj
          let w : Fin r → ι → ℂ := fun p l => if a l = u p then B l i else 0
          have hgroup : (∑ p : Fin r, ∑ q : Fin r,
              ((K_ext z (u p) (u q) : ℝ) : ℂ) * ∑ j : ι, ∑ k : ι, star (w p j) * B j k * w q k) =
              ∑ j ∈ lowSet, ∑ k ∈ lowSet, B i j * B j k * B k i * ((K_ext z (a j) (a k) : ℝ) : ℂ) := by
            -- Pull `j, k` outside and collapse the unique `p, q` with `u p = a j, u q = a k`!
            have hBij : ∀ j : ι, star (B j i) = B i j := fun j => by
              have := congr_fun (congr_fun hB.isHermitian.eq i) j
              simpa [Matrix.conjTranspose_apply] using this
            calc
              ∑ p : Fin r, ∑ q : Fin r,
                  ((K_ext z (u p) (u q) : ℝ) : ℂ) * ∑ j : ι, ∑ k : ι, star (w p j) * B j k * w q k
                = ∑ p : Fin r, ∑ q : Fin r, ∑ j : ι, ∑ k : ι,
                    ((K_ext z (u p) (u q) : ℝ) : ℂ) * (star (w p j) * B j k * w q k) := by
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
              _ = ∑ j : ι, ∑ k : ι, ∑ p : Fin r, ∑ q : Fin r,
                    ((K_ext z (u p) (u q) : ℝ) : ℂ) * (star (w p j) * B j k * w q k) := by
                    rw [Finset.sum_comm]
                    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
                    conv_lhs => arg 2; ext p; arg 2; ext j; rw [Finset.sum_comm]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ j ∈ lowSet, ∑ k ∈ lowSet,
                    B i j * B j k * B k i * ((K_ext z (a j) (a k) : ℝ) : ℂ) := by
                    rw [← Finset.sum_subset (Finset.filter_subset (fun l => a l < z) Finset.univ) (fun j _ hj => ?_)]
                    · refine Finset.sum_congr rfl fun j hj => ?_
                      rw [← Finset.sum_subset (Finset.filter_subset (fun l => a l < z) Finset.univ) (fun k _ hk => ?_)]
                      · refine Finset.sum_congr rfl fun k hk => ?_
                        let p₀ : Fin r := eVals.symm ⟨a j, Finset.mem_image_of_mem a hj⟩
                        let q₀ : Fin r := eVals.symm ⟨a k, Finset.mem_image_of_mem a hk⟩
                        have hp₀ : u p₀ = a j := by simp [u, p₀]
                        have hq₀ : u q₀ = a k := by simp [u, q₀]
                        rw [Finset.sum_eq_single p₀]
                        · rw [Finset.sum_eq_single q₀]
                          · simp only [w, hp₀, hq₀, ↓reduceIte, hBij j]; ring
                          · intro q _ hqne
                            have hne : a k ≠ u q := fun h => hqne (hu_inj (h.symm.trans hq₀.symm))
                            simp [w, hne]
                          · intro h; exact (h (Finset.mem_univ _)).elim
                        · intro p _ hpne
                          refine Finset.sum_eq_zero fun q _ => ?_
                          have hne : a j ≠ u p := fun h => hpne (hu_inj (h.symm.trans hp₀.symm))
                          simp [w, hne]
                        · intro h; exact (h (Finset.mem_univ _)).elim
                      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
                        have hkz : a k = z := le_antisymm (hmax k (Finset.mem_univ k)) hk
                        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
                        have hne : a k ≠ u q := by linarith [(hu_mem q).2]
                        simp [w, hne]
                    · -- `j ∉ lowSet`: `a j = z ≠ u p` for every `p`, so `w p j = 0`!
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
                      have hjz : a j = z := le_antisymm (hmax j (Finset.mem_univ j)) hj
                      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun p _ =>
                        Finset.sum_eq_zero fun q _ => ?_
                      have hne : a j ≠ u p := by linarith [(hu_mem p).2]
                      simp [w, hne]
          have hBw0 := posDef_schur_vector_zero hMpd hB w (by
            simp only [Matrix.of_apply]; rw [hgroup]; exact hlim_zero)
          -- Evaluate `(B *ᵥ w p₀) i = ∑_{a l = a j0} ‖B l i‖^2 = 0`!
          have hj0_low : j0 ∈ lowSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hmax j0 (Finset.mem_univ j0)) hj0_ne⟩
          let p₀ : Fin r := eVals.symm ⟨a j0, Finset.mem_image_of_mem a hj0_low⟩
          have hp₀ : u p₀ = a j0 := by simp [u, p₀]
          have hveci := congr_fun (hBw0 p₀) i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, w] at hveci
          have hnorm_sum : ∑ l : ι, (if a l = u p₀ then ‖B l i‖ ^ 2 else 0) = 0 := by
            have hre := congr_arg Complex.re hveci
            simp only [Complex.zero_re, Complex.re_sum] at hre
            refine Eq.trans ?_ hre
            refine Finset.sum_congr rfl fun l _ => ?_
            split_ifs
            · have hBil : B i l = star (B l i) := by
                have := congr_fun (congr_fun hB.isHermitian.eq i) l
                simpa [Matrix.conjTranspose_apply] using this.symm
              rw [hBil, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_re]
            · simp
          have hterm0 : (if a j0 = u p₀ then ‖B j0 i‖ ^ 2 else 0) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun l _ => by split_ifs <;> positivity).mp
              hnorm_sum j0 (Finset.mem_univ j0)
          simp only [hp₀, ↓reduceIte] at hterm0
          have hBji0 : B j0 i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
          have hBij : B i j0 = star (B j0 i) := by
            have := congr_fun (congr_fun hB.isHermitian.eq i) j0
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hBij, hBji0, star_zero]
        -- Step D: Block split on `P l := (a l = z)` and induct on `{l // a l ≠ z}`!
        let P : ι → Prop := fun l => a l = z
        have hsplit := bmv_block_split n 3 (by omega) ha P (fun i j hi hj => hred i j hi hj)
        dsimp only at hsplit
        set A1 : Matrix {l : ι // P l} {l : ι // P l} ℂ :=
          Matrix.diagonal (Complex.ofReal ∘ fun l => a l.val)
        set A2 : Matrix {l : ι // ¬ P l} {l : ι // ¬ P l} ℂ :=
          Matrix.diagonal (Complex.ofReal ∘ fun l => a l.val)
        set B1 : Matrix {l : ι // P l} {l : ι // P l} ℂ := B.submatrix Subtype.val Subtype.val
        set B2 : Matrix {l : ι // ¬ P l} {l : ι // ¬ P l} ℂ := B.submatrix Subtype.val Subtype.val
        have hA1_comm : A1 * B1 = B1 * A1 := by
          ext u v
          have hu : a u.1 = z := u.2
          have hv : a v.1 = z := v.2
          simp only [A1, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply, hu, hv]
          ring
        have hA1_psd : A1.PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro l; simp only [Function.comp_apply]; exact Complex.zero_le_real.mpr (ha l.val)
        have hA2_psd : A2.PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro l; simp only [Function.comp_apply]; exact Complex.zero_le_real.mpr (ha l.val)
        have hB1_psd : B1.PosSemidef := hB.submatrix Subtype.val
        have hB2_psd : B2.PosSemidef := hB.submatrix Subtype.val
        have hgap1 : wordAvg n 3 A1 B1 - altTrace n 3 A1 B1 = 0 := by
          rw [wordAvg_of_commute n 3 hA1_comm, altTrace_of_commute hn (by omega) hA1_psd hA1_comm, sub_self]
        rw [heq, sub_self, mul_zero, hgap1, mul_zero, zero_add] at hsplit
        have hcc_ne : (compCount n 3 : ℂ) ≠ 0 := by
          have : 0 < compCount n 3 := by
            rw [compCount_three]
            have : 2 ≤ (n + 1) * (n + 2) := by nlinarith
            omega
          exact Nat.cast_ne_zero.mpr this.ne'
        have hgap2 : wordAvg n 3 A2 B2 = altTrace n 3 A2 B2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hsplit.symm).resolve_left hcc_ne)
        have hcard_lt : Fintype.card {l : ι // ¬ P l} < d := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (p := fun l => ¬ P l) (x := imax) (by simp [P, z])
        have hA2_comm : A2 * B2 = B2 * A2 :=
          ih (Fintype.card {l : ι // ¬ P l}) hcard_lt rfl (fun l => ha l.val) hB2_psd hgap2
        -- Combine `hred`, `hB.isHermitian`, and `hA2_comm` to conclude `A * B = B * A`!
        ext i j
        simp only [A, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
        by_cases hi : a i = z
        · by_cases hj : a j = z
          · rw [hi, hj]; ring
          · rw [hred i j hi hj, mul_zero, zero_mul]
        · by_cases hj : a j = z
          · have hBji : B j i = 0 := hred j i hj hi
            have hBij : B i j = 0 := by
              have := congr_fun (congr_fun hB.isHermitian.eq i) j
              simp only [Matrix.conjTranspose_apply, hBji, star_zero] at this
              exact this.symm
            rw [hBij, mul_zero, zero_mul]
          · have hent := congr_fun (congr_fun hA2_comm ⟨i, hi⟩) ⟨j, hj⟩
            simpa [A2, B2, Matrix.diagonal_mul, Matrix.mul_diagonal] using hent
  -- Transport from diagonal `A` to arbitrary `A.PosSemidef` by unitary diagonalization!
  intro ι _ _ A B hA hB
  constructor
  · intro heq
    let U := hA.isHermitian.eigenvectorUnitary
    let a : ι → ℝ := hA.isHermitian.eigenvalues
    have ha : ∀ i, 0 ≤ a i := fun i => hA.eigenvalues_nonneg i
    let D : Matrix ι ι ℂ := Matrix.diagonal (Complex.ofReal ∘ a)
    let B' : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)
    have hB' : B'.PosSemidef := by
      have h := hB.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)ᴴ
      simpa [B', Matrix.conjTranspose_conjTranspose] using h
    have hA_eq : A = (U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ := spectral_eq hA.isHermitian
    have hB_eq : B = (U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ := by
      simp only [B', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ) (U : Matrix ι ι ℂ)ᴴ, unitary_mul_conjTranspose U,
        Matrix.one_mul, Matrix.mul_one]
    have hD_herm : D.IsHermitian := by
      ext i j; by_cases h : i = j
      · subst h; simp [D]
      · simp [D, h, Ne.symm h]
    have heq' : wordAvg n 3 D B' = altTrace n 3 D B' := by
      rw [hA_eq, hB_eq, wordAvg_conj_unitary, altTrace_conj_unitary n 3 U hD_herm] at heq
      exact heq
    have hcomm' : D * B' = B' * D := hdiag (Fintype.card ι) rfl ha hB' heq'
    rw [hA_eq, hB_eq]
    calc
      (U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ)
        = (U : Matrix ι ι ℂ) * (D * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * B') * (U : Matrix ι ι ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * (D * B') * (U : Matrix ι ι ℂ)ᴴ := by
            rw [unitary_conjTranspose_mul U, Matrix.mul_one]
      _ = (U : Matrix ι ι ℂ) * (B' * D) * (U : Matrix ι ι ℂ)ᴴ := by rw [hcomm']
      _ = (U : Matrix ι ι ℂ) * B' * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * D * (U : Matrix ι ι ℂ)ᴴ := by
            rw [unitary_conjTranspose_mul U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ) := by
            simp only [Matrix.mul_assoc]
  · intro hcomm
    rw [wordAvg_of_commute n 3 hcomm, altTrace_of_commute hn (by omega) hA hcomm]

/-- **Equality characterization for `m = 3`, ALL `n >= 3`**:
`A_{n, 3}(A, B) = Tr((A^{n/3} B)^3) ↔ A * B = B * A` for all `A, B >= 0` in every finite dimension. -/
theorem bmv_m3_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 3 ≤ n) {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    wordAvg n 3 A B = altTrace n 3 A B ↔ A * B = B * A := by
  by_cases hn3 : n = 3
  · subst hn3
    refine bmv_m3_eq_iff_of_lower_pd (n := 3) (by omega) (K := K33) (K_ext := K33)
      (fun a ha => K33_isPSDKernel ha)
      (fun x hx y hy z hz => K33_cyclic_split hx hy hz)
      (fun a x y _ _ _ _ _ h => by
        unfold K33
        rcases h with rfl | rfl <;> simp)
      (fun z x y hz hx0 hxz hy0 hyz => by
        unfold K33
        have h1 : Tendsto (fun ε : ℝ => ((z + ε - (x + ε)) * (z + ε - (y + ε))) /
            ((z + ε + (x + ε)) * (z + ε + (y + ε)))) (𝓝[>] (0 : ℝ))
            (𝓝 (((z - x) * (z - y)) / ((z + x) * (z + y)))) := by
          have hrew : (fun ε : ℝ => ((z + ε - (x + ε)) * (z + ε - (y + ε))) /
              ((z + ε + (x + ε)) * (z + ε + (y + ε)))) =
              fun ε => ((z - x) * (z - y)) / ((z + x + 2 * ε) * (z + y + 2 * ε)) := by
            funext ε; ring
          rw [hrew]
          have hden : Tendsto (fun ε : ℝ => (z + x + 2 * ε) * (z + y + 2 * ε)) (𝓝[>] (0 : ℝ))
              (𝓝 ((z + x) * (z + y))) := by
            have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
            have h2 := hid.const_mul (2 : ℝ)
            simpa using ((tendsto_const_nhds (x := z + x)).add h2).mul ((tendsto_const_nhds (x := z + y)).add h2)
          exact tendsto_const_nhds.div hden (mul_ne_zero (by linarith) (by linarith))
        have h2 : Tendsto (fun ε : ℝ => (z + ε) * (z + ε + 3 * (x + ε)) * (z + ε + 3 * (y + ε)))
            (𝓝[>] (0 : ℝ)) (𝓝 (z * (z + 3 * x) * (z + 3 * y))) := by
          have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
          have ha := (tendsto_const_nhds (x := z)).add hid
          have hb := ha.add (((tendsto_const_nhds (x := x)).add hid).const_mul 3)
          have hc := ha.add (((tendsto_const_nhds (x := y)).add hid).const_mul 3)
          simpa using (ha.mul hb).mul hc
        have h3 : Tendsto (fun ε : ℝ => 8 * (x + ε) ^ 2 * (y + ε) ^ 2 / (x + ε + (y + ε)))
            (𝓝[>] (0 : ℝ)) (𝓝 (8 * x ^ 2 * y ^ 2 / (x + y))) := by
          by_cases hxy0 : x + y = 0
          · have hx_zero : x = 0 := by linarith
            have hy_zero : y = 0 := by linarith
            subst hx_zero hy_zero
            simp only [zero_add, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div]
            have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 8 * ε ^ 2 * ε ^ 2 / (ε + ε) = 4 * ε ^ 3 := by
              filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
              field_simp [hε.ne']; ring
            rw [tendsto_congr' hrew]
            have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
            simpa using (hid.pow 3).const_mul 4
          · have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
            have hnum : Tendsto (fun ε : ℝ => 8 * (x + ε) ^ 2 * (y + ε) ^ 2) (𝓝[>] (0 : ℝ))
                (𝓝 (8 * x ^ 2 * y ^ 2)) := by
              have hx' := ((tendsto_const_nhds (x := x)).add hid).pow 2
              have hy' := ((tendsto_const_nhds (x := y)).add hid).pow 2
              simpa using (tendsto_const_nhds.mul hx').mul hy'
            have hden : Tendsto (fun ε : ℝ => x + ε + (y + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (x + y)) := by
              simpa using ((tendsto_const_nhds (x := x)).add hid).add ((tendsto_const_nhds (x := y)).add hid)
            exact hnum.div hden hxy0
        exact h1.mul (h2.add h3))
      (fun z hz r u hu hinj => K33_lower_posDef hz hu hinj)
      hA hB
  · have hn4 : 4 ≤ n := by omega
    refine bmv_m3_eq_iff_of_lower_pd (n := n) (by omega) (K := K_m3 n) (K_ext := K_m3_ext n)
      (fun a ha => K_m3_isPSDKernel (by omega) ha (Z_ker_isPSDKernel hn4) (X_ker_isPSDKernel hn4))
      (fun x hx y hy z hz => K_m3_cyclic_split (by omega) hx hy hz)
      (fun a x y _ _ _ _ _ h => by
        unfold K_m3
        rcases h with hxa | hya
        · rw [hxa]; simp
        · rw [hya]; simp)
      (fun z x y hz hx0 hxz hy0 hyz => tendsto_K_m3_to_ext hn4 hz ⟨hx0, hxz⟩ ⟨hy0, hyz⟩)
      (fun z hz r u hu hinj => K_m3_lower_posDef hn4 hz hu hinj)
      hA hB

/-! ### Frobenius commutator identity and complete equality characterizations -/

/-- Exact Frobenius commutator identity for Hermitian `X, Y`:
`Re(Tr(X^2 Y^2) - Tr((X Y)^2)) = (1 / 2) ∑_{i, j} ‖(X Y - Y X)_{i j}‖^2`. -/
lemma trace_sq_sub_trace_comm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ((X ^ 2 * Y ^ 2).trace - ((X * Y) ^ 2).trace).re =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ‖(X * Y - Y * X) i j‖ ^ 2 := by
  set C := X * Y - Y * X
  have hCh : Cᴴ = -C := by
    simp only [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX.eq, hY.eq, neg_sub]
  have hfrob : ∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2 = (Cᴴ * C).trace.re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hCC_tr : (C * C).trace = 2 * ((X * Y) ^ 2).trace - 2 * (X ^ 2 * Y ^ 2).trace := by
    have hexp : C * C = X * Y * X * Y - X * Y * Y * X - Y * X * X * Y + Y * X * Y * X := by
      simp only [C]; noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : (X * Y * X * Y).trace = ((X * Y) ^ 2).trace := by
      rw [sq, Matrix.mul_assoc]
    have h2 : (Y * X * Y * X).trace = ((X * Y) ^ 2).trace := by
      rw [sq]
      calc
        (Y * X * Y * X).trace = (Y * (X * Y * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * Y * X * Y).trace := by rw [Matrix.trace_mul_comm]
        _ = (X * Y * (X * Y)).trace := by simp only [Matrix.mul_assoc]
    have h3 : (X * Y * Y * X).trace = (X ^ 2 * Y ^ 2).trace := by
      rw [sq, sq]
      calc
        (X * Y * Y * X).trace = (X * (Y * Y * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (Y * Y * X * X).trace := by rw [Matrix.trace_mul_comm]
        _ = ((Y * Y) * (X * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * X * (Y * Y)).trace := by rw [Matrix.trace_mul_comm]
    have h4 : (Y * X * X * Y).trace = (X ^ 2 * Y ^ 2).trace := by
      rw [sq, sq]
      calc
        (Y * X * X * Y).trace = (Y * (X * X * Y)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * X * Y * Y).trace := by rw [Matrix.trace_mul_comm]
        _ = (X * X * (Y * Y)).trace := by simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, h4]; ring
  rw [hfrob, hCh, Matrix.neg_mul, Matrix.trace_neg, hCC_tr]
  simp only [Complex.neg_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  ring

/-- If `P^{1/2}` and `Q^{1/2}` commute for `P, Q >= 0`, then `P` and `Q` commute. -/
lemma commute_of_sqrt_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hcomm : matRpow P (1 / 2) * matRpow Q (1 / 2) = matRpow Q (1 / 2) * matRpow P (1 / 2)) :
    P * Q = Q * P := by
  have hP1 : matRpow P (1 / 2) * matRpow P (1 / 2) = P := by
    rw [← matRpow_add hP (by positivity) (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      matRpow_one hP]
  have hQ1 : matRpow Q (1 / 2) * matRpow Q (1 / 2) = Q := by
    rw [← matRpow_add hQ (by positivity) (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      matRpow_one hQ]
  rw [← hP1, ← hQ1]
  calc
    matRpow P (1 / 2) * matRpow P (1 / 2) * (matRpow Q (1 / 2) * matRpow Q (1 / 2))
      = matRpow P (1 / 2) * (matRpow P (1 / 2) * matRpow Q (1 / 2)) * matRpow Q (1 / 2) := by
          simp only [Matrix.mul_assoc]
    _ = matRpow P (1 / 2) * (matRpow Q (1 / 2) * matRpow P (1 / 2)) * matRpow Q (1 / 2) := by rw [hcomm]
    _ = (matRpow P (1 / 2) * matRpow Q (1 / 2)) * (matRpow P (1 / 2) * matRpow Q (1 / 2)) := by
          simp only [Matrix.mul_assoc]
    _ = (matRpow Q (1 / 2) * matRpow P (1 / 2)) * (matRpow Q (1 / 2) * matRpow P (1 / 2)) := by rw [hcomm]
    _ = matRpow Q (1 / 2) * (matRpow P (1 / 2) * matRpow Q (1 / 2)) * matRpow P (1 / 2) := by
          simp only [Matrix.mul_assoc]
    _ = matRpow Q (1 / 2) * (matRpow Q (1 / 2) * matRpow P (1 / 2)) * matRpow P (1 / 2) := by rw [hcomm]
    _ = matRpow Q (1 / 2) * matRpow Q (1 / 2) * (matRpow P (1 / 2) * matRpow P (1 / 2)) := by
          simp only [Matrix.mul_assoc]

/-- **Theorem 1(i) complete equality characterization**:
For every finite dimension, all `A, B >= 0`, and all `n >= 1, m >= 2` with `min n m ≤ 3` or
`(n, m) = (4, 4)`, `A_{n, m}(A, B) = Tr((A^{n/m} B)^m)` if and only if `A * B = B * A`. -/
theorem bmv_E_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    wordAvg n m A B = altTrace n m A B ↔ A * B = B * A := by
  constructor
  · intro heq
    rcases hnm with hmin | ⟨rfl, rfl⟩
    · by_cases hm2 : m = 2
      · subst hm2; exact (bmv_m2_eq_iff hn hA hB.isHermitian).mp (congr_arg Complex.re heq).symm
      · by_cases hm3 : m = 3
        · subst hm3
          by_cases hn3 : 3 ≤ n
          · exact (bmv_m3_eq_iff hn3 hA hB).mp heq
          · -- `n ∈ {1, 2}, m = 3`
            by_cases hn2 : n = 2
            · subst hn2
              have h1 := altTrace_le_swap (n := 2) (m := 3) (by omega) (by omega) hA hB
              have h2 := bmv_m2 (n := 3) hB hA.isHermitian
              have hre : (altTrace 3 2 B A).re = (wordAvg 3 2 B A).re := by
                have h3 : (altTrace 2 3 A B).re = (wordAvg 3 2 B A).re := by
                  rw [← heq, wordAvg_swap]
                linarith
              exact ((bmv_m2_eq_iff (by omega) hB hA.isHermitian).mp hre).symm
            · -- `n = 1, m = 3`
              have hn1 : n = 1 := by omega
              subst hn1
              have hBm : (B ^ 3).PosSemidef := by
                rw [← matRpow_natCast hB (by omega)]; exact matRpow_posSemidef hB _
              have halt := alt_trace_mono hA hBm (r := 1 / (3 : ℝ)) (s := 1 / 2)
                (by positivity) (by norm_num)
              have hL : altTrace 1 3 A B =
                  (matRpow (matRpow (B ^ 3) ((1 / (3 : ℝ)) / 2) * matRpow A (1 / (3 : ℝ)) *
                    matRpow (B ^ 3) ((1 / (3 : ℝ)) / 2)) (1 / (1 / (3 : ℝ)))).trace := by
                simpa [pow_one] using altTrace_eq_alt_Y (n := 1) (m := 3) (by omega) (by omega) hA hB
              have hR : (matRpow (matRpow (B ^ 3) ((1 / 2 : ℝ) / 2) * matRpow A (1 / 2) *
                  matRpow (B ^ 3) ((1 / 2 : ℝ) / 2)) (1 / (1 / 2 : ℝ))).trace =
                  ((matRpow A (1 / 2) * matRpow (B ^ 3) (1 / 2)) ^ 2).trace := by
                have hY_psd : (matRpow (B ^ 3) (1 / 4) * matRpow A (1 / 2) *
                    matRpow (B ^ 3) (1 / 4)).PosSemidef := by
                  have h := (matRpow_posSemidef hA (1 / 2)).mul_mul_conjTranspose_same
                    (matRpow (B ^ 3) (1 / 4))
                  rwa [(matRpow_isHermitian hBm.isHermitian _).eq] at h
                rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
                  show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num,
                  matRpow_natCast hY_psd (by omega), trace_sandwich_pow _ _ (by omega)]
                have hQ2 : matRpow (B ^ 3) (1 / 4) * matRpow (B ^ 3) (1 / 4) = matRpow (B ^ 3) (1 / 2) := by
                  rw [← matRpow_add hBm (by positivity) (by positivity)]
                  congr 1; norm_num
                rw [hQ2]
              have hword : wordAvg 1 3 A B = (A * B ^ 3).trace := by
                rw [wordAvg_swap, bmv_m1_eq 3 B A, Matrix.trace_mul_comm]
              have hA_sq : matRpow A (1 / 2) ^ 2 = A := by
                rw [sq, ← matRpow_add hA (by positivity) (by positivity),
                  show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hA]
              have hBm_sq : matRpow (B ^ 3) (1 / 2) ^ 2 = B ^ 3 := by
                rw [sq, ← matRpow_add hBm (by positivity) (by positivity),
                  show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hBm]
              have hfrob := trace_sq_sub_trace_comm_sq
                (matRpow_isHermitian hA.isHermitian (1 / 2))
                (matRpow_isHermitian hBm.isHermitian (1 / 2))
              rw [hA_sq, hBm_sq] at hfrob
              have hnn : 0 ≤ ((A * B ^ 3).trace - ((matRpow A (1 / 2) * matRpow (B ^ 3) (1 / 2)) ^ 2).trace).re := by
                rw [hfrob]; positivity
              have hle0 : ((A * B ^ 3).trace - ((matRpow A (1 / 2) * matRpow (B ^ 3) (1 / 2)) ^ 2).trace).re ≤ 0 := by
                rw [Complex.sub_re, ← hword, heq, hL, ← hR]; linarith
              have hsum0 : ∑ i : ι, ∑ j : ι, ‖((matRpow A (1 / 2) * matRpow (B ^ 3) (1 / 2) -
                  matRpow (B ^ 3) (1 / 2) * matRpow A (1 / 2)) : Matrix ι ι ℂ) i j‖ ^ 2 = 0 := by linarith
              have hcomm_half : matRpow A (1 / 2) * matRpow (B ^ 3) (1 / 2) =
                  matRpow (B ^ 3) (1 / 2) * matRpow A (1 / 2) := by
                rw [← sub_eq_zero]; ext i j
                have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
                  Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
                have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 j (Finset.mem_univ j)
                exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
              have hAB3 : A * B ^ 3 = B ^ 3 * A := commute_of_sqrt_commute hA hBm hcomm_half
              have hB_eq : matRpow (B ^ 3) (1 / 3) = B := by
                rw [← matRpow_natCast hB (by omega), matRpow_mul_posSemidef hB (by norm_num) (by norm_num)]
                have : ((3 : ℕ) : ℝ) * (1 / 3) = 1 := by norm_num
                rw [this, matRpow_one hB]
              have hcomm_B := matRpow_commute_of_commute hBm.isHermitian hAB3.symm (1 / 3)
              rw [hB_eq] at hcomm_B
              exact hcomm_B.symm
        · -- `m >= 4`, so `n <= 3` and `n < m`!
          have hn3 : n ≤ 3 := by omega
          by_cases hn1 : n = 1
          · subst hn1
            have hBm : (B ^ m).PosSemidef := by
              rw [← matRpow_natCast hB (by omega)]; exact matRpow_posSemidef hB _
            have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
            have halt := alt_trace_mono hA hBm (by positivity) h1m_le
            have hL : altTrace 1 m A B =
                (matRpow (matRpow (B ^ m) ((1 / (m : ℝ)) / 2) * matRpow A (1 / (m : ℝ)) *
                  matRpow (B ^ m) ((1 / (m : ℝ)) / 2)) (1 / (1 / (m : ℝ)))).trace := by
              simpa [pow_one] using altTrace_eq_alt_Y (n := 1) (m := m) (by omega) (by omega) hA hB
            have hR : (matRpow (matRpow (B ^ m) ((1 / 2 : ℝ) / 2) * matRpow A (1 / 2) *
                matRpow (B ^ m) ((1 / 2 : ℝ) / 2)) (1 / (1 / 2 : ℝ))).trace =
                ((matRpow A (1 / 2) * matRpow (B ^ m) (1 / 2)) ^ 2).trace := by
              have hY_psd : (matRpow (B ^ m) (1 / 4) * matRpow A (1 / 2) *
                  matRpow (B ^ m) (1 / 4)).PosSemidef := by
                have h := (matRpow_posSemidef hA (1 / 2)).mul_mul_conjTranspose_same
                  (matRpow (B ^ m) (1 / 4))
                rwa [(matRpow_isHermitian hBm.isHermitian _).eq] at h
              rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
                show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num,
                matRpow_natCast hY_psd (by omega), trace_sandwich_pow _ _ (by omega)]
              have hQ2 : matRpow (B ^ m) (1 / 4) * matRpow (B ^ m) (1 / 4) = matRpow (B ^ m) (1 / 2) := by
                rw [← matRpow_add hBm (by positivity) (by positivity)]
                congr 1; norm_num
              rw [hQ2]
            have hword : wordAvg 1 m A B = (A * B ^ m).trace := by
              rw [wordAvg_swap, bmv_m1_eq m B A, Matrix.trace_mul_comm]
            have hA_sq : matRpow A (1 / 2) ^ 2 = A := by
              rw [sq, ← matRpow_add hA (by positivity) (by positivity),
                show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hA]
            have hBm_sq : matRpow (B ^ m) (1 / 2) ^ 2 = B ^ m := by
              rw [sq, ← matRpow_add hBm (by positivity) (by positivity),
                show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hBm]
            have hfrob := trace_sq_sub_trace_comm_sq
              (matRpow_isHermitian hA.isHermitian (1 / 2))
              (matRpow_isHermitian hBm.isHermitian (1 / 2))
            rw [hA_sq, hBm_sq] at hfrob
            have hnn : 0 ≤ ((A * B ^ m).trace - ((matRpow A (1 / 2) * matRpow (B ^ m) (1 / 2)) ^ 2).trace).re := by
              rw [hfrob]; positivity
            have hle0 : ((A * B ^ m).trace - ((matRpow A (1 / 2) * matRpow (B ^ m) (1 / 2)) ^ 2).trace).re ≤ 0 := by
              rw [Complex.sub_re, ← hword, heq, hL, ← hR]; linarith
            have hsum0 : ∑ i : ι, ∑ j : ι, ‖(matRpow A (1 / 2) * matRpow (B ^ m) (1 / 2) -
                matRpow (B ^ m) (1 / 2) * matRpow A (1 / 2)) i j‖ ^ 2 = 0 := by linarith
            have hcomm_half : matRpow A (1 / 2) * matRpow (B ^ m) (1 / 2) =
                matRpow (B ^ m) (1 / 2) * matRpow A (1 / 2) := by
              rw [← sub_eq_zero]; ext i j
              have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
              have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 j (Finset.mem_univ j)
              exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
            have hABm : A * B ^ m = B ^ m * A := commute_of_sqrt_commute hA hBm hcomm_half
            have hB_eq : matRpow (B ^ m) (1 / (m : ℝ)) = B := by
              rw [← matRpow_natCast hB (by omega), matRpow_mul_posSemidef hB hm0 (by positivity),
                mul_one_div_cancel hm0.ne', matRpow_one hB]
            have hcomm_B := matRpow_commute_of_commute hBm.isHermitian hABm.symm (1 / (m : ℝ))
            rw [hB_eq] at hcomm_B
            exact hcomm_B.symm
          · -- `n ∈ {2, 3}`, `m >= 4`: swap letters to `(m, n)`!
            have h1 := altTrace_le_swap hn (by omega : n ≤ m) hA hB
            have h2 : (altTrace m n B A).re ≤ (wordAvg m n B A).re :=
              bmv_E_main (by omega) hn (Or.inl (by omega)) hB hA
            have hre : (altTrace m n B A).re = (wordAvg m n B A).re := by
              have h3 : (altTrace n m A B).re = (wordAvg m n B A).re := by rw [← heq, wordAvg_swap]
              linarith
            have heq_swap : wordAvg m n B A = altTrace m n B A := by
              apply Complex.ext
              · exact hre.symm
              · rw [wordAvg_im m n hB.isHermitian hA.isHermitian,
                  altTrace_im m n hB.isHermitian hA.isHermitian]
            have hBA : B * A = A * B := by
              by_cases hn2 : n = 2
              · subst hn2; exact (bmv_m2_eq_iff (by omega) hB hA.isHermitian).mp hre
              · have hn3' : n = 3 := by omega
                subst hn3'
                exact (bmv_m3_eq_iff (by omega) hB hA).mp heq_swap
            exact hBA.symm
    · have h44 : altTrace 4 4 A B = ((A * B) ^ 4).trace := by
        unfold altTrace
        have h1 : ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 := by norm_num
        rw [h1, matRpow_one hA]
      rw [h44] at heq
      exact (bmv_44_hermitian_eq_iff hA hB.isHermitian).mp (congr_arg Complex.re heq).symm
  · intro hcomm
    rw [wordAvg_of_commute n m hcomm, altTrace_of_commute hn (by omega) hA hcomm]

/-- **Theorem 1(ii) complete equality characterization**:
For every finite dimension, all Hermitian `α, β`, and all `n, m >= 1` with `min n m ≤ 3` or
`(n, m) = (4, 4)`, `A_{n, m}(e^α, e^β) = Tr(e^{nα + mβ})` if and only if `α * β = β * α`. -/
theorem bmv_L_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    {α β : Matrix ι ι ℂ} (hα : α.IsHermitian) (hβ : β.IsHermitian) :
    wordAvg n m (matExp α) (matExp β) = (matExp ((n : ℝ) • α + (m : ℝ) • β)).trace ↔
      α * β = β * α := by
  have hnα : ((n : ℝ) • α).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hα.eq]
  have hmβ : ((m : ℝ) • β).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hβ.eq]
  constructor
  · intro heq
    by_cases hm2 : 2 ≤ m
    · -- `m >= 2`: force equality in `(E)` for `(e^α, e^β)`!
      have h1 := trace_matExp_le_altTrace hn hm hα hβ
      have h2 := bmv_E_main hn hm hnm (matExp_posSemidef hα) (matExp_posSemidef hβ)
      have hre : (wordAvg n m (matExp α) (matExp β)).re =
          (altTrace n m (matExp α) (matExp β)).re := by
        rw [heq] at h2 ⊢; linarith
      have heq_E : wordAvg n m (matExp α) (matExp β) = altTrace n m (matExp α) (matExp β) := by
        apply Complex.ext
        · exact hre
        · rw [wordAvg_im n m (matExp_isHermitian hα) (matExp_isHermitian hβ),
            altTrace_im n m (matExp_isHermitian hα) (matExp_isHermitian hβ)]
      have hcomm_exp := (bmv_E_eq_iff hn hm2 hnm (matExp_posSemidef hα) (matExp_posSemidef hβ)).mp heq_E
      exact (matExp_commute_iff hα hβ).mp hcomm_exp
    · have hm1 : m = 1 := by omega
      subst hm1
      by_cases hn2 : 2 ≤ n
      · -- `m = 1, n >= 2`: swap `(α, n)` with `(β, 1)`!
        have heq_sw : wordAvg 1 n (matExp β) (matExp α) =
            (matExp (((1 : ℕ) : ℝ) • β + (n : ℝ) • α)).trace := by
          rw [wordAvg_swap, heq, add_comm]
        have h1 := trace_matExp_le_altTrace (n := 1) (m := n) (by omega) (by omega) hβ hα
        have h2 := bmv_E_main (n := 1) (m := n) (by omega) (by omega) (Or.inl (by omega))
          (matExp_posSemidef hβ) (matExp_posSemidef hα)
        have hre : (wordAvg 1 n (matExp β) (matExp α)).re =
            (altTrace 1 n (matExp β) (matExp α)).re := by
          rw [heq_sw] at h2 ⊢; linarith
        have heq_E : wordAvg 1 n (matExp β) (matExp α) = altTrace 1 n (matExp β) (matExp α) := by
          apply Complex.ext
          · exact hre
          · rw [wordAvg_im 1 n (matExp_isHermitian hβ) (matExp_isHermitian hα),
              altTrace_im 1 n (matExp_isHermitian hβ) (matExp_isHermitian hα)]
        have hcomm_exp := (bmv_E_eq_iff (n := 1) (m := n) (by omega) hn2 (Or.inl (by omega))
          (matExp_posSemidef hβ) (matExp_posSemidef hα)).mp heq_E
        exact ((matExp_commute_iff hβ hα).mp hcomm_exp).symm
      · -- `n = m = 1`: Golden-Thompson equality via `r → 0+` vs `s = 1/2` + Frobenius!
        have hn1 : n = 1 := by omega
        subst hn1
        simp only [Nat.cast_one, one_smul] at heq
        have hlim := (Complex.continuous_re.continuousAt.tendsto).comp
          (tendsto_lie_trotter_trace hα hβ)
        have hle_half : (matExp (α + β)).trace.re ≤
            (matRpow (matRpow (matExp β) ((1 / 2 : ℝ) / 2) * matRpow (matExp α) (1 / 2) *
              matRpow (matExp β) ((1 / 2 : ℝ) / 2)) (1 / (1 / 2 : ℝ))).trace.re := by
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r ⟨hr0, hr2⟩
          show (matRpow (matExp ((r / 2) • β) * matExp (r • α) * matExp ((r / 2) • β)) (1 / r)).trace.re ≤ _
          rw [← matExp_rpow hα r, ← matExp_rpow hβ (r / 2)]
          exact alt_trace_mono (matExp_posSemidef hα) (matExp_posSemidef hβ) hr0 hr2.le
        have hR : (matRpow (matRpow (matExp β) ((1 / 2 : ℝ) / 2) * matRpow (matExp α) (1 / 2) *
            matRpow (matExp β) ((1 / 2 : ℝ) / 2)) (1 / (1 / 2 : ℝ))).trace =
            ((matRpow (matExp α) (1 / 2) * matRpow (matExp β) (1 / 2)) ^ 2).trace := by
          have hY_psd : (matRpow (matExp β) (1 / 4) * matRpow (matExp α) (1 / 2) *
              matRpow (matExp β) (1 / 4)).PosSemidef := by
            have h := (matRpow_posSemidef (matExp_posSemidef hα) (1 / 2)).mul_mul_conjTranspose_same
              (matRpow (matExp β) (1 / 4))
            rwa [(matRpow_isHermitian (matExp_isHermitian hβ) _).eq] at h
          rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
            show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num,
            matRpow_natCast hY_psd (by omega), trace_sandwich_pow _ _ (by omega)]
          have hQ2 : matRpow (matExp β) (1 / 4) * matRpow (matExp β) (1 / 4) =
              matRpow (matExp β) (1 / 2) := by
            rw [← matRpow_add (matExp_posSemidef hβ) (by positivity) (by positivity)]
            congr 1; norm_num
          rw [hQ2]
        have hword : wordAvg 1 1 (matExp α) (matExp β) = (matExp α * matExp β).trace := by
          simpa [pow_one] using bmv_m1_eq 1 (matExp α) (matExp β)
        have hA_sq : matRpow (matExp α) (1 / 2) ^ 2 = matExp α := by
          rw [sq, ← matRpow_add (matExp_posSemidef hα) (by positivity) (by positivity),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one (matExp_posSemidef hα)]
        have hB_sq : matRpow (matExp β) (1 / 2) ^ 2 = matExp β := by
          rw [sq, ← matRpow_add (matExp_posSemidef hβ) (by positivity) (by positivity),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one (matExp_posSemidef hβ)]
        have hfrob := trace_sq_sub_trace_comm_sq
          (matRpow_isHermitian (matExp_isHermitian hα) (1 / 2))
          (matRpow_isHermitian (matExp_isHermitian hβ) (1 / 2))
        rw [hA_sq, hB_sq] at hfrob
        have hnn : 0 ≤ ((matExp α * matExp β).trace -
            ((matRpow (matExp α) (1 / 2) * matRpow (matExp β) (1 / 2)) ^ 2).trace).re := by
          rw [hfrob]; positivity
        have hle0 : ((matExp α * matExp β).trace -
            ((matRpow (matExp α) (1 / 2) * matRpow (matExp β) (1 / 2)) ^ 2).trace).re ≤ 0 := by
          rw [Complex.sub_re, ← hword, heq, ← hR]; linarith
        have hsum0 : ∑ i : ι, ∑ j : ι, ‖(matRpow (matExp α) (1 / 2) * matRpow (matExp β) (1 / 2) -
            matRpow (matExp β) (1 / 2) * matRpow (matExp α) (1 / 2)) i j‖ ^ 2 = 0 := by linarith
        have hcomm_half : matRpow (matExp α) (1 / 2) * matRpow (matExp β) (1 / 2) =
            matRpow (matExp β) (1 / 2) * matRpow (matExp α) (1 / 2) := by
          rw [← sub_eq_zero]; ext i j
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 j (Finset.mem_univ j)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
        have hcomm_exp := commute_of_sqrt_commute (matExp_posSemidef hα) (matExp_posSemidef hβ) hcomm_half
        exact (matExp_commute_iff hα hβ).mp hcomm_exp
  · intro hcomm
    have hcomm_exp : matExp α * matExp β = matExp β * matExp α :=
      (matExp_commute_iff hα hβ).mpr hcomm
    rw [wordAvg_of_commute n m hcomm_exp, matExp_pow hα n hn, matExp_pow hβ m hm]
    congr 1
    have hcomm_nm : ((n : ℝ) • α) * ((m : ℝ) • β) = ((m : ℝ) • β) * ((n : ℝ) • α) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hcomm, smul_comm]
    exact (matExp_add_of_commute hnα hmβ hcomm_nm).symm

end
end RefinedBMV
