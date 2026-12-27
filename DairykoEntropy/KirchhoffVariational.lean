module

public import DairykoEntropy.MatrixTree

@[expose] public section

/-!
# Theorem 4: Unified Kirchhoff Matrix-Tree Variational Theorem on `alpha in (0, inf]`

Proves Theorem 4 of the audited Dairyko et al. (2017) resolution:
For every connected graph `G` on `n >= 3` vertices with `m` edges satisfying the Kirchhoff
spanning-tree threshold `tau(G) >= (m / (n - 1))^(n - 1)`, we have
`graphRenyiEntropy alpha (starGraph n) <= graphRenyiEntropy alpha G`
for EVERY `alpha > 0` (and `alpha = inf` via `graphMinEntropy_ge_star`), with equality if and
only if `G ≃g starGraph n`.

Immediate graph-class corollaries proved unconditionally for ALL `alpha > 0`:
- `cor_trees_star_min`: all trees (`n >= 3`, `tau = 1 >= 1`);
- `cor_unicyclic_star_min`: all connected unicyclic graphs (`n >= 3`, `tau >= 3 > e`);
- `cor_bicyclic_star_min`: all connected bicyclic graphs (`n >= 4`, `tau >= 8 > e^2`).

The variational proof avoids abstract Lagrange-multiplier / manifold machinery by using
simultaneous strict convexity of `w_alpha(z) = z * phi'_alpha(z)` across all `alpha > 0`
together with 1D intermediate-value-theorem multiplicative perturbations
`(a e^(s+delta), b e^(-s+delta), c e^(-2*delta))` and Cauchy MVT.
-/

namespace DairykoEntropy

open scoped BigOperators Topology
open SimpleGraph Finset Real Filter

/-! ## Section 1: Unified Strictly Convex Potential `phiAlpha` and `wAlpha` -/

/-- Unified convex potential `phi_alpha(z)` whose sum is minimized iff `H_alpha` is maximized:
`-z^alpha` for `0 < alpha < 1`, `z log z` for `alpha = 1`, `z^alpha` for `alpha > 1`. -/
noncomputable def phiAlpha (α z : ℝ) : ℝ :=
  if α < 1 then -(z ^ α) else if α = 1 then z * Real.log z else z ^ α

/-- First derivative `phi'_alpha(z)` on `(0, inf)`. -/
noncomputable def phiAlphaDeriv (α z : ℝ) : ℝ :=
  if α < 1 then -(α * z ^ (α - 1)) else if α = 1 then Real.log z + 1 else α * z ^ (α - 1)

/-- Auxiliary function `w_alpha(z) = z * phi'_alpha(z)`, strictly convex on `(0, inf)` for EVERY `alpha > 0`. -/
noncomputable def wAlpha (α z : ℝ) : ℝ :=
  if α < 1 then -(α * z ^ α) else if α = 1 then z * (Real.log z + 1) else α * z ^ α

/-- First derivative `w'_alpha(z)` on `(0, inf)`. -/
noncomputable def wAlphaDeriv (α z : ℝ) : ℝ :=
  if α < 1 then -(α ^ 2 * z ^ (α - 1)) else if α = 1 then Real.log z + 2 else α ^ 2 * z ^ (α - 1)

/-- Second derivative `w''_alpha(z) > 0` on `(0, inf)` for EVERY `alpha > 0`. -/
noncomputable def wAlphaDeriv2 (α z : ℝ) : ℝ :=
  if α < 1 then α ^ 2 * (1 - α) * z ^ (α - 2)
  else if α = 1 then z⁻¹
  else α ^ 2 * (α - 1) * z ^ (α - 2)

lemma wAlpha_eq_mul_phiAlphaDeriv {α z : ℝ} (hz : 0 < z) :
    wAlpha α z = z * phiAlphaDeriv α z := by
  unfold wAlpha phiAlphaDeriv
  have hpow : z * z ^ (α - 1) = z ^ α := by
    conv_rhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add hz, Real.rpow_one]
  split_ifs
  · calc -(α * z ^ α) = -(α * (z * z ^ (α - 1))) := by rw [hpow]
      _ = z * -(α * z ^ (α - 1)) := by ring
  · ring
  · calc α * z ^ α = α * (z * z ^ (α - 1)) := by rw [hpow]
      _ = z * (α * z ^ (α - 1)) := by ring

lemma hasDerivAt_phiAlpha {α z : ℝ} (hz : 0 < z) :
    HasDerivAt (phiAlpha α) (phiAlphaDeriv α z) z := by
  unfold phiAlpha phiAlphaDeriv
  split_ifs with hlt heq
  · exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := α)).neg
  · have hd := (hasDerivAt_id z).mul (Real.hasDerivAt_log (ne_of_gt hz))
    exact hd.congr_deriv (by simp [mul_inv_cancel₀ (ne_of_gt hz), add_comm])
  · exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := α)

lemma hasDerivAt_wAlpha {α z : ℝ} (hz : 0 < z) :
    HasDerivAt (wAlpha α) (wAlphaDeriv α z) z := by
  unfold wAlpha wAlphaDeriv
  split_ifs with hlt heq
  · exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := α)).const_mul α).neg.congr_deriv
      (by ring)
  · have hd := (hasDerivAt_id z).mul ((Real.hasDerivAt_log (ne_of_gt hz)).add_const 1)
    exact hd.congr_deriv (by
      simp only [id_eq, one_mul, mul_inv_cancel₀ (ne_of_gt hz)]; ring)
  · exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := α)).const_mul α).congr_deriv
      (by ring)

lemma hasDerivAt_wAlphaDeriv {α z : ℝ} (hz : 0 < z) :
    HasDerivAt (wAlphaDeriv α) (wAlphaDeriv2 α z) z := by
  unfold wAlphaDeriv wAlphaDeriv2
  split_ifs with hlt heq
  · exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := α - 1)).const_mul (α ^ 2)).neg.congr_deriv
      (by rw [show α - 1 - 1 = α - 2 by ring]; ring)
  · exact (Real.hasDerivAt_log (ne_of_gt hz)).add_const 2
  · exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := α - 1)).const_mul (α ^ 2)).congr_deriv
      (by rw [show α - 1 - 1 = α - 2 by ring]; ring)

lemma wAlphaDeriv2_pos {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    0 < wAlphaDeriv2 α z := by
  unfold wAlphaDeriv2
  split_ifs with hlt heq
  · have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < z ^ (α - 2) := Real.rpow_pos_of_pos hz _
    positivity
  · exact inv_pos.mpr hz
  · have h1 : 0 < α - 1 := by
      have : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      linarith
    have h2 : 0 < z ^ (α - 2) := Real.rpow_pos_of_pos hz _
    positivity

lemma phiAlphaDeriv_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (phiAlphaDeriv α) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  unfold phiAlphaDeriv
  split_ifs with hlt heq
  · -- -α z^(α - 1): α - 1 < 0 so z^(α - 1) strictly decreases, -α z^(α - 1) strictly increases!
    have hdec : b ^ (α - 1) < a ^ (α - 1) :=
      Real.rpow_lt_rpow_of_neg ha0 hab (by linarith)
    nlinarith
  · exact add_lt_add_left (Real.log_lt_log ha0 hab) 1
  · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hinc : a ^ (α - 1) < b ^ (α - 1) := Real.rpow_lt_rpow (le_of_lt ha0) hab (by linarith)
    nlinarith

lemma wAlphaDeriv_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (wAlphaDeriv α) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun z hz => (hasDerivAt_wAlphaDeriv hz).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    rw [(hasDerivAt_wAlphaDeriv hz).deriv]
    exact wAlphaDeriv2_pos hα hz

lemma wAlpha_slope_strictMono {α a b c : ℝ} (hα : 0 < α) (hc : 0 < c) (hcb : c < b) (hba : b < a) :
    (wAlpha α b - wAlpha α c) / (b - c) < (wAlpha α a - wAlpha α b) / (a - b) := by
  obtain ⟨ξ₁, hξ₁, hd₁⟩ := exists_deriv_eq_slope (wAlpha α) hba
    (fun z hz => (hasDerivAt_wAlpha (by linarith [hz.1])).continuousAt.continuousWithinAt)
    (fun z hz => (hasDerivAt_wAlpha (by linarith [hz.1])).differentiableAt.differentiableWithinAt)
  obtain ⟨ξ₂, hξ₂, hd₂⟩ := exists_deriv_eq_slope (wAlpha α) hcb
    (fun z hz => (hasDerivAt_wAlpha (by linarith [hz.1])).continuousAt.continuousWithinAt)
    (fun z hz => (hasDerivAt_wAlpha (by linarith [hz.1])).differentiableAt.differentiableWithinAt)
  rw [(hasDerivAt_wAlpha (by linarith [hξ₁.1])).deriv] at hd₁
  rw [(hasDerivAt_wAlpha (by linarith [hξ₂.1])).deriv] at hd₂
  rw [← hd₁, ← hd₂]
  exact wAlphaDeriv_strictMonoOn hα (Set.mem_Ioi.mpr (by linarith [hξ₂.1]))
    (Set.mem_Ioi.mpr (by linarith [hξ₁.1])) (lt_trans hξ₂.2 hξ₁.1)

lemma wAlpha_secant_lt_deriv {α x y : ℝ} (hα : 0 < α) (hy : 0 < y) (hyx : y < x) :
    (wAlpha α x - wAlpha α y) / (x - y) < wAlphaDeriv α x := by
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (wAlpha α) hyx
    (fun z hz => (hasDerivAt_wAlpha (by linarith [hz.1])).continuousAt.continuousWithinAt)
    (fun z hz => (hasDerivAt_wAlpha (by linarith [hz.1])).differentiableAt.differentiableWithinAt)
  rw [(hasDerivAt_wAlpha (by linarith [hξ.1])).deriv] at hd
  rw [← hd]
  exact wAlphaDeriv_strictMonoOn hα (Set.mem_Ioi.mpr (by linarith [hξ.1]))
    (Set.mem_Ioi.mpr (by linarith)) hξ.2

/-! ## Section 2: Compact Kirchhoff Manifold and 1D-IVT Multiplicative Perturbations -/

/-- Compact Kirchhoff manifold `{mu in R^N_{>0} : sum mu_i = 2N, prod mu_i = P}`. -/
def kirchhoffManifold (N : ℕ) (P : ℝ) : Set (Fin N → ℝ) :=
  {μ | (∀ i, 0 < μ i) ∧ (∑ i : Fin N, μ i = 2 * (N : ℝ)) ∧ (∏ i : Fin N, μ i = P)}

/-- Exact symmetric second-difference Cauchy MVT:
`u(c + s) + u(c - s) - 2 u(c) = s^2 * u''(xi)` for some `xi in (c - s, c + s)`. -/
lemma symmetric_second_diff_mvt {u u' u'' : ℝ → ℝ} {c s : ℝ} (hs : 0 < s)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (u'' t) t) :
    ∃ ξ ∈ Set.Ioo (c - s) (c + s), u (c + s) + u (c - s) - 2 * u c = s ^ 2 * u'' ξ := by
  let g : ℝ → ℝ := fun t => u (c + t) + u (c - t) - 2 * u c
  have hdg : ∀ t, HasDerivAt g (u' (c + t) - u' (c - t)) t := by
    intro t
    have h1 : HasDerivAt (fun v => u (c + v)) (u' (c + t)) t :=
      ((hu (c + t)).comp t ((hasDerivAt_id t).const_add c)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun v => u (c - v)) (-(u' (c - t))) t :=
      ((hu (c - t)).comp t ((hasDerivAt_const t c).fun_sub (hasDerivAt_id t))).congr_deriv (by ring)
    exact ((h1.fun_add h2).sub_const (2 * u c)).congr_deriv (by ring)
  have hdsq : ∀ t, HasDerivAt (fun v : ℝ => v ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨t₁, ht₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g (fun t => u' (c + t) - u' (c - t))
    hs (fun t _ => (hdg t).continuousAt.continuousWithinAt) (fun t _ => hdg t)
    (fun t : ℝ => t ^ 2) (fun t => 2 * t)
    (fun t _ => (hdsq t).continuousAt.continuousWithinAt) (fun t _ => hdsq t)
  have hg0 : g 0 = 0 := by dsimp [g]; simp; ring
  rw [hg0, sub_zero, zero_pow two_ne_zero, sub_zero] at hratio
  obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_eq_slope u' (by linarith [ht₁.1] : c - t₁ < c + t₁)
    (fun t _ => (hu' t).continuousAt.continuousWithinAt)
    (fun t _ => (hu' t).differentiableAt.differentiableWithinAt)
  rw [(hu' ξ).deriv] at hdξ
  have hdiff_u' : u' (c + t₁) - u' (c - t₁) = (2 * t₁) * u'' ξ := by
    have hden : (c + t₁) - (c - t₁) = 2 * t₁ := by ring
    rw [hden] at hdξ
    have hne : 2 * t₁ ≠ 0 := by linarith [ht₁.1]
    have h1 := (eq_div_iff hne).mp hdξ
    linarith
  rw [hdiff_u'] at hratio
  have h2t1 : 2 * t₁ ≠ 0 := by linarith [ht₁.1]
  have hgs : g s = s ^ 2 * u'' ξ := by
    apply mul_left_cancel₀ h2t1
    linarith
  exact ⟨ξ, ⟨by linarith [hξ.1, ht₁.2], by linarith [hξ.2, ht₁.2]⟩, hgs⟩

/-- Standalone MVT helper for `u(c₀ + t) - u(c₀) = t * u'(c₀ + θ)` with `|θ| <= |t|`. -/
lemma mvt_shift {u u' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t) (c₀ t : ℝ) :
    ∃ θ : ℝ, |θ| ≤ |t| ∧ u (c₀ + t) - u c₀ = t * u' (c₀ + θ) := by
  by_cases ht0 : t = 0
  · subst ht0; exact ⟨0, le_refl _, by simp⟩
  · have hderiv : ∀ v : ℝ, HasDerivAt (fun r => u (c₀ + r)) (u' (c₀ + v)) v := fun v =>
      ((hu (c₀ + v)).comp v ((hasDerivAt_id v).const_add c₀)).congr_deriv (by ring)
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · obtain ⟨θ, hθ, hdθ⟩ := exists_deriv_eq_slope (fun r => u (c₀ + r)) hlt
        (fun v _ => (hderiv v).continuousAt.continuousWithinAt)
        (fun v _ => (hderiv v).differentiableAt.differentiableWithinAt)
      rw [(hderiv θ).deriv, add_zero, zero_sub] at hdθ
      have heq : u (c₀ + t) - u c₀ = t * u' (c₀ + θ) := by
        have h1 := (eq_div_iff (show -t ≠ 0 by linarith)).mp hdθ
        linarith
      refine ⟨θ, ?_, heq⟩
      rw [abs_of_neg hlt, abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    · obtain ⟨θ, hθ, hdθ⟩ := exists_deriv_eq_slope (fun r => u (c₀ + r)) hgt
        (fun v _ => (hderiv v).continuousAt.continuousWithinAt)
        (fun v _ => (hderiv v).differentiableAt.differentiableWithinAt)
      rw [(hderiv θ).deriv, add_zero, sub_zero] at hdθ
      have heq : u (c₀ + t) - u c₀ = t * u' (c₀ + θ) := by
        have h1 := (eq_div_iff (ne_of_gt hgt)).mp hdθ
        linarith
      refine ⟨θ, ?_, heq⟩
      rw [abs_of_pos hgt, abs_le]; constructor <;> linarith [hθ.1, hθ.2]

/-- Standalone MVT helper for `phiAlpha α (x * exp t) - phiAlpha α x = t * wAlpha α (x * exp θ)`. -/
lemma mvt_phiAlpha_exp (α x : ℝ) (hx : 0 < x) (t : ℝ) :
    ∃ θ : ℝ, |θ| ≤ |t| ∧ phiAlpha α (x * Real.exp t) - phiAlpha α x = t * wAlpha α (x * Real.exp θ) := by
  let u : ℝ → ℝ := fun r => phiAlpha α (x * Real.exp r)
  have hu : ∀ r, HasDerivAt u (wAlpha α (x * Real.exp r)) r := fun r => by
    have h1 : HasDerivAt (phiAlpha α) (phiAlphaDeriv α (x * Real.exp r)) (x * Real.exp r) :=
      hasDerivAt_phiAlpha (mul_pos hx (Real.exp_pos r))
    have h2 : HasDerivAt (fun v => x * Real.exp v) (x * Real.exp r) r :=
      (Real.hasDerivAt_exp r).const_mul x
    exact (HasDerivAt.comp (h := fun v => x * Real.exp v) (h₂ := phiAlpha α) r h1 h2).congr_deriv
      (by rw [wAlpha_eq_mul_phiAlphaDeriv (mul_pos hx (Real.exp_pos r)), mul_comm])
  obtain ⟨θ, hθ, heq⟩ := mvt_shift hu 0 t
  refine ⟨θ, hθ, ?_⟩
  simpa [u] using heq

/-- Step 1 of Theorem 4: any maximizer `mu` of `sum phiAlpha alpha (mu i)` on `kirchhoffManifold N P`
cannot take three distinct values `c < b < a`, proved via 1D-IVT multiplicative perturbation. -/
lemma kirchhoff_step1_two_levels {N : ℕ} {P α : ℝ} (hα : 0 < α)
    {μ : Fin N → ℝ} (hμK : μ ∈ kirchhoffManifold N P)
    (hμMax : IsMaxOn (fun ν => ∑ i : Fin N, phiAlpha α (ν i)) (kirchhoffManifold N P) μ)
    {i j k : Fin N} (hcb : μ k < μ j) (hba : μ j < μ i) :
    False := by
  rcases hμK with ⟨hμ_pos, hμ_sum, hμ_prod⟩
  have hij : i ≠ j := fun h => ne_of_gt hba (by rw [h])
  have hjk : j ≠ k := fun h => ne_of_gt hcb (by rw [h])
  have hik : i ≠ k := fun h => ne_of_gt (lt_trans hcb hba) (by rw [h])
  set a := μ i; set b := μ j; set c := μ k
  have hc_pos : 0 < c := hμ_pos k
  have hb_pos : 0 < b := lt_trans hc_pos hcb
  have ha_pos : 0 < a := lt_trans hb_pos hba
  set D := a + b - 2 * c
  have hD_pos : 0 < D := by linarith
  set slope0 := -(a - b) / D
  -- Directional derivative of f(s, δ) along δ = slope0 * s is strictly positive by strict convexity of wAlpha!
  have hcross : (wAlpha α b - wAlpha α c) * (a - b) < (wAlpha α a - wAlpha α b) * (b - c) :=
    (div_lt_div_iff₀ (by linarith) (by linarith)).mp (wAlpha_slope_strictMono hα hc_pos hcb hba)
  set Δ := (wAlpha α a - wAlpha α b) + slope0 * (wAlpha α a + wAlpha α b - 2 * wAlpha α c)
  have hΔ_pos : 0 < Δ := by
    have heq : Δ = (2 / D) * ((wAlpha α a - wAlpha α b) * (b - c) - (wAlpha α b - wAlpha α c) * (a - b)) := by
      dsimp [Δ, slope0]
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      field_simp [hD_ne]
      dsimp [D]; ring
    rw [heq]
    exact mul_pos (div_pos two_pos hD_pos) (by linarith)
  set W := |wAlpha α a + wAlpha α b - 2 * wAlpha α c| + 1
  have hW_pos : 0 < W := by positivity
  set ε := Δ / (2 * W)
  have hε_pos : 0 < ε := div_pos hΔ_pos (by positivity)
  set m_lo := slope0 - ε
  set m_hi := slope0 + ε
  let G : ℝ → ℝ → ℝ := fun s δ => a * Real.exp (s + δ) + b * Real.exp (-s + δ) + c * Real.exp (-2 * δ) - (a + b + c)
  have hG_deriv : ∀ m : ℝ, HasDerivAt (fun s => G s (m * s)) ((a - b) + m * D) 0 := by
    intro m
    have h1 : HasDerivAt (fun s => a * Real.exp (s + m * s)) (a * (1 + m)) 0 := by
      have ha1 : HasDerivAt (fun s => s + m * s) (1 + m) 0 :=
        ((hasDerivAt_id 0).fun_add ((hasDerivAt_id 0).const_mul m)).congr_deriv (by ring)
      exact (ha1.exp.const_mul a).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s => b * Real.exp (-s + m * s)) (b * (-1 + m)) 0 := by
      have hb1 : HasDerivAt (fun s => -s + m * s) (-1 + m) 0 :=
        ((hasDerivAt_id 0).neg.fun_add ((hasDerivAt_id 0).const_mul m)).congr_deriv (by ring)
      exact (hb1.exp.const_mul b).congr_deriv (by simp)
    have h3 : HasDerivAt (fun s => c * Real.exp (-2 * (m * s))) (c * (-2 * m)) 0 := by
      have hc1 : HasDerivAt (fun s => -2 * (m * s)) (-2 * m) 0 :=
        (((hasDerivAt_id 0).const_mul m).const_mul (-2)).congr_deriv (by ring)
      exact (hc1.exp.const_mul c).congr_deriv (by simp)
    exact (((h1.fun_add h2).fun_add h3).sub_const (a + b + c)).congr_deriv (by dsimp [D]; ring)
  have hG0 : ∀ m : ℝ, G 0 (m * 0) = 0 := fun m => by dsimp [G]; simp
  have hpos_hi : 0 < (a - b) + m_hi * D := by
    dsimp [m_hi, slope0]; field_simp [ne_of_gt hD_pos]; nlinarith
  have hneg_lo : (a - b) + m_lo * D < 0 := by
    dsimp [m_lo, slope0]; field_simp [ne_of_gt hD_pos]; nlinarith
  have hev_hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < G s (m_hi * s) := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hG_deriv m_hi)).mono_left
      (nhdsWithin_mono 0 (fun s (hs : s ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hs))
    filter_upwards [hsl.eventually (lt_mem_nhds hpos_hi), self_mem_nhdsWithin] with s hs_sl hs0
    rw [slope_def_field, hG0, sub_zero, sub_zero] at hs_sl
    exact (div_pos_iff_of_pos_right hs0).mp hs_sl
  have hev_lo : ∀ᶠ s in 𝓝[>] (0 : ℝ), G s (m_lo * s) < 0 := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hG_deriv m_lo)).mono_left
      (nhdsWithin_mono 0 (fun s (hs : s ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hs))
    filter_upwards [hsl.eventually (gt_mem_nhds hneg_lo), self_mem_nhdsWithin] with s hs_sl hs0
    rw [slope_def_field, hG0, sub_zero, sub_zero] at hs_sl
    exact (div_neg_iff.mp hs_sl).resolve_left (fun h => by linarith [Set.mem_Ioi.mp hs0, h.2]) |>.1
  set M_bd : ℝ := 1 + |m_lo| + |m_hi|
  have hM_pos : 0 < M_bd := by positivity
  set tol : ℝ := Δ / (16 * M_bd)
  have htol_pos : 0 < tol := div_pos hΔ_pos (by positivity)
  have hev_w : ∀ x : ℝ, 0 < x → ∀ᶠ t in 𝓝 (0 : ℝ), |wAlpha α (x * Real.exp t) - wAlpha α x| < tol := by
    intro x hx
    have hc : ContinuousAt (fun t => wAlpha α (x * Real.exp t)) 0 :=
      (hasDerivAt_wAlpha (by simpa using hx)).continuousAt.comp
        (continuousAt_const.mul Real.continuous_exp.continuousAt)
    have h0 : wAlpha α (x * Real.exp 0) = wAlpha α x := by simp
    have hball : Metric.ball (wAlpha α x) tol ∈ 𝓝 (wAlpha α (x * Real.exp 0)) := by
      rw [h0]; exact Metric.ball_mem_nhds _ htol_pos
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), dist (wAlpha α (x * Real.exp t)) (wAlpha α x) < tol :=
      hc.tendsto.eventually hball
    filter_upwards [hmem] with t ht
    rwa [Real.dist_eq] at ht
  -- Combine all small-s conditions to pick one concrete s₀ > 0
  have hev_all : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < G s (m_hi * s) ∧ G s (m_lo * s) < 0 ∧
      (∀ t : ℝ, |t| ≤ 2 * M_bd * s →
        |wAlpha α (a * Real.exp t) - wAlpha α a| < tol ∧
        |wAlpha α (b * Real.exp t) - wAlpha α b| < tol ∧
        |wAlpha α (c * Real.exp t) - wAlpha α c| < tol) := by
    obtain ⟨η, hη, hη_ball⟩ := Metric.eventually_nhds_iff.mp
      ((hev_w a ha_pos).and ((hev_w b hb_pos).and (hev_w c hc_pos)))
    have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * M_bd * s < η := by
      have htend : Tendsto (fun s : ℝ => 2 * M_bd * s) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
      exact htend.eventually (gt_mem_nhds hη)
    filter_upwards [hev_hi, hev_lo, hsmall] with s h1 h2 h3
    refine ⟨h1, h2, fun t ht => ?_⟩
    exact hη_ball (by rw [Real.dist_eq, sub_zero]; linarith)
  obtain ⟨s, ⟨hG_hi, hG_lo, hwtol⟩, hs_pos⟩ := (hev_all.and self_mem_nhdsWithin).exists
  have hs_pos : 0 < s := hs_pos
  have hm_le : m_lo * s ≤ m_hi * s := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hs_pos)
  have hG_cont : ContinuousOn (fun δ => G s δ) (Set.Icc (m_lo * s) (m_hi * s)) := by
    refine Continuous.continuousOn ?_
    exact (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.add continuous_id))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.add continuous_id)))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub continuous_const
  have h0_mem : (0 : ℝ) ∈ Set.Icc (G s (m_lo * s)) (G s (m_hi * s)) := ⟨le_of_lt hG_lo, le_of_lt hG_hi⟩
  obtain ⟨δ, hδ_Icc, hG_eq0⟩ := intermediate_value_Icc hm_le hG_cont h0_mem
  -- Construct feasible μ' ∈ kirchhoffManifold N P with strictly larger sum phiAlpha!
  let μ' : Fin N → ℝ := fun r =>
    if r = i then a * Real.exp (s + δ)
    else if r = j then b * Real.exp (-s + δ)
    else if r = k then c * Real.exp (-2 * δ)
    else μ r
  have hmem_j : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hmem_k : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
  have hi' : μ' i = a * Real.exp (s + δ) := by simp [μ']
  have hj' : μ' j = b * Real.exp (-s + δ) := by simp [μ', hij.symm]
  have hk' : μ' k = c * Real.exp (-2 * δ) := by simp [μ', hik.symm, hjk.symm]
  have hμ'_K : μ' ∈ kirchhoffManifold N P := by
    refine ⟨fun r => by
      dsimp [μ']; split_ifs
      · exact mul_pos ha_pos (Real.exp_pos _)
      · exact mul_pos hb_pos (Real.exp_pos _)
      · exact mul_pos hc_pos (Real.exp_pos _)
      · exact hμ_pos r, ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k, hi', hj', hk']
      have hrest : ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, μ' r =
          ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, μ r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
        have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
        simp [μ', h1', h2', h3']
      rw [hrest]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k] at hμ_sum
      dsimp [G] at hG_eq0
      linarith
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ hmem_j, ← Finset.mul_prod_erase _ _ hmem_k, hi', hj', hk']
      have hrest : ∏ r ∈ ((Finset.univ.erase i).erase j).erase k, μ' r =
          ∏ r ∈ ((Finset.univ.erase i).erase j).erase k, μ r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
        have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
        simp [μ', h1', h2', h3']
      rw [hrest]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ hmem_j, ← Finset.mul_prod_erase _ _ hmem_k] at hμ_prod
      have hexp_prod : Real.exp (s + δ) * (Real.exp (-s + δ) * Real.exp (-2 * δ)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, show (s + δ) + (-s + δ + -2 * δ) = 0 by ring, Real.exp_zero]
      calc a * Real.exp (s + δ) * (b * Real.exp (-s + δ) * (c * Real.exp (-2 * δ) *
              ∏ r ∈ ((Finset.univ.erase i).erase j).erase k, μ r))
          = (Real.exp (s + δ) * (Real.exp (-s + δ) * Real.exp (-2 * δ))) *
              (a * (b * (c * ∏ r ∈ ((Finset.univ.erase i).erase j).erase k, μ r))) := by ring
        _ = P := by rw [hexp_prod, one_mul]; exact hμ_prod
  obtain ⟨θ₁, hθ₁, hd₁⟩ := mvt_phiAlpha_exp α a ha_pos (s + δ)
  obtain ⟨θ₂, hθ₂, hd₂⟩ := mvt_phiAlpha_exp α b hb_pos (-s + δ)
  obtain ⟨θ₃, hθ₃, hd₃⟩ := mvt_phiAlpha_exp α c hc_pos (-2 * δ)
  have hδ_abs : |δ| ≤ (|m_lo| + |m_hi|) * s := by
    have hs_nn : 0 ≤ s := le_of_lt hs_pos
    have hlo1 : -(|m_lo| * s) ≤ m_lo * s := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le m_lo) hs_nn
    have hhi1 : m_hi * s ≤ |m_hi| * s := mul_le_mul_of_nonneg_right (le_abs_self m_hi) hs_nn
    have hnn1 : 0 ≤ |m_lo| * s := mul_nonneg (abs_nonneg m_lo) hs_nn
    have hnn2 : 0 ≤ |m_hi| * s := mul_nonneg (abs_nonneg m_hi) hs_nn
    rw [abs_le]; constructor <;> linarith [hδ_Icc.1, hδ_Icc.2]
  have h1_le : |s + δ| ≤ M_bd * s := by
    calc |s + δ| ≤ |s| + |δ| := abs_add_le s δ
      _ = s + |δ| := by rw [abs_of_pos hs_pos]
      _ ≤ s + (|m_lo| + |m_hi|) * s := by linarith
      _ = M_bd * s := by dsimp [M_bd]; ring
  have h2_le : |-s + δ| ≤ M_bd * s := by
    calc |-s + δ| ≤ |-s| + |δ| := abs_add_le (-s) δ
      _ = s + |δ| := by rw [abs_neg, abs_of_pos hs_pos]
      _ ≤ s + (|m_lo| + |m_hi|) * s := by linarith
      _ = M_bd * s := by dsimp [M_bd]; ring
  have h3_le : |-2 * δ| ≤ 2 * M_bd * s := by
    rw [abs_mul, abs_neg, abs_of_pos two_pos]
    have h1 : |m_lo| + |m_hi| ≤ M_bd := by dsimp [M_bd]; linarith
    have h2 : (|m_lo| + |m_hi|) * s ≤ M_bd * s := mul_le_mul_of_nonneg_right h1 (le_of_lt hs_pos)
    linarith
  have hMs_nn : 0 ≤ M_bd * s := mul_nonneg (le_of_lt hM_pos) (le_of_lt hs_pos)
  have hw1 := (hwtol θ₁ (by linarith [hθ₁, h1_le, hMs_nn])).1
  have hw2 := (hwtol θ₂ (by linarith [hθ₂, h2_le, hMs_nn])).2.1
  have hw3 := (hwtol θ₃ (by linarith [hθ₃, h3_le])).2.2
  set m := δ / s
  have hm_Icc : m ∈ Set.Icc m_lo m_hi :=
    ⟨(le_div_iff₀ hs_pos).mpr hδ_Icc.1, (div_le_iff₀ hs_pos).mpr hδ_Icc.2⟩
  have hm_dist : |m - slope0| ≤ ε := by
    rw [abs_le]
    have h1 : slope0 - ε ≤ m := hm_Icc.1
    have h2 : m ≤ slope0 + ε := hm_Icc.2
    exact ⟨by linarith, by linarith⟩
  have hmain_ge : (Δ / 2) * s ≤ (s + δ) * wAlpha α a + (-s + δ) * wAlpha α b + (-2 * δ) * wAlpha α c := by
    have h1 : (s + δ) * wAlpha α a + (-s + δ) * wAlpha α b + (-2 * δ) * wAlpha α c =
        s * (Δ + (m - slope0) * (wAlpha α a + wAlpha α b - 2 * wAlpha α c)) := by
      have hδm : δ = m * s := (div_mul_cancel₀ δ (ne_of_gt hs_pos)).symm
      rw [hδm]; dsimp [Δ]; ring
    rw [h1]
    have herr : |(m - slope0) * (wAlpha α a + wAlpha α b - 2 * wAlpha α c)| ≤ Δ / 2 := by
      rw [abs_mul]
      calc |m - slope0| * |wAlpha α a + wAlpha α b - 2 * wAlpha α c|
          ≤ ε * W := mul_le_mul hm_dist (by dsimp [W]; linarith) (abs_nonneg _) (le_of_lt hε_pos)
        _ = Δ / 2 := by dsimp [ε]; field_simp [ne_of_gt hW_pos]
    have hge : Δ / 2 ≤ Δ + (m - slope0) * (wAlpha α a + wAlpha α b - 2 * wAlpha α c) := by
      linarith [(abs_le.mp herr).1]
    rw [mul_comm (Δ / 2) s]
    exact mul_le_mul_of_nonneg_left hge (le_of_lt hs_pos)
  have herr_sum : |((s + δ) * (wAlpha α (a * Real.exp θ₁) - wAlpha α a)) +
      ((-s + δ) * (wAlpha α (b * Real.exp θ₂) - wAlpha α b)) +
      ((-2 * δ) * (wAlpha α (c * Real.exp θ₃) - wAlpha α c))| ≤ (Δ / 4) * s := by
    have ht1 : |(s + δ) * (wAlpha α (a * Real.exp θ₁) - wAlpha α a)| ≤ M_bd * s * tol := by
      rw [abs_mul]; exact mul_le_mul h1_le (le_of_lt hw1) (abs_nonneg _) hMs_nn
    have ht2 : |(-s + δ) * (wAlpha α (b * Real.exp θ₂) - wAlpha α b)| ≤ M_bd * s * tol := by
      rw [abs_mul]; exact mul_le_mul h2_le (le_of_lt hw2) (abs_nonneg _) hMs_nn
    have ht3 : |(-2 * δ) * (wAlpha α (c * Real.exp θ₃) - wAlpha α c)| ≤ 2 * M_bd * s * tol := by
      rw [abs_mul]; exact mul_le_mul h3_le (le_of_lt hw3) (abs_nonneg _) (by linarith)
    have h4tol : 4 * M_bd * s * tol = (Δ / 4) * s := by
      dsimp [tol]; field_simp [ne_of_gt hM_pos]; ring
    calc |((s + δ) * (wAlpha α (a * Real.exp θ₁) - wAlpha α a)) +
            ((-s + δ) * (wAlpha α (b * Real.exp θ₂) - wAlpha α b)) +
            ((-2 * δ) * (wAlpha α (c * Real.exp θ₃) - wAlpha α c))|
        ≤ |(s + δ) * (wAlpha α (a * Real.exp θ₁) - wAlpha α a) +
            (-s + δ) * (wAlpha α (b * Real.exp θ₂) - wAlpha α b)| +
            |(-2 * δ) * (wAlpha α (c * Real.exp θ₃) - wAlpha α c)| := abs_add_le _ _
      _ ≤ |(s + δ) * (wAlpha α (a * Real.exp θ₁) - wAlpha α a)| +
            |(-s + δ) * (wAlpha α (b * Real.exp θ₂) - wAlpha α b)| +
            |(-2 * δ) * (wAlpha α (c * Real.exp θ₃) - wAlpha α c)| := by
              have htri := abs_add_le ((s + δ) * (wAlpha α (a * Real.exp θ₁) - wAlpha α a))
                ((-s + δ) * (wAlpha α (b * Real.exp θ₂) - wAlpha α b))
              linarith
      _ ≤ 4 * M_bd * s * tol := by linarith
      _ = (Δ / 4) * s := h4tol
  have hstrict : phiAlpha α a + phiAlpha α b + phiAlpha α c <
      phiAlpha α (a * Real.exp (s + δ)) + phiAlpha α (b * Real.exp (-s + δ)) + phiAlpha α (c * Real.exp (-2 * δ)) := by
    have hdiff_eq : (phiAlpha α (a * Real.exp (s + δ)) + phiAlpha α (b * Real.exp (-s + δ)) + phiAlpha α (c * Real.exp (-2 * δ))) -
        (phiAlpha α a + phiAlpha α b + phiAlpha α c) =
        ((s + δ) * wAlpha α a + (-s + δ) * wAlpha α b + (-2 * δ) * wAlpha α c) +
        (((s + δ) * (wAlpha α (a * Real.exp θ₁) - wAlpha α a)) +
          ((-s + δ) * (wAlpha α (b * Real.exp θ₂) - wAlpha α b)) +
          ((-2 * δ) * (wAlpha α (c * Real.exp θ₃) - wAlpha α c))) := by
      linarith [hd₁, hd₂, hd₃]
    have hlow := (abs_le.mp herr_sum).1
    have hpos_quarter : 0 < (Δ / 4) * s := mul_pos (div_pos hΔ_pos (by norm_num)) hs_pos
    linarith
  -- Contradicts maximality hμMax hμ'_K!
  have hle : ∑ r : Fin N, phiAlpha α (μ' r) ≤ ∑ r : Fin N, phiAlpha α (μ r) := hμMax hμ'_K
  have hsplit1 : ∑ r : Fin N, phiAlpha α (μ r) =
      phiAlpha α a + (phiAlpha α b + (phiAlpha α c + ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, phiAlpha α (μ r))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
  have hsplit2 : ∑ r : Fin N, phiAlpha α (μ' r) =
      phiAlpha α (a * Real.exp (s + δ)) + (phiAlpha α (b * Real.exp (-s + δ)) +
        (phiAlpha α (c * Real.exp (-2 * δ)) + ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, phiAlpha α (μ r))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k, hi', hj', hk']
    congr 3
    refine Finset.sum_congr rfl fun r hr => ?_
    have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
    have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
    simp [μ', h1', h2', h3']
  rw [hsplit1, hsplit2] at hle
  linarith

/-- Step 2 of Theorem 4: the maximum value `x` of a maximizer `mu` on `kirchhoffManifold N P`
has multiplicity 1 (`mu i = mu j = x > mu k` is impossible), proved via 1D-IVT quadratic
multiplicative perturbation `(x e^(s+δ), x e^(-s+δ), y e^(-2δ))` and Cauchy MVT. -/
lemma kirchhoff_step2_unique_max {N : ℕ} {P α : ℝ} (hα : 0 < α)
    {μ : Fin N → ℝ} (hμK : μ ∈ kirchhoffManifold N P)
    (hμMax : IsMaxOn (fun ν => ∑ i : Fin N, phiAlpha α (ν i)) (kirchhoffManifold N P) μ)
    {i j k : Fin N} (hij : i ≠ j) (hμij : μ i = μ j) (hμki : μ k < μ i) :
    False := by
  rcases hμK with ⟨hμ_pos, hμ_sum, hμ_prod⟩
  have hik : i ≠ k := fun h => ne_of_lt hμki (by rw [h])
  have hjk : j ≠ k := fun h => ne_of_lt (hμij ▸ hμki) (by rw [h])
  set x := μ i; set y := μ k
  have hy_pos : 0 < y := hμ_pos k
  have hx_pos : 0 < x := lt_trans hy_pos hμki
  have hxy : 0 < x - y := sub_pos.mpr hμki
  set k₀ := -x / (2 * (x - y))
  -- Second-order gain Δ = x * (w'(x) - (w(x) - w(y)) / (x - y)) > 0 by strict convexity of wAlpha!
  set Δ := x * wAlphaDeriv α x + 2 * k₀ * (wAlpha α x - wAlpha α y)
  have hΔ_pos : 0 < Δ := by
    have hsec := wAlpha_secant_lt_deriv hα hy_pos hμki
    have heq : Δ = x * (wAlphaDeriv α x - (wAlpha α x - wAlpha α y) / (x - y)) := by
      dsimp [Δ, k₀]; field_simp [ne_of_gt hxy]; ring
    rw [heq]
    exact mul_pos hx_pos (by linarith)
  set W := 2 * |wAlpha α x - wAlpha α y| + 1
  have hW_pos : 0 < W := by positivity
  set ε := Δ / (2 * W)
  have hε_pos : 0 < ε := div_pos hΔ_pos (by positivity)
  set m_lo := k₀ - ε
  set m_hi := k₀ + ε
  -- G(s, δ) = x e^(s+δ) + x e^(-s+δ) + y e^(-2δ) - (2x + y)
  -- For fixed m, h_m(s) = G(s, m * s^2) has h_m(0) = 0, h_m'(0) = 0, h_m''(0) = 2x + 4(x - y) m = 4(x - y)(m - k₀)!
  let G : ℝ → ℝ → ℝ := fun s δ => x * Real.exp (s + δ) + x * Real.exp (-s + δ) + y * Real.exp (-2 * δ) - (2 * x + y)
  have hG_sign : ∀ (m : ℝ), (0 < 2 * x + 4 * (x - y) * m → ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < G s (m * s ^ 2)) ∧
      (2 * x + 4 * (x - y) * m < 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), G s (m * s ^ 2) < 0) := by
    intro m
    let h : ℝ → ℝ := fun s => G s (m * s ^ 2)
    let h' : ℝ → ℝ := fun s =>
      x * Real.exp (s + m * s ^ 2) * (1 + 2 * m * s) +
      x * Real.exp (-s + m * s ^ 2) * (-1 + 2 * m * s) +
      y * Real.exp (-2 * (m * s ^ 2)) * (-4 * m * s)
    have hdh : ∀ s : ℝ, HasDerivAt h (h' s) s := by
      intro s
      have hsq : HasDerivAt (fun v : ℝ => m * v ^ 2) (2 * m * s) s := by
        simpa [mul_assoc, mul_left_comm] using (hasDerivAt_pow 2 s).const_mul m
      have ha1 : HasDerivAt (fun v : ℝ => v + m * v ^ 2) (1 + 2 * m * s) s :=
        ((hasDerivAt_id s).fun_add hsq).congr_deriv (by ring)
      have hb1 : HasDerivAt (fun v : ℝ => -v + m * v ^ 2) (-1 + 2 * m * s) s :=
        ((hasDerivAt_id s).neg.fun_add hsq).congr_deriv (by ring)
      have hc1 : HasDerivAt (fun v : ℝ => -2 * (m * v ^ 2)) (-4 * m * s) s :=
        (hsq.const_mul (-2)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun v => x * Real.exp (v + m * v ^ 2))
          (x * Real.exp (s + m * s ^ 2) * (1 + 2 * m * s)) s :=
        (ha1.exp.const_mul x).congr_deriv (by ring)
      have h2 : HasDerivAt (fun v => x * Real.exp (-v + m * v ^ 2))
          (x * Real.exp (-s + m * s ^ 2) * (-1 + 2 * m * s)) s :=
        (hb1.exp.const_mul x).congr_deriv (by ring)
      have h3 : HasDerivAt (fun v => y * Real.exp (-2 * (m * v ^ 2)))
          (y * Real.exp (-2 * (m * s ^ 2)) * (-4 * m * s)) s :=
        (hc1.exp.const_mul y).congr_deriv (by ring)
      exact (((h1.fun_add h2).fun_add h3).sub_const (2 * x + y))
    have hdh' : HasDerivAt h' (2 * x + 4 * (x - y) * m) 0 := by
      have hsq0 : HasDerivAt (fun v : ℝ => m * v ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul m
      have ha0 : HasDerivAt (fun v : ℝ => v + m * v ^ 2) 1 0 :=
        ((hasDerivAt_id 0).fun_add hsq0).congr_deriv (by ring)
      have hb0 : HasDerivAt (fun v : ℝ => -v + m * v ^ 2) (-1) 0 :=
        ((hasDerivAt_id 0).neg.fun_add hsq0).congr_deriv (by ring)
      have hc0 : HasDerivAt (fun v : ℝ => -2 * (m * v ^ 2)) 0 0 :=
        (hsq0.const_mul (-2)).congr_deriv (by ring)
      have he1 : HasDerivAt (fun v => x * Real.exp (v + m * v ^ 2)) x 0 :=
        (ha0.exp.const_mul x).congr_deriv (by simp)
      have he2 : HasDerivAt (fun v => x * Real.exp (-v + m * v ^ 2)) (-x) 0 :=
        (hb0.exp.const_mul x).congr_deriv (by simp)
      have he3 : HasDerivAt (fun v => y * Real.exp (-2 * (m * v ^ 2))) 0 0 :=
        (hc0.exp.const_mul y).congr_deriv (by simp)
      have hl1 : HasDerivAt (fun v => 1 + 2 * m * v) (2 * m) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id 0).const_mul (2 * m))).congr_deriv (by ring)
      have hl2 : HasDerivAt (fun v => -1 + 2 * m * v) (2 * m) 0 :=
        ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).fun_add ((hasDerivAt_id 0).const_mul (2 * m))).congr_deriv (by ring)
      have hl3 : HasDerivAt (fun v => -4 * m * v) (-4 * m) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (-4 * m)).congr_deriv (by ring)
      exact (((he1.mul hl1).fun_add (he2.mul hl2)).fun_add (he3.mul hl3)).congr_deriv (by simp; ring)
    have hh0 : h 0 = 0 := by dsimp [h, G]; simp; ring
    have hh'0 : h' 0 = 0 := by dsimp [h']; simp
    constructor
    · intro hpos
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hdh').mono_left
        (nhdsWithin_mono 0 (fun s (hs : s ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hs))
      have hpos_h' : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < h' s := by
        filter_upwards [hsl.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with s hs_sl hs0
        rw [slope_def_field, hh'0, sub_zero, sub_zero] at hs_sl
        exact (div_pos_iff_of_pos_right hs0).mp hs_sl
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_h'
      obtain ⟨δ₀, hδ₀, hball⟩ := hpos_h'
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with s ⟨hs0, hsδ⟩
      obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope h hs0
        (fun t _ => (hdh t).continuousAt.continuousWithinAt)
        (fun t _ => (hdh t).differentiableAt.differentiableWithinAt)
      rw [(hdh c).deriv, hh0, sub_zero, sub_zero] at hdc
      have hhc : 0 < h' c := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2]) hc.1
      exact (div_pos_iff_of_pos_right hs0).mp (hdc ▸ hhc)
    · intro hneg
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hdh').mono_left
        (nhdsWithin_mono 0 (fun s (hs : s ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hs))
      have hneg_h' : ∀ᶠ s in 𝓝[>] (0 : ℝ), h' s < 0 := by
        filter_upwards [hsl.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with s hs_sl hs0
        rw [slope_def_field, hh'0, sub_zero, sub_zero] at hs_sl
        exact (div_neg_iff.mp hs_sl).resolve_left (fun h => by linarith [Set.mem_Ioi.mp hs0, h.2]) |>.1
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_h'
      obtain ⟨δ₀, hδ₀, hball⟩ := hneg_h'
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with s ⟨hs0, hsδ⟩
      obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope h hs0
        (fun t _ => (hdh t).continuousAt.continuousWithinAt)
        (fun t _ => (hdh t).differentiableAt.differentiableWithinAt)
      rw [(hdh c).deriv, hh0, sub_zero, sub_zero] at hdc
      have hhc : h' c < 0 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2]) hc.1
      exact (div_neg_iff.mp (hdc ▸ hhc)).resolve_left (fun h => by linarith) |>.1
  have hev_hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < G s (m_hi * s ^ 2) :=
    (hG_sign m_hi).1 (by dsimp [m_hi, k₀]; field_simp [ne_of_gt hxy]; nlinarith)
  have hev_lo : ∀ᶠ s in 𝓝[>] (0 : ℝ), G s (m_lo * s ^ 2) < 0 :=
    (hG_sign m_lo).2 (by dsimp [m_lo, k₀]; field_simp [ne_of_gt hxy]; nlinarith)
  let u : ℝ → ℝ := fun t => phiAlpha α (Real.exp t)
  let u' : ℝ → ℝ := fun t => wAlpha α (Real.exp t)
  let u'' : ℝ → ℝ := fun t => Real.exp t * wAlphaDeriv α (Real.exp t)
  have hdu : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t =>
    ((hasDerivAt_phiAlpha (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)).congr_deriv
      (by dsimp [u']; rw [wAlpha_eq_mul_phiAlphaDeriv (Real.exp_pos t), mul_comm])
  have hdu' : ∀ t : ℝ, HasDerivAt u' (u'' t) t := fun t =>
    ((hasDerivAt_wAlpha (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)).congr_deriv
      (by dsimp [u'']; ring)
  have hcont_u' : Continuous u' := continuous_iff_continuousAt.mpr fun t => (hdu' t).continuousAt
  have hcont_u'' : Continuous u'' :=
    Real.continuous_exp.mul (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_wAlphaDeriv (Real.exp_pos t)).continuousAt.comp Real.continuous_exp.continuousAt)
  -- Tolerance for continuity of u'' near log x and u' near log x, log y
  set M_bd : ℝ := |m_lo| + |m_hi| + 1
  have hM_pos : 0 < M_bd := by positivity
  set tol : ℝ := Δ / (20 * M_bd)
  have htol_pos : 0 < tol := div_pos hΔ_pos (by positivity)
  have hev_cont : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < G s (m_hi * s ^ 2) ∧ G s (m_lo * s ^ 2) < 0 ∧
      (∀ t : ℝ, |t| ≤ 2 * M_bd * s →
        |u'' (Real.log x + t) - x * wAlphaDeriv α x| < tol ∧
        |u' (Real.log x + t) - wAlpha α x| < tol ∧
        |u' (Real.log y + t) - wAlpha α y| < tol) ∧ s ≤ 1 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |u'' (Real.log x + t) - x * wAlphaDeriv α x| < tol := by
      have hc : ContinuousAt (fun t => u'' (Real.log x + t)) 0 :=
        (hcont_u''.continuousAt).comp (continuousAt_const.add continuousAt_id)
      have h0 : u'' (Real.log x + 0) = x * wAlphaDeriv α x := by
        dsimp [u'']; rw [add_zero, Real.exp_log hx_pos]
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), dist (u'' (Real.log x + t)) (x * wAlphaDeriv α x) < tol :=
        hc.tendsto.eventually (by rw [h0]; exact Metric.ball_mem_nhds _ htol_pos)
      filter_upwards [hmem] with t ht; rwa [Real.dist_eq] at ht
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), |u' (Real.log x + t) - wAlpha α x| < tol := by
      have hc : ContinuousAt (fun t => u' (Real.log x + t)) 0 :=
        (hcont_u'.continuousAt).comp (continuousAt_const.add continuousAt_id)
      have h0 : u' (Real.log x + 0) = wAlpha α x := by dsimp [u']; rw [add_zero, Real.exp_log hx_pos]
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), dist (u' (Real.log x + t)) (wAlpha α x) < tol :=
        hc.tendsto.eventually (by rw [h0]; exact Metric.ball_mem_nhds _ htol_pos)
      filter_upwards [hmem] with t ht; rwa [Real.dist_eq] at ht
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), |u' (Real.log y + t) - wAlpha α y| < tol := by
      have hc : ContinuousAt (fun t => u' (Real.log y + t)) 0 :=
        (hcont_u'.continuousAt).comp (continuousAt_const.add continuousAt_id)
      have h0 : u' (Real.log y + 0) = wAlpha α y := by dsimp [u']; rw [add_zero, Real.exp_log hy_pos]
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), dist (u' (Real.log y + t)) (wAlpha α y) < tol :=
        hc.tendsto.eventually (by rw [h0]; exact Metric.ball_mem_nhds _ htol_pos)
      filter_upwards [hmem] with t ht; rwa [Real.dist_eq] at ht
    obtain ⟨η, hη, hη_ball⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
    have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * M_bd * s < η := by
      have htend : Tendsto (fun s : ℝ => 2 * M_bd * s) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
      exact htend.eventually (gt_mem_nhds hη)
    have hs1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs; exact le_of_lt hs.2
    filter_upwards [hev_hi, hev_lo, hsmall, hs1] with s ha hb hc hd
    refine ⟨ha, hb, fun t ht => ?_, hd⟩
    exact hη_ball (by rw [Real.dist_eq, sub_zero]; linarith)
  obtain ⟨s, ⟨hG_hi, hG_lo, htol_all, hs_le1⟩, hs_pos⟩ := (hev_cont.and self_mem_nhdsWithin).exists
  have hs_pos : 0 < s := hs_pos
  have hm_le : m_lo * s ^ 2 ≤ m_hi * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have hG_cont : ContinuousOn (fun δ => G s δ) (Set.Icc (m_lo * s ^ 2) (m_hi * s ^ 2)) := by
    refine Continuous.continuousOn ?_
    exact (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.add continuous_id))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.add continuous_id)))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub continuous_const
  obtain ⟨δ, hδ_Icc, hG_eq0⟩ := intermediate_value_Icc hm_le hG_cont ⟨le_of_lt hG_lo, le_of_lt hG_hi⟩
  -- Build feasible μ' ∈ kirchhoffManifold N P
  let μ' : Fin N → ℝ := fun r =>
    if r = i then x * Real.exp (s + δ)
    else if r = j then x * Real.exp (-s + δ)
    else if r = k then y * Real.exp (-2 * δ)
    else μ r
  have hmem_j : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hmem_k : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
  have hi' : μ' i = x * Real.exp (s + δ) := by simp [μ']
  have hj' : μ' j = x * Real.exp (-s + δ) := by simp [μ', hij.symm]
  have hk' : μ' k = y * Real.exp (-2 * δ) := by simp [μ', hik.symm, hjk.symm]
  have hμ'_K : μ' ∈ kirchhoffManifold N P := by
    refine ⟨fun r => by
      dsimp [μ']; split_ifs
      · exact mul_pos hx_pos (Real.exp_pos _)
      · exact mul_pos hx_pos (Real.exp_pos _)
      · exact mul_pos hy_pos (Real.exp_pos _)
      · exact hμ_pos r, ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k, hi', hj', hk']
      have hrest : ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, μ' r =
          ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, μ r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
        have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
        simp [μ', h1', h2', h3']
      rw [hrest]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k] at hμ_sum
      dsimp [G] at hG_eq0
      have : μ j = x := hμij.symm
      linarith
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ hmem_j, ← Finset.mul_prod_erase _ _ hmem_k, hi', hj', hk']
      have hrest : ∏ r ∈ ((Finset.univ.erase i).erase j).erase k, μ' r =
          ∏ r ∈ ((Finset.univ.erase i).erase j).erase k, μ r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
        have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
        simp [μ', h1', h2', h3']
      rw [hrest]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ hmem_j, ← Finset.mul_prod_erase _ _ hmem_k] at hμ_prod
      have hexp_prod : Real.exp (s + δ) * (Real.exp (-s + δ) * Real.exp (-2 * δ)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, show (s + δ) + (-s + δ + -2 * δ) = 0 by ring, Real.exp_zero]
      have hμj : μ j = x := hμij.symm
      rw [hμj] at hμ_prod
      calc x * Real.exp (s + δ) * (x * Real.exp (-s + δ) * (y * Real.exp (-2 * δ) *
              ∏ r ∈ ((Finset.univ.erase i).erase j).erase k, μ r))
          = (Real.exp (s + δ) * (Real.exp (-s + δ) * Real.exp (-2 * δ))) *
              (x * (x * (y * ∏ r ∈ ((Finset.univ.erase i).erase j).erase k, μ r))) := by ring
        _ = P := by rw [hexp_prod, one_mul]; exact hμ_prod
  -- Expand 2 * phi(x e^(s+δ)) + ... via exact Cauchy MVT for u(log x + δ + s) + u(log x + δ - s) - 2 u(log x + δ)
  -- plus MVT for 2(u(log x + δ) - u(log x)) and (u(log y - 2δ) - u(log y))!
  obtain ⟨ξ₁, hξ₁, hdiff1⟩ := symmetric_second_diff_mvt (c := Real.log x + δ) hs_pos hdu hdu'
  obtain ⟨θ₂, hθ₂, hdiff2⟩ := mvt_shift hdu (Real.log x) δ
  obtain ⟨θ₃, hθ₃, hdiff3⟩ := mvt_shift hdu (Real.log y) (-2 * δ)
  have hδ_abs : |δ| ≤ M_bd * s ^ 2 := by
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hlo1 : -(|m_lo| * s ^ 2) ≤ m_lo * s ^ 2 := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le m_lo) hs2_nn
    have hhi1 : m_hi * s ^ 2 ≤ |m_hi| * s ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self m_hi) hs2_nn
    have hnn1 : 0 ≤ |m_lo| * s ^ 2 := mul_nonneg (abs_nonneg m_lo) hs2_nn
    have hnn2 : 0 ≤ |m_hi| * s ^ 2 := mul_nonneg (abs_nonneg m_hi) hs2_nn
    rw [abs_le]; dsimp [M_bd]; constructor <;> linarith [hδ_Icc.1, hδ_Icc.2]
  have hs2_le_s : s ^ 2 ≤ s := by
    rw [sq]; exact mul_le_of_le_one_right (le_of_lt hs_pos) hs_le1
  have hδ_le_Ms : |δ| ≤ M_bd * s :=
    le_trans hδ_abs (mul_le_mul_of_nonneg_left hs2_le_s (le_of_lt hM_pos))
  have h1_le_M : 1 ≤ M_bd := by dsimp [M_bd]; linarith [abs_nonneg m_lo, abs_nonneg m_hi]
  have hs_le_Ms : s ≤ M_bd * s := by
    simpa using mul_le_mul_of_nonneg_right h1_le_M (le_of_lt hs_pos)
  have hξ1_t : |ξ₁ - Real.log x| ≤ 2 * M_bd * s := by
    have h1 : |ξ₁ - (Real.log x + δ)| ≤ s := by
      rw [abs_le]; constructor <;> linarith [hξ₁.1, hξ₁.2]
    have h2 : |ξ₁ - Real.log x| ≤ s + |δ| := by
      calc |ξ₁ - Real.log x| = |(ξ₁ - (Real.log x + δ)) + δ| := by ring_nf
        _ ≤ |ξ₁ - (Real.log x + δ)| + |δ| := abs_add_le _ _
        _ ≤ s + |δ| := by linarith
    linarith
  have hw1 : |u'' ξ₁ - x * wAlphaDeriv α x| < tol := by
    have := (htol_all (ξ₁ - Real.log x) hξ1_t).1
    simpa [add_sub_cancel] using this
  have hMs_nn : 0 ≤ M_bd * s := mul_nonneg (le_of_lt hM_pos) (le_of_lt hs_pos)
  have hw2 : |u' (Real.log x + θ₂) - wAlpha α x| < tol :=
    (htol_all θ₂ (by linarith [hθ₂, hδ_le_Ms, hMs_nn])).2.1
  have hθ3_le : |θ₃| ≤ 2 * |δ| := by simpa [abs_mul, abs_neg] using hθ₃
  have hw3 : |u' (Real.log y + θ₃) - wAlpha α y| < tol :=
    (htol_all θ₃ (by linarith [hθ3_le, hδ_le_Ms])).2.2
  set m := δ / s ^ 2
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  have hm_Icc : m ∈ Set.Icc m_lo m_hi :=
    ⟨(le_div_iff₀ hs2_pos).mpr hδ_Icc.1, (div_le_iff₀ hs2_pos).mpr hδ_Icc.2⟩
  have hm_dist : |m - k₀| ≤ ε := by
    rw [abs_le]
    have h1 : k₀ - ε ≤ m := hm_Icc.1
    have h2 : m ≤ k₀ + ε := hm_Icc.2
    exact ⟨by linarith, by linarith⟩
  have hmain_ge : (Δ / 2) * s ^ 2 ≤ s ^ 2 * (x * wAlphaDeriv α x) + 2 * δ * (wAlpha α x - wAlpha α y) := by
    have hδm : δ = m * s ^ 2 := (div_mul_cancel₀ δ (ne_of_gt hs2_pos)).symm
    have h1 : s ^ 2 * (x * wAlphaDeriv α x) + 2 * δ * (wAlpha α x - wAlpha α y) =
        s ^ 2 * (Δ + 2 * (m - k₀) * (wAlpha α x - wAlpha α y)) := by
      rw [hδm]; dsimp [Δ]; ring
    rw [h1]
    have herr : |2 * (m - k₀) * (wAlpha α x - wAlpha α y)| ≤ Δ / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |m - k₀| * |wAlpha α x - wAlpha α y|
          = |m - k₀| * (2 * |wAlpha α x - wAlpha α y|) := by ring
        _ ≤ ε * W := mul_le_mul hm_dist (by dsimp [W]; linarith) (by positivity) (le_of_lt hε_pos)
        _ = Δ / 2 := by dsimp [ε]; field_simp [ne_of_gt hW_pos]
    have hge : Δ / 2 ≤ Δ + 2 * (m - k₀) * (wAlpha α x - wAlpha α y) := by linarith [(abs_le.mp herr).1]
    rw [mul_comm (Δ / 2) (s ^ 2)]
    exact mul_le_mul_of_nonneg_left hge (le_of_lt hs2_pos)
  have herr_sum : |s ^ 2 * (u'' ξ₁ - x * wAlphaDeriv α x) +
      2 * δ * (u' (Real.log x + θ₂) - wAlpha α x) -
      2 * δ * (u' (Real.log y + θ₃) - wAlpha α y)| ≤ (Δ / 4) * s ^ 2 := by
    have ht1 : |s ^ 2 * (u'' ξ₁ - x * wAlphaDeriv α x)| ≤ s ^ 2 * tol := by
      rw [abs_mul, abs_of_pos hs2_pos]
      exact mul_le_mul_of_nonneg_left (le_of_lt hw1) (le_of_lt hs2_pos)
    have h2δ_le : 2 * |δ| ≤ 2 * M_bd * s ^ 2 := by linarith
    have ht2 : |2 * δ * (u' (Real.log x + θ₂) - wAlpha α x)| ≤ 2 * M_bd * s ^ 2 * tol := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul h2δ_le (le_of_lt hw2) (abs_nonneg _) (by positivity)
    have ht3 : |2 * δ * (u' (Real.log y + θ₃) - wAlpha α y)| ≤ 2 * M_bd * s ^ 2 * tol := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul h2δ_le (le_of_lt hw3) (abs_nonneg _) (by positivity)
    have hbd_tot : (1 + 4 * M_bd) * tol ≤ Δ / 4 := by
      have h5 : 5 * M_bd * tol = Δ / 4 := by
        dsimp [tol]; field_simp [ne_of_gt hM_pos]; ring
      have hle5 : 1 + 4 * M_bd ≤ 5 * M_bd := by linarith
      calc (1 + 4 * M_bd) * tol ≤ (5 * M_bd) * tol := mul_le_mul_of_nonneg_right hle5 (le_of_lt htol_pos)
        _ = Δ / 4 := h5
    calc |s ^ 2 * (u'' ξ₁ - x * wAlphaDeriv α x) +
            2 * δ * (u' (Real.log x + θ₂) - wAlpha α x) -
            2 * δ * (u' (Real.log y + θ₃) - wAlpha α y)|
        ≤ |s ^ 2 * (u'' ξ₁ - x * wAlphaDeriv α x) +
            2 * δ * (u' (Real.log x + θ₂) - wAlpha α x)| +
            |2 * δ * (u' (Real.log y + θ₃) - wAlpha α y)| := abs_sub _ _
      _ ≤ |s ^ 2 * (u'' ξ₁ - x * wAlphaDeriv α x)| +
            |2 * δ * (u' (Real.log x + θ₂) - wAlpha α x)| +
            |2 * δ * (u' (Real.log y + θ₃) - wAlpha α y)| := by
              have htri := abs_add_le (s ^ 2 * (u'' ξ₁ - x * wAlphaDeriv α x))
                (2 * δ * (u' (Real.log x + θ₂) - wAlpha α x))
              linarith
      _ ≤ s ^ 2 * ((1 + 4 * M_bd) * tol) := by linarith
      _ ≤ (Δ / 4) * s ^ 2 := by
            rw [mul_comm (Δ / 4) (s ^ 2)]
            exact mul_le_mul_of_nonneg_left hbd_tot (le_of_lt hs2_pos)
  -- Rewrite u(log x + ...) back to phiAlpha α (x * exp ...)
  have hu_x : ∀ t : ℝ, u (Real.log x + t) = phiAlpha α (x * Real.exp t) := fun t => by
    dsimp [u]; rw [Real.exp_add, Real.exp_log hx_pos]
  have hu_y : ∀ t : ℝ, u (Real.log y + t) = phiAlpha α (y * Real.exp t) := fun t => by
    dsimp [u]; rw [Real.exp_add, Real.exp_log hy_pos]
  have hu_x0 : u (Real.log x) = phiAlpha α x := by dsimp [u]; rw [Real.exp_log hx_pos]
  have hu_y0 : u (Real.log y) = phiAlpha α y := by dsimp [u]; rw [Real.exp_log hy_pos]
  have hstrict : 2 * phiAlpha α x + phiAlpha α y <
      phiAlpha α (x * Real.exp (s + δ)) + phiAlpha α (x * Real.exp (-s + δ)) + phiAlpha α (y * Real.exp (-2 * δ)) := by
    have hcomb : (phiAlpha α (x * Real.exp (s + δ)) + phiAlpha α (x * Real.exp (-s + δ)) + phiAlpha α (y * Real.exp (-2 * δ))) -
        (2 * phiAlpha α x + phiAlpha α y) =
        (u (Real.log x + δ + s) + u (Real.log x + δ - s) - 2 * u (Real.log x + δ)) +
        2 * (u (Real.log x + δ) - u (Real.log x)) + (u (Real.log y + (-2 * δ)) - u (Real.log y)) := by
      have h1 : Real.log x + δ + s = Real.log x + (s + δ) := by ring
      have h2 : Real.log x + δ - s = Real.log x + (-s + δ) := by ring
      rw [h1, h2, hu_x, hu_x, hu_y, hu_x0, hu_y0]; ring
    rw [hdiff1, hdiff2, hdiff3] at hcomb
    have hrew : s ^ 2 * u'' ξ₁ + 2 * (δ * u' (Real.log x + θ₂)) + -2 * δ * u' (Real.log y + θ₃) =
        (s ^ 2 * (x * wAlphaDeriv α x) + 2 * δ * (wAlpha α x - wAlpha α y)) +
        (s ^ 2 * (u'' ξ₁ - x * wAlphaDeriv α x) + 2 * δ * (u' (Real.log x + θ₂) - wAlpha α x) -
          2 * δ * (u' (Real.log y + θ₃) - wAlpha α y)) := by ring
    have hlow := (abs_le.mp herr_sum).1
    have hpos_q : 0 < (Δ / 4) * s ^ 2 := mul_pos (div_pos hΔ_pos (by norm_num)) hs2_pos
    linarith [hcomb, hrew, hmain_ge, hlow, hpos_q]
  have hle : ∑ r : Fin N, phiAlpha α (μ' r) ≤ ∑ r : Fin N, phiAlpha α (μ r) := hμMax hμ'_K
  have hsplit1 : ∑ r : Fin N, phiAlpha α (μ r) =
      phiAlpha α x + (phiAlpha α x + (phiAlpha α y + ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, phiAlpha α (μ r))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k]
    change phiAlpha α x + (phiAlpha α (μ j) + (phiAlpha α y + _)) = _
    rw [← hμij]
  have hsplit2 : ∑ r : Fin N, phiAlpha α (μ' r) =
      phiAlpha α (x * Real.exp (s + δ)) + (phiAlpha α (x * Real.exp (-s + δ)) +
        (phiAlpha α (y * Real.exp (-2 * δ)) + ∑ r ∈ ((Finset.univ.erase i).erase j).erase k, phiAlpha α (μ r))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hmem_j, ← Finset.add_sum_erase _ _ hmem_k, hi', hj', hk']
    congr 3
    refine Finset.sum_congr rfl fun r hr => ?_
    have h1' : r ≠ k := (Finset.mem_erase.mp hr).1
    have h2' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have h3' : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
    simp [μ', h1', h2', h3']
  rw [hsplit1, hsplit2] at hle
  linarith

/-! ## Section 3: Unified Kirchhoff Variational Inequality (`N + 1 <= P <= 2^N`) -/

/-- Auxiliary polynomial `qPoly N y = (2N - (N - 1) y) * y^(N - 1)`, strictly increasing on `(0, 2)`
with `qPoly N 1 = N + 1` and `qPoly N 2 = 2^N`. -/
def qPoly (N : ℕ) (y : ℝ) : ℝ :=
  (2 * (N : ℝ) - ((N : ℝ) - 1) * y) * y ^ (N - 1)

lemma qPoly_one (N : ℕ) : qPoly N 1 = (N : ℝ) + 1 := by
  unfold qPoly; simp; ring

lemma qPoly_two {N : ℕ} (hN : 1 ≤ N) : qPoly N 2 = (2 : ℝ) ^ N := by
  unfold qPoly
  have h1 : 2 * (N : ℝ) - ((N : ℝ) - 1) * 2 = 2 := by ring
  rw [h1, ← pow_succ', Nat.sub_add_cancel hN]

lemma qPoly_strictMonoOn {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (qPoly N) (Set.Icc 0 2) := by
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) 2,
      HasDerivAt (qPoly N) ((N : ℝ) * ((N : ℝ) - 1) * (2 - y) * y ^ (N - 2)) y := by
    intro y _
    unfold qPoly
    have h1 : HasDerivAt (fun v : ℝ => 2 * (N : ℝ) - ((N : ℝ) - 1) * v) (-((N : ℝ) - 1)) y := by
      have := (hasDerivAt_const y (2 * (N : ℝ))).fun_sub ((hasDerivAt_id y).const_mul ((N : ℝ) - 1))
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun v : ℝ => v ^ (N - 1)) (((N : ℝ) - 1) * y ^ (N - 2)) y := by
      have hd := hasDerivAt_pow (N - 1) y
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hsub : N - 1 - 1 = N - 2 := by omega
      rwa [hcast, hsub] at hd
    refine (h1.mul h2).congr_deriv ?_
    have hpow : y ^ (N - 1) = y * y ^ (N - 2) := by
      rw [← pow_succ', show (N - 2) + 1 = N - 1 by omega]
    rw [hpow]; ring
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 2)
  · exact fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y (Set.Ioo_subset_Icc_self hy)).deriv]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : 0 < (N : ℝ) * ((N : ℝ) - 1) * (2 - y) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith [hy.2])
    have h2 : 0 < y ^ (N - 2) := pow_pos hy.1 _
    exact mul_pos h1 h2

/-- Two-level potential `psi(y) = phiAlpha α (2N - (N - 1) y) + (N - 1) * phiAlpha α y`
is strictly decreasing on `[1, 2]` for every `alpha > 0`. -/
lemma kirchhoff_twoLevel_strictAntiOn {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun y => phiAlpha α (2 * (N : ℝ) - ((N : ℝ) - 1) * y) + ((N : ℝ) - 1) * phiAlpha α y)
      (Set.Icc 1 2) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hderiv : ∀ y ∈ Set.Icc (1 : ℝ) 2,
      HasDerivAt (fun v => phiAlpha α (2 * (N : ℝ) - ((N : ℝ) - 1) * v) + ((N : ℝ) - 1) * phiAlpha α v)
        (((N : ℝ) - 1) * (phiAlphaDeriv α y - phiAlphaDeriv α (2 * (N : ℝ) - ((N : ℝ) - 1) * y))) y := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hx0 : 0 < 2 * (N : ℝ) - ((N : ℝ) - 1) * y := by nlinarith [hy.2]
    have hlin : HasDerivAt (fun v => 2 * (N : ℝ) - ((N : ℝ) - 1) * v) (-((N : ℝ) - 1)) y :=
      ((hasDerivAt_const y (2 * (N : ℝ))).fun_sub ((hasDerivAt_id y).const_mul ((N : ℝ) - 1))).congr_deriv (by ring)
    have h1 := (hasDerivAt_phiAlpha (α := α) hx0).comp y hlin
    have h2 := (hasDerivAt_phiAlpha (α := α) hy0).const_mul ((N : ℝ) - 1)
    exact (h1.fun_add h2).congr_deriv (by ring)
  apply strictAntiOn_of_deriv_neg (convex_Icc 1 2)
  · exact fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y (Set.Ioo_subset_Icc_self hy)).deriv]
    have hyltx : y < 2 * (N : ℝ) - ((N : ℝ) - 1) * y := by nlinarith [hy.2]
    have hlt := phiAlphaDeriv_strictMonoOn hα (Set.mem_Ioi.mpr (by linarith [hy.1]))
      (Set.mem_Ioi.mpr (by linarith [hy.1])) hyltx
    nlinarith

/-- **Core Kirchhoff Variational Theorem on `R^N_{>0}`**:
For every `N >= 2`, `alpha > 0`, and `mu : Fin N -> R` with `mu > 0`, `sum mu = 2N`,
and `prod mu >= N + 1`:
`sum phiAlpha alpha (mu i) <= phiAlpha alpha (N + 1) + (N - 1) * phiAlpha alpha 1`,
with equality iff `mu` has one entry `N + 1` and `N - 1` entries `1`. -/
theorem kirchhoff_variational_max {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α)
    (μ : Fin N → ℝ) (hμ_pos : ∀ i, 0 < μ i) (hμ_sum : ∑ i : Fin N, μ i = 2 * (N : ℝ))
    (hμ_prod_ge : (N : ℝ) + 1 ≤ ∏ i : Fin N, μ i) :
    ∑ i : Fin N, phiAlpha α (μ i) ≤ phiAlpha α ((N : ℝ) + 1) + ((N : ℝ) - 1) * phiAlpha α 1 ∧
    (∑ i : Fin N, phiAlpha α (μ i) = phiAlpha α ((N : ℝ) + 1) + ((N : ℝ) - 1) * phiAlpha α 1 →
      ∃ i₀ : Fin N, μ i₀ = (N : ℝ) + 1 ∧ ∀ j ≠ i₀, μ j = 1) := by
  set P := ∏ i : Fin N, μ i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => hμ_pos i
  -- AM-GM: P <= 2^N, with equality iff all μ i = 2!
  have hP_le : P ≤ (2 : ℝ) ^ N := by
    have hlog : Real.log P ≤ (N : ℝ) * Real.log 2 := by
      have h1 : Real.log P = ∑ i : Fin N, Real.log (μ i) :=
        Real.log_prod fun i _ => ne_of_gt (hμ_pos i)
      rw [h1]
      have hterm : ∀ i : Fin N, Real.log (μ i) ≤ Real.log 2 + (μ i / 2 - 1) := by
        intro i
        have := Real.log_le_sub_one_of_pos (div_pos (hμ_pos i) two_pos)
        rw [Real.log_div (ne_of_gt (hμ_pos i)) two_ne_zero] at this
        linarith
      calc ∑ i : Fin N, Real.log (μ i)
          ≤ ∑ i : Fin N, (Real.log 2 + (μ i / 2 - 1)) := Finset.sum_le_sum fun i _ => hterm i
        _ = (N : ℝ) * Real.log 2 + ((∑ i : Fin N, μ i) / 2 - (N : ℝ)) := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = (N : ℝ) * Real.log 2 := by rw [hμ_sum]; ring
    have h2 : Real.log P ≤ Real.log ((2 : ℝ) ^ N) := by rw [Real.log_pow]; exact hlog
    exact (Real.log_le_log_iff hP_pos (pow_pos two_pos N)).mp h2
  -- Handle P = 2^N directly (all μ i = 2, strictly smaller than star!)
  by_cases hP_top : P = (2 : ℝ) ^ N
  · have hall2 : ∀ i : Fin N, μ i = 2 := by
      -- Equality in log(μ i / 2) <= μ i / 2 - 1 forces μ i / 2 = 1 for every i!
      have hsum_zero : ∑ i : Fin N, ((μ i / 2 - 1) - Real.log (μ i / 2)) = 0 := by
        have h1 : ∑ i : Fin N, Real.log (μ i / 2) = 0 := by
          have hlogP : Real.log P = (N : ℝ) * Real.log 2 := by rw [hP_top, Real.log_pow]
          have hlog_prod : Real.log P = ∑ i : Fin N, Real.log (μ i) :=
            Real.log_prod fun i _ => ne_of_gt (hμ_pos i)
          have hterm : ∀ i : Fin N, Real.log (μ i / 2) = Real.log (μ i) - Real.log 2 :=
            fun i => Real.log_div (ne_of_gt (hμ_pos i)) two_ne_zero
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          linarith
        rw [Finset.sum_sub_distrib, h1, sub_zero, Finset.sum_sub_distrib, ← Finset.sum_div,
          hμ_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        ring
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (μ i / 2 - 1) - Real.log (μ i / 2) :=
        fun i _ => by linarith [Real.log_le_sub_one_of_pos (div_pos (hμ_pos i) two_pos)]
      intro i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero i (Finset.mem_univ i)
      have hlog_eq : Real.log (μ i / 2) = μ i / 2 - 1 := by linarith
      have hdiv1 : μ i / 2 = 1 := by
        by_contra hne
        have := Real.log_lt_sub_one_of_pos (div_pos (hμ_pos i) two_pos) hne
        linarith
      linarith
    have hlt := kirchhoff_twoLevel_strictAntiOn hN hα (Set.left_mem_Icc.mpr (by norm_num))
      (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num : (1 : ℝ) < 2)
    dsimp only at hlt
    have hval1 : 2 * (N : ℝ) - ((N : ℝ) - 1) * 1 = (N : ℝ) + 1 := by ring
    have hval2 : 2 * (N : ℝ) - ((N : ℝ) - 1) * 2 = 2 := by ring
    rw [hval1, hval2] at hlt
    have hsum_eq : ∑ i : Fin N, phiAlpha α (μ i) = (N : ℝ) * phiAlpha α 2 := by
      simp_rw [hall2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hlt' : ∑ i : Fin N, phiAlpha α (μ i) < phiAlpha α ((N : ℝ) + 1) + ((N : ℝ) - 1) * phiAlpha α 1 := by
      rw [hsum_eq]; linarith
    exact ⟨le_of_lt hlt', fun heq => absurd heq (ne_of_lt hlt')⟩
  -- Main case: N + 1 <= P < 2^N!
  have hP_lt : P < (2 : ℝ) ^ N := lt_of_le_of_ne hP_le hP_top
  -- Find unique y* in [1, 2) with qPoly N y* = P
  have hq_cont : ContinuousOn (qPoly N) (Set.Icc 1 2) := by
    refine Continuous.continuousOn ?_
    unfold qPoly
    exact (continuous_const.sub (continuous_const.mul continuous_id)).mul (continuous_pow (N - 1))
  have hP_mem : P ∈ Set.Icc (qPoly N 1) (qPoly N 2) := by
    rw [qPoly_one, qPoly_two (by omega)]; exact ⟨hμ_prod_ge, le_of_lt hP_lt⟩
  obtain ⟨yStar, hyStar_Icc, hq_yStar⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hq_cont hP_mem
  have hyStar_lt2 : yStar < 2 := by
    apply lt_of_le_of_ne hyStar_Icc.2
    intro h2; rw [h2, qPoly_two (by omega)] at hq_yStar; exact hP_top hq_yStar.symm
  set xStar := 2 * (N : ℝ) - ((N : ℝ) - 1) * yStar
  have hxStar_gt : yStar < xStar := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [xStar]; nlinarith
  -- Construct witness μHat = (xStar, yStar, ..., yStar) ∈ kirchhoffManifold N P
  let μHat : Fin N → ℝ := fun i => if i.1 = 0 then xStar else yStar
  have hμHat_K : μHat ∈ kirchhoffManifold N P := by
    refine ⟨fun i => by dsimp [μHat]; split_ifs <;> linarith [hyStar_Icc.1], ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
      have h0 : μHat ⟨0, by omega⟩ = xStar := by simp [μHat]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), μHat i = ((N : ℝ) - 1) * yStar := by
        have : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), μHat i = yStar := fun i hi => by
          have : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [μHat, this]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [h0, hrest]; dsimp [xStar]; ring
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
      have h0 : μHat ⟨0, by omega⟩ = xStar := by simp [μHat]
      have hrest : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), μHat i = yStar ^ (N - 1) := by
        have : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), μHat i = yStar := fun i hi => by
          have : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [μHat, this]
        rw [Finset.prod_congr rfl this, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rw [h0, hrest]; exact hq_yStar
  -- Compactness of kirchhoffManifold N P!
  have hK_compact : IsCompact (kirchhoffManifold N P) := by
    set lb := P / (2 * (N : ℝ)) ^ (N - 1)
    have hlb_pos : 0 < lb := div_pos hP_pos (pow_pos (by positivity) _)
    have hchar_set : kirchhoffManifold N P =
        {ν : Fin N → ℝ | (∀ i, lb ≤ ν i) ∧ (∑ i : Fin N, ν i = 2 * (N : ℝ)) ∧ (∏ i : Fin N, ν i = P)} := by
      ext ν; constructor
      · rintro ⟨hpos, hsum, hprod⟩
        refine ⟨fun i => ?_, hsum, hprod⟩
        have hle_2N : ∀ j : Fin N, ν j ≤ 2 * (N : ℝ) := fun j => by
          have := Finset.single_le_sum (fun r _ => le_of_lt (hpos r)) (Finset.mem_univ j)
          linarith
        have hprod_erase : ∏ j ∈ Finset.univ.erase i, ν j ≤ (2 * (N : ℝ)) ^ (N - 1) := by
          calc ∏ j ∈ Finset.univ.erase i, ν j
              ≤ ∏ _j ∈ Finset.univ.erase i, (2 * (N : ℝ)) :=
                Finset.prod_le_prod₀ (fun j _ => le_of_lt (hpos j)) (fun j _ => hle_2N j)
            _ = (2 * (N : ℝ)) ^ (N - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have hprod_split : ν i * ∏ j ∈ Finset.univ.erase i, ν j = P := by
          rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; exact hprod
        have h1 : P ≤ ν i * (2 * (N : ℝ)) ^ (N - 1) := by
          rw [← hprod_split]
          exact mul_le_mul_of_nonneg_left hprod_erase (le_of_lt (hpos i))
        exact (div_le_iff₀ (pow_pos (by positivity) _)).mpr h1
      · rintro ⟨hlb, hsum, hprod⟩
        exact ⟨fun i => lt_of_lt_of_le hlb_pos (hlb i), hsum, hprod⟩
    rw [hchar_set]
    have hclosed : IsClosed {ν : Fin N → ℝ | (∀ i, lb ≤ ν i) ∧ (∑ i : Fin N, ν i = 2 * (N : ℝ)) ∧ (∏ i : Fin N, ν i = P)} := by
      have h1 : IsClosed {ν : Fin N → ℝ | ∀ i, lb ≤ ν i} := by
        rw [show {ν : Fin N → ℝ | ∀ i, lb ≤ ν i} = ⋂ i : Fin N, {ν : Fin N → ℝ | lb ≤ ν i} by ext; simp]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {ν : Fin N → ℝ | ∑ i : Fin N, ν i = 2 * (N : ℝ)} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {ν : Fin N → ℝ | ∏ i : Fin N, ν i = P} :=
        isClosed_eq (continuous_finsetProd _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter (h2.inter h3)
    have hbdd : Bornology.IsBounded {ν : Fin N → ℝ | (∀ i, lb ≤ ν i) ∧ (∑ i : Fin N, ν i = 2 * (N : ℝ)) ∧ (∏ i : Fin N, ν i = P)} := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin N → ℝ)]
      refine ⟨2 * (N : ℝ), fun ν hν => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hpos_i : 0 ≤ ν i := le_trans (le_of_lt hlb_pos) (hν.1 i)
      rw [Real.norm_of_nonneg hpos_i]
      have hle := Finset.single_le_sum (fun j _ => le_trans (le_of_lt hlb_pos) (hν.1 j)) (Finset.mem_univ i)
      linarith [hν.2.1]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  -- Continuity of sum phiAlpha on kirchhoffManifold N P
  let F : (Fin N → ℝ) → ℝ := fun ν => ∑ i : Fin N, phiAlpha α (ν i)
  have hF_cont : ContinuousOn F (kirchhoffManifold N P) := by
    intro ν hν
    refine ContinuousAt.continuousWithinAt ?_
    change Tendsto F (𝓝 ν) (𝓝 (F ν))
    refine tendsto_finsetSum _ fun i _ => ?_
    have hc1 : ContinuousAt (phiAlpha α) (ν i) := (hasDerivAt_phiAlpha (α := α) (hν.1 i)).continuousAt
    have hc2 : ContinuousAt (fun p : Fin N → ℝ => p i) ν := (continuous_apply i).continuousAt
    exact (ContinuousAt.comp (f := fun p : Fin N → ℝ => p i) (g := phiAlpha α) hc1 hc2).tendsto
  obtain ⟨νStar, hνStar_K, hνStar_max⟩ := hK_compact.exists_isMaxOn ⟨μHat, hμHat_K⟩ hF_cont
  -- Characterize ANY global maximizer ν on kirchhoffManifold N P: must be a permutation of μHat!
  have hchar_max : ∀ ν ∈ kirchhoffManifold N P, IsMaxOn F (kirchhoffManifold N P) ν →
      ∃ i₀ : Fin N, ν i₀ = xStar ∧ ∀ j ≠ i₀, ν j = yStar := by
    intro ν hνK hνMax
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ ν ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    -- Not all entries of ν are equal (otherwise ν i = 2 and P = 2^N, contradicting hP_top!)
    have hex_lt : ∃ k₀ : Fin N, ν k₀ < ν i₀ := by
      by_contra h; push Not at h
      have hall : ∀ k : Fin N, ν k = ν i₀ := fun k => le_antisymm (hi₀_max k (Finset.mem_univ k)) (h k)
      have hsum' : (N : ℝ) * ν i₀ = 2 * (N : ℝ) := by
        simpa [hall, Finset.sum_const, nsmul_eq_mul] using hνK.2.1
      have hval2 : ν i₀ = 2 := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        nlinarith
      have hprod' : (2 : ℝ) ^ N = P := by
        simpa [hall, hval2, Finset.prod_const] using hνK.2.2
      exact hP_top hprod'.symm
    rcases hex_lt with ⟨k₀, hk₀⟩
    -- By Step 2, every j ≠ i₀ has ν j < ν i₀!
    have hlt_max : ∀ j : Fin N, j ≠ i₀ → ν j < ν i₀ := fun j hji =>
      lt_of_le_of_ne (hi₀_max j (Finset.mem_univ j))
        (fun heq => kirchhoff_step2_unique_max hα hνK hνMax hji.symm heq.symm hk₀)
    -- By Step 1, every j ≠ i₀ has ν j = ν k₀!
    have hall_y : ∀ j : Fin N, j ≠ i₀ → ν j = ν k₀ := by
      intro j hji
      rcases lt_trichotomy (ν j) (ν k₀) with hlt | heq | hgt
      · exact absurd (kirchhoff_step1_two_levels hα hνK hνMax hlt hk₀) id
      · exact heq
      · exact absurd (kirchhoff_step1_two_levels hα hνK hνMax hgt (hlt_max j hji)) id
    set y := ν k₀
    have hx_eq : ν i₀ = 2 * (N : ℝ) - ((N : ℝ) - 1) * y := by
      have hsum' := hνK.2.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum'
      have hrest : ∑ j ∈ Finset.univ.erase i₀, ν j = ((N : ℝ) - 1) * y := by
        rw [Finset.sum_congr rfl (fun j hj => hall_y j (Finset.mem_erase.mp hj).1),
          Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hy_lt2 : y < 2 := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hqy : qPoly N y = P := by
      have hprod' := hνK.2.2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hx_eq] at hprod'
      have hrest : ∏ j ∈ Finset.univ.erase i₀, ν j = y ^ (N - 1) := by
        rw [Finset.prod_congr rfl (fun j hj => hall_y j (Finset.mem_erase.mp hj).1),
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rw [hrest] at hprod'
      exact hprod'
    -- Uniqueness of root of qPoly N on [0, 2] forces y = yStar!
    have hy_eq : y = yStar := by
      exact (qPoly_strictMonoOn hN).injOn
        ⟨le_of_lt (hνK.1 k₀), le_of_lt hy_lt2⟩ ⟨by linarith [hyStar_Icc.1], hyStar_Icc.2⟩
        (hqy.trans hq_yStar.symm)
    refine ⟨i₀, by rw [hx_eq, hy_eq], fun j hji => by rw [hall_y j hji, hy_eq]⟩
  obtain ⟨iS, hiS_x, hiS_y⟩ := hchar_max νStar hνStar_K hνStar_max
  have hFνStar : F νStar = phiAlpha α xStar + ((N : ℝ) - 1) * phiAlpha α yStar := by
    dsimp [F]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iS), hiS_x]
    have hrest : ∑ j ∈ Finset.univ.erase iS, phiAlpha α (νStar j) = ((N : ℝ) - 1) * phiAlpha α yStar := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [hiS_y j (Finset.mem_erase.mp hj).1]),
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hrest]
  have hμK : μ ∈ kirchhoffManifold N P := ⟨hμ_pos, hμ_sum, rfl⟩
  have hFμ_le_starP : F μ ≤ phiAlpha α xStar + ((N : ℝ) - 1) * phiAlpha α yStar :=
    hFνStar ▸ hνStar_max hμK
  -- Monotonicity in y* in [1, 2): psi(yStar) <= psi(1), strict if yStar > 1!
  have hpsi_le : phiAlpha α xStar + ((N : ℝ) - 1) * phiAlpha α yStar ≤
      phiAlpha α ((N : ℝ) + 1) + ((N : ℝ) - 1) * phiAlpha α 1 := by
    have h1 := (kirchhoff_twoLevel_strictAntiOn hN hα).antitoneOn
      (Set.left_mem_Icc.mpr (by norm_num)) hyStar_Icc hyStar_Icc.1
    have hv1 : 2 * (N : ℝ) - ((N : ℝ) - 1) * 1 = (N : ℝ) + 1 := by ring
    rwa [hv1] at h1
  refine ⟨le_trans hFμ_le_starP hpsi_le, fun heq => ?_⟩
  -- Equality forces BOTH F μ = F νStar AND yStar = 1 (hence xStar = N + 1)!
  have hyStar_eq1 : yStar = 1 := by
    by_contra hne
    have hgt : 1 < yStar := lt_of_le_of_ne hyStar_Icc.1 (Ne.symm hne)
    have hstrict := kirchhoff_twoLevel_strictAntiOn hN hα
      (Set.left_mem_Icc.mpr (by norm_num)) hyStar_Icc hgt
    dsimp only at hstrict
    have hv1 : 2 * (N : ℝ) - ((N : ℝ) - 1) * 1 = (N : ℝ) + 1 := by ring
    rw [hv1] at hstrict
    linarith
  have hxStar_eq : xStar = (N : ℝ) + 1 := by dsimp [xStar]; rw [hyStar_eq1]; ring
  have hμ_max : IsMaxOn F (kirchhoffManifold N P) μ := fun ν hν => by
    change F ν ≤ F μ
    have h1 : F ν ≤ F νStar := hνStar_max hν
    have h2 : F μ = phiAlpha α ((N : ℝ) + 1) + ((N : ℝ) - 1) * phiAlpha α 1 := heq
    rw [hFνStar, hxStar_eq, hyStar_eq1] at h1
    linarith
  obtain ⟨i₀, hi₀_x, hi₀_y⟩ := hchar_max μ hμK hμ_max
  exact ⟨i₀, hi₀_x.trans hxStar_eq, fun j hji => (hi₀_y j hji).trans hyStar_eq1⟩

/-! ## Section 4: Theorem 4 and Unconditional Graph-Class Corollaries -/

/-- **Theorem 4 (Unified Kirchhoff Matrix-Tree Variational Theorem on `alpha in (0, inf)`)**:
Let `G` be any connected graph on `n >= 3` vertices with `m` edges and `tau(G)` spanning trees.
If `tau(G) >= (m / (n - 1))^(n - 1)`, then for EVERY `alpha > 0`:
`graphRenyiEntropy alpha (starGraph n) <= graphRenyiEntropy alpha G`,
with equality if and only if `G ≃g starGraph n`.
(Together with `graphMinEntropy_ge_star`, this covers the entire half-line `alpha in (0, inf]`.) -/
theorem theorem4_kirchhoff_variational {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hkirch : ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) ≤ (spanningTreeCount G : ℝ)) :
    graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α G ∧
    (graphRenyiEntropy α G = graphRenyiEntropy α (starGraph n) ↔
      Nonempty (G ≃g starGraph n)) := by
  have hn0 : 0 < n := by omega
  have hN : 2 ≤ n - 1 := by omega
  have hN_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected (by omega) G hconn)
  -- Rescale μ̃_i = ((n - 1) / m) * lapEigPos G i
  let μTilde : Fin (n - 1) → ℝ := fun i => (((n : ℝ) - 1) / (G.edgeFinset.card : ℝ)) * lapEigPos G i
  have hμ_pos : ∀ i, 0 < μTilde i := fun i =>
    mul_pos (div_pos hn1_pos hm_pos) (lapEig_pos_of_connected G hconn i)
  have hμ_sum : ∑ i : Fin (n - 1), μTilde i = 2 * ((n - 1 : ℕ) : ℝ) := by
    dsimp [μTilde]
    rw [← Finset.mul_sum, sum_lapEigPos_eq_two_mul_edges hn0 G, hN_cast]
    field_simp [ne_of_gt hm_pos]
  have hμ_prod_ge : ((n - 1 : ℕ) : ℝ) + 1 ≤ ∏ i : Fin (n - 1), μTilde i := by
    dsimp [μTilde]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      kirchhoff_matrix_tree (by omega) G, hN_cast]
    have hpow_pos : 0 < ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) :=
      pow_pos (div_pos hm_pos hn1_pos) _
    have hinv : (((n : ℝ) - 1) / (G.edgeFinset.card : ℝ)) ^ (n - 1) *
        ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) = 1 := by
      rw [← mul_pow]
      have : ((n : ℝ) - 1) / (G.edgeFinset.card : ℝ) * ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) = 1 := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hn1_pos]
      rw [this, one_pow]
    have h1 : (n : ℝ) * 1 ≤ (n : ℝ) * ((((n : ℝ) - 1) / (G.edgeFinset.card : ℝ)) ^ (n - 1) * (spanningTreeCount G : ℝ)) := by
      have hfactor_nn : 0 ≤ (((n : ℝ) - 1) / (G.edgeFinset.card : ℝ)) ^ (n - 1) := by positivity
      have hmid : 1 ≤ (((n : ℝ) - 1) / (G.edgeFinset.card : ℝ)) ^ (n - 1) * (spanningTreeCount G : ℝ) := by
        calc (1 : ℝ) = (((n : ℝ) - 1) / (G.edgeFinset.card : ℝ)) ^ (n - 1) *
              ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) := hinv.symm
          _ ≤ (((n : ℝ) - 1) / (G.edgeFinset.card : ℝ)) ^ (n - 1) * (spanningTreeCount G : ℝ) :=
              mul_le_mul_of_nonneg_left hkirch hfactor_nn
      exact mul_le_mul_of_nonneg_left hmid (by positivity)
    linarith
  -- Apply kirchhoff_variational_max to μTilde!
  obtain ⟨hphi_le, hphi_eq⟩ := kirchhoff_variational_max hN hα μTilde hμ_pos hμ_sum hμ_prod_ge
  -- Connect μTilde / (2(n - 1)) = rhoEigPos G!
  have hrhoG_eq : rhoEigPos G = fun i => μTilde i / (2 * ((n - 1 : ℕ) : ℝ)) := by
    ext i; unfold rhoEigPos; dsimp [μTilde]; rw [hN_cast]
    field_simp [ne_of_gt hm_pos, ne_of_gt hn1_pos]
  have hrhoS_eq : rhoEigPos (starGraph n) = fun i => lapEigPos (starGraph n) i / (2 * ((n - 1 : ℕ) : ℝ)) := by
    ext i; unfold rhoEigPos; rw [starGraph_card_edgeFinset hn0]
  have hstar_phi : ∑ i : Fin (n - 1), phiAlpha α (lapEigPos (starGraph n) i) =
      phiAlpha α (((n - 1 : ℕ) : ℝ) + 1) + (((n - 1 : ℕ) : ℝ) - 1) * phiAlpha α 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 1)))]
    have h0 : lapEigPos (starGraph n) ⟨0, by omega⟩ = ((n - 1 : ℕ) : ℝ) + 1 := by
      unfold lapEigPos; rw [lapEig_starGraph_all (by omega), hN_cast]; simp [starSpectrum]
    have hrest : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1)), lapEigPos (starGraph n) i = 1 := by
      intro i hi
      have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hlt : i.1 + 1 ≠ n := by have := i.isLt; omega
      unfold lapEigPos; rw [lapEig_starGraph_all (by omega)]; simp [starSpectrum, hne0, hlt]
    rw [h0, Finset.sum_congr rfl (fun i hi => by rw [hrest i hi]), Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_one]
  -- Convert phiAlpha inequality to graphRenyiEntropy inequality across all 3 regimes of alpha!
  have hS_pos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by rw [hN_cast]; positivity
  rw [graphRenyiEntropy_eq_pos hn0 α (starGraph n), graphRenyiEntropy_eq_pos hn0 α G,
    hrhoG_eq, hrhoS_eq]
  -- Show equality of sum phiAlpha implies G ≃g starGraph n
  have heq_to_iso : ∑ i : Fin (n - 1), phiAlpha α (μTilde i) =
      phiAlpha α (((n - 1 : ℕ) : ℝ) + 1) + (((n - 1 : ℕ) : ℝ) - 1) * phiAlpha α 1 →
      Nonempty (G ≃g starGraph n) := by
    intro heq
    obtain ⟨i₀, hi₀_x, _⟩ := hphi_eq heq
    have hrho0_ge : (n : ℝ) / (2 * ((n : ℝ) - 1)) ≤ rhoEig G ⟨0, hn0⟩ := by
      have h1 : rhoEigPos G i₀ = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
        rw [hrhoG_eq]; dsimp only; rw [hi₀_x, hN_cast]; ring
      calc (n : ℝ) / (2 * ((n : ℝ) - 1)) = rhoEigPos G i₀ := h1.symm
        _ = rhoEig G ⟨i₀.1, by omega⟩ := rfl
        _ ≤ rhoEig G ⟨0, hn0⟩ := rhoEig_antitone G (Nat.zero_le i₀.1)
    have hrho0_star : rhoEig (starGraph n) ⟨0, hn0⟩ = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
      unfold rhoEig; rw [lapEig_starGraph_all (by omega), starGraph_card_edgeFinset hn0, hN_cast]
      simp [starSpectrum]
    have hmin := graphMinEntropy_ge_star (by omega) G hconn
    have hmin_le : graphMinEntropy hn0 G ≤ graphMinEntropy hn0 (starGraph n) := by
      rw [graphMinEntropy_eq hn0 G, graphMinEntropy_eq hn0 (starGraph n), hrho0_star]
      exact neg_le_neg (log2_le_log2 (div_pos (Nat.cast_pos.mpr hn0) (by positivity)) hrho0_ge)
    exact hmin.2.mp (le_antisymm hmin_le hmin.1)
  have hiso_to_eq : Nonempty (G ≃g starGraph n) →
      renyiEntropy α (fun i => μTilde i / (2 * ((n - 1 : ℕ) : ℝ))) =
      renyiEntropy α (fun i => lapEigPos (starGraph n) i / (2 * ((n - 1 : ℕ) : ℝ))) := by
    rintro ⟨e⟩
    have := graphRenyiEntropy_eq_of_iso α e
    rwa [graphRenyiEntropy_eq_pos hn0 α G, graphRenyiEntropy_eq_pos hn0 α (starGraph n),
      hrhoG_eq, hrhoS_eq] at this
  by_cases hα_lt : α < 1
  · have hα1 : α ≠ 1 := ne_of_lt hα_lt
    rw [renyiEntropy_eq_scale hα hα1 hS_pos _ (fun i => le_of_lt (lapEig_pos_of_connected (starGraph n) (starGraph_connected hn0) i)),
      renyiEntropy_eq_scale hα hα1 hS_pos _ (fun i => le_of_lt (hμ_pos i))]
    have hphi_rew : ∀ f : Fin (n - 1) → ℝ, ∑ i, phiAlpha α (f i) = -∑ i, (f i) ^ α := fun f => by
      simp [phiAlpha, hα_lt]
    rw [hphi_rew] at hphi_le hstar_phi
    have hpow_le : ∑ i : Fin (n - 1), (lapEigPos (starGraph n) i) ^ α ≤ ∑ i : Fin (n - 1), (μTilde i) ^ α := by
      linarith
    have hSα_pos : 0 < (2 * ((n - 1 : ℕ) : ℝ)) ^ α := Real.rpow_pos_of_pos hS_pos α
    have hA_pos : 0 < ∑ i : Fin (n - 1), (lapEigPos (starGraph n) i) ^ α :=
      Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (lapEig_pos_of_connected (starGraph n) (starGraph_connected hn0) i) α)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hB_pos : 0 < ∑ i : Fin (n - 1), (μTilde i) ^ α := lt_of_lt_of_le hA_pos hpow_le
    have hc_pos : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
    refine ⟨mul_le_mul_of_nonneg_left (log2_le_log2 (div_pos hA_pos hSα_pos)
      (div_le_div_of_nonneg_right hpow_le (le_of_lt hSα_pos))) (le_of_lt hc_pos),
      ⟨fun heq => ?_, fun hiso => by
        have h := hiso_to_eq hiso
        rwa [renyiEntropy_eq_scale hα hα1 hS_pos _ (fun i => le_of_lt (hμ_pos i)),
          renyiEntropy_eq_scale hα hα1 hS_pos _ (fun i => le_of_lt (lapEig_pos_of_connected (starGraph n) (starGraph_connected hn0) i))] at h⟩⟩
    have hlog := mul_left_cancel₀ (ne_of_gt hc_pos) heq
    have hdiv := log2_strictMonoOn.injOn (div_pos hB_pos hSα_pos) (div_pos hA_pos hSα_pos) hlog
    have hsum_eq := div_left_inj₀ (ne_of_gt hSα_pos) |>.mp hdiv
    exact heq_to_iso (by rw [hphi_rew, hsum_eq, ← hstar_phi])
  · by_cases hα_eq : α = 1
    · subst hα_eq
      rw [renyiEntropy_one, renyiEntropy_one,
        vonNeumannEntropy_eq_scale hS_pos _ (by rw [sum_lapEigPos_eq_two_mul_edges hn0, starGraph_card_edgeFinset hn0]),
        vonNeumannEntropy_eq_scale hS_pos _ hμ_sum]
      have hphi_rew : ∀ f : Fin (n - 1) → ℝ, ∑ i, phiAlpha 1 (f i) = ∑ i, f i * Real.log (f i) := fun f => by
        simp [phiAlpha]
      rw [hphi_rew] at hphi_le hstar_phi
      have hden_pos : 0 < 2 * ((n - 1 : ℕ) : ℝ) * Real.log 2 := mul_pos hS_pos log2_pos_const
      refine ⟨by linarith [div_le_div_of_nonneg_right (show ∑ i, μTilde i * Real.log (μTilde i) ≤
          ∑ i, lapEigPos (starGraph n) i * Real.log (lapEigPos (starGraph n) i) by linarith) (le_of_lt hden_pos)],
        ⟨fun heq => ?_, fun hiso => by
          have h := hiso_to_eq hiso
          rwa [renyiEntropy_one, renyiEntropy_one,
            vonNeumannEntropy_eq_scale hS_pos _ hμ_sum,
            vonNeumannEntropy_eq_scale hS_pos _ (by rw [sum_lapEigPos_eq_two_mul_edges hn0, starGraph_card_edgeFinset hn0])] at h⟩⟩
      have hdiv_eq : (∑ i, μTilde i * Real.log (μTilde i)) / (2 * ((n - 1 : ℕ) : ℝ) * Real.log 2) =
          (∑ i, lapEigPos (starGraph n) i * Real.log (lapEigPos (starGraph n) i)) / (2 * ((n - 1 : ℕ) : ℝ) * Real.log 2) := by
        linarith
      have hsum_eq := (div_left_inj₀ (ne_of_gt hden_pos)).mp hdiv_eq
      exact heq_to_iso (by rw [hphi_rew, hsum_eq, ← hstar_phi])
    · have hα_gt : 1 < α := lt_of_le_of_ne (not_lt.mp hα_lt) (Ne.symm hα_eq)
      rw [renyiEntropy_eq_scale hα hα_eq hS_pos _ (fun i => le_of_lt (lapEig_pos_of_connected (starGraph n) (starGraph_connected hn0) i)),
        renyiEntropy_eq_scale hα hα_eq hS_pos _ (fun i => le_of_lt (hμ_pos i))]
      have hphi_rew : ∀ f : Fin (n - 1) → ℝ, ∑ i, phiAlpha α (f i) = ∑ i, (f i) ^ α := fun f => by
        simp [phiAlpha, hα_lt, hα_eq]
      rw [hphi_rew] at hphi_le hstar_phi
      have hpow_le : ∑ i : Fin (n - 1), (μTilde i) ^ α ≤ ∑ i : Fin (n - 1), (lapEigPos (starGraph n) i) ^ α := by
        linarith
      have hSα_pos : 0 < (2 * ((n - 1 : ℕ) : ℝ)) ^ α := Real.rpow_pos_of_pos hS_pos α
      have hB_pos : 0 < ∑ i : Fin (n - 1), (μTilde i) ^ α :=
        Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hμ_pos i) α) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hA_pos : 0 < ∑ i : Fin (n - 1), (lapEigPos (starGraph n) i) ^ α := lt_of_lt_of_le hB_pos hpow_le
      have hc_neg : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      refine ⟨mul_le_mul_of_nonpos_left (log2_le_log2 (div_pos hB_pos hSα_pos)
        (div_le_div_of_nonneg_right hpow_le (le_of_lt hSα_pos))) (le_of_lt hc_neg),
        ⟨fun heq => ?_, fun hiso => by
          have h := hiso_to_eq hiso
          rwa [renyiEntropy_eq_scale hα hα_eq hS_pos _ (fun i => le_of_lt (hμ_pos i)),
            renyiEntropy_eq_scale hα hα_eq hS_pos _ (fun i => le_of_lt (lapEig_pos_of_connected (starGraph n) (starGraph_connected hn0) i))] at h⟩⟩
      have hlog := mul_left_cancel₀ (ne_of_lt hc_neg) heq
      have hdiv := log2_strictMonoOn.injOn (div_pos hB_pos hSα_pos) (div_pos hA_pos hSα_pos) hlog
      have hsum_eq := (div_left_inj₀ (ne_of_gt hSα_pos)).mp hdiv
      exact heq_to_iso (by rw [hphi_rew, hsum_eq, ← hstar_phi])

/-- **Corollary 4a (All Trees, ALL `alpha > 0`)**:
Every tree `T` on `n >= 3` vertices satisfies `H_alpha(K_{1, n-1}) <= H_alpha(T)` for EVERY
`alpha > 0`, with equality iff `T ≃g K_{1, n-1}`. -/
theorem cor_trees_star_min {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α T ∧
    (graphRenyiEntropy α T = graphRenyiEntropy α (starGraph n) ↔ Nonempty (T ≃g starGraph n)) := by
  have hm : T.edgeFinset.card = n - 1 := by
    have h1 := hT.card_edgeFinset; rw [Fintype.card_fin] at h1; omega
  have hkirch : ((T.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) ≤ (spanningTreeCount T : ℝ) := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hm, spanningTreeCount_tree T hT, Nat.cast_sub (by omega), Nat.cast_one,
      div_self (by linarith), one_pow]
  exact theorem4_kirchhoff_variational hn hα T hT.connected hkirch

/-- **Corollary 4b (All Unicyclic Graphs, ALL `alpha > 0`)**:
Every connected unicyclic graph `G` (`m = n`, `n >= 3`) satisfies `H_alpha(K_{1, n-1}) < H_alpha(G)`
strictly for EVERY `alpha > 0` (since `tau(G) >= 3 > e >= (1 + 1/(n - 1))^(n - 1)`). -/
theorem cor_unicyclic_star_min {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hm : G.edgeFinset.card = n) :
    graphRenyiEntropy α (starGraph n) < graphRenyiEntropy α G := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hpow_le_e : ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) ≤ Real.exp 1 := by
    rw [hm]
    have h1 : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) := by field_simp [ne_of_gt hn1_pos]; ring
    rw [h1]
    have hle : 1 + 1 / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
    calc (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1)
        ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ (n - 1) := pow_le_pow_left₀ (by positivity) hle _
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1))) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hn1_pos]
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have htau : (3 : ℝ) ≤ (spanningTreeCount G : ℝ) := by
    exact_mod_cast spanningTreeCount_unicyclic G hconn hm
  obtain ⟨hle, heq_iff⟩ := theorem4_kirchhoff_variational hn hα G hconn (by linarith)
  apply lt_of_le_of_ne hle
  intro heq
  rcases heq_iff.mp heq.symm with ⟨e⟩
  have hm_star : G.edgeFinset.card = n - 1 := by
    rw [card_edgeFinset_eq_of_iso e, starGraph_card_edgeFinset (by omega)]
  omega

/-- **Corollary 4c (All Bicyclic Graphs, ALL `alpha > 0`)**:
Every connected bicyclic graph `G` (`m = n + 1`, `n >= 4`) satisfies `H_alpha(K_{1, n-1}) < H_alpha(G)`
strictly for EVERY `alpha > 0` (since `tau(G) >= 8 > e^2 >= (1 + 2/(n - 1))^(n - 1)`). -/
theorem cor_bicyclic_star_min {n : ℕ} (hn : 4 ≤ n) {α : ℝ} (hα : 0 < α)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hm : G.edgeFinset.card = n + 1) :
    graphRenyiEntropy α (starGraph n) < graphRenyiEntropy α G := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hpow_le_e2 : ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) ≤ Real.exp 2 := by
    rw [hm, Nat.cast_add, Nat.cast_one]
    have h1 : ((n : ℝ) + 1) / ((n : ℝ) - 1) = 1 + 2 / ((n : ℝ) - 1) := by
      field_simp [ne_of_gt hn1_pos]; ring
    rw [h1]
    have hle : 1 + 2 / ((n : ℝ) - 1) ≤ Real.exp (2 / ((n : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (2 / ((n : ℝ) - 1))]
    calc (1 + 2 / ((n : ℝ) - 1)) ^ (n - 1)
        ≤ (Real.exp (2 / ((n : ℝ) - 1))) ^ (n - 1) := pow_le_pow_left₀ (by positivity) hle _
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (2 / ((n : ℝ) - 1))) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hn1_pos]
  have he2_lt8 : Real.exp 2 < 8 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h3 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have htau : (8 : ℝ) ≤ (spanningTreeCount G : ℝ) := by
    exact_mod_cast spanningTreeCount_bicyclic hn G hconn hm
  obtain ⟨hle, heq_iff⟩ := theorem4_kirchhoff_variational (by omega) hα G hconn (by linarith)
  apply lt_of_le_of_ne hle
  intro heq
  rcases heq_iff.mp heq.symm with ⟨e⟩
  have hm_star : G.edgeFinset.card = n - 1 := by
    rw [card_edgeFinset_eq_of_iso e, starGraph_card_edgeFinset (by omega)]
  omega

end DairykoEntropy
