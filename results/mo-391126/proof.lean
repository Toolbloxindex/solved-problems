import OMAStatements.S_mo_391126

-- Problem: On Choquet's characterization of antiderivatives
-- Upstream: formal-conjectures statements/mo-391126.lean:0 (declaration OMA.S_mo_391126.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Choquet391126

open Filter Set
open scoped Topology

noncomputable def oscillation (a x : ℝ) : ℝ := x ^ 2 * Real.sin (a * x⁻¹)

lemma oscillation_zero (a : ℝ) : HasDerivAt (oscillation a) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply squeeze_zero_norm (a := fun x : ℝ => |x|)
  · intro x
    have hs : slope (oscillation a) 0 x = x * Real.sin (a * x⁻¹) := by
      by_cases hx : x = 0
      · simp [hx]
      · simp only [slope_def_field, oscillation, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_mul, sub_zero]
        field_simp
    rw [hs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
  · have hc : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 |(0 : ℝ)|) :=
      continuous_id.abs.continuousAt
    simpa only [abs_zero] using hc.mono_left nhdsWithin_le_nhds

lemma oscillation_deriv (a x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (oscillation a) (2 * x * Real.sin (a * x⁻¹) - a * Real.cos (a * x⁻¹)) x := by
  have hi := (hasDerivAt_inv hx).const_mul a
  have hs : HasDerivAt (fun y => Real.sin (a * y⁻¹))
      (Real.cos (a * x⁻¹) * (a * -(x ^ 2)⁻¹)) x := by
    have hd := (Real.hasDerivAt_sin (a * x⁻¹)).comp x hi
    exact hd
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have hd := (hasDerivAt_id x).pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq] at hd
    exact hd
  have hp : HasDerivAt (oscillation a)
      (2 * x * Real.sin (a * x⁻¹) + x ^ 2 * (Real.cos (a * x⁻¹) * (a * -(x ^ 2)⁻¹))) x :=
    hpow.mul hs
  have hcancel : x ^ 2 * (Real.cos (a * x⁻¹) * (a * -(x ^ 2)⁻¹)) =
      -(a * Real.cos (a * x⁻¹)) := by
    field_simp
  simpa only [hcancel, sub_eq_add_neg] using hp

noncomputable def oscillationDeriv (x : ℝ) : ℝ :=
  if x = 0 then 0 else 2 * x * Real.sin x⁻¹ - Real.cos x⁻¹

lemma oscillation_one (x : ℝ) : HasDerivAt (oscillation 1) (oscillationDeriv x) x := by
  by_cases hx : x = 0
  · subst x
    simpa [oscillationDeriv] using oscillation_zero 1
  · simpa [oscillationDeriv, hx] using oscillation_deriv 1 x hx

lemma oscillationDeriv_lower (x : ℝ) : -3 ≤ oscillationDeriv x := by
  by_cases hx : x = 0
  · norm_num [oscillationDeriv, hx]
  have hb : |x * Real.sin x⁻¹| ≤ 1 := calc
    |x * Real.sin x⁻¹| = |x| * |Real.sin x⁻¹| := abs_mul _ _
    _ ≤ |x| * |x⁻¹| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
    _ = 1 := by rw [abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hx)]
  simp only [oscillationDeriv, if_neg hx]
  linarith [(abs_le.mp hb).1, Real.cos_le_one x⁻¹]

lemma no_square_primitive :
    ¬ ∃ Q : ℝ → ℝ, ∀ x, HasDerivAt Q (oscillationDeriv x ^ 2) x := by
  rintro ⟨Q, hQ⟩
  -- The double-angle identity gives a comparison function with positive slope at zero.
  let B : ℝ → ℝ := fun x => x / 4 - (1 / 4) * oscillation 2 x
  have hl (x : ℝ) : HasDerivAt (fun y : ℝ => y / 4) (1 / 4) x :=
    (hasDerivAt_id x).div_const 4
  have hB0 : HasDerivAt B (1 / 4) 0 := by
    have hb := (hl 0).sub ((oscillation_zero 2).const_mul (1 / 4))
    rw [mul_zero, sub_zero] at hb
    exact hb
  have hB (x : ℝ) (hx : x ≠ 0) :
      HasDerivAt B
        (1 / 4 - (1 / 4) * (2 * x * Real.sin (2 * x⁻¹) - 2 * Real.cos (2 * x⁻¹))) x :=
    (hl x).sub ((oscillation_deriv 2 x hx).const_mul (1 / 4))
  let D : Set ℝ := Icc 0 (1 / 32)
  have hm : MonotoneOn (Q - B) D := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · have hcontQ : Continuous Q := continuous_iff_continuousAt.mpr fun x =>
        (hQ x).continuousAt
      have hcontB : Continuous B := continuous_iff_continuousAt.mpr fun x => by
        by_cases hx : x = 0
        · subst x
          exact hB0.continuousAt
        · exact (hB x hx).continuousAt
      exact (hcontQ.sub hcontB).continuousOn
    · intro x hx
      have hx' : x ∈ Ioo (0 : ℝ) (1 / 32) := by
        simpa only [D, interior_Icc] using hx
      exact ((hQ x).sub (hB x hx'.1.ne')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ioo (0 : ℝ) (1 / 32) := by
        simpa only [D, interior_Icc] using hx
      rw [((hQ x).sub (hB x hx'.1.ne')).deriv]
      rw [oscillationDeriv, if_neg hx'.1.ne', Real.cos_two_mul]
      have hsc : |Real.sin x⁻¹ * Real.cos x⁻¹| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
      have hxpos : 0 < x := hx'.1
      have hcross := mul_le_mul_of_nonneg_left (abs_le.mp hsc).2
        (show 0 ≤ 4 * x by positivity)
      have hsin := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (2 * x⁻¹))
        (show 0 ≤ x / 2 by positivity)
      nlinarith only [hcross, hsin, hx'.2, sq_nonneg (2 * x * Real.sin x⁻¹)]
  have hacc : AccPt (0 : ℝ) (𝓟 D) := by
    rw [accPt_principal_iff_nhdsWithin]
    have heq : D \ ({0} : Set ℝ) = Ioi 0 ∩ Iic (1 / 32) := by
      ext x
      simp only [D, Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_inter_iff, mem_Ioi, mem_Iic]
      constructor
      · rintro ⟨⟨hx, hy⟩, hn⟩
        exact ⟨lt_of_le_of_ne hx (Ne.symm hn), hy⟩
      · exact fun ⟨hx, hy⟩ => ⟨⟨hx.le, hy⟩, hx.ne'⟩
    rw [heq, inter_comm, nhdsWithin_inter_of_mem]
    · exact nhdsWithin_Ioi_neBot le_rfl
    · exact mem_nhdsWithin_of_mem_nhds
        (mem_of_superset (Iio_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))
          fun _ hx => (mem_Iio.mp hx).le)
  have h0 := (hQ 0).sub hB0
  have hn := h0.hasDerivWithinAt.nonneg_of_monotoneOn hacc hm
  norm_num [oscillationDeriv] at hn

lemma changed_derivative (f F G : ℝ → ℝ) (h : ℝ ≃ₜ ℝ) (c : ℝ)
    (hk : ∀ x, h.symm x = x + c * F x)
    (hF : ∀ x, HasDerivAt F (f x) x)
    (hG : ∀ x, HasDerivAt G (f (h x)) x)
    (x : ℝ) : HasDerivAt (fun y => G (h.symm y) - F y) (c * (f x)^2) x := by
  have hd : HasDerivAt (fun y => h.symm y) (1 + c * f x) x := by
    rw [show (fun y => h.symm y) = (fun y => y + c * F y) from funext hk]
    exact (hasDerivAt_id x).add ((hF x).const_mul c)
  have hc := (hG (h.symm x)).comp x hd
  rw [h.apply_symm_apply x] at hc
  have hd' : HasDerivAt (fun y => G (h.symm y) - F y) (f x * (1 + c * f x) - f x) x :=
    hc.sub (hF x)
  convert hd' using 1
  ring

lemma oscillating_homeomorph :
    ∃ k : ℝ ≃ₜ ℝ, ∀ x, k x = x + (1 / 4) * oscillation 1 x := by
  let K : ℝ → ℝ := fun x => x + (1 / 4) * oscillation 1 x
  have hK (x : ℝ) : HasDerivAt K (1 + (1 / 4) * oscillationDeriv x) x :=
    (hasDerivAt_id x).add ((oscillation_one x).const_mul (1 / 4))
  have hmono : StrictMono K := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hK x).deriv]
    linarith [oscillationDeriv_lower x]
  -- The derivative of K is at least one quarter, giving bounds in both tails.
  let L : ℝ → ℝ := fun x => K x - x / 4
  have hL (x : ℝ) : HasDerivAt L (1 + (1 / 4) * oscillationDeriv x - 1 / 4) x :=
    (hK x).sub ((hasDerivAt_id x).div_const 4)
  have hLmono : Monotone L := by
    apply monotone_of_deriv_nonneg (fun x => (hL x).differentiableAt)
    intro x
    rw [(hL x).deriv]
    linarith [oscillationDeriv_lower x]
  have hL0 : L 0 = 0 := by simp [L, K, oscillation]
  have hsurj : Function.Surjective K := by
    intro y
    let r : ℝ := 4 * |y| + 1
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hl := hLmono (show -r ≤ 0 by linarith)
    have hu := hLmono hr
    rw [hL0] at hl hu
    change K (-r) - (-r) / 4 ≤ 0 at hl
    change 0 ≤ K r - r / 4 at hu
    have hy : y ∈ Icc (K (-r)) (K r) := by
      have ha := neg_abs_le y
      have hb := le_abs_self y
      constructor <;> dsimp [r] at hl hu <;> linarith
    have hcont : Continuous K := continuous_iff_continuousAt.mpr fun x => (hK x).continuousAt
    obtain ⟨x, _, hxy⟩ := intermediate_value_Icc (show -r ≤ r by linarith) hcont.continuousOn hy
    exact ⟨x, hxy⟩
  exact ⟨(StrictMono.orderIsoOfSurjective K hmono hsurj).toHomeomorph, fun _ => rfl⟩

end Choquet391126

open Choquet391126

theorem OMA.solution : type_of% @OMA.S_mo_391126.main := by
  obtain ⟨k, hk⟩ := oscillating_homeomorph
  refine ⟨oscillationDeriv, oscillation 1, k.symm, oscillation_one, ?_⟩
  rintro ⟨G, hG⟩
  apply no_square_primitive
  refine ⟨fun x => 4 * (G (k x) - oscillation 1 x), fun x => ?_⟩
  -- Pulling G back along k and subtracting the original primitive isolates the square.
  have hc := changed_derivative oscillationDeriv (oscillation 1) G k.symm
    (1 / 4) hk oscillation_one hG x
  have hd := hc.const_mul 4
  rw [Homeomorph.symm_symm] at hd
  rw [show (4 : ℝ) * (1 / 4 * oscillationDeriv x ^ 2) = oscillationDeriv x ^ 2 by ring] at hd
  exact hd
