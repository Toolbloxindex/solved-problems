module

public import PFRLogM.Inverse.LinearBias

/-!
# Large cube averages

Choose a maximum Fourier coefficient for each derivative. Self-duality lets
us bound the loss in squared modulus at a difference of two chosen pairs by
twice the sum of the two losses. When the cube average exceeds 11/12, each
triangle has a translate on which the three losses sum to less than 1/4.
All three frequency differences are then unique maximizers. They sum around
the triangle to zero, so the maximizing frequency is a linear function.
-/

@[expose] public section

namespace PFRLogM.Inverse
open scoped BigOperators ComplexConjugate
open Finset
variable {p n : ℕ} [Fact p.Prime] {f : V p n → ℂ}

private theorem angle_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    2 * z.re + 2 * w.re - 3 ≤ (z * conj w).re := by
  have hn (u : ℂ) (h : ‖u‖ = 1) : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith [hn z hz, hn w hw, sq_nonneg (z.re + w.re - 2), sq_nonneg (z.im + w.im)]

private theorem mass_sub_le_loss (hf : ∀ x, ‖f x‖ ≤ 1) (a b : Pair p n) :
    2 * mass f a + 2 * mass f b - 3 ≤ mass f (a - b) := by
  have h (u : Pair p n) :
      mass f u * Fintype.card (V p n) = ∑ v, mass f v * (angle u v).re := by
    simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.natCast_re] using
      congrArg Complex.re (dual_mass f u)
  have hn (u v : Pair p n) : ‖angle u v‖ = 1 := by simp [angle]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Fintype.card (V p n) by positivity)
  have he (v : Pair p n) (_ : v ∈ univ) :
      2 * (mass f v * (angle a v).re) + 2 * (mass f v * (angle b v).re) - 3 * mass f v ≤
        mass f v * (angle (a-b) v).re := by
    rw [angle_sub]
    linarith only [mul_le_mul_of_nonneg_left (angle_bound (hn a v) (hn b v)) (mass_nn f v)]
  have hs := Finset.sum_le_sum he
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← h, ← h, ← h] at hs
  linarith [mass_total hf]

private theorem mean_max_bias (hf : ∀ x, ‖f x‖ ≤ 1) (v : V p n → V p n)
    (hv : ∀ h u, bias f h u ≤ bias f h (v h)) :
    cube f ≤ 𝔼 h, bias f h (v h) := by
  apply Finset.expect_le_expect
  intro h _
  rw [← fourth]
  calc
    _ ≤ ∑ u, bias f h (v h) * bias f h u := Finset.sum_le_sum fun u _ => by
      change bias f h u ^ 2 ≤ _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hv h u) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (sum_bias_le hf h)

private theorem max_bias_sub (hf : ∀ x, ‖f x‖ ≤ 1) (v : V p n → V p n)
    (hv : ∀ h u, bias f h u ≤ bias f h (v h)) (x y : V p n)
    (hxy : 7/4 < bias f x (v x) + bias f y (v y)) :
    v (x-y) = v x - v y := by
  have he := mass_sub_le_loss hf (x, v x) (y, v y)
  change 2 * bias f x (v x) + 2 * bias f y (v y) - 3 ≤ bias f (x-y) (v x - v y) at he
  by_contra hne
  have hs : ∑ u ∈ ({v (x-y), v x - v y} : Finset _), bias f (x-y) u ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (sum_bias_le hf (x-y))
  rw [sum_pair hne] at hs
  linarith [hv (x-y) (v x - v y)]

theorem large_cube_linear (hf : ∀ x, ‖f x‖ ≤ 1) (hu : 11/12 < cube f) :
    ∃ M : MatrixMap p n, cube f ≤ linearMean f M 0 := by
  choose v hv using fun h => Finset.exists_max_image univ (bias f h) univ_nonempty
  have hmax (h u : V p n) := (hv h).2 u (mem_univ _)
  let b := fun h => bias f h (v h)
  have hb : cube f ≤ 𝔼 h, b h := mean_max_bias hf v hmax
  have h1 (h : V p n) : b h ≤ 1 := mass_le hf (h, v h)
  have hadd (x y : V p n) : v (x+y) = v x + v y := by
    have hs (a : V p n) : (𝔼 t, b (t+a)) = 𝔼 t, b t :=
      Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
    have ht : 3 * cube f ≤ 𝔼 t, (b (t+(x+y)) + b (t+y) + b t) := by
      rw [expect_add_distrib, expect_add_distrib, hs, hs]
      linarith
    obtain ⟨t, _, ht⟩ := Finset.exists_le_of_le_expect univ_nonempty ht
    have hd := max_bias_sub hf v hmax
    have hxy := hd (t+(x+y)) t (by change 7/4 < b _ + b _; linarith [h1 (t+y)])
    have hx := hd (t+(x+y)) (t+y) (by change 7/4 < b _ + b _; linarith [h1 t])
    have hy := hd (t+y) t (by change 7/4 < b _ + b _; linarith [h1 (t+(x+y))])
    rw [add_sub_cancel_left] at hxy hy
    rw [show t+(x+y)-(t+y) = x by abel] at hx
    rw [hxy, hx, hy, sub_add_sub_cancel]
  let g := AddMonoidHom.mk' v hadd
  refine ⟨g.toZModLinearMap p, ?_⟩
  simp only [linearMean, add_zero, AddMonoidHom.coe_toZModLinearMap]
  exact hb

end PFRLogM.Inverse
