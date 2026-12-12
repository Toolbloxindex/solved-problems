module

public import PFRLogM.Inverse.Fourier

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset
variable {p n : ℕ} [Fact p.Prime]

theorem chi_sum (u : V p n) : ∑ x, χ u x = if u = 0 then (Fintype.card (V p n):ℂ) else 0 := by
  have hh := chi_avg u
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hh
  rw [hh]
  split <;> simp

theorem inverse_sq (f : V p n → ℂ) (t : V p n) :
    ∑ u, ((‖ft f u‖^2:ℝ):ℂ) * conj (χ u t) = 𝔼 x, deriv f t x := by
  simp_rw [ft_sq,Finset.expect_mul _ (fun h => (𝔼 x, deriv f h x) * χ _ h),mul_assoc,← chi_sub']
  rw [← Finset.expect_sum_comm]
  simp_rw [← Finset.mul_sum,fun u y => chi_comm u (y-t),chi_sum]
  simp only [sub_eq_zero, mul_ite,mul_zero]
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_ite_eq']
  simp

theorem parseval (f : V p n → ℂ) : ∑ u, ‖ft f u‖^2 = 𝔼 x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,cast_avg,← show (𝔼 x, deriv f 0 x) = 𝔼 x, ((‖f x‖^2:ℝ):ℂ) by
    simp only [deriv,add_zero,cast_norm_sq]]
  simpa only [chi_zero',map_one,mul_one] using inverse_sq f 0

theorem fourth (f : V p n → ℂ) :
    ∑ u, (‖ft f u‖^2)^2 = 𝔼 h, ‖𝔼 x, deriv f h x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,cast_avg]
  have he (u : V p n) :
      (((‖ft f u‖^2)^2:ℝ):ℂ) =
        𝔼 h, conj (𝔼 x, deriv f h x) * (((‖ft f u‖^2:ℝ):ℂ) * conj (χ u h)) := by
    rw [Complex.ofReal_pow,sq]
    conv_lhs => rhs; rw [← Complex.conj_ofReal, ft_sq,conj_avg]
    rw [Finset.mul_expect]
    apply avg_eq
    intro h
    rw [map_mul]
    ring
  simp_rw [he]
  rw [← Finset.expect_sum_comm]
  apply avg_eq
  intro h
  rw [← Finset.mul_sum,inverse_sq,cast_norm_sq,mul_comm]

end
end PFRLogM.Inverse
