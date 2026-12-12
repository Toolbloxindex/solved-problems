module

public import PFRLogM.Inverse.Spectrum

@[expose] public section

/-!
Squaring a Fourier coefficient of a derivative and interchanging the two
derivative directions gives a transform identity on pairs of a point and a
frequency. The normalization factor in dual_mass is the size of the original
vector space.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset
variable {p n : ℕ} [Fact p.Prime]

def angle (a b : V p n × V p n) : ℂ := χ a.2 b.1 * conj (χ b.2 a.1)
def mass (f : V p n → ℂ) (a : V p n × V p n) := bias f a.1 a.2

theorem selfdual (f : V p n → ℂ) (h u : V p n) :
    (bias f h u : ℂ) = 𝔼 k, ∑ v, (bias f k v : ℂ) * angle (h,u) (k,v) := by
  unfold bias
  rw [ft_sq]
  apply avg_eq
  intro k
  have hd : (𝔼 x, deriv (deriv f h) k x) = 𝔼 x, deriv (deriv f k) h x := by
    apply avg_eq
    intro x
    simp only [deriv,map_mul,starRingEnd_self_apply,add_assoc,add_comm k h]
    ring
  rw [hd,← inverse_sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  unfold angle
  dsimp only
  ring

theorem dual_mass (f : V p n → ℂ) (u : V p n × V p n) :
    (mass f u : ℂ) * Fintype.card (V p n) = ∑ v, (mass f v : ℂ) * angle u v := by
  rw [mass,selfdual,Fintype.expect_eq_sum_div_card,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    Fintype.sum_prod_type]
  rfl

theorem spec_sum (f : V p n → ℂ) :
    ∑ a, mass f a ^ 2 = cube f * Fintype.card (V p n) := by
  rw [cube,Fintype.expect_eq_sum_div_card,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun h _ => fourth (deriv f h)

theorem mass_nn (f : V p n → ℂ) (a : V p n × V p n) : 0 ≤ mass f a := sq_nonneg _

theorem deriv_le {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h x : V p n) :
    ‖deriv f h x‖ ≤ 1 := by
  rw [deriv,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

theorem sum_bias_le {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h : V p n) :
    ∑ u, bias f h u ≤ 1 := by
  unfold bias
  rw [parseval]
  exact Finset.expect_le univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (deriv_le hf h x)

theorem mass_le {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (a : V p n × V p n) :
    mass f a ≤ 1 :=
  (single_le_sum (f := bias f a.1) (fun _ _ => sq_nonneg _) (mem_univ a.2)).trans (sum_bias_le hf _)

theorem mass_total {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ a, mass f a ≤ Fintype.card (V p n) := by
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum (fun h _ => sum_bias_le hf h)).trans (by simp)

end
end PFRLogM.Inverse
