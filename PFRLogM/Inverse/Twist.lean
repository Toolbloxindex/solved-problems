module

public import PFRLogM.Inverse.Dual

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

theorem zero_ft (g : V p n → ℂ) :
    ((‖𝔼 x, g x‖^2:ℝ):ℂ) = 𝔼 k, 𝔼 x, deriv g k x := by
  simpa [ft] using ft_sq g 0

theorem cube_eq (f : V p n → ℂ) :
    (cube f:ℂ) = 𝔼 h, 𝔼 k, 𝔼 a, 𝔼 x, deriv (deriv (deriv f h) k) a x := by
  simp only [cube,cast_avg,zero_ft]

def twist (g ω : V p n → ℂ) (h : V p n) := ‖𝔼 x, deriv g h x * ω x‖^2

theorem twist_eq (g ω : V p n → ℂ) (ho : ∀ x y, ω (x+y) = ω x * ω y) (hn : ∀ x, ‖ω x‖ = 1) :
    ((𝔼 h, twist g ω h : ℝ):ℂ) = 𝔼 k, ((‖𝔼 x, deriv g k x‖^2:ℝ):ℂ) * ω k := by
  rw [cast_avg]
  simp_rw [twist,zero_ft,Finset.expect_mul]
  rw [Finset.expect_comm]
  apply avg_eq
  intro k
  apply avg_eq
  intro h
  apply avg_eq
  intro x
  have he := cast_norm_sq (ω x)
  rw [hn] at he
  norm_num at he
  simp only [deriv,ho,map_mul,starRingEnd_self_apply,add_assoc,add_comm k h]
  conv_rhs => rw [← mul_one (_ * ω k),he]
  ring

theorem twist_bound {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (ω : V p n → ℂ)
    (ho : ∀ x y, ω (x+y) = ω x * ω y) (hn : ∀ x, ‖ω x‖ = 1) :
    ∃ u, (𝔼 h, twist g ω h) ≤ ‖ft g u‖^2 := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image univ (fun u => ‖ft g u‖^2) univ_nonempty
  refine ⟨u,le_trans (b := ∑ u, (‖ft g u‖^2)^2) ?_ ?_⟩
  · have hh : 0 ≤ 𝔼 h, twist g ω h := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
    rw [← Real.norm_of_nonneg hh,← Complex.norm_real,twist_eq g ω ho hn,fourth]
    refine (norm_avg _).trans (Finset.expect_le_expect ?_)
    intro k _
    rw [norm_mul,hn,mul_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  · calc
      _ ≤ ∑ v, ‖ft g u‖^2 * ‖ft g v‖^2 := by
        apply Finset.sum_le_sum
        intro v hv
        rw [sq (‖ft g v‖^2)]
        exact mul_le_mul_of_nonneg_right (hu v hv) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum,parseval]
        exact mul_le_of_le_one_right (sq_nonneg _) (Finset.expect_le univ_nonempty
          (fun x _ => pow_le_one₀ (norm_nonneg _) (hg x)))

end
end PFRLogM.Inverse
