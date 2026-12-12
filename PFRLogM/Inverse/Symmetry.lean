module

public import PFRLogM.Inverse.Skew
public import PFRLogM.Inverse.LinearBias

@[expose] public section

/-!
In the squared Fourier coefficient put y = x + h and s = 2x + h + k.
At fixed s the phase splits into two single-variable factors times the
alternating character. Orthogonality then controls the density of its radical.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def leftFactor (f : V p n → ℂ) (M : MatrixMap p n) (w s x : V p n) :=
  f x * f (s-x) * expc (-dot (M x) (s-x) - dot w x)

def rightFactor (f : V p n → ℂ) (M : MatrixMap p n) (w s y : V p n) :=
  conj (f y * f (s-y)) * expc (dot (M y+w) (s-y))

theorem rotate_avg {ι : Type} [Fintype ι] (F : ι → ι → ι → ℂ) :
    𝔼 h, 𝔼 k, 𝔼 x, F h k x = 𝔼 x, 𝔼 h, 𝔼 k, F h k x := by
  have he (h : ι) : 𝔼 k, 𝔼 x, F h k x = 𝔼 x, 𝔼 k, F h k x := Finset.expect_comm _ _ _
  simp_rw [he]
  exact Finset.expect_comm _ _ _

theorem separation (f : V p n → ℂ) (M : MatrixMap p n) (w : V p n) :
    (linearMean f M w : ℂ) =
    𝔼 s, 𝔼 x, leftFactor f M w s x * kernel M (rightFactor f M w s) x := by
  rw [linearMean,cast_avg]
  simp_rw [bias,ft_sq,Finset.expect_mul,kernel,Finset.mul_expect]
  rw [rotate_avg]
  conv_rhs => rw [← rotate_avg]
  apply avg_eq
  intro x
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ ?_
  intro h
  change (𝔼 k, deriv (deriv f h) k x * χ (M h+w) k) =
    𝔼 s, leftFactor f M w s x * (rightFactor f M w s (x+h) * expc (skew M x (x+h)))
  refine Fintype.expect_equiv (Equiv.addLeft (x+(x+h))) _ _ ?_
  intro k
  simp only [show Equiv.addLeft (x+(x+h)) k = x+(x+h)+k by rfl,deriv,leftFactor,rightFactor,skew,χ,map_mul,starRingEnd_self_apply]
  rw [show x+(x+h)+k-x = x+k+h by abel,show x+(x+h)+k-(x+h) = x+k by abel]
  have he : dot (M h+w) k =
      -dot (M x) (x+k+h) - dot w x + dot (M (x+h)+w) (x+k) +
      (dot (M x) (x+h) - dot (M (x+h)) x) := by
    simp only [map_add,dot_add,dot_add']
    ring
  rw [he,expc_add,expc_add]
  ring

theorem symmetry {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (M : MatrixMap p n) (w : V p n) :
    linearMean f M w ^ 2 ≤ 𝔼 y, rad M y := by
  rw [← sq_abs,← Real.norm_eq_abs,← Complex.norm_real,separation]
  refine (avg_sq _).trans (Finset.expect_le univ_nonempty ?_)
  intro s _
  apply skew_bound
  · intro x
    rw [leftFactor,norm_mul,norm_expc,mul_one,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
  · intro y
    rw [rightFactor,norm_mul,norm_expc,mul_one,RCLike.norm_conj,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

end
end PFRLogM.Inverse
