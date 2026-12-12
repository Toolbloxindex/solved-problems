module

public import PFRLogM.Inverse.Lift

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

theorem dot_add' (u v w : V p n) : dot u (v+w) = dot u v + dot u w := by
  rw [dot_comm,dot_add,dot_comm v,dot_comm w]

theorem dot_sub' (u v w : V p n) : dot u (v-w) = dot u v - dot u w := by
  rw [dot_comm,dot_sub,dot_comm v,dot_comm w]

def skew (M : MatrixMap p n) (x y : V p n) := dot (M x) y - dot (M y) x

theorem skew_add (M : MatrixMap p n) (x y z : V p n) :
    skew M (x+y) z = skew M x z + skew M y z := by
  simp only [skew,map_add,dot_add,dot_add']
  ring

theorem skew_sub (M : MatrixMap p n) (x y z : V p n) :
    skew M x (y-z) = skew M x y - skew M x z := by
  simp only [skew,map_sub,dot_sub,dot_sub']
  ring

def rad (M : MatrixMap p n) (y : V p n) : ℝ := if ∀ x, skew M x y = 0 then 1 else 0

theorem rad_nn (M : MatrixMap p n) (y : V p n) : 0 ≤ rad M y := by unfold rad; split <;> simp

theorem skew_avg (M : MatrixMap p n) (y : V p n) :
    𝔼 x, expc (skew M x y) = (rad M y : ℂ) := by
  unfold rad
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨x,hx⟩ := not_forall.mp h
    rw [Complex.ofReal_zero]
    refine cancel_avg (fun z => expc (skew M z y)) (fun a b => by rw [skew_add,expc_add]) (y := x) ?_
    rw [expc,← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
    exact fun he => hx (neg_eq_zero.mp (ZMod.injective_stdAddChar he))

theorem avg_sq {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → ℂ) :
    ‖𝔼 i, g i‖^2 ≤ 𝔼 i, ‖g i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_avg g) 2).trans ?_
  simpa using Finset.expect_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => ‖g i‖)

theorem shift_rad (M : MatrixMap p n) (z : V p n) :
    𝔼 y, rad M (y-z) = 𝔼 y, rad M y :=
  Fintype.expect_equiv (Equiv.subRight z) _ _ (fun _ => rfl)


def kernel (M : MatrixMap p n) (B : V p n → ℂ) (x : V p n) :=
  𝔼 y, B y * expc (skew M x y)

theorem kernel_sq (M : MatrixMap p n) (B : V p n → ℂ) :
    ((𝔼 x, ‖kernel M B x‖^2:ℝ):ℂ) =
      𝔼 z, 𝔼 y, B y * conj (B z) * (rad M (y-z) : ℂ) := by
  rw [cast_avg]
  simp_rw [cast_norm_sq,kernel,conj_avg,Finset.mul_expect,Finset.expect_mul]
  rw [Finset.expect_comm]
  apply avg_eq
  intro z
  rw [Finset.expect_comm]
  apply avg_eq
  intro y
  rw [← skew_avg,Finset.mul_expect]
  apply avg_eq
  intro x
  rw [map_mul,expc_conj,skew_sub,sub_eq_add_neg,expc_add]
  ring

theorem skew_bound (M : MatrixMap p n) {A B : V p n → ℂ} (ha : ∀ x, ‖A x‖ ≤ 1)
    (hb : ∀ x, ‖B x‖ ≤ 1) :
    ‖𝔼 x, A x * kernel M B x‖^2 ≤ 𝔼 y, rad M y := by
  refine (avg_sq _).trans (le_trans (b := 𝔼 x, ‖kernel M B x‖^2) ?_ ?_)
  · refine Finset.expect_le_expect fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha x)
  have he : 0 ≤ 𝔼 x, ‖kernel M B x‖^2 := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  rw [← Real.norm_of_nonneg he,← Complex.norm_real,kernel_sq]
  refine (norm_avg _).trans (Finset.expect_le univ_nonempty ?_)
  intro z _
  rw [← shift_rad M z]
  refine (norm_avg _).trans (Finset.expect_le_expect ?_)
  intro y _
  rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (rad_nn _ _)]
  exact mul_le_of_le_one_left (rad_nn _ _) ((mul_le_of_le_one_left (norm_nonneg _) (hb y)).trans (hb z))

end
end PFRLogM.Inverse
