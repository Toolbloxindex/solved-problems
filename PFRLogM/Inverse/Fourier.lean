module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Averages are normalized by the cardinality of the domain. Frequency sums are
unnormalized. The character expc carries a minus sign. The function cube is the
eighth power of the Gowers norm, as proved by cube_eq in Twist.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset

abbrev V (p n : ℕ) := Fin n → ZMod p
variable {p n : ℕ} [Fact p.Prime]

def dot (u v : V p n) := ∑ i, u i * v i
def expc (a : ZMod p) : ℂ := ZMod.stdAddChar (-a)
def χ (u v : V p n) : ℂ := expc (dot u v)

@[simp] theorem expc_zero : expc (0 : ZMod p) = 1 := by
  simp [expc,AddChar.map_zero_eq_one]

theorem expc_add (a b : ZMod p) : expc (a+b) = expc a * expc b := by
  simp only [expc,neg_add,AddChar.map_add_eq_mul]

@[simp] theorem norm_expc (a : ZMod p) : ‖expc a‖ = 1 := by
  exact Circle.norm_coe _

theorem expc_conj (a : ZMod p) : conj (expc a) = expc (-a) := by
  apply mul_left_cancel₀ (show expc a ≠ 0 from norm_ne_zero_iff.mp (by simp))
  rw [← expc_add,add_neg_cancel,expc_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_expc]
  norm_num

theorem dot_comm (u v : V p n) : dot u v = dot v u := by simp [dot,mul_comm]
theorem dot_add (u v w : V p n) : dot (u+v) w = dot u w + dot v w := by
  simp [dot,add_mul,Finset.sum_add_distrib]
theorem dot_sub (u v w : V p n) : dot (u-v) w = dot u w - dot v w := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem chi_zero (u : V p n) : χ 0 u = 1 := by simp [χ,dot]
@[simp] theorem chi_zero' (u : V p n) : χ u 0 = 1 := by simp [χ,dot]
@[simp] theorem chi_norm (u v : V p n) : ‖χ u v‖ = 1 := norm_expc _
theorem chi_comm (u v : V p n) : χ u v = χ v u := congrArg expc (dot_comm _ _)
theorem chi_add (u v w : V p n) : χ (u+v) w = χ u w * χ v w := by rw [χ,dot_add,expc_add]; rfl
theorem chi_add' (u v w : V p n) : χ u (v+w) = χ u v * χ u w := by
  rw [chi_comm,chi_add,chi_comm v,chi_comm w]
theorem chi_sub (u v w : V p n) : χ (u-v) w = χ u w * conj (χ v w) := by
  unfold χ
  rw [dot_sub,expc_conj,sub_eq_add_neg,expc_add]
theorem chi_sub' (u v w : V p n) : χ u (v-w) = χ u v * conj (χ u w) := by
  rw [chi_comm,chi_sub,chi_comm v,chi_comm w]

variable {α β : Type*} [Fintype α] [Fintype β]

theorem avg_eq {f g : α → ℂ} (h : ∀ i, f i = g i) : 𝔼 i, f i = 𝔼 i, g i :=
  congrArg (Finset.expect univ) (funext h)

theorem avg_shift [AddCommGroup α] (f : α → ℂ) (a : α) :
    𝔼 i, f (i+a) = 𝔼 i, f i := Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem norm_avg (f : α → ℂ) : ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem conj_avg (f : α → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp [Fintype.expect_eq_sum_div_card]

theorem cast_avg (f : α → ℝ) : ((𝔼 i, f i : ℝ) : ℂ) = 𝔼 i, (f i : ℂ) := by
  simp [Fintype.expect_eq_sum_div_card]

theorem cast_norm_sq (a : ℂ) : ((‖a‖^2:ℝ):ℂ) = a * conj a := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem cancel_avg [AddCommGroup α] (f : α → ℂ)
    (hf : ∀ x y, f (x+y) = f x * f y) {y : α} (hy : f y ≠ 1) :
    𝔼 x, f x = 0 := by
  have he := avg_shift f y
  simp_rw [hf,← Finset.expect_mul] at he
  apply (mul_eq_zero.mp (show (𝔼 x, f x) * (f y - 1) = 0 by rw [mul_sub,he,mul_one,sub_self])).resolve_right
  exact sub_ne_zero.mpr hy

theorem chi_avg (u : V p n) : 𝔼 x, χ u x = if u = 0 then 1 else 0 := by
  split
  · subst u; simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine cancel_avg (χ u) (chi_add' u) (y := Pi.single i 1) ?_
    have hd : dot u (Pi.single i 1) = u i := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [χ,hd,expc,← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
    exact fun he => hi (neg_eq_zero.mp (ZMod.injective_stdAddChar he))

def ft (f : V p n → ℂ) (u : V p n) := 𝔼 x, f x * χ u x
def deriv (f : V p n → ℂ) (h x : V p n) := f (x+h) * conj (f x)
def bias (f : V p n → ℂ) (h u : V p n) := ‖ft (deriv f h) u‖^2
def cube (f : V p n → ℂ) : ℝ := 𝔼 h, 𝔼 k, ‖𝔼 x, deriv (deriv f h) k x‖^2

theorem ft_sq (f : V p n → ℂ) (u : V p n) :
    ((‖ft f u‖^2:ℝ):ℂ) = 𝔼 h, (𝔼 x, deriv f h x) * χ u h := by
  rw [cast_norm_sq,ft,conj_avg,Finset.mul_expect]
  simp_rw [Finset.expect_mul]
  conv_rhs => rw [Finset.expect_comm]
  apply avg_eq
  intro x
  rw [← avg_shift (fun y => f y * χ u y * conj (f x * χ u x)) x]
  apply avg_eq
  intro h
  rw [chi_add',map_mul,deriv,add_comm h x]
  have he := cast_norm_sq (χ u x)
  rw [chi_norm] at he
  norm_num at he
  calc _ = (f (x+h)*conj (f x)*χ u h) * (χ u x * conj (χ u x)) := by ring
       _ = _ := by rw [← he,mul_one]

end
end PFRLogM.Inverse
