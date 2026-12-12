module

public import ErdosSzekeresFourthRoot.Charges

/-! The bit cost of rank classes, halving, and insertion masks. -/

@[expose] public section
noncomputable section
namespace ES
open Real

variable {χ l m e E e₀ d h H a B : ℕ} {v : ℝ}

def recordBits (l m d H B a : ℕ) :=
  3*l + 8 + 3*(m/B) + 2*(d/a) + (1+2*l)*(d/H)

theorem step_bound (hl : 20 ≤ l) (hm : m+1 ≤ 2^l) (hd : d ≤ m) :
    stepMult m d H B a ≤ (2:ℝ)^recordBits l m d H B a := by
  have ht : 3 ≤ 2^l :=
    (show 3 ≤ 2^20 by decide).trans (Nat.pow_le_pow_right (by decide) hl)
  have he : d+1 ≤ 2^l := by omega
  have hr : rankCost m d H B a ≤ 2^(l*(d/H)+(m/B+4+d/H+d/a)) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
  have hf : (Mask.family m d H B a).card ≤
      2^(l+(l*(d/H)+(2*(m/B+2)+d/a))) := by
    refine (Mask.family_card _ _ _ _ _).trans ?_
    rw [pow_add (2:ℕ) l,pow_add (2:ℕ) (l*(d/H)),pow_mul]
    exact Nat.mul_le_mul he (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _))
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht he) hr) hf
  rw [← pow_add,← pow_add,← pow_add] at h
  have hx : 3*(d+1)*rankCost m d H B a*(Mask.family m d H B a).card ≤
      2^recordBits l m d H B a := by
    apply h.trans
    exact Nat.pow_le_pow_right (by decide) (by unfold recordBits; apply le_of_eq; ring)
  unfold stepMult penalty
  exact_mod_cast hx

theorem step_nn (m d H B a : ℕ) : 0 ≤ stepMult m d H B a :=
  mul_nonneg (penalty_nn _ _ _ _ _) (Nat.cast_nonneg _)

namespace Round
variable (R : Round χ l e₀ e E d h H a B v)
include R

theorem small_code :
    3*((χ+E:ℕ):ℝ)/B + 2*(d:ℝ)/a ≤ 8*(E:ℝ)/a := by
  have hb := R.mesh_bounds.1
  have ha := R.fine_bounds.1
  have h1 := R.mesh_bounds.2.1
  have h2 : 3*(E:ℝ) ≤ 4*χ := by exact_mod_cast R.bounds.2.2.1
  have h3 : 3*(d:ℝ) ≤ E := by exact_mod_cast R.bounds.2.2.2.1
  rw [Nat.cast_add]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg a (α := ℝ)),
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg B (α := ℝ)), show 0 ≤ (B:ℝ)*E by positivity]

theorem mesh_cost :
    8*(E:ℝ)/a ≤ 8*(e₀:ℝ)/112 / scale e₀ E + 8*(E:ℝ)/H := by
  rcases R.fine_bounds.2.2.2 with he|he
  · rw [he]
    apply le_add_of_nonneg_left
    unfold scale
    positivity
  obtain ⟨hz,heq⟩ := R.base_scale
  have h0 := zero_lt_one.trans_le hz
  have ha := R.fine_bounds.1
  apply le_add_of_le_of_nonneg _ (by positivity)
  field_simp
  have hn := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg e₀ (α := ℝ))
  rw [← heq]
  linarith

theorem coarse_cost :
    3*(l:ℝ)+8 + 8*E/H + (1+2*(l:ℝ))*(d/H:ℝ) ≤ 45000*(l:ℝ)^3 := by
  have hh := R.coarse_bounds.1
  have hl : (20:ℝ) ≤ l := by exact_mod_cast R.large
  have he : (E:ℝ) ≤ H*(36864*(l:ℝ)^2) := by
    exact_mod_cast (show E ≤ H*(36864*l^2) by
      linarith [R.coarse_bounds.2.2,R.bounds.2.2.2.2.1])
  have hd : 3*(d:ℝ) ≤ E := by exact_mod_cast R.bounds.2.2.2.1
  have he' : (E:ℝ)/H ≤ 36864*(l:ℝ)^2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hd' : (d:ℝ)/H ≤ 12288*(l:ℝ)^2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 1+2*(l:ℝ))
  have h2 := mul_le_mul_of_nonneg_right hl (sq_nonneg (l:ℝ))
  have h3 := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg l (α := ℝ))
  rw [mul_div_assoc]
  linarith

theorem bits :
    (recordBits l (χ+E) d H B a : ℝ) ≤ 45000*(l:ℝ)^3 + 8*(e₀:ℝ)/112 / scale e₀ E := by
  have h1 : (((χ+E)/B:ℕ):ℝ) ≤ ((χ+E:ℕ):ℝ)/B := Nat.cast_div_le
  have h2 : ((d/a:ℕ):ℝ) ≤ (d:ℝ)/a := Nat.cast_div_le
  have h3 := mul_le_mul_of_nonneg_left (Nat.cast_div_le (m := d) (n := H) (α := ℝ))
    (by positivity : (0:ℝ) ≤ 1+2*l)
  have h4 := R.small_code
  rw [mul_div_assoc,mul_div_assoc (2:ℝ)] at h4
  unfold recordBits
  push_cast
  push_cast at h1 h4
  linarith only [h1,h2,h3,h4,R.mesh_cost,R.coarse_cost]

theorem mult :
    stepMult (χ+E) d H B a ≤ (2:ℝ)^(45000*(l:ℝ)^3 + 8*(e₀:ℝ)/112 / scale e₀ E) := by
  have h1 := R.bounds.2.2.2.2.2.2.trans R.size
  have := R.diff
  refine (step_bound R.large h1 (by omega)).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) R.bits

end Round
end ES
