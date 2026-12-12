module

public import ErdosSzekeresFourthRoot.Parameters

/-! Estimates for individual stages. -/

@[expose] public section
noncomputable section
namespace ES
open Real

variable {χ l e E e₀ d h H a B ε A : ℕ} {v z : ℝ}

namespace Round
variable (R : Round χ l e₀ e E d h H a B v)
include R

theorem low_conditions (hε : 1920*l^2*ε ≤ E) (he : (E:ℝ) ≤ cutoff v) :
    E ≤ χ ∧ cutoff v ≤ B ∧ 13*B*d ≤ 6*χ*a ∧
    32*exceptional v l ≤ B ∧ 10*(E+ε) ≤ B := by
  unfold cutoff at *
  have hE := R.Epos
  have hE' : (0:ℝ) < E := by positivity
  have hl := R.toBase.lpos
  have h1 := R.mesh_bounds.2.1
  have h2 := R.fourth
  have h3 : 1 ≤ (a:ℝ) := by exact_mod_cast R.fine_bounds.1
  have h4 : 100*v^2 ≤ B := by
    apply le_of_mul_le_mul_right _ hE'
    have h5 : (χ:ℝ) ≤ (χ:ℝ)*a := le_mul_of_one_le_right (by positivity) h3
    linarith [mul_le_mul_of_nonneg_left he (sq_nonneg v)]
  have h5 : 100*E ≤ χ := by
    have hu : 100*(E:ℝ) ≤ v^2 := by linarith
    have hp : (1:ℝ) ≤ E := by exact_mod_cast hE
    have hh : 100*(E:ℝ) ≤ χ := by nlinarith
    exact_mod_cast hh
  have h6 : 10000*(l:ℝ)^3 ≤ E := by
    exact_mod_cast (show 10000*l^3 ≤ E from
      (Nat.mul_le_mul_right _ (show 10000 ≤ 32768 by decide)).trans (R.pad.trans R.bounds.1))
  have h7 : 20*E ≤ B := by
    exact_mod_cast (show 20*(E:ℝ) ≤ B by linarith)
  have h8 : ε ≤ E := (Nat.le_mul_of_pos_left _ (by positivity)).trans hε
  refine ⟨by omega,by linarith,?_,by unfold exceptional;linarith,by omega⟩
  have hd := R.bounds.2.2.2.1
  have hh := Nat.mul_le_mul_left B hd
  have := R.mesh_bounds.2.2
  have := Nat.le_mul_of_pos_right χ R.fine_bounds.1
  linarith

theorem stage (hε : 1920*l^2*ε ≤ E) :
    Stage χ l E ε d h H B a (cutoff v) (exceptional v l) := by
  obtain ⟨_,_,_,_,hE,hw,hc⟩ := R.bounds
  have := R.node
  have := R.diff
  have := R.next
  refine ⟨R.large,hw,hE,hc.trans R.size,by omega,R.fine_bounds.1,R.fine_bounds.2.1,
    R.mesh_bounds.1,?_,R.low_conditions hε⟩
  exact_mod_cast (show 160*l^2*ε ≤ h by linarith)

theorem nodes_lb : (E:ℝ) ≤ 12*h ∧ (0:ℝ) < h := by
  have h1 := R.bounds.2.2.2.2.1
  have := R.Epos
  exact ⟨by exact_mod_cast h1,by exact_mod_cast (show 0 < h by omega)⟩

theorem cumul (hA : (A:ℝ) ≤ 339*(scale e₀ e)^3) :
    (↑(A+a : ℕ):ℝ) ≤ 339*(scale e₀ E)^3 := by
  have hs : 0 < scale e₀ e := zero_lt_one.trans_le (R.toBase.scaled R.lower).1
  have ht : 0 < scale e₀ E := zero_lt_one.trans_le R.base_scale.1
  have hh := R.ratios.2.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
  rw [Nat.cast_add]
  linarith [R.fine_bounds.2.2.1]

theorem uniform_part (hε : 1920*l^2*ε ≤ E) :
    3200*(((χ+E:ℕ):ℝ)*ε)/(h:ℝ)^3 ≤ 22*(χ:ℝ)/(E:ℝ)^2 := by
  have he := R.Epos
  have hχ := R.toBase.chi
  obtain ⟨h1,h2⟩ := R.nodes_lb
  have h3 : (20:ℝ) ≤ l := by exact_mod_cast R.large
  have h4 : 160*(l:ℝ)^2*ε ≤ h := (R.stage hε).uniform
  have h5 : 64000*(ε:ℝ) ≤ h := by
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith : (64000:ℝ) ≤ 160*(l:ℝ)^2)
      (Nat.cast_nonneg ε)) h4
  have h6 : 3*(E:ℝ) ≤ 4*χ := by exact_mod_cast R.bounds.2.2.1
  rw [Nat.cast_add,div_le_div_iff₀ (by positivity) (by positivity)]
  have h7 := mul_le_mul (show (χ:ℝ)+E ≤ 3*χ by linarith) h5 (by positivity) (by positivity)
  have h8 := pow_le_pow_left₀ (Nat.cast_nonneg E (α := ℝ)) h1 2
  have h9 := mul_le_mul h7 h8 (by positivity) (by positivity)
  linarith [show 0 ≤ (χ:ℝ)*h^3 by positivity]

theorem uniform_bound (hε : 1920*l^2*ε ≤ E) :
    costU χ l E ε h ≤ 600*(l:ℝ)^2 + (v^2/4) / scale e₀ E ^ 4 := by
  obtain ⟨hz,he⟩ := R.base_scale
  have hp := R.Epos
  have hv := R.positive
  have h0 : 0 < scale e₀ E := zero_lt_one.trans_le hz
  apply add_le_add le_rfl
  apply (R.uniform_part hε).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),← he,← R.fourth]
  have h1 := pow_le_pow_left₀ (by positivity) R.first 2
  linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ v^2*scale e₀ E^4 by positivity),
    show 0 ≤ v^4*scale e₀ E^4 by positivity]

theorem regular_bound (hε : 1920*l^2*ε ≤ E) (hA : (A:ℝ) ≤ 339*(scale e₀ E)^3) :
    costR χ l E A ε h (cutoff v) ≤ 1200*(l:ℝ)^2 + (90*v) / scale e₀ E ^ 3 := by
  obtain ⟨hz,he⟩ := R.base_scale
  obtain ⟨hwidth,hh⟩ := R.nodes_lb
  have hp := R.Epos
  have hv := R.positive
  have h0 : 0 < scale e₀ E := zero_lt_one.trans_le hz
  unfold costR stageFee regularR
  split
  · apply add_le_add (by nlinarith [sq_nonneg (l:ℝ)])
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := pow_le_pow_left₀ (by positivity) R.first 3
    have h2 := pow_le_pow_left₀ (by positivity) hwidth 3
    have h3 := mul_le_mul_of_nonneg_right hA
      (show 0 ≤ (χ:ℝ)*scale e₀ E^3 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ scale e₀ E^6*v by positivity)
    have h5 := mul_le_mul_of_nonneg_left h2 hv.le
    rw [← he,mul_pow,← pow_mul] at h5
    rw [← R.fourth] at h3 ⊢
    norm_num at h5
    linarith only [h3,h4,h5,show 0 ≤ v*(h:ℝ)^3 by positivity]
  rename_i h
  have he' : v^2/100 ≤ E := (lt_of_not_ge h).le
  have h1 := pow_le_pow_left₀ (by positivity) he' 2
  have ht : 22*(χ:ℝ)/E^2 ≤ 220000 := by
    rw [div_le_iff₀ (by positivity),← R.fourth]
    linarith
  have hl : (20:ℝ) ≤ l := by exact_mod_cast R.large
  apply le_add_of_le_of_nonneg _ (by positivity)
  nlinarith [(R.uniform_part hε).trans ht]

end Round
end ES
