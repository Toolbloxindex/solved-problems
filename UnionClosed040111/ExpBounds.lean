module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import UnionClosed040111.Kernel

@[expose] public section

namespace UnionClosed040111.Cert
open Finset
set_option Elab.async false
set_option maxHeartbeats 180000

lemma exp_remainder {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) {n : ℕ} (hn : 3 ≤ n) :
    Real.exp x ≤ (∑ i ∈ range n, x^i / i.factorial) + 2*(x^n / n.factorial) := by
  have ha : ‖(x : ℂ)‖ / ↑n.succ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ]
    linarith
  have h := Complex.exp_bound' ha
  have hr : |Real.exp x - ∑ i ∈ range n, x^i / i.factorial| ≤
      |x|^n / (n.factorial:ℝ) * 2 := by
    convert h using 1 <;> norm_cast
  rw [abs_of_nonneg hx] at hr
  linarith [(abs_le.mp hr).2]

lemma ceil_mul (u d : ℕ) (hd : 0 < d) :
    (↑u : ℝ) ≤ ↑((u+d-1)/d)*(d:ℝ) := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((u+d-1)/d))
  rw [Nat.succ_mul] at h
  exact_mod_cast (show u ≤ (u+d-1)/d*d by omega)

lemma exp_step (a b i t : ℕ) (hb : 0 < b)
    (ht : (S:ℝ)*((a/(b:ℝ))^i/i.factorial) ≤ t) :
    (S:ℝ)*((a/(b:ℝ))^(i+1)/(i+1).factorial) ≤
      ↑((t*a+(i+1)*b-1)/((i+1)*b)) := by
  let d := (i+1)*b
  have hd : 0 < d := by unfold d; positivity
  have h := ceil_mul (t*a) d hd
  rw [Nat.cast_mul] at h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
  refine le_trans ?_ h
  calc
    _ = (S:ℝ)*((a/(b:ℝ))^i/i.factorial)*a := by
      unfold d
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

lemma exp_budget (a b : ℕ) (hb : 0 < b) (ha : a ≤ 2*b)
    (n i t : ℕ) (hi : n+i = 31) (ht : (S:ℝ)*((a/(b:ℝ))^i/i.factorial) ≤ t) :
    (S:ℝ)*Real.exp (a/(b:ℝ)) ≤
      S*(∑ j ∈ range i, (a/(b:ℝ))^j/j.factorial) + expTail a b n t := by
  induction n generalizing i t with
  | zero =>
    have hx : (a:ℝ)/b ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast ha)
    have h := exp_remainder (by positivity) hx (show 3 ≤ i by omega)
    rw [expTail, Nat.cast_mul, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) S)]
  | succ n ih =>
    have h := ih (i+1) _ (by omega) (exp_step a b i t hb ht)
    rw [sum_range_succ, mul_add] at h
    simp only [expTail,Nat.mul_eq,Nat.sub_eq,Nat.add_eq]
    rw [show 31-n = i+1 by omega, Nat.cast_add,← add_assoc]
    exact h.trans (add_le_add (add_le_add le_rfl ht) le_rfl)

private lemma exp_start {a b : ℕ} (hb : 0 < b) (ha : a ≤ 2*b) (n : ℕ) (hn : n=31) :
    (S:ℝ)*Real.exp (a/(b:ℝ)) ≤ expTail a b n S := by
  have h := exp_budget a b hb ha n 0 S hn (by simp)
  rw [sum_range_zero, mul_zero, zero_add] at h
  exact h

theorem exp_hi {a b : ℕ} (hb : 0 < b) (ha : a ≤ 2*b) :
    (S:ℝ)*Real.exp (a/(b:ℝ)) ≤ expHi a b := by
  unfold expHi
  exact exp_start hb ha 31 rfl

end UnionClosed040111.Cert
