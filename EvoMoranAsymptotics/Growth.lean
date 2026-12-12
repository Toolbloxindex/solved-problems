module

public import EvoMoranAsymptotics.Sequence

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real Filter
namespace Construction

lemma start_bound (h : ℕ) : start h ≤ (h+2)^(30 * (h+2)^2) := by
  let d := h+2
  have two : 2 ≤ d := by omega
  have dp : 0 < d := by omega
  have p (a b : ℕ) (e : a ≤ b) := Nat.pow_le_pow_right dp e
  have c : C h ≤ d^7 := by
    have a : 24 ≤ d^5 := le_trans (by decide : 24 ≤ 2^5) (Nat.pow_le_pow_left two 5)
    exact (Nat.mul_le_mul a (Nat.pow_le_pow_left (by omega : h+1 ≤ d) 2)).trans
      (by rw [← pow_add])
  have k : K h ≤ d^(8*d) := by
    calc
      _ ≤ d * (d^7)^(h+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c _)
      _ = d^(1 + 7*(h+1)) := by rw [pow_add d,pow_one,pow_mul]
      _ ≤ _ := p _ _ (by omega)
  have f : 2 * (h+1) ≤ d^2 := by rw [sq]; exact Nat.mul_le_mul two (by omega)
  have e : cost h ≤ d^(20*d) := by
    have aux := Nat.mul_le_mul_left d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul two (Nat.mul_le_mul k (Nat.pow_le_pow_left two d)))
      (Nat.pow_le_pow_left c h)) (Nat.pow_le_pow_left f (h+1)))
    apply aux.trans
    have b : d * (d * (d^(8*d) * d^d) * (d^7)^h * (d^2)^(h+1)) =
        d^(1 + (1 + (8*d + d) + 7*h + 2*(h+1))) := by
      simp only [pow_add,pow_mul,pow_one,mul_assoc]
    rw [b]
    exact p _ _ (by omega)
  have t : threshold h ≤ d^(21*d) := by
    have a : h+1 ≤ d^(20*d) := le_trans (by omega : h+1 ≤ d)
      (Nat.le_self_pow (by omega) _)
    apply (Nat.add_le_add a e).trans
    rw [← two_mul]
    apply (Nat.mul_le_mul_right _ two).trans
    rw [← pow_succ']
    exact p _ _ (by omega)
  apply (Nat.mul_le_mul k (Nat.pow_le_pow_left t (h+2))).trans
  rw [← pow_mul,← pow_add]
  apply p
  change 8*d+21*d*d ≤ 30*d^2
  nlinarith

lemma next_level {i : ℕ} (e : (available n).Nonempty) (hi : i = (available n).max' e) :
    n < start (i+1) := by
  by_contra! h
  have hi' : i+1 ≤ n := by
    apply le_trans _ h
    apply le_trans _ (Nat.le_mul_of_pos_left _ (kpos _))
    apply le_trans _ (Nat.le_self_pow (by omega) _)
    unfold threshold
    omega
  have mem : i+1 ∈ available n := mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,h⟩
  have := le_max' _ _ mem
  omega

lemma height_log {i : ℕ} (e : (available n).Nonempty) (hi : i = (available n).max' e)
    (hn : 2 ≤ n) : log n ≤ 30 * ((i:ℝ)+3)^2 * log ((i:ℝ)+3) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have z := (next_level e hi).le.trans (start_bound _)
  have a := log_le_log np (Nat.cast_le (α := ℝ) |>.mpr z)
  push_cast at a
  rw [log_pow] at a
  norm_num at a
  convert a using 1
  ring_nf

end Construction

end EvoMoranAsymptotics
