module

public import PPT2Dim10.Base
public import PPT2Dim10.Pack

@[expose] public section

namespace QCh
open Finset

lemma total_range (n : ℕ) (f : ℕ → ℤ) :
    total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ, add_comm]

lemma extract {n j b : ℕ} (hb : 0 < b) (f : ℕ → ℕ) (h : ∀ i < n, f i < b)
    (hj : j < n) :
    (∑ i ∈ range n, f i * b^i) / b^j % b = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ, pow_zero, mul_one, ← mul_assoc, ← sum_mul]
    have h0 := h 0 (by omega)
    rw [add_comm]
    cases j with
    | zero => simp [Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hb,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun i => f (i+1)) (fun i hi => h _ (by omega)) (by omega)

lemma extract_int {w j s : ℕ} {f : ℕ → ℤ} (hw : 0 < w)
    (hs : code w f + bias w = (s : ℤ)) (hb : ∀ i < 100, |f i| < half w)
    (hj : j < 100) : pack w s j = f j := by
  let d (i : ℕ) := (f i + half w).toNat
  have he : (↑(2^w : ℕ) : ℤ) = half w + half w := by
    unfold half
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    simp [pow_succ, mul_two]
  have hd (i : ℕ) (hi : i < 100) : (d i : ℤ) = f i + half w := by
    have := (abs_lt.mp (hb i hi)).1
    exact Int.toNat_of_nonneg (by omega)
  have bd (i : ℕ) (hi : i < 100) : d i < 2^w := by
    have := (abs_lt.mp (hb i hi)).2
    have := hd i hi
    omega
  have e : s = ∑ i ∈ range 100, d i * (2^w)^i := by
    apply Nat.cast_injective (R := ℤ)
    rw [← hs]
    unfold bias code
    rw [total_range, total_range, ← sum_add_distrib, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_mul, hd i (mem_range.mp hi), add_mul]
  unfold pack
  rw [Nat.shiftRight_eq_div_pow, pow_mul, e, extract (by positivity) d bd hj, hd j hj, half, add_sub_cancel_right]

def prodT (n : ℕ) (x y : Tab) : Tab :=
  fun i j => total n (fun k => x i k * y k j)

lemma product_ok {w m e d : ℕ} {x y : Tab} {yc : ℕ → ℤ} {z : ℕ → ℕ}
    (hw : 0 < w) (hs : m * 2^e * 2^d < 2^(w-1))
    (hr : every m (rowTest w d y yc) = true)
    (hm : every 100 (multTest w m e x yc z) = true)
    (i j : ℕ) (hi : i < 100) (hj : j < 100) :
    decode w z i j = prodT m x y i j := by
  simp only [rowTest, multTest, every_iff, within, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hr hm
  refine extract_int hw ?_ ?_ hj
  · rw [← (hm i hi).1]
    unfold productCode
    congr 1
    simp only [code, prodT, total_range, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← (hr k (mem_range.mp hk)).1, code, total_range, mul_sum]
    simp only [mul_assoc]
  · intro l hl
    have hn : (m : ℤ) * 2^e * 2^d < half w := by unfold half; exact_mod_cast hs
    apply lt_of_le_of_lt _ hn
    rw [prodT, total_range]
    refine le_trans (abs_sum_le_sum_abs ..) ?_
    calc
      _ ≤ ∑ _k ∈ range m, (2:ℤ)^e * 2^d := by
        refine sum_le_sum fun k hk => ?_
        have h1 := (hm i hi).2 k (mem_range.mp hk)
        have h2 := (hr k (mem_range.mp hk)).2 l hl
        rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
        exact_mod_cast Nat.mul_le_mul h1 h2
      _ = _ := by simp [mul_assoc]

lemma pack_split {n k : ℕ} {f : ℕ → Bool} (h : every n f = true)
    (t : every k (fun i => f (n+i)) = true) : every (n+k) f = true := by
  rw [every_iff] at *
  intro i hi
  by_cases e : i < n
  · exact h i e
  · simpa [Nat.add_sub_of_le (Nat.le_of_not_gt e)] using t (i-n) (by omega)

end QCh
