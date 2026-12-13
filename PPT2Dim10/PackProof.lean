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

lemma shiftInt_eq (w : ℕ) (x : ℤ) : shiftInt w x = x * (↑(2 ^ w : ℕ) : ℤ) := by
  cases x with
  | ofNat n =>
    change ((n <<< w : ℕ) : ℤ) = (n : ℤ) * ((2 ^ w : ℕ) : ℤ)
    rw [Nat.shiftLeft_eq, Nat.cast_mul]
  | negSucc n =>
    change Int.negOfNat ((n + 1) <<< w) = -((n + 1 : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ)
    rw [Int.negOfNat_eq, Nat.shiftLeft_eq, Int.ofNat_eq_natCast, Nat.cast_mul, neg_mul]

lemma codeAux_eq (w : ℕ) (f : ℕ → ℤ) (n : ℕ) (acc : ℤ) :
    codeAux w f n acc =
      acc * (↑((2 ^ w : ℕ) ^ n) : ℤ) + ∑ j ∈ range n, f j * (↑((2 ^ w : ℕ) ^ j) : ℤ) := by
  induction n generalizing acc with
  | zero => simp [codeAux]
  | succ n ih =>
    rw [codeAux, ih, shiftInt_eq, sum_range_succ]
    simp only [Nat.pow_succ, Nat.cast_mul]
    ring

lemma code55_eq (w : ℕ) (f : ℕ → ℤ) :
    code55 w f = ∑ j ∈ range 55, f j * (↑((2 ^ w : ℕ) ^ j) : ℤ) := by
  simpa [code55] using codeAux_eq w f 55 0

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

lemma half_eq (w : ℕ) : half w = (↑(2 ^ (w - 1) : ℕ) : ℤ) := by
  simp [half, Nat.shiftLeft_eq]

lemma extract_int55 {w j s : ℕ} {f : ℕ → ℤ} (hw : 0 < w)
    (hs : code55 w f + bias55 w = (s : ℤ)) (hb : ∀ i < 55, |f i| < half w)
    (hj : j < 55) : pack w s j = f j := by
  let d (i : ℕ) := (f i + half w).toNat
  have he : (↑(2^w : ℕ) : ℤ) = half w + half w := by
    rw [half_eq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    simp [pow_succ, mul_two]
  have hd (i : ℕ) (hi : i < 55) : (d i : ℤ) = f i + half w := by
    have := (abs_lt.mp (hb i hi)).1
    exact Int.toNat_of_nonneg (by omega)
  have bd (i : ℕ) (hi : i < 55) : d i < 2^w := by
    have := (abs_lt.mp (hb i hi)).2
    have := hd i hi
    omega
  have e : s = ∑ i ∈ range 55, d i * (2^w)^i := by
    apply Nat.cast_injective (R := ℤ)
    rw [← hs, bias55, code55_eq, code55_eq, ← sum_add_distrib, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_mul, hd i (mem_range.mp hi), add_mul]
  unfold pack
  rw [Nat.shiftRight_eq_div_pow, pow_mul, e, extract (by positivity) d bd hj, hd j hj, half_eq,
    add_sub_cancel_right]

def prodT (n : ℕ) (x y : Tab) : Tab :=
  fun i j => total n (fun k => x i k * y k j)

def SymRow (x : Tab) : Prop := ∀ i < 100, ∀ j < 100, x i j = x (symRep (symIdx i)) j
def SymCol (x : Tab) : Prop := ∀ i < 100, ∀ j < 100, x i j = x i (symRep (symIdx j))

private lemma symIdx_lt_all : ∀ r : Fin 100, symIdx r.val < 55 := by decide
private lemma symRep_lt_all : ∀ t : Fin 55, symRep t.val < 100 := by decide
private lemma symIdx_symRep_all : ∀ t : Fin 55, symIdx (symRep t.val) = t.val := by decide
private lemma symWt_nonneg_all : ∀ t : Fin 55, 0 ≤ symWt t.val := by decide
private lemma symWt_card_all :
    ∀ t : Fin 55, ((range 100).filter fun r => symIdx r = t.val).card = (symWt t.val).toNat := by
  decide
private lemma symWt_sum_eq : ∑ t ∈ range 55, symWt t = 100 := by decide

lemma symIdx_lt {r : ℕ} (hr : r < 100) : symIdx r < 55 := symIdx_lt_all ⟨r, hr⟩
lemma symRep_lt {t : ℕ} (ht : t < 55) : symRep t < 100 := symRep_lt_all ⟨t, ht⟩
lemma symIdx_symRep {t : ℕ} (ht : t < 55) : symIdx (symRep t) = t := symIdx_symRep_all ⟨t, ht⟩
lemma symWt_nonneg {t : ℕ} (ht : t < 55) : 0 ≤ symWt t := symWt_nonneg_all ⟨t, ht⟩

lemma sum_sym100 (g : ℕ → ℤ) (hg : ∀ r < 100, g r = g (symRep (symIdx r))) :
    ∑ r ∈ range 100, g r = ∑ t ∈ range 55, symWt t * g (symRep t) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := symIdx) (t := range 55)
    (fun r hr => mem_range.mpr (symIdx_lt (mem_range.mp hr)))]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.mp ht
  have hconst : ∀ r ∈ (range 100).filter (fun r => symIdx r = t), g r = g (symRep t) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
    rw [hg r (mem_range.mp hr1), hr2]
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul,
    symWt_card_all ⟨t, ht'⟩, Int.toNat_of_nonneg (symWt_nonneg ht')]

lemma decode55_symRow (w : ℕ) (z : ℕ → ℕ) : SymRow (decode55 w z) := by
  intro i hi j _
  simp [decode55, symIdx_symRep (symIdx_lt hi)]

lemma decode55_symCol (w : ℕ) (z : ℕ → ℕ) : SymCol (decode55 w z) := by
  intro i _ j hj
  simp [decode55, symIdx_symRep (symIdx_lt hj)]

lemma product_ok_sym {w e d : ℕ} {x y : Tab} {yc : ℕ → ℤ} {z : ℕ → ℕ}
    (hw : 0 < w) (hs : 100 * 2^e * 2^d < 2^(w-1))
    (hxr : SymRow x) (hxc : SymCol x) (hyr : SymRow y) (hyc : SymCol y)
    (hr : every 55 (rowTest55 w d (fun t j => y (symRep t) j) yc) = true)
    (hm : every 55 (multTestSym w e x yc z) = true)
    (i j : ℕ) (hi : i < 100) (hj : j < 100) :
    decode55 w z i j = prodT 100 x y i j := by
  simp only [rowTest55, multTestSym, every_iff, within, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hr hm
  have hti : symIdx i < 55 := symIdx_lt hi
  have htj : symIdx j < 55 := symIdx_lt hj
  have hprod : ∀ s < 55,
      prodT 100 x y (symRep (symIdx i)) (symRep s) =
        ∑ k ∈ range 55, symWt k * x (symRep (symIdx i)) (symRep k) * y (symRep k) (symRep s) := by
    intro s hs'
    rw [prodT, total_range, sum_sym100]
    · refine sum_congr rfl fun k _ => by ring
    · intro r hr'
      rw [hxc (symRep (symIdx i)) (symRep_lt hti) r hr',
        hyr r hr' (symRep s) (symRep_lt hs')]
  have hmain : pack w (z (symIdx i)) (symIdx j) =
      prodT 100 x y (symRep (symIdx i)) (symRep (symIdx j)) := by
    refine extract_int55 (f := fun s => prodT 100 x y (symRep (symIdx i)) (symRep s)) hw ?_ ?_ htj
    · rw [← (hm (symIdx i) hti).1]
      unfold productCodeSym
      refine congrArg (· + bias55 w) ?_
      rw [code55_eq, total_range]
      have h1 : ∑ s ∈ range 55, prodT 100 x y (symRep (symIdx i)) (symRep s) * (↑((2^w : ℕ)^s) : ℤ) =
          ∑ s ∈ range 55, (∑ k ∈ range 55, symWt k * x (symRep (symIdx i)) (symRep k) * y (symRep k) (symRep s)) *
            (↑((2^w : ℕ)^s) : ℤ) :=
        sum_congr rfl fun s hs' => by rw [hprod s (mem_range.mp hs')]
      rw [h1]
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← (hr k (mem_range.mp hk)).1, code55_eq, mul_sum]
      refine sum_congr rfl fun s _ => by ring
    · intro l hl
      have hn : (100 : ℤ) * 2^e * 2^d < half w := by rw [half_eq]; exact_mod_cast hs
      apply lt_of_le_of_lt _ hn
      rw [hprod l hl]
      refine le_trans (abs_sum_le_sum_abs ..) ?_
      calc
        _ ≤ ∑ k ∈ range 55, symWt k * ((2:ℤ)^e * 2^d) := by
          refine sum_le_sum fun k hk => ?_
          have hk' := mem_range.mp hk
          have h1 := (hm (symIdx i) hti).2 k hk'
          have h2 := (hr k hk').2 l hl
          have hw0 : 0 ≤ symWt k := symWt_nonneg hk'
          rw [mul_assoc, abs_mul, abs_of_nonneg hw0, abs_mul,
            ← Int.natCast_natAbs, ← Int.natCast_natAbs]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul h1 h2) hw0
        _ = (∑ k ∈ range 55, symWt k) * ((2:ℤ)^e * 2^d) := (sum_mul ..).symm
        _ = _ := by rw [symWt_sum_eq, mul_assoc]
  change pack w (z (symIdx i)) (symIdx j) = prodT 100 x y i j
  rw [hmain, prodT, prodT, total_range, total_range]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [hxr i hi k hk', hyc k hk' j hj]

lemma product_ok55 {w m e d : ℕ} {x y : Tab} {yc : ℕ → ℤ} {z : ℕ → ℕ}
    (hw : 0 < w) (hs : m * 2^e * 2^d < 2^(w-1))
    (hxr : ∀ i < 100, ∀ k < m, x i k = x (symRep (symIdx i)) k)
    (hyc : ∀ k < m, ∀ j < 100, y k j = y k (symRep (symIdx j)))
    (hr : every m (rowTest55 w d y yc) = true)
    (hm : every 55 (multTest55 w m e x yc z) = true)
    (i j : ℕ) (hi : i < 100) (hj : j < 100) :
    decode55 w z i j = prodT m x y i j := by
  simp only [rowTest55, multTest55, every_iff, within, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hr hm
  have hti : symIdx i < 55 := symIdx_lt hi
  have htj : symIdx j < 55 := symIdx_lt hj
  have hmain : pack w (z (symIdx i)) (symIdx j) =
      prodT m x y (symRep (symIdx i)) (symRep (symIdx j)) := by
    refine extract_int55 (f := fun s => prodT m x y (symRep (symIdx i)) (symRep s)) hw ?_ ?_ htj
    · rw [← (hm (symIdx i) hti).1]
      unfold productCode55
      refine congrArg (· + bias55 w) ?_
      rw [code55_eq, total_range]
      simp only [prodT, total_range, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← (hr k (mem_range.mp hk)).1, code55_eq, mul_sum]
      simp only [mul_assoc]
    · intro l hl
      have hn : (m : ℤ) * 2^e * 2^d < half w := by rw [half_eq]; exact_mod_cast hs
      apply lt_of_le_of_lt _ hn
      rw [prodT, total_range]
      refine le_trans (abs_sum_le_sum_abs ..) ?_
      calc
        _ ≤ ∑ _k ∈ range m, (2:ℤ)^e * 2^d := by
          refine sum_le_sum fun k hk => ?_
          have h1 := (hm (symIdx i) hti).2 k (mem_range.mp hk)
          have h2 := (hr k (mem_range.mp hk)).2 l hl
          rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
          exact_mod_cast Nat.mul_le_mul h1 h2
        _ = _ := by simp [mul_assoc]
  change pack w (z (symIdx i)) (symIdx j) = prodT m x y i j
  rw [hmain, prodT, prodT, total_range, total_range]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [hxr i hi k hk', hyc k hk' j hj]

lemma pack_split {n k : ℕ} {f : ℕ → Bool} (h : every n f = true)
    (t : every k (fun i => f (n+i)) = true) : every (n+k) f = true := by
  rw [every_iff] at *
  intro i hi
  by_cases e : i < n
  · exact h i e
  · simpa [Nat.add_sub_of_le (Nat.le_of_not_gt e)] using t (i-n) (by omega)

end QCh
