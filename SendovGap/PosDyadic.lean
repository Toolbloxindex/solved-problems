module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positive Dyadic Outward-Rounded Arithmetic and Exact Exponential Bounds (Lemma 2.7)

This module implements zero-GCD positive dyadic floating-point arithmetic (`PosDyadic`),
representing `(m : ℝ) * (2 : ℝ) ^ e` with bounded mantissa `m : ℕ` and arbitrary binary
exponent `e : ℤ`, together with verified outward-downward (`Lo`) and outward-upward (`Hi`)
operations and exact rational Taylor bounds for `Real.exp` (Lemma 2.7 of the manuscript).

All computations execute via pure kernel reduction (`decide`, zero `Nat.gcd`).
-/

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open scoped BigOperators
open Finset

namespace SendovGap

/-! ## Section 1: Positive Dyadic Arithmetic (`PosDyadic`) -/

/-- Positive dyadic rational representing `(m : ℝ) * (2 : ℝ) ^ e`. -/
structure PosDyadic where
  m : ℕ
  e : ℤ
deriving DecidableEq, Repr

namespace PosDyadic

/-- Real value of a `PosDyadic` number. -/
noncomputable def val (x : PosDyadic) : ℝ :=
  (x.m : ℝ) * (2 : ℝ) ^ x.e

theorem val_nonneg (x : PosDyadic) : 0 ≤ x.val :=
  mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _)

/-- Exact representation of `1`. -/
def one : PosDyadic := ⟨1, 0⟩

@[simp]
theorem val_one : one.val = 1 := by simp [one, val]

/-- Exact representation of a natural number `n`. -/
def ofNat (n : ℕ) : PosDyadic := ⟨n, 0⟩

@[simp]
theorem val_ofNat (n : ℕ) : (ofNat n).val = (n : ℝ) := by simp [ofNat, val]

/-- Pure kernel bit-length for `n < 2^128` using only exponents `≤ 64`. -/
def bitLogSmall (n : ℕ) : ℕ :=
  let (n, acc) := if 2 ^ 64 ≤ n then (n / 2 ^ 64, 64) else (n, 0)
  let (n, acc) := if 2 ^ 32 ≤ n then (n / 2 ^ 32, acc + 32) else (n, acc)
  let (n, acc) := if 2 ^ 16 ≤ n then (n / 2 ^ 16, acc + 16) else (n, acc)
  let (n, acc) := if 2 ^ 8 ≤ n then (n / 2 ^ 8, acc + 8) else (n, acc)
  let (n, acc) := if 2 ^ 4 ≤ n then (n / 2 ^ 4, acc + 4) else (n, acc)
  let (n, acc) := if 2 ^ 2 ≤ n then (n / 2 ^ 2, acc + 2) else (n, acc)
  if 2 ≤ n then acc + 1 else acc

/-- Pure kernel bit-length `bitLog n` (exact `⌊log₂ n⌋` for `n < 2^2048`), avoiding exponents
exceeding Lean's default exponentiation threshold `256` and requiring no `Nat.log2` or `termination_by`. -/
def bitLog (n : ℕ) : ℕ :=
  let p128 : ℕ := 2 ^ 128
  if n < p128 then bitLogSmall n
  else
    let p256 : ℕ := p128 * p128
    let p512 : ℕ := p256 * p256
    let p1024 : ℕ := p512 * p512
    let (n, acc) := if p1024 ≤ n then (n / p1024, 1024) else (n, 0)
    let (n, acc) := if p512 ≤ n then (n / p512, acc + 512) else (n, acc)
    let (n, acc) := if p256 ≤ n then (n / p256, acc + 256) else (n, acc)
    let (n, acc) := if p128 ≤ n then (n / p128, acc + 128) else (n, acc)
    acc + bitLogSmall n

/-- Outward-downward rounding keeping mantissa to roughly `B` bits. -/
def roundDown (B : ℕ) (x : PosDyadic) : PosDyadic :=
  let lg := bitLog x.m
  if lg ≤ B then x
  else
    let k := lg - B
    ⟨x.m / (2 ^ k), x.e + (k : ℤ)⟩

theorem roundDown_le (B : ℕ) (x : PosDyadic) : (roundDown B x).val ≤ x.val := by
  unfold roundDown
  dsimp only
  split_ifs with h
  · exact le_rfl
  · set k := bitLog x.m - B
    simp only [val]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      mul_comm ((2 : ℝ) ^ x.e) ((2 : ℝ) ^ k), ← mul_assoc]
    have hdiv : ((x.m / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ (x.m : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self x.m (2 ^ k)
    exact mul_le_mul_of_nonneg_right hdiv (zpow_nonneg (by norm_num) _)

/-- Outward-upward rounding keeping mantissa to roughly `B` bits. -/
def roundUp (B : ℕ) (x : PosDyadic) : PosDyadic :=
  let lg := bitLog x.m
  if lg ≤ B then x
  else
    let k := lg - B
    let p := 2 ^ k
    ⟨(x.m + p - 1) / p, x.e + (k : ℤ)⟩

private theorem nat_le_ceil_div_mul (a p : ℕ) (hp : 0 < p) : a ≤ ((a + p - 1) / p) * p := by
  have hdm := Nat.div_add_mod (a + p - 1) p
  have hmod : (a + p - 1) % p < p := Nat.mod_lt _ hp
  rw [mul_comm] at hdm
  omega

theorem le_roundUp (B : ℕ) (x : PosDyadic) : x.val ≤ (roundUp B x).val := by
  unfold roundUp
  dsimp only
  split_ifs with h
  · exact le_rfl
  · set k := bitLog x.m - B
    set p := 2 ^ k
    have hp : 0 < p := pow_pos (by decide) k
    simp only [val]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      mul_comm ((2 : ℝ) ^ x.e) ((2 : ℝ) ^ k), ← mul_assoc]
    have hdiv : (x.m : ℝ) ≤ (((x.m + p - 1) / p : ℕ) : ℝ) * (2 : ℝ) ^ k := by
      have hnat := nat_le_ceil_div_mul x.m p hp
      exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_right hdiv (zpow_nonneg (by norm_num) _)

/-- Lower-rounded multiplication. -/
def mulLo (B : ℕ) (x y : PosDyadic) : PosDyadic :=
  roundDown B ⟨x.m * y.m, x.e + y.e⟩

theorem mulLo_le (B : ℕ) (x y : PosDyadic) : (mulLo B x y).val ≤ x.val * y.val := by
  refine (roundDown_le B _).trans_eq ?_
  simp only [val, Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Upper-rounded multiplication. -/
def mulHi (B : ℕ) (x y : PosDyadic) : PosDyadic :=
  roundUp B ⟨x.m * y.m, x.e + y.e⟩

theorem le_mulHi (B : ℕ) (x y : PosDyadic) : x.val * y.val ≤ (mulHi B x y).val := by
  refine le_trans ?_ (le_roundUp B _)
  simp only [val, Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact le_of_eq (by ring)

/-- Linear fallback for lower-rounded exponentiation (structurally recursive on `n`). -/
def powLoLinear (B : ℕ) (x : PosDyadic) : ℕ → PosDyadic
  | 0 => one
  | n + 1 => mulLo B x (powLoLinear B x n)

theorem powLoLinear_le (B : ℕ) (x : PosDyadic) (n : ℕ) : (powLoLinear B x n).val ≤ x.val ^ n := by
  induction n with
  | zero => simp [powLoLinear]
  | succ m ih =>
    simp only [powLoLinear]
    calc (mulLo B x (powLoLinear B x m)).val
        ≤ x.val * (powLoLinear B x m).val := mulLo_le B _ _
      _ ≤ x.val * x.val ^ m := mul_le_mul_of_nonneg_left ih (val_nonneg x)
      _ = x.val ^ (m + 1) := by rw [pow_succ']

/-- Tail-recursive binary exponentiation with lower rounding, forcing constructor WHNF
at every squaring/multiply step to prevent call-by-name duplication in the Lean kernel. -/
def powLoAux (B : ℕ) : ℕ → PosDyadic → PosDyadic → ℕ → PosDyadic
  | 0, base, acc, n => mulLo B acc (powLoLinear B base n)
  | fuel + 1, base, acc, n =>
    if n = 0 then acc
    else
      match mulLo B base base with
      | ⟨bm, be⟩ =>
        if n % 2 = 0 then
          powLoAux B fuel ⟨bm, be⟩ acc (n / 2)
        else
          match mulLo B acc base with
          | ⟨am, ae⟩ => powLoAux B fuel ⟨bm, be⟩ ⟨am, ae⟩ (n / 2)

theorem powLoAux_le (B : ℕ) (fuel : ℕ) (base acc : PosDyadic) (n : ℕ) :
    (powLoAux B fuel base acc n).val ≤ acc.val * base.val ^ n := by
  induction fuel generalizing base acc n with
  | zero =>
    simp only [powLoAux]
    exact (mulLo_le B _ _).trans (mul_le_mul_of_nonneg_left (powLoLinear_le B base n) (val_nonneg acc))
  | succ f ih =>
    unfold powLoAux
    dsimp only
    split_ifs with h0 heven
    · simp [h0]
    · have hbase_sq : (mulLo B base base).val ≤ base.val ^ 2 := by
        simpa [sq] using mulLo_le B base base
      have h2 : 2 * (n / 2) = n := by omega
      have hih := ih (mulLo B base base) acc (n / 2)
      refine hih.trans ?_
      calc acc.val * (mulLo B base base).val ^ (n / 2)
          ≤ acc.val * (base.val ^ 2) ^ (n / 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (val_nonneg _) hbase_sq _) (val_nonneg acc)
        _ = acc.val * base.val ^ n := by rw [← pow_mul, h2]
    · have hbase_sq : (mulLo B base base).val ≤ base.val ^ 2 := by
        simpa [sq] using mulLo_le B base base
      have hacc_b : (mulLo B acc base).val ≤ acc.val * base.val := mulLo_le B acc base
      have h2 : 2 * (n / 2) + 1 = n := by omega
      have hih := ih (mulLo B base base) (mulLo B acc base) (n / 2)
      refine hih.trans ?_
      calc (mulLo B acc base).val * (mulLo B base base).val ^ (n / 2)
          ≤ (acc.val * base.val) * (base.val ^ 2) ^ (n / 2) :=
            mul_le_mul hacc_b (pow_le_pow_left₀ (val_nonneg _) hbase_sq _)
              (pow_nonneg (val_nonneg _) _) (mul_nonneg (val_nonneg acc) (val_nonneg base))
        _ = acc.val * (base.val * base.val ^ (2 * (n / 2))) := by rw [← pow_mul]; ring
        _ = acc.val * base.val ^ n := by rw [← pow_succ', h2]

/-- Binary exponentiation with lower rounding (pure kernel structural recursion). -/
def powLo (B : ℕ) (x : PosDyadic) (n : ℕ) : PosDyadic :=
  powLoAux B (bitLog n + 1) x one n

theorem powLo_le (B : ℕ) (x : PosDyadic) (n : ℕ) : (powLo B x n).val ≤ x.val ^ n := by
  simpa [powLo] using powLoAux_le B (bitLog n + 1) x one n

/-- Linear fallback for upper-rounded exponentiation (structurally recursive on `n`). -/
def powHiLinear (B : ℕ) (x : PosDyadic) : ℕ → PosDyadic
  | 0 => one
  | n + 1 => mulHi B x (powHiLinear B x n)

theorem le_powHiLinear (B : ℕ) (x : PosDyadic) (n : ℕ) : x.val ^ n ≤ (powHiLinear B x n).val := by
  induction n with
  | zero => simp [powHiLinear]
  | succ m ih =>
    simp only [powHiLinear]
    calc x.val ^ (m + 1)
        = x.val * x.val ^ m := by rw [pow_succ']
      _ ≤ x.val * (powHiLinear B x m).val := mul_le_mul_of_nonneg_left ih (val_nonneg x)
      _ ≤ (mulHi B x (powHiLinear B x m)).val := le_mulHi B _ _

/-- Tail-recursive binary exponentiation with upper rounding, forcing constructor WHNF
at every squaring/multiply step to prevent call-by-name duplication in the Lean kernel. -/
def powHiAux (B : ℕ) : ℕ → PosDyadic → PosDyadic → ℕ → PosDyadic
  | 0, base, acc, n => mulHi B acc (powHiLinear B base n)
  | fuel + 1, base, acc, n =>
    if n = 0 then acc
    else
      match mulHi B base base with
      | ⟨bm, be⟩ =>
        if n % 2 = 0 then
          powHiAux B fuel ⟨bm, be⟩ acc (n / 2)
        else
          match mulHi B acc base with
          | ⟨am, ae⟩ => powHiAux B fuel ⟨bm, be⟩ ⟨am, ae⟩ (n / 2)

theorem le_powHiAux (B : ℕ) (fuel : ℕ) (base acc : PosDyadic) (n : ℕ) :
    acc.val * base.val ^ n ≤ (powHiAux B fuel base acc n).val := by
  induction fuel generalizing base acc n with
  | zero =>
    simp only [powHiAux]
    exact (mul_le_mul_of_nonneg_left (le_powHiLinear B base n) (val_nonneg acc)).trans (le_mulHi B _ _)
  | succ f ih =>
    unfold powHiAux
    dsimp only
    split_ifs with h0 heven
    · simp [h0]
    · have hbase_sq : base.val ^ 2 ≤ (mulHi B base base).val := by
        simpa [sq] using le_mulHi B base base
      have h2 : 2 * (n / 2) = n := by omega
      have hih := ih (mulHi B base base) acc (n / 2)
      refine le_trans ?_ hih
      calc acc.val * base.val ^ n
          = acc.val * (base.val ^ 2) ^ (n / 2) := by rw [← pow_mul, h2]
        _ ≤ acc.val * (mulHi B base base).val ^ (n / 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hbase_sq _) (val_nonneg acc)
    · have hbase_sq : base.val ^ 2 ≤ (mulHi B base base).val := by
        simpa [sq] using le_mulHi B base base
      have hacc_b : acc.val * base.val ≤ (mulHi B acc base).val := le_mulHi B acc base
      have h2 : 2 * (n / 2) + 1 = n := by omega
      have hih := ih (mulHi B base base) (mulHi B acc base) (n / 2)
      refine le_trans ?_ hih
      calc acc.val * base.val ^ n
          = acc.val * (base.val * base.val ^ (2 * (n / 2))) := by rw [← pow_succ', h2]
        _ = (acc.val * base.val) * (base.val ^ 2) ^ (n / 2) := by rw [← pow_mul]; ring
        _ ≤ (mulHi B acc base).val * (mulHi B base base).val ^ (n / 2) :=
            mul_le_mul hacc_b (pow_le_pow_left₀ (sq_nonneg _) hbase_sq _)
              (pow_nonneg (sq_nonneg _) _) (val_nonneg _)

/-- Binary exponentiation with upper rounding (pure kernel structural recursion). -/
def powHi (B : ℕ) (x : PosDyadic) (n : ℕ) : PosDyadic :=
  powHiAux B (bitLog n + 1) x one n

theorem le_powHi (B : ℕ) (x : PosDyadic) (n : ℕ) : x.val ^ n ≤ (powHi B x n).val := by
  simpa [powHi] using le_powHiAux B (bitLog n + 1) x one n

/-- Lower-rounded rational `num / den` (`den > 0`) to ~`B` bits without GCD. -/
def divNatLo (B num den : ℕ) : PosDyadic :=
  if num = 0 then ⟨0, 0⟩
  else
    let s : ℤ := (bitLog den : ℤ) - (bitLog num : ℤ) + (B : ℤ)
    if 0 ≤ s then
      let sh := s.toNat
      ⟨(num * 2 ^ sh) / den, -(sh : ℤ)⟩
    else
      let sh := (-s).toNat
      ⟨num / (den * 2 ^ sh), (sh : ℤ)⟩

theorem divNatLo_le (B num den : ℕ) (hden : 0 < den) :
    (divNatLo B num den).val ≤ (num : ℝ) / (den : ℝ) := by
  unfold divNatLo
  dsimp only
  split_ifs with h0 hs
  · simp [val, h0]
  · set sh := ((bitLog den : ℤ) - (bitLog num : ℤ) + (B : ℤ)).toNat
    simp only [val, zpow_neg, zpow_natCast]
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ h2pos hdenR]
    have hnat : ((num * 2 ^ sh) / den) * den ≤ num * 2 ^ sh := Nat.div_mul_le_self _ _
    exact_mod_cast hnat
  · set sh := (-((bitLog den : ℤ) - (bitLog num : ℤ) + (B : ℤ))).toNat
    simp only [val, zpow_natCast]
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    rw [le_div_iff₀ hdenR]
    have hnat : (num / (den * 2 ^ sh)) * (den * 2 ^ sh) ≤ num := Nat.div_mul_le_self _ _
    have hcast : ((num / (den * 2 ^ sh) : ℕ) : ℝ) * ((den : ℝ) * (2 : ℝ) ^ sh) ≤ (num : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Upper-rounded rational `num / den` (`den > 0`) to ~`B` bits without GCD. -/
def divNatHi (B num den : ℕ) : PosDyadic :=
  if num = 0 then ⟨0, 0⟩
  else
    let s : ℤ := (bitLog den : ℤ) - (bitLog num : ℤ) + (B : ℤ)
    if 0 ≤ s then
      let sh := s.toNat
      ⟨(num * 2 ^ sh + den - 1) / den, -(sh : ℤ)⟩
    else
      let sh := (-s).toNat
      let d := den * 2 ^ sh
      ⟨(num + d - 1) / d, (sh : ℤ)⟩

theorem le_divNatHi (B num den : ℕ) (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (divNatHi B num den).val := by
  unfold divNatHi
  dsimp only
  split_ifs with h0 hs
  · simp [val, h0]
  · set sh := ((bitLog den : ℤ) - (bitLog num : ℤ) + (B : ℤ)).toNat
    simp only [val, zpow_neg, zpow_natCast]
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hdenR h2pos]
    have hnat := nat_le_ceil_div_mul (num * 2 ^ sh) den hden
    have hcast : (num : ℝ) * (2 : ℝ) ^ sh ≤
        (((num * 2 ^ sh + den - 1) / den : ℕ) : ℝ) * (den : ℝ) := by
      exact_mod_cast hnat
    linarith
  · set sh := (-((bitLog den : ℤ) - (bitLog num : ℤ) + (B : ℤ))).toNat
    set d := den * 2 ^ sh
    have hd : 0 < d := mul_pos hden (pow_pos (by decide) sh)
    simp only [val, zpow_natCast]
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    rw [div_le_iff₀ hdenR]
    have hnat := nat_le_ceil_div_mul num d hd
    have hcast : (num : ℝ) ≤ (((num + d - 1) / d : ℕ) : ℝ) * ((den : ℝ) * (2 : ℝ) ^ sh) := by
      exact_mod_cast hnat
    linarith

/-- Sound boolean comparison `x ≤ y` that avoids forming huge powers of 2. -/
def leCheck (x y : PosDyadic) : Bool :=
  if x.m == 0 then true
  else if y.m == 0 then false
  else if x.e ≤ y.e then
    let d := (y.e - x.e).toNat
    if d ≤ 128 then decide (x.m ≤ y.m * 2 ^ d)
    else decide (x.m < 2 ^ 128)
  else
    let d := (x.e - y.e).toNat
    if d ≤ 128 then decide (x.m * 2 ^ d ≤ y.m)
    else false

theorem val_le_of_leCheck {x y : PosDyadic} (h : leCheck x y = true) : x.val ≤ y.val := by
  unfold leCheck at h
  by_cases hxm : x.m = 0
  · rw [val, hxm, Nat.cast_zero, zero_mul]
    exact val_nonneg y
  · simp only [beq_iff_eq, hxm, ↓reduceIte] at h
    by_cases hym : y.m = 0
    · simp [hym] at h
    · simp only [hym, ↓reduceIte] at h
      split_ifs at h with hle hd1 hd2
      · have hnat : x.m ≤ y.m * 2 ^ (y.e - x.e).toNat := of_decide_eq_true h
        have hcast : (x.m : ℝ) ≤ (y.m : ℝ) * (2 : ℝ) ^ (y.e - x.e).toNat := by exact_mod_cast hnat
        have he : x.e + ((y.e - x.e).toNat : ℤ) = y.e := by omega
        simp only [val]
        calc (x.m : ℝ) * (2 : ℝ) ^ x.e
            ≤ ((y.m : ℝ) * (2 : ℝ) ^ (y.e - x.e).toNat) * (2 : ℝ) ^ x.e :=
              mul_le_mul_of_nonneg_right hcast (zpow_nonneg (by norm_num) _)
          _ = (y.m : ℝ) * ((2 : ℝ) ^ x.e * (2 : ℝ) ^ ((y.e - x.e).toNat : ℤ)) := by
              rw [zpow_natCast]; ring
          _ = (y.m : ℝ) * (2 : ℝ) ^ y.e := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), he]
      · have hlt : x.m < 2 ^ 128 := of_decide_eq_true h
        have hd_gt : 128 ≤ (y.e - x.e).toNat := by omega
        have hpow_le : 2 ^ 128 ≤ 2 ^ (y.e - x.e).toNat := Nat.pow_le_pow_right (by decide) hd_gt
        have hym1 : 1 ≤ y.m := Nat.pos_of_ne_zero hym
        have hnat : x.m ≤ y.m * 2 ^ (y.e - x.e).toNat := by
          calc x.m ≤ 2 ^ 128 := hlt.le
            _ ≤ 1 * 2 ^ (y.e - x.e).toNat := by simpa using hpow_le
            _ ≤ y.m * 2 ^ (y.e - x.e).toNat := Nat.mul_le_mul_right _ hym1
        have hcast : (x.m : ℝ) ≤ (y.m : ℝ) * (2 : ℝ) ^ (y.e - x.e).toNat := by exact_mod_cast hnat
        have he : x.e + ((y.e - x.e).toNat : ℤ) = y.e := by omega
        simp only [val]
        calc (x.m : ℝ) * (2 : ℝ) ^ x.e
            ≤ ((y.m : ℝ) * (2 : ℝ) ^ (y.e - x.e).toNat) * (2 : ℝ) ^ x.e :=
              mul_le_mul_of_nonneg_right hcast (zpow_nonneg (by norm_num) _)
          _ = (y.m : ℝ) * ((2 : ℝ) ^ x.e * (2 : ℝ) ^ ((y.e - x.e).toNat : ℤ)) := by
              rw [zpow_natCast]; ring
          _ = (y.m : ℝ) * (2 : ℝ) ^ y.e := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), he]
      · have hnat : x.m * 2 ^ (x.e - y.e).toNat ≤ y.m := of_decide_eq_true h
        have hcast : (x.m : ℝ) * (2 : ℝ) ^ (x.e - y.e).toNat ≤ (y.m : ℝ) := by exact_mod_cast hnat
        have he : y.e + ((x.e - y.e).toNat : ℤ) = x.e := by omega
        simp only [val]
        calc (x.m : ℝ) * (2 : ℝ) ^ x.e
            = (x.m : ℝ) * ((2 : ℝ) ^ y.e * (2 : ℝ) ^ ((x.e - y.e).toNat : ℤ)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), he]
          _ = ((x.m : ℝ) * (2 : ℝ) ^ (x.e - y.e).toNat) * (2 : ℝ) ^ y.e := by
              rw [zpow_natCast]; ring
          _ ≤ (y.m : ℝ) * (2 : ℝ) ^ y.e :=
              mul_le_mul_of_nonneg_right hcast (zpow_nonneg (by norm_num) _)

end PosDyadic

/-! ## Section 2: Exact Rational Exponential Bounds (Lemma 2.7) -/

/-- Lemma 2.7 (lower bound on `(0, 1/2]`): `∑_{j=0}^K h^j / j! < exp(h)`. -/
theorem lemma_2_7_exp_lower {h : ℝ} (hh0 : 0 < h) (K : ℕ) :
    (∑ j ∈ range (K + 1), h ^ j / (j.factorial : ℝ)) < Real.exp h := by
  have hle := Real.sum_le_exp_of_nonneg hh0.le (K + 2)
  rw [Finset.sum_range_succ] at hle
  have hpos : 0 < h ^ (K + 1) / ((K + 1).factorial : ℝ) := by positivity
  linarith

/-- Lemma 2.7 (upper bound on `(0, 1/2]`):
`exp(h) ≤ ∑_{j=0}^{K-1} h^j / j! + h^K / (K! * (1 - h / (K + 1)))`. -/
theorem lemma_2_7_exp_upper {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) {K : ℕ} (hK : 1 ≤ K) :
    Real.exp h ≤ (∑ j ∈ range K, h ^ j / (j.factorial : ℝ)) +
      h ^ K / ((K.factorial : ℝ) * (1 - h / ((K + 1 : ℕ) : ℝ))) := by
  have hr_nonneg : 0 ≤ h / ((K + 1 : ℕ) : ℝ) := by positivity
  have hr_lt1 : h / ((K + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have hK1 : (2 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ K + 1 by omega)
    linarith
  have h1mr_pos : 0 < 1 - h / ((K + 1 : ℕ) : ℝ) := sub_pos.mpr hr_lt1
  -- Show the exponential Cauchy sequence is eventually bounded by the RHS
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  have hsum : Summable (fun j : ℕ => h ^ j / (j.factorial : ℝ)) :=
    Real.summable_pow_div_factorial h
  have hsplit := Summable.sum_add_tsum_nat_add K hsum
  rw [← hsplit]
  gcongr
  have hterm_le : ∀ s : ℕ,
      h ^ (s + K) / ((s + K).factorial : ℝ) ≤
        (h ^ K / (K.factorial : ℝ)) * (h / ((K + 1 : ℕ) : ℝ)) ^ s := by
    intro s
    have hfac : (K.factorial : ℝ) * ((K + 1 : ℕ) : ℝ) ^ s ≤ ((K + s).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_pow_le_factorial
    rw [add_comm s K, pow_add, div_pow, ← mul_div_mul_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have hgeom : Summable (fun s : ℕ => (h ^ K / (K.factorial : ℝ)) * (h / ((K + 1 : ℕ) : ℝ)) ^ s) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left _
  calc ∑' s : ℕ, h ^ (s + K) / ((s + K).factorial : ℝ)
      ≤ ∑' s : ℕ, (h ^ K / (K.factorial : ℝ)) * (h / ((K + 1 : ℕ) : ℝ)) ^ s :=
        Summable.tsum_le_tsum hterm_le ((summable_nat_add_iff K).mpr hsum) hgeom
    _ = (h ^ K / (K.factorial : ℝ)) * ∑' s : ℕ, (h / ((K + 1 : ℕ) : ℝ)) ^ s :=
        tsum_mul_left
    _ = (h ^ K / (K.factorial : ℝ)) * (1 - h / ((K + 1 : ℕ) : ℝ))⁻¹ := by
        rw [tsum_geometric_of_lt_one hr_nonneg hr_lt1]
    _ = h ^ K / ((K.factorial : ℝ) * (1 - h / ((K + 1 : ℕ) : ℝ))) := by
        rw [← div_eq_mul_inv, div_div]

/-- Lemma 2.7 combined statement matching `Real.expNear`. -/
theorem lemma_2_7_exp_bounds {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) {K : ℕ} (hK : 1 ≤ K) :
    Real.expNear K h 1 < Real.exp h ∧
      Real.exp h ≤ Real.expNear K h (1 / (1 - h / ((K + 1 : ℕ) : ℝ))) := by
  constructor
  · have h1 := lemma_2_7_exp_lower hh0 K
    simpa [Real.expNear, Finset.sum_range_succ] using h1
  · have h2 := lemma_2_7_exp_upper hh0 hh1 hK
    have hEq : Real.expNear K h (1 / (1 - h / ((K + 1 : ℕ) : ℝ))) =
        (∑ j ∈ range K, h ^ j / (j.factorial : ℝ)) +
          h ^ K / ((K.factorial : ℝ) * (1 - h / ((K + 1 : ℕ) : ℝ))) := by
      simp only [Real.expNear, one_div, ← div_eq_mul_inv, div_div]
    exact hEq ▸ h2

/-! ## Section 3: Pure-Kernel Rational Exponential Evaluators -/

/-- Exact unreduced rational Horner evaluator for `Real.expNear k (p / q) (num / den)`. -/
def expHorner (p q : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, num, den => (num, den)
  | k + 1, num, den =>
      expHorner p q k ((k + 1) * q * den + p * num) ((k + 1) * q * den)

theorem expHorner_snd_pos (p q : ℕ) (hq : 0 < q) (k num den : ℕ) (hden : 0 < den) :
    0 < (expHorner p q k num den).2 := by
  induction k generalizing num den with
  | zero => exact hden
  | succ k ih =>
    apply ih
    exact mul_pos (mul_pos (Nat.succ_pos k) hq) hden

theorem expHorner_val (p q : ℕ) (hq : 0 < q) (k num den : ℕ) (hden : 0 < den) :
    ((expHorner p q k num den).1 : ℝ) / ((expHorner p q k num den).2 : ℝ) =
      Real.expNear k ((p : ℝ) / (q : ℝ)) ((num : ℝ) / (den : ℝ)) := by
  induction k generalizing num den with
  | zero => simp [expHorner]
  | succ k ih =>
    simp only [expHorner]
    have hden' : 0 < (k + 1) * q * den := mul_pos (mul_pos (Nat.succ_pos k) hq) hden
    rw [ih _ _ hden', Real.expNear_succ]
    congr 1
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    have hkR : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hqR, hdenR, hkR]

/-- Pure-kernel lower bound for `exp(z)` where `z = num / den` (`num : ℤ`, `den : ℕ`, `den > 0`). -/
def expRatLo (B K : ℕ) (num : ℤ) (den : ℕ) : PosDyadic :=
  if num = 0 then PosDyadic.one
  else if 0 < num then
    let a := num.toNat
    let m := (2 * a) / den + 1
    let q := den * m
    let r := expHorner a q K 1 1
    PosDyadic.powLo B (PosDyadic.divNatLo B r.1 r.2) m
  else
    let a := (-num).toNat
    let m := (2 * a) / den + 1
    let q := den * m
    let r := expHorner a q K ((K + 1) * q) ((K + 1) * q - a)
    -- 1 / U(h, K) = r.2 / r.1
    PosDyadic.powLo B (PosDyadic.divNatLo B r.2 r.1) m

/-- Pure-kernel upper bound for `exp(z)` where `z = num / den ≥ 0` (`num den : ℕ`, `den > 0`). -/
def expNatHi (B K num den : ℕ) : PosDyadic :=
  if num = 0 then PosDyadic.one
  else
    let m := (2 * num) / den + 1
    let q := den * m
    let r := expHorner num q K ((K + 1) * q) ((K + 1) * q - num)
    PosDyadic.powHi B (PosDyadic.divNatHi B r.1 r.2) m

theorem expRatLo_le (B : ℕ) {K : ℕ} (hK : 1 ≤ K) (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (expRatLo B K num den).val ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold expRatLo
  split_ifs with h0 hpos
  · simp [h0]
  · set a := num.toNat
    have ha_pos : 0 < a := by omega
    have ha_cast : (a : ℝ) = (num : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hpos.le)
    set m := (2 * a) / den + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    set q := den * m
    have hq_pos : 0 < q := mul_pos hden hm_pos
    have h2a_le : 2 * a ≤ q := by
      have hdm := Nat.div_add_mod (2 * a) den
      have hmod := Nat.mod_lt (2 * a) hden
      have : 2 * a < den * ((2 * a) / den + 1) := by
        rw [mul_add, mul_one]
        omega
      exact this.le
    set h : ℝ := (a : ℝ) / (q : ℝ)
    have hh0 : 0 < h := div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hq_pos)
    have hr_den_pos : 0 < (expHorner a q K 1 1).2 := expHorner_snd_pos a q hq_pos K 1 1 one_pos
    have hr_val : ((expHorner a q K 1 1).1 : ℝ) / ((expHorner a q K 1 1).2 : ℝ) =
        Real.expNear K h 1 := by
      simpa [h] using expHorner_val a q hq_pos K 1 1 one_pos
    have hL_lt : Real.expNear K h 1 < Real.exp h := (lemma_2_7_exp_bounds hh0 (by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hq_pos) (by norm_num)]
      have : (2 : ℝ) * (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2a_le
      linarith) hK).1
    have hstep : (PosDyadic.divNatLo B (expHorner a q K 1 1).1 (expHorner a q K 1 1).2).val ≤
        Real.exp h :=
      (PosDyadic.divNatLo_le B _ _ hr_den_pos).trans (hr_val ▸ hL_lt.le)
    have hmh : (m : ℝ) * h = (num : ℝ) / (den : ℝ) := by
      simp only [h, q, Nat.cast_mul, ha_cast]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      field_simp [hmR, hdenR]
    calc (PosDyadic.powLo B (PosDyadic.divNatLo B (expHorner a q K 1 1).1
            (expHorner a q K 1 1).2) m).val
        ≤ (PosDyadic.divNatLo B (expHorner a q K 1 1).1 (expHorner a q K 1 1).2).val ^ m :=
          PosDyadic.powLo_le B _ m
      _ ≤ (Real.exp h) ^ m := pow_le_pow_left₀ (PosDyadic.val_nonneg _) hstep m
      _ = Real.exp ((m : ℝ) * h) := (Real.exp_natCast_mul m h).symm
      _ = Real.exp ((num : ℝ) / (den : ℝ)) := by rw [hmh]
  · have hneg : num < 0 := by omega
    set a := (-num).toNat
    have ha_pos : 0 < a := by omega
    have ha_cast : (a : ℝ) = -(num : ℝ) := by
      have : (a : ℤ) = -num := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    set m := (2 * a) / den + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    set q := den * m
    have hq_pos : 0 < q := mul_pos hden hm_pos
    have h2a_le : 2 * a ≤ q := by
      have hdm := Nat.div_add_mod (2 * a) den
      have hmod := Nat.mod_lt (2 * a) hden
      have : 2 * a < den * ((2 * a) / den + 1) := by
        rw [mul_add, mul_one]
        omega
      exact this.le
    have hsub_pos : 0 < (K + 1) * q - a := by
      have h1 : 2 * q ≤ (K + 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    set h : ℝ := (a : ℝ) / (q : ℝ)
    have hh0 : 0 < h := div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hq_pos)
    have hh1 : h ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hq_pos) (by norm_num)]
      have : (2 : ℝ) * (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2a_le
      linarith
    set r := expHorner a q K ((K + 1) * q) ((K + 1) * q - a)
    have hr_den_pos : 0 < r.2 := expHorner_snd_pos a q hq_pos K _ _ hsub_pos
    have hrat_eq : (((K + 1) * q : ℕ) : ℝ) / (((K + 1) * q - a : ℕ) : ℝ) =
        1 / (1 - h / ((K + 1 : ℕ) : ℝ)) := by
      have hle_sub : a ≤ (K + 1) * q := by omega
      rw [Nat.cast_sub hle_sub]
      simp only [h, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hK1R : ((K : ℝ) + 1) ≠ 0 := by positivity
      have hden_ne : ((K : ℝ) + 1) * (q : ℝ) - (a : ℝ) ≠ 0 := by
        have : (a : ℝ) < ((K : ℝ) + 1) * (q : ℝ) := by
          have : a < (K + 1) * q := by omega
          exact_mod_cast this
        linarith
      have h1m_ne : 1 - (a : ℝ) / (q : ℝ) / ((K : ℝ) + 1) ≠ 0 := by
        have : (a : ℝ) / (q : ℝ) / ((K : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          have : (2 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (show 2 ≤ K + 1 by omega)
          linarith
        linarith
      field_simp [hqR, hK1R, hden_ne, h1m_ne]
    have hr_val : (r.1 : ℝ) / (r.2 : ℝ) =
        Real.expNear K h (1 / (1 - h / ((K + 1 : ℕ) : ℝ))) := by
      rw [← hrat_eq]
      exact expHorner_val a q hq_pos K _ _ hsub_pos
    have hU_ge : Real.exp h ≤ (r.1 : ℝ) / (r.2 : ℝ) :=
      hr_val ▸ (lemma_2_7_exp_bounds hh0 hh1 hK).2
    have hr_num_pos : 0 < r.1 := by
      have hposR : (0 : ℝ) < (r.1 : ℝ) / (r.2 : ℝ) := lt_of_lt_of_le (Real.exp_pos h) hU_ge
      have h1 : (0 : ℝ) < (r.1 : ℝ) := by
        have := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hr_den_pos)).mp hposR
        exact this
      exact_mod_cast h1
    have hinv_le : (r.2 : ℝ) / (r.1 : ℝ) ≤ Real.exp (-h) := by
      rw [Real.exp_neg, ← one_div]
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hr_num_pos) (Real.exp_pos h), one_mul]
      have := (le_div_iff₀ (Nat.cast_pos.mpr hr_den_pos)).mp hU_ge
      linarith
    have hstep : (PosDyadic.divNatLo B r.2 r.1).val ≤ Real.exp (-h) :=
      (PosDyadic.divNatLo_le B r.2 r.1 hr_num_pos).trans hinv_le
    have hmh : (m : ℝ) * (-h) = (num : ℝ) / (den : ℝ) := by
      simp only [h, q, Nat.cast_mul, ha_cast]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      field_simp [hmR, hdenR]
    calc (PosDyadic.powLo B (PosDyadic.divNatLo B r.2 r.1) m).val
        ≤ (PosDyadic.divNatLo B r.2 r.1).val ^ m := PosDyadic.powLo_le B _ m
      _ ≤ (Real.exp (-h)) ^ m := pow_le_pow_left₀ (PosDyadic.val_nonneg _) hstep m
      _ = Real.exp ((m : ℝ) * (-h)) := (Real.exp_natCast_mul m (-h)).symm
      _ = Real.exp ((num : ℝ) / (den : ℝ)) := by rw [hmh]

theorem le_expNatHi (B : ℕ) {K : ℕ} (hK : 1 ≤ K) (num : ℕ) {den : ℕ} (hden : 0 < den) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ (expNatHi B K num den).val := by
  unfold expNatHi
  split_ifs with h0
  · simp [h0]
  · have ha_pos : 0 < num := Nat.pos_of_ne_zero h0
    set m := (2 * num) / den + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    set q := den * m
    have hq_pos : 0 < q := mul_pos hden hm_pos
    have h2a_le : 2 * num ≤ q := by
      have hdm := Nat.div_add_mod (2 * num) den
      have hmod := Nat.mod_lt (2 * num) hden
      have : 2 * num < den * ((2 * num) / den + 1) := by
        rw [mul_add, mul_one]
        omega
      exact this.le
    have hsub_pos : 0 < (K + 1) * q - num := by
      have h1 : 2 * q ≤ (K + 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    set h : ℝ := (num : ℝ) / (q : ℝ)
    have hh0 : 0 < h := div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hq_pos)
    have hh1 : h ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hq_pos) (by norm_num)]
      have : (2 : ℝ) * (num : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2a_le
      linarith
    set r := expHorner num q K ((K + 1) * q) ((K + 1) * q - num)
    have hr_den_pos : 0 < r.2 := expHorner_snd_pos num q hq_pos K _ _ hsub_pos
    have hrat_eq : (((K + 1) * q : ℕ) : ℝ) / (((K + 1) * q - num : ℕ) : ℝ) =
        1 / (1 - h / ((K + 1 : ℕ) : ℝ)) := by
      have hle_sub : num ≤ (K + 1) * q := by omega
      rw [Nat.cast_sub hle_sub]
      simp only [h, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hK1R : ((K : ℝ) + 1) ≠ 0 := by positivity
      have hden_ne : ((K : ℝ) + 1) * (q : ℝ) - (num : ℝ) ≠ 0 := by
        have : (num : ℝ) < ((K : ℝ) + 1) * (q : ℝ) := by
          have : num < (K + 1) * q := by omega
          exact_mod_cast this
        linarith
      have h1m_ne : 1 - (num : ℝ) / (q : ℝ) / ((K : ℝ) + 1) ≠ 0 := by
        have : (num : ℝ) / (q : ℝ) / ((K : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          have : (2 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (show 2 ≤ K + 1 by omega)
          linarith
        linarith
      field_simp [hqR, hK1R, hden_ne, h1m_ne]
    have hr_val : (r.1 : ℝ) / (r.2 : ℝ) =
        Real.expNear K h (1 / (1 - h / ((K + 1 : ℕ) : ℝ))) := by
      rw [← hrat_eq]
      exact expHorner_val num q hq_pos K _ _ hsub_pos
    have hU_ge : Real.exp h ≤ (r.1 : ℝ) / (r.2 : ℝ) :=
      hr_val ▸ (lemma_2_7_exp_bounds hh0 hh1 hK).2
    have hstep : Real.exp h ≤ (PosDyadic.divNatHi B r.1 r.2).val :=
      hU_ge.trans (PosDyadic.le_divNatHi B r.1 r.2 hr_den_pos)
    have hmh : (m : ℝ) * h = (num : ℝ) / (den : ℝ) := by
      simp only [h, q, Nat.cast_mul]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      field_simp [hmR, hdenR]
    calc Real.exp ((num : ℝ) / (den : ℝ))
        = Real.exp ((m : ℝ) * h) := by rw [hmh]
      _ = (Real.exp h) ^ m := Real.exp_natCast_mul m h
      _ ≤ (PosDyadic.divNatHi B r.1 r.2).val ^ m :=
          pow_le_pow_left₀ (Real.exp_pos h).le hstep m
      _ ≤ (PosDyadic.powHi B (PosDyadic.divNatHi B r.1 r.2) m).val :=
          PosDyadic.le_powHi B _ m

end SendovGap
