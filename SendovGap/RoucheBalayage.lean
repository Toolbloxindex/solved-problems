module

public import SendovGap.RoucheCore
public import SendovGap.PosDyadic

/-!
# Certified Rouche-Balayage Bounds: Parts (1) and (3) of Theorem 1

This module implements pure-kernel outward-rounded dyadic interval certification for
Condition (1) and `q_min_lo` via Lemmas 2.6 and 2.7, exact integer polynomial certification
of `M_Q'`, and completes the proofs of:
- **Theorem 1, Part (1) (`theorem_1_part1_asymptotic_bound`)**: for every
  `n ≥ 495926561231892393`, `c_n ≤ 29545 / (127912 * (1 - 255824 / (10000 * n))) < 231/1000`,
  `inf_{n ≥ 2} c_n ≤ limsup c_n ≤ 29545/127912 < 231/1000 < 233/1000`, unconditionally
  refuting Miller's Conjecture 13 prediction `c = 0.233` (`refute_miller_conjecture_13`).
- **Theorem 1, Part (3) (`theorem_1_part3_three_critical_points`)**: for every
  `n ≥ 2397560`, explicit 3-critical-point witnesses certifying
  `c_n^(3-crit) ≤ 31971 / (119878 * (1 - 119878 / (100000 * n))) < 2667/10000` and
  `limsup c_n^(3-crit) ≤ 31971/119878` (within `3 * 10^{-5}` of `4/15`).

All certificate checks reduce purely in the Lean 4 kernel (`decide` only).
-/

@[expose] public section

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open scoped Polynomial BigOperators
open Polynomial Complex Filter

namespace SendovGap

/-! ## Section 1: Pure-Kernel Signed Rational Floor/Ceil and Interval Covering -/

/-- Exact floor division `⌊num / den⌋` for `num : ℤ` and `den : ℕ` (`den > 0`). -/
def intDivFloor (num : ℤ) (den : ℕ) : ℤ :=
  if 0 ≤ num then ((num.toNat / den : ℕ) : ℤ)
  else -((((-num).toNat + den - 1) / den : ℕ) : ℤ)

/-- Exact ceiling division `⌈num / den⌉` for `num : ℤ` and `den : ℕ` (`den > 0`). -/
def intDivCeil (num : ℤ) (den : ℕ) : ℤ :=
  if 0 ≤ num then (((num.toNat + den - 1) / den : ℕ) : ℤ)
  else -(((-num).toNat / den : ℕ) : ℤ)

/-- Exact natural ceiling division `⌈num / den⌉` for `den > 0`. -/
def natDivCeil (num den : ℕ) : ℕ := (num + den - 1) / den

private theorem nat_le_natDivCeil_mul (a d : ℕ) (hd : 0 < d) : a ≤ natDivCeil a d * d := by
  unfold natDivCeil
  have hdm := Nat.div_add_mod (a + d - 1) d
  have hmod := Nat.mod_lt (a + d - 1) hd
  rw [mul_comm] at hdm
  omega

theorem le_natDivCeil (num : ℕ) {den : ℕ} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (natDivCeil num den : ℝ) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  rw [div_le_iff₀ hdenR]
  exact_mod_cast nat_le_natDivCeil_mul num den hden

theorem intDivFloor_le (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (intDivFloor num den : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  unfold intDivFloor
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  split_ifs with hnn
  · rw [le_div_iff₀ hdenR]
    have hnat : (num.toNat / den) * den ≤ num.toNat := Nat.div_mul_le_self _ _
    have hcast : ((num.toNat / den : ℕ) : ℝ) * (den : ℝ) ≤ (num.toNat : ℝ) := by exact_mod_cast hnat
    have hnum : (num.toNat : ℝ) = (num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [Int.cast_natCast, ← hnum]
    exact hcast
  · rw [le_div_iff₀ hdenR]
    have hneg : 0 ≤ -num := by omega
    have hnat := nat_le_natDivCeil_mul (-num).toNat den hden
    have hcast : ((-num).toNat : ℝ) ≤ ((((-num).toNat + den - 1) / den : ℕ) : ℝ) * (den : ℝ) := by
      exact_mod_cast hnat
    have hnum : ((-num).toNat : ℝ) = -(num : ℝ) := by
      have : ((-num).toNat : ℤ) = -num := Int.toNat_of_nonneg hneg
      exact_mod_cast this
    simp only [Int.cast_neg, Int.cast_natCast]
    linarith

theorem le_intDivCeil (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (intDivCeil num den : ℝ) := by
  unfold intDivCeil
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  split_ifs with hnn
  · rw [div_le_iff₀ hdenR]
    have hnat := nat_le_natDivCeil_mul num.toNat den hden
    have hcast : (num.toNat : ℝ) ≤ (((num.toNat + den - 1) / den : ℕ) : ℝ) * (den : ℝ) := by
      exact_mod_cast hnat
    have hnum : (num.toNat : ℝ) = (num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [Int.cast_natCast, ← hnum]
    exact hcast
  · rw [div_le_iff₀ hdenR]
    have hneg : 0 ≤ -num := by omega
    have hnat : ((-num).toNat / den) * den ≤ (-num).toNat := Nat.div_mul_le_self _ _
    have hcast : (((-num).toNat / den : ℕ) : ℝ) * (den : ℝ) ≤ ((-num).toNat : ℝ) := by exact_mod_cast hnat
    have hnum : ((-num).toNat : ℝ) = -(num : ℝ) := by
      have : ((-num).toNat : ℤ) = -num := Int.toNat_of_nonneg hneg
      exact_mod_cast this
    simp only [Int.cast_neg, Int.cast_natCast]
    linarith

theorem abs_le_max_natAbs_div {a b : ℤ} {x S : ℝ} (hS : 0 < S)
    (hlo : (a : ℝ) / S ≤ x) (hhi : x ≤ (b : ℝ) / S) :
    |x| ≤ ((max a.natAbs b.natAbs : ℕ) : ℝ) / S := by
  have ha : -(a : ℝ) ≤ ((max a.natAbs b.natAbs : ℕ) : ℝ) := by
    have h1 : -(a : ℝ) ≤ (a.natAbs : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr (show -a ≤ (a.natAbs : ℤ) by omega)
      simpa using h
    have h2 : (a.natAbs : ℝ) ≤ ((max a.natAbs b.natAbs : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  have hb : (b : ℝ) ≤ ((max a.natAbs b.natAbs : ℕ) : ℝ) := by
    have h1 : (b : ℝ) ≤ (b.natAbs : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr (show b ≤ (b.natAbs : ℤ) by omega)
      simpa using h
    have h2 : (b.natAbs : ℝ) ≤ ((max a.natAbs b.natAbs : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  rw [abs_le]
  constructor
  · have h1 : -(((max a.natAbs b.natAbs : ℕ) : ℝ) / S) = (-((max a.natAbs b.natAbs : ℕ) : ℝ)) / S := by
      rw [neg_div]
    rw [h1]
    exact (div_le_div_of_nonneg_right (by linarith) hS.le).trans hlo
  · exact hhi.trans (div_le_div_of_nonneg_right hb hS.le)

/-- Check a pairwise boolean predicate on every consecutive pair of an endpoint list. -/
def checkIntervalList {α : Type*} (chk : α → α → Bool) : List α → Bool
  | a :: b :: rest => chk a b && checkIntervalList chk (b :: rest)
  | _ => true

/-- Gap-free covering theorem: if `chk` holds on every consecutive pair of `a :: b :: rest`
and implies `P` on `[f p, f q]`, then `P` holds on `[f a, f (last)]`. -/
theorem forall_Icc_of_endpoint_list {α : Type*} {P : ℝ → Prop} {f : α → ℝ}
    (chk : α → α → Bool)
    (hstep : ∀ p q : α, chk p q = true → ∀ x ∈ Set.Icc (f p) (f q), P x)
    (a b : α) (rest : List α)
    (hchk : checkIntervalList chk (a :: b :: rest) = true) :
    ∀ x ∈ Set.Icc (f a) (f (rest.getLastD b)), P x := by
  induction rest generalizing a b with
  | nil =>
    simp only [checkIntervalList, Bool.and_true] at hchk
    simpa [List.getLastD] using hstep a b hchk
  | cons c rest' ih =>
    rw [checkIntervalList, Bool.and_eq_true] at hchk
    have hlast : (c :: rest').getLastD b = rest'.getLastD c := by cases rest' <;> rfl
    intro x hx
    rw [hlast] at hx
    rcases le_total x (f b) with hle | hge
    · exact hstep a b hchk.1 x ⟨hx.1, hle⟩
    · exact ih b c hchk.2 x ⟨hge, hx.2⟩

/-- Glue two adjacent closed-interval universal properties at their shared endpoint. -/
theorem forall_Icc_trans {P : ℝ → Prop} {a b c : ℝ}
    (h1 : ∀ x ∈ Set.Icc a b, P x) (h2 : ∀ x ∈ Set.Icc b c, P x) :
    ∀ x ∈ Set.Icc a c, P x := fun x hx =>
  (le_total x b).elim (fun h => h1 x ⟨hx.1, h⟩) (fun h => h2 x ⟨h, hx.2⟩)

/-! ## Section 2: Integer-Scaled Primal Factors and Exact Formula Bridges -/

/-- Rational critical-pair factor `(uN / D, rN / D, m)` over common denominator `D`. -/
structure IntPrimalFactor where
  uN : ℕ
  rN : ℕ
  m : ℕ

/-- Convert an integer-scaled factor to a `RoucheFactor`. -/
noncomputable def IntPrimalFactor.toRoucheFactor (D : ℕ) (f : IntPrimalFactor) : RoucheFactor :=
  ⟨(f.uN : ℝ) / (D : ℝ), (f.rN : ℝ) / (D : ℝ), f.m⟩

/-- Exact integer numerator of `(D * xD)^2 * fPrimal (uN / D) (rN / D) (xN / xD)`. -/
def fPrimalNum (D uN rN : ℕ) (xN : ℤ) (xD : ℕ) : ℤ :=
  4 * (rN : ℤ) * (D : ℤ) * xN ^ 2
  - 4 * (uN : ℤ) * ((D : ℤ) + (rN : ℤ)) * xN * (xD : ℤ)
  + (((D : ℤ) - (rN : ℤ)) ^ 2 + 4 * (uN : ℤ) ^ 2) * (xD : ℤ) ^ 2

/-- Exact integer numerator of `D^2 * xD * fPrimalDeriv (uN / D) (rN / D) (xN / xD)`. -/
def fPrimalDerivNum (D uN rN : ℕ) (xN : ℤ) (xD : ℕ) : ℤ :=
  8 * (rN : ℤ) * (D : ℤ) * xN - 4 * (uN : ℤ) * ((D : ℤ) + (rN : ℤ)) * (xD : ℤ)

theorem fPrimal_eq_num_div {D uN rN xD : ℕ} (hD : 0 < D) (hxD : 0 < xD) (xN : ℤ) :
    fPrimal ((uN : ℝ) / (D : ℝ)) ((rN : ℝ) / (D : ℝ)) ((xN : ℝ) / (xD : ℝ)) =
      (fPrimalNum D uN rN xN xD : ℝ) / (((D * xD : ℕ) : ℝ) ^ 2) := by
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hxDR : (xD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hxD.ne'
  unfold fPrimal fPrimalNum
  push_cast
  field_simp [hDR, hxDR]
  ring

theorem fPrimalDeriv_eq_num_div {D uN rN xD : ℕ} (hD : 0 < D) (hxD : 0 < xD) (xN : ℤ) :
    fPrimalDeriv ((uN : ℝ) / (D : ℝ)) ((rN : ℝ) / (D : ℝ)) ((xN : ℝ) / (xD : ℝ)) =
      (fPrimalDerivNum D uN rN xN xD : ℝ) / ((D : ℝ) ^ 2 * (xD : ℝ)) := by
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hxDR : (xD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hxD.ne'
  unfold fPrimalDeriv fPrimalDerivNum
  push_cast
  field_simp [hDR, hxDR]

theorem fPrimal_ratio_mul_h {D uN rN xD hN : ℕ} (hD : 0 < D) (hxD : 0 < xD) (xN : ℤ)
    (hfN : fPrimalNum D uN rN xN xD ≠ 0) :
    (fPrimalDeriv ((uN : ℝ) / (D : ℝ)) ((rN : ℝ) / (D : ℝ)) ((xN : ℝ) / (xD : ℝ)) /
      fPrimal ((uN : ℝ) / (D : ℝ)) ((rN : ℝ) / (D : ℝ)) ((xN : ℝ) / (xD : ℝ))) *
      ((hN : ℝ) / (xD : ℝ)) =
      (fPrimalDerivNum D uN rN xN xD : ℝ) * (hN : ℝ) / (fPrimalNum D uN rN xN xD : ℝ) := by
  rw [fPrimal_eq_num_div hD hxD xN, fPrimalDeriv_eq_num_div hD hxD xN]
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hxDR : (xD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hxD.ne'
  have hfR : (fPrimalNum D uN rN xN xD : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hfN
  push_cast
  field_simp [hDR, hxDR, hfR]

theorem fPrimal_vertex_eq {D uN rN : ℕ} (hD : 0 < D) (hrN : 0 < rN)
    (hrle : rN ≤ D) (hdisc : uN ^ 2 ≤ rN * D) :
    fPrimal ((uN : ℝ) / (D : ℝ)) ((rN : ℝ) / (D : ℝ))
      (((uN : ℝ) / (D : ℝ)) * (1 + (rN : ℝ) / (D : ℝ)) / (2 * ((rN : ℝ) / (D : ℝ)))) =
      (((D - rN) ^ 2 * (rN * D - uN ^ 2) : ℕ) : ℝ) / ((rN * D ^ 3 : ℕ) : ℝ) := by
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hrR : (rN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrN.ne'
  unfold fPrimal
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hrle, Nat.cast_sub hdisc]
  push_cast
  field_simp [hDR, hrR]
  ring

/-! ## Section 3: Pure-Kernel Fixed-Scale Primal Interval Checker -/

/-- Fixed-scale denominator `2^40` for zero-GCD exponent accumulation. -/
def E_SCALE : ℕ := 2 ^ 40

/-- Mantissa bit budget for `PosDyadic` outward rounding. -/
def B_BITS : ℕ := 64

/-- Taylor truncation degree for Lemma 2.7 rational exponential bounds. -/
def K_EXP : ℕ := 10

theorem E_SCALE_pos : 0 < E_SCALE := by decide
theorem K_EXP_pos : 1 ≤ K_EXP := by decide

/-- Single-factor lower bound for `quadMinPrimal (uN / D) (rN / D) (aN / S) (bN / S)`. -/
def primalFactorMinLo (D S : ℕ) (aN bN : ℤ) (f : IntPrimalFactor) : Bool × PosDyadic :=
  let faN := fPrimalNum D f.uN f.rN aN S
  let fbN := fPrimalNum D f.uN f.rN bN S
  let fEnd := min faN fbN
  if decide (0 < fEnd) then
    let endDen := (D * S) ^ 2
    let xstarNum : ℤ := (f.uN : ℤ) * ((D : ℤ) + (f.rN : ℤ)) * (S : ℤ)
    let xstarDen : ℤ := 2 * (f.rN : ℤ) * (D : ℤ)
    if decide (aN * xstarDen < xstarNum ∧ xstarNum < bN * xstarDen) then
      let vNum : ℕ := (D - f.rN) ^ 2 * (f.rN * D - f.uN ^ 2)
      let vDen : ℕ := f.rN * D ^ 3
      if decide (fEnd.toNat * vDen ≤ vNum * endDen) then
        (true, PosDyadic.divNatLo B_BITS fEnd.toNat endDen)
      else
        (true, PosDyadic.divNatLo B_BITS vNum vDen)
    else
      (true, PosDyadic.divNatLo B_BITS fEnd.toNat endDen)
  else
    (false, PosDyadic.one)

theorem primalFactorMinLo_sound {D S : ℕ} (hD : 0 < D) (hS : 0 < S)
    {aN bN : ℤ} {f : IntPrimalFactor} (hrN : 0 < f.rN) (hrle : f.rN ≤ D) (hdisc : f.uN ^ 2 ≤ f.rN * D)
    (hok : (primalFactorMinLo D S aN bN f).1 = true) :
    (primalFactorMinLo D S aN bN f).2.val ≤
      RoucheFamily.quadMinPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ))
        ((aN : ℝ) / (S : ℝ)) ((bN : ℝ) / (S : ℝ)) := by
  unfold primalFactorMinLo at hok ⊢
  dsimp only at hok ⊢
  set faN := fPrimalNum D f.uN f.rN aN S
  set fbN := fPrimalNum D f.uN f.rN bN S
  set fEnd := min faN fbN
  by_cases hfEnd : 0 < fEnd
  · have hdec1 : decide (0 < fEnd) = true := decide_eq_true hfEnd
    simp only [hdec1, ↓reduceIte] at hok ⊢
    set endDen := (D * S) ^ 2
    have hendDen_pos : 0 < endDen := pow_pos (mul_pos hD hS) 2
    have hfa_eq := fPrimal_eq_num_div (uN := f.uN) (rN := f.rN) hD hS aN
    have hfb_eq := fPrimal_eq_num_div (uN := f.uN) (rN := f.rN) hD hS bN
    have hfEnd_cast : (fEnd.toNat : ℝ) = (fEnd : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfEnd.le
    have hends_eq : min (fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((aN : ℝ) / (S : ℝ)))
        (fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((bN : ℝ) / (S : ℝ))) =
        (fEnd.toNat : ℝ) / (endDen : ℝ) := by
      rw [hfa_eq, hfb_eq, hfEnd_cast]
      have hd_pos : (0 : ℝ) < (((D * S : ℕ) : ℝ) ^ 2) := by positivity
      have hendDen_cast : (endDen : ℝ) = (((D * S : ℕ) : ℝ) ^ 2) := by
        simp only [endDen]; push_cast; rfl
      rw [hendDen_cast, show (fEnd : ℝ) = min (faN : ℝ) (fbN : ℝ) by simp [fEnd],
        min_div_div_right hd_pos.le]
    set xstarNum : ℤ := (f.uN : ℤ) * ((D : ℤ) + (f.rN : ℤ)) * (S : ℤ)
    set xstarDen : ℤ := 2 * (f.rN : ℤ) * (D : ℤ)
    have hxstarDen_pos : (0 : ℝ) < (xstarDen : ℝ) := by
      simp only [xstarDen]; push_cast
      have h1 : (0 : ℝ) < (f.rN : ℝ) := Nat.cast_pos.mpr hrN
      have h2 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      positivity
    have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hxstar_eq : ((f.uN : ℝ) / (D : ℝ)) * (1 + (f.rN : ℝ) / (D : ℝ)) /
        (2 * ((f.rN : ℝ) / (D : ℝ))) = (xstarNum : ℝ) / ((xstarDen : ℝ) * (S : ℝ)) := by
      have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have hrR : (f.rN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrN.ne'
      simp only [xstarNum, xstarDen]; push_cast
      field_simp [hDR, hrR, hSR.ne']
    have hiff_mid :
        (aN * xstarDen < xstarNum ∧ xstarNum < bN * xstarDen) ↔
          ((aN : ℝ) / (S : ℝ) < ((f.uN : ℝ) / (D : ℝ)) * (1 + (f.rN : ℝ) / (D : ℝ)) /
            (2 * ((f.rN : ℝ) / (D : ℝ))) ∧
          ((f.uN : ℝ) / (D : ℝ)) * (1 + (f.rN : ℝ) / (D : ℝ)) /
            (2 * ((f.rN : ℝ) / (D : ℝ))) < (bN : ℝ) / (S : ℝ)) := by
      rw [hxstar_eq]
      have h1 : (aN : ℝ) / (S : ℝ) < (xstarNum : ℝ) / ((xstarDen : ℝ) * (S : ℝ)) ↔
          (aN : ℝ) * (xstarDen : ℝ) < (xstarNum : ℝ) := by
        rw [div_lt_div_iff₀ hSR (mul_pos hxstarDen_pos hSR)]
        constructor <;> intro h <;> nlinarith
      have h2 : (xstarNum : ℝ) / ((xstarDen : ℝ) * (S : ℝ)) < (bN : ℝ) / (S : ℝ) ↔
          (xstarNum : ℝ) < (bN : ℝ) * (xstarDen : ℝ) := by
        rw [div_lt_div_iff₀ (mul_pos hxstarDen_pos hSR) hSR]
        constructor <;> intro h <;> nlinarith
      rw [h1, h2]
      exact ⟨fun ⟨hl, hr⟩ => ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩,
             fun ⟨hl, hr⟩ => ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩⟩
    unfold RoucheFamily.quadMinPrimal
    dsimp only
    rw [hends_eq]
    by_cases hmid : aN * xstarDen < xstarNum ∧ xstarNum < bN * xstarDen
    · have hdec2 : decide (aN * xstarDen < xstarNum ∧ xstarNum < bN * xstarDen) = true :=
        decide_eq_true hmid
      have hmidR := hiff_mid.mp hmid
      simp only [hdec2, hmidR.1, hmidR.2, and_self, ↓reduceIte, fPrimal_vertex_eq hD hrN hrle hdisc]
      set vNum : ℕ := (D - f.rN) ^ 2 * (f.rN * D - f.uN ^ 2)
      set vDen : ℕ := f.rN * D ^ 3
      have hvDen_pos : 0 < vDen := mul_pos hrN (pow_pos hD 3)
      split_ifs with hcmp
      · have hle_nat : fEnd.toNat * vDen ≤ vNum * endDen := of_decide_eq_true hcmp
        have hle_div : (fEnd.toNat : ℝ) / (endDen : ℝ) ≤ (vNum : ℝ) / (vDen : ℝ) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hendDen_pos) (Nat.cast_pos.mpr hvDen_pos)]
          exact_mod_cast hle_nat
        exact (PosDyadic.divNatLo_le B_BITS fEnd.toNat endDen hendDen_pos).trans (le_min le_rfl hle_div)
      · have hgt_nat : vNum * endDen < fEnd.toNat * vDen := by
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hcmp); omega
        have hle_div : (vNum : ℝ) / (vDen : ℝ) ≤ (fEnd.toNat : ℝ) / (endDen : ℝ) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hvDen_pos) (Nat.cast_pos.mpr hendDen_pos)]
          exact_mod_cast hgt_nat.le
        exact (PosDyadic.divNatLo_le B_BITS vNum vDen hvDen_pos).trans (le_min hle_div le_rfl)
    · have hdec2 : decide (aN * xstarDen < xstarNum ∧ xstarNum < bN * xstarDen) = false :=
        decide_eq_false hmid
      have hnotR : ¬ ((aN : ℝ) / (S : ℝ) < ((f.uN : ℝ) / (D : ℝ)) * (1 + (f.rN : ℝ) / (D : ℝ)) /
            (2 * ((f.rN : ℝ) / (D : ℝ))) ∧
          ((f.uN : ℝ) / (D : ℝ)) * (1 + (f.rN : ℝ) / (D : ℝ)) /
            (2 * ((f.rN : ℝ) / (D : ℝ))) < (bN : ℝ) / (S : ℝ)) :=
        fun h => hmid (hiff_mid.mpr h)
      simp only [hdec2, hnotR, Bool.false_eq_true, ↓reduceIte]
      exact PosDyadic.divNatLo_le B_BITS fEnd.toNat endDen hendDen_pos
  · have hdec1 : decide (0 < fEnd) = false := decide_eq_false hfEnd
    simp [hdec1] at hok

/-- Recursive accumulation across all factors on one interval `[aN / S, bN / S]`.
Returns `(ok, linLo, linHi, remHi, prodLo, qMinLo)`. -/
def primalFactorLoop (D S hN : ℕ) (aN bN mN : ℤ) :
    List IntPrimalFactor → Bool × ℤ × ℤ × ℕ × PosDyadic × PosDyadic
  | [] => (true, 0, 0, 0, PosDyadic.one, PosDyadic.one)
  | f :: rest =>
    let mD := 2 * S
    let fN := fPrimalNum D f.uN f.rN mN mD
    let fpN := fPrimalDerivNum D f.uN f.rN mN mD
    let a_k := fpN.natAbs * hN
    let b_k := fN.toNat
    let okW := decide (0 < fN ∧ 2 * a_k < b_k)
    let linLo1 := intDivFloor ((f.m : ℤ) * fpN * (hN : ℤ) * (E_SCALE : ℤ)) b_k
    let linHi1 := intDivCeil ((f.m : ℤ) * fpN * (hN : ℤ) * (E_SCALE : ℤ)) b_k
    let remDen := 2 * b_k * (b_k - a_k)
    let remHi1 := natDivCeil (f.m * a_k ^ 2 * E_SCALE) remDen
    let fLo1 := PosDyadic.divNatLo B_BITS b_k ((D * mD) ^ 2)
    let prodLo1 := PosDyadic.powLo B_BITS fLo1 f.m
    let minRes := primalFactorMinLo D S aN bN f
    let qMinLo1 := PosDyadic.powLo B_BITS minRes.2 f.m
    let tail := primalFactorLoop D S hN aN bN mN rest
    (okW && minRes.1 && tail.1,
     linLo1 + tail.2.1,
     linHi1 + tail.2.2.1,
     remHi1 + tail.2.2.2.1,
     PosDyadic.mulLo B_BITS prodLo1 tail.2.2.2.2.1,
     PosDyadic.mulLo B_BITS qMinLo1 tail.2.2.2.2.2)

theorem primalFactorLoop_sound {D S : ℕ} (hD : 0 < D) (hS : 0 < S)
    {aN bN : ℤ} (hab : aN < bN)
    (facs : List IntPrimalFactor)
    (hfacs : ∀ f ∈ facs, 0 < f.rN ∧ f.rN ≤ D ∧ f.uN ^ 2 ≤ f.rN * D)
    (hok : (primalFactorLoop D S (bN - aN).toNat aN bN (aN + bN) facs).1 = true) :
    let res := primalFactorLoop D S (bN - aN).toNat aN bN (aN + bN) facs
    let rf := facs.map (IntPrimalFactor.toRoucheFactor D)
    let x₀ : ℝ := ((aN : ℝ) / (S : ℝ) + (bN : ℝ) / (S : ℝ)) / 2
    let h : ℝ := ((bN : ℝ) / (S : ℝ) - (aN : ℝ) / (S : ℝ)) / 2
    (∀ f ∈ rf, |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h < 1 / 2) ∧
    ((res.2.1 : ℝ) / (E_SCALE : ℝ) ≤
        (rf.map (fun f => (f.m : ℝ) * (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀))).sum * h ∧
      (rf.map (fun f => (f.m : ℝ) * (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀))).sum * h ≤
        (res.2.2.1 : ℝ) / (E_SCALE : ℝ)) ∧
    ((rf.map (fun f =>
        let W := |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h
        (f.m : ℝ) * (W ^ 2 / (2 * (1 - W))))).sum ≤ (res.2.2.2.1 : ℝ) / (E_SCALE : ℝ)) ∧
    (res.2.2.2.2.1.val ≤ (rf.map (fun f => fPrimal f.u f.r x₀ ^ f.m)).prod) ∧
    (∀ x ∈ Set.Icc ((aN : ℝ) / (S : ℝ)) ((bN : ℝ) / (S : ℝ)),
      res.2.2.2.2.2.val ≤ (rf.map (fun f => fPrimal f.u f.r x ^ f.m)).prod) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hES_pos : (0 : ℝ) < (E_SCALE : ℝ) := Nat.cast_pos.mpr E_SCALE_pos
  set hN := (bN - aN).toNat
  set mN := aN + bN
  set mD := 2 * S
  have hmD_pos : 0 < mD := by omega
  have hhN_cast : (hN : ℝ) = (bN : ℝ) - (aN : ℝ) := by
    have : (hN : ℤ) = bN - aN := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hx₀_eq : ((aN : ℝ) / (S : ℝ) + (bN : ℝ) / (S : ℝ)) / 2 = (mN : ℝ) / (mD : ℝ) := by
    simp only [mN, mD]; push_cast; field_simp [hSR.ne']
  have hh_eq : ((bN : ℝ) / (S : ℝ) - (aN : ℝ) / (S : ℝ)) / 2 = (hN : ℝ) / (mD : ℝ) := by
    rw [hhN_cast]; simp only [mD]; push_cast; field_simp [hSR.ne']
  induction facs with
  | nil =>
    simp [primalFactorLoop]
  | cons f rest ih =>
    simp only [primalFactorLoop, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hokW, hokMin⟩, hokTail⟩
    obtain ⟨hrN, hrle, hdisc⟩ := hfacs f (by simp)
    have hrest := ih (fun g hg => hfacs g (by simp [hg])) hokTail
    rcases hrest with ⟨hW_rest, ⟨hlinLo_rest, hlinHi_rest⟩, hrem_rest, hprod_rest, hqmin_rest⟩
    have hW_int : 0 < fPrimalNum D f.uN f.rN mN mD ∧
        2 * ((fPrimalDerivNum D f.uN f.rN mN mD).natAbs * hN) < (fPrimalNum D f.uN f.rN mN mD).toNat :=
      of_decide_eq_true hokW
    set fN := fPrimalNum D f.uN f.rN mN mD
    set fpN := fPrimalDerivNum D f.uN f.rN mN mD
    set a_k := fpN.natAbs * hN
    set b_k := fN.toNat
    have hb_pos : 0 < b_k := by omega
    have hb_cast : (b_k : ℝ) = (fN : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hW_int.1.le
    have hratio : (fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
        fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))) *
        ((hN : ℝ) / (mD : ℝ)) = (fpN : ℝ) * (hN : ℝ) / (b_k : ℝ) := by
      rw [hb_cast]
      exact fPrimal_ratio_mul_h hD hmD_pos mN hW_int.1.ne'
    have hW_eq : |fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
        fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))| *
        ((hN : ℝ) / (mD : ℝ)) = (a_k : ℝ) / (b_k : ℝ) := by
      have hh_nn : 0 ≤ (hN : ℝ) / (mD : ℝ) := by positivity
      calc |fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
              fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))| *
              ((hN : ℝ) / (mD : ℝ))
          = |(fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
              fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))) *
              ((hN : ℝ) / (mD : ℝ))| := by rw [abs_mul, abs_of_nonneg hh_nn]
        _ = |(fpN : ℝ) * (hN : ℝ) / (b_k : ℝ)| := by rw [hratio]
        _ = (a_k : ℝ) / (b_k : ℝ) := by
            rw [abs_div, abs_mul, abs_of_nonneg (a := (hN : ℝ)) (Nat.cast_nonneg hN),
              abs_of_pos (a := (b_k : ℝ)) (Nat.cast_pos.mpr hb_pos)]
            have hfp_abs : |(fpN : ℝ)| = (fpN.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [hfp_abs]
            simp only [a_k, Nat.cast_mul]
    have hW1_lt : |fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
        fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))| *
        ((hN : ℝ) / (mD : ℝ)) < 1 / 2 := by
      rw [hW_eq, div_lt_div_iff₀ (Nat.cast_pos.mpr hb_pos) (by norm_num)]
      have : (2 * a_k : ℕ) < b_k := hW_int.2
      have hcast : (2 : ℝ) * (a_k : ℝ) < (b_k : ℝ) := by exact_mod_cast this
      linarith
    have hlinLo1 : (intDivFloor ((f.m : ℤ) * fpN * (hN : ℤ) * (E_SCALE : ℤ)) b_k : ℝ) / (E_SCALE : ℝ) ≤
        (f.m : ℝ) * ((fpN : ℝ) * (hN : ℝ) / (b_k : ℝ)) := by
      have h1 := intDivFloor_le ((f.m : ℤ) * fpN * (hN : ℤ) * (E_SCALE : ℤ)) hb_pos
      have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
      refine hdiv.trans_eq ?_
      push_cast
      field_simp [hES_pos.ne', (Nat.cast_pos.mpr hb_pos).ne']
    have hlinHi1 : (f.m : ℝ) * ((fpN : ℝ) * (hN : ℝ) / (b_k : ℝ)) ≤
        (intDivCeil ((f.m : ℤ) * fpN * (hN : ℤ) * (E_SCALE : ℤ)) b_k : ℝ) / (E_SCALE : ℝ) := by
      have h1 := le_intDivCeil ((f.m : ℤ) * fpN * (hN : ℤ) * (E_SCALE : ℤ)) hb_pos
      have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
      refine Eq.trans_le ?_ hdiv
      push_cast
      field_simp [hES_pos.ne', (Nat.cast_pos.mpr hb_pos).ne']
    have hremDen_pos : 0 < 2 * b_k * (b_k - a_k) := by
      have : a_k < b_k := by omega
      exact mul_pos (mul_pos two_pos hb_pos) (by omega)
    have hrem1 : (f.m : ℝ) * (((a_k : ℝ) / (b_k : ℝ)) ^ 2 / (2 * (1 - (a_k : ℝ) / (b_k : ℝ)))) ≤
        (natDivCeil (f.m * a_k ^ 2 * E_SCALE) (2 * b_k * (b_k - a_k)) : ℝ) / (E_SCALE : ℝ) := by
      have h1 := le_natDivCeil (f.m * a_k ^ 2 * E_SCALE) hremDen_pos
      have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
      refine Eq.trans_le ?_ hdiv
      have hle_ab : a_k ≤ b_k := by omega
      have hsub_ne : (b_k : ℝ) - (a_k : ℝ) ≠ 0 := by
        have : (a_k : ℝ) < (b_k : ℝ) := by exact_mod_cast (show a_k < b_k by omega)
        linarith
      have hcast_den : ((2 * b_k * (b_k - a_k) : ℕ) : ℝ) = 2 * (b_k : ℝ) * ((b_k : ℝ) - (a_k : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle_ab]
      rw [hcast_den]
      push_cast
      field_simp [hES_pos.ne', (Nat.cast_pos.mpr hb_pos).ne', hsub_ne]
    have hprod1 : (PosDyadic.powLo B_BITS (PosDyadic.divNatLo B_BITS b_k ((D * mD) ^ 2)) f.m).val ≤
        fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) ^ f.m := by
      have hbase : (PosDyadic.divNatLo B_BITS b_k ((D * mD) ^ 2)).val ≤
          fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) := by
        rw [fPrimal_eq_num_div hD hmD_pos mN, ← hb_cast]
        have hden_pos : 0 < (D * mD) ^ 2 := pow_pos (mul_pos hD hmD_pos) 2
        simpa [Nat.cast_pow] using PosDyadic.divNatLo_le B_BITS b_k ((D * mD) ^ 2) hden_pos
      exact (PosDyadic.powLo_le B_BITS _ f.m).trans
        (pow_le_pow_left₀ (PosDyadic.val_nonneg _) hbase f.m)
    have hqmin1 : ∀ x ∈ Set.Icc ((aN : ℝ) / (S : ℝ)) ((bN : ℝ) / (S : ℝ)),
        (PosDyadic.powLo B_BITS (primalFactorMinLo D S aN bN f).2 f.m).val ≤
          fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) x ^ f.m := by
      intro x hx
      have hbase := (primalFactorMinLo_sound hD hS hrN hrle hdisc hokMin).trans
        (RoucheFamily.quadMinPrimal_le (div_pos (Nat.cast_pos.mpr hrN) (Nat.cast_pos.mpr hD)) hx)
      exact (PosDyadic.powLo_le B_BITS _ f.m).trans
        (pow_le_pow_left₀ (PosDyadic.val_nonneg _) hbase f.m)
    -- Assemble the 5 conjuncts
    dsimp only
    rw [hx₀_eq] at hW_rest hlinLo_rest hlinHi_rest hrem_rest hprod_rest ⊢
    rw [hh_eq] at hW_rest hlinLo_rest hlinHi_rest hrem_rest ⊢
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.map_cons, List.mem_cons] at hg
      rcases hg with rfl | hg'
      · exact hW1_lt
      · exact hW_rest g hg'
    · simp only [primalFactorLoop, List.map_cons, List.sum_cons, Int.cast_add, add_mul, add_div]
      have hterm1 : (f.m : ℝ) *
          (fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
            fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))) *
          ((hN : ℝ) / (mD : ℝ)) = (f.m : ℝ) * ((fpN : ℝ) * (hN : ℝ) / (b_k : ℝ)) := by
        rw [mul_assoc, hratio]
      change _ ≤ (f.m : ℝ) *
          (fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
            fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))) *
          ((hN : ℝ) / (mD : ℝ)) + _
      rw [hterm1]
      exact add_le_add hlinLo1 hlinLo_rest
    · simp only [primalFactorLoop, List.map_cons, List.sum_cons, Int.cast_add, add_mul, add_div]
      have hterm1 : (f.m : ℝ) *
          (fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
            fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))) *
          ((hN : ℝ) / (mD : ℝ)) = (f.m : ℝ) * ((fpN : ℝ) * (hN : ℝ) / (b_k : ℝ)) := by
        rw [mul_assoc, hratio]
      change (f.m : ℝ) *
          (fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
            fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))) *
          ((hN : ℝ) / (mD : ℝ)) + _ ≤ _
      rw [hterm1]
      exact add_le_add hlinHi1 hlinHi_rest
    · simp only [primalFactorLoop, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      change (f.m : ℝ) *
          ((|fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
              fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))| *
            ((hN : ℝ) / (mD : ℝ))) ^ 2 /
            (2 * (1 - |fPrimalDeriv ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ)) /
              fPrimal ((f.uN : ℝ) / (D : ℝ)) ((f.rN : ℝ) / (D : ℝ)) ((mN : ℝ) / (mD : ℝ))| *
            ((hN : ℝ) / (mD : ℝ))))) + _ ≤ _
      rw [hW_eq]
      exact add_le_add hrem1 hrem_rest
    · simp only [primalFactorLoop, List.map_cons, List.prod_cons]
      exact (PosDyadic.mulLo_le B_BITS _ _).trans
        (mul_le_mul hprod1 hprod_rest (PosDyadic.val_nonneg _)
          ((PosDyadic.val_nonneg _).trans hprod1))
    · intro x hx
      simp only [primalFactorLoop, List.map_cons, List.prod_cons]
      exact (PosDyadic.mulLo_le B_BITS _ _).trans
        (mul_le_mul (hqmin1 x hx) (hqmin_rest x hx) (PosDyadic.val_nonneg _)
          ((PosDyadic.val_nonneg _).trans (hqmin1 x hx)))

/-- Full pure-kernel interval checker on `[aN / S, bN / S]` certifying both Condition (1)
and `q_min_lo` simultaneously. -/
def primalCheckInterval (D γN γD tN tD S : ℕ) (facs : List IntPrimalFactor)
    (rhsHi qMinSqHi : PosDyadic) (aN bN : ℤ) : Bool :=
  if decide (aN < bN) then
    let mN := aN + bN
    let mD := 2 * S
    let hN := (bN - aN).toNat
    let res := primalFactorLoop D S hN aN bN mN facs
    if res.1 then
      let gLo0 := intDivFloor (2 * (γN : ℤ) * (hN : ℤ) * (E_SCALE : ℤ)) (γD * mD)
      let gHi0 := intDivCeil (2 * (γN : ℤ) * (hN : ℤ) * (E_SCALE : ℤ)) (γD * mD)
      let linLo := gLo0 + res.2.1
      let linHi := gHi0 + res.2.2.1
      let E_hi : ℕ := max linLo.natAbs linHi.natAbs + res.2.2.2.1
      let t2Lo := intDivFloor (2 * (tN : ℤ) * (E_SCALE : ℤ)) tD
      let g2Lo := intDivFloor (2 * (γN : ℤ) * mN * (E_SCALE : ℤ)) (γD * mD)
      let Z_lo : ℤ := t2Lo + g2Lo - (E_hi : ℤ)
      let expLo := expRatLo B_BITS K_EXP Z_lo E_SCALE
      let lhsLo := PosDyadic.mulLo B_BITS res.2.2.2.2.1 expLo
      PosDyadic.leCheck rhsHi lhsLo && PosDyadic.leCheck qMinSqHi res.2.2.2.2.2
    else false
  else false

theorem primalCheckInterval_sound
    {D γN γD tN tD S : ℕ} (hD : 0 < D) (hγD : 0 < γD) (htD : 0 < tD) (hS : 0 < S)
    {facs : List IntPrimalFactor} {F : RoucheFamily}
    (hF_facs : F.factors = facs.map (IntPrimalFactor.toRoucheFactor D))
    (hF_γ : F.γ = (γN : ℝ) / (γD : ℝ))
    (hF_t : F.t = (tN : ℝ) / (tD : ℝ))
    (hfacs : ∀ f ∈ facs, 0 < f.rN ∧ f.rN ≤ D ∧ f.uN ^ 2 ≤ f.rN * D)
    {rhsHi qMinSqHi : PosDyadic}
    (hrhs : ((1 + F.η) * F.Q1) ^ 2 ≤ rhsHi.val)
    {q_min_lo : ℝ} (hqmin_sq : q_min_lo ^ 2 ≤ qMinSqHi.val)
    {aN bN : ℤ}
    (hchk : primalCheckInterval D γN γD tN tD S facs rhsHi qMinSqHi aN bN = true) :
    ∀ x ∈ Set.Icc ((aN : ℝ) / (S : ℝ)) ((bN : ℝ) / (S : ℝ)),
      ((1 + F.η) * F.Q1) ^ 2 ≤
        (F.factors.map (fun f => fPrimal f.u f.r x ^ f.m)).prod * Real.exp (2 * (F.t + F.γ * x)) ∧
      q_min_lo ^ 2 ≤ (F.factors.map (fun f => fPrimal f.u f.r x ^ f.m)).prod := by
  unfold primalCheckInterval at hchk
  by_cases hab : aN < bN
  · have hdec : decide (aN < bN) = true := decide_eq_true hab
    simp only [hdec, ↓reduceIte] at hchk
    set mN := aN + bN
    set mD := 2 * S
    set hN := (bN - aN).toNat
    set res := primalFactorLoop D S hN aN bN mN facs
    by_cases hres1 : res.1 = true
    · simp only [hres1, ↓reduceIte, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hcond_ok, hqmin_ok⟩
      have hloop := primalFactorLoop_sound hD hS hab facs hfacs hres1
      rcases hloop with ⟨hW, ⟨hlinLo, hlinHi⟩, hrem, hprod, hqmin⟩
      rw [← hF_facs] at hW hlinLo hlinHi hrem hprod hqmin
      have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
      have hES_pos : (0 : ℝ) < (E_SCALE : ℝ) := Nat.cast_pos.mpr E_SCALE_pos
      have hmD_pos : 0 < mD := by omega
      have hγDmD_pos : 0 < γD * mD := mul_pos hγD hmD_pos
      have habR : (aN : ℝ) / (S : ℝ) < (bN : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hab) hSR
      set x₀ : ℝ := ((aN : ℝ) / (S : ℝ) + (bN : ℝ) / (S : ℝ)) / 2
      set h : ℝ := ((bN : ℝ) / (S : ℝ) - (aN : ℝ) / (S : ℝ)) / 2
      have hhN_cast : (hN : ℝ) = (bN : ℝ) - (aN : ℝ) := by
        have : (hN : ℤ) = bN - aN := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hx₀_eq : x₀ = (mN : ℝ) / (mD : ℝ) := by
        simp only [x₀, mN, mD]; push_cast; field_simp [hSR.ne']
      have hh_eq : h = (hN : ℝ) / (mD : ℝ) := by
        simp only [h, mD]; rw [hhN_cast]; push_cast; field_simp [hSR.ne']
      have hh_pos : 0 < h := by simp only [h]; linarith
      set gLo0 := intDivFloor (2 * (γN : ℤ) * (hN : ℤ) * (E_SCALE : ℤ)) (γD * mD)
      set gHi0 := intDivCeil (2 * (γN : ℤ) * (hN : ℤ) * (E_SCALE : ℤ)) (γD * mD)
      have hgLo0 : (gLo0 : ℝ) / (E_SCALE : ℝ) ≤ 2 * F.γ * h := by
        have h1 := intDivFloor_le (2 * (γN : ℤ) * (hN : ℤ) * (E_SCALE : ℤ)) hγDmD_pos
        have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
        refine hdiv.trans_eq ?_
        rw [hF_γ, hh_eq]; push_cast
        field_simp [hES_pos.ne', (Nat.cast_pos.mpr hγD).ne', (Nat.cast_pos.mpr hmD_pos).ne']
      have hgHi0 : 2 * F.γ * h ≤ (gHi0 : ℝ) / (E_SCALE : ℝ) := by
        have h1 := le_intDivCeil (2 * (γN : ℤ) * (hN : ℤ) * (E_SCALE : ℤ)) hγDmD_pos
        have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
        refine Eq.trans_le ?_ hdiv
        rw [hF_γ, hh_eq]; push_cast
        field_simp [hES_pos.ne', (Nat.cast_pos.mpr hγD).ne', (Nat.cast_pos.mpr hmD_pos).ne']
      set S_lin := 2 * F.γ + (F.factors.map (fun f => (f.m : ℝ) *
          (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀))).sum
      have hS_lo : ((gLo0 + res.2.1 : ℤ) : ℝ) / (E_SCALE : ℝ) ≤ S_lin * h := by
        simp only [S_lin, add_mul, Int.cast_add, add_div]
        exact add_le_add hgLo0 hlinLo
      have hS_hi : S_lin * h ≤ ((gHi0 + res.2.2.1 : ℤ) : ℝ) / (E_SCALE : ℝ) := by
        simp only [S_lin, add_mul, Int.cast_add, add_div]
        exact add_le_add hgHi0 hlinHi
      have hS_abs : |S_lin| * h ≤
          ((max (gLo0 + res.2.1).natAbs (gHi0 + res.2.2.1).natAbs : ℕ) : ℝ) / (E_SCALE : ℝ) := by
        have habs : |S_lin * h| = |S_lin| * h := by rw [abs_mul, abs_of_pos hh_pos]
        rw [← habs]
        exact abs_le_max_natAbs_div hES_pos hS_lo hS_hi
      set E_hi : ℕ := max (gLo0 + res.2.1).natAbs (gHi0 + res.2.2.1).natAbs + res.2.2.2.1
      set E_exact := |S_lin| * h + (F.factors.map (fun f =>
          let W := |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h
          (f.m : ℝ) * (W ^ 2 / (2 * (1 - W))))).sum
      have hE_le : E_exact ≤ (E_hi : ℝ) / (E_SCALE : ℝ) := by
        simp only [E_exact, E_hi, Nat.cast_add, add_div]
        exact add_le_add hS_abs hrem
      set t2Lo := intDivFloor (2 * (tN : ℤ) * (E_SCALE : ℤ)) tD
      set g2Lo := intDivFloor (2 * (γN : ℤ) * mN * (E_SCALE : ℤ)) (γD * mD)
      have ht2Lo : (t2Lo : ℝ) / (E_SCALE : ℝ) ≤ 2 * F.t := by
        have h1 := intDivFloor_le (2 * (tN : ℤ) * (E_SCALE : ℤ)) htD
        have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
        refine hdiv.trans_eq ?_
        rw [hF_t]; push_cast
        field_simp [hES_pos.ne', (Nat.cast_pos.mpr htD).ne']
      have hg2Lo : (g2Lo : ℝ) / (E_SCALE : ℝ) ≤ 2 * F.γ * x₀ := by
        have h1 := intDivFloor_le (2 * (γN : ℤ) * mN * (E_SCALE : ℤ)) hγDmD_pos
        have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
        refine hdiv.trans_eq ?_
        rw [hF_γ, hx₀_eq]; push_cast
        field_simp [hES_pos.ne', (Nat.cast_pos.mpr hγD).ne', (Nat.cast_pos.mpr hmD_pos).ne']
      set Z_lo : ℤ := t2Lo + g2Lo - (E_hi : ℤ)
      have hZ_le : (Z_lo : ℝ) / (E_SCALE : ℝ) ≤ 2 * (F.t + F.γ * x₀) - E_exact := by
        have hEq : (Z_lo : ℝ) / (E_SCALE : ℝ) =
            (t2Lo : ℝ) / (E_SCALE : ℝ) + (g2Lo : ℝ) / (E_SCALE : ℝ) - (E_hi : ℝ) / (E_SCALE : ℝ) := by
          simp only [Z_lo, Int.cast_sub, Int.cast_add, Int.cast_natCast]; ring
        rw [hEq]
        linarith
      have hexp_le : (expRatLo B_BITS K_EXP Z_lo E_SCALE).val ≤
          Real.exp (2 * (F.t + F.γ * x₀) - E_exact) :=
        (expRatLo_le B_BITS K_EXP_pos Z_lo E_SCALE_pos).trans (Real.exp_le_exp.mpr hZ_le)
      have hlhs_le : (PosDyadic.mulLo B_BITS res.2.2.2.2.1 (expRatLo B_BITS K_EXP Z_lo E_SCALE)).val ≤
          (F.factors.map (fun f => fPrimal f.u f.r x₀ ^ f.m)).prod *
            Real.exp (2 * (F.t + F.γ * x₀) - E_exact) :=
        (PosDyadic.mulLo_le B_BITS _ _).trans
          (mul_le_mul hprod hexp_le (PosDyadic.val_nonneg _) (by
            have := PosDyadic.val_nonneg res.2.2.2.2.1; linarith))
      have hcond_step : ((1 + F.η) * F.Q1) ^ 2 ≤
          (F.factors.map (fun f => fPrimal f.u f.r x₀ ^ f.m)).prod *
            Real.exp (2 * (F.t + F.γ * x₀) - E_exact) :=
        hrhs.trans ((PosDyadic.val_le_of_leCheck hcond_ok).trans hlhs_le)
      have hlem26 := F.lemma_2_6_primal_interval habR hW
      intro x hx
      refine ⟨hcond_step.trans (hlem26 x hx), ?_⟩
      exact hqmin_sq.trans ((PosDyadic.val_le_of_leCheck hqmin_ok).trans (hqmin x hx))
    · simp [hres1] at hchk
  · have hdec : decide (aN < bN) = false := decide_eq_false hab
    simp [hdec] at hchk

/-- Master soundness theorem for a complete primal partition of `[-1, 1]`. -/
theorem primalCheckAll_sound
    {D γN γD tN tD S : ℕ} (hD : 0 < D) (hγD : 0 < γD) (htD : 0 < tD) (hS : 0 < S)
    {facs : List IntPrimalFactor} {F : RoucheFamily}
    (hF_facs : F.factors = facs.map (IntPrimalFactor.toRoucheFactor D))
    (hF_γ : F.γ = (γN : ℝ) / (γD : ℝ))
    (hF_t : F.t = (tN : ℝ) / (tD : ℝ))
    (hfacs : ∀ f ∈ facs, 0 < f.rN ∧ f.rN ≤ D ∧ f.uN ^ 2 ≤ f.rN * D)
    {rhsHi qMinSqHi : PosDyadic}
    (hrhs : ((1 + F.η) * F.Q1) ^ 2 ≤ rhsHi.val)
    {q_min_lo : ℝ} (hqmin_pos : 0 < q_min_lo) (hqmin_sq : q_min_lo ^ 2 ≤ qMinSqHi.val)
    {a b : ℤ} {rest : List ℤ}
    (ha_eq : a = -(S : ℤ))
    (hlast_eq : rest.getLastD b = (S : ℤ))
    (hchk : checkIntervalList (primalCheckInterval D γN γD tN tD S facs rhsHi qMinSqHi) (a :: b :: rest) = true) :
    (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ((1 + F.η) * F.Q1) ^ 2 ≤
        ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 *
          Real.exp (2 * (F.t + F.γ * Real.cos θ))) ∧
    (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      q_min_lo ≤ ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖) := by
  have hcov := forall_Icc_of_endpoint_list (f := fun p : ℤ => (p : ℝ) / (S : ℝ))
    (primalCheckInterval D γN γD tN tD S facs rhsHi qMinSqHi)
    (fun p q hpq => primalCheckInterval_sound hD hγD htD hS hF_facs hF_γ hF_t hfacs hrhs hqmin_sq hpq)
    a b rest hchk
  have hSR : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hfa : (a : ℝ) / (S : ℝ) = -1 := by rw [ha_eq, Int.cast_neg, Int.cast_natCast, neg_div, div_self hSR]
  have hfb : ((rest.getLastD b : ℤ) : ℝ) / (S : ℝ) = 1 := by rw [hlast_eq, Int.cast_natCast, div_self hSR]
  rw [hfa, hfb] at hcov
  have hQgeom := F.lemma_2_1_Q_geom.2.1
  constructor
  · intro θ _
    rw [(hQgeom θ).1]
    exact (hcov (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).1
  · intro θ _
    have hsq := (hcov (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).2
    rw [← (hQgeom θ).1] at hsq
    nlinarith [norm_nonneg (F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))), hqmin_pos]

/-! ## Section 4: Exact Integer Polynomial Certification of `M_Q'` -/

/-- Exact `ℓ^1`-norm of the derivative of an integer polynomial list. -/
def listDerivL1Aux (j : ℕ) : List ℤ → ℕ
  | [] => 0
  | c :: cs => j * c.natAbs + listDerivL1Aux (j + 1) cs

def listDerivL1 : List ℤ → ℕ
  | [] => 0
  | _ :: cs => listDerivL1Aux 1 cs

private theorem listDerivL1Aux_eq_sum (l : List ℤ) (j₀ : ℕ) :
    (listDerivL1Aux j₀ l : ℝ) =
      ∑ k ∈ Finset.range l.length, ((j₀ + k : ℕ) : ℝ) * ‖((l.getD k 0 : ℤ) : ℂ)‖ := by
  induction l generalizing j₀ with
  | nil => simp [listDerivL1Aux]
  | cons c cs ih =>
    simp only [listDerivL1Aux, List.length_cons, Nat.cast_add, Nat.cast_mul,
      Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
    rw [ih (j₀ + 1)]
    have hc_norm : ‖(c : ℂ)‖ = (c.natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hc_norm, add_comm]
    have h0 : ((j₀ : ℝ) + (0 : ℕ)) * (c.natAbs : ℝ) = (j₀ : ℝ) * (c.natAbs : ℝ) := by simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring

theorem listDerivL1_eq_sum_range (l : List ℤ) (d : ℕ)
    (hvanish : ∀ j : ℕ, d ≤ j → (polyOfIntList l).coeff (j + 1) = 0) :
    ∑ j ∈ Finset.range d, ((j + 1 : ℕ) : ℝ) * ‖(polyOfIntList l).coeff (j + 1)‖ =
      (listDerivL1 l : ℝ) := by
  cases l with
  | nil =>
    simp [listDerivL1, polyOfIntList]
  | cons c₀ cs =>
    have hcs := listDerivL1Aux_eq_sum cs 1
    simp only [listDerivL1]
    have hcoeff_eq : ∀ j : ℕ, (polyOfIntList (c₀ :: cs)).coeff (j + 1) = ((cs.getD j 0 : ℤ) : ℂ) := by
      intro j
      rw [polyOfIntList_coeff, List.getD_cons_succ]
    have hsum_cs : (listDerivL1Aux 1 cs : ℝ) =
        ∑ j ∈ Finset.range cs.length, ((j + 1 : ℕ) : ℝ) * ‖(polyOfIntList (c₀ :: cs)).coeff (j + 1)‖ := by
      rw [hcs]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoeff_eq j, add_comm 1 j]
    rw [hsum_cs]
    -- Compare range d and range cs.length; all terms above d and above cs.length vanish
    have hvan_cs : ∀ j : ℕ, cs.length ≤ j → (polyOfIntList (c₀ :: cs)).coeff (j + 1) = 0 := by
      intro j hj
      rw [hcoeff_eq j]
      have hnone : cs[j]? = none := List.getElem?_eq_none hj
      simp [List.getD, hnone]
    set N := max d cs.length
    have h1 : ∑ j ∈ Finset.range d, ((j + 1 : ℕ) : ℝ) * ‖(polyOfIntList (c₀ :: cs)).coeff (j + 1)‖ =
        ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * ‖(polyOfIntList (c₀ :: cs)).coeff (j + 1)‖ := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left d cs.length)) ?_
      intro j _ hjnot
      have hge : d ≤ j := by simp only [Finset.mem_range, not_lt] at hjnot; exact hjnot
      rw [hvanish j hge, norm_zero, mul_zero]
    have h2 : ∑ j ∈ Finset.range cs.length, ((j + 1 : ℕ) : ℝ) * ‖(polyOfIntList (c₀ :: cs)).coeff (j + 1)‖ =
        ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * ‖(polyOfIntList (c₀ :: cs)).coeff (j + 1)‖ := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right d cs.length)) ?_
      intro j _ hjnot
      have hge : cs.length ≤ j := by simp only [Finset.mem_range, not_lt] at hjnot; exact hjnot
      rw [hvan_cs j hge, norm_zero, mul_zero]
    rw [h1, h2]

/-- Tail-recursive integer list addition for shallow kernel reduction. -/
def polyAddTR : List ℤ → List ℤ → List ℤ → List ℤ
  | [], ys, acc => acc.reverse ++ ys
  | xs, [], acc => acc.reverse ++ xs
  | x :: xs, y :: ys, acc => polyAddTR xs ys ((x + y) :: acc)

private theorem polyAddTR_eq (xs ys acc : List ℤ) :
    polyAddTR xs ys acc = acc.reverse ++ intPolyAdd xs ys := by
  induction xs generalizing ys acc with
  | nil => simp [polyAddTR, intPolyAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAddTR, intPolyAdd]
    | cons y ys =>
      simp only [polyAddTR, intPolyAdd, ih, List.reverse_cons, List.append_assoc,
        List.singleton_append]

/-- Shallow-depth integer list multiplication using `polyAddTR`. -/
def polyMulTR (xs ys : List ℤ) : List ℤ :=
  xs.foldr (fun x acc => polyAddTR (ys.map (x * ·)) (0 :: acc) []) []

private theorem polyMulTR_eq (xs ys : List ℤ) : polyMulTR xs ys = intPolyMul xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [polyMulTR, List.foldr_cons, intPolyMul] at ih ⊢
    rw [ih, polyAddTR_eq, List.reverse_nil, List.nil_append]

theorem polyOfIntList_polyMulTR (xs ys : List ℤ) :
    polyOfIntList (polyMulTR xs ys) = polyOfIntList xs * polyOfIntList ys := by
  rw [polyMulTR_eq]
  exact polyOfIntList_mul xs ys

/-- Binary exponentiation of an integer polynomial list (structurally recursive on `fuel`). -/
def intPolyPowBinAux (xs : List ℤ) : ℕ → ℕ → List ℤ
  | 0, m => intPolyPow xs m
  | fuel + 1, m =>
    if m = 0 then [1]
    else if m = 1 then xs
    else
      let half := intPolyPowBinAux xs fuel (m / 2)
      let sq := polyMulTR half half
      if m % 2 = 0 then sq else polyMulTR xs sq

/-- Binary exponentiation `xs^m` with `O(log m)` kernel recursion depth. -/
def intPolyPowBin (xs : List ℤ) (m : ℕ) : List ℤ :=
  intPolyPowBinAux xs (PosDyadic.bitLog m + 1) m

private theorem polyOfIntList_powBinAux (xs : List ℤ) (fuel m : ℕ) :
    polyOfIntList (intPolyPowBinAux xs fuel m) = (polyOfIntList xs) ^ m := by
  induction fuel generalizing m with
  | zero => exact polyOfIntList_pow xs m
  | succ f ih =>
    unfold intPolyPowBinAux
    dsimp only
    split_ifs with h0 h1 heven
    · simp [h0, polyOfIntList]
    · simp [h1]
    · have h2 : m / 2 + m / 2 = m := by omega
      rw [polyOfIntList_polyMulTR, ih (m / 2), ← pow_add, h2]
    · have h2 : m / 2 + m / 2 + 1 = m := by omega
      rw [polyOfIntList_polyMulTR, polyOfIntList_polyMulTR, ih (m / 2), ← pow_add, ← pow_succ', h2]

theorem polyOfIntList_powBin (xs : List ℤ) (m : ℕ) :
    polyOfIntList (intPolyPowBin xs m) = (polyOfIntList xs) ^ m :=
  polyOfIntList_powBinAux xs (PosDyadic.bitLog m + 1) m

/-- Construct the exact integer polynomial `D^M * Q(z)` using binary powering,
putting the shorter tail polynomial on the left of `polyMulTR` for shallow kernel reduction. -/
def buildQInt (D : ℕ) : List IntPrimalFactor → List ℤ
  | [] => [1]
  | f :: rest =>
    polyMulTR (buildQInt D rest) (intPolyPowBin [(f.rN : ℤ), -(2 * (f.uN : ℤ)), (D : ℤ)] f.m)

theorem polyOfIntList_buildQInt {D : ℕ} (hD : 0 < D) (facs : List IntPrimalFactor) :
    polyOfIntList (buildQInt D facs) =
      C ((D : ℂ) ^ (facs.map (·.m)).sum) *
        (facs.map (fun f =>
          (X ^ 2 - C ((2 * ((f.uN : ℝ) / (D : ℝ)) : ℝ) : ℂ) * X +
            C (((f.rN : ℝ) / (D : ℝ)) : ℂ)) ^ f.m)).prod := by
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  induction facs with
  | nil => simp [buildQInt, polyOfIntList]
  | cons f rest ih =>
    simp only [buildQInt, List.map_cons, List.sum_cons, List.prod_cons,
      polyOfIntList_polyMulTR, polyOfIntList_powBin, ih, pow_add, map_mul]
    have hquad : polyOfIntList [(f.rN : ℤ), -(2 * (f.uN : ℤ)), (D : ℤ)] =
        C (D : ℂ) * (X ^ 2 - C ((2 * ((f.uN : ℝ) / (D : ℝ)) : ℝ) : ℂ) * X +
          C (((f.rN : ℝ) / (D : ℝ)) : ℂ)) := by
      have h1 : (D : ℂ) * ((2 * ((f.uN : ℝ) / (D : ℝ)) : ℝ) : ℂ) = 2 * (f.uN : ℂ) := by
        push_cast; field_simp [hDC]
      have h2 : (D : ℂ) * (((f.rN : ℝ) / (D : ℝ)) : ℂ) = (f.rN : ℂ) := by
        push_cast; field_simp [hDC]
      have hC1 : C (D : ℂ) * C ((2 * ((f.uN : ℝ) / (D : ℝ)) : ℝ) : ℂ) = C (2 * (f.uN : ℂ)) := by
        rw [← map_mul, h1]
      have hC2 : C (D : ℂ) * C (((f.rN : ℝ) / (D : ℝ)) : ℂ) = C (f.rN : ℂ) := by
        rw [← map_mul, h2]
      simp only [polyOfIntList, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        map_neg]
      calc C (f.rN : ℂ) + X * (-C (2 * (f.uN : ℂ)) + X * (C (D : ℂ) + X * 0))
          = C (D : ℂ) * X ^ 2 - (C (D : ℂ) * C ((2 * ((f.uN : ℝ) / (D : ℝ)) : ℝ) : ℂ)) * X +
              C (D : ℂ) * C (((f.rN : ℝ) / (D : ℝ)) : ℂ) := by rw [hC1, hC2]; ring
        _ = C (D : ℂ) * (X ^ 2 - C ((2 * ((f.uN : ℝ) / (D : ℝ)) : ℝ) : ℂ) * X +
              C (((f.rN : ℝ) / (D : ℝ)) : ℂ)) := by ring
    rw [hquad, mul_pow, ← map_pow]
    ring

theorem M_Q'_eq_listDerivL1 {D : ℕ} (hD : 0 < D) (facs : List IntPrimalFactor) (F : RoucheFamily)
    (hF_facs : F.factors = facs.map (IntPrimalFactor.toRoucheFactor D)) :
    F.M_Q' = (listDerivL1 (buildQInt D facs) : ℝ) / (D : ℝ) ^ F.M := by
  have hM_eq : F.M = (facs.map (·.m)).sum := by
    simp only [RoucheFamily.M, hF_facs, List.map_map]; rfl
  have hQ_eq : polyOfIntList (buildQInt D facs) = C ((D : ℂ) ^ F.M) * F.Q := by
    rw [hM_eq, polyOfIntList_buildQInt hD facs]
    congr 1
    simp only [RoucheFamily.Q, hF_facs, List.map_map]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp [IntPrimalFactor.toRoucheFactor]
  have hvanish : ∀ j : ℕ, 2 * F.M ≤ j → (polyOfIntList (buildQInt D facs)).coeff (j + 1) = 0 := by
    intro j hj
    rw [hQ_eq, Polynomial.coeff_C_mul]
    have hgt : F.Q.natDegree < j + 1 := by rw [F.Q_natDegree]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  have hsum := listDerivL1_eq_sum_range (buildQInt D facs) (2 * F.M) hvanish
  have hDM_pos : (0 : ℝ) < (D : ℝ) ^ F.M := pow_pos (Nat.cast_pos.mpr hD) F.M
  rw [eq_div_iff hDM_pos.ne', ← hsum]
  unfold RoucheFamily.M_Q'
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hQ_eq, Polynomial.coeff_C_mul, norm_mul, norm_pow, Complex.norm_natCast]
  ring

/-! ## Section 5: Part (1): All-Large-Degree Upper Bound and Refutation of Miller's Conjecture 13 -/

/-- Exact integer-scaled factors for Part (1) (`M = 54`, `D = 200000`). -/
def part1IntFactors : List IntPrimalFactor :=
  [⟨7810, 15621, 45⟩, ⟨47354, 94709, 5⟩, ⟨73944, 147889, 2⟩,
   ⟨87168, 174337, 1⟩, ⟨97278, 194557, 1⟩]

/-- Exact 88 dyadic endpoints (scaled by `1024`) partitioning `[-1, 1]` into 87 subintervals,
split into 3 overlapping chunks of 29 intervals each for shallow pure-kernel reduction. -/
def part1Pts1 : List ℤ :=
  [-1024, -1008, -992, -960, -896, -832, -768, -736, -704, -672, -640, -608, -592, -576,
   -560, -544, -528, -512, -496, -480, -464, -448, -432, -416, -384, -352, -320, -288,
   -256, -192]

def part1Pts2 : List ℤ :=
  [-192, -128, -64, 0, 64, 96, 128, 160, 192, 224, 240, 256, 272, 288, 296, 304,
   312, 320, 328, 332, 336, 340, 344, 348, 352, 356, 360, 368, 376, 384]

def part1Pts3 : List ℤ :=
  [384, 392, 400, 416, 432, 448, 464, 480, 488, 492, 494, 496, 497, 498, 499, 500, 502,
   504, 512, 520, 528, 544, 560, 576, 608, 640, 704, 768, 896, 1024]

/-- The explicit 5-pair (`M = 54`) Rouche-antiderivative family of Theorem 1, Part (1). -/
noncomputable def part1Family : RoucheFamily where
  factors := part1IntFactors.map (IntPrimalFactor.toRoucheFactor 200000)
  γ := 196734 / 10000
  t := 5909 / 1000
  η := 1 / 500
  hfactors_ne := by simp [part1IntFactors]
  hpos_m := by
    intro f hf
    simp only [part1IntFactors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  hu_pos := by
    intro f hf
    simp only [part1IntFactors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (simp only [IntPrimalFactor.toRoucheFactor]; norm_num)
  hu_lt := by
    intro f hf
    simp only [part1IntFactors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (simp only [IntPrimalFactor.toRoucheFactor]; norm_num)
  hr_gt := by
    intro f hf
    simp only [part1IntFactors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (simp only [IntPrimalFactor.toRoucheFactor]; norm_num)
  hr_lt := by
    intro f hf
    simp only [part1IntFactors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (simp only [IntPrimalFactor.toRoucheFactor]; norm_num)
  hγ_pos := by norm_num
  ht_pos := by norm_num
  hη_pos := by norm_num

/-- Upper dyadic bound for `((1 + η) * Q(1))^2` in Part (1). -/
def part1RhsHi : PosDyadic :=
  PosDyadic.powHi B_BITS
    (PosDyadic.mulHi B_BITS
      (PosDyadic.divNatHi B_BITS 501 500)
      (PosDyadic.powHi B_BITS (PosDyadic.divNatHi B_BITS 200001 200000) 54)) 2

/-- Upper dyadic bound for `q_min_lo^2` in Part (1), where `q_min_lo = 176329 / 10^12`. -/
def part1QMinSqHi : PosDyadic :=
  PosDyadic.powHi B_BITS (PosDyadic.divNatHi B_BITS 176329 (10 ^ 12)) 2

/-- Pure-kernel certification of all 87 dyadic intervals for Part (1) in 3 chunks of 29. -/
theorem part1_intervals_ok_1 :
    checkIntervalList
      (primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi)
      part1Pts1 = true := by
  decide

theorem part1_intervals_ok_2 :
    checkIntervalList
      (primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi)
      part1Pts2 = true := by
  decide

theorem part1_intervals_ok_3 :
    checkIntervalList
      (primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi)
      part1Pts3 = true := by
  decide

/-- Combined certification of all 87 dyadic intervals for Part (1). -/
theorem part1_intervals_ok :
    checkIntervalList
      (primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi)
      part1Pts1 = true ∧
    checkIntervalList
      (primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi)
      part1Pts2 = true ∧
    checkIntervalList
      (primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi)
      part1Pts3 = true :=
  ⟨part1_intervals_ok_1, part1_intervals_ok_2, part1_intervals_ok_3⟩

/-- Exact integer polynomial `200000^54 * Q(z)` for Part (1). -/
def part1QInt : List ℤ := buildQInt 200000 part1IntFactors

/-- Exact numerator `200000^54 * M_Q'` for Part (1). -/
def part1MQNum : ℕ := listDerivL1 part1QInt

/-- Explicit threshold `N_0 = 495926561231892393` of Theorem 1, Part (1). -/
def part1N0 : ℕ := 495926561231892393

/-- Pure-kernel certification of threshold `N_3` at `N_0` for Part (1). -/
theorem part1_N3_ok :
    2 * part1MQNum * 10 ^ 12 < 176329 * (part1N0 - 108 + 1) * 200000 ^ 54 := by
  decide

/-- Pure-kernel certification of threshold `N_4` at `N_0` for Part (1) with exact `Q(1)`. -/
theorem part1_N4_ok :
    let D54 := 200000 ^ 54
    let Q1N := 200001 ^ 54
    let CexpN := 108 * 255824 * 10000 + 2 * 196734 ^ 2
    let k0 := part1N0 - 108 + 1
    501 * (CexpN * 176329 * D54 + 2 * part1MQNum * 10 ^ 20) * Q1N +
      500 * 275824 * part1MQNum * 10 ^ 4 * 176329 * D54 <
      k0 * 10 ^ 8 * 176329 * D54 * Q1N := by
  decide

private theorem part1_M_eq : part1Family.M = 54 := by
  simp [part1Family, part1IntFactors, RoucheFamily.M, IntPrimalFactor.toRoucheFactor]

private theorem part1_lam_eq : part1Family.lam = 255824 / 10000 := by
  simp only [RoucheFamily.lam, part1Family]; norm_num

private theorem part1_Q1_eq : part1Family.Q1 = ((200001 : ℝ) / 200000) ^ 54 := by
  simp only [RoucheFamily.Q1, part1Family, part1IntFactors, IntPrimalFactor.toRoucheFactor,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  norm_num

private theorem part1_Cexp_eq :
    part1Family.C_exp = ((108 * 255824 * 10000 + 2 * 196734 ^ 2 : ℕ) : ℝ) / (10 ^ 8 : ℝ) := by
  simp only [RoucheFamily.C_exp, part1_M_eq, part1_lam_eq]
  change 2 * (54 : ℝ) * (255824 / 10000) + 2 * (196734 / 10000 : ℝ) ^ 2 = _
  norm_num

private theorem part1_rhsHi_ge : ((1 + part1Family.η) * part1Family.Q1) ^ 2 ≤ part1RhsHi.val := by
  rw [part1_Q1_eq]
  have hη : 1 + part1Family.η = (501 : ℝ) / 500 := by simp only [part1Family]; norm_num
  rw [hη]
  have h1 : (501 : ℝ) / 500 ≤ (PosDyadic.divNatHi B_BITS 501 500).val :=
    PosDyadic.le_divNatHi B_BITS 501 500 (by decide)
  have h2base : (200001 : ℝ) / 200000 ≤ (PosDyadic.divNatHi B_BITS 200001 200000).val :=
    PosDyadic.le_divNatHi B_BITS 200001 200000 (by decide)
  have h2 : ((200001 : ℝ) / 200000) ^ 54 ≤
      (PosDyadic.powHi B_BITS (PosDyadic.divNatHi B_BITS 200001 200000) 54).val :=
    (pow_le_pow_left₀ (by norm_num) h2base 54).trans (PosDyadic.le_powHi B_BITS _ 54)
  have hprod : ((501 : ℝ) / 500) * ((200001 : ℝ) / 200000) ^ 54 ≤
      (PosDyadic.mulHi B_BITS (PosDyadic.divNatHi B_BITS 501 500)
        (PosDyadic.powHi B_BITS (PosDyadic.divNatHi B_BITS 200001 200000) 54)).val :=
    (mul_le_mul h1 h2 (by positivity) (PosDyadic.val_nonneg _)).trans (PosDyadic.le_mulHi B_BITS _ _)
  exact (pow_le_pow_left₀ (by positivity) hprod 2).trans (PosDyadic.le_powHi B_BITS _ 2)

private theorem part1_qMinSqHi_ge : ((176329 : ℝ) / (10 ^ 12 : ℝ)) ^ 2 ≤ part1QMinSqHi.val := by
  have h1 := PosDyadic.le_divNatHi B_BITS 176329 (10 ^ 12) (by decide)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h1
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans (PosDyadic.le_powHi B_BITS _ 2)

/-- **Theorem 1, Part (1)**: All-large-degree upper bound (`n ≥ 495926561231892393`),
asymptotic `limsup ≤ 29545/127912`, and separation from `231/1000`, `233/1000`, and `7600/26477`. -/
theorem theorem_1_part1_asymptotic_bound :
    (∀ n : ℕ, 495926561231892393 ≤ n →
      IsStrictSendovPoly n (part1Family.a n) (part1Family.p n) ∧
        critDist (part1Family.p n) (part1Family.a n) = 1 - (5909 / 1000 : ℝ) / (n : ℝ) ∧
        sendovGapConst n ≤ (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) ∧
        (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) < 231 / 1000) ∧
    (⨅ (n : {n : ℕ // 2 ≤ n}), (sendovGapConst n.1 : EReal)) ≤
        Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ∧
    Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ≤
        ((29545 / 127912 : ℝ) : EReal) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, sendovGapConst n < 29545 / 127912 + ε) ∧
    ((29545 / 127912 : ℝ) < 231 / 1000 ∧ (231 / 1000 : ℝ) < 233 / 1000 ∧
      (233 / 1000 : ℝ) < 7600 / 26477) := by
  have hfacs_ok : ∀ f ∈ part1IntFactors, 0 < f.rN ∧ f.rN ≤ 200000 ∧ f.uN ^ 2 ≤ f.rN * 200000 := by
    intro f hf
    simp only [part1IntFactors, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  have hstep_p1 : ∀ p q : ℤ,
      primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi p q = true →
      ∀ x ∈ Set.Icc ((p : ℝ) / 1024) ((q : ℝ) / 1024),
        ((1 + part1Family.η) * part1Family.Q1) ^ 2 ≤
          (part1Family.factors.map (fun f => fPrimal f.u f.r x ^ f.m)).prod *
            Real.exp (2 * (part1Family.t + part1Family.γ * x)) ∧
        ((176329 : ℝ) / (10 ^ 12 : ℝ)) ^ 2 ≤
          (part1Family.factors.map (fun f => fPrimal f.u f.r x ^ f.m)).prod :=
    fun p q hpq => primalCheckInterval_sound
      (D := 200000) (γN := 196734) (γD := 10000) (tN := 5909) (tD := 1000) (S := 1024)
      (by decide) (by decide) (by decide) (by decide)
      (facs := part1IntFactors) (F := part1Family) rfl rfl rfl hfacs_ok
      part1_rhsHi_ge (q_min_lo := (176329 : ℝ) / (10 ^ 12 : ℝ)) part1_qMinSqHi_ge (aN := p) (bN := q) hpq
  have hcov1 := forall_Icc_of_endpoint_list (f := fun p : ℤ => (p : ℝ) / 1024)
    (primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi)
    hstep_p1 (-1024) (-1008) (part1Pts1.drop 2) part1_intervals_ok_1
  have hcov2 := forall_Icc_of_endpoint_list (f := fun p : ℤ => (p : ℝ) / 1024)
    (primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi)
    hstep_p1 (-192) (-128) (part1Pts2.drop 2) part1_intervals_ok_2
  have hcov3 := forall_Icc_of_endpoint_list (f := fun p : ℤ => (p : ℝ) / 1024)
    (primalCheckInterval 200000 196734 10000 5909 1000 1024 part1IntFactors part1RhsHi part1QMinSqHi)
    hstep_p1 384 392 (part1Pts3.drop 2) part1_intervals_ok_3
  have hl1 : (part1Pts1.drop 2).getLastD (-1008) = -192 := by decide
  have hl2 : (part1Pts2.drop 2).getLastD (-128) = 384 := by decide
  have hl3 : (part1Pts3.drop 2).getLastD 392 = 1024 := by decide
  rw [hl1] at hcov1; rw [hl2] at hcov2; rw [hl3] at hcov3
  have hcov := forall_Icc_trans (forall_Icc_trans hcov1 hcov2) hcov3
  have hcov' : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ((1 + part1Family.η) * part1Family.Q1) ^ 2 ≤
        (part1Family.factors.map (fun f => fPrimal f.u f.r x ^ f.m)).prod *
          Real.exp (2 * (part1Family.t + part1Family.γ * x)) ∧
      ((176329 : ℝ) / (10 ^ 12 : ℝ)) ^ 2 ≤
        (part1Family.factors.map (fun f => fPrimal f.u f.r x ^ f.m)).prod := by
    simpa [show ((-1024 : ℤ) : ℝ) / 1024 = -1 by norm_num,
           show ((1024 : ℤ) : ℝ) / 1024 = 1 by norm_num] using hcov
  have hcert :
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        ((1 + part1Family.η) * part1Family.Q1) ^ 2 ≤
          ‖part1Family.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 *
            Real.exp (2 * (part1Family.t + part1Family.γ * Real.cos θ))) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        (176329 : ℝ) / (10 ^ 12 : ℝ) ≤ ‖part1Family.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖) := by
    have hQgeom := part1Family.lemma_2_1_Q_geom.2.1
    refine ⟨fun θ _ => ?_, fun θ _ => ?_⟩
    · rw [(hQgeom θ).1]
      exact (hcov' (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).1
    · have hsq := (hcov' (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).2
      rw [← (hQgeom θ).1] at hsq
      nlinarith [norm_nonneg (part1Family.Q.eval (Complex.exp (Complex.I * (θ : ℂ))))]
  have hMQ : part1Family.M_Q' = (part1MQNum : ℝ) / (200000 : ℝ) ^ 54 := by
    have h := M_Q'_eq_listDerivL1 (D := 200000) (by decide) part1IntFactors part1Family rfl
    rw [part1_M_eq] at h
    exact h
  have hε_le : ∀ f ∈ part1Family.factors, (1 / 200000 : ℝ) ≤ f.r - 2 * f.u := by
    intro f hf
    simp only [part1Family, part1IntFactors, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [IntPrimalFactor.toRoucheFactor] <;> norm_num
  have hall : ∀ n : ℕ, part1N0 ≤ n →
      IsStrictSendovPoly n (part1Family.a n) (part1Family.p n) ∧
        critDist (part1Family.p n) (part1Family.a n) = 1 - (5909 / 1000 : ℝ) / (n : ℝ) ∧
        sendovGapConst n ≤ part1Family.t / (part1Family.lam * (1 - part1Family.lam / (n : ℝ))) ∧
        part1Family.t / (part1Family.lam * (1 - part1Family.lam / (n : ℝ))) < 231 / 1000 := by
    intro n hn
    have hnR : (495926561231892393 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hk_ge : ((part1N0 - 108 + 1 : ℕ) : ℝ) ≤ ((n - 2 * part1Family.M + 1 : ℕ) : ℝ) := by
      rw [part1_M_eq]; exact_mod_cast (show part1N0 - 108 + 1 ≤ n - 2 * 54 + 1 by unfold part1N0 at hn ⊢; omega)
    have hN1_a : 6 * part1Family.γ ≤ (n : ℝ) := by
      change 6 * (196734 / 10000 : ℝ) ≤ (n : ℝ); linarith
    have hN1_b : (2 * part1Family.M : ℝ) + 2 * part1Family.lam ≤ (n : ℝ) := by
      rw [part1_M_eq, part1_lam_eq]; norm_num; linarith
    have hN1_c : 2 * part1Family.M + 2 ≤ n := by
      rw [part1_M_eq]; unfold part1N0 at hn; omega
    have hN2 : 2 * part1Family.lam / (1 / 200000 : ℝ) ≤ (n : ℝ) := by
      rw [part1_lam_eq]; norm_num; unfold part1N0 at hn; omega
    have hN3 : 2 * part1Family.M_Q' < ((176329 : ℝ) / (10 ^ 12 : ℝ)) * ((n - 2 * part1Family.M + 1 : ℕ) : ℝ) := by
      rw [hMQ]
      have h0 : 2 * ((part1MQNum : ℝ) / (200000 : ℝ) ^ 54) <
          ((176329 : ℝ) / (10 ^ 12 : ℝ)) * ((part1N0 - 108 + 1 : ℕ) : ℝ) := by
        have hnat := Nat.cast_lt (α := ℝ).mpr part1_N3_ok
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnat
        have hD54 : (0 : ℝ) < (200000 : ℝ) ^ 54 := by positivity
        rw [← mul_div_assoc, div_lt_iff₀ hD54]
        linarith
      have hstep : ((176329 : ℝ) / (10 ^ 12 : ℝ)) * ((part1N0 - 108 + 1 : ℕ) : ℝ) ≤
          ((176329 : ℝ) / (10 ^ 12 : ℝ)) * ((n - 2 * part1Family.M + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hk_ge (by norm_num)
      exact lt_of_lt_of_le h0 hstep
    have hN4 : (1 + part1Family.η) * (part1Family.C_exp + 2 * part1Family.M_Q' / ((176329 : ℝ) / (10 ^ 12 : ℝ))) +
        (part1Family.lam + 2) * part1Family.M_Q' / part1Family.Q1 <
        part1Family.η * ((n - 2 * part1Family.M + 1 : ℕ) : ℝ) := by
      rw [hMQ, part1_Cexp_eq, part1_lam_eq, part1_Q1_eq]
      change (1 + (1 / 500 : ℝ)) * (((108 * 255824 * 10000 + 2 * 196734 ^ 2 : ℕ) : ℝ) / (10 ^ 8 : ℝ) +
          2 * ((part1MQNum : ℝ) / (200000 : ℝ) ^ 54) / ((176329 : ℝ) / (10 ^ 12 : ℝ))) +
          ((255824 / 10000 : ℝ) + 2) * ((part1MQNum : ℝ) / (200000 : ℝ) ^ 54) / ((200001 : ℝ) / 200000) ^ 54 <
          (1 / 500 : ℝ) * ((n - 2 * part1Family.M + 1 : ℕ) : ℝ)
      have h0 : (1 + (1 / 500 : ℝ)) * (((108 * 255824 * 10000 + 2 * 196734 ^ 2 : ℕ) : ℝ) / (10 ^ 8 : ℝ) +
          2 * ((part1MQNum : ℝ) / (200000 : ℝ) ^ 54) / ((176329 : ℝ) / (10 ^ 12 : ℝ))) +
          ((255824 / 10000 : ℝ) + 2) * ((part1MQNum : ℝ) / (200000 : ℝ) ^ 54) / ((200001 : ℝ) / 200000) ^ 54 <
          (1 / 500 : ℝ) * ((part1N0 - 108 + 1 : ℕ) : ℝ) := by
        have hnat := Nat.cast_lt (α := ℝ).mpr part1_N4_ok
        have hD54 : (0 : ℝ) < (200000 : ℝ) ^ 54 := by positivity
        have hQ1N : (0 : ℝ) < (200001 : ℝ) ^ 54 := by positivity
        have hMden : (0 : ℝ) < 500 * (10 ^ 8 : ℝ) * 176329 * (200000 : ℝ) ^ 54 * (200001 : ℝ) ^ 54 := by
          positivity
        rw [← mul_lt_mul_iff_left₀ hMden]
        have hdiv_pow : ((200001 : ℝ) / 200000) ^ 54 = (200001 : ℝ) ^ 54 / (200000 : ℝ) ^ 54 := div_pow _ _ _
        rw [hdiv_pow]
        have hlhs : ((1 + (1 / 500 : ℝ)) * (((108 * 255824 * 10000 + 2 * 196734 ^ 2 : ℕ) : ℝ) / (10 ^ 8 : ℝ) +
            2 * ((part1MQNum : ℝ) / (200000 : ℝ) ^ 54) / ((176329 : ℝ) / (10 ^ 12 : ℝ))) +
            ((255824 / 10000 : ℝ) + 2) * ((part1MQNum : ℝ) / (200000 : ℝ) ^ 54) /
              ((200001 : ℝ) ^ 54 / (200000 : ℝ) ^ 54)) *
            (500 * (10 ^ 8 : ℝ) * 176329 * (200000 : ℝ) ^ 54 * (200001 : ℝ) ^ 54) =
            ((501 * ((108 * 255824 * 10000 + 2 * 196734 ^ 2) * 176329 * 200000 ^ 54 +
              2 * part1MQNum * 10 ^ 20) * 200001 ^ 54 +
              500 * 275824 * part1MQNum * 10 ^ 4 * 176329 * 200000 ^ 54 : ℕ) : ℝ) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp [hD54.ne', hQ1N.ne']
          ring
        have hrhs : (1 / 500 : ℝ) * ((part1N0 - 108 + 1 : ℕ) : ℝ) *
            (500 * (10 ^ 8 : ℝ) * 176329 * (200000 : ℝ) ^ 54 * (200001 : ℝ) ^ 54) =
            (((part1N0 - 108 + 1) * 10 ^ 8 * 176329 * 200000 ^ 54 * 200001 ^ 54 : ℕ) : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
        rw [hlhs, hrhs]
        exact hnat
      exact lt_of_lt_of_le h0 (mul_le_mul_of_nonneg_left hk_ge (by norm_num))
    have hN5 : part1Family.t / (part1Family.lam * (1 - part1Family.lam / (n : ℝ))) < 231 / 1000 := by
      rw [part1_lam_eq]
      change (5909 / 1000 : ℝ) / ((255824 / 10000 : ℝ) * (1 - (255824 / 10000 : ℝ) / (n : ℝ))) < 231 / 1000
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have h1m_pos : 0 < 1 - (255824 / 10000 : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]; linarith
      rw [div_lt_iff₀ (mul_pos (by norm_num) h1m_pos)]
      have hinv : (255824 / 10000 : ℝ) / (n : ℝ) < 1 / 100000 := by
        rw [div_lt_iff₀ hn_pos]; linarith
      nlinarith
    exact part1Family.lemma_2_5_master_rouche (by norm_num) hε_le (by norm_num) hcert.2 hcert.1
      hN1_a hN1_b hN1_c hN2 hN3 hN4 hN5
  have hquot_eq : ∀ n : ℕ, part1Family.t / (part1Family.lam * (1 - part1Family.lam / (n : ℝ))) =
      (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) := by
    intro n
    rw [part1_lam_eq]
    change (5909 / 1000 : ℝ) / ((255824 / 10000 : ℝ) * (1 - (255824 / 10000 : ℝ) / (n : ℝ))) = _
    have hsub : (255824 / 10000 : ℝ) / (n : ℝ) = (255824 : ℝ) / (10000 * (n : ℝ)) := div_div _ _ _
    rw [hsub, ← div_div, show (5909 / 1000 : ℝ) / (255824 / 10000 : ℝ) = 29545 / 127912 by norm_num, div_div]
  have hlim := limsup_ereal_le_of_eventually_div_bound (f := sendovGapConst)
    (t := part1Family.t) (lam := part1Family.lam) (N₀ := part1N0)
    part1Family.ht_pos part1Family.lam_pos (fun n hn => (hall n hn).2.2.1)
  have ht_div_lam : part1Family.t / part1Family.lam = 29545 / 127912 := by
    rw [part1_lam_eq]; change (5909 / 1000 : ℝ) / (255824 / 10000 : ℝ) = 29545 / 127912; norm_num
  rw [ht_div_lam] at hlim
  refine ⟨fun n hn => ?_, hlim.1, hlim.2.1, hlim.2.2, by norm_num⟩
  have h := hall n hn
  rw [hquot_eq n] at h
  exact h

/-- **Unconditional refutation of Miller's Conjecture 13** for every `c > 29545 / 127912`
(in particular `c = 233 / 1000 = 0.233` and every `c ≥ 231 / 1000 = 0.231`). -/
theorem refute_miller_conjecture_13 :
    (∀ c : ℝ, (29545 / 127912 : ℝ) < c →
      ∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
        IsStrictSendovPoly n a p ∧ 1 - c * (a * (1 - a)) < critDist p a) ∧
    (∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
      IsStrictSendovPoly n a p ∧ 1 - (233 / 1000 : ℝ) * (a * (1 - a)) < critDist p a) ∧
    (∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
      IsStrictSendovPoly n a p ∧ 1 - (231 / 1000 : ℝ) * (a * (1 - a)) < critDist p a) := by
  have hall_c : ∀ c : ℝ, (29545 / 127912 : ℝ) < c →
      ∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
        IsStrictSendovPoly n a p ∧ 1 - c * (a * (1 - a)) < critDist p a := by
    intro c hc
    set ε := c - 29545 / 127912
    have hε : 0 < ε := sub_pos.mpr hc
    obtain ⟨M, hM⟩ := exists_nat_gt ((255824 / 10000 : ℝ) * (1 + (29545 / 127912 : ℝ) / ε))
    set n := max part1N0 (max M 1)
    have hn_ge : part1N0 ≤ n := le_max_left _ _
    have hn_ge2 : 2 ≤ n := by unfold part1N0 at hn_ge; omega
    have hnR : (495926561231892393 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1 := theorem_1_part1_asymptotic_bound.1 n hn_ge
    refine ⟨n, hn_ge2, part1Family.a n, ?_, part1Family.p n, h1.1, ?_⟩
    · unfold RoucheFamily.a
      rw [part1_lam_eq]
      constructor
      · rw [sub_pos, div_lt_one hn_pos]; linarith
      · linarith [div_pos (by norm_num : (0 : ℝ) < 255824 / 10000) hn_pos]
    · rw [h1.2.1]
      have ha_pos : 0 < part1Family.a n := by
        unfold RoucheFamily.a; rw [part1_lam_eq, sub_pos, div_lt_one hn_pos]; linarith
      have h1ma_pos : 0 < 1 - part1Family.a n := by
        unfold RoucheFamily.a; rw [part1_lam_eq]; linarith [div_pos (by norm_num : (0 : ℝ) < 255824 / 10000) hn_pos]
      have hprod_pos : 0 < part1Family.a n * (1 - part1Family.a n) := mul_pos ha_pos h1ma_pos
      have hquot : (5909 / 1000 : ℝ) / (n : ℝ) / (part1Family.a n * (1 - part1Family.a n)) =
          (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) := by
        unfold RoucheFamily.a; rw [part1_lam_eq]
        have h1m_ne : 1 - (255824 / 10000 : ℝ) / (n : ℝ) ≠ 0 := by
          have hlt : (255824 / 10000 : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
          linarith
        have h1m_ne' : 1 - (255824 : ℝ) / (10000 * (n : ℝ)) ≠ 0 := by rwa [div_div] at h1m_ne
        field_simp [hn_pos.ne', h1m_ne, h1m_ne']
        ring
      have hlt_c : (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) < c := by
        have hnM : (M : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_max_left M 1) (le_max_right part1N0 _)
        have hgt : (255824 / 10000 : ℝ) * (1 + (29545 / 127912 : ℝ) / ε) < (n : ℝ) := lt_of_lt_of_le hM hnM
        have h1m_pos : 0 < 1 - (255824 : ℝ) / (10000 * (n : ℝ)) := by
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        rw [div_lt_iff₀ (mul_pos (by norm_num) h1m_pos)]
        have hc_eq : c = 29545 / 127912 + ε := by simp only [ε]; ring
        have h1 : (29545 / 127912 + ε) * (255824 / 10000) < ε * (n : ℝ) := by
          have h2 := mul_lt_mul_of_pos_left hgt hε
          have hl : ε * ((255824 / 10000 : ℝ) * (1 + (29545 / 127912 : ℝ) / ε)) =
              (29545 / 127912 + ε) * (255824 / 10000) := by field_simp [hε.ne']; ring
          linarith
        have h2 : c * (255824 : ℝ) / (10000 * (n : ℝ)) < ε := by
          rw [hc_eq, div_lt_iff₀ (by positivity)]
          linarith
        have h3 : (29545 : ℝ) / 127912 < c * (1 - (255824 : ℝ) / (10000 * (n : ℝ))) := by
          have : c * (1 - (255824 : ℝ) / (10000 * (n : ℝ))) = c - c * (255824 : ℝ) / (10000 * (n : ℝ)) := by ring
          linarith
        linarith
      have hdiv_lt : (5909 / 1000 : ℝ) / (n : ℝ) / (part1Family.a n * (1 - part1Family.a n)) < c :=
        hquot.symm ▸ hlt_c
      have hmul_lt : (5909 / 1000 : ℝ) / (n : ℝ) < c * (part1Family.a n * (1 - part1Family.a n)) :=
        (div_lt_iff₀ hprod_pos).mp hdiv_lt
      linarith
  exact ⟨hall_c, hall_c (233 / 1000) (by norm_num), hall_c (231 / 1000) (by norm_num)⟩

/-! ## Section 6: Part (3): All-Large-Degree 3-Critical-Point Upper Bound -/

/-- Exact integer-scaled single factor for Part (3) (`M = 1`, `D = 1000000`). -/
def part3IntFactors : List IntPrimalFactor := [⟨187410, 374821, 1⟩]

/-- Exact 27 dyadic endpoints (scaled by `256`) partitioning `[-1, 1]` into 26 subintervals. -/
def part3Pts : List ℤ :=
  [-256, -252, -248, -240, -224, -192, -128, -64, -32, -16, 0, 8, 12, 14, 16, 17, 18,
   19, 20, 22, 24, 32, 48, 64, 128, 192, 256]

/-- The explicit 3-critical-point (`M = 1`) Rouche-antiderivative family of Theorem 1, Part (3). -/
noncomputable def part3Family : RoucheFamily where
  factors := part3IntFactors.map (IntPrimalFactor.toRoucheFactor 1000000)
  γ := 87907 / 100000
  t := 31971 / 100000
  η := 1 / 50000
  hfactors_ne := by simp [part3IntFactors]
  hpos_m := by intro f hf; simp only [part3IntFactors, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; decide
  hu_pos := by intro f hf; simp only [part3IntFactors, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; simp only [IntPrimalFactor.toRoucheFactor]; norm_num
  hu_lt := by intro f hf; simp only [part3IntFactors, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; simp only [IntPrimalFactor.toRoucheFactor]; norm_num
  hr_gt := by intro f hf; simp only [part3IntFactors, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; simp only [IntPrimalFactor.toRoucheFactor]; norm_num
  hr_lt := by intro f hf; simp only [part3IntFactors, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; simp only [IntPrimalFactor.toRoucheFactor]; norm_num
  hγ_pos := by norm_num
  ht_pos := by norm_num
  hη_pos := by norm_num

/-- Upper dyadic bound for `((1 + η) * Q(1))^2` in Part (3). -/
def part3RhsHi : PosDyadic :=
  PosDyadic.powHi B_BITS
    (PosDyadic.mulHi B_BITS
      (PosDyadic.divNatHi B_BITS 50001 50000)
      (PosDyadic.divNatHi B_BITS 1000001 1000000)) 2

/-- Upper dyadic bound for `q_min_lo^2` in Part (3), where `q_min_lo = 595167534927 / 10^12`. -/
def part3QMinSqHi : PosDyadic :=
  PosDyadic.powHi B_BITS (PosDyadic.divNatHi B_BITS 595167534927 (10 ^ 12)) 2

/-- Pure-kernel certification of all 26 dyadic intervals for Part (3). -/
theorem part3_intervals_ok :
    checkIntervalList
      (primalCheckInterval 1000000 87907 100000 31971 100000 256 part3IntFactors part3RhsHi part3QMinSqHi)
      part3Pts = true := by
  decide

/-- Exact integer polynomial `1000000 * Q(z)` for Part (3). -/
def part3QInt : List ℤ := buildQInt 1000000 part3IntFactors

/-- Explicit threshold `N_0^(3) = 2397560` of Theorem 1, Part (3). -/
def part3N0 : ℕ := 2397560

private theorem part3_M_eq : part3Family.M = 1 := by
  simp [part3Family, part3IntFactors, RoucheFamily.M, IntPrimalFactor.toRoucheFactor]

private theorem part3_lam_eq : part3Family.lam = 119878 / 100000 := by
  simp only [RoucheFamily.lam, part3Family]; norm_num

private theorem part3_Q1_eq : part3Family.Q1 = 1000001 / 1000000 := by
  simp only [RoucheFamily.Q1, part3Family, part3IntFactors, IntPrimalFactor.toRoucheFactor,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  norm_num

private theorem part3_MQ_eq : part3Family.M_Q' = 2374820 / 1000000 := by
  have h := M_Q'_eq_listDerivL1 (D := 1000000) (by decide) part3IntFactors part3Family rfl
  rw [part3_M_eq, pow_one] at h
  have hval : listDerivL1 (buildQInt 1000000 part3IntFactors) = 2374820 := by decide
  rw [hval] at h
  exact h

private theorem part3_rhsHi_ge : ((1 + part3Family.η) * part3Family.Q1) ^ 2 ≤ part3RhsHi.val := by
  rw [part3_Q1_eq]
  have hη : 1 + part3Family.η = (50001 : ℝ) / 50000 := by simp only [part3Family]; norm_num
  rw [hη]
  have h1 : (50001 : ℝ) / 50000 ≤ (PosDyadic.divNatHi B_BITS 50001 50000).val :=
    PosDyadic.le_divNatHi B_BITS 50001 50000 (by decide)
  have h2 : (1000001 : ℝ) / 1000000 ≤ (PosDyadic.divNatHi B_BITS 1000001 1000000).val :=
    PosDyadic.le_divNatHi B_BITS 1000001 1000000 (by decide)
  have hprod : ((50001 : ℝ) / 50000) * ((1000001 : ℝ) / 1000000) ≤
      (PosDyadic.mulHi B_BITS (PosDyadic.divNatHi B_BITS 50001 50000)
        (PosDyadic.divNatHi B_BITS 1000001 1000000)).val :=
    (mul_le_mul h1 h2 (by norm_num) (PosDyadic.val_nonneg _)).trans (PosDyadic.le_mulHi B_BITS _ _)
  exact (pow_le_pow_left₀ (by positivity) hprod 2).trans (PosDyadic.le_powHi B_BITS _ 2)

private theorem part3_qMinSqHi_ge : ((595167534927 : ℝ) / (10 ^ 12 : ℝ)) ^ 2 ≤ part3QMinSqHi.val := by
  have h1 := PosDyadic.le_divNatHi B_BITS 595167534927 (10 ^ 12) (by decide)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h1
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans (PosDyadic.le_powHi B_BITS _ 2)

/-- **Theorem 1, Part (3)**: Explicit all-large-degree 3-critical-point bound
(`n ≥ 2397560`, `< 2667/10000`, `limsup ≤ 31971/119878`, within `3 * 10^{-5}` of `4/15`). -/
theorem theorem_1_part3_three_critical_points :
    (∀ n : ℕ, 2397560 ≤ n →
      IsStrictSendovPoly n (part3Family.a n) (part3Family.p n) ∧
        HasAtMostThreeCritPts (part3Family.p n) ∧
        critDist (part3Family.p n) (part3Family.a n) = 1 - (31971 / 100000 : ℝ) / (n : ℝ) ∧
        sendovGapConst3Crit n ≤ (31971 : ℝ) / (119878 * (1 - (119878 : ℝ) / (100000 * (n : ℝ)))) ∧
        (31971 : ℝ) / (119878 * (1 - (119878 : ℝ) / (100000 * (n : ℝ)))) < 2667 / 10000) ∧
    (⨅ (n : {n : ℕ // 2 ≤ n}), (sendovGapConst3Crit n.1 : EReal)) ≤
        Filter.limsup (fun n => (sendovGapConst3Crit n : EReal)) Filter.atTop ∧
    Filter.limsup (fun n => (sendovGapConst3Crit n : EReal)) Filter.atTop ≤
        ((31971 / 119878 : ℝ) : EReal) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, sendovGapConst3Crit n < 31971 / 119878 + ε) ∧
    ((4 / 15 : ℝ) < 31971 / 119878 ∧ (31971 / 119878 : ℝ) < 2667 / 10000 ∧
      (31971 / 119878 : ℝ) - 4 / 15 < 3 / 100000) := by
  have hcert := primalCheckAll_sound
    (D := 1000000) (γN := 87907) (γD := 100000) (tN := 31971) (tD := 100000) (S := 256)
    (by decide) (by decide) (by decide) (by decide)
    (facs := part3IntFactors) (F := part3Family) rfl rfl rfl
    (by intro f hf; simp only [part3IntFactors, List.mem_singleton] at hf; subst hf; decide)
    part3_rhsHi_ge (q_min_lo := (595167534927 : ℝ) / (10 ^ 12 : ℝ)) (by norm_num) part3_qMinSqHi_ge
    (a := -256) (b := -252) (rest := part3Pts.drop 2) rfl (by decide) part3_intervals_ok
  have hε_le : ∀ f ∈ part3Family.factors, (1 / 1000000 : ℝ) ≤ f.r - 2 * f.u := by
    intro f hf
    simp only [part3Family, part3IntFactors, List.map_cons, List.map_nil, List.mem_singleton] at hf
    subst hf; simp [IntPrimalFactor.toRoucheFactor]; norm_num
  have hsingle : part3Family.factors = [IntPrimalFactor.toRoucheFactor 1000000 ⟨187410, 374821, 1⟩] := rfl
  have hall : ∀ n : ℕ, part3N0 ≤ n →
      IsStrictSendovPoly n (part3Family.a n) (part3Family.p n) ∧
        HasAtMostThreeCritPts (part3Family.p n) ∧
        critDist (part3Family.p n) (part3Family.a n) = 1 - (31971 / 100000 : ℝ) / (n : ℝ) ∧
        sendovGapConst3Crit n ≤ part3Family.t / (part3Family.lam * (1 - part3Family.lam / (n : ℝ))) ∧
        part3Family.t / (part3Family.lam * (1 - part3Family.lam / (n : ℝ))) < 2667 / 10000 := by
    intro n hn
    have hnR : (2397560 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hk_ge : (2397559 : ℝ) ≤ ((n - 2 * part3Family.M + 1 : ℕ) : ℝ) := by
      rw [part3_M_eq]; exact_mod_cast (show 2397559 ≤ n - 2 * 1 + 1 by unfold part3N0 at hn; omega)
    have hN1_a : 6 * part3Family.γ ≤ (n : ℝ) := by
      change 6 * (87907 / 100000 : ℝ) ≤ (n : ℝ); linarith
    have hN1_b : (2 * part3Family.M : ℝ) + 2 * part3Family.lam ≤ (n : ℝ) := by
      rw [part3_M_eq, part3_lam_eq]; norm_num; linarith
    have hN1_c : 2 * part3Family.M + 2 ≤ n := by
      rw [part3_M_eq]; unfold part3N0 at hn; omega
    have hN2 : 2 * part3Family.lam / (1 / 1000000 : ℝ) ≤ (n : ℝ) := by
      rw [part3_lam_eq]; norm_num; unfold part3N0 at hn; omega
    have hN3 : 2 * part3Family.M_Q' < ((595167534927 : ℝ) / (10 ^ 12 : ℝ)) * ((n - 2 * part3Family.M + 1 : ℕ) : ℝ) := by
      rw [part3_MQ_eq]; nlinarith
    have hN4 : (1 + part3Family.η) * (part3Family.C_exp + 2 * part3Family.M_Q' / ((595167534927 : ℝ) / (10 ^ 12 : ℝ))) +
        (part3Family.lam + 2) * part3Family.M_Q' / part3Family.Q1 <
        part3Family.η * ((n - 2 * part3Family.M + 1 : ℕ) : ℝ) := by
      rw [part3_MQ_eq, part3_lam_eq, part3_Q1_eq]
      have hCexp : part3Family.C_exp = 2 * (1 : ℝ) * (119878 / 100000) + 2 * (87907 / 100000 : ℝ) ^ 2 := by
        unfold RoucheFamily.C_exp
        rw [part3_M_eq, part3_lam_eq]
        simp only [part3Family, Nat.cast_one]
      rw [hCexp]
      change (1 + (1 / 50000 : ℝ)) * ((2 * 1 * (119878 / 100000 : ℝ) + 2 * (87907 / 100000 : ℝ) ^ 2) +
          2 * (2374820 / 1000000 : ℝ) / ((595167534927 : ℝ) / (10 ^ 12 : ℝ))) +
          ((119878 / 100000 : ℝ) + 2) * (2374820 / 1000000 : ℝ) / (1000001 / 1000000 : ℝ) <
          (1 / 50000 : ℝ) * ((n - 2 * part3Family.M + 1 : ℕ) : ℝ)
      have hnum : (1 + (1 / 50000 : ℝ)) * ((2 * 1 * (119878 / 100000 : ℝ) + 2 * (87907 / 100000 : ℝ) ^ 2) +
          2 * (2374820 / 1000000 : ℝ) / ((595167534927 : ℝ) / (10 ^ 12 : ℝ))) +
          ((119878 / 100000 : ℝ) + 2) * (2374820 / 1000000 : ℝ) / (1000001 / 1000000 : ℝ) <
          (1 / 50000 : ℝ) * 2397559 := by norm_num
      linarith
    have hN5 : part3Family.t / (part3Family.lam * (1 - part3Family.lam / (n : ℝ))) < 2667 / 10000 := by
      rw [part3_lam_eq]
      change (31971 / 100000 : ℝ) / ((119878 / 100000 : ℝ) * (1 - (119878 / 100000 : ℝ) / (n : ℝ))) < 2667 / 10000
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have h1m_pos : 0 < 1 - (119878 / 100000 : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]; linarith
      rw [div_lt_iff₀ (mul_pos (by norm_num) h1m_pos)]
      have hinv : (119878 / 100000 : ℝ) / (n : ℝ) < 1 / 1000000 := by
        rw [div_lt_iff₀ hn_pos]; linarith
      nlinarith
    exact part3Family.lemma_2_5_master_rouche_3crit hsingle (by norm_num) hε_le (by norm_num) hcert.2 hcert.1
      hN1_a hN1_b hN1_c hN2 hN3 hN4 hN5
  have hquot_eq : ∀ n : ℕ, part3Family.t / (part3Family.lam * (1 - part3Family.lam / (n : ℝ))) =
      (31971 : ℝ) / (119878 * (1 - (119878 : ℝ) / (100000 * (n : ℝ)))) := by
    intro n
    rw [part3_lam_eq]
    change (31971 / 100000 : ℝ) / ((119878 / 100000 : ℝ) * (1 - (119878 / 100000 : ℝ) / (n : ℝ))) = _
    have hsub : (119878 / 100000 : ℝ) / (n : ℝ) = (119878 : ℝ) / (100000 * (n : ℝ)) := div_div _ _ _
    rw [hsub, ← div_div, show (31971 / 100000 : ℝ) / (119878 / 100000 : ℝ) = 31971 / 119878 by norm_num, div_div]
  have hlim := limsup_ereal_le_of_eventually_div_bound (f := sendovGapConst3Crit)
    (t := part3Family.t) (lam := part3Family.lam) (N₀ := part3N0)
    part3Family.ht_pos part3Family.lam_pos (fun n hn => (hall n hn).2.2.2.1)
  have ht_div_lam : part3Family.t / part3Family.lam = 31971 / 119878 := by
    rw [part3_lam_eq]; change (31971 / 100000 : ℝ) / (119878 / 100000 : ℝ) = 31971 / 119878; norm_num
  rw [ht_div_lam] at hlim
  refine ⟨fun n hn => ?_, hlim.1, hlim.2.1, hlim.2.2, by norm_num⟩
  have h := hall n hn
  rw [hquot_eq n] at h
  exact h

end SendovGap
