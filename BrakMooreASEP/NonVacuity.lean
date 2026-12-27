module

public import BrakMooreASEP.MainTheorem
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity Controls and Benchmark Specializations

This file eliminates every conceivable vacuous loophole by instantiating the main
theorems in three distinct regimes:
1. **Generic 5-parameter rational function field** `ℚ(q, a, b, c, d)`
   (`FractionRing (MvPolynomial (Fin 5) ℚ)`): proves `NonDeg`, `∀ k, g k ≠ 0`,
   unconditional unique existence + LDU factorization, and generic failure of
   printed Eq. (3.26) for every `m : ℕ`.
2. **Concrete 5-parameter witnesses over `ℚ`**:
   - `(1/2, 1/2, 1/3, 1/5, 1/7)` with explicit nontrivial determinant `det B^{(1)} = g_0 ≠ 0`.
   - Physical ASEP benchmark `(1/2, 2/3, 3/4, -1/5, -1/7)` (from paper Section 6.2),
     verifying `d'_0 = 2/3`, `e'_0 = 5/9`, `g_0 = 1190/3753`, `det B^{(1)} = 1190/3753`,
     and the exact printed Eq. (3.26) discrepancy `217855 / 9390006 ≠ 0`.
3. **Three-parameter ASEP limit (`c = 0, d = 0`)** over an arbitrary field `K`:
   proves `NonDeg`, closed-form collapse of `d'_k`, `e'_k`, `g_k`, and the
   Brak-Moore (2015) determinant product `∏_{i=1}^n (q; q)_i (ab; q)_i`.
-/

@[expose] public section

namespace BrakMooreASEP

section GenericFiveParam

/-- Generic rational function field `ℚ(q, a, b, c, d)`. -/
abbrev GenericField := FractionRing (MvPolynomial (Fin 5) ℚ)

/-- Coordinate parameters `(q, a, b, c, d)` in `ℚ(q, a, b, c, d)` indexed by `Fin 5`. -/
noncomputable def genParam (i : Fin 5) : GenericField :=
  algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X i)

private lemma algebraMap_ne_zero_of_eval (v : Fin 5 → ℚ) (p : MvPolynomial (Fin 5) ℚ)
    (hp : MvPolynomial.eval v p ≠ 0) :
    algebraMap (MvPolynomial (Fin 5) ℚ) GenericField p ≠ 0 := by
  intro h
  have hp0 : p = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 5) ℚ) GenericField (by simpa using h)
  rw [hp0, map_zero] at hp
  exact hp rfl

/-- `NonDeg` holds unconditionally in the generic rational function field `ℚ(q, a, b, c, d)`. -/
theorem generic_nonDeg :
    NonDeg (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) where
  q_ne_zero := by
    refine algebraMap_ne_zero_of_eval (fun i => if i = 0 then (1 : ℚ) else 0)
      (MvPolynomial.X 0) ?_
    simp
  denom_ne_zero m hm := by
    have hq : genParam 0 ≠ 0 := by
      refine algebraMap_ne_zero_of_eval (fun i => if i = 0 then (1 : ℚ) else 0)
        (MvPolynomial.X 0) ?_
      simp
    set r : ℕ := (m + 2).toNat
    have hr : (r : ℤ) = m + 2 := by omega
    have hmul :
        genParam 0 ^ 2 *
          (1 - genParam 1 * genParam 2 * genParam 3 * genParam 4 * genParam 0 ^ m) =
        algebraMap (MvPolynomial (Fin 5) ℚ) GenericField
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
              MvPolynomial.X 0 ^ r) := by
      have hz : genParam 0 ^ 2 * genParam 0 ^ m = genParam 0 ^ r := by
        rw [← zpow_ofNat, ← zpow_add₀ hq]
        have heq : (2 : ℤ) + m = (r : ℤ) := by omega
        rw [heq, zpow_natCast]
      simp only [genParam, map_sub, map_mul, map_pow]
      have htmp :
          (algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 0)) ^ 2 *
            (1 - algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 1) *
              algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 2) *
              algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 3) *
              algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 4) *
              (algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 0)) ^ m) =
          (algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 0)) ^ 2 -
            algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 1) *
              algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 2) *
              algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 3) *
              algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 4) *
              ((algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 0)) ^ 2 *
                (algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X 0)) ^ m) := by
        ring
      rw [htmp]
      exact congrArg (fun t => _ - _ * t) hz
    intro hzero
    rw [hzero, mul_zero] at hmul
    refine algebraMap_ne_zero_of_eval (fun i => if i = 0 then (1 : ℚ) else 0) _ ?_ hmul.symm
    simp

/-- Every diagonal ratio `g_k` is nonzero in `ℚ(q, a, b, c, d)`. -/
theorem generic_g_ne_zero (k : ℕ) :
    g (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) k ≠ 0 := by
  have hnd := generic_nonDeg
  unfold g gInt
  have hd1 : 1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
      genParam 0 ^ (2 * (k : ℤ) - 1) ≠ 0 := hnd.denom_ne_zero (2 * k - 1) (by omega)
  have hd2 : 1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
      genParam 0 ^ (2 * (k : ℤ)) ≠ 0 := hnd.denom_ne_zero (2 * k) (by omega)
  have hd3 : 1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
      genParam 0 ^ (2 * (k : ℤ) + 1) ≠ 0 := hnd.denom_ne_zero (2 * k + 1) (by omega)
  have hden : (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
        genParam 0 ^ (2 * (k : ℤ) - 1)) *
      (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
        genParam 0 ^ (2 * (k : ℤ))) ^ 2 *
      (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
        genParam 0 ^ (2 * (k : ℤ) + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd1 (pow_ne_zero 2 hd2)) hd3
  have hn1 : 1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
      genParam 0 ^ ((k : ℤ) - 1) ≠ 0 := hnd.denom_ne_zero ((k : ℤ) - 1) (by omega)
  have hn2 : 1 - genParam 0 ^ ((k : ℤ) + 1) ≠ 0 := by
    have heq : 1 - genParam 0 ^ ((k : ℤ) + 1) =
        algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (1 - MvPolynomial.X 0 ^ (k + 1)) := by
      have : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast]
      simp [genParam]
    rw [heq]
    refine algebraMap_ne_zero_of_eval (fun _ => (0 : ℚ)) _ ?_
    simp
  have hpair : ∀ (i j : Fin 5), 1 - genParam i * genParam j * genParam 0 ^ (k : ℤ) ≠ 0 := by
    intro i j
    have heq : 1 - genParam i * genParam j * genParam 0 ^ (k : ℤ) =
        algebraMap (MvPolynomial (Fin 5) ℚ) GenericField
          (1 - MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X 0 ^ k) := by
      rw [zpow_natCast]
      simp [genParam]
    rw [heq]
    refine algebraMap_ne_zero_of_eval (fun _ => (0 : ℚ)) _ ?_
    simp
  have hnum :
      (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) * genParam 0 ^ ((k : ℤ) - 1)) *
        (1 - genParam 0 ^ ((k : ℤ) + 1)) *
        (1 - genParam 1 * genParam 2 * genParam 0 ^ (k : ℤ)) *
        (1 - genParam 2 * genParam 3 * genParam 0 ^ (k : ℤ)) *
        (1 - genParam 1 * genParam 4 * genParam 0 ^ (k : ℤ)) *
        (1 - genParam 3 * genParam 4 * genParam 0 ^ (k : ℤ)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero hn1 hn2) (hpair 1 2))
          (hpair 2 3))
        (hpair 1 4))
      (hpair 3 4)
  exact div_ne_zero hnum hden

/-- Control 1: Unconditional unique existence and LDU factorization in the generic
five-parameter rational function field `ℚ(q, a, b, c, d)`. -/
theorem generic_brak_moore_unconditional :
    ∃! L : Alg GenericField →ₗ[GenericField] GenericField,
      IsASEPFunctional (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) L ∧
      ∀ n : ℕ,
        BSub L n =
          LSub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n *
          DSub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n *
          USub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n := by
  have hmain := brak_moore_conjecture_one generic_nonDeg
  obtain ⟨L0, hL0, huniq⟩ := hmain.1
  refine ⟨L0, ⟨hL0, (hmain.2.2.1 L0 hL0).2⟩, ?_⟩
  intro L ⟨hL, _⟩
  exact huniq L hL

/-- Generic failure of printed Eq. (3.26) in Brak-Moore (2019): over `ℚ(q, a, b, c, d)`,
for every `m : ℕ`, the printed Eq. (3.26) RHS differs strictly from `(L⁻¹ B)_{m+2,m}`. -/
theorem generic_eq326_printed_ne_zero
    {L : Alg GenericField →ₗ[GenericField] GenericField}
    (hL : IsASEPFunctional (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) L)
    (m : ℕ) :
    LBEntry (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) L (m + 2) m ≠
      eq326PrintedRHS (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) L m m := by
  have hnd := generic_nonDeg
  have hq : genParam 0 ≠ 0 := hnd.q_ne_zero
  intro heq
  have hdisc := eq326_printed_discrepancy hnd hL m
  rw [heq, sub_self] at hdisc
  have hb : genParam 2 ≠ 0 := by
    refine algebraMap_ne_zero_of_eval (fun _ => (1 : ℚ)) (MvPolynomial.X 2) (by simp)
  have hd : genParam 4 ≠ 0 := by
    refine algebraMap_ne_zero_of_eval (fun _ => (1 : ℚ)) (MvPolynomial.X 4) (by simp)
  have hD : ∀ n : ℕ, DSeq (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n ≠ 0 := by
    intro n
    induction n with
    | zero => simp [DSeq_zero]
    | succ k ih => rw [DSeq_succ]; exact mul_ne_zero ih (generic_g_ne_zero k)
  have h1g : 1 - g (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) m ≠ 0 := by
    intro h1
    have hg1 : g (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) m = 1 :=
      (sub_eq_zero.mp h1).symm
    unfold g gInt at hg1
    dsimp only at hg1
    have hd1 : 1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
        genParam 0 ^ (2 * (m : ℤ) - 1) ≠ 0 := hnd.denom_ne_zero (2 * m - 1) (by omega)
    have hd2 : 1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
        genParam 0 ^ (2 * (m : ℤ)) ≠ 0 := hnd.denom_ne_zero (2 * m) (by omega)
    have hd3 : 1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
        genParam 0 ^ (2 * (m : ℤ) + 1) ≠ 0 := hnd.denom_ne_zero (2 * m + 1) (by omega)
    have hden : (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
          genParam 0 ^ (2 * (m : ℤ) - 1)) *
        (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
          genParam 0 ^ (2 * (m : ℤ))) ^ 2 *
        (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
          genParam 0 ^ (2 * (m : ℤ) + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd1 (pow_ne_zero 2 hd2)) hd3
    have hnum_eq :
        (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) * genParam 0 ^ ((m : ℤ) - 1)) *
          (1 - genParam 0 ^ ((m : ℤ) + 1)) *
          (1 - genParam 1 * genParam 2 * genParam 0 ^ (m : ℤ)) *
          (1 - genParam 2 * genParam 3 * genParam 0 ^ (m : ℤ)) *
          (1 - genParam 1 * genParam 4 * genParam 0 ^ (m : ℤ)) *
          (1 - genParam 3 * genParam 4 * genParam 0 ^ (m : ℤ)) =
        (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
            genParam 0 ^ (2 * (m : ℤ) - 1)) *
          (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
            genParam 0 ^ (2 * (m : ℤ))) ^ 2 *
          (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
            genParam 0 ^ (2 * (m : ℤ) + 1)) := by
      rwa [div_eq_one_iff_eq hden] at hg1
    have hq_mul : genParam 0 *
        ((1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) * genParam 0 ^ ((m : ℤ) - 1)) *
          (1 - genParam 0 ^ ((m : ℤ) + 1)) *
          (1 - genParam 1 * genParam 2 * genParam 0 ^ (m : ℤ)) *
          (1 - genParam 2 * genParam 3 * genParam 0 ^ (m : ℤ)) *
          (1 - genParam 1 * genParam 4 * genParam 0 ^ (m : ℤ)) *
          (1 - genParam 3 * genParam 4 * genParam 0 ^ (m : ℤ)) -
        (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
            genParam 0 ^ (2 * (m : ℤ) - 1)) *
          (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
            genParam 0 ^ (2 * (m : ℤ))) ^ 2 *
          (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
            genParam 0 ^ (2 * (m : ℤ) + 1))) = 0 := by
      rw [hnum_eq, sub_self, mul_zero]
    let pPoly : MvPolynomial (Fin 5) ℚ :=
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4
    let diffPoly : MvPolynomial (Fin 5) ℚ :=
      (MvPolynomial.X 0 - pPoly * MvPolynomial.X 0 ^ m) *
        (1 - MvPolynomial.X 0 ^ (m + 1)) *
        (1 - MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 0 ^ m) *
        (1 - MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 0 ^ m) *
        (1 - MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 0 ^ m) *
        (1 - MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 0 ^ m) -
      (MvPolynomial.X 0 - pPoly * MvPolynomial.X 0 ^ (2 * m)) *
        (1 - pPoly * MvPolynomial.X 0 ^ (2 * m)) ^ 2 *
        (1 - pPoly * MvPolynomial.X 0 ^ (2 * m + 1))
    have hmap : algebraMap (MvPolynomial (Fin 5) ℚ) GenericField diffPoly = 0 := by
      rw [← hq_mul]
      have hz1 : genParam 0 * genParam 0 ^ ((m : ℤ) - 1) = genParam 0 ^ m := by
        rw [zpow_sub₀ hq, zpow_natCast, zpow_one, mul_div_cancel₀ _ hq]
      have hz2 : genParam 0 ^ ((m : ℤ) + 1) = genParam 0 ^ (m + 1) := by
        have : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_natCast]
      have hz3 : genParam 0 * genParam 0 ^ (2 * (m : ℤ) - 1) = genParam 0 ^ (2 * m) := by
        have : 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by omega
        rw [zpow_sub₀ hq, this, zpow_natCast, zpow_one, mul_div_cancel₀ _ hq]
      have hz4 : genParam 0 ^ (2 * (m : ℤ)) = genParam 0 ^ (2 * m) := by
        have : 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by omega
        rw [this, zpow_natCast]
      have hz5 : genParam 0 ^ (2 * (m : ℤ) + 1) = genParam 0 ^ (2 * m + 1) := by
        have : 2 * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_natCast]
      have hfactor1 : genParam 0 * (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
            genParam 0 ^ ((m : ℤ) - 1)) =
          genParam 0 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) * genParam 0 ^ m := by
        calc
          genParam 0 * (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
              genParam 0 ^ ((m : ℤ) - 1))
            = genParam 0 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
                (genParam 0 * genParam 0 ^ ((m : ℤ) - 1)) := by ring
          _ = genParam 0 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
                genParam 0 ^ m := by rw [hz1]
      have hfactor2 : genParam 0 * (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
            genParam 0 ^ (2 * (m : ℤ) - 1)) =
          genParam 0 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
            genParam 0 ^ (2 * m) := by
        calc
          genParam 0 * (1 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
              genParam 0 ^ (2 * (m : ℤ) - 1))
            = genParam 0 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
                (genParam 0 * genParam 0 ^ (2 * (m : ℤ) - 1)) := by ring
          _ = genParam 0 - P (genParam 1) (genParam 2) (genParam 3) (genParam 4) *
                genParam 0 ^ (2 * m) := by rw [hz3]
      have halgX : ∀ i : Fin 5,
          algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X i) = genParam i :=
        fun _ => rfl
      simp only [diffPoly, pPoly, map_sub, map_mul, map_pow, map_one, halgX]
      rw [hz2, hz4, hz5, zpow_natCast, mul_sub (genParam 0)]
      refine congrArg₂ (· - ·) ?_ ?_
      · simp only [← mul_assoc]
        unfold P at hfactor1 ⊢
        rw [hfactor1]
      · simp only [← mul_assoc]
        unfold P at hfactor2 ⊢
        rw [hfactor2]
    refine algebraMap_ne_zero_of_eval (fun i => if i = 0 then (1 / 2 : ℚ) else 0) diffPoly ?_ hmap
    simp only [diffPoly, pPoly, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X,
      ↓reduceIte, Fin.isValue, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, zero_mul, mul_zero,
      sub_zero, one_pow, mul_one]
    have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ (m + 1) := by positivity
    linarith
  have hprod :
      -genParam 2 * genParam 4 * genParam 0 ^ m *
        (1 - g (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) m) *
        DSeq (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) (m + 1) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hd) (pow_ne_zero m hq))
        h1g)
      (hD (m + 1))
  exact hprod hdisc.symm

end GenericFiveParam

section RationalWitnesses

private lemma zpow_half_le_four (m : ℤ) (hm : -2 ≤ m) : ((1 / 2 : ℚ) ^ m) ≤ 4 := by
  set r : ℕ := (m + 2).toNat
  have hr : m = (r : ℤ) - 2 := by omega
  rw [hr, zpow_sub₀ (by norm_num : (1 / 2 : ℚ) ≠ 0), zpow_natCast, zpow_ofNat]
  have hle : (1 / 2 : ℚ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsq : (1 / 2 : ℚ) ^ 2 = 1 / 4 := by norm_num
  rw [hsq]
  linarith

/-- Control 2a: `NonDeg` holds at the concrete 5-parameter rational witness
`(1/2, 1/2, 1/3, 1/5, 1/7)`. -/
theorem rat_witness_nonDeg :
    NonDeg (1 / 2 : ℚ) (1 / 2) (1 / 3) (1 / 5) (1 / 7) where
  q_ne_zero := by norm_num
  denom_ne_zero m hm := by
    have hle := zpow_half_le_four m hm
    have hpos : (0 : ℚ) < 1 - (1 / 2 : ℚ) * (1 / 3) * (1 / 5) * (1 / 7) * (1 / 2 : ℚ) ^ m := by
      linarith
    exact ne_of_gt hpos

/-- Control 2b: Explicit nontrivial determinant witness at `(1/2, 1/2, 1/3, 1/5, 1/7 : ℚ)`. -/
theorem rat_witness_nontrivial_det :
    ∃ L : Alg ℚ →ₗ[ℚ] ℚ,
      IsASEPFunctional (1 / 2 : ℚ) (1 / 2) (1 / 3) (1 / 5) (1 / 7) L ∧
      (BSub L 0).det = 1 ∧
      (BSub L 1).det = g (1 / 2 : ℚ) (1 / 2) (1 / 3) (1 / 5) (1 / 7) 0 ∧
      (BSub L 1).det ≠ 0 := by
  have hmain := brak_moore_conjecture_one rat_witness_nonDeg
  obtain ⟨L, hL, _⟩ := hmain.1
  have hdet0 := (hmain.2.2.2 L hL 0).1
  have hdet1 := (hmain.2.2.2 L hL 1).1
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, DSeq_zero, DSeq_succ,
    one_mul] at hdet0 hdet1
  refine ⟨L, hL, hdet0, hdet1, ?_⟩
  rw [hdet1]
  unfold g gInt P
  norm_num

/-- `NonDeg` holds at the physical five-parameter ASEP benchmark
`(1/2, 2/3, 3/4, -1/5, -1/7 : ℚ)` from Section 6.2 of the paper. -/
theorem phys_witness_nonDeg :
    NonDeg (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) where
  q_ne_zero := by norm_num
  denom_ne_zero m hm := by
    have hle := zpow_half_le_four m hm
    have hpos :
        (0 : ℚ) < 1 - (2 / 3 : ℚ) * (3 / 4) * (-1 / 5) * (-1 / 7) * (1 / 2 : ℚ) ^ m := by
      linarith
    exact ne_of_gt hpos

/-- Control 2c: Exact rational verification of the physical five-parameter ASEP benchmark
`(1/2, 2/3, 3/4, -1/5, -1/7 : ℚ)` (paper Section 6.2), including the exact printed
Eq. (3.26) discrepancy `217855 / 9390006 ≠ 0`. -/
theorem phys_witness_benchmark :
    ∃ L : Alg ℚ →ₗ[ℚ] ℚ,
      IsASEPFunctional (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) L ∧
      d' (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) 0 = 2 / 3 ∧
      e' (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) 0 = 5 / 9 ∧
      g (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) 0 = 1190 / 3753 ∧
      (BSub L 0).det = 1 ∧
      (BSub L 1).det = 1190 / 3753 ∧
      LBEntry (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) L 2 0 -
        eq326PrintedRHS (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) L 0 0 =
        217855 / 9390006 ∧
      LBEntry (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) L 2 0 ≠
        eq326PrintedRHS (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) L 0 0 := by
  have hnd := phys_witness_nonDeg
  have hmain := brak_moore_conjecture_one hnd
  obtain ⟨L, hL, _⟩ := hmain.1
  have hd0 : d' (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) 0 = 2 / 3 := by
    rw [d'_zero hnd]; unfold P; norm_num
  have he0 : e' (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) 0 = 5 / 9 := by
    rw [e'_zero hnd]; unfold P; norm_num
  have hg0 : g (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) 0 = 1190 / 3753 := by
    unfold g gInt P; norm_num
  have hdet0 : (BSub L 0).det = 1 := by
    have h := (hmain.2.2.2 L hL 0).1
    simpa [DSeq_zero] using h
  have hdet1 : (BSub L 1).det = 1190 / 3753 := by
    have h := (hmain.2.2.2 L hL 1).1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, DSeq_zero, DSeq_succ,
      one_mul] at h
    rw [h, hg0]
  have hdisc :
      LBEntry (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) L 2 0 -
        eq326PrintedRHS (1 / 2 : ℚ) (2 / 3) (3 / 4) (-1 / 5) (-1 / 7) L 0 0 =
        217855 / 9390006 := by
    rw [eq326_printed_discrepancy hnd hL 0, DSeq_succ, DSeq_zero, one_mul, hg0]
    norm_num
  refine ⟨L, hL, hd0, he0, hg0, hdet0, hdet1, hdisc, ?_⟩
  intro heq
  rw [heq, sub_self] at hdisc
  norm_num at hdisc

end RationalWitnesses

section ThreeParameterLimit

variable {K : Type*} [Field K]

/-- Control 3: Three-parameter ASEP limit (`c = 0, d = 0`) satisfies `NonDeg` over any
field `K` for every `q ≠ 0`, confirming zero hidden division by `ac` or `bd`. -/
theorem three_param_nonDeg {q a b : K} (hq : q ≠ 0) : NonDeg q a b 0 0 where
  q_ne_zero := hq
  denom_ne_zero m _ := by simp

/-- Collapse of `d'_k` to `b * q^k` in the three-parameter limit `c = d = 0`. -/
theorem d'_three_param {q a b : K} (hq : q ≠ 0) (k : ℕ) :
    d' q a b 0 0 k = b * q ^ k := by
  have hnd := three_param_nonDeg (a := a) (b := b) hq
  rw [d'_eq_split hnd k]
  unfold P alpha beta
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  simp only [mul_zero, zero_mul, add_zero, sub_zero, mul_one]
  rw [div_eq_iff hq2]
  ring

/-- Collapse of `e'_k` to `a * q^k` in the three-parameter limit `c = d = 0`. -/
theorem e'_three_param {q a b : K} (hq : q ≠ 0) (k : ℕ) :
    e' q a b 0 0 k = a * q ^ k := by
  have hnd := three_param_nonDeg (a := a) (b := b) hq
  rw [e'_eq_split hnd k]
  unfold P alpha beta
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  simp only [mul_zero, zero_mul, add_zero, sub_zero, mul_one]
  rw [div_eq_iff hq2]
  ring

/-- Collapse of `g_k` to `(1 - q^(k+1)) * (1 - a * b * q^k)` in the three-parameter limit. -/
theorem g_three_param {q a b : K} (hq : q ≠ 0) (k : ℕ) :
    g q a b 0 0 k = (1 - q ^ (k + 1)) * (1 - a * b * q ^ k) := by
  unfold g gInt P
  have h1 : q ^ ((k : ℤ) + 1) = q ^ (k + 1) := by
    have : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]
  rw [h1, zpow_natCast]
  have _ := hq
  simp

/-- Collapse of the Askey-Wilson determinant formula to the Brak-Moore (2015)
three-parameter determinant `det B^{(n)} = ∏_{i=1}^n (q; q)_i (ab; q)_i` (Remark 4.3). -/
theorem three_param_det_collapse {q a b : K} (hq : q ≠ 0)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b 0 0 L) (n : ℕ) :
    (BSub L n).det = ∏ i ∈ Finset.Icc 1 n, qpoch q q i * qpoch (a * b) q i := by
  have hnd := three_param_nonDeg (a := a) (b := b) hq
  have hdet := (bimoment_det_formula hnd hL n).2
  rw [hdet]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp0 : P a b 0 0 = 0 := by simp [P]
  have hq0 : ∀ (p : K), qpoch 0 p i = 1 := by
    intro p
    simp [qpoch]
  simp [hp0, hq0]

end ThreeParameterLimit

end BrakMooreASEP
