module

public import BrakMooreASEP

/-!
# Unconditional LDU decomposition of the five-parameter ASEP bimoment matrix

This module proves the five theorems matching `Challenge.lean`, backed by the complete
`BrakMooreASEP` library formalizing [the manuscript](https://doi.org/10.5281/zenodo.25065813).
-/

@[expose] public section

open BrakMooreASEP

/-- Theorem 1 (Unconditional Resolution of Brak-Moore Conjecture 1). -/
theorem brak_moore_conjecture_one
    {K : Type*} [Field K] {q a b c d : K} (hnd : NonDeg q a b c d) :
    (∃! L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      ∀ w : Alg K, L w = (evalOp q a b c d w (Finsupp.single 0 1)) 0) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      (∀ i j : ℕ,
        L (genD K ^ i * genE K ^ j) =
          ∑ k ∈ Finset.range (min i j + 1),
            LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j) ∧
      (∀ n : ℕ,
        BSub L n = LSub q a b c d n * DSub q a b c d n * USub q a b c d n)) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      ∀ n : ℕ,
        (BSub L n).det = ∏ k ∈ Finset.range (n + 1), DSeq q a b c d k ∧
        (BSub L n).det =
          ∏ i ∈ Finset.Icc 1 n,
            (qpoch (P a b c d / q) q i * qpoch q q i * qpoch (a * b) q i *
              qpoch (b * c) q i * qpoch (a * d) q i * qpoch (c * d) q i) /
            (qpoch (P a b c d / q) (q ^ 2) i * qpoch (P a b c d) (q ^ 2) i *
              qpoch (P a b c d) (q ^ 2) i * qpoch (P a b c d * q) (q ^ 2) i)) :=
  BrakMooreASEP.brak_moore_conjecture_one hnd

/-- Uniqueness of the unit-triangular LDU decomposition whenever `g_k ≠ 0` for all `k`. -/
theorem brak_moore_ldu_unique {K : Type*} [Field K] {q a b c d : K} (hnd : NonDeg q a b c d)
    (hg : ∀ k : ℕ, g q a b c d k ≠ 0)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L)
    (L' U' : ℕ → ℕ → K) (D' : ℕ → K)
    (hL'_lt : ∀ i j, i < j → L' i j = 0) (hL'_diag : ∀ i, L' i i = 1)
    (hU'_lt : ∀ i j, j < i → U' i j = 0) (hU'_diag : ∀ j, U' j j = 1)
    (hfac : ∀ i j : ℕ, L (genD K ^ i * genE K ^ j) =
      ∑ k ∈ Finset.range (min i j + 1), L' i k * D' k * U' k j) :
    L' = LMat q a b c d ∧ D' = DSeq q a b c d ∧ U' = UMat q a b c d :=
  BrakMooreASEP.ldu_unique hnd hg hL L' U' D' hL'_lt hL'_diag hU'_lt hU'_diag hfac

/-- Corollary 1(a): Unconditional invertibility and explicit two-sided inverses. -/
theorem brak_moore_explicit_inverses {K : Type*} [Field K] {q a b c d : K}
    (hnd : NonDeg q a b c d) (n : ℕ) :
    IsUnit (LSub q a b c d n) ∧ IsUnit (USub q a b c d n) ∧
    LSub q a b c d n * LInvSub q a b c d n = 1 ∧
    LInvSub q a b c d n * LSub q a b c d n = 1 ∧
    USub q a b c d n * UInvSub q a b c d n = 1 ∧
    UInvSub q a b c d n * USub q a b c d n = 1 :=
  BrakMooreASEP.unlocked_cor1_a hnd n

/-- Remark 4.2: Exact corrected `(L⁻¹ B)_{r+2, m}` recursion and exact printed Eq. (3.26)
discrepancy. -/
theorem brak_moore_eq326_correction_and_discrepancy {K : Type*} [Field K] {q a b c d : K}
    (hnd : NonDeg q a b c d) {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) :
    (∀ r m : ℕ,
      LBEntry q a b c d L (r + 2) m =
        (if m = 0 then 0 else (1 - q ^ m) * LBEntry q a b c d L (r + 1) (m - 1))
          + ((b + d) * q ^ m - d' q a b c d (r + 1)) * LBEntry q a b c d L (r + 1) m
          - b * d * q ^ m * LBEntry q a b c d L (r + 1) (m + 1)
          + b * d * q ^ r * g q a b c d r * LBEntry q a b c d L r m) ∧
    (∀ m : ℕ,
      LBEntry q a b c d L (m + 2) m - eq326PrintedRHS q a b c d L m m =
        -b * d * q ^ m * (1 - g q a b c d m) * DSeq q a b c d (m + 1)) :=
  ⟨fun r m => BrakMooreASEP.eq326_corrected_recursion hL r m,
   fun m => BrakMooreASEP.eq326_printed_discrepancy hnd hL m⟩

/-- Generic five-parameter non-vacuity over `ℚ(q, a, b, c, d)` and three-parameter ASEP
determinant collapse (`c = d = 0`). -/
theorem brak_moore_generic_and_three_param {K : Type*} [Field K] :
    (∃! L : Alg GenericField →ₗ[GenericField] GenericField,
      IsASEPFunctional (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) L ∧
      ∀ n : ℕ,
        BSub L n =
          LSub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n *
          DSub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n *
          USub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n) ∧
    (∀ {q a b : K} (_hq : q ≠ 0) {L : Alg K →ₗ[K] K} (_hL : IsASEPFunctional q a b 0 0 L)
      (n : ℕ),
      (BSub L n).det = ∏ i ∈ Finset.Icc 1 n, qpoch q q i * qpoch (a * b) q i) :=
  ⟨BrakMooreASEP.generic_brak_moore_unconditional,
   fun {_ _ _} hq {_} hL n => BrakMooreASEP.three_param_det_collapse hq hL n⟩

#print axioms _root_.brak_moore_conjecture_one
#print axioms brak_moore_ldu_unique
#print axioms brak_moore_explicit_inverses
#print axioms brak_moore_eq326_correction_and_discrepancy
#print axioms brak_moore_generic_and_three_param
