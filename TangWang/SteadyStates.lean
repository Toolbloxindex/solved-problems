module

public import TangWang.InflectionInduction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# SteadyStates: Upper Bound, Nondegeneracy, Stability, Corollary 3, and Attainment

This module completes the proof of Theorem 1 and Corollary 3 of `ALL-ODD-ORDERS.md`
for every odd `n ≥ 3` and every integer `m ≥ 2`:

1. **Part A (Upper Bound `≤ 3`):** Directly reuses `zeros_ncard_le_one_of_deriv_pos_at_zeros`,
   `rolle_ncard_le`, `finite_and_ncard_le_of_bijOn`, and `no_four_distinct_of_ncard_le_three`
   from `CrntCore.lean` together with Lemma 2 (`InflectionInduction.lean`).
2. **Part B (Automatic Nondegeneracy at Maximum):** Defines the exact mass-action Jacobian
   `P.jacobian x`, proves it equals the literal partial derivatives of `P.vectorField`,
   proves the exact determinant identity `det (P.jacobian (P.chainVec t)) = (c - G'(t)) * ∏ a_i x_i(t)`,
   and combines with double-Rolle stationary-root exclusion to prove `S.ncard = 3 → ∀ x ∈ S, det (Df(x)) ≠ 0`.
3. **Part C (Endpoint Signs `-`, `+`, `-` and Spectral Stability):** Proves that when 3 distinct
   positive steady states occur with `t₁ < t₂ < t₃`, `c - G'(t₁) < 0`, `c - G'(t₂) > 0`, `c - G'(t₃) < 0`.
   Proves the full spectral stability dichotomy:
   - whenever `c - G'(t) < 0`, EVERY complex eigenvalue `λ ∈ ℂ` of `Df(x(t))` satisfies `λ.re < 0`
     (Hurwitz / locally exponentially stable), via scaled sign-conjugation and maximum-modulus
     irreducible diagonal dominance;
   - whenever `c - G'(t) > 0`, `Df(x(t))` admits a strictly positive real eigenvalue `λ > 0`
     (linearly unstable), via `det (-Df(x(t))) < 0` and IVT on `charpoly`.
4. **Part D (Corollary 3):** For every anchor `t₀ ∈ P.domChain`, every strict lower sublevel set
   of the extended anchored secant slope `H(t) = (G(t) - G(t₀)) / (t - t₀)` (`H(t₀) = G'(t₀)`)
   is convex (empty or an interval).
5. **Part E (Unconditional Constructive Attainment):** For every odd `n ≥ 3` and every `m ≥ 2`,
   constructs an explicit positive physical `SequestrationNetwork n m` attaining exactly 3 distinct
   nondegenerate positive steady states with stability pattern (Hurwitz stable, unstable, Hurwitz stable).
-/

@[expose] public section

namespace TangWang

open scoped Matrix

namespace ChainParams

variable {n : ℕ} (P : ChainParams n)

/-! ## Part A: Upper Bound of At Most Three Positive Steady States -/

/-- `G''` has at most 1 zero on `P.domChain` (direct reuse of `CrntCore.lean` + Lemma 2). -/
theorem second_deriv_zeros_ncard_le_one (hn_odd : Odd n) (hn3 : 3 ≤ n) :
    {t ∈ P.domChain | deriv (deriv P.terminalLoss) t = 0}.Finite ∧
    {t ∈ P.domChain | deriv (deriv P.terminalLoss) t = 0}.ncard ≤ 1 := by
  have hG3 := P.hasDeriv3On_terminalLoss (by omega)
  exact zeros_ncard_le_one_of_deriv_pos_at_zeros P.convex_domChain hG3.deriv3
    fun t ht hG2 => P.terminalLoss_third_deriv_pos_of_second_deriv_zero hn_odd hn3 ht hG2

/-- `R' = c - G'` has at most 2 zeros on `P.domChain` (direct reuse of `rolle_ncard_le`). -/
theorem residual_deriv_zeros_ncard_le_two (hn_odd : Odd n) (hn3 : 3 ≤ n) :
    {t ∈ P.domChain | P.c - deriv P.terminalLoss t = 0}.Finite ∧
    {t ∈ P.domChain | P.c - deriv P.terminalLoss t = 0}.ncard ≤ 2 := by
  have h2 := P.second_deriv_zeros_ncard_le_one hn_odd hn3
  have hneg_eq : {t ∈ P.domChain | -deriv (deriv P.terminalLoss) t = 0} =
      {t ∈ P.domChain | deriv (deriv P.terminalLoss) t = 0} := by
    ext t; simp [neg_eq_zero]
  have h2' : {t ∈ P.domChain | -deriv (deriv P.terminalLoss) t = 0}.Finite ∧
      {t ∈ P.domChain | -deriv (deriv P.terminalLoss) t = 0}.ncard ≤ 1 := by
    rwa [hneg_eq]
  exact rolle_ncard_le P.convex_domChain
    (fun t ht => P.hasDerivAt_deriv_residual (by omega) ht) h2'.1 h2'.2

/-- `R(t) = b_n + c t - G(t)` has at most 3 zeros on `P.domChain`
(direct reuse of `rolle_ncard_le`). -/
theorem residual_zeros_ncard_le_three (hn_odd : Odd n) (hn3 : 3 ≤ n) :
    {t ∈ P.domChain | P.residual t = 0}.Finite ∧
    {t ∈ P.domChain | P.residual t = 0}.ncard ≤ 3 := by
  have h1 := P.residual_deriv_zeros_ncard_le_two hn_odd hn3
  exact rolle_ncard_le P.convex_domChain
    (fun t ht => P.hasDerivAt_residual (by omega) ht) h1.1 h1.2

/-- **Part A (General Chain Form):** `P.seqSteadyStates` is finite with `ncard ≤ 3`
(direct reuse of `finite_and_ncard_le_of_bijOn` from `CrntCore.lean`). -/
theorem seqSteadyStates_finite_and_ncard_le_three (hn_odd : Odd n) (hn3 : 3 ≤ n) :
    P.seqSteadyStates.Finite ∧ P.seqSteadyStates.ncard ≤ 3 := by
  have h3 := P.residual_zeros_ncard_le_three hn_odd hn3
  exact finite_and_ncard_le_of_bijOn (P.chainVec_bijOn (by omega)) h3.1 h3.2

/-- Corollary: no 4 pairwise distinct positive steady states exist
(direct reuse of `no_four_distinct_of_ncard_le_three` from `CrntCore.lean`). -/
theorem no_four_distinct_seqSteadyStates (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {x₁ x₂ x₃ x₄ : Fin n → ℝ}
    (h1 : P.IsSeqSteadyState x₁) (h2 : P.IsSeqSteadyState x₂)
    (h3 : P.IsSeqSteadyState x₃) (h4 : P.IsSeqSteadyState x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False := by
  have hb := P.seqSteadyStates_finite_and_ncard_le_three hn_odd hn3
  exact no_four_distinct_of_ncard_le_three hb.1 hb.2 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34

/-! ## Part B: Stationary-Root Exclusion, Exact Jacobian, and Automatic Nondegeneracy -/

/-- Double-Rolle stationary-root exclusion: if `t₁ < t₂ < t₃` are three zeros of `P.residual`
in `P.domChain`, then ALL THREE are simple (`P.c - deriv P.terminalLoss t_k ≠ 0`). -/
theorem residual_deriv_ne_zero_of_three_roots (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {t₁ t₂ t₃ : ℝ} (ht₁ : t₁ ∈ P.domChain) (ht₂ : t₂ ∈ P.domChain) (ht₃ : t₃ ∈ P.domChain)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hr₁ : P.residual t₁ = 0) (hr₂ : P.residual t₂ = 0) (hr₃ : P.residual t₃ = 0) :
    P.c - deriv P.terminalLoss t₁ ≠ 0 ∧
    P.c - deriv P.terminalLoss t₂ ≠ 0 ∧
    P.c - deriv P.terminalLoss t₃ ≠ 0 := by
  have hno3 := (finite_and_ncard_le_iff_no_strictMono).mp
    (P.residual_deriv_zeros_ncard_le_two hn_odd hn3)
  -- Rolle on `[t₁, t₂]` and `[t₂, t₃]` yields `u₁ ∈ (t₁, t₂)` and `u₂ ∈ (t₂, t₃)` where `R' = 0`.
  have hsub12 : Set.Icc t₁ t₂ ⊆ P.domChain := P.convex_domChain.ordConnected.out ht₁ ht₂
  have hsub23 : Set.Icc t₂ t₃ ⊆ P.domChain := P.convex_domChain.ordConnected.out ht₂ ht₃
  have hcont12 : ContinuousOn P.residual (Set.Icc t₁ t₂) :=
    fun x hx => (P.hasDerivAt_residual (by omega) (hsub12 hx)).continuousAt.continuousWithinAt
  have hcont23 : ContinuousOn P.residual (Set.Icc t₂ t₃) :=
    fun x hx => (P.hasDerivAt_residual (by omega) (hsub23 hx)).continuousAt.continuousWithinAt
  obtain ⟨u₁, hu₁_Ioo, hu₁_zero⟩ := exists_hasDerivAt_eq_zero h12 hcont12 (by rw [hr₁, hr₂])
    (fun x hx => P.hasDerivAt_residual (by omega) (hsub12 (Set.Ioo_subset_Icc_self hx)))
  obtain ⟨u₂, hu₂_Ioo, hu₂_zero⟩ := exists_hasDerivAt_eq_zero h23 hcont23 (by rw [hr₂, hr₃])
    (fun x hx => P.hasDerivAt_residual (by omega) (hsub23 (Set.Ioo_subset_Icc_self hx)))
  have hu₁_mem : u₁ ∈ P.domChain := hsub12 (Set.Ioo_subset_Icc_self hu₁_Ioo)
  have hu₂_mem : u₂ ∈ P.domChain := hsub23 (Set.Ioo_subset_Icc_self hu₂_Ioo)
  have hstrict3 : ∀ a b c : ℝ, a < b → b < c → StrictMono ![a, b, c] := by
    intro a b c hab hbc i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    refine hno3 ![t₁, u₁, u₂] (hstrict3 t₁ u₁ u₂ hu₁_Ioo.1 (hu₁_Ioo.2.trans hu₂_Ioo.1)) ?_
    intro i; fin_cases i
    · exact ⟨ht₁, hz⟩
    · exact ⟨hu₁_mem, hu₁_zero⟩
    · exact ⟨hu₂_mem, hu₂_zero⟩
  · intro hz
    refine hno3 ![u₁, t₂, u₂] (hstrict3 u₁ t₂ u₂ hu₁_Ioo.2 hu₂_Ioo.1) ?_
    intro i; fin_cases i
    · exact ⟨hu₁_mem, hu₁_zero⟩
    · exact ⟨ht₂, hz⟩
    · exact ⟨hu₂_mem, hu₂_zero⟩
  · intro hz
    refine hno3 ![u₁, u₂, t₃] (hstrict3 u₁ u₂ t₃ (hu₁_Ioo.2.trans hu₂_Ioo.1) hu₂_Ioo.2) ?_
    intro i; fin_cases i
    · exact ⟨hu₁_mem, hu₁_zero⟩
    · exact ⟨hu₂_mem, hu₂_zero⟩
    · exact ⟨ht₃, hz⟩

/-- Exact Jacobian matrix `Df(x)` of `P.vectorField` at `x : Fin n → ℝ`. -/
def jacobian (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then
      -P.d i
      - (if h : 0 < i.val then
          P.a ⟨i.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h) i.isLt⟩ *
            x ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) i.isLt⟩
        else 0)
      - (if h : i.val + 1 < n then
          P.a ⟨i.val, Nat.lt_sub_of_add_lt h⟩ * x ⟨i.val + 1, h⟩
        else 0)
    else 0)
    + (if h : j.val + 1 = i.val then
        -P.a ⟨j.val, Nat.lt_sub_of_add_lt (h.symm ▸ i.isLt)⟩ * x i
      else 0)
    + (if h : i.val + 1 = j.val then
        -P.a ⟨i.val, Nat.lt_sub_of_add_lt (h.symm ▸ j.isLt)⟩ * x i
      else 0)
    + (if i.val + 1 = n ∧ j.val = 0 then P.c else 0)

/-- Verification that `P.jacobian x i j` is literally the partial derivative
`∂(P.vectorField · i)/∂x_j` at `x` for every `i, j : Fin n` (when `n ≥ 3`). -/
lemma hasDerivAt_vectorField_update (hn3 : 3 ≤ n) (x : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun s => P.vectorField (Function.update x j s) i)
      (P.jacobian x i j) (x j) := by
  have hcoord : ∀ (k : Fin n),
      HasDerivAt (fun s => Function.update x j s k) (if k = j then 1 else 0) (x j) := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      have hfn : (fun s => Function.update x k s k) = fun s => s := by
        ext s; exact Function.update_self k s x
      rw [hfn, ite_eq_left rfl]
      exact hasDerivAt_id' (x k)
    · have hfn : (fun s => Function.update x j s k) = fun _ => x k := by
        ext s; exact Function.update_of_ne hkj s x
      rw [hfn, ite_eq_right hkj]
      exact hasDerivAt_const (x j) (x k)
  have hpair : ∀ (m : ℕ) (hm : m + 1 < n),
      HasDerivAt (fun s => P.pairFlux (Function.update x j s) m)
        (P.a ⟨m, by omega⟩ *
          ((if (⟨m, by omega⟩ : Fin n) = j then 1 else 0) * x ⟨m + 1, hm⟩ +
           x ⟨m, by omega⟩ * (if (⟨m + 1, hm⟩ : Fin n) = j then 1 else 0))) (x j) := by
    intro m hm
    have hfn : (fun s => P.pairFlux (Function.update x j s) m) =
        fun s => P.a ⟨m, by omega⟩ *
          (Function.update x j s ⟨m, by omega⟩ * Function.update x j s ⟨m + 1, hm⟩) := by
      ext s; unfold pairFlux; rw [dite_eq_left hm]; ring
    rw [hfn]
    have h1 := hcoord ⟨m, by omega⟩
    have h2 := hcoord ⟨m + 1, hm⟩
    have hmul := h1.mul h2
    have hupd1 : Function.update x j (x j) ⟨m, by omega⟩ = x ⟨m, by omega⟩ := by simp
    have hupd2 : Function.update x j (x j) ⟨m + 1, hm⟩ = x ⟨m + 1, hm⟩ := by simp
    rw [hupd1, hupd2] at hmul
    exact hmul.const_mul (P.a ⟨m, by omega⟩)
  unfold vectorField
  have hfb : HasDerivAt
      (fun s => if h : i.val + 1 = n then P.c * Function.update x j s ⟨0, by omega⟩ else 0)
      (if i.val + 1 = n ∧ j.val = 0 then P.c else 0) (x j) := by
    by_cases hi : i.val + 1 = n
    · simp only [hi, ↓reduceDIte, true_and]
      have h0 := (hcoord ⟨0, by omega⟩).const_mul P.c
      refine h0.congr_deriv ?_
      by_cases hj : j.val = 0
      · have hj_eq : (⟨0, by omega⟩ : Fin n) = j := Fin.ext hj.symm
        simp [hj, hj_eq]
      · have hj_ne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h => hj (congrArg Fin.val h).symm
        simp [hj, hj_ne]
    · simp only [hi, ↓reduceDIte, false_and, ↓reduceIte]
      exact hasDerivAt_const (x j) 0
  have hlin : HasDerivAt (fun s => P.d i * Function.update x j s i)
      (if i = j then P.d i else 0) (x j) := by
    refine ((hcoord i).const_mul (P.d i)).congr_deriv ?_
    split_ifs <;> ring
  have hprev : HasDerivAt
      (fun s => if h : 0 < i.val then P.pairFlux (Function.update x j s) (i.val - 1) else 0)
      (if h : 0 < i.val then
        P.a ⟨i.val - 1, by omega⟩ *
          ((if (⟨i.val - 1, by omega⟩ : Fin n) = j then 1 else 0) * x i +
           x ⟨i.val - 1, by omega⟩ * (if i = j then 1 else 0))
       else 0) (x j) := by
    by_cases hi : 0 < i.val
    · simp only [hi, ↓reduceDIte]
      have hm : i.val - 1 + 1 < n := by have := i.isLt; omega
      have hsub : (⟨i.val - 1 + 1, hm⟩ : Fin n) = i := Fin.ext (show i.val - 1 + 1 = i.val by omega)
      simpa [hsub] using hpair (i.val - 1) hm
    · simp only [hi, ↓reduceDIte]
      exact hasDerivAt_const (x j) 0
  have hnext : HasDerivAt
      (fun s => if h : i.val + 1 < n then P.pairFlux (Function.update x j s) i.val else 0)
      (if h : i.val + 1 < n then
        P.a ⟨i.val, by omega⟩ *
          ((if i = j then 1 else 0) * x ⟨i.val + 1, h⟩ +
           x i * (if (⟨i.val + 1, h⟩ : Fin n) = j then 1 else 0))
       else 0) (x j) := by
    by_cases hi : i.val + 1 < n
    · simp only [hi, ↓reduceDIte]
      have hsub : (⟨i.val, by omega⟩ : Fin n) = i := rfl
      simpa [hsub] using hpair i.val hi
    · simp only [hi, ↓reduceDIte]
      exact hasDerivAt_const (x j) 0
  have htot := ((((hasDerivAt_const (x j) (P.b i)).add hfb).sub hlin).sub hprev).sub hnext
  refine htot.congr_deriv ?_
  have hprev_eq :
      (if h : 0 < i.val then
        P.a ⟨i.val - 1, by omega⟩ *
          ((if (⟨i.val - 1, by omega⟩ : Fin n) = j then 1 else 0) * x i +
           x ⟨i.val - 1, by omega⟩ * (if i = j then 1 else 0))
       else 0) =
      (if i = j then
        (if h : 0 < i.val then P.a ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩ else 0)
       else 0) +
      (if h : j.val + 1 = i.val then P.a ⟨j.val, by omega⟩ * x i else 0) := by
    by_cases h0 : 0 < i.val
    · simp only [h0, ↓reduceDIte]
      have hiff : (⟨i.val - 1, by omega⟩ : Fin n) = j ↔ j.val + 1 = i.val := by
        constructor
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; exact Fin.ext (by simp; omega)
      by_cases hsub : j.val + 1 = i.val
      · have hne : i ≠ j := fun heq => by rw [heq] at hsub; omega
        have ha : P.a ⟨i.val - 1, by omega⟩ = P.a ⟨j.val, by omega⟩ := by
          congr 1; exact Fin.ext (show i.val - 1 = j.val by omega)
        simp [hsub, hiff.mpr hsub, hne, ha]
      · simp only [hsub, ↓reduceDIte, mt hiff.mp hsub, ↓reduceIte, zero_mul, zero_add, add_zero]
        by_cases hij : i = j <;> simp [hij]
    · have hnot : ¬ (j.val + 1 = i.val) := by omega
      simp [h0, hnot]
  have hnext_eq :
      (if h : i.val + 1 < n then
        P.a ⟨i.val, by omega⟩ *
          ((if i = j then 1 else 0) * x ⟨i.val + 1, h⟩ +
           x i * (if (⟨i.val + 1, h⟩ : Fin n) = j then 1 else 0))
       else 0) =
      (if i = j then
        (if h : i.val + 1 < n then P.a ⟨i.val, by omega⟩ * x ⟨i.val + 1, h⟩ else 0)
       else 0) +
      (if h : i.val + 1 = j.val then P.a ⟨i.val, by omega⟩ * x i else 0) := by
    by_cases hlt : i.val + 1 < n
    · simp only [hlt, ↓reduceDIte]
      have hiff : (⟨i.val + 1, hlt⟩ : Fin n) = j ↔ i.val + 1 = j.val := by
        constructor
        · intro h; exact congrArg Fin.val h
        · intro h; exact Fin.ext h
      by_cases hsup : i.val + 1 = j.val
      · have hne : i ≠ j := fun heq => by rw [heq] at hsup; omega
        rw [ite_eq_right hne, ite_eq_right hne, ite_eq_left (hiff.mpr hsup), dite_eq_left hsup]
        ring
      · simp only [hsup, ↓reduceDIte, mt hiff.mp hsup, ↓reduceIte, mul_zero, add_zero]
        by_cases hij : i = j <;> simp [hij]
    · have hnot : ¬ (i.val + 1 = j.val) := by have := j.isLt; omega
      simp [hlt, hnot]
  rw [hprev_eq, hnext_eq]
  unfold jacobian
  simp only [Matrix.of_apply]
  have hdiag_split :
      (if i = j then
        -P.d i
        - (if h : 0 < i.val then P.a ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩ else 0)
        - (if h : i.val + 1 < n then P.a ⟨i.val, by omega⟩ * x ⟨i.val + 1, h⟩ else 0)
       else 0) =
      -(if i = j then P.d i else 0)
      - (if i = j then
          (if h : 0 < i.val then P.a ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩ else 0)
         else 0)
      - (if i = j then
          (if h : i.val + 1 < n then P.a ⟨i.val, by omega⟩ * x ⟨i.val + 1, h⟩ else 0)
         else 0) := by
    by_cases hij : i = j <;> simp [hij]
  have hneg_sub : (if h : j.val + 1 = i.val then -P.a ⟨j.val, by omega⟩ * x i else 0) =
      -(if h : j.val + 1 = i.val then P.a ⟨j.val, by omega⟩ * x i else 0) := by
    by_cases h : j.val + 1 = i.val <;> simp [h]
  have hneg_sup : (if h : i.val + 1 = j.val then -P.a ⟨i.val, by omega⟩ * x i else 0) =
      -(if h : i.val + 1 = j.val then P.a ⟨i.val, by omega⟩ * x i else 0) := by
    by_cases h : i.val + 1 = j.val <;> simp [h]
  rw [hdiag_split, hneg_sub, hneg_sup]
  ring

/-- Helper: derivative of `y_j(t) = a_j x_j(t) x_{j+1}(t)` along the chain. -/
lemma deriv_chainY_eq_product_rule (hn : 2 ≤ n) {j : ℕ} (hj : j + 1 < n)
    {t : ℝ} (ht : t ∈ P.domChain) :
    deriv (P.chainY j) t =
      P.a ⟨j, by omega⟩ * (deriv (P.chainX j) t * P.chainX (j + 1) t +
        P.chainX j t * deriv (P.chainX (j + 1)) t) := by
  have hopen := P.isOpen_domChain
  have hcongr : P.chainY j =ᶠ[nhds t]
      fun s => P.a ⟨j, by omega⟩ * (P.chainX j s * P.chainX (j + 1) s) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨P.domChain, hopen.mem_nhds ht, fun s hs => ?_⟩
    have hpf := P.pairFlux_chainVec hn hj hs
    unfold pairFlux chainVec at hpf
    rw [dite_eq_left hj] at hpf
    linarith
  rw [hcongr.deriv_eq]
  have hd1 := (P.differentiableAt_chainX (k := n - 1) (j := j) (by omega) ht).hasDerivAt
  have hd2 := (P.differentiableAt_chainX (k := n - 1) (j := j + 1) (by omega) ht).hasDerivAt
  exact ((hd1.mul hd2).const_mul (P.a ⟨j, by omega⟩)).deriv

/-- Helper: explicit derivative of `chainY` from the linear recursion. -/
lemma deriv_chainY_eq_linear (hn : 2 ≤ n) {j : ℕ} (hj : j + 1 < n)
    {t : ℝ} (ht : t ∈ P.domChain) :
    deriv (P.chainY j) t =
      -P.d ⟨j, by omega⟩ * deriv (P.chainX j) t -
        (if h : 0 < j then deriv (P.chainY (j - 1)) t else 0) := by
  cases j with
  | zero =>
    have hfn : P.chainY 0 = fun s => P.bVal 0 - P.dVal 0 * P.chainX 0 s := by
      ext s; simp [chainY_zero, chainX_zero]
    rw [hfn]
    have hd := (P.differentiableAt_chainX (k := n - 1) (j := 0) (by omega) ht).hasDerivAt
    have htot := (hd.const_mul (P.dVal 0)).const_sub (P.bVal 0)
    rw [htot.deriv, P.dVal_eq (by omega)]
    simp
  | succ j =>
    have hfn : P.chainY (j + 1) =
        fun s => P.bVal (j + 1) - P.dVal (j + 1) * P.chainX (j + 1) s - P.chainY j s := by
      ext s; exact P.chainY_succ j s
    rw [hfn]
    have hdX := (P.differentiableAt_chainX (k := n - 1) (j := j + 1) (by omega) ht).hasDerivAt
    have hdY := (P.differentiableAt_chainY (k := n - 1) (j := j) (by omega) ht).hasDerivAt
    have htot : HasDerivAt
        (fun s => P.bVal (j + 1) - P.dVal (j + 1) * P.chainX (j + 1) s - P.chainY j s)
        (-(P.dVal (j + 1) * deriv (P.chainX (j + 1)) t) - deriv (P.chainY j) t) t :=
      ((hdX.const_mul (P.dVal (j + 1))).const_sub (P.bVal (j + 1))).sub hdY
    rw [htot.deriv, P.dVal_eq (by omega)]
    simp

/-- Chain tangent vector `x'(t) = (deriv (chainX i) t)_i`. -/
noncomputable def chainTangent (t : ℝ) : Fin n → ℝ :=
  fun i => deriv (P.chainX i.val) t

lemma chainTangent_zero (hn : 1 ≤ n) (t : ℝ) : P.chainTangent t ⟨0, by omega⟩ = 1 := by
  unfold chainTangent
  have hfn : P.chainX 0 = fun s => s := by ext s; rfl
  rw [hfn]
  exact (hasDerivAt_id t).deriv

/-- Action of the Jacobian `Df(x(t))` on the chain tangent `x'(t)`:
`(Df(x(t)) *ᵥ x'(t))_i = 0` for `i < n - 1`, and `c - G'(t)` for `i = n - 1`. -/
lemma jacobian_mulVec_chainTangent (hn3 : 3 ≤ n) {t : ℝ} (ht : t ∈ P.domChain) (i : Fin n) :
    (P.jacobian (P.chainVec t) *ᵥ P.chainTangent t) i =
      if i.val + 1 = n then P.c - deriv P.terminalLoss t else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin n, P.jacobian (P.chainVec t) i j * P.chainTangent t j =
      (if i = j then
        -P.d i
        - (if h : 0 < i.val then P.a ⟨i.val - 1, by omega⟩ * P.chainX (i.val - 1) t else 0)
        - (if h : i.val + 1 < n then P.a ⟨i.val, by omega⟩ * P.chainX (i.val + 1) t else 0)
       else 0) * P.chainTangent t j
      + (if h : j.val + 1 = i.val then -P.a ⟨j.val, by omega⟩ * P.chainX i.val t else 0) *
          P.chainTangent t j
      + (if h : i.val + 1 = j.val then -P.a ⟨i.val, by omega⟩ * P.chainX i.val t else 0) *
          P.chainTangent t j
      + (if i.val + 1 = n ∧ j.val = 0 then P.c else 0) * P.chainTangent t j := by
    intro j; unfold jacobian chainVec; simp only [Matrix.of_apply]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsum_diag : (∑ j : Fin n,
      (if i = j then
        -P.d i
        - (if h : 0 < i.val then P.a ⟨i.val - 1, by omega⟩ * P.chainX (i.val - 1) t else 0)
        - (if h : i.val + 1 < n then P.a ⟨i.val, by omega⟩ * P.chainX (i.val + 1) t else 0)
       else 0) * P.chainTangent t j) =
      (-P.d i
       - (if h : 0 < i.val then P.a ⟨i.val - 1, by omega⟩ * P.chainX (i.val - 1) t else 0)
       - (if h : i.val + 1 < n then P.a ⟨i.val, by omega⟩ * P.chainX (i.val + 1) t else 0)) *
      deriv (P.chainX i.val) t := by
    rw [Finset.sum_eq_single i]
    · simp [chainTangent]
    · intro j _ hji; simp [hji.symm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hsum_prev : (∑ j : Fin n,
      (if h : j.val + 1 = i.val then -P.a ⟨j.val, by omega⟩ * P.chainX i.val t else 0) *
        P.chainTangent t j) =
      if h : 0 < i.val then
        -P.a ⟨i.val - 1, by omega⟩ * P.chainX i.val t * deriv (P.chainX (i.val - 1)) t
      else 0 := by
    by_cases h0 : 0 < i.val
    · simp only [h0, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
      · have hsub : i.val - 1 + 1 = i.val := by omega
        simp [hsub, chainTangent]
      · intro j _ hne
        have hnot : ¬ (j.val + 1 = i.val) := fun h => hne (Fin.ext (by simp; omega))
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [h0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ (j.val + 1 = i.val) := by omega
      simp [hnot]
  have hsum_next : (∑ j : Fin n,
      (if h : i.val + 1 = j.val then -P.a ⟨i.val, by omega⟩ * P.chainX i.val t else 0) *
        P.chainTangent t j) =
      if h : i.val + 1 < n then
        -P.a ⟨i.val, by omega⟩ * P.chainX i.val t * deriv (P.chainX (i.val + 1)) t
      else 0 := by
    by_cases hlt : i.val + 1 < n
    · simp only [hlt, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin n)]
      · simp [chainTangent]
      · intro j _ hne
        have hnot : ¬ (i.val + 1 = j.val) := fun h => hne (Fin.ext h.symm)
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hlt, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ (i.val + 1 = j.val) := by have := j.isLt; omega
      simp [hnot]
  have hsum_fb : (∑ j : Fin n,
      (if i.val + 1 = n ∧ j.val = 0 then P.c else 0) * P.chainTangent t j) =
      if i.val + 1 = n then P.c else 0 := by
    by_cases hlast : i.val + 1 = n
    · simp only [hlast, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp [P.chainTangent_zero (by omega) t]
      · intro j _ hne
        have hnot : ¬ (j.val = 0) := fun h => hne (Fin.ext h)
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hlast, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hsum_diag, hsum_prev, hsum_next, hsum_fb]
  by_cases hlast : i.val + 1 = n
  · have h0 : 0 < i.val := by omega
    have hnotlt : ¬ (i.val + 1 < n) := by omega
    rw [dite_eq_left h0, dite_eq_right hnotlt, dite_eq_left h0, dite_eq_right hnotlt, ite_eq_left hlast, ite_eq_left hlast]
    have hsub : i.val - 1 + 1 = i.val := by omega
    have hprod := P.deriv_chainY_eq_product_rule (by omega) (j := i.val - 1) (by omega) ht
    have hXeq : P.chainX (i.val - 1 + 1) = P.chainX i.val := congrArg P.chainX hsub
    rw [hXeq] at hprod
    have hG_deriv : deriv P.terminalLoss t =
        P.d i * deriv (P.chainX i.val) t + deriv (P.chainY (i.val - 1)) t := by
      have hi_eq : i.val = n - 1 := by omega
      have hi1_eq : i.val - 1 = n - 2 := by omega
      have hdX := (P.differentiableAt_chainX (k := n - 1) (j := n - 1) le_rfl ht).hasDerivAt
      have hdY := (P.differentiableAt_chainY (k := n - 1) (j := n - 2) (by omega) ht).hasDerivAt
      have htot : HasDerivAt P.terminalLoss
          (P.dVal (n - 1) * deriv (P.chainX (n - 1)) t + deriv (P.chainY (n - 2)) t) t :=
        (hdX.const_mul (P.dVal (n - 1))).add hdY
      rw [htot.deriv, P.dVal_eq (by omega), hi1_eq, hi_eq]
      have hdi : P.d ⟨n - 1, by omega⟩ = P.d i := congrArg P.d (Fin.ext hi_eq.symm)
      rw [hdi]
    linarith [hprod, hG_deriv]
  · have hlt : i.val + 1 < n := by have := i.isLt; omega
    simp only [hlast, hlt, ↓reduceIte, ↓reduceDIte, add_zero]
    have hprod_next := P.deriv_chainY_eq_product_rule (by omega) (j := i.val) hlt ht
    have hlin_next := P.deriv_chainY_eq_linear (by omega) (j := i.val) hlt ht
    have hdi : P.d ⟨i.val, by omega⟩ = P.d i := rfl
    rw [hdi] at hlin_next
    by_cases h0 : 0 < i.val
    · simp only [h0, ↓reduceDIte] at hlin_next ⊢
      have hsub : i.val - 1 + 1 = i.val := by omega
      have hprod_prev := P.deriv_chainY_eq_product_rule (by omega) (j := i.val - 1) (by omega) ht
      have hXeq : P.chainX (i.val - 1 + 1) = P.chainX i.val := congrArg P.chainX hsub
      rw [hXeq] at hprod_prev
      linarith [hprod_next, hlin_next, hprod_prev]
    · simp only [h0, ↓reduceDIte, sub_zero, add_zero] at hlin_next ⊢
      linarith [hprod_next, hlin_next]

/-- Exact determinant formula for the mass-action Jacobian along the chain (for all odd `n ≥ 3`):
`det (Df(x(t))) = (c - G'(t)) * ∏_{r : Fin (n - 1)} (a_r * x_r(t))`. -/
theorem det_jacobian_chainVec (hn_odd : Odd n) (hn3 : 3 ≤ n) {t : ℝ} (ht : t ∈ P.domChain) :
    (P.jacobian (P.chainVec t)).det =
      (P.c - deriv P.terminalLoss t) * ∏ r : Fin (n - 1), (P.a r * P.chainX r.val t) := by
  let m := n - 1
  have hm_succ : m + 1 = n := by omega
  have hm_even : Even m := by
    rcases hn_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  -- Reindex `Fin n` to `Fin (m + 1)` via `finCongr`.
  let e : Fin (m + 1) ≃ Fin n := finCongr hm_succ
  let J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (P.jacobian (P.chainVec t)).submatrix e e
  have hdet_eq : (P.jacobian (P.chainVec t)).det = J.det := by
    exact (Matrix.det_reindex_self e.symm (P.jacobian (P.chainVec t))).symm
  rw [hdet_eq]
  -- Replace column `0` of `J` with `J *ᵥ (chainTangent ∘ e)`, preserving `det`.
  let v : Fin (m + 1) → ℝ := fun j => P.chainTangent t (e j)
  have hv0 : v 0 = 1 := P.chainTangent_zero (by omega) t
  let J' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := J.updateCol 0 (J *ᵥ v)
  have hdet_J' : J'.det = J.det := by
    have hcol : J *ᵥ v = (fun i => J i 0) + ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
        v j • (fun i => J i j) := by
      ext i
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      simp [hv0, Finset.sum_apply, mul_comm]
    change (J.updateCol 0 (J *ᵥ v)).det = J.det
    rw [hcol]
    have hstep : ∀ (s : Finset (Fin (m + 1))), (0 : Fin (m + 1)) ∉ s →
        (J.updateCol 0 ((fun i => J i 0) + ∑ j ∈ s, v j • (fun i => J i j))).det = J.det := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _
        have hupd : J.updateCol 0 (fun i => J i 0) = J := by
          ext i j; by_cases h : j = 0 <;> simp [h]
        simp [hupd]
      | @insert k s hk ih =>
        intro h0not
        have hk0 : k ≠ 0 := fun h => h0not (h ▸ Finset.mem_insert_self k s)
        have h0s : (0 : Fin (m + 1)) ∉ s := fun h => h0not (Finset.mem_insert_of_mem h)
        rw [Finset.sum_insert hk, add_comm (v k • fun i => J i k), ← add_assoc,
          Matrix.det_updateCol_add, ih h0s]
        have hzero : (J.updateCol 0 (v k • fun i => J i k)).det = 0 := by
          rw [Matrix.det_updateCol_smul]
          have hdup : (J.updateCol 0 (fun i => J i k)).det = 0 :=
            Matrix.det_zero_of_column_eq hk0.symm fun i => by simp [Matrix.updateCol_apply]
          rw [hdup, mul_zero]
        linarith
    exact hstep (Finset.univ.erase 0) (Finset.notMem_erase 0 Finset.univ)
  rw [← hdet_J']
  -- Column `0` of `J'` has only the last entry `i = Fin.last m` nonzero, equal to `c - G'(t)`.
  have hcol0 : ∀ i : Fin (m + 1), J' i 0 =
      if i = Fin.last m then P.c - deriv P.terminalLoss t else 0 := by
    intro i
    change (J *ᵥ v) i = _
    have hmv : (J *ᵥ v) i = (P.jacobian (P.chainVec t) *ᵥ P.chainTangent t) (e i) := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      exact Equiv.sum_comp e fun j => P.jacobian (P.chainVec t) (e i) j * P.chainTangent t j
    rw [hmv, P.jacobian_mulVec_chainTangent hn3 ht (e i)]
    have hiff : (e i).val + 1 = n ↔ i = Fin.last m := by
      constructor
      · intro h; exact Fin.ext (by simp [e, finCongr] at h; simp [Fin.last]; omega)
      · rintro rfl; simp [e, finCongr, Fin.last]; omega
    by_cases h : i = Fin.last m
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  -- Expand `det J'` along column `0`.
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (Fin.last m)]
  · -- Only term `i = Fin.last m` survives.
    rw [hcol0 (Fin.last m), ite_eq_left rfl]
    have hsign : (-1 : ℝ) ^ (Fin.last m : ℕ) = 1 := by
      simp only [Fin.val_last]
      exact Even.neg_one_pow hm_even
    rw [hsign, one_mul]
    -- The `(Fin.last m, 0)` minor `M` is lower triangular with diagonal `-a_r * x_r(t)`.
    let M : Matrix (Fin m) (Fin m) ℝ :=
      J'.submatrix (Fin.last m).succAbove Fin.succ
    have hM_entry : ∀ r k : Fin m,
        M r k = P.jacobian (P.chainVec t) (e r.castSucc) (e k.succ) := by
      intro r k
      change J' ((Fin.last m).succAbove r) k.succ = _
      have hsucc_ne : k.succ ≠ 0 := Fin.succ_ne_zero k
      simp only [J', Matrix.updateCol_apply, hsucc_ne, ↓reduceIte, Fin.succAbove_last]
      rfl
    have hM_lower : M.IsLowerTriangular := by
      intro r k hrk
      have hrk' : r.val < k.val := hrk
      rw [hM_entry r k]
      unfold jacobian
      simp only [Matrix.of_apply]
      have h1 : e r.castSucc ≠ e k.succ := fun h => by
        have := congrArg Fin.val h; simp [e, finCongr] at this; omega
      have h2 : ¬ ((e k.succ).val + 1 = (e r.castSucc).val) := by
        simp [e, finCongr]; omega
      have h3 : ¬ ((e r.castSucc).val + 1 = (e k.succ).val) := by
        simp [e, finCongr]; omega
      have h4 : ¬ ((e r.castSucc).val + 1 = n ∧ (e k.succ).val = 0) := by
        simp [e, finCongr]
      simp [h1, h2, h3, h4]
    have hM_det : M.det = ∏ r : Fin m, M r r := Matrix.det_of_isLowerTriangular M hM_lower
    have hM_diag : ∀ r : Fin m, M r r = -(P.a r * P.chainX r.val t) := by
      intro r
      rw [hM_entry r r]
      unfold jacobian chainVec
      simp only [Matrix.of_apply]
      have h1 : e r.castSucc ≠ e r.succ := fun h => by
        have := congrArg Fin.val h; simp [e, finCongr] at this
      have h2 : ¬ ((e r.succ).val + 1 = (e r.castSucc).val) := by
        simp [e, finCongr]; omega
      have h3 : (e r.castSucc).val + 1 = (e r.succ).val := by
        simp [e, finCongr]
      have h4 : ¬ ((e r.castSucc).val + 1 = n ∧ (e r.succ).val = 0) := by
        simp [e, finCongr]
      rw [ite_eq_right h1, dite_eq_right h2, dite_eq_left h3, ite_eq_right h4]
      have hr_eq : (⟨(e r.castSucc).val, by simp [e, finCongr]; exact r.isLt⟩ : Fin (n - 1)) = r :=
        Fin.ext (by simp [e, finCongr])
      have hxv : (e r.castSucc).val = r.val := by simp [e, finCongr]
      rw [hr_eq, hxv]
      ring
    change (P.c - deriv P.terminalLoss t) * M.det = _
    rw [hM_det]
    simp_rw [hM_diag]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hneg1 : (-1 : ℝ) ^ m = 1 := Even.neg_one_pow hm_even
    rw [hneg1, one_mul]
  · intro i _ hi
    rw [hcol0 i, ite_eq_right hi]
    ring
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Nondegeneracy equivalence along the positive chain:
`det (Df(x(t))) ≠ 0 ↔ c - G'(t) ≠ 0`. -/
theorem det_jacobian_ne_zero_iff (hn_odd : Odd n) (hn3 : 3 ≤ n) {t : ℝ} (ht : t ∈ P.domChain) :
    (P.jacobian (P.chainVec t)).det ≠ 0 ↔ P.c - deriv P.terminalLoss t ≠ 0 := by
  rw [P.det_jacobian_chainVec hn_odd hn3 ht]
  have hprod_pos : 0 < ∏ r : Fin (n - 1), (P.a r * P.chainX r.val t) :=
    Finset.prod_pos fun r _ =>
      mul_pos (P.ha r) (P.chainX_pos_of_mem_domChain (by omega) (by omega) ht)
  exact mul_ne_zero_iff_right hprod_pos.ne'

/-- Extract the three strictly ordered scalar roots `t₁ < t₂ < t₃` whenever `seqSteadyStates.ncard = 3`. -/
lemma exists_three_ordered_roots_of_ncard_eq_three (hn_odd : Odd n) (hn3 : 3 ≤ n)
    (hcard : P.seqSteadyStates.ncard = 3) :
    ∃ t₁ t₂ t₃ : ℝ,
      t₁ ∈ P.domChain ∧ t₂ ∈ P.domChain ∧ t₃ ∈ P.domChain ∧
      t₁ < t₂ ∧ t₂ < t₃ ∧
      P.residual t₁ = 0 ∧ P.residual t₂ = 0 ∧ P.residual t₃ = 0 ∧
      {t ∈ P.domChain | P.residual t = 0} = {t₁, t₂, t₃} ∧
      P.seqSteadyStates = {P.chainVec t₁, P.chainVec t₂, P.chainVec t₃} := by
  have hbij := P.chainVec_bijOn (by omega)
  have hfin_R := (P.residual_zeros_ncard_le_three hn_odd hn3).1
  have hcard_R : {t ∈ P.domChain | P.residual t = 0}.ncard = 3 := by
    have h1 : P.seqSteadyStates = P.chainVec '' {t ∈ P.domChain | P.residual t = 0} :=
      hbij.image_eq.symm
    rw [h1, hbij.injOn.ncard_image] at hcard
    exact hcard
  have hfinset_card : hfin_R.toFinset.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_R]
    exact hcard_R
  let e := hfin_R.toFinset.orderEmbOfFin hfinset_card
  refine ⟨e 0, e 1, e 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 0)).1
  · exact ((hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 1)).1
  · exact ((hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 2)).1
  · exact e.strictMono (by decide : (0 : Fin 3) < 1)
  · exact e.strictMono (by decide : (1 : Fin 3) < 2)
  · exact ((hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 0)).2
  · exact ((hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 1)).2
  · exact ((hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 2)).2
  · ext t
    constructor
    · intro ht
      have hmem : t ∈ hfin_R.toFinset := (hfin_R.mem_toFinset).mpr ht
      have hrange : t ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin hfin_R.toFinset hfinset_card]
        exact hmem
      rcases hrange with ⟨k, rfl⟩
      fin_cases k <;> simp
    · intro ht
      rcases ht with rfl | rfl | rfl
      · exact (hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 0)
      · exact (hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 1)
      · exact (hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 2)
  · have h1 : P.seqSteadyStates = P.chainVec '' {t ∈ P.domChain | P.residual t = 0} :=
      hbij.image_eq.symm
    have hset : {t ∈ P.domChain | P.residual t = 0} = {e 0, e 1, e 2} := by
      ext t
      constructor
      · intro ht
        have hmem : t ∈ hfin_R.toFinset := (hfin_R.mem_toFinset).mpr ht
        have hrange : t ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin hfin_R.toFinset hfinset_card]
          exact hmem
        rcases hrange with ⟨k, rfl⟩
        fin_cases k <;> simp
      · intro ht
        rcases ht with rfl | rfl | rfl
        · exact (hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 0)
        · exact (hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 1)
        · exact (hfin_R.mem_toFinset).mp (hfin_R.toFinset.orderEmbOfFin_mem hfinset_card 2)
    rw [h1, hset]
    simp [Set.image_insert_eq]

/-- **Part B (General Chain Form):** Whenever `P.seqSteadyStates.ncard = 3`,
EVERY steady state `x ∈ P.seqSteadyStates` is nondegenerate (`det (P.jacobian x) ≠ 0`). -/
theorem three_implies_all_nondegenerate (hn_odd : Odd n) (hn3 : 3 ≤ n)
    (hcard : P.seqSteadyStates.ncard = 3) :
    ∀ x ∈ P.seqSteadyStates, (P.jacobian x).det ≠ 0 := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h23, hr₁, hr₂, hr₃, _, hS⟩ :=
    P.exists_three_ordered_roots_of_ncard_eq_three hn_odd hn3 hcard
  obtain ⟨hd₁, hd₂, hd₃⟩ :=
    P.residual_deriv_ne_zero_of_three_roots hn_odd hn3 ht₁ ht₂ ht₃ h12 h23 hr₁ hr₂ hr₃
  intro x hx
  rw [hS] at hx
  rcases hx with rfl | rfl | rfl
  · exact (P.det_jacobian_ne_zero_iff hn_odd hn3 ht₁).mpr hd₁
  · exact (P.det_jacobian_ne_zero_iff hn_odd hn3 ht₂).mpr hd₂
  · exact (P.det_jacobian_ne_zero_iff hn_odd hn3 ht₃).mpr hd₃

/-! ## Part C: Endpoint Derivative Signs (`-`, `+`, `-`) and Full Spectral Stability -/

/-- Helper: if `f` is continuous on `[a, b]` (`a < b`), `f a > 0`, `f b = 0`, `f` has no zeros
on `(a, b)`, and `HasDerivAt f d b`, then `d ≤ 0`. -/
private lemma deriv_nonpos_of_pos_on_left {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (ha_pos : 0 < f a) (hb_zero : f b = 0)
    (hno : ∀ x ∈ Set.Ioo a b, f x ≠ 0)
    (hd : HasDerivAt f d b) : d ≤ 0 := by
  have hpos_on : ∀ x ∈ Set.Ico a b, 0 < f x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact ha_pos
    · by_contra hle
      have hle' : f x ≤ 0 := not_lt.mp hle
      have hne : f x ≠ 0 := hno x ⟨hax, hx.2⟩
      have hneg : f x < 0 := lt_of_le_of_ne hle' hne
      have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2.le
      have h0mem : (0 : ℝ) ∈ Set.Icc (f x) (f a) := ⟨hneg.le, ha_pos.le⟩
      obtain ⟨c, hcIcc, hfc⟩ := intermediate_value_Icc' hax.le (hcont.mono hsub) h0mem
      rcases eq_or_lt_of_le hcIcc.1 with rfl | hac
      · linarith
      · rcases eq_or_lt_of_le hcIcc.2 with rfl | hcx
        · linarith
        · exact hno c ⟨hac, hcx.trans hx.2⟩ hfc
  have hslope : Filter.Tendsto (fun x => (x - b)⁻¹ * (f x - f b))
      (nhdsWithin b (Set.Iio b)) (nhds d) := by
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
    have hfn : slope f b = fun x => (x - b)⁻¹ * (f x - f b) := by
      ext x; rw [slope_def_field, div_eq_inv_mul]
    rwa [hfn] at h
  have hle : ∀ᶠ x in nhdsWithin b (Set.Iio b), (x - b)⁻¹ * (f x - f b) ≤ 0 := by
    filter_upwards [Ico_mem_nhdsLT hab] with x hx
    rw [hb_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_neg.mpr hx.2).le)
      (hpos_on x hx).le
  exact le_of_tendsto hslope hle

/-- Helper: if `f a = 0` and `f' a < 0`, then `f x < 0` for `x` slightly to the right of `a`. -/
private lemma exists_neg_right_of_deriv_neg {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (ha_zero : f a = 0) (hd : HasDerivAt f d a) (hd_neg : d < 0) :
    ∃ x ∈ Set.Ioo a b, f x < 0 := by
  have hslope : Filter.Tendsto (fun x => (x - a)⁻¹ * (f x - f a))
      (nhdsWithin a (Set.Ioi a)) (nhds d) := by
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    have hfn : slope f a = fun x => (x - a)⁻¹ * (f x - f a) := by
      ext x; rw [slope_def_field, div_eq_inv_mul]
    rwa [hfn] at h
  have h1 : ∀ᶠ x in nhdsWithin a (Set.Ioi a), (x - a)⁻¹ * (f x - f a) < 0 :=
    hslope.eventually (Iio_mem_nhds hd_neg)
  have h2 : ∀ᶠ x in nhdsWithin a (Set.Ioi a), x ∈ Set.Ioo a b := Ioo_mem_nhdsGT hab
  obtain ⟨x, hxIoo, hxsl⟩ := (h2.and h1).exists
  refine ⟨x, hxIoo, ?_⟩
  rw [ha_zero, sub_zero] at hxsl
  have hdx : 0 < x - a := sub_pos.mpr hxIoo.1
  have hinv : 0 < (x - a)⁻¹ := inv_pos.mpr hdx
  nlinarith

/-- Helper: if `f a = 0` and `f' a > 0`, then `f x > 0` for `x` slightly to the right of `a`. -/
lemma exists_pos_right_of_deriv_pos {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (ha_zero : f a = 0) (hd : HasDerivAt f d a) (hd_pos : 0 < d) :
    ∃ x ∈ Set.Ioo a b, 0 < f x := by
  have h := exists_neg_right_of_deriv_neg (f := fun x => -f x) hab
    (by simp [ha_zero]) hd.neg (by linarith)
  rcases h with ⟨x, hx, hneg⟩
  exact ⟨x, hx, by linarith⟩

/-- **Part C (Scalar Derivative Signs `-`, `+`, `-`):**
When three distinct positive steady states occur with `t₁ < t₂ < t₃`,
`c - G'(t₁) < 0`, `c - G'(t₂) > 0`, `c - G'(t₃) < 0`. -/
theorem three_roots_residual_deriv_signs (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {t₁ t₂ t₃ : ℝ} (ht₁ : t₁ ∈ P.domChain) (ht₂ : t₂ ∈ P.domChain) (ht₃ : t₃ ∈ P.domChain)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hr₁ : P.residual t₁ = 0) (hr₂ : P.residual t₂ = 0) (hr₃ : P.residual t₃ = 0) :
    P.c - deriv P.terminalLoss t₁ < 0 ∧
    0 < P.c - deriv P.terminalLoss t₂ ∧
    P.c - deriv P.terminalLoss t₃ < 0 := by
  have hno4 := (finite_and_ncard_le_iff_no_strictMono).mp
    (P.residual_zeros_ncard_le_three hn_odd hn3)
  have hstrict4 : ∀ a b c d : ℝ, a < b → b < c → c < d → StrictMono ![a, b, c, d] := by
    intro a b c d hab hbc hcd i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  obtain ⟨hd₁, hd₂, hd₃⟩ :=
    P.residual_deriv_ne_zero_of_three_roots hn_odd hn3 ht₁ ht₂ ht₃ h12 h23 hr₁ hr₂ hr₃
  -- No zeros of `P.residual` in `P.domChain` outside `{t₁, t₂, t₃}`.
  have hno_left : ∀ x ∈ P.domChain, x < t₁ → P.residual x ≠ 0 := by
    intro x hx hxt hrx
    refine hno4 ![x, t₁, t₂, t₃] (hstrict4 x t₁ t₂ t₃ hxt h12 h23) fun i => ?_
    fin_cases i
    · exact ⟨hx, hrx⟩
    · exact ⟨ht₁, hr₁⟩
    · exact ⟨ht₂, hr₂⟩
    · exact ⟨ht₃, hr₃⟩
  have hno_mid1 : ∀ x ∈ Set.Ioo t₁ t₂, P.residual x ≠ 0 := by
    intro x hx hrx
    have hxI : x ∈ P.domChain := P.convex_domChain.ordConnected.out ht₁ ht₂ ⟨hx.1.le, hx.2.le⟩
    refine hno4 ![t₁, x, t₂, t₃] (hstrict4 t₁ x t₂ t₃ hx.1 hx.2 h23) fun i => ?_
    fin_cases i
    · exact ⟨ht₁, hr₁⟩
    · exact ⟨hxI, hrx⟩
    · exact ⟨ht₂, hr₂⟩
    · exact ⟨ht₃, hr₃⟩
  have hno_mid2 : ∀ x ∈ Set.Ioo t₂ t₃, P.residual x ≠ 0 := by
    intro x hx hrx
    have hxI : x ∈ P.domChain := P.convex_domChain.ordConnected.out ht₂ ht₃ ⟨hx.1.le, hx.2.le⟩
    refine hno4 ![t₁, t₂, x, t₃] (hstrict4 t₁ t₂ x t₃ h12 hx.1 hx.2) fun i => ?_
    fin_cases i
    · exact ⟨ht₁, hr₁⟩
    · exact ⟨ht₂, hr₂⟩
    · exact ⟨hxI, hrx⟩
    · exact ⟨ht₃, hr₃⟩
  -- 1. Near `α = sInf domChain`, `residual > 0`, giving `c - G'(t₁) < 0`.
  have hne : P.domChain.Nonempty := ⟨t₁, ht₁⟩
  let α := sInf P.domChain
  have hIoo := P.domChain_eq_Ioo (by omega) hne
  have hαt₁ : α < t₁ := by
    have ht₁' := ht₁; rw [hIoo] at ht₁'; exact ht₁'.1
  have hev_left := P.eventually_residual_pos_left hn_odd hn3 hne
  have hIoo_left : ∀ᶠ t in nhdsWithin α (Set.Ioi α), t ∈ Set.Ioo α t₁ := Ioo_mem_nhdsGT hαt₁
  obtain ⟨tL, htL_Ioo, htL_pos⟩ := (hIoo_left.and hev_left).exists
  have htL_mem : tL ∈ P.domChain := by
    have ht₁' := ht₁; rw [hIoo] at ht₁' ⊢; exact ⟨htL_Ioo.1, htL_Ioo.2.trans ht₁'.2⟩
  have hsubL : Set.Icc tL t₁ ⊆ P.domChain := P.convex_domChain.ordConnected.out htL_mem ht₁
  have hcontL : ContinuousOn P.residual (Set.Icc tL t₁) :=
    fun x hx => (P.hasDerivAt_residual (by omega) (hsubL hx)).continuousAt.continuousWithinAt
  have hd₁_le : P.c - deriv P.terminalLoss t₁ ≤ 0 :=
    deriv_nonpos_of_pos_on_left htL_Ioo.2 hcontL htL_pos hr₁
      (fun x hx => hno_left x (hsubL (Set.Ioo_subset_Icc_self hx)) hx.2)
      (P.hasDerivAt_residual (by omega) ht₁)
  have hd₁_neg : P.c - deriv P.terminalLoss t₁ < 0 := lt_of_le_of_ne hd₁_le hd₁
  -- 2. Just right of `t₁`, `residual < 0`, giving `c - G'(t₂) > 0`.
  obtain ⟨tM1, htM1_Ioo, htM1_neg⟩ :=
    exists_neg_right_of_deriv_neg h12 hr₁ (P.hasDerivAt_residual (by omega) ht₁) hd₁_neg
  have htM1_mem : tM1 ∈ P.domChain :=
    P.convex_domChain.ordConnected.out ht₁ ht₂ ⟨htM1_Ioo.1.le, htM1_Ioo.2.le⟩
  have hsubM1 : Set.Icc tM1 t₂ ⊆ P.domChain := P.convex_domChain.ordConnected.out htM1_mem ht₂
  have hcontM1 : ContinuousOn (fun x => -P.residual x) (Set.Icc tM1 t₂) :=
    fun x hx => (P.hasDerivAt_residual (by omega) (hsubM1 hx)).neg.continuousAt.continuousWithinAt
  have hd₂_ge : 0 ≤ P.c - deriv P.terminalLoss t₂ := by
    have hle := deriv_nonpos_of_pos_on_left htM1_Ioo.2 hcontM1 (by linarith) (by simp [hr₂])
      (fun x hx => by
        have hne' := hno_mid1 x ⟨htM1_Ioo.1.trans hx.1, hx.2⟩
        exact neg_ne_zero.mpr hne')
      (P.hasDerivAt_residual (by omega) ht₂).neg
    linarith
  have hd₂_pos : 0 < P.c - deriv P.terminalLoss t₂ := lt_of_le_of_ne hd₂_ge hd₂.symm
  -- 3. Just right of `t₂`, `residual > 0`, giving `c - G'(t₃) < 0`.
  obtain ⟨tM2, htM2_Ioo, htM2_pos⟩ :=
    exists_pos_right_of_deriv_pos h23 hr₂ (P.hasDerivAt_residual (by omega) ht₂) hd₂_pos
  have htM2_mem : tM2 ∈ P.domChain :=
    P.convex_domChain.ordConnected.out ht₂ ht₃ ⟨htM2_Ioo.1.le, htM2_Ioo.2.le⟩
  have hsubM2 : Set.Icc tM2 t₃ ⊆ P.domChain := P.convex_domChain.ordConnected.out htM2_mem ht₃
  have hcontM2 : ContinuousOn P.residual (Set.Icc tM2 t₃) :=
    fun x hx => (P.hasDerivAt_residual (by omega) (hsubM2 hx)).continuousAt.continuousWithinAt
  have hd₃_le : P.c - deriv P.terminalLoss t₃ ≤ 0 :=
    deriv_nonpos_of_pos_on_left htM2_Ioo.2 hcontM2 htM2_pos hr₃
      (fun x hx => hno_mid2 x ⟨htM2_Ioo.1.trans hx.1, hx.2⟩)
      (P.hasDerivAt_residual (by omega) ht₃)
  have hd₃_neg : P.c - deriv P.terminalLoss t₃ < 0 := lt_of_le_of_ne hd₃_le hd₃
  exact ⟨hd₁_neg, hd₂_pos, hd₃_neg⟩

/-- **Full Spectral Stability (Hurwitz) Theorem when `c - G'(t) < 0`:**
Every complex eigenvalue `λ ∈ ℂ` of `P.jacobian (P.chainVec t)` has strictly negative real part
`λ.re < 0`. Proved via scaled sign-conjugation `B_{ij} = (σ_i / v_i) J_{ij} (σ_j v_j)` and the
maximum-modulus row-dominance argument along the chain `i → i + 1 → ... → n - 1`. -/
theorem jacobian_hurwitz_of_residual_deriv_neg (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {t : ℝ} (ht : t ∈ P.domChain) (hneg : P.c - deriv P.terminalLoss t < 0)
    {μ : ℂ} {u : Fin n → ℂ} (hu : u ≠ 0)
    (heig : (P.jacobian (P.chainVec t)).map Complex.ofReal *ᵥ u = μ • u) :
    μ.re < 0 := by
  -- Positive scaled tangent `v i = σ i * x'_i(t) > 0`.
  let v : Fin n → ℝ := fun i => σ i.val * deriv (P.chainX i.val) t
  have hv_pos : ∀ i : Fin n, 0 < v i := fun i => P.signed_deriv_chainX_pos i.isLt ht
  -- Scaled Metzler matrix `B i j = (σ i / v i) * J_{ij} * (σ j * v j)`.
  let J := P.jacobian (P.chainVec t)
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (σ i.val / v i) * J i j * (σ j.val * v j)
  -- Off-diagonal entries of `B` are nonnegative, and superdiagonal entries are strictly positive.
  have hB_offdiag_nonneg : ∀ i j : Fin n, i ≠ j → 0 ≤ B i j := by
    intro i j hij
    have hM_nonneg : 0 ≤ σ i.val * σ j.val * J i j := by
      unfold J jacobian chainVec
      simp only [Matrix.of_apply, hij, ↓reduceIte, zero_add]
      by_cases hp : j.val + 1 = i.val
      · have hsup : ¬ (i.val + 1 = j.val) := by omega
        have hfb : ¬ (i.val + 1 = n ∧ j.val = 0) := by omega
        simp only [hp, ↓reduceDIte, hsup, hfb, ↓reduceIte, add_zero]
        have hσ_eq : σ i.val * σ j.val = -1 := by
          rw [← hp, σ_succ]
          have hsq := σ_sq j.val
          linarith
        have hx := P.chainX_pos_of_mem_domChain (by omega) i.isLt ht
        have ha := P.ha ⟨j.val, by omega⟩
        calc 0 ≤ P.a ⟨j.val, by omega⟩ * P.chainX i.val t := mul_nonneg ha.le hx.le
          _ = (-1) * (-P.a ⟨j.val, by omega⟩ * P.chainX i.val t) := by ring
          _ = σ i.val * σ j.val * (-P.a ⟨j.val, by omega⟩ * P.chainX i.val t) := by rw [hσ_eq]
      · by_cases hs : i.val + 1 = j.val
        · have hfb : ¬ (i.val + 1 = n ∧ j.val = 0) := by omega
          rw [dite_eq_right hp, dite_eq_left hs, ite_eq_right hfb]
          simp only [zero_add, add_zero]
          have hσ_eq : σ i.val * σ j.val = -1 := by
            rw [← hs, σ_succ]
            have hsq := σ_sq i.val
            linarith
          have hx := P.chainX_pos_of_mem_domChain (by omega) i.isLt ht
          have ha := P.ha ⟨i.val, by omega⟩
          calc 0 ≤ P.a ⟨i.val, by omega⟩ * P.chainX i.val t := mul_nonneg ha.le hx.le
            _ = (-1) * (-P.a ⟨i.val, by omega⟩ * P.chainX i.val t) := by ring
            _ = σ i.val * σ j.val * (-P.a ⟨i.val, by omega⟩ * P.chainX i.val t) := by rw [hσ_eq]
        · simp only [hp, ↓reduceDIte, hs, zero_add]
          by_cases hfb : i.val + 1 = n ∧ j.val = 0
          · have hσi : σ i.val = 1 := by
              have : i.val = n - 1 := by omega
              rw [this]; exact σ_last_of_odd hn_odd (by omega)
            have hσj : σ j.val = 1 := by rw [hfb.2]; exact σ_zero
            rw [ite_eq_left hfb, hσi, hσj]
            linarith [P.hc]
          · simp [hfb]
    have heq : B i j = (σ i.val * σ j.val * J i j) * (v j / v i) := by
      dsimp only [B]; simp only [Matrix.of_apply]; ring
    rw [heq]
    exact mul_nonneg hM_nonneg (div_pos (hv_pos j) (hv_pos i)).le
  have hB_super_pos : ∀ (i : Fin n) (h : i.val + 1 < n), 0 < B i ⟨i.val + 1, h⟩ := by
    intro i h
    have hij : i ≠ ⟨i.val + 1, h⟩ := fun heq => by have := congrArg Fin.val heq; simp at this
    have hp : ¬ (i.val + 1 + 1 = i.val) := by omega
    have hJ : J i ⟨i.val + 1, h⟩ = -P.a ⟨i.val, by omega⟩ * P.chainX i.val t := by
      unfold J jacobian chainVec
      simp [hij, hp]
    have hσ_eq : σ i.val * σ (i.val + 1) = -1 := by
      rw [σ_succ]; linarith [σ_sq i.val]
    have heq : B i ⟨i.val + 1, h⟩ =
        (P.a ⟨i.val, by omega⟩ * P.chainX i.val t) * (v ⟨i.val + 1, h⟩ / v i) := by
      dsimp only [B]; simp only [Matrix.of_apply]
      rw [hJ]
      calc (σ i.val / v i) * (-P.a ⟨i.val, by omega⟩ * P.chainX i.val t) *
              (σ (i.val + 1) * v ⟨i.val + 1, h⟩)
          = -(σ i.val * σ (i.val + 1)) * (P.a ⟨i.val, by omega⟩ * P.chainX i.val t) *
              (v ⟨i.val + 1, h⟩ / v i) := by ring
        _ = (P.a ⟨i.val, by omega⟩ * P.chainX i.val t) * (v ⟨i.val + 1, h⟩ / v i) := by
            rw [hσ_eq]; ring
    rw [heq]
    exact mul_pos
      (mul_pos (P.ha ⟨i.val, by omega⟩) (P.chainX_pos_of_mem_domChain (by omega) i.isLt ht))
      (div_pos (hv_pos ⟨i.val + 1, h⟩) (hv_pos i))
  -- Row sums of `B`: `0` for `i < n - 1`, and `(c - G'(t)) / v_{n-1} < 0` for `i = n - 1`.
  have hB_rowSum : ∀ i : Fin n,
      ∑ j : Fin n, B i j =
        if i.val + 1 = n then (P.c - deriv P.terminalLoss t) / v i else 0 := by
    intro i
    have hterm : ∀ j : Fin n, B i j = (σ i.val / v i) * (J i j * P.chainTangent t j) := by
      intro j
      dsimp only [B, v, chainTangent]
      simp only [Matrix.of_apply]
      have hsq : σ j.val * σ j.val = 1 := σ_sq j.val
      calc (σ i.val / v i) * J i j * (σ j.val * (σ j.val * deriv (P.chainX j.val) t))
          = (σ i.val / v i) * (J i j * ((σ j.val * σ j.val) * deriv (P.chainX j.val) t)) := by ring
        _ = (σ i.val / v i) * (J i j * deriv (P.chainX j.val) t) := by rw [hsq, one_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    have hmv : ∑ j : Fin n, J i j * P.chainTangent t j =
        (J *ᵥ P.chainTangent t) i := rfl
    rw [hmv, P.jacobian_mulVec_chainTangent hn3 ht i]
    by_cases hlast : i.val + 1 = n
    · simp only [hlast, ↓reduceIte]
      have hσ : σ i.val = 1 := by
        have : i.val = n - 1 := by omega
        rw [this]; exact σ_last_of_odd hn_odd (by omega)
      rw [hσ]; ring
    · simp [hlast]
  -- Scaled eigenvector `w i = (σ i / v i) * u i` satisfies `B *ᵥ w = μ • w` and `w ≠ 0`.
  let w : Fin n → ℂ := fun i => ((σ i.val / v i : ℝ) : ℂ) * u i
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hu
    funext i
    have hi : w i = 0 := congrFun h0 i
    have hscale : ((σ i.val / v i : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero (σ_ne_zero i.val) (hv_pos i).ne')
    exact (mul_eq_zero.mp hi).resolve_left hscale
  have hBw : ∀ i : Fin n, ∑ j : Fin n, ((B i j : ℝ) : ℂ) * w j = μ * w i := by
    intro i
    have hrow : ∑ j : Fin n, ((J i j : ℝ) : ℂ) * u j = μ * u i := by
      have h := congrFun heig i
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using h
    have hterm : ∀ j : Fin n, ((B i j : ℝ) : ℂ) * w j =
        ((σ i.val / v i : ℝ) : ℂ) * (((J i j : ℝ) : ℂ) * u j) := by
      intro j
      dsimp only [B, w]
      simp only [Matrix.of_apply]
      have hreal : (σ i.val / v i) * J i j * (σ j.val * v j) * (σ j.val / v j) =
          (σ i.val / v i) * J i j := by
        have hsq : σ j.val * σ j.val = 1 := σ_sq j.val
        have hvi : v i ≠ 0 := (hv_pos i).ne'
        have hvj : v j ≠ 0 := (hv_pos j).ne'
        field_simp [hvi, hvj]
        rw [pow_two, hsq]
        ring
      calc (((σ i.val / v i) * J i j * (σ j.val * v j) : ℝ) : ℂ) *
              (((σ j.val / v j : ℝ) : ℂ) * u j)
          = ((((σ i.val / v i) * J i j * (σ j.val * v j) * (σ j.val / v j) : ℝ) : ℂ)) * u j := by
            push_cast; ring
        _ = (((σ i.val / v i) * J i j : ℝ) : ℂ) * u j := by rw [hreal]
        _ = ((σ i.val / v i : ℝ) : ℂ) * (((J i j : ℝ) : ℂ) * u j) := by push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, hrow]
    dsimp only [w]; ring
  -- Maximum-modulus contradiction assuming `0 ≤ μ.re`.
  by_contra hge
  have hμ_re : 0 ≤ μ.re := not_lt.mp hge
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let R : ℝ := Finset.univ.sup' huniv (fun i => ‖w i‖)
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' huniv (fun i => ‖w i‖)
  have hle_R : ∀ j : Fin n, ‖w j‖ ≤ R := fun j => Finset.le_sup' (fun k => ‖w k‖) (Finset.mem_univ j)
  have hR_pos : 0 < R := by
    by_contra hR_le
    have hR0 : R ≤ 0 := not_lt.mp hR_le
    apply hw_ne
    funext j
    exact norm_eq_zero.mp (le_antisymm ((hle_R j).trans hR0) (norm_nonneg _))
  -- Core step: any `i` with `‖w i‖ = R` satisfies `i.val + 1 < n` and propagates `‖w (i + 1)‖ = R`.
  have hprop : ∀ i : Fin n, ‖w i‖ = R →
      (h : i.val + 1 < n) → ‖w ⟨i.val + 1, h⟩‖ = R := by
    intro i hiR hlt
    have hsum_eq : B i i + ∑ j ∈ Finset.univ.erase i, B i j = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hB_rowSum i]
      have hnotlast : ¬ (i.val + 1 = n) := by omega
      simp [hnotlast]
    have hnegBii : -B i i = ∑ j ∈ Finset.univ.erase i, B i j := by linarith
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, B i j :=
      Finset.sum_nonneg fun j hj => hB_offdiag_nonneg i j (Finset.ne_of_mem_erase hj).symm
    have hrow_split : (μ - (B i i : ℂ)) * w i =
        ∑ j ∈ Finset.univ.erase i, ((B i j : ℝ) : ℂ) * w j := by
      have h := hBw i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
      linear_combination -h
    have hnorm_lhs : (-B i i) * R ≤ ‖(μ - (B i i : ℂ)) * w i‖ := by
      rw [norm_mul, hiR]
      have hre : -B i i ≤ (μ - (B i i : ℂ)).re := by
        simp only [Complex.sub_re, Complex.ofReal_re]; linarith
      have hre_norm : (μ - (B i i : ℂ)).re ≤ ‖μ - (B i i : ℂ)‖ := Complex.re_le_norm _
      exact mul_le_mul_of_nonneg_right (hre.trans hre_norm) hR_pos.le
    have hnorm_rhs : ‖∑ j ∈ Finset.univ.erase i, ((B i j : ℝ) : ℂ) * w j‖ ≤
        ∑ j ∈ Finset.univ.erase i, B i j * ‖w j‖ := by
      calc ‖∑ j ∈ Finset.univ.erase i, ((B i j : ℝ) : ℂ) * w j‖
          ≤ ∑ j ∈ Finset.univ.erase i, ‖((B i j : ℝ) : ℂ) * w j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.erase i, B i j * ‖w j‖ := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hB_offdiag_nonneg i j (Finset.ne_of_mem_erase hj).symm)]
    have hdiff_nonpos : ∑ j ∈ Finset.univ.erase i, B i j * (R - ‖w j‖) ≤ 0 := by
      have hexp : ∑ j ∈ Finset.univ.erase i, B i j * (R - ‖w j‖) =
          (∑ j ∈ Finset.univ.erase i, B i j) * R - ∑ j ∈ Finset.univ.erase i, B i j * ‖w j‖ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, ← hnegBii]
      rw [hrow_split] at hnorm_lhs
      linarith
    have hterm_nonneg : ∀ j ∈ Finset.univ.erase i, 0 ≤ B i j * (R - ‖w j‖) := fun j hj =>
      mul_nonneg (hB_offdiag_nonneg i j (Finset.ne_of_mem_erase hj).symm) (by linarith [hle_R j])
    have hnext_mem : (⟨i.val + 1, hlt⟩ : Fin n) ∈ Finset.univ.erase i := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq; have := congrArg Fin.val heq; simp at this
    have hnext_le : B i ⟨i.val + 1, hlt⟩ * (R - ‖w ⟨i.val + 1, hlt⟩‖) ≤ 0 :=
      (Finset.single_le_sum hterm_nonneg hnext_mem).trans hdiff_nonpos
    have hBpos := hB_super_pos i hlt
    have hdiff_zero : R - ‖w ⟨i.val + 1, hlt⟩‖ ≤ 0 := by nlinarith
    exact le_antisymm (hle_R ⟨i.val + 1, hlt⟩) (by linarith)
  -- Propagate from `i₀` up to `n - 1`.
  have hreach : ∀ k (hk : k < n), i₀.val ≤ k → ‖w ⟨k, hk⟩‖ = R := by
    intro k
    induction k with
    | zero =>
      intro hk hle
      have : i₀ = ⟨0, hk⟩ := Fin.ext (show i₀.val = 0 by omega)
      rw [← this, ← hi₀_eq]
    | succ k ih =>
      intro hk hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have : i₀ = ⟨k + 1, hk⟩ := Fin.ext heq
        rw [← this, ← hi₀_eq]
      · exact hprop ⟨k, by omega⟩ (ih (by omega) (by omega)) hk
  have hlast_R : ‖w ⟨n - 1, by omega⟩‖ = R := hreach (n - 1) (by omega) (by omega)
  -- Contradiction at the last row `i = n - 1` where the row sum is strictly negative!
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hsum_last : B ilast ilast + ∑ j ∈ Finset.univ.erase ilast, B ilast j =
      (P.c - deriv P.terminalLoss t) / v ilast := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ ilast), hB_rowSum ilast]
    simp [ilast, show n - 1 + 1 = n by omega]
  have hstrict_dom : ∑ j ∈ Finset.univ.erase ilast, B ilast j < -B ilast ilast := by
    have hquot_neg : (P.c - deriv P.terminalLoss t) / v ilast < 0 :=
      div_neg_of_neg_of_pos hneg (hv_pos ilast)
    linarith
  have hrow_split : (μ - (B ilast ilast : ℂ)) * w ilast =
      ∑ j ∈ Finset.univ.erase ilast, ((B ilast j : ℝ) : ℂ) * w j := by
    have h := hBw ilast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast)] at h
    linear_combination -h
  have hnorm_lhs : (-B ilast ilast) * R ≤ ‖(μ - (B ilast ilast : ℂ)) * w ilast‖ := by
    rw [norm_mul, hlast_R]
    have hre : -B ilast ilast ≤ (μ - (B ilast ilast : ℂ)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    have hre_norm : (μ - (B ilast ilast : ℂ)).re ≤ ‖μ - (B ilast ilast : ℂ)‖ := Complex.re_le_norm _
    exact mul_le_mul_of_nonneg_right (hre.trans hre_norm) hR_pos.le
  have hnorm_rhs : ‖∑ j ∈ Finset.univ.erase ilast, ((B ilast j : ℝ) : ℂ) * w j‖ ≤
      (∑ j ∈ Finset.univ.erase ilast, B ilast j) * R := by
    calc ‖∑ j ∈ Finset.univ.erase ilast, ((B ilast j : ℝ) : ℂ) * w j‖
        ≤ ∑ j ∈ Finset.univ.erase ilast, ‖((B ilast j : ℝ) : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase ilast, B ilast j * ‖w j‖ := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hB_offdiag_nonneg ilast j (Finset.ne_of_mem_erase hj).symm)]
      _ ≤ ∑ j ∈ Finset.univ.erase ilast, B ilast j * R :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hle_R j)
              (hB_offdiag_nonneg ilast j (Finset.ne_of_mem_erase hj).symm)
      _ = (∑ j ∈ Finset.univ.erase ilast, B ilast j) * R := (Finset.sum_mul _ _ _).symm
  rw [hrow_split] at hnorm_lhs
  have hcontra : (∑ j ∈ Finset.univ.erase ilast, B ilast j) * R < (-B ilast ilast) * R :=
    mul_lt_mul_of_pos_right hstrict_dom hR_pos
  linarith

/-- **Linear Instability Theorem when `c - G'(t) > 0`:**
`P.jacobian (P.chainVec t)` has a strictly positive real eigenvalue `λ > 0` with nonzero real
eigenvector `u : Fin n → ℝ`. -/
theorem jacobian_exists_pos_eigenvalue_of_residual_deriv_pos (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {t : ℝ} (ht : t ∈ P.domChain) (hpos : 0 < P.c - deriv P.terminalLoss t) :
    ∃ (μ : ℝ) (u : Fin n → ℝ), 0 < μ ∧ u ≠ 0 ∧ P.jacobian (P.chainVec t) *ᵥ u = μ • u := by
  let J := P.jacobian (P.chainVec t)
  let p : Polynomial ℝ := J.charpoly
  -- `p(0) = det(-J) = (-1)^n * det(J) = -det(J) < 0`.
  have hp0 : p.eval 0 < 0 := by
    rw [Matrix.eval_charpoly]
    have h0 : Matrix.scalar (Fin n) (0 : ℝ) - J = -J := by simp
    rw [h0, Matrix.det_neg, Fintype.card_fin, Odd.neg_one_pow hn_odd]
    have hdet_pos : 0 < J.det := by
      rw [P.det_jacobian_chainVec hn_odd hn3 ht]
      exact mul_pos hpos (Finset.prod_pos fun r _ =>
        mul_pos (P.ha r) (P.chainX_pos_of_mem_domChain (by omega) (by omega) ht))
    linarith
  -- `p` is monic of degree `n ≥ 3 > 0`, so `p(x) → +∞` as `x → +∞`.
  have hmonic : p.Monic := Matrix.charpoly_monic J
  have hdeg_nat : p.natDegree = n := by
    simp [p]
  have hdeg_pos : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree (hmonic.ne_zero), hdeg_nat]
    exact_mod_cast (show 0 < n by omega)
  have htend : Filter.Tendsto (fun x => p.eval x) Filter.atTop Filter.atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos (by rw [hmonic.leadingCoeff]; norm_num)
  obtain ⟨M, hM_pos, hMp⟩ : ∃ M : ℝ, 0 < M ∧ 0 < p.eval M := by
    have h1 : ∀ᶠ x in Filter.atTop, (0 : ℝ) < x := Filter.eventually_gt_atTop 0
    have h2 : ∀ᶠ x in Filter.atTop, (0 : ℝ) < p.eval x := htend.eventually_gt_atTop 0
    exact (h1.and h2).exists
  -- IVT on `[0, M]` yields `μ ∈ (0, M]` with `p(μ) = 0`.
  obtain ⟨μ, hμ_Icc, hμ_root⟩ :=
    intermediate_value_Icc hM_pos.le (p.continuousOn (s := Set.Icc 0 M)) ⟨hp0.le, hMp.le⟩
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_Icc.1 fun h => by rw [← h] at hμ_root; linarith
  have hdet_zero : (Matrix.scalar (Fin n) μ - J).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hμ_root
  obtain ⟨u, hu_ne, hu_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  refine ⟨μ, u, hμ_pos, hu_ne, ?_⟩
  have hsub : (Matrix.scalar (Fin n) μ - J) *ᵥ u = μ • u - J *ᵥ u := by
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      sub_mul, Finset.sum_sub_distrib]
  rw [hsub, sub_eq_zero] at hu_eq
  exact hu_eq.symm

/-! ## Part D: Corollary 3 (Convexity of Anchored Secant Sublevel Sets) -/

/-- Extended anchored secant slope `H(t) = (G(t) - G(t₀)) / (t - t₀)` for `t ≠ t₀` and
`H(t₀) = G'(t₀)`. -/
noncomputable def anchoredSecant (t₀ t : ℝ) : ℝ :=
  if t = t₀ then deriv P.terminalLoss t₀
  else (P.terminalLoss t - P.terminalLoss t₀) / (t - t₀)

lemma continuousOn_anchoredSecant (hn : 2 ≤ n) {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) :
    ContinuousOn (P.anchoredSecant t₀) P.domChain := by
  have hG3 := P.hasDeriv3On_terminalLoss hn
  intro t ht
  by_cases hteq : t = t₀
  · subst hteq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp (hG3.deriv1 t ht)) ε hε
    refine ⟨δ, hδ, fun x _ hxdist => ?_⟩
    by_cases hxt : x = t
    · subst hxt; simp [anchoredSecant, hε]
    · have hs := hball hxt hxdist
      unfold anchoredSecant
      rw [ite_eq_right hxt, ite_eq_left rfl]
      simpa [slope_def_field] using hs
  · have hopen_ne : IsOpen (P.domChain ∩ {t₀}ᶜ) :=
      P.isOpen_domChain.inter isOpen_compl_singleton
    have ht_mem : t ∈ P.domChain ∩ {t₀}ᶜ := ⟨ht, hteq⟩
    have hcont_at : ContinuousAt (fun x => (P.terminalLoss x - P.terminalLoss t₀) / (x - t₀)) t := by
      have hGcont : ContinuousAt P.terminalLoss t := (hG3.deriv1 t ht).continuousAt
      exact (hGcont.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hteq)
    have hcongr : P.anchoredSecant t₀ =ᶠ[nhds t]
        fun x => (P.terminalLoss x - P.terminalLoss t₀) / (x - t₀) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨P.domChain ∩ {t₀}ᶜ, hopen_ne.mem_nhds ht_mem, fun x hx => ?_⟩
      unfold anchoredSecant
      exact ite_eq_right hx.2
    exact (hcont_at.congr hcongr.symm).continuousWithinAt

/-- Helper: unimodal functions (antitone on `I ∩ (-∞, c]`, monotone on `I ∩ [c, ∞)`) have
convex strict lower sublevel sets. -/
private lemma convex_sublevel_of_unimodal {I : Set ℝ} (hI : Convex ℝ I) {H : ℝ → ℝ}
    (huni : AntitoneOn H I ∨ MonotoneOn H I ∨
      ∃ c : ℝ, AntitoneOn H {t ∈ I | t ≤ c} ∧ MonotoneOn H {t ∈ I | c ≤ t})
    (γ : ℝ) : Convex ℝ {t ∈ I | H t < γ} := by
  rw [convex_iff_ordConnected]
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hzI : z ∈ I := hI.ordConnected.out hx.1 hy.1 hz
  refine ⟨hzI, ?_⟩
  rcases huni with hanti | hmono | ⟨c, hanti, hmono⟩
  · exact lt_of_le_of_lt (hanti hx.1 hzI hz.1) hx.2
  · exact lt_of_le_of_lt (hmono hzI hy.1 hz.2) hy.2
  · rcases le_or_gt z c with hzc | hcz
    · exact lt_of_le_of_lt (hanti ⟨hx.1, hz.1.trans hzc⟩ ⟨hzI, hzc⟩ hz.1) hx.2
    · exact lt_of_le_of_lt (hmono ⟨hzI, hcz.le⟩ ⟨hy.1, hcz.le.trans hz.2⟩ hz.2) hy.2

/-- Helper: if `f` is continuous on a convex set `S`, `HasDerivAt f (f' x) x` for `x ∈ S \ {t₀}`,
and `f' x ≥ 0` on `S \ {t₀}`, then `f` is monotone on `S` (and symmetrically for `f' x ≤ 0`). -/
private lemma monotoneOn_of_deriv_nonneg_punctured {S : Set ℝ} (hS : Convex ℝ S) {t₀ : ℝ}
    {f f' : ℝ → ℝ} (hcont : ContinuousOn f S)
    (hderiv : ∀ x ∈ S, x ≠ t₀ → HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ S, x ≠ t₀ → 0 ≤ f' x) : MonotoneOn f S := by
  have hseg : ∀ a b, a ∈ S → b ∈ S → a < b → (∀ x ∈ Set.Ioo a b, x ≠ t₀) → f a ≤ f b := by
    intro a b ha hb hab hne
    have hsub : Set.Icc a b ⊆ S := hS.ordConnected.out ha hb
    have hsub_oo : Set.Ioo a b ⊆ S := Set.Ioo_subset_Icc_self.trans hsub
    exact monotoneOn_of_deriv_nonneg (convex_Icc a b) (hcont.mono hsub)
      (fun x hx => (hderiv x (hsub_oo (by simpa [interior_Icc] using hx))
        (hne x (by simpa [interior_Icc] using hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' : x ∈ Set.Ioo a b := by simpa [interior_Icc] using hx
        rw [(hderiv x (hsub_oo hx') (hne x hx')).deriv]
        exact hnn x (hsub_oo hx') (hne x hx'))
      (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab.le
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_cases ht₀_in : t₀ ∈ Set.Ioo a b
    · have ht₀S : t₀ ∈ S := hS.ordConnected.out ha hb ⟨ht₀_in.1.le, ht₀_in.2.le⟩
      have h1 := hseg a t₀ ha ht₀S ht₀_in.1 fun x hx => hx.2.ne
      have h2 := hseg t₀ b ht₀S hb ht₀_in.2 fun x hx => hx.1.ne'
      exact h1.trans h2
    · exact hseg a b ha hb hlt fun x hx heq => ht₀_in (heq ▸ hx)

private lemma antitoneOn_of_deriv_nonpos_punctured {S : Set ℝ} (hS : Convex ℝ S) {t₀ : ℝ}
    {f f' : ℝ → ℝ} (hcont : ContinuousOn f S)
    (hderiv : ∀ x ∈ S, x ≠ t₀ → HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ S, x ≠ t₀ → f' x ≤ 0) : AntitoneOn f S := by
  have hm := monotoneOn_of_deriv_nonneg_punctured hS (t₀ := t₀) (f := fun x => -f x)
    (f' := fun x => -f' x) hcont.neg (fun x hx hne => (hderiv x hx hne).neg)
    (fun x hx hne => neg_nonneg.mpr (hnp x hx hne))
  intro a ha b hb hab
  have := hm ha hb hab
  linarith

/-- **Part D (Corollary 3 of `ALL-ODD-ORDERS.md`):**
For any anchor `t₀ ∈ P.domChain` and any level `γ : ℝ`, the strict lower sublevel set
`{t ∈ P.domChain | P.anchoredSecant t₀ t < γ}` is convex (empty or an interval). -/
theorem anchoredSecant_sublevel_convex (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) (γ : ℝ) :
    Convex ℝ {t ∈ P.domChain | P.anchoredSecant t₀ t < γ} := by
  have hG3 := P.hasDeriv3On_terminalLoss (by omega)
  let N : ℝ → ℝ := fun t => (t - t₀) * deriv P.terminalLoss t - P.terminalLoss t + P.terminalLoss t₀
  have hN_zero : N t₀ = 0 := by simp [N]
  have hN_deriv : ∀ t ∈ P.domChain, HasDerivAt N ((t - t₀) * deriv (deriv P.terminalLoss) t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => x - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have h2 := h1.mul (hG3.deriv2 t ht)
    have h3 := (h2.sub (hG3.deriv1 t ht)).add_const (P.terminalLoss t₀)
    exact h3.congr_deriv (by ring)
  have hH_deriv : ∀ t ∈ P.domChain, t ≠ t₀ →
      HasDerivAt (P.anchoredSecant t₀) (N t / (t - t₀) ^ 2) t := by
    intro t ht hne
    have hopen_ne : IsOpen (P.domChain ∩ {t₀}ᶜ) := P.isOpen_domChain.inter isOpen_compl_singleton
    have hcongr : P.anchoredSecant t₀ =ᶠ[nhds t]
        fun x => (P.terminalLoss x - P.terminalLoss t₀) / (x - t₀) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨P.domChain ∩ {t₀}ᶜ, hopen_ne.mem_nhds ⟨ht, hne⟩, fun x hx => ite_eq_right hx.2⟩
    have hnum : HasDerivAt (fun x => P.terminalLoss x - P.terminalLoss t₀)
        (deriv P.terminalLoss t) t := (hG3.deriv1 t ht).sub_const (P.terminalLoss t₀)
    have hden : HasDerivAt (fun x => x - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hq : HasDerivAt (fun x => (P.terminalLoss x - P.terminalLoss t₀) / (x - t₀))
        (N t / (t - t₀) ^ 2) t :=
      (hnum.div hden (sub_ne_zero.mpr hne)).congr_deriv (by dsimp only [N]; ring)
    exact hq.congr_of_eventuallyEq hcongr
  have hH_cont := P.continuousOn_anchoredSecant (by omega) ht₀
  -- Helper turning a sign split of `N` into unimodality of `H`.
  have hfrom_N_nonneg : (∀ t ∈ P.domChain, 0 ≤ N t) →
      Convex ℝ {t ∈ P.domChain | P.anchoredSecant t₀ t < γ} := fun hN =>
    convex_sublevel_of_unimodal P.convex_domChain
      (Or.inr (Or.inl (monotoneOn_of_deriv_nonneg_punctured P.convex_domChain hH_cont hH_deriv
        fun t ht hne => div_nonneg (hN t ht) (sq_nonneg _)))) γ
  have hfrom_N_nonpos : (∀ t ∈ P.domChain, N t ≤ 0) →
      Convex ℝ {t ∈ P.domChain | P.anchoredSecant t₀ t < γ} := fun hN =>
    convex_sublevel_of_unimodal P.convex_domChain
      (Or.inl (antitoneOn_of_deriv_nonpos_punctured P.convex_domChain hH_cont hH_deriv
        fun t ht hne => div_nonpos_of_nonpos_of_nonneg (hN t ht) (sq_nonneg _))) γ
  have hfrom_N_split : ∀ c : ℝ,
      (∀ t ∈ P.domChain, t ≤ c → N t ≤ 0) →
      (∀ t ∈ P.domChain, c ≤ t → 0 ≤ N t) →
      Convex ℝ {t ∈ P.domChain | P.anchoredSecant t₀ t < γ} := fun c hL hR => by
    have hconvL : Convex ℝ {t ∈ P.domChain | t ≤ c} :=
      P.convex_domChain.inter (convex_Iic c)
    have hconvR : Convex ℝ {t ∈ P.domChain | c ≤ t} :=
      P.convex_domChain.inter (convex_Ici c)
    refine convex_sublevel_of_unimodal P.convex_domChain (Or.inr (Or.inr ⟨c, ?_, ?_⟩)) γ
    · exact antitoneOn_of_deriv_nonpos_punctured hconvL
        (hH_cont.mono fun _ ht => ht.1)
        (fun t ht hne => hH_deriv t ht.1 hne)
        (fun t ht _ => div_nonpos_of_nonpos_of_nonneg (hL t ht.1 ht.2) (sq_nonneg _))
    · exact monotoneOn_of_deriv_nonneg_punctured hconvR
        (hH_cont.mono fun _ ht => ht.1)
        (fun t ht hne => hH_deriv t ht.1 hne)
        (fun t ht _ => div_nonneg (hR t ht.1 ht.2) (sq_nonneg _))
  -- Split according to whether `G''` has a zero in `P.domChain` (at most one by Lemma 2).
  by_cases hex : ∃ ξ ∈ P.domChain, deriv (deriv P.terminalLoss) ξ = 0
  · rcases hex with ⟨ξ, hξ_mem, hξ_zero⟩
    -- Since `G''` has at most 1 zero and `G'''(ξ) > 0`, `G'' < 0` left of `ξ` and `G'' > 0` right of `ξ`.
    have hG2_unique : ∀ t ∈ P.domChain, deriv (deriv P.terminalLoss) t = 0 → t = ξ := by
      intro t ht hz
      by_contra hne
      have hno2 := (finite_and_ncard_le_iff_no_strictMono).mp
        (P.second_deriv_zeros_ncard_le_one hn_odd hn3)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine hno2 ![t, ξ] (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact hlt) ?_
        intro i; fin_cases i
        · exact ⟨ht, hz⟩
        · exact ⟨hξ_mem, hξ_zero⟩
      · refine hno2 ![ξ, t] (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact hgt) ?_
        intro i; fin_cases i
        · exact ⟨hξ_mem, hξ_zero⟩
        · exact ⟨ht, hz⟩
    have hG3_pos := P.terminalLoss_third_deriv_pos_of_second_deriv_zero hn_odd hn3 hξ_mem hξ_zero
    have hG2_cont : ContinuousOn (deriv (deriv P.terminalLoss)) P.domChain :=
      fun x hx => (hG3.deriv3 x hx).continuousAt.continuousWithinAt
    have hG2_right : ∀ t ∈ P.domChain, ξ < t → 0 < deriv (deriv P.terminalLoss) t := by
      intro t ht hξt
      obtain ⟨u, huIoo, hupos⟩ := exists_pos_right_of_deriv_pos hξt hξ_zero (hG3.deriv3 ξ hξ_mem) hG3_pos
      have hu_mem : u ∈ P.domChain := P.convex_domChain.ordConnected.out hξ_mem ht ⟨huIoo.1.le, huIoo.2.le⟩
      by_contra hle
      have hne : deriv (deriv P.terminalLoss) t ≠ 0 := fun hz => hξt.ne' (hG2_unique t ht hz)
      have htneg : deriv (deriv P.terminalLoss) t < 0 := lt_of_le_of_ne (not_lt.mp hle) hne
      have hsub : Set.Icc u t ⊆ P.domChain := P.convex_domChain.ordConnected.out hu_mem ht
      obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' huIoo.2.le (hG2_cont.mono hsub) ⟨htneg.le, hupos.le⟩
      have hc_eq := hG2_unique c (hsub hcIcc) hc0
      linarith [huIoo.1, hcIcc.1]
    have hG2_left : ∀ t ∈ P.domChain, t < ξ → deriv (deriv P.terminalLoss) t < 0 := by
      intro t ht htξ
      -- Mirror around `ξ`: `x ↦ -G''(-x)` at `-ξ` has deriv `+G'''(ξ) > 0`, so `G'' < 0` left of `ξ`.
      have hslope : Filter.Tendsto
          (fun x => (x - ξ)⁻¹ * (deriv (deriv P.terminalLoss) x - deriv (deriv P.terminalLoss) ξ))
          (nhdsWithin ξ (Set.Iio ξ)) (nhds (deriv (deriv (deriv P.terminalLoss)) ξ)) := by
        have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (hG3.deriv3 ξ hξ_mem)).1
        have hfn : slope (deriv (deriv P.terminalLoss)) ξ =
            fun x => (x - ξ)⁻¹ * (deriv (deriv P.terminalLoss) x - deriv (deriv P.terminalLoss) ξ) := by
          ext x; rw [slope_def_field, div_eq_inv_mul]
        rwa [hfn] at h
      have hIoo_lt : ∀ᶠ x in nhdsWithin ξ (Set.Iio ξ), x ∈ Set.Ioo t ξ := Ioo_mem_nhdsLT htξ
      obtain ⟨u, huIoo, husl⟩ :=
        (hIoo_lt.and (hslope.eventually (Ioi_mem_nhds hG3_pos))).exists
      have huneg : deriv (deriv P.terminalLoss) u < 0 := by
        rw [hξ_zero, sub_zero] at husl
        have hinv : (u - ξ)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr huIoo.2)
        nlinarith
      have hu_mem : u ∈ P.domChain := P.convex_domChain.ordConnected.out ht hξ_mem ⟨huIoo.1.le, huIoo.2.le⟩
      by_contra hge
      have hne : deriv (deriv P.terminalLoss) t ≠ 0 := fun hz => htξ.ne (hG2_unique t ht hz)
      have htpos : 0 < deriv (deriv P.terminalLoss) t := lt_of_le_of_ne (not_lt.mp hge) hne.symm
      have hsub : Set.Icc t u ⊆ P.domChain := P.convex_domChain.ordConnected.out ht hu_mem
      obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' huIoo.1.le (hG2_cont.mono hsub) ⟨huneg.le, htpos.le⟩
      have hc_eq := hG2_unique c (hsub hcIcc) hc0
      linarith [huIoo.2, hcIcc.2]
    have hN_cont : ContinuousOn N P.domChain := fun x hx => (hN_deriv x hx).continuousAt.continuousWithinAt
    rcases le_or_gt t₀ ξ with ht₀_le | hξ_lt
    · -- Subcase `t₀ ≤ ξ`: `N ≤ 0` on `I ∩ (-∞, ξ]` and `N` is monotone on `I ∩ [ξ, ∞)`.
      have hN_left_t0 : ∀ t ∈ P.domChain, t ≤ t₀ → N t ≤ 0 := by
        have hconv : Convex ℝ {t ∈ P.domChain | t ≤ t₀} := P.convex_domChain.inter (convex_Iic t₀)
        have hm : MonotoneOn N {t ∈ P.domChain | t ≤ t₀} :=
          monotoneOn_of_deriv_nonneg_punctured hconv (t₀ := t₀) (hN_cont.mono fun _ ht => ht.1)
            (fun t ht _ => hN_deriv t ht.1)
            (fun t ht hne => by
              have hlt : t < t₀ := lt_of_le_of_ne ht.2 hne
              have hG2 := hG2_left t ht.1 (hlt.trans_le ht₀_le)
              exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) hG2.le)
        intro t ht hle
        simpa [hN_zero] using hm ⟨ht, hle⟩ ⟨ht₀, le_rfl⟩ hle
      have hN_mid : ∀ t ∈ P.domChain, t₀ ≤ t → t ≤ ξ → N t ≤ 0 := by
        have hconv : Convex ℝ {t ∈ P.domChain | t₀ ≤ t ∧ t ≤ ξ} :=
          P.convex_domChain.inter ((convex_Ici t₀).inter (convex_Iic ξ))
        have ha : AntitoneOn N {t ∈ P.domChain | t₀ ≤ t ∧ t ≤ ξ} :=
          antitoneOn_of_deriv_nonpos_punctured hconv (t₀ := ξ) (hN_cont.mono fun _ ht => ht.1)
            (fun t ht hne => hN_deriv t ht.1)
            (fun t ht hne => by
              have hlt : t < ξ := lt_of_le_of_ne ht.2.2 hne
              have hG2 := hG2_left t ht.1 hlt
              exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.1) hG2.le)
        intro t ht h1 h2
        simpa [hN_zero] using ha ⟨ht₀, le_rfl, ht₀_le⟩ ⟨ht, h1, h2⟩ h1
      have hN_le_xi : ∀ t ∈ P.domChain, t ≤ ξ → N t ≤ 0 := fun t ht hle => by
        rcases le_or_gt t t₀ with h1 | h1
        · exact hN_left_t0 t ht h1
        · exact hN_mid t ht h1.le hle
      have hN_mono_right : MonotoneOn N {t ∈ P.domChain | ξ ≤ t} := by
        have hconv : Convex ℝ {t ∈ P.domChain | ξ ≤ t} := P.convex_domChain.inter (convex_Ici ξ)
        exact monotoneOn_of_deriv_nonneg_punctured hconv (t₀ := ξ) (hN_cont.mono fun _ ht => ht.1)
          (fun t ht _ => hN_deriv t ht.1)
          (fun t ht hne => by
            have hgt : ξ < t := lt_of_le_of_ne ht.2 hne.symm
            have hG2 := hG2_right t ht.1 hgt
            exact mul_nonneg (sub_nonneg.mpr (ht₀_le.trans ht.2)) hG2.le)
      by_cases hpos_ex : ∃ u ∈ P.domChain, 0 < N u
      · let Spos : Set ℝ := {u ∈ P.domChain | 0 < N u}
        have hSpos_ne : Spos.Nonempty := hpos_ex
        have hSpos_bdd : BddBelow Spos := ⟨ξ, fun u hu => by
          by_contra hlt; exact (not_lt.mpr (hN_le_xi u hu.1 (not_le.mp hlt).le)) hu.2⟩
        let c := sInf Spos
        refine hfrom_N_split c ?_ ?_
        · intro t ht htc
          by_contra hgt
          have ht_mem : t ∈ Spos := ⟨ht, not_le.mp hgt⟩
          -- Since `Spos` is open in `P.domChain`, `t` cannot equal `sInf Spos`.
          have hopen_S : IsOpen Spos :=
            (hN_cont.isOpen_inter_preimage P.isOpen_domChain isOpen_Ioi)
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_S t ht_mem
          have hlt_mem : t - ε / 2 ∈ Spos := by
            apply hball
            rw [Metric.mem_ball, Real.dist_eq,
              show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
            linarith
          have : c ≤ t - ε / 2 := csInf_le hSpos_bdd hlt_mem
          linarith
        · intro t ht hct
          rcases eq_or_lt_of_le hct with heq | hlt
          · subst heq
            by_contra hneg
            have hlt0 : N c < 0 := not_le.mp hneg
            have hopen_neg : IsOpen {u ∈ P.domChain | N u < 0} :=
              hN_cont.isOpen_inter_preimage P.isOpen_domChain isOpen_Iio
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_neg c ⟨ht, hlt0⟩
            obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hSpos_ne (show c < c + ε / 2 by linarith)
            have hcu : c ≤ u := csInf_le hSpos_bdd huS
            have hu_ball : u ∈ Metric.ball c ε := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              constructor <;> linarith
            have hu_neg := (hball hu_ball).2
            linarith [huS.2]
          · obtain ⟨u, huS, hut⟩ := exists_lt_of_csInf_lt hSpos_ne hlt
            have hξu : ξ ≤ u := by
              by_contra hlt'; exact (not_lt.mpr (hN_le_xi u huS.1 (not_le.mp hlt').le)) huS.2
            exact huS.2.le.trans (hN_mono_right ⟨huS.1, hξu⟩ ⟨ht, hξu.trans hut.le⟩ hut.le)
      · exact hfrom_N_nonpos fun t ht => not_lt.mp fun h => hpos_ex ⟨t, ht, h⟩
    · -- Subcase `ξ < t₀`: `N ≥ 0` on `I ∩ [ξ, ∞)` and `N` is monotone on `I ∩ (-∞, ξ]`.
      have hN_right_t0 : ∀ t ∈ P.domChain, t₀ ≤ t → 0 ≤ N t := by
        have hconv : Convex ℝ {t ∈ P.domChain | t₀ ≤ t} := P.convex_domChain.inter (convex_Ici t₀)
        have hm : MonotoneOn N {t ∈ P.domChain | t₀ ≤ t} :=
          monotoneOn_of_deriv_nonneg_punctured hconv (t₀ := t₀) (hN_cont.mono fun _ ht => ht.1)
            (fun t ht _ => hN_deriv t ht.1)
            (fun t ht hne => by
              have hgt : t₀ < t := lt_of_le_of_ne ht.2 hne.symm
              have hG2 := hG2_right t ht.1 (hξ_lt.trans hgt)
              exact mul_nonneg (sub_nonneg.mpr ht.2) hG2.le)
        intro t ht hle
        simpa [hN_zero] using hm ⟨ht₀, le_rfl⟩ ⟨ht, hle⟩ hle
      have hN_mid : ∀ t ∈ P.domChain, ξ ≤ t → t ≤ t₀ → 0 ≤ N t := by
        have hconv : Convex ℝ {t ∈ P.domChain | ξ ≤ t ∧ t ≤ t₀} :=
          P.convex_domChain.inter ((convex_Ici ξ).inter (convex_Iic t₀))
        have ha : AntitoneOn N {t ∈ P.domChain | ξ ≤ t ∧ t ≤ t₀} :=
          antitoneOn_of_deriv_nonpos_punctured hconv (t₀ := ξ) (hN_cont.mono fun _ ht => ht.1)
            (fun t ht hne => hN_deriv t ht.1)
            (fun t ht hne => by
              have hgt : ξ < t := lt_of_le_of_ne ht.2.1 hne.symm
              have hG2 := hG2_right t ht.1 hgt
              exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.2) hG2.le)
        intro t ht h1 h2
        simpa [hN_zero] using ha ⟨ht, h1, h2⟩ ⟨ht₀, hξ_lt.le, le_rfl⟩ h2
      have hN_ge_xi : ∀ t ∈ P.domChain, ξ ≤ t → 0 ≤ N t := fun t ht hge => by
        rcases le_or_gt t₀ t with h1 | h1
        · exact hN_right_t0 t ht h1
        · exact hN_mid t ht hge h1.le
      have hN_mono_left : MonotoneOn N {t ∈ P.domChain | t ≤ ξ} := by
        have hconv : Convex ℝ {t ∈ P.domChain | t ≤ ξ} := P.convex_domChain.inter (convex_Iic ξ)
        exact monotoneOn_of_deriv_nonneg_punctured hconv (t₀ := ξ) (hN_cont.mono fun _ ht => ht.1)
          (fun t ht _ => hN_deriv t ht.1)
          (fun t ht hne => by
            have hlt : t < ξ := lt_of_le_of_ne ht.2 hne
            have hG2 := hG2_left t ht.1 hlt
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ht.2.trans hξ_lt.le)) hG2.le)
      by_cases hneg_ex : ∃ u ∈ P.domChain, N u < 0
      · let Sneg : Set ℝ := {u ∈ P.domChain | N u < 0}
        have hSneg_ne : Sneg.Nonempty := hneg_ex
        have hSneg_bdd : BddAbove Sneg := ⟨ξ, fun u hu => by
          by_contra hgt; exact (not_lt.mpr (hN_ge_xi u hu.1 (not_le.mp hgt).le)) hu.2⟩
        let c := sSup Sneg
        refine hfrom_N_split c ?_ ?_
        · intro t ht htc
          rcases eq_or_lt_of_le htc with heq | hlt
          · subst heq
            by_contra hpos
            have hgt0 : 0 < N c := not_le.mp hpos
            have hopen_pos : IsOpen {u ∈ P.domChain | 0 < N u} :=
              hN_cont.isOpen_inter_preimage P.isOpen_domChain isOpen_Ioi
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_pos c ⟨ht, hgt0⟩
            obtain ⟨u, huS, hu_gt⟩ := exists_lt_of_lt_csSup hSneg_ne (show c - ε / 2 < c by linarith)
            have huc : u ≤ c := le_csSup hSneg_bdd huS
            have hu_ball : u ∈ Metric.ball c ε := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              constructor <;> linarith
            have hu_pos := (hball hu_ball).2
            linarith [huS.2]
          · obtain ⟨u, huS, htu⟩ := exists_lt_of_lt_csSup hSneg_ne hlt
            have huξ : u ≤ ξ := by
              by_contra hgt'; exact (not_lt.mpr (hN_ge_xi u huS.1 (not_le.mp hgt').le)) huS.2
            exact (hN_mono_left ⟨ht, htu.le.trans huξ⟩ ⟨huS.1, huξ⟩ htu.le).trans huS.2.le
        · intro t ht hct
          by_contra hlt
          have ht_mem : t ∈ Sneg := ⟨ht, not_le.mp hlt⟩
          have hopen_S : IsOpen Sneg :=
            hN_cont.isOpen_inter_preimage P.isOpen_domChain isOpen_Iio
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_S t ht_mem
          have hgt_mem : t + ε / 2 ∈ Sneg := by
            apply hball
            rw [Metric.mem_ball, Real.dist_eq,
              show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (half_pos hε)]
            linarith
          have : t + ε / 2 ≤ c := le_csSup hSneg_bdd hgt_mem
          linarith
      · exact hfrom_N_nonneg fun t ht => not_lt.mp fun h => hneg_ex ⟨t, ht, h⟩
  · -- No zero of `G''` on `P.domChain`, so `G''` has constant strict sign on `P.domChain`.
    have hG2_ne : ∀ t ∈ P.domChain, deriv (deriv P.terminalLoss) t ≠ 0 :=
      fun t ht hz => hex ⟨t, ht, hz⟩
    have hG2_cont : ContinuousOn (deriv (deriv P.terminalLoss)) P.domChain :=
      fun x hx => (hG3.deriv3 x hx).continuousAt.continuousWithinAt
    have hN_cont : ContinuousOn N P.domChain :=
      fun x hx => (hN_deriv x hx).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (hG2_ne t₀ ht₀) with hG2_neg0 | hG2_pos0
    · have hG2_all_neg : ∀ t ∈ P.domChain, deriv (deriv P.terminalLoss) t < 0 := by
        intro t ht
        by_contra hge
        have htpos : 0 < deriv (deriv P.terminalLoss) t :=
          lt_of_le_of_ne (not_lt.mp hge) (hG2_ne t ht).symm
        rcases le_or_gt t₀ t with hle | hgt
        · have hsub := P.convex_domChain.ordConnected.out ht₀ ht
          obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc hle (hG2_cont.mono hsub) ⟨hG2_neg0.le, htpos.le⟩
          exact hG2_ne c (hsub hcIcc) hc0
        · have hsub := P.convex_domChain.ordConnected.out ht ht₀
          obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' hgt.le (hG2_cont.mono hsub) ⟨hG2_neg0.le, htpos.le⟩
          exact hG2_ne c (hsub hcIcc) hc0
      refine hfrom_N_nonpos fun t ht => ?_
      rcases le_or_gt t t₀ with hle | hgt
      · have hconv : Convex ℝ {x ∈ P.domChain | x ≤ t₀} := P.convex_domChain.inter (convex_Iic t₀)
        have hm := monotoneOn_of_deriv_nonneg_punctured hconv (t₀ := t₀)
          (hN_cont.mono fun _ hx => hx.1) (fun x hx _ => hN_deriv x hx.1)
          (fun x hx _ => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.2) (hG2_all_neg x hx.1).le)
        simpa [hN_zero] using hm ⟨ht, hle⟩ ⟨ht₀, le_rfl⟩ hle
      · have hconv : Convex ℝ {x ∈ P.domChain | t₀ ≤ x} := P.convex_domChain.inter (convex_Ici t₀)
        have ha := antitoneOn_of_deriv_nonpos_punctured hconv (t₀ := t₀)
          (hN_cont.mono fun _ hx => hx.1) (fun x hx _ => hN_deriv x hx.1)
          (fun x hx _ => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) (hG2_all_neg x hx.1).le)
        simpa [hN_zero] using ha ⟨ht₀, le_rfl⟩ ⟨ht, hgt.le⟩ hgt.le
    · have hG2_all_pos : ∀ t ∈ P.domChain, 0 < deriv (deriv P.terminalLoss) t := by
        intro t ht
        by_contra hle
        have htneg : deriv (deriv P.terminalLoss) t < 0 :=
          lt_of_le_of_ne (not_lt.mp hle) (hG2_ne t ht)
        rcases le_or_gt t₀ t with hle' | hgt
        · have hsub := P.convex_domChain.ordConnected.out ht₀ ht
          obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' hle' (hG2_cont.mono hsub) ⟨htneg.le, hG2_pos0.le⟩
          exact hG2_ne c (hsub hcIcc) hc0
        · have hsub := P.convex_domChain.ordConnected.out ht ht₀
          obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc hgt.le (hG2_cont.mono hsub) ⟨htneg.le, hG2_pos0.le⟩
          exact hG2_ne c (hsub hcIcc) hc0
      refine hfrom_N_nonneg fun t ht => ?_
      rcases le_or_gt t t₀ with hle | hgt
      · have hconv : Convex ℝ {x ∈ P.domChain | x ≤ t₀} := P.convex_domChain.inter (convex_Iic t₀)
        have ha := antitoneOn_of_deriv_nonpos_punctured hconv (t₀ := t₀)
          (hN_cont.mono fun _ hx => hx.1) (fun x hx _ => hN_deriv x hx.1)
          (fun x hx _ => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (hG2_all_pos x hx.1).le)
        simpa [hN_zero] using ha ⟨ht, hle⟩ ⟨ht₀, le_rfl⟩ hle
      · have hconv : Convex ℝ {x ∈ P.domChain | t₀ ≤ x} := P.convex_domChain.inter (convex_Ici t₀)
        have hm := monotoneOn_of_deriv_nonneg_punctured hconv (t₀ := t₀)
          (hN_cont.mono fun _ hx => hx.1) (fun x hx _ => hN_deriv x hx.1)
          (fun x hx _ => mul_nonneg (sub_nonneg.mpr hx.2) (hG2_all_pos x hx.1).le)
        simpa [hN_zero] using hm ⟨ht₀, le_rfl⟩ ⟨ht, hgt.le⟩ hgt.le

end ChainParams

/-! ## Part E: Unconditional Constructive Attainment for ALL Odd `n ≥ 3` and ALL `m ≥ 2` -/

/-- Explicit constructive physical mass-action witness attaining 3 distinct nondegenerate
positive steady states (Hurwitz stable, unstable, Hurwitz stable) for EVERY odd `n ≥ 3`
and EVERY integer `m ≥ 2`.
- Pair-removal rates: `a_i = 4 n m` for all `0 ≤ i < n - 1`
- Conversion rate: `k = 1` (so `c = m`)
- Linear outflows: `e_0 = 1/4` (so `d_0 = 5/4`), `e_i = 1/(4n)` for `i ≥ 1`
- Inflows chosen so `x* = (1, ..., 1)` is a steady state with `c - G'(1) > 0`. -/
noncomputable def witnessNetwork (n m : ℕ) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) :
    SequestrationNetwork n m where
  a := fun _ => 4 * (n : ℝ) * (m : ℝ)
  k := 1
  e := fun i => if i.val = 0 then (1 : ℝ) / 4 else 1 / (4 * (n : ℝ))
  b := fun i =>
    if i.val = 0 then (5 : ℝ) / 4 + 4 * (n : ℝ) * (m : ℝ)
    else if i.val + 1 < n then 1 / (4 * (n : ℝ)) + 8 * (n : ℝ) * (m : ℝ)
    else 1 / (4 * (n : ℝ)) + (4 * (n : ℝ) - 1) * (m : ℝ)
  ha := fun _ => by
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  hk := zero_lt_one
  he := fun i => by
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    split_ifs <;> positivity
  hb := fun i => by
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have h4n1 : 0 < 4 * (n : ℝ) - 1 := by linarith
    split_ifs <;> positivity

/-- Helper: if `f a = 0` and `f' a > 0`, then `f x < 0` for `x` slightly to the left of `a`. -/
private lemma exists_neg_left_of_deriv_pos {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hb_zero : f b = 0) (hd : HasDerivAt f d b) (hd_pos : 0 < d) :
    ∃ x ∈ Set.Ioo a b, f x < 0 := by
  have hslope : Filter.Tendsto (fun x => (x - b)⁻¹ * (f x - f b))
      (nhdsWithin b (Set.Iio b)) (nhds d) := by
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
    have hfn : slope f b = fun x => (x - b)⁻¹ * (f x - f b) := by
      ext x; rw [slope_def_field, div_eq_inv_mul]
    rwa [hfn] at h
  have hIoo_ev : ∀ᶠ x in nhdsWithin b (Set.Iio b), x ∈ Set.Ioo a b := Ioo_mem_nhdsLT hab
  obtain ⟨x, hxIoo, hxsl⟩ :=
    (hIoo_ev.and (hslope.eventually (Ioi_mem_nhds hd_pos))).exists
  refine ⟨x, hxIoo, ?_⟩
  rw [hb_zero, sub_zero] at hxsl
  have hinv : (x - b)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hxIoo.2)
  nlinarith

/-- The explicit `witnessNetwork n m` has exactly 3 positive steady states for EVERY odd `n ≥ 3`
and EVERY `m ≥ 2`. -/
theorem witnessNetwork_ncard_eq_three {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) :
    let N := witnessNetwork n m hn3 hm2
    let P := N.toChainParams (by omega)
    P.seqSteadyStates.Finite ∧ P.seqSteadyStates.ncard = 3 := by
  intro N P
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  -- Step 1: `x* = (1, ..., 1)` is a positive steady state of `P`.
  have hone_ss : P.IsSeqSteadyState (fun _ => 1) := by
    refine ⟨fun _ => zero_lt_one, fun i => ?_⟩
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, P.vectorField_zero (by omega)]
      simp [P, N, SequestrationNetwork.toChainParams, witnessNetwork]
      ring
    · by_cases hilt : i.val + 1 < n
      · have hi_eq : i = ⟨i.val, i.isLt⟩ := rfl
        rw [hi_eq, P.vectorField_mid (fun _ => 1) (by omega) hilt]
        simp [P, N, SequestrationNetwork.toChainParams, witnessNetwork, hi0, hilt]
        ring
      · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by have := i.isLt; omega)
        rw [hi_eq, P.vectorField_last (by omega)]
        have hne0 : n - 1 ≠ 0 := by omega
        have hnotlt : ¬ (n - 1 + 1 < n) := by omega
        simp [P, N, SequestrationNetwork.toChainParams, witnessNetwork, hne0, hnotlt]
        ring
  obtain ⟨h1_dom, h1_vec, h1_res⟩ := P.eq_chainVec_of_isSeqSteadyState (by omega) hone_ss
  change (1 : ℝ) ∈ P.domChain at h1_dom
  change P.chainVec 1 = fun _ => 1 at h1_vec
  change P.residual 1 = 0 at h1_res
  -- Exact chain values at `t = 1`.
  have hx1 : ∀ i < n, P.chainX i 1 = 1 := fun i hi => by
    have h := congrFun h1_vec ⟨i, hi⟩
    simpa [ChainParams.chainVec] using h
  have hy1 : ∀ i < n - 1, P.chainY i 1 = 4 * (n : ℝ) * (m : ℝ) := fun i hi => by
    have hpf := P.pairFlux_chainVec (by omega) (j := i) (by omega) h1_dom
    rw [h1_vec] at hpf
    unfold ChainParams.pairFlux at hpf
    rw [dite_eq_left (by omega)] at hpf
    simpa [P, N, SequestrationNetwork.toChainParams, witnessNetwork] using hpf.symm
  -- Step 2: Bound the linear Taylor jets `l_i` and `P_i` at `t₀ = 1` by induction on `i < n`.
  have hjet_bound : ∀ i < n,
      jet1 (P.rescaledZ 1 i) ≤ 1 + (i : ℝ) / (2 * (n : ℝ)) ∧
      jet1 (P.rescaledK 1 i) ≤ 5 / 4 + (i : ℝ) / (2 * (n : ℝ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hz := (P.jet_rescaledZ_zero h1_dom (by omega)).1
      have hk := (P.jet_rescaledK_zero h1_dom (by omega)).1
      have hd0 : P.dVal 0 = 5 / 4 := by
        rw [P.dVal_eq (by omega)]
        simp [P, N, SequestrationNetwork.toChainParams, witnessNetwork]
        norm_num
      rw [hz, hk, hd0, ChainParams.chainX_zero]
      simp
    | succ i ih =>
      intro hi
      obtain ⟨hl_le, hP_le⟩ := ih (by omega)
      have hl' := (P.jet_rescaledZ_succ (by omega) h1_dom (i := i) (by omega)).1
      have hP' := (P.jet_rescaledK_succ (by omega) h1_dom (i := i) (by omega)).1
      have hi_le_n : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i ≤ n by omega)
      have hP_lt2 : jet1 (P.rescaledK 1 i) ≤ 2 := by
        have hdiv : (i : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hstep_l : jet1 (P.rescaledK 1 i) / P.chainY i 1 ≤ 1 / (2 * (n : ℝ)) := by
        rw [hy1 i (by omega)]
        have hden : 0 < 4 * (n : ℝ) * (m : ℝ) := by positivity
        rw [div_le_div_iff₀ hden (by positivity)]
        nlinarith
      have hl'_le : jet1 (P.rescaledZ 1 (i + 1)) ≤ 1 + ((i + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
        rw [hl']
        push_cast
        have hadd : (i : ℝ) / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = ((i : ℝ) + 1) / (2 * (n : ℝ)) := by
          ring
        linarith
      have hl'_le2 : jet1 (P.rescaledZ 1 (i + 1)) ≤ 2 := by
        have hi1_le_n : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i + 1 ≤ n by omega)
        have hdiv : ((i + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hd_succ : P.dVal (i + 1) = 1 / (4 * (n : ℝ)) := by
        rw [P.dVal_eq hi]
        simp [P, N, SequestrationNetwork.toChainParams, witnessNetwork]
      have hP'_le : jet1 (P.rescaledK 1 (i + 1)) ≤ 5 / 4 + ((i + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
        rw [hP', hd_succ, hx1 (i + 1) hi, mul_one]
        push_cast
        have hstep_P : 1 / (4 * (n : ℝ)) * jet1 (P.rescaledZ 1 (i + 1)) ≤ 1 / (2 * (n : ℝ)) := by
          have h1 : 1 / (4 * (n : ℝ)) * jet1 (P.rescaledZ 1 (i + 1)) ≤ 1 / (4 * (n : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left hl'_le2 (by positivity)
          have h2 : 1 / (4 * (n : ℝ)) * 2 = 1 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
          linarith
        have hadd : (i : ℝ) / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = ((i : ℝ) + 1) / (2 * (n : ℝ)) := by
          ring
        linarith
      exact ⟨hl'_le, hP'_le⟩
  -- Therefore `G'(1) = jet1 (rescaledK 1 (n - 1)) < 7/4 < 2 ≤ m = c`, so `R'(1) > 0`!
  have hG1_lt : deriv P.terminalLoss 1 < P.c := by
    have hK := (P.jet_rescaledK_last_eq_terminalLoss hn_odd hn3 h1_dom).1
    have hbd := (hjet_bound (n - 1) (by omega)).2
    have hlt_half : ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) < 1 / 2 := by
      have hnum : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hc_eq : P.c = (m : ℝ) := by simp [P, N, SequestrationNetwork.toChainParams, witnessNetwork]
    rw [one_mul] at hK
    rw [hc_eq]
    linarith
  have hR1_deriv_pos : 0 < P.c - deriv P.terminalLoss 1 := by linarith
  -- Step 3: Bracket three roots `t₁ < 1 < t₃` using endpoint limits and IVT!
  have hne : P.domChain.Nonempty := ⟨1, h1_dom⟩
  let α := sInf P.domChain
  let β := sSup P.domChain
  have hIoo := P.domChain_eq_Ioo (by omega) hne
  have h1_Ioo : (1 : ℝ) ∈ Set.Ioo α β := by rwa [← hIoo]
  -- Left root `t₁ ∈ (α, 1)`:
  obtain ⟨tM_L, htM_L_Ioo, htM_L_neg⟩ :=
    exists_neg_left_of_deriv_pos h1_Ioo.1 h1_res (P.hasDerivAt_residual (by omega) h1_dom) hR1_deriv_pos
  have hIoo_L : ∀ᶠ t in nhdsWithin α (Set.Ioi α), t ∈ Set.Ioo α tM_L := Ioo_mem_nhdsGT htM_L_Ioo.1
  obtain ⟨tL, htL_Ioo, htL_pos⟩ :=
    (hIoo_L.and (P.eventually_residual_pos_left hn_odd hn3 hne)).exists
  have htL_mem : tL ∈ P.domChain := by
    rw [hIoo]; exact ⟨htL_Ioo.1, htL_Ioo.2.trans (htM_L_Ioo.2.trans h1_Ioo.2)⟩
  have htML_mem : tM_L ∈ P.domChain := by
    rw [hIoo]; exact ⟨htM_L_Ioo.1, htM_L_Ioo.2.trans h1_Ioo.2⟩
  have hsubL : Set.Icc tL tM_L ⊆ P.domChain := P.convex_domChain.ordConnected.out htL_mem htML_mem
  have hcontL : ContinuousOn P.residual (Set.Icc tL tM_L) :=
    fun x hx => (P.hasDerivAt_residual (by omega) (hsubL hx)).continuousAt.continuousWithinAt
  obtain ⟨t₁, ht₁_Icc, hr₁⟩ :=
    intermediate_value_Icc' htL_Ioo.2.le hcontL ⟨htM_L_neg.le, htL_pos.le⟩
  have ht₁_mem : t₁ ∈ P.domChain := hsubL ht₁_Icc
  have ht₁_lt1 : t₁ < 1 := ht₁_Icc.2.trans_lt htM_L_Ioo.2
  -- Right root `t₃ ∈ (1, β)`:
  obtain ⟨tM_R, htM_R_Ioo, htM_R_pos⟩ :=
    ChainParams.exists_pos_right_of_deriv_pos h1_Ioo.2 h1_res
      (P.hasDerivAt_residual (by omega) h1_dom) hR1_deriv_pos
  have hIoo_R : ∀ᶠ t in nhdsWithin β (Set.Iio β), t ∈ Set.Ioo tM_R β := Ioo_mem_nhdsLT htM_R_Ioo.2
  obtain ⟨tR, htR_Ioo, htR_neg⟩ :=
    (hIoo_R.and (P.eventually_residual_neg_right hn_odd hn3 hne)).exists
  have htMR_mem : tM_R ∈ P.domChain := by
    rw [hIoo]; exact ⟨h1_Ioo.1.trans htM_R_Ioo.1, htM_R_Ioo.2⟩
  have htR_mem : tR ∈ P.domChain := by
    rw [hIoo]; exact ⟨(h1_Ioo.1.trans htM_R_Ioo.1).trans htR_Ioo.1, htR_Ioo.2⟩
  have hsubR : Set.Icc tM_R tR ⊆ P.domChain := P.convex_domChain.ordConnected.out htMR_mem htR_mem
  have hcontR : ContinuousOn P.residual (Set.Icc tM_R tR) :=
    fun x hx => (P.hasDerivAt_residual (by omega) (hsubR hx)).continuousAt.continuousWithinAt
  obtain ⟨t₃, ht₃_Icc, hr₃⟩ :=
    intermediate_value_Icc' htR_Ioo.1.le hcontR ⟨htR_neg.le, htM_R_pos.le⟩
  have ht₃_mem : t₃ ∈ P.domChain := hsubR ht₃_Icc
  have h1_lt_t₃ : 1 < t₃ := htM_R_Ioo.1.trans_le ht₃_Icc.1
  -- Conclude `P.seqSteadyStates.Finite ∧ P.seqSteadyStates.ncard = 3`.
  have hupper := P.seqSteadyStates_finite_and_ncard_le_three hn_odd hn3
  refine ⟨hupper.1, le_antisymm hupper.2 ?_⟩
  have hbij := P.chainVec_bijOn (by omega)
  have hsub3 : ({P.chainVec t₁, P.chainVec 1, P.chainVec t₃} : Set (Fin n → ℝ)) ⊆
      P.seqSteadyStates := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hbij.mapsTo ⟨ht₁_mem, hr₁⟩
    · exact hbij.mapsTo ⟨h1_dom, h1_res⟩
    · exact hbij.mapsTo ⟨ht₃_mem, hr₃⟩
  have h12_ne : P.chainVec t₁ ≠ P.chainVec 1 := fun h =>
    ht₁_lt1.ne (hbij.injOn ⟨ht₁_mem, hr₁⟩ ⟨h1_dom, h1_res⟩ h)
  have h13_ne : P.chainVec t₁ ≠ P.chainVec t₃ := fun h =>
    (ht₁_lt1.trans h1_lt_t₃).ne (hbij.injOn ⟨ht₁_mem, hr₁⟩ ⟨ht₃_mem, hr₃⟩ h)
  have h23_ne : P.chainVec 1 ≠ P.chainVec t₃ := fun h =>
    h1_lt_t₃.ne (hbij.injOn ⟨h1_dom, h1_res⟩ ⟨ht₃_mem, hr₃⟩ h)
  have hcard3 : ({P.chainVec t₁, P.chainVec 1, P.chainVec t₃} : Set (Fin n → ℝ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [h23_ne]
    · simp [h12_ne, h13_ne]
  calc 3 = ({P.chainVec t₁, P.chainVec 1, P.chainVec t₃} : Set (Fin n → ℝ)).ncard := hcard3.symm
    _ ≤ P.seqSteadyStates.ncard := Set.ncard_le_ncard hsub3 hupper.1

end TangWang
