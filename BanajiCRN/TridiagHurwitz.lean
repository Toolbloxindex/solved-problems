module

public import BanajiCRN.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tridiagonal Sign Stability and Theorem 1(a)

This module proves:
* `tridiag_isHurwitz` (Lemma 1 / `lem:tridiag`): every real tridiagonal matrix with strictly
  negative diagonal entries, strictly positive superdiagonal entries, and strictly negative
  subdiagonal entries is Hurwitz.
* `pathNetwork_jacobian_isHurwitz` (Theorem 1(a)): for every `n : ℕ`, every positive general
  rate vector `v` of `pathNetwork n`, and every positive concentration `x ∈ PosOrthant n`,
  the Jacobian `jacobian (networkODE (pathNetwork n) v) x` is Hurwitz.
-/

@[expose] public section

namespace BanajiCRN

open scoped BigOperators Matrix

/-! ### Part 1: Lemma 1 (Diagonal Similarity for Sign-Stable Tridiagonal Matrices) -/

/-- Recursive positive diagonal scaling vector for a real tridiagonal matrix `J`:
`P(0) = 1` and `P(k + 1) = P(k) * √((-J_{k+1, k}) / J_{k, k+1})`. -/
noncomputable def tridiagScale {n : ℕ} (J : Mat n) : ∀ m : ℕ, m < n → ℝ
  | 0, _ => 1
  | k + 1, hk =>
    tridiagScale J k (by omega) *
      Real.sqrt ((-J ⟨k + 1, hk⟩ ⟨k, by omega⟩) / J ⟨k, by omega⟩ ⟨k + 1, hk⟩)

theorem tridiagScale_pos {n : ℕ} (J : Mat n)
    (hsup : ∀ k : Fin (n - 1), 0 < J (pathLo k) (pathHi k))
    (hsub : ∀ k : Fin (n - 1), J (pathHi k) (pathLo k) < 0) :
    ∀ (m : ℕ) (hm : m < n), 0 < tridiagScale J m hm := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [tridiagScale]
  | succ k ih =>
    intro hk
    simp only [tridiagScale]
    have hprev := ih (by omega)
    let kf : Fin (n - 1) := ⟨k, by omega⟩
    have hb : 0 < J ⟨k, by omega⟩ ⟨k + 1, hk⟩ := hsup kf
    have hc : 0 < -J ⟨k + 1, hk⟩ ⟨k, by omega⟩ := neg_pos.mpr (hsub kf)
    exact mul_pos hprev (Real.sqrt_pos.mpr (div_pos hc hb))

theorem tridiagScale_skew {n : ℕ} (J : Mat n)
    (hsup : ∀ k : Fin (n - 1), 0 < J (pathLo k) (pathHi k))
    (hsub : ∀ k : Fin (n - 1), J (pathHi k) (pathLo k) < 0)
    (k : Fin (n - 1)) :
    (tridiagScale J k.1 (by omega))⁻¹ * J (pathLo k) (pathHi k) *
        tridiagScale J (k.1 + 1) (by omega) =
      -((tridiagScale J (k.1 + 1) (by omega))⁻¹ * J (pathHi k) (pathLo k) *
        tridiagScale J k.1 (by omega)) := by
  set p := tridiagScale J k.1 (by omega)
  have hp : 0 < p := tridiagScale_pos J hsup hsub k.1 (by omega)
  have hb : 0 < J (pathLo k) (pathHi k) := hsup k
  have hc : 0 < -J (pathHi k) (pathLo k) := neg_pos.mpr (hsub k)
  set r := Real.sqrt ((-J (pathHi k) (pathLo k)) / J (pathLo k) (pathHi k))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hc hb)
  have hr_sq : r * r = (-J (pathHi k) (pathLo k)) / J (pathLo k) (pathHi k) :=
    Real.mul_self_sqrt (le_of_lt (div_pos hc hb))
  have hp1 : tridiagScale J (k.1 + 1) (by omega) = p * r := rfl
  rw [hp1]
  have h1 : p⁻¹ * J (pathLo k) (pathHi k) * (p * r) = J (pathLo k) (pathHi k) * r := by
    field_simp [hp.ne']
  have h2 : (p * r)⁻¹ * J (pathHi k) (pathLo k) * p = J (pathHi k) (pathLo k) / r := by
    field_simp [hp.ne', hr_pos.ne']
  rw [h1, h2]
  have h3 : J (pathLo k) (pathHi k) * (r * r) = -J (pathHi k) (pathLo k) := by
    rw [hr_sq]
    field_simp [hb.ne']
  have h4 : J (pathLo k) (pathHi k) * r * r = -J (pathHi k) (pathLo k) := by
    linarith [mul_assoc (J (pathLo k) (pathHi k)) r r]
  field_simp [hr_pos.ne']
  linarith

/-- Helper: real part of `conj a * (c * b) + conj b * (-c * a)` vanishes for real `c`. -/
private theorem re_conj_skew_pair (c : ℝ) (a b : ℂ) :
    (starRingEnd ℂ a * ((c : ℂ) * b) + starRingEnd ℂ b * ((-(c : ℂ)) * a)).re = 0 := by
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Helper: real part of `∑ i, ∑ j, conj (v i) * (A i j : ℂ) * v j` when `A` has skew-symmetric
off-diagonal entries. -/
private theorem re_quadForm_of_skew_offdiag {n : ℕ} (A : Mat n)
    (hskew : ∀ i j : Fin n, i ≠ j → A i j = -A j i) (v : Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * ((A i j : ℂ) * v j)).re =
      ∑ i : Fin n, A i i * Complex.normSq (v i) := by
  have hdouble :
      2 * (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * ((A i j : ℂ) * v j)).re =
      2 * ∑ i : Fin n, A i i * Complex.normSq (v i) := by
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * ((A i j : ℂ) * v j)).re =
        (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v j) * ((A j i : ℂ) * v i)).re := by
      congr 1
      rw [Finset.sum_comm]
    have hsum :
        2 * (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * ((A i j : ℂ) * v j)).re =
        ∑ i : Fin n, ∑ j : Fin n,
          (starRingEnd ℂ (v i) * ((A i j : ℂ) * v j) +
            starRingEnd ℂ (v j) * ((A j i : ℂ) * v i)).re := by
      calc 2 * (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * ((A i j : ℂ) * v j)).re
          = (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * ((A i j : ℂ) * v j)).re +
            (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v j) * ((A j i : ℂ) * v i)).re := by
              rw [two_mul, ← hswap]
        _ = ∑ i : Fin n, ∑ j : Fin n,
            ((starRingEnd ℂ (v i) * ((A i j : ℂ) * v j)).re +
              (starRingEnd ℂ (v j) * ((A j i : ℂ) * v i)).re) := by
              simp only [Complex.re_sum, Finset.sum_add_distrib]
        _ = _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← Complex.add_re]
    rw [hsum]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n,
          (starRingEnd ℂ (v i) * ((A i j : ℂ) * v j) +
            starRingEnd ℂ (v j) * ((A j i : ℂ) * v i)).re) =
        2 * (A i i * Complex.normSq (v i)) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
        ring
      · intro j _ hji
        have hA : A j i = -A i j := hskew j i hji
        rw [hA, Complex.ofReal_neg]
        exact re_conj_skew_pair (A i j) (v i) (v j)
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [hinner, ← Finset.mul_sum]
  linarith

/-- **Lemma 1 (`lem:tridiag`):** Every real tridiagonal matrix with strictly negative diagonal,
strictly positive superdiagonal, and strictly negative subdiagonal is Hurwitz. -/
theorem tridiag_isHurwitz {n : ℕ} (J : Mat n)
    (hdiag : ∀ i : Fin n, J i i < 0)
    (hsup : ∀ k : Fin (n - 1), 0 < J (pathLo k) (pathHi k))
    (hsub : ∀ k : Fin (n - 1), J (pathHi k) (pathLo k) < 0)
    (htridiag : ∀ i j : Fin n, i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → J i j = 0) :
    IsHurwitz J := by
  intro μ w hw hmul
  let p : Fin n → ℝ := fun i => tridiagScale J i.1 i.2
  have hp : ∀ i : Fin n, 0 < p i := fun i => tridiagScale_pos J hsup hsub i.1 i.2
  let A : Mat n := fun i j => (p i)⁻¹ * J i j * p j
  have hAdiag : ∀ i : Fin n, A i i = J i i := fun i => by
    simp only [A]
    field_simp [(hp i).ne']
  have hAskew : ∀ i j : Fin n, i ≠ j → A i j = -A j i := by
    intro i j hij
    by_cases h1 : i.1 + 1 = j.1
    · let k : Fin (n - 1) := ⟨i.1, by omega⟩
      have hi : i = pathLo k := Fin.ext rfl
      have hj : j = pathHi k := Fin.ext h1.symm
      rw [hi, hj]
      exact tridiagScale_skew J hsup hsub k
    · by_cases h2 : j.1 + 1 = i.1
      · let k : Fin (n - 1) := ⟨j.1, by omega⟩
        have hj : j = pathLo k := Fin.ext rfl
        have hi : i = pathHi k := Fin.ext h2.symm
        rw [hi, hj]
        have h := tridiagScale_skew J hsup hsub k
        change (p (pathHi k))⁻¹ * J (pathHi k) (pathLo k) * p (pathLo k) =
          -((p (pathLo k))⁻¹ * J (pathLo k) (pathHi k) * p (pathHi k))
        simp only [p, pathLo, pathHi] at h ⊢
        linarith [h]
      · have hJij : J i j = 0 := htridiag i j hij h1 h2
        have hJji : J j i = 0 := htridiag j i hij.symm h2 h1
        simp [A, hJij, hJji]
  let v : Fin n → ℂ := fun i => ((p i)⁻¹ : ℂ) * w i
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hw
    funext i
    have hvi : ((p i)⁻¹ : ℂ) * w i = 0 := congrFun hv0 i
    have hpi : ((p i)⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (hp i).ne'
    exact (mul_eq_zero.mp hvi).resolve_left hpi
  have hAv : ∀ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * v j = μ * v i := by
    intro i
    have hrow : ∑ j : Fin n, (J i j : ℂ) * w j = μ * w i := by
      have := congrFun hmul i
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
    calc ∑ j : Fin n, (A i j : ℂ) * v j
        = ∑ j : Fin n, ((p i)⁻¹ : ℂ) * ((J i j : ℂ) * w j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [A, v, Complex.ofReal_mul, Complex.ofReal_inv]
          have hpj : (p j : ℂ) ≠ 0 := by exact_mod_cast (hp j).ne'
          field_simp [hpj]
      _ = ((p i)⁻¹ : ℂ) * ∑ j : Fin n, (J i j : ℂ) * w j := by rw [← Finset.mul_sum]
      _ = ((p i)⁻¹ : ℂ) * (μ * w i) := by rw [hrow]
      _ = μ * v i := by simp only [v]; ring
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * ((A i j : ℂ) * v j)) =
      μ * ∑ i : Fin n, (Complex.normSq (v i) : ℂ) := by
    calc ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * ((A i j : ℂ) * v j)
        = ∑ i : Fin n, starRingEnd ℂ (v i) * (∑ j : Fin n, (A i j : ℂ) * v j) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      _ = ∑ i : Fin n, starRingEnd ℂ (v i) * (μ * v i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hAv i]
      _ = μ * ∑ i : Fin n, (Complex.normSq (v i) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hns : starRingEnd ℂ (v i) * v i = (Complex.normSq (v i) : ℂ) := by
            rw [mul_comm, Complex.mul_conj]
          calc starRingEnd ℂ (v i) * (μ * v i)
              = μ * (starRingEnd ℂ (v i) * v i) := by ring
            _ = μ * (Complex.normSq (v i) : ℂ) := by rw [hns]
  have hre : μ.re * ∑ i : Fin n, Complex.normSq (v i) =
      ∑ i : Fin n, J i i * Complex.normSq (v i) := by
    have h1 := congrArg Complex.re hquad
    rw [re_quadForm_of_skew_offdiag A hAskew v] at h1
    have h2 : (μ * ∑ i : Fin n, (Complex.normSq (v i) : ℂ)).re =
        μ.re * ∑ i : Fin n, Complex.normSq (v i) := by
      have hcast : (∑ i : Fin n, (Complex.normSq (v i) : ℂ)) =
          ((∑ i : Fin n, Complex.normSq (v i) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [h2] at h1
    simpa only [hAdiag] using h1.symm
  have hnorm_pos : 0 < ∑ i : Fin n, Complex.normSq (v i) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    refine Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v i)) ?_
    exact ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hrhs_neg : ∑ i : Fin n, J i i * Complex.normSq (v i) < 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), J i i * Complex.normSq (v i) ≤ 0 :=
      fun i _ => mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hdiag i)) (Complex.normSq_nonneg (v i))
    have hlt : J i₀ i₀ * Complex.normSq (v i₀) < 0 :=
      mul_neg_of_neg_of_pos (hdiag i₀) (Complex.normSq_pos.mpr hi₀)
    have hsum_neg : 0 < ∑ i : Fin n, -(J i i * Complex.normSq (v i)) :=
      Finset.sum_pos' (fun i _ => neg_nonneg.mpr (hle i (Finset.mem_univ i)))
        ⟨i₀, Finset.mem_univ i₀, neg_pos.mpr hlt⟩
    rw [Finset.sum_neg_distrib] at hsum_neg
    linarith
  nlinarith

/-! ### Part 2: Differentiability and Partial Derivatives of Positive General Rates -/

/-- On the open orthant `PosOrthant n`, a positive general rate has zero partial derivative
in every non-reactant coordinate `j ∉ S`. -/
theorem IsPositiveGeneralRate.partial_eq_zero_of_not_mem {n : ℕ} {S : Finset (Fin n)}
    {v : Vec n → ℝ} (hv : IsPositiveGeneralRate S v) {x : Vec n} (hx : x ∈ PosOrthant n)
    {j : Fin n} (hj : j ∉ S) :
    fderiv ℝ v x (Pi.single j 1) = 0 := by
  have hdiff : DifferentiableAt ℝ v x :=
    (hv.contDiffOn.differentiableOn (by decide)).differentiableAt ((isOpen_posOrthant n).mem_nhds hx)
  let g : ℝ → Vec n := fun t => x + t • Pi.single j 1
  have hg : HasDerivAt g (Pi.single j 1) 0 := by
    change HasFDerivAt (fun t : ℝ => x + ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j (1 : ℝ)) t)
      (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j (1 : ℝ))) 0
    exact (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.const_add x
  have hgx : g 0 = x := by simp [g]
  have hcomp : HasDerivAt (v ∘ g) (fderiv ℝ v x (Pi.single j 1)) 0 := by
    have hd : HasFDerivAt v (fderiv ℝ v x) (g 0) := hgx.symm ▸ hdiff.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hg
  have hconst : (v ∘ g) =ᶠ[nhds (0 : ℝ)] fun _ => v x := by
    have hmem : g ⁻¹' PosOrthant n ∈ nhds (0 : ℝ) :=
      hg.continuousAt.preimage_mem_nhds ((isOpen_posOrthant n).mem_nhds (by simpa [g] using hx))
    filter_upwards [hmem] with t ht
    apply hv.dependsOnly (g t) ht x hx
    intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [g, Pi.single_eq_of_ne hij]
  have h0 : HasDerivAt (v ∘ g) 0 0 := (hasDerivAt_const (0 : ℝ) (v x)).congr_of_eventuallyEq hconst
  exact hcomp.unique h0

theorem IsPositiveGeneralRate.differentiableAt {n : ℕ} {S : Finset (Fin n)}
    {v : Vec n → ℝ} (hv : IsPositiveGeneralRate S v) {x : Vec n} (hx : x ∈ PosOrthant n) :
    DifferentiableAt ℝ v x :=
  (hv.contDiffOn.differentiableOn (by decide)).differentiableAt ((isOpen_posOrthant n).mem_nhds hx)

/-- Exact entry formula for the Jacobian of `networkODE N v` at any `x ∈ PosOrthant n`. -/
theorem jacobian_networkODE_apply {n : ℕ} (N : ReactionNetwork n)
    (v : N.R → Vec n → ℝ) (hv : IsPositiveGeneralKinetics N v)
    {x : Vec n} (hx : x ∈ PosOrthant n) (i j : Fin n) :
    jacobian (networkODE N v) x i j =
      ∑ r : N.R, fderiv ℝ (v r) x (Pi.single j 1) * N.stoich r i := by
  have hterm : ∀ r : N.R,
      HasFDerivAt (fun y : Vec n => v r y • N.stoich r)
        ((fderiv ℝ (v r) x).smulRight (N.stoich r)) x := fun r =>
    ((hv r).differentiableAt hx).hasFDerivAt.smul_const (N.stoich r)
  have hsum : HasFDerivAt (networkODE N v)
      (∑ r : N.R, (fderiv ℝ (v r) x).smulRight (N.stoich r)) x := by
    simpa [networkODE] using HasFDerivAt.fun_sum (u := Finset.univ) (fun r _ => hterm r)
  rw [jacobian_apply, hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Exact entry formula for the Jacobian of `pathNetwork n` at `x ∈ PosOrthant n`. -/
theorem jacobian_pathNetwork_apply {n : ℕ} (v : PathRxn n → Vec n → ℝ)
    (hv : IsPositiveGeneralKinetics (pathNetwork n) v)
    {x : Vec n} (hx : x ∈ PosOrthant n) (i j : Fin n) :
    jacobian (networkODE (pathNetwork n) v) x i j =
      -(if i = j then fderiv ℝ (v (.outflow i)) x (Pi.single j 1) else 0) +
      (∑ k : Fin (n - 1), if i = pathLo k then fderiv ℝ (v (.catProd k)) x (Pi.single j 1) else 0) -
      (∑ k : Fin (n - 1), if i = pathHi k then fderiv ℝ (v (.mixedSink k)) x (Pi.single j 1) else 0) := by
  rw [jacobian_networkODE_apply (pathNetwork n) v hv hx i j]
  change (∑ r : PathRxn n, fderiv ℝ (v r) x (Pi.single j 1) * (pathNetwork n).stoich r i) = _
  rw [sum_pathRxn]
  have hin : ∀ a : Fin n, fderiv ℝ (v (.inflow a)) x (Pi.single j 1) = 0 := fun a =>
    (hv (.inflow a)).partial_eq_zero_of_not_mem hx (by simp [pathNetwork])
  have h1 : (∑ a : Fin n, fderiv ℝ (v (.inflow a)) x (Pi.single j 1) *
      (pathNetwork n).stoich (.inflow a) i) = 0 := by
    refine Finset.sum_eq_zero fun a _ => by rw [hin a, zero_mul]
  have h2 : (∑ a : Fin n, fderiv ℝ (v (.outflow a)) x (Pi.single j 1) *
      (pathNetwork n).stoich (.outflow a) i) =
      -(if i = j then fderiv ℝ (v (.outflow i)) x (Pi.single j 1) else 0) := by
    have hout : ∀ a : Fin n, a ≠ j → fderiv ℝ (v (.outflow a)) x (Pi.single j 1) = 0 := fun a ha =>
      (hv (.outflow a)).partial_eq_zero_of_not_mem hx (by simp [pathNetwork, ha.symm])
    simp only [pathNetwork, Pi.single_apply, mul_ite, mul_neg, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with h
    · rfl
    · rw [hout i h, neg_zero]
  have h3 : (∑ k : Fin (n - 1), fderiv ℝ (v (.catProd k)) x (Pi.single j 1) *
      (pathNetwork n).stoich (.catProd k) i) =
      ∑ k : Fin (n - 1), if i = pathLo k then fderiv ℝ (v (.catProd k)) x (Pi.single j 1) else 0 := by
    refine Finset.sum_congr rfl fun k _ => by simp [pathNetwork, Pi.single_apply]
  have h4 : (∑ k : Fin (n - 1), fderiv ℝ (v (.mixedSink k)) x (Pi.single j 1) *
      (pathNetwork n).stoich (.mixedSink k) i) =
      -(∑ k : Fin (n - 1), if i = pathHi k then fderiv ℝ (v (.mixedSink k)) x (Pi.single j 1) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pathNetwork, Pi.single_apply]
    split_ifs <;> ring
  rw [h1, h2, h3, h4]
  ring

/-! ### Part 3: Theorem 1(a) for All `n` -/

/-- **Theorem 1(a):** For every species count `n`, every positive general rate vector `v` of
`pathNetwork n`, and every positive concentration `x ∈ PosOrthant n`, the Jacobian of the
induced reaction ODE is Hurwitz. -/
theorem pathNetwork_jacobian_isHurwitz (n : ℕ) (v : PathRxn n → Vec n → ℝ)
    (hv : IsPositiveGeneralKinetics (pathNetwork n) v)
    (x : Vec n) (hx : x ∈ PosOrthant n) :
    IsHurwitz (jacobian (networkODE (pathNetwork n) v) x) := by
  apply tridiag_isHurwitz
  · -- Strictly negative diagonal entries
    intro i
    rw [jacobian_pathNetwork_apply v hv hx i i, ite_eq_left rfl]
    have hout : 0 < fderiv ℝ (v (.outflow i)) x (Pi.single i 1) :=
      (hv (.outflow i)).partialPos x hx i (by simp [pathNetwork])
    have hcat : (∑ k : Fin (n - 1),
        if i = pathLo k then fderiv ℝ (v (.catProd k)) x (Pi.single i 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h
      · apply (hv (.catProd k)).partial_eq_zero_of_not_mem hx
        simp only [pathNetwork, Finset.mem_singleton]
        rw [h]
        exact pathLo_ne_pathHi k
      · rfl
    have hmix : 0 ≤ ∑ k : Fin (n - 1),
        if i = pathHi k then fderiv ℝ (v (.mixedSink k)) x (Pi.single i 1) else 0 := by
      refine Finset.sum_nonneg fun k _ => ?_
      split_ifs with h
      · rw [h]
        exact le_of_lt ((hv (.mixedSink k)).partialPos x hx (pathHi k) (by simp [pathNetwork]))
      · exact le_rfl
    linarith
  · -- Strictly positive superdiagonal entries `J (pathLo k) (pathHi k)`
    intro k
    rw [jacobian_pathNetwork_apply v hv hx (pathLo k) (pathHi k), ite_eq_right (pathLo_ne_pathHi k)]
    have hcat : (∑ m : Fin (n - 1),
        if pathLo k = pathLo m then
          fderiv ℝ (v (.catProd m)) x (Pi.single (pathHi k) 1)
        else 0) = fderiv ℝ (v (.catProd k)) x (Pi.single (pathHi k) 1) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        refine ite_eq_right fun h => hmk (Fin.ext ?_)
        have := congrArg Fin.val h
        simpa [pathLo] using this.symm
      · intro h; exact absurd (Finset.mem_univ k) h
    have hmix : (∑ m : Fin (n - 1),
        if pathLo k = pathHi m then
          fderiv ℝ (v (.mixedSink m)) x (Pi.single (pathHi k) 1)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h
      · apply (hv (.mixedSink m)).partial_eq_zero_of_not_mem hx
        simp only [pathNetwork, Finset.mem_insert, Finset.mem_singleton, not_or]
        have hm : k.1 = m.1 + 1 := by
          have := congrArg Fin.val h
          simpa [pathLo, pathHi] using this
        constructor <;> intro heq <;>
          (have := congrArg Fin.val heq; simp [pathLo, pathHi] at this; omega)
      · rfl
    have hpos : 0 < fderiv ℝ (v (.catProd k)) x (Pi.single (pathHi k) 1) :=
      (hv (.catProd k)).partialPos x hx (pathHi k) (by simp [pathNetwork])
    linarith
  · -- Strictly negative subdiagonal entries `J (pathHi k) (pathLo k)`
    intro k
    rw [jacobian_pathNetwork_apply v hv hx (pathHi k) (pathLo k), ite_eq_right (pathLo_ne_pathHi k).symm]
    have hcat : (∑ m : Fin (n - 1),
        if pathHi k = pathLo m then
          fderiv ℝ (v (.catProd m)) x (Pi.single (pathLo k) 1)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h
      · apply (hv (.catProd m)).partial_eq_zero_of_not_mem hx
        simp only [pathNetwork, Finset.mem_singleton]
        have hm : k.1 + 1 = m.1 := by
          have := congrArg Fin.val h
          simpa [pathLo, pathHi] using this
        intro heq
        have := congrArg Fin.val heq
        simp [pathLo, pathHi] at this
        omega
      · rfl
    have hmix : (∑ m : Fin (n - 1),
        if pathHi k = pathHi m then
          fderiv ℝ (v (.mixedSink m)) x (Pi.single (pathLo k) 1)
        else 0) = fderiv ℝ (v (.mixedSink k)) x (Pi.single (pathLo k) 1) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        refine ite_eq_right fun h => hmk (Fin.ext ?_)
        have := congrArg Fin.val h
        simp [pathHi] at this
        omega
      · intro h; exact absurd (Finset.mem_univ k) h
    have hpos : 0 < fderiv ℝ (v (.mixedSink k)) x (Pi.single (pathLo k) 1) :=
      (hv (.mixedSink k)).partialPos x hx (pathLo k) (by simp [pathNetwork])
    linarith
  · -- Zero off-tridiagonal entries
    intro i j hij h1 h2
    rw [jacobian_pathNetwork_apply v hv hx i j, ite_eq_right hij]
    have hcat : (∑ m : Fin (n - 1),
        if i = pathLo m then fderiv ℝ (v (.catProd m)) x (Pi.single j 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h
      · apply (hv (.catProd m)).partial_eq_zero_of_not_mem hx
        simp only [pathNetwork, Finset.mem_singleton]
        intro heq
        have h1' := congrArg Fin.val h
        have h2' := congrArg Fin.val heq
        simp [pathLo, pathHi] at h1' h2'
        omega
      · rfl
    have hmix : (∑ m : Fin (n - 1),
        if i = pathHi m then fderiv ℝ (v (.mixedSink m)) x (Pi.single j 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h
      · apply (hv (.mixedSink m)).partial_eq_zero_of_not_mem hx
        simp only [pathNetwork, Finset.mem_insert, Finset.mem_singleton, not_or]
        have h1' := congrArg Fin.val h
        simp [pathHi] at h1'
        constructor <;> intro heq <;>
          (have h2' := congrArg Fin.val heq; simp [pathLo, pathHi] at h2';
           have hij' : i.1 ≠ j.1 := fun e => hij (Fin.ext e); omega)
      · rfl
    linarith

end BanajiCRN
