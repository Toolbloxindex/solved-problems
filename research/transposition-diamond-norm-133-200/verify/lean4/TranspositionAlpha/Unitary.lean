module

public import TranspositionAlpha.Reduction
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Unitary Channels, Rank-Two Extremizers, and Maximizer Classification (Section 3 & Remark 4.2)

This file formalizes Section 3 and Remark 4.2 of the paper:
* Exact spectrum of the skew-Toeplitz sign matrix `S_{ij} = sgn(j - i)` and simple top eigenline
  of `-i S` with top eigenvalue `t_d = cot(π/(2d))`.
* Analytic properties of `k_d = cot(π/(2d)) / d`: strict monotonicity for `d ≥ 2`, `k_d < 2/π`,
  and `k_d → 2/π` as `d → ∞`.
* Proposition 3.1 (`prop:two-pure`): two-purification bound
  `‖(|a⟩⟨a| - |Ua⟩⟨Ua|)^Γ‖_1 ≤ 2 t_d ‖a‖^2`, exact values
  `α_unitary(d) = β_rank2(d) = k_d` attained by the Fourier example.
* Remark 4.2 (`rem:fourier-dual`): exact fixed-witness dual certificate `Λ = 0` for the Fourier
  example (`‖W_F^Γ‖_∞ = t_d`).
* Proposition 3.2 (`prop:unitary-class`): exact individual unitary diamond norms
  `‖Θ_d ∘ (id - Ad_U)‖_◇ = 2 λ_max(Σ_sin)` and `‖id - Ad_U‖_◇ = 2 √(1 - ν^2)`, complete
  classification of rank-two extremizers of `β(d)` for `d ≥ 3`, and complete rotated regular
  `d`-gon classification of unitary maximizers `a(id - Ad_U) = k_d` for `d ≥ 3`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Kronecker ComplexOrder BigOperators
open Matrix

namespace TranspositionAlpha

section SkewSignMatrix

lemma one_add_exp_two_mul_I (α : ℝ) :
    (1 : ℂ) + Complex.exp (2 * Complex.I * (α : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) * (2 * (Real.cos α : ℂ)) := by
  have he1 : Complex.exp ((α : ℂ) * Complex.I) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he2 : Complex.exp (-(α : ℂ) * Complex.I) = (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
    rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hsum : Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-(α : ℂ) * Complex.I) =
      2 * (Real.cos α : ℂ) := by rw [he1, he2]; ring
  rw [← hsum, mul_add, ← Complex.exp_add, ← Complex.exp_add]
  have ha1 : Complex.I * (α : ℂ) + (α : ℂ) * Complex.I = 2 * Complex.I * (α : ℂ) := by ring
  have ha2 : Complex.I * (α : ℂ) + -(α : ℂ) * Complex.I = 0 := by ring
  rw [ha1, ha2, Complex.exp_zero, add_comm]

lemma one_sub_exp_two_mul_I (α : ℝ) :
    (1 : ℂ) - Complex.exp (2 * Complex.I * (α : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) * (-2 * Complex.I * (Real.sin α : ℂ)) := by
  have he1 : Complex.exp ((α : ℂ) * Complex.I) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he2 : Complex.exp (-(α : ℂ) * Complex.I) = (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
    rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hdiff : Complex.exp (-(α : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin α : ℂ) := by rw [he1, he2]; ring
  rw [← hdiff, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  have ha1 : Complex.I * (α : ℂ) + -(α : ℂ) * Complex.I = 0 := by ring
  have ha2 : Complex.I * (α : ℂ) + (α : ℂ) * Complex.I = 2 * Complex.I * (α : ℂ) := by ring
  rw [ha1, ha2, Complex.exp_zero]

lemma rank_pureState_sub_pureState_le_two {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α → ℂ) : (pureState a - pureState b).rank ≤ 2 := by
  rw [← Matrix.finrank_range_mulVecLin]
  have hsub : LinearMap.range (pureState a - pureState b).mulVecLin ≤ Submodule.span ℂ ({a, b} : Set (α → ℂ)) := by
    rintro _ ⟨w, rfl⟩
    have heq : (pureState a - pureState b) *ᵥ w = (star a ⬝ᵥ w) • a - (star b ⬝ᵥ w) • b := by
      rw [Matrix.sub_mulVec]
      ext p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pureState, ketBra, mulVec, dotProduct,
        vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
      refine congrArg₂ (· - ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun i _ => by ring
    change (pureState a - pureState b) *ᵥ w ∈ Submodule.span ℂ {a, b}
    rw [heq]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert a _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))))
  refine (Submodule.finrank_mono hsub).trans ?_
  have hcoe : (({a, b} : Finset (α → ℂ)) : Set (α → ℂ)) = {a, b} := by simp
  have hle : Module.finrank ℂ (Submodule.span ℂ ({a, b} : Set (α → ℂ))) ≤
      (({a, b} : Finset (α → ℂ))).card := by
    rw [← hcoe]
    simpa using finrank_span_le_card (R := ℂ) (({a, b} : Finset (α → ℂ)) : Set (α → ℂ))
  have hcard : (({a, b} : Finset (α → ℂ))).card ≤ 2 :=
    (Finset.card_insert_le a {b}).trans (by simp)
  exact hle.trans hcard

/-- The skew-Toeplitz sign matrix `S_{ij} = sgn(j - i)` on `Fin d`. -/
def skewSignMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if i.1 < j.1 then (1 : ℂ) else if j.1 < i.1 then (-1 : ℂ) else 0

@[simp]
lemma skewSignMat_apply (d : ℕ) (i j : Fin d) :
    skewSignMat d i j =
      if i.1 < j.1 then (1 : ℂ) else if j.1 < i.1 then (-1 : ℂ) else 0 := rfl

/-- The Hermitian sign matrix `H_S = -i S` on `Fin d`. -/
def hermSignMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (-Complex.I) • skewSignMat d

lemma hermSignMat_isHermitian (d : ℕ) : (hermSignMat d).IsHermitian := by
  ext i j
  simp only [hermSignMat, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    skewSignMat_apply, star_mul', star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  by_cases h1 : j.1 < i.1
  · have h2 : ¬ i.1 < j.1 := by omega
    simp [h1, h2]
  · by_cases h2 : i.1 < j.1
    · simp [h1, h2]
    · simp [h1, h2]

/-- The `r`-th `d`-th root of `-1`: `ω_r = exp(i (2r + 1) π / d)`. -/
noncomputable def oddRoot (d : ℕ) (r : Fin d) : ℂ :=
  Complex.exp (Complex.I * (((2 * (r.1 : ℝ) + 1) * Real.pi / (d : ℝ) : ℝ) : ℂ))

/-- Normalized eigenvector `e_r(j) = d^{-1/2} ω_r^j` of `-i S`. -/
noncomputable def signEigvec (d : ℕ) (r : Fin d) : Fin d → ℂ :=
  fun j => (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (oddRoot d r) ^ j.1

/-- Eigenvalue `λ_r = cot((2r + 1) π / (2d))` of `-i S`. -/
noncomputable def signEigval (d : ℕ) (r : Fin d) : ℝ :=
  cot (((2 * (r.1 : ℝ) + 1) * Real.pi) / (2 * (d : ℝ)))

lemma oddRoot_pow_d {d : ℕ} (hd : 1 ≤ d) (r : Fin d) : (oddRoot d r) ^ d = -1 := by
  rw [oddRoot, ← Complex.exp_natCast_mul]
  have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mpr hd).ne'
  have harg : (d : ℂ) * (Complex.I * (((2 * (r.1 : ℝ) + 1) * Real.pi / (d : ℝ) : ℝ) : ℂ)) =
      ((2 * r.1 + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    field_simp [hd0]
  rw [harg, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  have hodd : Odd (2 * r.1 + 1) := ⟨r.1, by ring⟩
  exact hodd.neg_one_pow

lemma oddRoot_norm {d : ℕ} (r : Fin d) : ‖oddRoot d r‖ = 1 := by
  rw [oddRoot, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma oddRoot_ne_one {d : ℕ} (hd : 1 ≤ d) (r : Fin d) : oddRoot d r ≠ 1 := by
  intro h
  rw [oddRoot, mul_comm, Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hreal : (2 * (r.1 : ℝ) + 1) * Real.pi / (d : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    have h1 : (((2 * (r.1 : ℝ) + 1) * Real.pi / (d : ℝ) : ℝ) : ℂ) =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      simpa [mul_assoc, mul_comm, mul_left_comm] using hn
    exact_mod_cast h1
  have hdiv : (2 * (r.1 : ℝ) + 1) / (d : ℝ) = 2 * (n : ℝ) := by
    have hpi' : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi'] at hreal ⊢
    linarith
  have hrlt : (r.1 : ℝ) < (d : ℝ) := by exact_mod_cast r.2
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpos : (0 : ℝ) < (2 * (r.1 : ℝ) + 1) / (d : ℝ) := by positivity
  have hlt2 : (2 * (r.1 : ℝ) + 1) / (d : ℝ) < 2 := by
    rw [div_lt_iff₀ hd_pos]
    have : r.1 + 1 ≤ d := r.2
    have : (r.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_lt1 : (n : ℝ) < 1 := by linarith
  have h1 : (0 : ℤ) < n := by exact_mod_cast hn_pos
  have h2 : n < (1 : ℤ) := by exact_mod_cast hn_lt1
  omega

lemma oddRoot_mul_inv_ne_one {d : ℕ} (hd : 1 ≤ d) {r s : Fin d} (hrs : r ≠ s) :
    star (oddRoot d r) * oddRoot d s ≠ 1 := by
  have hstar : star (oddRoot d r) =
      Complex.exp (-Complex.I * (((2 * (r.1 : ℝ) + 1) * Real.pi / (d : ℝ) : ℝ) : ℂ)) := by
    rw [oddRoot, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hstar, oddRoot, ← Complex.exp_add]
  have harg : -Complex.I * (((2 * (r.1 : ℝ) + 1) * Real.pi / (d : ℝ) : ℝ) : ℂ) +
      Complex.I * (((2 * (s.1 : ℝ) + 1) * Real.pi / (d : ℝ) : ℝ) : ℂ) =
      ((((s.1 : ℝ) - (r.1 : ℝ)) * (2 * Real.pi) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hreal : ((s.1 : ℝ) - (r.1 : ℝ)) * (2 * Real.pi) / (d : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    have h1 : ((((s.1 : ℝ) - (r.1 : ℝ)) * (2 * Real.pi) / (d : ℝ) : ℝ) : ℂ) =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      simpa [mul_assoc, mul_comm, mul_left_comm] using hn
    exact_mod_cast h1
  have hpi' : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdiv : ((s.1 : ℝ) - (r.1 : ℝ)) / (d : ℝ) = (n : ℝ) := by
    field_simp [hpi', hd_pos.ne'] at hreal ⊢
    linarith
  have hlt1 : |((s.1 : ℝ) - (r.1 : ℝ)) / (d : ℝ)| < 1 := by
    rw [abs_div, abs_of_pos hd_pos, div_lt_one hd_pos, abs_lt]
    have hs : (s.1 : ℝ) < (d : ℝ) := by exact_mod_cast s.2
    have hr : (r.1 : ℝ) < (d : ℝ) := by exact_mod_cast r.2
    constructor <;> linarith
  have hn_lt1 : |(n : ℝ)| < 1 := hdiv ▸ hlt1
  have hn0 : n = 0 := by
    rw [abs_lt] at hn_lt1
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hn_lt1.1
    have h2 : n < (1 : ℤ) := by exact_mod_cast hn_lt1.2
    omega
  rw [hn0, Int.cast_zero, div_eq_zero_iff] at hdiv
  rcases hdiv with hsr | hd0
  · have : (s.1 : ℝ) = (r.1 : ℝ) := sub_eq_zero.mp hsr
    have : s.1 = r.1 := by exact_mod_cast this
    exact hrs (Fin.ext this.symm)
  · linarith

lemma signEigvec_orthonormal {d : ℕ} (hd : 1 ≤ d) (r s : Fin d) :
    star (signEigvec d r) ⬝ᵥ signEigvec d s = if r = s then 1 else 0 := by
  simp only [dotProduct, Pi.star_apply, signEigvec, star_mul', star_pow, Complex.star_def,
    Complex.conj_ofReal]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) =
      (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le]
  have hsum : ∑ x : Fin d,
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (oddRoot d r)) ^ x.1 *
        ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (oddRoot d s) ^ x.1) =
      (((d : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : Fin d, (star (oddRoot d r) * oddRoot d s) ^ x.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, ← hsqrt, Complex.star_def]; ring
  rw [hsum]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    have h1 : star (oddRoot d r) * oddRoot d r = 1 := by
      rw [Complex.star_def, Complex.conj_mul', oddRoot_norm, Complex.ofReal_one, one_pow]
    simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have : ((d : ℝ)⁻¹ : ℝ) * (d : ℝ) = 1 := inv_mul_cancel₀ hd_pos.ne'
    exact_mod_cast this
  · simp only [hrs, ↓reduceIte]
    set z : ℂ := star (oddRoot d r) * oddRoot d s
    have hne : z ≠ 1 := oddRoot_mul_inv_ne_one hd hrs
    have hzd : z ^ d = 1 := by
      rw [mul_pow, ← star_pow, oddRoot_pow_d hd r, oddRoot_pow_d hd s]
      simp
    have hgeom : (1 - z) * ∑ x : Fin d, z ^ x.1 = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k), mul_comm, geom_sum_mul_neg, hzd, sub_self]
    have hsum0 : ∑ x : Fin d, z ^ x.1 = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne.symm)
    rw [hsum0, mul_zero]

lemma hermSignMat_mulVec_signEigvec {d : ℕ} (hd : 1 ≤ d) (r : Fin d) :
    hermSignMat d *ᵥ signEigvec d r = (signEigval d r : ℂ) • signEigvec d r := by
  set ω : ℂ := oddRoot d r
  set φ : ℝ := ((2 * (r.1 : ℝ) + 1) * Real.pi) / (2 * (d : ℝ))
  have hω_eq : ω = Complex.exp (2 * Complex.I * (φ : ℂ)) := by
    simp only [ω, oddRoot, φ]
    congr 1; push_cast; ring
  have hωd : ω ^ d = -1 := oddRoot_pow_d hd r
  have hω_ne1 : ω ≠ 1 := oddRoot_ne_one hd r
  have hsin_pos : 0 < Real.sin φ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hr : (r.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast r.2
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [show φ = ((2 * (r.1 : ℝ) + 1) / (2 * (d : ℝ))) * Real.pi by simp only [φ]; ring]
      have hfrac : (2 * (r.1 : ℝ) + 1) / (2 * (d : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith [Real.pi_pos]
  -- Algebraic identity: (-I) * (1 + ω) = cot(φ) * (1 - ω)
  have hcot_id : (-Complex.I) * (1 + ω) = (cot φ : ℂ) * (1 - ω) := by
    rw [hω_eq, one_add_exp_two_mul_I φ, one_sub_exp_two_mul_I φ]
    have hsc : (Real.sin φ : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
    have hcot_c : (cot φ : ℂ) = (Real.cos φ : ℂ) / (Real.sin φ : ℂ) := by
      rw [cot, Complex.ofReal_div]
    rw [hcot_c]
    have hmul : (Real.cos φ : ℂ) / (Real.sin φ : ℂ) *
        (Complex.exp (Complex.I * (φ : ℂ)) * (-2 * Complex.I * (Real.sin φ : ℂ))) =
        Complex.exp (Complex.I * (φ : ℂ)) * (-2 * Complex.I * (Real.cos φ : ℂ)) := by
      field_simp [hsc]
    rw [hmul]; ring
  rw [hermSignMat, Matrix.smul_mulVec]
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, skewSignMat_apply, signEigvec]
  -- Cancel the 1/√d factor, then multiply by (1 - ω) ≠ 0
  have h1 : ∑ l : Fin d,
      (if j.1 < l.1 then (1 : ℂ) else if l.1 < j.1 then -1 else 0) *
        ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * ω ^ l.1) =
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ l : Fin d, (if j.1 < l.1 then (1 : ℂ) else if l.1 < j.1 then -1 else 0) * ω ^ l.1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  rw [h1]
  -- Prove `(1 - ω) * (∑ l, sgn(l - j) ω^l) = ω^j * (1 + ω)`
  have hgeom : (1 - ω) *
      (∑ l : Fin d, (if j.1 < l.1 then (1 : ℂ) else if l.1 < j.1 then -1 else 0) * ω ^ l.1) =
      ω ^ j.1 * (1 + ω) := by
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (if j.1 < k then (1 : ℂ) else if k < j.1 then -1 else 0) * ω ^ k)]
    have hsplit : ∑ k ∈ Finset.range d,
        (if j.1 < k then (1 : ℂ) else if k < j.1 then -1 else 0) * ω ^ k =
        (∑ k ∈ Finset.Ico (j.1 + 1) d, ω ^ k) - ∑ k ∈ Finset.range j.1, ω ^ k := by
      have hj_le : j.1 + 1 ≤ d := j.2
      have h1' : Finset.range d = Finset.range j.1 ∪ ({j.1} ∪ Finset.Ico (j.1 + 1) d) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      have hdisj1 : Disjoint (Finset.range j.1) ({j.1} ∪ Finset.Ico (j.1 + 1) d) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
        omega
      have hdisj2 : Disjoint ({j.1} : Finset ℕ) (Finset.Ico (j.1 + 1) d) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
        omega
      rw [h1', Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
      have hmid : (if j.1 < j.1 then (1 : ℂ) else if j.1 < j.1 then -1 else 0) * ω ^ j.1 = 0 := by
        simp
      have hlo : ∑ k ∈ Finset.range j.1,
          (if j.1 < k then (1 : ℂ) else if k < j.1 then -1 else 0) * ω ^ k =
          -∑ k ∈ Finset.range j.1, ω ^ k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < j.1 := Finset.mem_range.mp hk
        have hnot : ¬ j.1 < k := by omega
        simp [hlt, hnot]
      have hhi : ∑ k ∈ Finset.Ico (j.1 + 1) d,
          (if j.1 < k then (1 : ℂ) else if k < j.1 then -1 else 0) * ω ^ k =
          ∑ k ∈ Finset.Ico (j.1 + 1) d, ω ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hgt : j.1 < k := by have := (Finset.mem_Ico.mp hk).1; omega
        simp [hgt]
      rw [hmid, hlo, hhi]; ring
    rw [hsplit, mul_sub]
    have hlow : (1 - ω) * ∑ k ∈ Finset.range j.1, ω ^ k = 1 - ω ^ j.1 := by
      rw [mul_comm, geom_sum_mul_neg]
    have hhigh : (1 - ω) * ∑ k ∈ Finset.Ico (j.1 + 1) d, ω ^ k = ω ^ (j.1 + 1) - ω ^ d := by
      have hIco : ∑ k ∈ Finset.Ico (j.1 + 1) d, ω ^ k =
          (∑ k ∈ Finset.range d, ω ^ k) - ∑ k ∈ Finset.range (j.1 + 1), ω ^ k := by
        have hu : Finset.range (j.1 + 1) ∪ Finset.Ico (j.1 + 1) d = Finset.range d := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) j.2]
        have hd' : Disjoint (Finset.range (j.1 + 1)) (Finset.Ico (j.1 + 1) d) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
        rw [← hu, Finset.sum_union hd']; ring
      rw [hIco, mul_sub, mul_comm (1 - ω), geom_sum_mul_neg, mul_comm (1 - ω), geom_sum_mul_neg]
      ring
    rw [hlow, hhigh, hωd, pow_succ]
    ring
  have h1m : (1 - ω) ≠ 0 := sub_ne_zero.mpr hω_ne1.symm
  apply mul_left_cancel₀ h1m
  calc (1 - ω) * (-Complex.I * ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ l : Fin d, (if j.1 < l.1 then (1 : ℂ) else if l.1 < j.1 then -1 else 0) * ω ^ l.1))
      = (-Complex.I) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
          ((1 - ω) * ∑ l : Fin d,
            (if j.1 < l.1 then (1 : ℂ) else if l.1 < j.1 then -1 else 0) * ω ^ l.1) := by ring
    _ = (-Complex.I) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (ω ^ j.1 * (1 + ω)) := by rw [hgeom]
    _ = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * ω ^ j.1 * ((-Complex.I) * (1 + ω)) := by ring
    _ = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * ω ^ j.1 * ((cot φ : ℂ) * (1 - ω)) := by rw [hcot_id]
    _ = (1 - ω) * ((signEigval d r : ℂ) * ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * ω ^ j.1)) := by
          simp only [signEigval, φ]; ring

/-- `cot` is strictly decreasing on `(0, π)`. -/
lemma cot_strictAntiOn : StrictAntiOn cot (Set.Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  simp only [cot]
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  rw [div_lt_div_iff₀ hsy hsx]
  have hsub : 0 < Real.sin (y - x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1, hy.2])
  rw [Real.sin_sub] at hsub
  linarith

lemma signEigval_zero {d : ℕ} (hd : 1 ≤ d) : signEigval d ⟨0, hd⟩ = tVal d := by
  simp only [signEigval, tVal, Nat.cast_zero, mul_zero, zero_add, one_mul]

lemma signEigval_strictAnti {d : ℕ} (hd : 1 ≤ d) : StrictAnti (signEigval d) := by
  intro r s hrs
  apply cot_strictAntiOn
  · constructor
    · positivity
    · have : (r.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast r.2
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  · constructor
    · positivity
    · have : (s.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast s.2
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hlt : (r.1 : ℝ) < (s.1 : ℝ) := by exact_mod_cast hrs
    gcongr

lemma signEigval_lt_tVal {d : ℕ} (hd : 1 ≤ d) {r : Fin d} (hr : r ≠ ⟨0, hd⟩) :
    signEigval d r < tVal d := by
  rw [← signEigval_zero hd]
  have hlt : (⟨0, hd⟩ : Fin d) < r := Nat.pos_of_ne_zero (fun h0 => hr (Fin.ext h0))
  exact signEigval_strictAnti hd hlt

lemma abs_signEigval_le_tVal {d : ℕ} (hd : 1 ≤ d) (r : Fin d) :
    |signEigval d r| ≤ tVal d := by
  rw [abs_le]
  constructor
  · have hlast : r ≤ ⟨d - 1, by omega⟩ := by
      change r.1 ≤ d - 1; omega
    have hge : signEigval d ⟨d - 1, by omega⟩ ≤ signEigval d r := by
      rcases eq_or_lt_of_le hlast with rfl | hlt
      · exact le_rfl
      · exact (signEigval_strictAnti hd hlt).le
    have hval : signEigval d ⟨d - 1, by omega⟩ = -tVal d := by
      simp only [signEigval, tVal, cot]
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
      rw [hd1]
      have harg : (2 * ((d : ℝ) - 1) + 1) * Real.pi / (2 * (d : ℝ)) =
          Real.pi - Real.pi / (2 * (d : ℝ)) := by
        have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
        field_simp [hd0]; ring
      rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
    linarith
  · by_cases hr : r = ⟨0, hd⟩
    · rw [hr, signEigval_zero hd]
    · exact (signEigval_lt_tVal hd hr).le

/-- Unitary eigenvector matrix of `hermSignMat d`. -/
noncomputable def signEigMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j r => signEigvec d r j

lemma signEigMat_mem_unitaryGroup {d : ℕ} (hd : 1 ≤ d) :
    signEigMat d ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext r s
  have h := signEigvec_orthonormal hd r s
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, signEigMat, dotProduct, Matrix.one_apply]
    using h

lemma hermSignMat_spectral {d : ℕ} (hd : 1 ≤ d) :
    hermSignMat d =
      signEigMat d * diagonal (fun r => (signEigval d r : ℂ)) * (signEigMat d)ᴴ := by
  have hU := signEigMat_mem_unitaryGroup hd
  have hmul : hermSignMat d * signEigMat d =
      signEigMat d * diagonal (fun r => (signEigval d r : ℂ)) := by
    ext j r
    have h := congrFun (hermSignMat_mulVec_signEigvec hd r) j
    simp only [Matrix.mul_apply, signEigMat, Matrix.of_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa [mulVec, dotProduct, mul_comm] using h
  calc hermSignMat d = hermSignMat d * (signEigMat d * (signEigMat d)ᴴ) := by
          rw [unitary_mul_conjTranspose_self hU, Matrix.mul_one]
    _ = (hermSignMat d * signEigMat d) * (signEigMat d)ᴴ := by rw [Matrix.mul_assoc]
    _ = signEigMat d * diagonal (fun r => (signEigval d r : ℂ)) * (signEigMat d)ᴴ := by rw [hmul]

/-- Operator norm of `-i S` equals `t_d = cot(π/(2d))` for all `d ≥ 1`. -/
theorem opNorm_hermSignMat {d : ℕ} (hd : 1 ≤ d) : opNorm (hermSignMat d) = tVal d := by
  have ht_nn : 0 ≤ tVal d := by
    rw [tVal, cot]
    have hpi : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
    have hpi2 : Real.pi / (2 * (d : ℝ)) ≤ Real.pi / 2 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Real.pi_pos]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hpi2⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨hpi.le, by linarith⟩)
  refine le_antisymm ?_ ?_
  · rw [opNorm_le_iff_of_isHermitian (hermSignMat_isHermitian d) ht_nn]
    rw [hermSignMat_spectral hd]
    have hdiag_le : diagonal (fun r : Fin d => (signEigval d r : ℂ)) ≤
        (tVal d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · have hval : star v ⬝ᵥ (((tVal d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
            diagonal (fun r : Fin d => (signEigval d r : ℂ))) *ᵥ v) =
            ∑ r : Fin d, (((tVal d - signEigval d r) * ‖v r‖ ^ 2 : ℝ) : ℂ) := by
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_diagonal, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.star_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hnm : star (v r) * v r = (‖v r‖ : ℂ) ^ 2 := by
            rw [Complex.star_def, Complex.conj_mul']
          push_cast; linear_combination ((tVal d : ℂ) - (signEigval d r : ℂ)) * hnm
        rw [hval, ← Complex.ofReal_sum]
        exact_mod_cast (Finset.sum_nonneg fun r _ =>
          mul_nonneg (sub_nonneg.mpr (le_of_abs_le (abs_signEigval_le_tVal hd r))) (sq_nonneg _) :
          (0 : ℝ) ≤ _)
    have hdiag_ge : -((tVal d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ≤
        diagonal (fun r : Fin d => (signEigval d r : ℂ)) := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · have hval : star v ⬝ᵥ ((diagonal (fun r : Fin d => (signEigval d r : ℂ)) -
            -((tVal d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) *ᵥ v) =
            ∑ r : Fin d, (((signEigval d r + tVal d) * ‖v r‖ ^ 2 : ℝ) : ℂ) := by
          simp only [sub_neg_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_diagonal, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.star_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hnm : star (v r) * v r = (‖v r‖ : ℂ) ^ 2 := by
            rw [Complex.star_def, Complex.conj_mul']
          push_cast; linear_combination ((signEigval d r : ℂ) + (tVal d : ℂ)) * hnm
        rw [hval, ← Complex.ofReal_sum]
        exact_mod_cast (Finset.sum_nonneg fun r _ =>
          mul_nonneg (by linarith [(abs_le.mp (abs_signEigval_le_tVal hd r)).1]) (sq_nonneg _) :
          (0 : ℝ) ≤ _)
    have hU := signEigMat_mem_unitaryGroup hd
    constructor
    · have h1 := posSemidef_conj_le_conj hdiag_ge (signEigMat d)ᴴ
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        unitary_mul_conjTranspose_self hU] using h1
    · have h1 := posSemidef_conj_le_conj hdiag_le (signEigMat d)ᴴ
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, unitary_mul_conjTranspose_self hU] using h1
  · let e0 := signEigvec d ⟨0, hd⟩
    have he0_norm : vecNorm e0 = 1 := by
      have hsq : vecNorm e0 ^ 2 = 1 := by
        rw [← star_dotProduct_self_re, signEigvec_orthonormal hd]
        simp
      exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hmul : vecNorm (hermSignMat d *ᵥ e0) = tVal d := by
      rw [hermSignMat_mulVec_signEigvec hd, signEigval_zero hd, vecNorm_smul, he0_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ht_nn]
    have hle := vecNorm_mulVec_le (hermSignMat d) e0
    rw [hmul, he0_norm, mul_one] at hle
    exact hle

/-- Rayleigh quotient bound for `-i S` together with the exact simple-top-eigenline equality
condition (valid for every `d ≥ 1`). -/
theorem hermSignMat_rayleigh_le {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℂ) :
    (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re ≤ tVal d * vecNorm v ^ 2 := by
  let U := signEigMat d
  have hU := signEigMat_mem_unitaryGroup hd
  let w : Fin d → ℂ := Uᴴ *ᵥ v
  have hnorm : ∑ r : Fin d, ‖w r‖ ^ 2 = vecNorm v ^ 2 := by
    rw [← vecNorm_sq, ← star_dotProduct_self_re, ← star_dotProduct_self_re]
    have h1 : star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) = star v ⬝ᵥ v := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.conjTranspose_conjTranspose,
        unitary_mul_conjTranspose_self hU, Matrix.vecMul_one]
    rw [h1]
  have hquad : (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re = ∑ r : Fin d, signEigval d r * ‖w r‖ ^ 2 := by
    rw [hermSignMat_spectral hd]
    have h1 : star v ⬝ᵥ ((U * diagonal (fun r => (signEigval d r : ℂ)) * Uᴴ) *ᵥ v) =
        star w ⬝ᵥ (diagonal (fun r => (signEigval d r : ℂ)) *ᵥ w) := by
      simp only [w, star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_mulVec,
        vecMul_vecMul, Matrix.mul_assoc]
    rw [h1]
    have h2 : star w ⬝ᵥ (diagonal (fun r => (signEigval d r : ℂ)) *ᵥ w) =
        ∑ r : Fin d, ((signEigval d r * ‖w r‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hnm : star (w r) * w r = (‖w r‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul']
      push_cast; linear_combination (signEigval d r : ℂ) * hnm
    rw [h2, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hquad, ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_right (le_of_abs_le (abs_signEigval_le_tVal hd r)) (sq_nonneg _)

/-- Equality in the Rayleigh quotient of `-i S` forces `v` to lie on the simple top eigenline
`ℂ • e_{ω_0}` for every `d ≥ 1`. -/
theorem hermSignMat_rayleigh_eq_iff {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℂ) :
    (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re = tVal d * vecNorm v ^ 2 ↔
      ∃ α : ℂ, v = α • signEigvec d ⟨0, hd⟩ := by
  let U := signEigMat d
  have hU := signEigMat_mem_unitaryGroup hd
  let w : Fin d → ℂ := Uᴴ *ᵥ v
  have hnorm : ∑ r : Fin d, ‖w r‖ ^ 2 = vecNorm v ^ 2 := by
    rw [← vecNorm_sq, ← star_dotProduct_self_re, ← star_dotProduct_self_re]
    have h1 : star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) = star v ⬝ᵥ v := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.conjTranspose_conjTranspose,
        unitary_mul_conjTranspose_self hU, Matrix.vecMul_one]
    rw [h1]
  have hquad : (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re = ∑ r : Fin d, signEigval d r * ‖w r‖ ^ 2 := by
    rw [hermSignMat_spectral hd]
    have h1 : star v ⬝ᵥ ((U * diagonal (fun r => (signEigval d r : ℂ)) * Uᴴ) *ᵥ v) =
        star w ⬝ᵥ (diagonal (fun r => (signEigval d r : ℂ)) *ᵥ w) := by
      simp only [w, star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_mulVec,
        vecMul_vecMul, Matrix.mul_assoc]
    rw [h1]
    have h2 : star w ⬝ᵥ (diagonal (fun r => (signEigval d r : ℂ)) *ᵥ w) =
        ∑ r : Fin d, ((signEigval d r * ‖w r‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hnm : star (w r) * w r = (‖w r‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul']
      push_cast; linear_combination (signEigval d r : ℂ) * hnm
    rw [h2, ← Complex.ofReal_sum, Complex.ofReal_re]
  constructor
  · intro heq
    have hdiff : ∑ r : Fin d, (tVal d - signEigval d r) * ‖w r‖ ^ 2 = 0 := by
      rw [hquad, ← hnorm, Finset.mul_sum] at heq
      calc ∑ r : Fin d, (tVal d - signEigval d r) * ‖w r‖ ^ 2
          = (∑ r : Fin d, tVal d * ‖w r‖ ^ 2) - ∑ r : Fin d, signEigval d r * ‖w r‖ ^ 2 := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by linarith
    have hw_zero : ∀ r : Fin d, r ≠ ⟨0, hd⟩ → w r = 0 := by
      intro r hr
      have hterm0 : (tVal d - signEigval d r) * ‖w r‖ ^ 2 = 0 := by
        have hnn : ∀ s ∈ (Finset.univ : Finset (Fin d)),
            0 ≤ (tVal d - signEigval d s) * ‖w s‖ ^ 2 := fun s _ =>
          mul_nonneg (sub_nonneg.mpr (le_of_abs_le (abs_signEigval_le_tVal hd s))) (sq_nonneg _)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff r (Finset.mem_univ r)
      have hpos : 0 < tVal d - signEigval d r := sub_pos.mpr (signEigval_lt_tVal hd hr)
      have hsq0 : ‖w r‖ ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left hpos.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    refine ⟨w ⟨0, hd⟩, ?_⟩
    have hv_eq : v = U *ᵥ w := by
      simp only [w, Matrix.mulVec_mulVec]
      rw [show U * Uᴴ = 1 from unitary_mul_conjTranspose_self hU, Matrix.one_mulVec]
    rw [hv_eq]
    ext j
    simp only [mulVec, dotProduct, U, signEigMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · ring
    · intro r _ hr; rw [hw_zero r hr, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨α, rfl⟩
    rw [Matrix.mulVec_smul, hermSignMat_mulVec_signEigvec hd, signEigval_zero hd, smul_smul,
      dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      signEigvec_orthonormal hd]
    simp only [↓reduceIte, mul_one, vecNorm_smul]
    have he0_norm : vecNorm (signEigvec d ⟨0, hd⟩) = 1 := by
      have hsq : vecNorm (signEigvec d ⟨0, hd⟩) ^ 2 = 1 := by
        rw [← star_dotProduct_self_re, signEigvec_orthonormal hd]; simp
      exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
    rw [he0_norm, mul_one]
    have hnm : star α * α = (‖α‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']
    have h1 : α * (tVal d : ℂ) * star α = (((tVal d * ‖α‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast; linear_combination (tVal d : ℂ) * hnm
    rw [h1, Complex.ofReal_re]

end SkewSignMatrix

section KValAnalysis

lemma tVal_pos {d : ℕ} (hd : 2 ≤ d) : 0 < tVal d := by
  rw [tVal, cot]
  have hpos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
  have hlt : Real.pi / (2 * (d : ℝ)) < Real.pi / 2 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Real.pi_pos]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩)
    (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith))

lemma kVal_pos {d : ℕ} (hd : 2 ≤ d) : 0 < kVal d :=
  div_pos (tVal_pos hd) (by positivity)

/-- For every `d ≥ 1`, `k_d < 2 / π`. -/
theorem kVal_lt_two_div_pi {d : ℕ} (hd : 1 ≤ d) : kVal d < 2 / Real.pi := by
  by_cases hd1 : d = 1
  · subst hd1
    have hk1 : kVal 1 = 0 := by
      simp [kVal, tVal, cot, Real.cos_pi_div_two]
    rw [hk1]
    exact div_pos zero_lt_two Real.pi_pos
  · have hd2 : 2 ≤ d := by omega
    set x : ℝ := Real.pi / (2 * (d : ℝ))
    have hx_pos : 0 < x := by positivity
    have hx_lt : x < Real.pi / 2 := by
      have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      rw [show x = Real.pi / (2 * (d : ℝ)) from rfl, div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Real.pi_pos]
    have htan : x < Real.tan x := Real.lt_tan hx_pos hx_lt
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt⟩
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith)
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
    have hcot : cot x < x⁻¹ := by
      rw [cot, div_lt_iff₀ hsin]
      have : x⁻¹ * Real.sin x > Real.cos x := by
        rw [gt_iff_lt, lt_inv_mul_iff₀ hx_pos]; linarith
      linarith
    have hk_eq : kVal d = cot x / (d : ℝ) := rfl
    have h2pi : x⁻¹ / (d : ℝ) = 2 / Real.pi := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      simp only [x]
      field_simp [hd_pos.ne', Real.pi_ne_zero]
    rw [hk_eq, ← h2pi]
    exact div_lt_div_of_pos_right hcot (by positivity)

/-- The function `x ↦ x * cot x` is strictly decreasing on `(0, π/2)`. -/
lemma strictAntiOn_mul_cot : StrictAntiOn (fun x => x * cot x) (Set.Ioo 0 (Real.pi / 2)) := by
  have hdiff : ∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt (fun t => t * cot t) ((Real.sin (2 * x) / 2 - x) / Real.sin x ^ 2) x := by
    intro x hx
    have hsin : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
    have h1 : HasDerivAt (fun t => t * Real.cos t / Real.sin t)
        (((1 * Real.cos x + x * -Real.sin x) * Real.sin x - (x * Real.cos x) * Real.cos x) /
          Real.sin x ^ 2) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).div (Real.hasDerivAt_sin x) hsin
    have heq_fun : (fun t => t * cot t) = (fun t => t * Real.cos t / Real.sin t) := by
      ext t; simp [cot, mul_div_assoc]
    rw [heq_fun]
    convert h1 using 1
    have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    have h2x : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
    congr 1
    linear_combination (1 / 2) * h2x + x * hsc
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2))
  · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hdiff x hx).deriv]
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hsin)
    have hlt := Real.sin_lt (show 0 < 2 * x by linarith [hx.1])
    linarith

/-- `k_d` is strictly increasing for `d ≥ 2`. -/
theorem kVal_strictMono : StrictMonoOn kVal {d : ℕ | 2 ≤ d} := by
  intro m hm n hn hmn
  change 2 ≤ m at hm
  change 2 ≤ n at hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn_r : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  set xm : ℝ := Real.pi / (2 * (m : ℝ))
  set xn : ℝ := Real.pi / (2 * (n : ℝ))
  have hxm_mem : xm ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨by positivity, ?_⟩
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [show xm = Real.pi / (2 * (m : ℝ)) from rfl, div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Real.pi_pos]
  have hxn_mem : xn ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨by positivity, ?_⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [show xn = Real.pi / (2 * (n : ℝ)) from rfl, div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Real.pi_pos]
  have hx_lt : xn < xm := by
    simp only [xn, xm]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hanti := strictAntiOn_mul_cot hxn_mem hxm_mem hx_lt
  have hkm : kVal m = (2 / Real.pi) * (xm * cot xm) := by
    simp only [kVal, tVal, xm]; field_simp [Real.pi_ne_zero, hm_pos.ne']
  have hkn : kVal n = (2 / Real.pi) * (xn * cot xn) := by
    simp only [kVal, tVal, xn]; field_simp [Real.pi_ne_zero, hn_pos.ne']
  rw [hkm, hkn]
  exact mul_lt_mul_of_pos_left hanti (div_pos zero_lt_two Real.pi_pos)

/-- For every `d ≥ 3`, `1 / 2 < k_d`. -/
lemma half_lt_kVal {d : ℕ} (hd : 3 ≤ d) : 1 / 2 < kVal d := by
  have h2 : kVal 2 = 1 / 2 := qubit_constants_eq_half.1
  rw [← h2]
  exact kVal_strictMono (by simp : (2 : ℕ) ∈ {d : ℕ | 2 ≤ d})
    (by simp only [Set.mem_ofPred_eq]; omega : d ∈ {d : ℕ | 2 ≤ d}) (by omega)

/-- Asymptotic limit `k_d → 2 / π` as `d → ∞`. -/
theorem tendsto_kVal : Filter.Tendsto kVal Filter.atTop (nhds (2 / Real.pi)) := by
  have hx0 : Filter.Tendsto (fun d : ℕ => Real.pi / (2 * (d : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun d : ℕ => (2 : ℝ) * (d : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h1
  have hsin_div : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using h
  have hcos : Filter.Tendsto Real.cos (nhds 0) (nhds 1) := by
    simpa [Real.cos_zero] using Real.continuous_cos.tendsto 0
  have hx_nhdsWithin :
      Filter.Tendsto (fun d : ℕ => Real.pi / (2 * (d : ℝ))) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hx0, Filter.eventually_atTop.mpr ⟨1, fun d hd => ?_⟩⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    exact Set.mem_compl_singleton_iff.mpr (div_pos Real.pi_pos (by positivity)).ne'
  have hsin_comp : Filter.Tendsto (fun d : ℕ =>
      Real.sin (Real.pi / (2 * (d : ℝ))) / (Real.pi / (2 * (d : ℝ)))) Filter.atTop (nhds 1) :=
    hsin_div.comp hx_nhdsWithin
  have hcos_comp : Filter.Tendsto (fun d : ℕ =>
      Real.cos (Real.pi / (2 * (d : ℝ)))) Filter.atTop (nhds 1) :=
    hcos.comp hx0
  have hprod : Filter.Tendsto (fun d : ℕ =>
      (2 / Real.pi) * (Real.cos (Real.pi / (2 * (d : ℝ))) /
        (Real.sin (Real.pi / (2 * (d : ℝ))) / (Real.pi / (2 * (d : ℝ))))))
      Filter.atTop (nhds (2 / Real.pi)) := by
    simpa using (tendsto_const_nhds (x := 2 / Real.pi)).mul (hcos_comp.div hsin_comp one_ne_zero)
  refine hprod.congr' (Filter.eventually_atTop.mpr ⟨1, fun d hd => ?_⟩)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  simp only [kVal, tVal, cot]
  field_simp [hd_pos.ne', Real.pi_ne_zero]

lemma sSup_kVal_eq_two_div_pi : sSup {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = kVal d} = 2 / Real.pi := by
  let S : Set ℝ := {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = kVal d}
  have hne : S.Nonempty := ⟨kVal 2, 2, le_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨2 / Real.pi, ?_⟩
    rintro r ⟨d, hd, rfl⟩
    exact (kVal_lt_two_div_pi (by omega)).le
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro r ⟨d, hd, rfl⟩
    exact (kVal_lt_two_div_pi (by omega)).le
  · refine le_of_tendsto_of_tendsto' tendsto_kVal tendsto_const_nhds ?_
    intro d
    by_cases hd : 2 ≤ d
    · exact le_csSup hbdd ⟨d, hd, rfl⟩
    · have hle : kVal d ≤ kVal 2 := by
        rw [qubit_constants_eq_half.1]
        interval_cases d
        · simp [kVal, tVal, cot]
        · simp [kVal, tVal, cot, Real.cos_pi_div_two]
      exact hle.trans (le_csSup hbdd ⟨2, le_rfl, rfl⟩)

end KValAnalysis

section UnitaryDiagonalization

/-- Every unitary matrix `U : Matrix (Fin d) (Fin d) ℂ` is unitarily diagonalizable with
unit-modulus eigenvalues `‖μ j‖ = 1`. -/
theorem unitary_diagonalization : ∀ {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ},
    U ∈ Matrix.unitaryGroup (Fin d) ℂ →
    ∃ (V : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℂ),
      V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      (∀ j, ‖μ j‖ = 1) ∧
      U = V * diagonal μ * Vᴴ
  | 0, U, _ => by
      refine ⟨1, Fin.elim0, one_mem _, fun j => j.elim0, ?_⟩
      ext i j; exact i.elim0
  | n + 1, U, hU => by
      -- Obtain an eigenvalue μ₀ and unit eigenvector v₀ of U
      have : Nontrivial (Fin (n + 1) → ℂ) := ⟨⟨fun _ => 0, fun _ => 1, fun h => by
        have := congrFun h 0; norm_num at this⟩⟩
      obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin U)
      obtain ⟨v, hv_eig, hv_ne⟩ := hμ₀.exists_hasEigenvector
      have hUv : U *ᵥ v = μ₀ • v := Module.End.mem_eigenspace_iff.mp hv_eig
      have hv_pos : 0 < vecNorm v :=
        lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm (mt vecNorm_eq_zero.mp hv_ne))
      let v₀ : Fin (n + 1) → ℂ := ((vecNorm v)⁻¹ : ℂ) • v
      have hv₀_norm : vecNorm v₀ = 1 := by
        rw [vecNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
          inv_mul_cancel₀ hv_pos.ne']
      have hUv₀ : U *ᵥ v₀ = μ₀ • v₀ := by
        change U *ᵥ (((vecNorm v)⁻¹ : ℂ) • v) = μ₀ • (((vecNorm v)⁻¹ : ℂ) • v)
        rw [Matrix.mulVec_smul, hUv, smul_comm]
      have hμ₀_norm : ‖μ₀‖ = 1 := by
        have h1 : vecNorm (U *ᵥ v₀) = vecNorm v₀ := by
          have hsq : vecNorm (U *ᵥ v₀) ^ 2 = vecNorm v₀ ^ 2 := by
            rw [← star_dotProduct_self_re, ← star_dotProduct_self_re, star_mulVec,
              dotProduct_mulVec, vecMul_vecMul, unitary_conjTranspose_mul_self hU,
              Matrix.vecMul_one]
          exact (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq
        rw [hUv₀, vecNorm_smul, hv₀_norm, mul_one] at h1
        exact h1
      -- Extend v₀ to a unitary W whose column 0 is v₀ via equal Gram matrices
      let e₀ : Fin (n + 1) → ℂ := fun i => if i = 0 then 1 else 0
      let X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => if j = 0 then e₀ i else 0
      let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => if j = 0 then v₀ i else 0
      have hGram : Xᴴ * X = Yᴴ * Y := by
        ext j k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X, Y, Matrix.of_apply]
        by_cases hj : j = 0
        · by_cases hk : k = 0
          · subst hj; subst hk
            simp only [↓reduceIte]
            have hX1 : ∑ i : Fin (n + 1), star (e₀ i) * e₀ i = 1 := by
              have hterm : ∀ i : Fin (n + 1), star (e₀ i) * e₀ i = if i = 0 then 1 else 0 := by
                intro i; by_cases hi : i = 0 <;> simp [e₀, hi]
              simp_rw [hterm]; simp
            have hY1 : ∑ i : Fin (n + 1), star (v₀ i) * v₀ i = 1 := by
              have h1 : ∑ i : Fin (n + 1), star (v₀ i) * v₀ i =
                  ((vecNorm v₀ ^ 2 : ℝ) : ℂ) := by
                rw [vecNorm_sq, Complex.ofReal_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
              rw [h1, hv₀_norm]; norm_num
            rw [hX1, hY1]
          · simp [hj, hk]
        · simp [hj]
      obtain ⟨W, hW, hWX⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq hGram
      have hW_col0 : W *ᵥ e₀ = v₀ := by
        ext i
        have h := congrFun (congrFun hWX i) 0
        simp only [Matrix.mul_apply, X, Y, Matrix.of_apply, ↓reduceIte, mulVec, dotProduct] at h ⊢
        exact h
      -- Conjugate U by W: U₁ := Wᴴ * U * W is block diagonal diag(μ₀, U')
      let U₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Wᴴ * U * W
      have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        calc U₁ᴴ * U₁
            = Wᴴ * Uᴴ * (W * Wᴴ) * U * W := by
                simp only [U₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  Matrix.mul_assoc]
          _ = Wᴴ * (Uᴴ * U) * W := by
                rw [unitary_mul_conjTranspose_self hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by
                rw [unitary_conjTranspose_mul_self hU, Matrix.mul_one,
                  unitary_conjTranspose_mul_self hW]
      have hU₁_col0 : ∀ i : Fin (n + 1), U₁ i 0 = if i = 0 then μ₀ else 0 := by
        have hvec : U₁ *ᵥ e₀ = μ₀ • e₀ := by
          calc U₁ *ᵥ e₀ = Wᴴ *ᵥ (U *ᵥ (W *ᵥ e₀)) := by
                  simp only [U₁, ← Matrix.mulVec_mulVec]
            _ = Wᴴ *ᵥ (μ₀ • v₀) := by rw [hW_col0, hUv₀]
            _ = μ₀ • (Wᴴ *ᵥ (W *ᵥ e₀)) := by rw [Matrix.mulVec_smul, hW_col0]
            _ = μ₀ • e₀ := by
                  rw [Matrix.mulVec_mulVec, unitary_conjTranspose_mul_self hW, Matrix.one_mulVec]
        intro i
        have hi := congrFun hvec i
        have hlhs : (U₁ *ᵥ e₀) i = U₁ i 0 := by
          simp only [mulVec, dotProduct, e₀, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        rw [hlhs] at hi
        simpa [e₀] using hi
      have hU₁_row0 : ∀ j : Fin (n + 1), j ≠ 0 → U₁ 0 j = 0 := by
        have hrow_sum : ∑ j : Fin (n + 1), ‖U₁ 0 j‖ ^ 2 = 1 := by
          have h00 := congrFun (congrFun (unitary_mul_conjTranspose_self hU₁) 0) 0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h00
          have hre := congrArg Complex.re h00
          rw [Complex.re_sum, Complex.one_re] at hre
          rw [← hre]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), ‖U₁ 0 j‖ ^ 2 = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))), hU₁_col0 0] at hrow_sum
          simp only [↓reduceIte, hμ₀_norm, one_pow] at hrow_sum
          linarith
        intro j hj
        have hterm0 : ‖U₁ 0 j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hrest j
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      let U' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => U₁ i.succ j.succ
      have hU' : U' ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        ext i j
        have hij := congrFun (congrFun (unitary_conjTranspose_mul_self hU₁) i.succ) j.succ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Fin.sum_univ_succ, U', Matrix.of_apply, Fin.succ_inj] at hij ⊢
        rw [hU₁_row0 i.succ (Fin.succ_ne_zero i), hU₁_row0 j.succ (Fin.succ_ne_zero j)] at hij
        simpa using hij
      obtain ⟨V', μ', hV', hμ'_norm, hU'_eq⟩ := unitary_diagonalization hU'
      let Vblock : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : ℂ) (fun j' => V' i' j') j) i
      have hVblock : Vblock ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Vblock, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
        · simp [Vblock, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
            (Fin.succ_ne_zero j').symm]
        · simp [Vblock, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
            Fin.succ_ne_zero i']
        · have hij := congrFun (congrFun (unitary_conjTranspose_mul_self hV') i') j'
          simpa [Vblock, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
            Matrix.one_apply] using hij
      let μ : Fin (n + 1) → ℂ := Fin.cons μ₀ μ'
      have hμ_norm : ∀ j, ‖μ j‖ = 1 := Fin.cases hμ₀_norm hμ'_norm
      have hU₁_eq : U₁ = Vblock * diagonal μ * Vblockᴴ := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · rw [hU₁_col0 0]
          simp [Vblock, μ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Fin.sum_univ_succ]
        · rw [hU₁_row0 j'.succ (Fin.succ_ne_zero j')]
          simp [Vblock, μ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Fin.sum_univ_succ]
        · rw [hU₁_col0 i'.succ]
          simp [Fin.succ_ne_zero i', Vblock, μ, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.diagonal_apply, Fin.sum_univ_succ]
        · have hij := congrFun (congrFun hU'_eq i') j'
          have h1 : U' i' j' = U₁ i'.succ j'.succ := rfl
          rw [h1] at hij
          rw [hij]
          simp [Vblock, μ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Fin.sum_univ_succ]
      let V := W * Vblock
      have hV : V ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
        calc Vblockᴴ * Wᴴ * (W * Vblock)
            = Vblockᴴ * (Wᴴ * W) * Vblock := by simp only [Matrix.mul_assoc]
          _ = 1 := by
                rw [unitary_conjTranspose_mul_self hW, Matrix.mul_one,
                  unitary_conjTranspose_mul_self hVblock]
      refine ⟨V, μ, hV, hμ_norm, ?_⟩
      calc U = W * U₁ * Wᴴ := by
              simp only [U₁, Matrix.mul_assoc]
              rw [unitary_mul_conjTranspose_self hW, Matrix.mul_one, ← Matrix.mul_assoc,
                unitary_mul_conjTranspose_self hW, Matrix.one_mul]
        _ = W * (Vblock * diagonal μ * Vblockᴴ) * Wᴴ := by rw [hU₁_eq]
        _ = V * diagonal μ * Vᴴ := by
              simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Sorted unitary diagonalization with half-angles `0 ≤ θ_0 ≤ ... ≤ θ_{d-1} < π` and
eigenvalues `exp(2 i θ_j)`. -/
theorem unitary_diagonalization_sorted {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ (V : Matrix (Fin d) (Fin d) ℂ) (θ : Fin d → ℝ),
      V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      Monotone θ ∧
      (∀ j, 0 ≤ θ j ∧ θ j < Real.pi) ∧
      U = V * diagonal (fun j => Complex.exp (2 * Complex.I * (θ j : ℂ))) * Vᴴ := by
  obtain ⟨V₀, μ, hV₀, hμ, hUeq⟩ := unitary_diagonalization hU
  let θ₀ : Fin d → ℝ := fun j =>
    if 0 ≤ Complex.arg (μ j) then Complex.arg (μ j) / 2
    else (Complex.arg (μ j) + 2 * Real.pi) / 2
  have hθ₀_mem : ∀ j, 0 ≤ θ₀ j ∧ θ₀ j < Real.pi := by
    intro j
    have hmem := Complex.arg_mem_Ioc (μ j)
    simp only [Set.mem_Ioc] at hmem
    by_cases h0 : 0 ≤ Complex.arg (μ j)
    · simp only [θ₀, h0, ↓reduceIte]
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    · simp only [θ₀, h0, ↓reduceIte]
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hθ₀_exp : ∀ j, Complex.exp (2 * Complex.I * (θ₀ j : ℂ)) = μ j := by
    intro j
    have hnm := Complex.norm_mul_exp_arg_mul_I (μ j)
    rw [hμ j, Complex.ofReal_one, one_mul] at hnm
    by_cases h0 : 0 ≤ Complex.arg (μ j)
    · simp only [θ₀, h0, ↓reduceIte]
      have harg : 2 * Complex.I * ((Complex.arg (μ j) / 2 : ℝ) : ℂ) =
          (Complex.arg (μ j) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, hnm]
    · simp only [θ₀, h0, ↓reduceIte]
      have harg : 2 * Complex.I * (((Complex.arg (μ j) + 2 * Real.pi) / 2 : ℝ) : ℂ) =
          (Complex.arg (μ j) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hnm]
  let σ : Equiv.Perm (Fin d) := Tuple.sort θ₀
  let θ : Fin d → ℝ := θ₀ ∘ σ
  let V : Matrix (Fin d) (Fin d) ℂ := V₀.submatrix id σ
  have hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    have hab := congrFun (congrFun (unitary_conjTranspose_mul_self hV₀) (σ a)) (σ b)
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, σ.injective.eq_iff] using hab
  have hUeq' : U = V * diagonal (fun j => Complex.exp (2 * Complex.I * (θ j : ℂ))) * Vᴴ := by
    rw [hUeq]
    ext i k
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, V,
      Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, θ, Function.comp_apply, hθ₀_exp]
    exact (Equiv.sum_comp σ fun j => V₀ i j * μ j * star (V₀ k j)).symm
  exact ⟨V, θ, hV, Tuple.monotone_sort θ₀, fun j => hθ₀_mem (σ j), hUeq'⟩

end UnitaryDiagonalization

section TwoPurificationAndFourier

/-- Norm of `1 - exp(2 i α)` equals `2 |sin α|`. -/
lemma norm_one_sub_exp_two_mul_I (α : ℝ) :
    ‖(1 : ℂ) - Complex.exp (2 * Complex.I * (α : ℂ))‖ = 2 * |Real.sin α| := by
  rw [one_sub_exp_two_mul_I α, norm_mul, mul_comm Complex.I (α : ℂ),
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Block `(i, j)` of `(pureState a - pureState ((D ⊗ₖ 1) *ᵥ a))^Γ` for a diagonal unitary
`D = diag(exp(2 i θ_j))` has trace norm `2 |sin(θ_j - θ_i)| * ‖a_i‖ * ‖a_j‖`. -/
lemma diag_partialTranspose_block_eq {d : ℕ} (θ : Fin d → ℝ) (a : Fin d × Fin d → ℂ) (i j : Fin d) :
    getBlock i j (partialTranspose (pureState a -
      pureState ((diagonal (fun k => Complex.exp (2 * Complex.I * (θ k : ℂ))) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a))) =
      ((1 : ℂ) - Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ))) •
        ketBra (fun p => a (j, p)) (fun q => a (i, q)) := by
  ext p q
  simp only [getBlock_apply, partialTranspose_apply, Matrix.sub_apply, pureState, ketBra,
    vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul]
  have hmul : ∀ r s, ((diagonal (fun k => Complex.exp (2 * Complex.I * (θ k : ℂ))) ⊗ₖ
      (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) (r, s) =
      Complex.exp (2 * Complex.I * (θ r : ℂ)) * a (r, s) := by
    intro r s
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    have h1 : ∀ x : Fin d, ∑ y : Fin d,
        (if r = x then Complex.exp (2 * Complex.I * (θ r : ℂ)) else 0) *
          (if s = y then (1 : ℂ) else 0) * a (x, y) =
        if x = r then Complex.exp (2 * Complex.I * (θ r : ℂ)) * a (r, s) else 0 := by
      intro x; by_cases hx : x = r
      · subst hx; simp [mul_ite, ite_mul]
      · have hne : r ≠ x := Ne.symm hx; simp [hx, hne]
    simp_rw [h1]; simp
  rw [hmul j p, hmul i q, star_mul']
  have hstar : star (Complex.exp (2 * Complex.I * (θ i : ℂ))) =
      Complex.exp (-(2 * Complex.I * (θ i : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hstar]
  have hexp : Complex.exp (2 * Complex.I * (θ j : ℂ)) * Complex.exp (-(2 * Complex.I * (θ i : ℂ))) =
      Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc a (j, p) * star (a (i, q)) -
        Complex.exp (2 * Complex.I * (θ j : ℂ)) * a (j, p) *
          (Complex.exp (-(2 * Complex.I * (θ i : ℂ))) * star (a (i, q)))
      = (1 - Complex.exp (2 * Complex.I * (θ j : ℂ)) *
          Complex.exp (-(2 * Complex.I * (θ i : ℂ)))) * (a (j, p) * star (a (i, q))) := by ring
    _ = (1 - Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ))) *
          (a (j, p) * star (a (i, q))) := by rw [hexp]

lemma diag_partialTranspose_block_traceNorm {d : ℕ} (θ : Fin d → ℝ) (a : Fin d × Fin d → ℂ)
    (i j : Fin d) :
    traceNorm (getBlock i j (partialTranspose (pureState a -
      pureState ((diagonal (fun k => Complex.exp (2 * Complex.I * (θ k : ℂ))) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)))) =
      2 * |Real.sin (θ j - θ i)| * vecNorm (fun p => a (i, p)) * vecNorm (fun p => a (j, p)) := by
  rw [diag_partialTranspose_block_eq, traceNorm_smul, norm_one_sub_exp_two_mul_I,
    ketBra, traceNorm_vecMulVec]
  have hstar_vn : vecNorm (star fun q => a (i, q)) = vecNorm (fun p => a (i, p)) := by
    have hsq : vecNorm (star fun q => a (i, q)) ^ 2 = vecNorm (fun p => a (i, p)) ^ 2 := by
      simp [vecNorm_sq]
    exact (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq
  rw [hstar_vn]
  ring

/-- For sorted half-angles `0 ≤ θ_0 ≤ ... ≤ θ_{d-1} < π` and nonnegative weights `x_j ≥ 0`,
`2 ∑_{i,j} x_i x_j |sin(θ_j - θ_i)| = 2 Re ⟨v, (-i S) v⟩` where `v_j = x_j exp(i θ_j)`. -/
lemma sum_abs_sin_eq_hermSignMat_rayleigh {d : ℕ} {θ : Fin d → ℝ}
    (hmono : Monotone θ) (hθ : ∀ j, 0 ≤ θ j ∧ θ j < Real.pi)
    (x : Fin d → ℝ) :
    let v : Fin d → ℂ := fun j => (x j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))
    2 * ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| =
      2 * (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re := by
  intro v
  congr 1
  have h1 : star v ⬝ᵥ (hermSignMat d *ᵥ v) =
      ∑ i : Fin d, ∑ j : Fin d,
        (-Complex.I) * skewSignMat d i j * (star (v i) * v j) := by
    simp only [dotProduct, mulVec, hermSignMat, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hstar : star (v i) = (x i : ℂ) * Complex.exp (-(Complex.I * (θ i : ℂ))) := by
    simp only [v, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, neg_mul]
  have hprod : star (v i) * v j =
      ((x i * x j : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
    rw [hstar]
    have hexp : Complex.exp (-(Complex.I * (θ i : ℂ))) * Complex.exp (Complex.I * (θ j : ℂ)) =
        Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (x i : ℂ) * Complex.exp (-(Complex.I * (θ i : ℂ))) *
          ((x j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)))
        = ((x i : ℂ) * (x j : ℂ)) *
            (Complex.exp (-(Complex.I * (θ i : ℂ))) * Complex.exp (Complex.I * (θ j : ℂ))) := by ring
      _ = ((x i * x j : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
            rw [Complex.ofReal_mul, hexp]
  rw [hprod]
  have hre : ((-Complex.I) * (((x i * x j : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)))).re =
      x i * x j * Real.sin (θ j - θ i) := by
    rw [mul_comm Complex.I ((θ j - θ i : ℝ) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  by_cases hij : i.1 < j.1
  · have hle : θ i ≤ θ j := hmono (Fin.le_def.mpr hij.le)
    have hlt : θ j - θ i < Real.pi := by linarith [(hθ i).1, (hθ j).2]
    have hsin_nn : 0 ≤ Real.sin (θ j - θ i) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, hlt.le⟩
    simp only [skewSignMat_apply, hij, ↓reduceIte, mul_one, abs_of_nonneg hsin_nn]
    exact hre.symm
  · by_cases hji : j.1 < i.1
    · have hle : θ j ≤ θ i := hmono (Fin.le_def.mpr hji.le)
      have hlt : θ i - θ j < Real.pi := by linarith [(hθ j).1, (hθ i).2]
      have hsin_nn : 0 ≤ Real.sin (θ i - θ j) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith, hlt.le⟩
      have hsin_np : Real.sin (θ j - θ i) ≤ 0 := by
        have : Real.sin (θ j - θ i) = -Real.sin (θ i - θ j) := by
          rw [← Real.sin_neg, neg_sub]
        linarith
      have habs : |Real.sin (θ j - θ i)| = -Real.sin (θ j - θ i) := abs_of_nonpos hsin_np
      simp only [skewSignMat_apply, hij, hji, ↓reduceIte, habs]
      have hneg_eq : (-Complex.I * -1 *
          (((x i * x j : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)))) =
          -((-Complex.I) * (((x i * x j : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)))) := by ring
      rw [hneg_eq, Complex.neg_re, hre]
      ring
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      simp [skewSignMat_apply]

/-- **Proposition 3.1 (Eq. 3.1)**: Two-purification partial-transpose bound
`‖(|a⟩⟨a| - |Ua⟩⟨Ua|)^Γ‖_1 ≤ 2 t_d ‖a‖^2` for every unitary `U` and every `a ∈ ℂ^d ⊗ ℂ^d`. -/
theorem traceNorm_partialTranspose_pureState_sub_unitary {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (a : Fin d × Fin d → ℂ) :
    traceNorm (partialTranspose (pureState a -
      pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a))) ≤
      2 * tVal d * vecNorm a ^ 2 := by
  obtain ⟨V, θ, hV, hmono, hθ, hUeq⟩ := unitary_diagonalization_sorted hU
  let D : Matrix (Fin d) (Fin d) ℂ :=
    diagonal (fun j => Complex.exp (2 * Complex.I * (θ j : ℂ)))
  let a' : Fin d × Fin d → ℂ := (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a
  have hnorm_a' : vecNorm a' = vecNorm a := by
    have hVKr : (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        unitary_mul_conjTranspose_self hV, Matrix.one_mul, Matrix.one_kronecker_one]
    have hsq : vecNorm a' ^ 2 = vecNorm a ^ 2 := by
      rw [← star_dotProduct_self_re, ← star_dotProduct_self_re, star_mulVec, dotProduct_mulVec,
        vecMul_vecMul, unitary_conjTranspose_mul_self hVKr, Matrix.vecMul_one]
    exact (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq
  have hconj : pureState a' - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a') =
      (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
        (pureState a - pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)) *
        (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
    have hvec : (D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a' =
        (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) := by
      simp only [a', Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hDV : D * Vᴴ = Vᴴ * U := by
        rw [hUeq]
        calc D * Vᴴ = (Vᴴ * V) * D * Vᴴ := by
                rw [unitary_conjTranspose_mul_self hV, Matrix.one_mul]
          _ = Vᴴ * (V * D * Vᴴ) := by simp only [Matrix.mul_assoc]
      rw [hDV]
    calc pureState a' - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a')
        = (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * pureState a *
            (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ -
          (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
            pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) *
            (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
            rw [hvec, ← pureState_mulVec_conj, ← pureState_mulVec_conj]
      _ = (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
            (pureState a - pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)) *
            (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
  have htn_eq : traceNorm (partialTranspose (pureState a -
      pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a))) =
      traceNorm (partialTranspose (pureState a' -
        pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a'))) := by
    rw [hconj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      traceNorm_partialTranspose_local_unitary_left (unitary_conjTranspose_mem hV)]
  rw [htn_eq, ← hnorm_a']
  let x : Fin d → ℝ := fun j => vecNorm (fun p => a' (j, p))
  let v : Fin d → ℂ := fun j => (x j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))
  have hv_norm : vecNorm v ^ 2 = vecNorm a' ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v, x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (vecNorm_nonneg _),
      mul_comm Complex.I (θ j : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, vecNorm_sq]
  calc traceNorm (partialTranspose (pureState a' -
          pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a')))
      ≤ ∑ i : Fin d, ∑ j : Fin d,
          traceNorm (getBlock i j (partialTranspose (pureState a' -
            pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a')))) :=
        traceNorm_le_sum_blocks _
    _ = 2 * ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [diag_partialTranspose_block_traceNorm]; simp only [x]; ring
    _ = 2 * (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re :=
          sum_abs_sin_eq_hermSignMat_rayleigh hmono hθ x
    _ ≤ 2 * (tVal d * vecNorm v ^ 2) :=
          mul_le_mul_of_nonneg_left (hermSignMat_rayleigh_le hd v) zero_le_two
    _ = 2 * tVal d * vecNorm a' ^ 2 := by rw [hv_norm]; ring

/-- Helper: any Hermitian matrix `X` with `Tr_1 X = 0` and `X.rank ≤ 2` satisfies
`‖X^Γ‖_1 ≤ d k_d ‖X‖_1`. -/
lemma traceNorm_partialTranspose_rankTwo_le {d : ℕ} (hd : 1 ≤ d)
    {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hX : X.IsHermitian) (htr1 : partialTrace₁ X = 0) (hrk : X.rank ≤ 2) :
    traceNorm (partialTranspose X) ≤ (d : ℝ) * kVal d * traceNorm X := by
  by_cases hX0 : X = 0
  · simp [hX0, partialTranspose_zero, traceNorm_zero]
  -- Nonzero Hermitian matrix of trace 0 and rank ≤ 2 has exactly 1 positive and 1 negative eigenvalue
  have htr0 : ∑ idx, hX.eigenvalues idx = 0 := by
    have h := congrArg Complex.re hX.trace_eq_sum_eigenvalues
    have htrX : X.trace = 0 := by rw [← trace_partialTrace₁, htr1, Matrix.trace_zero]
    rw [htrX, Complex.zero_re, Complex.re_sum] at h
    simpa using h.symm
  have hsupp_card : (Finset.univ.filter (fun idx => hX.eigenvalues idx ≠ 0)).card ≤ 2 := by
    have hrk_eq : X.rank = (Finset.univ.filter (fun idx => hX.eigenvalues idx ≠ 0)).card := by
      let Ue : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := hX.eigenvectorUnitary
      have hspec : X = Ue * diagonal (fun idx => (hX.eigenvalues idx : ℂ)) * Ueᴴ := by
        simpa [Ue, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hX.spectral_theorem
      have hU : Ue ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := hX.eigenvectorUnitary.2
      have h1 : X.rank = (diagonal (fun idx => (hX.eigenvalues idx : ℂ))).rank := by
        conv_lhs => rw [hspec]
        have hdetU : IsUnit Ue.det := isUnit_iff_exists_inv.mpr ⟨Ueᴴ.det, by
          rw [← Matrix.det_mul, unitary_mul_conjTranspose_self hU, Matrix.det_one]⟩
        have hdetUh : IsUnit Ueᴴ.det := isUnit_iff_exists_inv.mpr ⟨Ue.det, by
          rw [← Matrix.det_mul, unitary_conjTranspose_mul_self hU, Matrix.det_one]⟩
        rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetUh,
          Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU]
      rw [h1, Matrix.rank_diagonal, Fintype.card_subtype]
      congr 1; ext idx; simp
    omega
  -- Must have at least one positive and one negative eigenvalue
  have hex_pos : ∃ i, 0 < hX.eigenvalues i := by
    by_contra hall; push Not at hall
    have h0 : ∀ i, hX.eigenvalues i = 0 := by
      intro i
      by_contra hne
      have hlt : hX.eigenvalues i < 0 := lt_of_le_of_ne (hall i) hne
      have hsum : ∑ j, hX.eigenvalues j < 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        linarith [Finset.sum_nonpos (s := Finset.univ.erase i) fun j _ => hall j]
      linarith
    exact hX0 (hX.eigenvalues_eq_zero_iff.mp (funext h0))
  have hex_neg : ∃ j, hX.eigenvalues j < 0 := by
    by_contra hall; push Not at hall
    have h0 : ∀ i, hX.eigenvalues i = 0 := by
      intro i
      by_contra hne
      have hgt : 0 < hX.eigenvalues i := lt_of_le_of_ne (hall i) (Ne.symm hne)
      have hsum : 0 < ∑ j, hX.eigenvalues j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        linarith [Finset.sum_nonneg (s := Finset.univ.erase i) fun j _ => hall j]
      linarith
    exact hX0 (hX.eigenvalues_eq_zero_iff.mp (funext h0))
  obtain ⟨i₀, hi₀⟩ := hex_pos
  obtain ⟨j₀, hj₀⟩ := hex_neg
  have hij : i₀ ≠ j₀ := fun h => by subst h; linarith
  have hsupp_eq : Finset.univ.filter (fun idx => hX.eigenvalues idx ≠ 0) = {i₀, j₀} := by
    have hsub : ({i₀, j₀} : Finset _) ⊆ Finset.univ.filter (fun idx => hX.eigenvalues idx ≠ 0) := by
      intro idx hidx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hidx with rfl | rfl <;> linarith
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij]; exact hsupp_card)).symm
  have hother : ∀ idx, idx ≠ i₀ → idx ≠ j₀ → hX.eigenvalues idx = 0 := by
    intro idx h1 h2
    by_contra hne
    have hmem : idx ∈ Finset.univ.filter (fun k => hX.eigenvalues k ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hne⟩
    rw [hsupp_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    tauto
  have hlam_eq : hX.eigenvalues j₀ = -hX.eigenvalues i₀ := by
    have hsum : ∑ idx, hX.eigenvalues idx = hX.eigenvalues i₀ + hX.eigenvalues j₀ := by
      rw [← Finset.sum_subset (Finset.subset_univ {i₀, j₀})]
      · rw [Finset.sum_pair hij]
      · intro idx _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hother idx hnot.1 hnot.2
    linarith
  set lam : ℝ := hX.eigenvalues i₀
  let p : Fin d × Fin d → ℂ := hX.eigenvectorBasis i₀
  let q : Fin d × Fin d → ℂ := hX.eigenvectorBasis j₀
  have hp_norm : vecNorm p = 1 := hX.eigenvectorBasis.orthonormal.1 i₀
  have hX_eq : X = (lam : ℂ) • (pureState p - pureState q) := by
    conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, pureState, ketBra, vecMulVec_apply, Pi.star_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    rw [← Finset.sum_subset (Finset.subset_univ {i₀, j₀})]
    · rw [Finset.sum_pair hij]
      change (p a) * (lam : ℂ) * star (p b) + (q a) * ((hX.eigenvalues j₀ : ℝ) : ℂ) * star (q b) = _
      rw [hlam_eq, Complex.ofReal_neg]; ring
    · intro idx _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : hX.eigenvalues idx = 0 := hother idx hnot.1 hnot.2
      change (hX.eigenvectorBasis idx).ofLp a * ((hX.eigenvalues idx : ℝ) : ℂ) *
        star ((hX.eigenvectorBasis idx).ofLp b) = 0
      rw [h0, Complex.ofReal_zero, mul_zero, zero_mul]
  have htn_X : traceNorm X = 2 * lam := by
    rw [traceNorm_of_isHermitian hX]
    rw [← Finset.sum_subset (Finset.subset_univ {i₀, j₀})]
    · rw [Finset.sum_pair hij, hlam_eq, abs_neg, abs_of_pos hi₀]; ring
    · intro idx _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hother idx hnot.1 hnot.2, abs_zero]
  -- Marginal equality Tr_1 |p⟩⟨p| = Tr_1 |q⟩⟨q| implies q = (U ⊗ I) p for some unitary U
  have hmarg : partialTrace₁ (pureState p) = partialTrace₁ (pureState q) := by
    rw [hX_eq, partialTrace₁_smul, partialTrace₁_sub] at htr1
    have hlam_ne : (lam : ℂ) ≠ 0 := by exact_mod_cast hi₀.ne'
    have hsub0 : partialTrace₁ (pureState p) - partialTrace₁ (pureState q) = 0 := by
      have h1 := congrArg (fun M => (lam : ℂ)⁻¹ • M) htr1
      rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul, smul_zero] at h1
      exact h1
    exact sub_eq_zero.mp hsub0
  have hGram : (matOfVec p)ᴴ * matOfVec p = (matOfVec q)ᴴ * matOfVec q := by
    have hp := partialTrace₁_pureState_vecOfMat (matOfVec p)
    have hq := partialTrace₁_pureState_vecOfMat (matOfVec q)
    change partialTrace₁ (pureState p) = ((matOfVec p)ᴴ * matOfVec p)ᵀ at hp
    change partialTrace₁ (pureState q) = ((matOfVec q)ᴴ * matOfVec q)ᵀ at hq
    rw [hp, hq] at hmarg
    have h := congrArg Matrix.transpose hmarg
    simpa [Matrix.transpose_transpose] using h
  obtain ⟨U, hU, hUp⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq hGram
  have hUq : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ p = q := by
    change (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ vecOfMat (matOfVec p) = vecOfMat (matOfVec q)
    rw [kronecker_mulVec_vecOfMat, Matrix.transpose_one, Matrix.mul_one, hUp]
  rw [htn_X, hX_eq, partialTranspose_smul, traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg hi₀.le, ← hUq]
  have hbound := traceNorm_partialTranspose_pureState_sub_unitary hd hU p
  rw [hp_norm, one_pow, mul_one] at hbound
  have hdk : (d : ℝ) * kVal d = tVal d := by
    rw [kVal]; exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne'
  rw [hdk]
  nlinarith

/-- Every non-identity unitary channel satisfies `a(id - Ad_U) ≤ k_d`. -/
theorem transpositionRatio_unitary_le_kVal {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hne : adUnitary U ≠ LinearMap.id) :
    transpositionRatio (LinearMap.id - adUnitary U) ≤ kVal d := by
  let Φ := LinearMap.id - adUnitary U
  have hΦ_hpta := id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hU)
  have hΦ_ne : Φ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdn_pos : 0 < diamondNorm Φ := diamondNorm_pos_of_ne_zero hd hΦ_hpta.1 hΦ_ne
  rw [transpositionRatio, div_le_iff₀ (mul_pos hd_pos hdn_pos)]
  have hHP' := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d) hΦ_hpta.1
  obtain ⟨ψ, hψ, hmax⟩ := exists_pureState_diamondNorm hd hHP'
  rw [← hmax, ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap]
  set X := ampliate Φ d (pureState ψ)
  have hX_eq : X = pureState ψ - pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) := by
    have h1 : X = pureState ψ - ampliate (adUnitary U) d (pureState ψ) := by
      ext ⟨i, j⟩ ⟨k, l⟩; rfl
    rw [h1, ampliate_adUnitary,
      show (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
      pureState_mulVec_conj]
  have hX_h : X.IsHermitian := by
    rw [hX_eq]
    exact (pureState_posSemidef _).isHermitian.sub (pureState_posSemidef _).isHermitian
  have hX_tr1 : partialTrace₁ X = 0 := partialTrace₁_ampliate_of_isTraceAnnihilating hΦ_hpta.2 _
  have hX_rk : X.rank ≤ 2 := by
    rw [hX_eq]
    exact rank_pureState_sub_pureState_le_two _ _
  have hbound := traceNorm_partialTranspose_rankTwo_le hd hX_h hX_tr1 hX_rk
  have htn_le : traceNorm X ≤ diamondNorm Φ := by
    have h := traceNorm_ampliate_le_diamondNorm hd hd hΦ_hpta.1 (pureState ψ)
    rwa [traceNorm_pureState, hψ, one_pow, mul_one] at h
  have hk_nn : 0 ≤ kVal d := by
    by_cases hd1 : d = 1
    · subst hd1; simp [kVal, tVal, cot, Real.cos_pi_div_two]
    · exact (kVal_pos (by omega)).le
  calc traceNorm (partialTranspose X)
      ≤ (d : ℝ) * kVal d * traceNorm X := hbound
    _ ≤ (d : ℝ) * kVal d * diamondNorm Φ :=
        mul_le_mul_of_nonneg_left htn_le (mul_nonneg hd_pos.le hk_nn)
    _ = kVal d * ((d : ℝ) * diamondNorm Φ) := by ring

/-- The clock / Fourier unitary `U_F = diag(exp(2 π i j / d))` on `ℂ^d`. -/
noncomputable def fourierUnitary (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  diagonal (fun j : Fin d => Complex.exp (2 * Complex.I * (((j.1 : ℝ) * Real.pi / (d : ℝ) : ℝ) : ℂ)))

lemma fourierUnitary_mem_unitaryGroup (d : ℕ) :
    fourierUnitary d ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  simp only [fourierUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Complex.star_def, Complex.conj_mul']
    have hnm : ‖Complex.exp (2 * Complex.I * (((i.1 : ℝ) * Real.pi / (d : ℝ) : ℝ) : ℂ))‖ = 1 := by
      have harg : 2 * Complex.I * (((i.1 : ℝ) * Real.pi / (d : ℝ) : ℝ) : ℂ) =
          (((2 * (i.1 : ℝ) * Real.pi / (d : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hnm]; norm_num
  · simp [hij, Ne.symm hij]

lemma fourierUnitary_ne_id {d : ℕ} (hd : 2 ≤ d) : adUnitary (fourierUnitary d) ≠ LinearMap.id := by
  intro heq
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let E01 : Matrix (Fin d) (Fin d) ℂ := Matrix.single i0 i1 (1 : ℂ)
  have h := congrFun (congrFun (congrArg (fun f => f E01) heq) i0) i1
  have hEval : (adUnitary (fourierUnitary d) E01) i0 i1 =
      star (Complex.exp (2 * Complex.I * ((Real.pi / (d : ℝ) : ℝ) : ℂ))) := by
    rw [adUnitary_apply, Matrix.mul_apply]
    have hmul : ∀ x : Fin d,
        (fourierUnitary d * E01) i0 x * (fourierUnitary d)ᴴ x i1 =
        if x = i1 then star (Complex.exp (2 * Complex.I * ((Real.pi / (d : ℝ) : ℝ) : ℂ))) else 0 := by
      intro x
      by_cases hx : x = i1
      · subst hx
        simp [fourierUnitary, E01, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply,
          Matrix.conjTranspose_apply, i0, i1]
      · simp [fourierUnitary, Matrix.conjTranspose_apply, hx, Ne.symm hx]
    rw [Finset.sum_congr rfl fun x _ => hmul x, Finset.sum_ite_eq']
    simp
  rw [hEval] at h
  have hrhs : (LinearMap.id (R := ℂ) E01) i0 i1 = 1 := by simp [E01]
  rw [hrhs] at h
  have hstar : star (Complex.exp (2 * Complex.I * ((Real.pi / (d : ℝ) : ℝ) : ℂ))) =
      Complex.exp (((-(2 * Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  rw [hstar, Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hreal : -(2 * Real.pi / (d : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
    have h1 : (((-(2 * Real.pi / (d : ℝ)) : ℝ) : ℂ)) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc, mul_comm, mul_left_comm] using hn
    exact_mod_cast h1
  have hdiv : -((d : ℝ)⁻¹) = (n : ℝ) := by
    field_simp [Real.pi_ne_zero] at hreal ⊢
    linarith
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_lt : (n : ℝ) < 0 := by rw [← hdiv]; linarith [inv_pos.mpr (show (0 : ℝ) < (d : ℝ) by linarith)]
  have hn_gt : -1 < (n : ℝ) := by
    rw [← hdiv]; have : (d : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hd2; linarith
  have h1 : (-1 : ℤ) < n := by exact_mod_cast hn_gt
  have h2 : n < (0 : ℤ) := by exact_mod_cast hn_lt
  omega

/-- Trace norm of a swap-weighted matrix `M ((i, j), (k, l)) = if k = j ∧ l = i then c i j else 0`
equals `∑ i, ∑ j, ‖c i j‖`. -/
lemma traceNorm_weighted_swap {d : ℕ} (c : Fin d → Fin d → ℂ) :
    traceNorm (Matrix.of fun (p q : Fin d × Fin d) =>
      if q.1 = p.2 ∧ q.2 = p.1 then c p.1 p.2 else 0) =
      ∑ i : Fin d, ∑ j : Fin d, ‖c i j‖ := by
  let M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.of fun p q => if q.1 = p.2 ∧ q.2 = p.1 then c p.1 p.2 else 0
  let B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    diagonal (fun p : Fin d × Fin d => (‖c p.2 p.1‖ : ℂ))
  have hB_psd : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext p q; by_cases h : p = q
      · subst h; simp [B]
      · simp [B, h, Ne.symm h]
    · have hval : star v ⬝ᵥ (B *ᵥ v) = ∑ p : Fin d × Fin d, ((‖c p.2 p.1‖ * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
        simp only [B, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hnm : star (v p) * v p = (‖v p‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul']
        push_cast; linear_combination (‖c p.2 p.1‖ : ℂ) * hnm
      rw [hval, ← Complex.ofReal_sum]
      exact_mod_cast (Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (sq_nonneg _) : (0 : ℝ) ≤ _)
  have hB_sq : B * B = Mᴴ * M := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs : ∑ x : Fin d × Fin d, B (i, j) x * B x (k, l) =
        if (i, j) = (k, l) then ((‖c j i‖ ^ 2 : ℝ) : ℂ) else 0 := by
      simp only [B, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      by_cases h : (i, j) = (k, l)
      · cases h; simp [sq]
      · simp [h]
    have hrhs : ∑ x : Fin d × Fin d, Mᴴ (i, j) x * M x (k, l) =
        if (i, j) = (k, l) then ((‖c j i‖ ^ 2 : ℝ) : ℂ) else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hterm : ∀ a : Fin d, ∑ b : Fin d,
          star (if i = b ∧ j = a then c a b else 0) * (if k = b ∧ l = a then c a b else 0) =
          if a = j ∧ (i, j) = (k, l) then ((‖c j i‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro a
        by_cases ha : a = j
        · subst ha
          have hinner : ∀ b : Fin d,
              star (if i = b ∧ a = a then c a b else 0) * (if k = b ∧ l = a then c a b else 0) =
              if b = i ∧ (i, a) = (k, l) then ((‖c a i‖ ^ 2 : ℝ) : ℂ) else 0 := by
            intro b
            by_cases hb : b = i
            · subst hb
              by_cases hkl : (b, a) = (k, l)
              · cases hkl
                simp only [and_self, ↓reduceIte, Complex.star_def, Complex.conj_mul',
                  ← Complex.ofReal_pow]
              · have h2 : ¬ (k = b ∧ l = a) := fun ⟨h1, h2⟩ => hkl (Prod.ext h1.symm h2.symm)
                simp [hkl, h2]
            · have hne : i ≠ b := Ne.symm hb
              simp [hb, hne]
          rw [Finset.sum_congr rfl fun b _ => hinner b]
          by_cases hkl : (i, a) = (k, l)
          · simp [hkl]
          · simp [hkl]
        · have hne : j ≠ a := Ne.symm ha
          simp [ha, hne]
      rw [Finset.sum_congr rfl fun a _ => hterm a]
      by_cases hkl : (i, j) = (k, l)
      · simp [hkl]
      · simp [hkl]
    rw [hlhs, hrhs]
  have hAbs : absMat M = B := sqrtMat_unique hB_psd hB_sq
  rw [traceNorm, hAbs]
  simp only [B, Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte, Fintype.sum_prod_type,
    Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_comm

/-- Exact evaluation on the weighted diagonal input `a(i, j) = if i = j then x_i else 0`
for any diagonal unitary `D = diag(exp(2 i θ_j))` and nonnegative `x_j ≥ 0`. -/
lemma traceNorm_partialTranspose_diag_weighted {d : ℕ} (θ : Fin d → ℝ)
    {x : Fin d → ℝ} (hx : ∀ j, 0 ≤ x j) :
    let a : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then (x p.1 : ℂ) else 0
    let D : Matrix (Fin d) (Fin d) ℂ :=
      diagonal (fun k => Complex.exp (2 * Complex.I * (θ k : ℂ)))
    traceNorm (partialTranspose (pureState a -
      pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a))) =
      2 * ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| := by
  intro a D
  have hmat : partialTranspose (pureState a -
      pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)) =
      Matrix.of fun (p q : Fin d × Fin d) =>
        if q.1 = p.2 ∧ q.2 = p.1 then
          ((1 : ℂ) - Complex.exp (2 * Complex.I * ((θ p.2 - θ p.1 : ℝ) : ℂ))) *
            ((x p.1 * x p.2 : ℝ) : ℂ)
        else 0 := by
    ext ⟨i, p⟩ ⟨j, q⟩
    have hblk := congrFun (congrFun (diag_partialTranspose_block_eq θ a i j) p) q
    simp only [getBlock_apply, Matrix.smul_apply, smul_eq_mul, ketBra, vecMulVec_apply,
      Pi.star_apply, a, Matrix.of_apply] at hblk ⊢
    rw [hblk]
    by_cases h1 : j = p ∧ q = i
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    · by_cases hjp : j = p
      · have hiq : i ≠ q := fun hiq => h1 ⟨hjp, hiq.symm⟩
        simp [hjp, hiq, Ne.symm hiq]
      · simp [hjp]
  rw [hmat, traceNorm_weighted_swap (fun i j =>
      ((1 : ℂ) - Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ))) * ((x i * x j : ℝ) : ℂ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, norm_one_sub_exp_two_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (hx i) (hx j))]
  ring

/-- The Fourier unitary attains `‖(id - Ad_{U_F})(Ω_d)^Γ‖_1 = 2 t_d`,
`‖(id - Ad_{U_F})(Ω_d)‖_1 = 2`, and `a(id - Ad_{U_F}) = k_d`. -/
theorem fourierUnitary_attains_kVal {d : ℕ} (hd : 2 ≤ d) :
    let a := maxEntangledVec d
    let U := fourierUnitary d
    traceNorm (partialTranspose (pureState a -
      pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a))) = 2 * tVal d ∧
    traceNorm (pureState a -
      pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)) = 2 ∧
    transpositionRatio (LinearMap.id - adUnitary U) = kVal d := by
  intro a U
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  let θ : Fin d → ℝ := fun j => (j.1 : ℝ) * Real.pi / (d : ℝ)
  have hmono : Monotone θ := fun i j hij => by
    simp only [θ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) Real.pi_pos.le) hd_pos.le
  have hθ : ∀ j : Fin d, 0 ≤ θ j ∧ θ j < Real.pi := fun j => by
    refine ⟨by positivity, ?_⟩
    simp only [θ]
    rw [div_lt_iff₀ hd_pos]
    have hj : (j.1 : ℝ) < (d : ℝ) := by exact_mod_cast j.2
    nlinarith [Real.pi_pos]
  let x : Fin d → ℝ := fun _ => (Real.sqrt (d : ℝ))⁻¹
  have hx : ∀ j : Fin d, 0 ≤ x j := fun _ => by positivity
  have ha_eq : a = fun p : Fin d × Fin d => if p.1 = p.2 then (x p.1 : ℂ) else 0 := by
    ext ⟨i, j⟩
    simp [a, maxEntangledVec, x]
  have hnum : traceNorm (partialTranspose (pureState a -
      pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a))) = 2 * tVal d := by
    rw [ha_eq]
    change traceNorm (partialTranspose (pureState (fun p : Fin d × Fin d =>
      if p.1 = p.2 then (x p.1 : ℂ) else 0) -
      pureState ((diagonal (fun k => Complex.exp (2 * Complex.I * (θ k : ℂ))) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ _))) = 2 * tVal d
    rw [traceNorm_partialTranspose_diag_weighted θ hx,
      sum_abs_sin_eq_hermSignMat_rayleigh hmono hθ x]
    let v : Fin d → ℂ := fun j => (x j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))
    have hv_eq : v = signEigvec d ⟨0, hd1⟩ := by
      ext j
      simp only [v, x, signEigvec, oddRoot, θ]
      congr 1
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    have hray := (hermSignMat_rayleigh_eq_iff hd1 v).mpr ⟨1, by rw [hv_eq, one_smul]⟩
    have hv_norm : vecNorm v = 1 := by
      rw [hv_eq]
      have hsq : vecNorm (signEigvec d ⟨0, hd1⟩) ^ 2 = 1 := by
        rw [← star_dotProduct_self_re, signEigvec_orthonormal hd1]; simp
      exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
    rw [hray, hv_norm, one_pow, mul_one]
  -- Orthogonality ⟨a, (U ⊗ I) a⟩ = 0 so ‖|a⟩⟨a| - |Ua⟩⟨Ua|‖_1 = 2
  have hinner : star a ⬝ᵥ ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) = 0 := by
    let ω : ℂ := Complex.exp (2 * Complex.I * ((Real.pi / (d : ℝ) : ℝ) : ℂ))
    have hω_ne1 : ω ≠ 1 := by
      intro h
      have harg : 2 * Complex.I * ((Real.pi / (d : ℝ) : ℝ) : ℂ) =
          (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      change Complex.exp (2 * Complex.I * ((Real.pi / (d : ℝ) : ℝ) : ℂ)) = 1 at h
      rw [harg, Complex.exp_eq_one_iff] at h
      rcases h with ⟨n, hn⟩
      have hreal : 2 * Real.pi / (d : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        have h1 : (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ)) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          apply mul_right_cancel₀ Complex.I_ne_zero
          simpa [mul_assoc, mul_comm, mul_left_comm] using hn
        exact_mod_cast h1
      have hdiv : (d : ℝ)⁻¹ = (n : ℝ) := by
        field_simp [Real.pi_ne_zero] at hreal ⊢; linarith
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hn_pos : 0 < (n : ℝ) := by rw [← hdiv]; positivity
      have hn_lt1 : (n : ℝ) < 1 := by
        rw [← hdiv]; have : (d : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hd2; linarith
      have h1 : (0 : ℤ) < n := by exact_mod_cast hn_pos
      have h2 : n < (1 : ℤ) := by exact_mod_cast hn_lt1
      omega
    have hωd : ω ^ d = 1 := by
      rw [show ω = _ from rfl, ← Complex.exp_natCast_mul]
      have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have harg : (d : ℂ) * (2 * Complex.I * ((Real.pi / (d : ℝ) : ℝ) : ℂ)) =
          2 * Real.pi * Complex.I := by push_cast; field_simp [hd0]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hsum : star a ⬝ᵥ ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin d, ω ^ j.1 := by
      have hmul : ∀ i j, ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) (i, j) =
          ω ^ i.1 * a (i, j) := by
        intro i j
        have hpow : ω ^ i.1 =
            Complex.exp (2 * Complex.I * (((i.1 : ℝ) * Real.pi / (d : ℝ) : ℝ) : ℂ)) := by
          rw [show ω = _ from rfl, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, U,
          fourierUnitary, Matrix.diagonal_apply, Matrix.one_apply]
        have h1 : ∀ r : Fin d, ∑ s : Fin d,
            (if i = r then Complex.exp (2 * Complex.I * (((i.1 : ℝ) * Real.pi / (d : ℝ) : ℝ) : ℂ))
              else 0) * (if j = s then (1 : ℂ) else 0) * a (r, s) =
            if r = i then ω ^ i.1 * a (i, j) else 0 := by
          intro r; by_cases hr : r = i
          · subst hr; simp [hpow, mul_ite, ite_mul]
          · have hne : i ≠ r := Ne.symm hr; simp [hr, hne]
        simp_rw [h1]; simp
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner_j : ∑ j : Fin d, star (a (i, j)) * ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) (i, j) =
          (((d : ℝ)⁻¹ : ℝ) : ℂ) * ω ^ i.1 := by
        have h1 : ∀ j : Fin d,
            star (a (i, j)) * ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) (i, j) =
            if j = i then (((d : ℝ)⁻¹ : ℝ) : ℂ) * ω ^ i.1 else 0 := by
          intro j; rw [hmul i j]
          by_cases hj : j = i
          · subst hj
            simp only [a, maxEntangledVec, ↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal]
            have hsq : ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ((Real.sqrt (d : ℝ) : ℂ))⁻¹ =
                (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
              rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
                Real.mul_self_sqrt hd_pos.le]
            calc ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * (ω ^ j.1 * ((Real.sqrt (d : ℝ) : ℂ))⁻¹)
                = ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ω ^ j.1 := by ring
              _ = (((d : ℝ)⁻¹ : ℝ) : ℂ) * ω ^ j.1 := by rw [hsq]
          · have hne : i ≠ j := Ne.symm hj
            simp [a, maxEntangledVec, hj, hne]
        simp_rw [h1]; simp
      exact hinner_j
    rw [hsum]
    have hgeom : (1 - ω) * ∑ j : Fin d, ω ^ j.1 = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ k), mul_comm, geom_sum_mul_neg, hωd, sub_self]
    rw [(mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne1.symm), mul_zero]
  have hden : traceNorm (pureState a -
      pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)) = 2 := by
    have ha_norm : vecNorm a = 1 := vecNorm_maxEntangledVec hd1
    have hUa_norm : vecNorm ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) = 1 := by
      have hUKr : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          unitary_conjTranspose_mul_self (fourierUnitary_mem_unitaryGroup d), Matrix.one_mul,
          Matrix.one_kronecker_one]
      have hsq : vecNorm ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) ^ 2 = vecNorm a ^ 2 := by
        rw [← star_dotProduct_self_re, ← star_dotProduct_self_re, star_mulVec, dotProduct_mulVec,
          vecMul_vecMul, unitary_conjTranspose_mul_self hUKr, Matrix.vecMul_one]
      rw [ha_norm] at hsq
      exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
    rw [pureState, pureState, ketBra, ketBra, traceNorm_pure_sub_pure ha_norm hUa_norm, hinner]
    norm_num
  refine ⟨hnum, hden, ?_⟩
  have hU := fourierUnitary_mem_unitaryGroup d
  have hne := fourierUnitary_ne_id hd
  refine le_antisymm (transpositionRatio_unitary_le_kVal hd1 hU hne) ?_
  let Φ := LinearMap.id - adUnitary U
  have hΦ_hpta := id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hU)
  have hdn_le2 : diamondNorm Φ ≤ 2 := by
    have hid_hp : IsHermiticityPreserving
        (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) := fun _ => rfl
    have hid_cptp : IsCPTP (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
      ⟨fun n Z hZ => by simpa [ampliate_id] using hZ, fun _ => rfl⟩
    have h1 := diamondNorm_sub_le hd1 hid_hp
      (isHermiticityPreserving_of_isCompletelyPositive (adUnitary_isCPTP hU).1)
    rw [diamondNorm_eq_one_of_isCPTP hd1 hid_cptp,
      diamondNorm_eq_one_of_isCPTP hd1 (adUnitary_isCPTP hU)] at h1
    linarith
  have hΦ_act : ampliate Φ d (pureState a) =
      pureState a - pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) := by
    have h1 : ampliate Φ d (pureState a) = pureState a - ampliate (adUnitary U) d (pureState a) := by
      ext ⟨i, j⟩ ⟨k, l⟩; rfl
    rw [h1, ampliate_adUnitary,
      show (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
      pureState_mulVec_conj]
  have hdn_ge2 : 2 ≤ diamondNorm Φ := by
    have h := traceNorm_ampliate_le_diamondNorm hd1 hd1 hΦ_hpta.1 (pureState a)
    rw [hΦ_act, hden, traceNorm_pureState, vecNorm_maxEntangledVec hd1, one_pow, mul_one] at h
    exact h
  have hdn_eq2 : diamondNorm Φ = 2 := le_antisymm hdn_le2 hdn_ge2
  have hnum_ge : 2 * tVal d ≤ diamondNorm ((transposeMap d).comp Φ) := by
    have hHP' := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d) hΦ_hpta.1
    have h := traceNorm_ampliate_le_diamondNorm hd1 hd1 hHP' (pureState a)
    rw [ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap, hΦ_act, hnum,
      traceNorm_pureState, vecNorm_maxEntangledVec hd1, one_pow, mul_one] at h
    exact h
  rw [transpositionRatio, hdn_eq2, kVal]
  calc tVal d / (d : ℝ) = (2 * tVal d) / ((d : ℝ) * 2) := by field_simp [hd_pos.ne']
    _ ≤ diamondNorm ((transposeMap d).comp Φ) / ((d : ℝ) * 2) :=
        div_le_div_of_nonneg_right hnum_ge (by positivity)

/-- **Proposition 3.1**: Exact unitary and rank-two values `α_unitary(d) = k_d` and
`β_rank2(d) = k_d` for every `d ≥ 2`. -/
theorem alphaUnitary_eq_kVal {d : ℕ} (hd : 2 ≤ d) : alphaUnitary d = kVal d := by
  have hd1 : 1 ≤ d := by omega
  let S : Set ℝ := {r : ℝ | ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
    adUnitary U ≠ LinearMap.id ∧ r = transpositionRatio (LinearMap.id - adUnitary U)}
  have hmem : kVal d ∈ S :=
    ⟨fourierUnitary d, fourierUnitary_mem_unitaryGroup d, fourierUnitary_ne_id hd,
      (fourierUnitary_attains_kVal hd).2.2.symm⟩
  have hbdd : BddAbove S := by
    refine ⟨kVal d, ?_⟩
    rintro r ⟨U, hU, hne, rfl⟩
    exact transpositionRatio_unitary_le_kVal hd1 hU hne
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨kVal d, hmem⟩ ?_
  rintro r ⟨U, hU, hne, rfl⟩
  exact transpositionRatio_unitary_le_kVal hd1 hU hne

theorem betaRankTwo_eq_kVal {d : ℕ} (hd : 2 ≤ d) : betaRankTwo d = kVal d := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  let S : Set ℝ := {r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    X.IsHermitian ∧ X ≠ 0 ∧ partialTrace₁ X = 0 ∧ X.rank = 2 ∧
      r = traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X)}
  have hbdd : BddAbove S := by
    refine ⟨kVal d, ?_⟩
    rintro r ⟨X, hX, hXne, htr1, hrk, rfl⟩
    have htn_pos : 0 < traceNorm X :=
      lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm (mt traceNorm_eq_zero.mp hXne))
    rw [div_le_iff₀ (mul_pos hd_pos htn_pos)]
    have h := traceNorm_partialTranspose_rankTwo_le hd1 hX htr1 hrk.le
    linarith
  let a := maxEntangledVec d
  let U := fourierUnitary d
  let X := pureState a - pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)
  have hX_h : X.IsHermitian :=
    (pureState_posSemidef _).isHermitian.sub (pureState_posSemidef _).isHermitian
  have hX_tr1 : partialTrace₁ X = 0 := by
    have h1 : X = ampliate (LinearMap.id - adUnitary U) d (pureState a) := by
      have h2 : ampliate (LinearMap.id - adUnitary U) d (pureState a) =
          pureState a - ampliate (adUnitary U) d (pureState a) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [h2, ampliate_adUnitary,
        show (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
        pureState_mulVec_conj]
    rw [h1]
    exact partialTrace₁_ampliate_of_isTraceAnnihilating
      (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP (fourierUnitary_mem_unitaryGroup d))).2 _
  have hX_tn : traceNorm X = 2 := (fourierUnitary_attains_kVal hd).2.1
  have hX_pt : traceNorm (partialTranspose X) = 2 * tVal d := (fourierUnitary_attains_kVal hd).1
  have hX_ne : X ≠ 0 := by
    intro h0; rw [h0, traceNorm_zero] at hX_tn; norm_num at hX_tn
  have hX_rk : X.rank = 2 := by
    have hle : X.rank ≤ 2 := rank_pureState_sub_pureState_le_two _ _
    have htr0 : ∑ idx, hX_h.eigenvalues idx = 0 := by
      have h := congrArg Complex.re hX_h.trace_eq_sum_eigenvalues
      have htrX : X.trace = 0 := by rw [← trace_partialTrace₁, hX_tr1, Matrix.trace_zero]
      rw [htrX, Complex.zero_re, Complex.re_sum] at h
      simpa using h.symm
    have hex_pos : ∃ i, 0 < hX_h.eigenvalues i := by
      by_contra hall; push Not at hall
      have h0 : ∀ i, hX_h.eigenvalues i = 0 := by
        intro i; by_contra hne
        have hlt : hX_h.eigenvalues i < 0 := lt_of_le_of_ne (hall i) hne
        have hsum : ∑ j, hX_h.eigenvalues j < 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          linarith [Finset.sum_nonpos (s := Finset.univ.erase i) fun j _ => hall j]
        linarith
      exact hX_ne (hX_h.eigenvalues_eq_zero_iff.mp (funext h0))
    have hex_neg : ∃ j, hX_h.eigenvalues j < 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ i, hX_h.eigenvalues i = 0 := by
        intro i; by_contra hne
        have hgt : 0 < hX_h.eigenvalues i := lt_of_le_of_ne (hall i) (Ne.symm hne)
        have hsum : 0 < ∑ j, hX_h.eigenvalues j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          linarith [Finset.sum_nonneg (s := Finset.univ.erase i) fun j _ => hall j]
        linarith
      exact hX_ne (hX_h.eigenvalues_eq_zero_iff.mp (funext h0))
    obtain ⟨i₀, hi₀⟩ := hex_pos
    obtain ⟨j₀, hj₀⟩ := hex_neg
    have hij : i₀ ≠ j₀ := fun h => by subst h; linarith
    have hrk_eq : X.rank = (Finset.univ.filter (fun idx => hX_h.eigenvalues idx ≠ 0)).card := by
      let Ue : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := hX_h.eigenvectorUnitary
      have hspec : X = Ue * diagonal (fun idx => (hX_h.eigenvalues idx : ℂ)) * Ueᴴ := by
        simpa [Ue, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hX_h.spectral_theorem
      have hU' : Ue ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := hX_h.eigenvectorUnitary.2
      have h1 : X.rank = (diagonal (fun idx => (hX_h.eigenvalues idx : ℂ))).rank := by
        conv_lhs => rw [hspec]
        have hdetU : IsUnit Ue.det := isUnit_iff_exists_inv.mpr ⟨Ueᴴ.det, by
          rw [← Matrix.det_mul, unitary_mul_conjTranspose_self hU', Matrix.det_one]⟩
        have hdetUh : IsUnit Ueᴴ.det := isUnit_iff_exists_inv.mpr ⟨Ue.det, by
          rw [← Matrix.det_mul, unitary_conjTranspose_mul_self hU', Matrix.det_one]⟩
        rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetUh,
          Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU]
      rw [h1, Matrix.rank_diagonal, Fintype.card_subtype]
      congr 1; ext idx; simp
    have hge : 2 ≤ X.rank := by
      rw [hrk_eq, ← Finset.card_pair hij]
      refine Finset.card_le_card fun idx hidx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hidx with rfl | rfl <;> linarith
    omega
  have hmem : kVal d ∈ S := by
    refine ⟨X, hX_h, hX_ne, hX_tr1, hX_rk, ?_⟩
    rw [hX_pt, hX_tn, kVal]; field_simp [hd_pos.ne']
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨kVal d, hmem⟩ ?_
  rintro r ⟨Y, hY, hYne, hYtr, hYrk, rfl⟩
  have htn_pos : 0 < traceNorm Y :=
    lt_of_le_of_ne (traceNorm_nonneg Y) (Ne.symm (mt traceNorm_eq_zero.mp hYne))
  rw [div_le_iff₀ (mul_pos hd_pos htn_pos)]
  linarith [traceNorm_partialTranspose_rankTwo_le hd1 hY hYtr hYrk.le]

/-- **Remark 4.2**: Exact fixed-witness dual certificate (`Λ = 0`) for the Fourier example.
For `X_F = |Ω_d⟩⟨Ω_d| - |(U_F ⊗ I)Ω_d⟩⟨(U_F ⊗ I)Ω_d|` and `W_F = sgn(X_F^Γ)`, we have
`‖W_F^Γ‖_∞ = t_d` and `Tr(W_F^Γ X_F) = 2 t_d`. -/
theorem fourier_fixed_witness_dual_certificate {d : ℕ} (hd : 2 ≤ d) :
    let a := maxEntangledVec d
    let U := fourierUnitary d
    let X := pureState a - pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)
    let W := sgnMat (partialTranspose X)
    W.IsHermitian ∧ opNorm W ≤ 1 ∧
    opNorm (partialTranspose W) = tVal d ∧
    (partialTranspose W * X).trace.re = 2 * tVal d := by
  intro a U X W
  have hd1 : 1 ≤ d := by omega
  have hX_h : X.IsHermitian :=
    (pureState_posSemidef _).isHermitian.sub (pureState_posSemidef _).isHermitian
  have hXt_h : (partialTranspose X).IsHermitian := partialTranspose_isHermitian hX_h
  have hW_h : W.IsHermitian := sgnMat_isHermitian hXt_h
  have hW_op : opNorm W ≤ 1 := sgnMat_opNorm_le_one hXt_h
  -- Explicit formula for W = sgn(X^Γ): W ((i, p), (j, q)) = if j = p ∧ q = i ∧ i ≠ j then ζ(i, j) else 0
  let θ : Fin d → ℝ := fun j => (j.1 : ℝ) * Real.pi / (d : ℝ)
  let ζ : Fin d → Fin d → ℂ := fun i j =>
    if i.1 < j.1 then (-Complex.I) * Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ))
    else if j.1 < i.1 then Complex.I * Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ))
    else 0
  have hζ_norm : ∀ i j, i ≠ j → ‖ζ i j‖ = 1 := by
    intro i j hij
    have hnorm_exp : ‖Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    by_cases h1 : i.1 < j.1
    · simp only [ζ, h1, ↓reduceIte, norm_mul, norm_neg, Complex.norm_I, hnorm_exp, mul_one]
    · have h2 : j.1 < i.1 := lt_of_le_of_ne (not_lt.mp h1) (fun he => hij (Fin.ext he.symm))
      simp only [ζ, h1, h2, ↓reduceIte, norm_mul, Complex.norm_I, hnorm_exp, mul_one]
  have hζ_mul : ∀ i j,
      ((1 : ℂ) - Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ))) =
        ((2 * |Real.sin (θ j - θ i)| : ℝ) : ℂ) * ζ i j := by
    intro i j
    rw [one_sub_exp_two_mul_I (θ j - θ i)]
    by_cases h1 : i.1 < j.1
    · have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hlt : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast h1
      have hdiff_pos : 0 < θ j - θ i := by
        simp only [θ]; rw [← sub_div, ← sub_mul]
        exact div_pos (mul_pos (sub_pos.mpr hlt) Real.pi_pos) hd_pos
      have hdiff_lt : θ j - θ i < Real.pi := by
        simp only [θ]
        have hj : (j.1 : ℝ) < (d : ℝ) := by exact_mod_cast j.2
        have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
        rw [← sub_div, div_lt_iff₀ hd_pos]; nlinarith [Real.pi_pos]
      have hsin_nn : 0 ≤ Real.sin (θ j - θ i) :=
        Real.sin_nonneg_of_mem_Icc ⟨hdiff_pos.le, hdiff_lt.le⟩
      simp only [ζ, h1, ↓reduceIte, abs_of_nonneg hsin_nn]; push_cast; ring
    · by_cases h2 : j.1 < i.1
      · have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have hlt : (j.1 : ℝ) < (i.1 : ℝ) := by exact_mod_cast h2
        have hdiff_pos : 0 < θ i - θ j := by
          simp only [θ]; rw [← sub_div, ← sub_mul]
          exact div_pos (mul_pos (sub_pos.mpr hlt) Real.pi_pos) hd_pos
        have hdiff_lt : θ i - θ j < Real.pi := by
          simp only [θ]
          have hi : (i.1 : ℝ) < (d : ℝ) := by exact_mod_cast i.2
          have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
          rw [← sub_div, div_lt_iff₀ hd_pos]; nlinarith [Real.pi_pos]
        have hsin_np : Real.sin (θ j - θ i) ≤ 0 := by
          have hnn := Real.sin_nonneg_of_mem_Icc ⟨hdiff_pos.le, hdiff_lt.le⟩
          have hneg : Real.sin (θ j - θ i) = -Real.sin (θ i - θ j) := by
            rw [← Real.sin_neg, neg_sub]
          linarith
        simp only [ζ, h1, h2, ↓reduceIte, abs_of_nonpos hsin_np]; push_cast; ring
      · have he : i = j := Fin.ext (by omega)
        subst he; simp [ζ]
  -- Define candidate W₀ explicitly and show W₀ = sgnMat X^Γ
  let W₀ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.of fun (i, p) (j, q) => if j = p ∧ q = i then ζ i j else 0
  have hζ_conj : ∀ i j, star (ζ i j) = ζ j i := by
    intro i j
    have hstar_exp : star (Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I]; ring
    by_cases h1 : i.1 < j.1
    · have h2 : ¬ j.1 < i.1 := by omega
      simp only [ζ, h1, h2, ↓reduceIte, star_mul', star_neg, Complex.star_def, Complex.conj_I,
        neg_neg, hstar_exp]
    · by_cases h2 : j.1 < i.1
      · simp only [ζ, h1, h2, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_I, hstar_exp]
      · have he : i = j := Fin.ext (by omega)
        subst he; simp [ζ]
  have hW₀_h : W₀.IsHermitian := by
    ext ⟨i, p⟩ ⟨j, q⟩
    simp only [Matrix.conjTranspose_apply, W₀, Matrix.of_apply]
    by_cases h : i = q ∧ p = j
    · rcases h with ⟨rfl, rfl⟩
      simp [hζ_conj]
    · have h' : ¬ (j = p ∧ q = i) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
      simp [h, h']
  have hXt_eq : partialTranspose X =
      Matrix.of fun (i, p) (j, q) =>
        if j = p ∧ q = i then
          ((2 * |Real.sin (θ j - θ i)| / (d : ℝ) : ℝ) : ℂ) * ζ i j
        else 0 := by
    ext ⟨i, p⟩ ⟨j, q⟩
    have hblk := congrFun (congrFun (diag_partialTranspose_block_eq θ a i j) p) q
    simp only [getBlock_apply, Matrix.smul_apply, smul_eq_mul, ketBra, vecMulVec_apply,
      Pi.star_apply, Matrix.of_apply] at hblk ⊢
    change (partialTranspose X) (i, p) (j, q) = _
    have hX_eq : partialTranspose X (i, p) (j, q) =
        ((1 : ℂ) - Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ))) *
          (a (j, p) * star (a (i, q))) := hblk
    rw [hX_eq, hζ_mul i j]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    by_cases h1 : j = p ∧ q = i
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [↓reduceIte, a, maxEntangledVec, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ((Real.sqrt (d : ℝ) : ℂ))⁻¹ =
          (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le]
      calc ((2 * |Real.sin (θ j - θ q)| : ℝ) : ℂ) * ζ q j *
            (((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ((Real.sqrt (d : ℝ) : ℂ))⁻¹)
          = ((2 * |Real.sin (θ j - θ q)| : ℝ) : ℂ) * (((d : ℝ)⁻¹ : ℝ) : ℂ) * ζ q j := by
              rw [hsq]; ring
        _ = ((2 * |Real.sin (θ j - θ q)| / (d : ℝ) : ℝ) : ℂ) * ζ q j := by
              rw [← Complex.ofReal_mul, div_eq_mul_inv]
    · by_cases hjp : j = p
      · have hiq : i ≠ q := fun hiq => h1 ⟨hjp, hiq.symm⟩
        simp [a, maxEntangledVec, hjp, hiq, Ne.symm hiq]
      · simp [a, maxEntangledVec, hjp]
  -- Show W = W₀ using spectral properties
  have hW_eq_W₀ : W = W₀ := by
    have hW₀_mul_Xt : W₀ * partialTranspose X = absMat (partialTranspose X) := by
      have hD : W₀ * partialTranspose X =
          diagonal (fun p : Fin d × Fin d => ((2 * |Real.sin (θ p.2 - θ p.1)| / (d : ℝ) : ℝ) : ℂ)) := by
        ext ⟨i, p⟩ ⟨j, q⟩
        rw [hXt_eq]
        simp only [Matrix.mul_apply, W₀, Matrix.of_apply, Matrix.diagonal_apply, Fintype.sum_prod_type]
        have h1 : ∀ a' : Fin d, ∑ b' : Fin d,
            (if a' = p ∧ b' = i then ζ i a' else 0) *
              (if j = b' ∧ q = a' then ((2 * |Real.sin (θ j - θ a')| / (d : ℝ) : ℝ) : ℂ) * ζ a' j else 0) =
            if a' = p ∧ (i, p) = (j, q) then
              ((2 * |Real.sin (θ p - θ i)| / (d : ℝ) : ℝ) : ℂ) * (ζ i p * ζ p i) else 0 := by
          intro a'; by_cases ha : a' = p
          · subst ha
            have hin : ∀ b' : Fin d,
                (if a' = a' ∧ b' = i then ζ i a' else 0) *
                  (if j = b' ∧ q = a' then ((2 * |Real.sin (θ j - θ a')| / (d : ℝ) : ℝ) : ℂ) * ζ a' j else 0) =
                if b' = i then
                  (if (i, a') = (j, q) then
                    ((2 * |Real.sin (θ a' - θ i)| / (d : ℝ) : ℝ) : ℂ) * (ζ i a' * ζ a' i) else 0)
                else 0 := by
              intro b'; by_cases hb : b' = i
              · subst hb; by_cases hij : (b', a') = (j, q)
                · cases hij
                  have habs : |Real.sin (θ j - θ q)| = |Real.sin (θ q - θ j)| := by
                    rw [← neg_sub (θ q) (θ j), Real.sin_neg, abs_neg]
                  simp only [and_self, ↓reduceIte, habs]; ring
                · have h2 : ¬ (j = b' ∧ q = a') := fun ⟨h1, h2⟩ => hij (Prod.ext h1.symm h2.symm)
                  simp [hij, h2]
              · simp [hb]
            rw [Finset.sum_congr rfl fun b' _ => hin b', Finset.sum_ite_eq']
            simp
          · simp [ha]
        rw [Finset.sum_congr rfl fun a' _ => h1 a']
        by_cases heq : (i, p) = (j, q)
        · cases heq
          simp only [and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
          by_cases hip : i = p
          · subst hip; simp [ζ]
          · have hmul1 : ζ i p * ζ p i = 1 := by
              rw [← hζ_conj i p, mul_comm, Complex.star_def, Complex.conj_mul',
                hζ_norm i p hip, Complex.ofReal_one, one_pow]
            rw [hmul1, mul_one]
        · simp [heq]
      rw [hD]
      symm
      refine sqrtMat_unique ?_ ?_
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext p q; by_cases h : p = q
          · subst h; simp
          · simp [h, Ne.symm h]
        · have hval : star v ⬝ᵥ (diagonal (fun p : Fin d × Fin d =>
              ((2 * |Real.sin (θ p.2 - θ p.1)| / (d : ℝ) : ℝ) : ℂ)) *ᵥ v) =
              ∑ p : Fin d × Fin d, (((2 * |Real.sin (θ p.2 - θ p.1)| / (d : ℝ)) * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hnm : star (v p) * v p = (‖v p‖ : ℂ) ^ 2 := by
              rw [Complex.star_def, Complex.conj_mul']
            push_cast
            linear_combination (2 * ((|Real.sin (θ p.2 - θ p.1)| : ℝ) : ℂ) / (d : ℂ)) * hnm
          rw [hval, ← Complex.ofReal_sum]
          exact_mod_cast (Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (sq_nonneg _) : (0 : ℝ) ≤ _)
      · rw [hXt_h.eq]
        ext ⟨i, p⟩ ⟨j, q⟩
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [hXt_eq]
        simp only [Matrix.of_apply, Fintype.sum_prod_type]
        have h1 : ∀ a' : Fin d, ∑ b' : Fin d,
            (if a' = p ∧ b' = i then ((2 * |Real.sin (θ a' - θ i)| / (d : ℝ) : ℝ) : ℂ) * ζ i a' else 0) *
              (if j = b' ∧ q = a' then ((2 * |Real.sin (θ j - θ a')| / (d : ℝ) : ℝ) : ℂ) * ζ a' j else 0) =
            if a' = p ∧ (i, p) = (j, q) then
              ((2 * |Real.sin (θ p - θ i)| / (d : ℝ) : ℝ) : ℂ) *
                ((2 * |Real.sin (θ p - θ i)| / (d : ℝ) : ℝ) : ℂ) * (ζ i p * ζ p i) else 0 := by
          intro a'; by_cases ha : a' = p
          · subst ha
            have hin : ∀ b' : Fin d,
                (if a' = a' ∧ b' = i then ((2 * |Real.sin (θ a' - θ i)| / (d : ℝ) : ℝ) : ℂ) * ζ i a' else 0) *
                  (if j = b' ∧ q = a' then ((2 * |Real.sin (θ j - θ a')| / (d : ℝ) : ℝ) : ℂ) * ζ a' j else 0) =
                if b' = i then
                  (if (i, a') = (j, q) then
                    ((2 * |Real.sin (θ a' - θ i)| / (d : ℝ) : ℝ) : ℂ) *
                      ((2 * |Real.sin (θ a' - θ i)| / (d : ℝ) : ℝ) : ℂ) * (ζ i a' * ζ a' i) else 0)
                else 0 := by
              intro b'; by_cases hb : b' = i
              · subst hb; by_cases hij : (b', a') = (j, q)
                · cases hij
                  have habs : |Real.sin (θ j - θ q)| = |Real.sin (θ q - θ j)| := by
                    rw [← neg_sub (θ q) (θ j), Real.sin_neg, abs_neg]
                  simp only [and_self, ↓reduceIte, habs]; ring
                · have h2 : ¬ (j = b' ∧ q = a') := fun ⟨h1, h2⟩ => hij (Prod.ext h1.symm h2.symm)
                  simp [hij, h2]
              · simp [hb]
            rw [Finset.sum_congr rfl fun b' _ => hin b', Finset.sum_ite_eq']
            simp
          · simp [ha]
        rw [Finset.sum_congr rfl fun a' _ => h1 a']
        by_cases heq : (i, p) = (j, q)
        · cases heq
          simp only [and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
          by_cases hip : i = p
          · subst hip; simp [ζ]
          · have hmul1 : ζ i p * ζ p i = 1 := by
              rw [← hζ_conj i p, mul_comm, Complex.star_def, Complex.conj_mul',
                hζ_norm i p hip, Complex.ofReal_one, one_pow]
            rw [hmul1, mul_one]
        · simp [heq]
    -- Show W and W₀ agree on every eigenvector of X^Γ
    have hev_eq : ∀ idx : Fin d × Fin d,
        W *ᵥ (hXt_h.eigenvectorBasis idx : Fin d × Fin d → ℂ) =
        W₀ *ᵥ (hXt_h.eigenvectorBasis idx : Fin d × Fin d → ℂ) := by
      intro idx
      set lam := hXt_h.eigenvalues idx
      set v : Fin d × Fin d → ℂ := (hXt_h.eigenvectorBasis idx).ofLp
      have hXtv : partialTranspose X *ᵥ v = (lam : ℂ) • v := hXt_h.mulVec_eigenvectorBasis idx
      have hWv : W *ᵥ v = ((if 0 < lam then (1 : ℝ) else if lam < 0 then -1 else 0) : ℂ) • v := by
        have h1 := cfc_hermitian_eq_conj_diagonal hXt_h
          (fun x : ℝ => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0)
        change W = _ at h1
        rw [h1]
        have hUhv : (hXt_h.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ *ᵥ v = Pi.single idx 1 := by
          ext j
          have horth := orthonormal_iff_ite.mp hXt_h.eigenvectorBasis.orthonormal j idx
          rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
          simp only [mulVec, dotProduct, Matrix.conjTranspose_apply,
            Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.single_apply, v] at horth ⊢
          have hcomm : ∑ x, star ((hXt_h.eigenvectorBasis j).ofLp x) *
              (hXt_h.eigenvectorBasis idx).ofLp x =
              ∑ x, (hXt_h.eigenvectorBasis idx).ofLp x *
              star ((hXt_h.eigenvectorBasis j).ofLp x) :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hcomm]; simpa [eq_comm] using horth
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUhv]
        ext p
        simp [mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply, v, lam, mul_comm]
        split_ifs <;> simp
      have habsv : absMat (partialTranspose X) *ᵥ v = ((|lam| : ℝ) : ℂ) • v := by
        rw [← sgnMat_mul_self_eq_absMat hXt_h, ← Matrix.mulVec_mulVec, hXtv, Matrix.mulVec_smul]
        change (lam : ℂ) • (W *ᵥ v) = _
        rw [hWv, smul_smul]
        congr 1
        by_cases hp : 0 < lam
        · simp [hp, abs_of_pos hp]
        · by_cases hn : lam < 0
          · simp [hp, hn, abs_of_neg hn]
          · have h0 : lam = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
            simp [h0]
      by_cases hlam : lam = 0
      · -- If X^Γ v = 0, then for every i ≠ j, v (j, i) = 0, so W₀ v = 0 too!
        rw [hlam] at hWv hXtv
        simp only [lt_self_iff_false, ↓reduceIte, Complex.ofReal_zero, zero_smul] at hWv hXtv
        rw [hWv]
        symm
        ext ⟨i, p⟩
        simp only [mulVec, dotProduct, W₀, Matrix.of_apply, Fintype.sum_prod_type, Pi.zero_apply]
        have hv0 : i ≠ p → v (p, i) = 0 := by
          intro hip
          have hrow := congrFun hXtv (i, p)
          rw [hXt_eq] at hrow
          simp only [mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Pi.zero_apply] at hrow
          have h1 : ∀ a' : Fin d, ∑ b' : Fin d,
              (if a' = p ∧ b' = i then
                ((2 * |Real.sin (θ a' - θ i)| / (d : ℝ) : ℝ) : ℂ) * ζ i a' else 0) * v (a', b') =
              if a' = p then
                ((2 * |Real.sin (θ p - θ i)| / (d : ℝ) : ℝ) : ℂ) * ζ i p * v (p, i) else 0 := by
            intro a'; by_cases ha : a' = p
            · subst ha
              have hin : ∀ b' : Fin d,
                  (if a' = a' ∧ b' = i then
                    ((2 * |Real.sin (θ a' - θ i)| / (d : ℝ) : ℝ) : ℂ) * ζ i a' else 0) * v (a', b') =
                  if b' = i then
                    ((2 * |Real.sin (θ a' - θ i)| / (d : ℝ) : ℝ) : ℂ) * ζ i a' * v (a', i) else 0 := by
                intro b'; by_cases hb : b' = i <;> simp [hb]
              rw [Finset.sum_congr rfl fun b' _ => hin b', Finset.sum_ite_eq']; simp
            · simp [ha]
          rw [Finset.sum_congr rfl fun a' _ => h1 a', Finset.sum_ite_eq'] at hrow
          simp only [Finset.mem_univ, ↓reduceIte] at hrow
          have hsin_ne : Real.sin (θ p - θ i) ≠ 0 := by
            have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
            by_cases hlt : i.1 < p.1
            · apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
              · have hlt' : (i.1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hlt
                simp only [θ]; rw [← sub_div, ← sub_mul]
                exact div_pos (mul_pos (sub_pos.mpr hlt') Real.pi_pos) hd_pos
              · simp only [θ]; rw [← sub_div, div_lt_iff₀ hd_pos]
                have : (p.1 : ℝ) < (d : ℝ) := by exact_mod_cast p.2
                nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) i.1]
            · have hgt : p.1 < i.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hip (Fin.ext h.symm))
              intro h0
              have : Real.sin (θ i - θ p) = 0 := by rw [← neg_sub, Real.sin_neg, h0, neg_zero]
              have hpos : 0 < Real.sin (θ i - θ p) := by
                apply Real.sin_pos_of_pos_of_lt_pi
                · have hgt' : (p.1 : ℝ) < (i.1 : ℝ) := by exact_mod_cast hgt
                  simp only [θ]; rw [← sub_div, ← sub_mul]
                  exact div_pos (mul_pos (sub_pos.mpr hgt') Real.pi_pos) hd_pos
                · simp only [θ]; rw [← sub_div, div_lt_iff₀ hd_pos]
                  have : (i.1 : ℝ) < (d : ℝ) := by exact_mod_cast i.2
                  nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) p.1]
              linarith
          have hcoef_ne : ((2 * |Real.sin (θ p - θ i)| / (d : ℝ) : ℝ) : ℂ) * ζ i p ≠ 0 := by
            apply mul_ne_zero
            · have hpos : 0 < 2 * |Real.sin (θ p - θ i)| / (d : ℝ) := by
                have := abs_pos.mpr hsin_ne; positivity
              exact_mod_cast hpos.ne'
            · intro h0; have := hζ_norm i p hip; rw [h0, norm_zero] at this; norm_num at this
          exact (mul_eq_zero.mp hrow).resolve_left hcoef_ne
        have h1 : ∀ a' : Fin d, ∑ b' : Fin d,
            (if a' = p ∧ b' = i then ζ i a' else 0) * v (a', b') =
            if a' = p then ζ i p * v (p, i) else 0 := by
          intro a'; by_cases ha : a' = p
          · subst ha
            have hin : ∀ b' : Fin d,
                (if a' = a' ∧ b' = i then ζ i a' else 0) * v (a', b') =
                if b' = i then ζ i a' * v (a', i) else 0 := by
              intro b'; by_cases hb : b' = i <;> simp [hb]
            rw [Finset.sum_congr rfl fun b' _ => hin b', Finset.sum_ite_eq']; simp
          · simp [ha]
        rw [Finset.sum_congr rfl fun a' _ => h1 a', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        by_cases hip : i = p
        · subst hip; simp [ζ]
        · rw [hv0 hip, mul_zero]
      · -- lam ≠ 0: W₀ * (lam • v) = W₀ * X^Γ * v = |X^Γ| * v = |lam| • v, divide by lam!
        have h1 : (lam : ℂ) • (W₀ *ᵥ v) = ((|lam| : ℝ) : ℂ) • v := by
          rw [← Matrix.mulVec_smul, ← hXtv, Matrix.mulVec_mulVec, hW₀_mul_Xt, habsv]
        have hlamc : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
        have h2 : W₀ *ᵥ v = ((|lam| / lam : ℝ) : ℂ) • v := by
          have := congrArg (fun x => (lam : ℂ)⁻¹ • x) h1
          simp only [smul_smul, inv_mul_cancel₀ hlamc, one_smul] at this
          rw [this, Complex.ofReal_div, div_eq_inv_mul]
        rw [hWv, h2]
        congr 1
        by_cases hpos : 0 < lam
        · simp [hpos, abs_of_pos hpos, div_self hpos.ne']
        · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlam
          simp [hpos, hneg, abs_of_neg hneg, neg_div, div_self hneg.ne]
    -- Since eigenvectorBasis spans everything, W = W₀!
    have hmul_U : W * (hXt_h.eigenvectorUnitary : Matrix _ _ ℂ) =
        W₀ * (hXt_h.eigenvectorUnitary : Matrix _ _ ℂ) := by
      ext p idx
      have h := congrFun (hev_eq idx) p
      simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply] using h
    have hU := hXt_h.eigenvectorUnitary.2
    calc W = W * ((hXt_h.eigenvectorUnitary : Matrix _ _ ℂ) * (hXt_h.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ) := by
            rw [unitary_mul_conjTranspose_self hU, Matrix.mul_one]
      _ = (W * (hXt_h.eigenvectorUnitary : Matrix _ _ ℂ)) * (hXt_h.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
            rw [Matrix.mul_assoc]
      _ = (W₀ * (hXt_h.eigenvectorUnitary : Matrix _ _ ℂ)) * (hXt_h.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
            rw [hmul_U]
      _ = W₀ := by
            rw [Matrix.mul_assoc, unitary_mul_conjTranspose_self hU, Matrix.mul_one]
  -- Now compute partialTranspose W₀: it is supported on diagonal indices (i, i) where it equals
  -- i * diag(e^{i θ_i}) * S * diag(e^{-i θ_j}) = -(diag(e^{i θ_i}) * (-i S) * diag(e^{-i θ_j}))!
  have hWt_op : opNorm (partialTranspose W) = tVal d := by
    rw [hW_eq_W₀]
    let Dph : Matrix (Fin d) (Fin d) ℂ :=
      diagonal (fun j => Complex.exp (Complex.I * (θ j : ℂ)))
    have hDph_u : Dph ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext i j
      simp only [Dph, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Complex.star_def, Complex.conj_mul']
        have hnm : ‖Complex.exp (Complex.I * (θ i : ℂ))‖ = 1 := by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
        rw [hnm]; norm_num
      · simp [hij, Ne.symm hij]
    let M : Matrix (Fin d) (Fin d) ℂ := -(Dph * hermSignMat d * Dphᴴ)
    have hM_eq : ∀ i j : Fin d, M i j = ζ j i := by
      intro i j
      have hDphH : Dphᴴ = diagonal (fun k => star (Complex.exp (Complex.I * (θ k : ℂ)))) := by
        ext a b; by_cases hab : a = b
        · subst hab; simp [Dph]
        · simp [Dph, hab, Ne.symm hab]
      have hM_entry : M i j =
          -(Complex.exp (Complex.I * (θ i : ℂ)) * hermSignMat d i j *
            star (Complex.exp (Complex.I * (θ j : ℂ)))) := by
        simp only [M, Matrix.neg_apply, hDphH, Matrix.mul_diagonal, Dph, Matrix.diagonal_mul]
      rw [hM_entry]
      simp only [hermSignMat, Matrix.smul_apply, smul_eq_mul, skewSignMat_apply]
      have hstar : star (Complex.exp (Complex.I * (θ j : ℂ))) =
          Complex.exp (-(Complex.I * (θ j : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
      rw [hstar]
      have hexp : Complex.exp (Complex.I * (θ i : ℂ)) * Complex.exp (-(Complex.I * (θ j : ℂ))) =
          Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      by_cases h1 : i.1 < j.1
      · have h2 : ¬ j.1 < i.1 := by omega
        simp only [ζ, h1, h2, ↓reduceIte]
        calc -(Complex.exp (Complex.I * (θ i : ℂ)) * (-Complex.I * 1) *
              Complex.exp (-(Complex.I * (θ j : ℂ))))
            = Complex.I * (Complex.exp (Complex.I * (θ i : ℂ)) *
                Complex.exp (-(Complex.I * (θ j : ℂ)))) := by ring
          _ = Complex.I * Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) := by rw [hexp]
      · by_cases h2 : j.1 < i.1
        · simp only [ζ, h1, h2, ↓reduceIte]
          calc -(Complex.exp (Complex.I * (θ i : ℂ)) * (-Complex.I * -1) *
                Complex.exp (-(Complex.I * (θ j : ℂ))))
              = -Complex.I * (Complex.exp (Complex.I * (θ i : ℂ)) *
                  Complex.exp (-(Complex.I * (θ j : ℂ)))) := by ring
            _ = -Complex.I * Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) := by rw [hexp]
        · have he : i = j := Fin.ext (by omega)
          subst he; simp [ζ]
    have hWt_eq : ∀ i p j q : Fin d,
        partialTranspose W₀ (i, p) (j, q) = if i = p ∧ j = q then M i j else 0 := by
      intro i p j q
      simp only [partialTranspose_apply, W₀, Matrix.of_apply, hM_eq]
      by_cases h1 : i = p ∧ j = q
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ (i = p ∧ q = j) := fun ⟨a1, a2⟩ => h1 ⟨a1, a2.symm⟩
        simp [h1, h2]
    have hmul_W₀ : ∀ (v : Fin d × Fin d → ℂ) (i p : Fin d),
        (partialTranspose W₀ *ᵥ v) (i, p) =
          if i = p then (M *ᵥ fun j => v (j, j)) i else 0 := by
      intro v i p
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, hWt_eq]
      by_cases hip : i = p
      · subst hip
        simp only [true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hin : ∀ q : Fin d, (if j = q then M i j else 0) * v (j, q) =
            if q = j then M i j * v (j, j) else 0 := by
          intro q; by_cases hq : q = j
          · subst hq; simp
          · have hne : j ≠ q := Ne.symm hq; simp [hq, hne]
        simp_rw [hin]; simp
      · simp [hip]
    have hM_op : opNorm M = tVal d := by
      simp only [M, opNorm_neg]
      rw [opNorm_mul_unitary _ (unitary_conjTranspose_mem hDph_u), opNorm_unitary_mul hDph_u,
        opNorm_hermSignMat hd1]
    rw [← hM_op]
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound _ (opNorm_nonneg M) fun v => ?_
      let w : Fin d → ℂ := fun j => v (j, j)
      have hnorm_out : vecNorm (partialTranspose W₀ *ᵥ v) = vecNorm (M *ᵥ w) := by
        have hsq : vecNorm (partialTranspose W₀ *ᵥ v) ^ 2 = vecNorm (M *ᵥ w) ^ 2 := by
          rw [vecNorm_sq, vecNorm_sq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ∀ p : Fin d, ‖(partialTranspose W₀ *ᵥ v) (i, p)‖ ^ 2 =
              if p = i then ‖(M *ᵥ w) i‖ ^ 2 else 0 := by
            intro p; rw [hmul_W₀ v i p]
            by_cases hp : p = i
            · subst hp; simp [w]
            · have hne : i ≠ p := Ne.symm hp; simp [hp, hne]
          simp_rw [h1]; simp
        exact (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq
      have hw_le : vecNorm w ≤ vecNorm v := by
        have hsq : vecNorm w ^ 2 ≤ vecNorm v ^ 2 := by
          rw [vecNorm_sq, vecNorm_sq, Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.single_le_sum (f := fun j => ‖v (i, j)‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        exact (sq_le_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq
      rw [hnorm_out]
      exact (vecNorm_mulVec_le M w).trans
        (mul_le_mul_of_nonneg_left hw_le (opNorm_nonneg M))
    · refine opNorm_le_bound _ (opNorm_nonneg _) fun w => ?_
      let v : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then w p.1 else 0
      have hv_norm : vecNorm v = vecNorm w := by
        have hsq : vecNorm v ^ 2 = vecNorm w ^ 2 := by
          rw [vecNorm_sq, vecNorm_sq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ∀ p : Fin d, ‖v (i, p)‖ ^ 2 = if p = i then ‖w i‖ ^ 2 else 0 := by
            intro p; by_cases hp : p = i
            · subst hp; simp [v]
            · have hne : i ≠ p := Ne.symm hp; simp [v, hp, hne]
          simp_rw [h1]; simp
        exact (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq
      have hnorm_out : vecNorm (partialTranspose W₀ *ᵥ v) = vecNorm (M *ᵥ w) := by
        have hsq : vecNorm (partialTranspose W₀ *ᵥ v) ^ 2 = vecNorm (M *ᵥ w) ^ 2 := by
          rw [vecNorm_sq, vecNorm_sq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ∀ p : Fin d, ‖(partialTranspose W₀ *ᵥ v) (i, p)‖ ^ 2 =
              if p = i then ‖(M *ᵥ w) i‖ ^ 2 else 0 := by
            intro p; rw [hmul_W₀ v i p]
            have hdiag : (fun j => v (j, j)) = w := by ext j; simp [v]
            rw [hdiag]
            by_cases hp : p = i
            · subst hp; simp
            · have hne : i ≠ p := Ne.symm hp; simp [hp, hne]
          simp_rw [h1]; simp
        exact (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq
      have hle := vecNorm_mulVec_le (partialTranspose W₀) v
      rwa [hnorm_out, hv_norm] at hle
  exact ⟨hW_h, hW_op, hWt_op, by
    rw [trace_partialTranspose_mul, sgnMat_mul_self_eq_absMat hXt_h]
    exact (fourierUnitary_attains_kVal hd).1⟩

end TwoPurificationAndFourier

end TranspositionAlpha
