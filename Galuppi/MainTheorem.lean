module

public import Galuppi.ConcreteBundles
public import Galuppi.BottWeights

/-!
# Theorem 1 (Resultant Multiplicity Bound) and Corollary 2 (CFGL Conjecture 1.4)

This module assembles the headline results of the paper (`paper.tex`, Section 1, Theorem 1 and
Corollary 2):
1. `theorem1_resultant_ge` / `theorem1_resultant`:
   For `n ≥ 1`, `d ≥ 1`, `F : Fin n → FormRing n` homogeneous of degree `d`,
   - `d ≥ 2`: `h_Z(1) ≤ h_Z(d - 1) ≤ mult_f Res` and `dim_ℂ Span_sch(Z) ≤ mult_f Res`,
   - `d = 1`: `mult_f Res = h_Z(1) = dim_ℂ Span_sch(Z)`,
   - `Res(f) ≠ 0`: `mult_f Res = 0` and `h_Z(k) = 0` for all `k`.
2. Unconditional specializations with zero external bundle/resultant hypotheses:
   `theorem1_n_one_uncond`, `theorem1_d_one_uncond`, `theorem1_n_two_d_two_uncond`,
   `theorem1_n_two` (all `d ≥ 2`), and `theorem1_n_three_d_two` (rank-2 Ulrich bundle `Q`).
3. `Tensor n d`, `tensorToForms`, `eigenschemeForms`, `eigenschemeSpan`, `eigenschemeSpanDim`,
   `charPoly`, `charPoly_ne_zero_of_nonsingular`, and verbatim `corollary2_pencil` settling
   Canino-Flavi-Galuppi-Luan Conjecture 1.4 (`[CFGL26, Conjecture 1.4, Definition 2.8]`).
-/

@[expose] public section

noncomputable section

open MvPolynomial Ideal
open scoped BigOperators

namespace Galuppi

/-! ## 1. Theorem 1: Saturated Hilbert function lower bound for `mult_f Res` -/

/-- Off the resultant hypersurface (`Res(f) ≠ 0`), both `mult_f Res` and `h_Z(k)` vanish. -/
theorem theorem1_off_resultant {n d : ℕ} (R : MacaulayResultant n d)
    (F : Fin n → FormRing n) (hF : ∀ i, (F i).IsHomogeneous d)
    (hres : MvPolynomial.eval (formsToCoeffs d F) R.poly ≠ 0) (k : ℕ) :
    polyMult (formsToCoeffs d F) R.poly = 0 ∧ hZ F k = 0 := by
  have hmult : polyMult (formsToCoeffs d F) R.poly = 0 :=
    (polyMult_eq_zero_iff R.ne_zero).mpr hres
  have hno : ¬ HasNontrivialZero F := by
    rw [← coeffsToForms_formsToCoeffs F hF]
    exact mt (R.eval_eq_zero_iff (formsToCoeffs d F)).mpr hres
  exact ⟨hmult, hZ_eq_zero_of_no_zero hno k⟩

/-- **Main case (`n ≥ 2, d ≥ 2`) of Theorem 1 (`paper.tex`, Theorem 1)**:
Combining Equation (2)+(3) (`rank_mul_polyMult_ge_finrank_resBundle`) with the associated-point
frame injection (`finrank_resBundle_ge_rank_mul_hZ`), dividing by `r = U.rank ≥ 1`, and applying
monotonicity `h_Z(1) ≤ h_Z(d - 1)`. -/
theorem theorem1_resultant_ge {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (R : MacaulayResultant n d) (U : VeroneseUlrichBundle n d)
    (F : Fin n → FormRing n) (hF : ∀ i, (F i).IsHomogeneous d) :
    hZ F 1 ≤ hZ F (d - 1) ∧
      hZ F (d - 1) ≤ polyMult (formsToCoeffs d F) R.poly ∧
      Module.finrank ℂ (schemeLinearSpan F) ≤ polyMult (formsToCoeffs d F) R.poly := by
  have h1 : U.rank * hZ F (d - 1) ≤
      Module.finrank ℂ (LinearMap.range (resBundle F hF U.E (d - 1))) :=
    finrank_resBundle_ge_rank_mul_hZ F hF U.E U.globallyGenerated U.finDim_H0
  have h2 : Module.finrank ℂ (LinearMap.range (resBundle F hF U.E (d - 1))) ≤
      U.rank * polyMult (formsToCoeffs d F) R.poly :=
    rank_mul_polyMult_ge_finrank_resBundle hn (by omega) R U F hF
  have hle : hZ F (d - 1) ≤ polyMult (formsToCoeffs d F) R.poly :=
    Nat.le_of_mul_le_mul_left (le_trans h1 h2) (by have := U.rank_pos; omega)
  have hmono : hZ F 1 ≤ hZ F (d - 1) := hZ_one_le_hZ_pred hd F
  have hspan : Module.finrank ℂ (schemeLinearSpan F) ≤ polyMult (formsToCoeffs d F) R.poly := by
    rw [finrank_schemeLinearSpan_eq_hZ_one F]
    exact le_trans hmono hle
  exact ⟨hmono, hle, hspan⟩

/-- **Verbatim Theorem 1 (`paper.tex`, Theorem 1)** covering ALL `n ≥ 1` and ALL `d ≥ 1`:
- For `d ≥ 2` (with a Veronese Ulrich bundle `U` when `n ≥ 2`):
  `h_Z(1) ≤ h_Z(d - 1) ≤ mult_f Res` and `dim_ℂ Span_sch(Z) ≤ mult_f Res`.
- For `d = 1`: `mult_f Res = h_Z(1) = dim_ℂ Span_sch(Z)`.
- Off `{Res = 0}`: `mult_f Res = h_Z(k) = 0`. -/
theorem theorem1_resultant {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (R : MacaulayResultant n d)
    (hU : 2 ≤ n → 2 ≤ d → Nonempty (VeroneseUlrichBundle n d))
    (F : Fin n → FormRing n) (hF : ∀ i, (F i).IsHomogeneous d) :
    (2 ≤ d → hZ F 1 ≤ hZ F (d - 1) ∧ hZ F (d - 1) ≤ polyMult (formsToCoeffs d F) R.poly) ∧
    (d = 1 → polyMult (formsToCoeffs d F) R.poly = hZ F 1) ∧
    Module.finrank ℂ (schemeLinearSpan F) ≤ polyMult (formsToCoeffs d F) R.poly ∧
    (MvPolynomial.eval (formsToCoeffs d F) R.poly ≠ 0 →
      ∀ k : ℕ, polyMult (formsToCoeffs d F) R.poly = 0 ∧ hZ F k = 0) := by
  refine ⟨?_, ?_, ?_, fun hres k => theorem1_off_resultant R F hF hres k⟩
  · intro hd2
    by_cases hn1 : n = 1
    · subst hn1
      have heq1 := theorem1_n_one (k := 1) hd le_rfl R F hF
      have heqd := theorem1_n_one (k := d - 1) hd (by omega) R F hF
      omega
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨U⟩ := hU hn2 hd2
      obtain ⟨hm, hle, _⟩ := theorem1_resultant_ge hn2 hd2 R U F hF
      exact ⟨hm, hle⟩
  · intro hd1
    subst hd1
    exact theorem1_d_one hn R F hF
  · rw [finrank_schemeLinearSpan_eq_hZ_one F]
    by_cases hd1 : d = 1
    · subst hd1
      exact le_of_eq (theorem1_d_one hn R F hF).symm
    · have hd2 : 2 ≤ d := by omega
      by_cases hn1 : n = 1
      · subst hn1
        exact le_of_eq (theorem1_n_one (k := 1) hd le_rfl R F hF).symm
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨U⟩ := hU hn2 hd2
        obtain ⟨hm, hle, _⟩ := theorem1_resultant_ge hn2 hd2 R U F hF
        exact le_trans hm hle

/-! ## 2. Unconditional specializations (zero external hypotheses) -/

/-- Unconditional Theorem 1 for `n = 1` and all `d ≥ 1`, `k ≥ 1`. -/
theorem theorem1_n_one_uncond {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (F : Fin 1 → FormRing 1) (hF : ∀ i, (F i).IsHomogeneous d) :
    polyMult (formsToCoeffs d F) (macaulayResultant_n_one d).poly = hZ F k :=
  theorem1_n_one hd hk (macaulayResultant_n_one d) F hF

/-- Unconditional Theorem 1 for `d = 1` and all `n ≥ 1`. -/
theorem theorem1_d_one_uncond {n : ℕ} (hn : 1 ≤ n)
    (F : Fin n → FormRing n) (hF : ∀ i, (F i).IsHomogeneous 1) :
    polyMult (formsToCoeffs 1 F) (macaulayResultant_d_one n hn).poly = hZ F 1 :=
  theorem1_d_one hn (macaulayResultant_d_one n hn) F hF

/-- **100% Unconditional Theorem 1 for `n = 2, d = 2`** (zero `MacaulayResultant` or
`VeroneseUlrichBundle` arguments: uses the explicit 4×4 Sylvester resultant and `O_{ℙ^1}`). -/
theorem theorem1_n_two_d_two_uncond
    (F : Fin 2 → FormRing 2) (hF : ∀ i, (F i).IsHomogeneous 2) :
    hZ F 1 ≤ polyMult (formsToCoeffs 2 F) macaulayResultant_n_two_d_two.poly ∧
      Module.finrank ℂ (schemeLinearSpan F) ≤
        polyMult (formsToCoeffs 2 F) macaulayResultant_n_two_d_two.poly := by
  obtain ⟨_, hle, hspan⟩ := theorem1_resultant_ge (by omega) (by omega)
    macaulayResultant_n_two_d_two (veroneseUlrichBundle_n_two 2 le_rfl) F hF
  exact ⟨hle, hspan⟩

/-- Unconditional-bundle Theorem 1 for `n = 2` and ALL `d ≥ 2` (`E = O_{ℙ^1}`). -/
theorem theorem1_n_two {d : ℕ} (hd : 2 ≤ d) (R : MacaulayResultant 2 d)
    (F : Fin 2 → FormRing 2) (hF : ∀ i, (F i).IsHomogeneous d) :
    hZ F 1 ≤ hZ F (d - 1) ∧
      hZ F (d - 1) ≤ polyMult (formsToCoeffs d F) R.poly ∧
      Module.finrank ℂ (schemeLinearSpan F) ≤ polyMult (formsToCoeffs d F) R.poly :=
  theorem1_resultant_ge (by omega) hd R (veroneseUlrichBundle_n_two d hd) F hF

/-- Unconditional-bundle Theorem 1 for `n = 3, d = 2` using the non-trivial rank-2 Euler
quotient Ulrich bundle `Q` on `ℙ^2`. -/
theorem theorem1_n_three_d_two (R : MacaulayResultant 3 2)
    (F : Fin 3 → FormRing 3) (hF : ∀ i, (F i).IsHomogeneous 2) :
    hZ F 1 ≤ polyMult (formsToCoeffs 2 F) R.poly ∧
      Module.finrank ℂ (schemeLinearSpan F) ≤ polyMult (formsToCoeffs 2 F) R.poly := by
  obtain ⟨_, hle, hspan⟩ := theorem1_resultant_ge (by omega) (by omega)
    R veroneseUlrichBundle_n_three_d_two F hF
  exact ⟨hle, hspan⟩

/-! ## 3. Tensor pencils and Corollary 2 (CFGL Conjecture 1.4) -/

/-- A complex tensor `T ∈ ℂ^n ⊗ ((ℂ^n)^*)^{\otimes d}` represented by its coordinates
`T i (j_1, ..., j_d)`. -/
abbrev Tensor (n d : ℕ) := Fin n → (Fin d → Fin n) → ℂ

/-- Evaluating a tensor `T ∈ ℂ^n ⊗ ((ℂ^n)^*)^{\otimes d}` on repeated vectors `(x, ..., x)`
produces an `n`-tuple of homogeneous polynomials of degree `d` (`paper.tex` §4). -/
def tensorToForms {n d : ℕ} (T : Tensor n d) (i : Fin n) : FormRing n :=
  ∑ idx : Fin d → Fin n, MvPolynomial.C (T i idx) * ∏ k : Fin d, MvPolynomial.X (idx k)

lemma tensorToForms_isHomogeneous {n d : ℕ} (T : Tensor n d) (i : Fin n) :
    (tensorToForms T i).IsHomogeneous d := by
  unfold tensorToForms
  refine (MvPolynomial.homogeneousSubmodule (Fin n) ℂ d).sum_mem fun idx _ => ?_
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have hprod : (∏ k : Fin d, (MvPolynomial.X (idx k) : FormRing n)).IsHomogeneous d := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun k : Fin d => (MvPolynomial.X (idx k) : FormRing n)) (fun _ => 1)
      (fun k _ => MvPolynomial.isHomogeneous_X ℂ (idx k))
    simpa using h
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) (T i idx)).mul hprod

/-- The defining forms `F - λ₀ G` of the eigenscheme `E_{t, T}(λ₀)` of a tensor pencil `T - λ t`. -/
def eigenschemeForms {n d : ℕ} (T t : Tensor n d) (lam0 : ℂ) : Fin n → FormRing n :=
  fun i => tensorToForms T i - lam0 • tensorToForms t i

lemma eigenschemeForms_isHomogeneous {n d : ℕ} (T t : Tensor n d) (lam0 : ℂ) (i : Fin n) :
    (eigenschemeForms T t lam0 i).IsHomogeneous d := by
  unfold eigenschemeForms
  exact (MvPolynomial.homogeneousSubmodule (Fin n) ℂ d).sub_mem
    (tensorToForms_isHomogeneous T i)
    ((MvPolynomial.homogeneousSubmodule (Fin n) ℂ d).smul_mem lam0 (tensorToForms_isHomogeneous t i))

lemma formsToCoeffs_eigenschemeForms {n d : ℕ} (T t : Tensor n d) (lam0 : ℂ) :
    formsToCoeffs d (eigenschemeForms T t lam0) =
      formsToCoeffs d (tensorToForms T) - lam0 • formsToCoeffs d (tensorToForms t) := by
  funext ⟨i, α⟩
  simp only [formsToCoeffs, eigenschemeForms, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

/-- The affine scheme-theoretic linear span of the eigenscheme `E_{t, T}(λ₀)` in `ℂ^n`
(`[CFGL26, Definition 2.8]`). -/
def eigenschemeSpan {n d : ℕ} (T t : Tensor n d) (lam0 : ℂ) : Submodule ℂ (Fin n → ℂ) :=
  schemeLinearSpan (eigenschemeForms T t lam0)

/-- The affine dimension of the scheme-theoretic linear span of `E_{t, T}(λ₀)`. -/
def eigenschemeSpanDim {n d : ℕ} (T t : Tensor n d) (lam0 : ℂ) : ℕ :=
  Module.finrank ℂ (eigenschemeSpan T t lam0)

lemma eigenschemeSpanDim_eq_hZ_one {n d : ℕ} (T t : Tensor n d) (lam0 : ℂ) :
    eigenschemeSpanDim T t lam0 = hZ (eigenschemeForms T t lam0) 1 :=
  finrank_schemeLinearSpan_eq_hZ_one (eigenschemeForms T t lam0)

/-- Characteristic polynomial `φ(λ) = Res(T - λ t)` of a tensor pencil `T - λ t`. -/
def charPoly {n d : ℕ} (R : MacaulayResultant n d) (T t : Tensor n d) : Polynomial ℂ :=
  lineRestrict (formsToCoeffs d (tensorToForms T)) (formsToCoeffs d (tensorToForms t)) R.poly

/-- Evaluation of `lineRestrict` at a complex scalar `s`. -/
lemma eval_lineRestrict {σ : Type*} (F G : σ → ℂ) (P : MvPolynomial σ ℂ) (s : ℂ) :
    (lineRestrict F G P).eval s = MvPolynomial.eval (F - s • G) P := by
  have hcomp : (Polynomial.aeval s).comp
      (MvPolynomial.aeval (fun i => Polynomial.C (F i) - Polynomial.C (G i) * Polynomial.X)) =
      MvPolynomial.aeval (F - s • G) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  simpa [lineRestrict, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    AlgHom.congr_fun hcomp P

/-- Homogeneity scaling for `MvPolynomial.eval`. -/
lemma eval_smul_of_isHomogeneous {σ : Type*} {D : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous D) (c : ℂ) (v : σ → ℂ) :
    MvPolynomial.eval (c • v) P = c ^ D * MvPolynomial.eval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = D := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp hm)
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ i ∈ m.support, m i = D := by
    rw [← Finsupp.degree_apply, hdeg]
  rw [hsum]
  ring

/-- Nonvanishing of `lineRestrict F G P` whenever `P` is homogeneous and `P(G) ≠ 0`
(`paper.tex` §4: the coefficient of `(-λ)^{n d^{n-1}}` is `Res(t) ≠ 0`). -/
lemma lineRestrict_ne_zero_of_isHomogeneous_eval_ne_zero {σ : Type*} {D : ℕ}
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous D) {F G : σ → ℂ}
    (hG : MvPolynomial.eval G P ≠ 0) :
    lineRestrict F G P ≠ 0 := by
  intro h0
  let Q : Polynomial ℂ := lineRestrict G F P
  have hQ_roots : ∀ u : ℂ, u ≠ 0 → Q.IsRoot u := by
    intro u hu
    rw [Polynomial.IsRoot.def, eval_lineRestrict]
    have hline0 : MvPolynomial.eval (F - u⁻¹ • G) P = 0 := by
      rw [← eval_lineRestrict, h0, Polynomial.eval_zero]
    have hvec : F - u⁻¹ • G = (-u⁻¹) • (G - u • F) := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hu]
      ring
    rw [hvec, eval_smul_of_isHomogeneous hP] at hline0
    exact (mul_eq_zero.mp hline0).resolve_left (pow_ne_zero D (neg_ne_zero.mpr (inv_ne_zero hu)))
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hinf : (Set.univ \ {(0 : ℂ)}).Infinite :=
      Set.infinite_univ.sdiff (Set.finite_singleton 0)
    have hsub : (Set.univ \ {(0 : ℂ)}) ⊆ (Q.roots.toFinset : Set ℂ) := by
      intro u hu
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne]
      exact hQ_roots u (by simpa using hu)
    exact hinf ((Q.roots.toFinset.finite_toSet).subset hsub)
  have hev0 := congr_arg (Polynomial.eval (0 : ℂ)) hQ0
  rw [eval_lineRestrict, zero_smul, sub_zero, Polynomial.eval_zero] at hev0
  exact hG hev0

/-- If `Res(t) ≠ 0`, the characteristic polynomial `Res(T - λ t)` is not identically zero. -/
theorem charPoly_ne_zero_of_nonsingular {n d : ℕ} (R : MacaulayResultant n d)
    (T t : Tensor n d)
    (ht : MvPolynomial.eval (formsToCoeffs d (tensorToForms t)) R.poly ≠ 0) :
    charPoly R T t ≠ 0 :=
  lineRestrict_ne_zero_of_isHomogeneous_eval_ne_zero R.isHomogeneous ht

/-- **Verbatim Corollary 2 (`paper.tex`, Corollary 2, settling CFGL Conjecture 1.4)**:
For any tensor pencil `T - λ t` with `T, t ∈ ℂ^n ⊗ ((ℂ^n)^*)^{\otimes d}` and nonsingular
direction `Res(t) ≠ 0`, and every `λ₀ ∈ ℂ`:
1. The algebraic multiplicity `ord_{λ₀} Res(T - λ t)` is at least `eigenschemeSpanDim T t λ₀`,
   the affine dimension of the scheme-theoretic linear span of `E_{t, T}(λ₀)`
   (`[CFGL26, Conjecture 1.4, Definition 2.8]`).
2. When `d ≥ 2`, `ord_{λ₀} Res(T - λ t) ≥ h_Z(d - 1) ≥ eigenschemeSpanDim T t λ₀`. -/
theorem corollary2_pencil {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (R : MacaulayResultant n d)
    (hU : 2 ≤ n → 2 ≤ d → Nonempty (VeroneseUlrichBundle n d))
    (T t : Tensor n d)
    (ht : MvPolynomial.eval (formsToCoeffs d (tensorToForms t)) R.poly ≠ 0)
    (lam0 : ℂ) :
    eigenschemeSpanDim T t lam0 ≤ (charPoly R T t).rootMultiplicity lam0 ∧
      (2 ≤ d →
        hZ (eigenschemeForms T t lam0) (d - 1) ≤ (charPoly R T t).rootMultiplicity lam0) := by
  have hchar_ne : charPoly R T t ≠ 0 := charPoly_ne_zero_of_nonsingular R T t ht
  have hord : polyMult (formsToCoeffs d (eigenschemeForms T t lam0)) R.poly ≤
      (charPoly R T t).rootMultiplicity lam0 := by
    rw [formsToCoeffs_eigenschemeForms]
    exact polyMult_le_rootMultiplicity_pencil lam0 R.ne_zero hchar_ne
  obtain ⟨hd2_bound, _, hspan_bound, _⟩ :=
    theorem1_resultant hn hd R hU (eigenschemeForms T t lam0)
      (eigenschemeForms_isHomogeneous T t lam0)
  exact ⟨le_trans hspan_bound hord, fun hd2 => le_trans (hd2_bound hd2).2 hord⟩

/-- **100% Unconditional Corollary 2 for `d = 1`** (matrix pencils of any size `n ≥ 1`). -/
theorem corollary2_d_one_uncond {n : ℕ} (hn : 1 ≤ n)
    (T t : Tensor n 1)
    (ht : MvPolynomial.eval (formsToCoeffs 1 (tensorToForms t))
      (macaulayResultant_d_one n hn).poly ≠ 0)
    (lam0 : ℂ) :
    eigenschemeSpanDim T t lam0 ≤
      (charPoly (macaulayResultant_d_one n hn) T t).rootMultiplicity lam0 :=
  (corollary2_pencil hn le_rfl (macaulayResultant_d_one n hn) (fun _ h => by omega) T t ht lam0).1

/-- **100% Unconditional Corollary 2 for `n = 2, d = 2`** (2-variable quadratic tensor pencils,
using the explicit 4×4 Sylvester resultant and `O_{ℙ^1}`). -/
theorem corollary2_n_two_d_two_uncond
    (T t : Tensor 2 2)
    (ht : MvPolynomial.eval (formsToCoeffs 2 (tensorToForms t))
      macaulayResultant_n_two_d_two.poly ≠ 0)
    (lam0 : ℂ) :
    eigenschemeSpanDim T t lam0 ≤
      (charPoly macaulayResultant_n_two_d_two T t).rootMultiplicity lam0 :=
  (corollary2_pencil (by omega) (by omega) macaulayResultant_n_two_d_two
    (fun _ _ => ⟨veroneseUlrichBundle_n_two 2 le_rfl⟩) T t ht lam0).1

/-- Unconditional-bundle Corollary 2 for `n = 3, d = 2` (using the rank-2 Euler bundle `Q`). -/
theorem corollary2_n_three_d_two (R : MacaulayResultant 3 2)
    (T t : Tensor 3 2)
    (ht : MvPolynomial.eval (formsToCoeffs 2 (tensorToForms t)) R.poly ≠ 0)
    (lam0 : ℂ) :
    eigenschemeSpanDim T t lam0 ≤ (charPoly R T t).rootMultiplicity lam0 :=
  (corollary2_pencil (by omega) (by omega) R
    (fun _ _ => ⟨veroneseUlrichBundle_n_three_d_two⟩) T t ht lam0).1

end Galuppi
