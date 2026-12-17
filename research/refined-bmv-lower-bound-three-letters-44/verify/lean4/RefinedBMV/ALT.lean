module

public import RefinedBMV.Basic
public import RefinedBMV.Case33
public import RefinedBMV.Case44
public import RefinedBMV.KernelRule
public import RefinedBMV.LowerAnchorX
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Araki-Lieb-Thirring Monotonicity, Letter Reversal, and Exponentials (Section 8)

This file formalizes Section 8 of the paper:
- **Compound matrices** (`compound k M`) on `k`-element subsets of `Fin d`, with exact
  identities `compound_one`, `compound_conjTranspose`, `compound_diagonal`,
  Cauchy-Binet `compound_mul`, `compound_unitary`, and `compound_matRpow`.
- **Operator monotonicity** of `matRpow` on `[0, 1]` via Mathlib's `CFC.rpow_le_rpow`,
  maximum-eigenvalue monotonicity for `Y_r = Q^{r/2} P^r Q^{r/2}`, Weyl weak
  log-majorization via `compound k`, and integration against `e^t dt` yielding
  **Lemma 8.1** (`alt_trace_mono`).
- **Letter reversal** (`altTrace_le_swap` and `bmv_E_main`): `Tr((A^{n/m} B)^m) <= A_{n, m}(A, B)`
  for every `n, m >= 1` satisfying `min n m <= 3 ∨ (n = 4 ∧ m = 4)`.
- **Matrix exponential** (`matExp`, equal to `NormedSpace.exp` on Hermitian matrices),
  **Lie-Trotter trace limit** (`tendsto_lie_trotter_trace`), and the exponential inequality `(L)`
  (`bmv_L_main`).
-/

namespace RefinedBMV

noncomputable section

open scoped BigOperators ComplexOrder Topology Matrix
open Set Filter MeasureTheory

/-! ### General `cfc` and `matRpow` algebraic laws -/

section PosDefRpow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral diagonalization formula for any real functional calculus `cfc f A` of a Hermitian matrix. -/
lemma cfc_spectral_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ fun i => f (hA.eigenvalues i)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hA.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]

/-- Any real functional calculus `cfc f A` commutes with `B` whenever Hermitian `A` commutes with `B`. -/
lemma cfc_commute_of_commute {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAB : A * B = B * A)
    (f : ℝ → ℝ) : cfc f A * B = B * cfc f A := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := unitary_mul_conjTranspose hA.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conjTranspose_mul hA.eigenvectorUnitary
  let a : ι → ℝ := hA.eigenvalues
  let D : Matrix ι ι ℂ := Matrix.diagonal (Complex.ofReal ∘ a)
  have hAeq : A = U * D * Uᴴ := spectral_eq hA
  let C : Matrix ι ι ℂ := Uᴴ * B * U
  have hDC : D * C = C * D := by
    have h1 : U * (D * C) * Uᴴ = A * B := by
      simp only [hAeq, C, Matrix.mul_assoc]
      rw [hU1, Matrix.mul_one]
    have h2 : U * (C * D) * Uᴴ = B * A := by
      simp only [hAeq, C, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU1, Matrix.one_mul]
    have h3 : U * (D * C) * Uᴴ = U * (C * D) * Uᴴ := by rw [h1, h2, hAB]
    calc
      D * C = (Uᴴ * U) * (D * C) * (Uᴴ * U) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * (D * C) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * (C * D) * Uᴴ) * U := by rw [h3]
      _ = (Uᴴ * U) * (C * D) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = C * D := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  have hCzero : ∀ i j, a i ≠ a j → C i j = 0 := by
    intro i j hij
    have hent := congr_fun (congr_fun hDC i) j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at hent
    have hdiff : ((a i : ℂ) - (a j : ℂ)) * C i j = 0 := by
      rw [sub_mul, hent, mul_comm (C i j), sub_self]
    have hne : (a i : ℂ) - (a j : ℂ) ≠ 0 := by
      intro h0
      exact hij (Complex.ofReal_injective (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  let Df : Matrix ι ι ℂ := Matrix.diagonal (Complex.ofReal ∘ fun i => f (a i))
  have hDfC : Df * C = C * Df := by
    ext i j
    simp only [Df, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
    by_cases h : a i = a j
    · rw [h, mul_comm]
    · rw [hCzero i j h, mul_zero, zero_mul]
  have hcfceq : cfc f A = U * Df * Uᴴ := cfc_spectral_eq hA f
  have hBeq : B = U * C * Uᴴ := by
    simp only [C, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU1, Matrix.one_mul, Matrix.mul_one]
  rw [hcfceq, hBeq]
  calc
    U * Df * Uᴴ * (U * C * Uᴴ)
      = U * Df * (Uᴴ * U) * C * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Df * C) * Uᴴ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (C * Df) * Uᴴ := by rw [hDfC]
    _ = U * C * (Uᴴ * U) * Df * Uᴴ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * C * Uᴴ * (U * Df * Uᴴ) := by simp only [Matrix.mul_assoc]

lemma matRpow_zero_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) : matRpow A 0 = 1 := by
  rw [matRpow_spectral_eq hA.isHermitian]
  have hd : Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ (0 : ℝ)) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hd, Matrix.mul_one, unitary_mul_conjTranspose]

lemma matRpow_add_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (r s : ℝ) :
    matRpow A r * matRpow A s = matRpow A (r + s) := by
  rw [matRpow_spectral_eq hA.isHermitian r, matRpow_spectral_eq hA.isHermitian s,
    matRpow_spectral_eq hA.isHermitian (r + s)]
  set U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU2 : Uᴴ * U = 1 := unitary_conjTranspose_mul hA.isHermitian.eigenvectorUnitary
  calc
    U * Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ r) * Uᴴ *
      (U * Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ s) * Uᴴ)
      = U * (Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ r) *
          (Uᴴ * U) *
          Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ s)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ r) *
          Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ s)) * Uᴴ := by
          rw [hU2, Matrix.mul_one]
    _ = U * Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ (r + s)) * Uᴴ := by
          congr 2; ext i j
          by_cases h : i = j
          · subst h
            simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply]
            rw [← Complex.ofReal_mul, ← Real.rpow_add (hA.eigenvalues_pos i)]
          · simp [h]

lemma matRpow_mul_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (r s : ℝ) :
    matRpow (matRpow A r) s = matRpow A (r * s) := by
  have hd_h : (Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ r)).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [matRpow_spectral_eq hA.isHermitian r, matRpow_spectral_eq hA.isHermitian (r * s)]
  rw [matRpow_conj_unitary hA.isHermitian.eigenvectorUnitary hd_h, matRpow_diagonal]
  congr 2; ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    rw [← Real.rpow_mul (hA.eigenvalues_pos i).le]
  · simp [h]

lemma matRpow_mul_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {r s : ℝ}
    (_hr : 0 < r) (_hs : 0 < s) :
    matRpow (matRpow A r) s = matRpow A (r * s) := by
  have hd_h : (Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ r)).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [matRpow_spectral_eq hA.isHermitian r, matRpow_spectral_eq hA.isHermitian (r * s)]
  rw [matRpow_conj_unitary hA.isHermitian.eigenvectorUnitary hd_h, matRpow_diagonal]
  congr 2; ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    rw [← Real.rpow_mul (hA.eigenvalues_nonneg i)]
  · simp [h]

lemma smul_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (a : ι → ℝ) (c : ℝ) :
    c • (U * Matrix.diagonal (Complex.ofReal ∘ a) * Uᴴ) =
      U * Matrix.diagonal (Complex.ofReal ∘ fun i => c * a i) * Uᴴ := by
  have hdiag : c • Matrix.diagonal (Complex.ofReal ∘ a) =
      Matrix.diagonal (Complex.ofReal ∘ fun i => c * a i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.smul_apply, Matrix.diagonal_apply_eq, Complex.real_smul]
    · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ h]
  rw [← hdiag, Matrix.mul_smul, Matrix.smul_mul]

lemma matRpow_smul_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    matRpow (c • A) r = (c ^ r) • matRpow A r := by
  have hd_h : (Matrix.diagonal (Complex.ofReal ∘ fun i => c * hA.isHermitian.eigenvalues i)).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have h1 : c • A = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ fun i => c * hA.isHermitian.eigenvalues i) *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    exact smul_unitary_diag _ _ _
  rw [h1, matRpow_conj_unitary _ hd_h, matRpow_diagonal, matRpow_spectral_eq hA.isHermitian,
    smul_unitary_diag]
  congr 2; ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    rw [Real.mul_rpow hc.le (hA.eigenvalues_pos i).le]
  · simp [Matrix.diagonal_apply_ne _ h]

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma matRpow_le_matRpow {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hAB : (B - A).PosSemidef)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (matRpow B θ - matRpow A θ).PosSemidef := by
  have hB : B.PosSemidef := by
    have hEq : B = A + (B - A) := by abel
    rw [hEq]; exact hA.add hAB
  have hle : A ≤ B := Matrix.le_iff.mpr hAB
  have hA0 : (0 : Matrix ι ι ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hB0 : (0 : Matrix ι ι ℂ) ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  have hrpow : A ^ θ ≤ B ^ θ := CFC.rpow_le_rpow ⟨hθ0, hθ1⟩ hle
  rw [CFC.rpow_eq_cfc_real hA0, CFC.rpow_eq_cfc_real hB0] at hrpow
  exact Matrix.le_iff.mp hrpow

lemma posDef_conj_matRpow {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (r : ℝ) :
    (matRpow B r * A * matRpow B r).PosDef := by
  have hunit : IsUnit (matRpow B r) := by
    refine ⟨⟨matRpow B r, matRpow B (-r), ?_, ?_⟩, rfl⟩
    · rw [matRpow_add_posDef hB, add_neg_cancel, matRpow_zero_posDef hB]
    · rw [matRpow_add_posDef hB, neg_add_cancel, matRpow_zero_posDef hB]
  have hstar : (matRpow B r)ᴴ = matRpow B r := (matRpow_isHermitian hB.isHermitian r).eq
  have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr hA
  simpa [Matrix.star_eq_conjTranspose, hstar] using h

/-- Core maximum-eigenvalue bound for `Y_r = Q^{r/2} P^r Q^{r/2}`:
if `Y_s <= M * I` in Loewner order (`M > 0`), then `Y_r <= M^{r/s} * I` for `0 < r <= s`. -/
lemma alt_maxEig_loewner {P Q : Matrix ι ι ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {r s M : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hM : 0 < M)
    (hbound : (M • (1 : Matrix ι ι ℂ) - matRpow Q (s / 2) * matRpow P s * matRpow Q (s / 2)).PosSemidef) :
    ((M ^ (r / s)) • (1 : Matrix ι ι ℂ) - matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2)).PosSemidef := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  have hQms_herm : (matRpow Q (-s / 2)).IsHermitian := matRpow_isHermitian hQ.isHermitian _
  have hQr_herm : (matRpow Q (r / 2)).IsHermitian := matRpow_isHermitian hQ.isHermitian _
  have h1 : (M • matRpow Q (-s) - matRpow P s).PosSemidef := by
    have hc := hbound.mul_mul_conjTranspose_same (matRpow Q (-s / 2))
    rw [hQms_herm.eq] at hc
    have hEq : matRpow Q (-s / 2) *
        (M • (1 : Matrix ι ι ℂ) - matRpow Q (s / 2) * matRpow P s * matRpow Q (s / 2)) *
        matRpow Q (-s / 2) = M • matRpow Q (-s) - matRpow P s := by
      have hmul1 : matRpow Q (-s / 2) * matRpow Q (-s / 2) = matRpow Q (-s) := by
        rw [matRpow_add_posDef hQ]; congr 1; ring
      have hmul2 : matRpow Q (-s / 2) * matRpow Q (s / 2) = 1 := by
        rw [matRpow_add_posDef hQ, show -s / 2 + s / 2 = 0 by ring, matRpow_zero_posDef hQ]
      have hmul3 : matRpow Q (s / 2) * matRpow Q (-s / 2) = 1 := by
        rw [matRpow_add_posDef hQ, show s / 2 + -s / 2 = 0 by ring, matRpow_zero_posDef hQ]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hmul1]
      congr 1
      calc
        matRpow Q (-s / 2) * (matRpow Q (s / 2) * matRpow P s * matRpow Q (s / 2)) * matRpow Q (-s / 2)
          = (matRpow Q (-s / 2) * matRpow Q (s / 2)) * matRpow P s *
              (matRpow Q (s / 2) * matRpow Q (-s / 2)) := by simp only [Matrix.mul_assoc]
        _ = matRpow P s := by rw [hmul2, hmul3, Matrix.one_mul, Matrix.mul_one]
    rwa [hEq] at hc
  have h2 : ((M ^ (r / s)) • matRpow Q (-r) - matRpow P r).PosSemidef := by
    have hθ0 : 0 ≤ r / s := div_nonneg hr.le hs.le
    have hθ1 : r / s ≤ 1 := (div_le_one hs).mpr hrs
    have hmono := matRpow_le_matRpow (matRpow_posSemidef hP.posSemidef s) h1 hθ0 hθ1
    rw [matRpow_smul_posDef (matRpow_posDef hQ (-s)) hM, matRpow_mul_posDef hQ,
      matRpow_mul_posDef hP] at hmono
    have he1 : -s * (r / s) = -r := by field_simp [hs.ne']
    have he2 : s * (r / s) = r := by field_simp [hs.ne']
    rwa [he1, he2] at hmono
  have hc2 := h2.mul_mul_conjTranspose_same (matRpow Q (r / 2))
  rw [hQr_herm.eq] at hc2
  have hEq2 : matRpow Q (r / 2) * ((M ^ (r / s)) • matRpow Q (-r) - matRpow P r) * matRpow Q (r / 2) =
      (M ^ (r / s)) • (1 : Matrix ι ι ℂ) - matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2) := by
    have hmul : matRpow Q (r / 2) * matRpow Q (-r) * matRpow Q (r / 2) = 1 := by
      rw [matRpow_add_posDef hQ, matRpow_add_posDef hQ,
        show r / 2 + -r + r / 2 = 0 by ring, matRpow_zero_posDef hQ]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmul]
  rwa [hEq2] at hc2

end PosDefRpow

/-! ### Compound matrices `⋀^k M` and Cauchy-Binet identity -/

section Compound

/-- Index type for `k`-element subsets of `Fin d`. -/
abbrev SubCard (d k : ℕ) := {S : Finset (Fin d) // S.card = k}

/-- The `k`-th compound matrix of a `d × d` complex matrix `M`, whose `(s, t)` entry
is the `k × k` minor of `M` on sorted rows `s` and sorted columns `t`. -/
def compound {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (SubCard d k) (SubCard d k) ℂ :=
  fun s t => (M.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det

lemma orderEmbOfFin_image_eq {d k : ℕ} (s : SubCard d k) :
    Finset.univ.image (s.1.orderEmbOfFin s.2) = s.1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem s.1 s.2 i
  · intro hx
    have hmem : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact hmem

lemma exists_not_mem_of_ne_subCard {d k : ℕ} {s t : SubCard d k} (hne : s ≠ t) :
    ∃ i : Fin k, (s.1.orderEmbOfFin s.2 i) ∉ t.1 := by
  have hsub : ¬ s.1 ⊆ t.1 := by
    intro h
    apply hne
    exact Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [s.2, t.2]))
  rw [Finset.not_subset] at hsub
  obtain ⟨x, hxs, hxt⟩ := hsub
  have hmem : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
    rw [Finset.range_orderEmbOfFin]; exact hxs
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi.symm ▸ hxt⟩

lemma compound_one {d : ℕ} (k : ℕ) :
    compound k (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext s t
  unfold compound
  by_cases hst : s = t
  · subst hst
    rw [Matrix.one_apply_eq]
    have hsub : (1 : Matrix (Fin d) (Fin d) ℂ).submatrix
        (s.1.orderEmbOfFin s.2) (s.1.orderEmbOfFin s.2) = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.one_apply,
        (s.1.orderEmbOfFin s.2).injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · rw [Matrix.one_apply_ne hst]
    obtain ⟨i, hi⟩ := exists_not_mem_of_ne_subCard hst
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.submatrix_apply]
    have hne : s.1.orderEmbOfFin s.2 i ≠ t.1.orderEmbOfFin t.2 j := fun h =>
      hi (h ▸ Finset.orderEmbOfFin_mem t.1 t.2 j)
    exact Matrix.one_apply_ne hne

lemma compound_conjTranspose {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    (compound k M)ᴴ = compound k Mᴴ := by
  ext s t
  simp only [Matrix.conjTranspose_apply, compound, ← Matrix.det_conjTranspose]
  congr 1

lemma compound_diagonal {d : ℕ} (k : ℕ) (v : Fin d → ℂ) :
    compound k (Matrix.diagonal v) = Matrix.diagonal (fun s : SubCard d k => ∏ x ∈ s.1, v x) := by
  ext s t
  unfold compound
  by_cases hst : s = t
  · subst hst
    rw [Matrix.diagonal_apply_eq]
    have hsub : (Matrix.diagonal v).submatrix
        (s.1.orderEmbOfFin s.2) (s.1.orderEmbOfFin s.2) =
        Matrix.diagonal (fun i => v (s.1.orderEmbOfFin s.2 i)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply,
        (s.1.orderEmbOfFin s.2).injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
    conv_rhs => rw [← orderEmbOfFin_image_eq s]
    rw [Finset.prod_image (fun a _ b _ h => (s.1.orderEmbOfFin s.2).injective h)]
  · rw [Matrix.diagonal_apply_ne _ hst]
    obtain ⟨i, hi⟩ := exists_not_mem_of_ne_subCard hst
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.submatrix_apply]
    have hne : s.1.orderEmbOfFin s.2 i ≠ t.1.orderEmbOfFin t.2 j := fun h =>
      hi (h ▸ Finset.orderEmbOfFin_mem t.1 t.2 j)
    exact Matrix.diagonal_apply_ne _ hne

/-- **Cauchy-Binet identity**: `compound k (A * B) = compound k A * compound k B`. -/
lemma compound_mul {d : ℕ} (k : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    compound k (A * B) = compound k A * compound k B := by
  classical
  ext s t
  simp only [compound, Matrix.mul_apply]
  set es := s.1.orderEmbOfFin s.2
  set et := t.1.orderEmbOfFin t.2
  have hexp : ((A * B).submatrix es et).det =
      ∑ f : Fin k → Fin d, (∏ i : Fin k, B (f i) (et i)) * (A.submatrix es f).det := by
    rw [Matrix.det_apply]
    have hstep : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, ((A * B).submatrix es et) (σ i) i =
        ∑ f : Fin k → Fin d, (∏ i : Fin k, B (f i) (et i)) * (∏ i : Fin k, A (es (σ i)) (f i)) := by
      intro σ
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => mul_comm _ _
    simp_rw [hstep, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hexp]
  have hfilt : ∑ f : Fin k → Fin d, (∏ i : Fin k, B (f i) (et i)) * (A.submatrix es f).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => Function.Injective f),
        (∏ i : Fin k, B (f i) (et i)) * (A.submatrix es f).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hnot : ∃ i j : Fin k, f i = f j ∧ i ≠ j := by
      by_contra h
      push Not at h
      exact hf fun i j hij => by_contra fun hne => hne (h i j hij)
    obtain ⟨i, j, hfi, hij⟩ := hnot
    have hdet0 : (A.submatrix es f).det = 0 :=
      Matrix.det_zero_of_column_eq hij fun r => by simp [Matrix.submatrix_apply, hfi]
    rw [hdet0, mul_zero]
  rw [hfilt]
  have hbij : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => Function.Injective f),
        (∏ i : Fin k, B (f i) (et i)) * (A.submatrix es f).det =
      ∑ p : SubCard d k × Equiv.Perm (Fin k),
        (∏ i : Fin k, B (p.1.1.orderEmbOfFin p.1.2 (p.2 i)) (et i)) *
          (A.submatrix es (fun i => p.1.1.orderEmbOfFin p.1.2 (p.2 i))).det := by
    symm
    refine Finset.sum_bij (fun (p : SubCard d k × Equiv.Perm (Fin k)) _ =>
        fun i => p.1.1.orderEmbOfFin p.1.2 (p.2 i))
      (fun p _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective)
      (fun p₁ _ p₂ _ h => by
        have himg : p₁.1.1 = p₂.1.1 := by
          have h1 : Finset.univ.image (fun i => p₁.1.1.orderEmbOfFin p₁.1.2 (p₁.2 i)) = p₁.1.1 := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ _
            · intro hx
              have hm : x ∈ Set.range (p₁.1.1.orderEmbOfFin p₁.1.2) := by
                rw [Finset.range_orderEmbOfFin]; exact hx
              obtain ⟨j, rfl⟩ := hm
              exact ⟨p₁.2.symm j, by simp⟩
          have h2 : Finset.univ.image (fun i => p₂.1.1.orderEmbOfFin p₂.1.2 (p₂.2 i)) = p₂.1.1 := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ _
            · intro hx
              have hm : x ∈ Set.range (p₂.1.1.orderEmbOfFin p₂.1.2) := by
                rw [Finset.range_orderEmbOfFin]; exact hx
              obtain ⟨j, rfl⟩ := hm
              exact ⟨p₂.2.symm j, by simp⟩
          rw [← h1, ← h2, h]
        have hr : p₁.1 = p₂.1 := Subtype.ext himg
        rcases p₁ with ⟨r₁, τ₁⟩
        rcases p₂ with ⟨r₂, τ₂⟩
        dsimp only at hr h
        subst hr
        congr 1
        apply Equiv.ext
        intro i
        exact (r₁.1.orderEmbOfFin r₁.2).injective (congr_fun h i))
      (fun f hf => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        set R : Finset (Fin d) := Finset.univ.image f
        have hRcard : R.card = k := by
          rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
        let r : SubCard d k := ⟨R, hRcard⟩
        have hmem : ∀ i : Fin k, ∃ j : Fin k, r.1.orderEmbOfFin r.2 j = f i := fun i => by
          have : f i ∈ Set.range (r.1.orderEmbOfFin r.2) := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)
          exact this
        let τfun : Fin k → Fin k := fun i => Classical.choose (hmem i)
        have hτspec : ∀ i, r.1.orderEmbOfFin r.2 (τfun i) = f i := fun i =>
          Classical.choose_spec (hmem i)
        have hτinj : Function.Injective τfun := fun i j hij =>
          hf (by rw [← hτspec i, ← hτspec j, hij])
        let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτinj)
        refine ⟨(r, τ), Finset.mem_univ _, funext fun i => hτspec i⟩)
      (fun _ _ => rfl)
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  set er := r.1.orderEmbOfFin r.2
  have hperm : ∀ τ : Equiv.Perm (Fin k),
      (A.submatrix es (fun i => er (τ i))).det = (Equiv.Perm.sign τ : ℤ) * (A.submatrix es er).det := by
    intro τ
    have hsub : A.submatrix es (fun i => er (τ i)) = (A.submatrix es er).submatrix id τ := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute']
  conv_rhs => rw [Matrix.det_apply (B.submatrix er et)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hperm τ]
  simp only [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
  ring

lemma compound_unitary {d : ℕ} (k : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    compound k (U : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (SubCard d k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, compound_conjTranspose, ← compound_mul,
    unitary_conjTranspose_mul U, compound_one]

lemma finset_prod_rpow {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∏ x ∈ s, f x) ^ r = ∏ x ∈ s, (f x) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

/-- `compound k` commutes with real powers of positive definite matrices. -/
lemma compound_matRpow {d : ℕ} (k : ℕ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (r : ℝ) :
    compound k (matRpow A r) = matRpow (compound k A) r := by
  set U := hA.isHermitian.eigenvectorUnitary
  let Uk : Matrix.unitaryGroup (SubCard d k) ℂ := ⟨compound k (U : Matrix (Fin d) (Fin d) ℂ),
    compound_unitary k U⟩
  have hd_h : (Matrix.diagonal (Complex.ofReal ∘ fun s : SubCard d k =>
      ∏ i ∈ s.1, hA.isHermitian.eigenvalues i)).IsHermitian := by
    ext s t; by_cases h : s = t
    · subst h; simp
    · simp [h, Ne.symm h]
  have hA_comp : compound k A = (Uk : Matrix _ _ ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ fun s : SubCard d k => ∏ i ∈ s.1, hA.isHermitian.eigenvalues i) *
      (Uk : Matrix _ _ ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    rw [compound_mul, compound_mul, compound_diagonal, ← compound_conjTranspose]
    congr 2; ext s t
    by_cases h : s = t
    · subst h; simp [Function.comp_def, Complex.ofReal_prod]
    · simp [h]
  rw [hA_comp, matRpow_conj_unitary Uk hd_h, matRpow_diagonal]
  rw [matRpow_spectral_eq hA.isHermitian r, compound_mul, compound_mul, compound_diagonal,
    ← compound_conjTranspose]
  congr 2; ext s t
  by_cases h : s = t
  · subst h
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    rw [finset_prod_rpow _ _ _ (fun i _ => (hA.eigenvalues_pos i).le), Complex.ofReal_prod]
  · simp [h]

lemma compound_posDef {d : ℕ} (k : ℕ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    (compound k A).PosDef := by
  set U := hA.isHermitian.eigenvectorUnitary
  let Uk : Matrix.unitaryGroup (SubCard d k) ℂ := ⟨compound k (U : Matrix (Fin d) (Fin d) ℂ),
    compound_unitary k U⟩
  have hA_comp : compound k A = (Uk : Matrix _ _ ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ fun s : SubCard d k => ∏ i ∈ s.1, hA.isHermitian.eigenvalues i) *
      (Uk : Matrix _ _ ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    rw [compound_mul, compound_mul, compound_diagonal, ← compound_conjTranspose]
    congr 2; ext s t
    by_cases h : s = t
    · subst h; simp [Function.comp_def, Complex.ofReal_prod]
    · simp [h]
  rw [hA_comp]
  have hd : (Matrix.diagonal (Complex.ofReal ∘ fun s : SubCard d k =>
      ∏ i ∈ s.1, hA.isHermitian.eigenvalues i)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro s
    simp only [Function.comp_apply]
    exact Complex.zero_lt_real.mpr (Finset.prod_pos fun i _ => hA.eigenvalues_pos i)
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := Uk))).mpr hd

end Compound

/-! ### Weyl weak log-majorization and Lemma 8.1 (Araki-Lieb-Thirring monotonicity) -/

section ALT

/-- Helper: a strictly increasing map `Fin k → Fin d` satisfies `j.1 ≤ (e j).1`. -/
lemma strictMono_fin_le {d k : ℕ} {e : Fin k → Fin d} (he : StrictMono e) (j : Fin k) :
    j.1 ≤ (e j).1 := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm' : m < k := Nat.lt_of_succ_lt hm
    have h1 : m ≤ (e ⟨m, hm'⟩).1 := ih hm'
    have h2 : (e ⟨m, hm'⟩).1 < (e ⟨m + 1, hm⟩).1 := he (by simp [Fin.lt_def])
    show m + 1 ≤ (e ⟨m + 1, hm⟩).1
    omega

/-- Any `k`-subset product of positive reals is at most the product of the `k` largest entries
of an antitone rearrangement. -/
lemma prod_subCard_le_top {d k : ℕ} (hk : k ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (e : Equiv.Perm (Fin d)) (hanti : Antitone (a ∘ e)) (s : SubCard d k) :
    ∏ i ∈ s.1, a i ≤ ∏ j : Fin k, a (e ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  let t : Finset (Fin d) := s.1.map e.symm.toEmbedding
  have htcard : t.card = k := by rw [Finset.card_map, s.2]
  have hprod_eq : ∏ i ∈ s.1, a i = ∏ j : Fin k, a (e (t.orderEmbOfFin htcard j)) := by
    have himg : Finset.univ.image (fun j : Fin k => e (t.orderEmbOfFin htcard j)) = s.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        have hm := Finset.orderEmbOfFin_mem t htcard j
        simp only [t, Finset.mem_map, Equiv.coe_toEmbedding] at hm
        obtain ⟨y, hy, hyx⟩ := hm
        have hy_eq : e (t.orderEmbOfFin htcard j) = y := by rw [← hyx, Equiv.apply_symm_apply]
        rwa [hy_eq]
      · intro hx
        have hmt : e.symm x ∈ t := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        have hmr : e.symm x ∈ Set.range (t.orderEmbOfFin htcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hmt
        obtain ⟨j, hj⟩ := hmr
        exact ⟨j, by rw [hj, Equiv.apply_symm_apply]⟩
    rw [← himg, Finset.prod_image]
    intro j₁ _ j₂ _ h
    exact (t.orderEmbOfFin htcard).injective (e.injective h)
  rw [hprod_eq]
  refine Finset.prod_le_prod₀ (fun j _ => (ha _).le) fun j _ => ?_
  have hle : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin d) ≤ t.orderEmbOfFin htcard j :=
    strictMono_fin_le (t.orderEmbOfFin htcard).strictMono j
  exact hanti hle

/-- Elementary downward-closed initial segment lemma on `Fin d`. -/
lemma filter_antitone_eq_lt_card {d : ℕ} {l : Fin d → ℝ} (hl : Antitone l) (t : ℝ) :
    Finset.univ.filter (fun i : Fin d => t ≤ l i) =
      Finset.univ.filter (fun i : Fin d => i.1 < (Finset.univ.filter (fun i : Fin d => t ≤ l i)).card) := by
  set S := Finset.univ.filter (fun i : Fin d => t ≤ l i)
  have hdown : ∀ i j : Fin d, i ≤ j → j ∈ S → i ∈ S := fun i j hij hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans (hl hij)
  have hsub : Finset.univ.filter (fun i : Fin d => i.1 < S.card) ⊆ S := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hnot
    have hSsub : S ⊆ Finset.univ.filter (fun j : Fin d => j.1 < i.1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      exact hnot (hdown i j (Fin.le_def.mpr (not_lt.mp hge)) hj)
    have hcard_le := Finset.card_le_card hSsub
    have hcard_lt : (Finset.univ.filter (fun j : Fin d => j.1 < i.1)).card = i.1 := by
      have heq : (Finset.univ.filter (fun j : Fin d => j.1 < i.1)) =
          Finset.univ.image (fun m : Fin i.1 => (⟨m.1, lt_trans m.2 i.2⟩ : Fin d)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
        · rintro ⟨m, rfl⟩; exact m.2
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)),
        Finset.card_fin]
    omega
  have hcard_eq : (Finset.univ.filter (fun i : Fin d => i.1 < S.card)).card = S.card := by
    have hle : S.card ≤ d := by simpa using Finset.card_le_univ S
    have heq : (Finset.univ.filter (fun i : Fin d => i.1 < S.card)) =
        Finset.univ.image (fun m : Fin S.card => (⟨m.1, lt_of_lt_of_le m.2 hle⟩ : Fin d)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
      · rintro ⟨m, rfl⟩; exact m.2
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)),
      Finset.card_fin]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])).symm

/-- Weyl weak majorization implies `∑ exp (l_i) ≤ ∑ exp (l'_i)`. -/
lemma sum_exp_le_of_weak_majorization {d : ℕ} {l l' : Fin d → ℝ}
    (hl : Antitone l)
    (hmaj : ∀ k : ℕ, k ≤ d →
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k), l i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k), l' i) :
    ∑ i : Fin d, Real.exp (l i) ≤ ∑ i : Fin d, Real.exp (l' i) := by
  have hmax_le : ∀ t : ℝ, ∑ i : Fin d, max (l i - t) 0 ≤ ∑ i : Fin d, max (l' i - t) 0 := by
    intro t
    set S := Finset.univ.filter (fun i : Fin d => t ≤ l i)
    have hS : S = Finset.univ.filter (fun i : Fin d => i.1 < S.card) :=
      filter_antitone_eq_lt_card hl t
    have hL : ∑ i : Fin d, max (l i - t) 0 = ∑ i ∈ S, (l i - t) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => t ≤ l i)]
      have h1 : ∑ i ∈ S, max (l i - t) 0 = ∑ i ∈ S, (l i - t) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact max_eq_left (sub_nonneg.mpr hi)
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ t ≤ l i), max (l i - t) 0 = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          exact max_eq_right (sub_nonpos.mpr hi.le)
      rw [h1, h2, add_zero]
    rw [hL, Finset.sum_sub_distrib, hS]
    have hScard : S.card ≤ d := by simpa using Finset.card_le_univ S
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < S.card), l i -
        ∑ _i ∈ Finset.univ.filter (fun i : Fin d => i.1 < S.card), t
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < S.card), l' i -
          ∑ _i ∈ Finset.univ.filter (fun i : Fin d => i.1 < S.card), t :=
          sub_le_sub_right (hmaj S.card hScard) _
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < S.card), (l' i - t) :=
          (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < S.card), max (l' i - t) 0 :=
          Finset.sum_le_sum fun i _ => le_max_left _ _
      _ ≤ ∑ i : Fin d, max (l' i - t) 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun i => le_max_right _ _
  have hint_u : ∀ M L u : ℝ, M ≤ u → u ≤ L →
      ∫ t in M..L, max (u - t) 0 * Real.exp t = Real.exp u - (u - M + 1) * Real.exp M := by
    intro M L u hMu huL
    have hcont : Continuous (fun t : ℝ => max (u - t) 0 * Real.exp t) :=
      ((continuous_const.sub continuous_id).max continuous_const).mul Real.continuous_exp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable M u) (hcont.intervalIntegrable u L)]
    have hpart2 : ∫ t in u..L, max (u - t) 0 * Real.exp t = 0 := by
      have h0 : ∀ t ∈ uIcc u L, max (u - t) 0 * Real.exp t = 0 := fun t ht => by
        rw [uIcc_of_le huL] at ht
        rw [max_eq_right (sub_nonpos.mpr ht.1), zero_mul]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hpart1 : ∫ t in M..u, max (u - t) 0 * Real.exp t =
        Real.exp u - (u - M + 1) * Real.exp M := by
      have hcongr : ∀ t ∈ uIcc M u, max (u - t) 0 * Real.exp t = (u - t) * Real.exp t := fun t ht => by
        rw [uIcc_of_le hMu] at ht
        rw [max_eq_left (sub_nonneg.mpr ht.2)]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ t ∈ uIcc M u,
          HasDerivAt (fun x : ℝ => (u - x + 1) * Real.exp x) ((u - t) * Real.exp t) t := fun t _ => by
        have h1 : HasDerivAt (fun x : ℝ => u - x + 1) (-1) t := by
          have hd0 := ((hasDerivAt_const t u).sub (hasDerivAt_id t)).add (hasDerivAt_const t (1 : ℝ))
          convert hd0 using 1
          · funext x; simp
          · ring
        have hd := h1.mul (Real.hasDerivAt_exp t)
        convert hd using 1; ring
      have hint' : IntervalIntegrable (fun t : ℝ => (u - t) * Real.exp t) volume M u :=
        ((continuous_const.sub continuous_id).mul Real.continuous_exp).intervalIntegrable M u
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
      ring
    rw [hpart1, hpart2, add_zero]
  cases d with
  | zero => simp
  | succ d' =>
    let M₀ : ℝ := min (Finset.univ.inf' Finset.univ_nonempty l) (Finset.univ.inf' Finset.univ_nonempty l')
    let L : ℝ := max (Finset.univ.sup' Finset.univ_nonempty l) (Finset.univ.sup' Finset.univ_nonempty l')
    have hML : M₀ ≤ L := by
      have h1 : M₀ ≤ l ⟨0, Nat.zero_lt_succ d'⟩ :=
        (min_le_left _ _).trans (Finset.inf'_le l (Finset.mem_univ _))
      have h2 : l ⟨0, Nat.zero_lt_succ d'⟩ ≤ L :=
        (Finset.le_sup' l (Finset.mem_univ _)).trans (le_max_left _ _)
      exact h1.trans h2
    have hM_ineq : ∀ M : ℝ, M ≤ M₀ →
        ∑ i : Fin (d' + 1), (Real.exp (l i) - (l i - M + 1) * Real.exp M) ≤
        ∑ i : Fin (d' + 1), (Real.exp (l' i) - (l' i - M + 1) * Real.exp M) := by
      intro M hM
      have hML' : M ≤ L := hM.trans hML
      have hl_mem : ∀ i : Fin (d' + 1), M ≤ l i ∧ l i ≤ L := fun i =>
        ⟨hM.trans ((min_le_left _ _).trans (Finset.inf'_le l (Finset.mem_univ i))),
         (Finset.le_sup' l (Finset.mem_univ i)).trans (le_max_left _ _)⟩
      have hl'_mem : ∀ i : Fin (d' + 1), M ≤ l' i ∧ l' i ≤ L := fun i =>
        ⟨hM.trans ((min_le_right _ _).trans (Finset.inf'_le l' (Finset.mem_univ i))),
         (Finset.le_sup' l' (Finset.mem_univ i)).trans (le_max_right _ _)⟩
      have hL_eq : ∑ i : Fin (d' + 1), (Real.exp (l i) - (l i - M + 1) * Real.exp M) =
          ∫ t in M..L, (∑ i : Fin (d' + 1), max (l i - t) 0) * Real.exp t := by
        simp_rw [Finset.sum_mul]
        rw [intervalIntegral_finset_sum (f := fun i t => max (l i - t) 0 * Real.exp t) Finset.univ fun i _ =>
          (((continuous_const.sub continuous_id).max continuous_const).mul Real.continuous_exp).intervalIntegrable M L]
        exact Finset.sum_congr rfl fun i _ => (hint_u M L (l i) (hl_mem i).1 (hl_mem i).2).symm
      have hR_eq : ∑ i : Fin (d' + 1), (Real.exp (l' i) - (l' i - M + 1) * Real.exp M) =
          ∫ t in M..L, (∑ i : Fin (d' + 1), max (l' i - t) 0) * Real.exp t := by
        simp_rw [Finset.sum_mul]
        rw [intervalIntegral_finset_sum (f := fun i t => max (l' i - t) 0 * Real.exp t) Finset.univ fun i _ =>
          (((continuous_const.sub continuous_id).max continuous_const).mul Real.continuous_exp).intervalIntegrable M L]
        exact Finset.sum_congr rfl fun i _ => (hint_u M L (l' i) (hl'_mem i).1 (hl'_mem i).2).symm
      rw [hL_eq, hR_eq]
      refine intervalIntegral.integral_mono_on hML' ?_ ?_ fun t _ =>
        mul_le_mul_of_nonneg_right (hmax_le t) (Real.exp_pos t).le
      · exact ((continuous_finsetSum _ fun i _ =>
          (continuous_const.sub continuous_id).max continuous_const).mul Real.continuous_exp).intervalIntegrable M L
      · exact ((continuous_finsetSum _ fun i _ =>
          (continuous_const.sub continuous_id).max continuous_const).mul Real.continuous_exp).intervalIntegrable M L
    have hlim_term : ∀ u : ℝ,
        Tendsto (fun M : ℝ => Real.exp u - (u - M + 1) * Real.exp M) atBot (𝓝 (Real.exp u)) := by
      intro u
      have hexp0 : Tendsto (fun M : ℝ => Real.exp M) atBot (𝓝 0) := Real.tendsto_exp_atBot
      have hMexp0 : Tendsto (fun M : ℝ => (-M) * Real.exp M) atBot (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h2 := h1.comp tendsto_neg_atBot_atTop
        simpa [Function.comp_def] using h2
      have hrew : (fun M : ℝ => Real.exp u - (u - M + 1) * Real.exp M) =
          fun M : ℝ => Real.exp u - ((u + 1) * Real.exp M + (-M) * Real.exp M) := by
        funext M; ring
      rw [hrew]
      simpa using tendsto_const_nhds.sub ((hexp0.const_mul (u + 1)).add hMexp0)
    have hLlim : Tendsto (fun M : ℝ => ∑ i : Fin (d' + 1), (Real.exp (l i) - (l i - M + 1) * Real.exp M))
        atBot (𝓝 (∑ i : Fin (d' + 1), Real.exp (l i))) :=
      tendsto_finsetSum _ fun i _ => hlim_term (l i)
    have hRlim : Tendsto (fun M : ℝ => ∑ i : Fin (d' + 1), (Real.exp (l' i) - (l' i - M + 1) * Real.exp M))
        atBot (𝓝 (∑ i : Fin (d' + 1), Real.exp (l' i))) :=
      tendsto_finsetSum _ fun i _ => hlim_term (l' i)
    exact le_of_tendsto_of_tendsto hLlim hRlim (eventually_le_atBot M₀ |>.mono hM_ineq)

/-- Helper: if `Y = U * diag(v) * Uᴴ` with unitary `U` and `v i ≤ M` for all `i`, then `M • 1 - Y` is PSD. -/
lemma scalar_sub_unitary_diag_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (v : α → ℝ) (M : ℝ) (hv : ∀ i, v i ≤ M) :
    (M • (1 : Matrix α α ℂ) -
      (U : Matrix α α ℂ) * Matrix.diagonal (Complex.ofReal ∘ v) * (U : Matrix α α ℂ)ᴴ).PosSemidef := by
  have h1 : M • (1 : Matrix α α ℂ) =
      (U : Matrix α α ℂ) * Matrix.diagonal (Complex.ofReal ∘ fun _ : α => M) * (U : Matrix α α ℂ)ᴴ := by
    have hd : Matrix.diagonal (Complex.ofReal ∘ fun _ : α => M) = M • (1 : Matrix α α ℂ) := by
      ext i j; by_cases h : i = j
      · subst h; simp [Complex.real_smul]
      · simp [h]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose]
  have hdiff : M • (1 : Matrix α α ℂ) -
      (U : Matrix α α ℂ) * Matrix.diagonal (Complex.ofReal ∘ v) * (U : Matrix α α ℂ)ᴴ =
      (U : Matrix α α ℂ) * Matrix.diagonal (Complex.ofReal ∘ fun i => M - v i) * (U : Matrix α α ℂ)ᴴ := by
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [Function.comp_def]
    · simp [h]
  rw [hdiff]
  have hd_psd : (Matrix.diagonal (Complex.ofReal ∘ fun i => M - v i)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; simp only [Function.comp_apply]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hv i))
  exact hd_psd.mul_mul_conjTranspose_same (U : Matrix α α ℂ)

/-- **Lemma 8.1 (Positive definite case on `Fin d`)**:
For `P, Q ≻ 0` on `Fin d` and `0 < r ≤ s`,
`Tr((Q^{r/2} P^r Q^{r/2})^{1/r}) ≤ Tr((Q^{s/2} P^s Q^{s/2})^{1/s})`. -/
lemma alt_trace_mono_posDef_fin {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (matRpow (matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2)) (1 / r)).trace.re ≤
    (matRpow (matRpow Q (s / 2) * matRpow P s * matRpow Q (s / 2)) (1 / s)).trace.re := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  set Yr := matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2)
  set Ys := matRpow Q (s / 2) * matRpow P s * matRpow Q (s / 2)
  have hYr : Yr.PosDef := posDef_conj_matRpow (matRpow_posDef hP r) hQ (r / 2)
  have hYs : Ys.PosDef := posDef_conj_matRpow (matRpow_posDef hP s) hQ (s / 2)
  let lamR : Fin d → ℝ := hYr.isHermitian.eigenvalues
  let lamS : Fin d → ℝ := hYs.isHermitian.eigenvalues
  have hlamR_pos : ∀ i, 0 < lamR i := fun i => hYr.eigenvalues_pos i
  have hlamS_pos : ∀ i, 0 < lamS i := fun i => hYs.eigenvalues_pos i
  let er : Equiv.Perm (Fin d) := Tuple.sort (fun i => -lamR i)
  let es : Equiv.Perm (Fin d) := Tuple.sort (fun i => -lamS i)
  have hanti_r : Antitone (lamR ∘ er) := fun i j hij => by
    have h := Tuple.monotone_sort (fun i => -lamR i) hij
    dsimp only [Function.comp_apply] at h ⊢; linarith
  have hanti_s : Antitone (lamS ∘ es) := fun i j hij => by
    have h := Tuple.monotone_sort (fun i => -lamS i) hij
    dsimp only [Function.comp_apply] at h ⊢; linarith
  let lr : Fin d → ℝ := fun i => (1 / r) * Real.log (lamR (er i))
  let ls : Fin d → ℝ := fun i => (1 / s) * Real.log (lamS (es i))
  have hanti_lr : Antitone lr := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (hlamR_pos _) (hanti_r hij)) (by positivity)
  have htr_eq : ∀ (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y.PosDef) (t : ℝ) (e : Equiv.Perm (Fin d)),
      (matRpow Y (1 / t)).trace.re =
        ∑ i : Fin d, Real.exp ((1 / t) * Real.log (hY.isHermitian.eigenvalues (e i))) := by
    intro Y hY t e
    rw [matRpow_spectral_eq hY.isHermitian, trace_conj_unitary, Matrix.trace_diagonal]
    simp only [Function.comp_apply, Complex.re_sum, Complex.ofReal_re]
    rw [← Equiv.sum_comp e (fun i => (hY.isHermitian.eigenvalues i) ^ (1 / t))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hY.eigenvalues_pos _), mul_comm]
  rw [htr_eq Yr hYr r er, htr_eq Ys hYs s es]
  refine sum_exp_le_of_weak_majorization hanti_lr fun k hk => ?_
  have hfilt_sum : ∀ f : Fin d → ℝ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k), f i =
      ∑ j : Fin k, f ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := fun f => by
    have heq : Finset.univ.filter (fun i : Fin d => i.1 < k) =
        Finset.univ.image (fun j : Fin k => (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin d)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    rw [heq, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))]
  rw [hfilt_sum lr, hfilt_sum ls]
  set Ms : ℝ := ∏ j : Fin k, lamS (es ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  have hMs : 0 < Ms := Finset.prod_pos fun j _ => hlamS_pos _
  have hcomp_Ys : compound k Ys =
      matRpow (compound k Q) (s / 2) * matRpow (compound k P) s * matRpow (compound k Q) (s / 2) := by
    simp only [Ys, compound_mul, compound_matRpow k hP, compound_matRpow k hQ]
  have hcomp_Yr : compound k Yr =
      matRpow (compound k Q) (r / 2) * matRpow (compound k P) r * matRpow (compound k Q) (r / 2) := by
    simp only [Yr, compound_mul, compound_matRpow k hP, compound_matRpow k hQ]
  have hbound_s : (Ms • (1 : Matrix (SubCard d k) (SubCard d k) ℂ) -
      matRpow (compound k Q) (s / 2) * matRpow (compound k P) s * matRpow (compound k Q) (s / 2)).PosSemidef := by
    rw [← hcomp_Ys]
    set Us := hYs.isHermitian.eigenvectorUnitary
    let Usk : Matrix.unitaryGroup (SubCard d k) ℂ :=
      ⟨compound k (Us : Matrix (Fin d) (Fin d) ℂ), compound_unitary k Us⟩
    have hYs_diag : compound k Ys = (Usk : Matrix (SubCard d k) (SubCard d k) ℂ) *
        Matrix.diagonal (Complex.ofReal ∘ fun S : SubCard d k => ∏ i ∈ S.1, lamS i) *
        (Usk : Matrix (SubCard d k) (SubCard d k) ℂ)ᴴ := by
      conv_lhs => rw [spectral_eq hYs.isHermitian]
      rw [compound_mul, compound_mul, compound_diagonal, ← compound_conjTranspose]
      congr 2; ext S T
      by_cases h : S = T
      · subst h; simp [lamS, Function.comp_def, Complex.ofReal_prod]
      · simp [h]
    rw [hYs_diag]
    exact scalar_sub_unitary_diag_posSemidef Usk (fun S : SubCard d k => ∏ i ∈ S.1, lamS i) Ms
      (fun S => prod_subCard_le_top hk hlamS_pos es hanti_s S)
  have hbound_r := alt_maxEig_loewner (compound_posDef k hP) (compound_posDef k hQ) hr hrs hMs hbound_s
  rw [← hcomp_Yr] at hbound_r
  set Ur := hYr.isHermitian.eigenvectorUnitary
  let Urk : Matrix.unitaryGroup (SubCard d k) ℂ :=
    ⟨compound k (Ur : Matrix (Fin d) (Fin d) ℂ), compound_unitary k Ur⟩
  have hYr_diag : compound k Yr = (Urk : Matrix _ _ ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ fun S : SubCard d k => ∏ i ∈ S.1, lamR i) *
      (Urk : Matrix _ _ ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hYr.isHermitian]
    rw [compound_mul, compound_mul, compound_diagonal, ← compound_conjTranspose]
    congr 2; ext S T
    by_cases h : S = T
    · subst h; simp [lamR, Function.comp_def, Complex.ofReal_prod]
    · simp [h]
  have hdiag_psd : (Matrix.diagonal (Complex.ofReal ∘ fun S : SubCard d k =>
      Ms ^ (r / s) - ∏ i ∈ S.1, lamR i)).PosSemidef := by
    have hc := hbound_r.mul_mul_conjTranspose_same (Urk : Matrix (SubCard d k) (SubCard d k) ℂ)ᴴ
    rw [Matrix.conjTranspose_conjTranspose] at hc
    have hEq : (Urk : Matrix _ _ ℂ)ᴴ *
        ((Ms ^ (r / s)) • (1 : Matrix (SubCard d k) (SubCard d k) ℂ) - compound k Yr) *
        (Urk : Matrix _ _ ℂ) =
        Matrix.diagonal (Complex.ofReal ∘ fun S : SubCard d k => Ms ^ (r / s) - ∏ i ∈ S.1, lamR i) := by
      rw [hYr_diag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        unitary_conjTranspose_mul Urk]
      have h2 : (Urk : Matrix _ _ ℂ)ᴴ *
          ((Urk : Matrix _ _ ℂ) * Matrix.diagonal (Complex.ofReal ∘ fun S : SubCard d k => ∏ i ∈ S.1, lamR i) *
            (Urk : Matrix _ _ ℂ)ᴴ) * (Urk : Matrix _ _ ℂ) =
          Matrix.diagonal (Complex.ofReal ∘ fun S : SubCard d k => ∏ i ∈ S.1, lamR i) := by
        calc
          (Urk : Matrix _ _ ℂ)ᴴ *
              ((Urk : Matrix _ _ ℂ) * Matrix.diagonal (Complex.ofReal ∘ fun S : SubCard d k => ∏ i ∈ S.1, lamR i) *
                (Urk : Matrix _ _ ℂ)ᴴ) * (Urk : Matrix _ _ ℂ)
            = ((Urk : Matrix _ _ ℂ)ᴴ * (Urk : Matrix _ _ ℂ)) *
                Matrix.diagonal (Complex.ofReal ∘ fun S : SubCard d k => ∏ i ∈ S.1, lamR i) *
                ((Urk : Matrix _ _ ℂ)ᴴ * (Urk : Matrix _ _ ℂ)) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (Complex.ofReal ∘ fun S : SubCard d k => ∏ i ∈ S.1, lamR i) := by
                rw [unitary_conjTranspose_mul Urk, Matrix.one_mul, Matrix.mul_one]
      rw [h2]
      ext S T
      by_cases h : S = T
      · subst h; simp [Complex.real_smul, Function.comp_def]
      · simp [h]
    rwa [hEq] at hc
  let Stop_set : Finset (Fin d) :=
    Finset.univ.image (fun j : Fin k => er ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  have hStop_card : Stop_set.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      simpa using congr_arg Fin.val (er.injective h))), Finset.card_fin]
  let Stop : SubCard d k := ⟨Stop_set, hStop_card⟩
  have hent := (Matrix.posSemidef_diagonal_iff.mp hdiag_psd) Stop
  simp only [Function.comp_apply] at hent
  have hprod_le : ∏ j : Fin k, lamR (er ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ≤ Ms ^ (r / s) := by
    have hle := sub_nonneg.mp (Complex.zero_le_real.mp hent)
    have hprod_eq : ∏ i ∈ Stop.1, lamR i = ∏ j : Fin k, lamR (er ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
      exact Finset.prod_image fun a _ b _ h =>
        Fin.ext (by simpa using congr_arg Fin.val (er.injective h))
    rwa [hprod_eq] at hle
  have hMr_pos : 0 < ∏ j : Fin k, lamR (er ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :=
    Finset.prod_pos fun j _ => hlamR_pos _
  have hlog := Real.log_le_log hMr_pos hprod_le
  rw [Real.log_prod (fun j _ => (hlamR_pos _).ne'), Real.log_rpow hMs,
    Real.log_prod (fun j _ => (hlamS_pos _).ne')] at hlog
  have hdiv := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / r)
  simp only [lr, ls, ← Finset.mul_sum]
  calc
    (1 / r) * ∑ j : Fin k, Real.log (lamR (er ⟨j.1, lt_of_lt_of_le j.2 hk⟩))
      ≤ (1 / r) * (r / s * ∑ j : Fin k, Real.log (lamS (es ⟨j.1, lt_of_lt_of_le j.2 hk⟩))) := hdiv
    _ = (1 / s) * ∑ j : Fin k, Real.log (lamS (es ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
          field_simp [hr.ne', hs.ne']

open scoped Matrix.Norms.L2Operator in
/-- Continuity of `ε ↦ Tr((Q_ε^{r/2} P_ε^r Q_ε^{r/2})^{1/r})` as `ε → 0+`. -/
lemma tendsto_alt_Y_eps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ =>
      (matRpow (matRpow (Q + ε • 1) (r / 2) * matRpow (P + ε • 1) r * matRpow (Q + ε • 1) (r / 2))
        (1 / r)).trace.re)
      (𝓝[>] (0 : ℝ))
      (𝓝 (matRpow (matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2)) (1 / r)).trace.re) := by
  have hQlim := tendsto_matRpow_add_eps hQ (show 0 < r / 2 by positivity)
  have hPlim := tendsto_matRpow_add_eps hP hr
  have hYlim : Tendsto (fun ε : ℝ =>
      matRpow (Q + ε • 1) (r / 2) * matRpow (P + ε • 1) r * matRpow (Q + ε • 1) (r / 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2))) :=
    (hQlim.mul hPlim).mul hQlim
  have hcont_rpow : ContinuousOn (fun M : Matrix ι ι ℂ => matRpow M (1 / r))
      {M : Matrix ι ι ℂ | IsSelfAdjoint M} := by
    have hf : Continuous (fun x : ℝ => x ^ (1 / r)) := Real.continuous_rpow_const (by positivity)
    exact continuousOn_id.cfc_of_mem_nhdsSet (fun x : ℝ => x ^ (1 / r)) (s := Set.univ)
      (by simp) (fun _ hx => hx) hf.continuousOn
  have hY_sa : IsSelfAdjoint (matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2)) := by
    show (matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2))ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      (matRpow_isHermitian hQ.isHermitian _).eq, (matRpow_isHermitian hP.isHermitian _).eq]
  have hY_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      matRpow (Q + ε • 1) (r / 2) * matRpow (P + ε • 1) r * matRpow (Q + ε • 1) (r / 2) ∈
        {M : Matrix ι ι ℂ | IsSelfAdjoint M} := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    show (matRpow (Q + ε • 1) (r / 2) * matRpow (P + ε • 1) r * matRpow (Q + ε • 1) (r / 2))ᴴ = _
    have h1h : (ε • (1 : Matrix ι ι ℂ)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    have hQe : (Q + ε • (1 : Matrix ι ι ℂ)).IsHermitian := hQ.isHermitian.add h1h
    have hPe : (P + ε • (1 : Matrix ι ι ℂ)).IsHermitian := hP.isHermitian.add h1h
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      (matRpow_isHermitian hQe _).eq, (matRpow_isHermitian hPe _).eq]
  have hRlim : Tendsto (fun ε : ℝ =>
      matRpow (matRpow (Q + ε • 1) (r / 2) * matRpow (P + ε • 1) r * matRpow (Q + ε • 1) (r / 2)) (1 / r))
      (𝓝[>] (0 : ℝ))
      (𝓝 (matRpow (matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2)) (1 / r))) :=
    (hcont_rpow _ hY_sa).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hYlim hY_ev)
  have htr_cont : Continuous (fun M : Matrix ι ι ℂ => M.trace.re) :=
    Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply_apply i i : Continuous fun M : Matrix ι ι ℂ => M i i))
  exact (htr_cont.continuousAt.tendsto).comp hRlim

/-- **Lemma 8.1 (Araki-Lieb-Thirring trace monotonicity)**:
For every finite index type `ι`, all positive semidefinite `P, Q : Matrix ι ι ℂ`, and all `0 < r ≤ s`,
`Tr((Q^{r/2} P^r Q^{r/2})^{1/r}) ≤ Tr((Q^{s/2} P^s Q^{s/2})^{1/s})`. -/
theorem alt_trace_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (matRpow (matRpow Q (r / 2) * matRpow P r * matRpow Q (r / 2)) (1 / r)).trace.re ≤
    (matRpow (matRpow Q (s / 2) * matRpow P s * matRpow Q (s / 2)) (1 / s)).trace.re := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  have hposDef_ι : ∀ {P' Q' : Matrix ι ι ℂ}, P'.PosDef → Q'.PosDef →
      (matRpow (matRpow Q' (r / 2) * matRpow P' r * matRpow Q' (r / 2)) (1 / r)).trace.re ≤
      (matRpow (matRpow Q' (s / 2) * matRpow P' s * matRpow Q' (s / 2)) (1 / s)).trace.re := by
    intro P' Q' hP' hQ'
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let P'' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := P'.submatrix e.symm e.symm
    let Q'' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := Q'.submatrix e.symm e.symm
    have hP'' : P''.PosDef := hP'.submatrix e.symm.injective
    have hQ'' : Q''.PosDef := hQ'.submatrix e.symm.injective
    have hsub_mul : ∀ M N : Matrix ι ι ℂ,
        (M * N).submatrix e.symm e.symm = M.submatrix e.symm e.symm * N.submatrix e.symm e.symm := by
      intro M N; ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp e.symm _).symm
    let φ : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
      { toFun := fun X => X.submatrix e.symm e.symm
        invFun := fun X => X.submatrix e e
        left_inv := fun X => by ext i j; simp
        right_inv := fun X => by ext i j; simp
        map_mul' := hsub_mul
        map_add' := fun X Y => by ext i j; simp
        map_smul' := fun c X => by ext i j; simp
        map_star' := fun X => by ext i j; simp [Matrix.star_eq_conjTranspose] }
    have hsub_rpow : ∀ (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (t : ℝ),
        (matRpow M t).submatrix e.symm e.symm = matRpow (M.submatrix e.symm e.symm) t := fun M hM t => by
      change φ (cfc (fun x : ℝ => x ^ t) M) = cfc (fun x : ℝ => x ^ t) (φ M)
      have hcont : Continuous (φ.toStarAlgHom : Matrix ι ι ℂ → Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) :=
        continuous_pi fun i => continuous_pi fun j => continuous_apply_apply (e.symm i) (e.symm j)
      have hφM : IsSelfAdjoint (φ M) := by
        show (M.submatrix e.symm e.symm)ᴴ = M.submatrix e.symm e.symm
        ext i j
        have := congr_fun (congr_fun hM.eq (e.symm i)) (e.symm j)
        simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using this
      exact StarAlgHom.map_cfc φ.toStarAlgHom (f := fun x : ℝ => x ^ t) (a := M)
        (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop)
        (ha := hM) (hφa := hφM) (hφ := hcont)
    have hsub_trace : ∀ M : Matrix ι ι ℂ, (M.submatrix e.symm e.symm).trace = M.trace := fun M => by
      simp only [Matrix.trace, Matrix.diag]
      exact Equiv.sum_comp e.symm (fun i => M i i)
    have hYr_sub : (matRpow (matRpow Q' (r / 2) * matRpow P' r * matRpow Q' (r / 2)) (1 / r)).trace.re =
        (matRpow (matRpow Q'' (r / 2) * matRpow P'' r * matRpow Q'' (r / 2)) (1 / r)).trace.re := by
      have hH : (matRpow Q' (r / 2) * matRpow P' r * matRpow Q' (r / 2)).IsHermitian :=
        (posDef_conj_matRpow (matRpow_posDef hP' r) hQ' (r / 2)).isHermitian
      rw [← hsub_trace, hsub_rpow _ hH, hsub_mul, hsub_mul, hsub_rpow _ hQ'.isHermitian,
        hsub_rpow _ hP'.isHermitian]
    have hYs_sub : (matRpow (matRpow Q' (s / 2) * matRpow P' s * matRpow Q' (s / 2)) (1 / s)).trace.re =
        (matRpow (matRpow Q'' (s / 2) * matRpow P'' s * matRpow Q'' (s / 2)) (1 / s)).trace.re := by
      have hH : (matRpow Q' (s / 2) * matRpow P' s * matRpow Q' (s / 2)).IsHermitian :=
        (posDef_conj_matRpow (matRpow_posDef hP' s) hQ' (s / 2)).isHermitian
      rw [← hsub_trace, hsub_rpow _ hH, hsub_mul, hsub_mul, hsub_rpow _ hQ'.isHermitian,
        hsub_rpow _ hP'.isHermitian]
    rw [hYr_sub, hYs_sub]
    exact alt_trace_mono_posDef_fin hP'' hQ'' hr hrs
  refine le_of_tendsto_of_tendsto (tendsto_alt_Y_eps hP hQ hr) (tendsto_alt_Y_eps hP hQ hs) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact hposDef_ι (posDef_add_eps hP hε) (posDef_add_eps hQ hε)

/-- Helper: cyclic trace identity `Tr((R * X * R)^k) = Tr((X * (R * R))^k)` for `k >= 1`. -/
lemma trace_sandwich_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R X : Matrix ι ι ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ((R * X * R) ^ k).trace = ((X * (R * R)) ^ k).trace := by
  have hpow : ∀ m : ℕ, 1 ≤ m → (R * X * R) ^ m = R * (X * (R * R)) ^ (m - 1) * X * R := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
      cases m' with
      | zero => simp [Matrix.mul_assoc]
      | succ m'' =>
        rw [pow_succ, ih (by omega)]
        simp only [Nat.add_sub_cancel, pow_succ]
        simp only [Matrix.mul_assoc]
  rw [hpow k hk, Matrix.trace_mul_comm (R * (X * (R * R)) ^ (k - 1) * X) R]
  have h1 : R * (R * (X * (R * R)) ^ (k - 1) * X) = R * R * ((X * (R * R)) ^ (k - 1) * X) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : (X * (R * R)) ^ (k - 1) * X * (R * R) = (X * (R * R)) ^ (k - 1) * (X * (R * R)) := by
    simp only [Matrix.mul_assoc]
  rw [h2, ← pow_succ, Nat.sub_add_cancel hk]

/-- Identification `altTrace n m A B = Tr((Q^{r/2} P^r Q^{r/2})^{1/r})` at `P = A^n, Q = B^m, r = 1/m`. -/
lemma altTrace_eq_alt_Y {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    altTrace n m A B =
      (matRpow (matRpow (B ^ m) ((1 / (m : ℝ)) / 2) * matRpow (A ^ n) (1 / (m : ℝ)) *
        matRpow (B ^ m) ((1 / (m : ℝ)) / 2)) (1 / (1 / (m : ℝ)))).trace := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hQ1 : matRpow (B ^ m) ((1 / (m : ℝ)) / 2) = matRpow B (1 / 2) := by
    rw [← matRpow_natCast hB hm, matRpow_mul_posSemidef hB hm0 (by positivity)]
    congr 1; field_simp [hm0.ne']
  have hP1 : matRpow (A ^ n) (1 / (m : ℝ)) = matRpow A ((n : ℝ) / (m : ℝ)) := by
    rw [← matRpow_natCast hA hn, matRpow_mul_posSemidef hA hn0 (by positivity)]
    congr 1; ring
  have hY_psd : (matRpow B (1 / 2) * matRpow A ((n : ℝ) / (m : ℝ)) * matRpow B (1 / 2)).PosSemidef := by
    have h := (matRpow_posSemidef hA ((n : ℝ) / (m : ℝ))).mul_mul_conjTranspose_same (matRpow B (1 / 2))
    rwa [(matRpow_isHermitian hB.isHermitian _).eq] at h
  rw [hQ1, hP1, one_div_one_div, matRpow_natCast hY_psd hm, trace_sandwich_pow _ _ hm]
  have hBhalf : matRpow B (1 / 2) * matRpow B (1 / 2) = B := by
    rw [← matRpow_add hB (by positivity) (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      matRpow_one hB]
  rw [hBhalf]; rfl

/-- Letter-reversal trace inequality: for `1 ≤ n ≤ m` and `A, B >= 0`,
`Tr((A^{n/m} B)^m) ≤ Tr((B^{m/n} A)^n)`. -/
lemma altTrace_le_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (altTrace n m A B).re ≤ (altTrace m n B A).re := by
  have hm : 1 ≤ m := le_trans hn hnm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hle : 1 / (m : ℝ) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn0 (by exact_mod_cast hnm)
  have hAn : (A ^ n).PosSemidef := by
    rw [← matRpow_natCast hA hn]; exact matRpow_posSemidef hA _
  have hBm : (B ^ m).PosSemidef := by
    rw [← matRpow_natCast hB hm]; exact matRpow_posSemidef hB _
  rw [altTrace_eq_alt_Y hn hm hA hB]
  have hswap : altTrace m n B A =
      (matRpow (matRpow (B ^ m) ((1 / (n : ℝ)) / 2) * matRpow (A ^ n) (1 / (n : ℝ)) *
        matRpow (B ^ m) ((1 / (n : ℝ)) / 2)) (1 / (1 / (n : ℝ)))).trace := by
    have hQ1 : matRpow (B ^ m) ((1 / (n : ℝ)) / 2) = matRpow B ((m : ℝ) / (2 * (n : ℝ))) := by
      rw [← matRpow_natCast hB hm, matRpow_mul_posSemidef hB hm0 (by positivity)]
      congr 1; ring
    have hP1 : matRpow (A ^ n) (1 / (n : ℝ)) = A := by
      rw [← matRpow_natCast hA hn, matRpow_mul_posSemidef hA hn0 (by positivity),
        mul_one_div_cancel hn0.ne', matRpow_one hA]
    have hY_psd : (matRpow B ((m : ℝ) / (2 * (n : ℝ))) * A *
        matRpow B ((m : ℝ) / (2 * (n : ℝ)))).PosSemidef := by
      have h := hA.mul_mul_conjTranspose_same (matRpow B ((m : ℝ) / (2 * (n : ℝ))))
      rwa [(matRpow_isHermitian hB.isHermitian _).eq] at h
    rw [hQ1, hP1, one_div_one_div, matRpow_natCast hY_psd hn, trace_sandwich_pow _ _ hn]
    have hBhalf : matRpow B ((m : ℝ) / (2 * (n : ℝ))) * matRpow B ((m : ℝ) / (2 * (n : ℝ))) =
        matRpow B ((m : ℝ) / (n : ℝ)) := by
      rw [← matRpow_add hB (by positivity) (by positivity)]
      congr 1; ring
    rw [hBhalf]
    unfold altTrace
    have hmul_pow_comm : ∀ (X Y : Matrix ι ι ℂ) (k : ℕ), 1 ≤ k →
        ((X * Y) ^ k).trace = ((Y * X) ^ k).trace := by
      intro X Y k hk
      cases k with
      | zero => omega
      | succ k' =>
        have hshift : (X * Y) ^ (k' + 1) = X * ((Y * X) ^ k' * Y) := by
          clear hk
          induction k' with
          | zero => simp
          | succ j ih =>
            rw [pow_succ, ih, pow_succ]
            simp only [Matrix.mul_assoc]
        rw [hshift, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]
    exact hmul_pow_comm _ A n hn
  rw [hswap]
  exact alt_trace_mono hAn hBm (by positivity) hle

/-- **Inequality `(E)` of Theorem 1(i)** for ALL bidegrees with `min n m ≤ 3` or `(n, m) = (4, 4)`
in every finite dimension. -/
theorem bmv_E_main {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (altTrace n m A B).re ≤ (wordAvg n m A B).re := by
  have hge3 : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → b ≤ 3 →
      ∀ {X Y : Matrix ι ι ℂ}, X.PosSemidef → Y.PosSemidef →
      (altTrace a b X Y).re ≤ (wordAvg a b X Y).re := by
    intro a b ha hb hb3 X Y hX hY
    by_cases hb1 : b = 1
    · subst hb1; rw [bmv_m1_altTrace ha hX Y]
    · by_cases hb2 : b = 2
      · subst hb2; exact bmv_m2 hX hY.isHermitian
      · have hb_eq3 : b = 3 := by omega
        subst hb_eq3
        by_cases ha1 : a = 1
        · subst ha1
          calc
            (altTrace 1 3 X Y).re ≤ (altTrace 3 1 Y X).re := altTrace_le_swap (by omega) (by omega) hX hY
            _ = (wordAvg 3 1 Y X).re := by rw [bmv_m1_altTrace (by omega) hY X]
            _ = (wordAvg 1 3 X Y).re := by rw [wordAvg_swap]
        · by_cases ha2 : a = 2
          · subst ha2
            calc
              (altTrace 2 3 X Y).re ≤ (altTrace 3 2 Y X).re := altTrace_le_swap (by omega) (by omega) hX hY
              _ ≤ (wordAvg 3 2 Y X).re := bmv_m2 hY hX.isHermitian
              _ = (wordAvg 2 3 X Y).re := by rw [wordAvg_swap]
          · by_cases ha3 : a = 3
            · subst ha3
              have h33 : altTrace 3 3 X Y = ((X * Y) ^ 3).trace := by
                unfold altTrace
                have h1 : ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 1 := by norm_num
                rw [h1, matRpow_one hX]
              rw [h33]; exact bmv_33 hX hY
            · exact bmv_n3 (by omega) hX hY
  rcases hnm with hmin | ⟨rfl, rfl⟩
  · by_cases hm3 : m ≤ 3
    · exact hge3 hn hm hm3 hA hB
    · have hn3 : n ≤ 3 := by omega
      calc
        (altTrace n m A B).re ≤ (altTrace m n B A).re := altTrace_le_swap hn (by omega) hA hB
        _ ≤ (wordAvg m n B A).re := hge3 hm hn hn3 hB hA
        _ = (wordAvg n m A B).re := by rw [wordAvg_swap]
  · have h44 : altTrace 4 4 A B = ((A * B) ^ 4).trace := by
      unfold altTrace
      have h1 : ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 := by norm_num
      rw [h1, matRpow_one hA]
    rw [h44]; exact bmv_44_hermitian hA hB.isHermitian

end ALT

/-! ### Matrix exponential, Lie-Trotter trace limit, and inequality `(L)` -/

section MatrixExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix exponential `e^A` of a Hermitian matrix via continuous functional calculus
(equal to `NormedSpace.exp A` in the `L²` operator norm; see `matExp_eq_normedSpace_exp`). -/
def matExp (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.exp A

lemma matExp_spectral_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    matExp A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ fun i => Real.exp (hA.eigenvalues i)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ :=
  cfc_spectral_eq hA Real.exp

lemma matExp_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (matExp A).IsHermitian := by
  rw [matExp_spectral_eq hA]
  unfold Matrix.IsHermitian
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Pi.star_def, Function.comp_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.mul_assoc]
  rfl

lemma matExp_posDef {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (matExp A).PosDef := by
  rw [matExp_spectral_eq hA]
  have hd : (Matrix.diagonal (Complex.ofReal ∘ fun i => Real.exp (hA.eigenvalues i))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; simp only [Function.comp_apply]
    exact Complex.zero_lt_real.mpr (Real.exp_pos _)
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := hA.eigenvectorUnitary))).mpr hd

lemma matExp_posSemidef {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (matExp A).PosSemidef :=
  (matExp_posDef hA).posSemidef

lemma matExp_trace_im {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (matExp A).trace.im = 0 :=
  trace_isHermitian_im (matExp_isHermitian hA)

open scoped Matrix.Norms.L2Operator in
lemma matExp_eq_normedSpace_exp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    matExp A = NormedSpace.exp A :=
  CFC.real_exp_eq_normedSpace_exp (a := A) hA

open scoped Matrix.Norms.L2Operator in
lemma matExp_add_of_commute {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A * B = B * A) : matExp (A + B) = matExp A * matExp B := by
  rw [matExp_eq_normedSpace_exp hA, matExp_eq_normedSpace_exp hB,
    matExp_eq_normedSpace_exp (hA.add hB)]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hAB
    ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _)

lemma cfc_conj_unitary (U : Matrix.unitaryGroup ι ℂ) {D : Matrix ι ι ℂ} (hD : D.IsHermitian)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ D)) :
    cfc f ((U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * cfc f D * (U : Matrix ι ι ℂ)ᴴ := by
  have hcont : Continuous (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U).toStarAlgHom := by
    change Continuous fun M : Matrix ι ι ℂ => (U : Matrix ι ι ℂ) * M * star (U : Matrix ι ι ℂ)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have h := StarAlgHom.map_cfc
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U).toStarAlgHom
    (f := f) (a := D) hf (ha := hD) (hφ := hcont)
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h.symm

lemma cfc_diagonal (a : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (Complex.ofReal ∘ a)) = Matrix.diagonal (Complex.ofReal ∘ fun i => f (a i)) := by
  have hdiag : (Matrix.diagonal (Complex.ofReal ∘ a)).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  let U : Matrix ι ι ℂ := (hdiag.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := unitary_mul_conjTranspose hdiag.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := unitary_conjTranspose_mul hdiag.eigenvectorUnitary
  have hspec : Matrix.diagonal (Complex.ofReal ∘ a) =
      U * Matrix.diagonal (Complex.ofReal ∘ hdiag.eigenvalues) * Uᴴ := spectral_eq hdiag
  have hcomm : Matrix.diagonal (Complex.ofReal ∘ a) * U =
      U * Matrix.diagonal (Complex.ofReal ∘ hdiag.eigenvalues) := by
    calc
      Matrix.diagonal (Complex.ofReal ∘ a) * U
        = (U * Matrix.diagonal (Complex.ofReal ∘ hdiag.eigenvalues) * Uᴴ) * U := by
            conv_lhs => rw [hspec]
      _ = U * Matrix.diagonal (Complex.ofReal ∘ hdiag.eigenvalues) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (Complex.ofReal ∘ hdiag.eigenvalues) := by rw [hU2, Matrix.mul_one]
  have hUzero : ∀ i k, a i ≠ hdiag.eigenvalues k → U i k = 0 := by
    intro i k hne
    have hent := congr_fun (congr_fun hcomm i) k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at hent
    have hdiff : ((a i : ℂ) - (hdiag.eigenvalues k : ℂ)) * U i k = 0 := by
      rw [sub_mul, hent, mul_comm (U i k), sub_self]
    have hne' : (a i : ℂ) - (hdiag.eigenvalues k : ℂ) ≠ 0 := fun h0 =>
      hne (Complex.ofReal_injective (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hdiff).resolve_left hne'
  rw [cfc_spectral_eq hdiag f]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  have hterm : ∀ k : ι, (U * Matrix.diagonal (Complex.ofReal ∘ fun x => f (hdiag.eigenvalues x))) i k *
      star (U j k) = (f (a i) : ℂ) * (U i k * star (U j k)) := fun k => by
    simp only [Matrix.mul_diagonal, Function.comp_apply]
    by_cases h : a i = hdiag.eigenvalues k
    · rw [h]; ring
    · rw [hUzero i k h]; ring
  have hsum_eq : ∑ k : ι,
      ((hdiag.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (Complex.ofReal ∘ fun x => f (hdiag.eigenvalues x))) i k *
      star ((hdiag.eigenvectorUnitary : Matrix ι ι ℂ) j k) =
      (f (a i) : ℂ) * ∑ k : ι, U i k * star (U j k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  rw [hsum_eq]
  have hent1 := congr_fun (congr_fun hU1 i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hent1
  rw [hent1]
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal_apply_eq]
  · simp [hij]

lemma matExp_rpow {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) :
    matRpow (matExp A) r = matExp (r • A) := by
  have hd_h : (Matrix.diagonal (Complex.ofReal ∘ fun i => Real.exp (hA.eigenvalues i))).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
        Complex.star_def, Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hd_r : (Matrix.diagonal (Complex.ofReal ∘ fun i => r * hA.eigenvalues i)).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [matExp_spectral_eq hA, matRpow_conj_unitary _ hd_h, matRpow_diagonal]
  have h1 : r • A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ fun i => r * hA.eigenvalues i) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hA]
    exact smul_unitary_diag _ _ _
  rw [h1, matExp, cfc_conj_unitary _ hd_r Real.continuous_exp.continuousOn, cfc_diagonal]
  congr 2; ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  · simp only [Matrix.diagonal_apply_ne _ h]

lemma matExp_pow {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) (hk : 1 ≤ k) :
    (matExp A) ^ k = matExp ((k : ℝ) • A) := by
  rw [← matRpow_natCast (matExp_posSemidef hA) hk, matExp_rpow hA]

lemma cfc_log_matExp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    cfc Real.log (matExp A) = A := by
  have hd_h : (Matrix.diagonal (Complex.ofReal ∘ fun i => Real.exp (hA.eigenvalues i))).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
        Complex.star_def, Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hcont_log : ContinuousOn Real.log
      (spectrum ℝ (Matrix.diagonal (Complex.ofReal ∘ fun i => Real.exp (hA.eigenvalues i)))) := by
    intro x hx
    rw [hd_h.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hpd : (Matrix.diagonal (Complex.ofReal ∘ fun i => Real.exp (hA.eigenvalues i))).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro j; simp only [Function.comp_apply]; exact Complex.zero_lt_real.mpr (Real.exp_pos _)
    exact (Real.continuousAt_log (hpd.eigenvalues_pos i).ne').continuousWithinAt
  rw [matExp_spectral_eq hA, cfc_conj_unitary _ hd_h hcont_log, cfc_diagonal]
  have hd : Matrix.diagonal (Complex.ofReal ∘ fun i => Real.log (Real.exp (hA.eigenvalues i))) =
      Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by
    ext i j; by_cases h : i = j
    · subst h; simp [Function.comp_def, Real.log_exp]
    · simp [h]
  rw [hd, ← spectral_eq hA]

lemma matExp_commute_iff {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matExp A * matExp B = matExp B * matExp A ↔ A * B = B * A := by
  constructor
  · intro hcomm
    have h1 := cfc_commute_of_commute (matExp_isHermitian hA) hcomm Real.log
    rw [cfc_log_matExp hA] at h1
    have h2 := cfc_commute_of_commute (matExp_isHermitian hB) h1.symm Real.log
    rw [cfc_log_matExp hB] at h2
    exact h2.symm
  · intro hcomm
    have h1 := cfc_commute_of_commute hA hcomm Real.exp
    have h2 := cfc_commute_of_commute hB h1.symm Real.exp
    exact h2.symm

/-- Scalar quadratic error bound `|exp x - (1 + x)| ≤ x^2` for `|x| ≤ 1`. -/
lemma abs_exp_sub_one_sub_le {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - (1 + x)| ≤ x ^ 2 := by
  have h := Complex.exp_bound_sq 0 (x : ℂ) (by simpa using hx)
  simp only [zero_add, Complex.exp_zero, smul_eq_mul, mul_one, norm_one, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa [sub_sub] using h

/-- Scalar quadratic error bound `|log x - (x - 1)| ≤ (x - 1)^2` for `1 / 2 ≤ x`. -/
lemma abs_log_sub_le {x : ℝ} (hx : 1 / 2 ≤ x) : |Real.log x - (x - 1)| ≤ (x - 1) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hle : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  suffices h : 0 ≤ Real.log x - (x - 1) + (x - 1) ^ 2 by linarith
  let g : ℝ → ℝ := fun t => Real.log t - (t - 1) + (t - 1) ^ 2
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt g ((t - 1) * (2 * t - 1) / t) t := fun t ht => by
    have h1 := Real.hasDerivAt_log ht.ne'
    have h2 := (hasDerivAt_id t).sub_const (1 : ℝ)
    have h3 := ((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2
    have hd := (h1.sub h2).add h3
    convert hd using 1
    · funext x; simp [g]
    · simp only [id_eq]; field_simp [ht.ne']; ring
  have hcont : ContinuousOn g (Ici (1 / 2)) := fun t ht =>
    (hderiv t (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
  rcases le_total x 1 with h1 | h1
  · have hanti : AntitoneOn g (Icc (1 / 2) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
        (hcont.mono fun t ht => ht.1)
        (fun t ht => (hderiv t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hm := interior_subset ht
          rw [(hderiv t (by linarith [hm.1])).deriv]
          have hnum : (t - 1) * (2 * t - 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith [hm.2]) (by linarith [hm.1])
          exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith [hm.1]))
    have := hanti ⟨hx, h1⟩ ⟨by norm_num, le_rfl⟩ h1
    rwa [hg1] at this
  · have hmono : MonotoneOn g (Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (hcont.mono fun t ht => show (1 / 2 : ℝ) ≤ t by linarith [mem_Ici.mp ht])
        (fun t ht => (hderiv t (by linarith [mem_Ici.mp (interior_subset ht)])).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hm : 1 ≤ t := mem_Ici.mp (interior_subset ht)
          rw [(hderiv t (by linarith)).deriv]
          have hnum : 0 ≤ (t - 1) * (2 * t - 1) :=
            mul_nonneg (by linarith) (by linarith)
          exact div_nonneg hnum (by linarith))
    have := hmono (by simp) h1 h1
    rwa [hg1] at this

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **Lie-Trotter trace limit**: for arbitrary Hermitian `α, β`,
`Tr((e^{(r/2) β} e^{r α} e^{(r/2) β})^{1/r}) → Tr(e^{α + β})` as `r → 0+`. -/
theorem tendsto_lie_trotter_trace {α β : Matrix ι ι ℂ} (hα : α.IsHermitian) (hβ : β.IsHermitian) :
    Tendsto (fun r : ℝ =>
      (matRpow (matExp ((r / 2) • β) * matExp (r • α) * matExp ((r / 2) • β)) (1 / r)).trace)
      (𝓝[>] (0 : ℝ))
      (𝓝 (matExp (α + β)).trace) := by
  let Y : ℝ → Matrix ι ι ℂ := fun r => matExp ((r / 2) • β) * matExp (r • α) * matExp ((r / 2) • β)
  -- Helper: `‖matExp (t • X) - (1 + t • X)‖ ≤ (t * ‖X‖)^2` whenever `|t| * ‖X‖ ≤ 1`.
  have hexp_rem : ∀ (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (t : ℝ),
      |t| * ‖X‖ ≤ 1 → ‖matExp (t • X) - (1 + t • X)‖ ≤ t ^ 2 * ‖X‖ ^ 2 := by
    intro X hX t ht
    have hcfc_eq : matExp (t • X) - (1 + t • X) = cfc (fun x : ℝ => Real.exp (t * x) - (1 + t * x)) X := by
      have hd_t : (Matrix.diagonal (Complex.ofReal ∘ fun i => t * hX.eigenvalues i)).IsHermitian := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      have h1 : matExp (t • X) = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (Complex.ofReal ∘ fun i => Real.exp (t * hX.eigenvalues i)) *
          (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        have htX : t • X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (Complex.ofReal ∘ fun i => t * hX.eigenvalues i) *
            (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          conv_lhs => rw [spectral_eq hX]
          exact smul_unitary_diag _ _ _
        rw [htX, matExp, cfc_conj_unitary _ hd_t Real.continuous_exp.continuousOn, cfc_diagonal]
      have h2 : (1 : Matrix ι ι ℂ) + t • X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (Complex.ofReal ∘ fun i => 1 + t * hX.eigenvalues i) *
          (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        have h1u : (1 : Matrix ι ι ℂ) = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (Complex.ofReal ∘ fun _ : ι => (1 : ℝ)) *
            (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          have hd1 : Matrix.diagonal (Complex.ofReal ∘ fun _ : ι => (1 : ℝ)) = (1 : Matrix ι ι ℂ) := by
            ext i j; by_cases h : i = j
            · subst h; simp [Matrix.one_apply_eq]
            · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
          rw [hd1, Matrix.mul_one, unitary_mul_conjTranspose]
        have htX : t • X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (Complex.ofReal ∘ fun i => t * hX.eigenvalues i) *
            (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          conv_lhs => rw [spectral_eq hX]
          exact smul_unitary_diag _ _ _
        rw [h1u, htX, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j
        by_cases h : i = j
        · subst h; simp [Function.comp_def]
        · simp [h]
      rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, cfc_spectral_eq hX]
      congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [Function.comp_def]
      · simp [h]
    rw [hcfc_eq]
    refine norm_cfc_le (by positivity) fun x hx => ?_
    have hx_le : |x| ≤ ‖X‖ := by
      have hspec : ‖id x‖ ≤ ‖cfc (id : ℝ → ℝ) X‖ := norm_apply_le_norm_cfc id X hx
      simpa [cfc_id' ℝ X] using hspec
    have htx : |t * x| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx_le (abs_nonneg t)).trans ht
    have hbd := abs_exp_sub_one_sub_le htx
    rw [Real.norm_eq_abs]
    calc
      |Real.exp (t * x) - (1 + t * x)| ≤ (t * x) ^ 2 := hbd
      _ = t ^ 2 * |x| ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ t ^ 2 * ‖X‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le 2) (sq_nonneg t)
  set M := max ‖α‖ ‖β‖ + 1
  have hM0 : 0 < M := by positivity
  have hαM : ‖α‖ ≤ M := (le_max_left _ _).trans (by linarith)
  have hβM : ‖β‖ ≤ M := (le_max_right _ _).trans (by linarith)
  set C : ℝ := 24 * M ^ 2
  have hY_approx : ∀ r : ℝ, 0 < r → r ≤ 1 / M → ‖Y r - (1 + r • (α + β))‖ ≤ C * r ^ 2 := by
    intro r hr0 hrM
    have hrM1 : r * M ≤ 1 := (le_div_iff₀ hM0).mp hrM
    have hrα : |r| * ‖α‖ ≤ 1 := by
      rw [abs_of_pos hr0]; exact (mul_le_mul_of_nonneg_left hαM hr0.le).trans hrM1
    have hrβ : |r / 2| * ‖β‖ ≤ 1 := by
      rw [abs_of_pos (by positivity)]; nlinarith [norm_nonneg β]
    set Ra := matExp (r • α) - (1 + r • α)
    set Rb := matExp ((r / 2) • β) - (1 + (r / 2) • β)
    have hRa : ‖Ra‖ ≤ r ^ 2 * M ^ 2 :=
      (hexp_rem α hα r hrα).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hαM 2) (sq_nonneg r))
    have hRb : ‖Rb‖ ≤ r ^ 2 * M ^ 2 := by
      have h := hexp_rem β hβ (r / 2) hrβ
      have hsqβ : ‖β‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg β) hβM 2
      have hq : (r / 2) ^ 2 ≤ r ^ 2 := by nlinarith
      nlinarith [sq_nonneg r, sq_nonneg ‖β‖]
    set Da := r • α + Ra
    set Db := (r / 2) • β + Rb
    have hEa : matExp (r • α) = 1 + Da := by simp only [Da, Ra]; abel
    have hEb : matExp ((r / 2) • β) = 1 + Db := by simp only [Db, Rb]; abel
    have hrM_sq : r ^ 2 * M ^ 2 ≤ r * M := by
      have hrM0 : 0 ≤ r * M := by positivity
      calc r ^ 2 * M ^ 2 = (r * M) * (r * M) := by ring
      _ ≤ 1 * (r * M) := mul_le_mul_of_nonneg_right hrM1 hrM0
      _ = r * M := one_mul _
    have hDa_le : ‖Da‖ ≤ 2 * r * M := by
      have h1 : ‖Da‖ ≤ ‖r • α‖ + ‖Ra‖ := norm_add_le (r • α) Ra
      rw [norm_smul, Real.norm_of_nonneg hr0.le] at h1
      have h2 : r * ‖α‖ ≤ r * M := mul_le_mul_of_nonneg_left hαM hr0.le
      linarith
    have hDb_le : ‖Db‖ ≤ 2 * r * M := by
      have h1 : ‖Db‖ ≤ ‖(r / 2) • β‖ + ‖Rb‖ := norm_add_le ((r / 2) • β) Rb
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
      have h2 : (r / 2) * ‖β‖ ≤ (r / 2) * M := mul_le_mul_of_nonneg_left hβM (by positivity)
      have h3 : 0 ≤ r * M := by positivity
      linarith
    have hsplit : Y r - (1 + r • (α + β)) =
        (Ra + Rb + Rb) + (Db * Da + Da * Db + Db * Db + Db * Da * Db) := by
      simp only [Y, hEa, hEb]
      have h1 : (1 + Db) * (1 + Da) * (1 + Db) =
          1 + (Da + Db + Db) + (Db * Da + Da * Db + Db * Db + Db * Da * Db) := by noncomm_ring
      rw [h1]
      have h2 : Da + Db + Db - r • (α + β) = Ra + Rb + Rb := by
        ext i j
        simp only [Da, Db, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      calc
        1 + (Da + Db + Db) + (Db * Da + Da * Db + Db * Db + Db * Da * Db) - (1 + r • (α + β))
          = (Da + Db + Db - r • (α + β)) + (Db * Da + Da * Db + Db * Db + Db * Da * Db) := by abel
        _ = (Ra + Rb + Rb) + (Db * Da + Da * Db + Db * Db + Db * Da * Db) := by rw [h2]
    rw [hsplit]
    have hB1 : ‖Ra + Rb + Rb‖ ≤ 3 * r ^ 2 * M ^ 2 := by
      linarith [norm_add_le (Ra + Rb) Rb, norm_add_le Ra Rb]
    have hB2 : ‖Db * Da‖ ≤ 4 * r ^ 2 * M ^ 2 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg Db, norm_nonneg Da])
    have hB3 : ‖Da * Db‖ ≤ 4 * r ^ 2 * M ^ 2 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg Db, norm_nonneg Da])
    have hB4 : ‖Db * Db‖ ≤ 4 * r ^ 2 * M ^ 2 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg Db])
    have hB5 : ‖Db * Da * Db‖ ≤ 8 * r ^ 3 * M ^ 3 := by
      calc
        ‖Db * Da * Db‖ ≤ ‖Db * Da‖ * ‖Db‖ := norm_mul_le _ _
        _ ≤ (4 * r ^ 2 * M ^ 2) * (2 * r * M) :=
            mul_le_mul hB2 hDb_le (norm_nonneg _) (by positivity)
        _ = 8 * r ^ 3 * M ^ 3 := by ring
    have hB5' : ‖Db * Da * Db‖ ≤ 8 * r ^ 2 * M ^ 2 := by
      have : r ^ 3 * M ^ 3 ≤ r ^ 2 * M ^ 2 := by
        have hsq : 0 ≤ r ^ 2 * M ^ 2 := by positivity
        calc r ^ 3 * M ^ 3 = (r ^ 2 * M ^ 2) * (r * M) := by ring
        _ ≤ (r ^ 2 * M ^ 2) * 1 := mul_le_mul_of_nonneg_left hrM1 hsq
        _ = r ^ 2 * M ^ 2 := mul_one _
      linarith
    have htri := norm_add_le (Ra + Rb + Rb) (Db * Da + Da * Db + Db * Db + Db * Da * Db)
    have htri1 := norm_add_le (Db * Da + Da * Db + Db * Db) (Db * Da * Db)
    have htri2 := norm_add_le (Db * Da + Da * Db) (Db * Db)
    have htri3 := norm_add_le (Db * Da) (Da * Db)
    have h23 : 23 * r ^ 2 * M ^ 2 ≤ C * r ^ 2 := by
      simp only [C]; nlinarith [sq_nonneg r, sq_nonneg M]
    linarith
  have hslope : Tendsto (fun r : ℝ => r⁻¹ • (Y r - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (α + β)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul C)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / M by positivity)] with r ⟨hr0, hrM⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have heq : r⁻¹ • (Y r - 1) - (α + β) = r⁻¹ • (Y r - (1 + r • (α + β))) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      push_cast; field_simp [hrne]; ring
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    calc
      r⁻¹ * ‖Y r - (1 + r • (α + β))‖ ≤ r⁻¹ * (C * r ^ 2) :=
        mul_le_mul_of_nonneg_left (hY_approx r hr0 hrM.le) (inv_nonneg.mpr hr0.le)
      _ = C * r := by field_simp [hr0.ne']
  have hY1 : Tendsto (fun r : ℝ => Y r - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul := (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).smul hslope
    have hev : (fun r : ℝ => r • (r⁻¹ • (Y r - 1))) =ᶠ[𝓝[>] (0 : ℝ)] (fun r : ℝ => Y r - 1) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
      rw [smul_inv_smul₀ hr0.ne']
    simpa using hmul.congr' hev
  have hYr_pd_of_pos : ∀ r : ℝ, (Y r).PosDef := fun r => by
    have h1 : (matExp (r • α)).PosDef := matExp_posDef (by
      unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hα.eq])
    have h2 : (matExp ((r / 2) • β)).PosDef := matExp_posDef (by
      unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hβ.eq])
    have hunit : IsUnit (matExp ((r / 2) • β)) := by
      refine ⟨⟨matExp ((r / 2) • β), matExp ((-(r / 2)) • β), ?_, ?_⟩, rfl⟩
      · rw [← matExp_rpow hβ, ← matExp_rpow hβ, matRpow_add_posDef (matExp_posDef hβ),
          add_neg_cancel, matRpow_zero_posDef (matExp_posDef hβ)]
      · rw [← matExp_rpow hβ, ← matExp_rpow hβ, matRpow_add_posDef (matExp_posDef hβ),
          neg_add_cancel, matRpow_zero_posDef (matExp_posDef hβ)]
    have hstar : (matExp ((r / 2) • β))ᴴ = matExp ((r / 2) • β) := h2.isHermitian.eq
    simpa [Y, Matrix.star_eq_conjTranspose, hstar] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr h1
  have hlog_slope : Tendsto (fun r : ℝ => r⁻¹ • cfc Real.log (Y r)) (𝓝[>] (0 : ℝ)) (𝓝 (α + β)) := by
    suffices hdiff : Tendsto (fun r : ℝ => r⁻¹ • cfc Real.log (Y r) - r⁻¹ • (Y r - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) by
      have h := hdiff.add hslope
      simpa using h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun r : ℝ => ‖r⁻¹ • (Y r - 1)‖ * ‖Y r - 1‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hslope.norm.mul hY1.norm
    refine squeeze_zero_norm' ?_ hlim0
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖Y r - 1‖ ≤ 1 / 2 :=
      hY1.norm.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsmall] with r (hr0 : 0 < r) hnorm
    simp only [sub_zero, Real.norm_of_nonneg (norm_nonneg _)]
    have hYr_pd := hYr_pd_of_pos r
    have hsub_cfc : Y r - 1 = cfc (fun x : ℝ => x - 1) (Y r) := by
      have h1u : (1 : Matrix ι ι ℂ) = (hYr_pd.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (Complex.ofReal ∘ fun _ : ι => (1 : ℝ)) *
          (hYr_pd.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        have hd1 : Matrix.diagonal (Complex.ofReal ∘ fun _ : ι => (1 : ℝ)) = (1 : Matrix ι ι ℂ) := by
          ext i j; by_cases h : i = j
          · subst h; simp [Matrix.one_apply_eq]
          · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
        rw [hd1, Matrix.mul_one, unitary_mul_conjTranspose]
      rw [cfc_spectral_eq hYr_pd.isHermitian]
      conv_lhs => rw [spectral_eq hYr_pd.isHermitian, h1u]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [Function.comp_def]
      · simp [h]
    have hcfc_log : cfc Real.log (Y r) - (Y r - 1) = cfc (fun x : ℝ => Real.log x - (x - 1)) (Y r) := by
      rw [hsub_cfc, cfc_spectral_eq hYr_pd.isHermitian Real.log,
        cfc_spectral_eq hYr_pd.isHermitian (fun x => x - 1),
        cfc_spectral_eq hYr_pd.isHermitian (fun x => Real.log x - (x - 1)),
        ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [Function.comp_def]
      · simp [h]
    have hlog_bd : ‖cfc Real.log (Y r) - (Y r - 1)‖ ≤ ‖Y r - 1‖ ^ 2 := by
      rw [hcfc_log]
      refine norm_cfc_le (sq_nonneg _) fun x hx => ?_
      have hx1 : |x - 1| ≤ ‖Y r - 1‖ := by
        have h := norm_apply_le_norm_cfc (fun t : ℝ => t - 1) (Y r) hx (ha := hYr_pd.isHermitian)
        simpa [← hsub_cfc] using h
      have hx_half : 1 / 2 ≤ x := by linarith [(abs_le.mp (hx1.trans hnorm)).1]
      rw [Real.norm_eq_abs]
      exact (abs_log_sub_le hx_half).trans (by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx1 2)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    calc
      r⁻¹ * ‖cfc Real.log (Y r) - (Y r - 1)‖ ≤ r⁻¹ * ‖Y r - 1‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hlog_bd (inv_nonneg.mpr hr0.le)
      _ = (r⁻¹ * ‖Y r - 1‖) * ‖Y r - 1‖ := by ring
      _ = ‖r⁻¹ • (Y r - 1)‖ * ‖Y r - 1‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
  -- Continuity of `matExp = cfc Real.exp` on `{M | IsSelfAdjoint M}`!
  have hcont_exp : ContinuousOn (fun M : Matrix ι ι ℂ => matExp M)
      {M : Matrix ι ι ℂ | IsSelfAdjoint M} :=
    continuousOn_id.cfc_of_mem_nhdsSet Real.exp (s := Set.univ) (by simp) (fun _ hx => hx)
      Real.continuous_exp.continuousOn
  have hlog_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r⁻¹ • cfc Real.log (Y r) ∈ {M : Matrix ι ι ℂ | IsSelfAdjoint M} := by
    filter_upwards [self_mem_nhdsWithin] with r _
    show (r⁻¹ • cfc Real.log (Y r))ᴴ = r⁻¹ • cfc Real.log (Y r)
    rw [Matrix.conjTranspose_smul, star_trivial]
    have h1 : (cfc Real.log (Y r))ᴴ = cfc Real.log (Y r) := (cfc_predicate Real.log (Y r)).star_eq
    rw [h1]
  have hexp_lim : Tendsto (fun r : ℝ => matExp (r⁻¹ • cfc Real.log (Y r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (matExp (α + β))) :=
    (hcont_exp _ (hα.add hβ)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_slope hlog_ev)
  have htr_cont : Continuous (fun M : Matrix ι ι ℂ => M.trace) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply_apply i i : Continuous fun M : Matrix ι ι ℂ => M i i)
  have htr_lim : Tendsto (fun r : ℝ => (matExp (r⁻¹ • cfc Real.log (Y r))).trace)
      (𝓝[>] (0 : ℝ)) (𝓝 (matExp (α + β)).trace) :=
    (htr_cont.continuousAt.tendsto).comp hexp_lim
  refine htr_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
  congr 1
  have hYr_pd := hYr_pd_of_pos r
  have hd_log : (Matrix.diagonal (Complex.ofReal ∘ fun i =>
      r⁻¹ * Real.log (hYr_pd.isHermitian.eigenvalues i))).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hlog_eq : r⁻¹ • cfc Real.log (Y r) =
      (hYr_pd.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (Complex.ofReal ∘ fun i => r⁻¹ * Real.log (hYr_pd.isHermitian.eigenvalues i)) *
        (hYr_pd.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    rw [cfc_spectral_eq hYr_pd.isHermitian Real.log]
    exact smul_unitary_diag _ _ _
  rw [hlog_eq, matExp, cfc_conj_unitary _ hd_log Real.continuous_exp.continuousOn, cfc_diagonal,
    matRpow_spectral_eq hYr_pd.isHermitian]
  congr 2; ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    rw [Real.rpow_def_of_pos (hYr_pd.eigenvalues_pos i), one_div, mul_comm]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- Golden-Thompson / ALT bound `Tr(e^{nα + mβ}) ≤ Tr((e^{(n/m) α} e^β)^m)` for Hermitian `α, β`. -/
lemma trace_matExp_le_altTrace {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α β : Matrix ι ι ℂ} (hα : α.IsHermitian) (hβ : β.IsHermitian) :
    (matExp ((n : ℝ) • α + (m : ℝ) • β)).trace.re ≤
      (altTrace n m (matExp α) (matExp β)).re := by
  have hnα : ((n : ℝ) • α).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hα.eq]
  have hmβ : ((m : ℝ) • β).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hβ.eq]
  have hlim := (Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_lie_trotter_trace hnα hmβ)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [altTrace_eq_alt_Y hn hm (matExp_posSemidef hα) (matExp_posSemidef hβ)]
  rw [matExp_pow hα n hn, matExp_pow hβ m hm]
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (m : ℝ) by positivity)] with r ⟨hr0, hrm⟩
  have h1 : matExp (r • ((n : ℝ) • α)) = matRpow (matExp ((n : ℝ) • α)) r :=
    (matExp_rpow hnα r).symm
  have h2 : matExp ((r / 2) • ((m : ℝ) • β)) = matRpow (matExp ((m : ℝ) • β)) (r / 2) :=
    (matExp_rpow hmβ (r / 2)).symm
  show (matRpow (matExp ((r / 2) • (m : ℝ) • β) * matExp (r • (n : ℝ) • α) *
      matExp ((r / 2) • (m : ℝ) • β)) (1 / r)).trace.re ≤ _
  rw [h1, h2]
  exact alt_trace_mono (matExp_posSemidef hnα) (matExp_posSemidef hmβ) hr0 hrm.le

/-- **Inequality `(L)` of Theorem 1(ii)**:
For every finite dimension, all Hermitian `α, β`, and all `n, m >= 1` with `min n m ≤ 3` or
`(n, m) = (4, 4)`, `Tr(e^{nα + mβ}) ≤ A_{n, m}(e^α, e^β)`. -/
theorem bmv_L_main {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    {α β : Matrix ι ι ℂ} (hα : α.IsHermitian) (hβ : β.IsHermitian) :
    (matExp ((n : ℝ) • α + (m : ℝ) • β)).trace.re ≤
      (wordAvg n m (matExp α) (matExp β)).re :=
  (trace_matExp_le_altTrace hn hm hα hβ).trans
    (bmv_E_main hn hm hnm (matExp_posSemidef hα) (matExp_posSemidef hβ))

end MatrixExp

end
end RefinedBMV
