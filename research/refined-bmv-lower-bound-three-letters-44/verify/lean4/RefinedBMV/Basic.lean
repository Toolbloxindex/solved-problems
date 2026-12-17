module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

/-!
# Core Definitions, Spectral Expansion, PSD Kernels, and Anchor-Kernel Criterion

This module formalizes Sections 1 and 2 of:
"The Refined Bessis-Moussa-Villani Lower Bound for All Three-Letter Bidegrees
and Bidegree (4,4) in Every Dimension" (IQOQI Open Quantum Problem 40).
-/

@[expose] public section

namespace RefinedBMV

open Matrix Finset BigOperators
open scoped MatrixOrder ComplexOrder

noncomputable section

section Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of `n + m` matrices where positions in `S` receive `B` and other positions receive `A`. -/
def wordProd (n m : ℕ) (A B : Matrix ι ι ℂ) (S : Finset (Fin (n + m))) : Matrix ι ι ℂ :=
  ((List.finRange (n + m)).map fun k => if k ∈ S then B else A).prod

/-- Sum `S_{n+m, m}(A, B)` of all `choose (n + m) m` words with `n` copies of `A` and `m` copies of `B`. -/
def wordSum (n m : ℕ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard m, wordProd n m A B S

/-- Normalized word average `A_{n, m}(A, B) = choose (n + m) m⁻¹ * Tr S_{n+m, m}(A, B)`. -/
def wordAvg (n m : ℕ) (A B : Matrix ι ι ℂ) : ℂ :=
  ((Nat.choose (n + m) m : ℂ))⁻¹ * (wordSum n m A B).trace

lemma unitary_mul_conjTranspose (U : Matrix.unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
  Unitary.mul_star_self_of_mem U.property

lemma unitary_conjTranspose_mul (U : Matrix.unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
  Unitary.star_mul_self_of_mem U.property

lemma spectral_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

lemma list_prod_conjTranspose (l : List (Matrix ι ι ℂ)) :
    l.prodᴴ = (l.reverse.map Matrix.conjTranspose).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [List.prod_cons, Matrix.conjTranspose_mul, ih, List.reverse_cons, List.map_append,
      List.prod_append]

lemma list_prod_conj_unitary (U : Matrix.unitaryGroup ι ℂ) (l : List (Matrix ι ι ℂ)) :
    (l.map fun X => (U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ)ᴴ).prod =
      (U : Matrix ι ι ℂ) * l.prod * (U : Matrix ι ι ℂ)ᴴ := by
  have hU1 := unitary_mul_conjTranspose U
  have hU2 := unitary_conjTranspose_mul U
  induction l with
  | nil => simp [hU1]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    calc
      (U : Matrix ι ι ℂ) * x * (U : Matrix ι ι ℂ)ᴴ *
          ((U : Matrix ι ι ℂ) * xs.prod * (U : Matrix ι ι ℂ)ᴴ)
        = (U : Matrix ι ι ℂ) * x * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *
            xs.prod * (U : Matrix ι ι ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * (x * xs.prod) * (U : Matrix ι ι ℂ)ᴴ := by
          rw [hU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]

lemma wordProd_conj_unitary (n m : ℕ) (U : Matrix.unitaryGroup ι ℂ)
    (A B : Matrix ι ι ℂ) (S : Finset (Fin (n + m))) :
    wordProd n m ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)
      ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ) S =
      (U : Matrix ι ι ℂ) * wordProd n m A B S * (U : Matrix ι ι ℂ)ᴴ := by
  unfold wordProd
  have hfun : (fun k : Fin (n + m) =>
      if k ∈ S then (U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ
      else (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) =
      (fun X => (U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ)ᴴ) ∘
        (fun k => if k ∈ S then B else A) := by
    funext k
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  rw [hfun, ← List.map_map, list_prod_conj_unitary]

lemma wordSum_conj_unitary (n m : ℕ) (U : Matrix.unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    wordSum n m ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)
      ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * wordSum n m A B * (U : Matrix ι ι ℂ)ᴴ := by
  unfold wordSum
  simp_rw [wordProd_conj_unitary]
  rw [Finset.mul_sum, Finset.sum_mul]

lemma trace_conj_unitary (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)ᴴ).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]

lemma wordAvg_conj_unitary (n m : ℕ) (U : Matrix.unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    wordAvg n m ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)
      ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ) = wordAvg n m A B := by
  unfold wordAvg
  rw [wordSum_conj_unitary, trace_conj_unitary]

lemma list_finRange_reverse (k : ℕ) :
    (List.finRange k).reverse = (List.finRange k).map Fin.rev := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < k := by simpa using h2
    simp only [List.getElem_reverse, List.getElem_finRange, List.getElem_map, List.length_finRange,
      Fin.rev]
    apply Fin.ext
    simp only [Fin.val_cast]
    omega

lemma wordProd_conjTranspose (n m : ℕ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S : Finset (Fin (n + m))) :
    (wordProd n m A B S)ᴴ = wordProd n m A B (S.map Fin.revPerm.toEmbedding) := by
  unfold wordProd
  rw [list_prod_conjTranspose, ← List.map_reverse, List.map_map, list_finRange_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  by_cases hk : k.rev ∈ S
  · have hk' : k ∈ S.map Fin.revPerm.toEmbedding := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
      exact ⟨k.rev, hk, Fin.rev_rev k⟩
    simp only [hk, hk', ↓reduceIte, hB.eq]
  · have hk' : k ∉ S.map Fin.revPerm.toEmbedding := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply, not_exists, not_and]
      intro a ha h
      have : a = k.rev := by rw [← h, Fin.rev_rev]
      exact hk (this ▸ ha)
    simp only [hk, hk', ↓reduceIte, hA.eq]

lemma wordSum_isHermitian (n m : ℕ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (wordSum n m A B).IsHermitian := by
  unfold Matrix.IsHermitian wordSum
  rw [Matrix.conjTranspose_sum]
  simp_rw [wordProd_conjTranspose n m hA hB]
  refine Finset.sum_bij (fun S _ => S.map Fin.revPerm.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by simp [hS.2]⟩
  · intro S1 _ S2 _ h
    ext k
    have hk := Finset.ext_iff.mp h k.rev
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply] at hk
    constructor
    · intro h1
      obtain ⟨a, ha, hae⟩ := hk.mp ⟨k, h1, rfl⟩
      exact Fin.rev_injective hae ▸ ha
    · intro h2
      obtain ⟨a, ha, hae⟩ := hk.mpr ⟨k, h2, rfl⟩
      exact Fin.rev_injective hae ▸ ha
  · intro T hT
    refine ⟨T.map Fin.revPerm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard] at hT ⊢
      exact ⟨Finset.subset_univ _, by simp [hT.2]⟩
    · ext k
      simp [Fin.rev_rev]
  · intro _ _; rfl

omit [DecidableEq ι] in
lemma trace_isHermitian_im {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : M.trace.im = 0 := by
  have h1 : star M.trace = M.trace := by
    rw [← Matrix.trace_conjTranspose, hM.eq]
  have h2 : M.trace.im = -M.trace.im := by
    have := congrArg Complex.im h1
    simpa [Complex.conj_im] using this.symm
  linarith

lemma wordAvg_im (n m : ℕ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (wordAvg n m A B).im = 0 := by
  unfold wordAvg
  rw [Complex.mul_im]
  have htr : (wordSum n m A B).trace.im = 0 := trace_isHermitian_im (wordSum_isHermitian n m hA hB)
  have hc : ((Nat.choose (n + m) m : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  rw [htr, hc]; ring

lemma wordSum_swap (n m : ℕ) (A B : Matrix ι ι ℂ) :
    wordSum n m A B = wordSum m n B A := by
  unfold wordSum
  let e : Fin (n + m) ≃ Fin (m + n) := finCongr (Nat.add_comm n m)
  refine Finset.sum_bij (fun S _ => (Sᶜ).map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hS.2]
    omega
  · intro S1 _ S2 _ h
    ext k
    have hk := Finset.ext_iff.mp h (e k)
    simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding] at hk
    constructor
    · intro h1
      by_contra h2
      obtain ⟨a, ha, hae⟩ := hk.mpr ⟨k, h2, rfl⟩
      exact ha (e.injective hae ▸ h1)
    · intro h2
      by_contra h1
      obtain ⟨a, ha, hae⟩ := hk.mp ⟨k, h1, rfl⟩
      exact ha (e.injective hae ▸ h2)
  · intro T hT
    refine ⟨(T.map e.symm.toEmbedding)ᶜ, ?_, ?_⟩
    · rw [Finset.mem_powersetCard] at hT ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_compl, Finset.card_map, Fintype.card_fin, hT.2]
      omega
    · ext k
      simp only [compl_compl, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_apply_eq]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        simpa using hb
      · intro hk
        exact ⟨e.symm k, ⟨k, hk, rfl⟩, e.apply_symm_apply k⟩
  · intro S _
    unfold wordProd
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      have hmem : (⟨i, by simpa using h2⟩ : Fin (m + n)) ∈ (Sᶜ).map e.toEmbedding ↔
          (⟨i, by simpa using h1⟩ : Fin (n + m)) ∉ S := by
        simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨a, ha, hae⟩
          have : a = ⟨i, by simpa using h1⟩ := by
            ext; simpa [e] using congrArg Fin.val hae
          rwa [← this]
        · intro hnot
          exact ⟨⟨i, by simpa using h1⟩, hnot, by ext; simp [e]⟩
      by_cases hS : (⟨i, by simpa using h1⟩ : Fin (n + m)) ∈ S
      · have hnot : (⟨i, by simpa using h2⟩ : Fin (m + n)) ∉ (Sᶜ).map e.toEmbedding := by
          rw [hmem]; exact not_not.mpr hS
        change (if (⟨i, by simpa using h1⟩ : Fin (n + m)) ∈ S then B else A) =
          if (⟨i, by simpa using h2⟩ : Fin (m + n)) ∈ (Sᶜ).map e.toEmbedding then A else B
        simp only [hS, hnot, ↓reduceIte]
      · have hyes : (⟨i, by simpa using h2⟩ : Fin (m + n)) ∈ (Sᶜ).map e.toEmbedding := by
          rw [hmem]; exact hS
        change (if (⟨i, by simpa using h1⟩ : Fin (n + m)) ∈ S then B else A) =
          if (⟨i, by simpa using h2⟩ : Fin (m + n)) ∈ (Sᶜ).map e.toEmbedding then A else B
        simp only [hS, hyes, ↓reduceIte]

lemma wordAvg_swap (n m : ℕ) (A B : Matrix ι ι ℂ) :
    wordAvg n m A B = wordAvg m n B A := by
  unfold wordAvg
  rw [wordSum_swap, Nat.add_comm n m, Nat.choose_symm_add]

lemma wordProd_of_commute (n m : ℕ) {A B : Matrix ι ι ℂ} (hAB : A * B = B * A)
    {S : Finset (Fin (n + m))} (hS : S.card = m) :
    wordProd n m A B S = A ^ n * B ^ m := by
  have hcomm : Commute A B := hAB
  have hgen : ∀ l : List (Fin (n + m)),
      (l.map fun k => if k ∈ S then B else A).prod =
        A ^ (l.countP fun k => decide (k ∉ S)) * B ^ (l.countP fun k => decide (k ∈ S)) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        have hc1 : ((x :: xs).countP fun k => decide (k ∉ S)) =
            xs.countP (fun k => decide (k ∉ S)) := by simp [hx]
        have hc2 : ((x :: xs).countP fun k => decide (k ∈ S)) =
            xs.countP (fun k => decide (k ∈ S)) + 1 := by simp [hx]
        rw [hc1, hc2, ← Matrix.mul_assoc, (hcomm.pow_left _).symm.eq, Matrix.mul_assoc, pow_succ']
      · simp only [hx, ↓reduceIte]
        have hc1 : ((x :: xs).countP fun k => decide (k ∉ S)) =
            xs.countP (fun k => decide (k ∉ S)) + 1 := by simp [hx]
        have hc2 : ((x :: xs).countP fun k => decide (k ∈ S)) =
            xs.countP (fun k => decide (k ∈ S)) := by simp [hx]
        rw [hc1, hc2, ← Matrix.mul_assoc, pow_succ']
  unfold wordProd
  rw [hgen (List.finRange (n + m))]
  have hc1 : ((List.finRange (n + m)).countP fun k => decide (k ∈ S)) = m := by
    rw [List.countP_eq_length_filter]
    have hnd : ((List.finRange (n + m)).filter fun k => decide (k ∈ S)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have heq : ((List.finRange (n + m)).filter fun k => decide (k ∈ S)).toFinset = S := by
      ext k; simp
    rw [heq, hS]
  have hc2 : ((List.finRange (n + m)).countP fun k => decide (k ∉ S)) = n := by
    have hsum := List.length_eq_countP_add_countP (l := List.finRange (n + m))
      (p := fun k => decide (k ∈ S))
    simp only [List.length_finRange, hc1] at hsum
    have hnot : (fun k : Fin (n + m) => decide (k ∉ S)) =
        (fun k : Fin (n + m) => !decide (k ∈ S)) := by
      funext k; simp
    have hnot' : (fun a : Fin (n + m) => decide ¬decide (a ∈ S) = true) =
        (fun k : Fin (n + m) => !decide (k ∈ S)) := by
      funext k; simp
    rw [hnot]
    rw [hnot'] at hsum
    omega
  rw [hc1, hc2]

lemma wordAvg_of_commute (n m : ℕ) {A B : Matrix ι ι ℂ} (hAB : A * B = B * A) :
    wordAvg n m A B = (A ^ n * B ^ m).trace := by
  unfold wordAvg wordSum
  have hsum : ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard m, wordProd n m A B S =
      (Nat.choose (n + m) m : ℂ) • (A ^ n * B ^ m) := by
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard m, wordProd n m A B S
        = ∑ _S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard m, (A ^ n * B ^ m) := by
          refine Finset.sum_congr rfl fun S hS => wordProd_of_commute n m hAB
            (Finset.mem_powersetCard.mp hS).2
      _ = (Nat.choose (n + m) m : ℂ) • (A ^ n * B ^ m) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            Nat.cast_smul_eq_nsmul]
  rw [hsum, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
  have hpos : (Nat.choose (n + m) m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left m n)).ne'
  rw [inv_mul_cancel₀ hpos, one_mul]

end Words

section MatrixRpow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real fractional power `A ^ r` of a Hermitian matrix via continuous functional calculus. -/
def matRpow (A : Matrix ι ι ℂ) (r : ℝ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => x ^ r) A

/-- Alternating fractional-power trace `Tr((A^{n/m} B)^m)`. -/
def altTrace (n m : ℕ) (A B : Matrix ι ι ℂ) : ℂ :=
  ((matRpow A ((n : ℝ) / (m : ℝ)) * B) ^ m).trace

lemma matRpow_eq_isHermitian_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) :
    matRpow A r = hA.cfc (fun x : ℝ => x ^ r) :=
  hA.cfc_eq _

lemma matRpow_spectral_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) :
    matRpow A r = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.eigenvalues i) ^ r) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [matRpow_eq_isHermitian_cfc hA]
  unfold Matrix.IsHermitian.cfc
  simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]

lemma matRpow_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) :
    (matRpow A r).IsHermitian := by
  rw [matRpow_spectral_eq hA]
  unfold Matrix.IsHermitian
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Pi.star_def, Function.comp_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.mul_assoc]
  rfl

lemma matRpow_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (r : ℝ) :
    (matRpow A r).PosSemidef := by
  rw [matRpow_spectral_eq hA.isHermitian]
  have hd : (Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ r)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    simp only [Function.comp_apply]
    exact Complex.zero_le_real.mpr (Real.rpow_nonneg (hA.eigenvalues_nonneg i) r)
  exact hd.mul_mul_conjTranspose_same (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)

lemma matRpow_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (r : ℝ) :
    (matRpow A r).PosDef := by
  rw [matRpow_spectral_eq hA.isHermitian]
  have hd : (Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ r)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    simp only [Function.comp_apply]
    exact Complex.zero_lt_real.mpr (Real.rpow_pos_of_pos (hA.eigenvalues_pos i) r)
  simpa [Matrix.star_eq_conjTranspose] using
    (Unitary.isUnit_coe (U := hA.isHermitian.eigenvectorUnitary)).posDef_star_right_conjugate_iff.mpr hd

lemma matRpow_diagonal (a : ι → ℝ) (r : ℝ) :
    matRpow (Matrix.diagonal (Complex.ofReal ∘ a)) r =
      Matrix.diagonal (Complex.ofReal ∘ fun i => (a i) ^ r) := by
  have hdiag : (Matrix.diagonal (Complex.ofReal ∘ a)).IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  let U : Matrix ι ι ℂ := (hdiag.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : U * Uᴴ = 1 := unitary_mul_conjTranspose hdiag.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := unitary_conjTranspose_mul hdiag.eigenvectorUnitary
  have hspec_eq : Matrix.diagonal (Complex.ofReal ∘ a) =
      U * Matrix.diagonal (Complex.ofReal ∘ hdiag.eigenvalues) * Uᴴ :=
    spectral_eq hdiag
  have hcomm : Matrix.diagonal (Complex.ofReal ∘ a) * U =
      U * Matrix.diagonal (Complex.ofReal ∘ hdiag.eigenvalues) := by
    calc
      Matrix.diagonal (Complex.ofReal ∘ a) * U
        = U * Matrix.diagonal (Complex.ofReal ∘ hdiag.eigenvalues) * (Uᴴ * U) := by
          conv_lhs => rw [hspec_eq]
          simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (Complex.ofReal ∘ hdiag.eigenvalues) := by rw [hU_mul', Matrix.mul_one]
  have hentry : ∀ i j, U i j ≠ 0 → a i = hdiag.eigenvalues j := by
    intro i j hUij
    have := congrArg (fun M : Matrix ι ι ℂ => M i j) hcomm
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at this
    have hmul : ((a i : ℂ) - (hdiag.eigenvalues j : ℂ)) * U i j = 0 := by
      linear_combination this
    have hzero : (a i : ℂ) - (hdiag.eigenvalues j : ℂ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hUij
    exact Complex.ofReal_injective (sub_eq_zero.mp hzero)
  have hcomm_r : Matrix.diagonal (Complex.ofReal ∘ fun i => (a i) ^ r) * U =
      U * Matrix.diagonal (Complex.ofReal ∘ fun i => (hdiag.eigenvalues i) ^ r) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
    by_cases hUij : U i j = 0
    · simp [hUij]
    · rw [hentry i j hUij, mul_comm]
  rw [matRpow_spectral_eq hdiag]
  calc
    U * Matrix.diagonal (Complex.ofReal ∘ fun i => (hdiag.eigenvalues i) ^ r) * Uᴴ
      = Matrix.diagonal (Complex.ofReal ∘ fun i => (a i) ^ r) * U * Uᴴ := by
        rw [← hcomm_r]
    _ = Matrix.diagonal (Complex.ofReal ∘ fun i => (a i) ^ r) := by
        rw [Matrix.mul_assoc, hU_mul, Matrix.mul_one]

lemma matRpow_conj_unitary (U : Matrix.unitaryGroup ι ℂ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (r : ℝ) :
    matRpow ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) r =
      (U : Matrix ι ι ℂ) * matRpow A r * (U : Matrix ι ι ℂ)ᴴ := by
  have hcont : Continuous (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U).toStarAlgHom := by
    change Continuous fun M : Matrix ι ι ℂ => (U : Matrix ι ι ℂ) * M * star (U : Matrix ι ι ℂ)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have h := StarAlgHom.map_cfc
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U).toStarAlgHom
    (f := fun x : ℝ => x ^ r) (a := A) (by
      rw [continuousOn_iff_continuous_domRestrict]; fun_prop)
    (ha := hA) (hφ := hcont)
  simpa [matRpow, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h.symm

lemma matRpow_one {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : matRpow A 1 = A := by
  rw [matRpow_spectral_eq hA.isHermitian]
  conv_rhs => rw [spectral_eq hA.isHermitian]
  congr 2
  ext i
  simp [Real.rpow_one]

lemma conj_unitary_pow (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) (k : ℕ) :
    ((U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)ᴴ) ^ k =
      (U : Matrix ι ι ℂ) * M ^ k * (U : Matrix ι ι ℂ)ᴴ := by
  have hU1 := unitary_mul_conjTranspose U
  have hU2 := unitary_conjTranspose_mul U
  induction k with
  | zero => simp [hU1]
  | succ k ih =>
    rw [pow_succ, ih]
    calc
      (U : Matrix ι ι ℂ) * M ^ k * (U : Matrix ι ι ℂ)ᴴ *
          ((U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)ᴴ)
        = (U : Matrix ι ι ℂ) * M ^ k * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *
            M * (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * M ^ (k + 1) * (U : Matrix ι ι ℂ)ᴴ := by
          rw [hU2, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]

lemma matRpow_natCast {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {k : ℕ} (_hk : 1 ≤ k) :
    matRpow A (k : ℝ) = A ^ k := by
  rw [matRpow_spectral_eq hA.isHermitian]
  conv_rhs => rw [spectral_eq hA.isHermitian]
  rw [conj_unitary_pow, Matrix.diagonal_pow]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [Real.rpow_natCast]
  · simp [h]

lemma matRpow_add {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    matRpow A (r + s) = matRpow A r * matRpow A s := by
  rw [matRpow_spectral_eq hA.isHermitian, matRpow_spectral_eq hA.isHermitian,
    matRpow_spectral_eq hA.isHermitian]
  have hU2 := unitary_conjTranspose_mul hA.isHermitian.eigenvectorUnitary
  calc
    (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ (r + s)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
      = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          (Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ r) *
            Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ s)) *
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2
        ext i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.diagonal_apply_eq, Function.comp_apply, ← Complex.ofReal_mul]
          congr 1
          exact Real.rpow_add' (hA.eigenvalues_nonneg i) (by linarith : r + s ≠ 0)
        · simp [h]
    _ = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ r) *
          ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
            (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
          Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i) ^ s) *
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma matRpow_mul_nat {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 < r) (k : ℕ)
    (hk : 1 ≤ k) :
    (matRpow A r) ^ k = matRpow A (k * r) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ, ih, ← matRpow_add hA (mul_pos (by exact_mod_cast hk) hr) hr]
    congr 1; push_cast; ring

lemma matRpow_commute_of_commute {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAB : A * B = B * A)
    (r : ℝ) : matRpow A r * B = B * matRpow A r := by
  let U : Matrix.unitaryGroup ι ℂ := hA.eigenvectorUnitary
  have hU1 := unitary_mul_conjTranspose U
  have hU2 := unitary_conjTranspose_mul U
  let B' : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)
  have hA_eq : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) *
      (U : Matrix ι ι ℂ)ᴴ := spectral_eq hA
  have hB'_comm : Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * B' =
      B' * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by
    have h1 := congrArg (fun M => (U : Matrix ι ι ℂ)ᴴ * M * (U : Matrix ι ι ℂ)) hAB
    have hlhs : (U : Matrix ι ι ℂ)ᴴ * (A * B) * (U : Matrix ι ι ℂ) =
        Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * B' := by
      calc
        (U : Matrix ι ι ℂ)ᴴ * (A * B) * (U : Matrix ι ι ℂ)
          = (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) *
              (U : Matrix ι ι ℂ)ᴴ * B) * (U : Matrix ι ι ℂ) := by
            conv_lhs => rw [hA_eq]
        _ = ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) *
              ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * B' := by rw [hU2, Matrix.one_mul]
    have hrhs : (U : Matrix ι ι ℂ)ᴴ * (B * A) * (U : Matrix ι ι ℂ) =
        B' * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by
      calc
        (U : Matrix ι ι ℂ)ᴴ * (B * A) * (U : Matrix ι ι ℂ)
          = (U : Matrix ι ι ℂ)ᴴ * (B * ((U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) *
              (U : Matrix ι ι ℂ)ᴴ)) * (U : Matrix ι ι ℂ) := by
            conv_lhs => rw [hA_eq]
        _ = ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) *
              Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) *
              ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
        _ = B' * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by rw [hU2, Matrix.mul_one]
    exact hlhs.symm.trans (h1.trans hrhs)
  have hB'_r : Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.eigenvalues i) ^ r) * B' =
      B' * Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.eigenvalues i) ^ r) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
    by_cases hBij : B' i j = 0
    · simp [hBij]
    · have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) hB'_comm
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at hij
      have hsub : ((hA.eigenvalues i : ℂ) - (hA.eigenvalues j : ℂ)) * B' i j = 0 := by
        linear_combination hij
      have heq : hA.eigenvalues i = hA.eigenvalues j :=
        Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hBij))
      rw [heq, mul_comm]
  rw [matRpow_spectral_eq hA]
  have hB_eq : B = (U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ := by
    simp only [B']
    calc
      B = 1 * B * 1 := by simp
      _ = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * B * ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by
        rw [hU1]
      _ = (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
  conv_lhs => rw [hB_eq]
  conv_rhs => rw [hB_eq]
  calc
    (U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.eigenvalues i) ^ r) *
        (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ)
      = (U : Matrix ι ι ℂ) *
          (Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.eigenvalues i) ^ r) *
            ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * B') * (U : Matrix ι ι ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) *
          (B' * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *
            Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.eigenvalues i) ^ r)) *
          (U : Matrix ι ι ℂ)ᴴ := by
        rw [hU2, Matrix.mul_one, Matrix.mul_one, hB'_r]
    _ = (U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ *
          ((U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.eigenvalues i) ^ r) *
            (U : Matrix ι ι ℂ)ᴴ) := by
        simp only [Matrix.mul_assoc]

lemma altTrace_conj_unitary (n m : ℕ) (U : Matrix.unitaryGroup ι ℂ)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (B : Matrix ι ι ℂ) :
    altTrace n m ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)
      ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ) = altTrace n m A B := by
  unfold altTrace
  rw [matRpow_conj_unitary U hA]
  have hU2 := unitary_conjTranspose_mul U
  have hmul : (U : Matrix ι ι ℂ) * matRpow A ((n : ℝ) / (m : ℝ)) * (U : Matrix ι ι ℂ)ᴴ *
      ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * (matRpow A ((n : ℝ) / (m : ℝ)) * B) * (U : Matrix ι ι ℂ)ᴴ := by
    calc
      (U : Matrix ι ι ℂ) * matRpow A ((n : ℝ) / (m : ℝ)) * (U : Matrix ι ι ℂ)ᴴ *
          ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ)
        = (U : Matrix ι ι ℂ) * matRpow A ((n : ℝ) / (m : ℝ)) *
            ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * B * (U : Matrix ι ι ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * (matRpow A ((n : ℝ) / (m : ℝ)) * B) * (U : Matrix ι ι ℂ)ᴴ := by
          rw [hU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul, conj_unitary_pow, trace_conj_unitary]

lemma altTrace_im (n m : ℕ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (altTrace n m A B).im = 0 := by
  unfold altTrace
  set X := matRpow A ((n : ℝ) / (m : ℝ))
  have hX : X.IsHermitian := matRpow_isHermitian hA _
  have hstar : star ((X * B) ^ m).trace = ((X * B) ^ m).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow, Matrix.conjTranspose_mul,
      hB.eq, hX.eq]
    cases m with
    | zero => simp
    | succ k =>
      have hshift : ∀ r : ℕ, (X * B) ^ r * X = X * (B * X) ^ r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          calc
            (X * B) ^ (r + 1) * X = X * B * ((X * B) ^ r * X) := by
              rw [pow_succ', Matrix.mul_assoc]
            _ = X * B * (X * (B * X) ^ r) := by rw [ih]
            _ = X * ((B * X) * (B * X) ^ r) := by simp only [Matrix.mul_assoc]
            _ = X * (B * X) ^ (r + 1) := by rw [pow_succ']
      calc
        ((B * X) ^ (k + 1)).trace = (B * X * (B * X) ^ k).trace := by rw [pow_succ']
        _ = (X * (B * X) ^ k * B).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((X * B) ^ k * X * B).trace := by rw [← hshift k]
        _ = ((X * B) ^ (k + 1)).trace := by rw [Matrix.mul_assoc, ← pow_succ]
  have h2 : ((X * B) ^ m).trace.im = -((X * B) ^ m).trace.im := by
    have := congrArg Complex.im hstar
    simpa [Complex.conj_im] using this.symm
  linarith

lemma altTrace_of_commute {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hAB : A * B = B * A) :
    altTrace n m A B = (A ^ n * B ^ m).trace := by
  unfold altTrace
  have hcomm : Commute (matRpow A ((n : ℝ) / (m : ℝ))) B :=
    matRpow_commute_of_commute hA.isHermitian hAB _
  rw [hcomm.mul_pow]
  have hr : 0 < (n : ℝ) / (m : ℝ) := div_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  rw [matRpow_mul_nat hA hr m hm]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rw [mul_div_cancel₀ _ hm0, matRpow_natCast hA hn]

/-- Adding `eps • 1` preserves the eigenbasis of `A`, giving continuity of `matRpow (A + eps • 1) r`. -/
lemma matRpow_add_eps_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (ε r : ℝ) :
    matRpow (A + (ε : ℂ) • 1) r =
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.eigenvalues i + ε) ^ r) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix.unitaryGroup ι ℂ := hA.eigenvectorUnitary
  have hU1 := unitary_mul_conjTranspose U
  have hdecomp : A + (ε : ℂ) • 1 =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ fun i => hA.eigenvalues i + ε) *
        (U : Matrix ι ι ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hA]
    have h1 : (ε : ℂ) • (1 : Matrix ι ι ℂ) =
        (U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ fun _ : ι => ε) * (U : Matrix ι ι ℂ)ᴴ := by
      have hd : Matrix.diagonal (Complex.ofReal ∘ fun _ : ι => ε) = (ε : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
    have hdiag_add :
        Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) +
          Matrix.diagonal (Complex.ofReal ∘ fun _ : ι => ε) =
        Matrix.diagonal (Complex.ofReal ∘ fun i => hA.eigenvalues i + ε) := by
      ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_add]
    change (U : Matrix ι ι ℂ) *
        (Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) +
          Matrix.diagonal (Complex.ofReal ∘ fun _ : ι => ε)) *
        (U : Matrix ι ι ℂ)ᴴ = _
    rw [hdiag_add]
  have hdiag_herm : (Matrix.diagonal (Complex.ofReal ∘ fun i => hA.eigenvalues i + ε)).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
  rw [hdecomp, matRpow_conj_unitary U hdiag_herm r, matRpow_diagonal]

lemma tendsto_matRpow_add_eps {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun ε : ℝ => matRpow (A + (ε : ℂ) • 1) r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (matRpow A r)) := by
  have hEq : (fun ε : ℝ => matRpow (A + (ε : ℂ) • 1) r) =
      fun ε => (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i + ε) ^ r) *
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    ext ε i j
    rw [matRpow_add_eps_eq hA.isHermitian ε r]
  rw [hEq, matRpow_spectral_eq hA.isHermitian]
  have hcont : Continuous fun ε : ℝ =>
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (Complex.ofReal ∘ fun i => (hA.isHermitian.eigenvalues i + ε) ^ r) *
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    apply Continuous.mul
    · apply Continuous.mul continuous_const
      refine continuous_pi fun i => continuous_pi fun j => ?_
      by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        exact Complex.continuous_ofReal.comp
          ((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hr.le)
      · simp only [Matrix.diagonal_apply_ne _ h]
        exact continuous_const
    · exact continuous_const
  have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [Function.comp_def] using h0

omit [Fintype ι] in
lemma posDef_add_eps {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (A + (ε : ℂ) • 1).PosDef :=
  Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hε))

/-- Continuity extension: any inequality `altTrace <= wordAvg` valid for `A.PosDef` extends to `A.PosSemidef`. -/
lemma bmv_posSemidef_of_posDef {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {B : Matrix ι ι ℂ}
    (hPD : ∀ A : Matrix ι ι ℂ, A.PosDef → (altTrace n m A B).re ≤ (wordAvg n m A B).re)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (altTrace n m A B).re ≤ (wordAvg n m A B).re := by
  have hr : 0 < (n : ℝ) / (m : ℝ) := div_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  have ht_alt : Filter.Tendsto (fun ε : ℝ => (altTrace n m (A + (ε : ℂ) • 1) B).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (altTrace n m A B).re) := by
    have htr : Continuous fun M : Matrix ι ι ℂ => ((M * B) ^ m).trace.re := by
      refine Complex.continuous_re.comp ?_
      unfold Matrix.trace Matrix.diag
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hp : Continuous fun M : Matrix ι ι ℂ => (M * B) ^ m :=
        (continuous_id.mul continuous_const).pow m
      exact (continuous_apply i).comp ((continuous_apply i).comp hp)
    exact (htr.continuousAt.tendsto.comp (tendsto_matRpow_add_eps hA hr))
  have ht_avg : Filter.Tendsto (fun ε : ℝ => (wordAvg n m (A + (ε : ℂ) • 1) B).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (wordAvg n m A B).re) := by
    have hcont : Continuous fun ε : ℝ => (wordAvg n m (A + (ε : ℂ) • 1) B).re := by
      refine Complex.continuous_re.comp (continuous_const.mul ?_)
      unfold Matrix.trace Matrix.diag
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hws : Continuous fun ε : ℝ => wordSum n m (A + (ε : ℂ) • 1) B := by
        unfold wordSum
        refine continuous_finsetSum _ fun S _ => ?_
        unfold wordProd
        have hlist : ∀ l : List (Fin (n + m)),
            Continuous fun ε : ℝ =>
              (l.map fun k => if k ∈ S then B else A + (ε : ℂ) • 1).prod := by
          intro l
          induction l with
          | nil => simpa using continuous_const
          | cons x xs ih =>
            simp only [List.map_cons, List.prod_cons]
            refine Continuous.mul ?_ ih
            split_ifs
            · exact continuous_const
            · exact continuous_const.add ((Complex.continuous_ofReal).smul continuous_const)
        exact hlist _
      exact (continuous_apply i).comp ((continuous_apply i).comp hws)
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h0
  have hfreq : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (altTrace n m (A + (ε : ℂ) • 1) B).re ≤ (wordAvg n m (A + (ε : ℂ) • 1) B).re := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hPD (A + (ε : ℂ) • 1) (posDef_add_eps hA (Set.mem_Ioi.mp hε))
  exact le_of_tendsto_of_tendsto ht_alt ht_avg hfreq

end MatrixRpow

section SpectralExpansion

/-- Composition count `N_{n, m} = choose (n + m - 1) (m - 1)`. -/
def compCount (n m : ℕ) : ℕ :=
  Nat.choose (n + m - 1) (m - 1)

/-- All weak compositions of `n` into `m` nonnegative parts. -/
def compositions (n m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter fun c => ∑ j, c j = n

/-- Complete homogeneous symmetric polynomial `h_n(x_0, ..., x_{m-1})`. -/
def homSym (n m : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ c ∈ compositions n m, ∏ j : Fin m, (x j) ^ (c j)

/-- Defect kernel `D_{n, m}(x) = h_n(x) - N_{n, m} * (prod x)^{n / m}`. -/
def defectD (n m : ℕ) (x : Fin m → ℝ) : ℝ :=
  homSym n m x - (compCount n m : ℝ) * (∏ j : Fin m, x j) ^ ((n : ℝ) / (m : ℝ))

/-- Cyclic matrix product `B_{i_0 i_1} B_{i_1 i_2} ... B_{i_{m-1} i_0}`. -/
def cycProd {ι : Type*} {m : ℕ} (B : Matrix ι ι ℂ) (idx : Fin m → ι) : ℂ :=
  ∏ k : Fin m, B (idx k) (idx ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)

/-- Helper equivalence for cyclic shifts in `Fin N` avoiding a marked position `j`. -/
def finCyclicShift {N : ℕ} (hN : 1 ≤ N) (j : Fin N) : Fin (N - 1) ≃ {x : Fin N // x ≠ j} where
  toFun r :=
    ⟨⟨(j.val + 1 + r.val) % N, Nat.mod_lt _ (by omega)⟩, by
      intro hEq
      have hval : (j.val + 1 + r.val) % N = j.val := congrArg Fin.val hEq
      by_cases hlt : j.val + 1 + r.val < N
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hmod : (j.val + 1 + r.val) % N = j.val + 1 + r.val - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval; omega⟩
  invFun x :=
    ⟨if j.val < x.val.val then x.val.val - j.val - 1 else x.val.val + N - j.val - 1, by
      have hne : x.val.val ≠ j.val := fun h => x.property (Fin.ext h)
      split_ifs <;> omega⟩
  left_inv r := by
    ext
    simp only
    by_cases hlt : j.val + 1 + r.val < N
    · have hmod : (j.val + 1 + r.val) % N = j.val + 1 + r.val := Nat.mod_eq_of_lt hlt
      rw [hmod]
      have hgt : j.val < j.val + 1 + r.val := by omega
      simp only [hgt, ↓reduceIte]; omega
    · have hmod : (j.val + 1 + r.val) % N = j.val + 1 + r.val - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hng : ¬ j.val < j.val + 1 + r.val - N := by omega
      simp only [hng, ↓reduceIte]; omega
  right_inv x := by
    ext
    simp only
    have hne : x.val.val ≠ j.val := fun h => x.property (Fin.ext h)
    split_ifs with h
    · have h1 : j.val + 1 + (x.val.val - j.val - 1) = x.val.val := by omega
      rw [h1, Nat.mod_eq_of_lt x.val.isLt]
    · have h1 : j.val + 1 + (x.val.val + N - j.val - 1) = x.val.val + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.val.isLt]

/-- Product of `B * diag(a)^(c_k)` over `k = 0 .. m-1` has exact cyclic expansion. -/
lemma trace_comp_prod_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 1 ≤ m) (a : ι → ℝ) (B : Matrix ι ι ℂ) (c : Fin m → ℕ) :
    (((List.finRange m).map fun k =>
        B * (Matrix.diagonal (Complex.ofReal ∘ a)) ^ (c k)).prod).trace =
      ∑ idx : Fin m → ι, cycProd B idx * ((∏ k : Fin m, (a (idx k)) ^ (c k) : ℝ) : ℂ) := by
  have hdiag_pow : ∀ r : ℕ, (Matrix.diagonal (Complex.ofReal ∘ a)) ^ r =
      Matrix.diagonal (fun i => ((a i ^ r : ℝ) : ℂ)) := by
    intro r
    induction r with
    | zero =>
      ext i j; by_cases h : i = j <;> simp [h]
    | succ r ih =>
      rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; simp [pow_succ]
  -- Entry `(i, j)` of a product of `t >= 1` matrices `M 0 * ... * M (t-1)`.
  have hprod_entry : ∀ (t : ℕ) (M : Fin (t + 1) → Matrix ι ι ℂ) (i j : ι),
      ((List.finRange (t + 1)).map M).prod i j =
        ∑ f : Fin t → ι,
          M 0 i (if h0 : 0 < t then f ⟨0, h0⟩ else j) *
            ∏ k : Fin t,
              M k.succ (f k) (if hk : k.val + 1 < t then f ⟨k.val + 1, hk⟩ else j) := by
    intro t
    induction t with
    | zero =>
      intro M i j
      simp [List.finRange_succ]
    | succ t' ih =>
      intro M i j
      have hstep : ((List.finRange (t' + 2)).map M).prod =
          M 0 * ((List.finRange (t' + 1)).map (fun k : Fin (t' + 1) => M k.succ)).prod := by
        rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
        rfl
      rw [hstep, Matrix.mul_apply]
      simp_rw [ih (fun k => M k.succ) _ j, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      let e : ι × (Fin t' → ι) ≃ (Fin (t' + 1) → ι) :=
        { toFun := fun ⟨x, g⟩ k => Fin.cases x g k
          invFun := fun f => (f 0, fun k => f k.succ)
          left_inv := fun ⟨x, g⟩ => by ext <;> simp
          right_inv := fun f => by ext k; refine Fin.cases ?_ ?_ k <;> simp }
      refine Fintype.sum_equiv e _ _ fun ⟨x, g⟩ => ?_
      have hprod_split :
          ∏ k : Fin (t' + 1),
            M k.succ (e (x, g) k)
              (if hk : k.val + 1 < t' + 1 then e (x, g) ⟨k.val + 1, hk⟩ else j) =
          M (Fin.succ 0) x (if h0 : 0 < t' then g ⟨0, h0⟩ else j) *
            ∏ k : Fin t',
              M k.succ.succ (g k)
                (if hk : k.val + 1 < t' then g ⟨k.val + 1, hk⟩ else j) := by
        rw [Fin.prod_univ_succ]
        congr 1
        · simp only [Fin.val_zero, zero_add, e, Equiv.coe_fn_mk, Fin.cases_zero]
          split_ifs with h1 h2
          · change M (Fin.succ 0) x (Fin.cases x g (Fin.succ ⟨0, h2⟩)) = _; simp
          · omega
          · omega
          · rfl
        · refine Finset.prod_congr rfl fun k _ => ?_
          simp only [Fin.val_succ, e, Equiv.coe_fn_mk, Fin.cases_succ]
          split_ifs with h1 h2
          · have hsub : (⟨k.val + 1 + 1, h1⟩ : Fin (t' + 1)) = Fin.succ ⟨k.val + 1, h2⟩ := rfl
            rw [hsub, Fin.cases_succ]
          · omega
          · omega
          · rfl
      have hleft : (if h0 : 0 < t' + 1 then e (x, g) ⟨0, h0⟩ else j) = x := by
        simp [e]
      rw [hleft, hprod_split]
  -- Write `m = t + 1`!
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  unfold Matrix.trace Matrix.diag
  let M : Fin (t + 1) → Matrix ι ι ℂ := fun k => B * Matrix.diagonal (fun i => ((a i ^ c k : ℝ) : ℂ))
  have hMeq : (fun k : Fin (t + 1) => B * (Matrix.diagonal (Complex.ofReal ∘ a)) ^ (c k)) = M := by
    ext k i j; simp [M, hdiag_pow]
  rw [hMeq]
  simp_rw [hprod_entry t M _ _]
  rw [← Fintype.sum_prod_type']
  let e : ι × (Fin t → ι) ≃ (Fin (t + 1) → ι) :=
    { toFun := fun ⟨x, g⟩ k => Fin.cases x g k
      invFun := fun f => (f 0, fun k => f k.succ)
      left_inv := fun ⟨x, g⟩ => by ext <;> simp
      right_inv := fun f => by ext k; refine Fin.cases ?_ ?_ k <;> simp }
  let rot : (Fin (t + 1) → ι) ≃ (Fin (t + 1) → ι) :=
    { toFun := fun idx k => idx ⟨(k.val + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩
      invFun := fun idx k => idx ⟨(k.val + t) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩
      left_inv := fun idx => by
        funext k; dsimp only; congr 1; apply Fin.ext; dsimp only
        have hmod : ((k.val + t) % (t + 1) + 1) % (t + 1) = (k.val + t + 1) % (t + 1) :=
          Nat.mod_add_mod _ _ _
        rw [hmod]
        have h1 : k.val + t + 1 = k.val + (t + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun idx => by
        funext k; dsimp only; congr 1; apply Fin.ext; dsimp only
        have hmod : ((k.val + 1) % (t + 1) + t) % (t + 1) = (k.val + 1 + t) % (t + 1) :=
          Nat.mod_add_mod _ _ _
        rw [hmod]
        have h1 : k.val + 1 + t = k.val + (t + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
  refine Fintype.sum_equiv (e.trans rot) _ _ fun ⟨x, g⟩ => ?_
  set idx := e (x, g)
  have hMprod :
      M 0 x (if h0 : 0 < t then g ⟨0, h0⟩ else x) *
        ∏ k : Fin t, M k.succ (g k) (if hk : k.val + 1 < t then g ⟨k.val + 1, hk⟩ else x) =
      ∏ k : Fin (t + 1), M k (idx k) (idx ⟨(k.val + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩) := by
    rw [Fin.prod_univ_succ]
    congr 1
    · have h0 : idx 0 = x := by simp [idx, e]
      have h1 : idx ⟨(0 + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ =
          if h0 : 0 < t then g ⟨0, h0⟩ else x := by
        split_ifs with h
        · have hm1 : (⟨(0 + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ : Fin (t + 1)) =
              Fin.succ ⟨0, h⟩ := by
            ext; simp [Nat.mod_eq_of_lt (by omega : 1 < t + 1)]
          rw [hm1]; simp [idx, e]
        · have ht0 : t = 0 := by omega
          subst ht0; simp [idx, e]
      rw [h0]; exact congrArg (M 0 x) h1.symm
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hk1 : idx k.succ = g k := by simp [idx, e]
      have hk2 : idx ⟨(k.succ.val + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ =
          if hk : k.val + 1 < t then g ⟨k.val + 1, hk⟩ else x := by
        split_ifs with h
        · have hm1 : (⟨(k.succ.val + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ : Fin (t + 1)) =
              Fin.succ ⟨k.val + 1, h⟩ := by
            ext; simp [Fin.val_succ, Nat.mod_eq_of_lt (by omega : k.val + 1 + 1 < t + 1)]
          rw [hm1]; simp [idx, e]
        · have hm1 : (⟨(k.succ.val + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ : Fin (t + 1)) = 0 := by
            ext; simp [Fin.val_succ]; have : k.val + 1 + 1 = t + 1 := by omega
            rw [this, Nat.mod_self]
          rw [hm1]; simp [idx, e]
      rw [hk1, hk2]
  rw [hMprod]
  simp only [M, Matrix.mul_diagonal, Finset.prod_mul_distrib]
  have hcyc : ∏ k : Fin (t + 1), B (idx k) (idx ⟨(k.val + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩) =
      cycProd B (rot idx) := by
    unfold cycProd
    let shift : Fin (t + 1) ≃ Fin (t + 1) :=
      { toFun := fun k => ⟨(k.val + t) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩
        invFun := fun k => ⟨(k.val + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩
        left_inv := fun k => by
          apply Fin.ext; simp only [Nat.mod_add_mod]
          have h1 : k.val + t + 1 = k.val + (t + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun k => by
          apply Fin.ext; dsimp only
          have hmod : ((k.val + 1) % (t + 1) + t) % (t + 1) = (k.val + 1 + t) % (t + 1) :=
            Nat.mod_add_mod _ _ _
          rw [hmod]
          have h1 : k.val + 1 + t = k.val + (t + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
    refine Fintype.prod_equiv shift _ _ fun k => ?_
    simp only [shift, rot, Equiv.coe_fn_mk]
    have h1 : ((k.val + t) % (t + 1) + 1) % (t + 1) = k.val := by
      rw [Nat.mod_add_mod]
      have : k.val + t + 1 = k.val + (t + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    have h2 : (((k.val + t) % (t + 1) + 1) % (t + 1) + 1) % (t + 1) = (k.val + 1) % (t + 1) := by
      rw [h1]
    congr 2
    · exact Fin.ext h1.symm
    · exact Fin.ext h2.symm
  have hpow : ∏ k : Fin (t + 1),
      ((a (idx ⟨(k.val + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩) ^ c k : ℝ) : ℂ) =
      ((∏ k : Fin (t + 1), a (rot idx k) ^ c k : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    rfl
  rw [hcyc, hpow]
  rfl

/-- Trace of a list product is invariant under cyclic rotation of the list. -/
lemma trace_list_prod_rotate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (r : ℕ) :
    (l.rotate r).prod.trace = l.prod.trace := by
  have h1 : ∀ l : List (Matrix ι ι ℂ), (l.rotate 1).prod.trace = l.prod.trace := by
    intro l
    cases l with
    | nil => simp
    | cons x xs =>
      rw [List.rotate_cons_succ, List.rotate_zero, List.prod_append, List.prod_cons, List.prod_nil,
        Matrix.mul_one, List.prod_cons, Matrix.trace_mul_comm]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← List.rotate_rotate, h1, ih]

/-- Shifting embedding `Fin ((n - r) + t) ↪ Fin (n + (t + 1))` mapping `k ↦ r + 1 + k`. -/
def finShiftEmb (n t r : ℕ) (hr : r ≤ n) : Fin ((n - r) + t) ↪ Fin (n + (t + 1)) where
  toFun k := ⟨r + 1 + k.val, by have := k.isLt; omega⟩
  inj' a b h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    ext; omega

@[simp] lemma finShiftEmb_val (n t r : ℕ) (hr : r ≤ n) (k : Fin ((n - r) + t)) :
    (finShiftEmb n t r hr k).val = r + 1 + k.val := rfl

/-- Bijection between subsets of `Fin (n + m - 1)` of size `m - 1` and compositions of `n` into `m` parts,
preserving the product of `B` and `A` runs. -/
lemma sum_word_starting_B_eq_sum_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n m : ℕ) (hm : 1 ≤ m) (A B : Matrix ι ι ℂ) :
    ∑ T ∈ (Finset.univ : Finset (Fin (n + m - 1))).powersetCard (m - 1),
      (B * ((List.finRange (n + m - 1)).map fun k => if k ∈ T then B else A).prod).trace =
      ∑ c ∈ compositions n m,
        (((List.finRange m).map fun k => B * A ^ (c k)).prod).trace := by
  suffices hmat : ∀ (t : ℕ) (n : ℕ),
      ∑ T ∈ (Finset.univ : Finset (Fin (n + t))).powersetCard t,
        B * ((List.finRange (n + t)).map fun k => if k ∈ T then B else A).prod =
        ∑ c ∈ compositions n (t + 1), ((List.finRange (t + 1)).map fun k => B * A ^ (c k)).prod by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hsub1 : n + (t + 1) - 1 = n + t := by omega
    have hsub2 : t + 1 - 1 = t := by omega
    simp_rw [← Matrix.trace_sum]
    congr 1
    simpa [hsub1, hsub2] using hmat t n
  intro t
  induction t with
  | zero =>
    intro n
    have hT : (Finset.univ : Finset (Fin (n + 0))).powersetCard 0 = {∅} := by simp
    have hC : compositions n 1 = {fun _ => n} := by
      ext c
      simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · rintro ⟨_, h⟩; ext k; fin_cases k; exact h
      · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self n, rfl⟩
    rw [hT, hC, Finset.sum_singleton, Finset.sum_singleton]
    have hprodA : ∀ r : ℕ, ((List.finRange r).map fun _ => A).prod = A ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, pow_succ']
        exact congrArg (A * ·) ih
    simp only [Finset.notMem_empty, ↓reduceIte, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [hprodA (n + 0), Nat.add_zero]
  | succ t ih =>
    intro n
    have hlhs :
        ∑ T ∈ (Finset.univ : Finset (Fin (n + (t + 1)))).powersetCard (t + 1),
          B * ((List.finRange (n + (t + 1))).map fun k => if k ∈ T then B else A).prod =
        ∑ r ∈ Finset.range (n + 1),
          (B * A ^ r) *
            ∑ T' ∈ (Finset.univ : Finset (Fin ((n - r) + t))).powersetCard t,
              B * ((List.finRange ((n - r) + t)).map fun k => if k ∈ T' then B else A).prod := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma']
      symm
      refine Finset.sum_bij
        (fun p hp => insert (⟨p.1, by
            have hr := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1; omega⟩ : Fin (n + (t + 1)))
          (p.2.map (finShiftEmb n t p.1 (by
            have hr := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1; omega)))) ?_ ?_ ?_ ?_
      · intro ⟨r, T'⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hp
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem, Finset.card_map, hp.2.2]
        simp only [Finset.mem_map, Fin.ext_iff, finShiftEmb_val, not_exists, not_and]
        intro k _ h; omega
      · intro ⟨r1, T1⟩ hp1 ⟨r2, T2⟩ hp2 heq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hp1 hp2
        have hr1_le : r1 ≤ n := by omega
        have hr2_le : r2 ≤ n := by omega
        have hmin1 : ∀ x : Fin (n + (t + 1)),
            x ∈ insert (⟨r1, by omega⟩ : Fin (n + (t + 1))) (T1.map (finShiftEmb n t r1 hr1_le)) →
            r1 ≤ x.val := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact le_rfl
          · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
            rw [finShiftEmb_val]; omega
        have hmin2 : ∀ x : Fin (n + (t + 1)),
            x ∈ insert (⟨r2, by omega⟩ : Fin (n + (t + 1))) (T2.map (finShiftEmb n t r2 hr2_le)) →
            r2 ≤ x.val := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact le_rfl
          · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
            rw [finShiftEmb_val]; omega
        have hr12 : r1 ≤ r2 := by
          apply hmin1 ⟨r2, by omega⟩
          dsimp only at heq
          rw [heq]; exact Finset.mem_insert_self _ _
        have hr21 : r2 ≤ r1 := by
          apply hmin2 ⟨r1, by omega⟩
          dsimp only at heq
          rw [← heq]; exact Finset.mem_insert_self _ _
        have hr : r1 = r2 := le_antisymm hr12 hr21
        subst hr
        congr 1
        ext k
        have hk := Finset.ext_iff.mp heq (finShiftEmb n t r1 hr1_le k)
        simp only [Finset.mem_insert, Finset.mem_map, Fin.ext_iff, finShiftEmb_val] at hk
        constructor
        · intro h1
          rcases hk.mp (Or.inr ⟨k, h1, rfl⟩) with hbad | ⟨a, ha, hae⟩
          · omega
          · have : a = k := by ext; omega
            rwa [← this]
        · intro h2
          rcases hk.mpr (Or.inr ⟨k, h2, rfl⟩) with hbad | ⟨a, ha, hae⟩
          · omega
          · have : a = k := by ext; omega
            rwa [← this]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hne : T.Nonempty := Finset.card_pos.mp (by omega)
        let rFin := T.min' hne
        have hr_le : rFin.val ≤ n := by
          have hsub : T ⊆ Finset.univ.filter fun x : Fin (n + (t + 1)) => rFin.val ≤ x.val := by
            intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.min'_le x hx⟩
          have hcard := Finset.card_le_card hsub
          have hfcard : (Finset.univ.filter fun x : Fin (n + (t + 1)) => rFin.val ≤ x.val).card =
              (n + (t + 1)) - rFin.val := by
            let e : {x : Fin (n + (t + 1)) // rFin.val ≤ x.val} ≃ Fin ((n + (t + 1)) - rFin.val) :=
              { toFun := fun ⟨x, hx⟩ => ⟨x.val - rFin.val, by have := x.isLt; omega⟩
                invFun := fun y => ⟨⟨rFin.val + y.val, by have := y.isLt; have := rFin.isLt; omega⟩,
                  by dsimp only; omega⟩
                left_inv := fun ⟨x, hx⟩ => by ext; simp; omega
                right_inv := fun y => by ext; simp }
            rw [← Fintype.card_coe, Fintype.card_congr ((Equiv.subtypeEquivRight (by simp)).trans e),
              Fintype.card_fin]
          omega
        let T' : Finset (Fin ((n - rFin.val) + t)) :=
          Finset.univ.filter fun k => finShiftEmb n t rFin.val hr_le k ∈ T
        have hmem_sig : (⟨rFin.val, T'⟩ : Σ r : ℕ, Finset (Fin ((n - r) + t))) ∈
            (Finset.range (n + 1)).sigma fun r => (Finset.univ : Finset (Fin ((n - r) + t))).powersetCard t := by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard]
          refine ⟨by omega, Finset.subset_univ _, ?_⟩
          have hbij : T'.card = (T.erase rFin).card := by
            refine Finset.card_bij (fun k _ => finShiftEmb n t rFin.val hr_le k) ?_ ?_ ?_
            · intro k hk
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hk
              refine Finset.mem_erase.mpr ⟨?_, hk⟩
              intro h
              have hval := congrArg Fin.val h
              rw [finShiftEmb_val] at hval; omega
            · intro a _ b _ h
              exact (finShiftEmb n t rFin.val hr_le).injective h
            · intro x hx
              rw [Finset.mem_erase] at hx
              have hle : rFin.val ≤ x.val := T.min'_le x hx.2
              have hlt : rFin.val < x.val := Nat.lt_of_le_of_ne hle (fun h => hx.1 (Fin.ext h.symm))
              have hx_lt : x.val < n + (t + 1) := x.isLt
              have hEqx : finShiftEmb n t rFin.val hr_le ⟨x.val - rFin.val - 1, by omega⟩ = x := by
                ext; rw [finShiftEmb_val]; dsimp only; omega
              refine ⟨⟨x.val - rFin.val - 1, by omega⟩, ?_, hEqx⟩
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hEqx]
              exact hx.2
          rw [hbij, Finset.card_erase_of_mem (T.min'_mem hne), hT.2]
          omega
        refine ⟨⟨rFin.val, T'⟩, hmem_sig, ?_⟩
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, T', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact T.min'_mem hne
          · exact hk
        · intro hx
          by_cases hxr : x = rFin
          · left; exact hxr
          · right
            have hle : rFin.val ≤ x.val := T.min'_le x hx
            have hlt : rFin.val < x.val := Nat.lt_of_le_of_ne hle (fun h => hxr (Fin.ext h.symm))
            have hx_lt : x.val < n + (t + 1) := x.isLt
            have hEqx : finShiftEmb n t rFin.val hr_le ⟨x.val - rFin.val - 1, by omega⟩ = x := by
              ext; rw [finShiftEmb_val]; dsimp only; omega
            refine ⟨⟨x.val - rFin.val - 1, by omega⟩, ?_, hEqx⟩
            rw [hEqx]; exact hx
      · intro ⟨r, T'⟩ hp
        have hr_lt : r < n + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
        have hr_le : r ≤ n := by omega
        set T : Finset (Fin (n + (t + 1))) :=
          insert (⟨r, by omega⟩ : Fin (n + (t + 1))) (T'.map (finShiftEmb n t r hr_le))
        have hsplit : ((List.finRange (n + (t + 1))).map fun k => if k ∈ T then B else A) =
            List.replicate r A ++ [B] ++
              ((List.finRange ((n - r) + t)).map fun k => if k ∈ T' then B else A) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2
            simp only [List.getElem_map, List.getElem_finRange]
            have hi_lt : i < n + (t + 1) := by simpa using h1
            by_cases hi1 : i < r
            · have hnot : (⟨i, hi_lt⟩ : Fin (n + (t + 1))) ∉ T := by
                simp only [T, Finset.mem_insert, Finset.mem_map, Fin.ext_iff, finShiftEmb_val,
                  not_or, not_exists, not_and]
                exact ⟨by omega, fun k _ h => by omega⟩
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_replicate]
              change (if (⟨i, hi_lt⟩ : Fin (n + (t + 1))) ∈ T then B else A) = A
              simp only [hnot, ↓reduceIte]
            · by_cases hi2 : i = r
              · subst hi2
                have hmem : (⟨i, hi_lt⟩ : Fin (n + (t + 1))) ∈ T := Finset.mem_insert_self _ _
                rw [List.getElem_append_left (by simp),
                  List.getElem_append_right (by simp)]
                change (if (⟨i, hi_lt⟩ : Fin (n + (t + 1))) ∈ T then B else A) = _
                simp only [hmem, ↓reduceIte, List.length_replicate, Nat.sub_self,
                  List.getElem_cons_zero]
              · have hlt : r < i := by omega
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_append, List.length_replicate, List.length_singleton,
                  List.getElem_map, List.getElem_finRange]
                have hiff : (⟨i, hi_lt⟩ : Fin (n + (t + 1))) ∈ T ↔
                    (⟨i - (r + 1), by omega⟩ : Fin ((n - r) + t)) ∈ T' := by
                  simp only [T, Finset.mem_insert, Finset.mem_map, Fin.ext_iff, finShiftEmb_val]
                  constructor
                  · rintro (hbad | ⟨k, hk, hke⟩)
                    · omega
                    · have : k = ⟨i - (r + 1), by omega⟩ := by ext; dsimp only; omega
                      rwa [← this]
                  · intro hk
                    right; exact ⟨⟨i - (r + 1), by omega⟩, hk, by dsimp only; omega⟩
                change (if (⟨i, hi_lt⟩ : Fin (n + (t + 1))) ∈ T then B else A) =
                  if (⟨i - (r + 1), by omega⟩ : Fin ((n - r) + t)) ∈ T' then B else A
                by_cases hT' : (⟨i - (r + 1), by omega⟩ : Fin ((n - r) + t)) ∈ T'
                · have hT1 := hiff.mpr hT'
                  simp only [hT1, hT', ↓reduceIte]
                · have hT1 : (⟨i, hi_lt⟩ : Fin (n + (t + 1))) ∉ T := fun h => hT' (hiff.mp h)
                  simp only [hT1, hT', ↓reduceIte]
        rw [hsplit, List.prod_append, List.prod_append, List.prod_replicate, List.prod_cons,
          List.prod_nil, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    rw [hlhs]
    simp_rw [ih]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => Fin.cases p.1 p.2) ?_ ?_ ?_ ?_
    · intro ⟨r, c'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, compositions, Finset.mem_filter,
        Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun k => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) k
        · exact hp.1
        · simp only [Fin.cases_succ]
          have hj := hp.2.1 j
          omega
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, hp.2.2]
        omega
    · intro ⟨r1, c1⟩ _ ⟨r2, c2⟩ _ h
      have hr : r1 = r2 := by simpa using congrFun h 0
      subst hr
      congr 1
      ext j
      simpa using congrFun h j.succ
    · intro c hc
      simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
      have hsum := hc.2
      rw [Fin.sum_univ_succ] at hsum
      refine ⟨⟨c 0, fun j => c j.succ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, compositions, Finset.mem_filter,
          Fintype.mem_piFinset]
        refine ⟨by omega, fun j => ?_, by omega⟩
        have hle : c j.succ ≤ ∑ i : Fin (t + 1), c i.succ :=
          Finset.single_le_sum (f := fun i : Fin (t + 1) => c i.succ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      · funext k; refine Fin.cases ?_ ?_ k <;> simp
    · intro ⟨r, c'⟩ _
      conv_rhs => rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      simp only [Fin.cases_zero, Function.comp_def, Fin.cases_succ]

/-- Exact composition-trace identity: `N_{n,m} * A_{n,m}(A, B) = ∑_{c ∈ comp(n,m)} Tr(∏ B A^{c_k})`. -/
lemma compCount_mul_wordAvg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n m : ℕ) (hm : 1 ≤ m) (A B : Matrix ι ι ℂ) :
    (compCount n m : ℂ) * wordAvg n m A B =
      ∑ c ∈ compositions n m, (((List.finRange m).map fun k => B * A ^ (c k)).prod).trace := by
  have hnm0 : ((n + m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + m ≠ 0)
  have hch_pos : (Nat.choose (n + m) m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left m n)).ne'
  have hcomb : m * Nat.choose (n + m) m = (n + m) * compCount n m := by
    unfold compCount
    cases m with
    | zero => omega
    | succ m' =>
      have h1 : n + (m' + 1) = (n + m') + 1 := by omega
      rw [h1, Nat.add_sub_cancel, Nat.succ_sub_one]
      have := Nat.add_one_mul_choose_eq (n + m') m'
      linarith
  have hdouble :
      (m : ℂ) * (wordSum n m A B).trace =
        ((n + m : ℕ) : ℂ) *
          ∑ T ∈ (Finset.univ : Finset (Fin (n + m - 1))).powersetCard (m - 1),
            (B * ((List.finRange (n + m - 1)).map fun k => if k ∈ T then B else A).prod).trace := by
    unfold wordSum
    rw [Matrix.trace_sum, Finset.mul_sum]
    have h1 : ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard m,
          (m : ℂ) * (wordProd n m A B S).trace =
        ∑ p ∈ ((Finset.univ : Finset (Fin (n + m))).powersetCard m).sigma (fun S => S),
          (wordProd n m A B p.1).trace := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
    rw [h1]
    have h2 : ((n + m : ℕ) : ℂ) *
          ∑ T ∈ (Finset.univ : Finset (Fin (n + m - 1))).powersetCard (m - 1),
            (B * ((List.finRange (n + m - 1)).map fun k => if k ∈ T then B else A).prod).trace =
        ∑ q ∈ (Finset.univ : Finset (Fin (n + m))) ×ˢ
            ((Finset.univ : Finset (Fin (n + m - 1))).powersetCard (m - 1)),
          (B * ((List.finRange (n + m - 1)).map fun k => if k ∈ q.2 then B else A).prod).trace := by
      rw [Finset.sum_product]
      dsimp only
      symm
      set val : ℂ := ∑ T ∈ (Finset.univ : Finset (Fin (n + m - 1))).powersetCard (m - 1),
        (B * ((List.finRange (n + m - 1)).map fun k => if k ∈ T then B else A).prod).trace
      exact (Finset.sum_const (s := (Finset.univ : Finset (Fin (n + m)))) val).trans
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul (α := ℂ)])
    rw [h2]
    have hN : 1 ≤ n + m := by omega
    refine Finset.sum_bij
      (fun p _ => (p.2, Finset.univ.filter fun r : Fin (n + m - 1) =>
        (finCyclicShift hN p.2 r).val ∈ p.1))
      ?_ ?_ ?_ ?_
    · intro ⟨S, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hbij : (Finset.univ.filter fun r : Fin (n + m - 1) =>
          (finCyclicShift hN j r).val ∈ S).card = (S.erase j).card := by
        refine Finset.card_bij (fun r _ => (finCyclicShift hN j r).val) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_erase.mpr ⟨(finCyclicShift hN j r).property, hr⟩
        · intro r1 _ r2 _ hEq
          exact (finCyclicShift hN j).injective (Subtype.ext hEq)
        · intro x hx
          rw [Finset.mem_erase] at hx
          refine ⟨(finCyclicShift hN j).symm ⟨x, hx.1⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
            exact hx.2
          · simp only [Equiv.apply_symm_apply]
      rw [hbij, Finset.card_erase_of_mem hp.2, hp.1.2]
    · intro ⟨S1, j1⟩ hp1 ⟨S2, j2⟩ hp2 hEq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp1 hp2
      have hj : j1 = j2 := congrArg Prod.fst hEq
      subst hj
      have hT := congrArg Prod.snd hEq
      congr 1
      ext x
      by_cases hxj : x = j1
      · subst hxj; exact ⟨fun _ => hp2.2, fun _ => hp1.2⟩
      · have hmem := Finset.ext_iff.mp hT ((finCyclicShift hN j1).symm ⟨x, hxj⟩)
        simpa [Finset.mem_filter, Equiv.apply_symm_apply] using hmem
    · intro ⟨j, T⟩ hq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hq
      let emb : Fin (n + m - 1) ↪ Fin (n + m) :=
        ⟨fun r => (finCyclicShift hN j r).val, fun a b h => (finCyclicShift hN j).injective (Subtype.ext h)⟩
      let S := insert j (T.map emb)
      have hjnot : j ∉ T.map emb := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro r _ hEq
        exact (finCyclicShift hN j r).property hEq
      refine ⟨⟨S, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hjnot, Finset.card_map, hq.2]; omega
      · congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
          Finset.mem_map, emb]
        constructor
        · rintro (hbad | ⟨r', hr', hEq⟩)
          · exact ((finCyclicShift hN j r).property hbad).elim
          · exact (finCyclicShift hN j).injective (Subtype.ext hEq) ▸ hr'
        · intro hr; right; exact ⟨r, hr, rfl⟩
    · intro ⟨S, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      unfold wordProd
      rw [← trace_list_prod_rotate _ j.val]
      congr 1
      rw [← List.prod_cons]
      congr 1
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        rw [List.getElem_rotate]
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, zero_add]
          have hFin : (⟨j.val % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) = j := by
            ext; exact Nat.mod_eq_of_lt j.isLt
          change (if (⟨j.val % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) ∈ S then B else A) = B
          rw [hFin]
          simp only [hp.2, ↓reduceIte]
        | succ i' =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
          have hFin : (⟨(i' + 1 + j.val) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
              (finCyclicShift hN j ⟨i', by simpa using h2⟩).val := by
            ext; simp only [finCyclicShift, Equiv.coe_fn_mk]; congr 1; omega
          change (if (⟨(i' + 1 + j.val) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) ∈ S then B else A) =
            if (⟨i', by simpa using h2⟩ : Fin (n + m - 1)) ∈
              Finset.univ.filter (fun r => (finCyclicShift hN j r).val ∈ S) then B else A
          have hiff : (⟨(i' + 1 + j.val) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) ∈ S ↔
              (⟨i', by simpa using h2⟩ : Fin (n + m - 1)) ∈
                Finset.univ.filter (fun r => (finCyclicShift hN j r).val ∈ S) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hFin]
          by_cases hmem : (⟨(i' + 1 + j.val) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) ∈ S
          · have hmem' := hiff.mp hmem
            simp only [hmem, hmem', ↓reduceIte]
          · have hmem' : (⟨i', by simpa using h2⟩ : Fin (n + m - 1)) ∉
                Finset.univ.filter (fun r => (finCyclicShift hN j r).val ∈ S) := fun h => hmem (hiff.mpr h)
            simp only [hmem, hmem', ↓reduceIte]
  rw [sum_word_starting_B_eq_sum_comp n m hm] at hdouble
  unfold wordAvg
  have hcombC : (m : ℂ) * (Nat.choose (n + m) m : ℂ) = ((n + m : ℕ) : ℂ) * (compCount n m : ℂ) := by
    exact_mod_cast hcomb
  calc
    (compCount n m : ℂ) * ((Nat.choose (n + m) m : ℂ)⁻¹ * (wordSum n m A B).trace)
      = ((n + m : ℕ) : ℂ)⁻¹ * ((m : ℂ) * (wordSum n m A B).trace) := by
        field_simp [hnm0, hch_pos]
        linear_combination (wordSum n m A B).trace * hcombC.symm
    _ = ∑ c ∈ compositions n m, (((List.finRange m).map fun k => B * A ^ (c k)).prod).trace := by
        rw [hdouble, ← mul_assoc, inv_mul_cancel₀ hnm0, one_mul]

/-- Exact spectral expansion of `altTrace` for diagonal `A = diag(a)` with `a >= 0`. -/
lemma altTrace_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n m : ℕ) (hm : 1 ≤ m) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (B : Matrix ι ι ℂ) :
    altTrace n m (Matrix.diagonal (Complex.ofReal ∘ a)) B =
      ∑ idx : Fin m → ι,
        cycProd B idx * (((∏ k : Fin m, a (idx k)) ^ ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
  unfold altTrace
  rw [matRpow_diagonal]
  set D := Matrix.diagonal (Complex.ofReal ∘ fun i => (a i) ^ ((n : ℝ) / (m : ℝ)))
  have hcyc : ((D * B) ^ m).trace = ((B * D) ^ m).trace := by
    cases m with
    | zero => omega
    | succ m' =>
      have hshift : ∀ r : ℕ, (B * D) ^ r * B = B * (D * B) ^ r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          calc
            (B * D) ^ (r + 1) * B = B * D * ((B * D) ^ r * B) := by
              rw [pow_succ', Matrix.mul_assoc]
            _ = B * D * (B * (D * B) ^ r) := by rw [ih]
            _ = B * ((D * B) * (D * B) ^ r) := by simp only [Matrix.mul_assoc]
            _ = B * (D * B) ^ (r + 1) := by rw [pow_succ']
      calc
        ((D * B) ^ (m' + 1)).trace = (D * B * (D * B) ^ m').trace := by rw [pow_succ']
        _ = (B * (D * B) ^ m' * D).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((B * D) ^ m' * B * D).trace := by rw [← hshift m']
        _ = ((B * D) ^ (m' + 1)).trace := by rw [Matrix.mul_assoc, ← pow_succ]
  rw [hcyc]
  have hBD : (B * D) ^ m = ((List.finRange m).map fun _ => B * D).prod := by
    have : ∀ r : ℕ, (B * D) ^ r = ((List.finRange r).map fun _ => B * D).prod := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, pow_succ']
        exact congrArg ((B * D) * ·) ih
    exact this m
  have h1 := trace_comp_prod_diagonal hm (fun i => (a i) ^ ((n : ℝ) / (m : ℝ))) B (fun _ => 1)
  simp only [pow_one] at h1
  rw [hBD]
  rw [show ((List.finRange m).map fun _ => B * D) =
      ((List.finRange m).map fun _ => B * Matrix.diagonal (Complex.ofReal ∘ fun i => (a i) ^ ((n : ℝ) / (m : ℝ)))) from rfl, h1]
  refine Finset.sum_congr rfl fun idx _ => ?_
  congr 1
  congr 1
  have hprod_rpow : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ) (hf : ∀ k ∈ s, 0 ≤ f k) (r : ℝ),
      (∏ k ∈ s, f k) ^ r = ∏ k ∈ s, (f k) ^ r := by
    intro s f hf r
    induction s using Finset.cons_induction with
    | empty => simp [Real.one_rpow]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        Real.mul_rpow (hf a (Finset.mem_cons_self _ _))
          (Finset.prod_nonneg fun k hk => hf k (Finset.mem_cons_of_mem hk)),
        ih (fun k hk => hf k (Finset.mem_cons_of_mem hk))]
  exact (hprod_rpow Finset.univ (fun k => a (idx k)) (fun k _ => ha (idx k)) _).symm

/-- Equation (2.1): Exact spectral expansion of `N_{n,m} (A_{n,m}(A, B) - Tr((A^{n/m} B)^m))`
in the eigenbasis of `A = diag(a)`. -/
theorem spectral_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n m : ℕ) (hm : 1 ≤ m) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (B : Matrix ι ι ℂ) :
    (compCount n m : ℂ) *
        (wordAvg n m (Matrix.diagonal (Complex.ofReal ∘ a)) B -
          altTrace n m (Matrix.diagonal (Complex.ofReal ∘ a)) B) =
      ∑ idx : Fin m → ι, cycProd B idx * (defectD n m (a ∘ idx) : ℂ) := by
  rw [mul_sub, compCount_mul_wordAvg n m hm, altTrace_diagonal n m hm ha]
  simp_rw [trace_comp_prod_diagonal hm a B]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  unfold defectD homSym
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Finset.mul_sum, Function.comp_apply]
  ring

end SpectralExpansion

section HomSymSmall

lemma compCount_one (n : ℕ) : compCount n 1 = 1 := by
  unfold compCount; simp

lemma compCount_two (n : ℕ) : compCount n 2 = n + 1 := by
  unfold compCount
  have : n + 2 - 1 = n + 1 := by omega
  rw [this]; simp

lemma compCount_three (n : ℕ) : compCount n 3 = (n + 1) * (n + 2) / 2 := by
  unfold compCount
  have h1 : n + 3 - 1 = n + 2 := by omega
  rw [h1]
  change Nat.choose (n + 2) 2 = (n + 1) * (n + 2) / 2
  rw [Nat.choose_two_right]
  have h2 : n + 2 - 1 = n + 1 := by omega
  rw [h2, mul_comm]

lemma compCount_three_real (n : ℕ) :
    (compCount n 3 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  rw [compCount_three]
  have heven : 2 ∣ (n + 1) * (n + 2) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
  rw [Nat.cast_div heven (by norm_num)]
  push_cast; ring

lemma compCount_33 : compCount 3 3 = 10 := by
  unfold compCount; decide

lemma compCount_44 : compCount 4 4 = 35 := by
  unfold compCount; decide

lemma homSym_one (n : ℕ) (x : ℝ) : homSym n 1 ![x] = x ^ n := by
  unfold homSym
  have hC : compositions n 1 = {fun _ => n} := by
    ext c
    simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · rintro ⟨_, h⟩; ext k; fin_cases k; exact h
    · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self n, rfl⟩
  rw [hC, Finset.sum_singleton]
  simp

lemma homSym_two (n : ℕ) (x y : ℝ) :
    homSym n 2 ![x, y] = ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) := by
  unfold homSym
  refine Finset.sum_bij (fun c _ => c 0) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
    exact Finset.mem_range.mpr (hc.1 0)
  · intro c1 hc1 c2 hc2 h0
    simp only [compositions, Finset.mem_filter, Fin.sum_univ_two] at hc1 hc2
    ext k; fin_cases k
    · exact h0
    · change c1 1 = c2 1; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨![k, n - k], ?_, rfl⟩
    simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨fun j => by fin_cases j <;> simp; omega, by omega⟩
  · intro c hc
    simp only [compositions, Finset.mem_filter, Fin.sum_univ_two] at hc
    rw [Fin.prod_univ_two]
    have hc1 : c 1 = n - c 0 := by omega
    simp [hc1]

lemma homSym_three (n : ℕ) (x y z : ℝ) :
    homSym n 3 ![x, y, z] =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        x ^ i * y ^ j * z ^ (n - i - j) := by
  unfold homSym
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun c _ => ⟨c 0, c 1⟩) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_three] at hc
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro c1 hc1 c2 hc2 hEq
    simp only [compositions, Finset.mem_filter, Fin.sum_univ_three] at hc1 hc2
    have h0 : c1 0 = c2 0 := congrArg Sigma.fst hEq
    have h1 : c1 1 = c2 1 := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) hEq
    ext k; fin_cases k
    · exact h0
    · exact h1
    · change c1 2 = c2 2; omega
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨![i, j, n - i - j], ?_, rfl⟩
    simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun k => by fin_cases k <;> (simp; omega), by omega⟩
  · intro c hc
    simp only [compositions, Finset.mem_filter, Fin.sum_univ_three] at hc
    rw [Fin.prod_univ_three]
    have hc2 : c 2 = n - c 0 - c 1 := by omega
    simp [hc2, mul_assoc]

lemma defectD_one (n : ℕ) {x : ℝ} (_hx : 0 ≤ x) : defectD n 1 ![x] = 0 := by
  unfold defectD
  rw [homSym_one, compCount_one]
  simp only [Nat.cast_one, one_mul, Fin.prod_univ_one, Matrix.cons_val_zero, div_one,
    Real.rpow_natCast, sub_self]

lemma defectD_two_nonneg (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ defectD n 2 ![x, y] := by
  unfold defectD
  rw [homSym_two, compCount_two]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpair : ∀ k ∈ Finset.range (n + 1),
      2 * (x * y) ^ ((n : ℝ) / 2) ≤ x ^ k * y ^ (n - k) + x ^ (n - k) * y ^ k := by
    intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsq : 0 ≤ (Real.sqrt (x ^ k * y ^ (n - k)) - Real.sqrt (x ^ (n - k) * y ^ k)) ^ 2 :=
      sq_nonneg _
    have ha : 0 ≤ x ^ k * y ^ (n - k) := by positivity
    have hb : 0 ≤ x ^ (n - k) * y ^ k := by positivity
    have hprod : Real.sqrt (x ^ k * y ^ (n - k)) * Real.sqrt (x ^ (n - k) * y ^ k) =
        (x * y) ^ ((n : ℝ) / 2) := by
      rw [← Real.sqrt_mul ha]
      have hmul : (x ^ k * y ^ (n - k)) * (x ^ (n - k) * y ^ k) = (x * y) ^ n := by
        rw [mul_pow]
        calc
          x ^ k * y ^ (n - k) * (x ^ (n - k) * y ^ k)
            = (x ^ k * x ^ (n - k)) * (y ^ (n - k) * y ^ k) := by ring
          _ = x ^ (k + (n - k)) * y ^ ((n - k) + k) := by rw [← pow_add, ← pow_add]
          _ = x ^ n * y ^ n := by rw [Nat.add_sub_of_le hle, Nat.sub_add_cancel hle]
      rw [hmul, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hx hy)]
      congr 1; ring
    have hexp : (Real.sqrt (x ^ k * y ^ (n - k)) - Real.sqrt (x ^ (n - k) * y ^ k)) ^ 2 =
        x ^ k * y ^ (n - k) + x ^ (n - k) * y ^ k - 2 * (x * y) ^ ((n : ℝ) / 2) := by
      rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, hprod]; ring
    linarith
  have hsum_rev : ∑ k ∈ Finset.range (n + 1), x ^ (n - k) * y ^ k =
      ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_range] at hk1 hk2; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk; congr 2; omega
  have h2 := Finset.sum_le_sum hpair
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, hsum_rev] at h2
  push_cast at h2 ⊢
  linarith

lemma defectD_two_pos_of_ne {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    0 < defectD n 2 ![x, y] := by
  unfold defectD
  rw [homSym_two, compCount_two]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpair : ∀ k ∈ Finset.range (n + 1),
      2 * (x * y) ^ ((n : ℝ) / 2) ≤ x ^ k * y ^ (n - k) + x ^ (n - k) * y ^ k := by
    intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsq : 0 ≤ (Real.sqrt (x ^ k * y ^ (n - k)) - Real.sqrt (x ^ (n - k) * y ^ k)) ^ 2 :=
      sq_nonneg _
    have ha : 0 ≤ x ^ k * y ^ (n - k) := by positivity
    have hb : 0 ≤ x ^ (n - k) * y ^ k := by positivity
    have hprod : Real.sqrt (x ^ k * y ^ (n - k)) * Real.sqrt (x ^ (n - k) * y ^ k) =
        (x * y) ^ ((n : ℝ) / 2) := by
      rw [← Real.sqrt_mul ha]
      have hmul : (x ^ k * y ^ (n - k)) * (x ^ (n - k) * y ^ k) = (x * y) ^ n := by
        rw [mul_pow]
        calc
          x ^ k * y ^ (n - k) * (x ^ (n - k) * y ^ k)
            = (x ^ k * x ^ (n - k)) * (y ^ (n - k) * y ^ k) := by ring
          _ = x ^ (k + (n - k)) * y ^ ((n - k) + k) := by rw [← pow_add, ← pow_add]
          _ = x ^ n * y ^ n := by rw [Nat.add_sub_of_le hle, Nat.sub_add_cancel hle]
      rw [hmul, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hx hy)]
      congr 1; ring
    have hexp : (Real.sqrt (x ^ k * y ^ (n - k)) - Real.sqrt (x ^ (n - k) * y ^ k)) ^ 2 =
        x ^ k * y ^ (n - k) + x ^ (n - k) * y ^ k - 2 * (x * y) ^ ((n : ℝ) / 2) := by
      rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, hprod]; ring
    linarith
  have hstrict0 : 2 * (x * y) ^ ((n : ℝ) / 2) < x ^ 0 * y ^ (n - 0) + x ^ (n - 0) * y ^ 0 := by
    have hsq : 0 < (Real.sqrt (y ^ n) - Real.sqrt (x ^ n)) ^ 2 := by
      apply sq_pos_of_ne_zero
      intro h0
      have h1 : Real.sqrt (y ^ n) = Real.sqrt (x ^ n) := sub_eq_zero.mp h0
      have h2 : y ^ n = x ^ n := by
        have := congrArg (· ^ 2) h1
        rwa [Real.sq_sqrt (pow_nonneg hy n), Real.sq_sqrt (pow_nonneg hx n)] at this
      have h3 : y = x := by
        have := congrArg (fun t : ℝ => t ^ ((1 : ℝ) / (n : ℝ))) h2
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hy, ← Real.rpow_mul hx] at this
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hmul1 : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := by field_simp [hn0]
        rw [hmul1, Real.rpow_one, Real.rpow_one] at this
        exact this
      exact hne h3.symm
    have hprod : Real.sqrt (y ^ n) * Real.sqrt (x ^ n) = (x * y) ^ ((n : ℝ) / 2) := by
      rw [← Real.sqrt_mul (pow_nonneg hy n), mul_comm (y ^ n), ← mul_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hx hy)]
      congr 1; ring
    have hexp : (Real.sqrt (y ^ n) - Real.sqrt (x ^ n)) ^ 2 =
        y ^ n + x ^ n - 2 * (x * y) ^ ((n : ℝ) / 2) := by
      rw [sub_sq, Real.sq_sqrt (pow_nonneg hy n), Real.sq_sqrt (pow_nonneg hx n), mul_assoc, hprod]
      ring
    simp only [pow_zero, one_mul, mul_one, Nat.sub_zero]
    linarith
  have hsum_rev : ∑ k ∈ Finset.range (n + 1), x ^ (n - k) * y ^ k =
      ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_range] at hk1 hk2; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk; congr 2; omega
  have h2 := Finset.sum_lt_sum hpair ⟨0, Finset.mem_range.mpr (by omega), hstrict0⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, hsum_rev] at h2
  push_cast at h2 ⊢
  linarith

end HomSymSmall

section CasesM1M2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `m = 1`, `A_{n, 1}(A, B) = Tr(A^n B)` is an exact identity. -/
theorem bmv_m1_eq (n : ℕ) (A B : Matrix ι ι ℂ) :
    wordAvg n 1 A B = (A ^ n * B).trace := by
  have h := compCount_mul_wordAvg n 1 (le_refl 1) A B
  rw [compCount_one, Nat.cast_one, one_mul] at h
  have hC : compositions n 1 = {fun _ => n} := by
    ext c
    simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · rintro ⟨_, h1⟩; ext k; fin_cases k; exact h1
    · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self n, rfl⟩
  rw [hC, Finset.sum_singleton] at h
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one] at h
  rw [h, Matrix.trace_mul_comm]

theorem bmv_m1_altTrace {n : ℕ} (hn : 1 ≤ n) {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (B : Matrix ι ι ℂ) :
    wordAvg n 1 A B = altTrace n 1 A B := by
  rw [bmv_m1_eq, altTrace]
  simp [matRpow_natCast hA hn]

/-- For `m = 2`, `Tr((A^{n/2} B)^2) <= A_{n, 2}(A, B)` holds for `A >= 0` and ANY Hermitian `B`. -/
theorem bmv_m2 {n : ℕ} {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (altTrace n 2 A B).re ≤ (wordAvg n 2 A B).re := by
  let U : Matrix.unitaryGroup ι ℂ := hA.isHermitian.eigenvectorUnitary
  let a : ι → ℝ := hA.isHermitian.eigenvalues
  let B' : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)
  have hU1 := unitary_mul_conjTranspose U
  have hA_eq : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ a) * (U : Matrix ι ι ℂ)ᴴ :=
    spectral_eq hA.isHermitian
  have hB_eq : B = (U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ := by
    simp only [B']
    calc
      B = 1 * B * 1 := by simp
      _ = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * B * ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by
        rw [hU1]
      _ = (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
  have hB'_herm : B'.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [B', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB.eq,
      Matrix.mul_assoc]
  have hdiag_herm : (Matrix.diagonal (Complex.ofReal ∘ a)).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
  rw [hA_eq, hB_eq, wordAvg_conj_unitary, altTrace_conj_unitary _ _ _ hdiag_herm]
  have hspec := spectral_expansion n 2 (by omega) hA.eigenvalues_nonneg B'
  have hNpos : (0 : ℝ) < (compCount n 2 : ℝ) := by
    rw [compCount_two]; positivity
  suffices h0 : 0 ≤ ((compCount n 2 : ℂ) *
      (wordAvg n 2 (Matrix.diagonal (Complex.ofReal ∘ a)) B' -
        altTrace n 2 (Matrix.diagonal (Complex.ofReal ∘ a)) B')).re by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.sub_re] at h0
    nlinarith
  rw [hspec, Complex.re_sum]
  refine Finset.sum_nonneg fun idx _ => ?_
  have hcyc : cycProd B' idx = (Complex.normSq (B' (idx 0) (idx 1)) : ℂ) := by
    unfold cycProd
    rw [Fin.prod_univ_two]
    have hconj : B' (idx 1) (idx 0) = star (B' (idx 0) (idx 1)) := by
      have := congrArg (fun M : Matrix ι ι ℂ => M (idx 1) (idx 0)) hB'_herm.eq
      simpa [Matrix.conjTranspose_apply] using this.symm
    change B' (idx 0) (idx 1) * B' (idx 1) (idx 0) = _
    rw [hconj, Complex.star_def, Complex.mul_conj]
  rw [hcyc, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcomp : a ∘ idx = ![a (idx 0), a (idx 1)] := by
    ext k; fin_cases k <;> rfl
  rw [hcomp]
  exact mul_nonneg (Complex.normSq_nonneg _)
    (defectD_two_nonneg n (hA.eigenvalues_nonneg _) (hA.eigenvalues_nonneg _))

theorem bmv_m2_eq_iff {n : ℕ} (hn : 1 ≤ n) {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (altTrace n 2 A B).re = (wordAvg n 2 A B).re ↔ A * B = B * A := by
  constructor
  · intro heq
    let U : Matrix.unitaryGroup ι ℂ := hA.isHermitian.eigenvectorUnitary
    let a : ι → ℝ := hA.isHermitian.eigenvalues
    let B' : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)
    have hU1 := unitary_mul_conjTranspose U
    have hU2 := unitary_conjTranspose_mul U
    have hA_eq : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ a) * (U : Matrix ι ι ℂ)ᴴ :=
      spectral_eq hA.isHermitian
    have hB_eq : B = (U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ := by
      simp only [B']
      calc
        B = 1 * B * 1 := by simp
        _ = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * B * ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by
          rw [hU1]
        _ = (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
    have hB'_herm : B'.IsHermitian := by
      unfold Matrix.IsHermitian
      simp only [B', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB.eq,
        Matrix.mul_assoc]
    have hdiag_herm : (Matrix.diagonal (Complex.ofReal ∘ a)).IsHermitian := by
      ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
    rw [hA_eq, hB_eq, wordAvg_conj_unitary, altTrace_conj_unitary _ _ _ hdiag_herm] at heq
    have hspec := spectral_expansion n 2 (by omega) hA.eigenvalues_nonneg B'
    have hsum0 : (∑ idx : Fin 2 → ι,
        Complex.normSq (B' (idx 0) (idx 1)) * defectD n 2 ![a (idx 0), a (idx 1)]) = 0 := by
      have hre := congrArg Complex.re hspec
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        Complex.sub_re, heq, sub_self, mul_zero, Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hcyc : cycProd B' idx = (Complex.normSq (B' (idx 0) (idx 1)) : ℂ) := by
        unfold cycProd
        rw [Fin.prod_univ_two]
        have hconj : B' (idx 1) (idx 0) = star (B' (idx 0) (idx 1)) := by
          have := congrArg (fun M : Matrix ι ι ℂ => M (idx 1) (idx 0)) hB'_herm.eq
          simpa [Matrix.conjTranspose_apply] using this.symm
        change B' (idx 0) (idx 1) * B' (idx 1) (idx 0) = _
        rw [hconj, Complex.star_def, Complex.mul_conj]
      have hcomp : hA.isHermitian.eigenvalues ∘ idx = ![a (idx 0), a (idx 1)] := by
        ext k; fin_cases k <;> rfl
      rw [hcyc, hcomp, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hall : ∀ idx : Fin 2 → ι,
        Complex.normSq (B' (idx 0) (idx 1)) * defectD n 2 ![a (idx 0), a (idx 1)] = 0 := by
      have hnn : ∀ idx ∈ (Finset.univ : Finset (Fin 2 → ι)),
          0 ≤ Complex.normSq (B' (idx 0) (idx 1)) * defectD n 2 ![a (idx 0), a (idx 1)] :=
        fun idx _ => mul_nonneg (Complex.normSq_nonneg _)
          (defectD_two_nonneg n (hA.eigenvalues_nonneg _) (hA.eigenvalues_nonneg _))
      intro idx
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 idx (Finset.mem_univ _)
    have hdiag_comm : Matrix.diagonal (Complex.ofReal ∘ a) * B' =
        B' * Matrix.diagonal (Complex.ofReal ∘ a) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
      by_cases hij : a i = a j
      · rw [hij, mul_comm]
      · have h0 := hall ![i, j]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
        have hpos := defectD_two_pos_of_ne hn (hA.eigenvalues_nonneg i) (hA.eigenvalues_nonneg j) hij
        have hns : Complex.normSq (B' i j) = 0 := (mul_eq_zero.mp h0).resolve_right hpos.ne'
        have hBij : B' i j = 0 := Complex.normSq_eq_zero.mp hns
        simp [hBij]
    rw [hA_eq, hB_eq]
    calc
      (U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ a) * (U : Matrix ι ι ℂ)ᴴ *
          ((U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ)
        = (U : Matrix ι ι ℂ) * (Matrix.diagonal (Complex.ofReal ∘ a) *
            ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * B') * (U : Matrix ι ι ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * (B' * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *
            Matrix.diagonal (Complex.ofReal ∘ a)) * (U : Matrix ι ι ℂ)ᴴ := by
          rw [hU2, Matrix.mul_one, Matrix.mul_one, hdiag_comm]
      _ = (U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ *
          ((U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ a) * (U : Matrix ι ι ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
  · intro hcomm
    rw [wordAvg_of_commute n 2 hcomm, altTrace_of_commute hn (by omega) hA hcomm]

end CasesM1M2

section PSDKernels

/-- A real symmetric kernel `K` on `S ⊆ ℝ` is positive semidefinite (PSD) if every finite
sample matrix `[K(x_i, x_j)]` is positive semidefinite over `ℝ`. -/
def IsPSDKernel (S : Set ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ (r : ℕ) (x : Fin r → ℝ), (∀ i, x i ∈ S) →
    (Matrix.of fun i j : Fin r => K (x i) (x j)).PosSemidef

/-- Lifting a real PSD matrix to a complex PSD matrix. -/
lemma posSemidef_ofReal {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (M.map Complex.ofReal).PosSemidef := by
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    have h := congrArg (fun N : Matrix ι ι ℝ => N i j) hM.isHermitian.eq
    simpa [Matrix.conjTranspose_apply] using h.symm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (hsym j i)
  · intro z
    let x : ι → ℝ := fun i => (z i).re
    let y : ι → ℝ := fun i => (z i).im
    have hform : star z ⬝ᵥ (M.map Complex.ofReal *ᵥ z) =
        ((x ⬝ᵥ (M *ᵥ x) + y ⬝ᵥ (M *ᵥ y) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
          Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, x, y]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
          Complex.im_sum, Finset.mul_sum, Complex.mul_im, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        have hanti : ∑ i : ι, ∑ j : ι,
            ((z i).re * (M i j * (z j).im) - (z i).im * (M i j * (z j).re)) = 0 := by
          have h1 : ∑ i : ι, ∑ j : ι, (z i).im * (M i j * (z j).re) =
              ∑ i : ι, ∑ j : ι, (z i).re * (M i j * (z j).im) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hsym j i]; ring
          simp_rw [Finset.sum_sub_distrib, h1, sub_self]
        refine Eq.trans ?_ hanti
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    rw [hform]
    have hx : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by simpa using hM.dotProduct_mulVec_nonneg x
    have hy : 0 ≤ y ⬝ᵥ (M *ᵥ y) := by simpa using hM.dotProduct_mulVec_nonneg y
    exact Complex.zero_le_real.mpr (add_nonneg hx hy)

lemma isPSDKernel_iff_quadratic {S : Set ℝ} {K : ℝ → ℝ → ℝ} :
    IsPSDKernel S K ↔
      (∀ x ∈ S, ∀ y ∈ S, K x y = K y x) ∧
      ∀ (r : ℕ) (x : Fin r → ℝ) (c : Fin r → ℝ), (∀ i, x i ∈ S) →
        0 ≤ ∑ i : Fin r, ∑ j : Fin r, c i * K (x i) (x j) * c j := by
  constructor
  · intro hK
    refine ⟨fun x hx y hy => ?_, fun r x c hx => ?_⟩
    · have hM := hK 2 ![x, y] (fun i => by fin_cases i <;> assumption)
      have hsym := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hM.isHermitian.eq
      simpa [Matrix.conjTranspose_apply] using hsym.symm
    · have hM := (hK r x hx).dotProduct_mulVec_nonneg c
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hM
  · rintro ⟨hsym, hquad⟩ r x hx
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact hsym (x j) (hx j) (x i) (hx i)
    · intro c
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hquad r x c hx

lemma isPSDKernel_zero (S : Set ℝ) : IsPSDKernel S (fun _ _ => 0) := by
  rw [isPSDKernel_iff_quadratic]
  exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => by simp⟩

lemma isPSDKernel_add {S : Set ℝ} {K1 K2 : ℝ → ℝ → ℝ}
    (h1 : IsPSDKernel S K1) (h2 : IsPSDKernel S K2) :
    IsPSDKernel S (fun x y => K1 x y + K2 x y) := by
  intro r x hx
  exact (h1 r x hx).add (h2 r x hx)

lemma isPSDKernel_smul {S : Set ℝ} {K : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hK : IsPSDKernel S K) :
    IsPSDKernel S (fun x y => c * K x y) := by
  intro r x hx
  have hEq : Matrix.of (fun i j : Fin r => c * K (x i) (x j)) =
      c • Matrix.of (fun i j : Fin r => K (x i) (x j)) := rfl
  rw [hEq]
  exact (hK r x hx).smul hc

lemma isPSDKernel_rankOne (S : Set ℝ) (f : ℝ → ℝ) :
    IsPSDKernel S (fun x y => f x * f y) := by
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun x _ y _ => mul_comm _ _, fun r x c _ => ?_⟩
  have hsq : ∑ i : Fin r, ∑ j : Fin r, c i * (f (x i) * f (x j)) * c j =
      (∑ i : Fin r, c i * f (x i)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsq]
  exact sq_nonneg _

lemma isPSDKernel_congr {S : Set ℝ} {K : ℝ → ℝ → ℝ} (f : ℝ → ℝ) (hK : IsPSDKernel S K) :
    IsPSDKernel S (fun x y => f x * f y * K x y) := by
  rw [isPSDKernel_iff_quadratic] at hK ⊢
  refine ⟨fun x hx y hy => by rw [hK.1 x hx y hy]; ring, fun r x c hx => ?_⟩
  have h := hK.2 r x (fun i => c i * f (x i)) hx
  have hEq : ∑ i : Fin r, ∑ j : Fin r, c i * (f (x i) * f (x j) * K (x i) (x j)) * c j =
      ∑ i : Fin r, ∑ j : Fin r, (c i * f (x i)) * K (x i) (x j) * (c j * f (x j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hEq]; exact h

lemma isPSDKernel_comp {S T : Set ℝ} {K : ℝ → ℝ → ℝ} (φ : ℝ → ℝ)
    (hφ : ∀ x ∈ S, φ x ∈ T) (hK : IsPSDKernel T K) :
    IsPSDKernel S (fun x y => K (φ x) (φ y)) := by
  intro r x hx
  exact hK r (φ ∘ x) (fun i => hφ (x i) (hx i))

lemma isPSDKernel_mono_set {S T : Set ℝ} {K : ℝ → ℝ → ℝ} (hST : S ⊆ T) (hK : IsPSDKernel T K) :
    IsPSDKernel S K :=
  fun r x hx => hK r x (fun i => hST (hx i))

/-- Pointwise limit of PSD kernels is PSD. -/
lemma isPSDKernel_of_tendsto {S : Set ℝ} {ι' : Type*} {l : Filter ι'} [l.NeBot]
    {Kseq : ι' → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hPSD : ∀ n, IsPSDKernel S (Kseq n))
    (hlim : ∀ x ∈ S, ∀ y ∈ S, Filter.Tendsto (fun n => Kseq n x y) l (nhds (K x y))) :
    IsPSDKernel S K := by
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun x hx y hy => ?_, fun r x c hx => ?_⟩
  · have h1 := hlim x hx y hy
    have h2 := hlim y hy x hx
    have heq : (fun n => Kseq n x y) = (fun n => Kseq n y x) := by
      ext n; exact (isPSDKernel_iff_quadratic.mp (hPSD n)).1 x hx y hy
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · have ht : Filter.Tendsto
        (fun n => ∑ i : Fin r, ∑ j : Fin r, c i * Kseq n (x i) (x j) * c j) l
        (nhds (∑ i : Fin r, ∑ j : Fin r, c i * K (x i) (x j) * c j)) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact ((hlim (x i) (hx i) (x j) (hx j)).const_mul _).mul_const _
    exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n =>
      (isPSDKernel_iff_quadratic.mp (hPSD n)).2 r x c hx)

/-- The Cauchy kernel `1 / (x + y)` is PSD on `(0, ∞)` via `∫_0^∞ e^{-ux} e^{-uy} du`. -/
lemma isPSDKernel_cauchy : IsPSDKernel (Set.Ioi (0 : ℝ)) (fun x y => 1 / (x + y)) := by
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun x _ y _ => by ring, fun r x c hx => ?_⟩
  have hint_term : ∀ i j : Fin r,
      MeasureTheory.IntegrableOn (fun u : ℝ => c i * c j * Real.exp (-(x i + x j) * u))
        (Set.Ioi 0) MeasureTheory.volume ∧
      ∫ u in Set.Ioi (0 : ℝ), c i * c j * Real.exp (-(x i + x j) * u) =
        c i * (1 / (x i + x j)) * c j := by
    intro i j
    have hpos : 0 < x i + x j := add_pos (hx i) (hx j)
    refine ⟨(integrableOn_exp_mul_Ioi (by linarith : -(x i + x j) < 0) 0).const_mul _, ?_⟩
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -(x i + x j) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hpos.ne']
  have hsum_int :
      ∑ i : Fin r, ∑ j : Fin r, c i * (1 / (x i + x j)) * c j =
        ∫ u in Set.Ioi (0 : ℝ), (∑ i : Fin r, c i * Real.exp (-(x i) * u)) ^ 2 := by
    have hfun : (fun u : ℝ => (∑ i : Fin r, c i * Real.exp (-(x i) * u)) ^ 2) =
        fun u => ∑ i : Fin r, ∑ j : Fin r, c i * c j * Real.exp (-(x i + x j) * u) := by
      ext u
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : Real.exp (-(x i) * u) * Real.exp (-(x j) * u) = Real.exp (-(x i + x j) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        c i * Real.exp (-(x i) * u) * (c j * Real.exp (-(x j) * u))
          = c i * c j * (Real.exp (-(x i) * u) * Real.exp (-(x j) * u)) := by ring
        _ = c i * c j * Real.exp (-(x i + x j) * u) := by rw [hexp]
    rw [hfun]
    rw [MeasureTheory.integral_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => (hint_term i j).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hint_term i j).1]
    refine Finset.sum_congr rfl fun j _ => (hint_term i j).2.symm
  rw [hsum_int]
  exact MeasureTheory.integral_nonneg fun u => sq_nonneg _

/-- Any nonnegative weakly increasing function `r` gives a PSD kernel `r (min x y)`. -/
lemma isPSDKernel_min_of_mono {S : Set ℝ} {r : ℝ → ℝ}
    (hr_nn : ∀ x ∈ S, 0 ≤ r x) (hr_mono : MonotoneOn r S) :
    IsPSDKernel S (fun x y => r (min x y)) := by
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun x _ y _ => by rw [min_comm], fun m x c hx => ?_⟩
  cases m with
  | zero => simp
  | succ m' =>
    let σ : Fin (m' + 1) ≃ Fin (m' + 1) := Tuple.sort x
    let y : Fin (m' + 1) → ℝ := x ∘ σ
    have hy_mono : Monotone y := Tuple.monotone_sort x
    have hy_mem : ∀ k, y k ∈ S := fun k => hx (σ k)
    have hdecomp : ∀ i j : Fin (m' + 1),
        r (min (x i) (x j)) =
          r (y 0) + ∑ k : Fin m',
            (r (y k.succ) - r (y k.castSucc)) *
              ((if y k.succ ≤ x i then (1 : ℝ) else 0) *
               (if y k.succ ≤ x j then (1 : ℝ) else 0)) := by
      intro i j
      set p := min (σ.symm i) (σ.symm j)
      have hmin : min (x i) (x j) = y p := by
        have hxi : x i = y (σ.symm i) := by simp [y]
        have hxj : x j = y (σ.symm j) := by simp [y]
        rw [hxi, hxj, ← Monotone.map_min hy_mono]
      rw [hmin]
      have hterm : ∀ k : Fin m',
          (r (y k.succ) - r (y k.castSucc)) *
            ((if y k.succ ≤ x i then (1 : ℝ) else 0) *
             (if y k.succ ≤ x j then (1 : ℝ) else 0)) =
          if k.val < p.val then r (y k.succ) - r (y k.castSucc) else 0 := by
        intro k
        have hiff : (y k.succ ≤ x i ∧ y k.succ ≤ x j) ↔ y k.succ ≤ y p := by
          rw [← le_min_iff, hmin]
        by_cases hkp : k.val < p.val
        · have hle : k.succ ≤ p := hkp
          have hy1 : y k.succ ≤ y p := hy_mono hle
          have ⟨h1, h2⟩ := hiff.mpr hy1
          simp [hkp, h1, h2]
        · have hge : p ≤ k.castSucc := by
            show p.val ≤ k.val; omega
          by_cases htie : y k.succ ≤ y p
          · have hle1 : y p ≤ y k.castSucc := hy_mono hge
            have hle2 : y k.castSucc ≤ y k.succ := hy_mono (Fin.castSucc_le_succ k)
            have heq : y k.succ = y k.castSucc := le_antisymm (htie.trans hle1) hle2
            simp [hkp, heq]
          · have hnot : ¬ (y k.succ ≤ x i ∧ y k.succ ≤ x j) := fun h => htie (hiff.mp h)
            by_cases h1 : y k.succ ≤ x i
            · have h2 : ¬ y k.succ ≤ x j := fun h2 => hnot ⟨h1, h2⟩
              simp [hkp, h1, h2]
            · simp [hkp, h1]
      simp_rw [hterm]
      have htele : ∀ (t : ℕ) (ht : t ≤ m'),
          r (y 0) + ∑ k : Fin m', (if k.val < t then r (y k.succ) - r (y k.castSucc) else 0) =
            r (y ⟨t, by omega⟩) := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          have ht' : t ≤ m' := by omega
          have hstep : ∑ k : Fin m', (if k.val < t + 1 then r (y k.succ) - r (y k.castSucc) else 0) =
              (∑ k : Fin m', (if k.val < t then r (y k.succ) - r (y k.castSucc) else 0)) +
              (r (y ⟨t + 1, by omega⟩) - r (y ⟨t, by omega⟩)) := by
            let kt : Fin m' := ⟨t, by omega⟩
            have hL := (Finset.add_sum_erase Finset.univ
              (fun k : Fin m' => if k.val < t + 1 then r (y k.succ) - r (y k.castSucc) else 0)
              (Finset.mem_univ kt)).symm
            have hR := (Finset.add_sum_erase Finset.univ
              (fun k : Fin m' => if k.val < t then r (y k.succ) - r (y k.castSucc) else 0)
              (Finset.mem_univ kt)).symm
            rw [hL, hR]
            have hkt1 : kt.val < t + 1 := Nat.lt_succ_self t
            have hkt2 : ¬ kt.val < t := Nat.lt_irrefl t
            simp only [hkt1, hkt2, ↓reduceIte, zero_add]
            have hrest : ∑ k ∈ Finset.univ.erase kt,
                  (if k.val < t + 1 then r (y k.succ) - r (y k.castSucc) else 0) =
                ∑ k ∈ Finset.univ.erase kt,
                  (if k.val < t then r (y k.succ) - r (y k.castSucc) else 0) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hne : k.val ≠ t := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
              have hiff : k.val < t + 1 ↔ k.val < t := by omega
              simp [hiff]
            rw [hrest, add_comm]
            rfl
          rw [hstep, ← add_assoc, ih ht']
          ring
      exact (htele p.val (Nat.le_of_lt_succ p.isLt)).symm
    simp_rw [hdecomp, mul_add, add_mul, Finset.sum_add_distrib]
    refine add_nonneg ?_ ?_
    · have h0 : ∑ i : Fin (m' + 1), ∑ j : Fin (m' + 1), c i * r (y 0) * c j =
          r (y 0) * (∑ i : Fin (m' + 1), c i) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h0]
      exact mul_nonneg (hr_nn (y 0) (hy_mem 0)) (sq_nonneg _)
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      have hswap :
          ∑ i : Fin (m' + 1), ∑ j : Fin (m' + 1), ∑ k : Fin m',
            c i * ((r (y k.succ) - r (y k.castSucc)) *
              ((if y k.succ ≤ x i then (1 : ℝ) else 0) *
               (if y k.succ ≤ x j then (1 : ℝ) else 0))) * c j =
          ∑ k : Fin m', ∑ i : Fin (m' + 1), ∑ j : Fin (m' + 1),
            c i * ((r (y k.succ) - r (y k.castSucc)) *
              ((if y k.succ ≤ x i then (1 : ℝ) else 0) *
               (if y k.succ ≤ x j then (1 : ℝ) else 0))) * c j := by
        calc
          _ = ∑ i : Fin (m' + 1), ∑ k : Fin m', ∑ j : Fin (m' + 1),
                c i * ((r (y k.succ) - r (y k.castSucc)) *
                  ((if y k.succ ≤ x i then (1 : ℝ) else 0) *
                   (if y k.succ ≤ x j then (1 : ℝ) else 0))) * c j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_nonneg fun k _ => ?_
      have hk_nn : 0 ≤ r (y k.succ) - r (y k.castSucc) :=
        sub_nonneg.mpr (hr_mono (hy_mem _) (hy_mem _) (hy_mono (Fin.castSucc_le_succ k)))
      have hsq : ∑ i : Fin (m' + 1), ∑ j : Fin (m' + 1),
          c i * ((r (y k.succ) - r (y k.castSucc)) *
            ((if y k.succ ≤ x i then (1 : ℝ) else 0) *
             (if y k.succ ≤ x j then (1 : ℝ) else 0))) * c j =
          (r (y k.succ) - r (y k.castSucc)) *
            (∑ i : Fin (m' + 1), c i * (if y k.succ ≤ x i then (1 : ℝ) else 0)) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsq]
      exact mul_nonneg hk_nn (sq_nonneg _)

/-- Any nonnegative weakly decreasing function `r` gives a PSD kernel `r (max x y)`. -/
lemma isPSDKernel_max_of_antitone {S : Set ℝ} {r : ℝ → ℝ}
    (hr_nn : ∀ x ∈ S, 0 ≤ r x) (hr_anti : AntitoneOn r S) :
    IsPSDKernel S (fun x y => r (max x y)) := by
  have hneg : IsPSDKernel (Neg.neg '' S) (fun u v => r (-(min u v))) := by
    exact isPSDKernel_min_of_mono (S := Neg.neg '' S) (r := fun u => r (-u))
      (fun u ⟨x, hx, hux⟩ => by rw [← hux, neg_neg]; exact hr_nn x hx)
      (fun u ⟨x, hx, hux⟩ v ⟨y, hy, hvy⟩ huv => by
        dsimp only
        rw [← hux, ← hvy, neg_neg, neg_neg]
        exact hr_anti hy hx (by linarith))
  have hcomp := isPSDKernel_comp (S := S) (T := Neg.neg '' S) (φ := Neg.neg)
    (fun x hx => ⟨x, hx, rfl⟩) hneg
  have hEq : (fun x y : ℝ => r (max x y)) = (fun x y : ℝ => r (-min (-x) (-y))) := by
    funext x y
    congr 1
    simp only [max_def, min_def]
    split_ifs <;> linarith
  rwa [hEq]

end PSDKernels

section AnchorCriterion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Single anchor term in Lemma 2.1: for `B >= 0` and real PSD `K`,
`∑_{j, k} B_{ij} B_{jk} B_{ki} K_{jk}` is real and nonnegative. -/
lemma anchor_term_nonneg {B : Matrix ι ι ℂ} (hB : B.PosSemidef)
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (i : ι) :
    0 ≤ (∑ j : ι, ∑ k : ι, B i j * B j k * B k i * (K j k : ℂ)).re ∧
    (∑ j : ι, ∑ k : ι, B i j * B j k * B k i * (K j k : ℂ)).im = 0 := by
  have hKC : (K.map Complex.ofReal).PosSemidef := posSemidef_ofReal hK
  have hSchur : (B.hadamard (K.map Complex.ofReal)).PosSemidef := hB.hadamard hKC
  let u : ι → ℂ := fun j => B j i
  have hquad : star u ⬝ᵥ ((B.hadamard (K.map Complex.ofReal)) *ᵥ u) =
      ∑ j : ι, ∑ k : ι, B i j * B j k * B k i * (K j k : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.map_apply,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hBij : star (u j) = B i j := by
      have := congrArg (fun M : Matrix ι ι ℂ => M i j) hB.isHermitian.eq
      simpa [u, Matrix.conjTranspose_apply] using this
    rw [hBij]
    ring
  have hnn := hSchur.dotProduct_mulVec_nonneg u
  rw [hquad] at hnn
  have hnc := Complex.nonneg_iff.mp hnn
  exact ⟨hnc.1, hnc.2.symm⟩

/-- Lemma 2.1 (Three-letter anchor-kernel criterion) on diagonal positive definite `A`. -/
lemma three_letter_anchor_kernel_diag {n : ℕ} {K : ℝ → ℝ → ℝ → ℝ}
    (hK_psd : ∀ x > 0, IsPSDKernel (Set.Ioi 0) (K x))
    (hK_split : ∀ x > 0, ∀ y > 0, ∀ z > 0,
      defectD n 3 ![x, y, z] = K x y z + K y z x + K z x y)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    (compCount n 3 : ℂ) *
        (wordAvg n 3 (Matrix.diagonal (Complex.ofReal ∘ a)) B -
          altTrace n 3 (Matrix.diagonal (Complex.ofReal ∘ a)) B) =
      3 * ∑ i : ι, ∑ j : ι, ∑ k : ι,
        B i j * B j k * B k i * (K (a i) (a j) (a k) : ℂ) ∧
    ∀ i : ι, 0 ≤ (∑ j : ι, ∑ k : ι, B i j * B j k * B k i * (K (a i) (a j) (a k) : ℂ)).re := by
  have heq :
      (compCount n 3 : ℂ) *
        (wordAvg n 3 (Matrix.diagonal (Complex.ofReal ∘ a)) B -
          altTrace n 3 (Matrix.diagonal (Complex.ofReal ∘ a)) B) =
      3 * ∑ i : ι, ∑ j : ι, ∑ k : ι,
        B i j * B j k * B k i * (K (a i) (a j) (a k) : ℂ) := by
    rw [spectral_expansion n 3 (by omega) (fun i => (ha i).le) B]
    let e : (Fin 3 → ι) ≃ ι × ι × ι :=
      { toFun := fun idx => (idx 0, idx 1, idx 2)
        invFun := fun ⟨i, j, k⟩ => ![i, j, k]
        left_inv := fun idx => by ext t; fin_cases t <;> rfl
        right_inv := fun ⟨i, j, k⟩ => rfl }
    rw [Fintype.sum_equiv e _
      (fun p : ι × ι × ι =>
        B p.1 p.2.1 * B p.2.1 p.2.2 * B p.2.2 p.1 *
          ((K (a p.1) (a p.2.1) (a p.2.2) + K (a p.2.1) (a p.2.2) (a p.1) +
            K (a p.2.2) (a p.1) (a p.2.1) : ℝ) : ℂ)) fun idx => ?_]
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
      have hrot1 :
          ∑ i : ι, ∑ j : ι, ∑ k : ι,
            B i j * B j k * B k i * (K (a j) (a k) (a i) : ℂ) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι,
            B i j * B j k * B k i * (K (a i) (a j) (a k) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      have hrot2 :
          ∑ i : ι, ∑ j : ι, ∑ k : ι,
            B i j * B j k * B k i * (K (a k) (a i) (a j) : ℂ) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι,
            B i j * B j k * B k i * (K (a i) (a j) (a k) : ℂ) := by
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [hrot1, hrot2]; ring
    · have hcyc : cycProd B idx = B (idx 0) (idx 1) * B (idx 1) (idx 2) * B (idx 2) (idx 0) := by
        unfold cycProd
        rw [Fin.prod_univ_three]
        rfl
      have hcomp : a ∘ idx = ![a (idx 0), a (idx 1), a (idx 2)] := by
        ext t; fin_cases t <;> rfl
      rw [hcyc, hcomp, hK_split _ (ha _) _ (ha _) _ (ha _)]
      rfl
  refine ⟨heq, fun i => ?_⟩
  let eqv := Fintype.equivFin ι
  have hKfin := hK_psd (a i) (ha i) (Fintype.card ι) (a ∘ eqv.symm) (fun t => ha _)
  have hKmat : (Matrix.of fun j k : ι => K (a i) (a j) (a k)).PosSemidef := by
    have hsub := hKfin.submatrix eqv
    convert hsub using 1
    ext j k; simp [Function.comp_apply]
  exact (anchor_term_nonneg hB hKmat i).1

/-- Lemma 2.1: If `D_{n,3}` admits an anchor-kernel splitting into PSD kernels on `(0, ∞)`,
then `Tr((A^{n/3} B)^3) <= A_{n,3}(A, B)` for ALL `A >= 0` and `B >= 0` in every finite dimension. -/
theorem three_letter_anchor_kernel_criterion {n : ℕ} (hn : 1 ≤ n) {K : ℝ → ℝ → ℝ → ℝ}
    (hK_psd : ∀ x > 0, IsPSDKernel (Set.Ioi 0) (K x))
    (hK_split : ∀ x > 0, ∀ y > 0, ∀ z > 0,
      defectD n 3 ![x, y, z] = K x y z + K y z x + K z x y)
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (altTrace n 3 A B).re ≤ (wordAvg n 3 A B).re := by
  refine bmv_posSemidef_of_posDef hn (by omega) (fun A' hA' => ?_) hA
  let U : Matrix.unitaryGroup ι ℂ := hA'.isHermitian.eigenvectorUnitary
  let a : ι → ℝ := hA'.isHermitian.eigenvalues
  let B' : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)
  have hU1 := unitary_mul_conjTranspose U
  have hA_eq : A' = (U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ a) * (U : Matrix ι ι ℂ)ᴴ :=
    spectral_eq hA'.isHermitian
  have hB_eq : B = (U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ := by
    simp only [B']
    calc
      B = 1 * B * 1 := by simp
      _ = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * B * ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by
        rw [hU1]
      _ = (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
  have hB'_psd : B'.PosSemidef := hB.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)
  have hdiag_herm : (Matrix.diagonal (Complex.ofReal ∘ a)).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
  rw [hA_eq, hB_eq, wordAvg_conj_unitary, altTrace_conj_unitary _ _ _ hdiag_herm]
  obtain ⟨heq, hnn⟩ := three_letter_anchor_kernel_diag hK_psd hK_split hA'.eigenvalues_pos hB'_psd
  have hre := congrArg Complex.re heq
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.sub_re] at hre
  have hrhs : 0 ≤ (3 * ∑ i : ι, ∑ j : ι, ∑ k : ι,
      B' i j * B' j k * B' k i * (K (a i) (a j) (a k) : ℂ)).re := by
    rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hnn i)
  have hNpos : (0 : ℝ) < (compCount n 3 : ℝ) := by
    rw [compCount_three_real]; positivity
  nlinarith

end AnchorCriterion

end
end RefinedBMV
