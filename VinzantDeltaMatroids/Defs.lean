module

public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic

/-!
# Core Definitions for Valuated Δ-Matroids and Rank-One Hermitian Defect

This file defines:
- `conjTransposeσ`: the conjugate transpose `A* = (σ(A))ᵀ` with respect to an automorphic
  involution `σ : K ≃+* K`;
- `principalMinor`: the principal minor `A_S = det A[S, S]` for `S : Finset (Fin n)`
  (with `A_∅ = 1`);
- `rank_le_one_iff_two_by_two_minors_eq_zero`: over any field, `rank H ≤ 1` iff all `2 × 2`
  minors of `H` vanish;
- `IsDeltaMatroid`, `shiftedVal`, `minFamily`, `IsValuatedDeltaMatroid`: the symmetric-exchange
  and regular-subdivision lower-face definitions of Δ-matroids and valuated Δ-matroids
  matching Cheung–Chin–Liu–Vinzant (*Algebraic Combinatorics* 9(5), 2026, §1);
- Invariance of `IsValuatedDeltaMatroid` under additive constant shifts and coordinate flips
  (`symmDiff · C`), including global complementation.
-/

@[expose] public section

namespace VinzantDeltaMatroids

open Matrix Finset

section MatrixInvolutions

variable {R : Type*} [CommRing R] {m n : Type*}

/-- The conjugate transpose `A*` of a matrix with respect to a ring automorphism `σ`. -/
def conjTransposeσ (σ : R ≃+* R) (A : Matrix m n R) : Matrix n m R :=
  (A.map σ)ᵀ

@[simp]
lemma conjTransposeσ_apply (σ : R ≃+* R) (A : Matrix m n R) (i : n) (j : m) :
    conjTransposeσ σ A i j = σ (A j i) :=
  rfl

@[simp]
lemma conjTransposeσ_zero (σ : R ≃+* R) :
    conjTransposeσ σ (0 : Matrix m n R) = 0 := by
  ext i j; simp

@[simp]
lemma conjTransposeσ_one [DecidableEq n] (σ : R ≃+* R) :
    conjTransposeσ σ (1 : Matrix n n R) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

@[simp]
lemma conjTransposeσ_add (σ : R ≃+* R) (A B : Matrix m n R) :
    conjTransposeσ σ (A + B) = conjTransposeσ σ A + conjTransposeσ σ B := by
  ext i j; simp

@[simp]
lemma conjTransposeσ_neg (σ : R ≃+* R) (A : Matrix m n R) :
    conjTransposeσ σ (-A) = -conjTransposeσ σ A := by
  ext i j; simp

@[simp]
lemma conjTransposeσ_sub (σ : R ≃+* R) (A B : Matrix m n R) :
    conjTransposeσ σ (A - B) = conjTransposeσ σ A - conjTransposeσ σ B := by
  ext i j; simp

@[simp]
lemma conjTransposeσ_smul (σ : R ≃+* R) (c : R) (A : Matrix m n R) :
    conjTransposeσ σ (c • A) = σ c • conjTransposeσ σ A := by
  ext i j; simp

@[simp]
lemma conjTransposeσ_diagonal [DecidableEq n] (σ : R ≃+* R) (d : n → R) :
    conjTransposeσ σ (diagonal d) = diagonal (fun i => σ (d i)) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, h, eq_comm]

lemma conjTransposeσ_mul [Fintype n] {p : Type*} (σ : R ≃+* R)
    (A : Matrix m n R) (B : Matrix n p R) :
    conjTransposeσ σ (A * B) = conjTransposeσ σ B * conjTransposeσ σ A := by
  ext i j
  simp [conjTransposeσ, Matrix.mul_apply, mul_comm]

lemma conjTransposeσ_conjTransposeσ (σ : R ≃+* R) (hσ : Function.Involutive σ)
    (A : Matrix m n R) :
    conjTransposeσ σ (conjTransposeσ σ A) = A := by
  ext i j
  simp [hσ (A i j)]

lemma conjTransposeσ_inv [Fintype n] [DecidableEq n] (σ : R ≃+* R)
    (A : Matrix n n R) (hA : IsUnit A.det) :
    conjTransposeσ σ A⁻¹ = (conjTransposeσ σ A)⁻¹ := by
  have hmul : conjTransposeσ σ A⁻¹ * conjTransposeσ σ A = 1 := by
    rw [← conjTransposeσ_mul, Matrix.mul_nonsing_inv A hA, conjTransposeσ_one]
  exact (Matrix.inv_eq_left_inv hmul).symm

end MatrixInvolutions

section PrincipalMinors

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The principal minor `A_S = det A[S, S]` for `S : Finset (Fin n)`. -/
def principalMinor (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) : R :=
  (A.submatrix ((↑) : S → Fin n) ((↑) : S → Fin n)).det

@[simp]
lemma principalMinor_empty (A : Matrix (Fin n) (Fin n) R) :
    principalMinor A ∅ = 1 := by
  unfold principalMinor
  exact Matrix.det_isEmpty

@[simp]
lemma principalMinor_singleton (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    principalMinor A {i} = A i i := by
  unfold principalMinor
  let _ : Unique ({i} : Finset (Fin n)) :=
    { default := ⟨i, mem_singleton_self i⟩
      uniq := fun ⟨x, hx⟩ => Subtype.ext (mem_singleton.mp hx) }
  rw [Matrix.det_unique]
  rfl

lemma principalMinor_pair (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} (hij : i ≠ j) :
    principalMinor A ({i, j} : Finset (Fin n)) = A i i * A j j - A i j * A j i := by
  unfold principalMinor
  let e : Fin 2 ≃ ({i, j} : Finset (Fin n)) :=
    { toFun := fun k =>
        if hk : k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
      invFun := fun x =>
        if hx : x.1 = i then 0 else 1
      left_inv := fun k => by
        fin_cases k
        · simp
        · simp [hij.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases mem_insert.mp hx with rfl | hx'
        · simp
        · have hx'' : x = j := mem_singleton.mp hx'
          subst hx''
          simp [hij.symm] }
  rw [← Matrix.det_submatrix_equiv_self e]
  rw [Matrix.det_fin_two]
  simp [e]

lemma principalMinor_map {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) (U : Finset (Fin n)) :
    principalMinor (A.map f) U = f (principalMinor A U) := by
  unfold principalMinor
  have hsub :
      (A.map f).submatrix ((↑) : U → Fin n) ((↑) : U → Fin n) =
        f.mapMatrix (A.submatrix ((↑) : U → Fin n) ((↑) : U → Fin n)) := rfl
  rw [hsub, RingHom.map_det]

lemma principalMinor_diagonal_mul_mul_diagonal (d : Fin n → R)
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    principalMinor (diagonal d * A * diagonal d) S =
      (∏ i ∈ S, d i) * principalMinor A S * (∏ i ∈ S, d i) := by
  unfold principalMinor
  have hsub :
      (diagonal d * A * diagonal d).submatrix ((↑) : S → Fin n) ((↑) : S → Fin n) =
        diagonal (fun i : S => d i.1) *
          A.submatrix ((↑) : S → Fin n) ((↑) : S → Fin n) *
          diagonal (fun i : S => d i.1) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ i : S, d i.1) = ∏ i ∈ S, d i := by
    exact Finset.prod_coe_sort S d
  rw [hprod]

end PrincipalMinors

section RankOne

variable {K : Type*} [Field K] {n : ℕ}

/-- Over a field, a matrix has rank at most `1` iff all its `2 × 2` minors vanish. -/
theorem rank_le_one_iff_two_by_two_minors_eq_zero (H : Matrix (Fin n) (Fin n) K) :
    H.rank ≤ 1 ↔ ∀ i₁ i₂ j₁ j₂ : Fin n, H i₁ j₁ * H i₂ j₂ - H i₁ j₂ * H i₂ j₁ = 0 := by
  constructor
  · intro hrank i₁ i₂ j₁ j₂
    let S : Matrix (Fin 2) (Fin 2) K := H.submatrix ![i₁, i₂] ![j₁, j₂]
    have hSrank : S.rank ≤ 1 := (Matrix.rank_submatrix_le H ![i₁, i₂] ![j₁, j₂]).trans hrank
    have hSdet : S.det = 0 := by
      by_contra hne
      have hcard : S.rank = Fintype.card (Fin 2) := Matrix.rank_of_det_ne_zero hne
      simp at hcard
      omega
    have hdet2 : S.det = H i₁ j₁ * H i₂ j₂ - H i₁ j₂ * H i₂ j₁ := by
      rw [Matrix.det_fin_two]
      rfl
    exact hdet2.symm.trans hSdet
  · intro hminors
    by_cases hH : H = 0
    · subst hH
      simp [Matrix.rank_zero]
    · have hex : ∃ i₀ j₀ : Fin n, H i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hH
        ext i j
        exact hall i j
      rcases hex with ⟨i₀, j₀, hne⟩
      let u : Fin n → K := fun i => H i j₀
      let v : Fin n → K := fun j => (H i₀ j₀)⁻¹ * H i₀ j
      have hEq : H = Matrix.vecMulVec u v := by
        ext i j
        simp only [Matrix.vecMulVec_apply, u, v]
        have hm := hminors i₀ i j₀ j
        have hmul : H i₀ j₀ * H i j = H i₀ j * H i j₀ := sub_eq_zero.mp hm
        calc
          H i j = (H i₀ j₀)⁻¹ * (H i₀ j₀ * H i j) := by
            rw [inv_mul_cancel_left₀ hne]
          _ = (H i₀ j₀)⁻¹ * (H i₀ j * H i j₀) := by rw [hmul]
          _ = H i j₀ * ((H i₀ j₀)⁻¹ * H i₀ j) := by ring
      rw [hEq]
      exact Matrix.rank_vecMulVec_le u v

lemma rank_mul_congruence_le_one (X H : Matrix (Fin n) (Fin n) K) (σ : K ≃+* K)
    (hH : H.rank ≤ 1) :
    (conjTransposeσ σ X * H * X).rank ≤ 1 := by
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hH

end RankOne

section DeltaMatroid

variable {n : ℕ}

/-- A Δ-matroid (in the symmetric-exchange sense of Bouchet / Cheung–Chin–Liu–Vinzant §1):
a nonempty family of subsets of `Fin n` satisfying the symmetric exchange axiom
(allowing `j = i`, in which case `{i, j} = {i}` is a singleton exchange). -/
def IsDeltaMatroid (F : Set (Finset (Fin n))) : Prop :=
  F.Nonempty ∧
    ∀ T ∈ F, ∀ S ∈ F, ∀ i ∈ symmDiff T S,
      ∃ j ∈ symmDiff T S, symmDiff T ({i, j} : Finset (Fin n)) ∈ F

/-- Weight-shifted valuation `p(S) + ∑_{i ∈ S} w_i`. -/
noncomputable def shiftedVal (p : Finset (Fin n) → WithTop ℝ) (w : Fin n → ℝ)
    (S : Finset (Fin n)) : WithTop ℝ :=
  p S + ((∑ i ∈ S, w i : ℝ) : WithTop ℝ)

/-- The lower-face minimizing family `ℱ_w` of subsets minimizing `p(S) + ∑_{i ∈ S} w_i`
with finite value. -/
noncomputable def minFamily (p : Finset (Fin n) → WithTop ℝ) (w : Fin n → ℝ) :
    Set (Finset (Fin n)) :=
  {S | shiftedVal p w S ≠ ⊤ ∧ ∀ U : Finset (Fin n), shiftedVal p w S ≤ shiftedVal p w U}

/-- A function `p : Finset (Fin n) → WithTop ℝ` is a valuated Δ-matroid if its effective domain
is nonempty and every lower-face minimizing family `minFamily p w` (`w : Fin n → ℝ`) is a
Δ-matroid (equivalently, every cell in its induced regular subdivision of `[0,1]^n` is a
Δ-matroid polytope). -/
def IsValuatedDeltaMatroid (p : Finset (Fin n) → WithTop ℝ) : Prop :=
  (∃ S : Finset (Fin n), p S ≠ ⊤) ∧ ∀ w : Fin n → ℝ, IsDeltaMatroid (minFamily p w)

/-- The principal-minor valuation function `S ↦ ν(det A[S, S])`. -/
noncomputable def principalMinorVal {K : Type*} [Field K] (ν : AddValuation K (WithTop ℝ))
    (A : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) : WithTop ℝ :=
  ν (principalMinor A S)

lemma isValuatedDeltaMatroid_add_const {p : Finset (Fin n) → WithTop ℝ} (c : ℝ)
    (hp : IsValuatedDeltaMatroid p) :
    IsValuatedDeltaMatroid (fun S => (c : WithTop ℝ) + p S) := by
  refine ⟨?_, fun w => ?_⟩
  · rcases hp.1 with ⟨S, hS⟩
    refine ⟨S, ?_⟩
    dsimp only
    cases h : p S with
    | top => exact (hS h).elim
    | coe r =>
      rw [← WithTop.coe_add]
      exact WithTop.coe_ne_top
  · have hmin : minFamily (fun S => (c : WithTop ℝ) + p S) w = minFamily p w := by
      ext S
      simp only [minFamily, Set.mem_ofPred_eq, shiftedVal]
      have hshift : ∀ U : Finset (Fin n),
          (c : WithTop ℝ) + p U + ((∑ i ∈ U, w i : ℝ) : WithTop ℝ) =
            (c : WithTop ℝ) + (p U + ((∑ i ∈ U, w i : ℝ) : WithTop ℝ)) := fun U => add_assoc _ _ _
      simp_rw [hshift]
      constructor
      · rintro ⟨hne, hle⟩
        refine ⟨?_, fun U => ?_⟩
        · intro htop
          apply hne
          rw [htop, WithTop.add_top]
        · exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp (hle U)
      · rintro ⟨hne, hle⟩
        refine ⟨?_, fun U => ?_⟩
        · cases h : p S + ((∑ i ∈ S, w i : ℝ) : WithTop ℝ) with
          | top => exact (hne h).elim
          | coe r =>
            rw [← WithTop.coe_add]
            exact WithTop.coe_ne_top
        · exact add_le_add_right (hle U) _
    rw [hmin]
    exact hp.2 w

/-- Flipping coordinates in a fixed mask `C : Finset (Fin n)` (`S ↦ S △ C`) preserves the
property of being a valuated Δ-matroid. This simultaneously covers coordinate-pair swaps and
global complementation (`C = Finset.univ`). -/
lemma isValuatedDeltaMatroid_comp_symmDiff {p : Finset (Fin n) → WithTop ℝ}
    (C : Finset (Fin n)) (hp : IsValuatedDeltaMatroid p) :
    IsValuatedDeltaMatroid (fun S => p (symmDiff S C)) := by
  refine ⟨?_, fun w => ?_⟩
  · rcases hp.1 with ⟨S, hS⟩
    refine ⟨symmDiff S C, ?_⟩
    simpa [symmDiff_assoc] using hS
  · let w' : Fin n → ℝ := fun i => if i ∈ C then -w i else w i
    have hsum : ∀ S : Finset (Fin n),
        (∑ i ∈ S, w i) = (∑ i ∈ C, w i) + ∑ i ∈ symmDiff S C, w' i := by
      intro S
      have h1 : (∑ i ∈ S, w i) = ∑ i : Fin n, if i ∈ S then w i else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : (∑ i ∈ C, w i) = ∑ i : Fin n, if i ∈ C then w i else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have h3 : (∑ i ∈ symmDiff S C, w' i) =
          ∑ i : Fin n, if i ∈ symmDiff S C then w' i else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, h2, h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiS : i ∈ S <;> by_cases hiC : i ∈ C <;>
        simp [w', hiS, hiC, Finset.mem_symmDiff]
    have hmem : ∀ S : Finset (Fin n),
        S ∈ minFamily (fun U => p (symmDiff U C)) w ↔ symmDiff S C ∈ minFamily p w' := by
      intro S
      simp only [minFamily, Set.mem_ofPred_eq, shiftedVal]
      have hrew : ∀ U : Finset (Fin n),
          p (symmDiff U C) + ((∑ i ∈ U, w i : ℝ) : WithTop ℝ) =
            ((∑ i ∈ C, w i : ℝ) : WithTop ℝ) +
              (p (symmDiff U C) + ((∑ i ∈ symmDiff U C, w' i : ℝ) : WithTop ℝ)) := by
        intro U
        rw [hsum U, WithTop.coe_add]
        ac_rfl
      simp_rw [hrew]
      constructor
      · rintro ⟨hne, hle⟩
        refine ⟨?_, fun V => ?_⟩
        · intro htop
          apply hne
          rw [htop, WithTop.add_top]
        · have hV := hle (symmDiff V C)
          have hVV : symmDiff (symmDiff V C) C = V := by simp
          rw [hVV] at hV
          exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp hV
      · rintro ⟨hne, hle⟩
        refine ⟨?_, fun U => ?_⟩
        · cases h : p (symmDiff S C) + ((∑ i ∈ symmDiff S C, w' i : ℝ) : WithTop ℝ) with
          | top => exact (hne h).elim
          | coe r =>
            rw [← WithTop.coe_add]
            exact WithTop.coe_ne_top
        · exact add_le_add_right (hle (symmDiff U C)) _
    rcases hp.2 w' with ⟨⟨T₀, hT₀⟩, hSEA⟩
    refine ⟨⟨symmDiff T₀ C, ?_⟩, ?_⟩
    · rw [hmem]
      simpa [symmDiff_assoc] using hT₀
    · intro T hT S hS i hi
      have hT' : symmDiff T C ∈ minFamily p w' := (hmem T).mp hT
      have hS' : symmDiff S C ∈ minFamily p w' := (hmem S).mp hS
      have hsd : symmDiff (symmDiff T C) (symmDiff S C) = symmDiff T S := by
        ext x
        simp only [Finset.mem_symmDiff]
        tauto
      have hi' : i ∈ symmDiff (symmDiff T C) (symmDiff S C) := by rwa [hsd]
      rcases hSEA (symmDiff T C) hT' (symmDiff S C) hS' i hi' with ⟨j, hj', hstep⟩
      refine ⟨j, ?_, ?_⟩
      · rwa [hsd] at hj'
      · rw [hmem]
        have hstep_eq : symmDiff (symmDiff T ({i, j} : Finset (Fin n))) C =
            symmDiff (symmDiff T C) ({i, j} : Finset (Fin n)) := by
          ext x
          simp only [Finset.mem_symmDiff]
          tauto
        rwa [hstep_eq]

lemma isValuatedDeltaMatroid_compl {p : Finset (Fin n) → WithTop ℝ}
    (hp : IsValuatedDeltaMatroid p) :
    IsValuatedDeltaMatroid (fun S => p (Finset.univ \ S)) := by
  have hEq : (fun S : Finset (Fin n) => p (Finset.univ \ S)) =
      (fun S : Finset (Fin n) => p (symmDiff S Finset.univ)) := by
    funext S
    congr 1
    ext x
    simp [Finset.mem_symmDiff]
  rw [hEq]
  exact isValuatedDeltaMatroid_comp_symmDiff Finset.univ hp

end DeltaMatroid

end VinzantDeltaMatroids
