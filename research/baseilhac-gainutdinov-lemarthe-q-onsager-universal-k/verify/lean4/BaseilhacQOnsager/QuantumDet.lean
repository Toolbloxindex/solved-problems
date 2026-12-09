import BaseilhacQOnsager.Commutant

/-!
# Quantum Determinant, Singlet Normalization, and Exact Uniqueness Up to Sign

This module formalizes Lemmas 3.2, 3.3, and 3.4 of the manuscript together with the
direct spin-1/2 opposite-coproduct singlet invariance calculation:

1. Counit normalization (`Lemma 3.2` / `counit_eq_one`): for any algebra with polynomial
   center and any nonzero element `UK` in a `B`-module, a central idempotent `e ∈ Z(B)`
   acting as the identity on `UK` must equal `1`.
2. Four-dimensional auxiliary tensor space `Fin 2 × Fin 2` (`leg1`, `leg2`, `flipP`,
   `projMinus`, `singletVec`, `singletDual`, `singletContract`), with all exact algebraic
   identities over a noncommutative ring `B` including `tr_{12}(P^- X) = s^* X s` and
   order-preserving conjugation by the scalar flip `P`.
3. Direct verification of spin-1/2 opposite-coproduct (`Δ^op`) triviality of the singlet
   line `K s` at spectral ratio `w_1 / w_2 = q⁻¹` (and failure at the reversed ratio `q`).
4. Six-vertex R-matrix `R(z)` and `R(q u^2)`, the identity `R(q⁻¹) = -2 (q - q⁻¹) P^-`,
   the quantum determinant `Γ(u) = tr_{12}(P^- K_{0,1}(u) R(q u^2) K_{0,2}(u q))`,
   the noncommutative reflection-flip identity (`Lemma 3.3(a)`), the explicit scalar
   universal R-matrix factor `μ_{1/2}(q u^2)`, and the exact leading constant term
   `F_0 = -ρ q^{1/2} / (q - q⁻¹)^2` (`Lemma 3.3(b)`).
5. The normalization functional equation `F(u) f(u) f(u q) = 1` over a polynomial center `Z`
   (`Lemma 3.4` / `norm_eq_exact_two_solutions`): valuation forcing (`m = 0`), scalar square
   root constant term, explicit recursive construction, even parity via `u ↦ -u`,
   invertibility in `Z[[u⁻²]]^\times`, and exact two-solution classification differing
   solely by an overall sign.
-/

open Finset Matrix HahnSeries

noncomputable section

namespace BaseilhacQOnsager

/-! ## 1. Counit Normalization (Lemma 3.2) -/

/-- **Lemma 3.2 (Counit Normalization)**: if `e ∈ B` is central, idempotent (`e^2 = e`),
and fixes a nonzero element `UK ≠ 0` of a `B`-module `M`, then `e = 1`. -/
theorem counit_eq_one {K B M : Type*} [Field K] [Ring B] [Algebra K B]
    [AddCommGroup M] [Module B M] {W0 W1 : B} (hT : TerwilligerAlgebra K B W0 W1)
    {UK : M} (hUK : UK ≠ 0) {e : B}
    (he_cent : ∀ b : B, e * b = b * e)
    (he_idem : e ^ 2 = e)
    (he_fix : e • UK = UK) :
    e = 1 := by
  have he_mem : e ∈ Subalgebra.center K B := by
    rw [Subalgebra.mem_center_iff]
    intro b
    exact (he_cent b).symm
  let eZ : Subalgebra.center K B := ⟨e, he_mem⟩
  have heZ_idem : eZ ^ 2 = eZ := Subtype.ext he_idem
  rcases hT.center_idempotent heZ_idem with h0 | h1
  · exfalso
    have he0 : e = 0 := congrArg Subtype.val h0
    rw [he0, zero_smul] at he_fix
    exact hUK he_fix.symm
  · exact congrArg Subtype.val h1

/-! ## 2. Four-Dimensional Auxiliary Space `Fin 2 × Fin 2` and Singlet Contraction -/

/-- First-leg operator `X_1 = X ⊗ I_2` on `Fin 2 × Fin 2` over any ring `R`. -/
def leg1 {R : Type*} [Zero R] (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => if i₂ = j₂ then X i₁ j₁ else 0

/-- Second-leg operator `X_2 = I_2 ⊗ X` on `Fin 2 × Fin 2` over any ring `R`. -/
def leg2 {R : Type*} [Zero R] (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => if i₁ = j₁ then X i₂ j₂ else 0

/-- Permutation (flip) operator `P(e_a ⊗ e_b) = e_b ⊗ e_a` on `Fin 2 × Fin 2`. -/
def flipP (K : Type*) [Zero K] [One K] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0

/-- Rank-one antisymmetrizer `P^- = (1/2) (I_4 - P)` on `Fin 2 × Fin 2`. -/
def projMinus (K : Type*) [Field K] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  (2 : K)⁻¹ • (1 - flipP K)

/-- Singlet column vector `s = e_1 ⊗ e_2 - e_2 ⊗ e_1`. -/
def singletVec (K : Type*) [Ring K] : (Fin 2 × Fin 2) → K
  | (0, 1) => 1
  | (1, 0) => -1
  | _ => 0

/-- Dual singlet row vector `s^* = (1/2) (e_1^* ⊗ e_2^* - e_2^* ⊗ e_1^*)`. -/
def singletDual (K : Type*) [Field K] : (Fin 2 × Fin 2) → K
  | (0, 1) => (2 : K)⁻¹
  | (1, 0) => -(2 : K)⁻¹
  | _ => 0

/-- Singlet contraction `s^* X s` for any 4x4 matrix `X` over a `K`-algebra `R`
(requiring no commutativity of `R`). -/
def singletContract {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) : R :=
  ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, (singletDual K a * singletVec K b) • X a b

lemma singletContract_explicit {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    singletContract (K := K) X =
      (2 : K)⁻¹ • (X (0, 1) (0, 1) - X (0, 1) (1, 0) - X (1, 0) (0, 1) + X (1, 0) (1, 0)) := by
  simp only [singletContract, Fintype.sum_prod_type, Fin.sum_univ_two, singletDual, singletVec,
    mul_zero, zero_smul, add_zero, zero_add, mul_one, mul_neg, neg_neg,
    neg_smul, smul_add, smul_sub]
  abel

lemma singletDual_dot_singletVec {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ∑ a : Fin 2 × Fin 2, singletDual K a * singletVec K a = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, singletDual, singletVec]
  field_simp [h2]
  ring

lemma singletVec_outer_singletDual {K : Type*} [Field K] :
    Matrix.of (fun a b : Fin 2 × Fin 2 => singletVec K a * singletDual K b) = projMinus K := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [projMinus, flipP, singletVec, singletDual]

lemma flipP_sq {K : Type*} [Field K] : flipP K * flipP K = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [flipP, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma flipP_mulVec_singlet {K : Type*} [Field K] :
    flipP K *ᵥ singletVec K = -singletVec K := by
  ext ⟨i₁, i₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp [flipP, singletVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma singletDual_vecMul_flipP {K : Type*} [Field K] :
    singletDual K ᵥ* flipP K = -singletDual K := by
  ext ⟨j₁, j₂⟩
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp [flipP, singletDual, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma projMinus_sq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    projMinus K * projMinus K = projMinus K := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [projMinus, flipP, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    field_simp [h2] <;> ring

/-- Over any noncommutative `K`-algebra `R`, `tr_{12}(P^- X) = s^* X s`. -/
lemma trace_projMinus_mul_eq_singletContract {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    Matrix.trace (liftMat (B := R) (projMinus K) * X) = singletContract (K := K) X := by
  rw [singletContract_explicit]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    liftMat_apply, projMinus, flipP, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  simp only [Fin.isValue, Prod.mk.injEq, and_self, ↓reduceIte, sub_self, mul_zero, map_zero,
    zero_mul, add_zero, zero_add, zero_ne_one, one_ne_zero, and_false,
    and_true, sub_zero, mul_one, zero_sub, mul_neg, map_neg, neg_mul]
  simp only [Algebra.smul_def, mul_add, mul_sub]
  abel

lemma singletContract_projMinus_left {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (h2 : (2 : K) ≠ 0) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    singletContract (K := K) (liftMat (B := R) (projMinus K) * X) = singletContract (K := K) X := by
  rw [← trace_projMinus_mul_eq_singletContract, ← Matrix.mul_assoc, ← liftMat_mul,
    projMinus_sq h2, trace_projMinus_mul_eq_singletContract]

lemma singletContract_projMinus_right {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (h2 : (2 : K) ≠ 0) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    singletContract (K := K) (X * liftMat (B := R) (projMinus K)) = singletContract (K := K) X := by
  rw [singletContract_explicit, singletContract_explicit]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, liftMat_apply,
    projMinus, flipP, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul]
  simp only [Fin.isValue, Prod.mk.injEq, and_self, ↓reduceIte, sub_self, mul_zero, map_zero,
    add_zero, zero_add, zero_ne_one, one_ne_zero, and_false, and_true,
    sub_zero, mul_one, zero_sub, mul_neg, map_neg]
  have hcomm : ∀ x : R, x * algebraMap K R (2 : K)⁻¹ = (2 : K)⁻¹ • x := by
    intro x
    rw [Algebra.smul_def, Algebra.commutes]
  simp only [hcomm]
  have hcomb :
      ((2 : K)⁻¹ • X (0, 1) (0, 1) + -((2 : K)⁻¹ • X (0, 1) (1, 0)))
      - (-((2 : K)⁻¹ • X (0, 1) (0, 1)) + (2 : K)⁻¹ • X (0, 1) (1, 0))
      - ((2 : K)⁻¹ • X (1, 0) (0, 1) + -((2 : K)⁻¹ • X (1, 0) (1, 0)))
      + (-((2 : K)⁻¹ • X (1, 0) (0, 1)) + (2 : K)⁻¹ • X (1, 0) (1, 0))
      = ((2 : K)⁻¹ + (2 : K)⁻¹) •
          (X (0, 1) (0, 1) - X (0, 1) (1, 0) - X (1, 0) (0, 1) + X (1, 0) (1, 0)) := by
    simp only [add_smul, smul_add, smul_sub]
    abel
  have h2half : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by field_simp [h2]; ring
  rw [hcomb, h2half, one_smul]

/-- Explicit entry formula for conjugation by the scalar flip `P`:
`(P X P)_{(i₁, i₂), (j₁, j₂)} = X_{(i₂, i₁), (j₂, j₁)}`, preserving exact entry order in `R`. -/
lemma flipP_conj_apply {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (i₁ i₂ j₁ j₂ : Fin 2) :
    (liftMat (B := R) (flipP K) * X * liftMat (B := R) (flipP K)) (i₁, i₂) (j₁, j₂) =
      X (i₂, i₁) (j₂, j₁) := by
  simp only [Matrix.mul_apply, liftMat_apply, flipP, Matrix.of_apply]
  have hleft : ∀ b : Fin 2 × Fin 2,
      ∑ a : Fin 2 × Fin 2,
        algebraMap K R (if i₁ = a.2 ∧ i₂ = a.1 then 1 else 0) * X a b = X (i₂, i₁) b := by
    intro b
    rw [Finset.sum_eq_single (i₂, i₁)]
    · simp
    · rintro ⟨a₁, a₂⟩ _ hne
      have hnot : ¬ (i₁ = a₂ ∧ i₂ = a₁) := by
        rintro ⟨rfl, rfl⟩
        exact hne rfl
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [hleft]
  rw [Finset.sum_eq_single (j₂, j₁)]
  · simp
  · rintro ⟨b₁, b₂⟩ _ hne
    have hnot : ¬ (b₁ = j₂ ∧ b₂ = j₁) := by
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    simp [hnot]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Conjugation by the scalar flip `P` preserves `s^* X s` without reordering entries of `R`. -/
lemma singletContract_flipP_conj {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    singletContract (K := K) (liftMat (B := R) (flipP K) * X * liftMat (B := R) (flipP K)) =
      singletContract (K := K) X := by
  rw [singletContract_explicit, singletContract_explicit]
  simp only [flipP_conj_apply]
  congr 1
  abel

/-- Order-preserving flip conjugation `P (X ⊗ I_2) P = I_2 ⊗ X` over any noncommutative ring. -/
lemma flipP_conj_leg1 {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (X : Matrix (Fin 2) (Fin 2) R) :
    liftMat (B := R) (flipP K) * leg1 X * liftMat (B := R) (flipP K) = leg2 X := by
  apply Matrix.ext
  intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [flipP_conj_apply]
  rfl

/-- Order-preserving flip conjugation `P (I_2 ⊗ X) P = X ⊗ I_2` over any noncommutative ring. -/
lemma flipP_conj_leg2 {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (X : Matrix (Fin 2) (Fin 2) R) :
    liftMat (B := R) (flipP K) * leg2 X * liftMat (B := R) (flipP K) = leg1 X := by
  apply Matrix.ext
  intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [flipP_conj_apply]
  rfl

lemma leg1_smul {R : Type*} [Ring R] (c : R) (X : Matrix (Fin 2) (Fin 2) R) :
    leg1 (c • X) = c • leg1 X := by
  apply Matrix.ext
  intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h : i₂ = j₂ <;> simp [leg1, h]

lemma leg2_smul {R : Type*} [Ring R] (c : R) (X : Matrix (Fin 2) (Fin 2) R) :
    leg2 (c • X) = c • leg2 X := by
  apply Matrix.ext
  intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h : i₁ = j₁ <;> simp [leg2, h]

lemma singletContract_mul_central {K B : Type*} [Field K] [Ring B] [Algebra K B]
    {f g : LaurentNC B} (hf : IsCentralSeries f) (hg : IsCentralSeries g)
    (A R C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (LaurentNC B)) :
    singletContract (K := K) ((g • A) * R * (f • C)) =
      f * g * singletContract (K := K) (A * R * C) := by
  have hf_cent : f ∈ Subring.center (LaurentNC B) := mem_center_iff_isCentralSeries.mpr hf
  have hg_cent : g ∈ Subring.center (LaurentNC B) := mem_center_iff_isCentralSeries.mpr hg
  have hmat : (g • A) * R * (f • C) = (f * g) • (A * R * C) := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hf1 : A a y * R y x * (f * C x b) = f * (A a y * R y x * C x b) := by
      rw [← mul_assoc, Subring.mem_center_iff.mp hf_cent (A a y * R y x), mul_assoc]
    have hg1 : g * A a y * R y x * (f * C x b) = g * (A a y * R y x * (f * C x b)) := by
      simp only [mul_assoc]
    rw [hg1, hf1, ← mul_assoc, Subring.mem_center_iff.mp hf_cent g, mul_assoc]
  rw [hmat, singletContract_explicit, singletContract_explicit]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Algebra.smul_def, Algebra.smul_def]
  have hcomm : algebraMap K (LaurentNC B) (2 : K)⁻¹ * (f * g) =
      (f * g) * algebraMap K (LaurentNC B) (2 : K)⁻¹ := Algebra.commutes _ _
  calc algebraMap K (LaurentNC B) (2 : K)⁻¹ *
        (f * g * (A * R * C) (0, 1) (0, 1) - f * g * (A * R * C) (0, 1) (1, 0) -
         f * g * (A * R * C) (1, 0) (0, 1) + f * g * (A * R * C) (1, 0) (1, 0))
      = algebraMap K (LaurentNC B) (2 : K)⁻¹ *
        ((f * g) * ((A * R * C) (0, 1) (0, 1) - (A * R * C) (0, 1) (1, 0) -
         (A * R * C) (1, 0) (0, 1) + (A * R * C) (1, 0) (1, 0))) := by
        congr 1; rw [mul_add, mul_sub, mul_sub]
    _ = (algebraMap K (LaurentNC B) (2 : K)⁻¹ * (f * g)) *
        ((A * R * C) (0, 1) (0, 1) - (A * R * C) (0, 1) (1, 0) -
         (A * R * C) (1, 0) (0, 1) + (A * R * C) (1, 0) (1, 0)) := (mul_assoc _ _ _).symm
    _ = (f * g) * (algebraMap K (LaurentNC B) (2 : K)⁻¹ *
        ((A * R * C) (0, 1) (0, 1) - (A * R * C) (0, 1) (1, 0) -
         (A * R * C) (1, 0) (0, 1) + (A * R * C) (1, 0) (1, 0))) := by
        rw [hcomm, mul_assoc]

/-! ## 3. Direct Verification of Spin-1/2 `Δ^op`-Singlet Invariance -/

/-- Kronecker tensor product of two 2x2 scalar matrices on `Fin 2 × Fin 2`. -/
def kronMat {K : Type*} [Mul K] (A B : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => A i₁ j₁ * B i₂ j₂

/-- Spin-1/2 half-Cartan matrices `h_0 = diag(q^{1/2}, q^{-1/2})` and `h_1 = h_0⁻¹`. -/
def halfCartan0 {K : Type*} [Field K] (p : QOnsagerParams K) : Matrix (Fin 2) (Fin 2) K :=
  !![p.qhalf, 0; 0, p.qhalf⁻¹]

def halfCartan1 {K : Type*} [Field K] (p : QOnsagerParams K) : Matrix (Fin 2) (Fin 2) K :=
  !![p.qhalf⁻¹, 0; 0, p.qhalf]

/-- Opposite-coproduct Chevalley actions on `V_{1/2}(w_1) ⊗ V_{1/2}(w_2)` in the principal
gradation (LBG Eqs. (2.23), (3.26), (3.30), (3.32), (3.43)). -/
def deltaOpCartan0 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  kronMat (halfCartan0 p) (halfCartan0 p)

def deltaOpCartan1 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  kronMat (halfCartan1 p) (halfCartan1 p)

def deltaOpE0 {K : Type*} [Field K] (p : QOnsagerParams K) (w1 w2 : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  kronMat (halfCartan0 p) (w2⁻¹ • matE K) + kronMat (w1⁻¹ • matE K) (halfCartan1 p)

def deltaOpF0 {K : Type*} [Field K] (p : QOnsagerParams K) (w1 w2 : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  kronMat (halfCartan0 p) (w2 • matF K) + kronMat (w1 • matF K) (halfCartan1 p)

def deltaOpE1 {K : Type*} [Field K] (p : QOnsagerParams K) (w1 w2 : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  kronMat (halfCartan1 p) (w2⁻¹ • matF K) + kronMat (w1⁻¹ • matF K) (halfCartan0 p)

def deltaOpF1 {K : Type*} [Field K] (p : QOnsagerParams K) (w1 w2 : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  kronMat (halfCartan1 p) (w2 • matE K) + kronMat (w1 • matE K) (halfCartan0 p)

/-- At spectral ratio `w_1 / w_2 = q⁻¹` (matching `((u q)⁻¹, u⁻¹)`), the singlet line
`K s` is a trivial `LU_q(sl_2)`-submodule for the opposite coproduct `Δ^op`: both Cartan
operators fix `s` and all four Chevalley raising/lowering operators annihilate `s`. -/
theorem deltaOp_singlet_trivial {K : Type*} [Field K] (p : QOnsagerParams K)
    {w2 : K} (hw2 : w2 ≠ 0) :
    let w1 := p.q⁻¹ * w2
    deltaOpCartan0 p *ᵥ singletVec K = singletVec K ∧
    deltaOpCartan1 p *ᵥ singletVec K = singletVec K ∧
    deltaOpE0 p w1 w2 *ᵥ singletVec K = 0 ∧
    deltaOpF0 p w1 w2 *ᵥ singletVec K = 0 ∧
    deltaOpE1 p w1 w2 *ᵥ singletVec K = 0 ∧
    deltaOpF1 p w1 w2 *ᵥ singletVec K = 0 := by
  intro w1
  have hqh : p.qhalf ≠ 0 := p.qhalf_ne_zero
  have hq : p.q = p.qhalf ^ 2 := p.qhalf_sq.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨i₁, i₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [deltaOpCartan0, kronMat, halfCartan0, singletVec, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hqh]
  · ext ⟨i₁, i₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [deltaOpCartan1, kronMat, halfCartan1, singletVec, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hqh]
  · ext ⟨i₁, i₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [deltaOpE0, kronMat, halfCartan0, halfCartan1, matE, singletVec, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, w1, hq]
    field_simp [hqh, hw2]
    ring
  · ext ⟨i₁, i₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [deltaOpF0, kronMat, halfCartan0, halfCartan1, matF, singletVec, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, w1, hq]
    field_simp [hqh, hw2]
    ring
  · ext ⟨i₁, i₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [deltaOpE1, kronMat, halfCartan0, halfCartan1, matF, singletVec, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, w1, hq]
    field_simp [hqh, hw2]
    ring
  · ext ⟨i₁, i₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [deltaOpF1, kronMat, halfCartan0, halfCartan1, matE, singletVec, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, w1, hq]
    field_simp [hqh, hw2]
    ring

/-- At the reversed spectral ratio `w_1 / w_2 = q`, opposite-coproduct annihilation fails. -/
theorem deltaOp_singlet_reversed_fails {K : Type*} [Field K] (p : QOnsagerParams K)
    {w2 : K} (hw2 : w2 ≠ 0) :
    deltaOpE0 p (p.q * w2) w2 *ᵥ singletVec K ≠ 0 := by
  intro h
  have h00 := congrFun h (0, 0)
  simp only [deltaOpE0, kronMat, halfCartan0, halfCartan1, matE, singletVec, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, Pi.zero_apply] at h00
  have hqh : p.qhalf ≠ 0 := p.qhalf_ne_zero
  have hq : p.q = p.qhalf ^ 2 := p.qhalf_sq.symm
  have hval : p.qhalf * w2⁻¹ - w2⁻¹ * p.q⁻¹ * p.qhalf⁻¹ = 0 := by
    simpa [sub_eq_add_neg] using h00
  have hq2 : p.q ^ 2 = 1 := by
    have hmul : (p.qhalf * w2⁻¹ - w2⁻¹ * p.q⁻¹ * p.qhalf⁻¹) * (p.qhalf * w2 * p.q) = 0 := by
      rw [hval, zero_mul]
    have hsimp : (p.qhalf * w2⁻¹ - w2⁻¹ * p.q⁻¹ * p.qhalf⁻¹) * (p.qhalf * w2 * p.q) = p.q ^ 2 - 1 := by
      rw [hq]
      field_simp [hqh, hw2]
    exact sub_eq_zero.mp (hsimp ▸ hmul)
  exact p.q_sq_ne_one hq2

/-! ## 4. Six-Vertex R-Matrix, Quantum Determinant, and Leading Coefficient (Lemma 3.3) -/

/-- Fundamental six-vertex R-matrix `R(z)` evaluated at a scalar `z ∈ K^\times`. -/
def RmatScalar {K : Type*} [Field K] (p : QOnsagerParams K) (z : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun a b =>
    if a = (0, 0) ∧ b = (0, 0) then QOnsagerParams.cVal (p.q * z)
    else if a = (1, 1) ∧ b = (1, 1) then QOnsagerParams.cVal (p.q * z)
    else if a = (0, 1) ∧ b = (0, 1) then QOnsagerParams.cVal z
    else if a = (1, 0) ∧ b = (1, 0) then QOnsagerParams.cVal z
    else if a = (0, 1) ∧ b = (1, 0) then QOnsagerParams.cVal p.q
    else if a = (1, 0) ∧ b = (0, 1) then QOnsagerParams.cVal p.q
    else 0

/-- Key antisymmetrizer evaluation `R(q⁻¹) = -2 (q - q⁻¹) P^-`. -/
lemma RmatScalar_q_inv {K : Type*} [Field K] (p : QOnsagerParams K) :
    RmatScalar p p.q⁻¹ = (-2 * (p.q - p.q⁻¹)) • projMinus K := by
  have h2 : (2 : K) ≠ 0 := p.two_ne_zero
  have hq : p.q ≠ 0 := p.q_ne_zero
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [RmatScalar, projMinus, flipP, QOnsagerParams.cVal, hq] <;>
    (field_simp [h2, hq]; try ring)

/-- Six-vertex R-matrix `R(q u^2)` as a formal Laurent series matrix over `K`. -/
def RmatQU2 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (LaurentNC K) :=
  Matrix.of fun a b =>
    if a = (0, 0) ∧ b = (0, 0) then
      HahnSeries.single (-2 : ℤ) (p.q ^ 2) - HahnSeries.single (2 : ℤ) ((p.q⁻¹) ^ 2)
    else if a = (1, 1) ∧ b = (1, 1) then
      HahnSeries.single (-2 : ℤ) (p.q ^ 2) - HahnSeries.single (2 : ℤ) ((p.q⁻¹) ^ 2)
    else if a = (0, 1) ∧ b = (0, 1) then
      HahnSeries.single (-2 : ℤ) p.q - HahnSeries.single (2 : ℤ) p.q⁻¹
    else if a = (1, 0) ∧ b = (1, 0) then
      HahnSeries.single (-2 : ℤ) p.q - HahnSeries.single (2 : ℤ) p.q⁻¹
    else if a = (0, 1) ∧ b = (1, 0) then
      HahnSeries.C (p.q - p.q⁻¹)
    else if a = (1, 0) ∧ b = (0, 1) then
      HahnSeries.C (p.q - p.q⁻¹)
    else 0

/-- Lift a scalar Laurent series `LaurentNC K` into `LaurentNC B`. -/
def liftScalarLaurent {K B : Type*} [Field K] [Ring B] [Algebra K B] :
    LaurentNC K →+* LaurentNC B where
  toFun f := f.map (algebraMap K B).toZeroHom
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_add' x y := by ext n; simp
  map_mul' x y := HahnSeries.map_mul (algebraMap K B).toNonUnitalRingHom

@[simp]
lemma liftScalarLaurent_coeff {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (f : LaurentNC K) (n : ℤ) :
    (liftScalarLaurent (B := B) f).coeff n = algebraMap K B (f.coeff n) := rfl

/-- Six-vertex R-matrix `R(q u^2)` lifted to `M_4(LaurentNC B)`. -/
def liftRmatQU2 {K B : Type*} [Field K] [Ring B] [Algebra K B] (p : QOnsagerParams K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (LaurentNC B) :=
  (RmatQU2 p).map (liftScalarLaurent (B := B))

/-- Leading (`u^2`, index `-2`) matrix `R_{lead} = diag(q^2, q, q, q^2)` of `R(q u^2)`. -/
def Rlead {K : Type*} [Field K] (p : QOnsagerParams K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun a b =>
    if a = (0, 0) ∧ b = (0, 0) then p.q ^ 2
    else if a = (1, 1) ∧ b = (1, 1) then p.q ^ 2
    else if a = (0, 1) ∧ b = (0, 1) then p.q
    else if a = (1, 0) ∧ b = (1, 0) then p.q
    else 0

/-- Symmetry of the six-vertex R-matrix under the flip `P`: `P R(q u^2) P = R(q u^2)`. -/
lemma flipP_conj_liftRmatQU2 {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) :
    liftLaurentMat (B := B) (flipP K) * liftRmatQU2 (B := B) p * liftLaurentMat (B := B) (flipP K) =
      liftRmatQU2 (B := B) p := by
  have hlift_eq : liftLaurentMat (B := B) (flipP K) = liftMat (B := LaurentNC B) (flipP K) := by
    apply Matrix.ext; intro a b; rfl
  rw [hlift_eq]
  apply Matrix.ext
  intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [flipP_conj_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [liftRmatQU2, RmatQU2]

lemma liftRmatQU2_coeff_lt {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {n : ℤ} (hn : n < -2) :
    (matrixLaurentEquiv (liftRmatQU2 (B := B) p)).coeff n = 0 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h1 : n ≠ -2 := by omega
  have h2 : n ≠ 2 := by omega
  have h0 : n ≠ 0 := by omega
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [liftRmatQU2, RmatQU2, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h1,
      HahnSeries.coeff_single_of_ne h2, HahnSeries.coeff_single_of_ne h0]

lemma liftRmatQU2_coeff_neg2 {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) :
    (matrixLaurentEquiv (liftRmatQU2 (B := B) p)).coeff (-2) =
      liftMat (B := B) (Rlead p) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h2 : (-2 : ℤ) ≠ 2 := by omega
  have h0 : (-2 : ℤ) ≠ 0 := by omega
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [liftRmatQU2, RmatQU2, Rlead, liftMat_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_of_ne h2, HahnSeries.coeff_single_of_ne h0]

/-- Current quantum determinant `Γ(u) = tr_{12}(P^- K_{0,1}(u) R(q u^2) K_{0,2}(u q))`. -/
def quantumDet {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (K0 : Matrix (Fin 2) (Fin 2) (LaurentNC B)) :
    LaurentNC B :=
  Matrix.trace
    (liftLaurentMat (B := B) (projMinus K) * leg1 K0 * liftRmatQU2 (B := B) p *
      leg2 (matScaleArg p.q p.q_ne_zero K0))

/-- Abstract order-preserving reflection-flip contraction over any noncommutative `K`-algebra `S`. -/
lemma reflection_flip_abstract {K S : Type*} [Field K] [Ring S] [Algebra K S]
    (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0)
    (A R C A' R' C' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) S)
    (hrefl : (c • liftMat (B := S) (projMinus K)) * A * R * C =
      C * R * A * (c • liftMat (B := S) (projMinus K)))
    (hC : liftMat (B := S) (flipP K) * C * liftMat (B := S) (flipP K) = C')
    (hR : liftMat (B := S) (flipP K) * R * liftMat (B := S) (flipP K) = R')
    (hA : liftMat (B := S) (flipP K) * A * liftMat (B := S) (flipP K) = A') :
    Matrix.trace (liftMat (B := S) (projMinus K) * A * R * C) =
      singletContract (K := K) (C' * R' * A') := by
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) S := liftMat (B := S) (flipP K)
  have hPsq : P * P = 1 := by
    show liftMat (B := S) (flipP K) * liftMat (B := S) (flipP K) = 1
    rw [← liftMat_mul, flipP_sq, liftMat_one]
  have hP_refl : liftMat (B := S) (projMinus K) * (A * R * C) =
      (C * R * A) * liftMat (B := S) (projMinus K) := by
    have h1 : c • (liftMat (B := S) (projMinus K) * (A * R * C)) =
        c • ((C * R * A) * liftMat (B := S) (projMinus K)) := by
      calc c • (liftMat (B := S) (projMinus K) * (A * R * C))
          = (c • liftMat (B := S) (projMinus K)) * A * R * C := by
            simp only [smul_mul_assoc, mul_assoc]
        _ = C * R * A * (c • liftMat (B := S) (projMinus K)) := hrefl
        _ = c • ((C * R * A) * liftMat (B := S) (projMinus K)) := by
            simp only [mul_smul_comm]
    have h2' := congrArg (c⁻¹ • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul] at h2'
    exact h2'
  have htr : Matrix.trace (liftMat (B := S) (projMinus K) * A * R * C) =
      singletContract (K := K) (C * R * A) := by
    calc Matrix.trace (liftMat (B := S) (projMinus K) * A * R * C)
        = Matrix.trace (liftMat (B := S) (projMinus K) * (A * R * C)) := by
          simp only [mul_assoc]
      _ = singletContract (K := K) (A * R * C) := trace_projMinus_mul_eq_singletContract _
      _ = singletContract (K := K) (liftMat (B := S) (projMinus K) * (A * R * C)) :=
          (singletContract_projMinus_left h2 _).symm
      _ = singletContract (K := K) ((C * R * A) * liftMat (B := S) (projMinus K)) := by
          rw [hP_refl]
      _ = singletContract (K := K) (C * R * A) := singletContract_projMinus_right h2 _
  rw [htr, ← singletContract_flipP_conj (C * R * A)]
  congr 1
  change P * (C * R * A) * P = C' * R' * A'
  calc P * (C * R * A) * P
      = P * C * 1 * R * 1 * A * P := by simp only [mul_one, mul_assoc]
    _ = P * C * (P * P) * R * (P * P) * A * P := by rw [hPsq]
    _ = (P * C * P) * (P * R * P) * (P * A * P) := by simp only [mul_assoc]
    _ = C' * R' * A' := by rw [hC, hR, hA]

/-- **Lemma 3.3(a) (Noncommutative Reflection Flip)**: from the reflection equation for `K_0`
at `(u, u q)`, the quantum determinant `Γ(u)` equals the opposite-order singlet contraction
`s^* K_{0,1}(u q) R(q u^2) K_{0,2}(u) s`, without commuting any entries of `B`. -/
theorem quantumDet_eq_opposite_singlet {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {K0 : Matrix (Fin 2) (Fin 2) (LaurentNC B)}
    (hrefl :
      liftLaurentMat (B := B) (RmatScalar p p.q⁻¹) * leg1 K0 * liftRmatQU2 (B := B) p *
        leg2 (matScaleArg p.q p.q_ne_zero K0) =
      leg2 (matScaleArg p.q p.q_ne_zero K0) * liftRmatQU2 (B := B) p * leg1 K0 *
        liftLaurentMat (B := B) (RmatScalar p p.q⁻¹)) :
    quantumDet p K0 =
      singletContract (K := K)
        (leg1 (matScaleArg p.q p.q_ne_zero K0) * liftRmatQU2 (B := B) p * leg2 K0) := by
  have hc : (-2 * (p.q - p.q⁻¹) : K) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr p.two_ne_zero) p.q_sub_inv_ne_zero
  have hliftR : liftLaurentMat (B := B) (RmatScalar p p.q⁻¹) =
      (-2 * (p.q - p.q⁻¹)) • liftMat (B := LaurentNC B) (projMinus K) := by
    rw [RmatScalar_q_inv p]
    apply Matrix.ext
    intro a b
    rw [liftLaurentMat_apply, Matrix.smul_apply, Matrix.smul_apply, liftMat_apply,
      smul_eq_mul, map_mul, map_mul, Algebra.smul_def, HahnSeries.algebraMap_apply]
    rfl
  rw [hliftR] at hrefl
  exact reflection_flip_abstract p.two_ne_zero hc
    (leg1 K0) (liftRmatQU2 (B := B) p) (leg2 (matScaleArg p.q p.q_ne_zero K0))
    (leg2 K0) (liftRmatQU2 (B := B) p) (leg1 (matScaleArg p.q p.q_ne_zero K0))
    hrefl
    (flipP_conj_leg2 (matScaleArg p.q p.q_ne_zero K0))
    (flipP_conj_liftRmatQU2 p)
    (flipP_conj_leg1 K0)

/-- Direct scalar contraction of the leading `u^2` product `(K_{0,const} ⊗ I_2) R_{lead} (I_2 ⊗ K_{0,const})`
against `P^-`: equals `-q^2 ρ / (q - q⁻¹)^2`. -/
lemma leading_quantumDet_scalar {K : Type*} [Field K] (p : QOnsagerParams K) :
    singletContract (K := K) (leg1 (K0Const p) * Rlead p * leg2 (K0Const p)) =
      -(p.q ^ 2 * p.rho) / (p.q - p.q⁻¹) ^ 2 := by
  rw [singletContract_explicit]
  have h0101 : (leg1 (K0Const p) * Rlead p * leg2 (K0Const p)) (0, 1) (0, 1) = 0 := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1, leg2, Rlead, K0Const]
  have h0110 : (leg1 (K0Const p) * Rlead p * leg2 (K0Const p)) (0, 1) (1, 0) =
      p.alpha * p.kp * p.q ^ 2 * (p.alpha * p.km) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1, leg2, Rlead, K0Const]
  have h1001 : (leg1 (K0Const p) * Rlead p * leg2 (K0Const p)) (1, 0) (0, 1) =
      p.alpha * p.km * p.q ^ 2 * (p.alpha * p.kp) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1, leg2, Rlead, K0Const]
  have h1010 : (leg1 (K0Const p) * Rlead p * leg2 (K0Const p)) (1, 0) (1, 0) = 0 := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1, leg2, Rlead, K0Const]
  rw [h0101, h0110, h1001, h1010]
  simp only [smul_eq_mul, QOnsagerParams.alpha, QOnsagerParams.rho]
  have h2 : (2 : K) ≠ 0 := p.two_ne_zero
  have hsub : p.q - p.q⁻¹ ≠ 0 := p.q_sub_inv_ne_zero
  field_simp [h2, hsub]
  ring

/-- The quantum determinant `Γ(u)` has zero coefficients below `u^2` (index `< -2`) and exact
leading `u^2` coefficient `-q^2 ρ / (q - q⁻¹)^2`. -/
theorem quantumDet_coeff_lt_and_neg2 {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {K0 : Matrix (Fin 2) (Fin 2) (LaurentNC B)}
    (hK0ps : matIsPowerSeries K0)
    (hK0c : (matrixLaurentEquiv K0).coeff 0 = liftMat (B := B) (K0Const p)) :
    (∀ n < -2, (quantumDet p K0).coeff n = 0) ∧
    (quantumDet p K0).coeff (-2) = algebraMap K B (-(p.q ^ 2 * p.rho) / (p.q - p.q⁻¹) ^ 2) := by
  let A := leg1 K0
  let R := liftRmatQU2 (B := B) p
  let C := leg2 (matScaleArg p.q p.q_ne_zero K0)
  have hAps : IsPowerSeries (matrixLaurentEquiv A) := by
    intro n hn
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h : i₂ = j₂
    · simp [A, leg1, h, hK0ps i₁ j₁ n hn]
    · simp [A, leg1, h]
  have hCps : IsPowerSeries (matrixLaurentEquiv C) := by
    intro n hn
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h : i₁ = j₁
    · simp [C, leg2, h, hK0ps i₂ j₂ n hn]
    · simp [C, leg2, h]
  have hRlt : ∀ n < -2, (matrixLaurentEquiv R).coeff n = 0 :=
    fun _ hn => liftRmatQU2_coeff_lt p hn
  have hAR_lt : ∀ n < -2, (matrixLaurentEquiv (A * R)).coeff n = 0 := by
    intro n hn
    rw [map_mul, HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    have ha : 0 ≤ a := by
      by_contra hlt
      exact hab.1 (hAps a (not_le.mp hlt))
    have hb : -2 ≤ b := by
      by_contra hlt
      exact hab.2.1 (hRlt b (not_le.mp hlt))
    omega
  have hARC_lt : ∀ n < -2, (matrixLaurentEquiv (A * R * C)).coeff n = 0 := by
    intro n hn
    rw [map_mul, HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    have ha : -2 ≤ a := by
      by_contra hlt
      exact hab.1 (hAR_lt a (not_le.mp hlt))
    have hb : 0 ≤ b := by
      by_contra hlt
      exact hab.2.1 (hCps b (not_le.mp hlt))
    omega
  have hAR_neg2 : (matrixLaurentEquiv (A * R)).coeff (-2) =
      (matrixLaurentEquiv A).coeff 0 * (matrixLaurentEquiv R).coeff (-2) := by
    rw [map_mul, HahnSeries.coeff_mul]
    by_cases h0 : (matrixLaurentEquiv A).coeff 0 = 0 ∨ (matrixLaurentEquiv R).coeff (-2) = 0
    · rcases h0 with hA0 | hR0
      · rw [hA0, zero_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        have ha : 0 ≤ a := by by_contra hlt; exact hab.1 (hAps a (not_le.mp hlt))
        have hb : -2 ≤ b := by by_contra hlt; exact hab.2.1 (hRlt b (not_le.mp hlt))
        have ha0 : a = 0 := by omega
        subst ha0; exact False.elim (hab.1 hA0)
      · rw [hR0, mul_zero]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        have ha : 0 ≤ a := by by_contra hlt; exact hab.1 (hAps a (not_le.mp hlt))
        have hb : -2 ≤ b := by by_contra hlt; exact hab.2.1 (hRlt b (not_le.mp hlt))
        have hb2 : b = -2 := by omega
        subst hb2; exact False.elim (hab.2.1 hR0)
    · push Not at h0
      rw [Finset.sum_eq_single ((0 : ℤ), (-2 : ℤ))]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        have ha : 0 ≤ a := by by_contra hlt; exact hab.1 (hAps a (not_le.mp hlt))
        have hb : -2 ≤ b := by by_contra hlt; exact hab.2.1 (hRlt b (not_le.mp hlt))
        exact False.elim (hne (Prod.ext (by omega) (by omega)))
      · intro hnot
        exact False.elim (hnot (Finset.mem_antidiagonal.mpr ⟨h0.1, h0.2, by omega⟩))
  have hARC_neg2 : (matrixLaurentEquiv (A * R * C)).coeff (-2) =
      (matrixLaurentEquiv A).coeff 0 * (matrixLaurentEquiv R).coeff (-2) *
        (matrixLaurentEquiv C).coeff 0 := by
    rw [← hAR_neg2, map_mul, HahnSeries.coeff_mul]
    by_cases h0 : (matrixLaurentEquiv (A * R)).coeff (-2) = 0 ∨ (matrixLaurentEquiv C).coeff 0 = 0
    · rcases h0 with hAR0 | hC0
      · rw [hAR0, zero_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        have ha : -2 ≤ a := by by_contra hlt; exact hab.1 (hAR_lt a (not_le.mp hlt))
        have hb : 0 ≤ b := by by_contra hlt; exact hab.2.1 (hCps b (not_le.mp hlt))
        have ha2 : a = -2 := by omega
        subst ha2; exact False.elim (hab.1 hAR0)
      · rw [hC0, mul_zero]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        have ha : -2 ≤ a := by by_contra hlt; exact hab.1 (hAR_lt a (not_le.mp hlt))
        have hb : 0 ≤ b := by by_contra hlt; exact hab.2.1 (hCps b (not_le.mp hlt))
        have hb0 : b = 0 := by omega
        subst hb0; exact False.elim (hab.2.1 hC0)
    · push Not at h0
      rw [Finset.sum_eq_single ((-2 : ℤ), (0 : ℤ))]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        have ha : -2 ≤ a := by by_contra hlt; exact hab.1 (hAR_lt a (not_le.mp hlt))
        have hb : 0 ≤ b := by by_contra hlt; exact hab.2.1 (hCps b (not_le.mp hlt))
        exact False.elim (hne (Prod.ext (by omega) (by omega)))
      · intro hnot
        exact False.elim (hnot (Finset.mem_antidiagonal.mpr ⟨h0.1, h0.2, by omega⟩))
  have hGamma_eq : quantumDet p K0 = singletContract (K := K) (A * R * C) := by
    have hlift_eq : liftLaurentMat (B := B) (projMinus K) = liftMat (B := LaurentNC B) (projMinus K) := by
      apply Matrix.ext; intro a b; rfl
    calc quantumDet p K0
        = Matrix.trace (liftMat (B := LaurentNC B) (projMinus K) * (A * R * C)) := by
          simp [quantumDet, A, R, C, hlift_eq, Matrix.mul_assoc]
      _ = singletContract (K := K) (A * R * C) := trace_projMinus_mul_eq_singletContract _
  have hcoeff_singlet : ∀ n : ℤ,
      (quantumDet p K0).coeff n =
        singletContract (K := K) ((matrixLaurentEquiv (A * R * C)).coeff n) := by
    intro n
    rw [hGamma_eq, singletContract_explicit, singletContract_explicit]
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_sub,
      matrixLaurentEquiv_coeff]
  constructor
  · intro n hn
    rw [hcoeff_singlet n, hARC_lt n hn, singletContract_explicit]
    simp
  · rw [hcoeff_singlet (-2), hARC_neg2]
    have hA0 : (matrixLaurentEquiv A).coeff 0 = liftMat (B := B) (leg1 (K0Const p)) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h : i₂ = j₂
      · have h0 := congrFun (congrFun hK0c i₁) j₁
        simpa [A, leg1, h, liftMat_apply] using h0
      · simp [A, leg1, h, liftMat_apply]
    have hC0 : (matrixLaurentEquiv C).coeff 0 = liftMat (B := B) (leg2 (K0Const p)) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h : i₁ = j₁
      · have h0 := congrFun (congrFun hK0c i₂) j₂
        simpa [C, leg2, h, liftMat_apply] using h0
      · simp [C, leg2, h, liftMat_apply]
    rw [hA0, hC0, liftRmatQU2_coeff_neg2 p, ← liftMat_mul, ← liftMat_mul]
    rw [singletContract_explicit, ← leading_quantumDet_scalar p, singletContract_explicit]
    simp only [liftMat_apply, map_add, map_sub, Algebra.smul_def, map_mul]
    rfl

/-! ## 5. Explicit Scalar Universal R-Matrix Factor `μ_{1/2}(q u^2)` and `F_0` -/

/-- Recursive formal exponential series `exp(∑_{k ≥ 1} L_k x^k)` over a field of char 0:
`e_0 = 1`, `e_{n+1} = (n+1)⁻¹ ∑_{k=0}^n (k+1) L_{k+1} e_{n-k}`. -/
def expSeriesSeq {K : Type*} [Field K] (L : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    ((n + 1 : ℕ) : K)⁻¹ *
      ∑ k ∈ (Finset.range (n + 1)).attach,
        ((k.1 + 1 : ℕ) : K) * L (k.1 + 1) * expSeriesSeq L (n - k.1)
termination_by n => n
decreasing_by
  have := Finset.mem_range.mp k.2
  omega

lemma expSeriesSeq_zero {K : Type*} [Field K] (L : ℕ → K) :
    expSeriesSeq L 0 = 1 := by
  rw [expSeriesSeq]

lemma expSeriesSeq_succ {K : Type*} [Field K] (L : ℕ → K) (n : ℕ) :
    expSeriesSeq L (n + 1) =
      ((n + 1 : ℕ) : K)⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : K) * L (k + 1) * expSeriesSeq L (n - k) := by
  rw [expSeriesSeq]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun k => ((k + 1 : ℕ) : K) * L (k + 1) * expSeriesSeq L (n - k))

/-- Log-series coefficients `((q^{2k} + q^{-2k}) / (1 + q^{2k})) * (q^{-2k} / k)` of
`μ_{1/2}(q u^2)` from Eq. (1.4) of the manuscript. -/
def muHalfLogSeq {K : Type*} [Field K] (p : QOnsagerParams K) : ℕ → K
  | 0 => 0
  | k + 1 =>
    ((p.q ^ (2 * (k + 1)) + (p.q⁻¹) ^ (2 * (k + 1))) / (1 + p.q ^ (2 * (k + 1)))) *
      ((p.q⁻¹) ^ (2 * (k + 1)) / ((k + 1 : ℕ) : K))

/-- Explicit scalar universal R-matrix factor `μ_{1/2}(q u^2) ∈ u^{-2} K[[u^{-4}]]`
from Eq. (1.4) of the manuscript. -/
def muHalfQU2 {K : Type*} [Field K] (p : QOnsagerParams K) : LaurentNC K :=
  HahnSeries.single (2 : ℤ) (p.qhalf ^ (-3 : ℤ)) *
    ofNatSeq (fun n => if n % 4 = 0 then expSeriesSeq (muHalfLogSeq p) (n / 4) else 0)

lemma muHalfQU2_coeff_lt {K : Type*} [Field K] (p : QOnsagerParams K) {n : ℤ} (hn : n < 2) :
    (muHalfQU2 p).coeff n = 0 := by
  have heq : n = (n - 2) + 2 := by omega
  rw [heq, muHalfQU2, HahnSeries.coeff_single_mul_add]
  rw [coeff_ofNatSeq_neg _ (by omega), mul_zero]

lemma muHalfQU2_coeff_two {K : Type*} [Field K] (p : QOnsagerParams K) :
    (muHalfQU2 p).coeff 2 = p.qhalf ^ (-3 : ℤ) := by
  have heq : (2 : ℤ) = 0 + 2 := by omega
  nth_rw 1 [heq]
  rw [muHalfQU2, HahnSeries.coeff_single_mul_add]
  have h0 : (ofNatSeq (fun n => if n % 4 = 0 then expSeriesSeq (muHalfLogSeq p) (n / 4) else 0)).coeff
      ((0 : ℕ) : ℤ) = expSeriesSeq (muHalfLogSeq p) 0 := by
    rw [coeff_ofNatSeq_ofNat]
    simp
  rw [Nat.cast_zero] at h0
  rw [h0, expSeriesSeq_zero, mul_one]

lemma muHalfQU2_isEven {K : Type*} [Field K] (p : QOnsagerParams K) :
    IsEvenSeries (muHalfQU2 p) := by
  intro n hn
  have heq : n = (n - 2) + 2 := by omega
  rw [heq, muHalfQU2, HahnSeries.coeff_single_mul_add]
  by_cases hneg : n - 2 < 0
  · rw [coeff_ofNatSeq_neg _ hneg, mul_zero]
  · lift (n - 2) to ℕ using (not_lt.mp hneg) with m hm
    rw [coeff_ofNatSeq_ofNat]
    have hmod : m % 4 ≠ 0 := by
      rcases hn with ⟨k, hk⟩
      omega
    simp [hmod]

/-- **Lemma 3.3(b)**: for any even scalar series `μ ∈ u^{-2} K[[u^{-2}]]` with leading
`u^{-2}`-coefficient `q^{-3/2}` (in particular `muHalfQU2 p`), if `Γ(u)` is central and even
and `K_0(u) ∈ M_2(B[[u⁻¹]])` has constant term `K_{0,const}`, then `F(u) = μ(u) Γ(u)` lies
in `Z(B)[[u⁻²]]` and has constant term `F_0 = -ρ q^{1/2} / (q - q⁻¹)^2`. -/
theorem F_isEvenPowerSeries_and_coeff_zero {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {K0 : Matrix (Fin 2) (Fin 2) (LaurentNC B)}
    (hK0ps : matIsPowerSeries K0)
    (hK0c : (matrixLaurentEquiv K0).coeff 0 = liftMat (B := B) (K0Const p))
    (hΓ_even : IsEvenSeries (quantumDet p K0))
    {μ : LaurentNC K}
    (hμ_lt : ∀ n < 2, μ.coeff n = 0)
    (hμ_two : μ.coeff 2 = p.qhalf ^ (-3 : ℤ))
    (hμ_even : IsEvenSeries μ) :
    let F : LaurentNC B := liftScalarLaurent (B := B) μ * quantumDet p K0
    IsEvenPowerSeries F ∧ F.coeff 0 = algebraMap K B p.F0 := by
  intro F
  obtain ⟨hΓ_lt, hΓ_neg2⟩ := quantumDet_coeff_lt_and_neg2 p hK0ps hK0c
  have hμB_lt : ∀ n < 2, (liftScalarLaurent (B := B) μ).coeff n = 0 := by
    intro n hn
    simp [hμ_lt n hn]
  have hμB_even : IsEvenSeries (liftScalarLaurent (B := B) μ) := by
    intro n hn
    simp [hμ_even n hn]
  have hF_ps : IsPowerSeries F := by
    intro n hn
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    have ha : 2 ≤ a := by by_contra hlt; exact hab.1 (hμB_lt a (not_le.mp hlt))
    have hb : -2 ≤ b := by by_contra hlt; exact hab.2.1 (hΓ_lt b (not_le.mp hlt))
    omega
  have hF_even : IsEvenSeries F := isEvenSeries_mul hμB_even hΓ_even
  have hF_zero : F.coeff 0 = algebraMap K B p.F0 := by
    have hcoeff0 : F.coeff 0 =
        (liftScalarLaurent (B := B) μ).coeff 2 * (quantumDet p K0).coeff (-2) := by
      rw [HahnSeries.coeff_mul]
      by_cases h0 : (liftScalarLaurent (B := B) μ).coeff 2 = 0 ∨ (quantumDet p K0).coeff (-2) = 0
      · rcases h0 with h1 | h2
        · rw [h1, zero_mul]
          apply Finset.sum_eq_zero
          rintro ⟨a, b⟩ hab
          rw [Finset.mem_antidiagonal] at hab
          have ha : 2 ≤ a := by by_contra hlt; exact hab.1 (hμB_lt a (not_le.mp hlt))
          have hb : -2 ≤ b := by by_contra hlt; exact hab.2.1 (hΓ_lt b (not_le.mp hlt))
          have ha2 : a = 2 := by omega
          subst ha2; exact False.elim (hab.1 h1)
        · rw [h2, mul_zero]
          apply Finset.sum_eq_zero
          rintro ⟨a, b⟩ hab
          rw [Finset.mem_antidiagonal] at hab
          have ha : 2 ≤ a := by by_contra hlt; exact hab.1 (hμB_lt a (not_le.mp hlt))
          have hb : -2 ≤ b := by by_contra hlt; exact hab.2.1 (hΓ_lt b (not_le.mp hlt))
          have hb2 : b = -2 := by omega
          subst hb2; exact False.elim (hab.2.1 h2)
      · push Not at h0
        rw [Finset.sum_eq_single ((2 : ℤ), (-2 : ℤ))]
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          have ha : 2 ≤ a := by by_contra hlt; exact hab.1 (hμB_lt a (not_le.mp hlt))
          have hb : -2 ≤ b := by by_contra hlt; exact hab.2.1 (hΓ_lt b (not_le.mp hlt))
          exact False.elim (hne (Prod.ext (by omega) (by omega)))
        · intro hnot
          exact False.elim (hnot (Finset.mem_antidiagonal.mpr ⟨h0.1, h0.2, by omega⟩))
    rw [hcoeff0, liftScalarLaurent_coeff, hμ_two, hΓ_neg2, ← map_mul]
    congr 1
    unfold QOnsagerParams.F0
    have hqh : p.qhalf ≠ 0 := p.qhalf_ne_zero
    have hq : p.q = p.qhalf ^ 2 := p.qhalf_sq.symm
    have hsub : p.q - p.q⁻¹ ≠ 0 := p.q_sub_inv_ne_zero
    have hpow : p.qhalf ^ (-3 : ℤ) = (p.qhalf ^ 3)⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [hpow, hq]
    field_simp [hqh, hsub]
  exact ⟨⟨hF_ps, hF_even⟩, hF_zero⟩

/-! ## 6. Normalization Functional Equation: Existence, Parity, and Exact ± Uniqueness (Lemma 3.4) -/

/-- Exact coefficient expansion at degree `n + 1` of the product `F(u) f(u) f(u q)` for
formal power series `F, f ∈ Z[[u⁻¹]]` with scalar constant terms `F_0, c_0 ∈ K`. -/
lemma coeff_norm_prod_succ {K Z : Type*} [Field K] [CommRing Z] [Algebra K Z]
    (p : QOnsagerParams K) {F f : LaurentNC Z}
    (hFps : IsPowerSeries F) (hfps : IsPowerSeries f)
    {F0 c0 : K} (hF0 : F.coeff 0 = algebraMap K Z F0) (hf0 : f.coeff 0 = algebraMap K Z c0)
    (n : ℕ) :
    (F * (f * scaleArg p.q p.q_ne_zero f)).coeff ((n + 1 : ℕ) : ℤ) =
      (F0 * c0 * (1 + p.q ^ (-((n + 1 : ℕ) : ℤ)))) • f.coeff ((n + 1 : ℕ) : ℤ)
      + F0 • (∑ a ∈ Finset.range n,
          (p.q ^ (-((n - a : ℕ) : ℤ))) •
            (f.coeff ((a + 1 : ℕ) : ℤ) * f.coeff ((n - a : ℕ) : ℤ)))
      + ∑ k ∈ Finset.range (n + 1),
          F.coeff ((k + 1 : ℕ) : ℤ) *
            ∑ a ∈ Finset.range (n - k + 1),
              (p.q ^ (-((n - k - a : ℕ) : ℤ))) •
                (f.coeff (a : ℤ) * f.coeff ((n - k - a : ℕ) : ℤ)) := by
  let fq := scaleArg p.q p.q_ne_zero f
  have hfq_ps : IsPowerSeries fq := isPowerSeries_scaleArg p.q p.q_ne_zero hfps
  have hffq_ps : IsPowerSeries (f * fq) := isPowerSeries_mul hfps hfq_ps
  rw [coeff_mul_of_isPowerSeries hFps hffq_ps (n + 1)]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  have htail :
      ∑ k ∈ Finset.range (n + 1), F.coeff ((k + 1 : ℕ) : ℤ) * (f * fq).coeff ((n - k : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (n + 1), F.coeff ((k + 1 : ℕ) : ℤ) *
        ∑ a ∈ Finset.range (n - k + 1),
          (p.q ^ (-((n - k - a : ℕ) : ℤ))) •
            (f.coeff (a : ℤ) * f.coeff ((n - k - a : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [coeff_mul_of_isPowerSeries hfps hfq_ps (n - k)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [fq]
  have hhead : (f * fq).coeff ((n + 1 : ℕ) : ℤ) =
      (c0 * (1 + p.q ^ (-((n + 1 : ℕ) : ℤ)))) • f.coeff ((n + 1 : ℕ) : ℤ) +
      ∑ a ∈ Finset.range n,
        (p.q ^ (-((n - a : ℕ) : ℤ))) •
          (f.coeff ((a + 1 : ℕ) : ℤ) * f.coeff ((n - a : ℕ) : ℤ)) := by
    rw [coeff_mul_of_isPowerSeries hfps hfq_ps (n + 1)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub, fq,
      scaleArg_coeff, neg_zero, zpow_zero, one_smul]
    rw [hf0]
    have h1 : algebraMap K Z c0 * (p.q ^ (-((n + 1 : ℕ) : ℤ)) • f.coeff ((n + 1 : ℕ) : ℤ)) =
        (c0 * p.q ^ (-((n + 1 : ℕ) : ℤ))) • f.coeff ((n + 1 : ℕ) : ℤ) := by
      rw [mul_smul, ← Algebra.smul_def]
    have h2 : f.coeff ((n + 1 : ℕ) : ℤ) * algebraMap K Z c0 = c0 • f.coeff ((n + 1 : ℕ) : ℤ) := by
      rw [mul_comm, ← Algebra.smul_def]
    rw [h1, h2]
    have hmid :
        ∑ x ∈ Finset.range n,
          f.coeff ((x + 1 : ℕ) : ℤ) * (p.q ^ (-((n - x : ℕ) : ℤ)) • f.coeff ((n - x : ℕ) : ℤ)) =
        ∑ a ∈ Finset.range n,
          (p.q ^ (-((n - a : ℕ) : ℤ))) • (f.coeff ((a + 1 : ℕ) : ℤ) * f.coeff ((n - a : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_smul_comm]
    rw [hmid]
    rw [mul_add, mul_one, add_smul]
    abel
  rw [htail, hF0, hhead, ← Algebra.smul_def, smul_add, smul_smul, mul_assoc]
  abel

/-- Explicit recursive solution sequence for `F(u) f(u) f(u q) = 1` given constant term `c_0 ∈ K`
satisfying `F_0 c_0^2 = 1`. -/
def normSolSeq {K Z : Type*} [Field K] [CommRing Z] [Algebra K Z]
    (p : QOnsagerParams K) (F : LaurentNC Z) (F0 c0 : K) : ℕ → Z
  | 0 => algebraMap K Z c0
  | n + 1 =>
    -((F0 * c0 * (1 + p.q ^ (-((n + 1 : ℕ) : ℤ))))⁻¹ •
      (F0 • (∑ a ∈ (Finset.range n).attach,
          (p.q ^ (-((n - a.1 : ℕ) : ℤ))) •
            (normSolSeq p F F0 c0 (a.1 + 1) * normSolSeq p F F0 c0 (n - a.1)))
       + ∑ k ∈ (Finset.range (n + 1)).attach,
          F.coeff ((k.1 + 1 : ℕ) : ℤ) *
            ∑ a ∈ (Finset.range (n - k.1 + 1)).attach,
              (p.q ^ (-((n - k.1 - a.1 : ℕ) : ℤ))) •
                (normSolSeq p F F0 c0 a.1 * normSolSeq p F F0 c0 (n - k.1 - a.1))))
termination_by n => n
decreasing_by
  all_goals
    have := Finset.mem_range.mp a.2
    omega

lemma normSolSeq_zero {K Z : Type*} [Field K] [CommRing Z] [Algebra K Z]
    (p : QOnsagerParams K) (F : LaurentNC Z) (F0 c0 : K) :
    normSolSeq p F F0 c0 0 = algebraMap K Z c0 := by
  rw [normSolSeq]

lemma normSolSeq_succ {K Z : Type*} [Field K] [CommRing Z] [Algebra K Z]
    (p : QOnsagerParams K) (F : LaurentNC Z) (F0 c0 : K) (n : ℕ) :
    normSolSeq p F F0 c0 (n + 1) =
      -((F0 * c0 * (1 + p.q ^ (-((n + 1 : ℕ) : ℤ))))⁻¹ •
        (F0 • (∑ a ∈ Finset.range n,
            (p.q ^ (-((n - a : ℕ) : ℤ))) •
              (normSolSeq p F F0 c0 (a + 1) * normSolSeq p F F0 c0 (n - a)))
         + ∑ k ∈ Finset.range (n + 1),
            F.coeff ((k + 1 : ℕ) : ℤ) *
              ∑ a ∈ Finset.range (n - k + 1),
                (p.q ^ (-((n - k - a : ℕ) : ℤ))) •
                  (normSolSeq p F F0 c0 a * normSolSeq p F F0 c0 (n - k - a)))) := by
  rw [normSolSeq]
  congr 2
  congr 1
  · congr 1
    exact Finset.sum_attach (Finset.range n)
      (fun a => (p.q ^ (-((n - a : ℕ) : ℤ))) •
        (normSolSeq p F F0 c0 (a + 1) * normSolSeq p F F0 c0 (n - a)))
  · rw [Finset.sum_attach (Finset.range (n + 1))
      (fun k => F.coeff ((k + 1 : ℕ) : ℤ) *
        ∑ a ∈ (Finset.range (n - k + 1)).attach,
          (p.q ^ (-((n - k - a.1 : ℕ) : ℤ))) •
            (normSolSeq p F F0 c0 a.1 * normSolSeq p F F0 c0 (n - k - a.1)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Finset.sum_attach (Finset.range (n - k + 1))
      (fun a => (p.q ^ (-((n - k - a : ℕ) : ℤ))) •
        (normSolSeq p F F0 c0 a * normSolSeq p F F0 c0 (n - k - a)))

/-- The recursive power series `ofNatSeq (normSolSeq p F F0 c0)` satisfies
`F(u) f(u) f(u q) = 1` whenever `F_0 c_0^2 = 1`. -/
theorem normSolSeq_solves {K Z : Type*} [Field K] [CommRing Z] [Algebra K Z]
    (p : QOnsagerParams K) {F : LaurentNC Z}
    (hFps : IsPowerSeries F) {F0 c0 : K} (hF0 : F.coeff 0 = algebraMap K Z F0)
    (hF0_ne : F0 ≠ 0) (hc0_sq : F0 * c0 ^ 2 = 1) :
    let ν := ofNatSeq (normSolSeq p F F0 c0)
    IsPowerSeries ν ∧ ν.coeff 0 = algebraMap K Z c0 ∧
      F * ν * scaleArg p.q p.q_ne_zero ν = 1 := by
  intro ν
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hc0_sq
    exact zero_ne_one hc0_sq
  have hνps : IsPowerSeries ν := isPowerSeries_ofNatSeq _
  have hν0 : ν.coeff 0 = algebraMap K Z c0 := by
    have h := coeff_ofNatSeq_ofNat (normSolSeq p F F0 c0) 0
    rw [Nat.cast_zero, normSolSeq_zero] at h
    exact h
  refine ⟨hνps, hν0, ?_⟩
  rw [mul_assoc]
  ext m
  by_cases hm : m < 0
  · rw [isPowerSeries_mul hFps (isPowerSeries_mul hνps (isPowerSeries_scaleArg p.q p.q_ne_zero hνps)) m hm,
      isPowerSeries_one m hm]
  · lift m to ℕ using (not_lt.mp hm)
    cases m with
    | zero =>
      simp only [Nat.cast_zero, HahnSeries.coeff_one, ↓reduceIte]
      rw [coeff_mul_zero_of_isPowerSeries hFps (isPowerSeries_mul hνps (isPowerSeries_scaleArg p.q p.q_ne_zero hνps)),
        coeff_mul_zero_of_isPowerSeries hνps (isPowerSeries_scaleArg p.q p.q_ne_zero hνps),
        scaleArg_coeff, neg_zero, zpow_zero, one_smul, hF0, hν0, ← map_mul, ← map_mul,
        ← sq, hc0_sq, map_one]
    | succ n =>
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [HahnSeries.coeff_one, if_neg hne]
      rw [coeff_norm_prod_succ p hFps hνps hF0 hν0 n]
      simp only [ν, coeff_ofNatSeq_ofNat]
      rw [normSolSeq_succ]
      have hdenom : F0 * c0 * (1 + p.q ^ (-((n + 1 : ℕ) : ℤ))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hF0_ne hc0_ne) (p.one_add_zpow_ne_zero _)
      rw [smul_neg, smul_smul, mul_inv_cancel₀ hdenom, one_smul]
      abel

/-- **Lemma 3.4 (Valuation, Parity, Existence, Invertibility, and Exact ± Uniqueness)**:
Let `Z` be isomorphic to a polynomial algebra `MvPolynomial σ K`, and let `F ∈ Z[[u⁻²]]`
have nonzero scalar constant term `F_0 ∈ K^\times` with square root `r_0^2 = F_0⁻¹`.
Then the normalization equation `F(u) f(u) f(u q) = 1` has **exact** two solutions
`±ν(u)` in all of `Z((u⁻¹))`, and both lie in `Z[[u⁻²]]^\times`. -/
theorem norm_eq_exact_two_solutions {K Z σ : Type*} [Field K] [CommRing Z] [Algebra K Z]
    (p : QOnsagerParams K) (eZ : Z ≃ₐ[K] MvPolynomial σ K)
    {F : LaurentNC Z} (hFeven : IsEvenPowerSeries F)
    {F0 r0 : K} (hF0 : F.coeff 0 = algebraMap K Z F0)
    (hF0_ne : F0 ≠ 0) (hr0_sq : r0 ^ 2 = F0⁻¹) :
    ∃ ν : LaurentNC Z,
      IsEvenPowerSeries ν ∧
      (∃ νinv : LaurentNC Z, IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      F * ν * scaleArg p.q p.q_ne_zero ν = 1 ∧
      ν ≠ -ν ∧
      ∀ f : LaurentNC Z, F * f * scaleArg p.q p.q_ne_zero f = 1 ↔ f = ν ∨ f = -ν := by
  have : IsDomain Z := eZ.toMulEquiv.injective.isDomain eZ.toRingHom
  have hr0_ne : r0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hr0_sq
    exact inv_ne_zero hF0_ne hr0_sq.symm
  have hF0_r0_sq : F0 * r0 ^ 2 = 1 := by
    rw [hr0_sq, mul_inv_cancel₀ hF0_ne]
  have hZ_sq : ∀ {c : Z} {γ : K}, γ ≠ 0 → c ^ 2 = algebraMap K Z γ →
      ∃ a : K, c = algebraMap K Z a ∧ a ^ 2 = γ := by
    intro c γ hγ hc
    have hc' : (eZ c) ^ 2 = MvPolynomial.C γ := by
      rw [← map_pow, hc, AlgEquiv.commutes]; rfl
    obtain ⟨a, ha, hasq⟩ := mvPolynomial_sq_eq_C hγ hc'
    refine ⟨a, ?_, hasq⟩
    apply eZ.injective
    rw [ha, AlgEquiv.commutes]; rfl
  -- Step 1: Valuation zero and constant term `± r0` for any Laurent solution.
  have hval_and_c0 : ∀ f : LaurentNC Z, F * f * scaleArg p.q p.q_ne_zero f = 1 →
      IsPowerSeries f ∧ (f.coeff 0 = algebraMap K Z r0 ∨ f.coeff 0 = algebraMap K Z (-r0)) := by
    intro f hsol
    have hF_ne : F ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hsol
      exact zero_ne_one hsol
    have hf_ne : f ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hsol
      exact zero_ne_one hsol
    have hfq_ne : scaleArg p.q p.q_ne_zero f ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsol
      exact zero_ne_one hsol
    have hF_ord : F.order = 0 := by
      apply le_antisymm
      · apply HahnSeries.order_le_of_coeff_ne_zero
        rw [hF0]
        intro h0
        have := congrArg eZ h0
        rw [AlgEquiv.commutes, map_zero] at this
        exact hF0_ne (MvPolynomial.C_injective σ K (by simpa using this))
      · rw [HahnSeries.le_order_iff_forall hF_ne]
        exact hFeven.1
    have hord_eq : (F * f * scaleArg p.q p.q_ne_zero f).order = (1 : LaurentNC Z).order :=
      congrArg HahnSeries.order hsol
    rw [HahnSeries.order_mul (mul_ne_zero hF_ne hf_ne) hfq_ne,
      HahnSeries.order_mul hF_ne hf_ne, hF_ord, scaleArg_order, HahnSeries.order_one] at hord_eq
    have hford : f.order = 0 := by omega
    have hfps : IsPowerSeries f := by
      intro n hn
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    have h0eq : F.coeff 0 * (f.coeff 0) ^ 2 = 1 := by
      have hc0 := congrArg (fun s : LaurentNC Z => s.coeff 0) hsol
      rw [mul_assoc,
        coeff_mul_zero_of_isPowerSeries hFeven.1 (isPowerSeries_mul hfps (isPowerSeries_scaleArg p.q p.q_ne_zero hfps)),
        coeff_mul_zero_of_isPowerSeries hfps (isPowerSeries_scaleArg p.q p.q_ne_zero hfps),
        scaleArg_coeff, neg_zero, zpow_zero, one_smul, HahnSeries.coeff_one, if_pos rfl] at hc0
      simpa [sq] using hc0
    have hfsq : (f.coeff 0) ^ 2 = algebraMap K Z F0⁻¹ := by
      have := congrArg (F0⁻¹ • ·) h0eq
      rw [hF0, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hF0_ne, one_smul,
        Algebra.smul_def, mul_one] at this
      exact this
    obtain ⟨a, ha, hasq⟩ := hZ_sq (inv_ne_zero hF0_ne) hfsq
    have har : a = r0 ∨ a = -r0 := by
      have hdiff : (a - r0) * (a + r0) = 0 := by
        calc (a - r0) * (a + r0) = a ^ 2 - r0 ^ 2 := by ring
          _ = F0⁻¹ - F0⁻¹ := by rw [hasq, hr0_sq]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    refine ⟨hfps, ?_⟩
    rcases har with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr ha
  -- Step 2: Uniqueness given constant term `c0 ≠ 0`.
  have huniq_c0 : ∀ {f g : LaurentNC Z} {c0 : K}, c0 ≠ 0 →
      IsPowerSeries f → IsPowerSeries g →
      f.coeff 0 = algebraMap K Z c0 → g.coeff 0 = algebraMap K Z c0 →
      F * f * scaleArg p.q p.q_ne_zero f = 1 →
      F * g * scaleArg p.q p.q_ne_zero g = 1 →
      f = g := by
    intro f g c0 hc0 hfps hgps hf0 hg0 hfsol hgsol
    have hnat : ∀ n : ℕ, f.coeff (n : ℤ) = g.coeff (n : ℤ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero =>
          simp only [Nat.cast_zero, hf0, hg0]
        | succ m =>
          have hfm := congrArg (fun s : LaurentNC Z => s.coeff ((m + 1 : ℕ) : ℤ)) hfsol
          have hgm := congrArg (fun s : LaurentNC Z => s.coeff ((m + 1 : ℕ) : ℤ)) hgsol
          rw [mul_assoc, coeff_norm_prod_succ p hFeven.1 hfps hF0 hf0 m] at hfm
          rw [mul_assoc, coeff_norm_prod_succ p hFeven.1 hgps hF0 hg0 m] at hgm
          have hmid_eq :
              ∑ a ∈ Finset.range m,
                (p.q ^ (-((m - a : ℕ) : ℤ))) •
                  (f.coeff ((a + 1 : ℕ) : ℤ) * f.coeff ((m - a : ℕ) : ℤ)) =
              ∑ a ∈ Finset.range m,
                (p.q ^ (-((m - a : ℕ) : ℤ))) •
                  (g.coeff ((a + 1 : ℕ) : ℤ) * g.coeff ((m - a : ℕ) : ℤ)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have halt : a < m := Finset.mem_range.mp ha
            rw [ih (a + 1) (by omega), ih (m - a) (by omega)]
          have htail_eq :
              ∑ k ∈ Finset.range (m + 1),
                F.coeff ((k + 1 : ℕ) : ℤ) *
                  ∑ a ∈ Finset.range (m - k + 1),
                    (p.q ^ (-((m - k - a : ℕ) : ℤ))) •
                      (f.coeff (a : ℤ) * f.coeff ((m - k - a : ℕ) : ℤ)) =
              ∑ k ∈ Finset.range (m + 1),
                F.coeff ((k + 1 : ℕ) : ℤ) *
                  ∑ a ∈ Finset.range (m - k + 1),
                    (p.q ^ (-((m - k - a : ℕ) : ℤ))) •
                      (g.coeff (a : ℤ) * g.coeff ((m - k - a : ℕ) : ℤ)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            congr 1
            refine Finset.sum_congr rfl fun a ha => ?_
            have hklt : k < m + 1 := Finset.mem_range.mp hk
            have halt : a < m - k + 1 := Finset.mem_range.mp ha
            rw [ih a (by omega), ih (m - k - a) (by omega)]
          have heq_rhs : (F0 * c0 * (1 + p.q ^ (-((m + 1 : ℕ) : ℤ)))) • f.coeff ((m + 1 : ℕ) : ℤ) =
              (F0 * c0 * (1 + p.q ^ (-((m + 1 : ℕ) : ℤ)))) • g.coeff ((m + 1 : ℕ) : ℤ) := by
            have h1 := hfm.trans hgm.symm
            rw [hmid_eq, htail_eq] at h1
            exact add_right_cancel (add_right_cancel h1)
          have hdenom : F0 * c0 * (1 + p.q ^ (-((m + 1 : ℕ) : ℤ))) ≠ 0 :=
            mul_ne_zero (mul_ne_zero hF0_ne hc0) (p.one_add_zpow_ne_zero _)
          have h2 := congrArg ((F0 * c0 * (1 + p.q ^ (-((m + 1 : ℕ) : ℤ))))⁻¹ • ·) heq_rhs
          rw [smul_smul, smul_smul, inv_mul_cancel₀ hdenom, one_smul, one_smul] at h2
          exact h2
    ext z
    by_cases hz : z < 0
    · rw [hfps z hz, hgps z hz]
    · lift z to ℕ using (not_lt.mp hz)
      exact hnat z
  -- Step 3: Construct explicit solution `ν` with constant term `r0`, prove evenness & invertibility.
  let ν : LaurentNC Z := ofNatSeq (normSolSeq p F F0 r0)
  have hν_all := normSolSeq_solves p hFeven.1 hF0 hF0_ne hF0_r0_sq
  have hνps : IsPowerSeries ν := hν_all.1
  have hν0 : ν.coeff 0 = algebraMap K Z r0 := hν_all.2.1
  have hνsol : F * ν * scaleArg p.q p.q_ne_zero ν = 1 := hν_all.2.2
  have hν_even : IsEvenSeries ν := by
    rw [← scaleArg_neg_one_eq_self_iff p.two_ne_zero ν]
    have hF_neg : scaleArg (-1 : K) (by norm_num) F = F :=
      (scaleArg_neg_one_eq_self_iff p.two_ne_zero F).mpr hFeven.2
    have hνneg_sol : F * scaleArg (-1 : K) (by norm_num) ν *
        scaleArg p.q p.q_ne_zero (scaleArg (-1 : K) (by norm_num) ν) = 1 := by
      have h := congrArg (scaleArg (-1 : K) (by norm_num)) hνsol
      simp only [map_mul, map_one, hF_neg] at h
      rwa [scaleArg_comm (-1 : K) p.q] at h
    have hνneg_0 : (scaleArg (-1 : K) (by norm_num) ν).coeff 0 = algebraMap K Z r0 := by
      simp [hν0]
    exact huniq_c0 hr0_ne (isPowerSeries_scaleArg _ _ hνps) hνps hνneg_0 hν0 hνneg_sol hνsol
  have hν_unit0 : IsUnit (ν.coeff 0) := by
    rw [hν0]
    exact (IsUnit.mk0 r0 hr0_ne).map (algebraMap K Z)
  obtain ⟨νinv, ⟨hνinv_even, hmul1, hmul2⟩, _⟩ :=
    evenPowerSeries_exists_inv ⟨hνps, hν_even⟩ hν_unit0
  have hν_ne_neg : ν ≠ -ν := by
    intro h
    have h0 := congrArg (fun s : LaurentNC Z => s.coeff 0) h
    simp only [HahnSeries.coeff_neg, hν0] at h0
    have h2r : algebraMap K Z (2 * r0) = 0 := by
      rw [two_mul, map_add]
      calc algebraMap K Z r0 + algebraMap K Z r0
          = -(algebraMap K Z r0) + algebraMap K Z r0 := by nth_rw 1 [h0]
        _ = 0 := neg_add_cancel _
    have := congrArg eZ h2r
    rw [AlgEquiv.commutes, map_zero] at this
    have h2r0 : 2 * r0 = 0 := MvPolynomial.C_injective σ K (by simpa using this)
    exact mul_ne_zero p.two_ne_zero hr0_ne h2r0
  have hneg_sol : F * (-ν) * scaleArg p.q p.q_ne_zero (-ν) = 1 := by
    calc F * (-ν) * scaleArg p.q p.q_ne_zero (-ν)
        = (-(F * ν)) * (-(scaleArg p.q p.q_ne_zero ν)) := by rw [mul_neg, map_neg]
      _ = F * ν * scaleArg p.q p.q_ne_zero ν := neg_mul_neg _ _
      _ = 1 := hνsol
  refine ⟨ν, ⟨hνps, hν_even⟩, ⟨νinv, hνinv_even, hmul1, hmul2⟩, hνsol, hν_ne_neg, ?_⟩
  intro f
  constructor
  · intro hfsol
    obtain ⟨hfps, hf0⟩ := hval_and_c0 f hfsol
    rcases hf0 with hpos | hneg
    · left
      exact huniq_c0 hr0_ne hfps hνps hpos hν0 hfsol hνsol
    · right
      have hneg_ν0 : (-ν).coeff 0 = algebraMap K Z (-r0) := by
        simp [hν0]
      exact huniq_c0 (neg_ne_zero.mpr hr0_ne) hfps (isPowerSeries_neg hνps) hneg hneg_ν0 hfsol hneg_sol
  · rintro (rfl | rfl)
    · exact hνsol
    · exact hneg_sol

end BaseilhacQOnsager
