module

public import TranspositionAlpha.Bernstein
public import TranspositionAlpha.Unitary

/-!
# Section 8: Consequences (Holevo-Werner Converse and Negativity Continuity)

This module formalizes Section 8 of the paper:
- Submultiplicativity of the diamond norm, tensor products and tensor powers of channels,
  and CPTP preservation of the transposed sandwich `Θ_{d₂} ∘ D ∘ Θ_{d₁}`;
- Corollary 1.1 (`cor:converse`): triangle-inequality Holevo-Werner converse
  `d (1 - 2 C ε) ≤ g^n` and rate bound for `ε < 1 / (2 C)`, uniform range `ε < 2500 / 3289`,
  and threshold bracket `2500 / 3289 ≤ 1 / (2 α_CPTP^*) ≤ π / 4`;
- Remark 8.1 (`rem:hw`): direct swap-test converse `d (1 - ε) ≤ g^n` for every `ε < 1`;
- Corollary 1.2 (`cor:neg`): shared-marginal negativity and logarithmic negativity continuity
  for both `Tr₁ Z = 0` and `Tr₂ Z = 0`;
- Remark 8.2 (`rem:nomarginal`): necessity of a shared marginal, saturating
  `‖Z^Γ‖₁ / ‖Z‖₁ = d / √2` in every even dimension `d = 2 m` (`m ≥ 1`).
-/

open scoped Matrix MatrixOrder ComplexOrder Kronecker BigOperators

@[expose] public section

namespace TranspositionAlpha

section ChannelOperations

/-- Reindexing a matrix by an index equivalence `e : Fin m ≃ Fin n`. -/
def reindexLinearMap {m n : ℕ} (e : Fin m ≃ Fin n) :
    Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun Z := Z.submatrix e.symm e.symm
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

/-- Tensor product `Φ ⊗ Ψ : M_{a₁ b₁}(ℂ) → M_{a₂ b₂}(ℂ)` of two linear superoperators,
indexed via `finProdFinEquiv : Fin a × Fin b ≃ Fin (a * b)`. -/
def tensorProd {a₁ a₂ b₁ b₂ : ℕ}
    (Φ : Matrix (Fin a₁) (Fin a₁) ℂ →ₗ[ℂ] Matrix (Fin a₂) (Fin a₂) ℂ)
    (Ψ : Matrix (Fin b₁) (Fin b₁) ℂ →ₗ[ℂ] Matrix (Fin b₂) (Fin b₂) ℂ) :
    Matrix (Fin (a₁ * b₁)) (Fin (a₁ * b₁)) ℂ →ₗ[ℂ]
      Matrix (Fin (a₂ * b₂)) (Fin (a₂ * b₂)) ℂ where
  toFun Z :=
    let e₁ : Fin a₁ × Fin b₁ ≃ Fin (a₁ * b₁) := finProdFinEquiv
    let e₂ : Fin a₂ × Fin b₂ ≃ Fin (a₂ * b₂) := finProdFinEquiv
    (ampliate Φ b₂ (swapFactors (ampliate Ψ a₁ (swapFactors (Z.submatrix e₁ e₁))))).submatrix
      e₂.symm e₂.symm
  map_add' X Y := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply]
    have h1 : (X + Y).submatrix finProdFinEquiv finProdFinEquiv =
        X.submatrix finProdFinEquiv finProdFinEquiv +
        Y.submatrix finProdFinEquiv finProdFinEquiv := rfl
    have h2 : ∀ M N : Matrix (Fin a₁ × Fin b₁) (Fin a₁ × Fin b₁) ℂ,
        swapFactors (M + N) = swapFactors M + swapFactors N := fun _ _ => rfl
    have h3 : ∀ M N : Matrix (Fin b₂ × Fin a₁) (Fin b₂ × Fin a₁) ℂ,
        swapFactors (M + N) = swapFactors M + swapFactors N := fun _ _ => rfl
    rw [h1, h2, map_add, h3, map_add]
    rfl
  map_smul' c X := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 : (c • X).submatrix finProdFinEquiv finProdFinEquiv =
        c • X.submatrix finProdFinEquiv finProdFinEquiv := rfl
    have h2 : ∀ M : Matrix (Fin a₁ × Fin b₁) (Fin a₁ × Fin b₁) ℂ,
        swapFactors (c • M) = c • swapFactors M := fun _ => rfl
    have h3 : ∀ M : Matrix (Fin b₂ × Fin a₁) (Fin b₂ × Fin a₁) ℂ,
        swapFactors (c • M) = c • swapFactors M := fun _ => rfl
    rw [h1, h2, map_smul, h3, map_smul]
    rfl

/-- `n`-fold tensor power `Φ^⊗n : M_{d₁^n}(ℂ) → M_{d₂^n}(ℂ)` of a linear superoperator. -/
def tensorPow {d₁ d₂ : ℕ}
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    ∀ n : ℕ, Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ →ₗ[ℂ]
      Matrix (Fin (d₂ ^ n)) (Fin (d₂ ^ n)) ℂ
  | 0 => LinearMap.id
  | n + 1 => tensorProd (tensorPow Φ n) Φ

/-- `ampliate (Θ_{d₂} ∘ D ∘ Θ_{d₁}) n X = (ampliate D n Xᵀ)ᵀ`. -/
lemma ampliate_transpose_conj {d₁ d₂ n : ℕ}
    (D : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (X : Matrix (Fin d₁ × Fin n) (Fin d₁ × Fin n) ℂ) :
    ampliate (((transposeMap d₂).comp D).comp (transposeMap d₁)) n X =
      (ampliate D n Xᵀ)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [ampliate_apply, LinearMap.comp_apply, transposeMap_apply, Matrix.transpose_apply]
  congr 2

/-- If `D` is CPTP, then the transposed sandwich `Θ_{d₂} ∘ D ∘ Θ_{d₁}` is also CPTP. -/
theorem transpose_conj_isCPTP {d₁ d₂ : ℕ}
    {D : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hD : IsCPTP D) :
    IsCPTP (((transposeMap d₂).comp D).comp (transposeMap d₁)) := by
  refine ⟨fun n X hX => ?_, fun Z => ?_⟩
  · rw [ampliate_transpose_conj]
    exact posSemidef_transpose (hD.1 n Xᵀ (posSemidef_transpose hX))
  · simp only [LinearMap.comp_apply, transposeMap_apply, Matrix.trace_transpose]
    rw [hD.2 Zᵀ, Matrix.trace_transpose]

/-- Composition of two CPTP maps is CPTP. -/
lemma comp_isCPTP {d₁ d₂ d₃ : ℕ}
    {Φ : Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₃) (Fin d₃) ℂ}
    {Ψ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : IsCPTP Φ) (hΨ : IsCPTP Ψ) : IsCPTP (Φ.comp Ψ) := by
  refine ⟨fun n X hX => ?_, fun Z => ?_⟩
  · rw [ampliate_comp, LinearMap.comp_apply]
    exact hΦ.1 n _ (hΨ.1 n X hX)
  · simp only [LinearMap.comp_apply]
    rw [hΦ.2, hΨ.2]

/-- Submatrix conjugation by a bijection preserves positive semidefiniteness. -/
lemma posSemidef_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (e : β ≃ α) :
    (A.submatrix e e).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have h := congrFun (congrFun hA.1.eq (e i)) (e j)
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
  · have hquad : star x ⬝ᵥ (A.submatrix e e *ᵥ x) =
        star (fun a => x (e.symm a)) ⬝ᵥ (A *ᵥ (fun a => x (e.symm a))) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply,
        Finset.mul_sum]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [hquad]
    exact hA.2 _

/-- `ampliate` preserves trace when the underlying map is trace-preserving. -/
lemma trace_ampliate_of_isTracePreserving {d₁ d₂ n : ℕ}
    {Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : IsTracePreserving Φ) (Z : Matrix (Fin d₁ × Fin n) (Fin d₁ × Fin n) ℂ) :
    (ampliate Φ n Z).trace = Z.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => Z (i, j) (i, j))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := hΦ (Matrix.of fun k l => Z (k, a) (l, a))
  simpa [Matrix.trace, Matrix.diag, ampliate_apply] using h

/-- `ampliate (tensorProd Φ Ψ) n` factors as `ampliate Φ (b₂ * n)` composed with
`ampliate Ψ (a₁ * n)` up to canonical index equivalences. -/
lemma ampliate_tensorProd_factor {a₁ a₂ b₁ b₂ n : ℕ}
    (Φ : Matrix (Fin a₁) (Fin a₁) ℂ →ₗ[ℂ] Matrix (Fin a₂) (Fin a₂) ℂ)
    (Ψ : Matrix (Fin b₁) (Fin b₁) ℂ →ₗ[ℂ] Matrix (Fin b₂) (Fin b₂) ℂ)
    (Z : Matrix (Fin (a₁ * b₁) × Fin n) (Fin (a₁ * b₁) × Fin n) ℂ) :
    ∃ (eL : Fin (a₁ * b₁) × Fin n ≃ Fin b₁ × Fin (a₁ * n))
      (eM : Fin b₂ × Fin (a₁ * n) ≃ Fin a₁ × Fin (b₂ * n))
      (eR : Fin a₂ × Fin (b₂ * n) ≃ Fin (a₂ * b₂) × Fin n),
      ampliate (tensorProd Φ Ψ) n Z =
        (ampliate Φ (b₂ * n)
          ((ampliate Ψ (a₁ * n) (Z.submatrix eL.symm eL.symm)).submatrix eM.symm eM.symm)).submatrix
          eR.symm eR.symm := by
  let eL : Fin (a₁ * b₁) × Fin n ≃ Fin b₁ × Fin (a₁ * n) :=
    (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin n))).trans
      ((Equiv.prodCongr (Equiv.prodComm (Fin a₁) (Fin b₁)) (Equiv.refl (Fin n))).trans
        ((Equiv.prodAssoc (Fin b₁) (Fin a₁) (Fin n)).trans
          (Equiv.prodCongr (Equiv.refl (Fin b₁)) finProdFinEquiv)))
  let eM : Fin b₂ × Fin (a₁ * n) ≃ Fin a₁ × Fin (b₂ * n) :=
    (Equiv.prodCongr (Equiv.refl (Fin b₂)) finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc (Fin b₂) (Fin a₁) (Fin n)).symm.trans
        ((Equiv.prodCongr (Equiv.prodComm (Fin b₂) (Fin a₁)) (Equiv.refl (Fin n))).trans
          ((Equiv.prodAssoc (Fin a₁) (Fin b₂) (Fin n)).trans
            (Equiv.prodCongr (Equiv.refl (Fin a₁)) finProdFinEquiv))))
  let eR : Fin a₂ × Fin (b₂ * n) ≃ Fin (a₂ * b₂) × Fin n :=
    (Equiv.prodCongr (Equiv.refl (Fin a₂)) finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc (Fin a₂) (Fin b₂) (Fin n)).symm.trans
        (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin n))))
  refine ⟨eL, eM, eR, ?_⟩
  ext ⟨ab, c⟩ ⟨ab', c'⟩
  rcases h1 : finProdFinEquiv.symm ab with ⟨a, b⟩
  rcases h2 : finProdFinEquiv.symm ab' with ⟨a', b'⟩
  have hab : finProdFinEquiv (a, b) = ab := by rw [← h1, Equiv.apply_symm_apply]
  have hab' : finProdFinEquiv (a', b') = ab' := by rw [← h2, Equiv.apply_symm_apply]
  subst hab; subst hab'
  simp only [ampliate_apply, tensorProd, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have heR1 : eR.symm (finProdFinEquiv (a, b), c) = (a, finProdFinEquiv (b, c)) := by simp [eR]
  have heR2 : eR.symm (finProdFinEquiv (a', b'), c') = (a', finProdFinEquiv (b', c')) := by simp [eR]
  rw [heR1, heR2]
  simp only [ampliate_apply]
  refine congrFun (congrFun (congrArg Φ ?_) a) a'
  ext k l
  simp only [Matrix.of_apply, swapFactors, ampliate_apply, Matrix.submatrix_apply]
  have heM1 : eM.symm (k, finProdFinEquiv (b, c)) = (b, finProdFinEquiv (k, c)) := by simp [eM]
  have heM2 : eM.symm (l, finProdFinEquiv (b', c')) = (b', finProdFinEquiv (l, c')) := by simp [eM]
  rw [heM1, heM2]
  simp only [ampliate_apply]
  refine congrFun (congrFun (congrArg Ψ ?_) b) b'
  ext p q
  simp only [Matrix.of_apply, Matrix.submatrix_apply]
  have heL1 : eL.symm (p, finProdFinEquiv (k, c)) = (finProdFinEquiv (k, p), c) := by simp [eL]
  have heL2 : eL.symm (q, finProdFinEquiv (l, c')) = (finProdFinEquiv (l, q), c') := by simp [eL]
  rw [heL1, heL2]

/-- Tensor product of Hermiticity-preserving maps is Hermiticity-preserving. -/
lemma tensorProd_isHermiticityPreserving {a₁ a₂ b₁ b₂ : ℕ}
    {Φ : Matrix (Fin a₁) (Fin a₁) ℂ →ₗ[ℂ] Matrix (Fin a₂) (Fin a₂) ℂ}
    {Ψ : Matrix (Fin b₁) (Fin b₁) ℂ →ₗ[ℂ] Matrix (Fin b₂) (Fin b₂) ℂ}
    (hΦ : IsHermiticityPreserving Φ) (hΨ : IsHermiticityPreserving Ψ) :
    IsHermiticityPreserving (tensorProd Φ Ψ) := by
  intro Z
  have hsub : ∀ {α β : Type} (e : β ≃ α) (M : Matrix α α ℂ),
      (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := fun _ _ => by ext i j; rfl
  have hsw : ∀ {m k : ℕ} (M : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ),
      (swapFactors M)ᴴ = swapFactors Mᴴ := fun _ => by ext ⟨i, j⟩ ⟨p, q⟩; rfl
  simp only [tensorProd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsub finProdFinEquiv.symm, ampliate_isHermiticityPreserving hΦ, hsw,
    ampliate_isHermiticityPreserving hΨ, hsw, hsub finProdFinEquiv]

/-- Tensor power of a Hermiticity-preserving map is Hermiticity-preserving. -/
lemma tensorPow_isHermiticityPreserving {d₁ d₂ : ℕ}
    {Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : IsHermiticityPreserving Φ) (n : ℕ) :
    IsHermiticityPreserving (tensorPow Φ n) := by
  induction n with
  | zero => intro Z; rfl
  | succ n ih => exact tensorProd_isHermiticityPreserving ih hΦ

/-- Tensor product of CPTP channels is CPTP. -/
lemma tensorProd_isCPTP {a₁ a₂ b₁ b₂ : ℕ}
    {Φ : Matrix (Fin a₁) (Fin a₁) ℂ →ₗ[ℂ] Matrix (Fin a₂) (Fin a₂) ℂ}
    {Ψ : Matrix (Fin b₁) (Fin b₁) ℂ →ₗ[ℂ] Matrix (Fin b₂) (Fin b₂) ℂ}
    (hΦ : IsCPTP Φ) (hΨ : IsCPTP Ψ) : IsCPTP (tensorProd Φ Ψ) := by
  refine ⟨fun n X hX => ?_, fun Z => ?_⟩
  · obtain ⟨eL, eM, eR, hfac⟩ := ampliate_tensorProd_factor Φ Ψ X
    rw [hfac]
    exact posSemidef_submatrix_equiv
      (hΦ.1 (b₂ * n) _ (posSemidef_submatrix_equiv
        (hΨ.1 (a₁ * n) _ (posSemidef_submatrix_equiv hX eL.symm)) eM.symm)) eR.symm
  · have htr_sub : ∀ {α β : Type} [Fintype α] [Fintype β] (e : β ≃ α) (M : Matrix α α ℂ),
        (M.submatrix e e).trace = M.trace := fun e M => by
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact Equiv.sum_comp e (fun i => M i i)
    have htr_sw : ∀ {m k : ℕ} (M : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ),
        (swapFactors M).trace = M.trace := fun M => by
      simp only [Matrix.trace, Matrix.diag, swapFactors, Fintype.sum_prod_type]
      exact Finset.sum_comm
    simp only [tensorProd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [htr_sub finProdFinEquiv.symm, trace_ampliate_of_isTracePreserving hΦ.2, htr_sw,
      trace_ampliate_of_isTracePreserving hΨ.2, htr_sw, htr_sub finProdFinEquiv]

/-- Tensor power of a CPTP channel is CPTP. -/
lemma tensorPow_isCPTP {d₁ d₂ : ℕ}
    {Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : IsCPTP Φ) (n : ℕ) : IsCPTP (tensorPow Φ n) := by
  induction n with
  | zero =>
      refine ⟨fun n X hX => ?_, fun _ => rfl⟩
      change (ampliate LinearMap.id n X).PosSemidef
      rwa [ampliate_id]
  | succ n ih => exact tensorProd_isCPTP ih hΦ

/-- Submultiplicativity of the diamond norm under composition of Hermiticity-preserving maps. -/
theorem diamondNorm_comp_le {d₁ d₂ d₃ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {Φ : Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₃) (Fin d₃) ℂ}
    {Ψ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : IsHermiticityPreserving Φ) (hΨ : IsHermiticityPreserving Ψ) :
    diamondNorm (Φ.comp Ψ) ≤ diamondNorm Φ * diamondNorm Ψ := by
  have hne : {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (Z : Matrix (Fin d₁ × Fin n) (Fin d₁ × Fin n) ℂ),
      traceNorm Z = 1 ∧ r = traceNorm (ampliate (Φ.comp Ψ) n Z)}.Nonempty := by
    let E0 : Matrix (Fin d₁ × Fin 1) (Fin d₁ × Fin 1) ℂ :=
      pureState (fun p => if p = (⟨0, hd₁⟩, ⟨0, by omega⟩) then 1 else 0)
    have hE0 : traceNorm E0 = 1 := by
      rw [traceNorm_pureState]
      simp [vecNorm_sq, apply_ite norm]
    exact ⟨_, 1, le_rfl, E0, hE0, rfl⟩
  rw [diamondNorm]
  refine csSup_le hne ?_
  rintro r ⟨n, hn, Z, hZ, rfl⟩
  rw [ampliate_comp, LinearMap.comp_apply]
  have h1 := traceNorm_ampliate_le_diamondNorm hd₂ hn hΦ (ampliate Ψ n Z)
  have h2 := traceNorm_ampliate_le_diamondNorm hd₁ hn hΨ Z
  rw [hZ, mul_one] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (diamondNorm_nonneg hd₂ hΦ))

/-- Ampliated trace norm of a tensor product is bounded by the product of diamond norms. -/
lemma traceNorm_ampliate_tensorProd_le {a₁ a₂ b₁ b₂ n : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hn : 1 ≤ n)
    {Φ : Matrix (Fin a₁) (Fin a₁) ℂ →ₗ[ℂ] Matrix (Fin a₂) (Fin a₂) ℂ}
    {Ψ : Matrix (Fin b₁) (Fin b₁) ℂ →ₗ[ℂ] Matrix (Fin b₂) (Fin b₂) ℂ}
    (hΦ : IsHermiticityPreserving Φ) (hΨ : IsHermiticityPreserving Ψ)
    (Z : Matrix (Fin (a₁ * b₁) × Fin n) (Fin (a₁ * b₁) × Fin n) ℂ) :
    traceNorm (ampliate (tensorProd Φ Ψ) n Z) ≤
      diamondNorm Φ * diamondNorm Ψ * traceNorm Z := by
  obtain ⟨eL, eM, eR, hident⟩ := ampliate_tensorProd_factor Φ Ψ Z
  let Z1 := Z.submatrix eL.symm eL.symm
  let Z2 := (ampliate Ψ (a₁ * n) Z1).submatrix eM.symm eM.symm
  rw [hident, traceNorm_submatrix_equiv eR.symm]
  have h1 := traceNorm_ampliate_le_diamondNorm ha₁ (Nat.mul_pos hb₂ hn) hΦ Z2
  have hZ2 : traceNorm Z2 = traceNorm (ampliate Ψ (a₁ * n) Z1) :=
    traceNorm_submatrix_equiv eM.symm _
  have h2 := traceNorm_ampliate_le_diamondNorm hb₁ (Nat.mul_pos ha₁ hn) hΨ Z1
  have hZ1 : traceNorm Z1 = traceNorm Z := traceNorm_submatrix_equiv eL.symm _
  rw [hZ2] at h1
  rw [hZ1] at h2
  calc traceNorm (ampliate Φ (b₂ * n) Z2)
      ≤ diamondNorm Φ * traceNorm (ampliate Ψ (a₁ * n) Z1) := h1
    _ ≤ diamondNorm Φ * (diamondNorm Ψ * traceNorm Z) :=
        mul_le_mul_of_nonneg_left h2 (diamondNorm_nonneg ha₁ hΦ)
    _ = diamondNorm Φ * diamondNorm Ψ * traceNorm Z := by ring

/-- Submultiplicativity of the diamond norm under tensor product. -/
theorem diamondNorm_tensorProd_le {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    {Φ : Matrix (Fin a₁) (Fin a₁) ℂ →ₗ[ℂ] Matrix (Fin a₂) (Fin a₂) ℂ}
    {Ψ : Matrix (Fin b₁) (Fin b₁) ℂ →ₗ[ℂ] Matrix (Fin b₂) (Fin b₂) ℂ}
    (hΦ : IsHermiticityPreserving Φ) (hΨ : IsHermiticityPreserving Ψ) :
    diamondNorm (tensorProd Φ Ψ) ≤ diamondNorm Φ * diamondNorm Ψ := by
  have hne : {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n)
      (Z : Matrix (Fin (a₁ * b₁) × Fin n) (Fin (a₁ * b₁) × Fin n) ℂ),
      traceNorm Z = 1 ∧ r = traceNorm (ampliate (tensorProd Φ Ψ) n Z)}.Nonempty := by
    let E0 : Matrix (Fin (a₁ * b₁) × Fin 1) (Fin (a₁ * b₁) × Fin 1) ℂ :=
      pureState (fun p => if p = (⟨0, Nat.mul_pos ha₁ hb₁⟩, ⟨0, by omega⟩) then 1 else 0)
    have hE0 : traceNorm E0 = 1 := by
      rw [traceNorm_pureState]; simp [vecNorm_sq, apply_ite norm]
    exact ⟨_, 1, le_rfl, E0, hE0, rfl⟩
  rw [diamondNorm]
  refine csSup_le hne ?_
  rintro r ⟨n, hn, Z, hZ, rfl⟩
  have h := traceNorm_ampliate_tensorProd_le ha₁ hb₁ hb₂ hn hΦ hΨ Z
  rwa [hZ, mul_one] at h

/-- Diamond norm of the `n`-fold tensor power is at most the `n`-th power of the diamond norm. -/
theorem diamondNorm_tensorPow_le {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : IsHermiticityPreserving Φ) (n : ℕ) :
    diamondNorm (tensorPow Φ n) ≤ diamondNorm Φ ^ n := by
  induction n with
  | zero =>
      have hid : IsCPTP (LinearMap.id : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ) :=
        ⟨fun _ _ hZ => by simpa [ampliate_id] using hZ, fun _ => rfl⟩
      simp only [tensorPow, pow_zero]
      exact (diamondNorm_eq_one_of_isCPTP le_rfl hid).le
  | succ n ih =>
      simp only [tensorPow, pow_succ]
      have h1 := diamondNorm_tensorProd_le (Nat.one_le_pow n d₁ hd₁) hd₁ hd₂
        (tensorPow_isHermiticityPreserving hΦ n) hΦ
      exact h1.trans (mul_le_mul_of_nonneg_right ih (diamondNorm_nonneg hd₁ hΦ))

/-- Transpose commutes with tensor product: `Θ_{a₂ b₂} ∘ (Φ ⊗ Ψ) = (Θ_{a₂} ∘ Φ) ⊗ (Θ_{b₂} ∘ Ψ)`. -/
lemma transposeMap_comp_tensorProd {a₁ a₂ b₁ b₂ : ℕ}
    (Φ : Matrix (Fin a₁) (Fin a₁) ℂ →ₗ[ℂ] Matrix (Fin a₂) (Fin a₂) ℂ)
    (Ψ : Matrix (Fin b₁) (Fin b₁) ℂ →ₗ[ℂ] Matrix (Fin b₂) (Fin b₂) ℂ) :
    (transposeMap (a₂ * b₂)).comp (tensorProd Φ Ψ) =
      tensorProd ((transposeMap a₂).comp Φ) ((transposeMap b₂).comp Ψ) := by
  ext Z ab ab'
  rcases h1 : finProdFinEquiv.symm ab with ⟨a, b⟩
  rcases h2 : finProdFinEquiv.symm ab' with ⟨a', b'⟩
  have hab : finProdFinEquiv (a, b) = ab := by rw [← h1, Equiv.apply_symm_apply]
  have hab' : finProdFinEquiv (a', b') = ab' := by rw [← h2, Equiv.apply_symm_apply]
  subst hab; subst hab'
  simp only [LinearMap.comp_apply, transposeMap_apply, Matrix.transpose_apply, tensorProd,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    ampliate_apply, swapFactors]

/-- Transpose commutes with `n`-fold tensor power: `Θ_{d₂^n} ∘ Φ^⊗n = (Θ_{d₂} ∘ Φ)^⊗n`. -/
lemma transposeMap_comp_tensorPow {d₁ d₂ : ℕ}
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) (n : ℕ) :
    (transposeMap (d₂ ^ n)).comp (tensorPow Φ n) =
      tensorPow ((transposeMap d₂).comp Φ) n := by
  induction n with
  | zero =>
      ext Z i j
      have hi : i.val = 0 := Nat.lt_one_iff.mp (by simpa using i.isLt)
      have hj : j.val = 0 := Nat.lt_one_iff.mp (by simpa using j.isLt)
      have hij : i = j := Fin.ext (by omega)
      subst hij; rfl
  | succ n ih =>
      change (transposeMap (d₂ ^ n * d₂)).comp (tensorProd (tensorPow Φ n) Φ) =
        tensorProd (tensorPow ((transposeMap d₂).comp Φ) n) ((transposeMap d₂).comp Φ)
      rw [transposeMap_comp_tensorProd, ih]

end ChannelOperations

section Consequences

/-- **Corollary 1.1 (`cor:converse`)**: Triangle-inequality Holevo-Werner converse for any
applicable constant `C` with `α_CPTP(d) ≤ C`, and in particular `C = 3289 / 5000 = 0.6578`. -/
theorem holevo_werner_triangle_converse {d d_in d_out n : ℕ}
    (hd : 2 ≤ d) (hd_in : 1 ≤ d_in) (hd_out : 1 ≤ d_out)
    (M : Matrix (Fin d_in) (Fin d_in) ℂ →ₗ[ℂ] Matrix (Fin d_out) (Fin d_out) ℂ)
    (E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (d_in ^ n)) (Fin (d_in ^ n)) ℂ)
    (D : Matrix (Fin (d_out ^ n)) (Fin (d_out ^ n)) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hM : IsCPTP M) (hE : IsCPTP E) (hD : IsCPTP D)
    {C : ℝ} (hC : alphaCPTP d ≤ C) :
    let L_code := D.comp ((tensorPow M n).comp E)
    let g := diamondNorm ((transposeMap d_out).comp M)
    let ε := (1 / 2 : ℝ) * diamondNorm (LinearMap.id - L_code)
    (d : ℝ) * (1 - 2 * C * ε) ≤ g ^ n ∧
    (0 < n → ε < 1 / (2 * C) → 0 < C →
      (Real.log (d : ℝ) / Real.log 2) / (n : ℝ) ≤
        Real.log g / Real.log 2 +
        (1 / (n : ℝ)) * (Real.log (1 / (1 - 2 * C * ε)) / Real.log 2)) := by
  intro L_code g ε
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hL_cptp : IsCPTP L_code := comp_isCPTP hD (comp_isCPTP (tensorPow_isCPTP hM n) hE)
  have hTM_hp : IsHermiticityPreserving ((transposeMap d_out).comp M) :=
    comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d_out)
      (isHermiticityPreserving_of_isCompletelyPositive hM.1)
  have hE_hp : IsHermiticityPreserving E := isHermiticityPreserving_of_isCompletelyPositive hE.1
  -- Step 1: ‖Θ_d ∘ L_code‖_◇ ≤ g^n via sandwich factorization
  have hcode_le : diamondNorm ((transposeMap d).comp L_code) ≤ g ^ n := by
    have hfact : (transposeMap d).comp L_code =
        ((((transposeMap d).comp D).comp (transposeMap (d_out ^ n))).comp
          (tensorPow ((transposeMap d_out).comp M) n)).comp E := by
      ext Z i j
      have h4 : transposeMap (d_out ^ n) (tensorPow M n (E Z)) =
          tensorPow ((transposeMap d_out).comp M) n (E Z) := by
        have := LinearMap.congr_fun (transposeMap_comp_tensorPow M n) (E Z)
        simpa [LinearMap.comp_apply] using this
      simp only [L_code, LinearMap.comp_apply, transposeMap_apply]
      rw [← h4]; simp [transposeMap_apply]
    rw [hfact]
    have hD_sand : IsCPTP (((transposeMap d).comp D).comp (transposeMap (d_out ^ n))) :=
      transpose_conj_isCPTP hD
    have hD_sand_hp : IsHermiticityPreserving
        (((transposeMap d).comp D).comp (transposeMap (d_out ^ n))) :=
      isHermiticityPreserving_of_isCompletelyPositive hD_sand.1
    have hpow_hp : IsHermiticityPreserving (tensorPow ((transposeMap d_out).comp M) n) :=
      tensorPow_isHermiticityPreserving hTM_hp n
    have h1 := diamondNorm_comp_le hd1 (Nat.one_le_pow n d_in hd_in)
      (comp_isHermiticityPreserving hD_sand_hp hpow_hp) hE_hp
    have h2 := diamondNorm_comp_le (Nat.one_le_pow n d_in hd_in) (Nat.one_le_pow n d_out hd_out)
      hD_sand_hp hpow_hp
    have hE1 : diamondNorm E = 1 := diamondNorm_eq_one_of_isCPTP hd1 hE
    have hD1 : diamondNorm (((transposeMap d).comp D).comp (transposeMap (d_out ^ n))) = 1 :=
      diamondNorm_eq_one_of_isCPTP (Nat.one_le_pow n d_out hd_out) hD_sand
    have hpow := diamondNorm_tensorPow_le hd_in hd_out hTM_hp n
    rw [hE1, mul_one] at h1
    rw [hD1, one_mul] at h2
    exact h1.trans (h2.trans hpow)
  -- Step 2: ‖Θ_d ∘ (id - L_code)‖_◇ ≤ C d ‖id - L_code‖_◇ = 2 C d ε
  have hpert_le : diamondNorm ((transposeMap d).comp (LinearMap.id - L_code)) ≤
      2 * C * (d : ℝ) * ε := by
    by_cases hId : L_code = LinearMap.id
    · have h0 : LinearMap.id - L_code = 0 := by rw [hId, sub_self]
      have hdn0 : diamondNorm (0 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) = 0 := by
        rw [diamondNorm]
        have hset : {r : ℝ | ∃ (m : ℕ) (_ : 1 ≤ m) (Z : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ),
            traceNorm Z = 1 ∧ r = traceNorm (ampliate (0 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
              Matrix (Fin d) (Fin d) ℂ) m Z)} = {0} := by
          ext r; constructor
          · rintro ⟨m, _, Z, _, rfl⟩
            have hz : ampliate (0 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) m Z = 0 := by
              ext ⟨i, j⟩ ⟨k, l⟩; simp [ampliate_apply]
            rw [hz, traceNorm_zero]; rfl
          · intro hr; rw [Set.mem_singleton_iff] at hr; subst hr
            let E0 : Matrix (Fin d × Fin 1) (Fin d × Fin 1) ℂ :=
              pureState (fun p => if p = (⟨0, hd1⟩, ⟨0, by omega⟩) then 1 else 0)
            refine ⟨1, le_rfl, E0, ?_, ?_⟩
            · rw [traceNorm_pureState]; simp [vecNorm_sq, apply_ite norm]
            · have hz : ampliate (0 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) 1 E0 = 0 := by
                ext ⟨i, j⟩ ⟨k, l⟩; simp [ampliate_apply]
              rw [hz, traceNorm_zero]
        rw [hset, csSup_singleton]
      simp only [ε, h0, LinearMap.comp_zero, hdn0, mul_zero, le_refl]
    · have hratio : transpositionRatio (LinearMap.id - L_code) ≤ alphaCPTP d := by
        rw [alphaCPTP]
        refine le_csSup ?_ ⟨L_code, hL_cptp, hId, rfl⟩
        refine ⟨1, ?_⟩
        rintro _ ⟨T, hT, hTne, rfl⟩
        exact transpositionRatio_le_one hd1 (id_sub_isHPTA_of_isCPTP hT).1
          (sub_ne_zero.mpr (Ne.symm hTne))
      have hratio_C : transpositionRatio (LinearMap.id - L_code) ≤ C := hratio.trans hC
      have hdn_pos : 0 < diamondNorm (LinearMap.id - L_code) :=
        diamondNorm_pos_of_ne_zero hd1 (id_sub_isHPTA_of_isCPTP hL_cptp).1
          (sub_ne_zero.mpr (Ne.symm hId))
      rw [transpositionRatio, div_le_iff₀ (mul_pos hd_pos hdn_pos)] at hratio_C
      simp only [ε]; linarith
  -- Step 3: Reverse triangle inequality d = ‖Θ_d‖_◇ ≤ ‖Θ_d ∘ L_code‖_◇ + ‖Θ_d ∘ (id - L_code)‖_◇
  have hmain : (d : ℝ) * (1 - 2 * C * ε) ≤ g ^ n := by
    have hdecomp : transposeMap d =
        (transposeMap d).comp L_code + (transposeMap d).comp (LinearMap.id - L_code) := by
      ext Z i j; simp [LinearMap.comp_apply, transposeMap_apply]
    have htri : diamondNorm (transposeMap d) ≤
        diamondNorm ((transposeMap d).comp L_code) +
        diamondNorm ((transposeMap d).comp (LinearMap.id - L_code)) := by
      conv_lhs => rw [hdecomp]
      exact diamondNorm_add_le hd1
        (comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d)
          (isHermiticityPreserving_of_isCompletelyPositive hL_cptp.1))
        (comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d)
          (id_sub_isHPTA_of_isCPTP hL_cptp).1)
    rw [diamondNorm_transposeMap hd1] at htri
    linarith
  refine ⟨hmain, fun hn hε hC_pos => ?_⟩
  have h1m_pos : 0 < 1 - 2 * C * ε := by
    have := (lt_div_iff₀ (by linarith : 0 < 2 * C)).mp hε
    linarith
  have hgn_pos : 0 < g ^ n := lt_of_lt_of_le (mul_pos hd_pos h1m_pos) hmain
  have hg_pos : 0 < g := by
    by_contra hle; push Not at hle
    have hg0 : g = 0 := le_antisymm hle (diamondNorm_nonneg hd_in hTM_hp)
    rw [hg0, zero_pow (Nat.pos_iff_ne_zero.mp hn)] at hgn_pos
    exact lt_irrefl 0 hgn_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_le : Real.log ((d : ℝ) * (1 - 2 * C * ε)) ≤ Real.log (g ^ n) :=
    Real.log_le_log (mul_pos hd_pos h1m_pos) hmain
  rw [Real.log_mul hd_pos.ne' h1m_pos.ne', Real.log_pow] at hlog_le
  have hlog_inv : Real.log (1 / (1 - 2 * C * ε)) = -Real.log (1 - 2 * C * ε) := by
    rw [one_div, Real.log_inv]
  rw [hlog_inv]
  have hstep : Real.log (d : ℝ) / (n : ℝ) ≤
      Real.log g + (1 / (n : ℝ)) * (-Real.log (1 - 2 * C * ε)) := by
    rw [div_le_iff₀ hn_pos]
    have : (Real.log g + 1 / (n : ℝ) * -Real.log (1 - 2 * C * ε)) * (n : ℝ) =
        (n : ℝ) * Real.log g - Real.log (1 - 2 * C * ε) := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hdiv := div_le_div_of_nonneg_right hstep hlog2_pos.le
  have h1 : Real.log (d : ℝ) / (n : ℝ) / Real.log 2 = (Real.log (d : ℝ) / Real.log 2) / (n : ℝ) := by
    ring
  have h2 : (Real.log g + 1 / (n : ℝ) * -Real.log (1 - 2 * C * ε)) / Real.log 2 =
      Real.log g / Real.log 2 + 1 / (n : ℝ) * (-Real.log (1 - 2 * C * ε) / Real.log 2) := by
    ring
  linarith

/-- Uniform threshold bracket from Corollary 1.1 (`cor:converse`):
`2500 / 3289 ≤ 1 / (2 α_CPTP^*) ≤ π / 4`. -/
theorem holevo_werner_threshold_bracket :
    (2500 / 3289 : ℝ) ≤ 1 / (2 * alphaCPTPStar) ∧
    1 / (2 * alphaCPTPStar) ≤ Real.pi / 4 := by
  have hlow : 2 / Real.pi ≤ alphaCPTPStar := by
    rw [← sSup_kVal_eq_two_div_pi, alphaCPTPStar]
    have hne : {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = kVal d}.Nonempty := ⟨kVal 2, 2, le_rfl, rfl⟩
    have hbdd : BddAbove {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = alphaCPTP d} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨d, hd, rfl⟩
      rw [alphaCPTP_eq_betaOne hd]
      have h1 := (alphaCPTP_le_alphaHPTA hd).trans_eq (alphaHPTA_eq_beta hd)
      rw [alphaCPTP_eq_betaOne hd] at h1
      have h2 := beta_lt_3289_div_5000 hd
      linarith
    refine csSup_le hne ?_
    rintro _ ⟨d, hd, rfl⟩
    have h1 : kVal d ≤ alphaCPTP d := by
      rw [← alphaUnitary_eq_kVal hd]; exact alphaUnitary_le_alphaCPTP hd
    exact h1.trans (le_csSup hbdd ⟨d, hd, rfl⟩)
  have hup : alphaCPTPStar ≤ 3289 / 5000 := by
    rw [alphaCPTPStar]
    have hne : {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = alphaCPTP d}.Nonempty := ⟨alphaCPTP 2, 2, le_rfl, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨d, hd, rfl⟩
    have h1 := (alphaCPTP_le_alphaHPTA hd).trans_eq (alphaHPTA_eq_beta hd)
    exact h1.trans (beta_lt_3289_div_5000 hd).le
  have hpos : 0 < alphaCPTPStar := lt_of_lt_of_le (div_pos (by norm_num) Real.pi_pos) hlow
  constructor
  · have : (2500 / 3289 : ℝ) = 1 / (2 * (3289 / 5000 : ℝ)) := by norm_num
    rw [this]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · have : Real.pi / 4 = 1 / (2 * (2 / Real.pi)) := by field_simp [Real.pi_pos.ne']; ring
    rw [this]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Remark 8.1 (`rem:hw`)**: Direct swap-test converse `d (1 - ε) ≤ g^n` for every `ε < 1`,
removing the error threshold completely without invoking `α_CPTP^*`. -/
theorem holevo_werner_direct_swap_converse {d d_in d_out n : ℕ}
    (hd : 2 ≤ d) (hd_in : 1 ≤ d_in) (hd_out : 1 ≤ d_out)
    (M : Matrix (Fin d_in) (Fin d_in) ℂ →ₗ[ℂ] Matrix (Fin d_out) (Fin d_out) ℂ)
    (E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (d_in ^ n)) (Fin (d_in ^ n)) ℂ)
    (D : Matrix (Fin (d_out ^ n)) (Fin (d_out ^ n)) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hM : IsCPTP M) (hE : IsCPTP E) (hD : IsCPTP D) :
    let L_code := D.comp ((tensorPow M n).comp E)
    let g := diamondNorm ((transposeMap d_out).comp M)
    let ε := (1 / 2 : ℝ) * diamondNorm (LinearMap.id - L_code)
    (d : ℝ) * (1 - ε) ≤ g ^ n := by
  intro L_code g ε
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hL_cptp : IsCPTP L_code := comp_isCPTP hD (comp_isCPTP (tensorPow_isCPTP hM n) hE)
  have hTM_hp : IsHermiticityPreserving ((transposeMap d_out).comp M) :=
    comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d_out)
      (isHermiticityPreserving_of_isCompletelyPositive hM.1)
  have hE_hp : IsHermiticityPreserving E := isHermiticityPreserving_of_isCompletelyPositive hE.1
  let Ω := maxEntangled d
  let σ := ampliate L_code d Ω
  have hΩ_psd : Ω.PosSemidef := pureState_posSemidef (maxEntangledVec d)
  have hΩ_tn : traceNorm Ω = 1 := by
    rw [show Ω = pureState (maxEntangledVec d) from rfl, traceNorm_pureState,
      vecNorm_maxEntangledVec hd1]
    norm_num
  have hΩ_tr : Ω.trace = 1 := by
    rw [show Ω = pureState (maxEntangledVec d) from rfl, trace_pureState,
      vecNorm_maxEntangledVec hd1]
    norm_num
  have hΩ_le1 : Ω ≤ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
    have hop1 : opNorm Ω ≤ 1 := by
      exact (hsNorm_le_traceNorm Ω).trans_eq hΩ_tn |>.trans' (by
        refine opNorm_le_bound Ω (hsNorm_nonneg Ω) fun x => ?_
        have h1 : vecNorm (Ω *ᵥ x) ^ 2 ≤ hsNorm Ω ^ 2 * vecNorm x ^ 2 := by
          rw [vecNorm_sq, hsNorm_sq, vecNorm_sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct]
          have hcs := norm_sum_le (Finset.univ : Finset (Fin d × Fin d)) (fun j => Ω i j * x j)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
          have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖Ω i j‖) (fun j => ‖x j‖)
          have hnorm : ∑ j, ‖Ω i j * x j‖ = ∑ j, ‖Ω i j‖ * ‖x j‖ := by
            refine Finset.sum_congr rfl fun j _ => norm_mul _ _
          rw [hnorm] at hsq
          exact hsq.trans hcs2
        nlinarith [vecNorm_nonneg (Ω *ᵥ x), mul_nonneg (hsNorm_nonneg Ω) (vecNorm_nonneg x)])
    simpa using (opNorm_le_iff_of_posSemidef hΩ_psd zero_le_one).mp hop1
  have hσ_tr : σ.trace = 1 := by
    have h1 : (ampliate (LinearMap.id - L_code) d Ω).trace = 0 := by
      have hHPTA := id_sub_isHPTA_of_isCPTP hL_cptp
      rw [← trace_partialTrace₁, partialTrace₁_ampliate_of_isTraceAnnihilating hHPTA.2,
        Matrix.trace_zero]
    have h2 : ampliate (LinearMap.id - L_code) d Ω = Ω - σ := by
      ext ⟨i, j⟩ ⟨k, l⟩; simp [ampliate_apply, σ]
    rw [h2, Matrix.trace_sub, sub_eq_zero] at h1
    rw [← h1, hΩ_tr]
  -- Tr(Ω (Ω - σ)) ≤ ε since Tr(Ω - σ) = 0 and ‖Ω - σ‖₁ ≤ 2 ε
  have htr_Ωσ : 1 - ε ≤ (Ω * σ).trace.re := by
    let Δ := Ω - σ
    have hΔ_herm : Δ.IsHermitian :=
      hΩ_psd.isHermitian.sub (hL_cptp.1 d Ω hΩ_psd).isHermitian
    have hΔ_tr : Δ.trace = 0 := by rw [Matrix.trace_sub, hΩ_tr, hσ_tr, sub_self]
    have hΔ_tn : traceNorm Δ ≤ 2 * ε := by
      have h1 : Δ = ampliate (LinearMap.id - L_code) d Ω := by
        ext ⟨i, j⟩ ⟨k, l⟩; simp [Δ, σ, ampliate_apply]
      rw [h1]
      have h2 := traceNorm_ampliate_le_diamondNorm hd1 hd1 (id_sub_isHPTA_of_isCPTP hL_cptp).1 Ω
      rw [hΩ_tn, mul_one] at h2
      simp only [ε]; linarith
    have hpos_tr : (posPartMat Δ).trace.re ≤ ε := by
      have hsub : (posPartMat Δ).trace - (negPartMat Δ).trace = 0 := by
        rw [← Matrix.trace_sub, posPartMat_sub_negPartMat hΔ_herm, hΔ_tr]
      have hadd : (posPartMat Δ).trace.re + (negPartMat Δ).trace.re = traceNorm Δ := by
        rw [traceNorm, ← posPartMat_add_negPartMat hΔ_herm, Matrix.trace_add, Complex.add_re]
      have hre := congrArg Complex.re hsub
      rw [Complex.sub_re, Complex.zero_re] at hre
      linarith
    have hΔ_le_pos : Δ ≤ posPartMat Δ := by
      rw [Matrix.le_iff]
      have heq : posPartMat Δ - Δ = negPartMat Δ := by
        conv_lhs => arg 2; rw [← posPartMat_sub_negPartMat hΔ_herm]
        abel
      rw [heq]; exact negPartMat_posSemidef hΔ_herm
    have hΩΔ : (Ω * Δ).trace.re ≤ ε := by
      have h1 := trace_re_mul_le_of_le hΩ_psd hΔ_le_pos
      have h2 := trace_re_mul_le_of_le (posPartMat_posSemidef hΔ_herm) hΩ_le1
      rw [Matrix.mul_one, Matrix.trace_mul_comm] at h2
      linarith
    have hΩsq : (Ω * Ω).trace.re = 1 := by
      have h1 : Ω * Ω = Ω := by
        have hnorm : star (maxEntangledVec d) ⬝ᵥ maxEntangledVec d = 1 := by
          rw [star_dotProduct_self_eq_vecNorm_sq, vecNorm_maxEntangledVec hd1]; norm_num
        change pureState (maxEntangledVec d) * pureState (maxEntangledVec d) =
          pureState (maxEntangledVec d)
        ext i j
        simp only [pureState, ketBra, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
        have hsum : ∑ k : Fin d × Fin d,
            maxEntangledVec d i * star (maxEntangledVec d k) *
              (maxEntangledVec d k * star (maxEntangledVec d j)) =
            maxEntangledVec d i * (star (maxEntangledVec d) ⬝ᵥ maxEntangledVec d) *
              star (maxEntangledVec d j) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum, hnorm, mul_one]
      rw [h1, hΩ_tr, Complex.one_re]
    have hsub_tr : (Ω * Δ).trace.re = (Ω * Ω).trace.re - (Ω * σ).trace.re := by
      simp only [Δ, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    linarith
  -- Step 2: d Tr(Ω σ) = Tr(F_sw σ^Γ) ≤ ‖σ^Γ‖₁ ≤ ‖Θ_d ∘ L_code‖_◇ ≤ g^n
  have hswap : (d : ℝ) * (Ω * σ).trace.re ≤ traceNorm (partialTranspose σ) := by
    have hpt := partialTranspose_swapMat hd1
    have h1 : (swapMat d * partialTranspose σ).trace = (d : ℂ) * (Ω * σ).trace := by
      rw [Matrix.trace_mul_comm, trace_partialTranspose_mul, Matrix.trace_mul_comm, hpt,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      push_cast; rfl
    have h2 := trace_re_mul_le_opNorm_mul_traceNorm (swapMat d) (partialTranspose σ)
    have hop : opNorm (swapMat d) ≤ 1 := opNorm_unitary_le (swapMat_mem_unitaryGroup d)
    have h3 : (swapMat d * partialTranspose σ).trace.re ≤ traceNorm (partialTranspose σ) :=
      h2.trans ((mul_le_mul_of_nonneg_right hop (traceNorm_nonneg _)).trans_eq (one_mul _))
    rw [h1, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h3
    exact h3
  have hpt_le_code : traceNorm (partialTranspose σ) ≤ diamondNorm ((transposeMap d).comp L_code) := by
    have h1 : partialTranspose σ = ampliate ((transposeMap d).comp L_code) d Ω := by
      rw [ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap]
    rw [h1]
    have h2 := traceNorm_ampliate_le_diamondNorm hd1 hd1
      (comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d)
        (isHermiticityPreserving_of_isCompletelyPositive hL_cptp.1)) Ω
    rwa [hΩ_tn, mul_one] at h2
  -- Reuse the same sandwich bound ‖Θ_d ∘ L_code‖_◇ ≤ g^n
  have hcode_le : diamondNorm ((transposeMap d).comp L_code) ≤ g ^ n := by
    have hfact : (transposeMap d).comp L_code =
        ((((transposeMap d).comp D).comp (transposeMap (d_out ^ n))).comp
          (tensorPow ((transposeMap d_out).comp M) n)).comp E := by
      ext Z i j
      have h4 : transposeMap (d_out ^ n) (tensorPow M n (E Z)) =
          tensorPow ((transposeMap d_out).comp M) n (E Z) := by
        have := LinearMap.congr_fun (transposeMap_comp_tensorPow M n) (E Z)
        simpa [LinearMap.comp_apply] using this
      simp only [L_code, LinearMap.comp_apply, transposeMap_apply]
      rw [← h4]; simp [transposeMap_apply]
    rw [hfact]
    have hD_sand : IsCPTP (((transposeMap d).comp D).comp (transposeMap (d_out ^ n))) :=
      transpose_conj_isCPTP hD
    have hD_sand_hp : IsHermiticityPreserving
        (((transposeMap d).comp D).comp (transposeMap (d_out ^ n))) :=
      isHermiticityPreserving_of_isCompletelyPositive hD_sand.1
    have hpow_hp : IsHermiticityPreserving (tensorPow ((transposeMap d_out).comp M) n) :=
      tensorPow_isHermiticityPreserving hTM_hp n
    have h1 := diamondNorm_comp_le hd1 (Nat.one_le_pow n d_in hd_in)
      (comp_isHermiticityPreserving hD_sand_hp hpow_hp) hE_hp
    have h2 := diamondNorm_comp_le (Nat.one_le_pow n d_in hd_in) (Nat.one_le_pow n d_out hd_out)
      hD_sand_hp hpow_hp
    have hE1 : diamondNorm E = 1 := diamondNorm_eq_one_of_isCPTP hd1 hE
    have hD1 : diamondNorm (((transposeMap d).comp D).comp (transposeMap (d_out ^ n))) = 1 :=
      diamondNorm_eq_one_of_isCPTP (Nat.one_le_pow n d_out hd_out) hD_sand
    have hpow := diamondNorm_tensorPow_le hd_in hd_out hTM_hp n
    rw [hE1, mul_one] at h1
    rw [hD1, one_mul] at h2
    exact h1.trans (h2.trans hpow)
  have hmul := mul_le_mul_of_nonneg_left htr_Ωσ hd_pos.le
  linarith

/-- Negativity `N(ρ) = (‖ρ^Γ‖₁ - 1) / 2`. -/
noncomputable def negativity {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  (traceNorm (partialTranspose ρ) - 1) / 2

/-- Logarithmic negativity `E_N(ρ) = log₂ ‖ρ^Γ‖₁ = log ‖ρ^Γ‖₁ / log 2`. -/
noncomputable def logNegativity {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  Real.log (traceNorm (partialTranspose ρ)) / Real.log 2

/-- **Corollary 1.2 (`cor:neg`)**: Shared-marginal negativity and logarithmic negativity
continuity for states sharing the same marginal on EITHER subsystem. -/
theorem shared_marginal_negativity_continuity {d : ℕ} (hd : 2 ≤ d)
    {ρ₁ ρ₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₁_tr : ρ₁.trace = 1)
    (hρ₂ : ρ₂.PosSemidef) (hρ₂_tr : ρ₂.trace = 1)
    (hmarg : partialTrace₁ ρ₁ = partialTrace₁ ρ₂ ∨ partialTrace₂ ρ₁ = partialTrace₂ ρ₂)
    {C : ℝ} (hC : beta d ≤ C) :
    let Z := ρ₁ - ρ₂
    let rΓ : ℕ := (partialTranspose Z).rank
    let L := min (C * (d : ℝ)) (Real.sqrt ((rΓ : ℝ) / 2))
    |traceNorm (partialTranspose ρ₁) - traceNorm (partialTranspose ρ₂)| ≤
      traceNorm (partialTranspose Z) ∧
    traceNorm (partialTranspose Z) ≤ L * traceNorm Z ∧
    |negativity ρ₁ - negativity ρ₂| ≤ (1 / 2 : ℝ) * L * traceNorm Z ∧
    |logNegativity ρ₁ - logNegativity ρ₂| ≤ (1 / Real.log 2) * L * traceNorm Z := by
  intro Z rΓ L
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_herm : Z.IsHermitian := hρ₁.isHermitian.sub hρ₂.isHermitian
  have hZ_tr : Z.trace = 0 := by simp [Z, Matrix.trace_sub, hρ₁_tr, hρ₂_tr]
  -- 1. Reverse triangle inequality
  have hrev : |traceNorm (partialTranspose ρ₁) - traceNorm (partialTranspose ρ₂)| ≤
      traceNorm (partialTranspose Z) := by
    rw [show partialTranspose Z = partialTranspose ρ₁ - partialTranspose ρ₂ from
      partialTranspose_sub ρ₁ ρ₂]
    exact abs_traceNorm_sub_traceNorm_le _ _
  -- 2. Shared-marginal β(d) bound (for either subsystem!)
  have hbeta_bd : traceNorm (partialTranspose Z) ≤ C * (d : ℝ) * traceNorm Z := by
    have hZ_beta : traceNorm (partialTranspose Z) ≤ (d : ℝ) * beta d * traceNorm Z := by
      rcases hmarg with hm1 | hm2
      · have htr1 : partialTrace₁ Z = 0 := by
          simp [Z, partialTrace₁_sub, hm1]
        exact traceNorm_partialTranspose_le_beta hd hZ_herm htr1
      · let Zs := swapFactors Z
        have hZs_herm : Zs.IsHermitian := by
          ext ⟨a, b⟩ ⟨c, e⟩
          have h := congrFun (congrFun hZ_herm.eq (b, a)) (e, c)
          simpa [Zs, swapFactors, Matrix.conjTranspose_apply] using h
        have hZs_tr1 : partialTrace₁ Zs = 0 := by
          rw [partialTrace₁_swapFactors]
          ext a b
          simp only [Z, partialTrace₂_apply, Matrix.sub_apply, Matrix.zero_apply,
            Finset.sum_sub_distrib]
          have h := congrFun (congrFun hm2 a) b
          simp only [partialTrace₂_apply] at h
          exact sub_eq_zero.mpr h
        have h1 := traceNorm_partialTranspose_le_beta hd hZs_herm hZs_tr1
        rwa [traceNorm_partialTranspose_swapFactors, traceNorm_swapFactors] at h1
    have htn_nn : 0 ≤ traceNorm Z := traceNorm_nonneg Z
    nlinarith [mul_nonneg hd_pos.le htn_nn]
  -- 3. Rank bound: ‖Z^Γ‖₁ ≤ √rΓ ‖Z^Γ‖₂ = √rΓ ‖Z‖₂ ≤ √(rΓ / 2) ‖Z‖₁
  have hrank_bd : traceNorm (partialTranspose Z) ≤ Real.sqrt ((rΓ : ℝ) / 2) * traceNorm Z := by
    have h1 : traceNorm (partialTranspose Z) ≤ Real.sqrt (rΓ : ℝ) * hsNorm (partialTranspose Z) :=
      traceNorm_le_sqrt_rank_mul_hsNorm (partialTranspose Z)
    rw [hsNorm_partialTranspose] at h1
    have h2 : hsNorm Z ^ 2 ≤ traceNorm Z ^ 2 / 2 :=
      hsNorm_sq_le_half_traceNorm_sq_of_trace_zero hZ_herm hZ_tr
    have h3 : hsNorm Z ≤ traceNorm Z / Real.sqrt 2 := by
      have hsq : hsNorm Z ^ 2 ≤ (traceNorm Z / Real.sqrt 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact h2
      have hnn1 := hsNorm_nonneg Z
      have hnn2 : 0 ≤ traceNorm Z / Real.sqrt 2 :=
        div_nonneg (traceNorm_nonneg Z) (Real.sqrt_nonneg 2)
      nlinarith
    calc traceNorm (partialTranspose Z)
        ≤ Real.sqrt (rΓ : ℝ) * hsNorm Z := h1
      _ ≤ Real.sqrt (rΓ : ℝ) * (traceNorm Z / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = Real.sqrt ((rΓ : ℝ) / 2) * traceNorm Z := by
          rw [Real.sqrt_div (Nat.cast_nonneg rΓ)]; ring
  have hmin_bd : traceNorm (partialTranspose Z) ≤ L * traceNorm Z := by
    simp only [L]
    rcases le_total (C * (d : ℝ)) (Real.sqrt ((rΓ : ℝ) / 2)) with hle | hge
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hge]
  -- 4. Negativity Lipschitz bound (factor 1/2)
  have hneg_bd : |negativity ρ₁ - negativity ρ₂| ≤ (1 / 2 : ℝ) * L * traceNorm Z := by
    have heq : negativity ρ₁ - negativity ρ₂ =
        (1 / 2 : ℝ) * (traceNorm (partialTranspose ρ₁) - traceNorm (partialTranspose ρ₂)) := by
      simp only [negativity]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hrev.trans hmin_bd]
  -- 5. Logarithmic negativity Lipschitz bound (factor 1 / log 2), using ‖ρ^Γ‖₁ ≥ 1
  have htn_ge_one : ∀ {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ},
      ρ.trace = 1 → 1 ≤ traceNorm (partialTranspose ρ) := by
    intro ρ htr
    have : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have hpt_tr : (partialTranspose ρ).trace = 1 := by
      have : (partialTranspose ρ).trace = ρ.trace := by
        simp only [Matrix.trace, Matrix.diag]
        refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => rfl
      rw [this, htr]
    have h1 := norm_trace_mul_le (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (partialTranspose ρ)
    rw [Matrix.one_mul, hpt_tr, norm_one, opNorm_one, one_mul] at h1
    exact h1
  have hlog_bd : |logNegativity ρ₁ - logNegativity ρ₂| ≤ (1 / Real.log 2) * L * traceNorm Z := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 1 ≤ traceNorm (partialTranspose ρ₁) := htn_ge_one hρ₁_tr
    have h2 : 1 ≤ traceNorm (partialTranspose ρ₂) := htn_ge_one hρ₂_tr
    have habs_log : |Real.log (traceNorm (partialTranspose ρ₁)) -
        Real.log (traceNorm (partialTranspose ρ₂))| ≤
        |traceNorm (partialTranspose ρ₁) - traceNorm (partialTranspose ρ₂)| := by
      have hle_case : ∀ {x y : ℝ}, 1 ≤ x → x ≤ y → Real.log y - Real.log x ≤ y - x := by
        intro x y hx hxy
        have hx_pos : 0 < x := by linarith
        have hy_pos : 0 < y := by linarith
        rw [← Real.log_div hy_pos.ne' hx_pos.ne']
        have hstep1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
        have hstep2 : y / x - 1 ≤ y - x := by
          have : (y - x) - (y / x - 1) = (y - x) * (x - 1) / x := by
            field_simp [hx_pos.ne']
          have hnn : 0 ≤ (y - x) * (x - 1) / x :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) hx_pos.le
          linarith
        exact hstep1.trans hstep2
      rcases le_total (traceNorm (partialTranspose ρ₁)) (traceNorm (partialTranspose ρ₂)) with hle | hge
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hle)),
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub]
        exact hle_case h1 hle
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hge)),
          abs_of_nonneg (sub_nonneg.mpr hge)]
        exact hle_case h2 hge
    have heq : logNegativity ρ₁ - logNegativity ρ₂ =
        (1 / Real.log 2) * (Real.log (traceNorm (partialTranspose ρ₁)) -
          Real.log (traceNorm (partialTranspose ρ₂))) := by
      simp only [logNegativity]; ring
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hlog2_pos.le)]
    have htot := habs_log.trans (hrev.trans hmin_bd)
    calc (1 / Real.log 2) * |Real.log (traceNorm (partialTranspose ρ₁)) -
          Real.log (traceNorm (partialTranspose ρ₂))|
        ≤ (1 / Real.log 2) * (L * traceNorm Z) :=
          mul_le_mul_of_nonneg_left htot (div_nonneg zero_le_one hlog2_pos.le)
      _ = (1 / Real.log 2) * L * traceNorm Z := by ring
  exact ⟨hrev, hmin_bd, hneg_bd, hlog_bd⟩

/-- **Remark 8.2 (`rem:nomarginal`)**: Necessity of a shared marginal.
In every even dimension `d = 2 m` (`m ≥ 1`), there exist orthogonal pure states `ρ₁, ρ₂`
on `ℂ^d ⊗ ℂ^d` whose difference `Z = ρ₁ - ρ₂` saturates `‖Z^Γ‖₁ / ‖Z‖₁ = d / √2`. -/
theorem necessity_of_shared_marginal (m : ℕ) (hm : 1 ≤ m) :
    let d := 2 * m
    ∃ (ρ₁ ρ₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
      ρ₁.PosSemidef ∧ ρ₁.trace = 1 ∧ ρ₂.PosSemidef ∧ ρ₂.trace = 1 ∧
      traceNorm (ρ₁ - ρ₂) = 2 ∧
      traceNorm (partialTranspose (ρ₁ - ρ₂)) / traceNorm (ρ₁ - ρ₂) =
        (d : ℝ) / Real.sqrt 2 := by
  intro d
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let astar : ℝ := Real.sqrt ((1 + 1 / Real.sqrt 2) / 2)
  let bstar : ℝ := Real.sqrt ((1 - 1 / Real.sqrt 2) / 2)
  have ha_sq : astar ^ 2 = (1 + 1 / Real.sqrt 2) / 2 :=
    Real.sq_sqrt (by positivity)
  have hb_sq : bstar ^ 2 = (1 - 1 / Real.sqrt 2) / 2 := by
    refine Real.sq_sqrt ?_
    have h1 : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hsqrt2_pos]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hab_sum : astar ^ 2 + bstar ^ 2 = 1 := by linarith
  have hab_diff : astar ^ 2 - bstar ^ 2 = 1 / Real.sqrt 2 := by linarith
  have hab_prod : 2 * astar * bstar = 1 / Real.sqrt 2 := by
    have hprod_sq : (2 * astar * bstar) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      have h1 : (2 * astar * bstar) ^ 2 = 4 * astar ^ 2 * bstar ^ 2 := by ring
      rw [h1, ha_sq, hb_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hsqrt2_pos.ne']
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linear_combination (2 : ℝ) * h2
    have hnn1 : 0 ≤ 2 * astar * bstar := by positivity
    have hnn2 : 0 ≤ 1 / Real.sqrt 2 := by positivity
    nlinarith
  -- Define orthogonal unit vectors ψ₁, ψ₂ on Fin d × Fin d via finProdFinEquiv : Fin 2 × Fin m ≃ Fin (2 * m)
  let e : Fin 2 × Fin m ≃ Fin d := finProdFinEquiv
  let q1 : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 0) then (astar : ℂ) else if p = (1, 1) then (bstar : ℂ) else 0
  let q2 : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 0) then (bstar : ℂ) else if p = (1, 1) then -(astar : ℂ) else 0
  let ψ1 : Fin d × Fin d → ℂ := fun (i, j) =>
    let p1 := e.symm i
    let p2 := e.symm j
    q1 (p1.1, p2.1) * maxEntangledVec m (p1.2, p2.2)
  let ψ2 : Fin d × Fin d → ℂ := fun (i, j) =>
    let p1 := e.symm i
    let p2 := e.symm j
    q2 (p1.1, p2.1) * maxEntangledVec m (p1.2, p2.2)
  -- Helper: reindex Fin d × Fin d by (e × e)
  let eProd : (Fin 2 × Fin m) × (Fin 2 × Fin m) ≃ Fin d × Fin d := Equiv.prodCongr e e
  have hq1_norm : ∑ p : Fin 2 × Fin 2, ‖q1 p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [q1, Complex.norm_real, Real.norm_eq_abs, sq_abs, hab_sum]
  have hq2_norm : ∑ p : Fin 2 × Fin 2, ‖q2 p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [q2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith
  have hq_orth : ∑ p : Fin 2 × Fin 2, star (q1 p) * q2 p = 0 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [q1, q2]; ring
  have hψ1_norm : vecNorm ψ1 = 1 := by
    have hsq : vecNorm ψ1 ^ 2 = 1 := by
      rw [vecNorm_sq, ← Equiv.sum_comp eProd]
      simp only [Fintype.sum_prod_type, eProd, Equiv.prodCongr_apply, Prod.map_apply, ψ1,
        Equiv.symm_apply_apply, norm_mul, mul_pow]
      have hfactor : (∑ a₁ : Fin 2, ∑ u₁ : Fin m, ∑ a₂ : Fin 2, ∑ u₂ : Fin m,
          ‖q1 (a₁, a₂)‖ ^ 2 * ‖maxEntangledVec m (u₁, u₂)‖ ^ 2) =
          (∑ p : Fin 2 × Fin 2, ‖q1 p‖ ^ 2) * (∑ r : Fin m × Fin m, ‖maxEntangledVec m r‖ ^ 2) := by
        calc (∑ a₁ : Fin 2, ∑ u₁ : Fin m, ∑ a₂ : Fin 2, ∑ u₂ : Fin m,
              ‖q1 (a₁, a₂)‖ ^ 2 * ‖maxEntangledVec m (u₁, u₂)‖ ^ 2)
            = ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, ∑ u₁ : Fin m, ∑ u₂ : Fin m,
              ‖q1 (a₁, a₂)‖ ^ 2 * ‖maxEntangledVec m (u₁, u₂)‖ ^ 2 :=
                Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
          _ = (∑ a₁ : Fin 2, ∑ a₂ : Fin 2, ‖q1 (a₁, a₂)‖ ^ 2) *
              (∑ u₁ : Fin m, ∑ u₂ : Fin m, ‖maxEntangledVec m (u₁, u₂)‖ ^ 2) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = (∑ p : Fin 2 × Fin 2, ‖q1 p‖ ^ 2) *
              (∑ r : Fin m × Fin m, ‖maxEntangledVec m r‖ ^ 2) := by
                simp only [Fintype.sum_prod_type]
      rw [hfactor, hq1_norm, ← vecNorm_sq, vecNorm_maxEntangledVec hm]; norm_num
    nlinarith [vecNorm_nonneg ψ1]
  have hψ2_norm : vecNorm ψ2 = 1 := by
    have hsq : vecNorm ψ2 ^ 2 = 1 := by
      rw [vecNorm_sq, ← Equiv.sum_comp eProd]
      simp only [Fintype.sum_prod_type, eProd, Equiv.prodCongr_apply, Prod.map_apply, ψ2,
        Equiv.symm_apply_apply, norm_mul, mul_pow]
      have hfactor : (∑ a₁ : Fin 2, ∑ u₁ : Fin m, ∑ a₂ : Fin 2, ∑ u₂ : Fin m,
          ‖q2 (a₁, a₂)‖ ^ 2 * ‖maxEntangledVec m (u₁, u₂)‖ ^ 2) =
          (∑ p : Fin 2 × Fin 2, ‖q2 p‖ ^ 2) * (∑ r : Fin m × Fin m, ‖maxEntangledVec m r‖ ^ 2) := by
        calc (∑ a₁ : Fin 2, ∑ u₁ : Fin m, ∑ a₂ : Fin 2, ∑ u₂ : Fin m,
              ‖q2 (a₁, a₂)‖ ^ 2 * ‖maxEntangledVec m (u₁, u₂)‖ ^ 2)
            = ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, ∑ u₁ : Fin m, ∑ u₂ : Fin m,
              ‖q2 (a₁, a₂)‖ ^ 2 * ‖maxEntangledVec m (u₁, u₂)‖ ^ 2 :=
                Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
          _ = (∑ a₁ : Fin 2, ∑ a₂ : Fin 2, ‖q2 (a₁, a₂)‖ ^ 2) *
              (∑ u₁ : Fin m, ∑ u₂ : Fin m, ‖maxEntangledVec m (u₁, u₂)‖ ^ 2) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = (∑ p : Fin 2 × Fin 2, ‖q2 p‖ ^ 2) *
              (∑ r : Fin m × Fin m, ‖maxEntangledVec m r‖ ^ 2) := by
                simp only [Fintype.sum_prod_type]
      rw [hfactor, hq2_norm, ← vecNorm_sq, vecNorm_maxEntangledVec hm]; norm_num
    nlinarith [vecNorm_nonneg ψ2]
  have hψ_orth : star ψ1 ⬝ᵥ ψ2 = 0 := by
    rw [dotProduct, ← Equiv.sum_comp eProd]
    simp only [Fintype.sum_prod_type, eProd, Equiv.prodCongr_apply, Prod.map_apply, Pi.star_apply,
      ψ1, ψ2, Equiv.symm_apply_apply, star_mul']
    have hfactor : (∑ a₁ : Fin 2, ∑ u₁ : Fin m, ∑ a₂ : Fin 2, ∑ u₂ : Fin m,
        star (q1 (a₁, a₂)) * star (maxEntangledVec m (u₁, u₂)) *
          (q2 (a₁, a₂) * maxEntangledVec m (u₁, u₂))) =
        (∑ p : Fin 2 × Fin 2, star (q1 p) * q2 p) *
          (∑ r : Fin m × Fin m, star (maxEntangledVec m r) * maxEntangledVec m r) := by
      calc (∑ a₁ : Fin 2, ∑ u₁ : Fin m, ∑ a₂ : Fin 2, ∑ u₂ : Fin m,
            star (q1 (a₁, a₂)) * star (maxEntangledVec m (u₁, u₂)) *
              (q2 (a₁, a₂) * maxEntangledVec m (u₁, u₂)))
          = ∑ a₁ : Fin 2, ∑ u₁ : Fin m, ∑ a₂ : Fin 2, ∑ u₂ : Fin m,
            (star (q1 (a₁, a₂)) * q2 (a₁, a₂)) *
              (star (maxEntangledVec m (u₁, u₂)) * maxEntangledVec m (u₁, u₂)) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, ∑ u₁ : Fin m, ∑ u₂ : Fin m,
            (star (q1 (a₁, a₂)) * q2 (a₁, a₂)) *
              (star (maxEntangledVec m (u₁, u₂)) * maxEntangledVec m (u₁, u₂)) :=
              Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
        _ = (∑ a₁ : Fin 2, ∑ a₂ : Fin 2, star (q1 (a₁, a₂)) * q2 (a₁, a₂)) *
            (∑ u₁ : Fin m, ∑ u₂ : Fin m,
              star (maxEntangledVec m (u₁, u₂)) * maxEntangledVec m (u₁, u₂)) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ p : Fin 2 × Fin 2, star (q1 p) * q2 p) *
            (∑ r : Fin m × Fin m, star (maxEntangledVec m r) * maxEntangledVec m r) := by
              simp only [Fintype.sum_prod_type]
    rw [hfactor, hq_orth, zero_mul]
  let ρ₁ := pureState ψ1
  let ρ₂ := pureState ψ2
  have hZ_tn : traceNorm (ρ₁ - ρ₂) = 2 := by
    have h := traceNorm_pure_sub_pure hψ1_norm hψ2_norm
    rw [hψ_orth, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, mul_one] at h
    exact h
  -- Key calculation: (partialTranspose (ρ₁ - ρ₂))² = (1 / (2 m²)) • 1!
  let W := partialTranspose (ρ₁ - ρ₂)
  have hW_herm : W.IsHermitian :=
    partialTranspose_isHermitian ((pureState_posSemidef ψ1).isHermitian.sub (pureState_posSemidef ψ2).isHermitian)
  have hZ2_sq : ∀ (a₁ b₁ a₂ b₂ : Fin 2),
      ∑ a₃ : Fin 2, ∑ b₃ : Fin 2,
        (q1 (a₃, b₁) * star (q1 (a₁, b₃)) - q2 (a₃, b₁) * star (q2 (a₁, b₃))) *
        (q1 (a₂, b₃) * star (q1 (a₃, b₂)) - q2 (a₂, b₃) * star (q2 (a₃, b₂))) =
      if (a₁, b₁) = (a₂, b₂) then ((1 / 2 : ℝ) : ℂ) else 0 := by
    intro a₁ b₁ a₂ b₂
    have hdiff_c : (astar : ℂ) ^ 2 - (bstar : ℂ) ^ 2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast hab_diff
    have hprod_c : 2 * (astar : ℂ) * (bstar : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast hab_prod
    have h12_c : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h := (congrArg (fun x : ℝ => (x : ℂ)) this)
      simpa using h
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Fin.sum_univ_two, q1, q2] <;>
      first
      | linear_combination
          ((astar : ℂ) ^ 2 - (bstar : ℂ) ^ 2 + ((1 / Real.sqrt 2 : ℝ) : ℂ)) * hdiff_c + h12_c
      | linear_combination
          (2 * (astar : ℂ) * (bstar : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ)) * hprod_c + h12_c
  have hW_sq : Wᴴ * W = (((1 / (2 * (m : ℝ) ^ 2) : ℝ) : ℂ)) •
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
    rw [hW_herm.eq]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rcases hi₁' : e.symm i₁ with ⟨a₁, u₁⟩
    rcases hj₁' : e.symm j₁ with ⟨b₁, v₁⟩
    rcases hi₂' : e.symm i₂ with ⟨a₂, u₂⟩
    rcases hj₂' : e.symm j₂ with ⟨b₂, v₂⟩
    have hi₁ : i₁ = e (a₁, u₁) := by rw [← hi₁', Equiv.apply_symm_apply]
    have hj₁ : j₁ = e (b₁, v₁) := by rw [← hj₁', Equiv.apply_symm_apply]
    have hi₂ : i₂ = e (a₂, u₂) := by rw [← hi₂', Equiv.apply_symm_apply]
    have hj₂ : j₂ = e (b₂, v₂) := by rw [← hj₂', Equiv.apply_symm_apply]
    subst hi₁; subst hj₁; subst hi₂; subst hj₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp eProd]
    simp only [W, ρ₁, ρ₂, partialTranspose_apply, Matrix.sub_apply, pureState, ketBra,
      Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, eProd, Equiv.prodCongr_apply,
      Prod.map_apply, ψ1, ψ2, Equiv.symm_apply_apply, star_mul']
    have hme : ∀ (x y : Fin m), maxEntangledVec m (x, y) =
        if x = y then (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
      intro x y; simp [maxEntangledVec]
    -- Separate the Fin 2 sums and Fin m sums
    have hfactor : ∀ (a₃ b₃ : Fin 2) (u₃ v₃ : Fin m),
        (q1 (a₃, b₁) * maxEntangledVec m (u₃, v₁) * (star (q1 (a₁, b₃)) * star (maxEntangledVec m (u₁, v₃))) -
         q2 (a₃, b₁) * maxEntangledVec m (u₃, v₁) * (star (q2 (a₁, b₃)) * star (maxEntangledVec m (u₁, v₃)))) *
        (q1 (a₂, b₃) * maxEntangledVec m (u₂, v₃) * (star (q1 (a₃, b₂)) * star (maxEntangledVec m (u₃, v₂))) -
         q2 (a₂, b₃) * maxEntangledVec m (u₂, v₃) * (star (q2 (a₃, b₂)) * star (maxEntangledVec m (u₃, v₂)))) =
        ((q1 (a₃, b₁) * star (q1 (a₁, b₃)) - q2 (a₃, b₁) * star (q2 (a₁, b₃))) *
         (q1 (a₂, b₃) * star (q1 (a₃, b₂)) - q2 (a₂, b₃) * star (q2 (a₃, b₂)))) *
        ((maxEntangledVec m (u₃, v₁) * star (maxEntangledVec m (u₁, v₃))) *
         (maxEntangledVec m (u₂, v₃) * star (maxEntangledVec m (u₃, v₂)))) := by
      intros; ring
    simp_rw [hfactor]
    have hsplit : (∑ a₃ : Fin 2, ∑ u₃ : Fin m, ∑ b₃ : Fin 2, ∑ v₃ : Fin m,
        ((q1 (a₃, b₁) * star (q1 (a₁, b₃)) - q2 (a₃, b₁) * star (q2 (a₁, b₃))) *
         (q1 (a₂, b₃) * star (q1 (a₃, b₂)) - q2 (a₂, b₃) * star (q2 (a₃, b₂)))) *
        ((maxEntangledVec m (u₃, v₁) * star (maxEntangledVec m (u₁, v₃))) *
         (maxEntangledVec m (u₂, v₃) * star (maxEntangledVec m (u₃, v₂))))) =
        (∑ a₃ : Fin 2, ∑ b₃ : Fin 2,
          (q1 (a₃, b₁) * star (q1 (a₁, b₃)) - q2 (a₃, b₁) * star (q2 (a₁, b₃))) *
          (q1 (a₂, b₃) * star (q1 (a₃, b₂)) - q2 (a₂, b₃) * star (q2 (a₃, b₂)))) *
        (∑ u₃ : Fin m, ∑ v₃ : Fin m,
          (maxEntangledVec m (u₃, v₁) * star (maxEntangledVec m (u₁, v₃))) *
          (maxEntangledVec m (u₂, v₃) * star (maxEntangledVec m (u₃, v₂)))) := by
      calc _ = ∑ a₃ : Fin 2, ∑ b₃ : Fin 2, ∑ u₃ : Fin m, ∑ v₃ : Fin m,
            ((q1 (a₃, b₁) * star (q1 (a₁, b₃)) - q2 (a₃, b₁) * star (q2 (a₁, b₃))) *
             (q1 (a₂, b₃) * star (q1 (a₃, b₂)) - q2 (a₂, b₃) * star (q2 (a₃, b₂)))) *
            ((maxEntangledVec m (u₃, v₁) * star (maxEntangledVec m (u₁, v₃))) *
             (maxEntangledVec m (u₂, v₃) * star (maxEntangledVec m (u₃, v₂)))) :=
            Finset.sum_congr rfl fun a₃ _ => Finset.sum_comm
        _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsplit, hZ2_sq]
    have hmsum : (∑ u₃ : Fin m, ∑ v₃ : Fin m,
        (maxEntangledVec m (u₃, v₁) * star (maxEntangledVec m (u₁, v₃))) *
        (maxEntangledVec m (u₂, v₃) * star (maxEntangledVec m (u₃, v₂)))) =
        if (u₁, v₁) = (u₂, v₂) then ((((m : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_eq_single v₁ (fun u₃ _ hu3 => by simp [hme, hu3])
        (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single u₁ (fun v₃ _ hv3 => by simp [hme, Ne.symm hv3])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [hme, ↓reduceIte, Complex.star_def, apply_ite (starRingEnd ℂ), Complex.conj_ofReal,
        map_zero]
      by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂ <;> simp [hu, hv, Ne.symm]
      have h4 : (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
          ((Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹) = ((m : ℝ) ^ 2)⁻¹ := by
        have hs := Real.sq_sqrt (Nat.cast_nonneg m)
        field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
        nlinarith
      simpa using congrArg (fun x : ℝ => (x : ℂ)) h4
    rw [hmsum]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq,
      Equiv.apply_eq_iff_eq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂ <;>
      simp [ha, hb, hu, hv]
    field_simp [hm_pos.ne']
  have habs_W : absMat W = (((1 / ((m : ℝ) * Real.sqrt 2) : ℝ) : ℂ)) •
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
    have hpsd : ((((1 / ((m : ℝ) * Real.sqrt 2) : ℝ) : ℂ)) •
        (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by exact_mod_cast (show 0 ≤ 1 / ((m : ℝ) * Real.sqrt 2) by positivity))
    refine sqrtMat_unique hpsd ?_
    rw [hW_sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    congr 1
    have hsq : (1 / ((m : ℝ) * Real.sqrt 2)) * (1 / ((m : ℝ) * Real.sqrt 2)) =
        1 / (2 * (m : ℝ) ^ 2) := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp [hm_pos.ne', hsqrt2_pos.ne']
      linarith
    exact_mod_cast hsq
  have hW_tn : traceNorm W = (2 * (m : ℝ)) / Real.sqrt 2 * 2 := by
    rw [traceNorm, habs_W, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_prod,
      Fintype.card_fin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.natCast_re]
    simp only [d, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm_pos.ne', hsqrt2_pos.ne']
  refine ⟨ρ₁, ρ₂, pureState_posSemidef ψ1, ?_, pureState_posSemidef ψ2, ?_, hZ_tn, ?_⟩
  · rw [trace_pureState, hψ1_norm]; norm_num
  · rw [trace_pureState, hψ2_norm]; norm_num
  · rw [hZ_tn]
    change traceNorm W / 2 = (d : ℝ) / Real.sqrt 2
    rw [hW_tn]
    simp only [d, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hsqrt2_pos.ne']

end Consequences

end TranspositionAlpha
