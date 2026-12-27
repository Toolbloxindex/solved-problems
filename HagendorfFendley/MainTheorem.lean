module

public import HagendorfFendley.FreeFermion
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Generic Injection Descent and Main Proof of Hagendorf-Fendley Conjecture 2

This module completes the formalization of Theorem 1 (settling Conjecture 2 of Hagendorf and
Fendley, *J. Stat. Phys.* 146(6), 2012, 1122-1155, p. 1133):

1. **Generic Injection to Monic Characteristic Polynomial Divisibility (`charpoly_dvd_descent`):**
   If $A \in M_m(R_3)$, $B \in M_r(R_3)$ over an integral domain $R_3$, $\varphi : R_3 \hookrightarrow R_4$
   is an injective ring homomorphism into an integral domain $R_4$, $X \in M_{m \times r}(R_4)$
   satisfies $\varphi(A) X = X \varphi(B)$, and $X$ is injective at some complex specialization
   $\mathrm{ev} : R_4 \to \mathbb{C}$, then $\chi_B(\lambda) \mid \chi_A(\lambda)$ in $R_3[\lambda]$.
2. **Surjectivity of $\Phi : \mathbb{C}^4 \to \mathbb{C}^3$ and Injectivity of $\Phi^*$:**
   The eight-vertex coupling map $(a, b, c, d) \mapsto (ab + cd, ab - cd, \tfrac{1}{2}(a^2 + b^2 - c^2 - d^2))$
   is surjective onto $\mathbb{C}^3$, so its pullback $\Phi^* : \mathbb{Q}[J_x, J_y, J_z] \to \mathbb{Q}[a, b, c, d]$
   is injective.
3. **Scalar Shift Invariance:**
   Shifting $H \mapsto H + E_0 I$ shifts both characteristic polynomials by $\lambda \mapsto \lambda - E_0$,
   preserving divisibility over every commutative $\mathbb{Q}$-algebra.
4. **Main Theorems and Concrete Controls:**
   - `HagendorfFendley.theorem_1_conjecture_2_charpoly_dvd` over `MvPolynomial (Fin 3) ℚ`
     (for every odd $N \ge 1$ and both spin parities $s = \pm 1$, with exact dimension gap
     $2^{(N-1)/2}$ and monic quotient polynomial).
   - `HagendorfFendley.theorem_1_conjecture_2_all_rings` over any commutative $\mathbb{Q}$-algebra
     $R$ and arbitrary $(J_x, J_y, J_z, E_0) \in R^4$.
   - `HagendorfFendley.corollary_complex_all_couplings` over $\mathbb{C}$ (including algebraic
     multiplicity inequality $\mathrm{mult}_E(\chi^-) \le \mathrm{mult}_E(\chi^+)$ for every $E \in \mathbb{C}$).
   - `HagendorfFendley.corollary_supersymmetric_locus` on the supersymmetric locus
     $J_x J_y + J_x J_z + J_y J_z = 0$ and Hagendorf-Fendley's $\zeta$-parameterization.
   - Concrete verified controls for $N = 3, 5, 7$ (including non-vacuity $\dim V_{7,s}^- = 1$,
     $\dim V_{7,s}^+ = 9$).
-/

@[expose] public section

namespace HagendorfFendley

open Matrix Polynomial BigOperators

noncomputable section

/-! ### 1. Linear-Algebraic Generic Injection Descent -/

/-- Over any field `F`, an injective `ι × κ` matrix has a `κ`-row submatrix with nonzero
determinant. -/
theorem exists_nonzero_minor_of_injective {F : Type*} [Field F]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ F) (hX : Function.Injective X.mulVecLin) :
    ∃ r : κ → ι, (X.submatrix r id).det ≠ 0 := by
  classical
  -- Step 1: The rows of `X` span `κ → F`.
  let S : Submodule F (κ → F) := Submodule.span F (Set.range fun i : ι => X i)
  have hS_top : S = ⊤ := by
    by_contra hne
    obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
    have hW_ne : W ≠ ⊥ := by
      intro hWbot
      apply hne
      have hsup := hSW.sup_eq_top
      rw [hWbot, sup_bot_eq] at hsup
      exact hsup
    have hex_w : ∃ w : W, w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hW_ne
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact congr_arg Subtype.val (hall ⟨x, hx⟩)
    rcases hex_w with ⟨w, hw0⟩
    let bW := Module.Basis.ofVectorSpace F W
    have hrepr_ne : bW.repr w ≠ 0 := by
      intro hz; apply hw0; exact bW.repr.injective (by simpa using hz)
    have hex_idx : ∃ α, bW.repr w α ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hrepr_ne
      ext α; exact hall α
    rcases hex_idx with ⟨α, hα⟩
    let ψ : (κ → F) →ₗ[F] F := (bW.coord α).comp (Submodule.projectionOnto W S hSW.symm)
    have hψ_S : ∀ u ∈ S, ψ u = 0 := by
      intro u hu
      simp only [ψ, LinearMap.comp_apply]
      have hproj : Submodule.projectionOnto W S hSW.symm u = 0 :=
        Submodule.projectionOnto_apply_right hSW.symm ⟨u, hu⟩
      rw [hproj, map_zero]
    have hψ_w : ψ w.1 ≠ 0 := by
      simp only [ψ, LinearMap.comp_apply]
      have hproj : Submodule.projectionOnto W S hSW.symm w.1 = w :=
        Submodule.projectionOnto_apply_left hSW.symm w
      rw [hproj]
      exact hα
    let v : κ → F := fun j => ψ (Pi.single j 1)
    have hψ_dot : ∀ u : κ → F, ψ u = ∑ j : κ, u j * v j := by
      intro u
      have hu_exp : u = ∑ j : κ, u j • Pi.single j (1 : F) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu_exp]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul]
    have hXv : X.mulVecLin v = 0 := by
      ext i
      change (∑ j : κ, X i j * v j) = 0
      rw [← hψ_dot (X i)]
      exact hψ_S (X i) (Submodule.subset_span ⟨i, rfl⟩)
    have hv0 : v = 0 := hX (by simpa using hXv)
    apply hψ_w
    rw [hψ_dot w.1, hv0]
    simp
  -- Step 2: Extract a subset of rows forming a basis of `κ → F`.
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent F (Set.range fun i : ι => X i)
  have hspan_top : Submodule.span F s = ⊤ := hspan_s.trans hS_top
  have hs_fin : s.Finite := (Set.finite_range (fun i : ι => X i)).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let b : Module.Basis s F (κ → F) :=
    Module.Basis.mk hli_s (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_top])
  have hcard : Fintype.card s = Fintype.card κ := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let e : κ ≃ s := (Fintype.equivOfCardEq hcard).symm
  have hmem_range : ∀ k : κ, (e k).1 ∈ Set.range (fun i : ι => X i) := fun k => hs_sub (e k).2
  let r : κ → ι := fun k => Classical.choose (hmem_range k)
  have hr_spec : ∀ k : κ, X (r k) = (e k).1 := fun k => Classical.choose_spec (hmem_range k)
  -- Step 3: The row submatrix `M := X.submatrix r id` has rows forming a basis, so `M.det ≠ 0`.
  refine ⟨r, ?_⟩
  let M : Matrix κ κ F := X.submatrix r id
  let bM : Module.Basis κ F (κ → F) := b.reindex e.symm
  have hbM_apply : ∀ k : κ, bM k = M k := by
    intro k
    ext j
    simp only [bM, Module.Basis.reindex_apply, Equiv.symm_symm, b, Module.Basis.coe_mk,
      M, Matrix.submatrix_apply, id_eq]
    exact congr_fun (hr_spec k).symm j
  have hM_trans : Mᵀ = LinearMap.toMatrix (Pi.basisFun F κ) (Pi.basisFun F κ)
      (bM.equiv (Pi.basisFun F κ) (Equiv.refl κ)).symm.toLinearMap := by
    ext j k
    have h1 : (bM.equiv (Pi.basisFun F κ) (Equiv.refl κ)).symm (Pi.basisFun F κ k) = bM k := by
      rw [Module.Basis.equiv_symm, Module.Basis.equiv_apply]
      rfl
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_coe,
      Pi.basisFun_repr]
    rw [h1, hbM_apply]
  have hdet_ne : Mᵀ.det ≠ 0 := by
    rw [hM_trans]
    let fEquiv : (κ → F) ≃ₗ[F] (κ → F) := (bM.equiv (Pi.basisFun F κ) (Equiv.refl κ)).symm
    let P := LinearMap.toMatrix (Pi.basisFun F κ) (Pi.basisFun F κ) fEquiv.toLinearMap
    let Q := LinearMap.toMatrix (Pi.basisFun F κ) (Pi.basisFun F κ) fEquiv.symm.toLinearMap
    have hPQ : P * Q = 1 := by
      rw [← LinearMap.toMatrix_comp]
      have hid : fEquiv.toLinearMap.comp fEquiv.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [hid, LinearMap.toMatrix_id]
    intro h0
    have h1 := congr_arg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  rwa [Matrix.det_transpose] at hdet_ne

/-- Over any field `K`, if `A * X = X * B` and `X.mulVecLin` is injective, then
`B.charpoly ∣ A.charpoly` in `K[X]`. -/
theorem charpoly_dvd_of_intertwine_injective {K : Type*} [Field K]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι K) (B : Matrix κ κ K) (X : Matrix ι κ K)
    (hAX : A * X = X * B) (hX : Function.Injective X.mulVecLin) :
    B.charpoly ∣ A.charpoly := by
  classical
  let U : Submodule K (ι → K) := LinearMap.range X.mulVecLin
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  -- Basis of `U` indexed by `κ`, and basis of `W` indexed by a finite type `τ`.
  let eU : (κ → K) ≃ₗ[K] U := LinearEquiv.ofInjective X.mulVecLin hX
  let bU : Module.Basis κ K U := (Pi.basisFun K κ).map eU
  let bW_raw := Module.Basis.ofVectorSpace K W
  let τ := Module.Basis.ofVectorSpaceIndex K W
  have hτ_fin : Finite τ := Module.Finite.finite_basis bW_raw
  let _ : Fintype τ := Fintype.ofFinite τ
  let bW : Module.Basis τ K W := bW_raw
  let b : Module.Basis (κ ⊕ τ) K (ι → K) :=
    (bU.prod bW).map (Submodule.prodEquivOfIsCompl U W hUW)
  -- Compute the matrix `M` of `A.mulVecLin` in the adapted basis `b`.
  let M : Matrix (κ ⊕ τ) (κ ⊕ τ) K := LinearMap.toMatrix b b A.mulVecLin
  have hb_inl : ∀ j : κ, b (Sum.inl j) = X *ᵥ Pi.single j 1 := by
    intro j
    simp only [b, bU, eU, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply, Pi.basisFun_apply]
    change ((U.subtype.coprod W.subtype) (⟨X *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩, 0)) =
      X *ᵥ Pi.single j 1
    simp
  have hAb_inl : ∀ j : κ, A.mulVecLin (b (Sum.inl j)) = ∑ k : κ, B k j • b (Sum.inl k) := by
    intro j
    rw [hb_inl j]
    change A *ᵥ (X *ᵥ Pi.single j 1) = ∑ k : κ, B k j • b (Sum.inl k)
    rw [Matrix.mulVec_mulVec, hAX, ← Matrix.mulVec_mulVec]
    have hBj : B *ᵥ Pi.single j 1 = ∑ k : κ, B k j • Pi.single k 1 := by
      ext l
      simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    rw [hBj, Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mulVec_smul, hb_inl k]
  have hM_11 : ∀ k j : κ, M (Sum.inl k) (Sum.inl j) = B k j := by
    intro k j
    simp only [M, LinearMap.toMatrix_apply, hAb_inl j, map_sum, map_smul,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM_21 : ∀ t : τ, ∀ j : κ, M (Sum.inr t) (Sum.inl j) = 0 := by
    intro t j
    simp only [M, LinearMap.toMatrix_apply, hAb_inl j, map_sum, map_smul,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self]
    apply Finset.sum_eq_zero
    intro l _
    simp
  have hM_blocks : M = Matrix.fromBlocks B M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    ext x y
    cases x <;> cases y
    · exact hM_11 _ _
    · rfl
    · exact hM_21 _ _
    · rfl
  have hchar_A : A.charpoly = M.charpoly := by
    have h1 : A = LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) A.mulVecLin := by
      ext i j
      simp [Matrix.mulVec_single]
    have h2 : A.mulVecLin.charpoly = A.charpoly := by
      rw [← LinearMap.charpoly_toMatrix A.mulVecLin (Pi.basisFun K ι), ← h1]
    have h3 : A.mulVecLin.charpoly = M.charpoly :=
      (LinearMap.charpoly_toMatrix A.mulVecLin b).symm
    exact h2.symm.trans h3
  rw [hchar_A, hM_blocks, Matrix.charpoly_fromBlocks_zero₂₁]
  exact dvd_mul_right B.charpoly M.toBlocks₂₂.charpoly

private lemma matrix_det_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm

/-- `RingHom.map_charpoly` helper: `(A.map f).charpoly = A.charpoly.map f` for any ring hom `f`. -/
lemma charpoly_map_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    (A.map f).charpoly = A.charpoly.map f := by
  unfold Matrix.charpoly Matrix.charmatrix
  change ((Matrix.scalar n) Polynomial.X - Polynomial.C.mapMatrix (A.map f)).det =
    (Polynomial.mapRingHom f) ((Matrix.scalar n) Polynomial.X - Polynomial.C.mapMatrix A).det
  rw [← matrix_det_map (Polynomial.mapRingHom f)]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Generic Injection Descent Theorem (Proposition 2 of the manuscript):
if `R3`, `R4` are integral domains, `φ : R3 →+* R4` is injective, `(A.map φ) * X = X * (B.map φ)`
over `R4`, and `X` is injective at some complex specialization `ev : R4 →+* ℂ`, then
`B.charpoly ∣ A.charpoly` in `Polynomial R3`. -/
theorem charpoly_dvd_descent {R3 R4 : Type*} [CommRing R3] [IsDomain R3]
    [CommRing R4] [IsDomain R4]
    (φ : R3 →+* R4) (hφ : Function.Injective φ)
    (ev : R4 →+* ℂ)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι R3) (B : Matrix κ κ R3) (X : Matrix ι κ R4)
    (hAX : A.map φ * X = X * B.map φ)
    (hX_inj : Function.Injective (X.map ev).mulVecLin) :
    B.charpoly ∣ A.charpoly := by
  -- Step 1: Extract a `κ × κ` submatrix of `X` whose determinant is nonzero in `R4`.
  obtain ⟨r, hr_det_C⟩ := exists_nonzero_minor_of_injective (X.map ev) hX_inj
  have hr_det_R4 : (X.submatrix r id).det ≠ 0 := by
    intro h0
    apply hr_det_C
    have hsub : (X.map ev).submatrix r id = (X.submatrix r id).map ev := rfl
    rw [hsub, matrix_det_map, h0, map_zero]
  -- Step 2: Pass to `K := FractionRing R4` where `X_K` has injective `mulVecLin`.
  let K := FractionRing R4
  let ιK : R4 →+* K := algebraMap R4 K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective R4 K
  let ψ : R3 →+* K := ιK.comp φ
  have hψ_inj : Function.Injective ψ := hιK_inj.comp hφ
  have hXK_inj : Function.Injective (X.map ιK).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let M : Matrix κ κ K := (X.map ιK).submatrix r id
    have hM_det : M.det ≠ 0 := by
      have hsub : M = (X.submatrix r id).map ιK := rfl
      rw [hsub, matrix_det_map]
      exact fun h0 => hr_det_R4 (hιK_inj (by simpa using h0))
    have hMv : M *ᵥ v = 0 := by
      ext k
      have hk := congr_fun hv (r k)
      simpa [M, Matrix.mulVec, dotProduct] using hk
    have hadj := congr_arg (M.adjugate *ᵥ ·) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hadj
    ext k
    have hk := congr_fun hadj k
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
    exact (mul_eq_zero.mp hk).resolve_left hM_det
  have hAX_K : A.map ψ * X.map ιK = X.map ιK * B.map ψ := by
    have hmap := congr_arg (Matrix.map · ιK) hAX
    rw [matrix_map_mul, matrix_map_mul, Matrix.map_map, Matrix.map_map] at hmap
    exact hmap
  have hdvd_K : (B.map ψ).charpoly ∣ (A.map ψ).charpoly :=
    charpoly_dvd_of_intertwine_injective (A.map ψ) (B.map ψ) (X.map ιK) hAX_K hXK_inj
  -- Step 3: Divide `A.charpoly` by monic `B.charpoly` in `R3[X]` and show remainder `ρ = 0`.
  have hB_monic : B.charpoly.Monic := Matrix.charpoly_monic B
  set q : Polynomial R3 := A.charpoly /ₘ B.charpoly
  set ρ : Polynomial R3 := A.charpoly %ₘ B.charpoly
  have hdiv : ρ + B.charpoly * q = A.charpoly := Polynomial.modByMonic_add_div A.charpoly B.charpoly
  have hρ_zero : ρ = 0 := by
    by_contra hρ_ne
    have hdeg_lt : ρ.degree < B.charpoly.degree := by
      have hlt := Polynomial.degree_modByMonic_lt A.charpoly hB_monic
      exact hlt
    have hdiv_K : ρ.map ψ + (B.map ψ).charpoly * q.map ψ = (A.map ψ).charpoly := by
      have hm := congr_arg (Polynomial.map ψ) hdiv
      simp only [Polynomial.map_add, Polynomial.map_mul, ← charpoly_map_eq] at hm
      exact hm
    have hρK_dvd : (B.map ψ).charpoly ∣ ρ.map ψ := by
      rcases hdvd_K with ⟨g, hg⟩
      refine ⟨g - q.map ψ, ?_⟩
      linear_combination hdiv_K + hg
    have hρK_ne : ρ.map ψ ≠ 0 := by
      intro h0
      apply hρ_ne
      exact Polynomial.map_injective ψ hψ_inj (by simpa using h0)
    have hdeg_le : (B.map ψ).charpoly.degree ≤ (ρ.map ψ).degree :=
      Polynomial.degree_le_of_dvd hρK_dvd hρK_ne
    have hdeg_ρ : (ρ.map ψ).degree = ρ.degree :=
      Polynomial.degree_map_eq_of_injective hψ_inj ρ
    have hdeg_B : (B.map ψ).charpoly.degree = B.charpoly.degree := by
      rw [charpoly_map_eq, Polynomial.degree_map_eq_of_injective hψ_inj]
    rw [hdeg_ρ, hdeg_B] at hdeg_le
    exact not_lt_of_ge hdeg_le hdeg_lt
  rw [hρ_zero, zero_add] at hdiv
  exact ⟨q, hdiv.symm⟩

/-! ### 2. Surjectivity of $\Phi : \mathbb{C}^4 \to \mathbb{C}^3$ and Injectivity of $\Phi^*$ -/

/-- Surjectivity of the eight-vertex coupling map $\Phi : \mathbb{C}^4 \to \mathbb{C}^3$
(Lemma 1 of the manuscript). -/
theorem phiCoupling_surjective_complex (Jx Jy Jz : ℂ) :
    ∃ a b c d : ℂ, phiCoupling a b c d = (Jx, Jy, Jz) := by
  let c : ℂ := 1
  let d : ℂ := (Jx - Jy) / 2
  let P : ℂ := (Jx + Jy) / 2
  let K : ℂ := 2 * Jz + 1 + d ^ 2
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (K + 2 * P) (by norm_num : 0 < 2)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (K - 2 * P) (by norm_num : 0 < 2)
  refine ⟨(u + v) / 2, (u - v) / 2, c, d, ?_⟩
  unfold phiCoupling
  have hhalf : algebraMap ℚ ℂ (1 / 2 : ℚ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [c, d, P] at hu hv ⊢
    linear_combination (1 / 4 : ℂ) * hu - (1 / 4 : ℂ) * hv
  · dsimp only [c, d, P] at hu hv ⊢
    linear_combination (1 / 4 : ℂ) * hu - (1 / 4 : ℂ) * hv
  · dsimp only [c, d, P, K] at hu hv ⊢
    linear_combination (1 / 4 : ℂ) * hu + (1 / 4 : ℂ) * hv

/-- Algebra-homomorphism pullback $\Phi^* : \mathbb{Q}[J_x, J_y, J_z] \to \mathbb{Q}[a, b, c, d]$. -/
def phiPullbackAlg : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
  let a : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 0
  let b : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 1
  let c : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 2
  let d : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 3
  let p := phiCoupling a b c d
  MvPolynomial.aeval ![p.1, p.2.1, p.2.2]

/-- Polynomial pullback $\Phi^* : \mathbb{Q}[J_x, J_y, J_z] \to \mathbb{Q}[a, b, c, d]$. -/
def phiPullback : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 4) ℚ :=
  phiPullbackAlg.toRingHom

lemma phiPullback_X0 :
    phiPullback (MvPolynomial.X 0) =
      (phiCoupling (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).1 := by
  simp [phiPullback, phiPullbackAlg]

lemma phiPullback_X1 :
    phiPullback (MvPolynomial.X 1) =
      (phiCoupling (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).2.1 := by
  simp [phiPullback, phiPullbackAlg]

lemma phiPullback_X2 :
    phiPullback (MvPolynomial.X 2) =
      (phiCoupling (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).2.2 := by
  simp [phiPullback, phiPullbackAlg]

/-- Injectivity of the polynomial pullback $\Phi^* : \mathbb{Q}[J_x, J_y, J_z] \hookrightarrow
\mathbb{Q}[a, b, c, d]$. -/
theorem phiPullback_injective : Function.Injective phiPullback := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  -- Show `p.map (algebraMap ℚ ℂ)` vanishes at every point `v : Fin 3 → ℂ`.
  have hmap_eval : ∀ v : Fin 3 → ℂ, MvPolynomial.eval v (p.map (algebraMap ℚ ℂ)) = 0 := by
    intro v
    obtain ⟨a, b, c, d, hφ⟩ := phiCoupling_surjective_complex (v 0) (v 1) (v 2)
    have hcomp :
        (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![a, b, c, d]).comp phiPullback =
        MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) v := by
      apply MvPolynomial.ringHom_ext
      · intro q
        simp [phiPullback, phiPullbackAlg]
      · intro i
        fin_cases i
        · simpa [phiPullback, phiPullbackAlg, phiCoupling] using congr_arg Prod.fst hφ
        · simpa [phiPullback, phiPullbackAlg, phiCoupling] using congr_arg (fun t => t.2.1) hφ
        · simpa [phiPullback, phiPullbackAlg, phiCoupling] using congr_arg (fun t => t.2.2) hφ
    have h0 : (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![a, b, c, d]) (phiPullback p) = 0 := by
      rw [hp, map_zero]
    have h1 := RingHom.congr_fun hcomp p
    simp only [RingHom.comp_apply, h0] at h1
    rw [MvPolynomial.eval_map]
    exact h1.symm
  have hpC : p.map (algebraMap ℚ ℂ) = 0 :=
    MvPolynomial.funext (fun v => by rw [hmap_eval v, map_zero])
  exact MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective (by simpa using hpC)

/-! ### 3. Scalar Shift Invariance of Characteristic Polynomials -/

/-- Adding a scalar multiple of the identity `c • 1` composes `charpoly` with `X - C c`. -/
lemma charpoly_add_smul_one {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) (c : R) :
    (M + c • (1 : Matrix n n R)).charpoly = M.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  let f : Polynomial R →+* Polynomial R := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C c)
  have hf_comp : ∀ p : Polynomial R, f p = p.comp (Polynomial.X - Polynomial.C c) := fun p => by
    rw [Polynomial.comp_eq_aeval]; rfl
  rw [← hf_comp]
  unfold Matrix.charpoly Matrix.charmatrix
  rw [← matrix_det_map f]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp [f, sub_sub, add_comm]
  · simp [f, h]

lemma restrictPlusMat_xyzHamiltonian_shift {R : Type*} [CommRing R] [Algebra ℚ R]
    (N : ℕ) [NeZero N] (s : Bool) (Jx Jy Jz E0 : R) :
    restrictPlusMat s (xyzHamiltonian N Jx Jy Jz E0) =
      restrictPlusMat s (xyzHamiltonian N Jx Jy Jz 0) + E0 • (1 : Matrix (IdxPlus N s) (IdxPlus N s) R) := by
  unfold restrictPlusMat xyzHamiltonian
  simp only [zero_smul, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, projPlus_mul_basisPlus]

lemma restrictMinusMat_xyzHamiltonian_shift {R : Type*} [CommRing R] [Algebra ℚ R]
    (N : ℕ) [NeZero N] (s : Bool) (Jx Jy Jz E0 : R) :
    restrictMinusMat s (xyzHamiltonian N Jx Jy Jz E0) =
      restrictMinusMat s (xyzHamiltonian N Jx Jy Jz 0) + E0 • (1 : Matrix (IdxMinus N s) (IdxMinus N s) R) := by
  unfold restrictMinusMat xyzHamiltonian
  simp only [zero_smul, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, projMinus_mul_basisMinus]

lemma charpoly_dvd_shift_E0 {R : Type*} [CommRing R] [Algebra ℚ R]
    (N : ℕ) [NeZero N] (s : Bool) (Jx Jy Jz E0 : R)
    (hdvd0 : (restrictMinusMat s (xyzHamiltonian N Jx Jy Jz 0)).charpoly ∣
             (restrictPlusMat s (xyzHamiltonian N Jx Jy Jz 0)).charpoly) :
    (restrictMinusMat s (xyzHamiltonian N Jx Jy Jz E0)).charpoly ∣
    (restrictPlusMat s (xyzHamiltonian N Jx Jy Jz E0)).charpoly := by
  rw [restrictPlusMat_xyzHamiltonian_shift, restrictMinusMat_xyzHamiltonian_shift,
    charpoly_add_smul_one, charpoly_add_smul_one]
  rcases hdvd0 with ⟨q, hq⟩
  refine ⟨q.comp (Polynomial.X - Polynomial.C E0), ?_⟩
  rw [hq, Polynomial.mul_comp]

/-! ### 4. Main Theorems: Proof of Hagendorf-Fendley Conjecture 2 -/

/-- Core matrix-level universal characteristic polynomial divisibility over
$\mathbb{Q}[J_x, J_y, J_z]$ at $E_0 = 0$ for every odd $N \ge 1$ and both spin parities $s$. -/
theorem charpoly_mat_dvd_mvPoly3 (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    (restrictMinusMat s (xyzHamiltonian N (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)).charpoly ∣
    (restrictPlusMat s (xyzHamiltonian N (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)).charpoly := by
  dsimp only
  set R3 := MvPolynomial (Fin 3) ℚ
  set R4 := MvPolynomial (Fin 4) ℚ
  by_cases hN1 : N = 1
  · subst hN1
    have hempty : IsEmpty (IdxMinus 1 s) := by
      refine ⟨fun x => ?_⟩
      have hrefl : reflectConfig x.1 = x.1 := by
        ext j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        rfl
      have hcan : canonRep (reflectConfig x.1) = x.1 := by
        rw [hrefl]
        exact canonRep_eq_of_isCanonRep x.2.1
      have hlt : configCode x.1 < configCode (canonRep (reflectConfig x.1)) := x.2.2.2
      rw [hcan] at hlt
      exact lt_irrefl _ hlt
    have hchar1 : (restrictMinusMat s (xyzHamiltonian 1 (MvPolynomial.X 0 : R3)
        (MvPolynomial.X 1) (MvPolynomial.X 2) 0)).charpoly = 1 := by
      unfold Matrix.charpoly
      exact Matrix.det_isEmpty
    rw [hchar1]
    exact one_dvd _
  · have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
    -- Assemble the matrices over `R3` and `R4`.
    let A : Matrix (IdxPlus N s) (IdxPlus N s) R3 :=
      restrictPlusMat s (xyzHamiltonian N (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)
    let B : Matrix (IdxMinus N s) (IdxMinus N s) R3 :=
      restrictMinusMat s (xyzHamiltonian N (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)
    let Xmat : Matrix (IdxPlus N s) (IdxMinus N s) R4 :=
      restrictMinusToPlusMat s (parityOddTransfer N (MvPolynomial.X 0 : R4) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3))
    have hA_map : A.map phiPullback =
        restrictPlusMat s (xyzHamiltonian N
          (phiCoupling (MvPolynomial.X 0 : R4) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).1
          (phiCoupling (MvPolynomial.X 0 : R4) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).2.1
          (phiCoupling (MvPolynomial.X 0 : R4) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).2.2 0) := by
      dsimp only [A]
      rw [restrictPlusMat_map]
      change restrictPlusMat s ((xyzHamiltonian N _ _ _ _).map phiPullbackAlg) = _
      rw [xyzHamiltonian_map phiPullbackAlg]
      change restrictPlusMat s (xyzHamiltonian N (phiPullback (MvPolynomial.X 0))
        (phiPullback (MvPolynomial.X 1)) (phiPullback (MvPolynomial.X 2)) (phiPullback 0)) = _
      rw [phiPullback_X0, phiPullback_X1, phiPullback_X2, map_zero]
    have hB_map : B.map phiPullback =
        restrictMinusMat s (xyzHamiltonian N
          (phiCoupling (MvPolynomial.X 0 : R4) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).1
          (phiCoupling (MvPolynomial.X 0 : R4) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).2.1
          (phiCoupling (MvPolynomial.X 0 : R4) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).2.2 0) := by
      dsimp only [B]
      rw [restrictMinusMat_map]
      change restrictMinusMat s ((xyzHamiltonian N _ _ _ _).map phiPullbackAlg) = _
      rw [xyzHamiltonian_map phiPullbackAlg]
      change restrictMinusMat s (xyzHamiltonian N (phiPullback (MvPolynomial.X 0))
        (phiPullback (MvPolynomial.X 1)) (phiPullback (MvPolynomial.X 2)) (phiPullback 0)) = _
      rw [phiPullback_X0, phiPullback_X1, phiPullback_X2, map_zero]
    have hAX : A.map phiPullback * Xmat = Xmat * B.map phiPullback := by
      rw [hA_map, hB_map]
      exact restrict_xyz_intertwine_parityOddTransfer N hN2 s
        (MvPolynomial.X 0 : R4) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) 0
    -- Specialize `Xmat` to the free-fermion point `(1, t*, √(1 + (t*)^2), 0)` where it is injective!
    obtain ⟨t, _, _, hinj⟩ := exists_freeFermion_restrict_injective N hN
    let ev : R4 →+* ℂ :=
      MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![(1 : ℂ), (t : ℂ), (Real.sqrt (1 + t ^ 2) : ℂ), 0]
    have hX_map : Xmat.map ev =
        restrictMinusToPlusMat s (parityOddTransfer N (1 : ℂ) (t : ℂ) (Real.sqrt (1 + t ^ 2) : ℂ) 0) := by
      dsimp only [Xmat]
      rw [restrictMinusToPlusMat_map, parityOddTransfer_map]
      have h0 : ev (MvPolynomial.X 0) = (1 : ℂ) := by dsimp only [ev, R4]; simp
      have h1 : ev (MvPolynomial.X 1) = (t : ℂ) := by dsimp only [ev, R4]; simp
      have h2 : ev (MvPolynomial.X 2) = (Real.sqrt (1 + t ^ 2) : ℂ) := by dsimp only [ev, R4]; simp
      have h3 : ev (MvPolynomial.X 3) = (0 : ℂ) := by dsimp only [ev, R4]; simp
      rw [h0, h1, h2, h3]
    have hX_inj : Function.Injective (Xmat.map ev).mulVecLin := by
      rw [hX_map]; exact hinj s
    exact charpoly_dvd_descent phiPullback phiPullback_injective ev A B Xmat hAX hX_inj

/-- **Universal Theorem over Any Commutative $\mathbb{Q}$-Algebra:**
For every odd length $N \ge 1$, both spin parities $s$, every commutative $\mathbb{Q}$-algebra $R$,
and every tuple of couplings $(J_x, J_y, J_z, E_0) \in R^4$, the characteristic polynomial of
$H_N|_{V_{N,s}^-}$ divides that of $H_N|_{V_{N,s}^+}$ in $R[\lambda]$. -/
theorem theorem_1_conjecture_2_all_rings {R : Type*} [CommRing R] [Algebra ℚ R]
    (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) (Jx Jy Jz E0 : R) :
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) := by
  rw [charpoly_xyzRestrictMinus, charpoly_xyzRestrictPlus]
  apply charpoly_dvd_shift_E0 N s Jx Jy Jz E0
  let evAlg : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] R := MvPolynomial.aeval ![Jx, Jy, Jz]
  let ev : MvPolynomial (Fin 3) ℚ →+* R := evAlg.toRingHom
  have hdvd3 := charpoly_mat_dvd_mvPoly3 N hN s
  rcases hdvd3 with ⟨q, hq⟩
  have hq_map := congr_arg (Polynomial.map ev) hq
  rw [Polynomial.map_mul, ← charpoly_map_eq, ← charpoly_map_eq] at hq_map
  have hP : (restrictPlusMat s (xyzHamiltonian N (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
        (MvPolynomial.X 1) (MvPolynomial.X 2) 0)).map ev =
      restrictPlusMat s (xyzHamiltonian N Jx Jy Jz 0) := by
    rw [restrictPlusMat_map]
    change restrictPlusMat s ((xyzHamiltonian N _ _ _ _).map evAlg) = _
    rw [xyzHamiltonian_map evAlg]
    simp [evAlg]
  have hM : (restrictMinusMat s (xyzHamiltonian N (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
        (MvPolynomial.X 1) (MvPolynomial.X 2) 0)).map ev =
      restrictMinusMat s (xyzHamiltonian N Jx Jy Jz 0) := by
    rw [restrictMinusMat_map]
    change restrictMinusMat s ((xyzHamiltonian N _ _ _ _).map evAlg) = _
    rw [xyzHamiltonian_map evAlg]
    simp [evAlg]
  rw [hP, hM] at hq_map
  exact ⟨q.map ev, hq_map⟩

/-- Full monic-quotient and dimension-gap statement over any integral-domain $\mathbb{Q}$-algebra. -/
theorem theorem_1_conjecture_2_domain {R : Type*} [CommRing R] [Algebra ℚ R] [IsDomain R]
    (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) (Jx Jy Jz E0 : R) :
    Module.finrank R (VPlus R N s) = Module.finrank R (VMinus R N s) + 2 ^ ((N - 1) / 2) ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∃ Q : Polynomial R,
      Q.Monic ∧ Q.natDegree = 2 ^ ((N - 1) / 2) ∧
      LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0) =
        LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0) * Q := by
  have hdim : Module.finrank R (VPlus R N s) =
      Module.finrank R (VMinus R N s) + 2 ^ ((N - 1) / 2) :=
    finrank_VPlus_eq_finrank_VMinus_add R N hN s
  have hdvd := theorem_1_conjecture_2_all_rings N hN s Jx Jy Jz E0
  refine ⟨hdim, hdvd, ?_⟩
  rcases hdvd with ⟨Q, hQ⟩
  have hP_monic : (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)).Monic := by
    rw [charpoly_xyzRestrictPlus]; exact Matrix.charpoly_monic _
  have hM_monic : (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)).Monic := by
    rw [charpoly_xyzRestrictMinus]; exact Matrix.charpoly_monic _
  have hQ_monic : Q.Monic := by
    have hlc := congr_arg Polynomial.leadingCoeff hQ
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hM_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hP_deg : (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)).natDegree =
      Fintype.card (IdxPlus N s) := by
    rw [charpoly_xyzRestrictPlus, Matrix.charpoly_natDegree_eq_dim]
  have hM_deg : (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)).natDegree =
      Fintype.card (IdxMinus N s) := by
    rw [charpoly_xyzRestrictMinus, Matrix.charpoly_natDegree_eq_dim]
  have hQ_deg : Q.natDegree = 2 ^ ((N - 1) / 2) := by
    have hdeg := congr_arg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hM_monic.ne_zero hQ_monic.ne_zero, hP_deg, hM_deg,
      card_idxPlus_eq_card_idxMinus_add N hN s] at hdeg
    omega
  exact ⟨Q, hQ_monic, hQ_deg, hQ⟩

/-- **Headline Theorem 1 (Hagendorf-Fendley Conjecture 2, Universal Polynomial Form):**
For EVERY odd chain length $N \ge 1$ and BOTH spin-parity sectors $s = \pm 1$, over the polynomial
ring $R_3 = \mathbb{Q}[J_x, J_y, J_z]$ with universal couplings $(J_x, J_y, J_z) = (X_0, X_1, X_2)$
and arbitrary scalar energy shift $E_0 \in R_3$:
1. Exact dimension gap: $\dim_{R_3} V_{N,s}^+ = \dim_{R_3} V_{N,s}^- + 2^{(N-1)/2}$.
2. Exact characteristic polynomial divisibility in $\mathbb{Q}[J_x, J_y, J_z][\lambda]$:
   $$\chi_{H_N|_{V_{N,s}^-}}(\lambda) \;\Big|\; \chi_{H_N|_{V_{N,s}^+}}(\lambda).$$
3. Exact monic quotient of degree $2^{(N-1)/2}$:
   $\exists Q \in R_3[\lambda]$ monic with $\deg Q = 2^{(N-1)/2}$ and $\chi^+ = \chi^- \cdot Q$. -/
theorem theorem_1_conjecture_2_charpoly_dvd (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (E0 : MvPolynomial (Fin 3) ℚ := 0) :
    let R3 := MvPolynomial (Fin 3) ℚ
    let Jx : R3 := MvPolynomial.X 0
    let Jy : R3 := MvPolynomial.X 1
    let Jz : R3 := MvPolynomial.X 2
    Module.finrank R3 (VPlus R3 N s) = Module.finrank R3 (VMinus R3 N s) + 2 ^ ((N - 1) / 2) ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∃ Q : Polynomial R3,
      Q.Monic ∧ Q.natDegree = 2 ^ ((N - 1) / 2) ∧
      LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0) =
        LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0) * Q :=
  theorem_1_conjecture_2_domain N hN s _ _ _ E0

/-- **4-Indeterminate Universal Form over $\mathbb{Q}[J_x, J_y, J_z, E_0]$:**
Including an independent symbolic energy shift $E_0 = X_3$. -/
theorem theorem_1_conjecture_2_universal_E0 (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) :
    let R4 := MvPolynomial (Fin 4) ℚ
    (LinearMap.charpoly (xyzRestrictMinus N s (MvPolynomial.X 0 : R4) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3))) ∣
    (LinearMap.charpoly (xyzRestrictPlus N s (MvPolynomial.X 0 : R4) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3))) :=
  theorem_1_conjecture_2_all_rings N hN s _ _ _ _

/-- **Headline Corollary (All Complex Couplings $(J_x, J_y, J_z) \in \mathbb{C}^3$ & Root Multiplicities):**
For EVERY odd length $N \ge 1$, BOTH spin-parity sectors $s = \pm 1$, and EVERY complex coupling
tuple $(J_x, J_y, J_z, E_0) \in \mathbb{C}^4$:
1. Exact dimension gap $\dim_{\mathbb{C}} V_{N,s}^+ = \dim_{\mathbb{C}} V_{N,s}^- + 2^{(N-1)/2}$.
2. Characteristic polynomial divisibility $\chi^-(\lambda) \mid \chi^+(\lambda)$ in $\mathbb{C}[\lambda]$.
3. Full algebraic eigenvalue multiplicity inclusion: for EVERY $E \in \mathbb{C}$,
   $\operatorname{rootMultiplicity} E\, \chi^- \le \operatorname{rootMultiplicity} E\, \chi^+$. -/
theorem corollary_complex_all_couplings (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (Jx Jy Jz E0 : ℂ) :
    Module.finrank ℂ (VPlus ℂ N s) = Module.finrank ℂ (VMinus ℂ N s) + 2 ^ ((N - 1) / 2) ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∀ E : ℂ,
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ≤
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) := by
  have hdim := finrank_VPlus_eq_finrank_VMinus_add ℂ N hN s
  have hdvd := theorem_1_conjecture_2_all_rings N hN s Jx Jy Jz E0
  refine ⟨hdim, hdvd, fun E => ?_⟩
  have hne : LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0) ≠ 0 := by
    rw [charpoly_xyzRestrictPlus]
    exact (Matrix.charpoly_monic _).ne_zero
  exact Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hne hdvd E

/-- **Supersymmetric Locus Specialization (Hagendorf-Fendley Conjecture 2, *J. Stat. Phys.* 2012,
p. 1133):**
On the entire supersymmetric locus $J_x J_y + J_x J_z + J_y J_z = 0$ (and in particular at
Hagendorf-Fendley's explicit $\zeta$-parameterization $J_x = 1 + \zeta$, $J_y = 1 - \zeta$,
$J_z = (\zeta^2 - 1)/2$, $E_0 = N(3 + \zeta^2)/4$), characteristic polynomial divisibility and
full algebraic multiplicity inclusion hold for EVERY odd $N \ge 1$ and BOTH spin parities $s$. -/
theorem corollary_supersymmetric_locus (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) (ζ : ℂ) :
    let Jx : ℂ := 1 + ζ
    let Jy : ℂ := 1 - ζ
    let Jz : ℂ := (ζ ^ 2 - 1) / 2
    let E0 : ℂ := (N : ℂ) * (3 + ζ ^ 2) / 4
    Jx * Jy + Jx * Jz + Jy * Jz = 0 ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∀ E : ℂ,
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ≤
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · exact (corollary_complex_all_couplings N hN s _ _ _ _).2.1
  · exact (corollary_complex_all_couplings N hN s _ _ _ _).2.2

/-! ### 5. Concrete Verified Controls for $N = 3, 5, 7$ -/

lemma card_idxMinus_3 (s : Bool) : Fintype.card (IdxMinus 3 s) = 0 := by
  cases s <;> decide

lemma card_idxPlus_3 (s : Bool) : Fintype.card (IdxPlus 3 s) = 2 := by
  rw [card_idxPlus_eq_card_idxMinus_add 3 ⟨1, rfl⟩ s, card_idxMinus_3 s]
  norm_num

lemma card_idxMinus_5 (s : Bool) : Fintype.card (IdxMinus 5 s) = 0 := by
  cases s <;> decide

lemma card_idxPlus_5 (s : Bool) : Fintype.card (IdxPlus 5 s) = 4 := by
  rw [card_idxPlus_eq_card_idxMinus_add 5 ⟨2, rfl⟩ s, card_idxMinus_5 s]
  norm_num

/-- Explicit chiral reflection-asymmetric canonical representative at $N = 7$ for spin parity `s`:
for `s = true` (odd down-count = 3), `1101000` (code 11 < reflected canonical code 13);
for `s = false` (even down-count = 4), `1110100` (code 23 < reflected canonical code 29). -/
def chiralWitness7 (s : Bool) : Config 7 :=
  if s then ![true, true, false, true, false, false, false]
  else ![true, true, true, false, true, false, false]

lemma chiralWitness7_mem (s : Bool) :
    isCanonRep (chiralWitness7 s) = true ∧
    spinParityBool (chiralWitness7 s) = s ∧
    configCode (chiralWitness7 s) < configCode (canonRep (reflectConfig (chiralWitness7 s))) := by
  cases s <;> decide

/-- At $N = 7$ (the first odd length where $V_{N,s}^-$ is non-trivial),
$\dim V_{7,s}^- = 1$ and $\dim V_{7,s}^+ = 9$ for both spin parities $s$. -/
lemma card_idxMinus_7 (s : Bool) : Fintype.card (IdxMinus 7 s) = 1 := by
  cases s <;> decide

lemma card_idxPlus_7 (s : Bool) : Fintype.card (IdxPlus 7 s) = 9 := by
  rw [card_idxPlus_eq_card_idxMinus_add 7 ⟨3, rfl⟩ s, card_idxMinus_7 s]
  norm_num

/-- Concrete verified control for $N = 3$: exact dimensions $(2, 0)$ and universal charpoly divisibility. -/
theorem control_N3 (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    Module.finrank R3 (VPlus R3 3 s) = 2 ∧
    Module.finrank R3 (VMinus R3 3 s) = 0 ∧
    (LinearMap.charpoly (xyzRestrictMinus 3 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus 3 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) := by
  refine ⟨?_, ?_, (theorem_1_conjecture_2_charpoly_dvd 3 ⟨1, rfl⟩ s 0).2.1⟩
  · rw [finrank_VPlus, card_idxPlus_3 s]
  · rw [finrank_VMinus, card_idxMinus_3 s]

/-- Concrete verified control for $N = 5$: exact dimensions $(4, 0)$ and universal charpoly divisibility. -/
theorem control_N5 (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    Module.finrank R3 (VPlus R3 5 s) = 4 ∧
    Module.finrank R3 (VMinus R3 5 s) = 0 ∧
    (LinearMap.charpoly (xyzRestrictMinus 5 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus 5 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) := by
  refine ⟨?_, ?_, (theorem_1_conjecture_2_charpoly_dvd 5 ⟨2, rfl⟩ s 0).2.1⟩
  · rw [finrank_VPlus, card_idxPlus_5 s]
  · rw [finrank_VMinus, card_idxMinus_5 s]

/-- Concrete verified non-vacuous control for $N = 7$: exact dimensions $(9, 1)$ (so $V_{7,s}^-$ is
strictly nonzero, of degree $1$, dividing a degree-$9$ polynomial with monic degree-$8$ quotient!)
and universal charpoly divisibility over $\mathbb{Q}[J_x, J_y, J_z][\lambda]$. -/
theorem control_N7 (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    Module.finrank R3 (VPlus R3 7 s) = 9 ∧
    Module.finrank R3 (VMinus R3 7 s) = 1 ∧
    (LinearMap.charpoly (xyzRestrictMinus 7 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus 7 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) := by
  refine ⟨?_, ?_, (theorem_1_conjecture_2_charpoly_dvd 7 ⟨3, rfl⟩ s 0).2.1⟩
  · rw [finrank_VPlus, card_idxPlus_7 s]
  · rw [finrank_VMinus, card_idxMinus_7 s]

end

end HagendorfFendley
