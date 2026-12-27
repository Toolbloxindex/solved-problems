module

public import CrampeVinetZaimi.BlockStructure

@[expose] public section

/-!
# GenericBlock: Abstract Generic Isomorphism for Definition 4.2 Blocks

This module proves that any Definition 4.2 block `AWBlock K q tj₁ tj₂ tj₃ tk` over a field `K`
with a non-root of unity `q : Kˣ` is isomorphic to `Mat_{d_k}(K)` via `φ_aw_block` whenever two
explicit scalar nonvanishing conditions hold:

1. **Distinctness of backtrack parameters (`sVal`):** `S.sVal r₁ ≠ S.sVal r₂` for all
   `r₁ < r₂` with `r₂ + 1 < S.dim`.
2. **Paired `(B, D)` trace obstruction (only when `lowA = 0`):** for each `r` with
   `r + 1 < S.dim` and subsets `T_B ⊆ channelB`, `T_D ⊆ channelD` of cardinality `r + 1`,
   one cannot simultaneously satisfy
   `∑_{b ∈ T_B} χ_b + ∑_{d ∈ T_D} χ_d = 2 * ∑_{i=0}^r β_i` and
   `(∑_{b ∈ T_B} χ_b - ∑_{i=0}^r β_i)^2 = S.sVal r / tq^2`.

Both conditions are proved to hold over `RatFunc ℂ` and over co-finite complex non-roots of unity
in `GenericTheorem.lean`.
-/

open scoped BigOperators
open Polynomial

namespace CrampeVinetZaimi

open AlgebraCore

/-! ## 1. Spectral Extraction for `awbD` and Paired `(B, D)` Corner Obstruction -/

section PairedObstruction

variable {K : Type*} [Field K]

/-- Extraction of the spectral polynomial relation for `awbD` in `AWBlock`. -/
theorem awb_specD (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Polynomial.aeval (awbD K q tj₁ tj₂ tj₃ tk)
      (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)) = 0 := by
  have hmem : Polynomial.aeval (awGenD K) (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)) ∈
      relSetAWBlock K q tj₁ tj₂ tj₃ tk := by
    simp [relSetAWBlock]
  have h0 : mkAWBlock K q tj₁ tj₂ tj₃ tk
      (Polynomial.aeval (awGenD K) (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hmem))
  simpa [awbD, ← Polynomial.aeval_algHom_apply] using h0

/-- Paired `(M_B, M_D)` quadratic corner trace obstruction:
if `R₀` is a `K`-algebra spanned by `{1, δ}` with `δ * δ = α • 1`, and `M_B, M_D` are `n × n`
tridiagonal matrices over `R₀` with nonzero scalar superdiagonals, annihilated by split square-free
polynomials `splitPoly sB v` and `splitPoly sD v` respectively, with opposite-sign trace offsets
`trace M_B = c + δ` and `trace M_D = c - δ`, while no pair of `n`-subsets `(T_B, T_D)` of
`(sB, sD)` satisfies both `∑_{T_B} v + ∑_{T_D} v = 2 * c` and `(∑_{T_B} v - c)^2 = α`, then
`1 = 0` in `R₀`. -/
theorem one_eq_zero_of_sq_eq_smul_of_matrix_splitPoly_pair
    {R₀ : Type*} [Ring R₀] [Algebra K R₀] {n : ℕ} {ι : Type*} [DecidableEq ι]
    (δ : R₀) (α : K) (hδ2 : δ * δ = α • (1 : R₀))
    (hspan : ∀ r : R₀, ∃ a b : K, r = a • (1 : R₀) + b • δ)
    (sB sD : Finset ι) (v : ι → K)
    (hvsB : Set.InjOn v sB) (hsB : sB.Nonempty)
    (hvsD : Set.InjOn v sD) (hsD : sD.Nonempty)
    (M_B M_D : Matrix (Fin n) (Fin n) R₀)
    (htridB : ∀ i j : Fin n, i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → M_B i j = 0)
    (hsupB : ∀ (i : ℕ) (hi : i + 1 < n), ∃ u : K, u ≠ 0 ∧ M_B ⟨i, by omega⟩ ⟨i + 1, hi⟩ = u • 1)
    (hMB : Polynomial.aeval M_B (splitPoly sB v) = 0)
    (htridD : ∀ i j : Fin n, i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → M_D i j = 0)
    (hsupD : ∀ (i : ℕ) (hi : i + 1 < n), ∃ u : K, u ≠ 0 ∧ M_D ⟨i, by omega⟩ ⟨i + 1, hi⟩ = u • 1)
    (hMD : Polynomial.aeval M_D (splitPoly sD v) = 0)
    (c : K)
    (htrB : Matrix.trace M_B = algebraMap K R₀ c + δ)
    (htrD : Matrix.trace M_D = algebraMap K R₀ c - δ)
    (hno : ∀ T_B : Finset ι, T_B ⊆ sB → T_B.card = n →
      ∀ T_D : Finset ι, T_D ⊆ sD → T_D.card = n →
      ∑ b ∈ T_B, v b + ∑ d ∈ T_D, v d = 2 * c →
      (∑ b ∈ T_B, v b - c) ^ 2 ≠ α) :
    (1 : R₀) = 0 := by
  by_contra h1ne
  -- Helper: any `K`-algebra hom `ψ : R₀ →ₐ[K] K` yields a contradiction with `hno`.
  have hcontra_hom : ∀ (ψ : R₀ →ₐ[K] K), False := by
    intro ψ
    let mapM : Matrix (Fin n) (Fin n) R₀ →ₐ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun A => A.map ψ
        map_one' := by ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
        map_mul' := fun A B => by ext i j; simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
        map_zero' := by ext i j; simp
        map_add' := fun A B => by ext i j; simp
        commutes' := fun k => by
          ext i j
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.map_apply, Matrix.smul_apply,
            Matrix.one_apply, map_smul]
          split_ifs <;> simp }
    have hMB' : Polynomial.aeval (mapM M_B) (splitPoly sB v) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hMB, map_zero]
    have htridB' : ∀ i j : Fin n, i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
        mapM M_B i j = 0 := fun i j h0 h1 h2 => by
      change ψ (M_B i j) = 0; rw [htridB i j h0 h1 h2, map_zero]
    have hsupB' : ∀ (i : ℕ) (hi : i + 1 < n), mapM M_B ⟨i, by omega⟩ ⟨i + 1, hi⟩ ≠ 0 := by
      intro i hi
      obtain ⟨u, hu, heq⟩ := hsupB i hi
      change ψ (M_B ⟨i, by omega⟩ ⟨i + 1, hi⟩) ≠ 0
      rw [heq, map_smul, map_one, smul_eq_mul, mul_one]; exact hu
    obtain ⟨T_B, hTB_sub, hTB_card, hTB_tr⟩ := tridiag_trace_mem_subset_sum sB v hvsB hsB (mapM M_B)
      htridB' hsupB' hMB'
    have hMD' : Polynomial.aeval (mapM M_D) (splitPoly sD v) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hMD, map_zero]
    have htridD' : ∀ i j : Fin n, i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
        mapM M_D i j = 0 := fun i j h0 h1 h2 => by
      change ψ (M_D i j) = 0; rw [htridD i j h0 h1 h2, map_zero]
    have hsupD' : ∀ (i : ℕ) (hi : i + 1 < n), mapM M_D ⟨i, by omega⟩ ⟨i + 1, hi⟩ ≠ 0 := by
      intro i hi
      obtain ⟨u, hu, heq⟩ := hsupD i hi
      change ψ (M_D ⟨i, by omega⟩ ⟨i + 1, hi⟩) ≠ 0
      rw [heq, map_smul, map_one, smul_eq_mul, mul_one]; exact hu
    obtain ⟨T_D, hTD_sub, hTD_card, hTD_tr⟩ := tridiag_trace_mem_subset_sum sD v hvsD hsD (mapM M_D)
      htridD' hsupD' hMD'
    have htrB_map : Matrix.trace (mapM M_B) = c + ψ δ := by
      have h1 : Matrix.trace (mapM M_B) = ψ (Matrix.trace M_B) := by
        simp [Matrix.trace, Matrix.diag, mapM, map_sum]
      rw [h1, htrB, map_add, AlgHom.commutes]; rfl
    have htrD_map : Matrix.trace (mapM M_D) = c - ψ δ := by
      have h1 : Matrix.trace (mapM M_D) = ψ (Matrix.trace M_D) := by
        simp [Matrix.trace, Matrix.diag, mapM, map_sum]
      rw [h1, htrD, map_sub, AlgHom.commutes]; rfl
    have hψsq : (ψ δ) ^ 2 = α := by
      have h := congrArg ψ hδ2
      rw [map_mul, map_smul, map_one, smul_eq_mul, mul_one, ← pow_two] at h
      exact h
    have hsum_eq : ∑ b ∈ T_B, v b + ∑ d ∈ T_D, v d = 2 * c := by
      rw [← hTB_tr, ← hTD_tr, htrB_map, htrD_map]; ring
    have hdiff_eq : ∑ b ∈ T_B, v b - c = ψ δ := by
      rw [← hTB_tr, htrB_map]; ring
    exact hno T_B hTB_sub hTB_card T_D hTD_sub hTD_card hsum_eq (by rw [hdiff_eq, hψsq])
  -- Case 1: `δ` is a scalar multiple of `1`.
  by_cases hdep : ∃ γ : K, δ = γ • (1 : R₀)
  · obtain ⟨γ, hγ⟩ := hdep
    have hspan1 : ∀ r : R₀, ∃ a : K, r = a • (1 : R₀) := fun r => by
      obtain ⟨a, b, rfl⟩ := hspan r
      exact ⟨a + b * γ, by rw [hγ, smul_smul, add_smul]⟩
    have hinj1 : ∀ a : K, a • (1 : R₀) = 0 → a = 0 := fun a ha =>
      (smul_eq_zero.mp ha).resolve_right h1ne
    let eK : K ≃ₐ[K] R₀ :=
      AlgEquiv.ofBijective (Algebra.ofId K R₀)
        ⟨fun x y hxy => by
          have h : (x - y) • (1 : R₀) = 0 := by
            rw [sub_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
            exact sub_eq_zero.mpr hxy
          exact sub_eq_zero.mp (hinj1 _ h),
        fun r => by
          obtain ⟨a, rfl⟩ := hspan1 r
          exact ⟨a, by simp [Algebra.algebraMap_eq_smul_one]⟩⟩
    exact hcontra_hom eK.symm.toAlgHom
  · -- `{1, δ}` is linearly independent over `K`.
    have hindep : ∀ a b : K, a • (1 : R₀) + b • δ = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · subst hb; rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.mp hab).resolve_right h1ne, rfl⟩
      · exfalso; apply hdep
        refine ⟨-(b⁻¹ * a), ?_⟩
        have h1 : b • δ = -(a • (1 : R₀)) := eq_neg_of_add_eq_zero_right hab
        have h2 := congrArg (b⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
        exact h2
    have hmul_ab : ∀ (a₁ b₁ a₂ b₂ : K),
        (a₁ • (1 : R₀) + b₁ • δ) * (a₂ • (1 : R₀) + b₂ • δ) =
          (a₁ * a₂ + α * b₁ * b₂) • (1 : R₀) + (a₁ * b₂ + b₁ * a₂) • δ := by
      intro a₁ b₁ a₂ b₂
      rw [add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hδ2, smul_smul, add_smul]
      have c1 : a₂ * a₁ = a₁ * a₂ := mul_comm _ _
      have c2 : b₂ * (b₁ * α) = α * b₁ * b₂ := by ring
      have c3 : b₂ * a₁ = a₁ * b₂ := mul_comm _ _
      have c4 : a₂ * b₁ = b₁ * a₂ := mul_comm _ _
      rw [c1, c2, c3, c4]; abel
    -- Subcase 2a: `α` has a square root `γ` in `K`.
    by_cases hsq : ∃ γ : K, γ ^ 2 = α
    · obtain ⟨γ, hγ⟩ := hsq
      have hrep : ∀ r : R₀, ∃ p : K × K, r = p.1 • (1 : R₀) + p.2 • δ := fun r => by
        obtain ⟨a, b, h⟩ := hspan r; exact ⟨(a, b), h⟩
      choose coeff hcoeff using hrep
      have huniq : ∀ (r : R₀) (a b : K), r = a • (1 : R₀) + b • δ →
          (coeff r).1 = a ∧ (coeff r).2 = b := by
        intro r a b hab
        have hdiff : ((coeff r).1 - a) • (1 : R₀) + ((coeff r).2 - b) • δ = 0 := by
          rw [sub_smul, sub_smul]
          calc
            (coeff r).1 • (1 : R₀) - a • (1 : R₀) + ((coeff r).2 • δ - b • δ)
                = ((coeff r).1 • (1 : R₀) + (coeff r).2 • δ) - (a • (1 : R₀) + b • δ) := by abel
            _ = r - r := by rw [← hcoeff r, ← hab]
            _ = 0 := sub_self r
        obtain ⟨h1, h2⟩ := hindep _ _ hdiff
        exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
      let ψ : R₀ →ₐ[K] K :=
        { toFun := fun r => (coeff r).1 + (coeff r).2 * γ
          map_one' := by have h := huniq 1 1 0 (by simp); simp [h.1, h.2]
          map_zero' := by have h := huniq 0 0 0 (by simp); simp [h.1, h.2]
          map_add' := fun x y => by
            have h := huniq (x + y) ((coeff x).1 + (coeff y).1) ((coeff x).2 + (coeff y).2) (by
              conv_lhs => rw [hcoeff x, hcoeff y]
              rw [add_smul, add_smul]; abel)
            rw [h.1, h.2]; ring
          map_mul' := fun x y => by
            have h := huniq (x * y) ((coeff x).1 * (coeff y).1 + α * (coeff x).2 * (coeff y).2)
                ((coeff x).1 * (coeff y).2 + (coeff x).2 * (coeff y).1) (by
              conv_lhs => rw [hcoeff x, hcoeff y]
              exact hmul_ab _ _ _ _)
            rw [h.1, h.2, ← hγ]; ring
          commutes' := fun c => by
            have h := huniq (algebraMap K R₀ c) c 0 (by simp [Algebra.algebraMap_eq_smul_one])
            simp [h.1, h.2] }
      exact hcontra_hom ψ
    · -- Subcase 2b: `α` is not a square in `K`, so `R₀` itself is a field; `M_B` forces `δ ∈ K • 1`.
      push Not at hsq
      have hcommR : ∀ x y : R₀, x * y = y * x := fun x y => by
        obtain ⟨a₁, b₁, rfl⟩ := hspan x; obtain ⟨a₂, b₂, rfl⟩ := hspan y
        rw [hmul_ab, hmul_ab]
        congr 2 <;> ring
      have hinvR : ∀ x : R₀, x ≠ 0 → ∃ y : R₀, x * y = 1 := by
        intro x hx
        obtain ⟨a, b, rfl⟩ := hspan x
        have hnorm : a ^ 2 - α * b ^ 2 ≠ 0 := by
          intro h0
          by_cases hb : b = 0
          · subst hb; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, sub_zero, sq_eq_zero_iff] at h0
            subst h0; exact hx (by simp)
          · apply hsq (a / b)
            rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
            linear_combination h0
        refine ⟨(a ^ 2 - α * b ^ 2)⁻¹ • (a • (1 : R₀) + (-b) • δ), ?_⟩
        rw [mul_smul_comm, hmul_ab]
        have h1 : a * a + α * b * (-b) = a ^ 2 - α * b ^ 2 := by ring
        have h2 : a * (-b) + b * a = 0 := by ring
        rw [h1, h2, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hnorm, one_smul]
      let _ : CommRing R₀ := { (inferInstance : Ring R₀) with mul_comm := hcommR }
      let _ : Nontrivial R₀ := ⟨⟨1, 0, h1ne⟩⟩
      let _ : Field R₀ :=
        Field.ofIsUnitOrEqZero fun x => by
          by_cases hx : x = 0
          · exact Or.inr hx
          · left
            obtain ⟨y, hy⟩ := hinvR x hx
            exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
      have hvsR : Set.InjOn (fun i => algebraMap K R₀ (v i)) sB := by
        intro i hi j hj hij
        have heq : v i = v j := by
          have h0 : (v i - v j) • (1 : R₀) = 0 := by
            rw [sub_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
            exact sub_eq_zero.mpr hij
          exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right h1ne)
        exact hvsB hi hj heq
      have hMB_R : Polynomial.aeval M_B (splitPoly sB (fun i => algebraMap K R₀ (v i))) = 0 := by
        have hmap : splitPoly sB (fun i => algebraMap K R₀ (v i)) =
            (splitPoly sB v).map (algebraMap K R₀) := by
          simp only [splitPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
        rw [hmap]
        have heval : Polynomial.aeval M_B ((splitPoly sB v).map (algebraMap K R₀)) =
            Polynomial.aeval M_B (splitPoly sB v) := by
          simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
          congr 1
        rw [heval, hMB]
      have hsupR : ∀ (i : ℕ) (hi : i + 1 < n), M_B ⟨i, by omega⟩ ⟨i + 1, hi⟩ ≠ 0 := by
        intro i hi
        obtain ⟨u, hu, heq⟩ := hsupB i hi
        rw [heq]; exact smul_ne_zero hu h1ne
      obtain ⟨T, _, _, hTtr⟩ := tridiag_trace_mem_subset_sum (K := R₀) sB
        (fun i => algebraMap K R₀ (v i)) hvsR hsB M_B htridB hsupR hMB_R
      rw [htrB, ← map_sum] at hTtr
      have hδ_sc : δ = (∑ b ∈ T, v b - c) • (1 : R₀) := by
        rw [sub_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, ← hTtr]
        abel
      exact hdep ⟨∑ b ∈ T, v b - c, hδ_sc⟩

end PairedObstruction

/-! ## 2. Abstract Generic Vanishing of `d'` and Block Bijectivity -/

namespace AWSectorData

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
variable {q : Kˣ} {tj₁ tj₂ tj₃ tk : ℕ}
variable (S : AWSectorData K R q tj₁ tj₂ tj₃ tk)

/-- When `lowA = 0` (`tj₁ = tj₂` and `tj₃ = tk`), every positive vertex `i > 0` has identical
diagonal scalars for `B` and `D`. -/
theorem D_diag_pos_eq_B_diag_of_lo0 (hlo0 : S.lo = 0) {i : ℕ} (hi : i < S.dim) (hi0 : 0 < i) :
    S.e i * S.D * S.e i = awDiagB q tj₁ tj₂ tj₃ tk (2 * i) • S.e i := by
  have h12 : tj₁ = tj₂ := by
    have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
    change absDiff tj₁ tj₂ ≤ S.lo at this; simp only [absDiff] at this; omega
  have h3k : tj₃ = tk := by
    have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
    change absDiff tj₃ tk ≤ S.lo at this; simp only [absDiff] at this; omega
  have hjpos : S.lo + 2 * i ≠ 0 := by omega
  have hD := S.D_diag hi
  rw [S.B_diag_pos hi hjpos, smul_smul, ← sub_smul] at hD
  rw [hD]
  congr 1
  simp only [hlo0, zero_add]
  have hT : T q ≠ 0 := T_ne_zero S.hq
  have hden : chi q (2 * i) ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero S.hq (by omega)
  have hBC : awB0 q tj₁ tj₂ tj₃ tk = awC0 q tj₁ tj₂ tj₃ tk := by
    simp only [awB0, awC0, h12, h3k]
  have h2i_ne : (2 * i : ℕ) ≠ 0 := by omega
  simp only [awDiagB, h2i_ne, ↓reduceIte, hBC]
  field_simp [hT, hden]
  ring

/-- When `lowA = 0`, at vertex `0` we have `e_0 * D * e_0 = awDiagB ... 0 • e_0 - N0`. -/
theorem D_diag_zero_of_lo0 (hlo0 : S.lo = 0) :
    S.e 0 * S.D * S.e 0 = awDiagB q tj₁ tj₂ tj₃ tk 0 • S.e 0 - S.N0 := by
  have hT : T q ≠ 0 := T_ne_zero S.hq
  have h12 : tj₁ = tj₂ := by
    have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
    change absDiff tj₁ tj₂ ≤ S.lo at this; simp only [absDiff] at this; omega
  have h3k : tj₃ = tk := by
    have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
    change absDiff tj₃ tk ≤ S.lo at this; simp only [absDiff] at this; omega
  have hB0 : S.e 0 * S.B * S.e 0 = awDiagB q tj₁ tj₂ tj₃ tk 0 • S.e 0 + S.N0 := by
    simp only [N0]; abel
  have hβ0_eq : awC0 q tj₁ tj₂ tj₃ tk = 2 * T q * awDiagB q tj₁ tj₂ tj₃ tk 0 := by
    simp only [awC0, awDiagB, ↓reduceIte, h12, h3k]; field_simp [hT]; ring
  have hD := S.D_diag S.dim_pos
  simp only [hlo0, mul_zero, add_zero, hB0] at hD
  rw [hD, hβ0_eq]
  have hchi0 : chi q 0 = T q := rfl
  rw [hchi0, smul_add, smul_smul]
  have hc1 : 2 * T q * awDiagB q tj₁ tj₂ tj₃ tk 0 / T q = 2 * awDiagB q tj₁ tj₂ tj₃ tk 0 := by
    field_simp [hT]
  have hc2 : T q / T q = 1 := div_self hT
  rw [hc1, hc2, one_mul, one_smul, sub_add_eq_sub_sub, ← sub_smul]
  have hsub : 2 * awDiagB q tj₁ tj₂ tj₃ tk 0 - awDiagB q tj₁ tj₂ tj₃ tk 0 =
      awDiagB q tj₁ tj₂ tj₃ tk 0 := by ring
  rw [hsub]

/-- **Abstract Generic Casimir Vanishing:**
Under distinct `sVal` and (when `lowA = 0`) the paired `(B, D)` trace obstruction, the Casimir
discrepancy `S.d'` vanishes identically in `R`. -/
theorem d'_eq_zero_of_generic
    (hspecB : Polynomial.aeval S.B (splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q)) = 0)
    (hspecD : Polynomial.aeval S.D (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)) = 0)
    (hsVal_inj : ∀ r₁ r₂, r₁ < r₂ → r₂ + 1 < S.dim → S.sVal r₁ ≠ S.sVal r₂)
    (hpair : S.lo = 0 → ∀ r, r + 1 < S.dim →
      ∀ T_B : Finset ℕ, T_B ⊆ channelB tj₁ tj₂ tj₃ tk → T_B.card = r + 1 →
      ∀ T_D : Finset ℕ, T_D ⊆ channelD tj₁ tj₂ tj₃ tk → T_D.card = r + 1 →
      ∑ b ∈ T_B, chi q b + ∑ d ∈ T_D, chi q d =
        2 * (∑ i ∈ Finset.range (r + 1), awDiagB q tj₁ tj₂ tj₃ tk (2 * i)) →
      (∑ b ∈ T_B, chi q b -
        ∑ i ∈ Finset.range (r + 1), awDiagB q tj₁ tj₂ tj₃ tk (2 * i)) ^ 2 ≠
        S.sVal r / tq q ^ 2) :
    S.d' = 0 := by
  by_cases hlo : 0 < S.lo
  · -- Case 1 (`lowA > 0`): `Lpoly r` and `Rpoly r` have coprime non-`X` factors for every `r`.
    have hd'_mul_e : ∀ r : Fin S.dim, S.d' * S.e r.val = 0 := by
      intro r
      let PL : K[X] := ∏ t ∈ Finset.range r.val, (X - C (S.sVal t))
      let PR : K[X] := ∏ t ∈ Finset.Ico r.val (S.dim - 1), (X - C (S.sVal t))
      have hcop : IsCoprime PL PR := by
        refine IsCoprime.prod_left fun t₁ ht₁ => IsCoprime.prod_right fun t₂ ht₂ => ?_
        rw [Finset.mem_range] at ht₁
        rw [Finset.mem_Ico] at ht₂
        apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        exact IsUnit.mk0 _ (sub_ne_zero.mpr (hsVal_inj t₁ t₂ (by omega) (by omega)))
      obtain ⟨u, v, huv⟩ := hcop
      have hX : X = u * S.Lpoly r.val + v * S.Rpoly r.val := by
        simp only [Lpoly, Rpoly]
        calc
          X = (u * PL + v * PR) * X := by rw [huv, one_mul]
          _ = u * (X * PL) + v * (X * PR) := by ring
      have h1 : S.d' * S.e r.val =
          Polynomial.aeval S.d' u * (Polynomial.aeval S.d' (S.Lpoly r.val) * S.e r.val) +
          Polynomial.aeval S.d' v * (Polynomial.aeval S.d' (S.Rpoly r.val) * S.e r.val) := by
        have hX' := congrArg (fun p => Polynomial.aeval S.d' p * S.e r.val) hX
        simpa [map_add, map_mul, add_mul, mul_assoc] using hX'
      rw [h1, S.aeval_Lpoly_mul_e hlo r.val r.isLt, S.aeval_Rpoly_mul_e r.val r.isLt,
        mul_zero, mul_zero, add_zero]
    calc
      S.d' = S.d' * 1 := (mul_one _).symm
      _ = S.d' * ∑ r : Fin S.dim, S.e r.val := by rw [S.sum_e]
      _ = ∑ r : Fin S.dim, S.d' * S.e r.val := Finset.mul_sum _ _ _
      _ = 0 := Finset.sum_eq_zero fun r _ => hd'_mul_e r
  · -- Case 2 (`lowA = 0`): Lagrange split `Rpoly 0` and kill every spurious root `d' = sVal r`.
    have hlo0 : S.lo = 0 := by omega
    let v : ℕ → K := fun k => if k = 0 then 0 else S.sVal (k - 1)
    have hv_inj : Set.InjOn v (Finset.range S.dim : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · omega
      · exfalso
        simp only [v, hi0, hj0, ↓reduceIte] at hij
        exact S.sVal_ne_zero (r := j - 1) (by omega) hij.symm
      · exfalso
        simp only [v, hi0, hj0, ↓reduceIte] at hij
        exact S.sVal_ne_zero (r := i - 1) (by omega) hij
      · simp only [v, hi0, hj0, ↓reduceIte] at hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hsVal_inj (i - 1) (j - 1) (by omega) (by omega) hij
        · exact hsVal_inj (j - 1) (i - 1) (by omega) (by omega) hij.symm
    have hRpoly0_eq : S.Rpoly 0 = splitPoly (Finset.range S.dim) v := by
      have hdim_pos := S.dim_pos
      have hrange : Finset.range S.dim = insert 0 ((Finset.range (S.dim - 1)).image (· + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hk
          by_cases hk0 : k = 0
          · exact Or.inl hk0
          · exact Or.inr ⟨k - 1, by omega, by omega⟩
        · rintro (rfl | ⟨t, ht, rfl⟩) <;> omega
      have h0not : (0 : ℕ) ∉ (Finset.range (S.dim - 1)).image (· + 1) := by
        simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨t, _, ht⟩; omega
      have hIco : Finset.Ico 0 (S.dim - 1) = Finset.range (S.dim - 1) := by
        ext t; simp [Finset.mem_range]
      simp only [splitPoly, hrange, Finset.prod_insert h0not, Finset.prod_image
        (fun a _ b _ h => Nat.succ.inj h), v, ↓reduceIte, map_zero, sub_zero, Rpoly, hIco,
        Nat.succ_ne_zero, Nat.succ_sub_one]
    have hspec_d' : Polynomial.aeval S.d' (splitPoly (Finset.range S.dim) v) = 0 := by
      rw [← hRpoly0_eq]; exact S.aeval_Rpoly0
    have hrange_ne : (Finset.range S.dim).Nonempty := ⟨0, Finset.mem_range.mpr S.dim_pos⟩
    let c : ℕ → R := fun k => lagrangeIdem (Finset.range S.dim) v S.d' k
    -- Kill every spurious central idempotent `c (r + 1)` for `r + 1 < S.dim`.
    have hc_kill : ∀ r : ℕ, r + 1 < S.dim → c (r + 1) = 0 := by
      intro r hr
      have hr_mem : r + 1 ∈ Finset.range S.dim := Finset.mem_range.mpr hr
      have hidem : c (r + 1) * c (r + 1) = c (r + 1) :=
        lagrangeIdem_mul_self hv_inj hspec_d' hr_mem
      have hcomm : ∀ x : R, c (r + 1) * x = x * c (r + 1) :=
        lagrangeIdem_comm S.d'_comm (r + 1)
      let Rc := PeirceCorner (c (r + 1)) hidem
      let proj : R →ₐ[K] Rc := PeirceCorner.centralProj (K := K) (he := hidem) hcomm
      have hd'_proj : proj S.d' = S.sVal r • (1 : Rc) := by
        ext
        change c (r + 1) * S.d' = S.sVal r • c (r + 1)
        have h := lagrangeIdem_mul hv_inj hspec_d' (i := r + 1)
        simpa [c, v] using h
      -- Every vertex `j > r` vanishes in `Rc` because `S.sVal r` is not a root of `Rpoly j`.
      have he_kill : ∀ j : ℕ, r < j → j < S.dim → proj (S.e j) = 0 := by
        intro j hgt hj
        have h0 := congrArg proj (S.aeval_Rpoly_mul_e j hj)
        rw [map_mul, map_zero, ← Polynomial.aeval_algHom_apply, hd'_proj] at h0
        have haev : Polynomial.aeval (S.sVal r • (1 : Rc)) (S.Rpoly j) =
            (S.Rpoly j).eval (S.sVal r) • (1 : Rc) := by
          rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
          simpa using Polynomial.aeval_algHom_apply (Algebra.ofId K Rc) (S.sVal r) (S.Rpoly j)
        rw [haev, smul_mul_assoc, one_mul] at h0
        have hev_ne : (S.Rpoly j).eval (S.sVal r) ≠ 0 := by
          simp only [Rpoly, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_C]
          refine mul_ne_zero (S.sVal_ne_zero hr) (Finset.prod_ne_zero_iff.mpr fun t ht => ?_)
          rw [Finset.mem_Ico] at ht
          exact sub_ne_zero.mpr (hsVal_inj r t (by omega) (by omega))
        exact (smul_eq_zero.mp h0).resolve_left hev_ne
      -- The surviving idempotents `proj (S.e 0), ..., proj (S.e r)` sum to `1` in `Rc`.
      have hsum_trunc : ∑ i : Fin (r + 1), proj (S.e i.val) = (1 : Rc) := by
        have hfull : ∑ i : Fin S.dim, proj (S.e i.val) = (1 : Rc) := by
          rw [← map_sum, S.sum_e, map_one]
        rw [← hfull]
        have hsplit : ∑ i : Fin S.dim, proj (S.e i.val) =
            ∑ i ∈ Finset.range S.dim, proj (S.e i) :=
          Fin.sum_univ_eq_sum_range (fun i => proj (S.e i)) S.dim
        have hsplit2 : ∑ i : Fin (r + 1), proj (S.e i.val) =
            ∑ i ∈ Finset.range (r + 1), proj (S.e i) :=
          Fin.sum_univ_eq_sum_range (fun i => proj (S.e i)) (r + 1)
        rw [hsplit, hsplit2]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
        rw [Finset.mem_range] at hj hnot
        exact he_kill j (by omega) hj
      -- Build the truncated `(r + 1)`-step `PathData` on `Rc` and its matrix units `U`.
      let Ptr : PathData K Rc (r + 1) :=
        { e := fun i => if i < r + 1 then proj (S.e i) else 0
          e_mul := fun i j => by
            by_cases hi : i < r + 1
            · by_cases hj : j < r + 1
              · simp only [hi, hj, ↓reduceIte]
                rw [← map_mul, S.e_mul_eq (by omega) (by omega)]
                split_ifs <;> simp
              · have hne : i ≠ j := by omega
                simp [hi, hj, hne]
            · simp only [hi, ↓reduceIte, zero_mul]
              split_ifs <;> rfl
          sum_e := by
            have h1 : ∀ i : Fin (r + 1), (if i.val < r + 1 then proj (S.e i.val) else 0) =
                proj (S.e i.val) := fun i => ite_eq_left i.isLt
            simp_rw [h1]
            exact hsum_trunc
          p := fun i => proj (S.pathData.p i)
          q := fun i => proj (S.pathData.q i)
          e_mul_p := fun i hi => by
            simp only [show i < r + 1 by omega, ↓reduceIte, ← map_mul]
            exact congrArg proj (S.pathData.e_mul_p i (by omega))
          p_mul_e := fun i hi => by
            simp only [hi, ↓reduceIte, ← map_mul]
            exact congrArg proj (S.pathData.p_mul_e i (by omega))
          e_mul_q := fun i hi => by
            simp only [hi, ↓reduceIte, ← map_mul]
            exact congrArg proj (S.pathData.e_mul_q i (by omega))
          q_mul_e := fun i hi => by
            simp only [show i < r + 1 by omega, ↓reduceIte, ← map_mul]
            exact congrArg proj (S.pathData.q_mul_e i (by omega))
          d := proj S.d'
          d_comm := fun x => by
            obtain ⟨y, rfl⟩ := PeirceCorner.centralProj_surjective (K := K) (he := hidem) hcomm x
            rw [← map_mul, ← map_mul, S.d'_comm]
          s := S.sVal
          pq_eq := fun i hi => by
            simp only [show i < r + 1 by omega, ↓reduceIte]
            have h := congrArg proj (S.pathData.pq_eq i (by omega))
            simpa [pathData, map_mul, map_sub, map_smul, map_one] using h
          qp_eq := fun i hi => by
            simp only [hi, ↓reduceIte]
            have h := congrArg proj (S.pathData.qp_eq i (by omega))
            simpa [pathData, map_mul, map_sub, map_smul, map_one] using h }
      have hsc_trunc : ∀ t : ℕ, t + 1 < r + 1 → S.sVal t ≠ S.sVal r := fun t ht =>
        hsVal_inj t r (by omega) hr
      let U : MatrixUnits Rc (r + 1) := Ptr.toMatrixUnits (S.sVal r) hd'_proj hsc_trunc
      have hUdiag : ∀ i : Fin (r + 1), U.E i i = proj (S.e i.val) := fun i => by
        dsimp only [U]
        have h := Ptr.toMatrixUnits_diag (S.sVal r) hd'_proj hsc_trunc i
        simpa [Ptr, i.isLt] using h
      let i0 : Fin (r + 1) := ⟨0, Nat.zero_lt_succ r⟩
      let δ : Rc := proj S.N0
      have hδL : U.E i0 i0 * δ = δ := by
        rw [hUdiag i0]; simp only [i0, δ, ← map_mul, S.e0_mul_N0]
      have hδR : δ * U.E i0 i0 = δ := by
        rw [hUdiag i0]; simp only [i0, δ, ← map_mul, S.N0_mul_e0]
      have hδ2 : δ * δ = (S.sVal r / tq q ^ 2) • U.E i0 i0 := by
        have h0 := congrArg proj (S.zero_corner_elim hlo0).1
        rw [map_smul, map_mul, map_mul, hd'_proj, smul_mul_assoc, one_mul] at h0
        have htq2 : tq q ^ 2 ≠ 0 := pow_ne_zero 2 (tq_ne_zero S.hq)
        have hdiv := congrArg ((tq q ^ 2)⁻¹ • ·) h0
        rw [smul_smul, inv_mul_cancel₀ htq2, one_smul, smul_smul, ← div_eq_inv_mul, ← hUdiag i0] at hdiv
        exact hdiv
      let R₀ := PeirceCorner (U.E i0 i0) (U.diag_idem i0)
      let δc : R₀ := ⟨δ, hδL, hδR⟩
      have hδc2 : δc * δc = (S.sVal r / tq q ^ 2) • (1 : R₀) := by apply PeirceCorner.ext; exact hδ2
      let eC : Rc ≃ₐ[K] Matrix (Fin (r + 1)) (Fin (r + 1)) R₀ :=
        MatrixUnits.cornerMatrixEquiv (K := K) U (Nat.zero_lt_succ r)
      -- Show `{U.E i j, U.E i i0 * δ * U.E i0 j}` spans `Rc`.
      have hspan_Rc : ∀ x : Rc, x ∈ Submodule.span K
          (Set.range (fun p : Fin (r + 1) × Fin (r + 1) => U.E p.1 p.2) ∪
           Set.range (fun p : Fin (r + 1) × Fin (r + 1) => U.E p.1 i0 * δ * U.E i0 p.2)) := by
        let P0 : Submodule K Rc := Submodule.span K
          (Set.range (fun p : Fin (r + 1) × Fin (r + 1) => U.E p.1 p.2) ∪
           Set.range (fun p : Fin (r + 1) × Fin (r + 1) => U.E p.1 i0 * δ * U.E i0 p.2))
        have hE : ∀ i j : Fin (r + 1), U.E i j ∈ P0 := fun i j =>
          Submodule.subset_span (Or.inl ⟨(i, j), rfl⟩)
        have hEδ : ∀ i j : Fin (r + 1), U.E i i0 * δ * U.E i0 j ∈ P0 := fun i j =>
          Submodule.subset_span (Or.inr ⟨(i, j), rfl⟩)
        have h1 : (1 : Rc) ∈ P0 := by rw [← U.sum_diag]; exact P0.sum_mem fun i _ => hE i i
        have hmul : ∀ x ∈ P0, ∀ y ∈ P0, x * y ∈ P0 := by
          intro x hx
          induction hx using Submodule.span_induction with
          | zero => intro y _; rw [zero_mul]; exact P0.zero_mem
          | add x₁ x₂ _ _ ih₁ ih₂ => intro y hy; rw [add_mul]; exact P0.add_mem (ih₁ y hy) (ih₂ y hy)
          | smul c x _ ih => intro y hy; rw [smul_mul_assoc]; exact P0.smul_mem c (ih y hy)
          | mem x hx =>
            intro y hy
            induction hy using Submodule.span_induction with
            | zero => rw [mul_zero]; exact P0.zero_mem
            | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact P0.add_mem ih₁ ih₂
            | smul c y _ ih => rw [mul_smul_comm]; exact P0.smul_mem c ih
            | mem y hy =>
              rcases hx with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ <;>
              rcases hy with ⟨⟨k, l⟩, rfl⟩ | ⟨⟨k, l⟩, rfl⟩
              · rw [U.mul_eq]; split_ifs
                · exact hE i l
                · exact P0.zero_mem
              · have hassoc : U.E i j * (U.E k i0 * δ * U.E i0 l) =
                    (U.E i j * U.E k i0) * δ * U.E i0 l := by simp only [mul_assoc]
                rw [hassoc, U.mul_eq]; split_ifs
                · exact hEδ i l
                · simp [P0.zero_mem]
              · have hassoc : (U.E i i0 * δ * U.E i0 j) * U.E k l =
                    U.E i i0 * δ * (U.E i0 j * U.E k l) := by simp only [mul_assoc]
                rw [hassoc, U.mul_eq]; split_ifs
                · exact hEδ i l
                · simp [P0.zero_mem]
              · by_cases hjk : j = k
                · subst hjk
                  have hmid : (U.E i i0 * δ * U.E i0 j) * (U.E j i0 * δ * U.E i0 l) =
                      (S.sVal r / tq q ^ 2) • U.E i l := by
                    calc
                      (U.E i i0 * δ * U.E i0 j) * (U.E j i0 * δ * U.E i0 l)
                          = U.E i i0 * δ * (U.E i0 j * U.E j i0) * δ * U.E i0 l := by simp only [mul_assoc]
                      _ = U.E i i0 * (δ * U.E i0 i0) * δ * U.E i0 l := by
                          rw [U.mul_eq, ite_eq_left rfl]; simp only [mul_assoc]
                      _ = U.E i i0 * (δ * δ) * U.E i0 l := by rw [hδR]; simp only [mul_assoc]
                      _ = (S.sVal r / tq q ^ 2) • ((U.E i i0 * U.E i0 i0) * U.E i0 l) := by
                          rw [hδ2, mul_smul_comm, smul_mul_assoc]
                      _ = (S.sVal r / tq q ^ 2) • U.E i l := by
                          rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
                  rw [hmid]; exact P0.smul_mem _ (hE i l)
                · have h0 : (U.E i i0 * δ * U.E i0 j) * (U.E k i0 * δ * U.E i0 l) = 0 := by
                    calc
                      (U.E i i0 * δ * U.E i0 j) * (U.E k i0 * δ * U.E i0 l)
                          = U.E i i0 * δ * (U.E i0 j * U.E k i0) * δ * U.E i0 l := by simp only [mul_assoc]
                      _ = 0 := by rw [U.mul_eq, ite_eq_right hjk, mul_zero, zero_mul, zero_mul]
                  rw [h0]; exact P0.zero_mem
        let Palg : Subalgebra K Rc :=
          { carrier := (P0 : Set Rc)
            mul_mem' := fun hx hy => hmul _ hx _ hy
            one_mem' := h1
            add_mem' := fun hx hy => P0.add_mem hx hy
            zero_mem' := P0.zero_mem
            algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact P0.smul_mem a h1 }
        have hA : proj S.A ∈ Palg := by
          change proj S.A ∈ P0
          have hA_eq : proj S.A = ∑ i : Fin (r + 1), chi q (2 * i.val) • U.E i i := by
            calc
              proj S.A = proj S.A * 1 := (mul_one _).symm
              _ = proj S.A * ∑ i : Fin (r + 1), U.E i i := by rw [U.sum_diag]
              _ = ∑ i : Fin (r + 1), proj S.A * U.E i i := Finset.mul_sum _ _ _
              _ = ∑ i : Fin (r + 1), chi q (2 * i.val) • U.E i i := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hUdiag i, ← map_mul, S.A_mul_e (by omega), map_smul, hlo0, zero_add]
          rw [hA_eq]; exact P0.sum_mem fun i _ => P0.smul_mem _ (hE i i)
        have hB : proj S.B ∈ Palg := by
          change proj S.B ∈ P0
          have hB_sum : proj S.B = ∑ i : Fin (r + 1), proj (S.e i.val * S.B) := by
            have : (1 : Rc) * proj S.B = proj S.B := one_mul _
            rw [← this, ← hsum_trunc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (map_mul proj _ _).symm
          rw [hB_sum]
          refine P0.sum_mem fun i _ => ?_
          rw [S.e_mul_B (by omega), map_add, map_add]
          refine P0.add_mem (P0.add_mem ?_ ?_) ?_
          · by_cases hi0 : i.val = 0
            · have hi_eq : i = i0 := Fin.ext hi0
              subst hi_eq
              have hB0 : proj (S.e i0.val * S.B * S.e i0.val) =
                  awDiagB q tj₁ tj₂ tj₃ tk 0 • U.E i0 i0 + (U.E i0 i0 * δ * U.E i0 i0) := by
                rw [hδL, hδR, hUdiag i0]
                have h0 : S.e 0 * S.B * S.e 0 = awDiagB q tj₁ tj₂ tj₃ tk 0 • S.e 0 + S.N0 := by
                  simp only [N0]; abel
                simpa [i0, δ] using congrArg proj h0
              rw [hB0]; exact P0.add_mem (P0.smul_mem _ (hE i0 i0)) (hEδ i0 i0)
            · rw [S.B_diag_pos (by omega) (by omega), map_smul, ← hUdiag i]
              exact P0.smul_mem _ (hE i i)
          · split_ifs with hlt
            · by_cases hlt_r : i.val + 1 < r + 1
              · have hup := Ptr.toMatrixUnits_step_up (S.sVal r) hd'_proj hsc_trunc i.val hlt_r
                change U.E ⟨i.val, Nat.lt_of_succ_lt hlt_r⟩ ⟨i.val + 1, hlt_r⟩ =
                  proj (S.e i.val * S.B * S.e (i.val + 1)) at hup
                have hfin : (⟨i.val, Nat.lt_of_succ_lt hlt_r⟩ : Fin (r + 1)) = i := Fin.ext rfl
                rw [hfin] at hup
                rw [← hup]; exact hE i ⟨i.val + 1, hlt_r⟩
              · rw [map_mul, he_kill (i.val + 1) (by omega) hlt, mul_zero]; exact P0.zero_mem
            · rw [map_zero]; exact P0.zero_mem
          · split_ifs with hpos
            · have hdn := Ptr.toMatrixUnits_step_down (S.sVal r) hd'_proj hsc_trunc (i.val - 1) (by omega)
              change U.E ⟨i.val - 1 + 1, by omega⟩ ⟨i.val - 1, by omega⟩ =
                (S.sVal (i.val - 1) - S.sVal r)⁻¹ •
                  proj ((qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3)) •
                    (S.e (i.val - 1 + 1) * S.B * S.e (i.val - 1))) at hdn
              rw [map_smul, smul_smul] at hdn
              have hi1 : i.val - 1 + 1 = i.val := by omega
              have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (r + 1)) = i := Fin.ext hi1
              rw [hfin, hi1] at hdn
              have hsc_ne : (S.sVal (i.val - 1) - S.sVal r)⁻¹ *
                  (qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3)) ≠ 0 :=
                mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (hsc_trunc (i.val - 1) (by omega))))
                  (mul_ne_zero (qBr_ne_zero S.hq (by omega)) (qBr_ne_zero S.hq (by omega)))
              have hBdn : proj (S.e i.val * S.B * S.e (i.val - 1)) =
                  ((S.sVal (i.val - 1) - S.sVal r)⁻¹ *
                    (qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3)))⁻¹ •
                    U.E i ⟨i.val - 1, by omega⟩ := by
                rw [hdn, smul_smul, inv_mul_cancel₀ hsc_ne, one_smul]
              rw [hBdn]; exact P0.smul_mem _ (hE i ⟨i.val - 1, by omega⟩)
            · rw [map_zero]; exact P0.zero_mem
        have htop : Palg.comap proj = ⊤ := S.hgen (Palg.comap proj) hA hB
        intro x
        obtain ⟨y, rfl⟩ := PeirceCorner.centralProj_surjective (K := K) (he := hidem) hcomm x
        have hy : y ∈ Palg.comap proj := by rw [htop]; trivial
        exact hy
      -- Compress to `R₀`: every element is `a • 1 + b • δc`.
      have hcorner_span : ∀ y : R₀, ∃ a b : K, y = a • (1 : R₀) + b • δc := by
        intro y
        have hy := hspan_Rc y.val
        suffices h : ∀ z, z ∈ Submodule.span K
            (Set.range (fun p : Fin (r + 1) × Fin (r + 1) => U.E p.1 p.2) ∪
             Set.range (fun p : Fin (r + 1) × Fin (r + 1) => U.E p.1 i0 * δ * U.E i0 p.2)) →
            ∃ a b : K, U.E i0 i0 * z * U.E i0 i0 = a • U.E i0 i0 + b • δ by
          obtain ⟨a, b, hab⟩ := h y.val hy
          refine ⟨a, b, ?_⟩
          apply PeirceCorner.ext
          dsimp only [R₀]
          rw [PeirceCorner.val_add, PeirceCorner.val_smul, PeirceCorner.val_smul, PeirceCorner.val_one]
          simpa [y.left_mul, y.right_mul, δc] using hab
        intro z hz
        induction hz using Submodule.span_induction with
        | zero => exact ⟨0, 0, by simp⟩
        | add x₁ x₂ _ _ h₁ h₂ =>
          obtain ⟨a₁, b₁, h₁⟩ := h₁; obtain ⟨a₂, b₂, h₂⟩ := h₂
          refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
          rw [mul_add, add_mul, h₁, h₂, add_smul, add_smul]; abel
        | smul a x _ hx =>
          obtain ⟨a₁, b₁, h⟩ := hx
          refine ⟨a * a₁, a * b₁, ?_⟩
          rw [mul_smul_comm, smul_mul_assoc, h, smul_add, smul_smul, smul_smul]
        | mem x hx =>
          rcases hx with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
          · by_cases hi : i0 = i
            · subst hi
              by_cases hj : j = i0
              · subst hj; exact ⟨1, 0, by rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]; simp⟩
              · exact ⟨0, 0, by rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_right hj]; simp⟩
            · exact ⟨0, 0, by rw [U.mul_eq, ite_eq_right hi, zero_mul]; simp⟩
          · by_cases hi : i0 = i
            · subst hi
              by_cases hj : j = i0
              · subst hj
                refine ⟨0, 1, ?_⟩
                calc
                  U.E i0 i0 * (U.E i0 i0 * δ * U.E i0 i0) * U.E i0 i0
                      = (U.E i0 i0 * U.E i0 i0) * δ * (U.E i0 i0 * U.E i0 i0) := by simp only [mul_assoc]
                  _ = δ := by rw [U.diag_idem i0, hδL, hδR]
                  _ = (0 : K) • U.E i0 i0 + (1 : K) • δ := by simp
              · refine ⟨0, 0, ?_⟩
                calc
                  U.E i0 i0 * (U.E i0 i0 * δ * U.E i0 j) * U.E i0 i0
                      = (U.E i0 i0 * U.E i0 i0) * δ * (U.E i0 j * U.E i0 i0) := by simp only [mul_assoc]
                  _ = 0 := by rw [U.diag_idem i0, U.mul_eq, ite_eq_right hj, mul_zero]
                  _ = (0 : K) • U.E i0 i0 + (0 : K) • δ := by simp
            · refine ⟨0, 0, ?_⟩
              calc
                U.E i0 i0 * (U.E i i0 * δ * U.E i0 j) * U.E i0 i0
                    = (U.E i0 i0 * U.E i i0) * δ * U.E i0 j * U.E i0 i0 := by simp only [mul_assoc]
                _ = 0 := by rw [U.mul_eq, ite_eq_right hi, zero_mul, zero_mul, zero_mul]
                _ = (0 : K) • U.E i0 i0 + (0 : K) • δ := by simp
      -- Check tridiagonality, nonzero superdiagonals, spectral polynomials, and traces of `M_B, M_D`.
      let M_B := eC (proj S.B)
      let M_D := eC (proj S.D)
      have hMB_spec : Polynomial.aeval M_B (splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q)) = 0 := by
        rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, hspecB, map_zero, map_zero]
      have hMD_spec : Polynomial.aeval M_D (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)) = 0 := by
        rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, hspecD, map_zero, map_zero]
      have htridB : ∀ i j : Fin (r + 1), i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
          M_B i j = 0 := by
        intro i j h0 h1 h2; apply PeirceCorner.ext
        change U.E i0 i * proj S.B * U.E j i0 = 0
        have hstep : U.E i0 i * proj S.B * U.E j i0 =
            U.E i0 i * proj (S.e i.val * S.B * S.e j.val) * U.E j i0 := by
          rw [map_mul, map_mul, ← hUdiag i, ← hUdiag j]
          calc
            U.E i0 i * proj S.B * U.E j i0
                = (U.E i0 i * U.E i i) * proj S.B * (U.E j j * U.E j i0) := by
                  rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
            _ = U.E i0 i * (U.E i i * proj S.B * U.E j j) * U.E j i0 := by simp only [mul_assoc]
        rw [hstep, S.B_off_zero (by omega) (by omega) h0 h1 h2, map_zero, mul_zero, zero_mul]
      have htridD : ∀ i j : Fin (r + 1), i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
          M_D i j = 0 := by
        intro i j h0 h1 h2; apply PeirceCorner.ext
        change U.E i0 i * proj S.D * U.E j i0 = 0
        have hstep : U.E i0 i * proj S.D * U.E j i0 =
            U.E i0 i * proj (S.e i.val * S.D * S.e j.val) * U.E j i0 := by
          rw [map_mul, map_mul, ← hUdiag i, ← hUdiag j]
          calc
            U.E i0 i * proj S.D * U.E j i0
                = (U.E i0 i * U.E i i) * proj S.D * (U.E j j * U.E j i0) := by
                  rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
            _ = U.E i0 i * (U.E i i * proj S.D * U.E j j) * U.E j i0 := by simp only [mul_assoc]
        rw [hstep, S.D_off_zero (by omega) (by omega) h0 h1 h2, map_zero, mul_zero, zero_mul]
      have hsupB : ∀ (i : ℕ) (hi : i + 1 < r + 1),
          ∃ u : K, u ≠ 0 ∧ M_B ⟨i, by omega⟩ ⟨i + 1, hi⟩ = u • 1 := by
        intro i hi
        refine ⟨1, one_ne_zero, ?_⟩
        apply PeirceCorner.ext
        change U.E i0 ⟨i, by omega⟩ * proj S.B * U.E ⟨i + 1, hi⟩ i0 = (1 : K) • U.E i0 i0
        have hup := Ptr.toMatrixUnits_step_up (S.sVal r) hd'_proj hsc_trunc i hi
        change U.E ⟨i, by omega⟩ ⟨i + 1, hi⟩ = proj (S.e i * S.B * S.e (i + 1)) at hup
        calc
          U.E i0 ⟨i, by omega⟩ * proj S.B * U.E ⟨i + 1, hi⟩ i0
              = U.E i0 ⟨i, by omega⟩ * (U.E ⟨i, by omega⟩ ⟨i, by omega⟩ * proj S.B *
                  U.E ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) * U.E ⟨i + 1, hi⟩ i0 := by
                have h1 : U.E i0 ⟨i, by omega⟩ * U.E ⟨i, by omega⟩ ⟨i, by omega⟩ =
                    U.E i0 ⟨i, by omega⟩ := by rw [U.mul_eq, ite_eq_left rfl]
                have h2 : U.E ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ * U.E ⟨i + 1, hi⟩ i0 =
                    U.E ⟨i + 1, hi⟩ i0 := by rw [U.mul_eq, ite_eq_left rfl]
                calc
                  U.E i0 ⟨i, by omega⟩ * proj S.B * U.E ⟨i + 1, hi⟩ i0
                      = (U.E i0 ⟨i, by omega⟩ * U.E ⟨i, by omega⟩ ⟨i, by omega⟩) * proj S.B *
                          (U.E ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ * U.E ⟨i + 1, hi⟩ i0) := by rw [h1, h2]
                  _ = _ := by simp only [mul_assoc]
          _ = U.E i0 ⟨i, by omega⟩ * U.E ⟨i, by omega⟩ ⟨i + 1, hi⟩ * U.E ⟨i + 1, hi⟩ i0 := by
                rw [hUdiag ⟨i, by omega⟩, hUdiag ⟨i + 1, hi⟩, ← map_mul, ← map_mul, ← hup]
          _ = U.E i0 i0 := by rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
          _ = (1 : K) • U.E i0 i0 := (one_smul _ _).symm
      have hsupD : ∀ (i : ℕ) (hi : i + 1 < r + 1),
          ∃ u : K, u ≠ 0 ∧ M_D ⟨i, by omega⟩ ⟨i + 1, hi⟩ = u • 1 := by
        intro i hi
        let u : K := -((q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2))⁻¹
        have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (zpow_ne_zero _ q.ne_zero))
        refine ⟨u, hu, ?_⟩
        apply PeirceCorner.ext
        change U.E i0 ⟨i, by omega⟩ * proj S.D * U.E ⟨i + 1, hi⟩ i0 = u • U.E i0 i0
        have hup := Ptr.toMatrixUnits_step_up (S.sVal r) hd'_proj hsc_trunc i hi
        change U.E ⟨i, by omega⟩ ⟨i + 1, hi⟩ = proj (S.e i * S.B * S.e (i + 1)) at hup
        calc
          U.E i0 ⟨i, by omega⟩ * proj S.D * U.E ⟨i + 1, hi⟩ i0
              = U.E i0 ⟨i, by omega⟩ * proj (S.e i * S.D * S.e (i + 1)) * U.E ⟨i + 1, hi⟩ i0 := by
                rw [map_mul, map_mul, ← hUdiag ⟨i, by omega⟩, ← hUdiag ⟨i + 1, hi⟩]
                have h1 : U.E i0 ⟨i, by omega⟩ * U.E ⟨i, by omega⟩ ⟨i, by omega⟩ =
                    U.E i0 ⟨i, by omega⟩ := by rw [U.mul_eq, ite_eq_left rfl]
                have h2 : U.E ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ * U.E ⟨i + 1, hi⟩ i0 =
                    U.E ⟨i + 1, hi⟩ i0 := by rw [U.mul_eq, ite_eq_left rfl]
                calc
                  U.E i0 ⟨i, by omega⟩ * proj S.D * U.E ⟨i + 1, hi⟩ i0
                      = (U.E i0 ⟨i, by omega⟩ * U.E ⟨i, by omega⟩ ⟨i, by omega⟩) * proj S.D *
                          (U.E ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ * U.E ⟨i + 1, hi⟩ i0) := by rw [h1, h2]
                  _ = _ := by simp only [mul_assoc]
          _ = u • (U.E i0 ⟨i, by omega⟩ * U.E ⟨i, by omega⟩ ⟨i + 1, hi⟩ * U.E ⟨i + 1, hi⟩ i0) := by
                rw [S.D_sup (by omega), map_smul, ← hup, mul_smul_comm, smul_mul_assoc]
          _ = u • U.E i0 i0 := by rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
      let c_sum : K := ∑ i ∈ Finset.range (r + 1), awDiagB q tj₁ tj₂ tj₃ tk (2 * i)
      have htrB : Matrix.trace M_B = algebraMap K R₀ c_sum + δc := by
        apply PeirceCorner.ext
        dsimp only [R₀]
        simp only [Matrix.trace, Matrix.diag_apply, c_sum, ← Fin.sum_univ_eq_sum_range,
          PeirceCorner.val_sum, PeirceCorner.val_add, PeirceCorner.val_algebraMap]
        have hterm : ∀ i : Fin (r + 1), (M_B i i).val =
            awDiagB q tj₁ tj₂ tj₃ tk (2 * i.val) • U.E i0 i0 + if i = i0 then δ else 0 := by
          intro i
          change U.E i0 i * proj S.B * U.E i i0 = _
          have hstep : U.E i0 i * proj S.B * U.E i i0 =
              U.E i0 i * proj (S.e i.val * S.B * S.e i.val) * U.E i i0 := by
            rw [map_mul, map_mul, ← hUdiag i]
            calc
              U.E i0 i * proj S.B * U.E i i0
                  = (U.E i0 i * U.E i i) * proj S.B * (U.E i i * U.E i i0) := by
                    rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
              _ = U.E i0 i * (U.E i i * proj S.B * U.E i i) * U.E i i0 := by simp only [mul_assoc]
          rw [hstep]
          by_cases hi0 : i = i0
          · subst hi0; rw [ite_eq_left rfl]
            have hB0 : proj (S.e 0 * S.B * S.e 0) = awDiagB q tj₁ tj₂ tj₃ tk 0 • U.E i0 i0 + δ := by
              rw [hUdiag i0]
              have h0 : S.e 0 * S.B * S.e 0 = awDiagB q tj₁ tj₂ tj₃ tk 0 • S.e 0 + S.N0 := by
                simp only [N0]; abel
              simpa [i0, δ] using congrArg proj h0
            simp only [i0, mul_zero]
            rw [hB0, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, U.diag_idem i0, U.diag_idem i0,
              hδL, hδR]
          · rw [ite_eq_right hi0, add_zero]
            have hiv : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            rw [S.B_diag_pos (by omega) (by omega), hlo0, zero_add, map_smul, ← hUdiag i,
              mul_smul_comm, smul_mul_assoc, U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_ite_eq' Finset.univ i0,
          ite_eq_left (Finset.mem_univ i0)]
      have htrD : Matrix.trace M_D = algebraMap K R₀ c_sum - δc := by
        apply PeirceCorner.ext
        dsimp only [R₀]
        simp only [Matrix.trace, Matrix.diag_apply, c_sum, ← Fin.sum_univ_eq_sum_range,
          PeirceCorner.val_sum, PeirceCorner.val_sub, PeirceCorner.val_algebraMap]
        have hterm : ∀ i : Fin (r + 1), (M_D i i).val =
            awDiagB q tj₁ tj₂ tj₃ tk (2 * i.val) • U.E i0 i0 + if i = i0 then -δ else 0 := by
          intro i
          change U.E i0 i * proj S.D * U.E i i0 = _
          have hstep : U.E i0 i * proj S.D * U.E i i0 =
              U.E i0 i * proj (S.e i.val * S.D * S.e i.val) * U.E i i0 := by
            rw [map_mul, map_mul, ← hUdiag i]
            calc
              U.E i0 i * proj S.D * U.E i i0
                  = (U.E i0 i * U.E i i) * proj S.D * (U.E i i * U.E i i0) := by
                    rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
              _ = U.E i0 i * (U.E i i * proj S.D * U.E i i) * U.E i i0 := by simp only [mul_assoc]
          rw [hstep]
          by_cases hi0 : i = i0
          · subst hi0; rw [ite_eq_left rfl]
            have hD0 : proj (S.e 0 * S.D * S.e 0) = awDiagB q tj₁ tj₂ tj₃ tk 0 • U.E i0 i0 - δ := by
              rw [hUdiag i0]
              simpa [i0, δ] using congrArg proj (S.D_diag_zero_of_lo0 hlo0)
            simp only [i0, mul_zero]
            rw [hD0, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, U.diag_idem i0, U.diag_idem i0,
              hδL, hδR, sub_eq_add_neg]
          · rw [ite_eq_right hi0, add_zero]
            have hiv : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
            rw [S.D_diag_pos_eq_B_diag_of_lo0 hlo0 (by omega) hiv, map_smul, ← hUdiag i,
              mul_smul_comm, smul_mul_assoc, U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_ite_eq' Finset.univ i0,
          ite_eq_left (Finset.mem_univ i0), ← sub_eq_add_neg]
      have hsB_ne : (channelB tj₁ tj₂ tj₃ tk).Nonempty :=
        Finset.card_pos.mp (by rw [card_channelB S.hk]; exact S.dim_pos)
      have hsD_ne : (channelD tj₁ tj₂ tj₃ tk).Nonempty :=
        Finset.card_pos.mp (by rw [card_channelD S.hk]; exact S.dim_pos)
      have h10 : (1 : R₀) = 0 := one_eq_zero_of_sq_eq_smul_of_matrix_splitPoly_pair
        δc (S.sVal r / tq q ^ 2) hδc2 hcorner_span
        (channelB tj₁ tj₂ tj₃ tk) (channelD tj₁ tj₂ tj₃ tk) (chi q)
        (Set.injOn_of_injective (chi_injective S.hq)) hsB_ne
        (Set.injOn_of_injective (chi_injective S.hq)) hsD_ne
        M_B M_D htridB hsupB hMB_spec htridD hsupD hMD_spec
        c_sum htrB htrD (hpair hlo0 r hr)
      have hE00 : U.E i0 i0 = 0 := congrArg PeirceCorner.val h10
      have h1Rc : (1 : Rc) = 0 := by
        rw [← U.sum_diag]
        refine Finset.sum_eq_zero fun i _ => ?_
        calc
          U.E i i = U.E i i0 * U.E i0 i0 * U.E i0 i := by
            rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
          _ = 0 := by rw [hE00, mul_zero, zero_mul]
      exact congrArg PeirceCorner.val h1Rc
    -- Since all `c (r + 1) = 0`, we have `c 0 = 1`, hence `S.d' = S.d' * c 0 = 0`.
    have hc0 : c 0 = 1 := by
      have hsum := sum_lagrangeIdem (a := S.d') hv_inj hrange_ne
      rw [← hsum]
      symm
      refine Finset.sum_eq_single 0 (fun k hk hne => ?_) (fun hnot => by
        exfalso; exact hnot (Finset.mem_range.mpr S.dim_pos))
      rw [Finset.mem_range] at hk
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1]
      exact hc_kill (k - 1) (by omega)
    have hmul0 := mul_lagrangeIdem (a := S.d') hv_inj hspec_d' (i := 0)
    change S.d' * c 0 = v 0 • c 0 at hmul0
    simpa [hc0, v] using hmul0

end AWSectorData

/-- **Abstract Generic Bijectivity of `φ_aw_block` (Conjecture 4.2):**
Whenever the backtrack parameters `sVal` are pairwise distinct and (if `lowA = 0`) the paired
`(B, D)` trace obstruction holds, `φ_aw_block` is a `K`-algebra isomorphism onto `Mat_{d_k}(K)`. -/
theorem awBlock_bijective_of_generic {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃)
    (hsVal_inj : ∀ r₁ r₂, r₁ < r₂ → r₂ + 1 < blockDim tj₁ tj₂ tj₃ tk →
      (awBlockSectorData hq tj₁ tj₂ tj₃ tk hk).sVal r₁ ≠
      (awBlockSectorData hq tj₁ tj₂ tj₃ tk hk).sVal r₂)
    (hpair : lowA tj₁ tj₂ tj₃ tk = 0 → ∀ r, r + 1 < blockDim tj₁ tj₂ tj₃ tk →
      ∀ T_B : Finset ℕ, T_B ⊆ channelB tj₁ tj₂ tj₃ tk → T_B.card = r + 1 →
      ∀ T_D : Finset ℕ, T_D ⊆ channelD tj₁ tj₂ tj₃ tk → T_D.card = r + 1 →
      ∑ b ∈ T_B, chi q b + ∑ d ∈ T_D, chi q d =
        2 * (∑ i ∈ Finset.range (r + 1), awDiagB q tj₁ tj₂ tj₃ tk (2 * i)) →
      (∑ b ∈ T_B, chi q b -
        ∑ i ∈ Finset.range (r + 1), awDiagB q tj₁ tj₂ tj₃ tk (2 * i)) ^ 2 ≠
        (awBlockSectorData hq tj₁ tj₂ tj₃ tk hk).sVal r / tq q ^ 2) :
    Function.Bijective (φ_aw_block hq tj₁ tj₂ tj₃ tk hk) := by
  let S := awBlockSectorData hq tj₁ tj₂ tj₃ tk hk
  have hd'_zero : S.d' = 0 := S.d'_eq_zero_of_generic (awb_specB q tj₁ tj₂ tj₃ tk)
    (awb_specD q tj₁ tj₂ tj₃ tk) hsVal_inj hpair
  have hsB : (channelB tj₁ tj₂ tj₃ tk).Nonempty :=
    Finset.card_pos.mp (by rw [card_channelB hk]; exact blockDim_pos tj₁ tj₂ tj₃ tk)
  exact S.bijective_of_d'_zero hd'_zero (channelB tj₁ tj₂ tj₃ tk) hsB
    (awb_specB q tj₁ tj₂ tj₃ tk) (φ_aw_block hq tj₁ tj₂ tj₃ tk hk)
    (φ_aw_block_surjective hq tj₁ tj₂ tj₃ tk hk)

end CrampeVinetZaimi
