module

public import ChristandlPPT2.TheoremsABC

/-!
# Theorems D, E, F, and G (and Corollary 4.1)

This module proves all unconditional theorems of Section 4 (Theorems D through G) of the manuscript:
- `theoremD_reduction_ball` (Theorem D): Universal `m`-dimensional reduction-map PPT matrix-ball
  inequality `∑_α A_α F₀⁺ A_α ≼ (m - 1) F₀`.
- `corollary_qubit_wire_ppt2` and `corollary_d4_total_bound` (Corollary 4.1): 5-line proof of
  Henry's qubit-wire `PPT^2` theorem in arbitrary outer dimensions, plus `S_F + S_E ≼ 3 F₀` and
  `S_G + S_H ≼ 3 G₀`.
- `theoremE_part1_Aplus_left`, `theoremE_part1_Aplus_right`, `theoremE_part1_scalar`, and
  `theoremE_part2_Aprime` (Theorem E): one-sided open-neighborhood × arbitrary PPT partner
  (Theorem `A⁺`) and complementary pure-`sp(2)` dual (Theorem `A'`).
- `theoremF_part1_cartan_deflation` and `theoremF_part2_horodecki_pbit_sq` (Theorem F):
  Cartan-deflated operator-ball criterion and exact closed-form resolution `Φ_pbit ∘ Φ_pbit ∈ EB`
  at exact Lemma 2 ratio `1`.
- `theoremG_breuer_hall_nogo` (Theorem G): universal Breuer-Hall complete-positivity, PPT, and
  `O(5)`-rotated locally filtered witness no-go theorem for arbitrary `M_{d₁} → M_m → M_4`.
-/

@[expose] public section

namespace ChristandlPPT2

open scoped Matrix BigOperators ComplexOrder

/-! ### Theorem D: Universal `m`-dimensional reduction-map PPT matrix-ball inequality -/

/-- Key 3-line reduction-map PPT positivity lemma: for ANY PPT matrix `C : BiMat r m`,
`Tr_B(C) ⊗ I_m - C ⪰ 0` (i.e. `(id_r ⊗ R_m)(C) ⪰ 0`). -/
lemma reduction_map_ppt_posSemidef {r m : ℕ} {C : BiMat r m}
    (hC : C.PosSemidef) (hCTB : (partialTransposeB C).PosSemidef) :
    LoewnerLE C (kron (partialTraceB C) (1 : Mat m)) := by
  rw [LoewnerLE, posSemidef_iff_re_dotProduct_nonneg]
  refine ⟨?_, fun ψ => ?_⟩
  · change (kron (partialTraceB C) (1 : Mat m) - C)ᴴ = kron (partialTraceB C) (1 : Mat m) - C
    rw [Matrix.conjTranspose_sub, kron_conjTranspose, (partialTraceB_isHermitian hC.isHermitian).eq,
      Matrix.conjTranspose_one, hC.isHermitian.eq]
  · -- Spectral decomposition of `C^{T_B} = ∑_t |z_t⟩⟨z_t|`.
    let z : Fin r × Fin m → Fin r × Fin m → ℂ := fun t p =>
      (Real.sqrt (hCTB.1.eigenvalues t) : ℂ) * (hCTB.1.eigenvectorUnitary : BiMat r m) p t
    have hCTB_eq : ∀ a x b y,
        C (a, x) (b, y) = ∑ t : Fin r × Fin m, z t (a, y) * star (z t (b, x)) := by
      intro a x b y
      have hspec := hCTB.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hent := congrFun (congrFun hspec (a, y)) (b, x)
      simp only [partialTransposeB, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal] at hent
      rw [hent]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t]
      · simp only [↓reduceIte, z, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (hCTB.1.eigenvalues t) : ℂ) * (Real.sqrt (hCTB.1.eigenvalues t) : ℂ)) =
            (hCTB.1.eigenvalues t : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hCTB.eigenvalues_nonneg t)]
        calc
          (hCTB.1.eigenvectorUnitary : BiMat r m) (a, y) t * (hCTB.1.eigenvalues t : ℂ) *
              (starRingEnd ℂ) ((hCTB.1.eigenvectorUnitary : BiMat r m) (b, x) t)
            = (hCTB.1.eigenvectorUnitary : BiMat r m) (a, y) t *
                ((Real.sqrt (hCTB.1.eigenvalues t) : ℂ) * (Real.sqrt (hCTB.1.eigenvalues t) : ℂ)) *
                (starRingEnd ℂ) ((hCTB.1.eigenvectorUnitary : BiMat r m) (b, x) t) := by rw [hsq]
          _ = _ := by ring
      · intro s _ hst; simp [hst]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    -- Let `M t x y := ∑ a, star (ψ (a, x)) * z t (a, y)`. Then
    -- `2 Re ⟨ψ, (Tr_B(C) ⊗ 1 - C) ψ⟩ = ∑_t ∑_{x, y} normSq (M t x y - M t y x) ≥ 0`!
    let M : Fin r × Fin m → Fin m → Fin m → ℂ := fun t x y =>
      ∑ a : Fin r, star (ψ (a, x)) * z t (a, y)
    have hTerm1 : star ψ ⬝ᵥ (kron (partialTraceB C) (1 : Mat m) *ᵥ ψ) =
        ∑ t : Fin r × Fin m, ∑ x : Fin m, ∑ y : Fin m, M t x y * star (M t x y) := by
      have hLHS : star ψ ⬝ᵥ (kron (partialTraceB C) (1 : Mat m) *ᵥ ψ) =
          ∑ a : Fin r, ∑ x : Fin m, ∑ b : Fin r, ∑ y : Fin m, ∑ t : Fin r × Fin m,
            star (ψ (a, x)) * (z t (a, y) * star (z t (b, y))) * ψ (b, x) := by
        rw [dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.star_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp only [kron, kronRect, Matrix.kroneckerMap_apply, Matrix.one_apply, partialTraceB]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, mul_one, hCTB_eq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => by ring
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      have hRHS : ∑ t : Fin r × Fin m, ∑ x : Fin m, ∑ y : Fin m, M t x y * star (M t x y) =
          ∑ a : Fin r, ∑ x : Fin m, ∑ b : Fin r, ∑ y : Fin m, ∑ t : Fin r × Fin m,
            star (ψ (a, x)) * (z t (a, y) * star (z t (b, y))) * ψ (b, x) := by
        have hstep : ∀ t x y, M t x y * star (M t x y) =
            ∑ a : Fin r, ∑ b : Fin r,
              star (ψ (a, x)) * (z t (a, y) * star (z t (b, y))) * ψ (b, x) := by
          intro t x y
          simp only [M, star_sum, star_mul', star_star]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hstep]
        calc
          ∑ t, ∑ x, ∑ y, ∑ a, ∑ b, star (ψ (a, x)) * (z t (a, y) * star (z t (b, y))) * ψ (b, x)
            = ∑ x, ∑ t, ∑ y, ∑ a, ∑ b, star (ψ (a, x)) * (z t (a, y) * star (z t (b, y))) * ψ (b, x) :=
                Finset.sum_comm
          _ = ∑ x, ∑ a, ∑ y, ∑ b, ∑ t, star (ψ (a, x)) * (z t (a, y) * star (z t (b, y))) * ψ (b, x) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                calc
                  ∑ t, ∑ y, ∑ a, ∑ b, _ = ∑ y, ∑ t, ∑ a, ∑ b, _ := Finset.sum_comm
                  _ = ∑ y, ∑ a, ∑ t, ∑ b, _ := Finset.sum_congr rfl fun y _ => Finset.sum_comm
                  _ = ∑ a, ∑ y, ∑ t, ∑ b, _ := Finset.sum_comm
                  _ = ∑ a, ∑ y, ∑ b, ∑ t, _ := Finset.sum_congr rfl fun a _ =>
                        Finset.sum_congr rfl fun y _ => Finset.sum_comm
          _ = ∑ a, ∑ x, ∑ b, ∑ y, ∑ t, star (ψ (a, x)) * (z t (a, y) * star (z t (b, y))) * ψ (b, x) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [hLHS, hRHS]
    have hTerm2 : star ψ ⬝ᵥ (C *ᵥ ψ) =
        ∑ t : Fin r × Fin m, ∑ x : Fin m, ∑ y : Fin m, M t x y * star (M t y x) := by
      have hLHS : star ψ ⬝ᵥ (C *ᵥ ψ) =
          ∑ a : Fin r, ∑ x : Fin m, ∑ b : Fin r, ∑ y : Fin m, ∑ t : Fin r × Fin m,
            star (ψ (a, x)) * (z t (a, y) * star (z t (b, x))) * ψ (b, y) := by
        rw [dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.star_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hCTB_eq a x b y, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      have hRHS : ∑ t : Fin r × Fin m, ∑ x : Fin m, ∑ y : Fin m, M t x y * star (M t y x) =
          ∑ a : Fin r, ∑ x : Fin m, ∑ b : Fin r, ∑ y : Fin m, ∑ t : Fin r × Fin m,
            star (ψ (a, x)) * (z t (a, y) * star (z t (b, x))) * ψ (b, y) := by
        have hstep : ∀ t x y, M t x y * star (M t y x) =
            ∑ a : Fin r, ∑ b : Fin r,
              star (ψ (a, x)) * (z t (a, y) * star (z t (b, x))) * ψ (b, y) := by
          intro t x y
          simp only [M, star_sum, star_mul', star_star]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hstep]
        calc
          ∑ t, ∑ x, ∑ y, ∑ a, ∑ b, star (ψ (a, x)) * (z t (a, y) * star (z t (b, x))) * ψ (b, y)
            = ∑ x, ∑ t, ∑ y, ∑ a, ∑ b, star (ψ (a, x)) * (z t (a, y) * star (z t (b, x))) * ψ (b, y) :=
                Finset.sum_comm
          _ = ∑ x, ∑ a, ∑ y, ∑ b, ∑ t, star (ψ (a, x)) * (z t (a, y) * star (z t (b, x))) * ψ (b, y) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                calc
                  ∑ t, ∑ y, ∑ a, ∑ b, _ = ∑ y, ∑ t, ∑ a, ∑ b, _ := Finset.sum_comm
                  _ = ∑ y, ∑ a, ∑ t, ∑ b, _ := Finset.sum_congr rfl fun y _ => Finset.sum_comm
                  _ = ∑ a, ∑ y, ∑ t, ∑ b, _ := Finset.sum_comm
                  _ = ∑ a, ∑ y, ∑ b, ∑ t, _ := Finset.sum_congr rfl fun a _ =>
                        Finset.sum_congr rfl fun y _ => Finset.sum_comm
          _ = ∑ a, ∑ x, ∑ b, ∑ y, ∑ t, star (ψ (a, x)) * (z t (a, y) * star (z t (b, x))) * ψ (b, y) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [hLHS, hRHS]
    have h2re : 2 * Complex.re (star ψ ⬝ᵥ ((kron (partialTraceB C) (1 : Mat m) - C) *ᵥ ψ)) =
        ∑ t : Fin r × Fin m, ∑ x : Fin m, ∑ y : Fin m, Complex.normSq (M t x y - M t y x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hTerm1, hTerm2]
      simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsym : ∑ x : Fin m, ∑ y : Fin m, Complex.re (M t x y * star (M t x y)) =
          ∑ x : Fin m, ∑ y : Fin m, Complex.re (M t y x * star (M t y x)) := by
        rw [Finset.sum_comm]
      have hsym2 : ∑ x : Fin m, ∑ y : Fin m, Complex.re (M t x y * star (M t y x)) =
          ∑ x : Fin m, ∑ y : Fin m, Complex.re (M t y x * star (M t x y)) := by
        rw [Finset.sum_comm]
      have hcalc : 2 * (∑ x : Fin m, ∑ y : Fin m, Complex.re (M t x y * star (M t x y)) -
            ∑ x : Fin m, ∑ y : Fin m, Complex.re (M t x y * star (M t y x))) =
          ∑ x : Fin m, ∑ y : Fin m,
            (Complex.re (M t x y * star (M t x y)) + Complex.re (M t y x * star (M t y x)) -
             Complex.re (M t x y * star (M t y x)) - Complex.re (M t y x * star (M t x y))) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        linarith [hsym, hsym2]
      have h1 : ∑ x : Fin m, ∑ y : Fin m,
            2 * (Complex.re (M t x y * star (M t x y)) - Complex.re (M t x y * star (M t y x))) =
          2 * (∑ x : Fin m, ∑ y : Fin m, Complex.re (M t x y * star (M t x y)) -
            ∑ x : Fin m, ∑ y : Fin m, Complex.re (M t x y * star (M t y x))) := by
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [h1, hcalc]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hnn : 0 ≤ ∑ t : Fin r × Fin m, ∑ x : Fin m, ∑ y : Fin m,
        Complex.normSq (M t x y - M t y x) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith

/-- **Theorem D (Universal `m`-dimensional reduction-map PPT matrix-ball inequality)**:
For any `d, m ≥ 1`, any PPT `C ∈ (M_d(ℂ) ⊗ M_m(ℂ))_+` with `F₀ := Tr_B(C)`, and any traceless
orthogonal Hermitian basis `{B_α}` (`card = m² - 1`, `Tr(B_α B_β) = m δ_{αβ}`), setting
`A_α := Tr_B(C (I_d ⊗ B_α))`, one has `ker(F₀) ⊆ ker(A_α)` and
`∑_α A_α F₀⁺ A_α ≼ (m - 1) F₀`. -/
theorem theoremD_reduction_ball {d m : ℕ} (hm : 0 < m)
    (C : BiMat d m) (hC : C.PosSemidef) (hCTB : (partialTransposeB C).PosSemidef)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = m * m - 1)
    (B : ι → Mat m) (hBH : ∀ α, (B α).IsHermitian)
    (hBtr : ∀ α, (B α).trace = 0)
    (hBgram : ∀ α β, (B α * B β).trace = if α = β then (m : ℂ) else 0) :
    let F₀ := partialTraceB C
    let hF0 : F₀.PosSemidef := partialTraceB_posSemidef hC
    let A : ι → Mat d := fun α => partialTraceB (C * kron 1 (B α))
    (∀ α v, F₀ *ᵥ v = 0 → A α *ᵥ v = 0) ∧
    LoewnerLE (∑ α : ι, A α * psdPinv F₀ hF0 * A α) (((m : ℝ) - 1) • F₀) := by
  intro F₀ hF0 A
  -- Step 1: Kernel inclusion `ker(F₀) ⊆ ker(A α)`.
  have hker : ∀ α v, F₀ *ᵥ v = 0 → A α *ᵥ v = 0 := by
    intro α v hv
    let em : Fin m → Fin d × Fin m → ℂ := fun a p => if p.2 = a then v p.1 else 0
    have hC_em : ∀ a : Fin m, C *ᵥ em a = 0 := by
      intro a
      have hsum0 : ∑ b : Fin m, Complex.re (star (em b) ⬝ᵥ (C *ᵥ em b)) = 0 := by
        have hsum_eq : ∑ b : Fin m, star (em b) ⬝ᵥ (C *ᵥ em b) = star v ⬝ᵥ (F₀ *ᵥ v) := by
          have hterm : ∀ b : Fin m,
              star (em b) ⬝ᵥ (C *ᵥ em b) = ∑ i : Fin d, star (v i) * ∑ j : Fin d, C (i, b) (j, b) * v j := by
            intro b
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, em]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte]; congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single b]
              · simp
              · intro c _ hcb; simp [hcb]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · intro c _ hcb; simp [hcb]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          simp_rw [hterm, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          simp only [dotProduct, Matrix.mulVec, F₀, partialTraceB, Pi.star_apply, Finset.sum_mul,
            Finset.mul_sum]
        rw [← Complex.re_sum, hsum_eq, hv, dotProduct_zero, Complex.zero_re]
      have hre0 : Complex.re (star (em a) ⬝ᵥ (C *ᵥ em a)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hC.re_dotProduct_nonneg (em b)).mp
          hsum0 a (Finset.mem_univ a)
      have h0 : star (em a) ⬝ᵥ (C *ᵥ em a) = 0 := by
        rw [← posSemidef_re_dotProduct_eq_dotProduct hC.isHermitian (em a), hre0]; simp
      exact (posSemidef_mulVec_eq_zero_iff hC (em a)).mp h0
    ext i
    simp only [A, Matrix.mulVec, dotProduct, partialTraceB, Matrix.mul_apply, kron, kronRect,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Pi.zero_apply]
    have h1 : ∀ j : Fin d,
        (∑ a : Fin m, ∑ k : Fin d, ∑ b : Fin m, C (i, a) (k, b) * ((if k = j then (1 : ℂ) else 0) * B α b a)) * v j =
        ∑ a : Fin m, ∑ b : Fin m, (C (i, a) (j, b) * v j) * B α b a := by
      intro j
      have h2 : ∀ a : Fin m,
          ∑ k : Fin d, ∑ b : Fin m, C (i, a) (k, b) * ((if k = j then (1 : ℂ) else 0) * B α b a) =
          ∑ b : Fin m, C (i, a) (j, b) * B α b a := by
        intro a; rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_mul]
    have hent := congrFun (hC_em b) (i, a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, em, Pi.zero_apply] at hent
    have hcol : ∑ j : Fin d, C (i, a) (j, b) * v j = 0 := by
      have h3 : ∀ j : Fin d,
          ∑ c : Fin m, C (i, a) (j, c) * (if c = b then v j else 0) = C (i, a) (j, b) * v j := by
        intro j; rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; simp [hcb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      simpa [h3] using hent
    rw [hcol, zero_mul]
  refine ⟨hker, ?_⟩
  -- Step 2: Range compression to `r := psdRank F₀ hF0` and whitening `C₀`.
  set r := psdRank F₀ hF0
  set U₀ := psdRangeIso F₀ hF0
  set S := psdRangeSqrt F₀ hF0
  set Si := psdRangeInvSqrt F₀ hF0
  have hS_H : Sᴴ = S := (psdRangeSqrt_isHermitian F₀ hF0).eq
  have hSi_H : Siᴴ = Si := (psdRangeInvSqrt_isHermitian F₀ hF0).eq
  let C₀ : BiMat r m := kronRect (Si * U₀ᴴ) (1 : Mat m) * C * (kronRect (Si * U₀ᴴ) (1 : Mat m))ᴴ
  have hC0_psd : C₀.PosSemidef := hC.mul_mul_conjTranspose_same _
  have hC0_tb : (partialTransposeB C₀).PosSemidef :=
    partialTransposeB_posSemidef_conj_kronRect _ _ hCTB
  have hC0_trB : partialTraceB C₀ = 1 := by
    rw [partialTraceB_conj_kronRect]
    have hconj : (Si * U₀ᴴ)ᴴ = U₀ * Si := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSi_H]
    rw [hconj, Matrix.mul_assoc]
    simpa [Matrix.mul_assoc] using psdRange_whitened_eq_one F₀ hF0
  -- Step 3: Reduction map gives `0 ≼ C₀ ≼ 1`, hence `C₀ * C₀ ≼ C₀`, hence `Tr_B(C₀²) ≼ 1`.
  have hC0_le1 : LoewnerLE C₀ 1 := by
    have h := reduction_map_ppt_posSemidef hC0_psd hC0_tb
    rwa [hC0_trB, kron_one_one] at h
  have hC0_sq_le : LoewnerLE (C₀ * C₀) C₀ := loewner_sq_le_self hC0_psd hC0_le1
  have hTrB_sq_le : LoewnerLE (partialTraceB (C₀ * C₀)) 1 := by
    have h := partialTraceB_loewnerLE hC0_sq_le
    rwa [hC0_trB] at h
  -- Step 4: Expand `C₀ = (1/m) (I_r ⊗ I_m + ∑_α Ã_α ⊗ B_α)`.
  let Atilde : ι → Mat r := fun α => Si * (U₀ᴴ * A α * U₀) * Si
  have hAH : ∀ α, (A α).IsHermitian := fun α =>
    partialTraceB_mul_kron_right_isHermitian hC.isHermitian (hBH α)
  have hC0_expand : (m : ℂ) • C₀ = kron (1 : Mat r) (1 : Mat m) + ∑ α : ι, kron (Atilde α) (B α) := by
    have hcomp := (traceless_ortho_basis_completeness hm hcard B hBH hBtr hBgram).1
    have hAtilde_eq : ∀ α : ι, Atilde α = partialTraceB (C₀ * kron 1 (B α)) := by
      intro α
      have h1 : C₀ * kron 1 (B α) =
          kronRect (Si * U₀ᴴ) (1 : Mat m) * (C * kron 1 (B α)) * (kronRect (Si * U₀ᴴ) (1 : Mat m))ᴴ := by
        simp only [C₀, kron, kronRect_conjTranspose, Matrix.conjTranspose_one]
        calc
          kronRect (Si * U₀ᴴ) (1 : Mat m) * C * kronRect (Si * U₀ᴴ)ᴴ (1 : Mat m) * kronRect (1 : Mat r) (B α)
            = kronRect (Si * U₀ᴴ) (1 : Mat m) * C * (kronRect (Si * U₀ᴴ)ᴴ (1 : Mat m) * kronRect (1 : Mat r) (B α)) := by
                simp only [Matrix.mul_assoc]
          _ = kronRect (Si * U₀ᴴ) (1 : Mat m) * C * (kronRect (1 : Mat d) (B α) * kronRect (Si * U₀ᴴ)ᴴ (1 : Mat m)) := by
                congr 1; rw [kronRect_mul, kronRect_mul, Matrix.mul_one, Matrix.one_mul,
                  Matrix.one_mul, Matrix.mul_one]
          _ = kronRect (Si * U₀ᴴ) (1 : Mat m) * (C * kronRect (1 : Mat d) (B α)) * kronRect (Si * U₀ᴴ)ᴴ (1 : Mat m) := by
                simp only [Matrix.mul_assoc]
      rw [h1, partialTraceB_conj_kronRect]
      simp [Atilde, A, Matrix.conjTranspose_mul, hSi_H, Matrix.mul_assoc]
    ext ⟨i, a⟩ ⟨j, b⟩
    let slice : Mat m := fun x y => C₀ (i, x) (j, y)
    have hexp := congrFun (congrFun (hcomp slice) a) b
    have htr_slice : slice.trace = (1 : Mat r) i j := by
      have := congrFun (congrFun hC0_trB i) j
      simpa [slice, partialTraceB, Matrix.trace, Matrix.diag] using this
    have htr_B : ∀ α : ι, (slice * B α).trace = Atilde α i j := fun α => by
      rw [hAtilde_eq α]
      simp only [partialTraceB, Matrix.trace, Matrix.diag, Matrix.mul_apply, kron, kronRect,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      symm
      rw [Finset.sum_eq_single j]
      · simp [slice]
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply,
      htr_slice, htr_B] at hexp
    simpa only [slice, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply,
      kron, kronRect, Matrix.kroneckerMap_apply] using hexp
  -- Step 5: Compute `m² Tr_B(C₀²) = m (I_r + ∑_α Ã_α²)` and conclude `∑_α Ã_α² ≼ (m - 1) I_r`.
  have hsq_expand : ((m : ℝ) ^ 2) • partialTraceB (C₀ * C₀) =
      (m : ℂ) • ((1 : Mat r) + ∑ α : ι, Atilde α * Atilde α) := by
    have hm2 : ((m : ℝ) ^ 2) • partialTraceB (C₀ * C₀) =
        partialTraceB (((m : ℂ) • C₀) * ((m : ℂ) • C₀)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, partialTraceB_smul]
      ext i j; simp [Complex.real_smul, sq]
    rw [hm2, hC0_expand]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum, kron_mul,
      Matrix.one_mul, Matrix.mul_one, partialTraceB_add, partialTraceB_sum, partialTraceB_kron,
      Matrix.trace_one, Fintype.card_fin]
    have hz1 : ∑ α : ι, (B α).trace • Atilde α = 0 :=
      Finset.sum_eq_zero fun α _ => by rw [hBtr α, zero_smul]
    have hdiag : ∑ α : ι, ∑ β : ι, (B α * B β).trace • (Atilde α * Atilde β) =
        (m : ℂ) • ∑ α : ι, Atilde α * Atilde α := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [hBgram α]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [Ne.symm hβα]
      · intro hα; exact absurd (Finset.mem_univ α) hα
    rw [Finset.sum_add_distrib, hz1, add_zero, zero_add]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [hdiag, smul_add]
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hAt_sq_le : LoewnerLE (∑ α : ι, Atilde α * Atilde α) (((m : ℝ) - 1) • (1 : Mat r)) := by
    have h1 : LoewnerLE (((m : ℝ) ^ 2) • partialTraceB (C₀ * C₀)) (((m : ℝ) ^ 2) • (1 : Mat r)) :=
      loewnerLE_smul_of_nonneg (sq_nonneg _) hTrB_sq_le
    rw [hsq_expand] at h1
    have h2 : LoewnerLE ((1 : Mat r) + ∑ α : ι, Atilde α * Atilde α) ((m : ℝ) • (1 : Mat r)) := by
      have hsc := loewnerLE_smul_of_nonneg (inv_nonneg.mpr (le_of_lt hm_pos_r)) h1
      have hL : ((m : ℝ)⁻¹) • ((m : ℂ) • ((1 : Mat r) + ∑ α : ι, Atilde α * Atilde α)) =
          (1 : Mat r) + ∑ α : ι, Atilde α * Atilde α := by
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
        ext i j
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv,
          Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
      have hR : ((m : ℝ)⁻¹) • (((m : ℝ) ^ 2) • (1 : Mat r)) = (m : ℝ) • (1 : Mat r) := by
        have hsc' : (m : ℝ)⁻¹ * (m : ℝ) ^ 2 = (m : ℝ) := by field_simp [ne_of_gt hm_pos_r]
        rw [smul_smul, hsc']
      rwa [hL, hR] at hsc
    rw [LoewnerLE] at h2 ⊢
    have heq : ((m : ℝ) - 1) • (1 : Mat r) - ∑ α : ι, Atilde α * Atilde α =
        (m : ℝ) • (1 : Mat r) - ((1 : Mat r) + ∑ α : ι, Atilde α * Atilde α) := by
      rw [sub_smul, one_smul]; abel
    rwa [heq]
  -- Step 6: Conjugate back by `U₀ * S`.
  have hconj := loewnerLE_conj hAt_sq_le (U₀ * S)
  have hL : (U₀ * S) * (∑ α : ι, Atilde α * Atilde α) * (U₀ * S)ᴴ =
      ∑ α : ι, A α * psdPinv F₀ hF0 * A α := by
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun α _ => psdRange_reconstruct_quad hF0 (hAH α) (hker α)
  have hR : (U₀ * S) * (((m : ℝ) - 1) • (1 : Mat r)) * (U₀ * S)ᴴ = (((m : ℝ) - 1) • F₀) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_mul, hS_H]
    refine congrArg (((m : ℝ) - 1) • ·) ?_
    calc
      U₀ * S * (S * U₀ᴴ) = U₀ * (S * S) * U₀ᴴ := by simp only [Matrix.mul_assoc]
      _ = U₀ * psdRangeDiag F₀ hF0 * U₀ᴴ := by rw [psdRangeSqrt_sq]
      _ = F₀ := psdRange_eq_self F₀ hF0
  rwa [hL, hR] at hconj

/-! ### Corollary 4.1: Five-line proof of Henry's qubit-wire theorem and universal `d = 4` bound -/

/-- The three Pauli matrices `{σ_x, σ_y, σ_z}` indexed by `Fin 3`. -/
def pauli3 : Fin 3 → Mat 2
  | ⟨0, _⟩ => pauliX
  | ⟨1, _⟩ => pauliY
  | ⟨2, _⟩ => pauliZ

lemma pauli3_isHermitian (α : Fin 3) : (pauli3 α).IsHermitian := by
  fin_cases α
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

lemma pauli3_trace_zero (α : Fin 3) : (pauli3 α).trace = 0 := by
  fin_cases α <;> simp [pauli3, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag]

lemma pauli3_gram (α β : Fin 3) : (pauli3 α * pauli3 β).trace = if α = β then 2 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
  fin_cases α <;> fin_cases β <;>
    simp [pauli3, pauliX, pauliY, pauliZ] <;> norm_num

/-- **Corollary 4.1(1) (Five-line proof of Henry's qubit-wire theorem)**:
For all `d₁, d₂ ≥ 1` and arbitrary PPT linear maps `Φ₁ : M_{d₁} → M_2`, `Φ₂ : M_2 → M_{d₂}`,
their composition `Φ₂ ∘ Φ₁` is entanglement breaking. -/
theorem corollary_qubit_wire_ppt2 {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 2) (Φ₂ : Mat 2 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  have hD1 := theoremD_reduction_ball (by norm_num : 0 < 2) (choi Φ₁) hΦ₁.1 hΦ₁.2
    (by decide : Fintype.card (Fin 3) = 2 * 2 - 1) pauli3 pauli3_isHermitian pauli3_trace_zero pauli3_gram
  let pauli3T : Fin 3 → Mat 2 := fun α => (pauli3 α)ᵀ
  have hT_H : ∀ α, (pauli3T α).IsHermitian := fun α => (pauli3_isHermitian α).transpose
  have hT_tr : ∀ α, (pauli3T α).trace = 0 := fun α => by rw [Matrix.trace_transpose]; exact pauli3_trace_zero α
  have hT_gram : ∀ α β, (pauli3T α * pauli3T β).trace = if α = β then 2 else 0 := fun α β => by
    rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
    exact pauli3_gram α β
  have hswap2_psd : (swapBi (choi Φ₂)).PosSemidef := (swapBi_posSemidef_iff _).mpr hΦ₂.1
  have hswap2_tb : (partialTransposeB (swapBi (choi Φ₂))).PosSemidef := by
    rw [partialTransposeB_posSemidef_iff_partialTransposeA, ← swapBi_partialTransposeB, swapBi_posSemidef_iff]
    exact hΦ₂.2
  have hD2 := theoremD_reduction_ball (by norm_num : 0 < 2) (swapBi (choi Φ₂)) hswap2_psd hswap2_tb
    (by decide : Fintype.card (Fin 3) = 2 * 2 - 1) pauli3T hT_H hT_tr hT_gram
  let F0_2 := partialTraceB (choi Φ₁)
  let F_2 : Fin 3 → Mat d₁ := fun α => partialTraceB (choi Φ₁ * kron 1 (pauli3 α))
  let G0_2 := partialTraceB (swapBi (choi Φ₂))
  let G_2 : Fin 3 → Mat d₂ := fun α => partialTraceB (swapBi (choi Φ₂) * kron 1 (pauli3T α))
  -- Verify `G_2 α = Φ₂ (pauli3 α)` and `2 C_{Φ₂ ∘ Φ₁} = F0_2 ⊗ G0_2 + ∑_α F_2 α ⊗ G_2 α`.
  have hG0_eq : G0_2 = Φ₂ 1 := by
    rw [choi_apply_eq]; ext a b; simp [G0_2, partialTraceA_eq_partialTraceB_swapBi, Matrix.transpose_one, kron_one_one]
  have hG_eq : ∀ α : Fin 3, G_2 α = Φ₂ (pauli3 α) := fun α => by
    rw [choi_apply_eq]
    ext a b
    simp only [G_2, partialTraceB, partialTraceA, Matrix.mul_apply, swapBi, kron, kronRect,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply, pauli3T, Fintype.sum_prod_type]
    have hL : ∑ r : Fin 2, ∑ c : Fin d₂, ∑ s : Fin 2,
        choi Φ₂ (r, a) (s, c) * ((if c = b then (1 : ℂ) else 0) * pauli3 α r s) =
        ∑ r : Fin 2, ∑ s : Fin 2, choi Φ₂ (r, a) (s, b) * pauli3 α r s := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hR : ∑ r : Fin 2, ∑ s : Fin 2, ∑ c : Fin d₂,
        choi Φ₂ (r, a) (s, c) * (pauli3 α r s * if c = b then (1 : ℂ) else 0) =
        ∑ r : Fin 2, ∑ s : Fin 2, choi Φ₂ (r, a) (s, b) * pauli3 α r s := by
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hL, hR]
  have hcomp : (2 : ℝ) • choi (Φ₂.comp Φ₁) = kron F0_2 G0_2 + ∑ α : Fin 3, kron (F_2 α) (G_2 α) := by
    have hexp2 := (traceless_ortho_basis_completeness (by norm_num : 0 < 2)
      (by decide : Fintype.card (Fin 3) = 2 * 2 - 1) pauli3 pauli3_isHermitian pauli3_trace_zero pauli3_gram).1
    ext ⟨i, a⟩ ⟨j, b⟩
    have hE := congrFun (congrFun (congrArg Φ₂ (hexp2 (Φ₁ (Matrix.single i j 1)))) a) b
    simp only [map_smul, map_add, map_sum, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
      smul_eq_mul, Complex.real_smul, choi, LinearMap.comp_apply, kron, kronRect,
      Matrix.kroneckerMap_apply, hG0_eq, hG_eq] at hE ⊢
    have hF0_ij : F0_2 i j = (Φ₁ (Matrix.single i j 1)).trace := by
      simp [F0_2, partialTraceB, choi, Matrix.trace, Matrix.diag]
    have hF_ij : ∀ α : Fin 3, F_2 α i j = (Φ₁ (Matrix.single i j 1) * pauli3 α).trace := fun α => by
      simp only [F_2, partialTraceB, Matrix.mul_apply, kron, kronRect, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type, choi, Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hF0_ij]; simp_rw [hF_ij]
    simpa using hE
  have hsep2 : IsSeparable ((2 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [hcomp]
    refine lemma2_operator_ball F0_2 G0_2 (partialTraceB_posSemidef hΦ₁.1)
      (partialTraceB_posSemidef hswap2_psd) F_2 G_2
      (fun α => partialTraceB_mul_kron_right_isHermitian hΦ₁.1.isHermitian (pauli3_isHermitian α))
      (fun α => partialTraceB_mul_kron_right_isHermitian hswap2_psd.isHermitian (hT_H α))
      hD1.1 hD2.1 1 1 zero_le_one zero_le_one (by norm_num) ?_ ?_
    · simpa [show ((2 : ℝ) - 1) = 1 by norm_num] using hD1.2
    · simpa [show ((2 : ℝ) - 1) = 1 by norm_num] using hD2.2
  have heq : choi (Φ₂.comp Φ₁) = (1 / 2 : ℝ) • ((2 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [smul_smul]; norm_num
  rw [IsEntanglementBreaking, heq]
  exact isSeparable_smul (by norm_num) hsep2

/-- The 15 traceless Clifford-`sp(2)` generators `{γ₁..γ₅, L₁..L₁₀}` indexed by `Fin 15`. -/
def basis15 : Fin 15 → Mat 4 := fun p => basis16 ⟨p.val + 1, by omega⟩

lemma basis15_isHermitian (p : Fin 15) : (basis15 p).IsHermitian :=
  basis16_isHermitian ⟨p.val + 1, by omega⟩

lemma basis15_trace_zero (p : Fin 15) : (basis15 p).trace = 0 := by
  have h := basis16_gram 0 ⟨p.val + 1, by omega⟩
  have hne : (0 : Fin 16) ≠ ⟨p.val + 1, by omega⟩ := fun heq => by
    have := congrArg Fin.val heq; dsimp at this; omega
  simpa [basis15, basis16, hne] using h

lemma basis15_gram (p q : Fin 15) : (basis15 p * basis15 q).trace = if p = q then 4 else 0 := by
  have h := basis16_gram ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩
  have hiff : (⟨p.val + 1, by omega⟩ : Fin 16) = ⟨q.val + 1, by omega⟩ ↔ p = q := by
    constructor
    · intro heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro heq; subst heq; rfl
  simpa [basis15, hiff] using h

/-- **Corollary 4.1(2) (Universal `d = 4` quadratic-form bound)**:
For every PPT map `Φ₁ : M_{d₁} → M_4` and `Φ₂ : M_4 → M_{d₂}` and every gauge `T ∈ GL_4(ℂ)`,
`S_F(T) + S_E(T) ≼ 3 F₀(T)` and `S_G(T) + S_H(T) ≼ 3 G₀(T)`. -/
theorem corollary_d4_total_bound_left {d₁ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ₁ : IsPPT Φ₁) :
    LoewnerLE (SF Φ₁ T hΦ₁.1 + SE Φ₁ T hΦ₁.1) ((3 : ℝ) • F0 Φ₁ T) := by
  have htilde : IsPPT (tildePhi1 Φ₁ T) := isPPT_adMap_comp (T⁻¹ : Mat 4) hΦ₁
  have hD := (theoremD_reduction_ball (by norm_num : 0 < 4) (choi (tildePhi1 Φ₁ T)) htilde.1 htilde.2
    (by decide : Fintype.card (Fin 15) = 4 * 4 - 1) basis15 basis15_isHermitian basis15_trace_zero basis15_gram).2
  have hsum_eq : ∑ p : Fin 15,
      partialTraceB (choi (tildePhi1 Φ₁ T) * kron 1 (basis15 p)) *
      psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) *
      partialTraceB (choi (tildePhi1 Φ₁ T) * kron 1 (basis15 p)) =
      SF Φ₁ T hΦ₁.1 + SE Φ₁ T hΦ₁.1 := by
    rw [sum_fin15_split, SF, SE]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : basis15 ⟨k.val, by omega⟩ = gamma k := by simp [basis15, basis16, k.isLt]
      rw [hk]; rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      have ha : basis15 ⟨a.val + 5, by omega⟩ = Lgen a := by
        have hnot : ¬ (a.val + 5 < 5) := by omega
        simp [basis15, basis16, hnot]
      rw [ha]; rfl
  have h3 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  rw [h3] at hD
  change LoewnerLE (∑ p : Fin 15,
      partialTraceB (choi (tildePhi1 Φ₁ T) * kron 1 (basis15 p)) *
      psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) *
      partialTraceB (choi (tildePhi1 Φ₁ T) * kron 1 (basis15 p))) ((3 : ℝ) • F0 Φ₁ T) at hD
  rwa [hsum_eq] at hD

theorem corollary_d4_total_bound_right {d₂ : ℕ}
    (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (hΦ₂ : IsPPT Φ₂) :
    LoewnerLE (SG Φ₂ T hΦ₂.1 + SH Φ₂ T hΦ₂.1) ((3 : ℝ) • G0 Φ₂ T) := by
  have htilde : IsPPT (tildePhi2 Φ₂ T) := isPPT_comp_adMap (T : Mat 4) hΦ₂
  have hswap_psd : (swapBi (choi (tildePhi2 Φ₂ T))).PosSemidef := (swapBi_posSemidef_iff _).mpr htilde.1
  have hswap_tb : (partialTransposeB (swapBi (choi (tildePhi2 Φ₂ T)))).PosSemidef := by
    rw [partialTransposeB_posSemidef_iff_partialTransposeA, ← swapBi_partialTransposeB, swapBi_posSemidef_iff]
    exact htilde.2
  let basis15T : Fin 15 → Mat 4 := fun p => (basis15 p)ᵀ
  have hD := (theoremD_reduction_ball (by norm_num : 0 < 4) (swapBi (choi (tildePhi2 Φ₂ T))) hswap_psd hswap_tb
    (by decide : Fintype.card (Fin 15) = 4 * 4 - 1) basis15T
    (fun p => (basis15_isHermitian p).transpose)
    (fun p => by rw [Matrix.trace_transpose]; exact basis15_trace_zero p)
    (fun p q => by rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]; exact basis15_gram p q)).2
  have happly : ∀ B : Mat 4,
      partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)) * kron 1 Bᵀ) = tildePhi2 Φ₂ T B := fun B => by
    rw [choi_apply_eq]
    ext a b
    simp only [partialTraceB, partialTraceA, Matrix.mul_apply, swapBi, kron, kronRect,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
    have hL : ∑ r : Fin 4, ∑ c : Fin d₂, ∑ s : Fin 4,
        choi (tildePhi2 Φ₂ T) (r, a) (s, c) * ((if c = b then (1 : ℂ) else 0) * B r s) =
        ∑ r : Fin 4, ∑ s : Fin 4, choi (tildePhi2 Φ₂ T) (r, a) (s, b) * B r s := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hR : ∑ r : Fin 4, ∑ s : Fin 4, ∑ c : Fin d₂,
        choi (tildePhi2 Φ₂ T) (r, a) (s, c) * (B r s * if c = b then (1 : ℂ) else 0) =
        ∑ r : Fin 4, ∑ s : Fin 4, choi (tildePhi2 Φ₂ T) (r, a) (s, b) * B r s := by
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hL, hR]
  have hG0_eq : partialTraceB (swapBi (choi (tildePhi2 Φ₂ T))) = G0 Φ₂ T := by
    have h1 := happly 1
    rw [Matrix.transpose_one, kron_one_one, Matrix.mul_one] at h1
    rw [G0_eq_apply_one]
    exact h1
  have hpinv_eq : psdPinv (partialTraceB (swapBi (choi (tildePhi2 Φ₂ T))))
      (partialTraceB_posSemidef hswap_psd) = psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) := by
    have hgen : ∀ (M N : Mat d₂) (hM : M.PosSemidef) (hN : N.PosSemidef), M = N →
        psdPinv M hM = psdPinv N hN := by
      rintro M _ hM hN rfl; rfl
    exact hgen _ _ _ _ hG0_eq
  have hsum_eq : ∑ p : Fin 15,
      partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)) * kron 1 (basis15T p)) *
      psdPinv (partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)))) (partialTraceB_posSemidef hswap_psd) *
      partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)) * kron 1 (basis15T p)) =
      SG Φ₂ T hΦ₂.1 + SH Φ₂ T hΦ₂.1 := by
    simp_rw [hpinv_eq]
    rw [sum_fin15_split, SG, SH]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : basis15 ⟨k.val, by omega⟩ = gamma k := by simp [basis15, basis16, k.isLt]
      change partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)) * kron 1 (basis15 ⟨k.val, by omega⟩)ᵀ) * _ * _ = _
      rw [happly, hk]; rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      have ha : basis15 ⟨a.val + 5, by omega⟩ = Lgen a := by
        have hnot : ¬ (a.val + 5 < 5) := by omega
        simp [basis15, basis16, hnot]
      change partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)) * kron 1 (basis15 ⟨a.val + 5, by omega⟩)ᵀ) * _ * _ = _
      rw [happly, ha]; rfl
  have h3 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  change LoewnerLE (∑ p : Fin 15,
      partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)) * kron 1 (basis15T p)) *
      psdPinv (partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)))) (partialTraceB_posSemidef hswap_psd) *
      partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)) * kron 1 (basis15T p)))
      ((((4 : ℕ) : ℝ) - 1) • partialTraceB (swapBi (choi (tildePhi2 Φ₂ T)))) at hD
  rw [hsum_eq, h3, hG0_eq] at hD
  exact hD

/-! ### Theorem E: One-sided open-neighborhood × arbitrary PPT (`A⁺`) and pure-`sp(2)` dual (`A'`) -/

/-- **Theorem E(1) (Theorem `A⁺`, left side)**:
If `∃ T ∈ GL_4(ℂ), θ ∈ (0, 1]` with `(1 - 2θ/3)⁻¹ S_F(T) + (3/θ) S_E(T) ≼ F₀(T)`, then
`Φ₂ ∘ Φ₁ ∈ EB` for EVERY arbitrary PPT partner `Φ₂ : M_4 → M_{d₂}`. -/
theorem theoremE_part1_Aplus_left {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂)
    (T : GL (Fin 4) ℂ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hAplus : LoewnerLE ((1 - 2 * θ / 3)⁻¹ • SF Φ₁ T hΦ₁.1 + (3 / θ) • SE Φ₁ T hΦ₁.1) (F0 Φ₁ T)) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  have h1m : 0 < 1 - 2 * θ / 3 := by linarith
  have hth3 : 0 < θ / 3 := by linarith
  -- Unconditional partner convex combination: `(1 - 2θ/3) S_G + (θ/3) S_H ≼ G₀`.
  have hpartner : LoewnerLE ((1 - 2 * θ / 3) • SG Φ₂ T hΦ₂.1 + (θ / 3) • SH Φ₂ T hΦ₂.1) (G0 Φ₂ T) := by
    have hSG := loewnerLE_smul_of_nonneg (by linarith : 0 ≤ 1 - θ) (ppt_SG_le_G0 Φ₂ T hΦ₂)
    have htot := loewnerLE_smul_of_nonneg (le_of_lt hth3) (corollary_d4_total_bound_right Φ₂ T hΦ₂)
    have hsum := loewnerLE_add hSG htot
    have hL : (1 - θ) • SG Φ₂ T hΦ₂.1 + (θ / 3) • (SG Φ₂ T hΦ₂.1 + SH Φ₂ T hΦ₂.1) =
        (1 - 2 * θ / 3) • SG Φ₂ T hΦ₂.1 + (θ / 3) • SH Φ₂ T hΦ₂.1 := by
      rw [smul_add, ← add_assoc, ← add_smul]
      congr 2; ring
    have hR : (1 - θ) • G0 Φ₂ T + (θ / 3) • ((3 : ℝ) • G0 Φ₂ T) = G0 Φ₂ T := by
      rw [smul_smul, ← add_smul]
      have : (1 - θ) + (θ / 3) * 3 = 1 := by ring
      rw [this, one_smul]
    rwa [hL, hR] at hsum
  let c : ℝ := (Real.sqrt (1 - 2 * θ / 3))⁻¹
  let s : ℝ := (Real.sqrt (θ / 3))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr h1m)
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hth3)
  have hc_sq : c ^ 2 = (1 - 2 * θ / 3)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (le_of_lt h1m)]
  have hs_sq : s ^ 2 = 3 / θ := by
    rw [inv_pow, Real.sq_sqrt (le_of_lt hth3), inv_div]
  have hcinv_sq : c⁻¹ ^ 2 = 1 - 2 * θ / 3 := by
    rw [inv_inv, Real.sq_sqrt (le_of_lt h1m)]
  have hsinv_sq : s⁻¹ ^ 2 = θ / 3 := by
    rw [inv_inv, Real.sq_sqrt (le_of_lt hth3)]
  refine theoremB_cs Φ₁ Φ₂ hΦ₁ hΦ₂ T c s hc_pos hs_pos ?_ ?_
  · rwa [hc_sq, hs_sq]
  · rwa [hcinv_sq, hsinv_sq]

/-- **Theorem E(1) (Theorem `A⁺`, right side)**: symmetric statement when `Φ₂` satisfies the
one-sided open-neighborhood bound and `Φ₁` is an arbitrary PPT partner. -/
theorem theoremE_part1_Aplus_right {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂)
    (T : GL (Fin 4) ℂ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hAplus : LoewnerLE ((1 - 2 * θ / 3)⁻¹ • SG Φ₂ T hΦ₂.1 + (3 / θ) • SH Φ₂ T hΦ₂.1) (G0 Φ₂ T)) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  have h1m : 0 < 1 - 2 * θ / 3 := by linarith
  have hth3 : 0 < θ / 3 := by linarith
  have hpartner : LoewnerLE ((1 - 2 * θ / 3) • SF Φ₁ T hΦ₁.1 + (θ / 3) • SE Φ₁ T hΦ₁.1) (F0 Φ₁ T) := by
    have hSF := loewnerLE_smul_of_nonneg (by linarith : 0 ≤ 1 - θ) (ppt_SF_le_F0 Φ₁ T hΦ₁)
    have htot := loewnerLE_smul_of_nonneg (le_of_lt hth3) (corollary_d4_total_bound_left Φ₁ T hΦ₁)
    have hsum := loewnerLE_add hSF htot
    have hL : (1 - θ) • SF Φ₁ T hΦ₁.1 + (θ / 3) • (SF Φ₁ T hΦ₁.1 + SE Φ₁ T hΦ₁.1) =
        (1 - 2 * θ / 3) • SF Φ₁ T hΦ₁.1 + (θ / 3) • SE Φ₁ T hΦ₁.1 := by
      rw [smul_add, ← add_assoc, ← add_smul]
      congr 2; ring
    have hR : (1 - θ) • F0 Φ₁ T + (θ / 3) • ((3 : ℝ) • F0 Φ₁ T) = F0 Φ₁ T := by
      rw [smul_smul, ← add_smul]
      have : (1 - θ) + (θ / 3) * 3 = 1 := by ring
      rw [this, one_smul]
    rwa [hL, hR] at hsum
  let c : ℝ := Real.sqrt (1 - 2 * θ / 3)
  let s : ℝ := Real.sqrt (θ / 3)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h1m
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hth3
  have hc_sq : c ^ 2 = 1 - 2 * θ / 3 := Real.sq_sqrt (le_of_lt h1m)
  have hs_sq : s ^ 2 = θ / 3 := Real.sq_sqrt (le_of_lt hth3)
  have hcinv_sq : c⁻¹ ^ 2 = (1 - 2 * θ / 3)⁻¹ := by rw [inv_pow, hc_sq]
  have hsinv_sq : s⁻¹ ^ 2 = 3 / θ := by rw [inv_pow, hs_sq, inv_div]
  refine theoremB_cs Φ₁ Φ₂ hΦ₁ hΦ₂ T c s hc_pos hs_pos ?_ ?_
  · rwa [hc_sq, hs_sq]
  · rwa [hcinv_sq, hsinv_sq]

/-- **Theorem E(1) scalar specialization**: if `S_F(T) ≼ λ_F F₀(T)` and `S_E(T) ≼ λ_E F₀(T)` with
`λ_F, λ_E ≥ 0` satisfying either (`2 λ_F ≥ λ_E ∧ √λ_F + √(2 λ_E) ≤ 1`) or
(`2 λ_F < λ_E ∧ 3 (λ_F + λ_E) ≤ 1`), then `Φ₂ ∘ Φ₁ ∈ EB` for every arbitrary PPT partner `Φ₂`. -/
theorem theoremE_part1_scalar {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂) (T : GL (Fin 4) ℂ)
    (lamF lamE : ℝ) (_hF0 : 0 ≤ lamF) (hE0 : 0 ≤ lamE)
    (hSF : LoewnerLE (SF Φ₁ T hΦ₁.1) (lamF • F0 Φ₁ T))
    (hSE : LoewnerLE (SE Φ₁ T hΦ₁.1) (lamE • F0 Φ₁ T))
    (hcond : (2 * lamF ≥ lamE ∧ Real.sqrt lamF + Real.sqrt (2 * lamE) ≤ 1) ∨
      (2 * lamF < lamE ∧ 3 * (lamF + lamE) ≤ 1)) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  rcases eq_or_lt_of_le hE0 with rfl | hE_pos
  · -- `lamE = 0`: `S_E ≼ 0`, so `μ₁(T) = 0` and Theorem B applies directly!
    refine theoremB_mu Φ₁ Φ₂ hΦ₁ hΦ₂ T (Or.inl ?_)
    have h0mem : (0 : ENNReal) ∈ {μ : ENNReal | ∃ r : NNReal, μ = (r : ENNReal) ∧
        LoewnerLE (SE Φ₁ T hΦ₁.1) ((r : ℝ) • Delta1 Φ₁ T hΦ₁.1)} :=
      ⟨0, rfl, by simpa using hSE⟩
    exact le_antisymm (sInf_le h0mem) bot_le
  · rcases hcond with ⟨hcmp, hsqrt⟩ | ⟨hcmp, hlin⟩
    · -- `2 λ_F ≥ λ_E > 0`, so `λ_F > 0`. Set `u := √(2 λ_E) / (√λ_F + √(2 λ_E)) ∈ (0, 2/3]` and `θ := 3u/2 ∈ (0, 1]`.
      have hF_pos : 0 < lamF := by linarith
      set sF := Real.sqrt lamF
      set sE := Real.sqrt (2 * lamE)
      have hsF_pos : 0 < sF := Real.sqrt_pos.mpr hF_pos
      have hsE_pos : 0 < sE := Real.sqrt_pos.mpr (by linarith)
      have hden_pos : 0 < sF + sE := by linarith
      let u : ℝ := sE / (sF + sE)
      let θ : ℝ := 3 * u / 2
      have hu_pos : 0 < u := div_pos hsE_pos hden_pos
      have hu_le : u ≤ 2 / 3 := by
        -- `u ≤ 2/3 ↔ 3 sE ≤ 2 (sF + sE) ↔ sE ≤ 2 sF ↔ 2 λ_E ≤ 4 λ_F ↔ λ_E ≤ 2 λ_F`!
        have hsE_le : sE ≤ 2 * sF := by
          have hsq : sE ^ 2 ≤ (2 * sF) ^ 2 := by
            rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * lamE), mul_pow, Real.sq_sqrt (le_of_lt hF_pos)]
            linarith
          nlinarith [sq_nonneg (2 * sF - sE)]
        rw [div_le_iff₀ hden_pos]
        linarith
      have hθ0 : 0 < θ := by dsimp only [θ]; linarith
      have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
      have h1mu : 1 - 2 * θ / 3 = sF / (sF + sE) := by
        have h2th : 2 * θ / 3 = u := by dsimp only [θ]; ring
        rw [h2th]; dsimp only [u]; field_simp [ne_of_gt hden_pos]; ring
      have hcoeff_sum : (1 - 2 * θ / 3)⁻¹ * lamF + (3 / θ) * lamE ≤ 1 := by
        have h1 : (1 - 2 * θ / 3)⁻¹ * lamF = sF * (sF + sE) := by
          rw [h1mu, inv_div]
          have hlamF : lamF = sF * sF := (Real.mul_self_sqrt (le_of_lt hF_pos)).symm
          rw [hlamF]; field_simp [ne_of_gt hsF_pos]
        have h2 : (3 / θ) * lamE = sE * (sF + sE) := by
          have h3th : 3 / θ = 2 / u := by dsimp only [θ]; field_simp [ne_of_gt hu_pos]
          rw [h3th]; dsimp only [u]
          have hlamE : 2 * lamE = sE * sE := (Real.mul_self_sqrt (by linarith)).symm
          have hne : sE ≠ 0 := ne_of_gt hsE_pos
          calc
            2 / (sE / (sF + sE)) * lamE = (2 * lamE) * (sF + sE) / sE := by
              rw [div_div_eq_mul_div]; ring
            _ = (sE * sE) * (sF + sE) / sE := by rw [hlamE]
            _ = sE * (sF + sE) := by field_simp [hne]
        rw [h1, h2]
        have : sF * (sF + sE) + sE * (sF + sE) = (sF + sE) ^ 2 := by ring
        rw [this]
        nlinarith [hsqrt, hden_pos]
      refine theoremE_part1_Aplus_left Φ₁ Φ₂ hΦ₁ hΦ₂ T θ hθ0 hθ1 ?_
      have h1 := loewnerLE_add
        (loewnerLE_smul_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ 1 - 2 * θ / 3)) hSF)
        (loewnerLE_smul_of_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hθ0)) hSE)
      rw [smul_smul, smul_smul, ← add_smul] at h1
      have h2 : LoewnerLE (((1 - 2 * θ / 3)⁻¹ * lamF + (3 / θ) * lamE) • F0 Φ₁ T) (F0 Φ₁ T) := by
        rw [LoewnerLE]
        have hsub : F0 Φ₁ T - ((1 - 2 * θ / 3)⁻¹ * lamF + (3 / θ) * lamE) • F0 Φ₁ T =
            (1 - ((1 - 2 * θ / 3)⁻¹ * lamF + (3 / θ) * lamE)) • F0 Φ₁ T := by
          rw [sub_smul, one_smul]
        rw [hsub]
        exact posSemidef_real_smul (by linarith) (F0_posSemidef Φ₁ T hΦ₁.1)
      exact loewnerLE_trans h1 h2
    · -- `2 λ_F < λ_E`: pick `θ = 1`.
      refine theoremE_part1_Aplus_left Φ₁ Φ₂ hΦ₁ hΦ₂ T 1 zero_lt_one le_rfl ?_
      have h1 := loewnerLE_add
        (loewnerLE_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 - 2 * 1 / 3)⁻¹) hSF)
        (loewnerLE_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 1) hSE)
      rw [smul_smul, smul_smul, ← add_smul] at h1
      have hcoeff : (1 - 2 * (1 : ℝ) / 3)⁻¹ * lamF + 3 / 1 * lamE = 3 * (lamF + lamE) := by ring
      rw [hcoeff] at h1
      have h2 : LoewnerLE ((3 * (lamF + lamE)) • F0 Φ₁ T) (F0 Φ₁ T) := by
        rw [LoewnerLE]
        have hsub : F0 Φ₁ T - (3 * (lamF + lamE)) • F0 Φ₁ T = (1 - 3 * (lamF + lamE)) • F0 Φ₁ T := by
          rw [sub_smul, one_smul]
        rw [hsub]
        exact posSemidef_real_smul (by linarith) (F0_posSemidef Φ₁ T hΦ₁.1)
      exact loewnerLE_trans h1 h2

/-- **Theorem E(2) (Theorem `A'`, complementary `ℂ I_4 ⊕ A_ℂ` dual)**:
If there exists `T ∈ GL_4(ℂ)` such that `F_k(T) = 0` and `G_k(T) = 0` for all `k : Fin 5`, then
`S_E(T) ≼ F₀(T)`, `S_H(T) ≼ G₀(T)`, and `Φ₂ ∘ Φ₁ ∈ EB`. -/
theorem theoremE_part2_Aprime {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂) (T : GL (Fin 4) ℂ)
    (hF0k : ∀ k : Fin 5, Fk Φ₁ T k = 0)
    (hG0k : ∀ k : Fin 5, Gk Φ₂ T k = 0) :
    LoewnerLE (SE Φ₁ T hΦ₁.1) (F0 Φ₁ T) ∧
    LoewnerLE (SH Φ₂ T hΦ₂.1) (G0 Φ₂ T) ∧
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  -- Helper: if `M₀ ⊗ I_4 ± ∑_a X_a ⊗ L_a ⪰ 0` with `ker(M₀) ⊆ ker(X_a)`, then `∑_a X_a M₀⁺ X_a ≼ M₀`.
  have hsp2_ball : ∀ {d : ℕ} (M₀ : Mat d) (hM0 : M₀.PosSemidef) (X : Fin 10 → Mat d),
      (∀ a, (X a).IsHermitian) → (∀ a v, M₀ *ᵥ v = 0 → X a *ᵥ v = 0) →
      (kron M₀ 1 + ∑ a : Fin 10, kron (X a) (Lgen a)).PosSemidef →
      (kron M₀ 1 - ∑ a : Fin 10, kron (X a) (Lgen a)).PosSemidef →
      LoewnerLE (∑ a : Fin 10, X a * psdPinv M₀ hM0 * X a) M₀ := by
    intro d M₀ hM0 X hXH hKer hplus hminus
    set r := psdRank M₀ hM0
    set U₀ := psdRangeIso M₀ hM0
    set S := psdRangeSqrt M₀ hM0
    set Si := psdRangeInvSqrt M₀ hM0
    have hS_H : Sᴴ = S := (psdRangeSqrt_isHermitian M₀ hM0).eq
    have hSi_H : Siᴴ = Si := (psdRangeInvSqrt_isHermitian M₀ hM0).eq
    let Xtilde : Fin 10 → Mat r := fun a => Si * (U₀ᴴ * X a * U₀) * Si
    let H : BiMat r 4 := ∑ a : Fin 10, kron (Xtilde a) (Lgen a)
    have hconj_eq : ∀ sgn : ℂ,
        kronRect (Si * U₀ᴴ) (1 : Mat 4) * (kron M₀ 1 + sgn • ∑ a : Fin 10, kron (X a) (Lgen a)) *
          (kronRect (Si * U₀ᴴ) (1 : Mat 4))ᴴ = 1 + sgn • H := by
      intro sgn
      rw [kronRect_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hSi_H, Matrix.conjTranspose_one]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
        Matrix.sum_mul, kron, kronRect_mul, Matrix.one_mul, Matrix.mul_one]
      rw [psdRange_whitened_eq_one M₀ hM0, ← kron, kron_one_one]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Xtilde, kron, Matrix.mul_assoc]
    have h1plus : (1 + H).PosSemidef := by
      have h := hplus.mul_mul_conjTranspose_same (kronRect (Si * U₀ᴴ) (1 : Mat 4))
      have h' := hconj_eq 1
      rw [one_smul, one_smul] at h'
      rwa [h'] at h
    have h1minus : (1 - H).PosSemidef := by
      have h := hminus.mul_mul_conjTranspose_same (kronRect (Si * U₀ᴴ) (1 : Mat 4))
      have heq : kron M₀ 1 - ∑ a : Fin 10, kron (X a) (Lgen a) =
          kron M₀ 1 + (-1 : ℂ) • ∑ a : Fin 10, kron (X a) (Lgen a) := by
        simp [sub_eq_add_neg]
      rw [heq, hconj_eq (-1)] at h
      simpa [sub_eq_add_neg] using h
    have hH2_le : LoewnerLE (H * H) 1 := loewner_sq_le_one h1minus h1plus
    have htrB_le : LoewnerLE (partialTraceB (H * H)) (partialTraceB (1 : BiMat r 4)) :=
      partialTraceB_loewnerLE hH2_le
    have htrB_H2 : partialTraceB (H * H) = (4 : ℝ) • ∑ a : Fin 10, Xtilde a * Xtilde a := by
      simp only [H, Matrix.sum_mul, Matrix.mul_sum, kron_mul, partialTraceB_sum, partialTraceB_kron]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Lgen_sq a, Matrix.trace_one, Fintype.card_fin]
        ext i j; simp [Complex.real_smul]
      · intro b _ hba
        rw [Lgen_mul_trace_zero hba, zero_smul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have htrB_1 : partialTraceB (1 : BiMat r 4) = (4 : ℝ) • (1 : Mat r) := by
      rw [← kron_one_one r 4, partialTraceB_kron, Matrix.trace_one, Fintype.card_fin]
      ext i j; simp [Complex.real_smul]
    rw [htrB_H2, htrB_1] at htrB_le
    have hXt_le : LoewnerLE (∑ a : Fin 10, Xtilde a * Xtilde a) 1 := by
      have hsc := loewnerLE_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) htrB_le
      simpa [smul_smul] using hsc
    have hconj := loewnerLE_conj hXt_le (U₀ * S)
    have hL : (U₀ * S) * (∑ a : Fin 10, Xtilde a * Xtilde a) * (U₀ * S)ᴴ =
        ∑ a : Fin 10, X a * psdPinv M₀ hM0 * X a := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun a _ => psdRange_reconstruct_quad hM0 (hXH a) (hKer a)
    have hR : (U₀ * S) * (1 : Mat r) * (U₀ * S)ᴴ = M₀ := by
      rw [Matrix.mul_one, Matrix.conjTranspose_mul, hS_H]
      calc
        U₀ * S * (S * U₀ᴴ) = U₀ * (S * S) * U₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = U₀ * psdRangeDiag M₀ hM0 * U₀ᴴ := by rw [psdRangeSqrt_sq]
        _ = M₀ := psdRange_eq_self M₀ hM0
    rwa [hL, hR] at hconj
  -- Apply `hsp2_ball` to `Φ₁` and `Φ₂`.
  have hSE_le : LoewnerLE (SE Φ₁ T hΦ₁.1) (F0 Φ₁ T) := by
    have htilde : IsPPT (tildePhi1 Φ₁ T) := isPPT_adMap_comp (T⁻¹ : Mat 4) hΦ₁
    have hexp : (4 : ℝ) • choi (tildePhi1 Φ₁ T) =
        kron (F0 Φ₁ T) 1 + ∑ a : Fin 10, kron (Ea Φ₁ T a) (Lgen a) := by
      have h := choi_tildePhi1_expand Φ₁ T
      have hz : ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hF0k k, kron_zero_left]
      rw [hz, add_zero] at h
      have h4 : (4 : ℝ) • choi (tildePhi1 Φ₁ T) = (4 : ℂ) • choi (tildePhi1 Φ₁ T) := by
        ext p q; simp [Complex.real_smul]
      rw [h4]; exact h
    have hplus : (kron (F0 Φ₁ T) 1 + ∑ a : Fin 10, kron (Ea Φ₁ T a) (Lgen a)).PosSemidef := by
      rw [← hexp]; exact posSemidef_real_smul (by norm_num) htilde.1
    have hminus : (kron (F0 Φ₁ T) 1 - ∑ a : Fin 10, kron (Ea Φ₁ T a) (Lgen a)).PosSemidef := by
      have hconj : kron (1 : Mat d₁) Vsympᴴ * ((4 : ℝ) • partialTransposeB (choi (tildePhi1 Φ₁ T))) *
          (kron (1 : Mat d₁) Vsympᴴ)ᴴ =
          kron (F0 Φ₁ T) 1 - ∑ a : Fin 10, kron (Ea Φ₁ T a) (Lgen a) := by
        rw [← partialTransposeB_rsmul, hexp, partialTransposeB_add, partialTransposeB_kron,
          partialTransposeB_sum, Matrix.transpose_one, kron_conjTranspose, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
          partialTransposeB_kron, kron_mul, Matrix.one_mul, Matrix.mul_one, Vsymp_unitary]
        have hLa : ∀ a : Fin 10, Vsympᴴ * (Lgen a)ᵀ * Vsymp = -Lgen a := tau_Lgen
        simp only [hLa, kron_neg_right, Finset.sum_neg_distrib, sub_eq_add_neg]
      rw [← hconj]
      exact (posSemidef_real_smul (by norm_num : (0 : ℝ) ≤ 4) htilde.2).mul_mul_conjTranspose_same _
    exact hsp2_ball (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) (Ea Φ₁ T)
      (Ea_isHermitian Φ₁ T hΦ₁.1) (cp_left_ker_inclusions Φ₁ T hΦ₁.1).2 hplus hminus
  have hSH_le : LoewnerLE (SH Φ₂ T hΦ₂.1) (G0 Φ₂ T) := by
    have htilde : IsPPT (tildePhi2 Φ₂ T) := isPPT_comp_adMap (T : Mat 4) hΦ₂
    have hexp : (4 : ℝ) • choi (tildePhi2 Φ₂ T) =
        kron 1 (G0 Φ₂ T) + ∑ a : Fin 10, kron (Lgen a)ᵀ (Ha Φ₂ T a) := by
      have h := choi_tildePhi2_expand Φ₂ T
      have hz : ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hG0k k, kron_zero_right]
      rw [hz, add_zero] at h
      have h4 : (4 : ℝ) • choi (tildePhi2 Φ₂ T) = (4 : ℂ) • choi (tildePhi2 Φ₂ T) := by
        ext p q; simp [Complex.real_smul]
      rw [h4]; exact h
    have hTA : (partialTransposeA (choi (tildePhi2 Φ₂ T))).PosSemidef :=
      (partialTransposeB_posSemidef_iff_partialTransposeA _).mp htilde.2
    have hplus : (kron (G0 Φ₂ T) 1 + ∑ a : Fin 10, kron (Ha Φ₂ T a) (Lgen a)).PosSemidef := by
      have h4 : (4 : ℝ) • partialTransposeA (choi (tildePhi2 Φ₂ T)) =
          kron 1 (G0 Φ₂ T) + ∑ a : Fin 10, kron (Lgen a) (Ha Φ₂ T a) := by
        have h' : (4 : ℝ) • partialTransposeA (choi (tildePhi2 Φ₂ T)) =
            partialTransposeA ((4 : ℝ) • choi (tildePhi2 Φ₂ T)) := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
        rw [h', hexp, partialTransposeA_add, partialTransposeA_kron, partialTransposeA_sum,
          Matrix.transpose_one]
        refine congrArg (kron 1 (G0 Φ₂ T) + ·) ?_
        exact Finset.sum_congr rfl fun a _ => by rw [partialTransposeA_kron, Matrix.transpose_transpose]
      have hswap : kron (G0 Φ₂ T) 1 + ∑ a : Fin 10, kron (Ha Φ₂ T a) (Lgen a) =
          swapBi ((4 : ℝ) • partialTransposeA (choi (tildePhi2 Φ₂ T))) := by
        rw [h4]; ext ⟨a, i⟩ ⟨b, j⟩
        simp [swapBi, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.sum_apply, mul_comm]
      rw [hswap]
      exact (swapBi_posSemidef_iff _).mpr (posSemidef_real_smul (by norm_num) hTA)
    have hminus : (kron (G0 Φ₂ T) 1 - ∑ a : Fin 10, kron (Ha Φ₂ T a) (Lgen a)).PosSemidef := by
      have hconj : kron Vsympᴴ (1 : Mat d₂) * ((4 : ℝ) • choi (tildePhi2 Φ₂ T)) *
          (kron Vsympᴴ (1 : Mat d₂))ᴴ =
          kron 1 (G0 Φ₂ T) - ∑ a : Fin 10, kron (Lgen a) (Ha Φ₂ T a) := by
        rw [hexp, kron_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, kron_mul,
          Matrix.one_mul, Matrix.mul_one, Vsymp_unitary]
        have hLa : ∀ a : Fin 10, Vsympᴴ * (Lgen a)ᵀ * Vsymp = -Lgen a := tau_Lgen
        simp only [hLa, kron_neg_left, Finset.sum_neg_distrib, sub_eq_add_neg]
      have hswap : kron (G0 Φ₂ T) 1 - ∑ a : Fin 10, kron (Ha Φ₂ T a) (Lgen a) =
          swapBi (kron Vsympᴴ (1 : Mat d₂) * ((4 : ℝ) • choi (tildePhi2 Φ₂ T)) *
            (kron Vsympᴴ (1 : Mat d₂))ᴴ) := by
        rw [hconj]; ext ⟨a, i⟩ ⟨b, j⟩
        simp [swapBi, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.sum_apply, mul_comm]
      rw [hswap]
      exact (swapBi_posSemidef_iff _).mpr
        ((posSemidef_real_smul (by norm_num : (0 : ℝ) ≤ 4) htilde.1).mul_mul_conjTranspose_same _)
    exact hsp2_ball (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) (Ha Φ₂ T)
      (Ha_isHermitian Φ₂ T hΦ₂.1) (cp_right_ker_inclusions Φ₂ T hΦ₂.1).2 hplus hminus
  refine ⟨hSE_le, hSH_le, ?_⟩
  have hcomp : (4 : ℝ) • choi (Φ₂.comp Φ₁) =
      kron (F0 Φ₁ T) (G0 Φ₂ T) + ∑ a : Fin 10, kron (Ea Φ₁ T a) (Ha Φ₂ T a) := by
    have h := choi_compose_clifford_sp2 Φ₁ Φ₂ T
    have hz : ∑ k : Fin 5, kron (Fk Φ₁ T k) (Gk Φ₂ T k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hF0k k, kron_zero_left]
    rw [hz, add_zero] at h
    have h4 : (4 : ℝ) • choi (Φ₂.comp Φ₁) = (4 : ℂ) • choi (Φ₂.comp Φ₁) := by
      ext p q; simp [Complex.real_smul]
    rw [h4]; exact h
  have hsep4 : IsSeparable ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [hcomp]
    exact lemma2_operator_ball (F0 Φ₁ T) (G0 Φ₂ T)
      (F0_posSemidef Φ₁ T hΦ₁.1) (G0_posSemidef Φ₂ T hΦ₂.1)
      (Ea Φ₁ T) (Ha Φ₂ T) (Ea_isHermitian Φ₁ T hΦ₁.1) (Ha_isHermitian Φ₂ T hΦ₂.1)
      (cp_left_ker_inclusions Φ₁ T hΦ₁.1).2 (cp_right_ker_inclusions Φ₂ T hΦ₂.1).2
      1 1 zero_le_one zero_le_one (by norm_num)
      (by rw [one_smul]; exact hSE_le) (by rw [one_smul]; exact hSH_le)
  have heq : choi (Φ₂.comp Φ₁) = (1 / 4 : ℝ) • ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [smul_smul]; norm_num
  rw [IsEntanglementBreaking, heq]
  exact isSeparable_smul (by norm_num) hsep4

/-! ### Theorem F: Cartan-deflated operator-ball criterion and exact `Horodecki_Pbit_R8^2 ∈ Sep` -/

/-- **Theorem F(1) (Cartan-deflated operator-ball criterion)**:
If `S_Cartan ∈ Sep` and `W - S_Cartan` satisfies Lemma 2's hypotheses, then `W ∈ Sep`. -/
theorem theoremF_part1_cartan_deflation {dA dB m : ℕ}
    (W S_Cartan : BiMat dA dB) (hCartan : IsSeparable S_Cartan)
    (P : Mat dA) (Q : Mat dB) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (A : Fin m → Mat dA) (B : Fin m → Mat dB)
    (hHA : ∀ k, (A k).IsHermitian) (hHB : ∀ k, (B k).IsHermitian)
    (hKerA : ∀ k v, P *ᵥ v = 0 → A k *ᵥ v = 0)
    (hKerB : ∀ k v, Q *ᵥ v = 0 → B k *ᵥ v = 0)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * β ≤ 1)
    (hA : LoewnerLE (∑ k : Fin m, A k * psdPinv P hP * A k) (α • P))
    (hB : LoewnerLE (∑ k : Fin m, B k * psdPinv Q hQ * B k) (β • Q))
    (hR : W - S_Cartan = kron P Q + ∑ k : Fin m, kron (A k) (B k)) :
    IsSeparable W := by
  have hsepR : IsSeparable (W - S_Cartan) := by
    rw [hR]
    exact lemma2_operator_ball P Q hP hQ A B hHA hHB hKerA hKerB α β hα hβ hαβ hA hB
  have hW : W = S_Cartan + (W - S_Cartan) := by abel
  rw [hW]
  exact isSeparable_add hCartan hsepR

/-- Single-qubit Pauli matrices `{I, X, Y, Z}` indexed by `Fin 4`. -/
def pauli1Q (a : Fin 4) : Mat 2 :=
  if a = 0 then pauliI
  else if a = 1 then pauliX
  else if a = 2 then pauliY
  else pauliZ

lemma pauli1Q_transpose (k : Fin 4) :
    (pauli1Q k)ᵀ = (if k = 2 then (-1 : ℂ) else 1) • pauli1Q k := by
  ext p q
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases p <;> fin_cases q <;>
    simp [pauli1Q, pauliI, pauliX, pauliY, pauliZ]

lemma pauli1Q_mul_trace (k l : Fin 4) :
    (pauli1Q k * pauli1Q l).trace = if k = l then 2 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
  fin_cases k <;> fin_cases l <;>
    simp [pauli1Q, pauliI, pauliX, pauliY, pauliZ] <;> norm_num

lemma pauli1Q_complete (i j p q : Fin 2) :
    ∑ a : Fin 4, pauli1Q a j i * pauli1Q a p q = if i = p ∧ j = q then (2 : ℂ) else 0 := by
  simp only [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    simp [pauli1Q, pauliI, pauliX, pauliY, pauliZ] <;> norm_num

/-- Two-qubit Pauli operators on `M_4(ℂ)` using `kron2`. -/
def pauli2Q (a b : Fin 4) : Mat 4 :=
  kron2 (pauli1Q a) (pauli1Q b)

lemma pauli2Q_transpose (a b : Fin 4) :
    (pauli2Q a b)ᵀ = ((if a = 2 then (-1 : ℂ) else 1) * (if b = 2 then (-1 : ℂ) else 1)) • pauli2Q a b := by
  simp only [pauli2Q, kron2_transpose, pauli1Q_transpose]
  ext p q; simp [kron2]

lemma pauli2Q_gram (a b c d : Fin 4) :
    (pauli2Q a b * (pauli2Q c d)ᵀ).trace =
      if a = c ∧ b = d then (if a = 2 then -1 else 1) * (if b = 2 then -1 else 1) * (4 : ℂ) else 0 := by
  rw [pauli2Q_transpose c d, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    pauli2Q, pauli2Q, kron2_mul, kron2_trace, pauli1Q_mul_trace, pauli1Q_mul_trace]
  by_cases hac : a = c <;> by_cases hbd : b = d
  · subst hac; subst hbd; simp; split_ifs <;> norm_num
  · simp [hac, hbd]
  · simp [hac, hbd]
  · simp [hac, hbd]

lemma single_eq_pauli2Q_sum (i j : Fin 4) :
    (4 : ℂ) • Matrix.single i j (1 : ℂ) =
      ∑ a : Fin 4, ∑ b : Fin 4, (pauli2Q a b) j i • pauli2Q a b := by
  have hfin4_eq : ∀ x y : Fin 4, (x = y) ↔ (fin4Hi x = fin4Hi y ∧ fin4Lo x = fin4Lo y) := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  ext p q
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul, pauli2Q, kron2]
  have hfac : ∑ a : Fin 4, ∑ b : Fin 4,
        (pauli1Q a (fin4Hi j) (fin4Hi i) * pauli1Q b (fin4Lo j) (fin4Lo i)) *
        (pauli1Q a (fin4Hi p) (fin4Hi q) * pauli1Q b (fin4Lo p) (fin4Lo q)) =
      (∑ a : Fin 4, pauli1Q a (fin4Hi j) (fin4Hi i) * pauli1Q a (fin4Hi p) (fin4Hi q)) *
      (∑ b : Fin 4, pauli1Q b (fin4Lo j) (fin4Lo i) * pauli1Q b (fin4Lo p) (fin4Lo q)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hfac, pauli1Q_complete, pauli1Q_complete]
  by_cases hp : i = p <;> by_cases hq : j = q
  · subst hp; subst hq; simp; norm_num
  · have hne : ¬ (fin4Hi j = fin4Hi q ∧ fin4Lo j = fin4Lo q) := fun h => hq ((hfin4_eq j q).mpr h)
    by_cases hhi : fin4Hi j = fin4Hi q
    · have hlo : fin4Lo j ≠ fin4Lo q := fun h => hne ⟨hhi, h⟩
      simp [hp, hq, hlo]
    · simp [hp, hq, hhi]
  · have hne : ¬ (fin4Hi i = fin4Hi p ∧ fin4Lo i = fin4Lo p) := fun h => hp ((hfin4_eq i p).mpr h)
    by_cases hhi : fin4Hi i = fin4Hi p
    · have hlo : fin4Lo i ≠ fin4Lo p := fun h => hne ⟨hhi, h⟩
      simp [hp, hlo]
    · simp [hp, hhi]
  · have hne : ¬ (fin4Hi i = fin4Hi p ∧ fin4Lo i = fin4Lo p) := fun h => hp ((hfin4_eq i p).mpr h)
    by_cases hhi : fin4Hi i = fin4Hi p
    · have hlo : fin4Lo i ≠ fin4Lo p := fun h => hne ⟨hhi, h⟩
      simp [hp, hlo]
    · simp [hp, hhi]

/-- The canonical Horodecki Hadamard private-bit state `ρ_pbit` (`p = 2 - √2`) in exact Pauli form
(Section 4.3, `16 ρ_pbit`). -/
noncomputable def pbitKeyWeight : ℝ := 2 - Real.sqrt 2

noncomputable def rhoPbit16 : BiMat 4 4 :=
  let p : ℝ := pbitKeyWeight
  let q : ℝ := p / Real.sqrt 2
  let h : ℝ := p / 2
  kron (pauli2Q 0 0) (pauli2Q 0 0) +
  ((2 * p - 1 : ℝ) : ℂ) • kron (pauli2Q 3 0) (pauli2Q 3 0) +
  (q : ℂ) • (kron (pauli2Q 0 3) (pauli2Q 0 3) - kron (pauli2Q 3 3) (pauli2Q 3 3)) +
  (h : ℂ) • (kron (pauli2Q 1 0) (pauli2Q 1 3) + kron (pauli2Q 1 3) (pauli2Q 1 0) +
    kron (pauli2Q 1 1) (pauli2Q 1 1) + kron (pauli2Q 1 2) (pauli2Q 1 2)) -
  (h : ℂ) • (kron (pauli2Q 2 0) (pauli2Q 2 3) + kron (pauli2Q 2 3) (pauli2Q 2 0) +
    kron (pauli2Q 2 1) (pauli2Q 2 1) + kron (pauli2Q 2 2) (pauli2Q 2 2))

/-- The trace-1 normalized Horodecki Hadamard private-bit state `ρ_pbit`. -/
noncomputable def rhoPbit : BiMat 4 4 := (1 / 16 : ℂ) • rhoPbit16

/-- The Horodecki Hadamard private-bit channel `Φ_pbit : M_4(ℂ) → M_4(ℂ)` with `C_{Φ_pbit} = 4 ρ_pbit`. -/
lemma phiPbit_map_add (X Y : Mat 4) :
    partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron (X + Y)ᵀ 1) =
      partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron Xᵀ 1) +
      partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron Yᵀ 1) := by
  rw [Matrix.transpose_add]
  have hka : kron (Xᵀ + Yᵀ) (1 : Mat 4) = kron Xᵀ 1 + kron Yᵀ 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp only [kron, kronRect, Matrix.kroneckerMap_apply, Matrix.add_apply, add_mul]
  rw [hka, Matrix.mul_add]
  ext a b; simp only [partialTraceA, Matrix.add_apply, Finset.sum_add_distrib]

lemma phiPbit_map_smul (c : ℂ) (X : Mat 4) :
    partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron (c • X)ᵀ 1) =
      c • partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron Xᵀ 1) := by
  rw [Matrix.transpose_smul]
  have hks : kron (c • Xᵀ) (1 : Mat 4) = c • kron Xᵀ 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [kron, kronRect, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hks, Matrix.mul_smul]
  ext a b; simp only [partialTraceA, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

noncomputable def phiPbit : Mat 4 →ₗ[ℂ] Mat 4 where
  toFun X := partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron Xᵀ 1)
  map_add' := phiPbit_map_add
  map_smul' := phiPbit_map_smul

lemma choi_phiPbit : choi phiPbit = (1 / 4 : ℂ) • rhoPbit16 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choi, phiPbit, LinearMap.coe_mk, AddHom.coe_mk, partialTraceA, Matrix.mul_apply, kron,
    kronRect, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.single,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro k _ hkj
      refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro l _ hli
    refine Finset.sum_eq_zero fun k _ => ?_
    refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm hli]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Classical dephasing Choi operator `D_cl = 4 ∑_{i=0}^3 |ii⟩⟨ii| = II⊗II + IZ⊗IZ + ZZ⊗ZZ + ZI⊗ZI`. -/
def Dcl : BiMat 4 4 :=
  (4 : ℂ) • choi dephasingMap

lemma Dcl_isSeparable : IsSeparable Dcl := by
  have heq : Dcl = (4 : ℝ) • choi dephasingMap := by ext p q; simp [Dcl, Complex.real_smul]
  rw [heq]
  exact isSeparable_smul (by norm_num) dephasingMap_isSeparable

lemma Dcl_pauli_identity :
    Dcl = kron (pauli2Q 0 0) (pauli2Q 0 0) + kron (pauli2Q 0 3) (pauli2Q 0 3) +
      kron (pauli2Q 3 3) (pauli2Q 3 3) + kron (pauli2Q 3 0) (pauli2Q 3 0) := by
  have hdiag : ∀ (p q : Fin 4), p ≠ q →
      pauli2Q 0 0 p q = 0 ∧ pauli2Q 0 3 p q = 0 ∧ pauli2Q 3 3 p q = 0 ∧ pauli2Q 3 0 p q = 0 := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;>
      first | exact absurd rfl hpq | simp [pauli2Q, pauli1Q, kron2, fin4Hi, fin4Lo, pauliI, pauliZ]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab
      fin_cases i <;> fin_cases a <;>
        simp [Dcl, dephasingMap_choi, pauli2Q, pauli1Q, kron, kronRect, kron2, fin4Hi, fin4Lo,
          pauliI, pauliZ, Matrix.single, Fin.sum_univ_four] <;>
        norm_num
    · have ha := hdiag a b hab
      simp only [Dcl, dephasingMap_choi, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
        kron, kronRect, Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
        ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, mul_zero, add_zero]
      have h0 : ∑ k : Fin 4, (if k = i ∧ k = i then (1 : ℂ) else 0) *
          (if k = a ∧ k = b then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have : ¬ (k = a ∧ k = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
          simp [this]
      rw [h0, mul_zero]
  · have hi := hdiag i j hij
    simp only [Dcl, dephasingMap_choi, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
      kron, kronRect, Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, zero_mul, add_zero]
    have h0 : ∑ k : Fin 4, (if k = i ∧ k = j then (1 : ℂ) else 0) *
        (if k = a ∧ k = b then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : ¬ (k = i ∧ k = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
        simp [this]
    rw [h0, mul_zero]

/-- The 10 residual Pauli terms of `R_Lem2` in Theorem F(2). -/
def pbitResPauli : Fin 10 → Mat 4
  | ⟨0, _⟩ => pauli2Q 0 3  -- IZ
  | ⟨1, _⟩ => pauli2Q 3 3  -- ZZ
  | ⟨2, _⟩ => pauli2Q 1 0  -- XI
  | ⟨3, _⟩ => pauli2Q 1 1  -- XX
  | ⟨4, _⟩ => pauli2Q 1 2  -- XY
  | ⟨5, _⟩ => pauli2Q 1 3  -- XZ
  | ⟨6, _⟩ => pauli2Q 2 0  -- YI
  | ⟨7, _⟩ => pauli2Q 2 1  -- YX
  | ⟨8, _⟩ => pauli2Q 2 2  -- YY
  | ⟨9, _⟩ => pauli2Q 2 3  -- YZ

/-- Exact coefficients `γ_ℓ` of `R_Lem2` in Theorem F(2). -/
noncomputable def pbitResCoeff (ℓ : Fin 10) : ℝ :=
  let a : ℝ := 6 - 4 * Real.sqrt 2
  let β : ℝ := 17 - 12 * Real.sqrt 2
  match ℓ with
  | ⟨0, _⟩ => (a / 2 - β) / (1 - β)
  | ⟨1, _⟩ => (a / 2 - β) / (1 - β)
  | ⟨2, _⟩ => (a / 4) / (1 - β)
  | ⟨3, _⟩ => (a / 4) / (1 - β)
  | ⟨4, _⟩ => -(a / 4) / (1 - β)
  | ⟨5, _⟩ => (a / 4) / (1 - β)
  | ⟨6, _⟩ => -(a / 4) / (1 - β)
  | ⟨7, _⟩ => -(a / 4) / (1 - β)
  | ⟨8, _⟩ => (a / 4) / (1 - β)
  | ⟨9, _⟩ => -(a / 4) / (1 - β)

/-- Deflated residual operator `R_Lem2 = I_4 ⊗ I_4 + ∑_{ℓ=1}^{10} γ_ℓ P_ℓ ⊗ P_ℓ`. -/
noncomputable def R_Lem2 : BiMat 4 4 :=
  kron (1 : Mat 4) (1 : Mat 4) + ∑ ℓ : Fin 10, (pbitResCoeff ℓ : ℂ) • kron (pbitResPauli ℓ) (pbitResPauli ℓ)

lemma pbitResPauli_isHermitian (ℓ : Fin 10) : (pbitResPauli ℓ).IsHermitian := by
  fin_cases ℓ <;>
    exact by
      change (_ : Mat 4)ᴴ = _
      simp [pbitResPauli, pauli2Q, pauli1Q, kron2_conjTranspose, pauliI_isHermitian.eq,
        pauliX_isHermitian.eq, pauliY_isHermitian.eq, pauliZ_isHermitian.eq]

lemma pbitResPauli_sq (ℓ : Fin 10) : pbitResPauli ℓ * pbitResPauli ℓ = 1 := by
  fin_cases ℓ <;>
    simp [pbitResPauli, pauli2Q, pauli1Q, kron2_mul, pauliI_mul, pauliX_sq, pauliY_sq, pauliZ_sq, kron2_one]

/-- **Theorem F(2) (Exact closed-form resolution of `Horodecki_Pbit_R8^2 ∈ Sep`)**:
The normalized Choi matrix `C_pbit² := (1/4) C_{Φ_pbit ∘ Φ_pbit}` obeys the exact closed-form
Cartan-deflated identity
`16 C_pbit² = (17 - 12√2) D_cl + (12√2 - 16) R_Lem2`,
where `R_Lem2` attains exact Lemma 2 threshold `∑ |γ_ℓ| = 1`, proving `Φ_pbit ∘ Φ_pbit ∈ EB`. -/
theorem theoremF_part2_horodecki_pbit_sq :
    let β : ℝ := 17 - 12 * Real.sqrt 2
    (4 : ℂ) • choi (phiPbit.comp phiPbit) = (β : ℂ) • Dcl + ((1 - β : ℝ) : ℂ) • R_Lem2 ∧
    (∑ ℓ : Fin 10, |pbitResCoeff ℓ|) = 1 ∧
    IsSeparable R_Lem2 ∧
    IsEntanglementBreaking (phiPbit.comp phiPbit) := by
  intro β
  -- Basic √2 inequalities: `14/10 < √2 < 142/100` (since `1.96 < 2 < 2.0164`).
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
    nlinarith [sq_nonneg (Real.sqrt 2 - 141 / 100)]
  have hsqrt2_hi : Real.sqrt 2 < 1415 / 1000 := by
    nlinarith [sq_nonneg (1415 / 1000 - Real.sqrt 2)]
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have h1mβ_pos : 0 < 1 - β := by dsimp only [β]; linarith
  set a : ℝ := 6 - 4 * Real.sqrt 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha2mβ_pos : 0 < a / 2 - β := by dsimp only [a, β]; linarith
  have hsum10 : ∀ {α : Type} [AddCommMonoid α] (f : Fin 10 → α),
      ∑ ℓ : Fin 10, f ℓ =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    intro α _ f
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_assoc]
    rfl
  -- Step 1: Exact sum `∑ |γ_ℓ| = 1`.
  have hsum_abs : ∑ ℓ : Fin 10, |pbitResCoeff ℓ| = 1 := by
    rw [hsum10 (fun ℓ => |pbitResCoeff ℓ|)]
    dsimp only [pbitResCoeff]
    have hc1 : 0 ≤ ((6 - 4 * Real.sqrt 2) / 2 - (17 - 12 * Real.sqrt 2)) /
        (1 - (17 - 12 * Real.sqrt 2)) :=
      div_nonneg (le_of_lt ha2mβ_pos) (le_of_lt h1mβ_pos)
    have hc2 : 0 ≤ ((6 - 4 * Real.sqrt 2) / 4) / (1 - (17 - 12 * Real.sqrt 2)) :=
      div_nonneg (by dsimp only [a] at ha_pos; linarith) (le_of_lt h1mβ_pos)
    have hneg : |(-((6 - 4 * Real.sqrt 2) / 4)) / (1 - (17 - 12 * Real.sqrt 2))| =
        ((6 - 4 * Real.sqrt 2) / 4) / (1 - (17 - 12 * Real.sqrt 2)) := by
      rw [neg_div, abs_neg, abs_of_nonneg hc2]
    rw [abs_of_nonneg hc1, abs_of_nonneg hc2, hneg]
    have hne : (1 - (17 - 12 * Real.sqrt 2) : ℝ) ≠ 0 := ne_of_gt h1mβ_pos
    have hnum : 2 * ((6 - 4 * Real.sqrt 2) / 2 - (17 - 12 * Real.sqrt 2)) +
        8 * ((6 - 4 * Real.sqrt 2) / 4) = 1 - (17 - 12 * Real.sqrt 2) := by ring
    calc
      ((6 - 4 * Real.sqrt 2) / 2 - (17 - 12 * Real.sqrt 2)) / (1 - (17 - 12 * Real.sqrt 2)) +
        ((6 - 4 * Real.sqrt 2) / 2 - (17 - 12 * Real.sqrt 2)) / (1 - (17 - 12 * Real.sqrt 2)) +
        (6 - 4 * Real.sqrt 2) / 4 / (1 - (17 - 12 * Real.sqrt 2)) +
        (6 - 4 * Real.sqrt 2) / 4 / (1 - (17 - 12 * Real.sqrt 2)) +
        (6 - 4 * Real.sqrt 2) / 4 / (1 - (17 - 12 * Real.sqrt 2)) +
        (6 - 4 * Real.sqrt 2) / 4 / (1 - (17 - 12 * Real.sqrt 2)) +
        (6 - 4 * Real.sqrt 2) / 4 / (1 - (17 - 12 * Real.sqrt 2)) +
        (6 - 4 * Real.sqrt 2) / 4 / (1 - (17 - 12 * Real.sqrt 2)) +
        (6 - 4 * Real.sqrt 2) / 4 / (1 - (17 - 12 * Real.sqrt 2)) +
        (6 - 4 * Real.sqrt 2) / 4 / (1 - (17 - 12 * Real.sqrt 2))
        = (2 * ((6 - 4 * Real.sqrt 2) / 2 - (17 - 12 * Real.sqrt 2)) +
            8 * ((6 - 4 * Real.sqrt 2) / 4)) / (1 - (17 - 12 * Real.sqrt 2)) := by ring
      _ = 1 := by rw [hnum, div_self hne]
  -- Step 2: `R_Lem2 ∈ Sep` by Lemma 2 at exact ratio `1` (`A_ℓ = √|γ_ℓ| P_ℓ`, `B_ℓ = sgn(γ_ℓ) √|γ_ℓ| P_ℓ`).
  have hR_sep : IsSeparable R_Lem2 := by
    let A : Fin 10 → Mat 4 := fun ℓ => (Real.sqrt |pbitResCoeff ℓ| : ℂ) • pbitResPauli ℓ
    let B : Fin 10 → Mat 4 := fun ℓ =>
      (((if 0 ≤ pbitResCoeff ℓ then (1 : ℝ) else -1) * Real.sqrt |pbitResCoeff ℓ| : ℝ) : ℂ) • pbitResPauli ℓ
    have hA_H : ∀ ℓ, (A ℓ).IsHermitian := fun ℓ => by
      simp only [A, Matrix.IsHermitian, Matrix.conjTranspose_smul, (pbitResPauli_isHermitian ℓ).eq,
        Complex.star_def, Complex.conj_ofReal]
    have hB_H : ∀ ℓ, (B ℓ).IsHermitian := fun ℓ => by
      simp only [B, Matrix.IsHermitian, Matrix.conjTranspose_smul, (pbitResPauli_isHermitian ℓ).eq,
        Complex.star_def, Complex.conj_ofReal]
    have hA_sq : ∑ ℓ : Fin 10, A ℓ * A ℓ = 1 := by
      have hterm : ∀ ℓ : Fin 10, A ℓ * A ℓ = ((|pbitResCoeff ℓ| : ℝ) : ℂ) • (1 : Mat 4) := fun ℓ => by
        simp only [A, smul_mul_assoc, mul_smul_comm, smul_smul, pbitResPauli_sq]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg (pbitResCoeff ℓ))]
      simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum_abs, Complex.ofReal_one, one_smul]
    have hB_sq : ∑ ℓ : Fin 10, B ℓ * B ℓ = 1 := by
      have hterm : ∀ ℓ : Fin 10, B ℓ * B ℓ = ((|pbitResCoeff ℓ| : ℝ) : ℂ) • (1 : Mat 4) := fun ℓ => by
        simp only [B, smul_mul_assoc, mul_smul_comm, smul_smul, pbitResPauli_sq]
        rw [← Complex.ofReal_mul]
        refine congrArg (fun r : ℝ => (r : ℂ) • (1 : Mat 4)) ?_
        split_ifs
        · rw [one_mul, Real.mul_self_sqrt (abs_nonneg (pbitResCoeff ℓ))]
        · rw [neg_one_mul, mul_neg, neg_mul, neg_neg, Real.mul_self_sqrt (abs_nonneg (pbitResCoeff ℓ))]
      simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum_abs, Complex.ofReal_one, one_smul]
    have hR_eq : R_Lem2 = kron (1 : Mat 4) (1 : Mat 4) + ∑ ℓ : Fin 10, kron (A ℓ) (B ℓ) := by
      unfold R_Lem2
      refine congrArg (kron (1 : Mat 4) (1 : Mat 4) + ·) ?_
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [kron_smul_left, kron_smul_right, smul_smul, ← Complex.ofReal_mul]
      refine congrArg (fun r : ℝ => (r : ℂ) • kron (pbitResPauli ℓ) (pbitResPauli ℓ)) ?_
      split_ifs with hnn
      · rw [one_mul, Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg hnn]
      · push Not at hnn
        rw [neg_one_mul, mul_neg, Real.mul_self_sqrt (abs_nonneg _), abs_of_neg hnn, neg_neg]
    rw [hR_eq]
    have hpinv1 : psdPinv (1 : Mat 4) Matrix.PosSemidef.one = 1 :=
      (psdPinv_eq_inv_of_posDef (1 : Mat 4) Matrix.PosDef.one).trans
        (Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Mat 4)))
    exact lemma2_operator_ball (1 : Mat 4) (1 : Mat 4) Matrix.PosSemidef.one Matrix.PosSemidef.one
      A B hA_H hB_H
      (fun ℓ v hv => by rw [Matrix.one_mulVec] at hv; rw [hv, Matrix.mulVec_zero])
      (fun ℓ v hv => by rw [Matrix.one_mulVec] at hv; rw [hv, Matrix.mulVec_zero])
      1 1 zero_le_one zero_le_one (by norm_num)
      (by simp only [hpinv1, Matrix.mul_one, one_smul, hA_sq]; exact loewnerLE_refl 1)
      (by simp only [hpinv1, Matrix.mul_one, one_smul, hB_sq]; exact loewnerLE_refl 1)
  -- Step 3: Exact Pauli action of `phiPbit` on all 16 two-qubit Paulis, giving exact `4 C_{Φ_pbit²}`!
  have h4choi_eq : (4 : ℂ) • choi (phiPbit.comp phiPbit) = (β : ℂ) • Dcl + ((1 - β : ℝ) : ℂ) • R_Lem2 := by
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by fin_cases x <;> simp
    have haction : ∀ (a b : Fin 4),
        phiPbit (pauli2Q a b) =
          match a.val, b.val with
          | 0, 0 => pauli2Q 0 0
          | 3, 0 => ((2 * pbitKeyWeight - 1 : ℝ) : ℂ) • pauli2Q 3 0
          | 0, 3 => ((pbitKeyWeight / Real.sqrt 2 : ℝ) : ℂ) • pauli2Q 0 3
          | 3, 3 => (-(pbitKeyWeight / Real.sqrt 2 : ℝ) : ℂ) • pauli2Q 3 3
          | 1, 0 => ((pbitKeyWeight / 2 : ℝ) : ℂ) • pauli2Q 1 3
          | 1, 3 => ((pbitKeyWeight / 2 : ℝ) : ℂ) • pauli2Q 1 0
          | 1, 1 => ((pbitKeyWeight / 2 : ℝ) : ℂ) • pauli2Q 1 1
          | 1, 2 => (-(pbitKeyWeight / 2 : ℝ) : ℂ) • pauli2Q 1 2
          | 2, 0 => ((pbitKeyWeight / 2 : ℝ) : ℂ) • pauli2Q 2 3
          | 2, 3 => ((pbitKeyWeight / 2 : ℝ) : ℂ) • pauli2Q 2 0
          | 2, 1 => ((pbitKeyWeight / 2 : ℝ) : ℂ) • pauli2Q 2 1
          | 2, 2 => (-(pbitKeyWeight / 2 : ℝ) : ℂ) • pauli2Q 2 2
          | _, _ => 0 := by
      have hterm : ∀ (P Q X : Mat 4),
          partialTraceA (kron P Q * kron Xᵀ 1) = (P * Xᵀ).trace • Q := fun P Q X => by
        rw [kron_mul, Matrix.mul_one, partialTraceA_kron]
      intro a b
      have hphi_lin : ∀ (X : Mat 4),
          phiPbit X = (1 / 4 : ℂ) • (
            (pauli2Q 0 0 * Xᵀ).trace • pauli2Q 0 0 +
            ((2 * pbitKeyWeight - 1 : ℝ) : ℂ) • ((pauli2Q 3 0 * Xᵀ).trace • pauli2Q 3 0) +
            ((pbitKeyWeight / Real.sqrt 2 : ℝ) : ℂ) •
              ((pauli2Q 0 3 * Xᵀ).trace • pauli2Q 0 3 - (pauli2Q 3 3 * Xᵀ).trace • pauli2Q 3 3) +
            ((pbitKeyWeight / 2 : ℝ) : ℂ) •
              ((pauli2Q 1 0 * Xᵀ).trace • pauli2Q 1 3 + (pauli2Q 1 3 * Xᵀ).trace • pauli2Q 1 0 +
               (pauli2Q 1 1 * Xᵀ).trace • pauli2Q 1 1 + (pauli2Q 1 2 * Xᵀ).trace • pauli2Q 1 2) -
            ((pbitKeyWeight / 2 : ℝ) : ℂ) •
              ((pauli2Q 2 0 * Xᵀ).trace • pauli2Q 2 3 + (pauli2Q 2 3 * Xᵀ).trace • pauli2Q 2 0 +
               (pauli2Q 2 1 * Xᵀ).trace • pauli2Q 2 1 + (pauli2Q 2 2 * Xᵀ).trace • pauli2Q 2 2)) := by
        intro X
        change partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron Xᵀ 1) = _
        have hpa : ∀ M N : BiMat 4 4, partialTraceA (M + N) = partialTraceA M + partialTraceA N :=
          fun M N => by ext p q; simp [partialTraceA, Finset.sum_add_distrib]
        have hps : ∀ M N : BiMat 4 4, partialTraceA (M - N) = partialTraceA M - partialTraceA N :=
          fun M N => by ext p q; simp [partialTraceA, Finset.sum_sub_distrib]
        have hpm : ∀ (c : ℂ) (M : BiMat 4 4), partialTraceA (c • M) = c • partialTraceA M :=
          fun c M => by ext p q; simp [partialTraceA, Finset.mul_sum]
        simp only [rhoPbit16, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, hpa, hps, hpm, hterm]
      rw [hphi_lin (pauli2Q a b)]
      simp only [pauli2Q_gram]
      rcases hfin4 a with rfl | rfl | rfl | rfl <;> rcases hfin4 b with rfl | rfl | rfl | rfl <;>
        simp only [Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, and_self, and_false, false_and, ↓reduceIte, zero_smul,
          add_zero, zero_add, sub_zero, zero_sub, smul_zero, ← neg_smul, smul_smul] <;>
        first
        | (refine congrArg (· • _) ?_; push_cast; ring)
        | (have hc : (1 / 4 : ℂ) * (1 * 1 * 4) = 1 := by norm_num
           rw [hc, one_smul])
    -- Apply `phiPbit.comp phiPbit` to `single_eq_pauli2Q_sum i j`!
    have hsq_action : ∀ u v : Fin 4,
        phiPbit (phiPbit (pauli2Q u v)) =
          match u.val, v.val with
          | 0, 0 => pauli2Q 0 0
          | 3, 0 => (β : ℂ) • pauli2Q 3 0
          | 0, 3 => ((a / 2 : ℝ) : ℂ) • pauli2Q 0 3
          | 3, 3 => ((a / 2 : ℝ) : ℂ) • pauli2Q 3 3
          | 1, 0 => ((a / 4 : ℝ) : ℂ) • pauli2Q 1 0
          | 1, 3 => ((a / 4 : ℝ) : ℂ) • pauli2Q 1 3
          | 1, 1 => ((a / 4 : ℝ) : ℂ) • pauli2Q 1 1
          | 1, 2 => ((a / 4 : ℝ) : ℂ) • pauli2Q 1 2
          | 2, 0 => ((a / 4 : ℝ) : ℂ) • pauli2Q 2 0
          | 2, 3 => ((a / 4 : ℝ) : ℂ) • pauli2Q 2 3
          | 2, 1 => ((a / 4 : ℝ) : ℂ) • pauli2Q 2 1
          | 2, 2 => ((a / 4 : ℝ) : ℂ) • pauli2Q 2 2
          | _, _ => 0 := by
      have hp_sq : pbitKeyWeight * pbitKeyWeight = a := by
        dsimp only [pbitKeyWeight, a]; nlinarith [hsqrt2_sq]
      have h2p_sq : (2 * pbitKeyWeight - 1) * (2 * pbitKeyWeight - 1) = β := by
        dsimp only [pbitKeyWeight, β]; nlinarith [hsqrt2_sq]
      have hq_sq : (pbitKeyWeight / Real.sqrt 2) * (pbitKeyWeight / Real.sqrt 2) = a / 2 := by
        rw [div_mul_div_comm, hp_sq, Real.mul_self_sqrt (by norm_num)]
      have hh_sq : (pbitKeyWeight / 2) * (pbitKeyWeight / 2) = a / 4 := by
        rw [div_mul_div_comm, hp_sq]; norm_num
      intro u v
      rcases hfin4 u with rfl | rfl | rfl | rfl <;> rcases hfin4 v with rfl | rfl | rfl | rfl <;>
        (rw [haction];
         simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl];
         first
         | (rw [map_zero])
         | (rw [haction]; rfl)
         | (rw [map_smul, haction];
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
              smul_smul, neg_mul_neg, ← Complex.ofReal_mul];
            refine congrArg (fun r : ℝ => (r : ℂ) • _) ?_;
            linarith [hp_sq, h2p_sq, hq_sq, hh_sq]))
    -- Assemble `(4 : ℂ) • choi (phiPbit.comp phiPbit)` from `single_eq_pauli2Q_sum` and `hsq_action`!
    have h4choi_pauli : (4 : ℂ) • choi (phiPbit.comp phiPbit) =
        kron (pauli2Q 0 0) (pauli2Q 0 0) +
        (β : ℂ) • kron (pauli2Q 3 0) (pauli2Q 3 0) +
        ((a / 2 : ℝ) : ℂ) • (kron (pauli2Q 0 3) (pauli2Q 0 3) + kron (pauli2Q 3 3) (pauli2Q 3 3)) +
        ((a / 4 : ℝ) : ℂ) • (
          kron (pauli2Q 1 0) (pauli2Q 1 0) + kron (pauli2Q 1 1) (pauli2Q 1 1) -
          kron (pauli2Q 1 2) (pauli2Q 1 2) + kron (pauli2Q 1 3) (pauli2Q 1 3) -
          kron (pauli2Q 2 0) (pauli2Q 2 0) - kron (pauli2Q 2 1) (pauli2Q 2 1) +
          kron (pauli2Q 2 2) (pauli2Q 2 2) - kron (pauli2Q 2 3) (pauli2Q 2 3)) := by
      ext ⟨i, x⟩ ⟨j, y⟩
      have happ := congrFun (congrFun (congrArg (phiPbit.comp phiPbit) (single_eq_pauli2Q_sum i j)) x) y
      simp only [map_smul, map_sum, LinearMap.comp_apply, Matrix.smul_apply, smul_eq_mul, hsq_action] at happ
      simp only [choi, LinearMap.comp_apply, Matrix.smul_apply, smul_eq_mul]
      rw [happ]
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul, kron, kronRect, Matrix.kroneckerMap_apply]
      have hji : ∀ u v : Fin 4, pauli2Q u v j i =
          ((if u = 2 then (-1 : ℂ) else 1) * (if v = 2 then (-1 : ℂ) else 1)) * pauli2Q u v i j := by
        intro u v
        have := congrFun (congrFun (pauli2Q_transpose u v) i) j
        simpa [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using this
      simp only [hji, Fin.reduceEq, ↓reduceIte]
      ring
    -- Finally check RHS `(β : ℂ) • Dcl + ((1 - β) : ℂ) • R_Lem2` matches `h4choi_pauli` identically!
    have hR_expand : R_Lem2 =
        kron (pauli2Q 0 0) (pauli2Q 0 0) +
        (pbitResCoeff 0 : ℂ) • kron (pbitResPauli 0) (pbitResPauli 0) +
        (pbitResCoeff 1 : ℂ) • kron (pbitResPauli 1) (pbitResPauli 1) +
        (pbitResCoeff 2 : ℂ) • kron (pbitResPauli 2) (pbitResPauli 2) +
        (pbitResCoeff 3 : ℂ) • kron (pbitResPauli 3) (pbitResPauli 3) +
        (pbitResCoeff 4 : ℂ) • kron (pbitResPauli 4) (pbitResPauli 4) +
        (pbitResCoeff 5 : ℂ) • kron (pbitResPauli 5) (pbitResPauli 5) +
        (pbitResCoeff 6 : ℂ) • kron (pbitResPauli 6) (pbitResPauli 6) +
        (pbitResCoeff 7 : ℂ) • kron (pbitResPauli 7) (pbitResPauli 7) +
        (pbitResCoeff 8 : ℂ) • kron (pbitResPauli 8) (pbitResPauli 8) +
        (pbitResCoeff 9 : ℂ) • kron (pbitResPauli 9) (pbitResPauli 9) := by
      have h1 : (1 : Mat 4) = pauli2Q 0 0 := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [pauli2Q, pauli1Q, pauliI, kron2, fin4Hi, fin4Lo]
      unfold R_Lem2
      rw [h1, hsum10 (fun ℓ => (pbitResCoeff ℓ : ℂ) • kron (pbitResPauli ℓ) (pbitResPauli ℓ))]
      abel
    rw [h4choi_pauli, Dcl_pauli_identity, hR_expand]
    dsimp only [pbitResPauli, pbitResCoeff]
    have hne : (1 - (17 - 12 * Real.sqrt 2) : ℝ) ≠ 0 := ne_of_gt h1mβ_pos
    have hcancel : ∀ x : ℝ, ((1 - β : ℝ) : ℂ) * ((x / (1 - (17 - 12 * Real.sqrt 2)) : ℝ) : ℂ) = (x : ℂ) := by
      intro x
      dsimp only [β]
      rw [← Complex.ofReal_mul, mul_div_cancel₀ x hne]
    simp only [smul_add, smul_smul, hcancel]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    dsimp only [a, β]
    push_cast
    ring
  have h4sep : IsSeparable ((4 : ℂ) • choi (phiPbit.comp phiPbit)) := by
    rw [h4choi_eq]
    have h1 : IsSeparable ((β : ℂ) • Dcl) := by
      have heq : (β : ℂ) • Dcl = β • Dcl := by ext p q; simp [Complex.real_smul]
      rw [heq]; exact isSeparable_smul (le_of_lt hβ_pos) Dcl_isSeparable
    have h2 : IsSeparable (((1 - β : ℝ) : ℂ) • R_Lem2) := by
      have heq : ((1 - β : ℝ) : ℂ) • R_Lem2 = (1 - β) • R_Lem2 := by ext p q; simp [Complex.real_smul]
      rw [heq]; exact isSeparable_smul (le_of_lt h1mβ_pos) hR_sep
    exact isSeparable_add h1 h2
  have heb : IsEntanglementBreaking (phiPbit.comp phiPbit) := by
    have heq : choi (phiPbit.comp phiPbit) = (1 / 4 : ℝ) • ((4 : ℂ) • choi (phiPbit.comp phiPbit)) := by
      ext p q; simp [Complex.real_smul]
    rw [IsEntanglementBreaking, heq]
    exact isSeparable_smul (by norm_num) h4sep
  exact ⟨h4choi_eq, hsum_abs, hR_sep, heb⟩

/-! ### Theorem G: Universal Breuer-Hall Complete-Positivity and Witness No-Go Theorem -/

/-- Breuer-Hall indecomposable positive map `R_BH(X) = Tr(X) I_4 - X - Vᴴ Xᵀ V` on `M_4(ℂ)`. -/
def breuerHallMap : Mat 4 →ₗ[ℂ] Mat 4 where
  toFun X := X.trace • (1 : Mat 4) - X - Vsympᴴ * Xᵀ * Vsymp
  map_add' X Y := by
    rw [Matrix.trace_add, add_smul, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
      add_sub_add_comm, add_sub_add_comm]
  map_smul' c X := by
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub, smul_smul]; rfl

/-- `O(5)`-rotated Breuer-Hall witness `W_O = (1/2) (I_4 ⊗ I_4 - ∑_k γ_kᵀ ⊗ (O γ)_k)`. -/
noncomputable def breuerHallWitnessO (O : Matrix (Fin 5) (Fin 5) ℝ) : BiMat 4 4 :=
  (1 / 2 : ℂ) • (kron (1 : Mat 4) (1 : Mat 4) -
    ∑ k : Fin 5, kron (gamma k)ᵀ (∑ j : Fin 5, (O k j : ℂ) • gamma j))

/-- Canonical Breuer-Hall witness `W_BH = W_{I_5} = C_{R_BH}`. -/
noncomputable def breuerHallWitness : BiMat 4 4 := breuerHallWitnessO 1

lemma breuerHallMap_basis :
    breuerHallMap 1 = (2 : ℂ) • (1 : Mat 4) ∧
    (∀ k : Fin 5, breuerHallMap (gamma k) = (-2 : ℂ) • gamma k) ∧
    (∀ a : Fin 10, breuerHallMap (Lgen a) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [breuerHallMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_one, Fintype.card_fin,
      Matrix.transpose_one, Matrix.mul_one, Vsymp_unitary]
    ext i j; simp; ring
  · intro k
    simp only [breuerHallMap, LinearMap.coe_mk, AddHom.coe_mk, gamma_trace_zero, zero_smul, zero_sub]
    have htau : Vsympᴴ * (gamma k)ᵀ * Vsymp = gamma k := tau_gamma k
    rw [htau]
    ext i j; simp; ring
  · intro a
    simp only [breuerHallMap, LinearMap.coe_mk, AddHom.coe_mk, Lgen_trace_zero, zero_smul, zero_sub]
    have htau : Vsympᴴ * (Lgen a)ᵀ * Vsymp = -Lgen a := tau_Lgen a
    rw [htau]; abel

lemma choi_breuerHallMap : choi breuerHallMap = breuerHallWitness := by
  have h4 := choi_tildePhi2_expand breuerHallMap 1
  have htilde : tildePhi2 breuerHallMap 1 = breuerHallMap := by
    ext X i j; simp [tildePhi2, adMap]
  rw [htilde] at h4
  have hG0 : G0 breuerHallMap 1 = (2 : ℂ) • (1 : Mat 4) := by
    rw [G0_eq_apply_one, htilde]; exact breuerHallMap_basis.1
  have hGk : ∀ k : Fin 5, Gk breuerHallMap 1 k = (-2 : ℂ) • gamma k := fun k => by
    change tildePhi2 breuerHallMap 1 (gamma k) = _; rw [htilde]; exact breuerHallMap_basis.2.1 k
  have hHa : ∀ a : Fin 10, Ha breuerHallMap 1 a = 0 := fun a => by
    change tildePhi2 breuerHallMap 1 (Lgen a) = _; rw [htilde]; exact breuerHallMap_basis.2.2 a
  rw [hG0] at h4
  simp_rw [hGk, hHa, kron_zero_right, Finset.sum_const_zero, add_zero, kron_smul_right] at h4
  have h1 : choi breuerHallMap = (1 / 4 : ℂ) • ((4 : ℂ) • choi breuerHallMap) := by
    rw [smul_smul]; norm_num
  rw [h1, h4]
  unfold breuerHallWitness breuerHallWitnessO
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.one_apply, kron_sum_right, kron_smul_right]
  have hsum : ∑ k : Fin 5, ∑ j : Fin 5,
      ((if k = j then (1 : ℝ) else 0 : ℝ) : ℂ) * kron (gamma k)ᵀ (gamma j) p q =
      ∑ k : Fin 5, kron (gamma k)ᵀ (gamma k) p q := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp only [← Finset.mul_sum]
  rw [hsum]
  ring

lemma breuerHallMap_conjTranspose (X : Mat 4) :
    (breuerHallMap X)ᴴ = breuerHallMap Xᴴ := by
  simp only [breuerHallMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.trace_conjTranspose, Vsymp_isHermitian.eq]
  refine congrArg (fun M => star X.trace • (1 : Mat 4) - Xᴴ - M) ?_
  rw [Matrix.mul_assoc]
  rfl

lemma breuerHallMap_tau (X : Mat 4) : tau (breuerHallMap X) = breuerHallMap X := by
  unfold tau breuerHallMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Vsymp_unitary]
  have hVH : Vsympᴴ = Vsymp := Vsymp_isHermitian.eq
  have hterm : Vsympᴴ * (Vsympᵀ * X * (Vsympᴴ)ᵀ) * Vsymp = X := by
    rw [hVH, Vsymp_skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    calc
      Vsymp * (Vsymp * (X * (Vsymp * Vsymp)))
        = (Vsymp * Vsymp) * X * (Vsymp * Vsymp) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [Vsymp_sq, Matrix.one_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc Vsympᵀ X, hterm]
  abel

lemma breuerHallMap_trace_selfAdjoint (X Y : Mat 4) :
    (Yᴴ * breuerHallMap X).trace = ((breuerHallMap Y)ᴴ * X).trace := by
  simp only [breuerHallMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    smul_eq_mul]
  have htrY : star Y.trace = Yᴴ.trace := (Matrix.trace_conjTranspose Y).symm
  have h1 : Yᴴ.trace * X.trace = X.trace * Yᴴ.trace := mul_comm _ _
  have hV : (Yᴴ * (Vsympᴴ * Xᵀ * Vsymp)).trace = ((Vsympᴴ * (Yᵀ)ᴴ * Vsymp) * X).trace := by
    have hskew : Vsympᵀ = -Vsymp := Vsymp_skew
    have hVH : Vsympᴴ = Vsymp := Vsymp_isHermitian.eq
    rw [hVH]
    calc
      (Yᴴ * (Vsymp * Xᵀ * Vsymp)).trace
        = ((Yᴴ * Vsymp * Xᵀ * Vsymp)ᵀ).trace := by
            rw [← Matrix.trace_transpose]; simp only [Matrix.mul_assoc]
      _ = (Vsympᵀ * X * Vsympᵀ * (Yᴴ)ᵀ).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = ((-Vsymp) * X * (-Vsymp) * (Yᵀ)ᴴ).trace := by
            rw [hskew]; rfl
      _ = ((Vsymp * X) * (Vsymp * (Yᵀ)ᴴ)).trace := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = ((Vsymp * (Yᵀ)ᴴ) * (Vsymp * X)).trace := Matrix.trace_mul_comm _ _
      _ = ((Vsymp * (Yᵀ)ᴴ * Vsymp) * X).trace := by simp only [Matrix.mul_assoc]
  rw [htrY, h1, hV]
  simp only [Matrix.mul_assoc]

lemma breuerHallMap_selfAdjoint : adjointMap breuerHallMap = breuerHallMap := by
  ext X i j
  change ((breuerHallMap (Matrix.single i j 1))ᴴ * X).trace = breuerHallMap X i j
  rw [← breuerHallMap_trace_selfAdjoint X (Matrix.single i j 1)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
    Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hlj
    refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Rectangular congruence linear map `Ad_A : X ↦ A * X * Aᴴ`. -/
def adRect {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : Mat m →ₗ[ℂ] Mat n where
  toFun X := A * X * Aᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

lemma choi_comp_adRect {d₁ m n : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat m) (U : Matrix (Fin d₁) (Fin n) ℂ) :
    choi (Φ.comp (adRect (U.map star))) =
      kronRect Uᴴ (1 : Mat m) * choi Φ * (kronRect Uᴴ (1 : Mat m))ᴴ := by
  ext ⟨r, a⟩ ⟨s, b⟩
  have hsingle : adRect (U.map star) (Matrix.single r s 1) =
      ∑ i : Fin d₁, ∑ j : Fin d₁, (star (U i r) * U j s) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [mat_eq_sum_single (adRect (U.map star) (Matrix.single r s 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (· • Matrix.single i j (1 : ℂ)) ?_
    simp only [adRect, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro l _ hls
      rw [Finset.sum_eq_zero fun k _ => by simp [Ne.symm hls], zero_mul]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  simp only [choi, LinearMap.comp_apply, hsingle, map_sum, map_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [kronRect_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
  simp only [Matrix.mul_apply, kronRect, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hR : ∑ j : Fin d₁, ∑ c : Fin m,
      (∑ i : Fin d₁, ∑ e : Fin m,
        (star (U i r) * if a = e then (1 : ℂ) else 0) * Φ (Matrix.single i j 1) e c) *
      (U j s * if c = b then (1 : ℂ) else 0) =
      ∑ i : Fin d₁, ∑ j : Fin d₁, star (U i r) * U j s * Φ (Matrix.single i j 1) a b := by
    have h1 : ∀ j : Fin d₁,
        ∑ c : Fin m,
          (∑ i : Fin d₁, ∑ e : Fin m,
            (star (U i r) * if a = e then (1 : ℂ) else 0) * Φ (Matrix.single i j 1) e c) *
          (U j s * if c = b then (1 : ℂ) else 0) =
        ∑ i : Fin d₁, star (U i r) * U j s * Φ (Matrix.single i j 1) a b := by
      intro j
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single a]
        · simp; ring
        · intro e _ hea; simp [Ne.symm hea]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro c _ hcb; simp [hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    simp_rw [h1]
    rw [Finset.sum_comm]
  exact hR.symm

lemma isPPT_comp_adRect {d₁ m n : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat m) (hΦ : IsPPT Φ)
    (U : Matrix (Fin d₁) (Fin n) ℂ) :
    IsPPT (Φ.comp (adRect (U.map star))) := by
  refine ⟨?_, ?_⟩
  · rw [IsCP, choi_comp_adRect]
    exact hΦ.1.mul_mul_conjTranspose_same _
  · rw [IsCoCP, choi_comp_adRect]
    have htb : partialTransposeB (kronRect Uᴴ (1 : Mat m) * choi Φ * (kronRect Uᴴ (1 : Mat m))ᴴ) =
        kronRect Uᴴ (1 : Mat m) * partialTransposeB (choi Φ) * (kronRect Uᴴ (1 : Mat m))ᴴ := by
      rw [kronRect_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
      ext ⟨r, a⟩ ⟨s, b⟩
      simp only [partialTransposeB, Matrix.mul_apply, kronRect, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
      have hL : ∀ p q : Fin m,
          ∑ j : Fin d₁, ∑ c : Fin m,
            (∑ i : Fin d₁, ∑ e : Fin m,
              (star (U i r) * if p = e then (1 : ℂ) else 0) * choi Φ (i, e) (j, c)) *
            (U j s * if c = q then (1 : ℂ) else 0) =
          ∑ j : Fin d₁, ∑ i : Fin d₁, star (U i r) * choi Φ (i, p) (j, q) * U j s := by
        intro p q
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single p]
          · simp
          · intro e _ hep; simp [Ne.symm hep]
          · intro hp; exact absurd (Finset.mem_univ p) hp
        · intro c _ hcq; simp [hcq]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      have hR : ∑ j : Fin d₁, ∑ c : Fin m,
          (∑ i : Fin d₁, ∑ e : Fin m,
            (star (U i r) * if a = e then (1 : ℂ) else 0) * choi Φ (i, c) (j, e)) *
          (U j s * if c = b then (1 : ℂ) else 0) =
          ∑ j : Fin d₁, ∑ i : Fin d₁, star (U i r) * choi Φ (i, b) (j, a) * U j s := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro e _ hea; simp [Ne.symm hea]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro c _ hcb; simp [hcb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hL b a, hR]
    rw [htb]
    exact hΦ.2.mul_mul_conjTranspose_same _

lemma breuerHallWitnessO_TB (O : Matrix (Fin 5) (Fin 5) ℝ) :
    partialTransposeB (breuerHallWitnessO O) =
      kron (1 : Mat 4) Vsymp * breuerHallWitnessO O * (kron (1 : Mat 4) Vsymp)ᴴ := by
  unfold breuerHallWitnessO
  rw [partialTransposeB_smul, partialTransposeB_sub, partialTransposeB_kron, partialTransposeB_sum,
    Matrix.transpose_one, kron_conjTranspose, Matrix.conjTranspose_one]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg ((1 / 2 : ℂ) • ·) ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, partialTransposeB_kron,
    kron_mul, Matrix.one_mul, Matrix.mul_one, Vsymp_unitary']
  refine congrArg (kron (1 : Mat 4) (1 : Mat 4) - ·) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_sum]
  refine congrArg (kron (gamma k)ᵀ) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, gamma_transpose j]

/-- **Theorem G(2) (Universal Breuer-Hall witness no-go for arbitrary wire dimension `m`)**:
For any `d₁, m ≥ 1`, any PPT maps `Φ₁ : M_{d₁} → M_m` and `Φ₂ : M_m → M_4`, any `O ∈ O(5)`,
and any local filter matrices `U ∈ M_{d₁ × 4}(ℂ)` and `W ∈ M_4(ℂ)`, both
`Tr((U ⊗ W) W_O (U ⊗ W)ᴴ C_{Φ₂ ∘ Φ₁}) ≥ 0` and
`Tr((U ⊗ W) W_O^{T_B} (U ⊗ W)ᴴ C_{Φ₂ ∘ Φ₁}) ≥ 0`. -/
theorem theoremG_part2_witness_nogo {d₁ m : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat m) (Φ₂ : Mat m →ₗ[ℂ] Mat 4)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂)
    (O : Matrix (Fin 5) (Fin 5) ℝ) (hO : Oᵀ * O = 1)
    (U : Matrix (Fin d₁) (Fin 4) ℂ) (W : Mat 4) :
    0 ≤ Complex.re ((kronRect U W * breuerHallWitnessO O * (kronRect U W)ᴴ *
          choi (Φ₂.comp Φ₁)).trace) ∧
    0 ≤ Complex.re ((kronRect U W * partialTransposeB (breuerHallWitnessO O) *
          (kronRect U W)ᴴ * choi (Φ₂.comp Φ₁)).trace) := by
  have hmain : ∀ W' : Mat 4,
      0 ≤ Complex.re ((kronRect U W' * breuerHallWitnessO O * (kronRect U W')ᴴ *
            choi (Φ₂.comp Φ₁)).trace) := by
    intro W'
    let Ψ₁ : Mat 4 →ₗ[ℂ] Mat m := Φ₁.comp (adRect (U.map star))
    let Ψ₂ : Mat m →ₗ[ℂ] Mat 4 := (adMap W'ᴴ).comp Φ₂
    have hΨ₁ : IsPPT Ψ₁ := isPPT_comp_adRect Φ₁ hΦ₁ U
    have hΨ₂ : IsPPT Ψ₂ := isPPT_adMap_comp W'ᴴ hΦ₂
    have hchoi_comp : choi (Ψ₂.comp Ψ₁) =
        kronRect Uᴴ W'ᴴ * choi (Φ₂.comp Φ₁) * (kronRect Uᴴ W'ᴴ)ᴴ := by
      have hassoc : Ψ₂.comp Ψ₁ = (adMap W'ᴴ).comp ((Φ₂.comp Φ₁).comp (adRect (U.map star))) := rfl
      rw [hassoc, choi_adMap_comp, choi_comp_adRect]
      simp only [kronRect_conjTranspose, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one]
      calc
        kronRect (1 : Mat 4) W'ᴴ *
            (kronRect Uᴴ (1 : Mat 4) * choi (Φ₂.comp Φ₁) * kronRect U (1 : Mat 4)) *
            kronRect (1 : Mat 4) W'
          = (kronRect (1 : Mat 4) W'ᴴ * kronRect Uᴴ (1 : Mat 4)) * choi (Φ₂.comp Φ₁) *
              (kronRect U (1 : Mat 4) * kronRect (1 : Mat 4) W') := by simp only [Matrix.mul_assoc]
        _ = kronRect Uᴴ W'ᴴ * choi (Φ₂.comp Φ₁) * kronRect U W' := by
              rw [kronRect_mul, kronRect_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_one, Matrix.one_mul]
    have htr_red : (kronRect U W' * breuerHallWitnessO O * (kronRect U W')ᴴ *
          choi (Φ₂.comp Φ₁)).trace =
        (breuerHallWitnessO O * choi (Ψ₂.comp Ψ₁)).trace := by
      rw [hchoi_comp]
      simp only [kronRect_conjTranspose, Matrix.conjTranspose_conjTranspose]
      calc
        (kronRect U W' * breuerHallWitnessO O * kronRect Uᴴ W'ᴴ * choi (Φ₂.comp Φ₁)).trace
          = (kronRect U W' * (breuerHallWitnessO O * kronRect Uᴴ W'ᴴ * choi (Φ₂.comp Φ₁))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (breuerHallWitnessO O * kronRect Uᴴ W'ᴴ * choi (Φ₂.comp Φ₁) * kronRect U W').trace :=
              Matrix.trace_mul_comm _ _
        _ = (breuerHallWitnessO O * (kronRect Uᴴ W'ᴴ * choi (Φ₂.comp Φ₁) * kronRect U W')).trace := by
              simp only [Matrix.mul_assoc]
    rw [htr_red]
    have hpair : ∀ (A B : Mat 4),
        (kron Aᵀ B * choi (Ψ₂.comp Ψ₁)).trace =
          (partialTraceB (choi Ψ₂ * kron 1 B) * (Ψ₁ A)ᵀ).trace := by
      intro A B
      have h1 : (kron Aᵀ B * choi (Ψ₂.comp Ψ₁)).trace = (Ψ₂ (Ψ₁ A) * B).trace := by
        have hA : A = ∑ r : Fin 4, ∑ s : Fin 4, A r s • Matrix.single r s (1 : ℂ) :=
          mat_eq_sum_single A
        conv_rhs => rw [hA]
        simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kron, kronRect,
          Matrix.kroneckerMap_apply, Matrix.transpose_apply, choi, LinearMap.comp_apply,
          Fintype.sum_prod_type]
        have hswap : ∑ r : Fin 4, ∑ a : Fin 4, ∑ s : Fin 4, ∑ b : Fin 4,
            A s r * B a b * Ψ₂ (Ψ₁ (Matrix.single s r 1)) b a =
            ∑ r : Fin 4, ∑ s : Fin 4, A r s * ∑ b : Fin 4, ∑ a : Fin 4,
              Ψ₂ (Ψ₁ (Matrix.single r s 1)) b a * B a b := by
          conv_lhs =>
            rw [Finset.sum_comm]
            arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext s; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          conv_rhs => arg 2; ext b; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => by ring
        exact hswap
      have h2 : (Ψ₂ (Ψ₁ A) * B).trace =
          (partialTraceB (choi Ψ₂ * kron 1 B) * (Ψ₁ A)ᵀ).trace := by
        have hY : Ψ₁ A = ∑ p : Fin m, ∑ q : Fin m, (Ψ₁ A p q) • Matrix.single p q (1 : ℂ) :=
          mat_eq_sum_single (Ψ₁ A)
        conv_lhs => rw [hY]
        simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul]
        conv_rhs => simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [partialTraceB_choi_mul_kron_entry Ψ₂ B p q, mul_comm]
      rw [h1, h2]
    have htilde1 : tildePhi1 Ψ₂ 1 = Ψ₂ := by ext X i j; simp [tildePhi1, adMap]
    have htilde2 : tildePhi2 Ψ₁ 1 = Ψ₁ := by ext X i j; simp [tildePhi2, adMap]
    let F₀ : Mat m := F0 Ψ₂ 1
    let F_j : Fin 5 → Mat m := Fk Ψ₂ 1
    let H₀ : Mat m := G0 Ψ₁ 1
    let H_k : Fin 5 → Mat m := Gk Ψ₁ 1
    let Hhat : Fin 5 → Mat m := fun j => ∑ k : Fin 5, (O k j : ℂ) • H_k k
    have hF0_psd : F₀.PosSemidef := F0_posSemidef Ψ₂ 1 hΨ₂.1
    have hH0_psd : H₀.PosSemidef := G0_posSemidef Ψ₁ 1 hΨ₁.1
    have hFj_H : ∀ j, (F_j j).IsHermitian := Fk_isHermitian Ψ₂ 1 hΨ₂.1
    have hHk_H : ∀ k, (H_k k).IsHermitian := Gk_isHermitian Ψ₁ 1 hΨ₁.1
    have hHhat_H : ∀ j, (Hhat j).IsHermitian := by
      intro j
      change (∑ k : Fin 5, (O k j : ℂ) • H_k k)ᴴ = ∑ k : Fin 5, (O k j : ℂ) • H_k k
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_smul, (hHk_H k).eq]; simp
    have hSF_le : LoewnerLE (∑ j : Fin 5, F_j j * psdPinv F₀ hF0_psd * F_j j) F₀ :=
      ppt_SF_le_F0 Ψ₂ 1 hΨ₂
    have hSG_le : LoewnerLE (∑ k : Fin 5, H_k k * psdPinv H₀ hH0_psd * H_k k) H₀ :=
      ppt_SG_le_G0 Ψ₁ 1 hΨ₁
    have hF_ker : ∀ j v, F₀ *ᵥ v = 0 → F_j j *ᵥ v = 0 := (cp_left_ker_inclusions Ψ₂ 1 hΨ₂.1).1
    have hH_ker : ∀ k v, H₀ *ᵥ v = 0 → H_k k *ᵥ v = 0 := (cp_right_ker_inclusions Ψ₁ 1 hΨ₁.1).1
    have hHhat_ker : ∀ j v, H₀ *ᵥ v = 0 → Hhat j *ᵥ v = 0 := by
      intro j v hv
      simp only [Hhat, Matrix.sum_mulVec, Matrix.smul_mulVec]
      exact Finset.sum_eq_zero fun k _ => by rw [hH_ker k v hv, smul_zero]
    have hHhat_sum : ∑ j : Fin 5, Hhat j * psdPinv H₀ hH0_psd * Hhat j =
        ∑ k : Fin 5, H_k k * psdPinv H₀ hH0_psd * H_k k := by
      have hexp : ∑ j : Fin 5, Hhat j * psdPinv H₀ hH0_psd * Hhat j =
          ∑ k : Fin 5, ∑ l : Fin 5,
            ((∑ j : Fin 5, (O k j : ℂ) * (O l j : ℂ)) • (H_k k * psdPinv H₀ hH0_psd * H_k l)) := by
        have hterm : ∀ j : Fin 5, Hhat j * psdPinv H₀ hH0_psd * Hhat j =
            ∑ k : Fin 5, ∑ l : Fin 5,
              ((O k j : ℂ) * (O l j : ℂ)) • (H_k k * psdPinv H₀ hH0_psd * H_k l) := by
          intro j
          simp only [Hhat, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
            Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [mul_comm (O l j : ℂ)]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_smul]
      rw [hexp]
      have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · have hkk : (O * Oᵀ) k k = 1 := by rw [hOOt]; simp
        have hc : ∑ j : Fin 5, (O k j : ℂ) * (O k j : ℂ) = 1 := by
          have : ∑ j : Fin 5, O k j * O k j = 1 := by
            simpa [Matrix.mul_apply, Matrix.transpose_apply] using hkk
          exact_mod_cast this
        rw [hc, one_smul]
      · intro l _ hlk
        have hkl : (O * Oᵀ) k l = 0 := by rw [hOOt]; simp [Ne.symm hlk]
        have hc : ∑ j : Fin 5, (O k j : ℂ) * (O l j : ℂ) = 0 := by
          have : ∑ j : Fin 5, O k j * O l j = 0 := by
            simpa [Matrix.mul_apply, Matrix.transpose_apply] using hkl
          exact_mod_cast this
        rw [hc, zero_smul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h2tr : (2 : ℂ) * (breuerHallWitnessO O * choi (Ψ₂.comp Ψ₁)).trace =
        (F₀ * H₀ᵀ).trace - ∑ j : Fin 5, (F_j j * (Hhat j)ᵀ).trace := by
      unfold breuerHallWitnessO
      have h2half : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, h2half, one_mul]
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.sum_mul, Matrix.trace_sum]
      refine congrArg₂ (· - ·) ?_ ?_
      · have h1 := hpair 1 1
        rw [Matrix.transpose_one, kron_one_one, kron_one_one, Matrix.one_mul, Matrix.mul_one] at h1
        rw [kron_one_one, Matrix.one_mul, h1]
        have hF0_eq : partialTraceB (choi Ψ₂) = F₀ := by simp [F₀, F0, htilde1]
        have hH0_eq : Ψ₁ 1 = H₀ := by rw [← htilde2, ← G0_eq_apply_one]
        rw [hF0_eq, hH0_eq]
      · have hsum : ∑ k : Fin 5,
            (kron (gamma k)ᵀ (∑ j : Fin 5, (O k j : ℂ) • gamma j) * choi (Ψ₂.comp Ψ₁)).trace =
            ∑ k : Fin 5, ∑ j : Fin 5, (O k j : ℂ) * (F_j j * (H_k k)ᵀ).trace := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [kron_sum_right, Matrix.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [kron_smul_right, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hpair (gamma k) (gamma j)]
          have hFj_eq : partialTraceB (choi Ψ₂ * kron 1 (gamma j)) = F_j j := by
            simp [F_j, Fk, htilde1]
          have hHk_eq : Ψ₁ (gamma k) = H_k k := by simp [H_k, Gk, htilde2]
          rw [hFj_eq, hHk_eq]
        rw [hsum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Hhat, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.mul_sum,
          Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    let A : Mat m := psdSqrt F₀ hF0_psd
    let Ai : Mat m := psdInvSqrt F₀ hF0_psd
    let PF : Mat m := psdProj F₀ hF0_psd
    let B : Mat m := (psdSqrt H₀ hH0_psd)ᵀ
    let Bi : Mat m := (psdInvSqrt H₀ hH0_psd)ᵀ
    let PH : Mat m := (psdProj H₀ hH0_psd)ᵀ
    have hA_H : Aᴴ = A := (psdSqrt_isHermitian F₀ hF0_psd).eq
    have hAi_H : Aiᴴ = Ai := (psdInvSqrt_isHermitian F₀ hF0_psd).eq
    have hB_H : Bᴴ = B := by
      ext p q
      simp only [B, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      exact congrFun (congrFun (psdSqrt_isHermitian H₀ hH0_psd).eq q) p
    have hBi_H : Biᴴ = Bi := by
      ext p q
      simp only [Bi, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      exact congrFun (congrFun (psdInvSqrt_isHermitian H₀ hH0_psd).eq q) p
    have hFj_PF : ∀ j, F_j j * PF = F_j j := fun j =>
      (psdProj_mul_eq_self_of_ker_le hF0_psd (hFj_H j) (hF_ker j)).1
    have hHhatT_PH : ∀ j, (Hhat j)ᵀ * PH = (Hhat j)ᵀ := by
      intro j
      have h1 : psdProj H₀ hH0_psd * Hhat j = Hhat j :=
        (psdProj_mul_eq_self_of_ker_le hH0_psd (hHhat_H j) (hHhat_ker j)).2
      have h2 := congrArg Matrix.transpose h1
      rwa [Matrix.transpose_mul] at h2
    let X : Fin 5 → Mat m := fun j => A * (Hhat j)ᵀ * Bi
    let Y : Fin 5 → Mat m := fun j => Ai * F_j j * B
    have hYX : ∀ j : Fin 5, ((Y j)ᴴ * X j).trace = (F_j j * (Hhat j)ᵀ).trace := by
      intro j
      have hAiA : Ai * A = PF := by
        simpa [Ai, A, PF] using psdInvSqrt_mul_psdSqrt F₀ hF0_psd
      have hBiB : Bi * B = PH := by
        have h := congrArg Matrix.transpose (psdSqrt_mul_psdInvSqrt H₀ hH0_psd)
        rwa [Matrix.transpose_mul] at h
      have hY_H : (Y j)ᴴ = B * F_j j * Ai := by
        simp only [Y, Matrix.conjTranspose_mul, hB_H, (hFj_H j).eq, hAi_H, Matrix.mul_assoc]
      rw [hY_H]
      calc
        (B * F_j j * Ai * (A * (Hhat j)ᵀ * Bi)).trace
          = (B * (F_j j * (Ai * A) * (Hhat j)ᵀ * Bi)).trace := by simp only [Matrix.mul_assoc]
        _ = (F_j j * (Ai * A) * (Hhat j)ᵀ * Bi * B).trace := Matrix.trace_mul_comm _ _
        _ = ((F_j j * PF) * ((Hhat j)ᵀ * (Bi * B))).trace := by
              rw [hAiA]; simp only [Matrix.mul_assoc]
        _ = (F_j j * (Hhat j)ᵀ).trace := by rw [hBiB, hFj_PF j, hHhatT_PH j]
    have hYY : ∑ j : Fin 5, ((Y j)ᴴ * Y j).trace =
        (H₀ᵀ * ∑ j : Fin 5, F_j j * psdPinv F₀ hF0_psd * F_j j).trace := by
      have hBB : B * B = H₀ᵀ := by
        have h := congrArg Matrix.transpose (psdSqrt_mul_self H₀ hH0_psd)
        rwa [Matrix.transpose_mul] at h
      have hAiAi : Ai * Ai = psdPinv F₀ hF0_psd := psdInvSqrt_mul_self F₀ hF0_psd
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hY_H : (Y j)ᴴ = B * F_j j * Ai := by
        simp only [Y, Matrix.conjTranspose_mul, hB_H, (hFj_H j).eq, hAi_H, Matrix.mul_assoc]
      rw [hY_H]
      calc
        (B * F_j j * Ai * (Ai * F_j j * B)).trace
          = ((B * F_j j * (Ai * Ai) * F_j j) * B).trace := by simp only [Matrix.mul_assoc]
        _ = (B * (B * F_j j * (Ai * Ai) * F_j j)).trace := Matrix.trace_mul_comm _ _
        _ = ((B * B) * (F_j j * (Ai * Ai) * F_j j)).trace := by simp only [Matrix.mul_assoc]
        _ = (H₀ᵀ * (F_j j * psdPinv F₀ hF0_psd * F_j j)).trace := by rw [hBB, hAiAi]
    have hXX : ∑ j : Fin 5, ((X j)ᴴ * X j).trace =
        (F₀ * (∑ j : Fin 5, Hhat j * psdPinv H₀ hH0_psd * Hhat j)ᵀ).trace := by
      have hAA : A * A = F₀ := psdSqrt_mul_self F₀ hF0_psd
      have hBiBi : Bi * Bi = (psdPinv H₀ hH0_psd)ᵀ := by
        have h := congrArg Matrix.transpose (psdInvSqrt_mul_self H₀ hH0_psd)
        rwa [Matrix.transpose_mul] at h
      have hHT_H : ∀ j, ((Hhat j)ᵀ)ᴴ = (Hhat j)ᵀ := fun j => by
        ext p q
        simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
        exact congrFun (congrFun (hHhat_H j).eq q) p
      rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hX_H : (X j)ᴴ = Bi * (Hhat j)ᵀ * A := by
        simp only [X, Matrix.conjTranspose_mul, hBi_H, hHT_H j, hA_H, Matrix.mul_assoc]
      rw [hX_H]
      calc
        (Bi * (Hhat j)ᵀ * A * (A * (Hhat j)ᵀ * Bi)).trace
          = ((Bi * (Hhat j)ᵀ * (A * A) * (Hhat j)ᵀ) * Bi).trace := by simp only [Matrix.mul_assoc]
        _ = (Bi * (Bi * (Hhat j)ᵀ * (A * A) * (Hhat j)ᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (((Bi * Bi) * (Hhat j)ᵀ) * ((A * A) * (Hhat j)ᵀ)).trace := by simp only [Matrix.mul_assoc]
        _ = (((A * A) * (Hhat j)ᵀ) * ((Bi * Bi) * (Hhat j)ᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (F₀ * ((Hhat j)ᵀ * (psdPinv H₀ hH0_psd)ᵀ * (Hhat j)ᵀ)).trace := by
              rw [hAA, hBiBi]; simp only [Matrix.mul_assoc]
        _ = (F₀ * (Hhat j * psdPinv H₀ hH0_psd * Hhat j)ᵀ).trace := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hcs := frobenius_sum_cauchy_schwarz Y X
    have hYY_le : ∑ j : Fin 5, Complex.re ((Y j)ᴴ * Y j).trace ≤ Complex.re (F₀ * H₀ᵀ).trace := by
      rw [← Complex.re_sum, hYY]
      have hdiff : (H₀ᵀ * (F₀ - ∑ j : Fin 5, F_j j * psdPinv F₀ hF0_psd * F_j j)).trace =
          (F₀ * H₀ᵀ).trace - (H₀ᵀ * ∑ j : Fin 5, F_j j * psdPinv F₀ hF0_psd * F_j j).trace := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm H₀ᵀ F₀]
      have hnn := trace_mul_posSemidef_nonneg hH0_psd.transpose hSF_le
      rw [hdiff, Complex.sub_re] at hnn
      linarith
    have hXX_le : ∑ j : Fin 5, Complex.re ((X j)ᴴ * X j).trace ≤ Complex.re (F₀ * H₀ᵀ).trace := by
      rw [← Complex.re_sum, hXX, hHhat_sum]
      have hdiff : (F₀ * (H₀ᵀ - (∑ k : Fin 5, H_k k * psdPinv H₀ hH0_psd * H_k k)ᵀ)).trace =
          (F₀ * H₀ᵀ).trace - (F₀ * (∑ k : Fin 5, H_k k * psdPinv H₀ hH0_psd * H_k k)ᵀ).trace := by
        rw [Matrix.mul_sub, Matrix.trace_sub]
      have hnn := trace_mul_posSemidef_nonneg hF0_psd (by
        have hT := hSG_le.transpose
        simpa [Matrix.transpose_sub] using hT)
      rw [hdiff, Complex.sub_re] at hnn
      linarith
    have hXX_nn : 0 ≤ ∑ j : Fin 5, Complex.re ((X j)ᴴ * X j).trace :=
      Finset.sum_nonneg fun j _ => by
        have h := trace_mul_posSemidef_nonneg Matrix.PosSemidef.one
          (Matrix.posSemidef_conjTranspose_mul_self (X j))
        simpa using h
    have hFH_nn : 0 ≤ Complex.re (F₀ * H₀ᵀ).trace :=
      trace_mul_posSemidef_nonneg hF0_psd hH0_psd.transpose
    have hsum_re_le : Complex.re (∑ j : Fin 5, (F_j j * (Hhat j)ᵀ).trace) ≤
        Complex.re (F₀ * H₀ᵀ).trace := by
      have hnorm_sq : (Complex.re (∑ j : Fin 5, (F_j j * (Hhat j)ᵀ).trace)) ^ 2 ≤
          (Complex.re (F₀ * H₀ᵀ).trace) ^ 2 := by
        have h2 : (∑ j : Fin 5, Complex.re ((Y j)ᴴ * Y j).trace) *
            (∑ j : Fin 5, Complex.re ((X j)ᴴ * X j).trace) ≤
            (Complex.re (F₀ * H₀ᵀ).trace) ^ 2 := by
          rw [sq]
          exact mul_le_mul hYY_le hXX_le hXX_nn hFH_nn
        have heq : ∑ j : Fin 5, ((Y j)ᴴ * X j).trace = ∑ j : Fin 5, (F_j j * (Hhat j)ᵀ).trace :=
          Finset.sum_congr rfl fun j _ => hYX j
        rw [← heq, Complex.re_sum]
        exact le_trans hcs h2
      nlinarith [sq_nonneg (Complex.re (F₀ * H₀ᵀ).trace - Complex.re (∑ j : Fin 5, (F_j j * (Hhat j)ᵀ).trace))]
    have h2re : 2 * Complex.re ((breuerHallWitnessO O * choi (Ψ₂.comp Ψ₁)).trace) =
        Complex.re (F₀ * H₀ᵀ).trace - Complex.re (∑ j : Fin 5, (F_j j * (Hhat j)ᵀ).trace) := by
      have := congrArg Complex.re h2tr
      simpa [Complex.sub_re] using this
    linarith
  refine ⟨hmain W, ?_⟩
  have hTB_eq : kronRect U W * partialTransposeB (breuerHallWitnessO O) * (kronRect U W)ᴴ =
      kronRect U (W * Vsymp) * breuerHallWitnessO O * (kronRect U (W * Vsymp))ᴴ := by
    rw [breuerHallWitnessO_TB, kron]
    have hL : kronRect U W * kronRect (1 : Mat 4) Vsymp = kronRect U (W * Vsymp) := by
      rw [kronRect_mul, Matrix.mul_one]
    have hR : (kronRect (1 : Mat 4) Vsymp)ᴴ * (kronRect U W)ᴴ =
        (kronRect U (W * Vsymp))ᴴ := by
      rw [← Matrix.conjTranspose_mul, hL]
    calc
      kronRect U W * (kronRect (1 : Mat 4) Vsymp * breuerHallWitnessO O *
          (kronRect (1 : Mat 4) Vsymp)ᴴ) * (kronRect U W)ᴴ
        = (kronRect U W * kronRect (1 : Mat 4) Vsymp) * breuerHallWitnessO O *
            ((kronRect (1 : Mat 4) Vsymp)ᴴ * (kronRect U W)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = kronRect U (W * Vsymp) * breuerHallWitnessO O * (kronRect U (W * Vsymp))ᴴ := by
            rw [hL, hR]
  rw [hTB_eq]
  exact hmain (W * Vsymp)

/-- **Theorem G(1) (Universal Breuer-Hall complete positivity and PPT)**:
For any `d₁, m ≥ 1` and any PPT maps `Φ₁ : M_{d₁} → M_m` and `Φ₂ : M_m → M_4`, the composition
`R_BH ∘ Φ₂ ∘ Φ₁` is BOTH completely positive and PPT (despite `R_BH` being indecomposable and
non-CP!). -/
theorem theoremG_part1_cp_ppt {d₁ m : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat m) (Φ₂ : Mat m →ₗ[ℂ] Mat 4)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂) :
    IsCP (breuerHallMap.comp (Φ₂.comp Φ₁)) ∧
    IsPPT (breuerHallMap.comp (Φ₂.comp Φ₁)) := by
  have hCP : IsCP (breuerHallMap.comp (Φ₂.comp Φ₁)) := by
    rw [IsCP, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : (choi (breuerHallMap.comp (Φ₂.comp Φ₁))).IsHermitian := by
      have hcp_herm : ∀ {n₁ n₂ : ℕ} (Ψ : Mat n₁ →ₗ[ℂ] Mat n₂), IsCP Ψ →
          ∀ X : Mat n₁, (Ψ X)ᴴ = Ψ Xᴴ := by
        intro n₁ n₂ Ψ hΨ X
        have hX := mat_eq_sum_single X
        conv_lhs => rw [hX]
        conv_rhs => rw [hX]
        simp only [map_sum, map_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hsingleH : (Matrix.single p q (1 : ℂ))ᴴ = Matrix.single q p (1 : ℂ) := by
          ext a b
          simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
          by_cases h1 : p = b <;> by_cases h2 : q = a <;> simp [h1, h2]
        have hchoiH : (Ψ (Matrix.single p q 1))ᴴ = Ψ (Matrix.single q p 1) := by
          ext x y
          have hent := congrFun (congrFun hΨ.isHermitian.eq (q, x)) (p, y)
          simpa [Matrix.conjTranspose_apply, choi] using hent
        rw [hsingleH, hchoiH]
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.conjTranspose_apply, choi, LinearMap.comp_apply]
      have h1 : (Φ₂ (Φ₁ (Matrix.single j i 1)))ᴴ = Φ₂ (Φ₁ (Matrix.single i j 1)) := by
        rw [hcp_herm Φ₂ hΦ₂.1, hcp_herm Φ₁ hΦ₁.1]
        congr 2
        ext p q
        simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
        by_cases h1 : j = q <;> by_cases h2 : i = p <;> simp [h1, h2]
      have h2 := congrFun (congrFun (breuerHallMap_conjTranspose (Φ₂ (Φ₁ (Matrix.single j i 1)))) a) b
      rw [h1] at h2
      simpa [Matrix.conjTranspose_apply] using h2
    refine ⟨hH, fun ψ => ?_⟩
    let M : Matrix (Fin d₁) (Fin 4) ℂ := fun i a => ψ (i, a)
    let Λ : Mat 4 →ₗ[ℂ] Mat 4 := (Φ₂.comp Φ₁).comp (adRect (M.map star))
    have hquad_eq : star ψ ⬝ᵥ (choi (breuerHallMap.comp (Φ₂.comp Φ₁)) *ᵥ ψ) =
        (kronRect M (1 : Mat 4) * breuerHallWitnessO 1 * (kronRect M (1 : Mat 4))ᴴ *
          choi (Φ₂.comp Φ₁)).trace := by
      have h1 : star ψ ⬝ᵥ (choi (breuerHallMap.comp (Φ₂.comp Φ₁)) *ᵥ ψ) =
          ∑ a : Fin 4, ∑ b : Fin 4, breuerHallMap (Λ (Matrix.single a b 1)) a b := by
        have hsingle : ∀ a b : Fin 4,
            adRect (M.map star) (Matrix.single a b 1) =
              ∑ i : Fin d₁, ∑ j : Fin d₁, (star (M i a) * M j b) • Matrix.single i j (1 : ℂ) := by
          intro a b
          conv_lhs => rw [mat_eq_sum_single (adRect (M.map star) (Matrix.single a b 1))]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          refine congrArg (· • Matrix.single i j (1 : ℂ)) ?_
          simp only [adRect, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.single, Matrix.of_apply]
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro k _ hka; simp [Ne.symm hka]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro l _ hlb
            rw [Finset.sum_eq_zero fun k _ => by simp [Ne.symm hlb], zero_mul]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        simp only [Λ, LinearMap.comp_apply, hsingle, map_sum, map_smul, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, choi,
          LinearMap.comp_apply, M, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext a; arg 2; ext j; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ a : Fin 4, ∑ b : Fin 4, breuerHallMap (Λ (Matrix.single a b 1)) a b =
          (breuerHallWitness * choi Λ).trace := by
        rw [← choi_breuerHallMap]
        have hstep : ∀ a b : Fin 4,
            breuerHallMap (Λ (Matrix.single a b 1)) a b =
              (breuerHallMap (Matrix.single b a 1) * Λ (Matrix.single a b 1)).trace := by
          intro a b
          have hE : breuerHallMap (Λ (Matrix.single a b 1)) a b =
              ((Matrix.single a b (1 : ℂ))ᴴ * breuerHallMap (Λ (Matrix.single a b 1))).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.single, Matrix.of_apply]
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro k _ hka; simp [Ne.symm hka]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            · intro l _ hlb
              refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hlb]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          have hEH : (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
            ext p q; simp [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]; by_cases h1 : a = q <;>
              by_cases h2 : b = p <;> simp [h1, h2]
          rw [hE, breuerHallMap_trace_selfAdjoint, breuerHallMap_conjTranspose, hEH]
        simp_rw [hstep]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, choi, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b; arg 2; ext a
          rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        conv_rhs =>
          rw [Finset.sum_comm]
          arg 2; ext a; rw [Finset.sum_comm]
      have h3 : (breuerHallWitness * choi Λ).trace =
          (kronRect M (1 : Mat 4) * breuerHallWitnessO 1 * (kronRect M (1 : Mat 4))ᴴ *
            choi (Φ₂.comp Φ₁)).trace := by
        rw [breuerHallWitness, choi_comp_adRect]
        simp only [kronRect_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
        calc
          (breuerHallWitnessO 1 * (kronRect Mᴴ (1 : Mat 4) * choi (Φ₂.comp Φ₁) *
              kronRect M (1 : Mat 4))).trace
            = (breuerHallWitnessO 1 * kronRect Mᴴ (1 : Mat 4) * choi (Φ₂.comp Φ₁) *
                kronRect M (1 : Mat 4)).trace := by simp only [Matrix.mul_assoc]
          _ = (kronRect M (1 : Mat 4) * (breuerHallWitnessO 1 * kronRect Mᴴ (1 : Mat 4) *
                choi (Φ₂.comp Φ₁))).trace := Matrix.trace_mul_comm _ _
          _ = (kronRect M (1 : Mat 4) * breuerHallWitnessO 1 * kronRect Mᴴ (1 : Mat 4) *
                choi (Φ₂.comp Φ₁)).trace := by simp only [Matrix.mul_assoc]
      rw [h1, h2, h3]
    have hre_nn : 0 ≤ Complex.re (star ψ ⬝ᵥ (choi (breuerHallMap.comp (Φ₂.comp Φ₁)) *ᵥ ψ)) := by
      rw [hquad_eq]
      exact (theoremG_part2_witness_nogo Φ₁ Φ₂ hΦ₁ hΦ₂ 1 (by simp) M 1).1
    rw [← posSemidef_re_dotProduct_eq_dotProduct hH ψ]
    exact complex_ofReal_nonneg hre_nn
  refine ⟨hCP, hCP, ?_⟩
  rw [IsCoCP]
  have htb : partialTransposeB (choi (breuerHallMap.comp (Φ₂.comp Φ₁))) =
      kron (1 : Mat d₁) Vsymp * choi (breuerHallMap.comp (Φ₂.comp Φ₁)) *
        (kron (1 : Mat d₁) Vsymp)ᴴ := by
    rw [kron_conjTranspose, Matrix.conjTranspose_one]
    ext ⟨i, a⟩ ⟨j, b⟩
    have htrans : (breuerHallMap (Φ₂ (Φ₁ (Matrix.single i j 1))))ᵀ =
        Vsymp * breuerHallMap (Φ₂ (Φ₁ (Matrix.single i j 1))) * Vsympᴴ := by
      have htau := breuerHallMap_tau (Φ₂ (Φ₁ (Matrix.single i j 1)))
      unfold tau at htau
      calc
        (breuerHallMap (Φ₂ (Φ₁ (Matrix.single i j 1))))ᵀ
          = (Vsymp * Vsympᴴ) * (breuerHallMap (Φ₂ (Φ₁ (Matrix.single i j 1))))ᵀ *
              (Vsymp * Vsympᴴ) := by rw [Vsymp_unitary', Matrix.one_mul, Matrix.mul_one]
        _ = Vsymp * (Vsympᴴ * (breuerHallMap (Φ₂ (Φ₁ (Matrix.single i j 1))))ᵀ * Vsymp) *
              Vsympᴴ := by simp only [Matrix.mul_assoc]
        _ = Vsymp * breuerHallMap (Φ₂ (Φ₁ (Matrix.single i j 1))) * Vsympᴴ := by rw [htau]
    have hent := congrFun (congrFun htrans a) b
    simp only [partialTransposeB, choi, LinearMap.comp_apply, Matrix.transpose_apply] at hent ⊢
    rw [hent]
    simp only [Matrix.mul_apply, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp only [↓reduceIte, one_mul]
      refine congrArg (· * Vsympᴴ c b) ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun e _ => ?_
        simp only [↓reduceIte, one_mul, choi, LinearMap.comp_apply]
      · intro k _ hki
        refine Finset.sum_eq_zero fun e _ => by simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hkj
      refine Finset.sum_eq_zero fun c _ => by simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [htb]
  exact hCP.mul_mul_conjTranspose_same _

end ChristandlPPT2
