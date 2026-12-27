module

public import ChristandlPPT2.Lemma2_OperatorBall

/-!
# Theorems A, B, C, Corollary 3.1 (`GL_15(ℝ)`), and Proposition 3.2 (Rank-1-Output Blind Spot)

This module proves all main results of Section 3 of the manuscript:
- `theoremA_case1`, `theoremA_case2`, `theoremA_one_sided_spin_factor`, `theoremA_self_compose`
  (Theorem A: one-sided spin-factor × arbitrary PPT composition).
- `theoremB_cs`, `theoremB_mu` (Theorem B: full 15-generator Clifford-`sp(2)` spectral-margin
  criterion) and `corollary_gl15` (Corollary 3.1: `GL_15(ℝ)` mixing refinement).
- `prop_blindspot_pure_norms`, `prop_blindspot_rank1_output`, `prop_blindspot_dephasing`
  (Proposition 3.2: exact rank-1-output structural obstruction).
- `theoremC_low_birank_and_local_rank3` (Theorem C: birank ≤ 4 and local-rank-3 reduction to `d = 3`,
  parametrized explicitly by the published `RankLeFourPPTDichotomy` and `PPT2Dim3` hypotheses
  with zero custom axioms).
-/

@[expose] public section

namespace ChristandlPPT2

open scoped Matrix BigOperators ComplexOrder

/-! ### Theorem A: One-sided spin-factor × arbitrary PPT composition -/

/-- **Theorem A, Case (1)**: If `Φ₁ : M_{d₁} → M_4` is CP with `ran(Φ₁) ⊆ T S_ℂ Tᴴ`, then `Φ₁` is
automatically PPT and `Φ₂ ∘ Φ₁ ∈ EB` for every arbitrary PPT map `Φ₂ : M_4 → M_{d₂}`. -/
theorem theoremA_case1 {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsCP Φ₁) (hΦ₂ : IsPPT Φ₂)
    (T : GL (Fin 4) ℂ)
    (hran : ∀ X : Mat d₁, ∃ S ∈ spinFactor, Φ₁ X = (T : Mat 4) * S * (T : Mat 4)ᴴ) :
    IsPPT Φ₁ ∧ IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  -- Show `tildePhi1 Φ₁ T X ∈ spinFactor` for all `X`, hence `Ea Φ₁ T a = 0` for all `a`.
  have htilde_ran : ∀ X : Mat d₁, tildePhi1 Φ₁ T X ∈ spinFactor := by
    intro X
    obtain ⟨S, hS, hEq⟩ := hran X
    have hTT : (T⁻¹ : Mat 4) * (T : Mat 4) = 1 := by simp
    have hTTH : (T : Mat 4)ᴴ * ((T⁻¹ : Mat 4))ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hTT, Matrix.conjTranspose_one]
    have hval : tildePhi1 Φ₁ T X = S := by
      change (T⁻¹ : Mat 4) * Φ₁ X * ((T⁻¹ : Mat 4))ᴴ = S
      rw [hEq]
      calc
        (T⁻¹ : Mat 4) * ((T : Mat 4) * S * (T : Mat 4)ᴴ) * ((T⁻¹ : Mat 4))ᴴ
          = ((T⁻¹ : Mat 4) * (T : Mat 4)) * S * ((T : Mat 4)ᴴ * ((T⁻¹ : Mat 4))ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = S := by rw [hTT, hTTH, Matrix.one_mul, Matrix.mul_one]
    rwa [hval]
  have hEa0 : ∀ a : Fin 10, Ea Φ₁ T a = 0 := by
    intro a
    ext i j
    rw [Ea, partialTraceB_choi_mul_kron_entry]
    have hmem : tildePhi1 Φ₁ T (Matrix.single i j 1) ∈ spinFactor := htilde_ran _
    have htau : tau (tildePhi1 Φ₁ T (Matrix.single i j 1)) = tildePhi1 Φ₁ T (Matrix.single i j 1) :=
      (mem_spinFactor_iff_tau_eq _).mp hmem
    change (tildePhi1 Φ₁ T (Matrix.single i j 1) * Lgen a).trace = 0
    have hneg : (tildePhi1 Φ₁ T (Matrix.single i j 1) * Lgen a).trace =
        -(tildePhi1 Φ₁ T (Matrix.single i j 1) * Lgen a).trace := by
      calc
        (tildePhi1 Φ₁ T (Matrix.single i j 1) * Lgen a).trace
          = (tau (tildePhi1 Φ₁ T (Matrix.single i j 1)) * Lgen a).trace := by rw [htau]
        _ = (Vsympᴴ * ((tildePhi1 Φ₁ T (Matrix.single i j 1))ᵀ * Vsymp * Lgen a)).trace := by
              unfold tau; simp only [Matrix.mul_assoc]
        _ = ((tildePhi1 Φ₁ T (Matrix.single i j 1))ᵀ * Vsymp * Lgen a * Vsympᴴ).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((tildePhi1 Φ₁ T (Matrix.single i j 1))ᵀ * (Vsymp * Lgen a * Vsympᴴ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((tildePhi1 Φ₁ T (Matrix.single i j 1))ᵀ * (-(Lgen a)ᵀ)).trace := by
              have hL' : Vsymp * Lgen a * Vsympᴴ = -(Lgen a)ᵀ := by rw [Lgen_transpose a, neg_neg]
              rw [hL']
        _ = -((Lgen a * tildePhi1 Φ₁ T (Matrix.single i j 1))ᵀ).trace := by
              rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.transpose_mul]
        _ = -(tildePhi1 Φ₁ T (Matrix.single i j 1) * Lgen a).trace := by
              rw [Matrix.trace_transpose, Matrix.trace_mul_comm]
    exact complex_eq_zero_of_eq_neg hneg
  -- Automatic PPT of `Φ₁`: `C_{Φ̃₁}^{T_B} = (1 ⊗ V) C_{Φ̃₁} (1 ⊗ V)ᴴ ⪰ 0`, then conjugate by `1 ⊗ T`.
  have htilde_cp : (choi (tildePhi1 Φ₁ T)).PosSemidef := by
    rw [tildePhi1, choi_adMap_comp]; exact hΦ₁.mul_mul_conjTranspose_same _
  have htilde_cocp : (partialTransposeB (choi (tildePhi1 Φ₁ T))).PosSemidef := by
    have h4eq : (4 : ℂ) • choi (tildePhi1 Φ₁ T) =
        kron (F0 Φ₁ T) 1 + ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k) := by
      have h := choi_tildePhi1_expand Φ₁ T
      have hz : ∑ a : Fin 10, kron (Ea Φ₁ T a) (Lgen a) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hEa0 a, kron_zero_left]
      rwa [hz, add_zero] at h
    have hTB4 : (4 : ℂ) • partialTransposeB (choi (tildePhi1 Φ₁ T)) =
        kron (1 : Mat d₁) Vsymp * ((4 : ℂ) • choi (tildePhi1 Φ₁ T)) *
          (kron (1 : Mat d₁) Vsymp)ᴴ := by
      rw [← partialTransposeB_smul, h4eq, partialTransposeB_add, partialTransposeB_kron,
        partialTransposeB_sum, Matrix.transpose_one, kron_conjTranspose, Matrix.conjTranspose_one]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
        partialTransposeB_kron, kron_mul, Matrix.one_mul, Matrix.mul_one, Vsymp_unitary']
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [gamma_transpose k]
    have hTB : partialTransposeB (choi (tildePhi1 Φ₁ T)) =
        kron (1 : Mat d₁) Vsymp * choi (tildePhi1 Φ₁ T) * (kron (1 : Mat d₁) Vsymp)ᴴ := by
      have h1 : (4 : ℂ) • partialTransposeB (choi (tildePhi1 Φ₁ T)) =
          (4 : ℂ) • (kron (1 : Mat d₁) Vsymp * choi (tildePhi1 Φ₁ T) * (kron (1 : Mat d₁) Vsymp)ᴴ) := by
        rw [hTB4, Matrix.mul_smul, Matrix.smul_mul]
      have := congrArg ((1 / 4 : ℂ) • ·) h1
      simpa [smul_smul] using this
    rw [hTB]
    exact htilde_cp.mul_mul_conjTranspose_same _
  have hΦ₁_ppt : IsPPT Φ₁ := by
    have hrec : (adMap (T : Mat 4)).comp (tildePhi1 Φ₁ T) = Φ₁ := by
      ext X i j
      simp only [tildePhi1, LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hTT : (T : Mat 4) * (T⁻¹ : Mat 4) = 1 := by simp
      have hTTH : ((T⁻¹ : Mat 4))ᴴ * (T : Mat 4)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hTT, Matrix.conjTranspose_one]
      have hcancel : (T : Mat 4) * ((T⁻¹ : Mat 4) * Φ₁ X * ((T⁻¹ : Mat 4))ᴴ) * (T : Mat 4)ᴴ = Φ₁ X := by
        calc
          (T : Mat 4) * ((T⁻¹ : Mat 4) * Φ₁ X * ((T⁻¹ : Mat 4))ᴴ) * (T : Mat 4)ᴴ
            = ((T : Mat 4) * (T⁻¹ : Mat 4)) * Φ₁ X * (((T⁻¹ : Mat 4))ᴴ * (T : Mat 4)ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = Φ₁ X := by rw [hTT, hTTH, Matrix.one_mul, Matrix.mul_one]
      rw [hcancel]
    rw [← hrec]
    exact isPPT_adMap_comp (T : Mat 4) ⟨htilde_cp, htilde_cocp⟩
  refine ⟨hΦ₁_ppt, ?_⟩
  -- Apply Lemma 2 (`m = 5`, `α = β = 1`) to `4 C_{Φ₂ ∘ Φ₁} = F₀ ⊗ G₀ + ∑ F_k ⊗ G_k`.
  have hcomp : (4 : ℝ) • choi (Φ₂.comp Φ₁) =
      kron (F0 Φ₁ T) (G0 Φ₂ T) + ∑ k : Fin 5, kron (Fk Φ₁ T k) (Gk Φ₂ T k) := by
    have h := choi_compose_clifford_sp2 Φ₁ Φ₂ T
    have hz : ∑ a : Fin 10, kron (Ea Φ₁ T a) (Ha Φ₂ T a) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hEa0 a, kron_zero_left]
    rw [hz, add_zero] at h
    have h4 : (4 : ℝ) • choi (Φ₂.comp Φ₁) = (4 : ℂ) • choi (Φ₂.comp Φ₁) := by
      ext p q; simp [Complex.real_smul]
    rw [h4]; exact h
  have hsep4 : IsSeparable ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [hcomp]
    exact lemma2_operator_ball (F0 Φ₁ T) (G0 Φ₂ T)
      (F0_posSemidef Φ₁ T hΦ₁) (G0_posSemidef Φ₂ T hΦ₂.1)
      (Fk Φ₁ T) (Gk Φ₂ T)
      (Fk_isHermitian Φ₁ T hΦ₁) (Gk_isHermitian Φ₂ T hΦ₂.1)
      (cp_left_ker_inclusions Φ₁ T hΦ₁).1
      (cp_right_ker_inclusions Φ₂ T hΦ₂.1).1
      1 1 zero_le_one zero_le_one (by norm_num)
      (by rw [one_smul]; exact ppt_SF_le_F0 Φ₁ T hΦ₁_ppt)
      (by rw [one_smul]; exact ppt_SG_le_G0 Φ₂ T hΦ₂)
  have heq : choi (Φ₂.comp Φ₁) = (1 / 4 : ℝ) • ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [smul_smul]; norm_num
  rw [IsEntanglementBreaking, heq]
  exact isSeparable_smul (by norm_num) hsep4

/-- **Theorem A, Case (2)**: If `Φ₂ : M_4 → M_{d₂}` is CP with `ran(Φ₂^*) ⊆ (Tᴴ)⁻¹ S_ℂ T⁻¹`
(equivalently `Tᴴ Φ₂^*(Y) T ∈ S_ℂ` for all `Y`), then `Φ₂` is automatically PPT and
`Φ₂ ∘ Φ₁ ∈ EB` for every arbitrary PPT map `Φ₁ : M_{d₁} → M_4`. -/
theorem theoremA_case2 {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsCP Φ₂)
    (T : GL (Fin 4) ℂ)
    (hran : ∀ Y : Mat d₂, (T : Mat 4)ᴴ * adjointMap Φ₂ Y * (T : Mat 4) ∈ spinFactor) :
    IsPPT Φ₂ ∧ IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  -- Show `Ha Φ₂ T a = 0` for all `a`.
  have hspin_conj : ∀ S : Mat 4, S ∈ spinFactor → Sᴴ ∈ spinFactor := by
    intro S hS
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hS
    · intro x hx
      rcases hx with rfl | ⟨k, rfl⟩
      · rw [Matrix.conjTranspose_one]; exact Submodule.subset_span (Or.inl rfl)
      · rw [(gamma_isHermitian k).eq]; exact Submodule.subset_span (Or.inr ⟨k, rfl⟩)
    · rw [Matrix.conjTranspose_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx
  have hHa0 : ∀ a : Fin 10, Ha Φ₂ T a = 0 := by
    intro a
    have htr0 : ∀ Y : Mat d₂, (Yᴴ * Ha Φ₂ T a).trace = 0 := by
      intro Y
      change (Yᴴ * Φ₂ ((T : Mat 4) * Lgen a * (T : Mat 4)ᴴ)).trace = 0
      rw [trace_adjointMap]
      have hcy : ((adjointMap Φ₂ Y)ᴴ * ((T : Mat 4) * Lgen a * (T : Mat 4)ᴴ)).trace =
          (((T : Mat 4)ᴴ * adjointMap Φ₂ Y * (T : Mat 4))ᴴ * Lgen a).trace := by
        calc
          ((adjointMap Φ₂ Y)ᴴ * ((T : Mat 4) * Lgen a * (T : Mat 4)ᴴ)).trace
            = (((adjointMap Φ₂ Y)ᴴ * (T : Mat 4) * Lgen a) * (T : Mat 4)ᴴ).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((T : Mat 4)ᴴ * ((adjointMap Φ₂ Y)ᴴ * (T : Mat 4) * Lgen a)).trace :=
                Matrix.trace_mul_comm _ _
          _ = (((T : Mat 4)ᴴ * adjointMap Φ₂ Y * (T : Mat 4))ᴴ * Lgen a).trace := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  Matrix.mul_assoc]
      rw [hcy]
      have hmem : ((T : Mat 4)ᴴ * adjointMap Φ₂ Y * (T : Mat 4))ᴴ ∈ spinFactor :=
        hspin_conj _ (hran Y)
      have htau := (mem_spinFactor_iff_tau_eq _).mp hmem
      set S := ((T : Mat 4)ᴴ * adjointMap Φ₂ Y * (T : Mat 4))ᴴ
      have hneg : (S * Lgen a).trace = -(S * Lgen a).trace := by
        calc
          (S * Lgen a).trace = (tau S * Lgen a).trace := by rw [htau]
          _ = (Vsympᴴ * (Sᵀ * Vsymp * Lgen a)).trace := by unfold tau; simp only [Matrix.mul_assoc]
          _ = (Sᵀ * Vsymp * Lgen a * Vsympᴴ).trace := Matrix.trace_mul_comm _ _
          _ = (Sᵀ * (Vsymp * Lgen a * Vsympᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = (Sᵀ * (-(Lgen a)ᵀ)).trace := by
                have hL' : Vsymp * Lgen a * Vsympᴴ = -(Lgen a)ᵀ := by rw [Lgen_transpose a, neg_neg]
                rw [hL']
          _ = -((Lgen a * S)ᵀ).trace := by
                rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.transpose_mul]
          _ = -(S * Lgen a).trace := by rw [Matrix.trace_transpose, Matrix.trace_mul_comm]
      exact complex_eq_zero_of_eq_neg hneg
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (htr0 (Ha Φ₂ T a))
  -- Automatic PPT of `Φ₂`: `C_{Φ̃₂}^{T_A} = (Vᴴ ⊗ 1) C_{Φ̃₂} (Vᴴ ⊗ 1)ᴴ ⪰ 0`, then undo `Ad_T`.
  have htilde_cp : (choi (tildePhi2 Φ₂ T)).PosSemidef := by
    rw [tildePhi2, choi_comp_adMap]; exact hΦ₂.mul_mul_conjTranspose_same _
  have htilde_cocp : (partialTransposeB (choi (tildePhi2 Φ₂ T))).PosSemidef := by
    rw [partialTransposeB_posSemidef_iff_partialTransposeA]
    have h4eq : (4 : ℂ) • choi (tildePhi2 Φ₂ T) =
        kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k) := by
      have h := choi_tildePhi2_expand Φ₂ T
      have hz : ∑ a : Fin 10, kron (Lgen a)ᵀ (Ha Φ₂ T a) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hHa0 a, kron_zero_right]
      rwa [hz, add_zero] at h
    have hTA4 : (4 : ℂ) • partialTransposeA (choi (tildePhi2 Φ₂ T)) =
        kron Vsympᴴ (1 : Mat d₂) * ((4 : ℂ) • choi (tildePhi2 Φ₂ T)) *
          (kron Vsympᴴ (1 : Mat d₂))ᴴ := by
      rw [← partialTransposeA_smul, h4eq, partialTransposeA_add, partialTransposeA_kron,
        partialTransposeA_sum, Matrix.transpose_one, kron_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
        partialTransposeA_kron, Matrix.transpose_transpose, kron_mul, Matrix.one_mul,
        Matrix.mul_one, Vsymp_unitary]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by
        have ht : Vsympᴴ * (gamma k)ᵀ * Vsymp = gamma k := tau_gamma k
        rw [ht]
    have hTA : partialTransposeA (choi (tildePhi2 Φ₂ T)) =
        kron Vsympᴴ (1 : Mat d₂) * choi (tildePhi2 Φ₂ T) * (kron Vsympᴴ (1 : Mat d₂))ᴴ := by
      have h1 : (4 : ℂ) • partialTransposeA (choi (tildePhi2 Φ₂ T)) =
          (4 : ℂ) • (kron Vsympᴴ (1 : Mat d₂) * choi (tildePhi2 Φ₂ T) * (kron Vsympᴴ (1 : Mat d₂))ᴴ) := by
        rw [hTA4, Matrix.mul_smul, Matrix.smul_mul]
      have := congrArg ((1 / 4 : ℂ) • ·) h1
      simpa [smul_smul] using this
    rw [hTA]
    exact htilde_cp.mul_mul_conjTranspose_same _
  have hΦ₂_ppt : IsPPT Φ₂ := by
    have hrec : (tildePhi2 Φ₂ T).comp (adMap (T⁻¹ : Mat 4)) = Φ₂ := by
      ext X i j
      simp only [tildePhi2, LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hTT : (T : Mat 4) * (T⁻¹ : Mat 4) = 1 := by simp
      have hTTH : ((T⁻¹ : Mat 4))ᴴ * (T : Mat 4)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hTT, Matrix.conjTranspose_one]
      have hcancel : (T : Mat 4) * ((T⁻¹ : Mat 4) * X * ((T⁻¹ : Mat 4))ᴴ) * (T : Mat 4)ᴴ = X := by
        calc
          (T : Mat 4) * ((T⁻¹ : Mat 4) * X * ((T⁻¹ : Mat 4))ᴴ) * (T : Mat 4)ᴴ
            = ((T : Mat 4) * (T⁻¹ : Mat 4)) * X * (((T⁻¹ : Mat 4))ᴴ * (T : Mat 4)ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = X := by rw [hTT, hTTH, Matrix.one_mul, Matrix.mul_one]
      rw [hcancel]
    rw [← hrec]
    exact isPPT_comp_adMap (T⁻¹ : Mat 4) ⟨htilde_cp, htilde_cocp⟩
  refine ⟨hΦ₂_ppt, ?_⟩
  have hcomp : (4 : ℝ) • choi (Φ₂.comp Φ₁) =
      kron (F0 Φ₁ T) (G0 Φ₂ T) + ∑ k : Fin 5, kron (Fk Φ₁ T k) (Gk Φ₂ T k) := by
    have h := choi_compose_clifford_sp2 Φ₁ Φ₂ T
    have hz : ∑ a : Fin 10, kron (Ea Φ₁ T a) (Ha Φ₂ T a) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hHa0 a, kron_zero_right]
    rw [hz, add_zero] at h
    have h4 : (4 : ℝ) • choi (Φ₂.comp Φ₁) = (4 : ℂ) • choi (Φ₂.comp Φ₁) := by
      ext p q; simp [Complex.real_smul]
    rw [h4]; exact h
  have hsep4 : IsSeparable ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [hcomp]
    exact lemma2_operator_ball (F0 Φ₁ T) (G0 Φ₂ T)
      (F0_posSemidef Φ₁ T hΦ₁.1) (G0_posSemidef Φ₂ T hΦ₂)
      (Fk Φ₁ T) (Gk Φ₂ T)
      (Fk_isHermitian Φ₁ T hΦ₁.1) (Gk_isHermitian Φ₂ T hΦ₂)
      (cp_left_ker_inclusions Φ₁ T hΦ₁.1).1
      (cp_right_ker_inclusions Φ₂ T hΦ₂).1
      1 1 zero_le_one zero_le_one (by norm_num)
      (by rw [one_smul]; exact ppt_SF_le_F0 Φ₁ T hΦ₁)
      (by rw [one_smul]; exact ppt_SG_le_G0 Φ₂ T hΦ₂_ppt)
  have heq : choi (Φ₂.comp Φ₁) = (1 / 4 : ℝ) • ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [smul_smul]; norm_num
  rw [IsEntanglementBreaking, heq]
  exact isSeparable_smul (by norm_num) hsep4

/-- **Theorem A (Unified statement)**: One-sided spin-factor × arbitrary PPT composition is EB. -/
theorem theoremA_one_sided_spin_factor {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂)
    (h : ∃ T : GL (Fin 4) ℂ,
      (∀ X : Mat d₁, ∃ S ∈ spinFactor, Φ₁ X = (T : Mat 4) * S * (T : Mat 4)ᴴ) ∨
      (∀ Y : Mat d₂, (T : Mat 4)ᴴ * adjointMap Φ₂ Y * (T : Mat 4) ∈ spinFactor)) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  rcases h with ⟨T, h1 | h2⟩
  · exact (theoremA_case1 Φ₁ Φ₂ hΦ₁.1 hΦ₂ T h1).2
  · exact (theoremA_case2 Φ₁ Φ₂ hΦ₁ hΦ₂.1 T h2).2

/-- Theorem A self-composition corollary on `M_4(ℂ)`. -/
theorem theoremA_self_compose (Φ : Mat 4 →ₗ[ℂ] Mat 4) (hΦ : IsCP Φ)
    (T : GL (Fin 4) ℂ)
    (hran : ∀ X : Mat 4, ∃ S ∈ spinFactor, Φ X = (T : Mat 4) * S * (T : Mat 4)ᴴ) :
    IsPPT Φ ∧ IsEntanglementBreaking (Φ.comp Φ) := by
  have hzero_ppt : IsPPT (0 : Mat 4 →ₗ[ℂ] Mat 4) := by
    have hz : choi (0 : Mat 4 →ₗ[ℂ] Mat 4) = 0 := by ext ⟨i, a⟩ ⟨j, b⟩; simp [choi]
    have hpt0 : partialTransposeB (0 : BiMat 4 4) = 0 := by ext p q; simp [partialTransposeB]
    exact ⟨by rw [IsCP, hz]; exact Matrix.PosSemidef.zero,
      by rw [IsCoCP, hz, hpt0]; exact Matrix.PosSemidef.zero⟩
  have hppt : IsPPT Φ := (theoremA_case1 Φ 0 hΦ hzero_ppt T hran).1
  exact theoremA_case1 Φ Φ hΦ hppt T hran

/-! ### Theorem B and Corollary 3.1 (`GL_15(ℝ)` mixing refinement) -/

/-- The 15-tuple of left Hermitian coefficient operators `(F₁..F₅, E₁..E₁₀)`. -/
noncomputable def coeff15Left {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) :
    Fin 15 → Mat d₁ :=
  fun p => if h : p.val < 5 then Fk Φ₁ T ⟨p.val, h⟩ else Ea Φ₁ T ⟨p.val - 5, by omega⟩

/-- The 15-tuple of right Hermitian coefficient operators `(G₁..G₅, H₁..H₁₀)`. -/
def coeff15Right {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) :
    Fin 15 → Mat d₂ :=
  fun p => if h : p.val < 5 then Gk Φ₂ T ⟨p.val, h⟩ else Ha Φ₂ T ⟨p.val - 5, by omega⟩

lemma sum_fin15_split {α : Type*} [AddCommMonoid α] (f : Fin 15 → α) :
    ∑ p : Fin 15, f p =
      ∑ k : Fin 5, f ⟨k.val, by omega⟩ + ∑ a : Fin 10, f ⟨a.val + 5, by omega⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  abel

lemma choi_compose_coeff15 {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) :
    (4 : ℝ) • choi (Φ₂.comp Φ₁) =
      kron (F0 Φ₁ T) (G0 Φ₂ T) + ∑ p : Fin 15, kron (coeff15Left Φ₁ T p) (coeff15Right Φ₂ T p) := by
  have h := choi_compose_clifford_sp2 Φ₁ Φ₂ T
  have h4 : (4 : ℝ) • choi (Φ₂.comp Φ₁) = (4 : ℂ) • choi (Φ₂.comp Φ₁) := by
    ext p q; simp [Complex.real_smul]
  rw [h4, h, sum_fin15_split, add_assoc]
  refine congrArg (kron (F0 Φ₁ T) (G0 Φ₂ T) + ·) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun k _ => by simp [coeff15Left, coeff15Right, k.isLt]
  · refine Finset.sum_congr rfl fun a _ => by
      have hnot : ¬ (a.val + 5 < 5) := by omega
      simp [coeff15Left, coeff15Right, hnot]

/-- **Corollary 3.1 (`GL_15(ℝ)` mixing refinement)**: for any `T ∈ GL_4(ℂ)` and `M ∈ GL_15(ℝ)`,
if `∑_p X̂_p F₀⁺ X̂_p ≼ F₀` and `∑_p Ŷ_p G₀⁺ Ŷ_p ≼ G₀`, then `Φ₂ ∘ Φ₁ ∈ EB`. -/
theorem corollary_gl15 {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂)
    (T : GL (Fin 4) ℂ) (M : GL (Fin 15) ℝ)
    (hX : LoewnerLE
      (∑ p : Fin 15,
        (∑ q : Fin 15, ((M : Matrix (Fin 15) (Fin 15) ℝ) p q : ℝ) • coeff15Left Φ₁ T q) *
        psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) *
        (∑ q : Fin 15, ((M : Matrix (Fin 15) (Fin 15) ℝ) p q : ℝ) • coeff15Left Φ₁ T q))
      (F0 Φ₁ T))
    (hY : LoewnerLE
      (∑ p : Fin 15,
        (∑ q : Fin 15, ((M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p : ℝ) • coeff15Right Φ₂ T q) *
        psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) *
        (∑ q : Fin 15, ((M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p : ℝ) • coeff15Right Φ₂ T q))
      (G0 Φ₂ T)) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  let Xhat : Fin 15 → Mat d₁ := fun p =>
    ∑ q : Fin 15, ((M : Matrix (Fin 15) (Fin 15) ℝ) p q : ℝ) • coeff15Left Φ₁ T q
  let Yhat : Fin 15 → Mat d₂ := fun p =>
    ∑ q : Fin 15, ((M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p : ℝ) • coeff15Right Φ₂ T q
  have hXL_H : ∀ q, (coeff15Left Φ₁ T q).IsHermitian := fun q => by
    unfold coeff15Left; split_ifs
    · exact Fk_isHermitian Φ₁ T hΦ₁.1 _
    · exact Ea_isHermitian Φ₁ T hΦ₁.1 _
  have hYR_H : ∀ q, (coeff15Right Φ₂ T q).IsHermitian := fun q => by
    unfold coeff15Right; split_ifs
    · exact Gk_isHermitian Φ₂ T hΦ₂.1 _
    · exact Ha_isHermitian Φ₂ T hΦ₂.1 _
  have hXhat_H : ∀ p, (Xhat p).IsHermitian := fun p => by
    change (∑ q : Fin 15, ((M : Matrix (Fin 15) (Fin 15) ℝ) p q : ℝ) • coeff15Left Φ₁ T q)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul, (hXL_H q).apply]
  have hYhat_H : ∀ p, (Yhat p).IsHermitian := fun p => by
    change (∑ q : Fin 15, ((M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p : ℝ) • coeff15Right Φ₂ T q)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul, (hYR_H q).apply]
  have hKerX : ∀ p v, F0 Φ₁ T *ᵥ v = 0 → Xhat p *ᵥ v = 0 := fun p v hv => by
    simp only [Xhat, Matrix.sum_mulVec, Matrix.smul_mulVec]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hq : coeff15Left Φ₁ T q *ᵥ v = 0 := by
      unfold coeff15Left; split_ifs
      · exact (cp_left_ker_inclusions Φ₁ T hΦ₁.1).1 _ v hv
      · exact (cp_left_ker_inclusions Φ₁ T hΦ₁.1).2 _ v hv
    rw [hq, smul_zero]
  have hKerY : ∀ p v, G0 Φ₂ T *ᵥ v = 0 → Yhat p *ᵥ v = 0 := fun p v hv => by
    simp only [Yhat, Matrix.sum_mulVec, Matrix.smul_mulVec]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hq : coeff15Right Φ₂ T q *ᵥ v = 0 := by
      unfold coeff15Right; split_ifs
      · exact (cp_right_ker_inclusions Φ₂ T hΦ₂.1).1 _ v hv
      · exact (cp_right_ker_inclusions Φ₂ T hΦ₂.1).2 _ v hv
    rw [hq, smul_zero]
  have hmix : ∑ p : Fin 15, kron (Xhat p) (Yhat p) =
      ∑ q : Fin 15, kron (coeff15Left Φ₁ T q) (coeff15Right Φ₂ T q) := by
    have hMM : (M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) * (M : Matrix (Fin 15) (Fin 15) ℝ) = 1 := by simp
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Xhat, Yhat, Matrix.sum_apply, kron, kronRect, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, Complex.real_smul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext q
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single q]
    · have hent := congrFun (congrFun hMM q) q
      simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at hent
      have hfac : ∑ p : Fin 15,
          ((M : Matrix (Fin 15) (Fin 15) ℝ) p q : ℂ) * coeff15Left Φ₁ T q i j *
          (((M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p : ℂ) * coeff15Right Φ₂ T q a b) =
          ((∑ p : Fin 15, (M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p * (M : Matrix (Fin 15) (Fin 15) ℝ) p q : ℝ) : ℂ) *
            (coeff15Left Φ₁ T q i j * coeff15Right Φ₂ T q a b) := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by rw [Complex.ofReal_mul]; ring
      rw [hfac, hent, Complex.ofReal_one, one_mul]
    · intro r _ hrq
      have hent := congrFun (congrFun hMM q) r
      simp only [Matrix.mul_apply, Matrix.one_apply, hrq.symm, ↓reduceIte] at hent
      have hfac : ∑ p : Fin 15,
          ((M : Matrix (Fin 15) (Fin 15) ℝ) p r : ℂ) * coeff15Left Φ₁ T r i j *
          (((M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p : ℂ) * coeff15Right Φ₂ T q a b) =
          ((∑ p : Fin 15, (M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p * (M : Matrix (Fin 15) (Fin 15) ℝ) p r : ℝ) : ℂ) *
            (coeff15Left Φ₁ T r i j * coeff15Right Φ₂ T q a b) := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by rw [Complex.ofReal_mul]; ring
      rw [hfac, hent, Complex.ofReal_zero, zero_mul]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hsep4 : IsSeparable ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [choi_compose_coeff15, ← hmix]
    exact lemma2_operator_ball (F0 Φ₁ T) (G0 Φ₂ T)
      (F0_posSemidef Φ₁ T hΦ₁.1) (G0_posSemidef Φ₂ T hΦ₂.1)
      Xhat Yhat hXhat_H hYhat_H hKerX hKerY
      1 1 zero_le_one zero_le_one (by norm_num)
      (by simpa [one_smul] using hX)
      (by simpa [one_smul] using hY)
  have heq : choi (Φ₂.comp Φ₁) = (1 / 4 : ℝ) • ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
    rw [smul_smul]; norm_num
  rw [IsEntanglementBreaking, heq]
  exact isSeparable_smul (by norm_num) hsep4

/-- **Theorem B (`(c, s)` form)**: If there exist `T ∈ GL_4(ℂ)` and `c, s > 0` such that
`c² S_F(T) + s² S_E(T) ≼ F₀(T)` and `c⁻² S_G(T) + s⁻² S_H(T) ≼ G₀(T)`, then `Φ₂ ∘ Φ₁ ∈ EB`. -/
theorem theoremB_cs {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂)
    (T : GL (Fin 4) ℂ) (c s : ℝ) (hc : 0 < c) (hs : 0 < s)
    (h1 : LoewnerLE ((c ^ 2) • SF Φ₁ T hΦ₁.1 + (s ^ 2) • SE Φ₁ T hΦ₁.1) (F0 Φ₁ T))
    (h2 : LoewnerLE ((c⁻¹ ^ 2) • SG Φ₂ T hΦ₂.1 + (s⁻¹ ^ 2) • SH Φ₂ T hΦ₂.1) (G0 Φ₂ T)) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  let diagVec : Fin 15 → ℝ := fun p => if p.val < 5 then c else s
  let diagInv : Fin 15 → ℝ := fun p => if p.val < 5 then c⁻¹ else s⁻¹
  have hmul : Matrix.diagonal diagVec * Matrix.diagonal diagInv = 1 := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte,
        diagVec, diagInv]
      split_ifs
      · exact mul_inv_cancel₀ (ne_of_gt hc)
      · exact mul_inv_cancel₀ (ne_of_gt hs)
    · simp [hpq]
  have hmul' : Matrix.diagonal diagInv * Matrix.diagonal diagVec = 1 := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte,
        diagVec, diagInv]
      split_ifs
      · exact inv_mul_cancel₀ (ne_of_gt hc)
      · exact inv_mul_cancel₀ (ne_of_gt hs)
    · simp [hpq]
  let M : GL (Fin 15) ℝ :=
    { val := Matrix.diagonal diagVec
      inv := Matrix.diagonal diagInv
      val_inv := hmul
      inv_val := hmul' }
  refine corollary_gl15 Φ₁ Φ₂ hΦ₁ hΦ₂ T M ?_ ?_
  · have hX_eq : ∑ p : Fin 15,
        (∑ q : Fin 15, ((M : Matrix (Fin 15) (Fin 15) ℝ) p q : ℝ) • coeff15Left Φ₁ T q) *
        psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) *
        (∑ q : Fin 15, ((M : Matrix (Fin 15) (Fin 15) ℝ) p q : ℝ) • coeff15Left Φ₁ T q) =
        (c ^ 2) • SF Φ₁ T hΦ₁.1 + (s ^ 2) • SE Φ₁ T hΦ₁.1 := by
      have hterm : ∀ p : Fin 15,
          ∑ q : Fin 15, ((M : Matrix (Fin 15) (Fin 15) ℝ) p q : ℝ) • coeff15Left Φ₁ T q =
          diagVec p • coeff15Left Φ₁ T p := fun p => by
        rw [Finset.sum_eq_single p]
        · simp [M]
        · intro q _ hqp; simp [M, Ne.symm hqp]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      simp_rw [hterm]
      rw [sum_fin15_split, SF, SE, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp [diagVec, coeff15Left, k.isLt, smul_smul, sq]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have hnot : ¬ (a.val + 5 < 5) := by omega
        simp [diagVec, coeff15Left, hnot, smul_smul, sq]
    rwa [hX_eq]
  · have hMinv : (M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) = Matrix.diagonal diagInv :=
      Matrix.inv_eq_right_inv hmul
    have hY_eq : ∑ p : Fin 15,
        (∑ q : Fin 15, ((M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p : ℝ) • coeff15Right Φ₂ T q) *
        psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) *
        (∑ q : Fin 15, ((M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p : ℝ) • coeff15Right Φ₂ T q) =
        (c⁻¹ ^ 2) • SG Φ₂ T hΦ₂.1 + (s⁻¹ ^ 2) • SH Φ₂ T hΦ₂.1 := by
      have hterm : ∀ p : Fin 15,
          ∑ q : Fin 15, ((M⁻¹ : Matrix (Fin 15) (Fin 15) ℝ) q p : ℝ) • coeff15Right Φ₂ T q =
          diagInv p • coeff15Right Φ₂ T p := fun p => by
        rw [hMinv, Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      simp_rw [hterm]
      rw [sum_fin15_split, SG, SH, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp [diagInv, coeff15Right, k.isLt, smul_smul, sq]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have hnot : ¬ (a.val + 5 < 5) := by omega
        simp [diagInv, coeff15Right, hnot, smul_smul, sq]
    rwa [hY_eq]

/-- Helper: infimum attainment for `LoewnerLE S (r • Δ)` via closedness of `PosSemidef`. -/
lemma loewnerLE_sInf_attained {d : ℕ} (S Δ : Mat d) (hΔ : Δ.PosSemidef)
    (r : NNReal)
    (hinf : sInf {μ : ENNReal | ∃ q : NNReal, μ = (q : ENNReal) ∧ LoewnerLE S ((q : ℝ) • Δ)} = (r : ENNReal)) :
    LoewnerLE S ((r : ℝ) • Δ) := by
  -- For every `n : ℕ`, there exists `q_n ≤ r + 1/(n+1)` with `S ≼ q_n • Δ`, hence `S ≼ (r + 1/(n+1)) • Δ`.
  have hseq : ∀ n : ℕ, LoewnerLE S (((r : ℝ) + ((n : ℝ) + 1)⁻¹) • Δ) := by
    intro n
    have hlt : (r : ENNReal) < ((r : ENNReal) + (((n : ℝ) + 1)⁻¹ |> Real.toNNReal : ENNReal)) := by
      have hpos : (0 : NNReal) < Real.toNNReal ((n : ℝ) + 1)⁻¹ :=
        Real.toNNReal_pos.mpr (by positivity)
      rw [← ENNReal.coe_add]
      exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right r hpos)
    rw [← hinf] at hlt
    obtain ⟨μ, ⟨q, rfl, hq⟩, hq_lt⟩ := sInf_lt_iff.mp hlt
    have hq_le : (q : ℝ) ≤ (r : ℝ) + ((n : ℝ) + 1)⁻¹ := by
      rw [hinf, ← ENNReal.coe_add, ENNReal.coe_lt_coe] at hq_lt
      have h1 : (q : ℝ) < (r : ℝ) + (Real.toNNReal ((n : ℝ) + 1)⁻¹ : ℝ) := by
        exact_mod_cast hq_lt
      rw [Real.coe_toNNReal _ (by positivity)] at h1
      exact le_of_lt h1
    have hdiff : LoewnerLE ((q : ℝ) • Δ) (((r : ℝ) + ((n : ℝ) + 1)⁻¹) • Δ) := by
      rw [LoewnerLE, ← sub_smul]
      exact posSemidef_real_smul (by linarith) hΔ
    exact loewnerLE_trans hq hdiff
  -- Take `n → ∞` using `isClosed_posSemidef`.
  have htend : Filter.Tendsto (fun n : ℕ => (((r : ℝ) + ((n : ℝ) + 1)⁻¹) • Δ) - S) Filter.atTop
      (nhds (((r : ℝ) • Δ) - S)) := by
    have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hadd : Filter.Tendsto (fun n : ℕ => (r : ℝ) + ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (r : ℝ)) := by
      simpa using tendsto_const_nhds.add hinv
    exact (hadd.smul tendsto_const_nhds).sub tendsto_const_nhds
  exact (isClosed_posSemidef (Fin d)).mem_of_tendsto htend (Filter.Eventually.of_forall hseq)

/-- **Theorem B (`μ₁(T), μ₂(T)` specialization)**: If there exists `T ∈ GL_4(ℂ)` such that
`μ₁(T) = 0`, or `μ₂(T) = 0`, or `μ₁(T), μ₂(T) < ⊤` with `μ₁(T) * μ₂(T) ≤ 1`, then `Φ₂ ∘ Φ₁ ∈ EB`. -/
theorem theoremB_mu {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂) (T : GL (Fin 4) ℂ)
    (hmu : mu1 Φ₁ T hΦ₁.1 = 0 ∨ mu2 Φ₂ T hΦ₂.1 = 0 ∨
      (mu1 Φ₁ T hΦ₁.1 ≠ ⊤ ∧ mu2 Φ₂ T hΦ₂.1 ≠ ⊤ ∧ mu1 Φ₁ T hΦ₁.1 * mu2 Φ₂ T hΦ₂.1 ≤ 1)) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  have hD1 : (Delta1 Φ₁ T hΦ₁.1).PosSemidef := ppt_SF_le_F0 Φ₁ T hΦ₁
  have hD2 : (Delta2 Φ₂ T hΦ₂.1).PosSemidef := ppt_SG_le_G0 Φ₂ T hΦ₂
  have hcase_mu1_0 : mu1 Φ₁ T hΦ₁.1 = 0 → IsEntanglementBreaking (Φ₂.comp Φ₁) := by
    intro h10
    have hSE0 : LoewnerLE (SE Φ₁ T hΦ₁.1) 0 := by
      have h := loewnerLE_sInf_attained (SE Φ₁ T hΦ₁.1) (Delta1 Φ₁ T hΦ₁.1) hD1 0
        (by simpa [mu1] using h10)
      simpa using h
    have hEa0 : ∀ a : Fin 10, Ea Φ₁ T a = 0 := by
      intro a
      have hterm_psd : ∀ b : Fin 10, (Ea Φ₁ T b * psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * Ea Φ₁ T b).PosSemidef :=
        fun b => by
          have heq : Ea Φ₁ T b * psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * Ea Φ₁ T b =
              Ea Φ₁ T b * psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * (Ea Φ₁ T b)ᴴ := by
            rw [(Ea_isHermitian Φ₁ T hΦ₁.1 b).eq]
          rw [heq]
          exact (psdPinv_posSemidef _ _).mul_mul_conjTranspose_same _
      have hsum_psd : (SE Φ₁ T hΦ₁.1).PosSemidef :=
        Matrix.posSemidef_sum Finset.univ fun b _ => hterm_psd b
      have hsum0 : SE Φ₁ T hΦ₁.1 = 0 := loewnerLE_antisymm hSE0 (loewnerLE_of_posSemidef_zero hsum_psd)
      have htr0 : (Ea Φ₁ T a * psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * Ea Φ₁ T a).trace = 0 := by
        have htr := congrArg Matrix.trace hsum0
        rw [SE, Matrix.trace_sum, Matrix.trace_zero] at htr
        have hre := congrArg Complex.re htr
        rw [Complex.re_sum, Complex.zero_re] at hre
        have ha_re := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          (Complex.le_def.mp (hterm_psd b).trace_nonneg).1).mp hre a (Finset.mem_univ a)
        have ha_im := (Complex.le_def.mp (hterm_psd a).trace_nonneg).2.symm
        exact Complex.ext ha_re ha_im
      have ha0 : Ea Φ₁ T a * psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * Ea Φ₁ T a = 0 :=
        (Matrix.PosSemidef.trace_eq_zero_iff (hterm_psd a)).mp htr0
      have hSi0 : psdInvSqrt (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * Ea Φ₁ T a = 0 := by
        have hprod' : (psdInvSqrt (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * Ea Φ₁ T a)ᴴ *
            (psdInvSqrt (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * Ea Φ₁ T a) = 0 := by
          rw [Matrix.conjTranspose_mul, (psdInvSqrt_isHermitian _ _).eq,
            (Ea_isHermitian Φ₁ T hΦ₁.1 a).eq, Matrix.mul_assoc,
            ← Matrix.mul_assoc (psdInvSqrt _ _), psdInvSqrt_mul_self, ← Matrix.mul_assoc, ha0]
        exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hprod', Matrix.trace_zero])
      have hproj := (psdProj_mul_eq_self_of_ker_le (F0_posSemidef Φ₁ T hΦ₁.1)
        (Ea_isHermitian Φ₁ T hΦ₁.1 a) ((cp_left_ker_inclusions Φ₁ T hΦ₁.1).2 a)).2
      calc
        Ea Φ₁ T a = psdProj (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * Ea Φ₁ T a := hproj.symm
        _ = psdSqrt (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) *
            (psdInvSqrt (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁.1) * Ea Φ₁ T a) := by
              rw [← Matrix.mul_assoc, psdSqrt_mul_psdInvSqrt]
        _ = 0 := by rw [hSi0, Matrix.mul_zero]
    have hcomp : (4 : ℝ) • choi (Φ₂.comp Φ₁) =
        kron (F0 Φ₁ T) (G0 Φ₂ T) + ∑ k : Fin 5, kron (Fk Φ₁ T k) (Gk Φ₂ T k) := by
      have h := choi_compose_clifford_sp2 Φ₁ Φ₂ T
      have hz : ∑ a : Fin 10, kron (Ea Φ₁ T a) (Ha Φ₂ T a) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hEa0 a, kron_zero_left]
      rw [hz, add_zero] at h
      have h4 : (4 : ℝ) • choi (Φ₂.comp Φ₁) = (4 : ℂ) • choi (Φ₂.comp Φ₁) := by
        ext p q; simp [Complex.real_smul]
      rw [h4]; exact h
    have hsep4 : IsSeparable ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
      rw [hcomp]
      exact lemma2_operator_ball (F0 Φ₁ T) (G0 Φ₂ T)
        (F0_posSemidef Φ₁ T hΦ₁.1) (G0_posSemidef Φ₂ T hΦ₂.1)
        (Fk Φ₁ T) (Gk Φ₂ T) (Fk_isHermitian Φ₁ T hΦ₁.1) (Gk_isHermitian Φ₂ T hΦ₂.1)
        (cp_left_ker_inclusions Φ₁ T hΦ₁.1).1 (cp_right_ker_inclusions Φ₂ T hΦ₂.1).1
        1 1 zero_le_one zero_le_one (by norm_num)
        (by rw [one_smul]; exact ppt_SF_le_F0 Φ₁ T hΦ₁)
        (by rw [one_smul]; exact ppt_SG_le_G0 Φ₂ T hΦ₂)
    have heq : choi (Φ₂.comp Φ₁) = (1 / 4 : ℝ) • ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
      rw [smul_smul]; norm_num
    rw [IsEntanglementBreaking, heq]
    exact isSeparable_smul (by norm_num) hsep4
  have hcase_mu2_0 : mu2 Φ₂ T hΦ₂.1 = 0 → IsEntanglementBreaking (Φ₂.comp Φ₁) := by
    intro h20
    have hSH0 : LoewnerLE (SH Φ₂ T hΦ₂.1) 0 := by
      have h := loewnerLE_sInf_attained (SH Φ₂ T hΦ₂.1) (Delta2 Φ₂ T hΦ₂.1) hD2 0
        (by simpa [mu2] using h20)
      simpa using h
    have hHa0 : ∀ a : Fin 10, Ha Φ₂ T a = 0 := by
      intro a
      have hterm_psd : ∀ b : Fin 10, (Ha Φ₂ T b * psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * Ha Φ₂ T b).PosSemidef :=
        fun b => by
          have heq : Ha Φ₂ T b * psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * Ha Φ₂ T b =
              Ha Φ₂ T b * psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * (Ha Φ₂ T b)ᴴ := by
            rw [(Ha_isHermitian Φ₂ T hΦ₂.1 b).eq]
          rw [heq]
          exact (psdPinv_posSemidef _ _).mul_mul_conjTranspose_same _
      have hsum_psd : (SH Φ₂ T hΦ₂.1).PosSemidef :=
        Matrix.posSemidef_sum Finset.univ fun b _ => hterm_psd b
      have hsum0 : SH Φ₂ T hΦ₂.1 = 0 := loewnerLE_antisymm hSH0 (loewnerLE_of_posSemidef_zero hsum_psd)
      have htr0 : (Ha Φ₂ T a * psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * Ha Φ₂ T a).trace = 0 := by
        have htr := congrArg Matrix.trace hsum0
        rw [SH, Matrix.trace_sum, Matrix.trace_zero] at htr
        have hre := congrArg Complex.re htr
        rw [Complex.re_sum, Complex.zero_re] at hre
        have ha_re := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          (Complex.le_def.mp (hterm_psd b).trace_nonneg).1).mp hre a (Finset.mem_univ a)
        have ha_im := (Complex.le_def.mp (hterm_psd a).trace_nonneg).2.symm
        exact Complex.ext ha_re ha_im
      have ha0 : Ha Φ₂ T a * psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * Ha Φ₂ T a = 0 :=
        (Matrix.PosSemidef.trace_eq_zero_iff (hterm_psd a)).mp htr0
      have hSi0 : psdInvSqrt (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * Ha Φ₂ T a = 0 := by
        have hprod' : (psdInvSqrt (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * Ha Φ₂ T a)ᴴ *
            (psdInvSqrt (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * Ha Φ₂ T a) = 0 := by
          rw [Matrix.conjTranspose_mul, (psdInvSqrt_isHermitian _ _).eq,
            (Ha_isHermitian Φ₂ T hΦ₂.1 a).eq, Matrix.mul_assoc,
            ← Matrix.mul_assoc (psdInvSqrt _ _), psdInvSqrt_mul_self, ← Matrix.mul_assoc, ha0]
        exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hprod', Matrix.trace_zero])
      have hproj := (psdProj_mul_eq_self_of_ker_le (G0_posSemidef Φ₂ T hΦ₂.1)
        (Ha_isHermitian Φ₂ T hΦ₂.1 a) ((cp_right_ker_inclusions Φ₂ T hΦ₂.1).2 a)).2
      calc
        Ha Φ₂ T a = psdProj (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * Ha Φ₂ T a := hproj.symm
        _ = psdSqrt (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) *
            (psdInvSqrt (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂.1) * Ha Φ₂ T a) := by
              rw [← Matrix.mul_assoc, psdSqrt_mul_psdInvSqrt]
        _ = 0 := by rw [hSi0, Matrix.mul_zero]
    have hcomp : (4 : ℝ) • choi (Φ₂.comp Φ₁) =
        kron (F0 Φ₁ T) (G0 Φ₂ T) + ∑ k : Fin 5, kron (Fk Φ₁ T k) (Gk Φ₂ T k) := by
      have h := choi_compose_clifford_sp2 Φ₁ Φ₂ T
      have hz : ∑ a : Fin 10, kron (Ea Φ₁ T a) (Ha Φ₂ T a) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hHa0 a, kron_zero_right]
      rw [hz, add_zero] at h
      have h4 : (4 : ℝ) • choi (Φ₂.comp Φ₁) = (4 : ℂ) • choi (Φ₂.comp Φ₁) := by
        ext p q; simp [Complex.real_smul]
      rw [h4]; exact h
    have hsep4 : IsSeparable ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
      rw [hcomp]
      exact lemma2_operator_ball (F0 Φ₁ T) (G0 Φ₂ T)
        (F0_posSemidef Φ₁ T hΦ₁.1) (G0_posSemidef Φ₂ T hΦ₂.1)
        (Fk Φ₁ T) (Gk Φ₂ T) (Fk_isHermitian Φ₁ T hΦ₁.1) (Gk_isHermitian Φ₂ T hΦ₂.1)
        (cp_left_ker_inclusions Φ₁ T hΦ₁.1).1 (cp_right_ker_inclusions Φ₂ T hΦ₂.1).1
        1 1 zero_le_one zero_le_one (by norm_num)
        (by rw [one_smul]; exact ppt_SF_le_F0 Φ₁ T hΦ₁)
        (by rw [one_smul]; exact ppt_SG_le_G0 Φ₂ T hΦ₂)
    have heq : choi (Φ₂.comp Φ₁) = (1 / 4 : ℝ) • ((4 : ℝ) • choi (Φ₂.comp Φ₁)) := by
      rw [smul_smul]; norm_num
    rw [IsEntanglementBreaking, heq]
    exact isSeparable_smul (by norm_num) hsep4
  rcases hmu with h10 | h20 | ⟨h1top, h2top, hprod⟩
  · exact hcase_mu1_0 h10
  · exact hcase_mu2_0 h20
  · -- Finite positive `μ₁, μ₂` with `μ₁ * μ₂ ≤ 1`: take `c = 1`, `s = (μ₂ / μ₁)^(1/4)`.
    by_cases h10 : mu1 Φ₁ T hΦ₁.1 = 0
    · exact hcase_mu1_0 h10
    by_cases h20 : mu2 Φ₂ T hΦ₂.1 = 0
    · exact hcase_mu2_0 h20
    let r₁ : NNReal := (mu1 Φ₁ T hΦ₁.1).toNNReal
    let r₂ : NNReal := (mu2 Φ₂ T hΦ₂.1).toNNReal
    have hr1_eq : (r₁ : ENNReal) = mu1 Φ₁ T hΦ₁.1 := ENNReal.coe_toNNReal h1top
    have hr2_eq : (r₂ : ENNReal) = mu2 Φ₂ T hΦ₂.1 := ENNReal.coe_toNNReal h2top
    have hr1_pos : (0 : ℝ) < (r₁ : ℝ) := by
      have : r₁ ≠ 0 := fun h => h10 (by rw [← hr1_eq, h]; rfl)
      exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr this)
    have hr2_pos : (0 : ℝ) < (r₂ : ℝ) := by
      have : r₂ ≠ 0 := fun h => h20 (by rw [← hr2_eq, h]; rfl)
      exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr this)
    have hprod_real : (r₁ : ℝ) * (r₂ : ℝ) ≤ 1 := by
      have h1 : (r₁ * r₂ : ENNReal) ≤ 1 := by rw [hr1_eq, hr2_eq]; exact hprod
      rw [← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe] at h1
      exact_mod_cast h1
    have hSE_le : LoewnerLE (SE Φ₁ T hΦ₁.1) ((r₁ : ℝ) • Delta1 Φ₁ T hΦ₁.1) :=
      loewnerLE_sInf_attained _ _ hD1 r₁ hr1_eq.symm
    have hSH_le : LoewnerLE (SH Φ₂ T hΦ₂.1) ((r₂ : ℝ) • Delta2 Φ₂ T hΦ₂.1) :=
      loewnerLE_sInf_attained _ _ hD2 r₂ hr2_eq.symm
    let s : ℝ := Real.sqrt (Real.sqrt ((r₂ : ℝ) / (r₁ : ℝ)))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hr2_pos hr1_pos))
    have hs_sq : s ^ 2 = Real.sqrt ((r₂ : ℝ) / (r₁ : ℝ)) :=
      Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mpr (div_pos hr2_pos hr1_pos)))
    have hs2_r1 : s ^ 2 * (r₁ : ℝ) ≤ 1 := by
      rw [hs_sq, Real.sqrt_div (le_of_lt hr2_pos), div_mul_eq_mul_div]
      have h1 : Real.sqrt (r₂ : ℝ) * (r₁ : ℝ) / Real.sqrt (r₁ : ℝ) = Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) := by
        have hne : Real.sqrt (r₁ : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr1_pos)
        have hsq1 : (r₁ : ℝ) = Real.sqrt (r₁ : ℝ) * Real.sqrt (r₁ : ℝ) :=
          (Real.mul_self_sqrt (le_of_lt hr1_pos)).symm
        conv_lhs => arg 1; arg 2; rw [hsq1]
        rw [← mul_assoc, mul_div_assoc, div_self hne, mul_one, ← Real.sqrt_mul (le_of_lt hr2_pos), mul_comm]
      rw [h1]; exact Real.sqrt_le_one.mpr hprod_real
    have hs2_r2 : (s⁻¹) ^ 2 * (r₂ : ℝ) ≤ 1 := by
      rw [inv_pow, hs_sq, Real.sqrt_div (le_of_lt hr2_pos), inv_div, div_mul_eq_mul_div]
      have h1 : Real.sqrt (r₁ : ℝ) * (r₂ : ℝ) / Real.sqrt (r₂ : ℝ) = Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) := by
        have hne : Real.sqrt (r₂ : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr2_pos)
        have hsq2 : (r₂ : ℝ) = Real.sqrt (r₂ : ℝ) * Real.sqrt (r₂ : ℝ) :=
          (Real.mul_self_sqrt (le_of_lt hr2_pos)).symm
        conv_lhs => arg 1; arg 2; rw [hsq2]
        rw [← mul_assoc, mul_div_assoc, div_self hne, mul_one, ← Real.sqrt_mul (le_of_lt hr1_pos)]
      rw [h1]; exact Real.sqrt_le_one.mpr hprod_real
    refine theoremB_cs Φ₁ Φ₂ hΦ₁ hΦ₂ T 1 s zero_lt_one hs_pos ?_ ?_
    · simp only [one_pow, one_smul]
      have h1 : LoewnerLE (SF Φ₁ T hΦ₁.1 + (s ^ 2) • SE Φ₁ T hΦ₁.1)
          (SF Φ₁ T hΦ₁.1 + (s ^ 2 * (r₁ : ℝ)) • Delta1 Φ₁ T hΦ₁.1) := by
        rw [mul_smul]
        exact loewnerLE_add (loewnerLE_refl _) (loewnerLE_smul_of_nonneg (sq_nonneg s) hSE_le)
      have h2 : LoewnerLE (SF Φ₁ T hΦ₁.1 + (s ^ 2 * (r₁ : ℝ)) • Delta1 Φ₁ T hΦ₁.1) (F0 Φ₁ T) := by
        have heq : F0 Φ₁ T = SF Φ₁ T hΦ₁.1 + (1 : ℝ) • Delta1 Φ₁ T hΦ₁.1 := by
          simp [Delta1]
        rw [heq]
        refine loewnerLE_add (loewnerLE_refl _) ?_
        rw [LoewnerLE, ← sub_smul]
        exact posSemidef_real_smul (by linarith) hD1
      exact loewnerLE_trans h1 h2
    · simp only [inv_one, one_pow, one_smul]
      have h1 : LoewnerLE (SG Φ₂ T hΦ₂.1 + (s⁻¹ ^ 2) • SH Φ₂ T hΦ₂.1)
          (SG Φ₂ T hΦ₂.1 + (s⁻¹ ^ 2 * (r₂ : ℝ)) • Delta2 Φ₂ T hΦ₂.1) := by
        rw [mul_smul]
        exact loewnerLE_add (loewnerLE_refl _) (loewnerLE_smul_of_nonneg (sq_nonneg s⁻¹) hSH_le)
      have h2 : LoewnerLE (SG Φ₂ T hΦ₂.1 + (s⁻¹ ^ 2 * (r₂ : ℝ)) • Delta2 Φ₂ T hΦ₂.1) (G0 Φ₂ T) := by
        have heq : G0 Φ₂ T = SG Φ₂ T hΦ₂.1 + (1 : ℝ) • Delta2 Φ₂ T hΦ₂.1 := by
          simp [Delta2]
        rw [heq]
        refine loewnerLE_add (loewnerLE_refl _) ?_
        rw [LoewnerLE, ← sub_smul]
        exact posSemidef_real_smul (by linarith) hD2
      exact loewnerLE_trans h1 h2

/-! ### Proposition 3.2: Rank-1-output structural blind spot of Theorem B -/

/-- **Proposition 3.2(i)**: Exact pure-vector Clifford and `sp(2)` quadratic expectation identities:
for every `v : Fin 4 → ℂ`, `∑_{k=1}^5 ⟨v, γ_k v⟩² = ‖v‖⁴` and `∑_{a=1}^{10} ⟨v, L_a v⟩² = 2 ‖v‖⁴`. -/
theorem prop_blindspot_pure_norms (v : Fin 4 → ℂ) :
    (∑ k : Fin 5, (Complex.re (star v ⬝ᵥ (gamma k *ᵥ v))) ^ 2 =
      (∑ i : Fin 4, Complex.normSq (v i)) ^ 2) ∧
    (∑ a : Fin 10, (Complex.re (star v ⬝ᵥ (Lgen a *ᵥ v))) ^ 2 =
      2 * (∑ i : Fin 4, Complex.normSq (v i)) ^ 2) := by
  let P : Mat 4 := Matrix.vecMulVec v (star v)
  let N : ℝ := ∑ i : Fin 4, Complex.normSq (v i)
  have htrP : P.trace = (N : ℂ) := by
    simp only [P, N, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj]
  have htrPM : ∀ M : Mat 4, (P * M).trace = star v ⬝ᵥ (M *ᵥ v) := fun M => by
    simp only [P, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have htrP2 : (P * P).trace = (N : ℂ) * (N : ℂ) := by
    rw [htrPM]
    have hPv : P *ᵥ v = (N : ℂ) • v := by
      ext i
      simp only [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Pi.smul_apply, smul_eq_mul, N, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by
        rw [mul_assoc, Complex.star_def, mul_comm ((starRingEnd ℂ) (v j)), Complex.mul_conj, mul_comm]
    rw [hPv, dotProduct_smul, smul_eq_mul]
    have hvv : star v ⬝ᵥ v = (N : ℂ) := by
      simp only [dotProduct, Pi.star_apply, N, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hvv]
  have htrPtau : (P * tau P).trace = 0 := by
    have hskew : ∑ l : Fin 4, ∑ i : Fin 4, v l * Vsymp l i * v i = 0 := by
      apply complex_eq_zero_of_eq_neg
      rw [← Finset.sum_neg_distrib]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hv : Vsymp l i = -Vsymp i l := by
        have := congrFun (congrFun Vsymp_skew i) l
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
      rw [hv]; ring
    have hPTv : Pᵀ *ᵥ (Vsymp *ᵥ v) = 0 := by
      ext k
      simp only [P, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Pi.zero_apply]
      have hpull : ∑ l : Fin 4, v l * star (v k) * ∑ i : Fin 4, Vsymp l i * v i =
          star (v k) * ∑ l : Fin 4, ∑ i : Fin 4, v l * Vsymp l i * v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, hskew, mul_zero]
    rw [htrPM, tau, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPTv,
      Matrix.mulVec_zero, dotProduct_zero]
  have hexp := mat4_clifford_sp2_expand P
  have hre_g : ∀ k : Fin 5, (star v ⬝ᵥ (gamma k *ᵥ v)) * (star v ⬝ᵥ (gamma k *ᵥ v)) =
      ((Complex.re (star v ⬝ᵥ (gamma k *ᵥ v)) : ℝ) : ℂ) ^ 2 := fun k => by
    have h := posSemidef_re_dotProduct_eq_dotProduct (gamma_isHermitian k) v
    conv_lhs => rw [← h]
    rw [sq]
  have hre_l : ∀ a : Fin 10, (star v ⬝ᵥ (Lgen a *ᵥ v)) * (star v ⬝ᵥ (Lgen a *ᵥ v)) =
      ((Complex.re (star v ⬝ᵥ (Lgen a *ᵥ v)) : ℝ) : ℂ) ^ 2 := fun a => by
    have h := posSemidef_re_dotProduct_eq_dotProduct (Lgen_isHermitian a) v
    conv_lhs => rw [← h]
    rw [sq]
  have hsum1 : 4 * (N : ℂ) ^ 2 = (N : ℂ) ^ 2 +
      ∑ k : Fin 5, ((Complex.re (star v ⬝ᵥ (gamma k *ᵥ v)) : ℝ) : ℂ) ^ 2 +
      ∑ a : Fin 10, ((Complex.re (star v ⬝ᵥ (Lgen a *ᵥ v)) : ℝ) : ℂ) ^ 2 := by
    have h := congrArg (fun M => (P * M).trace) hexp
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_one, Matrix.mul_sum, Matrix.trace_sum, htrP, htrP2, htrPM, hre_g, hre_l] at h
    simpa only [sq] using h
  have htau_exp : (4 : ℂ) • tau P = P.trace • (1 : Mat 4) +
      ∑ k : Fin 5, (P * gamma k).trace • gamma k -
      ∑ a : Fin 10, (P * Lgen a).trace • Lgen a := by
    have h := congrArg tau hexp
    have htau_add : ∀ X Y : Mat 4, tau (X + Y) = tau X + tau Y := fun X Y => by
      simp [tau, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
    have htau_smul : ∀ (c : ℂ) (X : Mat 4), tau (c • X) = c • tau X := fun c X => by
      simp [tau, Matrix.transpose_smul]
    have htau_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Mat 4),
        tau (∑ i ∈ s, f i) = ∑ i ∈ s, tau (f i) := fun s f => by
      simp [tau, Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
    rw [htau_smul, htau_add, htau_add, htau_smul, tau_one, htau_sum, htau_sum] at h
    have hg : ∑ k : Fin 5, tau ((P * gamma k).trace • gamma k) =
        ∑ k : Fin 5, (P * gamma k).trace • gamma k :=
      Finset.sum_congr rfl fun k _ => by rw [htau_smul, tau_gamma]
    have hl : ∑ a : Fin 10, tau ((P * Lgen a).trace • Lgen a) =
        -(∑ a : Fin 10, (P * Lgen a).trace • Lgen a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [htau_smul, tau_Lgen, smul_neg]
    rw [hg, hl, ← sub_eq_add_neg] at h
    exact h
  have hsum2 : (0 : ℂ) = (N : ℂ) ^ 2 +
      ∑ k : Fin 5, ((Complex.re (star v ⬝ᵥ (gamma k *ᵥ v)) : ℝ) : ℂ) ^ 2 -
      ∑ a : Fin 10, ((Complex.re (star v ⬝ᵥ (Lgen a *ᵥ v)) : ℝ) : ℂ) ^ 2 := by
    have h := congrArg (fun M => (P * M).trace) htau_exp
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_add, Matrix.trace_add, Matrix.mul_one, Matrix.mul_sum, Matrix.trace_sum,
      htrP, htrPtau, mul_zero, htrPM, hre_g, hre_l] at h
    simpa only [sq] using h
  have hre1 : 4 * N ^ 2 = N ^ 2 +
      ∑ k : Fin 5, (Complex.re (star v ⬝ᵥ (gamma k *ᵥ v))) ^ 2 +
      ∑ a : Fin 10, (Complex.re (star v ⬝ᵥ (Lgen a *ᵥ v))) ^ 2 := by
    have h := congrArg Complex.re hsum1
    have h4N : Complex.re (4 * (N : ℂ) ^ 2) = 4 * N ^ 2 := by
      rw [← Complex.ofReal_pow, show (4 : ℂ) = ((4 : ℝ) : ℂ) from by norm_num,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h4N] at h
    simp only [Complex.add_re, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h
  have hre2 : 0 = N ^ 2 +
      ∑ k : Fin 5, (Complex.re (star v ⬝ᵥ (gamma k *ᵥ v))) ^ 2 -
      ∑ a : Fin 10, (Complex.re (star v ⬝ᵥ (Lgen a *ᵥ v))) ^ 2 := by
    have h := congrArg Complex.re hsum2
    simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.zero_re,
      ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h
  exact ⟨by linarith, by linarith⟩

/-- **Proposition 3.2(ii)**: Any PPT map `Φ₁ : M_{d₁} → M_4` mapping a rank-1 input `|x⟩⟨x|` to a
nonzero rank-1 output `|v⟩⟨v|` obeys `⟨u, Δ₁(T) u⟩ = 0`, `⟨u, S_E(T) u⟩ ≥ 2 ‖T⁻¹ v‖² > 0`,
`μ₁(T) = ⊤`, and `c² + 2 s² ≤ 1` for every `(c, s)` satisfying Theorem B's left inequality. -/
theorem prop_blindspot_rank1_output {d₁ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (hΦ₁ : IsPPT Φ₁)
    (x : Fin d₁ → ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (hrank1 : Φ₁ (Matrix.vecMulVec x (star x)) = Matrix.vecMulVec v (star v))
    (T : GL (Fin 4) ℂ) :
    let u : Fin d₁ → ℂ := star x
    let w : Fin 4 → ℂ := (T⁻¹ : Mat 4) *ᵥ v
    w ≠ 0 ∧
      Complex.re (star u ⬝ᵥ (Delta1 Φ₁ T hΦ₁.1 *ᵥ u)) = 0 ∧
      2 * (∑ i : Fin 4, Complex.normSq (w i)) ≤ Complex.re (star u ⬝ᵥ (SE Φ₁ T hΦ₁.1 *ᵥ u)) ∧
      0 < 2 * (∑ i : Fin 4, Complex.normSq (w i)) ∧
      mu1 Φ₁ T hΦ₁.1 = ⊤ ∧
      (∀ c s : ℝ, LoewnerLE ((c ^ 2) • SF Φ₁ T hΦ₁.1 + (s ^ 2) • SE Φ₁ T hΦ₁.1) (F0 Φ₁ T) →
        c ^ 2 + 2 * s ^ 2 ≤ 1) := by
  intro u w
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv
    calc
      v = ((T : Mat 4) * (T⁻¹ : Mat 4)) *ᵥ v := by simp
      _ = (T : Mat 4) *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hw_pos : 0 < ∑ i : Fin 4, Complex.normSq (w i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    have hpos : 0 < Complex.normSq (w i₀) := Complex.normSq_pos.mpr hi₀
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀))
  have htilde_rank1 : tildePhi1 Φ₁ T (Matrix.vecMulVec x (star x)) = Matrix.vecMulVec w (star w) := by
    change (T⁻¹ : Mat 4) * Φ₁ (Matrix.vecMulVec x (star x)) * ((T⁻¹ : Mat 4))ᴴ = Matrix.vecMulVec w (star w)
    rw [hrank1]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      w, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => by ring
  -- Helper: `⟨u, Tr_B(C_{Φ̃₁} (1 ⊗ B)) u⟩ = ⟨w, B w⟩` for every `B : Mat 4`.
  have hexp_B : ∀ B : Mat 4,
      star u ⬝ᵥ (partialTraceB (choi (tildePhi1 Φ₁ T) * kron 1 B) *ᵥ u) =
        star w ⬝ᵥ (B *ᵥ w) := by
    intro B
    have h1 : star u ⬝ᵥ (partialTraceB (choi (tildePhi1 Φ₁ T) * kron 1 B) *ᵥ u) =
        (tildePhi1 Φ₁ T (Matrix.vecMulVec x (star x)) * B).trace := by
      have hvec : Matrix.vecMulVec x (star x) =
          ∑ i : Fin d₁, ∑ j : Fin d₁, (star (u i) * u j) • Matrix.single i j (1 : ℂ) := by
        conv_lhs => rw [mat_eq_sum_single (Matrix.vecMulVec x (star x))]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [u, Matrix.vecMulVec_apply]
      rw [hvec, map_sum]
      simp_rw [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialTraceB_choi_mul_kron_entry]
      ring
    rw [h1, htilde_rank1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => by ring
  have hF0_u : Complex.re (star u ⬝ᵥ (F0 Φ₁ T *ᵥ u)) = ∑ i : Fin 4, Complex.normSq (w i) := by
    have h1 := hexp_B 1
    rw [kron_one_one, Matrix.mul_one] at h1
    change star u ⬝ᵥ (F0 Φ₁ T *ᵥ u) = star w ⬝ᵥ (1 *ᵥ w) at h1
    rw [h1, Matrix.one_mulVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  -- Cauchy-Schwarz lower bound for `⟨u, A F₀⁺ A u⟩ ≥ (Re ⟨u, A u⟩)² / ⟨u, F₀ u⟩`!
  set F : Mat d₁ := F0 Φ₁ T
  have hF : F.PosSemidef := F0_posSemidef Φ₁ T hΦ₁.1
  set S : Mat d₁ := psdSqrt F hF
  set Si : Mat d₁ := psdInvSqrt F hF
  set Pinv : Mat d₁ := psdPinv F hF
  have hcs_term : ∀ A : Mat d₁, A.IsHermitian → (∀ v', F *ᵥ v' = 0 → A *ᵥ v' = 0) →
      (Complex.re (star u ⬝ᵥ (A *ᵥ u))) ^ 2 ≤
        (∑ i : Fin 4, Complex.normSq (w i)) *
          Complex.re (star u ⬝ᵥ ((A * Pinv * A) *ᵥ u)) := by
    intro A hA hker
    let z : Fin d₁ → ℂ := S *ᵥ u
    let y : Fin d₁ → ℂ := (Si * A) *ᵥ u
    have hzy : star z ⬝ᵥ y = star u ⬝ᵥ (A *ᵥ u) := by
      have hproj := (psdProj_mul_eq_self_of_ker_le hF hA hker).2
      calc
        star z ⬝ᵥ y = (star u ᵥ* Sᴴ) ⬝ᵥ y := by rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ ((S * (Si * A)) *ᵥ u) := by
          rw [(psdSqrt_isHermitian F hF).eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ (A *ᵥ u) := by
          rw [← Matrix.mul_assoc, psdSqrt_mul_psdInvSqrt, hproj]
    have hzz : Complex.re (star z ⬝ᵥ z) = ∑ i : Fin 4, Complex.normSq (w i) := by
      have h1 : star z ⬝ᵥ z = star u ⬝ᵥ (F *ᵥ u) := by
        calc
          star z ⬝ᵥ z = (star u ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ u) := by rw [Matrix.star_mulVec]
          _ = star u ⬝ᵥ ((S * S) *ᵥ u) := by
            rw [(psdSqrt_isHermitian F hF).eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = star u ⬝ᵥ (F *ᵥ u) := by rw [psdSqrt_mul_self]
      rw [h1, hF0_u]
    have hyy : Complex.re (star y ⬝ᵥ y) =
        Complex.re (star u ⬝ᵥ ((A * Pinv * A) *ᵥ u)) := by
      refine congrArg Complex.re ?_
      calc
        star y ⬝ᵥ y = (star u ᵥ* (Si * A)ᴴ) ⬝ᵥ ((Si * A) *ᵥ u) := by
          rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ (((Si * A)ᴴ * (Si * A)) *ᵥ u) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ ((A * Pinv * A) *ᵥ u) := by
          rw [Matrix.conjTranspose_mul, (psdInvSqrt_isHermitian F hF).eq, hA.eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc Si, psdInvSqrt_mul_self, ← Matrix.mul_assoc]
    -- Apply `frobenius_sum_cauchy_schwarz` on `1`-column matrices `z` and `y`!
    let Z : Matrix (Fin d₁) (Fin 1) ℂ := fun i _ => z i
    let Y : Matrix (Fin d₁) (Fin 1) ℂ := fun i _ => y i
    have hcs := frobenius_sum_cauchy_schwarz (ι := Unit) (fun _ => Z) (fun _ => Y)
    simp only [Fintype.sum_unique] at hcs
    have hZY : (Zᴴ * Y).trace = star z ⬝ᵥ y := by
      rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      simp [Z, Y, dotProduct]
    have hZZ : (Zᴴ * Z).trace = star z ⬝ᵥ z := by
      rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      simp [Z, dotProduct]
    have hYY : (Yᴴ * Y).trace = star y ⬝ᵥ y := by
      rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      simp [Y, dotProduct]
    rw [hZY, hZZ, hYY, hzy, hzz, hyy] at hcs
    exact hcs
  -- Apply to `S_F` and `S_E`!
  have hSF_ge : ∑ i : Fin 4, Complex.normSq (w i) ≤ Complex.re (star u ⬝ᵥ (SF Φ₁ T hΦ₁.1 *ᵥ u)) := by
    have hsum : ∑ k : Fin 5, (Complex.re (star w ⬝ᵥ (gamma k *ᵥ w))) ^ 2 ≤
        (∑ i : Fin 4, Complex.normSq (w i)) * Complex.re (star u ⬝ᵥ (SF Φ₁ T hΦ₁.1 *ᵥ u)) := by
      rw [SF, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← hexp_B (gamma k)]
      exact hcs_term (Fk Φ₁ T k) (Fk_isHermitian Φ₁ T hΦ₁.1 k) ((cp_left_ker_inclusions Φ₁ T hΦ₁.1).1 k)
    rw [(prop_blindspot_pure_norms w).1, sq] at hsum
    exact le_of_mul_le_mul_left hsum hw_pos
  have hDelta1_u : Complex.re (star u ⬝ᵥ (Delta1 Φ₁ T hΦ₁.1 *ᵥ u)) = 0 := by
    have hnn := (ppt_SF_le_F0 Φ₁ T hΦ₁).re_dotProduct_nonneg u
    simp only [RCLike.re_to_complex] at hnn
    change 0 ≤ Complex.re (star u ⬝ᵥ (Delta1 Φ₁ T hΦ₁.1 *ᵥ u)) at hnn
    have heq : Complex.re (star u ⬝ᵥ (Delta1 Φ₁ T hΦ₁.1 *ᵥ u)) =
        ∑ i : Fin 4, Complex.normSq (w i) - Complex.re (star u ⬝ᵥ (SF Φ₁ T hΦ₁.1 *ᵥ u)) := by
      rw [Delta1, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hF0_u]
    linarith
  have hSE_ge : 2 * (∑ i : Fin 4, Complex.normSq (w i)) ≤ Complex.re (star u ⬝ᵥ (SE Φ₁ T hΦ₁.1 *ᵥ u)) := by
    have hsum : ∑ a : Fin 10, (Complex.re (star w ⬝ᵥ (Lgen a *ᵥ w))) ^ 2 ≤
        (∑ i : Fin 4, Complex.normSq (w i)) * Complex.re (star u ⬝ᵥ (SE Φ₁ T hΦ₁.1 *ᵥ u)) := by
      rw [SE, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← hexp_B (Lgen a)]
      exact hcs_term (Ea Φ₁ T a) (Ea_isHermitian Φ₁ T hΦ₁.1 a) ((cp_left_ker_inclusions Φ₁ T hΦ₁.1).2 a)
    rw [(prop_blindspot_pure_norms w).2, sq] at hsum
    have hmul : (∑ i : Fin 4, Complex.normSq (w i)) * (2 * ∑ i : Fin 4, Complex.normSq (w i)) ≤
        (∑ i : Fin 4, Complex.normSq (w i)) * Complex.re (star u ⬝ᵥ (SE Φ₁ T hΦ₁.1 *ᵥ u)) := by
      linarith
    exact le_of_mul_le_mul_left hmul hw_pos
  have hmu1_top : mu1 Φ₁ T hΦ₁.1 = ⊤ := by
    unfold mu1
    have hempty : {μ : ENNReal | ∃ r : NNReal, μ = (r : ENNReal) ∧
        LoewnerLE (SE Φ₁ T hΦ₁.1) ((r : ℝ) • Delta1 Φ₁ T hΦ₁.1)} = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨r, _, hle⟩
      have hnn := hle.re_dotProduct_nonneg u
      simp only [RCLike.re_to_complex] at hnn
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        Complex.sub_re, Complex.smul_re, hDelta1_u, smul_eq_mul, mul_zero] at hnn
      linarith
    rw [hempty, sInf_empty]
  have hcs_bound : ∀ c s : ℝ,
      LoewnerLE ((c ^ 2) • SF Φ₁ T hΦ₁.1 + (s ^ 2) • SE Φ₁ T hΦ₁.1) (F0 Φ₁ T) →
      c ^ 2 + 2 * s ^ 2 ≤ 1 := by
    intro c s hle
    have hnn := hle.re_dotProduct_nonneg u
    simp only [RCLike.re_to_complex] at hnn
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      Complex.sub_re, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
      hF0_u] at hnn
    have hSF_eq : Complex.re (star u ⬝ᵥ (SF Φ₁ T hΦ₁.1 *ᵥ u)) = ∑ i : Fin 4, Complex.normSq (w i) := by
      rw [Delta1, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hF0_u] at hDelta1_u
      linarith
    rw [hSF_eq] at hnn
    have h1 : (c ^ 2 + 2 * s ^ 2) * (∑ i : Fin 4, Complex.normSq (w i)) ≤
        1 * (∑ i : Fin 4, Complex.normSq (w i)) := by
      nlinarith [sq_nonneg s]
    exact le_of_mul_le_mul_right h1 hw_pos
  exact ⟨hw_ne, hDelta1_u, hSE_ge, by linarith, hmu1_top, hcs_bound⟩

/-- Classical dephasing channel `Φ_deph(X) = ∑_{i=0}^3 ⟨i, X i⟩ |i⟩⟨i|` on `M_4(ℂ)`. -/
def dephasingMap : Mat 4 →ₗ[ℂ] Mat 4 where
  toFun X := Matrix.diagonal (Matrix.diag X)
  map_add' X Y := by ext i j; by_cases hij : i = j <;> simp [hij]
  map_smul' c X := by ext i j; by_cases hij : i = j <;> simp [hij]

lemma dephasingMap_choi :
    choi dephasingMap = ∑ k : Fin 4, kron (Matrix.single k k (1 : ℂ)) (Matrix.single k k (1 : ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choi, dephasingMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply,
    Matrix.diag_apply, Matrix.sum_apply, kron, kronRect, Matrix.kroneckerMap_apply,
    Matrix.single, Matrix.of_apply]
  by_cases hi : i = j
  · subst hi
    rw [Finset.sum_eq_single i]
    · by_cases ha : a = b
      · subst ha; by_cases hia : i = a <;> simp [hia]
      · have hne : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ => ha (h1.symm.trans h2)
        simp [ha, hne]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have h0 : ∑ k : Fin 4, (if k = i ∧ k = j then (1 : ℂ) else 0) *
        (if k = a ∧ k = b then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : ¬ (k = i ∧ k = j) := fun ⟨h1, h2⟩ => hi (h1.symm.trans h2)
        simp [this]
    rw [h0]
    by_cases ha : a = b
    · subst ha
      have hne : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ => hi (h1.trans h2.symm)
      simp [hne]
    · simp [ha]

lemma dephasingMap_isSeparable : IsEntanglementBreaking dephasingMap := by
  rw [IsEntanglementBreaking, dephasingMap_choi]
  refine ⟨4, fun k => Matrix.single k k (1 : ℂ), fun k => Matrix.single k k (1 : ℂ), ?_, ?_, rfl⟩
  all_goals
    intro k
    dsimp only
    have heq : Matrix.single k k (1 : ℂ) = Matrix.vecMulVec (Pi.single k (1 : ℂ)) (star (Pi.single k (1 : ℂ))) := by
      ext i j; by_cases hi : i = k <;> by_cases hj : j = k <;>
        simp [Matrix.single, Matrix.vecMulVec_apply, hi, hj, Ne.symm]
    rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star _

lemma dephasingMap_isPPT : IsPPT dephasingMap :=
  ⟨isSeparable_posSemidef dephasingMap_isSeparable,
   isSeparable_posSemidef (isSeparable_partialTransposeB dephasingMap_isSeparable)⟩

/-- **Proposition 3.2(iii)**: Classical dephasing obeys `Δ₁(T) = 0` and `S_E(T) = 2 F₀(T)`
identically for every gauge `T ∈ GL_4(ℂ)`, and no `(T, c, s)` satisfies Theorem B for
`Φ_deph ∘ Φ_deph`. -/
theorem prop_blindspot_dephasing (T : GL (Fin 4) ℂ) :
    Delta1 dephasingMap T dephasingMap_isPPT.1 = 0 ∧
    SE dephasingMap T dephasingMap_isPPT.1 = (2 : ℝ) • F0 dephasingMap T ∧
    (∀ c s : ℝ, 0 < c → 0 < s →
      ¬ (LoewnerLE ((c ^ 2) • SF dephasingMap T dephasingMap_isPPT.1 +
          (s ^ 2) • SE dephasingMap T dephasingMap_isPPT.1) (F0 dephasingMap T) ∧
         LoewnerLE ((c⁻¹ ^ 2) • SG dephasingMap T dephasingMap_isPPT.1 +
          (s⁻¹ ^ 2) • SH dephasingMap T dephasingMap_isPPT.1) (G0 dephasingMap T))) := by
  let w : Fin 4 → Fin 4 → ℂ := fun j => (T⁻¹ : Mat 4) *ᵥ Pi.single j 1
  have hw_ne : ∀ j, w j ≠ 0 := fun j h0 => by
    have : (Pi.single j (1 : ℂ) : Fin 4 → ℂ) = 0 := by
      have hTT : (T : Mat 4) * (T⁻¹ : Mat 4) = 1 := by simp
      calc
        Pi.single j (1 : ℂ) = ((T : Mat 4) * (T⁻¹ : Mat 4)) *ᵥ Pi.single j 1 := by rw [hTT, Matrix.one_mulVec]
        _ = (T : Mat 4) *ᵥ w j := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have := congrFun this j; simp at this
  have hw_pos : ∀ j, 0 < ∑ a : Fin 4, Complex.normSq (w j a) := fun j => by
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (hw_ne j)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr ha₀)
      (Finset.single_le_sum (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ a₀))
  -- Compute diagonal entries of `F0, Fk, Ea`.
  have hchoi_tilde : choi (tildePhi1 dephasingMap T) =
      ∑ j : Fin 4, kron (Matrix.single j j (1 : ℂ)) (Matrix.vecMulVec (w j) (star (w j))) := by
    rw [tildePhi1, choi_adMap_comp, dephasingMap_choi]
    simp only [Matrix.mul_sum, Matrix.sum_mul, kron, kronRect_conjTranspose, kronRect_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, w, Matrix.mulVec_single_one]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hcj; simp [Ne.symm hcj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro d _ hdj
      have h0 : ∑ c : Fin 4, (T⁻¹ : Mat 4) a c * (if j = c ∧ j = d then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [Ne.symm hdj]
      rw [h0, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdiag_B : ∀ B : Mat 4,
      partialTraceB (choi (tildePhi1 dephasingMap T) * kron 1 B) =
        Matrix.diagonal (fun j : Fin 4 => star (w j) ⬝ᵥ (B *ᵥ w j)) := by
    intro B
    rw [hchoi_tilde, Matrix.sum_mul, partialTraceB_sum]
    ext i l
    simp only [Matrix.sum_apply, kron_mul, Matrix.mul_one, partialTraceB_kron, Matrix.smul_apply,
      smul_eq_mul, Matrix.single, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hil : i = l
    · subst hil
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp only [and_self, ↓reduceIte, mul_one]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hil]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ (j = i ∧ j = l) := fun ⟨h1, h2⟩ => hil (h1.symm.trans h2)
      simp [this]
  have hF0_diag : F0 dephasingMap T =
      Matrix.diagonal (fun j : Fin 4 => ((∑ a : Fin 4, Complex.normSq (w j a) : ℝ) : ℂ)) := by
    have h1 := hdiag_B 1
    rw [kron_one_one, Matrix.mul_one] at h1
    change F0 dephasingMap T = _ at h1
    rw [h1]
    congr 1; ext j
    rw [Matrix.one_mulVec, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  have hF0_posDef : (F0 dephasingMap T).PosDef := by
    rw [hF0_diag, Matrix.posDef_diagonal_iff]
    intro j; exact complex_ofReal_pos (hw_pos j)
  have hF0_pinv : psdPinv (F0 dephasingMap T) (F0_posSemidef dephasingMap T dephasingMap_isPPT.1) =
      Matrix.diagonal (fun j : Fin 4 => (((∑ a : Fin 4, Complex.normSq (w j a))⁻¹ : ℝ) : ℂ)) := by
    rw [psdPinv_eq_inv_of_posDef (F0 dephasingMap T) hF0_posDef]
    apply Matrix.inv_eq_right_inv
    rw [hF0_diag, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (hw_pos i)), Complex.ofReal_one]
    · simp [hij]
  have hSF_eq : SF dephasingMap T dephasingMap_isPPT.1 = F0 dephasingMap T := by
    rw [SF, hF0_pinv, hF0_diag]
    have hFk_diag : ∀ k : Fin 5, Fk dephasingMap T k =
        Matrix.diagonal (fun j : Fin 4 => ((Complex.re (star (w j) ⬝ᵥ (gamma k *ᵥ w j)) : ℝ) : ℂ)) := fun k => by
      rw [Fk, hdiag_B (gamma k)]
      congr 1; ext j
      exact (posSemidef_re_dotProduct_eq_dotProduct (gamma_isHermitian k) (w j)).symm
    simp_rw [hFk_diag, Matrix.diagonal_mul_diagonal]
    ext i l
    by_cases hil : i = l
    · subst hil
      simp only [Matrix.sum_apply, Matrix.diagonal_apply, ↓reduceIte]
      have hterm : ∑ k : Fin 5,
          ((Complex.re (star (w i) ⬝ᵥ (gamma k *ᵥ w i)) : ℝ) : ℂ) *
            (((∑ a : Fin 4, Complex.normSq (w i a))⁻¹ : ℝ) : ℂ) *
            ((Complex.re (star (w i) ⬝ᵥ (gamma k *ᵥ w i)) : ℝ) : ℂ) =
          (((∑ k : Fin 5, (Complex.re (star (w i) ⬝ᵥ (gamma k *ᵥ w i))) ^ 2) *
            (∑ a : Fin 4, Complex.normSq (w i a))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by
          rw [sq, Complex.ofReal_mul]; ring
      rw [hterm, (prop_blindspot_pure_norms (w i)).1, sq, mul_assoc,
        mul_inv_cancel₀ (ne_of_gt (hw_pos i)), mul_one]
    · simp [Matrix.sum_apply, hil]
  have hDelta1_eq : Delta1 dephasingMap T dephasingMap_isPPT.1 = 0 := by
    rw [Delta1, hSF_eq, sub_self]
  have hSE_eq : SE dephasingMap T dephasingMap_isPPT.1 = (2 : ℝ) • F0 dephasingMap T := by
    rw [SE, hF0_pinv, hF0_diag]
    have hEa_diag : ∀ a : Fin 10, Ea dephasingMap T a =
        Matrix.diagonal (fun j : Fin 4 => ((Complex.re (star (w j) ⬝ᵥ (Lgen a *ᵥ w j)) : ℝ) : ℂ)) := fun a => by
      rw [Ea, hdiag_B (Lgen a)]
      congr 1; ext j
      exact (posSemidef_re_dotProduct_eq_dotProduct (Lgen_isHermitian a) (w j)).symm
    simp_rw [hEa_diag, Matrix.diagonal_mul_diagonal]
    ext i l
    by_cases hil : i = l
    · subst hil
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
        Complex.real_smul]
      have hterm : ∑ a : Fin 10,
          ((Complex.re (star (w i) ⬝ᵥ (Lgen a *ᵥ w i)) : ℝ) : ℂ) *
            (((∑ b : Fin 4, Complex.normSq (w i b))⁻¹ : ℝ) : ℂ) *
            ((Complex.re (star (w i) ⬝ᵥ (Lgen a *ᵥ w i)) : ℝ) : ℂ) =
          (((∑ a : Fin 10, (Complex.re (star (w i) ⬝ᵥ (Lgen a *ᵥ w i))) ^ 2) *
            (∑ b : Fin 4, Complex.normSq (w i b))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by
          rw [sq, Complex.ofReal_mul]; ring
      rw [hterm, (prop_blindspot_pure_norms (w i)).2, sq]
      have hne : ∑ b : Fin 4, Complex.normSq (w i b) ≠ 0 := ne_of_gt (hw_pos i)
      have hreal : 2 * ((∑ b : Fin 4, Complex.normSq (w i b)) * (∑ b : Fin 4, Complex.normSq (w i b))) *
          (∑ b : Fin 4, Complex.normSq (w i b))⁻¹ = 2 * ∑ b : Fin 4, Complex.normSq (w i b) := by
        rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [hreal, Complex.ofReal_mul]
    · simp [Matrix.sum_apply, hil]
  -- Similarly compute `SG = G0` and `SH = 2 • G0` using `v j := (Tᴴ) *ᵥ e_j` (`(T B Tᴴ)_{jj} = ⟨v_j, B v_j⟩`).
  let v : Fin 4 → Fin 4 → ℂ := fun j => (T : Mat 4)ᴴ *ᵥ Pi.single j 1
  have hv_ne : ∀ j, v j ≠ 0 := fun j h0 => by
    have : (Pi.single j (1 : ℂ) : Fin 4 → ℂ) = 0 := by
      have hTT : ((T⁻¹ : Mat 4))ᴴ * (T : Mat 4)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul]; simp
      calc
        Pi.single j (1 : ℂ) = (((T⁻¹ : Mat 4))ᴴ * (T : Mat 4)ᴴ) *ᵥ Pi.single j 1 := by rw [hTT, Matrix.one_mulVec]
        _ = ((T⁻¹ : Mat 4))ᴴ *ᵥ v j := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have := congrFun this j; simp at this
  have hv_pos : ∀ j, 0 < ∑ a : Fin 4, Complex.normSq (v j a) := fun j => by
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (hv_ne j)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr ha₀)
      (Finset.single_le_sum (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ a₀))
  have hdiag_right : ∀ B : Mat 4,
      tildePhi2 dephasingMap T B = Matrix.diagonal (fun j : Fin 4 => star (v j) ⬝ᵥ (B *ᵥ v j)) := by
    intro B
    ext i l
    by_cases hil : i = l
    · subst hil
      simp only [tildePhi2, LinearMap.comp_apply, adMap, dephasingMap, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.diagonal_apply, Matrix.diag_apply, ↓reduceIte]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, v, Matrix.mulVec_single_one, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => by
        simp; ring
    · simp [tildePhi2, adMap, dephasingMap, hil]
  have hG0_diag : G0 dephasingMap T =
      Matrix.diagonal (fun j : Fin 4 => ((∑ a : Fin 4, Complex.normSq (v j a) : ℝ) : ℂ)) := by
    rw [G0_eq_apply_one, hdiag_right 1]
    congr 1; ext j
    rw [Matrix.one_mulVec, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  have hG0_posDef : (G0 dephasingMap T).PosDef := by
    rw [hG0_diag, Matrix.posDef_diagonal_iff]
    intro j; exact complex_ofReal_pos (hv_pos j)
  have hG0_pinv : psdPinv (G0 dephasingMap T) (G0_posSemidef dephasingMap T dephasingMap_isPPT.1) =
      Matrix.diagonal (fun j : Fin 4 => (((∑ a : Fin 4, Complex.normSq (v j a))⁻¹ : ℝ) : ℂ)) := by
    rw [psdPinv_eq_inv_of_posDef (G0 dephasingMap T) hG0_posDef]
    apply Matrix.inv_eq_right_inv
    rw [hG0_diag, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (hv_pos i)), Complex.ofReal_one]
    · simp [hij]
  have hSG_eq : SG dephasingMap T dephasingMap_isPPT.1 = G0 dephasingMap T := by
    rw [SG, hG0_pinv, hG0_diag]
    have hGk_diag : ∀ k : Fin 5, Gk dephasingMap T k =
        Matrix.diagonal (fun j : Fin 4 => ((Complex.re (star (v j) ⬝ᵥ (gamma k *ᵥ v j)) : ℝ) : ℂ)) := fun k => by
      rw [Gk, hdiag_right (gamma k)]
      congr 1; ext j
      exact (posSemidef_re_dotProduct_eq_dotProduct (gamma_isHermitian k) (v j)).symm
    simp_rw [hGk_diag, Matrix.diagonal_mul_diagonal]
    ext i l
    by_cases hil : i = l
    · subst hil
      simp only [Matrix.sum_apply, Matrix.diagonal_apply, ↓reduceIte]
      have hterm : ∑ k : Fin 5,
          ((Complex.re (star (v i) ⬝ᵥ (gamma k *ᵥ v i)) : ℝ) : ℂ) *
            (((∑ a : Fin 4, Complex.normSq (v i a))⁻¹ : ℝ) : ℂ) *
            ((Complex.re (star (v i) ⬝ᵥ (gamma k *ᵥ v i)) : ℝ) : ℂ) =
          (((∑ k : Fin 5, (Complex.re (star (v i) ⬝ᵥ (gamma k *ᵥ v i))) ^ 2) *
            (∑ a : Fin 4, Complex.normSq (v i a))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [sq, Complex.ofReal_mul]; ring
      rw [hterm, (prop_blindspot_pure_norms (v i)).1, sq, mul_assoc,
        mul_inv_cancel₀ (ne_of_gt (hv_pos i)), mul_one]
    · simp [Matrix.sum_apply, hil]
  have hSH_eq : SH dephasingMap T dephasingMap_isPPT.1 = (2 : ℝ) • G0 dephasingMap T := by
    rw [SH, hG0_pinv, hG0_diag]
    have hHa_diag : ∀ a : Fin 10, Ha dephasingMap T a =
        Matrix.diagonal (fun j : Fin 4 => ((Complex.re (star (v j) ⬝ᵥ (Lgen a *ᵥ v j)) : ℝ) : ℂ)) := fun a => by
      rw [Ha, hdiag_right (Lgen a)]
      congr 1; ext j
      exact (posSemidef_re_dotProduct_eq_dotProduct (Lgen_isHermitian a) (v j)).symm
    simp_rw [hHa_diag, Matrix.diagonal_mul_diagonal]
    ext i l
    by_cases hil : i = l
    · subst hil
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
        Complex.real_smul]
      have hterm : ∑ a : Fin 10,
          ((Complex.re (star (v i) ⬝ᵥ (Lgen a *ᵥ v i)) : ℝ) : ℂ) *
            (((∑ b : Fin 4, Complex.normSq (v i b))⁻¹ : ℝ) : ℂ) *
            ((Complex.re (star (v i) ⬝ᵥ (Lgen a *ᵥ v i)) : ℝ) : ℂ) =
          (((∑ a : Fin 10, (Complex.re (star (v i) ⬝ᵥ (Lgen a *ᵥ v i))) ^ 2) *
            (∑ b : Fin 4, Complex.normSq (v i b))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by rw [sq, Complex.ofReal_mul]; ring
      rw [hterm, (prop_blindspot_pure_norms (v i)).2, sq]
      have hne : ∑ b : Fin 4, Complex.normSq (v i b) ≠ 0 := ne_of_gt (hv_pos i)
      have hreal : 2 * ((∑ b : Fin 4, Complex.normSq (v i b)) * (∑ b : Fin 4, Complex.normSq (v i b))) *
          (∑ b : Fin 4, Complex.normSq (v i b))⁻¹ = 2 * ∑ b : Fin 4, Complex.normSq (v i b) := by
        rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [hreal, Complex.ofReal_mul]
    · simp [Matrix.sum_apply, hil]
  refine ⟨hDelta1_eq, hSE_eq, ?_⟩
  rintro c s hc hs ⟨h1, h2⟩
  rw [hSF_eq, hSE_eq, smul_smul, ← add_smul] at h1
  rw [hSG_eq, hSH_eq, smul_smul, ← add_smul] at h2
  have h1_eval := h1.re_dotProduct_nonneg (Pi.single 0 1)
  have h2_eval := h2.re_dotProduct_nonneg (Pi.single 0 1)
  simp only [RCLike.re_to_complex] at h1_eval h2_eval
  have hF0_0 : Complex.re (star (Pi.single 0 1) ⬝ᵥ (F0 dephasingMap T *ᵥ Pi.single 0 1)) =
      ∑ a : Fin 4, Complex.normSq (w 0 a) := by
    rw [hF0_diag]; simp [dotProduct_single]
  have hG0_0 : Complex.re (star (Pi.single 0 1) ⬝ᵥ (G0 dephasingMap T *ᵥ Pi.single 0 1)) =
      ∑ a : Fin 4, Complex.normSq (v 0 a) := by
    rw [hG0_diag]; simp [dotProduct_single]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, hF0_0] at h1_eval
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, hG0_0] at h2_eval
  have hc1 : c ^ 2 + s ^ 2 * 2 ≤ 1 := by nlinarith [hw_pos 0]
  have hc2 : c⁻¹ ^ 2 + s⁻¹ ^ 2 * 2 ≤ 1 := by nlinarith [hv_pos 0]
  have hprod_cs : (c ^ 2) * (c⁻¹ ^ 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hc), one_pow]
  have hc_lt1 : c ^ 2 < 1 := by nlinarith [sq_pos_of_pos hs]
  have hcinv_gt1 : 1 < c⁻¹ ^ 2 := by nlinarith [sq_pos_of_pos hc, hprod_cs]
  nlinarith [sq_pos_of_pos (inv_pos.mpr hs)]

/-! ### Theorem C: Low-birank and asymmetric local-rank-3 composition on `M_4(ℂ)` -/

/-- Literature hypothesis 1 (HLVC 2000; Chen-Djokovic 2011, 2013):
every `4 × 4` bipartite PPT operator of rank `≤ 4` is either separable or has local ranks `(3, 3)`. -/
def RankLeFourPPTDichotomy : Prop :=
  ∀ ρ : BiMat 4 4, ρ.PosSemidef → (partialTransposeB ρ).PosSemidef → ρ.rank ≤ 4 →
    IsSeparable ρ ∨ ((partialTraceB ρ).rank = 3 ∧ (partialTraceA ρ).rank = 3)

/-- Literature hypothesis 2 (Christandl-Muller-Hermes-Wolf 2019; Chen-Yang-Tang 2019):
the composition of any two PPT linear maps on `M_3(ℂ)` is entanglement breaking. -/
def PPT2Dim3 : Prop :=
  ∀ Φ₁ Φ₂ : Mat 3 →ₗ[ℂ] Mat 3, IsPPT Φ₁ → IsPPT Φ₂ → IsEntanglementBreaking (Φ₂.comp Φ₁)

/-- For any PSD `M : Mat 4` with `M.rank ≤ 3`, there exists a `4 × 3` isometry `K` (`Kᴴ * K = 1`)
such that `K * Kᴴ * M = M` and `M * K * Kᴴ = M`. -/
lemma exists_iso_fin3_of_rank_le_three {M : Mat 4} (hM : M.PosSemidef) (hrank : M.rank ≤ 3) :
    ∃ K : Matrix (Fin 4) (Fin 3) ℂ, Kᴴ * K = 1 ∧ (K * Kᴴ) * M = M ∧ M * (K * Kᴴ) = M := by
  have hcard : Fintype.card {i : Fin 4 // hM.1.eigenvalues i ≠ 0} ≤ 3 := by
    rwa [← hM.1.rank_eq_card_non_zero_eigs]
  have hex : ∃ i₀ : Fin 4, hM.1.eigenvalues i₀ = 0 := by
    by_contra hall
    push Not at hall
    have h4 : Fintype.card {i : Fin 4 // hM.1.eigenvalues i ≠ 0} = 4 := by
      have heq : Fintype.card {i : Fin 4 // hM.1.eigenvalues i ≠ 0} = Fintype.card (Fin 4) :=
        Fintype.card_congr ⟨fun x => x.1, fun i => ⟨i, hall i⟩, fun _ => rfl, fun _ => rfl⟩
      simpa using heq
    omega
  rcases hex with ⟨i₀, hi₀⟩
  let U : Mat 4 := hM.1.eigenvectorUnitary
  let K : Matrix (Fin 4) (Fin 3) ℂ := fun a j => U a (i₀.succAbove j)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hKK : Kᴴ * K = 1 := by
    ext j k
    have hent := congrFun (congrFun hUU (i₀.succAbove j)) (i₀.succAbove k)
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hent ⊢
    dsimp only [K]
    rw [hent]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : i₀.succAbove j ≠ i₀.succAbove k := fun h => hjk (Fin.succAbove_right_injective h)
      simp [hjk, hne]
  have hP_eq : K * Kᴴ = hermFunc M hM.isHermitian (fun _ => 1) -
      U * Matrix.diagonal (fun i : Fin 4 => if i = i₀ then (1 : ℂ) else 0) * Uᴴ := by
    rw [hermFunc_one M hM.isHermitian]
    have hUU' : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    rw [← hUU']
    ext a b
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    dsimp only [K]
    have hR : ∑ x : Fin 4, (∑ y : Fin 4, U a y * if y = x then (if y = i₀ then (1 : ℂ) else 0) else 0) *
        star (U b x) = U a i₀ * star (U b i₀) := by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · intro x _ hx
        have h0 : ∑ y : Fin 4, U a y * (if y = x then (if y = i₀ then (1 : ℂ) else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by
            by_cases hyx : y = x
            · subst hyx; simp [hx]
            · simp [hyx]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hR]
    have hsplit := Fin.sum_univ_succAbove (fun x : Fin 4 => U a x * star (U b x)) i₀
    rw [hsplit, add_sub_cancel_left]
  have hleft : (K * Kᴴ) * M = M := by
    rw [hP_eq, Matrix.sub_mul, hermFunc_one, Matrix.one_mul]
    have hzero : U * Matrix.diagonal (fun i : Fin 4 => if i = i₀ then (1 : ℂ) else 0) * Uᴴ * M = 0 := by
      conv_lhs => arg 2; rw [← hermFunc_id M hM.isHermitian]
      unfold hermFunc
      calc
        U * Matrix.diagonal (fun i : Fin 4 => if i = i₀ then (1 : ℂ) else 0) * Uᴴ *
            (U * Matrix.diagonal (fun i => (id (hM.1.eigenvalues i) : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i : Fin 4 => if i = i₀ then (1 : ℂ) else 0) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hM.1.eigenvalues i : ℂ))) * Uᴴ := by
              simp only [id, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i : Fin 4 => if i = i₀ then (1 : ℂ) else 0) *
              Matrix.diagonal (fun i => (hM.1.eigenvalues i : ℂ))) * Uᴴ := by
              rw [hUU, Matrix.mul_one]
        _ = 0 := by
              have hd0 : Matrix.diagonal (fun i : Fin 4 => if i = i₀ then (1 : ℂ) else 0) *
                  Matrix.diagonal (fun i => (hM.1.eigenvalues i : ℂ)) = 0 := by
                rw [Matrix.diagonal_mul_diagonal]
                ext p q; by_cases hpq : p = q
                · subst hpq; by_cases hp : p = i₀
                  · subst hp; simp [hi₀]
                  · simp [hp]
                · simp [hpq]
              rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hzero, sub_zero]
  have hright : M * (K * Kᴴ) = M := by
    have := congrArg Matrix.conjTranspose hleft
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hM.isHermitian.eq] at this
    exact this
  exact ⟨K, hKK, hleft, hright⟩

/-- Output compression of a CP map `Φ : M_4 → M_4` when `rank(Φ(I_4)) ≤ 3`. -/
lemma cp_output_compress_fin3 {Φ : Mat 4 →ₗ[ℂ] Mat 4} (hΦ : IsCP Φ) (hrank : (Φ 1).rank ≤ 3) :
    ∃ K : Matrix (Fin 4) (Fin 3) ℂ, Kᴴ * K = 1 ∧
      Φ = (adMap K).comp ((adMap Kᴴ).comp Φ) := by
  have hΦ1_psd : (Φ 1).PosSemidef := by
    have heq : Φ 1 = partialTraceA (choi Φ) := by
      rw [choi_apply_eq]; simp [Matrix.transpose_one, kron_one_one]
    rw [heq]; exact partialTraceA_posSemidef hΦ
  obtain ⟨K, hKK, hKM, hMK⟩ := exists_iso_fin3_of_rank_le_three hΦ1_psd hrank
  refine ⟨K, hKK, ?_⟩
  -- For every PSD `Y`, `0 ≼ Φ Y ≼ M • Φ 1` forces `(1 - K Kᴴ) Φ(Y) = 0`, hence `K Kᴴ Φ(Y) K Kᴴ = Φ(Y)`.
  have hpsd_eq : ∀ Y : Mat 4, Y.PosSemidef → K * (Kᴴ * Φ Y * K) * Kᴴ = Φ Y := by
    intro Y hY
    have hΦY_psd : (Φ Y).PosSemidef := by
      -- `Φ Y = Tr_A((Y^{T/2} ⊗ 1) C_Φ (Y^{T/2} ⊗ 1)ᴴ)`
      have hYT := hY.transpose
      let S := psdSqrt Yᵀ hYT
      have hSH : Sᴴ = S := (psdSqrt_isHermitian Yᵀ hYT).eq
      have hSY : S * Sᴴ = Yᵀ := by rw [hSH, psdSqrt_mul_self]
      have hY_eq : Φ Y = partialTraceA (kron Sᴴ 1 * choi Φ * (kron Sᴴ 1)ᴴ) := by
        rw [choi_apply_eq]
        ext a b
        simp only [partialTraceA, Matrix.mul_apply, kron, kronRect, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
        rw [← hSY]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hL : ∑ i : Fin 4, ∑ j : Fin 4, ∑ c : Fin 4,
            choi Φ (i, a) (j, c) * ((∑ k : Fin 4, S j k * star (S i k)) * if c = b then (1 : ℂ) else 0) =
            ∑ k : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4,
              star (S i k) * choi Φ (i, a) (j, b) * S j k := by
          have h1 : ∀ i j : Fin 4,
              ∑ c : Fin 4, choi Φ (i, a) (j, c) *
                ((∑ k : Fin 4, S j k * star (S i k)) * if c = b then (1 : ℂ) else 0) =
              ∑ k : Fin 4, star (S i k) * choi Φ (i, a) (j, b) * S j k := by
            intro i j; rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, mul_one, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            · intro c _ hcb; simp [hcb]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          simp_rw [h1]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hL]
        symm
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [Ne.symm hca]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro d _ hdb; simp [Ne.symm hdb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hY_eq]; exact partialTraceA_posSemidef (hΦ.mul_mul_conjTranspose_same _)
    let c : ℝ := ∑ i : Fin 4, hY.1.eigenvalues i
    have hY_le : ((c : ℂ) • (1 : Mat 4) - Y).PosSemidef := by
      have heq : (c : ℂ) • (1 : Mat 4) - Y = hermFunc Y hY.isHermitian (fun x => c - x) := by
        rw [← hermFunc_one Y hY.isHermitian]
        conv_lhs => arg 2; rw [← hermFunc_id Y hY.isHermitian]
        unfold hermFunc
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp [Complex.ofReal_sub]
        · simp [hij]
      rw [heq]
      refine hermFunc_posSemidef Y hY.isHermitian fun i => ?_
      have hle : hY.1.eigenvalues i ≤ c :=
        Finset.single_le_sum (fun j _ => hY.eigenvalues_nonneg j) (Finset.mem_univ i)
      linarith
    have hΦ_diff : ((c : ℂ) • Φ 1 - Φ Y).PosSemidef := by
      have h1 : Φ ((c : ℂ) • 1 - Y) = (c : ℂ) • Φ 1 - Φ Y := by simp
      rw [← h1]
      -- Same CP positivity applied to `(c : ℂ) • 1 - Y`!
      have hDT := hY_le.transpose
      let S := psdSqrt ((c : ℂ) • (1 : Mat 4) - Y)ᵀ hDT
      have hSH : Sᴴ = S := (psdSqrt_isHermitian _ hDT).eq
      have hSD : S * Sᴴ = ((c : ℂ) • (1 : Mat 4) - Y)ᵀ := by rw [hSH, psdSqrt_mul_self]
      have hD_eq : Φ ((c : ℂ) • 1 - Y) = partialTraceA (kron Sᴴ 1 * choi Φ * (kron Sᴴ 1)ᴴ) := by
        rw [choi_apply_eq]
        ext a b
        simp only [partialTraceA, Matrix.mul_apply, kron, kronRect, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
        rw [← hSD]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hL : ∑ i : Fin 4, ∑ j : Fin 4, ∑ x : Fin 4,
            choi Φ (i, a) (j, x) * ((∑ k : Fin 4, S j k * star (S i k)) * if x = b then (1 : ℂ) else 0) =
            ∑ k : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4,
              star (S i k) * choi Φ (i, a) (j, b) * S j k := by
          have h1' : ∀ i j : Fin 4,
              ∑ x : Fin 4, choi Φ (i, a) (j, x) *
                ((∑ k : Fin 4, S j k * star (S i k)) * if x = b then (1 : ℂ) else 0) =
              ∑ k : Fin 4, star (S i k) * choi Φ (i, a) (j, b) * S j k := by
            intro i j; rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, mul_one, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            · intro x _ hxb; simp [hxb]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          simp_rw [h1']
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hL]
        symm
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [Ne.symm hxa]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro d _ hdb; simp [Ne.symm hdb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hD_eq]; exact partialTraceA_posSemidef (hΦ.mul_mul_conjTranspose_same _)
    -- For every `v`, `(1 - K Kᴴ) *ᵥ v` is in `ker(Φ 1)`, hence in `ker(Φ Y)`.
    have hkerY : (Φ Y) * (1 - K * Kᴴ) = 0 := by
      ext a b
      have hcol : Φ Y *ᵥ ((1 - K * Kᴴ) *ᵥ Pi.single b 1) = 0 := by
        let w : Fin 4 → ℂ := (1 - K * Kᴴ) *ᵥ Pi.single b 1
        have hw1 : Φ 1 *ᵥ w = 0 := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hMK, sub_self, Matrix.zero_mulVec]
        have hq_le : Complex.re (star w ⬝ᵥ (Φ Y *ᵥ w)) ≤ 0 := by
          have hnn := hΦ_diff.re_dotProduct_nonneg w
          simp only [RCLike.re_to_complex] at hnn
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hw1, smul_zero, zero_sub, dotProduct_neg,
            Complex.neg_re] at hnn
          linarith
        have hq_ge : 0 ≤ Complex.re (star w ⬝ᵥ (Φ Y *ᵥ w)) := hΦY_psd.re_dotProduct_nonneg w
        have hq0 : star w ⬝ᵥ (Φ Y *ᵥ w) = 0 := by
          rw [← posSemidef_re_dotProduct_eq_dotProduct hΦY_psd.isHermitian w]
          have : Complex.re (star w ⬝ᵥ (Φ Y *ᵥ w)) = 0 := le_antisymm hq_le hq_ge
          simp [this]
        exact (posSemidef_mulVec_eq_zero_iff hΦY_psd w).mp hq0
      rw [Matrix.mulVec_mulVec] at hcol
      have hent := congrFun hcol a
      simpa [Matrix.mulVec_single_one] using hent
    have hR : Φ Y * (K * Kᴴ) = Φ Y := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hkerY; exact hkerY.symm
    have hL : (K * Kᴴ) * Φ Y = Φ Y := by
      have := congrArg Matrix.conjTranspose hR
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hΦY_psd.isHermitian.eq] at this
      exact this
    calc
      K * (Kᴴ * Φ Y * K) * Kᴴ = (K * Kᴴ) * Φ Y * (K * Kᴴ) := by simp only [Matrix.mul_assoc]
      _ = Φ Y := by rw [hL, hR]
  -- Extend from PSD matrices to all `X : Mat 4` by linear decomposition into 4 PSD matrices.
  ext X a b
  -- Every `X` is a `ℂ`-linear combination of `H₁ = (X + Xᴴ)/2` and `H₂ = (X - Xᴴ)/(2i)`, each a diff of PSDs!
  have hlin : ∀ M : Mat 4, M.IsHermitian → K * (Kᴴ * Φ M * K) * Kᴴ = Φ M := by
    intro M hM
    let c : ℝ := ∑ i : Fin 4, |hM.eigenvalues i|
    have hM1 : ((c : ℂ) • (1 : Mat 4) + M).PosSemidef := by
      have heq : (c : ℂ) • (1 : Mat 4) + M = hermFunc M hM (fun x => c + x) := by
        rw [← hermFunc_one M hM]
        conv_lhs => arg 2; rw [← hermFunc_id M hM]
        unfold hermFunc
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp [Complex.ofReal_add]
        · simp [hij]
      rw [heq]
      refine hermFunc_posSemidef M hM fun i => ?_
      have hle : |hM.eigenvalues i| ≤ c :=
        Finset.single_le_sum (f := fun j => |hM.eigenvalues j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (hM.eigenvalues i)]
    have hM2 : ((c : ℂ) • (1 : Mat 4)).PosSemidef :=
      Matrix.PosSemidef.one.smul (complex_ofReal_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have hMeq : M = ((c : ℂ) • (1 : Mat 4) + M) - (c : ℂ) • (1 : Mat 4) := by abel
    have h1 := hpsd_eq _ hM1
    have h2 := hpsd_eq _ hM2
    calc
      K * (Kᴴ * Φ M * K) * Kᴴ
        = K * (Kᴴ * (Φ ((c : ℂ) • 1 + M) - Φ ((c : ℂ) • 1)) * K) * Kᴴ := by
            conv_lhs => rw [hMeq, map_sub]
      _ = K * (Kᴴ * Φ ((c : ℂ) • 1 + M) * K) * Kᴴ - K * (Kᴴ * Φ ((c : ℂ) • 1) * K) * Kᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = Φ ((c : ℂ) • 1 + M) - Φ ((c : ℂ) • 1) := by rw [h1, h2]
      _ = Φ M := by rw [← map_sub, ← hMeq]
  let H1 : Mat 4 := (1 / 2 : ℂ) • (X + Xᴴ)
  let H2 : Mat 4 := (-Complex.I / 2 : ℂ) • (X - Xᴴ)
  have hH1 : H1.IsHermitian := by
    change ((1 / 2 : ℂ) • (X + Xᴴ))ᴴ = (1 / 2 : ℂ) • (X + Xᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    simp
  have hH2 : H2.IsHermitian := by
    change ((-Complex.I / 2 : ℂ) • (X - Xᴴ))ᴴ = (-Complex.I / 2 : ℂ) • (X - Xᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext p q; simp; ring
  have hXeq : X = H1 + Complex.I • H2 := by
    ext p q
    simp only [H1, H2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  have hall : K * (Kᴴ * Φ X * K) * Kᴴ = Φ X := by
    have hΦX : Φ X = Φ H1 + Complex.I • Φ H2 := by rw [← map_smul, ← map_add, ← hXeq]
    rw [hΦX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hlin H1 hH1, hlin H2 hH2]
  simp only [LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_conjTranspose]
  exact (congrFun (congrFun hall a) b).symm

/-- Input compression of a CP map `Φ : M_4 → M_4` when `rank(Φ^*(I_4)) ≤ 3`. -/
lemma cp_input_compress_fin3 {Φ : Mat 4 →ₗ[ℂ] Mat 4} (hΦ : IsCP Φ)
    (hrank : (adjointMap Φ 1).rank ≤ 3) :
    ∃ J : Matrix (Fin 4) (Fin 3) ℂ, Jᴴ * J = 1 ∧
      Φ = (Φ.comp (adMap J)).comp (adMap Jᴴ) := by
  -- Note `adjointMap Φ` is CP as well: `choi (adjointMap Φ) = swapBi (choi Φ)ᵀ`!
  have hadj_choi : choi (adjointMap Φ) = (swapBi (choi Φ))ᵀ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change ((Φ (Matrix.single a b (1 : ℂ)))ᴴ * Matrix.single i j (1 : ℂ)).trace =
      Φ (Matrix.single b a (1 : ℂ)) j i
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, ↓reduceIte, mul_one]
        have hH := congrFun (congrFun hΦ.isHermitian.eq (b, j)) (a, i)
        simpa [choi, Matrix.conjTranspose_apply, Matrix.single] using hH
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro l _ hlj
      refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hadj_cp : IsCP (adjointMap Φ) := by
    rw [IsCP, hadj_choi, Matrix.posSemidef_transpose_iff, swapBi_posSemidef_iff]
    exact hΦ
  obtain ⟨J, hJJ, hcomp⟩ := cp_output_compress_fin3 hadj_cp hrank
  refine ⟨J, hJJ, ?_⟩
  ext X a b
  -- Take Hilbert-Schmidt inner product against `Y` to deduce `Φ X = Φ (J Jᴴ X J Jᴴ)`!
  have hmat : Φ X = Φ (J * (Jᴴ * X * J) * Jᴴ) := by
    have htr : ∀ Y : Mat 4, (Yᴴ * (Φ X - Φ (J * (Jᴴ * X * J) * Jᴴ))).trace = 0 := by
      intro Y
      rw [← map_sub, trace_adjointMap]
      have hadj_eq : adjointMap Φ Y = J * (Jᴴ * adjointMap Φ Y * J) * Jᴴ := by
        have := congrArg (fun L : Mat 4 →ₗ[ℂ] Mat 4 => L Y) hcomp
        simpa [adMap] using this
      rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
      calc
        ((adjointMap Φ Y)ᴴ * X).trace
          = ((J * (Jᴴ * adjointMap Φ Y * J) * Jᴴ)ᴴ * X).trace := by rw [← hadj_eq]
        _ = ((J * (Jᴴ * (adjointMap Φ Y)ᴴ * J) * Jᴴ) * X).trace := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((J * Jᴴ * (adjointMap Φ Y)ᴴ) * (J * Jᴴ * X)).trace := by simp only [Matrix.mul_assoc]
        _ = ((J * Jᴴ * X) * (J * Jᴴ * (adjointMap Φ Y)ᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = ((J * Jᴴ * X * J * Jᴴ) * (adjointMap Φ Y)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = ((adjointMap Φ Y)ᴴ * (J * (Jᴴ * X * J) * Jᴴ)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have h0 := htr (Φ X - Φ (J * (Jᴴ * X * J) * Jᴴ))
    exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)
  simp only [LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_conjTranspose]
  exact congrFun (congrFun hmat a) b

/-- Helper: `partialTraceA (choi Φ) = Φ 1` and `(partialTraceB (choi Φ))ᵀ = adjointMap Φ 1`. -/
lemma partialTraceB_choi_transpose_eq_adjoint_one {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂)
    (hΦ : IsCP Φ) : (partialTraceB (choi Φ))ᵀ = adjointMap Φ 1 := by
  ext i j
  simp only [Matrix.transpose_apply, partialTraceB, choi, adjointMap, LinearMap.coe_mk,
    Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hH := congrFun (congrFun hΦ.isHermitian.eq (j, a)) (i, a)
  simpa [choi, Matrix.conjTranspose_apply] using hH.symm

/-- **Theorem C (Low-birank and asymmetric local-rank-3 composition on `M_4(ℂ)`)**:
Given the published rank-`≤ 4` PPT dichotomy (`RankLeFourPPTDichotomy`) and `d = 3` `PPT^2`
theorem (`PPT2Dim3`), for any PPT maps `Φ₁, Φ₂ : M_4(ℂ) → M_4(ℂ)`, if any of Cases (1), (2),
or (3) holds, then `Φ₂ ∘ Φ₁` is entanglement breaking. -/
theorem theoremC_low_birank_and_local_rank3
    (hRank4 : RankLeFourPPTDichotomy) (hDim3 : PPT2Dim3)
    (Φ₁ Φ₂ : Mat 4 →ₗ[ℂ] Mat 4) (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂)
    (hcase :
      (min (choi Φ₁).rank (partialTransposeB (choi Φ₁)).rank ≤ 4 ∧ (Φ₂ 1).rank ≤ 3) ∨
      ((adjointMap Φ₁ 1).rank ≤ 3 ∧ min (choi Φ₂).rank (partialTransposeB (choi Φ₂)).rank ≤ 4) ∨
      (min (choi Φ₁).rank (partialTransposeB (choi Φ₁)).rank ≤ 4 ∧
       min (choi Φ₂).rank (partialTransposeB (choi Φ₂)).rank ≤ 4)) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  -- Helper: from `min (rank C_Φ) (rank C_Φ^{T_B}) ≤ 4`, either `Φ ∈ EB` or both local ranks equal `3`.
  have hdich : ∀ Φ : Mat 4 →ₗ[ℂ] Mat 4, IsPPT Φ →
      min (choi Φ).rank (partialTransposeB (choi Φ)).rank ≤ 4 →
      IsEntanglementBreaking Φ ∨ ((adjointMap Φ 1).rank ≤ 3 ∧ (Φ 1).rank ≤ 3) := by
    intro Φ hΦ hmin
    have hlocal_eq : (partialTraceB (choi Φ)).rank = (adjointMap Φ 1).rank ∧
        (partialTraceA (choi Φ)).rank = (Φ 1).rank := by
      constructor
      · rw [← Matrix.rank_transpose, partialTraceB_choi_transpose_eq_adjoint_one Φ hΦ.1]
      · have h1 : partialTraceA (choi Φ) = Φ 1 := by
          rw [choi_apply_eq]; simp [Matrix.transpose_one, kron_one_one]
        rw [h1]
    have hpt_local : partialTraceB (partialTransposeB (choi Φ)) = partialTraceB (choi Φ) ∧
        partialTraceA (partialTransposeB (choi Φ)) = (partialTraceA (choi Φ))ᵀ := by
      constructor
      · ext i j; rfl
      · ext a b; rfl
    rcases le_or_gt (choi Φ).rank (partialTransposeB (choi Φ)).rank with hle | hgt
    · rw [min_eq_left hle] at hmin
      rcases hRank4 (choi Φ) hΦ.1 hΦ.2 hmin with hsep | ⟨hrB, hrA⟩
      · exact Or.inl hsep
      · exact Or.inr ⟨by rw [← hlocal_eq.1, hrB], by rw [← hlocal_eq.2, hrA]⟩
    · rw [min_eq_right (le_of_lt hgt)] at hmin
      have hTB_ppt : (partialTransposeB (partialTransposeB (choi Φ))).PosSemidef := by
        rw [partialTransposeB_involutive]; exact hΦ.1
      rcases hRank4 (partialTransposeB (choi Φ)) hΦ.2 hTB_ppt hmin with hsep | ⟨hrB, hrA⟩
      · left
        rw [IsEntanglementBreaking, ← partialTransposeB_involutive (choi Φ)]
        exact isSeparable_partialTransposeB hsep
      · right
        rw [hpt_local.1] at hrB
        rw [hpt_local.2, Matrix.rank_transpose] at hrA
        exact ⟨by rw [← hlocal_eq.1, hrB], by rw [← hlocal_eq.2, hrA]⟩
  -- Helper: Case (1) engine (also used by Case (3)).
  have hcase1_proof : min (choi Φ₁).rank (partialTransposeB (choi Φ₁)).rank ≤ 4 →
      (Φ₂ 1).rank ≤ 3 → IsEntanglementBreaking (Φ₂.comp Φ₁) := by
    intro hmin1 hr2
    rcases hdich Φ₁ hΦ₁ hmin1 with heb1 | ⟨hr1_in, hr1_out⟩
    · exact isEntanglementBreaking_comp_left heb1 hΦ₂.1
    · obtain ⟨J₁, _, hΦ₁_in⟩ := cp_input_compress_fin3 hΦ₁.1 hr1_in
      obtain ⟨K₁, _, hΦ₁_out⟩ := cp_output_compress_fin3 hΦ₁.1 hr1_out
      obtain ⟨K₂, _, hΦ₂_out⟩ := cp_output_compress_fin3 hΦ₂.1 hr2
      let Φ₁_hat : Mat 3 →ₗ[ℂ] Mat 3 := ((adMap K₁ᴴ).comp Φ₁).comp (adMap J₁)
      let Φ₂_hat : Mat 3 →ₗ[ℂ] Mat 3 := ((adMap K₂ᴴ).comp Φ₂).comp (adMap K₁)
      have hhat1 : IsPPT Φ₁_hat := isPPT_comp_adMap J₁ (isPPT_adMap_comp K₁ᴴ hΦ₁)
      have hhat2 : IsPPT Φ₂_hat := isPPT_comp_adMap K₁ (isPPT_adMap_comp K₂ᴴ hΦ₂)
      have hcomp_eq : Φ₂.comp Φ₁ = ((adMap K₂).comp (Φ₂_hat.comp Φ₁_hat)).comp (adMap J₁ᴴ) := by
        ext X a b
        have h1 : Φ₁ X = K₁ * (K₁ᴴ * Φ₁ (J₁ * (J₁ᴴ * X * J₁) * J₁ᴴ) * K₁) * K₁ᴴ := by
          have ha := congrArg (fun L : Mat 4 →ₗ[ℂ] Mat 4 => L X) hΦ₁_in
          have hb := congrArg (fun L : Mat 4 →ₗ[ℂ] Mat 4 => L (J₁ * (J₁ᴴ * X * J₁) * J₁ᴴ)) hΦ₁_out
          simp only [LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.conjTranspose_conjTranspose] at ha hb
          exact ha.trans hb
        have h2 : Φ₂ (Φ₁ X) = K₂ * (K₂ᴴ * Φ₂ (Φ₁ X) * K₂) * K₂ᴴ := by
          have := congrArg (fun L : Mat 4 →ₗ[ℂ] Mat 4 => L (Φ₁ X)) hΦ₂_out
          simp only [LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.conjTranspose_conjTranspose] at this
          exact this
        simp only [Φ₁_hat, Φ₂_hat, LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.conjTranspose_conjTranspose]
        rw [h2, h1]
      rw [hcomp_eq]
      exact isEntanglementBreaking_comp_adMap J₁ᴴ
        (isEntanglementBreaking_adMap_comp K₂ (hDim3 Φ₁_hat Φ₂_hat hhat1 hhat2))
  rcases hcase with ⟨hmin1, hr2⟩ | ⟨hr1, hmin2⟩ | ⟨hmin1, hmin2⟩
  · exact hcase1_proof hmin1 hr2
  · rcases hdich Φ₂ hΦ₂ hmin2 with heb2 | ⟨hr2_in, hr2_out⟩
    · exact isEntanglementBreaking_comp_right hΦ₁.1 heb2
    · obtain ⟨J₁, _, hΦ₁_in⟩ := cp_input_compress_fin3 hΦ₁.1 hr1
      obtain ⟨J₂, _, hΦ₂_in⟩ := cp_input_compress_fin3 hΦ₂.1 hr2_in
      obtain ⟨K₂, _, hΦ₂_out⟩ := cp_output_compress_fin3 hΦ₂.1 hr2_out
      let Φ₁_hat : Mat 3 →ₗ[ℂ] Mat 3 := ((adMap J₂ᴴ).comp Φ₁).comp (adMap J₁)
      let Φ₂_hat : Mat 3 →ₗ[ℂ] Mat 3 := ((adMap K₂ᴴ).comp Φ₂).comp (adMap J₂)
      have hhat1 : IsPPT Φ₁_hat := isPPT_comp_adMap J₁ (isPPT_adMap_comp J₂ᴴ hΦ₁)
      have hhat2 : IsPPT Φ₂_hat := isPPT_comp_adMap J₂ (isPPT_adMap_comp K₂ᴴ hΦ₂)
      have hcomp_eq : Φ₂.comp Φ₁ = ((adMap K₂).comp (Φ₂_hat.comp Φ₁_hat)).comp (adMap J₁ᴴ) := by
        ext X a b
        have h1 : Φ₁ X = Φ₁ (J₁ * (J₁ᴴ * X * J₁) * J₁ᴴ) := by
          have := congrArg (fun L : Mat 4 →ₗ[ℂ] Mat 4 => L X) hΦ₁_in
          simp only [LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.conjTranspose_conjTranspose] at this
          exact this
        have h2 : Φ₂ (Φ₁ X) = K₂ * (K₂ᴴ * Φ₂ (J₂ * (J₂ᴴ * Φ₁ X * J₂) * J₂ᴴ) * K₂) * K₂ᴴ := by
          have ha := congrArg (fun L : Mat 4 →ₗ[ℂ] Mat 4 => L (Φ₁ X)) hΦ₂_in
          have hb := congrArg (fun L : Mat 4 →ₗ[ℂ] Mat 4 => L (J₂ * (J₂ᴴ * Φ₁ X * J₂) * J₂ᴴ)) hΦ₂_out
          simp only [LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.conjTranspose_conjTranspose] at ha hb
          exact ha.trans hb
        simp only [Φ₁_hat, Φ₂_hat, LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.conjTranspose_conjTranspose]
        rw [h2, h1]
      rw [hcomp_eq]
      exact isEntanglementBreaking_comp_adMap J₁ᴴ
        (isEntanglementBreaking_adMap_comp K₂ (hDim3 Φ₁_hat Φ₂_hat hhat1 hhat2))
  · rcases hdich Φ₂ hΦ₂ hmin2 with heb2 | ⟨_, hr2_out⟩
    · exact isEntanglementBreaking_comp_right hΦ₁.1 heb2
    · exact hcase1_proof hmin1 hr2_out

end ChristandlPPT2

