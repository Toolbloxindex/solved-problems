import Galuppi

/-!
# Audit & Non-Vacuity Verification Script (`NEON-STRIKE-35`)

1. Concrete small-parameter non-vacuity checks directly from verbatim definitions (proving
   all hypotheses are genuinely inhabited and every main theorem applies non-trivially).
2. Verbatim `#print axioms` audit on every headline theorem of the formalization.
-/

noncomputable section

open MvPolynomial Ideal Galuppi
open scoped BigOperators

namespace GaluppiAudit

/-! ## 1. Non-Vacuity Check A: `n = 1, d = 2` (Unconditional) -/

private def fZero1 : Fin 1 → FormRing 1 := fun _ => 0

private lemma fZero1_homog : ∀ i, (fZero1 i).IsHomogeneous 2 := fun _ =>
  MvPolynomial.isHomogeneous_zero _ _ _

private def fUnit1 : Fin 1 → FormRing 1 := fun _ => (MvPolynomial.X 0) ^ 2

private lemma fUnit1_homog : ∀ i, (fUnit1 i).IsHomogeneous 2 := fun _ => by
  unfold fUnit1
  have hx := MvPolynomial.isHomogeneous_X ℂ (0 : Fin 1)
  simpa using hx.pow 2

theorem nonvacuity_n1_d2_zero :
    polyMult (formsToCoeffs 2 fZero1) (macaulayResultant_n_one 2).poly = 1 ∧
      hZ fZero1 1 = 1 := by
  have heq := theorem1_n_one_uncond (d := 2) (k := 1) (by omega) le_rfl fZero1 fZero1_homog
  have hsat : satIdealDeg fZero1 1 = ⊥ := by
    rw [eq_bot_iff]
    intro ⟨g, hg⟩ hmem
    change g ∈ satIdeal fZero1 at hmem
    obtain ⟨N, hN⟩ := (mem_satIdeal_iff_forall_X_pow fZero1 g).mp hmem 0
    have hform : formIdeal fZero1 = ⊥ := by
      unfold formIdeal
      rw [Ideal.span_eq_bot]
      intro p hp
      rcases Set.mem_range.mp hp with ⟨i, rfl⟩
      rfl
    rw [hform, Ideal.mem_bot] at hN
    have hXne : (MvPolynomial.X (0 : Fin 1) : FormRing 1) ^ N ≠ 0 :=
      pow_ne_zero N (MvPolynomial.X_ne_zero 0)
    have hg0 : g = 0 := (mul_eq_zero.mp hN).resolve_left hXne
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hg0)
  have hhZ : hZ fZero1 1 = 1 := by
    unfold hZ
    rw [hsat, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq,
      (linearFormEquiv 1).symm.finrank_eq, Module.finrank_fin_fun]
  exact ⟨heq.trans hhZ, hhZ⟩

theorem nonvacuity_n1_d2_nonzero :
    polyMult (formsToCoeffs 2 fUnit1) (macaulayResultant_n_one 2).poly = 0 ∧
      hZ fUnit1 1 = 0 := by
  refine theorem1_off_resultant (macaulayResultant_n_one 2) fUnit1 fUnit1_homog ?_ 1
  intro h0
  rw [(macaulayResultant_n_one 2).eval_eq_zero_iff, coeffsToForms_formsToCoeffs fUnit1 fUnit1_homog]
    at h0
  obtain ⟨v, hv_ne, hv0⟩ := h0
  have hsq := hv0 0
  simp only [fUnit1, map_pow, MvPolynomial.eval_X, sq_eq_zero_iff] at hsq
  apply hv_ne
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact hsq

/-! ## 2. Non-Vacuity Check B: `n = 2, d = 1` (Unconditional Matrix Pencil) -/

private def matT : Tensor 2 1 := fun i idx => if i = 0 ∧ idx 0 = 0 then 1 else 0
private def matI : Tensor 2 1 := fun i idx => if idx 0 = i then 1 else 0

private lemma tensorToForms_matT :
    tensorToForms matT 0 = MvPolynomial.X 0 ∧ tensorToForms matT 1 = 0 := by
  constructor
  · unfold tensorToForms matT
    rw [Finset.sum_eq_single (fun _ : Fin 1 => (0 : Fin 2))]
    · simp
    · intro idx _ hne
      have h0 : idx 0 ≠ 0 := by
        intro h; apply hne; funext k
        obtain rfl : k = 0 := Subsingleton.elim k 0
        exact h
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · unfold tensorToForms matT
    refine Finset.sum_eq_zero fun idx _ => ?_
    simp

private lemma tensorToForms_matI (i : Fin 2) :
    tensorToForms matI i = MvPolynomial.X i := by
  unfold tensorToForms matI
  rw [Finset.sum_eq_single (fun _ : Fin 1 => i)]
  · simp
  · intro idx _ hne
    have h0 : idx 0 ≠ i := by
      intro h; apply hne; funext k
      obtain rfl : k = 0 := Subsingleton.elim k 0
      exact h
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem nonvacuity_n2_d1_matrix_pencil :
    MvPolynomial.eval (formsToCoeffs 1 (tensorToForms matI))
        (macaulayResultant_d_one 2 (by omega)).poly ≠ 0 ∧
      eigenschemeSpanDim matT matI 0 = 1 ∧
      1 ≤ (charPoly (macaulayResultant_d_one 2 (by omega)) matT matI).rootMultiplicity 0 := by
  have ht : MvPolynomial.eval (formsToCoeffs 1 (tensorToForms matI))
      (macaulayResultant_d_one 2 (by omega)).poly ≠ 0 := by
    intro h0
    rw [(macaulayResultant_d_one 2 (by omega)).eval_eq_zero_iff,
      coeffsToForms_formsToCoeffs _ (tensorToForms_isHomogeneous matI)] at h0
    obtain ⟨v, hv_ne, hv0⟩ := h0
    apply hv_ne
    funext i
    have hi := hv0 i
    rw [tensorToForms_matI, MvPolynomial.eval_X] at hi
    exact hi
  have hforms : eigenschemeForms matT matI 0 = tensorToForms matT := by
    funext i; simp [eigenschemeForms]
  have hspan_eq : eigenschemeSpan matT matI 0 =
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) := by
    ext v
    simp only [eigenschemeSpan, hforms, schemeLinearSpan, LinearMap.mem_ker, LinearMap.proj_apply]
    constructor
    · intro hv
      have hX0_mem : (⟨MvPolynomial.X (0 : Fin 2), MvPolynomial.isHomogeneous_X ℂ 0⟩ :
          MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 1) ∈ satIdealDeg (tensorToForms matT) 1 := by
        change MvPolynomial.X (0 : Fin 2) ∈ satIdeal (tensorToForms matT)
        refine (mem_satIdeal_iff_forall_X_pow _ _).mpr fun j => ⟨0, ?_⟩
        simp only [pow_zero, one_mul]
        rw [← tensorToForms_matT.1]
        exact Ideal.subset_span ⟨0, rfl⟩
      have h := hv ⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X ℂ 0⟩ hX0_mem
      simpa using h
    · intro hv0 p hpsat
      obtain ⟨N, hN⟩ := (mem_satIdeal_iff_forall_X_pow _ p.1).mp hpsat 1
      have hform_le : formIdeal (tensorToForms matT) ≤ Ideal.span {MvPolynomial.X (0 : Fin 2)} := by
        unfold formIdeal
        rw [Ideal.span_le]
        rintro q ⟨i, rfl⟩
        by_cases hi : i = 0
        · subst hi; rw [tensorToForms_matT.1]; exact Ideal.subset_span rfl
        · have hi1 : i = 1 := by omega
          subst hi1; rw [tensorToForms_matT.2]; exact Ideal.zero_mem _
      have hmem := hform_le hN
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      by_cases hv1 : v 1 = 0
      · have hv_zero : v = 0 := by
          funext k
          by_cases hk : k = 0
          · subst hk; exact hv0
          · have hk1 : k = 1 := by omega
            subst hk1; exact hv1
        rw [hv_zero]
        have hp_hom : p.1.IsHomogeneous 1 := p.2
        rw [← zero_smul ℂ (0 : Fin 2 → ℂ), eval_smul_of_isHomogeneous hp_hom]
        simp
      · have hev := congr_arg (MvPolynomial.eval v) hq
        simp only [map_mul, map_pow, MvPolynomial.eval_X, hv0, zero_mul] at hev
        exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero N hv1)
  have hdim : eigenschemeSpanDim matT matI 0 = 1 := by
    unfold eigenschemeSpanDim
    rw [hspan_eq]
    have hsurj : Function.Surjective
        (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) :=
      fun c => ⟨fun _ => c, rfl⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2))
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrk
    omega
  have hbound := corollary2_d_one_uncond (by omega) matT matI ht 0
  rw [hdim] at hbound
  exact ⟨ht, hdim, hbound⟩

/-! ## 3. Non-Vacuity Check C: `n = 2, d = 2` (100% Unconditional Sylvester Resultant + `O_{ℙ^1}`) -/

private def quadT : Tensor 2 2 := fun _ idx => if idx 0 = 0 ∧ idx 1 = 0 then 1 else 0
private def quadFermat : Tensor 2 2 := fun i idx => if idx 0 = i ∧ idx 1 = i then 1 else 0

private lemma tensorToForms_quadT (i : Fin 2) :
    tensorToForms quadT i = (MvPolynomial.X 0) ^ 2 := by
  unfold tensorToForms quadT
  rw [Finset.sum_eq_single (fun _ : Fin 2 => (0 : Fin 2))]
  · simp [pow_two]
  · intro idx _ hne
    have hnot : ¬ (idx 0 = 0 ∧ idx 1 = 0) := by
      rintro ⟨h0, h1⟩; apply hne; funext k; fin_cases k
      · exact h0
      · exact h1
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tensorToForms_quadFermat (i : Fin 2) :
    tensorToForms quadFermat i = (MvPolynomial.X i) ^ 2 := by
  unfold tensorToForms quadFermat
  rw [Finset.sum_eq_single (fun _ : Fin 2 => i)]
  · simp [pow_two]
  · intro idx _ hne
    have hnot : ¬ (idx 0 = i ∧ idx 1 = i) := by
      rintro ⟨h0, h1⟩; apply hne; funext k; fin_cases k
      · exact h0
      · exact h1
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete non-reduced double point `V(x^2, x^2) ⊂ ℙ^1` in the pencil `(x^2, x^2) - λ (x^2, y^2)`:
- `Res(t) ≠ 0` (4×4 Sylvester resultant),
- `h_Z(1) = dim Span_sch(Z) = 2` (strictly exceeding reduced span dim `1`),
- Unconditional `theorem1_n_two_d_two_uncond` and `corollary2_n_two_d_two_uncond` both yield `≥ 2`. -/
theorem nonvacuity_n2_d2_uncond :
    MvPolynomial.eval (formsToCoeffs 2 (tensorToForms quadFermat))
        macaulayResultant_n_two_d_two.poly ≠ 0 ∧
      eigenschemeSpanDim quadT quadFermat 0 = 2 ∧
      2 ≤ polyMult (formsToCoeffs 2 (tensorToForms quadT)) macaulayResultant_n_two_d_two.poly ∧
      2 ≤ (charPoly macaulayResultant_n_two_d_two quadT quadFermat).rootMultiplicity 0 := by
  have ht : MvPolynomial.eval (formsToCoeffs 2 (tensorToForms quadFermat))
      macaulayResultant_n_two_d_two.poly ≠ 0 := by
    intro h0
    rw [macaulayResultant_n_two_d_two.eval_eq_zero_iff,
      coeffsToForms_formsToCoeffs _ (tensorToForms_isHomogeneous quadFermat)] at h0
    obtain ⟨v, hv_ne, hv0⟩ := h0
    apply hv_ne
    funext i
    have hi := hv0 i
    rw [tensorToForms_quadFermat, map_pow, MvPolynomial.eval_X, sq_eq_zero_iff] at hi
    exact hi
  have hsat1 : satIdealDeg (tensorToForms quadT) 1 = ⊥ := by
    rw [eq_bot_iff]
    intro ⟨g, hg⟩ hmem
    change g ∈ satIdeal (tensorToForms quadT) at hmem
    have hg_hom : g.IsHomogeneous 1 := hg
    have hdeh : dehomogChart 1 1 g hg_hom ∈
        chartIdeal (tensorToForms quadT) (tensorToForms_isHomogeneous quadT) 1 :=
      (mem_satIdeal_iff_forall_dehomog (tensorToForms_isHomogeneous quadT) hg_hom).mp hmem 1
    let e := chartRingEquivMvPoly (n := 2) 1
    let u0 : MvPolynomial { j : Fin 2 // j ≠ 1 } ℂ := MvPolynomial.X ⟨0, by decide⟩
    have hci_le : Ideal.map e.toRingHom
        (chartIdeal (tensorToForms quadT) (tensorToForms_isHomogeneous quadT) 1) ≤
        Ideal.span {u0 ^ 2} := by
      unfold chartIdeal
      rw [Ideal.map_span, Ideal.span_le]
      rintro y ⟨x, ⟨i, rfl⟩, rfl⟩
      have hdeq : dehomogChart 1 2 (tensorToForms quadT i) (tensorToForms_isHomogeneous quadT i) =
          (dehomogChart 1 1 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0)) ^ 2 := by
        apply Subtype.ext
        change formToLaurent 2 (tensorToForms quadT i) * laurentXPow 1 (-2) =
          (formToLaurent 2 (MvPolynomial.X 0) * laurentXPow 1 (-1)) ^ 2
        rw [tensorToForms_quadT, map_pow, pow_two, mul_pow, pow_two]
        congr 1
        rw [pow_two, laurentXPow_add]
        norm_num
      change e (dehomogChart 1 2 (tensorToForms quadT i) _) ∈ Ideal.span {u0 ^ 2}
      rw [hdeq, map_pow, chartRingEquivMvPoly_dehomog_X, dif_neg (by decide : (0 : Fin 2) ≠ 1)]
      exact Ideal.subset_span rfl
    have he_mem : e (dehomogChart 1 1 g hg_hom) ∈ Ideal.span {u0 ^ 2} :=
      hci_le (Ideal.mem_map_of_mem _ hdeh)
    -- Write `g = c₀ X 0 + c₁ X 1`
    let c0 : ℂ := MvPolynomial.coeff (Finsupp.single 0 1) g
    let c1 : ℂ := MvPolynomial.coeff (Finsupp.single 1 1) g
    have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
      intro h; have := congr_arg (fun f => f 0) h; simp at this
    have hg_lin : g = MvPolynomial.C c0 * MvPolynomial.X 0 + MvPolynomial.C c1 * MvPolynomial.X 1 := by
      ext m
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      by_cases hm0 : m = Finsupp.single 0 1
      · subst hm0; simp [c0, hne01.symm]
      · by_cases hm1 : m = Finsupp.single 1 1
        · subst hm1; simp [c1, hne01]
        · rw [if_neg (Ne.symm hm0), if_neg (Ne.symm hm1), mul_zero, mul_zero, add_zero]
          by_contra hne
          have hdeg : m.degree = 1 := by
            rw [Finsupp.degree_eq_weight_one]
            exact hg_hom hne
          have hsum : m 0 + m 1 = 1 := by
            have h1 := Finsupp.sum_fintype m (fun _ a => a) (fun _ => rfl)
            rw [Fin.sum_univ_two] at h1
            rw [← h1]
            exact hdeg
          have h01 : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
          rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · apply hm0; ext k; fin_cases k <;> simp [h0, h1]
          · apply hm1; ext k; fin_cases k <;> simp [h0, h1]
    have hdeh_lin : dehomogChart 1 1 g hg_hom =
        algebraMap ℂ (ChartRing 2 {1}) c0 *
          dehomogChart 1 1 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0) +
        algebraMap ℂ (ChartRing 2 {1}) c1 := by
      apply Subtype.ext
      have hC : ∀ c : ℂ, (algebraMap ℂ (ChartRing 2 {1}) c).1 =
          formToLaurent 2 (MvPolynomial.C c) := fun c => (AlgHom.commutes (formToLaurent 2) c).symm
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, hC c0, hC c1]
      change formToLaurent 2 g * laurentXPow 1 (-1) =
        formToLaurent 2 (MvPolynomial.C c0) *
          (formToLaurent 2 (MvPolynomial.X 0) * laurentXPow 1 (-1)) +
        formToLaurent 2 (MvPolynomial.C c1)
      rw [hg_lin, map_add, map_mul, map_mul, add_mul, mul_assoc, mul_assoc]
      congr 1
      have hX1 : formToLaurent 2 (MvPolynomial.X (1 : Fin 2)) = laurentX 1 := by
        simp [formToLaurent]
      rw [hX1, mul_comm (laurentX 1), laurentXPow_neg_one_mul_laurentX, mul_one]
    have he_eq : e (dehomogChart 1 1 g hg_hom) = MvPolynomial.C c0 * u0 + MvPolynomial.C c1 := by
      rw [hdeh_lin, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
        chartRingEquivMvPoly_dehomog_X, dif_neg (by decide : (0 : Fin 2) ≠ 1)]
      rfl
    rw [he_eq, Ideal.mem_span_singleton] at he_mem
    obtain ⟨q, hq⟩ := he_mem
    have hc1 : c1 = 0 := by
      have h := congr_arg (MvPolynomial.eval (fun _ => (0 : ℂ))) hq
      simp [u0] at h
      exact h
    have hc0 : c0 = 0 := by
      have h := congr_arg (MvPolynomial.coeff (Finsupp.single (⟨0, by decide⟩ : { j : Fin 2 // j ≠ 1 }) 1)) hq
      have hrhs : MvPolynomial.coeff (Finsupp.single (⟨0, by decide⟩ : { j : Fin 2 // j ≠ 1 }) 1)
          (u0 ^ 2 * q) = 0 := by
        rw [pow_two, mul_assoc, MvPolynomial.coeff_X_mul']
        simp only [u0, MvPolynomial.coeff_X_mul']
        have hsub : Finsupp.single (⟨0, by decide⟩ : { j : Fin 2 // j ≠ 1 }) 1 -
            Finsupp.single ⟨0, by decide⟩ 1 = 0 := tsub_self _
        rw [hsub]
        simp
      rw [hrhs, hc1, map_zero, add_zero, MvPolynomial.coeff_C_mul] at h
      simpa [u0, MvPolynomial.coeff_X] using h
    have hg0 : g = 0 := by rw [hg_lin, hc0, hc1]; simp
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hg0)
  have hhZ : hZ (tensorToForms quadT) 1 = 2 := by
    unfold hZ
    rw [hsat1, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq,
      (linearFormEquiv 2).symm.finrank_eq, Module.finrank_fin_fun]
  have hforms : eigenschemeForms quadT quadFermat 0 = tensorToForms quadT := by
    funext i; simp [eigenschemeForms]
  have hdim : eigenschemeSpanDim quadT quadFermat 0 = 2 := by
    rw [eigenschemeSpanDim_eq_hZ_one, hforms, hhZ]
  have hthm1 := (theorem1_n_two_d_two_uncond (tensorToForms quadT)
    (tensorToForms_isHomogeneous quadT)).1
  rw [hhZ] at hthm1
  have hcor2 := corollary2_n_two_d_two_uncond quadT quadFermat ht 0
  rw [hdim] at hcor2
  exact ⟨ht, hdim, hthm1, hcor2⟩

/-! ## 4. Non-Vacuity Check D: `n = 3, d = 2` Rank-2 Ulrich Bundle `Q` on `ℙ^2` -/

theorem nonvacuity_n3_d2_ulrich_bundle :
    veroneseUlrichBundle_n_three_d_two.rank = 2 ∧
      Module.finrank ℂ (CechH0 veroneseUlrichBundle_n_three_d_two.E 1) = 8 ∧
      Module.finrank ℂ (CechTopH veroneseUlrichBundle_n_three_d_two.E (-5)) = 8 :=
  ⟨rfl,
   veroneseUlrichBundle_n_three_d_two.finrank_H0,
   veroneseUlrichBundle_n_three_d_two.finrank_Hm⟩

/-! ## 5. Non-Vacuity Check E: Section 2 Bott Weights & Ulrich Hilbert Polynomial -/

theorem nonvacuity_bott_weights :
    weylRank 2 2 = 2 ∧
      weylRank 3 2 = 8 ∧
      (ulrichHilbertPoly 2 2).eval 0 = 8 ∧
      (ulrichHilbertPoly 2 2).eval (-6) = 8 ∧
      (ulrichHilbertPoly 2 2).eval (-2) = 0 ∧
      (ulrichHilbertPoly 2 2).eval (-4) = 0 ∧
      (ulrichHilbertPoly 3 2).eval 0 = 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [weylRank_eq_pow 2 2 (by omega)]; norm_num
  · rw [weylRank_eq_pow 3 2 (by omega)]; norm_num
  · rw [ulrichHilbertPoly_eval_zero 2 2]; norm_num
  · have h := ulrichHilbertPoly_eval_top 2 2; norm_num at h; exact h
  · have h := ulrichHilbertPoly_eval_neg_mul 2 2 1 le_rfl (by omega); norm_num at h; exact h
  · have h := ulrichHilbertPoly_eval_neg_mul 2 2 2 (by omega) le_rfl; norm_num at h; exact h
  · rw [ulrichHilbertPoly_eval_zero 3 2]; norm_num

/-! ## 6. Non-Vacuity Check F: Proposition 3 Separation at `q = 1, 2, 3` (`n = 3, 4, 5`) -/

theorem nonvacuity_prop3_n3_n4_n5 :
    hZ (exampleForms 1) 1 = 3 ∧
      hZ (exampleForms 2) 1 = 4 ∧
      hZ (exampleForms 3) 1 = 5 ∧
      4 < hZ (exampleForms 3) 1 ∧
      Module.finrank ℂ (reducedLineSubspace 3) = 2 ∧
      embeddedMaxIdeal 3 ∈
        associatedPrimes (ChartRing 5 {1})
          (ChartQuot (exampleForms 3) (exampleForms_isHomogeneous 3) 1) := by
  have h1 := proposition3_embedded_line_separation 1 (by omega)
  have h2 := proposition3_embedded_line_separation 2 (by omega)
  have h3 := proposition3_embedded_line_separation 3 (by omega)
  exact ⟨h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.1,
    (h3.2.2.2.2.2.2.2.2 (by omega)).1, h3.2.2.1, h3.2.2.2.2.2.1⟩

end GaluppiAudit

/-! ## 7. Complete `#print axioms` Audit on Every Headline Theorem -/

#print axioms Galuppi.theorem1_resultant
#print axioms Galuppi.theorem1_resultant_ge
#print axioms Galuppi.theorem1_off_resultant
#print axioms Galuppi.theorem1_n_one_uncond
#print axioms Galuppi.theorem1_d_one_uncond
#print axioms Galuppi.theorem1_n_two_d_two_uncond
#print axioms Galuppi.theorem1_n_two
#print axioms Galuppi.theorem1_n_three_d_two
#print axioms Galuppi.charPoly_ne_zero_of_nonsingular
#print axioms Galuppi.corollary2_pencil
#print axioms Galuppi.corollary2_d_one_uncond
#print axioms Galuppi.corollary2_n_two_d_two_uncond
#print axioms Galuppi.corollary2_n_three_d_two
#print axioms Galuppi.proposition3_embedded_line_separation
#print axioms Galuppi.exampleForms_embedded_associated_prime
#print axioms Galuppi.exampleForms_generically_reduced_along_line
#print axioms Galuppi.exampleDir_nonsingular
#print axioms Galuppi.det_resultantMatrix_eq_c_mul_res_pow
#print axioms Galuppi.corank_resultantMatrix_ge_finrank_resBundle
#print axioms Galuppi.rank_mul_polyMult_ge_finrank_resBundle
#print axioms Galuppi.finrank_resBundle_ge_rank_mul_hZ
#print axioms Galuppi.finrank_range_resO_eq_hZ
#print axioms Galuppi.finrank_schemeLinearSpan_eq_hZ_one
#print axioms Galuppi.hZ_one_le_hZ_pred
#print axioms Galuppi.weylRank_eq_pow
#print axioms Galuppi.ulrichHilbertPoly_eval_zero
#print axioms Galuppi.ulrichHilbertPoly_eval_top
#print axioms Galuppi.macaulayResultant_n_two_d_two
#print axioms Galuppi.veroneseUlrichBundle_n_two
#print axioms Galuppi.veroneseUlrichBundle_n_three_d_two
#print axioms GaluppiAudit.nonvacuity_n1_d2_zero
#print axioms GaluppiAudit.nonvacuity_n1_d2_nonzero
#print axioms GaluppiAudit.nonvacuity_n2_d1_matrix_pencil
#print axioms GaluppiAudit.nonvacuity_n2_d2_uncond
#print axioms GaluppiAudit.nonvacuity_n3_d2_ulrich_bundle
#print axioms GaluppiAudit.nonvacuity_bott_weights
#print axioms GaluppiAudit.nonvacuity_prop3_n3_n4_n5
