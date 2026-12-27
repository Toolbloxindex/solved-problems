module

public import AKLT.RecouplingOverlap

/-!
# Full Exact Rational Spectrum of `P12 P23 P12` and Proof of Chen-Li-Zhu Conjecture 1

This module constructs a complete `OrthonormalBasis` `specBasis a b c` of `ThreeSpinSpace a b c`
diagonalizing `P12 a b c * P23 a b c * P12 a b c` and proves:
* `theorem1_part_i_spectrum`: exact eigenvalues `lambda k a b c`, multiplicities
  `a + b + c - 2k + 1`, exhaustiveness of nonzero eigenvalues, exact rank, exact kernel
  multiplicity, and exact spectral + closed-form trace
* `theorem1_part_ii_strict_mono_and_s2`: strict monotonicity `1 = λ_0 > λ_1 > ... > λ_m > 0`
  and exact `IsGreatest` characterization of `s^2(P12 P23) = λ_1`
* `chen_li_zhu_conjecture_1`: verbatim proof of Conjecture 1 of Chen, Li, and Zhu
  (*Phys. Rev. A* 107, 022616, 2023, Eq. (80)) in half-integer spins `S₁, S₂, S₃`, together
  with the full-octant `1/4`-threshold characterization `(3S₁ - S₂)(3S₃ - S₂) ≤ 4S₂^2`
* `combinatorial_trace_identity`: the terminating balanced `₄F₃(1)` binomial trace identity
  obtained by equating the spectral and reduced-trace evaluations of `Tr(P12 P23)`.
-/

@[expose] public section

namespace AKLT

open scoped InnerProductSpace

/-! ### Complete Orthonormal Eigenbasis for `P12 * P23 * P12` -/

/-- Index type for the complete orthonormal eigenbasis of `P12 * P23 * P12`. -/
abbrev SpecIdx (a b c : ℕ) :=
  CGIdx (a + b) c ⊕ Fin (Module.finrank ℂ (LinearMap.range (P12 a b c))ᗮ)

/-- Orthonormal eigenfamily combining `u12` on `im P12` with `stdOrthonormalBasis` on `(im P12)ᗮ`. -/
noncomputable def specVec (a b c : ℕ) : SpecIdx a b c → ThreeSpinSpace a b c
  | Sum.inl idx => u12 a b c idx
  | Sum.inr j => (stdOrthonormalBasis ℂ (LinearMap.range (P12 a b c))ᗮ j : ThreeSpinSpace a b c)

/-- Eigenvalue of `P12 * P23 * P12` on each basis vector `specVec a b c i`. -/
noncomputable def specEigval (a b c : ℕ) : SpecIdx a b c → ℂ
  | Sum.inl idx => if idx.1.1 ≤ min a c then ((lambda idx.1.1 a b c : ℝ) : ℂ) else 0
  | Sum.inr _ => 0

lemma P12_eq_zero_of_mem_range_orthogonal {a b c : ℕ} {y : ThreeSpinSpace a b c}
    (hy : y ∈ (LinearMap.range (P12 a b c))ᗮ) :
    P12 a b c y = 0 := by
  apply ext_inner_left ℂ
  intro x
  rw [inner_zero_right, ← P12_isSymmetric a b c x y]
  exact hy (P12 a b c x) ⟨x, rfl⟩

lemma specVec_orthonormal (a b c : ℕ) : Orthonormal ℂ (specVec a b c) := by
  rw [orthonormal_iff_ite]
  intro i j
  cases i with
  | inl idx1 =>
    cases j with
    | inl idx2 =>
      simpa [specVec] using (orthonormal_iff_ite.mp (u12_orthonormal a b c)) idx1 idx2
    | inr k2 =>
      rw [ite_eq_right Sum.inl_ne_inr]
      have hmem1 : u12 a b c idx1 ∈ LinearMap.range (P12 a b c) :=
        ⟨u12 a b c idx1, P12_apply_u12 a b c idx1⟩
      have hmem2 := (stdOrthonormalBasis ℂ (LinearMap.range (P12 a b c))ᗮ k2).2
      exact hmem2 (u12 a b c idx1) hmem1
  | inr k1 =>
    cases j with
    | inl idx2 =>
      rw [ite_eq_right Sum.inr_ne_inl, ← inner_conj_symm]
      have hmem2 : u12 a b c idx2 ∈ LinearMap.range (P12 a b c) :=
        ⟨u12 a b c idx2, P12_apply_u12 a b c idx2⟩
      have hmem1 := (stdOrthonormalBasis ℂ (LinearMap.range (P12 a b c))ᗮ k1).2
      simp only [specVec]
      rw [hmem1 (u12 a b c idx2) hmem2, map_zero]
    | inr k2 =>
      have h := (orthonormal_iff_ite.mp
        (stdOrthonormalBasis ℂ (LinearMap.range (P12 a b c))ᗮ).orthonormal) k1 k2
      simpa [specVec] using h

lemma card_SpecIdx (a b c : ℕ) :
    Fintype.card (SpecIdx a b c) = Module.finrank ℂ (ThreeSpinSpace a b c) := by
  rw [Fintype.card_sum, Fintype.card_fin, card_CGIdx (a + b) c, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← finrank_range_P12 a b c]
  exact Submodule.finrank_add_finrank_orthogonal (LinearMap.range (P12 a b c))

/-- Complete orthonormal eigenbasis of `ThreeSpinSpace a b c` diagonalizing `P12 * P23 * P12`. -/
noncomputable def specBasis (a b c : ℕ) :
    OrthonormalBasis (SpecIdx a b c) ℂ (ThreeSpinSpace a b c) :=
  mkOrthonormalBasisOfCard (specVec a b c) (specVec_orthonormal a b c) (card_SpecIdx a b c)

lemma P12_P23_P12_apply_specBasis (a b c : ℕ) (i : SpecIdx a b c) :
    (P12 a b c * P23 a b c * P12 a b c) (specBasis a b c i) =
      specEigval a b c i • specBasis a b c i := by
  simp only [specBasis, mkOrthonormalBasisOfCard_apply]
  cases i with
  | inl idx =>
    exact P12_P23_P12_apply_u12 a b c idx
  | inr j =>
    simp only [specVec, specEigval, zero_smul, mul_apply_eq_comp]
    have h0 := P12_eq_zero_of_mem_range_orthogonal
      (stdOrthonormalBasis ℂ (LinearMap.range (P12 a b c))ᗮ j).2
    rw [h0, map_zero, map_zero]

lemma trace_P12_P23_P12_eq (a b c : ℕ) :
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c * P12 a b c) =
      LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) := by
  rw [LinearMap.trace_mul_comm ℂ (P12 a b c * P23 a b c) (P12 a b c), ← mul_assoc,
    P12_idempotent]

/-! ### Exact Cardinality & Sum Equivalences on `SpecIdx a b c` -/

private lemma card_specEigval_eq_lambda (a b c k : ℕ) (hb : 0 < b) (hk : k ≤ min a c)
    [DecidablePred fun i : SpecIdx a b c => specEigval a b c i = ((lambda k a b c : ℝ) : ℂ)] :
    Fintype.card {i : SpecIdx a b c // specEigval a b c i = ((lambda k a b c : ℝ) : ℂ)} =
      a + b + c - 2 * k + 1 := by
  have hlam_ne : ((lambda k a b c : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (lambda k a b c : ℝ) := by exact_mod_cast lambda_pos hk
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hequiv :
      {i : SpecIdx a b c // specEigval a b c i = ((lambda k a b c : ℝ) : ℂ)} ≃
        Fin (a + b + c - 2 * k + 1) :=
    { toFun := fun ⟨i, hi⟩ =>
        match i, hi with
        | Sum.inl idx, hi =>
          have hle : idx.1.1 ≤ min a c := by
            by_contra hnot
            simp only [specEigval, ite_eq_right hnot] at hi
            exact hlam_ne hi.symm
          have hk_eq : idx.1.1 = k := by
            simp only [specEigval, ite_eq_left hle] at hi
            have hR : (lambda idx.1.1 a b c : ℝ) = (lambda k a b c : ℝ) :=
              Complex.ofReal_injective hi
            have hQ : lambda idx.1.1 a b c = lambda k a b c := Rat.cast_injective hR
            exact lambda_inj hb hle hk hQ
          ⟨idx.2.1, by have := idx.2.2; omega⟩
        | Sum.inr _, hi => absurd hi.symm (by simpa [specEigval] using hlam_ne)
      invFun := fun t =>
        ⟨Sum.inl ⟨⟨k, by omega⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩, by
          simp [specEigval, hk]⟩
      left_inv := by
        rintro ⟨i, hi⟩
        cases i with
        | inl idx =>
          have hle : idx.1.1 ≤ min a c := by
            by_contra hnot
            simp only [specEigval, ite_eq_right hnot] at hi
            exact hlam_ne hi.symm
          have hk_eq : idx.1.1 = k := by
            simp only [specEigval, ite_eq_left hle] at hi
            have hR : (lambda idx.1.1 a b c : ℝ) = (lambda k a b c : ℝ) :=
              Complex.ofReal_injective hi
            have hQ : lambda idx.1.1 a b c = lambda k a b c := Rat.cast_injective hR
            exact lambda_inj hb hle hk hQ
          apply Subtype.ext
          dsimp only
          congr 1
          rcases idx with ⟨⟨k1, hk1⟩, ⟨t1, ht1⟩⟩
          dsimp only at hk_eq
          subst hk_eq
          rfl
        | inr j => exact absurd hi.symm (by simpa [specEigval] using hlam_ne)
      right_inv := fun ⟨t, ht⟩ => by rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_fin]

private lemma card_specEigval_ne_zero (a b c : ℕ)
    [DecidablePred fun i : SpecIdx a b c => specEigval a b c i ≠ 0] :
    Fintype.card {i : SpecIdx a b c // specEigval a b c i ≠ 0} =
      min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) := by
  have hequiv :
      {i : SpecIdx a b c // specEigval a b c i ≠ 0} ≃
        (Σ k : Fin (min a c + 1), Fin (a + b + c - 2 * k.1 + 1)) :=
    { toFun := fun ⟨i, hi⟩ =>
        match i, hi with
        | Sum.inl idx, hi =>
          have hle : idx.1.1 ≤ min a c := by
            by_contra hnot
            exact hi (by simp [specEigval, hnot])
          ⟨⟨idx.1.1, Nat.lt_succ_of_le hle⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩
        | Sum.inr _, hi => absurd rfl hi
      invFun := fun ⟨k, t⟩ =>
        ⟨Sum.inl ⟨⟨k.1, by have := k.2; omega⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩, by
          have hk : k.1 ≤ min a c := Nat.lt_succ_iff.mp k.2
          simp only [specEigval, ite_eq_left hk]
          have hpos : (0 : ℝ) < (lambda k.1 a b c : ℝ) := by exact_mod_cast lambda_pos hk
          exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)⟩
      left_inv := by
        rintro ⟨i, hi⟩
        cases i with
        | inl idx =>
          apply Subtype.ext
          rfl
        | inr _ => exact absurd rfl hi
      right_inv := by
        rintro ⟨⟨k, hk⟩, ⟨t, ht⟩⟩
        rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => a + b + c - 2 * k + 1) (min a c + 1)]
  exact sum_shared_dims a b c

private lemma sum_specEigval_eq (a b c : ℕ) :
    ∑ i : SpecIdx a b c, specEigval a b c i =
      ∑ k ∈ Finset.range (min a c + 1),
        ((a + b + c - 2 * k + 1 : ℂ) * ((lambda k a b c : ℝ) : ℂ)) := by
  rw [Fintype.sum_sum_type]
  have hright : (∑ j : Fin (Module.finrank ℂ (LinearMap.range (P12 a b c))ᗮ),
      specEigval a b c (Sum.inr j)) = 0 := by
    simp [specEigval]
  rw [hright, add_zero, Fintype.sum_sigma]
  simp only [specEigval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (a + b + c - 2 * k + 1 : ℕ) *
      (if k ≤ min a c then ((lambda k a b c : ℝ) : ℂ) else 0)) (min (a + b) c + 1)]
  have hsub : Finset.range (min a c + 1) ⊆ Finset.range (min (a + b) c + 1) :=
    Finset.range_mono (by omega)
  calc
    ∑ k ∈ Finset.range (min (a + b) c + 1),
        ((a + b + c - 2 * k + 1 : ℕ) : ℂ) *
          (if k ≤ min a c then ((lambda k a b c : ℝ) : ℂ) else 0)
      = ∑ k ∈ Finset.range (min a c + 1),
          ((a + b + c - 2 * k + 1 : ℕ) : ℂ) *
            (if k ≤ min a c then ((lambda k a b c : ℝ) : ℂ) else 0) := by
          symm
          exact Finset.sum_subset hsub fun k _ hnot => by
            have : ¬ k ≤ min a c := by simp only [Finset.mem_range] at hnot; omega
            rw [ite_eq_right this, mul_zero]
    _ = ∑ k ∈ Finset.range (min a c + 1),
          ((a + b + c - 2 * k + 1 : ℂ) * ((lambda k a b c : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkle : k ≤ min a c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [ite_eq_left hkle]
          have h2k : 2 * k ≤ a + b + c := by omega
          have hcast : ((a + b + c - 2 * k + 1 : ℕ) : ℂ) = (a : ℂ) + (b : ℂ) + (c : ℂ) - 2 * (k : ℂ) + 1 := by
            have hsub := Nat.cast_sub (R := ℂ) h2k
            push_cast at hsub ⊢
            linear_combination hsub
          rw [hcast]

/-! ### Headline Theorems: Theorem 1(i), Theorem 1(ii), and Chen-Li-Zhu Conjecture 1 -/

/-- Theorem 1(i): Exact full spectrum, multiplicities, rank, kernel multiplicity, and trace
    of `P12 a b c * P23 a b c * P12 a b c`. -/
theorem theorem1_part_i_spectrum (a b c : ℕ) (_ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) :
    let T := P12 a b c * P23 a b c * P12 a b c
    let m := min a c
    (∀ k ≤ m,
      lambda k a b c =
        ∏ j ∈ Finset.range k,
          (((a - j : ℕ) * (c - j : ℕ) : ℚ) / (((a + b - j : ℕ) * (b + c - j : ℕ)) : ℚ)) ∧
      0 < lambda k a b c ∧ lambda k a b c ≤ 1 ∧
      Module.finrank ℂ (T.eigenspace ((lambda k a b c : ℝ) : ℂ)) = a + b + c - 2 * k + 1) ∧
    (∀ μ : ℂ, μ ≠ 0 → T.HasEigenvalue μ → ∃ k ≤ m, μ = ((lambda k a b c : ℝ) : ℂ)) ∧
    Module.finrank ℂ (LinearMap.range T) =
      min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ∧
    Module.finrank ℂ (T.eigenspace 0) =
      (a + 1) * (b + 1) * (c + 1) - min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ∧
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) =
      ∑ k ∈ Finset.range (m + 1),
        ((a + b + c - 2 * k + 1 : ℂ) * ((lambda k a b c : ℝ) : ℂ)) ∧
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) =
      (((a + b + 1) * (b + c + 1) : ℕ) : ℂ) / ((b + 1 : ℕ) : ℂ) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    refine ⟨lambda_eq_prod hk, lambda_pos hk, lambda_le_one hb hk, ?_⟩
    rw [finrank_eigenspace_of_eigenbasis (specBasis a b c) _ (specEigval a b c)
      (P12_P23_P12_apply_specBasis a b c)]
    exact card_specEigval_eq_lambda a b c k hb hk
  · intro μ hμ0 hμ
    rw [hasEigenvalue_iff_of_eigenbasis (specBasis a b c) _ (specEigval a b c)
      (P12_P23_P12_apply_specBasis a b c)] at hμ
    obtain ⟨i, hi⟩ := hμ
    cases i with
    | inl idx =>
      by_cases hle : idx.1.1 ≤ min a c
      · exact ⟨idx.1.1, hle, by simpa [specEigval, hle] using hi.symm⟩
      · exfalso
        exact hμ0 (by simpa [specEigval, hle] using hi.symm)
    | inr _ =>
      exfalso
      exact hμ0 (by simpa [specEigval] using hi.symm)
  · rw [finrank_range_of_eigenbasis (specBasis a b c) _ (specEigval a b c)
      (P12_P23_P12_apply_specBasis a b c)]
    exact card_specEigval_ne_zero a b c
  · rw [finrank_eigenspace_of_eigenbasis (specBasis a b c) _ (specEigval a b c)
      (P12_P23_P12_apply_specBasis a b c)]
    have hcomp := Fintype.card_subtype_compl (fun i : SpecIdx a b c => specEigval a b c i = 0)
    have hle := Fintype.card_subtype_le (fun i : SpecIdx a b c => specEigval a b c i = 0)
    have htot : Fintype.card (SpecIdx a b c) = (a + 1) * (b + 1) * (c + 1) := by
      rw [card_SpecIdx, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc]
    have hne := card_specEigval_ne_zero a b c
    change Fintype.card {i : SpecIdx a b c // ¬specEigval a b c i = 0} = _ at hne
    omega
  · rw [← trace_P12_P23_P12_eq,
      trace_eq_sum_of_eigenbasis (specBasis a b c) _ (specEigval a b c)
        (P12_P23_P12_apply_specBasis a b c)]
    exact sum_specEigval_eq a b c
  · exact trace_P12_mul_P23 a b c

/-- Theorem 1(ii): Strict monotonicity of `lambda_k` and exact closed form for `s^2(P12 P23)`. -/
theorem theorem1_part_ii_strict_mono_and_s2 (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let T := P12 a b c * P23 a b c * P12 a b c
    let m := min a c
    lambda 0 a b c = 1 ∧
    (∀ k < m, lambda (k + 1) a b c < lambda k a b c) ∧
    0 < lambda m a b c ∧
    lambda 1 a b c = ((a * c : ℕ) : ℚ) / (((a + b) * (b + c) : ℕ) : ℚ) ∧
    IsGreatest (realEigenvalues T ∩ Set.Iio 1) (lambda 1 a b c : ℝ) := by
  dsimp only
  have h1m : 1 ≤ min a c := by omega
  refine ⟨lambda_zero a b c, fun k hk => lambda_strictAnti_step hb hk, lambda_pos (le_refl _),
    lambda_one a b c, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change (P12 a b c * P23 a b c * P12 a b c).HasEigenvalue ((lambda 1 a b c : ℝ) : ℂ)
      rw [hasEigenvalue_iff_of_eigenbasis (specBasis a b c) _ (specEigval a b c)
          (P12_P23_P12_apply_specBasis a b c)]
      refine ⟨Sum.inl ⟨⟨1, by omega⟩, ⟨0, by dsimp; omega⟩⟩, ?_⟩
      simp [specEigval, h1m]
    · rw [Set.mem_Iio]
      exact_mod_cast lambda_lt_one hb Nat.zero_lt_one h1m
  · rintro μ ⟨hμ_eig, hμ_lt⟩
    rw [Set.mem_Iio] at hμ_lt
    by_cases hμ0 : μ = 0
    · rw [hμ0]
      exact_mod_cast le_of_lt (lambda_pos h1m)
    · have hspec := (theorem1_part_i_spectrum a b c ha hb hc).2.1
      obtain ⟨k, hkm, hk_eq⟩ := hspec (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ0) hμ_eig
      have hμ_eq : μ = (lambda k a b c : ℝ) := Complex.ofReal_injective hk_eq
      rw [hμ_eq]
      by_cases hk0 : k = 0
      · subst hk0
        exfalso
        rw [hμ_eq, lambda_zero] at hμ_lt
        norm_num at hμ_lt
      · rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hk0) with rfl | h1k
        · exact le_refl _
        · exact_mod_cast le_of_lt (lambda_strictAnti hb h1k hkm)

/-- Theorem 1(iii) and Chen-Li-Zhu Conjecture 1 verbatim in half-integer spins `S₁, S₂, S₃`,
    including the full-octant characterization `(3S₁ - S₂)(3S₃ - S₂) ≤ 4S₂^2`. -/
theorem chen_li_zhu_conjecture_1
    (S₁ S₂ S₃ : ℚ) (h1 : IsHalfIntPos S₁) (h2 : IsHalfIntPos S₂) (h3 : IsHalfIntPos S₃) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      S₁ = (a : ℚ) / 2 ∧ S₂ = (b : ℚ) / 2 ∧ S₃ = (c : ℚ) / 2 ∧
      let s2 : ℚ := S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃))
      IsGreatest
        (realEigenvalues (P12 a b c * P23 a b c * P12 a b c) ∩ Set.Iio 1)
        (s2 : ℝ) ∧
      (s2 ≤ 1 / 4 ↔ 3 * S₁ * S₃ ≤ S₂ * (S₁ + S₂ + S₃)) ∧
      (s2 ≤ 1 / 4 ↔ (3 * S₁ - S₂) * (3 * S₃ - S₂) ≤ 4 * S₂ ^ 2) ∧
      (s2 = 1 / 4 ↔ (3 * S₁ - S₂) * (3 * S₃ - S₂) = 4 * S₂ ^ 2) ∧
      (S₁ ≤ S₂ → S₃ ≤ S₂ → s2 ≤ 1 / 4 ∧ (s2 = 1 / 4 ↔ S₁ = S₂ ∧ S₂ = S₃)) := by
  obtain ⟨a, ha, hS1⟩ := h1
  obtain ⟨b, hb, hS2⟩ := h2
  obtain ⟨c, hc, hS3⟩ := h3
  have hS1_pos : (0 : ℚ) < S₁ := by rw [hS1]; positivity
  have hS2_pos : (0 : ℚ) < S₂ := by rw [hS2]; positivity
  have hS3_pos : (0 : ℚ) < S₃ := by rw [hS3]; positivity
  have hs2_eq : lambda 1 a b c = S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃)) :=
    lambda_one_half_int S₁ S₂ S₃ hS1 hS2 hS3
  refine ⟨a, b, c, ha, hb, hc, hS1, hS2, hS3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hs2_eq]
    exact (theorem1_part_ii_strict_mono_and_s2 a b c ha hb hc).2.2.2.2
  · exact s2_le_quarter_iff hS1_pos hS2_pos hS3_pos
  · exact s2_le_quarter_iff_factored hS1_pos hS2_pos hS3_pos
  · exact s2_eq_quarter_iff hS1_pos hS2_pos hS3_pos
  · intro hle1 hle3
    exact conjecture1_rational_bound hS1_pos hS2_pos hS3_pos hle1 hle3

/-- Combinatorial trace identity (Remark 1, Eq. (17)): equating the spectral and reduced-trace
    evaluations of `Tr(P12 P23)`. -/
theorem combinatorial_trace_identity (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∑ k ∈ Finset.range (min a c + 1),
      (((a + b + c - 2 * k + 1 : ℕ) : ℚ) * lambda k a b c) =
    (((a + b + 1) * (b + c + 1) : ℕ) : ℚ) / ((b + 1 : ℕ) : ℚ) := by
  have hspec := theorem1_part_i_spectrum a b c ha hb hc
  have heq :
      ∑ k ∈ Finset.range (min a c + 1),
        ((a + b + c - 2 * k + 1 : ℂ) * ((lambda k a b c : ℝ) : ℂ)) =
      (((a + b + 1) * (b + c + 1) : ℕ) : ℂ) / ((b + 1 : ℕ) : ℂ) :=
    hspec.2.2.2.2.1.symm.trans hspec.2.2.2.2.2
  have hQ_cast :
      (((∑ k ∈ Finset.range (min a c + 1),
          (((a + b + c - 2 * k + 1 : ℕ) : ℚ) * lambda k a b c)) : ℚ) : ℂ) =
      (((((a + b + 1) * (b + c + 1) : ℕ) : ℚ) / ((b + 1 : ℕ) : ℚ) : ℚ) : ℂ) := by
    rw [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, ← heq]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ min a c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k : 2 * k ≤ a + b + c := by omega
    rw [Rat.cast_mul, Rat.cast_natCast]
    congr 1
    have hsub := Nat.cast_sub (R := ℂ) h2k
    push_cast at hsub ⊢
    linear_combination hsub
  exact Rat.cast_injective hQ_cast

end AKLT
