module

public import VinzantDeltaMatroids.GaussExtension
public import VinzantDeltaMatroids.PivotAndResidue

/-!
# Theorem 1 and Corollary 2 (Conjectures 6.14 and 6.17 of Cheung–Chin–Liu–Vinzant)

This file proves:
- **Theorem 1** (`theorem1_rank_le_one_valuated_delta_matroid`):
  Over any field `(K, ν)` with a real-valued nonarchimedean valuation
  `ν : AddValuation K (WithTop ℝ)` and valuation-preserving automorphic involution `σ : K ≃+* K`,
  if `A : Matrix (Fin n) (Fin n) K` satisfies `rank(A + A*) ≤ 1`, then
  `S ↦ ν(det A[S, S])` is a valuated Δ-matroid.
- **Corollary 2(1)** (`corollary2_part1_conj_6_14`):
  If `A = B + C` with `B` skew-Hermitian (`B* = -B`) and `C` Hermitian (`C* = C`) of rank `≤ 1`
  (in particular rank `1`), then `S ↦ ν(det A[S, S])` is a valuated Δ-matroid
  (Conjecture 6.14 in *Algebraic Combinatorics* 9(5), 2026; Conjecture 6.13 in arXiv:2507.16275v1).
- **Corollary 2(2)** (`corollary2_part2_conj_6_17`, `corollary2_part2_conj_6_17_artinSchreier`):
  In characteristic `2`, if `A = B + ω • C` with `B, C` Hermitian, `rank C ≤ 1`, and `ω + σ ω = 1`
  (in particular `ω^2 + ω + β = 0` with `σ ω = ω + 1`), then `S ↦ ν(det A[S, S])` is a
  valuated Δ-matroid
  (Conjecture 6.17 in *Algebraic Combinatorics* 9(5), 2026; Conjecture 6.16 in arXiv:2507.16275v1).
-/

@[expose] public section

namespace VinzantDeltaMatroids

open Matrix Finset

section Helpers

lemma addValuation_prod {R : Type*} [CommRing R] {ι : Type*}
    (ν : AddValuation R (WithTop ℝ)) (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) = ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ν.map_mul, ih]

lemma withTop_sub_nonneg_of_le {a b : WithTop ℝ} (ha : a ≠ ⊤) (hab : a ≤ b) :
    (0 : WithTop ℝ) ≤ b - a := by
  cases a with
  | top => exact (ha rfl).elim
  | coe ra =>
    cases b with
    | top => simp
    | coe rb =>
      have hle : ra ≤ rb := WithTop.coe_le_coe.mp hab
      have hsub : ((rb : WithTop ℝ) - (ra : WithTop ℝ)) = ((rb - ra : ℝ) : WithTop ℝ) := rfl
      rw [hsub]
      exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr hle)

lemma withTop_sub_eq_zero_iff {a b : WithTop ℝ} (ha : a ≠ ⊤) :
    b - a = 0 ↔ b = a := by
  cases a with
  | top => exact (ha rfl).elim
  | coe ra =>
    cases b with
    | top =>
      constructor
      · intro h
        have htop : (⊤ : WithTop ℝ) - (ra : WithTop ℝ) = ⊤ := by simp
        rw [htop] at h
        exact (WithTop.top_ne_zero h).elim
      · intro h
        exact (WithTop.top_ne_coe h).elim
    | coe rb =>
      have hsub : ((rb : WithTop ℝ) - (ra : WithTop ℝ)) = ((rb - ra : ℝ) : WithTop ℝ) := rfl
      rw [hsub]
      change ((rb - ra : ℝ) : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) ↔ _
      rw [WithTop.coe_eq_coe, WithTop.coe_eq_coe, sub_eq_zero]

lemma rank_map_le_one {K L : Type*} [Field K] [Field L] {n : ℕ}
    (f : K →+* L) (H : Matrix (Fin n) (Fin n) K) (hH : H.rank ≤ 1) :
    (H.map f).rank ≤ 1 := by
  rw [rank_le_one_iff_two_by_two_minors_eq_zero] at hH ⊢
  intro i₁ i₂ j₁ j₂
  simp only [Matrix.map_apply]
  rw [← map_mul, ← map_mul, ← map_sub, hH i₁ i₂ j₁ j₂, map_zero]

end Helpers

section MainTheorem

variable {K : Type*} [Field K] {n : ℕ}

/-- **Theorem 1:** Let `(K, ν)` be a field with a real-valued nonarchimedean valuation
`ν : AddValuation K (WithTop ℝ)` and a valuation-preserving automorphic involution `σ : K ≃+* K`.
If `A ∈ K^{n × n}` satisfies `rank(A + A*) ≤ 1`, then `S ↦ ν(det A[S, S])` is a valuated
Δ-matroid. -/
theorem theorem1_rank_le_one_valuated_delta_matroid
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (A : Matrix (Fin n) (Fin n) K)
    (hrank : (A + conjTransposeσ σ A).rank ≤ 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν A) := by
  refine ⟨⟨∅, ?_⟩, fun w => ?_⟩
  · simp [principalMinorVal]
  · -- Show `minFamily (principalMinorVal ν A) w` is nonempty.
    have hnonempty : (minFamily (principalMinorVal ν A) w).Nonempty := by
      have huniv : (Finset.univ : Finset (Finset (Fin n))).Nonempty := ⟨∅, Finset.mem_univ ∅⟩
      rcases Finset.exists_min_image Finset.univ (shiftedVal (principalMinorVal ν A) w) huniv with
        ⟨T₀, _, hT₀min⟩
      refine ⟨T₀, ?_, fun U => hT₀min U (Finset.mem_univ U)⟩
      intro htop
      have hle0 := hT₀min ∅ (Finset.mem_univ ∅)
      rw [htop] at hle0
      have h0 : shiftedVal (principalMinorVal ν A) w ∅ = 0 := by
        simp [shiftedVal, principalMinorVal]
      rw [h0] at hle0
      exact WithTop.top_ne_zero (top_le_iff.mp hle0).symm
    refine ⟨hnonempty, ?_⟩
    -- Prove symmetric exchange on `minFamily (principalMinorVal ν A) w`.
    intro T hT S hS i hi
    let L := GaussField n K
    let νL : AddValuation L (WithTop ℝ) := gaussVal ν w
    let σL : L ≃+* L := gaussInvolution n σ
    have hσL : Function.Involutive σL := gaussInvolution_involutive σ hσ
    have hνLσ : ∀ x : L, νL (σL x) = νL x := gaussVal_comp_gaussInvolution ν σ hνσ w
    let A_L : Matrix (Fin n) (Fin n) L := A.map (gaussEmbed n K)
    let D : Matrix (Fin n) (Fin n) L := diagonal (gaussVar K)
    let M : Matrix (Fin n) (Fin n) L := D * A_L * D
    -- Step 1: Verify `rank(M + M*) ≤ 1`.
    have hDstar : conjTransposeσ σL D = D := by
      ext r c
      by_cases hrc : r = c
      · subst hrc
        simp only [conjTransposeσ_apply, D, Matrix.diagonal_apply_eq]
        exact gaussInvolution_var σ r
      · simp [D, Matrix.diagonal, hrc, eq_comm]
    have hA_L_star : conjTransposeσ σL A_L = (conjTransposeσ σ A).map (gaussEmbed n K) := by
      ext r c
      simp only [conjTransposeσ_apply, A_L, Matrix.map_apply]
      exact gaussInvolution_embed σ (A c r)
    have hMdefect : M + conjTransposeσ σL M =
        conjTransposeσ σL D * (A + conjTransposeσ σ A).map (gaussEmbed n K) * D := by
      have hMstar : conjTransposeσ σL M = D * conjTransposeσ σL A_L * D := by
        dsimp only [M]
        rw [conjTransposeσ_mul, conjTransposeσ_mul, hDstar, Matrix.mul_assoc]
      rw [hMstar, hDstar, hA_L_star]
      have hadd_map : A_L + (conjTransposeσ σ A).map (gaussEmbed n K) =
          (A + conjTransposeσ σ A).map (gaussEmbed n K) := by
        ext r c
        simp [A_L]
      rw [← hadd_map, mul_add, add_mul]
    have hMrank : (M + conjTransposeσ σL M).rank ≤ 1 := by
      rw [hMdefect]
      exact rank_mul_congruence_le_one D ((A + conjTransposeσ σ A).map (gaussEmbed n K)) σL
        (rank_map_le_one (gaussEmbed n K) (A + conjTransposeσ σ A) hrank)
    -- Step 2: Verify `νL(M_U) = ν(A_U) + ∑_{k ∈ U} w_k` for every `U`.
    have hMval : ∀ U : Finset (Fin n),
        νL (principalMinor M U) = shiftedVal (principalMinorVal ν A) w U := by
      intro U
      dsimp only [M, D]
      rw [principalMinor_diagonal_mul_mul_diagonal, νL.map_mul, νL.map_mul]
      have hprod : νL (∏ k ∈ U, gaussVar K k) = ((∑ k ∈ U, w k / 2 : ℝ) : WithTop ℝ) := by
        rw [addValuation_prod]
        have hterm : ∀ k ∈ U, νL (gaussVar K k) = ((w k / 2 : ℝ) : WithTop ℝ) := fun k _ =>
          gaussVal_var ν w k
        rw [Finset.sum_congr rfl hterm]
        clear hterm
        induction U using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, WithTop.coe_add]
      have hAL : νL (principalMinor A_L U) = principalMinorVal ν A U := by
        dsimp only [A_L, principalMinorVal]
        rw [principalMinor_map]
        exact gaussVal_embed ν w (principalMinor A U)
      rw [hprod, hAL]
      dsimp only [shiftedVal]
      have hsum_half : (∑ k ∈ U, w k / 2) + (∑ k ∈ U, w k / 2) = ∑ k ∈ U, w k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      calc
        ((∑ k ∈ U, w k / 2 : ℝ) : WithTop ℝ) + principalMinorVal ν A U +
            ((∑ k ∈ U, w k / 2 : ℝ) : WithTop ℝ)
            = principalMinorVal ν A U +
                (((∑ k ∈ U, w k / 2 : ℝ) : WithTop ℝ) + ((∑ k ∈ U, w k / 2 : ℝ) : WithTop ℝ)) := by
              ac_rfl
        _ = principalMinorVal ν A U + ((∑ k ∈ U, w k : ℝ) : WithTop ℝ) := by
              rw [← WithTop.coe_add, hsum_half]
    -- Step 3: Pivot `M` at `T ∈ ℱ_w` using Lemma 4.
    have hMT_ne : principalMinor M T ≠ 0 := by
      rw [← νL.ne_top_iff, hMval T]
      exact hT.1
    let N : Matrix (Fin n) (Fin n) L := principalPivot M T
    have hNrank : (N + conjTransposeσ σL N).rank ≤ 1 :=
      lemma4_rank_le_one σL hσL M T hMT_ne hMrank
    have hNval : ∀ U : Finset (Fin n),
        νL (principalMinor N U) =
          shiftedVal (principalMinorVal ν A) w (symmDiff T U) -
            shiftedVal (principalMinorVal ν A) w T := by
      intro U
      dsimp only [N]
      rw [lemma4_principalMinor M T hMT_ne U, νL.map_div, hMval (symmDiff T U), hMval T]
    have hNnonneg : ∀ U : Finset (Fin n), (0 : WithTop ℝ) ≤ νL (principalMinor N U) := by
      intro U
      rw [hNval U]
      exact withTop_sub_nonneg_of_le hT.1 (hT.2 (symmDiff T U))
    -- Step 4: Lemma 5 gives integrality of `N` and `rank(R + R*) ≤ 1` for its reduction `R`.
    have hNint : ∀ r c : Fin n, (0 : WithTop ℝ) ≤ νL (N r c) :=
      lemma5_entries_integral νL σL hσL hνLσ N hNrank
        (fun r => hNnonneg {r}) (fun r c _ => hNnonneg ({r, c} : Finset (Fin n)))
    let R := residueMatrix νL N hNint
    let σk := resInvolution νL σL hσL hνLσ
    have hσk : Function.Involutive σk := resInvolution_involutive νL σL hσL hνLσ
    have hRrank : (R + conjTransposeσ σk R).rank ≤ 1 :=
      lemma5_residue_rank_le_one νL σL hσL hνLσ N hNrank hNint
    have hR_iff : ∀ U : Finset (Fin n),
        principalMinor R U ≠ 0 ↔ symmDiff T U ∈ minFamily (principalMinorVal ν A) w := by
      intro U
      rw [lemma5_residue_minor_ne_zero_iff νL N hNint U, hNval U,
        withTop_sub_eq_zero_iff hT.1]
      constructor
      · intro heq
        refine ⟨?_, fun V => ?_⟩
        · rw [heq]; exact hT.1
        · rw [heq]; exact hT.2 V
      · intro hmem
        exact le_antisymm (hmem.2 T) (hT.2 (symmDiff T U))
    -- Step 5: Apply Lemma 6 to `U = T △ S` and `i ∈ T △ S`.
    have hRU : principalMinor R (symmDiff T S) ≠ 0 := by
      rw [hR_iff (symmDiff T S)]
      have hTTS : symmDiff T (symmDiff T S) = S := by
        ext x
        simp only [Finset.mem_symmDiff]
        tauto
      rwa [hTTS]
    rcases lemma6_residue_exchange σk hσk R hRrank (symmDiff T S) hRU hi with ⟨j, hjU, hRij⟩
    exact ⟨j, hjU, (hR_iff ({i, j} : Finset (Fin n))).mp hRij⟩

end MainTheorem

section Corollary2

variable {K : Type*} [Field K] {n : ℕ}

/-- **Corollary 2(1) / Conjecture 6.14** (*Algebraic Combinatorics* 9(5), 2026; Conjecture 6.13 in
arXiv:2507.16275v1):
If `A = B + C` with `B` skew-Hermitian (`B* = -B`) and `C` Hermitian (`C* = C`) of rank at most
one (in particular rank one), then `S ↦ ν(det A[S, S])` is a valuated Δ-matroid. -/
theorem corollary2_part1_conj_6_14
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (B C : Matrix (Fin n) (Fin n) K)
    (hB : conjTransposeσ σ B = -B)
    (hC : conjTransposeσ σ C = C)
    (hCrank : C.rank ≤ 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν (B + C)) := by
  apply theorem1_rank_le_one_valuated_delta_matroid ν σ hσ hνσ (B + C)
  have hsum : (B + C) + conjTransposeσ σ (B + C) = (2 : K) • C := by
    rw [conjTransposeσ_add, hB, hC, two_smul]
    abel
  rw [hsum]
  have hsmul : ((2 : K) • C).rank ≤ C.rank := by
    have hdiag : (2 : K) • C = diagonal (fun _ : Fin n => (2 : K)) * C := by
      ext i j
      simp [Matrix.diagonal_mul]
    rw [hdiag]
    exact Matrix.rank_mul_le_right _ C
  exact hsmul.trans hCrank

/-- **Corollary 2(2) / Conjecture 6.17** (*Algebraic Combinatorics* 9(5), 2026; Conjecture 6.16 in
arXiv:2507.16275v1):
In characteristic `2`, if `A = B + ω • C` with `B, C` Hermitian, `rank C ≤ 1`, and `ω + σ ω = 1`,
then `S ↦ ν(det A[S, S])` is a valuated Δ-matroid. -/
theorem corollary2_part2_conj_6_17 [CharP K 2]
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (B C : Matrix (Fin n) (Fin n) K) (ω : K)
    (hB : conjTransposeσ σ B = B)
    (hC : conjTransposeσ σ C = C)
    (hCrank : C.rank ≤ 1)
    (hω : ω + σ ω = 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν (B + ω • C)) := by
  apply theorem1_rank_le_one_valuated_delta_matroid ν σ hσ hνσ (B + ω • C)
  have h2B : B + B = 0 := by
    ext i j
    simp [CharTwo.add_self_eq_zero]
  have hsum : (B + ω • C) + conjTransposeσ σ (B + ω • C) = C := by
    rw [conjTransposeσ_add, conjTransposeσ_smul, hB, hC]
    calc
      (B + ω • C) + (B + σ ω • C)
          = (B + B) + (ω + σ ω) • C := by
            rw [add_smul]
            abel
      _ = C := by rw [h2B, zero_add, hω, one_smul]
  rw [hsum]
  exact hCrank

/-- Verbatim Artin–Schreier phrasing of Conjecture 6.17: in characteristic `2`, with `σ ω = ω + 1`
(which follows from `ω^2 + ω + β = 0` for `β` fixed by the nontrivial involution `σ`),
`A = B + ω • C` gives a valuated Δ-matroid. -/
theorem corollary2_part2_conj_6_17_artinSchreier [CharP K 2]
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (B C : Matrix (Fin n) (Fin n) K) (ω : K)
    (hB : conjTransposeσ σ B = B)
    (hC : conjTransposeσ σ C = C)
    (hCrank : C.rank = 1)
    (hσω : σ ω = ω + 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν (B + ω • C)) := by
  have hω : ω + σ ω = 1 := by
    rw [hσω, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  exact corollary2_part2_conj_6_17 ν σ hσ hνσ B C ω hB hC hCrank.le hω

end Corollary2

end VinzantDeltaMatroids
