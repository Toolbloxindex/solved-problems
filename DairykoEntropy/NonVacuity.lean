module

public import DairykoEntropy.MainTheorem

@[expose] public section

/-!
# Concrete Non-Vacuity Witnesses and Negative Controls

Instantiates the main theorems on concrete small graphs to confirm non-vacuity of all hypotheses
and demonstrate the sharpness of the main obstructions:

1. `nonvac_K13_vs_P4`: `starGraph 4` vs `pathGraph 4` (`n = 4` trees): strict entropy gap across
   all `alpha in (0, 2]`, all integer `k >= 2`, and `alpha = ∞`.
2. `nonvac_doubleStar_majorization_incomparable`: the `n = 6` double star `S_{2, 2}` and `pathGraph 6`
   are trees whose Laplacian spectra are **incomparable under majorization**:
   - `lapEig (pathGraph 6) 0 < lapEig doubleStar6 0`, YET
   - `lapEig (pathGraph 6) 4 < lapEig doubleStar6 4` (hence the 4-th partial sum of `doubleStar6`
     is strictly SMALLER than that of `pathGraph 6`),
   proving that Conjecture 1.3 cannot follow from Schur-concavity alone, while our
   `conjecture1_3_trees_vn` still proves `graphVNEntropy doubleStar6 < graphVNEntropy (pathGraph 6)`.
3. `nonvac_C4_unicyclic`: the 4-cycle `cycle4` is connected and unicyclic (`m = 4`), so
   `cor_unicyclic_star_min` gives `graphRenyiEntropy alpha (starGraph 4) < graphRenyiEntropy alpha cycle4`
   for EVERY `alpha > 0`.
4. `nonvac_Pin67_phase_transition`: the `n = 13` pineapple `pineappleGraph 6 7` strictly BEATS
   `starGraph 13` for all sufficiently small `alpha > 0`, YET is strictly BEATEN by `starGraph 13`
   for all `alpha >= 2` and at `alpha = ∞`.
5. `nonvac_K23_addEdge_decrease`: Dairyko et al. Proposition 4.1 witness
   `graphVNEntropy (addEdgeGraph k23Graph 0 1) < graphVNEntropy k23Graph`.
-/

namespace DairykoEntropy

open scoped BigOperators Matrix
open Matrix SimpleGraph Finset

/-! ## Control 1: `K_{1, 3}` vs `P_4` (`n = 4` Trees) -/

lemma not_iso_path4_star4 : ¬Nonempty (pathGraph 4 ≃g starGraph 4) := by
  rintro ⟨e⟩
  have hdeg : (pathGraph 4).degree (e.symm 0) = (starGraph 4).degree 0 := e.symm.degree_eq 0
  have hS : (starGraph 4).degree 0 = 3 := by decide
  have hP : ∀ v : Fin 4, (pathGraph 4).degree v ≤ 2 := by
    intro v; fin_cases v <;> decide
  have := hP (e.symm 0)
  omega

theorem nonvac_K13_vs_P4 :
    (∀ α : ℝ, 0 < α → α ≤ 2 → graphRenyiEntropy α (starGraph 4) < graphRenyiEntropy α (pathGraph 4)) ∧
    (∀ k : ℕ, 2 ≤ k → graphRenyiEntropy (k : ℝ) (starGraph 4) < graphRenyiEntropy (k : ℝ) (pathGraph 4)) ∧
    graphMinEntropy (by omega) (starGraph 4) < graphMinEntropy (by omega) (pathGraph 4) := by
  have hT := pathGraph_isTree (by omega : 0 < 4)
  have hmain := main_conjecture1_3_trees (by omega : 3 ≤ 4) (pathGraph 4) hT
  exact ⟨fun α h0 h2 => (hmain.1 α h0 h2).1.2.mpr not_iso_path4_star4,
         fun k hk => (hmain.2.1 k hk).1.2.mpr not_iso_path4_star4,
         hmain.2.2.1.2.mpr not_iso_path4_star4⟩

/-! ## Control 2: Double Star `S_{2, 2}` vs `P_6` (Majorization Failure Witness) -/

/-- Double star `S_{2, 2}` on `Fin 6`: centers `0` and `1` joined by an edge, leaves `{2, 3}`
attached to `0`, and leaves `{4, 5}` attached to `1`. -/
def doubleStar6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨
    (v = 1 ∧ (u = 4 ∨ u = 5))
  symm := ⟨fun _ _ h => by
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel doubleStar6.Adj := by
  intro u v; unfold doubleStar6; infer_instance

lemma doubleStar6_isTree : doubleStar6.IsTree := by
  have hconn : doubleStar6.Connected := by
    have h0 : ∀ v : Fin 6, doubleStar6.Reachable 0 v := by
      intro v; fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact (by decide : doubleStar6.Adj 0 1).reachable
      · exact (by decide : doubleStar6.Adj 0 2).reachable
      · exact (by decide : doubleStar6.Adj 0 3).reachable
      · exact (by decide : doubleStar6.Adj 0 1).reachable.trans (by decide : doubleStar6.Adj 1 4).reachable
      · exact (by decide : doubleStar6.Adj 0 1).reachable.trans (by decide : doubleStar6.Adj 1 5).reachable
    exact SimpleGraph.Connected.mk fun u v => (h0 u).symm.trans (h0 v)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  change doubleStar6.edgeFinset.card + 1 = Fintype.card (Fin 6)
  decide

/-- **Majorization-Incomparability Witness (`S_{2, 2}` vs `P_6`)**:
1. `doubleStar6` is a tree on `Fin 6`, not isomorphic to `pathGraph 6`, with strictly smaller
   von Neumann entropy (`graphVNEntropy doubleStar6 < graphVNEntropy (pathGraph 6)`).
2. Yet their Laplacian spectra are **majorization-incomparable**:
   - At index `0`: `lapEig (pathGraph 6) 0 < lapEig doubleStar6 0`;
   - At partial sum `4`: `∑ i : Fin 4, lapEig doubleStar6 ⟨i.1, _⟩ < ∑ i : Fin 4, lapEig (pathGraph 6) ⟨i.1, _⟩`
     (since `lapEig (pathGraph 6) 4 < lapEig doubleStar6 4` and both positive spectra sum to `10`). -/
theorem nonvac_doubleStar_majorization_incomparable :
    doubleStar6.IsTree ∧
    graphVNEntropy doubleStar6 < graphVNEntropy (pathGraph 6) ∧
    lapEig (pathGraph 6) 0 < lapEig doubleStar6 0 ∧
    (∑ i : Fin 4, lapEig doubleStar6 ⟨i.1, by omega⟩) <
      ∑ i : Fin 4, lapEig (pathGraph 6) ⟨i.1, by omega⟩ := by
  have hT := doubleStar6_isTree
  have hnot_path : ¬Nonempty (doubleStar6 ≃g pathGraph 6) := by
    intro h
    have hle := (isTree_path_iff_deg_le_two (by omega) doubleStar6 hT).mp h 0
    have hd0 : doubleStar6.degree 0 = 3 := by decide
    omega
  have hvn : graphVNEntropy doubleStar6 < graphVNEntropy (pathGraph 6) :=
    (conjecture1_3_trees_vn (by omega) doubleStar6 hT).2.2.mpr hnot_path
  -- Bound 1: lapEig (pathGraph 6) 0 < 4 <= lapEig doubleStar6 0!
  have h0_lt : lapEig (pathGraph 6) 0 < lapEig doubleStar6 0 := by
    have hP : lapEig (pathGraph 6) 0 < 4 := lapEig_pathGraph_lt_four (by omega)
    have hS : (4 : ℝ) ≤ lapEig doubleStar6 0 := by
      have hd0 : doubleStar6.degree 0 = 3 := by decide
      have hgm := grone_merris_deg_add_one (by omega) doubleStar6 0 (by omega)
      rw [hd0] at hgm; norm_num at hgm; exact hgm
    linarith
  -- Bound 2: lapEig (pathGraph 6) 4 <= 13/45 < 1/3 <= lapEig doubleStar6 4!
  -- Helper: Rayleigh characterization of the second-smallest eigenvalue lapEig G 4 on Fin 6
  have hP4_le : lapEig (pathGraph 6) 4 ≤ 13 / 45 := by
    -- Test vector v = ![5, 4, 2, -2, -4, -5] orthogonal to 1: ‖v‖^2 = 90, v^T L(P_6) v = 26!
    set G := pathGraph 6
    set hL := G.isHermitian_lapMatrix (R := ℝ)
    set U : Matrix (Fin 6) (Fin 6) ℝ := (hL.eigenvectorUnitary : Matrix (Fin 6) (Fin 6) ℝ)
    have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
    have hUt_eq : star U = Uᵀ := by simp [Matrix.star_eq_conjTranspose]
    have hL_eq : G.lapMatrix ℝ = U * Matrix.diagonal hL.eigenvalues * Uᵀ := by
      rw [← hUt_eq]
      simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hL.spectral_theorem
    let v : Fin 6 → ℝ := ![5, 4, 2, -2, -4, -5]
    let c : Fin 6 → ℝ := Uᵀ *ᵥ v
    have hcc : dotProduct c c = dotProduct v v := by
      dsimp only [c]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        ← hUt_eq, hUUstar, Matrix.one_mulVec]
    have hvv : dotProduct v v = 90 := by simp [dotProduct, v, Fin.sum_univ_six]; norm_num
    have hquad_spec : dotProduct v (G.lapMatrix ℝ *ᵥ v) = ∑ i : Fin 6, hL.eigenvalues i * (c i) ^ 2 := by
      conv_lhs => rw [hL_eq]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [c, dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hquad_val : dotProduct v (G.lapMatrix ℝ *ᵥ v) = 26 := by
      have h2 := two_mul_quad_lapMatrix G v
      have hsum : (∑ u : Fin 6, ∑ w : Fin 6, if G.Adj u w then (v u - v w) ^ 2 else 0) = 52 := by
        simp [Fin.sum_univ_six, G, pathGraph, v]; norm_num
      linarith
    -- Every eigenvalue of L(P_6) except the unique 0 eigenvalue (at lapEigEquiv 6 5) is >= lapEig G 4!
    -- And the 0-eigenvector is constant (since P_6 is connected), so c (lapEigEquiv 6 5) = 0 since sum v = 0!
    set j₅ := lapEigEquiv 6 5
    have heig5 : hL.eigenvalues j₅ = 0 := by
      have h := (lapEig_eq_eigenvalues_comp G 5).symm
      rw [h]; exact lapEig_last_eq_zero (by omega) G
    have hconst5 : ∀ a b : Fin 6, (hL.eigenvectorBasis j₅).ofLp a = (hL.eigenvectorBasis j₅).ofLp b := by
      let u5 : Fin 6 → ℝ := ⇑(hL.eigenvectorBasis j₅)
      have hLu5 : G.lapMatrix ℝ *ᵥ u5 = 0 := by
        have h := hL.mulVec_eigenvectorBasis j₅
        rw [heig5, zero_smul] at h; exact h
      have hquad0 : ∑ a : Fin 6, ∑ b : Fin 6, (if G.Adj a b then (u5 a - u5 b) ^ 2 else 0) = 0 := by
        rw [← two_mul_quad_lapMatrix G u5, hLu5, dotProduct_zero, mul_zero]
      have hadj_eq : ∀ a b : Fin 6, G.Adj a b → u5 a = u5 b := by
        intro a b hab
        have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          Finset.sum_nonneg fun j _ => by split_ifs <;> [exact sq_nonneg _; exact le_refl 0])).mp
          hquad0 a (Finset.mem_univ a)
        have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
          split_ifs <;> [exact sq_nonneg _; exact le_refl 0])).mp houter b (Finset.mem_univ b)
        rw [ite_eq_left hab] at hinner
        linarith [sq_eq_zero_iff.mp hinner]
      intro a b
      obtain ⟨w⟩ := (pathGraph_connected (by omega : 0 < 6)) a b
      induction w with
      | nil => rfl
      | @cons p q r hpq _ ih => exact (hadj_eq p q hpq).trans ih
    have hc5 : c j₅ = 0 := by
      have h1 : c j₅ = dotProduct (⇑(hL.eigenvectorBasis j₅)) v := by
        dsimp only [c]; rw [Matrix.mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
      rw [h1, dotProduct]
      have hconst : ∀ j : Fin 6, (hL.eigenvectorBasis j₅).ofLp j = (hL.eigenvectorBasis j₅).ofLp 0 :=
        fun j => hconst5 j 0
      simp_rw [hconst, ← Finset.mul_sum]
      have hsumv : ∑ j : Fin 6, v j = 0 := by simp [v, Fin.sum_univ_six]
      rw [hsumv, mul_zero]
    have hge_lb : lapEig G 4 * dotProduct c c ≤ ∑ i : Fin 6, hL.eigenvalues i * (c i) ^ 2 := by
      have hcc_sum : dotProduct c c = ∑ i : Fin 6, (c i) ^ 2 := by simp [dotProduct, sq]
      rw [hcc_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = j₅
      · subst hi; rw [hc5]; simp
      · have hle : lapEig G 4 ≤ hL.eigenvalues i := by
          set idx := (lapEigEquiv 6).symm i
          have hne5 : idx ≠ 5 := fun h => hi (by dsimp [j₅]; rw [← h, Equiv.apply_symm_apply])
          have hle4 : idx ≤ 4 := by
            change idx.1 ≤ 4
            have hne5' : idx.1 ≠ 5 := fun h => hne5 (Fin.ext h)
            have := idx.isLt; omega
          have heq := lapEig_eq_eigenvalues_comp G idx
          rw [Equiv.apply_symm_apply] at heq
          rw [← heq]
          exact hL.eigenvalues₀_antitone hle4
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    rw [hcc, hvv] at hge_lb
    rw [← hquad_spec, hquad_val] at hge_lb
    linarith
  have hS4_ge : (1 : ℝ) / 3 ≤ lapEig doubleStar6 4 := by
    set G := doubleStar6
    set hL := G.isHermitian_lapMatrix (R := ℝ)
    set j₄ := lapEigEquiv 6 4
    have heig4 : hL.eigenvalues j₄ = lapEig G 4 := (lapEig_eq_eigenvalues_comp G 4).symm
    let x : Fin 6 → ℝ := ⇑(hL.eigenvectorBasis j₄)
    have hnorm1 : dotProduct x x = 1 := by
      have h := hL.eigenvectorBasis.orthonormal.1 j₄
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
      simpa [x, dotProduct, sq, Real.norm_eq_abs, sq_abs] using h
    have hLx : G.lapMatrix ℝ *ᵥ x = lapEig G 4 • x := by
      rw [← heig4]; exact hL.mulVec_eigenvectorBasis j₄
    have hquad : dotProduct x (G.lapMatrix ℝ *ᵥ x) = lapEig G 4 := by
      rw [hLx, dotProduct_smul, smul_eq_mul, hnorm1, mul_one]
    have hsumx : ∑ i : Fin 6, x i = 0 := by
      have h1L : ∑ i : Fin 6, (G.lapMatrix ℝ *ᵥ x) i = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul]
        have hcol0 : ∑ i : Fin 6, G.lapMatrix ℝ i j = 0 := by
          simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hsum_adj : ∑ i : Fin 6, (if G.Adj i j then (1 : ℝ) else 0) = (G.degree j : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            have hf : Finset.univ.filter (fun i => G.Adj i j) = G.neighborFinset j := by
              ext i; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
            rw [hf]
          rw [hsum_adj, sub_self]
        rw [hcol0, zero_mul]
      rw [hLx] at h1L
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1L
      have hpos4 : 0 < lapEig G 4 :=
        lapEig_pos_of_connected G hT.connected ⟨4, by omega⟩
      exact (mul_eq_zero.mp h1L).resolve_left (ne_of_gt hpos4)
    have hquad_exp : dotProduct x (G.lapMatrix ℝ *ᵥ x) =
        (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 1 - x 4) ^ 2 + (x 1 - x 5) ^ 2 := by
      have h2 := two_mul_quad_lapMatrix G x
      have hsum : (∑ u : Fin 6, ∑ w : Fin 6, if G.Adj u w then (x u - x w) ^ 2 else 0) =
          2 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 1 - x 4) ^ 2 + (x 1 - x 5) ^ 2) := by
        simp [Fin.sum_univ_six, G, doubleStar6]
        ring
      linarith
    simp only [Fin.sum_univ_six] at hsumx
    have hnorm_exp : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_six, sq] using hnorm1
    have hsos : 3 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 1 - x 4) ^ 2 + (x 1 - x 5) ^ 2) -
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) =
        6 * (x 0 + x 1) ^ 2 + (1 / 2) * ((x 2 + x 3 - x 4 - x 5) - 3 * (x 0 - x 1)) ^ 2 +
        (x 0 - x 1) ^ 2 + (x 2 - x 3) ^ 2 + (x 4 - x 5) ^ 2 +
        (1 / 2) * (x 0 + x 1 + x 2 + x 3 + x 4 + x 5) ^ 2 -
        4 * (x 0 + x 1) * (x 0 + x 1 + x 2 + x 3 + x 4 + x 5) := by ring
    rw [hsumx] at hsos
    have hge0 : 0 ≤ 3 * dotProduct x (G.lapMatrix ℝ *ᵥ x) - 1 := by
      rw [hquad_exp, ← hnorm_exp, hsos]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg ((x 2 + x 3 - x 4 - x 5) - 3 * (x 0 - x 1)),
        sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 3), sq_nonneg (x 4 - x 5)]
    linarith
  have hsum_eq : ∑ i : Fin 6, lapEig doubleStar6 i = ∑ i : Fin 6, lapEig (pathGraph 6) i := by
    rw [sum_lapEig_eq_two_mul_edges doubleStar6, sum_lapEig_eq_two_mul_edges (pathGraph 6)]
    have h1 := hT.card_edgeFinset
    have h2 := (pathGraph_isTree (by omega : 0 < 6)).card_edgeFinset
    have : doubleStar6.edgeFinset.card = (pathGraph 6).edgeFinset.card := by omega
    rw [this]
  have hzeroS : lapEig doubleStar6 5 = 0 := lapEig_last_eq_zero (by omega) doubleStar6
  have hzeroP : lapEig (pathGraph 6) 5 = 0 := lapEig_last_eq_zero (by omega) (pathGraph 6)
  have hpart4 : (∑ i : Fin 4, lapEig doubleStar6 ⟨i.1, by omega⟩) <
      ∑ i : Fin 4, lapEig (pathGraph 6) ⟨i.1, by omega⟩ := by
    simp only [Fin.sum_univ_six, hzeroS, hzeroP, add_zero] at hsum_eq
    simp only [Fin.sum_univ_four]
    change lapEig doubleStar6 0 + lapEig doubleStar6 1 + lapEig doubleStar6 2 + lapEig doubleStar6 3 <
      lapEig (pathGraph 6) 0 + lapEig (pathGraph 6) 1 + lapEig (pathGraph 6) 2 + lapEig (pathGraph 6) 3
    linarith
  exact ⟨hT, hvn, h0_lt, hpart4⟩

/-! ## Control 3: Unicyclic 4-Cycle `C_4` Beats `K_{1, 3}` for ALL `alpha > 0` -/

/-- Cycle graph `C_4` on `Fin 4`. -/
def cycle4 : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel cycle4.Adj := by intro u v; unfold cycle4; infer_instance

theorem nonvac_C4_unicyclic :
    ∀ α : ℝ, 0 < α → graphRenyiEntropy α (starGraph 4) < graphRenyiEntropy α cycle4 := by
  have hconn : cycle4.Connected := by
    have h0 : ∀ v : Fin 4, cycle4.Reachable 0 v := by
      intro v; fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact (by decide : cycle4.Adj 0 1).reachable
      · exact (by decide : cycle4.Adj 0 1).reachable.trans (by decide : cycle4.Adj 1 2).reachable
      · exact (by decide : cycle4.Adj 0 3).reachable
    exact SimpleGraph.Connected.mk fun u v => (h0 u).symm.trans (h0 v)
  have hm : cycle4.edgeFinset.card = 4 := by decide
  exact fun α hα => cor_unicyclic_star_min (by omega) hα cycle4 hconn hm

/-! ## Control 4: `Pin(6, 7)` Phase Transition Across `alpha = 1` vs `alpha >= 2` -/

theorem nonvac_Pin67_phase_transition :
    (∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ →
      graphRenyiEntropy α (pineappleGraph 6 7) < graphRenyiEntropy α (starGraph 13)) ∧
    (∀ α : ℝ, 2 ≤ α →
      graphRenyiEntropy α (starGraph 13) < graphRenyiEntropy α (pineappleGraph 6 7)) ∧
    graphMinEntropy (by omega) (starGraph 13) < graphMinEntropy (by omega) (pineappleGraph 6 7) := by
  have hconn := pineappleGraph_connected (k := 6) (r := 7) (by omega)
  have hnot_star : ¬Nonempty (pineappleGraph 6 7 ≃g starGraph 13) := by
    rintro ⟨e⟩
    have hm1 := pineappleGraph_card_edgeFinset (k := 6) (r := 7) (by omega)
    have hm2 := starGraph_card_edgeFinset (n := 13) (by omega)
    have heq := card_edgeFinset_eq_of_iso e
    omega
  refine ⟨pineapple_n13_counterexamples.1, fun α hα => ?_, ?_⟩
  · have h := theorem3_conjecture3_3_ge_two (by omega : 3 ≤ 6 + 7) hα (pineappleGraph 6 7) hconn
    exact lt_of_le_of_ne h.1 fun heq => hnot_star (h.2.mp heq.symm)
  · have h := graphMinEntropy_ge_star (by omega : 2 ≤ 6 + 7) (pineappleGraph 6 7) hconn
    exact lt_of_le_of_ne h.1 fun heq => hnot_star (h.2.mp heq.symm)

/-! ## Control 5: Dairyko et al. Proposition 4.1 (`K_{2, 3} + e`) -/

theorem nonvac_K23_addEdge_decrease :
    graphVNEntropy (addEdgeGraph k23Graph 0 1) < graphVNEntropy k23Graph :=
  proposition4_1_K23_addEdge

end DairykoEntropy
