module

public import DairykoEntropy.StieltjesMaster

@[expose] public section

/-!
# Theorem 5: Exact Sherman-Morrison Rank-One Stieltjes Update Formulas & Proposition 4.1

Formalizes Theorem 5 of the audited Dairyko et al. (2017) resolution:
Adding a non-edge `e = {u, v} ∉ E(G)` updates the combinatorial Laplacian by the PSD rank-one
perturbation `L(G + e) = L(G) + b_e b_e^T` (`b_e = e_u - e_v`). Defining the `t`-regularized
effective resistance
`R_e(t) = sum_i <v_i, b_e>^2 / (t + mu_i(G))` (retaining zero eigenvalues, covering internal
edges and bridges uniformly), we prove:

1. `lapMatrix_addEdge`: `L(G + e) = L(G) + vecMulVec b_e b_e`.
2. `matrix_determinant_lemma_addEdge`:
   `det (t • 1 + L(G + e)) = det (t • 1 + L(G)) * (1 + R_e(t))` for all `t > 0`,
   and equivalently `prod_i (t + lapEig (G + e) i) = (prod_i (t + lapEig G i)) * (1 + R_e(t))`.
3. `regEffRes_bounds`: `0 <= 2 / t - R_e(t) <= (d_u + d_v) / t^2`, strict whenever `d_u + d_v > 0`.
4. **Theorem 5 Exact Rank-One Stieltjes Identities**:
   - `theorem5_rankOne_lt_one` (`0 < alpha < 1`):
     `sum mu_i(G+e)^alpha - sum mu_i(G)^alpha = (alpha sin(pi alpha) / pi) * int_{Ioi 0} t^(alpha-1) log(1 + R_e(t))`;
   - `theorem5_rankOne_holevo_one` (`alpha = 1`, Exact Holevo deficit formula):
     `S(G + e) = (m / (m + 1)) * S(G) + binaryEntropy (1 / (m + 1)) - I_e / ((2m + 2) * log 2)`;
   - `theorem5_rankOne_gt_one` (`1 < alpha < 2`):
     `sum mu_i(G+e)^alpha - sum mu_i(G)^alpha = 2^alpha + (alpha sin(pi (alpha - 1)) / pi) * int_{Ioi 0} t^(alpha-1) log((1 + 2/t)/(1 + R_e(t)))`.
5. `proposition4_1_K23_addEdge`: concrete verification of Dairyko et al. Proposition 4.1
   showing `graphVNEntropy (K_{2, 3} + e) < graphVNEntropy K_{2, 3}`.
-/

namespace DairykoEntropy

open scoped BigOperators Matrix Topology
open Matrix SimpleGraph Finset MeasureTheory Set Filter Real

/-! ## Section 1: Rank-One Laplacian Update and Matrix Determinant Lemma -/

/-- Graph obtained by adding a single edge `{u, v}` to `G`. -/
def addEdgeGraph {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Incidence vector `b_e = e_u - e_v` for an edge `{u, v}`. -/
def edgeVec {n : ℕ} (u v : Fin n) : Fin n → ℝ :=
  Pi.single u 1 - Pi.single v 1

lemma addEdgeGraph_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v)
    (a b : Fin n) :
    (addEdgeGraph G u v).Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp only [addEdgeGraph, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h1 | h2, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩

lemma lapMatrix_addEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] :
    (addEdgeGraph G u v).lapMatrix ℝ = G.lapMatrix ℝ + Matrix.vecMulVec (edgeVec u v) (edgeVec u v) := by
  have hadj := addEdgeGraph_adj_iff G huv
  have hdeg : ∀ w : Fin n, (addEdgeGraph G u v).degree w = G.degree w + (if w = u ∨ w = v then 1 else 0) := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hwu : w = u
    · subst hwu
      have hnb : (addEdgeGraph G w v).neighborFinset w = insert v (G.neighborFinset w) := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hadj]
        constructor
        · rintro (h | ⟨_, rfl⟩ | ⟨h1, _⟩)
          · exact Or.inr h
          · exact Or.inl rfl
          · exact absurd h1 huv
        · rintro (rfl | h)
          · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
          · exact Or.inl h
      rw [hnb, Finset.card_insert_of_notMem (by simp [hnot])]; simp
    · by_cases hwv : w = v
      · subst hwv
        have hnb : (addEdgeGraph G u w).neighborFinset w = insert u (G.neighborFinset w) := by
          ext z
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hadj]
          constructor
          · rintro (h | ⟨h1, _⟩ | ⟨_, rfl⟩)
            · exact Or.inr h
            · exact absurd h1.symm huv
            · exact Or.inl rfl
          · rintro (rfl | h)
            · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
            · exact Or.inl h
        rw [hnb, Finset.card_insert_of_notMem (by simp [SimpleGraph.adj_comm, hnot])]; simp
      · have hnb : (addEdgeGraph G u v).neighborFinset w = G.neighborFinset w := by
          ext z; simp only [SimpleGraph.mem_neighborFinset, hadj, hwu, hwv, false_and, or_false]
        rw [hnb]; simp [hwu, hwv]
  ext a b
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, edgeVec, Pi.sub_apply, Pi.single_apply,
    SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero, hdeg]
    by_cases hau : a = u
    · subst hau; simp [huv]
    · by_cases hav : a = v
      · subst hav; simp [huv.symm]
      · simp [hau, hav]
  · simp only [hab, ↓reduceIte, zero_sub]
    by_cases h1 : a = u ∧ b = v
    · rcases h1 with ⟨rfl, rfl⟩
      have hadj' : (addEdgeGraph G a b).Adj a b := (hadj a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      simp [hadj', hnot, huv, huv.symm]
    · by_cases h2 : a = v ∧ b = u
      · rcases h2 with ⟨rfl, rfl⟩
        have hadj' : (addEdgeGraph G b a).Adj a b := (hadj a b).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        have hnot' : ¬G.Adj a b := fun h => hnot h.symm
        simp [hadj', hnot', huv, huv.symm]
      · have hiff : (addEdgeGraph G u v).Adj a b ↔ G.Adj a b := by
          rw [hadj]; tauto
        have hprod0 : ((if a = u then (1 : ℝ) else 0) - if a = v then 1 else 0) *
            ((if b = u then (1 : ℝ) else 0) - if b = v then 1 else 0) = 0 := by
          by_cases hau : a = u
          · have hbv : b ≠ v := fun hb => h1 ⟨hau, hb⟩
            have hbu : b ≠ u := fun hb => hab (hau.trans hb.symm)
            simp [hau, hbu, hbv]
          · by_cases hav : a = v
            · have hbu : b ≠ u := fun hb => h2 ⟨hav, hb⟩
              have hbv : b ≠ v := fun hb => hab (hav.trans hb.symm)
              simp [hav, hbu, hbv]
            · simp [hau, hav]
        rw [hprod0, add_zero]
        by_cases hG : G.Adj a b
        · simp [hG, hiff.mpr hG]
        · simp [hG, mt hiff.mp hG]

lemma card_edgeFinset_addEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] :
    (addEdgeGraph G u v).edgeFinset.card = G.edgeFinset.card + 1 := by
  have hedge : (addEdgeGraph G u v).edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, addEdgeGraph_adj_iff G huv, Sym2.eq_iff]
      tauto
  rw [hedge, Finset.card_insert_of_notMem (by simp [hnot])]

/-- Real Laplacian Hermiticity helper (atomic proof term for Comparator stability). -/
theorem regEffRes_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsHermitian :=
  G.isHermitian_lapMatrix (R := ℝ)

/-- `t`-regularized effective resistance `R_e(t) = b_e^T (t I + L(G))⁻¹ b_e` in the
orthonormal eigenbasis of `L(G)`. -/
noncomputable def regEffRes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (t : ℝ) : ℝ :=
  let hL := regEffRes_isHermitian G
  ∑ i : Fin n, (dotProduct (⇑(hL.eigenvectorBasis i)) (edgeVec u v)) ^ 2 / (t + hL.eigenvalues i)

lemma regEffRes_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) {t : ℝ} (ht : 0 < t) :
    0 ≤ regEffRes G u v t := by
  unfold regEffRes
  refine Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) ?_
  linarith [(G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg i]

/-- Spectral sum identities for `edgeVec u v` in the eigenbasis of `L(G)`:
`sum c_i^2 = 2` (for `u ≠ v`) and `sum c_i^2 * mu_i = d_u + d_v` (for `¬G.Adj u v`). -/
lemma edgeVec_spectral_moments {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v) :
    let hL := G.isHermitian_lapMatrix (R := ℝ)
    let c : Fin n → ℝ := fun i => dotProduct (⇑(hL.eigenvectorBasis i)) (edgeVec u v)
    (∑ i : Fin n, (c i) ^ 2 = 2) ∧
    (∑ i : Fin n, (c i) ^ 2 * hL.eigenvalues i = (G.degree u : ℝ) + (G.degree v : ℝ)) := by
  set hL := G.isHermitian_lapMatrix (R := ℝ)
  set U : Matrix (Fin n) (Fin n) ℝ := (hL.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hUt_eq : star U = Uᵀ := by simp [Matrix.star_eq_conjTranspose]
  set b := edgeVec u v
  set c : Fin n → ℝ := fun i => dotProduct (⇑(hL.eigenvectorBasis i)) b
  have hc_eq : c = Uᵀ *ᵥ b := by
    ext i; dsimp [c]; rw [Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  have hbb : dotProduct b b = 2 := by
    simp only [b, edgeVec, dotProduct, Pi.sub_apply, Pi.single_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase u).erase v,
        ((if x = u then (1 : ℝ) else 0) - if x = v then 1 else 0) *
        ((if x = u then 1 else 0) - if x = v then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have h1 : x ≠ v := (Finset.mem_erase.mp hx).1
      have h2 : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [h1, h2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, huv, huv.symm, sub_zero, zero_sub, mul_one, mul_neg, neg_neg]
    ring
  have hcc : ∑ i : Fin n, (c i) ^ 2 = 2 := by
    have h1 : ∑ i : Fin n, (c i) ^ 2 = dotProduct c c := by simp [dotProduct, sq]
    rw [h1, hc_eq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      ← hUt_eq, hUUstar, Matrix.one_mulVec, hbb]
  have hL_eq : G.lapMatrix ℝ = U * Matrix.diagonal hL.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hL.spectral_theorem
  have hquad : ∑ i : Fin n, (c i) ^ 2 * hL.eigenvalues i = dotProduct b (G.lapMatrix ℝ *ᵥ b) := by
    conv_rhs => rw [hL_eq]
    rw [hUt_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hc_eq,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hc_eq]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hbLb : dotProduct b (G.lapMatrix ℝ *ᵥ b) = (G.degree u : ℝ) + (G.degree v : ℝ) := by
    have hmul : ∀ w : Fin n, (G.lapMatrix ℝ *ᵥ b) w = G.lapMatrix ℝ w u - G.lapMatrix ℝ w v := by
      intro w
      simp only [Matrix.mulVec, dotProduct, b, edgeVec, Pi.sub_apply, Pi.single_apply, mul_sub]
      rw [Finset.sum_sub_distrib]; simp
    rw [dotProduct]
    simp_rw [hmul]
    simp only [b, edgeVec, Pi.sub_apply, Pi.single_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase u).erase v,
        ((if x = u then (1 : ℝ) else 0) - if x = v then 1 else 0) *
        (G.lapMatrix ℝ x u - G.lapMatrix ℝ x v) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have h1 : x ≠ v := (Finset.mem_erase.mp hx).1
      have h2 : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [h1, h2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, huv, huv.symm, sub_zero, zero_sub, one_mul, neg_one_mul]
    have hLuu : G.lapMatrix ℝ u u = (G.degree u : ℝ) := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    have hLvv : G.lapMatrix ℝ v v = (G.degree v : ℝ) := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    have hLuv : G.lapMatrix ℝ u v = 0 := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, huv, hnot]
    have hLvu : G.lapMatrix ℝ v u = 0 := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, huv.symm,
        SimpleGraph.adj_comm, hnot]
    rw [hLuu, hLvv, hLuv, hLvu]; ring
  exact ⟨hcc, hquad.trans hbLb⟩

/-- Exact bound `R_e(t) <= 2 / t` (strict whenever `d_u + d_v > 0`) and `O(1/t^2)` asymptotic
decay `0 <= 2 / t - R_e(t) <= (d_u + d_v) / t^2`. -/
lemma regEffRes_bounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v) {t : ℝ} (ht : 0 < t) :
    0 ≤ 2 / t - regEffRes G u v t ∧
    2 / t - regEffRes G u v t ≤ ((G.degree u : ℝ) + (G.degree v : ℝ)) / t ^ 2 ∧
    (0 < G.degree u + G.degree v → regEffRes G u v t < 2 / t) := by
  set hL := G.isHermitian_lapMatrix (R := ℝ)
  set c : Fin n → ℝ := fun i => dotProduct (⇑(hL.eigenvectorBasis i)) (edgeVec u v)
  obtain ⟨hcc, hcmu⟩ := edgeVec_spectral_moments G huv hnot
  have hdiff : 2 / t - regEffRes G u v t =
      ∑ i : Fin n, (c i) ^ 2 * hL.eigenvalues i / (t * (t + hL.eigenvalues i)) := by
    unfold regEffRes
    have h2t : 2 / t = ∑ i : Fin n, (c i) ^ 2 / t := by rw [← Finset.sum_div, hcc]
    rw [h2t, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hti : 0 < t + hL.eigenvalues i := by linarith [(G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg i]
    field_simp [ne_of_gt ht, ne_of_gt hti]; ring
  have hnn : 0 ≤ 2 / t - regEffRes G u v t := by
    rw [hdiff]
    refine Finset.sum_nonneg fun i _ => ?_
    have hμ := (G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg i
    exact div_nonneg (mul_nonneg (sq_nonneg _) hμ) (mul_nonneg (le_of_lt ht) (by linarith))
  have hub : 2 / t - regEffRes G u v t ≤ ((G.degree u : ℝ) + (G.degree v : ℝ)) / t ^ 2 := by
    rw [hdiff, ← hcmu, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have hμ := (G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg i
    have hle : t ^ 2 ≤ t * (t + hL.eigenvalues i) := by nlinarith
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hμ) (sq_pos_of_pos ht) hle
  refine ⟨hnn, hub, fun hdeg_pos => ?_⟩
  have hpos_sum : 0 < ∑ i : Fin n, (c i) ^ 2 * hL.eigenvalues i := by
    rw [hcmu]; exact_mod_cast hdeg_pos
  have hex : ∃ i : Fin n, 0 < (c i) ^ 2 * hL.eigenvalues i := by
    by_contra h; push Not at h
    have : ∑ i : Fin n, (c i) ^ 2 * hL.eigenvalues i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  have hstrict : 0 < 2 / t - regEffRes G u v t := by
    rw [hdiff]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hμ := (G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg i
      exact div_nonneg (mul_nonneg (sq_nonneg _) hμ) (mul_nonneg (le_of_lt ht) (by linarith))
    · have hμ := (G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg i₀
      exact div_pos hi₀ (mul_pos ht (by linarith))
  linarith

/-- Determinant of `t • 1 + L(G)` equals `prod_i (t + lapEig G i)`. -/
lemma det_t_add_lapMatrix_eq_prod {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ) + G.lapMatrix ℝ).det =
      ∏ i : Fin n, (t + lapEig G i) := by
  set hL := G.isHermitian_lapMatrix (R := ℝ)
  set U : Matrix (Fin n) (Fin n) ℝ := (hL.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hUt_eq : star U = Uᵀ := by simp [Matrix.star_eq_conjTranspose]
  have hL_eq : G.lapMatrix ℝ = U * Matrix.diagonal hL.eigenvalues * Uᵀ := by
    rw [← hUt_eq]
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hL.spectral_theorem
  have hconj : t • (1 : Matrix (Fin n) (Fin n) ℝ) + G.lapMatrix ℝ =
      U * Matrix.diagonal (fun i => t + hL.eigenvalues i) * Uᵀ := by
    have h1 : t • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => t) * Uᵀ := by
      have hd : Matrix.diagonal (fun _ : Fin n => t) = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hUt_eq, hUUstar]
    conv_lhs => rw [hL_eq, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
  have hdetU : U.det * Uᵀ.det = 1 := by
    rw [← Matrix.det_mul, ← hUt_eq, hUUstar, Matrix.det_one]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul, Matrix.det_diagonal]
  simp_rw [lapEig_eq_eigenvalues_comp]
  exact (Equiv.prod_comp (lapEigEquiv n) (fun i => t + hL.eigenvalues i)).symm

/-- **Matrix Determinant Lemma for rank-one edge addition**:
`det (t • 1 + L(G + e)) = det (t • 1 + L(G)) * (1 + R_e(t))` for every `t > 0`. -/
theorem matrix_determinant_lemma_addEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] {t : ℝ} (ht : 0 < t) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ) + (addEdgeGraph G u v).lapMatrix ℝ).det =
      (t • (1 : Matrix (Fin n) (Fin n) ℝ) + G.lapMatrix ℝ).det * (1 + regEffRes G u v t) := by
  set hL := G.isHermitian_lapMatrix (R := ℝ)
  set U : Matrix (Fin n) (Fin n) ℝ := (hL.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hUt_eq : star U = Uᵀ := by simp [Matrix.star_eq_conjTranspose]
  have hL_eq : G.lapMatrix ℝ = U * Matrix.diagonal hL.eigenvalues * Uᵀ := by
    rw [← hUt_eq]
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hL.spectral_theorem
  set b := edgeVec u v
  set c : Fin n → ℝ := fun i => dotProduct (⇑(hL.eigenvectorBasis i)) b
  have hc_eq : c = Uᵀ *ᵥ b := by
    ext i; dsimp [c]; rw [Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => t + hL.eigenvalues i)
  set Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => (t + hL.eigenvalues i)⁻¹)
  have hD_mul_inv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (ne_of_gt (by linarith [(G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg i]))
    · rfl
  have hconj1 : t • (1 : Matrix (Fin n) (Fin n) ℝ) + G.lapMatrix ℝ = U * D * Uᵀ := by
    have h1 : t • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => t) * Uᵀ := by
      have hd : Matrix.diagonal (fun _ : Fin n => t) = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hUt_eq, hUUstar]
    conv_lhs => rw [hL_eq, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp [D, Matrix.diagonal_apply]; split_ifs <;> ring
  have hvec_conj : Matrix.vecMulVec b b = U * Matrix.vecMulVec c c * Uᵀ := by
    have hUb : U *ᵥ c = b := by
      rw [hc_eq, Matrix.mulVec_mulVec, ← hUt_eq, hUUstar, Matrix.one_mulVec]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hsum_sep : ∑ k : Fin n, (∑ l : Fin n, U i l * (c l * c k)) * U j k =
        (∑ l : Fin n, U i l * c l) * (∑ k : Fin n, U j k * c k) := by
      have hterm : ∀ k : Fin n, (∑ l : Fin n, U i l * (c l * c k)) * U j k =
          (∑ l : Fin n, U i l * c l) * (U j k * c k) := by
        intro k
        have h1 : ∑ l : Fin n, U i l * (c l * c k) = (∑ l : Fin n, U i l * c l) * c k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [h1]; ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hsum_sep]
    have hi : ∑ l : Fin n, U i l * c l = b i := congrFun hUb i
    have hj : ∑ k : Fin n, U j k * c k = b j := congrFun hUb j
    rw [hi, hj]
  have hdetU : U.det * Uᵀ.det = 1 := by
    rw [← Matrix.det_mul, ← hUt_eq, hUUstar, Matrix.det_one]
  let colM : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => (t + hL.eigenvalues i)⁻¹ * c i
  let rowM : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => c j
  have hrank1 : Dinv * Matrix.vecMulVec c c = colM * rowM := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp [colM, rowM, Matrix.mul_apply, Matrix.vecMulVec_apply]
    ring
  have hWA : (1 + colM * rowM).det = 1 + regEffRes G u v t := by
    rw [Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, colM, rowM, Matrix.of_apply]
    unfold regEffRes
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [c]; ring
  have hfactor : D + Matrix.vecMulVec c c = D * (1 + colM * rowM) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← hrank1, ← Matrix.mul_assoc, hD_mul_inv, Matrix.one_mul]
  rw [lapMatrix_addEdge G huv hnot, ← add_assoc, hconj1, hvec_conj, ← Matrix.add_mul,
    ← Matrix.mul_add, hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul, hWA]
  ring

/-- Spectral product form of Matrix Determinant Lemma:
`log (1 + R_e(t)) = sum_i (log (t + lapEig (G + e) i) - log (t + lapEig G i))`. -/
lemma log_one_add_regEffRes_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] {t : ℝ} (ht : 0 < t) :
    Real.log (1 + regEffRes G u v t) =
      ∑ i : Fin n, (Real.log (t + lapEig (addEdgeGraph G u v) i) - Real.log (t + lapEig G i)) := by
  have hmdl := matrix_determinant_lemma_addEdge G huv hnot ht
  rw [det_t_add_lapMatrix_eq_prod (addEdgeGraph G u v) t, det_t_add_lapMatrix_eq_prod G t] at hmdl
  have h1 : 0 < ∏ i : Fin n, (t + lapEig G i) :=
    Finset.prod_pos fun i _ => by linarith [lapEig_nonneg G i]
  have h2 : 0 < 1 + regEffRes G u v t := by linarith [regEffRes_nonneg G u v ht]
  have hlog := congrArg Real.log hmdl
  rw [Real.log_mul (ne_of_gt h1) (ne_of_gt h2),
    Real.log_prod (fun i _ => ne_of_gt (by linarith [lapEig_nonneg (addEdgeGraph G u v) i])),
    Real.log_prod (fun i _ => ne_of_gt (by linarith [lapEig_nonneg G i]))] at hlog
  rw [Finset.sum_sub_distrib]
  linarith

/-! ## Section 2: Integrability, Continuity, and Boundary Limits -/

/-- Integrability of `t^(alpha - 1) * log(1 + 2 / t)` on `(0, 1]` for EVERY `alpha > 0`. -/
lemma integrableOn_rpow_mul_log_one_add_div {α : ℝ} (hα0 : 0 < α) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.log (1 + 2 / t)) (Set.Ioc 0 1) volume := by
  set C := (2 / α) * (3 : ℝ) ^ (α / 2)
  have hdom : IntegrableOn (fun t : ℝ => C * t ^ (α / 2 - 1)) (Set.Ioc 0 1) volume := by
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (α / 2 - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi).const_mul C
  refine hdom.mono' ?_ ?_
  · exact ((measurable_id.pow_const (α - 1)).mul
      (Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_id)))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ⟨ht0, ht1⟩
    have hlog_nn : 0 ≤ Real.log (1 + 2 / t) := Real.log_nonneg (by have : 0 < 2 / t := div_pos two_pos ht0; linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) hlog_nn)]
    have hlog_le : Real.log (1 + 2 / t) ≤ (2 / α) * (1 + 2 / t) ^ (α / 2) := by
      have hy : 0 < 1 + 2 / t := by positivity
      have h1 : Real.log ((1 + 2 / t) ^ (α / 2)) ≤ (1 + 2 / t) ^ (α / 2) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (α / 2))]
      rw [Real.log_rpow hy] at h1
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos two_pos hα0))
      have hcancel : 2 / α * (α / 2 * Real.log (1 + 2 / t)) = Real.log (1 + 2 / t) := by
        field_simp [ne_of_gt hα0]
      linarith
    have hy_le : 1 + 2 / t ≤ 3 / t := by
      have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
      have : 3 / t = 1 / t + 2 / t := by ring
      linarith
    have hpow_le : (1 + 2 / t) ^ (α / 2) ≤ (3 : ℝ) ^ (α / 2) * t ^ (-(α / 2)) := by
      calc (1 + 2 / t) ^ (α / 2) ≤ (3 / t) ^ (α / 2) := Real.rpow_le_rpow (by positivity) hy_le (by linarith)
        _ = (3 : ℝ) ^ (α / 2) / t ^ (α / 2) := Real.div_rpow (by norm_num) (le_of_lt ht0) _
        _ = (3 : ℝ) ^ (α / 2) * t ^ (-(α / 2)) := by rw [Real.rpow_neg (le_of_lt ht0), div_eq_mul_inv]
    have hcomb : t ^ (α - 1) * ((2 / α) * ((3 : ℝ) ^ (α / 2) * t ^ (-(α / 2)))) = C * t ^ (α / 2 - 1) := by
      have hpow : t ^ (α - 1) * t ^ (-(α / 2)) = t ^ (α / 2 - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      calc t ^ (α - 1) * ((2 / α) * ((3 : ℝ) ^ (α / 2) * t ^ (-(α / 2))))
          = C * (t ^ (α - 1) * t ^ (-(α / 2))) := by dsimp [C]; ring
        _ = C * t ^ (α / 2 - 1) := by rw [hpow]
    calc t ^ (α - 1) * Real.log (1 + 2 / t)
        ≤ t ^ (α - 1) * ((2 / α) * (1 + 2 / t) ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg (le_of_lt ht0) _)
      _ ≤ t ^ (α - 1) * ((2 / α) * ((3 : ℝ) ^ (α / 2) * t ^ (-(α / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            (Real.rpow_nonneg (le_of_lt ht0) _)
      _ = C * t ^ (α / 2 - 1) := hcomb

/-- Boundary vanish: `t^alpha * log(1 + 2 / t) -> 0` as `t -> 0+` for every `alpha > 0`. -/
lemma tendsto_rpow_mul_log_one_add_div_zero {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun t : ℝ => t ^ α * Real.log (1 + 2 / t)) (𝓝[>] 0) (𝓝 0) := by
  set C := (2 / α) * (3 : ℝ) ^ (α / 2)
  have hzero : Tendsto (fun t : ℝ => C * t ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => C * t ^ (α / 2)) 0 :=
      continuousAt_const.mul (Real.continuous_rpow_const (by linarith)).continuousAt
    have h0 : C * (0 : ℝ) ^ (α / 2) = 0 := by rw [Real.zero_rpow (by linarith), mul_zero]
    have htend : Tendsto (fun t : ℝ => C * t ^ (α / 2)) (𝓝 0) (𝓝 0) := by
      simpa [h0] using hc.tendsto
    exact htend.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hlog_nn : 0 ≤ Real.log (1 + 2 / t) := Real.log_nonneg (by have : 0 < 2 / t := div_pos two_pos ht0; linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) hlog_nn)]
  have hlog_le : Real.log (1 + 2 / t) ≤ (2 / α) * (1 + 2 / t) ^ (α / 2) := by
    have hy : 0 < 1 + 2 / t := by positivity
    have h1 : Real.log ((1 + 2 / t) ^ (α / 2)) ≤ (1 + 2 / t) ^ (α / 2) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (α / 2))]
    rw [Real.log_rpow hy] at h1
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos two_pos hα0))
    have hcancel : 2 / α * (α / 2 * Real.log (1 + 2 / t)) = Real.log (1 + 2 / t) := by
      field_simp [ne_of_gt hα0]
    linarith
  have hy_le : 1 + 2 / t ≤ 3 / t := by
    have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr (le_of_lt ht1)
    have : 3 / t = 1 / t + 2 / t := by ring
    linarith
  have hpow_le : (1 + 2 / t) ^ (α / 2) ≤ (3 : ℝ) ^ (α / 2) * t ^ (-(α / 2)) := by
    calc (1 + 2 / t) ^ (α / 2) ≤ (3 / t) ^ (α / 2) := Real.rpow_le_rpow (by positivity) hy_le (by linarith)
      _ = (3 : ℝ) ^ (α / 2) / t ^ (α / 2) := Real.div_rpow (by norm_num) (le_of_lt ht0) _
      _ = (3 : ℝ) ^ (α / 2) * t ^ (-(α / 2)) := by rw [Real.rpow_neg (le_of_lt ht0), div_eq_mul_inv]
  have hcomb : t ^ α * ((2 / α) * ((3 : ℝ) ^ (α / 2) * t ^ (-(α / 2)))) = C * t ^ (α / 2) := by
    have hpow : t ^ α * t ^ (-(α / 2)) = t ^ (α / 2) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc t ^ α * ((2 / α) * ((3 : ℝ) ^ (α / 2) * t ^ (-(α / 2))))
        = C * (t ^ α * t ^ (-(α / 2))) := by dsimp [C]; ring
      _ = C * t ^ (α / 2) := by rw [hpow]
  calc t ^ α * Real.log (1 + 2 / t)
      ≤ t ^ α * ((2 / α) * (1 + 2 / t) ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg (le_of_lt ht0) _)
    _ ≤ t ^ α * ((2 / α) * ((3 : ℝ) ^ (α / 2) * t ^ (-(α / 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          (Real.rpow_nonneg (le_of_lt ht0) _)
    _ = C * t ^ (α / 2) := hcomb

/-- Helper: `log (1 + R_e(t))` is continuous on `(0, ∞)`. -/
lemma continuousOn_log_one_add_regEffRes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] :
    ContinuousOn (fun t : ℝ => Real.log (1 + regEffRes G u v t)) (Set.Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  have hsum_c : ContinuousAt (fun s : ℝ => ∑ i : Fin n,
      (Real.log (s + lapEig (addEdgeGraph G u v) i) - Real.log (s + lapEig G i))) t := by
    change Tendsto _ (𝓝 t) (𝓝 _)
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 : t + lapEig (addEdgeGraph G u v) i ≠ 0 := ne_of_gt (by linarith [lapEig_nonneg (addEdgeGraph G u v) i])
    have h2 : t + lapEig G i ≠ 0 := ne_of_gt (by linarith [lapEig_nonneg G i])
    have ha : ContinuousAt (fun s : ℝ => Real.log (s + lapEig (addEdgeGraph G u v) i)) t :=
      (continuousAt_id.add continuousAt_const).log h1
    have hb : ContinuousAt (fun s : ℝ => Real.log (s + lapEig G i)) t :=
      (continuousAt_id.add continuousAt_const).log h2
    exact (ha.sub hb).tendsto
  refine hsum_c.congr ?_
  filter_upwards [eventually_gt_nhds ht0] with s hs
  exact (log_one_add_regEffRes_eq_sum G huv hnot hs).symm

/-- Helper: exact `O(t^{-2})` bound on `0 <= log ((1 + 2 / t) / (1 + R_e(t))) <= (d_u + d_v) / t^2`
for `t > 0`, and `<= log (1 + 2 / t)` on `(0, 1]`. -/
lemma log_holevo_integrand_bounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v) {t : ℝ} (ht : 0 < t) :
    0 ≤ Real.log ((1 + 2 / t) / (1 + regEffRes G u v t)) ∧
    Real.log ((1 + 2 / t) / (1 + regEffRes G u v t)) ≤ Real.log (1 + 2 / t) ∧
    Real.log ((1 + 2 / t) / (1 + regEffRes G u v t)) ≤ ((G.degree u : ℝ) + (G.degree v : ℝ)) / t ^ 2 := by
  have hnn := regEffRes_nonneg G u v ht
  obtain ⟨hdiff_nn, hdiff_ub, _⟩ := regEffRes_bounds G huv hnot ht
  have h1R : 1 ≤ 1 + regEffRes G u v t := by linarith
  have h1R_pos : 0 < 1 + regEffRes G u v t := by linarith
  have h12_pos : 0 < 1 + 2 / t := by positivity
  refine ⟨Real.log_nonneg ((one_le_div h1R_pos).mpr (by linarith)), ?_, ?_⟩
  · exact Real.log_le_log (div_pos h12_pos h1R_pos) (div_le_self (le_of_lt h12_pos) h1R)
  · calc Real.log ((1 + 2 / t) / (1 + regEffRes G u v t))
        ≤ (1 + 2 / t) / (1 + regEffRes G u v t) - 1 := Real.log_le_sub_one_of_pos (div_pos h12_pos h1R_pos)
      _ = (2 / t - regEffRes G u v t) / (1 + regEffRes G u v t) := by
          field_simp [ne_of_gt h1R_pos]; ring
      _ ≤ 2 / t - regEffRes G u v t := div_le_self hdiff_nn h1R
      _ ≤ ((G.degree u : ℝ) + (G.degree v : ℝ)) / t ^ 2 := hdiff_ub

/-- Integrability of `t^(alpha - 1) * log(1 + R_e(t))` on `Ioi 0` for `0 < alpha < 1`. -/
lemma integrableOn_log_regEffRes_rpow {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.log (1 + regEffRes G u v t))
      (Set.Ioi 0) volume := by
  let f₁ : ℝ → ℝ := fun t => t ^ (α - 1) * Real.log (1 + regEffRes G u v t)
  have hmeas : AEStronglyMeasurable f₁ (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn f₁ (Set.Ioi 0) :=
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (ne_of_gt ht)).mul
        (continuousOn_log_one_add_regEffRes G huv hnot)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm,
    MeasureTheory.integrableOn_union]
  constructor
  · refine (integrableOn_rpow_mul_log_one_add_div hα0).mono'
      (hmeas.mono_measure (Measure.restrict_mono (fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) => ht.1) le_rfl)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ⟨ht0, _⟩
    have hnn := regEffRes_nonneg G u v ht0
    have hle := (regEffRes_bounds G huv hnot ht0).1
    have hlog_nn : 0 ≤ Real.log (1 + regEffRes G u v t) := Real.log_nonneg (by linarith)
    have hlog_ub : Real.log (1 + regEffRes G u v t) ≤ Real.log (1 + 2 / t) :=
      Real.log_le_log (by linarith) (by linarith)
    dsimp [f₁]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) hlog_nn)]
    exact mul_le_mul_of_nonneg_left hlog_ub (Real.rpow_nonneg (le_of_lt ht0) _)
  · refine ((integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) (by norm_num)).const_mul 2).mono'
      (hmeas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht1
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hnn := regEffRes_nonneg G u v ht0
    have hle := (regEffRes_bounds G huv hnot ht0).1
    have hlog_nn : 0 ≤ Real.log (1 + regEffRes G u v t) := Real.log_nonneg (by linarith)
    have hlog_ub : Real.log (1 + regEffRes G u v t) ≤ 2 / t := by
      calc Real.log (1 + regEffRes G u v t)
          ≤ Real.log (1 + 2 / t) := Real.log_le_log (by linarith) (by linarith)
        _ ≤ 2 / t := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / t)]
    dsimp [f₁]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) hlog_nn)]
    have hpow : 2 * t ^ (α - 2) = t ^ (α - 1) * (2 / t) := by
      rw [show α - 2 = (α - 1) - 1 by ring, Real.rpow_sub ht0, Real.rpow_one]; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hlog_ub (Real.rpow_nonneg (le_of_lt ht0) _)

/-- Integrability of `t^(alpha - 1) * log((1 + 2 / t) / (1 + R_e(t)))` on `Ioi 0` for `0 < alpha < 2`. -/
lemma integrableOn_holevo_rpow {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.log ((1 + 2 / t) / (1 + regEffRes G u v t)))
      (Set.Ioi 0) volume := by
  let f : ℝ → ℝ := fun t => t ^ (α - 1) * Real.log ((1 + 2 / t) / (1 + regEffRes G u v t))
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
    have hcont_log2 : ContinuousOn (fun t : ℝ => Real.log (1 + 2 / t)) (Set.Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hpos : (1 : ℝ) + 2 / t ≠ 0 := ne_of_gt (by positivity)
      exact ((continuousAt_const.add (continuousAt_const.div continuousAt_id (ne_of_gt ht0))).log hpos).continuousWithinAt
    have hcont_diff : ContinuousOn (fun t : ℝ => Real.log (1 + 2 / t) - Real.log (1 + regEffRes G u v t)) (Set.Ioi 0) :=
      hcont_log2.sub (continuousOn_log_one_add_regEffRes G huv hnot)
    have hcont_pow : ContinuousOn (fun t : ℝ => t ^ (α - 1)) (Set.Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (ne_of_gt ht)
    have hcont : ContinuousOn f (Set.Ioi 0) := by
      refine (hcont_pow.mul hcont_diff).congr ?_
      intro t ht
      have ht0 : 0 < t := ht
      dsimp [f]
      rw [Real.log_div (ne_of_gt (by positivity : 0 < 1 + 2 / t))
        (ne_of_gt (by linarith [regEffRes_nonneg G u v ht0]))]
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm,
    MeasureTheory.integrableOn_union]
  constructor
  · refine (integrableOn_rpow_mul_log_one_add_div hα0).mono'
      (hmeas.mono_measure (Measure.restrict_mono (fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) => ht.1) le_rfl)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ⟨ht0, _⟩
    obtain ⟨hnn, hub1, _⟩ := log_holevo_integrand_bounds G huv hnot ht0
    dsimp [f]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) hnn)]
    exact mul_le_mul_of_nonneg_left hub1 (Real.rpow_nonneg (le_of_lt ht0) _)
  · set C := (G.degree u : ℝ) + (G.degree v : ℝ)
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : α - 3 < -1) (by norm_num)).const_mul C).mono'
      (hmeas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht1
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    obtain ⟨hnn, _, hub2⟩ := log_holevo_integrand_bounds G huv hnot ht0
    dsimp [f]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) hnn)]
    have hpow : C * t ^ (α - 3) = t ^ (α - 1) * (C / t ^ 2) := by
      rw [show α - 3 = (α - 1) - 2 by ring, Real.rpow_sub ht0, Real.rpow_two]; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hub2 (Real.rpow_nonneg (le_of_lt ht0) _)

/-! ## Section 3: Exact Rank-One Stieltjes Update Formulas (Theorem 5) -/

/-- Helper derivative of `log (1 + R_e(t))`. -/
lemma hasDerivAt_log_one_add_regEffRes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] {t : ℝ} (ht0 : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.log (1 + regEffRes G u v s))
      (∑ i : Fin n, (1 / (t + lapEig (addEdgeGraph G u v) i) - 1 / (t + lapEig G i))) t := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun s : ℝ => Real.log (s + lapEig (addEdgeGraph G u v) i) - Real.log (s + lapEig G i))
        (1 / (t + lapEig (addEdgeGraph G u v) i) - 1 / (t + lapEig G i)) t := fun i => by
    have h1 : t + lapEig (addEdgeGraph G u v) i ≠ 0 := ne_of_gt (by linarith [lapEig_nonneg (addEdgeGraph G u v) i])
    have h2 : t + lapEig G i ≠ 0 := ne_of_gt (by linarith [lapEig_nonneg G i])
    have hd_a : HasDerivAt (fun s : ℝ => Real.log (s + lapEig (addEdgeGraph G u v) i))
        (1 / (t + lapEig (addEdgeGraph G u v) i)) t := by
      simpa [one_div] using ((hasDerivAt_id t).add_const (lapEig (addEdgeGraph G u v) i)).log h1
    have hd_b : HasDerivAt (fun s : ℝ => Real.log (s + lapEig G i)) (1 / (t + lapEig G i)) t := by
      simpa [one_div] using ((hasDerivAt_id t).add_const (lapEig G i)).log h2
    exact hd_a.fun_sub hd_b
  refine (HasDerivAt.fun_sum fun i _ => hterm i).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht0] with s hs
  exact log_one_add_regEffRes_eq_sum G huv hnot hs

/-- **Theorem 5 (Case `0 < alpha < 1`)**:
Exact rank-one Stieltjes update formula (valid uniformly for both internal edges and bridges):
`sum_i mu_i(G + e)^alpha - sum_i mu_i(G)^alpha = (alpha sin(pi alpha) / pi) * int_{Ioi 0} t^(alpha - 1) log(1 + R_e(t))`. -/
theorem theorem5_rankOne_lt_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α - ∑ i : Fin n, (lapEig G i) ^ α =
      (α * Real.sin (Real.pi * α) / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.log (1 + regEffRes G u v t) := by
  let H : ℝ → ℝ := fun t => if t = 0 then 0 else (t ^ α / α) * Real.log (1 + regEffRes G u v t)
  let f₁ : ℝ → ℝ := fun t => t ^ (α - 1) * Real.log (1 + regEffRes G u v t)
  let f₂ : ℝ → ℝ := fun t => (1 / α) * ∑ i : Fin n,
    (lapEig G i * (t ^ (α - 1) / (t + lapEig G i)) -
      lapEig (addEdgeGraph G u v) i * (t ^ (α - 1) / (t + lapEig (addEdgeGraph G u v) i)))
  have hlog_le : ∀ t : ℝ, 0 < t → 0 ≤ Real.log (1 + regEffRes G u v t) ∧
      Real.log (1 + regEffRes G u v t) ≤ Real.log (1 + 2 / t) := fun t ht => by
    have hnn := regEffRes_nonneg G u v ht
    have hle := (regEffRes_bounds G huv hnot ht).1
    exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) (by linarith)⟩
  have hH_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H (f₁ t + f₂ t) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hd1 : HasDerivAt (fun s : ℝ => s ^ α / α) (t ^ (α - 1)) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht0)) (p := α)).div_const α).congr_deriv
        (by rw [mul_div_cancel_left₀ _ (ne_of_gt hα0)])
    have hd2 := hasDerivAt_log_one_add_regEffRes G huv hnot ht0
    have hprod : HasDerivAt (fun s => (s ^ α / α) * Real.log (1 + regEffRes G u v s)) (f₁ t + f₂ t) t := by
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp [f₁, f₂]; congr 1
      have hpow : t ^ α = t * t ^ (α - 1) := by
        conv_lhs => rw [show α = 1 + (α - 1) by ring]
        rw [Real.rpow_add ht0, Real.rpow_one]
      rw [hpow, one_div]
      calc t * t ^ (α - 1) / α * ∑ i : Fin n, (1 / (t + lapEig (addEdgeGraph G u v) i) - 1 / (t + lapEig G i))
          = α⁻¹ * ∑ i : Fin n, (t * t ^ (α - 1)) * (1 / (t + lapEig (addEdgeGraph G u v) i) - 1 / (t + lapEig G i)) := by
              rw [← Finset.mul_sum]; ring
        _ = α⁻¹ * ∑ i : Fin n, (lapEig G i * (t ^ (α - 1) / (t + lapEig G i)) -
              lapEig (addEdgeGraph G u v) i * (t ^ (α - 1) / (t + lapEig (addEdgeGraph G u v) i))) := by
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              have h1 : t + lapEig (addEdgeGraph G u v) i ≠ 0 := ne_of_gt (by linarith [lapEig_nonneg (addEdgeGraph G u v) i])
              have h2 : t + lapEig G i ≠ 0 := ne_of_gt (by linarith [lapEig_nonneg G i])
              field_simp [h1, h2]; ring
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht0] with s hs
    simp [H, ne_of_gt hs]
  have hH_cont : ContinuousWithinAt H (Set.Ici 0) 0 := by
    have h0 : H 0 = 0 := by simp [H]
    have hlim_gt : Tendsto H (𝓝[>] 0) (𝓝 0) := by
      have hdom : Tendsto (fun t : ℝ => (1 / α) * (t ^ α * Real.log (1 + 2 / t))) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_rpow_mul_log_one_add_div_zero hα0).const_mul (1 / α)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hbound := hlog_le t ht
      simp only [H, ne_of_gt ht, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0)) hbound.1)]
      have heq : (1 / α) * (t ^ α * Real.log (1 + 2 / t)) = (t ^ α / α) * Real.log (1 + 2 / t) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hbound.2 (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0))
    exact continuousWithinAt_Ioi_iff_Ici.mp (by rw [ContinuousWithinAt, h0]; exact hlim_gt)
  have hH_top : Tendsto H atTop (𝓝 0) := by
    have hdom : Tendsto (fun t : ℝ => (2 / α) * t ^ (α - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).const_mul (2 / α)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hbound := hlog_le t ht
    simp only [H, ne_of_gt ht, ↓reduceIte]
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0)) hbound.1)]
    have hlog2t : Real.log (1 + 2 / t) ≤ 2 / t := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / t)]
    have hpow : (2 / α) * t ^ (α - 1) = (t ^ α / α) * (2 / t) := by
      rw [Real.rpow_sub ht, Real.rpow_one]; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (le_trans hbound.2 hlog2t)
      (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0))
  have hint1 : IntegrableOn f₁ (Set.Ioi 0) volume := integrableOn_log_regEffRes_rpow G huv hnot hα0 hα1
  have hint_term : ∀ (x : ℝ), 0 ≤ x → IntegrableOn (fun t : ℝ => x * (t ^ (α - 1) / (t + x))) (Set.Ioi 0) volume := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · exact (integrableOn_rpow_div_add hα0 hα1 (lt_of_le_of_ne hx (Ne.symm hx0))).const_mul x
  have hint2 : IntegrableOn f₂ (Set.Ioi 0) volume :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
      (hint_term (lapEig G i) (lapEig_nonneg G i)).sub
        (hint_term (lapEig (addEdgeGraph G u v) i) (lapEig_nonneg (addEdgeGraph G u v) i))).const_mul (1 / α)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hH_cont hH_deriv (hint1.add hint2) hH_top
  simp only [H, ↓reduceIte, sub_zero] at hftc
  rw [MeasureTheory.integral_add hint1 hint2] at hftc
  have heval_term : ∀ (x : ℝ), 0 ≤ x →
      ∫ t in Set.Ioi (0 : ℝ), x * (t ^ (α - 1) / (t + x)) =
        (Real.pi / Real.sin (Real.pi * α)) * x ^ α := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [Real.zero_rpow (ne_of_gt hα0)]
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      rw [MeasureTheory.integral_const_mul, euler_beta_Ioi hα0 hα1 hxpos]
      have hpow : x * x ^ (α - 1) = x ^ α := by
        conv_rhs => rw [show α = 1 + (α - 1) by ring]
        rw [Real.rpow_add hxpos, Real.rpow_one]
      calc x * (Real.pi / Real.sin (Real.pi * α) * x ^ (α - 1))
          = Real.pi / Real.sin (Real.pi * α) * (x * x ^ (α - 1)) := by ring
        _ = Real.pi / Real.sin (Real.pi * α) * x ^ α := by rw [hpow]
  have hf₂_eval : ∫ t in Set.Ioi (0 : ℝ), f₂ t =
      (1 / α) * (Real.pi / Real.sin (Real.pi * α)) *
        (∑ i : Fin n, (lapEig G i) ^ α - ∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α) := by
    dsimp [f₂]
    rw [MeasureTheory.integral_const_mul]
    have hsum_int : ∫ t in Set.Ioi (0 : ℝ),
        ∑ i : Fin n, (lapEig G i * (t ^ (α - 1) / (t + lapEig G i)) -
          lapEig (addEdgeGraph G u v) i * (t ^ (α - 1) / (t + lapEig (addEdgeGraph G u v) i))) =
        ∑ i : Fin n, ∫ t in Set.Ioi (0 : ℝ),
          (lapEig G i * (t ^ (α - 1) / (t + lapEig G i)) -
            lapEig (addEdgeGraph G u v) i * (t ^ (α - 1) / (t + lapEig (addEdgeGraph G u v) i))) :=
      MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
        (hint_term (lapEig G i) (lapEig_nonneg G i)).sub
          (hint_term (lapEig (addEdgeGraph G u v) i) (lapEig_nonneg (addEdgeGraph G u v) i))
    rw [hsum_int]
    have hterm_eq : ∀ i : Fin n,
        ∫ t in Set.Ioi (0 : ℝ), (lapEig G i * (t ^ (α - 1) / (t + lapEig G i)) -
            lapEig (addEdgeGraph G u v) i * (t ^ (α - 1) / (t + lapEig (addEdgeGraph G u v) i))) =
          (Real.pi / Real.sin (Real.pi * α)) * ((lapEig G i) ^ α - (lapEig (addEdgeGraph G u v) i) ^ α) := fun i => by
      rw [MeasureTheory.integral_sub (hint_term _ (lapEig_nonneg G i))
          (hint_term _ (lapEig_nonneg (addEdgeGraph G u v) i)),
        heval_term _ (lapEig_nonneg G i), heval_term _ (lapEig_nonneg (addEdgeGraph G u v) i), ← mul_sub]
    simp_rw [hterm_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
  rw [hf₂_eval] at hftc
  have hsin_pos : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  have hkey : ∫ t in Set.Ioi (0 : ℝ), f₁ t =
      (1 / α) * (Real.pi / Real.sin (Real.pi * α)) *
        (∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α - ∑ i : Fin n, (lapEig G i) ^ α) := by linarith
  change ∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α - ∑ i : Fin n, (lapEig G i) ^ α =
    (α * Real.sin (Real.pi * α) / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), f₁ t
  rw [hkey]
  have hprod : (α * Real.sin (Real.pi * α) / Real.pi) * (1 / α * (Real.pi / Real.sin (Real.pi * α))) = 1 := by
    have hsin_ne' : Real.sin (α * Real.pi) ≠ 0 := by rw [mul_comm]; exact ne_of_gt hsin_pos
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hsin_pos, ne_of_gt hα0, hsin_ne']
  calc ∑ i : Fin n, lapEig (addEdgeGraph G u v) i ^ α - ∑ i : Fin n, lapEig G i ^ α
      = 1 * (∑ i : Fin n, lapEig (addEdgeGraph G u v) i ^ α - ∑ i : Fin n, lapEig G i ^ α) := (one_mul _).symm
    _ = ((α * Real.sin (Real.pi * α) / Real.pi) * (1 / α * (Real.pi / Real.sin (Real.pi * α)))) *
          (∑ i : Fin n, lapEig (addEdgeGraph G u v) i ^ α - ∑ i : Fin n, lapEig G i ^ α) := by rw [hprod]
    _ = (α * Real.sin (Real.pi * α) / Real.pi) *
          (1 / α * (Real.pi / Real.sin (Real.pi * α)) *
            (∑ i : Fin n, lapEig (addEdgeGraph G u v) i ^ α - ∑ i : Fin n, lapEig G i ^ α)) := by ring

/-- Helper: exact evaluation of the Holevo deficit integral `I_e`. -/
lemma holevo_integral_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] :
    ∫ t in Set.Ioi (0 : ℝ), Real.log ((1 + 2 / t) / (1 + regEffRes G u v t)) =
      (∑ i : Fin n, lapEig (addEdgeGraph G u v) i * Real.log (lapEig (addEdgeGraph G u v) i)) -
      (∑ i : Fin n, lapEig G i * Real.log (lapEig G i)) - 2 * Real.log 2 := by
  let F_ant : ℝ → ℝ := fun t =>
    (∑ i : Fin n, ((t + lapEig G i) * Real.log (t + lapEig G i) -
      (t + lapEig (addEdgeGraph G u v) i) * Real.log (t + lapEig (addEdgeGraph G u v) i))) +
    ((t + 2) * Real.log (t + 2) - t * Real.log t)
  have hderiv_xlog : ∀ (x t : ℝ), 0 < t + x →
      HasDerivAt (fun s : ℝ => (s + x) * Real.log (s + x)) (Real.log (t + x) + 1) t := fun x t htx => by
    have h1 : t + x ≠ 0 := ne_of_gt htx
    have hd := ((hasDerivAt_id t).add_const x).mul (((hasDerivAt_id t).add_const x).log h1)
    refine hd.congr_deriv ?_
    change 1 * Real.log (t + x) + (t + x) * (1 / (t + x)) = Real.log (t + x) + 1
    rw [one_mul, mul_one_div_cancel h1]
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F_ant (Real.log ((1 + 2 / t) / (1 + regEffRes G u v t))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hterm : ∀ i : Fin n,
        HasDerivAt (fun s => (s + lapEig G i) * Real.log (s + lapEig G i) -
            (s + lapEig (addEdgeGraph G u v) i) * Real.log (s + lapEig (addEdgeGraph G u v) i))
          (Real.log (t + lapEig G i) - Real.log (t + lapEig (addEdgeGraph G u v) i)) t := fun i =>
      ((hderiv_xlog (lapEig G i) t (by linarith [lapEig_nonneg G i])).fun_sub
        (hderiv_xlog (lapEig (addEdgeGraph G u v) i) t (by linarith [lapEig_nonneg (addEdgeGraph G u v) i]))).congr_deriv (by ring)
    have h2t : HasDerivAt (fun s => (s + 2) * Real.log (s + 2) - s * Real.log s)
        (Real.log (t + 2) - Real.log t) t := by
      have hd0 : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t := by
        simpa using hderiv_xlog 0 t (by linarith)
      exact ((hderiv_xlog 2 t (by linarith)).fun_sub hd0).congr_deriv (by ring)
    refine ((HasDerivAt.fun_sum fun i _ => hterm i).fun_add h2t).congr_deriv ?_
    rw [Real.log_div (ne_of_gt (by positivity : 0 < 1 + 2 / t))
      (ne_of_gt (by linarith [regEffRes_nonneg G u v ht0])),
      log_one_add_regEffRes_eq_sum G huv hnot ht0]
    have h12 : 1 + 2 / t = (t + 2) / t := by field_simp [ne_of_gt ht0]
    rw [h12, Real.log_div (ne_of_gt (by linarith)) (ne_of_gt ht0)]
    have hneg : ∑ i : Fin n, (Real.log (t + lapEig G i) - Real.log (t + lapEig (addEdgeGraph G u v) i)) =
        -(∑ i : Fin n, (Real.log (t + lapEig (addEdgeGraph G u v) i) - Real.log (t + lapEig G i))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    change (∑ i : Fin n, (Real.log (t + lapEig G i) - Real.log (t + lapEig (addEdgeGraph G u v) i))) + (Real.log (t + 2) - Real.log t) =
      Real.log (t + 2) - Real.log t - ∑ i : Fin n, (Real.log (t + lapEig (addEdgeGraph G u v) i) - Real.log (t + lapEig G i))
    rw [hneg]; ring
  have hF_cont : ContinuousWithinAt F_ant (Set.Ici 0) 0 := by
    have hcont_xlog : ∀ x : ℝ, 0 ≤ x → ContinuousWithinAt (fun t : ℝ => (t + x) * Real.log (t + x)) (Set.Ici 0) 0 := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simpa using Real.continuous_mul_log.continuousAt.continuousWithinAt
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        exact ((continuousAt_id.add continuousAt_const).mul
          ((continuousAt_id.add continuousAt_const).log (by change (0 : ℝ) + x ≠ 0; linarith))).continuousWithinAt
    have hsum_c : ContinuousWithinAt (fun t => ∑ i : Fin n, ((t + lapEig G i) * Real.log (t + lapEig G i) -
        (t + lapEig (addEdgeGraph G u v) i) * Real.log (t + lapEig (addEdgeGraph G u v) i))) (Set.Ici 0) 0 := by
      change Tendsto _ (𝓝[≥] 0) (𝓝 _)
      refine tendsto_finsetSum _ fun i _ => ?_
      exact ((hcont_xlog (lapEig G i) (lapEig_nonneg G i)).sub
        (hcont_xlog (lapEig (addEdgeGraph G u v) i) (lapEig_nonneg (addEdgeGraph G u v) i))).tendsto
    exact hsum_c.add ((hcont_xlog 2 (by norm_num)).sub (by simpa using hcont_xlog 0 (le_refl 0)))
  have hF_top : Tendsto F_ant atTop (𝓝 0) := by
    have hlim_term : ∀ x : ℝ, 0 ≤ x → Tendsto (fun t : ℝ => (t + x) * Real.log (1 + x / t)) atTop (𝓝 x) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hratio : Tendsto (fun h : ℝ => Real.log (1 + h) / h) (𝓝[≠] 0) (𝓝 1) := by
          have hd : HasDerivAt (fun h : ℝ => Real.log (1 + h)) 1 0 := by
            simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).log (by norm_num)
          refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with h _
          simp [slope_def_field]
        have hxt : Tendsto (fun t : ℝ => x / t) atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          exact div_ne_zero (ne_of_gt hxpos) (ne_of_gt ht)
        have h2 : Tendsto (fun t : ℝ => (1 + x / t) * (x * (Real.log (1 + x / t) / (x / t)))) atTop (𝓝 ((1 + 0) * (x * 1))) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).mul ((hratio.comp hxt).const_mul x)
        rw [add_zero, one_mul, mul_one] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ne_of_gt ht, ne_of_gt hxpos]
    have htr_diff : (∑ i : Fin n, (lapEig G i - lapEig (addEdgeGraph G u v) i)) + 2 = 0 := by
      rw [Finset.sum_sub_distrib, sum_lapEig_eq_two_mul_edges G, sum_lapEig_eq_two_mul_edges (addEdgeGraph G u v),
        card_edgeFinset_addEdge G huv hnot, Nat.cast_add, Nat.cast_one]
      ring
    have hsum_lim : Tendsto (fun t : ℝ =>
        (∑ i : Fin n, ((t + lapEig G i) * Real.log (1 + lapEig G i / t) -
          (t + lapEig (addEdgeGraph G u v) i) * Real.log (1 + lapEig (addEdgeGraph G u v) i / t))) +
        (t + 2) * Real.log (1 + 2 / t)) atTop (𝓝 ((∑ i : Fin n, (lapEig G i - lapEig (addEdgeGraph G u v) i)) + 2)) :=
      (tendsto_finsetSum _ fun i _ =>
        (hlim_term _ (lapEig_nonneg G i)).sub (hlim_term _ (lapEig_nonneg (addEdgeGraph G u v) i))).add
        (hlim_term 2 (by norm_num))
    rw [htr_diff] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hrew_x : ∀ x : ℝ, 0 ≤ x → (t + x) * Real.log (t + x) =
        t * Real.log t + x * Real.log t + (t + x) * Real.log (1 + x / t) := fun x hx => by
      have htx : t + x = t * (1 + x / t) := by field_simp [ht0]
      have h1x : 0 < 1 + x / t := by positivity
      conv_lhs => rw [htx]
      rw [Real.log_mul ht0 (ne_of_gt h1x), ← htx]; ring
    dsimp [F_ant]
    have hterm_eq : ∀ i : Fin n,
        (t + lapEig G i) * Real.log (t + lapEig G i) -
          (t + lapEig (addEdgeGraph G u v) i) * Real.log (t + lapEig (addEdgeGraph G u v) i) =
        (lapEig G i - lapEig (addEdgeGraph G u v) i) * Real.log t +
          ((t + lapEig G i) * Real.log (1 + lapEig G i / t) -
            (t + lapEig (addEdgeGraph G u v) i) * Real.log (1 + lapEig (addEdgeGraph G u v) i / t)) := fun i => by
      rw [hrew_x _ (lapEig_nonneg G i), hrew_x _ (lapEig_nonneg (addEdgeGraph G u v) i)]; ring
    simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hrew_x 2 (by norm_num)]
    have hlog_cancel : (∑ i : Fin n, (lapEig G i - lapEig (addEdgeGraph G u v) i)) * Real.log t + 2 * Real.log t = 0 := by
      rw [← add_mul, htr_diff, zero_mul]
    linarith
  have hint : IntegrableOn (fun t : ℝ => Real.log ((1 + 2 / t) / (1 + regEffRes G u v t))) (Set.Ioi 0) volume := by
    have h := integrableOn_holevo_rpow G huv hnot (α := 1) (by norm_num) (by norm_num)
    refine h.congr_fun (fun t _ => by simp) measurableSet_Ioi
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hint hF_top
  rw [hftc, zero_sub]
  dsimp [F_ant]
  simp only [zero_add, zero_mul, sub_zero, Finset.sum_sub_distrib]
  ring

/-- **Theorem 5 (Case `alpha = 1`, Exact Holevo Deficit Formula)**:
For any graph `G` on `Fin n` with `m >= 1` edges and any non-edge `{u, v} ∉ E(G)` (`u ≠ v`),
letting `I_e = int_{Ioi 0} log ((1 + 2 / t) / (1 + R_e(t))) dt >= 0`:
`graphVNEntropy (G + e) = (m / (m + 1)) * graphVNEntropy G + binaryEntropy (1 / (m + 1)) - I_e / ((2m + 2) * log 2)`. -/
theorem theorem5_rankOne_holevo_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm_pos : 0 < G.edgeFinset.card)
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] :
    let m : ℝ := (G.edgeFinset.card : ℝ)
    let I_e : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.log ((1 + 2 / t) / (1 + regEffRes G u v t))
    0 ≤ I_e ∧
    graphVNEntropy (addEdgeGraph G u v) =
      (m / (m + 1)) * graphVNEntropy G + binaryEntropy (1 / (m + 1)) - I_e / ((2 * m + 2) * Real.log 2) := by
  set m : ℝ := (G.edgeFinset.card : ℝ)
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hm1_pos : 0 < m + 1 := by linarith
  have hIe_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), Real.log ((1 + 2 / t) / (1 + regEffRes G u v t)) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht =>
      (log_holevo_integrand_bounds G huv hnot ht).1
  refine ⟨hIe_nn, ?_⟩
  have hIe_id := holevo_integral_eq G huv hnot
  have hSG : graphVNEntropy G = log2 (2 * m) - (∑ i : Fin n, lapEig G i * Real.log (lapEig G i)) / (2 * m * Real.log 2) :=
    vonNeumannEntropy_eq_scale (by positivity) (lapEig G) (sum_lapEig_eq_two_mul_edges G)
  have hmG' : ((addEdgeGraph G u v).edgeFinset.card : ℝ) = m + 1 := by
    rw [card_edgeFinset_addEdge G huv hnot, Nat.cast_add, Nat.cast_one]
  have hSG' : graphVNEntropy (addEdgeGraph G u v) =
      log2 (2 * (m + 1)) - (∑ i : Fin n, lapEig (addEdgeGraph G u v) i * Real.log (lapEig (addEdgeGraph G u v) i)) /
        (2 * (m + 1) * Real.log 2) := by
    have hpos : 0 < 2 * ((addEdgeGraph G u v).edgeFinset.card : ℝ) := by rw [hmG']; linarith
    have h1 := vonNeumannEntropy_eq_scale hpos (lapEig (addEdgeGraph G u v))
      (sum_lapEig_eq_two_mul_edges (addEdgeGraph G u v))
    change vonNeumannEntropy (fun i => lapEig (addEdgeGraph G u v) i / (2 * ((addEdgeGraph G u v).edgeFinset.card : ℝ))) = _
    rw [h1, hmG']
  rw [hSG, hSG', hIe_id]
  unfold binaryEntropy log2
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt log2_pos_const
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos'
  have hm1_ne : m + 1 ≠ 0 := ne_of_gt hm1_pos
  have h1sub : 1 - 1 / (m + 1) = m / (m + 1) := by field_simp [hm1_ne]; ring
  rw [h1sub, Real.log_div one_ne_zero hm1_ne, Real.log_one, zero_sub,
    Real.log_div hm_ne hm1_ne, Real.log_mul two_ne_zero hm_ne, Real.log_mul two_ne_zero hm1_ne]
  field_simp [hlog2_ne, hm_ne, hm1_ne]
  ring

/-- Helper derivative for `1 < alpha < 2` rank-one Stieltjes formula. -/
lemma hasDerivAt_log_holevo_integrand {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] {t : ℝ} (ht0 : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.log ((1 + 2 / s) / (1 + regEffRes G u v s)))
      ((∑ i : Fin n, (1 / (t + lapEig G i) - 1 / (t + lapEig (addEdgeGraph G u v) i))) +
        (1 / (t + 2) - 1 / t)) t := by
  have hd_reg := hasDerivAt_log_one_add_regEffRes G huv hnot ht0
  have hd_2t : HasDerivAt (fun s : ℝ => Real.log (s + 2) - Real.log s) (1 / (t + 2) - 1 / t) t := by
    have ht2 : t + 2 ≠ 0 := ne_of_gt (by linarith)
    have ha : HasDerivAt (fun s : ℝ => Real.log (s + 2)) (1 / (t + 2)) t := by
      simpa [one_div] using ((hasDerivAt_id t).add_const 2).log ht2
    have hb : HasDerivAt (fun s : ℝ => Real.log s) (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log (ne_of_gt ht0)
    exact ha.fun_sub hb
  have hsub := hd_2t.fun_sub hd_reg
  refine (hsub.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hneg : -(∑ i : Fin n, (1 / (t + lapEig (addEdgeGraph G u v) i) - 1 / (t + lapEig G i))) =
        ∑ i : Fin n, (1 / (t + lapEig G i) - 1 / (t + lapEig (addEdgeGraph G u v) i)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    change 1 / (t + 2) - 1 / t - ∑ i : Fin n, (1 / (t + lapEig (addEdgeGraph G u v) i) - 1 / (t + lapEig G i)) = _
    rw [sub_eq_add_neg, hneg, add_comm]
  · filter_upwards [eventually_gt_nhds ht0] with s hs
    have h12 : 1 + 2 / s = (s + 2) / s := by field_simp [ne_of_gt hs]
    rw [Real.log_div (ne_of_gt (by positivity : 0 < 1 + 2 / s))
      (ne_of_gt (by linarith [regEffRes_nonneg G u v hs])),
      h12, Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hs)]

/-- **Theorem 5 (Case `1 < alpha < 2`)**:
Exact rank-one Stieltjes update formula for `1 < alpha < 2` (valid uniformly for both internal
edges and bridges):
`sum_i mu_i(G + e)^alpha - sum_i mu_i(G)^alpha = 2^alpha + (alpha sin(pi (alpha - 1)) / pi) * int_{Ioi 0} t^(alpha - 1) log((1 + 2/t)/(1 + R_e(t)))`. -/
theorem theorem5_rankOne_gt_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬G.Adj u v)
    [DecidableRel (addEdgeGraph G u v).Adj] {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α - ∑ i : Fin n, (lapEig G i) ^ α =
      (2 : ℝ) ^ α + (α * Real.sin (Real.pi * (α - 1)) / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.log ((1 + 2 / t) / (1 + regEffRes G u v t)) := by
  have hα0 : 0 < α := by linarith
  set β := α - 1
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  let F : ℝ → ℝ := fun t => Real.log ((1 + 2 / t) / (1 + regEffRes G u v t))
  let H : ℝ → ℝ := fun t => if t = 0 then 0 else (t ^ α / α) * F t
  let f₁ : ℝ → ℝ := fun t => t ^ (α - 1) * F t
  let f₂ : ℝ → ℝ := fun t => (1 / α) *
    ((∑ i : Fin n, (lapEig G i ^ 2 * (t ^ (β - 1) / (t + lapEig G i)) -
        lapEig (addEdgeGraph G u v) i ^ 2 * (t ^ (β - 1) / (t + lapEig (addEdgeGraph G u v) i)))) +
      (2 : ℝ) ^ 2 * (t ^ (β - 1) / (t + 2)))
  have hH_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H (f₁ t + f₂ t) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hd1 : HasDerivAt (fun s : ℝ => s ^ α / α) (t ^ (α - 1)) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht0)) (p := α)).div_const α).congr_deriv
        (by rw [mul_div_cancel_left₀ _ (ne_of_gt hα0)])
    have hd2 := hasDerivAt_log_holevo_integrand G huv hnot ht0
    have hprod : HasDerivAt (fun s => (s ^ α / α) * F s) (f₁ t + f₂ t) t := by
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp [f₁, f₂]; congr 1
      have hpow : t ^ α = t ^ 2 * t ^ (β - 1) := by
        have : α = 2 + (β - 1) := by dsimp [β]; ring
        conv_lhs => rw [this]
        rw [Real.rpow_add ht0, Real.rpow_two]
      have htr : (∑ i : Fin n, (lapEig G i - lapEig (addEdgeGraph G u v) i)) + 2 = 0 := by
        rw [Finset.sum_sub_distrib, sum_lapEig_eq_two_mul_edges G, sum_lapEig_eq_two_mul_edges (addEdgeGraph G u v),
          card_edgeFinset_addEdge G huv hnot, Nat.cast_add, Nat.cast_one]; ring
      have hpart1 : ∑ i : Fin n, t ^ 2 * t ^ (β - 1) * (1 / (t + lapEig G i) - 1 / (t + lapEig (addEdgeGraph G u v) i)) =
          (∑ i : Fin n, (lapEig G i ^ 2 * (t ^ (β - 1) / (t + lapEig G i)) -
            lapEig (addEdgeGraph G u v) i ^ 2 * (t ^ (β - 1) / (t + lapEig (addEdgeGraph G u v) i)))) -
          ∑ i : Fin n, (lapEig G i - lapEig (addEdgeGraph G u v) i) * t ^ (β - 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : t + lapEig G i ≠ 0 := ne_of_gt (by linarith [lapEig_nonneg G i])
        have h2 : t + lapEig (addEdgeGraph G u v) i ≠ 0 := ne_of_gt (by linarith [lapEig_nonneg (addEdgeGraph G u v) i])
        field_simp [h1, h2]; ring
      have hpart2 : t ^ 2 * t ^ (β - 1) * (1 / (t + 2) - 1 / t) =
          (2 : ℝ) ^ 2 * (t ^ (β - 1) / (t + 2)) - 2 * t ^ (β - 1) := by
        have ht2 : t + 2 ≠ 0 := ne_of_gt (by linarith)
        field_simp [ht2, ne_of_gt ht0]; ring
      have hsum_id : t ^ 2 * t ^ (β - 1) *
          ((∑ i : Fin n, (1 / (t + lapEig G i) - 1 / (t + lapEig (addEdgeGraph G u v) i))) + (1 / (t + 2) - 1 / t)) =
          (∑ i : Fin n, (lapEig G i ^ 2 * (t ^ (β - 1) / (t + lapEig G i)) -
            lapEig (addEdgeGraph G u v) i ^ 2 * (t ^ (β - 1) / (t + lapEig (addEdgeGraph G u v) i)))) +
          (2 : ℝ) ^ 2 * (t ^ (β - 1) / (t + 2)) := by
        rw [mul_add, Finset.mul_sum, hpart1, hpart2, ← Finset.sum_mul]
        have hzero : (∑ i : Fin n, (lapEig G i - lapEig (addEdgeGraph G u v) i)) * t ^ (β - 1) + 2 * t ^ (β - 1) = 0 := by
          rw [← add_mul, htr, zero_mul]
        linarith
      rw [hpow, div_eq_mul_inv]
      calc t ^ 2 * t ^ (β - 1) * α⁻¹ *
            ((∑ i : Fin n, (1 / (t + lapEig G i) - 1 / (t + lapEig (addEdgeGraph G u v) i))) + (1 / (t + 2) - 1 / t))
          = 1 / α * (t ^ 2 * t ^ (β - 1) *
              ((∑ i : Fin n, (1 / (t + lapEig G i) - 1 / (t + lapEig (addEdgeGraph G u v) i))) + (1 / (t + 2) - 1 / t))) := by ring
        _ = 1 / α * ((∑ i : Fin n, (lapEig G i ^ 2 * (t ^ (β - 1) / (t + lapEig G i)) -
              lapEig (addEdgeGraph G u v) i ^ 2 * (t ^ (β - 1) / (t + lapEig (addEdgeGraph G u v) i)))) +
            (2 : ℝ) ^ 2 * (t ^ (β - 1) / (t + 2))) := by rw [hsum_id]
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht0] with s hs
    simp [H, ne_of_gt hs]
  have hH_cont : ContinuousWithinAt H (Set.Ici 0) 0 := by
    have h0 : H 0 = 0 := by simp [H]
    have hlim_gt : Tendsto H (𝓝[>] 0) (𝓝 0) := by
      have hdom : Tendsto (fun t : ℝ => (1 / α) * (t ^ α * Real.log (1 + 2 / t))) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_rpow_mul_log_one_add_div_zero hα0).const_mul (1 / α)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      obtain ⟨hnn, hub1, _⟩ := log_holevo_integrand_bounds G huv hnot ht
      simp only [H, F, ne_of_gt ht, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0)) hnn)]
      have heq : (1 / α) * (t ^ α * Real.log (1 + 2 / t)) = (t ^ α / α) * Real.log (1 + 2 / t) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hub1 (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0))
    exact continuousWithinAt_Ioi_iff_Ici.mp (by rw [ContinuousWithinAt, h0]; exact hlim_gt)
  have hH_top : Tendsto H atTop (𝓝 0) := by
    set C := (G.degree u : ℝ) + (G.degree v : ℝ)
    have hdom : Tendsto (fun t : ℝ => (C / α) * t ^ (α - 2)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 2))).const_mul (C / α)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    obtain ⟨hnn, _, hub2⟩ := log_holevo_integrand_bounds G huv hnot ht
    simp only [H, F, ne_of_gt ht, ↓reduceIte]
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0)) hnn)]
    have hpow : (C / α) * t ^ (α - 2) = (t ^ α / α) * (C / t ^ 2) := by
      rw [Real.rpow_sub ht, Real.rpow_two]; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hub2 (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0))
  have hint1 : IntegrableOn f₁ (Set.Ioi 0) volume := integrableOn_holevo_rpow G huv hnot hα0 hα2
  have hint_term : ∀ (x : ℝ), 0 ≤ x → IntegrableOn (fun t : ℝ => x ^ 2 * (t ^ (β - 1) / (t + x))) (Set.Ioi 0) volume := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · exact (integrableOn_rpow_div_add hβ0 hβ1 (lt_of_le_of_ne hx (Ne.symm hx0))).const_mul (x ^ 2)
  have hint_sum : IntegrableOn (fun t : ℝ => ∑ i : Fin n,
      (lapEig G i ^ 2 * (t ^ (β - 1) / (t + lapEig G i)) -
        lapEig (addEdgeGraph G u v) i ^ 2 * (t ^ (β - 1) / (t + lapEig (addEdgeGraph G u v) i)))) (Set.Ioi 0) volume :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
      (hint_term (lapEig G i) (lapEig_nonneg G i)).sub
        (hint_term (lapEig (addEdgeGraph G u v) i) (lapEig_nonneg (addEdgeGraph G u v) i))
  have hint2 : IntegrableOn f₂ (Set.Ioi 0) volume :=
    (hint_sum.add (hint_term 2 (by norm_num))).const_mul (1 / α)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hH_cont hH_deriv (hint1.add hint2) hH_top
  simp only [H, ↓reduceIte, sub_zero] at hftc
  rw [MeasureTheory.integral_add hint1 hint2] at hftc
  have heval_term : ∀ (x : ℝ), 0 ≤ x →
      ∫ t in Set.Ioi (0 : ℝ), x ^ 2 * (t ^ (β - 1) / (t + x)) =
        (Real.pi / Real.sin (Real.pi * β)) * x ^ α := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [Real.zero_rpow (ne_of_gt hα0)]
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      rw [MeasureTheory.integral_const_mul, euler_beta_Ioi hβ0 hβ1 hxpos]
      have hpow : x ^ 2 * x ^ (β - 1) = x ^ α := by
        have : α = 2 + (β - 1) := by dsimp [β]; ring
        conv_rhs => rw [this]
        rw [Real.rpow_add hxpos, Real.rpow_two]
      calc x ^ 2 * (Real.pi / Real.sin (Real.pi * β) * x ^ (β - 1))
          = Real.pi / Real.sin (Real.pi * β) * (x ^ 2 * x ^ (β - 1)) := by ring
        _ = Real.pi / Real.sin (Real.pi * β) * x ^ α := by rw [hpow]
  have hf₂_eval : ∫ t in Set.Ioi (0 : ℝ), f₂ t =
      (1 / α) * (Real.pi / Real.sin (Real.pi * β)) *
        ((∑ i : Fin n, (lapEig G i) ^ α - ∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α) + (2 : ℝ) ^ α) := by
    dsimp [f₂]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_sum (hint_term 2 (by norm_num))]
    have hsum_int : ∫ t in Set.Ioi (0 : ℝ),
        ∑ i : Fin n, (lapEig G i ^ 2 * (t ^ (β - 1) / (t + lapEig G i)) -
          lapEig (addEdgeGraph G u v) i ^ 2 * (t ^ (β - 1) / (t + lapEig (addEdgeGraph G u v) i))) =
        ∑ i : Fin n, ∫ t in Set.Ioi (0 : ℝ),
          (lapEig G i ^ 2 * (t ^ (β - 1) / (t + lapEig G i)) -
            lapEig (addEdgeGraph G u v) i ^ 2 * (t ^ (β - 1) / (t + lapEig (addEdgeGraph G u v) i))) :=
      MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
        (hint_term _ (lapEig_nonneg G i)).sub (hint_term _ (lapEig_nonneg (addEdgeGraph G u v) i))
    rw [hsum_int, heval_term 2 (by norm_num)]
    have hterm_eq : ∀ i : Fin n,
        ∫ t in Set.Ioi (0 : ℝ), (lapEig G i ^ 2 * (t ^ (β - 1) / (t + lapEig G i)) -
            lapEig (addEdgeGraph G u v) i ^ 2 * (t ^ (β - 1) / (t + lapEig (addEdgeGraph G u v) i))) =
          (Real.pi / Real.sin (Real.pi * β)) * ((lapEig G i) ^ α - (lapEig (addEdgeGraph G u v) i) ^ α) := fun i => by
      rw [MeasureTheory.integral_sub (hint_term _ (lapEig_nonneg G i))
          (hint_term _ (lapEig_nonneg (addEdgeGraph G u v) i)),
        heval_term _ (lapEig_nonneg G i), heval_term _ (lapEig_nonneg (addEdgeGraph G u v) i), ← mul_sub]
    simp_rw [hterm_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, ← mul_add, mul_assoc]
  rw [hf₂_eval] at hftc
  have hsin_pos : 0 < Real.sin (Real.pi * β) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ0) (by nlinarith [Real.pi_pos])
  have hkey : ∫ t in Set.Ioi (0 : ℝ), f₁ t =
      (1 / α) * (Real.pi / Real.sin (Real.pi * β)) *
        ((∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α - ∑ i : Fin n, (lapEig G i) ^ α) - (2 : ℝ) ^ α) := by linarith
  change ∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α - ∑ i : Fin n, (lapEig G i) ^ α =
    (2 : ℝ) ^ α + (α * Real.sin (Real.pi * β) / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), f₁ t
  rw [hkey]
  have hprod : (α * Real.sin (Real.pi * β) / Real.pi) * (1 / α * (Real.pi / Real.sin (Real.pi * β))) = 1 := by
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hsin_pos, ne_of_gt hα0]
  calc ∑ i : Fin n, lapEig (addEdgeGraph G u v) i ^ α - ∑ i : Fin n, lapEig G i ^ α
      = (2 : ℝ) ^ α + 1 * ((∑ i : Fin n, lapEig (addEdgeGraph G u v) i ^ α - ∑ i : Fin n, lapEig G i ^ α) - (2 : ℝ) ^ α) := by ring
    _ = (2 : ℝ) ^ α + ((α * Real.sin (Real.pi * β) / Real.pi) * (1 / α * (Real.pi / Real.sin (Real.pi * β)))) *
          ((∑ i : Fin n, lapEig (addEdgeGraph G u v) i ^ α - ∑ i : Fin n, lapEig G i ^ α) - (2 : ℝ) ^ α) := by rw [hprod]
    _ = (2 : ℝ) ^ α + (α * Real.sin (Real.pi * β) / Real.pi) *
          (1 / α * (Real.pi / Real.sin (Real.pi * β)) *
            ((∑ i : Fin n, lapEig (addEdgeGraph G u v) i ^ α - ∑ i : Fin n, lapEig G i ^ α) - (2 : ℝ) ^ α)) := by ring

/-! ## Section 4: Concrete Verification of Dairyko et al. Proposition 4.1 (`K_{2, 3} + e`) -/

/-- Complete bipartite graph `K_{2, 3}` on `Fin 5` (hubs `{0, 1}`, leaves `{2, 3, 4}`). -/
def k23Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.1 < 2 ∧ 2 ≤ v.1) ∨ (v.1 < 2 ∧ 2 ≤ u.1)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun h => Nat.not_lt_of_ge h.2 h.1) (fun h => Nat.not_lt_of_ge h.2 h.1)⟩

instance instDecidableRelK23Graph : DecidableRel k23Graph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u.1 < 2 ∧ 2 ≤ v.1) ∨ (v.1 < 2 ∧ 2 ≤ u.1)))

instance instDecidableRelAddEdgeK23Graph : DecidableRel (addEdgeGraph k23Graph 0 1).Adj :=
  fun u v => inferInstanceAs (Decidable (k23Graph.Adj u v ∨
    (s(u, v) ∈ ({s((0 : Fin 5), (1 : Fin 5))} : Set (Sym2 (Fin 5))) ∧ u ≠ v)))

lemma lapMatrix_k23 : k23Graph.lapMatrix ℝ =
    !![3,  0, -1, -1, -1;
       0,  3, -1, -1, -1;
      -1, -1,  2,  0,  0;
      -1, -1,  0,  2,  0;
      -1, -1,  0,  0,  2] := by
  have hd : ∀ v : Fin 5, k23Graph.degree v = if v.1 < 2 then 3 else 2 := by
    intro v; fin_cases v <;> decide
  ext i j
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.diagonal_apply, Matrix.of_apply, hd]
  fin_cases i <;> fin_cases j <;> simp [k23Graph]

lemma lapEig_k23_and_addEdge :
    (∀ i : Fin 5, lapEig k23Graph i = (![5, 3, 2, 2, 0] : Fin 5 → ℝ) i) ∧
    (∀ i : Fin 5, lapEig (addEdgeGraph k23Graph 0 1) i = (![5, 5, 2, 2, 0] : Fin 5 → ℝ) i) := by
  let e1 : Fin 5 → ℝ := ![5, 3, 2, 2, 0]
  let e2 : Fin 5 → ℝ := ![5, 5, 2, 2, 0]
  have he1_anti : Antitone e1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [e1] <;> norm_num
  have he2_anti : Antitone e2 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [e2] <;> norm_num
  -- Orthogonal eigenvector matrix P (columns have squared norms 30, 2, 2, 6, 5)
  let P : Matrix (Fin 5) (Fin 5) ℝ :=
    !![3,  1,  0,  0, 1;
       3, -1,  0,  0, 1;
      -2,  0,  1,  1, 1;
      -2,  0, -1,  1, 1;
      -2,  0,  0, -2, 1]
  let Q : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.diagonal (![(1 : ℝ) / 30, 1 / 2, 1 / 2, 1 / 6, 1 / 5]) * Pᵀ
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, P, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, P, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hLP1 : k23Graph.lapMatrix ℝ * P = P * Matrix.diagonal e1 := by
    rw [lapMatrix_k23]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, e1, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hL2 : (addEdgeGraph k23Graph 0 1).lapMatrix ℝ =
      !![4, -1, -1, -1, -1;
        -1,  4, -1, -1, -1;
        -1, -1,  2,  0,  0;
        -1, -1,  0,  2,  0;
        -1, -1,  0,  0,  2] := by
    have hnot : ¬k23Graph.Adj 0 1 := by decide
    rw [lapMatrix_addEdge k23Graph (by decide : (0 : Fin 5) ≠ 1) hnot, lapMatrix_k23]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [edgeVec, Matrix.vecMulVec_apply] <;> norm_num
  have hLP2 : (addEdgeGraph k23Graph 0 1).lapMatrix ℝ * P = P * Matrix.diagonal e2 := by
    rw [hL2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, e2, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  constructor
  · have hsim : Q * k23Graph.lapMatrix ℝ * P = Matrix.diagonal e1 := by
      rw [Matrix.mul_assoc, hLP1, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
    have hchar : (k23Graph.lapMatrix ℝ).charpoly = ∏ j : Fin 5, (Polynomial.X - Polynomial.C (e1 j)) := by
      rw [← Matrix.charpoly_diagonal, ← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    exact eigenvalues₀_eq_of_charpoly (k23Graph.isHermitian_lapMatrix (R := ℝ)) e1 he1_anti hchar
  · have hsim : Q * (addEdgeGraph k23Graph 0 1).lapMatrix ℝ * P = Matrix.diagonal e2 := by
      rw [Matrix.mul_assoc, hLP2, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
    have hchar : ((addEdgeGraph k23Graph 0 1).lapMatrix ℝ).charpoly =
        ∏ j : Fin 5, (Polynomial.X - Polynomial.C (e2 j)) := by
      rw [← Matrix.charpoly_diagonal, ← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    exact eigenvalues₀_eq_of_charpoly ((addEdgeGraph k23Graph 0 1).isHermitian_lapMatrix (R := ℝ)) e2 he2_anti hchar

/-- **Dairyko et al. (2017) Proposition 4.1**: Adding the hub-hub edge `{0, 1}` to `K_{2, 3}`
STRICTLY LOWERS von Neumann entropy: `graphVNEntropy (K_{2, 3} + e) < graphVNEntropy K_{2, 3}`. -/
theorem proposition4_1_K23_addEdge :
    graphVNEntropy (addEdgeGraph k23Graph 0 1) < graphVNEntropy k23Graph := by
  obtain ⟨heig1, heig2⟩ := lapEig_k23_and_addEdge
  have hm1 : (k23Graph.edgeFinset.card : ℝ) = 6 := by
    have h := sum_lapEig_eq_two_mul_edges k23Graph
    simp_rw [heig1] at h; simp [Fin.sum_univ_five] at h; linarith
  have hm2 : ((addEdgeGraph k23Graph 0 1).edgeFinset.card : ℝ) = 7 := by
    have h := sum_lapEig_eq_two_mul_edges (addEdgeGraph k23Graph 0 1)
    simp_rw [heig2] at h; simp [Fin.sum_univ_five] at h; linarith
  have hS1 : graphVNEntropy k23Graph =
      (12 * Real.log 12 - (5 * Real.log 5 + 3 * Real.log 3 + 4 * Real.log 2)) / (12 * Real.log 2) := by
    have hpos : 0 < 2 * (k23Graph.edgeFinset.card : ℝ) := by rw [hm1]; norm_num
    have h := vonNeumannEntropy_eq_scale hpos (lapEig k23Graph) (sum_lapEig_eq_two_mul_edges k23Graph)
    change vonNeumannEntropy (fun i => lapEig k23Graph i / (2 * (k23Graph.edgeFinset.card : ℝ))) = _
    rw [h, hm1]; simp_rw [heig1]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero, log2]
    norm_num; field_simp [ne_of_gt log2_pos_const]; ring
  have hS2 : graphVNEntropy (addEdgeGraph k23Graph 0 1) =
      (14 * Real.log 14 - (10 * Real.log 5 + 4 * Real.log 2)) / (14 * Real.log 2) := by
    have hpos : 0 < 2 * ((addEdgeGraph k23Graph 0 1).edgeFinset.card : ℝ) := by rw [hm2]; norm_num
    have h := vonNeumannEntropy_eq_scale hpos (lapEig (addEdgeGraph k23Graph 0 1))
      (sum_lapEig_eq_two_mul_edges (addEdgeGraph k23Graph 0 1))
    change vonNeumannEntropy (fun i => lapEig (addEdgeGraph k23Graph 0 1) i / (2 * ((addEdgeGraph k23Graph 0 1).edgeFinset.card : ℝ))) = _
    rw [h, hm2]; simp_rw [heig2]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero, log2]
    norm_num; field_simp [ne_of_gt log2_pos_const]; ring
  rw [hS1, hS2, div_lt_div_iff₀ (mul_pos (by norm_num) log2_pos_const) (mul_pos (by norm_num) log2_pos_const)]
  have hint_ineq : (7 : ℝ) ^ 84 < (2 : ℝ) ^ 80 * (3 : ℝ) ^ 63 * (5 : ℝ) ^ 25 := by norm_num
  have hlog_ineq : Real.log ((7 : ℝ) ^ 84) < Real.log ((2 : ℝ) ^ 80 * (3 : ℝ) ^ 63 * (5 : ℝ) ^ 25) :=
    Real.log_lt_log (by positivity) hint_ineq
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog_ineq
  push_cast at hlog_ineq
  have hlog12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hlog14 : Real.log 14 = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog12, hlog14]
  have hlog2_pos := log2_pos_const
  nlinarith

end DairykoEntropy
