module

public import DairykoEntropy.StieltjesMaster

@[expose] public section

/-!
# Kirchhoff's Matrix-Tree Theorem and Spanning-Tree Bounds for Graph Classes

Proves Kirchhoff's Matrix-Tree Theorem completely from first principles in Lean 4:
1. `cauchy_binet`: `det (B * B^T) = sum_{|S| = r} (det (B|_S))^2` for any `r x m` real matrix `B`.
2. `kirchhoff_matrix_tree`: for every `n >= 2` and `G : SimpleGraph (Fin n)`,
   `prod_{i < n - 1} lapEigPos G i = n * spanningTreeCount G`.
3. Sharp combinatorial spanning-tree lower bounds:
   - `spanningTreeCount_tree`: `tau(T) = 1` for every tree `T`;
   - `spanningTreeCount_unicyclic`: `tau(G) >= 3` for every connected unicyclic graph (`m = n`);
   - `spanningTreeCount_bicyclic`: `tau(G) >= 8` for every connected bicyclic graph (`m = n + 1`).
-/

namespace DairykoEntropy

open scoped BigOperators Matrix
open Matrix SimpleGraph Finset

/-! ## Section 1: Cauchy-Binet Formula for Gram Matrices `B * B^T` -/

/-- Exact Cauchy-Binet formula for `det (B * B^T)` indexed over `r`-element subsets of `Fin m`. -/
theorem cauchy_binet_gram {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℝ) :
    (B * Bᵀ).det =
      ∑ S : {S : Finset (Fin m) // S.card = r},
        (Matrix.of fun i j : Fin r => B i (S.1.orderEmbOfFin S.2 j)).det ^ 2 := by
  -- Step 1: Expand det(B * B^T) via det_apply and Fintype.prod_sum
  have hexpand : (B * Bᵀ).det =
      ∑ f : Fin r → Fin m, (∏ i : Fin r, B i (f i)) * (Matrix.of fun i j : Fin r => B i (f j)).det := by
    rw [Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ • ∏ i : Fin r, (B * Bᵀ) (σ i) i =
          ∑ f : Fin r → Fin m, (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, (B (σ i) (f i) * B i (f i)) := by
      intro σ
      have hprod : ∏ i : Fin r, (B * Bᵀ) (σ i) i =
          ∑ f : Fin r → Fin m, ∏ i : Fin r, (B (σ i) (f i) * B i (f i)) := by
        have h1 : ∏ i : Fin r, (B * Bᵀ) (σ i) i =
            ∏ i : Fin r, ∑ e : Fin m, B (σ i) e * B i e :=
          Finset.prod_congr rfl fun i _ => by rw [Matrix.mul_apply]; rfl
        rw [h1]
        exact Fintype.prod_sum (fun i e => B (σ i) e * B i e)
      rw [Units.smul_def, hprod, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun σ _ => hterm σ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    simp only [Matrix.of_apply]
    ring
  rw [hexpand]
  -- Step 2: Drop non-injective f (repeated columns => det = 0)
  let injSet : Finset (Fin r → Fin m) := Finset.univ.filter Function.Injective
  have hdrop : ∑ f : Fin r → Fin m, (∏ i : Fin r, B i (f i)) * (Matrix.of fun i j : Fin r => B i (f j)).det =
      ∑ f ∈ injSet, (∏ i : Fin r, B i (f i)) * (Matrix.of fun i j : Fin r => B i (f j)).det := by
    refine (Finset.sum_subset (Finset.subset_univ injSet) fun f _ hf => ?_).symm
    have hnot : ¬Function.Injective f := fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨a, b, hfab, hab⟩
    have hdet0 : (Matrix.of fun i j : Fin r => B i (f j)).det = 0 :=
      Matrix.det_zero_of_column_eq hab (fun i => by simp [hfab])
    rw [hdet0, mul_zero]
  rw [hdrop]
  -- Step 3: Bijection between (S, τ) and injective f = (S.orderEmbOfFin) ∘ τ
  let pairToFun : {S : Finset (Fin m) // S.card = r} × Equiv.Perm (Fin r) → (Fin r → Fin m) :=
    fun p i => p.1.1.orderEmbOfFin p.1.2 (p.2 i)
  have hpair_mem : ∀ p, pairToFun p ∈ injSet := by
    rintro ⟨S, τ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.1.orderEmbOfFin S.2).injective.comp τ.injective⟩
  have hpair_inj : Function.Injective pairToFun := by
    rintro ⟨⟨S₁, hS₁⟩, τ₁⟩ ⟨⟨S₂, hS₂⟩, τ₂⟩ heq
    have himg : S₁ = S₂ := by
      have h1 : Finset.univ.image (pairToFun (⟨S₁, hS₁⟩, τ₁)) = S₁ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, pairToFun]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S₁ hS₁ (τ₁ i)
        · intro hx
          have hrange : x ∈ Set.range (S₁.orderEmbOfFin hS₁) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hrange with ⟨j, rfl⟩
          exact ⟨τ₁.symm j, by simp⟩
      have h2 : Finset.univ.image (pairToFun (⟨S₂, hS₂⟩, τ₂)) = S₂ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, pairToFun]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S₂ hS₂ (τ₂ i)
        · intro hx
          have hrange : x ∈ Set.range (S₂.orderEmbOfFin hS₂) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hrange with ⟨j, rfl⟩
          exact ⟨τ₂.symm j, by simp⟩
      rw [← h1, ← h2, heq]
    subst himg
    have hτ : τ₁ = τ₂ := by
      ext i
      have hfi := congrFun heq i
      exact congrArg Fin.val ((S₁.orderEmbOfFin hS₁).injective hfi)
    subst hτ; rfl
  have hpair_surj : ∀ f ∈ injSet, ∃ p, pairToFun p = f := by
    intro f hf
    have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    let S : Finset (Fin m) := Finset.univ.image f
    have hScard : S.card = r := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    have hrange : ∀ i : Fin r, f i ∈ Set.range (S.orderEmbOfFin hScard) := by
      intro i; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    let g : Fin r → Fin r := fun i => Classical.choose (hrange i)
    have hg_spec : ∀ i : Fin r, S.orderEmbOfFin hScard (g i) = f i := fun i =>
      Classical.choose_spec (hrange i)
    have hg_inj : Function.Injective g := by
      intro a b hab
      apply hfinj
      rw [← hg_spec a, ← hg_spec b, hab]
    let τ : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨(⟨S, hScard⟩, τ), ?_⟩
    funext i; exact hg_spec i
  -- Reindex sum over injSet as sum over (S, τ)
  have hsum_bij : ∑ f ∈ injSet, (∏ i : Fin r, B i (f i)) * (Matrix.of fun i j : Fin r => B i (f j)).det =
      ∑ S : {S : Finset (Fin m) // S.card = r}, ∑ τ : Equiv.Perm (Fin r),
        (∏ i : Fin r, B i (S.1.orderEmbOfFin S.2 (τ i))) *
          (Matrix.of fun i j : Fin r => B i (S.1.orderEmbOfFin S.2 (τ j))).det := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij pairToFun (fun p _ => hpair_mem p) (hpair_inj.injOn)
      (fun f hf => by rcases hpair_surj f hf with ⟨p, hp⟩; exact ⟨p, Finset.mem_univ p, hp⟩)
      (fun p _ => rfl)
  rw [hsum_bij]
  refine Finset.sum_congr rfl fun S _ => ?_
  set M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j : Fin r => B i (S.1.orderEmbOfFin S.2 j)
  have hperm : ∀ τ : Equiv.Perm (Fin r),
      (Matrix.of fun i j : Fin r => B i (S.1.orderEmbOfFin S.2 (τ j))).det =
        (Equiv.Perm.sign τ : ℤ) • M.det := by
    intro τ
    have heq : (Matrix.of fun i j : Fin r => B i (S.1.orderEmbOfFin S.2 (τ j))) = M.submatrix id τ := by
      ext i j; simp [M]
    rw [heq, Matrix.det_permute', zsmul_eq_mul]
  simp_rw [hperm, zsmul_eq_mul]
  have hfactor : ∑ τ : Equiv.Perm (Fin r), (∏ i : Fin r, B i (S.1.orderEmbOfFin S.2 (τ i))) *
      ((Equiv.Perm.sign τ : ℝ) * M.det) =
      (∑ τ : Equiv.Perm (Fin r), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin r, M i (τ i)) * M.det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [zsmul_eq_mul]; simp only [M, Matrix.of_apply]; ring
  rw [hfactor]
  have hdet_T : ∑ τ : Equiv.Perm (Fin r), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin r, M i (τ i) = M.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Units.smul_def]
    rfl
  rw [hdet_T, sq]

/-! ## Section 2: Oriented Incidence Matrix and Kirchhoff's Matrix-Tree Theorem -/

open Classical in
/-- Number of spanning trees `tau(G)` of a simple graph `G` on `Fin n`. -/
noncomputable def spanningTreeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Fintype.card {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree}

/-- Canonical orientation endpoints of an edge `e : Sym2 (Fin n)`: `(min, max)`. -/
def edgeMin {n : ℕ} : Sym2 (Fin n) → Fin n :=
  Sym2.lift ⟨fun a b => min a b, fun a b => min_comm a b⟩

def edgeMax {n : ℕ} : Sym2 (Fin n) → Fin n :=
  Sym2.lift ⟨fun a b => max a b, fun a b => max_comm a b⟩

lemma edgeMin_mk {n : ℕ} (a b : Fin n) : edgeMin s(a, b) = min a b := rfl
lemma edgeMax_mk {n : ℕ} (a b : Fin n) : edgeMax s(a, b) = max a b := rfl

lemma edgeMin_lt_edgeMax {n : ℕ} {e : Sym2 (Fin n)} (hnd : ¬e.IsDiag) :
    edgeMin e < edgeMax e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    rw [edgeMin_mk, edgeMax_mk]
    exact min_lt_max.mpr hab

lemma mem_edge_iff_eq_min_or_max {n : ℕ} {e : Sym2 (Fin n)} (v : Fin n) :
    v ∈ e ↔ v = edgeMin e ∨ v = edgeMax e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff, edgeMin_mk, edgeMax_mk]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, or_comm]

lemma edge_eq_mk_min_max {n : ℕ} (e : Sym2 (Fin n)) : e = s(edgeMin e, edgeMax e) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [edgeMin_mk, edgeMax_mk]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

/-- Oriented incidence entry `B(v, e)` for a non-diagonal edge `e` of `Fin n`. -/
def incEntry {n : ℕ} (v : Fin n) (e : Sym2 (Fin n)) : ℝ :=
  if v = edgeMin e then 1 else if v = edgeMax e then -1 else 0

/-- For any graph `G` on `Fin n` with edge list `E : Fin m ≃ G.edgeFinset`, the oriented
incidence matrix `B(v, j) = incEntry v (E j)` satisfies `B * B^T = G.lapMatrix ℝ`. -/
lemma incMatrix_mul_transpose_eq_lapMatrix {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin m ≃ G.edgeFinset) :
    let B : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun v j => incEntry v (E j).1
    B * Bᵀ = G.lapMatrix ℝ := by
  intro B
  ext u w
  rw [Matrix.mul_apply]
  have hsum : ∑ j : Fin m, B u j * Bᵀ j w = ∑ e ∈ G.edgeFinset, incEntry u e * incEntry w e := by
    rw [← Finset.sum_coe_sort G.edgeFinset (fun e => incEntry u e * incEntry w e)]
    exact Equiv.sum_comp E (fun e => incEntry u e.1 * incEntry w e.1)
  rw [hsum]
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.diagonal_apply, Matrix.of_apply]
  by_cases huw : u = w
  · subst huw
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero]
    have hterm : ∀ e ∈ G.edgeFinset, incEntry u e * incEntry u e = if u ∈ e then (1 : ℝ) else 0 := by
      intro e he
      have hnd : ¬e.IsDiag := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
      unfold incEntry
      by_cases h1 : u = edgeMin e
      · have hmem : u ∈ e := (mem_edge_iff_eq_min_or_max u).mpr (Or.inl h1)
        rw [ite_eq_left h1, ite_eq_left hmem, mul_one]
      · by_cases h2 : u = edgeMax e
        · have hmem : u ∈ e := (mem_edge_iff_eq_min_or_max u).mpr (Or.inr h2)
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hmem]; norm_num
        · have hmem : u ∉ e := fun hm => by
            rcases (mem_edge_iff_eq_min_or_max u).mp hm with h1' | h2' <;> [exact h1 h1'; exact h2 h2']
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hmem, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    have hfilt : G.edgeFinset.filter (fun e => u ∈ e) = G.incidenceFinset u := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset,
        SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
    rw [hfilt, SimpleGraph.card_incidenceFinset_eq_degree]
  · simp only [huw, ↓reduceIte, zero_sub]
    have hterm : ∀ e ∈ G.edgeFinset, incEntry u e * incEntry w e = if e = s(u, w) then (-1 : ℝ) else 0 := by
      intro e he
      have hnd : ¬e.IsDiag := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
      have hlt := edgeMin_lt_edgeMax hnd
      unfold incEntry
      by_cases h1 : u = edgeMin e
      · by_cases h2 : w = edgeMax e
        · have heq : e = s(u, w) := by rw [edge_eq_mk_min_max e, ← h1, ← h2]
          have hne : w ≠ edgeMin e := by rw [h2]; exact ne_of_gt hlt
          rw [ite_eq_left h1, ite_eq_right hne, ite_eq_left h2, ite_eq_left heq]; ring
        · have hne : e ≠ s(u, w) := by
            intro h
            have hmem : w ∈ e := by rw [h]; exact Sym2.mem_mk_right u w
            rcases (mem_edge_iff_eq_min_or_max w).mp hmem with hw1 | hw2
            · exact huw (h1.trans hw1.symm)
            · exact h2 hw2
          have hw1 : w ≠ edgeMin e := fun h => huw (h1.trans h.symm)
          rw [ite_eq_left h1, ite_eq_right hw1, ite_eq_right h2, ite_eq_right hne]; ring
      · by_cases h2 : u = edgeMax e
        · by_cases hw1 : w = edgeMin e
          · have heq : e = s(u, w) := by rw [edge_eq_mk_min_max e, ← hw1, ← h2, Sym2.eq_swap]
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hw1, ite_eq_left heq]; ring
          · have hne : e ≠ s(u, w) := by
              intro h
              have hmem : w ∈ e := by rw [h]; exact Sym2.mem_mk_right u w
              rcases (mem_edge_iff_eq_min_or_max w).mp hmem with hwa | hwb
              · exact hw1 hwa
              · exact huw (h2.trans hwb.symm)
            have hw2 : w ≠ edgeMax e := fun h => huw (h2.trans h.symm)
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hw1, ite_eq_right hw2, ite_eq_right hne]; ring
        · have hne : e ≠ s(u, w) := by
            intro h
            have hmem : u ∈ e := by rw [h]; exact Sym2.mem_mk_left u w
            rcases (mem_edge_iff_eq_min_or_max u).mp hmem with h1' | h2'
            · exact h1 h1'
            · exact h2 h2'
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hne]; ring
    rw [Finset.sum_congr rfl hterm]
    by_cases hadj : G.Adj u w
    · have hmem : s(u, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      rw [← Finset.add_sum_erase _ _ hmem, ite_eq_left rfl]
      have hrest : ∑ e ∈ G.edgeFinset.erase s(u, w), (if e = s(u, w) then (-1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun e he => ite_eq_right (Finset.mem_erase.mp he).1
      rw [hrest, add_zero, ite_eq_left hadj]
    · have hnot : s(u, w) ∉ G.edgeFinset := by simp [hadj]
      have hzero : ∑ e ∈ G.edgeFinset, (if e = s(u, w) then (-1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun e he => ite_eq_right (fun (h : e = s(u, w)) => hnot (h ▸ he))
      rw [hzero, ite_eq_right hadj, neg_zero]

/-- For any `m`-edge spanning subgraph `H` on `Fin (m + 1)` (given by a bijection
`f : Fin m → H.edgeFinset`), the reduced oriented incidence matrix dropping vertex `v₀`
has determinant squared equal to `1` if `H.IsTree` and `0` otherwise. -/
lemma reduced_incMatrix_det_sq {m : ℕ} :
    ∀ (H : SimpleGraph (Fin (m + 1))) [DecidableRel H.Adj] (v₀ : Fin (m + 1))
      (f : Fin m → Sym2 (Fin (m + 1))), Function.Injective f →
      (∀ j, f j ∈ H.edgeSet) → Nat.card H.edgeSet = m →
      (Matrix.of fun i j : Fin m => incEntry (v₀.succAbove i) (f j)).det ^ 2 =
      @ite ℝ H.IsTree (Classical.propDecidable _) 1 0 := by
  induction m with
  | zero =>
    intro H _ v₀ f _ _ _
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have htree : H.IsTree := SimpleGraph.IsTree.of_subsingleton
    rw [ite_eq_left htree]
    simp
  | succ k ih =>
    intro H _ v₀ f hf_inj hf_mem hcard
    have hcard_fin : H.edgeFinset.card = k + 1 := by
      have h1 : Nat.card H.edgeSet = H.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card]; simp [SimpleGraph.edgeFinset]
      omega
    have hf_mem_fin : ∀ j, f j ∈ H.edgeFinset := fun j => SimpleGraph.mem_edgeFinset.mpr (hf_mem j)
    have hf_surj : Finset.univ.image f = H.edgeFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he; rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact hf_mem_fin j
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hcard_fin]
    by_cases htree : H.IsTree
    · rw [ite_eq_left htree]
      · have : Nontrivial (Fin (k + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        obtain ⟨u₁, u₂, hu12, hd1, hd2⟩ := htree.exists_ne_and_degree_eq_one
        have hex_leaf : ∃ u : Fin (k + 2), u ≠ v₀ ∧ H.degree u = 1 := by
          by_cases h1 : u₁ = v₀
          · exact ⟨u₂, fun h => hu12 (h1.trans h.symm), hd2⟩
          · exact ⟨u₁, h1, hd1⟩
        obtain ⟨u, huv₀, hdeg_u⟩ := hex_leaf
        obtain ⟨i_u, hi_u⟩ := Fin.exists_succAbove_eq huv₀
        have hinc_card : (H.incidenceFinset u).card = 1 := by
          rw [SimpleGraph.card_incidenceFinset_eq_degree, hdeg_u]
        obtain ⟨e_u, he_u_eq⟩ := Finset.card_eq_one.mp hinc_card
        have he_u_mem : e_u ∈ H.edgeFinset := by
          have : e_u ∈ H.incidenceFinset u := by rw [he_u_eq]; simp
          exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_incidenceFinset.mp this).1
        have he_u_img : e_u ∈ Finset.univ.image f := by rw [hf_surj]; exact he_u_mem
        rcases Finset.mem_image.mp he_u_img with ⟨j_u, _, hj_u⟩
        set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
          Matrix.of fun i j => incEntry (v₀.succAbove i) (f j)
        have hrow_zero : ∀ j : Fin (k + 1), j ≠ j_u → M i_u j = 0 := by
          intro j hjj
          dsimp [M]; rw [hi_u]
          have hnot_inc : f j ∉ H.incidenceFinset u := by
            rw [he_u_eq, Finset.mem_singleton]
            intro heq; exact hjj (hf_inj (heq.trans hj_u.symm))
          have hu_not : u ∉ f j := fun hmem =>
            hnot_inc (SimpleGraph.mem_incidenceFinset.mpr ⟨hf_mem j, hmem⟩)
          rw [mem_edge_iff_eq_min_or_max] at hu_not
          push Not at hu_not
          simp [incEntry, hu_not.1, hu_not.2]
        have hrow_pm1 : (M i_u j_u) ^ 2 = 1 := by
          dsimp [M]; rw [hi_u, hj_u]
          have hnd : ¬e_u.IsDiag := H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he_u_mem)
          have hlt := edgeMin_lt_edgeMax hnd
          have hu_in : u ∈ e_u := by
            have : e_u ∈ H.incidenceFinset u := by rw [he_u_eq]; simp
            exact (SimpleGraph.mem_incidenceFinset.mp this).2
          rcases (mem_edge_iff_eq_min_or_max u).mp hu_in with h1 | h2
          · simp [incEntry, h1]
          · have hne : u ≠ edgeMin e_u := by rw [h2]; exact ne_of_gt hlt
            rw [incEntry, ite_eq_right hne, ite_eq_left h2]; norm_num
        have hdet_sq_step : M.det ^ 2 = (M.submatrix i_u.succAbove j_u.succAbove).det ^ 2 := by
          rw [Matrix.det_succ_row M i_u]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_u)]
          have hrest : ∑ j ∈ Finset.univ.erase j_u,
              (-1 : ℝ) ^ (i_u.1 + j.1) * M i_u j * (M.submatrix i_u.succAbove j.succAbove).det = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [hrow_zero j (Finset.mem_erase.mp hj).1, mul_zero, zero_mul]
          rw [hrest, add_zero, mul_pow, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
          norm_num [hrow_pm1]
        change M.det ^ 2 = 1
        rw [hdet_sq_step]
        let H' : SimpleGraph (Fin (k + 1)) := H.comap (u.succAboveOrderEmb.toEmbedding)
        have hH'_conn : H'.Connected := by
          have hcomp := htree.connected.induce_compl_singleton_of_degree_eq_one hdeg_u
          let e_comp : Fin (k + 1) ≃ ({u}ᶜ : Set (Fin (k + 2))) :=
            { toFun := fun a => ⟨u.succAbove a, Fin.succAbove_ne u a⟩
              invFun := fun b => Classical.choose (Fin.exists_succAbove_eq b.2)
              left_inv := fun a => Fin.succAbove_right_injective
                (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne u a)))
              right_inv := fun b => Subtype.ext (Classical.choose_spec (Fin.exists_succAbove_eq b.2)) }
          have hiso : H' ≃g H.induce ({u}ᶜ : Set (Fin (k + 2))) :=
            { toEquiv := e_comp
              map_rel_iff' := fun {a b} => Iff.rfl }
          exact hiso.symm.connected_iff.mp hcomp
        have hH'_acyc : H'.IsAcyclic := htree.isAcyclic.comap
          ⟨u.succAbove, fun h => h⟩ Fin.succAbove_right_injective
        have hH'_tree : H'.IsTree := ⟨hH'_conn, hH'_acyc⟩
        have hH'_card : H'.edgeFinset.card = k := by
          have h1 := hH'_tree.card_edgeFinset
          rw [Fintype.card_fin] at h1; omega
        have hf'_in : ∀ l : Fin k, u ∉ f (j_u.succAbove l) := by
          intro l hmem
          have hinc : f (j_u.succAbove l) ∈ H.incidenceFinset u :=
            SimpleGraph.mem_incidenceFinset.mpr ⟨hf_mem _, hmem⟩
          rw [he_u_eq, Finset.mem_singleton] at hinc
          exact (Fin.succAbove_ne j_u l) (hf_inj (hinc.trans hj_u.symm))
        let pullVert : {x : Fin (k + 2) // x ≠ u} → Fin (k + 1) :=
          fun x => Classical.choose (Fin.exists_succAbove_eq x.2)
        have hpull_spec : ∀ x : {x : Fin (k + 2) // x ≠ u}, u.succAbove (pullVert x) = x.1 :=
          fun x => Classical.choose_spec (Fin.exists_succAbove_eq x.2)
        let f' : Fin k → Sym2 (Fin (k + 1)) := fun l =>
          let e := f (j_u.succAbove l)
          have hne1 : edgeMin e ≠ u := fun h => hf'_in l ((mem_edge_iff_eq_min_or_max u).mpr (Or.inl h.symm))
          have hne2 : edgeMax e ≠ u := fun h => hf'_in l ((mem_edge_iff_eq_min_or_max u).mpr (Or.inr h.symm))
          s(pullVert ⟨edgeMin e, hne1⟩, pullVert ⟨edgeMax e, hne2⟩)
        have hf'_map : ∀ l : Fin k, Sym2.map u.succAbove (f' l) = f (j_u.succAbove l) := by
          intro l
          dsimp [f']
          rw [hpull_spec, hpull_spec]
          exact (edge_eq_mk_min_max _).symm
        have hf'_inj : Function.Injective f' := by
          intro l₁ l₂ heq
          have h1 := congrArg (Sym2.map u.succAbove) heq
          rw [hf'_map, hf'_map] at h1
          exact Fin.succAbove_right_injective (hf_inj h1)
        have hf'_mem : ∀ l : Fin k, f' l ∈ H'.edgeSet := by
          intro l
          dsimp [f', H']
          change H.Adj (u.succAbove (pullVert _)) (u.succAbove (pullVert _))
          rw [hpull_spec, hpull_spec]
          have hmem := hf_mem (j_u.succAbove l)
          rwa [edge_eq_mk_min_max (f (j_u.succAbove l))] at hmem
        have hH'_card_nat : Nat.card H'.edgeSet = k := by
          rw [Nat.card_eq_fintype_card]; simpa [SimpleGraph.edgeFinset] using hH'_card
        obtain ⟨v₀', hv₀'⟩ := Fin.exists_succAbove_eq huv₀.symm
        have hIH := ih H' v₀' f' hf'_inj hf'_mem hH'_card_nat
        rw [ite_eq_left hH'_tree] at hIH
        have hinc_map : ∀ (a : Fin (k + 1)) (e' : Sym2 (Fin (k + 1))),
            incEntry (u.succAbove a) (Sym2.map u.succAbove e') = incEntry a e' := by
          intro a e'
          induction e' using Sym2.ind with
          | _ x y =>
            rw [Sym2.map_mk]
            have hmono := u.succAboveOrderEmb.strictMono
            have hmin : edgeMin s(u.succAbove x, u.succAbove y) = u.succAbove (edgeMin s(x, y)) := by
              rw [edgeMin_mk, edgeMin_mk]
              exact (hmono.monotone.map_min).symm
            have hmax : edgeMax s(u.succAbove x, u.succAbove y) = u.succAbove (edgeMax s(x, y)) := by
              rw [edgeMax_mk, edgeMax_mk]
              exact (hmono.monotone.map_max).symm
            unfold incEntry
            rw [hmin, hmax]
            simp only [Fin.succAbove_right_injective.eq_iff]
        have hex_ρ : ∀ i : Fin k, ∃ i' : Fin k,
            v₀.succAbove (i_u.succAbove i) = u.succAbove (v₀'.succAbove i') := by
          intro i
          set w := v₀.succAbove (i_u.succAbove i)
          have hwu : w ≠ u := by
            rw [← hi_u]
            exact fun h => Fin.succAbove_ne i_u i (Fin.succAbove_right_injective h)
          obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hwu
          have hav₀' : a ≠ v₀' := by
            intro h
            have : w = v₀ := by rw [← ha, h, hv₀']
            exact Fin.succAbove_ne v₀ (i_u.succAbove i) this
          obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hav₀'
          exact ⟨i', by rw [hi', ha]⟩
        let ρFun : Fin k → Fin k := fun i => Classical.choose (hex_ρ i)
        have hρ_spec : ∀ i : Fin k,
            v₀.succAbove (i_u.succAbove i) = u.succAbove (v₀'.succAbove (ρFun i)) :=
          fun i => Classical.choose_spec (hex_ρ i)
        have hρ_inj : Function.Injective ρFun := by
          intro a b hab
          have h1 : v₀.succAbove (i_u.succAbove a) = v₀.succAbove (i_u.succAbove b) := by
            rw [hρ_spec a, hρ_spec b, hab]
          exact Fin.succAbove_right_injective (Fin.succAbove_right_injective h1)
        let ρ : Equiv.Perm (Fin k) := Equiv.ofBijective ρFun (Finite.injective_iff_bijective.mp hρ_inj)
        set M' : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => incEntry (v₀'.succAbove i) (f' j)
        have hsub_eq : M.submatrix i_u.succAbove j_u.succAbove = M'.submatrix ρ id := by
          ext i j
          simp only [Matrix.submatrix_apply, id_eq, M, M', Matrix.of_apply]
          change incEntry (v₀.succAbove (i_u.succAbove i)) (f (j_u.succAbove j)) =
            incEntry (v₀'.succAbove (ρFun i)) (f' j)
          rw [hρ_spec i, ← hf'_map j, hinc_map]
        rw [hsub_eq, Matrix.det_permute, mul_pow]
        have hsign_sq : ((Equiv.Perm.sign ρ : ℤ) : ℝ) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
        rw [hsign_sq, one_mul]
        exact hIH
    · rw [ite_eq_right htree]
      have hnot_conn : ¬H.Connected := by
        intro hconn
        apply htree
        have : Nonempty (Fin (k + 2)) := ⟨v₀⟩
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hconn, ?_⟩
        have hedge : Nat.card H.edgeSet = k + 1 := hcard
        rw [hedge, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hex_unreach : ∃ w₀ : Fin (k + 2), ¬H.Reachable v₀ w₀ := by
        by_contra h; push Not at h
        have : Nonempty (Fin (k + 2)) := ⟨v₀⟩
        exact hnot_conn (SimpleGraph.Connected.mk fun a b => (h a).symm.trans (h b))
      rcases hex_unreach with ⟨w₀, hw₀⟩
      have hw₀_ne : w₀ ≠ v₀ := by intro h; subst h; exact hw₀ (SimpleGraph.Reachable.refl w₀)
      obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hw₀_ne
      let c : Fin (k + 1) → ℝ := fun i => if H.Reachable w₀ (v₀.succAbove i) then 1 else 0
      have hc_ne : c ≠ 0 := by
        intro h0
        have hi0 : c i₀ = 0 := congrFun h0 i₀
        dsimp [c] at hi0; rw [hi₀] at hi0
        simp at hi0
      set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j => incEntry (v₀.succAbove i) (f j)
      have hcM : c ᵥ* M = 0 := by
        ext j
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Matrix.of_apply]
        set e := f j
        have he_mem : e ∈ H.edgeSet := hf_mem j
        have hnd : ¬e.IsDiag := H.not_isDiag_of_mem_edgeSet he_mem
        have hlt := edgeMin_lt_edgeMax hnd
        have hadj : H.Adj (edgeMin e) (edgeMax e) := by
          have h := he_mem
          rwa [edge_eq_mk_min_max e] at h
        by_cases hreach : H.Reachable w₀ (edgeMin e)
        · have hreach2 : H.Reachable w₀ (edgeMax e) := hreach.trans hadj.reachable
          have hne1 : edgeMin e ≠ v₀ := fun h => hw₀ (h ▸ hreach).symm
          have hne2 : edgeMax e ≠ v₀ := fun h => hw₀ (h ▸ hreach2).symm
          obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hne1
          obtain ⟨i₂, hi₂⟩ := Fin.exists_succAbove_eq hne2
          have hi12 : i₁ ≠ i₂ := fun h => ne_of_lt hlt (hi₁.symm.trans (h ▸ hi₂))
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i₂⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, c i * incEntry (v₀.succAbove i) e = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have h1 : v₀.succAbove i ≠ edgeMax e := by
              rw [← hi₂]; exact fun h => (Finset.mem_erase.mp hi).1 (Fin.succAbove_right_injective h)
            have h2 : v₀.succAbove i ≠ edgeMin e := by
              rw [← hi₁]; exact fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.succAbove_right_injective h)
            simp [incEntry, h1, h2]
          rw [hrest, add_zero]
          dsimp [c]; rw [hi₁, hi₂]
          simp [hreach, hreach2, incEntry, ne_of_gt hlt]
        · have hreach2 : ¬H.Reachable w₀ (edgeMax e) := fun h => hreach (h.trans hadj.symm.reachable)
          refine Finset.sum_eq_zero fun i _ => ?_
          dsimp [c, incEntry]
          by_cases h1 : v₀.succAbove i = edgeMin e
          · rw [h1, ite_eq_right hreach, zero_mul]
          · by_cases h2 : v₀.succAbove i = edgeMax e
            · rw [h2, ite_eq_right hreach2, zero_mul]
            · simp [h1, h2]
      have hdet0 : M.det = 0 := by
        rw [← Matrix.det_transpose]
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        exact ⟨c, hc_ne, by simpa [Matrix.mulVec_transpose] using hcM⟩
      change M.det ^ 2 = 0
      rw [hdet0, zero_pow two_ne_zero]

/-- **Kirchhoff's Matrix-Tree Theorem (cofactor form)**:
Every `m x m` principal minor of `L(G)` on `Fin (m + 1)` equals `spanningTreeCount G`. -/
theorem lapMatrix_principal_minor_eq_spanningTreeCount {m : ℕ}
    (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj] (v₀ : Fin (m + 1)) :
    ((G.lapMatrix ℝ).submatrix v₀.succAbove v₀.succAbove).det = (spanningTreeCount G : ℝ) := by
  classical
  let E : Fin G.edgeFinset.card ≃ G.edgeFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  let B : Matrix (Fin (m + 1)) (Fin G.edgeFinset.card) ℝ :=
    Matrix.of fun v j => incEntry v (E j).1
  let B₀ : Matrix (Fin m) (Fin G.edgeFinset.card) ℝ := B.submatrix v₀.succAbove id
  have hBB : B₀ * B₀ᵀ = (G.lapMatrix ℝ).submatrix v₀.succAbove v₀.succAbove := by
    have hfull := incMatrix_mul_transpose_eq_lapMatrix G E
    ext i j
    simp only [B₀, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
    have h := congrFun (congrFun hfull (v₀.succAbove i)) (v₀.succAbove j)
    simpa [B, Matrix.mul_apply, Matrix.transpose_apply] using h
  rw [← hBB, cauchy_binet_gram B₀]
  let mkGraph : {S : Finset (Fin G.edgeFinset.card) // S.card = m} → SimpleGraph (Fin (m + 1)) :=
    fun S => SimpleGraph.fromEdgeSet (((S.1.image (fun j => (E j).1)) : Finset (Sym2 (Fin (m + 1)))) : Set (Sym2 (Fin (m + 1))))
  have hmk_le : ∀ S, mkGraph S ≤ G := by
    intro S a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases Finset.mem_image.mp hab.1 with ⟨j, _, hj⟩
    have hmem := SimpleGraph.mem_edgeFinset.mp (E j).2
    rwa [hj] at hmem
  have hmk_edges : ∀ S, (mkGraph S).edgeFinset = S.1.image (fun j => (E j).1) := by
    intro S
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, mkGraph, Finset.mem_image]
      change (s(a, b) ∈ S.1.image (fun j => (E j).1) ∧ a ≠ b) ↔ ∃ j ∈ S.1, (E j).1 = s(a, b)
      constructor
      · rintro ⟨hmem, _⟩; exact Finset.mem_image.mp hmem
      · rintro ⟨j, hj, heq⟩
        refine ⟨Finset.mem_image.mpr ⟨j, hj, heq⟩, ?_⟩
        have hnd := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (E j).2)
        rw [heq] at hnd
        simpa [Sym2.mk_isDiag_iff] using hnd
  have hEinj : Function.Injective (fun j : Fin G.edgeFinset.card => (E j).1) :=
    fun a b h => E.injective (Subtype.ext h)
  have hterm : ∀ S : {S : Finset (Fin G.edgeFinset.card) // S.card = m},
      (Matrix.of fun i j : Fin m => B₀ i (S.1.orderEmbOfFin S.2 j)).det ^ 2 =
        if (mkGraph S).IsTree then (1 : ℝ) else 0 := by
    intro S
    let f : Fin m → Sym2 (Fin (m + 1)) := fun j => (E (S.1.orderEmbOfFin S.2 j)).1
    have hf_inj : Function.Injective f := hEinj.comp (S.1.orderEmbOfFin S.2).injective
    have hf_mem : ∀ j : Fin m, f j ∈ (mkGraph S).edgeSet := by
      intro j
      rw [← SimpleGraph.mem_edgeFinset, hmk_edges S]
      exact Finset.mem_image.mpr ⟨S.1.orderEmbOfFin S.2 j, Finset.orderEmbOfFin_mem S.1 S.2 j, rfl⟩
    have hcard : Nat.card (mkGraph S).edgeSet = m := by
      rw [Nat.card_eq_fintype_card]
      have h1 : Fintype.card (mkGraph S).edgeSet = (mkGraph S).edgeFinset.card := by
        simp [SimpleGraph.edgeFinset]
      rw [h1, hmk_edges S, Finset.card_image_of_injective _ hEinj, S.2]
    exact reduced_incMatrix_det_sq (mkGraph S) v₀ f hf_inj hf_mem hcard
  simp_rw [hterm, Finset.sum_boole]
  norm_cast
  unfold spanningTreeCount
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective
    (fun x : {S : {S : Finset (Fin G.edgeFinset.card) // S.card = m} // (mkGraph S).IsTree} =>
      (⟨mkGraph x.1, hmk_le x.1, x.2⟩ : {T : SimpleGraph (Fin (m + 1)) // T ≤ G ∧ T.IsTree}))
    ⟨?_, ?_⟩
  · rintro ⟨⟨S₁, hS₁⟩, ht₁⟩ ⟨⟨S₂, hS₂⟩, ht₂⟩ heq
    have hGeq : mkGraph ⟨S₁, hS₁⟩ = mkGraph ⟨S₂, hS₂⟩ := congrArg Subtype.val heq
    have hedge_eq : (mkGraph ⟨S₁, hS₁⟩).edgeFinset = (mkGraph ⟨S₂, hS₂⟩).edgeFinset := by
      ext e; simp only [SimpleGraph.mem_edgeFinset]; rw [hGeq]
    rw [hmk_edges, hmk_edges] at hedge_eq
    have hS_eq : S₁ = S₂ := by
      ext j
      have h1 : (E j).1 ∈ S₁.image (fun k => (E k).1) ↔ (E j).1 ∈ S₂.image (fun k => (E k).1) := by
        rw [hedge_eq]
      simpa [Subtype.val_injective.eq_iff, E.injective.eq_iff] using h1
    subst hS_eq; rfl
  · rintro ⟨T, hTle, hT⟩
    have hT_card : T.edgeFinset.card = m := by
      have h1 := hT.card_edgeFinset; rw [Fintype.card_fin] at h1; omega
    have hT_sub : T.edgeFinset ⊆ G.edgeFinset := fun e he => by
      induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hTle (SimpleGraph.mem_edgeFinset.mp he))
    let S : Finset (Fin G.edgeFinset.card) := Finset.univ.filter (fun j => (E j).1 ∈ T.edgeFinset)
    have hS_img : S.image (fun j => (E j).1) = T.edgeFinset := by
      ext e
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro he
        refine ⟨E.symm ⟨e, hT_sub he⟩, ?_, ?_⟩
        · simpa using he
        · simp
    have hS_card : S.card = m := by
      have h1 := congrArg Finset.card hS_img
      rw [Finset.card_image_of_injective _ hEinj, hT_card] at h1
      exact h1
    have hmk_eq : mkGraph ⟨S, hS_card⟩ = T := by
      ext a b
      have he : (mkGraph ⟨S, hS_card⟩).edgeFinset = T.edgeFinset := by
        rw [hmk_edges, hS_img]
      have hmem : s(a, b) ∈ (mkGraph ⟨S, hS_card⟩).edgeFinset ↔ s(a, b) ∈ T.edgeFinset := by rw [he]
      simpa [SimpleGraph.mem_edgeFinset] using hmem
    refine ⟨⟨⟨S, hS_card⟩, by rw [hmk_eq]; exact hT⟩, Subtype.ext hmk_eq⟩

/-- **Kirchhoff's Matrix-Tree Theorem (spectral product form)**:
For every `n >= 2` and `G : SimpleGraph (Fin n)`,
`prod_{i : Fin (n - 1)} lapEigPos G i = n * spanningTreeCount G`. -/
theorem kirchhoff_matrix_tree {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∏ i : Fin (n - 1), lapEigPos G i = (n : ℝ) * (spanningTreeCount G : ℝ) := by
  cases n with
  | zero => omega
  | succ m =>
    have hprod_eq : ∏ i : Fin (m + 1 - 1), lapEigPos G i = lapCoeff G m := by
      have h0 := shiftedPoly_lapEigPos_eq_sum_lapCoeff (by omega : 0 < m + 1) G 0
      have hL : shiftedPoly (lapEigPos G) 0 = ∏ i : Fin (m + 1 - 1), lapEigPos G i := by
        unfold shiftedPoly; simp
      rw [hL] at h0
      rw [h0, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : m < m + 1))]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hrest : ∑ k ∈ (Finset.range (m + 1)).erase m, lapCoeff G k * (0 : ℝ) ^ (m - k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ m := (Finset.mem_erase.mp hk).1
        have hlt : k < m + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
        rw [zero_pow (by omega), mul_zero]
      rw [hrest, add_zero]
    rw [hprod_eq]
    unfold lapCoeff
    have hchar := Matrix.charpoly_coeff_eq_sum_minors (G.lapMatrix ℝ) m (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at hchar
    rw [hchar, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
    have hbij : ∑ s ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard m,
        ((G.lapMatrix ℝ).submatrix (Subtype.val : s → Fin (m + 1)) (Subtype.val : s → Fin (m + 1))).det =
        ∑ v : Fin (m + 1), ((G.lapMatrix ℝ).submatrix v.succAbove v.succAbove).det := by
      symm
      refine Finset.sum_nbij (fun v : Fin (m + 1) => Finset.univ.erase v)
        (fun v _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]; omega⟩)
        (fun a _ b _ hab => by
          dsimp only at hab
          by_contra hne
          have ha : a ∉ Finset.univ.erase a := Finset.notMem_erase a _
          rw [hab] at ha
          exact ha (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩))
        (fun s hs => by
          have hsc : s.card = m := (Finset.mem_powersetCard.mp hs).2
          have hcompl : (Finset.univ \ s).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hsc]; omega
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompl
          refine ⟨v, Finset.mem_univ v, ?_⟩
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          have hiff : x ∈ Finset.univ \ s ↔ x = v := by rw [hv, Finset.mem_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hiff
          tauto)
        (fun v _ => ?_)
      let e : Fin m ≃ (Finset.univ.erase v : Finset (Fin (m + 1))) :=
        { toFun := fun i => ⟨v.succAbove i, Finset.mem_erase.mpr ⟨Fin.succAbove_ne v i, Finset.mem_univ _⟩⟩
          invFun := fun x => Classical.choose (Fin.exists_succAbove_eq (Finset.mem_erase.mp x.2).1)
          left_inv := fun i => Fin.succAbove_right_injective
            (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne v i)))
          right_inv := fun x => Subtype.ext
            (Classical.choose_spec (Fin.exists_succAbove_eq (Finset.mem_erase.mp x.2).1)) }
      have hsub : (G.lapMatrix ℝ).submatrix v.succAbove v.succAbove =
          ((G.lapMatrix ℝ).submatrix (Subtype.val : ↥(Finset.univ.erase v) → Fin (m + 1))
            Subtype.val).reindex e.symm e.symm := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
        rfl
      rw [hsub, Matrix.det_reindex_self]
    rw [hbij]
    simp_rw [lapMatrix_principal_minor_eq_spanningTreeCount G]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; rfl

/-! ## Section 3: Exact Spanning-Tree Lower Bounds for Trees, Unicyclic, and Bicyclic Graphs -/

/-- Every tree `T` on `Fin n` has `spanningTreeCount T = 1`. -/
theorem spanningTreeCount_tree {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    spanningTreeCount T = 1 := by
  classical
  unfold spanningTreeCount
  refine Fintype.card_eq_one_iff.mpr ⟨⟨T, le_rfl, hT⟩, ?_⟩
  rintro ⟨T', hT'le, hT'⟩
  apply Subtype.ext
  have hcard1 := hT.card_edgeFinset
  have hcard2 := hT'.card_edgeFinset
  have hsub : T'.edgeFinset ⊆ T.edgeFinset := fun e he => by
    induction e using Sym2.ind with
    | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hT'le (SimpleGraph.mem_edgeFinset.mp he))
  have heq_edges : T'.edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  ext a b
  have hiff : s(a, b) ∈ T'.edgeFinset ↔ s(a, b) ∈ T.edgeFinset := by rw [heq_edges]
  simpa [SimpleGraph.mem_edgeFinset] using hiff

/-- Splitting an edge-simple walk (trail) at an edge `f ∈ p.edges` yields prefix and suffix walks
avoiding `f` and preserving any edge-avoidance property `g ∉ p.edges`. -/
lemma walk_split_at_edge {n : ℕ} {T : SimpleGraph (Fin n)} {u v : Fin n}
    (p : T.Walk u v) (hnodup : p.edges.Nodup) {f : Sym2 (Fin n)} (hf : f ∈ p.edges) :
    ∃ (a b : Fin n) (p₁ : T.Walk u a) (p₂ : T.Walk b v),
      s(a, b) = f ∧ f ∉ p₁.edges ∧ f ∉ p₂.edges ∧
      (∀ g, g ∉ p.edges → g ∉ p₁.edges ∧ g ∉ p₂.edges) := by
  induction p with
  | nil => simp at hf
  | @cons w₁ w₂ w₃ hadj q ihq =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, List.nodup_cons] at hf hnodup
    rcases hf with rfl | hf_q
    · refine ⟨w₁, w₂, .nil, q, rfl, by simp, hnodup.1, fun g hg => ?_⟩
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hg
      exact ⟨by simp, hg.2⟩
    · obtain ⟨a, b, p₁, p₂, hab, h1, h2, havoid⟩ := ihq hnodup.2 hf_q
      refine ⟨a, b, .cons hadj p₁, p₂, hab, ?_, h2, fun g hg => ?_⟩
      · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨fun heq => hnodup.1 (heq ▸ hf_q), h1⟩
      · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hg
        obtain ⟨hg1, hg2⟩ := havoid g hg.2
        exact ⟨by simp [SimpleGraph.Walk.edges_cons, hg.1, hg1], hg2⟩

/-- Helper: in `G.deleteEdges S`, `e ∈ (G.deleteEdges S).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ S`. -/
lemma mem_edgeSet_deleteEdges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Sym2 (Fin n)))
    (e : Sym2 (Fin n)) :
    e ∈ (G.deleteEdges S).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ S := by
  rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]

/-- Fundamental cycle edge swap: given a tree `T`, a non-edge `e = s(u, v) ∉ E(T)` (`u ≠ v`),
and any edge `f` on the unique `T`-path `p` from `u` to `v`, replacing `f` by `e` produces a tree! -/
lemma tree_edge_swap_isTree {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬T.Adj u v)
    (p : T.Walk u v) (hp : p.IsPath) {f : Sym2 (Fin n)} (hf : f ∈ p.edges) :
    ((T.deleteEdges {f}) ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsTree := by
  classical
  set T' : SimpleGraph (Fin n) := (T.deleteEdges {f}) ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hf_mem : f ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet hf)
  have hf_ne : f ≠ s(u, v) := fun heq => hnot (SimpleGraph.mem_edgeFinset.mp (heq ▸ hf_mem))
  have hT'_adj : ∀ a b : Fin n, T'.Adj a b ↔ (T.Adj a b ∧ s(a, b) ≠ f) ∨ (s(a, b) = s(u, v) ∧ a ≠ b) := by
    intro a b
    simp only [T', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff]
  have hT'_edges : T'.edgeFinset = insert s(u, v) (T.edgeFinset.erase f) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase]
      change T'.Adj a b ↔ s(a, b) = s(u, v) ∨ s(a, b) ≠ f ∧ T.Adj a b
      rw [hT'_adj a b]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, by rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]⟩
        · exact Or.inl ⟨h2, h1⟩
  have hT'_card : T'.edgeFinset.card = T.edgeFinset.card := by
    rw [hT'_edges, Finset.card_insert_of_notMem (by simp [hnot]), Finset.card_erase_of_mem hf_mem]
    have hpos : 1 ≤ T.edgeFinset.card := Finset.card_pos.mpr ⟨f, hf_mem⟩
    omega
  have hT'_conn : T'.Connected := by
    have : Nonempty (Fin n) := ⟨u⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hedge_reach : ∀ x y : Fin n, T.Adj x y → T'.Reachable x y := by
      intro x y hxy
      by_cases hfe : s(x, y) = f
      · obtain ⟨a₁, b₁, p₁, p₂, hab, hf1, hf2, _⟩ := walk_split_at_edge p hp.isTrail.edges_nodup hf
        have hwalk_T' : ∀ {z₁ z₂ : Fin n} (q : T.Walk z₁ z₂), f ∉ q.edges → T'.Reachable z₁ z₂ := by
          intro z₁ z₂ q hq
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons c₁ c₂ c₃ hc q' ihq' =>
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hq
            have hc' : T'.Adj c₁ c₂ := (hT'_adj c₁ c₂).mpr (Or.inl ⟨hc, Ne.symm hq.1⟩)
            exact hc'.reachable.trans (ihq' hq.2)
        have huv' : T'.Adj u v := (hT'_adj u v).mpr (Or.inr ⟨rfl, huv⟩)
        have ha1b1 : T'.Reachable a₁ b₁ :=
          (hwalk_T' p₁ hf1).symm.trans (huv'.reachable.trans (hwalk_T' p₂ hf2).symm)
        have hab_xy : s(a₁, b₁) = s(x, y) := hab.trans hfe.symm
        rcases Sym2.eq_iff.mp hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ha1b1
        · exact ha1b1.symm
      · exact SimpleGraph.Adj.reachable ((hT'_adj x y).mpr (Or.inl ⟨hxy, hfe⟩))
    rcases hT.connected.preconnected a b with ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ihw => exact (hedge_reach _ _ hadj).trans ihw
  have : Nonempty (Fin n) := ⟨u⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hT'_conn, ?_⟩
  have h1 : Nat.card T'.edgeSet = T'.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]; simp [SimpleGraph.edgeFinset]
  have h2 := hT.card_edgeFinset
  rw [h1, hT'_card, Nat.card_eq_fintype_card]
  omega

/-- Every simple path `p` from `u` to `v` in a graph where `u != v` and `¬G.Adj u v`
has at least 2 distinct edges (`2 <= p.edges.toFinset.card`). -/
lemma path_edges_card_ge_two {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (huv : u ≠ v) (hnot : ¬G.Adj u v) (p : G.Walk u v) (hp : p.IsPath) :
    2 ≤ p.edges.toFinset.card := by
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj q =>
    cases q with
    | nil => exact absurd hadj hnot
    | cons _ _ => simp

/-- Every connected unicyclic graph (`m = n`) has at least 3 spanning trees (`tau(G) >= 3`). -/
theorem spanningTreeCount_unicyclic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hm : G.edgeFinset.card = n) :
    3 ≤ spanningTreeCount G := by
  classical
  obtain ⟨T₀, hT₀le, hT₀⟩ := hconn.exists_isTree_le
  have hT₀_card : T₀.edgeFinset.card = n - 1 := by
    have h1 := hT₀.card_edgeFinset; rw [Fintype.card_fin] at h1
    have hn : 1 ≤ n := by
      have := hconn.nonempty; rw [← Fintype.card_pos_iff, Fintype.card_fin] at this; omega
    omega
  have hT₀_sub : T₀.edgeFinset ⊆ G.edgeFinset := fun e he => by
    induction e using Sym2.ind with
    | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hT₀le (SimpleGraph.mem_edgeFinset.mp he))
  have hex_e : ∃ e ∈ G.edgeFinset, e ∉ T₀.edgeFinset := by
    by_contra h; push Not at h
    have := Finset.card_le_card h
    have hn : 1 ≤ n := by
      have := hconn.nonempty; rw [← Fintype.card_pos_iff, Fintype.card_fin] at this; omega
    omega
  rcases hex_e with ⟨e₀, he₀G, he₀T⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have huv_adj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀G
    have huv_ne : u ≠ v := huv_adj.ne
    have hnot : ¬T₀.Adj u v := fun h => he₀T (SimpleGraph.mem_edgeFinset.mpr h)
    obtain ⟨p, hp, _⟩ := hT₀.existsUnique_path u v
    -- Every edge in insert s(u, v) p.edges.toFinset produces a distinct spanning tree G.deleteEdges {f}!
    let C : Finset (Sym2 (Fin n)) := insert s(u, v) p.edges.toFinset
    have hC_card : 3 ≤ C.card := by
      have hnot_in : s(u, v) ∉ p.edges.toFinset := by
        intro hmem
        have := p.edges_subset_edgeSet (List.mem_toFinset.mp hmem)
        exact he₀T (SimpleGraph.mem_edgeFinset.mpr this)
      rw [Finset.card_insert_of_notMem hnot_in]
      have h2 := path_edges_card_ge_two huv_ne hnot p hp
      omega
    -- G = T₀ ⊔ fromEdgeSet {s(u, v)} since |E(G)| = |E(T₀)| + 1!
    have hG_edges : G.edgeFinset = insert s(u, v) T₀.edgeFinset := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact he₀G
        · exact hT₀_sub hxT
      · rw [Finset.card_insert_of_notMem he₀T, hT₀_card, hm]
        have hn : 1 ≤ n := by
          have := hconn.nonempty; rw [← Fintype.card_pos_iff, Fintype.card_fin] at this; omega
        omega
    let mkTree : C → {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree} := fun ⟨f, hf⟩ =>
      ⟨G.deleteEdges {f}, SimpleGraph.deleteEdges_le _, by
        rcases Finset.mem_insert.mp hf with rfl | hfp
        · have heq : G.deleteEdges {s(u, v)} = T₀ := by
            ext a b
            have h1 : s(a, b) ∈ (G.deleteEdges {s(u, v)}).edgeFinset ↔ s(a, b) ∈ T₀.edgeFinset := by
              simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
                Set.mem_singleton_iff]
              have h2 : s(a, b) ∈ G.edgeFinset ↔ s(a, b) = s(u, v) ∨ s(a, b) ∈ T₀.edgeFinset := by
                rw [hG_edges, Finset.mem_insert]
              simp only [SimpleGraph.mem_edgeFinset] at h2
              rw [h2]
              constructor
              · rintro ⟨h1 | hT, hne⟩
                · exact absurd h1 hne
                · exact hT
              · intro hT
                exact ⟨Or.inr hT, fun heq => he₀T (heq ▸ SimpleGraph.mem_edgeFinset.mpr hT)⟩
            simpa [SimpleGraph.mem_edgeFinset] using h1
          rw [heq]; exact hT₀
        · have hfp' : f ∈ p.edges := List.mem_toFinset.mp hfp
          have heq : G.deleteEdges {f} = (T₀.deleteEdges {f}) ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
            have hf_ne : f ≠ s(u, v) := fun h => he₀T (SimpleGraph.mem_edgeFinset.mpr (h ▸ p.edges_subset_edgeSet hfp'))
            ext a b
            simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
              Set.mem_singleton_iff]
            have h2 : G.Adj a b ↔ s(a, b) = s(u, v) ∨ T₀.Adj a b := by
              have h3 : s(a, b) ∈ G.edgeFinset ↔ s(a, b) = s(u, v) ∨ s(a, b) ∈ T₀.edgeFinset := by
                rw [hG_edges, Finset.mem_insert]
              simpa [SimpleGraph.mem_edgeFinset] using h3
            rw [h2]
            constructor
            · rintro ⟨heq | hT, hnf⟩
              · exact Or.inr ⟨heq, by rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv_ne; exact huv_ne.symm]⟩
              · exact Or.inl ⟨hT, hnf⟩
            · rintro (⟨hT, hnf⟩ | ⟨heq, _⟩)
              · exact ⟨Or.inr hT, hnf⟩
              · exact ⟨Or.inl heq, fun h' => hf_ne (h'.symm.trans heq)⟩
          rw [heq]
          exact tree_edge_swap_isTree T₀ hT₀ huv_ne hnot p hp hfp'⟩
    have hinj : Function.Injective mkTree := by
      rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
      have hGeq : G.deleteEdges {f₁} = G.deleteEdges {f₂} := congrArg Subtype.val heq
      have hf₁G : f₁ ∈ G.edgeSet := by
        rcases Finset.mem_insert.mp hf₁ with rfl | hfp
        · exact SimpleGraph.mem_edgeFinset.mp he₀G
        · exact SimpleGraph.mem_edgeFinset.mp (hT₀_sub (SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hfp))))
      by_contra hne
      have hne' : f₁ ≠ f₂ := fun h => hne (Subtype.ext h)
      have hmem2 : f₁ ∈ (G.deleteEdges {f₂}).edgeSet :=
        (mem_edgeSet_deleteEdges G {f₂} f₁).mpr ⟨hf₁G, hne'⟩
      rw [← hGeq, mem_edgeSet_deleteEdges] at hmem2
      exact hmem2.2 rfl
    unfold spanningTreeCount
    have hle := Fintype.card_le_of_injective mkTree hinj
    rw [Fintype.card_coe] at hle
    omega

/-- Helper: in any tree `T`, two simple paths `p₁` (`u₁ → v₁`) and `p₂` (`u₂ → v₂`) of length `>= 1`
that have the same edge set `p₁.edges.toFinset = p₂.edges.toFinset` must have the same endpoint pair
`s(u₁, v₁) = s(u₂, v₂)`! -/
lemma path_endpoints_eq_of_edges_eq {n : ℕ} {T : SimpleGraph (Fin n)} {u₁ v₁ u₂ v₂ : Fin n}
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (p₁ : T.Walk u₁ v₁) (hp₁ : p₁.IsPath) (p₂ : T.Walk u₂ v₂) (hp₂ : p₂.IsPath)
    (heq : p₁.edges.toFinset = p₂.edges.toFinset) :
    s(u₁, v₁) = s(u₂, v₂) := by
  -- Count incidence of any vertex w in a simple path p (u != v):
  -- count(w, p.edges) = 1 iff w ∈ {u, v}, 2 if internal, 0 if not on p!
  have hcount : ∀ {a b : Fin n} (p : T.Walk a b), p.IsPath → a ≠ b →
      ∀ w : Fin n, (p.edges.toFinset.filter (fun e => w ∈ e)).card = 1 ↔ w = a ∨ w = b := by
    intro a b p hp hab w
    -- Induction on p
    induction p with
    | nil => exact absurd rfl hab
    | @cons x y z hadj q ihq =>
      have hnodup : (SimpleGraph.Walk.cons hadj q).edges.Nodup := hp.isTrail.edges_nodup
      have hxy : x ≠ y := hadj.ne
      have hxs : x ∉ q.support := by
        have hs := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hs
        exact hs.1
      have hxq_e : ∀ e ∈ q.edges, x ∉ e := by
        intro e he hxe
        induction e using Sym2.ind with
        | _ c d =>
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact hxs (SimpleGraph.Walk.fst_mem_support_of_mem_edges q he)
          · exact hxs (SimpleGraph.Walk.snd_mem_support_of_mem_edges q he)
      cases q with
      | nil =>
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq]
        by_cases hmem : w ∈ s(x, y)
        · rw [Finset.filter_singleton, ite_eq_left hmem, Finset.card_singleton]
          exact ⟨fun _ => Sym2.mem_iff.mp hmem, fun _ => rfl⟩
        · rw [Finset.filter_singleton, ite_eq_right hmem, Finset.card_empty]
          exact ⟨fun h => by omega, fun h => absurd (Sym2.mem_iff.mpr h) hmem⟩
      | @cons _ y' _ hadj' q' =>
        set q := SimpleGraph.Walk.cons hadj' q'
        have hq_path : q.IsPath := hp.of_cons
        have hyz : y ≠ z := by
          have hs := hq_path.support_nodup
          simp only [q, SimpleGraph.Walk.support_cons, List.nodup_cons] at hs
          intro heq'; subst heq'
          exact hs.1 (SimpleGraph.Walk.end_mem_support q')
        have hnot_mem : s(x, y) ∉ q.edges.toFinset := by
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
          rw [List.mem_toFinset]; exact hnodup.1
        have hfilt_eq : ((SimpleGraph.Walk.cons hadj q).edges.toFinset.filter (fun e => w ∈ e)) =
            (if w ∈ s(x, y) then {s(x, y)} else ∅) ∪ (q.edges.toFinset.filter (fun e => w ∈ e)) := by
          ext e
          simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.mem_filter,
            Finset.mem_insert, Finset.mem_union]
          split_ifs with hw
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hq, hwe⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hq, hwe⟩
            · rintro (rfl | ⟨hq, hwe⟩)
              · exact ⟨Or.inl rfl, hw⟩
              · exact ⟨Or.inr hq, hwe⟩
          · simp only [Finset.notMem_empty, false_or]
            constructor
            · rintro ⟨rfl | hq, hwe⟩
              · exact absurd hwe hw
              · exact ⟨hq, hwe⟩
            · rintro ⟨hq, hwe⟩; exact ⟨Or.inr hq, hwe⟩
        have hdisj : Disjoint (if w ∈ s(x, y) then ({s(x, y)} : Finset _) else ∅)
            (q.edges.toFinset.filter (fun e => w ∈ e)) := by
          split_ifs
          · rw [Finset.disjoint_singleton_left, Finset.mem_filter]; exact fun h => hnot_mem h.1
          · exact Finset.disjoint_empty_left _
        rw [hfilt_eq, Finset.card_union_of_disjoint hdisj]
        have hih := ihq hq_path hyz
        by_cases hwx : w = x
        · subst hwx
          have hq0 : (q.edges.toFinset.filter (fun e => w ∈ e)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he; exact hxq_e e (List.mem_toFinset.mp he)
          rw [ite_eq_left (Sym2.mem_mk_left w y), Finset.card_singleton, hq0]
          simp
        · by_cases hwy : w = y
          · subst hwy
            have hq1 : (q.edges.toFinset.filter (fun e => w ∈ e)).card = 1 := hih.mpr (Or.inl rfl)
            rw [ite_eq_left (Sym2.mem_mk_right x w), Finset.card_singleton, hq1]
            simp [hwx, hyz]
          · have hnot_xy : w ∉ s(x, y) := by rw [Sym2.mem_iff]; tauto
            rw [ite_eq_right hnot_xy, Finset.card_empty, zero_add, hih]
            simp [hwx, hwy]
  have hiff1 := hcount p₁ hp₁ h1
  have hiff2 := hcount p₂ hp₂ h2
  have hu1 : u₁ = u₂ ∨ u₁ = v₂ := (hiff2 u₁).mp (by rw [← heq]; exact (hiff1 u₁).mpr (Or.inl rfl))
  have hv1 : v₁ = u₂ ∨ v₁ = v₂ := (hiff2 v₁).mp (by rw [← heq]; exact (hiff1 v₁).mpr (Or.inr rfl))
  rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
  · exact absurd rfl h1
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl h1

/-- Helper for bicyclic graphs: if `T₀ ≤ G` is a spanning tree and `e₁ = s(u₁, v₁), e₂ = s(u₂, v₂)`
lie in `G` with `T₀`-paths `p₁, p₂`, and `f₁ ∈ p₁.edges`, `f₂ ∈ p₂.edges`, `f₁ ∉ p₂.edges`,
`f₁ ≠ e₁, f₁ ≠ e₂, f₂ ≠ e₁, f₂ ≠ e₂`, then `G.deleteEdges {f₁, f₂}` is connected! -/
lemma bicyclic_delete_connected {n : ℕ} (G T₀ : SimpleGraph (Fin n)) (hT₀ : T₀.IsTree)
    (hT₀le : T₀ ≤ G) {u₁ v₁ u₂ v₂ : Fin n} (h1_adj : G.Adj u₁ v₁) (h2_adj : G.Adj u₂ v₂)
    (p₁ : T₀.Walk u₁ v₁) (hp₁ : p₁.IsPath) (p₂ : T₀.Walk u₂ v₂) (hp₂ : p₂.IsPath)
    {f₁ f₂ : Sym2 (Fin n)} (hf₁_p1 : f₁ ∈ p₁.edges) (hf₂_p2 : f₂ ∈ p₂.edges)
    (hf₁_not_p2 : f₁ ∉ p₂.edges)
    (h1ne1 : s(u₁, v₁) ≠ f₁) (h1ne2 : s(u₁, v₁) ≠ f₂)
    (h2ne1 : s(u₂, v₂) ≠ f₁) (h2ne2 : s(u₂, v₂) ≠ f₂) :
    (G.deleteEdges {f₁, f₂}).Connected := by
  set H := G.deleteEdges {f₁, f₂}
  have hH_adj : ∀ a b : Fin n, H.Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ f₁ ∧ s(a, b) ≠ f₂ := by
    intro a b
    simp only [H, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have he₁_H : H.Adj u₁ v₁ := (hH_adj u₁ v₁).mpr ⟨h1_adj, h1ne1, h1ne2⟩
  have he₂_H : H.Adj u₂ v₂ := (hH_adj u₂ v₂).mpr ⟨h2_adj, h2ne1, h2ne2⟩
  -- Step 1: Endpoints of f₂ are H-reachable via p₂ (which avoids f₁!) + e₂
  have hf₂_reach : ∀ x y : Fin n, s(x, y) = f₂ → H.Reachable x y := by
    intro x y hxy
    obtain ⟨a₁, b₁, q₁, q₂, hab, h21, h22, havoid⟩ := walk_split_at_edge p₂ hp₂.isTrail.edges_nodup hf₂_p2
    obtain ⟨h11, h12⟩ := havoid f₁ hf₁_not_p2
    have hwalk : ∀ {z₁ z₂ : Fin n} (q : T₀.Walk z₁ z₂), f₁ ∉ q.edges → f₂ ∉ q.edges → H.Reachable z₁ z₂ := by
      intro z₁ z₂ q hq1 hq2
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons c₁ c₂ c₃ hc q' ihq' =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hq1 hq2
        have hcH : H.Adj c₁ c₂ := (hH_adj c₁ c₂).mpr ⟨hT₀le hc, Ne.symm hq1.1, Ne.symm hq2.1⟩
        exact hcH.reachable.trans (ihq' hq1.2 hq2.2)
    have hab_r : H.Reachable a₁ b₁ :=
      (hwalk q₁ h11 h21).symm.trans (he₂_H.reachable.trans (hwalk q₂ h12 h22).symm)
    rcases Sym2.eq_iff.mp (hab.trans hxy.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab_r
    · exact hab_r.symm
  -- Step 2: Endpoints of f₁ are H-reachable via p₁ + e₁ + hf₂_reach
  have hf₁_reach : ∀ x y : Fin n, s(x, y) = f₁ → H.Reachable x y := by
    intro x y hxy
    obtain ⟨a₁, b₁, q₁, q₂, hab, h11, h12, _⟩ := walk_split_at_edge p₁ hp₁.isTrail.edges_nodup hf₁_p1
    have hwalk : ∀ {z₁ z₂ : Fin n} (q : T₀.Walk z₁ z₂), f₁ ∉ q.edges → H.Reachable z₁ z₂ := by
      intro z₁ z₂ q hq1
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons c₁ c₂ c₃ hc q' ihq' =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hq1
        by_cases h2 : s(c₁, c₂) = f₂
        · exact (hf₂_reach c₁ c₂ h2).trans (ihq' hq1.2)
        · have hcH : H.Adj c₁ c₂ := (hH_adj c₁ c₂).mpr ⟨hT₀le hc, Ne.symm hq1.1, h2⟩
          exact hcH.reachable.trans (ihq' hq1.2)
    have hab_r : H.Reachable a₁ b₁ :=
      (hwalk q₁ h11).symm.trans (he₁_H.reachable.trans (hwalk q₂ h12).symm)
    rcases Sym2.eq_iff.mp (hab.trans hxy.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab_r
    · exact hab_r.symm
  have : Nonempty (Fin n) := ⟨u₁⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  rcases hT₀.connected.preconnected a b with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons c₁ c₂ c₃ hc _ ihw =>
    by_cases h1 : s(c₁, c₂) = f₁
    · exact (hf₁_reach c₁ c₂ h1).trans ihw
    · by_cases h2 : s(c₁, c₂) = f₂
      · exact (hf₂_reach c₁ c₂ h2).trans ihw
      · exact (SimpleGraph.Adj.reachable ((hH_adj c₁ c₂).mpr ⟨hT₀le hc, h1, h2⟩)).trans ihw

/-- Pure arithmetic bound for bicyclic theta-graph / two-cycle spanning tree counts. -/
lemma theta_count_ge_eight {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 3 ≤ a + b) (hac : 3 ≤ a + c) (hbc : 3 ≤ b + c) :
    8 ≤ a * b + a * c + b * c := by
  by_cases hc : c = 0
  · subst hc
    have : 3 ≤ a := by omega
    have : 3 ≤ b := by omega
    nlinarith
  · have hc1 : 1 ≤ c := by omega
    by_cases ha2 : 2 ≤ a
    · by_cases hb2 : 2 ≤ b
      · nlinarith
      · have : 2 ≤ c := by omega
        nlinarith
    · have : 2 ≤ b := by omega
      have : 2 ≤ c := by omega
      nlinarith

/-- Helper: bounding `spanningTreeCount G` below by exhibiting an injection from a finite set. -/
lemma card_le_spanningTreeCount {n : ℕ} {α : Type*} [Fintype α] {G : SimpleGraph (Fin n)}
    (f : α → SimpleGraph (Fin n)) (hf_inj : Function.Injective f)
    (hf_mem : ∀ a, f a ≤ G ∧ (f a).IsTree) :
    Fintype.card α ≤ spanningTreeCount G := by
  classical
  unfold spanningTreeCount
  exact Fintype.card_le_of_injective (fun a => ⟨f a, hf_mem a⟩)
    (fun a b h => hf_inj (congrArg Subtype.val h))

/-- Every connected bicyclic graph (`m = n + 1`, `n >= 4`) has at least 8 spanning trees (`tau(G) >= 8`). -/
theorem spanningTreeCount_bicyclic {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hm : G.edgeFinset.card = n + 1) :
    8 ≤ spanningTreeCount G := by
  classical
  obtain ⟨T₀, hT₀le, hT₀⟩ := hconn.exists_isTree_le
  have hT₀_card : T₀.edgeFinset.card = n - 1 := by
    have h1 := hT₀.card_edgeFinset; rw [Fintype.card_fin] at h1; omega
  have hT₀_sub : T₀.edgeFinset ⊆ G.edgeFinset := fun e he => by
    induction e using Sym2.ind with
    | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hT₀le (SimpleGraph.mem_edgeFinset.mp he))
  have hdiff_card : (G.edgeFinset \ T₀.edgeFinset).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT₀_sub, hm, hT₀_card]; omega
  obtain ⟨e₁, e₂, he₁₂, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff_card
  have he₁G : e₁ ∈ G.edgeFinset := (Finset.mem_sdiff.mp (by rw [hdiff_eq]; simp)).1
  have he₁T : e₁ ∉ T₀.edgeFinset := (Finset.mem_sdiff.mp (by rw [hdiff_eq]; simp)).2
  have he₂G : e₂ ∈ G.edgeFinset := (Finset.mem_sdiff.mp (by rw [hdiff_eq]; simp)).1
  have he₂T : e₂ ∉ T₀.edgeFinset := (Finset.mem_sdiff.mp (by rw [hdiff_eq]; simp)).2
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with
  | _ u₂ v₂ =>
  have h1_adj : G.Adj u₁ v₁ := SimpleGraph.mem_edgeFinset.mp he₁G
  have h2_adj : G.Adj u₂ v₂ := SimpleGraph.mem_edgeFinset.mp he₂G
  have h1_ne : u₁ ≠ v₁ := h1_adj.ne
  have h2_ne : u₂ ≠ v₂ := h2_adj.ne
  have h1_not : ¬T₀.Adj u₁ v₁ := fun h => he₁T (SimpleGraph.mem_edgeFinset.mpr h)
  have h2_not : ¬T₀.Adj u₂ v₂ := fun h => he₂T (SimpleGraph.mem_edgeFinset.mpr h)
  obtain ⟨p₁, hp₁, _⟩ := hT₀.existsUnique_path u₁ v₁
  obtain ⟨p₂, hp₂, _⟩ := hT₀.existsUnique_path u₂ v₂
  let P₁ : Finset (Sym2 (Fin n)) := p₁.edges.toFinset
  let P₂ : Finset (Sym2 (Fin n)) := p₂.edges.toFinset
  have hP₁_sub : P₁ ⊆ T₀.edgeFinset := fun e he =>
    SimpleGraph.mem_edgeFinset.mpr (p₁.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hP₂_sub : P₂ ⊆ T₀.edgeFinset := fun e he =>
    SimpleGraph.mem_edgeFinset.mpr (p₂.edges_subset_edgeSet (List.mem_toFinset.mp he))
  let A : Finset (Sym2 (Fin n)) := insert s(u₁, v₁) (P₁ \ P₂)
  let B : Finset (Sym2 (Fin n)) := insert s(u₂, v₂) (P₂ \ P₁)
  let C : Finset (Sym2 (Fin n)) := P₁ ∩ P₂
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_insert.mp hxA with rfl | hx1
    · rcases Finset.mem_insert.mp hxB with h12 | hx2
      · exact he₁₂ h12
      · exact he₁T (hP₂_sub (Finset.mem_sdiff.mp hx2).1)
    · rcases Finset.mem_insert.mp hxB with rfl | hx2
      · exact he₂T (hP₁_sub (Finset.mem_sdiff.mp hx1).1)
      · exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    rcases Finset.mem_insert.mp hxA with rfl | hx1
    · exact he₁T (hP₁_sub (Finset.mem_inter.mp hxC).1)
    · exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hxC).2
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_insert.mp hxB with rfl | hx2
    · exact he₂T (hP₂_sub (Finset.mem_inter.mp hxC).2)
    · exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hxC).1
  have hsubA : A ⊆ G.edgeFinset := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | h1
    · exact he₁G
    · exact hT₀_sub (hP₁_sub (Finset.mem_sdiff.mp h1).1)
  have hsubB : B ⊆ G.edgeFinset := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | h2
    · exact he₂G
    · exact hT₀_sub (hP₂_sub (Finset.mem_sdiff.mp h2).1)
  have hsubC : C ⊆ G.edgeFinset := fun x hx => hT₀_sub (hP₁_sub (Finset.mem_inter.mp hx).1)
  have hdel_isTree : ∀ f₁ f₂ : Sym2 (Fin n),
      (f₁ ∈ A ∧ f₂ ∈ B) ∨ (f₁ ∈ A ∧ f₂ ∈ C) ∨ (f₁ ∈ B ∧ f₂ ∈ C) →
      (G.deleteEdges {f₁, f₂}).IsTree := by
    intro f₁ f₂ hcase
    have hf₁G : f₁ ∈ G.edgeFinset := by
      rcases hcase with ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨hB, _⟩ <;> [exact hsubA hA; exact hsubA hA; exact hsubB hB]
    have hf₂G : f₂ ∈ G.edgeFinset := by
      rcases hcase with ⟨_, hB⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ <;> [exact hsubB hB; exact hsubC hC; exact hsubC hC]
    have hf12 : f₁ ≠ f₂ := by
      intro heq; subst heq
      rcases hcase with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
      · exact Finset.disjoint_left.mp hAB hA hB
      · exact Finset.disjoint_left.mp hAC hA hC
      · exact Finset.disjoint_left.mp hBC hB hC
    set H := G.deleteEdges {f₁, f₂}
    have hH_edges : H.edgeFinset = (G.edgeFinset.erase f₁).erase f₂ := by
      ext x
      simp only [SimpleGraph.mem_edgeFinset, H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_erase]
      tauto
    have hH_card : H.edgeFinset.card = n - 1 := by
      rw [hH_edges, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hf12.symm, hf₂G⟩),
        Finset.card_erase_of_mem hf₁G, hm]; omega
    have hsub_H : ∀ (T₁ : SimpleGraph (Fin n)), T₁ ≤ G → f₁ ∉ T₁.edgeSet → f₂ ∉ T₁.edgeSet → T₁ ≤ H := by
      intro T₁ hle h1 h2 a b hab
      refine ⟨hle hab, ?_⟩
      intro hmem
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem.1 with heq | heq
      · exact h1 (heq ▸ hab)
      · exact h2 (heq ▸ hab)
    -- Helper: single swap T₀ - f + e_i ≤ G and its edgeSet
    have hswap1_sub : ∀ f ∈ P₁, ((T₀.deleteEdges {f}) ⊔ SimpleGraph.fromEdgeSet {s(u₁, v₁)}) ≤ G := by
      intro f _ a b hab
      rcases hab with ⟨hT, _⟩ | ⟨heq, _⟩
      · exact hT₀le hT
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h1_adj; exact h1_adj.symm]
    have hswap2_sub : ∀ f ∈ P₂, ((T₀.deleteEdges {f}) ⊔ SimpleGraph.fromEdgeSet {s(u₂, v₂)}) ≤ G := by
      intro f _ a b hab
      rcases hab with ⟨hT, _⟩ | ⟨heq, _⟩
      · exact hT₀le hT
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h2_adj; exact h2_adj.symm]
    have hH_conn : H.Connected := by
      rcases hcase with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
      · rcases Finset.mem_insert.mp hA with rfl | hf₁P
        · rcases Finset.mem_insert.mp hB with rfl | hf₂P
          · exact hT₀.connected.mono (hsub_H T₀ hT₀le
              (by simpa [SimpleGraph.mem_edgeFinset] using he₁T)
              (by simpa [SimpleGraph.mem_edgeFinset] using he₂T))
          · have hf₂_p2 : f₂ ∈ p₂.edges := List.mem_toFinset.mp (Finset.mem_sdiff.mp hf₂P).1
            have hT₁ := tree_edge_swap_isTree T₀ hT₀ h2_ne h2_not p₂ hp₂ hf₂_p2
            refine hT₁.connected.mono (hsub_H _ (hswap2_sub f₂ (Finset.mem_sdiff.mp hf₂P).1) ?_ ?_)
            · rintro (⟨hT, _⟩ | ⟨heq, _⟩)
              · exact he₁T (SimpleGraph.mem_edgeFinset.mpr hT)
              · exact he₁₂ heq
            · induction f₂ using Sym2.ind with
              | _ a b =>
                rintro (⟨hT, hnf⟩ | ⟨heq, _⟩)
                · exact hnf ⟨rfl, hT.ne⟩
                · exact he₂T (hP₂_sub (heq ▸ (Finset.mem_sdiff.mp hf₂P).1))
        · rcases Finset.mem_insert.mp hB with rfl | hf₂P
          · have hf₁_p1 : f₁ ∈ p₁.edges := List.mem_toFinset.mp (Finset.mem_sdiff.mp hf₁P).1
            have hT₁ := tree_edge_swap_isTree T₀ hT₀ h1_ne h1_not p₁ hp₁ hf₁_p1
            refine hT₁.connected.mono (hsub_H _ (hswap1_sub f₁ (Finset.mem_sdiff.mp hf₁P).1) ?_ ?_)
            · induction f₁ using Sym2.ind with
              | _ a b =>
                rintro (⟨hT, hnf⟩ | ⟨heq, _⟩)
                · exact hnf ⟨rfl, hT.ne⟩
                · exact he₁T (hP₁_sub (heq ▸ (Finset.mem_sdiff.mp hf₁P).1))
            · rintro (⟨hT, _⟩ | ⟨heq, _⟩)
              · exact he₂T (SimpleGraph.mem_edgeFinset.mpr hT)
              · exact he₁₂ heq.symm
          · exact bicyclic_delete_connected G T₀ hT₀ hT₀le h1_adj h2_adj p₁ hp₁ p₂ hp₂
              (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf₁P).1)
              (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf₂P).1)
              (fun h => (Finset.mem_sdiff.mp hf₁P).2 (List.mem_toFinset.mpr h))
              (fun h => he₁T (hP₁_sub (h ▸ (Finset.mem_sdiff.mp hf₁P).1)))
              (fun h => he₁T (hP₂_sub (h ▸ (Finset.mem_sdiff.mp hf₂P).1)))
              (fun h => he₂T (hP₁_sub (h ▸ (Finset.mem_sdiff.mp hf₁P).1)))
              (fun h => he₂T (hP₂_sub (h ▸ (Finset.mem_sdiff.mp hf₂P).1)))
      · have hf₂_p2 : f₂ ∈ p₂.edges := List.mem_toFinset.mp (Finset.mem_inter.mp hC).2
        rcases Finset.mem_insert.mp hA with rfl | hf₁P
        · have hT₁ := tree_edge_swap_isTree T₀ hT₀ h2_ne h2_not p₂ hp₂ hf₂_p2
          refine hT₁.connected.mono (hsub_H _ (hswap2_sub f₂ (Finset.mem_inter.mp hC).2) ?_ ?_)
          · rintro (⟨hT, _⟩ | ⟨heq, _⟩)
            · exact he₁T (SimpleGraph.mem_edgeFinset.mpr hT)
            · exact he₁₂ heq
          · induction f₂ using Sym2.ind with
            | _ a b =>
              rintro (⟨hT, hnf⟩ | ⟨heq, _⟩)
              · exact hnf ⟨rfl, hT.ne⟩
              · exact he₂T (hP₂_sub (heq ▸ (Finset.mem_inter.mp hC).2))
        · exact bicyclic_delete_connected G T₀ hT₀ hT₀le h1_adj h2_adj p₁ hp₁ p₂ hp₂
            (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf₁P).1) hf₂_p2
            (fun h => (Finset.mem_sdiff.mp hf₁P).2 (List.mem_toFinset.mpr h))
            (fun h => he₁T (hP₁_sub (h ▸ (Finset.mem_sdiff.mp hf₁P).1)))
            (fun h => he₁T (hP₂_sub (h ▸ (Finset.mem_inter.mp hC).2)))
            (fun h => he₂T (hP₁_sub (h ▸ (Finset.mem_sdiff.mp hf₁P).1)))
            (fun h => he₂T (hP₂_sub (h ▸ (Finset.mem_inter.mp hC).2)))
      · have hf₂_p1 : f₂ ∈ p₁.edges := List.mem_toFinset.mp (Finset.mem_inter.mp hC).1
        rcases Finset.mem_insert.mp hB with rfl | hf₁P
        · have hT₁ := tree_edge_swap_isTree T₀ hT₀ h1_ne h1_not p₁ hp₁ hf₂_p1
          refine hT₁.connected.mono (hsub_H _ (hswap1_sub f₂ (Finset.mem_inter.mp hC).1) ?_ ?_)
          · rintro (⟨hT, _⟩ | ⟨heq, _⟩)
            · exact he₂T (SimpleGraph.mem_edgeFinset.mpr hT)
            · exact he₁₂ heq.symm
          · induction f₂ using Sym2.ind with
            | _ a b =>
              rintro (⟨hT, hnf⟩ | ⟨heq, _⟩)
              · exact hnf ⟨rfl, hT.ne⟩
              · exact he₁T (hP₁_sub (heq ▸ (Finset.mem_inter.mp hC).1))
        · exact bicyclic_delete_connected G T₀ hT₀ hT₀le h2_adj h1_adj p₂ hp₂ p₁ hp₁
            (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf₁P).1) hf₂_p1
            (fun h => (Finset.mem_sdiff.mp hf₁P).2 (List.mem_toFinset.mpr h))
            (fun h => he₂T (hP₂_sub (h ▸ (Finset.mem_sdiff.mp hf₁P).1)))
            (fun h => he₂T (hP₁_sub (h ▸ (Finset.mem_inter.mp hC).1)))
            (fun h => he₁T (hP₂_sub (h ▸ (Finset.mem_sdiff.mp hf₁P).1)))
            (fun h => he₁T (hP₁_sub (h ▸ (Finset.mem_inter.mp hC).1)))
    have : Nonempty (Fin n) := ⟨u₁⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hH_conn, ?_⟩
    have hedge : Nat.card H.edgeSet = H.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card]; simp [SimpleGraph.edgeFinset]
    rw [hedge, hH_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  -- Count pairs across (A × B) ∪ (A × C) ∪ (B × C) -> distinct spanning trees!
  let pairs : Finset (Sym2 (Fin n) × Sym2 (Fin n)) := (A ×ˢ B) ∪ (A ×ˢ C) ∪ (B ×ˢ C)
  have hpairs_card : pairs.card = A.card * B.card + A.card * C.card + B.card * C.card := by
    have hd1 : Disjoint (A ×ˢ B) (A ×ˢ C) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
    have hd2 : Disjoint ((A ×ˢ B) ∪ (A ×ˢ C)) (B ×ˢ C) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1').1 (Finset.mem_product.mp h2).1
      · exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1').1 (Finset.mem_product.mp h2).1
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_product, Finset.card_product, Finset.card_product]
  let mkTreeFun : Sym2 (Fin n) × Sym2 (Fin n) → SimpleGraph (Fin n) := fun p => G.deleteEdges {p.1, p.2}
  have hpair_ne : ∀ p ∈ pairs, p.1 ≠ p.2 := by
    intro p hp heq
    rcases Finset.mem_union.mp hp with h1 | h3
    · rcases Finset.mem_union.mp h1 with h1' | h2'
      · exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1').1 (heq ▸ (Finset.mem_product.mp h1').2)
      · exact Finset.disjoint_left.mp hAC (Finset.mem_product.mp h2').1 (heq ▸ (Finset.mem_product.mp h2').2)
    · exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp h3).1 (heq ▸ (Finset.mem_product.mp h3).2)
  have hmk_mem : ∀ p ∈ pairs, mkTreeFun p ≤ G ∧ (mkTreeFun p).IsTree := by
    intro p hp
    refine ⟨SimpleGraph.deleteEdges_le _, hdel_isTree p.1 p.2 ?_⟩
    rcases Finset.mem_union.mp hp with h1 | h3
    · rcases Finset.mem_union.mp h1 with h1' | h2'
      · exact Or.inl (Finset.mem_product.mp h1')
      · exact Or.inr (Or.inl (Finset.mem_product.mp h2'))
    · exact Or.inr (Or.inr (Finset.mem_product.mp h3))
  have hinj_on : Set.InjOn mkTreeFun (pairs : Set (Sym2 (Fin n) × Sym2 (Fin n))) := by
    rintro ⟨f₁, f₂⟩ hp₁ ⟨g₁, g₂⟩ hp₂ hGeq
    dsimp [mkTreeFun] at hGeq
    have hp₁' : (f₁, f₂) ∈ pairs := hp₁
    have hp₂' : (g₁, g₂) ∈ pairs := hp₂
    have hmem_G : ∀ p ∈ pairs, p.1 ∈ G.edgeSet ∧ p.2 ∈ G.edgeSet := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1' | h2'
        · exact ⟨SimpleGraph.mem_edgeFinset.mp (hsubA (Finset.mem_product.mp h1').1),
            SimpleGraph.mem_edgeFinset.mp (hsubB (Finset.mem_product.mp h1').2)⟩
        · exact ⟨SimpleGraph.mem_edgeFinset.mp (hsubA (Finset.mem_product.mp h2').1),
            SimpleGraph.mem_edgeFinset.mp (hsubC (Finset.mem_product.mp h2').2)⟩
      · exact ⟨SimpleGraph.mem_edgeFinset.mp (hsubB (Finset.mem_product.mp h3).1),
          SimpleGraph.mem_edgeFinset.mp (hsubC (Finset.mem_product.mp h3).2)⟩
    have hset_eq : ({f₁, f₂} : Set (Sym2 (Fin n))) = {g₁, g₂} := by
      ext x
      have h1 := hmem_G (f₁, f₂) hp₁'
      have h2 := hmem_G (g₁, g₂) hp₂'
      constructor
      · intro hx
        have hxG : x ∈ G.edgeSet := by rcases hx with rfl | rfl <;> [exact h1.1; exact h1.2]
        by_contra hx2
        have hmem2 : x ∈ (G.deleteEdges {g₁, g₂}).edgeSet :=
          (mem_edgeSet_deleteEdges G {g₁, g₂} x).mpr ⟨hxG, hx2⟩
        rw [← hGeq, mem_edgeSet_deleteEdges] at hmem2
        exact hmem2.2 hx
      · intro hx
        have hxG : x ∈ G.edgeSet := by rcases hx with rfl | rfl <;> [exact h2.1; exact h2.2]
        by_contra hx1
        have hmem1 : x ∈ (G.deleteEdges {f₁, f₂}).edgeSet :=
          (mem_edgeSet_deleteEdges G {f₁, f₂} x).mpr ⟨hxG, hx1⟩
        rw [hGeq, mem_edgeSet_deleteEdges] at hmem1
        exact hmem1.2 hx
    have hmem_f1 : f₁ = g₁ ∨ f₁ = g₂ := by
      have : f₁ ∈ ({g₁, g₂} : Set _) := hset_eq ▸ Set.mem_insert f₁ {f₂}
      simpa using this
    have hmem_f2 : f₂ = g₁ ∨ f₂ = g₂ := by
      have : f₂ ∈ ({g₁, g₂} : Set _) := hset_eq ▸ Set.mem_insert_of_mem f₁ (Set.mem_singleton f₂)
      simpa using this
    have hnot_swap : ¬(f₁ = g₂ ∧ f₂ = g₁) := by
      rintro ⟨rfl, rfl⟩
      rcases Finset.mem_union.mp hp₁' with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1' | h2'
        · rcases Finset.mem_union.mp hp₂' with h4 | h6
          · rcases Finset.mem_union.mp h4 with h4' | h5'
            · exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1').1 (Finset.mem_product.mp h4').2
            · exact Finset.disjoint_left.mp hAC (Finset.mem_product.mp h1').1 (Finset.mem_product.mp h5').2
          · exact Finset.disjoint_left.mp hAC (Finset.mem_product.mp h1').1 (Finset.mem_product.mp h6).2
        · rcases Finset.mem_union.mp hp₂' with h4 | h6
          · rcases Finset.mem_union.mp h4 with h4' | h5'
            · exact Finset.disjoint_left.mp hAC (Finset.mem_product.mp h4').1 (Finset.mem_product.mp h2').2
            · exact Finset.disjoint_left.mp hAC (Finset.mem_product.mp h5').1 (Finset.mem_product.mp h2').2
          · exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp h6).1 (Finset.mem_product.mp h2').2
      · rcases Finset.mem_union.mp hp₂' with h4 | h6
        · rcases Finset.mem_union.mp h4 with h4' | h5'
          · exact Finset.disjoint_left.mp hAC (Finset.mem_product.mp h4').1 (Finset.mem_product.mp h3).2
          · exact Finset.disjoint_left.mp hAC (Finset.mem_product.mp h5').1 (Finset.mem_product.mp h3).2
        · exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp h6).1 (Finset.mem_product.mp h3).2
    have hne_f := hpair_ne (f₁, f₂) hp₁'
    have hfg1 : f₁ = g₁ := by
      rcases hmem_f1 with rfl | rfl
      · rfl
      · rcases hmem_f2 with rfl | h22
        · exact absurd ⟨rfl, rfl⟩ hnot_swap
        · exact absurd h22.symm hne_f
    have hfg2 : f₂ = g₂ := by
      rcases hmem_f2 with rfl | rfl
      · exact absurd hfg1 hne_f
      · rfl
    exact Prod.ext hfg1 hfg2
  have hA_card : A.card = (P₁ \ P₂).card + 1 :=
    Finset.card_insert_of_notMem (fun h => he₁T (hP₁_sub (Finset.mem_sdiff.mp h).1))
  have hB_card : B.card = (P₂ \ P₁).card + 1 :=
    Finset.card_insert_of_notMem (fun h => he₂T (hP₂_sub (Finset.mem_sdiff.mp h).1))
  have hP1_ge2 : 2 ≤ P₁.card := path_edges_card_ge_two h1_ne h1_not p₁ hp₁
  have hP2_ge2 : 2 ≤ P₂.card := path_edges_card_ge_two h2_ne h2_not p₂ hp₂
  have hAC_sum : A.card + C.card = P₁.card + 1 := by
    have h1 := Finset.card_sdiff_add_card_inter P₁ P₂
    change (P₁ \ P₂).card + C.card = P₁.card at h1
    omega
  have hBC_sum : B.card + C.card = P₂.card + 1 := by
    have h1 := Finset.card_sdiff_add_card_inter P₂ P₁
    have hcomm : P₂ ∩ P₁ = C := Finset.inter_comm P₂ P₁
    rw [hcomm] at h1
    omega
  have hAB_ge3 : 3 ≤ A.card + B.card := by
    by_contra hlt
    have h1 : (P₁ \ P₂).card = 0 := by omega
    have h2 : (P₂ \ P₁).card = 0 := by omega
    have hsub1 : P₁ ⊆ P₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h1)
    have hsub2 : P₂ ⊆ P₁ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h2)
    have hPeq : P₁ = P₂ := Finset.Subset.antisymm hsub1 hsub2
    exact he₁₂ (path_endpoints_eq_of_edges_eq h1_ne h2_ne p₁ hp₁ p₂ hp₂ hPeq)
  have hbound8 : 8 ≤ A.card * B.card + A.card * C.card + B.card * C.card :=
    theta_count_ge_eight (by omega) (by omega) hAB_ge3 (by omega) (by omega)
  have hcard_le : pairs.card ≤ spanningTreeCount G := by
    have h := card_le_spanningTreeCount (α := ↥pairs) (fun p => mkTreeFun p.1)
      (fun a b hab => Subtype.ext (hinj_on a.2 b.2 hab)) (fun p => hmk_mem p.1 p.2)
    rwa [Fintype.card_coe] at h
  exact le_trans hbound8 (hpairs_card ▸ hcard_le)

end DairykoEntropy
