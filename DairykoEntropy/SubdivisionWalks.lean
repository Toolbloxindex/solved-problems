module

public import DairykoEntropy.TreeExtremal

@[expose] public section

/-!
# Theorem 2: Subdivision Walk-Trace Expansion & Integer Renyi Extremality on Trees

Formalizes Theorem 2 of the audited Dairyko et al. (2017) resolution, explicitly incorporating
the hostile audit's cyclic-rotation basepoint fix (`Matrix.trace_mul_comm`):

1. `trace_subdiv_adj_pow_two_mul`: For every tree `T` on `Fin n` and every `k >= 1`:
   `((subdivGraph T).adjMatrix ℝ ^ (2 * k)).trace = 2 * ∑ i : Fin n, (lapEig T i) ^ k`.
2. `path_pow_xy_le_xx`: For any `PathGluedPair` with even path length `Even P.s`, the path
   adjacency matrix `M = P.H_P.adjMatrix ℝ` satisfies `0 <= (M ^ j) x y <= (M ^ j) x x` and
   `(M ^ j) y y = (M ^ j) x x` for all `j : ℕ` (proved via bipartiteness for odd `j` and
   AM-GM + path reflection symmetry for even `j`).
3. `trace_pathGlued_pow_lt`: Basepoint-safe cyclic-trace word expansion of
   `Tr((X_1 + M + X_2)^{2k})` vs `Tr((X_1 + M + Y_2)^{2k})` over all `3^{2k}` words
   (handling all basepoints via `Matrix.trace_mul_comm` rotation so words containing both
   `0` and `2` start with `0` and end with `≠ 0`), proving strict monotonicity
   `Tr(A(H)^{2k}) < Tr(A(H')^{2k})` for every integer `k >= 2` whenever both `H_A` at `x`
   and `H_B` at `y` are nonempty.
4. `theorem2_spectral_moments_trees` & `theorem2_integer_renyi_trees`:
   For every `n >= 3`, every tree `T` on `Fin n`, and every integer `k >= 2`:
   - `∑ i, (lapEig (pathGraph n) i)^k <= ∑ i, (lapEig T i)^k <= ∑ i, (lapEig (starGraph n) i)^k`,
   - `graphRenyiEntropy (k : ℝ) (starGraph n) <= graphRenyiEntropy (k : ℝ) T <= graphRenyiEntropy (k : ℝ) (pathGraph n)`,
   with strict inequalities whenever `T` is not isomorphic to the respective extremal tree.
-/

namespace DairykoEntropy

open scoped BigOperators Matrix
open Matrix SimpleGraph Finset

/-! ## Section 1: Trace Identity `Tr(A(S(T))^(2k)) = 2 * Tr(L(T)^k)` -/

lemma trace_lapMatrix_pow_eq_sum_lapEig_pow {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    ((G.lapMatrix ℝ) ^ k).trace = ∑ i : Fin n, (lapEig G i) ^ k := by
  set hL := G.isHermitian_lapMatrix (R := ℝ)
  set U : Matrix (Fin n) (Fin n) ℝ := (hL.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hUt_eq : star U = Uᵀ := by simp [Matrix.star_eq_conjTranspose]
  have hL_eq : G.lapMatrix ℝ = U * Matrix.diagonal hL.eigenvalues * Uᵀ := by
    rw [← hUt_eq]
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hL.spectral_theorem
  have hpow : (G.lapMatrix ℝ) ^ k = U * Matrix.diagonal (fun i => (hL.eigenvalues i) ^ k) * Uᵀ := by
    induction k with
    | zero =>
      simp only [pow_zero]
      have hd : Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) = 1 := Matrix.diagonal_one
      rw [hd, Matrix.mul_one, ← hUt_eq, hUUstar]
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hL_eq]
      calc U * Matrix.diagonal (fun i => hL.eigenvalues i ^ k) * Uᵀ *
            (U * Matrix.diagonal hL.eigenvalues * Uᵀ)
          = U * Matrix.diagonal (fun i => hL.eigenvalues i ^ k) * ((Uᵀ * U) *
              Matrix.diagonal hL.eigenvalues) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => hL.eigenvalues i ^ k) *
              Matrix.diagonal hL.eigenvalues) * Uᵀ := by
              rw [← hUt_eq, hUstarU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => hL.eigenvalues i ^ (k + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]; rfl
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hUt_eq, hUstarU, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp_rw [lapEig_eq_eigenvalues_comp]
  exact (Equiv.sum_comp (lapEigEquiv n) (fun i => (hL.eigenvalues i) ^ k)).symm

/-- For every tree `T` on `Fin n` and every `k >= 1`:
`((subdivGraph T).adjMatrix ℝ ^ (2 * k)).trace = 2 * ∑ i : Fin n, (lapEig T i) ^ k`. -/
theorem trace_subdiv_adj_pow_two_mul {n : ℕ}
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) :
    ((subdivGraph T).adjMatrix ℝ ^ (2 * k)).trace = 2 * ∑ i : Fin n, (lapEig T i) ^ k := by
  set B := unsignedIncidence T
  have hA : (subdivGraph T).adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0 :=
    subdivGraph_adjMatrix_eq_fromBlocks T
  have hA2 : (subdivGraph T).adjMatrix ℝ ^ 2 = Matrix.fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B) := by
    rw [hA, sq, Matrix.fromBlocks_multiply]
    simp
  have hA2k : (subdivGraph T).adjMatrix ℝ ^ (2 * k) =
      Matrix.fromBlocks ((B * Bᵀ) ^ k) 0 0 ((Bᵀ * B) ^ k) := by
    rw [pow_mul, hA2]
    clear hk
    induction k with
    | zero =>
      simp only [pow_zero]
      ext a b; cases a <;> cases b <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, ih, Matrix.fromBlocks_multiply]
      simp [pow_succ]
  have htr_blk : ((subdivGraph T).adjMatrix ℝ ^ (2 * k)).trace =
      ((B * Bᵀ) ^ k).trace + ((Bᵀ * B) ^ k).trace := by
    rw [hA2k]; simp [Matrix.trace, Matrix.diag, Matrix.fromBlocks]
  -- Tr((Bᵀ * B)^k) = Tr((B * Bᵀ)^k) for k >= 1 via Matrix.trace_mul_comm!
  have htr_swap : ((Bᵀ * B) ^ k).trace = ((B * Bᵀ) ^ k).trace := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hshift : ∀ j : ℕ, B * (Bᵀ * B) ^ j = (B * Bᵀ) ^ j * B := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih]
        simp only [Matrix.mul_assoc]
    calc ((Bᵀ * B) ^ (m + 1)).trace
        = (Bᵀ * (B * (Bᵀ * B) ^ m)).trace := by rw [pow_succ', Matrix.mul_assoc]
      _ = ((B * (Bᵀ * B) ^ m) * Bᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (((B * Bᵀ) ^ m * B) * Bᵀ).trace := by rw [hshift m]
      _ = ((B * Bᵀ) ^ (m + 1)).trace := by rw [pow_succ, Matrix.mul_assoc]
  -- Tr((B * Bᵀ)^k) = Tr(Q(T)^k) = Tr(L(T)^k) by bipartite sign similarity!
  have htr_QL : ((B * Bᵀ) ^ k).trace = ((T.lapMatrix ℝ) ^ k).trace := by
    rw [unsignedIncidence_mul_transpose T]
    obtain ⟨col, hcol⟩ := forest_bipartite_coloring (Fintype.card (Fin n)) T rfl hT.isAcyclic
    let s : Fin n → ℝ := fun v => if col v then 1 else -1
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal s
    have hSS : S * S = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, s]
      split_ifs <;> norm_num
    have hsim : S * (T.degMatrix ℝ + T.adjMatrix ℝ) * S = T.lapMatrix ℝ := by
      ext i j
      simp only [S, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, SimpleGraph.lapMatrix,
        Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, SimpleGraph.irrefl, add_zero, sub_zero, s]; split_ifs <;> ring
      · simp only [hij, ↓reduceIte, zero_add, zero_sub]
        by_cases hadj : T.Adj i j
        · have hne := hcol i j hadj
          simp only [hadj, ↓reduceIte, s]
          cases hi : col i <;> cases hj : col j <;> simp_all
        · simp [hadj]
    have hpow_sim : S * (T.degMatrix ℝ + T.adjMatrix ℝ) ^ k * S = (T.lapMatrix ℝ) ^ k := by
      clear hk hA2k htr_blk htr_swap
      induction k with
      | zero => simp [hSS]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih, ← hsim]
        calc S * ((T.degMatrix ℝ + T.adjMatrix ℝ) ^ k * (T.degMatrix ℝ + T.adjMatrix ℝ)) * S
            = S * (T.degMatrix ℝ + T.adjMatrix ℝ) ^ k * ((S * S) * (T.degMatrix ℝ + T.adjMatrix ℝ)) * S := by
                rw [hSS, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = S * (T.degMatrix ℝ + T.adjMatrix ℝ) ^ k * S *
                (S * (T.degMatrix ℝ + T.adjMatrix ℝ) * S) := by simp only [Matrix.mul_assoc]
    rw [← hpow_sim, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
  rw [htr_blk, htr_swap, htr_QL, trace_lapMatrix_pow_eq_sum_lapEig_pow T k]
  ring

/-! ## Section 2: Path Adjacency Power Inequality `(M^j)_{xy} <= (M^j)_{xx}` for Even-Length Bare Paths -/

namespace PathGluedPair

variable {W : Type*} [Fintype W] [DecidableEq W] (P : PathGluedPair W)

/-- Nonnegativity of powers of any entrywise nonnegative matrix. -/
lemma mat_pow_nonneg {A : Matrix W W ℝ} (hA : ∀ a b, 0 ≤ A a b) :
    ∀ j a b, 0 ≤ (A ^ j) a b
  | 0, a, b => by simp [Matrix.one_apply]; split_ifs <;> norm_num
  | j + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (mat_pow_nonneg hA j a w) (hA w b)

/-- Matrix reindexing commutes with matrix powers. -/
lemma reindex_pow (A : Matrix W W ℝ) (σ : Equiv.Perm W) (j : ℕ) :
    (A.reindex σ σ) ^ j = (A ^ j).reindex σ σ := by
  induction j with
  | zero =>
    ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  | succ j ih =>
    rw [pow_succ, pow_succ, ih]
    ext a b
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp σ.symm (fun w => (A ^ j) (σ.symm a) w * A w (σ.symm b))

/-- For a `PathGluedPair` with EVEN path length `Even P.s`, `M = P.H_P.adjMatrix ℝ` satisfies:
`0 <= (M^j) x y <= (M^j) x x` and `(M^j) y y = (M^j) x x` for EVERY `j : ℕ`,
plus `(M^0) x y = 0 < 1 = (M^0) x x`. -/
lemma path_pow_xy_le_xx (heven : Even P.s) :
    let M := P.H_P.adjMatrix ℝ
    (∀ j a b, 0 ≤ (M ^ j) a b) ∧
    (∀ j, (M ^ j) P.y P.y = (M ^ j) P.x P.x) ∧
    (∀ j, (M ^ j) P.x P.y ≤ (M ^ j) P.x P.x) ∧
    (∀ j, (M ^ j) P.y P.x = (M ^ j) P.x P.y) := by
  set M := P.H_P.adjMatrix ℝ
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b => by
    simp only [M, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hM_symm : Mᵀ = M := by
    ext a b; simp [M, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have hM_pow_symm : ∀ j, (M ^ j)ᵀ = M ^ j := fun j => by
    rw [Matrix.transpose_pow, hM_symm]
  have hM_rev : M.reindex P.pathRev P.pathRev = M := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, M, SimpleGraph.adjMatrix_apply]
    have hiff : P.H_P.Adj (P.pathRev.symm a) (P.pathRev.symm b) ↔ P.H_P.Adj a b := by
      have hsym : ∀ w, P.pathRev.symm w = P.pathRev w := fun _ => rfl
      rw [hsym, hsym]
      constructor
      · intro h; simpa [P.pathRev_involutive] using P.pathRev_adj_H_P h
      · exact P.pathRev_adj_H_P
    exact if_congr hiff rfl rfl
  have hM_pow_rev : ∀ j a b, (M ^ j) (P.pathRev a) (P.pathRev b) = (M ^ j) a b := by
    intro j a b
    have h := congrFun (congrFun (reindex_pow M P.pathRev j) (P.pathRev a)) (P.pathRev b)
    rw [hM_rev] at h
    have hsym : ∀ w, P.pathRev.symm (P.pathRev w) = w := fun w => P.pathRev.symm_apply_apply w
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, hsym] using h
  have hyy_eq_xx : ∀ j, (M ^ j) P.y P.y = (M ^ j) P.x P.x := fun j => by
    rw [← P.pathRev_x, hM_pow_rev]
  have hyx_eq_xy : ∀ j, (M ^ j) P.y P.x = (M ^ j) P.x P.y := fun j => by
    have := congrFun (congrFun (hM_pow_symm j) P.x) P.y
    simpa [Matrix.transpose_apply] using this
  -- Bipartite parity invariant on H_P: if (M^j) (q i₁) (q i₂) ≠ 0, then Even (i₁ + i₂ + j)!
  have hparity : ∀ (j : ℕ) (i₁ i₂ : Fin (P.s + 1)),
      (M ^ j) (P.q i₁) (P.q i₂) ≠ 0 → Even (i₁.1 + i₂.1 + j) := by
    intro j
    induction j with
    | zero =>
      intro i₁ i₂ hne
      simp only [pow_zero, Matrix.one_apply] at hne
      have heq : P.q i₁ = P.q i₂ := by by_contra h; exact hne (ite_eq_right h)
      have hi : i₁ = i₂ := P.hq_inj heq
      subst hi; exact ⟨i₁.1, by omega⟩
    | succ j ih =>
      intro i₁ i₂ hne
      rw [pow_succ, Matrix.mul_apply] at hne
      have hex : ∃ w : W, (M ^ j) (P.q i₁) w * M w (P.q i₂) ≠ 0 := by
        by_contra h; push Not at h
        exact hne (Finset.sum_eq_zero fun w _ => h w)
      rcases hex with ⟨w, hw⟩
      have h1 : (M ^ j) (P.q i₁) w ≠ 0 := left_ne_zero_of_mul hw
      have h2 : M w (P.q i₂) ≠ 0 := right_ne_zero_of_mul hw
      have hadj : P.H_P.Adj w (P.q i₂) := by
        by_contra hnot; exact h2 (by simp [M, SimpleGraph.adjMatrix_apply, hnot])
      rcases hadj with ⟨k, ⟨rfl, hk2⟩ | ⟨rfl, hk2⟩⟩
      · have h2eq : k.succ = i₂ := P.hq_inj hk2.symm
        have hev := ih i₁ k.castSucc h1
        have hv : i₂.1 = k.1 + 1 := by rw [← h2eq]; rfl
        rcases hev with ⟨m, hm⟩
        exact ⟨m + 1, by simp only [Fin.val_castSucc] at hm; omega⟩
      · have h2eq : k.castSucc = i₂ := P.hq_inj hk2.symm
        have hev := ih i₁ k.succ h1
        have hv : i₂.1 = k.1 := by rw [← h2eq]; rfl
        rcases hev with ⟨m, hm⟩
        exact ⟨m, by simp only [Fin.val_succ] at hm; omega⟩
  have hxy_le_xx : ∀ j, (M ^ j) P.x P.y ≤ (M ^ j) P.x P.x := by
    intro j
    rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · -- Even j = t + t: 2 * (M^(2t)) x y <= (M^(2t)) x x + (M^(2t)) y y = 2 * (M^(2t)) x x via AM-GM!
      have hsplit : M ^ (t + t) = M ^ t * M ^ t := pow_add M t t
      have hxy_sum : (M ^ (t + t)) P.x P.y = ∑ w : W, (M ^ t) P.x w * (M ^ t) P.y w := by
        rw [hsplit, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        congr 1; have := congrFun (congrFun (hM_pow_symm t) P.y) w; simpa [Matrix.transpose_apply] using this
      have hxx_sum : (M ^ (t + t)) P.x P.x = ∑ w : W, ((M ^ t) P.x w) ^ 2 := by
        rw [hsplit, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        have := congrFun (congrFun (hM_pow_symm t) P.x) w
        simp only [Matrix.transpose_apply] at this; rw [← this, sq]
      have hyy_sum : (M ^ (t + t)) P.y P.y = ∑ w : W, ((M ^ t) P.y w) ^ 2 := by
        rw [hsplit, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        have := congrFun (congrFun (hM_pow_symm t) P.y) w
        simp only [Matrix.transpose_apply] at this; rw [← this, sq]
      have hamgm : 2 * (M ^ (t + t)) P.x P.y ≤ (M ^ (t + t)) P.x P.x + (M ^ (t + t)) P.y P.y := by
        rw [hxy_sum, hxx_sum, hyy_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        nlinarith [sq_nonneg ((M ^ t) P.x w - (M ^ t) P.y w)]
      linarith [hyy_eq_xx (t + t)]
    · -- Odd j = 2 * t + 1: BOTH (M^j) x y = 0 and (M^j) x x = 0 since P.s is even!
      have hxy0 : (M ^ (2 * t + 1)) P.x P.y = 0 := by
        by_contra hne
        have hev := hparity (2 * t + 1) 0 ⟨P.s, Nat.lt_succ_self P.s⟩ hne
        rcases heven with ⟨s', hs'⟩; rcases hev with ⟨m, hm⟩
        simp at hm; omega
      have hxx0 : (M ^ (2 * t + 1)) P.x P.x = 0 := by
        by_contra hne
        have hev := hparity (2 * t + 1) 0 0 hne
        rcases hev with ⟨m, hm⟩; simp at hm; omega
      rw [hxy0, hxx0]
  exact ⟨mat_pow_nonneg hM_nn, hyy_eq_xx, hxy_le_xx, hyx_eq_xy⟩

/-! ## Section 3: Basepoint-Safe Cyclic-Trace Word Expansion (Theorem 2 Core) -/

/-- Matrix product of a list of matrices indexed by `Fin 3`. -/
def listProd (f : Fin 3 → Matrix W W ℝ) : List (Fin 3) → Matrix W W ℝ
  | [] => 1
  | a :: l => f a * listProd f l

lemma listProd_append (f : Fin 3 → Matrix W W ℝ) (l₁ l₂ : List (Fin 3)) :
    listProd f (l₁ ++ l₂) = listProd f l₁ * listProd f l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons a l ih => simp [listProd, ih, Matrix.mul_assoc]

lemma listProd_replicate (f : Fin 3 → Matrix W W ℝ) (a : Fin 3) (c : ℕ) :
    listProd f (List.replicate c a) = (f a) ^ c := by
  induction c with
  | zero => simp [listProd]
  | succ c ih => simp [listProd, List.replicate_succ, ih, pow_succ']

/-- Cyclic rotation preserves trace of `listProd`. -/
lemma trace_listProd_rotate (f : Fin 3 → Matrix W W ℝ) (l : List (Fin 3)) (k : ℕ) :
    (listProd f (l.rotate k)).trace = (listProd f l).trace := by
  have h1 : ∀ m : List (Fin 3), (listProd f (m.rotate 1)).trace = (listProd f m).trace := by
    intro m
    cases m with
    | nil => rfl
    | cons a t =>
      simp only [List.rotate_cons_succ, List.rotate_zero, listProd_append, listProd, Matrix.mul_one]
      exact Matrix.trace_mul_comm _ _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, h1, ih]

/-- Expansion of `(f 0 + f 1 + f 2) ^ m` as a sum of `listProd` over all words `w : Fin m → Fin 3`. -/
lemma sum_add_three_pow (f : Fin 3 → Matrix W W ℝ) (m : ℕ) :
    (f 0 + f 1 + f 2) ^ m = ∑ w : Fin m → Fin 3, listProd f (List.ofFn w) := by
  induction m with
  | zero =>
    simp [listProd]
  | succ m ih =>
    rw [pow_succ', ih]
    have hsplit : (f 0 + f 1 + f 2) * ∑ w : Fin m → Fin 3, listProd f (List.ofFn w) =
        ∑ a : Fin 3, ∑ w : Fin m → Fin 3, f a * listProd f (List.ofFn w) := by
      rw [Fin.sum_univ_three, Matrix.add_mul, Matrix.add_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
    rw [hsplit]
    let e : (Fin 3 × (Fin m → Fin 3)) ≃ (Fin (m + 1) → Fin 3) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun i => w i.succ)
        left_inv := fun ⟨a, w⟩ => by ext <;> simp
        right_inv := fun w => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Finset.sum_product']
    refine (Fintype.sum_equiv e _ _ fun ⟨a, w⟩ => ?_)
    simp [e, List.ofFn_succ, listProd]

/-- **Core Theorem 2 Inequality on `PathGluedPair`**:
For any `PathGluedPair W` with EVEN path length `Even P.s`, if `H_A` has an edge at `x` and
`H_B` has an edge at `y`, then for EVERY integer `k >= 2`:
`((P.H.adjMatrix ℝ) ^ (2 * k)).trace < ((P.H'.adjMatrix ℝ) ^ (2 * k)).trace`. -/
theorem trace_pathGlued_pow_lt (heven : Even P.s)
    (hexA : ∃ uA, P.H_A.Adj P.x uA) (hexB : ∃ uB, P.H_B.Adj P.y uB)
    {k : ℕ} (hk : 2 ≤ k) :
    ((P.H.adjMatrix ℝ) ^ (2 * k)).trace < ((P.H'.adjMatrix ℝ) ^ (2 * k)).trace := by
  let X₁ := P.H_A.adjMatrix ℝ
  let M := P.H_P.adjMatrix ℝ
  let X₂ := P.H_B.adjMatrix ℝ
  let Y₂ := P.H_B'.adjMatrix ℝ
  let matH : Fin 3 → Matrix W W ℝ := ![X₁, M, X₂]
  let matH' : Fin 3 → Matrix W W ℝ := ![X₁, M, Y₂]
  have hH_sum : P.H.adjMatrix ℝ = X₁ + M + X₂ := by
    ext a b
    rw [Matrix.add_apply, Matrix.add_apply]
    dsimp only [X₁, M, X₂]
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply,
        SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    change (if (P.H_A.Adj a b ∨ P.H_P.Adj a b) ∨ P.H_B.Adj a b then (1 : ℝ) else 0) = _
    by_cases hA : P.H_A.Adj a b
    · have h1 : ¬P.H_P.Adj a b := fun h => P.edge_disjoint_AP hA h
      have h2 : ¬P.H_B.Adj a b := fun h => P.edge_disjoint_AB hA h
      simp [hA, h1, h2]
    · by_cases hP : P.H_P.Adj a b
      · have h2 : ¬P.H_B.Adj a b := fun h => P.edge_disjoint_PB hP h
        simp [hA, hP, h2]
      · by_cases hB : P.H_B.Adj a b <;> simp [hA, hP, hB]
  have hH'_sum : P.H'.adjMatrix ℝ = X₁ + M + Y₂ := by
    ext a b
    rw [Matrix.add_apply, Matrix.add_apply]
    dsimp only [X₁, M, Y₂]
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply,
        SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    change (if (P.H_A.Adj a b ∨ P.H_P.Adj a b) ∨ P.H_B'.Adj a b then (1 : ℝ) else 0) = _
    by_cases hA : P.H_A.Adj a b
    · have h1 : ¬P.H_P.Adj a b := fun h => P.edge_disjoint_AP hA h
      have h2 : ¬P.H_B'.Adj a b := fun h => P.edge_disjoint_AB' hA h
      simp [hA, h1, h2]
    · by_cases hP : P.H_P.Adj a b
      · have h2 : ¬P.H_B'.Adj a b := fun h => P.edge_disjoint_PB' hP h
        simp [hA, hP, h2]
      · by_cases hB' : P.H_B'.Adj a b <;> simp [hA, hP, hB']
  obtain ⟨hM_nn, hMyy, hMxy, hMyx⟩ := P.path_pow_xy_le_xx heven
  have hmatH_nn : ∀ (c : Fin 3) (a b : W), 0 ≤ matH c a b := fun c a b => by
    fin_cases c <;> simp [matH, X₁, M, X₂, SimpleGraph.adjMatrix_apply] <;> split_ifs <;> norm_num
  have hmatH'_nn : ∀ (c : Fin 3) (a b : W), 0 ≤ matH' c a b := fun c a b => by
    fin_cases c <;> simp [matH', X₁, M, Y₂, SimpleGraph.adjMatrix_apply] <;> split_ifs <;> norm_num
  have hlistH_nn : ∀ (L : List (Fin 3)) (a b : W), 0 ≤ listProd matH L a b := by
    intro L; induction L with
    | nil => intro a b; simp [listProd, Matrix.one_apply]; split_ifs <;> norm_num
    | cons c t ih =>
      intro a b; rw [listProd, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ => mul_nonneg (hmatH_nn c a w) (ih w b)
  have hlistH'_nn : ∀ (L : List (Fin 3)) (a b : W), 0 ≤ listProd matH' L a b := by
    intro L; induction L with
    | nil => intro a b; simp [listProd, Matrix.one_apply]; split_ifs <;> norm_num
    | cons c t ih =>
      intro a b; rw [listProd, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ => mul_nonneg (hmatH'_nn c a w) (ih w b)
  -- Conjugation of X₂ by swap x y gives Y₂, and conjugation of M and X₂ by pathRev gives M and Y₂!
  have hY2_reindex : X₂.reindex (Equiv.swap P.x P.y) (Equiv.swap P.x P.y) = Y₂ := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    dsimp only [X₂, Y₂]
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    exact if_congr (by simp [H_B']) rfl rfl
  have hY2_pow_xx : ∀ t : ℕ, (Y₂ ^ t) P.x P.x = (X₂ ^ t) P.y P.y := fun t => by
    rw [← hY2_reindex, reindex_pow]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hM_pathRev : M.reindex P.pathRev P.pathRev = M := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, M, SimpleGraph.adjMatrix_apply]
    have hiff : P.H_P.Adj (P.pathRev.symm a) (P.pathRev.symm b) ↔ P.H_P.Adj a b := by
      have hsym : ∀ w, P.pathRev.symm w = P.pathRev w := fun _ => rfl
      rw [hsym, hsym]
      exact ⟨fun h => by simpa [P.pathRev_involutive] using P.pathRev_adj_H_P h, P.pathRev_adj_H_P⟩
    exact if_congr hiff rfl rfl
  have hX2_pathRev : X₂.reindex P.pathRev P.pathRev = Y₂ := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    dsimp only [X₂, Y₂]
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    have hsym : ∀ w, P.pathRev.symm w = P.pathRev w := fun _ => rfl
    rw [hsym, hsym]
    -- On V_B (and its image under swap x y), pathRev coincides with swap x y!
    have hrev_eq_swap : ∀ w : W, (P.pathRev w ∈ P.V_B ∨ Equiv.swap P.x P.y w ∈ P.V_B) →
        P.pathRev w = Equiv.swap P.x P.y w := by
      intro w hw
      by_cases hwx : w = P.x
      · subst hwx; rw [P.pathRev_x, Equiv.swap_apply_left]
      · by_cases hwy : w = P.y
        · subst hwy; rw [P.pathRev_y, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]
          rcases hw with h1 | h2
          · by_cases hr : ∃ i : Fin (P.s + 1), P.q i = w
            · rcases hr with ⟨i, rfl⟩
              rw [P.pathRev_q] at h1
              have hrev_s := P.hBP_inter (Fin.rev i) h1
              have hi0 : i = 0 := by
                have := congrArg Fin.rev hrev_s; rw [Fin.rev_rev] at this
                rw [this]; apply Fin.ext; simp
              subst hi0; exact absurd rfl hwx
            · change (if h : ∃ i, P.q i = w then _ else w) = w; rw [dite_eq_right hr]
          · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy] at h2
            by_cases hr : ∃ i : Fin (P.s + 1), P.q i = w
            · rcases hr with ⟨i, rfl⟩
              have his := P.hBP_inter i h2
              exact absurd (by rw [his]; rfl : P.q i = P.y) hwy
            · change (if h : ∃ i, P.q i = w then _ else w) = w; rw [dite_eq_right hr]
    have hiff : P.H_B.Adj (P.pathRev a) (P.pathRev b) ↔
        P.H_B.Adj (Equiv.swap P.x P.y a) (Equiv.swap P.x P.y b) := by
      constructor
      · intro h
        obtain ⟨ha, hb⟩ := P.hB_supp _ _ h
        rwa [← hrev_eq_swap a (Or.inl ha), ← hrev_eq_swap b (Or.inl hb)]
      · intro h
        obtain ⟨ha, hb⟩ := P.hB_supp _ _ h
        rwa [hrev_eq_swap a (Or.inr ha), hrev_eq_swap b (Or.inr hb)]
    exact if_congr hiff rfl rfl
  -- Support lemmas for powers of X₁, X₂, Y₂, M:
  have hX1_supp : ∀ t ≥ 1, ∀ a b, (X₁ ^ t) a b ≠ 0 → a ∈ P.V_A ∧ b ∈ P.V_A := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    clear ht
    induction m with
    | zero =>
      intro a b hne; simp only [pow_one, X₁, SimpleGraph.adjMatrix_apply] at hne
      have hadj : P.H_A.Adj a b := by by_contra hn; exact hne (ite_eq_right hn)
      exact P.hA_supp a b hadj
    | succ m ih =>
      intro a b hne
      rw [pow_succ, Matrix.mul_apply] at hne
      have hex : ∃ w, (X₁ ^ (m + 1)) a w * X₁ w b ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun w _ => h w)
      rcases hex with ⟨w, hw⟩
      have h1 := ih a w (left_ne_zero_of_mul hw)
      have h2 : P.H_A.Adj w b := by
        by_contra hn; exact right_ne_zero_of_mul hw (by simp [X₁, SimpleGraph.adjMatrix_apply, hn])
      exact ⟨h1.1, (P.hA_supp w b h2).2⟩
  have hX2_supp : ∀ t ≥ 1, ∀ a b, (X₂ ^ t) a b ≠ 0 → a ∈ P.V_B ∧ b ∈ P.V_B := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    clear ht
    induction m with
    | zero =>
      intro a b hne; simp only [pow_one, X₂, SimpleGraph.adjMatrix_apply] at hne
      have hadj : P.H_B.Adj a b := by by_contra hn; exact hne (ite_eq_right hn)
      exact P.hB_supp a b hadj
    | succ m ih =>
      intro a b hne
      rw [pow_succ, Matrix.mul_apply] at hne
      have hex : ∃ w, (X₂ ^ (m + 1)) a w * X₂ w b ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun w _ => h w)
      rcases hex with ⟨w, hw⟩
      have h1 := ih a w (left_ne_zero_of_mul hw)
      have h2 : P.H_B.Adj w b := by
        by_contra hn; exact right_ne_zero_of_mul hw (by simp [X₂, SimpleGraph.adjMatrix_apply, hn])
      exact ⟨h1.1, (P.hB_supp w b h2).2⟩
  have hY2_supp : ∀ t ≥ 1, ∀ a b, (Y₂ ^ t) a b ≠ 0 →
      ((a ∈ P.V_B ∧ a ≠ P.y) ∨ a = P.x) ∧ ((b ∈ P.V_B ∧ b ≠ P.y) ∨ b = P.x) := by
    intro t ht a b hne
    rw [← hY2_reindex, reindex_pow, Matrix.reindex_apply, Matrix.submatrix_apply] at hne
    obtain ⟨ha, hb⟩ := hX2_supp t ht _ _ hne
    have hmem : ∀ w, Equiv.swap P.x P.y w ∈ P.V_B → (w ∈ P.V_B ∧ w ≠ P.y) ∨ w = P.x := fun w hw => by
      by_cases hwx : w = P.x
      · exact Or.inr hwx
      · by_cases hwy : w = P.y
        · subst hwy; rw [Equiv.swap_apply_right] at hw
          exact False.elim (Finset.disjoint_left.mp P.hAB_disj P.hx_mem_A hw)
        · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy] at hw; exact Or.inl ⟨hw, hwy⟩
    exact ⟨hmem a ha, hmem b hb⟩
  have hM_supp : ∀ c : ℕ, ∀ (u_idx : Bool) (a : W),
      (M ^ c) (if u_idx then P.y else P.x) a ≠ 0 → ∃ i : Fin (P.s + 1), P.q i = a := by
    intro c u_idx a hne
    cases c with
    | zero =>
      simp only [pow_zero, Matrix.one_apply] at hne
      have heq : (if u_idx then P.y else P.x) = a := by by_contra h; exact hne (ite_eq_right h)
      cases u_idx
      · exact ⟨0, heq⟩
      · exact ⟨⟨P.s, Nat.lt_succ_self P.s⟩, heq⟩
    | succ c =>
      rw [pow_succ, Matrix.mul_apply] at hne
      have hex : ∃ w, (M ^ c) (if u_idx then P.y else P.x) w * M w a ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun w _ => h w)
      rcases hex with ⟨w, hw⟩
      have hadj : P.H_P.Adj w a := by
        by_contra hn; exact right_ne_zero_of_mul hw (by simp [M, SimpleGraph.adjMatrix_apply, hn])
      rcases hadj with ⟨i, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · exact ⟨i.succ, rfl⟩
      · exact ⟨i.castSucc, rfl⟩
  -- Key inductive portal lemma: for EVERY list L and EVERY u_idx, v_idx : Bool,
  -- (listProd matH L) (port u_idx) (port v_idx) <= (listProd matH' L) P.x P.x!
  let port : Bool → W := fun b => if b then P.y else P.x
  have hportal : ∀ (m : ℕ) (L : List (Fin 3)), L.length = m →
      ∀ (u_idx v_idx : Bool),
        listProd matH L (port u_idx) (port v_idx) ≤ listProd matH' L P.x P.x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro L hL u_idx v_idx
      -- Peel leading 1's (M's) off L: L = replicate c 1 ++ rest, where rest is [] or starts with d ∈ {0, 2}!
      have hpeel1 : ∀ (l : List (Fin 3)),
          ∃ (c : ℕ) (rest : List (Fin 3)), l = List.replicate c 1 ++ rest ∧
            (rest = [] ∨ ∃ d : Fin 3, ∃ rest', d ≠ 1 ∧ rest = d :: rest') := by
        intro l
        induction l with
        | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
        | cons a t iht =>
          by_cases ha : a = 1
          · subst ha
            rcases iht with ⟨c, rest, rfl, hrest⟩
            exact ⟨c + 1, rest, by simp [List.replicate_succ], hrest⟩
          · exact ⟨0, a :: t, rfl, Or.inr ⟨a, t, ha, rfl⟩⟩
      rcases hpeel1 L with ⟨c, rest, rfl, hrest⟩
      rcases hrest with rfl | ⟨d, rest', hd1, rfl⟩
      · -- L = replicate c 1: pure M^c!
        rw [List.append_nil, listProd_replicate, listProd_replicate]
        change (M ^ c) (port u_idx) (port v_idx) ≤ (M ^ c) P.x P.x
        cases u_idx <;> cases v_idx <;> simp only [port, ↓reduceIte, Bool.false_eq_true]
        · exact le_refl _
        · exact hMxy c
        · rw [hMyx c]; exact hMxy c
        · exact le_of_eq (hMyy c)
      · -- Peel maximal contiguous run of d's: d :: rest' = replicate (t + 1) d ++ tail (tail empty or head ≠ d)!
        have hpeeld : ∀ (l : List (Fin 3)),
            ∃ (t : ℕ) (tail : List (Fin 3)), l = List.replicate t d ++ tail ∧
              (tail = [] ∨ ∃ e : Fin 3, ∃ tail', e ≠ d ∧ tail = e :: tail') := by
          intro l
          induction l with
          | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
          | cons a s ihs =>
            by_cases ha : a = d
            · subst ha
              rcases ihs with ⟨t, tail, rfl, htail⟩
              exact ⟨t + 1, tail, by simp [List.replicate_succ], htail⟩
            · exact ⟨0, a :: s, rfl, Or.inr ⟨a, s, ha, rfl⟩⟩
        rcases hpeeld rest' with ⟨t, tail, rfl, htail⟩
        have hdecomp : List.replicate c 1 ++ (d :: (List.replicate t d ++ tail)) =
            List.replicate c 1 ++ List.replicate (t + 1) d ++ tail := by
          simp [List.replicate_succ, List.append_assoc]
        rw [hdecomp, listProd_append, listProd_append, listProd_replicate, listProd_replicate,
            listProd_append, listProd_append, listProd_replicate, listProd_replicate]
        have htail_len : tail.length < m := by
          rw [List.length_append, List.length_replicate, List.length_cons, List.length_append,
            List.length_replicate] at hL
          omega
        -- Split into d = 0 (X₁) vs d = 2 (X₂ / Y₂)!
        have hd_cases : d = 0 ∨ d = 2 := by fin_cases d; exact Or.inl rfl; exact absurd rfl hd1; exact Or.inr rfl
        rcases hd_cases with rfl | rfl
        · -- Case d = 0: X₁^(t + 1) collapses BOTH left and right vertices to P.x!
          have hM_le : (M ^ c) (port u_idx) P.x ≤ (M ^ c) P.x P.x := by
            cases u_idx <;> simp only [port, ↓reduceIte, Bool.false_eq_true]
            · exact le_refl _
            · rw [hMyx c]; exact hMxy c
          have htail_le : listProd matH tail P.x (port v_idx) ≤ listProd matH' tail P.x P.x :=
            ih tail.length htail_len tail rfl false v_idx
          -- Collapse LHS at (a = x, b = x):
          have hlhs_eq : ((M ^ c * X₁ ^ (t + 1)) * listProd matH tail) (port u_idx) (port v_idx) =
              (M ^ c) (port u_idx) P.x * (X₁ ^ (t + 1)) P.x P.x * listProd matH tail P.x (port v_idx) := by
            rw [Matrix.mul_apply]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P.x)]
            have hrest_b : ∑ b ∈ Finset.univ.erase P.x,
                (M ^ c * X₁ ^ (t + 1)) (port u_idx) b * listProd matH tail b (port v_idx) = 0 := by
              refine Finset.sum_eq_zero fun b hb => ?_
              have hbx : b ≠ P.x := (Finset.mem_erase.mp hb).1
              by_cases h1 : (M ^ c * X₁ ^ (t + 1)) (port u_idx) b = 0
              · rw [h1, zero_mul]
              · -- b must be in V_A (from X₁^(t+1)), AND b must be in V_P or V_B (from tail), impossible for b ≠ x!
                have hbA : b ∈ P.V_A := by
                  rw [Matrix.mul_apply] at h1
                  have hex : ∃ a, (M ^ c) (port u_idx) a * (X₁ ^ (t + 1)) a b ≠ 0 := by
                    by_contra h; push Not at h; exact h1 (Finset.sum_eq_zero fun a _ => h a)
                  rcases hex with ⟨a, ha⟩
                  exact (hX1_supp (t + 1) (by omega) a b (right_ne_zero_of_mul ha)).2
                have h2 : listProd matH tail b (port v_idx) = 0 := by
                  rcases htail with rfl | ⟨e, tail', he0, rfl⟩
                  · simp only [listProd, Matrix.one_apply]
                    rw [ite_eq_right]
                    intro hEq; rw [hEq] at hbA
                    cases v_idx
                    · exact hbx hEq
                    · exact Finset.disjoint_left.mp P.hAB_disj hbA P.hy_mem_B
                  · rw [listProd, Matrix.mul_apply]
                    refine Finset.sum_eq_zero fun w _ => ?_
                    have hmat0 : matH e b w = 0 := by
                      have he_cases : e = 1 ∨ e = 2 := by
                        fin_cases e; exact absurd rfl he0; exact Or.inl rfl; exact Or.inr rfl
                      rcases he_cases with rfl | rfl
                      · simp only [matH, Matrix.cons_val_one, Matrix.cons_val_zero, M, SimpleGraph.adjMatrix_apply]
                        rw [ite_eq_right]; intro hadj
                        rcases hadj with ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
                        · have hi0 := P.hAP_inter i.castSucc hbA
                          exact hbx (by rw [hi0]; rfl)
                        · have hi0 := P.hAP_inter i.succ hbA
                          have := congrArg Fin.val hi0; simp at this
                      · simp only [matH, Matrix.cons_val, X₂, SimpleGraph.adjMatrix_apply]
                        rw [ite_eq_right]; intro hadj
                        exact Finset.disjoint_left.mp P.hAB_disj hbA (P.hB_supp b w hadj).1
                    rw [hmat0, zero_mul]
                rw [h2, mul_zero]
            rw [hrest_b, add_zero]
            congr 1
            rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.x)]
            have hrest_a : ∑ a ∈ Finset.univ.erase P.x, (M ^ c) (port u_idx) a * (X₁ ^ (t + 1)) a P.x = 0 := by
              refine Finset.sum_eq_zero fun a ha => ?_
              have hax : a ≠ P.x := (Finset.mem_erase.mp ha).1
              by_cases h1 : (M ^ c) (port u_idx) a = 0
              · rw [h1, zero_mul]
              · by_cases h2 : (X₁ ^ (t + 1)) a P.x = 0
                · rw [h2, mul_zero]
                · exfalso
                  rcases hM_supp c u_idx a h1 with ⟨i, rfl⟩
                  have hi0 := P.hAP_inter i (hX1_supp (t + 1) (by omega) _ _ h2).1
                  exact hax (by rw [hi0]; rfl)
            rw [hrest_a, add_zero]
          -- Lower bound RHS at (a = x, b = x) (all terms are nonnegative!):
          have hrhs_ge : (M ^ c) P.x P.x * (X₁ ^ (t + 1)) P.x P.x * listProd matH' tail P.x P.x ≤
              ((M ^ c * X₁ ^ (t + 1)) * listProd matH' tail) P.x P.x := by
            rw [Matrix.mul_apply]
            have h1 : (M ^ c * X₁ ^ (t + 1)) P.x P.x * listProd matH' tail P.x P.x ≤
                ∑ b : W, (M ^ c * X₁ ^ (t + 1)) P.x b * listProd matH' tail b P.x :=
              Finset.single_le_sum (f := fun b => (M ^ c * X₁ ^ (t + 1)) P.x b * listProd matH' tail b P.x)
                (fun b _ => mul_nonneg (by
                  rw [Matrix.mul_apply]
                  exact Finset.sum_nonneg fun a _ => mul_nonneg (hM_nn c P.x a)
                    (mat_pow_nonneg (hmatH_nn 0) (t + 1) a b)) (hlistH'_nn tail b P.x))
                (Finset.mem_univ P.x)
            have h2 : (M ^ c) P.x P.x * (X₁ ^ (t + 1)) P.x P.x ≤ (M ^ c * X₁ ^ (t + 1)) P.x P.x := by
              rw [Matrix.mul_apply]
              exact Finset.single_le_sum (f := fun a => (M ^ c) P.x a * (X₁ ^ (t + 1)) a P.x)
                (fun a _ => mul_nonneg (hM_nn c P.x a) (mat_pow_nonneg (hmatH_nn 0) (t + 1) a P.x))
                (Finset.mem_univ P.x)
            have h3 := mul_le_mul_of_nonneg_right h2 (hlistH'_nn tail P.x P.x)
            linarith
          change ((M ^ c * X₁ ^ (t + 1)) * listProd matH tail) (port u_idx) (port v_idx) ≤
            ((M ^ c * X₁ ^ (t + 1)) * listProd matH' tail) P.x P.x
          rw [hlhs_eq]
          have hX1_nn : 0 ≤ (X₁ ^ (t + 1)) P.x P.x := mat_pow_nonneg (hmatH_nn 0) (t + 1) P.x P.x
          calc (M ^ c) (port u_idx) P.x * (X₁ ^ (t + 1)) P.x P.x * listProd matH tail P.x (port v_idx)
              ≤ (M ^ c) P.x P.x * (X₁ ^ (t + 1)) P.x P.x * listProd matH tail P.x (port v_idx) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hX1_nn) (hlistH_nn tail P.x (port v_idx))
            _ ≤ (M ^ c) P.x P.x * (X₁ ^ (t + 1)) P.x P.x * listProd matH' tail P.x P.x :=
                mul_le_mul_of_nonneg_left htail_le (mul_nonneg (hM_nn c P.x P.x) hX1_nn)
            _ ≤ ((M ^ c * X₁ ^ (t + 1)) * listProd matH' tail) P.x P.x := hrhs_ge
        · -- Case d = 2: X₂^(t + 1) collapses LHS to (a = y, b = y), while Y₂^(t + 1) lower-bounds RHS at (a = x, b = x)!
          have hM_le : (M ^ c) (port u_idx) P.y ≤ (M ^ c) P.x P.x := by
            cases u_idx
            · exact hMxy c
            · exact le_of_eq (hMyy c)
          have htail_le : listProd matH tail P.y (port v_idx) ≤ listProd matH' tail P.x P.x :=
            ih tail.length htail_len tail rfl true v_idx
          have hlhs_eq : ((M ^ c * X₂ ^ (t + 1)) * listProd matH tail) (port u_idx) (port v_idx) =
              (M ^ c) (port u_idx) P.y * (X₂ ^ (t + 1)) P.y P.y * listProd matH tail P.y (port v_idx) := by
            rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.y)]
            have hrest_b : ∑ b ∈ Finset.univ.erase P.y,
                (M ^ c * X₂ ^ (t + 1)) (port u_idx) b * listProd matH tail b (port v_idx) = 0 := by
              refine Finset.sum_eq_zero fun b hb => ?_
              have hby : b ≠ P.y := (Finset.mem_erase.mp hb).1
              by_cases h1 : (M ^ c * X₂ ^ (t + 1)) (port u_idx) b = 0
              · rw [h1, zero_mul]
              · have hbB : b ∈ P.V_B := by
                  rw [Matrix.mul_apply] at h1
                  have hex : ∃ a, (M ^ c) (port u_idx) a * (X₂ ^ (t + 1)) a b ≠ 0 := by
                    by_contra h; push Not at h; exact h1 (Finset.sum_eq_zero fun a _ => h a)
                  rcases hex with ⟨a, ha⟩
                  exact (hX2_supp (t + 1) (by omega) a b (right_ne_zero_of_mul ha)).2
                have h2 : listProd matH tail b (port v_idx) = 0 := by
                  rcases htail with rfl | ⟨e, tail', he2, rfl⟩
                  · simp only [listProd, Matrix.one_apply]
                    rw [ite_eq_right]
                    intro hEq; rw [hEq] at hbB
                    cases v_idx
                    · exact Finset.disjoint_left.mp P.hAB_disj P.hx_mem_A hbB
                    · exact hby hEq
                  · rw [listProd, Matrix.mul_apply]
                    refine Finset.sum_eq_zero fun w _ => ?_
                    have hmat0 : matH e b w = 0 := by
                      have he_cases : e = 0 ∨ e = 1 := by
                        fin_cases e; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl he2
                      rcases he_cases with rfl | rfl
                      · simp only [matH, Matrix.cons_val_zero, X₁, SimpleGraph.adjMatrix_apply]
                        rw [ite_eq_right]; intro hadj
                        exact Finset.disjoint_left.mp P.hAB_disj (P.hA_supp b w hadj).1 hbB
                      · simp only [matH, Matrix.cons_val_one, Matrix.cons_val_zero, M, SimpleGraph.adjMatrix_apply]
                        rw [ite_eq_right]; intro hadj
                        rcases hadj with ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
                        · have his := P.hBP_inter i.castSucc hbB
                          have := congrArg Fin.val his; dsimp at this; have := i.isLt; omega
                        · have his := P.hBP_inter i.succ hbB
                          exact hby (by rw [his]; rfl)
                    rw [hmat0, zero_mul]
                rw [h2, mul_zero]
            rw [hrest_b, add_zero]
            congr 1
            rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.y)]
            have hrest_a : ∑ a ∈ Finset.univ.erase P.y, (M ^ c) (port u_idx) a * (X₂ ^ (t + 1)) a P.y = 0 := by
              refine Finset.sum_eq_zero fun a ha => ?_
              have hay : a ≠ P.y := (Finset.mem_erase.mp ha).1
              by_cases h1 : (M ^ c) (port u_idx) a = 0
              · rw [h1, zero_mul]
              · by_cases h2 : (X₂ ^ (t + 1)) a P.y = 0
                · rw [h2, mul_zero]
                · exfalso
                  rcases hM_supp c u_idx a h1 with ⟨i, rfl⟩
                  have his := P.hBP_inter i (hX2_supp (t + 1) (by omega) _ _ h2).1
                  exact hay (by rw [his]; rfl)
            rw [hrest_a, add_zero]
          have hrhs_ge : (M ^ c) P.x P.x * (Y₂ ^ (t + 1)) P.x P.x * listProd matH' tail P.x P.x ≤
              ((M ^ c * Y₂ ^ (t + 1)) * listProd matH' tail) P.x P.x := by
            rw [Matrix.mul_apply]
            have h1 : (M ^ c * Y₂ ^ (t + 1)) P.x P.x * listProd matH' tail P.x P.x ≤
                ∑ b : W, (M ^ c * Y₂ ^ (t + 1)) P.x b * listProd matH' tail b P.x :=
              Finset.single_le_sum (f := fun b => (M ^ c * Y₂ ^ (t + 1)) P.x b * listProd matH' tail b P.x)
                (fun b _ => mul_nonneg (by
                  rw [Matrix.mul_apply]
                  exact Finset.sum_nonneg fun a _ => mul_nonneg (hM_nn c P.x a)
                    (mat_pow_nonneg (hmatH'_nn 2) (t + 1) a b)) (hlistH'_nn tail b P.x))
                (Finset.mem_univ P.x)
            have h2 : (M ^ c) P.x P.x * (Y₂ ^ (t + 1)) P.x P.x ≤ (M ^ c * Y₂ ^ (t + 1)) P.x P.x := by
              rw [Matrix.mul_apply]
              exact Finset.single_le_sum (f := fun a => (M ^ c) P.x a * (Y₂ ^ (t + 1)) a P.x)
                (fun a _ => mul_nonneg (hM_nn c P.x a) (mat_pow_nonneg (hmatH'_nn 2) (t + 1) a P.x))
                (Finset.mem_univ P.x)
            have h3 := mul_le_mul_of_nonneg_right h2 (hlistH'_nn tail P.x P.x)
            linarith
          change ((M ^ c * X₂ ^ (t + 1)) * listProd matH tail) (port u_idx) (port v_idx) ≤
            ((M ^ c * Y₂ ^ (t + 1)) * listProd matH' tail) P.x P.x
          rw [hlhs_eq, ← hY2_pow_xx (t + 1)]
          have hY2_nn : 0 ≤ (Y₂ ^ (t + 1)) P.x P.x := mat_pow_nonneg (hmatH'_nn 2) (t + 1) P.x P.x
          calc (M ^ c) (port u_idx) P.y * (Y₂ ^ (t + 1)) P.x P.x * listProd matH tail P.y (port v_idx)
              ≤ (M ^ c) P.x P.x * (Y₂ ^ (t + 1)) P.x P.x * listProd matH tail P.y (port v_idx) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hY2_nn) (hlistH_nn tail P.y (port v_idx))
            _ ≤ (M ^ c) P.x P.x * (Y₂ ^ (t + 1)) P.x P.x * listProd matH' tail P.x P.x :=
                mul_le_mul_of_nonneg_left htail_le (mul_nonneg (hM_nn c P.x P.x) hY2_nn)
            _ ≤ ((M ^ c * Y₂ ^ (t + 1)) * listProd matH' tail) P.x P.x := hrhs_ge
  -- NOW compare trace (listProd matH L) <= trace (listProd matH' L) for EVERY word L : List (Fin 3)!
  have hword_le : ∀ (L : List (Fin 3)), (listProd matH L).trace ≤ (listProd matH' L).trace := by
    intro L
    by_cases hno2 : (2 : Fin 3) ∉ L
    · -- Case A: no 2 in L -> matH and matH' agree on every letter of L!
      have heq : listProd matH L = listProd matH' L := by
        induction L with
        | nil => rfl
        | cons a t iht =>
          have ha2 : a ≠ 2 := fun h => hno2 (h ▸ List.mem_cons_self)
          have hmat : matH a = matH' a := by
            fin_cases a
            · rfl
            · rfl
            · exact absurd rfl ha2
          rw [listProd, listProd, hmat, iht (fun hm => hno2 (List.mem_cons_of_mem _ hm))]
      rw [heq]
    · by_cases hno0 : (0 : Fin 3) ∉ L
      · -- Case B: no 0 in L -> conjugate by P.pathRev!
        have heq : (listProd matH L).reindex P.pathRev P.pathRev = listProd matH' L := by
          clear hno2
          induction L with
          | nil =>
            ext a b; simp [listProd, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
          | cons a t iht =>
            have ha0 : a ≠ 0 := fun h => hno0 (h ▸ List.mem_cons_self)
            have hmat : (matH a).reindex P.pathRev P.pathRev = matH' a := by
              fin_cases a
              · exact absurd rfl ha0
              · simpa [matH, matH'] using hM_pathRev
              · simpa [matH, matH'] using hX2_pathRev
            rw [listProd, listProd, ← hmat, ← iht (fun hm => hno0 (List.mem_cons_of_mem _ hm))]
            ext u v
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
            exact (Equiv.sum_comp P.pathRev.symm (fun w => matH a (P.pathRev.symm u) w * listProd matH t w (P.pathRev.symm v))).symm
        rw [← heq]
        simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact le_of_eq (Equiv.sum_comp P.pathRev.symm (fun w => listProd matH L w w)).symm
      · -- Case C (BASEPOINT FIX!): L contains BOTH 0 and 2!
        -- Rotate L cyclically so the rotated list L' starts with 0 and ends with ≠ 0!
        push Not at hno2 hno0
        have hrot : ∃ r : ℕ, ∃ L' : List (Fin 3), L.rotate r = L' ∧
            ∃ (t : List (Fin 3)) (last : Fin 3), L' = 0 :: (t ++ [last]) ∧ last ≠ 0 := by
          -- First rotate so element 0 is at the front, then find the last nonzero entry!
          have hpos : 0 < L.length := List.length_pos_of_mem hno0
          -- Consider indices i : Fin L.length with L[i] = 0 and L[(i + L.length - 1) % L.length] ≠ 0!
          have hex_trans : ∃ i : ℕ, i < L.length ∧ L[i]? = some 0 ∧
              L[(i + L.length - 1) % L.length]? ≠ some 0 := by
            by_contra hall; push Not at hall
            -- If every 0 is preceded cyclically by 0, then all entries are 0, contradicting 2 ∈ L!
            obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hno0
            have hall0 : ∀ d : ℕ, L[(i₀ + d * (L.length - 1)) % L.length]? = some 0 := by
              intro d; induction d with
              | zero =>
                rw [Nat.zero_mul, add_zero, Nat.mod_eq_of_lt hi₀_lt,
                    List.getElem?_eq_getElem hi₀_lt, hi₀_eq]
              | succ d ih =>
                set idx := (i₀ + d * (L.length - 1)) % L.length
                have hidx_lt : idx < L.length := Nat.mod_lt _ hpos
                have hnext := hall idx hidx_lt ih
                have hmod : (idx + L.length - 1) % L.length =
                    (i₀ + (d + 1) * (L.length - 1)) % L.length := by
                  have h1 : idx + L.length - 1 = idx + (L.length - 1) := by omega
                  rw [h1, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.add_mod]
                  congr 1; ring
                rwa [← hmod]
            obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := List.mem_iff_getElem.mp hno2
            set d := (i₀ + L.length - j₀) % L.length
            have hstep : (i₀ + d * (L.length - 1)) % L.length = j₀ := by
              have hd_lt : d < L.length := Nat.mod_lt _ hpos
              have hcong : (i₀ + d * (L.length - 1) + d) % L.length = i₀ % L.length := by
                have h1 : i₀ + d * (L.length - 1) + d = i₀ + d * L.length := by
                  have : d * (L.length - 1) + d = d * (L.length - 1 + 1) := by ring
                  rw [add_assoc, this, Nat.sub_add_cancel hpos]
                rw [h1, Nat.add_mul_mod_self_right]
              have hcong2 : (j₀ + d) % L.length = i₀ % L.length := by
                rw [Nat.add_mod, show d % L.length = (i₀ + L.length - j₀) % L.length from Nat.mod_mod _ _,
                  ← Nat.add_mod]
                have h1 : j₀ + (i₀ + L.length - j₀) = i₀ + L.length := by omega
                rw [h1, Nat.add_mod_right]
              set x := (i₀ + d * (L.length - 1)) % L.length
              have hx_lt : x < L.length := Nat.mod_lt _ hpos
              have hmod_eq : (x + d) % L.length = (j₀ + d) % L.length := by
                dsimp only [x]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hcong, ← hcong2]
              have hcancel : ∀ a b c m : ℕ, a < m → b < m → c < m → (a + c) % m = (b + c) % m → a = b := by
                intro a b c m ha hb hc hm
                by_cases h1 : a + c < m <;> by_cases h2 : b + c < m
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; omega
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hm; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
              exact hcancel x j₀ d L.length hx_lt hj₀_lt hd_lt hmod_eq
            have h0 := hall0 d
            rw [hstep, List.getElem?_eq_getElem hj₀_lt, hj₀_eq] at h0
            exact absurd (Option.some.inj h0) (by decide)
          rcases hex_trans with ⟨i, hi_lt, hi0, hiprev⟩
          set L' := L.rotate i
          have hL'_len : L'.length = L.length := List.length_rotate L i
          have hL'_ge2 : 2 ≤ L'.length := by
            have hne : i ≠ (i + L.length - 1) % L.length := fun h => by
              rw [← h] at hiprev; exact hiprev hi0
            by_contra hlt
            have hlen1 : L.length = 1 := by omega
            have hi_z : i = 0 := by omega
            subst hi_z; simp [hlen1] at hne
          have hhead : L'[0]? = some 0 := by
            rw [List.getElem?_rotate (by omega : 0 < L.length)]
            simpa [Nat.mod_eq_of_lt hi_lt] using hi0
          have hlast : L'[L'.length - 1]? ≠ some 0 := by
            rw [hL'_len, List.getElem?_rotate (by omega : L.length - 1 < L.length)]
            have : (L.length - 1 + i) % L.length = (i + L.length - 1) % L.length := by congr 1; omega
            rwa [this]
          cases hL'eq : L' with
          | nil => rw [hL'eq] at hL'_ge2; simp at hL'_ge2
          | cons a s =>
            have ha0 : a = 0 := Option.some.inj (by simpa [hL'eq] using hhead)
            subst ha0
            have hs_ne : s ≠ [] := by intro h; subst h; rw [hL'eq] at hL'_ge2; simp at hL'_ge2
            refine ⟨i, 0 :: s, hL'eq, s.dropLast, s.getLast hs_ne, ?_, ?_⟩
            · rw [List.dropLast_append_getLast hs_ne]
            · intro hlast0
              apply hlast
              rw [hL'eq]
              simp only [List.length_cons, Nat.add_sub_cancel]
              have hget : (0 :: s)[s.length]? = some (s.getLast hs_ne) := by
                have hpos_s : 0 < s.length := List.length_pos_of_ne_nil hs_ne
                rw [show s.length = (s.length - 1) + 1 by omega, List.getElem?_cons_succ,
                  List.getElem?_eq_getElem (by omega : s.length - 1 < s.length), List.getLast_eq_getElem]
              rw [hget, hlast0]
        rcases hrot with ⟨r, L', hr_eq, t, last, rfl, hlast_ne0⟩
        rw [← trace_listProd_rotate matH L r, ← trace_listProd_rotate matH' L r, hr_eq]
        -- In trace (listProd matH (0 :: (t ++ [last]))), ONLY u = P.x can be nonzero!
        have htr_lhs : (listProd matH (0 :: (t ++ [last]))).trace =
            listProd matH (0 :: (t ++ [last])) P.x P.x := by
          simp only [Matrix.trace, Matrix.diag]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P.x)]
          have hrest : ∑ u ∈ Finset.univ.erase P.x, listProd matH (0 :: (t ++ [last])) u u = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            have hux : u ≠ P.x := (Finset.mem_erase.mp hu).1
            by_contra hne
            -- u must lie in V_A (from leading 0 = X₁)!
            have huA : u ∈ P.V_A := by
              rw [listProd, Matrix.mul_apply] at hne
              have hex : ∃ w, X₁ u w * listProd matH (t ++ [last]) w u ≠ 0 := by
                by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun w _ => h w)
              rcases hex with ⟨w, hw⟩
              have hadj : P.H_A.Adj u w := by
                by_contra hn; exact left_ne_zero_of_mul hw (by simp [X₁, SimpleGraph.adjMatrix_apply, hn])
              exact (P.hA_supp u w hadj).1
            -- AND u must lie in V_P (if last = 1) or V_B (if last = 2)!
            rw [show 0 :: (t ++ [last]) = (0 :: t) ++ [last] from rfl, listProd_append,
              Matrix.mul_apply] at hne
            have hex : ∃ w, listProd matH (0 :: t) u w * matH last w u ≠ 0 := by
              by_contra h; push Not at h
              exact hne (Finset.sum_eq_zero fun w _ => by
                have := h w; simpa [listProd, Matrix.mul_one] using this)
            rcases hex with ⟨w, hw⟩
            have hlast_cases : last = 1 ∨ last = 2 := by
              fin_cases last; exact absurd rfl hlast_ne0; exact Or.inl rfl; exact Or.inr rfl
            rcases hlast_cases with rfl | rfl
            · have hadj : P.H_P.Adj w u := by
                by_contra hn; exact right_ne_zero_of_mul hw (by simp [matH, M, SimpleGraph.adjMatrix_apply, hn])
              rcases hadj with ⟨i, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
              · have hi0 := P.hAP_inter i.succ huA; have := congrArg Fin.val hi0; simp at this
              · have hi0 := P.hAP_inter i.castSucc huA; exact hux (by rw [hi0]; rfl)
            · have hadj : P.H_B.Adj w u := by
                by_contra hn; exact right_ne_zero_of_mul hw (by simp [matH, X₂, SimpleGraph.adjMatrix_apply, hn])
              exact Finset.disjoint_left.mp P.hAB_disj huA (P.hB_supp w u hadj).2
          rw [hrest, add_zero]
        have htr_rhs : listProd matH' (0 :: (t ++ [last])) P.x P.x ≤
            (listProd matH' (0 :: (t ++ [last]))).trace := by
          simp only [Matrix.trace, Matrix.diag]
          exact Finset.single_le_sum (f := fun u => listProd matH' (0 :: (t ++ [last])) u u)
            (fun u _ => hlistH'_nn _ u u) (Finset.mem_univ P.x)
        exact le_trans (le_of_eq htr_lhs) (le_trans (hportal _ _ rfl false false) htr_rhs)
  -- Finally, exhibit strict inequality on the witness word w₀ = [0, ..., 0, 2, 2] of length 2k >= 4!
  let w₀ : Fin (2 * k) → Fin 3 := fun i => if i.1 < 2 * k - 2 then 0 else 2
  have hw₀_list : List.ofFn w₀ = List.replicate (2 * k - 2) 0 ++ List.replicate 2 2 := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      dsimp only [w₀]
      by_cases hi : i < 2 * k - 2
      · rw [ite_eq_left hi, List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [ite_eq_right hi, List.getElem_append_right (by simp; omega), List.getElem_replicate]
  have hw₀_lt : (listProd matH (List.ofFn w₀)).trace < (listProd matH' (List.ofFn w₀)).trace := by
    rw [hw₀_list, listProd_append, listProd_replicate, listProd_replicate,
        listProd_append, listProd_replicate, listProd_replicate]
    change (X₁ ^ (2 * k - 2) * X₂ ^ 2).trace < (X₁ ^ (2 * k - 2) * Y₂ ^ 2).trace
    -- LHS = 0 because X₁^(2k-2) * X₂^2 = 0 (since V_A ∩ V_B = ∅)!
    have hlhs0 : (X₁ ^ (2 * k - 2) * X₂ ^ 2).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases h1 : (X₁ ^ (2 * k - 2)) u w = 0
      · rw [h1, zero_mul]
      · by_cases h2 : (X₂ ^ 2) w u = 0
        · rw [h2, mul_zero]
        · exfalso
          exact Finset.disjoint_left.mp P.hAB_disj
            (hX1_supp (2 * k - 2) (by omega) u w h1).2 (hX2_supp 2 (by omega) w u h2).1
    -- RHS >= (X₁^(2k-2)) x x * (Y₂^2) x x >= 1 > 0!
    have hX1_sq_ge1 : 1 ≤ (X₁ ^ 2) P.x P.x := by
      rcases hexA with ⟨uA, huA⟩
      rw [sq, Matrix.mul_apply]
      have hterm : X₁ P.x uA * X₁ uA P.x = 1 := by
        simp [X₁, SimpleGraph.adjMatrix_apply, huA, huA.symm]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun w => X₁ P.x w * X₁ w P.x)
        (fun w _ => mul_nonneg (hmatH_nn 0 P.x w) (hmatH_nn 0 w P.x)) (Finset.mem_univ uA)
    have hX1_even_ge1 : ∀ j : ℕ, 1 ≤ (X₁ ^ (2 * j)) P.x P.x := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, Matrix.mul_apply]
        have h1 : 1 ≤ (X₁ ^ (2 * j)) P.x P.x * (X₁ ^ 2) P.x P.x := by nlinarith
        exact le_trans h1 (Finset.single_le_sum (f := fun w => (X₁ ^ (2 * j)) P.x w * (X₁ ^ 2) w P.x)
          (fun w _ => mul_nonneg (mat_pow_nonneg (hmatH_nn 0) (2 * j) P.x w)
            (mat_pow_nonneg (hmatH_nn 0) 2 w P.x)) (Finset.mem_univ P.x))
    have hY2_sq_ge1 : 1 ≤ (Y₂ ^ 2) P.x P.x := by
      rw [hY2_pow_xx 2, sq, Matrix.mul_apply]
      rcases hexB with ⟨uB, huB⟩
      have hterm : X₂ P.y uB * X₂ uB P.y = 1 := by
        simp [X₂, SimpleGraph.adjMatrix_apply, huB, huB.symm]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun w => X₂ P.y w * X₂ w P.y)
        (fun w _ => mul_nonneg (hmatH_nn 2 P.y w) (hmatH_nn 2 w P.y)) (Finset.mem_univ uB)
    have hrhs_ge1 : 1 ≤ (X₁ ^ (2 * k - 2) * Y₂ ^ 2).trace := by
      simp only [Matrix.trace, Matrix.diag]
      have h1 : (X₁ ^ (2 * k - 2) * Y₂ ^ 2) P.x P.x ≤
          ∑ u : W, (X₁ ^ (2 * k - 2) * Y₂ ^ 2) u u :=
        Finset.single_le_sum (f := fun u => (X₁ ^ (2 * k - 2) * Y₂ ^ 2) u u)
          (fun u _ => by
            rw [Matrix.mul_apply]
            exact Finset.sum_nonneg fun w _ => mul_nonneg (mat_pow_nonneg (hmatH'_nn 0) (2 * k - 2) u w)
              (mat_pow_nonneg (hmatH'_nn 2) 2 w u)) (Finset.mem_univ P.x)
      have h2 : (X₁ ^ (2 * k - 2)) P.x P.x * (Y₂ ^ 2) P.x P.x ≤
          (X₁ ^ (2 * k - 2) * Y₂ ^ 2) P.x P.x := by
        rw [Matrix.mul_apply]
        exact Finset.single_le_sum (f := fun w => (X₁ ^ (2 * k - 2)) P.x w * (Y₂ ^ 2) w P.x)
          (fun w _ => mul_nonneg (mat_pow_nonneg (hmatH'_nn 0) (2 * k - 2) P.x w)
            (mat_pow_nonneg (hmatH'_nn 2) 2 w P.x)) (Finset.mem_univ P.x)
      have h3 : 1 ≤ (X₁ ^ (2 * k - 2)) P.x P.x := by
        rw [show 2 * k - 2 = 2 * (k - 1) by omega]; exact hX1_even_ge1 (k - 1)
      nlinarith
    linarith
  -- Sum over all words w : Fin (2 * k) → Fin 3!
  have hmatH_sum : matH 0 + matH 1 + matH 2 = X₁ + M + X₂ := rfl
  have hmatH'_sum : matH' 0 + matH' 1 + matH' 2 = X₁ + M + Y₂ := rfl
  rw [hH_sum, hH'_sum, ← hmatH_sum, ← hmatH'_sum, sum_add_three_pow, sum_add_three_pow,
    Matrix.trace_sum, Matrix.trace_sum]
  exact Finset.sum_lt_sum (fun w _ => hword_le (List.ofFn w)) ⟨w₀, Finset.mem_univ w₀, hw₀_lt⟩

end PathGluedPair

/-! ## Section 4: Theorem 2 - Strict GTS & Tree Extremality for All Integer Orders `k >= 2` -/

/-- **Theorem 2 (GTS Step)**: Under any nontrivial bare-path GTS `T → B.gtsGraph`, EVERY
integer Laplacian spectral moment `S_k(T) = ∑ (lapEig T i)^k` (`k >= 2`) strictly increases! -/
theorem spectral_moment_gts_lt {n r : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) (B : BarePath T r)
    (hexA : ∃ wA, T.Adj B.x wA ∧ wA ≠ B.p ⟨1, by have := B.hr; omega⟩)
    (hexB : ∃ wB, T.Adj B.y wB ∧ wB ≠ B.yp)
    {k : ℕ} (hk : 2 ≤ k) :
    ∑ i : Fin n, (lapEig T i) ^ k < ∑ i : Fin n, (lapEig B.gtsGraph i) ^ k := by
  classical
  have hT' : B.gtsGraph.IsTree := B.gtsGraph_isTree hT
  set P := B.toSubdivPathGlued hT
  have hH_eq : P.H = subdivGraph T := B.toSubdivPathGlued_H_eq hT
  have hiso : subdivGraph B.gtsGraph ≃g P.H' := B.subdivGtsIso hT
  have heven : Even P.s := ⟨r, by change 2 * r = r + r; omega⟩
  have h0_lt : (0 : Fin (r + 1)).1 < r := by dsimp; have := B.hr; omega
  have hPx : P.x = Sum.inl B.x := by
    have h : P.q 0 = Sum.inl (B.p 0) := by unfold P BarePath.toSubdivPathGlued; simp
    exact h
  have hPy : P.y = Sum.inl B.y := by
    have hev : Even (2 * r) := ⟨r, by omega⟩
    have h : P.q ⟨2 * r, Nat.lt_succ_self (2 * r)⟩ = Sum.inl B.y := by
      unfold P BarePath.toSubdivPathGlued; dsimp only; rw [dite_eq_left hev]
      congr 2; apply Fin.ext; dsimp; omega
    exact h
  -- Build H_A witness at P.x and H_B witness at P.y (same witnesses as in PathGluedGTS.lean!)
  rcases hexA with ⟨wA, hxwA, hwA_ne⟩
  rcases hexB with ⟨wB, hywB, hwB_ne⟩
  have hpropsB := B.nbr_y_outside_props hT hywB hwB_ne
  have hexA_P : ∃ uA, P.H_A.Adj P.x uA := by
    refine ⟨Sum.inr ⟨s(B.x, wA), SimpleGraph.mem_edgeFinset.mpr hxwA⟩, ?_⟩
    rw [hPx]
    have hne_last : s(B.x, wA) ≠ s(B.yp, B.y) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hr1 : r = 1 := by
          have := congrArg Fin.val (B.hp_inj h1); dsimp [BarePath.x, BarePath.yp] at this
          have := B.hr; omega
        apply hwA_ne
        rw [h2]; unfold BarePath.y; congr 1; apply Fin.ext; dsimp; omega
      · exact B.x_ne_y h1
    have hwA_notB : ¬B.sideB wA := fun h =>
      B.not_sideB_of_lt_r hT 0 h0_lt ((B.sideB_adj_iff hxwA hne_last).mpr h)
    have hwA_not_p : ∀ j : Fin (r + 1), 0 < j.1 → wA ≠ B.p j := by
      intro j hj0 hEq
      subst hEq
      have hj1 : 1 < j.1 := by
        have : j ≠ ⟨1, by have := B.hr; omega⟩ := fun h => hwA_ne (by rw [h])
        have : j.1 ≠ 1 := fun h => this (Fin.ext h)
        omega
      have h0j : (0 : Fin (r + 1)).1 ≤ j.1 := by dsimp; omega
      let wf := B.walkForward 0 j h0j
      have hnot_e : s(B.p j, B.p 0) ∉ wf.edges := by
        intro hm
        rcases B.walkForward_edges_mem 0 j h0j _ hm with ⟨k', _, hk2, hkeq⟩
        rw [Sym2.eq_iff] at hkeq
        rcases hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 := congrArg Fin.val (B.hp_inj h1); dsimp at hv1; omega
        · have hv2 := congrArg Fin.val (B.hp_inj h2)
          have hv1 := congrArg Fin.val (B.hp_inj h1); dsimp at hv1 hv2; omega
      have hxwA' : T.Adj (B.p j) (B.p 0) := hxwA.symm
      have hcyc : (SimpleGraph.Walk.cons hxwA' wf.toPath.1).IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        exact ⟨wf.toPath.2, fun hm => hnot_e (SimpleGraph.Walk.edges_toPath_subset_edges wf hm)⟩
      exact hT.isAcyclic _ hcyc
    have hx_not_p : ∀ j : Fin (r + 1), 0 < j.1 → B.x ≠ B.p j := fun j hj0 hEq => by
      have := congrArg Fin.val (B.hp_inj hEq); simp at this; omega
    refine ⟨by simp [subdivGraph], ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.not_sideB_of_lt_r hT 0 h0_lt, hx_not_p⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨B.not_sideB_of_lt_r hT 0 h0_lt, hx_not_p⟩
        · exact ⟨hwA_notB, hwA_not_p⟩⟩
  have hexB_P : ∃ uB, P.H_B.Adj P.y uB := by
    refine ⟨Sum.inr ⟨s(B.y, wB), SimpleGraph.mem_edgeFinset.mpr hywB⟩, ?_⟩
    rw [hPy]
    refine ⟨by simp [subdivGraph], ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.y_mem_sideB⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact B.y_mem_sideB
        · exact hpropsB.1⟩
  have htr_lt := P.trace_pathGlued_pow_lt heven hexA_P hexB_P hk
  -- Connect Tr(A(P.H)^(2k)) = Tr(A(subdivGraph T)^(2k)) and Tr(A(P.H')^(2k)) = Tr(A(subdivGraph B.gtsGraph)^(2k))!
  have hA_eq_T : P.H.adjMatrix ℝ = (subdivGraph T).adjMatrix ℝ := by
    ext a b; simp only [SimpleGraph.adjMatrix_apply]; exact if_congr (by rw [hH_eq]) rfl rfl
  have htr_eq_T' : ((subdivGraph B.gtsGraph).adjMatrix ℝ ^ (2 * k)).trace =
      ((P.H'.adjMatrix ℝ) ^ (2 * k)).trace := by
    have hre : ((subdivGraph B.gtsGraph).adjMatrix ℝ).reindex hiso.toEquiv hiso.toEquiv =
        P.H'.adjMatrix ℝ := by
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
      exact if_congr hiso.symm.map_adj_iff rfl rfl
    have hpow_re : ((subdivGraph B.gtsGraph).adjMatrix ℝ ^ (2 * k)).reindex hiso.toEquiv hiso.toEquiv =
        P.H'.adjMatrix ℝ ^ (2 * k) := by
      rw [← hre]
      clear hre
      induction (2 * k) with
      | zero => ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      | succ m ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext a b; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp hiso.symm.toEquiv _).symm
    rw [← hpow_re]
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp hiso.symm.toEquiv _).symm
  rw [hA_eq_T, ← htr_eq_T', trace_subdiv_adj_pow_two_mul T hT (by omega),
      trace_subdiv_adj_pow_two_mul B.gtsGraph hT' (by omega)] at htr_lt
  linarith

/-- **Theorem 2 (Integer Spectral Moments on Trees)**:
For every `n >= 3`, every tree `T` on `Fin n`, and every integer `k >= 2`:
1. `∑ i, (lapEig T i)^k <= ∑ i, (lapEig (starGraph n) i)^k`, strict iff `¬Nonempty (T ≃g starGraph n)`.
2. `∑ i, (lapEig (pathGraph n) i)^k <= ∑ i, (lapEig T i)^k`, strict iff `¬Nonempty (T ≃g pathGraph n)`. -/
theorem theorem2_spectral_moments_trees {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (hk : 2 ≤ k) :
    (∑ i : Fin n, (lapEig T i) ^ k ≤ ∑ i : Fin n, (lapEig (starGraph n) i) ^ k ∧
      (∑ i : Fin n, (lapEig T i) ^ k < ∑ i : Fin n, (lapEig (starGraph n) i) ^ k ↔
        ¬Nonempty (T ≃g starGraph n))) ∧
    (∑ i : Fin n, (lapEig (pathGraph n) i) ^ k ≤ ∑ i : Fin n, (lapEig T i) ^ k ∧
      (∑ i : Fin n, (lapEig (pathGraph n) i) ^ k < ∑ i : Fin n, (lapEig T i) ^ k ↔
        ¬Nonempty (T ≃g pathGraph n))) := by
  -- Helper: 1-step star GTS increasing S_k (same single-edge step as TreeExtremal.lean!)
  have hstep_star : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsTree → ¬Nonempty (G ≃g starGraph n) →
      ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
        G'.IsTree ∧ numLeaves G' = numLeaves G + 1 ∧
        ∑ i : Fin n, (lapEig G i) ^ k < ∑ i : Fin n, (lapEig G' i) ^ k := by
    intro G _ hG hnot
    obtain ⟨x, y, hxy, hdx, hdy⟩ := exists_internal_edge_of_not_star hn G hG hnot
    let B : BarePath G 1 :=
      { hr := le_refl 1
        p := ![x, y]
        hp_inj := fun a b h => by fin_cases a <;> fin_cases b <;> simp_all
        hp_adj := fun i => by fin_cases i; simpa using hxy
        hp_int := fun j hj0 hj1 => by omega }
    have hexA : ∃ wA, G.Adj B.x wA ∧ wA ≠ B.p ⟨1, by omega⟩ := by
      have hcard : 1 < (G.neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨wA, hwA_mem, hwA_ne⟩ := Finset.exists_mem_ne hcard y
      exact ⟨wA, (SimpleGraph.mem_neighborFinset G x wA).mp hwA_mem, hwA_ne⟩
    have hexB : ∃ wB, G.Adj B.y wB ∧ wB ≠ B.yp := by
      have hcard : 1 < (G.neighborFinset y).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨wB, hwB_mem, hwB_ne⟩ := Finset.exists_mem_ne hcard x
      exact ⟨wB, (SimpleGraph.mem_neighborFinset G y wB).mp hwB_mem, hwB_ne⟩
    -- Compute numLeaves B.gtsGraph = numLeaves G + 1 (identical to exists_gts_step_to_star!)
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    have hdy' : B.gtsGraph.degree y = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : B.gtsGraph.neighborFinset y = {x} := by
        ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, B.gtsGraph_adj_iff hG]
        change (G.Adj y z ∧ ¬((y = y ∧ z ≠ x) ∨ (z = y ∧ y ≠ x))) ∨
          (y = x ∧ z ≠ x ∧ G.Adj y z) ∨ (z = x ∧ y ≠ x ∧ G.Adj y y) ↔ z = x
        constructor
        · rintro (⟨hyz, hnot'⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩)
          · by_contra hzx; exact hnot' (Or.inl ⟨rfl, hzx⟩)
          · exact absurd h1 hxy_ne.symm
          · rfl
        · rintro rfl; exact Or.inl ⟨hxy.symm, by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h rfl; exact hxy_ne h⟩
      rw [hnb, Finset.card_singleton]
    have hdx' : 2 ≤ B.gtsGraph.degree x := by
      rcases hexA with ⟨wA, hxwA, hwA_ne⟩; rcases hexB with ⟨wB, hywB, hwB_ne⟩
      have hprops := B.nbr_y_outside_props hG hywB hwB_ne
      have hwA_ne_wB : wA ≠ wB := fun h => hprops.2.2.1 (h ▸ hxwA)
      have hsub : ({wA, wB} : Finset (Fin n)) ⊆ B.gtsGraph.neighborFinset x := by
        intro z hz; rw [SimpleGraph.mem_neighborFinset, B.gtsGraph_adj_iff hG]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · refine Or.inl ⟨hxwA, ?_⟩
          rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hxy_ne h1; exact hwA_ne h1
        · rw [Finset.mem_singleton.mp hz']; exact Or.inr (Or.inl ⟨rfl, hwB_ne, hywB⟩)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hwA_ne_wB] at this
    have hdz' : ∀ z : Fin n, z ≠ x → z ≠ y → B.gtsGraph.degree z = G.degree z := by
      intro z hzx hzy
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      by_cases hzy_adj : G.Adj y z
      · have hprops := B.nbr_y_outside_props hG hzy_adj hzx
        have hnb : B.gtsGraph.neighborFinset z = insert x ((G.neighborFinset z).erase y) := by
          ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
            SimpleGraph.mem_neighborFinset, B.gtsGraph_adj_iff hG]
          change (G.Adj z w ∧ ¬((z = y ∧ w ≠ x) ∨ (w = y ∧ z ≠ x))) ∨
            (z = x ∧ w ≠ x ∧ G.Adj y w) ∨ (w = x ∧ z ≠ x ∧ G.Adj y z) ↔ _
          constructor
          · rintro (⟨hzw, hnot'⟩ | ⟨h1, _⟩ | ⟨rfl, _, _⟩)
            · right; exact ⟨fun h => hnot' (Or.inr ⟨h, hzx⟩), hzw⟩
            · exact absurd h1 hzx
            · left; rfl
          · rintro (rfl | ⟨hwy, hzw⟩)
            · exact Or.inr (Or.inr ⟨rfl, hzx, hzy_adj⟩)
            · exact Or.inl ⟨hzw, by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hzy h1; exact hwy h1⟩
        have hx_not : x ∉ (G.neighborFinset z).erase y := fun hm =>
          hprops.2.2.1 ((SimpleGraph.mem_neighborFinset G z x).mp (Finset.mem_erase.mp hm).2).symm
        have hy_mem : y ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z y).mpr hzy_adj.symm
        rw [hnb, Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hy_mem]
        have := Finset.card_pos.mpr ⟨y, hy_mem⟩; omega
      · have hnb : B.gtsGraph.neighborFinset z = G.neighborFinset z := by
          ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, B.gtsGraph_adj_iff hG]
          change (G.Adj z w ∧ ¬((z = y ∧ w ≠ x) ∨ (w = y ∧ z ≠ x))) ∨
            (z = x ∧ w ≠ x ∧ G.Adj y w) ∨ (w = x ∧ z ≠ x ∧ G.Adj y z) ↔ _
          constructor
          · rintro (⟨hzw, _⟩ | ⟨h1, _⟩ | ⟨_, _, hyz⟩)
            · exact hzw
            · exact absurd h1 hzx
            · exact absurd hyz hzy_adj
          · intro hzw; exact Or.inl ⟨hzw, by rintro (⟨h1, _⟩ | ⟨rfl, _⟩); exact hzy h1; exact hzy_adj hzw.symm⟩
        rw [hnb]
    have hlv : numLeaves B.gtsGraph = numLeaves G + 1 := by
      unfold numLeaves
      have hset : (Finset.univ.filter fun v : Fin n => B.gtsGraph.degree v = 1) =
          insert y (Finset.univ.filter fun v : Fin n => G.degree v = 1) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hvy : v = y
        · subst hvy; simp [hdy']
        · by_cases hvx : v = x
          · subst hvx; constructor <;> intro h <;> omega
          · rw [hdz' v hvx hvy]; simp [hvy]
      have hy_not : y ∉ (Finset.univ.filter fun v : Fin n => G.degree v = 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hset, Finset.card_insert_of_notMem hy_not]
    exact ⟨B.gtsGraph, inferInstance, B.gtsGraph_isTree hG, hlv,
      spectral_moment_gts_lt hG B hexA hexB hk⟩
  -- Helper: 1-step reverse GTS decreasing S_k toward pathGraph n!
  have hstep_path : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsTree → ¬Nonempty (G ≃g pathGraph n) →
      ∃ (G_up : SimpleGraph (Fin n)) (_ : DecidableRel G_up.Adj),
        G_up.IsTree ∧ numLeaves G_up + 1 = numLeaves G ∧
        ∑ i : Fin n, (lapEig G_up i) ^ k < ∑ i : Fin n, (lapEig G i) ^ k := by
    classical
    intro G _ hG hnot
    obtain ⟨x, y, p, hdx3, hdy1, hp, hr1, hint_deg2⟩ := exists_bare_path_branch_to_leaf hn G hG hnot
    set r := p.length
    have hxy_ne : x ≠ y := fun h => by subst h; omega
    set x1 := p.getVert 1
    have hxx1 : G.Adj x x1 := by have := p.adj_getVert_succ (by omega : 0 < p.length); simpa [x1] using this
    have hcard_er1 : 2 ≤ ((G.neighborFinset x).erase x1).card := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x x1).mpr hxx1),
        SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hw_er1⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase x1).card)
    have hwx1 : w ≠ x1 := (Finset.mem_erase.mp hw_er1).1
    have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_erase.mp hw_er1).2
    have hcard_er2 : 1 ≤ (((G.neighborFinset x).erase x1).erase w).card := by
      rw [Finset.card_erase_of_mem hw_er1]; omega
    obtain ⟨w₀, hw₀_er2⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset x).erase x1).erase w).card)
    have hw₀_ne_w : w₀ ≠ w := (Finset.mem_erase.mp hw₀_er2).1
    have hw₀_ne_x1 : w₀ ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₀_er2).2).1
    have hxw₀ : G.Adj x w₀ := (SimpleGraph.mem_neighborFinset G x w₀).mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp hw₀_er2).2).2
    have hw_not_p : ∀ j : ℕ, j ≤ r → w ≠ p.getVert j := by
      intro j hj hEq
      by_cases hj0 : j = 0
      · subst hj0; rw [SimpleGraph.Walk.getVert_zero] at hEq; exact G.ne_of_adj hxw hEq.symm
      · by_cases hj1 : j = 1
        · subst hj1; exact hwx1 hEq
        · have hxw_j : G.Adj x (p.getVert j) := hEq ▸ hxw
          let t := p.takeUntil (p.getVert j) (SimpleGraph.Walk.getVert_mem_support p j)
          have hnot_e : s(p.getVert j, x) ∉ t.edges := by
            intro hm
            have hmp := SimpleGraph.Walk.edges_takeUntil_subset_edges p _ hm
            cases hp_c : p with
            | nil => exact hxy_ne rfl
            | @cons _ b _ hxb q' =>
              have hb : b = x1 := by dsimp [x1]; rw [hp_c]; simp
              rw [hp_c, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmp
              rcases hmp with h1 | h2
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨h1a, _⟩ | ⟨h2a, _⟩
                · rw [← hp_c] at h1a; exact G.ne_of_adj hxw_j h1a.symm
                · rw [← hp_c, hb] at h2a; exact hwx1 (hEq.trans h2a)
              · have hx_q' : x ∈ q'.support :=
                  SimpleGraph.Walk.fst_mem_support_of_mem_edges q' (by rwa [Sym2.eq_swap] at h2)
                have hp_p := hp; rw [hp_c, SimpleGraph.Walk.cons_isPath_iff] at hp_p
                exact hp_p.2 hx_q'
          have hcyc : (SimpleGraph.Walk.cons hxw_j.symm t).IsCycle := by
            rw [SimpleGraph.Walk.cons_isCycle_iff]; exact ⟨hp.takeUntil _, hnot_e⟩
          exact hG.isAcyclic _ hcyc
    have hy_get : p.getVert r = y := SimpleGraph.Walk.getVert_length p
    have hwy : w ≠ y := by rw [← hy_get]; exact hw_not_p r (le_refl r)
    have hnot_yw : ¬G.Adj y w := by
      intro hyw
      have hyyp : G.Adj y (p.getVert (r - 1)) := by
        have h := p.adj_getVert_succ (by omega : r - 1 < p.length)
        rw [show r - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h; exact h.symm
      have hnb : (G.neighborFinset y).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdy1]
      exact hw_not_p (r - 1) (by omega) (Finset.card_le_one.mp (le_of_eq hnb)
        w ((SimpleGraph.mem_neighborFinset G y w).mpr hyw)
        (p.getVert (r - 1)) ((SimpleGraph.mem_neighborFinset G y _).mpr hyyp))
    let G_up : SimpleGraph (Fin n) :=
      { Adj := fun a b =>
          (a = y ∧ b = w) ∨ (a = w ∧ b = y) ∨
          (G.Adj a b ∧ ¬((a = x ∧ b = w) ∨ (a = w ∧ b = x)))
        symm := ⟨fun _ _ h => by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨h1.symm, fun h => h2 (h.elim (fun ⟨u, v⟩ => Or.inr ⟨v, u⟩)
              (fun ⟨u, v⟩ => Or.inl ⟨v, u⟩))⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨haa, _⟩
          · exact hwy h2.symm
          · exact hwy h2
          · exact G.loopless.irrefl a haa⟩ }
    let _ : DecidableRel G_up.Adj := fun a b => by dsimp [G_up]; infer_instance
    have hp_adj_up : ∀ i : Fin r, G_up.Adj (p.getVert i.1) (p.getVert (i.1 + 1)) := fun i =>
      Or.inr (Or.inr ⟨p.adj_getVert_succ i.isLt, by
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hw_not_p (i.1 + 1) (by have := i.isLt; omega) h2.symm
        · exact hw_not_p i.1 (by have := i.isLt; omega) h1.symm⟩)
    have hreach_xy_up : G_up.Reachable x y := by
      have hwalk : ∀ j : ℕ, j ≤ r → G_up.Reachable x (p.getVert j) := by
        intro j hj; induction j with
        | zero => simp
        | succ j ih => exact (ih (by omega)).trans (hp_adj_up ⟨j, by omega⟩).reachable
      rw [← hy_get]; exact hwalk r (le_refl r)
    have hconn_up : G_up.Connected := by
      have : Nonempty (Fin n) := ⟨x⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      obtain ⟨q⟩ := hG.connected u v
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        by_cases h1 : a = x ∧ b = w
        · rcases h1 with ⟨ha, hb⟩; rw [ha, hb]
          have hyw_up : G_up.Adj y w := Or.inl ⟨rfl, rfl⟩
          exact hreach_xy_up.trans hyw_up.reachable
        · by_cases h2 : a = w ∧ b = x
          · rcases h2 with ⟨ha, hb⟩; rw [ha, hb]
            have hwy_up : G_up.Adj w y := Or.inr (Or.inl ⟨rfl, rfl⟩)
            exact hwy_up.reachable.trans hreach_xy_up.symm
          · have hab_up : G_up.Adj a b := Or.inr (Or.inr ⟨hab, fun h => h.elim h1 h2⟩)
            exact hab_up.reachable
    have hedge_up : G_up.edgeFinset = insert s(y, w) (G.edgeFinset.erase s(x, w)) := by
      ext e; induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          Finset.mem_erase, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.eq_iff,
          ne_eq, Sym2.eq_iff]
        change ((a = y ∧ b = w) ∨ (a = w ∧ b = y) ∨
          (G.Adj a b ∧ ¬((a = x ∧ b = w) ∨ (a = w ∧ b = x)))) ↔ _
        constructor
        · rintro (h | h | ⟨h1, h2⟩); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr ⟨h2, h1⟩
        · rintro ((h | h) | ⟨h2, h1⟩); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hG_up : G_up.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hconn_up, ?_⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
      change G_up.edgeFinset.card + 1 = Fintype.card (Fin n)
      have hnot_mem : s(y, w) ∉ G.edgeFinset.erase s(x, w) := fun hm =>
        hnot_yw (SimpleGraph.mem_edgeFinset.mp (Finset.mem_erase.mp hm).2)
      have hmem_xw : s(x, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxw
      rw [hedge_up, Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_of_mem hmem_xw]
      have := Finset.card_pos.mpr ⟨s(x, w), hmem_xw⟩
      have := hG.card_edgeFinset; omega
    let B : BarePath G_up r :=
      { hr := hr1
        p := fun j => p.getVert j.1
        hp_inj := fun a b h => Fin.ext (hp.getVert_injOn
          (Set.mem_Iic.mpr (by have := a.isLt; omega))
          (Set.mem_Iic.mpr (by have := b.isLt; omega)) h)
        hp_adj := hp_adj_up
        hp_int := fun j hj0 hjr z hz => by
          have hj_ne_x : p.getVert j.1 ≠ x := fun h => by
            have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
              (by simpa using h : p.getVert j.1 = p.getVert 0); omega
          have hj_ne_y : p.getVert j.1 ≠ y := fun h => by
            have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
              (h.trans hy_get.symm); omega
          have hj_ne_w : p.getVert j.1 ≠ w := (hw_not_p j.1 (by omega)).symm
          have hzG : G.Adj (p.getVert j.1) z := by
            rcases hz with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hj_ne_y
            · exact absurd h1 hj_ne_w
            · exact h1
          have hadj1 : G.Adj (p.getVert j.1) (p.getVert (j.1 - 1)) := by
            have h := p.adj_getVert_succ (by omega : j.1 - 1 < p.length)
            rw [show j.1 - 1 + 1 = j.1 by omega] at h; exact h.symm
          have hadj2 : G.Adj (p.getVert j.1) (p.getVert (j.1 + 1)) := p.adj_getVert_succ (by omega)
          have hne12 : p.getVert (j.1 - 1) ≠ p.getVert (j.1 + 1) := fun hEq => by
            have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hEq; omega
          have hnb_eq : G.neighborFinset (p.getVert j.1) = {p.getVert (j.1 - 1), p.getVert (j.1 + 1)} := by
            apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro t ht; rw [SimpleGraph.mem_neighborFinset]
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hadj1
              · rw [Finset.mem_singleton.mp ht']; exact hadj2
            · rw [SimpleGraph.card_neighborFinset_eq_degree, hint_deg2 j.1 hj0 hjr, Finset.card_pair hne12]
          have hz_mem : z ∈ ({p.getVert (j.1 - 1), p.getVert (j.1 + 1)} : Finset (Fin n)) := by
            rw [← hnb_eq, SimpleGraph.mem_neighborFinset]; exact hzG
          simpa using hz_mem }
    have hBx : B.x = x := by simp [BarePath.x, B]
    have hBy : B.y = y := hy_get
    have hByp : B.yp = p.getVert (r - 1) := rfl
    have hy_uniq_G : ∀ z : Fin n, G.Adj y z → z = B.yp := fun z hyz => by
      have hyyp : G.Adj y B.yp := by
        have h := p.adj_getVert_succ (by omega : r - 1 < p.length)
        rw [show r - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h; exact h.symm
      have hnb : (G.neighborFinset y).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdy1]
      exact Finset.card_le_one.mp (le_of_eq hnb) z ((SimpleGraph.mem_neighborFinset G y z).mpr hyz)
        B.yp ((SimpleGraph.mem_neighborFinset G y B.yp).mpr hyyp)
    have hy_up_iff : ∀ z : Fin n, z ≠ B.yp → (G_up.Adj B.y z ↔ z = w) := fun z hzp => by
      rw [hBy]; constructor
      · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨hyz, _⟩)
        · rfl
        · exact absurd h1 hwy.symm
        · exact absurd (hy_uniq_G z hyz) hzp
      · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    have hgts_eq : B.gtsGraph = G := by
      ext a b; rw [B.gtsGraph_adj_iff hG_up]; constructor
      · rintro (⟨hab_up, hnot_y⟩ | ⟨hax, hbp, hyb⟩ | ⟨hbx, hap, hya⟩)
        · rcases hab_up with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨habG, _⟩
          · exact absurd (Or.inl ⟨ha.trans hBy.symm, hb.symm ▸ hw_not_p (r - 1) (by omega)⟩) hnot_y
          · exact absurd (Or.inr ⟨hb.trans hBy.symm, ha.symm ▸ hw_not_p (r - 1) (by omega)⟩) hnot_y
          · exact habG
        · rw [hax, hBx, (hy_up_iff b hbp).mp hyb]; exact hxw
        · rw [hbx, hBx, (hy_up_iff a hap).mp hya]; exact hxw.symm
      · intro habG
        by_cases h1 : a = x ∧ b = w
        · rcases h1 with ⟨ha, hb⟩; rw [ha, hb]
          exact Or.inr (Or.inl ⟨hBx.symm, hw_not_p (r - 1) (by omega),
            (hy_up_iff w (hw_not_p (r - 1) (by omega))).mpr rfl⟩)
        · by_cases h2 : a = w ∧ b = x
          · rcases h2 with ⟨ha, hb⟩; rw [ha, hb]
            exact Or.inr (Or.inr ⟨hBx.symm, hw_not_p (r - 1) (by omega),
              (hy_up_iff w (hw_not_p (r - 1) (by omega))).mpr rfl⟩)
          · refine Or.inl ⟨Or.inr (Or.inr ⟨habG, fun h => h.elim h1 h2⟩), ?_⟩
            rintro (⟨hay, hbp⟩ | ⟨hby, hap⟩)
            · rw [hay, hBy] at habG; exact hbp (hy_uniq_G b habG)
            · rw [hby, hBy] at habG; exact hap (hy_uniq_G a habG.symm)
    have hdy_up : G_up.degree y = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : G_up.neighborFinset y = {B.yp, w} := by
        ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        by_cases hzp : z = B.yp
        · subst hzp
          have hyyp : G.Adj y B.yp := by
            have h := p.adj_getVert_succ (by omega : r - 1 < p.length)
            rw [show r - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h; exact h.symm
          exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr (Or.inr ⟨hyyp, by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hxy_ne h1.symm; exact hwy h1.symm⟩)⟩
        · rw [← hBy, hy_up_iff z hzp]; simp [hzp]
      rw [hnb, hByp, Finset.card_pair (hw_not_p (r - 1) (by omega)).symm]
    have hdx_up : 2 ≤ G_up.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({x1, w₀} : Finset (Fin n)) ⊆ G_up.neighborFinset x := by
        intro z hz; rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Or.inr (Or.inr ⟨hxx1, by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hwx1 h2.symm; exact G.ne_of_adj hxw h1⟩)
        · rw [Finset.mem_singleton.mp hz']
          exact Or.inr (Or.inr ⟨hxw₀, by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hw₀_ne_w h2; exact G.ne_of_adj hxw h1⟩)
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hw₀_ne_x1.symm] at this
    have hdz_up : ∀ z : Fin n, z ≠ x → z ≠ y → G_up.degree z = G.degree z := by
      intro z hzx hzy
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      by_cases hzw : z = w
      · have hnb : G_up.neighborFinset z = insert y ((G.neighborFinset z).erase x) := by
          ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
            SimpleGraph.mem_neighborFinset]; dsimp [G_up]; rw [hzw]
          constructor
          · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨hwu, hnot'⟩)
            · exact absurd h1 hwy
            · exact Or.inl rfl
            · exact Or.inr ⟨fun h => hnot' (Or.inr ⟨rfl, h⟩), hwu⟩
          · rintro (rfl | ⟨hux, hwu⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨hwu, by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact G.ne_of_adj hxw h1.symm; exact hux h2⟩)
        have hy_not : y ∉ (G.neighborFinset z).erase x := fun hm =>
          hnot_yw (hzw ▸ ((SimpleGraph.mem_neighborFinset G z y).mp (Finset.mem_erase.mp hm).2).symm)
        have hx_mem : x ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z x).mpr (hzw ▸ hxw.symm)
        rw [hnb, Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hx_mem]
        have := Finset.card_pos.mpr ⟨x, hx_mem⟩; omega
      · have hnb : G_up.neighborFinset z = G.neighborFinset z := by
          ext u; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]; dsimp [G_up]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hzu, _⟩); exact absurd h1 hzy; exact absurd h1 hzw; exact hzu
          · intro hzu; exact Or.inr (Or.inr ⟨hzu, by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hzx h1; exact hzw h1⟩)
        rw [hnb]
    have hlv : numLeaves G_up + 1 = numLeaves G := by
      unfold numLeaves
      have hset : (Finset.univ.filter fun v : Fin n => G.degree v = 1) =
          insert y (Finset.univ.filter fun v : Fin n => G_up.degree v = 1) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hvy : v = y
        · subst hvy; simp [hdy1]
        · by_cases hvx : v = x
          · subst hvx; constructor <;> intro h <;> omega
          · rw [hdz_up v hvx hvy]; simp [hvy]
      have hy_not : y ∉ (Finset.univ.filter fun v : Fin n => G_up.degree v = 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hset, Finset.card_insert_of_notMem hy_not]
    have hexA_up : ∃ uA, G_up.Adj B.x uA ∧ uA ≠ B.p ⟨1, by omega⟩ :=
      ⟨w₀, by rw [hBx]; exact Or.inr (Or.inr ⟨hxw₀, by
        rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hw₀_ne_w h2; exact G.ne_of_adj hxw h1⟩), hw₀_ne_x1⟩
    have hexB_up : ∃ uB, G_up.Adj B.y uB ∧ uB ≠ B.yp :=
      ⟨w, (hy_up_iff w (hw_not_p (r - 1) (by omega))).mpr rfl, hw_not_p (r - 1) (by omega)⟩
    have hlt := spectral_moment_gts_lt hG_up B hexA_up hexB_up hk
    have heq : ∑ i : Fin n, (lapEig B.gtsGraph i) ^ k = ∑ i : Fin n, (lapEig G i) ^ k := by
      have e : B.gtsGraph ≃g G := { toEquiv := Equiv.refl _, map_rel_iff' := by rw [hgts_eq]; intro _ _; rfl }
      exact Finset.sum_congr rfl fun i _ => by rw [lapEig_eq_of_iso e i]
    exact ⟨G_up, inferInstance, hG_up, hlv, heq ▸ hlt⟩
  -- Run strong induction in both directions!
  constructor
  · have hstar : ∀ (d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsTree → n - numLeaves G = d →
        ∑ i : Fin n, (lapEig G i) ^ k ≤ ∑ i : Fin n, (lapEig (starGraph n) i) ^ k ∧
        (∑ i : Fin n, (lapEig G i) ^ k < ∑ i : Fin n, (lapEig (starGraph n) i) ^ k ↔
          ¬Nonempty (G ≃g starGraph n)) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro G _ hG hd
        by_cases hiso : Nonempty (G ≃g starGraph n)
        · rcases hiso with ⟨e⟩
          have heq : ∑ i : Fin n, (lapEig G i) ^ k = ∑ i : Fin n, (lapEig (starGraph n) i) ^ k :=
            Finset.sum_congr rfl fun i _ => by rw [lapEig_eq_of_iso e i]
          exact ⟨le_of_eq heq, ⟨fun h => absurd heq (ne_of_lt h), fun h => absurd ⟨e⟩ h⟩⟩
        · obtain ⟨G', _, hG', hlv', hlt'⟩ := hstep_star G hG hiso
          have hlv_le : numLeaves G' ≤ n := by
            unfold numLeaves
            calc (Finset.univ.filter fun v : Fin n => G'.degree v = 1).card
                ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
              _ = n := Finset.card_fin n
          obtain ⟨hle_S, _⟩ := ih (n - numLeaves G') (by omega) G' hG' rfl
          have hlt : ∑ i : Fin n, (lapEig G i) ^ k < ∑ i : Fin n, (lapEig (starGraph n) i) ^ k :=
            lt_of_lt_of_le hlt' hle_S
          exact ⟨le_of_lt hlt, ⟨fun _ => hiso, fun _ => hlt⟩⟩
    exact hstar (n - numLeaves T) T hT rfl
  · have hpath : ∀ (l : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsTree → numLeaves G = l →
        ∑ i : Fin n, (lapEig (pathGraph n) i) ^ k ≤ ∑ i : Fin n, (lapEig G i) ^ k ∧
        (∑ i : Fin n, (lapEig (pathGraph n) i) ^ k < ∑ i : Fin n, (lapEig G i) ^ k ↔
          ¬Nonempty (G ≃g pathGraph n)) := by
      intro l
      induction l using Nat.strong_induction_on with
      | ind l ih =>
        intro G _ hG hl
        by_cases hiso : Nonempty (G ≃g pathGraph n)
        · rcases hiso with ⟨e⟩
          have heq : ∑ i : Fin n, (lapEig (pathGraph n) i) ^ k = ∑ i : Fin n, (lapEig G i) ^ k :=
            Finset.sum_congr rfl fun i _ => by rw [lapEig_eq_of_iso e.symm i]
          exact ⟨le_of_eq heq, ⟨fun h => absurd heq (ne_of_lt h), fun h => absurd ⟨e⟩ h⟩⟩
        · obtain ⟨G_up, _, hG_up, hlv_up, hlt_up⟩ := hstep_path G hG hiso
          obtain ⟨hle_P, _⟩ := ih (numLeaves G_up) (by omega) G_up hG_up rfl
          have hlt : ∑ i : Fin n, (lapEig (pathGraph n) i) ^ k < ∑ i : Fin n, (lapEig G i) ^ k :=
            lt_of_le_of_lt hle_P hlt_up
          exact ⟨le_of_lt hlt, ⟨fun _ => hiso, fun _ => hlt⟩⟩
    exact hpath (numLeaves T) T hT rfl

/-- **Theorem 2 (Integer-Order Renyi Entropy Extremality on Trees)**:
For every `n >= 3`, every tree `T` on `Fin n`, and every integer `k >= 2`:
`graphRenyiEntropy (k : ℝ) (starGraph n) <= graphRenyiEntropy (k : ℝ) T <= graphRenyiEntropy (k : ℝ) (pathGraph n)`,
with strict inequalities iff non-isomorphic. -/
theorem theorem2_integer_renyi_trees {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (hk : 2 ≤ k) :
    (graphRenyiEntropy (k : ℝ) (starGraph n) ≤ graphRenyiEntropy (k : ℝ) T ∧
      (graphRenyiEntropy (k : ℝ) (starGraph n) < graphRenyiEntropy (k : ℝ) T ↔
        ¬Nonempty (T ≃g starGraph n))) ∧
    (graphRenyiEntropy (k : ℝ) T ≤ graphRenyiEntropy (k : ℝ) (pathGraph n) ∧
      (graphRenyiEntropy (k : ℝ) T < graphRenyiEntropy (k : ℝ) (pathGraph n) ↔
        ¬Nonempty (T ≃g pathGraph n))) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (k : ℝ) ≠ 1 := by linarith
  have hden_neg : (1 : ℝ) / (1 - (k : ℝ)) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  have hm_eq_S : (starGraph n).edgeFinset.card = T.edgeFinset.card := by
    have h1 := (starGraph_isTree (by omega : 0 < n)).card_edgeFinset
    have h2 := hT.card_edgeFinset; omega
  have hm_eq_P : T.edgeFinset.card = (pathGraph n).edgeFinset.card := by
    have h1 := hT.card_edgeFinset
    have h2 := (pathGraph_isTree (by omega : 0 < n)).card_edgeFinset; omega
  have h2m_pos : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsTree →
      (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := fun G _ hG => by
    have h1 := hG.card_edgeFinset; rw [Fintype.card_fin] at h1
    have h2 : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ G.edgeFinset.card)
    linarith
  have hsum_rpow_eq : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∑ i : Fin n, (lapEig G i) ^ (k : ℝ) = ∑ i : Fin n, (lapEig G i) ^ k := fun G _ =>
    Finset.sum_congr rfl fun i _ => Real.rpow_natCast _ k
  have hcmp : ∀ (G₁ G₂ : SimpleGraph (Fin n)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      G₁.IsTree → G₂.IsTree →
      (∑ i : Fin n, (lapEig G₂ i) ^ k < ∑ i : Fin n, (lapEig G₁ i) ^ k) →
      graphRenyiEntropy (k : ℝ) G₁ < graphRenyiEntropy (k : ℝ) G₂ := by
    intro G₁ G₂ _ _ hG₁ hG₂ hlt
    have hm12 : G₁.edgeFinset.card = G₂.edgeFinset.card := by
      have h1 := hG₁.card_edgeFinset; have h2 := hG₂.card_edgeFinset; omega
    have hpos1 := h2m_pos G₁ hG₁
    have hpos2 := h2m_pos G₂ hG₂
    have hS2_pos : 0 < ∑ i : Fin n, (lapEig G₂ i) ^ k := by
      have h0 : 0 < lapEig G₂ ⟨0, by omega⟩ :=
        lapEig_pos_of_connected G₂ hG₂.connected ⟨0, by omega⟩
      exact Finset.sum_pos' (fun i _ => pow_nonneg (lapEig_nonneg G₂ i) k)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, pow_pos h0 k⟩
    have hscale1 : graphRenyiEntropy (k : ℝ) G₁ =
        1 / (1 - (k : ℝ)) * log2 ((∑ i : Fin n, (lapEig G₁ i) ^ k) / (2 * (G₁.edgeFinset.card : ℝ)) ^ (k : ℝ)) := by
      unfold graphRenyiEntropy rhoEig
      rw [renyiEntropy_eq_scale hk0 hk1 hpos1 (lapEig G₁) (lapEig_nonneg G₁), hsum_rpow_eq]
    have hscale2 : graphRenyiEntropy (k : ℝ) G₂ =
        1 / (1 - (k : ℝ)) * log2 ((∑ i : Fin n, (lapEig G₂ i) ^ k) / (2 * (G₁.edgeFinset.card : ℝ)) ^ (k : ℝ)) := by
      unfold graphRenyiEntropy rhoEig
      rw [renyiEntropy_eq_scale hk0 hk1 hpos2 (lapEig G₂) (lapEig_nonneg G₂), hsum_rpow_eq, hm12]
    rw [hscale1, hscale2]
    have hden_pos : 0 < (2 * (G₁.edgeFinset.card : ℝ)) ^ (k : ℝ) := Real.rpow_pos_of_pos hpos1 _
    exact mul_lt_mul_of_neg_left
      (log2_lt_log2 (div_pos hS2_pos hden_pos) (div_lt_div_of_pos_right hlt hden_pos)) hden_neg
  obtain ⟨⟨_, hS_iff⟩, ⟨_, hP_iff⟩⟩ := theorem2_spectral_moments_trees hn T hT hk
  constructor
  · by_cases hiso : Nonempty (T ≃g starGraph n)
    · rcases hiso with ⟨e⟩
      have heq := graphRenyiEntropy_eq_of_iso (k : ℝ) e.symm
      exact ⟨le_of_eq heq, ⟨fun h => absurd heq (ne_of_lt h), fun h => absurd ⟨e⟩ h⟩⟩
    · have hlt := hcmp (starGraph n) T (starGraph_isTree (by omega)) hT (hS_iff.mpr hiso)
      exact ⟨le_of_lt hlt, ⟨fun _ => hiso, fun _ => hlt⟩⟩
  · by_cases hiso : Nonempty (T ≃g pathGraph n)
    · rcases hiso with ⟨e⟩
      have heq := graphRenyiEntropy_eq_of_iso (k : ℝ) e
      exact ⟨le_of_eq heq, ⟨fun h => absurd heq (ne_of_lt h), fun h => absurd ⟨e⟩ h⟩⟩
    · have hlt := hcmp T (pathGraph n) hT (pathGraph_isTree (by omega)) (hP_iff.mpr hiso)
      exact ⟨le_of_lt hlt, ⟨fun _ => hiso, fun _ => hlt⟩⟩

end DairykoEntropy
