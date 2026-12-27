module

public import Mathlib

@[expose] public section

/-!
# Basic Spectral and Entropy Definitions for Dairyko et al. (2017)

Defines the trace-normalized combinatorial Laplacian spectrum, von Neumann entropy `S(G)`,
Renyi alpha-entropy `H_alpha(G)`, min-entropy `H_inf(G)`, and the standard graph families
(star `K_{1, n-1}`, path `P_n`, complete graph `K_n`, and pineapple `Pin(k, r)`) matching
M. Dairyko, L. Hogben, J. C.-H. Lin, J. Lockhart, D. Roberson, S. Severini, and M. Young,
*Note on von Neumann and Renyi entropies of a graph*, Linear Algebra Appl. 521 (2017),
240-253 (`arXiv:1609.00420`).

Also establishes foundational spectral bounds from first principles:
- nonnegativity, trace `sum mu_i = 2m`, and strict positivity of the `n - 1` top eigenvalues
  of connected graphs;
- `Tr(L(G)^2) = sum d_v^2 + 2m`;
- Anderson-Morley upper bound `mu_1(G) <= n` and uniqueness of `K_{1, n-1}` at `alpha = inf`;
- exact Laplacian spectra of `starGraph n` and `pineappleGraph k r`.
-/

namespace DairykoEntropy

open scoped BigOperators Matrix
open Matrix SimpleGraph Finset

/-! ## Section 1: Entropy Definitions -/

/-- Base-2 logarithm. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma log2_pos_const : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log2_one : log2 1 = 0 := by simp [log2]

lemma log2_two : log2 2 = 1 := by
  simp [log2, div_self (ne_of_gt log2_pos_const)]

lemma log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  simp [log2, Real.log_mul hx hy, add_div]

lemma log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y := by
  simp [log2, Real.log_div hx hy, sub_div]

lemma log2_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    log2 (x ^ y) = y * log2 x := by
  simp [log2, Real.log_rpow hx, mul_div_assoc]

lemma log2_strictMonoOn : StrictMonoOn log2 (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold log2
  exact div_lt_div_of_pos_right (Real.log_lt_log ha hab) log2_pos_const

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt log2_pos_const)

lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y := by
  unfold log2
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log2_pos_const

/-- Binary entropy `h_b(q) = -q log_2 q - (1 - q) log_2 (1 - q)`. -/
noncomputable def binaryEntropy (q : ℝ) : ℝ :=
  -(q * log2 q + (1 - q) * log2 (1 - q))

/-- Von Neumann (Shannon) entropy `S(p) = - sum_i p_i log_2 p_i` (with `0 log_2 0 = 0`). -/
noncomputable def vonNeumannEntropy {k : ℕ} (p : Fin k → ℝ) : ℝ :=
  -∑ i : Fin k, p i * log2 (p i)

/-- Renyi alpha-entropy `H_alpha(p)` for `alpha > 0`, with `H_1(p) = S(p)`. -/
noncomputable def renyiEntropy {k : ℕ} (α : ℝ) (p : Fin k → ℝ) : ℝ :=
  if α = 1 then
    vonNeumannEntropy p
  else
    (1 / (1 - α)) * log2 (∑ i : Fin k, if p i = 0 then 0 else (p i) ^ α)

/-- Min-entropy `H_inf(p) = - log_2 (max_i p_i)`. -/
noncomputable def minEntropy {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) : ℝ :=
  -log2 (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p)

lemma renyiEntropy_one {k : ℕ} (p : Fin k → ℝ) :
    renyiEntropy 1 p = vonNeumannEntropy p := by
  simp [renyiEntropy]

lemma renyiEntropy_ne_one {k : ℕ} {α : ℝ} (hα : α ≠ 1) (p : Fin k → ℝ) :
    renyiEntropy α p =
      (1 / (1 - α)) * log2 (∑ i : Fin k, if p i = 0 then 0 else (p i) ^ α) := by
  simp [renyiEntropy, hα]

lemma renyiEntropy_pos_alpha {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (p : Fin k → ℝ) :
    renyiEntropy α p = (1 / (1 - α)) * log2 (∑ i : Fin k, (p i) ^ α) := by
  rw [renyiEntropy_ne_one hα1]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, Real.zero_rpow (ne_of_gt hα0)]
  · rfl

lemma vonNeumannEntropy_perm {k : ℕ} (p : Fin k → ℝ) (e : Equiv.Perm (Fin k)) :
    vonNeumannEntropy (p ∘ e) = vonNeumannEntropy p := by
  unfold vonNeumannEntropy
  congr 1
  exact Equiv.sum_comp e (fun i => p i * log2 (p i))

lemma renyiEntropy_perm {k : ℕ} (α : ℝ) (p : Fin k → ℝ) (e : Equiv.Perm (Fin k)) :
    renyiEntropy α (p ∘ e) = renyiEntropy α p := by
  by_cases hα : α = 1
  · subst hα; simp [renyiEntropy_one, vonNeumannEntropy_perm]
  · simp only [renyiEntropy_ne_one hα]
    congr 2
    exact Equiv.sum_comp e (fun i => if p i = 0 then 0 else (p i) ^ α)

lemma vonNeumannEntropy_eq_scale {k : ℕ} {S : ℝ} (hS : 0 < S) (a : Fin k → ℝ)
    (hsum : ∑ i : Fin k, a i = S) :
    vonNeumannEntropy (fun i => a i / S) =
      log2 S - (∑ i : Fin k, a i * Real.log (a i)) / (S * Real.log 2) := by
  unfold vonNeumannEntropy log2
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos_const
  have hterm : ∀ i : Fin k,
      (a i / S) * (Real.log (a i / S) / Real.log 2) =
        (a i * Real.log (a i) - a i * Real.log S) / (S * Real.log 2) := by
    intro i
    by_cases ha : a i = 0
    · simp [ha]
    · rw [Real.log_div ha hS0]
      field_simp [hS0, hlog2]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  field_simp [hS0, hlog2]
  ring

lemma renyiEntropy_eq_scale {k : ℕ} {α S : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hS : 0 < S)
    (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) :
    renyiEntropy α (fun i => a i / S) =
      (1 / (1 - α)) * log2 ((∑ i : Fin k, (a i) ^ α) / S ^ α) := by
  rw [renyiEntropy_pos_alpha hα0 hα1]
  congr 2
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Real.div_rpow (ha i) (le_of_lt hS) α

/-! ## Section 2: Combinatorial Laplacian Spectrum and Graph Entropies -/

/-- Antitone eigenvalues `mu_0 >= mu_1 >= ... >= mu_{n-1}` of the combinatorial Laplacian `L(G)`. -/
noncomputable def lapEig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Fin n → ℝ :=
  fun i => (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

/-- The top `n - 1` Laplacian eigenvalues of an `n`-vertex graph. -/
noncomputable def lapEigPos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin (n - 1) → ℝ :=
  fun i => lapEig G ⟨i.1, by omega⟩

/-- Density-matrix eigenvalues `p_i = mu_i / (2m)` of `rho(G) = L(G) / (2m)`. -/
noncomputable def rhoEig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Fin n → ℝ :=
  fun i => lapEig G i / (2 * (G.edgeFinset.card : ℝ))

/-- Positive density-matrix eigenvalues `p_0, ..., p_{n-2}`. -/
noncomputable def rhoEigPos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin (n - 1) → ℝ :=
  fun i => lapEigPos G i / (2 * (G.edgeFinset.card : ℝ))

/-- Von Neumann entropy `S(G)` of a graph `G`. -/
noncomputable def graphVNEntropy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  vonNeumannEntropy (rhoEig G)

/-- Renyi alpha-entropy `H_alpha(G)` of a graph `G` (with `H_1(G) = S(G)`). -/
noncomputable def graphRenyiEntropy {n : ℕ} (α : ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  renyiEntropy α (rhoEig G)

/-- Min-entropy `H_inf(G) = -log_2(mu_1(G) / (2m))`. -/
noncomputable def graphMinEntropy {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  minEntropy hn (rhoEig G)

/-- Equivalence relating `lapEig G` to `IsHermitian.eigenvalues`. -/
noncomputable def lapEigEquiv (n : ℕ) : Fin n ≃ Fin n :=
  (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

lemma lapEig_eq_eigenvalues_comp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    lapEig G i = (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues (lapEigEquiv n i) := by
  simp [lapEig, lapEigEquiv, Matrix.IsHermitian.eigenvalues]

lemma lapEig_antitone {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Antitone (lapEig G) := by
  intro i j hij
  exact (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀_antitone hij

lemma lapEig_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    0 ≤ lapEig G i := by
  rw [lapEig_eq_eigenvalues_comp]
  exact (G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg _

lemma rhoEig_antitone {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Antitone (rhoEig G) := by
  intro i j hij
  unfold rhoEig
  exact div_le_div_of_nonneg_right (lapEig_antitone G hij) (by positivity)

lemma rhoEig_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    0 ≤ rhoEig G i := by
  unfold rhoEig
  exact div_nonneg (lapEig_nonneg G i) (by positivity)

lemma graphMinEntropy_eq {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphMinEntropy hn G = -log2 (rhoEig G ⟨0, hn⟩) := by
  unfold graphMinEntropy minEntropy
  congr 2
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun (i : Fin n) _ => rhoEig_antitone G (Nat.zero_le i.1)
  · exact Finset.le_sup' (rhoEig G) (Finset.mem_univ ⟨0, hn⟩)

lemma sum_lapEig_eq_trace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ i : Fin n, lapEig G i = (G.lapMatrix ℝ).trace := by
  have h1 : ∑ i : Fin n, lapEig G i =
      ∑ i : Fin n, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues i := by
    simp_rw [lapEig_eq_eigenvalues_comp]
    exact Equiv.sum_comp (lapEigEquiv n) _
  rw [h1]
  have htr := (G.isHermitian_lapMatrix (R := ℝ)).trace_eq_sum_eigenvalues
  simpa using htr.symm

lemma trace_lapMatrix_eq_two_mul_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
  rw [Matrix.trace]
  have hdiag : ∀ v : Fin n, (G.lapMatrix ℝ) v v = (G.degree v : ℝ) := by
    intro v
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  simp_rw [Matrix.diag_apply, hdiag]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma sum_lapEig_eq_two_mul_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ i : Fin n, lapEig G i = 2 * (G.edgeFinset.card : ℝ) := by
  rw [sum_lapEig_eq_trace, trace_lapMatrix_eq_two_mul_edges]

lemma charpoly_lapMatrix_eq_prod {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lapEig G i)) := by
  rw [(G.isHermitian_lapMatrix (R := ℝ)).charpoly_eq]
  simp_rw [lapEig_eq_eigenvalues_comp]
  exact (Equiv.prod_comp (lapEigEquiv n) _).symm

lemma lapEig_last_eq_zero {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    lapEig G ⟨n - 1, by omega⟩ = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdet : (G.lapMatrix ℝ).det = 0 := G.det_lapMatrix_eq_zero ℝ
  rw [(G.isHermitian_lapMatrix (R := ℝ)).det_eq_prod_eigenvalues] at hdet
  rw [Finset.prod_eq_zero_iff] at hdet
  rcases hdet with ⟨i, _, hi⟩
  have h0 : lapEig G ((lapEigEquiv n).symm i) = 0 := by
    rw [lapEig_eq_eigenvalues_comp, Equiv.apply_symm_apply]
    exact hi
  have hidx : ((lapEigEquiv n).symm i : Fin n) ≤ ⟨n - 1, by omega⟩ := by
    change ((lapEigEquiv n).symm i).1 ≤ n - 1
    have := ((lapEigEquiv n).symm i).isLt
    omega
  have hle : lapEig G ⟨n - 1, by omega⟩ ≤ lapEig G ((lapEigEquiv n).symm i) :=
    lapEig_antitone G hidx
  linarith [lapEig_nonneg G ⟨n - 1, by omega⟩]

lemma sum_lapEigPos_eq_two_mul_edges {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∑ i : Fin (n - 1), lapEigPos G i = 2 * (G.edgeFinset.card : ℝ) := by
  rw [← sum_lapEig_eq_two_mul_edges]
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have h0 : lapEig G (Fin.last m) = 0 := lapEig_last_eq_zero hn G
    rw [h0, add_zero]
    rfl

lemma graphVNEntropy_eq_pos {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphVNEntropy G = vonNeumannEntropy (rhoEigPos G) := by
  unfold graphVNEntropy vonNeumannEntropy
  congr 1
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have h0 : lapEig G (Fin.last m) = 0 := lapEig_last_eq_zero hn G
    have hlast : rhoEig G (Fin.last m) = 0 := by simp [rhoEig, h0]
    rw [hlast, zero_mul, add_zero]
    rfl

lemma graphRenyiEntropy_eq_pos {n : ℕ} (hn : 0 < n) (α : ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    graphRenyiEntropy α G = renyiEntropy α (rhoEigPos G) := by
  by_cases hα : α = 1
  · subst hα
    change renyiEntropy 1 (rhoEig G) = renyiEntropy 1 (rhoEigPos G)
    rw [renyiEntropy_one, renyiEntropy_one]
    exact graphVNEntropy_eq_pos hn G
  · unfold graphRenyiEntropy
    rw [renyiEntropy_ne_one hα, renyiEntropy_ne_one hα]
    congr 2
    cases n with
    | zero => omega
    | succ m =>
      rw [Fin.sum_univ_castSucc]
      have h0 : lapEig G (Fin.last m) = 0 := lapEig_last_eq_zero hn G
      have hlast : rhoEig G (Fin.last m) = 0 := by simp [rhoEig, h0]
      rw [hlast]
      simp only [↓reduceIte, add_zero]
      rfl

lemma lapEig_pos_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (i : Fin (n - 1)) :
    0 < lapEigPos G i := by
  have hi_lt : i.1 < n - 1 := i.isLt
  have hn : 0 < n := by omega
  have hrank_ker : Module.finrank ℝ (Matrix.toLin' (G.lapMatrix ℝ)).ker = 1 := by
    rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
    have hsub : Subsingleton G.ConnectedComponent := hconn.preconnected.subsingleton_connectedComponent
    have hne : Nonempty G.ConnectedComponent := Nonempty.map G.connectedComponentMk hconn.nonempty
    exact Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary _, fun c => Subsingleton.elim c _⟩
  have hrank_L : (G.lapMatrix ℝ).rank = n - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (G.lapMatrix ℝ))
    rw [Module.finrank_fin_fun, hrank_ker] at h1
    rw [← Matrix.finrank_range_mulVecLin]
    change Module.finrank ℝ (LinearMap.range (Matrix.toLin' (G.lapMatrix ℝ))) = n - 1
    omega
  have hcard_nz : Fintype.card {j : Fin n // lapEig G j ≠ 0} = n - 1 := by
    have h2 := (G.isHermitian_lapMatrix (R := ℝ)).rank_eq_card_non_zero_eigs
    rw [hrank_L] at h2
    rw [h2]
    refine Fintype.card_congr ?_
    refine Equiv.subtypeEquiv (lapEigEquiv n) fun j => ?_
    rw [lapEig_eq_eigenvalues_comp]
  have hzero_le : ∀ j : Fin n, lapEig G j = 0 → j = ⟨n - 1, by omega⟩ := by
    by_contra h
    push Not at h
    rcases h with ⟨j, hj0, hjne⟩
    let f : {k : Fin n // lapEig G k ≠ 0} → {k : Fin n // k ≠ j ∧ k ≠ ⟨n - 1, by omega⟩} :=
      fun x => ⟨x.1, fun hkj => x.2 (hkj ▸ hj0), fun hkn => x.2 (hkn ▸ lapEig_last_eq_zero hn G)⟩
    have hinj : Function.Injective f := fun a b hab => Subtype.ext (by
      simpa [f] using congrArg Subtype.val hab)
    have hle := Fintype.card_le_of_injective f hinj
    have hcard_rhs : Fintype.card {k : Fin n // k ≠ j ∧ k ≠ ⟨n - 1, by omega⟩} = n - 2 := by
      rw [Fintype.card_subtype]
      have hset : Finset.univ.filter (fun k : Fin n => k ≠ j ∧ k ≠ ⟨n - 1, by omega⟩) =
          (Finset.univ.erase j).erase ⟨n - 1, by omega⟩ := by
        ext k; simp [and_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    omega
  have hne : lapEig G ⟨i.1, by omega⟩ ≠ 0 := by
    intro h0
    have heq := hzero_le ⟨i.1, by omega⟩ h0
    have : i.1 = n - 1 := congrArg Fin.val heq
    omega
  exact lt_of_le_of_ne (lapEig_nonneg G _) hne.symm

lemma card_edgeFinset_ge_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    n - 1 ≤ G.edgeFinset.card := by
  have h := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hedge : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]
    simp [SimpleGraph.edgeFinset]
  omega

lemma card_edgeFinset_pos_of_connected {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) :
    0 < G.edgeFinset.card := by
  have h := card_edgeFinset_ge_of_connected G hconn
  omega

lemma sum_rhoEigPos_eq_one {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    ∑ i : Fin (n - 1), rhoEigPos G i = 1 := by
  unfold rhoEigPos
  rw [← Finset.sum_div, sum_lapEigPos_eq_two_mul_edges (by omega)]
  have hm : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected hn G hconn)
  exact div_self (by positivity)

lemma lapMatrix_sq_trace_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((G.lapMatrix ℝ) * (G.lapMatrix ℝ)).trace =
      (∑ v : Fin n, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) := by
  have hsym : (G.lapMatrix ℝ).IsSymm := G.isSymm_lapMatrix (R := ℝ)
  have htr : ((G.lapMatrix ℝ) * (G.lapMatrix ℝ)).trace =
      ∑ u : Fin n, ∑ v : Fin n, ((G.lapMatrix ℝ) u v) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← Matrix.IsSymm.apply hsym u v]
  rw [htr]
  have hrow : ∀ u : Fin n,
      ∑ v : Fin n, ((G.lapMatrix ℝ) u v) ^ 2 = (G.degree u : ℝ) ^ 2 + (G.degree u : ℝ) := by
    intro u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hdiag : (G.lapMatrix ℝ) u u = (G.degree u : ℝ) := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    rw [hdiag]
    congr 1
    have hoff : ∀ v ∈ Finset.univ.erase u,
        ((G.lapMatrix ℝ) u v) ^ 2 = if G.Adj u v then (1 : ℝ) else 0 := by
      intro v hv
      have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne]
    rw [Finset.sum_congr rfl hoff]
    have hfilt : ∑ v ∈ Finset.univ.erase u, (if G.Adj u v then (1 : ℝ) else 0) =
        ∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp
    rw [hfilt, Finset.sum_boole]
    have hnb : Finset.univ.filter (fun v => G.Adj u v) = G.neighborFinset u := by
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [hnb, G.card_neighborFinset_eq_degree]
  simp_rw [hrow, Finset.sum_add_distrib]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma sum_lapEig_sq_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ i : Fin n, (lapEig G i) ^ 2 =
      (∑ v : Fin n, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) := by
  rw [← lapMatrix_sq_trace_eq]
  have hL := G.isHermitian_lapMatrix (R := ℝ)
  have hspec := hL.spectral_theorem
  set U : Matrix (Fin n) (Fin n) ℝ := (hL.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hL.eigenvalues
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hL_eq : G.lapMatrix ℝ = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hspec
  have hsq : (G.lapMatrix ℝ) * (G.lapMatrix ℝ) =
      U * Matrix.diagonal (fun i => (hL.eigenvalues i) ^ 2) * star U := by
    calc (G.lapMatrix ℝ) * (G.lapMatrix ℝ)
        = (U * D * star U) * (U * D * star U) := congrArg₂ (· * ·) hL_eq hL_eq
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hL.eigenvalues i) ^ 2) * star U := by
          simp only [D, Matrix.diagonal_mul_diagonal]
          congr 2; ext i; simp [sq]
  rw [hsq, Matrix.trace_mul_cycle, hUstarU, Matrix.one_mul, Matrix.trace_diagonal]
  simp_rw [lapEig_eq_eigenvalues_comp]
  exact Equiv.sum_comp (lapEigEquiv n) (fun i => (hL.eigenvalues i) ^ 2)

lemma sum_lapEigPos_sq_eq {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ i : Fin (n - 1), (lapEigPos G i) ^ 2 =
      (∑ v : Fin n, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) := by
  rw [← sum_lapEig_sq_eq]
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have h0 : lapEig G (Fin.last m) = 0 := lapEig_last_eq_zero hn G
    rw [h0, zero_pow two_ne_zero, add_zero]
    rfl

/-! ## Section 3: Anderson-Morley Bound and `alpha = inf` Extremality -/

/-- For any simple graph `G` on `n` vertices, `L(G) + L(G^c) = n I - J`, so every
Laplacian eigenvalue satisfies `mu_i(G) <= n`. -/
lemma lapMatrix_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] :
    G.lapMatrix ℝ + Gᶜ.lapMatrix ℝ =
      (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, SimpleGraph.irrefl, sub_zero]
    have hdeg : G.degree i + Gᶜ.degree i = n - 1 := by
      have h1 := G.degree_compl i
      have hle : G.degree i ≤ Fintype.card (Fin n) - 1 := by
        have := G.degree_lt_card_verts i
        omega
      rw [Fintype.card_fin] at h1 hle
      omega
    have h1 : (G.degree i : ℝ) + (Gᶜ.degree i : ℝ) = (n : ℝ) - 1 := by
      have hn1 : 1 ≤ n := by have := i.isLt; omega
      have hcast : ((G.degree i + Gᶜ.degree i : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hdeg
      push_cast [hn1] at hcast
      exact hcast
    exact h1
  · simp only [hij, ↓reduceIte, mul_zero, zero_sub]
    have hcompl : Gᶜ.Adj i j ↔ ¬G.Adj i j := by simp [SimpleGraph.compl_adj, hij]
    by_cases hadj : G.Adj i j
    · have hnot : ¬Gᶜ.Adj i j := by rwa [hcompl, not_not]
      simp [hadj, hnot]
    · have hyes : Gᶜ.Adj i j := hcompl.mpr hadj
      simp [hadj, hyes]

/-- Anderson-Morley spectral radius bound: every Laplacian eigenvalue is at most `n`. -/
theorem lapEig_le_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    lapEig G i ≤ n := by
  classical
  by_cases h0 : lapEig G i = 0
  · rw [h0]; positivity
  have hpos : 0 < lapEig G i := lt_of_le_of_ne (lapEig_nonneg G i) (Ne.symm h0)
  have hL := G.isHermitian_lapMatrix (R := ℝ)
  set j := lapEigEquiv n i
  set v : Fin n → ℝ := ⇑(hL.eigenvectorBasis j)
  have hv_eig : G.lapMatrix ℝ *ᵥ v = lapEig G i • v := by
    rw [lapEig_eq_eigenvalues_comp]
    exact hL.mulVec_eigenvectorBasis j
  have hv_norm : dotProduct v v = 1 := by
    have horth := hL.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq] at horth
    have hsq : ∑ k : Fin n, ‖v k‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) horth
      simpa [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)] using this
    simpa [dotProduct, sq] using hsq
  have hv_sum : ∑ k : Fin n, v k = 0 := by
    have h1 : dotProduct (fun _ => (1 : ℝ)) (G.lapMatrix ℝ *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        G.isSymm_lapMatrix (R := ℝ)]
      change (G.lapMatrix ℝ *ᵥ (1 : Fin n → ℝ)) ⬝ᵥ v = 0
      rw [G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
    rw [hv_eig, dotProduct_smul, smul_eq_mul] at h1
    have h2 : dotProduct (fun _ => (1 : ℝ)) v = 0 :=
      (mul_eq_zero.mp h1).resolve_left (ne_of_gt hpos)
    simpa [dotProduct] using h2
  have hcompl_psd : 0 ≤ dotProduct v (Gᶜ.lapMatrix ℝ *ᵥ v) :=
    (Gᶜ.posSemidef_lapMatrix (R := ℝ)).dotProduct_mulVec_nonneg v
  have hsum_qf :
      dotProduct v (G.lapMatrix ℝ *ᵥ v) + dotProduct v (Gᶜ.lapMatrix ℝ *ᵥ v) = (n : ℝ) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, lapMatrix_add_compl G, Matrix.sub_mulVec,
      dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hv_norm,
      smul_eq_mul, mul_one]
    have hJ : (Matrix.of (fun _ _ : Fin n => (1 : ℝ)) *ᵥ v) = 0 := by
      ext k; simp [Matrix.mulVec, dotProduct, hv_sum]
    rw [hJ, dotProduct_zero, sub_zero]
  have hL_qf : dotProduct v (G.lapMatrix ℝ *ᵥ v) = lapEig G i := by
    rw [hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  linarith

/-! ## Section 4: Standard Graph Families and Exact Spectra -/

/-- The star graph `K_{1, n-1}` on `Fin n` with center `0`. -/
def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)⟩

instance instDecidableRelStarGraph (n : ℕ) : DecidableRel (starGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)))

/-- The path graph `P_n` on `Fin n` with edges `i ~ i + 1`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (Nat.succ_ne_self _) (Nat.succ_ne_self _)⟩

instance instDecidableRelPathGraph (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))

/-- The pineapple graph `Pin(k, r) = K_1 vee (K_{k-1} cup E_r)` on `k + r` vertices:
a `k`-clique on `{0, ..., k - 1}` with `r` pendant leaves `{k, ..., k + r - 1}` attached to `0`. -/
def pineappleGraph (k r : ℕ) : SimpleGraph (Fin (k + r)) where
  Adj u v := u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ u.1 = 0 ∨ v.1 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm,
    h.2.elim (fun h12 => Or.inl ⟨h12.2, h12.1⟩) (fun h0 => Or.inr h0.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelPineappleGraph (k r : ℕ) : DecidableRel (pineappleGraph k r).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ u.1 = 0 ∨ v.1 = 0)))

lemma starGraph_connected {n : ℕ} (hn : 0 < n) : (starGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_cases hu : u.1 = 0
  · by_cases hv : v.1 = 0
    · have : u = v := Fin.ext (hu.trans hv.symm)
      subst this; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨hu, hv⟩)
  · by_cases hv : v.1 = 0
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨hv, hu⟩)
    · exact (SimpleGraph.Adj.reachable (show (starGraph n).Adj u ⟨0, hn⟩ from Or.inr ⟨rfl, hu⟩)).trans
        (SimpleGraph.Adj.reachable (show (starGraph n).Adj ⟨0, hn⟩ v from Or.inl ⟨rfl, hv⟩))

lemma starGraph_degree_zero {n : ℕ} (hn : 0 < n) :
    (starGraph n).degree ⟨0, hn⟩ = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (starGraph n).neighborFinset ⟨0, hn⟩ = Finset.univ.erase ⟨0, hn⟩ := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    rw [ne_eq, Fin.ext_iff]
    change (((0 : ℕ) = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ (0 : ℕ) ≠ 0)) ↔ v.1 ≠ 0
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h
      · exact absurd rfl h
    · intro h; exact Or.inl ⟨rfl, h⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

lemma starGraph_degree_ne_zero {n : ℕ} {v : Fin n} (hv : v.1 ≠ 0) :
    (starGraph n).degree v = 1 := by
  have hn : 0 < n := by omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (starGraph n).neighborFinset v = {⟨0, hn⟩} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
    change ((v.1 = 0 ∧ u.1 ≠ 0) ∨ (u.1 = 0 ∧ v.1 ≠ 0)) ↔ u.1 = 0
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact absurd h1 hv
      · exact h1
    · intro h; exact Or.inr ⟨h, hv⟩
  rw [hset, Finset.card_singleton]

lemma starGraph_card_edgeFinset {n : ℕ} (hn : 0 < n) :
    (starGraph n).edgeFinset.card = n - 1 := by
  have h := (starGraph n).sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
    starGraph_degree_zero hn] at h
  have hrest : ∑ v ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (starGraph n).degree v = n - 1 := by
    have heq : ∀ v ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (starGraph n).degree v = 1 := by
      intro v hv
      exact starGraph_degree_ne_zero (fun h0 => (Finset.mem_erase.mp hv).1 (Fin.ext h0))
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [hrest] at h
  omega

lemma starGraph_isTree {n : ℕ} (hn : 0 < n) : (starGraph n).IsTree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨starGraph_connected hn, ?_⟩
  have hedge : Nat.card (starGraph n).edgeSet = (starGraph n).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]; simp [SimpleGraph.edgeFinset]
  rw [hedge, starGraph_card_edgeFinset hn, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

lemma pathGraph_connected {n : ℕ} (hn : 0 < n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hreach : ∀ k : ℕ, (hk : k < n) → (pathGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
  exact (hreach u.1 u.2).symm.trans (hreach v.1 v.2)

lemma pathGraph_card_edgeFinset {n : ℕ} (hn : 0 < n) :
    (pathGraph n).edgeFinset.card = n - 1 := by
  have h := (pathGraph n).sum_degrees_eq_twice_card_edges
  by_cases hn1 : n = 1
  · subst hn1
    have hdeg0 : ∀ v : Fin 1, (pathGraph 1).degree v = 0 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hadj : (pathGraph 1).Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
      have hv : v.1 = 0 := by omega
      have hu' : u.1 = 0 := by omega
      rcases hadj with h1 | h1 <;> omega
    simp_rw [hdeg0, Finset.sum_const_zero] at h
    omega
  have hdeg : ∀ v : Fin n,
      (pathGraph n).degree v = (if v.1 = 0 then 0 else 1) + (if v.1 + 1 = n then 0 else 1) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hpred : (pathGraph n).neighborFinset v =
        (if h0 : v.1 = 0 then ∅ else {⟨v.1 - 1, by omega⟩}) ∪
        (if h1 : v.1 + 1 = n then ∅ else {⟨v.1 + 1, by omega⟩}) := by
      ext u
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
      change (v.1 + 1 = u.1 ∨ u.1 + 1 = v.1) ↔ _
      split_ifs with h0 h1
      · simp; omega
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega
    rw [hpred, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      split_ifs at hu1 hu2
      · simp at hu1
      · simp at hu1
      · simp at hu2
      · simp only [Finset.mem_singleton, Fin.ext_iff] at hu1 hu2
        omega
  simp_rw [hdeg, Finset.sum_add_distrib] at h
  have hs1 : ∑ v : Fin n, (if v.1 = 0 then 0 else 1) = n - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    simp only [↓reduceIte, zero_add]
    have heq : ∀ v ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (if v.1 = 0 then 0 else 1) = 1 := by
      intro v hv
      have hne : v.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (Fin.ext h0)
      simp [hne]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hs2 : ∑ v : Fin n, (if v.1 + 1 = n then 0 else 1) = n - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
    have hlast : (n - 1) + 1 = n := by omega
    simp only [hlast, ↓reduceIte, zero_add]
    have heq : ∀ v ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
        (if v.1 + 1 = n then 0 else 1) = 1 := by
      intro v hv
      have hne : v.1 + 1 ≠ n := fun h0 => (Finset.mem_erase.mp hv).1 (Fin.ext (by
        change v.1 = n - 1; omega))
      simp [hne]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [hs1, hs2] at h
  omega

lemma pathGraph_isTree {n : ℕ} (hn : 0 < n) : (pathGraph n).IsTree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected hn, ?_⟩
  have hedge : Nat.card (pathGraph n).edgeSet = (pathGraph n).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]; simp [SimpleGraph.edgeFinset]
  rw [hedge, pathGraph_card_edgeFinset hn, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- General helper: if an `n x n` Hermitian matrix `A` has `charpoly A = prod_i (X - C (e i))`
for an antitone vector `e : Fin n -> R`, then its antitone eigenvalues equal `e`. -/
lemma eigenvalues₀_eq_of_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (e : Fin n → ℝ) (he_anti : Antitone e)
    (hchar : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (e i))) :
    ∀ i : Fin n, hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) = e i := by
  have h1 := hA.charpoly_eq
  rw [h1] at hchar
  have hroots := congrArg Polynomial.roots hchar
  have hprod_roots : ∀ f : Fin n → ℝ,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))).roots =
        Finset.univ.val.map f := by
    intro f
    have hnz : ∏ i : Fin n, (Polynomial.X - Polynomial.C (f i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (f i)
    rw [Polynomial.roots_prod _ _ hnz]
    simp [Polynomial.roots_X_sub_C]
  have hroots' : Finset.univ.val.map hA.eigenvalues = Finset.univ.val.map e := by
    simpa [hprod_roots] using hroots
  have hL_map : ∀ f : Fin n → ℝ, ((List.ofFn f) : Multiset ℝ) = Finset.univ.val.map f := by
    intro f
    rw [List.ofFn_eq_map]
    change (List.map f (List.finRange n) : Multiset ℝ) = Multiset.map f (List.finRange n : Multiset (Fin n))
    exact (Multiset.map_coe f (List.finRange n)).symm
  have hperm_map : Finset.univ.val.map (fun i : Fin n => hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)) =
      Finset.univ.val.map hA.eigenvalues := by
    have hcomp : (fun i : Fin n => hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)) =
        hA.eigenvalues ∘ lapEigEquiv n := by
      ext i; simp [lapEigEquiv, Matrix.IsHermitian.eigenvalues]
    rw [hcomp, ← Multiset.map_map]
    congr 1
    have hbij : Finset.univ.image (lapEigEquiv n) = Finset.univ := by
      ext x; simp
    have hinj : Function.Injective (lapEigEquiv n) := (lapEigEquiv n).injective
    have hval := congrArg Finset.val hbij
    rwa [Finset.image_val_of_injOn (hinj.injOn)] at hval
  have hsort : List.ofFn (fun i : Fin n => hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)) =
      List.ofFn e := by
    have hperm : (List.ofFn (fun i : Fin n => hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm))).Perm
        (List.ofFn e) := by
      rw [← Multiset.coe_eq_coe, hL_map, hL_map, hperm_map, hroots']
    have hanti1 : (List.ofFn (fun i : Fin n => hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm))).Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.getElem_ofFn]
      exact hA.eigenvalues₀_antitone (le_of_lt hab)
    have hanti2 : (List.ofFn e).Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.getElem_ofFn]
      exact he_anti (le_of_lt hab)
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hanti1 hanti2 hperm
  intro i
  have := congrArg (fun l => l[i.1]?) hsort
  simpa using this

/-- Exact Laplacian eigenvalues of the star graph `K_{1, n-1}` (`n >= 2`): `{n, 1^(n-2), 0}`. -/
def starSpectrum (n : ℕ) : Fin n → ℝ :=
  fun i => if i.1 = 0 then (n : ℝ) else if i.1 + 1 = n then 0 else 1

lemma starSpectrum_antitone {n : ℕ} (hn : 2 ≤ n) : Antitone (starSpectrum n) := by
  intro i j hij
  unfold starSpectrum
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  have hij' : i.1 ≤ j.1 := hij
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  split_ifs <;> first | linarith | omega

/-- Exact Laplacian eigenvalues of the pineapple graph `Pin(k, r)` (`2 <= k`, `1 <= r`):
`{k + r, k^(k-2), 1^r, 0}`. -/
def pineappleSpectrum (k r : ℕ) : Fin (k + r) → ℝ :=
  fun i =>
    if i.1 = 0 then ((k + r : ℕ) : ℝ)
    else if i.1 + 1 < k then (k : ℝ)
    else if i.1 + 1 < k + r then 1
    else 0

lemma pineappleSpectrum_antitone {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    Antitone (pineappleSpectrum k r) := by
  intro i j hij
  unfold pineappleSpectrum
  have hi : i.1 < k + r := i.2
  have hj : j.1 < k + r := j.2
  have hij' : i.1 ≤ j.1 := hij
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkr : ((k + r : ℕ) : ℝ) = (k : ℝ) + (r : ℝ) := by push_cast; rfl
  split_ifs <;> first | linarith | omega

lemma pineappleGraph_connected {k r : ℕ} (hk : 1 ≤ k) :
    (pineappleGraph k r).Connected := by
  have hn : 0 < k + r := by omega
  have : Nonempty (Fin (k + r)) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have h0 : ∀ w : Fin (k + r), (pineappleGraph k r).Reachable ⟨0, hn⟩ w := by
    intro w
    by_cases hw : w.1 = 0
    · have : w = ⟨0, hn⟩ := Fin.ext hw
      subst this; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨fun heq => hw (congrArg Fin.val heq).symm, Or.inr (Or.inl rfl)⟩
  exact (h0 u).symm.trans (h0 v)

lemma card_filter_lt_k (k r : ℕ) :
    (Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).card = k := by
  have hset : Finset.univ.filter (fun u : Fin (k + r) => u.1 < k) =
      Finset.univ.image (fun j : Fin k => (⟨j.1, by omega⟩ : Fin (k + r))) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hu => ⟨⟨u.1, hu⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  rw [hset, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
    simpa using congrArg Fin.val h)), Finset.card_fin]

lemma card_filter_ge_k (k r : ℕ) :
    (Finset.univ.filter (fun u : Fin (k + r) => k ≤ u.1)).card = r := by
  have hset : Finset.univ.filter (fun u : Fin (k + r) => k ≤ u.1) =
      Finset.univ.image (fun j : Fin r => (⟨k + j.1, by omega⟩ : Fin (k + r))) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hu
      refine ⟨⟨u.1 - k, by omega⟩, Fin.ext ?_⟩
      change k + (u.1 - k) = u.1
      omega
    · rintro ⟨j, hj⟩
      have hv : k + j.1 = u.1 := congrArg Fin.val hj
      omega
  rw [hset, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]

lemma pineappleGraph_degree {k r : ℕ} (hk : 1 ≤ k) (v : Fin (k + r)) :
    (pineappleGraph k r).degree v =
      if v.1 = 0 then k + r - 1
      else if v.1 < k then k - 1
      else 1 := by
  have hn : 0 < k + r := by omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with h0 hlt
  · have hset : (pineappleGraph k r).neighborFinset v = Finset.univ.erase v := by
      ext u
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true]
      change (v ≠ u ∧ ((v.1 < k ∧ u.1 < k) ∨ v.1 = 0 ∨ u.1 = 0)) ↔ u ≠ v
      exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inr (Or.inl h0)⟩⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  · have hset : (pineappleGraph k r).neighborFinset v =
        (Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase v := by
      ext u
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      change (v ≠ u ∧ ((v.1 < k ∧ u.1 < k) ∨ v.1 = 0 ∨ u.1 = 0)) ↔ u ≠ v ∧ u.1 < k
      constructor
      · rintro ⟨hne, (⟨_, hu⟩ | hv0 | hu0)⟩
        · exact ⟨hne.symm, hu⟩
        · exact absurd hv0 h0
        · exact ⟨hne.symm, by omega⟩
      · rintro ⟨hne, hu⟩
        exact ⟨hne.symm, Or.inl ⟨hlt, hu⟩⟩
    rw [hset, Finset.card_erase_of_mem (by simp [hlt]), card_filter_lt_k]
  · have hset : (pineappleGraph k r).neighborFinset v = {⟨0, hn⟩} := by
      ext u
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
      change (v ≠ u ∧ ((v.1 < k ∧ u.1 < k) ∨ v.1 = 0 ∨ u.1 = 0)) ↔ u.1 = 0
      constructor
      · rintro ⟨_, (⟨hv, _⟩ | hv0 | hu0)⟩
        · exact absurd hv hlt
        · exact absurd hv0 h0
        · exact hu0
      · intro hu0
        exact ⟨fun heq => h0 (heq ▸ hu0), Or.inr (Or.inr hu0)⟩
    rw [hset, Finset.card_singleton]

lemma pineappleGraph_card_edgeFinset {k r : ℕ} (hk : 1 ≤ k) :
    2 * (pineappleGraph k r).edgeFinset.card = k * (k - 1) + 2 * r := by
  have h := (pineappleGraph k r).sum_degrees_eq_twice_card_edges
  rw [← h]
  simp_rw [pineappleGraph_degree hk]
  have hn : 0 < k + r := by omega
  have h0 : ∑ v : Fin (k + r),
      (if v.1 = 0 then k + r - 1 else if v.1 < k then k - 1 else 1) =
      (k + r - 1) + (k - 1) * (k - 1) + r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin (k + r)))]
    simp only [↓reduceIte]
    have hsplit : ∑ v ∈ Finset.univ.erase (⟨0, hn⟩ : Fin (k + r)),
        (if v.1 = 0 then k + r - 1 else if v.1 < k then k - 1 else 1) =
        (∑ v ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun v => v.1 < k), (k - 1)) +
        (∑ v ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun v => ¬v.1 < k), 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun v : Fin (k + r) => v.1 < k)]
      congr 1
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v.1 ≠ 0 := fun h' => (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1 (Fin.ext h')
        simp [hne, (Finset.mem_filter.mp hv).2]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v.1 ≠ 0 := fun h' => (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1 (Fin.ext h')
        simp [hne, (Finset.mem_filter.mp hv).2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    have hc1 : ((Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun v => v.1 < k)).card = k - 1 := by
      have hset : (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun v => v.1 < k) =
          (Finset.univ.filter (fun v : Fin (k + r) => v.1 < k)).erase ⟨0, hn⟩ := by
        ext v; simp [and_comm]
      rw [hset, Finset.card_erase_of_mem (by simp; omega), card_filter_lt_k]
    have hc2 : ((Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun v => ¬v.1 < k)).card = r := by
      have hset : (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun v => ¬v.1 < k) =
          Finset.univ.filter (fun v : Fin (k + r) => k ≤ v.1) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
        exact ⟨fun h => h.2, fun hge => ⟨fun h0 => by have : v.1 = 0 := congrArg Fin.val h0; omega, hge⟩⟩
      rw [hset, card_filter_ge_k]
    rw [hc1, hc2, add_assoc]
  rw [h0]
  cases k with
  | zero => omega
  | succ k' =>
    have hsub : k' + 1 + r - 1 = k' + r := by omega
    simp only [Nat.add_sub_cancel, hsub]
    ring

/-- Explicit eigenvector basis for `pineappleGraph k r`, yielding its exact characteristic
polynomial and Laplacian spectrum `{k + r, k^(k-2), 1^r, 0}`. -/
lemma charpoly_pineappleGraph {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ((pineappleGraph k r).lapMatrix ℝ).charpoly =
      ∏ i : Fin (k + r), (Polynomial.X - Polynomial.C (pineappleSpectrum k r i)) := by
  have hn : 0 < k + r := by omega
  let P : Matrix (Fin (k + r)) (Fin (k + r)) ℝ := Matrix.of fun row col =>
    if col.1 = 0 then (if row.1 = 0 then ((k + r - 1 : ℕ) : ℝ) else -1)
    else if col.1 + 1 < k then (if row.1 = col.1 then 1 else if row.1 = k - 1 then -1 else 0)
    else if col.1 + 1 = k then (if row.1 = 0 then 0 else if row.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ))
    else if col.1 + 1 < k + r then (if row.1 = col.1 then 1 else if row.1 = k + r - 1 then -1 else 0)
    else 1
  have hn1 : ((k + r - 1 : ℕ) : ℝ) = (k : ℝ) + (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hnb_0 : ∀ row : Fin (k + r), row.1 = 0 →
      (pineappleGraph k r).neighborFinset row = Finset.univ.erase row := by
    intro row h0; ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    change (row ≠ u ∧ ((row.1 < k ∧ u.1 < k) ∨ row.1 = 0 ∨ u.1 = 0)) ↔ u ≠ row
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inr (Or.inl h0)⟩⟩
  have hnb_clique : ∀ row : Fin (k + r), row.1 ≠ 0 → row.1 < k →
      (pineappleGraph k r).neighborFinset row =
        (Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row := by
    intro row h0 hlt; ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change (row ≠ u ∧ ((row.1 < k ∧ u.1 < k) ∨ row.1 = 0 ∨ u.1 = 0)) ↔ u ≠ row ∧ u.1 < k
    constructor
    · rintro ⟨hne, (⟨_, hu⟩ | hr0 | hu0)⟩
      · exact ⟨hne.symm, hu⟩
      · exact absurd hr0 h0
      · exact ⟨hne.symm, by omega⟩
    · rintro ⟨hne, hu⟩; exact ⟨hne.symm, Or.inl ⟨hlt, hu⟩⟩
  have hnb_leaf : ∀ row : Fin (k + r), ¬row.1 < k →
      (pineappleGraph k r).neighborFinset row = {⟨0, hn⟩} := by
    intro row hge; ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
    change (row ≠ u ∧ ((row.1 < k ∧ u.1 < k) ∨ row.1 = 0 ∨ u.1 = 0)) ↔ u.1 = 0
    constructor
    · rintro ⟨_, (⟨hr', _⟩ | hr0 | hu0)⟩
      · exact absurd hr' hge
      · omega
      · exact hu0
    · intro hu0; exact ⟨fun heq => by omega, Or.inr (Or.inr hu0)⟩
  -- Verify L * P = P * diagonal (pineappleSpectrum k r)
  have hLP : (pineappleGraph k r).lapMatrix ℝ * P =
      P * Matrix.diagonal (pineappleSpectrum k r) := by
    ext row col
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hmul : ∑ x : Fin (k + r), (pineappleGraph k r).lapMatrix ℝ row x * P x col =
        ((pineappleGraph k r).degree row : ℝ) * P row col -
        ∑ x ∈ (pineappleGraph k r).neighborFinset row, P x col := by
      have := SimpleGraph.lapMatrix_mulVec_apply (R := ℝ) (pineappleGraph k r) row (fun x => P x col)
      simpa [Matrix.mulVec, dotProduct] using this
    rw [hmul, pineappleGraph_degree (by omega)]
    by_cases hc0 : col.1 = 0
    · have hspec : pineappleSpectrum k r col = ((k + r : ℕ) : ℝ) := by
        simp [pineappleSpectrum, hc0]
      rw [hspec]
      have hP : ∀ x : Fin (k + r), P x col = if x.1 = 0 then ((k + r - 1 : ℕ) : ℝ) else -1 := by
        intro x; simp [P, hc0]
      simp_rw [hP]
      by_cases hr0 : row.1 = 0
      · rw [hnb_0 row hr0]
        simp only [hr0, ↓reduceIte]
        have hsum : ∑ x ∈ Finset.univ.erase row,
            (if x.1 = 0 then ((k + r - 1 : ℕ) : ℝ) else -1) = -((k + r - 1 : ℕ) : ℝ) := by
          have : ∀ x ∈ Finset.univ.erase row,
              (if x.1 = 0 then ((k + r - 1 : ℕ) : ℝ) else -1) = -1 := by
            intro x hx
            have hne : x.1 ≠ 0 := fun hx0 => (Finset.mem_erase.mp hx).1 (Fin.ext (hx0.trans hr0.symm))
            simp [hne]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          ring
        rw [hsum, hn1]
        push_cast; ring
      · by_cases hrk : row.1 < k
        · rw [hnb_clique row hr0 hrk]
          simp only [hr0, ↓reduceIte, hrk]
          have hmem0 : (⟨0, hn⟩ : Fin (k + r)) ∈
              (Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row := by
            simp [Fin.ext_iff, Ne.symm hr0]; omega
          rw [← Finset.add_sum_erase _ _ hmem0]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ ((Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row).erase ⟨0, hn⟩,
              (if x.1 = 0 then ((k + r - 1 : ℕ) : ℝ) else -1) = -((k - 2 : ℕ) : ℝ) := by
            have : ∀ x ∈ ((Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row).erase ⟨0, hn⟩,
                (if x.1 = 0 then ((k + r - 1 : ℕ) : ℝ) else -1) = -1 := by
              intro x hx
              have hne : x.1 ≠ 0 := fun hx0 => (Finset.mem_erase.mp hx).1 (Fin.ext hx0)
              simp [hne]
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
              Finset.card_erase_of_mem hmem0,
              Finset.card_erase_of_mem (by simp [hrk]), card_filter_lt_k]
            have : k - 1 - 1 = k - 2 := by omega
            rw [this]; ring
          rw [hrest, hn1, hk1, hk2]
          push_cast; ring
        · rw [hnb_leaf row hrk]
          simp only [hr0, hrk, ↓reduceIte, Finset.sum_singleton, Nat.cast_one]
          rw [hn1]; push_cast; ring
    · by_cases hck : col.1 + 1 < k
      · have hspec : pineappleSpectrum k r col = (k : ℝ) := by simp [pineappleSpectrum, hc0, hck]
        rw [hspec]
        have hP : ∀ x : Fin (k + r), P x col = if x.1 = col.1 then 1 else if x.1 = k - 1 then -1 else 0 := by
          intro x; simp [P, hc0, hck]
        simp_rw [hP]
        have hcol_ne : col.1 ≠ k - 1 := by omega
        by_cases hr0 : row.1 = 0
        · rw [hnb_0 row hr0]
          have hrc : row.1 ≠ col.1 := by omega
          have hrk1 : row.1 ≠ k - 1 := by omega
          simp only [hr0, ↓reduceIte]
          have hmem1 : col ∈ Finset.univ.erase row := by simp [Fin.ext_iff, Ne.symm hrc]
          have hmem2 : (⟨k - 1, by omega⟩ : Fin (k + r)) ∈ (Finset.univ.erase row).erase col := by
            simp [Fin.ext_iff, Ne.symm hcol_ne, Ne.symm hrk1]
          rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
          simp only [↓reduceIte, Ne.symm hcol_ne]
          have hzero : ∑ x ∈ ((Finset.univ.erase row).erase col).erase ⟨k - 1, by omega⟩,
              (if x.1 = col.1 then (1 : ℝ) else if x.1 = k - 1 then -1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have h1 : x.1 ≠ k - 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
            have h2 : x.1 ≠ col.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
            simp [h1, h2]
          rw [hzero]
          have h0c : (0 : ℕ) ≠ col.1 := by omega
          have h0k1 : (0 : ℕ) ≠ k - 1 := by omega
          simp [h0c, h0k1]
        · by_cases hrk : row.1 < k
          · rw [hnb_clique row hr0 hrk]
            simp only [hr0, hrk, ↓reduceIte]
            by_cases hrc : row.1 = col.1
            · have hrk1 : row.1 ≠ k - 1 := by omega
              simp only [hrc, ↓reduceIte, mul_one]
              have hmem : (⟨k - 1, by omega⟩ : Fin (k + r)) ∈
                  (Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row := by
                simp [Fin.ext_iff, Ne.symm hrk1]; omega
              rw [← Finset.add_sum_erase _ _ hmem]
              simp only [Ne.symm hcol_ne, ↓reduceIte]
              have hzero : ∑ x ∈ ((Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row).erase ⟨k - 1, by omega⟩,
                  (if x.1 = col.1 then (1 : ℝ) else if x.1 = k - 1 then -1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                have h1 : x.1 ≠ k - 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                have h2 : x.1 ≠ col.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext (h.trans hrc.symm))
                simp [h1, h2]
              rw [hzero, hk1]; ring
            · by_cases hrk1 : row.1 = k - 1
              · simp only [hrk1, ↓reduceIte]
                have hmem : col ∈ (Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row := by
                  simp [Fin.ext_iff, Ne.symm hrc]; omega
                rw [← Finset.add_sum_erase _ _ hmem]
                simp only [↓reduceIte]
                have hzero : ∑ x ∈ ((Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row).erase col,
                    (if x.1 = col.1 then (1 : ℝ) else if x.1 = k - 1 then -1 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun x hx => ?_
                  have h1 : x.1 ≠ col.1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                  have h2 : x.1 ≠ k - 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext (h.trans hrk1.symm))
                  simp [h1, h2]
                rw [hzero, hk1]
                simp only [Ne.symm hcol_ne, ↓reduceIte]
                ring
              · simp only [hrc, hrk1, ↓reduceIte, mul_zero, zero_sub, zero_mul, neg_eq_zero]
                have hmem1 : col ∈ (Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row := by
                  simp [Fin.ext_iff, Ne.symm hrc]; omega
                have hmem2 : (⟨k - 1, by omega⟩ : Fin (k + r)) ∈
                    ((Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row).erase col := by
                  simp [Fin.ext_iff, Ne.symm hcol_ne, Ne.symm hrk1]; omega
                rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
                simp only [↓reduceIte, Ne.symm hcol_ne]
                have hzero : ∑ x ∈ (((Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row).erase col).erase ⟨k - 1, by omega⟩,
                    (if x.1 = col.1 then (1 : ℝ) else if x.1 = k - 1 then -1 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun x hx => ?_
                  have h1 : x.1 ≠ k - 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                  have h2 : x.1 ≠ col.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
                  simp [h1, h2]
                rw [hzero]; ring
          · rw [hnb_leaf row hrk]
            have hrc : row.1 ≠ col.1 := by omega
            have hrk1 : row.1 ≠ k - 1 := by omega
            have h0c : (0 : ℕ) ≠ col.1 := by omega
            have h0k1 : (0 : ℕ) ≠ k - 1 := by omega
            simp [hr0, hrk, hrc, hrk1, h0c, h0k1]
      · by_cases hceq : col.1 + 1 = k
        · have hspec : pineappleSpectrum k r col = 1 := by
            simp [pineappleSpectrum, hc0, hck, show col.1 + 1 < k + r by omega]
          rw [hspec]
          have hP : ∀ x : Fin (k + r), P x col =
              if x.1 = 0 then 0 else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ) := by
            intro x; simp [P, hc0, hceq]
          simp_rw [hP]
          by_cases hr0 : row.1 = 0
          · rw [hnb_0 row hr0]
            simp only [hr0, ↓reduceIte, mul_zero, zero_sub, zero_mul, neg_eq_zero]
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun x : Fin (k + r) => x.1 < k)]
            have hs1 : ∑ x ∈ (Finset.univ.erase row).filter (fun x : Fin (k + r) => x.1 < k),
                (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) =
                ((k - 1 : ℕ) : ℝ) * (r : ℝ) := by
              have : ∀ x ∈ (Finset.univ.erase row).filter (fun x : Fin (k + r) => x.1 < k),
                  (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) = (r : ℝ) := by
                intro x hx
                have hne : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 (Fin.ext (h.trans hr0.symm))
                simp [hne, (Finset.mem_filter.mp hx).2]
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
              congr 1; norm_cast
              have hset : (Finset.univ.erase row).filter (fun x : Fin (k + r) => x.1 < k) =
                  (Finset.univ.filter (fun x : Fin (k + r) => x.1 < k)).erase row := by ext x; simp [and_comm]
              rw [hset, Finset.card_erase_of_mem (by simp [hr0]; omega), card_filter_lt_k]
            have hs2 : ∑ x ∈ (Finset.univ.erase row).filter (fun x : Fin (k + r) => ¬x.1 < k),
                (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) =
                (r : ℝ) * -((k - 1 : ℕ) : ℝ) := by
              have : ∀ x ∈ (Finset.univ.erase row).filter (fun x : Fin (k + r) => ¬x.1 < k),
                  (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) =
                    -((k - 1 : ℕ) : ℝ) := by
                intro x hx
                have hne : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 (Fin.ext (h.trans hr0.symm))
                simp [hne, (Finset.mem_filter.mp hx).2]
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
              congr 1; norm_cast
              have hset : (Finset.univ.erase row).filter (fun x : Fin (k + r) => ¬x.1 < k) =
                  Finset.univ.filter (fun x : Fin (k + r) => k ≤ x.1) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
                exact ⟨fun h => h.2, fun hge => ⟨fun h0 => by
                  have : u.1 = row.1 := congrArg Fin.val h0; omega, hge⟩⟩
              rw [hset, card_filter_ge_k]
            rw [hs1, hs2]; ring
          · by_cases hrk : row.1 < k
            · rw [hnb_clique row hr0 hrk]
              simp only [hr0, hrk, ↓reduceIte, mul_one]
              have hmem0 : (⟨0, hn⟩ : Fin (k + r)) ∈
                  (Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row := by
                simp [Fin.ext_iff, Ne.symm hr0]; omega
              rw [← Finset.add_sum_erase _ _ hmem0]
              simp only [↓reduceIte, zero_add]
              have hrest : ∑ x ∈ ((Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row).erase ⟨0, hn⟩,
                  (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) =
                  ((k - 2 : ℕ) : ℝ) * (r : ℝ) := by
                have : ∀ x ∈ ((Finset.univ.filter (fun u : Fin (k + r) => u.1 < k)).erase row).erase ⟨0, hn⟩,
                    (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) = (r : ℝ) := by
                  intro x hx
                  have hne : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                  have hlt : x.1 < k := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2
                  simp [hne, hlt]
                rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
                  Finset.card_erase_of_mem hmem0,
                  Finset.card_erase_of_mem (by simp [hrk]), card_filter_lt_k]
                have : k - 1 - 1 = k - 2 := by omega
                rw [this]
              rw [hrest, hk1, hk2]; ring
            · rw [hnb_leaf row hrk]
              simp [hr0, hrk]
        · by_cases hcn : col.1 + 1 < k + r
          · have hspec : pineappleSpectrum k r col = 1 := by
              simp [pineappleSpectrum, hc0, hck, hcn]
            rw [hspec]
            have hP : ∀ x : Fin (k + r), P x col = if x.1 = col.1 then 1 else if x.1 = k + r - 1 then -1 else 0 := by
              intro x; simp [P, hc0, hck, hceq, hcn]
            simp_rw [hP]
            have hcol_ge : k ≤ col.1 := by omega
            have hcol_ne : col.1 ≠ k + r - 1 := by omega
            by_cases hr0 : row.1 = 0
            · rw [hnb_0 row hr0]
              have hrc : row.1 ≠ col.1 := by omega
              have hrn1 : row.1 ≠ k + r - 1 := by omega
              simp only [hr0, ↓reduceIte]
              have hmem1 : col ∈ Finset.univ.erase row := by simp [Fin.ext_iff, Ne.symm hrc]
              have hmem2 : (⟨k + r - 1, by omega⟩ : Fin (k + r)) ∈ (Finset.univ.erase row).erase col := by
                simp [Fin.ext_iff, Ne.symm hcol_ne, Ne.symm hrn1]
              rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
              simp only [↓reduceIte, Ne.symm hcol_ne]
              have hzero : ∑ x ∈ ((Finset.univ.erase row).erase col).erase ⟨k + r - 1, by omega⟩,
                  (if x.1 = col.1 then (1 : ℝ) else if x.1 = k + r - 1 then -1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                have h1 : x.1 ≠ k + r - 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                have h2 : x.1 ≠ col.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
                simp [h1, h2]
              rw [hzero]
              have h0c : (0 : ℕ) ≠ col.1 := by omega
              have h0n1 : (0 : ℕ) ≠ k + r - 1 := by omega
              simp [h0c, h0n1]
            · by_cases hrk : row.1 < k
              · rw [hnb_clique row hr0 hrk]
                have hrc : row.1 ≠ col.1 := by omega
                have hrn1 : row.1 ≠ k + r - 1 := by omega
                simp only [hr0, hrk, hrc, hrn1, ↓reduceIte, mul_zero, zero_sub, zero_mul, neg_eq_zero]
                refine Finset.sum_eq_zero fun x hx => ?_
                have hlt : x.1 < k := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
                have h1 : x.1 ≠ col.1 := by omega
                have h2 : x.1 ≠ k + r - 1 := by omega
                simp [h1, h2]
              · rw [hnb_leaf row hrk]
                have h0c : (0 : ℕ) ≠ col.1 := by omega
                have h0n1 : (0 : ℕ) ≠ k + r - 1 := by omega
                simp [hr0, hrk, h0c, h0n1]
          · have hspec : pineappleSpectrum k r col = 0 := by
              simp [pineappleSpectrum, hc0, hck, hcn]
            rw [hspec]
            have hP : ∀ x : Fin (k + r), P x col = 1 := by
              intro x; simp [P, hc0, hck, hceq, hcn]
            simp_rw [hP]
            have hcard_nb : ((pineappleGraph k r).neighborFinset row).card =
                (if row.1 = 0 then k + r - 1 else if row.1 < k then k - 1 else 1) := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, pineappleGraph_degree (by omega)]
            simp [hcard_nb]
  -- Show P has trivial kernel, hence is invertible
  have hP_inj : ∀ c : Fin (k + r) → ℝ, P *ᵥ c = 0 → c = 0 := by
    intro c hc
    have hrow : ∀ i : Fin (k + r), (P *ᵥ c) i = 0 := fun i => congrFun hc i
    have hcol_sum : ∀ col : Fin (k + r),
        ∑ row : Fin (k + r), P row col = if col.1 + 1 = k + r then ((k + r : ℕ) : ℝ) else 0 := by
      intro col
      by_cases hc0 : col.1 = 0
      · have hne : col.1 + 1 ≠ k + r := by omega
        simp only [hne, ↓reduceIte]
        have hP : ∀ x : Fin (k + r), P x col = if x.1 = 0 then ((k + r - 1 : ℕ) : ℝ) else -1 :=
          fun x => by simp [P, hc0]
        simp_rw [hP]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin (k + r)))]
        simp only [↓reduceIte]
        have hrest : ∑ x ∈ Finset.univ.erase (⟨0, hn⟩ : Fin (k + r)),
            (if x.1 = 0 then ((k + r - 1 : ℕ) : ℝ) else -1) = -((k + r - 1 : ℕ) : ℝ) := by
          have : ∀ x ∈ Finset.univ.erase (⟨0, hn⟩ : Fin (k + r)),
              (if x.1 = 0 then ((k + r - 1 : ℕ) : ℝ) else -1) = -1 := by
            intro x hx; have : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h); simp [this]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; ring
        rw [hrest]; ring
      · by_cases hck : col.1 + 1 < k
        · have hne : col.1 + 1 ≠ k + r := by omega
          simp only [hne, ↓reduceIte]
          have hP : ∀ x : Fin (k + r), P x col = if x.1 = col.1 then 1 else if x.1 = k - 1 then -1 else 0 :=
            fun x => by simp [P, hc0, hck]
          simp_rw [hP]
          have hcn' : col.1 ≠ k - 1 := by omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, Ne.symm hcn'], Finset.mem_univ (⟨k - 1, by omega⟩ : Fin (k + r))⟩)]
          simp only [↓reduceIte, Ne.symm hcn']
          have hzero : ∑ x ∈ (Finset.univ.erase col).erase ⟨k - 1, by omega⟩,
              (if x.1 = col.1 then (1 : ℝ) else if x.1 = k - 1 then -1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have h1 : x.1 ≠ k - 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
            have h2 : x.1 ≠ col.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
            simp [h1, h2]
          rw [hzero]; ring
        · by_cases hceq : col.1 + 1 = k
          · have hne : col.1 + 1 ≠ k + r := by omega
            simp only [hne, ↓reduceIte]
            have hP : ∀ x : Fin (k + r), P x col =
                if x.1 = 0 then 0 else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ) :=
              fun x => by simp [P, hc0, hceq]
            simp_rw [hP]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin (k + r)))]
            simp only [↓reduceIte, zero_add]
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun x : Fin (k + r) => x.1 < k)]
            have hs1 : ∑ x ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun x : Fin (k + r) => x.1 < k),
                (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) =
                ((k - 1 : ℕ) : ℝ) * (r : ℝ) := by
              have : ∀ x ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun x : Fin (k + r) => x.1 < k),
                  (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) = (r : ℝ) := by
                intro x hx
                have hne' : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 (Fin.ext h)
                simp [hne', (Finset.mem_filter.mp hx).2]
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
              congr 1; norm_cast
              have hset : (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun x : Fin (k + r) => x.1 < k) =
                  (Finset.univ.filter (fun x : Fin (k + r) => x.1 < k)).erase ⟨0, hn⟩ := by ext x; simp [and_comm]
              rw [hset, Finset.card_erase_of_mem (by simp; omega), card_filter_lt_k]
            have hs2 : ∑ x ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun x : Fin (k + r) => ¬x.1 < k),
                (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) =
                (r : ℝ) * -((k - 1 : ℕ) : ℝ) := by
              have : ∀ x ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun x : Fin (k + r) => ¬x.1 < k),
                  (if x.1 = 0 then (0 : ℝ) else if x.1 < k then (r : ℝ) else -((k - 1 : ℕ) : ℝ)) =
                    -((k - 1 : ℕ) : ℝ) := by
                intro x hx
                have hne' : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 (Fin.ext h)
                simp [hne', (Finset.mem_filter.mp hx).2]
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
              congr 1; norm_cast
              have hset : (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).filter (fun x : Fin (k + r) => ¬x.1 < k) =
                  Finset.univ.filter (fun x : Fin (k + r) => k ≤ x.1) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
                exact ⟨fun h => h.2, fun hge => ⟨fun h0 => by
                  have : u.1 = 0 := congrArg Fin.val h0; omega, hge⟩⟩
              rw [hset, card_filter_ge_k]
            rw [hs1, hs2]; ring
          · by_cases hcn : col.1 + 1 < k + r
            · have hne : col.1 + 1 ≠ k + r := by omega
              simp only [hne, ↓reduceIte]
              have hP : ∀ x : Fin (k + r), P x col = if x.1 = col.1 then 1 else if x.1 = k + r - 1 then -1 else 0 :=
                fun x => by simp [P, hc0, hck, hceq, hcn]
              simp_rw [hP]
              have hcn' : col.1 ≠ k + r - 1 := by omega
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, Ne.symm hcn'], Finset.mem_univ (⟨k + r - 1, by omega⟩ : Fin (k + r))⟩)]
              simp only [↓reduceIte, Ne.symm hcn']
              have hzero : ∑ x ∈ (Finset.univ.erase col).erase ⟨k + r - 1, by omega⟩,
                  (if x.1 = col.1 then (1 : ℝ) else if x.1 = k + r - 1 then -1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                have h1 : x.1 ≠ k + r - 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                have h2 : x.1 ≠ col.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
                simp [h1, h2]
              rw [hzero]; ring
            · have heq : col.1 + 1 = k + r := by omega
              simp only [heq, ↓reduceIte]
              have hP : ∀ x : Fin (k + r), P x col = 1 := fun x => by simp [P, hc0, hck, hceq, hcn]
              simp_rw [hP, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have hcn1 : c ⟨k + r - 1, by omega⟩ = 0 := by
      have hsum_all : ∑ row : Fin (k + r), (P *ᵥ c) row = 0 := by simp [hrow]
      simp_rw [Matrix.mulVec, dotProduct] at hsum_all
      rw [Finset.sum_comm] at hsum_all
      have hfactor : ∑ col : Fin (k + r), ∑ row : Fin (k + r), P row col * c col =
          ((k + r : ℕ) : ℝ) * c ⟨k + r - 1, by omega⟩ := by
        simp_rw [← Finset.sum_mul, hcol_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k + r - 1, by omega⟩ : Fin (k + r)))]
        have hlast : (k + r - 1) + 1 = k + r := by omega
        simp only [hlast, ↓reduceIte]
        have hrest : ∑ col ∈ Finset.univ.erase (⟨k + r - 1, by omega⟩ : Fin (k + r)),
            (if col.1 + 1 = k + r then ((k + r : ℕ) : ℝ) else 0) * c col = 0 := by
          refine Finset.sum_eq_zero fun col hcol => ?_
          have : col.1 + 1 ≠ k + r := fun h => (Finset.mem_erase.mp hcol).1 (Fin.ext (by
            change col.1 = k + r - 1; omega))
          simp [this]
        rw [hrest, add_zero]
      rw [hfactor] at hsum_all
      exact (mul_eq_zero.mp hsum_all).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hc0 : c ⟨0, hn⟩ = 0 := by
      have h0 := hrow ⟨0, hn⟩
      simp only [Matrix.mulVec, dotProduct] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin (k + r))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ (⟨k + r - 1, by omega⟩ : Fin (k + r))⟩)] at h0
      have hrest : ∑ col ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin (k + r))).erase ⟨k + r - 1, by omega⟩,
          P ⟨0, hn⟩ col * c col = 0 := by
        refine Finset.sum_eq_zero fun col hcol => ?_
        have hne1 : col.1 + 1 ≠ k + r := fun h => (Finset.mem_erase.mp hcol).1 (Fin.ext (by
          change col.1 = k + r - 1; omega))
        have hne0 : col.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1 (Fin.ext h)
        have hP0 : P ⟨0, hn⟩ col = 0 := by
          unfold P; simp only [Matrix.of_apply, hne0, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        rw [hP0, zero_mul]
      rw [hrest, add_zero, hcn1, mul_zero, add_zero] at h0
      have hP00 : P ⟨0, hn⟩ ⟨0, hn⟩ = ((k + r - 1 : ℕ) : ℝ) := by simp [P]
      rw [hP00] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hck1 : c ⟨k - 1, by omega⟩ = 0 := by
      have hsum_leaf : ∑ row ∈ Finset.univ.filter (fun row : Fin (k + r) => k ≤ row.1), (P *ᵥ c) row = 0 := by
        simp [hrow]
      simp_rw [Matrix.mulVec, dotProduct] at hsum_leaf
      rw [Finset.sum_comm] at hsum_leaf
      simp_rw [← Finset.sum_mul] at hsum_leaf
      have hleaf_col : ∀ col : Fin (k + r),
          (∑ row ∈ Finset.univ.filter (fun row : Fin (k + r) => k ≤ row.1), P row col) * c col =
          if col.1 + 1 = k then (r : ℝ) * (-((k - 1 : ℕ) : ℝ)) * c col else 0 := by
        intro col
        by_cases h0' : col.1 = 0
        · have : col = ⟨0, hn⟩ := Fin.ext h0'
          rw [this, hc0, mul_zero]; simp [show (0 : ℕ) + 1 ≠ k by omega]
        · by_cases h1' : col.1 + 1 < k
          · simp only [show col.1 + 1 ≠ k by omega, ↓reduceIte]
            have : ∀ row ∈ Finset.univ.filter (fun row : Fin (k + r) => k ≤ row.1), P row col = 0 := by
              intro row hrow'
              have hge : k ≤ row.1 := (Finset.mem_filter.mp hrow').2
              simp [P, h0', h1', show row.1 ≠ col.1 by omega, show row.1 ≠ k - 1 by omega]
            rw [Finset.sum_eq_zero this, zero_mul]
          · by_cases h2' : col.1 + 1 = k
            · simp only [h2', ↓reduceIte]
              have : ∀ row ∈ Finset.univ.filter (fun row : Fin (k + r) => k ≤ row.1),
                  P row col = -((k - 1 : ℕ) : ℝ) := by
                intro row hrow'
                have hge : k ≤ row.1 := (Finset.mem_filter.mp hrow').2
                simp [P, h0', h2', show row.1 ≠ 0 by omega, show ¬row.1 < k by omega]
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_filter_ge_k]
            · by_cases h3' : col.1 + 1 < k + r
              · simp only [h2', ↓reduceIte]
                have hP : ∀ row : Fin (k + r),
                    P row col = if row.1 = col.1 then 1 else if row.1 = k + r - 1 then -1 else 0 :=
                  fun row => by simp [P, h0', h1', h2', h3']
                simp_rw [hP]
                have hcn' : col.1 ≠ k + r - 1 := by omega
                have hm1 : col ∈ Finset.univ.filter (fun row : Fin (k + r) => k ≤ row.1) := by simp; omega
                have hm2 : (⟨k + r - 1, by omega⟩ : Fin (k + r)) ∈
                    (Finset.univ.filter (fun row : Fin (k + r) => k ≤ row.1)).erase col := by
                  simp [Fin.ext_iff, Ne.symm hcn']; omega
                rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
                simp only [↓reduceIte, Ne.symm hcn']
                have hzero : ∑ row ∈ ((Finset.univ.filter (fun row : Fin (k + r) => k ≤ row.1)).erase col).erase ⟨k + r - 1, by omega⟩,
                    (if row.1 = col.1 then (1 : ℝ) else if row.1 = k + r - 1 then -1 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun x hx => ?_
                  have ha : x.1 ≠ k + r - 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                  have hb : x.1 ≠ col.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
                  simp [ha, hb]
                rw [hzero]; ring
              · have : col = ⟨k + r - 1, by omega⟩ := Fin.ext (by change col.1 = k + r - 1; omega)
                rw [this, hcn1, mul_zero]; simp [show (k + r - 1) + 1 ≠ k by omega]
      simp_rw [hleaf_col] at hsum_leaf
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin (k + r)))] at hsum_leaf
      have hrest : ∑ col ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin (k + r)),
          (if col.1 + 1 = k then (r : ℝ) * -((k - 1 : ℕ) : ℝ) * c col else 0) = 0 := by
        refine Finset.sum_eq_zero fun col hcol => ?_
        have : col.1 + 1 ≠ k := fun h => (Finset.mem_erase.mp hcol).1 (Fin.ext (by
          change col.1 = k - 1; omega))
        simp [this]
      have hk_sub_add : (k - 1) + 1 = k := by omega
      rw [hrest, add_zero, ite_eq_left hk_sub_add] at hsum_leaf
      have hnz : (r : ℝ) * -((k - 1 : ℕ) : ℝ) ≠ 0 := by
        refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
        exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
      exact (mul_eq_zero.mp hsum_leaf).resolve_left hnz
    ext j
    simp only [Pi.zero_apply]
    by_cases hj0 : j.1 = 0
    · exact (Fin.ext hj0 : j = ⟨0, hn⟩) ▸ hc0
    by_cases hjk1 : j.1 + 1 = k
    · exact (Fin.ext (by change j.1 = k - 1; omega) : j = ⟨k - 1, by omega⟩) ▸ hck1
    by_cases hjn1 : j.1 + 1 = k + r
    · exact (Fin.ext (by change j.1 = k + r - 1; omega) : j = ⟨k + r - 1, by omega⟩) ▸ hcn1
    have hj_row := hrow j
    simp only [Matrix.mulVec, dotProduct] at hj_row
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hj_row
    have hrest : ∑ col ∈ Finset.univ.erase j, P j col * c col = 0 := by
      refine Finset.sum_eq_zero fun col hcol => ?_
      have hne : col ≠ j := (Finset.mem_erase.mp hcol).1
      by_cases h0' : col.1 = 0
      · rw [(Fin.ext h0' : col = ⟨0, hn⟩), hc0, mul_zero]
      by_cases h1' : col.1 + 1 = k
      · rw [(Fin.ext (by change col.1 = k - 1; omega) : col = ⟨k - 1, by omega⟩), hck1, mul_zero]
      by_cases h2' : col.1 + 1 = k + r
      · rw [(Fin.ext (by change col.1 = k + r - 1; omega) : col = ⟨k + r - 1, by omega⟩), hcn1, mul_zero]
      have hP0 : P j col = 0 := by
        have hnej : j.1 ≠ col.1 := fun h => hne (Fin.ext h.symm)
        unfold P; simp only [Matrix.of_apply, h0', ↓reduceIte]
        split_ifs <;> first | rfl | omega
      rw [hP0, zero_mul]
    rw [hrest, add_zero] at hj_row
    have hPjj : P j j = 1 := by
      unfold P; simp only [Matrix.of_apply, hj0, ↓reduceIte]
      split_ifs <;> rfl
    rw [hPjj, one_mul] at hj_row
    exact hj_row
  have hP_unit : IsUnit P.det := by
    by_contra hnu
    have hdet0 : P.det = 0 := by simpa [isUnit_iff_ne_zero] using hnu
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨c, hcne, hc0⟩
    exact hcne (hP_inj c hc0)
  have hsim : P⁻¹ * (pineappleGraph k r).lapMatrix ℝ * P =
      Matrix.diagonal (pineappleSpectrum k r) := by
    rw [Matrix.mul_assoc, hLP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul]
  have hchar : ((pineappleGraph k r).lapMatrix ℝ).charpoly =
      (Matrix.diagonal (pineappleSpectrum k r)).charpoly := by
    rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit,
      Matrix.one_mul]
  rw [hchar, Matrix.charpoly_diagonal]

/-- Exact Laplacian eigenvalues of `pineappleGraph k r` (`2 <= k`, `1 <= r`). -/
theorem lapEig_pineappleGraph {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (i : Fin (k + r)) :
    lapEig (pineappleGraph k r) i = pineappleSpectrum k r i :=
  eigenvalues₀_eq_of_charpoly ((pineappleGraph k r).isHermitian_lapMatrix (R := ℝ))
    (pineappleSpectrum k r) (pineappleSpectrum_antitone hk hr) (charpoly_pineappleGraph hk hr) i

/-- Exact Laplacian eigenvalues of `starGraph n` (`n >= 3`): `starGraph n = pineappleGraph 2 (n - 2)`. -/
theorem lapEig_starGraph {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    lapEig (starGraph n) i = starSpectrum n i := by
  have heq_n : 2 + (n - 2) = n := by omega
  let e : Fin (2 + (n - 2)) ≃ Fin n := (Fin.castOrderIso heq_n).toEquiv
  let hiso : (pineappleGraph 2 (n - 2)) ≃g (starGraph n) :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp only [pineappleGraph, starGraph, e, Fin.castOrderIso, Equiv.coe_fn_mk, Fin.val_cast]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨fun h => h2 (by rw [← congrArg Fin.val h, h1]), Or.inr (Or.inl h1)⟩
          · refine ⟨fun h => h2 (by rw [congrArg Fin.val h, h1]), Or.inr (Or.inr h1)⟩
        · rintro ⟨hne, (⟨h1, h2⟩ | h1 | h2)⟩
          · have hne' : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
            by_cases hu0 : u.1 = 0
            · exact Or.inl ⟨hu0, by omega⟩
            · exact Or.inr ⟨by omega, hu0⟩
          · exact Or.inl ⟨h1, fun h => hne (Fin.ext (by omega))⟩
          · exact Or.inr ⟨h2, fun h => hne (Fin.ext (by omega))⟩ }
  have hL_iso : (starGraph n).lapMatrix ℝ =
      ((pineappleGraph 2 (n - 2)).lapMatrix ℝ).reindex e e := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply,
      Matrix.of_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero]
      have hdeg := hiso.degree_eq (e.symm u)
      have heu : hiso (e.symm u) = u := e.apply_symm_apply u
      rw [heu] at hdeg
      exact_mod_cast hdeg
    · have hne : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
      simp only [huv, hne, ↓reduceIte, zero_sub, neg_inj]
      have hadj : (starGraph n).Adj u v ↔ (pineappleGraph 2 (n - 2)).Adj (e.symm u) (e.symm v) := by
        have h := hiso.map_rel_iff' (a := e.symm u) (b := e.symm v)
        have heu : hiso.toEquiv (e.symm u) = u := e.apply_symm_apply u
        have hev : hiso.toEquiv (e.symm v) = v := e.apply_symm_apply v
        rw [heu, hev] at h
        exact h
      by_cases h1 : (starGraph n).Adj u v
      · simp [h1, hadj.mp h1]
      · simp [h1, mt hadj.mpr h1]
  have hchar : ((starGraph n).lapMatrix ℝ).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (starSpectrum n j)) := by
    rw [hL_iso, Matrix.charpoly_reindex, charpoly_pineappleGraph (le_refl 2) (by omega)]
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    unfold pineappleSpectrum starSpectrum
    have hj : j.1 < 2 + (n - 2) := j.isLt
    have hej : (e j).1 = j.1 := rfl
    rw [hej]
    by_cases hj0 : j.1 = 0
    · simp [hj0, heq_n]
    · by_cases hjn : j.1 + 1 = n
      · simp [hj0, hjn, show ¬n ≤ 1 by omega, show ¬n < 2 + (n - 2) by omega]
      · simp [hj0, hjn, show ¬j.1 + 1 < 2 by omega, show j.1 + 1 < 2 + (n - 2) by omega]
  exact eigenvalues₀_eq_of_charpoly ((starGraph n).isHermitian_lapMatrix (R := ℝ))
    (starSpectrum n) (starSpectrum_antitone (by omega)) hchar i

lemma lapEig_starGraph_two (i : Fin 2) : lapEig (starGraph 2) i = starSpectrum 2 i := by
  have hchar : ((starGraph 2).lapMatrix ℝ).charpoly =
      ∏ j : Fin 2, (Polynomial.X - Polynomial.C (starSpectrum 2 j)) := by
    have hd0 : (starGraph 2).degree 0 = 1 := starGraph_degree_zero (by omega)
    have hd1 : (starGraph 2).degree 1 = 1 := starGraph_degree_ne_zero (v := (1 : Fin 2)) (by decide)
    have hL : (starGraph 2).lapMatrix ℝ = !![(1 : ℝ), -1; -1, 1] := by
      ext a b
      fin_cases a <;> fin_cases b
      · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hd0]
      · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, starGraph]
      · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, starGraph]
      · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hd1]
    rw [hL, Matrix.charpoly_fin_two]
    simp [Fin.prod_univ_two, starSpectrum, Matrix.trace_fin_two, Matrix.det_fin_two,
      Polynomial.C_ofNat]
    ring
  exact eigenvalues₀_eq_of_charpoly ((starGraph 2).isHermitian_lapMatrix (R := ℝ))
    (starSpectrum 2) (starSpectrum_antitone (le_refl 2)) hchar i

theorem lapEig_starGraph_all {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    lapEig (starGraph n) i = starSpectrum n i := by
  by_cases hn2 : n = 2
  · subst hn2; exact lapEig_starGraph_two i
  · exact lapEig_starGraph (by omega) i

/-- Exact `tr_2(K_{1, n-1}) = (n + 2) / (4 (n - 1))` for `n >= 2`. -/
lemma sum_rhoEigPos_sq_star {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ 2 =
      ((n : ℝ) + 2) / (4 * ((n : ℝ) - 1)) := by
  unfold rhoEigPos
  have hdiv : ∑ i : Fin (n - 1), (lapEigPos (starGraph n) i / (2 * ((starGraph n).edgeFinset.card : ℝ))) ^ 2 =
      (∑ i : Fin (n - 1), (lapEigPos (starGraph n) i) ^ 2) / (2 * ((starGraph n).edgeFinset.card : ℝ)) ^ 2 := by
    simp_rw [div_pow, ← Finset.sum_div]
  rw [hdiv, sum_lapEigPos_sq_eq (by omega), starGraph_card_edgeFinset (by omega)]
  have hsum_deg_sq : ∑ v : Fin n, ((starGraph n).degree v : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
      starGraph_degree_zero (by omega)]
    have hrest : ∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        ((starGraph n).degree v : ℝ) ^ 2 = ((n - 1 : ℕ) : ℝ) := by
      have : ∀ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          ((starGraph n).degree v : ℝ) ^ 2 = 1 := by
        intro v hv
        rw [starGraph_degree_ne_zero (fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h))]
        norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [hrest]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hn1]; ring
  rw [hsum_deg_sq]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hn1]
  field_simp [hne]
  ring

/-! ## Section 5: `alpha = inf` Resolution of Conjecture 3.3 and Equality Uniqueness -/

/-- If a connected graph `G` on `n >= 2` vertices has `m = n - 1` edges and `lapEig G 0 = n`,
then `G` is isomorphic to `starGraph n`. -/
lemma iso_starGraph_of_lapEig_eq_card {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hm : G.edgeFinset.card = n - 1)
    (heig : lapEig G ⟨0, by omega⟩ = n) :
    Nonempty (G ≃g starGraph n) := by
  classical
  have hL := G.isHermitian_lapMatrix (R := ℝ)
  set j := lapEigEquiv n ⟨0, by omega⟩
  set v : Fin n → ℝ := ⇑(hL.eigenvectorBasis j)
  have hv_eig : G.lapMatrix ℝ *ᵥ v = (n : ℝ) • v := by
    rw [← heig, lapEig_eq_eigenvalues_comp]
    exact hL.mulVec_eigenvectorBasis j
  have hv_norm : dotProduct v v = 1 := by
    have horth := hL.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq] at horth
    have hsq : ∑ k : Fin n, ‖v k‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) horth
      simpa [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)] using this
    simpa [dotProduct, sq] using hsq
  have hv_sum : ∑ k : Fin n, v k = 0 := by
    have h1 : dotProduct (fun _ => (1 : ℝ)) (G.lapMatrix ℝ *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        G.isSymm_lapMatrix (R := ℝ)]
      change (G.lapMatrix ℝ *ᵥ (1 : Fin n → ℝ)) ⬝ᵥ v = 0
      rw [G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
    rw [hv_eig, dotProduct_smul, smul_eq_mul] at h1
    have h2 : dotProduct (fun _ => (1 : ℝ)) v = 0 :=
      (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    simpa [dotProduct] using h2
  have hcompl_zero : dotProduct v (Gᶜ.lapMatrix ℝ *ᵥ v) = 0 := by
    have hsum_qf :
        dotProduct v (G.lapMatrix ℝ *ᵥ v) + dotProduct v (Gᶜ.lapMatrix ℝ *ᵥ v) = (n : ℝ) := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, lapMatrix_add_compl G, Matrix.sub_mulVec,
        dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hv_norm,
        smul_eq_mul, mul_one]
      have hJ : (Matrix.of (fun _ _ : Fin n => (1 : ℝ)) *ᵥ v) = 0 := by
        ext k; simp [Matrix.mulVec, dotProduct, hv_sum]
      rw [hJ, dotProduct_zero, sub_zero]
    rw [hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one] at hsum_qf
    linarith
  have hconst_reach : ∀ a b : Fin n, Gᶜ.Reachable a b → v a = v b := by
    have h1 : Matrix.toLinearMap₂' ℝ (Gᶜ.lapMatrix ℝ) v v = 0 := by
      simpa [Matrix.toLinearMap₂'_apply'] using hcompl_zero
    exact (Gᶜ.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ v).mp h1
  have hnot_const : ∃ a b : Fin n, v a ≠ v b := by
    by_contra h
    push Not at h
    have hval : ∀ k : Fin n, v k = v ⟨0, by omega⟩ := fun k => h k ⟨0, by omega⟩
    have hsum0 : (n : ℝ) * v ⟨0, by omega⟩ = 0 := by
      simpa [hval, Finset.sum_const, nsmul_eq_mul] using hv_sum
    have hv0 : v ⟨0, by omega⟩ = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have : dotProduct v v = 0 := by simp [dotProduct, hval, hv0]
    linarith
  rcases hnot_const with ⟨a₀, b₀, hab₀⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun u => Gᶜ.Reachable a₀ u)
  let B : Finset (Fin n) := Finset.univ.filter (fun u => ¬Gᶜ.Reachable a₀ u)
  have haA : a₀ ∈ A := by simp [A]
  have hbB : b₀ ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hr; exact hab₀ (hconst_reach a₀ b₀ hr)
  have hall_adj : ∀ u ∈ A, ∀ w ∈ B, G.Adj u w := by
    intro u hu w hw
    have hu' : Gᶜ.Reachable a₀ u := (Finset.mem_filter.mp hu).2
    have hw' : ¬Gᶜ.Reachable a₀ w := (Finset.mem_filter.mp hw).2
    have hne : u ≠ w := fun heq => hw' (heq ▸ hu')
    by_contra hna
    have hcadj : Gᶜ.Adj u w := by simp [SimpleGraph.compl_adj, hne, hna]
    exact hw' (hu'.trans hcadj.reachable)
  have hcard_sum : A.card + B.card = n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun u => Gᶜ.Reachable a₀ u)
    simpa [A, B] using h1
  have hprod_le : A.card * B.card ≤ G.edgeFinset.card := by
    let f : Fin n × Fin n → Sym2 (Fin n) := fun p => s(p.1, p.2)
    have hsub : (A ×ˢ B).image f ⊆ G.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, w⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hu, hw⟩
      exact SimpleGraph.mem_edgeFinset.mpr (hall_adj u hu w hw)
    have hinj : Set.InjOn f ↑(A ×ˢ B) := by
      rintro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨hu1, hw1⟩
      rcases Finset.mem_product.mp h2 with ⟨hu2, hw2⟩
      have hdisj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
        (Finset.mem_filter.mp hy).2 (hxy ▸ (Finset.mem_filter.mp hx).2)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd rfl (hdisj u₁ hu1 u₁ hw2)
    calc A.card * B.card = (A ×ˢ B).card := (Finset.card_product A B).symm
      _ = ((A ×ˢ B).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a₀, haA⟩
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hbB⟩
  have hone : A.card = 1 ∨ B.card = 1 := by
    by_contra h
    push Not at h
    have hA2 : 2 ≤ A.card := by omega
    have hB2 : 2 ≤ B.card := by omega
    have hmul : 2 * (A.card + B.card) ≤ A.card * B.card + 4 := by
      have : (A.card - 2) * (B.card - 2) ≥ 0 := Nat.zero_le _
      nlinarith
    have h1 : A.card + B.card ≤ G.edgeFinset.card + 1 := by omega
    have h2 : A.card * B.card ≥ A.card + B.card := by nlinarith
    omega
  have hex_center : ∃ c : Fin n, ∀ u : Fin n, u ≠ c → G.Adj c u := by
    rcases hone with hA1 | hB1
    · rcases Finset.card_eq_one.mp hA1 with ⟨c, hc⟩
      refine ⟨c, fun u huc => hall_adj c (by rw [hc]; simp) u ?_⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hr
      have : u ∈ A := by simp [A, hr]
      rw [hc, Finset.mem_singleton] at this
      exact huc this
    · rcases Finset.card_eq_one.mp hB1 with ⟨c, hc⟩
      refine ⟨c, fun u huc => (hall_adj u ?_ c (by rw [hc]; simp)).symm⟩
      by_contra huA
      have : u ∈ B := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at huA
        simp [B, huA]
      rw [hc, Finset.mem_singleton] at this
      exact huc this
  rcases hex_center with ⟨c, hc⟩
  have hG_iff : ∀ u v : Fin n, G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c) := by
    have hdeg_c : G.degree c = n - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : G.neighborFinset c = Finset.univ.erase c := by
        ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.ne.symm, fun h => hc u h⟩
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hinc_card : (G.incidenceFinset c).card = G.edgeFinset.card := by
      rw [SimpleGraph.card_incidenceFinset_eq_degree, hdeg_c, hm]
    have hinc_eq : G.incidenceFinset c = G.edgeFinset :=
      Finset.eq_of_subset_of_card_le (fun e he => by
        have := SimpleGraph.mem_incidenceFinset.mp he
        exact SimpleGraph.mem_edgeFinset.mpr this.1) (le_of_eq hinc_card.symm)
    intro u v
    constructor
    · intro huv
      have hmem : s(u, v) ∈ G.incidenceFinset c := by
        rw [hinc_eq]; exact SimpleGraph.mem_edgeFinset.mpr huv
      have hcmem : c ∈ s(u, v) := (SimpleGraph.mem_incidenceFinset.mp hmem).2
      rcases Sym2.mem_iff.mp hcmem with rfl | rfl
      · exact Or.inl ⟨rfl, huv.ne.symm⟩
      · exact Or.inr ⟨rfl, huv.ne⟩
    · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
      · exact hc v hne
      · exact (hc u hne).symm
  let σ : Equiv.Perm (Fin n) := Equiv.swap c ⟨0, by omega⟩
  refine ⟨{ toEquiv := σ, map_rel_iff' := ?_ }⟩
  intro u v
  rw [hG_iff]
  change ((σ u).1 = 0 ∧ (σ v).1 ≠ 0) ∨ ((σ v).1 = 0 ∧ (σ u).1 ≠ 0) ↔
    (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)
  have hiff : ∀ x : Fin n, (σ x).1 = 0 ↔ x = c := by
    intro x
    have h1 : (σ x).1 = 0 ↔ σ x = ⟨0, by omega⟩ := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    rw [h1]
    constructor
    · intro h
      have := congrArg σ h
      simpa [σ] using this
    · intro h; subst h; simp [σ]
  simp only [ne_eq, hiff]

/-- Isomorphic graphs have identical Laplacian spectra, edge counts, and Renyi entropies. -/
lemma lapEig_eq_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (i : Fin n) :
    lapEig G i = lapEig H i := by
  have hL_iso : G.lapMatrix ℝ = (H.lapMatrix ℝ).reindex e.toEquiv.symm e.toEquiv.symm := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply,
      Matrix.of_apply, Equiv.symm_symm]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero]
      exact_mod_cast (e.degree_eq u).symm
    · have hne : e.toEquiv u ≠ e.toEquiv v := fun h => huv (e.toEquiv.injective h)
      simp only [huv, hne, ↓reduceIte, zero_sub, neg_inj]
      have hadj : G.Adj u v ↔ H.Adj (e u) (e v) := e.map_rel_iff'.symm
      by_cases h1 : G.Adj u v
      · simp [h1, hadj.mp h1]
      · simp [h1, mt hadj.mpr h1]
  have hchar : (G.lapMatrix ℝ).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (lapEig H j)) := by
    rw [hL_iso, Matrix.charpoly_reindex, charpoly_lapMatrix_eq_prod]
  exact eigenvalues₀_eq_of_charpoly (G.isHermitian_lapMatrix (R := ℝ)) (lapEig H) (lapEig_antitone H) hchar i

lemma card_edgeFinset_eq_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : Fin n, G.degree v = ∑ v : Fin n, H.degree v := by
    rw [← Equiv.sum_comp e.toEquiv (fun v => H.degree v)]
    exact Finset.sum_congr rfl fun v _ => (e.degree_eq v).symm
  omega

lemma graphRenyiEntropy_eq_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (α : ℝ) (e : G ≃g H) :
    graphRenyiEntropy α G = graphRenyiEntropy α H := by
  unfold graphRenyiEntropy
  have hrho : rhoEig G = rhoEig H := by
    ext i; unfold rhoEig
    rw [lapEig_eq_of_iso e i, card_edgeFinset_eq_of_iso e]
  rw [hrho]

/-- Complete resolution of Conjecture 3.3 at `alpha = inf` (min-entropy) with exact
equality characterization: `H_inf(G) >= H_inf(K_{1, n-1})`, with equality iff `G ≅ K_{1, n-1}`. -/
theorem graphMinEntropy_ge_star {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) :
    graphMinEntropy (by omega) (starGraph n) ≤ graphMinEntropy (by omega) G ∧
      (graphMinEntropy (by omega) G = graphMinEntropy (by omega) (starGraph n) ↔
        Nonempty (G ≃g starGraph n)) := by
  have hn0 : 0 < n := by omega
  have hm_ge : (n - 1 : ℕ) ≤ G.edgeFinset.card := card_edgeFinset_ge_of_connected G hconn
  have hm_pos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr (by omega)
  have hmu_le : lapEig G ⟨0, hn0⟩ ≤ n := lapEig_le_card G ⟨0, hn0⟩
  have hmu_pos : 0 < lapEig G ⟨0, hn0⟩ := by
    have := lapEig_pos_of_connected G hconn ⟨0, by omega⟩
    simpa [lapEigPos] using this
  have hstar_mu : lapEig (starGraph n) ⟨0, hn0⟩ = n := by
    rw [lapEig_starGraph_all hn]; simp [starSpectrum]
  have hstar_m : (starGraph n).edgeFinset.card = n - 1 := starGraph_card_edgeFinset hn0
  have hrho_le : rhoEig G ⟨0, hn0⟩ ≤ rhoEig (starGraph n) ⟨0, hn0⟩ := by
    unfold rhoEig
    rw [hstar_mu, hstar_m]
    have hm_ge' : ((n - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hm_ge
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc lapEig G ⟨0, hn0⟩ / (2 * (G.edgeFinset.card : ℝ))
        ≤ (n : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := div_le_div_of_nonneg_right hmu_le (by positivity)
      _ ≤ (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hrho_pos : 0 < rhoEig G ⟨0, hn0⟩ := by
    unfold rhoEig; exact div_pos hmu_pos (by positivity)
  rw [graphMinEntropy_eq hn0 (starGraph n), graphMinEntropy_eq hn0 G]
  refine ⟨neg_le_neg (log2_le_log2 hrho_pos hrho_le), ?_⟩
  constructor
  · intro heq
    have hlog_eq : log2 (rhoEig G ⟨0, hn0⟩) = log2 (rhoEig (starGraph n) ⟨0, hn0⟩) := by linarith
    have hrho_eq : rhoEig G ⟨0, hn0⟩ = rhoEig (starGraph n) ⟨0, hn0⟩ :=
      log2_strictMonoOn.injOn hrho_pos (lt_of_lt_of_le hrho_pos hrho_le) hlog_eq
    unfold rhoEig at hrho_eq
    rw [hstar_mu, hstar_m] at hrho_eq
    have hm_ge' : ((n - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hm_ge
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcross : lapEig G ⟨0, hn0⟩ * ((n - 1 : ℕ) : ℝ) = (n : ℝ) * (G.edgeFinset.card : ℝ) := by
      have h1 : (2 * (G.edgeFinset.card : ℝ)) ≠ 0 := by positivity
      have h2 : (2 * ((n - 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp [h1, h2] at hrho_eq
      linarith
    have hmu_eq : lapEig G ⟨0, hn0⟩ = n := by nlinarith
    have hm_eq : G.edgeFinset.card = n - 1 := by
      have : (G.edgeFinset.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
    exact iso_starGraph_of_lapEig_eq_card hn G hm_eq hmu_eq
  · rintro ⟨e⟩
    simp [rhoEig, lapEig_eq_of_iso e, card_edgeFinset_eq_of_iso e]

end DairykoEntropy
