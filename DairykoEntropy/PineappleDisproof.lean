module

public import DairykoEntropy.MatrixTree

@[expose] public section

/-!
# Sharp Phase-Transition Disproof on `alpha in (0, 1)`: Pineapple Counterexamples

Proves that Dairyko et al.'s restriction `alpha > 1` in Conjecture 3.3 marks a genuine sharp
phase boundary at `alpha = 1`:

1. `small_alpha_beats_star_of_kirchhoff_lt`: exact `alpha -> 0+` derivative criterion showing
   that ANY connected graph `G` on `n >= 3` vertices with `tau(G) < (m / (n - 1))^(n - 1)`
   strictly beats `starGraph n` (`graphRenyiEntropy alpha G < graphRenyiEntropy alpha (starGraph n)`)
   for all sufficiently small `alpha > 0`.
2. `spanningTreeCount_pineapple`: exact Cayley spanning-tree count `tau(Pin(k, r)) = k^(k - 2)`
   for `k >= 2, r >= 1` (derived directly from Kirchhoff's Matrix-Tree Theorem + `lapEig_pineappleGraph`).
3. `pineapple_n13_counterexamples`: explicit `n = 13` counterexamples `Pin(6, 7)`, `Pin(5, 8)`,
   and `Pin(7, 6)` all breach the Kirchhoff threshold (`tau < (m / 12)^12`) and strictly beat
   `starGraph 13` for small `alpha > 0`.
4. `pineapple_refutes_open_unit_interval`: for EVERY `alpha in (0, 1)`, there exist `n >= 3`
   and a connected pineapple graph `Pin(k, n - k)` on `Fin n` with
   `graphRenyiEntropy alpha (Pin(k, n - k)) < graphRenyiEntropy alpha (starGraph n)`.
-/

namespace DairykoEntropy

open scoped BigOperators Topology
open SimpleGraph Finset Real Filter

/-! ## Section 1: Exact `alpha -> 0+` Derivative Criterion -/

/-- Exact derivative of `alpha -> sum p_i^alpha` at `alpha = 0` is `sum log (p_i)`. -/
lemma hasDerivAt_sum_rpow_zero {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, 0 < p i) :
    HasDerivAt (fun α : ℝ => ∑ i : Fin N, (p i) ^ α) (∑ i : Fin N, Real.log (p i)) 0 := by
  have hterm : ∀ i : Fin N, HasDerivAt (fun α : ℝ => (p i) ^ α) (Real.log (p i)) 0 := fun i => by
    have hd : HasDerivAt (fun α : ℝ => Real.exp (Real.log (p i) * α)) (Real.log (p i)) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log (p i))).exp
      simpa using h1
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun α => ?_)
    exact Real.rpow_def_of_pos (hp i) α
  exact HasDerivAt.fun_sum fun i _ => hterm i

/-- Exact `alpha -> 0+` right-slope criterion: if a connected graph `G` on `n >= 3` vertices
violates the Kirchhoff threshold `tau(G) < (m / (n - 1))^(n - 1)`, then `G` strictly beats the
star `K_{1, n-1}` for all sufficiently small `alpha > 0`. -/
theorem small_alpha_beats_star_of_kirchhoff_lt {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hfail : (spanningTreeCount G : ℝ) < ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1)) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α < α₀ →
      graphRenyiEntropy α G < graphRenyiEntropy α (starGraph n) := by
  have hn0 : 0 < n := by omega
  have hN_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected (by omega) G hconn)
  have hpG : ∀ i : Fin (n - 1), 0 < rhoEigPos G i := fun i =>
    div_pos (lapEig_pos_of_connected G hconn i) (by positivity)
  have hpS : ∀ i : Fin (n - 1), 0 < rhoEigPos (starGraph n) i := fun i =>
    div_pos (lapEig_pos_of_connected (starGraph n) (starGraph_connected hn0) i)
      (mul_pos two_pos (by rw [starGraph_card_edgeFinset hn0, hN_cast]; exact hn1_pos))
  -- Compare derivatives of g(α) = sum (rhoEigPos G i)^α - sum (rhoEigPos (starGraph n) i)^α at α = 0!
  -- g(0) = 0, and g'(0) = sum log(rhoEigPos G) - sum log(rhoEigPos Star) = log(prod rho_G / prod rho_S) < 0!
  let g : ℝ → ℝ := fun α => (∑ i : Fin (n - 1), (rhoEigPos G i) ^ α) -
    (∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ α)
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hdg : HasDerivAt g
      ((∑ i : Fin (n - 1), Real.log (rhoEigPos G i)) -
        (∑ i : Fin (n - 1), Real.log (rhoEigPos (starGraph n) i))) 0 :=
    (hasDerivAt_sum_rpow_zero _ hpG).fun_sub (hasDerivAt_sum_rpow_zero _ hpS)
  have hprodG : ∏ i : Fin (n - 1), rhoEigPos G i =
      (n : ℝ) * (spanningTreeCount G : ℝ) / (2 * (G.edgeFinset.card : ℝ)) ^ (n - 1) := by
    unfold rhoEigPos
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, kirchhoff_matrix_tree (by omega) G]
  have hprodS : ∏ i : Fin (n - 1), rhoEigPos (starGraph n) i =
      (n : ℝ) / (2 * ((n : ℝ) - 1)) ^ (n - 1) := by
    unfold rhoEigPos
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      kirchhoff_matrix_tree (by omega) (starGraph n),
      spanningTreeCount_tree (starGraph n) (starGraph_isTree hn0),
      starGraph_card_edgeFinset hn0, hN_cast, Nat.cast_one, mul_one]
  have hprod_lt : ∏ i : Fin (n - 1), rhoEigPos G i < ∏ i : Fin (n - 1), rhoEigPos (starGraph n) i := by
    rw [hprodG, hprodS]
    have hdenG : 0 < (2 * (G.edgeFinset.card : ℝ)) ^ (n - 1) := pow_pos (by positivity) _
    have hdenS : 0 < (2 * ((n : ℝ) - 1)) ^ (n - 1) := pow_pos (by positivity) _
    rw [div_lt_div_iff₀ hdenG hdenS]
    have h1 : (2 * (G.edgeFinset.card : ℝ)) ^ (n - 1) =
        (2 * ((n : ℝ) - 1)) ^ (n - 1) * ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) := by
      rw [← mul_pow]; congr 1; field_simp [ne_of_gt hn1_pos]
    rw [h1]
    have h2 : (n : ℝ) * (spanningTreeCount G : ℝ) <
        (n : ℝ) * ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) :=
      mul_lt_mul_of_pos_left hfail (Nat.cast_pos.mpr hn0)
    have h3 := mul_lt_mul_of_pos_right h2 hdenS
    linarith
  have hdg_neg : (∑ i : Fin (n - 1), Real.log (rhoEigPos G i)) -
      (∑ i : Fin (n - 1), Real.log (rhoEigPos (starGraph n) i)) < 0 := by
    rw [← Real.log_prod (fun i _ => ne_of_gt (hpG i)),
      ← Real.log_prod (fun i _ => ne_of_gt (hpS i))]
    have hposG : 0 < ∏ i : Fin (n - 1), rhoEigPos G i := Finset.prod_pos fun i _ => hpG i
    linarith [Real.log_lt_log hposG hprod_lt]
  -- Since g(0) = 0 and g'(0) < 0, g(α) < 0 for all sufficiently small α > 0!
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hdg).mono_left
    (nhdsWithin_mono 0 (fun α (hα : α ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hα))
  have hev_neg : ∀ᶠ α in 𝓝[>] (0 : ℝ), g α < 0 := by
    filter_upwards [hsl.eventually (gt_mem_nhds hdg_neg), self_mem_nhdsWithin] with α hα_sl hα0
    rw [slope_def_field, hg0, sub_zero, sub_zero] at hα_sl
    exact (div_neg_iff.mp hα_sl).resolve_left (fun h => by linarith [Set.mem_Ioi.mp hα0, h.2]) |>.1
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨δ, hδ, hball⟩ := hev_neg
  refine ⟨min δ 1, lt_min hδ one_pos, fun α hα0 hα_lt => ?_⟩
  have hα_lt_δ : α < δ := lt_of_lt_of_le hα_lt (min_le_left _ _)
  have hα_lt_1 : α < 1 := lt_of_lt_of_le hα_lt (min_le_right _ _)
  have hg_lt : g α < 0 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hα0]; exact hα_lt_δ) hα0
  have hpow_lt : ∑ i : Fin (n - 1), (rhoEigPos G i) ^ α <
      ∑ i : Fin (n - 1), (rhoEigPos (starGraph n) i) ^ α := by dsimp [g] at hg_lt; linarith
  rw [graphRenyiEntropy_eq_pos hn0 α G, graphRenyiEntropy_eq_pos hn0 α (starGraph n),
    renyiEntropy_pos_alpha hα0 (ne_of_lt hα_lt_1), renyiEntropy_pos_alpha hα0 (ne_of_lt hα_lt_1)]
  have hposG : 0 < ∑ i : Fin (n - 1), (rhoEigPos G i) ^ α :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hpG i) α) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact mul_lt_mul_of_pos_left (log2_lt_log2 hposG hpow_lt) (div_pos one_pos (by linarith))

/-! ## Section 2: Exact Spanning-Tree Count & Concrete `n = 13` Pineapple Counterexamples -/

/-- Exact Cayley spanning-tree count of the pineapple graph `Pin(k, r)` (`k >= 2, r >= 1`):
`spanningTreeCount (pineappleGraph k r) = k^(k - 2)`. -/
theorem spanningTreeCount_pineapple {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    spanningTreeCount (pineappleGraph k r) = k ^ (k - 2) := by
  have hkirch := kirchhoff_matrix_tree (by omega : 2 ≤ k + r) (pineappleGraph k r)
  have hprod : ∏ i : Fin (k + r - 1), lapEigPos (pineappleGraph k r) i =
      ((k + r : ℕ) : ℝ) * (k : ℝ) ^ (k - 2) := by
    have hterm : ∀ i : Fin (k + r - 1), lapEigPos (pineappleGraph k r) i =
        if i.1 = 0 then ((k + r : ℕ) : ℝ) else if i.1 + 1 < k then (k : ℝ) else 1 := by
      intro i
      unfold lapEigPos
      rw [lapEig_pineappleGraph hk hr]
      unfold pineappleSpectrum
      have hilt : i.1 + 1 < k + r := by have := i.isLt; omega
      simp [hilt]
    simp_rw [hterm]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (k + r - 1)))]
    simp only [↓reduceIte]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1)))
      (fun i => i.1 + 1 < k)]
    have h1 : ∏ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => i.1 + 1 < k),
        (if i.1 = 0 then ((k + r : ℕ) : ℝ) else if i.1 + 1 < k then (k : ℝ) else 1) = (k : ℝ) ^ (k - 2) := by
      have heq : ∀ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => i.1 + 1 < k),
          (if i.1 = 0 then ((k + r : ℕ) : ℝ) else if i.1 + 1 < k then (k : ℝ) else 1) = (k : ℝ) := by
        intro i hi
        have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (Fin.ext h)
        simp [hne, (Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl heq, Finset.prod_const]
      congr 1
      have hset : (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => i.1 + 1 < k) =
          Finset.univ.image (fun j : Fin (k - 2) => (⟨j.1 + 1, by omega⟩ : Fin (k + r - 1))) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
          Fin.ext_iff]
        constructor
        · rintro ⟨hne, hlt⟩
          have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
          exact ⟨⟨i.1 - 1, by omega⟩, trivial, by change (i.1 - 1) + 1 = i.1; omega⟩
        · rintro ⟨j, _, hj⟩
          exact ⟨fun h => by have : i.1 = 0 := congrArg Fin.val h; omega, by omega⟩
      rw [hset, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
    have h2 : ∏ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => ¬i.1 + 1 < k),
        (if i.1 = 0 then ((k + r : ℕ) : ℝ) else if i.1 + 1 < k then (k : ℝ) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (Fin.ext h)
      simp [hne, (Finset.mem_filter.mp hi).2]
    rw [h1, h2, mul_one]
  rw [hprod] at hkirch
  have hkr_ne : ((k + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq_real : (spanningTreeCount (pineappleGraph k r) : ℝ) = (k : ℝ) ^ (k - 2) :=
    (mul_left_cancel₀ hkr_ne hkirch).symm
  exact_mod_cast heq_real

/-- Concrete `n = 13` counterexamples: `Pin(6, 7)`, `Pin(5, 8)`, and `Pin(7, 6)` all violate the
Kirchhoff threshold and strictly beat `starGraph 13` for all sufficiently small `alpha > 0`. -/
theorem pineapple_n13_counterexamples :
    (∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ →
      graphRenyiEntropy α (pineappleGraph 6 7) < graphRenyiEntropy α (starGraph 13)) ∧
    (∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ →
      graphRenyiEntropy α (pineappleGraph 5 8) < graphRenyiEntropy α (starGraph 13)) ∧
    (∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ →
      graphRenyiEntropy α (pineappleGraph 7 6) < graphRenyiEntropy α (starGraph 13)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Pin(6, 7): m = 22, tau = 6^4 = 1296 < (22 / 12)^12
    apply small_alpha_beats_star_of_kirchhoff_lt (by omega : 3 ≤ 6 + 7)
      (pineappleGraph 6 7) (pineappleGraph_connected (by omega))
    have hm : (pineappleGraph 6 7).edgeFinset.card = 22 := by
      have := pineappleGraph_card_edgeFinset (k := 6) (r := 7) (by omega); omega
    rw [hm, spanningTreeCount_pineapple (by omega) (by omega)]
    norm_num
  · -- Pin(5, 8): m = 18, tau = 5^3 = 125 < (18 / 12)^12
    apply small_alpha_beats_star_of_kirchhoff_lt (by omega : 3 ≤ 5 + 8)
      (pineappleGraph 5 8) (pineappleGraph_connected (by omega))
    have hm : (pineappleGraph 5 8).edgeFinset.card = 18 := by
      have := pineappleGraph_card_edgeFinset (k := 5) (r := 8) (by omega); omega
    rw [hm, spanningTreeCount_pineapple (by omega) (by omega)]
    norm_num
  · -- Pin(7, 6): m = 27, tau = 7^5 = 16807 < (27 / 12)^12
    apply small_alpha_beats_star_of_kirchhoff_lt (by omega : 3 ≤ 7 + 6)
      (pineappleGraph 7 6) (pineappleGraph_connected (by omega))
    have hm : (pineappleGraph 7 6).edgeFinset.card = 27 := by
      have := pineappleGraph_card_edgeFinset (k := 7) (r := 6) (by omega); omega
    rw [hm, spanningTreeCount_pineapple (by omega) (by omega)]
    norm_num

/-! ## Section 3: Full Open-Interval `(0, 1)` Refutation via `Pin(floor(n^gamma), n - floor(n^gamma))` -/

/-- Exact `l_alpha` power sum of the positive Laplacian eigenvalues of `pineappleGraph k r`. -/
lemma sum_rpow_lapEigPos_pineapple {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (α : ℝ) :
    ∑ i : Fin (k + r - 1), (lapEigPos (pineappleGraph k r) i) ^ α =
      ((k + r : ℕ) : ℝ) ^ α + ((k - 2 : ℕ) : ℝ) * (k : ℝ) ^ α + (r : ℝ) := by
  have hterm : ∀ i : Fin (k + r - 1), (lapEigPos (pineappleGraph k r) i) ^ α =
      if i.1 = 0 then ((k + r : ℕ) : ℝ) ^ α else if i.1 + 1 < k then (k : ℝ) ^ α else 1 := by
    intro i
    unfold lapEigPos
    rw [lapEig_pineappleGraph hk hr]
    unfold pineappleSpectrum
    have hilt : i.1 + 1 < k + r := by have := i.isLt; omega
    by_cases h0 : i.1 = 0
    · simp [h0]
    · by_cases hlt : i.1 + 1 < k
      · simp [h0, hlt]
      · simp [h0, hlt, hilt, Real.one_rpow]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (k + r - 1)))]
  simp only [↓reduceIte]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1)))
    (fun i => i.1 + 1 < k)]
  have h1 : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => i.1 + 1 < k),
      (if i.1 = 0 then ((k + r : ℕ) : ℝ) ^ α else if i.1 + 1 < k then (k : ℝ) ^ α else 1) =
      ((k - 2 : ℕ) : ℝ) * (k : ℝ) ^ α := by
    have heq : ∀ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => i.1 + 1 < k),
        (if i.1 = 0 then ((k + r : ℕ) : ℝ) ^ α else if i.1 + 1 < k then (k : ℝ) ^ α else 1) = (k : ℝ) ^ α := by
      intro i hi
      have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (Fin.ext h)
      simp [hne, (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    have hset : (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => i.1 + 1 < k) =
        Finset.univ.image (fun j : Fin (k - 2) => (⟨j.1 + 1, by omega⟩ : Fin (k + r - 1))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
        Fin.ext_iff]
      constructor
      · rintro ⟨hne, hlt⟩
        have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
        exact ⟨⟨i.1 - 1, by omega⟩, trivial, by change (i.1 - 1) + 1 = i.1; omega⟩
      · rintro ⟨j, _, hj⟩
        exact ⟨fun h => by have : i.1 = 0 := congrArg Fin.val h; omega, by omega⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  have h2 : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => ¬i.1 + 1 < k),
      (if i.1 = 0 then ((k + r : ℕ) : ℝ) ^ α else if i.1 + 1 < k then (k : ℝ) ^ α else 1) = (r : ℝ) := by
    have heq : ∀ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => ¬i.1 + 1 < k),
        (if i.1 = 0 then ((k + r : ℕ) : ℝ) ^ α else if i.1 + 1 < k then (k : ℝ) ^ α else 1) = 1 := by
      intro i hi
      have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (Fin.ext h)
      simp [hne, (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    have hset : (Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1))).filter (fun i => ¬i.1 + 1 < k) =
        Finset.univ.image (fun j : Fin r => (⟨k - 1 + j.1, by omega⟩ : Fin (k + r - 1))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
        Fin.ext_iff]
      constructor
      · rintro ⟨hne, hge⟩
        have hlt : i.1 < k + r - 1 := i.isLt
        exact ⟨⟨i.1 - (k - 1), by omega⟩, trivial, by change k - 1 + (i.1 - (k - 1)) = i.1; omega⟩
      · rintro ⟨j, _, hj⟩
        exact ⟨fun h => by have : i.1 = 0 := congrArg Fin.val h; omega, by omega⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  rw [h1, h2, add_assoc]

/-- **Full `(0, 1)` Phase-Transition Disproof**:
For EVERY `alpha in (0, 1)`, star minimality is FALSE over connected graphs: there exist
`k >= 2` and `r >= 1` (with `n = k + r >= 3`) such that the connected pineapple graph
`pineappleGraph k r` satisfies
`graphRenyiEntropy alpha (pineappleGraph k r) < graphRenyiEntropy alpha (starGraph (k + r))`. -/
theorem pineapple_refutes_open_unit_interval {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ k r : ℕ, 2 ≤ k ∧ 1 ≤ r ∧
      graphRenyiEntropy α (pineappleGraph k r) < graphRenyiEntropy α (starGraph (k + r)) := by
  -- Choose exponent γ = (1/2 + 1/(1 + α)) / 2 in (1/2, 1/(1 + α))
  set γ : ℝ := (1 / 2 + 1 / (1 + α)) / 2
  have h1α : 0 < 1 + α := by linarith
  have hγ_gt_half : 1 / 2 < γ := by
    dsimp [γ]
    have hlt : (1 : ℝ) / 2 < 1 / (1 + α) := by
      rw [div_lt_div_iff₀ two_pos h1α]; linarith
    linarith
  have hγ_lt_inv : γ < 1 / (1 + α) := by
    dsimp [γ]
    have hlt : (1 : ℝ) / 2 < 1 / (1 + α) := by
      rw [div_lt_div_iff₀ two_pos h1α]; linarith
    linarith
  have hγ_pos : 0 < γ := by linarith
  have hγ_lt1 : γ < 1 := by
    have : 1 / (1 + α) < 1 := (div_lt_one h1α).mpr (by linarith)
    linarith
  -- Key positive exponent gap δ = α * (2γ - 1) > 0!
  set δ : ℝ := α * (2 * γ - 1)
  have hδ_pos : 0 < δ := mul_pos hα0 (by linarith)
  -- Pick natural number n sufficiently large so that:
  -- (1) n >= 16, (2) 4 <= n^γ <= n / 2, (3) 3 * 2^(2 + α) * 4^α < n^δ!
  have htend1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ γ)) atTop atTop :=
    (tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
  have htend2 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 - γ))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - γ)).comp tendsto_natCast_atTop_atTop
  have htend3 : Tendsto (fun n : ℕ => ((n : ℝ) ^ δ)) atTop atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      16 ≤ n ∧ (4 : ℝ) ≤ (n : ℝ) ^ γ ∧ (2 : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
      (6 * (16 : ℝ) ^ α) < (n : ℝ) ^ δ := by
    refine (eventually_ge_atTop 16).and ?_
    refine (htend1.eventually (eventually_ge_atTop 4)).and ?_
    refine (htend2.eventually (eventually_ge_atTop 2)).and ?_
    exact htend3.eventually (eventually_gt_atTop (6 * (16 : ℝ) ^ α))
  obtain ⟨n, hn16, hng4, hng_sub, hndelta⟩ := hev.exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set k : ℕ := Nat.floor ((n : ℝ) ^ γ)
  have hk_le_real : (k : ℝ) ≤ (n : ℝ) ^ γ := Nat.floor_le (Real.rpow_nonneg (le_of_lt hn_pos) _)
  have hk_ge_4 : 4 ≤ k := Nat.le_floor hng4
  have hk_gt_half : (n : ℝ) ^ γ / 2 ≤ (k : ℝ) := by
    have h1 : (n : ℝ) ^ γ - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hk_lt_n : k < n := by
    have hprod : (n : ℝ) ^ γ * (n : ℝ) ^ (1 - γ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    have hle_half : (k : ℝ) * 2 ≤ (n : ℝ) := by
      calc (k : ℝ) * 2 ≤ (n : ℝ) ^ γ * (n : ℝ) ^ (1 - γ) :=
            mul_le_mul hk_le_real hng_sub (by norm_num) (Real.rpow_nonneg (le_of_lt hn_pos) _)
        _ = (n : ℝ) := hprod
    have : (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  set r : ℕ := n - k
  have hkr : k + r = n := by omega
  have hk2 : 2 ≤ k := by omega
  have hr1 : 1 ≤ r := by omega
  refine ⟨k, r, hk2, hr1, ?_⟩
  -- Compare power sums: sum (rhoEigPos Pin)^α < sum (rhoEigPos Star)^α!
  have hn0 : 0 < k + r := by omega
  rw [graphRenyiEntropy_eq_pos hn0 α (pineappleGraph k r),
    graphRenyiEntropy_eq_pos hn0 α (starGraph (k + r))]
  have hmPin_pos : (0 : ℝ) < 2 * ((pineappleGraph k r).edgeFinset.card : ℝ) := by
    have := card_edgeFinset_pos_of_connected (by omega) (pineappleGraph k r) (pineappleGraph_connected (by omega))
    positivity
  have hmStar_pos : (0 : ℝ) < 2 * ((starGraph (k + r)).edgeFinset.card : ℝ) := by
    have := card_edgeFinset_pos_of_connected (by omega) (starGraph (k + r)) (starGraph_connected hn0)
    positivity
  have hrhoP : rhoEigPos (pineappleGraph k r) =
      fun i => lapEigPos (pineappleGraph k r) i / (2 * ((pineappleGraph k r).edgeFinset.card : ℝ)) := rfl
  have hrhoS : rhoEigPos (starGraph (k + r)) =
      fun i => lapEigPos (starGraph (k + r)) i / (2 * ((starGraph (k + r)).edgeFinset.card : ℝ)) := rfl
  rw [hrhoP, hrhoS,
    renyiEntropy_eq_scale hα0 (ne_of_lt hα1) hmPin_pos _ (fun i => le_of_lt (lapEig_pos_of_connected _ (pineappleGraph_connected (by omega)) i)),
    renyiEntropy_eq_scale hα0 (ne_of_lt hα1) hmStar_pos _ (fun i => le_of_lt (lapEig_pos_of_connected _ (starGraph_connected hn0) i))]
  -- Bound numerator of Pin above by 3 * n, denominator of Pin below by ((n^(2γ)) / 8)^α!
  have hnumP_le : ∑ i : Fin (k + r - 1), (lapEigPos (pineappleGraph k r) i) ^ α ≤ 3 * (n : ℝ) := by
    rw [sum_rpow_lapEigPos_pineapple hk2 hr1 α, hkr]
    have h1 : (n : ℝ) ^ α ≤ (n : ℝ) := by
      calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (le_of_lt hα1)
        _ = (n : ℝ) := Real.rpow_one _
    have h2 : ((k - 2 : ℕ) : ℝ) * (k : ℝ) ^ α ≤ (n : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_sub : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 2
      have hpow1 : (k : ℝ) * (k : ℝ) ^ α = (k : ℝ) ^ (1 + α) := by
        rw [Real.rpow_add (Nat.cast_pos.mpr (by omega)), Real.rpow_one]
      have hpow2 : (k : ℝ) ^ (1 + α) ≤ ((n : ℝ) ^ γ) ^ (1 + α) :=
        Real.rpow_le_rpow hk_nn hk_le_real (le_of_lt h1α)
      have hpow3 : ((n : ℝ) ^ γ) ^ (1 + α) = (n : ℝ) ^ (γ * (1 + α)) :=
        (Real.rpow_mul (le_of_lt hn_pos) γ (1 + α)).symm
      have hγ1α : γ * (1 + α) ≤ 1 := by
        have := (lt_div_iff₀ h1α).mp hγ_lt_inv
        linarith
      have hpow4 : (n : ℝ) ^ (γ * (1 + α)) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (γ * (1 + α)) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hγ1α
          _ = (n : ℝ) := Real.rpow_one _
      calc ((k - 2 : ℕ) : ℝ) * (k : ℝ) ^ α ≤ (k : ℝ) * (k : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right hk_sub (Real.rpow_nonneg hk_nn α)
        _ = (k : ℝ) ^ (1 + α) := hpow1
        _ ≤ (n : ℝ) := by linarith
    have h3 : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r ≤ n)
    linarith
  have hdenP_ge : (n : ℝ) ^ (2 * γ) / 8 ≤ 2 * ((pineappleGraph k r).edgeFinset.card : ℝ) := by
    have hm_eq : 2 * ((pineappleGraph k r).edgeFinset.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) + 2 * (r : ℝ) := by
      have hnat := pineappleGraph_card_edgeFinset (k := k) (r := r) (by omega)
      have hcast : ((2 * (pineappleGraph k r).edgeFinset.card : ℕ) : ℝ) = ((k * (k - 1) + 2 * r : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [show 1 ≤ k by omega] at hcast
      exact hcast
    rw [hm_eq]
    have hk_ge4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_4
    have h1 : (k : ℝ) ^ 2 / 2 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have h2 : (n : ℝ) ^ (2 * γ) / 4 ≤ (k : ℝ) ^ 2 := by
      have hpow : (n : ℝ) ^ (2 * γ) = ((n : ℝ) ^ γ) ^ 2 := by
        rw [mul_comm, Real.rpow_mul (le_of_lt hn_pos), Real.rpow_two]
      rw [hpow]
      have hsq : ((n : ℝ) ^ γ / 2) ^ 2 ≤ (k : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk_gt_half 2
      linarith
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  -- Bound numerator of Star below by n / 2, denominator of Star above by 2 * n!
  have hnumS_ge : (n : ℝ) / 2 ≤ ∑ i : Fin (k + r - 1), (lapEigPos (starGraph (k + r)) i) ^ α := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (k + r - 1)))]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1)),
        (lapEigPos (starGraph (k + r)) i) ^ α = ((n - 2 : ℕ) : ℝ) := by
      have heq : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k + r - 1)),
          (lapEigPos (starGraph (k + r)) i) ^ α = 1 := by
        intro i hi
        have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hlt : i.1 + 1 ≠ k + r := by have := i.isLt; omega
        unfold lapEigPos; rw [lapEig_starGraph_all (by omega)]
        simp [starSpectrum, hne0, hlt, Real.one_rpow]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have : k + r - 1 - 1 = n - 2 := by omega
      rw [this]
    rw [hrest]
    have h0_nn : 0 ≤ (lapEigPos (starGraph (k + r)) ⟨0, by omega⟩) ^ α :=
      Real.rpow_nonneg (lapEig_nonneg _ _) α
    have hn2_ge : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      linarith
    linarith
  have hdenS_le : 2 * ((starGraph (k + r)).edgeFinset.card : ℝ) ≤ 2 * (n : ℝ) := by
    rw [starGraph_card_edgeFinset hn0, hkr]
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    linarith
  -- Combine into strict ratio inequality!
  have hratio_lt : (∑ i : Fin (k + r - 1), (lapEigPos (pineappleGraph k r) i) ^ α) /
        (2 * ((pineappleGraph k r).edgeFinset.card : ℝ)) ^ α <
      (∑ i : Fin (k + r - 1), (lapEigPos (starGraph (k + r)) i) ^ α) /
        (2 * ((starGraph (k + r)).edgeFinset.card : ℝ)) ^ α := by
    have hP_ub : (∑ i : Fin (k + r - 1), (lapEigPos (pineappleGraph k r) i) ^ α) /
        (2 * ((pineappleGraph k r).edgeFinset.card : ℝ)) ^ α ≤
        (3 * (8 : ℝ) ^ α) * (n : ℝ) ^ (1 - 2 * γ * α) := by
      have hden_pow : ((n : ℝ) ^ (2 * γ) / 8) ^ α ≤ (2 * ((pineappleGraph k r).edgeFinset.card : ℝ)) ^ α :=
        Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _) (by norm_num)) hdenP_ge (le_of_lt hα0)
      have hden_split : ((n : ℝ) ^ (2 * γ) / 8) ^ α = (n : ℝ) ^ (2 * γ * α) / (8 : ℝ) ^ α := by
        rw [Real.div_rpow (Real.rpow_nonneg (le_of_lt hn_pos) _) (by norm_num),
          ← Real.rpow_mul (le_of_lt hn_pos)]
      calc (∑ i : Fin (k + r - 1), (lapEigPos (pineappleGraph k r) i) ^ α) /
              (2 * ((pineappleGraph k r).edgeFinset.card : ℝ)) ^ α
          ≤ (3 * (n : ℝ)) / ((n : ℝ) ^ (2 * γ) / 8) ^ α :=
            div_le_div₀ (by positivity) hnumP_le
              (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hn_pos _) (by norm_num)) α) hden_pow
        _ = (3 * (8 : ℝ) ^ α) * ((n : ℝ) / (n : ℝ) ^ (2 * γ * α)) := by
            rw [hden_split]; field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) α),
              ne_of_gt (Real.rpow_pos_of_pos hn_pos (2 * γ * α))]
        _ = (3 * (8 : ℝ) ^ α) * (n : ℝ) ^ (1 - 2 * γ * α) := by
            congr 1; rw [Real.rpow_sub hn_pos, Real.rpow_one]
    have hS_lb : (1 / (2 * (2 : ℝ) ^ α)) * (n : ℝ) ^ (1 - α) ≤
        (∑ i : Fin (k + r - 1), (lapEigPos (starGraph (k + r)) i) ^ α) /
          (2 * ((starGraph (k + r)).edgeFinset.card : ℝ)) ^ α := by
      have hden_pow : (2 * ((starGraph (k + r)).edgeFinset.card : ℝ)) ^ α ≤ (2 * (n : ℝ)) ^ α :=
        Real.rpow_le_rpow (le_of_lt hmStar_pos) hdenS_le (le_of_lt hα0)
      have hden_split : (2 * (n : ℝ)) ^ α = (2 : ℝ) ^ α * (n : ℝ) ^ α :=
        Real.mul_rpow (by norm_num) (le_of_lt hn_pos)
      calc (1 / (2 * (2 : ℝ) ^ α)) * (n : ℝ) ^ (1 - α)
          = ((n : ℝ) / 2) / ((2 : ℝ) ^ α * (n : ℝ) ^ α) := by
            rw [Real.rpow_sub hn_pos, Real.rpow_one]
            field_simp [ne_of_gt (Real.rpow_pos_of_pos two_pos α), ne_of_gt (Real.rpow_pos_of_pos hn_pos α)]
        _ = ((n : ℝ) / 2) / (2 * (n : ℝ)) ^ α := by rw [hden_split]
        _ ≤ (∑ i : Fin (k + r - 1), (lapEigPos (starGraph (k + r)) i) ^ α) /
              (2 * ((starGraph (k + r)).edgeFinset.card : ℝ)) ^ α :=
            div_le_div₀ (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (lapEig_nonneg _ _) α)
              hnumS_ge (Real.rpow_pos_of_pos hmStar_pos α) hden_pow
    -- Show (3 * 8^α) * n^(1 - 2γα) < (1 / (2 * 2^α)) * n^(1 - α), equivalent to 6 * 16^α < n^δ!
    have hmid : (3 * (8 : ℝ) ^ α) * (n : ℝ) ^ (1 - 2 * γ * α) <
        (1 / (2 * (2 : ℝ) ^ α)) * (n : ℝ) ^ (1 - α) := by
      have hpow_split : (n : ℝ) ^ (1 - α) = (n : ℝ) ^ (1 - 2 * γ * α) * (n : ℝ) ^ δ := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp [δ]; ring
      rw [hpow_split]
      have hconst : (3 * (8 : ℝ) ^ α) * (2 * (2 : ℝ) ^ α) = 6 * (16 : ℝ) ^ α := by
        have h16 : (8 : ℝ) ^ α * (2 : ℝ) ^ α = (16 : ℝ) ^ α := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        calc (3 * (8 : ℝ) ^ α) * (2 * (2 : ℝ) ^ α)
            = 6 * ((8 : ℝ) ^ α * (2 : ℝ) ^ α) := by ring
          _ = 6 * (16 : ℝ) ^ α := by rw [h16]
      have h2pos : 0 < 2 * (2 : ℝ) ^ α := mul_pos two_pos (Real.rpow_pos_of_pos two_pos α)
      have h1 : 3 * (8 : ℝ) ^ α < (1 / (2 * (2 : ℝ) ^ α)) * (n : ℝ) ^ δ := by
        rw [one_div_mul_eq_div, lt_div_iff₀ h2pos, hconst]
        exact hndelta
      have hnp : 0 < (n : ℝ) ^ (1 - 2 * γ * α) := Real.rpow_pos_of_pos hn_pos _
      calc (3 * (8 : ℝ) ^ α) * (n : ℝ) ^ (1 - 2 * γ * α)
          < ((1 / (2 * (2 : ℝ) ^ α)) * (n : ℝ) ^ δ) * (n : ℝ) ^ (1 - 2 * γ * α) :=
            mul_lt_mul_of_pos_right h1 hnp
        _ = (1 / (2 * (2 : ℝ) ^ α)) * ((n : ℝ) ^ (1 - 2 * γ * α) * (n : ℝ) ^ δ) := by ring
    linarith
  have hpos_lhs : 0 < (∑ i : Fin (k + r - 1), (lapEigPos (pineappleGraph k r) i) ^ α) /
      (2 * ((pineappleGraph k r).edgeFinset.card : ℝ)) ^ α :=
    div_pos (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos
      (lapEig_pos_of_connected _ (pineappleGraph_connected (by omega)) i) α)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (Real.rpow_pos_of_pos hmPin_pos α)
  exact mul_lt_mul_of_pos_left (log2_lt_log2 hpos_lhs hratio_lt) (div_pos one_pos (by linarith))

end DairykoEntropy
