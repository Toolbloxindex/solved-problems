module

public import FreixasKurzNakamura

/-!
# Exact Maximum Nakamura Numbers by Player Types

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.25063293,
delegating to the `FreixasKurzNakamura` library.
-/

@[expose] public section

open FreixasKurzNakamura

/-- Exponential disproof of Conjecture 1 of Freixas and Kurz (2019): for every `t ≥ 5` and
`n ≥ t`, there exists a vetoer-free, null-player-free weighted voting game on `n` players with
`t` types whose Nakamura number strictly exceeds `n - t + 2`. -/
theorem freixas_kurz_disproof_conjecture1 (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    ∃ G : SimpleGame n,
      G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      ((n - t + 2 : ℕ) : ℕ∞) < G.nakamuraNum :=
  disproof_conjecture1 n t ht hnt

/-- Theorem 1.1: Exact determination `NakT(n, t) = NakC(n, t) = n - nakThreshold t` for every
`t ≥ 5` and `n ≥ t` (matching upper bound over all complete games and weighted attainment). -/
theorem freixas_kurz_exact_weighted_and_complete (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    (∀ G : SimpleGame n, G.IsComplete → G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - nakThreshold t : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - nakThreshold t : ℕ) : ℕ∞)) :=
  theorem1_1c_exact_weighted_and_complete n t ht hnt

/-- Theorem 1.2(a) & 1.2(c): Every vetoer-free simple game with `ν = n - 2` (`n ≥ 4`) has at most
`7` player types, yielding the first strict separation `NakC(n, 7) ≤ n - 3 < n - 2 = NakS(n, 7)`
between complete and general simple games for all `n ≥ 7`. -/
theorem freixas_kurz_nu_n_minus_2_and_separation_t7 :
    (∀ {n : ℕ}, 4 ≤ n → ∀ G : SimpleGame n, G.IsVetoerFree →
      G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞) → G.numTypes ≤ 7) ∧
    (∀ n : ℕ, 7 ≤ n →
      (∀ G : SimpleGame n, G.IsComplete → G.IsVetoerFree → G.numTypes = 7 →
        G.nakamuraNum ≤ ((n - 3 : ℕ) : ℕ∞)) ∧
      (∃ G : SimpleGame n, G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 7 ∧
        G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞))) :=
  ⟨fun hn G hvf hnak => theorem1_2a_nu_n_minus_2_bound hn G hvf hnak,
   fun n hn => theorem1_2c_first_separation_t7 n hn⟩

/-- Theorem 1.3(a): Universal Dedekind upper bound `G.numTypes ≤ dedekindNum (2 * r) - 1 + 2 * r`
for every vetoer-free simple game on `n ≥ 2` players with `ν = n - r` (`r ≤ n`). -/
theorem freixas_kurz_dedekind_upper_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    G.numTypes ≤ dedekindNum (2 * r) - 1 + 2 * r :=
  theorem1_3a_dedekind_upper_bound hn hr G hvf hnak

/-- Theorem 1.3(c): Double-logarithmic asymptotic bounds `Θ(log₂ log₂ t)` on the optimal Nakamura
deficit `r` for general vetoer-free simple games for every `t ≥ 16` and `n ≥ t`. -/
theorem freixas_kurz_double_log_bounds (n t : ℕ) (ht : 16 ≤ t) (hnt : t ≤ n)
    (r : ℕ) (hopt_ub : ∀ G : SimpleGame n, G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - r : ℕ) : ℕ∞))
    (hopt_ach : ∃ G : SimpleGame n, G.IsVetoerFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 t) - 1 / 2 < (r : ℝ) ∧
    (r : ℝ) ≤ (Nat.ceil (Real.logb 2 (Real.logb 2 t) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 t))) + 2 : ℕ) :=
  theorem1_3c_double_log_bounds n t ht hnt r hopt_ub hopt_ach

#print axioms freixas_kurz_disproof_conjecture1
#print axioms freixas_kurz_exact_weighted_and_complete
#print axioms freixas_kurz_nu_n_minus_2_and_separation_t7
#print axioms freixas_kurz_dedekind_upper_bound
#print axioms freixas_kurz_double_log_bounds
