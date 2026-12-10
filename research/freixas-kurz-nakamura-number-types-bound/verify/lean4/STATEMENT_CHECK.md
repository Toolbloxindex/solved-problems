# Statement Check: Freixas and Kurz (Social Choice and Welfare 52(4), 2019) Conjecture 1

Target: Conjecture 1 of Josep Freixas and Sascha Kurz (*Social Choice and Welfare* 52(4), 607-634, 2019; `arXiv:1711.06611v3`), predicting `NakT(n, t) = n - t + 2` (equivalently `ν(N, W) ≤ n - t + 2` for vetoer-free weighted voting games on `n` players with `t` types), together with exact determination across weighted (`T`), complete (`C`), and general simple games (`S`).

## Verbatim Lean 4 Declarations (`FreixasKurzNakamura`, standard axioms only)

```lean
structure SimpleGame (n : ℕ) where
  wins : Finset (Fin n) → Prop
  empty_not_wins : ¬ wins ∅
  univ_wins : wins Finset.univ
  mono : ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → wins S → wins T
def IsVetoerFree (G : SimpleGame n) : Prop := ∀ i : Fin n, ¬ (∀ S, G.wins S → i ∈ S)
def IsNullFree (G : SimpleGame n) : Prop := ∀ i : Fin n, ∃ S, i ∉ S ∧ ¬ G.wins S ∧ G.wins (insert i S)
def Desirable (G : SimpleGame n) (i j : Fin n) : Prop := ∀ S, i ∉ S → j ∉ S → G.wins (insert j S) → G.wins (insert i S)
noncomputable def numTypes (G : SimpleGame n) : ℕ := Nat.card (Quotient G.desirSetoid)
def IsComplete (G : SimpleGame n) : Prop := ∀ i j : Fin n, G.Desirable i j ∨ G.Desirable j i
def IsWeighted (G : SimpleGame n) : Prop :=
  ∃ (q : ℝ) (w : Fin n → ℝ), 0 < q ∧ (∀ i, 0 ≤ w i) ∧ ∀ S, G.wins S ↔ q ≤ ∑ i ∈ S, w i
noncomputable def nakamuraNum (G : SimpleGame n) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ f : Fin k → Finset (Fin n), (∀ j, G.wins (f j)) ∧ ∀ x, ∃ j, x ∉ f j), (k : ℕ∞)
noncomputable def nakThreshold (t : ℕ) : ℕ := Nat.find (⟨t, Nat.le_add_left t (2 ^ t)⟩ : ∃ r, t ≤ 2 ^ r + r)
noncomputable def dedekindNum (k : ℕ) : ℕ :=
  by classical exact (Finset.univ.filter fun F : Finset (Finset (Fin k)) => ∀ ⦃A B⦄, B ⊆ A → A ∈ F → B ∈ F).card

theorem disproof_conjecture1 (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    ∃ G : SimpleGame n, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧ ((n - t + 2 : ℕ) : ℕ∞) < G.nakamuraNum
theorem theorem1_1a_complete_upper_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (G : SimpleGame n) (hc : G.IsComplete) (hvf : G.IsVetoerFree) (hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    G.numTypes ≤ 2 ^ r + r
theorem theorem1_1c_exact_weighted_and_complete (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    (∀ G : SimpleGame n, G.IsComplete → G.IsVetoerFree → G.numTypes = t → G.nakamuraNum ≤ ((n - nakThreshold t : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧ G.nakamuraNum = ((n - nakThreshold t : ℕ) : ℕ∞))
theorem prop4_3_no_small_complete (n t : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hnt : n ≤ t) :
    ¬ ∃ G : SimpleGame n, G.IsComplete ∧ G.IsVetoerFree ∧ G.numTypes = t
theorem theorem1_2a_nu_n_minus_2_bound {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGame n) (hvf : G.IsVetoerFree) (hnak : G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞)) : G.numTypes ≤ 7
theorem theorem1_2c_first_separation_t7 (n : ℕ) (hn : 7 ≤ n) :
    (∀ G : SimpleGame n, G.IsComplete → G.IsVetoerFree → G.numTypes = 7 → G.nakamuraNum ≤ ((n - 3 : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 7 ∧ G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞))
theorem theorem1_3a_dedekind_upper_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (G : SimpleGame n) (hvf : G.IsVetoerFree) (hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    G.numTypes ≤ dedekindNum (2 * r) - 1 + 2 * r
theorem theorem1_3c_double_log_bounds (n t : ℕ) (ht : 16 ≤ t) (hnt : t ≤ n) (r : ℕ)
    (hopt_ub : ∀ G : SimpleGame n, G.IsVetoerFree → G.numTypes = t → G.nakamuraNum ≤ ((n - r : ℕ) : ℕ∞))
    (hopt_ach : ∃ G : SimpleGame n, G.IsVetoerFree ∧ G.numTypes = t ∧ G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 t) - 1 / 2 < (r : ℝ) ∧
    (r : ℝ) ≤ (Nat.ceil (Real.logb 2 (Real.logb 2 t) + Real.logb 2 (Real.logb 2 (Real.logb 2 t))) + 2 : ℕ)
```

## Fidelity Map to Published Conjecture & Manuscript

- **Exact textbook objects:** `SimpleGame n`, `IsVetoerFree`, `IsNullFree`, `Desirable`, `numTypes`, `IsComplete`, `IsWeighted` (over `ℝ` with `q > 0, w ≥ 0`), and `nakamuraNum` match Freixas & Kurz (2019) verbatim; `lemma2_1_bin_packing` and `lemma2_2_desirable_iff_omissible` formalize the bin-packing and complement-omissibility reductions.
- **Exponential disproof & exact weighted/complete formula (Theorem 1.1 & Prop. 4.3):** `disproof_conjecture1` and `theorem1_1b_binary_weight_family` refute Conjecture 1 for every `t ≥ 5, n ≥ t` via `W(n, t)` with `ν = n - r(t)` (`r(t) = min{r : 2^r + r ≥ t}`), `theorem1_1a_complete_upper_bound` proves `t ≤ 2^r + r` for all complete games, `theorem1_1c_exact_weighted_and_complete` proves `NakT(n, t) = NakC(n, t) = n - r(t)`, and `prop4_3_no_small_complete` certifies the `n ≤ t ≤ 4` boundary.
- **General simple games & Dedekind law (Theorems 1.2 & 1.3):** `theorem1_2a_nu_n_minus_2_bound` proves `ν = n - 2 → t ≤ 7` via Hall's Marriage Theorem and `SimpleGraph.tutte`, yielding exact `NakS(n, t)` for `5 ≤ t ≤ 22` (`theorem1_2b_exact_NakS_5_6`, `theorem1_2d_exact_NakS_8_to_22`), the first strict separation at `t = 7` (`theorem1_2c_first_separation_t7`), `theorem1_3a_dedekind_upper_bound` (`t ≤ D(2r) - 1 + 2r`), `theorem1_3b_dedekind_family` (`G_S(n, t, r)`), and `theorem1_3c_double_log_bounds` (`Θ(log₂ log₂ t)` for `t ≥ 16`).
- **Non-vacuity controls:** `control_prop6_t1..t4_n5`, `control_conjecture1_disproof_witnesses` (`W(5,5), W(6,6), W(7,7)`), `control_first_separation_t7` (`G_S(7,7,2)`), and `control_noncomplete_n4_t4` (`P_4`) instantiate every regime concretely.
