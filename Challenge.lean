module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Exact Maximum Nakamura Numbers by Player Types

Challenge interface for the complete disproof of Conjecture 1 of Josep Freixas and Sascha Kurz
(*Social Choice and Welfare* 52(4), 2019, 607-634; `arXiv:1711.06611v3`), exact determination of
`NakT(n, t) = NakC(n, t) = n - r(t)` for weighted and complete simple games, the `ν = n - 2`
threshold `t ≤ 7` and first strict separation at `t = 7`, and the Dedekind / double-logarithmic
bounds for general simple games from [Zenodo DOI 10.5281/zenodo.25063293](https://doi.org/10.5281/zenodo.25063293).
-/

@[expose] public section

namespace FreixasKurzNakamura

open Finset

/-- A simple game on `n` players (`Fin n`): a monotone family of winning coalitions
excluding `∅` and containing `Finset.univ`. -/
structure SimpleGame (n : ℕ) where
  wins : Finset (Fin n) → Prop
  empty_not_wins : ¬ wins ∅
  univ_wins : wins Finset.univ
  mono : ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → wins S → wins T

namespace SimpleGame

variable {n : ℕ} (G : SimpleGame n)

/-- Vetoer-free: no player belongs to every winning coalition. -/
def IsVetoerFree : Prop :=
  ∀ i : Fin n, ¬ (∀ S : Finset (Fin n), G.wins S → i ∈ S)

/-- Null-player-free (dummy-free): every player is pivotal for some coalition. -/
def IsNullFree : Prop :=
  ∀ i : Fin n, ∃ S : Finset (Fin n), i ∉ S ∧ ¬ G.wins S ∧ G.wins (insert i S)

/-- Desirability preorder `i ⊒ j`: swapping `j` for `i` preserves winning. -/
def Desirable (i j : Fin n) : Prop :=
  ∀ S : Finset (Fin n), i ∉ S → j ∉ S → G.wins (insert j S) → G.wins (insert i S)

lemma desirable_refl (i : Fin n) : G.Desirable i i :=
  fun _ _ _ h => h

lemma desirable_trans {i j k : Fin n} (hij : G.Desirable i j) (hjk : G.Desirable j k) :
    G.Desirable i k := by
  intro S hiS hkS hwin
  by_cases hik : i = k
  · subst hik; exact hwin
  by_cases hji : j = i
  · subst hji; exact hjk S hiS hkS hwin
  by_cases hjk_eq : j = k
  · subst hjk_eq; exact hij S hiS hkS hwin
  by_cases hjS : j ∈ S
  · let T := S.erase j
    have hiT : i ∉ T := fun h => hiS (Finset.mem_of_mem_erase h)
    have hjT : j ∉ T := Finset.notMem_erase j S
    have hkT : k ∉ T := fun h => hkS (Finset.mem_of_mem_erase h)
    have hST : insert j T = S := Finset.insert_erase hjS
    have h1 : G.wins (insert j (insert k T)) := by
      rwa [Finset.insert_comm, hST]
    have h2 : G.wins (insert i (insert k T)) := by
      refine hij (insert k T) ?_ ?_ h1
      · simp [hik, hiT]
      · simp [hjk_eq, hjT]
    have h3 : G.wins (insert k (insert i T)) := by rwa [Finset.insert_comm]
    have h4 : G.wins (insert j (insert i T)) := by
      refine hjk (insert i T) ?_ ?_ h3
      · simp [hji, hjT]
      · simp [Ne.symm hik, hkT]
    rwa [Finset.insert_comm, hST] at h4
  · exact hij S hiS hjS (hjk S hjS hkS hwin)

/-- Desirability equivalence `i □ j` (`i ⊒ j ∧ j ⊒ i`). -/
def DesirEquiv (i j : Fin n) : Prop :=
  G.Desirable i j ∧ G.Desirable j i

/-- Canonical setoid on `Fin n` induced by desirability equivalence. -/
def desirSetoid : Setoid (Fin n) where
  r := G.DesirEquiv
  iseqv :=
    ⟨fun i => ⟨G.desirable_refl i, G.desirable_refl i⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h1 h2 => ⟨G.desirable_trans h1.1 h2.1, G.desirable_trans h2.2 h1.2⟩⟩

/-- Exact number `t` of player equivalence classes (types). -/
noncomputable def numTypes : ℕ :=
  Nat.card (Quotient G.desirSetoid)

/-- Complete simple game (`G ∈ C`): desirability `⊒` is a total preorder. -/
def IsComplete : Prop :=
  ∀ i j : Fin n, G.Desirable i j ∨ G.Desirable j i

/-- Weighted voting game (`G ∈ T`): exact real-valued threshold representation `[q; w_1, ..., w_n]`
with `q > 0` and `w_i ≥ 0`, matching Definition 2.1 with zero integrality loophole. -/
def IsWeighted : Prop :=
  ∃ (q : ℝ) (w : Fin n → ℝ), 0 < q ∧ (∀ i, 0 ≤ w i) ∧
    ∀ S : Finset (Fin n), G.wins S ↔ q ≤ ∑ i ∈ S, w i

/-- Nakamura number `ν(N, W) ∈ ℕ∞`: minimum `k` such that `k` winning coalitions have empty
intersection (`⊤` when a vetoer exists). -/
noncomputable def nakamuraNum : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ f : Fin k → Finset (Fin n),
    (∀ j, G.wins (f j)) ∧ ∀ x : Fin n, ∃ j, x ∉ f j), (k : ℕ∞)

end SimpleGame

/-- Integer threshold function `r(t) = min {r : ℕ | t ≤ 2^r + r}`. -/
noncomputable def nakThreshold (t : ℕ) : ℕ :=
  Nat.find (⟨t, Nat.le_add_left t (2 ^ t)⟩ : ∃ r : ℕ, t ≤ 2 ^ r + r)

/-- Exact `k`-th Dedekind number `D(k)`: number of downward-closed families in `2^(Fin k)`. -/
noncomputable def dedekindNum (k : ℕ) : ℕ :=
  by classical exact
    (Finset.univ.filter fun F : Finset (Finset (Fin k)) =>
      ∀ ⦃A B : Finset (Fin k)⦄, B ⊆ A → A ∈ F → B ∈ F).card

end FreixasKurzNakamura

open FreixasKurzNakamura

set_option warn.sorry false

/-- Exponential disproof of Conjecture 1 of Freixas and Kurz (2019): for every `t ≥ 5` and
`n ≥ t`, there exists a vetoer-free, null-player-free weighted voting game on `n` players with
`t` types whose Nakamura number strictly exceeds `n - t + 2`. -/
theorem freixas_kurz_disproof_conjecture1 (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    ∃ G : SimpleGame n,
      G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      ((n - t + 2 : ℕ) : ℕ∞) < G.nakamuraNum := by sorry

/-- Theorem 1.1: Exact determination `NakT(n, t) = NakC(n, t) = n - nakThreshold t` for every
`t ≥ 5` and `n ≥ t` (matching upper bound over all complete games and weighted attainment). -/
theorem freixas_kurz_exact_weighted_and_complete (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    (∀ G : SimpleGame n, G.IsComplete → G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - nakThreshold t : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - nakThreshold t : ℕ) : ℕ∞)) := by sorry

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
        G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞))) := by sorry

/-- Theorem 1.3(a): Universal Dedekind upper bound `G.numTypes ≤ dedekindNum (2 * r) - 1 + 2 * r`
for every vetoer-free simple game on `n ≥ 2` players with `ν = n - r` (`r ≤ n`). -/
theorem freixas_kurz_dedekind_upper_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    G.numTypes ≤ dedekindNum (2 * r) - 1 + 2 * r := by sorry

/-- Theorem 1.3(c): Double-logarithmic asymptotic bounds `Θ(log₂ log₂ t)` on the optimal Nakamura
deficit `r` for general vetoer-free simple games for every `t ≥ 16` and `n ≥ t`. -/
theorem freixas_kurz_double_log_bounds (n t : ℕ) (ht : 16 ≤ t) (hnt : t ≤ n)
    (r : ℕ) (hopt_ub : ∀ G : SimpleGame n, G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - r : ℕ) : ℕ∞))
    (hopt_ach : ∃ G : SimpleGame n, G.IsVetoerFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 t) - 1 / 2 < (r : ℝ) ∧
    (r : ℝ) ≤ (Nat.ceil (Real.logb 2 (Real.logb 2 t) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 t))) + 2 : ℕ) := by sorry
