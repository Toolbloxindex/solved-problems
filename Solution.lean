module

public import EvoMoranAsymptotics

/-!
# Fixation and time in the birth-death Moran process

The proof library supplies the model and the finite graph constructions.
The statements below expose the quantifiers over fitness, order and graph family.
-/

@[expose] public section

section
open EvoMoranAsymptotics Real Filter
open scoped Classical

/-- The minimum over all connected graphs has the stated scale up to fitness-dependent factors. -/
theorem sharp_min_fixation_asymptotics {r : ℝ} (hr : 1 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      c * sharpScale n r ≤ p_min n r ∧ p_min n r ≤ C * sharpScale n r := by
  exact EvoMoranAsymptotics.sharp_min_fixation_asymptotics hr

/-- One graph sequence suppresses every fixed advantageous fitness, with a quantitative rate. -/
theorem universal_suppression_exists :
    ∃ G : ∀ n, Graph n, (∀ n, 2 ≤ n → (G n).Connected) ∧ ∀ r : ℝ, 1 < r →
      Tendsto (fun n : ℕ => log (n * rho (G n) r) / log n) atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, log (n * rho (G n) r) ≤ 64 * √(log n * log (log n)) := by
  exact ⟨universalGraph, fun _ hn => universal_connected hn,
    fun _ hr => ⟨universal_suppression hr, universal_rate hr⟩⟩

/-- The larger endpoint term more than compensates for clipping the logarithmic profile. -/
theorem two_fitness_separation {r R : ℝ} (hr : 1 < r) (hR : r < R) : I r < I₂ r R := by
  exact EvoMoranAsymptotics.two_fitness_separation hr hR

/-- Uniform dichotomy over all connected graphs and its consequence for sequences
attaining the optimal leading constant at the smaller fitness. -/
theorem two_fitness_rigidity {r R : ℝ} (hr : 1 < r) (hR : r < R) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, G.Connected →
      exp ((2 * √(I r) + δ) * √(log n)) ≤ n * rho G r ∨ (n : ℝ)^δ ≤ n * rho G R) ∧
    (∀ F : ∀ n, Graph n, (∀ᶠ n in atTop, (F n).Connected) →
      Tendsto (fun n : ℕ => log (n * rho (F n) r) / √(log n)) atTop (nhds (2 * √(I r))) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ)^δ ≤ n * rho (F n) R) := by
  exact ⟨EvoMoranAsymptotics.two_fitness_rigidity hr hR, optimal_forces_polynomial hr hR⟩

/-- A lower bound on fixation probability gives explicit time bounds using actual extinction. -/
theorem strong_amplification_lower {n : ℕ} {G : Graph n} {r c : ℝ}
    (h : Valid G) (hr : 1 < r) (hc : 0 < c) (hq : c ≤ rho G r) (hn : 4 ≤ n * c ^ 2) :
    let scale := (n : ℝ) * log n / extinction G r ^ 2
    0 < extinction G r ∧
    (1 / (2 * r * slowConstant r)) * scale ≤ fixTime G r ∧
    (c / (2 * r * slowConstant r)) * scale ≤ absTime G r := by
  exact ⟨extinction_pos h (zero_lt_one.trans hr), amplifier_lower h hr hc hq hn⟩

/-- One family attains both time bounds. The edge constants are absolute. -/
theorem strong_amplification_matching :
    ∃ G : ℕ → ∀ n, Graph n, ∀ r : ℝ, 1 < r →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ B₀ : ℕ, 512 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
        ∀ n : ℕ, B^2 * (B + 3) ≤ n →
          let H := G B n
          let ε := extinction H r
          let L := (n : ℝ) * log n / ε^2
          Valid H ∧ (c / B ≤ ε ∧ ε ≤ C / B) ∧
          (c^3 * L ≤ absTime H r ∧ absTime H r ≤ C^3 * L) ∧
          (c^3 * L ≤ fixTime H r ∧ fixTime H r ≤ C^3 * L) ∧
          n * B ≤ 52224 * H.edgeFinset.card ∧ H.edgeFinset.card ≤ 103 * (n * B) := by
  refine ⟨Amplifier.network, fun r hr => ?_⟩
  obtain ⟨c, C, hc, hC, B₀, bounds⟩ := strong_amplification_tradeoff hr
  refine ⟨c, C, hc, hC, max 512 B₀, le_max_left _ _, ?_⟩
  intro B hB n hn
  obtain ⟨h, he, ha, hf⟩ := bounds B ((le_max_right _ _).trans hB) n hn
  exact ⟨h, he, ha, hf, Amplifier.network_edges ((le_max_left _ _).trans hB) hn⟩

end

#print axioms sharp_min_fixation_asymptotics
#print axioms universal_suppression_exists
#print axioms two_fitness_separation
#print axioms two_fitness_rigidity
#print axioms strong_amplification_lower
#print axioms strong_amplification_matching
