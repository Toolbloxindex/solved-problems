module

public import AyyerGlauber

/-!
# The exact stationary denominator of the disordered asymmetric Glauber chain

This module proves the three theorems matching `Challenge.lean`, backed by the complete
`AyyerGlauber` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25023319).
-/

@[expose] public section

open AyyerGlauber

/-- Existence and uniqueness of the normalized rational stationary distribution `v_L`
over `Frac(ℤ[α_1, ..., α_L, β_1, ..., β_L])` for every chain length `L`. -/
theorem ayyer_stationary_dist_exists_unique (L : ℕ) :
    ∃! v : Config L → RateField L,
      (generatorMatrix L).mulVec v = 0 ∧ ∑ η : Config L, v η = 1 :=
  stationaryDist_exists_unique L

/-- Theorem 1 (Ayyer's Conjecture 1, J. Stat. Mech. 2011 P02034, Sec. 6, Eq. 26):
for every chain length `L ≥ 1`, the stationary distribution `v_L` admits a unique globally
primitive integer polynomial stationary weight vector `w_L ∈ ℤ[α, β]^{Config L}` whose sum
and exact least common polynomial denominator is `Z_L = partitionPoly L`. -/
theorem ayyer_conjecture_1_partition_function (L : ℕ) (hL : 1 ≤ L) :
    ∃ v : Config L → RateField L, ∃ w : Config L → RatePoly L,
      (generatorMatrix L).mulVec v = 0 ∧
      (∑ η : Config L, v η = 1) ∧
      (generatorMatrixPoly L).mulVec w = 0 ∧
      (∑ η : Config L, w η = partitionPoly L) ∧
      (∀ η : Config L,
        algebraMap (RatePoly L) (RateField L) (w η) =
          algebraMap (RatePoly L) (RateField L) (partitionPoly L) * v η) ∧
      (∀ d : RatePoly L, (∀ η : Config L, d ∣ w η) → IsUnit d) ∧
      (∀ D : RatePoly L,
        (∀ η : Config L, ∃ N : RatePoly L,
          algebraMap (RatePoly L) (RateField L) D * v η =
            algebraMap (RatePoly L) (RateField L) N) →
        partitionPoly L ∣ D) ∧
      (∀ w' : Config L → RatePoly L,
        (generatorMatrixPoly L).mulVec w' = 0 →
        (∀ d : RatePoly L, (∀ η : Config L, d ∣ w' η) → IsUnit d) →
        (0 < evalReal L (fun _ => 1) (fun _ => 1) (∑ η : Config L, w' η)) →
        w' = w ∧ ∑ η : Config L, w' η = partitionPoly L) := by
  obtain ⟨hstat, hsum, hmul, hprim, hlcd, huniq, _⟩ := theorem_1_ayyer_conjecture_1 L hL
  exact ⟨stationaryDist L, stationaryWeightsInt L,
    stationaryDist_mulVec L, stationaryDist_sum L, hstat, hsum, hmul, hprim, hlcd, huniq⟩

/-- Closed-form real evaluation and strict positivity of `Z_L(α, β)` on strictly positive
disordered rates `α_i, β_i > 0`. -/
theorem ayyer_partition_poly_eval_pos (L : ℕ) (α β : Fin L → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    evalReal L α β (partitionPoly L) =
      (∏ i : Fin L, (α i + β i)) *
        ∏ p ∈ pairFinset L, (α p.1 + β p.1 + α p.2 + β p.2) ∧
    0 < evalReal L α β (partitionPoly L) :=
  ⟨evalReal_partitionPoly L α β, evalReal_partitionPoly_pos L α β hα hβ⟩

#print axioms ayyer_stationary_dist_exists_unique
#print axioms ayyer_conjecture_1_partition_function
#print axioms ayyer_partition_poly_eval_pos
