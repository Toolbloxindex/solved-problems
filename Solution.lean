module

public import ConradiErk

/-!
# The Minimally Bistable ERK Network Has at Most Three Positive Steady States per Compatibility Class

Complete proofs of the five exported results from
[Zenodo DOI 10.5281/zenodo.25002165](https://doi.org/10.5281/zenodo.25002165),
delegating to the `ConradiErk` library.
-/

@[expose] public section

open ConradiErk

/-- **Theorem 1 (Upper Bound, Conjecture 6.2 of Conradi, Obatake, Shiu, and Tang 2021):**
Every stoichiometric compatibility class `(S, E, F)` of the minimally bistable ERK subnetwork
has at most 3 distinct positive steady states. -/
theorem conradi_erk_conj_6_2_upper_bound {R : ErkRates} (h : R.IsMinimal) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3 :=
  ConradiErk.conradi_erk_conj_6_2_upper_bound h S E F

/-- **Theorem 1 (Attainment, Conjecture 6.2 Sharpness):**
The minimally bistable ERK subnetwork with exact rational rates `minimalWitnessRates` and
totals `(S, E, F) = (46, 13, 13)` satisfies `IsMinimal`, admits 3 pairwise distinct positive
steady states, and has exact cardinality `3`. -/
theorem conradi_erk_conj_6_2_attained :
    minimalWitnessRates.IsMinimal ∧
    let X := erkPosSteadyStates minimalWitnessRates 46 13 13
    (∃ x₁ x₂ x₃ : Fin 12 → ℝ, x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    X.Finite ∧ X.ncard = 3 :=
  ⟨ConradiErk.minimalWitnessRates_isMinimal, ConradiErk.conradi_erk_conj_6_2_attained⟩

/-- **Theorem 2 (Full ERK Network Upper Bound `7 -> 5`):**
Every stoichiometric compatibility class `(S, E, F)` of the full 18-rate ERK network has at
most 5 distinct positive steady states. -/
theorem full_erk_at_most_five {R : ErkRates} (h : R.IsFull) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 5 :=
  ConradiErk.full_erk_at_most_five h S E F

/-- **Theorem 2 (`k_on = 0` and `l_on = 0` Sharp Three-Steady-State Bound, Conjecture 5.10):**
Every stoichiometric compatibility class of the full ERK network with `k_on = 0` or `l_on = 0`
has at most 3 distinct positive steady states, and there exist 17-positive-rate `k_on = 0`
parameters attaining 3 distinct positive steady states at `(S, E, F) = (46, 13, 13)`. -/
theorem full_erk_no_kon_sharp_three :
    (∀ {R : ErkRates}, R.IsFullNoKon → ∀ S E F : ℝ,
      let X := erkPosSteadyStates R S E F
      X.Finite ∧ X.ncard ≤ 3) ∧
    (∀ {R : ErkRates}, R.IsFullNoLon → ∀ S E F : ℝ,
      let X := erkPosSteadyStates R S E F
      X.Finite ∧ X.ncard ≤ 3) ∧
    (∃ R : ErkRates, R.IsFullNoKon ∧
      let X := erkPosSteadyStates R 46 13 13
      (∃ x₁ x₂ x₃ : Fin 12 → ℝ, x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
      X.Finite ∧ X.ncard = 3) :=
  ⟨fun h S E F => ConradiErk.full_erk_no_kon_at_most_three h S E F,
   fun h S E F => ConradiErk.full_erk_no_lon_at_most_three h S E F,
   ⟨ConradiErk.fullNoKonWitnessRates, ConradiErk.fullNoKonWitnessRates_isFullNoKon,
     ConradiErk.full_erk_no_kon_attained⟩⟩

/-- **Theorem 2 (Unconditional Literal-Jacobian Exponential Stability Bound):**
`erkJacobian R x` is the literal Fréchet derivative of `erkVectorField R` at every `x`,
and every stoichiometric compatibility class of the minimally bistable ERK subnetwork and
of the full ERK network with `k_on = 0` or `l_on = 0` has at most 2 exponentially stable
positive steady states. -/
theorem erk_at_most_two_exp_stable :
    (∀ (R : ErkRates) (x : Fin 12 → ℝ),
      HasFDerivAt (erkVectorField R)
        (Matrix.toLin' (erkJacobian R x)).toContinuousLinearMap x) ∧
    (∀ {R : ErkRates}, R.IsMinimal → ∀ S E F : ℝ,
      let X_stab := erkExpStableSteadyStates R S E F
      X_stab.Finite ∧ X_stab.ncard ≤ 2) ∧
    (∀ {R : ErkRates}, R.IsFullNoLon → ∀ S E F : ℝ,
      let X_stab := erkExpStableSteadyStates R S E F
      X_stab.Finite ∧ X_stab.ncard ≤ 2) ∧
    (∀ {R : ErkRates}, R.IsFullNoKon → ∀ S E F : ℝ,
      let X_stab := erkExpStableSteadyStates R S E F
      X_stab.Finite ∧ X_stab.ncard ≤ 2) :=
  ⟨ConradiErk.hasFDerivAt_erkVectorField,
   fun h S E F => ConradiErk.minimal_erk_at_most_two_stable h S E F,
   fun h S E F => ConradiErk.full_erk_no_lon_at_most_two_stable h S E F,
   fun h S E F => ConradiErk.full_erk_no_kon_at_most_two_stable h S E F⟩

#print axioms conradi_erk_conj_6_2_upper_bound
#print axioms conradi_erk_conj_6_2_attained
#print axioms full_erk_at_most_five
#print axioms full_erk_no_kon_sharp_three
#print axioms erk_at_most_two_exp_stable
