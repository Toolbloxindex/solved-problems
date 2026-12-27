module

public import BanajiCRN

/-!
# Positive hyperbolic periodic orbits in fully open reaction paths with everywhere Hurwitz Jacobians

This module proves the four theorems matching `Challenge.lean`, backed by the complete
`BanajiCRN` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25071422).
-/

@[expose] public section

open BanajiCRN

/-- Theorem 1(a): Every Jacobian of `pathNetwork n` under complete positive general kinetics
is Hurwitz on `PosOrthant n`. -/
theorem banaji_path_jacobian_everywhere_hurwitz (n : ℕ)
    (v : (pathNetwork n).R → Vec n → ℝ)
    (hv : IsPositiveGeneralKinetics (pathNetwork n) v)
    (x : Vec n) (hx : x ∈ PosOrthant n) :
    IsHurwitz (jacobian (networkODE (pathNetwork n) v) x) :=
  pathNetwork_jacobian_isHurwitz n v hv x hx

/-- Theorem 1 (Disproof of Banaji 2018 Conjecture 5.2 for all `n ≥ 4`). -/
theorem banaji_path_disproves_conjecture_5_2 (n : ℕ) (hn : 4 ≤ n) :
    (∀ v, IsPositiveGeneralKinetics (pathNetwork n) v →
      ∀ x ∈ PosOrthant n, IsHurwitz (jacobian (networkODE (pathNetwork n) v) x)) ∧
    (∃ v, IsSmoothGeneralKinetics (pathNetwork n) v ∧
      ∃ (γ : ℝ → Vec n) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T) :=
  path_network_disproves_banaji_conjecture n hn

/-- Direct realizing witness corollary for every `n ≥ 4`. -/
theorem banaji_smooth_orbit_everywhere_hurwitz (n : ℕ) (hn : 4 ≤ n) :
    ∃ v, IsSmoothGeneralKinetics (pathNetwork n) v ∧
      IsPositiveGeneralKinetics (pathNetwork n) v ∧
      (∀ x ∈ PosOrthant n, IsHurwitz (jacobian (networkODE (pathNetwork n) v) x)) ∧
      (∃ (γ : ℝ → Vec n) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T) :=
  path_network_smooth_orbit_everywhere_hurwitz n hn

/-- Sharp dimension control: for `n = 1`, `pathNetwork 1` admits no positive hyperbolic
periodic orbit under any complete positive general kinetics. -/
theorem banaji_one_species_path_impossible (v : PathRxn 1 → Vec 1 → ℝ)
    (hv : IsPositiveGeneralKinetics (pathNetwork 1) v) :
    ¬ ∃ (γ : ℝ → Vec 1) (T : ℝ),
      IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork 1) v) γ T :=
  control4_oneSpecies_path_impossible v hv

#print axioms banaji_path_jacobian_everywhere_hurwitz
#print axioms banaji_path_disproves_conjecture_5_2
#print axioms banaji_smooth_orbit_everywhere_hurwitz
#print axioms banaji_one_species_path_impossible
