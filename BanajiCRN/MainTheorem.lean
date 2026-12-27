module

public import BanajiCRN.Basic
public import BanajiCRN.TridiagHurwitz
public import BanajiCRN.FourSpeciesOrbit
public import BanajiCRN.HyperbolicContinuation

/-!
# Main Theorem: Disproof of Banaji (2018) Conjecture 5.2 for Every `n ≥ 4`

This module assembles **Theorem 1** (`thm:path`) of Tomás Correia (2026), *"Positive hyperbolic
periodic orbits in fully open reaction paths with everywhere Hurwitz Jacobians"*, disproving
**Conjecture 5.2** of Murad Banaji, *"Inheritance of oscillation in chemical reaction networks"*,
*Appl. Math. Comput.* **325** (2018), 191-209 (`doi:10.1016/j.amc.2017.12.012`,
`arXiv:1706.00684v2`), for every species count `n ≥ 4` under both complete positive general
kinetics (Definition 3.4) and complete smooth general kinetics (Definition 3.5):

* `exists_path_hyperbolic_orbit`: Theorem 1(b) for every `n ≥ 4` by induction from `n = 4`
  (`four_species_hyperbolic_orbit`) via `hyperbolic_continuation_step`.
* `path_network_disproves_banaji_conjecture`: Combined Theorem 1(a) and 1(b) for every `n ≥ 4`.
* `path_network_smooth_orbit_everywhere_hurwitz`: Specialized corollary highlighting that the
  realizing smooth general rate vector also belongs to complete positive general kinetics and
  has an everywhere-Hurwitz Jacobian on `PosOrthant n`.
-/

@[expose] public section

namespace BanajiCRN

/-- **Theorem 1(b):** For every species count `n ≥ 4`, there exists a complete smooth general
kinetics on `pathNetwork n` generating a positive hyperbolic periodic orbit along which every
species concentration is nonconstant. -/
theorem exists_path_hyperbolic_orbit (n : ℕ) (hn : 4 ≤ n) :
    ∃ v, IsSmoothGeneralKinetics (pathNetwork n) v ∧
      ∃ (γ : ℝ → Vec n) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    simpa using four_species_hyperbolic_orbit
  | succ m ih =>
    obtain ⟨v, hv, γ, T, horb⟩ := ih (by omega)
    exact hyperbolic_continuation_step (4 + m) (by omega) v hv γ T horb

/-- **Theorem 1 (Disproof of Banaji 2018 Conjecture 5.2 for all `n ≥ 4`):**
For every integer `n ≥ 4`, the fully open reaction path network `pathNetwork n` satisfies:
1. *(Part (a))* For every positive general rate vector `v` and every positive concentration
   `x ∈ PosOrthant n`, the Jacobian `jacobian (networkODE (pathNetwork n) v) x` is Hurwitz
   (every complex eigenvalue has strictly negative real part).
2. *(Part (b))* There exists a complete smooth general rate vector `v` (extending smoothly to `ℝ^n`
   and vanishing on `NonnegOrthant n` precisely when at least one reactant is absent) whose ODE
   admits a positive hyperbolic periodic orbit along which every species is nonconstant. -/
theorem path_network_disproves_banaji_conjecture (n : ℕ) (hn : 4 ≤ n) :
    (∀ v, IsPositiveGeneralKinetics (pathNetwork n) v →
      ∀ x ∈ PosOrthant n, IsHurwitz (jacobian (networkODE (pathNetwork n) v) x))
    ∧
    (∃ v, IsSmoothGeneralKinetics (pathNetwork n) v ∧
      ∃ (γ : ℝ → Vec n) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T) :=
  ⟨fun v hv x hx => pathNetwork_jacobian_isHurwitz n v hv x hx,
   exists_path_hyperbolic_orbit n hn⟩

/-- Direct witness corollary: for every `n ≥ 4`, the realizing smooth general rate vector `v` on
`pathNetwork n` simultaneously belongs to complete smooth general kinetics and complete positive
general kinetics, has an everywhere-Hurwitz Jacobian on `PosOrthant n`, and generates a positive
hyperbolic periodic orbit with all `n` species nonconstant. -/
theorem path_network_smooth_orbit_everywhere_hurwitz (n : ℕ) (hn : 4 ≤ n) :
    ∃ v, IsSmoothGeneralKinetics (pathNetwork n) v ∧
      IsPositiveGeneralKinetics (pathNetwork n) v ∧
      (∀ x ∈ PosOrthant n, IsHurwitz (jacobian (networkODE (pathNetwork n) v) x)) ∧
      (∃ (γ : ℝ → Vec n) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T) := by
  obtain ⟨hHurw, v, hv, γ, T, horb⟩ := path_network_disproves_banaji_conjecture n hn
  exact ⟨v, hv, hv.toPositive, fun x hx => hHurw v hv.toPositive x hx, γ, T, horb⟩

end BanajiCRN
