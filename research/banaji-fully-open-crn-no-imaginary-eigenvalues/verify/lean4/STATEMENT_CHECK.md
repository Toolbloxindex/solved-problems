# Statement Check: Murad Banaji (2018) Conjecture 5.2

Target: Conjecture 5.2 of Murad Banaji, *"Inheritance of oscillation in chemical reaction networks"*, *Appl. Math. Comput.* **325** (2018), 191-209 (`doi:10.1016/j.amc.2017.12.012`, `arXiv:1706.00684v2`), asking whether a fully open chemical reaction network whose Jacobian has no purely imaginary eigenvalues at any positive concentration for any rate vector in a scaling-invariant kinetic family can admit a positive periodic orbit. Disproved for every species count `n ≥ 4` by Theorem 1 of Tomás Correia (2026), *"Positive hyperbolic periodic orbits in fully open reaction paths with everywhere Hurwitz Jacobians"*, under both complete positive general kinetics (Banaji Definition 3.4) and complete smooth general kinetics (Banaji Definition 3.5).

## Verbatim Lean 4 Declarations (`BanajiCRN`, standard axioms only)

```lean
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def PosOrthant (n : ℕ) : Set (Vec n) := {x | ∀ i, 0 < x i}
def NonnegOrthant (n : ℕ) : Set (Vec n) := {x | ∀ i, 0 ≤ x i}
inductive PathRxn (n : ℕ) : Type
  | inflow (i : Fin n) | outflow (i : Fin n)
  | catProd (k : Fin (n - 1)) | mixedSink (k : Fin (n - 1))
def pathNetwork (n : ℕ) : ReactionNetwork n where
  R := PathRxn n
  reactants | .inflow _ => ∅ | .outflow i => {i} | .catProd k => {pathHi k} | .mixedSink k => {pathLo k, pathHi k}
  stoich | .inflow i => Pi.single i 1 | .outflow i => Pi.single i (-1) | .catProd k => Pi.single (pathLo k) 1 | .mixedSink k => Pi.single (pathHi k) (-1)

structure IsPositiveGeneralRate {n : ℕ} (S : Finset (Fin n)) (v : Vec n → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 v (PosOrthant n)
  pos : ∀ x ∈ PosOrthant n, 0 < v x
  dependsOnly : ∀ x ∈ PosOrthant n, ∀ y ∈ PosOrthant n, (∀ j ∈ S, x j = y j) → v x = v y
  partialPos : ∀ x ∈ PosOrthant n, ∀ j ∈ S, 0 < fderiv ℝ v x (Pi.single j 1)

structure IsSmoothGeneralRate {n : ℕ} (S : Finset (Fin n)) (v : Vec n → ℝ) : Prop extends IsPositiveGeneralRate S v where
  smooth : ContDiff ℝ (⊤ : ℕ∞) v
  vanishIff : ∀ x ∈ NonnegOrthant n, v x = 0 ↔ ∃ j ∈ S, x j = 0
  nonnegOnClosed : ∀ x ∈ NonnegOrthant n, 0 ≤ v x
def networkODE {n : ℕ} (N : ReactionNetwork n) (v : N.R → Vec n → ℝ) (x : Vec n) : Vec n := ∑ r : N.R, v r x • N.stoich r
noncomputable def jacobian {n : ℕ} (F : Vec n → Vec n) (x : Vec n) : Mat n := LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap
def IsHurwitz {n : ℕ} (J : Mat n) : Prop := ∀ (μ : ℂ) (w : Fin n → ℂ), w ≠ 0 → (J.map (algebraMap ℝ ℂ)).mulVec w = μ • w → μ.re < 0

structure IsPositiveHyperbolicPeriodicOrbit {n : ℕ} (F : Vec n → Vec n) (γ : ℝ → Vec n) (T : ℝ) : Prop where
  periodPos : 0 < T
  isSol : ∀ t : ℝ, HasDerivAt γ (F (γ t)) t
  periodic : ∀ t : ℝ, γ (t + T) = γ t
  positive : ∀ t : ℝ, γ t ∈ PosOrthant n
  allSpeciesNonconstant : ∀ i : Fin n, ∃ t₁ t₂ : ℝ, γ t₁ i ≠ γ t₂ i
  hyperbolic : ∃ (Φ : ℝ → Mat n) (q : Polynomial ℂ), Φ 0 = 1 ∧
    (∀ t : ℝ, ∀ i j : Fin n, HasDerivAt (fun s => Φ s i j) ((jacobian F (γ t) * Φ t) i j) t) ∧
    ((Φ T).map (algebraMap ℝ ℂ)).charpoly = (Polynomial.X - 1) * q ∧ (∀ μ : ℂ, ‖μ‖ = 1 → q.eval μ ≠ 0)

theorem path_network_disproves_banaji_conjecture (n : ℕ) (hn : 4 ≤ n) :
    (∀ v, IsPositiveGeneralKinetics (pathNetwork n) v →
      ∀ x ∈ PosOrthant n, IsHurwitz (jacobian (networkODE (pathNetwork n) v) x)) ∧
    (∃ v, IsSmoothGeneralKinetics (pathNetwork n) v ∧
      ∃ (γ : ℝ → Vec n) (T : ℝ), IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T)
```

## Fidelity Map to Published Conjecture & Manuscript

- **Network & kinetic families (`Basic.lean`, `SmoothCutoff.lean`):** `pathNetwork n` encodes the `2n + 2(n - 1)` reactions `0 → X_i`, `X_i → 0`, `X_{i+1} → X_{i+1} + X_i`, and `X_i + X_{i+1} → X_i`. `IsPositiveGeneralRate` and `IsSmoothGeneralRate` formalize Banaji (2018) Definitions 3.4 and 3.5 with exact `fderiv` monotonicity, global `C^∞` extension, and exact boundary vanishing on `NonnegOrthant n` (`IsSmoothGeneralKinetics.toPositive` embeds complete smooth general kinetics into complete positive general kinetics).
- **Theorem 1(a) (`TridiagHurwitz.lean`, `HyperbolicMatrix.lean`):** Lemma 1 (`tridiag_isHurwitz`) proves diagonal similarity `P⁻¹ J P = diag(J) + K` yields `μ.re < 0` (also equivalent to complex `charpoly` roots via `isHurwitz_iff_charpoly_roots`); `pathNetwork_jacobian_isHurwitz` proves every Jacobian of `pathNetwork n` is Hurwitz on `PosOrthant n` for all `n` and all positive general kinetics (excluding all imaginary eigenvalues, including `0`).
- **Theorem 1(b) base case `n = 4` (`VolterraIFT.lean`, `PeriodicMonodromy.lean`, `ResonantAveraging.lean`, `FourSpeciesOrbit.lean`):** Exact 4D resonant averaging (`b₁ = b₃ = √3`, `b₂ = 2`), Banach-space Volterra IFT (`volterra_implicit_flow`), coordinate-section monodromy factorization (`charpoly_monodromy_eq`), Gershgorin hyperbolicity (`gershgorin_noUnitCircle_of_diag_perturb`), and localized cubic bump realization inside `(2, 10)^4` yield `four_species_hyperbolic_orbit`.
- **Theorem 1(b) induction `n → n + 1` & non-vacuity (`HyperbolicContinuation.lean`, `MainTheorem.lean`, `NonVacuity.lean`):** `hyperbolic_continuation_step` continues the hyperbolic orbit via mass-action coupling `η xₙ` and `η xₙ₋₁ xₙ` and openness of `NoUnitCircleEigenvalue`, assembling `path_network_disproves_banaji_conjecture` for all `n ≥ 4`. Five controls rule out vacuous definitions: mass-action Jacobian off-diagonals, non-Hurwitz matrices, 2D harmonic center non-hyperbolicity, sharp `n = 1` impossibility, and strict boundary vanishing.
