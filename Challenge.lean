module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The fourth-root upper bound for convex polygons

Theorem 1 of [A Fourth-Root Upper Bound and Explicit All-Size Constants
for the Erdős-Szekeres Convex Polygon Problem](https://doi.org/10.5281/zenodo.25132471).
Here χ may be any positive upper bound for the size of a convex subset.
-/

@[expose] public section

def Collinear3 (p q r : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

def InGeneralPosition (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear3 p q r

def InConvexPosition (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, p ∉ convexHull ℝ (↑(S.erase p) : Set (ℝ × ℝ))

set_option warn.sorry false

theorem erdos_szekeres_fourth_root_log_bound
    (P : Finset (ℝ × ℝ)) (hP : P.Nonempty) (hgen : InGeneralPosition P)
    (χ : ℕ) (hχ : 1 ≤ χ) (hmax : ∀ S ⊆ P, InConvexPosition S → S.card ≤ χ) :
    Real.logb 2 (P.card : ℝ) ≤
      (χ : ℝ) + 1200 * (χ : ℝ) ^ ((1 : ℝ) / 4) +
        170000 * (Nat.ceil (Real.logb 2 (4 * (χ : ℝ))) : ℝ) ^ 4 := by sorry

theorem erdos_szekeres_fourth_root_explicit
    (n : ℕ) (hn : 3 ≤ n) (P : Finset (ℝ × ℝ)) (hgen : InGeneralPosition P)
    (hsize : Nat.floor ((2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) +
      1200 * ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) +
      170000 * (Nat.ceil (Real.logb 2 (4 * ((n - 1 : ℕ) : ℝ))) : ℝ) ^ 4)) + 1 ≤ P.card) :
    ∃ S ⊆ P, InConvexPosition S ∧ S.card = n := by sorry

theorem erdos_szekeres_fourth_root_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ P : Finset (ℝ × ℝ), InGeneralPosition P →
      (2 : ℝ) ^ ((n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (P.card : ℝ) →
      ∃ S ⊆ P, InConvexPosition S ∧ S.card = n := by sorry
