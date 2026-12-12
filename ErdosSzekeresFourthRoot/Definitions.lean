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
