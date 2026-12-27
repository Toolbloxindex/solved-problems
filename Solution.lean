module

public import SierksmaTv42

/-!
# Four-Part Tverberg Partitions in the Plane and in Higher Dimensions

This module proves the four main theorems matching `Challenge.lean`, backed by the
complete `SierksmaTv42` formalization of
[the manuscript](https://doi.org/10.5281/zenodo.25381968).
-/

@[expose] public section

open SierksmaTv42

/-- Theorem 1 (Planar four-part Sierksma conjecture): every configuration of 10 labelled points
in `ℝ^2` (with no general-position restriction) admits at least 36 unordered four-part Tverberg
partitions, and `Tv_4(2) = 36`. -/
theorem sierksma_planar_tv4_eq_36 :
    (∀ a : Fin 10 → (Fin 2 → ℝ), 36 ≤ tverbergCount 4 a) ∧
    Tv 4 2 = 36 :=
  ⟨theorem_planar_lower, theorem_planar⟩

/-- Theorem 2 (All-dimensional lower bound for `r = 4`): for every dimension `d` (with `m = d + 1`)
and every configuration of `3m + 1` labelled points in `ℝ^d`,
`2 ^ (m + ⌈m / 2⌉) ≤ 6 * tverbergCount 4 a`, and hence `2 ^ (m + ⌈m / 2⌉) ≤ 6 * Tv 4 d`. -/
theorem sierksma_highdim_tverberg_bound :
    (∀ d : ℕ, ∀ a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ),
      2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * tverbergCount 4 a) ∧
    (∀ d : ℕ, 2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * Tv 4 d) :=
  ⟨theorem_highdim_all, theorem_highdim_Tv⟩

/-- Theorem 2 (Asymptotic exponential growth base): `liminf_{d → ∞} Tv_4(d)^(1/d) ≥ √8`. -/
theorem sierksma_highdim_exponential_base :
    Real.sqrt 8 ≤ Filter.liminf (fun d : ℕ => (Tv 4 d : ℝ) ^ (1 / (d : ℝ))) Filter.atTop :=
  theorem_highdim_liminf

/-- Remark 1.1 (Sharp `6^d` upper-bound witness): for every dimension `d`, the simplex-and-barycenter
configuration of `3 * (d + 1) + 1` points in `ℝ^d` admits exactly `6^d` unordered four-part Tverberg
partitions, yielding `Tv_4(d) ≤ 6^d`. -/
theorem sierksma_simplex_barycenter_sharp :
    (∀ d : ℕ, tverbergCount 4 (simplexBarycenterConfig d) = 6 ^ d) ∧
    (∀ d : ℕ, Tv 4 d ≤ 6 ^ d) :=
  ⟨tverbergCount_simplexBarycenter, Tv_four_le⟩

#print axioms sierksma_planar_tv4_eq_36
#print axioms sierksma_highdim_tverberg_bound
#print axioms sierksma_highdim_exponential_base
#print axioms sierksma_simplex_barycenter_sharp
