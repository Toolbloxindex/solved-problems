module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

/-!
# Four-Part Tverberg Partitions in the Plane and in Higher Dimensions

Theorem 1, Theorem 2, and Remark 1.1 of
[the manuscript](https://doi.org/10.5281/zenodo.25381968) resolve Sierksma's 1979
conjecture in the planar four-part case (`Tv_4(2) = 36`), establish the all-dimensional
lower bound `6 T ≥ 2^(m + ⌈m/2⌉)` (`m = d + 1`) giving asymptotic exponential base
`liminf Tv_4(d)^(1/d) ≥ √8`, and certify the sharp `6^d` simplex-and-barycenter witness
in every dimension `d`.
-/

@[expose] public section

namespace SierksmaTv42

open scoped Topology BigOperators

/-- An unordered partition of `Fin N` into `r` nonempty pairwise-disjoint parts. -/
def IsPartitionInto {N : ℕ} (r : ℕ) (P : Finset (Finset (Fin N))) : Prop :=
  P.card = r ∧
  (∀ S ∈ P, S.Nonempty) ∧
  (P : Set (Finset (Fin N))).PairwiseDisjoint id ∧
  P.biUnion id = Finset.univ

/-- `P` is an unordered `r`-part Tverberg partition of a labelled configuration
`a : Fin N → (Fin d → ℝ)`. -/
def IsTverbergPartition {d N : ℕ} (r : ℕ) (a : Fin N → (Fin d → ℝ))
    (P : Finset (Finset (Fin N))) : Prop :=
  IsPartitionInto r P ∧
  ∃ q : Fin d → ℝ, ∀ S ∈ P, q ∈ convexHull ℝ (a '' (S : Set (Fin N)))

/-- The finite set of all unordered `r`-part Tverberg partitions of `a`. -/
noncomputable def tverbergPartitions {d N : ℕ} (r : ℕ) (a : Fin N → (Fin d → ℝ)) :
    Finset (Finset (Finset (Fin N))) := by
  classical
  exact Finset.univ.filter (fun P => IsTverbergPartition r a P)

/-- The number `T` of unordered `r`-part Tverberg partitions of `a`. -/
noncomputable def tverbergCount {d N : ℕ} (r : ℕ) (a : Fin N → (Fin d → ℝ)) : ℕ :=
  (tverbergPartitions r a).card

/-- `Tv_r(d)`: minimum of `tverbergCount r a` over all configurations of
`(r - 1) * (d + 1) + 1` labelled points in `ℝ^d`. -/
noncomputable def Tv (r d : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ a : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), tverbergCount r a = k }

/-- The `m = d + 1` vertices of the standard `d`-simplex in `ℝ^d`:
vertex `0` is the origin and vertex `k + 1` is the `k`-th standard basis vector. -/
def simplexVertex (d : ℕ) (v : Fin (d + 1)) : Fin d → ℝ :=
  if h : v.val = 0 then 0
  else Pi.single ⟨v.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h) v.isLt⟩ (1 : ℝ)

/-- The barycenter of the standard `d`-simplex in `ℝ^d`: all coordinates equal `1 / (d + 1)`. -/
noncomputable def simplexBarycenter (d : ℕ) : Fin d → ℝ :=
  fun _ => (1 : ℝ) / ((d + 1 : ℕ) : ℝ)

/-- The simplex-and-barycenter configuration of `3 * (d + 1) + 1` points in `ℝ^d`:
index `0` is at the barycenter, and indices `3 * v + 1, 3 * v + 2, 3 * v + 3` are at vertex `v`. -/
noncomputable def simplexBarycenterConfig (d : ℕ) (j : Fin (3 * (d + 1) + 1)) : Fin d → ℝ :=
  if h : j.val = 0 then simplexBarycenter d
  else simplexVertex d
    ⟨(j.val - 1) / 3, Nat.div_lt_of_lt_mul (Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h) j.isLt)⟩

end SierksmaTv42

open SierksmaTv42

set_option warn.sorry false

/-- Theorem 1 (Planar four-part Sierksma conjecture): every configuration of 10 labelled points
in `ℝ^2` (with no general-position restriction) admits at least 36 unordered four-part Tverberg
partitions, and `Tv_4(2) = 36`. -/
theorem sierksma_planar_tv4_eq_36 :
    (∀ a : Fin 10 → (Fin 2 → ℝ), 36 ≤ tverbergCount 4 a) ∧
    Tv 4 2 = 36 := by sorry

/-- Theorem 2 (All-dimensional lower bound for `r = 4`): for every dimension `d` (with `m = d + 1`)
and every configuration of `3m + 1` labelled points in `ℝ^d`,
`2 ^ (m + ⌈m / 2⌉) ≤ 6 * tverbergCount 4 a`, and hence `2 ^ (m + ⌈m / 2⌉) ≤ 6 * Tv 4 d`. -/
theorem sierksma_highdim_tverberg_bound :
    (∀ d : ℕ, ∀ a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ),
      2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * tverbergCount 4 a) ∧
    (∀ d : ℕ, 2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * Tv 4 d) := by sorry

/-- Theorem 2 (Asymptotic exponential growth base): `liminf_{d → ∞} Tv_4(d)^(1/d) ≥ √8`. -/
theorem sierksma_highdim_exponential_base :
    Real.sqrt 8 ≤ Filter.liminf (fun d : ℕ => (Tv 4 d : ℝ) ^ (1 / (d : ℝ))) Filter.atTop := by
  sorry

/-- Remark 1.1 (Sharp `6^d` upper-bound witness): for every dimension `d`, the simplex-and-barycenter
configuration of `3 * (d + 1) + 1` points in `ℝ^d` admits exactly `6^d` unordered four-part Tverberg
partitions, yielding `Tv_4(d) ≤ 6^d`. -/
theorem sierksma_simplex_barycenter_sharp :
    (∀ d : ℕ, tverbergCount 4 (simplexBarycenterConfig d) = 6 ^ d) ∧
    (∀ d : ℕ, Tv 4 d ≤ 6 ^ d) := by sorry
