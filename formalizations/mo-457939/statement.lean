import Mathlib

/-!
# Infinitely many unit-ball intersections for independent walks

Source: https://mathoverflow.net/questions/457939 (Keivan Karai, 2023-11-07; CC BY-SA).
Credit: @Toolbloxindex

Let the number of independent random walks on the integer lattice equal the dimension.
The walks have a common increment law with zero mean. At time $n$, $C_n$ is the
real convex hull of their positions, and $B$ is the unit ball centred at the origin.
“Is it the case that almost surely $C_n$ will intersect $B$ infinitely often?”

Conventions: The dimension $d$ is a positive natural number. Both the walks and coordinates
are indexed by `Fin d`. The time index is natural, and a walk driven by the law starts at zero
and sums its first $n$ increments at time $n$. The increments are measurable lattice-valued
functions on a common probability space. Joint independence is `iIndepFun`, and the common
law is their pushforward measure. Integer coordinates are cast to reals in Mathlib's
`EuclideanSpace` with its Euclidean metric. Zero mean is an integrable vector-valued
expectation equal to zero. The hull uses `convexHull ℝ`, and the unqualified ball is the
open ball `Metric.ball 0 1`. The set of times with a nonempty intersection is
`Set.Infinite` almost everywhere for the underlying probability measure.

Not stated here: The preceding assertion for $m > d$ about the hull containing the origin.
-/

namespace OMA.S_mo_457939

open MeasureTheory ProbabilityTheory

/-- View an integer lattice point as a point of Euclidean space. -/
def latticeToEuclidean {d : ℕ} (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

/-- The position of walk `i` after the increments indexed from zero up to but excluding `n`. -/
def walkPosition {Ω : Type*} {d : ℕ}
    (step : Fin d × ℕ → Ω → Fin d → ℤ) (i : Fin d) (n : ℕ) (ω : Ω) : Fin d → ℤ :=
  ∑ k ∈ Finset.range n, step (i, k) ω

/-- The real convex hull of the positions of all walks at time `n`. -/
def walkHull {Ω : Type*} {d : ℕ}
    (step : Fin d × ℕ → Ω → Fin d → ℤ) (n : ℕ) (ω : Ω) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range fun i => latticeToEuclidean (walkPosition step i n ω))

theorem main :
    ∀ d : ℕ, (0 < d →
      ∀ (μ : Measure (Fin d → ℤ)) [IsProbabilityMeasure μ]
        (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (step : Fin d × ℕ → Ω → Fin d → ℤ),
        ((∀ j, Measurable (step j) ∧ Measure.map (step j) P = μ) ∧
          iIndepFun step P ∧ Integrable latticeToEuclidean μ ∧
          (∫ x, latticeToEuclidean x ∂μ) = 0 →
          ∀ᵐ ω ∂P, Set.Infinite {n : ℕ | (walkHull step n ω ∩ Metric.ball 0 1).Nonempty})) := by
  sorry

end OMA.S_mo_457939
