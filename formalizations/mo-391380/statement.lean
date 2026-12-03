import Mathlib

/-!
# A robust version of Harper's theorem

Source: https://mathoverflow.net/questions/391380 (Alexey Milovanov, 2021-04-28; CC BY-SA).
Credit: @Toolbloxindex

For a family of subsets of the binary $n$-cube with cardinalities $k$, assume the
radius-$r$ neighborhood is within a polynomial factor of the minimum $V(k,r)$,
that $r = \Omega(n)$, and that the neighborhood has at most $2^{0.99n}$ points.
Can we say that at least $99\%$ of the points of $S$ are contained in a union of $2^{o(n)}$ Hamming balls of radius $r_{\min}+o(n)$?

Conventions: The dimension tends to infinity over `ℕ`. Points are functions
`Fin n → Bool` and subsets are `Finset`s. Radii, cardinalities, and the added radius
are natural numbers. Balls are closed and use Mathlib's `hammingDist`. The two
minima use `Finset.min` in `WithTop ℕ`; for a cardinality in the cube each
minimum is finite. Ball volume is computed at the all-zero point, and the
least qualifying radius lies in `0, …, n`. The polynomial factor is an eventual
bound $C n^d$ with positive real $C$ and natural $d$, and the linear lower
bound on $r$ uses a positive real coefficient. The neighborhood volume bound
and the covering requirements are eventual. Exponents of $2$ are real, and the
covering exponent and the cast of the added radius satisfy little-o at `atTop`.
The number of balls is bounded above by the exponential of the covering exponent,
and coverage is counted by intersecting the union with $S$.

Not stated here: Harper's minimization theorem, the cited stability results,
and the variant in UPD2 that omits the polynomial-factor hypothesis.
-/

namespace OMA.S_mo_391380

open Filter
open scoped Asymptotics Topology

/-- The vertex set of the binary cube in dimension `n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The closed Hamming ball of natural radius `r` centered at `x`. -/
def ball {n : ℕ} (x : Cube n) (r : ℕ) : Finset (Cube n) :=
  Finset.univ.filter fun y => hammingDist x y ≤ r

/-- The union of the radius-`r` balls centered at the points of `S`. -/
def neighborhood {n : ℕ} (S : Finset (Cube n)) (r : ℕ) : Finset (Cube n) :=
  S.biUnion fun x => ball x r

/-- The minimum radius-`r` neighborhood size among the `k`-point subsets of the cube. -/
def minNeighborhoodSize (n k r : ℕ) : WithTop ℕ :=
  let subsets := (Finset.univ : Finset (Cube n)).powersetCard k
  (subsets.image fun T => (neighborhood T r).card).min

/-- The least radius at which a Hamming ball in dimension `n` contains at least `k` points. -/
def minContainingRadius (n k : ℕ) : WithTop ℕ :=
  ((Finset.range (n + 1)).filter fun r => k ≤ (ball (fun _ : Fin n => false) r).card).min

theorem main :
    ∀ (S : (n : ℕ) → Finset (Cube n)) (r : ℕ → ℕ),
      ((∃ (C : ℝ) (d : ℕ), 0 < C ∧
          (∀ᶠ n : ℕ in atTop, ∃ v : ℕ,
            minNeighborhoodSize n (S n).card (r n) = (v : WithTop ℕ) ∧
              ((neighborhood (S n) (r n)).card : ℝ) ≤ C * (n : ℝ) ^ d * (v : ℝ))) →
        ((∃ c : ℝ, 0 < c ∧ (∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (r n : ℝ))) →
          ((∀ᶠ n : ℕ in atTop,
              ((neighborhood (S n) (r n)).card : ℝ) ≤
                Real.rpow 2 ((99 : ℝ) / 100 * (n : ℝ))) →
            (∃ (centers : (n : ℕ) → Finset (Cube n))
                (exponent : ℕ → ℝ) (extra : ℕ → ℕ),
              (exponent =o[atTop] fun n : ℕ => (n : ℝ)) ∧
              ((fun n : ℕ => (extra n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) ∧
              (∀ᶠ n : ℕ in atTop, ∃ rMin : ℕ,
                minContainingRadius n (S n).card = (rMin : WithTop ℕ) ∧
                ((centers n).card : ℝ) ≤ Real.rpow 2 (exponent n) ∧
                99 * (S n).card ≤
                  100 * ((S n) ∩ neighborhood (centers n) (rMin + extra n)).card))))) := by
  sorry

end OMA.S_mo_391380
