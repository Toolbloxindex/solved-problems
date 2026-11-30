import Mathlib

/-!
# A089677 in terms of the ordered Bell numbers

Source: https://oeis.org/A089677 (Mario Catalani, Jan 03 2004).
Credit: @Toolbloxindex

The entry defines A089677 as *Exponential convolution of A000670(n), with A000670(0)=0, with the sequence of all ones alternating in sign.* For every index n starting at zero, the resulting term is half the difference between the usual ordered Bell number A000670(n) and the sign (-1)^n.

Conventions: Indices are natural numbers. The usual ordered Bell number is the sum of i! times Mathlib’s Stirling number of the second kind over i from 0 to n, inclusive. Its zeroth term is set to zero only in the convolution. The alternating sequence starts with +1. Exponential convolution is the binomially weighted sum over k from 0 to n, inclusive, using Mathlib’s natural binomial coefficients and integer arithmetic. The difference n - k is nonnegative on this range. The formula uses exact rational division.

Not stated here: The exponential and ordinary generating functions, the expanded convolution formula, the asymptotic estimate, the odd-block Stirling sum and ordered-partition interpretation, the Stirling transform of A005212, and the matrix-inverse interpretation and Erdős conjecture discussed in the same comment.
-/

namespace OMA.S_oeis_a089677

/-- The ordinary ordered Bell numbers A000670, including the empty ordered partition. -/
def orderedBell (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), i.factorial * n.stirlingSecond i

/-- The input A000670 with its zeroth term set to zero for the convolution. -/
def convolutionInput (n : ℕ) : ℕ :=
  if n = 0 then 0 else orderedBell n

/-- A089677, the exponential convolution of the modified ordered Bell numbers with alternating signs. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (convolutionInput k : ℤ) * (-1 : ℤ) ^ (n - k)

def claim : Prop :=
    ∀ n : ℕ, (a n : ℚ) = ((orderedBell n : ℚ) - (-1 : ℚ) ^ n) / 2

end OMA.S_oeis_a089677
