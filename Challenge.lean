module

public import Mathlib

/-!
# Stirling coefficients of the A196837 numerator polynomials

For each positive n and each m below n, the degree-m coefficient of the specified numerator polynomial is n minus m times the signed Stirling number of the first kind at the stated indices.

Mathematical source: https://oeis.org/A196837
-/

@[expose] public section

namespace OMA.S_oeis_a196837

open Polynomial

/-- Numerator polynomial `P_n(x) = ∑_{j=1}^n ∏_{k ≠ j} (1 - k x)`. -/
noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.Icc 1 n, ∏ k ∈ (Finset.Icc 1 n).erase j, (1 - (k : ℤ) • X)

/-- Coefficient `T(n, m) = [x^m] P_n(x)`. -/
noncomputable def T (n m : ℕ) : ℤ :=
  (P n).coeff m

/-- Signed Stirling numbers of the first kind `[x^k] ∏_{j=0}^{n-1} (x - j)`. -/
noncomputable def s1 (n k : ℕ) : ℤ :=
  (∏ j ∈ Finset.range n, (X - C (j : ℤ))).coeff k

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m < n →
    T n m = ((n : ℤ) - (m : ℤ)) * s1 (n + 1) (n + 1 - m)

end OMA.S_oeis_a196837

theorem OMA.solution : @OMA.S_oeis_a196837.claim := by
  sorry
