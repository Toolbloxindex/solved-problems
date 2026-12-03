import Mathlib

/-!
# Lower bound for nonconventional ergodic averages in finite fields

Source: https://mathoverflow.net/questions/424284 (Wenbo Sun, 2022-06-08; CC BY-SA).
Credit: @Toolbloxindex

The question is “is this lower bound $\epsilon$ dependent only on $k$ and $\delta$ (i.e. independent of the choice of $a_{1},\dots,a_{k}$)?” For each positive number of coefficients and each positive density lower bound, a single positive bound is to hold for every sufficiently large prime, every function with values in the unit interval whose mean meets the density bound, and every choice of distinct nonzero coefficients.

Conventions: The prime field is Mathlib's `ZMod p` for a natural prime `p`. The positive natural `k` counts the nonzero coefficients, with `Fin k` indexing the source's 1-based list from 0. Distinctness is injectivity. The function, density and bound take values in Mathlib's nonnegative reals. The average definitions use finite sums and products in a characteristic-zero semifield, with divisors `p` and `p ^ 2` cast into the value type. Both field variables range over the entire prime field. The initial factor is `f m`. The prime threshold is a natural number chosen together with the lower bound for each `k` and `δ`.

Not stated here: The background lower bound for fixed coefficients, the reduction to periodic nilsequences, and the proposed Fourier approach for two coefficients.
-/

namespace OMA.S_mo_424284

open scoped BigOperators NNReal

/-- The mean of a function over all residue classes modulo the positive modulus `p`. -/
def fieldAverage {R : Type*} [Semifield R] [CharZero R]
    (p : ℕ) [NeZero p] (f : ZMod p → R) : R :=
  (∑ x : ZMod p, f x) / (p : R)

/-- The average of the products along the given linear forms, including the initial form `m`. -/
def ergodicAverage {R : Type*} [Semifield R] [CharZero R]
    (p : ℕ) [NeZero p] {k : ℕ} (a : Fin k → ZMod p) (f : ZMod p → R) : R :=
  (∑ m : ZMod p, ∑ n : ZMod p, f m * ∏ i : Fin k, f (m + a i * n)) / (p : R) ^ 2

theorem main :
    ∀ (k : ℕ) (δ : ℝ≥0), (0 < k ∧ 0 < δ →
      ∃ (ε : ℝ≥0) (P : ℕ), 0 < ε ∧
        ∀ (p : ℕ) (hp : p.Prime), (P ≤ p →
          letI : NeZero p := ⟨hp.ne_zero⟩
          ∀ (f : ZMod p → ℝ≥0), ((∀ x, f x ≤ 1) ∧ δ ≤ fieldAverage p f →
            ∀ (a : Fin k → ZMod p), (Function.Injective a ∧ (∀ i, a i ≠ 0) →
              ε ≤ ergodicAverage p a f)))) := by
  sorry

end OMA.S_mo_424284
