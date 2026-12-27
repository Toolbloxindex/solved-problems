module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Exact Polynomiality and Disproof of Readdy's Conjecture on the Hilbert Series of Mbar_{0, n}

Statements of the main results from
[the manuscript](https://doi.org/10.5281/zenodo.25068635), establishing the exact
degree-`3k` Positive Replacement Theorem for all `k ≥ 0` and completely disproving
Conjecture 4.1 of M. A. Readdy (Adv. in Appl. Math. 47(3), 2011) for all `k ≥ 2`.
-/

@[expose] public section

set_option warn.sorry false

namespace ReaddyModuli

open Finset PowerSeries MvPolynomial

/-- Structurally recursive auxiliary table for the symmetrized Keel recursion
(Readdy 2011, Theorem 2.2, Eq. (2.3)). -/
def alphaAux : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | _ + 1, 0, _ => 1
  | _ + 1, _ + 1, 0 => 1
  | n + 1, i + 1, j + 1 =>
    alphaAux n (i + 1) j + alphaAux n i (j + 1) +
      (1 / 2 : ℚ) * ∑ p : Fin (i + 1), ∑ q : Fin (j + 1),
        ((Nat.choose (i + j + 4) (p.1 + q.1 + 2) : ℚ) * alphaAux n p.1 q.1 *
          alphaAux n (i - p.1) (j - q.1))

/-- Symmetrized Keel recursion: `alpha i j = dim H^{2i}(Mbar_{0, i+j+3})`. -/
def alpha (i j : ℕ) : ℚ := alphaAux (i + j) i j

/-- Diagonal exponential generating function `f_j(x) = ∑_{i ≥ 0} alpha(i, j) x^{i+2}/(i+2)!`. -/
noncomputable def fSeries (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | 1 => 0
    | i + 2 => alpha i j / ((i + 2).factorial : ℚ)

/-- Formal exponential series `exp(t * x) = ∑_{n ≥ 0} t^n x^n / n!` in `ℚ[[x]]`. -/
noncomputable def expScaled (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((t : ℚ) ^ n) / (n.factorial : ℚ)

/-- Ring of exponential polynomials `∑_t P_t(x) e^{t x}` represented as `(ℚ[x])[Y]`,
where `Y` stands for `e^x`. -/
abbrev ExpPoly := Polynomial (Polynomial ℚ)

/-- Canonical `ℚ`-algebra homomorphism sending `∑_t P_t(x) Y^t` to `∑_t P_t(x) exp(t x)` in `ℚ[[x]]`. -/
noncomputable def expPolyToPS : ExpPoly →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X)
    (expScaled 1)

/-- Coefficient extraction `[x^m e^{t x}] E` on an exponential polynomial. -/
noncomputable def expPolyCoeff (E : ExpPoly) (m t : ℕ) : ℚ :=
  (E.coeff t).coeff m

/-- Unambiguous predicate: `f` is represented by an exponential polynomial
whose `[x^m e^{t x}]` coefficient equals `c`. -/
def HasExpPolyCoeff (f : PowerSeries ℚ) (m t : ℕ) (c : ℚ) : Prop :=
  ∃ E : ExpPoly, expPolyToPS E = f ∧ expPolyCoeff E m t = c

/-- Falling factorial polynomial `X(X-1)...(X-m+1)` in `ℚ[s, t]` applied to variable `v`. -/
noncomputable def fallingMv (v : Fin 2) (m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  Polynomial.aeval (MvPolynomial.X v) (descPochhammer ℚ m)

/-- Bivariate evaluation of `P ∈ ℚ[s, t]` at `(s, t) ∈ ℕ × ℕ`. -/
noncomputable def evalNat (P : MvPolynomial (Fin 2) ℚ) (s t : ℕ) : ℚ :=
  MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))] P

/-- Index domain `Λ_k = {(s, t) ∈ ℕ^2 : s ≥ k, t ≥ max k 1}` for Readdy's Conjecture 4.1. -/
def Lambda (k : ℕ) : Set (ℕ × ℕ) :=
  { p | k ≤ p.1 ∧ max k 1 ≤ p.2 }

/-- Exact Readdy normalization factor in Conjecture 4.1 (Eq. 6). -/
noncomputable def readdyScale (k s t : ℕ) : ℚ :=
  ((-1 : ℚ) ^ s) * ((t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2)) /
    (((2 : ℚ) ^ (s - k)) * ((s - k).factorial : ℚ) * ((t - k).factorial : ℚ))

/-- Exact unshifted normalization factor for the Positive Replacement Theorem (Eq. 7). -/
noncomputable def unshiftedScale (k s t : ℕ) : ℚ :=
  ((-1 : ℚ) ^ s) * ((t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2)) /
    (((2 : ℚ) ^ s) * (s.factorial : ℚ) * (t.factorial : ℚ))

/-- Readdy's Conjecture 4.1 at level `k` (verbatim). -/
def ReaddyConjectureAt (k : ℕ) : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ k ∧
    ∀ s t : ℕ, (s, t) ∈ Lambda k →
      HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
        (readdyScale k s t * evalNat Q s t)

/-- Strengthened (unbounded-degree) polynomiality hypothesis falsified for all `k ≥ 2`. -/
def ReaddyConjectureAnyDeg (k : ℕ) : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℚ,
    ∀ s t : ℕ, (s, t) ∈ Lambda k →
      HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
        (readdyScale k s t * evalNat Q s t)

/-- Explicit univariate coefficient extractor `[s^n] P(s, t) ∈ ℚ[t]`. -/
noncomputable def coeffS (n : ℕ) (P : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  ∑ d ∈ P.support, if d 0 = n then Polynomial.monomial (d 1) (P.coeff d) else 0

/-- Explicit univariate coefficient extractor `[t^n] P(s, t) ∈ ℚ[s]`. -/
noncomputable def coeffT (n : ℕ) (P : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  ∑ d ∈ P.support, if d 1 = n then Polynomial.monomial (d 0) (P.coeff d) else 0

end ReaddyModuli

open ReaddyModuli

/-- Theorem 1 (Exact Degree-`3k` Positive Replacement Theorem) and Theorem 2(b) (pole-line
non-divisibility): for every `k : ℕ`, there is a unique bivariate polynomial `R ∈ ℚ[s, t]`
realizing `[x^{2s-k} e^{tx}] f_{s+t-1}(x)` under the unshifted normalization `unshiftedScale`;
moreover `R` has exact total degree `3k`, exact top homogeneous component
`(2^k / (3^k k!)) s^k t^k (5s + 9t)^k`, exact divisibility `s^{\underline{⌈k/2⌉}} ∣ R`
and `t^k ∣ R`, exact `[s^{2k}]` coefficient, strictly positive `[t^{2k}]` coefficient for
`s₀ ≥ ⌈k/2⌉`, and non-divisibility along all `⌊3k/2⌋ - 1` simple pole lines for `k ≥ 2`. -/
theorem readdy_positive_replacement (k : ℕ) :
    (∃! R : MvPolynomial (Fin 2) ℚ,
      ∀ s t : ℕ, 1 ≤ t → k ≤ 2 * s →
        HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
          (unshiftedScale k s t * evalNat R s t)) ∧
    (∃ R : MvPolynomial (Fin 2) ℚ,
      (∀ s t : ℕ, 1 ≤ t → k ≤ 2 * s →
        HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
          (unshiftedScale k s t * evalNat R s t)) ∧
      R.totalDegree = 3 * k ∧
      MvPolynomial.homogeneousComponent (3 * k) R =
        MvPolynomial.C ((2 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) *
          (MvPolynomial.X 0) ^ k * (MvPolynomial.X 1) ^ k *
          (5 * MvPolynomial.X 0 + 9 * MvPolynomial.X 1) ^ k ∧
      fallingMv 0 ((k + 1) / 2) ∣ R ∧
      (MvPolynomial.X 1) ^ k ∣ R ∧
      coeffS (2 * k) R =
        Polynomial.monomial k ((10 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) ∧
      (∀ s0 : ℕ, (k + 1) / 2 ≤ s0 →
        ((Nat.descFactorial (2 * s0) k : ℚ) / (k.factorial : ℚ)) ≤
          (coeffT (2 * k) R).eval (s0 : ℚ) ∧
        0 < (coeffT (2 * k) R).eval (s0 : ℚ)) ∧
      (2 ≤ k →
        (∀ i : ℕ, (k + 1) / 2 ≤ i → i < k →
          ¬ (MvPolynomial.X 0 - MvPolynomial.C (i : ℚ)) ∣ R) ∧
        (∀ j : ℕ, 1 ≤ j → j < k →
          ¬ (MvPolynomial.X 1 - MvPolynomial.C (j : ℚ)) ∣ R))) := by
  sorry

/-- Complete disproof of Readdy's Conjecture 4.1 (even without degree restriction)
for every `k ≥ 2`. -/
theorem readdy_conjecture_disproof_all_ge_two (k : ℕ) (hk : 2 ≤ k) :
    ¬ ReaddyConjectureAnyDeg k := by
  sorry

/-- Exact polynomiality dichotomy (both verbatim Conjecture 4.1 and unbounded-degree):
polynomiality on `Lambda k` holds if and only if `k = 0 ∨ k = 1`. -/
theorem readdy_conjecture_dichotomy (k : ℕ) :
    (ReaddyConjectureAnyDeg k ↔ k = 0 ∨ k = 1) ∧
    (ReaddyConjectureAt k ↔ k = 0 ∨ k = 1) := by
  sorry

/-- Explicit partial-fraction formula along `t = 2` for `k = 2` and infinite prime-pole
witness showing `p ∣ Q_2(p + 1, 2).den` for every prime `p ∉ {2, 3, 11}`. -/
theorem readdy_k2_line_and_prime_poles :
    (∀ s : ℕ, 2 ≤ s →
      HasExpPolyCoeff (fSeries (s + 1)) (2 * s - 2) 2
        (readdyScale 2 s 2 *
          (((50 * (s : ℚ) ^ 2 + 197 * (s : ℚ) + 288) / 18) + 11 / ((s : ℚ) - 1)))) ∧
    (∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≠ 3 → p ≠ 11 →
      let q : ℚ := ((50 * ((p + 1 : ℕ) : ℚ) ^ 2 + 197 * ((p + 1 : ℕ) : ℚ) + 288) / 18) +
        11 / (((p + 1 : ℕ) : ℚ) - 1)
      p ∣ q.den) := by
  sorry

/-- Algebraic uniqueness of exponential-polynomial coefficient extraction. -/
theorem readdy_exp_poly_coeff_unique {f : PowerSeries ℚ} {m t : ℕ} {c₁ c₂ : ℚ}
    (h₁ : HasExpPolyCoeff f m t c₁) (h₂ : HasExpPolyCoeff f m t c₂) : c₁ = c₂ := by
  sorry
