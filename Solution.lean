module

public import IvanovViola

/-!
# All Maximizers of Complex Mod-Five Correlation at Degree at Most n - 1

Complete proofs of the three exported results from
[Zenodo DOI 10.5281/zenodo.24991505](https://doi.org/10.5281/zenodo.24991505),
delegating to the `IvanovViola` library.
-/

@[expose] public section

open IvanovViola

/-- Equivalence between multilinear degree `polyDeg p <= d` and representability by an arbitrary
multivariate polynomial over `ZMod 2` of `totalDegree <= d`. -/
theorem polyDeg_le_iff_exists_mvPolynomial {n : ℕ} (p : (Fin n → Bool) → ZMod 2) (d : ℕ) :
    polyDeg p ≤ d ↔
      ∃ f : MvPolynomial (Fin n) (ZMod 2),
        f.totalDegree ≤ d ∧ ∀ x : Fin n → Bool, MvPolynomial.eval (boolToZMod2 x) f = p x :=
  IvanovViola.polyDeg_le_iff_exists_mvPolynomial p d

/-- **Theorem 1 (Exact classification of maximizers for positive multiples of 30):**
For every positive multiple `n` of 30:
1. For every `a : Fin n -> Bool` with `|a| ≡ 2 (mod 5)`, `p_a` has exact multilinear degree
   `n - 1`, is asymmetric, maximizes complex mod-five correlation `C` among all polynomials of
   degree `<= n - 1`, and strictly exceeds `C(s)` for every symmetric polynomial `s` of degree
   `<= n - 1`.
2. A polynomial `p` of degree `<= n - 1` maximizes `C` iff `p` is one of `p_a(x)`, `p_a(x) + 1`,
   `p_a(compCube x)`, or `p_a(compCube x) + 1` for some `a` with `|a| ≡ 2 (mod 5)`.
3. Every maximizer of degree `<= n - 1` has exact degree `n - 1` and is strictly asymmetric. -/
theorem theorem1_asymmetric_maximizers {n : ℕ} (hpos : 0 < n) (h30 : 30 ∣ n) :
    (∀ a : Fin n → Bool, ((weight a : ℕ) : ZMod 5) = 2 →
      polyDeg (pWitness a) = n - 1 ∧
      ¬IsSymmetric (pWitness a) ∧
      (∀ q : (Fin n → Bool) → ZMod 2, polyDeg q ≤ n - 1 →
        correlation q ≤ correlation (pWitness a)) ∧
      (∀ s : (Fin n → Bool) → ZMod 2, polyDeg s ≤ n - 1 → IsSymmetric s →
        correlation s < correlation (pWitness a))) ∧
    (∀ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ n - 1 →
      ((∀ q : (Fin n → Bool) → ZMod 2, polyDeg q ≤ n - 1 →
        correlation q ≤ correlation p) ↔ IsMaximizerForm p)) ∧
    (∀ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ n - 1 →
      (∀ q : (Fin n → Bool) → ZMod 2, polyDeg q ≤ n - 1 →
        correlation q ≤ correlation p) →
      polyDeg p = n - 1 ∧ ¬IsSymmetric p) :=
  IvanovViola.theorem1_asymmetric_maximizers hpos h30

/-- **Disproof of Conjecture 2 of Ivanov, Pavlovic, and Viola (*CCC* 2023):**
1. For every positive multiple `n` of 30, there exists an F2-polynomial `p` of degree `<= n - 1`
   whose complex mod-five correlation strictly beats every symmetric F2-polynomial of degree
   `<= n - 1`.
2. In particular, the universal symmetric-attainment statement of Conjecture 2 is false. -/
theorem conjecture2_disproved :
    (∀ n : ℕ, 0 < n → 30 ∣ n →
      ∃ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ n - 1 ∧
        ∀ s : (Fin n → Bool) → ZMod 2, polyDeg s ≤ n - 1 → IsSymmetric s →
          correlation s < correlation p) ∧
    ¬(∀ (n d : ℕ), ∃ s : (Fin n → Bool) → ZMod 2,
        polyDeg s ≤ d ∧ IsSymmetric s ∧
        ∀ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ d → correlation p ≤ correlation s) :=
  IvanovViola.conjecture2_disproved

#print axioms polyDeg_le_iff_exists_mvPolynomial
#print axioms theorem1_asymmetric_maximizers
#print axioms conjecture2_disproved
