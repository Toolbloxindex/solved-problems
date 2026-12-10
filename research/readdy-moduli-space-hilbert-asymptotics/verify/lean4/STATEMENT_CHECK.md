# Statement Check: Positive Replacement & Complete Disproof of Readdy (2011) Conjecture 4.1

Target: Conjecture 4.1 (Eq. (4.1)) of **M. A. Readdy**, *"Enumerative and asymptotic analysis of a moduli space"*, *Adv. in Appl. Math.* **47** (2011), no. 3, 575-588 (`doi:10.1016/j.aam.2010.12.001`; `arXiv:1009.4938v2`): claiming that `[x^{2s-k} e^{tx}] f_{s+t-1}(x) = ((-1)^s t^{2s+2t-2k-2} / (2^{s-k} (s-k)! (t-k)!)) Q_k(s, t)` for a polynomial `Q_k(s, t)` of total degree `k` on `Lambda k = {(s, t) : s >= k, t >= max k 1}`. We establish the exact degree-`3k` Positive Replacement Theorem for all `k >= 0` and completely disprove Conjecture 4.1 (even without degree restriction) for every `k >= 2`.

## Verbatim Lean 4 Declarations (`ReaddyModuli`, standard axioms only)

```lean
def alpha : ℕ → ℕ → ℚ -- Symmetrized Keel recursion (Readdy Thm 2.2, Eq. (2.3))
noncomputable def fSeries (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n < 2 then 0 else alpha (n - 2) j / (n.factorial : ℚ)
def HasExpPolyCoeff (f : PowerSeries ℚ) (m t : ℕ) (c : ℚ) : Prop :=
  ∃ E : ExpPoly, expPolyToPS E = f ∧ expPolyCoeff E m t = c
def Lambda (k : ℕ) : Set (ℕ × ℕ) := { p | k ≤ p.1 ∧ max k 1 ≤ p.2 }
noncomputable def readdyScale (k s t : ℕ) : ℚ := ((-1 : ℚ) ^ s) * ((t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2)) /
  (((2 : ℚ) ^ (s - k)) * ((s - k).factorial : ℚ) * ((t - k).factorial : ℚ))
noncomputable def unshiftedScale (k s t : ℕ) : ℚ := ((-1 : ℚ) ^ s) * ((t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2)) /
  (((2 : ℚ) ^ s) * (s.factorial : ℚ) * (t.factorial : ℚ))
def ReaddyConjectureAt (k : ℕ) : Prop := ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ k ∧
  ∀ s t : ℕ, (s, t) ∈ Lambda k → HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t (readdyScale k s t * evalNat Q s t)
def ReaddyConjectureAnyDeg (k : ℕ) : Prop := ∃ Q : MvPolynomial (Fin 2) ℚ,
  ∀ s t : ℕ, (s, t) ∈ Lambda k → HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t (readdyScale k s t * evalNat Q s t)
theorem positive_replacement_exists_unique (k : ℕ) : ∃! R : MvPolynomial (Fin 2) ℚ,
  ∀ s t : ℕ, 1 ≤ t → k ≤ 2 * s → HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t (unshiftedScale k s t * evalNat R s t)
theorem R_poly_totalDegree (k : ℕ) : (R_poly k).totalDegree = 3 * k
theorem R_poly_topHom (k : ℕ) : MvPolynomial.homogeneousComponent (3 * k) (R_poly k) =
  MvPolynomial.C ((2 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) * (MvPolynomial.X 0) ^ k * (MvPolynomial.X 1) ^ k *
    (5 * MvPolynomial.X 0 + 9 * MvPolynomial.X 1) ^ k
theorem R_poly_dvd (k : ℕ) : fallingMv 0 ((k + 1) / 2) ∣ R_poly k ∧ (MvPolynomial.X 1) ^ k ∣ R_poly k
theorem R_poly_coeffS_2k (k : ℕ) :
    coeffS (2 * k) (R_poly k) = Polynomial.monomial k ((10 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ)))
theorem R_poly_coeffT_2k_pos (k s0 : ℕ) (hs : (k + 1) / 2 ≤ s0) :
    ((Nat.descFactorial (2 * s0) k : ℚ) / (k.factorial : ℚ)) ≤
      (coeffT (2 * k) (R_poly k)).eval (s0 : ℚ) ∧ 0 < (coeffT (2 * k) (R_poly k)).eval (s0 : ℚ)
theorem R_poly_not_dvd_pole_lines (k : ℕ) (_hk : 2 ≤ k) :
    (∀ i : ℕ, (k + 1) / 2 ≤ i → i < k → ¬ (MvPolynomial.X 0 - MvPolynomial.C (i : ℚ)) ∣ R_poly k) ∧
    (∀ j : ℕ, 1 ≤ j → j < k → ¬ (MvPolynomial.X 1 - MvPolynomial.C (j : ℚ)) ∣ R_poly k)
theorem disproof_readdy_conjecture (k : ℕ) (hk : 2 ≤ k) : ¬ ReaddyConjectureAnyDeg k
theorem readdy_conjecture_dichotomy (k : ℕ) : ReaddyConjectureAnyDeg k ↔ k = 0 ∨ k = 1
theorem readdy_conjecture_iff (k : ℕ) : ReaddyConjectureAt k ↔ k = 0 ∨ k = 1
theorem Q2_prime_pole_witness (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp11 : p ≠ 11) :
    let q : ℚ := ((50 * ((p + 1 : ℕ) : ℚ) ^ 2 + 197 * ((p + 1 : ℕ) : ℚ) + 288) / 18) + 11 / (((p + 1 : ℕ) : ℚ) - 1)
    p ∣ q.den
```

## Fidelity Map to Published Conjecture & Paper

- **Keel Recursion, Exponential Polynomials & Formal Lagrange (`KeelRecursion.lean`, `ExpPoly.lean`, `FormalLagrange.lean`):** Verbatim Eq. (2.3) (`alpha`, `readdy_lemma23`), algebraic injectivity of `expPolyToPS` (`expPolyToPS_injective`, `HasExpPolyCoeff.unique`), and residue-based formal Lagrange-Burmann inversion (`formal_lagrange_inversion`).
- **PDE, Implicit Curve & Defect Grading (`QuasilinearPDE.lean`, `ImplicitCurve.lean`, `DefectGrading.lean`):** Quasilinear PDE `(1 - u G) G_x = x + (1 + u) G` (`quasilinear_pde`, `quasilinear_pde_unique`), formal implicit curve `W^u - u^2 W = A` (`implicit_curve`), exponential polynomiality (`fSeries_isExpPoly`), defect grading `def(x^a u^b) = 2b - a` (`coeff_Ft_polyU_eq_cHat`), and master finite sum `R_poly k` (`R_poly_hasExpPolyCoeff`).
- **Positive Replacement Theorem (`PositiveReplacement.lean`):** Theorem 1 uniqueness (`positive_replacement_exists_unique`), exact degree `3k` and `top_{3k}` (`R_poly_totalDegree`, `R_poly_topHom`), divisibility (`R_poly_dvd`), and `[s^{2k}]`/`[t^{2k}]` leading coefficients (`R_poly_coeffS_2k`, `R_poly_coeffT_2k_pos`).
- **Explicit `k = 0, 1, 2`, Complete Disproof & Controls (`ExplicitK2.lean`, `MainDisproof.lean`):** Closed forms `R_poly_zero_closed`, `R_poly_one_closed`, `R_poly_two_closed`, partial fraction `Q2_line_t2`, prime-pole theorem `Q2_prime_pole_witness`, non-divisibility on all `⌊3k/2⌋ - 1` pole lines (`R_poly_not_dvd_pole_lines`), complete disproof & dichotomy (`disproof_readdy_conjecture`, `readdy_conjecture_dichotomy`, `readdy_conjecture_iff`), Readdy Thm 2.7/2.9 controls (`readdy_conjecture_at_zero`, `readdy_conjecture_at_one`), Table 1 Betti totals (`sigma_0`..`sigma_6`), and Table 2 pole witnesses (`Q2_witness_6_2`..`Q2_witness_20_2`).
