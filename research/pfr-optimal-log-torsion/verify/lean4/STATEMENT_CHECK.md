# Statement Check: Optimal Logarithmic Bounded-Torsion PFR, F_3^n & U^3(F_p^n) Inverse Theorem

Target: Tomás Correia (2026), *"Optimal Logarithmic Exponents for the Bounded-Torsion Polynomial Freiman-Ruzsa Conjecture, the U^3(F_p^n) Inverse Theorem, and a Six-Variable Ternary Bound"* (`doi:10.5281/zenodo.25110264`, concept `10.5281/zenodo.25110263`). Proves optimal `Theta(log m)` bounded-torsion PFR bounds for every integer modulus `m >= 2`, the six-variable ternary world record `B(3), B_+(3), c_KL(3) <= 747/50 = 14.94` (`3 K^{15.94}` covering over `F_3^n`), and a direct Bogolyubov-free `U^3(F_p^n)` inverse theorem with correlation `>= eta^{O(log p)}`.

## Verbatim Lean 4 Declarations (`PFRLogM`, 51 files, 9,484 LOC, 105 audited decls)

```lean
-- PFRLogM/Manuscript.lean
theorem paper_logm {m : ℕ} (hm : 2 ≤ m) :
    (Real.logb 2 (Nat.sqrt m) ≤ B m ∧ B m ≤ 188*(Nat.clog 2 m:ℝ)-73) ∧
    (Real.logb 2 (Nat.sqrt m) ≤ Bplus m ∧ Bplus m ≤ 188*(Nat.clog 2 m:ℝ)-73) ∧
    ∀ {G : Type} [AddCommGroup G] [DecidableEq G], HasTorsion m G →
      ∀ {A : Finset G}, A.Nonempty → ∀ {K : ℝ},
        ((A+A).card:ℝ) ≤ K*A.card ∨ ((A-A).card:ℝ) ≤ K*A.card →
        ∃ (H : AddSubgroup G) (X : Finset G), Finite H ∧ Nat.card H ≤ A.card ∧
          (X.card:ℝ) ≤ maxPrimeFactor m * K^(188*(Nat.clog 2 m:ℝ)-72) ∧
          (maxPrimeFactor m:ℝ) * K^(188*(Nat.clog 2 m:ℝ)-72) ≤ m * K^(188*(Nat.clog 2 m:ℝ)-72) ∧
          ∀ a ∈ A, ∃ x ∈ X, a-x ∈ H

theorem paper_ternary :
    (B 3 ≤ 747/50 ∧ Bplus 3 ≤ 747/50 ∧ cKL 3 ≤ 747/50) ∧
    ∀ {n : ℕ} {A : Finset (Fin n → ZMod 3)}, A.Nonempty → ∀ {K : ℝ},
      ((A+A).card:ℝ) ≤ K*A.card ∨ ((A-A).card:ℝ) ≤ K*A.card →
      ∃ (H : Submodule (ZMod 3) (Fin n → ZMod 3)) (X : Finset (Fin n → ZMod 3)),
        Nat.card H ≤ A.card ∧ (X.card:ℝ) ≤ 3*K^(797/50:ℝ) ∧
        ∀ a ∈ A, ∃ x ∈ X, a-x ∈ H

-- PFRLogM/Inverse/Polynomial.lean
theorem inverse_u3 (hp : 3 ≤ p) {C : ℝ} (hc : 1 ≤ C) (hC : Cover p C)
    {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ 2 ∧
      η^(147 + 5*(Nat.clog 2 p:ℝ) + 1920*C) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖

theorem inverse_log (hp : 3 ≤ p) {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ 2 ∧
      η^(360965*(Nat.clog 2 p:ℝ)-138093) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖

theorem inverse_three {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V 3 n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod 3), q.totalDegree ≤ 2 ∧
      η^(153809/5:ℝ) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖
```

## Fidelity Map to Published Manuscript

- **Optimal `Theta(log m)` PFR (`Mask.lean`, `Shear.lean`, `Logarithmic.lean`, `Lower.lean`, `Manuscript.lean`):** `paper_logm` quantifies over every integer `m >= 2` and every ambient abelian group `G` of torsion `m` (finite or infinite), certifying both the cyclic lower bound `log_2 floor(sqrt(m))` on `ZMod m` and the upper bound `188 ceil(log_2 m) - 73` via binary-digit masking and shear symmetry, yielding both sum-doubling and difference-doubling covering bounds.
- **Six-variable ternary bound (`Six.lean`, `Ternary.lean`, `KL.lean`, `Manuscript.lean`):** `paper_ternary` establishes `B(3), B_+(3), c_KL(3) <= 747/50 = 14.94` and the `F_3^n` subspace covering `3 K^{797/50} = 3 K^{15.94}` for every dimension `n` and nonempty `A` with either sum or difference doubling `<= K`.
- **Direct `U^3(F_p^n)` inverse theorem (`Inverse/Fourier.lean`, `Inverse/BSG.lean`, `Inverse/Polynomial.lean`):** `cube f` is literal `||f||_{U^3}^8` (`cube_one` certifies `cube 1 = 1`), `expc` is the standard additive character `exp(2 pi i (-j) / p)` (`expc_int`), and `inverse_u3`, `inverse_log`, `inverse_three` produce a literal multivariate polynomial `q : MvPolynomial (Fin n) (ZMod p)` of total degree `<= 2`.
- **Axiom & build audit (`PFRLogM/AxiomsCheck.lean`):** Zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`; `105/105` audited declarations depend strictly on standard axioms (`104` on `[propext, Classical.choice, Quot.sound]`, `1` on `[propext]`).
