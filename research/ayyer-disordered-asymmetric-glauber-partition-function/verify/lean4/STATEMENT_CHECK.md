# Statement Fidelity Check: Ayyer Conjecture 1 (Disordered Asymmetric Glauber Chain)

## 1. Original Conjecture
Arvind Ayyer, *Algebraic properties of a disordered asymmetric Glauber model*, J. Stat. Mech. Theory Exp. (2011), P02034 (`arXiv:1012.0875v1`), **Conjecture 1 (Section 6, Eq. (26))**.
For the continuous-time Markov chain on `{0, 1}^L` with fixed left boundary `eta_0 = 0` where site `i` flips at rate `alpha_i` when `eta_i != eta_{i-1}` and `beta_i` when `eta_i = eta_{i-1}`, the exact stationary partition function (least common polynomial denominator of the unique stationary distribution over `Z[alpha, beta]`, positive on positive real rates) is `Z_L(alpha, beta) = prod_{i=1}^L (alpha_i + beta_i) prod_{1 <= i < j <= L} (alpha_i + beta_i + alpha_j + beta_j)`.

## 2. Formal Lean 4 Statement
Key definitions (`AyyerGlauber/MarkovModel.lean` L23, L69-L70, L132, L193-L194) and complete verbatim headline theorem (`AyyerGlauber/MainTheorem.lean` L561-L582):

```lean
-- AyyerGlauber/MarkovModel.lean:L23, L69-L70, L132, L193-L194
abbrev RatePoly (L : ℕ) := MvPolynomial (Fin (2 * L)) ℤ
abbrev Config (L : ℕ) := Fin L → Bool
def partitionPoly (L : ℕ) : RatePoly L :=
  (∏ i : Fin L, sPoly L i) * ∏ p ∈ pairFinset L, (sPoly L p.1 + sPoly L p.2)
def generatorMatrixPoly (L : ℕ) : Matrix (Config L) (Config L) (RatePoly L) :=
  generatorMatrixR (flipRatePoly L)

-- AyyerGlauber/MainTheorem.lean:L561-L582
theorem theorem_1_ayyer_conjecture_1 (L : ℕ) (_hL : 1 ≤ L) :
    (generatorMatrixPoly L).mulVec (stationaryWeightsInt L) = 0 ∧
    (∑ η : Config L, stationaryWeightsInt L η = partitionPoly L) ∧
    (∀ η : Config L,
      algebraMap (RatePoly L) (RateField L) (stationaryWeightsInt L η) =
        algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationaryDist L η) ∧
    (∀ d : RatePoly L, (∀ η : Config L, d ∣ stationaryWeightsInt L η) → IsUnit d) ∧
    (∀ D : RatePoly L,
      (∀ η : Config L, ∃ N : RatePoly L,
        algebraMap (RatePoly L) (RateField L) D * stationaryDist L η =
          algebraMap (RatePoly L) (RateField L) N) →
      partitionPoly L ∣ D) ∧
    (∀ w : Config L → RatePoly L,
      (generatorMatrixPoly L).mulVec w = 0 →
      (∀ d : RatePoly L, (∀ η : Config L, d ∣ w η) → IsUnit d) →
      (0 < evalReal L (fun _ => 1) (fun _ => 1) (∑ η : Config L, w η)) →
      w = stationaryWeightsInt L ∧ ∑ η : Config L, w η = partitionPoly L) ∧
    (∀ α β : Fin L → ℝ, (∀ i, 0 < α i) → (∀ i, 0 < β i) →
      evalReal L α β (partitionPoly L) =
        (∏ i : Fin L, (α i + β i)) *
          ∏ p ∈ pairFinset L, (α p.1 + β p.1 + α p.2 + β p.2) ∧
      0 < evalReal L α β (partitionPoly L))
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `7,500` library LOC (`+ 129` audit LOC = `7,629` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `44/44` audited declarations (including concrete `L = 1, 2, 3` checks) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build AyyerGlauber && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do `generatorMatrixPoly`, `partitionPoly`, and the joint primitivity + least-common-denominator clauses of `theorem_1_ayyer_conjecture_1` faithfully capture Ayyer (2011) Conjecture 1 (Eq. (26)) for all chain lengths `L >= 1` without any hidden specialization of the disordered rates `(alpha_i, beta_i)`?

- **Zenodo Preprint (v2.0):** https://doi.org/10.5281/zenodo.25024960
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/ayyer-disordered-asymmetric-glauber-partition-function/VERIFICATION.md
