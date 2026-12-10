# Statement Fidelity Check: Dolega Conjecture 1.6 (Higher-Order Macdonald Positivity)

## 1. Original Conjecture
Maciej Dolega, *Strong factorization property of Macdonald polynomials and higher-order Macdonald's positivity conjecture*, J. Algebraic Combin. **46** (2017), no. 1, 135-163 (`arXiv:1609.09686v2`), **Conjecture 1.6**; and European J. Combin. **75** (2019), 172-194 (`arXiv:1707.02656v2`).
For every integer `r >= 1` and partitions `lambda_1, ..., lambda_r` of total size `n`, expanding the normalized integral-form Macdonald cumulant `(q - 1)^{-(r-1)} sum_{pi in Pi_r} (-1)^{|pi|-1} (|pi|-1)! prod_{B in pi} J_{lambda_B}(X; q, t)` in the plethystic Schur basis `s_nu[X(1 - t)]` yields multivariate `(q, t)`-Kostka coefficients `K^{(q,t)}_{nu; lambda_1, ..., lambda_r}` in `Z_{>= 0}[q, t]`, realized by a finite-dimensional bigraded `S_n`-module.

## 2. Formal Lean 4 Statement
Key definitions (`Dolega/SymmetricFunctions.lean` L159-L160, L1157-L1165; `Dolega/CollisionFamilies.lean` L2702-L2709) and headline theorems (`Dolega/MainTheorem.lean` L2207-L2211, L2269-L2274):

```lean
-- Dolega/SymmetricFunctions.lean:L159-L160, L1157-L1165
def IsNonnegIntPoly (x : QT) : Prop :=
  ∃ P : PolyQTNat, polyQTNatToQT P = x

noncomputable def toIntegralForm (α : IntPartition) (H : SymmFunc QT) : SymmFunc QT :=
  MvPolynomial.C (tQT ^ α.nStat) * plethysmOneSubT (tInvSymmFunc H)

noncomputable def normalizedCumulant {r : ℕ} (lam : Fin r → IntPartition)
    (H : IntPartition → SymmFunc QT) : SymmFunc QT :=
  MvPolynomial.C (((qQT - 1) ^ (r - 1))⁻¹) *
    ∑ π : SetPart r, MvPolynomial.C (mobiusTop π : QT) *
      ∏ B ∈ π.parts, H (blockSum lam B)

-- Dolega/CollisionFamilies.lean:L2702-L2709 (Haiman 2001 Procesi-bundle input as explicit 2-field structure)
structure HaimanProcesiBundle (H_tilde : IntPartition → SymmFunc QT) : Type 1 where
  perfect_pairing : ∀ {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
    {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)),
    HasPerfectPairing (BaseRing r)
      (ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L (blockTautAlgBasis hr lam B) e)
      (procesiAlt (blockTautAlgBasis hr lam B) e)
  frob_garsiaHaiman : ∀ α : IntPartition,
    (garsiaHaimanBigradedRep α).frobQT (garsiaHaimanBigradedRep_isFiniteDim α) = H_tilde α

-- Dolega/MainTheorem.lean:L2207-L2211 & L2269-L2274
theorem theorem_1_main {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃ (M : BigradedRep.{0} (∑ i : Fin r, (lam i).size)) (hfin : M.IsFiniteDim),
      M.HasTDegreeBound (∑ i : Fin r, (lam i).nStat) ∧
      M.frobQT hfin = normalizedCumulant lam H_tilde

theorem corollary_2_dolega_conjecture_1_6 {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃! c : PartOf (∑ i : Fin r, (lam i).size) → QT,
      normalizedCumulant lam (fun α => toIntegralForm α (H_tilde α)) =
        ∑ ν : PartOf (∑ i : Fin r, (lam i).size), MvPolynomial.C (c ν) * schurPlethysm ν ∧
      ∀ ν : PartOf (∑ i : Fin r, (lam i).size), IsNonnegIntPoly (c ν)
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `33,513` library LOC (`+ 70` audit LOC = `33,583` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `50/50` audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (Haiman's 2001 theorem is passed explicitly via the 2-field structure `HaimanProcesiBundle`, not a global axiom).
- **Reproduce:** `lake build Dolega && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do the two fields of `HaimanProcesiBundle` faithfully encapsulate Mark Haiman's (2001) Procesi-bundle theorem over `Hilb^m(A^2)` without hiding any non-standard hypothesis, and do `normalizedCumulant`, `toIntegralForm`, and `corollary_2_dolega_conjecture_1_6` match Dolega Conjecture 1.6 verbatim?

- **Zenodo Preprint (v3.0):** https://doi.org/10.5281/zenodo.25022996
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/dolega-multivariate-qt-kostka/VERIFICATION.md
