# Statement Fidelity Check: Heninger-Rains-Sloane Conjecture 2 (BCH Weight Enumerators)

## 1. Original Conjecture
Nadia Heninger, Eric M. Rains, and Neil J. A. Sloane, *On the integrality of nth roots of generating functions*, J. Combin. Theory Ser. A **113** (2006), no. 8, 1732-1745 (`arXiv:math/0509316v4`), **Conjecture 2**.
Let `C` be the overall parity-check extension of the primitive narrow-sense binary BCH code of length `2^m - 1` and designed distance `2t - 1` (so `2t <= 2^m`), and let `d' = 2^k` be the least power of two with `2t <= d'`. Then the Hamming weight enumerator `W_C(x)` satisfies `W_C(x) = (1 + x^{d'})^{2^m / d'} (mod 2^{m - k + 1})` and admits a `(2^m / d')`-th root in `1 + x Z[[x]]`.

## 2. Formal Lean 4 Statement
Key definitions (`HeningerRainsSloane/BCHCode.lean` L227-L228; `PowerSeriesRoot.lean` L25-L26) and complete verbatim headline theorem (`MainTheorem.lean` L38-L52):

```lean
-- HeningerRainsSloane/BCHCode.lean:L227-L228 & PowerSeriesRoot.lean:L25-L26
def EBCHSet (F : Type*) [CommRing F] [Fintype F] (t : ℕ) : Set (F → ZMod 2) :=
  {c | ∀ j ≤ 2 * t - 2, ebchMoment c j = 0}

def IsIntegralPowerSeriesRoot (N : ℕ) (f : PowerSeries ℤ) : Prop :=
  constantCoeff f = 1 ∧ ∃ g : PowerSeries ℤ, constantCoeff g = 1 ∧ g ^ N = f

-- HeningerRainsSloane/MainTheorem.lean:L38-L52
theorem theorem_1_heninger_rains_sloane_conjecture_2
    {F : Type*} [Field F] [Fintype F]
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1))
    (hcard : Fintype.card F = 2 ^ m) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (1 ≤ k ∧ k ≤ m ∧ 2 ^ (k - 1) < 2 * t ∧ 2 * t ≤ d' ∧ 2 ^ m / d' = 2 ^ (m - k)) ∧
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d') (weightSeries (EBCHSet F t)) ∧
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧
      g ^ (2 ^ m / d') = weightSeries (EBCHSet F t))
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `2,853` library LOC (`+ 135` audit LOC = `2,988` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `36/36` audited declarations (including `theorem_1_cyclic_parity_extension` at `MainTheorem.lean:L64` and `theorem_2_translation_invariant_sets` at `L128`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build HeningerRainsSloane && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do `EBCHSet` (together with the explicit cyclic parity-check extension equivalence `theorem_1_cyclic_parity_extension` at `MainTheorem.lean:L64`), `weightSeries`, and `theorem_1_heninger_rains_sloane_conjecture_2` faithfully match the extended primitive narrow-sense binary BCH code and root exponent in Heninger-Rains-Sloane Conjecture 2 for every admissible `(m, t)`?

- **Zenodo Preprint (v2.0):** https://doi.org/10.5281/zenodo.25023925
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/heninger-rains-sloane-bch-weight-enumerator-roots/VERIFICATION.md
