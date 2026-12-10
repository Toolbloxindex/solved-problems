# Statement Fidelity Check: Shravan-Morelli-Guhne-Imai Conjecture 1 / 3 (Three-Qubit Sector Lengths)

## 1. Original Conjecture
Shravan Shravan, Simon Morelli, Otfried Guhne, and Satoya Imai, *Geometry of two-body correlations in three-qubit states*, Phys. Rev. A **110** (2024), 062419 (`arXiv:2309.09549v1`), **Conjecture 1** (Conjecture 3 in arXiv v1).
For any three-qubit density matrix `rho`, let `(a, b, c) = (||T_AB||_F, ||T_BC||_F, ||T_CA||_F)` be the Frobenius norms of the three real `3 x 3` two-body Pauli correlation matrices `(T_AB)_{ij} = Tr(rho (sigma_i otimes sigma_j otimes I))` (and cyclic permutations). Building on Wyderka-Guhne's bound `a^2 + b^2 + c^2 <= 3`, the conjecture asserts that every mixed three-qubit state also obeys `a + b - c <= sqrt(3)`, `a + c - b <= sqrt(3)`, and `b + c - a <= sqrt(3)`, and that these inequalities together with nonnegativity characterize the exact attainable region.

## 2. Formal Lean 4 Statement
Key definitions (`ShravanMorelli/BlochCore.lean` L51, L529-L530, L822-L823, L844-L845) and headline theorem (`ShravanMorelli/MainTheorem.lean` L18-L24, L43-L49):

```lean
-- ShravanMorelli/BlochCore.lean:L51, L529-L530, L822-L823, L844-L845
abbrev Mat8 := Matrix Qubit3 Qubit3 ℂ

def IsDensityMatrix (ρ : Mat8) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def corrAB (ρ : Mat8) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((ρ * pauli3 i.succ j.succ 0).trace).re
-- corrBC and corrCA are the cyclic permutations (0, i.succ, j.succ) and (j.succ, 0, i.succ).

noncomputable def sectorLengths (ρ : Mat8) : ℝ × ℝ × ℝ :=
  (frobNorm (corrAB ρ), frobNorm (corrBC ρ), frobNorm (corrCA ρ))

-- ShravanMorelli/MainTheorem.lean:L18-L24 & L43-L49
theorem three_qubit_sector_length_necessity (ρ : Mat8) (hρ : IsDensityMatrix ρ) :
    let (a, b, c) := sectorLengths ρ
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 ∧
      a + b - c ≤ Real.sqrt 3 ∧ a + c - b ≤ Real.sqrt 3 ∧ b + c - a ≤ Real.sqrt 3

theorem three_qubit_sector_length_region_iff (a b c : ℝ) :
    (∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c)) ↔
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
        a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 ∧
        a + b - c ≤ Real.sqrt 3 ∧
        a + c - b ≤ Real.sqrt 3 ∧
        b + c - a ≤ Real.sqrt 3)
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `3,825` library LOC (`+ 235` audit LOC = `4,060` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `17/17` audited declarations (including GHZ, W, product, Bell-product, maximally mixed, and excluded `(1, 1, 0)` witnesses) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build ShravanMorelli && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do `IsDensityMatrix`, `corrAB`/`corrBC`/`corrCA`, `sectorLengths`, and `three_qubit_sector_length_region_iff` faithfully capture the two-body Pauli correlation Frobenius norms and exact attainable region of Shravan-Morelli-Guhne-Imai (2024) Conjecture 1 (arXiv v1 Conjecture 3) for mixed three-qubit states of arbitrary rank?

- **Zenodo Preprint (v2.1):** https://doi.org/10.5281/zenodo.25020564
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/three-qubit-two-body-sector-lengths/VERIFICATION.md
