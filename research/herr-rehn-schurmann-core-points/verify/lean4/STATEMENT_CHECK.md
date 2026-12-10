# Statement Fidelity Check: Herr-Rehn-Schurmann Conjecture 21 (Core Points)

## 1. Original Conjecture
Katrin Herr, Thomas Rehn, and Achill Schurmann, *On lattice-free orbit polytopes*, Discrete Comput. Geom. **53** (2015), no. 1, 144-172 (`arXiv:1401.3638v2`), **Conjecture 21**.
An integral vector `u in Z^n` is a `G`-core point for a permutation group `G <= S_n` if `conv(G * u) cap Z^n = G * u`. Conjecture 21 asserts that a transitive permutation group `G <= S_n` (`n >= 2`) has finitely many core points modulo integer translations by the all-ones vector `1` if and only if `G` acts transitively on unordered pairs of distinct coordinates (2-homogeneity).

## 2. Formal Lean 4 Statement
Key definitions (`HerrRehn/Basic.lean` L105-L139) and headline theorems (`HerrRehn/MainTheorem.lean` L19-L21, L39-L41, L51-L55):

```lean
-- HerrRehn/Basic.lean:L105-L139
def IsCorePoint (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) : Prop :=
  ∀ y : Fin n → ℤ, intCastVec y ∈ convexHull ℝ (orbitReal G u) → y ∈ orbitInt G u

def modOnesRel (u v : Fin n → ℤ) : Prop := ∃ t : ℤ, u = v + t • onesInt n

def FiniteCorePointsModOnes (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  Set.Finite (Quotient.mk (modOnesSetoid n) '' {u : Fin n → ℤ | IsCorePoint G u})

def IsTransitive (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ x y : Fin n, ∃ g ∈ G, g x = y

def IsTwoHomogeneous (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → c ≠ d →
    ∃ g ∈ G, ({g a, g b} : Finset (Fin n)) = {c, d}

-- HerrRehn/MainTheorem.lean:L39-L41 (Conjecture 21 equivalence)
theorem theorem1_conjecture21 (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) :
    FiniteCorePointsModOnes G ↔ IsTwoHomogeneous G

-- HerrRehn/MainTheorem.lean:L51-L55 (combined with layer-one infinitude)
theorem theorem1_full (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) :
    (FiniteCorePointsModOnes G ↔ IsTwoHomogeneous G) ∧
    (¬ IsTwoHomogeneous G →
      Set.Infinite {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u})
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `5,136` library LOC (`+ 1,100` audit LOC = `6,236` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `33/33` audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build HerrRehn && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do `IsCorePoint`, `FiniteCorePointsModOnes`, `IsTwoHomogeneous`, and `theorem1_conjecture21` faithfully capture Herr-Rehn-Schurmann Conjecture 21 for all transitive permutation groups of degree `n >= 2` without any hidden restriction (such as primitivity or affine structure)?

- **Zenodo Preprint (v3.1):** https://doi.org/10.5281/zenodo.25021470
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/herr-rehn-schurmann-core-points/VERIFICATION.md
