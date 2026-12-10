# Statement Fidelity Check: Wooltorton-Brown-Colbeck Conjectures 1 & 2 (MABK Randomness)

## 1. Original Conjecture
Lewis Wooltorton, Peter Brown, and Roger Colbeck, *Expanding bipartite Bell inequalities for maximum multi-partite randomness*, Quantum **9** (2025), 1930 (`arXiv:2308.07030`), **Conjectures 1 & 2**.
For every even number of parties `N >= 2` with binary inputs/outputs under the MABK Bell inequality (classical bound `1`, quantum maximum `S = 2^{(N-1)/2}`), Conjecture 1 asserts that their explicit GHZ strategy attains the exact maximum MABK score `m_N^*` compatible with uniform outcomes at input `0^N`, and Conjecture 2 asserts that their family attains the exact maximum joint Shannon entropy `r_N(s)` at input `0^N` over all quantum strategies of score `s in (1, S]`.

## 2. Formal Lean 4 Statement
Key definitions (`WooltortonMabk/QuantumBound.lean` L325-L329, L359-L364; `Boundary.lean` L1062) and headline theorem extracts (`MainTheorem.lean` L45-L67, L176-L216):

```lean
-- WooltortonMabk/QuantumBound.lean:L325-L329, L359-L364 & Boundary.lean:L1062
structure QuantumStrategy (N : ℕ) where
  dim : Fin N → ℕ
  dim_pos : ∀ k : Fin N, 0 < dim k
  povm : ∀ k : Fin N, Bool → BinaryPOVM (dim k)
  state : DensityMatrix (TensorIdx dim)
noncomputable def parityExp {N : ℕ} (S : QuantumStrategy N) : ℝ := (S.state.mat * S.parityOp).trace.re
noncomputable def mabkScore {N : ℕ} (S : QuantumStrategy N) : ℝ := (S.state.mat * S.mabkOp).trace.re
noncomputable def mStar (N : ℕ) : ℝ := wbcScore N 0

-- WooltortonMabk/MainTheorem.lean:L45-L67 (Theorem 1: parity-score boundary; first conjunct shown)
theorem theorem_1_parity_boundary (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    (∀ S : QuantumStrategy N,
      -1 ≤ S.parityExp ∧ S.parityExp ≤ 1 ∧
      -mabkF N (-S.parityExp) ≤ S.mabkScore ∧ S.mabkScore ≤ mabkF N S.parityExp) ∧
    -- plus pure N-qubit GHZ boundary attainment, full region attainment, strict concavity, and duality

-- WooltortonMabk/MainTheorem.lean:L176-L216 (Theorem 2: Conjectures 1 & 2; core bounds shown)
theorem theorem_2_conjectures_1_and_2 (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    (1 < mStar N ∧ mStar N < mabkS N ∧ mStar N = mabkF N 0 ∧
      mStar N = mabkS N * mabkH N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ∧
      (∀ S : QuantumStrategy N,
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) → S.mabkScore ≤ mStar N) ∧
      -- plus parityExp = 0 bound and exact wbcStrategy attainment at mStar N) ∧
    -- Part 2(a): plateau N bits on (1, mStar N], Part 2(b): curved branch on (mStar N, mabkS N]:
    (∀ s : ℝ, mStar N < s → s ≤ mabkS N →
      ∃! φ_s : ℝ, φ_s ∈ wbcSegment N ∧ wbcScore N φ_s = s ∧
        (∀ S : QuantumStrategy N, s ≤ S.mabkScore →
          jointEntropy N (S.prob (fun _ => false)) ≤
            ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2)))
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `6,622` library LOC (`+ 170` audit LOC = `6,792` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `45/45` audited declarations (including concrete `N = 2, 4, 6` controls) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build WooltortonMabk && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do `QuantumStrategy` (finite-dimensional tensor-product strategies), `mabkScore`, `jointEntropy`, and `theorem_2_conjectures_1_and_2` faithfully match the MABK normalization and randomness-vs-score trade-off of Wooltorton-Brown-Colbeck (2025) Conjectures 1 and 2 (and does finite-dimensionality capture the paper's tensor-product scope cleanly)?

- **Zenodo Preprint (v2.0):** https://doi.org/10.5281/zenodo.25022470
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/wooltorton-brown-colbeck-mabk-randomness/VERIFICATION.md
