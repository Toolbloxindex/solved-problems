# Lean 4 Verification Report: Exact Quantum Parity Boundary and Randomness Trade-off for Even-Party MABK Bell Inequalities

## 1. Executive Summary

This Lean 4 formalization provides a complete, machine-checked, unconditional proof of **Theorem 1** (the exact quantum MABK score vs. all-zero parity boundary) and **Theorem 2** (complete resolution of **Conjectures 1 and 2** of Lewis Wooltorton, Peter Brown, and Roger Colbeck, *Device-independent quantum key distribution with arbitrarily small nonlocality* / *Tight analytic bound on the trade-off between device-independent randomness and nonlocality*, `arXiv:2308.07030v3`) for **all even party counts `N ≥ 2`**.

Reference manuscript: Zenodo DOI `10.5281/zenodo.25022470`.

For every even integer `N ≥ 2`, with `S = 2^{(N-1)/2}`, `β = (N-1)π/4`, `K = N+1`, `η = (-1)^{N/2+1}`, `δ = √2 cos β ∈ {-1, 1}`, `H(u) = cos^K u + η sin^K u`, and
$$F(\gamma) = S \cdot H\!\left(\frac{\arccos(\delta \gamma) - \pi / 4}{N + 1}\right),$$
the formalization establishes from first principles:

1. **Theorem 1 (Exact Quantum Parity Boundary):** Every finite-dimensional `N`-party tensor-product quantum strategy (arbitrary local finite dimensions, arbitrary binary POVMs, arbitrary mixed state `ρ`) satisfies `-F(-γ) ≤ ⟨M_N⟩ ≤ F(γ)` where `γ = ⟨A_0⟩ ∈ [-1, 1]`. Every upper-boundary point `(γ, F(γ))` is attained by an explicit pure projective `N`-qubit GHZ strategy with Born distribution `p(a | 0^N) = (1 + (-1)^{|a|} γ) / 2^N`, every point in the closed region `{(γ, s) : -F(-γ) ≤ s ≤ F(γ)}` is attained by an explicit finite-dimensional quantum strategy, `F` is strictly concave on `[-1, 1]`, and exact shifted torus norm duality holds throughout `(0, π)`.
2. **Theorem 2 (Resolution of Conjectures 1 and 2):**
   - **Conjecture 1:** The exact maximum MABK score achievable with a uniform output distribution at input `0^N` (or zero parity expectation `⟨A_0⟩ = 0`) is `m_N^* = s_N(0) = F(0) = S · H(π / (4(N+1))) ∈ (1, S)`, attained by the literal Wooltorton-Brown-Colbeck Eq. (31) pure `N`-qubit GHZ strategy at `φ = 0`.
   - **Conjecture 2:** For every nonlocal score `s ∈ (1, S]`, the exact maximum joint Shannon entropy `H(A | 0^N)` (in bits) over all finite-dimensional quantum strategies attaining score `s` equals `N` bits on the plateau `(1, m_N^*]` and `(N - 1) + H_bin((1 - sin(N φ_s)) / 2) = (N - 1) + H_bin((1 + γ_s) / 2)` (with `F(γ_s) = s`) on the curved branch `(m_N^*, S]`, attained throughout by explicit pure `N`-qubit GHZ strategies.
3. **Concrete Verified Controls (`N = 2, 4, 6`):** Explicit machine-checked identities and rational brackets for `N = 2` (CHSH: `S = √2`, `m_2^* = F_2(0) = 3√3 / 4 ∈ (1.299, 1.300)`, `F_2(1/√2) = √2`, `F_2(-1) = 1`, `F_2(1) = 5/4`), `N = 4` (`S = 2√2`, `m_4^* = 2√2 (cos^5(π/20) - sin^5(π/20)) ∈ (2.65, 2.67)`), and `N = 6` (`S = 4√2`, `m_6^* = 4√2 (cos^7(π/28) + sin^7(π/28)) ∈ (5.40, 5.42)`).

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/Audit.lean` |
| Total Library LOC (5 `.lean` files) | `6,622` LOC (`6,792` LOC including `scripts/Audit.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `99.83s` (`2,970` Lake jobs, exit code `0`, `0` warnings, `0` info messages) |
| Audit Script Time (`scripts/Audit.lean`) | `3.83s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `103.66s` |
| Kernel Axioms (`#print axioms`, 45 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits in library sources (`0` non-`#print axioms` hits in `scripts/Audit.lean`) |
| Em-Dash Scan (`U+2014`) | `0` hits across all `.lean` and `.md` files |

Every step is formally proved from the literal finite-dimensional `N`-party tensor-product quantum strategy model (density matrices + binary POVMs), including a self-contained Halmos POVM dilation, a self-contained finite-dimensional unitary spectral theorem over `ℂ`, and the full multi-angle torus collapse and trigonometric variational analysis, with zero external axioms and zero unproven assumptions.

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build WooltortonMabk --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean
```

Note: `lakefile.toml` specifies `moreLeanArgs = ["-DwarningAsError=true"]` on the `WooltortonMabk` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove any local `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `WooltortonMabk/Trigonometry.lean` | 2,387 | Core even-party MABK definitions (`mabkS`, `mabkBeta`, `mabkK`, `mabkEta`, `mabkDelta`, `mabkH`, `mabkD`, `mabkV`, `mabkU`, `mabkQ`, `mabkF`), 4-residue `N mod 8` trigonometric classification, complex MABK polynomial `mabkP` and expansion `mabkP_eq_sum`, canonical diagonal curve `mabkFcurve`, diagonal angle map `alphaDiag` (`mabkP_alphaDiag`, `unit_circle_diag_mem_gamma`), strict two-angle collapse on `T^N` (`strict_angle_reduction`, `torus_bound_eq_diag`), analytic monotonicity and exact `cos(π/5)` / tangent bounds, and directional support theorem with strict interior uniqueness (`directional_support_le`). |
| `WooltortonMabk/Boundary.lean` | 1,841 | Strict positivity of `q'(ψ)` and strict monotonicity of `q(ψ) = D(u(ψ)) / sin ψ` on `(0, π)` across all even `N ≥ 2` (`hasDerivAt_mabkQ_pos`, `mabkQ_strictMonoOn`), unimodality of the shifted support functional (`shifted_support_le`), exact shifted torus operator-norm duality (`shifted_torus_bound`), exact derivative and strict concavity of `F` on `[-1, 1]` (`hasDerivAt_mabkF`, `mabkF_strictConcaveOn`), endpoint supporting-line duality (`parity_boundary_of_supporting_lines`), exact correspondence with the Wooltorton-Brown-Colbeck strategy family `s_N(φ)` and threshold `m_N^* = s_N(0) = F(0)` (`wbcScore_eq_mabkH`, `mStar_eq_F_zero`, `one_lt_mStar`, `mStar_lt_mabkS`, `existsUnique_wbcPhi`, `parity_lb_of_score_gt_mStar`), binary and joint Shannon entropy in bits, and the exact parity chain-rule inequality and equality (`jointEntropy_le_N`, `jointEntropy_uniform`, `jointEntropy_le_parity_bound`, `jointEntropy_parity_uniform`). |
| `WooltortonMabk/QuantumBound.lean` | 1,802 | Finite-dimensional `N`-party tensor-product Hilbert space (`TensorIdx`, `tensorProd`), Kronecker algebra (`tensorProd_mul`, `tensorProd_posSemidef`, `tensorProd_sum_bool`, `tensorProd_sum_parity`), `BinaryPOVM`, `DensityMatrix`, `QuantumStrategy`, Born probabilities and physical soundness (`prob_nonneg`, `sum_prob`, `parityExp_eq_sum_prob`, `abs_parityExp_le_one`), self-contained Halmos POVM dilation to projective reflections (`halmosDilation`, preserving `prob`, `parityExp`, `mabkScore`), self-contained finite-dimensional unitary spectral theorem over `ℂ` (`unitary_diagonalization`), Werner-Wolf commuting-unitary shifted spectral bound (`shifted_mabk_projective_bound`, `shifted_mabk_quantum_bound`), full quantum parity boundary (`quantum_parity_boundary_upper`, `quantum_parity_boundary_lower`), explicit `N`-qubit equatorial-Pauli GHZ realizations (`ghzStrategy`, `upperBoundaryStrategy`, `wbcStrategy`, `exists_uniform_ghzStrategy`), and convex block-sum strategy mixtures (`mixStrategy`, `exists_strategy_of_mem_region`). |
| `WooltortonMabk/MainTheorem.lean` | 588 | Unified headline theorems **`theorem_1_parity_boundary`** and **`theorem_2_conjectures_1_and_2`** for all even `N ≥ 2`, plus concrete verified controls **`control_N2`**, **`control_N4`**, and **`control_N6`**. |
| `WooltortonMabk.lean` | 4 | Root library aggregator importing all 4 modules. |
| `scripts/Audit.lean` | 170 | Independent `#print axioms` audit on 45 declarations plus 5 explicit headline type-signature and concrete control `example` checks (`N = 2, 4, 6`). |
| **Total** | **6,792** | (`6,622` library LOC + `170` audit script LOC) |

---

## 4. Literal Quantum Model Definition (`WooltortonMabk/QuantumBound.lean`)

The finite-dimensional `N`-party tensor-product quantum strategy model is defined directly over arbitrary local Hilbert-space dimensions `dim : Fin N → ℕ` (`dim k > 0`), arbitrary local binary POVMs `BinaryPOVM (dim k)`, and arbitrary multipartite density matrices `DensityMatrix (TensorIdx dim)`:

```lean
abbrev TensorIdx {N : ℕ} (d : Fin N → ℕ) := ∀ k : Fin N, Fin (d k)

def tensorProd {N : ℕ} {d : Fin N → ℕ}
    (B : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    Matrix (TensorIdx d) (TensorIdx d) ℂ :=
  fun i j => ∏ k : Fin N, B k (i k) (j k)

structure BinaryPOVM (m : ℕ) where
  E0 : Matrix (Fin m) (Fin m) ℂ
  E1 : Matrix (Fin m) (Fin m) ℂ
  pos0 : E0.PosSemidef
  pos1 : E1.PosSemidef
  sum_eq_one : E0 + E1 = 1

structure DensityMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mat : Matrix ι ι ℂ
  pos : mat.PosSemidef
  trace_eq_one : mat.trace = 1

structure QuantumStrategy (N : ℕ) where
  dim : Fin N → ℕ
  dim_pos : ∀ k : Fin N, 0 < dim k
  povm : ∀ k : Fin N, Bool → BinaryPOVM (dim k)
  state : DensityMatrix (TensorIdx dim)
```

---

## 5. Exact Headline Theorem Signatures & Concrete Controls (`WooltortonMabk/MainTheorem.lean`)

### Theorem 1 (Exact Quantum Parity Boundary for All Even `N ≥ 2`)

```lean
theorem theorem_1_parity_boundary (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    (∀ S : QuantumStrategy N,
      -1 ≤ S.parityExp ∧ S.parityExp ≤ 1 ∧
      -mabkF N (-S.parityExp) ≤ S.mabkScore ∧ S.mabkScore ≤ mabkF N S.parityExp) ∧
    (∀ γ : ℝ, -1 ≤ γ → γ ≤ 1 →
      ∃ S : QuantumStrategy N,
        S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
        S.parityExp = γ ∧ S.mabkScore = mabkF N γ ∧
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = (1 + paritySign a * γ) / (2 : ℝ) ^ N)) ∧
    (∀ γ s : ℝ, -1 ≤ γ → γ ≤ 1 → -mabkF N (-γ) ≤ s → s ≤ mabkF N γ →
      ∃ S : QuantumStrategy N, S.parityExp = γ ∧ S.mabkScore = s) ∧
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (mabkF N) ∧
    (∀ γ : ℝ, -1 < γ → γ < 1 →
      HasDerivAt (mabkF N) (mabkS N * mabkDelta N * mabkQ N (Real.arccos (mabkDelta N * γ))) γ) ∧
    mabkF N (mabkDelta N / Real.sqrt 2) = mabkS N ∧
    (∀ γ : ℝ, mabkF N γ ≤ mabkS N) ∧
    (∀ ψ : ℝ, 0 < ψ → ψ < Real.pi →
      (∀ w : Fin N → ℂ, (∀ k, ‖w k‖ = 1) →
        ‖mabkP N w - ((mabkS N * mabkDelta N * mabkQ N ψ : ℝ) : ℂ)‖ ≤
          mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ)) ∧
      ‖mabkP N (fun _ => Complex.exp (Complex.I * (alphaDiag N (mabkU N ψ) : ℂ))) -
          ((mabkS N * mabkDelta N * mabkQ N ψ : ℝ) : ℂ)‖ =
        mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ))
```

### Theorem 2 (Resolution of Conjectures 1 and 2 for All Even `N ≥ 2`)

```lean
theorem theorem_2_conjectures_1_and_2 (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    (1 < mStar N ∧ mStar N < mabkS N ∧
      mStar N = mabkF N 0 ∧
      mStar N = mabkS N * mabkH N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ∧
      (∀ S : QuantumStrategy N,
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) →
        S.mabkScore ≤ mStar N) ∧
      (∀ S : QuantumStrategy N, S.parityExp = 0 → S.mabkScore ≤ mStar N) ∧
      ((wbcStrategy N (by omega) 0).IsProjective ∧
        (∀ k, (wbcStrategy N (by omega) 0).dim k = 2) ∧
        (wbcStrategy N (by omega) 0).mabkScore = mStar N ∧
        (wbcStrategy N (by omega) 0).parityExp = 0 ∧
        (∀ a : Fin N → Bool,
          (wbcStrategy N (by omega) 0).prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) ∧
        jointEntropy N ((wbcStrategy N (by omega) 0).prob (fun _ => false)) = (N : ℝ))) ∧
    (∀ s : ℝ, 1 < s → s ≤ mStar N →
      (∀ S : QuantumStrategy N, S.mabkScore = s →
        jointEntropy N (S.prob (fun _ => false)) ≤ (N : ℝ)) ∧
      (∃ S : QuantumStrategy N,
        S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
        S.mabkScore = s ∧ S.parityExp = 0 ∧
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) ∧
        jointEntropy N (S.prob (fun _ => false)) = (N : ℝ))) ∧
    (∀ s : ℝ, mStar N < s → s ≤ mabkS N →
      ∃! φ_s : ℝ, φ_s ∈ wbcSegment N ∧ wbcScore N φ_s = s ∧
        let γ_s := -Real.sin ((N : ℝ) * φ_s)
        (-1 ≤ γ_s ∧ γ_s ≤ 1) ∧
        mabkF N γ_s = s ∧
        (∀ S : QuantumStrategy N, s ≤ S.mabkScore →
          jointEntropy N (S.prob (fun _ => false)) ≤
            ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2) ∧
          jointEntropy N (S.prob (fun _ => false)) ≤
            ((N : ℝ) - 1) + binEntropy ((1 + γ_s) / 2)) ∧
        ((wbcStrategy N (by omega) φ_s).IsProjective ∧
          (∀ k, (wbcStrategy N (by omega) φ_s).dim k = 2) ∧
          (wbcStrategy N (by omega) φ_s).mabkScore = s ∧
          (wbcStrategy N (by omega) φ_s).parityExp = γ_s ∧
          jointEntropy N ((wbcStrategy N (by omega) φ_s).prob (fun _ => false)) =
            ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2)))
```

### Concrete Verified Controls (`N = 2, 4, 6`)

```lean
theorem control_N2 :
    mabkS 2 = Real.sqrt 2 ∧ mabkK 2 = 3 ∧ mabkEta 2 = 1 ∧ mabkDelta 2 = 1 ∧
    mStar 2 = 3 * Real.sqrt 3 / 4 ∧ mabkF 2 0 = 3 * Real.sqrt 3 / 4 ∧
    mabkF 2 (1 / Real.sqrt 2) = Real.sqrt 2 ∧ mabkF 2 (-1) = 1 ∧ mabkF 2 1 = 5 / 4 ∧
    (1299 : ℝ) / 1000 < mStar 2 ∧ mStar 2 < 1300 / 1000

theorem control_N4 :
    mabkS 4 = 2 * Real.sqrt 2 ∧ mabkK 4 = 5 ∧ mabkEta 4 = -1 ∧ mabkDelta 4 = -1 ∧
    mStar 4 = 2 * Real.sqrt 2 * ((Real.cos (Real.pi / 20)) ^ 5 - (Real.sin (Real.pi / 20)) ^ 5) ∧
    mabkF 4 (-1 / Real.sqrt 2) = 2 * Real.sqrt 2 ∧
    (265 : ℝ) / 100 < mStar 4 ∧ mStar 4 < 267 / 100

theorem control_N6 :
    mabkS 6 = 4 * Real.sqrt 2 ∧ mabkK 6 = 7 ∧ mabkEta 6 = 1 ∧ mabkDelta 6 = -1 ∧
    mStar 6 = 4 * Real.sqrt 2 * ((Real.cos (Real.pi / 28)) ^ 7 + (Real.sin (Real.pi / 28)) ^ 7) ∧
    mabkF 6 (-1 / Real.sqrt 2) = 4 * Real.sqrt 2 ∧
    (540 : ℝ) / 100 < mStar 6 ∧ mStar 6 < 542 / 100
```

---

## 6. Exact Kernel Axiom Audit (`scripts/Audit.lean`)

Running `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean` exited with code `0`, `0` warnings, in `3.83s`, printing:

```text
'WooltortonMabk.theorem_1_parity_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.theorem_2_conjectures_1_and_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.control_N2' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.control_N4' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.control_N6' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.mabkP_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.mabkP_alphaDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.unit_circle_diag_mem_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.strict_angle_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.torus_bound_eq_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.directional_support_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.hasDerivAt_mabkQ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.mabkQ_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.shifted_support_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.shifted_torus_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.hasDerivAt_mabkF' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.mabkF_strictConcaveOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.parity_boundary_of_supporting_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.wbcScore_eq_mabkH' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.mStar_eq_F_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.one_lt_mStar' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.mStar_lt_mabkS' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.existsUnique_wbcPhi' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.parity_lb_of_score_gt_mStar' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.jointEntropy_le_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.jointEntropy_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.jointEntropy_le_parity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.jointEntropy_parity_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.tensorProd_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.QuantumStrategy.prob_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.QuantumStrategy.sum_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.QuantumStrategy.parityExp_eq_sum_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.QuantumStrategy.abs_parityExp_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.QuantumStrategy.halmosDilation_isProjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.QuantumStrategy.halmosDilation_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.QuantumStrategy.halmosDilation_mabkScore' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.unitary_diagonalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.shifted_mabk_projective_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.shifted_mabk_quantum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.quantum_parity_boundary_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.quantum_parity_boundary_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.upperBoundaryStrategy_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.wbcStrategy_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.exists_uniform_ghzStrategy' depends on axioms: [propext, Classical.choice, Quot.sound]
'WooltortonMabk.exists_strategy_of_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound]
```
