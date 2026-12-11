# Statement Fidelity Check: `ChristandlPPT2` (v3.0)

Paper: `christandl-ppt2-d4-clifford` v3.0 (`10.5281/zenodo.25098858`; concept `10.5281/zenodo.25076156`)
Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`

## Paper-to-Lean Fidelity Map

| Paper Result | Lean Declaration | Fidelity Notes |
| --- | --- | --- |
| Defs 1.1-1.3, Eq. (2.2) | `choi_compose_clifford_sp2` | Exact `4 • choi (Φ₂ ∘ₗ Φ₁)` expansion for all `T : GL (Fin 4) ℂ` |
| Lemma 1.4 (`lem:clifford`) | `lemma1_clifford_ball` | Singular-marginal `ker(F₀) ⊆ ker(F_k)` and `∑ F_k F₀⁺ F_k ≼ F₀` |
| Lemma 1.5 (`lem:master`) | `lemma2_operator_ball` | Singular-marginal operator ball via Kadison-Schwarz + Hahn-Banach |
| Prop 2.1 (`prop:werner`) | `prop_werner_sharpness`, `prop_clifford_ball_separation` | Exact Werner sharpness (`∀ d ≥ 2`) and `3/40 > 1/15` separation |
| Theorem A (`thm:A`) | `theoremA_case1`, `theoremA_case2`, `theoremA_one_sided_spin_factor`, `theoremA_self_compose` | Both one-sided spin-factor cases + self-composition |
| Theorem B (`thm:B`), Cor 1.6 | `theoremB_cs`, `theoremB_mu`, `corollary_gl15` | Full `(c, s)` criterion, `μ₁ μ₂ ≤ 1`, and `GL_15(ℝ)` mixing |
| Prop 3.1 (`prop:blindspot`) | `prop_blindspot_pure_norms`, `prop_blindspot_rank1_output`, `prop_blindspot_dephasing` | Pure norms `1` & `2`, rank-1 obstruction, dephasing sharpness |
| Theorem C (`thm:C`) | `theoremC_low_birank_and_local_rank3` | Explicit hypotheses `RankLeFourPPTDichotomy` + `PPT2Dim3` |
| Theorem D (`thm:D`) | `theoremD_reduction_ball` | Universal `m`-dim reduction-map ball `∑ A_α F₀⁺ A_α ≼ (m - 1) F₀` |
| Cor 1.7 (`cor:qubit-d4`) | `corollary_qubit_wire_ppt2`, `corollary_d4_total_bound_left`, `corollary_d4_total_bound_right` | Qubit-wire `PPT²` + `SF + SE ≼ 3 F₀`, `SG + SH ≼ 3 G₀` |
| Theorem E (`thm:E`) | `theoremE_part1_Aplus_left`, `theoremE_part1_Aplus_right`, `theoremE_part1_scalar`, `theoremE_part2_Aprime` | Open-neighborhood `A⁺` (left/right/scalar) & pure-`sp(2)` dual `A'` |
| Theorem F (`thm:F`) | `theoremF_part1_cartan_deflation`, `theoremF_part2_horodecki_pbit_sq` | Cartan deflation + exact `Horodecki_Pbit_R8² ∈ EB`, `∑ |γ_ℓ| = 1` |
| Theorem G (`thm:G`) | `theoremG_part1_cp_ppt`, `theoremG_part2_witness_nogo` | Universal `R_BH ∘ Φ₂ ∘ Φ₁` CP+PPT & `O(5)` locally filtered no-go |
| Theorem H(1) (`thm:H`) | `theoremH_part1_separable_bound`, `theoremH_part1_sharp` | `stateSE C T _ ≼ 2 • stateF0 C T` on `Sep(ℂ^d ⊗ ℂ^4)`, sharp on dephasing |
| Theorem H(2) (`thm:H`) | `theoremH_part2_witness` | Pure-kernel `C_int`: `PosDef`, `TB PosDef`, `Tr = 80034`, `¬(SE ≼ 2 F₀)`, `¬Sep`, BH/CCNR/CMC |
| Example 5.3 (`ex:bt22`) | `example_bt22_falsification` | Exact `0/1/2` matrix `xBT` PPT while cross-block `mQP_BT` is NPT |

## Verbatim Core Lean Signatures (`#check` Output)

```lean
@lemma1_clifford_ball : ∀ {d : ℕ} (F₀ : Mat d) (F : Fin 5 → Mat d), Matrix.IsHermitian F₀ →
  (∀ k, (F k).IsHermitian) → (kron F₀ 1 + ∑ k, kron (F k) (gamma k)).PosSemidef →
  ∃ hF0 : F₀.PosSemidef, (∀ k v, F₀ *ᵥ v = 0 → F k *ᵥ v = 0) ∧ LoewnerLE (∑ k, F k * psdPinv F₀ hF0 * F k) F₀
@lemma2_operator_ball : ... → 0 ≤ α → 0 ≤ β → α * β ≤ 1 →
  LoewnerLE (∑ k, A k * psdPinv P hP * A k) (α • P) → LoewnerLE (∑ k, B k * psdPinv Q hQ * B k) (β • Q) →
  ChristandlPPT2.IsSeparable (kron P Q + ∑ k, kron (A k) (B k))
@theoremD_reduction_ball : ∀ {d m : ℕ}, 0 < m → ∀ (C : BiMat d m) (hC : C.PosSemidef),
  (partialTransposeB C).PosSemidef → ... →
  (∀ α v, F₀ *ᵥ v = 0 → A α *ᵥ v = 0) ∧ LoewnerLE (∑ α, A α * psdPinv F₀ hF0 * A α) ((↑m - 1) • F₀)
@corollary_qubit_wire_ppt2 : ∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 2) (Φ₂ : Mat 2 →ₗ[ℂ] Mat d₂),
  IsPPT Φ₁ → IsPPT Φ₂ → IsEntanglementBreaking (Φ₂ ∘ₗ Φ₁)
@theoremE_part1_Aplus_left : ... → 0 < θ → θ ≤ 1 →
  LoewnerLE ((1 - 2 * θ / 3)⁻¹ • SF Φ₁ T ⋯ + (3 / θ) • SE Φ₁ T ⋯) (F0 Φ₁ T) → IsEntanglementBreaking (Φ₂ ∘ₗ Φ₁)
theoremF_part2_horodecki_pbit_sq : have β := 17 - 12 * √2;
  4 • choi (phiPbit ∘ₗ phiPbit) = ↑β • Dcl + ↑(1 - β) • R_Lem2 ∧
  ∑ ℓ, |pbitResCoeff ℓ| = 1 ∧ ChristandlPPT2.IsSeparable R_Lem2 ∧ IsEntanglementBreaking (phiPbit ∘ₗ phiPbit)
@theoremG_part1_cp_ppt : ∀ {d₁ m : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat m) (Φ₂ : Mat m →ₗ[ℂ] Mat 4),
  IsPPT Φ₁ → IsPPT Φ₂ → IsCP (breuerHallMap ∘ₗ Φ₂ ∘ₗ Φ₁) ∧ IsPPT (breuerHallMap ∘ₗ Φ₂ ∘ₗ Φ₁)
@theoremH_part1_separable_bound : ∀ {d : ℕ} (C : BiMat d 4) (hSep : ChristandlPPT2.IsSeparable C) (T : GL (Fin 4) ℂ),
  LoewnerLE (stateSE C T ⋯) (2 • stateF0 C T)
theoremH_part2_witness : Matrix.PosDef cIntBiMat ∧ Matrix.PosDef (partialTransposeB cIntBiMat) ∧
  Matrix.trace cIntBiMat = 80034 ∧ ¬LoewnerLE (stateSE cIntBiMat 1 ⋯) (2 • stateF0 cIntBiMat 1) ∧
  ¬ChristandlPPT2.IsSeparable cIntBiMat ∧ 0 < (breuerHallWitness * cIntBiMat).trace.re ∧
  0 < (partialTransposeB breuerHallWitness * cIntBiMat).trace.re ∧
  ccnrNorm (80034⁻¹ • cIntBiMat) < 1 ∧ cmcVal (80034⁻¹ • cIntBiMat) < 0
```
