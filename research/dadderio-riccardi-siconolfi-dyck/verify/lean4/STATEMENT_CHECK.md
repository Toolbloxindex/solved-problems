# Statement Check: D'Adderio-Riccardi-Siconolfi Conjectures 11.1, 11.3, and 11.4

Target: Conjectures 11.1, 11.3, and 11.4 (Section 11) of Michele D'Adderio, Roberto Riccardi, and Viola Siconolfi, *"Chromatic functions, interval orders and increasing forests"*, *Combinatorial Theory* **5** (2025), no. 1 (`doi:10.5070/C65165016`, `arXiv:2311.09685v1`), asking for the type-1 quasisymmetric power-sum (`Ψ_α`) expansions of the forest-level function `ω R_{G, S}[X]` (Conjecture 11.4) and the chromatic quasisymmetric function `ω χ_G[X; q]` (Conjecture 11.1) on interval graphs, and the composition symmetry `N_{G, α}(q) = N_{G, λ(α)}(q)` on Dyck graphs (Conjecture 11.3). All three conjectures are proved completely in Tomás Correia (2026), *"Quasisymmetric Power-Sum Expansions and Composition Symmetry for Interval and Dyck Graphs"* (`doi:10.5281/zenodo.25075825`), generalizing Conjectures 11.4 and 11.1 to all naturally labelled co-comparability graphs, giving two independent first-principles proofs of Conjecture 11.3 (via Shareshian-Wachs symmetry and via the Abreu-Nigro modular law), recovering Athanasiadis's power-sum formula, and certifying sharpness on minimal counterexamples.

## Verbatim Lean 4 Declarations (`DAdderioDyck`, standard axioms only)

```lean
def IsCoComp {n : ℕ} (G : LabelledGraph n) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ G.Adj i j → ¬ G.Adj j k → ¬ G.Adj i k
def IsIntervalGraph {n : ℕ} (G : LabelledGraph n) : Prop :=
  ∀ i k j : Fin n, i < k → k ≤ j → G.Adj i j → G.Adj i k
def IsDyckGraph {n : ℕ} (G : LabelledGraph n) : Prop :=
  IsIntervalGraph G ∧ IsIntervalGraph (graphFlip G)

def R_G_S_over (R : Type*) [CommRing R] {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (S : Finset (Fin n × Fin n)) : MvPowerSeries ℕ R := ...
def chiG {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] : MvPowerSeries ℕ (Polynomial ℚ) := ...
noncomputable def NPoly {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n) :
    Polynomial ℤ := ∑ σ ∈ NSet G α, Polynomial.X ^ (invTilde G σ)

theorem conj_11_4_cocomp {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) {S : Finset (Fin n × Fin n)} (hS : S ⊆ edgeSet G) :
    omegaQSym ℚ n (R_G_S G S) =
      ∑ α : Composition n,
        ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
          (α.zComp : ℚ)) • Psi_basis ℚ α

theorem conj_11_1_cocomp {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ α : Composition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α) •
          Psi_basis (Polynomial ℚ) α

theorem conj_11_3_dyck_proof1 {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : Composition n) : NPoly G α = NPoly G α.lambdaOf

theorem athanasiadis_power_sum_formula {n : ℕ} (hn : 0 < n) {G : LabelledGraph n}
    [DecidableRel G.Adj] (hG : IsDyckGraph G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ lam : Partition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (lam.toComp.zComp : ℚ)) * NPolyQ G lam.toComp) •
          p_basis (Polynomial ℚ) lam

theorem conj_11_3_dyck_proof2 {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : Composition n) : NPoly G α = NPoly G α.lambdaOf

theorem claw_sharpness :
    IsIntervalGraph clawGraph ∧ ¬ IsDyckGraph clawGraph ∧
      NPoly clawGraph comp13 ≠ NPoly clawGraph comp13.lambdaOf
```

## Fidelity Map to Published Conjectures & Manuscript

- **Graph classes, statistics, and `QSym_n` (`Graphs.lean`, `PermStats.lean`, `QSym.lean`):** `IsCoComp`, `IsIntervalGraph`, `IsDyckGraph`, `HessenbergFn`, `NSet`, `NPoly`, `M_basis`, `L_basis`, `Psi_basis`, `p_basis` (via actual `MvPowerSeries` products), and `omegaQSym` match Section 2 of the manuscript verbatim. External prerequisites are proved from first principles: `alexandersson_sulzgruber` (Theorem 2.1), `p_eq_sum_Psi` (Eq. (2.3)), `sym_eq_sum_p`, and `omegaQSym_L_basis` / `omegaQSym_Psi_basis` / `omegaQSym_p_basis`.
- **Conjectures 11.4 and 11.1 (`Involution.lean`, `MainQSymTheorems.lean`):** `phiSeg_spec` and `PhiPerm_spec` formalize the sign-reversing, inversion-set-preserving involution on unimodal permutations; `omega_R_G_S_fundamental` (Lemma 3.1) yields `conj_11_4_cocomp` / `conj_11_4_interval` (Theorem 1) and `conj_11_1_cocomp` / `conj_11_1_interval` (Corollary 2).
- **Conjecture 11.3, Proof 1 (`MainQSymTheorems.lean`):** `chiG_isSym_of_dyck` proves Shareshian-Wachs Theorem 4.5 from first principles via the alternating-path color-swap involution; `conj_11_3_from_sym`, `conj_11_3_dyck_proof1`, and `athanasiadis_power_sum_formula` establish Theorem 3 and Eq. (1.1).
- **Conjecture 11.3, Proof 2 (`AbreuNigro.lean`, `ModularLaw.lean`):** `type1_modular_orbit` and `type1_modular_law` prove Proposition 4.1 on arbitrary 2-element twin orbits; `blockwise_decomp` and `flip_identity_dyck` prove Lemma 4.2; `hessenberg_type1_modular` and `hessenberg_type2_modular` prove Theorem 4(b); `clique_union_formula` proves Proposition 4.3; `abreu_nigro_uniqueness` proves Abreu-Nigro Theorem 1.1 from first principles, yielding `conj_11_3_dyck_proof2` (Theorem 4) and `dyck_flip_invariance` (Remark 4.4).
- **Sharpness (`Sharpness.lean`):** `claw_NPoly_31` (`3 + 6q`), `claw_NPoly_13` (`3q + 6q^2`), and `claw_sharpness` certify Example 5.1; `nonCoComp_lhs_coeff` (`1 + q`), `nonCoComp_rhs_coeff` (`1 + (4/3)q`), `nonCoComp_refutes_conj_11_1`, and `nonCoComp_refutes_conj_11_4` (witness `S = ∅`) certify Example 5.2 via kernel-checked proofs only.
