# Statement Check: Chiribella-Davidson-Paulsen-Rahaman (2023) Conjecture 9.7 (`IPT^2` / `PPT^2`)

Target: Conjecture 9.7 (Section 9.1) of Giulio Chiribella, Kenneth R. Davidson, Vern I. Paulsen, and Mizanur Rahaman, *"Positive maps and entanglement in real Hilbert spaces"*, *Ann. Henri Poincare* **24** (2023), `arXiv:2207.02510v2`, proposing that for `K ∈ {ℝ, ℂ}`, the square `Φ ∘ Φ` of every completely positive map `Φ : M_n(K) → M_n(K)` invariant under partial transposition (IPT) is `K`-entanglement breaking. Disproved unconditionally in local dimension `n = 14`, and hence in every dimension `n ≥ 14`, over both `ℝ` and `ℂ` by Tomás Correia (2026), *"An Unconditional Dimension-14 Counterexample to the Real and Complex IPT-Squared Conjecture"* (`doi:10.5281/zenodo.25091375`, v2.0; concept `10.5281/zenodo.25076136`), including an explicit trace-preserving real IPT (hence complex PPT) quantum channel on `M_14(ℝ)` lowering the single-channel record for both the `IPT^2` and `PPT^2` conjectures from `15` to `14` (subsequently superseded in single-channel dimension by `ppt2-ipt2-dim10-single-channel`, `doi:10.5281/zenodo.25113569`, achieving `d = 10`, and extended to unbounded entanglement-breaking index `k + 1` in `pptk-unbounded-eb-index`, `doi:10.5281/zenodo.25118710`).

## Verbatim Lean 4 Declarations (`RealIPT2`, standard axioms only)

```lean
structure RealCPMap (n m : ℕ) where
  numKraus : ℕ
  kraus : Fin numKraus → Matrix (Fin m) (Fin n) ℝ

def apply {n m : ℕ} (Φ : RealCPMap n m) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ r : Fin Φ.numKraus, Φ.kraus r * X * (Φ.kraus r)ᵀ
def choi {n m : ℕ} (Φ : RealCPMap n m) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  fun a b => Φ.apply (Matrix.single a.1 b.1 1) a.2 b.2
def choiC {n m : ℕ} (Φ : RealCPMap n m) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Φ.choi.map Complex.ofReal
def partialTranspose {n m : ℕ} {α : Type*} (C : Matrix (Fin n × Fin m) (Fin n × Fin m) α) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) α := fun a b => C (b.1, a.2) (a.1, b.2)

def IsRealIPT {n m : ℕ} (Φ : RealCPMap n m) : Prop := partialTranspose Φ.choi = Φ.choi
def IsComplexPPT {n m : ℕ} (Φ : RealCPMap n m) : Prop := (partialTranspose Φ.choiC).PosSemidef
def IsTracePreserving {n m : ℕ} (Φ : RealCPMap n m) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, (Φ.apply X).trace = X.trace
def IsComplexSeparable {n m : ℕ} (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : Prop :=
  ∃ (k : ℕ) (a : Fin k → Fin n → ℂ) (b : Fin k → Fin m → ℂ), M = ∑ r : Fin k, prodProjC (a r) (b r)
def IsRealSeparable {n m : ℕ} (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) : Prop :=
  ∃ (k : ℕ) (a : Fin k → Fin n → ℝ) (b : Fin k → Fin m → ℝ), M = ∑ r : Fin k, prodProjR (a r) (b r)
def RealCPMap.IsComplexEB {n m : ℕ} (Φ : RealCPMap n m) : Prop := IsComplexSeparable Φ.choiC
def RealCPMap.IsRealEB {n m : ℕ} (Φ : RealCPMap n m) : Prop := IsRealSeparable Φ.choi

theorem main_dim14_ipt2_counterexample :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε : ℝ, ε₀ ≤ ε →
        (Phi_nonTP ε).IsRealIPT ∧ (Phi_nonTP ε).IsComplexPPT ∧
        ¬ ((Phi_nonTP ε).comp (Phi_nonTP ε)).IsComplexEB ∧
        ¬ ((Phi_nonTP ε).comp (Phi_nonTP ε)).IsRealEB) ∧
      (∀ (ε : ℝ) (hpos : 0 < ε), ε₀ ≤ ε →
        (Theta_TP ε hpos).IsRealIPT ∧ (Theta_TP ε hpos).IsTracePreserving ∧
        (Theta_TP ε hpos).IsComplexPPT ∧
        ¬ ((Theta_TP ε hpos).comp (Theta_TP ε hpos)).IsComplexEB ∧
        ¬ ((Theta_TP ε hpos).comp (Theta_TP ε hpos)).IsRealEB)) ∧
    (∀ n : ℕ, 14 ≤ n →
      ∃ Ψ : RealCPMap n n,
        Ψ.IsRealIPT ∧ Ψ.IsTracePreserving ∧ Ψ.IsComplexPPT ∧
        ¬ (Ψ.comp Ψ).IsComplexEB ∧ ¬ (Ψ.comp Ψ).IsRealEB)

theorem gal_f_surjective_S16 :
    ∀ τ : Equiv.Perm (Fin 16), ∃ σ : L_field ≃ₐ[ℚ] L_field,
      ∀ i : Fin 16, σ (lambda_L i) = lambda_L (τ i)

theorem simultaneous_general_position_10 (α : Fin 10 → ℂ) (hα : α ≠ 0) :
    (Finset.univ.filter (fun j : Fin 16 => star α ⬝ᵥ veronese (x_pt j) = 0)).card ≤ 9
theorem simultaneous_general_position_7 (β : Fin 10 → ℂ) (hβ : β ≠ 0)
    (hperp : ∀ i : Fin 10, i ∈ C_in_idx → β i = 0) :
    (Finset.univ.filter (fun j : Fin 16 => star β ⬝ᵥ veronese (x_pt j) = 0)).card ≤ 6
```

## Fidelity Map to Published Conjecture & Manuscript

- **Real IPT, separability & compactness (`Defs.lean`, `CompactSep.lean`):** `choi` and `choiC` match the input-first Choi matrix `J(Φ) = ∑ E_{ij} ⊗ Φ(E_{ij})`. `IsRealIPT` (`(τ_n ⊗ id_m)(J(Φ)) = J(Φ)`) matches CDPR (2023) Section 9.1 (`isRealIPT_iff_apply_transpose`, `IsRealIPT.isComplexPPT`); `isRealSeparable_iff_isComplexSeparable_of_ipt` and `RealCPMap.isRealEB_iff_isComplexEB_of_ipt` formalize CDPR Proposition 9.2 (`CSEP ∩ IPT = RSEP`); `isCompact_traceOneComplexSep` and `exists_threshold_not_complexSeparable` prove compactness of trace-1 complex separable states via Caratheodory's theorem on `S^9 × S^9`.
- **Base map `L` & integer lifts (`CertData.lean`, `BaseMap.lean`):** Exact `6 × 4` integer matrices `M_0, ..., M_3` satisfy `sym_gram_exact` (`M_iᵀ M_j = M_jᵀ M_i`), yielding real IPT maps `L_map`, `F_map`, `G_map`, and `GF_map` via integer lifts `Utilde_int`, `Vtilde_int`, and Hodge involution `K_hodge_int`, with `zero_overlap_block` (`3 × 3` exact zero block), `kerZ_contains_Cin_tensor`, and `kerZ_contains_singular`.
- **Quotient algebra, Galois group `S_16`, and general position (`DedekindGalois.lean`, `RabinCertData.lean`, `RabinCerts.lean`, `QuotientCertData.lean`, `QuotientGalois.lean`):** Certifies in-kernel that all 10 maximal `3 × 3` minors of `Mtilde` vanish in the 16-dimensional quotient `A_quot = ℚ[x_1, x_2, x_3]/I` (`finrank_A_quot`), proves `f_rat_aeval_N1_zero`, verifies Rabin irreducibility and Frobenius cycle types `[16]` mod `97`, `[1, 15]` mod `19`, and `[1, 2, 13]` mod `43` to deduce `gal_f_surjective_S16` (`Gal(f/ℚ) = S_16`), establishes `x_pt_disjoint_line`, `x_pt_singular`, and `x_pt_in_kerZ`, and deduces `simultaneous_general_position_10` and `simultaneous_general_position_7`.
- **Gluing, absorbing sink & Theorem 1.1 (`LDLTCertData.lean`, `GluingAndMain.lean`):** Exact rational `LDL^T` factorization certifies `Fstar_I6_posDef` and constructs `T_TP = F^*(I_6)^{-1/2}` via Mathlib's spectral theorem; exact witnesses `cert_witness_nonTP = 45` and `cert_witness_TP = 374`, `zero_overlap_cancellation`, and the range-kernel obstruction (`9 + 6 = 15 < 16`) prove `MT_not_complex_separable`; `Theta_TP_isTracePreserving` and `Theta_TP_sq_compress_choiC` establish the zero-extra-dimension absorbing sink channel in dimension 14; `Theta_ext_counterexample` and `main_dim14_ipt2_counterexample` complete Theorem 1.1 for every `n ≥ 14`.
