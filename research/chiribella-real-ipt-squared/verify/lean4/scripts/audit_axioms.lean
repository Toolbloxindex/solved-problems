import RealIPT2

/-!
# Independent Axiom and Signature Audit: Dimension-14 Counterexample to Real and Complex IPT^2 and PPT^2

Checks exact theorem signatures and Lean 4 kernel axiom dependencies across every headline
theorem and core supporting lemma across all 11 library submodules of `RealIPT2`.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace RealIPT2.Audit

-- ============================================================================
-- 1. Headline Theorems (Theorem 1.1 & Main Components)
-- ============================================================================

#print axioms RealIPT2.main_dim14_ipt2_counterexample
#print axioms RealIPT2.Theta_ext_counterexample
#print axioms RealIPT2.exists_threshold_TP
#print axioms RealIPT2.exists_threshold_nonTP
#print axioms RealIPT2.Theta_TP_isRealIPT
#print axioms RealIPT2.Theta_TP_isTracePreserving
#print axioms RealIPT2.Theta_TP_sq_compress_choiC
#print axioms RealIPT2.Phi_nonTP_isRealIPT
#print axioms RealIPT2.MT_not_complex_separable
#print axioms RealIPT2.zero_overlap_cancellation
#print axioms RealIPT2.zero_overlap_kraus_cancel

-- ============================================================================
-- 2. Positivity, LDL^T, Exact Quadratic Witnesses & Compactness
-- ============================================================================

#print axioms RealIPT2.Fstar_I6_posDef
#print axioms RealIPT2.Fstar_I6_eq_ldlt
#print axioms RealIPT2.cert_witness_nonTP
#print axioms RealIPT2.cert_witness_TP
#print axioms RealIPT2.cert_u3_TP_orth
#print axioms RealIPT2.exists_threshold_not_complexSeparable
#print axioms RealIPT2.isCompact_traceOneComplexSep
#print axioms RealIPT2.traceOneComplexSep_eq_convexHull

-- ============================================================================
-- 3. Quotient Algebra, 16 Singular Points, Dedekind Galois S_16 & General Position
-- ============================================================================

#print axioms RealIPT2.simultaneous_general_position_10
#print axioms RealIPT2.simultaneous_general_position_7
#print axioms RealIPT2.x_pt_in_kerZ
#print axioms RealIPT2.x_pt_singular
#print axioms RealIPT2.x_pt_disjoint_line
#print axioms RealIPT2.f_rat_aeval_N1_zero
#print axioms RealIPT2.finrank_A_quot
#print axioms RealIPT2.basisMk_span
#print axioms RealIPT2.p_minor_eq_P_coeff
#print axioms RealIPT2.Galois.gal_f_surjective_S16
#print axioms RealIPT2.Galois.f_rat_irreducible
#print axioms RealIPT2.Galois.g_rat_irreducible
#print axioms RealIPT2.Galois.f_mod_97_irreducible
#print axioms RealIPT2.Galois.h19_15_irreducible
#print axioms RealIPT2.Galois.h43_2_irreducible
#print axioms RealIPT2.Galois.h43_13_irreducible
#print axioms RealIPT2.Galois.exists_gal_frob_of_mod_p
#print axioms RealIPT2.Galois.perm_fin16_eq_top_of_16_15_13
#print axioms RealIPT2.Galois.irreducible_of_rabin

-- ============================================================================
-- 4. Base Real IPT Construction & General Real-Complex Definitions
-- ============================================================================

#print axioms RealIPT2.sym_gram_exact
#print axioms RealIPT2.L_map_isRealIPT
#print axioms RealIPT2.F_map_isRealIPT
#print axioms RealIPT2.R_map_isRealIPT
#print axioms RealIPT2.G_map_isRealIPT
#print axioms RealIPT2.GF_map_isRealIPT
#print axioms RealIPT2.zero_overlap_block
#print axioms RealIPT2.kerZ_contains_Cin_tensor
#print axioms RealIPT2.kerZ_contains_singular
#print axioms RealIPT2.isRealSeparable_iff_isComplexSeparable_of_ipt
#print axioms RealIPT2.RealCPMap.isRealEB_iff_isComplexEB_of_ipt
#print axioms RealIPT2.RealCPMap.IsComplexEB.compress
#print axioms RealIPT2.RealCPMap.IsRealIPT.comp
#print axioms RealIPT2.RealCPMap.IsRealIPT.compress

-- ============================================================================
-- 5. Explicit Verbatim Headline Signature Checks
-- ============================================================================

/-- Exact signature check: Theorem 1.1 (non-TP and TP n = 14 families + every n >= 14). -/
example :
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
        ¬ (Ψ.comp Ψ).IsComplexEB ∧ ¬ (Ψ.comp Ψ).IsRealEB) :=
  main_dim14_ipt2_counterexample

/-- Exact signature check: Direct-sum counterexample in every dimension n >= 14. -/
example (n : ℕ) (hn : 14 ≤ n) :
    ∃ (Φ : RealCPMap n n),
      Φ.IsRealIPT ∧ Φ.IsTracePreserving ∧ Φ.IsComplexPPT ∧
      ¬ (Φ.comp Φ).IsComplexEB ∧ ¬ (Φ.comp Φ).IsRealEB :=
  Theta_ext_counterexample n hn

/-- Exact signature check: Full symmetric Galois group Gal(f/Q) = S_16 on the 16 roots. -/
example :
    ∀ τ : Equiv.Perm (Fin 16), ∃ σ : Galois.L_field ≃ₐ[ℚ] Galois.L_field,
      ∀ i : Fin 16, σ (Galois.lambda_L i) = Galois.lambda_L (τ i) :=
  Galois.gal_f_surjective_S16

/-- Exact signature check: Simultaneous quadratic general position (10-minors and 7-minors). -/
example (α : Fin 10 → ℂ) (hα : α ≠ 0) :
    (Finset.univ.filter (fun j : Fin 16 => star α ⬝ᵥ veronese (x_pt j) = 0)).card ≤ 9 :=
  simultaneous_general_position_10 α hα

example (β : Fin 10 → ℂ) (hβ : β ≠ 0) (hperp : ∀ i : Fin 10, i ∈ C_in_idx → β i = 0) :
    (Finset.univ.filter (fun j : Fin 16 => star β ⬝ᵥ veronese (x_pt j) = 0)).card ≤ 6 :=
  simultaneous_general_position_7 β hβ hperp

/-- Exact signature check: CSEP cap IPT = RSEP equivalence on real IPT maps. -/
example {n m : ℕ} {Φ : RealCPMap n m} (hΦ : Φ.IsRealIPT) :
    Φ.IsRealEB ↔ Φ.IsComplexEB :=
  RealCPMap.isRealEB_iff_isComplexEB_of_ipt hΦ

end RealIPT2.Audit
