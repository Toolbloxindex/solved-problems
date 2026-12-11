import DAdderioDyck

/-!
# Independent Axiom and Signature Audit: D'Adderio-Riccardi-Siconolfi Conjectures 11.1, 11.3, 11.4

Checks exact theorem signatures, constructive sharpness counterexamples, and Lean 4 kernel axiom
dependencies across every headline theorem and core lemma in all 8 library submodules of
`DAdderioDyck`. Every checked declaration must depend strictly on standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` (or a subset thereof).
-/

namespace DAdderioDyck.Audit

-- ============================================================================
-- 1. Headline Theorems: Conjectures 11.4, 11.1, 11.3 (Proofs 1 & 2)
-- ============================================================================

#print axioms DAdderioDyck.conj_11_4_cocomp
#print axioms DAdderioDyck.conj_11_4_interval
#print axioms DAdderioDyck.conj_11_4_over
#print axioms DAdderioDyck.conj_11_1_cocomp
#print axioms DAdderioDyck.conj_11_1_interval
#print axioms DAdderioDyck.chiG_isSym_of_dyck
#print axioms DAdderioDyck.conj_11_3_from_sym
#print axioms DAdderioDyck.conj_11_3_dyck_proof1
#print axioms DAdderioDyck.athanasiadis_power_sum_formula
#print axioms DAdderioDyck.chiG_flip_eq_of_dyck
#print axioms DAdderioDyck.single_block_flip_dyck

#print axioms DAdderioDyck.type1_modular_orbit
#print axioms DAdderioDyck.type1_modular_law
#print axioms DAdderioDyck.blockwise_decomp
#print axioms DAdderioDyck.flip_identity_dyck
#print axioms DAdderioDyck.hessenberg_type1_modular
#print axioms DAdderioDyck.hessenberg_type2_modular
#print axioms DAdderioDyck.clique_union_formula
#print axioms DAdderioDyck.abreu_nigro_uniqueness
#print axioms DAdderioDyck.conj_11_3_dyck_proof2
#print axioms DAdderioDyck.dyck_flip_invariance

-- ============================================================================
-- 2. Constructive Sharpness Counterexamples (Section 5, kernel-checked)
-- ============================================================================

#print axioms DAdderioDyck.claw_NPoly_31
#print axioms DAdderioDyck.claw_NPoly_13
#print axioms DAdderioDyck.claw_sharpness
#print axioms DAdderioDyck.nonCoComp_lhs_coeff
#print axioms DAdderioDyck.nonCoComp_rhs_coeff
#print axioms DAdderioDyck.nonCoComp_refutes_conj_11_1
#print axioms DAdderioDyck.nonCoComp_refutes_conj_11_4

-- ============================================================================
-- 3. First-Principles Core Theory (Involution, Alexandersson-Sulzgruber, QSym)
-- ============================================================================

#print axioms DAdderioDyck.phiSeg_spec
#print axioms DAdderioDyck.PhiPerm_spec
#print axioms DAdderioDyck.sum_unimodal_sign_eq_card_N
#print axioms DAdderioDyck.omega_R_G_S_fundamental
#print axioms DAdderioDyck.Psi_sum_ext_iff
#print axioms DAdderioDyck.single_part_AS
#print axioms DAdderioDyck.alexandersson_sulzgruber
#print axioms DAdderioDyck.p_eq_sum_Psi
#print axioms DAdderioDyck.sym_eq_sum_p
#print axioms DAdderioDyck.omegaQSym_L_basis
#print axioms DAdderioDyck.omegaQSym_Psi_basis
#print axioms DAdderioDyck.omegaQSym_p_basis
#print axioms DAdderioDyck.omegaQSym_isSym

-- ============================================================================
-- 4. Explicit Verbatim Headline Signature Checks
-- ============================================================================

/-- Exact signature check: Theorem 1 (Conjecture 11.4) for all naturally labelled co-comparability graphs. -/
example {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) {S : Finset (Fin n × Fin n)} (hS : S ⊆ edgeSet G) :
    omegaQSym ℚ n (R_G_S G S) =
      ∑ α : DAdderioDyck.Composition n,
        ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
          (α.zComp : ℚ)) •
          Psi_basis ℚ α :=
  conj_11_4_cocomp hn hG hS

/-- Exact signature check: Theorem 1 (Conjecture 11.4) for all interval graphs. -/
example {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsIntervalGraph G) {S : Finset (Fin n × Fin n)} (hS : S ⊆ edgeSet G) :
    omegaQSym ℚ n (R_G_S G S) =
      ∑ α : DAdderioDyck.Composition n,
        ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
          (α.zComp : ℚ)) •
          Psi_basis ℚ α :=
  conj_11_4_interval hn hG hS

/-- Exact signature check: Corollary 2 (Conjecture 11.1) for all naturally labelled co-comparability graphs. -/
example {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ α : DAdderioDyck.Composition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α) •
          Psi_basis (Polynomial ℚ) α :=
  conj_11_1_cocomp hn hG

/-- Exact signature check: Theorem 3 (Conjecture 11.3, Proof 1) on all Dyck graphs via SW symmetry. -/
example {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : DAdderioDyck.Composition n) :
    NPoly G α = NPoly G α.lambdaOf :=
  conj_11_3_dyck_proof1 hn hG α

/-- Exact signature check: Athanasiadis's power-sum formula recovered from Conjectures 11.1 and 11.3. -/
example {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ lam : DAdderioDyck.Partition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (lam.toComp.zComp : ℚ)) * NPolyQ G lam.toComp) •
          p_basis (Polynomial ℚ) lam :=
  athanasiadis_power_sum_formula hn hG

/-- Exact signature check: Theorem 4 (Conjecture 11.3, Proof 2) on all Dyck graphs via modular law. -/
example {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : DAdderioDyck.Composition n) :
    NPoly G α = NPoly G α.lambdaOf :=
  conj_11_3_dyck_proof2 hG α

/-- Exact signature check: Remark 4.4 (flip invariance of `N_{G, α}(q)` on Dyck graphs). -/
example {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : DAdderioDyck.Composition n) :
    NPoly (graphFlip G) α = NPoly G α :=
  dyck_flip_invariance hG α

/-- Exact signature check: Abreu-Nigro modular-law uniqueness on Dyck graphs. -/
example :
    ∀ (n : ℕ) (F : HessenbergFn n → Polynomial ℤ),
      (∀ h0 h1 h2 : HessenbergFn n, IsType1Triple h0 h1 h2 →
        (1 + Polynomial.X) * F h1 = Polynomial.X * F h0 + F h2) →
      (∀ h0 h1 h2 : HessenbergFn n, IsType2Triple h0 h1 h2 →
        (1 + Polynomial.X) * F h1 = Polynomial.X * F h0 + F h2) →
      (∀ h : HessenbergFn n, IsCliqueUnion h → F h = 0) →
      ∀ h : HessenbergFn n, F h = 0 :=
  abreu_nigro_uniqueness

/-- Exact signature check: First-principles Alexandersson-Sulzgruber expansion. -/
example (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (T : Finset (Fin (n - 1))) :
    L_basis R n T =
      ∑ α ∈ Finset.univ.filter (fun α : DAdderioDyck.Composition n => α.IsUnimodalSet T),
        (algebraMap ℚ R (((-1 : ℚ) ^ (T \ α.cset).card) / (α.zComp : ℚ))) • Psi_basis R α :=
  alexandersson_sulzgruber R T

/-- Exact signature check: Constructive sharpness counterexamples (Examples 5.1 and 5.2). -/
example :
    (IsIntervalGraph clawGraph ∧ ¬ IsDyckGraph clawGraph ∧
      NPoly clawGraph comp13 ≠ NPoly clawGraph comp13.lambdaOf) ∧
    (¬ IsCoComp nonCoCompGraph ∧
      omegaQSym (Polynomial ℚ) 3 (chiG nonCoCompGraph) ≠
        ∑ α : DAdderioDyck.Composition 3,
          (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ nonCoCompGraph α) •
            Psi_basis (Polynomial ℚ) α) ∧
    (¬ IsCoComp nonCoCompGraph ∧
      ∃ S : Finset (Fin 3 × Fin 3), S ⊆ edgeSet nonCoCompGraph ∧
        omegaQSym ℚ 3 (R_G_S nonCoCompGraph S) ≠
          ∑ α : DAdderioDyck.Composition 3,
            ((((NSet nonCoCompGraph α).filter
              (fun σ => coInvSetColor nonCoCompGraph (permColor σ.symm) = S)).card : ℚ) /
                (α.zComp : ℚ)) •
              Psi_basis ℚ α) :=
  ⟨claw_sharpness, nonCoComp_refutes_conj_11_1, nonCoComp_refutes_conj_11_4⟩

end DAdderioDyck.Audit
