module

public import DAdderioDyck

/-!
# Quasisymmetric Power-Sum Expansions and Composition Symmetry for Interval and Dyck Graphs

Proofs of the five main statements exported by `Challenge.lean`, backed by the
complete `DAdderioDyck` library.
-/

@[expose] public section

open DAdderioDyck

/-- Theorem 1 (Conjecture 11.4 of D'Adderio-Riccardi-Siconolfi, generalized to all naturally
labelled co-comparability graphs, including all interval graphs):
`ω R_{G, S}[X] = ∑_{α ⊨ n} (#{σ ∈ N_{G, α} | CoInv_G(σ⁻¹) = S} / z_α) Ψ_α`. -/
theorem dadderio_conj_11_4_cocomp {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) {S : Finset (Fin n × Fin n)} (hS : S ⊆ edgeSet G) :
    omegaQSym ℚ n (R_G_S G S) =
      ∑ α : DAdderioDyck.Composition n,
        ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
          (α.zComp : ℚ)) •
          Psi_basis ℚ α :=
  conj_11_4_cocomp hn hG hS

/-- Corollary 2 (Conjecture 11.1 of D'Adderio-Riccardi-Siconolfi, generalized to all naturally
labelled co-comparability graphs, including all interval graphs):
`ω χ_G[X; q] = ∑_{α ⊨ n} (N_{G, α}(q) / z_α) Ψ_α`. -/
theorem dadderio_conj_11_1_cocomp {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ α : DAdderioDyck.Composition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α) •
          Psi_basis (Polynomial ℚ) α :=
  conj_11_1_cocomp hn hG

/-- Theorems 3 and 4 (Conjecture 11.3 of D'Adderio-Riccardi-Siconolfi):
for every Dyck graph `G` and every composition `α`, `N_{G, α}(q) = N_{G, λ(α)}(q)`. -/
theorem dadderio_conj_11_3_dyck {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : DAdderioDyck.Composition n) :
    NPoly G α = NPoly G α.lambdaOf :=
  conj_11_3_dyck_proof2 hG α

/-- Athanasiadis's power-sum formula for every Dyck graph `G` (`n ≥ 1`):
`ω χ_G[X; q] = ∑_{λ ⊢ n} (N_{G, λ}(q) / z_λ) p_λ`. -/
theorem dadderio_athanasiadis_power_sum_formula {n : ℕ} (hn : 0 < n) {G : LabelledGraph n}
    [DecidableRel G.Adj] (hG : IsDyckGraph G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ lam : Partition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (lam.toComp.zComp : ℚ)) * NPolyQ G lam.toComp) •
          p_basis (Polynomial ℚ) lam :=
  athanasiadis_power_sum_formula hn hG

/-- Examples 5.1 and 5.2 (Sharpness):
(1) Some 4-vertex naturally labelled interval graph is not a Dyck graph and fails Conjecture 11.3.
(2) Some 3-vertex non-co-comparability graph fails both Conjecture 11.1 and Conjecture 11.4. -/
theorem dadderio_sharpness :
    (∃ (G : LabelledGraph 4) (_ : DecidableRel G.Adj) (α : DAdderioDyck.Composition 4),
      IsIntervalGraph G ∧ ¬ IsDyckGraph G ∧ NPoly G α ≠ NPoly G α.lambdaOf) ∧
    (∃ (G : LabelledGraph 3) (_ : DecidableRel G.Adj),
      ¬ IsCoComp G ∧
      omegaQSym (Polynomial ℚ) 3 (chiG G) ≠
        ∑ α : DAdderioDyck.Composition 3,
          (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α) •
            Psi_basis (Polynomial ℚ) α ∧
      ∃ S : Finset (Fin 3 × Fin 3), S ⊆ edgeSet G ∧
        omegaQSym ℚ 3 (R_G_S G S) ≠
          ∑ α : DAdderioDyck.Composition 3,
            ((((NSet G α).filter
              (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
                (α.zComp : ℚ)) •
              Psi_basis ℚ α) :=
  ⟨⟨clawGraph, inferInstance, comp13, claw_sharpness⟩,
   ⟨nonCoCompGraph, inferInstance, nonCoComp_refutes_conj_11_1.1,
     nonCoComp_refutes_conj_11_1.2, nonCoComp_refutes_conj_11_4.2⟩⟩

#print axioms dadderio_conj_11_4_cocomp
#print axioms dadderio_conj_11_1_cocomp
#print axioms dadderio_conj_11_3_dyck
#print axioms dadderio_athanasiadis_power_sum_formula
#print axioms dadderio_sharpness
