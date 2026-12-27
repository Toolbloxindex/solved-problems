module

public import Dolega

/-!
# Nonnegative coefficients of all multivariate q,t-Kostka polynomials

This module proves the five theorems matching `Challenge.lean`, backed by the complete
`Dolega` formalization of [the manuscript](https://doi.org/10.5281/zenodo.24986683).
-/

@[expose] public section

open scoped BigOperators Classical TensorProduct
open Dolega

/-- Theorem 1: For every `r ≥ 1` and every tuple `lam : Fin r → IntPartition`, conditional on
Haiman's 2-field Procesi-bundle input, there exists a finite-dimensional bigraded
`S_n`-representation (`n = ∑ i, |λ_i|`) concentrated in `t`-degrees `0 ≤ deg_t ≤ ∑ i, n(λ_i)`
whose bigraded Frobenius characteristic equals the normalized modified Macdonald cumulant. -/
theorem dolega_theorem_1_main {H_tilde : IntPartition → SymmFunc QT}
    (H : ChallengeSpec.HaimanProcesiBundleChallenge H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃ (M : BigradedRep.{0} (∑ i : Fin r, (lam i).size)) (hfin : M.IsFiniteDim),
      M.HasTDegreeBound (∑ i : Fin r, (lam i).nStat) ∧
      M.frobQT hfin = normalizedCumulant lam H_tilde :=
  theorem_1_main H.toBundle hr lam

/-- Corollary 2 (Dołęga's Conjecture 1.6, *J. Algebraic Combin.* 46, 2017): for every `r ≥ 1`
and every tuple `lam : Fin r → IntPartition`, the normalized integral-form Macdonald cumulant
expands uniquely in the plethystic Schur basis `{s_ν[X(1 - t)]}` with every multivariate
`(q, t)`-Kostka coefficient in `ℤ_{≥ 0}[q, t]`. -/
theorem dolega_conjecture_1_6 {H_tilde : IntPartition → SymmFunc QT}
    (H : ChallengeSpec.HaimanProcesiBundleChallenge H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃! c : PartOf (∑ i : Fin r, (lam i).size) → QT,
      normalizedCumulant lam (fun α => toIntegralForm α (H_tilde α)) =
        ∑ ν : PartOf (∑ i : Fin r, (lam i).size), MvPolynomial.C (c ν) * schurPlethysm ν ∧
      ∀ ν : PartOf (∑ i : Fin r, (lam i).size), IsNonnegIntPoly (c ν) :=
  corollary_2_dolega_conjecture_1_6 H.toBundle hr lam

/-- Remark 1 (Strong Factorization): for every `r ≥ 1` and every tuple `lam : Fin r → IntPartition`,
the unnormalized integral-form Macdonald cumulant is divisible by `(q - 1)^{r - 1}` with
plethystic Schur quotient coefficients in `ℤ_{≥ 0}[q, t]`. -/
theorem dolega_remark_1_strong_factorization {H_tilde : IntPartition → SymmFunc QT}
    (H : ChallengeSpec.HaimanProcesiBundleChallenge H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃ P : PartOf (∑ i : Fin r, (lam i).size) → PolyQTNat,
      ∑ π : SetPart r, MvPolynomial.C (mobiusTop π : QT) *
          ∏ B ∈ π.parts, toIntegralForm (blockSum lam B) (H_tilde (blockSum lam B)) =
        MvPolynomial.C ((qQT - 1) ^ (r - 1)) *
          ∑ ν : PartOf (∑ i : Fin r, (lam i).size),
            MvPolynomial.C (polyQTNatToQT (P ν)) * schurPlethysm ν :=
  remark_1_strong_factorization H.toBundle hr lam

/-- Remark 1 (Equal-Inputs `S_r × S_n`-Action): for `r ≥ 1` equal inputs `α`, the bigraded
cumulant representation carries a commuting `S_r × S_n`-action extending the `S_n`-action. -/
theorem dolega_remark_1_equal_inputs_Sr_Sn_action {H_tilde : IntPartition → SymmFunc QT}
    (H : ChallengeSpec.HaimanProcesiBundleChallenge H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition) :
    ∃ (M : BigradedRep.{0} (∑ _ : Fin r, α.size)) (hfin : M.IsFiniteDim)
      (repProd : ∀ q t : ℕ,
        Representation ℂ (Equiv.Perm (Fin r) × Equiv.Perm (Fin (∑ _ : Fin r, α.size))) (M.space q t)),
      M.HasTDegreeBound (∑ _ : Fin r, α.nStat) ∧
      M.frobQT hfin = normalizedCumulant (fun _ : Fin r => α) H_tilde ∧
      ∀ q t g, repProd q t (1, g) = M.rep q t g := by
  obtain ⟨M, hfin, repProd, hT, hfrob, hrest, _⟩ := remark_1_equal_inputs_Sr_Sn_action H.toBundle hr α
  exact ⟨M, hfin, repProd, hT, hfrob, hrest⟩

/-- Unconditional non-vacuity witnesses for `HasPerfectPairing`: rank-1 and rank-2 product Procesi
quotients over any commutative ring `S`, plus empty-block and single-box-block Procesi quotients
over `BaseRing r`. -/
theorem dolega_procesi_nonvacuity_controls :
    (∀ (S : Type) [CommRing S],
      Nonempty (HasPerfectPairing.{0, 0, 0} S
        (ProcesiQuot S S (Fin 1) (Module.Basis.singleton (Fin 1) S) (Equiv.refl (Fin 1)))
        (procesiAlt (Module.Basis.singleton (Fin 1) S) (Equiv.refl (Fin 1))))) ∧
    (∀ (S : Type) [CommRing S],
      Nonempty (HasPerfectPairing.{0, 0, 0} S
        (ProcesiQuot S (Fin 2 → S) (Fin 2) (Pi.basisFun S (Fin 2)) (Equiv.refl (Fin 2)))
        (procesiAlt (Pi.basisFun S (Fin 2)) (Equiv.refl (Fin 2))))) ∧
    (∀ {r : ℕ} (_hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
      (b : Module.Basis (CellsOf (blockSum lam B)) (BaseRing r) (BlockTautAlg lam B))
      (_hb : ∀ c, b c = tautMonom (gPoly lam B) c.1.1 c.1.2)
      {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)),
      (blockSum lam B = 0 ∨ blockSum lam B = IntPartition.singleRow 1) →
      Nonempty (HasPerfectPairing.{0, 0, 0} (BaseRing r)
        (ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L b e)
        (procesiAlt b e))) := by
  refine ⟨fun S _ => ⟨procesiQuot_rank1_hasPerfectPairing S⟩,
    fun S _ => ⟨procesiQuot_rank2_prod_hasPerfectPairing S⟩, ?_⟩
  intro r hr lam B b hb L _ _ e hB
  have hbeq : b = blockTautAlgBasis hr lam B :=
    DFunLike.ext b (blockTautAlgBasis hr lam B) fun c => by
      rw [hb c, blockTautAlgBasis, tautAlgBasis_apply]
  subst hbeq
  rcases hB with h0 | h1
  · exact ⟨blockProcesi_empty_hasPerfectPairing hr lam B h0 e⟩
  · exact ⟨blockProcesi_singleton_hasPerfectPairing hr lam B h1 e⟩

#print axioms dolega_theorem_1_main
#print axioms dolega_conjecture_1_6
#print axioms dolega_remark_1_strong_factorization
#print axioms dolega_remark_1_equal_inputs_Sr_Sn_action
#print axioms dolega_procesi_nonvacuity_controls
