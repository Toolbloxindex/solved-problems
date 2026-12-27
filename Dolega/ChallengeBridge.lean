module

public import Dolega.CollisionFamilies

/-!
# Basis-Independent Challenge Specification for Haiman's Procesi Bundle

Isolates `ghTensorPieceOf`, `ghPieceOf`, and `HaimanProcesiBundleChallenge` in a standalone module
so Lean's proof abstraction does not share auxiliary `_proof_*` names with `Dolega.ghPiece`.
-/

@[expose] public section

open scoped BigOperators Classical TensorProduct

namespace Dolega
namespace ChallengeSpec

noncomputable def ghTensorPieceOf (α : IntPartition)
    (b : Module.Basis (CellsOf α) ℂ (MonomialTautAlg α)) (q t : ℕ) :
    Submodule ℂ (TensorPow ℂ (MonomialTautAlg α) (Fin α.size)) :=
  Submodule.span ℂ {v | ∃ f : Fin α.size → CellsOf α,
    (∑ l, (f l).1.2) = q ∧ (∑ l, (f l).1.1) = t ∧
    v = PiTensorProduct.tprod ℂ (fun l => b (f l))}

noncomputable def ghPieceOf (α : IntPartition)
    (b : Module.Basis (CellsOf α) ℂ (MonomialTautAlg α)) (e : Fin α.size ≃ CellsOf α) (q t : ℕ) :
    Submodule ℂ (ProcesiQuot ℂ (MonomialTautAlg α) (Fin α.size) b e) :=
  (ghTensorPieceOf α b q t).map (procesiMk b e).toLinearMap

structure HaimanProcesiBundleChallenge (H_tilde : IntPartition → SymmFunc QT) : Type 1 where
  perfect_pairing : ∀ {r : ℕ} (_hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (b : Module.Basis (CellsOf (blockSum lam B)) (BaseRing r) (BlockTautAlg lam B))
    (_hb : ∀ c, b c = tautMonom (gPoly lam B) c.1.1 c.1.2)
    {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)),
    HasPerfectPairing (BaseRing r)
      (ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L b e)
      (procesiAlt b e)
  frob_garsiaHaiman : ∀ (α : IntPartition)
    (b : Module.Basis (CellsOf α) ℂ (MonomialTautAlg α))
    (_hb : ∀ c, b c = tautMonom (monomialG α) c.1.1 c.1.2)
    (e : Fin α.size ≃ CellsOf α)
    (M : BigradedRep.{0} α.size)
    (hfin : M.IsFiniteDim),
    (∀ q t, ∃ φ : M.space q t ≃ₗ[ℂ] ghPieceOf α b e q t,
      ∀ (σ : Equiv.Perm (Fin α.size)) (v : M.space q t)
        (u : TensorPow ℂ (MonomialTautAlg α) (Fin α.size)),
        (φ v).1 = procesiMk b e u →
        (φ (M.rep q t σ v)).1 =
          procesiMk b e (PiTensorProduct.reindex ℂ (fun _ : Fin α.size => MonomialTautAlg α) σ u)) →
    M.frobQT hfin = H_tilde α

noncomputable def HaimanProcesiBundleChallenge.toBundle {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundleChallenge H_tilde) : HaimanProcesiBundle H_tilde where
  perfect_pairing := fun {r} hr lam B {L} _ _ e =>
    H.perfect_pairing hr lam B (blockTautAlgBasis hr lam B)
      (fun c => tautAlgBasis_apply (gPoly_monic lam B) (gPoly_natDegree hr lam B)
        (fun _ _ h => gPoly_dvd_of_le lam B h) c) e
  frob_garsiaHaiman α :=
    H.frob_garsiaHaiman α (monomialTautAlgBasis α)
      (fun c => tautAlgBasis_apply (monomialG_monic α) (monomialG_natDegree α)
        (fun _ _ h => monomialG_dvd_of_le α h) c)
      (cellsEquivFin α) (garsiaHaimanBigradedRep α) (garsiaHaimanBigradedRep_isFiniteDim α)
      (fun q t => ⟨LinearEquiv.refl ℂ _, fun σ v u hu => by
        change procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ v.1 = _
        rw [show v.1 = procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) u from hu]
        change procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (tensorPowRelabel σ u) = _
        rw [tensorPowRelabel_eq_reindex]⟩)

end ChallengeSpec
end Dolega
