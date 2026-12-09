import Dolega.CollisionFamilies

/-!
# Global Freeness and Frobenius Character of Collision Algebras (Lemma 4)

Continuation of `Dolega.CollisionFamilies` proving Lemma 4 (`lem:free`) of `paper.tex`:
global bigraded `S_n`-equivariant freeness, `t`-degree bound `∑ i, n(λ_i)`, and exact Frobenius
character of `PartAlg hr lam π`.
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

noncomputable instance instFiniteCGarsiaHaimanMod (α : IntPartition) :
    Module.Finite ℂ (GarsiaHaimanMod α) := by
  have : Module.Finite ℂ (TensorPow ℂ (MonomialTautAlg α) (Fin α.size)) :=
    Module.Finite.of_basis (_root_.Basis.piTensorProduct (fun _ => monomialTautAlgBasis α))
  exact Module.Finite.of_surjective (procesiMk _ _).toLinearMap (procesiMk_surjective _ _)

/-- Base-change fiber isomorphism `ℂ ⊗[BaseRing r] BlockProcesi ... ≃ₐ[ℂ] GarsiaHaimanMod ...`
under the origin `Algebra (BaseRing r) ℂ` induced by `baseRingEv0 r`. -/
noncomputable def blockProcesiFiberIso {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) :
    letI : Algebra (BaseRing r) ℂ := (baseRingEv0 r).toRingHom.toAlgebra
    (ℂ ⊗[BaseRing r]
      BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B))) ≃ₐ[ℂ]
    GarsiaHaimanMod (blockSum lam B) := by
  letI : Algebra (BaseRing r) ℂ := (baseRingEv0 r).toRingHom.toAlgebra
  have hge : (fun j => (gPoly lam B j).map (algebraMap (BaseRing r) ℂ)) =
      monomialG (blockSum lam B) := funext (gPoly_map_baseRingEv0 lam B)
  let eTaut : ℂ ⊗[BaseRing r] BlockTautAlg lam B ≃ₐ[ℂ] MonomialTautAlg (blockSum lam B) :=
    (tautAlgBaseChangeEquiv (BaseRing r) ℂ (gPoly lam B)).trans (tautAlgEquivOfEq hge)
  let eBC := procesiQuotBaseChangeEquiv (R := BaseRing r) (S := ℂ)
    (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B))
    (H.perfect_pairing hr lam B (cellsEquivFin (blockSum lam B)))
  let eProc := procesiQuotEquivOfAlgEquiv eTaut
    ((blockTautAlgBasis hr lam B).baseChange ℂ) (monomialTautAlgBasis (blockSum lam B))
    (cellsEquivFin (blockSum lam B))
  exact eBC.symm.trans eProc

/-- Evaluation homomorphism `ev₀ : P(B; Fin n_B) →ₐ[ℂ] GarsiaHaimanMod (blockSum lam B)` at the
origin `𝔪`, obtained via base change `(H2)` (`procesiQuotBaseChangeEquiv`). -/
noncomputable def blockProcesiEv0 {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) :
    BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B)) →ₐ[ℂ]
    GarsiaHaimanMod (blockSum lam B) := by
  letI : Algebra (BaseRing r) ℂ := (baseRingEv0 r).toRingHom.toAlgebra
  let P := BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B))
  let toBC : P →ₐ[ℂ] (ℂ ⊗[BaseRing r] P) :=
    (Algebra.TensorProduct.includeRight (R := BaseRing r) (A := ℂ) (B := P)).restrictScalars ℂ
  exact (blockProcesiFiberIso H hr lam B).toAlgHom.comp toBC

lemma blockProcesiEv0_smul {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (a : BaseRing r)
    (x : BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B))) :
    blockProcesiEv0 H hr lam B (a • x) = baseRingEv0 r a • blockProcesiEv0 H hr lam B x := by
  let _ : Algebra (BaseRing r) ℂ := (baseRingEv0 r).toRingHom.toAlgebra
  change blockProcesiFiberIso H hr lam B ((1 : ℂ) ⊗ₜ[BaseRing r] (a • x)) =
    baseRingEv0 r a • blockProcesiFiberIso H hr lam B ((1 : ℂ) ⊗ₜ[BaseRing r] x)
  have htm : (1 : ℂ) ⊗ₜ[BaseRing r] (a • x) =
      baseRingEv0 r a • ((1 : ℂ) ⊗ₜ[BaseRing r] x) := by
    rw [← TensorProduct.smul_tmul a (1 : ℂ) x, Algebra.smul_def, mul_one]
    have hsc : algebraMap (BaseRing r) ℂ a = baseRingEv0 r a • (1 : ℂ) := (mul_one _).symm
    rw [hsc, ← TensorProduct.smul_tmul']
  rw [htm, map_smul]

lemma blockProcesiEv0_mk_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (f : Fin (blockSum lam B).size → CellsOf (blockSum lam B)) :
    blockProcesiEv0 H hr lam B
        (procesiMk (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B))
          (PiTensorProduct.tprod (BaseRing r) (fun l => blockTautAlgBasis hr lam B (f l)))) =
      procesiMk (monomialTautAlgBasis (blockSum lam B)) (cellsEquivFin (blockSum lam B))
        (PiTensorProduct.tprod ℂ (fun l => monomialTautAlgBasis (blockSum lam B) (f l))) := by
  let _ : Algebra (BaseRing r) ℂ := (baseRingEv0 r).toRingHom.toAlgebra
  change blockProcesiFiberIso H hr lam B
      ((1 : ℂ) ⊗ₜ[BaseRing r]
        procesiMk (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B))
          (PiTensorProduct.tprod (BaseRing r) (fun l => blockTautAlgBasis hr lam B (f l)))) = _
  unfold blockProcesiFiberIso
  dsimp only [AlgEquiv.trans_apply]
  rw [procesiQuotBaseChangeEquiv_symm_tmul_tprod, procesiQuotEquivOfAlgEquiv_mk_tprod]
  congr 2; funext l
  dsimp only [AlgEquiv.trans_apply]
  have h1 : tautAlgBaseChangeEquiv (BaseRing r) ℂ (gPoly lam B)
      ((1 : ℂ) ⊗ₜ[BaseRing r] blockTautAlgBasis hr lam B (f l)) =
      tautMonom (fun j => (gPoly lam B j).map (algebraMap (BaseRing r) ℂ)) (f l).1.1 (f l).1.2 := by
    rw [blockTautAlgBasis, tautAlgBasis_apply, tautAlgBaseChangeEquiv_tmul_monom, one_smul]
  rw [h1, tautAlgEquivOfEq_monom, monomialTautAlgBasis, tautAlgBasis_apply]

lemma blockProcesiEv0_eq_zero_iff {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (x : BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B))) :
    blockProcesiEv0 H hr lam B x = 0 ↔
      x ∈ (baseMaxIdeal r) • (⊤ : Submodule (BaseRing r)
        (BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B)))) := by
  let P := BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B))
  let hp := H.perfect_pairing hr lam B (cellsEquivFin (blockSum lam B))
  let bP : Module.Basis hp.index (BaseRing r) P := hp.basis
  constructor
  · intro hx0
    -- Expand `x = ∑ i, (bP.repr x i) • bP i` and extract `baseRingEv0 r (bP.repr x i) = 0`.
    have hcoeff0 : ∀ i : hp.index, baseRingEv0 r (bP.repr x i) = 0 := by
      let _ : Algebra (BaseRing r) ℂ := (baseRingEv0 r).toRingHom.toAlgebra
      have h1 : (1 : ℂ) ⊗ₜ[BaseRing r] x = 0 := by
        change blockProcesiFiberIso H hr lam B ((1 : ℂ) ⊗ₜ[BaseRing r] x) = 0 at hx0
        exact (map_eq_zero_iff (blockProcesiFiberIso H hr lam B)
          (blockProcesiFiberIso H hr lam B).injective).mp hx0
      have hbc := congrArg (bP.baseChange ℂ).repr h1
      rw [map_zero] at hbc
      intro i
      have hi := congrArg (fun f : hp.index →₀ ℂ => f i) hbc
      rw [Finsupp.zero_apply] at hi
      have hrepr : (bP.baseChange ℂ).repr ((1 : ℂ) ⊗ₜ[BaseRing r] x) i =
          baseRingEv0 r (bP.repr x i) := by
        rw [Module.Basis.baseChange_repr_tmul ℂ bP (1 : ℂ) x i, Algebra.smul_def, mul_one]
        rfl
      exact hrepr.symm.trans hi
    rw [← bP.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem_smul
      ((baseRingEv0_eq_zero_iff_mem_baseMaxIdeal hr (bP.repr x i)).mp (hcoeff0 i))
      Submodule.mem_top
  · intro hxmem
    refine Submodule.smul_induction_on hxmem ?_ ?_
    · intro a ha w _
      rw [blockProcesiEv0_smul, (baseRingEv0_eq_zero_iff_mem_baseMaxIdeal hr a).mpr ha]
      exact zero_smul ℂ (blockProcesiEv0 H hr lam B w)
    · intro y₁ y₂ h₁ h₂
      exact ((blockProcesiEv0 H hr lam B).map_add' y₁ y₂).trans (by
        change blockProcesiEv0 H hr lam B y₁ + blockProcesiEv0 H hr lam B y₂ = 0
        rw [h₁, h₂, add_zero])

lemma blockProcesiEv0_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) {q t : ℕ}
    {x : BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B))}
    (hx : x ∈ (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).piece q t) :
    blockProcesiEv0 H hr lam B x ∈ ghPiece (blockSum lam B) q t := by
  dsimp only [blockProcesiBigrading, Bigrading.quotientIdeal] at hx
  rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
  let bT := _root_.Basis.piTensorProduct (fun _ : Fin (blockSum lam B).size => blockTautAlgBasis hr lam B)
  have hu_eq : Ideal.Quotient.mk (altRadical (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B))) u =
      ∑ f : Fin (blockSum lam B).size → CellsOf (blockSum lam B),
        bT.repr u f • procesiMk (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B))
          (PiTensorProduct.tprod (BaseRing r) (fun l => blockTautAlgBasis hr lam B (f l))) := by
    conv_lhs => rw [← bT.sum_repr u]
    change procesiMk (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, _root_.Basis.piTensorProduct_apply]
  change blockProcesiEv0 H hr lam B
      (Ideal.Quotient.mk (altRadical (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B))) u) ∈ _
  rw [hu_eq, map_sum]
  refine Submodule.sum_mem _ fun f _ => ?_
  rw [blockProcesiEv0_smul, blockProcesiEv0_mk_tprod]
  have hf := hu f
  dsimp only at hf
  split_ifs at hf with hcond
  · by_cases hqeq : ∑ l, (f l).1.2 = q
    · refine Submodule.smul_mem _ _ ?_
      exact ⟨PiTensorProduct.tprod ℂ (fun l => monomialTautAlgBasis (blockSum lam B) (f l)),
        Submodule.subset_span ⟨f, hqeq, hcond.1, rfl⟩, rfl⟩
    · have hpos : 1 ≤ q - ∑ l, (f l).1.2 := by omega
      rw [baseRingEv0_eq_zero_of_mem_baseRingDeg hr hpos hf,
        zero_smul ℂ (procesiMk (monomialTautAlgBasis (blockSum lam B)) (cellsEquivFin (blockSum lam B))
          (PiTensorProduct.tprod ℂ fun l => monomialTautAlgBasis (blockSum lam B) (f l)))]
      exact Submodule.zero_mem _
  · rw [Submodule.mem_bot] at hf
    rw [hf, map_zero,
      zero_smul ℂ (procesiMk (monomialTautAlgBasis (blockSum lam B)) (cellsEquivFin (blockSum lam B))
        (PiTensorProduct.tprod ℂ fun l => monomialTautAlgBasis (blockSum lam B) (f l)))]
    exact Submodule.zero_mem _

lemma blockProcesiEv0_surj_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (q t : ℕ)
    (y : ghPiece (blockSum lam B) q t) :
    ∃ x ∈ (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).piece q t,
      blockProcesiEv0 H hr lam B x = y.1 := by
  obtain ⟨u, hu, huy⟩ := y.2
  rw [← huy]
  refine Submodule.span_induction
    (p := fun u _ => ∃ x ∈ (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).piece q t,
      blockProcesiEv0 H hr lam B x =
        procesiMk (monomialTautAlgBasis (blockSum lam B)) (cellsEquivFin (blockSum lam B)) u)
    ?_ ⟨0, Submodule.zero_mem _, map_zero _⟩
    (fun a b _ _ ⟨xa, hxa, hfa⟩ ⟨xb, hxb, hfb⟩ =>
      ⟨xa + xb, Submodule.add_mem _ hxa hxb, by rw [map_add, map_add, hfa, hfb]⟩)
    (fun c a _ ⟨xa, hxa, hfa⟩ =>
      ⟨c • xa, Submodule.smul_mem _ c hxa, by rw [map_smul, map_smul, hfa]⟩) hu
  rintro _ ⟨f, hfq, hft, rfl⟩
  let bT := _root_.Basis.piTensorProduct (fun _ : Fin (blockSum lam B).size => blockTautAlgBasis hr lam B)
  refine ⟨procesiMk (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B)) (bT f), ?_, ?_⟩
  · dsimp only [blockProcesiBigrading, Bigrading.quotientIdeal]
    refine Submodule.mem_map.mpr ⟨bT f, ?_, rfl⟩
    intro g
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hgf : f = g
    · subst hgf
      rw [if_pos rfl, if_pos ⟨hft, le_of_eq hfq⟩]
      dsimp only
      rw [hfq, Nat.sub_self]
      simpa only [map_one] using algebraMap_mem_baseRingDeg_zero hr 1
    · rw [if_neg hgf]
      split_ifs <;> exact Submodule.zero_mem _
  · rw [_root_.Basis.piTensorProduct_apply, blockProcesiEv0_mk_tprod]

lemma blockProcesiEv0_procesiRelabel {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (σ : Equiv.Perm (Fin (blockSum lam B).size))
    (x : BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B))) :
    blockProcesiEv0 H hr lam B
        (procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B))
          (cellsEquivFin (blockSum lam B)) σ x) =
      procesiRelabel (monomialTautAlgBasis (blockSum lam B)) (cellsEquivFin (blockSum lam B))
        (cellsEquivFin (blockSum lam B)) σ (blockProcesiEv0 H hr lam B x) := by
  let bT := _root_.Basis.piTensorProduct (fun _ : Fin (blockSum lam B).size => blockTautAlgBasis hr lam B)
  obtain ⟨u, rfl⟩ := procesiMk_surjective (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B)) x
  rw [← bT.sum_repr u, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, map_smul, blockProcesiEv0_smul, blockProcesiEv0_smul, map_smul,
    _root_.Basis.piTensorProduct_apply, procesiRelabel_mk_tprod, blockProcesiEv0_mk_tprod,
    blockProcesiEv0_mk_tprod, procesiRelabel_mk_tprod]

/-- Fast `algebraMap ℂ (BaseRing r) c • x = c • x` on any `BaseRing r`-algebra over `ℂ` without
triggering `IsScalarTower.algebraMap_smul` typeclass search on `Ideal.Quotient`. -/
lemma baseRing_algebraMap_smul_eq (r : ℕ) {A : Type*} [CommRing A] [Algebra (BaseRing r) A]
    [Algebra ℂ A] [IsScalarTower ℂ (BaseRing r) A] (c : ℂ) (x : A) :
    (algebraMap ℂ (BaseRing r) c) • x = c • x := by
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply ℂ (BaseRing r) A, ← Algebra.smul_def]

/-- Fast `algebraMap ℂ (BaseRing r) c • x = c • x` on `PiTensorProduct (BaseRing r) M`
using `PiTensorProduct.module'` directly (no `CommRing`/`Algebra` diamond). -/
lemma baseRing_piTensor_algebraMap_smul_eq (r : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module (BaseRing r) (M i)]
    (c : ℂ) (x : ⨂[BaseRing r] i : I, M i) :
    (algebraMap ℂ (BaseRing r) c) • x = c • x :=
  IsScalarTower.algebraMap_smul (BaseRing r) c x

lemma piTensorMap_smul_C (r : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    {M N : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module (BaseRing r) (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module (BaseRing r) (N i)]
    (φ : ∀ i, M i →ₗ[BaseRing r] N i) (c : ℂ) (x : ⨂[BaseRing r] i : I, M i) :
    PiTensorProduct.map φ (c • x) = c • PiTensorProduct.map φ x := by
  rw [← baseRing_piTensor_algebraMap_smul_eq r c x, (PiTensorProduct.map φ).map_smul,
    baseRing_piTensor_algebraMap_smul_eq r]

/-- `ℂ`-linear action of `procesiRelabel` on `BlockProcesi` without triggering `restrictScalars`. -/
noncomputable def blockProcesiRelabelC {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂]
    (e₁ : L₁ ≃ CellsOf (blockSum lam B)) (e₂ : L₂ ≃ CellsOf (blockSum lam B))
    (σ : L₁ ≃ L₂) :
    BlockProcesi hr lam B L₁ e₁ →ₗ[ℂ] BlockProcesi hr lam B L₂ e₂ where
  toFun := procesiRelabel (blockTautAlgBasis hr lam B) e₁ e₂ σ
  map_add' := (procesiRelabel (blockTautAlgBasis hr lam B) e₁ e₂ σ).map_add
  map_smul' c x := by
    change (procesiRelabel (blockTautAlgBasis hr lam B) e₁ e₂ σ).toLinearEquiv (c • x) =
      c • (procesiRelabel (blockTautAlgBasis hr lam B) e₁ e₂ σ).toLinearEquiv x
    rw [← baseRing_algebraMap_smul_eq r c x,
      (procesiRelabel (blockTautAlgBasis hr lam B) e₁ e₂ σ).toLinearEquiv.map_smul,
      baseRing_algebraMap_smul_eq r]

/-- Bihomogeneous `(q, t)`-component of `blockProcesiEv0`. -/
noncomputable def blockProcesiEv0Qt {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (q t : ℕ) :
    (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).piece q t →ₗ[ℂ]
      ghPiece (blockSum lam B) q t where
  toFun x := ⟨blockProcesiEv0 H hr lam B x.1, blockProcesiEv0_mem_piece H hr lam B x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

lemma blockProcesiEv0Qt_range_top {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (q t : ℕ) :
    LinearMap.range (blockProcesiEv0Qt H hr lam B q t) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  obtain ⟨x, hx, hxy⟩ := blockProcesiEv0_surj_piece H hr lam B q t y
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- Unaveraged `ℂ`-linear section in bidegree `(q, t)`. -/
noncomputable def blockProcesiRawSec {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (q t : ℕ) :
    ghPiece (blockSum lam B) q t →ₗ[ℂ]
      (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).piece q t :=
  Classical.choose
    (LinearMap.exists_rightInverse_of_surjective
      (blockProcesiEv0Qt H hr lam B q t) (blockProcesiEv0Qt_range_top H hr lam B q t))

lemma blockProcesiEv0_rawSec {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (q t : ℕ)
    (y : ghPiece (blockSum lam B) q t) :
    blockProcesiEv0 H hr lam B (blockProcesiRawSec H hr lam B q t y).1 = y.1 := by
  have hspec := Classical.choose_spec
    (LinearMap.exists_rightInverse_of_surjective
      (blockProcesiEv0Qt H hr lam B q t) (blockProcesiEv0Qt_range_top H hr lam B q t))
  exact congrArg Subtype.val (LinearMap.congr_fun hspec y)

/-- Reynolds-averaged `ℂ`-linear section on bidegree `(q, t)`. -/
noncomputable def blockProcesiAvgSec {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (q t : ℕ) :
    ghPiece (blockSum lam B) q t →ₗ[ℂ]
      BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B)) :=
  ((Fintype.card (Equiv.Perm (Fin (blockSum lam B).size)) : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin (blockSum lam B).size),
      (blockProcesiRelabelC hr lam B (cellsEquivFin (blockSum lam B))
        (cellsEquivFin (blockSum lam B)) σ).comp
        (((blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).piece q t).subtype.comp
          ((blockProcesiRawSec H hr lam B q t).comp (ghPieceRep (blockSum lam B) q t σ⁻¹)))

/-- Reynolds-averaged bigraded `S_{n_B}`-equivariant `ℂ`-linear section
`GarsiaHaimanMod (blockSum lam B) →ₗ[ℂ] BlockProcesi hr lam B (Fin n_B) (cellsEquivFin _)`. -/
noncomputable def blockProcesiSec {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) :
    GarsiaHaimanMod (blockSum lam B) →ₗ[ℂ]
    BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B)) :=
  ∑ q ∈ Finset.range (ghQBound (blockSum lam B) + 1),
    ∑ t ∈ Finset.range (ghTBound (blockSum lam B) + 1),
      (blockProcesiAvgSec H hr lam B q t).comp
        ((ghComp (blockSum lam B) q t).codRestrict
          (ghPiece (blockSum lam B) q t) (ghComp_mem (blockSum lam B) q t))

lemma blockProcesiSec_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) {q t : ℕ}
    {v : GarsiaHaimanMod (blockSum lam B)} (hv : v ∈ ghPiece (blockSum lam B) q t) :
    blockProcesiSec H hr lam B v ∈
      (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).piece q t := by
  unfold blockProcesiSec
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
  refine Submodule.sum_mem _ fun q' _ => Submodule.sum_mem _ fun t' _ => ?_
  by_cases hqt : q = q' ∧ t = t'
  · rcases hqt with ⟨rfl, rfl⟩
    unfold blockProcesiAvgSec
    simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => ?_)
    exact procesiRelabel_mem_piece hr lam B _ _ σ (Submodule.coe_mem _)
  · have h0 : (⟨ghComp (blockSum lam B) q' t' v, ghComp_mem _ q' t' v⟩ :
        ghPiece (blockSum lam B) q' t') = 0 :=
      Subtype.ext ((ghComp_of_mem _ hv).trans (if_neg hqt))
    change blockProcesiAvgSec H hr lam B q' t'
        ⟨ghComp (blockSum lam B) q' t' v, ghComp_mem _ q' t' v⟩ ∈ _
    rw [h0, map_zero]
    exact Submodule.zero_mem _

lemma blockProcesiEv0_sec {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (v : GarsiaHaimanMod (blockSum lam B)) :
    blockProcesiEv0 H hr lam B (blockProcesiSec H hr lam B v) = v := by
  let α := blockSum lam B
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin α.size)) : ℂ) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  conv_rhs => rw [gh_sum_comp α v]
  unfold blockProcesiSec
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => ?_
  unfold blockProcesiAvgSec
  simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    map_smul, map_sum, Submodule.coe_subtype]
  have hterm : ∀ σ : Equiv.Perm (Fin α.size),
      blockProcesiEv0 H hr lam B
        (blockProcesiRelabelC hr lam B (cellsEquivFin α) (cellsEquivFin α) σ
          (blockProcesiRawSec H hr lam B q t
            (ghPieceRep α q t σ⁻¹
              ((ghComp α q t).codRestrict (ghPiece α q t) (ghComp_mem α q t) v))).1) =
        ghComp α q t v := fun σ => by
    change blockProcesiEv0 H hr lam B
      (procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin α) (cellsEquivFin α) σ _) = _
    rw [blockProcesiEv0_procesiRelabel, blockProcesiEv0_rawSec]
    change procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ
      (procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ⁻¹
        (ghComp α q t v)) = ghComp α q t v
    rw [procesiRelabel_trans]
    have h1 : σ⁻¹.trans σ = Equiv.refl _ := Equiv.ext fun l => by simp
    rw [h1, procesiRelabel_refl]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]

lemma blockProcesiSec_procesiRelabel {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (τ : Equiv.Perm (Fin (blockSum lam B).size))
    (v : GarsiaHaimanMod (blockSum lam B)) :
    blockProcesiSec H hr lam B
        (procesiRelabel (monomialTautAlgBasis (blockSum lam B)) (cellsEquivFin (blockSum lam B))
          (cellsEquivFin (blockSum lam B)) τ v) =
      procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B))
        (cellsEquivFin (blockSum lam B)) τ (blockProcesiSec H hr lam B v) := by
  let α := blockSum lam B
  unfold blockProcesiSec
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => ?_
  unfold blockProcesiAvgSec
  simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    Submodule.coe_subtype]
  have hrel_smul : ∀ (c : ℂ) (x : BlockProcesi hr lam B (Fin α.size) (cellsEquivFin α)),
      procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin α) (cellsEquivFin α) τ (c • x) =
        c • procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin α) (cellsEquivFin α) τ x :=
    fun c x => (blockProcesiRelabelC hr lam B (cellsEquivFin α) (cellsEquivFin α) τ).map_smul c x
  rw [hrel_smul, map_sum]
  congr 1
  refine (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_).symm
  change procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin α) (cellsEquivFin α) τ
      (procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin α) (cellsEquivFin α) σ _) =
    procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin α) (cellsEquivFin α) (τ * σ) _
  rw [procesiRelabel_trans]
  have h1 : σ.trans τ = τ * σ := rfl
  rw [h1]
  refine congrArg (procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin α) (cellsEquivFin α) (τ * σ)) ?_
  refine congrArg (fun u => (blockProcesiRawSec H hr lam B q t u).1) (Subtype.ext ?_)
  dsimp only [ghPieceRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.codRestrict_apply]
  rw [ghComp_procesiRelabel, procesiRelabel_trans]
  have h2 : τ.trans ((Equiv.mulLeft τ) σ)⁻¹ = σ⁻¹ := Equiv.ext fun l => by
    simp [mul_inv_rev]
  rw [h2]

/-- A bounded `ℕ × ℕ`-bigraded `ℂ`-vector space with commuting homogeneous projections. -/
structure FinBigradedVec (V : Type*) [AddCommGroup V] [Module ℂ V] where
  piece : ℕ → ℕ → Submodule ℂ V
  comp : ℕ → ℕ → V →ₗ[ℂ] V
  qBound : ℕ
  tBound : ℕ
  comp_mem : ∀ q t v, comp q t v ∈ piece q t
  comp_of_mem : ∀ {q₁ t₁ q₂ t₂ : ℕ} {v : V}, v ∈ piece q₁ t₁ →
    comp q₂ t₂ v = if q₁ = q₂ ∧ t₁ = t₂ then v else 0
  sum_comp : ∀ v : V, v = ∑ q ∈ Finset.range (qBound + 1),
    ∑ t ∈ Finset.range (tBound + 1), comp q t v

/-- `GarsiaHaimanMod α` as a bounded bigraded `ℂ`-vector space. -/
noncomputable def ghFinBigradedVec (α : IntPartition) : FinBigradedVec (GarsiaHaimanMod α) where
  piece := ghPiece α
  comp := ghComp α
  qBound := ghQBound α
  tBound := ghTBound α
  comp_mem := ghComp_mem α
  comp_of_mem := fun hv => ghComp_of_mem α hv
  sum_comp := gh_sum_comp α

/-- Bigraded `(q, t)`-piece of `⨂[ℂ] i : I, V i` (kept lightweight to avoid `whnf` blowup). -/
noncomputable def piTensorPiece {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i)) (q t : ℕ) : Submodule ℂ (⨂[ℂ] i : I, V i) :=
  Submodule.span ℂ {z | ∃ (qi ti : I → ℕ), ∑ i, qi i = q ∧ ∑ i, ti i = t ∧
    ∃ v : ∀ i, V i, (∀ i, v i ∈ (gv i).piece (qi i) (ti i)) ∧ z = PiTensorProduct.tprod ℂ v}

/-- Bounded bigrading on a finite tensor product `⨂[ℂ] i : I, V i` of bounded bigraded `ℂ`-spaces. -/
noncomputable def piTensorFinBigradedVec {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i)) :
    FinBigradedVec (⨂[ℂ] i : I, V i) :=
  let qBox : Finset (I → ℕ) := Fintype.piFinset (fun i => Finset.range ((gv i).qBound + 1))
  let tBox : Finset (I → ℕ) := Fintype.piFinset (fun i => Finset.range ((gv i).tBound + 1))
  let Q : ℕ := ∑ i : I, (gv i).qBound
  let T : ℕ := ∑ i : I, (gv i).tBound
  let compQT : ∀ q t : ℕ, (⨂[ℂ] i : I, V i) →ₗ[ℂ] (⨂[ℂ] i : I, V i) := fun q t =>
    ∑ qi ∈ qBox.filter (fun qi => ∑ i, qi i = q),
      ∑ ti ∈ tBox.filter (fun ti => ∑ i, ti i = t),
        PiTensorProduct.map (fun i => (gv i).comp (qi i) (ti i))
  let pieceQT := piTensorPiece V gv
  have hcomp_mem : ∀ q t z, compQT q t z ∈ pieceQT q t := by
    intro q t z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul]
      refine Submodule.smul_mem _ c ?_
      simp only [compQT, LinearMap.coe_sum, Finset.sum_apply, PiTensorProduct.map_tprod]
      refine Submodule.sum_mem _ fun qi hqi => Submodule.sum_mem _ fun ti hti => ?_
      refine Submodule.subset_span ⟨qi, ti, (Finset.mem_filter.mp hqi).2,
        (Finset.mem_filter.mp hti).2, fun i => (gv i).comp (qi i) (ti i) (v i),
        fun i => (gv i).comp_mem (qi i) (ti i) (v i), rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hcomp_of_mem : ∀ {q₁ t₁ q₂ t₂ : ℕ} {z : ⨂[ℂ] i : I, V i}, z ∈ pieceQT q₁ t₁ →
      compQT q₂ t₂ z = if q₁ = q₂ ∧ t₁ = t₂ then z else 0 := by
    intro q₁ t₁ q₂ t₂ z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb]; split_ifs <;> simp)
      (fun c a _ ha => by rw [map_smul, ha]; split_ifs <;> simp) hz
    rintro _ ⟨qi, ti, hq, ht, v, hv, rfl⟩
    -- Check if `qi ∈ qBox` and `ti ∈ tBox`; if not, some `v i = 0` so `tprod ℂ v = 0`!
    by_cases hbox : qi ∈ qBox ∧ ti ∈ tBox
    · simp only [compQT, LinearMap.coe_sum, Finset.sum_apply, PiTensorProduct.map_tprod]
      have hterm : ∀ (qi' ti' : I → ℕ),
          PiTensorProduct.tprod ℂ (fun i => (gv i).comp (qi' i) (ti' i) (v i)) =
          if qi = qi' ∧ ti = ti' then PiTensorProduct.tprod ℂ v else 0 := fun qi' ti' => by
        by_cases heq : qi = qi' ∧ ti = ti'
        · rcases heq with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩]
          congr 1; funext i
          rw [(gv i).comp_of_mem (hv i), if_pos ⟨rfl, rfl⟩]
        · rw [if_neg heq]
          have hex : ∃ i : I, ¬(qi i = qi' i ∧ ti i = ti' i) := by
            by_contra hall; push Not at hall
            exact heq ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
          obtain ⟨i₀, hi₀⟩ := hex
          have h0 : (gv i₀).comp (qi' i₀) (ti' i₀) (v i₀) = 0 := by
            rw [(gv i₀).comp_of_mem (hv i₀), if_neg hi₀]
          exact MultilinearMap.map_coord_zero (PiTensorProduct.tprod ℂ) i₀ h0
      simp_rw [hterm]
      split_ifs with hqt
      · rcases hqt with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single qi]
        · rw [Finset.sum_eq_single ti]
          · rw [if_pos ⟨rfl, rfl⟩]
          · intro ti' _ hne; rw [if_neg (fun h => hne h.2.symm)]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hbox.2, ht⟩) hnot
        · intro qi' _ hne
          refine Finset.sum_eq_zero fun ti' _ => ?_
          rw [if_neg (fun h => hne h.1.symm)]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hbox.1, hq⟩) hnot
      · refine Finset.sum_eq_zero fun qi' hqi' => Finset.sum_eq_zero fun ti' hti' => ?_
        rw [if_neg]
        rintro ⟨rfl, rfl⟩
        exact hqt ⟨hq.symm.trans (Finset.mem_filter.mp hqi').2,
          ht.symm.trans (Finset.mem_filter.mp hti').2⟩
    · -- Some `i₀` has `qi i₀ > (gv i₀).qBound` or `ti i₀ > (gv i₀).tBound`, so `v i₀ = 0`!
      have hv0 : ∃ i₀ : I, v i₀ = 0 := by
        rw [not_and_or] at hbox
        rcases hbox with hnq | hnt
        · simp only [qBox, Fintype.mem_piFinset, Finset.mem_range, not_forall] at hnq
          obtain ⟨i₀, hi₀⟩ := hnq
          refine ⟨i₀, ?_⟩
          conv_lhs => rw [(gv i₀).sum_comp (v i₀)]
          refine Finset.sum_eq_zero fun q' hq' => Finset.sum_eq_zero fun t' _ => ?_
          rw [(gv i₀).comp_of_mem (hv i₀), if_neg]
          rintro ⟨rfl, _⟩; exact hi₀ (Finset.mem_range.mp hq')
        · simp only [tBox, Fintype.mem_piFinset, Finset.mem_range, not_forall] at hnt
          obtain ⟨i₀, hi₀⟩ := hnt
          refine ⟨i₀, ?_⟩
          conv_lhs => rw [(gv i₀).sum_comp (v i₀)]
          refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun t' ht' => ?_
          rw [(gv i₀).comp_of_mem (hv i₀), if_neg]
          rintro ⟨_, rfl⟩; exact hi₀ (Finset.mem_range.mp ht')
      obtain ⟨i₀, hi₀⟩ := hv0
      have ht0 : PiTensorProduct.tprod ℂ v = 0 :=
        MultilinearMap.map_coord_zero (PiTensorProduct.tprod ℂ) i₀ hi₀
      rw [ht0, map_zero]
      split_ifs <;> rfl
  { piece := pieceQT
    comp := compQT
    qBound := Q
    tBound := T
    comp_mem := hcomp_mem
    comp_of_mem := hcomp_of_mem
    sum_comp := fun z => by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        simp_rw [map_smul, ← Finset.smul_sum]
        congr 1
        -- Expand each `v i = ∑_{qi ≤ Q_i, ti ≤ T_i} comp qi ti (v i)` and apply multilinearity!
        have hmult : PiTensorProduct.tprod ℂ v =
            ∑ qi ∈ qBox, ∑ ti ∈ tBox,
              PiTensorProduct.tprod ℂ (fun i => (gv i).comp (qi i) (ti i) (v i)) := by
          have hexp : ∀ i : I, v i = ∑ p ∈ Finset.range ((gv i).qBound + 1) ×ˢ
              Finset.range ((gv i).tBound + 1), (gv i).comp p.1 p.2 (v i) := fun i => by
            rw [Finset.sum_product]; exact (gv i).sum_comp (v i)
          conv_lhs => rw [show v = fun i => ∑ p ∈ Finset.range ((gv i).qBound + 1) ×ˢ
            Finset.range ((gv i).tBound + 1), (gv i).comp p.1 p.2 (v i) from funext hexp]
          rw [MultilinearMap.map_sum_finset]
          let eBox : (∀ i, ℕ × ℕ) ≃ (I → ℕ) × (I → ℕ) :=
            { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
              invFun := fun p i => (p.1 i, p.2 i)
              left_inv := fun f => funext fun i => Prod.mk.eta
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => eBox f)
            (fun f hf => by
              rw [Fintype.mem_piFinset] at hf
              exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
                (Finset.mem_product.mp (hf i)).1,
                Fintype.mem_piFinset.mpr fun i => (Finset.mem_product.mp (hf i)).2⟩)
            (fun f₁ _ f₂ _ h => eBox.injective h)
            (fun p hp => by
              rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
              refine ⟨eBox.symm p, Fintype.mem_piFinset.mpr fun i =>
                Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp h1 i, Fintype.mem_piFinset.mp h2 i⟩,
                eBox.apply_symm_apply p⟩)
            (fun f _ => rfl)
        conv_lhs => rw [hmult]
        simp only [compQT, LinearMap.coe_sum, Finset.sum_apply, PiTensorProduct.map_tprod]
        -- Partition `qBox` by `∑ i, qi i ∈ Finset.range (Q + 1)` and `tBox` by `∑ i, ti i ∈ Finset.range (T + 1)`!
        have hqpart : ∀ F : (I → ℕ) → (⨂[ℂ] i : I, V i),
            ∑ qi ∈ qBox, F qi =
            ∑ q ∈ Finset.range (Q + 1), ∑ qi ∈ qBox.filter (fun qi => ∑ i, qi i = q), F qi := by
          intro F
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun qi : I → ℕ => ∑ i, qi i)
            (t := Finset.range (Q + 1))]
          intro qi hqi
          rw [Finset.mem_range]
          have hle : ∑ i : I, qi i ≤ ∑ i : I, (gv i).qBound :=
            Finset.sum_le_sum fun i _ =>
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hqi i))
          omega
        have htpart : ∀ F : (I → ℕ) → (⨂[ℂ] i : I, V i),
            ∑ ti ∈ tBox, F ti =
            ∑ t ∈ Finset.range (T + 1), ∑ ti ∈ tBox.filter (fun ti => ∑ i, ti i = t), F ti := by
          intro F
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun ti : I → ℕ => ∑ i, ti i)
            (t := Finset.range (T + 1))]
          intro ti hti
          rw [Finset.mem_range]
          have hle : ∑ i : I, ti i ≤ ∑ i : I, (gv i).tBound :=
            Finset.sum_le_sum fun i _ =>
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hti i))
          omega
        rw [hqpart]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hinner : ∀ qi ∈ qBox.filter (fun qi => ∑ i, qi i = q),
            ∑ ti ∈ tBox, PiTensorProduct.tprod ℂ (fun i => (gv i).comp (qi i) (ti i) (v i)) =
            ∑ t ∈ Finset.range (T + 1), ∑ ti ∈ tBox.filter (fun ti => ∑ i, ti i = t),
              PiTensorProduct.tprod ℂ (fun i => (gv i).comp (qi i) (ti i) (v i)) :=
          fun qi _ => htpart _
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      | add x y hx hy =>
        conv_lhs => rw [hx, hy]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => (map_add (compQT q t) x y).symm }

lemma piTensorFinBigradedVec_piece {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i)) (q t : ℕ) :
    (piTensorFinBigradedVec V gv).piece q t = piTensorPiece V gv q t :=
  rfl

/-- Bigraded `(q, t)`-piece of `BaseRing r ⊗[ℂ] V` (kept lightweight to avoid `whnf` blowup). -/
noncomputable def baseRingTensorPiece {r : ℕ} (hr : 1 ≤ r) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (gv : FinBigradedVec V) (q t : ℕ) :
    Submodule ℂ (BaseRing r ⊗[ℂ] V) :=
  Submodule.span ℂ {z | ∃ k ≤ q, ∃ a ∈ baseRingDeg hr k,
    ∃ v ∈ gv.piece (q - k) t, z = a ⊗ₜ[ℂ] v}

/-- Canonical `Bigrading` on `BaseRing r ⊗[ℂ] V` for ANY bounded bigraded `ℂ`-vector space `V`. -/
noncomputable def baseRingTensorBigrading {r : ℕ} (hr : 1 ≤ r) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (gv : FinBigradedVec V) :
    Bigrading hr (BaseRing r ⊗[ℂ] V) :=
  let compQT : ∀ q t : ℕ, (BaseRing r ⊗[ℂ] V) →ₗ[ℂ] (BaseRing r ⊗[ℂ] V) := fun q t =>
    ∑ k ∈ Finset.range (q + 1), TensorProduct.map (baseRingComp hr k) (gv.comp (q - k) t)
  let pieceQT := baseRingTensorPiece hr gv
  have hcomp_mem : ∀ q t z, compQT q t z ∈ pieceQT q t := by
    intro q t z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a v =>
      simp only [compQT, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul]
      refine Submodule.sum_mem _ fun k hk => Submodule.subset_span ?_
      exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk),
        baseRingComp hr k a, baseRingComp_mem hr k a,
        gv.comp (q - k) t v, gv.comp_mem (q - k) t v, rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hcomp_of_mem : ∀ {q₁ t₁ q₂ t₂ : ℕ} {z : BaseRing r ⊗[ℂ] V}, z ∈ pieceQT q₁ t₁ →
      compQT q₂ t₂ z = if q₁ = q₂ ∧ t₁ = t₂ then z else 0 := by
    intro q₁ t₁ q₂ t₂ z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb]; split_ifs <;> simp)
      (fun c a _ ha => by rw [map_smul, ha]; split_ifs <;> simp) hz
    rintro _ ⟨k, hk, a, ha, v, hv, rfl⟩
    simp only [compQT, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul]
    have hterm : ∀ k' ∈ Finset.range (q₂ + 1),
        baseRingComp hr k' a ⊗ₜ[ℂ] gv.comp (q₂ - k') t₂ v =
        if k = k' ∧ q₁ - k = q₂ - k' ∧ t₁ = t₂ then a ⊗ₜ[ℂ] v else 0 := fun k' _ => by
      rw [baseRingComp_of_mem hr ha, gv.comp_of_mem hv]
      by_cases hk1 : k = k'
      · subst hk1
        by_cases hq1 : q₁ - k = q₂ - k <;> by_cases ht1 : t₁ = t₂ <;> simp [hq1, ht1]
      · simp [hk1]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single k]
      · rw [if_pos ⟨rfl, rfl, rfl⟩]
      · intro k' _ hne; rw [if_neg (fun h => hne h.1.symm)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · refine Finset.sum_eq_zero fun k' hk' => ?_
      rw [if_neg]
      rintro ⟨rfl, hqsub, rfl⟩
      have hk2 : k ≤ q₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
      exact heq ⟨by omega, rfl⟩
  { piece := pieceQT
    comp := compQT
    comp_mem := hcomp_mem
    comp_of_mem := hcomp_of_mem
    sum_comp := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨∅, by simp⟩
      | tmul a v =>
        obtain ⟨Na, hNa⟩ := baseRing_sum_comp hr a
        let Qmax := Na + gv.qBound + 1
        let Tmax := gv.tBound + 1
        refine ⟨Finset.range Qmax ×ˢ Finset.range Tmax, ?_⟩
        rw [Finset.sum_product]
        conv_lhs => rw [hNa, gv.sum_comp v, TensorProduct.sum_tmul]
        simp_rw [TensorProduct.tmul_sum]
        symm
        simp only [compQT, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul]
        have hinner : ∀ q ∈ Finset.range Qmax,
            ∑ t ∈ Finset.range Tmax, ∑ k ∈ Finset.range (q + 1),
              baseRingComp hr k a ⊗ₜ[ℂ] gv.comp (q - k) t v =
            ∑ k ∈ Finset.range (q + 1), ∑ t ∈ Finset.range Tmax,
              baseRingComp hr k a ⊗ₜ[ℂ] gv.comp (q - k) t v :=
          fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hinner]
        let F : ℕ × ℕ → BaseRing r ⊗[ℂ] V := fun p =>
          ∑ t ∈ Finset.range Tmax, baseRingComp hr p.1 a ⊗ₜ[ℂ] gv.comp p.2 t v
        have hF0 : ∀ k q', ¬(k < Na ∧ q' < gv.qBound + 1) → F (k, q') = 0 := by
          intro k q' hnot
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [not_and_or] at hnot
          rcases hnot with hk | hq'
          · have ha0 : baseRingComp hr k a = 0 := by
              conv_lhs => rw [hNa, map_sum]
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [baseRingComp_of_mem hr (baseRingComp_mem hr j a), if_neg]
              have := Finset.mem_range.mp hj; omega
            rw [ha0, TensorProduct.zero_tmul]
          · have hv0 : gv.comp q' t v = 0 := by
              conv_lhs => rw [gv.sum_comp v, map_sum]
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [map_sum]
              refine Finset.sum_eq_zero fun s _ => ?_
              rw [gv.comp_of_mem (gv.comp_mem j s v), if_neg]
              have := Finset.mem_range.mp hj
              rintro ⟨rfl, _⟩; omega
            rw [hv0, TensorProduct.tmul_zero]
        change ∑ q ∈ Finset.range Qmax, ∑ k ∈ Finset.range (q + 1), F (k, q - k) =
          ∑ k ∈ Finset.range Na, ∑ q' ∈ Finset.range (gv.qBound + 1), F (k, q')
        conv_lhs => rw [Finset.sum_sigma']
        conv_rhs => rw [← Finset.sum_product']
        let img : Finset (Σ _ : ℕ, ℕ) :=
          (Finset.range Na ×ˢ Finset.range (gv.qBound + 1)).image (fun p => ⟨p.1 + p.2, p.1⟩)
        have hsub : img ⊆ (Finset.range Qmax).sigma (fun q => Finset.range (q + 1)) := by
          intro s hs
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rw [Finset.mem_range] at h1 h2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_range.mpr (by dsimp only; omega)⟩
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun p₁ _ p₂ _ heq => by
            have h1 := congrArg Sigma.fst heq
            have h2 := congrArg Sigma.snd heq
            dsimp only at h1 h2
            exact Prod.ext h2 (by omega))]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Nat.add_sub_cancel_left]
        · intro s hs hnot
          rcases Finset.mem_sigma.mp hs with ⟨_, hs2⟩
          rw [Finset.mem_range] at hs2
          apply hF0
          intro hbox
          apply hnot
          refine Finset.mem_image.mpr ⟨(s.2, s.1 - s.2),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hbox.1, Finset.mem_range.mpr hbox.2⟩, ?_⟩
          exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
      | add x y hx hy =>
        obtain ⟨Sx, hSx⟩ := hx
        obtain ⟨Sy, hSy⟩ := hy
        refine ⟨Sx ∪ Sy, ?_⟩
        conv_lhs => rw [hSx, hSy]
        have hx' : ∑ p ∈ Sx, compQT p.1 p.2 x = ∑ p ∈ Sx ∪ Sy, compQT p.1 p.2 x := by
          refine Finset.sum_subset Finset.subset_union_left fun p _ hpnot => ?_
          conv_lhs => rw [hSx, map_sum]
          refine Finset.sum_eq_zero fun p' hp' => ?_
          rw [hcomp_of_mem (hcomp_mem p'.1 p'.2 x), if_neg]
          rcases p with ⟨a, b⟩; rcases p' with ⟨a', b'⟩
          rintro ⟨rfl, rfl⟩; exact hpnot hp'
        have hy' : ∑ p ∈ Sy, compQT p.1 p.2 y = ∑ p ∈ Sx ∪ Sy, compQT p.1 p.2 y := by
          refine Finset.sum_subset Finset.subset_union_right fun p _ hpnot => ?_
          conv_lhs => rw [hSy, map_sum]
          refine Finset.sum_eq_zero fun p' hp' => ?_
          rw [hcomp_of_mem (hcomp_mem p'.1 p'.2 y), if_neg]
          rcases p with ⟨a, b⟩; rcases p' with ⟨a', b'⟩
          rintro ⟨rfl, rfl⟩; exact hpnot hp'
        rw [hx', hy', ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => (map_add (compQT p.1 p.2) x y).symm
    smul_mem := fun {k q t a z} ha hz => by
      refine Submodule.span_induction ?_ (by rw [smul_zero]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy => by rw [smul_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [smul_comm]; exact Submodule.smul_mem _ c hx) hz
      rintro _ ⟨j, hj, b, hb, v, hv, rfl⟩
      change (a * b) ⊗ₜ[ℂ] v ∈ _
      refine Submodule.subset_span ⟨k + j, by omega, a * b, baseRingDeg_mul hr ha hb, v, ?_, rfl⟩
      have heq : k + q - (k + j) = q - j := by omega
      exact heq ▸ hv }

lemma baseRingTensorBigrading_piece {r : ℕ} (hr : 1 ≤ r) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (gv : FinBigradedVec V) (q t : ℕ) :
    (baseRingTensorBigrading hr gv).piece q t = baseRingTensorPiece hr gv q t :=
  rfl

/-- Polymorphic span induction on `(piTensorFinBigradedVec V gv).piece q t`. -/
lemma piTensorPiece_induction {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {gv : ∀ i, FinBigradedVec (V i)} {q t : ℕ}
    {z : ⨂[ℂ] i : I, V i} (hz : z ∈ (piTensorFinBigradedVec V gv).piece q t)
    {P : (⨂[ℂ] i : I, V i) → Prop}
    (htprod : ∀ (qi ti : I → ℕ), ∑ i, qi i = q → ∑ i, ti i = t →
      ∀ v : ∀ i, V i, (∀ i, v i ∈ (gv i).piece (qi i) (ti i)) → P (PiTensorProduct.tprod ℂ v))
    (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℂ) x, P x → P (c • x)) : P z := by
  rw [piTensorFinBigradedVec_piece] at hz
  unfold piTensorPiece at hz
  refine Submodule.span_induction ?_ hzero (fun x y _ _ hx hy => hadd x y hx hy)
    (fun c x _ hx => hsmul c x hx) hz
  rintro _ ⟨qi, ti, hq, ht, v, hv, rfl⟩
  exact htprod qi ti hq ht v hv

/-- Polymorphic span induction on `(baseRingTensorBigrading hr gv).piece q t`. -/
lemma baseRingTensorPiece_induction {r : ℕ} {hr : 1 ≤ r} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {gv : FinBigradedVec V} {q t : ℕ}
    {z : BaseRing r ⊗[ℂ] V} (hz : z ∈ (baseRingTensorBigrading hr gv).piece q t)
    {P : BaseRing r ⊗[ℂ] V → Prop}
    (htmul : ∀ k ≤ q, ∀ a ∈ baseRingDeg hr k, ∀ v ∈ gv.piece (q - k) t, P (a ⊗ₜ[ℂ] v))
    (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℂ) x, P x → P (c • x)) : P z := by
  rw [baseRingTensorBigrading_piece] at hz
  unfold baseRingTensorPiece at hz
  refine Submodule.span_induction ?_ hzero (fun x y _ _ hx hy => hadd x y hx hy)
    (fun c x _ hx => hsmul c x hx) hz
  rintro _ ⟨k, hk, a, ha, v, hv, rfl⟩
  exact htmul k hk a ha v hv

/-- Polymorphic split-projection lemma: if `ψ ∘ σ = id` and `z ∈ ker ψ ∩ I • ⊤`, then `z ∈ I • ker ψ`. -/
private lemma ker_le_smul_ker_of_split {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (I : Ideal R)
    (ψ : M →ₗ[R] N) (σ : N →ₗ[R] M) (hσ : ψ.comp σ = LinearMap.id)
    {z : M} (hz : z ∈ LinearMap.ker ψ) (hz_max : z ∈ I • (⊤ : Submodule R M)) :
    z ∈ I • LinearMap.ker ψ := by
  let proj : M →ₗ[R] M := LinearMap.id - σ.comp ψ
  have hproj_ker : ∀ w, proj w ∈ LinearMap.ker ψ := fun w => by
    rw [LinearMap.mem_ker]
    change ψ (w - σ (ψ w)) = 0
    rw [map_sub, show ψ (σ (ψ w)) = ψ w from LinearMap.congr_fun hσ (ψ w), sub_self]
  have hproj_z : proj z = z := by
    change z - σ (ψ z) = z
    rw [LinearMap.mem_ker.mp hz, map_zero, sub_zero]
  rw [← hproj_z]
  refine Submodule.smul_induction_on hz_max ?_ ?_
  · intro a ha w _
    rw [map_smul]
    exact Submodule.smul_mem_smul ha (hproj_ker w)
  · intro w₁ w₂ h₁ h₂
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂

/-- Polymorphic absorption of a scalar into a single slot of `PiTensorProduct.tprod`. -/
private lemma piTensor_smul_tprod_update {R I : Type*} [CommSemiring R] [DecidableEq I]
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (a : R) (w : ∀ i, M i) (i₀ : I) :
    a • PiTensorProduct.tprod R w = PiTensorProduct.tprod R (Function.update w i₀ (a • w i₀)) := by
  conv_lhs => rw [← Function.update_eq_self i₀ w]
  exact (MultilinearMap.map_update_smul (PiTensorProduct.tprod R) w i₀ a (w i₀)).symm

/-- Polymorphic span induction on pure tensors of bigraded pieces in `⨂[BaseRing r] i, M i`. -/
lemma piTensorBigradedSpan_induction {r : ℕ} {hr : 1 ≤ r} {I : Type*} [Fintype I] [DecidableEq I]
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module (BaseRing r) (M i)]
    [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ (BaseRing r) (M i)]
    (G : ∀ i, Bigrading hr (M i)) {q t : ℕ}
    {P : (⨂[BaseRing r] i : I, M i) → Prop}
    (htprod : ∀ (qB tB : I → ℕ), ∑ i, qB i = q → ∑ i, tB i = t →
      ∀ w : ∀ i, M i, (∀ i, w i ∈ (G i).piece (qB i) (tB i)) → P (PiTensorProduct.tprod (BaseRing r) w))
    (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℂ) x, P x → P (c • x))
    {z : ⨂[BaseRing r] i : I, M i}
    (hz : z ∈ Submodule.span ℂ {z | ∃ (qB tB : I → ℕ),
      (∑ i : I, qB i) = q ∧ (∑ i : I, tB i) = t ∧
      ∃ w : ∀ i : I, M i, (∀ i, w i ∈ (G i).piece (qB i) (tB i)) ∧
      z = PiTensorProduct.tprod (BaseRing r) w}) : P z := by
  refine Submodule.span_induction ?_ hzero (fun x y _ _ hx hy => hadd x y hx hy)
    (fun c x _ hx => hsmul c x hx) hz
  rintro _ ⟨qB, tB, hqB, htB, w, hw, rfl⟩
  exact htprod qB tB hqB htB w hw

/-- Polymorphic lift of a `ℂ`-linear map `V →ₗ[ℂ] P` to a `BaseRing r`-linear map
`(BaseRing r ⊗[ℂ] V) →ₗ[BaseRing r] P` for any `BaseRing r`-module `P` over `ℂ`. -/
noncomputable def baseRingLift {r : ℕ} {V P : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup P] [Module (BaseRing r) P] [Module ℂ P] [IsScalarTower ℂ (BaseRing r) P]
    (f : V →ₗ[ℂ] P) : (BaseRing r ⊗[ℂ] V) →ₗ[BaseRing r] P :=
  let ψC : (BaseRing r ⊗[ℂ] V) →ₗ[ℂ] P :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun v => a • f v
            map_add' := fun v₁ v₂ => by rw [map_add, smul_add]
            map_smul' := fun c v => by rw [map_smul, smul_comm]; rfl }
        map_add' := fun a₁ a₂ => LinearMap.ext fun v => add_smul a₁ a₂ (f v)
        map_smul' := fun c a => LinearMap.ext fun v => smul_assoc c a (f v) }
  { toFun := ψC
    map_add' := ψC.map_add
    map_smul' := fun a z => by
      induction z using TensorProduct.induction_on with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | tmul b v =>
        change (a * b) • f v = a • (b • f v)
        rw [mul_smul]
      | add x y hx hy =>
        rw [smul_add, ψC.map_add, hx, hy, ψC.map_add, smul_add] }

/-- The `BaseRing r`-linear map `BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B) →ₗ[BaseRing r] BlockProcesi ...`
induced by the `S_{n_B}`-equivariant Reynolds section `blockProcesiSec`. -/
noncomputable def blockProcesiFreeMap {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) :
    (BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B)) →ₗ[BaseRing r]
    BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B)) :=
  baseRingLift (blockProcesiSec H hr lam B)

lemma blockProcesiFreeMap_tmul {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (a : BaseRing r) (v : GarsiaHaimanMod (blockSum lam B)) :
    blockProcesiFreeMap H hr lam B (a ⊗ₜ[ℂ] v) = a • blockProcesiSec H hr lam B v :=
  rfl

lemma blockProcesiFreeMap_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) {q t : ℕ}
    {z : BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B)}
    (hz : z ∈ (baseRingTensorBigrading hr (ghFinBigradedVec (blockSum lam B))).piece q t) :
    blockProcesiFreeMap H hr lam B z ∈
      (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).piece q t := by
  let GP := blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))
  refine baseRingTensorPiece_induction hz
    (P := fun z => blockProcesiFreeMap H hr lam B z ∈ GP.piece q t)
    (fun k hk a ha v hv => ?_)
    (by rw [(blockProcesiFreeMap H hr lam B).map_zero]; exact Submodule.zero_mem _)
    (fun x y hx hy => by
      rw [(blockProcesiFreeMap H hr lam B).map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x hx => by
      rw [LinearMap.map_smul_of_tower (blockProcesiFreeMap H hr lam B) c x]
      exact Submodule.smul_mem _ c hx)
  rw [blockProcesiFreeMap_tmul]
  have hsm := GP.smul_mem ha (blockProcesiSec_mem_piece H hr lam B hv)
  have hqeq : k + (q - k) = q := Nat.add_sub_cancel' hk
  exact hqeq ▸ hsm

lemma blockProcesiFreeMap_comp {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (q t : ℕ)
    (z : BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B)) :
    (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).comp q t
        (blockProcesiFreeMap H hr lam B z) =
      blockProcesiFreeMap H hr lam B
        ((baseRingTensorBigrading hr (ghFinBigradedVec (blockSum lam B))).comp q t z) := by
  let Gten := baseRingTensorBigrading hr (ghFinBigradedVec (blockSum lam B))
  let GP := blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))
  obtain ⟨S, hz⟩ := Gten.sum_comp z
  conv_lhs => rw [hz, map_sum, map_sum]
  conv_rhs => rw [hz, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [GP.comp_of_mem (blockProcesiFreeMap_piece H hr lam B (Gten.comp_mem p.1 p.2 z)),
    Gten.comp_of_mem (Gten.comp_mem p.1 p.2 z)]
  split_ifs <;> simp

lemma blockProcesiFreeMap_surjective {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) :
    Function.Surjective (blockProcesiFreeMap H hr lam B) := by
  let Gten := baseRingTensorBigrading hr (ghFinBigradedVec (blockSum lam B))
  let GP := blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))
  rw [← LinearMap.range_eq_top]
  refine GP.graded_nakayama_top (LinearMap.range (blockProcesiFreeMap H hr lam B)) ?_ ?_
  · intro q t x hx
    obtain ⟨z, rfl⟩ := hx
    exact ⟨Gten.comp q t z, (blockProcesiFreeMap_comp H hr lam B q t z).symm⟩
  · intro x
    refine ⟨blockProcesiFreeMap H hr lam B ((1 : BaseRing r) ⊗ₜ[ℂ] blockProcesiEv0 H hr lam B x),
      ⟨_, rfl⟩, ?_⟩
    rw [← blockProcesiEv0_eq_zero_iff H hr lam B, map_sub, blockProcesiFreeMap_tmul,
      Algebra.smul_def, map_one, one_mul, blockProcesiEv0_sec, sub_self]

private lemma blockProcesiFreeMap_ker_le_maxIdeal {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    {z : BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B)}
    (hz : z ∈ LinearMap.ker (blockProcesiFreeMap H hr lam B)) :
    z ∈ (baseMaxIdeal r) • (⊤ : Submodule (BaseRing r)
      (BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B))) := by
  let α := blockSum lam B
  let ψ := blockProcesiFreeMap H hr lam B
  let bGH := Module.Basis.ofVectorSpace ℂ (GarsiaHaimanMod α)
  have hfinGH : Module.Finite ℂ (GarsiaHaimanMod α) := by
    have : Module.Finite ℂ (TensorPow ℂ (MonomialTautAlg α) (Fin α.size)) :=
      Module.Finite.of_basis (_root_.Basis.piTensorProduct (fun _ => monomialTautAlgBasis α))
    exact Module.Finite.of_surjective (procesiMk _ _).toLinearMap (procesiMk_surjective _ _)
  have : Finite (Module.Basis.ofVectorSpaceIndex ℂ (GarsiaHaimanMod α)) :=
    Module.Finite.finite_basis bGH
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℂ (GarsiaHaimanMod α)) := Fintype.ofFinite _
  let bTen : Module.Basis _ (BaseRing r) (BaseRing r ⊗[ℂ] GarsiaHaimanMod α) :=
    bGH.baseChange (BaseRing r)
  have hcoeff0 : ∀ i, baseRingEv0 r (bTen.repr z i) = 0 := by
    have h0 : blockProcesiEv0 H hr lam B (ψ z) = 0 := by rw [LinearMap.mem_ker.mp hz, map_zero]
    conv_lhs at h0 => rw [← bTen.sum_repr z]
    rw [map_sum, map_sum] at h0
    have hterm : ∀ i, blockProcesiEv0 H hr lam B (ψ (bTen.repr z i • bTen i)) =
        baseRingEv0 r (bTen.repr z i) • bGH i := fun i => by
      rw [map_smul, blockProcesiEv0_smul]
      congr 1
      rw [show bTen i = (1 : BaseRing r) ⊗ₜ[ℂ] bGH i from
        Module.Basis.baseChange_apply (BaseRing r) bGH i]
      rw [blockProcesiFreeMap_tmul, Algebra.smul_def, map_one, one_mul, blockProcesiEv0_sec]
    simp_rw [hterm] at h0
    have hrepr0 := congrArg bGH.repr h0
    rw [map_zero] at hrepr0
    intro i
    have hi := congrArg (fun f => f i) hrepr0
    rw [Finsupp.zero_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finset.sum_eq_single i] at hi
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hi
      exact hi
    · intro j _ hne
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Ne.symm hne), smul_eq_mul, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [← bTen.sum_repr z]
  refine Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul ((baseRingEv0_eq_zero_iff_mem_baseMaxIdeal hr _).mp (hcoeff0 i))
      Submodule.mem_top

lemma blockProcesiFreeMap_injective {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) :
    Function.Injective (blockProcesiFreeMap H hr lam B) := by
  let α := blockSum lam B
  let P := BlockProcesi hr lam B (Fin α.size) (cellsEquivFin α)
  let Gten := baseRingTensorBigrading hr (ghFinBigradedVec α)
  let ψ := blockProcesiFreeMap H hr lam B
  rw [← LinearMap.ker_eq_bot]
  let hp := H.perfect_pairing hr lam B (cellsEquivFin α)
  have : Module.Free (BaseRing r) P := Module.Free.of_basis hp.basis
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective ψ
    (LinearMap.range_eq_top.mpr (blockProcesiFreeMap_surjective H hr lam B))
  refine Gten.graded_nakayama_bot (LinearMap.ker ψ) ?_ ?_
  · intro q t z hz
    rw [LinearMap.mem_ker] at hz ⊢
    rw [← blockProcesiFreeMap_comp, hz, map_zero]
  · intro z hz
    exact ker_le_smul_ker_of_split (baseMaxIdeal r) ψ σ hσ hz
      (blockProcesiFreeMap_ker_le_maxIdeal H hr lam B hz)

/-- **Block Procesi global bigraded `S_{n_B}`-equivariant freeness** (`paper.tex`, Lemma 4, part 1):
`BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B) ≃ₗ[BaseRing r] BlockProcesi hr lam B (Fin n_B)`. -/
noncomputable def blockProcesiFreeIso {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) :
    (BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B)) ≃ₗ[BaseRing r]
    BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B)) :=
  LinearEquiv.ofBijective (blockProcesiFreeMap H hr lam B)
    ⟨blockProcesiFreeMap_injective H hr lam B, blockProcesiFreeMap_surjective H hr lam B⟩

lemma blockProcesiFreeIso_tmul {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (a : BaseRing r) (v : GarsiaHaimanMod (blockSum lam B)) :
    blockProcesiFreeIso H hr lam B (a ⊗ₜ[ℂ] v) = a • blockProcesiSec H hr lam B v :=
  rfl

lemma blockProcesiFreeIso_comp {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (q t : ℕ)
    (z : BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B)) :
    (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).comp q t
        (blockProcesiFreeIso H hr lam B z) =
      blockProcesiFreeIso H hr lam B
        ((baseRingTensorBigrading hr (ghFinBigradedVec (blockSum lam B))).comp q t z) :=
  blockProcesiFreeMap_comp H hr lam B q t z

lemma blockProcesiFreeIso_symm_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) {q t : ℕ}
    {x : BlockProcesi hr lam B (Fin (blockSum lam B).size) (cellsEquivFin (blockSum lam B))}
    (hx : x ∈ (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).piece q t) :
    (blockProcesiFreeIso H hr lam B).symm x ∈
      (baseRingTensorBigrading hr (ghFinBigradedVec (blockSum lam B))).piece q t := by
  set y := (blockProcesiFreeIso H hr lam B).symm x
  have hy_eq : blockProcesiFreeIso H hr lam B y = x :=
    (blockProcesiFreeIso H hr lam B).apply_symm_apply x
  have hcomp := blockProcesiFreeIso_comp H hr lam B q t y
  rw [hy_eq, (blockProcesiBigrading hr lam B (cellsEquivFin (blockSum lam B))).comp_of_mem hx,
    if_pos ⟨rfl, rfl⟩, ← hy_eq] at hcomp
  have hy_comp : (baseRingTensorBigrading hr (ghFinBigradedVec (blockSum lam B))).comp q t y = y :=
    (blockProcesiFreeIso H hr lam B).injective hcomp.symm
  rw [← hy_comp]
  exact (baseRingTensorBigrading hr (ghFinBigradedVec (blockSum lam B))).comp_mem q t y

lemma blockProcesiFreeIso_relab {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (σ : Equiv.Perm (Fin (blockSum lam B).size))
    (z : BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B)) :
    procesiRelabel (blockTautAlgBasis hr lam B) (cellsEquivFin (blockSum lam B))
        (cellsEquivFin (blockSum lam B)) σ (blockProcesiFreeIso H hr lam B z) =
      blockProcesiFreeIso H hr lam B
        (TensorProduct.map LinearMap.id
          (procesiRelabel (monomialTautAlgBasis (blockSum lam B))
            (cellsEquivFin (blockSum lam B)) (cellsEquivFin (blockSum lam B)) σ).toAlgHom.toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [(blockProcesiFreeIso H hr lam B).map_zero, map_zero, map_zero,
      (blockProcesiFreeIso H hr lam B).map_zero]
  | tmul a v =>
    rw [blockProcesiFreeIso_tmul, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      blockProcesiFreeIso_tmul]
    congr 1
    exact (blockProcesiSec_procesiRelabel H hr lam B σ v).symm
  | add x y hx hy =>
    rw [(blockProcesiFreeIso H hr lam B).map_add, map_add, map_add,
      (blockProcesiFreeIso H hr lam B).map_add, hx, hy]

/-! ### Tensor-Product Base Change and Global Freeness / Character of `PartAlg hr lam π` -/

/-- Canonical `BaseRing r`-linear isomorphism
`BaseRing r ⊗[ℂ] (⨂[ℂ] i : I, V i) ≃ₗ[BaseRing r] ⨂[BaseRing r] i : I, (BaseRing r ⊗[ℂ] V i)`
for finite `I` and finite-dimensional `ℂ`-vector spaces `V i`. -/
noncomputable def piTensorProductBaseChangeEquiv (R : Type*) [CommRing R] [Algebra ℂ R]
    {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)] :
    (R ⊗[ℂ] (⨂[ℂ] i : I, V i)) ≃ₗ[R] (⨂[R] i : I, (R ⊗[ℂ] V i)) := by
  let b : ∀ i : I, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i) :=
    fun i => Module.Basis.ofVectorSpace ℂ (V i)
  have hfin : ∀ i : I, Finite (Module.Basis.ofVectorSpaceIndex ℂ (V i)) :=
    fun i => Module.Finite.finite_basis (b i)
  letI : ∀ i : I, Fintype (Module.Basis.ofVectorSpaceIndex ℂ (V i)) :=
    fun i => Fintype.ofFinite _
  let bL : Module.Basis (∀ i : I, Module.Basis.ofVectorSpaceIndex ℂ (V i)) R (R ⊗[ℂ] (⨂[ℂ] i : I, V i)) :=
    (_root_.Basis.piTensorProduct b).baseChange R
  let bR : Module.Basis (∀ i : I, Module.Basis.ofVectorSpaceIndex ℂ (V i)) R (⨂[R] i : I, (R ⊗[ℂ] V i)) :=
    _root_.Basis.piTensorProduct (fun i => (b i).baseChange R)
  exact bL.equiv bR (Equiv.refl _)

lemma piTensorProductBaseChangeEquiv_tmul_tprod (R : Type*) [CommRing R] [Algebra ℂ R]
    {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    (a : R) (v : ∀ i : I, V i) :
    piTensorProductBaseChangeEquiv R V (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) =
      a • PiTensorProduct.tprod R (fun i => (1 : R) ⊗ₜ[ℂ] v i) := by
  have h1 : piTensorProductBaseChangeEquiv R V ((1 : R) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod R (fun i => (1 : R) ⊗ₜ[ℂ] v i) := by
    let b : ∀ i : I, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i) :=
      fun i => Module.Basis.ofVectorSpace ℂ (V i)
    have hfin : ∀ i : I, Finite (Module.Basis.ofVectorSpaceIndex ℂ (V i)) :=
      fun i => Module.Finite.finite_basis (b i)
    let _ : ∀ i : I, Fintype (Module.Basis.ofVectorSpaceIndex ℂ (V i)) :=
      fun i => Fintype.ofFinite _
    have hv_eq : v = fun i => ∑ k : Module.Basis.ofVectorSpaceIndex ℂ (V i), (b i).repr (v i) k • b i k :=
      funext fun i => ((b i).sum_repr (v i)).symm
    conv_lhs => rw [hv_eq, MultilinearMap.map_sum_finset, TensorProduct.tmul_sum, map_sum]
    have hrhs_eq : (fun i => (1 : R) ⊗ₜ[ℂ] v i) =
        (fun i => ∑ k : Module.Basis.ofVectorSpaceIndex ℂ (V i),
          (1 : R) ⊗ₜ[ℂ] ((b i).repr (v i) k • b i k)) := funext fun i => by
      rw [← TensorProduct.tmul_sum, (b i).sum_repr]
    conv_rhs => rw [hrhs_eq, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hsmulL : (PiTensorProduct.tprod ℂ fun i => (b i).repr (v i) (idx i) • b i (idx i)) =
        (∏ i : I, (b i).repr (v i) (idx i)) • PiTensorProduct.tprod ℂ (fun i => b i (idx i)) :=
      MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℂ) _ _
    have hsmulR : (PiTensorProduct.tprod R fun i => (1 : R) ⊗ₜ[ℂ] ((b i).repr (v i) (idx i) • b i (idx i))) =
        (algebraMap ℂ R (∏ i : I, (b i).repr (v i) (idx i))) •
          PiTensorProduct.tprod R (fun i => (1 : R) ⊗ₜ[ℂ] b i (idx i)) := by
      have hfac : (fun i => (1 : R) ⊗ₜ[ℂ] ((b i).repr (v i) (idx i) • b i (idx i))) =
          (fun i => algebraMap ℂ R ((b i).repr (v i) (idx i)) • ((1 : R) ⊗ₜ[ℂ] b i (idx i))) := by
        funext i
        rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul', algebraMap_smul R]
      rw [hfac, MultilinearMap.map_smul_univ, map_prod]
    rw [hsmulL, hsmulR, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul',
      ← algebraMap_smul R, map_smul]
    congr 1
    -- On basis vector `1 ⊗ₜ tprod ℂ (b ∘ idx)`, `bL.equiv bR (Equiv.refl _)` sends `bL idx ↦ bR idx`!
    rw [← _root_.Basis.piTensorProduct_apply b idx,
      ← Module.Basis.baseChange_apply R (_root_.Basis.piTensorProduct b) idx]
    have hR : (PiTensorProduct.tprod R fun i => (1 : R) ⊗ₜ[ℂ] b i (idx i)) =
        _root_.Basis.piTensorProduct (fun i => (b i).baseChange R) idx := by
      rw [_root_.Basis.piTensorProduct_apply]
      congr 1
      funext i
      exact (Module.Basis.baseChange_apply R (b i) (idx i)).symm
    rw [hR]
    unfold piTensorProductBaseChangeEquiv
    dsimp only [b]
    rw [Module.Basis.equiv_apply]
    rfl
  have ha : a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v =
      a • ((1 : R) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) := by
    change a ⊗ₜ[ℂ] _ = (a * 1) ⊗ₜ[ℂ] _; rw [mul_one]
  rw [ha, map_smul, h1]

/-- Componentwise `BaseRing r`-linear isomorphism for a single label allocation `L`. -/
noncomputable def partAlgCompIso {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    (BaseRing r ⊗[ℂ] (⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1))) ≃ₗ[BaseRing r]
    (⨂[BaseRing r] B : π.parts,
      BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :=
  let factorEquiv : ∀ B : π.parts,
      (BaseRing r ⊗[ℂ] GarsiaHaimanMod (blockSum lam B.1)) ≃ₗ[BaseRing r]
      BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))) := fun B =>
    (blockProcesiFreeIso H hr lam B.1).trans
      (procesiRelabel (blockTautAlgBasis hr lam B.1) (cellsEquivFin (blockSum lam B.1))
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (allocBlockEquiv lam π L B)).toLinearEquiv
  (piTensorProductBaseChangeEquiv (BaseRing r) (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))).trans
    (PiTensorProduct.congr factorEquiv)

private lemma procesiRelabel_symm_eq {S B ι L₁ L₂ : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e₁ : L₁ ≃ ι) (e₂ : L₂ ≃ ι) (σ : L₁ ≃ L₂)
    (x : ProcesiQuot S B L₂ b e₂) :
    (procesiRelabel b e₁ e₂ σ).symm x = procesiRelabel b e₂ e₁ σ.symm x :=
  (procesiRelabel b e₁ e₂ σ).symm_apply_eq.mpr (by
    rw [procesiRelabel_trans, Equiv.symm_trans_self, procesiRelabel_refl])

lemma partAlgCompIso_symm_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (w : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :
    (partAlgCompIso H hr lam π L).symm (PiTensorProduct.tprod (BaseRing r) w) =
      (piTensorProductBaseChangeEquiv (BaseRing r)
        (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))).symm
        (PiTensorProduct.tprod (BaseRing r) (fun B =>
          (blockProcesiFreeIso H hr lam B.1).symm
            (procesiRelabel (blockTautAlgBasis hr lam B.1)
              ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
              (cellsEquivFin (blockSum lam B.1))
              (allocBlockEquiv lam π L B).symm (w B)))) := by
  unfold partAlgCompIso
  rw [LinearEquiv.symm_trans_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq, PiTensorProduct.congr_tprod]
  congr 1; funext B
  dsimp only [LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply]
  rw [(blockProcesiFreeIso H hr lam B.1).apply_symm_apply, ← procesiRelabel_symm_eq]
  exact ((procesiRelabel (blockTautAlgBasis hr lam B.1) (cellsEquivFin (blockSum lam B.1))
    ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
    (allocBlockEquiv lam π L B)).apply_symm_apply (w B)).symm

/-- Global `BaseRing r`-linear isomorphism identifying `PartAlg hr lam π` with
`LabelAlloc π (blockSize lam) n → BaseRing r ⊗[ℂ] ⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1)`. -/
noncomputable def partAlgFreeIso {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) :
    (LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
      BaseRing r ⊗[ℂ] (⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1))) ≃ₗ[BaseRing r]
    PartAlg hr lam π :=
  LinearEquiv.piCongrRight (partAlgCompIso H hr lam π)

@[simp] lemma partAlgFreeIso_apply {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (f : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
      BaseRing r ⊗[ℂ] (⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1)))
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    partAlgFreeIso H hr lam π f L = partAlgCompIso H hr lam π L (f L) :=
  rfl

@[simp] lemma partAlgFreeIso_symm_apply {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (f : PartAlg hr lam π)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    (partAlgFreeIso H hr lam π).symm f L = (partAlgCompIso H hr lam π L).symm (f L) :=
  rfl

lemma partAlgCompIso_tmul_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (a : BaseRing r) (v : ∀ B : π.parts, GarsiaHaimanMod (blockSum lam B.1)) :
    partAlgCompIso H hr lam π L (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) =
      a • PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
        procesiRelabel (blockTautAlgBasis hr lam B.1) (cellsEquivFin (blockSum lam B.1))
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (allocBlockEquiv lam π L B)
          (blockProcesiSec H hr lam B.1 (v B))) := by
  unfold partAlgCompIso
  dsimp only [LinearEquiv.trans_apply]
  rw [piTensorProductBaseChangeEquiv_tmul_tprod,
    (PiTensorProduct.congr _).map_smul, PiTensorProduct.congr_tprod]
  congr 1; congr 1; funext B
  dsimp only [LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply]
  rw [blockProcesiFreeIso_tmul, Algebra.smul_def, map_one, one_mul]
  rfl

lemma partAlgFreeIso_apply_tmul_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (f : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
      BaseRing r ⊗[ℂ] (⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1)))
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (a : BaseRing r) (v : ∀ B : π.parts, GarsiaHaimanMod (blockSum lam B.1))
    (hfL : f L = a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) :
    partAlgFreeIso H hr lam π f L =
      a • PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
        procesiRelabel (blockTautAlgBasis hr lam B.1) (cellsEquivFin (blockSum lam B.1))
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (allocBlockEquiv lam π L B)
          (blockProcesiSec H hr lam B.1 (v B))) := by
  rw [partAlgFreeIso_apply, hfL, partAlgCompIso_tmul_tprod]

lemma partAlgCompIso_smul_C {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (c : ℂ) (x : BaseRing r ⊗[ℂ] (⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1))) :
    partAlgCompIso H hr lam π L (c • x) = c • partAlgCompIso H hr lam π L x :=
  LinearMap.map_smul_of_tower (partAlgCompIso H hr lam π L).toLinearMap c x

lemma partAlgCompIso_symm_smul_C {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (c : ℂ) (x : ⨂[BaseRing r] B : π.parts,
      BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :
    (partAlgCompIso H hr lam π L).symm (c • x) = c • (partAlgCompIso H hr lam π L).symm x :=
  LinearMap.map_smul_of_tower (partAlgCompIso H hr lam π L).symm.toLinearMap c x

lemma partAlgPerm_smul_C {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (π : SetPart r)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) (c : ℂ) (f : PartAlg hr lam π) :
    partAlgPerm hr lam π g (c • f) = c • partAlgPerm hr lam π g f := by
  have hsc : ∀ x : PartAlg hr lam π, (algebraMap ℂ (BaseRing r) c) • x = c • x :=
    fun x => funext fun L => baseRing_piTensor_algebraMap_smul_eq r c (x L)
  rw [← hsc f, ← hsc (partAlgPerm hr lam π g f)]
  exact (partAlgPerm hr lam π g).toLinearEquiv.map_smul (algebraMap ℂ (BaseRing r) c) f

lemma partAlgPerm_map_sum {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (π : SetPart r)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → PartAlg hr lam π) :
    partAlgPerm hr lam π g (∑ i ∈ s, f i) = ∑ i ∈ s, partAlgPerm hr lam π g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact (partAlgPerm hr lam π g).map_add (f a) (∑ x ∈ s, f x)

/-- Transport of a `Bigrading` along a `BaseRing r`-linear equivalence. -/
noncomputable def Bigrading.transfer {r : ℕ} {hr : 1 ≤ r} {M N : Type*}
    [AddCommGroup M] [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    [AddCommGroup N] [Module (BaseRing r) N] [Module ℂ N] [IsScalarTower ℂ (BaseRing r) N]
    (G : Bigrading hr M) (e : M ≃ₗ[BaseRing r] N) :
    Bigrading hr N :=
  let eC : M ≃ₗ[ℂ] N :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun c x => by
        change e (c • x) = c • e x
        rw [← algebraMap_smul (BaseRing r) c x, map_smul, algebraMap_smul] }
  { piece := fun q t => (G.piece q t).map eC.toLinearMap
    comp := fun q t => eC.toLinearMap.comp ((G.comp q t).comp eC.symm.toLinearMap)
    comp_mem := fun q t y => Submodule.mem_map.mpr ⟨G.comp q t (e.symm y), G.comp_mem q t _, rfl⟩
    comp_of_mem := fun {q₁ t₁ q₂ t₂ y} hy => by
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      change e (G.comp q₂ t₂ (e.symm (e x))) = _
      rw [e.symm_apply_apply, G.comp_of_mem hx]
      split_ifs
      · rfl
      · exact e.map_zero
    sum_comp := fun y => by
      obtain ⟨S, hx⟩ := G.sum_comp (e.symm y)
      refine ⟨S, ?_⟩
      conv_lhs => rw [← e.apply_symm_apply y, hx, map_sum]
      rfl
    smul_mem := fun {k q t a y} ha hy => by
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      refine Submodule.mem_map.mpr ⟨a • x, G.smul_mem ha hx, map_smul e a x⟩ }

lemma Bigrading.transfer_mem_piece_iff {r : ℕ} {hr : 1 ≤ r} {M N : Type*}
    [AddCommGroup M] [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    [AddCommGroup N] [Module (BaseRing r) N] [Module ℂ N] [IsScalarTower ℂ (BaseRing r) N]
    (G : Bigrading hr M) (e : M ≃ₗ[BaseRing r] N) (q t : ℕ) (y : N) :
    y ∈ (G.transfer e).piece q t ↔ e.symm y ∈ G.piece q t := by
  dsimp only [Bigrading.transfer]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ G.piece q t
    rwa [e.symm_apply_apply]
  · intro hy
    exact ⟨e.symm y, hy, e.apply_symm_apply y⟩

/-- Model bigrading on `LabelAlloc → BaseRing r ⊗[ℂ] ⨂[ℂ] B, R_{λ_B}`. -/
noncomputable def partAlgBaseBigrading {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) :
    Bigrading hr (LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
      BaseRing r ⊗[ℂ] (⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1))) :=
  Bigrading.pi
    (fun _ : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) =>
      BaseRing r ⊗[ℂ] (⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1)))
    (fun _ => baseRingTensorBigrading hr
      (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
        (fun B => ghFinBigradedVec (blockSum lam B.1))))

/-- Canonical `ℕ × ℕ`-bigrading on `PartAlg hr lam π`. -/
noncomputable def partAlgBigrading {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) :
    Bigrading hr (PartAlg hr lam π) :=
  (partAlgBaseBigrading hr lam π).transfer (partAlgFreeIso H hr lam π)

lemma partAlgBigrading_mem_piece_iff_symm {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) (f : PartAlg hr lam π) :
    f ∈ (partAlgBigrading H hr lam π).piece q t ↔
      ∀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size),
        (partAlgCompIso H hr lam π L).symm (f L) ∈
          (baseRingTensorBigrading hr
            (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
              (fun B => ghFinBigradedVec (blockSum lam B.1)))).piece q t := by
  rw [partAlgBigrading, Bigrading.transfer_mem_piece_iff]
  rfl

/-- Polymorphic helper for the backward direction of `partAlgBigrading_mem_piece_iff`:
if `u i ∈ (baseRingTensorBigrading hr (gv i)).piece (qi i) (ti i)`, then
`(piTensorProductBaseChangeEquiv (BaseRing r) V).symm (tprod u)` lies in bidegree `(∑ qi, ∑ ti)`. -/
private lemma piTensorProductBaseChangeEquiv_symm_mem_piece {r : ℕ} (hr : 1 ≤ r)
    {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i))
    {q t : ℕ} (qB tB : I → ℕ) (hqB : ∑ i, qB i = q) (htB : ∑ i, tB i = t)
    (u : ∀ i, BaseRing r ⊗[ℂ] V i)
    (hu : ∀ i, u i ∈ (baseRingTensorBigrading hr (gv i)).piece (qB i) (tB i)) :
    (piTensorProductBaseChangeEquiv (BaseRing r) V).symm
        (PiTensorProduct.tprod (BaseRing r) u) ∈
      (baseRingTensorBigrading hr (piTensorFinBigradedVec V gv)).piece q t := by
  have hind : ∀ (U : Finset I) (u : ∀ i, BaseRing r ⊗[ℂ] V i),
      (∀ i ∈ U, u i ∈ (baseRingTensorBigrading hr (gv i)).piece (qB i) (tB i)) →
      (∀ i ∉ U, ∃ k ≤ qB i, ∃ a ∈ baseRingDeg hr k,
        ∃ v ∈ (gv i).piece (qB i - k) (tB i), u i = a ⊗ₜ[ℂ] v) →
      (piTensorProductBaseChangeEquiv (BaseRing r) V).symm
          (PiTensorProduct.tprod (BaseRing r) u) ∈
        (baseRingTensorBigrading hr (piTensorFinBigradedVec V gv)).piece q t := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro u _ hexp
      choose k hk a ha v hv hu_eq using fun i => hexp i (Finset.notMem_empty i)
      have hu_fun : u = fun i => a i • ((1 : BaseRing r) ⊗ₜ[ℂ] v i) := funext fun i => by
        rw [hu_eq i]; change a i ⊗ₜ[ℂ] v i = (a i * 1) ⊗ₜ[ℂ] v i; rw [mul_one]
      rw [hu_fun, MultilinearMap.map_smul_univ]
      have hsymm : (piTensorProductBaseChangeEquiv (BaseRing r) V).symm
          ((∏ i : I, a i) • PiTensorProduct.tprod (BaseRing r) (fun i => (1 : BaseRing r) ⊗ₜ[ℂ] v i)) =
          (∏ i : I, a i) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v := by
        rw [← piTensorProductBaseChangeEquiv_tmul_tprod, LinearEquiv.symm_apply_apply]
      rw [hsymm]
      have hprod_deg : ∀ s : Finset I,
          (∏ i ∈ s, a i) ∈ baseRingDeg hr (∑ i ∈ s, k i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty, Finset.sum_empty, map_one] using
            algebraMap_mem_baseRingDeg_zero hr 1
        | insert i s his ih =>
          rw [Finset.prod_insert his, Finset.sum_insert his]
          exact baseRingDeg_mul hr (ha i) ih
      have hsum_k_le : ∑ i : I, k i ≤ q := by
        rw [← hqB]; exact Finset.sum_le_sum fun i _ => hk i
      rw [baseRingTensorBigrading_piece]
      refine Submodule.subset_span ⟨∑ i : I, k i, hsum_k_le, ∏ i : I, a i,
        hprod_deg Finset.univ, PiTensorProduct.tprod ℂ v, ?_, rfl⟩
      rw [piTensorFinBigradedVec_piece]
      refine Submodule.subset_span ⟨fun i => qB i - k i, tB, ?_, htB, v, hv, rfl⟩
      have hadd : (∑ i : I, (qB i - k i)) + ∑ i : I, k i = ∑ i : I, qB i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hk i)
      rw [hqB] at hadd
      dsimp only
      omega
    | insert i s hi ih =>
      intro u hU hexp
      have hupd : Function.update u i (u i) = u := Function.update_eq_self i u
      rw [← hupd]
      have hUi := hU i (Finset.mem_insert_self i s)
      refine baseRingTensorPiece_induction hUi
        (P := fun x => (piTensorProductBaseChangeEquiv (BaseRing r) V).symm
          (PiTensorProduct.tprod (BaseRing r) (Function.update u i x)) ∈
          (baseRingTensorBigrading hr (piTensorFinBigradedVec V gv)).piece q t)
        (fun k hk a ha v hv => ?_)
        (by rw [MultilinearMap.map_update_zero, map_zero]; exact Submodule.zero_mem _)
        (fun x₁ x₂ hx₁ hx₂ => by
          rw [MultilinearMap.map_update_add, map_add]; exact Submodule.add_mem _ hx₁ hx₂)
        (fun c x hx => by
          rw [← algebraMap_smul (BaseRing r) c x, MultilinearMap.map_update_smul, map_smul,
            algebraMap_smul]
          exact Submodule.smul_mem _ c hx)
      refine ih (Function.update u i (a ⊗ₜ[ℂ] v)) ?_ ?_
      · intro j hj
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne hne]
        exact hU j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact ⟨k, hk, a, ha, v, hv, rfl⟩
        · rw [Function.update_of_ne hji]
          exact hexp j (fun h => by
            rcases Finset.mem_insert.mp h with rfl | hs'
            · exact hji rfl
            · exact hj hs')
  exact hind Finset.univ u (fun i _ => hu i) (fun i h => absurd (Finset.mem_univ i) h)

/-- Polymorphic forward helper: a `ℂ`-linear map `φ : (BaseRing r ⊗[ℂ] ⨂_I V i) →ₗ[ℂ] P` sending
`a ⊗ₜ tprod v` into `S` sends `(baseRingTensorBigrading hr (piTensorFinBigradedVec V gv)).piece q t` into `S`. -/
private lemma baseRingPiTensor_piece_mem_of_tmul_tprod {r : ℕ} (hr : 1 ≤ r)
    {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i))
    {P : Type*} [AddCommMonoid P] [Module ℂ P] (S : Submodule ℂ P)
    (φ : (BaseRing r ⊗[ℂ] (⨂[ℂ] i : I, V i)) →ₗ[ℂ] P) {q t : ℕ}
    (hgen : ∀ (k : ℕ), k ≤ q → ∀ a ∈ baseRingDeg hr k,
      ∀ (qB tB : I → ℕ), ∑ i, qB i = q - k → ∑ i, tB i = t →
      ∀ v : ∀ i, V i, (∀ i, v i ∈ (gv i).piece (qB i) (tB i)) →
      φ (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) ∈ S)
    {z : BaseRing r ⊗[ℂ] (⨂[ℂ] i : I, V i)}
    (hz : z ∈ (baseRingTensorBigrading hr (piTensorFinBigradedVec V gv)).piece q t) :
    φ z ∈ S := by
  refine baseRingTensorPiece_induction hz (P := fun z => φ z ∈ S)
    (fun k hk a ha w hw => ?_)
    (by rw [φ.map_zero]; exact S.zero_mem)
    (fun x y hx hy => by rw [φ.map_add]; exact S.add_mem hx hy)
    (fun c x hx => by rw [φ.map_smul]; exact S.smul_mem c hx)
  refine piTensorPiece_induction hw (P := fun w => φ (a ⊗ₜ[ℂ] w) ∈ S)
    (fun qB tB hqB htB v hv => hgen k hk a ha qB tB hqB htB v hv)
    (by rw [TensorProduct.tmul_zero, φ.map_zero]; exact S.zero_mem)
    (fun x y hx hy => by rw [TensorProduct.tmul_add, φ.map_add]; exact S.add_mem hx hy)
    (fun c x hx => by rw [TensorProduct.tmul_smul, φ.map_smul]; exact S.smul_mem c hx)

private lemma partAlgCompIso_tmul_tprod_mem_span {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (B₀ : π.parts) (k : ℕ) (hk : k ≤ q) (a : BaseRing r) (ha : a ∈ baseRingDeg hr k)
    (qB tB : π.parts → ℕ) (hqB : ∑ B : π.parts, qB B = q - k) (htB : ∑ B : π.parts, tB B = t)
    (v : ∀ B : π.parts, GarsiaHaimanMod (blockSum lam B.1))
    (hv : ∀ B : π.parts, v B ∈ (ghFinBigradedVec (blockSum lam B.1)).piece (qB B) (tB B)) :
    partAlgCompIso H hr lam π L (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) ∈
      Submodule.span ℂ {z | ∃ (qB' tB' : π.parts → ℕ),
        (∑ B : π.parts, qB' B) = q ∧ (∑ B : π.parts, tB' B) = t ∧
        ∃ w : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))),
        (∀ B, w B ∈ (blockProcesiBigrading hr lam B.1 _).piece (qB' B) (tB' B)) ∧
        z = PiTensorProduct.tprod (BaseRing r) w} := by
  rw [partAlgCompIso_tmul_tprod]
  let w' : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))) :=
    fun B => procesiRelabel (blockTautAlgBasis hr lam B.1) (cellsEquivFin (blockSum lam B.1))
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
      (allocBlockEquiv lam π L B) (blockProcesiSec H hr lam B.1 (v B))
  rw [piTensor_smul_tprod_update a w' B₀]
  refine Submodule.subset_span ⟨Function.update qB B₀ (k + qB B₀), tB, ?_, htB,
    Function.update w' B₀ (a • w' B₀), ?_, rfl⟩
  · rw [Finset.sum_update_of_mem (Finset.mem_univ B₀), Finset.sdiff_singleton_eq_erase,
      add_assoc, Finset.add_sum_erase _ _ (Finset.mem_univ B₀), hqB]
    omega
  · intro B
    by_cases hB : B = B₀
    · rcases hB with rfl
      simp only [Function.update_self]
      have hwB : w' B ∈ (blockProcesiBigrading hr lam B.1
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))).piece (qB B) (tB B) :=
        procesiRelabel_mem_piece hr lam B.1 (cellsEquivFin (blockSum lam B.1))
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (allocBlockEquiv lam π L B) (blockProcesiSec_mem_piece H hr lam B.1 (hv B))
      exact (blockProcesiBigrading hr lam B.1
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))).smul_mem ha hwB
    · simp only [Function.update_of_ne hB]
      exact procesiRelabel_mem_piece hr lam B.1 _ _ _ (blockProcesiSec_mem_piece H hr lam B.1 (hv B))

private lemma partAlgBigrading_mem_piece_mp {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) (f : PartAlg hr lam π)
    (hf : f ∈ (partAlgBigrading H hr lam π).piece q t)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    f L ∈ Submodule.span ℂ {z | ∃ (qB tB : π.parts → ℕ),
      (∑ B : π.parts, qB B) = q ∧ (∑ B : π.parts, tB B) = t ∧
      ∃ w : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))),
      (∀ B, w B ∈ (blockProcesiBigrading hr lam B.1 _).piece (qB B) (tB B)) ∧
      z = PiTensorProduct.tprod (BaseRing r) w} := by
  have : Nonempty π.parts := by
    obtain ⟨B, hB, _⟩ := π.exists_mem (Finset.mem_univ (⟨0, hr⟩ : Fin r))
    exact ⟨⟨B, hB⟩⟩
  let B₀ : π.parts := Classical.arbitrary π.parts
  rw [partAlgBigrading_mem_piece_iff_symm] at hf
  rw [← (partAlgCompIso H hr lam π L).apply_symm_apply (f L)]
  let S : Submodule ℂ (⨂[BaseRing r] B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :=
    Submodule.span ℂ {z | ∃ (qB tB : π.parts → ℕ),
      (∑ B : π.parts, qB B) = q ∧ (∑ B : π.parts, tB B) = t ∧
      ∃ w : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))),
      (∀ B, w B ∈ (blockProcesiBigrading hr lam B.1 _).piece (qB B) (tB B)) ∧
      z = PiTensorProduct.tprod (BaseRing r) w}
  let φ : (BaseRing r ⊗[ℂ] (⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1))) →ₗ[ℂ]
      (⨂[BaseRing r] B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :=
    { toFun := partAlgCompIso H hr lam π L
      map_add' := (partAlgCompIso H hr lam π L).map_add
      map_smul' := fun c x => partAlgCompIso_smul_C H hr lam π L c x }
  exact baseRingPiTensor_piece_mem_of_tmul_tprod hr
    (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
    (fun B => ghFinBigradedVec (blockSum lam B.1)) S φ
    (fun k hk a ha qB tB hqB htB v hv =>
      partAlgCompIso_tmul_tprod_mem_span H hr lam π q t L B₀ k hk a ha qB tB hqB htB v hv)
    (hf L)

private lemma partAlgCompIso_symm_tprod_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (qB tB : π.parts → ℕ) (hqB : ∑ B : π.parts, qB B = q) (htB : ∑ B : π.parts, tB B = t)
    (w : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (hw : ∀ B : π.parts, w B ∈ (blockProcesiBigrading hr lam B.1
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))).piece (qB B) (tB B)) :
    (partAlgCompIso H hr lam π L).symm (PiTensorProduct.tprod (BaseRing r) w) ∈
      (baseRingTensorBigrading hr
        (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
          (fun B => ghFinBigradedVec (blockSum lam B.1)))).piece q t := by
  rw [partAlgCompIso_symm_tprod]
  refine piTensorProductBaseChangeEquiv_symm_mem_piece hr _ _ qB tB hqB htB _ fun B =>
    blockProcesiFreeIso_symm_mem_piece H hr lam B.1
      (procesiRelabel_mem_piece hr lam B.1
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (cellsEquivFin (blockSum lam B.1))
        (allocBlockEquiv lam π L B).symm (hw B))

private lemma partAlgBigrading_mem_piece_mpr {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) (f : PartAlg hr lam π)
    (hf : ∀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size),
      f L ∈ Submodule.span ℂ {z | ∃ (qB tB : π.parts → ℕ),
        (∑ B : π.parts, qB B) = q ∧ (∑ B : π.parts, tB B) = t ∧
        ∃ w : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))),
        (∀ B, w B ∈ (blockProcesiBigrading hr lam B.1 _).piece (qB B) (tB B)) ∧
        z = PiTensorProduct.tprod (BaseRing r) w}) :
    f ∈ (partAlgBigrading H hr lam π).piece q t := by
  rw [partAlgBigrading_mem_piece_iff_symm]
  intro L
  exact piTensorBigradedSpan_induction
    (fun B : π.parts => blockProcesiBigrading hr lam B.1
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (P := fun z => (partAlgCompIso H hr lam π L).symm z ∈
      (baseRingTensorBigrading hr
        (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
          (fun B => ghFinBigradedVec (blockSum lam B.1)))).piece q t)
    (fun qB tB hqB htB w hw =>
      partAlgCompIso_symm_tprod_mem_piece H hr lam π q t L qB tB hqB htB w hw)
    (by rw [(partAlgCompIso H hr lam π L).symm.map_zero]; exact Submodule.zero_mem _)
    (fun x y hx hy => by
      rw [(partAlgCompIso H hr lam π L).symm.map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x hx => by
      rw [partAlgCompIso_symm_smul_C]
      exact Submodule.smul_mem _ c hx) (hf L)

/-- **Intrinsic characterization of `(partAlgBigrading H hr lam π).piece q t`**:
it equals the coordinatewise span of pure tensors of `blockProcesiBigrading` pieces with total
bidegree `(q, t)` (hence is independent of the Reynolds section and preserved by all bigraded
block maps!). -/
theorem partAlgBigrading_mem_piece_iff {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) (f : PartAlg hr lam π) :
    f ∈ (partAlgBigrading H hr lam π).piece q t ↔
      ∀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size),
        f L ∈ Submodule.span ℂ {z | ∃ (qB tB : π.parts → ℕ),
          (∑ B : π.parts, qB B) = q ∧ (∑ B : π.parts, tB B) = t ∧
          ∃ w : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
            ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))),
          (∀ B, w B ∈ (blockProcesiBigrading hr lam B.1 _).piece (qB B) (tB B)) ∧
          z = PiTensorProduct.tprod (BaseRing r) w} :=
  ⟨partAlgBigrading_mem_piece_mp H hr lam π q t f,
   partAlgBigrading_mem_piece_mpr H hr lam π q t f⟩

lemma partAlgPerm_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) {q t : ℕ}
    {f : PartAlg hr lam π} (hf : f ∈ (partAlgBigrading H hr lam π).piece q t) :
    partAlgPerm hr lam π g f ∈ (partAlgBigrading H hr lam π).piece q t := by
  rw [partAlgBigrading_mem_piece_iff] at hf ⊢
  intro L
  let φ : ∀ B : π.parts,
      BlockProcesi hr lam B.1 ((actLabelAlloc g⁻¹ L).1 B)
        ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1))) →ₗ[BaseRing r]
      BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))) := fun B =>
    (procesiRelabel (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
      (genLabelEquiv g L B)).toAlgHom.toLinearMap
  let S : Submodule ℂ (⨂[BaseRing r] B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :=
    Submodule.span ℂ {z | ∃ (qB tB : π.parts → ℕ),
      (∑ B : π.parts, qB B) = q ∧ (∑ B : π.parts, tB B) = t ∧
      ∃ w : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))),
      (∀ B, w B ∈ (blockProcesiBigrading hr lam B.1 _).piece (qB B) (tB B)) ∧
      z = PiTensorProduct.tprod (BaseRing r) w}
  change PiTensorProduct.map φ (f (actLabelAlloc g⁻¹ L)) ∈ S
  refine piTensorBigradedSpan_induction
    (fun B : π.parts => blockProcesiBigrading hr lam B.1
      ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (P := fun z => PiTensorProduct.map φ z ∈ S)
    (fun qB tB hqB htB w hw => ?_)
    (by rw [(PiTensorProduct.map φ).map_zero]; exact S.zero_mem)
    (fun a b ha hb => by rw [(PiTensorProduct.map φ).map_add]; exact S.add_mem ha hb)
    (fun c a ha => by
      rw [LinearMap.map_smul_of_tower (PiTensorProduct.map φ) c a]; exact S.smul_mem c ha)
    (hf (actLabelAlloc g⁻¹ L))
  rw [PiTensorProduct.map_tprod]
  refine Submodule.subset_span ⟨qB, tB, hqB, htB, _, fun B => ?_, rfl⟩
  exact procesiRelabel_mem_piece hr lam B.1 _ _ _ (hw B)


end Dolega
