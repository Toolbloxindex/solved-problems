module

public import Dolega.CollisionInclusionsCore

@[expose] public section

/-!
# Collision Inclusions and Stratum Collapse (Lemma 5, Part 2)

Construction of `blockProcesiRefineComp`, `partAlgIncl`, functoriality, bigraded `S_n`-equivariance,
injectivity, and stratum collapse (`lemma_5_inclusions_and_collapse`), building on the base-change
splitting proved in `Dolega.CollisionInclusionsCore`.
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

noncomputable def piTensorMapFlattenAlgHom {S I : Type*} [CommRing S]
    [Fintype I] [DecidableEq I]
    (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {K : Type*} [Fintype K] [DecidableEq K] (eSig : (Σ i : I, J i) ≃ K)
    (A : I → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    (B : K → Type*) [∀ k, CommRing (B k)] [∀ k, Algebra S (B k)]
    (f : ∀ i : I, A i →ₐ[S] ⨂[S] j : J i, B (eSig ⟨i, j⟩)) :
    (⨂[S] i : I, A i) →ₐ[S] (⨂[S] k : K, B k) :=
  ((piTensorSigmaAlgEquiv (S := S) J (fun p => B (eSig p))).trans
    (piTensorReindexAlgEquiv (S := S) B eSig)).toAlgHom.comp
    (piTensorProductMapAlgHom (S := S) (A := A) (B := fun i => ⨂[S] j : J i, B (eSig ⟨i, j⟩)) f)

lemma piTensorMapFlattenAlgHom_tprod {S I : Type*} [CommRing S]
    [Fintype I] [DecidableEq I]
    (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {K : Type*} [Fintype K] [DecidableEq K] (eSig : (Σ i : I, J i) ≃ K)
    (A : I → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    (B : K → Type*) [∀ k, CommRing (B k)] [∀ k, Algebra S (B k)]
    (f : ∀ i : I, A i →ₐ[S] ⨂[S] j : J i, B (eSig ⟨i, j⟩)) (w : ∀ i : I, A i) :
    piTensorMapFlattenAlgHom J eSig A B f (PiTensorProduct.tprod S w) =
      ((piTensorSigmaAlgEquiv (S := S) J (fun p => B (eSig p))).trans
        (piTensorReindexAlgEquiv (S := S) B eSig))
        (PiTensorProduct.tprod S (fun i => f i (w i))) := by
  change ((piTensorSigmaAlgEquiv (S := S) J (fun p => B (eSig p))).trans
      (piTensorReindexAlgEquiv (S := S) B eSig))
      (piTensorProductMapAlgHom (S := S) (A := A) (B := fun i => ⨂[S] j : J i, B (eSig ⟨i, j⟩)) f
        (PiTensorProduct.tprod S w)) = _
  rw [piTensorProductMapAlgHom_tprod]

lemma mem_of_zero_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module ℂ M] {S : Submodule ℂ M} {x : M} : (0 : R) • x ∈ S := by
  rw [zero_smul]; exact S.zero_mem

lemma algHom_map_zero_mem {R A B : Type*} [CommRing R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Module ℂ B] {S : Submodule ℂ B} (f : A →ₐ[R] B) : f 0 ∈ S := by
  rw [map_zero]; exact S.zero_mem

lemma algHom_map_add_mem {R A B : Type*} [CommRing R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Module ℂ B] {S : Submodule ℂ B} (f : A →ₐ[R] B) {a b : A}
    (ha : f a ∈ S) (hb : f b ∈ S) : f (a + b) ∈ S := by
  rw [map_add]; exact S.add_mem ha hb

lemma algHom_map_smul_mem {R A B : Type*} [CommRing R] [Algebra ℂ R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Module ℂ A] [Module ℂ B] [IsScalarTower ℂ R A] [IsScalarTower ℂ R B]
    {S : Submodule ℂ B} (f : A →ₐ[R] B) (s : ℂ) (a : A) (ha : f a ∈ S)
    (hA : ∀ x : A, s • x = algebraMap ℂ R s • x)
    (hB : ∀ y : B, s • y = algebraMap ℂ R s • y) :
    f (s • a) ∈ S := by
  rw [hA a, map_smul, ← hB (f a)]
  exact S.smul_mem s ha

lemma tprod_smul_eq_update {R I : Type*} [CommRing R] [DecidableEq I]
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (w : ∀ i, M i) (i₀ : I) (a : R) :
    a • PiTensorProduct.tprod R w = PiTensorProduct.tprod R (Function.update w i₀ (a • w i₀)) := by
  rw [MultilinearMap.map_update_smul, RingHom.id_apply, Function.update_eq_self]

lemma baseChange_smul_tmul_algEquiv {R S A B C : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra S C]
    (f : A →ₐ[R] B) (e : S ⊗[R] B ≃ₐ[S] C) (a : R) (x : A) :
    e ((1 : S) ⊗ₜ[R] f (a • x)) = algebraMap R S a • e ((1 : S) ⊗ₜ[R] f x) := by
  rw [map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
    ← TensorProduct.smul_tmul', map_smul]

lemma baseChange_add_tmul_algEquiv {R S A B C : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra S C]
    (f : A →ₐ[R] B) (e : S ⊗[R] B ≃ₐ[S] C) (x y : A) :
    e ((1 : S) ⊗ₜ[R] f (x + y)) = e ((1 : S) ⊗ₜ[R] f x) + e ((1 : S) ⊗ₜ[R] f y) := by
  rw [map_add, TensorProduct.tmul_add, map_add]

lemma baseChange_zero_tmul_algEquiv {R S B C : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra S C]
    (e : S ⊗[R] B ≃ₐ[S] C) :
    e ((1 : S) ⊗ₜ[R] (0 : B)) = 0 := by
  rw [TensorProduct.tmul_zero, map_zero]

lemma tprod_baseChange_eq_pi {R S L ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {T : Type*} [CommRing T] [Algebra R T]
    {B₁ B₂ : Type*} [Semiring B₁] [Algebra R B₁] [Semiring B₂] [Algebra R B₂]
    {D : ι → Type*} [∀ i, Semiring (D i)] [∀ i, Algebra S (D i)]
    (i : ι)
    (f₁ : (⨂[R] _ : L, T) →ₐ[R] B₁) (f₂ : (⨂[R] _ : L, T) →ₐ[R] B₂)
    (e₁ : S ⊗[R] B₁ ≃ₐ[S] D i) (e₂ : S ⊗[R] B₂ ≃ₐ[S] (∀ j, D j))
    (htprod : ∀ x : L → T,
      e₁ ((1 : S) ⊗ₜ[R] f₁ (PiTensorProduct.tprod R x)) =
        e₂ ((1 : S) ⊗ₜ[R] f₂ (PiTensorProduct.tprod R x)) i)
    (t : ⨂[R] _ : L, T) :
    e₁ ((1 : S) ⊗ₜ[R] f₁ t) = e₂ ((1 : S) ⊗ₜ[R] f₂ t) i := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    rw [baseChange_smul_tmul_algEquiv f₁ e₁ a (PiTensorProduct.tprod R x),
      baseChange_smul_tmul_algEquiv f₂ e₂ a (PiTensorProduct.tprod R x),
      Pi.smul_apply, htprod x]
  | add t₁ t₂ h₁ h₂ =>
    rw [baseChange_add_tmul_algEquiv f₁ e₁ t₁ t₂, baseChange_add_tmul_algEquiv f₂ e₂ t₁ t₂,
      Pi.add_apply, h₁, h₂]

lemma eq_zero_of_baseChange_eq_pi {R K ι : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {B₁ B₂ : Type*} [Semiring B₁] [Algebra R B₁] [Semiring B₂] [Algebra R B₂]
    {D : ι → Type*} [∀ i, Semiring (D i)] [∀ i, Algebra K (D i)]
    (i : ι)
    (hinj : Function.Injective fun x : B₁ => (1 : K) ⊗ₜ[R] x)
    (e₁ : K ⊗[R] B₁ ≃ₐ[K] D i) (e₂ : K ⊗[R] B₂ ≃ₐ[K] (∀ j, D j))
    (b₁ : B₁) (b₂ : B₂)
    (heq : e₁ ((1 : K) ⊗ₜ[R] b₁) = e₂ ((1 : K) ⊗ₜ[R] b₂) i)
    (h0 : b₂ = 0) : b₁ = 0 := by
  apply hinj
  apply e₁.injective
  rw [heq, h0, baseChange_zero_tmul_algEquiv e₂, Pi.zero_apply, baseChange_zero_tmul_algEquiv e₁]

/-- Compatibility of `blockTensorRefineComp` with `blockProcesiBaseChangeSplitting` over `S`. -/
lemma blockTensorRefineComp_baseChange_eq {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (e_B : L_B ≃ CellsOf (blockSum lam B.1))
    (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (ecAll : ∀ (c' : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
      (E : SubBlocks π B.1), {l : L_B // c'.1 l = E} ≃ CellsOf (blockSum lam E.1.1))
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (t : TensorPow (BaseRing r) (BlockTautAlg lam B.1) L_B) :
    baseChangePiTensorAlgEquiv (BaseRing r) S (I := SubBlocks π B.1)
        (fun E : SubBlocks π B.1 => BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ecAll c E))
        ((1 : S) ⊗ₜ[BaseRing r] blockTensorRefineComp hr lam hle B c (ecAll c) t) =
      blockProcesiBaseChangeSplitting H hr lam hle B e_B ecAll S hunit
        ((1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam B.1) e_B t) c := by
  let eDom := baseChangePiTensorAlgEquiv (BaseRing r) S (I := SubBlocks π B.1)
    (fun E : SubBlocks π B.1 => BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ecAll c E))
  let eCod := blockProcesiBaseChangeSplitting H hr lam hle B e_B ecAll S hunit
  refine tprod_baseChange_eq_pi c
    (blockTensorRefineComp hr lam hle B c (ecAll c))
    (procesiMk (blockTautAlgBasis hr lam B.1) e_B) eDom eCod (fun x => ?_) t
  have hL : eDom ((1 : S) ⊗ₜ[BaseRing r] blockTensorRefineComp hr lam hle B c (ecAll c)
      (PiTensorProduct.tprod (BaseRing r) x)) =
    PiTensorProduct.tprod S (fun E : SubBlocks π B.1 =>
      (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam E.1.1) (ecAll c E)
        (PiTensorProduct.tprod (BaseRing r) (fun l : {l : L_B // c.1 l = E} =>
          blockTautProj lam E.2 (x l.1)))) :=
    (congrArg (fun y => eDom ((1 : S) ⊗ₜ[BaseRing r] y))
      (blockTensorRefineComp_tprod hr lam hle B c (ecAll c) x)).trans
      ((baseChangePiTensorAlgEquiv_tmul_tprod (BaseRing r) S _ (1 : S) _).trans (one_smul S _))
  exact hL.trans (blockProcesiBaseChangeSplitting_tmul_tprod H hr lam hle B e_B ecAll S hunit x c).symm

/-- Kernel descent lemma for `blockProcesiRefineComp`: `blockTensorRefineComp` kills `altRadical`. -/
lemma blockTensorRefineComp_ker_altRadical {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (e_B : L_B ≃ CellsOf (blockSum lam B.1))
    (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (ec : ∀ E : SubBlocks π B.1, {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1))
    (u : TensorPow (BaseRing r) (BlockTautAlg lam B.1) L_B)
    (hu : u ∈ altRadical (blockTautAlgBasis hr lam B.1) e_B) :
    blockTensorRefineComp hr lam hle B c ec u = 0 := by
  have _ : IsDomain (BaseRing r) := baseRing_isDomain hr
  let K := FractionRing (BaseRing r)
  let ecAll : ∀ (c' : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
      (E : SubBlocks π B.1), {l : L_B // c'.1 l = E} ≃ CellsOf (blockSum lam E.1.1) := fun c' E =>
    if h : c' = c then
      { toFun := fun ⟨l, hl⟩ => ec E ⟨l, h ▸ hl⟩
        invFun := fun k => ⟨(ec E).symm k |>.1, by rw [h]; exact ((ec E).symm k).2⟩
        left_inv := fun ⟨l, hl⟩ => by subst h; exact Subtype.ext (congrArg Subtype.val ((ec E).symm_apply_apply ⟨l, hl⟩))
        right_inv := fun k => by subst h; exact (ec E).apply_symm_apply k }
    else Fintype.equivOfCardEq (c'.2 E)
  have hecAll_c : ecAll c = ec := funext fun E => Equiv.ext fun ⟨l, hl⟩ => by simp [ecAll]
  have hunitK : ∀ (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) K (zVar i₁ - zVar i₂)) := by
    intro E₁ E₂ hne i₁ hi₁ i₂ hi₂
    have hi_ne : i₁ ≠ i₂ := fun h =>
      Finset.disjoint_left.mp (pairwiseDisjoint_subBlocks π B.1 (Finset.mem_univ E₁) (Finset.mem_univ E₂) hne)
        hi₁ (h ▸ hi₂)
    exact IsUnit.mk0 _ (fun h0 => zVar_sub_ne_zero hi_ne
      (IsFractionRing.injective (BaseRing r) K (h0.trans (map_zero _).symm)))
  have hzero : procesiMk (blockTautAlgBasis hr lam B.1) e_B u = 0 := by
    rw [procesiMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hu
  have hbase : blockTensorRefineComp hr lam hle B c (ecAll c) u = 0 := by
    have _ : Module.Free (BaseRing r)
        (⨂[BaseRing r] E : SubBlocks π B.1,
          BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ecAll c E)) :=
      Module.Free.of_basis (_root_.Basis.piTensorProduct fun E =>
        (H.perfect_pairing hr lam E.1.1 (ecAll c E)).basis)
    exact eq_zero_of_baseChange_eq_pi c
      (tmul_one_injective_of_free (R := BaseRing r))
      (baseChangePiTensorAlgEquiv (BaseRing r) K (I := SubBlocks π B.1)
        (fun E : SubBlocks π B.1 => BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ecAll c E)))
      (blockProcesiBaseChangeSplitting H hr lam hle B e_B ecAll K hunitK)
      (blockTensorRefineComp hr lam hle B c (ecAll c) u)
      (procesiMk (blockTautAlgBasis hr lam B.1) e_B u)
      (blockTensorRefineComp_baseChange_eq H hr lam hle B e_B c ecAll K hunitK u)
      hzero
  have htr : ∀ (ec₁ ec₂ : ∀ E : SubBlocks π B.1, {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1)),
      ec₁ = ec₂ → blockTensorRefineComp hr lam hle B c ec₁ u = 0 →
      blockTensorRefineComp hr lam hle B c ec₂ u = 0 := by
    rintro _ _ rfl h; exact h
  exact htr (ecAll c) ec hecAll_c hbase

/-- Canonical block refinement homomorphism `BlockProcesi B L_B →ₐ[BaseRing r] ⨂ E, BlockProcesi E {l | c l = E}`,
descending from `blockTensorRefineComp` via generic base change over `FractionRing (BaseRing r)`. -/
noncomputable def blockProcesiRefineComp {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (e_B : L_B ≃ CellsOf (blockSum lam B.1))
    (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (ec : ∀ E : SubBlocks π B.1, {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1)) :
    BlockProcesi hr lam B.1 L_B e_B →ₐ[BaseRing r]
      ⨂[BaseRing r] E : SubBlocks π B.1,
        BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec E) :=
  Ideal.Quotient.liftₐ (altRadical (blockTautAlgBasis hr lam B.1) e_B)
    (blockTensorRefineComp hr lam hle B c ec)
    (blockTensorRefineComp_ker_altRadical H hr lam hle B e_B c ec)

@[simp] lemma blockProcesiRefineComp_mk_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (e_B : L_B ≃ CellsOf (blockSum lam B.1))
    (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (ec : ∀ E : SubBlocks π B.1, {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1))
    (x : L_B → BlockTautAlg lam B.1) :
    blockProcesiRefineComp H hr lam hle B e_B c ec
        (procesiMk (blockTautAlgBasis hr lam B.1) e_B (PiTensorProduct.tprod (BaseRing r) x)) =
      PiTensorProduct.tprod (BaseRing r) (fun E : SubBlocks π B.1 =>
        procesiMk (blockTautAlgBasis hr lam E.1.1) (ec E)
          (PiTensorProduct.tprod (BaseRing r) (fun l : {l : L_B // c.1 l = E} =>
            blockTautProj lam E.2 (x l.1)))) :=
  blockTensorRefineComp_tprod hr lam hle B c ec x

/-- Basis-level bigrading piece membership for each subblock projection inside `blockProcesiRefineComp`. -/
lemma blockProcesiRefineComp_basis_mem_piece {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (ec : ∀ E : SubBlocks π B.1, {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1))
    (f : L_B → CellsOf (blockSum lam B.1)) (E : SubBlocks π B.1) :
    procesiMk (blockTautAlgBasis hr lam E.1.1) (ec E)
        (PiTensorProduct.tprod (BaseRing r) (fun l : {l : L_B // c.1 l = E} =>
          blockTautProj lam E.2 (blockTautAlgBasis hr lam B.1 (f l.1)))) ∈
      (blockProcesiBigrading hr lam E.1.1 (ec E)).piece
        (∑ l : {l : L_B // c.1 l = E}, (f l.1).1.2)
        (∑ l : {l : L_B // c.1 l = E}, (f l.1).1.1) := by
  dsimp only [blockProcesiBigrading, Bigrading.quotientIdeal]
  refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
  intro g
  rw [_root_.Basis.piTensorProduct_repr_tprod_apply]
  have hterm : ∀ l : {l : L_B // c.1 l = E},
      (blockTautAlgBasis hr lam E.1.1).repr
        (blockTautProj lam E.2 (blockTautAlgBasis hr lam B.1 (f l.1))) (g l) ∈
      if (g l).1.1 = (f l.1).1.1 ∧ (g l).1.2 ≤ (f l.1).1.2
      then baseRingDeg hr ((f l.1).1.2 - (g l).1.2) else ⊥ :=
    fun l => blockTautProj_basis_repr_mem hr lam E.2 (f l.1) (g l)
  by_cases hall : ∀ l : {l : L_B // c.1 l = E}, (g l).1.1 = (f l.1).1.1 ∧ (g l).1.2 ≤ (f l.1).1.2
  · have hsum_t : ∑ l : {l : L_B // c.1 l = E}, (g l).1.1 =
        ∑ l : {l : L_B // c.1 l = E}, (f l.1).1.1 :=
      Finset.sum_congr rfl fun l _ => (hall l).1
    have hsum_q : ∑ l : {l : L_B // c.1 l = E}, (g l).1.2 ≤
        ∑ l : {l : L_B // c.1 l = E}, (f l.1).1.2 :=
      Finset.sum_le_sum fun l _ => (hall l).2
    dsimp only
    rw [ite_eq_left ⟨hsum_t, hsum_q⟩]
    have hprod : ∀ s : Finset {l : L_B // c.1 l = E},
        (∏ l ∈ s, (blockTautAlgBasis hr lam E.1.1).repr
          (blockTautProj lam E.2 (blockTautAlgBasis hr lam B.1 (f l.1))) (g l)) ∈
        baseRingDeg hr (∑ l ∈ s, ((f l.1).1.2 - (g l).1.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty, Finset.sum_empty, map_one] using
          algebraMap_mem_baseRingDeg_zero hr 1
      | insert l s hls ih =>
        rw [Finset.prod_insert hls, Finset.sum_insert hls]
        have hl := hterm l
        rw [ite_eq_left (hall l)] at hl
        exact baseRingDeg_mul hr hl ih
    have hsub_eq : ∑ l : {l : L_B // c.1 l = E}, ((f l.1).1.2 - (g l).1.2) =
        (∑ l : {l : L_B // c.1 l = E}, (f l.1).1.2) - ∑ l : {l : L_B // c.1 l = E}, (g l).1.2 := by
      have hadd : (∑ l : {l : L_B // c.1 l = E}, ((f l.1).1.2 - (g l).1.2)) +
          ∑ l : {l : L_B // c.1 l = E}, (g l).1.2 =
          ∑ l : {l : L_B // c.1 l = E}, (f l.1).1.2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => Nat.sub_add_cancel (hall l).2
      omega
    exact hsub_eq ▸ hprod Finset.univ
  · push Not at hall
    obtain ⟨l₀, hl₀⟩ := hall
    have h0 : (blockTautAlgBasis hr lam E.1.1).repr
        (blockTautProj lam E.2 (blockTautAlgBasis hr lam B.1 (f l₀.1))) (g l₀) = 0 := by
      have hl := hterm l₀
      rw [ite_eq_right (by intro h; exact absurd h.2 (not_le.mpr (hl₀ h.1))), Submodule.mem_bot] at hl
      exact hl
    rw [Finset.prod_eq_zero (Finset.mem_univ l₀) h0]
    exact Submodule.zero_mem _

/-- Polymorphic bigraded tensor span `Submodule.span ℂ` of pure tensors whose factors lie in
bigraded pieces summing to `(q, t)`. Abstracting over `M` keeps elaboration instant! -/
noncomputable def bigradedPiTensorSpan {r : ℕ} (hr : 1 ≤ r) {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module (BaseRing r) (M i)]
    [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ (BaseRing r) (M i)]
    (G : ∀ i, Bigrading hr (M i)) (q t : ℕ) :
    Submodule ℂ (⨂[BaseRing r] i : I, M i) :=
  Submodule.span ℂ {z | ∃ (qE tE : I → ℕ),
    (∑ i : I, qE i) = q ∧ (∑ i : I, tE i) = t ∧
    ∃ w : ∀ i : I, M i,
    (∀ i, w i ∈ (G i).piece (qE i) (tE i)) ∧
    z = PiTensorProduct.tprod (BaseRing r) w}

lemma tprod_mem_bigradedPiTensorSpan {r : ℕ} (hr : 1 ≤ r) {I : Type*} [Fintype I] [DecidableEq I]
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module (BaseRing r) (M i)]
    [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ (BaseRing r) (M i)]
    {G : ∀ i, Bigrading hr (M i)} {q t : ℕ} (qE tE : I → ℕ)
    (hq : ∑ i : I, qE i = q) (ht : ∑ i : I, tE i = t)
    (w : ∀ i : I, M i) (hw : ∀ i, w i ∈ (G i).piece (qE i) (tE i)) :
    PiTensorProduct.tprod (BaseRing r) w ∈ bigradedPiTensorSpan hr M G q t :=
  Submodule.subset_span ⟨qE, tE, hq, ht, w, hw, rfl⟩

/-- Polymorphic flattening of nested `bigradedPiTensorSpan` across `piTensorSigmaAlgEquiv.trans piTensorReindexAlgEquiv`. -/
lemma bigradedPiTensorSpan_flatten {r : ℕ} (hr : 1 ≤ r)
    {I : Type*} [Fintype I] [DecidableEq I]
    (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {K : Type*} [Fintype K] [DecidableEq K] (eSig : (Σ i : I, J i) ≃ K)
    (M : K → Type*) [∀ k, CommRing (M k)] [∀ k, Algebra (BaseRing r) (M k)]
    [∀ k, Module ℂ (M k)] [∀ k, IsScalarTower ℂ (BaseRing r) (M k)]
    (G : ∀ k, Bigrading hr (M k))
    (qI tI : I → ℕ) {q t : ℕ} (hq : ∑ i : I, qI i = q) (ht : ∑ i : I, tI i = t)
    (v : ∀ i : I, ⨂[BaseRing r] j : J i, M (eSig ⟨i, j⟩))
    (hv : ∀ i : I, v i ∈ bigradedPiTensorSpan hr (fun j => M (eSig ⟨i, j⟩))
      (fun j => G (eSig ⟨i, j⟩)) (qI i) (tI i)) :
    ((piTensorSigmaAlgEquiv (S := BaseRing r) J (fun p => M (eSig p))).trans
      (piTensorReindexAlgEquiv (S := BaseRing r) M eSig)) (PiTensorProduct.tprod (BaseRing r) v) ∈
      bigradedPiTensorSpan hr M G q t := by
  let step := (piTensorSigmaAlgEquiv (S := BaseRing r) J (fun p => M (eSig p))).trans
    (piTensorReindexAlgEquiv (S := BaseRing r) M eSig)
  have hind : ∀ (U : Finset I)
      (v : ∀ i : I, ⨂[BaseRing r] j : J i, M (eSig ⟨i, j⟩)),
      (∀ i ∈ U, v i ∈ bigradedPiTensorSpan hr (fun j => M (eSig ⟨i, j⟩))
        (fun j => G (eSig ⟨i, j⟩)) (qI i) (tI i)) →
      (∀ i ∉ U, ∃ (qJ tJ : J i → ℕ),
        (∑ j : J i, qJ j) = qI i ∧ (∑ j : J i, tJ j) = tI i ∧
        ∃ u : ∀ j : J i, M (eSig ⟨i, j⟩),
        (∀ j, u j ∈ (G (eSig ⟨i, j⟩)).piece (qJ j) (tJ j)) ∧
        v i = PiTensorProduct.tprod (BaseRing r) u) →
      step (PiTensorProduct.tprod (BaseRing r) v) ∈ bigradedPiTensorSpan hr M G q t := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro v _ hexp
      choose qJ tJ hqJ htJ u hu hv_eq using fun i => hexp i (Finset.notMem_empty i)
      rw [show v = fun i => PiTensorProduct.tprod (BaseRing r) (u i) from funext hv_eq]
      change piTensorReindexAlgEquiv (S := BaseRing r) M eSig
        (piTensorSigmaAlgEquiv (S := BaseRing r) J (fun p => M (eSig p))
          (PiTensorProduct.tprod (BaseRing r)
            (fun i => PiTensorProduct.tprod (BaseRing r)
              (fun j => (fun p : Σ i, J i => u p.1 p.2) ⟨i, j⟩)))) ∈ _
      rw [piTensorSigmaAlgEquiv_tprod (S := BaseRing r) J (fun p => M (eSig p)) (fun p => u p.1 p.2)]
      let hcast : ∀ {a b : K} (h : a = b), M a → M b := fun h x => h ▸ x
      let uFlat : ∀ k : K, M k := fun k => hcast (eSig.apply_symm_apply k) (u (eSig.symm k).1 (eSig.symm k).2)
      have hre : (fun p : (Σ i : I, J i) => u p.1 p.2) = fun p => uFlat (eSig p) := funext fun p => by
        dsimp only [uFlat]
        have hgen : ∀ (p₁ p₂ : Σ i : I, J i) (hp : p₁ = p₂) (he : eSig p₁ = eSig p₂),
            u p₂.1 p₂.2 = hcast he (u p₁.1 p₁.2) := by rintro _ _ rfl _; rfl
        exact hgen (eSig.symm (eSig p)) p (eSig.symm_apply_apply p) (eSig.apply_symm_apply (eSig p))
      rw [hre, piTensorReindexAlgEquiv_tprod]
      refine Submodule.subset_span
        ⟨fun k => qJ (eSig.symm k).1 (eSig.symm k).2,
         fun k => tJ (eSig.symm k).1 (eSig.symm k).2, ?_, ?_, uFlat, ?_, rfl⟩
      · rw [← Fintype.sum_equiv eSig (fun p => qJ p.1 p.2) _ (fun p => by rw [Equiv.symm_apply_apply]),
          Fintype.sum_sigma, ← hq]
        exact Finset.sum_congr rfl fun i _ => hqJ i
      · rw [← Fintype.sum_equiv eSig (fun p => tJ p.1 p.2) _ (fun p => by rw [Equiv.symm_apply_apply]),
          Fintype.sum_sigma, ← ht]
        exact Finset.sum_congr rfl fun i _ => htJ i
      · intro k
        have hgen : ∀ (a b : K) (h : a = b) (x : M a) (qa ta : ℕ),
            x ∈ (G a).piece qa ta → hcast h x ∈ (G b).piece qa ta := by
          rintro a _ rfl _ _ _ hx; exact hx
        exact hgen _ k (eSig.apply_symm_apply k) _ _ _ (hu (eSig.symm k).1 (eSig.symm k).2)
    | insert i₀ s hi₀ ih =>
      intro v hU hexp
      rw [← Function.update_eq_self i₀ v]
      refine Submodule.span_induction
        (p := fun x _ => step (PiTensorProduct.tprod (BaseRing r) (Function.update v i₀ x)) ∈
          bigradedPiTensorSpan hr M G q t)
        ?_ (by rw [MultilinearMap.map_update_zero, map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [MultilinearMap.map_update_add, map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by
          rw [← baseRing_piTensor_algebraMap_smul_eq r c a, MultilinearMap.map_update_smul,
            RingHom.id_apply, map_smul step, baseRing_piTensor_algebraMap_smul_eq r]
          exact Submodule.smul_mem _ c ha) (hU i₀ (Finset.mem_insert_self i₀ s))
      rintro x hx
      refine ih (Function.update v i₀ x) ?_ ?_
      · intro i hi
        have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
        rw [Function.update_of_ne hne]; exact hU i (Finset.mem_insert_of_mem hi)
      · intro i hi
        by_cases hii : i = i₀
        · subst hii; rw [Function.update_self]; exact hx
        · rw [Function.update_of_ne hii]
          exact hexp i (fun h => (Finset.mem_insert.mp h).elim hii hi)
  exact hind Finset.univ v (fun i _ => hv i) (fun i h => absurd (Finset.mem_univ i) h)

set_option maxHeartbeats 400000 in
/-- `blockProcesiRefineComp` maps `(blockProcesiBigrading hr lam B.1 e_B).piece q t` into
`bigradedPiTensorSpan` of the subblock `blockProcesiBigrading`s with matching total `(q, t)`. -/
lemma blockProcesiRefineComp_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (e_B : L_B ≃ CellsOf (blockSum lam B.1))
    (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (ec : ∀ E : SubBlocks π B.1, {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1))
    {q t : ℕ} {y : BlockProcesi hr lam B.1 L_B e_B}
    (hy : y ∈ (blockProcesiBigrading hr lam B.1 e_B).piece q t) :
    blockProcesiRefineComp H hr lam hle B e_B c ec y ∈
      bigradedPiTensorSpan hr
        (fun E : SubBlocks π B.1 => BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec E))
        (fun E => blockProcesiBigrading hr lam E.1.1 (ec E)) q t := by
  have hneSub : Nonempty (SubBlocks π B.1) := by
    obtain ⟨i, hiB⟩ := τ.nonempty_of_mem_parts B.2
    rw [← biUnion_subBlocks hle B] at hiB
    rcases Finset.mem_biUnion.mp hiB with ⟨E, _, _⟩
    exact ⟨E⟩
  let E₀ : SubBlocks π B.1 := Classical.arbitrary (SubBlocks π B.1)
  dsimp only [blockProcesiBigrading, Bigrading.quotientIdeal] at hy
  rcases Submodule.mem_map.mp hy with ⟨u, hu, rfl⟩
  let bT := _root_.Basis.piTensorProduct (fun _ : L_B => blockTautAlgBasis hr lam B.1)
  have hu_eq : Ideal.Quotient.mk (altRadical (blockTautAlgBasis hr lam B.1) e_B) u =
      ∑ f : L_B → CellsOf (blockSum lam B.1),
        bT.repr u f • procesiMk (blockTautAlgBasis hr lam B.1) e_B
          (PiTensorProduct.tprod (BaseRing r) (fun l => blockTautAlgBasis hr lam B.1 (f l))) := by
    conv_lhs => rw [← bT.sum_repr u]
    change procesiMk (blockTautAlgBasis hr lam B.1) e_B _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, _root_.Basis.piTensorProduct_apply]
  change blockProcesiRefineComp H hr lam hle B e_B c ec
      (Ideal.Quotient.mk (altRadical (blockTautAlgBasis hr lam B.1) e_B) u) ∈ _
  rw [hu_eq, map_sum]
  refine Submodule.sum_mem _ fun f _ => ?_
  rw [map_smul, blockProcesiRefineComp_mk_tprod]
  have hf := hu f
  dsimp only at hf
  split_ifs at hf with hcond
  · have hfac := fun E => blockProcesiRefineComp_basis_mem_piece hr lam B c ec f E
    -- Absorb the scalar `bT.repr u f ∈ baseRingDeg hr (q - ∑ l, (f l).1.2)` into slot `E₀`!
    let w : ∀ E : SubBlocks π B.1, BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec E) :=
      fun E => procesiMk (blockTautAlgBasis hr lam E.1.1) (ec E)
        (PiTensorProduct.tprod (BaseRing r) (fun l : {l : L_B // c.1 l = E} =>
          blockTautProj lam E.2 (blockTautAlgBasis hr lam B.1 (f l.1))))
    let w' : ∀ E : SubBlocks π B.1, BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec E) :=
      Function.update w E₀ (bT.repr u f • w E₀)
    have hsm : bT.repr u f • PiTensorProduct.tprod (BaseRing r) w =
        PiTensorProduct.tprod (BaseRing r) w' :=
      tprod_smul_eq_update (R := BaseRing r) w E₀ (bT.repr u f)
    change bT.repr u f • PiTensorProduct.tprod (BaseRing r) w ∈ _
    rw [hsm]
    let qE : SubBlocks π B.1 → ℕ := fun E => ∑ l : {l : L_B // c.1 l = E}, (f l.1).1.2
    let tE : SubBlocks π B.1 → ℕ := fun E => ∑ l : {l : L_B // c.1 l = E}, (f l.1).1.1
    let eL : (Σ E : SubBlocks π B.1, {l : L_B // c.1 l = E}) ≃ L_B :=
      { toFun := fun ⟨_, l⟩ => l.1
        invFun := fun l => ⟨c.1 l, ⟨l, rfl⟩⟩
        left_inv := fun ⟨E, ⟨l, hl⟩⟩ => by subst hl; rfl
        right_inv := fun _ => rfl }
    have hsum_qE : ∑ E : SubBlocks π B.1, qE E = ∑ l : L_B, (f l).1.2 := by
      trans (∑ p : (Σ E : SubBlocks π B.1, {l : L_B // c.1 l = E}), (f p.2.1).1.2)
      · exact (Fintype.sum_sigma (fun p : (Σ E : SubBlocks π B.1, {l : L_B // c.1 l = E}) =>
          (f p.2.1).1.2)).symm
      · exact Fintype.sum_equiv eL _ _ (fun _ => rfl)
    have hsum_tE : ∑ E : SubBlocks π B.1, tE E = t := by
      rw [← hcond.1]
      trans (∑ p : (Σ E : SubBlocks π B.1, {l : L_B // c.1 l = E}), (f p.2.1).1.1)
      · exact (Fintype.sum_sigma (fun p : (Σ E : SubBlocks π B.1, {l : L_B // c.1 l = E}) =>
          (f p.2.1).1.1)).symm
      · exact Fintype.sum_equiv eL _ _ (fun _ => rfl)
    refine tprod_mem_bigradedPiTensorSpan hr
      (Function.update qE E₀ ((q - ∑ l, (f l).1.2) + qE E₀)) tE ?_ hsum_tE w' ?_
    · rw [Finset.sum_update_of_mem (Finset.mem_univ E₀), Finset.sdiff_singleton_eq_erase,
        add_assoc, Finset.add_sum_erase _ _ (Finset.mem_univ E₀), hsum_qE]
      exact Nat.sub_add_cancel hcond.2
    · intro E
      dsimp only [w']
      by_cases hE : E = E₀
      · subst hE; simp only [Function.update_self]
        exact (blockProcesiBigrading hr lam E₀.1.1 (ec E₀)).smul_mem hf (hfac E₀)
      · simp only [Function.update_of_ne hE]
        exact hfac E
  · rw [Submodule.mem_bot] at hf
    rw [hf]
    exact @mem_of_zero_smul (BaseRing r)
      (⨂[BaseRing r] E : SubBlocks π B.1, BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec E))
      _ _ _ _ _ _

/-- Subblock relabeling helper for `partAlgIncl` on a single block `B : τ.parts`. -/
noncomputable def partAlgInclRelab {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : τ.parts) :
    (⨂[BaseRing r] E : SubBlocks π B.1,
      BlockProcesi hr lam E.1.1 {l : (coarsenLabelAlloc hle lam L).1 B // (subAllocOf hle lam L B).1 l = E}
        ((subAllocFiberEquiv hle lam L B E).trans
          ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1))))) →ₐ[BaseRing r]
    (⨂[BaseRing r] E : SubBlocks π B.1,
      BlockProcesi hr lam E.1.1 (L.1 E.1)
        ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))) :=
  piTensorProductMapAlgHom
    (A := fun E : SubBlocks π B.1 =>
      BlockProcesi hr lam E.1.1 {l : (coarsenLabelAlloc hle lam L).1 B // (subAllocOf hle lam L B).1 l = E}
        ((subAllocFiberEquiv hle lam L B E).trans
          ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))))
    (B := fun E : SubBlocks π B.1 =>
      BlockProcesi hr lam E.1.1 (L.1 E.1)
        ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1))))
    (fun E =>
      (procesiRelabel (blockTautAlgBasis hr lam E.1.1)
        ((subAllocFiberEquiv hle lam L B E).trans
          ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1))))
        ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))
        (subAllocFiberEquiv hle lam L B E)).toAlgHom)

lemma partAlgInclRelab_tprod {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : τ.parts)
    (u : ∀ E : SubBlocks π B.1,
      BlockProcesi hr lam E.1.1 {l : (coarsenLabelAlloc hle lam L).1 B // (subAllocOf hle lam L B).1 l = E}
        ((subAllocFiberEquiv hle lam L B E).trans
          ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1))))) :
    partAlgInclRelab hr lam hle L B (PiTensorProduct.tprod (BaseRing r) u) =
      PiTensorProduct.tprod (BaseRing r) (fun E : SubBlocks π B.1 =>
        procesiRelabel (blockTautAlgBasis hr lam E.1.1)
          ((subAllocFiberEquiv hle lam L B E).trans
            ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1))))
          ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))
          (subAllocFiberEquiv hle lam L B E) (u E)) :=
  piTensorProductMapAlgHom_tprod (S := BaseRing r) _ u

/-- Single-block refinement + relabeling map for `partAlgIncl`. -/
noncomputable def partAlgInclBlock {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : τ.parts) :
    BlockProcesi hr lam B.1 ((coarsenLabelAlloc hle lam L).1 B)
      ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1))) →ₐ[BaseRing r]
    (⨂[BaseRing r] E : SubBlocks π B.1,
      BlockProcesi hr lam E.1.1 (L.1 E.1)
        ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))) :=
  (partAlgInclRelab hr lam hle L B).comp
    (blockProcesiRefineComp H hr lam hle B
      ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
      (subAllocOf hle lam L B)
      (fun E => (subAllocFiberEquiv hle lam L B E).trans
        ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))))

lemma partAlgInclBlock_apply {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : τ.parts)
    (y : BlockProcesi hr lam B.1 ((coarsenLabelAlloc hle lam L).1 B)
      ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :
    partAlgInclBlock H hr lam hle L B y =
      partAlgInclRelab hr lam hle L B
        (blockProcesiRefineComp H hr lam hle B
          ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (subAllocOf hle lam L B)
          (fun E => (subAllocFiberEquiv hle lam L B E).trans
            ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))) y) :=
  rfl

lemma partAlgInclBlock_mk_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : τ.parts)
    (x : ∀ B' : τ.parts, (coarsenLabelAlloc hle lam L).1 B' → BlockTautAlg lam B'.1) :
    partAlgInclBlock H hr lam hle L B
        (procesiMk (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (PiTensorProduct.tprod (BaseRing r) (x B))) =
      PiTensorProduct.tprod (BaseRing r) (fun E : SubBlocks π B.1 =>
        procesiMk (blockTautAlgBasis hr lam E.1.1)
          ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l : L.1 E.1 =>
            blockTautProj lam (subset_parentBlock hle E.1)
              (x (parentBlock hle E.1)
                ⟨l.1, Finset.mem_biUnion.mpr
                  ⟨⟨E.1, subset_parentBlock hle E.1⟩, Finset.mem_univ _, l.2⟩⟩)))) := by
  rw [partAlgInclBlock_apply, blockProcesiRefineComp_mk_tprod, partAlgInclRelab_tprod]
  congr 1; funext E
  rw [procesiRelabel_mk_tprod]
  congr 2; funext l
  have hPB : parentBlock hle E.1 = B := parentBlock_eq_of_subset hle E.2
  have htr : ∀ (B₁ B₂ : τ.parts) (hBB : B₁ = B₂) (h1 : E.1.1 ⊆ B₁.1) (h2 : E.1.1 ⊆ B₂.1)
      (hl1 : l.1 ∈ (coarsenLabelAlloc hle lam L).1 B₁)
      (hl2 : l.1 ∈ (coarsenLabelAlloc hle lam L).1 B₂),
      blockTautProj lam h1 (x B₁ ⟨l.1, hl1⟩) = blockTautProj lam h2 (x B₂ ⟨l.1, hl2⟩) := by
    rintro B₁ _ rfl _ _ _ _; rfl
  exact htr B (parentBlock hle E.1) hPB.symm E.2 (subset_parentBlock hle E.1) _ _

/-- Flattening isomorphism `⨂_B ⨂_{E ⊆ B} BlockProcesi E ≃ₐ ⨂_E BlockProcesi E` for `partAlgIncl`. -/
noncomputable def partAlgInclFlatten {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    (⨂[BaseRing r] B : τ.parts, ⨂[BaseRing r] E : SubBlocks π B.1,
      BlockProcesi hr lam E.1.1 (L.1 E.1)
        ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))) ≃ₐ[BaseRing r]
    (⨂[BaseRing r] E : π.parts,
      BlockProcesi hr lam E.1 (L.1 E)
        ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))) :=
  (piTensorSigmaAlgEquiv (S := BaseRing r) (fun B : τ.parts => SubBlocks π B.1)
    (fun p : (Σ B : τ.parts, SubBlocks π B.1) =>
      BlockProcesi hr lam p.2.1.1 (L.1 p.2.1)
        ((allocBlockEquiv lam π L p.2.1).symm.trans (cellsEquivFin (blockSum lam p.2.1.1))))).trans
    (piTensorReindexAlgEquiv (S := BaseRing r)
      (fun E : π.parts => BlockProcesi hr lam E.1 (L.1 E)
        ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1))))
      (subBlocksSigmaEquiv hle))

lemma partAlgInclFlatten_eq {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (z) :
    partAlgInclFlatten hr lam hle L z =
      ((piTensorSigmaAlgEquiv (S := BaseRing r) (fun B : τ.parts => SubBlocks π B.1)
        (fun p : (Σ B : τ.parts, SubBlocks π B.1) =>
          BlockProcesi hr lam p.2.1.1 (L.1 p.2.1)
            ((allocBlockEquiv lam π L p.2.1).symm.trans (cellsEquivFin (blockSum lam p.2.1.1))))).trans
        (piTensorReindexAlgEquiv (S := BaseRing r)
          (fun E : π.parts => BlockProcesi hr lam E.1 (L.1 E)
            ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1))))
          (subBlocksSigmaEquiv hle))) z :=
  rfl

lemma partAlgInclFlatten_tprod_tprod {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (u : ∀ E : π.parts, BlockProcesi hr lam E.1 (L.1 E)
      ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))) :
    partAlgInclFlatten hr lam hle L
        (PiTensorProduct.tprod (BaseRing r) (fun B : τ.parts =>
          PiTensorProduct.tprod (BaseRing r) (fun E : SubBlocks π B.1 => u E.1))) =
      PiTensorProduct.tprod (BaseRing r) u := by
  have h1 := piTensorSigmaAlgEquiv_tprod (S := BaseRing r)
    (fun B : τ.parts => SubBlocks π B.1)
    (fun p : (Σ B : τ.parts, SubBlocks π B.1) =>
      BlockProcesi hr lam p.2.1.1 (L.1 p.2.1)
        ((allocBlockEquiv lam π L p.2.1).symm.trans (cellsEquivFin (blockSum lam p.2.1.1))))
    (fun p => u p.2.1)
  have h2 := piTensorReindexAlgEquiv_tprod (S := BaseRing r)
    (fun E : π.parts => BlockProcesi hr lam E.1 (L.1 E)
      ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1))))
    (subBlocksSigmaEquiv hle) u
  exact (congrArg (piTensorReindexAlgEquiv (S := BaseRing r) _ (subBlocksSigmaEquiv hle)) h1).trans h2

attribute [irreducible] partAlgInclRelab partAlgInclBlock partAlgInclFlatten

/-- Component homomorphism of `partAlgIncl` at a fixed `L : LabelAlloc π`. -/
noncomputable def partAlgInclComp {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    (⨂[BaseRing r] B : τ.parts,
      BlockProcesi hr lam B.1 ((coarsenLabelAlloc hle lam L).1 B)
        ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))) →ₐ[BaseRing r]
    (⨂[BaseRing r] E : π.parts,
      BlockProcesi hr lam E.1 (L.1 E)
        ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))) :=
  piTensorMapFlattenAlgHom (S := BaseRing r) (fun B : τ.parts => SubBlocks π B.1)
    (subBlocksSigmaEquiv hle)
    (fun B : τ.parts => BlockProcesi hr lam B.1 ((coarsenLabelAlloc hle lam L).1 B)
      ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (fun E : π.parts => BlockProcesi hr lam E.1 (L.1 E)
      ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1))))
    (partAlgInclBlock H hr lam hle L)

/-- **Canonical Partition Inclusion Homomorphism** (`paper.tex`, Lemma 5 / `lem:inclusions`):
`partAlgIncl H hr lam (hle : π ≤ τ) : PartAlg hr lam τ →ₐ[BaseRing r] PartAlg hr lam π`. -/
noncomputable def partAlgIncl {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ) :
    PartAlg hr lam τ →ₐ[BaseRing r] PartAlg hr lam π :=
  AlgHom.pi fun L =>
    (partAlgInclComp H hr lam hle L).comp
      (Pi.evalAlgHom (BaseRing r) _ (coarsenLabelAlloc hle lam L))

lemma partAlgIncl_apply {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (f : PartAlg hr lam τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    partAlgIncl H hr lam hle f L = partAlgInclComp H hr lam hle L (f (coarsenLabelAlloc hle lam L)) :=
  rfl

lemma partAlgInclComp_tprod_block {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (w : ∀ B : τ.parts, BlockProcesi hr lam B.1 ((coarsenLabelAlloc hle lam L).1 B)
      ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :
    partAlgInclComp H hr lam hle L (PiTensorProduct.tprod (BaseRing r) w) =
      partAlgInclFlatten hr lam hle L
        (PiTensorProduct.tprod (BaseRing r) (fun B : τ.parts => partAlgInclBlock H hr lam hle L B (w B))) :=
  (piTensorMapFlattenAlgHom_tprod (S := BaseRing r) (fun B : τ.parts => SubBlocks π B.1)
    (subBlocksSigmaEquiv hle)
    (fun B : τ.parts => BlockProcesi hr lam B.1 ((coarsenLabelAlloc hle lam L).1 B)
      ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (fun E : π.parts => BlockProcesi hr lam E.1 (L.1 E)
      ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1))))
    (partAlgInclBlock H hr lam hle L) w).trans
    (partAlgInclFlatten_eq hr lam hle L _).symm

/-- Component-level evaluation of `partAlgInclComp` on a pure tensor of `procesiMk (tprod (x B))`. -/
lemma partAlgInclComp_apply_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (x : ∀ B : τ.parts, (coarsenLabelAlloc hle lam L).1 B → BlockTautAlg lam B.1) :
    partAlgInclComp H hr lam hle L
        (PiTensorProduct.tprod (BaseRing r) (fun B : τ.parts =>
          procesiMk (blockTautAlgBasis hr lam B.1)
            ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans
              (cellsEquivFin (blockSum lam B.1)))
            (PiTensorProduct.tprod (BaseRing r) (x B)))) =
      PiTensorProduct.tprod (BaseRing r) (fun E : π.parts =>
        procesiMk (blockTautAlgBasis hr lam E.1)
          ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l : L.1 E =>
            blockTautProj lam (subset_parentBlock hle E)
              (x (parentBlock hle E)
                ⟨l.1, Finset.mem_biUnion.mpr ⟨⟨E, subset_parentBlock hle E⟩, Finset.mem_univ _, l.2⟩⟩)))) := by
  refine (partAlgInclComp_tprod_block H hr lam hle L _).trans ?_
  refine (congrArg (partAlgInclFlatten hr lam hle L)
    (congrArg (PiTensorProduct.tprod (BaseRing r))
      (funext fun B => partAlgInclBlock_mk_tprod H hr lam hle L B x))).trans ?_
  exact partAlgInclFlatten_tprod_tprod hr lam hle L (fun E : π.parts =>
    procesiMk (blockTautAlgBasis hr lam E.1)
      ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))
      (PiTensorProduct.tprod (BaseRing r) (fun l : L.1 E =>
        blockTautProj lam (subset_parentBlock hle E)
          (x (parentBlock hle E)
            ⟨l.1, Finset.mem_biUnion.mpr ⟨⟨E, subset_parentBlock hle E⟩, Finset.mem_univ _, l.2⟩⟩))))

attribute [irreducible] partAlgInclComp partAlgIncl

/-- Exact evaluation of `partAlgIncl` on a pure tensor at component `L : LabelAlloc π`. -/
lemma partAlgIncl_apply_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (f : PartAlg hr lam τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (x : ∀ B : τ.parts, (coarsenLabelAlloc hle lam L).1 B → BlockTautAlg lam B.1)
    (hfL : f (coarsenLabelAlloc hle lam L) =
      PiTensorProduct.tprod (BaseRing r) (fun B : τ.parts =>
        procesiMk (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans
            (cellsEquivFin (blockSum lam B.1)))
          (PiTensorProduct.tprod (BaseRing r) (x B)))) :
    partAlgIncl H hr lam hle f L =
      PiTensorProduct.tprod (BaseRing r) (fun E : π.parts =>
        procesiMk (blockTautAlgBasis hr lam E.1)
          ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l : L.1 E =>
            blockTautProj lam (subset_parentBlock hle E)
              (x (parentBlock hle E)
                ⟨l.1, Finset.mem_biUnion.mpr ⟨⟨E, subset_parentBlock hle E⟩, Finset.mem_univ _, l.2⟩⟩)))) := by
  rw [partAlgIncl_apply, hfL]
  exact partAlgInclComp_apply_tprod H hr lam hle L x

/-- Polymorphic generator extensionality for `BaseRing r`-algebra homomorphisms out of a finite
tensor product of `BlockProcesi` algebras: two maps agree everywhere if they agree on every pure
tensor of `procesiMk (tprod (x i))`. -/
lemma blockProcesiPiTensor_ext_tprod {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {I : Type} [Fintype I] [DecidableEq I]
    (B : I → Finset (Fin r)) (L : I → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (e : ∀ i, L i ≃ CellsOf (blockSum lam (B i)))
    {M : Type*} [Semiring M] [Algebra (BaseRing r) M]
    (f g : (⨂[BaseRing r] i : I, BlockProcesi hr lam (B i) (L i) (e i)) →ₐ[BaseRing r] M)
    (h : ∀ (x : ∀ i : I, L i → BlockTautAlg lam (B i)),
      f (PiTensorProduct.tprod (BaseRing r) (fun i =>
          procesiMk (blockTautAlgBasis hr lam (B i)) (e i) (PiTensorProduct.tprod (BaseRing r) (x i)))) =
      g (PiTensorProduct.tprod (BaseRing r) (fun i =>
          procesiMk (blockTautAlgBasis hr lam (B i)) (e i) (PiTensorProduct.tprod (BaseRing r) (x i)))))
    (u : ⨂[BaseRing r] i : I, BlockProcesi hr lam (B i) (L i) (e i)) :
    f u = g u := by
  have hind : ∀ (U : Finset I)
      (w : ∀ i : I, BlockProcesi hr lam (B i) (L i) (e i)),
      (∀ i ∉ U, ∃ x : L i → BlockTautAlg lam (B i),
        w i = procesiMk (blockTautAlgBasis hr lam (B i)) (e i) (PiTensorProduct.tprod (BaseRing r) x)) →
      f (PiTensorProduct.tprod (BaseRing r) w) = g (PiTensorProduct.tprod (BaseRing r) w) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro w hw
      choose x hx using fun i => hw i (Finset.notMem_empty i)
      rw [show w = fun i => procesiMk (blockTautAlgBasis hr lam (B i)) (e i)
        (PiTensorProduct.tprod (BaseRing r) (x i)) from funext hx]
      exact h x
    | insert i₀ s hi₀ ih =>
      intro w hw
      rw [← Function.update_eq_self i₀ w]
      obtain ⟨t, ht⟩ := procesiMk_surjective (blockTautAlgBasis hr lam (B i₀)) (e i₀) (w i₀)
      rw [← ht]
      clear ht
      induction t using PiTensorProduct.induction_on with
      | smul_tprod a x =>
        rw [map_smul, MultilinearMap.map_update_smul, RingHom.id_apply, map_smul, map_smul]
        congr 1
        refine ih (Function.update w i₀
          (procesiMk (blockTautAlgBasis hr lam (B i₀)) (e i₀) (PiTensorProduct.tprod (BaseRing r) x)))
          fun i hi => ?_
        by_cases hii : i = i₀
        · subst hii; rw [Function.update_self]; exact ⟨x, rfl⟩
        · rw [Function.update_of_ne hii]
          exact hw i (fun hm => (Finset.mem_insert.mp hm).elim hii hi)
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, MultilinearMap.map_update_add, map_add, map_add, h₁, h₂]
  induction u using PiTensorProduct.induction_on with
  | smul_tprod a w =>
    rw [map_smul, map_smul]
    congr 1
    exact hind Finset.univ w (fun i hi => absurd (Finset.mem_univ i) hi)
  | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- Transport of a `PartAlg` fiber along an equality of label allocations as a `BaseRing r`-algebra hom. -/
noncomputable def partAlgFiberCast {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : SetPart r) {L₁ L₂ : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)}
    (hL : L₁ = L₂) :
    (⨂[BaseRing r] B : π.parts,
      BlockProcesi hr lam B.1 (L₁.1 B)
        ((allocBlockEquiv lam π L₁ B).symm.trans (cellsEquivFin (blockSum lam B.1)))) →ₐ[BaseRing r]
    (⨂[BaseRing r] B : π.parts,
      BlockProcesi hr lam B.1 (L₂.1 B)
        ((allocBlockEquiv lam π L₂ B).symm.trans (cellsEquivFin (blockSum lam B.1)))) := by
  subst hL; exact AlgHom.id (BaseRing r) _

/-- **Functoriality (identity)**: `partAlgIncl le_rfl = id`. -/
lemma partAlgIncl_id {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (f : PartAlg hr lam π) :
    partAlgIncl H hr lam (le_refl π) f = f := by
  funext L
  have hcoars : coarsenLabelAlloc (le_refl π) lam L = L := by
    apply Subtype.ext; funext B; ext x
    simp only [coarsenLabelAlloc, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨E, hxE⟩
      have hEB : E.1 = B := by
        obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts E.1.2
        exact Subtype.ext (π.eq_of_mem_parts E.1.2 B.2 hi (E.2 hi))
      exact hEB ▸ hxE
    · intro hxB; exact ⟨⟨B, Finset.Subset.refl B.1⟩, hxB⟩
  have hcast : partAlgFiberCast hr lam π hcoars (f (coarsenLabelAlloc (le_refl π) lam L)) = f L := by
    have hgen : ∀ (M : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (hM : M = L),
        partAlgFiberCast hr lam π hM (f M) = f L := by rintro _ rfl; rfl
    exact hgen _ hcoars
  rw [partAlgIncl_apply, ← hcast]
  refine blockProcesiPiTensor_ext_tprod hr lam (fun B : π.parts => B.1)
    (fun B => (coarsenLabelAlloc (le_refl π) lam L).1 B)
    (fun B => (allocBlockEquiv lam π (coarsenLabelAlloc (le_refl π) lam L) B).symm.trans
      (cellsEquivFin (blockSum lam B.1)))
    (partAlgInclComp H hr lam (le_refl π) L) (partAlgFiberCast hr lam π hcoars)
    (fun x => ?_) (f (coarsenLabelAlloc (le_refl π) lam L))
  rw [partAlgInclComp_apply_tprod]
  have hcast_tprod : ∀ (M : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (hM : M = L)
      (y : ∀ B : π.parts, M.1 B → BlockTautAlg lam B.1),
      partAlgFiberCast hr lam π hM
        (PiTensorProduct.tprod (BaseRing r) (fun B =>
          procesiMk (blockTautAlgBasis hr lam B.1)
            ((allocBlockEquiv lam π M B).symm.trans (cellsEquivFin (blockSum lam B.1)))
            (PiTensorProduct.tprod (BaseRing r) (y B)))) =
      PiTensorProduct.tprod (BaseRing r) (fun E : π.parts =>
        procesiMk (blockTautAlgBasis hr lam E.1)
          ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l : L.1 E => y E ⟨l.1, hM.symm ▸ l.2⟩))) := by
    rintro _ rfl _; rfl
  rw [hcast_tprod _ hcoars x]
  congr 1; funext E; congr 2; funext l
  have hPB : parentBlock (le_refl π) E = E :=
    parentBlock_eq_of_subset (le_refl π) (Finset.Subset.refl E.1)
  have htr : ∀ (B : π.parts) (hBE : B = E) (hsub : E.1 ⊆ B.1)
      (hl1 : l.1 ∈ (coarsenLabelAlloc (le_refl π) lam L).1 B)
      (hl2 : l.1 ∈ (coarsenLabelAlloc (le_refl π) lam L).1 E),
      blockTautProj lam hsub (x B ⟨l.1, hl1⟩) = x E ⟨l.1, hl2⟩ := by
    rintro _ rfl _ _ _; exact blockTautProj_id lam _ _
  exact htr (parentBlock (le_refl π) E) hPB (subset_parentBlock (le_refl π) E) _ _

set_option maxHeartbeats 400000 in
/-- **Functoriality (composition)**: `partAlgIncl h₁₂ (partAlgIncl h₂₃ f) = partAlgIncl (h₁₂.trans h₂₃) f`. -/
lemma partAlgIncl_comp {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π σ τ : SetPart r} (h₁₂ : π ≤ σ) (h₂₃ : σ ≤ τ)
    (f : PartAlg hr lam τ) :
    partAlgIncl H hr lam h₁₂ (partAlgIncl H hr lam h₂₃ f) =
      partAlgIncl H hr lam (h₁₂.trans h₂₃) f := by
  funext L
  let Lσ := coarsenLabelAlloc h₁₂ lam L
  let Lτ := coarsenLabelAlloc (h₁₂.trans h₂₃) lam L
  have hcoars : coarsenLabelAlloc h₂₃ lam Lσ = Lτ := by
    apply Subtype.ext; funext B; ext x
    simp only [Lσ, Lτ, coarsenLabelAlloc, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨C, E, hxE⟩
      exact ⟨⟨E.1, E.2.trans C.2⟩, hxE⟩
    · rintro ⟨E, hxE⟩
      let C := parentBlock h₁₂ E.1
      have hCB : C.1 ⊆ B.1 := by
        obtain ⟨i, hiE⟩ := π.nonempty_of_mem_parts E.1.2
        have hP : parentBlock h₂₃ C = B :=
          Subtype.ext (τ.eq_of_mem_parts (parentBlock h₂₃ C).2 B.2
            (subset_parentBlock h₂₃ C (subset_parentBlock h₁₂ E.1 hiE)) (E.2 hiE))
        rw [← hP]; exact subset_parentBlock h₂₃ C
      exact ⟨⟨C, hCB⟩, ⟨E.1, subset_parentBlock h₁₂ E.1⟩, hxE⟩
  have hcast : partAlgFiberCast hr lam τ hcoars (f (coarsenLabelAlloc h₂₃ lam Lσ)) = f Lτ := by
    have hgen : ∀ (M : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size)) (hM : M = Lτ),
        partAlgFiberCast hr lam τ hM (f M) = f Lτ := by rintro _ rfl; rfl
    exact hgen _ hcoars
  rw [partAlgIncl_apply, partAlgIncl_apply, partAlgIncl_apply, ← hcast]
  refine blockProcesiPiTensor_ext_tprod hr lam (fun B : τ.parts => B.1)
    (fun B => (coarsenLabelAlloc h₂₃ lam Lσ).1 B)
    (fun B => (allocBlockEquiv lam τ (coarsenLabelAlloc h₂₃ lam Lσ) B).symm.trans
      (cellsEquivFin (blockSum lam B.1)))
    ((partAlgInclComp H hr lam h₁₂ L).comp (partAlgInclComp H hr lam h₂₃ Lσ))
    ((partAlgInclComp H hr lam (h₁₂.trans h₂₃) L).comp (partAlgFiberCast hr lam τ hcoars))
    (fun x => ?_) (f (coarsenLabelAlloc h₂₃ lam Lσ))
  simp only [AlgHom.comp_apply]
  have hcast_tprod : ∀ (M : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size)) (hM : M = Lτ)
      (y : ∀ B : τ.parts, M.1 B → BlockTautAlg lam B.1),
      partAlgFiberCast hr lam τ hM
        (PiTensorProduct.tprod (BaseRing r) (fun B =>
          procesiMk (blockTautAlgBasis hr lam B.1)
            ((allocBlockEquiv lam τ M B).symm.trans (cellsEquivFin (blockSum lam B.1)))
            (PiTensorProduct.tprod (BaseRing r) (y B)))) =
      PiTensorProduct.tprod (BaseRing r) (fun B : τ.parts =>
        procesiMk (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l : Lτ.1 B => y B ⟨l.1, hM.symm ▸ l.2⟩))) := by
    rintro _ rfl _; rfl
  rw [partAlgInclComp_apply_tprod, partAlgInclComp_apply_tprod, hcast_tprod _ hcoars x,
    partAlgInclComp_apply_tprod]
  congr 1; funext E; congr 2; funext l
  rw [blockTautProj_comp]
  have hP : parentBlock h₂₃ (parentBlock h₁₂ E) = parentBlock (h₁₂.trans h₂₃) E := by
    obtain ⟨i, hiE⟩ := π.nonempty_of_mem_parts E.2
    exact Subtype.ext (τ.eq_of_mem_parts (parentBlock h₂₃ (parentBlock h₁₂ E)).2
      (parentBlock (h₁₂.trans h₂₃) E).2
      (subset_parentBlock h₂₃ _ (subset_parentBlock h₁₂ E hiE))
      (subset_parentBlock (h₁₂.trans h₂₃) E hiE))
  have htr : ∀ (B₁ B₂ : τ.parts) (hBB : B₁ = B₂) (h1 : E.1 ⊆ B₁.1) (h2 : E.1 ⊆ B₂.1)
      (hl1 : l.1 ∈ (coarsenLabelAlloc h₂₃ lam Lσ).1 B₁)
      (hl2 : l.1 ∈ (coarsenLabelAlloc h₂₃ lam Lσ).1 B₂),
      blockTautProj lam h1 (x B₁ ⟨l.1, hl1⟩) = blockTautProj lam h2 (x B₂ ⟨l.1, hl2⟩) := by
    rintro B₁ _ rfl _ _ _ _; rfl
  exact htr _ _ hP _ _ _ _

private lemma partAlgPerm_apply {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) (f : PartAlg hr lam π)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    partAlgPerm hr lam π g f L =
      piTensorProductMapAlgHom (S := BaseRing r)
        (fun B : π.parts =>
          (procesiRelabel (blockTautAlgBasis hr lam B.1)
            ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
            ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
            (genLabelEquiv g L B)).toAlgHom)
        (f (actLabelAlloc g⁻¹ L)) :=
  rfl

set_option maxHeartbeats 400000 in
/-- **`S_n`-equivariance** of `partAlgIncl`. -/
lemma partAlgIncl_perm {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) (f : PartAlg hr lam τ) :
    partAlgIncl H hr lam hle (partAlgPerm hr lam τ g f) =
      partAlgPerm hr lam π g (partAlgIncl H hr lam hle f) := by
  funext L
  let L' := actLabelAlloc g⁻¹ L
  let Lτ := coarsenLabelAlloc hle lam L
  let Lτ' := coarsenLabelAlloc hle lam L'
  have hcoars_act : actLabelAlloc g⁻¹ Lτ = Lτ' := by
    apply Subtype.ext; funext B; ext x
    simp only [L', Lτ, Lτ', coarsenLabelAlloc, Finset.mem_map, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, ⟨E, hyE⟩, rfl⟩; exact ⟨E, y, hyE, rfl⟩
    · rintro ⟨E, y, hyE, rfl⟩; exact ⟨y, ⟨E, hyE⟩, rfl⟩
  let permτ := piTensorProductMapAlgHom (S := BaseRing r)
    (fun B : τ.parts =>
      (procesiRelabel (blockTautAlgBasis hr lam B.1)
        ((allocBlockEquiv lam τ (actLabelAlloc g⁻¹ Lτ) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (genLabelEquiv g Lτ B)).toAlgHom)
  let permπ := piTensorProductMapAlgHom (S := BaseRing r)
    (fun E : π.parts =>
      (procesiRelabel (blockTautAlgBasis hr lam E.1)
        ((allocBlockEquiv lam π L' E).symm.trans (cellsEquivFin (blockSum lam E.1)))
        ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))
        (genLabelEquiv g L E)).toAlgHom)
  have hcast : partAlgFiberCast hr lam τ hcoars_act (f (actLabelAlloc g⁻¹ Lτ)) = f Lτ' := by
    have hgen : ∀ (M : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size)) (hM : M = Lτ'),
        partAlgFiberCast hr lam τ hM (f M) = f Lτ' := by rintro _ rfl; rfl
    exact hgen _ hcoars_act
  rw [partAlgIncl_apply, partAlgPerm_apply, partAlgPerm_apply, partAlgIncl_apply, ← hcast]
  refine blockProcesiPiTensor_ext_tprod hr lam (fun B : τ.parts => B.1)
    (fun B => (actLabelAlloc g⁻¹ Lτ).1 B)
    (fun B => (allocBlockEquiv lam τ (actLabelAlloc g⁻¹ Lτ) B).symm.trans
      (cellsEquivFin (blockSum lam B.1)))
    ((partAlgInclComp H hr lam hle L).comp permτ)
    ((permπ.comp (partAlgInclComp H hr lam hle L')).comp (partAlgFiberCast hr lam τ hcoars_act))
    (fun x => ?_) (f (actLabelAlloc g⁻¹ Lτ))
  simp only [AlgHom.comp_apply]
  have hpermτ : permτ (PiTensorProduct.tprod (BaseRing r) (fun B : τ.parts =>
      procesiMk (blockTautAlgBasis hr lam B.1)
        ((allocBlockEquiv lam τ (actLabelAlloc g⁻¹ Lτ) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (PiTensorProduct.tprod (BaseRing r) (x B)))) =
    PiTensorProduct.tprod (BaseRing r) (fun B : τ.parts =>
      procesiMk (blockTautAlgBasis hr lam B.1)
        ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (PiTensorProduct.tprod (BaseRing r) (fun l : Lτ.1 B => x B ((genLabelEquiv g Lτ B).symm l)))) := by
    dsimp only [permτ]
    rw [piTensorProductMapAlgHom_tprod]
    congr 1; funext B
    rw [AlgEquiv.coe_toAlgHom, procesiRelabel_mk_tprod]
  have hcast_tprod : ∀ (M : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size)) (hM : M = Lτ')
      (y : ∀ B : τ.parts, M.1 B → BlockTautAlg lam B.1),
      partAlgFiberCast hr lam τ hM
        (PiTensorProduct.tprod (BaseRing r) (fun B =>
          procesiMk (blockTautAlgBasis hr lam B.1)
            ((allocBlockEquiv lam τ M B).symm.trans (cellsEquivFin (blockSum lam B.1)))
            (PiTensorProduct.tprod (BaseRing r) (y B)))) =
      PiTensorProduct.tprod (BaseRing r) (fun B : τ.parts =>
        procesiMk (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam τ Lτ' B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l : Lτ'.1 B => y B ⟨l.1, hM.symm ▸ l.2⟩))) := by
    rintro _ rfl _; rfl
  rw [hpermτ, partAlgInclComp_apply_tprod, hcast_tprod _ hcoars_act x,
    partAlgInclComp_apply_tprod]
  dsimp only [permπ]
  rw [piTensorProductMapAlgHom_tprod]
  congr 1; funext E
  rw [AlgEquiv.coe_toAlgHom, procesiRelabel_mk_tprod]
  rfl

set_option maxHeartbeats 400000 in
lemma partAlgInclBlock_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : τ.parts)
    {qB tB : ℕ}
    {y : BlockProcesi hr lam B.1 ((coarsenLabelAlloc hle lam L).1 B)
      ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))}
    (hy : y ∈ (blockProcesiBigrading hr lam B.1 _).piece qB tB) :
    partAlgInclBlock H hr lam hle L B y ∈
      bigradedPiTensorSpan hr
        (fun E : SubBlocks π B.1 => BlockProcesi hr lam E.1.1 (L.1 E.1)
          ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1))))
        (fun E => blockProcesiBigrading hr lam E.1.1
          ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1))))
        qB tB := by
  have href := blockProcesiRefineComp_mem_piece H hr lam hle B _ (subAllocOf hle lam L B)
    (fun E => (subAllocFiberEquiv hle lam L B E).trans
      ((allocBlockEquiv lam π L E.1).symm.trans (cellsEquivFin (blockSum lam E.1.1)))) hy
  rw [partAlgInclBlock_apply]
  let rB := partAlgInclRelab hr lam hle L B
  refine Submodule.span_induction (p := fun z _ => rB z ∈ _) ?_
    (algHom_map_zero_mem rB)
    (fun _ _ _ _ ha hb => algHom_map_add_mem rB ha hb)
    (fun s a _ ha => algHom_map_smul_mem rB s a ha
      (fun x => (baseRing_piTensor_algebraMap_smul_eq r s x).symm)
      (fun y => (baseRing_piTensor_algebraMap_smul_eq r s y).symm)) href
  rintro _ ⟨qE, tE, hqE, htE, u, hu, rfl⟩
  dsimp only [rB]
  rw [partAlgInclRelab_tprod]
  exact tprod_mem_bigradedPiTensorSpan hr qE tE hqE htE _
    (fun E => procesiRelabel_mem_piece hr lam E.1.1 _ _ _ (hu E))

lemma partAlgBigrading_mem_piece_iff_span {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) (f : PartAlg hr lam π) :
    f ∈ (partAlgBigrading H hr lam π).piece q t ↔
      ∀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size),
        f L ∈ bigradedPiTensorSpan hr
          (fun B : π.parts => BlockProcesi hr lam B.1 (L.1 B)
            ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))
          (fun B => blockProcesiBigrading hr lam B.1
            ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) q t :=
  partAlgBigrading_mem_piece_iff H hr lam π q t f

set_option maxHeartbeats 400000 in
/-- **Bigrading preservation** of `partAlgIncl`. -/
lemma partAlgIncl_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    {q t : ℕ} {f : PartAlg hr lam τ}
    (hf : f ∈ (partAlgBigrading H hr lam τ).piece q t) :
    partAlgIncl H hr lam hle f ∈ (partAlgBigrading H hr lam π).piece q t := by
  rw [partAlgBigrading_mem_piece_iff_span] at hf ⊢
  intro L
  rw [partAlgIncl_apply]
  let Lτ := coarsenLabelAlloc hle lam L
  let φL := partAlgInclComp H hr lam hle L
  refine Submodule.span_induction
    (p := fun z _ => φL z ∈ bigradedPiTensorSpan hr
      (fun E : π.parts => BlockProcesi hr lam E.1 (L.1 E)
        ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1))))
      (fun E => blockProcesiBigrading hr lam E.1
        ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))) q t)
    ?_ (algHom_map_zero_mem φL)
    (fun _ _ _ _ ha hb => algHom_map_add_mem φL ha hb)
    (fun s a _ ha => algHom_map_smul_mem φL s a ha
      (fun x => (baseRing_piTensor_algebraMap_smul_eq r s x).symm)
      (fun y => (baseRing_piTensor_algebraMap_smul_eq r s y).symm)) (hf Lτ)
  rintro _ ⟨qB, tB, hqB, htB, w, hw, rfl⟩
  dsimp only [φL]
  rw [partAlgInclComp_tprod_block, partAlgInclFlatten_eq]
  exact bigradedPiTensorSpan_flatten hr (fun B : τ.parts => SubBlocks π B.1)
    (subBlocksSigmaEquiv hle)
    (fun E : π.parts => BlockProcesi hr lam E.1 (L.1 E)
      ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1))))
    (fun E => blockProcesiBigrading hr lam E.1
      ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1))))
    qB tB hqB htB
    (fun B => partAlgInclBlock H hr lam hle L B (w B))
    (fun B => partAlgInclBlock_mem_piece H hr lam hle L B (hw B))

/-! ## Section 5: Base-Change Bijectivity, Injectivity, and Stratum Collapse (Lemma 5) -/

section BaseChangeBij

/-- Direct local `CommRing`/`Algebra` instances on `S ⊗[BaseRing r] BlockProcesi hr lam B L e`,
avoiding tabled-resolution `Semiring` cycles inside nested `⨂[S] B, ⨂[S] E, S ⊗ BlockProcesi`. -/
private noncomputable local instance instCommRingBaseChangeBlockProcesi {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (L : Type) [Fintype L] [DecidableEq L]
    (e : L ≃ CellsOf (blockSum lam B)) (S : Type*) [CommRing S] [Algebra (BaseRing r) S] :
    CommRing (S ⊗[BaseRing r] BlockProcesi hr lam B L e) :=
  Algebra.TensorProduct.instCommRing (R := BaseRing r) (A := S) (B := BlockProcesi hr lam B L e)

private noncomputable local instance instAlgebraBaseChangeBlockProcesi {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (L : Type) [Fintype L] [DecidableEq L]
    (e : L ≃ CellsOf (blockSum lam B)) (S : Type*) [CommRing S] [Algebra (BaseRing r) S] :
    Algebra S (S ⊗[BaseRing r] BlockProcesi hr lam B L e) :=
  Algebra.TensorProduct.leftAlgebra (R := BaseRing r) (S := S) (A := S) (B := BlockProcesi hr lam B L e)

noncomputable def baseChangePiPiTensorLinearEquiv (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : I → J → Type*) [∀ i j, CommRing (M i j)] [∀ i j, Algebra R (M i j)] :
    @TensorProduct R _ S (∀ i : I, ⨂[R] j : J, M i j) _
      (Pi.semiring.toAddCommMonoid) _ (Algebra.toModule) ≃ₗ[S]
    (∀ i : I, ⨂[S] j : J, S ⊗[R] M i j) :=
  ((baseChangePiAlgEquiv R S (fun i => ⨂[R] j : J, M i j)).trans
    (AlgEquiv.piCongrRight fun i => baseChangePiTensorAlgEquiv R S (M i))).toLinearEquiv

lemma baseChangePiPiTensorLinearEquiv_tmul (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : I → J → Type*) [∀ i j, CommRing (M i j)] [∀ i j, Algebra R (M i j)]
    (s : S) (f : ∀ i : I, ⨂[R] j : J, M i j) (i : I) :
    baseChangePiPiTensorLinearEquiv R S M
        (@TensorProduct.tmul R _ S (∀ i : I, ⨂[R] j : J, M i j) _
          (Pi.semiring.toAddCommMonoid) _ (Algebra.toModule) s f) i =
      baseChangePiTensorAlgEquiv R S (M i) (s ⊗ₜ[R] f i) := by
  change ((baseChangePiAlgEquiv R S (fun i => ⨂[R] j : J, M i j)).trans
      (AlgEquiv.piCongrRight fun i => baseChangePiTensorAlgEquiv R S (M i))) (s ⊗ₜ[R] f) i = _
  rw [AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply, baseChangePiAlgEquiv_tmul]

noncomputable def algEquivPiToLinearEquiv {S I J : Type*} [CommRing S]
    {A : I → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra S (A i)]
    {B : J → Type*} [∀ j, Semiring (B j)] [∀ j, Algebra S (B j)]
    (e : (∀ i, A i) ≃ₐ[S] (∀ j, B j)) :
    (∀ i, A i) ≃ₗ[S] (∀ j, B j) :=
  e.toLinearEquiv

noncomputable def baseChangeAlgEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B) :
    (S ⊗[R] A) ≃ₐ[S] (S ⊗[R] B) :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.map (AlgHom.id S S) e.toAlgHom)
    (Algebra.TensorProduct.map (AlgHom.id S S) e.symm.toAlgHom)
    (AlgHom.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul s b => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy])
    (AlgHom.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul s a => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy])

lemma baseChangeAlgEquiv_tmul (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B)
    (s : S) (a : A) :
    baseChangeAlgEquiv R S e (s ⊗ₜ[R] a) = s ⊗ₜ[R] e a := by
  change Algebra.TensorProduct.map (AlgHom.id S S) e.toAlgHom (s ⊗ₜ[R] a) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom]

lemma algEquiv_tmul_eq_smul_one_tmul {R S B C : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra S C]
    (e : S ⊗[R] B ≃ₐ[S] C) (s : S) (b : B) :
    e (s ⊗ₜ[R] b) = s • e ((1 : S) ⊗ₜ[R] b) := by
  have hs : s ⊗ₜ[R] b = s • ((1 : S) ⊗ₜ[R] b) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, map_smul]

lemma baseChange_smul_tmul_id {R S B C : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra S C]
    (e : S ⊗[R] B ≃ₐ[S] C) (a : R) (x : B) :
    e ((1 : S) ⊗ₜ[R] (a • x)) = algebraMap R S a • e ((1 : S) ⊗ₜ[R] x) :=
  baseChange_smul_tmul_algEquiv (AlgHom.id R B) e a x

lemma baseChange_add_tmul_id {R S B C : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra S C]
    (e : S ⊗[R] B ≃ₐ[S] C) (x y : B) :
    e ((1 : S) ⊗ₜ[R] (x + y)) = e ((1 : S) ⊗ₜ[R] x) + e ((1 : S) ⊗ₜ[R] y) :=
  baseChange_add_tmul_algEquiv (AlgHom.id R B) e x y

lemma baseChangePiTensorAlgEquiv_one_tmul_tprod (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)]
    (x : ∀ i : I, M i) :
    baseChangePiTensorAlgEquiv R S M ((1 : S) ⊗ₜ[R] PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod S (fun i => (1 : S) ⊗ₜ[R] x i) := by
  rw [baseChangePiTensorAlgEquiv_tmul_tprod, one_smul]

lemma baseChange_piTensor_add_algEquiv {R S I J : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : I → Type*} [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)]
    {N : J → Type*} [∀ j, CommRing (N j)] [∀ j, Algebra S (N j)]
    {B : Type*} [Semiring B] [Algebra R B]
    (φ : (⨂[R] i : I, M i) →ₐ[R] B) (e : S ⊗[R] B ≃ₐ[S] (⨂[S] j : J, N j))
    (x y : ⨂[R] i : I, M i) :
    e ((1 : S) ⊗ₜ[R] φ (x + y)) = e ((1 : S) ⊗ₜ[R] φ x) + e ((1 : S) ⊗ₜ[R] φ y) :=
  baseChange_add_tmul_algEquiv φ e x y

lemma baseChange_piTensor_smul_algEquiv {R S I J : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : I → Type*} [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)]
    {N : J → Type*} [∀ j, CommRing (N j)] [∀ j, Algebra S (N j)]
    {B : Type*} [Semiring B] [Algebra R B]
    (φ : (⨂[R] i : I, M i) →ₐ[R] B) (e : S ⊗[R] B ≃ₐ[S] (⨂[S] j : J, N j))
    (a : R) (x : ⨂[R] i : I, M i) :
    e ((1 : S) ⊗ₜ[R] φ (a • x)) = algebraMap R S a • e ((1 : S) ⊗ₜ[R] φ x) :=
  baseChange_smul_tmul_algEquiv φ e a x

lemma baseChange_piTensor_comp_add {R S I J : Type*} {K : Type*} {C : K → Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : I → Type*} [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)]
    {N : J → Type*} [∀ j, CommRing (N j)] [∀ j, Algebra S (N j)]
    {B : Type*} [Semiring B] [Algebra S B]
    [∀ k, Semiring (C k)] [∀ k, Algebra S (C k)]
    (e₁ : S ⊗[R] (⨂[R] i : I, M i) ≃ₐ[S] B) (e₂ : B ≃ₐ[S] (∀ k : K, C k)) (c : K)
    (e₃ : C c ≃ₐ[S] (⨂[S] j : J, N j)) (x y : ⨂[R] i : I, M i) :
    e₃ (e₂ (e₁ ((1 : S) ⊗ₜ[R] (x + y))) c) =
      e₃ (e₂ (e₁ ((1 : S) ⊗ₜ[R] x)) c) + e₃ (e₂ (e₁ ((1 : S) ⊗ₜ[R] y)) c) := by
  rw [baseChange_add_tmul_id e₁ x y, map_add, Pi.add_apply, map_add]

lemma baseChange_piTensor_comp_smul {R S I J : Type*} {K : Type*} {C : K → Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : I → Type*} [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)]
    {N : J → Type*} [∀ j, CommRing (N j)] [∀ j, Algebra S (N j)]
    {B : Type*} [Semiring B] [Algebra S B]
    [∀ k, Semiring (C k)] [∀ k, Algebra S (C k)]
    (e₁ : S ⊗[R] (⨂[R] i : I, M i) ≃ₐ[S] B) (e₂ : B ≃ₐ[S] (∀ k : K, C k)) (c : K)
    (e₃ : C c ≃ₐ[S] (⨂[S] j : J, N j)) (a : R) (x : ⨂[R] i : I, M i) :
    e₃ (e₂ (e₁ ((1 : S) ⊗ₜ[R] (a • x))) c) =
      algebraMap R S a • e₃ (e₂ (e₁ ((1 : S) ⊗ₜ[R] x)) c) := by
  rw [baseChange_smul_tmul_id e₁ a x, map_smul, Pi.smul_apply, map_smul]

lemma blockProcesiPiTensor_ext_tprod_baseChange {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {I : Type} [Fintype I] [DecidableEq I]
    (B : I → Finset (Fin r)) (L : I → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (e : ∀ i, L i ≃ CellsOf (blockSum lam (B i)))
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    {M : Type*} [AddCommMonoid M] [Module S M]
    (f g : (⨂[BaseRing r] i : I, BlockProcesi hr lam (B i) (L i) (e i)) → M)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hf_smul : ∀ (a : BaseRing r) x, f (a • x) = algebraMap (BaseRing r) S a • f x)
    (hg_smul : ∀ (a : BaseRing r) x, g (a • x) = algebraMap (BaseRing r) S a • g x)
    (h : ∀ (x : ∀ i : I, L i → BlockTautAlg lam (B i)),
      f (PiTensorProduct.tprod (BaseRing r) (fun i =>
          procesiMk (blockTautAlgBasis hr lam (B i)) (e i) (PiTensorProduct.tprod (BaseRing r) (x i)))) =
      g (PiTensorProduct.tprod (BaseRing r) (fun i =>
          procesiMk (blockTautAlgBasis hr lam (B i)) (e i) (PiTensorProduct.tprod (BaseRing r) (x i)))))
    (u : ⨂[BaseRing r] i : I, BlockProcesi hr lam (B i) (L i) (e i)) :
    f u = g u := by
  have hind : ∀ (U : Finset I)
      (w : ∀ i : I, BlockProcesi hr lam (B i) (L i) (e i)),
      (∀ i ∉ U, ∃ x : L i → BlockTautAlg lam (B i),
        w i = procesiMk (blockTautAlgBasis hr lam (B i)) (e i) (PiTensorProduct.tprod (BaseRing r) x)) →
      f (PiTensorProduct.tprod (BaseRing r) w) = g (PiTensorProduct.tprod (BaseRing r) w) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro w hw
      choose x hx using fun i => hw i (Finset.notMem_empty i)
      rw [show w = fun i => procesiMk (blockTautAlgBasis hr lam (B i)) (e i)
        (PiTensorProduct.tprod (BaseRing r) (x i)) from funext hx]
      exact h x
    | insert i₀ s hi₀ ih =>
      intro w hw
      rw [← Function.update_eq_self i₀ w]
      obtain ⟨t, ht⟩ := procesiMk_surjective (blockTautAlgBasis hr lam (B i₀)) (e i₀) (w i₀)
      rw [← ht]; clear ht
      induction t using PiTensorProduct.induction_on with
      | smul_tprod a x =>
        rw [map_smul, MultilinearMap.map_update_smul, RingHom.id_apply, hf_smul, hg_smul]
        congr 1
        refine ih (Function.update w i₀
          (procesiMk (blockTautAlgBasis hr lam (B i₀)) (e i₀) (PiTensorProduct.tprod (BaseRing r) x)))
          fun i hi => ?_
        by_cases hii : i = i₀
        · subst hii; rw [Function.update_self]; exact ⟨x, rfl⟩
        · rw [Function.update_of_ne hii]
          exact hw i (fun hm => (Finset.mem_insert.mp hm).elim hii hi)
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, MultilinearMap.map_update_add, hf_add, hg_add, h₁, h₂]
  induction u using PiTensorProduct.induction_on with
  | smul_tprod a w =>
    rw [hf_smul, hg_smul]; congr 1
    exact hind Finset.univ w (fun i hi => absurd (Finset.mem_univ i) hi)
  | add u₁ u₂ h₁ h₂ => rw [hf_add, hg_add, h₁, h₂]

noncomputable def partAlgBaseChangeEcRef {r : ℕ}
    (lam : Fin r → IntPartition) {π τ : SetPart r}
    (Lτ : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : τ.parts)
    (cB : BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (E : SubBlocks π B.1) :
    {l : Lτ.1 B // cB.1 l = E} ≃ CellsOf (blockSum lam E.1.1) :=
  Fintype.equivOfCardEq (cB.2 E)

noncomputable def partAlgBaseChangeFiberRef {r : ℕ}
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (Lτ : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size))
    (c : ∀ B : τ.parts, BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (B : τ.parts) (E : SubBlocks π B.1) :
    {l : Lτ.1 B // (c B).1 l = E} ≃ (refineLabelAlloc hle lam Lτ c).1 E.1 :=
  have hPB : parentBlock hle E.1 = B := parentBlock_eq_of_subset hle E.2
  { toFun := fun ⟨⟨x, hxB⟩, hcx⟩ =>
      ⟨x, Finset.mem_map.mpr ⟨⟨x, hPB.symm ▸ hxB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by
          have hgen : ∀ (B' : τ.parts) (hBB' : B' = B) (hE : E.1.1 ⊆ B'.1) (hx' : x ∈ Lτ.1 B'),
              (c B').1 ⟨x, hx'⟩ = ⟨E.1, hE⟩ := by
            rintro _ rfl _ _; exact hcx
          exact hgen (parentBlock hle E.1) hPB (subset_parentBlock hle E.1) (hPB.symm ▸ hxB)⟩, rfl⟩⟩
    invFun := fun ⟨x, hxL⟩ =>
      have hxB : x ∈ Lτ.1 B := by
        rcases Finset.mem_map.mp hxL with ⟨⟨y, hyPB⟩, _, hyx⟩
        dsimp only [Function.Embedding.coeFn_mk] at hyx
        exact hyx ▸ (hPB ▸ hyPB)
      ⟨⟨x, hxB⟩, by
        rcases Finset.mem_map.mp hxL with ⟨⟨y, hyPB⟩, hf, hyx⟩
        dsimp only [Function.Embedding.coeFn_mk] at hyx
        have hEq := (Finset.mem_filter.mp hf).2
        have hgen : ∀ (B' : τ.parts) (hBB' : B' = B) (hE : E.1.1 ⊆ B'.1) (hy' : y ∈ Lτ.1 B'),
            (c B').1 ⟨y, hy'⟩ = ⟨E.1, hE⟩ → ∀ (hx' : x ∈ Lτ.1 B), y = x → (c B).1 ⟨x, hx'⟩ = E := by
          rintro _ rfl _ _ h _ rfl; exact h
        exact hgen (parentBlock hle E.1) hPB (subset_parentBlock hle E.1) hyPB hEq hxB hyx⟩
    left_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun ⟨_, _⟩ => Subtype.ext rfl }

noncomputable def partAlgFiberBaseChange {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :=
  baseChangePiTensorAlgEquiv (BaseRing r) S (I := π.parts)
    (fun B : π.parts => BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))

lemma partAlgFiberBaseChange_one_tmul_tprod {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (x : ∀ B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :
    partAlgFiberBaseChange hr lam π S L ((1 : S) ⊗ₜ[BaseRing r] PiTensorProduct.tprod (BaseRing r) x) =
      PiTensorProduct.tprod S (fun B => (1 : S) ⊗ₜ[BaseRing r] x B) :=
  baseChangePiTensorAlgEquiv_one_tmul_tprod (BaseRing r) S _ x

noncomputable def partAlgBaseChangeStepAD {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (S : Type*) [CommRing S] [Algebra (BaseRing r) S] :
    @TensorProduct (BaseRing r) _ S (PartAlg hr lam π) _
      (Pi.semiring.toAddCommMonoid) _ (Algebra.toModule) ≃ₗ[S]
      (∀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size), ⨂[S] B : π.parts,
        S ⊗[BaseRing r] BlockProcesi hr lam B.1 (L.1 B)
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :=
  baseChangePiPiTensorLinearEquiv (BaseRing r) S
    (fun (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : π.parts) =>
      BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))

lemma partAlgBaseChangeStepAD_tmul {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (s : S) (f : PartAlg hr lam π)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    partAlgBaseChangeStepAD hr lam π S
        (@TensorProduct.tmul (BaseRing r) _ S (PartAlg hr lam π) _
          (Pi.semiring.toAddCommMonoid) _ (Algebra.toModule) s f) L =
      partAlgFiberBaseChange hr lam π S L (s ⊗ₜ[BaseRing r] f L) :=
  baseChangePiPiTensorLinearEquiv_tmul (BaseRing r) S
    (fun (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : π.parts) =>
      BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) s f L

attribute [irreducible] partAlgFiberBaseChange
attribute [irreducible] partAlgBaseChangeStepAD

noncomputable def piTensorNestedCongrFlattenAlgEquiv {S I : Type*} [CommRing S]
    [Fintype I] [DecidableEq I]
    (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {K : Type*} [Fintype K] [DecidableEq K] (eSig : (Σ i : I, J i) ≃ K)
    (A : ∀ i : I, J i → Type*) [∀ i j, CommRing (A i j)] [∀ i j, Algebra S (A i j)]
    (B : K → Type*) [∀ k, CommRing (B k)] [∀ k, Algebra S (B k)]
    (e : ∀ (i : I) (j : J i), A i j ≃ₐ[S] B (eSig ⟨i, j⟩)) :
    (⨂[S] i : I, ⨂[S] j : J i, A i j) ≃ₐ[S] (⨂[S] k : K, B k) :=
  ((piTensorProductCongrAlgEquiv (S := S) fun i =>
      piTensorProductCongrAlgEquiv (S := S) fun j => e i j).trans
    (piTensorSigmaAlgEquiv (S := S) J (fun p => B (eSig p)))).trans
    (piTensorReindexAlgEquiv (S := S) B eSig)

lemma piTensorNestedCongrFlattenAlgEquiv_tprod {S I : Type*} [CommRing S]
    [Fintype I] [DecidableEq I]
    (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {K : Type*} [Fintype K] [DecidableEq K] (eSig : (Σ i : I, J i) ≃ K)
    (A : ∀ i : I, J i → Type*) [∀ i j, CommRing (A i j)] [∀ i j, Algebra S (A i j)]
    (B : K → Type*) [∀ k, CommRing (B k)] [∀ k, Algebra S (B k)]
    (e : ∀ (i : I) (j : J i), A i j ≃ₐ[S] B (eSig ⟨i, j⟩))
    (x : ∀ i : I, ∀ j : J i, A i j) (u : ∀ k : K, B k)
    (hu : ∀ (i : I) (j : J i), e i j (x i j) = u (eSig ⟨i, j⟩)) :
    piTensorNestedCongrFlattenAlgEquiv J eSig A B e
      (PiTensorProduct.tprod S fun i => PiTensorProduct.tprod S fun j => x i j) =
      PiTensorProduct.tprod S u := by
  dsimp only [piTensorNestedCongrFlattenAlgEquiv, AlgEquiv.trans_apply]
  rw [piTensorProductCongrAlgEquiv_tprod]
  have hinner : (fun i => piTensorProductCongrAlgEquiv (S := S) (fun j => e i j)
      (PiTensorProduct.tprod S fun j => x i j)) =
      fun i => PiTensorProduct.tprod S fun j => u (eSig ⟨i, j⟩) := funext fun i => by
    rw [piTensorProductCongrAlgEquiv_tprod]
    exact congrArg (PiTensorProduct.tprod S) (funext (hu i))
  rw [hinner, piTensorSigmaAlgEquiv_tprod (S := S) J (fun p => B (eSig p)) (fun p => u (eSig p)),
    piTensorReindexAlgEquiv_tprod]

lemma piTensorCongrPi_tprod {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
    {C : I → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {A : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    {M : ∀ i, C i → Type*} [∀ i c, CommRing (M i c)] [∀ i c, Algebra S (M i c)]
    (e : ∀ i, A i ≃ₐ[S] (∀ c : C i, M i c)) (x : ∀ i, A i) (c : ∀ i, C i) :
    ((piTensorProductCongrAlgEquiv (S := S) e).trans (piTensorPiAlgEquiv C M))
      (PiTensorProduct.tprod S x) c =
      PiTensorProduct.tprod S (fun i => e i (x i) (c i)) := by
  dsimp only [AlgEquiv.trans_apply]
  rw [piTensorProductCongrAlgEquiv_tprod, piTensorPiAlgEquiv_tprod]

noncomputable def piCurriedCongrAlgEquiv {S I : Type*} [CommRing S]
    {J : I → Type*} {K : Type*} (eRef : K ≃ (Σ i : I, J i))
    {M : ∀ i : I, J i → Type*} [∀ i j, Semiring (M i j)] [∀ i j, Algebra S (M i j)]
    {N : K → Type*} [∀ k, Semiring (N k)] [∀ k, Algebra S (N k)]
    (relab : ∀ i j, M i j ≃ₐ[S] N (eRef.symm ⟨i, j⟩)) :
    (∀ i j, M i j) ≃ₐ[S] (∀ k, N k) :=
  { toFun := fun F k => (eRef.symm_apply_apply k) ▸ relab (eRef k).1 (eRef k).2 (F (eRef k).1 (eRef k).2)
    invFun := fun G i j => (relab i j).symm (G (eRef.symm ⟨i, j⟩))
    left_inv := fun F => funext fun i => funext fun j => by
      dsimp only
      have hp : eRef (eRef.symm ⟨i, j⟩) = ⟨i, j⟩ := eRef.apply_symm_apply ⟨i, j⟩
      have htr : ∀ (p : Σ i', J i') (hEq : p = ⟨i, j⟩) (hK : eRef.symm p = eRef.symm ⟨i, j⟩),
          (relab i j).symm (hK ▸ relab p.1 p.2 (F p.1 p.2)) = F i j := by
        rintro _ rfl _; exact (relab i j).symm_apply_apply (F i j)
      exact htr (eRef (eRef.symm ⟨i, j⟩)) hp _
    right_inv := fun G => funext fun k => by
      dsimp only
      have htr : ∀ (k' : K) (hK : k' = k) (e : M (eRef k).1 (eRef k).2 ≃ₐ[S] N k'),
          hK ▸ e (e.symm (G k')) = G k := by
        rintro k' rfl e; exact e.apply_symm_apply (G k')
      exact htr (eRef.symm (eRef k)) (eRef.symm_apply_apply k) (relab (eRef k).1 (eRef k).2)
    map_mul' := fun F₁ F₂ => funext fun k => by
      have htr : ∀ (k' : K) (hK : k' = k) (a b : N k'), hK ▸ (a * b) = (hK ▸ a) * (hK ▸ b) := by
        rintro _ rfl _ _; rfl
      rw [Pi.mul_apply, Pi.mul_apply, map_mul]; exact htr _ (eRef.symm_apply_apply k) _ _
    map_add' := fun F₁ F₂ => funext fun k => by
      have htr : ∀ (k' : K) (hK : k' = k) (a b : N k'), hK ▸ (a + b) = (hK ▸ a) + (hK ▸ b) := by
        rintro _ rfl _ _; rfl
      rw [Pi.add_apply, Pi.add_apply, map_add]; exact htr _ (eRef.symm_apply_apply k) _ _
    commutes' := fun s => funext fun k => by
      have htr : ∀ (k' : K) (hK : k' = k), hK ▸ algebraMap S (N k') s = algebraMap S (N k) s := by
        rintro _ rfl; rfl
      change (eRef.symm_apply_apply k) ▸ relab _ _ (algebraMap S _ s) = algebraMap S _ s
      rw [AlgEquiv.commutes]; exact htr _ (eRef.symm_apply_apply k) }

noncomputable instance instSemiringNestedBaseChangePiTensor {R S I : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    (J : I → Type*) (M : ∀ i, J i → Type*)
    [∀ i j, CommRing (M i j)] [∀ i j, Algebra R (M i j)] :
    Semiring (⨂[S] i : I, ⨂[S] j : J i, S ⊗[R] M i j) :=
  PiTensorProduct.instSemiring

noncomputable instance instCommRingNestedBaseChangePiTensor {R S I : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    (J : I → Type*) (M : ∀ i, J i → Type*)
    [∀ i j, CommRing (M i j)] [∀ i j, Algebra R (M i j)] :
    CommRing (⨂[S] i : I, ⨂[S] j : J i, S ⊗[R] M i j) :=
  PiTensorProduct.instCommRing

noncomputable instance instAlgebraNestedBaseChangePiTensor {R S I : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    (J : I → Type*) (M : ∀ i, J i → Type*)
    [∀ i j, CommRing (M i j)] [∀ i j, Algebra R (M i j)] :
    Algebra S (⨂[S] i : I, ⨂[S] j : J i, S ⊗[R] M i j) :=
  PiTensorProduct.instAlgebra

noncomputable def partAlgBaseChangeRelabPair {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (Lτ : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size))
    (c : ∀ B : τ.parts, BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1))) :
    (⨂[S] B : τ.parts, ⨂[S] E : SubBlocks π B.1,
      S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : Lτ.1 B // (c B).1 l = E}
        (partAlgBaseChangeEcRef lam Lτ B (c B) E)) ≃ₐ[S]
    (⨂[S] E : π.parts,
      S ⊗[BaseRing r] BlockProcesi hr lam E.1 ((refineLabelAlloc hle lam Lτ c).1 E)
        ((allocBlockEquiv lam π (refineLabelAlloc hle lam Lτ c) E).symm.trans
          (cellsEquivFin (blockSum lam E.1)))) :=
  piTensorNestedCongrFlattenAlgEquiv (S := S) (fun B : τ.parts => SubBlocks π B.1)
    (subBlocksSigmaEquiv hle)
    (fun B E => S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : Lτ.1 B // (c B).1 l = E}
      (partAlgBaseChangeEcRef lam Lτ B (c B) E))
    (fun E => S ⊗[BaseRing r] BlockProcesi hr lam E.1 ((refineLabelAlloc hle lam Lτ c).1 E)
      ((allocBlockEquiv lam π (refineLabelAlloc hle lam Lτ c) E).symm.trans
        (cellsEquivFin (blockSum lam E.1))))
    fun B E => baseChangeAlgEquiv (BaseRing r) S
      (procesiRelabel (blockTautAlgBasis hr lam E.1.1) (partAlgBaseChangeEcRef lam Lτ B (c B) E)
        ((allocBlockEquiv lam π (refineLabelAlloc hle lam Lτ c) E.1).symm.trans
          (cellsEquivFin (blockSum lam E.1.1)))
        (partAlgBaseChangeFiberRef lam hle Lτ c B E))

lemma partAlgBaseChangeRelabPair_tprod {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (x : ∀ B : τ.parts, (coarsenLabelAlloc hle lam L).1 B → BlockTautAlg lam B.1) :
    partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)
        (PiTensorProduct.tprod S (fun B : τ.parts =>
          PiTensorProduct.tprod S (fun E : SubBlocks π B.1 =>
            (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam E.1.1)
              (partAlgBaseChangeEcRef lam (coarsenLabelAlloc hle lam L) B (subAllocOf hle lam L B) E)
              (PiTensorProduct.tprod (BaseRing r) (fun l : {l : (coarsenLabelAlloc hle lam L).1 B // (subAllocOf hle lam L B).1 l = E} =>
                blockTautProj lam E.2 (x B l.1)))))) =
      PiTensorProduct.tprod S (fun E : π.parts =>
        (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam E.1)
          ((allocBlockEquiv lam π (refineLabelAlloc hle lam (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)) E).symm.trans
            (cellsEquivFin (blockSum lam E.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l : (refineLabelAlloc hle lam (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)).1 E =>
            blockTautProj lam (subset_parentBlock hle E)
              (x (parentBlock hle E)
                ⟨l.1, Finset.mem_biUnion.mpr ⟨⟨E, subset_parentBlock hle E⟩,
                  Finset.mem_univ _, (congrArg (fun L₀ => l.1 ∈ L₀.1 E) ((labelAllocRefineEquiv hle lam (∑ i : Fin r, (lam i).size)).left_inv L)).mp l.2⟩⟩)))) := by
  refine piTensorNestedCongrFlattenAlgEquiv_tprod (S := S) (fun B : τ.parts => SubBlocks π B.1)
    (subBlocksSigmaEquiv hle) _ _ _ _ _ fun B E => ?_
  dsimp only [subBlocksSigmaEquiv, Equiv.coe_fn_mk]
  refine (baseChangeAlgEquiv_tmul (BaseRing r) S
    (procesiRelabel (blockTautAlgBasis hr lam E.1.1)
      (partAlgBaseChangeEcRef lam (coarsenLabelAlloc hle lam L) B (subAllocOf hle lam L B) E)
      ((allocBlockEquiv lam π (refineLabelAlloc hle lam (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)) E.1).symm.trans
        (cellsEquivFin (blockSum lam E.1.1)))
      (partAlgBaseChangeFiberRef lam hle (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L) B E)) (1 : S) _).trans ?_
  refine congrArg ((1 : S) ⊗ₜ[BaseRing r] ·)
    ((procesiRelabel_mk_tprod (blockTautAlgBasis hr lam E.1.1)
      (partAlgBaseChangeEcRef lam (coarsenLabelAlloc hle lam L) B (subAllocOf hle lam L B) E)
      ((allocBlockEquiv lam π (refineLabelAlloc hle lam (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)) E.1).symm.trans
        (cellsEquivFin (blockSum lam E.1.1)))
      (partAlgBaseChangeFiberRef lam hle (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L) B E) _).trans ?_)
  congr 2; funext l
  have hPB : parentBlock hle E.1 = B := parentBlock_eq_of_subset hle E.2
  have htr : ∀ (B₁ B₂ : τ.parts) (hBB : B₁ = B₂) (h1 : E.1.1 ⊆ B₁.1) (h2 : E.1.1 ⊆ B₂.1)
      (hl1 : l.1 ∈ (coarsenLabelAlloc hle lam L).1 B₁) (hl2 : l.1 ∈ (coarsenLabelAlloc hle lam L).1 B₂),
      blockTautProj lam h1 (x B₁ ⟨l.1, hl1⟩) = blockTautProj lam h2 (x B₂ ⟨l.1, hl2⟩) := by
    rintro B₁ _ rfl _ _ _ _; rfl
  exact htr B (parentBlock hle E.1) hPB.symm E.2 (subset_parentBlock hle E.1) _ _

attribute [irreducible] partAlgBaseChangeRelabPair

noncomputable def partAlgBaseChangeStepBLoc {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (B : τ.parts) (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (Lτ : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    (⨂[S] B : τ.parts,
      S ⊗[BaseRing r] BlockProcesi hr lam B.1 (Lτ.1 B)
        ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1)))) ≃ₐ[S]
    (∀ c : (∀ B : τ.parts, BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1))),
      ⨂[S] B : τ.parts, ⨂[S] E : SubBlocks π B.1,
        S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : Lτ.1 B // (c B).1 l = E}
          (partAlgBaseChangeEcRef lam Lτ B (c B) E)) :=
  (piTensorProductCongrAlgEquiv (S := S)
    (A := fun B : τ.parts =>
      S ⊗[BaseRing r] BlockProcesi hr lam B.1 (Lτ.1 B)
        ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (B := fun B : τ.parts =>
      ∀ cB : BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)),
        ⨂[S] E : SubBlocks π B.1,
          S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : Lτ.1 B // cB.1 l = E}
            (partAlgBaseChangeEcRef lam Lτ B cB E))
    fun B : τ.parts =>
      blockProcesiBaseChangeSplitting H hr lam hle B
        ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (partAlgBaseChangeEcRef lam Lτ B) S (hunit B)).trans
    (piTensorPiAlgEquiv
      (fun B : τ.parts => BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
      (fun B cB => ⨂[S] E : SubBlocks π B.1,
        S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : Lτ.1 B // cB.1 l = E}
          (partAlgBaseChangeEcRef lam Lτ B cB E)))

lemma partAlgBaseChangeStepBLoc_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (B : τ.parts) (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (Lτ : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size))
    (x : ∀ B : τ.parts, Lτ.1 B → BlockTautAlg lam B.1)
    (c : ∀ B : τ.parts, BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1))) :
    partAlgBaseChangeStepBLoc H hr lam hle S hunit Lτ
        (PiTensorProduct.tprod S (fun B : τ.parts =>
          (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam B.1)
            ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1)))
            (PiTensorProduct.tprod (BaseRing r) (x B)))) c =
      PiTensorProduct.tprod S (fun B : τ.parts =>
        PiTensorProduct.tprod S (fun E : SubBlocks π B.1 =>
          (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam E.1.1)
            (partAlgBaseChangeEcRef lam Lτ B (c B) E)
            (PiTensorProduct.tprod (BaseRing r) (fun l : {l : Lτ.1 B // (c B).1 l = E} =>
              blockTautProj lam E.2 (x B l.1))))) := by
  refine (piTensorCongrPi_tprod
    (fun B : τ.parts =>
      blockProcesiBaseChangeSplitting H hr lam hle B
        ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (partAlgBaseChangeEcRef lam Lτ B) S (hunit B))
    (fun B : τ.parts =>
      (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam B.1)
        ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (PiTensorProduct.tprod (BaseRing r) (x B))) c).trans ?_
  exact congrArg (PiTensorProduct.tprod S) (funext fun B =>
    blockProcesiBaseChangeSplitting_tmul_tprod H hr lam hle B _ _ S (hunit B) (x B) (c B))

attribute [irreducible] partAlgBaseChangeStepBLoc

noncomputable def partAlgBaseChangeStepB {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (B : τ.parts) (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂))) :
    (∀ Lτ : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size), ⨂[S] B : τ.parts,
      S ⊗[BaseRing r] BlockProcesi hr lam B.1 (Lτ.1 B)
        ((allocBlockEquiv lam τ Lτ B).symm.trans (cellsEquivFin (blockSum lam B.1)))) ≃ₐ[S]
    (∀ Lτ : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size),
      ∀ c : (∀ B : τ.parts, BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1))),
        ⨂[S] B : τ.parts, ⨂[S] E : SubBlocks π B.1,
          S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : Lτ.1 B // (c B).1 l = E}
            (partAlgBaseChangeEcRef lam Lτ B (c B) E)) :=
  AlgEquiv.piCongrRight (partAlgBaseChangeStepBLoc H hr lam hle S hunit)

lemma partAlgBaseChangeStepB_apply {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (B : τ.parts) (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (F) (Lτ : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    partAlgBaseChangeStepB H hr lam hle S hunit F Lτ =
      partAlgBaseChangeStepBLoc H hr lam hle S hunit Lτ (F Lτ) :=
  rfl

attribute [irreducible] partAlgBaseChangeStepB

noncomputable def partAlgBaseChangeStepC {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S] :
    (∀ Lτ : LabelAlloc τ (blockSize lam) (∑ i : Fin r, (lam i).size),
      ∀ c : (∀ B : τ.parts, BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1))),
        ⨂[S] B : τ.parts, ⨂[S] E : SubBlocks π B.1,
          S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : Lτ.1 B // (c B).1 l = E}
            (partAlgBaseChangeEcRef lam Lτ B (c B) E)) ≃ₐ[S]
    (∀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size),
      ⨂[S] E : π.parts,
        S ⊗[BaseRing r] BlockProcesi hr lam E.1 (L.1 E)
          ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))) :=
  piCurriedCongrAlgEquiv (S := S) (labelAllocRefineEquiv hle lam (∑ i : Fin r, (lam i).size))
    (partAlgBaseChangeRelabPair hr lam hle S)

noncomputable def partAlgBaseChangeCastL {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    (⨂[S] E : π.parts, S ⊗[BaseRing r] BlockProcesi hr lam E.1
        ((refineLabelAlloc hle lam (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)).1 E)
        ((allocBlockEquiv lam π (refineLabelAlloc hle lam (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)) E).symm.trans
          (cellsEquivFin (blockSum lam E.1)))) →
    (⨂[S] E : π.parts, S ⊗[BaseRing r] BlockProcesi hr lam E.1 (L.1 E)
        ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))) :=
  fun a => ((labelAllocRefineEquiv hle lam (∑ i : Fin r, (lam i).size)).left_inv L) ▸ a

lemma partAlgBaseChangeCastL_add {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (a b) :
    partAlgBaseChangeCastL hr lam hle S L (a + b) =
      partAlgBaseChangeCastL hr lam hle S L a + partAlgBaseChangeCastL hr lam hle S L b := by
  have htr : ∀ (L₁ : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (hL : L₁ = L)
      (u v : ⨂[S] E : π.parts, S ⊗[BaseRing r] BlockProcesi hr lam E.1 (L₁.1 E)
        ((allocBlockEquiv lam π L₁ E).symm.trans (cellsEquivFin (blockSum lam E.1)))),
      hL ▸ (u + v) = (hL ▸ u) + (hL ▸ v) := by rintro _ rfl _ _; rfl
  exact htr _ ((labelAllocRefineEquiv hle lam (∑ i : Fin r, (lam i).size)).left_inv L) a b

lemma partAlgBaseChangeCastL_smul {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (sc : S) (a) :
    partAlgBaseChangeCastL hr lam hle S L (sc • a) =
      sc • partAlgBaseChangeCastL hr lam hle S L a := by
  have htr : ∀ (L₁ : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (hL : L₁ = L)
      (u : ⨂[S] E : π.parts, S ⊗[BaseRing r] BlockProcesi hr lam E.1 (L₁.1 E)
        ((allocBlockEquiv lam π L₁ E).symm.trans (cellsEquivFin (blockSum lam E.1)))),
      hL ▸ (sc • u) = sc • (hL ▸ u) := by rintro _ rfl _; rfl
  exact htr _ ((labelAllocRefineEquiv hle lam (∑ i : Fin r, (lam i).size)).left_inv L) a

lemma partAlgBaseChangeCastL_tprod {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (x : ∀ B : τ.parts, (coarsenLabelAlloc hle lam L).1 B → BlockTautAlg lam B.1) :
    PiTensorProduct.tprod S (fun E : π.parts =>
      (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam E.1)
        ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))
        (PiTensorProduct.tprod (BaseRing r) fun l : L.1 E =>
          blockTautProj lam (subset_parentBlock hle E)
            (x (parentBlock hle E)
              ⟨l.1, Finset.mem_biUnion.mpr ⟨⟨E, subset_parentBlock hle E⟩,
                Finset.mem_univ _, l.2⟩⟩))) =
    partAlgBaseChangeCastL hr lam hle S L
      (PiTensorProduct.tprod S (fun E : π.parts =>
        (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam E.1)
          ((allocBlockEquiv lam π (refineLabelAlloc hle lam (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)) E).symm.trans
            (cellsEquivFin (blockSum lam E.1)))
          (PiTensorProduct.tprod (BaseRing r) fun l : (refineLabelAlloc hle lam (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)).1 E =>
            blockTautProj lam (subset_parentBlock hle E)
              (x (parentBlock hle E)
                ⟨l.1, Finset.mem_biUnion.mpr ⟨⟨E, subset_parentBlock hle E⟩,
                  Finset.mem_univ _, (congrArg (fun L₀ => l.1 ∈ L₀.1 E) ((labelAllocRefineEquiv hle lam (∑ i : Fin r, (lam i).size)).left_inv L)).mp l.2⟩⟩)))) := by
  have hcast : ∀ (L₁ : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (hL : L₁ = L),
      PiTensorProduct.tprod S (fun E : π.parts =>
        (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam E.1)
          ((allocBlockEquiv lam π L E).symm.trans (cellsEquivFin (blockSum lam E.1)))
          (PiTensorProduct.tprod (BaseRing r) fun l : L.1 E =>
            blockTautProj lam (subset_parentBlock hle E)
              (x (parentBlock hle E)
                ⟨l.1, Finset.mem_biUnion.mpr ⟨⟨E, subset_parentBlock hle E⟩,
                  Finset.mem_univ _, l.2⟩⟩))) =
      hL ▸ PiTensorProduct.tprod S (fun E : π.parts =>
        (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam E.1)
          ((allocBlockEquiv lam π L₁ E).symm.trans (cellsEquivFin (blockSum lam E.1)))
          (PiTensorProduct.tprod (BaseRing r) fun l : L₁.1 E =>
            blockTautProj lam (subset_parentBlock hle E)
              (x (parentBlock hle E)
                ⟨l.1, Finset.mem_biUnion.mpr ⟨⟨E, subset_parentBlock hle E⟩,
                  Finset.mem_univ _, hL ▸ l.2⟩⟩))) := by
    rintro _ rfl; rfl
  exact hcast _ ((labelAllocRefineEquiv hle lam (∑ i : Fin r, (lam i).size)).left_inv L)

lemma partAlgBaseChangeStepC_apply {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (F) (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    partAlgBaseChangeStepC hr lam hle S F L =
      partAlgBaseChangeCastL hr lam hle S L
        (partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)
          (F (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L))) :=
  rfl

attribute [irreducible] partAlgBaseChangeCastL
attribute [irreducible] partAlgBaseChangeStepC

lemma baseChange_bijective_of_linearEquivs {R S A B C : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module S C]
    (f : A →ₗ[R] B) (eA : S ⊗[R] A ≃ₗ[S] C) (eB : S ⊗[R] B ≃ₗ[S] C)
    (ht : ∀ a : A, eB ((1 : S) ⊗ₜ[R] f a) = eA ((1 : S) ⊗ₜ[R] a)) :
    Function.Bijective (f.baseChange S) := by
  let Φ : S ⊗[R] A ≃ₗ[S] S ⊗[R] B := eA.trans eB.symm
  suffices heq : ⇑(f.baseChange S) = ⇑Φ by rw [heq]; exact Φ.bijective
  funext z
  apply eB.injective
  rw [show eB (Φ z) = eA z from eB.apply_symm_apply _]
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    rw [LinearMap.baseChange_tmul]
    have hsB : s ⊗ₜ[R] f a = s • ((1 : S) ⊗ₜ[R] f a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hsA : s ⊗ₜ[R] a = s • ((1 : S) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsB, hsA, map_smul, map_smul, ht a]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

lemma partAlgIncl_baseChange_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (B : τ.parts) (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (x : ∀ B : τ.parts, (coarsenLabelAlloc hle lam L).1 B → BlockTautAlg lam B.1) :
    partAlgFiberBaseChange hr lam π S L
        ((1 : S) ⊗ₜ[BaseRing r] partAlgInclComp H hr lam hle L
          (PiTensorProduct.tprod (BaseRing r) fun B : τ.parts =>
            procesiMk (blockTautAlgBasis hr lam B.1)
              ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
              (PiTensorProduct.tprod (BaseRing r) (x B)))) =
      partAlgBaseChangeCastL hr lam hle S L
        (partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)
          (partAlgBaseChangeStepBLoc H hr lam hle S hunit (coarsenLabelAlloc hle lam L)
            (partAlgFiberBaseChange hr lam τ S (coarsenLabelAlloc hle lam L)
              ((1 : S) ⊗ₜ[BaseRing r] PiTensorProduct.tprod (BaseRing r) fun B : τ.parts =>
                procesiMk (blockTautAlgBasis hr lam B.1)
                  ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
                  (PiTensorProduct.tprod (BaseRing r) (x B))))
            (subAllocOf hle lam L))) :=
  ((congrArg (fun v => partAlgFiberBaseChange hr lam π S L ((1 : S) ⊗ₜ[BaseRing r] v))
      (partAlgInclComp_apply_tprod H hr lam hle L x)).trans
    (partAlgFiberBaseChange_one_tmul_tprod hr lam π S L _)).trans
    ((partAlgBaseChangeCastL_tprod hr lam hle S L x).trans
      (congrArg (partAlgBaseChangeCastL hr lam hle S L)
        ((congrArg (fun v => partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)
            (partAlgBaseChangeStepBLoc H hr lam hle S hunit (coarsenLabelAlloc hle lam L) v (subAllocOf hle lam L)))
          (partAlgFiberBaseChange_one_tmul_tprod hr lam τ S (coarsenLabelAlloc hle lam L) _)).trans
          ((congrArg (partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L))
            (partAlgBaseChangeStepBLoc_tprod H hr lam hle S hunit (coarsenLabelAlloc hle lam L) x (subAllocOf hle lam L))).trans
            (partAlgBaseChangeRelabPair_tprod hr lam hle S L x))).symm))

lemma partAlgIncl_baseChange_core {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (B : τ.parts) (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (u : ⨂[BaseRing r] B : τ.parts, BlockProcesi hr lam B.1 ((coarsenLabelAlloc hle lam L).1 B)
      ((allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :
    partAlgFiberBaseChange hr lam π S L ((1 : S) ⊗ₜ[BaseRing r] partAlgInclComp H hr lam hle L u) =
      partAlgBaseChangeCastL hr lam hle S L
        (partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)
          (partAlgBaseChangeStepBLoc H hr lam hle S hunit (coarsenLabelAlloc hle lam L)
            (partAlgFiberBaseChange hr lam τ S (coarsenLabelAlloc hle lam L) ((1 : S) ⊗ₜ[BaseRing r] u))
            (subAllocOf hle lam L))) :=
  blockProcesiPiTensor_ext_tprod_baseChange hr lam
    (fun B : τ.parts => B.1) (fun B => (coarsenLabelAlloc hle lam L).1 B)
    (fun B => (allocBlockEquiv lam τ (coarsenLabelAlloc hle lam L) B).symm.trans (cellsEquivFin (blockSum lam B.1))) S
    (fun v => partAlgFiberBaseChange hr lam π S L ((1 : S) ⊗ₜ[BaseRing r] partAlgInclComp H hr lam hle L v))
    (fun v => partAlgBaseChangeCastL hr lam hle S L
      (partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)
        (partAlgBaseChangeStepBLoc H hr lam hle S hunit (coarsenLabelAlloc hle lam L)
          (partAlgFiberBaseChange hr lam τ S (coarsenLabelAlloc hle lam L) ((1 : S) ⊗ₜ[BaseRing r] v))
          (subAllocOf hle lam L))))
    (fun x y => baseChange_piTensor_add_algEquiv (partAlgInclComp H hr lam hle L) (partAlgFiberBaseChange hr lam π S L) x y)
    (fun x y => (congrArg (partAlgBaseChangeCastL hr lam hle S L)
      (baseChange_piTensor_comp_add (partAlgFiberBaseChange hr lam τ S (coarsenLabelAlloc hle lam L))
        (partAlgBaseChangeStepBLoc H hr lam hle S hunit (coarsenLabelAlloc hle lam L)) (subAllocOf hle lam L)
        (partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)) x y)).trans
      (partAlgBaseChangeCastL_add hr lam hle S L _ _))
    (fun a x => baseChange_piTensor_smul_algEquiv (partAlgInclComp H hr lam hle L) (partAlgFiberBaseChange hr lam π S L) a x)
    (fun a x => (congrArg (partAlgBaseChangeCastL hr lam hle S L)
      (baseChange_piTensor_comp_smul (partAlgFiberBaseChange hr lam τ S (coarsenLabelAlloc hle lam L))
        (partAlgBaseChangeStepBLoc H hr lam hle S hunit (coarsenLabelAlloc hle lam L)) (subAllocOf hle lam L)
        (partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)) a x)).trans
      (partAlgBaseChangeCastL_smul hr lam hle S L _ _))
    (fun x => partAlgIncl_baseChange_tprod H hr lam hle S hunit L x) u

lemma partAlgIncl_baseChange_at_L {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (B : τ.parts) (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (f : PartAlg hr lam τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    partAlgBaseChangeStepAD hr lam π S
        (@TensorProduct.tmul (BaseRing r) _ S (PartAlg hr lam π) _
          (Pi.semiring.toAddCommMonoid) _ (Algebra.toModule) (1 : S) (partAlgIncl H hr lam hle f)) L =
      partAlgBaseChangeStepC hr lam hle S
        (partAlgBaseChangeStepB H hr lam hle S hunit
          (partAlgBaseChangeStepAD hr lam τ S
            (@TensorProduct.tmul (BaseRing r) _ S (PartAlg hr lam τ) _
              (Pi.semiring.toAddCommMonoid) _ (Algebra.toModule) (1 : S) f))) L :=
  ((partAlgBaseChangeStepAD_tmul hr lam π S (1 : S) (partAlgIncl H hr lam hle f) L).trans
    (congrArg (fun v => partAlgFiberBaseChange hr lam π S L ((1 : S) ⊗ₜ[BaseRing r] v))
      (partAlgIncl_apply H hr lam hle f L))).trans
    ((partAlgIncl_baseChange_core H hr lam hle S hunit L (f (coarsenLabelAlloc hle lam L))).trans
      ((partAlgBaseChangeStepC_apply hr lam hle S _ L).trans
        (congrArg (fun v => partAlgBaseChangeCastL hr lam hle S L
            (partAlgBaseChangeRelabPair hr lam hle S (coarsenLabelAlloc hle lam L) (subAllocOf hle lam L)
              (v (subAllocOf hle lam L))))
          ((partAlgBaseChangeStepB_apply H hr lam hle S hunit _ (coarsenLabelAlloc hle lam L)).trans
            (congrArg (partAlgBaseChangeStepBLoc H hr lam hle S hunit (coarsenLabelAlloc hle lam L))
              (partAlgBaseChangeStepAD_tmul hr lam τ S (1 : S) f (coarsenLabelAlloc hle lam L)))))).symm)

set_option maxHeartbeats 400000 in
/-- **Master Base-Change Bijectivity of `partAlgIncl`**:
For ANY `BaseRing r`-algebra `S` in which every inter-subblock coordinate difference
`z_{i₁} - z_{i₂}` (`i₁ ∈ E₁`, `i₂ ∈ E₂`, `E₁ ≠ E₂ : SubBlocks π B.1`, `B : τ.parts`) is a unit
in `S`, the base-changed map `(partAlgIncl H hr lam hle).toLinearMap.baseChange S` is **bijective**! -/
theorem partAlgIncl_baseChange_bijective {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (B : τ.parts) (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂))) :
    Function.Bijective ((partAlgIncl H hr lam hle).toLinearMap.baseChange S) := by
  let stepA := partAlgBaseChangeStepAD hr lam τ S
  let stepB := algEquivPiToLinearEquiv (partAlgBaseChangeStepB H hr lam hle S hunit)
  let stepC := algEquivPiToLinearEquiv (partAlgBaseChangeStepC hr lam hle S)
  let stepD := partAlgBaseChangeStepAD hr lam π S
  refine baseChange_bijective_of_linearEquivs (partAlgIncl H hr lam hle).toLinearMap
    ((stepA.trans stepB).trans stepC) stepD fun f => funext fun L =>
      partAlgIncl_baseChange_at_L H hr lam hle S hunit f L

end BaseChangeBij

/-- **Injectivity** of `partAlgIncl` (`paper.tex`, Lemma 5, part 1):
follows from `partAlgIncl_baseChange_bijective` at `S = FractionRing (BaseRing r)` + Lemma 4 freeness! -/
theorem partAlgIncl_injective {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ) :
    Function.Injective (partAlgIncl H hr lam hle) := by
  have _ : IsDomain (BaseRing r) := baseRing_isDomain hr
  have _ : Module.Free (BaseRing r) (PartAlg hr lam τ) :=
    (lemma_4_global_freeness H hr lam τ).1
  let K := FractionRing (BaseRing r)
  have hunitK : ∀ (B : τ.parts) (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) K (zVar i₁ - zVar i₂)) := by
    intro B E₁ E₂ hne i₁ hi₁ i₂ hi₂
    have hi_ne : i₁ ≠ i₂ := fun h =>
      Finset.disjoint_left.mp (pairwiseDisjoint_subBlocks π B.1 (Finset.mem_univ E₁) (Finset.mem_univ E₂) hne)
        hi₁ (h ▸ hi₂)
    exact IsUnit.mk0 _ (fun h0 => zVar_sub_ne_zero hi_ne
      (IsFractionRing.injective (BaseRing r) K (h0.trans (map_zero _).symm)))
  have hbij := partAlgIncl_baseChange_bijective H hr lam hle K hunitK
  intro f₁ f₂ hfeq
  apply tmul_one_injective_of_free (R := BaseRing r)
  apply hbij.1
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact congrArg ((1 : K) ⊗ₜ[BaseRing r] ·) hfeq

/-- **Stratum Collapse** (`paper.tex`, Lemma 5, part 2):
for every prime ideal `p ⊂ BaseRing r` with `σ = primePartition p` and every `τ : SetPart r`,
the localized inclusion `LocalizedModule.map p.primeCompl (partAlgIncl (inf_le_left : τ ⊓ σ ≤ τ))`
is **bijective**! -/
theorem partAlgIncl_stratum_collapse {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (p : Ideal (BaseRing r)) [hp : p.IsPrime] (τ : SetPart r) :
    Function.Bijective
      (LocalizedModule.map p.primeCompl
        (partAlgIncl H hr lam (inf_le_left : τ ⊓ primePartition p ≤ τ)).toLinearMap) := by
  let S := Localization.AtPrime p
  refine bijective_localizedModule_map_of_baseChange p.primeCompl
    (partAlgIncl H hr lam (inf_le_left : τ ⊓ primePartition p ≤ τ)).toLinearMap ?_
  apply partAlgIncl_baseChange_bijective H hr lam (inf_le_left : τ ⊓ primePartition p ≤ τ) S
  intro B E₁ E₂ hne i₁ hi₁ i₂ hi₂
  have hnotp : zVar i₁ - zVar i₂ ∉ p := by
    intro hmem
    rw [← same_block_primePartition_iff p] at hmem
    obtain ⟨C, hC, hi1C, hi2C⟩ := hmem
    have hBC_ne : (B.1 ∩ C).Nonempty := ⟨i₁, Finset.mem_inter.mpr ⟨E₁.2 hi₁, hi1C⟩⟩
    have hBC_mem : B.1 ∩ C ∈ (τ ⊓ primePartition p).parts := by
      rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
      exact ⟨Finset.ne_empty_iff_nonempty.mpr hBC_ne, ⟨(B.1, C), Finset.mem_product.mpr ⟨B.2, hC⟩, rfl⟩⟩
    have hE1 : E₁.1.1 = B.1 ∩ C :=
      (τ ⊓ primePartition p).eq_of_mem_parts E₁.1.2 hBC_mem hi₁ (Finset.mem_inter.mpr ⟨E₁.2 hi₁, hi1C⟩)
    have hE2 : E₂.1.1 = B.1 ∩ C :=
      (τ ⊓ primePartition p).eq_of_mem_parts E₂.1.2 hBC_mem hi₂ (Finset.mem_inter.mpr ⟨E₂.2 hi₂, hi2C⟩)
    exact hne (Subtype.ext (Subtype.ext (hE1.trans hE2.symm)))
  exact IsLocalization.map_units S (⟨zVar i₁ - zVar i₂, hnotp⟩ : p.primeCompl)

/-- **Lemma 5 (`lem:inclusions`, Canonical inclusions, bigraded `S_n`-equivariant functoriality,
and stratum collapse)** bundled verbatim against `paper.tex`! -/
theorem lemma_5_inclusions_and_collapse {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) :
    (∀ {π τ : SetPart r} (hle : π ≤ τ), Function.Injective (partAlgIncl H hr lam hle)) ∧
    (∀ {π τ : SetPart r} (hle : π ≤ τ) {q t : ℕ} {f : PartAlg hr lam τ},
      f ∈ (partAlgBigrading H hr lam τ).piece q t →
      partAlgIncl H hr lam hle f ∈ (partAlgBigrading H hr lam π).piece q t) ∧
    (∀ {π τ : SetPart r} (hle : π ≤ τ) (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
      (f : PartAlg hr lam τ),
      partAlgIncl H hr lam hle (partAlgPerm hr lam τ g f) =
        partAlgPerm hr lam π g (partAlgIncl H hr lam hle f)) ∧
    (∀ (π : SetPart r) (f : PartAlg hr lam π), partAlgIncl H hr lam (le_refl π) f = f) ∧
    (∀ {π σ τ : SetPart r} (h₁₂ : π ≤ σ) (h₂₃ : σ ≤ τ) (f : PartAlg hr lam τ),
      partAlgIncl H hr lam h₁₂ (partAlgIncl H hr lam h₂₃ f) =
        partAlgIncl H hr lam (h₁₂.trans h₂₃) f) ∧
    (∀ (p : Ideal (BaseRing r)) [p.IsPrime] (τ : SetPart r),
      Function.Bijective
        (LocalizedModule.map p.primeCompl
          (partAlgIncl H hr lam (inf_le_left : τ ⊓ primePartition p ≤ τ)).toLinearMap)) ∧
    (∀ (p : Ideal (BaseRing r)) [p.IsPrime], primePartition p = ⊤ ↔ p = baseMaxIdeal r) :=
  ⟨fun {_ _} hle => partAlgIncl_injective H hr lam hle,
   fun {_ _} hle {_ _ _} hf => partAlgIncl_mem_piece H hr lam hle hf,
   fun {_ _} hle g f => partAlgIncl_perm H hr lam hle g f,
   fun π f => partAlgIncl_id H hr lam π f,
   fun {_ _ _} h₁₂ h₂₃ f => partAlgIncl_comp H hr lam h₁₂ h₂₃ f,
   fun p _ τ => partAlgIncl_stratum_collapse H hr lam p τ,
   fun p _ => primePartition_eq_top_iff hr p⟩

end Dolega

