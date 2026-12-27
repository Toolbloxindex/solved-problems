module

public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Procesi Algebras via Alternation Radical, Base Change, and Disjoint-Union Splitting (Lemma 3)

This module formalizes Section 2 of `paper.tex` over an arbitrary commutative ring `S`:

1. `TensorPow S B L := ⨂[S] (_ : L), B` with its `CommRing` and `Algebra S` structure and
   coordinate inclusions `coordIncl S B l : B →ₐ[S] TensorPow S B L`.
2. Given an `S`-basis `b : Module.Basis ι S B` and a bijection `e : L ≃ ι`, the alternation map
   `altMap b e : TensorPow S B L →ₗ[S] S` defined via the determinant in the basis `b`,
   the alternation radical ideal `altRadical b e : Ideal (TensorPow S B L)`, and the
   **Procesi quotient algebra** `ProcesiQuot S B L b e := TensorPow S B L ⧸ altRadical b e`
   together with its induced functional `procesiAlt` and pairing `(x, y) ↦ procesiAlt (x * y)`.
3. `HasPerfectPairing S P α` (asserting that `P` is finite free over `S` and its Gram matrix
   for `(x, y) ↦ α (x * y)` is invertible over `S`), plus:
   - **Tensor product of perfect pairings is perfect** (`hasPerfectPairing_piTensorProduct`).
   - **Arbitrary base change compatibility (`H2`)** (`procesiQuotBaseChangeEquiv`): if
     `ProcesiQuot R B L b e` has a perfect pairing over `R`, then for ANY `R`-algebra `S`,
     `S ⊗[R] ProcesiQuot R B L b e ≃ₐ[S] ProcesiQuot S (S ⊗[R] B) L (b.baseChange S) e`!
4. **Lemma 3 (`lem:disjoint`, Disjoint-union splitting)** (`procesiQuot_disjoint_splitting`):
   for a finite product algebra `B = ∀ a : A, D a` with bases `bD a : Basis (κ a) S (D a)`,
   if every balanced component Procesi algebra has a perfect pairing, then
   `ProcesiQuot S (∀ a, D a) L bB e` is canonically isomorphic as an `S`-algebra to the product
   over balanced allocations `c : BalancedAlloc L κ` of `⨂[S] a, ProcesiQuot S (D a) {l // c l = a}`,
   matching coordinate generators verbatim.
5. **Unconditional `t`-degree bound**: if `B` is `ℕ`-graded (`t`-grading) with a homogeneous basis
   whose `t`-degrees sum to `N`, then `altMap` vanishes on homogeneous tensors of `t`-degree `≠ N`,
   and any homogeneous element of `TensorPow` of `t`-degree `> N` lies in `altRadical`.
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

/-! ## Section 1: Labeled Tensor Power and Alternation Radical -/

/-- The labeled tensor power `B^{\otimes_S L}` as a commutative `S`-algebra. -/
abbrev TensorPow (S : Type*) [CommRing S] (B : Type*) [CommRing B] [Algebra S B]
    (L : Type*) [Fintype L] [DecidableEq L] :=
  PiTensorProduct S (fun _ : L => B)

/-- Canonical `S`-algebra inclusion of `B` into the `l`-th tensor slot of `TensorPow S B L`. -/
noncomputable def coordIncl (S : Type*) [CommRing S] (B : Type*) [CommRing B] [Algebra S B]
    {L : Type*} [Fintype L] [DecidableEq L] (l : L) : B →ₐ[S] TensorPow S B L :=
  PiTensorProduct.singleAlgHom (R := S) (A := fun _ : L => B) l

lemma altMultilinear_map_add {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x y : B) :
    (fun j : L => b.repr (x + y) (e j)) =
      (fun j : L => b.repr x (e j)) + (fun j : L => b.repr y (e j)) := by
  ext j; simp

lemma altMultilinear_map_smul {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (s : S) (x : B) :
    (fun j : L => b.repr (s • x) (e j)) =
      (RingHom.id S) s • (fun j : L => b.repr x (e j)) :=
  funext fun j => (congrArg (fun f : ι →₀ S => f (e j)) (b.repr.map_smul s x)).trans
    (Finsupp.smul_apply s (b.repr x) (e j))

/-- The alternation multilinear map `(x : L → B) ↦ det (b.repr (x i) (e j))`. -/
noncomputable def altMultilinear {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    MultilinearMap (RingHom.id S) (fun _ : L => B) S :=
  (Matrix.detRowAlternating (R := S) (n := L)).toMultilinearMap.compLinearMap
    (fun _ : L =>
      { toFun := fun x j => b.repr x (e j)
        map_add' := altMultilinear_map_add b e
        map_smul' := altMultilinear_map_smul b e })

@[simp] lemma altMultilinear_apply {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x : L → B) :
    altMultilinear b e x = Matrix.det (Matrix.of fun i j : L => b.repr (x i) (e j)) :=
  rfl

/-- The alternation `S`-linear functional `alt : B^{\otimes_S L} →ₗ[S] S`. -/
noncomputable def altMap {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    TensorPow S B L →ₗ[S] S :=
  PiTensorProduct.lift (altMultilinear b e)

@[simp] lemma altMap_tprod {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x : L → B) :
    altMap b e (PiTensorProduct.tprod S x) =
      Matrix.det (Matrix.of fun i j : L => b.repr (x i) (e j)) := by
  simp [altMap]

lemma altRadical_add_mem {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) {x₁ x₂ : TensorPow S B L}
    (h₁ : ∀ y, altMap b e (x₁ * y) = 0) (h₂ : ∀ y, altMap b e (x₂ * y) = 0)
    (y : TensorPow S B L) : altMap b e ((x₁ + x₂) * y) = 0 := by
  rw [add_mul, map_add, h₁ y, h₂ y, add_zero]

lemma altRadical_zero_mem {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (y : TensorPow S B L) :
    altMap b e ((0 : TensorPow S B L) * y) = 0 := by
  rw [zero_mul, map_zero]

lemma altRadical_smul_mem {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (r : TensorPow S B L) {x : TensorPow S B L}
    (hx : ∀ y, altMap b e (x * y) = 0) (y : TensorPow S B L) :
    altMap b e ((r • x) * y) = 0 := by
  change altMap b e ((r * x) * y) = 0
  rw [mul_comm r x, mul_assoc]
  exact hx (r * y)

/-- The radical ideal of the alternation pairing `(x, y) ↦ alt(x * y)` in `TensorPow S B L`. -/
noncomputable def altRadical {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    Ideal (TensorPow S B L) where
  carrier := {x | ∀ y : TensorPow S B L, altMap b e (x * y) = 0}
  add_mem' := altRadical_add_mem b e
  zero_mem' := altRadical_zero_mem b e
  smul_mem' := altRadical_smul_mem b e

lemma mem_altRadical_iff {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x : TensorPow S B L) :
    x ∈ altRadical b e ↔ ∀ y : TensorPow S B L, altMap b e (x * y) = 0 :=
  Iff.rfl

/-- The Procesi quotient `S`-algebra `P(B; L) = B^{\otimes_S L} / rad(alt)`. -/
abbrev ProcesiQuot (S : Type*) [CommRing S] (B : Type*) [CommRing B] [Algebra S B]
    (L : Type*) [Fintype L] [DecidableEq L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :=
  TensorPow S B L ⧸ altRadical b e

/-- Canonical quotient `S`-algebra surjection `B^{\otimes_S L} ↠ ProcesiQuot S B L b e`. -/
noncomputable def procesiMk {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    TensorPow S B L →ₐ[S] ProcesiQuot S B L b e :=
  Ideal.Quotient.mkₐ S (altRadical b e)

lemma procesiMk_surjective {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    Function.Surjective (procesiMk b e) :=
  Ideal.Quotient.mk_surjective

lemma procesiAlt_wd {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x y : TensorPow S B L)
    (hxy : (QuotientAddGroup.leftRel (altRadical b e).toAddSubgroup) x y) :
    altMap b e x = altMap b e y := by
  have hsub : -x + y ∈ altRadical b e := QuotientAddGroup.leftRel_apply.mp hxy
  have h0 : -altMap b e x + altMap b e y = 0 := by
    have := hsub 1
    rwa [mul_one, map_add, map_neg] at this
  exact (eq_of_sub_eq_zero (by rw [sub_eq_neg_add]; exact h0)).symm

lemma procesiAlt_map_smul {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (s : S) (x : ProcesiQuot S B L b e) :
    Quotient.liftOn' (s • x) (altMap b e) (procesiAlt_wd b e) =
      s • Quotient.liftOn' x (altMap b e) (procesiAlt_wd b e) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Quotient.liftOn' (s • Ideal.Quotient.mkₐ S (altRadical b e) a) (altMap b e) _ =
    s • altMap b e a
  rw [← map_smul]
  change altMap b e (s • a) = s • altMap b e a
  exact map_smul (altMap b e) s a

/-- The descended alternation functional `procesiAlt : ProcesiQuot S B L b e →ₗ[S] S`. -/
noncomputable def procesiAlt {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    ProcesiQuot S B L b e →ₗ[S] S where
  toFun z := Quotient.liftOn' z (altMap b e) (procesiAlt_wd b e)
  map_add' x y := Quotient.inductionOn₂' x y fun a₁ a₂ => map_add (altMap b e) a₁ a₂
  map_smul' := procesiAlt_map_smul b e

@[simp] lemma procesiAlt_mk {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x : TensorPow S B L) :
    procesiAlt b e (procesiMk b e x) = altMap b e x :=
  rfl

/-- Independence of `altRadical` under scaling `altMap` by a unit of `S`. -/
lemma altRadical_eq_of_smul_unit {S B ι₁ ι₂ L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ S B) (e₁ : L ≃ ι₁)
    (b₂ : Module.Basis ι₂ S B) (e₂ : L ≃ ι₂)
    (u : Sˣ) (h : ∀ x, altMap b₂ e₂ x = (u : S) * altMap b₁ e₁ x) :
    altRadical b₁ e₁ = altRadical b₂ e₂ := by
  ext x
  simp only [mem_altRadical_iff, h]
  constructor
  · intro hx y; rw [hx y, mul_zero]
  · intro hx y
    have h1 := congrArg (fun s : S => (u⁻¹ : Sˣ) * s) (hx y)
    simpa [← mul_assoc] using h1

/-! ## Section 2: Perfect Bilinear Pairings on Finite Free Modules -/

/-- A finite free `S`-algebra `P` with functional `α : P →ₗ[S] S` has a **perfect pairing**
if `P` admits a finite `S`-basis `bP` whose Gram matrix `G_{p, q} = α (bP p * bP q)` has a
two-sided matrix inverse `H` over `S`. -/
structure HasPerfectPairing (S : Type*) [CommRing S] (P : Type*) [CommRing P] [Algebra S P]
    (α : P →ₗ[S] S) where
  index : Type*
  [fintypeIndex : Fintype index]
  [decEqIndex : DecidableEq index]
  basis : Module.Basis index S P
  invGram : Matrix index index S
  mul_invGram : (Matrix.of fun p q => α (basis p * basis q)) * invGram = 1
  invGram_mul : invGram * (Matrix.of fun p q => α (basis p * basis q)) = 1

attribute [instance] HasPerfectPairing.fintypeIndex HasPerfectPairing.decEqIndex

/-- A perfect pairing is nondegenerate: if `∀ y, α (x * y) = 0`, then `x = 0`. -/
lemma HasPerfectPairing.eq_zero_of_pairing_zero {S P : Type*} [CommRing S] [CommRing P]
    [Algebra S P] {α : P →ₗ[S] S} (hp : HasPerfectPairing S P α) {x : P}
    (hx : ∀ y : P, α (x * y) = 0) :
    x = 0 := by
  apply hp.basis.repr.injective
  ext r
  rw [map_zero, Finsupp.zero_apply]
  have hsum : ∀ q : hp.index, ∑ p : hp.index, hp.basis.repr x p * α (hp.basis p * hp.basis q) = 0 := by
    intro q
    have hrepr := hp.basis.sum_repr x
    have hx' := hx (hp.basis q)
    rw [← hrepr, Finset.sum_mul, map_sum] at hx'
    rw [← hx']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
  have h0 : ∑ q : hp.index, (∑ p : hp.index, hp.basis.repr x p * α (hp.basis p * hp.basis q)) *
      hp.invGram q r = 0 :=
    Finset.sum_eq_zero fun q _ => by rw [hsum q, zero_mul]
  simp_rw [Finset.sum_mul] at h0
  rw [Finset.sum_comm] at h0
  have h1 : ∑ p : hp.index, hp.basis.repr x p *
      (∑ q : hp.index, α (hp.basis p * hp.basis q) * hp.invGram q r) = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hmat : ∀ p : hp.index,
      ∑ q : hp.index, α (hp.basis p * hp.basis q) * hp.invGram q r = if p = r then 1 else 0 := by
    intro p
    have := congrArg (fun M : Matrix hp.index hp.index S => M p r) hp.mul_invGram
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [hmat] at h1
  simpa using h1

/-- Scaling the functional `α` by a unit `u : Sˣ` preserves `HasPerfectPairing`. -/
noncomputable def HasPerfectPairing.smulUnit {S P : Type*} [CommRing S] [CommRing P]
    [Algebra S P] {α : P →ₗ[S] S} (hp : HasPerfectPairing S P α) (u : Sˣ) :
    HasPerfectPairing S P ((u : S) • α) where
  index := hp.index
  basis := hp.basis
  invGram := ((u⁻¹ : Sˣ) : S) • hp.invGram
  mul_invGram := by
    have h1 : (Matrix.of fun i j => ((u : S) • α) (hp.basis i * hp.basis j)) =
        (u : S) • (Matrix.of fun i j => α (hp.basis i * hp.basis j)) := by
      ext i j; simp
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, hp.mul_invGram]
  invGram_mul := by
    have h1 : (Matrix.of fun i j => ((u : S) • α) (hp.basis i * hp.basis j)) =
        (u : S) • (Matrix.of fun i j => α (hp.basis i * hp.basis j)) := by
      ext i j; simp
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, hp.invGram_mul]

/-- Key criterion: if `φ : TensorPow S B L →ₐ[S] P` is surjective onto an `S`-algebra `P` with
a perfect pairing `(P, α)` and `u : Sˣ` satisfies `α (φ x) = u * altMap b e x` for all `x`,
then `ker φ = altRadical b e` and `φ` descends to an `S`-algebra isomorphism
`ProcesiQuot S B L b e ≃ₐ[S] P`. -/
noncomputable def procesiQuotEquivOfPerfect {S B ι L P : Type*} [CommRing S] [CommRing B]
    [Algebra S B] [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    [CommRing P] [Algebra S P]
    (b : Module.Basis ι S B) (e : L ≃ ι)
    (α : P →ₗ[S] S) (hp : HasPerfectPairing S P α)
    (φ : TensorPow S B L →ₐ[S] P) (hsurj : Function.Surjective φ)
    (u : Sˣ) (hcompat : ∀ x, α (φ x) = (u : S) * altMap b e x) :
    ProcesiQuot S B L b e ≃ₐ[S] P := by
  have hker : RingHom.ker φ.toRingHom = altRadical b e := by
    ext x
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, mem_altRadical_iff]
    constructor
    · intro hx y
      have h0 : α (φ (x * y)) = 0 := by rw [map_mul, hx, zero_mul, map_zero]
      rw [hcompat] at h0
      have h1 := congrArg (fun s : S => (u⁻¹ : Sˣ) * s) h0
      simpa [← mul_assoc] using h1
    · intro hx
      apply hp.eq_zero_of_pairing_zero
      intro z
      obtain ⟨y, rfl⟩ := hsurj z
      rw [← map_mul, hcompat, hx y, mul_zero]
  exact (Ideal.quotientEquivAlgOfEq S hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

@[simp] lemma procesiQuotEquivOfPerfect_mk {S B ι L P : Type*} [CommRing S] [CommRing B]
    [Algebra S B] [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    [CommRing P] [Algebra S P]
    (b : Module.Basis ι S B) (e : L ≃ ι)
    (α : P →ₗ[S] S) (hp : HasPerfectPairing S P α)
    (φ : TensorPow S B L →ₐ[S] P) (hsurj : Function.Surjective φ)
    (u : Sˣ) (hcompat : ∀ x, α (φ x) = (u : S) * altMap b e x) (x : TensorPow S B L) :
    procesiQuotEquivOfPerfect b e α hp φ hsurj u hcompat (procesiMk b e x) = φ x := by
  dsimp [procesiQuotEquivOfPerfect, procesiMk]
  rfl

/-- **Tensor product of perfect pairings on finite free `S`-algebras is perfect** (used in
Lemma 3 `lem:disjoint`). -/
noncomputable def hasPerfectPairing_piTensorProduct {S A : Type*} [CommRing S]
    [Fintype A] [DecidableEq A]
    (P : A → Type*) [∀ a, CommRing (P a)] [∀ a, Algebra S (P a)]
    (α : ∀ a, P a →ₗ[S] S) (hp : ∀ a, HasPerfectPairing S (P a) (α a)) :
    HasPerfectPairing S (⨂[S] a : A, P a)
      ((PiTensorProduct.constantBaseRingEquiv A S).toLinearMap.comp (PiTensorProduct.map α)) where
  index := ∀ a : A, (hp a).index
  basis := _root_.Basis.piTensorProduct (fun a => (hp a).basis)
  invGram := Matrix.of fun p q => ∏ a : A, (hp a).invGram (p a) (q a)
  mul_invGram := by
    ext p r
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hentry : ∀ q : ∀ a : A, (hp a).index,
        ((PiTensorProduct.constantBaseRingEquiv A S).toLinearMap.comp (PiTensorProduct.map α))
          ((_root_.Basis.piTensorProduct (fun a => (hp a).basis)) p *
            (_root_.Basis.piTensorProduct (fun a => (hp a).basis)) q) =
        ∏ a : A, α a ((hp a).basis (p a) * (hp a).basis (q a)) := by
      intro q
      rw [_root_.Basis.piTensorProduct_apply, _root_.Basis.piTensorProduct_apply,
        PiTensorProduct.tprod_mul_tprod, LinearMap.comp_apply, PiTensorProduct.map_tprod]
      exact PiTensorProduct.constantBaseRingEquiv_tprod _
    simp_rw [hentry, ← Finset.prod_mul_distrib]
    let F : ∀ a : A, (hp a).index → S := fun a qa =>
      α a ((hp a).basis (p a) * (hp a).basis qa) * (hp a).invGram qa (r a)
    change (∑ q : ∀ a : A, (hp a).index, ∏ a : A, F a (q a)) = _
    rw [← Fintype.prod_sum]
    have hcomp : ∀ a : A, ∑ qa : (hp a).index, F a qa = if p a = r a then 1 else 0 := by
      intro a
      have := congrArg (fun M : Matrix (hp a).index (hp a).index S => M (p a) (r a))
        (hp a).mul_invGram
      simpa [F, Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [hcomp]
    by_cases hpr : p = r
    · subst hpr; simp
    · rw [ite_eq_right hpr]
      have hex : ∃ a : A, p a ≠ r a := by
        by_contra hall; push Not at hall; exact hpr (funext hall)
      obtain ⟨a₀, ha₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (ite_eq_right ha₀)
  invGram_mul := by
    ext p r
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hentry : ∀ q : ∀ a : A, (hp a).index,
        ((PiTensorProduct.constantBaseRingEquiv A S).toLinearMap.comp (PiTensorProduct.map α))
          ((_root_.Basis.piTensorProduct (fun a => (hp a).basis)) q *
            (_root_.Basis.piTensorProduct (fun a => (hp a).basis)) r) =
        ∏ a : A, α a ((hp a).basis (q a) * (hp a).basis (r a)) := by
      intro q
      rw [_root_.Basis.piTensorProduct_apply, _root_.Basis.piTensorProduct_apply,
        PiTensorProduct.tprod_mul_tprod, LinearMap.comp_apply, PiTensorProduct.map_tprod]
      exact PiTensorProduct.constantBaseRingEquiv_tprod _
    simp_rw [hentry, ← Finset.prod_mul_distrib]
    let F : ∀ a : A, (hp a).index → S := fun a qa =>
      (hp a).invGram (p a) qa * α a ((hp a).basis qa * (hp a).basis (r a))
    change (∑ q : ∀ a : A, (hp a).index, ∏ a : A, F a (q a)) = _
    rw [← Fintype.prod_sum]
    have hcomp : ∀ a : A, ∑ qa : (hp a).index, F a qa = if p a = r a then 1 else 0 := by
      intro a
      have := congrArg (fun M : Matrix (hp a).index (hp a).index S => M (p a) (r a))
        (hp a).invGram_mul
      simpa [F, Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [hcomp]
    by_cases hpr : p = r
    · subst hpr; simp
    · rw [ite_eq_right hpr]
      have hex : ∃ a : A, p a ≠ r a := by
        by_contra hall; push Not at hall; exact hpr (funext hall)
      obtain ⟨a₀, ha₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (ite_eq_right ha₀)

/-- Direct-product alternation functional `∑ i, α i (f i)` on `∀ i, P i`. -/
def piAlt {S I : Type*} [CommRing S] [Fintype I]
    (P : I → Type*) [∀ i, CommRing (P i)] [∀ i, Algebra S (P i)]
    (α : ∀ i, P i →ₗ[S] S) : (∀ i : I, P i) →ₗ[S] S where
  toFun f := ∑ i : I, α i (f i)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' s f := by simp [Finset.mul_sum]

/-- Direct product of perfect pairings on a finite family of `S`-algebras is perfect. -/
noncomputable def hasPerfectPairing_pi {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
    (P : I → Type*) [∀ i, CommRing (P i)] [∀ i, Algebra S (P i)]
    (α : ∀ i, P i →ₗ[S] S) (hp : ∀ i, HasPerfectPairing S (P i) (α i)) :
    HasPerfectPairing S (∀ i : I, P i) (piAlt P α) where
  index := Σ i : I, (hp i).index
  basis := Pi.basis (fun i => (hp i).basis)
  invGram := Matrix.of fun p q => if h : p.1 = q.1 then (hp p.1).invGram p.2 (h ▸ q.2) else 0
  mul_invGram := by
    ext ⟨i, p⟩ ⟨j, r⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, piAlt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_sigma]
    -- The `(i, p)` basis vector is `Pi.single i ((hp i).basis p)`, so `q.1 ≠ i` gives 0.
    have hdiag : ∀ k : I, ∑ q : (hp k).index,
        (∑ m : I, α m ((Pi.single i ((hp i).basis p) : ∀ m, P m) m *
          (Pi.single k ((hp k).basis q) : ∀ m, P m) m)) *
        (if h : k = j then (hp k).invGram q (h ▸ r) else 0) =
        if h : i = j then
          if k = i then
            ∑ q : (hp i).index, α i ((hp i).basis p * (hp i).basis q) * (hp i).invGram q (h ▸ r)
          else 0
        else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki
        by_cases hij : k = j
        · rw [dite_eq_left hij, ite_eq_left rfl]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [dite_eq_left hij]
          congr 1
          rw [Finset.sum_eq_single k]
          · simp
          · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        · rw [dite_eq_right hij]
          exact Finset.sum_eq_zero fun q _ => by rw [dite_eq_right hij, mul_zero]
      · have hrhs : (if h : i = j then if k = i then
            ∑ q : (hp i).index, α i ((hp i).basis p * (hp i).basis q) * (hp i).invGram q (h ▸ r)
            else 0 else 0) = 0 := by
          simp [hki]
        rw [hrhs]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hsum0 : ∑ m : I, α m ((Pi.single i ((hp i).basis p) : ∀ m, P m) m *
            (Pi.single k ((hp k).basis q) : ∀ m, P m) m) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hmi : m = i
          · subst hmi; simp [Pi.single_eq_of_ne (Ne.symm hki)]
          · simp [Pi.single_eq_of_ne hmi]
        rw [hsum0, zero_mul]
    have hsum_eq : ∑ k : I, ∑ q : (hp k).index,
        (∑ m : I, α m ((Pi.basis (fun i => (hp i).basis) ⟨i, p⟩) m *
          (Pi.basis (fun i => (hp i).basis) ⟨k, q⟩) m)) *
        (if h : k = j then (hp k).invGram q (h ▸ r) else 0) =
        ∑ k : I, if h : i = j then if k = i then
          ∑ q : (hp i).index, α i ((hp i).basis p * (hp i).basis q) * (hp i).invGram q (h ▸ r)
        else 0 else 0 :=
      Finset.sum_congr rfl fun k _ => by
        simpa only [Pi.basis_apply] using hdiag k
    dsimp only
    simp only [Pi.mul_apply]
    rw [hsum_eq]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hmat := congrArg (fun M : Matrix (hp i).index (hp i).index S => M p r) (hp i).mul_invGram
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at hmat
      rw [hmat]
      by_cases hpr : p = r <;> simp [hpr]
    · simp [hij]
  invGram_mul := by
    ext ⟨i, p⟩ ⟨j, r⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, piAlt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_sigma]
    have hdiag : ∀ k : I, ∑ q : (hp k).index,
        (if h : i = k then (hp i).invGram p (h ▸ q) else 0) *
        (∑ m : I, α m ((Pi.single k ((hp k).basis q) : ∀ m, P m) m *
          (Pi.single j ((hp j).basis r) : ∀ m, P m) m)) =
        if h : i = j then
          if k = i then
            ∑ q : (hp i).index, (hp i).invGram p q * α i ((hp i).basis q * (hp i).basis (h ▸ r))
          else 0
        else 0 := by
      intro k
      by_cases hik : i = k
      · subst hik
        by_cases hij : i = j
        · subst hij
          rw [dite_eq_left rfl, ite_eq_left rfl]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [dite_eq_left rfl]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro m _ hmi; simp [Pi.single_eq_of_ne hmi]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        · rw [dite_eq_right hij]
          refine Finset.sum_eq_zero fun q _ => ?_
          have hsum0 : ∑ m : I, α m ((Pi.single i ((hp i).basis q) : ∀ m, P m) m *
              (Pi.single j ((hp j).basis r) : ∀ m, P m) m) = 0 := by
            refine Finset.sum_eq_zero fun m _ => ?_
            by_cases hmi : m = i
            · subst hmi; simp [Pi.single_eq_of_ne hij]
            · simp [Pi.single_eq_of_ne hmi]
          rw [hsum0, mul_zero]
      · have hrhs : (if h : i = j then if k = i then
            ∑ q : (hp i).index, (hp i).invGram p q * α i ((hp i).basis q * (hp i).basis (h ▸ r))
            else 0 else 0) = 0 := by
          simp [Ne.symm hik]
        rw [hrhs]
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [dite_eq_right hik, zero_mul]
    have hsum_eq : ∑ k : I, ∑ q : (hp k).index,
        (if h : i = k then (hp i).invGram p (h ▸ q) else 0) *
        (∑ m : I, α m ((Pi.basis (fun i => (hp i).basis) ⟨k, q⟩) m *
          (Pi.basis (fun i => (hp i).basis) ⟨j, r⟩) m)) =
        ∑ k : I, if h : i = j then if k = i then
          ∑ q : (hp i).index, (hp i).invGram p q * α i ((hp i).basis q * (hp i).basis (h ▸ r))
        else 0 else 0 :=
      Finset.sum_congr rfl fun k _ => by
        simpa only [Pi.basis_apply] using hdiag k
    dsimp only
    simp only [Pi.mul_apply]
    rw [hsum_eq]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hmat := congrArg (fun M : Matrix (hp i).index (hp i).index S => M p r) (hp i).invGram_mul
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at hmat
      rw [hmat]
      by_cases hpr : p = r <;> simp [hpr]
    · simp [hij]

/-! ## Section 3: Base Change Compatibility (`H2`) -/

/-- Base-changed alternation functional `S ⊗[R] P →ₗ[S] S` from `α : P →ₗ[R] R`. -/
noncomputable def baseChangeAlt {R S P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] (α : P →ₗ[R] R) :
    (S ⊗[R] P) →ₗ[S] S :=
  (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp (α.baseChange S)

@[simp] lemma baseChangeAlt_tmul {R S P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] (α : P →ₗ[R] R) (s : S) (p : P) :
    baseChangeAlt α (s ⊗ₜ[R] p) = s * algebraMap R S (α p) := by
  simp [baseChangeAlt, Algebra.smul_def, mul_comm]

/-- Base change of `HasPerfectPairing R P α` to `S ⊗[R] P` along any `R`-algebra `S`. -/
noncomputable def HasPerfectPairing.baseChange {R S P : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing P] [Algebra R P] {α : P →ₗ[R] R}
    (hp : HasPerfectPairing R P α) :
    HasPerfectPairing S (S ⊗[R] P) (baseChangeAlt α) where
  index := hp.index
  basis := hp.basis.baseChange S
  invGram := hp.invGram.map (algebraMap R S)
  mul_invGram := by
    have hG : (Matrix.of fun p q => baseChangeAlt α ((hp.basis.baseChange S) p * (hp.basis.baseChange S) q)) =
        (Matrix.of fun p q => α (hp.basis p * hp.basis q)).map (algebraMap R S) := by
      ext p q
      simp [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hG, ← Matrix.map_mul, hp.mul_invGram, Matrix.map_one _ (map_zero _) (map_one _)]
  invGram_mul := by
    have hG : (Matrix.of fun p q => baseChangeAlt α ((hp.basis.baseChange S) p * (hp.basis.baseChange S) q)) =
        (Matrix.of fun p q => α (hp.basis p * hp.basis q)).map (algebraMap R S) := by
      ext p q
      simp [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hG, ← Matrix.map_mul, hp.invGram_mul, Matrix.map_one _ (map_zero _) (map_one _)]

noncomputable def baseChangeSlot {R S B ι L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι) (l : L) :
    (S ⊗[R] B) →ₐ[S] S ⊗[R] ProcesiQuot R B L b e :=
  Algebra.TensorProduct.map (AlgHom.id S S) ((procesiMk b e).comp (coordIncl R B l))

noncomputable def baseChangeLift {R S B ι L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι) :
    TensorPow S (S ⊗[R] B) L →ₐ[S] S ⊗[R] ProcesiQuot R B L b e :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra S L (S ⊗[R] ProcesiQuot R B L b e)).compLinearMap
      (fun l => (baseChangeSlot (S := S) b e l).toLinearMap))
    (by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Pi.one_apply]
      refine Finset.prod_eq_one fun l _ => ?_
      exact (baseChangeSlot (S := S) b e l).map_one)
    (by
      intro x y
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Pi.mul_apply]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      exact map_mul (baseChangeSlot (S := S) b e l) (x l) (y l))

lemma baseChangeLift_tprod {R S B ι L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι) (s : L → S) (x : L → B) :
    baseChangeLift (S := S) b e (PiTensorProduct.tprod S (fun l => s l ⊗ₜ[R] x l)) =
      (∏ l : L, s l) ⊗ₜ[R] procesiMk b e (PiTensorProduct.tprod R x) := by
  simp only [baseChangeLift, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
    baseChangeSlot, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.comp_apply]
  have hprod_tmul : ∀ (s' : L → S) (p' : L → ProcesiQuot R B L b e),
      ∏ l : L, (s' l ⊗ₜ[R] p' l) = (∏ l : L, s' l) ⊗ₜ[R] (∏ l : L, p' l) := by
    intro s' p'
    induction (Finset.univ : Finset L) using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
        Algebra.TensorProduct.tmul_mul_tmul]
  rw [hprod_tmul, ← map_prod]
  congr 2
  have hsingle : ∀ l : L,
      coordIncl R B l (x l) = PiTensorProduct.tprod R (Pi.mulSingle l (x l)) := by
    intro l
    simp [coordIncl, PiTensorProduct.singleAlgHom]
  simp_rw [hsingle]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext l
  rw [Finset.prod_apply]
  rw [Finset.prod_eq_single l]
  · simp [Pi.mulSingle_eq_same]
  · intro l' _ hne; simp [Pi.mulSingle_eq_of_ne (Ne.symm hne)]
  · intro hnot; exact absurd (Finset.mem_univ l) hnot

lemma baseChangeLift_surjective {R S B ι L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι) :
    Function.Surjective (baseChangeLift (S := S) b e) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s p =>
    obtain ⟨t, rfl⟩ := procesiMk_surjective b e p
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      by_cases hL : Nonempty L
      · obtain ⟨l₀⟩ := hL
        refine ⟨PiTensorProduct.tprod S (fun l =>
          (if l = l₀ then s * algebraMap R S r else 1) ⊗ₜ[R] x l), ?_⟩
        rw [baseChangeLift_tprod]
        have hprod : ∏ l : L, (if l = l₀ then s * algebraMap R S r else 1) =
            s * algebraMap R S r := by
          simp [Finset.prod_ite_eq']
        rw [hprod, map_smul, mul_comm s (algebraMap R S r), ← Algebra.smul_def,
          TensorProduct.smul_tmul]
      · rw [not_nonempty_iff] at hL
        have hx1 : PiTensorProduct.tprod R x = 1 := by
          change PiTensorProduct.tprod R x = PiTensorProduct.tprod R 1
          congr 1; funext l; exact hL.elim l
        refine ⟨algebraMap S _ (s * algebraMap R S r), ?_⟩
        rw [AlgHom.commutes, hx1, map_smul, map_one, Algebra.TensorProduct.algebraMap_apply]
        change (s * algebraMap R S r) ⊗ₜ[R] (1 : ProcesiQuot R B L b e) =
          s ⊗ₜ[R] (r • (1 : ProcesiQuot R B L b e))
        rw [mul_comm s (algebraMap R S r), ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨u₁, hu₁⟩ := ih₁
      obtain ⟨u₂, hu₂⟩ := ih₂
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, map_add, TensorProduct.tmul_add]⟩
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁⟩ := ih₁
    obtain ⟨u₂, hu₂⟩ := ih₂
    exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩

lemma baseChangeLift_compat {R S B ι L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι) (x : TensorPow S (S ⊗[R] B) L) :
    baseChangeAlt (procesiAlt b e) (baseChangeLift (S := S) b e x) =
      (1 : Sˣ) * altMap (b.baseChange S) e x := by
  have hpure : ∀ f : L → ι,
      baseChangeAlt (procesiAlt b e)
        (baseChangeLift (S := S) b e (PiTensorProduct.tprod S (fun l => (1 : S) ⊗ₜ[R] b (f l)))) =
      altMap (b.baseChange S) e (PiTensorProduct.tprod S (fun l => (1 : S) ⊗ₜ[R] b (f l))) := by
    intro f
    rw [baseChangeLift_tprod, Finset.prod_const_one, baseChangeAlt_tmul, one_mul, procesiAlt_mk,
      altMap_tprod, altMap_tprod, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    have h1 : (b.baseChange S).repr ((1 : S) ⊗ₜ[R] b (f i)) (e j) =
        algebraMap R S (b.repr (b (f i)) (e j)) := by
      rw [← Module.Basis.baseChange_apply, Module.Basis.repr_self, Module.Basis.repr_self]
      by_cases h : f i = e j <;> simp [h]
    exact h1.symm
  simp only [Units.val_one, one_mul]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod s f =>
    rw [map_smul, map_smul, map_smul]
    congr 1
    have hf_exp : f = fun l => ∑ k : ι, ((b.baseChange S).repr (f l) k) • ((1 : S) ⊗ₜ[R] b k) := by
      funext l
      conv_lhs => rw [← (b.baseChange S).sum_repr (f l)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Module.Basis.baseChange_apply]
    rw [hf_exp, MultilinearMap.map_sum_finset, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MultilinearMap.map_smul_univ, map_smul, map_smul, map_smul]
    congr 1
    exact hpure g
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]

/-- **Base-change compatibility for Procesi quotients (`H2` of `paper.tex`)**:
If `ProcesiQuot R B L b e` has a perfect alternation pairing over `R`, then for ANY `R`-algebra
`S`, the canonical `S`-algebra map `TensorPow S (S ⊗[R] B) L → S ⊗[R] ProcesiQuot R B L b e`
descends to an `S`-algebra isomorphism
`ProcesiQuot S (S ⊗[R] B) L (b.baseChange S) e ≃ₐ[S] S ⊗[R] ProcesiQuot R B L b e`
mapping each coordinate `s ⊗ₜ x` in slot `l` to `s ⊗ₜ procesiMk (coordIncl l x)`. -/
noncomputable def procesiQuotBaseChangeEquiv {R S B ι L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι)
    (hp : HasPerfectPairing R (ProcesiQuot R B L b e) (procesiAlt b e)) :
    ProcesiQuot S (S ⊗[R] B) L (b.baseChange S) e ≃ₐ[S] S ⊗[R] ProcesiQuot R B L b e :=
  procesiQuotEquivOfPerfect (S := S) (B := S ⊗[R] B) (P := S ⊗[R] ProcesiQuot R B L b e)
    (b.baseChange S) e (baseChangeAlt (S := S) (procesiAlt b e))
    (hp.baseChange (S := S)) (baseChangeLift (S := S) b e) (baseChangeLift_surjective (S := S) b e)
    1 (baseChangeLift_compat (S := S) b e)

@[simp] lemma procesiQuotBaseChangeEquiv_mk_tprod {R S B ι L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι)
    (hp : HasPerfectPairing R (ProcesiQuot R B L b e) (procesiAlt b e))
    (s : L → S) (x : L → B) :
    procesiQuotBaseChangeEquiv (S := S) b e hp
        (procesiMk (b.baseChange S) e (PiTensorProduct.tprod S (fun l => s l ⊗ₜ[R] x l))) =
      (∏ l : L, s l) ⊗ₜ[R] procesiMk b e (PiTensorProduct.tprod R x) := by
  rw [procesiQuotBaseChangeEquiv, procesiQuotEquivOfPerfect_mk, baseChangeLift_tprod]

@[simp] lemma procesiQuotBaseChangeEquiv_symm_tmul_tprod {R S B ι L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι)
    (hp : HasPerfectPairing R (ProcesiQuot R B L b e) (procesiAlt b e))
    (x : L → B) :
    (procesiQuotBaseChangeEquiv (S := S) b e hp).symm
        ((1 : S) ⊗ₜ[R] procesiMk b e (PiTensorProduct.tprod R x)) =
      procesiMk (b.baseChange S) e (PiTensorProduct.tprod S (fun l => (1 : S) ⊗ₜ[R] x l)) := by
  apply (procesiQuotBaseChangeEquiv (S := S) b e hp).injective
  rw [AlgEquiv.apply_symm_apply, procesiQuotBaseChangeEquiv_mk_tprod, Finset.prod_const_one]

/-! ## Section 4: Lemma 3 (`lem:disjoint`), Disjoint-Union Splitting -/

/-- A balanced allocation `c : L → A` assigns to each component `a : A` a subset of labels
`{l : L // c l = a}` of size equal to the rank `Fintype.card (κ a)` of component `a`. -/
abbrev BalancedAlloc (L : Type*) [Fintype L] {A : Type*} [DecidableEq A]
    (κ : A → Type*) [∀ a, Fintype (κ a)] :=
  {c : L → A // ∀ a : A, Fintype.card {l : L // c l = a} = Fintype.card (κ a)}

lemma prod_singleAlgHom {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (x : ∀ i, A i) :
    ∏ i : ι, PiTensorProduct.singleAlgHom i (x i) = PiTensorProduct.tprod R x := by
  simp only [PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
  congr 1; funext j
  rw [Finset.prod_apply, Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [MonoidHom.mulSingle_apply, hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

noncomputable def disjointCompMap
    {S A L : Type*} [CommRing S] [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
    (D : A → Type*) [∀ a, CommRing (D a)] [∀ a, Algebra S (D a)]
    (κ : A → Type*) [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (bD : ∀ a : A, Module.Basis (κ a) S (D a))
    (ec : ∀ (c : BalancedAlloc L κ) (a : A), {l : L // c.1 l = a} ≃ κ a)
    (c : BalancedAlloc L κ) :
    TensorPow S (∀ a : A, D a) L →ₐ[S]
      ⨂[S] a : A, ProcesiQuot S (D a) {l : L // c.1 l = a} (bD a) (ec c a) :=
  let P := ⨂[S] a : A, ProcesiQuot S (D a) {l : L // c.1 l = a} (bD a) (ec c a)
  let slot : ∀ l : L, (∀ a : A, D a) →ₐ[S] P := fun l =>
    ((PiTensorProduct.singleAlgHom (c.1 l)).comp (procesiMk (bD (c.1 l)) (ec c (c.1 l)))).comp
      ((PiTensorProduct.singleAlgHom (⟨l, rfl⟩ : {l' : L // c.1 l' = c.1 l})).comp
        (Pi.evalAlgHom S D (c.1 l)))
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra S L P).compLinearMap (fun l => (slot l).toLinearMap))
    (by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Pi.one_apply, AlgHom.coe_toLinearMap]
      exact Finset.prod_eq_one fun l _ => (slot l).map_one)
    (fun x y => by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Pi.mul_apply, AlgHom.coe_toLinearMap]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => (slot l).map_mul (x l) (y l))

lemma disjointCompMap_tprod
    {S A L : Type*} [CommRing S] [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
    (D : A → Type*) [∀ a, CommRing (D a)] [∀ a, Algebra S (D a)]
    (κ : A → Type*) [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (bD : ∀ a : A, Module.Basis (κ a) S (D a))
    (ec : ∀ (c : BalancedAlloc L κ) (a : A), {l : L // c.1 l = a} ≃ κ a)
    (c : BalancedAlloc L κ) (x : L → ∀ a : A, D a) :
    disjointCompMap D κ bD ec c (PiTensorProduct.tprod S x) =
      PiTensorProduct.tprod S (fun a : A =>
        procesiMk (bD a) (ec c a) (PiTensorProduct.tprod S (fun l : {l : L // c.1 l = a} => x l.1 a))) := by
  let Pcomp : A → Type _ := fun a => ProcesiQuot S (D a) {l : L // c.1 l = a} (bD a) (ec c a)
  let eL : (Σ a : A, {l : L // c.1 l = a}) ≃ L :=
    { toFun := fun ⟨_, l⟩ => l.1
      invFun := fun l => ⟨c.1 l, ⟨l, rfl⟩⟩
      left_inv := fun ⟨a, ⟨l, hl⟩⟩ => by subst hl; rfl
      right_inv := fun _ => rfl }
  simp only [disjointCompMap, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
    AlgHom.comp_apply, Pi.evalAlgHom_apply]
  refine (Fintype.prod_equiv eL.symm _ (fun p : Σ a : A, {l : L // c.1 l = a} =>
    PiTensorProduct.singleAlgHom (R := S) (A := Pcomp) p.1
      (procesiMk (bD p.1) (ec c p.1)
        (PiTensorProduct.singleAlgHom (R := S)
          (A := fun _ : {l' : L // c.1 l' = p.1} => D p.1) p.2 (x p.2.1 p.1))))
    (fun l => rfl)).trans ?_
  rw [Fintype.prod_sigma]
  have hinner : ∀ a : A,
      ∏ l : {l : L // c.1 l = a},
        PiTensorProduct.singleAlgHom (R := S) (A := Pcomp) a
          (procesiMk (bD a) (ec c a)
            (PiTensorProduct.singleAlgHom (R := S)
              (A := fun _ : {l' : L // c.1 l' = a} => D a) l (x l.1 a))) =
      PiTensorProduct.singleAlgHom (R := S) (A := Pcomp) a
        (procesiMk (bD a) (ec c a) (PiTensorProduct.tprod S (fun l : {l : L // c.1 l = a} => x l.1 a))) := by
    intro a
    rw [← map_prod, ← map_prod, prod_singleAlgHom]
  simp_rw [hinner]
  exact prod_singleAlgHom _

set_option maxHeartbeats 800000 in
/-- **Lemma 3 (`lem:disjoint`, Disjoint-union splitting of Procesi algebras)** of `paper.tex`:
Let `B = ∀ a : A, D a` be a finite product of finite free `S`-algebras with bases
`bD a : Basis (κ a) S (D a)`, and let `e : L ≃ Σ a, κ a`. Choose for each balanced allocation
`c : BalancedAlloc L κ` and each `a : A` a bijection `ec c a : {l // c.1 l = a} ≃ κ a`, and assume
each component Procesi algebra `ProcesiQuot S (D a) {l // c.1 l = a} (bD a) (ec c a)` has a
perfect alternation pairing over `S`.

Then `ProcesiQuot S (∀ a, D a) L (Pi.basis bD) e` is canonically isomorphic as an `S`-algebra to
the product over all balanced allocations `c` of
`⨂[S] a : A, ProcesiQuot S (D a) {l // c.1 l = a} (bD a) (ec c a)`,
mapping each coordinate `coordIncl S B l x` to the tuple whose `c`-th entry places `x (c.1 l)` in
coordinate `⟨l, rfl⟩` of factor `c.1 l`. -/
noncomputable def procesiQuot_disjoint_splitting
    {S A L : Type*} [CommRing S] [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
    (D : A → Type*) [∀ a, CommRing (D a)] [∀ a, Algebra S (D a)]
    (κ : A → Type*) [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (bD : ∀ a : A, Module.Basis (κ a) S (D a))
    (e : L ≃ Σ a : A, κ a)
    (ec : ∀ (c : BalancedAlloc L κ) (a : A), {l : L // c.1 l = a} ≃ κ a)
    (hp : ∀ (c : BalancedAlloc L κ) (a : A),
      HasPerfectPairing S (ProcesiQuot S (D a) {l : L // c.1 l = a} (bD a) (ec c a))
        (procesiAlt (bD a) (ec c a))) :
    ProcesiQuot S (∀ a : A, D a) L (Pi.basis bD) e ≃ₐ[S]
      (c : BalancedAlloc L κ) →
        ⨂[S] a : A, ProcesiQuot S (D a) {l : L // c.1 l = a} (bD a) (ec c a) := by
  let B := ∀ a : A, D a
  let Pcomp : BalancedAlloc L κ → A → Type _ := fun c a =>
    ProcesiQuot S (D a) {l : L // c.1 l = a} (bD a) (ec c a)
  let Pbal : BalancedAlloc L κ → Type _ := fun c => ⨂[S] a : A, Pcomp c a
  let Ptot := ∀ c : BalancedAlloc L κ, Pbal c
  let φc : ∀ c : BalancedAlloc L κ, TensorPow S B L →ₐ[S] Pbal c :=
    disjointCompMap D κ bD ec
  let φ : TensorPow S B L →ₐ[S] Ptot := AlgHom.pi φc
  -- For each balanced allocation `c`, define the permutation `τ_c : Perm L` grouping labels by `c`.
  let φEquiv : ∀ c : BalancedAlloc L κ, L ≃ Σ a : A, κ a := fun c =>
    { toFun := fun l => ⟨c.1 l, ec c (c.1 l) ⟨l, rfl⟩⟩
      invFun := fun ⟨a, k⟩ => ((ec c a).symm k).1
      left_inv := fun l => by simp
      right_inv := fun ⟨a, k⟩ => by
        have hpair : ∀ (x : {l : L // c.1 l = a}), x = (ec c a).symm k →
            (⟨c.1 x.1, ec c (c.1 x.1) ⟨x.1, rfl⟩⟩ : Σ a : A, κ a) = ⟨a, k⟩ := by
          rintro ⟨l, rfl⟩ hx
          congr 1
          have h2 := congrArg (ec c (c.1 l)) hx
          simpa using h2
        exact hpair ((ec c a).symm k) rfl }
  let τ : BalancedAlloc L κ → Equiv.Perm L := fun c => (φEquiv c).trans e.symm
  -- Signed alternation functional on each factor `Pbal c`.
  let αc : ∀ c : BalancedAlloc L κ, Pbal c →ₗ[S] S := fun c =>
    (((Equiv.Perm.sign (τ c) : ℤ) : S)) •
      ((PiTensorProduct.constantBaseRingEquiv A S).toLinearMap.comp
        (PiTensorProduct.map (fun a => procesiAlt (bD a) (ec c a))))
  let hp_c : ∀ c : BalancedAlloc L κ, HasPerfectPairing S (Pbal c) (αc c) := fun c => by
    let u : Sˣ := Units.map (Int.castRingHom S).toMonoidHom (Equiv.Perm.sign (τ c))
    have hu : (u : S) = ((Equiv.Perm.sign (τ c) : ℤ) : S) := rfl
    dsimp only [αc]
    rw [← hu]
    exact (hasPerfectPairing_piTensorProduct (Pcomp c) (fun a => procesiAlt (bD a) (ec c a))
      (hp c)).smulUnit u
  let αtot := piAlt (S := S) Pbal αc
  let hp_tot := hasPerfectPairing_pi (S := S) Pbal αc hp_c
  -- Step 1: Surjectivity of `φ` (orthogonal idempotents `e_c = tprod S (fun l => Pi.single (c l) 1)`
  -- separate distinct balanced allocations `c`!).
  have hφ_single : ∀ (c₀ : BalancedAlloc L κ) (y : ∀ a : A, {l : L // c₀.1 l = a} → D a)
      (c : BalancedAlloc L κ),
      φc c (PiTensorProduct.tprod S (fun l : L => Pi.single (c₀.1 l) (y (c₀.1 l) ⟨l, rfl⟩))) =
      if h : c = c₀ then
        h ▸ PiTensorProduct.tprod S (fun a : A =>
          procesiMk (bD a) (ec c₀ a) (PiTensorProduct.tprod S (y a)))
      else 0 := by
    intro c₀ y c
    rw [show φc c = disjointCompMap D κ bD ec c from rfl, disjointCompMap_tprod]
    by_cases hcc : c = c₀
    · subst hcc
      rw [dite_eq_left rfl]
      congr 1; funext a; congr 1; congr 1
      funext ⟨l, hl⟩
      subst hl
      simp
    · rw [dite_eq_right hcc]
      -- Since `c ≠ c₀`, there is `l₀ : L` with `c.1 l₀ ≠ c₀.1 l₀`, so in factor `a₀ = c.1 l₀`,
      -- slot `⟨l₀, rfl⟩` receives `(Pi.single (c₀.1 l₀) _) (c.1 l₀) = 0`!
      have hex : ∃ l₀ : L, c.1 l₀ ≠ c₀.1 l₀ := by
        by_contra hall; push Not at hall
        exact hcc (Subtype.ext (funext hall))
      obtain ⟨l₀, hl₀⟩ := hex
      let a₀ := c.1 l₀
      have hzero_a0 :
          procesiMk (bD a₀) (ec c a₀) (PiTensorProduct.tprod S
            (fun l : {l : L // c.1 l = a₀} =>
              (Pi.single (c₀.1 l.1) (y (c₀.1 l.1) ⟨l.1, rfl⟩) : B) a₀)) = 0 := by
        have ht0 : PiTensorProduct.tprod S
            (fun l : {l : L // c.1 l = a₀} =>
              (Pi.single (c₀.1 l.1) (y (c₀.1 l.1) ⟨l.1, rfl⟩) : B) a₀) = 0 := by
          apply MultilinearMap.map_coord_zero _ ⟨l₀, rfl⟩
          exact Pi.single_eq_of_ne hl₀ _
        rw [ht0, map_zero]
      exact MultilinearMap.map_coord_zero _ a₀ hzero_a0
  have hsurj : Function.Surjective φ := by
    intro target
    -- Express `target = ∑ c, Pi.single c (target c)` and lift each `Pi.single c (target c)`!
    have hsingle_surj : ∀ (c₀ : BalancedAlloc L κ) (v : Pbal c₀),
        ∃ u : TensorPow S B L, φ u = Pi.single c₀ v := by
      intro c₀ v
      induction v using PiTensorProduct.induction_on with
      | smul_tprod s f =>
        -- Lift each `f a : Pcomp c₀ a` to `t a : TensorPow S (D a) {l // c₀.1 l = a}`,
        -- then expand each `t a` in the basis `Basis.piTensorProduct (fun _ => bD a)`!
        have hlift_a : ∀ a : A, ∃ t : TensorPow S (D a) {l : L // c₀.1 l = a},
            procesiMk (bD a) (ec c₀ a) t = f a := fun a => procesiMk_surjective (bD a) (ec c₀ a) (f a)
        choose t ht using hlift_a
        -- Every `t a` is an `S`-linear combination of pure tensors `tprod S (fun l => bD a (g l))`.
        let bTa : ∀ a : A, Module.Basis ({l : L // c₀.1 l = a} → κ a) S
            (TensorPow S (D a) {l : L // c₀.1 l = a}) :=
          fun a => _root_.Basis.piTensorProduct (fun _ => bD a)
        have ht_exp : ∀ a : A, f a = ∑ g : {l : L // c₀.1 l = a} → κ a,
            ((bTa a).repr (t a) g) • procesiMk (bD a) (ec c₀ a)
              (PiTensorProduct.tprod S (fun l => bD a (g l))) := by
          intro a
          conv_lhs => rw [← ht a, ← (bTa a).sum_repr (t a)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [map_smul, _root_.Basis.piTensorProduct_apply]
        -- Expand `PiTensorProduct.tprod S f` over `G : ∀ a, {l // c₀.1 l = a} → κ a`!
        let u : TensorPow S B L := s • ∑ G : ∀ a : A, {l : L // c₀.1 l = a} → κ a,
          (∏ a : A, (bTa a).repr (t a) (G a)) •
            PiTensorProduct.tprod S (fun l : L => Pi.single (c₀.1 l) (bD (c₀.1 l) (G (c₀.1 l) ⟨l, rfl⟩)))
        refine ⟨u, ?_⟩
        funext c
        change φc c u = _
        simp only [u, map_smul, map_sum]
        have hterm : ∀ G : ∀ a : A, {l : L // c₀.1 l = a} → κ a,
            φc c (PiTensorProduct.tprod S (fun l : L =>
              Pi.single (c₀.1 l) (bD (c₀.1 l) (G (c₀.1 l) ⟨l, rfl⟩)))) =
            if h : c = c₀ then
              h ▸ PiTensorProduct.tprod S (fun a : A =>
                procesiMk (bD a) (ec c₀ a) (PiTensorProduct.tprod S (fun l => bD a (G a l))))
            else 0 := fun G => hφ_single c₀ (fun a l => bD a (G a l)) c
        simp_rw [hterm]
        by_cases hcc : c = c₀
        · rcases hcc with rfl
          simp only [↓reduceDIte, Pi.single_eq_same]
          congr 1
          -- Show `PiTensorProduct.tprod S f = ∑ G, (∏ a, coeff a (G a)) • tprod S (fun a => ...)`
          let bP : ∀ a : A, ({l : L // c.1 l = a} → κ a) → Pcomp c a := fun a g =>
            procesiMk (bD a) (ec c a) (PiTensorProduct.tprod S (fun l => bD a (g l)))
          have hmulti :
              PiTensorProduct.tprod S (fun a : A => ∑ g : {l : L // c.1 l = a} → κ a,
                ((bTa a).repr (t a) g) • bP a g) =
              ∑ G : ∀ a : A, {l : L // c.1 l = a} → κ a,
                (∏ a : A, (bTa a).repr (t a) (G a)) • PiTensorProduct.tprod S (fun a => bP a (G a)) := by
            rw [MultilinearMap.map_sum_finset]
            refine Finset.sum_congr rfl fun G _ => ?_
            rw [MultilinearMap.map_smul_univ]; simp only [RingHom.id_apply]
          rw [← hmulti]
          congr 1; funext a; exact (ht_exp a).symm
        · simp [hcc]
      | add v₁ v₂ ih₁ ih₂ =>
        obtain ⟨u₁, hu₁⟩ := ih₁
        obtain ⟨u₂, hu₂⟩ := ih₂
        exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, Pi.single_add]⟩
    choose u hu using fun c => hsingle_surj c (target c)
    refine ⟨∑ c : BalancedAlloc L κ, u c, ?_⟩
    rw [map_sum]
    funext c
    rw [Finset.sum_apply]
    simp_rw [hu]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; exact Pi.single_eq_of_ne (Ne.symm hne) _
    · intro hnot; exact absurd (Finset.mem_univ c) hnot
  -- Step 2: Determinant factorization `αtot (φ x) = altMap (Pi.basis bD) e x`!
  -- Check on the basis `Basis.piTensorProduct (fun _ : L => Pi.basis bD)` of `TensorPow S B L`!
  have hcompat : ∀ x : TensorPow S B L,
      αtot (φ x) = (1 : Sˣ) * altMap (Pi.basis bD) e x := by
    intro x
    simp only [Units.val_one, one_mul]
    let bT := _root_.Basis.piTensorProduct (fun _ : L => Pi.basis bD)
    rw [← bT.sum_repr x, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_smul, map_smul, map_smul]
    congr 1
    rw [_root_.Basis.piTensorProduct_apply]
    -- Here `idx : L → Σ a : A, κ a` determines an allocation `cIdx l := (idx l).1`!
    let cIdx : L → A := fun l => (idx l).1
    have hbasis_eq : (fun l : L => (Pi.basis bD) (idx l)) =
        (fun l : L => (Pi.single (cIdx l) (bD (cIdx l) (idx l).2) : B)) := by
      funext l; simp [cIdx]
    rw [hbasis_eq]
    by_cases hbal : ∀ a : A, Fintype.card {l : L // cIdx l = a} = Fintype.card (κ a)
    · -- Balanced case: `c₀ = ⟨cIdx, hbal⟩` is the unique nonzero component of `φ`!
      let c₀ : BalancedAlloc L κ := ⟨cIdx, hbal⟩
      have hlhs : αtot (φ (PiTensorProduct.tprod S (fun l =>
          (Pi.single (cIdx l) (bD (cIdx l) (idx l).2) : B)))) =
          ((Equiv.Perm.sign (τ c₀) : ℤ) : S) *
            ∏ a : A, Matrix.det (Matrix.of fun i j : {l : L // c₀.1 l = a} =>
              (bD a).repr ((Pi.single (c₀.1 i.1) (bD (c₀.1 i.1) (idx i.1).2) : B) a) (ec c₀ a j)) := by
        change ∑ c : BalancedAlloc L κ, αc c (φc c (PiTensorProduct.tprod S (fun l =>
            (Pi.single (c₀.1 l) (bD (c₀.1 l) (idx l).2) : B)))) = _
        rw [Finset.sum_eq_single c₀]
        · rw [show φc c₀ = disjointCompMap D κ bD ec c₀ from rfl, disjointCompMap_tprod]
          dsimp only [αc]
          rw [LinearMap.smul_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod, smul_eq_mul]
          congr 1
          rw [show (PiTensorProduct.constantBaseRingEquiv A S).toLinearMap
              (PiTensorProduct.tprod S (fun a => procesiAlt (bD a) (ec c₀ a) _)) =
              ∏ a : A, procesiAlt (bD a) (ec c₀ a) _ from
            PiTensorProduct.constantBaseRingEquiv_tprod _]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [procesiAlt_mk, altMap_tprod]
        · intro c _ hne
          have hex : ∃ l₀ : L, c.1 l₀ ≠ c₀.1 l₀ := by
            by_contra hall; push Not at hall; exact hne (Subtype.ext (funext hall))
          obtain ⟨l₀, hl₀⟩ := hex
          have h0 : φc c (PiTensorProduct.tprod S (fun l =>
              (Pi.single (c₀.1 l) (bD (c₀.1 l) (idx l).2) : B))) = 0 := by
            rw [show φc c = disjointCompMap D κ bD ec c from rfl, disjointCompMap_tprod]
            apply MultilinearMap.map_coord_zero _ (c.1 l₀)
            have ht0 : PiTensorProduct.tprod S (fun l : {l : L // c.1 l = c.1 l₀} =>
                (Pi.single (c₀.1 l.1) (bD (c₀.1 l.1) (idx l.1).2) : B) (c.1 l₀)) = 0 := by
              apply MultilinearMap.map_coord_zero _ ⟨l₀, rfl⟩
              exact Pi.single_eq_of_ne hl₀ _
            rw [ht0, map_zero]
          rw [h0, map_zero]
        · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
      -- Now evaluate RHS `altMap (Pi.basis bD) e (tprod S (fun l => Pi.single (cIdx l) (bD (cIdx l) (idx l).2)))`!
      rw [hlhs, altMap_tprod]
      -- Permute columns by `τ c₀ : Perm L` so column `j` corresponds to `φEquiv c₀ j = ⟨c₀ j, ec c₀ (c₀ j) ⟨j, rfl⟩⟩`!
      have hcol : Matrix.det (Matrix.of fun i j : L =>
            (Pi.basis bD).repr (Pi.single (cIdx i) (bD (cIdx i) (idx i).2)) (e j)) =
          ((Equiv.Perm.sign (τ c₀) : ℤ) : S) *
            Matrix.det (Matrix.of fun i j : L =>
              (Pi.basis bD).repr (Pi.single (cIdx i) (bD (cIdx i) (idx i).2)) (φEquiv c₀ j)) := by
        have hsub : (Matrix.of fun i j : L =>
            (Pi.basis bD).repr (Pi.single (cIdx i) (bD (cIdx i) (idx i).2)) (φEquiv c₀ j)) =
          Matrix.submatrix (Matrix.of fun i j : L =>
            (Pi.basis bD).repr (Pi.single (cIdx i) (bD (cIdx i) (idx i).2)) (e j)) id (τ c₀) := by
          ext i j
          simp [Matrix.submatrix_apply, τ]
        rw [hsub, Matrix.det_permute']
        -- Note `(sign τ) * (sign τ) = 1` so moving sign to the other side holds!
        have hsq : ((Equiv.Perm.sign (τ c₀) : ℤ) : S) * ((Equiv.Perm.sign (τ c₀) : ℤ) : S) = 1 := by
          norm_cast
          rw [Int.units_mul_self]
          simp
        rw [← mul_assoc, hsq, one_mul]
      rw [hcol]
      congr 1
      -- Now compute the block-diagonal determinant by `Matrix.det_apply`!
      rw [Matrix.det_apply]
      simp only [Matrix.of_apply]
      simp_rw [Matrix.det_apply, Matrix.of_apply]
      rw [Fintype.prod_sum]
      -- In `∑ σ : Perm L`, a permutation `σ` has nonzero product ONLY if `∀ i, c₀.1 (σ i) = c₀.1 i`!
      let isBlock : Equiv.Perm L → Prop := fun σ => ∀ i : L, c₀.1 (σ i) = c₀.1 i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isBlock]
      have hnot_block :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm L => ¬ isBlock σ),
            Equiv.Perm.sign σ •
              ∏ i : L, (Pi.basis bD).repr (Pi.single (cIdx (σ i)) (bD (cIdx (σ i)) (idx (σ i)).2))
                (φEquiv c₀ i) = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        have hnot := (Finset.mem_filter.mp hσ).2
        simp only [isBlock, not_forall] at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        have hzero_i0 : (Pi.basis bD).repr
            (Pi.single (cIdx (σ i₀)) (bD (cIdx (σ i₀)) (idx (σ i₀)).2)) (φEquiv c₀ i₀) = 0 := by
          rw [show (Pi.single (cIdx (σ i₀)) (bD (cIdx (σ i₀)) (idx (σ i₀)).2) : B) =
            (Pi.basis bD) (idx (σ i₀)) by simp [cIdx]]
          rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
          intro heq
          have h1 := congrArg Sigma.fst heq.symm
          exact hi₀ h1
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_i0, smul_zero]
      rw [hnot_block, add_zero]
      -- Biject `{σ : Perm L | isBlock σ}` with `∀ a : A, Perm {l : L // c₀.1 l = a}`!
      let blockEquiv : (∀ a : A, Equiv.Perm {l : L // c₀.1 l = a}) ≃
          {σ : Equiv.Perm L // isBlock σ} :=
        { toFun := fun g =>
            ⟨{ toFun := fun l => (g (c₀.1 l) ⟨l, rfl⟩).1
               invFun := fun l => ((g (c₀.1 l))⁻¹ ⟨l, rfl⟩).1
               left_inv := fun l => by
                 have hm : c₀.1 (g (c₀.1 l) ⟨l, rfl⟩).1 = c₀.1 l := (g (c₀.1 l) ⟨l, rfl⟩).2
                 have h1 : ∀ (a : A) (ha : a = c₀.1 l) (x : {l' // c₀.1 l' = a})
                     (hx : x.1 = (g (c₀.1 l) ⟨l, rfl⟩).1),
                     ((g a)⁻¹ x).1 = l := by
                   rintro _ rfl x hx
                   have : x = g (c₀.1 l) ⟨l, rfl⟩ := Subtype.ext hx
                   rw [this]; simp
                 exact h1 _ hm ⟨(g (c₀.1 l) ⟨l, rfl⟩).1, rfl⟩ rfl
               right_inv := fun l => by
                 have hm : c₀.1 ((g (c₀.1 l))⁻¹ ⟨l, rfl⟩).1 = c₀.1 l := ((g (c₀.1 l))⁻¹ ⟨l, rfl⟩).2
                 have h1 : ∀ (a : A) (ha : a = c₀.1 l) (x : {l' // c₀.1 l' = a})
                     (hx : x.1 = ((g (c₀.1 l))⁻¹ ⟨l, rfl⟩).1),
                     (g a x).1 = l := by
                   rintro _ rfl x hx
                   have : x = (g (c₀.1 l))⁻¹ ⟨l, rfl⟩ := Subtype.ext hx
                   rw [this]; simp
                 exact h1 _ hm ⟨((g (c₀.1 l))⁻¹ ⟨l, rfl⟩).1, rfl⟩ rfl },
             fun l => (g (c₀.1 l) ⟨l, rfl⟩).2⟩
          invFun := fun ⟨σ, hσ⟩ a =>
            { toFun := fun l => ⟨σ l.1, (hσ l.1).trans l.2⟩
              invFun := fun l => ⟨σ⁻¹ l.1, by
                have := hσ (σ⁻¹ l.1)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
                exact this.symm.trans l.2⟩
              left_inv := fun l => Subtype.ext (by simp)
              right_inv := fun l => Subtype.ext (by simp) }
          left_inv := fun g => by
            funext a; ext ⟨l, hl⟩
            subst hl; rfl
          right_inv := fun ⟨σ, hσ⟩ => by
            apply Subtype.ext; ext l; rfl }
      -- Sign of `blockEquiv g` equals `∏ a, sign (g a)`!
      have hsign_block : ∀ g : ∀ a : A, Equiv.Perm {l : L // c₀.1 l = a},
          Equiv.Perm.sign (blockEquiv g).1 = ∏ a : A, Equiv.Perm.sign (g a) := by
        intro g
        have hrec : ∀ s : Finset A, ∃ σs : Equiv.Perm L,
            (∀ l : L, σs l = if c₀.1 l ∈ s then (g (c₀.1 l) ⟨l, rfl⟩).1 else l) ∧
            Equiv.Perm.sign σs = ∏ a ∈ s, Equiv.Perm.sign (g a) := by
          intro s
          induction s using Finset.induction_on with
          | empty => exact ⟨1, fun l => by simp, by simp⟩
          | insert a t ha ih =>
            obtain ⟨σt, hσt_apply, hσt_sign⟩ := ih
            refine ⟨Equiv.Perm.ofSubtype (g a) * σt, ?_, ?_⟩
            · intro l
              rw [Equiv.Perm.mul_apply, hσt_apply l]
              by_cases hl : c₀.1 l ∈ t
              · rw [ite_eq_left hl, ite_eq_left (Finset.mem_insert_of_mem hl)]
                have hne : c₀.1 (g (c₀.1 l) ⟨l, rfl⟩).1 ≠ a := by
                  rw [(g (c₀.1 l) ⟨l, rfl⟩).2]; exact fun h => ha (h ▸ hl)
                exact Equiv.Perm.ofSubtype_apply_of_not_mem (g a) hne
              · rw [ite_eq_right hl]
                by_cases hla : c₀.1 l = a
                · rw [ite_eq_left (Finset.mem_insert.mpr (Or.inl hla))]
                  subst hla
                  exact Equiv.Perm.ofSubtype_apply_of_mem (g (c₀.1 l)) rfl
                · rw [ite_eq_right (by simp [hla, hl])]
                  exact Equiv.Perm.ofSubtype_apply_of_not_mem (g a) hla
            · rw [map_mul, Equiv.Perm.sign_ofSubtype, hσt_sign, Finset.prod_insert ha]
        obtain ⟨σu, hσu_apply, hσu_sign⟩ := hrec Finset.univ
        have heq : (blockEquiv g).1 = σu := by
          ext l; rw [hσu_apply l, ite_eq_left (Finset.mem_univ _)]; rfl
        rw [heq, hσu_sign]
      -- Now match the two sums via `blockEquiv`!
      rw [Finset.sum_subtype (p := isBlock) (Finset.univ.filter isBlock) (fun _ => by simp)]
      refine Fintype.sum_equiv blockEquiv _ _ fun g => ?_
      rw [hsign_block g]
      -- Match signs and products over `L` vs `Σ a, {l // c₀.1 l = a}`!
      have hsmul_prod : ∏ a : A, Equiv.Perm.sign (g a) •
            ∏ i : {l : L // c₀.1 l = a},
              (bD a).repr ((Pi.single (c₀.1 (g a i).1) (bD (c₀.1 (g a i).1) (idx (g a i).1).2) : B) a) (ec c₀ a i) =
          (∏ a : A, Equiv.Perm.sign (g a)) •
            ∏ a : A, ∏ i : {l : L // c₀.1 l = a},
              (bD a).repr ((Pi.single (c₀.1 (g a i).1) (bD (c₀.1 (g a i).1) (idx (g a i).1).2) : B) a) (ec c₀ a i) := by
        simp only [Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]
        congr 1
        norm_cast
      rw [hsmul_prod]
      congr 1
      -- Reindex `∏ i : L` along `(Σ a : A, {l : L // c₀.1 l = a}) ≃ L`!
      let eL : (Σ a : A, {l : L // c₀.1 l = a}) ≃ L :=
        { toFun := fun ⟨_, l⟩ => l.1
          invFun := fun l => ⟨c₀.1 l, ⟨l, rfl⟩⟩
          left_inv := fun ⟨a, ⟨l, hl⟩⟩ => by subst hl; rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.prod_sigma']
      refine Fintype.prod_equiv eL _ _ fun ⟨a, ⟨l, hl⟩⟩ => ?_
      subst hl
      change (bD (c₀.1 l)).repr
          ((Pi.single (c₀.1 (g (c₀.1 l) ⟨l, rfl⟩).1)
            (bD (c₀.1 (g (c₀.1 l) ⟨l, rfl⟩).1) (idx (g (c₀.1 l) ⟨l, rfl⟩).1).2) : B) (c₀.1 l))
          (ec c₀ (c₀.1 l) ⟨l, rfl⟩) =
        (Pi.basis bD).repr
          (Pi.single (cIdx (g (c₀.1 l) ⟨l, rfl⟩).1)
            (bD (cIdx (g (c₀.1 l) ⟨l, rfl⟩).1) (idx (g (c₀.1 l) ⟨l, rfl⟩).1).2))
          ⟨c₀.1 l, ec c₀ (c₀.1 l) ⟨l, rfl⟩⟩
      have hm : (idx (g (c₀.1 l) ⟨l, rfl⟩).1).1 = c₀.1 l := (g (c₀.1 l) ⟨l, rfl⟩).2
      have hrew : (Pi.single (cIdx (g (c₀.1 l) ⟨l, rfl⟩).1)
            (bD (cIdx (g (c₀.1 l) ⟨l, rfl⟩).1) (idx (g (c₀.1 l) ⟨l, rfl⟩).1).2) : B) =
          (Pi.basis bD) (idx (g (c₀.1 l) ⟨l, rfl⟩).1) := by simp [cIdx]
      rw [hrew, Module.Basis.repr_self]
      generalize idx (g (c₀.1 l) ⟨l, rfl⟩).1 = q at hm ⊢
      rcases q with ⟨a', k'⟩
      dsimp only at hm
      subst hm
      rw [Pi.basis_apply, Pi.single_eq_same, Module.Basis.repr_self]
      by_cases hk : k' = ec c₀ (c₀.1 l) ⟨l, rfl⟩ <;> simp [hk]
    · -- Unbalanced case: BOTH sides vanish!
      have hlhs0 : φ (PiTensorProduct.tprod S (fun l =>
          (Pi.single (cIdx l) (bD (cIdx l) (idx l).2) : B))) = 0 := by
        funext c
        change φc c (PiTensorProduct.tprod S (fun l =>
            (Pi.single (cIdx l) (bD (cIdx l) (idx l).2) : B))) = 0
        have hne : c.1 ≠ cIdx := fun heq => hbal (heq ▸ c.2)
        have hex : ∃ l₀ : L, c.1 l₀ ≠ cIdx l₀ := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨l₀, hl₀⟩ := hex
        rw [show φc c = disjointCompMap D κ bD ec c from rfl, disjointCompMap_tprod]
        apply MultilinearMap.map_coord_zero _ (c.1 l₀)
        have ht0 : PiTensorProduct.tprod S (fun l : {l : L // c.1 l = c.1 l₀} =>
            (Pi.single (cIdx l.1) (bD (cIdx l.1) (idx l.1).2) : B) (c.1 l₀)) = 0 := by
          apply MultilinearMap.map_coord_zero _ ⟨l₀, rfl⟩
          exact Pi.single_eq_of_ne hl₀ _
        rw [ht0, map_zero]
      rw [hlhs0, map_zero, altMap_tprod, Matrix.det_apply]
      simp only [Matrix.of_apply]
      symm
      refine Finset.sum_eq_zero fun σ _ => ?_
      -- Show `∃ i₀ : L, cIdx (σ i₀) ≠ (e i₀).1` (otherwise `σ` would force `cIdx` balanced!).
      have hex : ∃ i₀ : L, cIdx (σ i₀) ≠ (e i₀).1 := by
        by_contra hall; push Not at hall
        apply hbal
        intro a
        let eA : {l : L // cIdx l = a} ≃ κ a :=
          { toFun := fun ⟨l, hl⟩ =>
              have h1 : (e (σ⁻¹ l)).1 = a := by
                have := hall (σ⁻¹ l)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
                exact this.symm.trans hl
              h1 ▸ (e (σ⁻¹ l)).2
            invFun := fun k => ⟨σ (e.symm ⟨a, k⟩), by rw [hall]; simp⟩
            left_inv := fun ⟨l, hl⟩ => Subtype.ext (by
              dsimp only
              have h1 : (e (σ⁻¹ l)).1 = a := by
                have := hall (σ⁻¹ l)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
                exact this.symm.trans hl
              have hsig : (⟨a, h1 ▸ (e (σ⁻¹ l)).2⟩ : Σ a : A, κ a) = e (σ⁻¹ l) :=
                Sigma.ext h1.symm (by cases h1; rfl)
              rw [hsig, Equiv.symm_apply_apply]
              simp)
            right_inv := fun k => by
              dsimp only
              have htr : ∀ (z : Σ a : A, κ a) (hz : z = ⟨a, k⟩) (h1 : z.1 = a),
                  h1 ▸ z.2 = k := by
                rintro _ rfl _; rfl
              exact htr (e (σ⁻¹ (σ (e.symm ⟨a, k⟩)))) (by simp) _ }
        exact Fintype.card_congr eA
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero_i0 : (Pi.basis bD).repr
          (Pi.single (cIdx (σ i₀)) (bD (cIdx (σ i₀)) (idx (σ i₀)).2)) (e i₀) = 0 := by
        rw [show (Pi.single (cIdx (σ i₀)) (bD (cIdx (σ i₀)) (idx (σ i₀)).2) : B) =
          (Pi.basis bD) (idx (σ i₀)) by simp [cIdx]]
        rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro heq
        exact hi₀ (congrArg Sigma.fst heq.symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_i0, smul_zero]
  exact procesiQuotEquivOfPerfect (S := S) (B := B) (P := Ptot)
    (Pi.basis bD) e αtot hp_tot φ hsurj 1 hcompat

@[simp] lemma procesiQuot_disjoint_splitting_mk_tprod {S A L : Type*} [CommRing S]
    [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
    (D : A → Type*) [∀ a, CommRing (D a)] [∀ a, Algebra S (D a)]
    (κ : A → Type*) [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (bD : ∀ a : A, Module.Basis (κ a) S (D a))
    (e : L ≃ Σ a : A, κ a)
    (ec : ∀ (c : BalancedAlloc L κ) (a : A), {l : L // c.1 l = a} ≃ κ a)
    (hp : ∀ (c : BalancedAlloc L κ) (a : A),
      HasPerfectPairing S (ProcesiQuot S (D a) {l : L // c.1 l = a} (bD a) (ec c a))
        (procesiAlt (bD a) (ec c a)))
    (x : L → ∀ a : A, D a) (c : BalancedAlloc L κ) :
    procesiQuot_disjoint_splitting D κ bD e ec hp
        (procesiMk (Pi.basis bD) e (PiTensorProduct.tprod S x)) c =
      PiTensorProduct.tprod S (fun a : A =>
        procesiMk (bD a) (ec c a) (PiTensorProduct.tprod S (fun l : {l : L // c.1 l = a} => x l.1 a))) := by
  exact disjointCompMap_tprod D κ bD ec c x

/-! ## Section 5: Unconditional `t`-Degree Bound from Basis `t`-Degrees -/

/-- If `B` carries an `ℕ`-grading (`t`-grading) via `tDeg : ι → ℕ` on a basis `b : Basis ι S B`
such that multiplication adds `t`-degrees (`b i * b j` is a linear combination of basis elements
of `t`-degree `tDeg i + tDeg j`), then every pure basis tensor `tprod S (fun l => b (f l))` of
total `t`-degree `∑ l, tDeg (f l) > ∑ i, tDeg i` lies in `altRadical b e`!
In particular, `ProcesiQuot S B L b e` vanishes in `t`-degrees `> ∑ i, tDeg i`. -/
theorem tprod_mem_altRadical_of_tDeg_gt {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι)
    (tDeg : ι → ℕ)
    (hmul_deg : ∀ i j k : ι, b.repr (b i * b j) k ≠ 0 → tDeg k = tDeg i + tDeg j)
    (f : L → ι) (hgt : ∑ i : ι, tDeg i < ∑ l : L, tDeg (f l)) :
    PiTensorProduct.tprod S (fun l => b (f l)) ∈ altRadical b e := by
  rw [mem_altRadical_iff]
  intro y
  let bT := _root_.Basis.piTensorProduct (fun _ : L => b)
  rw [← bT.sum_repr y, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [mul_smul_comm, map_smul, _root_.Basis.piTensorProduct_apply,
    PiTensorProduct.tprod_mul_tprod, altMap_tprod, Matrix.det_apply]
  simp only [Matrix.of_apply, Pi.mul_apply]
  -- Every permutation `σ : Perm L` contributes `∏ l, b.repr (b (f l) * b (g l)) (e (σ l))`.
  -- If all factors were nonzero, summing `tDeg (e (σ l)) = tDeg (f l) + tDeg (g l)` over `l`
  -- would give `∑ i, tDeg i = ∑ l, tDeg (f l) + ∑ l, tDeg (g l) ≥ ∑ l, tDeg (f l) > ∑ i, tDeg i`!
  have hdet0 : ∑ σ : Equiv.Perm L, Equiv.Perm.sign σ •
      ∏ l : L, b.repr (b (f (σ l)) * b (g (σ l))) (e l) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hall : ∀ l : L, b.repr (b (f (σ l)) * b (g (σ l))) (e l) ≠ 0
    · exfalso
      have hsum_eq : ∑ l : L, tDeg (e l) = ∑ l : L, (tDeg (f (σ l)) + tDeg (g (σ l))) :=
        Finset.sum_congr rfl fun l _ => hmul_deg _ _ _ (hall l)
      have hlhs : ∑ l : L, tDeg (e l) = ∑ i : ι, tDeg i :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      have hrf : ∑ l : L, tDeg (f (σ l)) = ∑ l : L, tDeg (f l) :=
        Fintype.sum_equiv σ _ _ (fun _ => rfl)
      rw [hlhs, Finset.sum_add_distrib, hrf] at hsum_eq
      omega
    · push Not at hall
      obtain ⟨l₀, hl₀⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ l₀) hl₀, smul_zero]
  rw [hdet0, smul_zero]

end Dolega
