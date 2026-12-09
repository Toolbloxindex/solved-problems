import Dolega.CollisionInclusions
import Dolega.ChainComplex
import Dolega.DepthAcyclicity
import Dolega.SymmetricFunctions

/-!
# Main Theorem (Theorem 1), Dołęga's Conjecture 1.6 (Corollary 2), and Consequences (Remark 1)

This module proves the headline results of `paper.tex` for ALL orders `r ≥ 1` and ALL tuples of
integer partitions `lam : Fin r → IntPartition`:

1. **Theorem 1 (`thm:main`, `theorem_1_main`)**: Given `H : HaimanProcesiBundle H_tilde`, for every
   `r ≥ 1` and `lam : Fin r → IntPartition` with `n = ∑ i, (lam i).size`, there exists a
   finite-dimensional bigraded `S_n`-representation `M` concentrated in `t`-degrees
   `0 ≤ deg_t ≤ ∑ i, (lam i).nStat` whose bigraded Frobenius characteristic satisfies
   `Frob_{q,t}(M) = (q - 1)^{-(r - 1)} ∑_{π ∈ Π_r} μ(π, ⊤) ∏_{B ∈ π} H̃_{λ_B}`.
2. **Corollary 2 (`cor:conj`, `corollary_2_dolega_conjecture_1_6`, Dołęga Conjecture 1.6)**:
   For every `r ≥ 1`, `lam : Fin r → IntPartition`, and `ν ⊢ n`, the unique plethystic Schur
   coefficient `K^{(q,t)}_{ν; λ_1, …, λ_r}` of the normalized integral-form Macdonald cumulant
   belongs to `ℤ_{≥ 0}[q, t]`.
3. **Remark 1 (`rem:consequences`)**:
   - `remark_1_strong_factorization`: `(q - 1)^{r - 1}` divides the unnormalized integral-form
     Macdonald cumulant in `ℤ[q, t][s_ν[X(1 - t)]]` (`[Dol17]`, Theorems 1.3 & 1.5).
   - `remark_1_equal_inputs_Sr_Sn_action`: when `lam = fun _ => α`, the canonical `S_r`-action
     permuting `z_1, …, z_r` and partition blocks commutes with `ι_{τ, π}` and `S_n`, equipping `M`
     with a canonical bigraded `S_r × S_n`-representation structure.
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

/-! ## Section 1: Module Transport Along `BaseRing r ≃ₐ[ℂ] PolyBase (r - 1)` -/

/-- Wrapper transporting an `R`-module `M` (with `ℂ`-scalar tower) along a `ℂ`-algebra isomorphism
`e : R ≃ₐ[ℂ] S`, avoiding any `Module` typeclass diamonds between `R` and `S`. -/
structure Transported {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (e : R ≃ₐ[ℂ] S) (M : Type*) where
  val : M

namespace Transported

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  {e : R ≃ₐ[ℂ] S}

instance instAddCommMonoid {M : Type*} [AddCommMonoid M] : AddCommMonoid (Transported e M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  nsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg mk (zero_add x.val)
  add_zero x := congrArg mk (add_zero x.val)
  nsmul_zero x := congrArg mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg mk (succ_nsmul x.val n)
  add_comm x y := congrArg mk (add_comm x.val y.val)

instance instAddCommGroup {M : Type*} [AddCommGroup M] : AddCommGroup (Transported e M) where
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg mk (by
    change (n.succ : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := congrArg mk (by
    change Int.negSucc n • x.val = -((n.succ : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := congrArg mk (neg_add_cancel x.val)

instance instModuleC {M : Type*} [AddCommMonoid M] [Module ℂ M] :
    Module ℂ (Transported e M) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg mk (one_smul ℂ x.val)
  mul_smul c₁ c₂ x := congrArg mk (mul_smul c₁ c₂ x.val)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c x y := congrArg mk (smul_add c x.val y.val)
  add_smul c₁ c₂ x := congrArg mk (add_smul c₁ c₂ x.val)
  zero_smul x := congrArg mk (zero_smul ℂ x.val)

instance instModuleS {M : Type*} [AddCommMonoid M] [Module R M] :
    Module S (Transported e M) where
  smul s x := ⟨e.symm s • x.val⟩
  one_smul x := congrArg mk (by rw [map_one, one_smul])
  mul_smul s₁ s₂ x := congrArg mk (by
    change e.symm (s₁ * s₂) • x.val = e.symm s₁ • (e.symm s₂ • x.val)
    rw [map_mul, mul_smul])
  smul_zero s := congrArg mk (smul_zero _)
  smul_add s x y := congrArg mk (smul_add _ x.val y.val)
  add_smul s₁ s₂ x := congrArg mk (by
    change e.symm (s₁ + s₂) • x.val = e.symm s₁ • x.val + e.symm s₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := congrArg mk (by rw [map_zero, zero_smul])

instance instIsScalarTower {M : Type*} [AddCommMonoid M] [Module ℂ M] [Module R M]
    [IsScalarTower ℂ R M] : IsScalarTower ℂ S (Transported e M) where
  smul_assoc c s x := congrArg mk (by
    change e.symm (c • s) • x.val = c • (e.symm s • x.val)
    rw [map_smul, smul_assoc])

@[simp] lemma val_add {M : Type*} [AddCommGroup M] (x y : Transported e M) :
    (x + y).val = x.val + y.val := rfl

@[simp] lemma val_zero {M : Type*} [AddCommGroup M] :
    (0 : Transported e M).val = 0 := rfl

@[simp] lemma val_neg {M : Type*} [AddCommGroup M] (x : Transported e M) :
    (-x).val = -x.val := rfl

@[simp] lemma val_sub {M : Type*} [AddCommGroup M] (x y : Transported e M) :
    (x - y).val = x.val - y.val := rfl

@[simp] lemma val_smulS {M : Type*} [AddCommGroup M] [Module R M] (s : S) (x : Transported e M) :
    (s • x).val = e.symm s • x.val := rfl

@[simp] lemma val_smulC {M : Type*} [AddCommGroup M] [Module ℂ M] (c : ℂ) (x : Transported e M) :
    (c • x).val = c • x.val := rfl

/-- Transport an `R`-linear map `f : M →ₗ[R] N` to an `S`-linear map `Transported e M →ₗ[S] Transported e N`. -/
def map {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : Transported e M →ₗ[S] Transported e N where
  toFun x := ⟨f x.val⟩
  map_add' x y := congrArg mk (f.map_add x.val y.val)
  map_smul' s x := congrArg mk (f.map_smul (e.symm s) x.val)

@[simp] lemma map_apply {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : Transported e M) : (map (e := e) f x).val = f x.val := rfl

/-- Underlying `ℂ`-linear equivalence `M ≃ₗ[ℂ] Transported e M`. -/
def equivC (e : R ≃ₐ[ℂ] S) (M : Type*) [AddCommGroup M] [Module ℂ M] :
    M ≃ₗ[ℂ] Transported e M where
  toFun := mk
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transport an `R`-basis of `M` to an `S`-basis of `Transported e M`. -/
noncomputable def basis {ι M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) : Module.Basis ι S (Transported e M) :=
  Module.Basis.ofRepr
    { toFun := fun x => (b.repr x.val).mapRange e.toRingHom (map_zero e)
      invFun := fun f => ⟨b.repr.symm (f.mapRange e.symm.toRingHom (map_zero e.symm))⟩
      left_inv := fun ⟨x⟩ => congrArg mk (by
        have h : ((b.repr x).mapRange e.toRingHom (map_zero e)).mapRange e.symm.toRingHom (map_zero e.symm) =
            b.repr x := by
          ext i
          simp [Finsupp.mapRange_apply]
        rw [h, b.repr.symm_apply_apply])
      right_inv := fun f => by
        ext i
        simp [Finsupp.mapRange_apply]
      map_add' := fun x y => by
        ext i
        simp [Finsupp.mapRange_apply]
      map_smul' := fun s x => by
        ext i
        simp [Finsupp.mapRange_apply] }

lemma free {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] :
    Module.Free S (Transported e M) :=
  Module.Free.of_basis (basis (e := e) (Module.Free.chooseBasis R M))

lemma finite {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite S (Transported e M) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := R) (M := M)
  refine Module.Finite.of_surjective
    ({ toFun := fun c : Fin n → S => ∑ i : Fin n, c i • (⟨f i⟩ : Transported e M)
       map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun s c => by
         simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] } :
      (Fin n → S) →ₗ[S] Transported e M) ?_
  rintro ⟨x⟩
  have hx : x ∈ Submodule.span R (Set.range f) := by rw [hf]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun i => e (c i), ?_⟩
  apply congrArg mk
  change (∑ i : Fin n, (e (c i) • (⟨f i⟩ : Transported e M))).val = c.sum fun i a => a • f i
  rw [Finsupp.sum_fintype c (fun i a => a • f i) (fun i => zero_smul R (f i))]
  have hval : ∀ (s : Finset (Fin n)) (g : Fin n → Transported e M),
      (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := fun s g => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]
  rw [hval]
  refine Finset.sum_congr rfl fun i _ => ?_
  change e.symm (e (c i)) • f i = c i • f i
  rw [e.symm_apply_apply]

end Transported

/-! ## Section 2: Procesi Partition-Chain Complex, Bigrading, and Depth Acyclicity (`r ≥ 2`) -/

/-- Polymorphic bridge converting an `R`-algebra map between dependent products of
`PiTensorProduct` quotient algebras `A k i ⧸ P k i` into an `R`-linear map using the canonical
`Pi.addCommGroup` / `Pi.module` (`Submodule.Quotient.addCommMonoid`) instances that match
`PartAlg` and `partAlgBigrading` syntactically. -/
private def algHomToPiLin {R : Type*} [CommRing R] {I J K L : Type*}
    {A : K → I → Type*} [∀ k i, CommRing (A k i)] [∀ k i, Algebra R (A k i)]
    (P : ∀ k i, Ideal (A k i))
    {C : L → J → Type*} [∀ l j, CommRing (C l j)] [∀ l j, Algebra R (C l j)]
    (Q : ∀ l j, Ideal (C l j))
    (f : ((k : K) → ⨂[R] i, A k i ⧸ P k i) →ₐ[R] ((l : L) → ⨂[R] j, C l j ⧸ Q l j)) :
    @LinearMap R R _ _ (RingHom.id R)
      ((k : K) → ⨂[R] i, A k i ⧸ P k i) ((l : L) → ⨂[R] j, C l j ⧸ Q l j)
      (@AddCommGroup.toAddCommMonoid _ (@Pi.addCommGroup _ _ (fun _ => PiTensorProduct.instAddCommGroup)))
      (@AddCommGroup.toAddCommMonoid _ (@Pi.addCommGroup _ _ (fun _ => PiTensorProduct.instAddCommGroup)))
      (@Pi.module _ _ R _ _ (fun _ => PiTensorProduct.instModule))
      (@Pi.module _ _ R _ _ (fun _ => PiTensorProduct.instModule)) where
  toFun := f
  map_add' x y := f.map_add x y
  map_smul' a x := map_smul f a x

/-- Polymorphic bridge converting an `R`-algebra map between dependent products of
`PiTensorProduct` quotient algebras (with `[Algebra ℂ R]`) into a `ℂ`-linear map using the
`Pi.addCommGroup` / `PiTensorProduct.module'` instances matching `partAlgBigrading`. -/
private def algHomToPiLinC {R : Type*} [CommRing R] [Algebra ℂ R] {I J K L : Type*}
    {A : K → I → Type*} [∀ k i, CommRing (A k i)] [∀ k i, Algebra R (A k i)]
    (P : ∀ k i, Ideal (A k i))
    {C : L → J → Type*} [∀ l j, CommRing (C l j)] [∀ l j, Algebra R (C l j)]
    (Q : ∀ l j, Ideal (C l j))
    (f : ((k : K) → ⨂[R] i, A k i ⧸ P k i) →ₐ[R] ((l : L) → ⨂[R] j, C l j ⧸ Q l j)) :
    @LinearMap ℂ ℂ _ _ (RingHom.id ℂ)
      ((k : K) → ⨂[R] i, A k i ⧸ P k i) ((l : L) → ⨂[R] j, C l j ⧸ Q l j)
      (@AddCommGroup.toAddCommMonoid _ (@Pi.addCommGroup _ _ (fun _ => PiTensorProduct.instAddCommGroup)))
      (@AddCommGroup.toAddCommMonoid _ (@Pi.addCommGroup _ _ (fun _ => PiTensorProduct.instAddCommGroup)))
      (@Pi.module _ _ ℂ _ _ (fun _ => PiTensorProduct.module'))
      (@Pi.module _ _ ℂ _ _ (fun _ => PiTensorProduct.module')) where
  toFun := f
  map_add' x y := (algHomToPiLin P Q f).map_add' x y
  map_smul' c x := by
    let _ : ∀ k, AddCommGroup (⨂[R] i, A k i ⧸ P k i) := fun _ => PiTensorProduct.instAddCommGroup
    let _ : ∀ l, AddCommGroup (⨂[R] j, C l j ⧸ Q l j) := fun _ => PiTensorProduct.instAddCommGroup
    let _ : ∀ k, Module R (⨂[R] i, A k i ⧸ P k i) := fun _ => PiTensorProduct.instModule
    let _ : ∀ l, Module R (⨂[R] j, C l j ⧸ Q l j) := fun _ => PiTensorProduct.instModule
    let _ : ∀ k, Module ℂ (⨂[R] i, A k i ⧸ P k i) := fun _ => PiTensorProduct.module'
    let _ : ∀ l, Module ℂ (⨂[R] j, C l j ⧸ Q l j) := fun _ => PiTensorProduct.module'
    let _ : ∀ k, IsScalarTower ℂ R (⨂[R] i, A k i ⧸ P k i) := fun _ => PiTensorProduct.isScalarTower'
    let _ : ∀ l, IsScalarTower ℂ R (⨂[R] j, C l j ⧸ Q l j) := fun _ => PiTensorProduct.isScalarTower'
    exact LinearMap.map_smul_of_tower (algHomToPiLin P Q f) c x

/-- Polymorphic constructor for a `PartDiagram` whose objects are dependent products of
`PiTensorProduct` quotient algebras and whose maps come from `AlgHom`s. -/
private def mkPiTensorPartDiagram {R : Type*} [CommRing R] {r : ℕ}
    (K : SetPart r → Type*) (I : SetPart r → Type*)
    (A : ∀ π, K π → I π → Type*)
    [∀ π k i, CommRing (A π k i)] [∀ π k i, Algebra R (A π k i)]
    (P : ∀ π k i, Ideal (A π k i))
    (f : ∀ {τ π : SetPart r}, π ≤ τ →
      ((k : K τ) → ⨂[R] i, A τ k i ⧸ P τ k i) →ₐ[R] ((l : K π) → ⨂[R] j, A π l j ⧸ P π l j))
    (hid : ∀ π x, f (le_refl π) x = x)
    (hcomp : ∀ {ρ π τ : SetPart r} (h1 : ρ ≤ π) (h2 : π ≤ τ) x,
      f h1 (f h2 x) = f (h1.trans h2) x) :
    PartDiagram R r where
  obj π := (k : K π) → ⨂[R] i, A π k i ⧸ P π k i
  objAG _ := @Pi.addCommGroup _ _ (fun _ => PiTensorProduct.instAddCommGroup)
  objMod _ := @Pi.module _ _ R _ _ (fun _ => PiTensorProduct.instModule)
  map hle := algHomToPiLin (P _) (P _) (f hle)
  map_id π := LinearMap.ext fun x => hid π x
  map_comp h1 h2 := LinearMap.ext fun x => hcomp h1 h2 x

private lemma mkPiTensorPartDiagram_map_apply {R : Type*} [CommRing R] {r : ℕ}
    (K : SetPart r → Type*) (I : SetPart r → Type*)
    (A : ∀ π, K π → I π → Type*)
    [∀ π k i, CommRing (A π k i)] [∀ π k i, Algebra R (A π k i)]
    (P : ∀ π k i, Ideal (A π k i))
    (f : ∀ {τ π : SetPart r}, π ≤ τ →
      ((k : K τ) → ⨂[R] i, A τ k i ⧸ P τ k i) →ₐ[R] ((l : K π) → ⨂[R] j, A π l j ⧸ P π l j))
    (hid : ∀ π x, f (le_refl π) x = x)
    (hcomp : ∀ {ρ π τ : SetPart r} (h1 : ρ ≤ π) (h2 : π ≤ τ) x,
      f h1 (f h2 x) = f (h1.trans h2) x)
    {τ π : SetPart r} (hle : π ≤ τ) (x : (k : K τ) → ⨂[R] i, A τ k i ⧸ P τ k i) :
    (mkPiTensorPartDiagram K I A P f hid hcomp).map hle x = f hle x := rfl

noncomputable instance instModuleCPosetCochain {R : Type*} [CommRing R] {P : Type} [PartialOrder P]
    (D : PosetDiagram R P) [instC_top : Module ℂ D.topObj] [∀ π, Module ℂ (D.obj π)] :
    ∀ k : ℕ, Module ℂ (D.cochainSpace k)
  | 0 => instC_top
  | _ + 1 => Pi.module _ _ _

noncomputable instance instIsScalarTowerPosetCochain {R : Type*} [CommRing R] [Algebra ℂ R]
    {P : Type} [PartialOrder P] (D : PosetDiagram R P)
    [Module ℂ D.topObj] [instT_top : IsScalarTower ℂ R D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ R (D.obj π)] :
    ∀ k : ℕ, IsScalarTower ℂ R (D.cochainSpace k)
  | 0 => instT_top
  | _ + 1 => Pi.isScalarTower

@[instance_reducible]
private def mkPiTensorModC {R : Type*} [CommRing R] [Algebra ℂ R] {r : ℕ}
    (K : SetPart r → Type*) (I : SetPart r → Type*)
    (A : ∀ π, K π → I π → Type*)
    [∀ π k i, CommRing (A π k i)] [∀ π k i, Algebra R (A π k i)]
    (P : ∀ π k i, Ideal (A π k i))
    (π : SetPart r) :
    @Module ℂ ((k : K π) → ⨂[R] i, A π k i ⧸ P π k i) _
      (@Pi.addCommGroup _ _ (fun _ => PiTensorProduct.instAddCommGroup)).toAddCommMonoid :=
  @Pi.module _ _ ℂ _ _ (fun _ => PiTensorProduct.module')

private def mkPiTensorCochainEndoC {R : Type*} [CommRing R] [Algebra ℂ R] {r : ℕ}
    (K : SetPart r → Type*) (I : SetPart r → Type*)
    (A : ∀ π, K π → I π → Type*)
    [∀ π k i, CommRing (A π k i)] [∀ π k i, Algebra R (A π k i)]
    (P : ∀ π k i, Ideal (A π k i))
    (f : ∀ {τ π : SetPart r}, π ≤ τ →
      ((k : K τ) → ⨂[R] i, A τ k i ⧸ P τ k i) →ₐ[R] ((l : K π) → ⨂[R] j, A π l j ⧸ P π l j))
    (hid : ∀ π x, f (le_refl π) x = x)
    (hcomp : ∀ {ρ π τ : SetPart r} (h1 : ρ ≤ π) (h2 : π ≤ τ) x,
      f h1 (f h2 x) = f (h1.trans h2) x)
    (g : ∀ π, ((k : K π) → ⨂[R] i, A π k i ⧸ P π k i) →ₐ[R] ((k : K π) → ⨂[R] i, A π k i ⧸ P π k i)) :
    ∀ k : ℕ,
      let D := (mkPiTensorPartDiagram K I A P f hid hcomp).toPosetDiagram
      @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) (D.cochainSpace k) (D.cochainSpace k)
        (instAddCommGroupCochainSpace D k).toAddCommMonoid
        (instAddCommGroupCochainSpace D k).toAddCommMonoid
        (@instModuleCPosetCochain R _ _ _ D (mkPiTensorModC (R := R) K I A P ⊤)
          (fun π => mkPiTensorModC (R := R) K I A P π.1) k)
        (@instModuleCPosetCochain R _ _ _ D (mkPiTensorModC (R := R) K I A P ⊤)
          (fun π => mkPiTensorModC (R := R) K I A P π.1) k)
  | 0 => algHomToPiLinC (P ⊤) (P ⊤) (g ⊤)
  | k + 1 =>
    let D := (mkPiTensorPartDiagram K I A P f hid hcomp).toPosetDiagram
    @LinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ) (D.cochainSpace (k + 1)) (D.cochainSpace (k + 1))
      (instAddCommGroupCochainSpace D (k + 1)).toAddCommMonoid
      (instAddCommGroupCochainSpace D (k + 1)).toAddCommMonoid
      (@instModuleCPosetCochain R _ _ _ D (mkPiTensorModC (R := R) K I A P ⊤)
        (fun π => mkPiTensorModC (R := R) K I A P π.1) (k + 1))
      (@instModuleCPosetCochain R _ _ _ D (mkPiTensorModC (R := R) K I A P ⊤)
        (fun π => mkPiTensorModC (R := R) K I A P π.1) (k + 1))
      { toFun := fun x c => algHomToPiLinC (P (c.1 0).1) (P (c.1 0).1) (g (c.1 0).1) (x c)
        map_add' := fun x₁ x₂ => funext fun c =>
          (algHomToPiLinC (P (c.1 0).1) (P (c.1 0).1) (g (c.1 0).1)).map_add (x₁ c) (x₂ c) }
      (fun s x => funext fun c =>
        (algHomToPiLinC (P (c.1 0).1) (P (c.1 0).1) (g (c.1 0).1)).map_smul s (x c))

private lemma mkPiTensorCochainEndoC_diff {R : Type*} [CommRing R] [Algebra ℂ R] {r : ℕ}
    (K : SetPart r → Type*) (I : SetPart r → Type*)
    (A : ∀ π, K π → I π → Type*)
    [∀ π k i, CommRing (A π k i)] [∀ π k i, Algebra R (A π k i)]
    (P : ∀ π k i, Ideal (A π k i))
    (f : ∀ {τ π : SetPart r}, π ≤ τ →
      ((k : K τ) → ⨂[R] i, A τ k i ⧸ P τ k i) →ₐ[R] ((l : K π) → ⨂[R] j, A π l j ⧸ P π l j))
    (hid : ∀ π x, f (le_refl π) x = x)
    (hcomp : ∀ {ρ π τ : SetPart r} (h1 : ρ ≤ π) (h2 : π ≤ τ) x,
      f h1 (f h2 x) = f (h1.trans h2) x)
    (g : ∀ π, ((k : K π) → ⨂[R] i, A π k i ⧸ P π k i) →ₐ[R] ((k : K π) → ⨂[R] i, A π k i ⧸ P π k i))
    (hcomm : ∀ {π τ : SetPart r} (hle : π ≤ τ) (x : (k : K τ) → ⨂[R] i, A τ k i ⧸ P τ k i),
      f hle (g τ x) = g π (f hle x)) :
    ∀ (k : ℕ) (x : (mkPiTensorPartDiagram K I A P f hid hcomp).toPosetDiagram.cochainSpace k),
      (mkPiTensorPartDiagram K I A P f hid hcomp).toPosetDiagram.diff k
          (mkPiTensorCochainEndoC K I A P f hid hcomp g k x) =
        mkPiTensorCochainEndoC K I A P f hid hcomp g (k + 1)
          ((mkPiTensorPartDiagram K I A P f hid hcomp).toPosetDiagram.diff k x)
  | 0, x => funext fun c => hcomm (le_top : (c.1 0).1 ≤ ⊤) x
  | k + 1, x => funext fun c => by
    let G := algHomToPiLin (P (c.1 0).1) (P (c.1 0).1) (g (c.1 0).1)
    change ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) •
        f (strictChain_zero_le_face c j) (g ((strictFace c j).1 0).1 (x (strictFace c j))) =
      G (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) •
        f (strictChain_zero_le_face c j) (x (strictFace c j)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    exact congrArg (fun v => ((-1 : ℤ) ^ j.1) • v)
      (hcomm (strictChain_zero_le_face c j) (x (strictFace c j)))

private lemma mkPiTensorCochainEndoC_apply_zero {R : Type*} [CommRing R] [Algebra ℂ R] {r : ℕ}
    (K : SetPart r → Type*) (I : SetPart r → Type*)
    (A : ∀ π, K π → I π → Type*)
    [∀ π k i, CommRing (A π k i)] [∀ π k i, Algebra R (A π k i)]
    (P : ∀ π k i, Ideal (A π k i))
    (f : ∀ {τ π : SetPart r}, π ≤ τ →
      ((k : K τ) → ⨂[R] i, A τ k i ⧸ P τ k i) →ₐ[R] ((l : K π) → ⨂[R] j, A π l j ⧸ P π l j))
    (hid : ∀ π x, f (le_refl π) x = x)
    (hcomp : ∀ {ρ π τ : SetPart r} (h1 : ρ ≤ π) (h2 : π ≤ τ) x,
      f h1 (f h2 x) = f (h1.trans h2) x)
    (g : ∀ π, ((k : K π) → ⨂[R] i, A π k i ⧸ P π k i) →ₐ[R] ((k : K π) → ⨂[R] i, A π k i ⧸ P π k i))
    (x : (mkPiTensorPartDiagram K I A P f hid hcomp).toPosetDiagram.cochainSpace 0) :
    mkPiTensorCochainEndoC K I A P f hid hcomp g 0 x = g ⊤ x := rfl

private lemma mkPiTensorCochainEndoC_apply_succ {R : Type*} [CommRing R] [Algebra ℂ R] {r : ℕ}
    (K : SetPart r → Type*) (I : SetPart r → Type*)
    (A : ∀ π, K π → I π → Type*)
    [∀ π k i, CommRing (A π k i)] [∀ π k i, Algebra R (A π k i)]
    (P : ∀ π k i, Ideal (A π k i))
    (f : ∀ {τ π : SetPart r}, π ≤ τ →
      ((k : K τ) → ⨂[R] i, A τ k i ⧸ P τ k i) →ₐ[R] ((l : K π) → ⨂[R] j, A π l j ⧸ P π l j))
    (hid : ∀ π x, f (le_refl π) x = x)
    (hcomp : ∀ {ρ π τ : SetPart r} (h1 : ρ ≤ π) (h2 : π ≤ τ) x,
      f h1 (f h2 x) = f (h1.trans h2) x)
    (g : ∀ π, ((k : K π) → ⨂[R] i, A π k i ⧸ P π k i) →ₐ[R] ((k : K π) → ⨂[R] i, A π k i ⧸ P π k i))
    (k : ℕ) (x : (mkPiTensorPartDiagram K I A P f hid hcomp).toPosetDiagram.cochainSpace (k + 1))
    (c : StrictChainP (ProperSetPart r) k) :
    mkPiTensorCochainEndoC K I A P f hid hcomp g (k + 1) x c = g (c.1 0).1 (x c) := rfl

/-- The contravariant diagram `π ↦ PartAlg hr lam π` of `BaseRing r`-modules (`PartDiagram`). -/
noncomputable def procesiPartDiagram {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) : PartDiagram (BaseRing r) r :=
  mkPiTensorPartDiagram
    (fun π => LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (fun π => π.parts)
    (fun _ L B => TensorPow (BaseRing r) (BlockTautAlg lam B.1) (L.1 B))
    (fun π L B => altRadical (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (fun hle => partAlgIncl H hr lam hle)
    (fun π x => partAlgIncl_id H hr lam π x)
    (fun h1 h2 x => partAlgIncl_comp H hr lam h1 h2 x)

lemma procesiPartDiagram_map_apply {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    {τ π : SetPart r} (hle : π ≤ τ) (x : PartAlg hr lam τ) :
    (procesiPartDiagram H hr lam).map hle x = partAlgIncl H hr lam hle x :=
  mkPiTensorPartDiagram_map_apply
    (fun π => LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (fun π => π.parts)
    (fun _ L B => TensorPow (BaseRing r) (BlockTautAlg lam B.1) (L.1 B))
    (fun π L B => altRadical (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (fun hle' => partAlgIncl H hr lam hle')
    (fun π' x' => partAlgIncl_id H hr lam π' x')
    (fun h1 h2 x' => partAlgIncl_comp H hr lam h1 h2 x') hle x

/-- `ℂ`-module and scalar-tower instances on objects and cochain spaces of `procesiPartDiagram`. -/
noncomputable instance instModuleCProcesiObj {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : ProperSetPart r) :
    Module ℂ ((procesiPartDiagram H hr lam).toPosetDiagram.obj π) :=
  mkPiTensorModC (R := BaseRing r)
    (fun π => LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (fun π => π.parts)
    (fun _ L B => TensorPow (BaseRing r) (BlockTautAlg lam B.1) (L.1 B))
    (fun π L B => altRadical (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) π.1

noncomputable instance instIsScalarTowerProcesiObj {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : ProperSetPart r) :
    IsScalarTower ℂ (BaseRing r) ((procesiPartDiagram H hr lam).toPosetDiagram.obj π) :=
  @Pi.isScalarTower _ _ _ _ _ _ _ (fun _ => PiTensorProduct.isScalarTower')

noncomputable instance instModuleCProcesiTop {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    Module ℂ ((procesiPartDiagram H hr lam).toPosetDiagram.topObj) :=
  mkPiTensorModC (R := BaseRing r)
    (fun π => LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (fun π => π.parts)
    (fun _ L B => TensorPow (BaseRing r) (BlockTautAlg lam B.1) (L.1 B))
    (fun π L B => altRadical (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) ⊤

noncomputable instance instIsScalarTowerProcesiTop {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    IsScalarTower ℂ (BaseRing r) ((procesiPartDiagram H hr lam).toPosetDiagram.topObj) :=
  @Pi.isScalarTower _ _ _ _ _ _ _ (fun _ => PiTensorProduct.isScalarTower')

private noncomputable def posetCochainBigrading {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π)) :
    ∀ k : ℕ, Bigrading hr (D.cochainSpace k)
  | 0 => Gtop
  | k + 1 => Bigrading.pi (fun c : StrictChainP P k => D.obj (c.1 0)) (fun c => Gobj (c.1 0))

private lemma posetCochain_mem_piece_zero {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π))
    (q t : ℕ) (x : D.cochainSpace 0) :
    x ∈ (posetCochainBigrading D Gtop Gobj 0).piece q t ↔ x ∈ Gtop.piece q t :=
  Iff.rfl

private lemma posetCochain_mem_piece_succ {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π))
    (k q t : ℕ) (x : D.cochainSpace (k + 1)) :
    x ∈ (posetCochainBigrading D Gtop Gobj (k + 1)).piece q t ↔
      ∀ c : StrictChainP P k, x c ∈ (Gobj (c.1 0)).piece q t :=
  Iff.rfl

private lemma posetCochainDiff_mem_piece {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π))
    (gAug : ∀ π, D.topObj → D.obj π)
    (gMap : ∀ {π τ : P}, π ≤ τ → D.obj τ → D.obj π)
    (heqAug : ∀ π x, D.aug π x = gAug π x)
    (heqMap : ∀ {π τ : P} (hle : π ≤ τ) x, D.map hle x = gMap hle x)
    (haug : ∀ (π : P) (q t : ℕ) (x : D.topObj), x ∈ Gtop.piece q t → gAug π x ∈ (Gobj π).piece q t)
    (hmap : ∀ {π τ : P} (hle : π ≤ τ) (q t : ℕ) (x : D.obj τ),
      x ∈ (Gobj τ).piece q t → gMap hle x ∈ (Gobj π).piece q t) :
    ∀ (k q t : ℕ) {x : D.cochainSpace k},
      x ∈ (posetCochainBigrading D Gtop Gobj k).piece q t →
      D.diff k x ∈ (posetCochainBigrading D Gtop Gobj (k + 1)).piece q t
  | 0, q, t, x, hx => fun c => by
    show D.aug (c.1 0) x ∈ (Gobj (c.1 0)).piece q t
    exact (heqAug (c.1 0) x).symm ▸ haug (c.1 0) q t x hx
  | k + 1, q, t, x, hx => fun c => by
    change (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) •
      D.map (strictChain_zero_le_face c j) (x (strictFace c j))) ∈ (Gobj (c.1 0)).piece q t
    refine Submodule.sum_mem _ fun j _ => ?_
    refine zsmul_mem ?_ _
    exact (heqMap (strictChain_zero_le_face c j) (x (strictFace c j))).symm ▸
      hmap (strictChain_zero_le_face c j) q t (x (strictFace c j)) (hx (strictFace c j))

private lemma posetCochainDiff_comp {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π))
    (gAug : ∀ π, D.topObj → D.obj π)
    (gMap : ∀ {π τ : P}, π ≤ τ → D.obj τ → D.obj π)
    (heqAug : ∀ π x, D.aug π x = gAug π x)
    (heqMap : ∀ {π τ : P} (hle : π ≤ τ) x, D.map hle x = gMap hle x)
    (haug : ∀ (π : P) (q t : ℕ) (x : D.topObj), x ∈ Gtop.piece q t → gAug π x ∈ (Gobj π).piece q t)
    (hmap : ∀ {π τ : P} (hle : π ≤ τ) (q t : ℕ) (x : D.obj τ),
      x ∈ (Gobj τ).piece q t → gMap hle x ∈ (Gobj π).piece q t)
    (k q t : ℕ) (x : D.cochainSpace k) :
    (posetCochainBigrading D Gtop Gobj (k + 1)).comp q t (D.diff k x) =
      D.diff k ((posetCochainBigrading D Gtop Gobj k).comp q t x) := by
  let Gk := posetCochainBigrading D Gtop Gobj k
  let Gk1 := posetCochainBigrading D Gtop Gobj (k + 1)
  obtain ⟨S, hx⟩ := Gk.sum_comp x
  conv_lhs => rw [hx, map_sum, map_sum]
  conv_rhs => rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Gk1.comp_of_mem (posetCochainDiff_mem_piece D Gtop Gobj gAug gMap heqAug heqMap haug hmap k p.1 p.2 (Gk.comp_mem p.1 p.2 x)),
    Gk.comp_of_mem (Gk.comp_mem p.1 p.2 x)]
  split_ifs <;> simp

private noncomputable def posetCochainPieceEquiv_zero {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π)) (q t : ℕ) :
    (posetCochainBigrading D Gtop Gobj 0).piece q t ≃ₗ[ℂ] Gtop.piece q t :=
  LinearEquiv.refl ℂ (Gtop.piece q t)

private noncomputable def posetCochainPieceEquiv_succ {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π)) (k q t : ℕ) :
    (posetCochainBigrading D Gtop Gobj (k + 1)).piece q t ≃ₗ[ℂ]
      ∀ c : StrictChainP P k, (Gobj (c.1 0)).piece q t :=
  Bigrading.piPieceEquiv (fun c : StrictChainP P k => D.obj (c.1 0)) (fun c => Gobj (c.1 0)) q t

private lemma posetCochainPiece_finite {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π))
    (htopFin : ∀ q t, Module.Finite ℂ (Gtop.piece q t))
    (hobjFin : ∀ π q t, Module.Finite ℂ ((Gobj π).piece q t)) :
    ∀ k q t, Module.Finite ℂ ((posetCochainBigrading D Gtop Gobj k).piece q t)
  | 0, q, t => htopFin q t
  | k + 1, q, t => by
    have _ : ∀ c : StrictChainP P k, Module.Finite ℂ ((Gobj (c.1 0)).piece q t) :=
      fun c => hobjFin (c.1 0) q t
    exact Module.Finite.equiv (posetCochainPieceEquiv_succ D Gtop Gobj k q t).symm

private lemma posetCochainEndo_mem_piece {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π))
    (f : ∀ k, D.cochainSpace k → D.cochainSpace k)
    (gTop : D.topObj → D.topObj) (gObj : ∀ π, D.obj π → D.obj π)
    (hf0 : ∀ x, f 0 x = gTop x)
    (hfS : ∀ k x c, f (k + 1) x c = gObj (c.1 0) (x c))
    (hgTop : ∀ {q t : ℕ} {x : D.topObj}, x ∈ Gtop.piece q t → gTop x ∈ Gtop.piece q t)
    (hgObj : ∀ (π : P) {q t : ℕ} {x : D.obj π},
      x ∈ (Gobj π).piece q t → gObj π x ∈ (Gobj π).piece q t) :
    ∀ (k q t : ℕ) {x : D.cochainSpace k},
      x ∈ (posetCochainBigrading D Gtop Gobj k).piece q t →
      f k x ∈ (posetCochainBigrading D Gtop Gobj k).piece q t
  | 0, q, t, x, hx => by
    rw [posetCochain_mem_piece_zero, hf0]
    exact hgTop ((posetCochain_mem_piece_zero D Gtop Gobj q t x).mp hx)
  | k + 1, q, t, x, hx =>
    (posetCochain_mem_piece_succ D Gtop Gobj k q t _).mpr fun c => by
      rw [hfS]
      exact hgObj (c.1 0) ((posetCochain_mem_piece_succ D Gtop Gobj k q t x).mp hx c)

lemma posetCochainPerm_mem_piece {r : ℕ} {hr : 1 ≤ r} {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (Gtop : Bigrading hr D.topObj) (Gobj : ∀ π, Bigrading hr (D.obj π))
    (f : ∀ k, D.cochainSpace k → D.cochainSpace k)
    (gTop : D.topObj → D.topObj)
    (pChain : ∀ k, StrictChainP P k → StrictChainP P k)
    (gObj : ∀ {k} (c : StrictChainP P k), D.obj ((pChain k c).1 0) → D.obj (c.1 0))
    (hf0 : ∀ x, f 0 x = gTop x)
    (hfS : ∀ k x c, f (k + 1) x c = gObj c (x (pChain k c)))
    (hgTop : ∀ {q t : ℕ} {x : D.topObj}, x ∈ Gtop.piece q t → gTop x ∈ Gtop.piece q t)
    (hgObj : ∀ {k} (c : StrictChainP P k) {q t : ℕ} {x : D.obj ((pChain k c).1 0)},
      x ∈ (Gobj ((pChain k c).1 0)).piece q t → gObj c x ∈ (Gobj (c.1 0)).piece q t) :
    ∀ (k q t : ℕ) {x : D.cochainSpace k},
      x ∈ (posetCochainBigrading D Gtop Gobj k).piece q t →
      f k x ∈ (posetCochainBigrading D Gtop Gobj k).piece q t
  | 0, q, t, x, hx => by
    rw [posetCochain_mem_piece_zero, hf0]
    exact hgTop ((posetCochain_mem_piece_zero D Gtop Gobj q t x).mp hx)
  | k + 1, q, t, x, hx =>
    (posetCochain_mem_piece_succ D Gtop Gobj k q t _).mpr fun c => by
      rw [hfS]
      exact hgObj c ((posetCochain_mem_piece_succ D Gtop Gobj k q t x).mp hx (pChain k c))

attribute [irreducible] posetCochainBigrading

lemma posetCochainElemPerm_diff_comm {R : Type*} [CommRing R] {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P] (D : PosetDiagram R P)
    [Module ℂ D.topObj] [∀ π, Module ℂ (D.obj π)]
    (p : P → P) (hp : ∀ {π τ : P}, π ≤ τ → p π ≤ p τ)
    (pChain : ∀ k, StrictChainP P k → StrictChainP P k)
    (hpChain0 : ∀ k c, (pChain k c).1 0 = p (c.1 0))
    (hpFace : ∀ k (c : StrictChainP P (k + 1)) (j : Fin (k + 2)),
      strictFace (pChain (k + 1) c) j = pChain k (strictFace c j))
    (fTop : D.topObj →ₗ[ℂ] D.topObj)
    (fObj : ∀ π, D.obj (p π) →ₗ[ℂ] D.obj π)
    (act : ∀ k, D.cochainSpace k → D.cochainSpace k)
    (hact0 : ∀ x, act 0 x = fTop x)
    (hactS : ∀ k x c, act (k + 1) x c = fObj (c.1 0) (hpChain0 k c ▸ x (pChain k c)))
    (haug : ∀ (π : P) (x : D.topObj), fObj π (D.aug (p π) x) = D.aug π (fTop x))
    (hmap : ∀ {π τ : P} (hle : π ≤ τ) (x : D.obj (p τ)),
      fObj π (D.map (hp hle) x) = D.map hle (fObj τ x)) :
    ∀ (k : ℕ) (x : D.cochainSpace k),
      act (k + 1) (D.diff k x) = D.diff k (act k x)
  | 0, x => funext fun c => by
      rw [hactS 0 (D.diff 0 x) c, hact0]
      have htr : ∀ (π : P) (h : π = p (c.1 0)),
          fObj (c.1 0) (h ▸ D.aug π x) = D.aug (c.1 0) (fTop x) := by
        rintro _ rfl; exact haug (c.1 0) x
      exact htr _ (hpChain0 0 c)
  | k + 1, x => funext fun c => by
      rw [hactS (k + 1) (D.diff (k + 1) x) c]
      change fObj (c.1 0) (hpChain0 (k + 1) c ▸
        (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) •
          D.map (strictChain_zero_le_face (pChain (k + 1) c) j)
            (x (strictFace (pChain (k + 1) c) j)))) =
        ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) •
          D.map (strictChain_zero_le_face c j) (act (k + 1) x (strictFace c j))
      have htrSum : ∀ (π : P) (hπ : π = p (c.1 0)) (g : Fin (k + 2) → D.obj π),
          fObj (c.1 0) (hπ ▸ (∑ j : Fin (k + 2), g j)) =
            ∑ j : Fin (k + 2), fObj (c.1 0) (hπ ▸ g j) := by
        rintro _ rfl g; exact map_sum (fObj (c.1 0)) g Finset.univ
      rw [htrSum _ (hpChain0 (k + 1) c)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hactS k x (strictFace c j)]
      have htrZ : ∀ (π : P) (hπ : π = p (c.1 0)) (n : ℤ) (v : D.obj π),
          fObj (c.1 0) (hπ ▸ (n • v)) = n • fObj (c.1 0) (hπ ▸ v) := by
        rintro _ rfl n v; exact map_zsmul (fObj (c.1 0)) n v
      rw [htrZ _ (hpChain0 (k + 1) c)]
      congr 1
      have htrMap : ∀ (c' : StrictChainP P (k + 1)) (hc0 : c'.1 0 = p (c.1 0))
          (cf : StrictChainP P k) (hcf : strictFace c' j = cf)
          (hcf0 : cf.1 0 = p ((strictFace c j).1 0)),
          fObj (c.1 0) (hc0 ▸ D.map (strictChain_zero_le_face c' j) (x (strictFace c' j))) =
            D.map (strictChain_zero_le_face c j) (fObj ((strictFace c j).1 0) (hcf0 ▸ x cf)) := by
        rintro c' hc0 _ rfl hcf0
        have hstep : ∀ (π₁ τ₁ : P) (hπ : π₁ = p (c.1 0)) (hτ : τ₁ = p ((strictFace c j).1 0))
            (hle' : π₁ ≤ τ₁) (v : D.obj τ₁),
            fObj (c.1 0) (hπ ▸ D.map hle' v) =
              D.map (strictChain_zero_le_face c j) (fObj ((strictFace c j).1 0) (hτ ▸ v)) := by
          rintro _ _ rfl rfl hle' v
          exact hmap (strictChain_zero_le_face c j) v
        exact hstep (c'.1 0) ((strictFace c' j).1 0) hc0 hcf0 (strictChain_zero_le_face c' j)
          (x (strictFace c' j))
      exact htrMap (pChain (k + 1) c) (hpChain0 (k + 1) c) (pChain k (strictFace c j))
        (hpFace k c j) (hpChain0 k (strictFace c j))

private lemma posetCochain_free_finite {R : Type*} [CommRing R] {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P] (D : PosetDiagram R P)
    (htopF : Module.Free R D.topObj) (htopFin : Module.Finite R D.topObj)
    (hobjF : ∀ π, Module.Free R (D.obj π)) (hobjFin : ∀ π, Module.Finite R (D.obj π)) :
    ∀ k : ℕ, Module.Free R (D.cochainSpace k) ∧ Module.Finite R (D.cochainSpace k)
  | 0 => ⟨htopF, htopFin⟩
  | k + 1 => by
    have _ : ∀ c : StrictChainP P k, Module.Free R (D.obj (c.1 0)) := fun c => hobjF (c.1 0)
    have _ : ∀ c : StrictChainP P k, Module.Finite R (D.obj (c.1 0)) := fun c => hobjFin (c.1 0)
    show Module.Free R (∀ c : StrictChainP P k, D.obj (c.1 0)) ∧
      Module.Finite R (∀ c : StrictChainP P k, D.obj (c.1 0))
    exact ⟨Module.Free.pi R (fun c : StrictChainP P k => D.obj (c.1 0)), Module.Finite.pi⟩

private lemma posetCochainDiff_comm {R : Type*} [CommRing R] {P : Type} [PartialOrder P]
    [Fintype P] [DecidableEq P] (D : PosetDiagram R P)
    (fTop : D.topObj →+ D.topObj) (fObj : ∀ π, D.obj π →+ D.obj π)
    (haug : ∀ π x, D.aug π (fTop x) = fObj π (D.aug π x))
    (hmap : ∀ {π τ : P} (hle : π ≤ τ) (x : D.obj τ), D.map hle (fObj τ x) = fObj π (D.map hle x)) :
    ∀ (k : ℕ) (x : D.cochainSpace k),
      D.diff k (match k, x with | 0, x => fTop x | _ + 1, x => fun c => fObj (c.1 0) (x c)) =
        match k + 1, D.diff k x with
        | 0, y => fTop y
        | _ + 1, y => fun c => fObj (c.1 0) (y c)
  | 0, x => funext fun c => haug (c.1 0) x
  | k + 1, x => funext fun c => by
    change ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) •
        D.map (strictChain_zero_le_face c j) (fObj ((strictFace c j).1 0) (x (strictFace c j))) =
      fObj (c.1 0) (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) •
        D.map (strictChain_zero_le_face c j) (x (strictFace c j)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmap, map_zsmul]

/-- Canonical `ℕ × ℕ`-bigrading on each cochain space `C^{k-1} = cochainSpace k` of `procesiPartDiagram`. -/
noncomputable def procesiCochainBigrading {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∀ k : ℕ, Bigrading hr ((procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k) :=
  posetCochainBigrading (procesiPartDiagram H hr lam).toPosetDiagram
    (partAlgBigrading H hr lam ⊤) (fun π => partAlgBigrading H hr lam π.1)

/-- Canonical `S_n`-action on each cochain space `cochainSpace k` (acting coordinatewise via `partAlgPerm`). -/
noncomputable def procesiCochainPerm {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (k : ℕ) (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) :
    (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k →ₗ[ℂ]
    (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k :=
  mkPiTensorCochainEndoC
    (fun π => LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (fun π => π.parts)
    (fun _ L B => TensorPow (BaseRing r) (BlockTautAlg lam B.1) (L.1 B))
    (fun π L B => altRadical (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (fun hle => partAlgIncl H hr lam hle)
    (fun π x => partAlgIncl_id H hr lam π x)
    (fun h1 h2 x => partAlgIncl_comp H hr lam h1 h2 x)
    (fun π => partAlgPermHom hr lam π g) k

lemma procesiCochainPerm_apply_zero {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (x : (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace 0) :
    procesiCochainPerm H hr lam 0 g x = partAlgPerm hr lam ⊤ g x :=
  mkPiTensorCochainEndoC_apply_zero _ _ _ _ _ _ _ (fun π => partAlgPermHom hr lam π g) x

lemma procesiCochainPerm_apply_succ {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (k : ℕ) (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (x : (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace (k + 1))
    (c : StrictChainP (ProperSetPart r) k) :
    procesiCochainPerm H hr lam (k + 1) g x c = partAlgPerm hr lam (c.1 0).1 g (x c) :=
  mkPiTensorCochainEndoC_apply_succ _ _ _ _ _ _ _ (fun π => partAlgPermHom hr lam π g) k x c

lemma procesiCochainDiff_perm {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (k : ℕ) (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (x : (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k) :
    (procesiPartDiagram H hr lam).toPosetDiagram.diff k (procesiCochainPerm H hr lam k g x) =
      procesiCochainPerm H hr lam (k + 1) g
        ((procesiPartDiagram H hr lam).toPosetDiagram.diff k x) :=
  mkPiTensorCochainEndoC_diff
    (fun π => LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (fun π => π.parts)
    (fun _ L B => TensorPow (BaseRing r) (BlockTautAlg lam B.1) (L.1 B))
    (fun π L B => altRadical (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (fun hle => partAlgIncl H hr lam hle)
    (fun π x => partAlgIncl_id H hr lam π x)
    (fun h1 h2 x => partAlgIncl_comp H hr lam h1 h2 x)
    (fun π => partAlgPermHom hr lam π g)
    (fun hle f => partAlgIncl_perm H hr lam hle g f) k x

attribute [irreducible] procesiCochainPerm

lemma procesiCochainPerm_one {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∀ (k : ℕ) (x : (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k),
      procesiCochainPerm H hr lam k 1 x = x
  | 0, x => by
    rw [procesiCochainPerm_apply_zero]
    exact partAlgPermHom_one hr lam ⊤ x
  | k + 1, x => funext fun c => by
    rw [procesiCochainPerm_apply_succ]
    exact partAlgPermHom_one hr lam (c.1 0).1 (x c)

lemma procesiCochainPerm_mul {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∀ (k : ℕ) (g₁ g₂ : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
      (x : (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k),
      procesiCochainPerm H hr lam k (g₁ * g₂) x =
        procesiCochainPerm H hr lam k g₁ (procesiCochainPerm H hr lam k g₂ x)
  | 0, g₁, g₂, x => by
    rw [procesiCochainPerm_apply_zero, procesiCochainPerm_apply_zero, procesiCochainPerm_apply_zero]
    exact partAlgPermHom_mul hr lam ⊤ g₁ g₂ x
  | k + 1, g₁, g₂, x => funext fun c => by
    rw [procesiCochainPerm_apply_succ, procesiCochainPerm_apply_succ, procesiCochainPerm_apply_succ]
    exact partAlgPermHom_mul hr lam (c.1 0).1 g₁ g₂ (x c)

lemma procesiCochainPerm_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (k : ℕ) (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) {q t : ℕ}
    {x : (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k}
    (hx : x ∈ (procesiCochainBigrading H hr lam k).piece q t) :
    procesiCochainPerm H hr lam k g x ∈ (procesiCochainBigrading H hr lam k).piece q t :=
  posetCochainEndo_mem_piece (procesiPartDiagram H hr lam).toPosetDiagram
    (partAlgBigrading H hr lam ⊤) (fun π => partAlgBigrading H hr lam π.1)
    (fun k' x' => procesiCochainPerm H hr lam k' g x')
    (fun x' => partAlgPerm hr lam ⊤ g x')
    (fun π x' => partAlgPerm hr lam π.1 g x')
    (fun x' => procesiCochainPerm_apply_zero H hr lam g x')
    (fun k' x' c => procesiCochainPerm_apply_succ H hr lam k' g x' c)
    (fun hx' => partAlgPerm_mem_piece H hr lam ⊤ g hx')
    (fun π {_ _ _} hx' => partAlgPerm_mem_piece H hr lam π.1 g hx') k q t hx

lemma procesiCochainDiff_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (k q t : ℕ) {x : (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k}
    (hx : x ∈ (procesiCochainBigrading H hr lam k).piece q t) :
    (procesiPartDiagram H hr lam).toPosetDiagram.diff k x ∈
      (procesiCochainBigrading H hr lam (k + 1)).piece q t :=
  posetCochainDiff_mem_piece (procesiPartDiagram H hr lam).toPosetDiagram
    (partAlgBigrading H hr lam ⊤) (fun π => partAlgBigrading H hr lam π.1)
    (fun π x' => partAlgIncl H hr lam (le_top : π.1 ≤ ⊤) x')
    (fun {π τ} (hle : π ≤ τ) x' => partAlgIncl H hr lam (hle : π.1 ≤ τ.1) x')
    (fun π x' => procesiPartDiagram_map_apply H hr lam (le_top : π.1 ≤ ⊤) x')
    (fun {π τ} (hle : π ≤ τ) x' => procesiPartDiagram_map_apply H hr lam (hle : π.1 ≤ τ.1) x')
    (fun π _ _ _ hx' => partAlgIncl_mem_piece H hr lam (le_top : π.1 ≤ ⊤) hx')
    (fun {π τ} (hle : π ≤ τ) _ _ _ hx' => partAlgIncl_mem_piece H hr lam (hle : π.1 ≤ τ.1) hx')
    k q t hx

lemma procesiCochainDiff_comp {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (k q t : ℕ) (x : (procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k) :
    (procesiCochainBigrading H hr lam (k + 1)).comp q t
        ((procesiPartDiagram H hr lam).toPosetDiagram.diff k x) =
      (procesiPartDiagram H hr lam).toPosetDiagram.diff k
        ((procesiCochainBigrading H hr lam k).comp q t x) :=
  posetCochainDiff_comp (procesiPartDiagram H hr lam).toPosetDiagram
    (partAlgBigrading H hr lam ⊤) (fun π => partAlgBigrading H hr lam π.1)
    (fun π x' => partAlgIncl H hr lam (le_top : π.1 ≤ ⊤) x')
    (fun {π τ} (hle : π ≤ τ) x' => partAlgIncl H hr lam (hle : π.1 ≤ τ.1) x')
    (fun π x' => procesiPartDiagram_map_apply H hr lam (le_top : π.1 ≤ ⊤) x')
    (fun {π τ} (hle : π ≤ τ) x' => procesiPartDiagram_map_apply H hr lam (hle : π.1 ≤ τ.1) x')
    (fun π _ _ _ hx' => partAlgIncl_mem_piece H hr lam (le_top : π.1 ≤ ⊤) hx')
    (fun {π τ} (hle : π ≤ τ) _ _ _ hx' => partAlgIncl_mem_piece H hr lam (hle : π.1 ≤ τ.1) hx')
    k q t x

/-- Each cochain space `C^{k-1} = cochainSpace k` is a finitely generated free `BaseRing r`-module. -/
lemma procesiCochain_free_finite {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∀ k : ℕ,
      Module.Free (BaseRing r) ((procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k) ∧
      Module.Finite (BaseRing r) ((procesiPartDiagram H hr lam).toPosetDiagram.cochainSpace k) :=
  posetCochain_free_finite (procesiPartDiagram H hr lam).toPosetDiagram
    (lemma_4_global_freeness H hr lam ⊤).1 (lemma_4_global_freeness H hr lam ⊤).2.1
    (fun π => (lemma_4_global_freeness H hr lam π.1).1)
    (fun π => (lemma_4_global_freeness H hr lam π.1).2.1)

private noncomputable def posetCochainBigradedRep {r n : ℕ} {hr : 1 ≤ r} {P : Type}
    [PartialOrder P] [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (G : ∀ k, Bigrading hr (D.cochainSpace k))
    (hfin_piece : ∀ k q t, Module.Finite ℂ ((G k).piece q t))
    (act : ∀ k, Equiv.Perm (Fin n) → D.cochainSpace k →ₗ[ℂ] D.cochainSpace k)
    (hact_piece : ∀ k g q t {x}, x ∈ (G k).piece q t → act k g x ∈ (G k).piece q t)
    (hact_one : ∀ k x, act k 1 x = x)
    (hact_mul : ∀ k g₁ g₂ x, act k (g₁ * g₂) x = act k g₁ (act k g₂ x))
    (k : ℕ) : BigradedRep.{0} n where
  space q t := (G k).piece q t
  finite q t := hfin_piece k q t
  rep _ _ :=
    { toFun := fun g =>
        { toFun := fun x => ⟨act k g x.1, hact_piece k g _ _ x.2⟩
          map_add' := fun x y => Subtype.ext (map_add (act k g) x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul (act k g) c x.1) }
      map_one' := LinearMap.ext fun x => Subtype.ext (hact_one k x.1)
      map_mul' := fun g₁ g₂ => LinearMap.ext fun x => Subtype.ext (hact_mul k g₁ g₂ x.1) }

/-- Bigraded `S_n`-representation on each cochain space `cochainSpace k`. -/
noncomputable def procesiCochainBigradedRep {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (k : ℕ) : BigradedRep.{0} (∑ i : Fin r, (lam i).size) :=
  posetCochainBigradedRep (procesiPartDiagram H hr lam).toPosetDiagram
    (procesiCochainBigrading H hr lam)
    (fun k' q t =>
      posetCochainPiece_finite (procesiPartDiagram H hr lam).toPosetDiagram
        (partAlgBigrading H hr lam ⊤) (fun π => partAlgBigrading H hr lam π.1)
        (fun q' t' => (partAlgBigradedRep H hr lam ⊤).finite q' t')
        (fun π q' t' => (partAlgBigradedRep H hr lam π.1).finite q' t') k' q t)
    (procesiCochainPerm H hr lam)
    (fun k' g _ _ _ hx => procesiCochainPerm_mem_piece H hr lam k' g hx)
    (procesiCochainPerm_one H hr lam)
    (procesiCochainPerm_mul H hr lam) k

lemma procesiCochainBigradedRep_frobSeries_zero {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    (procesiCochainBigradedRep H hr lam 0).frobSeries =
      (partAlgBigradedRep H hr lam ⊤).frobSeries := by
  refine MvPowerSeries.ext fun e => ?_
  rw [BigradedRep.coeff_frobSeries, BigradedRep.coeff_frobSeries]
  let q := e 0
  let t := e 1
  let iso : Representation.Equiv ((procesiCochainBigradedRep H hr lam 0).rep q t)
      ((partAlgBigradedRep H hr lam ⊤).rep q t) :=
    { toLinearEquiv := posetCochainPieceEquiv_zero (procesiPartDiagram H hr lam).toPosetDiagram
        (partAlgBigrading H hr lam ⊤) (fun π => partAlgBigrading H hr lam π.1) q t
      isIntertwining' := fun g => LinearMap.ext fun x =>
        Subtype.ext (procesiCochainPerm_apply_zero H hr lam g x.1) }
  exact frobRep_iso iso

lemma procesiCochainBigradedRep_frobSeries_succ {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (k : ℕ) :
    (procesiCochainBigradedRep H hr lam (k + 1)).frobSeries =
      ∑ c : StrictChainP (ProperSetPart r) k,
        (partAlgBigradedRep H hr lam (c.1 0).1).frobSeries := by
  refine MvPowerSeries.ext fun e => ?_
  rw [BigradedRep.coeff_frobSeries, map_sum]
  simp_rw [BigradedRep.coeff_frobSeries]
  let q := e 0
  let t := e 1
  have _ : ∀ c : StrictChainP (ProperSetPart r) k,
      Module.Finite ℂ ((partAlgBigradedRep H hr lam (c.1 0).1).space q t) :=
    fun c => (partAlgBigradedRep H hr lam (c.1 0).1).finite q t
  let piRep : Representation ℂ (Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
      (∀ c : StrictChainP (ProperSetPart r) k, (partAlgBigradedRep H hr lam (c.1 0).1).space q t) :=
    { toFun := fun g =>
        { toFun := fun f c => (partAlgBigradedRep H hr lam (c.1 0).1).rep q t g (f c)
          map_add' := fun f₁ f₂ => funext fun c =>
            map_add ((partAlgBigradedRep H hr lam (c.1 0).1).rep q t g) (f₁ c) (f₂ c)
          map_smul' := fun s f => funext fun c =>
            map_smul ((partAlgBigradedRep H hr lam (c.1 0).1).rep q t g) s (f c) }
      map_one' := LinearMap.ext fun f => funext fun c => by
        change ((partAlgBigradedRep H hr lam (c.1 0).1).rep q t 1) (f c) = f c
        rw [map_one]; rfl
      map_mul' := fun g₁ g₂ => LinearMap.ext fun f => funext fun c => by
        change (partAlgBigradedRep H hr lam (c.1 0).1).rep q t (g₁ * g₂) (f c) = _
        rw [map_mul]; rfl }
  let iso : Representation.Equiv ((procesiCochainBigradedRep H hr lam (k + 1)).rep q t) piRep :=
    { toLinearEquiv := posetCochainPieceEquiv_succ (procesiPartDiagram H hr lam).toPosetDiagram
        (partAlgBigrading H hr lam ⊤) (fun π => partAlgBigrading H hr lam π.1) k q t
      isIntertwining' := fun g => LinearMap.ext fun x => funext fun c =>
        Subtype.ext (procesiCochainPerm_apply_succ H hr lam k g x.1 c) }
  rw [frobRep_iso iso]
  exact frobRep_pi (fun c : StrictChainP (ProperSetPart r) k =>
    (partAlgBigradedRep H hr lam (c.1 0).1).space q t)
    (fun c => (partAlgBigradedRep H hr lam (c.1 0).1).rep q t)

private noncomputable def localizedPartDiagram {R : Type*} [CommRing R] {r : ℕ}
    (S : Submonoid R) (D : PartDiagram R r) : PartDiagram R r where
  obj π := LocalizedModule S (D.obj π)
  map hle := (LocalizedModule.map S (D.map hle)).restrictScalars R
  map_id π := LinearMap.ext fun x => LocalizedModule.induction_on (fun m s => by
    change LocalizedModule.map S (D.map (le_refl π)) (LocalizedModule.mk m s) = LocalizedModule.mk m s
    rw [LocalizedModule.map_mk, D.map_id]; rfl) x
  map_comp h1 h2 := LinearMap.ext fun x => LocalizedModule.induction_on (fun m s => by
    change LocalizedModule.map S (D.map h1) (LocalizedModule.map S (D.map h2) (LocalizedModule.mk m s)) =
      LocalizedModule.map S (D.map (h1.trans h2)) (LocalizedModule.mk m s)
    rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
      ← LinearMap.comp_apply, D.map_comp h1 h2]) x

private lemma localizedModule_map_bijective_of_smul_eq {R : Type*}
    {cs1 cs2 : CommSemiring R}
    {S1 : @Submonoid R cs1.toMulOneClass}
    {S2 : @Submonoid R cs2.toMulOneClass}
    (hS : ∀ a : R, a ∈ S1 ↔ a ∈ S2)
    {M N : Type*}
    {m1 : AddCommMonoid M} {mod1 : @Module R M cs1.toSemiring m1}
    {m2 : AddCommMonoid M} {mod2 : @Module R M cs2.toSemiring m2}
    {n1 : AddCommMonoid N} {nod1 : @Module R N cs1.toSemiring n1}
    {n2 : AddCommMonoid N} {nod2 : @Module R N cs2.toSemiring n2}
    (f1 : @LinearMap R R cs1.toSemiring cs1.toSemiring (@RingHom.id R cs1.toNonAssocSemiring) M N m1 n1 mod1 nod1)
    {f2 : @LinearMap R R cs2.toSemiring cs2.toSemiring (@RingHom.id R cs2.toNonAssocSemiring) M N m2 n2 mod2 nod2}
    (hbij : Function.Bijective (@LocalizedModule.map R cs2 S2 M m2 mod2 N n2 nod2 f2))
    (hf : ∀ x, f1 x = f2 x)
    (hsmM : ∀ (r : R) (x : M), @HSMul.hSMul R M M (@instHSMul R M mod1.toSMul) r x =
      @HSMul.hSMul R M M (@instHSMul R M mod2.toSMul) r x)
    (hsmN : ∀ (r : R) (y : N), @HSMul.hSMul R N N (@instHSMul R N nod1.toSMul) r y =
      @HSMul.hSMul R N N (@instHSMul R N nod2.toSMul) r y) :
    Function.Bijective (@LocalizedModule.map R cs1 S1 M m1 mod1 N n1 nod1 f1) := by
  let s12 : S1 → S2 := fun u => ⟨u.1, (hS u.1).mp u.2⟩
  let s21 : S2 → S1 := fun u => ⟨u.1, (hS u.1).mpr u.2⟩
  have hSM : ∀ (u : S1) (x : M),
      @HSMul.hSMul S1 M M (@instHSMul S1 M (@Submonoid.smul R M cs1.toMulOneClass mod1.toSMul S1)) u x =
      @HSMul.hSMul S2 M M (@instHSMul S2 M (@Submonoid.smul R M cs2.toMulOneClass mod2.toSMul S2)) (s12 u) x :=
    fun u x => hsmM u.1 x
  have hSM' : ∀ (u : S2) (x : M),
      @HSMul.hSMul S2 M M (@instHSMul S2 M (@Submonoid.smul R M cs2.toMulOneClass mod2.toSMul S2)) u x =
      @HSMul.hSMul S1 M M (@instHSMul S1 M (@Submonoid.smul R M cs1.toMulOneClass mod1.toSMul S1)) (s21 u) x :=
    fun u x => (hsmM u.1 x).symm
  have hSN : ∀ (u : S1) (y : N),
      @HSMul.hSMul S1 N N (@instHSMul S1 N (@Submonoid.smul R N cs1.toMulOneClass nod1.toSMul S1)) u y =
      @HSMul.hSMul S2 N N (@instHSMul S2 N (@Submonoid.smul R N cs2.toMulOneClass nod2.toSMul S2)) (s12 u) y :=
    fun u y => hsmN u.1 y
  have hSN' : ∀ (u : S2) (y : N),
      @HSMul.hSMul S2 N N (@instHSMul S2 N (@Submonoid.smul R N cs2.toMulOneClass nod2.toSMul S2)) u y =
      @HSMul.hSMul S1 N N (@instHSMul S1 N (@Submonoid.smul R N cs1.toMulOneClass nod1.toSMul S1)) (s21 u) y :=
    fun u y => (hsmN u.1 y).symm
  let toM : @LocalizedModule R cs1 S1 M m1 mod1 → @LocalizedModule R cs2 S2 M m2 mod2 :=
    fun z => @LocalizedModule.liftOn R cs1 S1 M m1 mod1 _ z
      (fun xs => @LocalizedModule.mk R cs2 S2 M m2 mod2 xs.1 (s12 xs.2)) (by
        rintro ⟨x, s⟩ ⟨y, t⟩ ⟨u, hu⟩
        rw [@LocalizedModule.mk_eq R cs2 S2 M m2 mod2]
        exact ⟨s12 u, by rw [← hSM, ← hSM, ← hSM, ← hSM]; exact hu⟩)
  let invM : @LocalizedModule R cs2 S2 M m2 mod2 → @LocalizedModule R cs1 S1 M m1 mod1 :=
    fun z => @LocalizedModule.liftOn R cs2 S2 M m2 mod2 _ z
      (fun xs => @LocalizedModule.mk R cs1 S1 M m1 mod1 xs.1 (s21 xs.2)) (by
        rintro ⟨x, s⟩ ⟨y, t⟩ ⟨u, hu⟩
        rw [@LocalizedModule.mk_eq R cs1 S1 M m1 mod1]
        exact ⟨s21 u, by rw [← hSM', ← hSM', ← hSM', ← hSM']; exact hu⟩)
  let eM : @LocalizedModule R cs1 S1 M m1 mod1 ≃ @LocalizedModule R cs2 S2 M m2 mod2 :=
    { toFun := toM
      invFun := invM
      left_inv := fun z => @LocalizedModule.induction_on R cs1 S1 M m1 mod1 (fun w => invM (toM w) = w)
        (fun _ _ => rfl) z
      right_inv := fun z => @LocalizedModule.induction_on R cs2 S2 M m2 mod2 (fun w => toM (invM w) = w)
        (fun _ _ => rfl) z }
  let toN : @LocalizedModule R cs1 S1 N n1 nod1 → @LocalizedModule R cs2 S2 N n2 nod2 :=
    fun z => @LocalizedModule.liftOn R cs1 S1 N n1 nod1 _ z
      (fun xs => @LocalizedModule.mk R cs2 S2 N n2 nod2 xs.1 (s12 xs.2)) (by
        rintro ⟨x, s⟩ ⟨y, t⟩ ⟨u, hu⟩
        rw [@LocalizedModule.mk_eq R cs2 S2 N n2 nod2]
        exact ⟨s12 u, by rw [← hSN, ← hSN, ← hSN, ← hSN]; exact hu⟩)
  let invN : @LocalizedModule R cs2 S2 N n2 nod2 → @LocalizedModule R cs1 S1 N n1 nod1 :=
    fun z => @LocalizedModule.liftOn R cs2 S2 N n2 nod2 _ z
      (fun xs => @LocalizedModule.mk R cs1 S1 N n1 nod1 xs.1 (s21 xs.2)) (by
        rintro ⟨x, s⟩ ⟨y, t⟩ ⟨u, hu⟩
        rw [@LocalizedModule.mk_eq R cs1 S1 N n1 nod1]
        exact ⟨s21 u, by rw [← hSN', ← hSN', ← hSN', ← hSN']; exact hu⟩)
  let eN : @LocalizedModule R cs1 S1 N n1 nod1 ≃ @LocalizedModule R cs2 S2 N n2 nod2 :=
    { toFun := toN
      invFun := invN
      left_inv := fun z => @LocalizedModule.induction_on R cs1 S1 N n1 nod1 (fun w => invN (toN w) = w)
        (fun _ _ => rfl) z
      right_inv := fun z => @LocalizedModule.induction_on R cs2 S2 N n2 nod2 (fun w => toN (invN w) = w)
        (fun _ _ => rfl) z }
  have hcomm : ∀ z, @LocalizedModule.map R cs1 S1 M m1 mod1 N n1 nod1 f1 z =
      eN.symm (@LocalizedModule.map R cs2 S2 M m2 mod2 N n2 nod2 f2 (eM z)) := fun z =>
    @LocalizedModule.induction_on R cs1 S1 M m1 mod1
      (fun w => @LocalizedModule.map R cs1 S1 M m1 mod1 N n1 nod1 f1 w =
        eN.symm (@LocalizedModule.map R cs2 S2 M m2 mod2 N n2 nod2 f2 (eM w)))
      (fun x s => by
        rw [@LocalizedModule.map_mk R cs1 S1 M m1 mod1 N n1 nod1 f1 x s]
        change _ = eN.symm (@LocalizedModule.map R cs2 S2 M m2 mod2 N n2 nod2 f2
          (@LocalizedModule.mk R cs2 S2 M m2 mod2 x (s12 s)))
        rw [@LocalizedModule.map_mk R cs2 S2 M m2 mod2 N n2 nod2 f2 x (s12 s)]
        change _ = @LocalizedModule.mk R cs1 S1 N n1 nod1 (f2 x) s
        rw [hf x]) z
  have heq : ⇑(@LocalizedModule.map R cs1 S1 M m1 mod1 N n1 nod1 f1) =
      ⇑eN.symm ∘ ⇑(@LocalizedModule.map R cs2 S2 M m2 mod2 N n2 nod2 f2) ∘ ⇑eM :=
    funext hcomm
  rw [heq]
  exact eN.symm.bijective.comp (hbij.comp eM.bijective)

private noncomputable def localizedPartDiagram_locMap {R : Type*} [CommRing R] {r : ℕ}
    (S : Submonoid R) (D : PartDiagram R r) :
    ∀ k : ℕ, D.toPosetDiagram.cochainSpace k →ₗ[R]
      (localizedPartDiagram S D).toPosetDiagram.cochainSpace k
  | 0 => LocalizedModule.mkLinearMap S (D.obj ⊤)
  | _ + 1 =>
    { toFun := fun x c => LocalizedModule.mkLinearMap S (D.obj (c.1 0).1) (x c)
      map_add' := fun x y => funext fun c =>
        (LocalizedModule.mkLinearMap S (D.obj (c.1 0).1)).map_add (x c) (y c)
      map_smul' := fun a x => funext fun c =>
        (LocalizedModule.mkLinearMap S (D.obj (c.1 0).1)).map_smul a (x c) }

private lemma localizedPartDiagram_locMap_diff {R : Type*} [CommRing R] {r : ℕ}
    (S : Submonoid R) (D : PartDiagram R r) :
    ∀ (k : ℕ) (x : D.toPosetDiagram.cochainSpace k),
      localizedPartDiagram_locMap S D (k + 1) (D.toPosetDiagram.diff k x) =
        (localizedPartDiagram S D).toPosetDiagram.diff k (localizedPartDiagram_locMap S D k x)
  | 0, x => funext fun c =>
    let x' : D.obj ⊤ := x
    (LocalizedModule.map_mk S (D.map (le_top : (c.1 0).1 ≤ ⊤)) x' 1).symm
  | k + 1, x => funext fun c => by
    change LocalizedModule.mkLinearMap S (D.obj (c.1 0).1)
        (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
          D.map (strictChain_zero_le_face c i) (x (strictFace c i))) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
        LocalizedModule.map S (D.map (strictChain_zero_le_face c i))
          (LocalizedModule.mk (x (strictFace c i)) 1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    congr 1
    exact (LocalizedModule.map_mk S _ _ _).symm

private lemma localizedPartDiagram_clear_denom {R : Type*} [CommRing R] {r : ℕ}
    (S : Submonoid R) (D : PartDiagram R r) :
    ∀ (k : ℕ) (w : (localizedPartDiagram S D).toPosetDiagram.cochainSpace k),
      ∃ (t : S) (y : D.toPosetDiagram.cochainSpace k),
        t.1 • w = localizedPartDiagram_locMap S D k y
  | 0, w => by
    refine LocalizedModule.induction_on (fun m s => ?_) w
    refine ⟨s, m, ?_⟩
    change s.1 • LocalizedModule.mk m s = LocalizedModule.mk m 1
    rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    exact ⟨1, by simp only [one_smul]; rfl⟩
  | k' + 1, w => by
    have hex : ∀ c : StrictChainP (ProperSetPart r) k',
        ∃ (m : D.obj (c.1 0).1) (s : S),
          w c = LocalizedModule.mk m s :=
      fun c => LocalizedModule.induction_on (fun m s => ⟨m, s, rfl⟩) (w c)
    choose m s hms using hex
    let T : S := ∏ c : StrictChainP (ProperSetPart r) k', s c
    let y : D.toPosetDiagram.cochainSpace (k' + 1) := fun c =>
      (∏ c' ∈ Finset.univ.erase c, (s c').1) • m c
    refine ⟨T, y, funext fun c => ?_⟩
    let wc : LocalizedModule S (D.obj (c.1 0).1) := w c
    let yc : D.obj (c.1 0).1 := y c
    change T.1 • wc = LocalizedModule.mk yc 1
    have hwc : wc = LocalizedModule.mk (m c) (s c) := hms c
    rw [hwc, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    have hT : T.1 = (s c).1 * ∏ c' ∈ Finset.univ.erase c, (s c').1 := by
      change (∏ c' : StrictChainP (ProperSetPart r) k', s c').1 = _
      rw [Submonoid.coe_finsetProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    simp only [one_smul]
    change T.1 • m c = (s c).1 • ((∏ c' ∈ Finset.univ.erase c, (s c').1) • m c)
    rw [hT, mul_smul]

private lemma localizedPartDiagram_ker_locMap {R : Type*} [CommRing R] {r : ℕ}
    (S : Submonoid R) (D : PartDiagram R r) :
    ∀ (k : ℕ) (x : D.toPosetDiagram.cochainSpace k),
      localizedPartDiagram_locMap S D k x = 0 → ∃ v : S, v.1 • x = 0
  | 0, x, hx => by
    let x' : D.obj ⊤ := x
    have hx' : LocalizedModule.mk x' (1 : S) = LocalizedModule.mk 0 1 :=
      hx.trans (LocalizedModule.zero_mk (1 : S)).symm
    rw [LocalizedModule.mk_eq] at hx'
    obtain ⟨v, hv⟩ := hx'
    simp only [one_smul, smul_zero] at hv
    exact ⟨v, hv⟩
  | k' + 1, x, hx => by
    have hex : ∀ c : StrictChainP (ProperSetPart r) k', ∃ v : S, v.1 • x c = 0 := by
      intro c
      let xc : D.obj (c.1 0).1 := x c
      have hxc : LocalizedModule.mk xc (1 : S) = LocalizedModule.mk 0 1 :=
        (congrFun hx c).trans (LocalizedModule.zero_mk (1 : S)).symm
      rw [LocalizedModule.mk_eq] at hxc
      obtain ⟨v, hv⟩ := hxc
      simp only [one_smul, smul_zero] at hv
      exact ⟨v, hv⟩
    choose v hv using hex
    refine ⟨∏ c : StrictChainP (ProperSetPart r) k', v c, funext fun c => ?_⟩
    change (∏ c' : StrictChainP (ProperSetPart r) k', v c').1 • x c = 0
    rw [Submonoid.coe_finsetProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
      mul_comm, mul_smul, hv c, smul_zero]

private abbrev partDiagramTransportF {r : ℕ} (hr1 : 1 ≤ r) (PD : PartDiagram.{0, 0} (BaseRing r) r)
    (j : Fin ((r - 1) + 1)) : Type :=
  Transported (baseRingEquivPolyBase hr1) (PD.toPosetDiagram.cochainSpace ((r - 1) - j.1))

private noncomputable def partDiagramTransportDiff {r : ℕ} (hr1 : 1 ≤ r)
    (PD : PartDiagram.{0, 0} (BaseRing r) r) (j : Fin (r - 1)) :
    partDiagramTransportF hr1 PD j.succ →ₗ[PolyBase (r - 1)]
      partDiagramTransportF hr1 PD j.castSucc :=
  have hidx : ((r - 1) - j.succ.1) + 1 = (r - 1) - j.castSucc.1 := by
    simp only [Fin.val_succ, Fin.val_castSucc]; omega
  let step : PD.toPosetDiagram.cochainSpace ((r - 1) - j.succ.1) →ₗ[BaseRing r]
      PD.toPosetDiagram.cochainSpace ((r - 1) - j.castSucc.1) :=
    { toFun := fun x => hidx ▸ PD.toPosetDiagram.diff ((r - 1) - j.succ.1) x
      map_add' := fun x y => by
        rw [map_add]
        revert hidx; generalize (r - 1) - j.castSucc.1 = m; rintro rfl; rfl
      map_smul' := fun a x => by
        rw [map_smul]
        revert hidx; generalize (r - 1) - j.castSucc.1 = m; rintro rfl; rfl }
  Transported.map (e := baseRingEquivPolyBase hr1) step

/-- Punctured exactness of the transported complex `partDiagramTransportF` at every prime
`p ≠ maxIdeal (r - 1)`, deduced from stratum collapse (Lemma 5) and punctured exactness (Lemma 6). -/
private lemma partDiagram_hpunc {r : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 ≤ r)
    (PD : PartDiagram.{0, 0} (BaseRing r) r)
    (hcollapse_all : ∀ (pR : Ideal (BaseRing r)) [pR.IsPrime], pR ≠ baseMaxIdeal r →
      ∀ π : SetPart r,
        Function.Bijective
          ((localizedPartDiagram pR.primeCompl PD).map (inf_le_left : π ⊓ primePartition pR ≤ π))) :
    ∀ (j : Fin ((r - 1) + 1)) (p : Ideal (PolyBase (r - 1))) [p.IsPrime], p ≠ maxIdeal (r - 1) →
      Subsingleton (LocalizedModule p.primeCompl
        (HomologyMod (R := PolyBase (r - 1)) (partDiagramTransportF hr1 PD)
          (partDiagramTransportDiff hr1 PD) j)) := by
  let d := r - 1
  have hd : 1 ≤ d := by omega
  let e := baseRingEquivPolyBase hr1
  let D := PD.toPosetDiagram
  let F := partDiagramTransportF hr1 PD
  let dMap := partDiagramTransportDiff hr1 PD
  intro j p hp hne
  let pR : Ideal (BaseRing r) := Ideal.comap e.toRingHom p
  have hpR : pR.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have hpR_ne : pR ≠ baseMaxIdeal r := by
    intro heq
    apply hne
    have hmap : pR.map e.toRingHom = maxIdeal d := by
      rw [heq]; exact baseMaxIdeal_map_equiv hr1
    have hmap_p : pR.map e.toRingHom = p := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
      · intro y hy
        have hy' : e.symm y ∈ pR := by
          show e (e.symm y) ∈ p; simpa using hy
        have hmem := Ideal.mem_map_of_mem e.toRingHom hy'
        simpa using hmem
    exact hmap_p.symm.trans hmap
  let σ : ProperSetPart r :=
    ⟨primePartition pR, fun htop => hpR_ne ((primePartition_eq_top_iff hr1 pR).mp htop)⟩
  let D_loc : PartDiagram (BaseRing r) r := localizedPartDiagram pR.primeCompl PD
  have hcollapse : ∀ π : SetPart r, Function.Bijective (D_loc.map (inf_le_left : π ⊓ σ.1 ≤ π)) :=
    hcollapse_all pR hpR_ne
  obtain ⟨hloc_inj, hloc_ex, hloc_surj⟩ :=
    punctured_exactness_of_stratum_collapse hr2 D_loc σ hcollapse
  let locMap := localizedPartDiagram_locMap pR.primeCompl PD
  have hloc_diff : ∀ (k : ℕ) (x : D.cochainSpace k),
      locMap (k + 1) (D.diff k x) = D_loc.toPosetDiagram.diff k (locMap k x) :=
    localizedPartDiagram_locMap_diff pR.primeCompl PD
  have hclear : ∀ (k : ℕ) (w : D_loc.toPosetDiagram.cochainSpace k),
      ∃ (t : pR.primeCompl) (y : D.cochainSpace k), t.1 • w = locMap k y :=
    localizedPartDiagram_clear_denom pR.primeCompl PD
  have hker_loc : ∀ (k : ℕ) (x : D.cochainSpace k),
      locMap k x = 0 → ∃ v : pR.primeCompl, v.1 • x = 0 :=
    localizedPartDiagram_ker_locMap pR.primeCompl PD
  suffices hzero : ∀ u : LocalizedModule p.primeCompl (HomologyMod (R := PolyBase d) F dMap j), u = 0 from
    subsingleton_iff.mpr fun u₁ u₂ => (hzero u₁).trans (hzero u₂).symm
  intro u
  refine LocalizedModule.induction_on (fun q s => ?_) u
  refine Submodule.Quotient.induction_on _ q fun ⟨⟨z⟩, hz⟩ => ?_
  suffices hann : ∃ uR : pR.primeCompl,
      (⟨uR.1 • z⟩ : F j) ∈ boundSub (R := PolyBase d) F dMap j by
    obtain ⟨uR, huR⟩ := hann
    have huP : e uR.1 ∈ p.primeCompl := by
      intro hmem; exact uR.2 (show e uR.1 ∈ p from hmem)
    rw [← LocalizedModule.zero_mk (1 : p.primeCompl), LocalizedModule.mk_eq]
    refine ⟨⟨e uR.1, huP⟩, ?_⟩
    simp only [one_smul, smul_zero]
    change Submodule.Quotient.mk
      (⟨(e uR.1) • (⟨z⟩ : F j), Submodule.smul_mem _ _ hz⟩ : cycleSub (R := PolyBase d) F dMap j) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change (⟨e.symm (e uR.1) • z⟩ : F j) ∈ boundSub (R := PolyBase d) F dMap j
    simpa using huR
  rcases j with ⟨_ | j', hj'⟩
  · have hk1 : (r - 2) + 1 = d - (⟨0, hj'⟩ : Fin (d + 1)).1 := by simp [d]; omega
    obtain ⟨w_loc, hw_loc⟩ := hloc_surj (locMap ((r - 2) + 1) (hk1.symm ▸ z))
    obtain ⟨T, w, hTw⟩ := hclear (r - 2) w_loc
    have hloc_eq : locMap ((r - 2) + 1) (D.diff (r - 2) w - T.1 • (hk1.symm ▸ z)) = 0 := by
      rw [map_sub, map_smul, hloc_diff, ← hTw, map_smul, hw_loc, sub_self]
    obtain ⟨V, hV⟩ := hker_loc ((r - 2) + 1) (D.diff (r - 2) w - T.1 • (hk1.symm ▸ z)) hloc_eq
    rw [smul_sub, sub_eq_zero, ← mul_smul] at hV
    refine ⟨V * T, ?_⟩
    simp only [boundSub, show 0 < r - 1 by omega, ↓reduceDIte, LinearMap.mem_range]
    have hsucc : d - (⟨0, hd⟩ : Fin d).succ.1 = r - 2 := by simp [d]; omega
    refine ⟨⟨hsucc.symm ▸ (V.1 • w)⟩, ?_⟩
    apply congrArg Transported.mk
    change _ = (V.1 * T.1) • z
    have htr2 : ∀ (m n : ℕ) (hm : m = r - 2) (hn : (r - 2) + 1 = n) (hmn : m + 1 = n)
        (u : D.cochainSpace (r - 2)) (z' : D.cochainSpace n),
        D.diff (r - 2) u = (V.1 * T.1) • (hn.symm ▸ z') →
        hmn ▸ D.diff m (hm.symm ▸ u) = (V.1 * T.1) • z' := by
      rintro _ _ rfl rfl _ u z' hu; exact hu
    refine htr2 (d - (⟨0, hd⟩ : Fin d).succ.1) (d - (⟨0, hj'⟩ : Fin (d + 1)).1) hsucc hk1 _ (V.1 • w) z ?_
    rw [map_smul, hV]
  · have hstep : D.diff (d - (j' + 1)) z = 0 := by
      have hv : (dMap ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ ⟨z⟩).val = 0 := congrArg Transported.val hz
      dsimp only [dMap, partDiagramTransportDiff, Transported.map_apply] at hv
      have : ∀ (a b : ℕ) (h : a + 1 = b) (w : D.cochainSpace (a + 1)),
          (h ▸ w : D.cochainSpace b) = 0 → w = 0 := by
        rintro a _ rfl w hw; exact hw
      exact this _ _ _ _ hv
    by_cases hjd : j' + 1 = d
    · have hdj : d - (j' + 1) = 0 := by omega
      have hdiff0 : D.diff 0 (hdj ▸ z) = 0 := by
        have htr : ∀ (m : ℕ) (hm : m = 0) (y : D.cochainSpace m),
            D.diff m y = 0 → D.diff 0 (hm ▸ y) = 0 := by
          rintro _ rfl y hy; exact hy
        exact htr _ hdj z hstep
      have hloc0 : D_loc.toPosetDiagram.diff 0 (locMap 0 (hdj ▸ z)) = 0 := by
        rw [← hloc_diff, hdiff0, map_zero]
      have hzloc : locMap 0 (hdj ▸ z) = 0 := hloc_inj (hloc0.trans (map_zero _).symm)
      obtain ⟨v, hv⟩ := hker_loc 0 (hdj ▸ z) hzloc
      have hvz : v.1 • z = 0 := by
        have htr : ∀ (m : ℕ) (hm : m = 0) (u : D.cochainSpace m),
            v.1 • (hm ▸ u) = 0 → v.1 • u = 0 := by
          rintro _ rfl u hu; exact hu
        exact htr _ hdj z hv
      refine ⟨v, ?_⟩
      rw [hvz]
      exact Submodule.zero_mem _
    · let k := d - (j' + 1) - 1
      have hk1 : k + 1 = d - (j' + 1) := by omega
      have hz_ker : D.diff (k + 1) (hk1.symm ▸ z) = 0 := by
        have htr : ∀ (m : ℕ) (hm : k + 1 = m) (u : D.cochainSpace m),
            D.diff m u = 0 → D.diff (k + 1) (hm.symm ▸ u) = 0 := by
          rintro _ rfl u hu; exact hu
        exact htr _ hk1 z hstep
      have hloc_ker : locMap (k + 1) (hk1.symm ▸ z) ∈
          LinearMap.ker (D_loc.toPosetDiagram.diff (k + 1)) := by
        rw [LinearMap.mem_ker, ← hloc_diff, hz_ker, map_zero]
      rw [hloc_ex k] at hloc_ker
      obtain ⟨w_loc, hw_loc⟩ := hloc_ker
      obtain ⟨T, w, hTw⟩ := hclear k w_loc
      have hloc_eq : locMap (k + 1) (D.diff k w - T.1 • (hk1.symm ▸ z)) = 0 := by
        rw [map_sub, map_smul, hloc_diff, ← hTw, map_smul, hw_loc, sub_self]
      obtain ⟨V, hV⟩ := hker_loc (k + 1) (D.diff k w - T.1 • (hk1.symm ▸ z)) hloc_eq
      rw [smul_sub, sub_eq_zero, ← mul_smul] at hV
      refine ⟨V * T, ?_⟩
      simp only [boundSub, show j' + 1 < r - 1 by omega, ↓reduceDIte, LinearMap.mem_range]
      have hsucc : d - (⟨j' + 1, by omega⟩ : Fin d).succ.1 = k := by simp [k]; omega
      refine ⟨⟨hsucc.symm ▸ (V.1 • w)⟩, ?_⟩
      apply congrArg Transported.mk
      change _ = (V.1 * T.1) • z
      have htr2 : ∀ (m n : ℕ) (hm : m = k) (hn : k + 1 = n) (hmn : m + 1 = n)
          (u : D.cochainSpace k) (z' : D.cochainSpace n),
          D.diff k u = (V.1 * T.1) • (hn.symm ▸ z') →
          hmn ▸ D.diff m (hm.symm ▸ u) = (V.1 * T.1) • z' := by
        rintro _ _ rfl rfl _ u z' hu; exact hu
      refine htr2 (d - (⟨j' + 1, by omega⟩ : Fin d).succ.1) (d - (j' + 1)) hsucc hk1 _ (V.1 • w) z ?_
      rw [map_smul, hV]

private lemma finite_of_surjective_quotient_C {R : Type*} [CommRing R] [Algebra ℂ R]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module ℂ N]
    (K : Submodule R M) (hfin : Module.Finite ℂ (M ⧸ K))
    (f : M →ₗ[ℂ] N) (hf_surj : Function.Surjective f) (hf_ker : ∀ x ∈ K, f x = 0) :
    Module.Finite ℂ N := by
  let g : (M ⧸ K) →ₗ[ℂ] N :=
    { toFun := fun q => Quotient.liftOn' q f (fun a b hab => by
        have h0 := hf_ker (a - b) ((Submodule.quotientRel_def K).mp hab)
        rw [map_sub, sub_eq_zero] at h0
        exact h0)
      map_add' := fun q₁ q₂ =>
        Submodule.Quotient.induction_on K q₁ fun _ =>
        Submodule.Quotient.induction_on K q₂ fun _ => map_add f _ _
      map_smul' := fun c q => Submodule.Quotient.induction_on K q fun _ => map_smul f c _ }
  have hg_surj : Function.Surjective g := fun y => by
    obtain ⟨x, rfl⟩ := hf_surj y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact Module.Finite.of_surjective g hg_surj

/-- Polymorphic depth-acyclicity reduction for an arbitrary `PartDiagram (BaseRing r) r` whose
cochain spaces are finitely generated free over `BaseRing r` and whose localizations away from
`baseMaxIdeal r` satisfy stratum collapse. -/
private theorem partDiagram_acyclic_and_finite {r : ℕ} (hr2 : 2 ≤ r)
    (PD : PartDiagram.{0, 0} (BaseRing r) r)
    [Module ℂ PD.toPosetDiagram.topObj] [IsScalarTower ℂ (BaseRing r) PD.toPosetDiagram.topObj]
    [∀ π, Module ℂ (PD.toPosetDiagram.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (PD.toPosetDiagram.obj π)]
    (hfree : ∀ k : ℕ,
      Module.Free (BaseRing r) (PD.toPosetDiagram.cochainSpace k) ∧
      Module.Finite (BaseRing r) (PD.toPosetDiagram.cochainSpace k))
    (hcollapse_all : ∀ (pR : Ideal (BaseRing r)) [pR.IsPrime], pR ≠ baseMaxIdeal r →
      ∀ π : SetPart r,
        Function.Bijective
          ((localizedPartDiagram pR.primeCompl PD).map (inf_le_left : π ⊓ primePartition pR ≤ π))) :
    let D := PD.toPosetDiagram
    Function.Injective (D.diff 0) ∧
    (∀ k : ℕ, k + 1 < r - 1 → LinearMap.ker (D.diff (k + 1)) = LinearMap.range (D.diff k)) ∧
    Module.Finite ℂ (D.cochainSpace ((r - 2) + 1) ⧸ LinearMap.range (D.diff (r - 2))) := by
  have hr1 : 1 ≤ r := by omega
  let d := r - 1
  have hd : 1 ≤ d := by omega
  let D := PD.toPosetDiagram
  let F := partDiagramTransportF hr1 PD
  let dMap := partDiagramTransportDiff hr1 PD
  have hFfree : ∀ j : Fin ((r - 1) + 1), Module.Free (PolyBase (r - 1)) (partDiagramTransportF hr1 PD j) :=
    fun j =>
      letI : Module.Free (BaseRing r) (D.cochainSpace ((r - 1) - j.1)) := (hfree ((r - 1) - j.1)).1
      Transported.free
  have hFfin : ∀ j : Fin ((r - 1) + 1), Module.Finite (PolyBase (r - 1)) (partDiagramTransportF hr1 PD j) :=
    fun j =>
      letI : Module.Finite (BaseRing r) (D.cochainSpace ((r - 1) - j.1)) := (hfree ((r - 1) - j.1)).2
      Transported.finite
  have hcomp : ∀ (j : ℕ) (hj : j + 1 < r - 1),
      (partDiagramTransportDiff hr1 PD ⟨j, by omega⟩).comp
        (partDiagramTransportDiff hr1 PD ⟨j + 1, hj⟩) = 0 := by
    intro j hj
    apply LinearMap.ext; intro ⟨x⟩
    apply congrArg Transported.mk
    change _ = (0 : D.cochainSpace ((r - 1) - j))
    have h1 : (r - 1) - (j + 1 + 1) + 1 = (r - 1) - (j + 1) := by omega
    have h2 : (r - 1) - (j + 1) + 1 = (r - 1) - j := by omega
    have hdd := LinearMap.congr_fun (D.diff_comp_diff ((r - 1) - (j + 1 + 1))) x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
    have htr : ∀ (a b c : ℕ) (hab : a + 1 = b) (hbc : b + 1 = c) (y : D.cochainSpace a),
        D.diff (a + 1) (D.diff a y) = 0 →
        hbc ▸ D.diff b (hab ▸ D.diff a y) = (0 : D.cochainSpace c) := by
      rintro a _ _ rfl rfl y hy; exact hy
    exact htr ((r - 1) - (j + 1 + 1)) ((r - 1) - (j + 1)) ((r - 1) - j) h1 h2 x hdd
  -- Apply Lemma 7 (`depth_acyclicity`) with `partDiagram_hpunc`!
  obtain ⟨hacyc, hfin0⟩ := @depth_acyclicity (r - 1) hd (partDiagramTransportF hr1 PD)
    (fun _ => Transported.instAddCommGroup)
    (fun _ => Transported.instModuleC)
    (fun _ => Transported.instModuleS)
    (fun _ => Transported.instIsScalarTower)
    hFfree hFfin (partDiagramTransportDiff hr1 PD) hcomp
    (partDiagram_hpunc hr1 hr2 PD hcollapse_all)
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Injectivity of `D.diff 0`: from `Subsingleton (HomologyMod F dMap ⟨d, _⟩)`!
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    let jTop : Fin (d + 1) := ⟨(d - 1) + 1, by omega⟩
    have hdj : d - jTop.1 = 0 := by simp [jTop]; omega
    have hx_cyc : (⟨hdj.symm ▸ x⟩ : F jTop) ∈ cycleSub (R := PolyBase d) F dMap jTop := by
      change dMap ⟨d - 1, by omega⟩ ⟨hdj.symm ▸ x⟩ = 0
      apply congrArg Transported.mk
      have htr : ∀ (a b : ℕ) (ha : a = 0) (hab : a + 1 = b) (y : D.cochainSpace 0),
          D.diff 0 y = 0 → hab ▸ D.diff a (ha.symm ▸ y) = (0 : D.cochainSpace b) := by
        rintro _ _ rfl rfl y hy; exact hy
      exact htr _ _ hdj _ x hx
    have hsub := hacyc jTop (by simp [jTop])
    have hq0 : (Submodule.Quotient.mk ⟨⟨hdj.symm ▸ x⟩, hx_cyc⟩ : HomologyMod (R := PolyBase d) F dMap jTop) = 0 :=
      Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq0
    have hbot : boundSub (R := PolyBase d) F dMap jTop = ⊥ := by
      simp [boundSub, jTop]; omega
    rw [hbot, Submodule.mem_bot] at hq0
    have hx0 := congrArg Transported.val hq0
    change hdj.symm ▸ x = 0 at hx0
    have htr0 : ∀ (m : ℕ) (hm : m = 0) (y : D.cochainSpace 0),
        (hm.symm ▸ y : D.cochainSpace m) = 0 → y = 0 := by rintro _ rfl y hy; exact hy
    exact htr0 _ hdj x hx0
  · -- (2) Exactness `ker (D.diff (k + 1)) = range (D.diff k)` for `k + 1 < d`:
    intro k hk
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      let jK : Fin (d + 1) := ⟨(d - (k + 1) - 1) + 1, by omega⟩
      have hdj : d - jK.1 = k + 1 := by simp [jK]; omega
      have hx_cyc : (⟨hdj.symm ▸ x⟩ : F jK) ∈ cycleSub (R := PolyBase d) F dMap jK := by
        change dMap ⟨d - (k + 1) - 1, by omega⟩ ⟨hdj.symm ▸ x⟩ = 0
        apply congrArg Transported.mk
        have htr : ∀ (a b : ℕ) (ha : a = k + 1) (hab : a + 1 = b) (y : D.cochainSpace (k + 1)),
            D.diff (k + 1) y = 0 → hab ▸ D.diff a (ha.symm ▸ y) = (0 : D.cochainSpace b) := by
          rintro _ _ rfl rfl y hy; exact hy
        exact htr _ _ hdj _ x hx
      have hsub := hacyc jK (by simp [jK])
      have hq0 : (Submodule.Quotient.mk ⟨⟨hdj.symm ▸ x⟩, hx_cyc⟩ : HomologyMod (R := PolyBase d) F dMap jK) = 0 :=
        Subsingleton.elim _ _
      rw [Submodule.Quotient.mk_eq_zero] at hq0
      change (⟨hdj.symm ▸ x⟩ : F jK) ∈ boundSub (R := PolyBase d) F dMap jK at hq0
      simp only [boundSub, show jK.1 < r - 1 by simp [jK]; omega, ↓reduceDIte, LinearMap.mem_range] at hq0
      obtain ⟨⟨y⟩, hy⟩ := hq0
      have hyv := congrArg Transported.val hy
      dsimp only [dMap, partDiagramTransportDiff, Transported.map_apply] at hyv
      have hsucc : d - (⟨jK.1, by simp [jK]; omega⟩ : Fin d).succ.1 = k := by simp [jK]; omega
      refine ⟨hsucc ▸ y, ?_⟩
      have htr : ∀ (a b : ℕ) (ha : a = k) (hb : b = k + 1) (hab : a + 1 = b)
          (u : D.cochainSpace a) (v : D.cochainSpace (k + 1)),
          hab ▸ D.diff a u = hb.symm ▸ v → D.diff k (ha ▸ u) = v := by
        rintro _ _ rfl rfl _ u v huv; exact huv
      exact htr _ _ hsucc hdj _ y x hyv
    · rintro x ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (D.diff_comp_diff k) y
  · -- (3) `Module.Finite ℂ (D.cochainSpace ((r - 2) + 1) ⧸ LinearMap.range (D.diff (r - 2)))` from `hfin0`!
    have hdj0 : (r - 1) - (0 : Fin ((r - 1) + 1)).1 = (r - 2) + 1 := by simp; omega
    have hcyc_top : cycleSub (R := PolyBase (r - 1)) F dMap 0 = ⊤ := rfl
    let toQ : cycleSub (R := PolyBase (r - 1)) F dMap 0 →ₗ[ℂ]
        (D.cochainSpace ((r - 2) + 1) ⧸ LinearMap.range (D.diff (r - 2))) :=
      { toFun := fun x => Submodule.Quotient.mk (hdj0 ▸ x.1.val)
        map_add' := fun x y => by
          change Submodule.Quotient.mk (hdj0 ▸ (x.1.val + y.1.val)) = _
          have htr : ∀ (m : ℕ) (hm : m = (r - 2) + 1) (a b : D.cochainSpace m),
              hm ▸ (a + b) = (hm ▸ a) + (hm ▸ b) := by rintro _ rfl a b; rfl
          rw [htr _ hdj0, Submodule.Quotient.mk_add]
        map_smul' := fun c x => by
          change Submodule.Quotient.mk (hdj0 ▸ (c • x.1.val)) = _
          have htr : ∀ (m : ℕ) (hm : m = (r - 2) + 1) (a : D.cochainSpace m),
              hm ▸ (c • a) = c • (hm ▸ a) := by rintro _ rfl a; rfl
          rw [htr _ hdj0, Submodule.Quotient.mk_smul]; rfl }
    refine finite_of_surjective_quotient_C
      ((boundSub (R := PolyBase (r - 1)) F dMap 0).comap
        (cycleSub (R := PolyBase (r - 1)) F dMap 0).subtype)
      hfin0 toQ ?_ ?_
    · intro q
      refine Submodule.Quotient.induction_on _ q fun z => ?_
      refine ⟨⟨⟨hdj0.symm ▸ z⟩, by rw [hcyc_top]; trivial⟩, ?_⟩
      have htr : ∀ (m : ℕ) (hm : m = (r - 2) + 1) (y : D.cochainSpace ((r - 2) + 1)),
          hm ▸ (hm.symm ▸ y : D.cochainSpace m) = y := by rintro _ rfl _; rfl
      exact congrArg Submodule.Quotient.mk (htr _ hdj0 z)
    · intro x hx
      rw [Submodule.mem_comap] at hx
      change Submodule.Quotient.mk (hdj0 ▸ x.1.val) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      simp only [boundSub, Nat.zero_mod, show 0 < r - 1 by omega, ↓reduceDIte] at hx
      obtain ⟨⟨y⟩, hy⟩ := hx
      have hyv := congrArg Transported.val hy
      dsimp only [dMap, partDiagramTransportDiff, Transported.map_apply] at hyv
      have hsucc : (r - 1) - (⟨0, by omega⟩ : Fin (r - 1)).succ.1 = r - 2 := by simp; omega
      refine ⟨hsucc ▸ y, ?_⟩
      have htr' : ∀ (a b : ℕ) (ha : a = r - 2) (hb : b = (r - 2) + 1) (hab : a + 1 = b)
          (u : D.cochainSpace a) (v : D.cochainSpace b),
          hab ▸ D.diff a u = v → D.diff (r - 2) (ha ▸ u) = hb ▸ v := by
        rintro _ _ rfl rfl _ u v huv; exact huv
      exact htr' _ _ hsucc hdj0 _ y x.1.val hyv

/-- **Core Acyclicity and Finite-Dimensionality Theorem for `C^•(procesiPartDiagram)` (`r ≥ 2`)**:
Combining Lemma 4 (global freeness), Lemma 5 (stratum collapse), Lemma 6 (punctured exactness),
and Lemma 7 (depth acyclicity over `PolyBase (r - 1)`):
1. `diff 0` is injective,
2. `ker (diff (k + 1)) = range (diff k)` for every `k < r - 2`,
3. `H^{r - 2}(C^•) = cochainSpace (r - 1) ⧸ range (diff (r - 2))` is finite-dimensional over `ℂ`! -/
theorem procesiComplex_acyclic_and_finite {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr2 : 2 ≤ r) (lam : Fin r → IntPartition) :
    let D := (procesiPartDiagram H (by omega : 1 ≤ r) lam).toPosetDiagram
    Function.Injective (D.diff 0) ∧
    (∀ k : ℕ, k + 1 < r - 1 → LinearMap.ker (D.diff (k + 1)) = LinearMap.range (D.diff k)) ∧
    Module.Finite ℂ (D.cochainSpace ((r - 2) + 1) ⧸ LinearMap.range (D.diff (r - 2))) := by
  have hr1 : 1 ≤ r := by omega
  refine partDiagram_acyclic_and_finite hr2 (procesiPartDiagram H hr1 lam)
    (procesiCochain_free_finite H hr1 lam) ?_
  intro pR _ _ π
  refine localizedModule_map_bijective_of_smul_eq (fun _ => Iff.rfl)
    ((procesiPartDiagram H hr1 lam).map (inf_le_left : π ⊓ primePartition pR ≤ π))
    (partAlgIncl_stratum_collapse H hr1 lam pR π)
    (procesiPartDiagram_map_apply H hr1 lam (inf_le_left : π ⊓ primePartition pR ≤ π)) ?_ ?_
  · intro a x; funext L; rfl
  · intro a y; funext L; rfl

/-! ## Section 3: Top Cohomology `BigradedRep` (`r ≥ 2`), Theorem 1, and Corollary 2 -/

private noncomputable def quotientMapC {R M : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup M]
    [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    (N : Submodule R M) (f : M →ₗ[ℂ] M) (hf : ∀ x ∈ N, f x ∈ N) :
    (M ⧸ N) →ₗ[ℂ] (M ⧸ N) where
  toFun := Quotient.lift (fun x => Submodule.Quotient.mk (f x)) (fun x y hxy => by
    have hsub : x - y ∈ N := (Submodule.Quotient.eq N).mp (Quotient.sound hxy)
    exact (Submodule.Quotient.eq N).mpr (by rw [← map_sub]; exact hf _ hsub))
  map_add' x y := Quotient.inductionOn₂' x y fun a b => by
    change Submodule.Quotient.mk (f (a + b)) =
      Submodule.Quotient.mk (f a) + Submodule.Quotient.mk (f b)
    rw [map_add]; rfl
  map_smul' c x := Quotient.inductionOn' x fun a => by
    change Submodule.Quotient.mk (f (c • a)) = c • Submodule.Quotient.mk (f a)
    rw [map_smul]; rfl

private def bigradedRepCast {n : ℕ} {A B : BigradedRep n} (h : A = B) (q t : ℕ) :
    A.space q t ≃ₗ[ℂ] B.space q t :=
  h ▸ LinearEquiv.refl ℂ (A.space q t)

private lemma bigradedRepCast_rep {n : ℕ} {A B : BigradedRep n} (h : A = B) (q t : ℕ)
    (g : Equiv.Perm (Fin n)) (v : A.space q t) :
    bigradedRepCast h q t (A.rep q t g v) = B.rep q t g (bigradedRepCast h q t v) := by
  subst h; rfl

private lemma bigradedRepCast_symm_rep {n : ℕ} {A B : BigradedRep n} (h : A = B) (q t : ℕ)
    (g : Equiv.Perm (Fin n)) (v : B.space q t) :
    (bigradedRepCast h q t).symm (B.rep q t g v) = A.rep q t g ((bigradedRepCast h q t).symm v) := by
  subst h; rfl

private lemma bigradedRepCast_apply_symm {n : ℕ} {A B : BigradedRep n} (h₁ h₂ : A = B) (q t : ℕ)
    (v : B.space q t) :
    bigradedRepCast h₁ q t ((bigradedRepCast h₂ q t).symm v) = v := by
  subst h₁; rfl

private lemma linearMap_conj_inter {n : ℕ} {M₁ M₂ N₁ N₂ : BigradedRep.{0} n}
    (h₁ : M₁ = N₁) (h₂ : M₂ = N₂) (q t : ℕ)
    (f : N₁.space q t →ₗ[ℂ] N₂.space q t)
    (hf : ∀ g w, f (N₁.rep q t g w) = N₂.rep q t g (f w))
    (g : Equiv.Perm (Fin n)) (v : M₁.space q t) :
    ((bigradedRepCast h₂ q t).symm.toLinearMap.comp (f.comp (bigradedRepCast h₁ q t).toLinearMap))
        (M₁.rep q t g v) =
      M₂.rep q t g
        (((bigradedRepCast h₂ q t).symm.toLinearMap.comp (f.comp (bigradedRepCast h₁ q t).toLinearMap)) v) := by
  subst h₁; subst h₂; exact hf g v

private lemma linearMap_conj_inj_cast {n : ℕ} {M₁ M₂ N₁ N₂ : BigradedRep.{0} n}
    (h₁ : M₁ = N₁) (h₂ : M₂ = N₂) (q t : ℕ)
    (f : N₁.space q t →ₗ[ℂ] N₂.space q t) (hf : Function.Injective f) :
    Function.Injective
      ((bigradedRepCast h₂ q t).symm.toLinearMap.comp (f.comp (bigradedRepCast h₁ q t).toLinearMap)) := by
  subst h₁; subst h₂; exact hf

private lemma linearMap_conj_surj_cast {n : ℕ} {M₁ M₂ N₁ N₂ : BigradedRep.{0} n}
    (h₁ : M₁ = N₁) (h₂ : M₂ = N₂) (q t : ℕ)
    (f : N₁.space q t →ₗ[ℂ] N₂.space q t) (hf : Function.Surjective f) :
    Function.Surjective
      ((bigradedRepCast h₂ q t).symm.toLinearMap.comp (f.comp (bigradedRepCast h₁ q t).toLinearMap)) := by
  subst h₁; subst h₂; exact hf

noncomputable def quotientPieceRep {r : ℕ} {hr : 1 ≤ r} {Γ : Type*} [Group Γ]
    {M : Type} [AddCommGroup M] [Module (BaseRing r) M] [Module ℂ M]
    [IsScalarTower ℂ (BaseRing r) M]
    (G : Bigrading hr M) (K : Submodule (BaseRing r) M)
    (hK_comp : ∀ q t x, x ∈ K → G.comp q t x ∈ K)
    (act : Γ → M →ₗ[ℂ] M)
    (hact_K : ∀ g x, x ∈ K → act g x ∈ K)
    (hact_piece : ∀ g q t {x}, x ∈ G.piece q t → act g x ∈ G.piece q t)
    (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (q t : ℕ) :
    Representation ℂ Γ ((G.quotient K hK_comp).piece q t) :=
  let actQ : Γ → (M ⧸ K) →ₗ[ℂ] (M ⧸ K) := fun g => quotientMapC K (act g) (hact_K g)
  { toFun := fun g =>
      { toFun := fun y => ⟨actQ g y.1, by
          rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩
          rw [← hxy]
          exact Submodule.mem_map.mpr ⟨act g x, hact_piece g _ _ hx, rfl⟩⟩
        map_add' := fun y₁ y₂ => Subtype.ext (map_add (actQ g) y₁.1 y₂.1)
        map_smul' := fun c y => Subtype.ext (map_smul (actQ g) c y.1) }
    map_one' := LinearMap.ext fun y => Subtype.ext (by
      change actQ 1 y.1 = y.1
      rcases Submodule.mem_map.mp y.2 with ⟨x, _, hxy⟩
      rw [← hxy]
      exact congrArg Submodule.Quotient.mk (hact_one x))
    map_mul' := fun g₁ g₂ => LinearMap.ext fun y => Subtype.ext (by
      change actQ (g₁ * g₂) y.1 = actQ g₁ (actQ g₂ y.1)
      rcases Submodule.mem_map.mp y.2 with ⟨x, _, hxy⟩
      rw [← hxy]
      exact congrArg Submodule.Quotient.mk (hact_mul g₁ g₂ x)) }

lemma quotientPieceRep_eq_of_act_eq {r : ℕ} {hr : 1 ≤ r} {Γ₁ Γ₂ : Type*}
    [Group Γ₁] [Group Γ₂]
    {M : Type} [AddCommGroup M] [Module (BaseRing r) M] [Module ℂ M]
    [IsScalarTower ℂ (BaseRing r) M]
    (G : Bigrading hr M) (K : Submodule (BaseRing r) M)
    (hK_comp : ∀ q t x, x ∈ K → G.comp q t x ∈ K)
    (act₁ : Γ₁ → M →ₗ[ℂ] M) (hact₁_K : ∀ g x, x ∈ K → act₁ g x ∈ K)
    (hact₁_piece : ∀ g q t {x}, x ∈ G.piece q t → act₁ g x ∈ G.piece q t)
    (hact₁_one : ∀ x, act₁ 1 x = x) (hact₁_mul : ∀ g₁ g₂ x, act₁ (g₁ * g₂) x = act₁ g₁ (act₁ g₂ x))
    (act₂ : Γ₂ → M →ₗ[ℂ] M) (hact₂_K : ∀ g x, x ∈ K → act₂ g x ∈ K)
    (hact₂_piece : ∀ g q t {x}, x ∈ G.piece q t → act₂ g x ∈ G.piece q t)
    (hact₂_one : ∀ x, act₂ 1 x = x) (hact₂_mul : ∀ g₁ g₂ x, act₂ (g₁ * g₂) x = act₂ g₁ (act₂ g₂ x))
    (q t : ℕ) (g₁ : Γ₁) (g₂ : Γ₂) (heq : ∀ x, act₁ g₁ x = act₂ g₂ x) :
    quotientPieceRep G K hK_comp act₁ hact₁_K hact₁_piece hact₁_one hact₁_mul q t g₁ =
      quotientPieceRep G K hK_comp act₂ hact₂_K hact₂_piece hact₂_one hact₂_mul q t g₂ := by
  apply LinearMap.ext; intro y; apply Subtype.ext
  change quotientMapC K (act₁ g₁) (hact₁_K g₁) y.1 = quotientMapC K (act₂ g₂) (hact₂_K g₂) y.1
  rcases Submodule.mem_map.mp y.2 with ⟨x, _, hxy⟩
  rw [← hxy]
  exact congrArg Submodule.Quotient.mk (heq x)

private noncomputable def quotientBigradedRep {r n : ℕ} {hr : 1 ≤ r}
    {M : Type} [AddCommGroup M] [Module (BaseRing r) M] [Module ℂ M]
    [IsScalarTower ℂ (BaseRing r) M]
    (G : Bigrading hr M) (K : Submodule (BaseRing r) M)
    (hK_comp : ∀ q t x, x ∈ K → G.comp q t x ∈ K)
    (hfin_piece : ∀ q t, Module.Finite ℂ (G.piece q t))
    (act : Equiv.Perm (Fin n) → M →ₗ[ℂ] M)
    (hact_K : ∀ g x, x ∈ K → act g x ∈ K)
    (hact_piece : ∀ g q t {x}, x ∈ G.piece q t → act g x ∈ G.piece q t)
    (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x)) :
    BigradedRep.{0} n :=
  let Gquot : Bigrading hr (M ⧸ K) := G.quotient K hK_comp
  { space := fun q t => Gquot.piece q t
    finite := fun q t => by
      have _ : Module.Finite ℂ (G.piece q t) := hfin_piece q t
      let f : G.piece q t →ₗ[ℂ] Gquot.piece q t :=
        { toFun := fun x => ⟨Submodule.Quotient.mk x.1, Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ => Subtype.ext rfl
          map_smul' := fun _ _ => Subtype.ext rfl }
      refine Module.Finite.of_surjective f ?_
      rintro ⟨y, hy⟩
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    rep := quotientPieceRep G K hK_comp act hact_K hact_piece hact_one hact_mul }

private noncomputable def posetTopCohomBigradedRep {r n : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 ≤ r) {P : Type}
    [PartialOrder P] [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (G : ∀ k, Bigrading hr1 (D.cochainSpace k))
    (hfin_piece : ∀ k q t, Module.Finite ℂ ((G k).piece q t))
    (act : ∀ k, Equiv.Perm (Fin n) → D.cochainSpace k →ₗ[ℂ] D.cochainSpace k)
    (hact_piece : ∀ k g q t {x}, x ∈ (G k).piece q t → act k g x ∈ (G k).piece q t)
    (hact_one : ∀ k x, act k 1 x = x)
    (hact_mul : ∀ k g₁ g₂ x, act k (g₁ * g₂) x = act k g₁ (act k g₂ x))
    (hdiff_comp : ∀ k q t x, (G (k + 1)).comp q t (D.diff k x) = D.diff k ((G k).comp q t x))
    (hdiff_perm : ∀ k g x, D.diff k (act k g x) = act (k + 1) g (D.diff k x)) :
    BigradedRep.{0} n :=
  have hr_eq : (r - 2) + 1 = r - 1 := by omega
  let dLast : D.cochainSpace (r - 2) →ₗ[BaseRing r] D.cochainSpace (r - 1) :=
    { toFun := fun x => hr_eq ▸ D.diff (r - 2) x
      map_add' := fun x y => by rw [map_add]; revert hr_eq; generalize r - 1 = m; rintro rfl; rfl
      map_smul' := fun a x => by rw [map_smul]; revert hr_eq; generalize r - 1 = m; rintro rfl; rfl }
  have hdLast_comp : ∀ q t x, (G (r - 1)).comp q t (dLast x) = dLast ((G (r - 2)).comp q t x) :=
    fun q t x => by
      have htr : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (y : D.cochainSpace m₁),
          (G m₂).comp q t (h ▸ y) = h ▸ ((G m₁).comp q t y) := by
        rintro _ _ rfl y; rfl
      exact (htr ((r - 2) + 1) (r - 1) hr_eq (D.diff (r - 2) x)).trans
        (congrArg (hr_eq ▸ ·) (hdiff_comp (r - 2) q t x))
  have hdLast_perm : ∀ g x, dLast (act (r - 2) g x) = act (r - 1) g (dLast x) := fun g x => by
    have htr : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (y : D.cochainSpace m₁),
        h ▸ act m₁ g y = act m₂ g (h ▸ y) := by
      rintro _ _ rfl y; rfl
    exact (congrArg (hr_eq ▸ ·) (hdiff_perm (r - 2) g x)).trans
      (htr ((r - 2) + 1) (r - 1) hr_eq (D.diff (r - 2) x))
  quotientBigradedRep (G (r - 1)) (LinearMap.range dLast)
    (fun q t _ hy => by
      obtain ⟨x, rfl⟩ := hy
      exact ⟨(G (r - 2)).comp q t x, (hdLast_comp q t x).symm⟩)
    (hfin_piece (r - 1))
    (act (r - 1))
    (fun g _ hy => by
      obtain ⟨x, rfl⟩ := hy
      exact ⟨act (r - 2) g x, hdLast_perm g x⟩)
    (fun g q t _ hx => hact_piece (r - 1) g q t hx)
    (hact_one (r - 1))
    (hact_mul (r - 1))

private theorem posetTopCohom_frobSeries_alt {r n : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 ≤ r) {P : Type}
    [PartialOrder P] [Fintype P] [DecidableEq P]
    (D : PosetDiagram (BaseRing r) P)
    [Module ℂ D.topObj] [IsScalarTower ℂ (BaseRing r) D.topObj]
    [∀ π, Module ℂ (D.obj π)] [∀ π, IsScalarTower ℂ (BaseRing r) (D.obj π)]
    (G : ∀ k, Bigrading hr1 (D.cochainSpace k))
    (hfin_piece : ∀ k q t, Module.Finite ℂ ((G k).piece q t))
    (act : ∀ k, Equiv.Perm (Fin n) → D.cochainSpace k →ₗ[ℂ] D.cochainSpace k)
    (hact_piece : ∀ k g q t {x}, x ∈ (G k).piece q t → act k g x ∈ (G k).piece q t)
    (hact_one : ∀ k x, act k 1 x = x)
    (hact_mul : ∀ k g₁ g₂ x, act k (g₁ * g₂) x = act k g₁ (act k g₂ x))
    (hdiff_piece : ∀ k q t {x}, x ∈ (G k).piece q t → D.diff k x ∈ (G (k + 1)).piece q t)
    (hdiff_comp : ∀ k q t x, (G (k + 1)).comp q t (D.diff k x) = D.diff k ((G k).comp q t x))
    (hdiff_perm : ∀ k g x, D.diff k (act k g x) = act (k + 1) g (D.diff k x))
    (hinj0 : Function.Injective (D.diff 0))
    (hexact : ∀ k : ℕ, k + 1 < r - 1 → LinearMap.ker (D.diff (k + 1)) = LinearMap.range (D.diff k)) :
    ∑ k : Fin r, ((-1 : ℤ) ^ (k : ℕ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
        (posetCochainBigradedRep D G hfin_piece act hact_piece hact_one hact_mul k.1).frobSeries +
      ((-1 : ℤ) ^ r : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
        (posetTopCohomBigradedRep hr1 hr2 D G hfin_piece act hact_piece hact_one hact_mul
          hdiff_comp hdiff_perm).frobSeries = 0 := by
  have hr_eq : (r - 2) + 1 = r - 1 := by omega
  let repC := posetCochainBigradedRep D G hfin_piece act hact_piece hact_one hact_mul
  let repM := posetTopCohomBigradedRep hr1 hr2 D G hfin_piece act hact_piece hact_one hact_mul
    hdiff_comp hdiff_perm
  let dLast : D.cochainSpace (r - 2) →ₗ[BaseRing r] D.cochainSpace (r - 1) :=
    { toFun := fun x => hr_eq ▸ D.diff (r - 2) x
      map_add' := fun x y => by rw [map_add]; revert hr_eq; generalize r - 1 = m; rintro rfl; rfl
      map_smul' := fun a x => by rw [map_smul]; revert hr_eq; generalize r - 1 = m; rintro rfl; rfl }
  have hdLast_comp : ∀ q t x, (G (r - 1)).comp q t (dLast x) = dLast ((G (r - 2)).comp q t x) :=
    fun q t x => by
      have htr : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (y : D.cochainSpace m₁),
          (G m₂).comp q t (h ▸ y) = h ▸ ((G m₁).comp q t y) := by
        rintro _ _ rfl y; rfl
      exact (htr ((r - 2) + 1) (r - 1) hr_eq (D.diff (r - 2) x)).trans
        (congrArg (hr_eq ▸ ·) (hdiff_comp (r - 2) q t x))
  let C : Fin (r + 1) → BigradedRep.{0} n := fun k =>
    if h : k.1 < r then repC k.1 else repM
  let dBi : ∀ (q t : ℕ) (k : Fin r), (C k.castSucc).space q t →ₗ[ℂ] (C k.succ).space q t :=
    fun q t k =>
      if hk : k.1 + 1 < r then
        have h1 : C k.castSucc = repC k.1 := by simp [C, show k.1 < r by omega]
        have h2 : C k.succ = repC (k.1 + 1) := by simp [C, hk]
        let dStep : (repC k.1).space q t →ₗ[ℂ] (repC (k.1 + 1)).space q t :=
          { toFun := fun x => ⟨D.diff k.1 x.1, hdiff_piece k.1 q t x.2⟩
            map_add' := fun x y => Subtype.ext (map_add (D.diff k.1) x.1 y.1)
            map_smul' := fun c x => Subtype.ext (LinearMap.map_smul_of_tower (D.diff k.1) c x.1) }
        (bigradedRepCast h2 q t).symm.toLinearMap.comp (dStep.comp (bigradedRepCast h1 q t).toLinearMap)
      else
        have hkr : k.1 = r - 1 := by omega
        have h1 : C k.castSucc = repC (r - 1) := by
          simp only [C, Fin.val_castSucc, hkr, dif_pos (show r - 1 < r by omega)]
        have h2 : C k.succ = repM := by
          simp only [C, Fin.val_succ, dif_neg hk]
        let qStep : (repC (r - 1)).space q t →ₗ[ℂ] repM.space q t :=
          { toFun := fun x => ⟨Submodule.Quotient.mk x.1, Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun _ _ => Subtype.ext rfl
            map_smul' := fun _ _ => Subtype.ext rfl }
        (bigradedRepCast h2 q t).symm.toLinearMap.comp (qStep.comp (bigradedRepCast h1 q t).toLinearMap)
  have h_inter : ∀ q t (k : Fin r) (g : Equiv.Perm (Fin n)) (v : (C k.castSucc).space q t),
      dBi q t k ((C k.castSucc).rep q t g v) = (C k.succ).rep q t g (dBi q t k v) := by
    intro q t k g v
    by_cases hk : k.1 + 1 < r
    · dsimp only [dBi]; rw [dif_pos hk]
      refine linearMap_conj_inter _ _ q t _ ?_ g v
      intro g' w
      exact Subtype.ext (hdiff_perm k.1 g' w.1)
    · dsimp only [dBi]; rw [dif_neg hk]
      refine linearMap_conj_inter _ _ q t _ ?_ g v
      intro _ _
      exact Subtype.ext rfl
  have h_inj : ∀ q t, Function.Injective (dBi q t ⟨0, by omega⟩) := by
    intro q t
    have hk0 : (0 : ℕ) + 1 < r := by omega
    dsimp only [dBi]; rw [dif_pos hk0]
    refine linearMap_conj_inj_cast _ _ q t _ ?_
    intro x y hxy
    exact Subtype.ext (hinj0 (congrArg Subtype.val hxy))
  have h_surj : ∀ q t, Function.Surjective (dBi q t ⟨r - 1, by omega⟩) := by
    intro q t
    have hkl : ¬ ((r - 1) + 1 < r) := by omega
    dsimp only [dBi]; rw [dif_neg hkl]
    refine linearMap_conj_surj_cast _ _ q t _ ?_
    intro y
    rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have h_exact : ∀ q t (k : Fin r) (hk : k.1 + 1 < r),
      LinearMap.ker (dBi q t ⟨k.1 + 1, hk⟩) = LinearMap.range (dBi q t k) := by
    intro q t k hk
    by_cases hk2 : k.1 + 1 + 1 < r
    · have h0 : C k.castSucc = repC k.1 := by
        simp only [C, Fin.val_castSucc, dif_pos (show k.1 < r by omega)]
      have h1 : C k.succ = repC (k.1 + 1) := by
        simp only [C, Fin.val_succ, dif_pos hk]
      have h2 : C (⟨k.1 + 1, hk⟩ : Fin r).succ = repC (k.1 + 1 + 1) := by
        simp only [C, Fin.val_succ, dif_pos hk2]
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        dsimp only [dBi] at hx ⊢
        rw [dif_pos hk2] at hx
        rw [dif_pos hk]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
        let x1 := bigradedRepCast h1 q t x
        have hx0 : (⟨D.diff (k.1 + 1) x1.1, hdiff_piece (k.1 + 1) q t x1.2⟩ :
            (repC (k.1 + 1 + 1)).space q t) = 0 :=
          (bigradedRepCast h2 q t).symm.injective (hx.trans (map_zero _).symm)
        have hker_D : x1.1 ∈ LinearMap.ker (D.diff (k.1 + 1)) := congrArg Subtype.val hx0
        rw [hexact k.1 (by omega)] at hker_D
        obtain ⟨y, hy⟩ := hker_D
        let yqt := (G k.1).comp q t y
        have hyqt_mem : yqt ∈ (G k.1).piece q t := (G k.1).comp_mem q t y
        have hyqt_eq : D.diff k.1 yqt = x1.1 := by
          rw [← hdiff_comp k.1 q t y, hy, (G (k.1 + 1)).comp_of_mem x1.2, if_pos ⟨rfl, rfl⟩]
        refine ⟨(bigradedRepCast h0 q t).symm ⟨yqt, hyqt_mem⟩, ?_⟩
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have hstep : (⟨D.diff k.1 (bigradedRepCast h0 q t ((bigradedRepCast h0 q t).symm ⟨yqt, hyqt_mem⟩)).1,
            hdiff_piece k.1 q t (bigradedRepCast h0 q t ((bigradedRepCast h0 q t).symm ⟨yqt, hyqt_mem⟩)).2⟩ :
            (repC (k.1 + 1)).space q t) = x1 := by
          apply Subtype.ext
          have hv : (bigradedRepCast h0 q t ((bigradedRepCast h0 q t).symm
              (⟨yqt, hyqt_mem⟩ : (repC k.1).space q t))).1 = yqt :=
            congrArg Subtype.val ((bigradedRepCast h0 q t).apply_symm_apply
              (⟨yqt, hyqt_mem⟩ : (repC k.1).space q t))
          exact (congrArg (D.diff k.1) hv).trans hyqt_eq
        exact (congrArg (bigradedRepCast h1 q t).symm hstep).trans ((bigradedRepCast h1 q t).symm_apply_apply x)
      · rintro x ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        dsimp only [dBi]
        rw [dif_pos hk, dif_pos hk2]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have hzero : (⟨D.diff (k.1 + 1) (bigradedRepCast h1 q t ((bigradedRepCast h1 q t).symm
            ⟨D.diff k.1 (bigradedRepCast h0 q t y).1, hdiff_piece k.1 q t (bigradedRepCast h0 q t y).2⟩)).1,
            hdiff_piece (k.1 + 1) q t (bigradedRepCast h1 q t ((bigradedRepCast h1 q t).symm
            ⟨D.diff k.1 (bigradedRepCast h0 q t y).1, hdiff_piece k.1 q t (bigradedRepCast h0 q t y).2⟩)).2⟩ :
            (repC (k.1 + 1 + 1)).space q t) = 0 := by
          apply Subtype.ext
          have hv : (bigradedRepCast h1 q t ((bigradedRepCast h1 q t).symm
              (⟨D.diff k.1 (bigradedRepCast h0 q t y).1,
                hdiff_piece k.1 q t (bigradedRepCast h0 q t y).2⟩ : (repC (k.1 + 1)).space q t))).1 =
              D.diff k.1 (bigradedRepCast h0 q t y).1 :=
            congrArg Subtype.val ((bigradedRepCast h1 q t).apply_symm_apply
              (⟨D.diff k.1 (bigradedRepCast h0 q t y).1,
                hdiff_piece k.1 q t (bigradedRepCast h0 q t y).2⟩ : (repC (k.1 + 1)).space q t))
          exact (congrArg (D.diff (k.1 + 1)) hv).trans
            (LinearMap.congr_fun (D.diff_comp_diff k.1) (bigradedRepCast h0 q t y).1)
        exact (congrArg (bigradedRepCast h2 q t).symm hzero).trans (map_zero _)
    · have hkr2 : k.1 = r - 2 := by omega
      have h0 : C k.castSucc = repC k.1 := by
        simp only [C, Fin.val_castSucc, dif_pos (show k.1 < r by omega)]
      have h1 : C k.succ = repC (k.1 + 1) := by
        simp only [C, Fin.val_succ, dif_pos hk]
      have h1top : C (⟨k.1 + 1, hk⟩ : Fin r).castSucc = repC (r - 1) := by
        simp only [C, Fin.val_castSucc, show k.1 + 1 = r - 1 by omega, dif_pos (show r - 1 < r by omega)]
      have h2 : C (⟨k.1 + 1, hk⟩ : Fin r).succ = repM := by
        simp only [C, Fin.val_succ, dif_neg hk2]
      have heq_p : repC k.1 = repC (r - 2) := by rw [hkr2]
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        dsimp only [dBi] at hx ⊢
        rw [dif_neg hk2] at hx
        rw [dif_pos hk]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
        let x1 := bigradedRepCast h1top q t x
        have hx0 : (⟨Submodule.Quotient.mk x1.1, Submodule.mem_map.mpr ⟨x1.1, x1.2, rfl⟩⟩ :
            repM.space q t) = 0 :=
          (bigradedRepCast h2 q t).symm.injective (hx.trans (map_zero _).symm)
        have hker_Q : x1.1 ∈ LinearMap.range dLast :=
          (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hx0)
        obtain ⟨y, hy⟩ := hker_Q
        let yqt := (G (r - 2)).comp q t y
        have hyqt_mem : yqt ∈ (G (r - 2)).piece q t := (G (r - 2)).comp_mem q t y
        have hyqt_eq : dLast yqt = x1.1 := by
          rw [← hdLast_comp, hy, (G (r - 1)).comp_of_mem x1.2, if_pos ⟨rfl, rfl⟩]
        let y0 : (repC k.1).space q t := (bigradedRepCast heq_p q t).symm ⟨yqt, hyqt_mem⟩
        refine ⟨(bigradedRepCast h0 q t).symm y0, ?_⟩
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [bigradedRepCast_apply_symm]
        have htr : ∀ (m : ℕ) (hm : m = r - 2) (hm1 : m + 1 = r - 1)
            (A : BigradedRep.{0} n) (hA1 : A = repC (m + 1)) (hA2 : A = repC (r - 1))
            (u : (repC (r - 2)).space q t) (v : A.space q t),
            (hr_eq ▸ D.diff (r - 2) u.1) = (bigradedRepCast hA2 q t v).1 →
            (bigradedRepCast hA1 q t).symm
              ⟨D.diff m ((bigradedRepCast (by rw [hm] : repC m = repC (r - 2)) q t).symm u).1,
               hdiff_piece m q t ((bigradedRepCast (by rw [hm] : repC m = repC (r - 2)) q t).symm u).2⟩ = v := by
          rintro _ rfl _ _ rfl hA2 u v huv
          apply (bigradedRepCast hA2 q t).injective
          apply Subtype.ext
          have hcast : ∀ (n' : ℕ) (hn : r - 2 + 1 = n')
              (hC : repC (r - 2 + 1) = repC n')
              (w : (repC (r - 2 + 1)).space q t),
              (bigradedRepCast hC q t w).1 = hn ▸ w.1 := by
            rintro _ rfl _ w; rfl
          exact (hcast (r - 1) hr_eq hA2 _).trans huv
        exact htr k.1 hkr2 (by omega) (C k.succ) h1 h1top ⟨yqt, hyqt_mem⟩ x hyqt_eq
      · rintro x ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        dsimp only [dBi]
        rw [dif_pos hk, dif_neg hk2]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have htr : ∀ (m : ℕ) (hm : m = r - 2) (hm1 : m + 1 = r - 1)
            (A : BigradedRep.{0} n) (hA1 : A = repC (m + 1)) (hA2 : A = repC (r - 1))
            (u : (repC m).space q t),
            (Submodule.Quotient.mk (bigradedRepCast hA2 q t ((bigradedRepCast hA1 q t).symm
              ⟨D.diff m u.1, hdiff_piece m q t u.2⟩)).1 :
              D.cochainSpace (r - 1) ⧸ LinearMap.range dLast) = 0 := by
          rintro _ rfl _ _ rfl hA2 u
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨u.1, by
            have hcast : ∀ (B : BigradedRep.{0} n)
                (hB : repC (r - 2 + 1) = B) (hB2 : B = repC (r - 1))
                (w : (repC (r - 2 + 1)).space q t),
                (bigradedRepCast hB2 q t (bigradedRepCast hB q t w)).1 = hr_eq ▸ w.1 := by
              rintro _ rfl hB2 w
              have : ∀ (n' : ℕ) (hn : r - 2 + 1 = n') (hC : repC (r - 2 + 1) = repC n')
                  (w : (repC (r - 2 + 1)).space q t),
                  (bigradedRepCast hC q t w).1 = hn ▸ w.1 := by
                rintro _ rfl _ w; rfl
              exact this (r - 1) hr_eq hB2 w
            exact (hcast (repC (r - 2 + 1)) rfl hA2
              ⟨D.diff (r - 2) u.1, hdiff_piece (r - 2) q t u.2⟩).symm⟩
        let wTop : (repC (r - 1)).space q t :=
          bigradedRepCast h1top q t ((bigradedRepCast h1 q t).symm
            ⟨D.diff k.1 (bigradedRepCast h0 q t y).1, hdiff_piece k.1 q t (bigradedRepCast h0 q t y).2⟩)
        have hzero : (⟨Submodule.Quotient.mk wTop.1, Submodule.mem_map.mpr ⟨wTop.1, wTop.2, rfl⟩⟩ :
            repM.space q t) = 0 :=
          Subtype.ext (htr k.1 hkr2 (by omega) (C k.succ) h1 h1top (bigradedRepCast h0 q t y))
        exact (congrArg (bigradedRepCast h2 q t).symm hzero).trans (map_zero _)
  have hex_frob := BigradedRep.frobSeries_exact_complex (by omega : 0 < r) C dBi
    h_inter h_inj h_exact h_surj
  rw [Fin.sum_univ_castSucc] at hex_frob
  have hlast : C (Fin.last r) = repM := by simp [C]
  rw [hlast] at hex_frob
  have hfront : ∀ k : Fin r, C k.castSucc = repC k.1 := fun k => by simp [C, k.2]
  simp_rw [hfront] at hex_frob
  exact hex_frob

/-- The top cohomology bigraded `S_n`-representation `M = H^{r-2}(C^•)` for `r ≥ 2`, with
bidegree `(q, t)` piece `(C^{r-2})_{q, t} ⧸ im(δ_{r-2}|_{q, t})`. -/
noncomputable def topCohomBigradedRep {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr2 : 2 ≤ r) (lam : Fin r → IntPartition) :
    BigradedRep.{0} (∑ i : Fin r, (lam i).size) :=
  have hr1 : 1 ≤ r := by omega
  posetTopCohomBigradedRep hr1 hr2 (procesiPartDiagram H hr1 lam).toPosetDiagram
    (procesiCochainBigrading H hr1 lam)
    (fun k' q t => (procesiCochainBigradedRep H hr1 lam k').finite q t)
    (procesiCochainPerm H hr1 lam)
    (fun k' g _ _ _ hx => procesiCochainPerm_mem_piece H hr1 lam k' g hx)
    (procesiCochainPerm_one H hr1 lam)
    (procesiCochainPerm_mul H hr1 lam)
    (procesiCochainDiff_comp H hr1 lam)
    (procesiCochainDiff_perm H hr1 lam)

/-- Alternating sum of cochain Frobenius series evaluated via Hall's chain formula and Lemma 4. -/
private lemma procesiComplex_alt_frobSeries {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 ≤ r) (lam : Fin r → IntPartition) :
    ∑ k : Fin r, ((-1 : ℤ) ^ (k : ℕ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
        (procesiCochainBigradedRep H hr1 lam k.1).frobSeries =
      geomQSymm ^ (r - 1) *
        ∑ π : SetPart r, ((mobiusTop π : ℤ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
          ∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobSeries := by
  have hsplit : ∑ k : Fin r, ((-1 : ℤ) ^ (k : ℕ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
        (procesiCochainBigradedRep H hr1 lam k.1).frobSeries =
      (partAlgBigradedRep H hr1 lam ⊤).frobSeries +
      ∑ j : Fin (r - 1), ((-1 : ℤ) ^ (j.1 + 1) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
        (procesiCochainBigradedRep H hr1 lam (j.1 + 1)).frobSeries := by
    have hreq : r = (r - 1) + 1 := by omega
    have heq := Fin.sum_univ_succ (n := r - 1) (f := fun k : Fin ((r - 1) + 1) =>
      ((-1 : ℤ) ^ (k : ℕ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
        (procesiCochainBigradedRep H hr1 lam k.1).frobSeries)
    rw [← Equiv.sum_comp (finCongr hreq)] at heq
    convert heq using 1
    · refine Finset.sum_congr rfl fun k _ => rfl
    · simp [procesiCochainBigradedRep_frobSeries_zero]
  rw [hsplit]
  simp_rw [procesiCochainBigradedRep_frobSeries_succ, Finset.mul_sum]
  have hgroup : ∑ j : Fin (r - 1), ∑ c : StrictChainP (ProperSetPart r) j.1,
        ((-1 : ℤ) ^ (j.1 + 1) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
          (partAlgBigradedRep H hr1 lam (c.1 0).1).frobSeries =
      ∑ π : ProperSetPart r, ((mobiusTop π.1 : ℤ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
        (partAlgBigradedRep H hr1 lam π.1).frobSeries := by
    have hfib : ∀ j : Fin (r - 1),
        ∑ c : StrictChainP (ProperSetPart r) j.1,
          ((-1 : ℤ) ^ (j.1 + 1) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
            (partAlgBigradedRep H hr1 lam (c.1 0).1).frobSeries =
        ∑ π : ProperSetPart r,
          ((-1 : ℤ) ^ (j.1 + 1) * ((Finset.univ.filter (fun c : StrictChainP (ProperSetPart r) j.1 =>
            c.1 0 = π)).card : ℤ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
            (partAlgBigradedRep H hr1 lam π.1).frobSeries := by
      intro j
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (g := fun c : StrictChainP (ProperSetPart r) j.1 => c.1 0) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2]),
        Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    simp_rw [hfib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hhall := hall_chain_formula hr2 π
    have hsum_int : (∑ j : Fin (r - 1), (-1 : ℤ) ^ (j.1 + 1) *
        ((Finset.univ.filter (fun c : StrictChainP (ProperSetPart r) j.1 => c.1 0 = π)).card : ℤ)) =
        mobiusTop π.1 := by
      have hneg : -hallAltCount π = mobiusTop π.1 := by linarith
      rw [← hneg]
      unfold hallAltCount
      rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ, mul_neg_one, neg_mul]
      congr 1; congr 1; congr 1
      exact (Fintype.card_subtype (fun c : StrictChainP (ProperSetPart r) j.1 => c.1 0 = π)).symm
    have hcast := congrArg (Int.cast (R := MvPowerSeries (Fin 2) (SymmFunc ℂ))) hsum_int
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow] using hcast
  rw [hgroup]
  have hfull : (partAlgBigradedRep H hr1 lam ⊤).frobSeries +
      ∑ π : ProperSetPart r, ((mobiusTop π.1 : ℤ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
        (partAlgBigradedRep H hr1 lam π.1).frobSeries =
      ∑ π : SetPart r, ((mobiusTop π : ℤ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
        (partAlgBigradedRep H hr1 lam π).frobSeries := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : SetPart r)), mobiusTop_top hr1]
    simp only [Int.cast_one, one_mul]
    exact congrArg ((partAlgBigradedRep H hr1 lam ⊤).frobSeries + ·)
      (Finset.sum_subtype (Finset.univ.erase (⊤ : SetPart r))
        (fun π => by simp only [Finset.mem_erase, Finset.mem_univ, and_true])
        (fun π => ((mobiusTop π : ℤ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
          (partAlgBigradedRep H hr1 lam π).frobSeries)).symm
  rw [hfull]
  simp_rw [(lemma_4_global_freeness H hr1 lam _).2.2.2]
  refine Finset.sum_congr rfl fun π _ => ?_
  ring

/-- `topCohomBigradedRep H hr2 lam` is finite-dimensional (`IsFiniteDim`), has `t`-degree bound
`∑ i, (lam i).nStat`, and satisfies the exact bigraded Frobenius series identity of Theorem 1! -/
theorem topCohomBigradedRep_spec {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr2 : 2 ≤ r) (lam : Fin r → IntPartition) :
    ∃ hfin : (topCohomBigradedRep H hr2 lam).IsFiniteDim,
      (topCohomBigradedRep H hr2 lam).HasTDegreeBound (∑ i : Fin r, (lam i).nStat) ∧
      (topCohomBigradedRep H hr2 lam).frobQT hfin = normalizedCumulant lam H_tilde := by
  have hr1 : 1 ≤ r := by omega
  let D := (procesiPartDiagram H hr1 lam).toPosetDiagram
  let Gtop := procesiCochainBigrading H hr1 lam (r - 1)
  let Gprev := procesiCochainBigrading H hr1 lam (r - 2)
  have hr_eq : (r - 2) + 1 = r - 1 := by omega
  let dLast : D.cochainSpace (r - 2) →ₗ[BaseRing r] D.cochainSpace (r - 1) :=
    { toFun := fun x => hr_eq ▸ D.diff (r - 2) x
      map_add' := fun x y => by rw [map_add]; revert hr_eq; generalize r - 1 = m; rintro rfl; rfl
      map_smul' := fun a x => by rw [map_smul]; revert hr_eq; generalize r - 1 = m; rintro rfl; rfl }
  have hdLast_comp : ∀ q t x, Gtop.comp q t (dLast x) = dLast (Gprev.comp q t x) := fun q t x => by
    have htr : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (y : D.cochainSpace m₁),
        (procesiCochainBigrading H hr1 lam m₂).comp q t (h ▸ y) =
          h ▸ ((procesiCochainBigrading H hr1 lam m₁).comp q t y) := by
      rintro _ _ rfl y; rfl
    exact (htr ((r - 2) + 1) (r - 1) hr_eq (D.diff (r - 2) x)).trans
      (congrArg (hr_eq ▸ ·) (procesiCochainDiff_comp H hr1 lam (r - 2) q t x))
  obtain ⟨hinj0, hexact, hfinQ_raw⟩ := procesiComplex_acyclic_and_finite H hr2 lam
  -- Show `Module.Finite ℂ (D.cochainSpace (r - 1) ⧸ LinearMap.range dLast)` from `hfinQ_raw`!
  have hfinQ : Module.Finite ℂ (D.cochainSpace (r - 1) ⧸ LinearMap.range dLast) := by
    have hrange_eq : ∀ (m : ℕ) (hm : (r - 2) + 1 = m),
        Module.Finite ℂ (D.cochainSpace ((r - 2) + 1) ⧸ LinearMap.range (D.diff (r - 2))) →
        Module.Finite ℂ (D.cochainSpace m ⧸ LinearMap.range
          ({ toFun := fun x => hm ▸ D.diff (r - 2) x
             map_add' := fun x y => by rw [map_add]; revert hm; generalize m = m'; rintro rfl; rfl
             map_smul' := fun a x => by rw [map_smul]; revert hm; generalize m = m'; rintro rfl; rfl } :
            D.cochainSpace (r - 2) →ₗ[BaseRing r] D.cochainSpace m)) := by
      rintro _ rfl hfin; exact hfin
    exact hrange_eq (r - 1) hr_eq hfinQ_raw
  let Gquot : Bigrading hr1 (D.cochainSpace (r - 1) ⧸ LinearMap.range dLast) :=
    Gtop.quotient (LinearMap.range dLast) (fun q t y hy => by
      obtain ⟨x, rfl⟩ := hy
      exact ⟨Gprev.comp q t x, (hdLast_comp q t x).symm⟩)
  -- (1) `IsFiniteDim`: direct from `Bigrading.exists_bounds_of_finite_complex`!
  have hfin : (topCohomBigradedRep H hr2 lam).IsFiniteDim :=
    Gquot.exists_bounds_of_finite_complex
  refine ⟨hfin, ?_, ?_⟩
  · -- (2) `HasTDegreeBound (∑ i, (lam i).nStat)`: inherited from `Gtop` (which is a `Pi` of `partAlgBigradedRep`)!
    intro q t ht
    refine ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => Subtype.ext ?_⟩
    have hzero : ∀ y : D.cochainSpace (r - 1) ⧸ LinearMap.range dLast,
        y ∈ Gquot.piece q t → y = 0 := by
      intro y hy
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hx0 : x = 0 := by
        have hrr : r - 1 = (r - 2) + 1 := by omega
        have htr : ∀ (m : ℕ) (hm : m = (r - 2) + 1) (u : D.cochainSpace m),
            u ∈ (procesiCochainBigrading H hr1 lam m).piece q t → u = 0 := by
          rintro _ rfl u hu
          funext c
          have hsub := (lemma_4_global_freeness H hr1 lam (c.1 0).1).2.2.1 q t ht
          have huc : u c ∈ (partAlgBigrading H hr1 lam (c.1 0).1).piece q t :=
            (posetCochain_mem_piece_succ (procesiPartDiagram H hr1 lam).toPosetDiagram
              (partAlgBigrading H hr1 lam ⊤) (fun π => partAlgBigrading H hr1 lam π.1)
              (r - 2) q t u).mp hu c
          have h0 : (⟨u c, huc⟩ : (partAlgBigradedRep H hr1 lam (c.1 0).1).space q t) = 0 :=
            @Subsingleton.elim _ hsub _ _
          exact congrArg Subtype.val h0
        exact htr (r - 1) hrr x hx
      rw [hx0]; rfl
    exact (hzero y₁ hy₁).trans (hzero y₂ hy₂).symm
  · -- (3) Exact bigraded Frobenius characteristic via `posetTopCohom_frobSeries_alt` + Hall's chain formula!
    have hex_frob :
        ∑ k : Fin r, ((-1 : ℤ) ^ (k : ℕ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
            (procesiCochainBigradedRep H hr1 lam k.1).frobSeries +
          ((-1 : ℤ) ^ r : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
            (topCohomBigradedRep H hr2 lam).frobSeries = 0 :=
      posetTopCohom_frobSeries_alt hr1 hr2 (procesiPartDiagram H hr1 lam).toPosetDiagram
        (procesiCochainBigrading H hr1 lam)
        (fun k' q t => (procesiCochainBigradedRep H hr1 lam k').finite q t)
        (procesiCochainPerm H hr1 lam)
        (fun k' g _ _ _ hx => procesiCochainPerm_mem_piece H hr1 lam k' g hx)
        (procesiCochainPerm_one H hr1 lam)
        (procesiCochainPerm_mul H hr1 lam)
        (fun k' q t _ hx => procesiCochainDiff_mem_piece H hr1 lam k' q t hx)
        (procesiCochainDiff_comp H hr1 lam)
        (procesiCochainDiff_perm H hr1 lam)
        hinj0 hexact
    have halt_sum := procesiComplex_alt_frobSeries H hr1 hr2 lam
    -- Now solve `halt_sum + (-1)^r * M.frobSeries = 0` by multiplying by `(1 - X_0)^{r - 1}`!
    rw [halt_sum] at hex_frob
    have hmul_pow := congrArg (fun F =>
      (1 - MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) ^ (r - 1) * F) hex_frob
    rw [mul_zero, mul_add, ← mul_assoc, one_sub_X0_pow_mul_geomQSymm_pow (r - 1), one_mul] at hmul_pow
    -- Rearrange: `(-1)^r * (1 - X_0)^{r-1} * M.frobSeries = - ∑ π, μ(π, ⊤) ∏ H̃_{λ_B}`,
    -- i.e. `(X_0 - 1)^{r-1} * M.frobSeries = ∑ π, μ(π, ⊤) ∏ H̃_{λ_B}`!
    have hsign_eq :
        (((MvPolynomial.X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) (SymmFunc ℂ)) ^ (r - 1) :
          MvPolynomial (Fin 2) (SymmFunc ℂ)) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) =
        -(((1 - MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) ^ (r - 1)) *
          ((-1 : ℤ) ^ r : MvPowerSeries (Fin 2) (SymmFunc ℂ))) := by
      have h1 : ((MvPolynomial.X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) (SymmFunc ℂ)) :
            MvPowerSeries (Fin 2) (SymmFunc ℂ)) =
          (-1 : MvPowerSeries (Fin 2) (SymmFunc ℂ)) * (1 - MvPowerSeries.X (0 : Fin 2)) := by
        have hsub : ((MvPolynomial.X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) (SymmFunc ℂ)) :
              MvPowerSeries (Fin 2) (SymmFunc ℂ)) =
            (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) - 1 := by
          rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one,
            MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
        rw [hsub]
        ring
      rw [MvPolynomial.coe_pow, h1, mul_pow]
      have hpow_r : ((-1 : ℤ) ^ r : MvPowerSeries (Fin 2) (SymmFunc ℂ)) =
          (-1 : MvPowerSeries (Fin 2) (SymmFunc ℂ)) * (-1 : MvPowerSeries (Fin 2) (SymmFunc ℂ)) ^ (r - 1) := by
        have hreq : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hreq]
        push_cast [pow_succ]
        ring
      rw [hpow_r]
      ring
    have hpoly_ps :
        (((MvPolynomial.X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) (SymmFunc ℂ)) ^ (r - 1) *
          (topCohomBigradedRep H hr2 lam).frobPoly hfin : MvPolynomial (Fin 2) (SymmFunc ℂ)) :
          MvPowerSeries (Fin 2) (SymmFunc ℂ)) =
        ((∑ π : SetPart r, ((mobiusTop π : ℤ) : MvPolynomial (Fin 2) (SymmFunc ℂ)) *
          ∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobPoly
            (garsiaHaimanBigradedRep_isFiniteDim (blockSum lam B)) :
          MvPolynomial (Fin 2) (SymmFunc ℂ)) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) := by
      rw [MvPolynomial.coe_mul, BigradedRep.frobPoly_coe, hsign_eq]
      conv_rhs => rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
      simp_rw [map_mul, map_intCast, map_prod, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        BigradedRep.frobPoly_coe]
      -- From `hmul_pow`: `S + (1 - X_0)^{r-1} * ((-1)^r * M) = 0` ⇒ `-((1 - X_0)^{r-1} * (-1)^r) * M = S`!
      linear_combination -hmul_pow
    -- Extract polynomial identity in `MvPolynomial (Fin 2) (SymmFunc ℂ)` and apply `toSymmFuncQT`!
    have hpoly := MvPolynomial.coe_injective (Fin 2) (SymmFunc ℂ) hpoly_ps
    have hqt := congrArg toSymmFuncQT hpoly
    simp only [map_mul, map_pow, map_sub, map_one, toSymmFuncQT_X_zero, map_sum, map_intCast,
      map_prod] at hqt
    rw [← map_one MvPolynomial.C, ← map_sub] at hqt
    -- Rewrite `toSymmFuncQT (frobPoly ...)` via `BigradedRep.frobQT` and `H.frob_garsiaHaiman`!
    change MvPolynomial.C (qQT - 1) ^ (r - 1) * (topCohomBigradedRep H hr2 lam).frobQT hfin =
      ∑ π : SetPart r, ((mobiusTop π : ℤ) : SymmFunc QT) *
        ∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobQT
          (garsiaHaimanBigradedRep_isFiniteDim (blockSum lam B)) at hqt
    simp_rw [H.frob_garsiaHaiman] at hqt
    -- Divide both sides by `(qQT - 1) ^ (r - 1)` (nonzero in `QT`)!
    unfold normalizedCumulant
    have hne : (qQT - 1) ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) qQT_sub_one_ne_zero
    have hcancel : MvPolynomial.C (((qQT - 1) ^ (r - 1))⁻¹) * MvPolynomial.C ((qQT - 1) ^ (r - 1)) =
        (1 : SymmFunc QT) := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    have hqt' := congrArg (MvPolynomial.C (((qQT - 1) ^ (r - 1))⁻¹) * ·) hqt
    rw [← map_pow, ← mul_assoc, hcancel, one_mul] at hqt'
    convert hqt' using 2
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [map_intCast]

/-- **Theorem 1 (`thm:main` of `paper.tex`)**:
For EVERY `r ≥ 1`, EVERY tuple `lam : Fin r → IntPartition` with `n = ∑ i, (lam i).size`, and
`H : HaimanProcesiBundle H_tilde`, there exists a finite-dimensional bigraded `S_n`-representation
`M` concentrated in `t`-degrees `0 ≤ deg_t ≤ ∑ i, (lam i).nStat` whose bigraded Frobenius
characteristic equals
`Frob_{q,t}(M) = (q - 1)^{-(r - 1)} ∑_{π ∈ Π_r} μ(π, ⊤) ∏_{B ∈ π} H̃_{λ_B}`. -/
theorem theorem_1_main {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃ (M : BigradedRep.{0} (∑ i : Fin r, (lam i).size)) (hfin : M.IsFiniteDim),
      M.HasTDegreeBound (∑ i : Fin r, (lam i).nStat) ∧
      M.frobQT hfin = normalizedCumulant lam H_tilde := by
  by_cases hr2 : 2 ≤ r
  · obtain ⟨hfin, hT, hfrob⟩ := topCohomBigradedRep_spec H hr2 lam
    exact ⟨topCohomBigradedRep H hr2 lam, hfin, hT, hfrob⟩
  · -- Base case `r = 1`: `M = garsiaHaimanBigradedRep (lam 0)`!
    have hr1 : r = 1 := by omega
    subst hr1
    have hsum_size : (∑ i : Fin 1, (lam i).size) = (lam 0).size := by simp
    have hsum_nStat : (∑ i : Fin 1, (lam i).nStat) = (lam 0).nStat := by simp
    refine ⟨hsum_size ▸ garsiaHaimanBigradedRep (lam 0), ?_, ?_, ?_⟩
    · have htr : ∀ (m : ℕ) (hm : m = (lam 0).size),
          (hm.symm ▸ garsiaHaimanBigradedRep (lam 0) : BigradedRep.{0} m).IsFiniteDim := by
        rintro _ rfl; exact garsiaHaimanBigradedRep_isFiniteDim (lam 0)
      exact htr _ hsum_size
    · rw [hsum_nStat]
      have htr : ∀ (m : ℕ) (hm : m = (lam 0).size),
          (hm.symm ▸ garsiaHaimanBigradedRep (lam 0) : BigradedRep.{0} m).HasTDegreeBound (lam 0).nStat := by
        rintro _ rfl; exact garsiaHaimanBigradedRep_hasTDegreeBound (lam 0)
      exact htr _ hsum_size
    · -- Evaluate `normalizedCumulant lam H_tilde` for `r = 1` (`SetPart 1 = {⊤}`, `mobiusTop ⊤ = 1`):
      have htr : ∀ (m : ℕ) (hm : m = (lam 0).size)
          (hfin : (hm.symm ▸ garsiaHaimanBigradedRep (lam 0) : BigradedRep.{0} m).IsFiniteDim),
          (hm.symm ▸ garsiaHaimanBigradedRep (lam 0) : BigradedRep.{0} m).frobQT hfin =
            (garsiaHaimanBigradedRep (lam 0)).frobQT (garsiaHaimanBigradedRep_isFiniteDim (lam 0)) := by
        rintro _ rfl _; rfl
      rw [htr _ hsum_size _, H.frob_garsiaHaiman (lam 0)]
      unfold normalizedCumulant
      simp only [Nat.sub_self, pow_zero, inv_one, map_one, one_mul]
      have huniq : ∀ π : SetPart 1, π = ⊤ := fun π => by
        rw [eq_top_iff_parts_card_eq_one (by omega : 1 ≤ 1)]
        have hpos : 1 ≤ π.parts.card := by
          obtain ⟨B, hB, _⟩ := π.exists_mem (Finset.mem_univ (0 : Fin 1))
          exact Finset.card_pos.mpr ⟨B, hB⟩
        have hle : π.parts.card ≤ 1 := by
          calc π.parts.card ≤ (Finset.univ : Finset (Fin 1)).card := by
                have := Finpartition.card_parts_le_card π
                simpa using this
            _ = 1 := by simp
        omega
      rw [Finset.sum_eq_single (⊤ : SetPart 1)]
      · rw [mobiusTop_top (by omega : 1 ≤ 1)]
        simp only [Int.cast_one, map_one, one_mul]
        have hparts : (⊤ : SetPart 1).parts = {Finset.univ} :=
          parts_top (by omega : 1 ≤ 1)
        rw [hparts, Finset.prod_singleton]
        congr 1
        unfold blockSum
        simp
      · intro π _ hne; exact absurd (huniq π) hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Corollary 2 (`cor:conj` of `paper.tex`, Maciej Dołęga's Conjecture 1.6, *JAC* 2017)**:
For EVERY `r ≥ 1` and EVERY tuple `lam : Fin r → IntPartition` with `n = ∑ i, (lam i).size`, let
`J_α(X; q, t) = t^{n(α)} H̃_α[X(1 - t); q, t⁻¹]` be Macdonald's integral form.
Then the normalized cumulant
`κ_r(J_{λ_1}, …, J_{λ_r}) / (q - 1)^{r - 1}`
expands UNIQUELY in the plethystic Schur basis `{s_ν[X(1 - t)]}_{ν ⊢ n}`, and EVERY multivariate
`(q, t)`-Kostka coefficient `K^{(q,t)}_{ν; λ_1, …, λ_r}` belongs to `ℤ_{≥ 0}[q, t]` (`IsNonnegIntPoly`)! -/
theorem corollary_2_dolega_conjecture_1_6 {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃! c : PartOf (∑ i : Fin r, (lam i).size) → QT,
      normalizedCumulant lam (fun α => toIntegralForm α (H_tilde α)) =
        ∑ ν : PartOf (∑ i : Fin r, (lam i).size), MvPolynomial.C (c ν) * schurPlethysm ν ∧
      ∀ ν : PartOf (∑ i : Fin r, (lam i).size), IsNonnegIntPoly (c ν) := by
  obtain ⟨M, hfin, hT, hfrob⟩ := theorem_1_main H hr lam
  have hexp := integralForm_cumulant_positivity lam H_tilde M hfin hT hfrob
  refine ⟨fun ν => polyQTNatToQT (tRevPoly (∑ i : Fin r, (lam i).nStat) (M.schurMultPoly hfin ν)),
    ⟨hexp, fun ν => ⟨tRevPoly (∑ i : Fin r, (lam i).nStat) (M.schurMultPoly hfin ν), rfl⟩⟩, ?_⟩
  rintro d ⟨hd, _⟩
  exact schurPlethysm_coeff_unique d _ (hd.symm.trans hexp)

/-- **Remark 1 (`rem:consequences`, part 1, Strong Factorization polynomiality/divisibility)**:
For EVERY `r ≥ 1` and EVERY tuple `lam : Fin r → IntPartition`, the unnormalized integral-form
Macdonald cumulant `∑_{π ∈ Π_r} μ(π, ⊤) ∏_{B ∈ π} J_{λ_B}` is divisible by `(q - 1)^{r - 1}`
in `ℤ[q, t][s_ν[X(1 - t)]]`, with quotient coefficients in `ℤ_{≥ 0}[q, t]` (`[Dol17]`, Thms 1.3 & 1.5). -/
theorem remark_1_strong_factorization {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃ P : PartOf (∑ i : Fin r, (lam i).size) → PolyQTNat,
      ∑ π : SetPart r, MvPolynomial.C (mobiusTop π : QT) *
          ∏ B ∈ π.parts, toIntegralForm (blockSum lam B) (H_tilde (blockSum lam B)) =
        MvPolynomial.C ((qQT - 1) ^ (r - 1)) *
          ∑ ν : PartOf (∑ i : Fin r, (lam i).size),
            MvPolynomial.C (polyQTNatToQT (P ν)) * schurPlethysm ν := by
  obtain ⟨M, hfin, hT, hfrob⟩ := theorem_1_main H hr lam
  have hexp := integralForm_cumulant_positivity lam H_tilde M hfin hT hfrob
  refine ⟨fun ν => tRevPoly (∑ i : Fin r, (lam i).nStat) (M.schurMultPoly hfin ν), ?_⟩
  unfold normalizedCumulant at hexp
  have hne : (qQT - 1) ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) qQT_sub_one_ne_zero
  have hmul := congrArg (MvPolynomial.C ((qQT - 1) ^ (r - 1)) * ·) hexp
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul] at hmul
  exact hmul

end Dolega
