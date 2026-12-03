module

public import Mathlib

/-!
# Self-extensions can appear on restriction to finite index

A finitely generated module over a left-Noetherian group ring can have all positive-degree self-extensions vanish while a positive-degree self-extension survives after restriction to a finite-index subgroup.

Mathematical source: https://mathoverflow.net/questions/416063
-/

@[expose] public section

namespace OMA.S_mo_416063

open CategoryTheory

universe u v w

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (G : Type v) [Group G] (R : Type u) [CommRing R]
      (X : ModuleCat.{w} (MonoidAlgebra R G)) [Module.Finite (MonoidAlgebra R G) X],
      letI := HasExt.standard (ModuleCat.{w} (MonoidAlgebra R G))
      ((∀ i : ℕ, (1 ≤ i → Subsingleton (Abelian.Ext X X i))) →
        ∀ (H : Subgroup G) [H.FiniteIndex],
          (IsNoetherianRing (MonoidAlgebra R G) →
            let XH : ModuleCat.{w} (MonoidAlgebra R H) :=
              (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom R H.subtype)).obj X
            letI := HasExt.standard (ModuleCat.{w} (MonoidAlgebra R H))
            ∀ i : ℕ, (1 ≤ i → Subsingleton (Abelian.Ext XH XH i))))

end OMA.S_mo_416063

-- sprint: S123
-- model: gpt-6.2-sol

/- The infinite dihedral group acts on the integer line. The rational
   edge and vertex modules are projective, since the stabilizers have
   order two. A reflection kills invariant edge functionals. On
   restriction to translations, edge augmentation instead produces
   a nonzero self-extension of the trivial module. -/

open CategoryTheory DihedralGroup MonoidAlgebra


namespace OMA.Mo416063

noncomputable section

abbrev D := DihedralGroup 0
abbrev A := MonoidAlgebra ℚ D
abbrev Chain := ℤ →₀ ℚ

private def intIndex : ZMod 0 ≃+ ℤ where
  toFun := fun i => show ℤ from i
  invFun := fun i => show ZMod 0 from i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

private def linear {I V : Type} [AddCommGroup V] [Module ℚ V] (f : I → V) :
    (I →₀ ℚ) →ₗ[ℚ] V :=
  Finsupp.linearCombination ℚ f

@[simp] private lemma linear_single {I V : Type} [AddCommGroup V] [Module ℚ V]
    (f : I → V) (i : I) (q : ℚ) : linear f (Finsupp.single i q) = q • f i :=
  Finsupp.linearCombination_single _ _ _

private lemma on_basis {I V : Type} [AddCommGroup V] [Module ℚ V]
    {f g : (I →₀ ℚ) →ₗ[ℚ] V} (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) :
    f = g := by
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  simpa using h i

-- A reflection sends the edge [k,k+1] to the negatively oriented edge
-- with initial vertex -i-k-1. Rotations translate both types of chain.
private def act (edge : Bool) (g : D) (k : ℤ) : Chain :=
  match g with
  | r i => Finsupp.single (k + (intIndex i)) 1
  | sr i =>
    if edge then -Finsupp.single (-k-(intIndex i)-1) 1 else Finsupp.single (-k-(intIndex i)) 1

private def chains (edge : Bool) : Representation ℚ D Chain where
  toFun g := linear (act edge g)
  map_one' := by
    apply on_basis
    intro k
    simp [act, one_def, -r_zero, show intIndex 0 = 0 from rfl]
  map_mul' g h := by
    apply on_basis
    intro k
    cases edge <;> cases g <;> cases h <;>
      simp [act, Module.End.mul_apply, map_add, map_sub] <;> congr 1 <;> omega

@[simp] private lemma chains_r (b : Bool) (i : ZMod 0) (k : ℤ) (q : ℚ) :
    chains b (r i) (Finsupp.single k q) = Finsupp.single (k+(intIndex i)) q := by
  change linear (act b (r i)) _ = _
  rw [linear_single]
  change q • Finsupp.single (k+(intIndex i)) (1 : ℚ) = _
  simp [Finsupp.smul_single]

@[simp] private lemma vertices_sr (i : ZMod 0) (k : ℤ) (q : ℚ) :
    chains false (sr i) (Finsupp.single k q) = Finsupp.single (-k-(intIndex i)) q := by
  change linear (act false (sr i)) _ = _
  simp [act, Finsupp.smul_single]

@[simp] private lemma edges_sr (i : ZMod 0) (k : ℤ) (q : ℚ) :
    chains true (sr i) (Finsupp.single k q) = -Finsupp.single (-k-(intIndex i)-1) q := by
  change linear (act true (sr i)) _ = _
  simp [act, smul_neg, Finsupp.smul_single]

private abbrev vertices := chains false
private abbrev edges := chains true
private abbrev trivial := Representation.trivial ℚ D ℚ

private def bd : Chain →ₗ[ℚ] Chain :=
  linear fun k => Finsupp.single (k+1) 1 - Finsupp.single k 1

private def aug : Chain →ₗ[ℚ] ℚ := linear fun _ => 1

@[simp] private lemma bd_single (k : ℤ) (q : ℚ) :
    bd (Finsupp.single k q) = Finsupp.single (k+1) q - Finsupp.single k q := by
  simp [bd, smul_sub, Finsupp.smul_single]

@[simp] private lemma aug_single (k : ℤ) (q : ℚ) :
    aug (Finsupp.single k q) = q := by simp [aug]

private def bdModule : edges.asModule →ₗ[A] vertices.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule _ _
    { toLinearMap := bd
      isIntertwining' := by
        intro g
        apply on_basis
        intro k
        cases g with
        | r i =>
          have h : k + intIndex i + 1 = k + 1 + intIndex i := by omega
          simp [h]
        | sr i =>
          have h : -k - intIndex i - 1 + 1 = -k - intIndex i := by omega
          have h' : -1 + -k - intIndex i = -k - intIndex i - 1 := by omega
          simp [h, h', neg_sub] }

private def augModule : vertices.asModule →ₗ[A] trivial.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule _ _
    { toLinearMap := aug
      isIntertwining' := by
        intro g
        apply on_basis
        intro k
        cases g <;> simp }

private lemma bd_injective : Function.Injective bd := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro a ha
  change a = 0
  have coeff (k : ℤ) : bd a k = a (k-1) - a k := by
    have e : (Finsupp.lapply k : Chain →ₗ[ℚ] ℚ).comp bd =
        Finsupp.lapply (k-1) - Finsupp.lapply k := by
      apply on_basis
      intro i
      have h : k = i+1 ↔ k-1 = i := by omega
      simp [Finsupp.single_apply, h, eq_comm (a := i+1), eq_comm (a := k-1)]
    exact DFunLike.congr_fun e a
  change bd a = 0 at ha
  have step (k : ℤ) : a (k+1) = a k := by
    have h := coeff (k+1)
    rw [ha] at h
    simp only [add_sub_cancel_right, Finsupp.zero_apply] at h
    linarith
  ext k
  by_contra hk
  have nonzero (n : ℕ) : a (k + n) ≠ 0 := by
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      simpa [Nat.cast_succ, ← add_assoc, step] using ih
  have hm (n : ℕ) : k + n ∈ a.support := Finsupp.mem_support_iff.mpr (nonzero n)
  have he : Function.Injective (fun n : ℕ => (⟨k+n, hm n⟩ : a.support)) := by
    intro i j h
    have e := congrArg Subtype.val h
    change k + (i : ℤ) = k + (j : ℤ) at e
    omega
  letI : Finite ℕ := Finite.of_injective _ he
  exact not_finite ℕ

private lemma bd_aug_exact : Function.Exact bd aug := by
  have hz : aug.comp bd = 0 := by
    apply on_basis
    intro k
    simp
  intro a
  constructor
  · intro ha
    have mem (k : ℤ) : Finsupp.single k 1 - Finsupp.single 0 1 ∈ LinearMap.range bd := by
      refine Int.inductionOn' k 0 ?_ ?_ ?_
      · simp
      · intro k _ ih
        have hd : bd (Finsupp.single k 1) ∈ LinearMap.range bd := ⟨_, rfl⟩
        convert (LinearMap.range bd).add_mem hd ih using 1
        rw [bd_single]
        abel
      · intro k _ ih
        have hd : bd (Finsupp.single (k - 1) 1) ∈ LinearMap.range bd := ⟨_, rfl⟩
        convert (LinearMap.range bd).sub_mem ih hd using 1
        rw [bd_single, sub_add_cancel]
        abel
    let fixAug : Chain →ₗ[ℚ] Chain := LinearMap.id - aug.smulRight (Finsupp.single 0 1)
    have h : fixAug.range ≤ bd.range := by
      rintro _ ⟨v,rfl⟩
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w hv hw => simpa only [map_add] using bd.range.add_mem hv hw
      | single k q =>
        simpa [fixAug, smul_sub, Finsupp.smul_single] using bd.range.smul_mem q (mem k)
    exact h ⟨a, by simp [fixAug, ha]⟩
  · rintro ⟨e, rfl⟩
    exact DFunLike.congr_fun hz e

private def liftChains (b : Bool) : Chain →ₗ[ℚ] A :=
  linear fun k =>
    if b then single (r (intIndex.symm k)) (1/2) - single (sr (intIndex.symm (-k-1))) (1/2)
    else single (r (intIndex.symm k)) (1/2) + single (sr (intIndex.symm (-k))) (1/2)

private def incl (b : Bool) : (chains b).asModule →ₗ[A] A :=
  (Representation.ofMulActionSelfAsModuleEquiv (k := ℚ) (G := D)).toLinearMap.comp
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _
      { toLinearMap := liftChains b
        isIntertwining' := by
          intro g
          apply on_basis
          intro k
          cases b <;> cases g <;>
            simp [liftChains, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] })

private def proj (b : Bool) : A →ₗ[A] (chains b).asModule :=
  LinearMap.toSpanSingleton A _ (Finsupp.single 0 1)

private lemma proj_single (b : Bool) (g : D) (q : ℚ) :
    proj b (single g q) = (q • chains b g (Finsupp.single 0 1) : Chain) :=
  Representation.single_smul (ρ := chains b) q g (Finsupp.single 0 1)

private lemma proj_incl (b : Bool) : (proj b).comp (incl b) = LinearMap.id := by
  apply LinearMap.restrictScalars_injective ℚ
  apply on_basis
  intro k
  change proj b (liftChains b (Finsupp.single k 1)) = Finsupp.single k 1
  have hadd : Finsupp.single k (2⁻¹ : ℚ) + Finsupp.single k 2⁻¹ = Finsupp.single k 1 := by
    rw [← Finsupp.single_add]
    norm_num
  have hsub : Finsupp.single k (2⁻¹ : ℚ) + - -Finsupp.single k 2⁻¹ = Finsupp.single k 1 := by
    rw [neg_neg]
    exact hadd
  cases b <;>
    simp [liftChains, proj_single, Finsupp.smul_single, add_comm, add_left_comm,
      add_assoc, sub_eq_add_neg, smul_neg]
  · exact hadd
  · exact hsub

private theorem chains_projective (b : Bool) : Projective (ModuleCat.of A (chains b).asModule) := by
  let retract : CategoryTheory.Retract (ModuleCat.of A (chains b).asModule) (ModuleCat.of A A) :=
    { i := ModuleCat.ofHom (incl b)
      r := ModuleCat.ofHom (proj b)
      retract := by
        ext x
        exact DFunLike.congr_fun (proj_incl b) x }
  exact retract.projective

private def fundamentalSequence : ShortComplex (ModuleCat.{0} A) :=
  ModuleCat.shortComplexOfCompEqZero bdModule augModule (by
    apply LinearMap.restrictScalars_injective ℚ
    apply on_basis
    intro k
    change aug (bd (Finsupp.single k 1)) = 0
    simp)

private theorem fundamentalSequence_exact : fundamentalSequence.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · exact bd_aug_exact
  · exact bd_injective
  · intro q
    exact ⟨Finsupp.single 0 q, aug_single 0 q⟩

private lemma edgeHom_zero (f : fundamentalSequence.X₁ ⟶ fundamentalSequence.X₃) : f = 0 := by
  suffices h : f (Finsupp.single 0 1) = 0 by
    have hg : f.hom.comp (proj true) = 0 := by
      apply LinearMap.ext_ring
      change f (proj true 1) = 0
      have hp : proj true 1 = (Finsupp.single 0 1 : edges.asModule) := one_smul _ _
      rw [hp]
      exact h
    ext x
    have e := DFunLike.congr_fun hg (incl true x)
    change f (proj true (incl true x)) = 0 at e
    rw [show proj true (incl true x) = x from DFunLike.congr_fun (proj_incl true) x] at e
    simpa using e
  let refl : D := sr (intIndex.symm (-1))
  let base : edges.asModule := Finsupp.single 0 1
  let f' : edges.asModule →ₗ[A] trivial.asModule := f.hom
  have h₁ : single refl (1 : ℚ) • base = -base := by
    change proj true (single refl 1) = -base
    rw [proj_single]
    simp [refl, base] <;> rfl
  have h₂ : single refl (1 : ℚ) • f' base = f' base := by
    exact (Representation.single_smul (ρ := trivial) _ _ _).trans (one_smul _ _)
  have he := f'.map_smul (single refl (1 : ℚ)) base
  rw [h₁, h₂, map_neg] at he
  let q : ℚ := f' base
  change q = 0
  have he' : -q = q := he
  linarith only [he']

private theorem ambient_vanishing (i : ℕ) (hi : 1 ≤ i) :
    letI := HasExt.standard (ModuleCat.{0} A)
    Subsingleton (Abelian.Ext fundamentalSequence.X₃ fundamentalSequence.X₃ i) := by
  letI := HasExt.standard (ModuleCat.{0} A)
  letI : Projective fundamentalSequence.X₂ := chains_projective false
  letI : Projective fundamentalSequence.X₁ := chains_projective true
  obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  apply subsingleton_of_forall_eq (0 : Abelian.Ext fundamentalSequence.X₃ fundamentalSequence.X₃ (n+1))
  intro e
  have h : (Abelian.Ext.mk₀ fundamentalSequence.g).comp e (zero_add (n+1)) = 0 :=
    Abelian.Ext.eq_zero_of_projective _
  obtain ⟨y, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ fundamentalSequence_exact
    fundamentalSequence.X₃ e h (add_comm 1 n)
  suffices y = 0 by simp [this]
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective y
    simpa using congrArg (Abelian.Ext.addEquiv₀.symm) (edgeHom_zero f)
  | succ n => exact Abelian.Ext.eq_zero_of_projective y

private def parity : D →* Multiplicative (ZMod 2) where
  toFun
    | r _ => Multiplicative.ofAdd 0
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (a | a) (b | b) <;> try rfl
    change Multiplicative.ofAdd (0 : ZMod 2) =
      Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
    decide

private abbrev H := parity.ker
private abbrev B := MonoidAlgebra ℚ H
private abbrev inclusion : B →+* A := MonoidAlgebra.mapDomainRingHom ℚ H.subtype

private def rotation (k : ℤ) : H := ⟨r (intIndex.symm k), rfl⟩

private def rotationEquiv : Multiplicative ℤ ≃* H :=
  MulEquiv.ofBijective
    (show Multiplicative ℤ →* H from
      { toFun := fun k => rotation k.toAdd
        map_one' := rfl
        map_mul' := by intro x y; rfl })
    ⟨by
      intro x y h
      have hh := congrArg Subtype.val h
      exact intIndex.symm.injective (DihedralGroup.r.inj hh),
    by
      rintro ⟨x, hx⟩
      cases x with
      | r k => exact ⟨Multiplicative.ofAdd (intIndex k), rfl⟩
      | sr k =>
        exfalso
        exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) hx⟩

private theorem group_ring_noetherian : IsNoetherianRing A := by
  letI : IsNoetherianRing (LaurentPolynomial ℚ) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℚ)) _ inferInstance
  letI : IsNoetherianRing B := isNoetherianRing_of_ringEquiv (LaurentPolynomial ℚ)
    ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℚ ℚ ℤ).toRingEquiv.trans
      (MonoidAlgebra.mapDomainRingEquiv ℚ rotationEquiv))
  letI : Module B A := Module.compHom A inclusion
  letI : IsScalarTower B A A := ⟨fun a b c => mul_assoc (inclusion a) b c⟩
  letI : Module.Finite B A := by
    apply Module.Finite.of_fg_top
    classical
    refine ⟨{1, single (sr 0) 1}, ?_⟩
    apply top_unique
    intro x _
    clear ‹x ∈ (⊤ : Submodule B A)›
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | single g q =>
      cases g with
      | r k =>
        have hmem : (1 : A) ∈ Submodule.span B (↑({1, single (sr 0) 1} : Finset A) : Set A) :=
          Submodule.subset_span (by simp)
        have h := Submodule.smul_mem _ (single (rotation (intIndex k)) q : B) hmem
        change inclusion (single (rotation (intIndex k)) q) * 1 ∈ _ at h
        simpa [inclusion, rotation] using h
      | sr k =>
        have hmem : (single (sr 0) 1 : A) ∈
            Submodule.span B (↑({1, single (sr 0) 1} : Finset A) : Set A) :=
          Submodule.subset_span (by simp)
        have h := Submodule.smul_mem _ (single (rotation (-(intIndex k))) q : B) hmem
        change inclusion (single (rotation (-(intIndex k))) q) * single (sr 0) 1 ∈ _ at h
        simpa [inclusion, rotation, single_mul_single] using h
  exact IsNoetherianRing.of_finite B A

private abbrev restrict : ModuleCat.{0} A ⥤ ModuleCat.{0} B := ModuleCat.restrictScalars inclusion
private abbrev restrictedSequence := fundamentalSequence.map restrict

private theorem restricted_exact : restrictedSequence.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · exact bd_aug_exact
  · exact bd_injective
  · intro q
    exact ⟨Finsupp.single 0 q, aug_single 0 q⟩

private lemma inclusion_single (g : H) (q : ℚ) :
    inclusion (single g q) = single g.val q :=
  MonoidAlgebra.mapDomain_single

private def edgeAug : restrictedSequence.X₁ ⟶ restrictedSequence.X₃ :=
  ModuleCat.ofHom (X := restrictedSequence.X₁) (Y := restrictedSequence.X₃)
    { toFun := aug
      map_add' := aug.map_add
      map_smul' := by
        intro a v
        let v' : Chain := v
        change aug (edges.asAlgebraHom (inclusion a) v') = trivial.asAlgebraHom (inclusion a) (aug v')
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp [LinearMap.zero_apply]
        | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
        | single g q =>
          obtain ⟨i, rfl⟩ := rotationEquiv.surjective g
          rw [inclusion_single, Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
          change aug (q • edges (r (intIndex.symm i.toAdd)) v') = q • aug v'
          rw [map_smul]
          congr 1
          have h : aug.comp (edges (r (intIndex.symm i.toAdd))) = aug := by
            apply on_basis
            intro k
            simp
          exact DFunLike.congr_fun h v' }

private lemma no_edge_extension (f : restrictedSequence.X₂ ⟶ restrictedSequence.X₃) :
    restrictedSequence.f ≫ f ≠ edgeAug := by
  intro he
  let b₀ : restrictedSequence.X₂ := Finsupp.single 0 1
  let b₁ : restrictedSequence.X₂ := Finsupp.single 1 1
  let t : B := single (rotation 1) 1
  have ht : t • b₀ = b₁ := by
    change vertices.asAlgebraHom (inclusion (single (rotation 1) 1)) (Finsupp.single 0 1) = _
    rw [inclusion_single, Representation.asAlgebraHom_single_one]
    change vertices (r (intIndex.symm 1)) (Finsupp.single 0 1) = (Finsupp.single 1 1 : Chain)
    simp
  have hts (q : restrictedSequence.X₃) : t • q = q := by
    change trivial.asAlgebraHom (inclusion (single (rotation 1) 1)) q = (q : ℚ)
    rw [inclusion_single, Representation.asAlgebraHom_single_one]
    rfl
  have heq : f b₁ = f b₀ := by
    have hh := f.hom.map_smul t b₀
    rw [ht, hts] at hh
    exact hh
  have h := congrArg (fun g : restrictedSequence.X₁ ⟶ restrictedSequence.X₃ =>
    g (Finsupp.single 0 1)) he
  have hb : restrictedSequence.f (Finsupp.single 0 1) = b₁ - b₀ := by
    change (bd (Finsupp.single 0 1) : Chain) = Finsupp.single 1 1 - Finsupp.single 0 1
    simp <;> rfl
  have hg : edgeAug (Finsupp.single 0 1) = (1 : ℚ) := aug_single 0 1
  change f (restrictedSequence.f (Finsupp.single 0 1)) = edgeAug (Finsupp.single 0 1) at h
  have hzero : f (b₁-b₀) = 0 := by
    change f.hom (b₁-b₀) = 0
    rw [map_sub]
    change f b₁ - f b₀ = 0
    rw [heq, sub_self]
  rw [hb, hzero, hg] at h
  have hf : (0 : ℚ) = 1 := h
  exact zero_ne_one hf

private theorem restricted_nonvanishing :
    letI := HasExt.standard (ModuleCat.{0} B)
    ¬ Subsingleton (Abelian.Ext restrictedSequence.X₃ restrictedSequence.X₃ 1) := by
  letI := HasExt.standard (ModuleCat.{0} B)
  intro h
  have hz : restricted_exact.extClass.comp (Abelian.Ext.mk₀ edgeAug) (add_zero 1) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ restricted_exact
    restrictedSequence.X₃ (Abelian.Ext.mk₀ edgeAug) (add_zero 1) hz
  obtain ⟨f, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective y
  apply no_edge_extension f
  apply (Abelian.Ext.addEquiv₀ (X := restrictedSequence.X₁) (Y := restrictedSequence.X₃)).symm.injective
  change (Abelian.Ext.mk₀ restrictedSequence.f).comp (Abelian.Ext.mk₀ f) (zero_add 0) =
    Abelian.Ext.mk₀ edgeAug at hy
  rw [Abelian.Ext.mk₀_comp_mk₀] at hy
  exact hy

universe u v w

private abbrev LiftD := ULift.{v} D
private abbrev LiftQ := ULift.{u} ℚ
private abbrev LiftA := MonoidAlgebra LiftQ LiftD

private def liftParity : LiftD →* Multiplicative (ZMod 2) :=
  parity.comp MulEquiv.ulift.toMonoidHom

private abbrev LiftH := (liftParity.{v}).ker
private abbrev LiftB := MonoidAlgebra LiftQ LiftH
private abbrev liftInclusion : LiftB →+* LiftA := MonoidAlgebra.mapDomainRingHom LiftQ LiftH.subtype

private def subgroupEquiv : LiftH.{v} ≃* H where
  toFun x := ⟨x.val.down, x.property⟩
  invFun x := ⟨ULift.up x.val, x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul' := fun _ _ => rfl

private def ringEquivA : LiftA.{u,v} ≃+* A :=
  (mapRingEquiv LiftD ULift.ringEquiv).trans (mapDomainRingEquiv ℚ MulEquiv.ulift)

private def ringEquivB : LiftB.{u,v} ≃+* B :=
  (mapRingEquiv LiftH ULift.ringEquiv).trans (mapDomainRingEquiv ℚ subgroupEquiv)

private lemma inclusion_commutes :
    ringEquivA.{u,v}.toRingHom.comp liftInclusion = inclusion.comp ringEquivB.{u,v}.toRingHom := by
  apply MonoidAlgebra.ringHom_ext <;> intro x <;>
    simp [ringEquivA, ringEquivB, subgroupEquiv] <;> rfl

private abbrev liftModuleFunctor {S : Type*} {R : Type} [Ring S] [Ring R] (e : S ≃+* R) :
    ModuleCat.{0} R ⥤ ModuleCat.{w} S :=
  ModuleCat.uliftFunctor.{w,0} R ⋙ ModuleCat.restrictScalars e.toRingHom

private lemma ext_transport {S : Type*} {R : Type} [Ring S] [Ring R] (e : S ≃+* R)
    (X : ModuleCat.{0} R) (n : ℕ) :
    letI := HasExt.standard (ModuleCat.{0} R)
    letI := HasExt.standard (ModuleCat.{w} S)
    Subsingleton (Abelian.Ext ((liftModuleFunctor e).obj X) ((liftModuleFunctor e).obj X) n) ↔
      Subsingleton (Abelian.Ext X X n) := by
  letI := HasExt.standard (ModuleCat.{0} R)
  letI := HasExt.standard (ModuleCat.{w} S)
  let F : ModuleCat.{0} R ⥤ ModuleCat.{w} S := liftModuleFunctor e
  have h := F.mapExt_bijective_of_preservesProjectiveObjects X X n
  exact ⟨fun h' => h.injective.subsingleton, fun h' => h.surjective.subsingleton⟩

private lemma ext_subsingleton_of_iso {S : Type*} [Ring S] [HasExt (ModuleCat.{w} S)]
    {X Y : ModuleCat.{w} S} (e : X ≅ Y) (n : ℕ)
    (h : Subsingleton (Abelian.Ext Y Y n)) : Subsingleton (Abelian.Ext X X n) := by
  open Abelian.Ext in
  have pre : Function.Injective (fun z : Abelian.Ext X X n => (mk₀ e.inv).comp z (zero_add n)) := by
    intro a b h
    have hh := congrArg (fun z : Abelian.Ext Y X n => (mk₀ e.hom).comp z (zero_add n)) h
    simpa only [← comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, Iso.hom_inv_id, mk₀_id_comp] using hh
  open Abelian.Ext in
  have post : Function.Injective (fun z : Abelian.Ext Y X n => z.comp (mk₀ e.hom) (add_zero n)) := by
    intro a b h
    have hh := congrArg (fun z : Abelian.Ext Y Y n => z.comp (mk₀ e.inv) (add_zero n)) h
    simpa only [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, Iso.hom_inv_id, comp_mk₀_id] using hh
  exact (post.comp pre).subsingleton

private abbrev liftedX : ModuleCat.{w} LiftA.{u,v} :=
  (liftModuleFunctor ringEquivA).obj fundamentalSequence.X₃

private lemma liftedX_finite : Module.Finite LiftA.{u,v} (liftedX.{u,v,w}) := by
  let base : liftedX.{u,v,w} := ULift.up (1 : ℚ)
  apply Module.Finite.of_surjective (LinearMap.toSpanSingleton LiftA _ base)
  rintro ⟨q⟩
  obtain ⟨a, ha⟩ := ringEquivA.surjective (single (1 : D) (q : ℚ))
  refine ⟨a, ?_⟩
  change ULift.up (ringEquivA a • (show trivial.asModule from (1 : ℚ))) = ULift.up q
  rw [ha]
  let x : trivial.asModule := (1 : ℚ)
  let q' : ℚ := q
  have he : single (1 : D) q' • x = (show trivial.asModule from q') := by
    refine (Representation.single_smul (ρ := trivial) _ _ _).trans ?_
    change q' * (1 : ℚ) = q'
    exact mul_one q'
  exact congrArg (fun y : trivial.asModule => ULift.up y) he

private def restricted_lift_iso :
    (liftModuleFunctor ringEquivB.{u,v}).obj restrictedSequence.X₃ ≅
      (ModuleCat.restrictScalars liftInclusion).obj liftedX.{u,v,w} := by
  let Q : ModuleCat.{w} A := (ModuleCat.uliftFunctor.{w,0} A).obj fundamentalSequence.X₃
  change (ModuleCat.restrictScalars ringEquivB.toRingHom).obj
      ((ModuleCat.restrictScalars inclusion).obj Q) ≅
    (ModuleCat.restrictScalars liftInclusion).obj ((ModuleCat.restrictScalars ringEquivA.toRingHom).obj Q)
  exact (ModuleCat.restrictScalarsComp'App ringEquivB.toRingHom inclusion
    (inclusion.comp ringEquivB.toRingHom) rfl Q).symm ≪≫
      ModuleCat.restrictScalarsComp'App liftInclusion ringEquivA.toRingHom
        (inclusion.comp ringEquivB.toRingHom) inclusion_commutes.symm Q

end

end OMA.Mo416063

open OMA.Mo416063


theorem OMA.disproof : ¬ (@OMA.S_mo_416063.claim) := by
  intro h
  letI : Module.Finite LiftA liftedX := liftedX_finite
  have hvan : ∀ i : ℕ, 1 ≤ i →
      letI := HasExt.standard (ModuleCat LiftA)
      Subsingleton (Abelian.Ext liftedX liftedX i) :=
    fun i hi => (ext_transport ringEquivA fundamentalSequence.X₃ i).2 (ambient_vanishing i hi)
  letI : IsNoetherianRing A := group_ring_noetherian
  have noeth : IsNoetherianRing LiftA :=
    isNoetherianRing_of_ringEquiv A ringEquivA.symm
  have bad := h LiftD LiftQ liftedX hvan LiftH noeth 1 (by decide)
  letI := HasExt.standard (ModuleCat LiftB)
  have h' := ext_subsingleton_of_iso restricted_lift_iso 1 bad
  exact restricted_nonvanishing ((ext_transport ringEquivB restrictedSequence.X₃ 1).1 h')
