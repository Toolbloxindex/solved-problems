import OMAStatements.S_mo_293035
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Flat.Localization
open Set TopologicalSpace

private lemma mo293035_closure_inter {T : Type*} [TopologicalSpace T] {C U : Set T}
    (hC : IsIrreducible C) (hc : IsClosed C) (hu : IsOpen U) (hne : (C ∩ U).Nonempty) :
    closure (C ∩ U) = C := by
  refine subset_antisymm (closure_minimal inter_subset_left hc) ?_
  intro x hx
  rw [mem_closure_iff]
  intro V hv hxV
  obtain ⟨y, hyC, hyV, hyU⟩ := hC.2 V U hv hu ⟨x, hx, hxV⟩ hne
  exact ⟨y, hyV, hyC, hyU⟩

private lemma mo293035_irreducible_restrict {T : Type*} [TopologicalSpace T] {C U : Set T}
    (hC : IsIrreducible C) (hu : IsOpen U) (hne : (C ∩ U).Nonempty) :
    IsIrreducible ((Subtype.val : U → T) ⁻¹' C) := by
  obtain ⟨x, hx, hxU⟩ := hne
  refine ⟨⟨⟨x, hxU⟩, hx⟩, ?_⟩
  intro V W hV hW hCV hCW
  change ∃ v : Set T, IsOpen v ∧ Subtype.val ⁻¹' v = V at hV
  change ∃ w : Set T, IsOpen w ∧ Subtype.val ⁻¹' w = W at hW
  obtain ⟨v, hv, rfl⟩ := hV
  obtain ⟨w, hw, rfl⟩ := hW
  obtain ⟨a, haC, hav⟩ := hCV
  obtain ⟨b, hbC, hbw⟩ := hCW
  obtain ⟨y, hyC, hyv, hyw⟩ :=
    hC.2 (U ∩ v) (U ∩ w) (hu.inter hv) (hu.inter hw)
      ⟨a.1, haC, a.2, hav⟩ ⟨b.1, hbC, b.2, hbw⟩
  exact ⟨⟨y, hyv.1⟩, hyC, hyv.2, hyw.2⟩

private lemma mo293035_component_preimage {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] {C : Set T}
    (hC : C ∈ irreducibleComponents T) (f : S → T) (hf : Topology.IsOpenEmbedding f)
    (hne : (f ⁻¹' C).Nonempty) : f ⁻¹' C ∈ irreducibleComponents S := by
  refine ⟨⟨hne, ?_⟩, ?_⟩
  · intro V W hV hW hCV hCW
    obtain ⟨a, haC, haV⟩ := hCV
    obtain ⟨b, hbC, hbW⟩ := hCW
    obtain ⟨y, hyC, ⟨v, hv, rfl⟩, ⟨w, hw, hfw⟩⟩ :=
      hC.1.2 (f '' V) (f '' W) (hf.isOpenMap _ hV) (hf.isOpenMap _ hW)
        ⟨f a, haC, a, haV, rfl⟩ ⟨f b, hbC, b, hbW, rfl⟩
    exact ⟨v, hyC, hv, (hf.injective hfw) ▸ hw⟩
  · intro D hD hCD
    have hirr : IsIrreducible (closure (f '' D)) :=
      (hD.image _ hf.continuous.continuousOn).closure
    have heq : closure (f '' (f ⁻¹' C)) = C := by
      rw [image_preimage_eq_inter_range]
      obtain ⟨x, hx⟩ := hne
      exact mo293035_closure_inter hC.1 (isClosed_of_mem_irreducibleComponents C hC)
        hf.isOpen_range ⟨f x, hx, x, rfl⟩
    have hsub : C ⊆ closure (f '' D) := heq ▸ closure_mono (image_mono hCD)
    intro x hx
    exact (hC.2 hirr hsub) (subset_closure ⟨x, hx, rfl⟩)

private lemma mo293035_component_meets_open {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] {C : Set S} {U : Set T}
    (hC : C ∈ irreducibleComponents S) (f : S → T)
    (hgen : ∀ (x : S) (y : T), Specializes y (f x) → ∃ z, Specializes z x ∧ f z = y)
    {x : S} {y : T} (hx : IsGenericPoint x C) (hy : IsGenericPoint y (univ : Set T))
    (hU : IsOpen U) (hne : U.Nonempty) : (C ∩ f ⁻¹' U).Nonempty := by
  obtain ⟨z, hzx, hz⟩ := hgen x y (hy.specializes (mem_univ (f x)))
  have hsub : C ⊆ closure ({z} : Set S) := by
    rw [← hx.def]
    exact closure_minimal (singleton_subset_iff.mpr hzx.mem_closure) isClosed_closure
  have hzC := (hC.2 isIrreducible_singleton.closure hsub)
    (subset_closure (mem_singleton z))
  have hyU : y ∈ U := by
    by_contra hn
    obtain ⟨w, hw⟩ := hne
    have hcl := closure_minimal (singleton_subset_iff.mpr hn) hU.isClosed_compl
    rw [hy.def] at hcl
    exact (hcl (mem_univ w)) hw
  exact ⟨z, hzC, show f z ∈ U from hz ▸ hyU⟩

private lemma mo293035_dim_le_cover {T : Type*} [TopologicalSpace T] {ι : Type*}
    (U : ι → Set T) (hu : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (d : WithBot ℕ∞) (hd : ∀ i, topologicalKrullDim (U i) ≤ d) :
    topologicalKrullDim T ≤ d := by
  change (⨆ s : LTSeries (IrreducibleCloseds T), (s.length : WithBot ℕ∞)) ≤ d
  refine iSup_le fun s => ?_
  obtain ⟨x, hx⟩ := (s 0).isIrreducible.nonempty
  obtain ⟨i, hi⟩ := hcov x
  have hm (j : Fin (s.length + 1)) : ((s j : Set T) ∩ U i).Nonempty :=
    ⟨x, (s.strictMono.monotone (Fin.zero_le j)) hx, hi⟩
  let t (j : Fin (s.length + 1)) : IrreducibleCloseds (U i) :=
    ⟨Subtype.val ⁻¹' (s j : Set T),
      mo293035_irreducible_restrict (s j).isIrreducible (hu i) (hm j),
      (s j).isClosed.preimage continuous_subtype_val⟩
  have ht (j : Fin s.length) : t j.castSucc < t j.succ := by
    have hs : s j.castSucc < s j.succ := s.step j
    refine lt_of_le_of_ne (fun _ hz => hs.le hz) ?_
    intro he
    have hc (j : Fin (s.length + 1)) :
        closure (Subtype.val '' (t j : Set (U i))) = (s j : Set T) := by
      change closure (Subtype.val '' (Subtype.val ⁻¹' (s j : Set T))) = _
      rw [image_preimage_eq_inter_range, Subtype.range_val]
      exact mo293035_closure_inter (s j).isIrreducible (s j).isClosed (hu i) (hm j)
    exact hs.ne (SetLike.coe_injective ((hc _).symm.trans (by rw [he, hc])))
  let r : LTSeries (IrreducibleCloseds (U i)) := ⟨s.length, t, ht⟩
  exact (le_iSup (fun s : LTSeries (IrreducibleCloseds (U i)) => (s.length : WithBot ℕ∞)) r).trans (hd i)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private lemma mo293035_dim_empty {T : Type*} [TopologicalSpace T] [IsEmpty T] :
    topologicalKrullDim T = ⊥ := by
  change (⨆ s : LTSeries (IrreducibleCloseds T), (s.length : WithBot ℕ∞)) = ⊥
  refine le_antisymm (iSup_le fun s => ?_) bot_le
  obtain ⟨x, _⟩ := (s 0).isIrreducible.nonempty
  exact isEmptyElim x

private def mo293035_closeds_map {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T)
    (a : IrreducibleCloseds S) : IrreducibleCloseds T :=
  ⟨e '' (a : Set S), a.isIrreducible.image _ e.continuous.continuousOn,
    e.isClosedMap _ a.isClosed⟩

private lemma mo293035_dim_homeomorph {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) :
    topologicalKrullDim S = topologicalKrullDim T := by
  apply Order.krullDim_eq_of_orderIso
  refine
    { toFun := mo293035_closeds_map e
      invFun := mo293035_closeds_map e.symm
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · intro a
    apply SetLike.coe_injective
    change e.symm '' (e '' (a : Set S)) = a
    rw [Set.image_image]
    simp
  · intro b
    apply SetLike.coe_injective
    change e '' (e.symm '' (b : Set T)) = b
    rw [Set.image_image]
    simp
  · intro a b
    change e '' (a : Set S) ⊆ e '' (b : Set S) ↔ (a : Set S) ⊆ (b : Set S)
    exact Set.image_subset_image_iff e.injective

private def mo293035_restrict_homeomorph {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) (C : Set T) :
    (e ⁻¹' C) ≃ₜ C where
  toFun x := ⟨e x.1, x.2⟩
  invFun x := ⟨e.symm x.1, by change e (e.symm x.1) ∈ C; simpa only [e.apply_symm_apply] using x.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def mo293035_swap_subspaces {T : Type*} [TopologicalSpace T] (C W : Set T) :
    {x : W // x.1 ∈ C} ≃ₜ {x : C // x.1 ∈ W} where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma mo293035_affine_component_dimension {R : Type*} [CommRing R]
    (C : Set (PrimeSpectrum R)) (hC : C ∈ irreducibleComponents (PrimeSpectrum R))
    (d : WithBot ℕ∞) (h : ∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) = d) :
    topologicalKrullDim C = d := by
  rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hC
  obtain ⟨p, hp, rfl⟩ := hC
  let f := Ideal.Quotient.mk p
  have he := PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R ⧸ p) f
    Ideal.Quotient.mk_surjective
  have hr : range (PrimeSpectrum.comap f) = PrimeSpectrum.zeroLocus (p : Set R) := by
    have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
    have hker : RingHom.ker f = p := Ideal.mk_ker
    calc
      _ = PrimeSpectrum.zeroLocus (RingHom.ker f : Set R) :=
        range_comap_of_surjective (R ⧸ p) f hs
      _ = _ := by rw [hker]
  calc
    _ = topologicalKrullDim (PrimeSpectrum (R ⧸ p)) :=
      (mo293035_dim_homeomorph (he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))).symm
    _ = ringKrullDim (R ⧸ p) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R ⧸ p)
    _ = _ := h p hp

open scoped TensorProduct

private def mo293035_scheme_homeomorph {A B : Scheme} (e : A ≅ B) : A ≃ₜ B where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by
    change (e.hom ≫ e.inv) x = x
    rw [e.hom_inv_id]
    rfl
  right_inv x := by
    change (e.inv ≫ e.hom) x = x
    rw [e.inv_hom_id]
    rfl
  continuous_toFun := e.hom.continuous
  continuous_invFun := e.inv.continuous

private lemma mo293035_fraction_flat {A R : Type*} [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [Algebra A R]
    (hAR : Function.Injective (algebraMap A R)) :
    Module.Flat A (FractionRing R) := by
  let L := FractionRing R
  let F := FractionRing A
  let f : A →+* L := (algebraMap R L).comp (algebraMap A R)
  have hf : Function.Injective f := (IsFractionRing.injective R L).comp hAR
  let g : F →+* L := IsFractionRing.lift hf
  let : Algebra F L := g.toAlgebra
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun a => by
    change f a = g (algebraMap A F a)
    simp [g]
  exact Module.Flat.trans A F L

private lemma mo293035_tensor_regular {A B R : Type*} [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [Algebra A R]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Flat A B]
    (hAR : Function.Injective (algebraMap A R))
    (b : B) (hb : b ≠ 0) : algebraMap B (B ⊗[A] R) b ∈ nonZeroDivisors (B ⊗[A] R) := by
  let L := FractionRing R
  have : Module.Flat A L := mo293035_fraction_flat hAR
  have : Module.Flat B (B ⊗[A] L) := inferInstance
  let g : B ⊗[A] R →ₐ[B] B ⊗[A] L := Algebra.TensorProduct.map (AlgHom.id B B) (IsScalarTower.toAlgHom A R L)
  have hg : Function.Injective g := by
    change Function.Injective (LinearMap.lTensor B (IsScalarTower.toAlgHom A R L).toLinearMap)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (IsFractionRing.injective R L)
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  have e := congrArg g hx
  rw [map_mul, map_zero, AlgHom.commutes] at e
  apply hg
  rw [map_zero]
  let M := B ⊗[A] L
  have hbx : b • g x = 0 := by
    exact (Algebra.smul_def b (g x)).trans (by simpa only [mul_comm] using e)
  have hm : Function.Injective (LinearMap.mulLeft B b) := fun _ _ h => mul_left_cancel₀ hb h
  have ht := Module.Flat.rTensor_preserves_injective_linearMap (M := M) _ hm
  have hzero : (LinearMap.mulLeft B b).rTensor M (1 ⊗ₜ[B] g x) =
      (LinearMap.mulLeft B b).rTensor M 0 := by
    rw [LinearMap.rTensor_tmul, map_zero]
    apply (TensorProduct.lid B M).injective
    simpa only [TensorProduct.lid_tmul, LinearMap.mulLeft_apply, mul_one, map_zero] using hbx
  have h := congrArg (TensorProduct.lid B M) (ht hzero)
  simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using h

private lemma mo293035_polynomial_dim (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) k) = n := by
  induction n with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv k (Fin 0)
    rw [ringKrullDim_eq_of_ringEquiv e]
    exact le_antisymm Order.krullDim_nonpos_of_subsingleton Order.krullDim_nonneg
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing, ih]
    norm_cast

private lemma mo293035_lift_prime_chain {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (s : LTSeries (PrimeSpectrum A)) :
    ∀ (I : Ideal B), I.comap (algebraMap A B) ≤ s.head.asIdeal →
      ∃ t : LTSeries (PrimeSpectrum B),
        t.length = s.length ∧ I ≤ t.head.asIdeal ∧
          PrimeSpectrum.comap (algebraMap A B) t.head = s.head := by
  let f := algebraMap A B
  induction s using RelSeries.inductionOn with
  | singleton p =>
    intro I hI
    obtain ⟨Q, hIQ, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal I hI
    let q : PrimeSpectrum B := ⟨Q, hQ⟩
    exact ⟨RelSeries.singleton _ q, rfl, hIQ, PrimeSpectrum.ext hcomap⟩
  | cons s p hp ih =>
    intro I hI
    obtain ⟨Q, hIQ, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal I hI
    let q : PrimeSpectrum B := ⟨Q, hQ⟩
    have hc : PrimeSpectrum.comap f q = p := PrimeSpectrum.ext hcomap
    have hp' : p < s.head := hp
    obtain ⟨t, hlen, hQt, ht⟩ := ih Q (hcomap.symm ▸ hp'.le)
    have hlt : q < t.head := by
      refine lt_of_le_of_ne hQt fun he => hp'.ne ?_
      calc
        p = PrimeSpectrum.comap f q := hc.symm
        _ = PrimeSpectrum.comap f t.head := congrArg (PrimeSpectrum.comap f) he
        _ = s.head := ht
    refine ⟨t.cons q hlt, ?_, ?_, ?_⟩
    · simp [hlen]
    · exact hIQ
    · exact hc

private lemma mo293035_dim_integral {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (h : Function.Injective (algebraMap A B)) :
    ringKrullDim A = ringKrullDim B := by
  let f := algebraMap A B
  refine le_antisymm ?_ ?_
  · change (⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞)) ≤ ringKrullDim B
    refine iSup_le fun s => ?_
    have hb : (⊥ : Ideal B).comap f ≤ s.head.asIdeal := by
      rw [Ideal.comap_bot_of_injective f h]
      exact bot_le
    obtain ⟨t, hlen, _, _⟩ := mo293035_lift_prime_chain s _ hb
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim t
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
    intro P Q hPQ
    exact Ideal.IsIntegral.comap_lt_comap hPQ

private lemma mo293035_minimal_comap_eq_bot {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hreg : ∀ a ≠ 0, f a ∈ nonZeroDivisors B)
    {p : Ideal B} (hp : p ∈ minimalPrimes B) : p.comap f = ⊥ := by
  refine eq_bot_iff.mpr fun a ha => ?_
  rw [Ideal.mem_bot]
  by_contra hne
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp)
    (show f a ∈ p from ha) (hreg a hne)

private lemma mo293035_integral_component_dim {B D T : Type*}
    [CommRing B] [CommRing D] [CommRing T] [Algebra B D] [Algebra.IsIntegral B D]
    (c : D ≃+* T)
    (h : ∀ b ≠ 0, algebraMap B D b ∈ nonZeroDivisors D)
    (P : Ideal T) (hP : P ∈ minimalPrimes T) :
    ringKrullDim (T ⧸ P) = ringKrullDim B := by
  let φ : B →+* T := c.toRingHom.comp (algebraMap B D)
  let ψ : D →+* (T ⧸ P) := (Ideal.Quotient.mk P).comp c.toRingHom
  let : Algebra D (T ⧸ P) := ψ.toAlgebra
  let : Algebra B (T ⧸ P) := ((Ideal.Quotient.mk P).comp φ).toAlgebra
  have : IsScalarTower B D (T ⧸ P) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral B (T ⧸ P) := by
    refine ⟨fun x => ?_⟩
    have hs : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp c.surjective
    obtain ⟨y, rfl⟩ := hs x
    exact (show IsIntegral B y from Algebra.IsIntegral.isIntegral y).algebraMap
  have hreg (b : B) (hb : b ≠ 0) : φ b ∈ nonZeroDivisors T := by
    have hr := h b hb
    rw [mem_nonZeroDivisors_iff_right] at hr ⊢
    intro t ht
    obtain ⟨x, rfl⟩ := c.surjective t
    have hx : c (x * algebraMap B D b) = c 0 := by
      rw [map_mul, map_zero]
      exact ht
    rw [hr x (c.injective hx), map_zero]
  have hinj : Function.Injective (algebraMap B (T ⧸ P)) := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply eq_bot_iff.mpr
    intro b hb
    have hz : (Ideal.Quotient.mk P) (φ b) = 0 := RingHom.mem_ker.mp hb
    have hm : φ b ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hz
    change b ∈ P.comap φ at hm
    rwa [mo293035_minimal_comap_eq_bot φ hreg hP] at hm
  exact (mo293035_dim_integral hinj).symm

private theorem mo293035_affine_tensor_dim
    (k K R : Type*) [Field k] [Field K] [CommRing R] [IsDomain R]
    [Algebra k K] [Algebra k R] [Algebra.FiniteType k R]
    (P : Ideal (R ⊗[k] K)) (hP : P ∈ minimalPrimes (R ⊗[k] K)) :
    ringKrullDim ((R ⊗[k] K) ⧸ P) = ringKrullDim R := by
  obtain ⟨n, e, he, hf⟩ := exists_finite_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin n) k
  let B := A ⊗[k] K
  let T := R ⊗[k] K
  let : Algebra A R := e.toRingHom.toAlgebra
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  have : Module.Finite A R := RingHom.finite_algebraMap.mp hf
  have : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
  let eB : B ≃+* MvPolynomial (Fin n) K :=
    (Algebra.TensorProduct.comm k A K).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv k K).toRingEquiv
  have : IsDomain B := eB.injective.isDomain eB
  have : Module.Flat A B := Module.Flat.baseChange k A K
  let D := B ⊗[A] R
  let c : D ≃+* T :=
    ((Algebra.TensorProduct.comm A B R).trans
      (Algebra.TensorProduct.cancelBaseChange k A A R K)).toRingEquiv
  have : Module.Finite B D := inferInstance
  have : Algebra.IsIntegral B D := Algebra.IsIntegral.of_finite B D
  calc
    _ = ringKrullDim B := mo293035_integral_component_dim c
      (mo293035_tensor_regular (A := A) (B := B) (R := R) he) P hP
    _ = n := (ringKrullDim_eq_of_ringEquiv eB).trans (mo293035_polynomial_dim K n)
    _ = ringKrullDim A := (mo293035_polynomial_dim k n).symm
    _ = ringKrullDim R := mo293035_dim_integral (A := A) (B := R) he

universe u

set_option maxHeartbeats 600000 in
private theorem mo293035_chart_dim {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {R : CommRingCat} (j : Spec R ⟶ X) [IsOpenImmersion j]
    [Nonempty ↥(Spec R)]
    (D : Set ↥(pullback j (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))))))
    (hD : D ∈ irreducibleComponents _) :
    topologicalKrullDim D = topologicalKrullDim ↥(Spec R) := by
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let p := pullback.fst f g
  let r : CommRingCat.of k ⟶ R := Spec.preimage (j ≫ f)
  let : Algebra k R := r.hom.toAlgebra
  have hr : Spec.map (CommRingCat.ofHom (algebraMap k R)) = j ≫ f := Spec.map_preimage _
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    hr.symm ▸ (inferInstance : LocallyOfFiniteType (j ≫ f))
  have : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  have : AlgebraicGeometry.IsIntegral (Spec R) := isIntegral_of_isOpenImmersion j
  have : IsDomain R := (affine_isIntegral_iff R).mp inferInstance
  let hRing := CommRingCat.isPushout_tensorProduct k R K
  let hSpec := (hRing.op.map Scheme.Spec).flip
  let i₁ : Spec (.of (R ⊗[k] K)) ≅ pullback (Spec.map (CommRingCat.ofHom (algebraMap k R))) g :=
    hSpec.isoPullback
  let i₂ := pullback.congrHom hr (rfl : g = g)
  let h₁ := (IsPullback.of_hasPullback j p).flip
  let h₂ := (IsPullback.of_hasPullback f g).flip
  let i₃ : pullback j p ≅ pullback (j ≫ f) g :=
    (h₁.paste_horiz h₂).flip.isoPullback
  let i := i₁.trans (i₂.trans i₃.symm)
  let e := mo293035_scheme_homeomorph i
  have hne : (i.hom ⁻¹' D).Nonempty := by
    obtain ⟨x, hx⟩ := hD.1.nonempty
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨y, hx⟩
  have hC := mo293035_component_preimage hD i.hom i.hom.isOpenEmbedding hne
  calc
    _ = topologicalKrullDim (i.hom ⁻¹' D) :=
      (mo293035_dim_homeomorph (mo293035_restrict_homeomorph e D)).symm
    _ = ringKrullDim R := mo293035_affine_component_dimension _ hC _
      (mo293035_affine_tensor_dim k K R)
    _ = _ := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).symm

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_293035.main := by
  intro k hk X f hX hf hq K hK hA
  dsimp only
  intro C hC
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let p : pullback f g ⟶ X := pullback.fst f g
  let U (i : X.affineCover.I₀) : Set X := Set.range (X.affineCover.f i)
  let V (i : X.affineCover.I₀) : Set C :=
    {x | p x.1 ∈ U i}
  have hu (i : X.affineCover.I₀) : IsOpen (U i) :=
    (X.affineCover.f i).isOpenEmbedding.isOpen_range
  have hc (x : X) : ∃ i, x ∈ U i :=
    ⟨X.affineCover.idx x, X.affineCover.covers x⟩
  have hvc (x : C) : ∃ i, x ∈ V i := hc (p x.1)
  have hv (i : X.affineCover.I₀) : IsOpen (V i) :=
    (hu i).preimage (p.continuous.comp continuous_subtype_val)
  have hgen : GeneralizingMap p := by
    have hg : Flat g := by
      apply Flat.SpecMap_iff.mpr
      change (algebraMap k K).Flat
      exact RingHom.flat_algebraMap_iff.mpr inferInstance
    have hp : Flat p := by infer_instance
    exact Flat.generalizingMap p
  have hgen' (x : ↥(pullback f g)) (y : X) (h : Specializes y (p x)) :
      ∃ z, Specializes z x ∧ p z = y := by
    obtain ⟨z, hz, heq⟩ := hgen h
    exact ⟨z, by assumption, by first | assumption | symm; assumption⟩
  have hclosed := isClosed_of_mem_irreducibleComponents C hC
  have hirr : IsIrreducible C := hC.1
  obtain ⟨x, hx⟩ := QuasiSober.sober hirr hclosed
  have hXirr : IsIrreducible (univ : Set X) := IrreducibleSpace.isIrreducible_univ X
  obtain ⟨y, hy⟩ := QuasiSober.sober hXirr isClosed_univ
  have hlocal (i : X.affineCover.I₀) :
      topologicalKrullDim (V i) = topologicalKrullDim (U i) := by
    by_cases hU : (U i).Nonempty
    · have hne : (C ∩ p ⁻¹' U i).Nonempty :=
        mo293035_component_meets_open hC p hgen'
          hx hy (hu i) hU
      let j := X.affineCover.f i
      have hj : IsOpenImmersion j := (inferInstance : IsOpenImmersion (X.affineCover.f i))
      let q := pullback.snd j p
      have he := q.isOpenEmbedding
      have hr : range q = p ⁻¹' U i := Scheme.Pullback.range_snd j p
      have hpre : (q ⁻¹' C).Nonempty := by
        obtain ⟨z, hz, hzu⟩ := hne
        obtain ⟨w, rfl⟩ : z ∈ range q := hr.symm ▸ hzu
        exact ⟨w, hz⟩
      have hComp' := mo293035_component_preimage hC q he hpre
      let e := he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
      let eC := (mo293035_restrict_homeomorph e (Subtype.val ⁻¹' C)).trans
        (mo293035_swap_subspaces C (p ⁻¹' U i))
      have hdim := mo293035_dim_homeomorph eC
      change topologicalKrullDim (q ⁻¹' C) = topologicalKrullDim (V i) at hdim
      rw [← hdim, ← mo293035_dim_homeomorph j.isOpenEmbedding.isEmbedding.toHomeomorph]
      have hN : Nonempty ↥(X.affineCover.X i) := by
        obtain ⟨z, hz⟩ := hU
        obtain ⟨w, hw⟩ : z ∈ range j := hz
        exact ⟨w⟩
      exact @mo293035_chart_dim k K hk hK hA X hX f hf _ j hj hN _ hComp'
    · have hUempty : IsEmpty (U i) := ⟨fun x => hU ⟨x.1, x.2⟩⟩
      have hVempty : IsEmpty (V i) := ⟨fun x => hU ⟨p x.1.1, x.2⟩⟩
      rw [mo293035_dim_empty, mo293035_dim_empty]
  refine le_antisymm (mo293035_dim_le_cover V hv hvc _ ?_)
    (mo293035_dim_le_cover U hu hc _ ?_)
  · intro i
    rw [hlocal i]
    exact topologicalKrullDim_subspace_le X (U i)
  · intro i
    rw [← hlocal i]
    exact topologicalKrullDim_subspace_le C (V i)
