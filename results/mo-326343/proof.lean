import OMAStatements.S_mo_326343

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped AlgebraicGeometry

namespace OMA

lemma mo326343_locallyClosed_of_finite_boundary {T : Type*} [TopologicalSpace T]
    {s : Set T} (hf : (closure s \ s).Finite)
    (hc : ∀ x ∈ closure s \ s, IsClosed ({x} : Set T)) : IsLocallyClosed s := by
  classical
  have hb : ∀ t : Set T, t.Finite → (∀ x ∈ t, IsClosed ({x} : Set T)) → IsClosed t := by
    intro t ht
    induction t, ht using Set.Finite.induction_on with
    | empty => exact fun _ => isClosed_empty
    | @insert x t hxt ht ih =>
      intro hall
      rw [Set.insert_eq]
      exact (hall x (Set.mem_insert _ _)).union (ih fun y hy => hall y (Set.mem_insert_of_mem _ hy))
  have hs : s = (closure s \ s)ᶜ ∩ closure s := by
    ext x
    constructor
    · intro hx
      exact ⟨fun h => h.2 hx, subset_closure hx⟩
    · rintro ⟨hn, hcl⟩
      by_contra hx
      exact hn ⟨hcl, hx⟩
  rw [hs]
  exact (hb _ hf hc).isOpen_compl.isLocallyClosed.inter isClosed_closure.isLocallyClosed

lemma mo326343_finite_of_closed_points {T : Type*}
    [TopologicalSpace T] [NoetherianSpace T] [QuasiSober T]
    {s : Set T} (hs : IsClosed s) (hpts : ∀ x ∈ s, IsClosed ({x} : Set T)) :
    s.Finite := by
  obtain ⟨S, hSf, hSc, hSi, hEq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [hEq, Set.sUnion_eq_biUnion]
  apply hSf.biUnion
  intro t ht
  have hg := (hSi t ht).isGenericPoint_genericPoint (hSc t ht)
  have hc := hpts _ (hEq.symm ▸ Set.mem_sUnion.mpr ⟨t, ht, hg.mem⟩)
  have heq : t = {_} := hg.def.symm.trans hc.closure_eq
  rw [heq]
  exact Set.finite_singleton _

lemma mo326343_closed_of_two_points {T : Type*} [TopologicalSpace T] [T0Space T]
    (hdim : topologicalKrullDim T ≤ 1) {g x : T} (hg : g ⤳ x) (hneq : g ≠ x) :
    IsClosed ({x} : Set T) := by
  have hchain : ∀ {a b c : IrreducibleCloseds T}, a < b → b < c → False := by
    intro a b c hab hbc
    let l : LTSeries (IrreducibleCloseds T) :=
      ⟨2, ![a, b, c], by intro i; fin_cases i <;> assumption⟩
    have hl := Order.LTSeries.length_le_krullDim l
    change (2 : WithBot ℕ∞) ≤ topologicalKrullDim T at hl
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) (hl.trans hdim)
  let C (z : T) : IrreducibleCloseds T :=
    by
    refine ⟨closure {z}, ?_, ?_⟩ <;> first | exact isClosed_closure | exact isIrreducible_singleton.closure
  have hlt : ∀ {a b : T}, a ⤳ b → a ≠ b → C b < C a := by
    intro a b h hab
    apply lt_of_le_not_ge
    · change closure {b} ⊆ closure {a}
      exact specializes_iff_closure_subset.mp h
    · intro h'
      change closure {a} ⊆ closure {b} at h'
      exact hab (h.antisymm (specializes_iff_closure_subset.mpr h')).eq
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun y hy => ?_) subset_closure
  by_contra hy'
  exact hchain (hlt (specializes_iff_mem_closure.mpr hy) (Ne.symm (Set.notMem_singleton_iff.mp hy'))) (hlt hg hneq)

lemma mo326343_constructible_open_generic {T : Type*} [TopologicalSpace T]
    {s : Set T} (hs : Topology.IsConstructible s) (g : T) (hg : g ∈ s) :
    ∃ U : Set T, IsOpen U ∧ g ∈ U ∧ U ∩ closure {g} ⊆ s := by
  have hh : ∃ U : Set T, IsOpen U ∧ g ∈ U ∧
      ∀ x ∈ U ∩ closure {g}, (x ∈ s ↔ g ∈ s) := by
    refine Topology.IsConstructible.empty_union_induction
      (p := fun s _ => ∃ U : Set T, IsOpen U ∧ g ∈ U ∧
        ∀ x ∈ U ∩ closure {g}, (x ∈ s ↔ g ∈ s)) ?_ ?_ ?_ hs
    · intro U hU _
      by_cases hgU : g ∈ U
      · exact ⟨U, hU, hgU, fun x hx => iff_of_true hx.1 hgU⟩
      · have hcl : closure ({g} : Set T) ⊆ Uᶜ :=
          closure_minimal (Set.singleton_subset_iff.mpr hgU) hU.isClosed_compl
        exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun x hx => iff_of_false (hcl hx.2) hgU⟩
    · rintro s _ t _ ⟨U, hU, hgU, H⟩ ⟨V, hV, hgV, J⟩
      refine ⟨U ∩ V, hU.inter hV, ⟨hgU, hgV⟩, fun x hx => ?_⟩
      exact or_congr (H x ⟨hx.1.1, hx.2⟩) (J x ⟨hx.1.2, hx.2⟩)
    · rintro t _ ⟨U, hU, hgU, H⟩
      exact ⟨U, hU, hgU, fun x hx => not_congr (H x hx)⟩
  obtain ⟨U, hU, hgU, H⟩ := hh
  exact ⟨U, hU, hgU, fun x hx => (H x hx).mpr hg⟩

lemma mo326343_prime_between_avoiding {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {p m : Ideal R} [p.IsPrime] [m.IsPrime]
    (hp : ⊥ < p) (hpm : p < m) {a : R} (ha : a ≠ 0) :
    ∃ r : Ideal R, r.IsPrime ∧ ⊥ < r ∧ r < m ∧ a ∉ r := by
  classical
  have hhigh {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (hP : ⊥ < P) (hPQ : P < Q) :
      2 ≤ Q.height := by
    have hPheight : 1 ≤ P.height := by
      simpa using Ideal.height_add_one_le_of_lt_of_isPrime hP
    calc
      2 = 1 + 1 := by decide
      _ ≤ P.height + 1 := by gcongr
      _ ≤ Q.height := Ideal.height_add_one_le_of_lt_of_isPrime hPQ
  have hmheight := hhigh hp hpm
  let I : Ideal R := Ideal.span {a}
  -- Avoid the minimal primes over a and the zero prime when choosing b.
  let F : Finset (Ideal R) := insert ⊥ (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).toFinset
  have havoid : ¬ (m : Set R) ⊆ ⋃ j ∈ (↑F : Set (Ideal R)), (j : Set R) := by
    intro hm
    obtain ⟨j, hj, hmj⟩ :=
      (Ideal.subset_union_prime (s := F) (f := id) ⊥ ⊥ (fun j hj hbot _ => by
        have hj' : j ∈ I.minimalPrimes :=
          (Set.Finite.mem_toFinset _).mp ((Finset.mem_insert.mp hj).resolve_left hbot)
        exact hj'.1.1)).mp hm
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact (not_le_of_gt (hp.trans hpm)) hmj
    · have hmin : j ∈ I.minimalPrimes := (Set.Finite.mem_toFinset _).mp hj'
      have hlow := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I j hmin
      exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hmheight.trans ((Ideal.height_mono hmj).trans hlow))
  obtain ⟨b, hbm, hbAvoid⟩ := Set.not_subset.mp havoid
  have hbn : ∀ j ∈ F, b ∉ j := fun j hj hb =>
    hbAvoid (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hb⟩⟩)
  have hb : b ≠ 0 := fun he => hbn ⊥ (Finset.mem_insert_self _ _) (he.symm ▸ (⊥ : Ideal R).zero_mem)
  obtain ⟨r, hr, hrm⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {b}) (J := m) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbm))
  haveI : r.IsPrime := hr.1.1
  have hrlt : ⊥ < r := by
    refine bot_lt_iff_ne_bot.mpr ?_
    intro he
    exact hb (Ideal.mem_bot.mp (he ▸ hr.1.2 (Ideal.subset_span (Set.mem_singleton b))))
  have hrlow := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {b}) r hr
  have hrmlt : r < m := by
    refine lt_of_le_of_ne hrm ?_
    intro he
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hmheight.trans (he ▸ hrlow))
  refine ⟨r, inferInstance, hrlt, hrmlt, fun har => ?_⟩
  obtain ⟨j, hj, hjr⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := r) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr har))
  haveI : j.IsPrime := hj.1.1
  have hjlt : ⊥ < j := by
    refine bot_lt_iff_ne_bot.mpr ?_
    intro he
    exact ha (Ideal.mem_bot.mp (he ▸ hj.1.2 (Ideal.subset_span (Set.mem_singleton a))))
  have heq : j = r := by
    by_contra hn
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) ((hhigh hjlt (lt_of_le_of_ne hjr hn)).trans hrlow)
  exact hbn j (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr hj))
    (heq.symm ▸ hr.1.2 (Ideal.subset_span (Set.mem_singleton b)))

lemma mo326343_projectivePlane_finite_type :
    LocallyOfFiniteType S_mo_326343.projectivePlaneToSpec ∧
      QuasiCompact S_mo_326343.projectivePlaneToSpec := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ
  letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  letI : IsScalarTower ℂ (𝒜 0) (MvPolynomial (Fin 3) ℂ) := by
    refine IsScalarTower.of_algebraMap_eq (R := ℂ) (S := ↥(𝒜 0))
      (A := MvPolynomial (Fin 3) ℂ) ?_
    intro z
    rfl
  haveI : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin 3) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (𝒜 0) _
  let k := algebraMap ℂ (𝒜 0)
  have hk : Function.Surjective k := by
    rintro ⟨p, hp⟩
    refine ⟨MvPolynomial.coeff 0 p, Subtype.ext ?_⟩
    change MvPolynomial.C (MvPolynomial.coeff 0 p) = p
    have hdeg : p.totalDegree = 0 := by
      exact (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).2 hp
    symm
    exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom k)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.FiniteType.of_surjective k hk)
  change LocallyOfFiniteType (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom k)) ∧
    QuasiCompact (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom k))
  exact ⟨inferInstance, inferInstance⟩


lemma mo326343_spectrum_between_avoiding {R : Type*} [CommRing R] [IsNoetherianRing R]
    {q p m : PrimeSpectrum R} (hp : q < p) (hpm : p < m) {a : R}
    (ha : a ∉ q.asIdeal) :
    ∃ r : PrimeSpectrum R, q < r ∧ r < m ∧ a ∉ r.asIdeal := by
  let k := Ideal.Quotient.mk q.asIdeal
  let e := PrimeSpectrum.comap k
  let q' : PrimeSpectrum (R ⧸ q.asIdeal) := ⟨⊥, inferInstance⟩
  have hq' : e q' = q := PrimeSpectrum.ext Ideal.mk_ker
  have hle (x y : PrimeSpectrum (R ⧸ q.asIdeal)) : e x ≤ e y ↔ x ≤ y := by
    constructor
    · intro h c hc
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact h (x := b) hc
    · intro h b hb
      exact h hb
  have hlt (x y : PrimeSpectrum (R ⧸ q.asIdeal)) : e x < e y ↔ x < y := by
    simp only [lt_iff_le_not_ge, hle]
  have hpre {x : PrimeSpectrum R} (hx : q ≤ x) : x ∈ Set.range e := by
    change x ∈ Set.range (PrimeSpectrum.comap _)
    rw [PrimeSpectrum.mem_range_comap_iff, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change x.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk q.asIdeal) = x.asIdeal
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr hx
  obtain ⟨p', rfl⟩ := hpre hp.le
  obtain ⟨m', rfl⟩ := hpre (hp.trans hpm).le
  have hp' : q' < p' := (hlt _ _).mp (hq'.symm ▸ hp)
  have hpm' : p' < m' := (hlt _ _).mp hpm
  have ha' : k a ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨r, hr, hqr, hrm, hra⟩ :=
    mo326343_prime_between_avoiding (p := p'.asIdeal) (m := m'.asIdeal) hp' hpm' ha'
  refine ⟨e ⟨r, hr⟩, ?_, (hlt _ _).mpr hrm, hra⟩
  exact Eq.mp (congrArg (fun t => t < e ⟨r, hr⟩) hq') ((hlt _ _).mpr hqr)

lemma mo326343_closed_of_open_near_generic {Y : Scheme} [IsLocallyNoetherian Y]
    (g : Y) {U : Set Y} (hU : IsOpen U) (hgU : g ∈ U)
    (hclosed : ∀ x ∈ U, g ⤳ x → x ≠ g → IsClosed ({x} : Set Y))
    {x : Y} (hx : g ⤳ x) (hxg : x ≠ g) : IsClosed ({x} : Set Y) := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun z hz => ?_) subset_closure
  by_contra hzx
  have hxz := specializes_iff_mem_closure.mpr hz
  obtain ⟨R, e, he, z', rfl⟩ :
      ∃ (R : CommRingCat) (e : Spec R ⟶ Y), IsOpenImmersion e ∧ z ∈ Set.range e := by
    refine ⟨_, Y.affineCover.f (Y.affineCover.idx z), ?_, Y.affineCover.covers z⟩
    exact Y.affineCover.map_prop (Y.affineCover.idx z)
  letI : IsOpenImmersion e := he
  have he' := e.isOpenEmbedding
  obtain ⟨x', rfl⟩ : x ∈ Set.range e :=
    hxz.mem_open he'.isOpen_range (Set.mem_range_self z')
  obtain ⟨g', rfl⟩ : g ∈ Set.range e :=
    hx.mem_open he'.isOpen_range (Set.mem_range_self x')
  haveI : IsLocallyNoetherian (Spec R) := LocallyOfFiniteType.isLocallyNoetherian e
  haveI : IsNoetherianRing R := isLocallyNoetherian_Spec.mp inferInstance
  have hspec (p q : PrimeSpectrum R) : e p ⤳ e q ↔ p ≤ q := by
    rw [PrimeSpectrum.le_iff_specializes]
    exact he'.isInducing.specializes_iff
  have hlt (p q : PrimeSpectrum R) (h : e p ⤳ e q) (hne : e p ≠ e q) : p < q :=
    lt_of_le_of_ne ((hspec p q).mp h)
      (fun heq => hne (congrArg (fun t : PrimeSpectrum R => e t) heq))
  have hqx := hlt g' x' hx hxg.symm
  have hxm := hlt x' z' hxz (fun h => hzx (Set.mem_singleton_iff.mpr h.symm))
  -- A basic open inside U detects an intermediate prime in the chart.
  obtain ⟨_, ⟨a, rfl⟩, hga, haU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show g' ∈ e ⁻¹' U from hgU) (e.continuous.isOpen_preimage _ hU)
  obtain ⟨r, hgr, hrz, hra⟩ := mo326343_spectrum_between_avoiding hqx hxm hga
  have hc := hclosed (e r) (haU hra) ((hspec _ _).mpr hgr.le) (fun h => hgr.ne (he'.injective h).symm)
  have hs : e r ⤳ e z' := (hspec _ _).mpr hrz.le
  have hzr : e z' ∈ ({e r} : Set Y) := by
    simpa only [hc.closure_eq] using specializes_iff_mem_closure.mp hs
  exact hrz.ne (he'.injective (Set.mem_singleton_iff.mp hzr)).symm

lemma mo326343_image_component_boundary {X Y : Scheme}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] [JacobsonSpace Y]
    (hdim : topologicalKrullDim X ≤ 1) (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f]
    {C : Set X} (hC : IsClosed C) (hCi : IsIrreducible C) :
    (closure (f '' C) \ f '' C).Finite ∧
      ∀ y ∈ closure (f '' C) \ f '' C, IsClosed ({y} : Set Y) := by
  let g := hCi.genericPoint
  have hg : IsGenericPoint g C := hCi.isGenericPoint_genericPoint hC
  have hfg : f g ∈ f '' C := Set.mem_image_of_mem f hg.mem
  have hcl : closure (f '' C) = closure {f g} := by
    refine le_antisymm (closure_minimal ?_ isClosed_closure)
      (closure_mono (Set.singleton_subset_iff.mpr hfg))
    rintro _ ⟨x, hx, rfl⟩
    exact specializes_iff_mem_closure.mp ((hg.specializes_iff_mem.mpr hx).map f.continuous)
  have hc : Topology.IsConstructible C := by
    exact (Topology.IsConstructible.of_compl
      ((NoetherianSpace.isCompact Cᶜ).isConstructible hC.isOpen_compl))
  obtain ⟨U, hU, hgU, hUs⟩ :=
    mo326343_constructible_open_generic (f.isConstructible_image hc) (f g) hfg
  have hcloseU (y : Y) (hyU : y ∈ U) (hy : f g ⤳ y) (hne : y ≠ f g) :
      IsClosed ({y} : Set Y) := by
    obtain ⟨x, hx, rfl⟩ := hUs ⟨hyU, specializes_iff_mem_closure.mp hy⟩
    have hclosed := mo326343_closed_of_two_points hdim
      (hg.specializes_iff_mem.mpr hx) (fun he => hne (congrArg (fun t : X => f t) he).symm)
    exact f.closePoints_subset_preimage_closedPoints hclosed
  have hclose (y : Y) (hy : y ∈ closure (f '' C) \ U) : IsClosed ({y} : Set Y) := by
    apply mo326343_closed_of_open_near_generic (f g) hU hgU hcloseU
    · exact specializes_iff_mem_closure.mpr (hcl ▸ hy.1)
    · exact fun he => hy.2 (he.symm ▸ hgU)
  have hsub : closure (f '' C) \ f '' C ⊆ closure (f '' C) \ U := by
    intro y hy
    exact ⟨hy.1, fun hyU => hy.2 (hUs ⟨hyU, hcl ▸ hy.1⟩)⟩
  exact ⟨(mo326343_finite_of_closed_points (isClosed_closure.inter hU.isClosed_compl) hclose).subset hsub,
    fun y hy => hclose y (hsub hy)⟩

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_326343.main := by
  intro X _ π _ _ hdim f hcomp _
  let Y := S_mo_326343.projectivePlane
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : LocallyOfFiniteType S_mo_326343.projectivePlaneToSpec :=
    mo326343_projectivePlane_finite_type.1
  haveI : QuasiCompact S_mo_326343.projectivePlaneToSpec :=
    mo326343_projectivePlane_finite_type.2
  haveI : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian S_mo_326343.projectivePlaneToSpec
  haveI : CompactSpace Y :=
    QuasiCompact.compactSpace_of_compactSpace S_mo_326343.projectivePlaneToSpec
  haveI : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  haveI : JacobsonSpace Y :=
    LocallyOfFiniteType.jacobsonSpace S_mo_326343.projectivePlaneToSpec
  haveI : LocallyOfFiniteType (f ≫ S_mo_326343.projectivePlaneToSpec) := hcomp.symm ▸ inferInstance
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f S_mo_326343.projectivePlaneToSpec
  haveI : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  let 𝒞 := irreducibleComponents X
  have hfin : 𝒞.Finite := NoetherianSpace.finite_irreducibleComponents
  haveI : Finite 𝒞 := hfin.to_subtype
  have hb (C : Set X) (hC : C ∈ 𝒞) :=
    mo326343_image_component_boundary hdim.le f (isClosed_of_mem_irreducibleComponents C hC) hC.1
  have hcover : closure (Set.range f) ⊆ ⋃ C : 𝒞, closure (f '' (C : Set X)) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_closure)
    rintro _ ⟨x, rfl⟩
    obtain ⟨C, hC, hx⟩ := Set.mem_sUnion.mp (sUnion_irreducibleComponents (X := X) ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨⟨C, hC⟩, subset_closure (Set.mem_image_of_mem f hx)⟩
  have hsub : closure (Set.range f) \ Set.range f ⊆
      ⋃ C ∈ 𝒞, closure (f '' C) \ f '' C := by
    intro y hy
    obtain ⟨C, hCy⟩ := Set.mem_iUnion.mp (hcover hy.1)
    refine Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨C.2, hCy, ?_⟩⟩
    rintro ⟨x, _, rfl⟩
    exact hy.2 (Set.mem_range_self x)
  apply mo326343_locallyClosed_of_finite_boundary ((hfin.biUnion fun C hC => (hb C hC).1).subset hsub)
  intro y hy
  obtain ⟨C, hyC⟩ := Set.mem_iUnion.mp (hsub hy)
  obtain ⟨hC, hyC⟩ := Set.mem_iUnion.mp hyC
  exact (hb C hC).2 y hyC
