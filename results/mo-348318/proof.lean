import OMAStatements.S_mo_348318

open OMA.S_mo_348318

private theorem mo348318_card_hom {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) :
    Nat.card G ≤ Nat.card f.ker * Nat.card f.range := by
  classical
  let : Finite f.range := Finite.of_surjective (fun x : G => (⟨f x, x, rfl⟩ : f.range))
    (fun y => by obtain ⟨x, hx⟩ := y.property; exact ⟨x, Subtype.ext hx⟩)
  have hex (y : f.range) : ∃ x, f x = y := y.property
  let s (y : f.range) : G := Classical.choose (hex y)
  have hs (y : f.range) : f (s y) = y := Classical.choose_spec (hex y)
  let r (x : G) : f.range := ⟨f x, ⟨x, rfl⟩⟩
  let j (x : G) : f.ker × f.range :=
    (⟨x * (s (r x))⁻¹, by simp [hs, r]⟩, r x)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective j
  intro x y he
  have h₁ := congrArg (fun z : f.ker × f.range => (z.1 : G)) he
  have h₂ := congrArg Prod.snd he
  change r x = r y at h₂
  change x * (s (r x))⁻¹ = y * (s (r y))⁻¹ at h₁
  rw [h₂] at h₁
  exact mul_right_cancel h₁

private theorem mo348318_nilpotent_bound {G : Type*} [Group G] [Finite G]
    (f : G →* G) (n : ℕ) (h : ∀ x : G, f^[n] x = 1) :
    Nat.card G ≤ Nat.card f.ker ^ n := by
  induction n generalizing G with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at h
    let : Subsingleton G := ⟨fun x y => (h x).trans (h y).symm⟩
    simp
  | succ n ih =>
    let g : f.range →* f.range :=
      (f.comp f.range.subtype).codRestrict f.range fun x => ⟨x, rfl⟩
    have hg (x : f.range) : ∀ k : ℕ, (g^[k] x : G) = f^[k] (x : G) := by
      intro k
      induction k with
      | zero => rfl
      | succ k hk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change f (g^[k] x : G) = f (f^[k] (x : G))
        rw [hk]
    have hn (x : f.range) : g^[n] x = 1 := by
      obtain ⟨y, hy⟩ := x.property
      apply Subtype.ext
      change (g^[n] x : G) = 1
      rw [hg, ← hy]
      exact h y
    have hker : Nat.card g.ker ≤ Nat.card f.ker := by
      let j : g.ker → f.ker := fun x =>
        ⟨(x : f.range), congrArg (fun y : f.range => (y : G)) x.property⟩
      exact Nat.card_le_card_of_injective j fun _ _ he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => (z : G)) he))
    calc
      Nat.card G ≤ Nat.card f.ker * Nat.card f.range := mo348318_card_hom f
      _ ≤ Nat.card f.ker * Nat.card g.ker ^ n := Nat.mul_le_mul_left _ (ih g hn)
      _ ≤ Nat.card f.ker * Nat.card f.ker ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hker n)
      _ = Nat.card f.ker ^ (n + 1) := by rw [pow_succ']

private def mo348318_diff {G : Type*} [CommGroup G] (s : G →* G) : G →* G where
  toFun x := s x / x
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, div_mul_div_comm]

private theorem mo348318_cubic_bound {C : Type*} [CommGroup C] [Finite C]
    (s : C →* C) (hs : ∀ x, s (s (s x)) = x) :
    Nat.card (powMonoidHom (α := C) 3).ker ≤
      Nat.card (mo348318_diff s).ker ^ 3 := by
  let T := (powMonoidHom (α := C) 3).ker
  have ht (x : T) : (x : C) ^ 3 = 1 := x.property
  let sT : T →* T := (s.comp T.subtype).codRestrict T (fun x => by
    change s (x : C) ^ 3 = 1
    rw [← map_pow, ht, map_one])
  have hsT (x : T) : sT (sT (sT x)) = x := Subtype.ext (hs x)
  let d := mo348318_diff sT
  have hd (x : T) : d^[3] x = 1 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    change sT (sT (sT x / x) / (sT x / x)) / (sT (sT x / x) / (sT x / x)) = 1
    have hc (z : T) : z ^ 3 = 1 := Subtype.ext (ht z)
    simp only [map_div, hsT]
    calc
      x / sT (sT x) / (sT (sT x) / sT x) / (sT (sT x) / sT x / (sT x / x)) =
          sT x ^ 3 / sT (sT x) ^ 3 := by
        let a := Additive.ofMul x
        let b := Additive.ofMul (sT x)
        let c := Additive.ofMul (sT (sT x))
        change a - c - (c - b) - (c - b - (b - a)) = 3 • b - 3 • c
        abel
      _ = 1 := by rw [hc, hc, div_one]
  have hker : Nat.card d.ker ≤ Nat.card (mo348318_diff s).ker := by
    let j (x : d.ker) : (mo348318_diff s).ker :=
      ⟨((x : T) : C), congrArg (fun y : T => (y : C)) x.property⟩
    exact Nat.card_le_card_of_injective j (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : (mo348318_diff s).ker => (z : C)) h)))
  exact (mo348318_nilpotent_bound d 3 hd).trans (Nat.pow_le_pow_left hker 3)

private theorem mo348318_ambiguous_bound
    {E I C V : Type*} [CommGroup E] [CommGroup I] [CommGroup C] [Group V]
    (U : Subgroup V) [Finite C] [Finite U]
    (de : E →* E) (di : I →* I) (dc : C →* C)
    (a : E →* I) (c : I →* C) (n : E →* V)
    (ha : ∀ x, di (a x) = a (de x))
    (hc : ∀ x, dc (c x) = c (di x))
    (hker : a.range = c.ker) (hs : Function.Surjective c)
    (hU : ∀ t i, a t = di i → n t ∈ U)
    (h90 : ∀ x, n x = 1 → ∃ y, de y = x) :
    Nat.card dc.ker ≤ Nat.card U * Nat.card (c.comp di.ker.subtype).range := by
  classical
  let d (x : dc.ker) : I := Classical.choose (hs x)
  have hd (x : dc.ker) : c (d x) = x := Classical.choose_spec (hs x)
  have hex (x : dc.ker) : ∃ t, a t = di (d x) := by
    change di (d x) ∈ a.range
    rw [hker, MonoidHom.mem_ker, ← hc, hd]
    exact x.property
  let e (x : dc.ker) : E := Classical.choose (hex x)
  have he (x : dc.ker) : a (e x) = di (d x) := Classical.choose_spec (hex x)
  let u (x : dc.ker) : U := ⟨n (e x), hU (e x) (d x) (he x)⟩
  have hdiff (x y : dc.ker) (hxy : u x = u y) :
      (x : C) / (y : C) ∈ (c.comp di.ker.subtype).range := by
    have hn : n (e x / e y) = 1 := by
      rw [map_div]
      exact div_eq_one.mpr (congrArg Subtype.val hxy)
    obtain ⟨z, hz⟩ := h90 (e x / e y) hn
    have hz' : c (a z) = 1 := by
      change a z ∈ c.ker
      rw [← hker]
      exact ⟨z, rfl⟩
    refine ⟨⟨d x / d y / a z, ?_⟩, ?_⟩
    · change di (d x / d y / a z) = 1
      rw [map_div, map_div, ha, hz, map_div, he, he, div_self']
    · change c (d x / d y / a z) = (x : C) / (y : C)
      rw [map_div, map_div, hd, hd, hz', div_one]
  let r (x : dc.ker) : Set.range u := ⟨u x, x, rfl⟩
  let s (v : Set.range u) : dc.ker := Classical.choose v.property
  have hs' (v : Set.range u) : u (s v) = v := Classical.choose_spec v.property
  let j (x : dc.ker) : Set.range u × (c.comp di.ker.subtype).range :=
    (r x, ⟨(x : C) / (s (r x) : C), hdiff x (s (r x)) (hs' (r x)).symm⟩)
  have hj : Function.Injective j := by
    intro x y heq
    have h₁ : r x = r y := congrArg Prod.fst heq
    have h₂ : (x : C) / (s (r x) : C) = (y : C) / (s (r y) : C) :=
      congrArg (fun z : Set.range u × (c.comp di.ker.subtype).range => (z.2 : C)) heq
    rw [h₁] at h₂
    exact Subtype.ext (div_left_inj.mp h₂)
  calc
    Nat.card dc.ker ≤ Nat.card (Set.range u × (c.comp di.ker.subtype).range) :=
      Nat.card_le_card_of_injective j hj
    _ ≤ Nat.card U * Nat.card (c.comp di.ker.subtype).range := by
      rw [Nat.card_prod]
      exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

private theorem mo348318_cubic_quotient_bound
    {E I V : Type*} [CommGroup E] [CommGroup I] [CommGroup V]
    (a : E →* I) [Finite (I ⧸ a.range)] (U : Subgroup V) [Finite U]
    (sE : E →* E) (sI : I →* I) (n : E →* V)
    (ha : ∀ x, sI (a x) = a (sE x)) (h₃ : ∀ x, sI (sI (sI x)) = x)
    (hU : ∀ t i, a t = mo348318_diff sI i → n t ∈ U)
    (h90 : ∀ x, n x = 1 → ∃ y, mo348318_diff sE y = x) (B : ℕ)
    (hfixed : Nat.card ((QuotientGroup.mk' a.range).comp
      (mo348318_diff sI).ker.subtype).range ≤ B) :
    Nat.card (powMonoidHom (α := I ⧸ a.range) 3).ker ≤ (Nat.card U * B)^3 := by
  let c := QuotientGroup.mk' a.range
  have ha' : a.range ≤ a.range.comap sI := by
    rintro z ⟨x, rfl⟩
    exact ⟨sE x, (ha x).symm⟩
  let sC := QuotientGroup.map a.range a.range sI ha'
  have hc (z : I) : sC (c z) = c (sI z) := rfl
  have hs : Function.Surjective c := QuotientGroup.mk'_surjective a.range
  have hC₃ (x : I ⧸ a.range) : sC (sC (sC x)) = x := by
    obtain ⟨z, rfl⟩ := hs x
    rw [hc, hc, hc, h₃]
  have hda (x : E) : mo348318_diff sI (a x) = a (mo348318_diff sE x) := by
    change sI (a x) / a x = a (sE x / x)
    rw [map_div, ha]
  have hdc (z : I) : mo348318_diff sC (c z) = c (mo348318_diff sI z) := by
    change sC (c z) / c z = c (sI z / z)
    rw [map_div, hc]
  have hker : a.range = c.ker := (QuotientGroup.ker_mk' a.range).symm
  have hb := mo348318_ambiguous_bound U (mo348318_diff sE) (mo348318_diff sI)
    (mo348318_diff sC) a c n hda hdc hker hs hU h90
  exact (mo348318_cubic_bound sC hC₃).trans
    (Nat.pow_le_pow_left (hb.trans (Nat.mul_le_mul_left _ hfixed)) 3)

open scoped NumberField nonZeroDivisors BigOperators Pointwise

private theorem mo348318_baseCyclo (ℓ : ℕ) [NeZero (3 * ℓ)] (hℓ : ℓ ≠ 0) :
    IsCyclotomicExtension {3} ℚ (baseField 3 ℓ) := by
  let : IsCyclotomicExtension {3 * ℓ} ℚ (CyclotomicField (3 * ℓ) ℚ) :=
    CyclotomicField.isCyclotomicExtension (3 * ℓ) ℚ
  let ζ := IsCyclotomicExtension.zeta (3 * ℓ) ℚ (CyclotomicField (3 * ℓ) ℚ)
  have hz : IsPrimitiveRoot ζ (3 * ℓ) :=
    IsCyclotomicExtension.zeta_spec (3 * ℓ) ℚ (CyclotomicField (3 * ℓ) ℚ)
  have hζ : IsPrimitiveRoot (ζ ^ ℓ) 3 := by
    have hh := hz.pow_of_dvd hℓ (dvd_mul_left ℓ 3)
    rwa [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hℓ)] at hh
  have ha := hζ.adjoin_isCyclotomicExtension ℚ
  change IsCyclotomicExtension {3} ℚ (IntermediateField.adjoin ℚ {ζ ^ ℓ})
  change IsCyclotomicExtension {3} ℚ (IntermediateField.adjoin ℚ {ζ ^ ℓ}).toSubalgebra
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x _ =>
    Algebra.IsAlgebraic.isAlgebraic x)]
  exact ha

private theorem mo348318_generator {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (h : Module.finrank F L = 3) :
    ∃ σ : Gal(L/F), σ ^ 3 = 1 ∧ σ ≠ 1 ∧
      ∀ τ : Gal(L/F), τ ∈ Subgroup.zpowers σ := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc : Nat.card Gal(L/F) = 3 := (IsGalois.card_aut_eq_finrank F L).trans h
  let : IsCyclic Gal(L/F) := isCyclic_of_prime_card hc
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/F))
  refine ⟨σ, ?_, ?_, hσ⟩
  · rw [← hc]
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard σ)
  · intro heq
    have hsub : Subsingleton Gal(L/F) := ⟨fun x y => by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hσ x)
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hσ y)
      rw [heq, one_zpow] at hi hj
      exact hi.symm.trans hj⟩
    let : Unique Gal(L/F) := ⟨⟨1⟩, fun x => hsub.elim x 1⟩
    simp at hc

private theorem mo348318_hilbert90_cubic {L : Type*} [Field L]
    (σ : L ≃+* L) (hσ : ∀ a, σ (σ (σ a)) = a) (hne : σ ≠ 1)
    (x : Lˣ) (hn : (x : L) * σ (x : L) * σ (σ (x : L)) = 1) :
    ∃ y : Lˣ, Units.map (σ : L →* L) y / y = x := by
  let u : L := x
  have hu : u ≠ 0 := x.ne_zero
  have hu₁ : σ u ≠ 0 := by
    intro he
    exact hu (σ.injective (he.trans (map_zero σ).symm))
  have hu₂ : σ (σ u) ≠ 0 := by
    intro he
    exact hu₁ (σ.injective (he.trans (map_zero σ).symm))
  change u * σ u * σ (σ u) = 1 at hn
  let f (a : L) := a + u⁻¹ * σ a + (u * σ u)⁻¹ * σ (σ a)
  have he : ∃ t : L, σ t ≠ t := by
    by_contra! h
    exact hne (RingEquiv.ext h)
  obtain ⟨t, ht⟩ := he
  have ht₂ : t ≠ σ (σ t) := by
    intro he
    exact ht ((congrArg σ he).trans (hσ t))
  have hf : ∃ a : L, f a ≠ 0 := by
    by_contra! h
    have hrel :
        f (t ^ 2) - (σ t + σ (σ t)) * f t + σ t * σ (σ t) * f 1 =
          (t - σ t) * (t - σ (σ t)) := by
      simp only [f, map_pow, map_one, mul_one]
      ring
    rw [h, h, h] at hrel
    simp only [mul_zero, sub_zero, add_zero] at hrel
    exact (mul_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr ht₂)) hrel.symm
  obtain ⟨a, ha⟩ := hf
  have h₁ : (σ u * σ (σ u))⁻¹ = u := by
    field_simp
    linear_combination -hn
  have h₂ : u * (u * σ u)⁻¹ = (σ u)⁻¹ := by field_simp
  have h₃ : σ (f a) = u * f a := by
    simp only [f, map_add, map_mul, map_inv₀, hσ, h₁, mul_add, ← mul_assoc,
      mul_inv_cancel₀ hu, one_mul, h₂]
    ring
  refine ⟨Units.mk0 (f a) ha, div_eq_iff_eq_mul.mpr (Units.ext ?_)⟩
  exact h₃

private theorem mo348318_cubicGalois (ℓ : ℕ) [NeZero (3 * ℓ)]
    (K : IntermediateField (baseField 3 ℓ) (CyclotomicField (3 * ℓ) ℚ)) :
    IsGalois (baseField 3 ℓ) K := by
  let L := CyclotomicField (3 * ℓ) ℚ
  let F : Type := baseField 3 ℓ
  let : IsCyclotomicExtension {3 * ℓ} ℚ L := CyclotomicField.isCyclotomicExtension (3 * ℓ) ℚ
  let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {3 * ℓ} ℚ L
  let : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  let e := IsCyclotomicExtension.Rat.galEquivZMod (3 * ℓ) L
  let : IsMulCommutative Gal(L/F) :=
    IsMulCommutative.of_comm fun a b => by
        have h : (a.restrictScalars ℚ) * (b.restrictScalars ℚ) =
            (b.restrictScalars ℚ) * (a.restrictScalars ℚ) := by
          apply e.injective
          simp only [map_mul, mul_comm]
        ext x
        exact DFunLike.congr_fun h x
  have hf := IsGalois.fixedField_fixingSubgroup K
  rw [← hf]
  exact IsGalois.of_fixedField_normal_subgroup K.fixingSubgroup

private noncomputable def mo348318_idealRingEquiv {K : Type*} [Field K] [NumberField K] (σ : K ≃+* K) :
    FractionalIdeal (nonZeroDivisors (𝓞 K)) K ≃+*
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
  FractionalIdeal.ringEquivOfRingEquiv K K (NumberField.RingOfIntegers.mapRingEquiv σ)

private noncomputable def mo348318_idealAction {K : Type*} [Field K] [NumberField K] (σ : K ≃+* K) :
    (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ →*
      (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
  Units.map (mo348318_idealRingEquiv σ :
    FractionalIdeal (nonZeroDivisors (𝓞 K)) K →*
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K)

private theorem mo348318_idealRingEquiv_spec {K : Type*} [Field K] [NumberField K] (σ : K ≃+* K) :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K)
      (NumberField.RingOfIntegers.mapRingEquiv σ) = σ := by
  apply RingEquiv.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  change IsFractionRing.ringEquivOfRingEquiv (NumberField.RingOfIntegers.mapRingEquiv σ)
    (algebraMap (𝓞 K) K x) = σ (algebraMap (𝓞 K) K x)
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact NumberField.RingOfIntegers.mapRingEquiv_apply σ x

private theorem mo348318_mem_idealRingEquiv {K : Type*} [Field K] [NumberField K] (σ : K ≃+* K)
    (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (y : K) :
    y ∈ mo348318_idealRingEquiv σ J ↔ ∃ x ∈ J, σ x = y := by
  let e := NumberField.RingOfIntegers.mapRingEquiv σ
  let : RingHomInvPair (e : 𝓞 K →+* 𝓞 K) (e.symm : 𝓞 K →+* 𝓞 K) :=
    RingHomInvPair.of_ringEquiv e
  let : RingHomInvPair (e.symm : 𝓞 K →+* 𝓞 K) (e : 𝓞 K →+* 𝓞 K) :=
    RingHomInvPair.of_ringEquiv e.symm
  let : RingHomSurjective (e : 𝓞 K →+* 𝓞 K) := ⟨e.surjective⟩
  change y ∈ Submodule.map
    (IsFractionRing.semilinearEquivOfRingEquiv K K e).toLinearMap J.val ↔ _
  rw [Submodule.mem_map]
  change (∃ x ∈ J,
    IsFractionRing.ringEquivOfRingEquiv (NumberField.RingOfIntegers.mapRingEquiv σ) x = y)
      ↔ _
  rw [mo348318_idealRingEquiv_spec]

private theorem mo348318_idealAction_three {K : Type*} [Field K] [NumberField K]
    (σ : K ≃+* K) (hσ : ∀ x, σ (σ (σ x)) = x)
    (J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    mo348318_idealAction σ (mo348318_idealAction σ (mo348318_idealAction σ J)) = J := by
  apply Units.ext
  apply FractionalIdeal.ext
  intro y
  change y ∈ mo348318_idealRingEquiv σ (mo348318_idealRingEquiv σ
    (mo348318_idealRingEquiv σ J.val)) ↔ y ∈ J.val
  simp only [mo348318_mem_idealRingEquiv]
  constructor
  · rintro ⟨-, ⟨-, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    rwa [hσ]
  · intro hy
    exact ⟨σ (σ y), ⟨σ y, ⟨y, hy, rfl⟩, rfl⟩, hσ y⟩

private theorem mo348318_idealAction_principal {K : Type*} [Field K] [NumberField K]
    (σ : K ≃+* K) (x : Kˣ) :
    mo348318_idealAction σ (toPrincipalIdeal (𝓞 K) K x) =
      toPrincipalIdeal (𝓞 K) K (Units.map (σ : K →* K) x) := by
  apply Units.ext
  simp only [mo348318_idealAction, Units.coe_map, coe_toPrincipalIdeal]
  change mo348318_idealRingEquiv σ (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
    (x : K)) = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (σ (x : K))
  rw [mo348318_idealRingEquiv, FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,
    mo348318_idealRingEquiv_spec]

private theorem mo348318_fixed_element {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K] (σ : Gal(K/F))
    (hgen : ∀ τ : Gal(K/F), τ ∈ Subgroup.zpowers σ)
    (z : K) (hz : σ z = z) : ∃ w : F, algebraMap F K w = z := by
  let H : Subgroup Gal(K/F) :=
    { carrier := { τ | τ z = z }
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        change a (b z) = z
        rw [show b z = z from hb]
        exact ha
      inv_mem' := by
        intro a ha
        change a.symm z = z
        apply a.injective
        rw [a.apply_symm_apply]
        exact (show a z = z from ha).symm }
  have hh : Subgroup.zpowers σ ≤ H := Subgroup.zpowers_le.mpr hz
  have hz' : z ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(K/F)) :=
    (IntermediateField.mem_fixedField_iff _ _).mpr (fun τ _ => hh (hgen τ))
  rw [IsGalois.fixedField_top] at hz'
  exact IntermediateField.mem_bot.mp hz'

private def mo348318_cubic_norm {E : Type*} [CommGroup E] (s : E →* E) : E →* E where
  toFun x := x * s x * s (s x)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    ac_rfl

private def mo348318_powKerEquiv {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (n : ℕ) :
    (powMonoidHom (α := A) n).ker ≃ (powMonoidHom (α := B) n).ker where
  toFun x := ⟨e x, by
    change e (x : A) ^ n = 1
    rw [← map_pow, show (x : A) ^ n = 1 from x.property, map_one]⟩
  invFun x := ⟨e.symm x, by
    change e.symm (x : B) ^ n = 1
    rw [← map_pow, show (x : B) ^ n = 1 from x.property, map_one]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)

private theorem mo348318_principal_one_unit {F K : Type*} [Field F] [Field K]
    [Algebra F K] [NumberField F] [NumberField K] (w : Fˣ)
    (h : toPrincipalIdeal (𝓞 K) K (Units.map (algebraMap F K : F →* K) w) = 1) :
    Units.map (algebraMap F K : F →* K) w ∈
      (Units.map ((algebraMap F K : F →* K).comp (algebraMap (𝓞 F) F).toMonoidHom)).range := by
  let a := toPrincipalIdeal (𝓞 K) K
  let v := Units.map (algebraMap F K : F →* K)
  have hint (t : Fˣ) (ht : a (v t) = 1) : IsIntegral ℤ (t : F) := by
    apply (isIntegral_algebraMap_iff (algebraMap F K).injective).mp
    have hspan' : (toPrincipalIdeal (𝓞 K) K (v t)).val =
        (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      congrArg (fun q : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ => q.val) ht
    rw [coe_toPrincipalIdeal] at hspan'
    have hspan : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
        (algebraMap F K (t : F)) = 1 := hspan'
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).mp
      (hspan ▸ FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors (𝓞 K))
        (algebraMap F K (t : F)))
    rw [← hz]
    exact z.property
  have hw : IsIntegral ℤ (w : F) := hint w h
  have hwi : IsIntegral ℤ ((w⁻¹ : Fˣ) : F) := by
    apply hint
    rw [map_inv, map_inv, h, inv_one]
  let u : (𝓞 F)ˣ :=
    { val := ⟨w, hw⟩
      inv := ⟨↑(w⁻¹ : Fˣ), hwi⟩
      val_inv := NumberField.RingOfIntegers.ext w.val_inv
      inv_val := NumberField.RingOfIntegers.ext w.inv_val }
  exact ⟨u, Units.ext rfl⟩

set_option maxHeartbeats 400000 in
private theorem mo348318_cubic_field_bound {F K : Type*} [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    [Finite (𝓞 F)ˣ] (σ : Gal(K/F)) (hσ : σ ^ 3 = 1) (hσne : σ ≠ 1)
    (hgen : ∀ τ : Gal(K/F), τ ∈ Subgroup.zpowers σ) (B : ℕ)
    (hfixed : Nat.card ((QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range).comp
      (mo348318_diff (mo348318_idealAction σ.toRingEquiv)).ker.subtype).range ≤ B) :
    torsionCard 3 K ≤ (Nat.card (𝓞 F)ˣ * B) ^ 3 := by
  let a := toPrincipalIdeal (𝓞 K) K
  let r := σ.toRingEquiv
  let sE := Units.map (r : K →* K)
  let sI := mo348318_idealAction r
  let n := mo348318_cubic_norm sE
  let v := Units.map ((algebraMap F K : F →* K).comp (algebraMap (𝓞 F) F).toMonoidHom)
  let U := v.range
  have ha (x : Kˣ) : sI (a x) = a (sE x) := mo348318_idealAction_principal r x
  have h₃ (x : K) : r (r (r x)) = x := by
    change (σ * σ * σ) x = x
    rw [show σ * σ * σ = σ ^ 3 by simp only [pow_succ, pow_zero, one_mul], hσ, AlgEquiv.one_apply]
  have hsI (J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
      sI (sI (sI J)) = J := mo348318_idealAction_three r h₃ J
  have hU (t : Kˣ) (J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
      (h : a t = mo348318_diff sI J) : n t ∈ U := by
    have han : a (n t) = 1 := by
      change a (t * sE t * sE (sE t)) = 1
      simp only [map_mul, ← ha, h]
      change (sI J / J) * sI (sI J / J) * sI (sI (sI J / J)) = 1
      simp only [map_div, hsI]
      let p := Additive.ofMul J
      let q := Additive.ofMul (sI J)
      let r := Additive.ofMul (sI (sI J))
      change (q - p) + (r - q) + (p - r) = (0 : Additive _)
      abel
    have hnt : σ ((n t : Kˣ) : K) = (n t : Kˣ) := by
      change r ((t : K) * r t * r (r t)) = (t : K) * r t * r (r t)
      simp only [map_mul, h₃]
      ac_rfl
    obtain ⟨w, hw⟩ := mo348318_fixed_element σ hgen (n t) hnt
    have hwne : w ≠ 0 := by
      intro he
      simp only [he, map_zero] at hw
      exact (n t).ne_zero hw.symm
    let u : Fˣ := Units.mk0 w hwne
    have hu : Units.map (algebraMap F K : F →* K) u = n t := Units.ext hw
    rw [← hu] at han ⊢
    exact mo348318_principal_one_unit u han
  have h90 (x : Kˣ) (hx : n x = 1) : ∃ y, mo348318_diff sE y = x := by
    have hn : (x : K) * r x * r (r x) = 1 :=
      congrArg (fun w : Kˣ => (w : K)) hx
    apply mo348318_hilbert90_cubic r h₃ _ x hn
    intro he
    apply hσne
    ext z
    exact DFunLike.congr_fun he z
  let e := ClassGroup.equiv (R := 𝓞 K) K
  let : Finite ((FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ ⧸ a.range) :=
    Finite.of_equiv _ e.toEquiv
  let : Finite U := Finite.of_surjective
    (fun x : (𝓞 F)ˣ => (⟨v x, x, rfl⟩ : U)) (fun y => by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩)
  have hc : Nat.card U ≤ Nat.card (𝓞 F)ˣ :=
    Nat.card_le_card_of_surjective (fun x : (𝓞 F)ˣ => (⟨v x, x, rfl⟩ : U)) (fun y => by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩)
  unfold torsionCard
  rw [Nat.card_congr (mo348318_powKerEquiv (A := ClassGroup (𝓞 K))
    (B := (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ ⧸ a.range) e 3)]
  exact (mo348318_cubic_quotient_bound a U sE sI n ha hsI hU h90 B hfixed).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc) 3)

private theorem mo348318_subsingleton_of_empty_basis {ι M : Type*} [IsEmpty ι]
    [AddCommMonoid M] [Module ℤ M] (b : Module.Basis ι ℤ M) : Subsingleton M :=
  ⟨fun _ _ => b.repr.injective (Subsingleton.elim _ _)⟩

private theorem mo348318_base_units_finite (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {3} ℚ F] : Finite (𝓞 F)ˣ := by
  classical
  have hr : NumberField.Units.rank F = 0 := by
    unfold NumberField.Units.rank
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero F (n := 3) (by decide),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 3 F]
    decide
  let : IsEmpty (Fin (NumberField.Units.rank F)) := by
    rw [hr]
    infer_instance
  have hs : Subsingleton (Additive ((𝓞 F)ˣ ⧸ NumberField.Units.torsion F)) := by
    first
    | exact @mo348318_subsingleton_of_empty_basis (Fin (NumberField.Units.rank F)) _
        inferInstance _ _ (NumberField.Units.basisModTorsion F)
    | letI := @AddCommGroup.toIntModule
        (Additive ((𝓞 F)ˣ ⧸ NumberField.Units.torsion F)) inferInstance
      exact mo348318_subsingleton_of_empty_basis (NumberField.Units.basisModTorsion F)
  have hmem (u : (𝓞 F)ˣ) : u ∈ NumberField.Units.torsion F :=
    (QuotientGroup.eq_one_iff u).mp
      (hs.elim (Additive.ofMul (QuotientGroup.mk u)) 0)
  exact Finite.of_injective (fun u => (⟨u, hmem u⟩ : NumberField.Units.torsion F))
    (fun _ _ h => congrArg Subtype.val h)

private theorem mo348318_card_cover {F C : Type*} [CommGroup C] [Finite F] [Finite C]
    {H : Subgroup C} {P : Type*} [Fintype P]
    (e : F → C) (classes : P → C)
    (h : ∀ c ∈ H, ∃ d : F, ∃ k : P → Fin 3,
      c = e d * ∏ q, classes q ^ (k q).val) :
    Nat.card H ≤ Nat.card F * 3 ^ Fintype.card P := by
  classical
  let f (z : F × (P → Fin 3)) := e z.1 * ∏ q, classes q ^ (z.2 q).val
  have hle : Nat.card H ≤ Nat.card (Set.range f) :=
    Nat.card_le_card_of_injective (fun z : H => (⟨z.val, by
      obtain ⟨d, k, hk⟩ := h z z.property
      exact ⟨(d, k), hk.symm⟩⟩ : Set.range f))
      fun _ _ he => Subtype.ext (congrArg (fun z : Set.range f => z.val) he)
  refine hle.trans ?_
  have hbound : Nat.card (Set.range f) ≤ Nat.card (F × (P → Fin 3)) :=
    Nat.card_le_card_of_surjective (fun z => (⟨f z, z, rfl⟩ : Set.range f))
      fun z => by
        obtain ⟨x, hx⟩ := z.property
        exact ⟨x, Subtype.ext hx⟩
  simpa [Nat.card_prod, Nat.card_eq_fintype_card] using hbound

private noncomputable def mo348318_mapIdeal {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (f : R →+* S) (hf : Function.Injective f)
    (J : (Ideal R)⁰) : (Ideal S)⁰ := by
  refine ⟨(J : Ideal R).map f, mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩
  intro h
  apply (mem_nonZeroDivisors_iff_ne_zero.mp J.property)
  apply le_antisymm ?_ bot_le
  intro x hx
  have hx' : f x ∈ (J : Ideal R).map f := Ideal.mem_map_of_mem f hx
  rw [h] at hx'
  change f x ∈ (⊥ : Ideal S) at hx'
  simpa only [Ideal.mem_bot, map_eq_zero_iff f hf] using hx'

private theorem mo348318_classMap_wellDefined {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    (f : R →+* S) (hf : Function.Injective f) {I J : (Ideal R)⁰}
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (mo348318_mapIdeal f hf I) = ClassGroup.mk0 (mo348318_mapIdeal f hf J) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨f x, f y, (map_ne_zero_iff f hf).mpr hx, (map_ne_zero_iff f hf).mpr hy, ?_⟩
  change Ideal.span {f x} * ((I : Ideal R).map f) =
    Ideal.span {f y} * ((J : Ideal R).map f)
  simpa only [Ideal.map_mul, Ideal.map_span, Set.image_singleton] using
    congrArg (Ideal.map f) hxy

private noncomputable def mo348318_classMap {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    (f : R →+* S) (hf : Function.Injective f) (c : ClassGroup R) : ClassGroup S :=
  ClassGroup.mk0 (mo348318_mapIdeal f hf (Classical.choose (ClassGroup.mk0_surjective c)))

private theorem mo348318_classMap_apply {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    (f : R →+* S) (hf : Function.Injective f) (I : (Ideal R)⁰) :
    mo348318_classMap f hf (ClassGroup.mk0 I) = ClassGroup.mk0 (mo348318_mapIdeal f hf I) :=
  mo348318_classMap_wellDefined f hf (Classical.choose_spec (ClassGroup.mk0_surjective _))

private theorem mo348318_equiv_mk {K : Type*} [Field K] [NumberField K]
    (J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ClassGroup.equiv (R := 𝓞 K) K (ClassGroup.mk K J) =
      (QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range) J := by
  rw [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self]
  rfl

private theorem mo348318_fixedIntegral {K : Type*} [Field K] [NumberField K]
    (σ : K ≃+* K) (hσ : ∀ a, σ (σ (σ a)) = a)
    (J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (hJ : mo348318_idealAction σ J = J) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk K J = ClassGroup.mk0 I ∧
      (I : Ideal (𝓞 K)).map (NumberField.RingOfIntegers.mapRingEquiv σ) = I := by
  let R := 𝓞 K
  let e := NumberField.RingOfIntegers.mapRingEquiv σ
  let s := Units.map (σ : K →* K)
  let a := toPrincipalIdeal R K
  obtain ⟨d, I₀, hd, hI₀⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J.val
  let f := algebraMap R K
  have hd' : f d ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective R K)).mpr hd
  let x := Units.mk0 (f d) hd'
  let u := s x * s (s x) * x
  have hu : s u = u := by
    apply Units.ext
    change σ (σ (f d) * σ (σ (f d)) * f d) = σ (f d) * σ (σ (f d)) * f d
    simp only [map_mul, hσ]
    ac_rfl
  let I₁ : Ideal R := Ideal.span {e d * e (e d)} * I₀
  let J₁ := a u * J
  have hc (z : R) : f (e z) = σ (f z) :=
    NumberField.RingOfIntegers.mapRingEquiv_apply σ z
  have hv : J₁.val = (I₁ : FractionalIdeal (nonZeroDivisors R) K) := by
    change (a u).val * J.val =
      ((Ideal.span {e d * e (e d)} * I₀ : Ideal R) : FractionalIdeal (nonZeroDivisors R) K)
    rw [coe_toPrincipalIdeal, hI₀, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      map_mul, hc (e d), hc d]
    change FractionalIdeal.spanSingleton (nonZeroDivisors R)
      ((σ (f d) * σ (σ (f d)) * f d) * (f d)⁻¹) *
        (I₀ : FractionalIdeal (nonZeroDivisors R) K) = _
    rw [mul_assoc, mul_inv_cancel₀ hd', mul_one]
  let I : (Ideal R)⁰ := ⟨I₁, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => by
    apply J₁.ne_zero
    exact hv.trans (FractionalIdeal.coeIdeal_eq_zero.mpr h))⟩
  have hunit : FractionalIdeal.mk0 K I = J₁ := Units.ext hv.symm
  have hfix : mo348318_idealAction σ J₁ = J₁ := by
    rw [show J₁ = a u * J from rfl, map_mul, hJ, mo348318_idealAction_principal, hu]
  refine ⟨I, ?_, ?_⟩
  · rw [← ClassGroup.mk_mk0 K, hunit]
    change ClassGroup.mk K J = ClassGroup.mk K (a u * J)
    have hprincipal : ClassGroup.mk K (a u) = 1 := by
      apply (ClassGroup.equiv (R := R) K).injective
      rw [map_one, mo348318_equiv_mk]
      exact (QuotientGroup.eq_one_iff (a u)).mpr ⟨u, rfl⟩
    rw [map_mul, hprincipal, one_mul]
  · have hs : mo348318_idealRingEquiv σ (I₁ : FractionalIdeal (nonZeroDivisors R) K) = ↑I₁ :=
      hv ▸ congrArg Units.val hfix
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hzw⟩ := (Ideal.mem_map_iff_of_surjective (e : R →+* R) e.surjective).mp hz
      have hm : f z ∈ mo348318_idealRingEquiv σ (I₁ : FractionalIdeal (nonZeroDivisors R) K) :=
        (mo348318_mem_idealRingEquiv σ _ _).mpr ⟨f w,
          (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).mpr ⟨w, hw, rfl⟩, (hc w).symm.trans (congrArg f hzw)⟩
      rw [hs] at hm
      obtain ⟨r, hr, he⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).mp hm
      exact (IsFractionRing.injective R K he) ▸ hr
    · intro hz
      have hm : f z ∈ mo348318_idealRingEquiv σ (I₁ : FractionalIdeal (nonZeroDivisors R) K) := by
        rw [hs]
        exact (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).mpr ⟨z, hz, rfl⟩
      obtain ⟨w, hw, he⟩ := (mo348318_mem_idealRingEquiv σ _ _).mp hm
      obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).mp hw
      apply (Ideal.mem_map_iff_of_surjective (e : R →+* R) e.surjective).mpr
      exact ⟨r, hr, (IsFractionRing.injective R K) ((hc r).trans he)⟩

open UniqueFactorizationMonoid

private theorem mo348318_associated_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (h : Associated I J) : I = J :=
  le_antisymm (Ideal.dvd_iff_le.mp h.dvd') (Ideal.dvd_iff_le.mp h.dvd)

private noncomputable def mo348318_exp {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P I : Ideal R) : ℕ := by
  classical
  exact (normalizedFactors I).count P

private theorem mo348318_exp_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) {I J : Ideal R} (hI : I ≠ 0) (hJ : J ≠ 0) :
    mo348318_exp P (I * J) = mo348318_exp P I + mo348318_exp P J := by
  classical
  simp only [mo348318_exp, normalizedFactors_mul hI hJ, Multiset.count_add]

private theorem mo348318_exp_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) {I : Ideal R} (hI : I ≠ 0) (n : ℕ) :
    mo348318_exp P (I ^ n) = mo348318_exp P I * n := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.mul_zero]
    change (normalizedFactors (1 : Ideal R)).count P = 0
    rw [normalizedFactors_one, Multiset.count_zero]
  | succ n ih =>
    rw [pow_succ, mo348318_exp_mul P (pow_ne_zero _ hI) hI, ih, Nat.mul_succ]

private theorem mo348318_exp_prod {R X : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) (s : Finset X) (I : X → Ideal R) (hI : ∀ x ∈ s, I x ≠ 0) :
    mo348318_exp P (∏ x ∈ s, I x) = ∑ x ∈ s, mo348318_exp P (I x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    change (normalizedFactors (1 : Ideal R)).count P = 0
    rw [normalizedFactors_one, Multiset.count_zero]
  | @insert x s hx ih =>
    have h₁ := hI x (Finset.mem_insert_self x s)
    have h₂ : ∀ y ∈ s, I y ≠ 0 := fun y hy => hI y (Finset.mem_insert_of_mem hy)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      mo348318_exp_mul P h₁ (Finset.prod_ne_zero_iff.mpr h₂), ih h₂]

private theorem mo348318_exp_prime {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P Q : Ideal R) (hQ : Prime Q) :
    mo348318_exp P Q = if P = Q then 1 else 0 := by
  classical
  have hn : normalize Q = Q := mo348318_associated_eq (associated_normalize Q).symm
  change (normalizedFactors Q).count P = _
  rw [normalizedFactors_irreducible hQ.irreducible, hn]
  by_cases h : P = Q <;> simp [h]

private theorem mo348318_exp_ext {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ P : Ideal R, Prime P → mo348318_exp P I = mo348318_exp P J) : I = J := by
  classical
  have he : normalizedFactors I = normalizedFactors J := by
    apply Multiset.ext.mpr
    intro P
    by_cases hp : Prime P
    · exact h P hp
    · have hnot (A : Ideal R) : P ∉ normalizedFactors A :=
        fun hm => hp (prime_of_normalized_factor P hm)
      rw [Multiset.count_eq_zero.mpr (hnot I), Multiset.count_eq_zero.mpr (hnot J)]
  exact (mo348318_associated_eq (prod_normalizedFactors hI)).symm.trans
    ((congrArg Multiset.prod he).trans (mo348318_associated_eq (prod_normalizedFactors hJ)))

private theorem mo348318_exp_pow_dvd {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P I : Ideal R) (hI : I ≠ 0) : P ^ mo348318_exp P I ∣ I := by
  classical
  have hm : Multiset.replicate (mo348318_exp P I) P ≤ normalizedFactors I := by
    apply Multiset.le_iff_count.mpr
    intro Q
    by_cases h : Q = P
    · subst Q
      simp [mo348318_exp]
    · simp [Multiset.count_replicate, Ne.symm h]
  have hd := Multiset.prod_dvd_prod_of_le hm
  rw [Multiset.prod_replicate] at hd
  exact hd.trans (dvd_of_eq (mo348318_associated_eq (prod_normalizedFactors hI)))

private theorem mo348318_le_exp_of_dvd {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P I : Ideal R) (hp : Prime P) (hI : I ≠ 0) {n : ℕ} (h : P ^ n ∣ I) :
    n ≤ mo348318_exp P I := by
  classical
  obtain ⟨A, rfl⟩ := h
  have ha : A ≠ 0 := right_ne_zero_of_mul hI
  rw [mo348318_exp_mul P (pow_ne_zero _ hp.ne_zero) ha, mo348318_exp_pow P hp.ne_zero,
    mo348318_exp_prime P P hp, if_pos rfl, one_mul]
  exact Nat.le_add_right _ _

private theorem mo348318_exp_map {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Module.IsTorsionFree R S]
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ 0) (P : Ideal S) [P.IsPrime] :
    mo348318_exp P (p.map (algebraMap R S)) =
      if P.under R = p then P.ramificationIdx R else 0 := by
  classical
  let s := (p.primesOver S).toFinset
  have hns {Q : Ideal S} (hq : Q ∈ s) : Q ≠ 0 :=
    Ideal.ne_bot_of_mem_primesOver (show p ≠ ⊥ from hp) (Set.mem_toFinset.mp hq)
  rw [Ideal.map_algebraMap_eq_finsetProd_pow hp]
  change mo348318_exp P (∏ Q ∈ s, Q ^ Q.ramificationIdx R) = _
  rw [mo348318_exp_prod P _ _ (fun Q hQ => pow_ne_zero _ (hns hQ))]
  have hf {Q : Ideal S} (hq : Q ∈ s) :
      mo348318_exp P (Q ^ Q.ramificationIdx R) =
        if P = Q then P.ramificationIdx R else 0 := by
    have hprime : Q.IsPrime := (Set.mem_toFinset.mp hq).1
    have hp' : Prime Q := (Ideal.prime_iff_isPrime (hns hq)).mpr hprime
    rw [mo348318_exp_pow P (hns hq), mo348318_exp_prime P Q hp']
    split <;> simp_all
  have hs : P ∈ s ↔ P.under R = p := by
    change P ∈ (p.primesOver S).toFinset ↔ _
    rw [Set.mem_toFinset]
    change P.IsPrime ∧ P.LiesOver p ↔ _
    rw [and_iff_right (inferInstance : P.IsPrime), Ideal.liesOver_iff, eq_comm]
  by_cases h : P.under R = p
  · rw [if_pos h, Finset.sum_eq_single P]
    · simp [hf (hs.mpr h)]
    · intro Q hQ hne
      rw [hf hQ, if_neg (Ne.symm hne)]
    · exact fun hn => (hn (hs.mpr h)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro Q hQ
    have hne : P ≠ Q := fun he => h (hs.mp (he ▸ hQ))
    rw [hf hQ, if_neg hne]

private theorem mo348318_decompose {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Module.IsTorsionFree R S]
    (J : Ideal S) (hJ : J ≠ 0) (bad : Finset (Ideal S))
    (hbad : ∀ P ∈ bad, Prime P)
    (hsame : ∀ P Q : Ideal S, Prime P → Prime Q → P.under R = Q.under R →
      mo348318_exp P J = mo348318_exp Q J)
    (hesame : ∀ P Q : Ideal S, Prime P → Prime Q → P.under R = Q.under R →
      P.ramificationIdx R = Q.ramificationIdx R)
    (he : ∀ P : Ideal S, Prime P → 0 < P.ramificationIdx R ∧ P.ramificationIdx R ≤ 3)
    (hegood : ∀ P : Ideal S, Prime P → P ∉ bad → P.ramificationIdx R = 1) :
    ∃ (I : Ideal R) (_ : I ≠ 0) (k : bad → Fin 3),
      J = I.map (algebraMap R S) * ∏ q : bad, q.val ^ (k q).val := by
  classical
  let ps := (normalizedFactors J).toFinset.image (Ideal.under R)
  have hex (p : ps) := Finset.mem_image.mp p.property
  let rep (p : ps) := Classical.choose (hex p)
  have hrep (p : ps) : Prime (rep p) ∧ (rep p).under R = p.val := by
    obtain ⟨hm, he⟩ := Classical.choose_spec (hex p)
    exact ⟨prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hm), he⟩
  have hp0 (p : ps) : p.val ≠ 0 := by
    rw [← (hrep p).2]
    exact Ideal.under_ne_bot R (hrep p).1.ne_zero
  have hpmax (p : ps) : p.val.IsMaximal := by
    rw [← (hrep p).2]
    have hr : (rep p).IsPrime := (Ideal.prime_iff_isPrime (hrep p).1.ne_zero).mp (hrep p).1
    exact (hr.comap (algebraMap R S)).isMaximal (Ideal.under_ne_bot R (hrep p).1.ne_zero)
  let m (p : ps) := mo348318_exp (rep p) J / (rep p).ramificationIdx R
  let k : bad → Fin 3 := fun q =>
    ⟨mo348318_exp q.val J % q.val.ramificationIdx R,
      (Nat.mod_lt _ (he _ (hbad _ q.property)).1).trans_le (he _ (hbad _ q.property)).2⟩
  let I := ∏ p : ps, p.val ^ m p
  let T := ∏ q : bad, q.val ^ (k q).val
  have hI : I ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (hp0 p))
  have hT : T ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun q _ => pow_ne_zero _ (hbad _ q.property).ne_zero)
  let f := algebraMap R S
  have hf : Function.Injective f := FaithfulSMul.algebraMap_injective R S
  have hm0 (A : Ideal R) (hA : A ≠ 0) : A.map f ≠ 0 :=
    (mem_nonZeroDivisors_iff_ne_zero.mp
      (mo348318_mapIdeal f hf ⟨A, mem_nonZeroDivisors_iff_ne_zero.mpr hA⟩).property)
  refine ⟨I, hI, k, mo348318_exp_ext hJ (mul_ne_zero (hm0 _ hI) hT) ?_⟩
  intro P hP
  let : P.IsPrime := (Ideal.prime_iff_isPrime hP.ne_zero).mp hP
  let am : Ideal R →* Ideal S := {
    toFun := Ideal.map f
    map_one' := by
      simpa only [Ideal.one_eq_top] using Ideal.map_top f
    map_mul' := Ideal.map_mul f }
  have hmap : I.map f = ∏ p : ps, p.val.map f ^ m p := by
    change am (∏ p : ps, p.val ^ m p) = _
    rw [map_prod]
    simp only [map_pow]
    rfl
  have hv (p : ps) :
      mo348318_exp P (p.val.map f ^ m p) =
        if P.under R = p.val then P.ramificationIdx R * m p else 0 := by
    let : p.val.IsMaximal := hpmax p
    rw [mo348318_exp_pow P (hm0 _ (hp0 p)) _,
      mo348318_exp_map p.val (hp0 p) P]
    split <;> simp_all
  have hs₁ :
      mo348318_exp P (I.map f) = ∑ p : ps,
        if P.under R = p.val then P.ramificationIdx R * m p else 0 := by
    rw [hmap, mo348318_exp_prod P _ _ (fun p _ => pow_ne_zero _ (hm0 _ (hp0 p)))]
    exact Finset.sum_congr rfl fun p _ => hv p
  have hs₂ :
      mo348318_exp P T = if h : P ∈ bad then (k ⟨P, h⟩).val else 0 := by
    rw [mo348318_exp_prod P _ _ (fun q _ => pow_ne_zero _ (hbad _ q.property).ne_zero)]
    have hv (q : bad) : mo348318_exp P (q.val ^ (k q).val) =
        if P = q.val then (k q).val else 0 := by
      rw [mo348318_exp_pow P (hbad _ q.property).ne_zero,
        mo348318_exp_prime P q.val (hbad _ q.property)]
      split <;> simp_all
    by_cases h : P ∈ bad
    · rw [dif_pos h, Finset.sum_eq_single (⟨P, h⟩ : bad)]
      · exact (hv ⟨P, h⟩).trans (if_pos rfl)
      · intro q _ hq
        rw [hv, if_neg (fun eq => hq (Subtype.ext eq.symm))]
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro q _
      have hn : P ≠ q.val := fun eq => h (eq.symm ▸ q.property)
      rw [hv, if_neg hn]
  rw [mo348318_exp_mul P (hm0 _ hI) hT, hs₁, hs₂]
  by_cases hp : P.under R ∈ ps
  · let p : ps := ⟨P.under R, hp⟩
    rw [Finset.sum_eq_single p]
    · have hEq : P.under R = p.val := rfl
      rw [if_pos hEq]
      have hpr : P.under R = (rep p).under R := hEq.trans (hrep p).2.symm
      have hvEq := hsame P (rep p) hP (hrep p).1 hpr
      have heram := hesame (rep p) P (hrep p).1 hP hpr.symm
      have hm : m p = mo348318_exp P J / P.ramificationIdx R := by
        dsimp only [m]
        rw [← hvEq, heram]
      rw [hm]
      by_cases hg : P ∈ bad
      · rw [dif_pos hg]
        exact (Nat.div_add_mod _ _).symm
      · rw [dif_neg hg, hegood P hP hg]
        simp
    · intro q _ hq
      rw [if_neg (fun h => hq (Subtype.ext h.symm))]
    · simp
  · have hv0 : mo348318_exp P J = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hm
      exact hp (Finset.mem_image.mpr ⟨P, Multiset.mem_toFinset.mpr hm, rfl⟩)
    have hsum : (∑ p : ps, if P.under R = p.val then P.ramificationIdx R * m p else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      have hn : P.under R ≠ p.val := fun eq => hp (eq.symm ▸ p.property)
      rw [if_neg hn]
    rw [hv0, hsum, zero_add]
    split
    · change 0 = mo348318_exp P J % P.ramificationIdx R
      simp only [hv0, Nat.zero_mod]
    · rfl

private theorem mo348318_conductor_discr (ℓ : ℕ) [NeZero (3 * ℓ)]
    (hℓ : ℓ.Prime) (hne : ℓ ≠ 3) :
    NumberField.discr (CyclotomicField (3 * ℓ) ℚ) ∣
      ((3 * ℓ : ℕ) : ℤ) ^ (3 * ℓ).totient := by
  let L := CyclotomicField (3 * ℓ) ℚ
  let : IsCyclotomicExtension {3 * ℓ} ℚ L := CyclotomicField.isCyclotomicExtension (3 * ℓ) ℚ
  let t := (3 * ℓ).totient
  let d := ∏ p ∈ (3 * ℓ).primeFactors, p ^ (t / (p - 1))
  have h3 : Nat.Prime 3 := by decide
  have hd : d ∣ (3 * ℓ)^t := by
    have hs : (3 * ℓ).primeFactors = {3, ℓ} := by
      rw [Nat.primeFactors_mul h3.ne_zero hℓ.ne_zero, h3.primeFactors, hℓ.primeFactors]
      ext x
      simp
    dsimp only [d]
    rw [hs, Finset.prod_insert (by simpa using Ne.symm hne), Finset.prod_singleton, mul_pow]
    exact mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.div_le_self _ _))
      (Nat.pow_dvd_pow _ (Nat.div_le_self _ _))
  have hd' : (d : ℤ) ∣ ((3 * ℓ : ℕ) : ℤ)^t := by exact_mod_cast hd
  refine ⟨(-1 : ℤ) ^ (t / 2) * d, ?_⟩
  change _ = NumberField.discr L * _
  rw [IsCyclotomicExtension.Rat.discr (3 * ℓ) L]
  change ((3 * ℓ : ℕ) : ℤ)^t =
    ((-1 : ℤ) ^ (t / 2) * (((3 * ℓ : ℕ) : ℤ)^t / d)) * ((-1 : ℤ) ^ (t / 2) * d)
  rw [mul_mul_mul_comm, ← mul_pow, show (-1 : ℤ) * -1 = 1 by decide, one_pow, one_mul, Int.ediv_mul_cancel hd']

private theorem mo348318_ratGalois (ℓ : ℕ) [NeZero (3 * ℓ)]
    (K : IntermediateField (baseField 3 ℓ) (CyclotomicField (3 * ℓ) ℚ)) :
    IsGalois ℚ K := by
  let L := CyclotomicField (3 * ℓ) ℚ
  let : IsCyclotomicExtension {3 * ℓ} ℚ L := CyclotomicField.isCyclotomicExtension (3 * ℓ) ℚ
  let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {3 * ℓ} ℚ L
  let e := IsCyclotomicExtension.Rat.galEquivZMod (3 * ℓ) L
  let : IsMulCommutative Gal(L/ℚ) := IsMulCommutative.of_comm fun a b => by
    apply e.injective
    simp only [map_mul, mul_comm]
  change IsGalois ℚ (K.restrictScalars ℚ)
  rw [← IsGalois.fixedField_fixingSubgroup (K.restrictScalars ℚ)]
  exact IsGalois.of_fixedField_normal_subgroup (K.restrictScalars ℚ).fixingSubgroup

private theorem mo348318_bad_ideals {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hdim : Module.finrank ℚ K = 6) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hd : NumberField.discr K ∣ ((3 * ℓ : ℕ) : ℤ) ^ (3 * ℓ).totient) :
    ∃ bad : Finset (Ideal (𝓞 K)), bad.card ≤ 12 ∧ (∀ P ∈ bad, Prime P) ∧
      ∀ P : Ideal (𝓞 K), Prime P → P ∉ bad → P.ramificationIdx ℤ = 1 := by
  classical
  let S := 𝓞 K
  let G := Gal(K/ℚ)
  let p₃ : Ideal ℤ := Ideal.span {3}
  let pℓ : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  have h₃ : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hℓ' : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ)
  have hp₃ : p₃ ≠ ⊥ := fun h => h₃.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  have hpℓ : pℓ ≠ ⊥ := fun h => hℓ'.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  let : p₃.IsPrime := (Ideal.span_singleton_prime h₃.ne_zero).mpr h₃
  let : pℓ.IsPrime := (Ideal.span_singleton_prime hℓ'.ne_zero).mpr hℓ'
  let : p₃.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp₃
  let : pℓ.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hpℓ
  let bad₃ := IsDedekindDomain.primesOverFinset p₃ S
  let badℓ := IsDedekindDomain.primesOverFinset pℓ S
  have hcnt (p : Ideal ℤ) [p.IsPrime] [p.IsMaximal] (hp : p ≠ ⊥) :
      (IsDedekindDomain.primesOverFinset p S).card ≤ 6 := by
    have hG : Nat.card G = 6 := (IsGalois.card_aut_eq_finrank ℚ K).trans hdim
    have hh := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G
    rw [hG, ← IsDedekindDomain.coe_primesOverFinset hp S, Set.ncard_coe_finset] at hh
    exact Nat.le_of_dvd (by decide : 0 < 6) ⟨_, hh.symm⟩
  refine ⟨bad₃ ∪ badℓ, (Finset.card_union_le _ _).trans (Nat.add_le_add (hcnt p₃ hp₃)
    (hcnt pℓ hpℓ)), ?_, ?_⟩
  · intro P hP
    have hy (p : Ideal ℤ) [p.IsMaximal] (hp : p ≠ ⊥)
        (h : P ∈ IsDedekindDomain.primesOverFinset p S) : Prime P := by
      have hh := (IsDedekindDomain.mem_primesOverFinset_iff hp S).mp h
      exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_mem_primesOver hp hh)).mpr hh.1
    exact (Finset.mem_union.mp hP).elim (hy p₃ hp₃) (hy pℓ hpℓ)
  · intro P hP hbad
    let : P.IsPrime := (Ideal.prime_iff_isPrime hP.ne_zero).mp hP
    let p := P.under ℤ
    have hp : p ≠ ⊥ := Ideal.under_ne_bot ℤ hP.ne_zero
    let : p.IsPrime := (show P.IsPrime from inferInstance).comap (algebraMap ℤ S)
    let z := Submodule.IsPrincipal.generator p
    have hz : Ideal.span {z} = p := Ideal.span_singleton_generator p
    have hzn : z ≠ 0 := fun h => hp (hz ▸ Ideal.span_singleton_eq_bot.mpr h)
    have hzp : Prime z := (Ideal.span_singleton_prime hzn).mp (hz.symm ▸ (inferInstance : p.IsPrime))
    have hndvd : ¬ z ∣ NumberField.discr K := by
      intro hdiv
      have hmul := hzp.dvd_of_dvd_pow (hdiv.trans hd)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hmul
      have hb₁ (p₁ : Ideal ℤ) [p₁.IsMaximal] (hp₁ : p₁ ≠ ⊥)
          (hle : p₁ ≤ p) : P ∈ IsDedekindDomain.primesOverFinset p₁ S := by
        have hpp : p₁ = p := (inferInstance : p₁.IsMaximal).eq_of_le
          (show p.IsPrime from inferInstance).ne_top hle
        exact (IsDedekindDomain.mem_primesOverFinset_iff hp₁ S).mpr
          ⟨inferInstance, (Ideal.liesOver_iff P p₁).mpr hpp⟩
      rcases hzp.dvd_mul.mp hmul with h | h
      · exact hbad (Finset.mem_union_left _ (hb₁ p₃ hp₃
          ((Ideal.span_singleton_le_iff_mem p).mpr (hz ▸ Ideal.mem_span_singleton.mpr h))))
      · exact hbad (Finset.mem_union_right _ (hb₁ pℓ hpℓ
          ((Ideal.span_singleton_le_iff_mem p).mpr (hz ▸ Ideal.mem_span_singleton.mpr h))))
    exact ((NumberField.not_dvd_discr_iff_isUnramifiedIn K S hzp).mp hndvd).ramificationIdx_eq_one
      ((Ideal.liesOver_iff P _).mpr hz)

private theorem mo348318_relative {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (hdim : Module.finrank F K = 3) (σ : Gal(K/F))
    (hgen : ∀ τ : Gal(K/F), τ ∈ Subgroup.zpowers σ)
    (J : Ideal (𝓞 K)) (hJ : J ≠ 0)
    (hfix : J.map (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv) = J)
    (bad : Finset (Ideal (𝓞 K))) (hbad : ∀ P ∈ bad, Prime P)
    (hgood : ∀ P : Ideal (𝓞 K), Prime P → P ∉ bad → P.ramificationIdx ℤ = 1) :
    ∃ (I : Ideal (𝓞 F)) (_ : I ≠ 0) (k : bad → Fin 3),
      J = I.map (algebraMap (𝓞 F) (𝓞 K)) * ∏ q : bad, q.val ^ (k q).val := by
  let R := 𝓞 F
  let S := 𝓞 K
  let G := Gal(K/F)
  let e (τ : G) : S →+* S := (NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom
  have heq (τ : G) (A : Ideal S) : τ • A = A.map (e τ) := by
    rw [Ideal.pointwise_smul_def]
    rfl
  have hfix' : J.map (e σ) = J := hfix
  have hs : σ ∈ MulAction.stabilizer G J := (heq σ J).trans hfix'
  have hτ (τ : G) : J.map (e τ) = J :=
    (heq τ J).symm.trans ((Subgroup.zpowers_le.mpr hs) (hgen τ))
  have hl (P Q : Ideal S) (hP : Prime P) (hQ : Prime Q) (hPQ : P.under R = Q.under R) :
      mo348318_exp P J ≤ mo348318_exp Q J := by
    let p := P.under R
    let : P.IsPrime := (Ideal.prime_iff_isPrime hP.ne_zero).mp hP
    let : Q.IsPrime := (Ideal.prime_iff_isPrime hQ.ne_zero).mp hQ
    let : P.LiesOver p := (Ideal.liesOver_iff P p).mpr rfl
    let : Q.LiesOver p := (Ideal.liesOver_iff Q p).mpr hPQ
    obtain ⟨τ, hτP⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P Q G
    rw [heq] at hτP
    apply mo348318_le_exp_of_dvd Q J hQ hJ
    have hh := Ideal.map_mono (f := e τ) (Ideal.dvd_iff_le.mp (mo348318_exp_pow_dvd P J hJ))
    rw [hτ τ, Ideal.map_pow, hτP] at hh
    exact Ideal.dvd_iff_le.mpr hh
  apply mo348318_decompose J hJ bad hbad
  · intro P Q hP hQ hPQ
    exact le_antisymm (hl P Q hP hQ hPQ) (hl Q P hQ hP hPQ.symm)
  · intro P Q hP hQ hPQ
    let p := P.under R
    let : P.IsPrime := (Ideal.prime_iff_isPrime hP.ne_zero).mp hP
    let : Q.IsPrime := (Ideal.prime_iff_isPrime hQ.ne_zero).mp hQ
    let : P.LiesOver p := (Ideal.liesOver_iff P p).mpr rfl
    let : Q.LiesOver p := (Ideal.liesOver_iff Q p).mpr hPQ
    exact Ideal.ramificationIdx_eq_of_isGaloisGroup p P Q G
  · intro P hP
    let p := P.under R
    let : P.IsPrime := (Ideal.prime_iff_isPrime hP.ne_zero).mp hP
    let : p.IsPrime := (show P.IsPrime from inferInstance).comap (algebraMap R S)
    let : P.LiesOver p := (Ideal.liesOver_iff P p).mpr rfl
    refine ⟨Ideal.ramificationIdx_pos P R, ?_⟩
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P G]
    have hc : Nat.card G = 3 := (IsGalois.card_aut_eq_finrank F K).trans hdim
    have hd := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G
    apply Nat.le_of_dvd (by decide : 0 < 3)
    refine ⟨(p.primesOver S).ncard * p.inertiaDegIn S, ?_⟩
    rw [← hc, ← hd]
    ac_rfl
  · intro P hP hnot
    let p := P.under R
    let : P.IsPrime := (Ideal.prime_iff_isPrime hP.ne_zero).mp hP
    let : P.LiesOver p := (Ideal.liesOver_iff P p).mpr rfl
    exact le_antisymm ((Ideal.ramificationIdx_above_le (R := ℤ) p P).trans_eq (hgood P hP hnot))
      (Ideal.ramificationIdx_pos P R)

set_option maxHeartbeats 600000 in
private theorem mo348318_fixed_card {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (hdim : Module.finrank F K = 3) (σ : Gal(K/F)) (hσ : σ ^ 3 = 1)
    (hgen : ∀ τ : Gal(K/F), τ ∈ Subgroup.zpowers σ)
    (bad : Finset (Ideal (𝓞 K))) (hbad : ∀ P ∈ bad, Prime P)
    (hgood : ∀ P : Ideal (𝓞 K), Prime P → P ∉ bad → P.ramificationIdx ℤ = 1) :
    Nat.card ((QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range).comp
      (mo348318_diff (mo348318_idealAction σ.toRingEquiv)).ker.subtype).range ≤
      Nat.card (ClassGroup (𝓞 F)) * 3 ^ bad.card := by
  let a := toPrincipalIdeal (𝓞 K) K
  let Q := (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ ⧸ a.range
  let S := (mo348318_diff (mo348318_idealAction σ.toRingEquiv)).ker
  let H : Subgroup Q := ((QuotientGroup.mk' a.range).comp S.subtype).range
  let : Finite Q := Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 K) K).toEquiv
  let f := algebraMap (𝓞 F) (𝓞 K)
  have hf : Function.Injective f := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)
  let eK := ClassGroup.equiv (R := 𝓞 K) K
  let extension : ClassGroup (𝓞 F) → Q := fun c => eK (mo348318_classMap f hf c)
  let ps (j : bad) : (Ideal (𝓞 K))⁰ :=
    ⟨j.val, mem_nonZeroDivisors_iff_ne_zero.mpr (hbad _ j.property).ne_zero⟩
  let ramified (j : bad) : Q := eK (ClassGroup.mk0 (ps j))
  have hcover : ∀ c ∈ H, ∃ d : ClassGroup (𝓞 F), ∃ k : bad → Fin 3,
      c = extension d * ∏ j, ramified j ^ (k j).val := by
    rintro c ⟨J, rfl⟩
    have hJ : mo348318_idealAction σ.toRingEquiv J.val = J.val :=
      div_eq_one.mp J.property
    have h₃ (x : K) : σ (σ (σ x)) = x := by
      change (σ * σ * σ) x = x
      rw [show σ * σ * σ = σ ^ 3 by simp only [pow_succ, pow_zero, one_mul], hσ, AlgEquiv.one_apply]
    obtain ⟨I, hI, hIfixed⟩ := mo348318_fixedIntegral σ.toRingEquiv h₃ J.val hJ
    have hq : (QuotientGroup.mk' a.range) J.val = eK (ClassGroup.mk0 I) :=
      (mo348318_equiv_mk J.val).symm.trans (congrArg eK hI)
    obtain ⟨U, hU, k, hk⟩ := mo348318_relative hdim σ hgen I.val
      (mem_nonZeroDivisors_iff_ne_zero.mp I.property) hIfixed bad hbad hgood
    let V : (Ideal (𝓞 F))⁰ := ⟨U, mem_nonZeroDivisors_iff_ne_zero.mpr hU⟩
    have hh : I = mo348318_mapIdeal f hf V * ∏ j, ps j ^ (k j).val := by
      apply Subtype.ext
      let coe := (nonZeroDivisors (Ideal (𝓞 K))).subtype
      change coe I = coe (mo348318_mapIdeal f hf V * ∏ j, ps j ^ (k j).val)
      simp only [map_mul, map_prod, map_pow]
      exact hk
    refine ⟨ClassGroup.mk0 V, k, ?_⟩
    change (QuotientGroup.mk' a.range) J.val = _
    rw [hq, hh]
    simp only [map_mul, map_prod, map_pow, extension, ramified, mo348318_classMap_apply]
  have hr := mo348318_card_cover extension ramified hcover
  simpa only [Fintype.card_coe] using hr

set_option maxHeartbeats 600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348318.main) := by
  intro h
  have hprime : Nat.Prime 3 := by decide
  have hodd : Odd (3 : ℕ) := ⟨1, by decide⟩
  suffices hbounded : ∃ B : ℕ, ∀ (ℓ : ℕ) (hℓ : ℓ.Prime),
      ℓ ≠ 3 → Nat.ModEq 3 ℓ 1 →
        letI : NeZero (3 * ℓ) := ⟨Nat.mul_ne_zero hprime.ne_zero hℓ.ne_zero⟩
        ∀ K : IntermediateField (baseField 3 ℓ) (CyclotomicField (3 * ℓ) ℚ),
          Module.finrank (baseField 3 ℓ) K = 3 → torsionCard 3 K ≤ B by
    obtain ⟨B, hB⟩ := hbounded
    obtain ⟨ℓ, hℓ, hne, hmod, K, hK, hlt⟩ := h 3 hprime hodd B
    exact (Nat.not_lt_of_ge (hB ℓ hℓ hne hmod K hK)) hlt
  let B := (Nat.card ((𝓞 (CyclotomicField 3 ℚ))ˣ) *
    (Nat.card (ClassGroup (𝓞 (CyclotomicField 3 ℚ))) * 3^12))^3
  refine ⟨B, ?_⟩
  intro ℓ hℓ hne hmod
  let : NeZero (3 * ℓ) := ⟨Nat.mul_ne_zero hprime.ne_zero hℓ.ne_zero⟩
  intro K hK
  let : IsCyclotomicExtension {3} ℚ (baseField 3 ℓ) := mo348318_baseCyclo ℓ hℓ.ne_zero
  let : IsGalois (baseField 3 ℓ) K := mo348318_cubicGalois ℓ K
  obtain ⟨σ, hσ, hσne, hgen⟩ := mo348318_generator hK
  let F : Type := baseField 3 ℓ
  let F₀ := CyclotomicField 3 ℚ
  let : IsCyclotomicExtension {3} ℚ F₀ := CyclotomicField.isCyclotomicExtension 3 ℚ
  let : Finite (𝓞 F)ˣ := mo348318_base_units_finite F
  let e := IsCyclotomicExtension.algEquiv {3} ℚ F F₀
  let er := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  have hu : Nat.card (𝓞 F)ˣ = Nat.card (𝓞 F₀)ˣ :=
    Nat.card_congr (Units.mapEquiv er.toMulEquiv).toEquiv
  let D := Nat.card (ClassGroup (𝓞 F₀)) * 3^12
  let a := toPrincipalIdeal (𝓞 K) K
  let Q := (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ ⧸ a.range
  let S := (mo348318_diff (mo348318_idealAction σ.toRingEquiv)).ker
  let H : Subgroup Q := ((QuotientGroup.mk' a.range).comp S.subtype).range
  let : Finite Q := Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 K) K).toEquiv
  have hc : Nat.card (ClassGroup (𝓞 F)) = Nat.card (ClassGroup (𝓞 F₀)) :=
    Nat.card_congr (ClassGroup.mulEquiv er).toEquiv
  have hfixed : Nat.card H ≤ D := by
    let : IsGalois ℚ K := mo348318_ratGalois ℓ K
    have hdim : Module.finrank ℚ K = 6 := by
      rw [← Module.finrank_mul_finrank ℚ F K, hK, IsCyclotomicExtension.Rat.finrank 3 F]
      decide
    have hd := (NumberField.discr_dvd_discr K (CyclotomicField (3 * ℓ) ℚ)).trans
      (mo348318_conductor_discr ℓ hℓ hne)
    obtain ⟨bad, hcard, hbad, hgood⟩ := mo348318_bad_ideals hdim ℓ hℓ hd
    have hr := mo348318_fixed_card hK σ hσ hgen bad hbad hgood
    change Nat.card H ≤ _ at hr
    rw [hc] at hr
    exact hr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hcard))
  have hb := mo348318_cubic_field_bound σ hσ hσne hgen D hfixed
  change torsionCard 3 K ≤ (Nat.card (𝓞 F)ˣ * D)^3 at hb
  rw [hu] at hb
  exact hb
