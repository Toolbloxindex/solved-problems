import Dolega.MainTheorem

/-!
# Remark 1 (Part 2): Canonical `S_r × S_n`-Action for Equal Inputs `λ_1 = ⋯ = λ_r`

Constructs the genuine geometric `S_r`-action permuting `z_1, …, z_r` and blocks of `π ∈ Π_r`,
proves it commutes with `ι_{τ, π}`, the partition-chain differential `δ`, and the `S_n`-action,
and equips the top cohomology module `M = H^{r-2}(C^•)` with a canonical bigraded
`S_r × S_n`-representation extending the `S_n`-action (`remark_1_equal_inputs_Sr_Sn_action`).
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

/-! ## Section 4: Remark 1 (part 2), Canonical `S_r × S_n`-Action for Equal Inputs `λ_1 = ⋯ = λ_r` -/

/-- Action of `σ : Equiv.Perm (Fin r)` on `SetPart r` by mapping each block `B ↦ B.map σ`. -/
def permSetPart {r : ℕ} (σ : Equiv.Perm (Fin r)) (π : SetPart r) : SetPart r where
  parts := π.parts.map ⟨fun B => B.map σ.toEmbedding, fun B₁ B₂ h => by
    ext i
    have hi := Finset.ext_iff.mp h (σ i)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right] at hi
    exact hi⟩
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA C hC hAC
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_map.mp hC
    have hne : B₁ ≠ B₂ := fun h => hAC (by subst h; rfl)
    exact Finset.disjoint_map σ.toEmbedding |>.mpr (π.supIndep.pairwiseDisjoint hB₁ hB₂ hne)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_map, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨B, hB, hxB⟩ := π.exists_mem (Finset.mem_univ (σ⁻¹ x))
    exact ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩,
      Finset.mem_map.mpr ⟨σ⁻¹ x, hxB, by simp⟩⟩
  bot_notMem := by
    intro hmem
    obtain ⟨B, hB, hBeq⟩ := Finset.mem_map.mp hmem
    have hBeq' : B.map σ.toEmbedding = ⊥ := hBeq
    have hBbot : B = ⊥ := by
      ext i
      have hi := Finset.ext_iff.mp hBeq' (σ i)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right, Finset.bot_eq_empty, Finset.notMem_empty, iff_false] at hi ⊢
      exact hi
    exact π.bot_notMem (hBbot ▸ hB)

lemma permSetPart_one {r : ℕ} (π : SetPart r) : permSetPart 1 π = π := by
  apply Finpartition.ext; ext B
  simp only [permSetPart, Finset.mem_map]
  constructor
  · rintro ⟨A, hA, hAB⟩
    have hmap : A.map (1 : Equiv.Perm (Fin r)).toEmbedding = A := by
      ext i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]
    have hAB' : A.map (1 : Equiv.Perm (Fin r)).toEmbedding = B := hAB
    rw [hmap] at hAB'
    exact hAB' ▸ hA
  · intro hB
    refine ⟨B, hB, ?_⟩
    change B.map (1 : Equiv.Perm (Fin r)).toEmbedding = B
    ext i
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]

lemma permSetPart_mul {r : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin r)) (π : SetPart r) :
    permSetPart (σ₁ * σ₂) π = permSetPart σ₁ (permSetPart σ₂ π) := by
  apply Finpartition.ext; ext B
  simp only [permSetPart, Finset.mem_map]
  constructor
  · rintro ⟨A, hA, hAB⟩
    have hAB' : A.map (σ₁ * σ₂).toEmbedding = B := hAB
    refine ⟨A.map σ₂.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
    change (A.map σ₂.toEmbedding).map σ₁.toEmbedding = B
    rw [← hAB']
    ext i
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨σ₂ a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨C, ⟨A, hA, hAC⟩, hCB⟩
    have hAC' : A.map σ₂.toEmbedding = C := hAC
    have hCB' : C.map σ₁.toEmbedding = B := hCB
    refine ⟨A, hA, ?_⟩
    change A.map (σ₁ * σ₂).toEmbedding = B
    rw [← hCB', ← hAC']
    ext i
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨σ₂ a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩

lemma permSetPart_mono {r : ℕ} (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hle : π ≤ τ) :
    permSetPart σ π ≤ permSetPart σ τ := by
  intro A hA
  obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨B, hB, hEB⟩ := hle hE
  exact ⟨B.map σ.toEmbedding, Finset.mem_map.mpr ⟨B, hB, rfl⟩,
    Finset.map_subset_map.mpr hEB⟩

lemma permSetPart_strictMono {r : ℕ} (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hlt : π < τ) :
    permSetPart σ π < permSetPart σ τ := by
  refine lt_of_le_of_ne (permSetPart_mono σ hlt.le) fun heq => hlt.ne ?_
  have := congrArg (permSetPart σ⁻¹) heq
  rw [← permSetPart_mul, ← permSetPart_mul, inv_mul_cancel, permSetPart_one, permSetPart_one] at this
  exact this

lemma permSetPart_top {r : ℕ} (hr : 1 ≤ r) (σ : Equiv.Perm (Fin r)) :
    permSetPart σ (⊤ : SetPart r) = ⊤ := by
  rw [eq_top_iff_parts_card_eq_one hr]
  change (Finset.map _ (⊤ : SetPart r).parts).card = 1
  rw [Finset.card_map, (eq_top_iff_parts_card_eq_one hr ⊤).mp rfl]

/-- For equal inputs `lam = fun _ => α`, `blockSum` is invariant under `B ↦ B.map σ`. -/
lemma blockSum_map_const {r : ℕ} (α : IntPartition) (σ : Equiv.Perm (Fin r)) (B : Finset (Fin r)) :
    blockSum (fun _ => α) (B.map σ.toEmbedding) = blockSum (fun _ => α) B := by
  unfold blockSum
  rw [Finset.sum_map]

/-- For equal inputs `lam = fun _ => α`, `baseRingPermAction r σ` sends `gPoly (fun _ => α) B j`
to `gPoly (fun _ => α) (B.map σ) j`! -/
lemma gPoly_map_permAction {r : ℕ} (α : IntPartition) (σ : Equiv.Perm (Fin r))
    (B : Finset (Fin r)) (j : ℕ) :
    (gPoly (fun _ => α) B j).map (baseRingPermAction r σ).toRingHom =
      gPoly (fun _ => α) (B.map σ.toEmbedding) j := by
  unfold gPoly
  rw [Polynomial.map_prod, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  change (Polynomial.X - Polynomial.C (baseRingPermAction r σ (zVar i))) ^ α.part j =
    (Polynomial.X - Polynomial.C (zVar (σ i))) ^ α.part j
  rw [baseRingPermAction_zVar]

private lemma baseRingPermAction_one (r : ℕ) (a : BaseRing r) :
    baseRingPermAction r 1 a = a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  change baseRingPermAction r 1 (baseRingMk r f) = baseRingMk r f
  induction f using MvPolynomial.induction_on with
  | C c =>
    change baseRingPermAction r 1 (algebraMap ℂ (BaseRing r) c) = algebraMap ℂ (BaseRing r) c
    exact AlgEquiv.commutes _ c
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    change baseRingMk r p * baseRingPermAction r 1 (zVar i) = baseRingMk r p * zVar i
    rw [baseRingPermAction_zVar]; rfl

private lemma baseRingPermAction_mul (r : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin r)) (a : BaseRing r) :
    baseRingPermAction r (σ₁ * σ₂) a = baseRingPermAction r σ₁ (baseRingPermAction r σ₂ a) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  change baseRingPermAction r (σ₁ * σ₂) (baseRingMk r f) =
    baseRingPermAction r σ₁ (baseRingPermAction r σ₂ (baseRingMk r f))
  induction f using MvPolynomial.induction_on with
  | C c =>
    change baseRingPermAction r (σ₁ * σ₂) (algebraMap ℂ (BaseRing r) c) =
      baseRingPermAction r σ₁ (baseRingPermAction r σ₂ (algebraMap ℂ (BaseRing r) c))
    rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    change baseRingPermAction r (σ₁ * σ₂) (zVar i) =
      baseRingPermAction r σ₁ (baseRingPermAction r σ₂ (zVar i))
    rw [baseRingPermAction_zVar, baseRingPermAction_zVar, baseRingPermAction_zVar]; rfl

private lemma baseRingPermAction_mem_deg {r : ℕ} (hr : 1 ≤ r) (σ : Equiv.Perm (Fin r))
    {k : ℕ} {a : BaseRing r} (ha : a ∈ baseRingDeg hr k) :
    baseRingPermAction r σ a ∈ baseRingDeg hr k := by
  let p : PolyBase (r - 1) := baseRingEquivPolyBase hr a
  have hp_hom : p.IsHomogeneous k := ha
  have ha_eq : a = (baseRingEquivPolyBase hr).symm p := ((baseRingEquivPolyBase hr).symm_apply_apply a).symm
  rw [ha_eq, p.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hd_deg : ∑ j : Fin (r - 1), d j = k := by
    have hcoeff : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have := hp_hom hcoeff
    simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
      MvPolynomial.C (MvPolynomial.coeff d p) *
        ∏ j : Fin (r - 1), (MvPolynomial.X j : PolyBase (r - 1)) ^ (d j) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon, map_mul, map_mul, map_prod, map_prod]
  have hC : baseRingPermAction r σ ((baseRingEquivPolyBase hr).symm (MvPolynomial.C (MvPolynomial.coeff d p))) =
      algebraMap ℂ (BaseRing r) (MvPolynomial.coeff d p) := by
    have : (baseRingEquivPolyBase hr).symm (MvPolynomial.C (MvPolynomial.coeff d p)) =
        algebraMap ℂ (BaseRing r) (MvPolynomial.coeff d p) :=
      (baseRingEquivPolyBase hr).symm.commutes (MvPolynomial.coeff d p)
    rw [this, AlgEquiv.commutes]
  rw [hC]
  have hpow : ∀ (s : Finset (Fin (r - 1))),
      (∏ j ∈ s, baseRingPermAction r σ ((baseRingEquivPolyBase hr).symm (MvPolynomial.X j ^ d j))) ∈
        baseRingDeg hr (∑ j ∈ s, d j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      simpa using algebraMap_mem_baseRingDeg_zero hr (1 : ℂ)
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      refine baseRingDeg_mul hr ?_ ih
      rw [map_pow, map_pow]
      have hXj : (baseRingEquivPolyBase hr).symm (MvPolynomial.X j) = zVar ⟨j.1, by omega⟩ := by
        apply (baseRingEquivPolyBase hr).injective
        rw [AlgEquiv.apply_symm_apply]
        change MvPolynomial.X j = baseRingToPolyBase hr (zVar ⟨j.1, by omega⟩)
        rw [baseRingToPolyBase_zVar, dif_pos j.2]
      rw [hXj, baseRingPermAction_zVar]
      have hzpow : ∀ (m : ℕ) (i : Fin r), zVar i ^ m ∈ baseRingDeg hr m := by
        intro m i
        induction m with
        | zero => simpa using algebraMap_mem_baseRingDeg_zero hr (1 : ℂ)
        | succ m ihm =>
          rw [pow_succ]
          exact baseRingDeg_mul hr ihm (zVar_mem_baseRingDeg_one hr i)
      exact hzpow (d j) (σ ⟨j.1, by omega⟩)
  have h0k : 0 + k = k := zero_add k
  rw [← h0k]
  refine baseRingDeg_mul hr (algebraMap_mem_baseRingDeg_zero hr (MvPolynomial.coeff d p)) ?_
  rw [← hd_deg]
  exact hpow Finset.univ

/-- `ℂ`-algebra automorphism of `PolyUV (BaseRing r) = (BaseRing r)[u][v]` induced by
`baseRingPermAction r σ` on coefficients. -/
private noncomputable def polyUVPermEquiv (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    PolyUV (BaseRing r) ≃ₐ[ℂ] PolyUV (BaseRing r) :=
  let f1 : Polynomial (BaseRing r) →+* Polynomial (BaseRing r) :=
    Polynomial.mapRingHom (baseRingPermAction r σ).toRingHom
  let g1 : Polynomial (BaseRing r) →+* Polynomial (BaseRing r) :=
    Polynomial.mapRingHom (baseRingPermAction r σ⁻¹).toRingHom
  let f2 : PolyUV (BaseRing r) →+* PolyUV (BaseRing r) := Polynomial.mapRingHom f1
  let g2 : PolyUV (BaseRing r) →+* PolyUV (BaseRing r) := Polynomial.mapRingHom g1
  have hcomp1 : ∀ (τ₁ τ₂ : Equiv.Perm (Fin r)) (p : Polynomial (BaseRing r)),
      Polynomial.map (baseRingPermAction r τ₁).toRingHom
        (Polynomial.map (baseRingPermAction r τ₂).toRingHom p) =
      Polynomial.map (baseRingPermAction r (τ₁ * τ₂)).toRingHom p := fun τ₁ τ₂ p => by
    rw [Polynomial.map_map]
    congr 1; exact RingHom.ext fun a => (baseRingPermAction_mul r τ₁ τ₂ a).symm
  have hid1 : ∀ p : Polynomial (BaseRing r),
      Polynomial.map (baseRingPermAction r 1).toRingHom p = p := fun p => by
    have h1 : (baseRingPermAction r 1).toRingHom = RingHom.id (BaseRing r) :=
      RingHom.ext fun a => baseRingPermAction_one r a
    rw [h1, Polynomial.map_id]
  { toFun := f2
    invFun := g2
    left_inv := fun p => by
      change Polynomial.map g1 (Polynomial.map f1 p) = p
      rw [Polynomial.map_map]
      have hgf : g1.comp f1 = RingHom.id _ := RingHom.ext fun q => by
        change Polynomial.map (baseRingPermAction r σ⁻¹).toRingHom
          (Polynomial.map (baseRingPermAction r σ).toRingHom q) = q
        rw [hcomp1, inv_mul_cancel, hid1]
      rw [hgf, Polynomial.map_id]
    right_inv := fun p => by
      change Polynomial.map f1 (Polynomial.map g1 p) = p
      rw [Polynomial.map_map]
      have hfg : f1.comp g1 = RingHom.id _ := RingHom.ext fun q => by
        change Polynomial.map (baseRingPermAction r σ).toRingHom
          (Polynomial.map (baseRingPermAction r σ⁻¹).toRingHom q) = q
        rw [hcomp1, mul_inv_cancel, hid1]
      rw [hfg, Polynomial.map_id]
    map_mul' := fun a b => f2.map_mul a b
    map_add' := fun a b => f2.map_add a b
    commutes' := fun c => by
      change Polynomial.map f1 (Polynomial.C (Polynomial.C (algebraMap ℂ (BaseRing r) c))) =
        Polynomial.C (Polynomial.C (algebraMap ℂ (BaseRing r) c))
      rw [Polynomial.map_C]
      change Polynomial.C (Polynomial.map (baseRingPermAction r σ).toRingHom
        (Polynomial.C (algebraMap ℂ (BaseRing r) c))) = _
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C (congrArg Polynomial.C (AlgEquiv.commutes (baseRingPermAction r σ) c)) }

private lemma polyUVPermEquiv_apply (r : ℕ) (σ : Equiv.Perm (Fin r)) (p : PolyUV (BaseRing r)) :
    polyUVPermEquiv r σ p =
      p.map (Polynomial.mapRingHom (baseRingPermAction r σ).toRingHom) :=
  rfl

private lemma polyUVPermEquiv_one (r : ℕ) (p : PolyUV (BaseRing r)) :
    polyUVPermEquiv r 1 p = p := by
  rw [polyUVPermEquiv_apply]
  have h1 : Polynomial.mapRingHom (baseRingPermAction r 1).toRingHom =
      RingHom.id (Polynomial (BaseRing r)) := RingHom.ext fun q => by
    change Polynomial.map (baseRingPermAction r 1).toRingHom q = q
    have h0 : (baseRingPermAction r 1).toRingHom = RingHom.id (BaseRing r) :=
      RingHom.ext fun a => baseRingPermAction_one r a
    rw [h0, Polynomial.map_id]
  rw [h1, Polynomial.map_id]

private lemma polyUVPermEquiv_mul (r : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin r)) (p : PolyUV (BaseRing r)) :
    polyUVPermEquiv r (σ₁ * σ₂) p = polyUVPermEquiv r σ₁ (polyUVPermEquiv r σ₂ p) := by
  rw [polyUVPermEquiv_apply, polyUVPermEquiv_apply, polyUVPermEquiv_apply, Polynomial.map_map]
  congr 1; exact RingHom.ext fun q => by
    change Polynomial.map (baseRingPermAction r (σ₁ * σ₂)).toRingHom q =
      Polynomial.map (baseRingPermAction r σ₁).toRingHom
        (Polynomial.map (baseRingPermAction r σ₂).toRingHom q)
    rw [Polynomial.map_map]
    congr 1; exact RingHom.ext fun a => baseRingPermAction_mul r σ₁ σ₂ a

/-- Semilinear `ℂ`-algebra isomorphism `BlockTautAlg (fun _ => α) B ≃ₐ[ℂ] BlockTautAlg (fun _ => α) (B.map σ)`
intertwining `baseRingPermAction r σ` on scalars. -/
noncomputable def blockTautPermEquiv {r : ℕ} (α : IntPartition) (σ : Equiv.Perm (Fin r))
    (B : Finset (Fin r)) :
    BlockTautAlg (fun _ => α) B ≃ₐ[ℂ] BlockTautAlg (fun _ => α) (B.map σ.toEmbedding) := by
  have hmap_le : ∀ (τ : Equiv.Perm (Fin r)) (C : Finset (Fin r)),
      (collisionIdeal (BaseRing r) (gPoly (fun _ => α) C)).map
        (polyUVPermEquiv r τ).toRingHom ≤
      collisionIdeal (BaseRing r) (gPoly (fun _ => α) (C.map τ.toEmbedding)) := by
    intro τ C
    rw [Ideal.map_le_iff_le_comap, collisionIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    change polyUVPermEquiv r τ (Polynomial.monomial j (gPoly (fun _ => α) C j)) ∈ _
    rw [polyUVPermEquiv_apply, Polynomial.map_monomial]
    change Polynomial.monomial j ((gPoly (fun _ => α) C j).map (baseRingPermAction r τ).toRingHom) ∈ _
    rw [gPoly_map_permAction α τ C j]
    exact Ideal.subset_span ⟨j, rfl⟩
  let toF : BlockTautAlg (fun _ => α) B →ₐ[ℂ] BlockTautAlg (fun _ => α) (B.map σ.toEmbedding) :=
    (Ideal.Quotient.liftₐ (collisionIdeal (BaseRing r) (gPoly (fun _ => α) B))
      (((tautMk (BaseRing r) (gPoly (fun _ => α) (B.map σ.toEmbedding))).restrictScalars ℂ).comp
        (polyUVPermEquiv r σ).toAlgHom)
      (fun p hp => by
        rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, tautMk_eq_zero_iff]
        exact hmap_le σ B (Ideal.mem_map_of_mem _ hp))).comp
      ((tautAlgToQuot (BaseRing r) (gPoly (fun _ => α) B)).toAlgHom.restrictScalars ℂ)
  let invF : BlockTautAlg (fun _ => α) (B.map σ.toEmbedding) →ₐ[ℂ] BlockTautAlg (fun _ => α) B :=
    (Ideal.Quotient.liftₐ (collisionIdeal (BaseRing r) (gPoly (fun _ => α) (B.map σ.toEmbedding)))
      (((tautMk (BaseRing r) (gPoly (fun _ => α) B)).restrictScalars ℂ).comp
        (polyUVPermEquiv r σ⁻¹).toAlgHom)
      (fun p hp => by
        rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, tautMk_eq_zero_iff]
        have hback : (B.map σ.toEmbedding).map σ⁻¹.toEmbedding = B := by
          ext i
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            simpa using ha
          · intro hi
            exact ⟨σ i, ⟨i, hi, rfl⟩, by simp⟩
        have hm := hmap_le σ⁻¹ (B.map σ.toEmbedding) (Ideal.mem_map_of_mem _ hp)
        rwa [hback] at hm)).comp
      ((tautAlgToQuot (BaseRing r) (gPoly (fun _ => α) (B.map σ.toEmbedding))).toAlgHom.restrictScalars ℂ)
  exact AlgEquiv.ofAlgHom toF invF
    (by
      apply AlgHom.ext; intro x
      obtain ⟨p, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly (fun _ => α) (B.map σ.toEmbedding)) x
      change tautMk (BaseRing r) (gPoly (fun _ => α) (B.map σ.toEmbedding))
        (polyUVPermEquiv r σ (polyUVPermEquiv r σ⁻¹ p)) =
        tautMk (BaseRing r) (gPoly (fun _ => α) (B.map σ.toEmbedding)) p
      rw [← polyUVPermEquiv_mul, mul_inv_cancel, polyUVPermEquiv_one])
    (by
      apply AlgHom.ext; intro x
      obtain ⟨p, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly (fun _ => α) B) x
      change tautMk (BaseRing r) (gPoly (fun _ => α) B)
        (polyUVPermEquiv r σ⁻¹ (polyUVPermEquiv r σ p)) =
        tautMk (BaseRing r) (gPoly (fun _ => α) B) p
      rw [← polyUVPermEquiv_mul, inv_mul_cancel, polyUVPermEquiv_one])

/-- Helper: `blockTautPermEquiv` targeting any `C` equal to `B.map σ.toEmbedding`. -/
noncomputable def blockTautPermMap {r : ℕ} (α : IntPartition) (σ : Equiv.Perm (Fin r))
    (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C) :
    BlockTautAlg (fun _ => α) B ≃ₐ[ℂ] BlockTautAlg (fun _ => α) C :=
  hBC ▸ blockTautPermEquiv α σ B

lemma blockTautPermMap_mk {r : ℕ} (α : IntPartition) (σ : Equiv.Perm (Fin r))
    (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C) (p : PolyUV (BaseRing r)) :
    blockTautPermMap α σ B C hBC (tautMk (BaseRing r) (gPoly (fun _ => α) B) p) =
      tautMk (BaseRing r) (gPoly (fun _ => α) C) (polyUVPermEquiv r σ p) := by
  subst hBC; rfl

lemma blockTautPermMap_one {r : ℕ} (α : IntPartition) (B : Finset (Fin r))
    (hB : B.map (1 : Equiv.Perm (Fin r)).toEmbedding = B) (x : BlockTautAlg (fun _ => α) B) :
    blockTautPermMap α 1 B B hB x = x := by
  obtain ⟨p, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly (fun _ => α) B) x
  rw [blockTautPermMap_mk, polyUVPermEquiv_one]

lemma blockTautPermMap_mul {r : ℕ} (α : IntPartition) (σ₁ σ₂ : Equiv.Perm (Fin r))
    (B C D : Finset (Fin r)) (hBC : B.map σ₂.toEmbedding = C)
    (hCD : C.map σ₁.toEmbedding = D) (hBD : B.map (σ₁ * σ₂).toEmbedding = D)
    (x : BlockTautAlg (fun _ => α) B) :
    blockTautPermMap α (σ₁ * σ₂) B D hBD x =
      blockTautPermMap α σ₁ C D hCD (blockTautPermMap α σ₂ B C hBC x) := by
  obtain ⟨p, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly (fun _ => α) B) x
  rw [blockTautPermMap_mk, blockTautPermMap_mk, blockTautPermMap_mk, polyUVPermEquiv_mul]

lemma blockTautPermMap_proj {r : ℕ} (α : IntPartition) (σ : Equiv.Perm (Fin r))
    (E E' B B' : Finset (Fin r)) (hEE' : E.map σ.toEmbedding = E')
    (hBB' : B.map σ.toEmbedding = B') (hsub : E ⊆ B) (hsub' : E' ⊆ B')
    (x : BlockTautAlg (fun _ => α) B) :
    blockTautPermMap α σ E E' hEE' (blockTautProj (fun _ => α) hsub x) =
      blockTautProj (fun _ => α) hsub' (blockTautPermMap α σ B B' hBB' x) := by
  obtain ⟨p, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly (fun _ => α) B) x
  rw [blockTautProj_mk, blockTautPermMap_mk, blockTautPermMap_mk, blockTautProj_mk]

private lemma finset_map_perm_inv {r : ℕ} (σ : Equiv.Perm (Fin r)) (B : Finset (Fin r)) :
    (B.map σ.toEmbedding).map σ⁻¹.toEmbedding = B := by
  ext i
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hi; exact ⟨σ i, ⟨i, hi, rfl⟩, by simp⟩

private lemma finset_map_perm_inv_right {r : ℕ} (σ : Equiv.Perm (Fin r)) (C : Finset (Fin r)) :
    (C.map σ⁻¹.toEmbedding).map σ.toEmbedding = C := by
  ext i
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hi; exact ⟨σ⁻¹ i, ⟨i, hi, rfl⟩, by simp⟩

private lemma finset_map_perm_one {r : ℕ} (B : Finset (Fin r)) :
    B.map (1 : Equiv.Perm (Fin r)).toEmbedding = B := by
  ext i
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]

lemma blockTautPermMap_smul {r : ℕ} (α : IntPartition) (σ : Equiv.Perm (Fin r))
    (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    (a : BaseRing r) (x : BlockTautAlg (fun _ => α) B) :
    blockTautPermMap α σ B C hBC (a • x) =
      baseRingPermAction r σ a • blockTautPermMap α σ B C hBC x := by
  obtain ⟨p, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly (fun _ => α) B) x
  rw [← map_smul, blockTautPermMap_mk, blockTautPermMap_mk, ← map_smul]
  congr 1
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  change polyUVPermEquiv r σ (Polynomial.C (Polynomial.C a)) =
    Polynomial.C (Polynomial.C (baseRingPermAction r σ a))
  rw [polyUVPermEquiv_apply, Polynomial.map_C]
  change Polynomial.C (Polynomial.map (baseRingPermAction r σ).toRingHom (Polynomial.C a)) = _
  rw [Polynomial.map_C]; rfl

/-- Polymorphic `e`-semilinear reindexing map on `PiTensorProduct` using `Transported e.symm`. -/
private noncomputable def piTensorSemilinearMap {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : R ≃ₐ[ℂ] R) {I J : Type*} [DecidableEq I] [DecidableEq J] (p : I ≃ J)
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ R (M i)]
    {N : J → Type*} [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)]
    [∀ j, Module ℂ (N j)] [∀ j, IsScalarTower ℂ R (N j)]
    (f : ∀ j : J, M (p.symm j) → N j)
    (hf_add : ∀ (j : J) (x y : M (p.symm j)), f j (x + y) = f j x + f j y)
    (hsmul : ∀ (j : J) (a : R) (x : M (p.symm j)), f j (a • x) = e a • f j x) :
    (⨂[R] i : I, M i) →ₗ[ℂ] (⨂[R] j : J, N j) :=
  let ml : MultilinearMap R M (Transported e.symm (⨂[R] j : J, N j)) :=
    { toFun := fun w => ⟨PiTensorProduct.tprod R (fun j => f j (w (p.symm j)))⟩
      map_update_add' := fun w i x y => by
        apply congrArg Transported.mk
        have hupd : ∀ (i' : I) (hi : i = i') (v : M i), Function.update w i v i' = hi ▸ v := by
          rintro _ rfl v; exact Function.update_self i v w
        have hpi : i = p.symm (p i) := (p.symm_apply_apply i).symm
        have hfun : (fun j : J => f j (Function.update w i (x + y) (p.symm j))) =
            Function.update (fun j : J => f j (w (p.symm j))) (p i)
              (f (p i) (hpi ▸ x) + f (p i) (hpi ▸ y)) := by
          funext j
          by_cases hj : j = p i
          · subst hj
            rw [Function.update_self, hupd (p.symm (p i)) hpi (x + y)]
            have htr : ∀ (i' : I) (hi : i = i') (g : M i' → N (p i)),
                (∀ a b, g (a + b) = g a + g b) →
                g (hi ▸ (x + y)) = g (hi ▸ x) + g (hi ▸ y) := by
              rintro _ rfl g hg; exact hg x y
            exact htr (p.symm (p i)) hpi (f (p i)) (hf_add (p i))
          · have hne : p.symm j ≠ i := fun h => hj (by rw [← h, p.apply_symm_apply])
            rw [Function.update_of_ne hj, Function.update_of_ne hne]
        have hfunX : (fun j : J => f j (Function.update w i x (p.symm j))) =
            Function.update (fun j : J => f j (w (p.symm j))) (p i)
              (f (p i) (hpi ▸ x)) := by
          funext j
          by_cases hj : j = p i
          · subst hj
            rw [Function.update_self, hupd (p.symm (p i)) hpi x]
          · have hne : p.symm j ≠ i := fun h => hj (by rw [← h, p.apply_symm_apply])
            rw [Function.update_of_ne hj, Function.update_of_ne hne]
        have hfunY : (fun j : J => f j (Function.update w i y (p.symm j))) =
            Function.update (fun j : J => f j (w (p.symm j))) (p i)
              (f (p i) (hpi ▸ y)) := by
          funext j
          by_cases hj : j = p i
          · subst hj
            rw [Function.update_self, hupd (p.symm (p i)) hpi y]
          · have hne : p.symm j ≠ i := fun h => hj (by rw [← h, p.apply_symm_apply])
            rw [Function.update_of_ne hj, Function.update_of_ne hne]
        rw [hfun, hfunX, hfunY]
        exact MultilinearMap.map_update_add (PiTensorProduct.tprod R) _ (p i) _ _
      map_update_smul' := fun w i a x => by
        apply congrArg Transported.mk
        have hupd : ∀ (i' : I) (hi : i = i') (v : M i), Function.update w i v i' = hi ▸ v := by
          rintro _ rfl v; exact Function.update_self i v w
        have hpi : i = p.symm (p i) := (p.symm_apply_apply i).symm
        have hfun : (fun j : J => f j (Function.update w i (a • x) (p.symm j))) =
            Function.update (fun j : J => f j (w (p.symm j))) (p i)
              (e a • f (p i) (hpi ▸ x)) := by
          funext j
          by_cases hj : j = p i
          · subst hj
            rw [Function.update_self, hupd (p.symm (p i)) hpi (a • x)]
            have htr : ∀ (i' : I) (hi : i = i') (g : M i' → N (p i)),
                (∀ (b : R) (v : M i'), g (b • v) = e b • g v) →
                g (hi ▸ (a • x)) = e a • g (hi ▸ x) := by
              rintro _ rfl g hg; exact hg a x
            exact htr (p.symm (p i)) hpi (f (p i)) (hsmul (p i))
          · have hne : p.symm j ≠ i := fun h => hj (by rw [← h, p.apply_symm_apply])
            rw [Function.update_of_ne hj, Function.update_of_ne hne]
        have hfunX : (fun j : J => f j (Function.update w i x (p.symm j))) =
            Function.update (fun j : J => f j (w (p.symm j))) (p i)
              (f (p i) (hpi ▸ x)) := by
          funext j
          by_cases hj : j = p i
          · subst hj
            rw [Function.update_self, hupd (p.symm (p i)) hpi x]
          · have hne : p.symm j ≠ i := fun h => hj (by rw [← h, p.apply_symm_apply])
            rw [Function.update_of_ne hj, Function.update_of_ne hne]
        rw [hfun, hfunX]
        exact MultilinearMap.map_update_smul (PiTensorProduct.tprod R) _ (p i) (e a) _ }
  { toFun := fun z => (PiTensorProduct.lift ml z).val
    map_add' := fun x y => by rw [map_add]; rfl
    map_smul' := fun c x => by
      change (PiTensorProduct.lift ml (c • x)).val = c • (PiTensorProduct.lift ml x).val
      rw [LinearMap.map_smul_of_tower (PiTensorProduct.lift ml) c x]; rfl }

private lemma piTensorSemilinearMap_tprod {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : R ≃ₐ[ℂ] R) {I J : Type*} [DecidableEq I] [DecidableEq J] (p : I ≃ J)
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ R (M i)]
    {N : J → Type*} [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)]
    [∀ j, Module ℂ (N j)] [∀ j, IsScalarTower ℂ R (N j)]
    (f : ∀ j : J, M (p.symm j) → N j)
    (hf_add : ∀ (j : J) (x y : M (p.symm j)), f j (x + y) = f j x + f j y)
    (hsmul : ∀ (j : J) (a : R) (x : M (p.symm j)), f j (a • x) = e a • f j x)
    (w : ∀ i, M i) :
    piTensorSemilinearMap e p f hf_add hsmul (PiTensorProduct.tprod R w) =
      PiTensorProduct.tprod R (fun j => f j (w (p.symm j))) := by
  unfold piTensorSemilinearMap
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [PiTensorProduct.lift.tprod]; rfl

private lemma piTensorSemilinearMap_smul {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : R ≃ₐ[ℂ] R) {I J : Type*} [DecidableEq I] [DecidableEq J] (p : I ≃ J)
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ R (M i)]
    {N : J → Type*} [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)]
    [∀ j, Module ℂ (N j)] [∀ j, IsScalarTower ℂ R (N j)]
    (f : ∀ j : J, M (p.symm j) → N j)
    (hf_add : ∀ (j : J) (x y : M (p.symm j)), f j (x + y) = f j x + f j y)
    (hsmul : ∀ (j : J) (a : R) (x : M (p.symm j)), f j (a • x) = e a • f j x)
    (a : R) (z : ⨂[R] i : I, M i) :
    piTensorSemilinearMap e p f hf_add hsmul (a • z) =
      e a • piTensorSemilinearMap e p f hf_add hsmul z := by
  unfold piTensorSemilinearMap
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_smul]
  rfl

/-- Semilinear permutation map on `TensorPow (BaseRing r) (BlockTautAlg (fun _ => α) B) L`. -/
noncomputable def tensorPowPermTo {r : ℕ} (_hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    (L : Type) [Fintype L] [DecidableEq L] :
    TensorPow (BaseRing r) (BlockTautAlg (fun _ => α) B) L →ₗ[ℂ]
    TensorPow (BaseRing r) (BlockTautAlg (fun _ => α) C) L :=
  piTensorSemilinearMap (baseRingPermAction r σ) (Equiv.refl L)
    (fun _ x => blockTautPermMap α σ B C hBC x)
    (fun _ x y => (blockTautPermMap α σ B C hBC).map_add x y)
    (fun _ a x => blockTautPermMap_smul α σ B C hBC a x)

lemma tensorPowPermTo_tprod {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    (L : Type) [Fintype L] [DecidableEq L] (x : L → BlockTautAlg (fun _ => α) B) :
    tensorPowPermTo hr α σ B C hBC L (PiTensorProduct.tprod (BaseRing r) x) =
      PiTensorProduct.tprod (BaseRing r) (fun l => blockTautPermMap α σ B C hBC (x l)) :=
  piTensorSemilinearMap_tprod _ _ _ _ _ x

lemma tensorPowPermTo_smul {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    (L : Type) [Fintype L] [DecidableEq L]
    (a : BaseRing r) (u : TensorPow (BaseRing r) (BlockTautAlg (fun _ => α) B) L) :
    tensorPowPermTo hr α σ B C hBC L (a • u) =
      baseRingPermAction r σ a • tensorPowPermTo hr α σ B C hBC L u :=
  piTensorSemilinearMap_smul _ _ _ _ _ a u

private lemma piTensor_smul_tprod_mul {R L A : Type*} [CommRing R] [Fintype L] [DecidableEq L]
    [CommRing A] [Algebra R A] (a b : R) (x y : L → A) :
    (a • PiTensorProduct.tprod R x) * (b • PiTensorProduct.tprod R y) =
      (a * b) • PiTensorProduct.tprod R (fun l => x l * y l) := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, PiTensorProduct.tprod_mul_tprod]; rfl

lemma tensorPowPermTo_mul {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    (L : Type) [Fintype L] [DecidableEq L]
    (u v : TensorPow (BaseRing r) (BlockTautAlg (fun _ => α) B) L) :
    tensorPowPermTo hr α σ B C hBC L (u * v) =
      tensorPowPermTo hr α σ B C hBC L u * tensorPowPermTo hr α σ B C hBC L v := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    induction v using PiTensorProduct.induction_on with
    | smul_tprod b y =>
      rw [piTensor_smul_tprod_mul, tensorPowPermTo_smul, tensorPowPermTo_smul, tensorPowPermTo_smul,
        tensorPowPermTo_tprod, tensorPowPermTo_tprod, tensorPowPermTo_tprod,
        piTensor_smul_tprod_mul, map_mul]
      congr 2; funext l; exact map_mul (blockTautPermMap α σ B C hBC) (x l) (y l)
    | add v₁ v₂ hv₁ hv₂ => rw [mul_add, map_add, map_add, mul_add, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ => rw [add_mul, map_add, map_add, add_mul, hu₁, hu₂]

private noncomputable def blockCellsCast {r : ℕ} (α : IntPartition) (σ : Equiv.Perm (Fin r))
    (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C) :
    CellsOf (blockSum (fun _ => α) C) ≃ CellsOf (blockSum (fun _ => α) B) :=
  Equiv.cast (congrArg CellsOf (hBC ▸ blockSum_map_const α σ B))

/-- Semilinear permutation map on `BlockProcesi` targeting ANY equal block `C = B.map σ` and any cell
bijection `e₂ : L ≃ CellsOf (blockSum lam C)`. -/
noncomputable def blockProcPermTo {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    (L : Type) [Fintype L] [DecidableEq L]
    (e₁ : L ≃ CellsOf (blockSum (fun _ => α) B))
    (e₂ : L ≃ CellsOf (blockSum (fun _ => α) C)) :
    BlockProcesi hr (fun _ => α) B L e₁ →ₗ[ℂ] BlockProcesi hr (fun _ => α) C L e₂ :=
  let lam : Fin r → IntPartition := fun _ => α
  let hcells := blockCellsCast α σ B C hBC
  have hblock : blockSum lam C = blockSum lam B := hBC ▸ blockSum_map_const α σ B
  have hbasis_map : ∀ c : CellsOf (blockSum lam B),
      blockTautPermMap α σ B C hBC (blockTautAlgBasis hr lam B c) =
        blockTautAlgBasis hr lam C (hcells.symm c) := fun c => by
    have hc : (hcells.symm c).1 = c.1 := by
      dsimp only [hcells, blockCellsCast]
      have : ∀ (α₁ α₂ : IntPartition) (h : α₁ = α₂) (x : CellsOf α₂),
          ((Equiv.cast (congrArg CellsOf h)).symm x).1 = x.1 := by
        rintro α₁ _ rfl x; rfl
      exact this _ _ hblock c
    rw [blockTautAlgBasis, blockTautAlgBasis, tautAlgBasis_apply, tautAlgBasis_apply, hc]
    change blockTautPermMap α σ B C hBC
      (tautMk (BaseRing r) (gPoly lam B) (Polynomial.monomial c.1.1 (Polynomial.X ^ c.1.2))) = _
    rw [blockTautPermMap_mk, polyUVPermEquiv_apply, Polynomial.map_monomial]
    change tautMk (BaseRing r) (gPoly lam C)
      (Polynomial.monomial c.1.1 ((Polynomial.X ^ c.1.2).map (baseRingPermAction r σ).toRingHom)) = _
    rw [Polynomial.map_pow, Polynomial.map_X]; rfl
  have htp_alt : ∀ u : TensorPow (BaseRing r) (BlockTautAlg lam B) L,
      altMap (blockTautAlgBasis hr lam C) (e₁.trans hcells.symm)
        (tensorPowPermTo hr α σ B C hBC L u) =
      baseRingPermAction r σ (altMap (blockTautAlgBasis hr lam B) e₁ u) := by
    intro u
    let b1 := _root_.Basis.piTensorProduct (fun _ : L => blockTautAlgBasis hr lam B)
    conv_lhs => rw [← b1.sum_repr u, map_sum, map_sum]
    conv_rhs => rw [← b1.sum_repr u, map_sum, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [tensorPowPermTo_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul,
      _root_.Basis.piTensorProduct_apply, tensorPowPermTo_tprod]
    simp_rw [hbasis_map]
    congr 1
    rw [altMap_tprod, altMap_tprod]
    change Matrix.det _ = (baseRingPermAction r σ).toRingHom (Matrix.det _)
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Module.Basis.repr_self, Equiv.trans_apply]
    by_cases hfe : f i = e₁ j
    · rw [hfe, Finsupp.single_eq_same, Finsupp.single_eq_same, map_one]
    · have hne' : hcells.symm (f i) ≠ hcells.symm (e₁ j) := fun h => hfe (hcells.symm.injective h)
      rw [Finsupp.single_eq_of_ne (Ne.symm hne'), Finsupp.single_eq_of_ne (Ne.symm hfe), map_zero]
  have htp_surj : Function.Surjective (tensorPowPermTo hr α σ B C hBC L) := by
    intro v
    have hCB : C.map σ⁻¹.toEmbedding = B := hBC ▸ finset_map_perm_inv σ B
    refine ⟨tensorPowPermTo hr α σ⁻¹ C B hCB L v, ?_⟩
    induction v using PiTensorProduct.induction_on with
    | smul_tprod a y =>
      rw [tensorPowPermTo_smul, tensorPowPermTo_smul, ← baseRingPermAction_mul, mul_inv_cancel,
        baseRingPermAction_one, tensorPowPermTo_tprod, tensorPowPermTo_tprod]
      congr 2; funext l
      have hCC : C.map (σ * σ⁻¹).toEmbedding = C := by rw [mul_inv_cancel]; exact finset_map_perm_one C
      rw [← blockTautPermMap_mul α σ σ⁻¹ C B C hCB hBC hCC]
      have h1 : ∀ (τ : Equiv.Perm (Fin r)) (hτ : τ = 1) (hC : C.map τ.toEmbedding = C),
          blockTautPermMap α τ C C hC (y l) = y l := by
        rintro _ rfl hC; exact blockTautPermMap_one α C hC (y l)
      exact h1 (σ * σ⁻¹) (mul_inv_cancel σ) hCC
    | add v₁ v₂ hv₁ hv₂ => rw [map_add, map_add, hv₁, hv₂]
  let qMap : BlockProcesi hr lam B L e₁ →ₗ[ℂ]
      BlockProcesi hr lam C L (e₁.trans hcells.symm) :=
    { toFun := Quotient.lift
        (fun u => procesiMk (blockTautAlgBasis hr lam C) (e₁.trans hcells.symm)
          (tensorPowPermTo hr α σ B C hBC L u))
        (fun u₁ u₂ hrel => by
          have hsub : u₁ - u₂ ∈ altRadical (blockTautAlgBasis hr lam B) e₁ :=
            (Submodule.Quotient.eq (altRadical (blockTautAlgBasis hr lam B) e₁)).mp (Quotient.sound hrel)
          apply (Submodule.Quotient.eq _).mpr
          rw [← map_sub, mem_altRadical_iff]
          intro v
          obtain ⟨v', rfl⟩ := htp_surj v
          rw [← tensorPowPermTo_mul, htp_alt, (mem_altRadical_iff _ _ _).mp hsub v', map_zero])
      map_add' := fun x y => by
        obtain ⟨u₁, rfl⟩ := procesiMk_surjective (blockTautAlgBasis hr lam B) e₁ x
        obtain ⟨u₂, rfl⟩ := procesiMk_surjective (blockTautAlgBasis hr lam B) e₁ y
        change procesiMk (blockTautAlgBasis hr lam C) (e₁.trans hcells.symm)
            (tensorPowPermTo hr α σ B C hBC L (u₁ + u₂)) =
          procesiMk (blockTautAlgBasis hr lam C) (e₁.trans hcells.symm)
            (tensorPowPermTo hr α σ B C hBC L u₁) +
          procesiMk (blockTautAlgBasis hr lam C) (e₁.trans hcells.symm)
            (tensorPowPermTo hr α σ B C hBC L u₂)
        rw [map_add, map_add]
      map_smul' := fun c x => by
        obtain ⟨u, rfl⟩ := procesiMk_surjective (blockTautAlgBasis hr lam B) e₁ x
        change procesiMk (blockTautAlgBasis hr lam C) (e₁.trans hcells.symm)
            (tensorPowPermTo hr α σ B C hBC L (c • u)) =
          c • procesiMk (blockTautAlgBasis hr lam C) (e₁.trans hcells.symm)
            (tensorPowPermTo hr α σ B C hBC L u)
        rw [map_smul]
        exact LinearMap.map_smul_of_tower
          (procesiMk (blockTautAlgBasis hr lam C) (e₁.trans hcells.symm)).toLinearMap c _ }
  ((procesiRelabel (blockTautAlgBasis hr lam C) (e₁.trans hcells.symm) e₂
    (Equiv.refl L)).toAlgHom.toLinearMap.restrictScalars ℂ).comp qMap

lemma blockProcPermTo_mk_tprod {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    (L : Type) [Fintype L] [DecidableEq L]
    (e₁ : L ≃ CellsOf (blockSum (fun _ => α) B))
    (e₂ : L ≃ CellsOf (blockSum (fun _ => α) C))
    (x : L → BlockTautAlg (fun _ => α) B) :
    blockProcPermTo hr α σ B C hBC L e₁ e₂
        (procesiMk (blockTautAlgBasis hr (fun _ => α) B) e₁ (PiTensorProduct.tprod (BaseRing r) x)) =
      procesiMk (blockTautAlgBasis hr (fun _ => α) C) e₂
        (PiTensorProduct.tprod (BaseRing r) (fun l => blockTautPermMap α σ B C hBC (x l))) := by
  change procesiRelabel (blockTautAlgBasis hr (fun _ => α) C)
      (e₁.trans (blockCellsCast α σ B C hBC).symm) e₂ (Equiv.refl L)
    (procesiMk (blockTautAlgBasis hr (fun _ => α) C)
      (e₁.trans (blockCellsCast α σ B C hBC).symm)
      (tensorPowPermTo hr α σ B C hBC L (PiTensorProduct.tprod (BaseRing r) x))) = _
  rw [tensorPowPermTo_tprod, procesiRelabel_mk_tprod]
  rfl

lemma blockProcPermTo_smul {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    (L : Type) [Fintype L] [DecidableEq L]
    (e₁ : L ≃ CellsOf (blockSum (fun _ => α) B))
    (e₂ : L ≃ CellsOf (blockSum (fun _ => α) C))
    (a : BaseRing r) (x : BlockProcesi hr (fun _ => α) B L e₁) :
    blockProcPermTo hr α σ B C hBC L e₁ e₂ (a • x) =
      baseRingPermAction r σ a • blockProcPermTo hr α σ B C hBC L e₁ e₂ x := by
  obtain ⟨u, rfl⟩ := procesiMk_surjective (blockTautAlgBasis hr (fun _ => α) B) e₁ x
  change procesiRelabel (blockTautAlgBasis hr (fun _ => α) C)
      (e₁.trans (blockCellsCast α σ B C hBC).symm) e₂ (Equiv.refl L)
    (procesiMk (blockTautAlgBasis hr (fun _ => α) C)
      (e₁.trans (blockCellsCast α σ B C hBC).symm)
      (tensorPowPermTo hr α σ B C hBC L (a • u))) = _
  rw [tensorPowPermTo_smul, map_smul, map_smul]
  rfl

lemma blockProcPermTo_mem_piece {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    (L : Type) [Fintype L] [DecidableEq L]
    (e₁ : L ≃ CellsOf (blockSum (fun _ => α) B))
    (e₂ : L ≃ CellsOf (blockSum (fun _ => α) C)) {q t : ℕ}
    {x : BlockProcesi hr (fun _ => α) B L e₁}
    (hx : x ∈ (blockProcesiBigrading hr (fun _ => α) B e₁).piece q t) :
    blockProcPermTo hr α σ B C hBC L e₁ e₂ x ∈
      (blockProcesiBigrading hr (fun _ => α) C e₂).piece q t := by
  let lam : Fin r → IntPartition := fun _ => α
  have hblock : blockSum lam C = blockSum lam B := by
    rw [← hBC]; exact blockSum_map_const α σ B
  let hcells : CellsOf (blockSum lam C) ≃ CellsOf (blockSum lam B) :=
    Equiv.cast (congrArg CellsOf hblock)
  have hbasis_map : ∀ c : CellsOf (blockSum lam B),
      blockTautPermMap α σ B C hBC (blockTautAlgBasis hr lam B c) =
        blockTautAlgBasis hr lam C (hcells.symm c) := fun c => by
    have hc : (hcells.symm c).1 = c.1 := by
      dsimp only [hcells]
      have : ∀ (α₁ α₂ : IntPartition) (h : α₁ = α₂) (x : CellsOf α₂),
          ((Equiv.cast (congrArg CellsOf h)).symm x).1 = x.1 := by
        rintro α₁ _ rfl x; rfl
      exact this _ _ hblock c
    rw [blockTautAlgBasis, blockTautAlgBasis, tautAlgBasis_apply, tautAlgBasis_apply, hc]
    change blockTautPermMap α σ B C hBC
      (tautMk (BaseRing r) (gPoly lam B) (Polynomial.monomial c.1.1 (Polynomial.X ^ c.1.2))) = _
    rw [blockTautPermMap_mk, polyUVPermEquiv_apply, Polynomial.map_monomial]
    change tautMk (BaseRing r) (gPoly lam C)
      (Polynomial.monomial c.1.1 ((Polynomial.X ^ c.1.2).map (baseRingPermAction r σ).toRingHom)) = _
    rw [Polynomial.map_pow, Polynomial.map_X]; rfl
  rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
  have htp_mem : tensorPowPermTo hr α σ B C hBC L u ∈
      (blockTensorPowBigrading hr lam C L).piece q t := by
    intro g
    let b1 := _root_.Basis.piTensorProduct (fun _ : L => blockTautAlgBasis hr lam B)
    let b2 := _root_.Basis.piTensorProduct (fun _ : L => blockTautAlgBasis hr lam C)
    have hrepr : b2.repr (tensorPowPermTo hr α σ B C hBC L u) g =
        baseRingPermAction r σ (b1.repr u (fun l => hcells (g l))) := by
      conv_lhs => rw [← b1.sum_repr u, map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single (fun l => hcells (g l))]
      · rw [tensorPowPermTo_smul, _root_.Basis.piTensorProduct_apply, tensorPowPermTo_tprod]
        simp_rw [hbasis_map, Equiv.symm_apply_apply]
        rw [← _root_.Basis.piTensorProduct_apply (fun _ : L => blockTautAlgBasis hr lam C) g,
          map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro f _ hne
        rw [tensorPowPermTo_smul, _root_.Basis.piTensorProduct_apply, tensorPowPermTo_tprod]
        simp_rw [hbasis_map]
        rw [← _root_.Basis.piTensorProduct_apply (fun _ : L => blockTautAlgBasis hr lam C),
          map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne,
          smul_eq_mul, mul_zero]
        intro hfeq; apply hne; funext l
        simpa using (congrArg hcells (congrFun hfeq l)).symm
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hrepr]
    have hcells_val : ∀ l : L, (hcells (g l)).1 = (g l).1 := fun l => by
      dsimp only [hcells]
      have : ∀ (α₁ α₂ : IntPartition) (h : α₁ = α₂) (c : CellsOf α₁),
          (Equiv.cast (congrArg CellsOf h) c).1 = c.1 := by rintro α₁ _ rfl c; rfl
      exact this _ _ hblock (g l)
    have huf := hu (fun l => hcells (g l))
    simp_rw [hcells_val] at huf
    dsimp only at huf ⊢
    split_ifs at huf ⊢ with hcond
    · exact baseRingPermAction_mem_deg hr σ huf
    · rw [Submodule.mem_bot] at huf ⊢; rw [huf, map_zero]
  change procesiRelabel (blockTautAlgBasis hr lam C) (e₁.trans (blockCellsCast α σ B C hBC).symm)
      e₂ (Equiv.refl L)
    (procesiMk (blockTautAlgBasis hr lam C) (e₁.trans (blockCellsCast α σ B C hBC).symm)
      (tensorPowPermTo hr α σ B C hBC L u)) ∈ _
  exact procesiRelabel_mem_piece hr lam C _ e₂ (Equiv.refl L)
    (Submodule.mem_map.mpr ⟨tensorPowPermTo hr α σ B C hBC L u, htp_mem, rfl⟩)

/-- Canonical bijection on partition blocks induced by `permSetPart σ π = τ`. -/
def permBlockEquivTo {r : ℕ} (σ : Equiv.Perm (Fin r)) {π τ : SetPart r}
    (hπτ : permSetPart σ π = τ) : π.parts ≃ τ.parts where
  toFun B := ⟨B.1.map σ.toEmbedding, by rw [← hπτ]; exact Finset.mem_map.mpr ⟨B.1, B.2, rfl⟩⟩
  invFun C := ⟨C.1.map σ⁻¹.toEmbedding, by
    have hC : C.1 ∈ (permSetPart σ π).parts := hπτ ▸ C.2
    obtain ⟨B, hB, hBC⟩ := Finset.mem_map.mp hC
    have hBC' : B.map σ.toEmbedding = C.1 := hBC
    have heq : C.1.map σ⁻¹.toEmbedding = B := hBC' ▸ finset_map_perm_inv σ B
    rwa [heq]⟩
  left_inv B := Subtype.ext (finset_map_perm_inv σ B.1)
  right_inv C := Subtype.ext (finset_map_perm_inv_right σ C.1)

lemma permBlockEquivTo_symm_map {r : ℕ} (σ : Equiv.Perm (Fin r)) {π τ : SetPart r}
    (hπτ : permSetPart σ π = τ) (C : τ.parts) :
    ((permBlockEquivTo σ hπτ).symm C).1.map σ.toEmbedding = C.1 :=
  congrArg Subtype.val ((permBlockEquivTo σ hπτ).apply_symm_apply C)

/-- Canonical bijection on label allocations induced by `permSetPart σ π = τ`. -/
def permLabelAllocTo {r : ℕ} (α : IntPartition) (σ : Equiv.Perm (Fin r))
    {π τ : SetPart r} (hπτ : permSetPart σ π = τ) :
    LabelAlloc π (blockSize (fun _ => α)) (∑ _ : Fin r, α.size) ≃
    LabelAlloc τ (blockSize (fun _ => α)) (∑ _ : Fin r, α.size) where
  toFun L :=
    ⟨fun C => L.1 ((permBlockEquivTo σ hπτ).symm C),
     fun C => by
       rw [L.2.1 ((permBlockEquivTo σ hπτ).symm C)]
       unfold blockSize
       rw [← permBlockEquivTo_symm_map σ hπτ C, blockSum_map_const],
     fun C₁ C₂ hne => L.2.2.1 _ _ (fun h => hne ((permBlockEquivTo σ hπτ).symm.injective h)),
     Eq.trans (by
       ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
       exact ⟨fun ⟨C, hx⟩ => ⟨(permBlockEquivTo σ hπτ).symm C, hx⟩,
         fun ⟨B, hx⟩ => ⟨permBlockEquivTo σ hπτ B, by simpa using hx⟩⟩) L.2.2.2⟩
  invFun L :=
    ⟨fun B => L.1 (permBlockEquivTo σ hπτ B),
     fun B => by
       rw [L.2.1 (permBlockEquivTo σ hπτ B)]
       unfold blockSize
       change (blockSum (fun _ => α) (B.1.map σ.toEmbedding)).size = (blockSum (fun _ => α) B.1).size
       rw [blockSum_map_const],
     fun B₁ B₂ hne => L.2.2.1 _ _ (fun h => hne ((permBlockEquivTo σ hπτ).injective h)),
     Eq.trans (by
       ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
       exact ⟨fun ⟨B, hx⟩ => ⟨permBlockEquivTo σ hπτ B, hx⟩,
         fun ⟨C, hx⟩ => ⟨(permBlockEquivTo σ hπτ).symm C, by simpa using hx⟩⟩) L.2.2.2⟩
  left_inv L := Subtype.ext (funext fun B => by simp)
  right_inv L := Subtype.ext (funext fun C => by simp)

/-- Wrapper around `blockProcPermTo` accepting equal label finsets `hL : L₁ = L₂`. -/
noncomputable def blockProcPermToCast {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    {L₁ L₂ : Finset (Fin (∑ _ : Fin r, α.size))} (hL : L₁ = L₂)
    (e₁ : L₁ ≃ CellsOf (blockSum (fun _ => α) B))
    (e₂ : L₂ ≃ CellsOf (blockSum (fun _ => α) C)) :
    BlockProcesi hr (fun _ => α) B L₁ e₁ →ₗ[ℂ] BlockProcesi hr (fun _ => α) C L₂ e₂ :=
  hL ▸ blockProcPermTo hr α σ B C hBC L₁ e₁ (hL ▸ e₂)

lemma blockProcPermToCast_mk_tprod {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    {L₁ L₂ : Finset (Fin (∑ _ : Fin r, α.size))} (hL : L₁ = L₂)
    (e₁ : L₁ ≃ CellsOf (blockSum (fun _ => α) B))
    (e₂ : L₂ ≃ CellsOf (blockSum (fun _ => α) C))
    (x : L₁ → BlockTautAlg (fun _ => α) B) :
    blockProcPermToCast hr α σ B C hBC hL e₁ e₂
        (procesiMk (blockTautAlgBasis hr (fun _ => α) B) e₁ (PiTensorProduct.tprod (BaseRing r) x)) =
      procesiMk (blockTautAlgBasis hr (fun _ => α) C) e₂
        (PiTensorProduct.tprod (BaseRing r) (fun l : L₂ =>
          blockTautPermMap α σ B C hBC (x ⟨l.1, hL ▸ l.2⟩))) := by
  subst hL
  exact blockProcPermTo_mk_tprod hr α σ B C hBC L₁ e₁ e₂ x

lemma blockProcPermToCast_smul {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    {L₁ L₂ : Finset (Fin (∑ _ : Fin r, α.size))} (hL : L₁ = L₂)
    (e₁ : L₁ ≃ CellsOf (blockSum (fun _ => α) B))
    (e₂ : L₂ ≃ CellsOf (blockSum (fun _ => α) C))
    (a : BaseRing r) (x : BlockProcesi hr (fun _ => α) B L₁ e₁) :
    blockProcPermToCast hr α σ B C hBC hL e₁ e₂ (a • x) =
      baseRingPermAction r σ a • blockProcPermToCast hr α σ B C hBC hL e₁ e₂ x := by
  subst hL
  exact blockProcPermTo_smul hr α σ B C hBC L₁ e₁ e₂ a x

lemma blockProcPermToCast_mem_piece {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) (B C : Finset (Fin r)) (hBC : B.map σ.toEmbedding = C)
    {L₁ L₂ : Finset (Fin (∑ _ : Fin r, α.size))} (hL : L₁ = L₂)
    (e₁ : L₁ ≃ CellsOf (blockSum (fun _ => α) B))
    (e₂ : L₂ ≃ CellsOf (blockSum (fun _ => α) C)) {q t : ℕ}
    {x : BlockProcesi hr (fun _ => α) B L₁ e₁}
    (hx : x ∈ (blockProcesiBigrading hr (fun _ => α) B e₁).piece q t) :
    blockProcPermToCast hr α σ B C hBC hL e₁ e₂ x ∈
      (blockProcesiBigrading hr (fun _ => α) C e₂).piece q t := by
  subst hL
  exact blockProcPermTo_mem_piece hr α σ B C hBC L₁ e₁ e₂ hx

/-- Fiberwise `S_r`-action on a single label-allocation summand of `PartAlg`. -/
private noncomputable def partAlgSrActionFiber {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ)
    (L : LabelAlloc τ (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) :
    (⨂[BaseRing r] B : π.parts,
      BlockProcesi hr (fun _ => α) B.1 (((permLabelAllocTo α σ hπτ).symm L).1 B)
        ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L) B).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) B.1)))) →ₗ[ℂ]
    (⨂[BaseRing r] C : τ.parts,
      BlockProcesi hr (fun _ => α) C.1 (L.1 C)
        ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) C.1)))) :=
  piTensorSemilinearMap (baseRingPermAction r σ) (permBlockEquivTo σ hπτ)
    (fun C : τ.parts => fun x =>
      blockProcPermToCast hr α σ ((permBlockEquivTo σ hπτ).symm C).1 C.1
        (permBlockEquivTo_symm_map σ hπτ C)
        (congrArg L.1 ((permBlockEquivTo σ hπτ).apply_symm_apply C))
        ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L)
          ((permBlockEquivTo σ hπτ).symm C)).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) ((permBlockEquivTo σ hπτ).symm C).1)))
        ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) C.1))) x)
    (fun C x y => (blockProcPermToCast hr α σ _ C.1 _ _ _ _).map_add x y)
    (fun C a x => blockProcPermToCast_smul hr α σ _ C.1 _ _ _ _ a x)

private lemma partAlgSrActionFiber_smul {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ)
    (L : LabelAlloc τ (blockSize (fun _ => α)) (∑ _ : Fin r, α.size))
    (a : BaseRing r) (z) :
    partAlgSrActionFiber hr α σ hπτ L (a • z) =
      baseRingPermAction r σ a • partAlgSrActionFiber hr α σ hπτ L z :=
  piTensorSemilinearMap_smul _ _ _ _ _ a z

private lemma partAlgSrActionFiber_tprod {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ)
    (L : LabelAlloc τ (blockSize (fun _ => α)) (∑ _ : Fin r, α.size))
    (x : ∀ B : π.parts, ((permLabelAllocTo α σ hπτ).symm L).1 B → BlockTautAlg (fun _ => α) B.1) :
    partAlgSrActionFiber hr α σ hπτ L
        (PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
          procesiMk (blockTautAlgBasis hr (fun _ => α) B.1)
            ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L) B).symm.trans
              (cellsEquivFin (blockSum (fun _ => α) B.1)))
            (PiTensorProduct.tprod (BaseRing r) (x B)))) =
      PiTensorProduct.tprod (BaseRing r) (fun C : τ.parts =>
        procesiMk (blockTautAlgBasis hr (fun _ => α) C.1)
          ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
            (cellsEquivFin (blockSum (fun _ => α) C.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l : L.1 C =>
            blockTautPermMap α σ ((permBlockEquivTo σ hπτ).symm C).1 C.1
              (permBlockEquivTo_symm_map σ hπτ C)
              (x ((permBlockEquivTo σ hπτ).symm C)
                ⟨l.1, (congrArg (fun S => l.1 ∈ S)
                  (congrArg L.1 ((permBlockEquivTo σ hπτ).apply_symm_apply C)).symm).mp l.2⟩)))) := by
  refine (piTensorSemilinearMap_tprod _ _ _ _ _ _).trans ?_
  congr 1; funext C
  exact blockProcPermToCast_mk_tprod hr α σ _ C.1 _ _ _ _ (x ((permBlockEquivTo σ hπτ).symm C))

private noncomputable def bigradedSpan {r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module (BaseRing r) (M i)]
    (pM : ∀ i, ℕ → ℕ → M i → Prop) (q t : ℕ) :
    Submodule ℂ (⨂[BaseRing r] i : I, M i) :=
  Submodule.span ℂ {u : ⨂[BaseRing r] i : I, M i |
    ∃ (qI tI : I → ℕ), (∑ i, qI i) = q ∧ (∑ i, tI i) = t ∧
    ∃ w : ∀ i, M i, (∀ i, pM i (qI i) (tI i) (w i)) ∧
    u = PiTensorProduct.tprod (BaseRing r) w}

private lemma piTensorSemilinearMap_mem_bigradedSpan {r : ℕ}
    (e : BaseRing r ≃ₐ[ℂ] BaseRing r)
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (p : I ≃ J)
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module (BaseRing r) (M i)]
    [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ (BaseRing r) (M i)]
    {N : J → Type*} [∀ j, AddCommMonoid (N j)] [∀ j, Module (BaseRing r) (N j)]
    [∀ j, Module ℂ (N j)] [∀ j, IsScalarTower ℂ (BaseRing r) (N j)]
    (pM : ∀ i, ℕ → ℕ → M i → Prop) (pN : ∀ j, ℕ → ℕ → N j → Prop)
    (f : ∀ j : J, M (p.symm j) → N j)
    (hf_add : ∀ j x y, f j (x + y) = f j x + f j y)
    (hsmul : ∀ j a x, f j (a • x) = e a • f j x)
    (hf_piece : ∀ j q t {x}, pM (p.symm j) q t x → pN j q t (f j x))
    {q t : ℕ} {z : ⨂[BaseRing r] i : I, M i}
    (hz : z ∈ bigradedSpan M pM q t) :
    piTensorSemilinearMap e p f hf_add hsmul z ∈ bigradedSpan N pN q t := by
  refine Submodule.span_induction
    (p := fun u _ => piTensorSemilinearMap e p f hf_add hsmul u ∈ bigradedSpan N pN q t)
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha)
    hz
  rintro _ ⟨qI, tI, hqI, htI, w, hw, rfl⟩
  rw [piTensorSemilinearMap_tprod]
  refine Submodule.subset_span ⟨fun j => qI (p.symm j), fun j => tI (p.symm j), ?_, ?_, _, fun j => ?_, rfl⟩
  · rw [Equiv.sum_comp p.symm]; exact hqI
  · rw [Equiv.sum_comp p.symm]; exact htI
  · exact hf_piece j _ _ (hw (p.symm j))

private lemma partAlgSrActionFiber_mem_piece {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ)
    (L : LabelAlloc τ (blockSize (fun _ => α)) (∑ _ : Fin r, α.size))
    {q t : ℕ}
    {z : ⨂[BaseRing r] B : π.parts,
      BlockProcesi hr (fun _ => α) B.1 (((permLabelAllocTo α σ hπτ).symm L).1 B)
        ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L) B).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) B.1)))}
    (hz : z ∈ bigradedSpan
      (fun B : π.parts => BlockProcesi hr (fun _ => α) B.1 (((permLabelAllocTo α σ hπτ).symm L).1 B)
        ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L) B).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) B.1))))
      (fun B q' t' x => x ∈ (blockProcesiBigrading hr (fun _ => α) B.1
        ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L) B).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) B.1)))).piece q' t') q t) :
    partAlgSrActionFiber hr α σ hπτ L z ∈ bigradedSpan
      (fun C : τ.parts => BlockProcesi hr (fun _ => α) C.1 (L.1 C)
        ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) C.1))))
      (fun C q' t' x => x ∈ (blockProcesiBigrading hr (fun _ => α) C.1
        ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) C.1)))).piece q' t') q t := by
  unfold partAlgSrActionFiber
  exact @piTensorSemilinearMap_mem_bigradedSpan r (baseRingPermAction r σ)
    π.parts τ.parts _ _ _ _ (permBlockEquivTo σ hπτ)
    (fun B : π.parts => BlockProcesi hr (fun _ => α) B.1 (((permLabelAllocTo α σ hπτ).symm L).1 B)
      ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L) B).symm.trans
        (cellsEquivFin (blockSum (fun _ => α) B.1))))
    (fun _ => Submodule.Quotient.addCommMonoid _) (fun _ => Algebra.toModule)
    (fun _ => Algebra.toModule) (fun _ => inferInstance)
    (fun C : τ.parts => BlockProcesi hr (fun _ => α) C.1 (L.1 C)
      ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
        (cellsEquivFin (blockSum (fun _ => α) C.1))))
    (fun _ => Submodule.Quotient.addCommMonoid _) (fun _ => Algebra.toModule)
    (fun _ => Algebra.toModule) (fun _ => inferInstance)
    (fun B q' t' x => x ∈ (blockProcesiBigrading hr (fun _ => α) B.1
      ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L) B).symm.trans
        (cellsEquivFin (blockSum (fun _ => α) B.1)))).piece q' t')
    (fun C q' t' x => x ∈ (blockProcesiBigrading hr (fun _ => α) C.1
      ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
        (cellsEquivFin (blockSum (fun _ => α) C.1)))).piece q' t')
    (fun C : τ.parts => fun x =>
      blockProcPermToCast hr α σ ((permBlockEquivTo σ hπτ).symm C).1 C.1
        (permBlockEquivTo_symm_map σ hπτ C)
        (congrArg L.1 ((permBlockEquivTo σ hπτ).apply_symm_apply C))
        ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L)
          ((permBlockEquivTo σ hπτ).symm C)).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) ((permBlockEquivTo σ hπτ).symm C).1)))
        ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
          (cellsEquivFin (blockSum (fun _ => α) C.1))) x)
    (fun C x y => (blockProcPermToCast hr α σ _ C.1 _ _ _ _).map_add x y)
    (fun C a x => blockProcPermToCast_smul hr α σ _ C.1 _ _ _ _ a x)
    (fun C _ _ _ hx => blockProcPermToCast_mem_piece hr α σ _ C.1 _ _ _ _ hx) q t z hz

attribute [irreducible] partAlgSrActionFiber

/-- **Canonical geometric `S_r`-action on `PartAlg hr (fun _ => α)`** permuting `z_1, …, z_r` via
`baseRingPermAction r σ` and partition blocks via `permSetPart σ π = τ`. -/
noncomputable def partAlgSrActionTo {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ) :
    PartAlg hr (fun _ => α) π →ₗ[ℂ] PartAlg hr (fun _ => α) τ where
  toFun f L := partAlgSrActionFiber hr α σ hπτ L (f ((permLabelAllocTo α σ hπτ).symm L))
  map_add' f₁ f₂ := funext fun L => (partAlgSrActionFiber hr α σ hπτ L).map_add (f₁ _) (f₂ _)
  map_smul' c f := funext fun L => (partAlgSrActionFiber hr α σ hπτ L).map_smul c (f _)

lemma partAlgSrActionTo_smul {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ)
    (a : BaseRing r) (f : PartAlg hr (fun _ => α) π) :
    partAlgSrActionTo hr α σ hπτ (a • f) =
      baseRingPermAction r σ a • partAlgSrActionTo hr α σ hπτ f :=
  funext fun L => partAlgSrActionFiber_smul hr α σ hπτ L a (f ((permLabelAllocTo α σ hπτ).symm L))

lemma partAlgSrActionTo_apply_tprod {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ)
    (f : PartAlg hr (fun _ => α) π)
    (L : LabelAlloc τ (blockSize (fun _ => α)) (∑ _ : Fin r, α.size))
    (x : ∀ B : π.parts, ((permLabelAllocTo α σ hπτ).symm L).1 B → BlockTautAlg (fun _ => α) B.1)
    (hfL : f ((permLabelAllocTo α σ hπτ).symm L) =
      PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
        procesiMk (blockTautAlgBasis hr (fun _ => α) B.1)
          ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L) B).symm.trans
            (cellsEquivFin (blockSum (fun _ => α) B.1)))
          (PiTensorProduct.tprod (BaseRing r) (x B)))) :
    partAlgSrActionTo hr α σ hπτ f L =
      PiTensorProduct.tprod (BaseRing r) (fun C : τ.parts =>
        procesiMk (blockTautAlgBasis hr (fun _ => α) C.1)
          ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
            (cellsEquivFin (blockSum (fun _ => α) C.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l : L.1 C =>
            blockTautPermMap α σ ((permBlockEquivTo σ hπτ).symm C).1 C.1
              (permBlockEquivTo_symm_map σ hπτ C)
              (x ((permBlockEquivTo σ hπτ).symm C)
                ⟨l.1, (congrArg (fun S => l.1 ∈ S)
                  (congrArg L.1 ((permBlockEquivTo σ hπτ).apply_symm_apply C)).symm).mp l.2⟩)))) := by
  change partAlgSrActionFiber hr α σ hπτ L (f ((permLabelAllocTo α σ hπτ).symm L)) = _
  rw [hfL]
  exact partAlgSrActionFiber_tprod hr α σ hπτ L x

private noncomputable def piSingle {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, Zero (M i)] (i₀ : ι) (z : M i₀) : ∀ i, M i :=
  fun i => if h : i = i₀ then h ▸ z else 0

private lemma piSingle_self {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, Zero (M i)] (i₀ : ι) (z : M i₀) :
    piSingle M i₀ z i₀ = z := by
  simp [piSingle]

private lemma piSingle_add {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, Zero (M i)] [∀ i, Add (M i)] (h0 : ∀ i, (0 : M i) + 0 = 0)
    (i₀ : ι) (z₁ z₂ : M i₀) :
    piSingle M i₀ (z₁ + z₂) = piSingle M i₀ z₁ + piSingle M i₀ z₂ := by
  funext i; simp only [Pi.add_apply, piSingle]; split_ifs with h
  · subst h; rfl
  · exact (h0 i).symm

private lemma piSingle_smul {R ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, Zero (M i)] [∀ i, SMul R (M i)] (h0 : ∀ i (a : R), a • (0 : M i) = 0)
    (i₀ : ι) (a : R) (z : M i₀) :
    piSingle M i₀ (a • z) = a • piSingle M i₀ z := by
  funext i; simp only [Pi.smul_apply, piSingle]; split_ifs with h
  · subst h; rfl
  · exact (h0 i a).symm

private lemma piTensor_zero_add {R I : Type*} [CommRing R]
    {A : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (P : ∀ i, Ideal (A i)) :
    (0 : ⨂[R] i, A i ⧸ P i) + 0 = 0 :=
  add_zero 0

private lemma piTensor_smul_zero {R I : Type*} [CommRing R]
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (a : R) :
    a • (0 : ⨂[R] i, M i) = 0 :=
  smul_zero a

attribute [irreducible] piSingle

private noncomputable def partAlgSingle {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : SetPart r) (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (z : ⨂[BaseRing r] B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :
    PartAlg hr lam π :=
  piSingle (fun M : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) =>
    ⨂[BaseRing r] B : π.parts, BlockProcesi hr lam B.1 (M.1 B)
      ((allocBlockEquiv lam π M B).symm.trans (cellsEquivFin (blockSum lam B.1)))) L z

private lemma partAlgSingle_self {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : SetPart r) (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (z) :
    partAlgSingle hr lam π L z L = z := by
  unfold partAlgSingle; apply piSingle_self

private lemma partAlgSingle_add {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : SetPart r) (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (z₁ z₂) :
    partAlgSingle hr lam π L (z₁ + z₂) =
      partAlgSingle hr lam π L z₁ + partAlgSingle hr lam π L z₂ := by
  unfold partAlgSingle; apply piSingle_add; intro _; exact piTensor_zero_add _

private lemma partAlgSingle_smul {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : SetPart r) (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (a : BaseRing r) (z) :
    partAlgSingle hr lam π L (a • z) = a • partAlgSingle hr lam π L z := by
  unfold partAlgSingle; apply piSingle_smul; intro _ b; exact piTensor_smul_zero b

attribute [irreducible] partAlgSingle

private lemma piTensorQ_linMap_add {R I J : Type*} [CommRing R] [Algebra ℂ R]
    {A : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (P : ∀ i, Ideal (A i))
    {B : J → Type*} [∀ j, CommRing (B j)] [∀ j, Algebra R (B j)] (Q : ∀ j, Ideal (B j))
    (f : (⨂[R] i, A i ⧸ P i) →ₗ[ℂ] (⨂[R] j, B j ⧸ Q j))
    (x y : ⨂[R] i, A i ⧸ P i) :
    f (x + y) = f x + f y :=
  f.map_add x y

private lemma partAlgSrActionTo_add {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ)
    (f₁ f₂ : PartAlg hr (fun _ => α) π) :
    partAlgSrActionTo hr α σ hπτ (f₁ + f₂) =
      partAlgSrActionTo hr α σ hπτ f₁ + partAlgSrActionTo hr α σ hπτ f₂ :=
  funext fun L => piTensorQ_linMap_add
    (fun B : π.parts => altRadical (blockTautAlgBasis hr (fun _ => α) B.1)
      ((allocBlockEquiv (fun _ => α) π ((permLabelAllocTo α σ hπτ).symm L) B).symm.trans
        (cellsEquivFin (blockSum (fun _ => α) B.1))))
    (fun C : τ.parts => altRadical (blockTautAlgBasis hr (fun _ => α) C.1)
      ((allocBlockEquiv (fun _ => α) τ L C).symm.trans
        (cellsEquivFin (blockSum (fun _ => α) C.1))))
    (partAlgSrActionFiber hr α σ hπτ L) (f₁ _) (f₂ _)

private lemma procesiMk_add {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x y : TensorPow S B L) :
    procesiMk b e (@HAdd.hAdd _ _ _ (@instHAdd _ (@PiTensorProduct.instAddCommMonoid L S _ (fun _ => B) _ _).toAdd) x y) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (Submodule.Quotient.addCommMonoid (altRadical b e)).toAdd)
        (procesiMk b e x) (procesiMk b e y) :=
  map_add (procesiMk b e) x y

private lemma procesiMk_smul {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (a : S) (x : TensorPow S B L) :
    procesiMk b e (@HSMul.hSMul S _ _ (@instHSMul S _ (@PiTensorProduct.instModule L S _ (fun _ => B) _ _).toSMul) a x) =
      @HSMul.hSMul S _ _ (@instHSMul S _ (Algebra.toModule (R := S) (A := ProcesiQuot S B L b e)).toSMul) a
        (procesiMk b e x) :=
  map_smul (procesiMk b e) a x

private lemma partAlgIncl_add {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    {π τ : SetPart r} (hle : π ≤ τ) (f₁ f₂ : PartAlg hr lam τ) :
    partAlgIncl H hr lam hle (f₁ + f₂) =
      partAlgIncl H hr lam hle f₁ + partAlgIncl H hr lam hle f₂ :=
  (partAlgIncl H hr lam hle).map_add f₁ f₂

private lemma partAlgIncl_smul {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    {π τ : SetPart r} (hle : π ≤ τ) (a : BaseRing r) (f : PartAlg hr lam τ) :
    partAlgIncl H hr lam hle (a • f) = a • partAlgIncl H hr lam hle f :=
  map_smul (partAlgIncl H hr lam hle) a f

private lemma partAlgPerm_add {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : SetPart r) (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (f₁ f₂ : PartAlg hr lam π) :
    partAlgPerm hr lam π g (f₁ + f₂) =
      partAlgPerm hr lam π g f₁ + partAlgPerm hr lam π g f₂ :=
  (partAlgPerm hr lam π g).map_add f₁ f₂

private lemma partAlgPerm_smul_R {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : SetPart r) (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (a : BaseRing r) (f : PartAlg hr lam π) :
    partAlgPerm hr lam π g (a • f) = a • partAlgPerm hr lam π g f :=
  map_smul (partAlgPerm hr lam π g) a f

private lemma piTensor_ext_of_surj {R I : Type*} [CommRing R] [Algebra ℂ R]
    [Fintype I] [DecidableEq I]
    {L : I → Type*} [∀ i, DecidableEq (L i)]
    {A : I → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (gen : ∀ i, (⨂[R] _ : L i, A i) → M i)
    (hgen_add : ∀ i x y, gen i (x + y) = gen i x + gen i y)
    (hgen_smul : ∀ i (a : R) x, gen i (a • x) = a • gen i x)
    (hgen_surj : ∀ i, Function.Surjective (gen i))
    {W : Type*} [Add W] [SMul R W]
    (e : R ≃ₐ[ℂ] R)
    (F G : (⨂[R] i : I, M i) → W)
    (hFa : ∀ x y, F (x + y) = F x + F y) (hGa : ∀ x y, G (x + y) = G x + G y)
    (hFs : ∀ a z, F (a • z) = e a • F z) (hGs : ∀ a z, G (a • z) = e a • G z)
    (h : ∀ x : ∀ i : I, L i → A i,
      F (PiTensorProduct.tprod R (fun i => gen i (PiTensorProduct.tprod R (x i)))) =
      G (PiTensorProduct.tprod R (fun i => gen i (PiTensorProduct.tprod R (x i)))))
    (z : ⨂[R] i : I, M i) :
    F z = G z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a w =>
    rw [hFs, hGs]; congr 1
    have hind : ∀ (U : Finset I) (w : ∀ i, M i),
        (∀ i ∉ U, ∃ x : L i → A i, w i = gen i (PiTensorProduct.tprod R x)) →
        F (PiTensorProduct.tprod R w) = G (PiTensorProduct.tprod R w) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro w hw
        choose x hx using fun i => hw i (Finset.notMem_empty i)
        rw [show w = fun i => gen i (PiTensorProduct.tprod R (x i)) from funext hx]
        exact h x
      | insert i s hi ih =>
        intro w hw
        rw [← Function.update_eq_self i w]
        obtain ⟨t, ht⟩ := hgen_surj i (w i)
        rw [← ht]
        clear ht
        induction t using PiTensorProduct.induction_on with
        | smul_tprod c xi =>
          rw [hgen_smul, MultilinearMap.map_update_smul, hFs, hGs]
          congr 1
          refine ih (Function.update w i (gen i (PiTensorProduct.tprod R xi))) fun j hj => ?_
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]; exact ⟨xi, rfl⟩
          · rw [Function.update_of_ne hji]
            exact hw j (fun hm => (Finset.mem_insert.mp hm).elim hji hj)
        | add t₁ t₂ ht₁ ht₂ =>
          rw [hgen_add, MultilinearMap.map_update_add, hFa, hGa, ht₁, ht₂]
    exact hind Finset.univ w (fun i h => absurd (Finset.mem_univ i) h)
  | add z₁ z₂ hz₁ hz₂ => rw [hFa, hGa, hz₁, hz₂]

/-- Induction principle on `⨂_B BlockProcesi B (L B)` reducing equality of `R`-semilinear
maps to pure tensors `tprod B (procesiMk (tprod x_B))`. -/
private lemma partAlg_comp_eq_of_tprod {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : SetPart r) (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    {W : Type*} [Add W] [SMul (BaseRing r) W]
    (e : BaseRing r ≃ₐ[ℂ] BaseRing r)
    (F G : (⨂[BaseRing r] B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) → W)
    (hFa : ∀ x y, F (x + y) = F x + F y) (hGa : ∀ x y, G (x + y) = G x + G y)
    (hFs : ∀ a z, F (a • z) = e a • F z) (hGs : ∀ a z, G (a • z) = e a • G z)
    (h : ∀ x : ∀ B : π.parts, L.1 B → BlockTautAlg lam B.1,
      F (PiTensorProduct.tprod (BaseRing r) (fun B =>
          procesiMk (blockTautAlgBasis hr lam B.1)
            ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
            (PiTensorProduct.tprod (BaseRing r) (x B)))) =
      G (PiTensorProduct.tprod (BaseRing r) (fun B =>
          procesiMk (blockTautAlgBasis hr lam B.1)
            ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
            (PiTensorProduct.tprod (BaseRing r) (x B)))))
    (z : ⨂[BaseRing r] B : π.parts, BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))) :
    F z = G z :=
  @piTensor_ext_of_surj (BaseRing r) π.parts _ _ _ _
    (fun B => L.1 B) _ (fun B => BlockTautAlg lam B.1) _ _
    (fun B => BlockProcesi hr lam B.1 (L.1 B)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    (fun _ => Submodule.Quotient.addCommMonoid _)
    (fun _ => Algebra.toModule)
    (fun B u => procesiMk (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))) u)
    (fun B x y => procesiMk_add (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))) x y)
    (fun B a x => procesiMk_smul (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))) a x)
    (fun B => procesiMk_surjective (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))))
    W _ _ e F G hFa hGa hFs hGs h z

lemma partAlgSrActionTo_one {r : ℕ} (hr : 1 ≤ r) (α : IntPartition) (π : SetPart r)
    (hπ : permSetPart 1 π = π) (f : PartAlg hr (fun _ => α) π) :
    partAlgSrActionTo hr α 1 hπ f = f := by
  funext L
  have hL : (permLabelAllocTo α 1 hπ).symm L = L :=
    Subtype.ext (funext fun B =>
      congrArg L.1 (Subtype.ext (finset_map_perm_one B.1)))
  let F := fun z => partAlgSrActionTo hr α 1 hπ (partAlgSingle hr (fun _ => α) π L z) L
  have hF_eval : F (f L) = partAlgSrActionTo hr α 1 hπ f L := by
    change partAlgSrActionFiber hr α 1 hπ L
        (partAlgSingle hr (fun _ => α) π L (f L) ((permLabelAllocTo α 1 hπ).symm L)) =
      partAlgSrActionFiber hr α 1 hπ L (f ((permLabelAllocTo α 1 hπ).symm L))
    congr 1; rw [hL, partAlgSingle_self]
  rw [← hF_eval]
  refine partAlg_comp_eq_of_tprod hr (fun _ => α) π L (AlgEquiv.refl) F id
    (fun z₁ z₂ => by
      change partAlgSrActionTo hr α 1 hπ (partAlgSingle hr (fun _ => α) π L (z₁ + z₂)) L = _
      rw [partAlgSingle_add, partAlgSrActionTo_add]; rfl)
    (fun _ _ => rfl)
    (fun a z => by
      change partAlgSrActionTo hr α 1 hπ (partAlgSingle hr (fun _ => α) π L (a • z)) L = a • _
      rw [partAlgSingle_smul, partAlgSrActionTo_smul, baseRingPermAction_one]; rfl)
    (fun _ _ => rfl) (fun x => ?_) (f L)
  have hf_eq : partAlgSingle hr (fun _ => α) π L (PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
      procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _ (PiTensorProduct.tprod (BaseRing r) (x B))))
      ((permLabelAllocTo α 1 hπ).symm L) =
      PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
        procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _
          (PiTensorProduct.tprod (BaseRing r) (fun l => x B (hL ▸ l)))) := by
    have haux : ∀ (L' : LabelAlloc π (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hL' : L' = L),
        partAlgSingle hr (fun _ => α) π L (PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
          procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _ (PiTensorProduct.tprod (BaseRing r) (x B)))) L' =
        PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
          procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _
            (PiTensorProduct.tprod (BaseRing r) (fun l => x B (hL' ▸ l)))) := by
      rintro L' rfl; exact partAlgSingle_self hr (fun _ => α) π L' _
    exact haux _ hL
  change partAlgSrActionTo hr α 1 hπ _ L = _
  rw [partAlgSrActionTo_apply_tprod hr α 1 hπ _ L (fun B l => x B (hL ▸ l)) hf_eq]
  congr 1; funext C
  have hC : (permBlockEquivTo 1 hπ).symm C = C :=
    Subtype.ext (by ext i; simp [permBlockEquivTo]; rfl)
  have htr : ∀ (B : π.parts) (hBC : B = C) (hmap : B.1.map (1 : Equiv.Perm (Fin r)).toEmbedding = C.1)
      (L₀ : LabelAlloc π (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hL₀ : L₀ = L)
      (hl : ∀ l : L.1 C, l.1 ∈ L₀.1 B),
      (fun l : L.1 C => blockTautPermMap α 1 B.1 C.1 hmap (x B (hL₀ ▸ (⟨l.1, hl l⟩ : L₀.1 B)))) =
      x C := by
    rintro B rfl hmap L₀ rfl hl
    funext l
    exact blockTautPermMap_one α B.1 hmap (x B l)
  congr 2
  exact htr _ hC _ ((permLabelAllocTo α 1 hπ).symm L) hL _

lemma partAlgSrActionTo_mul {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ₁ σ₂ : Equiv.Perm (Fin r)) {π τ ρ : SetPart r}
    (h1 : permSetPart σ₂ π = τ) (h2 : permSetPart σ₁ τ = ρ) (h3 : permSetPart (σ₁ * σ₂) π = ρ)
    (f : PartAlg hr (fun _ => α) π) :
    partAlgSrActionTo hr α (σ₁ * σ₂) h3 f =
      partAlgSrActionTo hr α σ₁ h2 (partAlgSrActionTo hr α σ₂ h1 f) := by
  funext L
  let Lτ := (permLabelAllocTo α σ₁ h2).symm L
  let Lπ := (permLabelAllocTo α σ₂ h1).symm Lτ
  have hLπ : (permLabelAllocTo α (σ₁ * σ₂) h3).symm L = Lπ :=
    Subtype.ext (funext fun B =>
      congrArg L.1 (Subtype.ext (by ext i; simp [permBlockEquivTo]; rfl)))
  let evalF := fun z => partAlgSrActionTo hr α (σ₁ * σ₂) h3 (partAlgSingle hr (fun _ => α) π Lπ z) L
  let evalG := fun z => partAlgSrActionTo hr α σ₁ h2
    (partAlgSrActionTo hr α σ₂ h1 (partAlgSingle hr (fun _ => α) π Lπ z)) L
  have hF_eq : evalF (f Lπ) = partAlgSrActionTo hr α (σ₁ * σ₂) h3 f L := by
    change partAlgSrActionFiber hr α (σ₁ * σ₂) h3 L
        (partAlgSingle hr (fun _ => α) π Lπ (f Lπ) ((permLabelAllocTo α (σ₁ * σ₂) h3).symm L)) =
      partAlgSrActionFiber hr α (σ₁ * σ₂) h3 L (f ((permLabelAllocTo α (σ₁ * σ₂) h3).symm L))
    congr 1; rw [hLπ, partAlgSingle_self]
  have hG_eq : evalG (f Lπ) = partAlgSrActionTo hr α σ₁ h2 (partAlgSrActionTo hr α σ₂ h1 f) L := by
    change partAlgSrActionFiber hr α σ₁ h2 L
        (partAlgSrActionFiber hr α σ₂ h1 Lτ (partAlgSingle hr (fun _ => α) π Lπ (f Lπ) Lπ)) =
      partAlgSrActionFiber hr α σ₁ h2 L (partAlgSrActionFiber hr α σ₂ h1 Lτ (f Lπ))
    rw [partAlgSingle_self]
  rw [← hF_eq, ← hG_eq]
  refine partAlg_comp_eq_of_tprod hr (fun _ => α) π Lπ (baseRingPermAction r (σ₁ * σ₂)) evalF evalG
    (fun z₁ z₂ => congrFun
      ((congrArg (partAlgSrActionTo hr α (σ₁ * σ₂) h3)
          (partAlgSingle_add hr (fun _ => α) π Lπ z₁ z₂)).trans
        (partAlgSrActionTo_add hr α (σ₁ * σ₂) h3 _ _)) L)
    (fun z₁ z₂ => congrFun
      ((congrArg (partAlgSrActionTo hr α σ₁ h2)
          ((congrArg (partAlgSrActionTo hr α σ₂ h1)
              (partAlgSingle_add hr (fun _ => α) π Lπ z₁ z₂)).trans
            (partAlgSrActionTo_add hr α σ₂ h1 _ _))).trans
        (partAlgSrActionTo_add hr α σ₁ h2 _ _)) L)
    (fun a z => congrFun
      ((congrArg (partAlgSrActionTo hr α (σ₁ * σ₂) h3)
          (partAlgSingle_smul hr (fun _ => α) π Lπ a z)).trans
        (partAlgSrActionTo_smul hr α (σ₁ * σ₂) h3 a _)) L)
    (fun a z => congrFun
      (((congrArg (partAlgSrActionTo hr α σ₁ h2)
            ((congrArg (partAlgSrActionTo hr α σ₂ h1)
                (partAlgSingle_smul hr (fun _ => α) π Lπ a z)).trans
              (partAlgSrActionTo_smul hr α σ₂ h1 a _))).trans
          (partAlgSrActionTo_smul hr α σ₁ h2 (baseRingPermAction r σ₂ a) _)).trans
        (congrArg (· • partAlgSrActionTo hr α σ₁ h2 (partAlgSrActionTo hr α σ₂ h1
            (partAlgSingle hr (fun _ => α) π Lπ z)))
          (baseRingPermAction_mul r σ₁ σ₂ a).symm)) L)
    (fun x => ?_) (f Lπ)
  let g0 : PartAlg hr (fun _ => α) π :=
    partAlgSingle hr (fun _ => α) π Lπ (PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
      procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _ (PiTensorProduct.tprod (BaseRing r) (x B))))
  have hg0_Lπ : g0 Lπ = PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
      procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _ (PiTensorProduct.tprod (BaseRing r) (x B))) :=
    partAlgSingle_self hr (fun _ => α) π Lπ _
  have hmid := partAlgSrActionTo_apply_tprod hr α σ₂ h1 g0 Lτ x hg0_Lπ
  change partAlgSrActionTo hr α (σ₁ * σ₂) h3 g0 L =
    partAlgSrActionTo hr α σ₁ h2 (partAlgSrActionTo hr α σ₂ h1 g0) L
  rw [partAlgSrActionTo_apply_tprod hr α σ₁ h2 _ L _ hmid]
  have hg0_L3 : g0 ((permLabelAllocTo α (σ₁ * σ₂) h3).symm L) =
      PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
        procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _
          (PiTensorProduct.tprod (BaseRing r) (fun l => x B (hLπ ▸ l)))) := by
    have haux : ∀ (L' : LabelAlloc π (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hL' : L' = Lπ),
        g0 L' = PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
          procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _
            (PiTensorProduct.tprod (BaseRing r) (fun l => x B (hL' ▸ l)))) := by
      rintro _ rfl; exact hg0_Lπ
    exact haux _ hLπ
  rw [partAlgSrActionTo_apply_tprod hr α (σ₁ * σ₂) h3 g0 L (fun B l => x B (hLπ ▸ l)) hg0_L3]
  congr 1; funext D
  have hB_eq : (permBlockEquivTo (σ₁ * σ₂) h3).symm D =
      (permBlockEquivTo σ₂ h1).symm ((permBlockEquivTo σ₁ h2).symm D) :=
    Subtype.ext (by ext i; simp [permBlockEquivTo]; rfl)
  congr 2
  have htr : ∀ (B₁ B₂ : π.parts) (hBB : B₁ = B₂)
      (hm1 : B₂.1.map σ₂.toEmbedding = ((permBlockEquivTo σ₁ h2).symm D).1)
      (hm2 : ((permBlockEquivTo σ₁ h2).symm D).1.map σ₁.toEmbedding = D.1)
      (hm3 : B₁.1.map (σ₁ * σ₂).toEmbedding = D.1)
      (L₀ : LabelAlloc π (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hL₀ : L₀ = Lπ)
      (hl₁ : ∀ l : L.1 D, l.1 ∈ L₀.1 B₁) (hl₂ : ∀ l : L.1 D, l.1 ∈ Lπ.1 B₂),
      (fun l : L.1 D => blockTautPermMap α (σ₁ * σ₂) B₁.1 D.1 hm3
        (x B₁ (hL₀ ▸ (⟨l.1, hl₁ l⟩ : L₀.1 B₁)))) =
      (fun l : L.1 D => blockTautPermMap α σ₁ ((permBlockEquivTo σ₁ h2).symm D).1 D.1 hm2
        (blockTautPermMap α σ₂ B₂.1 ((permBlockEquivTo σ₁ h2).symm D).1 hm1
          (x B₂ ⟨l.1, hl₂ l⟩))) := by
    rintro B₁ _ rfl hm1 hm2 hm3 L₀ rfl hl₁ hl₂
    funext l
    exact blockTautPermMap_mul α σ₁ σ₂ B₁.1 ((permBlockEquivTo σ₁ h2).symm D).1 D.1 hm1 hm2 hm3
      (x B₁ ⟨l.1, hl₁ l⟩)
  exact htr _ _ hB_eq (permBlockEquivTo_symm_map σ₂ h1 _) (permBlockEquivTo_symm_map σ₁ h2 D)
    (permBlockEquivTo_symm_map (σ₁ * σ₂) h3 D) _ hLπ _ _

private lemma partAlgPerm_apply {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (π : SetPart r)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) (f : PartAlg hr lam π)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    partAlgPerm hr lam π g f L =
      piTensorProductMapAlgHom (fun B : π.parts =>
        (procesiRelabel (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (genLabelEquiv g L B)).toAlgHom)
        (f (actLabelAlloc g⁻¹ L)) :=
  rfl

private lemma partAlgPerm_congr_at_L {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (f₁ f₂ : PartAlg hr lam π)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (h : f₁ (actLabelAlloc g⁻¹ L) = f₂ (actLabelAlloc g⁻¹ L)) :
    partAlgPerm hr lam π g f₁ L = partAlgPerm hr lam π g f₂ L := by
  rw [partAlgPerm_apply, partAlgPerm_apply, h]

private lemma partAlgPerm_apply_tprod {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (π : SetPart r) (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (f : PartAlg hr lam π) (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (x : ∀ B : π.parts, (actLabelAlloc g⁻¹ L).1 B → BlockTautAlg lam B.1)
    (hf : f (actLabelAlloc g⁻¹ L) = PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
      procesiMk (blockTautAlgBasis hr lam B.1)
        ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (PiTensorProduct.tprod (BaseRing r) (x B)))) :
    partAlgPerm hr lam π g f L =
      PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
        procesiMk (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (PiTensorProduct.tprod (BaseRing r) (fun l =>
            x B ((genLabelEquiv g L B).symm l)))) := by
  rw [partAlgPerm_apply, hf, piTensorProductMapAlgHom_tprod]
  exact congrArg (PiTensorProduct.tprod (BaseRing r)) (funext fun B =>
    procesiRelabel_mk_tprod (blockTautAlgBasis hr lam B.1) _ _ _ _)

private lemma partAlgIncl_congr_at_L {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ)
    (f₁ f₂ : PartAlg hr lam τ)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (h : f₁ (coarsenLabelAlloc hle lam L) = f₂ (coarsenLabelAlloc hle lam L)) :
    partAlgIncl H hr lam hle f₁ L = partAlgIncl H hr lam hle f₂ L := by
  unfold partAlgIncl; simp only [AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply, h]

lemma partAlgSrActionTo_perm {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ)
    (g : Equiv.Perm (Fin (∑ _ : Fin r, α.size))) (f : PartAlg hr (fun _ => α) π) :
    partAlgSrActionTo hr α σ hπτ (partAlgPerm hr (fun _ => α) π g f) =
      partAlgPerm hr (fun _ => α) τ g (partAlgSrActionTo hr α σ hπτ f) := by
  funext L
  let L₁ := actLabelAlloc g⁻¹ L
  let L₀ := (permLabelAllocTo α σ hπτ).symm L₁
  have hL_comm : actLabelAlloc g⁻¹ ((permLabelAllocTo α σ hπτ).symm L) = L₀ :=
    Subtype.ext (funext fun _ => rfl)
  let evalF := fun z => partAlgSrActionTo hr α σ hπτ
    (partAlgPerm hr (fun _ => α) π g (partAlgSingle hr (fun _ => α) π L₀ z)) L
  let evalG := fun z => partAlgPerm hr (fun _ => α) τ g
    (partAlgSrActionTo hr α σ hπτ (partAlgSingle hr (fun _ => α) π L₀ z)) L
  have hF_eq : evalF (f L₀) = partAlgSrActionTo hr α σ hπτ (partAlgPerm hr (fun _ => α) π g f) L := by
    change partAlgSrActionFiber hr α σ hπτ L
      (partAlgPerm hr (fun _ => α) π g (partAlgSingle hr (fun _ => α) π L₀ (f L₀))
        ((permLabelAllocTo α σ hπτ).symm L)) =
      partAlgSrActionFiber hr α σ hπτ L
      (partAlgPerm hr (fun _ => α) π g f ((permLabelAllocTo α σ hπτ).symm L))
    congr 1
    apply partAlgPerm_congr_at_L hr (fun _ => α) π g
    have haux : ∀ (L' : LabelAlloc π (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hL' : L' = L₀),
        partAlgSingle hr (fun _ => α) π L₀ (f L₀) L' = f L' := by
      rintro _ rfl; exact partAlgSingle_self hr (fun _ => α) π L₀ (f L₀)
    exact haux _ hL_comm
  have hG_eq : evalG (f L₀) = partAlgPerm hr (fun _ => α) τ g (partAlgSrActionTo hr α σ hπτ f) L := by
    apply partAlgPerm_congr_at_L hr (fun _ => α) τ g
    change partAlgSrActionFiber hr α σ hπτ L₁
        (partAlgSingle hr (fun _ => α) π L₀ (f L₀) L₀) =
      partAlgSrActionFiber hr α σ hπτ L₁ (f L₀)
    rw [partAlgSingle_self]
  rw [← hF_eq, ← hG_eq]
  refine partAlg_comp_eq_of_tprod hr (fun _ => α) π L₀ (baseRingPermAction r σ) evalF evalG
    (fun z₁ z₂ => congrFun
      ((congrArg (partAlgSrActionTo hr α σ hπτ)
          ((congrArg (partAlgPerm hr (fun _ => α) π g)
              (partAlgSingle_add hr (fun _ => α) π L₀ z₁ z₂)).trans
            (partAlgPerm_add hr (fun _ => α) π g _ _))).trans
        (partAlgSrActionTo_add hr α σ hπτ _ _)) L)
    (fun z₁ z₂ => congrFun
      ((congrArg (partAlgPerm hr (fun _ => α) τ g)
          ((congrArg (partAlgSrActionTo hr α σ hπτ)
              (partAlgSingle_add hr (fun _ => α) π L₀ z₁ z₂)).trans
            (partAlgSrActionTo_add hr α σ hπτ _ _))).trans
        (partAlgPerm_add hr (fun _ => α) τ g _ _)) L)
    (fun a z => congrFun
      ((congrArg (partAlgSrActionTo hr α σ hπτ)
          ((congrArg (partAlgPerm hr (fun _ => α) π g)
              (partAlgSingle_smul hr (fun _ => α) π L₀ a z)).trans
            (partAlgPerm_smul_R hr (fun _ => α) π g a _))).trans
        (partAlgSrActionTo_smul hr α σ hπτ a _)) L)
    (fun a z => congrFun
      ((congrArg (partAlgPerm hr (fun _ => α) τ g)
          ((congrArg (partAlgSrActionTo hr α σ hπτ)
              (partAlgSingle_smul hr (fun _ => α) π L₀ a z)).trans
            (partAlgSrActionTo_smul hr α σ hπτ a _))).trans
        (partAlgPerm_smul_R hr (fun _ => α) τ g (baseRingPermAction r σ a) _)) L)
    (fun x => ?_) (f L₀)
  let g0 : PartAlg hr (fun _ => α) π :=
    partAlgSingle hr (fun _ => α) π L₀ (PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
      procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _ (PiTensorProduct.tprod (BaseRing r) (x B))))
  have hg0_L₀ : g0 L₀ = PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
      procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _ (PiTensorProduct.tprod (BaseRing r) (x B))) :=
    partAlgSingle_self hr (fun _ => α) π L₀ _
  have hg0_act : g0 (actLabelAlloc g⁻¹ ((permLabelAllocTo α σ hπτ).symm L)) =
      PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
        procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _
          (PiTensorProduct.tprod (BaseRing r) (fun l => x B (hL_comm ▸ l)))) := by
    have haux : ∀ (L' : LabelAlloc π (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hL' : L' = L₀),
        g0 L' = PiTensorProduct.tprod (BaseRing r) (fun B : π.parts =>
          procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _
            (PiTensorProduct.tprod (BaseRing r) (fun l => x B (hL' ▸ l)))) := by
      rintro _ rfl; exact hg0_L₀
    exact haux _ hL_comm
  have hperm_lhs := partAlgPerm_apply_tprod hr (fun _ => α) π g g0
    ((permLabelAllocTo α σ hπτ).symm L) (fun B l => x B (hL_comm ▸ l)) hg0_act
  have hsr_rhs := partAlgSrActionTo_apply_tprod hr α σ hπτ g0 L₁ x hg0_L₀
  change partAlgSrActionTo hr α σ hπτ (partAlgPerm hr (fun _ => α) π g g0) L =
    partAlgPerm hr (fun _ => α) τ g (partAlgSrActionTo hr α σ hπτ g0) L
  rw [partAlgSrActionTo_apply_tprod hr α σ hπτ _ L _ hperm_lhs,
    partAlgPerm_apply_tprod hr (fun _ => α) τ g _ L _ hsr_rhs]
  refine congrArg (PiTensorProduct.tprod (BaseRing r)) (funext fun C => ?_)
  refine congrArg (⇑(procesiMk (blockTautAlgBasis hr (fun _ => α) C.1) _))
    (congrArg (PiTensorProduct.tprod (BaseRing r)) (funext fun l => ?_))
  refine congrArg (blockTautPermMap α σ ((permBlockEquivTo σ hπτ).symm C).1 C.1
    (permBlockEquivTo_symm_map σ hπτ C)) (congrArg (x ((permBlockEquivTo σ hπτ).symm C)) ?_)
  have htr : ∀ (M : LabelAlloc π (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hM : M = L₀)
      (a : M.1 ((permBlockEquivTo σ hπτ).symm C)) (b : L₀.1 ((permBlockEquivTo σ hπτ).symm C)),
      a.1 = b.1 → (hM ▸ a : L₀.1 ((permBlockEquivTo σ hπτ).symm C)) = b := by
    rintro _ rfl a b hab; exact Subtype.ext hab
  exact htr _ hL_comm _ _ rfl

lemma partAlgSrActionTo_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π τ : SetPart r} (hπτ : permSetPart σ π = τ)
    {q t : ℕ} {f : PartAlg hr (fun _ => α) π}
    (hf : f ∈ (partAlgBigrading H hr (fun _ => α) π).piece q t) :
    partAlgSrActionTo hr α σ hπτ f ∈ (partAlgBigrading H hr (fun _ => α) τ).piece q t := by
  rw [partAlgBigrading_mem_piece_iff] at hf ⊢
  intro L
  exact partAlgSrActionFiber_mem_piece hr α σ hπτ L (hf _)

lemma partAlgSrActionTo_incl {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (σ : Equiv.Perm (Fin r)) {π₁ τ₁ π₂ τ₂ : SetPart r}
    (hπ : permSetPart σ π₁ = π₂) (hτ : permSetPart σ τ₁ = τ₂)
    (hle₁ : π₁ ≤ τ₁) (hle₂ : π₂ ≤ τ₂) (f : PartAlg hr (fun _ => α) τ₁) :
    partAlgSrActionTo hr α σ hπ (partAlgIncl H hr (fun _ => α) hle₁ f) =
      partAlgIncl H hr (fun _ => α) hle₂ (partAlgSrActionTo hr α σ hτ f) := by
  funext L
  let L₁ := (permLabelAllocTo α σ hπ).symm L
  let Lτ₂ := coarsenLabelAlloc hle₂ (fun _ => α) L
  let Lτ₁ := coarsenLabelAlloc hle₁ (fun _ => α) L₁
  have hcoarsen : (permLabelAllocTo α σ hτ).symm Lτ₂ = Lτ₁ := by
    apply Subtype.ext; funext B
    ext x
    simp only [permLabelAllocTo, Lτ₂, Lτ₁, L₁, coarsenLabelAlloc, Equiv.coe_fn_symm_mk,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨E₂, hE₂⟩, hx⟩
      let E₁ := (permBlockEquivTo σ hπ).symm E₂
      have hsub : E₁.1 ⊆ B.1 := by
        intro i hi
        have hi2 : σ i ∈ (permBlockEquivTo σ hτ B).1 :=
          hE₂ (by rw [← permBlockEquivTo_symm_map σ hπ E₂]; exact Finset.mem_map.mpr ⟨i, hi, rfl⟩)
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi2
        exact (σ.injective hji) ▸ hj
      exact ⟨⟨E₁, hsub⟩, by simpa [E₁] using hx⟩
    · rintro ⟨⟨E₁, hE₁⟩, hx⟩
      let E₂ := permBlockEquivTo σ hπ E₁
      have hsub : E₂.1 ⊆ (permBlockEquivTo σ hτ B).1 := Finset.map_subset_map.mpr hE₁
      exact ⟨⟨E₂, hsub⟩, by simpa [E₂] using hx⟩
  let evalF := fun z => partAlgSrActionTo hr α σ hπ
    (partAlgIncl H hr (fun _ => α) hle₁ (partAlgSingle hr (fun _ => α) τ₁ Lτ₁ z)) L
  let evalG := fun z => partAlgIncl H hr (fun _ => α) hle₂
    (partAlgSrActionTo hr α σ hτ (partAlgSingle hr (fun _ => α) τ₁ Lτ₁ z)) L
  have hF_eq : evalF (f Lτ₁) =
      partAlgSrActionTo hr α σ hπ (partAlgIncl H hr (fun _ => α) hle₁ f) L := by
    change partAlgSrActionFiber hr α σ hπ L
        (partAlgIncl H hr (fun _ => α) hle₁ (partAlgSingle hr (fun _ => α) τ₁ Lτ₁ (f Lτ₁)) L₁) =
      partAlgSrActionFiber hr α σ hπ L (partAlgIncl H hr (fun _ => α) hle₁ f L₁)
    congr 1
    exact partAlgIncl_congr_at_L H hr (fun _ => α) hle₁ _ _ L₁
      (partAlgSingle_self hr (fun _ => α) τ₁ Lτ₁ (f Lτ₁))
  have hG_eq : evalG (f Lτ₁) =
      partAlgIncl H hr (fun _ => α) hle₂ (partAlgSrActionTo hr α σ hτ f) L := by
    apply partAlgIncl_congr_at_L H hr (fun _ => α) hle₂ _ _ L
    change partAlgSrActionFiber hr α σ hτ Lτ₂
        (partAlgSingle hr (fun _ => α) τ₁ Lτ₁ (f Lτ₁) ((permLabelAllocTo α σ hτ).symm Lτ₂)) =
      partAlgSrActionFiber hr α σ hτ Lτ₂ (f ((permLabelAllocTo α σ hτ).symm Lτ₂))
    congr 1
    have haux : ∀ (L' : LabelAlloc τ₁ (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hL' : L' = Lτ₁),
        partAlgSingle hr (fun _ => α) τ₁ Lτ₁ (f Lτ₁) L' = f L' := by
      rintro _ rfl; exact partAlgSingle_self hr (fun _ => α) τ₁ Lτ₁ (f Lτ₁)
    exact haux _ hcoarsen
  rw [← hF_eq, ← hG_eq]
  refine partAlg_comp_eq_of_tprod hr (fun _ => α) τ₁ Lτ₁ (baseRingPermAction r σ) evalF evalG
    (fun z₁ z₂ => congrFun
      ((congrArg (partAlgSrActionTo hr α σ hπ)
          ((congrArg (partAlgIncl H hr (fun _ => α) hle₁)
              (partAlgSingle_add hr (fun _ => α) τ₁ Lτ₁ z₁ z₂)).trans
            (partAlgIncl_add H hr (fun _ => α) hle₁ _ _))).trans
        (partAlgSrActionTo_add hr α σ hπ _ _)) L)
    (fun z₁ z₂ => congrFun
      ((congrArg (partAlgIncl H hr (fun _ => α) hle₂)
          ((congrArg (partAlgSrActionTo hr α σ hτ)
              (partAlgSingle_add hr (fun _ => α) τ₁ Lτ₁ z₁ z₂)).trans
            (partAlgSrActionTo_add hr α σ hτ _ _))).trans
        (partAlgIncl_add H hr (fun _ => α) hle₂ _ _)) L)
    (fun a z => congrFun
      ((congrArg (partAlgSrActionTo hr α σ hπ)
          ((congrArg (partAlgIncl H hr (fun _ => α) hle₁)
              (partAlgSingle_smul hr (fun _ => α) τ₁ Lτ₁ a z)).trans
            (partAlgIncl_smul H hr (fun _ => α) hle₁ a _))).trans
        (partAlgSrActionTo_smul hr α σ hπ a _)) L)
    (fun a z => congrFun
      ((congrArg (partAlgIncl H hr (fun _ => α) hle₂)
          ((congrArg (partAlgSrActionTo hr α σ hτ)
              (partAlgSingle_smul hr (fun _ => α) τ₁ Lτ₁ a z)).trans
            (partAlgSrActionTo_smul hr α σ hτ a _))).trans
        (partAlgIncl_smul H hr (fun _ => α) hle₂ (baseRingPermAction r σ a) _)) L)
    (fun x => ?_) (f Lτ₁)
  let g0 : PartAlg hr (fun _ => α) τ₁ :=
    partAlgSingle hr (fun _ => α) τ₁ Lτ₁ (PiTensorProduct.tprod (BaseRing r) (fun B : τ₁.parts =>
      procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _ (PiTensorProduct.tprod (BaseRing r) (x B))))
  have hg0 : g0 Lτ₁ = PiTensorProduct.tprod (BaseRing r) (fun B : τ₁.parts =>
      procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _ (PiTensorProduct.tprod (BaseRing r) (x B))) :=
    partAlgSingle_self hr (fun _ => α) τ₁ Lτ₁ _
  have hincl_lhs := partAlgIncl_apply_tprod H hr (fun _ => α) hle₁ g0 L₁ x hg0
  have hg0' : g0 ((permLabelAllocTo α σ hτ).symm Lτ₂) =
      PiTensorProduct.tprod (BaseRing r) (fun B : τ₁.parts =>
        procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _
          (PiTensorProduct.tprod (BaseRing r) (fun l => x B (hcoarsen ▸ l)))) := by
    have haux : ∀ (L' : LabelAlloc τ₁ (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hL' : L' = Lτ₁),
        g0 L' = PiTensorProduct.tprod (BaseRing r) (fun B : τ₁.parts =>
          procesiMk (blockTautAlgBasis hr (fun _ => α) B.1) _
            (PiTensorProduct.tprod (BaseRing r) (fun l => x B (hL' ▸ l)))) := by
      rintro _ rfl; exact hg0
    exact haux _ hcoarsen
  have hsr_rhs := partAlgSrActionTo_apply_tprod hr α σ hτ g0 Lτ₂ (fun B l => x B (hcoarsen ▸ l)) hg0'
  change partAlgSrActionTo hr α σ hπ (partAlgIncl H hr (fun _ => α) hle₁ g0) L =
    partAlgIncl H hr (fun _ => α) hle₂ (partAlgSrActionTo hr α σ hτ g0) L
  rw [partAlgSrActionTo_apply_tprod hr α σ hπ _ L _ hincl_lhs,
    partAlgIncl_apply_tprod H hr (fun _ => α) hle₂ _ L _ hsr_rhs]
  congr 1; funext E₂
  congr 2; funext l
  have hPB : parentBlock hle₁ ((permBlockEquivTo σ hπ).symm E₂) =
      (permBlockEquivTo σ hτ).symm (parentBlock hle₂ E₂) := by
    apply parentBlock_eq_of_subset hle₁
    intro i hi
    have hi2 : σ i ∈ (parentBlock hle₂ E₂).1 :=
      subset_parentBlock hle₂ E₂
        (by rw [← permBlockEquivTo_symm_map σ hπ E₂]; exact Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    rw [← permBlockEquivTo_symm_map σ hτ (parentBlock hle₂ E₂)] at hi2
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi2
    exact (σ.injective hji) ▸ hj
  have htr : ∀ (B₁ B₂ : τ₁.parts) (hBB : B₁ = B₂)
      (hsub₁ : ((permBlockEquivTo σ hπ).symm E₂).1 ⊆ B₁.1)
      (hmapB : B₂.1.map σ.toEmbedding = (parentBlock hle₂ E₂).1)
      (M : LabelAlloc τ₁ (blockSize (fun _ => α)) (∑ _ : Fin r, α.size)) (hM : M = Lτ₁)
      (hl₁ : l.1 ∈ Lτ₁.1 B₁) (hl₂ : l.1 ∈ M.1 B₂),
      blockTautPermMap α σ ((permBlockEquivTo σ hπ).symm E₂).1 E₂.1
        (permBlockEquivTo_symm_map σ hπ E₂)
        (blockTautProj (fun _ => α) hsub₁ (x B₁ ⟨l.1, hl₁⟩)) =
      blockTautProj (fun _ => α) (subset_parentBlock hle₂ E₂)
        (blockTautPermMap α σ B₂.1 (parentBlock hle₂ E₂).1 hmapB
          (x B₂ (hM ▸ (⟨l.1, hl₂⟩ : M.1 B₂)))) := by
    rintro B₁ _ rfl hsub₁ hmapB _ rfl hl₁ hl₂
    exact blockTautPermMap_proj α σ ((permBlockEquivTo σ hπ).symm E₂).1 E₂.1 B₁.1
      (parentBlock hle₂ E₂).1 (permBlockEquivTo_symm_map σ hπ E₂) hmapB hsub₁
      (subset_parentBlock hle₂ E₂) (x B₁ ⟨l.1, hl₁⟩)
  exact htr _ _ hPB (subset_parentBlock hle₁ _) (permBlockEquivTo_symm_map σ hτ _) _ hcoarsen _ _

/-- Order-preserving action of `σ : Equiv.Perm (Fin r)` on `ProperSetPart r`. -/
def permProperSetPart {r : ℕ} (hr : 1 ≤ r) (σ : Equiv.Perm (Fin r)) (π : ProperSetPart r) :
    ProperSetPart r :=
  ⟨permSetPart σ π.1, fun heq => π.2 (by
    have h := congrArg (permSetPart σ⁻¹) heq
    rw [← permSetPart_mul, inv_mul_cancel, permSetPart_one, permSetPart_top hr σ⁻¹] at h
    exact h)⟩

/-- Action of `σ : Equiv.Perm (Fin r)` on strict chains in `ProperSetPart r`. -/
def permStrictChain {r : ℕ} (hr : 1 ≤ r) (σ : Equiv.Perm (Fin r)) {k : ℕ}
    (c : StrictChainP (ProperSetPart r) k) : StrictChainP (ProperSetPart r) k :=
  ⟨fun i => permProperSetPart hr σ (c.1 i), fun _ _ hij => permSetPart_strictMono σ (c.2 hij)⟩

lemma permStrictChain_one {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (c : StrictChainP (ProperSetPart r) k) :
    permStrictChain hr 1 c = c :=
  Subtype.ext (funext fun i => Subtype.ext (permSetPart_one (c.1 i).1))

lemma permStrictChain_mul {r : ℕ} (hr : 1 ≤ r) (σ₁ σ₂ : Equiv.Perm (Fin r)) {k : ℕ}
    (c : StrictChainP (ProperSetPart r) k) :
    permStrictChain hr (σ₁ * σ₂) c = permStrictChain hr σ₁ (permStrictChain hr σ₂ c) :=
  Subtype.ext (funext fun i => Subtype.ext (permSetPart_mul σ₁ σ₂ (c.1 i).1))

lemma permStrictChain_face {r : ℕ} (hr : 1 ≤ r) (σ : Equiv.Perm (Fin r)) {k : ℕ}
    (c : StrictChainP (ProperSetPart r) (k + 1)) (j : Fin (k + 2)) :
    strictFace (permStrictChain hr σ c) j = permStrictChain hr σ (strictFace c j) :=
  rfl

/-- **Canonical geometric `S_r`-action on the Procesi partition-chain cochain spaces**
`C^k(A_•)` for equal inputs `lam = fun _ => α`. -/
noncomputable def cochainSrAction {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition) :
    ∀ (k : ℕ), Equiv.Perm (Fin r) →
      (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.cochainSpace k →ₗ[ℂ]
      (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.cochainSpace k
  | 0, σ => partAlgSrActionTo hr α σ (permSetPart_top hr σ)
  | _ + 1, σ =>
    { toFun := fun x c =>
        partAlgSrActionTo hr α σ
          (by
            change permSetPart σ (permSetPart σ⁻¹ (c.1 0).1) = (c.1 0).1
            rw [← permSetPart_mul, mul_inv_cancel, permSetPart_one])
          (x (permStrictChain hr σ⁻¹ c))
      map_add' := fun x y => funext fun c => map_add _ (x _) (y _)
      map_smul' := fun s x => funext fun c => map_smul _ s (x _) }

lemma cochainSrAction_one {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition) :
    ∀ (k : ℕ) (x : (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.cochainSpace k),
      cochainSrAction H hr α k 1 x = x
  | 0, x => partAlgSrActionTo_one hr α ⊤ (permSetPart_top hr 1) x
  | k + 1, x => funext fun c => by
      let x' : ∀ c' : StrictChainP (ProperSetPart r) k, PartAlg hr (fun _ => α) (c'.1 0).1 := x
      change partAlgSrActionTo hr α 1 _ (x' (permStrictChain hr (1 : Equiv.Perm (Fin r))⁻¹ c)) = x' c
      have hinv : (1 : Equiv.Perm (Fin r))⁻¹ = 1 := inv_one
      have hc : permStrictChain hr (1 : Equiv.Perm (Fin r))⁻¹ c = c := by
        rw [hinv, permStrictChain_one]
      have htr : ∀ (c' : StrictChainP (ProperSetPart r) k) (hcc : c' = c)
          (hmap : permSetPart 1 (c'.1 0).1 = (c.1 0).1),
          partAlgSrActionTo hr α 1 hmap (x' c') = x' c := by
        rintro c' rfl hmap; exact partAlgSrActionTo_one hr α _ hmap (x' c')
      exact htr _ hc _

lemma cochainSrAction_mul {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition) :
    ∀ (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin r))
      (x : (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.cochainSpace k),
      cochainSrAction H hr α k (σ₁ * σ₂) x =
        cochainSrAction H hr α k σ₁ (cochainSrAction H hr α k σ₂ x)
  | 0, σ₁, σ₂, x => partAlgSrActionTo_mul hr α σ₁ σ₂ (permSetPart_top hr σ₂)
      (permSetPart_top hr σ₁) (permSetPart_top hr (σ₁ * σ₂)) x
  | k + 1, σ₁, σ₂, x => funext fun c => by
      let x' : ∀ c' : StrictChainP (ProperSetPart r) k, PartAlg hr (fun _ => α) (c'.1 0).1 := x
      change partAlgSrActionTo hr α (σ₁ * σ₂) _ (x' (permStrictChain hr (σ₁ * σ₂)⁻¹ c)) =
        partAlgSrActionTo hr α σ₁ _ (partAlgSrActionTo hr α σ₂ _
          (x' (permStrictChain hr σ₂⁻¹ (permStrictChain hr σ₁⁻¹ c))))
      have hc : permStrictChain hr (σ₁ * σ₂)⁻¹ c =
          permStrictChain hr σ₂⁻¹ (permStrictChain hr σ₁⁻¹ c) := by
        rw [mul_inv_rev, permStrictChain_mul]
      have htr : ∀ (c' : StrictChainP (ProperSetPart r) k)
          (hcc : c' = permStrictChain hr σ₂⁻¹ (permStrictChain hr σ₁⁻¹ c))
          (h1 : permSetPart σ₂ (permStrictChain hr σ₂⁻¹ (permStrictChain hr σ₁⁻¹ c) |>.1 0).1 =
            (permStrictChain hr σ₁⁻¹ c |>.1 0).1)
          (h2 : permSetPart σ₁ (permStrictChain hr σ₁⁻¹ c |>.1 0).1 = (c.1 0).1)
          (h3 : permSetPart (σ₁ * σ₂) (c'.1 0).1 = (c.1 0).1),
          partAlgSrActionTo hr α (σ₁ * σ₂) h3 (x' c') =
            partAlgSrActionTo hr α σ₁ h2 (partAlgSrActionTo hr α σ₂ h1
              (x' (permStrictChain hr σ₂⁻¹ (permStrictChain hr σ₁⁻¹ c)))) := by
        rintro _ rfl h1 h2 h3
        exact partAlgSrActionTo_mul hr α σ₁ σ₂ h1 h2 h3 _
      exact htr _ hc _ _ _

private lemma linearMap_map_finset_sum_zsmul {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N) {ι : Type*} (s : Finset ι)
    (c : ι → ℤ) (g : ι → M) :
    f (∑ j ∈ s, c j • g j) = ∑ j ∈ s, c j • f (g j) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_zsmul f (c j) (g j)

lemma cochainSrAction_diff {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (k : ℕ) (σ : Equiv.Perm (Fin r))
    (x : (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.cochainSpace k) :
    cochainSrAction H hr α (k + 1) σ
      ((procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.diff k x) =
    (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.diff k
      (cochainSrAction H hr α k σ x) :=
  posetCochainElemPerm_diff_comm (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram
    (fun π => ⟨permSetPart σ⁻¹ π.1, fun htop => π.2 (by
      have := congrArg (permSetPart σ) htop
      rw [← permSetPart_mul, mul_inv_cancel, permSetPart_one, permSetPart_top hr σ] at this
      exact this)⟩)
    (fun hle => permSetPart_mono σ⁻¹ hle)
    (fun _ c => permStrictChain hr σ⁻¹ c)
    (fun _ _ => rfl)
    (fun _ _ _ => rfl)
    (partAlgSrActionTo hr α σ (permSetPart_top hr σ))
    (fun π => partAlgSrActionTo hr α σ (by
      change permSetPart σ (permSetPart σ⁻¹ π.1) = π.1
      rw [← permSetPart_mul, mul_inv_cancel, permSetPart_one]))
    (fun k' y => cochainSrAction H hr α k' σ y)
    (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun π y => by
      have hπ : permSetPart σ (permSetPart σ⁻¹ π.1) = π.1 := by
        rw [← permSetPart_mul, mul_inv_cancel, permSetPart_one]
      exact partAlgSrActionTo_incl H hr α σ hπ (permSetPart_top hr σ) le_top le_top y)
    (fun {π τ} hle y => by
      have hπ : permSetPart σ (permSetPart σ⁻¹ π.1) = π.1 := by
        rw [← permSetPart_mul, mul_inv_cancel, permSetPart_one]
      have hτ : permSetPart σ (permSetPart σ⁻¹ τ.1) = τ.1 := by
        rw [← permSetPart_mul, mul_inv_cancel, permSetPart_one]
      exact partAlgSrActionTo_incl H hr α σ hπ hτ (permSetPart_mono σ⁻¹ hle) hle y)
    k x

lemma cochainSrAction_perm {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin r)) (g : Equiv.Perm (Fin (∑ _ : Fin r, α.size)))
      (x : (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.cochainSpace k),
      cochainSrAction H hr α k σ (procesiCochainPerm H hr (fun _ => α) k g x) =
        procesiCochainPerm H hr (fun _ => α) k g (cochainSrAction H hr α k σ x)
  | 0, σ, g, x => by
      rw [procesiCochainPerm_apply_zero, procesiCochainPerm_apply_zero]
      exact partAlgSrActionTo_perm hr α σ (permSetPart_top hr σ) g x
  | k + 1, σ, g, x => funext fun c => by
      rw [procesiCochainPerm_apply_succ]
      have hπτ : permSetPart σ ((permStrictChain hr σ⁻¹ c).1 0).1 = (c.1 0).1 := by
        change permSetPart σ (permSetPart σ⁻¹ (c.1 0).1) = (c.1 0).1
        rw [← permSetPart_mul, mul_inv_cancel, permSetPart_one]
      change partAlgSrActionTo hr α σ hπτ
        (procesiCochainPerm H hr (fun _ => α) (k + 1) g x (permStrictChain hr σ⁻¹ c)) =
        partAlgPerm hr (fun _ => α) (c.1 0).1 g
          (partAlgSrActionTo hr α σ hπτ (x (permStrictChain hr σ⁻¹ c)))
      rw [procesiCochainPerm_apply_succ]
      exact partAlgSrActionTo_perm hr α σ hπτ g (x (permStrictChain hr σ⁻¹ c))

lemma cochainSrAction_mem_piece {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition)
    (k : ℕ) (σ : Equiv.Perm (Fin r)) {q t : ℕ}
    {x : (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.cochainSpace k}
    (hx : x ∈ (procesiCochainBigrading H hr (fun _ => α) k).piece q t) :
    cochainSrAction H hr α k σ x ∈ (procesiCochainBigrading H hr (fun _ => α) k).piece q t :=
  posetCochainPerm_mem_piece (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram
    (partAlgBigrading H hr (fun _ => α) ⊤) (fun π => partAlgBigrading H hr (fun _ => α) π.1)
    (fun k' x' => cochainSrAction H hr α k' σ x')
    (fun x' => partAlgSrActionTo hr α σ (permSetPart_top hr σ) x')
    (fun _ c => permStrictChain hr σ⁻¹ c)
    (fun c x' => partAlgSrActionTo hr α σ
      (by
        change permSetPart σ (permSetPart σ⁻¹ (c.1 0).1) = (c.1 0).1
        rw [← permSetPart_mul, mul_inv_cancel, permSetPart_one]) x')
    (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun hx' => partAlgSrActionTo_mem_piece H hr α σ (permSetPart_top hr σ) hx')
    (fun {_} _ {_ _ _} hx' => partAlgSrActionTo_mem_piece H hr α σ _ hx') k q t hx

/-- **Remark 1 (`rem:consequences`, part 2, Canonical bigraded `S_r × S_n`-representation structure
for equal inputs `lam = fun _ => α`)**:
When `λ_1 = ⋯ = λ_r = α`, the genuine geometric `S_r`-action `cochainSrAction` (permuting
`z_1, …, z_r` via `baseRingPermAction` and partition blocks via `permSetPart`) commutes with
the coboundary differential and `S_n`-action, descending to a canonical bigraded
`S_r × S_n`-representation structure on the top cohomology representation `M` of Theorem 1! -/
theorem remark_1_equal_inputs_Sr_Sn_action {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition) :
    ∃ (M : BigradedRep.{0} (∑ _ : Fin r, α.size)) (hfin : M.IsFiniteDim)
      (repProd : ∀ q t : ℕ,
        Representation ℂ (Equiv.Perm (Fin r) × Equiv.Perm (Fin (∑ _ : Fin r, α.size))) (M.space q t)),
      M.HasTDegreeBound (∑ _ : Fin r, α.nStat) ∧
      M.frobQT hfin = normalizedCumulant (fun _ : Fin r => α) H_tilde ∧
      (∀ q t g, repProd q t (1, g) = M.rep q t g) ∧
      (∀ (hr2 : 2 ≤ r), ∃ e : ∀ q t, M.space q t ≃ₗ[ℂ] (topCohomBigradedRep H hr2 (fun _ => α)).space q t,
        ∀ (q t : ℕ) (σ : Equiv.Perm (Fin r)) (g : Equiv.Perm (Fin (∑ _ : Fin r, α.size)))
          (x : (procesiPartDiagram H hr (fun _ => α)).toPosetDiagram.cochainSpace (r - 1))
          (hx : x ∈ (procesiCochainBigrading H hr (fun _ => α) (r - 1)).piece q t),
          e q t (repProd q t (σ, g) ((e q t).symm
            ⟨Submodule.Quotient.mk x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩⟩)) =
          ⟨Submodule.Quotient.mk (cochainSrAction H hr α (r - 1) σ
              (procesiCochainPerm H hr (fun _ => α) (r - 1) g x)),
            Submodule.mem_map.mpr ⟨_, cochainSrAction_mem_piece H hr α (r - 1) σ
              (procesiCochainPerm_mem_piece H hr (fun _ => α) (r - 1) g hx), rfl⟩⟩) := by
  by_cases hr2 : 2 ≤ r
  · obtain ⟨hfin, hT, hfrob⟩ := topCohomBigradedRep_spec H hr2 (fun _ : Fin r => α)
    let lam : Fin r → IntPartition := fun _ => α
    let D := (procesiPartDiagram H hr lam).toPosetDiagram
    let Gtop := procesiCochainBigrading H hr lam (r - 1)
    have hr_eq : (r - 2) + 1 = r - 1 := by omega
    let dLast : D.cochainSpace (r - 2) →ₗ[BaseRing r] D.cochainSpace (r - 1) :=
      { toFun := fun x => hr_eq ▸ D.diff (r - 2) x
        map_add' := fun x y => by rw [map_add]; revert hr_eq; generalize r - 1 = m; rintro rfl; rfl
        map_smul' := fun a x => by rw [map_smul]; revert hr_eq; generalize r - 1 = m; rintro rfl; rfl }
    have hdLast_sr : ∀ (σ : Equiv.Perm (Fin r)) (x : D.cochainSpace (r - 2)),
        cochainSrAction H hr α (r - 1) σ (dLast x) =
          dLast (cochainSrAction H hr α (r - 2) σ x) := fun σ x => by
      have htr : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (y : D.cochainSpace m₁),
          cochainSrAction H hr α m₂ σ (h ▸ y) = h ▸ cochainSrAction H hr α m₁ σ y := by
        rintro _ _ rfl y; rfl
      exact (htr ((r - 2) + 1) (r - 1) hr_eq (D.diff (r - 2) x)).trans
        (congrArg (hr_eq ▸ ·) (cochainSrAction_diff H hr α (r - 2) σ x))
    have hdLast_perm : ∀ (g : Equiv.Perm (Fin (∑ _ : Fin r, α.size))) (x : D.cochainSpace (r - 2)),
        dLast (procesiCochainPerm H hr lam (r - 2) g x) =
          procesiCochainPerm H hr lam (r - 1) g (dLast x) := fun g x => by
      have htr : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (y : D.cochainSpace m₁),
          h ▸ procesiCochainPerm H hr lam m₁ g y =
            procesiCochainPerm H hr lam m₂ g (h ▸ y) := by
        rintro _ _ rfl y; rfl
      exact (congrArg (hr_eq ▸ ·) (procesiCochainDiff_perm H hr lam (r - 2) g x)).trans
        (htr ((r - 2) + 1) (r - 1) hr_eq (D.diff (r - 2) x))
    have hK_comp : ∀ q t y, y ∈ LinearMap.range dLast → Gtop.comp q t y ∈ LinearMap.range dLast := by
      rintro q t _ ⟨x, rfl⟩
      have htr : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (y : D.cochainSpace m₁),
          (procesiCochainBigrading H hr lam m₂).comp q t (h ▸ y) =
            h ▸ ((procesiCochainBigrading H hr lam m₁).comp q t y) := by
        rintro _ _ rfl y; rfl
      refine ⟨(procesiCochainBigrading H hr lam (r - 2)).comp q t x, ?_⟩
      exact ((htr ((r - 2) + 1) (r - 1) hr_eq (D.diff (r - 2) x)).trans
        (congrArg (hr_eq ▸ ·) (procesiCochainDiff_comp H hr lam (r - 2) q t x))).symm
    let repProd : ∀ q t : ℕ,
        Representation ℂ (Equiv.Perm (Fin r) × Equiv.Perm (Fin (∑ _ : Fin r, α.size)))
          ((topCohomBigradedRep H hr2 lam).space q t) := fun q t =>
      quotientPieceRep Gtop (LinearMap.range dLast) hK_comp
        (fun p => (cochainSrAction H hr α (r - 1) p.1).comp
          (procesiCochainPerm H hr lam (r - 1) p.2))
        (fun p _ hy => by
          obtain ⟨y, rfl⟩ := hy
          refine ⟨cochainSrAction H hr α (r - 2) p.1 (procesiCochainPerm H hr lam (r - 2) p.2 y), ?_⟩
          change dLast _ = cochainSrAction H hr α (r - 1) p.1 (procesiCochainPerm H hr lam (r - 1) p.2 (dLast y))
          rw [← hdLast_perm, ← hdLast_sr])
        (fun p _ _ _ hx => cochainSrAction_mem_piece H hr α (r - 1) p.1
          (procesiCochainPerm_mem_piece H hr lam (r - 1) p.2 hx))
        (fun x => by
          change cochainSrAction H hr α (r - 1) 1 (procesiCochainPerm H hr lam (r - 1) 1 x) = x
          rw [procesiCochainPerm_one, cochainSrAction_one])
        (fun p₁ p₂ x => by
          change cochainSrAction H hr α (r - 1) (p₁.1 * p₂.1)
              (procesiCochainPerm H hr lam (r - 1) (p₁.2 * p₂.2) x) =
            cochainSrAction H hr α (r - 1) p₁.1 (procesiCochainPerm H hr lam (r - 1) p₁.2
              (cochainSrAction H hr α (r - 1) p₂.1 (procesiCochainPerm H hr lam (r - 1) p₂.2 x)))
          rw [procesiCochainPerm_mul, cochainSrAction_mul, cochainSrAction_perm])
        q t
    refine ⟨topCohomBigradedRep H hr2 lam, hfin, repProd, hT, hfrob, ?_, ?_⟩
    · intro q t g
      exact quotientPieceRep_eq_of_act_eq Gtop (LinearMap.range dLast) hK_comp _ _ _ _ _ _ _
        (fun g' _ _ _ hx => procesiCochainPerm_mem_piece H hr lam (r - 1) g' hx)
        (procesiCochainPerm_one H hr lam (r - 1))
        (procesiCochainPerm_mul H hr lam (r - 1))
        q t (1, g) g (fun x => by
          change cochainSrAction H hr α (r - 1) 1 (procesiCochainPerm H hr lam (r - 1) g x) =
            procesiCochainPerm H hr lam (r - 1) g x
          rw [cochainSrAction_one])
    · intro _
      exact ⟨fun q t => LinearEquiv.refl ℂ _, fun q t σ g x hx => rfl⟩
  · -- `r = 1`: `Equiv.Perm (Fin 1)` is trivial, so `S_1 × S_n ≅ S_n` canonically!
    obtain ⟨M, hfin, hT, hfrob⟩ := theorem_1_main H hr (fun _ : Fin r => α)
    exact ⟨M, hfin,
      fun q t =>
        { toFun := fun p => M.rep q t p.2
          map_one' := (M.rep q t).map_one
          map_mul' := fun p₁ p₂ => (M.rep q t).map_mul p₁.2 p₂.2 },
      hT, hfrob, fun q t g => rfl, fun hr2' => absurd hr2' hr2⟩

end Dolega
