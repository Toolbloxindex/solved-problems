-- sprint: S94
-- model: gpt-6.2-sol
-- Builds on the LeftToSolve factory attempts 005d63e and 1d9ffdb for mo-477654.
import OMAStatements.S_mo_477654

open scoped BigOperators
open groupCohomology

theorem oma477654_h1_annihilated {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (x : H1 A) : Fintype.card G • x = 0 := by
  classical
  have hsurj := (ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance
  obtain ⟨f, rfl⟩ := hsurj x
  change Fintype.card G • (H1π A).hom f = 0
  rw [← map_nsmul (H1π A).hom]
  apply (H1π_eq_zero_iff _).2
  rw [coboundaries₁]
  refine ⟨-∑ h : G, f h, ?_⟩
  apply funext
  intro g
  change (A.ρ g) (-∑ h : G, f h) - (-∑ h : G, f h) = Fintype.card G • f g
  rw [map_neg, map_sum, neg_sub_neg]
  have hc := (mem_cocycles₁_iff (⇑f)).mp f.property
  have hs : (∑ h : G, f h) = ∑ h : G, ((A.ρ g) (f h) + f g) := by
    calc
      (∑ h : G, f h) = ∑ h : G, f (g * h) :=
        (Equiv.sum_comp (Equiv.mulLeft g) (⇑f)).symm
      _ = _ := Finset.sum_congr rfl fun h _ => hc g h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hs
  exact sub_eq_of_eq_add (hs.trans (add_comm _ _))

theorem oma477654_h1_finite {G : Type} [Group G] [Finite G]
    (A : Rep ℤ G) [@Module.Finite ℤ A _ _ A.hV2] : Finite (H1 A) := by
  classical
  let := Fintype.ofFinite G
  have hA : @IsNoetherian ℤ A _ _ A.hV2 :=
    @isNoetherian_of_isNoetherianRing_of_finite ℤ A _ _ A.hV2 _ _
  have hnoe : @IsNoetherian ℤ (G → A) _ _
      (@Pi.Function.module G ℤ A _ _ A.hV2) :=
    @isNoetherian_pi ℤ _ G _ (fun _ => A) (fun _ => A.hV1)
      (fun _ => A.hV2) (fun _ => hA)
  have hfg := @IsNoetherian.noetherian ℤ (G → A) _ _ _ hnoe (cocycles₁ A)
  have : AddGroup.FG (cocycles₁ A) := by
    change AddGroup.FG (cocycles₁ A).toAddSubgroup
    apply (AddGroup.fg_iff_addSubgroup_fg (cocycles₁ A).toAddSubgroup).2
    exact @Submodule.fg_toAddSubgroup ℤ (G → A) _ _ _
      (@Pi.Function.module G ℤ A _ _ A.hV2) (cocycles₁ A) hfg
  have : AddGroup.FG (H1 A) := AddGroup.fg_of_surjective
    (f := (H1π A).hom.toAddMonoidHom) ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro x
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨Fintype.card G, Fintype.card_pos, oma477654_h1_annihilated A x⟩

theorem oma477654_det_annihilates {R M ι : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (x : ι → M) (B : Matrix ι ι R)
    (hB : ∀ j, ∑ i, B i j • x i = 0) : ∀ j, B.det • x j = 0 := by
  have hmul (v : ι → R) : ∑ i, B.mulVec v i • x i = 0 := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
    calc
      (∑ i, ∑ j, (B i j * v j) • x i) =
          ∑ i, ∑ j, v j • (B i j • x i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm, mul_smul]
      _ = ∑ j, v j • ∑ i, B i j • x i := by
        rw [Finset.sum_comm]
        simp only [Finset.smul_sum]
      _ = 0 := by simp [hB]
  intro j
  have hz := hmul (B.adjugate.mulVec (Pi.single j 1))
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hz
  simpa [Pi.single_apply, Finset.sum_ite_eq', ite_smul] using hz

open Complex

theorem oma477654_conjugate_logs {G : Type} [Group G] [Fintype G]
    (c : G) (hc : c * c = 1) (hne : c ≠ 1) (a : G → ℂ)
    (ha : ∀ h, a h ≠ 0) (hca : ∀ h, a (c * h) = (starRingEnd ℂ) (a h)) :
    ∃ z : G → ℂ, (∀ h, exp (z h) = a h) ∧
      (∀ h, z (c * h) = (starRingEnd ℂ) (z h)) := by
  classical
  let e := Fintype.equivFin G
  have hc' (h : G) : c * (c * h) = h := by rw [← mul_assoc, hc, one_mul]
  have hne' (h : G) : e h ≠ e (c * h) := by
    intro he
    apply hne
    exact mul_right_cancel ((e.injective he).symm.trans (one_mul h).symm)
  refine ⟨fun h => if e h < e (c * h) then log (a h)
    else (starRingEnd ℂ) (log (a (c * h))), ?_, ?_⟩
  · intro h
    dsimp only
    split_ifs
    · exact exp_log (ha h)
    · rw [exp_conj, exp_log (ha _), hca, Complex.conj_conj]
  · intro h
    dsimp only
    simp only [hc']
    rcases lt_or_gt_of_ne (hne' h) with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]

theorem oma477654_arch_cocycle_add {G : Type} [Group G] (c : G) (hc : c * c = 1)
    (f : G → G → ℂ) (hf : ∀ g k h, f (g * k) h = f k (h * g) + f g h)
    (hcf : ∀ g h, f g (c * h) = (starRingEnd ℂ) (f g h)) :
    ∃ z : G → ℂ, (∀ h, z (c * h) = (starRingEnd ℂ) (z h)) ∧
      (∀ g h, z (h * g) - z h = f g h) := by
  have hf1 : f 1 1 = 0 := by
    simpa using hf 1 1 1
  have hn : (starRingEnd ℂ) (f c 1) = -f c 1 := by
    have hh := hf c c 1
    rw [hc, hf1, one_mul, ← mul_one c, hcf, mul_one] at hh
    exact eq_neg_of_add_eq_zero_left hh.symm
  refine ⟨fun h => f h 1 - f c 1 / 2, ?_, ?_⟩
  · intro h
    dsimp only
    rw [hf, one_mul, ← mul_one c, hcf, mul_one, map_sub, map_div₀, map_ofNat, hn]
    ring
  · intro g h
    dsimp only
    rw [hf, one_mul]
    ring

noncomputable def oma477654_cocycleMap {G : Type} [Group G] {A B : Rep.{0, 0, 0} ℤ G}
    (φ : A →+ B) (hφ : ∀ g a, φ (A.ρ g a) = B.ρ g (φ a)) :
    cocycles₁ A →+ cocycles₁ B where
  toFun f := ⟨fun g => φ (f g), (mem_cocycles₁_iff _).2 fun g h => by
    change φ ((f : G → A) (g * h)) =
      B.ρ g (φ ((f : G → A) h)) + φ ((f : G → A) g)
    exact (congrArg φ ((mem_cocycles₁_iff _).1 f.property g h)).trans
      (by rw [map_add, hφ]; rfl)⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    exact map_zero φ
  map_add' f k := by
    apply Subtype.ext
    funext g
    exact map_add φ _ _

theorem oma477654_cocycleMap_boundary {G : Type} [Group G] {A B : Rep.{0, 0, 0} ℤ G}
    (φ : A →+ B) (hφ : ∀ g a, φ (A.ρ g a) = B.ρ g (φ a))
    (f : cocycles₁ A) (hf : ⇑f ∈ coboundaries₁ A) :
    ⇑(oma477654_cocycleMap φ hφ f) ∈ coboundaries₁ B := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨φ a, ?_⟩
  funext g
  have hag : A.ρ g a - a = f g := congrFun ha g
  change B.ρ g (φ a) - φ a = φ (f g)
  rw [← hφ, ← map_sub, hag]

theorem oma477654_h1_injection {G : Type} [Group G] {A B : Rep.{0, 0, 0} ℤ G}
    (φ : A →+ B) (hφ : ∀ g a, φ (A.ρ g a) = B.ρ g (φ a))
    (hinj : ∀ f : cocycles₁ A,
      ⇑(oma477654_cocycleMap φ hφ f) ∈ coboundaries₁ B → ⇑f ∈ coboundaries₁ A) :
    ∃ F : H1 A →+ H1 B, Function.Injective F := by
  classical
  let p := (H1π A).hom.toAddMonoidHom
  let q := (H1π B).hom.toAddMonoidHom.comp (oma477654_cocycleMap φ hφ)
  have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have heq : ∀ f k, p f = p k ↔ q f = q k := by
    intro f k
    calc
      p f = p k ↔ p (f - k) = 0 := by rw [map_sub, sub_eq_zero]
      _ ↔ q (f - k) = 0 := by
        change (H1π A).hom (f - k) = 0 ↔
          (H1π B).hom (oma477654_cocycleMap φ hφ (f - k)) = 0
        rw [H1π_eq_zero_iff, H1π_eq_zero_iff]
        exact ⟨oma477654_cocycleMap_boundary φ hφ _, hinj _⟩
      _ ↔ q f = q k := by rw [map_sub, sub_eq_zero]
  have hps := hp
  choose r hr using hps
  let F : H1 A → H1 B := fun a => q (r a)
  have hF (a) : F (p a) = q a := (heq _ _).1 (hr (p a))
  refine ⟨{ toFun := F, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · simpa only [map_zero] using hF 0
  · intro a b
    obtain ⟨a, rfl⟩ := hp a
    obtain ⟨b, rfl⟩ := hp b
    change F (p a + p b) = F (p a) + F (p b)
    rw [← map_add p, hF, map_add q, hF, hF]
  · intro a b hab
    obtain ⟨a, rfl⟩ := hp a
    obtain ⟨b, rfl⟩ := hp b
    change F (p a) = F (p b) at hab
    rw [hF, hF] at hab
    exact (heq a b).2 hab

section Oma477654LogLattice

variable {G : Type} [Group G] {A : Rep ℤ G}

def oma477654_ev (e : A →+ Additive ℂˣ) (a : A) : ℂ :=
  ((e a).toMul : ℂ)

theorem oma477654_ev_zero (e : A →+ Additive ℂˣ) : oma477654_ev e 0 = 1 := by
  simp [oma477654_ev, map_zero]

theorem oma477654_ev_add (e : A →+ Additive ℂˣ) (a b : A) :
    oma477654_ev e (a + b) = oma477654_ev e a * oma477654_ev e b := by
  simp [oma477654_ev, map_add]

theorem oma477654_ev_neg (e : A →+ Additive ℂˣ) (a : A) :
    oma477654_ev e (-a) = (oma477654_ev e a)⁻¹ := by
  simp [oma477654_ev, map_neg]

theorem oma477654_ev_ne_zero (e : A →+ Additive ℂˣ) (a : A) :
    oma477654_ev e a ≠ 0 := (e a).toMul.ne_zero

def oma477654_logs (c : G) (e : A →+ Additive ℂˣ) :
    AddSubgroup ((G → ℂ) × A) where
  carrier := {p | (∀ h, p.1 (c * h) = (starRingEnd ℂ) (p.1 h)) ∧
    ∀ h, Complex.exp (p.1 h) = oma477654_ev e (A.ρ h p.2)}
  zero_mem' := by
    constructor
    · intro h
      exact (map_zero (starRingEnd ℂ)).symm
    · intro h
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
        map_zero, Complex.exp_zero, oma477654_ev_zero]
  add_mem' {p q} hp hq := by
    constructor
    · intro h
      change p.1 (c * h) + q.1 (c * h) = (starRingEnd ℂ) (p.1 h + q.1 h)
      rw [hp.1 h, hq.1 h, map_add]
    · intro h
      change Complex.exp (p.1 h + q.1 h) = oma477654_ev e (A.ρ h (p.2 + q.2))
      rw [Complex.exp_add, hp.2 h, hq.2 h, map_add, oma477654_ev_add]
  neg_mem' {p} hp := by
    constructor
    · intro h
      change -p.1 (c * h) = (starRingEnd ℂ) (-p.1 h)
      rw [hp.1 h, map_neg]
    · intro h
      change Complex.exp (-p.1 h) = oma477654_ev e (A.ρ h (-p.2))
      rw [Complex.exp_neg, hp.2 h, map_neg, oma477654_ev_neg]

def oma477654_translate (c : G) (e : A →+ Additive ℂˣ) (g : G) :
    oma477654_logs c e →+ oma477654_logs c e where
  toFun p := ⟨(fun h => p.val.1 (h * g), A.ρ g p.val.2), by
    constructor
    · intro h
      exact (congrArg p.val.1 (mul_assoc c h g)).trans (p.property.1 (h * g))
    · intro h
      have hmul :
          A.ρ (h * g) p.val.2 = A.ρ h (A.ρ g p.val.2) := by
        rw [map_mul]
        rfl
      simpa only [hmul] using p.property.2 (h * g)⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact map_zero (A.ρ g)
  map_add' p q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact map_add (A.ρ g) _ _

noncomputable def oma477654_logRep (c : G) (e : A →+ Additive ℂˣ) : Rep ℤ G :=
  Rep.of (X := oma477654_logs c e)
    { toFun := fun g => (oma477654_translate c e g).toIntLinearMap
      map_one' := by
        apply LinearMap.ext
        intro p
        apply Subtype.ext
        apply Prod.ext
        · funext h
          exact congrArg p.val.1 (mul_one h)
        · change A.ρ 1 p.val.2 = p.val.2
          rw [map_one]
          rfl
      map_mul' := by
        intro g k
        apply LinearMap.ext
        intro p
        apply Subtype.ext
        apply Prod.ext
        · funext h
          exact congrArg p.val.1 (mul_assoc h g k).symm
        · change A.ρ (g * k) p.val.2 = A.ρ g (A.ρ k p.val.2)
          rw [map_mul]
          rfl }

def oma477654_logProj (c : G) (e : A →+ Additive ℂˣ) :
    oma477654_logRep c e →+ A where
  toFun p := p.val.2
  map_zero' := rfl
  map_add' _ _ := rfl

theorem oma477654_logProj_equivariant (c : G) (e : A →+ Additive ℂˣ)
    (g : G) (p : oma477654_logRep c e) :
    oma477654_logProj c e ((oma477654_logRep c e).ρ g p) =
      A.ρ g (oma477654_logProj c e p) := rfl

end Oma477654LogLattice

theorem oma477654_log_h1_injection {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (c : G) (hc : c * c = 1) (hc1 : c ≠ 1)
    (e : A →+ Additive ℂˣ)
    (he : ∀ a, oma477654_ev e (A.ρ c a) = (starRingEnd ℂ) (oma477654_ev e a))
    (m : A) (hm : ∀ g, A.ρ g m = m) (hme : oma477654_ev e m = -1) :
    ∃ F : H1 (oma477654_logRep c e) →+ H1 A, Function.Injective F := by
  apply oma477654_h1_injection (oma477654_logProj c e)
    (oma477654_logProj_equivariant c e)
  intro f hf
  let B := oma477654_logRep c e
  have hco := (mem_cocycles₁_iff (⇑f)).1 f.property
  obtain ⟨z, hzc, hzd⟩ := oma477654_arch_cocycle_add c hc
    (fun g h => (f g).val.1 h) (fun g k h =>
      congrArg (fun p : B => p.val.1 h) (hco g k))
    (fun g h => (f g).property.1 h)
  obtain ⟨a, ha⟩ := hf
  have hag (g : G) : A.ρ g a - a = (f g).val.2 := congrFun ha g
  obtain ⟨y, hy, hyc⟩ := oma477654_conjugate_logs c hc hc1
    (fun h => oma477654_ev e (A.ρ h a)) (fun h => oma477654_ev_ne_zero e _)
    (by intro h; rw [map_mul]; exact he _)
  let w : G → ℂ := fun h => z h - y h
  have hw (g h : G) : Complex.exp (w (h * g)) = Complex.exp (w h) := by
    have hexp : Complex.exp (z (h * g) - z h) =
        oma477654_ev e (A.ρ h (A.ρ g a - a)) := by
      rw [hzd, hag, (f g).property.2]
    have hmul : A.ρ (h * g) a = A.ρ h (A.ρ g a) := by
      rw [map_mul]
      rfl
    rw [Complex.exp_sub, map_sub, sub_eq_add_neg, oma477654_ev_add, oma477654_ev_neg,
      ← hmul, ← hy, ← hy, ← div_eq_mul_inv] at hexp
    have hcross := (div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)).1 hexp
    dsimp only [w]
    rw [Complex.exp_sub, Complex.exp_sub]
    apply (div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)).2
    simpa only [mul_comm] using hcross
  have hw1 (h : G) : Complex.exp (w h) = Complex.exp (w 1) := by
    simpa only [one_mul] using hw h 1
  let r : ℝ := (w 1).re
  let s : ℂ := Complex.exp (w 1 - (r : ℂ))
  have hsconj : (starRingEnd ℂ) s = s := by
    have hh := hw1 (c * 1)
    have hwc : w (c * 1) = (starRingEnd ℂ) (w 1) := by
      simp only [w, hzc, hyc, map_sub]
    rw [hwc, Complex.exp_conj] at hh
    dsimp only [s]
    rw [← Complex.exp_conj, map_sub, Complex.conj_ofReal, Complex.exp_sub,
      Complex.exp_sub, Complex.exp_conj, hh]
  have hsnorm : ‖s‖ = 1 := by
    rw [Complex.norm_exp]
    simp [r]
  have hs : s = 1 ∨ s = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    have hh := Complex.mul_conj s
    rw [hsconj, Complex.normSq_eq_norm_sq, hsnorm, one_pow, Complex.ofReal_one] at hh
    simpa only [pow_two, one_mul] using hh
  let v : G → ℂ := fun h => z h - (r : ℂ)
  have hv (h : G) : Complex.exp (v h) = s * oma477654_ev e (A.ρ h a) := by
    rw [← hy]
    calc
      Complex.exp (v h) = Complex.exp (w h - (r : ℂ) + y h) := by
        congr 1
        dsimp only [v, w]
        ring
      _ = _ := by
        simp only [s, Complex.exp_add, Complex.exp_sub, hw1]
  have hvc (h : G) : v (c * h) = (starRingEnd ℂ) (v h) := by
    simp only [v, hzc, map_sub, Complex.conj_ofReal]
  have hb : ∃ b : A, (∀ h, Complex.exp (v h) = oma477654_ev e (A.ρ h b)) ∧
      ∀ g, A.ρ g b - b = (f g).val.2 := by
    rcases hs with hs | hs
    · exact ⟨a, fun h => by simpa [hs] using hv h, hag⟩
    · refine ⟨a + m, ?_, ?_⟩
      · intro h
        rw [map_add, oma477654_ev_add, hm, hme, hv, hs, mul_comm]
      · intro g
        rw [map_add, hm]
        calc
          _ = A.ρ g a - a := by abel
          _ = _ := hag g
  obtain ⟨b, hb, hbg⟩ := hb
  refine ⟨⟨(v, b), ⟨hvc, hb⟩⟩, ?_⟩
  funext g
  apply Subtype.ext
  apply Prod.ext
  · funext h
    change v (h * g) - v h = (f g).val.1 h
    simpa only [v, sub_sub_sub_cancel_right] using hzd g h
  · exact hbg g

open OMA.S_mo_477654

theorem oma477654_complex_conjugation (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] [IsAbelianGalois ℚ K] (w : NumberField.InfinitePlace K) :
    ∃ c : K ≃ₐ[ℚ] K, c * c = 1 ∧ c ≠ 1 ∧
      ∀ x : K, w.embedding (c x) = (starRingEnd ℂ) (w.embedding x) := by
  let e := w.embedding.toRatAlgHom
  letI : Algebra K ℂ := e.toAlgebra
  let : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  let γ := (starRingEnd ℂ).toRatAlgHom
  let c₀ := γ.restrictNormal K
  have hc₀ (x : K) : w.embedding (c₀ x) = (starRingEnd ℂ) (w.embedding x) :=
    γ.restrictNormal_commutes K x
  have hi : Function.Involutive c₀ := by
    intro x
    apply w.embedding.injective
    rw [hc₀, hc₀, Complex.conj_conj]
  let c := AlgEquiv.ofBijective c₀ hi.bijective
  have hc (x : K) : w.embedding (c x) = (starRingEnd ℂ) (w.embedding x) := hc₀ x
  refine ⟨c, ?_, ?_, hc⟩
  · ext x
    apply w.embedding.injective
    change w.embedding (c (c x)) = w.embedding x
    rw [hc, hc, Complex.conj_conj]
  · intro h
    have hrs : (NumberField.InfinitePlace.mk w.embedding).IsReal := by
      apply NumberField.InfinitePlace.isReal_mk_iff.2
      apply NumberField.ComplexEmbedding.isReal_iff.2
      ext x
      change (starRingEnd ℂ) (w.embedding x) = w.embedding x
      simpa only [h, AlgEquiv.one_apply] using (hc x).symm
    have hh := NumberField.IsTotallyComplex.isComplex (NumberField.InfinitePlace.mk w.embedding)
    exact (NumberField.InfinitePlace.isComplex_iff.mp hh)
      (NumberField.InfinitePlace.isReal_iff.mp hrs)

noncomputable def oma477654_unitValue (K : Type) [Field K] [NumberField K] :
    unitRepresentation K →+ Additive Kˣ :=
  (Units.map (algebraMap (NumberField.RingOfIntegers K) K).toMonoidHom).toAdditive

theorem oma477654_unitValue_equivariant (K : Type) [Field K] [NumberField K]
    (g : K ≃ₐ[ℚ] K) (u : unitRepresentation K) :
    ((oma477654_unitValue K ((unitRepresentation K).ρ g u)).toMul : K) =
      g ((oma477654_unitValue K u).toMul : K) := rfl

theorem oma477654_card_dvd_of_injective {A B : Type} [AddGroup A] [AddGroup B]
    (f : A →+ B) (hf : Function.Injective f) : Nat.card A ∣ Nat.card B := by
  let e : A ≃+ f.range := AddEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), by
      intro b
      obtain ⟨a, ha⟩ := b.property
      exact ⟨a, Subtype.ext ha⟩⟩
  rw [Nat.card_congr e.toEquiv]
  exact ⟨f.range.index, by rw [mul_comm, AddSubgroup.index_mul_card]⟩

theorem oma477654_delta_cocycle {G : Type} [Group G] (A : Rep ℤ G) (a : A) :
    (d₀₁ A).hom a ∈ cocycles₁ A := by
  apply (mem_cocycles₁_iff _).2
  intro g h
  change A.ρ (g * h) a - a = A.ρ g (A.ρ h a - a) + (A.ρ g a - a)
  rw [map_mul, map_sub]
  change A.ρ g (A.ρ h a) - a = A.ρ g (A.ρ h a) - A.ρ g a + (A.ρ g a - a)
  abel

noncomputable def oma477654_dualAction {G : Type} [CommGroup G] (A : Rep ℤ G) :
    G →* Module.End ℤ (Module.Dual ℤ A) := by
  let T (g : G) : Module.End ℤ (Module.Dual ℤ A) :=
    { toFun := fun f => (f.toAddMonoidHom.comp (A.ρ g).toAddMonoidHom).toIntLinearMap
      map_add' := by
        intro f h
        apply LinearMap.ext
        intro x
        rfl
      map_smul' := by
        intro n f
        apply LinearMap.ext
        intro x
        rfl }
  refine { toFun := T, map_one' := ?_, map_mul' := ?_ }
  · apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (A.ρ (1 : G) x) = f x
    exact congrArg f (DFunLike.congr_fun (map_one A.ρ) x)
  · intro g h
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (A.ρ (g * h) x) = f (A.ρ h (A.ρ g x))
    exact congrArg f (DFunLike.congr_fun
      ((congrArg A.ρ (mul_comm g h)).trans (map_mul A.ρ h g)) x)

theorem oma477654_dualAction_apply {G : Type} [CommGroup G] (A : Rep ℤ G)
    (g : G) (f : Module.Dual ℤ A) (x : A) :
    oma477654_dualAction A g f x = f (A.ρ g x) := rfl

theorem oma477654_groupRing_ann {G : Type} [CommGroup G] [Fintype G]
    (A : Rep ℤ G) (b : MonoidAlgebra ℤ G)
    (hAnn : ∀ a : G → ℤ, (∀ x : A, ∑ g, a g • A.ρ g x = 0) →
      (Fintype.card G : ℤ) ∣ ∑ g, a g)
    (h : ∀ f : Module.Dual ℤ A,
      MonoidAlgebra.lift ℤ (Module.End ℤ (Module.Dual ℤ A)) G
        (oma477654_dualAction A) b f = 0)
    (hsep : ∀ x : A, (∀ f : Module.Dual ℤ A, f x = 0) → x = 0) :
    (Fintype.card G : ℤ) ∣ MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) b := by
  classical
  have hb : (∑ g : G, MonoidAlgebra.single g (b.coeff g)) = b := by
    ext g
    simp
  have he : MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) b = ∑ g : G, b.coeff g := by
    conv_lhs => rw [← hb, map_sum]
    simp only [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
  rw [he]
  apply hAnn
  intro x
  apply hsep
  intro f
  let ρ := MonoidAlgebra.lift ℤ (Module.End ℤ (Module.Dual ℤ A)) G
    (oma477654_dualAction A)
  have hf : ρ b f x = 0 := congrArg (fun z : Module.Dual ℤ A => z x) (h f)
  have hr (g : G) : ρ (MonoidAlgebra.single g (b.coeff g)) f x =
      b.coeff g • f (A.ρ g x) := by
    change MonoidAlgebra.lift ℤ _ G (oma477654_dualAction A)
      (MonoidAlgebra.single g (b.coeff g)) f x = _
    rw [MonoidAlgebra.lift_single]
    change b.coeff g • (oma477654_dualAction A g f x) = _
    rw [oma477654_dualAction_apply]
  rw [← hb, map_sum] at hf
  simpa only [map_sum, map_zsmul, LinearMap.sum_apply, hr] using hf

set_option maxHeartbeats 1400000 in
theorem oma477654_smith_index {G : Type} [CommGroup G] [Fintype G]
    (A : Rep ℤ G) [Module.Free ℤ A] [Module.Finite ℤ A] [Finite (H1 A)]
    (hfix : ∀ x : A, (∀ g, A.ρ g x = x) → x = 0)
    (hAnn : ∀ a : G → ℤ, (∀ x : A, ∑ g, a g • A.ρ g x = 0) →
      (Fintype.card G : ℤ) ∣ ∑ g, a g) :
    Fintype.card G ∣ Nat.card (H1 A) := by
  classical
  let d : A →ₗ[ℤ] (G → A) := (d₀₁ A).hom.toAddMonoidHom.toIntLinearMap
  have hd : Function.Injective d := by
    apply (LinearMap.ker_eq_bot).1
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply hfix
    intro g
    have hg := congrFun (LinearMap.mem_ker.mp hx) g
    exact sub_eq_zero.mp hg
  let b₀ := Module.Free.chooseBasis ℤ (G → A)
  obtain ⟨r, S⟩ := Submodule.smithNormalForm b₀ d.range
  let E := LinearEquiv.ofInjective d hd
  let b := S.bN.map E.symm
  let v (i : Fin r) := S.bM (S.f i)
  let a := S.a
  have hdv (i : Fin r) : d (b i) = a i • v i := by
    change d (E.symm (S.bN i)) = _
    exact (congrArg Subtype.val (E.apply_symm_apply (S.bN i))).trans (S.snf i)
  have ha (i : Fin r) : a i ≠ 0 := by
    intro hz
    have h := hdv i
    rw [hz, zero_smul, ← map_zero d] at h
    exact b.ne_zero i (hd h)
  have hv (i : Fin r) : v i ∈ cocycles₁ A := by
    have hc : a i • v i ∈ cocycles₁ A := by
      rw [← hdv]
      exact oma477654_delta_cocycle A (b i)
    apply (mem_cocycles₁_iff _).2
    intro g h
    have hh := (mem_cocycles₁_iff _).1 hc g h
    change a i • v i (g * h) = A.ρ g (a i • v i h) + a i • v i g at hh
    rw [map_zsmul, ← smul_add] at hh
    exact (smul_right_injective A (ha i)) hh
  let ℓ := b.coord
  let φ (i : Fin r) := S.bM.coord (S.f i)
  have hφ (i j : Fin r) : φ i (v j) = if i = j then 1 else 0 := by
    simp only [φ, v, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, S.f.injective.eq_iff, eq_comm]
  have hφd (i : Fin r) (x : A) : φ i (d x) = a i * ℓ i x := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hdv, smul_smul, hφ]
    simp [zsmul_eq_mul, mul_ite, mul_comm, Module.Basis.coord_apply, ℓ]
  let R := MonoidAlgebra ℤ G
  let ε : R →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)
  let σ : R →ₐ[ℤ] Module.End ℤ (Module.Dual ℤ A) :=
    MonoidAlgebra.lift ℤ _ G (oma477654_dualAction A)
  let : Module R (Module.Dual ℤ A) := Module.compHom _ σ.toRingHom
  let q (j : Fin r) (g : G) : Module.Dual ℤ A :=
    (φ j).comp (LinearMap.single ℤ (fun _ : G => A) g)
  let B : Matrix (Fin r) (Fin r) R := fun i j =>
    algebraMap ℤ R (if i = j then a j else 0) -
      ∑ g : G, q j g (b i) • (MonoidAlgebra.of ℤ G g - 1)
  have hε : ε.toRingHom.mapMatrix B = Matrix.diagonal a := by
    ext i j
    change ε (B i j) = Matrix.diagonal a i j
    have hεg (g : G) : ε (MonoidAlgebra.of ℤ G g) = 1 := by
      change MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) (MonoidAlgebra.of ℤ G g) = 1
      rw [MonoidAlgebra.lift_of]
      rfl
    simp only [B, map_sub, map_sum, map_zsmul, AlgHom.commutes, hεg, map_one,
      sub_self, smul_zero, Finset.sum_const_zero, sub_zero, Matrix.diagonal_apply]
    change (if i = j then a j else 0) = if i = j then a i else 0
    split_ifs with h
    · subst j
      rfl
    · rfl
  have hB (j : Fin r) : (∑ i, B i j • ℓ i) = (0 : Module.Dual ℤ A) := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.zero_apply]
    change (∑ i, (σ (B i j)) (ℓ i) x) = 0
    have hσg (g : G) : σ (MonoidAlgebra.of ℤ G g) = oma477654_dualAction A g := by
      change ((MonoidAlgebra.lift ℤ _ G) (oma477654_dualAction A))
        (MonoidAlgebra.of ℤ G g) = _
      exact MonoidAlgebra.lift_of _ _
    have hsplit (y : G → A) : (∑ g : G, Pi.single g (y g)) = y := by
      ext g
      simp [Pi.single_apply, Finset.sum_ite_eq']
    have hterm (g : G) (y : A) :
        (∑ i, q j g (b i) * ℓ i y) = q j g y := by
      calc
        _ = ∑ i, q j g (b.repr y i • b i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_zsmul, zsmul_eq_mul, mul_comm] <;> rfl
        _ = _ := by rw [← map_sum, b.sum_repr]
    have hsum : (∑ g : G, q j g (d x g)) = φ j (d x) := by
      conv_rhs => rw [← hsplit (d x)]
      simp [q]
    have hΔ (g : G) (f : Module.Dual ℤ A) :
        σ (MonoidAlgebra.of ℤ G g - 1) f x = f (d x g) := by
      rw [map_sub, hσg, map_one, LinearMap.sub_apply, LinearMap.sub_apply,
        Module.End.one_apply, oma477654_dualAction_apply]
      change f (A.ρ g x) - f x = f (A.ρ g x - x)
      rw [map_sub]
    have hrow (i : Fin r) :
        σ (B i j) (ℓ i) x = (if i = j then a j else 0) * ℓ i x -
          ∑ g : G, q j g (b i) * ℓ i (d x g) := by
      change σ (algebraMap ℤ R (if i = j then a j else 0) -
        ∑ g : G, q j g (b i) • (MonoidAlgebra.of ℤ G g - 1)) (ℓ i) x = _
      rw [map_sub, map_sum, AlgHom.commutes, LinearMap.sub_apply, LinearMap.sub_apply,
        Module.algebraMap_end_apply, LinearMap.smul_apply, zsmul_eq_mul]
      congr 1
      simp only [LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro g _
      rw [map_zsmul]
      change (q j g (b i)) • (σ (MonoidAlgebra.of ℤ G g - 1) (ℓ i) x) = _
      rw [hΔ, zsmul_eq_mul]
      rfl
    simp only [hrow, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i g => q j g (b i) * ℓ i (d x g))]
    simp only [hterm, hsum, hφd, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, sub_self]
  have hzero := oma477654_det_annihilates ℓ B hB
  have hzero' (f : Module.Dual ℤ A) : σ B.det f = 0 := by
    have hf : (∑ i, f (b i) • ℓ i) = f := by
      ext x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul]
      calc
        _ = ∑ i, f (b.repr x i • b i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_zsmul, zsmul_eq_mul, mul_comm] <;> rfl
        _ = _ := by rw [← map_sum, b.sum_repr]
    rw [← hf, map_sum]
    simp only [map_zsmul]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show σ B.det (ℓ i) = 0 from hzero i, smul_zero]
  have hsep (x : A) (hx : ∀ f : Module.Dual ℤ A, f x = 0) : x = 0 := by
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show b.repr x i = 0 from hx (b.coord i), zero_smul]
  have hdet := oma477654_groupRing_ann A B.det hAnn hzero' hsep
  change (Fintype.card G : ℤ) ∣ ε.toRingHom B.det at hdet
  rw [ε.toRingHom.map_det, hε, Matrix.det_diagonal] at hdet
  have hprod : Fintype.card G ∣ ∏ i, (a i).natAbs := by
    have hy := Int.natAbs_dvd_natAbs.2 hdet
    change Fintype.card G ∣ Int.natAbsHom (∏ i, a i) at hy
    rw [map_prod] at hy
    exact hy
  let p : (cocycles₁ A) →+ H1 A := (H1π A).hom.toAddMonoidHom
  have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective _).1 inferInstance
  let t : cocycles₁ A →+ (∀ i : Fin r, ZMod (a i).natAbs) :=
    { toFun := fun f i => (φ i (f : G → A) : ZMod (a i).natAbs)
      map_zero' := by
        funext i
        change (↑(φ i 0) : ZMod (a i).natAbs) = 0
        simp
      map_add' := by
        intro f k
        funext i
        change (↑(φ i ((f : G → A) + (k : G → A))) : ZMod (a i).natAbs) =
          ↑(φ i (f : G → A)) + ↑(φ i (k : G → A))
        simp }
  have htk : p.ker ≤ t.ker := by
    intro f hf
    obtain ⟨x, hx⟩ := (H1π_eq_zero_iff f).1 (AddMonoidHom.mem_ker.mp hf)
    change d x = (f : G → A) at hx
    apply AddMonoidHom.mem_ker.mpr
    funext i
    change (↑(φ i (f : G → A)) : ZMod (a i).natAbs) = 0
    rw [← hx, hφd, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs,
      Int.natAbs_natCast, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have ht : Function.Surjective t := by
    intro u
    have hu (i : Fin r) : ∃ z : ℤ, (z : ZMod (a i).natAbs) = u i :=
      ZMod.intCast_surjective (u i)
    choose z hz using hu
    refine ⟨∑ i, z i • (⟨v i, hv i⟩ : cocycles₁ A), ?_⟩
    funext i
    change (↑(φ i (↑(∑ k, z k • (⟨v k, hv k⟩ : cocycles₁ A)) : G → A)) :
      ZMod (a i).natAbs) = u i
    change (↑(φ i ((cocycles₁ A).subtype (∑ k, z k • (⟨v k, hv k⟩ : cocycles₁ A)))) :
      ZMod (a i).natAbs) = u i
    simp only [map_sum, map_zsmul, Submodule.subtype_apply, hφ]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', hz]
  let eQ := QuotientAddGroup.quotientKerEquivOfSurjective p hp
  let tQ := QuotientAddGroup.lift p.ker t htk
  let T := tQ.comp eQ.symm.toAddMonoidHom
  have hT : Function.Surjective T := by
    intro u
    obtain ⟨x, rfl⟩ := ht u
    let xQ : _ ⧸ p.ker := QuotientAddGroup.mk x
    refine ⟨eQ xQ, ?_⟩
    change tQ (eQ.symm (eQ xQ)) = t x
    rw [AddEquiv.symm_apply_apply]
    rfl
  have : ∀ i : Fin r, NeZero (a i).natAbs :=
    fun i => ⟨fun h => ha i (Int.natAbs_eq_zero.mp h)⟩
  have hcard : Nat.card (∀ i : Fin r, ZMod (a i).natAbs) =
      ∏ i, (a i).natAbs := by
    rw [Nat.card_pi]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [← hcard] at hprod
  refine hprod.trans ?_
  let e := QuotientAddGroup.quotientKerEquivOfSurjective T hT
  rw [← Nat.card_congr e.toEquiv]
  exact ⟨Nat.card T.ker, (AddSubgroup.index_mul_card T.ker).symm⟩

section Oma477654Periods

variable {G : Type} [Group G] {A : Rep ℤ G}

noncomputable def oma477654_period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem oma477654_period_ne : oma477654_period ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

theorem oma477654_conj_period :
    (starRingEnd ℂ) oma477654_period = -oma477654_period := by
  simp [oma477654_period, map_mul, Complex.conj_I, map_ofNat]

def oma477654_periodCoeffs (c : G) : Submodule ℤ (G → ℤ) where
  carrier := {n | ∀ h, n (c * h) = -n h}
  zero_mem' := by simp
  add_mem' {n m} hn hm := by
    intro h
    change n (c * h) + m (c * h) = -(n h + m h)
    rw [hn h, hm h, neg_add]
  smul_mem' r n hn := by
    intro h
    change r • n (c * h) = -(r • n h)
    rw [hn h, smul_neg]

noncomputable def oma477654_periodLift (c : G) (e : A →+ Additive ℂˣ) :
    oma477654_periodCoeffs c →+ oma477654_logRep c e where
  toFun n := ⟨(fun h => (n.val h : ℂ) * oma477654_period, 0), by
    constructor
    · intro h
      have hh : n.val (c * h) = -n.val h := n.property h
      simp only [hh, Int.cast_neg, map_mul, map_intCast, oma477654_conj_period,
        neg_mul, mul_neg]
    · intro h
      rw [map_zero, oma477654_ev_zero, Complex.exp_eq_one_iff]
      exact ⟨n.val h, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · funext h
      change ((0 : ℤ) : ℂ) * oma477654_period = 0
      simp
    · rfl
  map_add' n m := by
    apply Subtype.ext
    apply Prod.ext
    · funext h
      change ((n.val h + m.val h : ℤ) : ℂ) * oma477654_period =
        (n.val h : ℂ) * oma477654_period + (m.val h : ℂ) * oma477654_period
      rw [Int.cast_add, add_mul]
    · exact zero_add 0 |>.symm

def oma477654_logAt (c : G) (e : A →+ Additive ℂˣ) (h : G) :
    oma477654_logRep c e →+ ℂ where
  toFun z := z.val.1 h
  map_zero' := rfl
  map_add' _ _ := rfl

theorem oma477654_logAt_action (c : G) (e : A →+ Additive ℂˣ) (g h : G)
    (z : oma477654_logRep c e) :
    oma477654_logAt c e h ((oma477654_logRep c e).ρ g z) =
      oma477654_logAt c e (h * g) z := rfl

theorem oma477654_logAt_sep (c : G) (e : A →+ Additive ℂˣ)
    (he : Function.Injective (oma477654_ev e))
    (p q : oma477654_logRep c e)
    (h : ∀ g, oma477654_logAt c e g p = oma477654_logAt c e g q) : p = q := by
  apply Subtype.ext
  apply Prod.ext
  · exact funext h
  · apply he
    have hp := p.property.2 1
    have hq := q.property.2 1
    rw [map_one] at hp hq
    exact hp.symm.trans ((congrArg Complex.exp (h 1)).trans hq)

theorem oma477654_logFree (c : G) [Finite G] (e : A →+ Additive ℂˣ)
    [hfinite : Module.Finite ℤ (oma477654_logRep c e)] (he : Function.Injective (oma477654_ev e)) :
    Module.Free ℤ (oma477654_logRep c e) := by
  have : Module.IsTorsionFree ℤ (oma477654_logRep c e) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r p h
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      apply oma477654_logAt_sep c e he
      intro g
      apply smul_right_injective ℂ hr
      change r • (oma477654_logAt c e g p) = r • (oma477654_logAt c e g 0)
      rw [← map_zsmul, h, map_zero, smul_zero]
  exact Module.free_of_finite_type_torsion_free'

theorem oma477654_logFinite (c : G) [Finite G] (hc : c * c = 1) (hc1 : c ≠ 1)
    (e : A →+ Additive ℂˣ) [hfinite : Module.Finite ℤ A]
    (he : ∀ a, oma477654_ev e (A.ρ c a) = (starRingEnd ℂ) (oma477654_ev e a)) :
    Module.Finite ℤ (oma477654_logRep c e) := by
  classical
  let := Fintype.ofFinite G
  let f := (oma477654_periodLift c e).toIntLinearMap
  let p : oma477654_logRep c e →ₗ[ℤ] A := (oma477654_logProj c e).toIntLinearMap
  have hsurj : Function.Surjective p := by
    intro a
    obtain ⟨z, hz, hzc⟩ := oma477654_conjugate_logs c hc hc1
      (fun h => oma477654_ev e (A.ρ h a)) (fun h => oma477654_ev_ne_zero e _)
      (by intro h; rw [map_mul]; exact he _)
    exact ⟨⟨(z, a), hzc, hz⟩, rfl⟩
  refine Module.Finite.of_exact (f := f) (g := p) ?_ hsurj
  intro z
  constructor
  · intro hz
    change z.val.2 = 0 at hz
    have hexp (h : G) : Complex.exp (z.val.1 h) = 1 := by
      rw [z.property.2, hz, map_zero, oma477654_ev_zero]
    choose n hn using fun h => Complex.exp_eq_one_iff.1 (hexp h)
    have hnc (h : G) : n (c * h) = -n h := by
      have hh := z.property.1 h
      rw [hn, hn, map_mul, map_intCast] at hh
      change (↑(n (c * h)) : ℂ) * oma477654_period =
        (↑(n h) : ℂ) * (starRingEnd ℂ) oma477654_period at hh
      have hh' : (↑(n (c * h)) : ℂ) * oma477654_period =
          (↑(-n h) : ℂ) * oma477654_period := by
        simpa only [oma477654_conj_period, mul_neg, Int.cast_neg, neg_mul] using hh
      exact_mod_cast (mul_right_cancel₀ oma477654_period_ne hh')
    refine ⟨⟨n, hnc⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext (funext fun h => (hn h).symm) hz.symm
  · rintro ⟨n, rfl⟩
    rfl

theorem oma477654_period_symm {G : Type} [Group G] [Fintype G]
    {A : Rep ℤ G} (c : G) (hc : c * c = 1) (e : A →+ Additive ℂˣ)
    (a : G → ℤ) (ha : ∀ z : oma477654_logRep c e,
      ∑ g, a g • (oma477654_logRep c e).ρ g z = 0) (h : G) :
    a (c * h) = a h := by
  classical
  let n (k : G) : ℤ := (if k = h then 1 else 0) - (if k = c * h then 1 else 0)
  have hc' (k : G) : c * (c * k) = k := by rw [← mul_assoc, hc, one_mul]
  have hnc (k : G) : n (c * k) = -n k := by
    have hh : c * k = h ↔ k = c * h := by
      constructor
      · intro hh
        simpa only [hc'] using congrArg (c * ·) hh
      · rintro rfl
        exact hc' h
    have hh' : c * k = c * h ↔ k = h :=
      ⟨mul_left_cancel, congrArg (c * ·)⟩
    simp only [n, hh, hh']
    omega
  let z := oma477654_periodLift c e ⟨n, hnc⟩
  have hz := congrArg (oma477654_logAt c e 1) (ha z)
  simp only [map_sum, map_zsmul, map_zero, oma477654_logAt_action, one_mul] at hz
  change (∑ g : G, a g • ((n g : ℂ) * oma477654_period)) = 0 at hz
  simp only [n, Int.cast_sub, sub_mul, zsmul_sub, Finset.sum_sub_distrib,
    Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hz
  rw [sub_eq_zero, zsmul_eq_mul, zsmul_eq_mul] at hz
  exact_mod_cast (mul_right_cancel₀ oma477654_period_ne hz).symm

end Oma477654Periods

section Oma477654NumberField

open NumberField
open NumberField.Units.dirichletUnitTheorem

variable {K : Type} [Field K] [NumberField K]

noncomputable def oma477654_embedUnits (w : InfinitePlace K) :
    unitRepresentation K →+ Additive ℂˣ :=
  (Units.map w.embedding.toMonoidHom).toAdditive.comp (oma477654_unitValue K)

theorem oma477654_ev_action (w : InfinitePlace K) (g : K ≃ₐ[ℚ] K) (u : unitRepresentation K) :
    oma477654_ev (oma477654_embedUnits w) ((unitRepresentation K).ρ g u) =
      w.embedding (g ((oma477654_unitValue K u).toMul : K)) := rfl

theorem oma477654_ev_injective (w : InfinitePlace K) :
    Function.Injective (oma477654_ev (oma477654_embedUnits w)) := by
  change Function.Injective (fun x : Additive (RingOfIntegers K)ˣ =>
    w.embedding (algebraMap (RingOfIntegers K) K (x.toMul : RingOfIntegers K)))
  intro x y h
  exact Units.ext ((FaithfulSMul.algebraMap_injective (RingOfIntegers K) K)
    (w.embedding.injective h))

theorem oma477654_log_real_sum [IsAbelianGalois ℚ K] (w : InfinitePlace K) (c : K ≃ₐ[ℚ] K)
    [Fintype (K ≃ₐ[ℚ] K)] (z : oma477654_logRep c (oma477654_embedUnits w)) :
    (∑ g : K ≃ₐ[ℚ] K, (oma477654_logAt c (oma477654_embedUnits w) g z).re) = 0 := by
  apply Real.exp_injective
  rw [Real.exp_zero, Real.exp_sum]
  simp_rw [← Complex.norm_exp]
  change (∏ g : K ≃ₐ[ℚ] K, ‖Complex.exp (z.val.1 g)‖) = 1
  simp_rw [z.property.2, oma477654_ev_action]
  rw [← norm_prod, ← map_prod]
  let u : (RingOfIntegers K)ˣ := z.val.2
  let x := algebraMap (RingOfIntegers K) K (u : RingOfIntegers K)
  change ‖w.embedding (∏ g : K ≃ₐ[ℚ] K, g x)‖ = 1
  have hn : (algebraMap ℚ K) (Algebra.norm ℚ x) = ∏ g : K ≃ₐ[ℚ] K, g x := by
    convert Algebra.norm_eq_prod_automorphisms ℚ x using 1
    all_goals (congr 1; ext g; simp)
  rw [← hn]
  rw [show w.embedding (algebraMap ℚ K (Algebra.norm ℚ x)) =
    ((Algebra.norm ℚ x : ℚ) : ℂ) from w.embedding.toRatAlgHom.commutes _]
  rw [Complex.norm_ratCast, ← Rat.cast_abs, NumberField.Units.norm K u, Rat.cast_one]

theorem oma477654_log_invariants [IsAbelianGalois ℚ K] (w : InfinitePlace K) (c : K ≃ₐ[ℚ] K)
    [Fintype (K ≃ₐ[ℚ] K)] (z : oma477654_logRep c (oma477654_embedUnits w))
    (hz : ∀ g, (oma477654_logRep c (oma477654_embedUnits w)).ρ g z = z) : z = 0 := by
  let e := oma477654_embedUnits w
  have hconst (g : K ≃ₐ[ℚ] K) : oma477654_logAt c e g z = oma477654_logAt c e 1 z := by
    have hh := congrArg (oma477654_logAt c e 1) (hz g)
    change z.val.1 (1 * g) = z.val.1 1 at hh
    change z.val.1 g = z.val.1 1
    rwa [one_mul] at hh
  have hre : (∑ g : K ≃ₐ[ℚ] K, (oma477654_logAt c e g z).re) = 0 :=
    oma477654_log_real_sum w c z
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hre
  have h1r := (mul_eq_zero.mp hre).resolve_left (by exact_mod_cast
    (Fintype.card_ne_zero : Fintype.card (K ≃ₐ[ℚ] K) ≠ 0))
  have h1i : (oma477654_logAt c e 1 z).im = 0 := by
    have hc := (hconst (c * 1)).symm.trans (z.property.1 1)
    have hh := congrArg Complex.im hc
    change _ = -(oma477654_logAt c e 1 z).im at hh
    linarith
  apply oma477654_logAt_sep _ _ (oma477654_ev_injective w)
  intro g
  rw [hconst, map_zero]
  exact Complex.ext h1r h1i

theorem oma477654_arch_place_fiber (w : InfinitePlace K) (c : K ≃ₐ[ℚ] K)
    (hc : ∀ x : K, w.embedding (c x) = (starRingEnd ℂ) (w.embedding x))
    (g h : K ≃ₐ[ℚ] K)
    (hh : InfinitePlace.mk (w.embedding.comp h.toRingHom) =
      InfinitePlace.mk (w.embedding.comp g.toRingHom)) : h = g ∨ h = c * g := by
  rcases InfinitePlace.mk_eq_iff.1 hh.symm with hh | hh
  · left
    ext x
    exact w.embedding.injective (DFunLike.congr_fun hh x).symm
  · right
    ext x
    apply w.embedding.injective
    exact (DFunLike.congr_fun hh x).symm.trans (hc (g x)).symm

theorem oma477654_log_annihilator [IsAbelianGalois ℚ K] [IsTotallyComplex K]
    (w : InfinitePlace K) (c : K ≃ₐ[ℚ] K) (hc : c * c = 1) (hc1 : c ≠ 1)
    (hcx : ∀ x : K, w.embedding (c x) = (starRingEnd ℂ) (w.embedding x))
    [Fintype (K ≃ₐ[ℚ] K)] (a : (K ≃ₐ[ℚ] K) → ℤ)
    (ha : ∀ z : oma477654_logRep c (oma477654_embedUnits w),
      ∑ g, a g • (oma477654_logRep c (oma477654_embedUnits w)).ρ g z = 0) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℤ) ∣ ∑ g, a g := by
  classical
  let G := K ≃ₐ[ℚ] K
  let e := oma477654_embedUnits w
  have hsymm := oma477654_period_symm c hc e a ha
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset G) a
    ⟨1, Finset.mem_univ _⟩
  let place (h : G) := InfinitePlace.mk (w.embedding.comp h.toRingHom)
  obtain ⟨u, hu⟩ := exists_unit K (place m)
  let x := algebraMap (RingOfIntegers K) K (u : RingOfIntegers K)
  obtain ⟨v, hv, hvc⟩ := oma477654_conjugate_logs c hc hc1
    (fun g : G => w.embedding (g x)) (fun g => by
      exact (map_ne_zero w.embedding).2 ((map_ne_zero g).2
        (oma477654_unitValue K (Additive.ofMul u)).toMul.ne_zero))
    (fun g => hcx (g x))
  let z : oma477654_logRep c e := ⟨(v, Additive.ofMul u), hvc, hv⟩
  have hsum : (∑ g : G, (v g).re) = 0 := oma477654_log_real_sum w c z
  have hw : (∑ g : G, (a g : ℝ) * (v g).re) = 0 := by
    have hh := congrArg (oma477654_logAt c e 1) (ha z)
    simp only [map_sum, map_zsmul, map_zero] at hh
    change (∑ g : G, a g • v g) = 0 at hh
    have hr := congrArg Complex.reAddGroupHom hh
    simpa [map_sum, map_zsmul, zsmul_eq_mul] using hr
  have hneg (g : G) (hg : a g < a m) : (v g).re < 0 := by
    have hplace : place g ≠ place m := by
      intro h
      rcases oma477654_arch_place_fiber w c hcx m g h with rfl | rfl
      · exact (lt_irrefl _ hg)
      · exact (lt_irrefl _ (hsymm m ▸ hg))
    have hh := hu (place g) hplace
    have heq : Real.exp (v g).re = (place g) x := by
      rw [← Complex.norm_exp, hv]
      rfl
    change Real.log ((place g) x) < 0 at hh
    rwa [← heq, Real.log_exp] at hh
  have hevery (g : G) : a g = a m := by
    by_contra hne
    have hlt : a g < a m := lt_of_le_of_ne (hm _ (Finset.mem_univ _)) hne
    have hh : (∑ k : G, ((a m : ℝ) - (a k : ℝ)) * (v k).re) < 0 := by
      apply Finset.sum_neg'
      · intro k _
        rcases lt_or_eq_of_le (hm k (Finset.mem_univ _)) with hk | hk
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hk.le))
            (hneg k hk).le
        · simp [hk]
      · refine ⟨g, Finset.mem_univ _, ?_⟩
        exact mul_neg_of_pos_of_neg (sub_pos.mpr (by exact_mod_cast hlt)) (hneg g hlt)
    rw [show (∑ k : G, ((a m : ℝ) - (a k : ℝ)) * (v k).re) = 0 by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hw,
        mul_zero, sub_zero]] at hh
    exact (lt_irrefl _ hh)
  simp only [hevery, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact dvd_mul_right _ _

end Oma477654NumberField

set_option maxHeartbeats 300000 in
theorem OMA.solution : type_of% @OMA.S_mo_477654.main := by
  classical
  intro K _ _ _ _
  change Finite (H1 (unitRepresentation K)) ∧
    (Module.finrank ℚ K ∣ Nat.card (H1 (unitRepresentation K)))
  have hU : @Module.Finite ℤ (unitRepresentation K) _ _ (unitRepresentation K).hV2 := by
    change Module.Finite ℤ (Additive (NumberField.RingOfIntegers K)ˣ)
    infer_instance
  refine ⟨oma477654_h1_finite _, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank ℚ K]
  let : CommGroup (K ≃ₐ[ℚ] K) :=
    { (inferInstance : Group (K ≃ₐ[ℚ] K)) with mul_comm := mul_comm' }
  let := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  let w : NumberField.InfinitePlace K := Classical.choice inferInstance
  obtain ⟨c, hc, hc1, hcx⟩ := oma477654_complex_conjugation K w
  let e := oma477654_embedUnits w
  have he (u : unitRepresentation K) :
      oma477654_ev e ((unitRepresentation K).ρ c u) =
        (starRingEnd ℂ) (oma477654_ev e u) := by
    change w.embedding ((oma477654_unitValue K ((unitRepresentation K).ρ c u)).toMul : K) =
      (starRingEnd ℂ) (w.embedding ((oma477654_unitValue K u).toMul : K))
    rw [oma477654_unitValue_equivariant, hcx]
  let m : unitRepresentation K := Additive.ofMul (-1 : (NumberField.RingOfIntegers K)ˣ)
  have hm (g : K ≃ₐ[ℚ] K) : (unitRepresentation K).ρ g m = m := by
    change Units.map
      (NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom.toMonoidHom
      (-1) = -1
    apply Units.ext
    simp
  have hme : oma477654_ev e m = -1 := by
    simp only [oma477654_ev, e, oma477654_embedUnits, m, oma477654_unitValue]
    change w.embedding (algebraMap (NumberField.RingOfIntegers K) K (-1)) = -1
    simp
  obtain ⟨F, hF⟩ := oma477654_log_h1_injection (unitRepresentation K)
    c hc hc1 e he m hm hme
  refine dvd_trans ?_ (oma477654_card_dvd_of_injective F hF)
  rw [Nat.card_eq_fintype_card]
  let B := oma477654_logRep c e
  have hB : @Module.Finite ℤ B _ _ B.hV2 :=
    oma477654_logFinite c hc hc1 e (hfinite := hU) he
  have hfree : Module.Free ℤ B :=
    oma477654_logFree c e (hfinite := hB) (oma477654_ev_injective w)
  have hfinite : Finite (H1 B) := @oma477654_h1_finite _ _ _ B hB
  exact @oma477654_smith_index _ _ _ B hfree hB hfinite (oma477654_log_invariants w c)
    (oma477654_log_annihilator w c hc hc1 hcx)
