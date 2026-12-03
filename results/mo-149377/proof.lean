-- sprint: S66
import OMAStatements.S_mo_149377


open ContinuousLinearMap InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section


namespace S66Compact

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def rankOnes : Set (H →L[ℂ] H) := Set.range fun p : H × H => rankOne ℂ p.1 p.2
private abbrev finiteRanks := Submodule.span ℂ (rankOnes H)

omit [CompleteSpace H] in
private theorem smul_rank (c : ℂ) (x y : H) :
    c • rankOne ℂ x y = rankOne ℂ (c • x) y := by
  ext z
  simp [rankOne_apply, smul_comm c (inner ℂ y z) x]

private def finiteRankStarAlgebra : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := finiteRanks H
  zero_mem' := (finiteRanks H).zero_mem
  add_mem' := (finiteRanks H).add_mem
  smul_mem' := fun c _ h => (finiteRanks H).smul_mem c h
  mul_mem' := by
    intro a b ha hb
    change a * b ∈ finiteRanks H
    refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ finiteRanks H)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
    · rintro a b ⟨⟨x, y⟩, rfl⟩ ⟨⟨z, w⟩, rfl⟩
      change rankOne ℂ x y ∘L rankOne ℂ z w ∈ finiteRanks H
      rw [rankOne_comp_rankOne, smul_rank]
      exact Submodule.subset_span ⟨(_, _), rfl⟩
    · simp
    · simp
    · intros
      rw [add_mul]
      exact (finiteRanks H).add_mem ‹_› ‹_›
    · intros
      rw [mul_add]
      exact (finiteRanks H).add_mem ‹_› ‹_›
    · intros
      rw [smul_mul_assoc]
      exact (finiteRanks H).smul_mem _ ‹_›
    · intros
      rw [mul_smul_comm]
      exact (finiteRanks H).smul_mem _ ‹_›
  star_mem' := by
    intro a ha
    change star a ∈ finiteRanks H
    refine Submodule.span_induction (p := fun a _ => star a ∈ finiteRanks H)
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      rw [star_eq_adjoint, adjoint_rankOne]
      exact Submodule.subset_span ⟨(_, _), rfl⟩
    · simp
    · intros
      rw [star_add]
      exact (finiteRanks H).add_mem ‹_› ‹_›
    · intros
      rw [star_smul]
      exact (finiteRanks H).smul_mem _ ‹_›

private abbrev compactAlgebra := (finiteRankStarAlgebra H).topologicalClosure

private instance : IsClosed (compactAlgebra H : Set (H →L[ℂ] H)) :=
  (finiteRankStarAlgebra H).isClosed_topologicalClosure

private def compactRank (x y : H) : compactAlgebra H :=
  ⟨rankOne ℂ x y, (finiteRankStarAlgebra H).le_topologicalClosure
    (show rankOne ℂ x y ∈ finiteRanks H from Submodule.subset_span ⟨(x, y), rfl⟩)⟩

private theorem eq_rank_mul (a : compactAlgebra H) (p q x y : H) :
    compactRank H p q * a * compactRank H x y =
      compactRank H ((inner ℂ q ((a : H →L[ℂ] H) x)) • p) y := by
  apply Subtype.ext
  change (rankOne ℂ p q ∘L (a : H →L[ℂ] H)) ∘L rankOne ℂ x y =
    rankOne ℂ (inner ℂ q ((a : H →L[ℂ] H) x) • p) y
  rw [comp_rankOne, comp_apply, rankOne_apply]

set_option maxHeartbeats 500000 in
theorem simple [Nontrivial H] : OMA.S_mo_149377.IsSimpleCStarAlgebra (compactAlgebra H) := by
  obtain ⟨z, hz⟩ := exists_ne (0 : H)
  refine ⟨⟨⟨compactRank H z z, 0, fun h => ?_⟩⟩, ?_⟩
  · exact rankOne_ne_zero hz hz (congrArg Subtype.val h)
  intro I hI
  by_cases hb : I = ⊥
  · exact Or.inl hb
  right
  have hex : ∃ a : compactAlgebra H, a ∈ I ∧ a ≠ 0 := by
    by_contra! h
    exact hb (le_antisymm (fun a ha => (TwoSidedIdeal.mem_bot (compactAlgebra H) (x := a)).2 (h a ha)) bot_le)
  obtain ⟨a, ha, hane⟩ := hex
  have hax : ∃ x : H, (a : H →L[ℂ] H) x ≠ 0 := by
    by_contra! h
    apply hane
    apply Subtype.ext
    exact ContinuousLinearMap.ext h
  obtain ⟨x, hx⟩ := hax
  let q := (a : H →L[ℂ] H) x
  let c : ℂ := inner ℂ q q
  have hc : c ≠ 0 := fun h => hx (inner_self_eq_zero.mp h)
  have hr (p y : H) : compactRank H p y ∈ I := by
    have hs := I.mul_mem_right (compactRank H (c⁻¹ • p) q * a) (compactRank H x y)
      (I.mul_mem_left (compactRank H (c⁻¹ • p) q) a ha)
    rw [eq_rank_mul] at hs
    change compactRank H (c • (c⁻¹ • p)) y ∈ I at hs
    simpa [← smul_assoc, mul_inv_cancel₀ hc] using hs
  let D : Set (H →L[ℂ] H) := Subtype.val '' (I : Set (compactAlgebra H))
  have hd : IsClosed D :=
    (finiteRankStarAlgebra H).isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.isClosedMap _ hI
  have hin : (finiteRankStarAlgebra H : Set (H →L[ℂ] H)) ⊆ D := by
    intro b hb
    change b ∈ finiteRanks H at hb
    suffices ∀ k : ℂ, k • b ∈ D by simpa using this 1
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨p, y⟩, rfl⟩ := hb
      intro k
      exact ⟨compactRank H (k • p) y, hr (k • p) y, (smul_rank H k p y).symm⟩
    | zero =>
      intro k
      exact ⟨0, I.zero_mem, (smul_zero k).symm⟩
    | add b d hb hd hbi hdi =>
      intro k
      obtain ⟨b', hb', h1⟩ := hbi k
      obtain ⟨d', hd', h2⟩ := hdi k
      refine ⟨b' + d', I.add_mem hb' hd', ?_⟩
      change (b' : H →L[ℂ] H) + (d' : H →L[ℂ] H) = _
      rw [h1, h2, smul_add]
    | smul k b hb ih =>
      intro c
      rw [smul_smul]
      exact ih _
  apply top_unique
  intro b _
  obtain ⟨a, ha, heq⟩ := closure_minimal hin hd b.property
  exact (Subtype.ext heq : a = b) ▸ ha

end S66Compact

namespace S66Compact

section Restrict

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem conjugate_rank (e : H ≃ₗᵢ[ℂ] H) (x y : H) :
    e.conjStarAlgEquiv (rankOne ℂ x y) = rankOne ℂ (e x) (e y) := by
  ext z
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, rankOne_apply, map_smul]
  rw [← e.inner_map_map y (e.symm z), e.apply_symm_apply]

private theorem conjugate_finite (e : H ≃ₗᵢ[ℂ] H) {a : H →L[ℂ] H}
    (ha : a ∈ finiteRanks H) : e.conjStarAlgEquiv a ∈ finiteRanks H := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨x, y⟩, rfl⟩ := ha
    rw [conjugate_rank]
    exact Submodule.subset_span ⟨(_, _), rfl⟩
  | zero => simp
  | add a b ha hb ia ib => simpa only [map_add] using (finiteRanks H).add_mem ia ib
  | smul k a ha ia => simpa only [map_smul] using (finiteRanks H).smul_mem k ia

private theorem conjugate_mem (e : H ≃ₗᵢ[ℂ] H) {a : H →L[ℂ] H}
    (ha : a ∈ compactAlgebra H) : e.conjStarAlgEquiv a ∈ compactAlgebra H := by
  have hc : Continuous e.conjStarAlgEquiv := (StarAlgEquiv.isometry e.conjStarAlgEquiv).continuous
  exact map_mem_closure hc ha fun b hb => conjugate_finite e hb

private def compactConjugation (e : H ≃ₗᵢ[ℂ] H) :
    compactAlgebra H ≃⋆ₐ[ℂ] compactAlgebra H where
  toFun a := ⟨e.conjStarAlgEquiv a, conjugate_mem e a.property⟩
  invFun a := ⟨e.symm.conjStarAlgEquiv a, conjugate_mem e.symm a.property⟩
  left_inv a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp
  right_inv a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp
  map_mul' a b := Subtype.ext (map_mul e.conjStarAlgEquiv a.val b.val)
  map_add' a b := Subtype.ext (map_add e.conjStarAlgEquiv a.val b.val)
  map_star' a := Subtype.ext (map_star e.conjStarAlgEquiv a.val)
  map_smul' c a := Subtype.ext (map_smul e.conjStarAlgEquiv c a.val)

end Restrict

private abbrev H2 (X : Type u) := lp (fun _ : X => ℂ) 2

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def pull (X : Type u) (e : Equiv.Perm X) (x : H2 X) : H2 X :=
  ⟨fun i => x (e.symm i), memℓp_gen ((e.symm.summable_iff).mpr (x.property.summable two_toReal_pos))⟩

set_option maxHeartbeats 500000 in
private def permutationIsometry (X : Type u) (e : Equiv.Perm X) : H2 X ≃ₗᵢ[ℂ] H2 X where
  toFun := pull X e
  invFun := pull X e.symm
  left_inv x := by ext i; change x (e.symm (e i)) = x i; rw [e.symm_apply_apply]
  right_inv x := by ext i; change x (e (e.symm i)) = x i; rw [e.apply_symm_apply]
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    change ‖pull X e x‖ = ‖x‖
    simp only [lp.norm_eq_tsum_rpow two_toReal_pos]
    have hs : (∑' i : X, ‖x (e.symm i)‖ ^ (2 : ℝ≥0∞).toReal) =
        ∑' i : X, ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
      e.symm.tsum_eq (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal)
    exact congrArg (fun r : ℝ => r ^ (1 / (2 : ℝ≥0∞).toReal)) hs

private def permutationAut (X : Type u) :
    Equiv.Perm X →* (compactAlgebra (H2 X) ≃⋆ₐ[ℂ] compactAlgebra (H2 X)) where
  toFun e := compactConjugation (permutationIsometry X e)
  map_one' := by
    ext a : 1
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl
  map_mul' e f := by
    ext a : 1
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl

private theorem perm_single (X : Type u) [DecidableEq X] (e : Equiv.Perm X) (i : X) :
    permutationIsometry X e (lp.single 2 i 1) = lp.single 2 (e i) 1 := by
  ext j
  change (lp.single 2 i (1 : ℂ) : H2 X) (e.symm j) = (lp.single 2 (e i) (1 : ℂ) : H2 X) j
  by_cases h : j = e i
  · subst j
    simp
  · have h' : e.symm j ≠ i := fun hi => h ((e.apply_symm_apply j).symm.trans (congrArg e hi))
    rw [lp.single_apply_ne _ _ _ h', lp.single_apply_ne _ _ _ h]

private theorem injective_permutationAut (X : Type u) :
    Function.Injective (permutationAut X) := by
  classical
  intro e f hef
  ext i
  by_contra h
  let v (j : X) : H2 X := lp.single 2 j 1
  have heq : rankOne ℂ (v (e i)) (v (e i)) = rankOne ℂ (v (f i)) (v (f i)) := by
    have hh := congrArg (fun T => ((T (compactRank (H2 X) (v i) (v i))) :
      (H2 X) →L[ℂ] (H2 X))) hef
    change (permutationIsometry X e).conjStarAlgEquiv (rankOne ℂ (v i) (v i)) =
      (permutationIsometry X f).conjStarAlgEquiv (rankOne ℂ (v i) (v i)) at hh
    simpa [conjugate_rank, v, perm_single] using hh
  have h0 := congrArg (fun T : (H2 X) →L[ℂ] (H2 X) => T (v (e i)) (e i)) heq
  have hh : v (f i) (e i) = 0 := lp.single_apply_ne 2 _ _ h
  have ha : v (e i) (e i) = 1 := lp.single_apply_self 2 _ _
  rw [rankOne_apply, rankOne_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, hh, smul_zero, ha] at h0
  have hin : inner ℂ (v (e i)) (v (e i)) = 1 := by
    simp [v]
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by rwa [hin, one_smul] at h0)

set_option maxHeartbeats 500000 in
theorem homeo_embedding (X : Type u) [TopologicalSpace X] :
    ∃ f : (X ≃ₜ X) →* (compactAlgebra (H2 X) ≃⋆ₐ[ℂ] compactAlgebra (H2 X)),
      Function.Injective f := by
  let forget : (X ≃ₜ X) →* Equiv.Perm X :=
    { toFun := Homeomorph.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨(permutationAut X).comp forget, (injective_permutationAut X).comp ?_⟩
  intro e f hef
  exact Homeomorph.ext (fun x => congrArg (fun g : Equiv.Perm X => g x) hef)

end S66Compact

open OMA.S_mo_149377
open scoped Matrix.Norms.Operator

namespace S66KTheory

variable {B : Type*}

theorem finiteSpectrum [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B] (a : B) :
    (spectrum ℂ a).Finite := by
  have heq : spectrum ℂ a = spectrum ℂ (Algebra.lmul ℂ B a) := by
    ext z
    simp only [spectrum.mem_iff]
    rw [← (Algebra.lmul ℂ B).commutes, ← map_sub, Algebra.lmul_isUnit_iff]
  rw [heq]
  exact Module.End.finite_spectrum _

theorem joined_one_of_finiteSpectrum [NormedRing B] [NormedAlgebra ℂ B]
    (a : B) (ha : IsUnit a) (hf : (spectrum ℂ (a - 1)).Finite) :
    JoinedIn {x : B | IsUnit x} 1 a := by
  let bad : Set ℂ := {z | z ≠ 0 ∧ -z⁻¹ ∈ spectrum ℂ (a - 1)}
  have hbad : bad.Finite :=
    (hf.preimage ((neg_injective (G := ℂ)).comp inv_injective).injOn).subset
      (fun z hz => hz.2)
  have hc : IsPathConnected badᶜ := hbad.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have h0 : (0 : ℂ) ∈ badᶜ := by simp [bad]
  have h1 : (1 : ℂ) ∈ badᶜ := by
    have hneg : IsUnit (-a) := ha.neg
    have e : algebraMap ℂ B (-1) - (a - 1) = -a := by simp; abel
    intro hb
    have hz : (-1 : ℂ) ∈ spectrum ℂ (a - 1) := by simpa only [inv_one] using hb.2
    exact (spectrum.mem_iff.mp hz) (e ▸ hneg)
  obtain ⟨p, hp⟩ := hc.joinedIn 0 h0 1 h1
  let f (z : ℂ) : B := 1 + z • (a - 1)
  have hfcont : Continuous f := by dsimp [f]; fun_prop
  have hu (z : ℂ) (hz : z ∈ badᶜ) : IsUnit (f z) := by
    by_cases h : z = 0
    · simp [f, h]
    have hn : IsUnit (algebraMap ℂ B (-z⁻¹) - (a - 1)) := by
      by_contra ht
      exact hz ⟨h, spectrum.mem_iff.mpr ht⟩
    have hprod := ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr h)).map
      (algebraMap ℂ B)).mul hn
    have heq : algebraMap ℂ B (-z) * (algebraMap ℂ B (-z⁻¹) - (a - 1)) = f z := by
      change _ = 1 + z • (a - 1)
      rw [mul_sub, ← map_mul, neg_mul_neg, mul_inv_cancel₀ h, map_one]
      rw [map_neg, neg_mul, sub_neg_eq_add, Algebra.smul_def]
    rwa [heq] at hprod
  refine ⟨{ toFun := fun t => f (p t)
            continuous_toFun := hfcont.comp p.continuous
            source' := ?_
            target' := ?_ }, fun t => hu (p t) (hp t)⟩
  · simp [f]
  · simp [f]

theorem joined_one_of_dense_finiteSpectrum [NormedRing B] [NormedAlgebra ℂ B]
    [HasSummableGeomSeries B]
    (hd : Dense {y : B | (spectrum ℂ (y - 1)).Finite}) (x : B) (hx : IsUnit x) :
    JoinedIn {y : B | IsUnit y} 1 x := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp Units.isOpen x hx
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) r hr
  have hyb : y ∈ Metric.ball x r := by simpa [Metric.mem_ball, dist_comm] using hxy
  have hstart := joined_one_of_finiteSpectrum y (hsub hyb) hy
  have hend := ((convex_ball x r).isPathConnected ⟨x, hxb⟩).joinedIn y hyb x hxb
  exact hstart.trans (hend.mono hsub)

private theorem admissible_one_iff {R : Type*} [Ring R] {n : ℕ}
    (m : Matrix (Fin n) (Fin n) R) :
    Admissible (1 : Fin 2) m ↔ IsUnit m := by
  simp [Admissible, show (1 : Fin 2) ≠ 0 by decide]

theorem kOneSubsingleton (A : Type*) [NonUnitalCStarAlgebra A]
    (h : ∀ (n : ℕ) (x : KMatrix A 1 n), Joined x
      (⟨1, (admissible_one_iff _).2 isUnit_one⟩ : KMatrix A 1 n)) :
    Subsingleton (KGroup A 1) := by
  let S : AddSubgroup (FreeAbelianGroup (KGenerator A 1)) :=
    AddSubgroup.closure {r | KRelation A 1 r}
  let toQ := QuotientAddGroup.mk' S
  have kill (r : FreeAbelianGroup (KGenerator A 1)) (hr : KRelation A 1 r) :
      toQ r = 0 := (QuotientAddGroup.eq_zero_iff r).2 (AddSubgroup.subset_closure hr)
  have gen : ∀ g : KGenerator A 1, toQ (FreeAbelianGroup.of g) = 0 := by
    rintro ⟨n, x⟩
    let y : KMatrix A 1 n := ⟨1, (admissible_one_iff _).2 isUnit_one⟩
    have hy : toQ (FreeAbelianGroup.of ⟨n, y⟩) = 0 := kill _ <|
      KRelation.scalar y 1 ((admissible_one_iff _).2 isUnit_one) (by
        change 1 = (1 : Matrix (Fin n) (Fin n) ℂ).map _
        simp)
    obtain ⟨p⟩ := h n x
    have he := kill _ (KRelation.homotopy x y p)
    simpa [map_sub, hy] using he
  have all : ∀ z, toQ z = 0 := by
    intro z
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of g => exact gen g
    | neg g ih => simp [ih]
    | add x y hx hy => simp [hx, hy]
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := (QuotientAddGroup.mk'_surjective S) x
  obtain ⟨b, rfl⟩ := (QuotientAddGroup.mk'_surjective S) y
  rw [all, all]

theorem kOne_of_dense_finiteSpectrum (A : Type*) [NonUnitalCStarAlgebra A]
    (hd : ∀ n : ℕ, Dense {y : Matrix (Fin n) (Fin n) (Unitization ℂ A) |
      (spectrum ℂ (y - 1)).Finite}) :
    Subsingleton (KGroup A 1) := by
  apply kOneSubsingleton
  intro n x
  have hx : IsUnit x.val := (admissible_one_iff _).1 x.property
  let M := Matrix (Fin n) (Fin n) (Unitization ℂ A)
  let ring : NormedRing M := Matrix.linftyOpNormedRing
  let alg : NormedAlgebra ℂ M := Matrix.linftyOpNormedAlgebra
  have hc : @CompleteSpace M ring.toUniformSpace := Matrix.instCompleteSpace _ _ _
  have geom : @HasSummableGeomSeries M ring := by
    let : NormedRing M := ring
    let : CompleteSpace M := hc
    exact inferInstance
  obtain ⟨p, hp⟩ := (@joined_one_of_dense_finiteSpectrum M ring alg geom (hd n) x.val hx).symm
  exact ⟨{ toFun := fun t => ⟨p t, (admissible_one_iff _).2 (hp t)⟩
           continuous_toFun := p.continuous.subtype_mk _
           source' := Subtype.ext p.source
           target' := Subtype.ext p.target }⟩

theorem scalarKOneSubsingleton : Subsingleton (KGroup ℂ 1) := by
  let : FiniteDimensional ℂ (Unitization ℂ ℂ) :=
    (Unitization.linearEquiv ℂ ℂ ℂ).symm.finiteDimensional
  apply kOne_of_dense_finiteSpectrum
  intro n
  convert dense_univ using 1
  exact Set.eq_univ_of_forall (fun _ => finiteSpectrum _)

end S66KTheory

open scoped Ring

namespace S66KTheory

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]

theorem joined_close_idempotents (p q : {x : R // IsIdempotentElem x})
    (h : ‖((q : R) - p) * (2 * (p : R) - 1)‖ < 1) : Joined p q := by
  let d : R := ((q : R) - p) * (2 * (p : R) - 1)
  let w : R := 1 + d
  have hp := p.property.eq
  have hq := q.property.eq
  have hw : w = (q : R) * p + (1 - (q : R)) * (1 - (p : R)) := by
    rw [← sub_eq_zero]
    calc
      _ = -(2 * ((p : R) * p - p)) := by dsimp [w, d]; noncomm_ring
      _ = 0 := by rw [hp, sub_self, mul_zero, neg_zero]
  have hw_comm : w * (p : R) = (q : R) * w := by
    calc
      w * (p : R) = (q : R) * p := by
        simp only [hw, add_mul, mul_assoc, hp, p.property.one_sub_mul_self, mul_zero, add_zero]
      _ = (q : R) * w := by
        simp only [hw, mul_add, ← mul_assoc, hq, q.property.mul_one_sub_self, zero_mul, add_zero]
  have hmem : w ∈ Metric.ball (1 : R) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, w] using h
  have h1 : (1 : R) ∈ Metric.ball (1 : R) 1 := by simp
  obtain ⟨γ, hg⟩ := ((convex_ball (1 : R) 1).isPathConnected ⟨1, h1⟩).joinedIn 1 h1 w hmem
  have hu (t : unitInterval) : IsUnit (γ t) := by
    by_contra ht
    exact nonunits.subset_compl_ball ht (hg t)
  have hinvcont : Continuous fun t => (γ t)⁻¹ʳ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have uh : IsUnit (γ t) := hu t
    obtain ⟨u, hu'⟩ := uh
    have hinv : ContinuousAt (Ring.inverse : R → R) (γ t) := by
      rw [← hu']
      exact NormedRing.inverse_continuousAt u
    exact hinv.comp γ.continuous.continuousAt
  have hleft (t : unitInterval) : (γ t)⁻¹ʳ * γ t = 1 := Ring.inverse_mul_cancel _ (hu t)
  have hright (t : unitInterval) : γ t * (γ t)⁻¹ʳ = 1 := Ring.mul_inverse_cancel _ (hu t)
  let φ (t : unitInterval) : R := γ t * (p : R) * (γ t)⁻¹ʳ
  have hφ (t : unitInterval) : IsIdempotentElem (φ t) := by
    change φ t * φ t = φ t
    dsimp [φ]
    calc
      _ = γ t * p * ((γ t)⁻¹ʳ * γ t) * p * (γ t)⁻¹ʳ := by simp only [mul_assoc]
      _ = _ := by rw [hleft, mul_one, mul_assoc (γ t), hp]
  refine ⟨{ toFun := fun t => ⟨φ t, hφ t⟩
            continuous_toFun := ((γ.continuous.mul continuous_const).mul hinvcont).subtype_mk _
            source' := Subtype.ext (by simp [φ])
            target' := Subtype.ext ?_ }⟩
  have hwr : w * w⁻¹ʳ = 1 := by simpa using hright 1
  change γ 1 * (p : R) * (γ 1)⁻¹ʳ = q
  rw [γ.target, hw_comm, mul_assoc, hwr, mul_one]

end S66KTheory

open OMA.S_mo_149377
open scoped CStarAlgebra
noncomputable section

namespace S66KTheory

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

end S66KTheory

namespace S66Compact

section Corners

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def corner (V : Submodule ℂ H) [FiniteDimensional ℂ V] :
    NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {a | V.starProjection * a = a ∧ a * V.starProjection = a}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨hl, hr⟩ ⟨hl', hr'⟩
    exact ⟨by rw [mul_add, hl, hl'], by rw [add_mul, hr, hr']⟩
  mul_mem' := by
    rintro a b ⟨hl, hr⟩ ⟨hl', hr'⟩
    exact ⟨by rw [← mul_assoc, hl], by rw [mul_assoc, hr']⟩
  smul_mem' := by
    rintro c a ⟨hl, hr⟩
    exact ⟨by rw [mul_smul_comm, hl], by rw [smul_mul_assoc, hr]⟩
  star_mem' := by
    rintro a ⟨hl, hr⟩
    have hV : star V.starProjection = V.starProjection := (isSelfAdjoint_starProjection V).star_eq
    exact ⟨by simpa only [star_mul, hV] using congrArg star hr,
      by simpa only [star_mul, hV] using congrArg star hl⟩

private theorem rank_mem_corner (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    {x y : H} (hx : x ∈ V) (hy : y ∈ V) : rankOne ℂ x y ∈ corner V := by
  have hV : adjoint V.starProjection = V.starProjection := (isSelfAdjoint_starProjection V).star_eq
  exact ⟨by change V.starProjection ∘L rankOne ℂ x y = _;
            rw [comp_rankOne, V.starProjection_eq_self_iff.mpr hx],
    by change rankOne ℂ x y ∘L V.starProjection = _;
       rw [rankOne_comp, hV, V.starProjection_eq_self_iff.mpr hy]⟩

private theorem common_corner (t : Finset (H →L[ℂ] H)) (ht : (t : Set (H →L[ℂ] H)) ⊆ finiteRanks H) :
    ∃ V : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ V,
      ∀ a ∈ t, a ∈ corner V := by
  classical
  obtain ⟨s, hs, hts⟩ := Submodule.subset_span_finite_of_subset_span ht
  have hh (a : (s : Set (H →L[ℂ] H))) : ∃ v : H × H, rankOne ℂ v.1 v.2 = a.val :=
    hs a.property
  choose v hv using hh
  let W : Finset H := Finset.univ.image (fun a => (v a).1) ∪
    Finset.univ.image (fun a => (v a).2)
  let V : Submodule ℂ H := Submodule.span ℂ (W : Set H)
  refine ⟨V, inferInstanceAs (FiniteDimensional ℂ (Submodule.span ℂ (W : Set H))), ?_⟩
  intro a ha
  have h : a ∈ Submodule.span ℂ (s : Set (H →L[ℂ] H)) := hts ha
  refine (Submodule.span_le (p := (corner V).toNonUnitalSubalgebra.toSubmodule)).mpr ?_ h
  intro b hb
  let b' : (s : Set (H →L[ℂ] H)) := ⟨b, hb⟩
  change b'.val ∈ corner V
  rw [← hv b']
  exact rank_mem_corner V
    (Submodule.subset_span (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ b')))))
    (Submodule.subset_span (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ b')))))

private theorem corner_finiteRanks (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (a : corner V) : (a : H →L[ℂ] H) ∈ finiteRanks H := by
  classical
  let b := stdOrthonormalBasis ℂ V
  have ha : (a : H →L[ℂ] H) * V.starProjection = a := a.property.2
  rw [← ha, b.starProjection_eq_sum_rankOne, Finset.mul_sum]
  refine (finiteRanks H).sum_mem fun i _ => ?_
  change (a : H →L[ℂ] H) ∘L rankOne ℂ (b i : H) (b i : H) ∈ _
  rw [comp_rankOne]
  exact Submodule.subset_span ⟨(_, _), rfl⟩

private def cornerRestrict (V : Submodule ℂ H) [FiniteDimensional ℂ V] :
    corner V →ₗ[ℂ] (V →ₗ[ℂ] V) where
  toFun a := V.orthogonalProjectionOnto.toLinearMap.comp
    ((a : H →L[ℂ] H).toLinearMap.comp V.subtype)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change V.orthogonalProjectionOnto ((x : H →L[ℂ] H) v + (y : H →L[ℂ] H) v) = _
    rw [map_add]
    rfl
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    change V.orthogonalProjectionOnto (c • (x : H →L[ℂ] H) v) = _
    rw [map_smul]
    rfl

private instance finiteDimensional_corner (V : Submodule ℂ H) [FiniteDimensional ℂ V] :
    FiniteDimensional ℂ (corner V) := by
  apply FiniteDimensional.of_injective (cornerRestrict V)
  intro a b hab
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  have h (g : corner V) (y : V) :
      ((cornerRestrict V g y : V) : H) = (g : H →L[ℂ] H) (y : H) := by
    change V.starProjection ((g : H →L[ℂ] H) y) = (g : H →L[ℂ] H) y
    exact congrArg (fun T : H →L[ℂ] H => T (y : H)) g.property.1
  let y : V := V.orthogonalProjectionOnto x
  have happly := congrArg (fun T : V →ₗ[ℂ] V => ((T y : V) : H)) hab
  change ((cornerRestrict V a y : V) : H) = ((cornerRestrict V b y : V) : H) at happly
  rw [h, h] at happly
  exact (congrArg (fun T : H →L[ℂ] H => T x) a.property.2).symm.trans
    (happly.trans (congrArg (fun T : H →L[ℂ] H => T x) b.property.2))

private def cornerIncl (V : Submodule ℂ H) [FiniteDimensional ℂ V] :
    corner V →⋆ₙₐ[ℂ] compactAlgebra H where
  toFun a := ⟨a.val, (finiteRankStarAlgebra H).le_topologicalClosure (corner_finiteRanks V a)⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

end Corners

end S66Compact

namespace S66Compact

section Density

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem dense_finiteRanks :
    Dense {a : compactAlgebra H | (a : H →L[ℂ] H) ∈ finiteRanks H} := by
  intro a
  change a ∈ closure (Subtype.val ⁻¹' (finiteRankStarAlgebra H : Set (H →L[ℂ] H)))
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change (a : H →L[ℂ] H) ∈ closure
    (Subtype.val '' (Subtype.val ⁻¹' (finiteRankStarAlgebra H : Set (H →L[ℂ] H))))
  rw [Set.image_preimage_eq_of_subset]
  · exact a.property
  · intro b hb
    exact ⟨⟨b, (finiteRankStarAlgebra H).le_topologicalClosure hb⟩, rfl⟩

private theorem dense_finiteRanks_unitization :
    Dense {a : Unitization ℂ (compactAlgebra H) | (a.snd : H →L[ℂ] H) ∈ finiteRanks H} := by
  let e := (Unitization.uniformEquivProd (𝕜 := ℂ) (A := compactAlgebra H)).toHomeomorph
  have hd := (dense_univ (X := ℂ)).prod (dense_finiteRanks (H := H))
  exact (hd.preimage e.isOpenMap).mono (fun x hx => hx.2)

private theorem dense_finiteRanks_entries (n : ℕ) :
    Dense {a : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)) |
      ∀ i j, ((a i j).snd : H →L[ℂ] H) ∈ finiteRanks H} := by
  have h := dense_finiteRanks_unitization (H := H)
  have hh := dense_pi (ι := Fin n) Set.univ (fun _ _ =>
    dense_pi (ι := Fin n) Set.univ (fun _ _ => h))
  exact hh.mono (by intro a ha i j; exact ha i (Set.mem_univ _) j (Set.mem_univ _))

theorem dense_finiteSpectrum (n : ℕ) :
    Dense {a : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)) |
      (spectrum ℂ (a - 1)).Finite} := by
  classical
  refine (dense_finiteRanks_entries (H := H) n).mono ?_
  intro a ha
  let t : Finset (H →L[ℂ] H) := Finset.univ.image
    (fun p : Fin n × Fin n => ((a p.1 p.2).snd : H →L[ℂ] H))
  have ht : (t : Set (H →L[ℂ] H)) ⊆ finiteRanks H := by
    intro b hb
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hb
    exact ha i j
  obtain ⟨V, hV, h⟩ := common_corner t ht
  let : FiniteDimensional ℂ V := hV
  let : FiniteDimensional ℂ (Unitization ℂ (corner V)) :=
    (Unitization.linearEquiv ℂ ℂ (corner V)).symm.finiteDimensional
  let b : Matrix (Fin n) (Fin n) (Unitization ℂ (corner V)) := fun i j =>
    Unitization.mk ((a i j).fst, ⟨(a i j).snd, h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))⟩)
  let f := (Unitization.starMap (cornerIncl V)).toAlgHom.mapMatrix (m := Fin n)
  have heq : f b = a := by
    apply Matrix.ext
    intro i j
    change Unitization.starMap (cornerIncl V) (b i j) = a i j
    apply Unitization.toProd_injective
    apply Prod.ext
    · simp [b, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]
    · apply Subtype.ext
      simp [b, cornerIncl, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]
  have hmap : f (b - 1) = a - 1 := by rw [map_sub, heq, map_one]
  change (spectrum ℂ (a - 1)).Finite
  rw [← hmap]
  exact (S66KTheory.finiteSpectrum (b - 1)).subset (AlgHom.spectrum_apply_subset f _)

theorem compactKOneSubsingleton : Subsingleton (OMA.S_mo_149377.KGroup (compactAlgebra H) 1) :=
  S66KTheory.kOne_of_dense_finiteSpectrum _ dense_finiteSpectrum

end Density

end S66Compact


open Set Filter Topology

namespace S66KTheory

noncomputable section

variable {R : Type*} [NormedRing R]

def improve (b : R) : R := 3 * b ^ 2 - 2 * b ^ 3

def idempotentDefect (b : R) : ℝ := ‖b * b - b‖

theorem improve_sub (b : R) : improve b - b = (1 - 2 * b) * (b * b - b) := by
  unfold improve
  noncomm_ring

theorem improve_defect_algebra (b : R) :
    improve b * improve b - improve b = (b * b - b)^2 * (4 * (b * b - b) - 3) := by
  unfold improve
  noncomm_ring

theorem improve_sub_norm (b : R) (M : ℝ) (h : ‖b‖ ≤ M) :
    ‖improve b - b‖ ≤ (‖(1 : R)‖ + ‖(2 : R)‖ * M) * idempotentDefect b := by
  rw [improve_sub]
  refine (norm_mul_le _ _).trans ?_
  have he : ‖(1 : R) - 2 * b‖ ≤ ‖(1 : R)‖ + ‖(2 : R)‖ * M :=
    (norm_sub_le _ _).trans (add_le_add_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))) _)
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem improve_defect_bound (b : R) (h : idempotentDefect b ≤ 1) :
    idempotentDefect (improve b) ≤ (‖(4 : R)‖ + ‖(3 : R)‖) * idempotentDefect b ^ 2 := by
  unfold idempotentDefect at h ⊢
  rw [improve_defect_algebra, mul_comm (‖(4 : R)‖ + ‖(3 : R)‖)]
  refine (norm_mul_le _ _).trans ?_
  have he : ‖(4 : R) * (b * b - b) - 3‖ ≤ ‖(4 : R)‖ + ‖(3 : R)‖ := by
    calc
      _ ≤ ‖(4 : R)‖ * ‖b * b - b‖ + ‖(3 : R)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
      _ ≤ _ := by gcongr; exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_one _)
  exact mul_le_mul (by rw [pow_two, pow_two]; exact norm_mul_le _ _) he (norm_nonneg _) (by positivity)

/-- Polynomial iteration corrects an almost-idempotent inside any closed complex subalgebra. -/
theorem correct_idempotent [NormedAlgebra ℂ R] [CompleteSpace R] (S : Subalgebra ℂ R)
    (hS : IsClosed (S : Set R)) (a : R) (ha : a ∈ S) (M : ℝ) (haM : ‖a‖ ≤ M)
    (he : idempotentDefect a ≤ 1)
    (hK : (‖(4 : R)‖ + ‖(3 : R)‖) * idempotentDefect a ≤ 1/2)
    (hC : 2 * (‖(1 : R)‖ + ‖(2 : R)‖ * (M + 1)) * idempotentDefect a ≤ 1) :
    ∃ b ∈ S, IsIdempotentElem b ∧
      ‖b - a‖ ≤ 2 * (‖(1 : R)‖ + ‖(2 : R)‖ * (M + 1)) * idempotentDefect a := by
  let C := ‖(1 : R)‖ + ‖(2 : R)‖ * (M + 1)
  let K := ‖(4 : R)‖ + ‖(3 : R)‖
  let e := idempotentDefect a
  let r : ℝ := 1/2
  let v : ℕ → R := Nat.rec a (fun _ x => improve x)
  have v0 : v 0 = a := rfl
  have vs (n : ℕ) : v (n+1) = improve (v n) := rfl
  have hM : 0 ≤ M := (norm_nonneg a).trans haM
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have h0 : 0 ≤ e := norm_nonneg _
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hp (n : ℕ) : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1.le
  have hStep (n : ℕ) (hV : ‖v n - a‖ ≤ 2 * C * e * (1 - r ^ n))
      (hE : idempotentDefect (v n) ≤ e * r ^ n) :
      ‖v (n+1) - v n‖ ≤ C * e * r ^ n := by
    have hb : ‖v n - a‖ ≤ 1 := hV.trans (by
      calc
        _ ≤ 2 * C * e * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hr0 n)) (by positivity)
        _ ≤ 1 := by simpa only [mul_one] using hC)
    have hBn : ‖v n‖ ≤ M + 1 := by
      calc
        _ = ‖(v n - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    rw [vs]
    calc
      _ ≤ C * idempotentDefect (v n) := improve_sub_norm _ _ hBn
      _ ≤ C * e * r ^ n := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hE hc
  have hAll (n : ℕ) : ‖v n - a‖ ≤ 2 * C * e * (1 - r ^ n) ∧
      idempotentDefect (v n) ≤ e * r ^ n := by
    induction n with
    | zero => simp [v0, e]
    | succ n ih =>
      obtain ⟨hV, hE⟩ := ih
      have hEt : idempotentDefect (v n) ≤ e := hE.trans (by simpa using mul_le_mul_of_nonneg_left (hp n) h0)
      have hEd : idempotentDefect (v n) ≤ 1 := hEt.trans he
      have hKe : K * idempotentDefect (v n) ≤ r := (mul_le_mul_of_nonneg_left hEt hk).trans hK
      constructor
      · calc
          _ = ‖(v (n+1) - v n) + (v n - a)‖ := by rw [sub_add_sub_cancel]
          _ ≤ C * e * r ^ n + 2 * C * e * (1 - r ^ n) :=
            (norm_add_le _ _).trans (add_le_add (hStep n hV hE) hV)
          _ = _ := by rw [pow_succ]; dsimp [r]; ring
      · rw [vs]
        calc
          _ ≤ K * idempotentDefect (v n) ^ 2 := improve_defect_bound _ hEd
          _ ≤ r * (e * r ^ n) := by
            rw [pow_two, ← mul_assoc]
            exact mul_le_mul hKe hE (norm_nonneg _) hr0
          _ = _ := by rw [pow_succ]; ring
  have hdist (n : ℕ) : dist (v n) (v (n + 1)) ≤ (C * e) * r ^ n := by
    rw [dist_comm, dist_eq_norm]
    exact hStep n (hAll n).1 (hAll n).2
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (C*e) hr1 hdist)
  have hmem (n : ℕ) : v n ∈ S := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [vs, improve]
      exact S.sub_mem (S.mul_mem (S.natCast_mem 3) (S.pow_mem ih _))
        (S.mul_mem (S.natCast_mem 2) (S.pow_mem ih _))
  refine ⟨b, hS.mem_of_tendsto hb (Eventually.of_forall hmem), ?_, ?_⟩
  · have hcont : Continuous (idempotentDefect : R → ℝ) := by unfold idempotentDefect; fun_prop
    have hT : Tendsto (fun n => idempotentDefect (v n)) atTop (𝓝 (idempotentDefect b)) :=
      hcont.continuousAt.tendsto.comp hb
    have hT0 : Tendsto (fun n => idempotentDefect (v n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hAll n).2) ?_
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul e
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hT hT0))
  · have heq := dist_le_of_le_geometric_of_tendsto₀ r (C * e) hr1 hdist hb
    rw [v0, dist_comm a b, dist_eq_norm] at heq
    calc
      _ ≤ C * e / (1 - r) := heq
      _ = _ := by dsimp [r, C, e]; ring

end
end S66KTheory


namespace S66KTheory

open Set Metric

theorem idempotent_approximation {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (T : Set R) (hd : Dense T)
    (hT : ∀ a ∈ T, ∃ S : Subalgebra ℂ R, IsClosed (S : Set R) ∧ a ∈ S ∧ (S : Set R) ⊆ T)
    (p : {x : R // IsIdempotentElem x}) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : {x : R // IsIdempotentElem x}, (q : R) ∈ T ∧ ‖(q : R) - p‖ < ε := by
  let M := ‖(p : R)‖ + 1
  let C := ‖(1 : R)‖ + ‖(2 : R)‖ * (M + 1)
  let K := ‖(4 : R)‖ + ‖(3 : R)‖
  let δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  let U := {a : R | ‖a‖ < M ∧ idempotentDefect a < 1 ∧
    K * idempotentDefect a < 1/2 ∧ 2 * C * idempotentDefect a < δ ∧ ‖a - p‖ < ε/2}
  have hD : Continuous (idempotentDefect : R → ℝ) := by unfold idempotentDefect; fun_prop
  have hU : IsOpen U := by
    refine (isOpen_lt continuous_norm continuous_const).inter ((isOpen_lt hD continuous_const).inter
      ((isOpen_lt (continuous_const.mul hD) continuous_const).inter
      ((isOpen_lt (continuous_const.mul hD) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const))))
  have hp : (p : R) ∈ U := by
    have hdp : idempotentDefect (p : R) = 0 := by
      simp only [idempotentDefect, p.property.eq, sub_self, norm_zero]
    change ‖(p : R)‖ < M ∧ idempotentDefect (p : R) < 1 ∧
      K * idempotentDefect (p : R) < 1/2 ∧
      2 * C * idempotentDefect (p : R) < δ ∧ ‖(p : R) - p‖ < ε/2
    rw [hdp]
    simp only [mul_zero, sub_self, norm_zero]
    dsimp [M]
    exact ⟨by linarith, by norm_num, by norm_num, hδ, by linarith⟩
  obtain ⟨a, haT, haU⟩ := hd.exists_mem_open hU ⟨p, hp⟩
  obtain ⟨hM, he, hK, hC, hdist⟩ : ‖a‖ < M ∧ idempotentDefect a < 1 ∧
    K * idempotentDefect a < 1/2 ∧ 2 * C * idempotentDefect a < δ ∧ ‖a - p‖ < ε/2 := haU
  obtain ⟨S, hS, haS, hST⟩ := hT a haT
  obtain ⟨q, hqS, hq, hqdist⟩ :=
    correct_idempotent S hS a haS M hM.le he.le hK.le (hC.le.trans (min_le_right _ _))
  refine ⟨⟨q, hq⟩, hST hqS, ?_⟩
  change ‖q - (p : R)‖ < ε
  rw [← sub_add_sub_cancel q a (p : R)]
  have hqclose : ‖q - a‖ < ε / 2 := hqdist.trans_lt (hC.trans_le (min_le_left _ _))
  exact (norm_add_le _ _).trans_lt (by linarith)

end S66KTheory

namespace S66Compact

section

open Set
open scoped Matrix.Norms.Operator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem finiteRanks_in_closed_subalgebra (n : ℕ)
    (a : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)))
    (ha : ∀ i j, ((a i j).snd : H →L[ℂ] H) ∈ finiteRanks H) :
    ∃ S : Subalgebra ℂ (Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H))),
      IsClosed (S : Set (Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)))) ∧ a ∈ S ∧
        ∀ x ∈ S, ∀ i j, ((x i j).snd : H →L[ℂ] H) ∈ finiteRanks H := by
  classical
  let t : Finset (H →L[ℂ] H) := Finset.univ.image
    (fun p : Fin n × Fin n => ((a p.1 p.2).snd : H →L[ℂ] H))
  have ht : (t : Set (H →L[ℂ] H)) ⊆ finiteRanks H := by
    intro b hb
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hb
    exact ha i j
  obtain ⟨V, hV, h⟩ := common_corner t ht
  let : FiniteDimensional ℂ V := hV
  let : FiniteDimensional ℂ (Unitization ℂ (corner V)) :=
    (Unitization.linearEquiv ℂ ℂ (corner V)).symm.finiteDimensional
  let b : Matrix (Fin n) (Fin n) (Unitization ℂ (corner V)) := fun i j =>
    Unitization.mk ((a i j).fst, ⟨(a i j).snd, h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))⟩)
  let f := (Unitization.starMap (cornerIncl V)).toAlgHom.mapMatrix (m := Fin n)
  have heq : f b = a := by
    apply Matrix.ext
    intro i j
    change Unitization.starMap (cornerIncl V) (b i j) = a i j
    apply Unitization.toProd_injective
    apply Prod.ext
    · simp [b, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]
    · apply Subtype.ext
      simp [b, cornerIncl, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]
  refine ⟨f.range, ?_, ⟨b, heq⟩, ?_⟩
  · exact f.toLinearMap.range.closed_of_finiteDimensional
  · rintro x ⟨y, rfl⟩ i j
    change (((Unitization.starMap (cornerIncl V) (y i j)).snd :
      compactAlgebra H) : H →L[ℂ] H) ∈ finiteRanks H
    have hh := corner_finiteRanks V (y i j).snd
    simpa [cornerIncl, Unitization.starMap_apply, Unitization.algebraMap_eq_inl] using hh

theorem finite_rank_idempotent_path (n : ℕ)
    (p : {x : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)) // IsIdempotentElem x}) :
    ∃ q : {x : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)) // IsIdempotentElem x},
      (∀ i j, ((q.val i j).snd : H →L[ℂ] H) ∈ finiteRanks H) ∧ Joined p q := by
  let M := Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H))
  let ring : NormedRing M := Matrix.linftyOpNormedRing
  let alg : NormedAlgebra ℂ M := Matrix.linftyOpNormedAlgebra
  have hcM : @CompleteSpace M ring.toUniformSpace := Matrix.instCompleteSpace _ _ _
  let realAlg : NormedAlgebra ℝ M := NormedAlgebra.restrictScalars ℝ ℂ M
  have geom : @HasSummableGeomSeries M ring := by
    let : NormedRing M := ring
    let : CompleteSpace M := hcM
    exact inferInstance
  let T : Set M := {x | ∀ i j, ((x i j).snd : H →L[ℂ] H) ∈ finiteRanks H}
  let c : ℝ := ‖2 * (p : M) - 1‖
  let ε : ℝ := (c + 1)⁻¹
  have hc : 0 ≤ c := norm_nonneg _
  have hε : 0 < ε := inv_pos.mpr (by linarith)
  obtain ⟨q, hq, hpq⟩ := @S66KTheory.idempotent_approximation M ring alg hcM T
    (dense_finiteRanks_entries n) (finiteRanks_in_closed_subalgebra n) p ε hε
  refine ⟨q, hq, @S66KTheory.joined_close_idempotents M ring realAlg geom p q ?_⟩
  refine (norm_mul_le _ _).trans_lt ?_
  change ‖(q : M) - p‖ * c < 1
  have hle : ‖(q : M) - p‖ * c ≤ ε * c :=
    mul_le_mul_of_nonneg_right hpq.le hc
  refine hle.trans_lt ?_
  rw [show ε = (c + 1)⁻¹ from rfl, mul_comm, ← div_eq_mul_inv]
  exact (div_lt_one (by linarith)).mpr (by linarith)

end

end S66Compact


namespace S66KTheory

open Set
open scoped Matrix.Norms.Operator Ring
noncomputable section

theorem idempotent_intertwiner {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {p q : V →ₗ[ℂ] V} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h : LinearMap.trace ℂ V p = LinearMap.trace ℂ V q) :
    ∃ e : V ≃ₗ[ℂ] V, e.toLinearMap * p = q * e.toLinearMap := by
  have hp' := (LinearMap.isProj_range_iff_isIdempotentElem p).mpr hp
  have hq' := (LinearMap.isProj_range_iff_isIdempotentElem q).mpr hq
  let ep := (LinearMap.range p).prodEquivOfIsCompl (LinearMap.ker p) hp'.isCompl
  let eq := (LinearMap.range q).prodEquivOfIsCompl (LinearMap.ker q) hq'.isCompl
  have hr : Module.finrank ℂ (LinearMap.range p) = Module.finrank ℂ (LinearMap.range q) := by
    exact Nat.cast_injective (hp'.trace.symm.trans (h.trans hq'.trace))
  have hk : Module.finrank ℂ (LinearMap.ker p) = Module.finrank ℂ (LinearMap.ker q) := by
    have ep' := p.finrank_range_add_finrank_ker
    have eq' := q.finrank_range_add_finrank_ker
    omega
  let α := LinearEquiv.ofFinrankEq (R := ℂ) _ _ hr
  let β := LinearEquiv.ofFinrankEq (R := ℂ) _ _ hk
  let e := (ep.symm.trans (α.prodCongr β)).trans eq
  refine ⟨e, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := ep.surjective x
  change e (p (ep y)) = q (e (ep y))
  have he (z : LinearMap.range p × LinearMap.ker p) : e (ep z) = eq (α z.1, β z.2) := by
    simp [e]
  have hP (z : LinearMap.range p × LinearMap.ker p) : p (ep z) = ep (z.1, 0) := by
    have hz := congrArg (fun T : V →ₗ[ℂ] V => T (ep z)) hp'.eq_conj_prod_map'
    change p (ep z) = ep (LinearMap.prodMap LinearMap.id 0 (ep.symm (ep z))) at hz
    simpa using hz
  have hQ (z : LinearMap.range q × LinearMap.ker q) : q (eq z) = eq (z.1, 0) := by
    have hz := congrArg (fun T : V →ₗ[ℂ] V => T (eq z)) hq'.eq_conj_prod_map'
    change q (eq z) = eq (LinearMap.prodMap LinearMap.id 0 (eq.symm (eq z))) at hz
    simpa using hz
  rw [hP, he, he, hQ, map_zero]

theorem matrix_idempotent_conjugacy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : Matrix ι ι ℂ} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h : Matrix.trace p = Matrix.trace q) :
    ∃ u : (Matrix ι ι ℂ)ˣ, (u : Matrix ι ι ℂ) * p = q * u := by
  let f := Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)
  have heq : LinearMap.trace ℂ (ι → ℂ) (f p) = LinearMap.trace ℂ (ι → ℂ) (f q) := by
    change LinearMap.trace ℂ (ι → ℂ) p.toLin' = LinearMap.trace ℂ (ι → ℂ) q.toLin'
    simpa only [Matrix.trace_toLin'_eq] using h
  obtain ⟨e, he⟩ := idempotent_intertwiner (hp.map f) (hq.map f) heq
  let v : (Module.End ℂ (ι → ℂ))ˣ :=
    ⟨e.toLinearMap, e.symm.toLinearMap, by apply LinearMap.ext; intro x; exact e.apply_symm_apply x,
      by apply LinearMap.ext; intro x; exact e.symm_apply_apply x⟩
  refine ⟨Units.map f.symm.toMulEquiv.toMonoidHom v, ?_⟩
  apply f.injective
  change f (f.symm e.toLinearMap * p) = f (q * f.symm e.toLinearMap)
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using he

theorem joined_of_intertwiner {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [HasSummableGeomSeries B] (p q : {x : B // IsIdempotentElem x})
    (u : B) (hu : IsUnit u) (hf : (spectrum ℂ (u - 1)).Finite)
    (h : u * (p : B) = (q : B) * u) : Joined p q := by
  obtain ⟨γ, hg⟩ := joined_one_of_finiteSpectrum u hu hf
  have hinvcont : Continuous fun t => (γ t)⁻¹ʳ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨v, hv⟩ : IsUnit (γ t) := hg t
    have hi : ContinuousAt (Ring.inverse : B → B) (γ t) := by
      rw [← hv]
      exact NormedRing.inverse_continuousAt v
    exact hi.comp γ.continuous.continuousAt
  have hl (t : unitInterval) : (γ t)⁻¹ʳ * γ t = 1 := Ring.inverse_mul_cancel _ (hg t)
  let φ (t : unitInterval) : B := γ t * (p : B) * (γ t)⁻¹ʳ
  have hφ (t : unitInterval) : IsIdempotentElem (φ t) := by
    change φ t * φ t = φ t
    dsimp [φ]
    calc
      _ = γ t * p * ((γ t)⁻¹ʳ * γ t) * p * (γ t)⁻¹ʳ := by simp only [mul_assoc]
      _ = _ := by rw [hl, mul_one, mul_assoc (γ t), p.property.eq]
  refine ⟨{ toFun := fun t => ⟨φ t, hφ t⟩
            continuous_toFun := ((γ.continuous.mul continuous_const).mul hinvcont).subtype_mk _
            source' := Subtype.ext (by simp [φ])
            target' := Subtype.ext ?_ }⟩
  change γ 1 * (p : B) * (γ 1)⁻¹ʳ = q
  rw [γ.target, h, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

end

end S66KTheory


namespace S66KTheory

noncomputable section

def matrixProdAlgEquiv (n : Type*) [Fintype n] [DecidableEq n]
    (B D : Type*) [Ring B] [Algebra ℂ B] [Ring D] [Algebra ℂ D] :
    Matrix n n (B × D) ≃ₐ[ℂ] Matrix n n B × Matrix n n D := by
  let f := (AlgHom.fst ℂ B D).mapMatrix (m := n)
  let g := (AlgHom.snd ℂ B D).mapMatrix (m := n)
  refine AlgEquiv.ofBijective (f.prod g) ?_
  constructor
  · intro p q h
    apply Matrix.ext
    intro i j
    exact Prod.ext (congrArg (fun x : Matrix n n B × Matrix n n D => x.1 i j) h)
      (congrArg (fun x : Matrix n n B × Matrix n n D => x.2 i j) h)
  · rintro ⟨p, q⟩
    exact ⟨fun i j => (p i j, q i j), rfl⟩

def splitUnitization {B D : Type*} [NonUnitalRing B] [Module ℂ B] [SMulCommClass ℂ B B]
    [IsScalarTower ℂ B B] [Ring D] [Algebra ℂ D]
    (f : B →ₙₐ[ℂ] D) (hf : Function.Bijective f) :
    Unitization ℂ B ≃ₐ[ℂ] ℂ × D := by
  let g := (Unitization.fstHom ℂ B).prod (Unitization.lift f)
  refine AlgEquiv.ofBijective g ?_
  constructor
  · intro p q h
    have hfst : p.fst = q.fst := congrArg (Prod.fst : ℂ × D → ℂ) h
    have hsnd : algebraMap ℂ D p.fst + f p.snd = algebraMap ℂ D q.fst + f q.snd :=
      congrArg (Prod.snd : ℂ × D → D) h
    rw [hfst] at hsnd
    exact Unitization.toProd_injective (Prod.ext hfst (hf.1 (add_left_cancel hsnd)))
  · rintro ⟨z, d⟩
    obtain ⟨b, hb⟩ := hf.2 (d - algebraMap ℂ D z)
    refine ⟨Unitization.mk (z, b), Prod.ext rfl ?_⟩
    change algebraMap ℂ D z + f b = d
    rw [hb]; abel

theorem pair_matrix_idempotent_conjugacy {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {p q : Matrix ι ι ℂ × Matrix κ κ ℂ} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h₁ : Matrix.trace p.1 = Matrix.trace q.1) (h₂ : Matrix.trace p.2 = Matrix.trace q.2) :
    ∃ u : (Matrix ι ι ℂ × Matrix κ κ ℂ)ˣ, (u : Matrix ι ι ℂ × Matrix κ κ ℂ) * p = q * u := by
  obtain ⟨u, hU⟩ := matrix_idempotent_conjugacy
    (congrArg Prod.fst hp.eq) (congrArg Prod.fst hq.eq) h₁
  obtain ⟨v, hV⟩ := matrix_idempotent_conjugacy
    (congrArg Prod.snd hp.eq) (congrArg Prod.snd hq.eq) h₂
  let w : (Matrix ι ι ℂ × Matrix κ κ ℂ)ˣ :=
    ⟨(u, v), (↑(u⁻¹), ↑(v⁻¹)), Prod.ext u.val_inv v.val_inv, Prod.ext u.inv_val v.inv_val⟩
  exact ⟨w, Prod.ext hU hV⟩

end
end S66KTheory

namespace S66Compact

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (V : Submodule ℂ H) [FiniteDimensional ℂ V]

private theorem cornerRestrict_apply (a : corner V) (x : V) :
    (cornerRestrict V a x : H) = (a : H →L[ℂ] H) x := by
  exact congrArg (fun T : H →L[ℂ] H => T x) a.property.1

private def cornerRestrictAlg : corner V →ₙₐ[ℂ] (V →ₗ[ℂ] V) where
  __ := cornerRestrict V
  map_zero' := (cornerRestrict V).map_zero
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (cornerRestrict V (a*b) x : H) =
      (cornerRestrict V a (cornerRestrict V b x) : H)
    rw [cornerRestrict_apply, cornerRestrict_apply, cornerRestrict_apply]
    rfl

private theorem cornerRestrictAlg_bijective : Function.Bijective (cornerRestrictAlg V) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have h := congrArg (fun T : V →ₗ[ℂ] V => ((T (V.orthogonalProjectionOnto x)) : H)) hab
    change ((cornerRestrict V a (V.orthogonalProjectionOnto x) : V) : H) =
      ((cornerRestrict V b (V.orthogonalProjectionOnto x) : V) : H) at h
    rw [cornerRestrict_apply, cornerRestrict_apply] at h
    exact (congrArg (fun T : H →L[ℂ] H => T x) a.property.2).symm.trans
      (h.trans (congrArg (fun T : H →L[ℂ] H => T x) b.property.2))
  · intro T
    let a := V.subtypeL ∘L T.toContinuousLinearMap ∘L V.orthogonalProjectionOnto
    have ha : a ∈ corner V := by
      change V.starProjection * a = a ∧ a * V.starProjection = a
      constructor
      · ext x
        change V.starProjection (a x) = a x
        exact V.starProjection_eq_self_iff.mpr (T (V.orthogonalProjectionOnto x)).property
      · ext x
        have hx := V.orthogonalProjectionOnto_mem_subspace_eq_self (V.orthogonalProjectionOnto x)
        change (T (V.orthogonalProjectionOnto (V.orthogonalProjectionOnto x)) : H) =
          (T (V.orthogonalProjectionOnto x) : H)
        rw [hx]
    refine ⟨⟨a, ha⟩, ?_⟩
    ext x
    change (cornerRestrict V ⟨a, ha⟩ x : H) = (T x : H)
    rw [cornerRestrict_apply]
    change (T (V.orthogonalProjectionOnto x) : H) = (T x : H)
    rw [V.orthogonalProjectionOnto_mem_subspace_eq_self]

private def cornerMatrixEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (Unitization ℂ (corner V)) ≃ₐ[ℂ]
      Matrix (Fin n) (Fin n) ℂ ×
      Matrix (Fin n × Fin (Module.finrank ℂ V)) (Fin n × Fin (Module.finrank ℂ V)) ℂ := by
  let b := (stdOrthonormalBasis ℂ V).toBasis
  let e := (S66KTheory.splitUnitization (cornerRestrictAlg V) (cornerRestrictAlg_bijective V)).trans
    (AlgEquiv.prodCongr (AlgEquiv.refl) (LinearMap.toMatrixAlgEquiv b))
  exact e.mapMatrix.trans ((S66KTheory.matrixProdAlgEquiv _ _ _).trans
    (AlgEquiv.prodCongr (AlgEquiv.refl) (Matrix.compAlgEquiv _ _ _ _)))

set_option synthInstance.maxHeartbeats 100000 in
private theorem cornerMatrix_idempotents_intertwined (n : ℕ)
    (p q : Matrix (Fin n) (Fin n) (Unitization ℂ (corner V)))
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h₁ : Matrix.trace (cornerMatrixEquiv V n p).1 = Matrix.trace (cornerMatrixEquiv V n q).1)
    (h₂ : Matrix.trace (cornerMatrixEquiv V n p).2 = Matrix.trace (cornerMatrixEquiv V n q).2) :
    ∃ u : (Matrix (Fin n) (Fin n) (Unitization ℂ (corner V)))ˣ, u.val * p = q * u.val := by
  let f := cornerMatrixEquiv V n
  obtain ⟨u, hu⟩ := S66KTheory.pair_matrix_idempotent_conjugacy (hp.map f) (hq.map f) h₁ h₂
  refine ⟨Units.map f.symm.toMulEquiv.toMonoidHom u, ?_⟩
  apply f.injective
  change f (f.symm ↑u * p) = f (q * f.symm ↑u)
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using hu

end

end S66Compact

namespace S66Compact

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (V : Submodule ℂ H) [FiniteDimensional ℂ V]

private theorem cornerMatrix_trace_fst (n : ℕ)
    (p : Matrix (Fin n) (Fin n) (Unitization ℂ (corner V))) :
    Matrix.trace (cornerMatrixEquiv V n p).1 = ∑ i, (p i i).fst := rfl

private theorem cornerMatrix_trace_snd (n : ℕ)
    (p : Matrix (Fin n) (Fin n) (Unitization ℂ (corner V))) :
    Matrix.trace (cornerMatrixEquiv V n p).2 =
      (Module.finrank ℂ V : ℂ) * Matrix.trace (cornerMatrixEquiv V n p).1 +
      ∑ i, LinearMap.trace ℂ V (cornerRestrict V (p i i).snd) := by
  let b := (stdOrthonormalBasis ℂ V).toBasis
  let g := LinearMap.toMatrixAlgEquiv b
  let f := Unitization.lift (cornerRestrictAlg V)
  change (∑ ij : Fin n × Fin (Module.finrank ℂ V), g (f (p ij.1 ij.1)) ij.2 ij.2) = _
  rw [Fintype.sum_prod_type]
  have hh (T : V →ₗ[ℂ] V) : (∑ j, g T j j) = LinearMap.trace ℂ V T :=
    (LinearMap.trace_eq_matrix_trace ℂ b T).symm
  simp only [hh]
  have h (x : Unitization ℂ (corner V)) :
      f x = x.fst • (1 : V →ₗ[ℂ] V) + cornerRestrict V x.snd := by
    change algebraMap ℂ (V →ₗ[ℂ] V) x.fst + cornerRestrict V x.snd = _
    rw [Algebra.algebraMap_eq_smul_one]
  rw [cornerMatrix_trace_fst, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, map_add, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm (p i i).fst]

end

end S66Compact

namespace S66Compact

section

open Set
open scoped Matrix.Norms.Operator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def finiteRankTrace (a : H →L[ℂ] H) : ℂ :=
  LinearMap.trace ℂ (LinearMap.range a.toLinearMap)
    (a.toLinearMap.rangeRestrict.comp (LinearMap.range a.toLinearMap).subtype)

private theorem finiteRankTrace_corner (V : Submodule ℂ H) [FiniteDimensional ℂ V] (a : corner V) :
    finiteRankTrace (a : H →L[ℂ] H) = LinearMap.trace ℂ V (cornerRestrict V a) := by
  let T := (a : H →L[ℂ] H).toLinearMap
  have hr : LinearMap.range T ≤ V := by
    rintro y ⟨x, rfl⟩
    exact V.starProjection_eq_self_iff.mp
      (congrArg (fun S : H →L[ℂ] H => S x) a.property.1)
  let : FiniteDimensional ℂ (LinearMap.range T) := Submodule.finiteDimensional_of_le hr
  let j := Submodule.inclusion hr
  let g : V →ₗ[ℂ] LinearMap.range T := T.rangeRestrict.comp V.subtype
  have h₁ : g.comp j = T.rangeRestrict.comp (LinearMap.range T).subtype := rfl
  have h₂ : j.comp g = cornerRestrict V a := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (cornerRestrict_apply V a x).symm
  exact (congrArg (LinearMap.trace ℂ (LinearMap.range T)) h₁).symm.trans
    ((LinearMap.trace_comp_comm' j g).trans (congrArg (LinearMap.trace ℂ V) h₂))

private def includeCorner (V : Submodule ℂ H) [FiniteDimensional ℂ V] (n : ℕ) :
    Matrix (Fin n) (Fin n) (Unitization ℂ (corner V)) →ₐ[ℂ]
      Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)) :=
  (Unitization.starMap (cornerIncl V)).toAlgHom.mapMatrix

private theorem includeCorner_injective (V : Submodule ℂ H) [FiniteDimensional ℂ V] (n : ℕ) :
    Function.Injective (includeCorner V n) := by
  intro p q hpq
  apply Matrix.ext
  intro i j
  have h := congrArg (fun x : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)) => x i j) hpq
  have h₁ : (p i j).fst = (q i j).fst := by
    simpa [includeCorner, Unitization.starMap_apply, Unitization.algebraMap_eq_inl] using
      congrArg (fun z : Unitization ℂ (compactAlgebra H) => z.fst) h
  have h₂ : ((p i j).snd : H →L[ℂ] H) = ((q i j).snd : H →L[ℂ] H) := by
    simpa [includeCorner, cornerIncl, Unitization.starMap_apply, Unitization.algebraMap_eq_inl] using
      congrArg (fun z : Unitization ℂ (compactAlgebra H) => (z.snd : H →L[ℂ] H)) h
  exact Unitization.toProd_injective (Prod.ext h₁ (Subtype.ext h₂))

private theorem exists_includeCorner (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    {n : ℕ} (a : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)))
    (ha : ∀ i j, ((a i j).snd : H →L[ℂ] H) ∈ corner V) :
    ∃ b, includeCorner V n b = a := by
  refine ⟨fun i j => Unitization.mk ((a i j).fst, ⟨(a i j).snd, ha i j⟩), ?_⟩
  apply Matrix.ext
  intro i j
  change Unitization.starMap (cornerIncl V)
     (Unitization.mk ((a i j).fst, ⟨(a i j).snd, ha i j⟩)) = a i j
  apply Unitization.toProd_injective
  apply Prod.ext
  · simp [includeCorner, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]
  · apply Subtype.ext
    simp [includeCorner, cornerIncl, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]

private theorem common_includeCorner {n : ℕ}
    (p q : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)))
    (hp : ∀ i j, ((p i j).snd : H →L[ℂ] H) ∈ finiteRanks H)
    (hq : ∀ i j, ((q i j).snd : H →L[ℂ] H) ∈ finiteRanks H) :
    ∃ V : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ V,
      ∃ p' q', includeCorner V n p' = p ∧ includeCorner V n q' = q := by
  classical
  let t (a : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H))) : Finset (H →L[ℂ] H) :=
    Finset.univ.image (fun ij : Fin n × Fin n => ((a ij.1 ij.2).snd : H →L[ℂ] H))
  have ht (a : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)))
      (ha : ∀ i j, ((a i j).snd : H →L[ℂ] H) ∈ finiteRanks H) :
      (t a : Set (H →L[ℂ] H)) ⊆ finiteRanks H := by
    rintro b hb
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hb
    exact ha i j
  obtain ⟨V, hV, h⟩ := common_corner (t p ∪ t q) (by simpa using Set.union_subset (ht p hp) (ht q hq))
  let : FiniteDimensional ℂ V := hV
  have htmem (a : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H))) (i j : Fin n) :
      ((a i j).snd : H →L[ℂ] H) ∈ t a :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))
  obtain ⟨p', hp'⟩ := exists_includeCorner V p (fun i j =>
    h _ (Finset.mem_union.mpr (Or.inl (htmem p i j))))
  obtain ⟨q', hq'⟩ := exists_includeCorner V q (fun i j =>
    h _ (Finset.mem_union.mpr (Or.inr (htmem q i j))))
  exact ⟨V, hV, p', q', hp', hq'⟩

private def relativeTrace {n : ℕ}
    (p : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H))) : ℂ :=
  ∑ i, finiteRankTrace ((p i i).snd : H →L[ℂ] H)

private theorem relativeTrace_includeCorner (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    {n : ℕ} (p : Matrix (Fin n) (Fin n) (Unitization ℂ (corner V))) :
    relativeTrace (includeCorner V n p) = Matrix.trace (cornerMatrixEquiv V n p).2 -
      (Module.finrank ℂ V : ℂ) * Matrix.trace (cornerMatrixEquiv V n p).1 := by
  rw [cornerMatrix_trace_snd, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [includeCorner, cornerIncl, Unitization.starMap_apply, Unitization.algebraMap_eq_inl] using
    finiteRankTrace_corner V (p i i).snd

end

end S66Compact

open Set
open scoped Matrix.Norms.Operator Ring

namespace S66KTheory

theorem finite_dimensional_isUnit_of_map {B R : Type*} [Ring B] [Algebra ℂ B]
    [FiniteDimensional ℂ B] [Ring R] [Algebra ℂ R] (f : B →ₐ[ℂ] R)
    (hf : Function.Injective f) {x : B} (hx : IsUnit (f x)) : IsUnit x := by
  apply (Algebra.lmul_isUnit_iff (R := ℂ)).mp
  let T : B →ₗ[ℂ] B := Algebra.lmul ℂ B x
  apply (LinearMap.isUnit_iff_ker_eq_bot T).mpr
  apply LinearMap.ker_eq_bot.mpr
  intro a b hab
  apply hf
  change x * a = x * b at hab
  have hh : f x * f a = f x * f b := by simpa only [map_mul] using congrArg f hab
  obtain ⟨u, hu⟩ := hx
  rw [← hu] at hh
  have h := congrArg (fun y : R => u.inv * y) hh
  simpa only [← mul_assoc, u.inv_val, one_mul] using h

theorem finite_dimensional_close_intertwiner {B R : Type*} [Ring B] [Algebra ℂ B]
    [FiniteDimensional ℂ B] [NormedRing R] [NormedAlgebra ℂ R] [HasSummableGeomSeries R]
    (f : B →ₐ[ℂ] R) (hf : Function.Injective f) {p q : B}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h : ‖(f q - f p) * (2 * f p - 1)‖ < 1) :
    ∃ w : Bˣ, (w : B) * p = q * w := by
  let a := 1 + (q - p) * (2 * p - 1)
  have he : a = q * p + (1 - q) * (1 - p) := by
    rw [← sub_eq_zero]
    calc
      _ = -(2 * (p * p - p)) := by dsimp [a]; noncomm_ring
      _ = 0 := by rw [hp.eq, sub_self, mul_zero, neg_zero]
  have hunit : IsUnit (f a) := by
    by_contra hn
    have hball : f a ∈ Metric.ball (1 : R) 1 := by
      simpa only [Metric.mem_ball, dist_eq_norm, a, map_add, map_one, map_mul, map_sub,
        map_ofNat, add_sub_cancel_left] using h
    exact nonunits.subset_compl_ball hn hball
  obtain ⟨w, hw⟩ := finite_dimensional_isUnit_of_map f hf hunit
  refine ⟨w, ?_⟩
  rw [hw]
  calc
    a * p = q * p := by
      simp only [he, add_mul, mul_assoc, hp.eq, hp.one_sub_mul_self, mul_zero, add_zero]
    _ = q * a := by
      simp only [he, mul_add, ← mul_assoc, hq.eq, hq.mul_one_sub_self, zero_mul, add_zero]

end S66KTheory


namespace S66KTheory

open Set Metric

theorem idempotent_subtype_ball_close {R : Type*} [NormedRing R]
    (p : {x : R // IsIdempotentElem x}) :
    ∃ U : Set {x : R // IsIdempotentElem x}, IsOpen U ∧ p ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, ‖((b : R) - a) * (2 * (a : R) - 1)‖ < 1 := by
  let c : ℝ := ‖(2 : R)‖ * (‖(p : R)‖ + 1) + ‖(1 : R)‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let ε : ℝ := min 1 ((2 * (c + 1))⁻¹)
  have he : 0 < ε := lt_min zero_lt_one (inv_pos.mpr (by linarith))
  refine ⟨ball p ε, isOpen_ball, mem_ball_self he, ?_⟩
  intro a ha b hb
  have hap : ‖(a : R) - p‖ < ε := by simpa [mem_ball, Subtype.dist_eq, dist_eq_norm] using ha
  have hbp : ‖(b : R) - p‖ < ε := by simpa [mem_ball, Subtype.dist_eq, dist_eq_norm] using hb
  have hal : ‖(a : R)‖ ≤ ‖(p : R)‖ + 1 := by
    calc
      _ = ‖((a : R) - p) + (p : R)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hap.le.trans (min_le_left (1 : ℝ) _)])
  have ha2 : ‖2 * (a : R) - 1‖ ≤ c := by
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hal (norm_nonneg _))
  have hba : ‖(b : R) - a‖ ≤ 2 * ε := by
    rw [← sub_sub_sub_cancel_right (b : R) (a : R) (p : R)]
    exact (norm_sub_le _ _).trans (by linarith)
  have hεc : (2 * ε) * c < 1 := by
    calc
      _ ≤ (2 * (2 * (c + 1))⁻¹) * c := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hc
      _ = c / (c + 1) := by
        field_simp [show c + 1 ≠ 0 by linarith]
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact (norm_mul_le _ _).trans_lt ((mul_le_mul hba ha2 (norm_nonneg _) (by positivity)).trans_lt hεc)

end S66KTheory

namespace S66Compact

section

open Set Metric
open scoped Matrix.Norms.Operator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem matrixTrace_eq_of_unit_intertwiner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : Matrix ι ι ℂ} {w : (Matrix ι ι ℂ)ˣ} (h : (w : Matrix ι ι ℂ) * p = q * w) :
    Matrix.trace p = Matrix.trace q := by
  calc
    _ = Matrix.trace ((w : Matrix ι ι ℂ) * p * ↑(w⁻¹)) := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [h, mul_assoc, Units.mul_inv, mul_one]

set_option maxHeartbeats 500000 in
private theorem relativeTrace_close_of_finiteRank (n : ℕ)
    (p q : Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H)))
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hp' : ∀ i j, ((p i j).snd : H →L[ℂ] H) ∈ finiteRanks H)
    (hq' : ∀ i j, ((q i j).snd : H →L[ℂ] H) ∈ finiteRanks H)
    (h : @Norm.norm _ (Matrix.linftyOpNormedRing (n := Fin n) (α := Unitization ℂ (compactAlgebra H))).toNorm
      ((q - p) * (2 * p - 1)) < 1) :
    relativeTrace p = relativeTrace q := by
  obtain ⟨V, hV, a, b, rfl, rfl⟩ := common_includeCorner p q hp' hq'
  let : FiniteDimensional ℂ V := hV
  let : FiniteDimensional ℂ (Unitization ℂ (corner V)) :=
    (Unitization.linearEquiv ℂ ℂ (corner V)).symm.finiteDimensional
  let B := Matrix (Fin n) (Fin n) (Unitization ℂ (corner V))
  let M := Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H))
  let ring : NormedRing M := Matrix.linftyOpNormedRing
  let alg : NormedAlgebra ℂ M := Matrix.linftyOpNormedAlgebra
  have hcomplete : @CompleteSpace M ring.toUniformSpace := Matrix.instCompleteSpace _ _ _
  have geom : @HasSummableGeomSeries M ring := by
    let : NormedRing M := ring
    let : CompleteSpace M := hcomplete
    exact inferInstance
  let f := includeCorner V n
  have hf := includeCorner_injective V n
  have ha : IsIdempotentElem a := hf (by simpa only [map_mul] using hp.eq)
  have hb : IsIdempotentElem b := hf (by simpa only [map_mul] using hq.eq)
  obtain ⟨u, hu⟩ := @S66KTheory.finite_dimensional_close_intertwiner B M _ _ _ ring alg geom f hf a b ha hb h
  let g := cornerMatrixEquiv V n
  let g₁ := (AlgHom.fst ℂ _ _).comp g.toAlgHom
  let g₂ := (AlgHom.snd ℂ _ _).comp g.toAlgHom
  have hd₁ : g₁ ↑u * g₁ a = g₁ b * g₁ ↑u := by
    simpa only [map_mul] using congrArg g₁ hu
  have hd₂ : g₂ ↑u * g₂ a = g₂ b * g₂ ↑u := by
    simpa only [map_mul] using congrArg g₂ hu
  have ht₁ := matrixTrace_eq_of_unit_intertwiner (w := Units.map g₁.toMonoidHom u) hd₁
  have ht₂ := matrixTrace_eq_of_unit_intertwiner (w := Units.map g₂.toMonoidHom u) hd₂
  rw [relativeTrace_includeCorner, relativeTrace_includeCorner]
  exact congrArg₂ (fun x y : ℂ => x - (Module.finrank ℂ V : ℂ) * y) ht₂ ht₁

end

end S66Compact

open Set Filter Topology

namespace S66KTheory

variable {X Y : Type*} [TopologicalSpace X]

theorem extend_locally_constant_on_dense (D : Set X) (hD : Dense D) (v : D → Y)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ c : Y, ∀ b : D, b.val ∈ U → v b = c) :
    ∃ f : X → Y, IsLocallyConstant f ∧ ∀ b : D, f b = v b := by
  classical
  choose U hu hxu c hc using h
  have he (x y : X) (hy : y ∈ U x) : c y = c x := by
    obtain ⟨z, hzd, hz⟩ := hD.exists_mem_open ((hu y).inter (hu x)) ⟨y, hxu y, hy⟩
    exact (hc y ⟨z, hzd⟩ hz.1).symm.trans (hc x ⟨z, hzd⟩ hz.2)
  refine ⟨c, (IsLocallyConstant.iff_eventually_eq _).mpr ?_, fun b => (hc b b (hxu b)).symm⟩
  intro x
  have hh : ∀ᶠ y in 𝓝 x, y ∈ U x := (hu x).mem_nhds (hxu x)
  exact hh.mono (he x)

theorem locally_constant_dense_unique (D : Set X) (hD : Dense D) {f g : X → Y}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (he : ∀ b ∈ D, f b = g b) : f = g := by
  funext x
  obtain ⟨U, hU, hxU, hu⟩ := hf.exists_open x
  obtain ⟨V, hV, hxV, hv⟩ := hg.exists_open x
  obtain ⟨z, hzD, hz⟩ := hD.exists_mem_open (hU.inter hV) ⟨x, hxU, hxV⟩
  exact (hu z hz.1).symm.trans ((he z hzD).trans (hv z hz.2))

theorem locally_constant_path_endpoints {f : X → Y} (hf : IsLocallyConstant f) {x y : X}
    (p : Path x y) : f x = f y := by
  have h := (hf.comp_continuous p.continuous).apply_eq_of_preconnectedSpace 0 1
  simpa only [Function.comp_apply, p.source, p.target] using h

end S66KTheory


open OMA.S_mo_149377
open scoped CStarAlgebra

namespace S66KTheory

variable {A : Type*} [NonUnitalCStarAlgebra A]

noncomputable section

abbrev ZeroMatrix (A : Type*) [NonUnitalCStarAlgebra A] (n : ℕ) :=
  {p : Matrix (Fin n) (Fin n) (Unitization ℂ A) // IsIdempotentElem p}

def asKMatrix {n : ℕ} (p : ZeroMatrix A n) : KMatrix A 0 n :=
  ⟨p.val, by simpa [Admissible] using p.property.eq⟩

abbrev zeroRelation (A : Type*) [NonUnitalCStarAlgebra A] :
    AddSubgroup (FreeAbelianGroup (KGenerator A 0)) :=
  AddSubgroup.closure {r | KRelation A 0 r}

def classOf {n : ℕ} (p : ZeroMatrix A n) : KGroup A 0 :=
  QuotientAddGroup.mk' (zeroRelation A) (FreeAbelianGroup.of ⟨n, asKMatrix p⟩)

theorem classOf_eq_of_joined {n : ℕ} (p q : ZeroMatrix A n) (h : Joined p q) :
    classOf p = classOf q := by
  obtain ⟨γ⟩ := h
  have hc : Continuous (asKMatrix (n := n) (A := A)) := continuous_subtype_val.subtype_mk _
  let δ := γ.map hc
  suffices hh : classOf p - classOf q = 0 from sub_eq_zero.mp hh
  unfold classOf
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (KRelation.homotopy _ _ δ))

def blockZero {m n : ℕ} (p : ZeroMatrix A m) (q : ZeroMatrix A n) : ZeroMatrix A (m+n) :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.val 0 0 q.val), by
    let F := Matrix.reindexAlgEquiv ℂ (Unitization ℂ A) (finSumFinEquiv (m := m) (n := n))
    change IsIdempotentElem (F (Matrix.fromBlocks p.val 0 0 q.val))
    apply IsIdempotentElem.map
    change Matrix.fromBlocks p.val 0 0 q.val * Matrix.fromBlocks p.val 0 0 q.val =
      Matrix.fromBlocks p.val 0 0 q.val
    simp [Matrix.fromBlocks_multiply, p.property.eq, q.property.eq]⟩

theorem classOf_block {m n : ℕ} (p : ZeroMatrix A m) (q : ZeroMatrix A n) :
    classOf (blockZero p q) = classOf p + classOf q := by
  have h := (QuotientAddGroup.eq_zero_iff (N := zeroRelation A) _).mpr
    (AddSubgroup.subset_closure
      (KRelation.blockSum (asKMatrix p) (asKMatrix q) (asKMatrix (blockZero p q)) rfl))
  change (QuotientAddGroup.mk' (zeroRelation A)) _ = 0 at h
  rw [map_sub, map_sub] at h
  change classOf (blockZero p q) - classOf p - classOf q = 0 at h
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)

def scalarZero {n : ℕ} (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}) : ZeroMatrix A n :=
  ⟨p.val.map (algebraMap ℂ (Unitization ℂ A)), p.property.map (algebraMap ℂ (Unitization ℂ A)).mapMatrix⟩

theorem classOf_scalar {n : ℕ} (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}) :
    classOf (scalarZero (A := A) p) = 0 := by
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure
    (KRelation.scalar (asKMatrix (scalarZero p)) p.val (by simpa [Admissible] using p.property.eq) rfl))

def repeatBlock (p : ZeroMatrix A 1) (n : ℕ) : ZeroMatrix A n := by
  induction n with
  | zero => exact ⟨0, IsIdempotentElem.zero⟩
  | succ n ih => exact blockZero ih p

theorem classOf_repeatBlock (p : ZeroMatrix A 1) (n : ℕ) :
    classOf (repeatBlock p n) = n • classOf p := by
  induction n with
  | zero =>
    change classOf (scalarZero (A := A) ⟨0, IsIdempotentElem.zero⟩) = _
    rw [classOf_scalar, zero_nsmul]
  | succ n ih =>
    change classOf (blockZero (repeatBlock p n) p) = _
    rw [classOf_block, ih, succ_nsmul]

def liftZeroInvariant {G : Type*} [AddCommGroup G]
    (v : ∀ n, ZeroMatrix A n → G)
    (hpath : ∀ n (p q : ZeroMatrix A n), Joined p q → v n p = v n q)
    (hblock : ∀ m n (p : ZeroMatrix A m) (q : ZeroMatrix A n),
      v (m+n) (blockZero p q) = v m p + v n q)
    (hscalar : ∀ n (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}),
      v n (scalarZero p) = 0) : KGroup A 0 →+ G := by
  let back {n : ℕ} (p : KMatrix A 0 n) : ZeroMatrix A n :=
    ⟨p.val, by simpa [Admissible, IsIdempotentElem] using p.property⟩
  let F : FreeAbelianGroup (KGenerator A 0) →+ G :=
    FreeAbelianGroup.lift fun p => v p.1 (back p.2)
  apply QuotientAddGroup.lift (zeroRelation A) F
  apply (AddSubgroup.closure_le _).mpr
  intro r hr
  change F r = 0
  cases hr with
  | homotopy p q γ =>
    simpa [F] using sub_eq_zero.mpr (hpath _ (back p) (back q)
      ⟨γ.map (continuous_subtype_val.subtype_mk _)⟩)
  | blockSum p q z hz =>
    have h : back z = blockZero (back p) (back q) := Subtype.ext hz
    simp only [map_sub, F, FreeAbelianGroup.lift_apply_of, h, hblock, add_sub_cancel_left, sub_self]
  | scalar p s hs hp =>
    have hs' : IsIdempotentElem s := by simpa [Admissible, IsIdempotentElem] using hs
    have h : back p = scalarZero ⟨s, hs'⟩ := Subtype.ext hp
    simpa [F, h] using hscalar _ ⟨s, hs'⟩

end
end S66KTheory


namespace S66KTheory

open Set

theorem block_diag_sum {R G : Type*} [Zero R] [AddCommMonoid G]
    {m n : ℕ} (p : Matrix (Fin m) (Fin m) R) (q : Matrix (Fin n) (Fin n) R) (f : R → G) :
    (∑ i, f (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p 0 0 q) i i)) =
      (∑ i, f (p i i)) + ∑ j, f (q j j) := by
  rw [← finSumFinEquiv.sum_comp]
  simp [Matrix.reindex_apply, Fintype.sum_sum_type]

theorem continuous_blockZero {A : Type*} [NonUnitalCStarAlgebra A] (m n : ℕ) :
    Continuous (fun p : ZeroMatrix A m × ZeroMatrix A n => blockZero p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun p : ZeroMatrix A m × ZeroMatrix A n =>
    Matrix.fromBlocks p.1.val 0 0 p.2.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  generalize finSumFinEquiv.symm i = i'
  generalize finSumFinEquiv.symm j = j'
  cases i' <;> cases j'
  · exact (continuous_subtype_val.comp continuous_fst).matrix_elem _ _
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_subtype_val.comp continuous_snd).matrix_elem _ _

noncomputable def scalarComponent {A : Type*} [NonUnitalCStarAlgebra A] {n : ℕ}
    (p : ZeroMatrix A n) : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x} :=
  ⟨_, p.property.map (Unitization.fstHom ℂ A).mapMatrix⟩

noncomputable def scalarTrace {A : Type*} [NonUnitalCStarAlgebra A] {n : ℕ}
    (p : ZeroMatrix A n) : ℂ := Matrix.trace (scalarComponent p).val

theorem scalarTrace_block {A : Type*} [NonUnitalCStarAlgebra A] {m n : ℕ}
    (p : ZeroMatrix A m) (q : ZeroMatrix A n) :
    scalarTrace (blockZero p q) = scalarTrace p + scalarTrace q :=
  block_diag_sum p.val q.val (fun a => a.fst)

theorem scalarTrace_scalar {A : Type*} [NonUnitalCStarAlgebra A] {n : ℕ}
    (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}) :
    scalarTrace (scalarZero (A := A) p) = Matrix.trace p.val := by
  change (∑ i, ((algebraMap ℂ (Unitization ℂ A)) (p.val i i)).fst) = _
  simp [Unitization.algebraMap_eq_inl, Matrix.trace]

end S66KTheory

namespace S66Compact

section

open Set Metric S66KTheory
open scoped Matrix.Norms.Operator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def finiteMatrix (n : ℕ) : Set (ZeroMatrix (compactAlgebra H) n) :=
  {p | ∀ i j, ((p.val i j).snd : H →L[ℂ] H) ∈ finiteRanks H}

private theorem finiteMatrix_dense (n : ℕ) : Dense (finiteMatrix (H := H) n) := by
  let M := Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H))
  let ring : NormedRing M := Matrix.linftyOpNormedRing
  let alg : NormedAlgebra ℂ M := Matrix.linftyOpNormedAlgebra
  have hcM : @CompleteSpace M ring.toUniformSpace := Matrix.instCompleteSpace _ _ _
  let : NormedRing M := ring
  intro p
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q, hq, hpq⟩ := @idempotent_approximation M ring alg hcM _
    (dense_finiteRanks_entries n) (finiteRanks_in_closed_subalgebra n) p ε hε
  refine ⟨q, hq, ?_⟩
  simpa only [dist_comm p q, Subtype.dist_eq, dist_eq_norm] using hpq

private theorem relativeTrace_extend (n : ℕ) :
    ∃ I : ZeroMatrix (compactAlgebra H) n → ℂ, IsLocallyConstant I ∧
      ∀ p : (finiteMatrix (H := H) n), I p = relativeTrace p.val.val := by
  let M := Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H))
  let ring : NormedRing M := Matrix.linftyOpNormedRing
  refine extend_locally_constant_on_dense _ (finiteMatrix_dense n) _ fun p => ?_
  obtain ⟨U, hU, hp, hclose⟩ := @idempotent_subtype_ball_close M ring p
  obtain ⟨q, hq, hqU⟩ := (finiteMatrix_dense n).exists_mem_open hU ⟨p, hp⟩
  refine ⟨U, hU, hp, relativeTrace q.val, fun x hx => ?_⟩
  exact relativeTrace_close_of_finiteRank n x.val.val q.val x.val.property q.property
    x.property hq (hclose x hx q hqU)

private def index (n : ℕ) : ZeroMatrix (compactAlgebra H) n → ℂ :=
  Classical.choose (relativeTrace_extend (H := H) n)

private theorem index_locallyConstant (n : ℕ) : IsLocallyConstant (index (H := H) n) :=
  (Classical.choose_spec (relativeTrace_extend (H := H) n)).1

private theorem index_eq_relativeTrace {n : ℕ} {p : ZeroMatrix (compactAlgebra H) n}
    (hp : p ∈ finiteMatrix n) : index n p = relativeTrace p.val :=
  (Classical.choose_spec (relativeTrace_extend (H := H) n)).2 ⟨p, hp⟩

private theorem finiteMatrix_block {m n : ℕ} {p : ZeroMatrix (compactAlgebra H) m}
    {q : ZeroMatrix (compactAlgebra H) n} (hp : p ∈ finiteMatrix m) (hq : q ∈ finiteMatrix n) :
    blockZero p q ∈ finiteMatrix (m+n) := by
  intro i j
  change ((Matrix.fromBlocks p.val 0 0 q.val (finSumFinEquiv.symm i)
    (finSumFinEquiv.symm j)).snd : H →L[ℂ] H) ∈ finiteRanks H
  generalize finSumFinEquiv.symm i = i'
  generalize finSumFinEquiv.symm j = j'
  cases i' <;> cases j'
  · exact hp _ _
  · exact (finiteRanks H).zero_mem
  · exact (finiteRanks H).zero_mem
  · exact hq _ _

private theorem relativeTrace_block {m n : ℕ} (p : ZeroMatrix (compactAlgebra H) m)
    (q : ZeroMatrix (compactAlgebra H) n) :
    relativeTrace (blockZero p q).val = relativeTrace p.val + relativeTrace q.val :=
  block_diag_sum p.val q.val (fun a => finiteRankTrace (a.snd : H →L[ℂ] H))

private theorem index_block {m n : ℕ} (p : ZeroMatrix (compactAlgebra H) m)
    (q : ZeroMatrix (compactAlgebra H) n) :
    index (m+n) (blockZero p q) = index m p + index n q := by
  let f (z : ZeroMatrix (compactAlgebra H) m × ZeroMatrix (compactAlgebra H) n) :=
    index (m+n) (blockZero z.1 z.2)
  let g (z : ZeroMatrix (compactAlgebra H) m × ZeroMatrix (compactAlgebra H) n) :=
    index m z.1 + index n z.2
  have hf : IsLocallyConstant f := (index_locallyConstant _).comp_continuous (continuous_blockZero m n)
  have hg : IsLocallyConstant g := ((index_locallyConstant m).comp_continuous continuous_fst).add
    ((index_locallyConstant n).comp_continuous continuous_snd)
  have h := locally_constant_dense_unique _ ((finiteMatrix_dense m).prod (finiteMatrix_dense n)) hf hg (by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change index (m+n) (blockZero a b) = index m a + index n b
    rw [index_eq_relativeTrace (finiteMatrix_block ha hb), index_eq_relativeTrace ha,
      index_eq_relativeTrace hb, relativeTrace_block])
  exact congrFun h (p, q)

private theorem finiteRankTrace_zero : finiteRankTrace (0 : H →L[ℂ] H) = 0 := by
  unfold finiteRankTrace
  suffices hh : (ContinuousLinearMap.toLinearMap (0 : H →L[ℂ] H)).rangeRestrict.comp
      (LinearMap.range (ContinuousLinearMap.toLinearMap (0 : H →L[ℂ] H))).subtype = 0 by rw [hh, map_zero]
  ext x
  rfl

private theorem finiteMatrix_scalar {n : ℕ}
    (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}) :
    scalarZero (A := compactAlgebra H) p ∈ finiteMatrix n := by
  intro i j
  change (((algebraMap ℂ (Unitization ℂ (compactAlgebra H))) (p.val i j)).snd :
    H →L[ℂ] H) ∈ finiteRanks H
  simpa [Unitization.algebraMap_eq_inl] using (finiteRanks H).zero_mem

private theorem index_scalar {n : ℕ}
    (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}) :
    index n (scalarZero (A := compactAlgebra H) p) = 0 := by
  rw [index_eq_relativeTrace (finiteMatrix_scalar p)]
  unfold relativeTrace
  simp [scalarZero, Unitization.algebraMap_eq_inl, finiteRankTrace_zero]

private def groupIndex : KGroup (compactAlgebra H) 0 →+ ℂ :=
  liftZeroInvariant index (fun _ _ _ ⟨γ⟩ => locally_constant_path_endpoints (index_locallyConstant _) γ)
    (fun _ _ => index_block) (fun _ => index_scalar)

end
end S66Compact

namespace S66KTheory

open Set
open OMA.S_mo_149377

noncomputable section

variable {A : Type*} [NonUnitalCStarAlgebra A]

theorem liftZeroInvariant_classOf {G : Type*} [AddCommGroup G]
    (v : ∀ n, ZeroMatrix A n → G)
    (hpath : ∀ n (p q : ZeroMatrix A n), Joined p q → v n p = v n q)
    (hblock : ∀ m n (p : ZeroMatrix A m) (q : ZeroMatrix A n),
      v (m+n) (blockZero p q) = v m p + v n q)
    (hscalar : ∀ n (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}),
      v n (scalarZero p) = 0)
    {n : ℕ} (p : ZeroMatrix A n) :
    liftZeroInvariant v hpath hblock hscalar (classOf p) = v n p := by
  simp [liftZeroInvariant, classOf, asKMatrix, QuotientAddGroup.mk'_apply]

theorem cyclic_group_from_zeroMatrix (v : KGroup A 0 →+ ℂ) (e : ZeroMatrix A 1)
    (he : v (classOf e) = 1)
    (h : ∀ n (p : ZeroMatrix A n), ∃ k : ℤ, classOf p = k • classOf e) :
    Nonempty (KGroup A 0 ≃+ ℤ) := by
  let f := zmultiplesHom (KGroup A 0) (classOf e)
  have heq : v.comp f = Int.castAddHom ℂ := by
    apply AddMonoidHom.ext_int
    simpa [f] using he
  have hf : Function.Injective f := by
    intro x y hxy
    have hh := congrArg v hxy
    change (v.comp f) x = (v.comp f) y at hh
    rw [heq] at hh
    exact Int.cast_injective hh
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (zeroRelation A) a
    induction x using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of g =>
      rcases g with ⟨n, p⟩
      let q : ZeroMatrix A n := ⟨p.val, by simpa [Admissible, IsIdempotentElem] using p.property⟩
      obtain ⟨k, hk⟩ := h n q
      exact ⟨k, hk.symm⟩
    | neg x hx =>
      obtain ⟨k, hk⟩ := hx
      exact ⟨-k, by simpa using congrArg Neg.neg hk⟩
    | add x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨k+l, by simp [hk, hl]⟩
  exact ⟨(AddEquiv.ofBijective f ⟨hf, hsurj⟩).symm⟩

private def zeroBlock {A : Type*} [NonUnitalCStarAlgebra A] (n : ℕ) : ZeroMatrix A n :=
  scalarZero ⟨0, IsIdempotentElem.zero⟩

theorem classes_generated_by_rank (J : ∀ n, ZeroMatrix A n → ℂ)
    (D : ∀ n, Set (ZeroMatrix A n))
    (happrox : ∀ n (p : ZeroMatrix A n), ∃ q ∈ D n, Joined p q)
    (hblock : ∀ m n (p : ZeroMatrix A m) (q : ZeroMatrix A n),
      J (m+n) (blockZero p q) = J m p + J n q)
    (hDblock : ∀ m n (p : ZeroMatrix A m) (q : ZeroMatrix A n), p ∈ D m → q ∈ D n →
      blockZero p q ∈ D (m+n))
    (hDscalar : ∀ n (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}),
      scalarZero p ∈ D n)
    (hscalar : ∀ n (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}), J n (scalarZero p) = 0)
    (hcompare : ∀ n (p q : ZeroMatrix A n), p ∈ D n → q ∈ D n →
      scalarTrace p = scalarTrace q → J n p = J n q → Joined p q)
    (hint : ∀ n (p : ZeroMatrix A n), p ∈ D n → ∃ a b : ℕ, J n p = (b : ℂ) - (a : ℂ))
    (e : ZeroMatrix A 1) (he : e ∈ D 1) (heS : scalarTrace e = 0) (heJ : J 1 e = 1) :
    ∀ n (p : ZeroMatrix A n), ∃ k : ℤ, classOf p = k • classOf e := by
  have hE (k : ℕ) : repeatBlock e k ∈ D k ∧ scalarTrace (repeatBlock e k) = 0 ∧
      J k (repeatBlock e k) = (k : ℂ) := by
    induction k with
    | zero =>
      change zeroBlock (A := A) 0 ∈ D 0 ∧ scalarTrace (zeroBlock (A := A) 0) = 0 ∧
        J 0 (zeroBlock 0) = (0 : ℕ)
      refine ⟨hDscalar _ _, ?_, ?_⟩
      · simp only [zeroBlock, scalarTrace_scalar, Matrix.trace_zero]
      · simp only [zeroBlock, hscalar, Nat.cast_zero]
    | succ k ih =>
      change blockZero (repeatBlock e k) e ∈ D (k+1) ∧ scalarTrace (blockZero (repeatBlock e k) e) = 0 ∧
        J (k+1) (blockZero (repeatBlock e k) e) = ((k+1 : ℕ) : ℂ)
      refine ⟨hDblock _ _ _ _ ih.1 he, ?_, ?_⟩
      · rw [scalarTrace_block, ih.2.1, heS, add_zero]
      · rw [hblock, ih.2.2, heJ, Nat.cast_add, Nat.cast_one]
  intro n p
  obtain ⟨q, hqD, hpq⟩ := happrox n p
  obtain ⟨a, b, hab⟩ := hint n q hqD
  let S := scalarZero (A := A) (scalarComponent q)
  let L := blockZero (blockZero q (repeatBlock e a)) (zeroBlock (A := A) b)
  let R := blockZero (blockZero S (zeroBlock (A := A) a)) (repeatBlock e b)
  have hL : L ∈ D ((n+a)+b) :=
    hDblock _ _ _ _ (hDblock _ _ _ _ hqD (hE a).1) (hDscalar _ _)
  have hR : R ∈ D ((n+a)+b) :=
    hDblock _ _ _ _ (hDblock _ _ _ _ (hDscalar _ _) (hDscalar _ _)) (hE b).1
  have hS : scalarTrace L = scalarTrace R := by
    dsimp only [L, R]
    rw [scalarTrace_block, scalarTrace_block, scalarTrace_block, scalarTrace_block]
    simp only [(hE a).2.1, (hE b).2.1, zeroBlock, scalarTrace_scalar, Matrix.trace_zero,
      add_zero, S]
    rfl
  have hJ : J ((n+a)+b) L = J ((n+a)+b) R := by
    dsimp only [L, R]
    rw [hblock, hblock, hblock, hblock, hab, (hE a).2.2, (hE b).2.2]
    simp only [S, zeroBlock, hscalar]
    ring
  have eq := classOf_eq_of_joined L R (hcompare _ _ _ hL hR hS hJ)
  have heq : classOf q + a • classOf e = b • classOf e := by
    simpa only [L, R, S, zeroBlock, classOf_block, classOf_repeatBlock, classOf_scalar,
      add_zero, zero_add] using eq
  refine ⟨(b : ℤ) - (a : ℤ), ?_⟩
  rw [classOf_eq_of_joined _ _ hpq, sub_zsmul]
  simpa only [natCast_zsmul, sub_eq_add_neg] using eq_sub_of_add_eq heq

end
end S66KTheory

namespace S66Compact

section

open Set S66KTheory OMA.S_mo_149377 InnerProductSpace
open scoped Matrix.Norms.Operator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem matrix_trace_nat {ι : Type*} [Fintype ι] [DecidableEq ι] {p : Matrix ι ι ℂ}
    (hp : IsIdempotentElem p) : ∃ k : ℕ, Matrix.trace p = (k : ℂ) := by
  let f := Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)
  have h := (LinearMap.isProj_range_iff_isIdempotentElem (f p)).mpr (hp.map f)
  refine ⟨Module.finrank ℂ (LinearMap.range (f p)), ?_⟩
  have hh := h.trace
  change LinearMap.trace ℂ (ι → ℂ) p.toLin' = _ at hh
  simpa only [Matrix.trace_toLin'_eq] using hh

private theorem finite_index_integral (n : ℕ) (p : ZeroMatrix (compactAlgebra H) n)
    (hp : p ∈ finiteMatrix n) : ∃ a b : ℕ, index n p = (b : ℂ) - (a : ℂ) := by
  obtain ⟨V, hV, a, -, ha, -⟩ := common_includeCorner p.val p.val hp hp
  let : FiniteDimensional ℂ V := hV
  let f := includeCorner V n
  let g := cornerMatrixEquiv V n
  have haI : IsIdempotentElem a := (includeCorner_injective V n) (by
    simp only [map_mul, ha, p.property.eq])
  have hg := haI.map g
  obtain ⟨k, hk⟩ := matrix_trace_nat (congrArg Prod.fst hg.eq)
  obtain ⟨l, hl⟩ := matrix_trace_nat (congrArg Prod.snd hg.eq)
  refine ⟨Module.finrank ℂ V * k, l, ?_⟩
  rw [index_eq_relativeTrace hp, ← ha, relativeTrace_includeCorner, hk, hl, Nat.cast_mul]

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem finite_index_joined (n : ℕ) (p q : ZeroMatrix (compactAlgebra H) n)
    (hp : p ∈ finiteMatrix n) (hq : q ∈ finiteMatrix n)
    (hS : scalarTrace p = scalarTrace q) (hI : index n p = index n q) : Joined p q := by
  obtain ⟨V, hV, a, b, ha, hb⟩ := common_includeCorner p.val q.val hp hq
  let : FiniteDimensional ℂ V := hV
  let : FiniteDimensional ℂ (Unitization ℂ (corner V)) :=
    (Unitization.linearEquiv ℂ ℂ (corner V)).symm.finiteDimensional
  let f := includeCorner V n
  let g := cornerMatrixEquiv V n
  have haI : IsIdempotentElem a := (includeCorner_injective V n) (by
    simp only [map_mul, ha, p.property.eq])
  have hbI : IsIdempotentElem b := (includeCorner_injective V n) (by
    simp only [map_mul, hb, q.property.eq])
  have h₁ : Matrix.trace (g a).1 = Matrix.trace (g b).1 := by
    change (∑ i, (a i i).fst) = ∑ i, (b i i).fst
    have hh (t : Matrix (Fin n) (Fin n) (Unitization ℂ (corner V))) (i j : Fin n) :
        (includeCorner V n t i j).fst = (t i j).fst := by
      simp [includeCorner, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]
    unfold scalarTrace scalarComponent at hS
    change (∑ i, (p.val i i).fst) = ∑ i, (q.val i i).fst at hS
    rw [← ha, ← hb] at hS
    simpa only [hh] using hS
  have h₂ : Matrix.trace (g a).2 = Matrix.trace (g b).2 := by
    rw [index_eq_relativeTrace hp, index_eq_relativeTrace hq, ← ha, ← hb,
      relativeTrace_includeCorner, relativeTrace_includeCorner, h₁] at hI
    exact sub_left_inj.mp hI
  obtain ⟨u, hu⟩ := cornerMatrix_idempotents_intertwined V n a b haI hbI h₁ h₂
  let M := Matrix (Fin n) (Fin n) (Unitization ℂ (compactAlgebra H))
  let ring : NormedRing M := Matrix.linftyOpNormedRing
  let alg : NormedAlgebra ℂ M := Matrix.linftyOpNormedAlgebra
  have hcM : @CompleteSpace M ring.toUniformSpace := Matrix.instCompleteSpace _ _ _
  have geom : @HasSummableGeomSeries M ring := by
    let : NormedRing M := ring
    let : CompleteSpace M := hcM
    exact inferInstance
  have huf : IsUnit (f u.val) := u.isUnit.map f
  have hspec : (spectrum ℂ (f u.val - 1)).Finite := by
    rw [← map_one f, ← map_sub]
    exact (finiteSpectrum (u.val - 1)).subset (AlgHom.spectrum_apply_subset f _)
  apply @joined_of_intertwiner M ring alg geom p q (f u.val) huf hspec
  change f u.val * p.val = q.val * f u.val
  rw [← ha, ← hb, ← map_mul, ← map_mul, hu]

private def rankOneGenerator (x : H) (hx : ‖x‖ = 1) : ZeroMatrix (compactAlgebra H) 1 :=
  ⟨Matrix.diagonal (fun _ => (compactRank H x x : Unitization ℂ (compactAlgebra H))), by
    rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext _
    have h : IsIdempotentElem (compactRank H x x) :=
      Subtype.ext (isIdempotentElem_rankOne_self hx).eq
    exact (h.map (Unitization.inrNonUnitalAlgHom ℂ (compactAlgebra H))).eq⟩

private theorem rankOneGenerator_mem (x : H) (hx : ‖x‖ = 1) :
    rankOneGenerator x hx ∈ finiteMatrix 1 := by
  intro i j
  have hij := Subsingleton.elim i j
  subst j
  simp only [rankOneGenerator, Matrix.diagonal_apply_eq, Unitization.snd_inr]
  exact Submodule.subset_span ⟨(x, x), rfl⟩

private theorem rankOneGenerator_index (x : H) (hx : ‖x‖ = 1) :
    index 1 (rankOneGenerator x hx) = 1 := by
  rw [index_eq_relativeTrace (rankOneGenerator_mem x hx)]
  let V := ℂ ∙ x
  have hV : x ∈ V := Submodule.mem_span_singleton_self x
  let a : corner V := ⟨rankOne ℂ x x, rank_mem_corner V hV hV⟩
  let y : V := ⟨x, hV⟩
  have heq : cornerRestrict V a = (rankOne ℂ y y).toLinearMap := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    rw [cornerRestrict_apply]
    rfl
  change (∑ i : Fin 1, finiteRankTrace
    ((Matrix.diagonal (fun _ => (compactRank H x x : Unitization ℂ (compactAlgebra H))) i i).snd :
      H →L[ℂ] H)) = 1
  simp only [Matrix.diagonal_apply_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Unitization.snd_inr]
  change finiteRankTrace (a : H →L[ℂ] H) = 1
  rw [finiteRankTrace_corner V a, heq, InnerProductSpace.trace_rankOne]
  exact inner_self_eq_one_of_norm_eq_one (show ‖y‖ = 1 from hx)

set_option maxHeartbeats 500000 in
theorem compactKZeroCyclic [Nontrivial H] : Nonempty (KGroup (compactAlgebra H) 0 ≃+ ℤ) := by
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  obtain ⟨x, hx⟩ := exists_norm_eq H (c := 1) zero_le_one
  let e := rankOneGenerator x hx
  have heS : scalarTrace e = 0 := by
    change (∑ i : Fin 1, ((Matrix.diagonal (fun _ =>
      (compactRank H x x : Unitization ℂ (compactAlgebra H)))) i i).fst) = 0
    simp
  have heJ := rankOneGenerator_index x hx
  apply cyclic_group_from_zeroMatrix groupIndex e
  · rw [groupIndex, liftZeroInvariant_classOf]
    exact heJ
  · exact classes_generated_by_rank index finiteMatrix finite_rank_idempotent_path
      (fun _ _ => index_block) (fun _ _ _ _ => finiteMatrix_block) (fun _ => finiteMatrix_scalar)
      (fun _ => index_scalar) finite_index_joined finite_index_integral e (rankOneGenerator_mem x hx) heS heJ

end

end S66Compact


namespace S66KTheory

open Set
open scoped Matrix.Norms.Operator

noncomputable section

private def scalarSplit (n : ℕ) :
    Matrix (Fin n) (Fin n) (Unitization ℂ ℂ) ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  (splitUnitization (NonUnitalAlgHom.id ℂ ℂ) Function.bijective_id).mapMatrix.trans
    (matrixProdAlgEquiv _ _ _)

private def scalarIndex (n : ℕ) (p : ZeroMatrix ℂ n) : ℂ :=
  ∑ i, (p.val i i).snd

private theorem scalarIndex_eq (n : ℕ) (p : ZeroMatrix ℂ n) :
    scalarIndex n p = Matrix.trace (scalarSplit n p.val).2 - Matrix.trace (scalarSplit n p.val).1 := by
  change (∑ i, (p.val i i).snd) =
    (∑ i, (algebraMap ℂ ℂ (p.val i i).fst + (p.val i i).snd)) - ∑ i, (p.val i i).fst
  simp [Finset.sum_add_distrib]

private theorem scalarIndex_at_scalar {n : ℕ}
    (p : {x : Matrix (Fin n) (Fin n) ℂ // IsIdempotentElem x}) :
    scalarIndex n (scalarZero p) = 0 := by
  simp [scalarIndex, scalarZero, Unitization.algebraMap_eq_inl]

private theorem scalarIndex_block {m n : ℕ} (p : ZeroMatrix ℂ m) (q : ZeroMatrix ℂ n) :
    scalarIndex (m+n) (blockZero p q) = scalarIndex m p + scalarIndex n q :=
  block_diag_sum p.val q.val (fun a => a.snd)

private theorem scalarIndex_path {n : ℕ} : IsLocallyConstant (scalarIndex n) := by
  let : FiniteDimensional ℂ (Unitization ℂ ℂ) :=
    (Unitization.linearEquiv ℂ ℂ ℂ).symm.finiteDimensional
  let M := Matrix (Fin n) (Fin n) (Unitization ℂ ℂ)
  let ring : NormedRing M := Matrix.linftyOpNormedRing
  let alg : NormedAlgebra ℂ M := Matrix.linftyOpNormedAlgebra
  have hcM : @CompleteSpace M ring.toUniformSpace := Matrix.instCompleteSpace _ _ _
  have geom : @HasSummableGeomSeries M ring := by
    let : NormedRing M := ring
    let : CompleteSpace M := hcM
    exact inferInstance
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  obtain ⟨U, hU, hp, hclose⟩ := @idempotent_subtype_ball_close M ring p
  filter_upwards [hU.mem_nhds hp] with q hq
  obtain ⟨u, hu⟩ := @finite_dimensional_close_intertwiner M M _ _ _ ring alg geom
    (AlgHom.id ℂ M) Function.injective_id p.val q.val p.property q.property (hclose p hp q hq)
  let f := scalarSplit n
  let f₁ := (AlgHom.fst ℂ _ _).comp f.toAlgHom
  let f₂ := (AlgHom.snd ℂ _ _).comp f.toAlgHom
  have hd₁ : f₁ ↑u * f₁ p.val = f₁ q.val * f₁ ↑u := by
    simpa only [map_mul] using congrArg f₁ hu
  have hd₂ : f₂ ↑u * f₂ p.val = f₂ q.val * f₂ ↑u := by
    simpa only [map_mul] using congrArg f₂ hu
  have h₁ := S66Compact.matrixTrace_eq_of_unit_intertwiner (w := Units.map f₁.toMonoidHom u) hd₁
  have h₂ := S66Compact.matrixTrace_eq_of_unit_intertwiner (w := Units.map f₂.toMonoidHom u) hd₂
  rw [scalarIndex_eq, scalarIndex_eq]
  exact (congrArg₂ (· - ·) h₂ h₁).symm

private theorem scalarIndex_compare (n : ℕ) (p q : ZeroMatrix ℂ n)
    (hS : scalarTrace p = scalarTrace q) (hI : scalarIndex n p = scalarIndex n q) : Joined p q := by
  let : FiniteDimensional ℂ (Unitization ℂ ℂ) :=
    (Unitization.linearEquiv ℂ ℂ ℂ).symm.finiteDimensional
  let M := Matrix (Fin n) (Fin n) (Unitization ℂ ℂ)
  let ring : NormedRing M := Matrix.linftyOpNormedRing
  let alg : NormedAlgebra ℂ M := Matrix.linftyOpNormedAlgebra
  have hcM : @CompleteSpace M ring.toUniformSpace := Matrix.instCompleteSpace _ _ _
  have geom : @HasSummableGeomSeries M ring := by
    let : NormedRing M := ring
    let : CompleteSpace M := hcM
    exact inferInstance
  let f := scalarSplit n
  have h₁ : Matrix.trace (f p.val).1 = Matrix.trace (f q.val).1 := hS
  have h₂ : Matrix.trace (f p.val).2 = Matrix.trace (f q.val).2 := by
    rw [scalarIndex_eq, scalarIndex_eq, ← h₁] at hI
    exact sub_left_inj.mp hI
  obtain ⟨u, hu⟩ := pair_matrix_idempotent_conjugacy (p.property.map f) (q.property.map f) h₁ h₂
  let v := Units.map f.symm.toMulEquiv.toMonoidHom u
  apply @joined_of_intertwiner M ring alg geom p q v.val v.isUnit (finiteSpectrum _)
  apply f.injective
  change f (f.symm u.val * p.val) = f (q.val * f.symm u.val)
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using hu

private def scalarGenerator : ZeroMatrix ℂ 1 :=
  ⟨Matrix.diagonal (fun _ => ((1 : ℂ) : Unitization ℂ ℂ)), by
    rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext _
    exact (IsIdempotentElem.one.map (Unitization.inrNonUnitalAlgHom ℂ ℂ)).eq⟩

set_option maxHeartbeats 500000 in
theorem scalarKZeroCyclic : Nonempty (OMA.S_mo_149377.KGroup ℂ 0 ≃+ ℤ) := by
  let v := liftZeroInvariant scalarIndex
    (fun _ _ _ ⟨p⟩ => locally_constant_path_endpoints scalarIndex_path p)
    (fun _ _ => scalarIndex_block) (fun _ => scalarIndex_at_scalar)
  have he : scalarIndex 1 scalarGenerator = 1 := by simp [scalarGenerator, scalarIndex]
  have hSe : scalarTrace scalarGenerator = 0 := by
    change (∑ i : Fin 1, (Matrix.diagonal (fun _ => ((1 : ℂ) : Unitization ℂ ℂ)) i i).fst) = 0
    simp
  apply cyclic_group_from_zeroMatrix v scalarGenerator
  · dsimp [v]
    rw [liftZeroInvariant_classOf]
    exact he
  · refine classes_generated_by_rank scalarIndex (fun _ => Set.univ)
      (fun _ p => ⟨p, Set.mem_univ _, Joined.refl p⟩)
      (fun _ _ => scalarIndex_block) (fun _ _ _ _ _ _ => Set.mem_univ _)
      (fun _ _ => Set.mem_univ _) (fun _ => scalarIndex_at_scalar)
      (fun n p q _ _ => scalarIndex_compare n p q) ?_ scalarGenerator (Set.mem_univ _) hSe he
    intro n p _
    let f := scalarSplit n
    have h := p.property.map f
    obtain ⟨a, ha⟩ := S66Compact.matrix_trace_nat (congrArg Prod.fst h.eq)
    obtain ⟨b, hb⟩ := S66Compact.matrix_trace_nat (congrArg Prod.snd h.eq)
    exact ⟨a, b, by rw [scalarIndex_eq, ha, hb]⟩

end
end S66KTheory


universe u

set_option maxHeartbeats 500000 in
private theorem s66SolutionCore : type_of% @OMA.S_mo_149377.main.{u} := by
  intro n
  classical
  let X : Type := Fin (2 * n) → ℝ
  let Y : Type u := ULift.{u} X
  let hY : Y ≃ₜ X := Homeomorph.ulift
  let A : Type u := S66Compact.compactAlgebra (S66Compact.H2 Y)
  let cstar : NonUnitalCStarAlgebra A :=
    inferInstanceAs (NonUnitalCStarAlgebra (S66Compact.compactAlgebra (S66Compact.H2 Y)))
  let j : Y := ⟨fun _ => 0⟩
  let : Nontrivial (S66Compact.H2 Y) := by
    refine ⟨⟨lp.single 2 j 1, 0, fun h => ?_⟩⟩
    have h' := congrArg (fun v : S66Compact.H2 Y => v j) h
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by
      simpa only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] using h')
  refine ⟨A, cstar, S66Compact.simple _, ?_, ?_⟩
  · intro degree
    fin_cases degree
    · obtain ⟨e⟩ := S66Compact.compactKZeroCyclic (H := S66Compact.H2 Y)
      obtain ⟨f⟩ := S66KTheory.scalarKZeroCyclic
      exact ⟨e.trans f.symm⟩
    · change Nonempty (OMA.S_mo_149377.KGroup A 1 ≃+ OMA.S_mo_149377.KGroup ℂ 1)
      let : Subsingleton (OMA.S_mo_149377.KGroup A 1) := S66Compact.compactKOneSubsingleton
      let : Subsingleton (OMA.S_mo_149377.KGroup ℂ 1) := S66KTheory.scalarKOneSubsingleton
      let zeroHom : OMA.S_mo_149377.KGroup A 1 →+ OMA.S_mo_149377.KGroup ℂ 1 := 0
      exact ⟨AddEquiv.ofBijective zeroHom
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  · obtain ⟨f, hf⟩ := S66Compact.homeo_embedding Y
    let lift : (X ≃ₜ X) →* (Y ≃ₜ Y) :=
      { toFun := fun e => hY.trans (e.trans hY.symm)
        map_one' := by ext x; simp
        map_mul' := by intro e f; ext x; simp }
    refine ⟨f.comp lift, hf.comp ?_⟩
    intro e f heq
    apply Homeomorph.ext
    intro x
    have h := congrArg (fun g : Y ≃ₜ Y => hY (g (hY.symm x))) heq
    simpa [lift] using h

theorem OMA.solution : type_of% @OMA.S_mo_149377.main := s66SolutionCore

