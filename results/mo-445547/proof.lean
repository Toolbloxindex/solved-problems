import OMAStatements.S_mo_445547

open Set Bundle Metric
open OMA.S_mo_445547

universe u v w

-- A suitable affine line avoids finitely many proper submodules at all but finitely many parameters.
lemma mo_avoid_submodules {V : Type v} [AddCommGroup V] [Module ℝ V]
    {I : Type w} [Finite I] (P : I → Submodule ℝ V) (hp : ∀ i, P i ≠ ⊤) :
    ∃ x : V, ∀ i, x ∉ P i := by
  classical
  letI := Fintype.ofFinite I
  suffices h : ∀ s : Finset I, ∃ x : V, ∀ i ∈ s, x ∉ P i by
    obtain ⟨x, hx⟩ := h Finset.univ
    exact ⟨x, fun i => hx i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ : ∃ y : V, y ∉ P a := by
      by_contra! h
      exact hp a (eq_top_iff.mpr fun y _ => h y)
    let T (i : ↥(insert a s)) : Set ℝ := {t | x + t • y ∈ P i}
    have hT (i : ↥(insert a s)) : (T i).Finite := by
      apply Set.Subsingleton.finite
      intro b hb c hc
      by_contra hbc
      have hd : (b - c) • y ∈ P i := by
        simpa [sub_smul] using (P i).sub_mem hb hc
      have hY : y ∈ P i := by
        simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hbc)] using
          (P i).smul_mem (b - c)⁻¹ hd
      have hX : x ∈ P i := by simpa using (P i).sub_mem hb ((P i).smul_mem b hY)
      rcases Finset.mem_insert.mp i.property with hi | hi
      · exact hy (hi ▸ hY)
      · exact hx i hi hX
    obtain ⟨b, hb⟩ := (Set.finite_iUnion hT).exists_notMem
    refine ⟨x + b • y, fun i hi hmem => hb ?_⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hmem⟩

lemma mo_map_independent {V : Type v} {W : Type w}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {I : Type*} (e : V ≃ₗ[ℝ] W) (f : I → V) :
    LinearIndependent ℝ (fun i => (1, e (f i)) : I → ℝ × W) ↔
      LinearIndependent ℝ (fun i => (1, f i) : I → ℝ × V) := by
  let l := (LinearEquiv.refl ℝ ℝ).prodCongr e
  constructor
  · intro h
    simpa [l, Function.comp_def] using
      (h.map' l.symm.toLinearMap (LinearMap.ker_eq_bot.mpr l.symm.injective))
  · intro h
    exact h.map' l.toLinearMap (LinearMap.ker_eq_bot.mpr l.injective)

lemma mo_affine_of_augmented {V : Type v} [AddCommGroup V] [Module ℝ V]
    {I : Type*} {f : I → V}
    (h : LinearIndependent ℝ (fun i => (1, f i) : I → ℝ × V)) :
    AffineIndependent ℝ f := by
  classical
  rw [affineIndependent_iff]
  intro s w hw hs i hi
  apply (linearIndependent_iff'.mp h) s w _ i hi
  exact Prod.ext (by simpa [Prod.fst_sum] using hw) (by simpa [Prod.snd_sum] using hs)

section
variable {M : Type u} [MetricSpace M] {F : Type} [TopologicalSpace F]
variable (E : M → Type v) [TopologicalSpace (TotalSpace F E)]

structure MoPiece where
  dom : Set M
  closed_dom : IsClosed dom
  val : ∀ x, E x
  cont : ContinuousOn (fun x => (⟨x, val x⟩ : TotalSpace F E)) dom

end

section
variable {M : Type u} [MetricSpace M] [CompactSpace M] {n : ℕ}
variable {E : M → Type v} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

-- The extra coordinate encodes affine independence as linear independence.
def moGood {I : Type u} (P : I → MoPiece (F := EuclideanSpace ℝ (Fin n)) E)
    (col : I → ℕ) : Prop :=
  ∀ (t : Set I), t.ncard ≤ n + 1 → Set.InjOn col t → ∀ x,
    (∀ i ∈ t, x ∈ (P i).dom) →
    LinearIndepOn ℝ (fun i => (1, (P i).val x) : I → ℝ × E x) t

set_option maxHeartbeats 600000 in
lemma mo_patch_at {I : Type u} [Finite I]
    (P : I → MoPiece (F := EuclideanSpace ℝ (Fin n)) E) (col : I → ℕ)
    (hP : moGood P col) (x : M) :
    ∃ Q : MoPiece (F := EuclideanSpace ℝ (Fin n)) E, x ∈ interior Q.dom ∧
      ∀ (t : Set I), t.ncard ≤ n → Set.InjOn col t → ∀ y ∈ Q.dom,
        (∀ i ∈ t, y ∈ (P i).dom) →
        LinearIndependent ℝ (fun o : Option t =>
          (1, o.casesOn' (Q.val y) (fun i => (P i).val y)) : Option t → ℝ × E y) := by
  classical
  let F := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt F E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
  have hopen : IsOpen e.baseSet := e.open_baseSet
  let coords (i : I) (y : M) : F := (e (⟨y, (P i).val y⟩ : TotalSpace F E)).2
  have hc (i : I) : ContinuousOn (coords i) ((P i).dom ∩ e.baseSet) :=
    (e.continuousOn.comp ((P i).cont.mono inter_subset_left)
      (fun y hy => e.mem_source.mpr hy.2)).snd
  -- A new value must avoid the spans of at most n earlier augmented values.
  let B := {t : Set I // t.ncard ≤ n}
  let S (o : Option B) : Submodule ℝ (ℝ × F) :=
    o.casesOn' (LinearMap.fst ℝ ℝ F).ker
      (fun t => Submodule.span ℝ (Set.range (fun i : t.val => (1, coords i x))))
  have hS (o : Option B) : S o ≠ ⊤ := by
    cases o with
    | none =>
      intro hh
      have ht : (1, (0 : F)) ∈ S none := hh.symm ▸ Submodule.mem_top
      change (1 : ℝ) = 0 at ht
      exact one_ne_zero ht
    | some t =>
      letI := Fintype.ofFinite t.val
      intro hh
      let f (i : t.val) : ℝ × F := (1, coords i x)
      letI := Fintype.ofFinite (Set.range f)
      have hd' := finrank_span_le_card (R := ℝ) (Set.range f)
      have hd : Module.finrank ℝ ↥(S (some t)) ≤ Fintype.card t.val := by
        exact hd'.trans (by
          simpa using (Finset.card_image_le (s := (Finset.univ : Finset t.val)) (f := f)))
      rw [hh, finrank_top, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace,
        Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hd
      have ht := t.property
      omega
  obtain ⟨v, hv⟩ := mo_avoid_submodules S hS
  have hv0 : v.1 ≠ 0 := hv none
  let z : F := v.1⁻¹ • v.2
  let q (y : M) := e.symm y z
  have hq : ContinuousOn (fun y => (⟨y, q y⟩ : TotalSpace F E)) e.baseSet :=
    e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy => ⟨hy, mem_univ _⟩)
  have hz (t : B) : (1, z) ∉ S (some t) := by
    intro ht
    apply hv (some t)
    have hh := (S (some t)).smul_mem v.1 ht
    convert hh using 1
    exact Prod.ext (by simp) (by simp [z, smul_smul, hv0])
  -- Closed domains let us ignore any earlier configuration that is absent at x.
  let C (t : Set I) := ⋂ i : t, (P i).dom
  let A (t : Set I) (y : M) : Option t → ℝ × F :=
    fun o => (1, o.casesOn' z (fun i => coords i y))
  have hA (t : Set I) : ContinuousOn (A t) (C t ∩ e.baseSet) := by
    apply continuousOn_pi.mpr
    intro o
    cases o with
    | none =>
      change ContinuousOn (fun _ : M => ((1 : ℝ), z)) _
      exact continuousOn_const
    | some i =>
      exact continuousOn_const.prodMk ((hc i).mono
        (fun y hy => ⟨mem_iInter.mp hy.1 i, hy.2⟩))
  have hnear (t : B) : {y | y ∈ C t.val → Set.InjOn col t.val →
      LinearIndependent ℝ (A t.val y)} ∈ nhds x := by
    by_cases hcol : Set.InjOn col t.val
    · by_cases hxt : x ∈ C t.val
      · have ho : IsOpen {f : Option t.val → ℝ × F | LinearIndependent ℝ f} :=
          isOpen_setOfPred_linearIndependent
        have hAi : LinearIndependent ℝ (A t.val x) := by
          apply (linearIndependent_option).mpr
          refine ⟨?_, hz t⟩
          have h := hP t.val (Nat.le_succ_of_le t.property) hcol x
            (fun i hi => mem_iInter.mp hxt ⟨i, hi⟩)
          have he := (mo_map_independent (e.linearEquivAt ℝ x hx)
            (fun i : t.val => (P i).val x)).mpr h
          simpa only [A, Function.comp_def, Option.casesOn'_some, coords,
            Trivialization.linearEquivAt_apply] using he
        have hh := (hA t.val x ⟨hxt, hx⟩).preimage_mem_nhdsWithin (ho.mem_nhds hAi)
        obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hh
        filter_upwards [hU, hopen.mem_nhds hx] with y hy hy' hyC _
        exact hUs ⟨hy, hyC, hy'⟩
      · have hcl : IsClosed (C t.val) := isClosed_iInter fun i => (P i).closed_dom
        filter_upwards [hcl.isOpen_compl.mem_nhds hxt] with y hy hyC
        exact (hy hyC).elim
    · exact Filter.Eventually.of_forall fun _ _ ht => (hcol ht).elim
  have hall : (e.baseSet ∩ ⋂ t : B, {y | y ∈ C t.val → Set.InjOn col t.val →
      LinearIndependent ℝ (A t.val y)}) ∈ nhds x :=
    Filter.inter_mem (hopen.mem_nhds hx) ((Filter.iInter_mem).mpr hnear)
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp hall
  have hD : closedBall x (r / 2) ⊆
      (e.baseSet ∩ ⋂ t : B, {y | y ∈ C t.val → Set.InjOn col t.val →
        LinearIndependent ℝ (A t.val y)}) :=
    (closedBall_subset_ball (by linarith)).trans hR
  refine ⟨⟨closedBall x (r / 2), isClosed_closedBall, q, hq.mono (hD.trans inter_subset_left)⟩,
    interior_mono ball_subset_closedBall (by rw [isOpen_ball.interior_eq]; exact mem_ball_self (by linarith)),
    ?_⟩
  intro t ht hcol y hy hty
  have hy' := hD hy
  have h := mem_iInter.mp hy'.2 ⟨t, ht⟩ (mem_iInter.mpr fun i => hty i i.property) hcol
  apply (mo_map_independent (e.linearEquivAt ℝ y hy'.1) _).mp
  convert h using 1
  funext o
  cases o with
  | none =>
    change (1, e.linearEquivAt ℝ y hy'.1 (e.symm y z)) = (1, z)
    rw [← Trivialization.linearEquivAt_symm_apply (R := ℝ) e y hy'.1, LinearEquiv.apply_symm_apply]
  | some i =>
    change (1, e.linearEquivAt ℝ y hy'.1 ((P i).val y)) = (1, coords i y)
    rw [Trivialization.linearEquivAt_apply]

end
section
variable {M : Type u} [MetricSpace M] [CompactSpace M] {n : ℕ}
variable {E : M → Type v} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

set_option maxHeartbeats 600000 in
lemma mo_layers (k : ℕ) :
    ∃ (I : Type u) (_ : Finite I)
      (P : I → MoPiece (F := EuclideanSpace ℝ (Fin n)) E) (col : I → ℕ),
      (∀ i, col i < k) ∧ moGood P col ∧
      ∀ c < k, ∀ x : M, ∃ i, col i = c ∧ x ∈ interior (P i).dom := by
  classical
  induction k with
  | zero =>
    refine ⟨ULift Empty, inferInstance, fun i => i.down.elim, fun i => i.down.elim,
      fun i => i.down.elim, ?_, by omega⟩
    intro t _ _ x _
    haveI : IsEmpty t := ⟨fun i => i.val.down.elim⟩
    exact linearIndependent_empty_type
  | succ k ih =>
    obtain ⟨I, hI, P, col, hbound, hP, hcover⟩ := ih
    letI := hI
    choose Q hQ hcompat using fun x : M => mo_patch_at P col hP x
    have hc : (Set.univ : Set M) ⊆ ⋃ x : M, interior (Q x).dom :=
      fun x _ => mem_iUnion.mpr ⟨x, hQ x⟩
    obtain ⟨b, hb⟩ := isCompact_univ.elim_finite_subcover
      (fun x => interior (Q x).dom) (fun _ => isOpen_interior) hc
    let J := I ⊕ ↥b
    let P' : J → MoPiece (F := EuclideanSpace ℝ (Fin n)) E :=
      Sum.elim P (fun j => Q j)
    let col' : J → ℕ := Sum.elim col (fun _ => k)
    refine ⟨J, inferInstance, P', col', ?_, ?_, ?_⟩
    · intro i
      cases i with
      | inl i => exact Nat.lt_succ_of_lt (hbound i)
      | inr i => exact Nat.lt_succ_self k
    · intro t hcard hcol x hx
      let t₀ : Set I := Sum.inl ⁻¹' t
      have h₀ : Set.InjOn col t₀ := fun i hi j hj hij =>
        Sum.inl.inj (hcol hi hj hij)
      have hx₀ : ∀ i ∈ t₀, x ∈ (P i).dom := fun i hi => hx (.inl i) hi
      let f : t₀ → t := fun i => ⟨.inl i, i.property⟩
      have hf : Function.Injective f := by
        intro a b hab
        exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val hab))
      by_cases hright : ∃ j : ↥b, Sum.inr j ∈ t
      · obtain ⟨j, hj⟩ := hright
        let g : Option t₀ → t := fun o => o.casesOn' ⟨.inr j, hj⟩ f
        have hg : Function.Bijective g := by
          constructor
          · intro a c he
            cases a <;> cases c
            · rfl
            · cases congrArg Subtype.val he
            · cases congrArg Subtype.val he
            · exact congrArg some (hf he)
          · rintro ⟨i, hi⟩
            cases i with
            | inl i => exact ⟨some ⟨i, hi⟩, rfl⟩
            | inr i =>
              have hji : Sum.inr j = Sum.inr i := hcol hj hi rfl
              exact ⟨none, Subtype.ext hji⟩
        let e := Equiv.ofBijective g hg
        have ht₀ := Nat.card_congr e
        letI := Fintype.ofFinite t₀
        have hOpt : Nat.card (Option t₀) = t₀.ncard + 1 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_option,
            ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        rw [hOpt, Nat.card_coe_set_eq] at ht₀
        have h := hcompat j t₀ (by omega) h₀ x (hx _ hj) hx₀
        apply (linearIndependent_equiv e).mp
        convert h using 1
        funext o
        cases o <;> rfl
      · have hf' : Function.Surjective f := by
          rintro ⟨i, hi⟩
          cases i with
          | inl i => exact ⟨⟨i, hi⟩, rfl⟩
          | inr j => exact (hright ⟨j, hi⟩).elim
        let e := Equiv.ofBijective f ⟨hf, hf'⟩
        have ht₀ := Nat.card_congr e
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at ht₀
        apply (linearIndependent_equiv e).mp
        exact hP t₀ (by omega) h₀ x hx₀
    · intro c hck x
      by_cases h : c = k
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (hb (mem_univ x))
        exact ⟨.inr ⟨j, (mem_iUnion.mp hj).choose⟩, h.symm, (mem_iUnion.mp hj).choose_spec⟩
      · obtain ⟨i, hi, hxi⟩ := hcover c (by omega) x
        exact ⟨.inl i, hi, hxi⟩
end
def moGridPoint {d : ℕ} (a : ℝ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => a * (z i : ℝ)

-- Reduction modulo the mesh separation gives finitely many colors independent of scale.
def moGridColor {d : ℕ} (z : Fin d → ℤ) : Fin d → Fin (2 * d + 3) :=
  fun i =>
    ⟨(z i % (2 * (d : ℤ) + 3)).toNat, by
      have hp : (0 : ℤ) < 2 * (d : ℤ) + 3 := by omega
      have h := Int.emod_lt_of_pos (z i) hp
      omega⟩

lemma mo_grid_covers {d : ℕ} {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ z, x ∈ ball (moGridPoint a z) (((d : ℝ) + 1) * a) := by
  let z (i : Fin d) : ℤ := ⌊x.ofLp i / a⌋
  refine ⟨z, ?_⟩
  have H (i : Fin d) : ‖(x - moGridPoint a z).ofLp i‖ ≤ a := by
    change |x.ofLp i - a * (z i : ℝ)| ≤ a
    have hl := (le_div_iff₀ ha).mp (Int.floor_le (x.ofLp i / a))
    have hu := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x.ofLp i / a))
    change (z i : ℝ) * a ≤ x.ofLp i at hl
    change x.ofLp i < ((z i : ℝ) + 1) * a at hu
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hs : ∑ i : Fin d, ‖(x - moGridPoint a z).ofLp i‖ ^ 2 ≤ (d : ℝ) * a ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin d, a ^ 2 := Finset.sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (H i) 2)
      _ = _ := by simp
  have hnon : 0 ≤ ∑ i : Fin d, ‖(x - moGridPoint a z).ofLp i‖ ^ 2 := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hsq : (d : ℝ) * a ^ 2 < (((d : ℝ) + 1) * a) ^ 2 := by
    have hpos : 0 < (d : ℝ)^2 + d + 1 := by positivity
    nlinarith [mul_pos hpos (sq_pos_of_pos ha)]
  exact (Real.sqrt_lt' (by positivity)).mpr (hs.trans_lt hsq)

lemma mo_grid_separated {d : ℕ} {a : ℝ} (ha : 0 < a) {z w : Fin d → ℤ}
    (hcol : moGridColor z = moGridColor w) {y : EuclideanSpace ℝ (Fin d)}
    (hz : y ∈ closedBall (moGridPoint a z) (((d : ℝ) + 1) * a))
    (hw : y ∈ closedBall (moGridPoint a w) (((d : ℝ) + 1) * a)) : z = w := by
  have hdist : dist (moGridPoint a z) (moGridPoint a w) ≤
      2 * (((d : ℝ) + 1) * a) := by
    have h := dist_triangle (moGridPoint a z) y (moGridPoint a w)
    rw [dist_comm (moGridPoint a z) y] at h
    change dist y (moGridPoint a z) ≤ _ at hz
    change dist y (moGridPoint a w) ≤ _ at hw
    linarith
  funext i
  have hcoord := PiLp.norm_apply_le (moGridPoint a z - moGridPoint a w) i
  change |a * (z i : ℝ) - a * (w i : ℝ)| ≤ _ at hcoord
  rw [dist_eq_norm] at hdist
  rw [← mul_sub, abs_mul, abs_of_pos ha] at hcoord
  have hsmall' : |((z i - w i : ℤ) : ℝ)| < 2 * (d : ℝ) + 3 := by
    rw [Int.cast_sub]
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h ha.le
    nlinarith
  have hsmall : |z i - w i| < 2 * (d : ℤ) + 3 := by exact_mod_cast hsmall'
  have hmod := congrArg (fun c : Fin d → Fin (2*d+3) => (c i).val) hcol
  change (z i % _).toNat = (w i % _).toNat at hmod
  have hp : (0 : ℤ) < 2 * (d : ℤ) + 3 := by omega
  have hz0 := Int.emod_nonneg (z i) (ne_of_gt hp)
  have hw0 := Int.emod_nonneg (w i) (ne_of_gt hp)
  have hmod' : z i % (2 * (d : ℤ) + 3) = w i % (2 * (d : ℤ) + 3) := by omega
  obtain ⟨l, hl⟩ := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod')
  by_contra hne
  have hl0 : l ≠ 0 := by
    intro he
    rw [he, mul_zero] at hl
    exact hne (sub_eq_zero.mp hl)
  have hl1 : 1 ≤ |l| := by
    rw [le_abs]
    omega
  rw [hl, abs_mul, abs_of_pos hp] at hsmall
  nlinarith [mul_le_mul_of_nonneg_left hl1 hp.le]
lemma mo_chart_preimage_open {M : Type u} [TopologicalSpace M] {H : Type}
    [TopologicalSpace H] (e : OpenPartialHomeomorph M H) {U : Set M} (hU : IsOpen U) :
    IsOpen (e.target ∩ e.symm ⁻¹' U) := by
  have he : e.target ∩ e.symm ⁻¹' U = e '' (e.source ∩ U) := by
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      exact ⟨e.symm y, ⟨e.map_target hy, hyU⟩, e.right_inv hy⟩
    · rintro ⟨x, ⟨hx, hxU⟩, rfl⟩
      exact ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv hx] using hxU⟩
  rw [he]
  exact e.isOpen_image_of_subset_source (e.open_source.inter hU) inter_subset_left

def mo_chart_homeomorph {M : Type u} [TopologicalSpace M] {H : Type}
    [TopologicalSpace H] (e : OpenPartialHomeomorph M H) {A : Set H} (hA : A ⊆ e.target) :
    ↥(e.symm '' A) ≃ₜ A where
  toFun x := ⟨e x, by
    obtain ⟨y, hy, he⟩ := x.property
    rw [← he, e.right_inv (hA hy)]
    exact hy⟩
  invFun y := ⟨e.symm y, mem_image_of_mem _ y.property⟩
  left_inv x := Subtype.ext (e.left_inv (by
    obtain ⟨y, hy, he⟩ := x.property
    rw [← he]
    exact e.map_target (hA hy)))
  right_inv y := Subtype.ext (e.right_inv (hA y.property))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousOn.domRestrict
    refine e.continuousOn.mono ?_
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hA hy)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (e.symm.continuousOn.mono hA).domRestrict

lemma mo_chart_ball_disk {M : Type u} [TopologicalSpace M] {d : ℕ}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (h : closedBall c r ⊆ e.target) :
    IsCompactDisk d (e.symm '' closedBall c r) := by
  let s := (Homeomorph.smulOfNeZero r (ne_of_gt hr) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)).trans (Homeomorph.addRight c)
  have he : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 = s ⁻¹' closedBall c r := by
    ext y
    change dist y 0 ≤ 1 ↔ dist (r • y + c) c ≤ r
    rw [dist_zero_right, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    constructor
    · intro hy
      simpa using mul_le_mul_of_nonneg_left hy hr.le
    · intro hy
      by_contra! h
      have hh := mul_pos hr (sub_pos.mpr h)
      linarith
  exact ⟨(mo_chart_homeomorph e h).trans (s.sets he).symm⟩

lemma mo_chart_ball_open {M : Type u} [TopologicalSpace M] {d : ℕ}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (h : closedBall c r ⊆ e.target) :
    e.symm '' ball c r ⊆ interior (e.symm '' closedBall c r) := by
  have ho : IsOpen (e.symm '' ball c r) :=
    e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans h)
  exact interior_maximal (image_mono ball_subset_closedBall) ho

set_option maxHeartbeats 800000 in
lemma mo_disk_refinement {M : Type u} [MetricSpace M] [CompactSpace M] (d : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] :
    ∃ k : ℕ, ∀ {A : Type u} (U : A → Set M), (∀ a, IsOpen (U a)) →
      (∀ x : M, ∃ a, x ∈ U a) →
      ∃ (I : Type u) (D : I → Set M) (color : I → Fin k),
        (∀ i, IsCompactDisk d (D i)) ∧ (∀ i, ∃ a, D i ⊆ U a) ∧
        (∀ x : M, ∃ i, x ∈ interior (D i)) ∧
        (∀ i j, color i = color j → ∀ x ∈ D i, x ∈ D j → i = j) := by
  classical
  let H := EuclideanSpace ℝ (Fin d)
  let e (x : M) := chartAt H x
  have hx (x : M) : x ∈ (e x).source := mem_chart_source H x
  have hxt (x : M) : e x x ∈ (e x).target := (e x).map_source (hx x)
  have hn (x : M) : ∃ r > 0, closedBall (e x x) r ⊆ (e x).target := by
    obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp ((e x).open_target.mem_nhds (hxt x))
    exact ⟨r/2, by linarith, (closedBall_subset_ball (by linarith)).trans hR⟩
  choose r hr ht using hn
  let K (j : M) := closedBall (e j j) (r j)
  have hK (j : M) : IsCompact (K j) := isCompact_closedBall _ _
  let V (j : M) := (e j).symm '' ball (e j j) (r j)
  have hVo (j : M) : IsOpen (V j) :=
    (e j).symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans (ht j))
  have hVi (j : M) : j ∈ V j :=
    ⟨e j j, mem_ball_self (hr j), (e j).left_inv (hx j)⟩
  obtain ⟨b, hb⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun j _ => mem_iUnion.mpr ⟨j, hVi j⟩)
  let L := ↥b × (Fin d → Fin (2*d+3))
  let ec := Fintype.equivFin L
  refine ⟨Fintype.card L, ?_⟩
  intro A U hU hcov
  let W (j : ↥b) (i : A) := (e j).target ∩ (e j).symm ⁻¹' U i
  have hW (j : ↥b) (i : A) : IsOpen (W j i) := mo_chart_preimage_open (e j) (hU i)
  have hLeb (j : ↥b) : ∃ δ > 0, ∀ x ∈ K j, ∃ i, ball x δ ⊆ W j i := by
    apply lebesgue_number_lemma_of_metric (hK j) (hW j)
    intro x h
    obtain ⟨i, hi⟩ := hcov ((e j).symm x)
    exact mem_iUnion.mpr ⟨i, ht j h, hi⟩
  choose δ hδ hδW using hLeb
  let a (j : ↥b) : ℝ := (δ j / 4) / ((d : ℝ) + 1)
  have ha (j : ↥b) : 0 < a j := by
    dsimp [a]
    have := hδ j
    positivity
  let R (j : ↥b) := ((d : ℝ) + 1) * a j
  have hR (j : ↥b) : R j = δ j / 4 := by
    dsimp [R, a]
    rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  let B (j : ↥b) (z : Fin d → ℤ) := closedBall (moGridPoint (a j) z) (R j)
  let J (j : ↥b) := {z : Fin d → ℤ // ∃ i, B j z ⊆ W j i}
  let I := Σ j : ↥b, J j
  let D (i : I) := (e i.1).symm '' B i.1 i.2.val
  let color (i : I) := ec (i.1, moGridColor i.2.val)
  have hBT (i : I) : B i.1 i.2.val ⊆ (e i.1).target := by
    obtain ⟨j, hj⟩ := i.2.property
    exact hj.trans inter_subset_left
  refine ⟨I, D, color, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mo_chart_ball_disk (e i.1) _ (mul_pos (by positivity) (ha _)) (hBT i)
  · intro i
    obtain ⟨j, hj⟩ := i.2.property
    exact ⟨j, by rintro x ⟨y, hy, rfl⟩; exact (hj hy).2⟩
  · intro x
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hb (mem_univ x))
    obtain ⟨hjb, y, hy, rfl⟩ := mem_iUnion.mp hj
    let j' : ↥b := ⟨j, hjb⟩
    obtain ⟨z, hz⟩ := mo_grid_covers (ha j') y
    obtain ⟨i, hi⟩ := hδW j' y (ball_subset_closedBall hy)
    have hsub : B j' z ⊆ W j' i := by
      intro w hw
      apply hi
      have hh := dist_triangle w (moGridPoint (a j') z) y
      rw [dist_comm (moGridPoint (a j') z) y] at hh
      change dist y (moGridPoint (a j') z) < R j' at hz
      change dist w (moGridPoint (a j') z) ≤ R j' at hw
      change dist w y < δ j'
      rw [hR j'] at hz hw
      linarith [hδ j']
    let idx : I := ⟨j', ⟨z, i, hsub⟩⟩
    refine ⟨idx, mo_chart_ball_open (e j) _ (hBT idx) ?_⟩
    exact ⟨y, hz, rfl⟩
  · rintro ⟨j, z⟩ ⟨j', w⟩ he x hx1 hx2
    have hh := ec.injective he
    have hj : j = j' := congrArg Prod.fst hh
    subst j'
    have hcolor : moGridColor z.val = moGridColor w.val := congrArg Prod.snd hh
    obtain ⟨y, hy, hyx⟩ := hx1
    obtain ⟨y', hy', hyx'⟩ := hx2
    have heq : y = y' := by
      have h := congrArg (e j) (hyx.trans hyx'.symm)
      rw [(e j).right_inv (hBT ⟨j, z⟩ hy), (e j).right_inv (hBT ⟨j, w⟩ hy')] at h
      exact h
    subst y'
    have hw : z = w := Subtype.ext (mo_grid_separated (ha j) hcolor hy hy')
    subst w
    rfl
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_445547.main := by
  classical
  intro d n M _ _ _ E _ _ _ _ _ _ ε hε
  obtain ⟨k, hrefine⟩ := mo_disk_refinement (M := M) d
  obtain ⟨J, _, P, col, _, hgood, hcov⟩ := mo_layers (n := n) (E := E) k
  -- Refine the interiors of the closed patches simultaneously for all colors.
  let W := ∀ c : Fin k, {i : J // col i = c.val}
  let U (a : W × M) : Set M := (⋂ c : Fin k, interior (P (a.1 c)).dom) ∩ ball a.2 ε
  have hU (a : W × M) : IsOpen (U a) :=
    (isOpen_iInter_of_finite fun _ => isOpen_interior).inter isOpen_ball
  have hcover (x : M) : ∃ a, x ∈ U a := by
    choose j hj hP using fun c : Fin k => hcov c.val c.isLt x
    let a : W := fun c => ⟨j c, hj c⟩
    exact ⟨(a, x), mem_iInter.mpr hP, mem_ball_self hε⟩
  obtain ⟨I, D, c, hD, hDU, hDcover, hdisj⟩ := hrefine U hU hcover
  choose a ha using hDU
  let idx (i : I) : J := ((a i).1 (c i)).val
  have hcol (i : I) : col (idx i) = (c i).val := ((a i).1 (c i)).property
  have hsub (i : I) : D i ⊆ (P (idx i)).dom := fun x hx =>
    interior_subset (mem_iInter.mp (ha i hx).1 (c i))
  refine ⟨I, D, fun i x => (P (idx i)).val x.val, hD,
    fun i => ⟨(a i).2, fun _ hx => (ha i hx).2⟩, hDcover, ?_, ?_⟩
  · intro i
    exact ((P (idx i)).cont.mono (hsub i)).domRestrict
  · intro p hp i hi x hx
    apply mo_affine_of_augmented
    let j (b : Fin (p + 1)) := idx (i b)
    have hci : Function.Injective (col ∘ j) := by
      intro b b' h
      apply hi
      apply hdisj _ _ _ x (hx b) (hx b')
      apply Fin.ext
      exact (hcol (i b)).symm.trans (h.trans (hcol (i b')))
    have hji : Function.Injective j := fun _ _ h => hci (congrArg col h)
    let t := Set.range j
    have ht : t.ncard ≤ n + 1 := by
      rw [Set.ncard_range_of_injective hji, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    have hct : Set.InjOn col t := by
      rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ h
      exact congrArg j (hci h)
    have hxt : ∀ l ∈ t, x ∈ (P l).dom := by
      rintro _ ⟨b, rfl⟩
      exact hsub (i b) (hx b)
    have hlin := hgood t ht hct x hxt
    exact hlin.comp (Set.rangeFactorization j)
      (fun _ _ h => hji (congrArg Subtype.val h))
