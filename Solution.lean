module

public import OriginalClaim

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open OMA.S_mo_212974
universe u v w

open Set
universe z

theorem finite_closed_of_singletons {X : Type z} [TopologicalSpace X] {s : Set X}
    (hs : s.Finite) (h : ∀ x ∈ s, IsClosed ({x} : Set X)) : IsClosed s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact isClosed_empty
  | @insert x s hx hs ih =>
    rw [Set.insert_eq]
    exact (h x (Set.mem_insert _ _)).union (ih fun y hy => h y (Set.mem_insert_of_mem _ hy))

theorem compact_subset_of_stages {X : Type z} [TopologicalSpace X]
    (S : ℕ → Set X) (hm : Monotone S) (hc : ∀ x, ∃ n, x ∈ S n)
    (ht : ∀ F : Set X, (∀ n, IsClosed ((Subtype.val : S n → X) ⁻¹' F)) → IsClosed F)
    (hx : ∀ x, x ∉ S 0 → IsClosed ({x} : Set X))
    (K : Set X) (hK : IsCompact K) : ∃ n, K ⊆ S n := by
  classical
  by_contra hn
  have hex (n : ℕ) : ∃ a ∈ K, a ∉ S n := by
    by_contra h
    apply hn
    refine ⟨n, ?_⟩
    intro a ha
    by_contra hs
    exact h ⟨a, ha, hs⟩
  choose x hKx hnx using hex
  let tail (n : ℕ) : Set X := {z | ∃ m ≥ n, x m = z}
  have closeTail (n : ℕ) : IsClosed (tail n) := by
    apply ht
    intro k
    apply finite_closed_of_singletons
    · have hfin : (x '' (Set.Iio k)).Finite := (Set.finite_Iio k).image x
      have hsub : (Subtype.val : S k → X) ⁻¹' tail n ⊆ Subtype.val ⁻¹' (x '' Set.Iio k) := by
        intro z hz
        obtain ⟨m, hm', e⟩ := hz
        have hmk : m < k := by
          by_contra hle
          exact hnx m (hm (le_of_not_gt hle) (e.symm ▸ z.property))
        exact ⟨m, hmk, e⟩
      exact (hfin.preimage Subtype.val_injective.injOn).subset hsub
    · intro z hz
      obtain ⟨m, hm', e⟩ := hz
      have hz0 : (z : X) ∉ S 0 := by
        intro hz0
        exact hnx m (e ▸ (hm (Nat.zero_le m) hz0))
      have e : ({z} : Set (S k)) = Subtype.val ⁻¹' ({z.val} : Set X) := by
        ext w
        exact Subtype.val_injective.eq_iff.symm
      rw [e]
      exact (hx _ hz0).preimage continuous_subtype_val
  have covers : K ⊆ ⋃ n, (tail n)ᶜ := by
    intro z hz
    obtain ⟨n, hn'⟩ := hc z
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    rintro ⟨m, hmn, rfl⟩
    exact hnx m (hm hmn hn')
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun n => (tail n)ᶜ)
    (fun n => (closeTail n).isOpen_compl) covers
  let N := F.sup id
  have hcov := hF (hKx N)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hcov
  obtain ⟨hiF, hit⟩ := Set.mem_iUnion.1 hi
  exact hit ⟨N, Finset.le_sup (f := id) hiF, rfl⟩

namespace OMA.Mo212974


theorem relativeRetractionWeak {A B : TopCat.{u}} (i : A ⟶ B) (r : B ⟶ A)
    (hri : i ≫ r = 𝟙 A) (H : C(↑unitInterval × B, B))
    (h0 : ∀ b, H (0, b) = i (r b)) (h1 : ∀ b, H (1, b) = b)
    (hfix : ∀ t a, H (t, i a) = i a) : weakHomotopyEquivalences i := by
  have he (a : A) : r (i a) = a := congrArg (fun k : A ⟶ A => k a) hri
  refine ⟨?_, ?_, ?_⟩
  · intro a a'
    constructor
    · intro h
      simpa only [he] using h.map r.hom.continuous
    · intro h
      exact h.map i.hom.continuous
  · intro b
    exact ⟨r b, ⟨⟨H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ b)),
      h0 b, h1 b⟩⟩⟩
  · intro n a _hn
    constructor
    · intro l m
      constructor
      · rintro ⟨K⟩
        refine ⟨⟨⟨r.hom.comp K.toHomotopy.toContinuousMap, ?_, ?_⟩, ?_⟩⟩
        · intro x
          change r (K (0,x)) = l.val x
          rw [K.apply_zero]
          exact he _
        · intro x
          change r (K (1,x)) = m.val x
          rw [K.apply_one]
          exact he _
        · intro t x hx
          exact (congrArg r.hom (K.prop' t x hx)).trans (he (l.val x))
      · rintro ⟨K⟩
        refine ⟨⟨⟨i.hom.comp K.toHomotopy.toContinuousMap, ?_, ?_⟩, ?_⟩⟩
        · intro x
          exact congrArg i.hom (K.apply_zero x)
        · intro x
          exact congrArg i.hom (K.apply_one x)
        · intro t x hx
          exact congrArg i.hom (K.prop' t x hx)
    · intro b
      let a' : GenLoop (Fin n) A a := ⟨r.hom.comp b.val, fun x hx => by
        change r (b.val x) = a
        rw [b.property x hx, he]⟩
      refine ⟨a', ⟨⟨⟨H.comp (ContinuousMap.fst.prodMk (b.val.comp ContinuousMap.snd)),
        ?_, ?_⟩, ?_⟩⟩⟩
      · intro x
        exact h0 (b.val x)
      · intro x
        exact h1 (b.val x)
      · intro t x hx
        change H (t, b.val x) = i (r (b.val x))
        rw [b.property x hx, hfix, he]


section

def sameOpens {B : Type v} [TopologicalSpace B] (x y : B) : Prop :=
  ∀ s : Set B, IsOpen s → (x ∈ s ↔ y ∈ s)

theorem sameOpens.refl {B : Type v} [TopologicalSpace B] (x : B) : sameOpens x x :=
  fun _ _ => Iff.rfl

theorem sameOpens.symm {B : Type v} [TopologicalSpace B] {x y : B}
    (h : sameOpens x y) : sameOpens y x := fun s hs => (h s hs).symm

theorem sameOpens.trans {B : Type v} [TopologicalSpace B] {x y w : B}
    (h : sameOpens x y) (k : sameOpens y w) : sameOpens x w := fun s hs => (h s hs).trans (k s hs)

theorem sameOpens.map {B : Type u} {C : Type v} [TopologicalSpace B]
    [TopologicalSpace C] {x y : B} (h : sameOpens x y) (f : C(B, C)) :
    sameOpens (f x) (f y) := fun s hs => h (f ⁻¹' s) (f.continuous.isOpen_preimage s hs)

theorem continuous_of_sameOpens {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] {f g : A → B} (h : ∀ a, sameOpens (f a) (g a))
    (hf : Continuous f) : Continuous g := by
  rw [continuous_def]
  intro s hs
  have he : g ⁻¹' s = f ⁻¹' s := Set.ext fun a => (h a s hs).symm
  rw [he]
  exact hf.isOpen_preimage s hs

def inflationMaps : MorphismProperty TopCat.{u} :=
  fun _ _ i => ∃ r : _ ⟶ _, i ≫ r = 𝟙 _ ∧ ∀ b, sameOpens (i (r b)) b

variable {E B : TopCat.{u}} (p : E ⟶ B)

structure thickFiber where
  first : E
  second : B
  related : sameOpens (p first) second

theorem thickFiber.ext {x y : thickFiber p} (h₁ : x.first = y.first) (h₂ : x.second = y.second) :
    x = y := by
  cases x
  cases y
  cases h₁
  cases h₂
  rfl

instance : TopologicalSpace (thickFiber p) := TopologicalSpace.induced thickFiber.first inferInstance

abbrev thickSpace := TopCat.of (thickFiber p)

theorem thickContinuousFirst : Continuous (thickFiber.first (p := p)) :=
  continuous_induced_dom

theorem thickContinuous {Z : Type v} [TopologicalSpace Z] (g : Z → thickFiber p)
    (hg : Continuous (fun z => (g z).first)) : Continuous g :=
  continuous_induced_rng.2 hg

def thickStart : E ⟶ thickSpace p :=
  TopCat.ofHom ⟨fun e => ⟨e, p e, sameOpens.refl _⟩, thickContinuous p _ continuous_id⟩

def thickEnd : thickSpace p ⟶ B :=
  TopCat.ofHom ⟨thickFiber.second,
    continuous_of_sameOpens (fun a => a.related) (p.hom.continuous.comp (thickContinuousFirst p))⟩

theorem thickFac : thickStart p ≫ thickEnd p = p := rfl

theorem thickInflation : inflationMaps (thickStart p) := by
  refine ⟨TopCat.ofHom ⟨thickFiber.first, thickContinuousFirst p⟩, rfl, ?_⟩
  intro b s hs
  rcases hs with ⟨t, ht, rfl⟩
  exact Iff.rfl

theorem thickEnd_lift : inflationMaps.rlp (thickEnd p) := by
  intro X Y j hj
  obtain ⟨r, hr, htop⟩ := hj
  constructor
  intro a b sq
  have h (y : Y) : sameOpens (p (a (r y)).first) (b y) := by
    have he : (a (r y)).second = b (j (r y)) := congrArg (fun k : X ⟶ B => k (r y)) sq.w
    exact (he ▸ (a (r y)).related).trans ((htop y).map b.hom)
  refine ⟨⟨⟨TopCat.ofHom ⟨fun y => ⟨(a (r y)).first, b y, h y⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · refine thickContinuous p (fun y : Y => ⟨(a (r y)).first, b y, h y⟩) ?_
    change Continuous (fun y : Y => (a (r y)).first)
    have hfirst : Continuous (fun x : X => (a x).first) :=
      (thickContinuousFirst p).comp a.hom.continuous
    exact hfirst.comp r.hom.continuous
  · apply TopCat.ext
    intro x
    have hri : r (j x) = x := congrArg (fun k : X ⟶ X => k x) hr
    change (⟨(a (r (j x))).first, b (j x), _⟩ : thickFiber p) = a x
    have he : (a x).second = b (j x) := congrArg (fun k : X ⟶ B => k x) sq.w
    apply thickFiber.ext
    · exact congrArg (fun v => (a v).first) hri
    · exact he.symm
  · apply TopCat.ext
    intro y
    rfl

theorem thickEnd_hurewicz (hp : hurewiczFibrations p) :
    hurewiczFibrations (thickEnd p) := by
  intro Z
  haveI := hp Z
  constructor
  intro a b sq
  let a' : Z ⟶ E := TopCat.ofHom ⟨fun z => (a z).first,
    (thickContinuousFirst p).comp a.hom.continuous⟩
  let b' : TopCat.of (Z × ↑unitInterval) ⟶ B :=
    TopCat.ofHom ⟨fun w => if w.2 = 0 then p (a' w.1) else b w, by
      classical
      apply continuous_of_sameOpens _ b.hom.continuous
      intro w
      split_ifs with hw
      · have he : (a w.1).second = b (w.1, 0) := congrArg (fun k : Z ⟶ B => k w.1) sq.w
        have hbw : b (w.1, 0) = b w := congrArg (fun t : unitInterval => b (w.1, t)) hw.symm
        exact (he.trans hbw) ▸ (a w.1).related.symm
      · exact sameOpens.refl _⟩
  have sq' : CommSq a' (cylinderInclusion Z) p b' := ⟨by
    apply TopCat.ext
    intro z
    change p (a' z) = if (0 : unitInterval) = 0 then p (a' z) else b (z, 0)
    rw [if_pos rfl]⟩
  haveI : sq'.HasLift := inferInstance
  have he (w : Z × ↑unitInterval) : p (sq'.lift w) = b' w :=
    congrArg (fun k : TopCat.of (Z × ↑unitInterval) ⟶ B => k w) sq'.fac_right
  have h (w : Z × ↑unitInterval) : sameOpens (p (sq'.lift w)) (b w) := by
    rw [he]
    change sameOpens (if w.2 = 0 then p (a' w.1) else b w) (b w)
    split_ifs with hw
    · have hbw : (a w.1).second = b w :=
        (congrArg (fun k : Z ⟶ B => k w.1) sq.w).trans
          (congrArg (fun t : unitInterval => b (w.1,t)) hw.symm)
      exact hbw ▸ (a w.1).related
    · exact sameOpens.refl _
  refine ⟨⟨⟨TopCat.ofHom ⟨fun w => ⟨sq'.lift w, b w, h w⟩,
    thickContinuous p _ sq'.lift.hom.continuous⟩, ?_, ?_⟩⟩⟩
  · apply TopCat.ext
    intro z
    apply thickFiber.ext
    · exact congrArg (fun k : Z ⟶ E => k z) sq'.fac_left
    · exact (congrArg (fun k : Z ⟶ B => k z) sq.w).symm
  · apply TopCat.ext
    intro w
    rfl


end

section

variable {A B : TopCat.{u}} (f : A ⟶ B)

def timedPath (f : A ⟶ B) :=
  {z : A × ℝ × C(ℝ, B) // 0 ≤ z.2.1 ∧ z.2.2 0 = f.hom z.1 ∧
    (∀ r, z.2.2 (min r z.2.1) = z.2.2 r) ∧ ∀ r ≤ 0, z.2.2 r = z.2.2 0}

instance : TopologicalSpace (timedPath f) := inferInstanceAs (TopologicalSpace (Subtype _))

abbrev timedSpace := TopCat.of (timedPath f)

def timedStart : A ⟶ timedSpace f := TopCat.ofHom ⟨
  fun a => ⟨(a, 0, ContinuousMap.const ℝ (f.hom a)), le_rfl, rfl, (fun _ => rfl), fun _ _ => rfl⟩,
  (continuous_id.prodMk (continuous_const.prodMk ((ContinuousMap.continuous_of_continuous_uncurry (fun a : A => ContinuousMap.const ℝ (f.hom a))
    (f.hom.continuous.comp continuous_fst))))).subtype_mk _⟩

def timedEnd : timedSpace f ⟶ B := TopCat.ofHom ⟨
  fun z => z.val.2.2 z.val.2.1,
  continuous_eval.comp
    ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))⟩

theorem timedFac : timedStart f ≫ timedEnd f = f := rfl

theorem timedLength : Continuous (fun z : timedPath f => z.val.2.1) :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

noncomputable def timedAdvance {Z : TopCat.{u}} (a : Z ⟶ timedSpace f)
    (b : C(Z × ↑unitInterval, B)) (h : ∀ z, timedEnd f (a z) = b (z, 0)) :
    C(Z × ↑unitInterval, timedSpace f) := by
  let l (w : Z) := (a w).val.2.1
  let path (w : Z) := (a w).val.2.2
  let index (r : ℝ) (t : unitInterval) : unitInterval :=
    ⟨min (max r 0) t.val, le_min (le_max_right _ _) t.property.1,
      (min_le_right _ _).trans t.property.2⟩
  let next (w : Z × ↑unitInterval) (r : ℝ) :=
    if r ≤ l w.1 then path w.1 r else b (w.1, index (r - l w.1) w.2)
  have hl : Continuous l :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp a.hom.continuous
  have hp : Continuous path :=
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp a.hom.continuous
  have hi {T : Type u} [TopologicalSpace T] {r : T → ℝ} {t : T → unitInterval}
      (hr : Continuous r) (ht : Continuous t) : Continuous fun x => index (r x) (t x) :=
    ((hr.max continuous_const).min (continuous_subtype_val.comp ht)).subtype_mk _
  have hn : Continuous (Function.uncurry next) := by
    apply Continuous.if_le
    · exact continuous_eval.comp
        ((hp.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
    · exact b.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (hi (continuous_snd.sub (hl.comp (continuous_fst.comp continuous_fst)))
          (continuous_snd.comp continuous_fst)))
    · exact continuous_snd
    · exact hl.comp (continuous_fst.comp continuous_fst)
    · intro z hz
      change z.2 = l z.1.1 at hz
      rw [hz, sub_self]
      have hzero : index 0 z.1.2 = 0 := Subtype.ext (by
        change min (max (0 : ℝ) 0) z.1.2.val = 0
        simp [z.1.2.property.1])
      rw [hzero]
      exact h _
  let nextMap (w : Z × ↑unitInterval) : C(ℝ, B) :=
    ⟨next w, hn.comp (continuous_const.prodMk continuous_id)⟩
  have hnm : Continuous nextMap := ContinuousMap.continuous_of_continuous_uncurry nextMap hn
  refine ⟨fun w => ⟨((a w.1).val.1, l w.1 + w.2.val, nextMap w), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact add_nonneg (a w.1).property.1 w.2.property.1
  · change next w 0 = f.hom (a w.1).val.1
    simp only [next, if_pos (show 0 ≤ l w.1 from (a w.1).property.1)]
    exact (a w.1).property.2.1
  · intro r
    change next w (min r (l w.1 + w.2.val)) = next w r
    by_cases hr : r ≤ l w.1 + w.2.val
    · rw [min_eq_left hr]
    · have hlt : l w.1 + w.2.val < r := lt_of_not_ge hr
      have hlr : l w.1 < r := lt_of_le_of_lt (le_add_of_nonneg_right w.2.property.1) hlt
      rw [min_eq_right hlt.le]
      dsimp only [next]
      rw [if_neg hlr.not_ge]
      have ht : index (r - l w.1) w.2 = w.2 := Subtype.ext (by
        change min (max (r - l w.1) 0) w.2.val = w.2.val
        exact min_eq_right ((show w.2.val ≤ r - l w.1 by linarith).trans (le_max_left _ _)))
      rw [ht]
      by_cases hw : w.2.val = 0
      · rw [hw, add_zero, if_pos le_rfl]
        have he : w.2 = 0 := Subtype.ext hw
        rw [he]
        exact h _
      · have hv : l w.1 < l w.1 + w.2.val := lt_add_of_pos_right _ (lt_of_le_of_ne w.2.property.1 (Ne.symm hw))
        rw [if_neg hv.not_ge]
        congr 1
        refine Prod.ext rfl ?_
        apply Subtype.ext
        change min (max (l w.1 + w.2.val - l w.1) 0) w.2.val = w.2.val
        rw [add_sub_cancel_left, max_eq_left w.2.property.1, min_self]
  · intro r hr
    change next w r = next w 0
    simp only [next, if_pos (show r ≤ l w.1 from hr.trans (a w.1).property.1),
      if_pos (show 0 ≤ l w.1 from (a w.1).property.1)]
    exact (a w.1).property.2.2.2 r hr
  · exact (((continuous_fst.comp continuous_subtype_val).comp
      (a.hom.continuous.comp continuous_fst)).prodMk
      (((hl.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)).prodMk hnm)).subtype_mk _

theorem timedAdvance_zero {Z : TopCat.{u}} (a : Z ⟶ timedSpace f)
    (b : C(Z × ↑unitInterval, B)) (h : ∀ z, timedEnd f (a z) = b (z, 0))
    (z : Z) : timedAdvance f a b h (z, 0) = a z := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · exact add_zero _
  · ext r
    change (if r ≤ (a z).val.2.1 then (a z).val.2.2 r else b (z, ⟨min (max (r - (a z).val.2.1) 0) 0, by positivity,
        (min_le_right _ _).trans (zero_le_one' ℝ)⟩)) =
      (a z).val.2.2 r
    split_ifs with hr
    · rfl
    · have hstep : (⟨min (max (r - (a z).val.2.1) 0) 0, by positivity,
          (min_le_right _ _).trans (zero_le_one' ℝ)⟩ : unitInterval) = 0 := by
        apply Subtype.ext
        exact min_eq_right (le_max_right _ _)
      rw [hstep, ← h]
      change (a z).val.2.2 (a z).val.2.1 = (a z).val.2.2 r
      simpa only [min_eq_right (le_of_not_ge hr)] using (a z).property.2.2.1 r

theorem timedAdvance_end {Z : TopCat.{u}} (a : Z ⟶ timedSpace f)
    (b : C(Z × ↑unitInterval, B)) (h : ∀ z, timedEnd f (a z) = b (z, 0))
    (w : Z × ↑unitInterval) : timedEnd f (timedAdvance f a b h w) = b w := by
  let l := (a w.1).val.2.1
  change (if l + w.2.val ≤ l then (a w.1).val.2.2 (l + w.2.val) else
    b (w.1, ⟨min (max (l + w.2.val - l) 0) w.2.val,
      le_min (le_max_right _ _) w.2.property.1,
      (min_le_right _ _).trans w.2.property.2⟩)) = b w
  split_ifs with ht
  · have hs : w.2 = 0 := Subtype.ext (by
      have hh : w.2.val ≤ 0 := by linarith
      exact le_antisymm hh w.2.property.1)
    change (a w.1).val.2.2 (l + w.2.val) = b w
    have e : w = (w.1, 0) := Prod.ext rfl hs
    have hval : w.2.val = 0 := congrArg Subtype.val hs
    rw [hval, add_zero, e]
    exact h w.1
  · congr 1
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change min (max (l + w.2.val - l) 0) w.2.val = w.2.val
    rw [add_sub_cancel_left, max_eq_left w.2.property.1, min_self]

theorem timedEnd_hurewicz : hurewiczFibrations (timedEnd f) := by
  intro Z
  constructor
  intro a b sq
  have h (z : Z) : timedEnd f (a z) = b (z, 0) :=
    congrArg (fun k : Z ⟶ B => k z) sq.w
  exact ⟨⟨⟨TopCat.ofHom (timedAdvance f a b.hom h),
    TopCat.ext (timedAdvance_zero f a b.hom h),
    TopCat.ext (timedAdvance_end f a b.hom h)⟩⟩⟩

def timedRetract : timedSpace f ⟶ A := TopCat.ofHom
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

def timedShrink : C(↑unitInterval × timedSpace f, timedSpace f) := by
  let len (w : unitInterval × timedSpace f) := w.1.val * w.2.val.2.1
  let path (w : unitInterval × timedSpace f) : C(ℝ, B) :=
    ⟨fun r => w.2.val.2.2 (min r (len w)), w.2.val.2.2.continuous.comp
      (continuous_id.min continuous_const)⟩
  have hlen : Continuous len :=
    (continuous_subtype_val.comp continuous_fst).mul ((timedLength f).comp continuous_snd)
  have hc : Continuous path := ContinuousMap.continuous_of_continuous_uncurry path <|
    continuous_eval.comp
      (((continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp
        continuous_snd))).comp continuous_fst).prodMk (continuous_snd.min (hlen.comp continuous_fst)))
  refine ⟨fun w => ⟨(w.2.val.1, len w, path w), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mul_nonneg w.1.property.1 w.2.property.1
  · change w.2.val.2.2 (min 0 (len w)) = f.hom w.2.val.1
    rw [min_eq_left (mul_nonneg w.1.property.1 w.2.property.1)]
    exact w.2.property.2.1
  · intro r
    change w.2.val.2.2 (min (min r (len w)) (len w)) = _
    rw [min_eq_left (min_le_right _ _)]
    rfl
  · intro r hr
    have hh := mul_nonneg w.1.property.1 w.2.property.1
    change w.2.val.2.2 (min r (len w)) = w.2.val.2.2 (min 0 (len w))
    rw [min_eq_left (hr.trans hh), min_eq_left hh]
    exact w.2.property.2.2.2 r hr
  · exact (((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
      (hlen.prodMk hc)).subtype_mk _

theorem timedStart_weak : weakHomotopyEquivalences (timedStart f) := by
  refine relativeRetractionWeak _ (timedRetract f) rfl (timedShrink f) ?_ ?_ ?_
  · intro z
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext (zero_mul _) ?_)
    ext r
    change z.val.2.2 (min r ((0 : unitInterval).val * z.val.2.1)) = f.hom z.val.1
    rw [show (0 : unitInterval).val = (0 : ℝ) from rfl, zero_mul,
      z.property.2.2.2 _ (min_le_right _ _), z.property.2.1]
  · intro z
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext (one_mul _) ?_)
    ext r
    change z.val.2.2 (min r ((1 : unitInterval).val * z.val.2.1)) = z.val.2.2 r
    rw [show (1 : unitInterval).val = (1 : ℝ) from rfl, one_mul, z.property.2.2.1]
  · intro t a
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (mul_zero _) rfl)

theorem timedStart_lift : hurewiczFibrations.llp (timedStart f) := by
  intro E D p hp
  constructor
  intro a b sq
  let S : TopCat.{u} := timedSpace f
  let time (w : S × ↑unitInterval) : ℝ :=
    min (w.2.val * (1 + w.1.val.2.1)) w.1.val.2.1
  have hcont : Continuous time := by
    have hl := (timedLength f).comp (continuous_fst : Continuous (Prod.fst : S × ↑unitInterval → S))
    have ht : Continuous (fun w : S × ↑unitInterval => w.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (ht.mul (continuous_const.add hl)).min hl
  have htime (w : S × ↑unitInterval) : 0 ≤ time w :=
    le_min (mul_nonneg w.2.property.1 (by linarith [w.1.property.1])) w.1.property.1
  let cut (w : S × ↑unitInterval) : S := ⟨(w.1.val.1, time w,
      ⟨fun r => w.1.val.2.2 (min r (time w)), w.1.val.2.2.continuous.comp
        (continuous_id.min continuous_const)⟩), htime w, by
        change w.1.val.2.2 (min 0 (time w)) = f.hom w.1.val.1
        rw [min_eq_left (htime w), w.1.property.2.1], (fun r => by
        change w.1.val.2.2 (min (min r (time w)) (time w)) = w.1.val.2.2 (min r (time w))
        rw [min_eq_left (min_le_right _ _)]), fun r hr => by
        change w.1.val.2.2 (min r (time w)) = w.1.val.2.2 (min 0 (time w))
        rw [min_eq_left (hr.trans (htime w)), min_eq_left (htime w)]
        exact w.1.property.2.2.2 r hr⟩
  have hcut : Continuous cut := by
    refine Continuous.subtype_mk ?_ _
    refine ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (hcont.prodMk ?_))
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp
      (((continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp
        continuous_fst))).comp continuous_fst).prodMk (continuous_snd.min (hcont.comp continuous_fst)))
  have ht0 (z : S) : time (z, 0) = 0 := by
    change min (0 * (1 + z.val.2.1)) z.val.2.1 = 0
    simp [z.property.1]
  let finish (z : S) : unitInterval :=
    ⟨z.val.2.1 / (1 + z.val.2.1), div_nonneg z.property.1 (by linarith [z.property.1]),
      (div_le_iff₀ (by linarith [z.property.1])).2 (by linarith)⟩
  have hfinish : Continuous finish :=
    ((timedLength f).div (continuous_const.add (timedLength f)) (fun z =>
      by
        change 1 + z.val.2.1 ≠ 0
        linarith [z.property.1])).subtype_mk _
  have htF (z : S) : time (z, finish z) = z.val.2.1 := by
    have hpos : 0 < 1 + z.val.2.1 := by linarith [z.property.1]
    have hmul := div_mul_cancel₀ z.val.2.1 hpos.ne'
    change min (z.val.2.1 / (1 + z.val.2.1) * (1 + z.val.2.1)) z.val.2.1 = _
    rw [hmul, min_self]
  have h0 (z : S) : cut (z, 0) = timedStart f (timedRetract f z) := by
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext (ht0 z) ?_)
    ext r
    change z.val.2.2 (min r (time (z, 0))) = f.hom z.val.1
    rw [ht0, z.property.2.2.2 _ (min_le_right _ _), z.property.2.1]
  have h1 (z : S) : cut (z, finish z) = z := by
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext (htF z) ?_)
    ext r
    change z.val.2.2 (min r (time (z, finish z))) = z.val.2.2 r
    rw [htF, z.property.2.2.1]
  let H : TopCat.of (S × ↑unitInterval) ⟶ D := TopCat.ofHom
    ⟨fun w => b (cut w), b.hom.continuous.comp hcut⟩
  have sq' : CommSq (timedRetract f ≫ a) (cylinderInclusion S) p H := ⟨by
    apply TopCat.ext
    intro z
    change p (a (timedRetract f z)) = b (cut (z, 0))
    rw [h0]
    exact congrArg (fun k : A ⟶ D => k (timedRetract f z)) sq.w⟩
  haveI := hp S
  refine ⟨⟨⟨TopCat.ofHom ⟨fun z => sq'.lift (z, finish z),
    sq'.lift.hom.continuous.comp (continuous_id.prodMk hfinish)⟩, ?_, ?_⟩⟩⟩
  · apply TopCat.ext
    intro x
    have hfz : finish (timedStart f x) = 0 := Subtype.ext (zero_div _)
    change sq'.lift (timedStart f x, finish (timedStart f x)) = a x
    rw [hfz]
    exact congrArg (fun k : S ⟶ E => k (timedStart f x)) sq'.fac_left
  · apply TopCat.ext
    intro z
    change p (sq'.lift (z, finish z)) = b z
    have h := congrArg (fun k : TopCat.of (S × ↑unitInterval) ⟶ D => k (z, finish z)) sq'.fac_right
    exact h.trans (congrArg b.hom (h1 z))

end

end OMA.Mo212974

namespace OMA.Mo212974

def extendedFibrations : MorphismProperty TopCat.{u} :=
  hurewiczFibrations ⊓ inflationMaps.rlp

theorem inflationWeak {A B : TopCat.{u}} {i : A ⟶ B} (hi : inflationMaps i) :
    weakHomotopyEquivalences i := by
  obtain ⟨r, hr, h⟩ := hi
  classical
  let H : C(↑unitInterval × B, B) := ⟨fun z => if z.1 = 0 then i (r z.2) else z.2,
    continuous_of_sameOpens (g := fun z => if z.1 = 0 then i (r z.2) else z.2)
      (f := Prod.snd) (by
        intro z
        split_ifs
        · exact (h z.2).symm
        · exact sameOpens.refl _) continuous_snd⟩
  apply relativeRetractionWeak i r hr H
  · intro b
    change (if (0 : unitInterval) = 0 then i (r b) else b) = i (r b)
    rw [if_pos rfl]
  · intro b
    change (if (1 : unitInterval) = 0 then i (r b) else b) = b
    rw [if_neg (by intro he; have hv := congrArg Subtype.val he; norm_num at hv : (1 : unitInterval) ≠ 0)]
  · intro t a
    have he : r (i a) = a := congrArg (fun k : A ⟶ A => k a) hr
    change (if t = 0 then i (r (i a)) else i a) = i a
    simp [he]

theorem extendedFirstFactorization :
    extendedFibrations.{u}.llp.HasFactorization extendedFibrations := by
  constructor
  intro X Y f
  refine ⟨⟨thickSpace (timedEnd f), timedStart f ≫ thickStart (timedEnd f),
    thickEnd (timedEnd f), ?_, ?_, ⟨thickEnd_hurewicz _ (timedEnd_hurewicz f), thickEnd_lift _⟩⟩⟩
  · rw [Category.assoc, thickFac, timedFac]
  · exact extendedFibrations.llp.comp_mem _ _
      (MorphismProperty.antitone_llp inf_le_left _ (timedStart_lift f))
      (MorphismProperty.antitone_llp inf_le_right _ (MorphismProperty.le_llp_rlp _ _ (thickInflation _)))

end OMA.Mo212974

namespace OMA.Mo212974


abbrev Cell (n : ℕ) := Fin n → unitInterval
abbrev Face (n : ℕ) := Cube.boundary (Fin n)
abbrev Box (n : ℕ) := unitInterval × Cell n

def lower (n : ℕ) : Set (Box n) := {z | z.1 = 0 ∨ z.2 ∈ Face n}

def shell (n : ℕ) : Set (Box n) := {z | (z.1 = 0 ∨ z.2 ∈ Face n) ∨ z.1 = 1}

theorem face_closed (n : ℕ) : IsClosed (Face n) := by
  have he : Face n = ⋃ i : Fin n,
      {x | x i = 0} ∪ {x | x i = 1} := by
    ext x
    simp [Cube.boundary]
  rw [he]
  exact isClosed_iUnion_of_finite fun i => (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)

theorem lower_closed (n : ℕ) : IsClosed (lower n) :=
  (isClosed_eq continuous_fst continuous_const).union
    ((face_closed n).preimage continuous_snd)

theorem shell_closed (n : ℕ) : IsClosed (shell n) :=
  (lower_closed n).union (isClosed_eq continuous_fst continuous_const)

def boxCell {n : ℕ} (z : Box n) : Cell (n + 1) := Fin.cons z.1 z.2

def cellBox {n : ℕ} (x : Cell (n + 1)) : Box n := (x 0, fun i => x i.succ)

theorem boxCell_continuous (n : ℕ) : Continuous (@boxCell n) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_fst
  | succ i => exact (continuous_apply i).comp continuous_snd

theorem cellBox_continuous (n : ℕ) : Continuous (@cellBox n) :=
  (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

theorem boxCell_cellBox {n : ℕ} (x : Cell (n + 1)) : boxCell (cellBox x) = x := by
  funext i
  cases i using Fin.cases <;> simp [boxCell, cellBox]

theorem cellBox_boxCell {n : ℕ} (z : Box n) : cellBox (boxCell z) = z := by
  apply Prod.ext
  · simp [cellBox, boxCell]
  · funext i
    simp [cellBox, boxCell]

theorem boxCell_face {n : ℕ} (z : Box n) : boxCell z ∈ Face (n + 1) ↔ z ∈ shell n := by
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => exact hi.elim (fun h => Or.inl (Or.inl h)) Or.inr
    | succ i => exact Or.inl (Or.inr ⟨i, hi⟩)
  · rintro ((h | ⟨i, hi⟩) | h)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨i.succ, hi⟩
    · exact ⟨0, Or.inr h⟩

theorem continuous_closed_pieces {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) 
    {f : X → Y} (hf : Continuous (fun x : s => f x.val))
    (hg : Continuous (fun x : t => f x.val)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro K hK
  have h₁ := hs.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage hf)
  have h₂ := ht.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage hg)
  have e : f ⁻¹' K =
      Subtype.val '' ((fun x : s => f x.val) ⁻¹' K) ∪
      Subtype.val '' ((fun x : t => f x.val) ⁻¹' K) := by
    ext x
    constructor
    · intro hx
      rcases hcover x with h | h
      · exact Or.inl ⟨⟨x, h⟩, hx, rfl⟩
      · exact Or.inr ⟨⟨x, h⟩, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  rw [e]
  exact h₁.union h₂

noncomputable def lowerMap {n : ℕ} {Y : Type v} [TopologicalSpace Y]
    (b : C(Cell n, Y)) (s : C(↑unitInterval × Face n, Y))
    (h : ∀ x : Face n, b x = s (0, x)) : C(lower n, Y) := by
  classical
  let f (z : lower n) := if hz : z.val.2 ∈ Face n then s (z.val.1, ⟨z.val.2, hz⟩)
    else b z.val.2
  refine ⟨f, ?_⟩
  let S : Set (lower n) := {z | z.val.1 = 0}
  let T : Set (lower n) := {z | z.val.2 ∈ Face n}
  apply continuous_closed_pieces (s := S) (t := T)
  · exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  · exact (face_closed n).preimage (continuous_snd.comp continuous_subtype_val)
  · exact fun z => z.property
  · have H : (fun z : S => f z.val) = fun z : S => b z.val.val.2 := by
      funext z
      dsimp only [f]
      split_ifs with hz
      · have hz₀ : z.val.val.1 = 0 := z.property
        rw [hz₀]
        exact (h ⟨z.val.val.2, hz⟩).symm
      · rfl
    rw [H]
    exact b.continuous.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  · have H : (fun z : T => f z.val) =
        fun z : T => s (z.val.val.1, ⟨z.val.val.2, z.property⟩) := by
      funext z
      exact dif_pos z.property
    rw [H]
    exact s.continuous.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))

theorem lowerMap_bottom {n : ℕ} {Y : Type v} [TopologicalSpace Y]
    (b : C(Cell n, Y)) (s : C(↑unitInterval × Face n, Y))
    (h : ∀ x : Face n, b x = s (0, x)) (x : Cell n) :
    lowerMap b s h ⟨(0, x), Or.inl rfl⟩ = b x := by
  classical
  change (if hx : x ∈ Face n then s (0, ⟨x, hx⟩) else b x) = b x
  split_ifs with hx
  · exact (h ⟨x, hx⟩).symm
  · rfl

theorem lowerMap_side {n : ℕ} {Y : Type v} [TopologicalSpace Y]
    (b : C(Cell n, Y)) (s : C(↑unitInterval × Face n, Y))
    (h : ∀ x : Face n, b x = s (0, x)) (t : unitInterval) (x : Face n) :
    lowerMap b s h ⟨(t, x), Or.inr x.property⟩ = s (t, x) := by
  classical
  exact dif_pos x.property

noncomputable def shellMap {n : ℕ} {Y : Type v} [TopologicalSpace Y]
    (a : C(lower n, Y)) (b : C(Cell n, Y))
    (h : ∀ x : Face n, a ⟨(1, x), Or.inr x.property⟩ = b x) : C(shell n, Y) := by
  classical
  let f (z : shell n) := if hz : z.val ∈ lower n then a ⟨z.val, hz⟩ else b z.val.2
  refine ⟨f, ?_⟩
  let S : Set (shell n) := {z | z.val ∈ lower n}
  let T : Set (shell n) := {z | z.val.1 = 1}
  apply continuous_closed_pieces (s := S) (t := T)
  · exact (lower_closed n).preimage continuous_subtype_val
  · exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  · exact fun z => z.property
  · have H : (fun z : S => f z.val) = fun z : S => a ⟨z.val.val, z.property⟩ := by
      funext z
      exact dif_pos z.property
    rw [H]
    exact a.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  · have H : (fun z : T => f z.val) = fun z : T => b z.val.val.2 := by
      funext z
      dsimp only [f]
      split_ifs with hz
      · have hz₁ : z.val.val.1 = 1 := z.property
        have hh : z.val.val.2 ∈ Face n := hz.elim (fun e => False.elim
          ((by intro he; have hv := congrArg Subtype.val he; norm_num at hv : (1 : unitInterval) ≠ 0) (hz₁.symm.trans e))) id
        have he : (⟨z.val.val, hz⟩ : lower n) = ⟨(1, z.val.val.2), Or.inr hh⟩ :=
          Subtype.ext (Prod.ext hz₁ rfl)
        rw [he]
        exact h ⟨z.val.val.2, hh⟩
      · rfl
    rw [H]
    exact b.continuous.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

theorem shellMap_lower {n : ℕ} {Y : Type v} [TopologicalSpace Y]
    (a : C(lower n, Y)) (b : C(Cell n, Y))
    (h : ∀ x : Face n, a ⟨(1, x), Or.inr x.property⟩ = b x) (z : lower n) :
    shellMap a b h ⟨z, Or.inl z.property⟩ = a z := by
  classical
  exact dif_pos z.property

theorem shellMap_top {n : ℕ} {Y : Type v} [TopologicalSpace Y]
    (a : C(lower n, Y)) (b : C(Cell n, Y))
    (h : ∀ x : Face n, a ⟨(1, x), Or.inr x.property⟩ = b x) (x : Cell n) :
    shellMap a b h ⟨(1, x), Or.inr rfl⟩ = b x := by
  classical
  change (if hz : (1, x) ∈ lower n then a ⟨(1, x), hz⟩ else b x) = b x
  split_ifs with hz
  · have hx : x ∈ Face n := hz.elim (fun e => False.elim ((by intro he; have hv := congrArg Subtype.val he; norm_num at hv : (1 : unitInterval) ≠ 0) e)) id
    exact h ⟨x, hx⟩
  · rfl

noncomputable def wallCoordinates {n : ℕ} (z : Box n) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - z.1.val / 2) (fun i => |2 * (z.2 i).val - 1|)

noncomputable def wallScale {n : ℕ} (z : Box n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (wallCoordinates z)

theorem wallScale_continuous (n : ℕ) : Continuous (@wallScale n) := by
  let F (i : Fin (n + 1)) (z : Box n) := wallCoordinates z i
  have hc : Continuous (Finset.univ.sup' Finset.univ_nonempty F) := by
    apply Continuous.finset_sup' Finset.univ_nonempty
    intro i hi
    cases i using Fin.cases with
    | zero =>
      change Continuous fun z : Box n => 1 - z.1.val / 2
      exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
    | succ i =>
      change Continuous fun z : Box n => |2 * (z.2 i).val - 1|
      exact ((continuous_const.mul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
        continuous_const).abs
  convert hc using 1
  funext z
  symm
  exact Finset.sup'_apply _ _ _

theorem wallCoordinate_le {n : ℕ} (z : Box n) (i : Fin (n + 1)) :
    wallCoordinates z i ≤ wallScale z :=
  Finset.le_sup' (s := Finset.univ) (wallCoordinates z) (Finset.mem_univ _)

theorem wallScale_pos {n : ℕ} (z : Box n) : 0 < wallScale z := by
  have h := wallCoordinate_le z 0
  change 1 - z.1.val / 2 ≤ wallScale z at h
  linarith [z.1.property.2]

theorem wallScale_le_one {n : ℕ} (z : Box n) : wallScale z ≤ 1 := by
  apply Finset.sup'_le
  intro i hi
  cases i using Fin.cases with
  | zero =>
    change 1 - z.1.val / 2 ≤ 1
    linarith [z.1.property.1]
  | succ i =>
    change |2 * (z.2 i).val - 1| ≤ 1
    rw [abs_le]
    constructor <;> linarith [(z.2 i).property.1, (z.2 i).property.2]

theorem wallScale_of_lower {n : ℕ} (z : lower n) : wallScale z.val = 1 := by
  apply le_antisymm (wallScale_le_one _)
  rcases z.property with h | ⟨i, hi⟩
  · have hh := wallCoordinate_le z.val 0
    change 1 - z.val.1.val / 2 ≤ wallScale z.val at hh
    simpa [h] using hh
  · have hh := wallCoordinate_le z.val i.succ
    change |2 * (z.val.2 i).val - 1| ≤ wallScale z.val at hh
    rcases hi with hi | hi
    · norm_num [hi] at hh
      exact hh
    · norm_num [hi] at hh
      exact hh

noncomputable def wallProject {n : ℕ} (z : Box n) (d : ℝ)
    (h₀ : wallScale z ≤ d) (h₁ : d ≤ 1) : Box n := by
  have hp := (wallScale_pos z).trans_le h₀
  have ht := (wallCoordinate_le z 0).trans h₀
  change 1 - z.1.val / 2 ≤ d at ht
  refine (⟨2 - (2 - z.1.val) / d, ?_, ?_⟩, fun i => ⟨(1 + (2 * (z.2 i).val - 1) / d) / 2, ?_, ?_⟩)
  · have : (2 - z.1.val) / d ≤ 2 := (div_le_iff₀ hp).2 (by linarith)
    linarith
  · have : 1 ≤ (2 - z.1.val) / d := (le_div_iff₀ hp).2 (by linarith [z.1.property.2])
    linarith
  · have hi := (wallCoordinate_le z i.succ).trans h₀
    change |2 * (z.2 i).val - 1| ≤ d at hi
    have hl : (-1 : ℝ) ≤ (2 * (z.2 i).val - 1) / d :=
      (le_div_iff₀ hp).2 (by linarith [(abs_le.mp hi).1])
    linarith
  · have hi := (wallCoordinate_le z i.succ).trans h₀
    change |2 * (z.2 i).val - 1| ≤ d at hi
    have hu : (2 * (z.2 i).val - 1) / d ≤ 1 :=
      (div_le_iff₀ hp).2 (by simpa using (abs_le.mp hi).2)
    linarith

theorem wallProject_continuous {n : ℕ} {X : Type v} [TopologicalSpace X]
    (z : X → Box n) (d : X → ℝ) (hz : Continuous z) (hd : Continuous d)
    (h₀ : ∀ x, wallScale (z x) ≤ d x) (h₁ : ∀ x, d x ≤ 1) :
    Continuous (fun x => wallProject (z x) (d x) (h₀ x) (h₁ x)) := by
  have hne (x : X) : d x ≠ 0 := ((wallScale_pos (z x)).trans_le (h₀ x)).ne'
  apply Continuous.prodMk
  · exact (continuous_const.sub ((continuous_const.sub ((continuous_subtype_val.comp
      continuous_fst).comp hz)).div hd hne)).subtype_mk _
  · apply continuous_pi
    intro i
    have hi : Continuous (fun x => ((z x).2 i).val) :=
      continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp hz))
    exact ((continuous_const.add
      (((continuous_const.mul hi).sub continuous_const).div hd hne)).div_const 2).subtype_mk _

theorem wallProject_congr {n : ℕ} {z : Box n} {d e : ℝ} (h : d = e)
    {hd : wallScale z ≤ d} {hd' : d ≤ 1} {he : wallScale z ≤ e} {he' : e ≤ 1} :
    wallProject z d hd hd' = wallProject z e he he' := by
  subst e
  rfl

theorem wallProject_one {n : ℕ} (z : Box n) :
    wallProject z 1 (wallScale_le_one z) le_rfl = z := by
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - z.1.val) / 1 = z.1.val
    ring
  · funext i
    apply Subtype.ext
    change (1 + (2 * (z.2 i).val - 1) / 1) / 2 = (z.2 i).val
    ring

theorem wallProject_wall {n : ℕ} (z : Box n) :
    wallProject z (wallScale z) le_rfl (wallScale_le_one z) ∈ lower n := by
  have hp := wallScale_pos z
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (wallCoordinates z)
  change wallScale z = wallCoordinates z i at he
  cases i using Fin.cases with
  | zero =>
    left
    apply Subtype.ext
    change 2 - (2 - z.1.val) / wallScale z = 0
    change wallScale z = 1 - z.1.val / 2 at he
    have hh : (2 - z.1.val) / wallScale z = 2 := (div_eq_iff hp.ne').2 (by linarith)
    linarith
  | succ i =>
    right
    refine ⟨i, ?_⟩
    change wallScale z = |2 * (z.2 i).val - 1| at he
    rcases le_total 0 (2 * (z.2 i).val - 1) with hi | hi
    · right
      apply Subtype.ext
      change (1 + (2 * (z.2 i).val - 1) / wallScale z) / 2 = 1
      rw [abs_of_nonneg hi] at he
      rw [← he, div_self hp.ne']
      norm_num
    · left
      apply Subtype.ext
      change (1 + (2 * (z.2 i).val - 1) / wallScale z) / 2 = 0
      rw [abs_of_nonpos hi] at he
      have hh : (2 * (z.2 i).val - 1) / wallScale z = -1 :=
        (div_eq_iff hp.ne').2 (by linarith)
      rw [hh]
      norm_num

noncomputable def wallRetract (n : ℕ) : C(Box n, lower n) :=
  ⟨fun z => ⟨wallProject z (wallScale z) le_rfl (wallScale_le_one z), wallProject_wall z⟩,
    (wallProject_continuous id wallScale continuous_id (wallScale_continuous n)
      (fun _ => le_rfl) wallScale_le_one).subtype_mk _⟩

theorem wallRetract_eq {n : ℕ} (z : lower n) : wallRetract n z.val = z := by
  apply Subtype.ext
  trans wallProject z.val 1 (wallScale_le_one z.val) le_rfl
  · apply wallProject_congr (wallScale_of_lower z)
    all_goals first | exact le_rfl | exact wallScale_le_one _
  · exact wallProject_one z.val

noncomputable def wallTime {n : ℕ} (z : Box n) : unitInterval :=
  ⟨1 - wallScale z, sub_nonneg.mpr (wallScale_le_one z), by linarith [wallScale_pos z]⟩

theorem wallTime_continuous (n : ℕ) : Continuous (@wallTime n) :=
  (continuous_const.sub (wallScale_continuous n)).subtype_mk _

noncomputable def wallMotion (n : ℕ) : C(Box n × ↑unitInterval, Box n) := by
  let d (w : Box n × ↑unitInterval) := wallScale w.1 + min w.2.val (1 - wallScale w.1)
  have hc := (wallScale_continuous n).comp (continuous_fst :
    Continuous (Prod.fst : Box n × ↑unitInterval → Box n))
  have hd : Continuous d := hc.add ((continuous_subtype_val.comp continuous_snd).min
    (continuous_const.sub hc))
  refine ⟨fun w => wallProject w.1 (d w) ?_ ?_,
    wallProject_continuous Prod.fst d continuous_fst hd ?_ ?_⟩
  all_goals try intro w
  all_goals dsimp [d]
  all_goals first
    | exact le_add_of_nonneg_right (le_min w.2.property.1 (sub_nonneg.mpr (wallScale_le_one w.1)))
    | linarith [min_le_right w.2.val (1 - wallScale w.1)]

theorem wallMotion_zero {n : ℕ} (z : Box n) :
    wallMotion n (z, 0) = (wallRetract n z).val := by
  have he : wallScale z + min 0 (1 - wallScale z) = wallScale z := by
    rw [min_eq_left (sub_nonneg.mpr (wallScale_le_one z)), add_zero]
  apply wallProject_congr he
  all_goals first | exact le_rfl | exact wallScale_le_one _ |
    (simp only [he]; first | exact le_rfl | exact wallScale_le_one _)

theorem wallMotion_finish {n : ℕ} (z : Box n) :
    wallMotion n (z, wallTime z) = z := by
  have he : wallScale z + min (1 - wallScale z) (1 - wallScale z) = 1 := by
    rw [min_self]
    ring
  trans wallProject z 1 (wallScale_le_one z) le_rfl
  · apply wallProject_congr he
    all_goals first | exact le_rfl | exact wallScale_le_one _ |
      (simp only [he]; first | exact le_rfl | exact wallScale_le_one _)
  · exact wallProject_one z

theorem liftLower {n : ℕ} {E B : TopCat.{u}} (p : E ⟶ B) (hp : hurewiczFibrations p)
    (a : C(lower n, E)) (b : C(Box n, B)) (h : ∀ z : lower n, p (a z) = b z.val) :
    ∃ c : C(Box n, E), (∀ z : lower n, c z.val = a z) ∧ ∀ z, p (c z) = b z := by
  let Z : TopCat.{u} := TopCat.of (ULift.{u} (Box n))
  let a' : Z ⟶ E := TopCat.ofHom ⟨fun z => a (wallRetract n z.down),
    a.continuous.comp ((wallRetract n).continuous.comp Homeomorph.ulift.continuous)⟩
  let b' : TopCat.of (Z × ↑unitInterval) ⟶ B := TopCat.ofHom
    (b.comp ((wallMotion n).comp (ContinuousMap.prodMk
      ((⟨ULift.down, Homeomorph.ulift.continuous⟩ : C(Z, Box n)).comp ContinuousMap.fst) ContinuousMap.snd)))
  have sq : CommSq a' (cylinderInclusion Z) p b' := ⟨by
    apply TopCat.ext
    intro z
    change p (a (wallRetract n z.down)) = b (wallMotion n (z.down, 0))
    rw [wallMotion_zero]
    exact h _⟩
  haveI := hp Z
  let c : C(Box n, E) := ⟨fun z => sq.lift (ULift.up z, wallTime z), sq.lift.hom.continuous.comp
    (Homeomorph.ulift.symm.continuous.prodMk (wallTime_continuous n))⟩
  refine ⟨c, ?_, ?_⟩
  · intro z
    change sq.lift (ULift.up z.val, wallTime z.val) = a z
    have ht : wallTime z.val = 0 := Subtype.ext (by
      change 1 - wallScale z.val = 0
      rw [wallScale_of_lower z, sub_self])
    rw [ht]
    have he := congrArg (fun k : Z ⟶ E => k (ULift.up z.val)) sq.fac_left
    change sq.lift (ULift.up z.val, 0) = a (wallRetract n z.val) at he
    rw [wallRetract_eq] at he
    exact he
  · intro z
    change p (sq.lift (ULift.up z, wallTime z)) = b z
    have he := congrArg
      (fun k : TopCat.of (Z × ↑unitInterval) ⟶ B => k (ULift.up z, wallTime z)) sq.fac_right
    change p (sq.lift (ULift.up z, wallTime z)) = b (wallMotion n (z, wallTime z)) at he
    rwa [wallMotion_finish] at he

end OMA.Mo212974

namespace OMA.Mo212974

variable {Y : Type v} [TopologicalSpace Y]

def boxZero {n : ℕ} (f : C(Box n, Y)) : C(Cell n, Y) := by
  exact f.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))

def boxOne {n : ℕ} (f : C(Box n, Y)) : C(Cell n, Y) := by
  exact f.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))

def faceToShell (n : ℕ) : C(Face (n + 1), shell n) :=
  ⟨fun x => ⟨cellBox x.val, (boxCell_face (cellBox x.val)).1
    (boxCell_cellBox x.val ▸ x.property)⟩,
    ((cellBox_continuous n).comp continuous_subtype_val).subtype_mk _⟩

def shellToFace (n : ℕ) : C(shell n, Face (n + 1)) :=
  ⟨fun z => ⟨boxCell z.val, (boxCell_face z.val).2 z.property⟩,
    ((boxCell_continuous n).comp continuous_subtype_val).subtype_mk _⟩

def curryInterval {X : Type u} [TopologicalSpace X] (g : C(↑unitInterval × X, Y)) :
    C(X, C(↑unitInterval, Y)) := by
  let f (x : X) : C(↑unitInterval, Y) := g.comp ((ContinuousMap.id _).prodMk
    (ContinuousMap.const _ x))
  exact ⟨f, ContinuousMap.continuous_of_continuous_uncurry f
    (g.continuous.comp (continuous_snd.prodMk continuous_fst))⟩

def evalInterval {X : Type u} [TopologicalSpace X] (g : C(X, C(↑unitInterval, Y))) :
    C(↑unitInterval × X, Y) :=
  ⟨fun z => g z.2 z.1, continuous_eval.comp
    ((g.continuous.comp continuous_snd).prodMk continuous_fst)⟩

noncomputable def extendMotion {n : ℕ} (b : C(Cell n, Y))
    (s : C(↑unitInterval × Face n, Y)) (h : ∀ x : Face n, b x = s (0, x)) :
    C(Box n, Y) := (lowerMap b s h).comp (wallRetract n)

theorem extendMotion_zero {n : ℕ} (b : C(Cell n, Y)) (s : C(↑unitInterval × Face n, Y))
    (h : ∀ x : Face n, b x = s (0, x)) (x : Cell n) :
    extendMotion b s h (0, x) = b x := by
  change lowerMap b s h (wallRetract n (0, x)) = b x
  rw [wallRetract_eq (⟨(0, x), Or.inl rfl⟩ : lower n)]
  exact lowerMap_bottom b s h x

theorem extendMotion_side {n : ℕ} (b : C(Cell n, Y)) (s : C(↑unitInterval × Face n, Y))
    (h : ∀ x : Face n, b x = s (0, x)) (t : unitInterval) (x : Face n) :
    extendMotion b s h (t, x.val) = s (t, x) := by
  change lowerMap b s h (wallRetract n (t, x.val)) = s (t, x)
  rw [wallRetract_eq (⟨(t, x.val), Or.inr x.property⟩ : lower n)]
  exact lowerMap_side b s h t x

theorem liftMotion {n : ℕ} {E B : TopCat.{u}} (p : E ⟶ B) (hp : hurewiczFibrations p)
    (b : C(Cell n, E)) (s : C(↑unitInterval × Face n, E)) (k : C(Box n, B))
    (hb : ∀ x, p (b x) = k (0, x))
    (hs : ∀ t (x : Face n), p (s (t, x)) = k (t, x.val))
    (h : ∀ x : Face n, b x = s (0, x)) :
    ∃ c : C(Box n, E), (∀ x, c (0, x) = b x) ∧
      (∀ t (x : Face n), c (t, x.val) = s (t, x)) ∧ ∀ z, p (c z) = k z := by
  have compat (z : lower n) : p (lowerMap b s h z) = k z.val := by
    obtain ⟨⟨t, x⟩, hz⟩ := z
    rcases hz with ht | hx
    · change t = 0 at ht
      subst t
      rw [lowerMap_bottom]
      exact hb x
    · rw [lowerMap_side b s h t ⟨x, hx⟩]
      exact hs t ⟨x, hx⟩
  obtain ⟨c, hc, hkc⟩ := liftLower p hp (lowerMap b s h) k compat
  exact ⟨c, fun x => (hc ⟨(0, x), Or.inl rfl⟩).trans (lowerMap_bottom b s h x),
    fun t x => (hc ⟨(t, x.val), Or.inr x.property⟩).trans (lowerMap_side b s h t x), hkc⟩

def reverseBox {n : ℕ} (f : C(Box n, Y)) : C(Box n, Y) :=
  f.comp ⟨fun z => (unitInterval.symm z.1, z.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩

def reverseSide {n : ℕ} (f : C(↑unitInterval × Face n, Y)) :
    C(↑unitInterval × Face n, Y) :=
  f.comp ⟨fun z => (unitInterval.symm z.1, z.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩

theorem transport_rel {n : ℕ} (F G : C(Box n, Y)) (γ : C(↑unitInterval, Y))
    (hF : ∀ t (x : Face n), F (t, x.val) = γ t)
    (hG : ∀ t (x : Face n), G (t, x.val) = γ t)
    (h : (boxZero F).HomotopicRel (boxZero G) (Face n)) :
    (boxOne F).HomotopicRel (boxOne G) (Face n) := by
  obtain ⟨H⟩ := h
  let L : C(lower n, C(↑unitInterval, Y)) :=
    lowerMap (curryInterval F) (ContinuousMap.const _ γ) (fun x => by
      ext t
      exact hF t x)
  have hL (x : Face n) : L ⟨(1, x.val), Or.inr x.property⟩ = γ :=
    lowerMap_side _ _ _ _ _
  let S : C(shell n, C(↑unitInterval, Y)) :=
    shellMap L (curryInterval G) (fun x => (hL x).trans (by ext t; exact (hG t x).symm))
  let s : C(↑unitInterval × Face (n + 1), Y) := evalInterval (S.comp (faceToShell n))
  let b : C(Cell (n + 1), Y) :=
    H.toHomotopy.toContinuousMap.comp ⟨cellBox, cellBox_continuous n⟩
  have hS₀ (s' : unitInterval) (x : Cell n) :
      S ⟨(0, x), Or.inl (Or.inl rfl)⟩ s' = F (s', x) := by
    rw [shellMap_lower L _ _ ⟨(0, x), Or.inl rfl⟩]
    rw [lowerMap_bottom]
    rfl
  have hS₁ (s' : unitInterval) (x : Cell n) :
      S ⟨(1, x), Or.inr rfl⟩ s' = G (s', x) := by
    rw [shellMap_top]
    rfl
  have hSs (s' t : unitInterval) (x : Face n) :
      S ⟨(t, x.val), Or.inl (Or.inr x.property)⟩ s' = γ s' := by
    rw [shellMap_lower L _ _ ⟨(t, x.val), Or.inr x.property⟩]
    rw [lowerMap_side]
    rfl
  have hb (z : Face (n + 1)) : b z = s (0, z) := by
    let w := faceToShell n z
    change H (w.val.1, w.val.2) = S w 0
    rcases w with ⟨⟨t, x⟩, (ht | hx) | ht⟩
    · change t = 0 at ht
      subst t
      rw [hS₀]
      exact H.apply_zero x
    · rw [hSs 0 t ⟨x, hx⟩]
      exact (H.prop' t x hx).trans (hF 0 ⟨x, hx⟩)
    · change t = 1 at ht
      subst t
      rw [hS₁]
      exact H.apply_one x
  let K := extendMotion b s hb
  have he (z : shell n) : K (1, boxCell z.val) = S z 1 := by
    change extendMotion b s hb (1, (shellToFace n z).val) = S z 1
    rw [extendMotion_side b s hb 1 (shellToFace n z)]
    change S (faceToShell n (shellToFace n z)) 1 = S z 1
    rw [show faceToShell n (shellToFace n z) = z from Subtype.ext (cellBox_boxCell z.val)]
  refine ⟨⟨⟨K.comp ((ContinuousMap.const _ 1).prodMk ⟨boxCell, boxCell_continuous n⟩),
    ?_, ?_⟩, ?_⟩⟩
  · intro x
    exact (he ⟨(0, x), Or.inl (Or.inl rfl)⟩).trans (hS₀ 1 x)
  · intro x
    exact (he ⟨(1, x), Or.inr rfl⟩).trans (hS₁ 1 x)
  · intro t x hx
    exact ((he ⟨(t, x), Or.inl (Or.inr hx)⟩).trans (hSs 1 t ⟨x, hx⟩)).trans
      (hF 1 ⟨x, hx⟩).symm

def imageLoop {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X}
    (f : C(X, Y)) (a : GenLoop (Fin n) X x) : GenLoop (Fin n) Y (f x) :=
  ⟨f.comp a.val, fun z hz => congrArg f (a.property z hz)⟩

theorem map_rel {n : ℕ} {X : Type u} [TopologicalSpace X] {a b : C(Cell n, X)}
    (f : C(X, Y)) (h : a.HomotopicRel b (Face n)) :
    (f.comp a).HomotopicRel (f.comp b) (Face n) := by
  obtain ⟨K⟩ := h
  exact ⟨⟨⟨f.comp K.toHomotopy.toContinuousMap,
    fun x => congrArg f (K.apply_zero x), fun x => congrArg f (K.apply_one x)⟩,
    fun t x hx => congrArg f (K.prop' t x hx)⟩⟩

def loopCondition {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (x : X) : Prop :=
  (∀ a b : GenLoop (Fin n) X x,
    GenLoop.Homotopic (imageLoop f.hom a) (imageLoop f.hom b) → GenLoop.Homotopic a b) ∧
  ∀ b : GenLoop (Fin n) Y (f x), ∃ a : GenLoop (Fin n) X x,
    GenLoop.Homotopic (imageLoop f.hom a) b

theorem weak_loopCondition {X Y : TopCat.{u}} {f : X ⟶ Y}
    (h : weakHomotopyEquivalences f) {n : ℕ} (hn : 0 < n) (x : X) :
    loopCondition f n x := ⟨fun a b => ((h.2.2 n x hn).1 a b).mp, (h.2.2 n x hn).2⟩

theorem weak_of_loopCondition {X Y : TopCat.{u}} {f : X ⟶ Y}
    (h₁ : ∀ x y, Joined (f x) (f y) ↔ Joined x y) (h₂ : ∀ y, ∃ x, Joined (f x) y)
    (h₃ : ∀ n, 0 < n → ∀ x, loopCondition f n x) : weakHomotopyEquivalences f :=
  ⟨h₁, h₂, fun n x hn => ⟨fun a b => ⟨(h₃ n hn x).1 a b, map_rel f.hom⟩, (h₃ n hn x).2⟩⟩

theorem pathTransport {n : ℕ} {X : Type u} [TopologicalSpace X] {x y : X}
    (γ : C(↑unitInterval, X)) (hx : γ 0 = x) (hy : γ 1 = y)
    (a : GenLoop (Fin n) X x) :
    ∃ (F : C(Box n, X)) (a' : GenLoop (Fin n) X y),
      boxZero F = a.val ∧ boxOne F = a'.val ∧ ∀ t (z : Face n), F (t, z.val) = γ t := by
  let s : C(↑unitInterval × Face n, X) := γ.comp ContinuousMap.fst
  have h : ∀ z : Face n, a.val z = s (0, z) := fun z => (a.property z z.property).trans hx.symm
  let F := extendMotion a.val s h
  exact ⟨F, ⟨boxOne F, fun z hz => (extendMotion_side a.val s h 1 ⟨z, hz⟩).trans hy⟩,
    DFunLike.ext _ _ (extendMotion_zero a.val s h), rfl, extendMotion_side a.val s h⟩

theorem loopCondition_alongPath {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} {x y : X}
    (p : Path x y) (h : loopCondition f n x) : loopCondition f n y := by
  let γ := p.toContinuousMap
  let γ' := p.symm.toContinuousMap
  constructor
  · intro a b hab
    obtain ⟨A, a', ha₀, ha₁, ha⟩ := pathTransport γ' p.symm.source p.symm.target a
    obtain ⟨B, b', hb₀, hb₁, hb⟩ := pathTransport γ' p.symm.source p.symm.target b
    have him : GenLoop.Homotopic (imageLoop f.hom a') (imageLoop f.hom b') := by
      have hh := transport_rel (f.hom.comp A) (f.hom.comp B) (f.hom.comp γ')
        (fun t z => congrArg f.hom (ha t z)) (fun t z => congrArg f.hom (hb t z)) (by
          change (f.hom.comp (boxZero A)).HomotopicRel (f.hom.comp (boxZero B)) (Face n)
          rw [ha₀, hb₀]
          exact hab)
      change (f.hom.comp (boxOne A)).HomotopicRel (f.hom.comp (boxOne B)) (Face n) at hh
      rw [ha₁, hb₁] at hh
      exact hh
    have hh := transport_rel (reverseBox A) (reverseBox B) γ
      (fun t z => by
        change A (unitInterval.symm t, z.val) = γ t
        simpa [γ, γ'] using ha (unitInterval.symm t) z)
      (fun t z => by
        change B (unitInterval.symm t, z.val) = γ t
        simpa [γ, γ'] using hb (unitInterval.symm t) z) (by
          have e₁ : boxZero (reverseBox A) = boxOne A := by
            ext z
            change A (unitInterval.symm 0, z) = A (1, z)
            rw [unitInterval.symm_zero]
          have e₂ : boxZero (reverseBox B) = boxOne B := by
            ext z
            change B (unitInterval.symm 0, z) = B (1, z)
            rw [unitInterval.symm_zero]
          rw [e₁, e₂, ha₁, hb₁]
          exact h.1 a' b' him)
    have e₁ : boxOne (reverseBox A) = boxZero A := by
      ext z
      change A (unitInterval.symm 1, z) = A (0, z)
      rw [unitInterval.symm_one]
    have e₂ : boxOne (reverseBox B) = boxZero B := by
      ext z
      change B (unitInterval.symm 1, z) = B (0, z)
      rw [unitInterval.symm_one]
    rw [e₁, e₂, ha₀, hb₀] at hh
    exact hh
  · intro b
    obtain ⟨B, b', hb₀, hb₁, hb⟩ := pathTransport (f.hom.comp γ')
      (congrArg f.hom p.symm.source) (congrArg f.hom p.symm.target) b
    obtain ⟨a', ha'⟩ := h.2 b'
    obtain ⟨A, a, ha₀, ha₁, ha⟩ := pathTransport γ p.source p.target a'
    refine ⟨a, ?_⟩
    have hb' (t : unitInterval) (z : Face n) :
        reverseBox B (t, z.val) = (f.hom.comp γ) t := by
      change B (unitInterval.symm t, z.val) = f (γ t)
      simpa [γ, γ'] using hb (unitInterval.symm t) z
    have hbZ : boxZero (reverseBox B) = boxOne B := by
      ext z
      change B (unitInterval.symm 0, z) = B (1, z)
      rw [unitInterval.symm_zero]
    have hbO : boxOne (reverseBox B) = boxZero B := by
      ext z
      change B (unitInterval.symm 1, z) = B (0, z)
      rw [unitInterval.symm_one]
    have hh := transport_rel (f.hom.comp A) (reverseBox B) (f.hom.comp γ)
      (fun t z => congrArg f.hom (ha t z)) hb' (by
        change (f.hom.comp (boxZero A)).HomotopicRel (boxZero (reverseBox B)) (Face n)
        rw [ha₀, hbZ, hb₁]
        exact ha')
    change (f.hom.comp (boxOne A)).HomotopicRel (boxOne (reverseBox B)) (Face n) at hh
    rw [ha₁, hbO, hb₀] at hh
    exact hh

end OMA.Mo212974

namespace OMA.Mo212974

theorem weakComp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : weakHomotopyEquivalences f) (hg : weakHomotopyEquivalences g) :
    weakHomotopyEquivalences (f ≫ g) := by
  apply weak_of_loopCondition
  · intro x x'
    exact (hg.1 (f x) (f x')).trans (hf.1 x x')
  · intro z
    obtain ⟨y, hy⟩ := hg.2.1 z
    obtain ⟨x, hx⟩ := hf.2.1 y
    exact ⟨x, (hx.map g.hom.continuous).trans hy⟩
  · intro n hn x
    have Hf := weak_loopCondition hf hn x
    have Hg := weak_loopCondition hg hn (f x)
    constructor
    · intro a b h
      exact Hf.1 a b (Hg.1 (imageLoop f.hom a) (imageLoop f.hom b) h)
    · intro c
      obtain ⟨b, hb⟩ := Hg.2 c
      obtain ⟨a, ha⟩ := Hf.2 b
      exact ⟨a, (map_rel g.hom ha).trans hb⟩

theorem weakOfPostcomp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : weakHomotopyEquivalences g) (hfg : weakHomotopyEquivalences (f ≫ g)) :
    weakHomotopyEquivalences f := by
  apply weak_of_loopCondition
  · intro x x'
    exact (hg.1 (f x) (f x')).symm.trans (hfg.1 x x')
  · intro y
    obtain ⟨x, hx⟩ := hfg.2.1 (g y)
    exact ⟨x, (hg.1 (f x) y).mp hx⟩
  · intro n hn x
    have Hfg := weak_loopCondition hfg hn x
    have Hg := weak_loopCondition hg hn (f x)
    constructor
    · intro a b h
      exact Hfg.1 a b (map_rel g.hom h)
    · intro b
      obtain ⟨a, ha⟩ := Hfg.2 (imageLoop g.hom b)
      exact ⟨a, Hg.1 (imageLoop f.hom a) b ha⟩

theorem weakOfPrecomp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : weakHomotopyEquivalences f) (hfg : weakHomotopyEquivalences (f ≫ g)) :
    weakHomotopyEquivalences g := by
  apply weak_of_loopCondition
  · intro y y'
    refine ⟨?_, fun h => h.map g.hom.continuous⟩
    intro hy
    obtain ⟨x, hx⟩ := hf.2.1 y
    obtain ⟨x', hx'⟩ := hf.2.1 y'
    have h : Joined (g (f x)) (g (f x')) :=
      (hx.map g.hom.continuous).trans (hy.trans (hx'.map g.hom.continuous).symm)
    exact hx.symm.trans (((hf.1 x x').mpr ((hfg.1 x x').mp h)).trans hx')
  · intro z
    obtain ⟨x, hx⟩ := hfg.2.1 z
    exact ⟨f x, hx⟩
  · intro n hn y
    obtain ⟨x, ⟨p⟩⟩ := hf.2.1 y
    apply loopCondition_alongPath g p
    have Hf := weak_loopCondition hf hn x
    have Hfg := weak_loopCondition hfg hn x
    constructor
    · intro a b h
      obtain ⟨a', ha⟩ := Hf.2 a
      obtain ⟨b', hb⟩ := Hf.2 b
      have hh := Hfg.1 a' b' ((map_rel g.hom ha).trans (h.trans (map_rel g.hom hb).symm))
      exact ha.symm.trans ((map_rel f.hom hh).trans hb)
    · intro b
      obtain ⟨a, ha⟩ := Hfg.2 b
      exact ⟨imageLoop f.hom a, ha⟩

instance : weakHomotopyEquivalences.{u}.HasTwoOutOfThreeProperty where
  comp_mem := weakComp
  of_precomp := weakOfPrecomp
  of_postcomp := weakOfPostcomp

theorem weakRetract {X Y Z W : TopCat.{u}} {f : X ⟶ Y} {g : Z ⟶ W}
    (R : RetractArrow f g) (hg : weakHomotopyEquivalences g) :
    weakHomotopyEquivalences f := by
  have hi (x : X) : g (R.i.left x) = R.i.right (f x) :=
    congrArg (fun k : X ⟶ W => k x) R.i.w
  have hr (z : Z) : f (R.r.left z) = R.r.right (g z) :=
    congrArg (fun k : Z ⟶ Y => k z) R.r.w
  have hl (x : X) : R.r.left (R.i.left x) = x :=
    congrArg (fun k => k.left x) R.retract
  have hh (y : Y) : R.r.right (R.i.right y) = y :=
    congrArg (fun k => k.right y) R.retract
  apply weak_of_loopCondition
  · intro x y
    refine ⟨?_, fun h => h.map f.hom.continuous⟩
    intro h
    have h' := h.map R.i.right.hom.continuous
    rw [← hi, ← hi] at h'
    have h'' := ((hg.1 _ _).mp h').map R.r.left.hom.continuous
    simpa only [hl] using h''
  · intro y
    obtain ⟨z, hz⟩ := hg.2.1 (R.i.right y)
    refine ⟨R.r.left z, ?_⟩
    rw [hr, ← hh y]
    exact hz.map R.r.right.hom.continuous
  · intro n hn x
    have Hg := weak_loopCondition hg hn (R.i.left x)
    constructor
    · intro a b h
      have ei (z : C(Cell n, X)) :
          g.hom.comp (R.i.left.hom.comp z) = R.i.right.hom.comp (f.hom.comp z) :=
        DFunLike.ext _ _ (fun t => hi (z t))
      have h' := map_rel R.i.right.hom h
      change (R.i.right.hom.comp (f.hom.comp a.val)).HomotopicRel
        (R.i.right.hom.comp (f.hom.comp b.val)) (Face n) at h'
      rw [← ei, ← ei] at h'
      have h'' := map_rel R.r.left.hom (Hg.1 (imageLoop R.i.left.hom a)
        (imageLoop R.i.left.hom b) h')
      have el (z : C(Cell n, X)) :
          R.r.left.hom.comp (R.i.left.hom.comp z) = z :=
        DFunLike.ext _ _ (fun t => hl (z t))
      change (R.r.left.hom.comp (R.i.left.hom.comp a.val)).HomotopicRel
        (R.r.left.hom.comp (R.i.left.hom.comp b.val)) (Face n) at h''
      rwa [el, el] at h''
    · intro b
      let c : GenLoop (Fin n) W (g (R.i.left x)) :=
        ⟨R.i.right.hom.comp b.val, fun t ht =>
          (congrArg R.i.right.hom (b.property t ht)).trans (hi x).symm⟩
      obtain ⟨a, ha⟩ := Hg.2 c
      let a' : GenLoop (Fin n) X x :=
        ⟨R.r.left.hom.comp a.val, fun t ht =>
          (congrArg R.r.left.hom (a.property t ht)).trans (hl x)⟩
      refine ⟨a', ?_⟩
      have e₁ : R.r.right.hom.comp (g.hom.comp a.val) = f.hom.comp a'.val :=
        DFunLike.ext _ _ (fun t => (hr (a.val t)).symm)
      have e₂ : R.r.right.hom.comp c.val = b.val := DFunLike.ext _ _ (fun t => hh (b.val t))
      have H := map_rel R.r.right.hom ha
      change (R.r.right.hom.comp (g.hom.comp a.val)).HomotopicRel
        (R.r.right.hom.comp c.val) (Face n) at H
      change (f.hom.comp a'.val).HomotopicRel b.val (Face n)
      rwa [e₁, e₂] at H

instance : weakHomotopyEquivalences.{u}.IsStableUnderRetracts := ⟨weakRetract⟩

end OMA.Mo212974

namespace OMA.Mo212974

def boxAsCell (n : ℕ) : C(Box n, Cell (n + 1)) := ⟨boxCell, boxCell_continuous n⟩
def cellAsBox (n : ℕ) : C(Cell (n + 1), Box n) := ⟨cellBox, cellBox_continuous n⟩

theorem faceShell_face {n : ℕ} (x : Face (n + 1)) :
    shellToFace n (faceToShell n x) = x :=
  Subtype.ext (boxCell_cellBox x.val)

theorem shellFace_shell {n : ℕ} (z : shell n) :
    faceToShell n (shellToFace n z) = z :=
  Subtype.ext (cellBox_boxCell z.val)

def shellLower (n : ℕ) : C(lower n, shell n) :=
  ⟨fun z => ⟨z.val, Or.inl z.property⟩, continuous_subtype_val.subtype_mk _⟩

def shellTop (n : ℕ) : C(Cell n, shell n) :=
  ⟨fun x => ⟨(1, x), Or.inr rfl⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩

def sideLower (n : ℕ) : C(↑unitInterval × Face n, lower n) :=
  ⟨fun z => ⟨(z.1, z.2.val), Or.inr z.2.property⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable def intervalMul : C(↑unitInterval × ↑unitInterval, ↑unitInterval) :=
  ⟨fun z => ⟨z.1.val * z.2.val, unitInterval.mul_mem z.1.property z.2.property⟩,
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable def contractCell (n : ℕ) : C(Box n, Cell n) :=
  ⟨fun z i => intervalMul (unitInterval.symm z.1, z.2 i),
    continuous_pi fun i => intervalMul.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd))⟩

theorem contractCell_zero {n : ℕ} (x : Cell n) : contractCell n (0, x) = x := by
  funext i
  apply Subtype.ext
  change (unitInterval.symm 0).val * (x i).val = (x i).val
  rw [unitInterval.symm_zero]
  exact one_mul _

theorem contractCell_one {n : ℕ} (x : Cell n) : contractCell n (1, x) = fun _ => 0 := by
  funext i
  apply Subtype.ext
  change (unitInterval.symm 1).val * (x i).val = 0
  rw [unitInterval.symm_one]
  exact zero_mul _

noncomputable def contractLower (n : ℕ) : C(↑unitInterval × lower n, lower n) :=
  (wallRetract n).comp
    ⟨fun z => (intervalMul (unitInterval.symm z.1, z.2.val.1),
      contractCell n (z.1, z.2.val.2)),
      (intervalMul.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      ((contractCell n).continuous.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))⟩

def lowerOrigin (n : ℕ) : lower n := ⟨(0, fun _ => 0), Or.inl rfl⟩

theorem contractLower_zero {n : ℕ} (z : lower n) : contractLower n (0, z) = z := by
  change wallRetract n (intervalMul (unitInterval.symm 0, z.val.1),
    contractCell n (0, z.val.2)) = z
  rw [contractCell_zero, unitInterval.symm_zero]
  have e : intervalMul (1, z.val.1) = z.val.1 := Subtype.ext (one_mul _)
  rw [e]
  exact wallRetract_eq z

theorem contractLower_one {n : ℕ} (z : lower n) :
    contractLower n (1, z) = lowerOrigin n := by
  change wallRetract n (intervalMul (unitInterval.symm 1, z.val.1),
    contractCell n (1, z.val.2)) = lowerOrigin n
  rw [contractCell_one, unitInterval.symm_one]
  have e : intervalMul (0, z.val.1) = 0 := Subtype.ext (zero_mul _)
  rw [e]
  exact wallRetract_eq (lowerOrigin n)

noncomputable def normalizeShell {Y : Type v} [TopologicalSpace Y] {n : ℕ}
    (a : C(shell n, Y)) : C(↑unitInterval × shell n, Y) := by
  let L : C(lower n, C(↑unitInterval, Y)) :=
    curryInterval ((a.comp (shellLower n)).comp (contractLower n))
  let s : C(↑unitInterval × Face n, Y) :=
    evalInterval (L.comp ⟨fun x => ⟨(1, x.val), Or.inr x.property⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩)
  let T := a.comp (shellTop n)
  have h (x : Face n) : T x = s (0, x) := by
    change a ⟨(1, x.val), Or.inr rfl⟩ =
      a (shellLower n (contractLower n (0, ⟨(1, x.val), Or.inr x.property⟩)))
    rw [contractLower_zero]
    rfl
  let b := extendMotion T s h
  exact evalInterval (shellMap L (curryInterval b) (fun x => by
    ext t
    exact (extendMotion_side T s h t x).symm))

theorem normalizeShell_lower {Y : Type v} [TopologicalSpace Y] {n : ℕ}
    (a : C(shell n, Y)) (t : unitInterval) (z : lower n) :
    normalizeShell a (t, shellLower n z) = a (shellLower n (contractLower n (t, z))) := by
  change normalizeShell a (t, (⟨z.val, Or.inl z.property⟩ : shell n)) =
    a (shellLower n (contractLower n (t, z)))
  unfold normalizeShell
  simp only [evalInterval, ContinuousMap.coe_mk]
  rw [shellMap_lower _ _ _ z]
  rfl

theorem normalizeShell_zero {Y : Type v} [TopologicalSpace Y] {n : ℕ}
    (a : C(shell n, Y)) (z : shell n) : normalizeShell a (0, z) = a z := by
  obtain ⟨⟨t, x⟩, hz⟩ := z
  rcases hz with h | ht
  · have he := normalizeShell_lower a 0 (⟨(t, x), h⟩ : lower n)
    rw [contractLower_zero] at he
    exact he
  · change t = 1 at ht
    subst t
    unfold normalizeShell
    simp only [evalInterval, ContinuousMap.coe_mk]
    rw [shellMap_top]
    apply extendMotion_zero
    intro y
    change a ⟨(1, y.val), Or.inr rfl⟩ =
      a (shellLower n (contractLower n (0, ⟨(1, y.val), Or.inr y.property⟩)))
    rw [contractLower_zero]
    rfl

theorem shellExtends {E B : TopCat.{u}} (p : E ⟶ B) (hp : weakHomotopyEquivalences p)
    {n : ℕ} (a : C(shell n, E)) (b : C(Box n, B)) (h : ∀ z : shell n, p (a z) = b z.val) :
    ∃ c : C(Box n, E), ∀ z : shell n, c z.val = a z := by
  by_cases hn : 0 < n
  · let A := normalizeShell a
    let a₁ : C(shell n, E) := A.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
    let S : C(↑unitInterval × Face (n + 1), E) :=
      A.comp (ContinuousMap.fst.prodMk ((faceToShell n).comp ContinuousMap.snd))
    let k := b.comp (cellAsBox n)
    have hS (x : Face (n + 1)) : k x = (p.hom.comp S) (0, x) := by
      change b (cellBox x.val) = p (A (0, faceToShell n x))
      rw [normalizeShell_zero]
      exact (h (faceToShell n x)).symm
    let B₁ := extendMotion k (p.hom.comp S) hS
    let b₁ : C(Box n, B) := (boxOne B₁).comp (boxAsCell n)
    have hb (z : shell n) : b₁ z.val = p (a₁ z) := by
      change B₁ (1, (shellToFace n z).val) = p (A (1, z))
      have he := extendMotion_side k (p.hom.comp S) hS 1 (shellToFace n z)
      change B₁ (1, (shellToFace n z).val) = p (A (1, faceToShell n (shellToFace n z))) at he
      rwa [shellFace_shell] at he
    let e := a (shellLower n (lowerOrigin n))
    have ha (z : lower n) : a₁ (shellLower n z) = e := by
      change normalizeShell a (1, shellLower n z) = e
      rw [normalizeShell_lower, contractLower_one]
    let l : GenLoop (Fin n) E e :=
      ⟨a₁.comp (shellTop n), fun x hx => ha ⟨(1, x), Or.inr hx⟩⟩
    have H : GenLoop.Homotopic (imageLoop p.hom (GenLoop.const (N := Fin n) (x := e)))
        (imageLoop p.hom l) := by
      refine ⟨⟨⟨b₁, ?_, ?_⟩, ?_⟩⟩
      · intro x
        exact (hb (shellLower n ⟨(0, x), Or.inl rfl⟩)).trans
          (congrArg p.hom (ha ⟨(0, x), Or.inl rfl⟩))
      · intro x
        exact hb (shellTop n x)
      · intro t x hx
        exact (hb (shellLower n ⟨(t, x), Or.inr hx⟩)).trans
          (congrArg p.hom (ha ⟨(t, x), Or.inr hx⟩))
    obtain ⟨G⟩ := (weak_loopCondition hp hn e).1 GenLoop.const l H
    let g : C(Cell (n + 1), E) := G.toHomotopy.toContinuousMap.comp (cellAsBox n)
    have hg (x : Face (n + 1)) : g x = reverseSide S (0, x) := by
      let z := faceToShell n x
      change G (z.val.1, z.val.2) = A (unitInterval.symm 0, z)
      rw [unitInterval.symm_zero]
      change G (z.val.1, z.val.2) = a₁ z
      rcases z with ⟨⟨t, y⟩, (ht | hy) | ht⟩
      · change t = 0 at ht
        subst t
        exact (G.apply_zero y).trans (ha ⟨(0, y), Or.inl rfl⟩).symm
      · exact (G.prop' t y hy).trans (ha ⟨(t, y), Or.inr hy⟩).symm
      · change t = 1 at ht
        subst t
        exact G.apply_one y
    let c := extendMotion g (reverseSide S) hg
    refine ⟨(boxOne c).comp (boxAsCell n), fun z => ?_⟩
    change c (1, (shellToFace n z).val) = a z
    have he := extendMotion_side g (reverseSide S) hg 1 (shellToFace n z)
    change c (1, (shellToFace n z).val) =
      A (unitInterval.symm 1, faceToShell n (shellToFace n z)) at he
    rw [unitInterval.symm_one, shellFace_shell, normalizeShell_zero] at he
    exact he
  · have hn' : n = 0 := by omega
    subst n
    let x : Cell 0 := fun _ => 0
    let a₀ := a (shellLower 0 ⟨(0, x), Or.inl rfl⟩)
    let a₁ := a (shellTop 0 x)
    have hj : Joined (p a₀) (p a₁) := ⟨⟨b.comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ x)),
        (h (shellLower 0 ⟨(0, x), Or.inl rfl⟩)).symm, (h (shellTop 0 x)).symm⟩⟩
    obtain ⟨γ⟩ := (hp.1 _ _).mp hj
    refine ⟨γ.toContinuousMap.comp ContinuousMap.fst, ?_⟩
    rintro ⟨⟨t, y⟩, (ht | ⟨i, hi⟩) | ht⟩
    · change t = 0 at ht
      subst t
      have hy : y = x := funext fun i => Fin.elim0 i
      subst y
      exact γ.source
    · exact Fin.elim0 i
    · change t = 1 at ht
      subst t
      have hy : y = x := funext fun i => Fin.elim0 i
      subst y
      exact γ.target

def boundaryLifting {E B : TopCat.{u}} (p : E ⟶ B) : Prop :=
  ∀ (n : ℕ) (a : C(Face n, E)) (b : C(Cell n, B)), (∀ z : Face n, p (a z) = b z.val) →
    ∃ c : C(Cell n, E), (∀ z : Face n, c z.val = a z) ∧ ∀ z, p (c z) = b z

theorem hurewiczBoundary {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : hurewiczFibrations p) (hw : weakHomotopyEquivalences p) : boundaryLifting p := by
  intro n a b h
  cases n with
  | zero =>
    let z : Cell 0 := fun _ => 0
    obtain ⟨x, ⟨γ⟩⟩ := hw.2.1 (b z)
    let a₀ : C(Cell 0, E) := ContinuousMap.const _ x
    let s : C(↑unitInterval × Face 0, E) := ContinuousMap.const _ x
    let k : C(Box 0, B) := γ.toContinuousMap.comp ContinuousMap.fst
    obtain ⟨c, _, _, hc⟩ := liftMotion p hp a₀ s k
      (fun _ => γ.source.symm) (fun _ ⟨_, j, _⟩ => Fin.elim0 j) (fun _ => rfl)
    exact ⟨boxOne c, (fun ⟨_, j, _⟩ => Fin.elim0 j),
      fun y => (hc (1, y)).trans (γ.target.trans (congrArg b (funext fun i => Fin.elim0 i)))⟩
  | succ n =>
    have h' (z : shell n) :
        p ((a.comp (shellToFace n)) z) = (b.comp (boxAsCell n)) z.val :=
      h (shellToFace n z)
    obtain ⟨c', hc'⟩ := shellExtends p hw _ _ h'
    let c := c'.comp (cellAsBox n)
    have hc (z : Face (n + 1)) : c z.val = a z := by
      exact (hc' (faceToShell n z)).trans (congrArg a (faceShell_face z))
    let s : C(↑unitInterval × Face (n + 1), E) :=
      c.comp ((contractCell (n + 1)).comp (ContinuousMap.fst.prodMk
        ⟨fun z => z.2.val, continuous_subtype_val.comp continuous_snd⟩))
    have hs₀ (z : Face (n + 1)) : s (0, z) = a z := by
      change c (contractCell (n + 1) (0, z.val)) = a z
      rw [contractCell_zero]
      exact hc z
    let x := c (fun _ => 0)
    have hs₁ (z : Face (n + 1)) : s (1, z) = x := by
      change c (contractCell (n + 1) (1, z.val)) = x
      rw [contractCell_one]
    have h₀ (z : Face (n + 1)) : b z.val = (p.hom.comp s) (0, z) := by
      change b z.val = p (s (0, z))
      rw [hs₀, h]
    let K := extendMotion b (p.hom.comp s) h₀
    let l : GenLoop (Fin (n + 1)) B (p x) :=
      ⟨boxOne K, fun y hy => (extendMotion_side b (p.hom.comp s) h₀ 1 ⟨y, hy⟩).trans
        (congrArg p.hom (hs₁ ⟨y, hy⟩))⟩
    obtain ⟨m, ⟨H⟩⟩ := (weak_loopCondition hw (Nat.zero_lt_succ n) x).2 l
    let t : C(↑unitInterval × Face (n + 1), E) := ContinuousMap.const _ x
    obtain ⟨D, _, hd, hd'⟩ := liftMotion p hp m.val t H.toHomotopy.toContinuousMap
      (fun y => (H.apply_zero y).symm)
      (fun r y => ((H.prop' r y.val y.property).trans (congrArg p.hom (m.property y y.property))).symm)
      (fun y => m.property y y.property)
    have hd₀ (y : Cell (n + 1)) : p (D (1, y)) = reverseBox K (0, y) := by
      change p (D (1, y)) = K (unitInterval.symm 0, y)
      rw [unitInterval.symm_zero]
      exact (hd' (1, y)).trans (H.apply_one y)
    have hd₁ (r : unitInterval) (y : Face (n + 1)) :
        p (reverseSide s (r, y)) = reverseBox K (r, y.val) :=
      (extendMotion_side b (p.hom.comp s) h₀ _ y).symm
    have hd₂ (y : Face (n + 1)) : boxOne D y = reverseSide s (0, y) := by
      change D (1, y.val) = s (unitInterval.symm 0, y)
      rw [unitInterval.symm_zero, hs₁]
      exact hd 1 y
    obtain ⟨L, _, hls, hlp⟩ := liftMotion p hp (boxOne D) (reverseSide s) (reverseBox K) hd₀ hd₁ hd₂
    refine ⟨boxOne L, ?_, ?_⟩
    · intro z
      refine (hls 1 z).trans ?_
      change s (unitInterval.symm 1, z) = a z
      rw [unitInterval.symm_one, hs₀]
    · intro z
      refine (hlp (1, z)).trans ?_
      change K (unitInterval.symm 1, z) = b z
      rw [unitInterval.symm_one]
      exact extendMotion_zero b (p.hom.comp s) h₀ z

theorem boundaryWeak {E B : TopCat.{u}} {p : E ⟶ B} (hp : boundaryLifting p) :
    weakHomotopyEquivalences p := by
  have shellLift {n : ℕ} (a : C(shell n, E)) (b : C(Box n, B))
      (h : ∀ z : shell n, p (a z) = b z.val) :
      ∃ c : C(Box n, E), (∀ z : shell n, c z.val = a z) ∧ ∀ z, p (c z) = b z := by
    obtain ⟨c, hc, hp'⟩ := hp (n + 1) (a.comp (faceToShell n)) (b.comp (cellAsBox n))
      (fun z => h (faceToShell n z))
    refine ⟨c.comp (boxAsCell n), ?_, ?_⟩
    · intro z
      exact (hc (shellToFace n z)).trans (congrArg a (shellFace_shell z))
    · intro z
      exact (hp' (boxCell z)).trans (congrArg b (cellBox_boxCell z))
  apply weak_of_loopCondition
  · intro x y
    refine ⟨?_, fun h => h.map p.hom.continuous⟩
    rintro ⟨γ⟩
    let z : Cell 0 := fun _ => 0
    let a₀ : C(Cell 0, E) := ContinuousMap.const _ x
    let a₁ : C(Cell 0, E) := ContinuousMap.const _ y
    let s : C(↑unitInterval × Face 0, E) := ContinuousMap.const _ x
    let l := lowerMap a₀ s (fun _ => rfl)
    have hl (x : Face 0) : l ⟨(1, x.val), Or.inr x.property⟩ = a₁ x := by
      obtain ⟨_, j, _⟩ := x
      exact Fin.elim0 j
    let a := shellMap l a₁ hl
    let b : C(Box 0, B) := γ.toContinuousMap.comp ContinuousMap.fst
    have he (z : shell 0) : p (a z) = b z.val := by
      rcases z with ⟨⟨t,w⟩, (ht | ⟨j, hj⟩) | ht⟩
      · change t = 0 at ht
        subst t
        rw [shellMap_lower l a₁ hl ⟨(0, w), Or.inl rfl⟩]
        change p (lowerMap a₀ s (fun _ => rfl) ⟨(0, w), Or.inl rfl⟩) = b (0, w)
        rw [lowerMap_bottom a₀ s (fun _ => rfl) w]
        exact γ.source.symm
      · exact Fin.elim0 j
      · change t = 1 at ht
        subst t
        rw [shellMap_top]
        exact γ.target.symm
    obtain ⟨c, hc, _⟩ := shellLift a b he
    exact ⟨⟨c.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ z)),
      (hc ⟨(0, z), Or.inl (Or.inl rfl)⟩).trans
        ((shellMap_lower l a₁ hl ⟨(0, z), Or.inl rfl⟩).trans (lowerMap_bottom _ _ _ _)),
      (hc ⟨(1, z), Or.inr rfl⟩).trans (shellMap_top _ _ _ _)⟩⟩
  · intro y
    letI : IsEmpty (Face 0) := ⟨fun z => by
      obtain ⟨j, _⟩ := z.property
      exact Fin.elim0 j⟩
    let a : C(Face 0, E) := ⟨isEmptyElim, continuous_of_discreteTopology⟩
    obtain ⟨c, _, hc⟩ := hp 0 a (ContinuousMap.const _ y) (fun ⟨_, j, _⟩ => Fin.elim0 j)
    exact ⟨c (fun _ => 0), (hc (fun _ => 0)).symm ▸ Joined.refl y⟩
  · intro n hn x
    constructor
    · intro a b h
      obtain ⟨H⟩ := h
      let s : C(↑unitInterval × Face n, E) := ContinuousMap.const _ x
      let t := lowerMap a.val s (fun z => a.property z z.property)
      have ht (z : Face n) : t ⟨(1, z.val), Or.inr z.property⟩ = b.val z :=
        (lowerMap_side _ _ _ _ _).trans (b.property z z.property).symm
      let k := shellMap t b.val ht
      have he (z : shell n) : p (k z) = H z.val := by
        rcases z with ⟨⟨r,y⟩, (hr | hy) | hr⟩
        · change r = 0 at hr
          subst r
          rw [shellMap_lower t b.val ht ⟨(0, y), Or.inl rfl⟩]
          change p (lowerMap a.val s (fun z => a.property z z.property) ⟨(0, y), Or.inl rfl⟩) = H (0, y)
          rw [lowerMap_bottom a.val s (fun z => a.property z z.property) y]
          exact (H.apply_zero y).symm
        · rw [shellMap_lower t b.val ht ⟨(r, y), Or.inr hy⟩]
          change p (lowerMap a.val s (fun z => a.property z z.property) ⟨(r, y), Or.inr hy⟩) = H (r, y)
          rw [lowerMap_side a.val s (fun z => a.property z z.property) r ⟨y, hy⟩]
          exact ((H.prop' r y hy).trans (congrArg p.hom (a.property y hy))).symm
        · change r = 1 at hr
          subst r
          rw [shellMap_top]
          exact (H.apply_one y).symm
      obtain ⟨c, hc, _⟩ := shellLift k H.toHomotopy.toContinuousMap he
      exact ⟨⟨⟨c,
        fun y => (hc ⟨(0, y), Or.inl (Or.inl rfl)⟩).trans
          ((shellMap_lower t b.val ht ⟨(0, y), Or.inl rfl⟩).trans (lowerMap_bottom _ _ _ _)),
        fun y => (hc ⟨(1, y), Or.inr rfl⟩).trans (shellMap_top _ _ _ _)⟩,
        fun r y hy => ((hc ⟨(r, y), Or.inl (Or.inr hy)⟩).trans
          ((shellMap_lower t b.val ht ⟨(r, y), Or.inr hy⟩).trans
            (lowerMap_side _ _ _ r ⟨y, hy⟩))).trans (a.property y hy).symm⟩⟩
    · intro b
      obtain ⟨c, hc, hpc⟩ := hp n (ContinuousMap.const _ x) b.val
        (fun z => (b.property _ z.property).symm)
      let a : GenLoop (Fin n) E x := ⟨c, fun z hz => hc ⟨z, hz⟩⟩
      refine ⟨a, ?_⟩
      have he : p.hom.comp a.val = b.val := DFunLike.ext _ _ hpc
      change (p.hom.comp a.val).HomotopicRel b.val (Face n)
      rw [he]
      exact .refl _

end OMA.Mo212974

namespace OMA.Mo212974

abbrev cellSpace (n : ℕ) := TopCat.of (ULift.{u} (Cell n))
abbrev faceSpace (n : ℕ) := TopCat.of (ULift.{u} (Face n))

def faceInclusion (n : ℕ) : faceSpace.{u} n ⟶ cellSpace.{u} n :=
  TopCat.ofHom ⟨fun z => ULift.up z.down.val, Homeomorph.ulift.symm.continuous.comp
    (continuous_subtype_val.comp Homeomorph.ulift.continuous)⟩

def boundaryTests : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms faceInclusion

theorem boundaryTests_iff {E B : TopCat.{u}} (p : E ⟶ B) :
    boundaryTests.rlp p ↔ boundaryLifting p := by
  constructor
  · intro hp n a b h
    let a' : faceSpace n ⟶ E := TopCat.ofHom (a.comp ⟨ULift.down, Homeomorph.ulift.continuous⟩)
    let b' : cellSpace n ⟶ B := TopCat.ofHom (b.comp ⟨ULift.down, Homeomorph.ulift.continuous⟩)
    have sq : CommSq a' (faceInclusion n) p b' := ⟨TopCat.ext fun z => h z.down⟩
    haveI : HasLiftingProperty (faceInclusion n) p := hp _ (MorphismProperty.ofHoms.mk n)
    exact ⟨sq.lift.hom.comp ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩,
      fun z => congrArg (fun k : faceSpace n ⟶ E => k (ULift.up z)) sq.fac_left,
      fun z => congrArg (fun k : cellSpace n ⟶ B => k (ULift.up z)) sq.fac_right⟩
  · intro hp X Y j hj
    cases hj with
    | mk n =>
      constructor
      intro a b sq
      let a' : C(Face n, E) := a.hom.comp ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩
      let b' : C(Cell n, B) := b.hom.comp ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩
      obtain ⟨c, hc, hp'⟩ := hp n a' b'
        (fun z => congrArg (fun k : faceSpace n ⟶ B => k (ULift.up z)) sq.w)
      exact ⟨⟨⟨TopCat.ofHom (c.comp ⟨ULift.down, Homeomorph.ulift.continuous⟩),
        TopCat.ext fun z => hc z.down, TopCat.ext fun z => hp' z.down⟩⟩⟩

section FinalTopology

universe ui uy

def generatedTopology {ι : Type ui} (D : ι → Type u) [∀ i, TopologicalSpace (D i)]
    {R : Type v} (m : ∀ i, D i → R) : TopologicalSpace R where
  IsOpen U := ∀ i, IsOpen (m i ⁻¹' U)
  isOpen_univ i := by simp
  isOpen_inter U V hU hV i := (hU i).inter (hV i)
  isOpen_sUnion S hS i := by
    have e : m i ⁻¹' ⋃₀ S = ⋃ t : S, m i ⁻¹' t.val := by
      ext x
      simp
    rw [e]
    exact isOpen_iUnion fun t => hS t.val t.property i

def generatedIn {ι : Type ui} (D : ι → Type u) [∀ i, TopologicalSpace (D i)]
    {R : Type v} (m : ∀ i, D i → R) (i : ι) :
    C(D i, WithTopology R (generatedTopology D m)) := by
  letI : TopologicalSpace R := generatedTopology D m
  have hc : Continuous (m i) := by
    rw [continuous_def]
    exact fun _ h => h i
  exact ⟨WithTopology.toTopology _ ∘ m i, (WithTopology.continuous_toTopology _).comp hc⟩

theorem generatedContinuous {ι : Type ui} (D : ι → Type u) [∀ i, TopologicalSpace (D i)]
    {R : Type v} (m : ∀ i, D i → R) {Y : Type uy} [TopologicalSpace Y]
    {g : WithTopology R (generatedTopology D m) → Y}
    (h : ∀ i, Continuous (g ∘ generatedIn D m i)) : Continuous g := by
  letI : TopologicalSpace R := generatedTopology D m
  have hc : Continuous (g ∘ WithTopology.toTopology (generatedTopology D m)) := by
    rw [continuous_def]
    intro U hU i
    exact (h i).isOpen_preimage _ hU
  exact hc.comp (WithTopology.continuous_ofTopology _)

theorem generatedClosed {ι : Type ui} (D : ι → Type u) [∀ i, TopologicalSpace (D i)]
    {R : Type v} (m : ∀ i, D i → R) (K : Set (WithTopology R (generatedTopology D m)))
    (h : ∀ i, IsClosed (generatedIn D m i ⁻¹' K)) : IsClosed K := by
  letI : TopologicalSpace R := generatedTopology D m
  have hc : IsClosed (WithTopology.toTopology (generatedTopology D m) ⁻¹' K) :=
    ⟨fun i => (h i).isOpen_compl⟩
  exact hc.preimage (WithTopology.continuous_ofTopology _)

end FinalTopology

structure CellAttachment {X Y : TopCat.{u}} (p : X ⟶ Y) where
  n : ℕ
  a : faceSpace n ⟶ X
  b : cellSpace n ⟶ Y
  w : a ≫ p = faceInclusion n ≫ b

abbrev NewCells {X Y : TopCat.{u}} (p : X ⟶ Y) :=
  Σ e : CellAttachment p, {x : cellSpace e.n // x.down ∉ Face e.n}

abbrev AttachRaw {X Y : TopCat.{u}} (p : X ⟶ Y) := X ⊕ NewCells p

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

def attachDomain : Option (CellAttachment p) → TopCat.{u}
  | none => X
  | some e => cellSpace e.n

noncomputable def attachRawIn : (i : Option (CellAttachment p)) → attachDomain p i → AttachRaw p
  | none => Sum.inl
  | some e => fun x => by
      classical
      exact if h : x.down ∈ Face e.n then Sum.inl (e.a (ULift.up ⟨x.down, h⟩))
        else Sum.inr ⟨e, ⟨x, h⟩⟩

noncomputable def attachTopology : TopologicalSpace (AttachRaw p) :=
  generatedTopology (fun i => (attachDomain p i : Type u)) (attachRawIn p)

noncomputable abbrev attachSpace := TopCat.of (WithTopology (AttachRaw p) (attachTopology p))

noncomputable def attachIn (i : Option (CellAttachment p)) : attachDomain p i ⟶ attachSpace p :=
  TopCat.ofHom (generatedIn (fun i => (attachDomain p i : Type u)) (attachRawIn p) i)

noncomputable abbrev attachOld : X ⟶ attachSpace p := attachIn p none

noncomputable abbrev attachCell (e : CellAttachment p) : cellSpace e.n ⟶ attachSpace p := attachIn p (some e)

theorem attachOld_raw (x : X) : WithTopology.ofTopology (attachOld p x) = Sum.inl x := rfl

theorem attachCell_boundary (e : CellAttachment p) (z : faceSpace e.n) :
    attachCell p e (faceInclusion e.n z) = attachOld p (e.a z) := by
  change WithTopology.toTopology _ (attachRawIn p (some e) (faceInclusion e.n z)) =
    WithTopology.toTopology _ (Sum.inl (e.a z))
  congr 1
  unfold attachRawIn
  exact dif_pos z.down.property

theorem attachCell_interior (e : CellAttachment p) (x : cellSpace e.n) (hx : x.down ∉ Face e.n) :
    attachCell p e x = WithTopology.toTopology _ (Sum.inr ⟨e, ⟨x, hx⟩⟩) := by
  change WithTopology.toTopology _ (attachRawIn p (some e) x) =
    WithTopology.toTopology _ _
  congr 1
  exact dif_neg hx

theorem attachContinuous {Z : Type v} [TopologicalSpace Z] {g : attachSpace p → Z}
    (h₀ : Continuous (fun x => g (attachOld p x)))
    (h₁ : ∀ e : CellAttachment p, Continuous (fun x => g (attachCell p e x))) :
    Continuous g := by
  apply generatedContinuous (fun i => (attachDomain p i : Type u)) (attachRawIn p)
  intro i
  cases i with
  | none => exact h₀
  | some e => exact h₁ e

theorem attachClosed (F : Set (attachSpace p))
    (h₀ : IsClosed ((attachOld p).hom ⁻¹' F))
    (h₁ : ∀ e : CellAttachment p, IsClosed ((attachCell p e).hom ⁻¹' F)) : IsClosed F := by
  apply generatedClosed (fun i => (attachDomain p i : Type u)) (attachRawIn p) F
  intro i
  cases i with
  | none => exact h₀
  | some e => exact h₁ e

theorem attachOld_injective : Function.Injective (attachOld p).hom := by
  intro x y h
  exact Sum.inl.inj (congrArg (fun t : attachSpace p => WithTopology.ofTopology t) h)

theorem faceInclusion_closed (n : ℕ) : IsClosedMap (faceInclusion.{u} n).hom :=
  Homeomorph.ulift.symm.isClosedMap.comp ((face_closed n).isClosedEmbedding_subtypeVal.isClosedMap.comp
    Homeomorph.ulift.isClosedMap)

theorem attachOld_closed : IsClosedMap (attachOld p).hom := by
  intro F hF
  apply attachClosed
  · rwa [Set.preimage_image_eq _ (attachOld_injective p)]
  · intro e
    have he : (attachCell p e).hom ⁻¹' ((attachOld p).hom '' F) =
        (faceInclusion e.n).hom '' (e.a.hom ⁻¹' F) := by
      ext x
      by_cases hx : x.down ∈ Face e.n
      · let z : faceSpace e.n := ULift.up ⟨x.down, hx⟩
        have hzx : faceInclusion e.n z = x := rfl
        constructor
        · rintro ⟨y, hy, hxy⟩
          refine ⟨z, ?_, hzx⟩
          have hh : attachOld p y = attachCell p e (faceInclusion e.n z) := hzx.symm ▸ hxy
          rw [attachCell_boundary] at hh
          change e.a z ∈ F
          rw [← attachOld_injective p hh]
          exact hy
        · rintro ⟨z', hz', hz'x⟩
          exact ⟨e.a z', hz', (attachCell_boundary p e z').symm.trans
            (congrArg (attachCell p e).hom hz'x)⟩
      · constructor
        · rintro ⟨y, hy, hxy⟩
          change attachOld p y = attachCell p e x at hxy
          rw [attachCell_interior p e x hx] at hxy
          have hraw : (Sum.inl y : AttachRaw p) = Sum.inr ⟨e, ⟨x, hx⟩⟩ :=
            congrArg (fun t : attachSpace p => WithTopology.ofTopology t) hxy
          cases hraw
        · rintro ⟨z, hz, hzx⟩
          exact (hx ((congrArg ULift.down hzx) ▸ z.down.property)).elim
    rw [he]
    exact faceInclusion_closed e.n _ (hF.preimage e.a.hom.continuous)

theorem attachNew_closed (k : NewCells p) :
    IsClosed ({WithTopology.toTopology (attachTopology p) (Sum.inr k)} : Set (attachSpace p)) := by
  apply attachClosed
  · have e : (attachOld p).hom ⁻¹'
        ({WithTopology.toTopology (attachTopology p) (Sum.inr k)} : Set (attachSpace p)) = ∅ := by
      ext x
      constructor
      · intro h
        have he : attachOld p x = WithTopology.toTopology _ (Sum.inr k) := h
        have hraw : (Sum.inl x : AttachRaw p) = Sum.inr k :=
          congrArg (fun t : attachSpace p => WithTopology.ofTopology t) he
        cases hraw
      · exact False.elim
    rw [e]
    exact isClosed_empty
  · intro e
    letI : T1Space (cellSpace e.n) := inferInstanceAs (T1Space (ULift.{u} (Cell e.n)))
    apply Set.Subsingleton.isClosed
    intro x hx y hy
    change attachCell p e x = WithTopology.toTopology _ (Sum.inr k) at hx
    change attachCell p e y = WithTopology.toTopology _ (Sum.inr k) at hy
    have hi (x : cellSpace e.n) (h : attachCell p e x = WithTopology.toTopology _ (Sum.inr k)) :
        x.down ∉ Face e.n := by
      intro hh
      let z : faceSpace e.n := ULift.up ⟨x.down, hh⟩
      change attachCell p e (faceInclusion e.n z) = _ at h
      rw [attachCell_boundary] at h
      have hraw : (Sum.inl (e.a z) : AttachRaw p) = Sum.inr k :=
        congrArg (fun t : attachSpace p => WithTopology.ofTopology t) h
      cases hraw
    have hxi := hi x hx
    have hyi := hi y hy
    rw [attachCell_interior p e x hxi] at hx
    rw [attachCell_interior p e y hyi] at hy
    have hxy : (⟨e, ⟨x, hxi⟩⟩ : NewCells p) = ⟨e, ⟨y, hyi⟩⟩ :=
      Sum.inr.inj (congrArg (fun t : attachSpace p => WithTopology.ofTopology t) (hx.trans hy.symm))
    have heq : (⟨x, hxi⟩ : {z : cellSpace e.n // z.down ∉ Face e.n}) = ⟨y, hyi⟩ :=
      eq_of_heq (Sigma.mk.inj hxy).2
    exact congrArg Subtype.val heq

noncomputable def attachProjection : attachSpace p ⟶ Y := by
  let g (x : attachSpace p) := Sum.elim (fun x => p x) (fun k : NewCells p => k.1.b k.2.val)
    (WithTopology.ofTopology x)
  refine TopCat.ofHom ⟨g, attachContinuous p p.hom.continuous ?_⟩
  intro e
  have he (z : cellSpace e.n) : g (attachCell p e z) = e.b z := by
    by_cases hz : z.down ∈ Face e.n
    · let q : faceSpace e.n := ULift.up ⟨z.down, hz⟩
      change g (attachCell p e (faceInclusion e.n q)) = e.b z
      rw [attachCell_boundary]
      exact congrArg (fun k : faceSpace e.n ⟶ Y => k q) e.w
    · rw [attachCell_interior p e z hz]
      rfl
  simpa only [he] using e.b.hom.continuous

theorem attachProjection_old (x : X) : attachProjection p (attachOld p x) = p x := rfl

theorem attachProjection_cell (e : CellAttachment p) (z : cellSpace e.n) :
    attachProjection p (attachCell p e z) = e.b z := by
  by_cases hz : z.down ∈ Face e.n
  · let q : faceSpace e.n := ULift.up ⟨z.down, hz⟩
    change attachProjection p (attachCell p e (faceInclusion e.n q)) = e.b z
    rw [attachCell_boundary]
    exact congrArg (fun k : faceSpace e.n ⟶ Y => k q) e.w
  · rw [attachCell_interior p e z hz]
    rfl

theorem attachProjection_new (k : NewCells p) :
    attachProjection p (WithTopology.toTopology _ (Sum.inr k)) = k.1.b k.2.val := rfl

theorem attachLift {E B : TopCat.{u}} (q : E ⟶ B) (hq : boundaryTests.rlp q)
    (a : X ⟶ E) (b : attachSpace p ⟶ B) (h : a ≫ q = attachOld p ≫ b) :
    ∃ c : attachSpace p ⟶ E, attachOld p ≫ c = a ∧ c ≫ q = b := by
  have H (e : CellAttachment p) : ∃ c : cellSpace e.n ⟶ E,
      faceInclusion e.n ≫ c = e.a ≫ a ∧ c ≫ q = attachCell p e ≫ b := by
    haveI : HasLiftingProperty (faceInclusion e.n) q := hq _ (MorphismProperty.ofHoms.mk e.n)
    have he : e.a ≫ attachOld p = faceInclusion e.n ≫ attachCell p e :=
      TopCat.ext fun z => (attachCell_boundary p e z).symm
    have sq : CommSq (e.a ≫ a) (faceInclusion e.n) q (attachCell p e ≫ b) := ⟨by
      rw [Category.assoc, h, ← Category.assoc, he, Category.assoc]⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  choose L hL hQ using H
  let g (x : attachSpace p) := Sum.elim (fun x => a x) (fun k : NewCells p => L k.1 k.2.val)
    (WithTopology.ofTopology x)
  have he (e : CellAttachment p) (z : cellSpace e.n) : g (attachCell p e z) = L e z := by
    by_cases hz : z.down ∈ Face e.n
    · let t : faceSpace e.n := ULift.up ⟨z.down, hz⟩
      change g (attachCell p e (faceInclusion e.n t)) = L e z
      rw [attachCell_boundary]
      exact (congrArg (fun k : faceSpace e.n ⟶ E => k t) (hL e)).symm
    · rw [attachCell_interior p e z hz]
      rfl
  have hg : Continuous g := attachContinuous p a.hom.continuous (fun e => by
    simpa only [he] using (L e).hom.continuous)
  refine ⟨TopCat.ofHom ⟨g, hg⟩, rfl, ?_⟩
  apply TopCat.ext
  intro z
  let z' := WithTopology.ofTopology z
  change q (g (WithTopology.toTopology _ z')) = b (WithTopology.toTopology _ z')
  cases z' with
  | inl x => exact congrArg (fun k : X ⟶ B => k x) h
  | inr k =>
    have e := congrArg (fun m : cellSpace k.1.n ⟶ B => m k.2.val) (hQ k.1)
    change q (L k.1 k.2.val) = b (attachCell p k.1 k.2.val) at e
    rw [attachCell_interior p k.1 k.2.val k.2.property] at e
    exact e

end OMA.Mo212974

namespace OMA.Mo212974

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

noncomputable def attachmentStage : ℕ → Σ Z : TopCat.{u}, Z ⟶ Y
  | 0 => ⟨X, p⟩
  | n + 1 => ⟨attachSpace (attachmentStage n).2, attachProjection (attachmentStage n).2⟩

noncomputable abbrev stageSpace (n : ℕ) := (attachmentStage p n).1

noncomputable abbrev stageProjection (n : ℕ) : stageSpace p n ⟶ Y :=
  (attachmentStage p n).2

noncomputable abbrev stageStep (n : ℕ) : stageSpace p n ⟶ stageSpace p (n + 1) :=
  attachOld (stageProjection p n)

abbrev attachmentLimitRaw := X ⊕ Σ n : ℕ, NewCells (stageProjection p n)

noncomputable def stageRawIn : (n : ℕ) → stageSpace p n → attachmentLimitRaw p
  | 0 => Sum.inl
  | n + 1 => fun z => Sum.elim (stageRawIn n) (fun k => Sum.inr ⟨n, k⟩)
    (WithTopology.ofTopology z)

theorem stageRawIn_old (n : ℕ) (x : stageSpace p n) :
    stageRawIn p (n + 1) (stageStep p n x) = stageRawIn p n x := rfl

theorem stageRawIn_new (n : ℕ) (k : NewCells (stageProjection p n)) :
    stageRawIn p (n + 1) (WithTopology.toTopology _ (Sum.inr k)) = Sum.inr ⟨n, k⟩ := rfl

theorem stageRawIn_index (n : ℕ) (x : stageSpace p n)
    (m : ℕ) (k : NewCells (stageProjection p m)) (h : stageRawIn p n x = Sum.inr ⟨m, k⟩) :
    m < n := by
  induction n with
  | zero =>
    change (Sum.inl x : attachmentLimitRaw p) = Sum.inr ⟨m, k⟩ at h
    cases h
  | succ n ih =>
    change Sum.elim (stageRawIn p n) (fun k => Sum.inr ⟨n, k⟩)
      (WithTopology.ofTopology x) = Sum.inr ⟨m, k⟩ at h
    generalize WithTopology.ofTopology x = z at h
    cases z with
    | inl y => exact (ih y h).trans (Nat.lt_succ_self _)
    | inr l =>
      have he : n = m := congrArg Sigma.fst (Sum.inr.inj h)
      exact he ▸ Nat.lt_succ_self n

theorem stageRawIn_injective (n : ℕ) : Function.Injective (stageRawIn p n) := by
  induction n with
  | zero => exact Sum.inl_injective
  | succ n ih =>
    intro x y h
    apply WithTopology.ofTopology_injective
    let j (k : NewCells (stageProjection p n)) : attachmentLimitRaw p := Sum.inr ⟨n, k⟩
    change Sum.elim (stageRawIn p n) j (WithTopology.ofTopology x) =
      Sum.elim (stageRawIn p n) j (WithTopology.ofTopology y) at h
    generalize WithTopology.ofTopology x = x' at h ⊢
    generalize WithTopology.ofTopology y = y' at h ⊢
    cases x' with
    | inl a =>
      cases y' with
      | inl b => exact congrArg Sum.inl (ih h)
      | inr k => exact (Nat.lt_irrefl _ (stageRawIn_index p n a n k h)).elim
    | inr k =>
      cases y' with
      | inl a => exact (Nat.lt_irrefl _ (stageRawIn_index p n a n k h.symm)).elim
      | inr l =>
        have e : (⟨n, k⟩ : Σ n, NewCells (stageProjection p n)) = ⟨n, l⟩ := Sum.inr.inj h
        exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj e).2)

noncomputable def attachmentLimitTopology : TopologicalSpace (attachmentLimitRaw p) :=
  generatedTopology (fun n => (stageSpace p n : Type u)) (stageRawIn p)

noncomputable abbrev attachmentLimit := TopCat.of (WithTopology (attachmentLimitRaw p) (attachmentLimitTopology p))

noncomputable def stageIn (n : ℕ) : stageSpace p n ⟶ attachmentLimit p :=
  TopCat.ofHom (generatedIn (fun n => (stageSpace p n : Type u)) (stageRawIn p) n)

theorem stageIn_old (n : ℕ) (x : stageSpace p n) :
    stageIn p (n + 1) (stageStep p n x) = stageIn p n x := rfl

theorem stageIn_injective (n : ℕ) : Function.Injective (stageIn p n).hom :=
  (WithTopology.toTopology_injective _).comp (stageRawIn_injective p n)

theorem stageIn_cover (z : attachmentLimit p) : ∃ n, z ∈ Set.range (stageIn p n).hom := by
  let w := WithTopology.ofTopology z
  change ∃ n x, stageIn p n x = WithTopology.toTopology _ w
  cases w with
  | inl x => exact ⟨0, x, rfl⟩
  | inr k => exact ⟨k.1 + 1, WithTopology.toTopology _ (Sum.inr k.2), rfl⟩

theorem stageCompare (n m : ℕ) (h : n ≤ m) :
    ∃ i : stageSpace p n ⟶ stageSpace p m, IsClosedMap i.hom ∧
      ∀ x, stageIn p m (i x) = stageIn p n x := by
  refine Nat.le_induction (P := fun m _ => ∃ i : stageSpace p n ⟶ stageSpace p m,
    IsClosedMap i.hom ∧ ∀ x, stageIn p m (i x) = stageIn p n x) ?_ ?_ m h
  · exact ⟨𝟙 _, fun F hF => by simpa using hF, fun _ => rfl⟩
  · intro l hnl ih
    obtain ⟨i, hi, h⟩ := ih
    refine ⟨i ≫ stageStep p l, (attachOld_closed (stageProjection p l)).comp hi, fun x => ?_⟩
    exact (stageIn_old p l (i x)).trans (h x)

theorem attachmentLimit_closed (F : Set (attachmentLimit p))
    (h : ∀ n, IsClosed ((stageIn p n).hom ⁻¹' F)) : IsClosed F :=
  generatedClosed (fun n => (stageSpace p n : Type u)) (stageRawIn p) F h

theorem stageIn_closed (n : ℕ) : IsClosedMap (stageIn p n).hom := by
  intro F hF
  apply attachmentLimit_closed
  intro m
  rcases le_total m n with h | h
  · obtain ⟨i, hi, e⟩ := stageCompare p m n h
    have H : (stageIn p m).hom ⁻¹' ((stageIn p n).hom '' F) = i.hom ⁻¹' F := by
      ext x
      constructor
      · rintro ⟨y, hy, hx⟩
        have hxy := stageIn_injective p n (hx.trans (e x).symm)
        change i x ∈ F
        rw [← hxy]
        exact hy
      · intro hx
        exact ⟨i x, hx, e x⟩
    rw [H]
    exact hF.preimage i.hom.continuous
  · obtain ⟨i, hi, e⟩ := stageCompare p n m h
    have H : (stageIn p m).hom ⁻¹' ((stageIn p n).hom '' F) = i.hom '' F := by
      ext x
      constructor
      · rintro ⟨y, hy, hx⟩
        exact ⟨y, hy, stageIn_injective p m ((e y).trans hx)⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, (e y).symm⟩
    rw [H]
    exact hi F hF

theorem stageIn_new_closed (z : attachmentLimit p) (hz : z ∉ Set.range (stageIn p 0).hom) :
    IsClosed ({z} : Set (attachmentLimit p)) := by
  cases hraw : (WithTopology.ofTopology z : attachmentLimitRaw p) with
  | inl x =>
    have he : z = stageIn p 0 x :=
      congrArg (WithTopology.toTopology (attachmentLimitTopology p)) hraw
    exact (hz ⟨x, he.symm⟩).elim
  | inr k =>
    let a : stageSpace p (k.1 + 1) := WithTopology.toTopology _ (Sum.inr k.2)
    have he : z = stageIn p (k.1 + 1) a :=
      congrArg (WithTopology.toTopology (attachmentLimitTopology p)) hraw
    have ha : IsClosed ({a} : Set (stageSpace p (k.1 + 1))) :=
      attachNew_closed (stageProjection p k.1) k.2
    have hm : IsClosed ({stageIn p (k.1 + 1) a} : Set (attachmentLimit p)) := by
      simpa only [Set.image_singleton] using (stageIn_closed p (k.1 + 1)) _ ha
    rw [he]
    exact hm

theorem attachmentLimit_compact (K : Set (attachmentLimit p)) (hK : IsCompact K) :
    ∃ n, K ⊆ Set.range (stageIn p n).hom := by
  apply compact_subset_of_stages (fun n => Set.range (stageIn p n).hom)
  · intro n m h
    obtain ⟨i, _, e⟩ := stageCompare p n m h
    rintro z ⟨x, rfl⟩
    exact ⟨i x, e x⟩
  · exact stageIn_cover p
  · intro F hF
    apply attachmentLimit_closed
    intro n
    exact (hF n).preimage ((stageIn p n).hom.continuous.subtype_mk
      (fun x => ⟨x, rfl⟩))
  · exact stageIn_new_closed p
  · exact hK

noncomputable def finalProjectionRaw : attachmentLimitRaw p → Y :=
  Sum.elim (fun x => p x) (fun k => k.2.1.b k.2.2.val)

theorem finalProjectionRaw_stage (n : ℕ) (x : stageSpace p n) :
    finalProjectionRaw p (stageRawIn p n x) = stageProjection p n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let k : AttachRaw (stageProjection p n) := WithTopology.ofTopology x
    change finalProjectionRaw p (Sum.elim (stageRawIn p n) (fun k => Sum.inr ⟨n, k⟩) k) =
      attachProjection (stageProjection p n) (WithTopology.toTopology _ k)
    cases k with
    | inl a => exact ih a
    | inr k => rfl

noncomputable def finalProjection : attachmentLimit p ⟶ Y := by
  refine TopCat.ofHom ⟨finalProjectionRaw p ∘ WithTopology.ofTopology, ?_⟩
  apply generatedContinuous (fun n => (stageSpace p n : Type u)) (stageRawIn p)
  intro n
  exact (stageProjection p n).hom.continuous.congr (fun x => (finalProjectionRaw_stage p n x).symm)

theorem finalProjection_stage (n : ℕ) : stageIn p n ≫ finalProjection p = stageProjection p n :=
  TopCat.ext (finalProjectionRaw_stage p n)

theorem finalProjection_lift : boundaryTests.rlp (finalProjection p) := by
  intro A B j hj
  cases hj with
  | mk n =>
    constructor
    intro a b sq
    letI : CompactSpace (Face n) := isCompact_iff_compactSpace.mp (face_closed n).isCompact
    letI : CompactSpace (faceSpace n) := inferInstanceAs (CompactSpace (ULift.{u} (Face n)))
    have hc : IsCompact (Set.range a.hom) := isCompact_range a.hom.continuous
    obtain ⟨m, hm⟩ := attachmentLimit_compact p _ hc
    have hex (z : faceSpace n) : ∃ x : stageSpace p m, stageIn p m x = a z :=
      hm ⟨z, rfl⟩
    choose l hl using hex
    have hcont : Continuous l := by
      rw [continuous_iff_isClosed]
      intro F hF
      have hh := (stageIn_closed p m) F hF
      have he : l ⁻¹' F = a.hom ⁻¹' ((stageIn p m).hom '' F) := by
        ext z
        change l z ∈ F ↔ a z ∈ (stageIn p m).hom '' F
        rw [← hl z]
        exact ⟨fun hz => ⟨l z, hz, rfl⟩, fun ⟨y, hy, he⟩ => stageIn_injective p m he ▸ hy⟩
      rw [he]
      exact hh.preimage a.hom.continuous
    let e : CellAttachment (stageProjection p m) :=
      ⟨n, TopCat.ofHom ⟨l, hcont⟩, b, TopCat.ext fun z => by
        have he := congrArg (fun k : stageSpace p m ⟶ Y => k (l z)) (finalProjection_stage p m)
        change finalProjection p (stageIn p m (l z)) = stageProjection p m (l z) at he
        rw [hl] at he
        exact he.symm.trans (congrArg (fun k : faceSpace n ⟶ Y => k z) sq.w)⟩
    refine ⟨⟨⟨attachCell (stageProjection p m) e ≫ stageIn p (m + 1), ?_, ?_⟩⟩⟩
    · apply TopCat.ext
      intro z
      change stageIn p (m + 1) (attachCell (stageProjection p m) e (faceInclusion n z)) = a z
      rw [attachCell_boundary]
      exact (stageIn_old p m (l z)).trans (hl z)
    · apply TopCat.ext
      intro z
      have h := congrArg (fun k : stageSpace p (m + 1) ⟶ Y =>
        k (attachCell (stageProjection p m) e z)) (finalProjection_stage p (m + 1))
      exact h.trans (attachProjection_cell (stageProjection p m) e z)

theorem finalIn_lift : boundaryTests.{u}.rlp.llp (stageIn p 0) := by
  intro E B q hq
  constructor
  intro a b sq
  let stageLifts (n : ℕ) := {l : stageSpace p n ⟶ E // l ≫ q = stageIn p n ≫ b}
  let next (n : ℕ) (l : stageLifts n) :
      {L : stageLifts (n + 1) // stageStep p n ≫ L.val = l.val} := by
    have hc : l.val ≫ q = stageStep p n ≫ (stageIn p (n + 1) ≫ b) := by
      refine l.property.trans (TopCat.ext fun x => ?_)
      exact congrArg b.hom (stageIn_old p n x).symm
    let h := attachLift (stageProjection p n) q hq l.val (stageIn p (n + 1) ≫ b) hc
    exact ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩
  let l (n : ℕ) : stageLifts n := Nat.rec (motive := stageLifts) ⟨a, sq.w⟩
    (fun n L => (next n L).val) n
  have hl (n : ℕ) (x : stageSpace p n) : (l (n + 1)).val (stageStep p n x) = (l n).val x :=
    congrArg (fun k : stageSpace p n ⟶ E => k x) (next n (l n)).property
  let raw : attachmentLimitRaw p → E := Sum.elim (fun x => a x)
    (fun k => (l (k.1 + 1)).val (WithTopology.toTopology _ (Sum.inr k.2)))
  have he (n : ℕ) (x : stageSpace p n) : raw (stageRawIn p n x) = (l n).val x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let k : AttachRaw (stageProjection p n) := WithTopology.ofTopology x
      change raw (Sum.elim (stageRawIn p n) (fun k => Sum.inr ⟨n, k⟩) k) =
        (l (n + 1)).val (WithTopology.toTopology _ k)
      cases k with
      | inl x => exact (ih x).trans (hl n x).symm
      | inr k => rfl
  let g : attachmentLimit p ⟶ E := TopCat.ofHom ⟨raw ∘ WithTopology.ofTopology, by
    apply generatedContinuous (fun n => (stageSpace p n : Type u)) (stageRawIn p)
    intro n
    exact (l n).val.hom.continuous.congr (fun x => (he n x).symm)⟩
  refine ⟨⟨⟨g, rfl, ?_⟩⟩⟩
  apply TopCat.ext
  intro z
  obtain ⟨n, x, rfl⟩ := stageIn_cover p z
  change q (raw (stageRawIn p n x)) = b (stageIn p n x)
  rw [he]
  exact congrArg (fun k : stageSpace p n ⟶ B => k x) (l n).property

theorem boundaryFactorization : boundaryTests.{u}.rlp.llp.HasFactorization boundaryTests.rlp :=
  ⟨fun p => ⟨⟨attachmentLimit p, stageIn p 0, finalProjection p,
    finalProjection_stage p 0, finalIn_lift p, finalProjection_lift p⟩⟩⟩

end OMA.Mo212974

namespace OMA.Mo212974

theorem extendedFibrations_eq :
    extendedFibrations.{u} = ((MorphismProperty.ofHoms cylinderInclusion) ⊔ inflationMaps).rlp := by
  apply le_antisymm
  · intro X Y p hp A B i hi
    rcases hi with hi | hi
    · cases hi
      exact hp.1 _
    · exact hp.2 i hi
  · intro X Y p hp
    refine ⟨fun Z => hp _ (Or.inl (MorphismProperty.ofHoms.mk Z)), ?_⟩
    intro A B i hi
    exact hp _ (Or.inr hi)

instance : extendedFibrations.{u}.IsStableUnderRetracts := by
  rw [extendedFibrations_eq]
  infer_instance

instance : extendedFibrations.{u}.IsStableUnderComposition := by
  rw [extendedFibrations_eq]
  infer_instance

instance : extendedFibrations.{u}.IsStableUnderBaseChange := by
  rw [extendedFibrations_eq]
  infer_instance

theorem extendedAcyclic : extendedFibrations.{u}.llp ≤ weakHomotopyEquivalences := by
  intro X Y i hi
  let j := timedStart i ≫ thickStart (timedEnd i)
  let p := thickEnd (timedEnd i)
  have he : j ≫ p = i := by
    dsimp [j, p]
    rw [Category.assoc, thickFac, timedFac]
  have hw : weakHomotopyEquivalences j :=
    weakComp _ _ (timedStart_weak i) (inflationWeak (thickInflation _))
  haveI : HasLiftingProperty i p :=
    hi _ ⟨thickEnd_hurewicz _ (timedEnd_hurewicz i), thickEnd_lift _⟩
  have sq : CommSq j i p (𝟙 Y) := ⟨he.trans (Category.comp_id i).symm⟩
  let R : RetractArrow i j :=
    ⟨Arrow.homMk (𝟙 X) sq.lift (by simpa using sq.fac_left),
      Arrow.homMk (𝟙 X) p (by simpa using he.symm), by
        ext x
        · simp
        · exact congrArg (fun k : Y ⟶ Y => k x) sq.fac_right⟩
  exact weakRetract R hw

def pairTopology : TopologicalSpace (ULift.{u} Bool) where
  IsOpen s := ∀ x y, x ∈ s → y ∈ s
  isOpen_univ := fun _ _ _ => Set.mem_univ _
  isOpen_inter _ _ h₁ h₂ := fun x y h => ⟨h₁ x y h.1, h₂ x y h.2⟩
  isOpen_sUnion S hS := by
    intro x y hx
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.1 hx
    exact Set.mem_sUnion.2 ⟨U, hU, hS U hU x y hxU⟩

abbrev testPoint := TopCat.of PUnit.{u+1}
abbrev testPair := TopCat.of (WithTopology (ULift.{u} Bool) pairTopology)

def pointInPair (b : Bool) : testPair.{u} :=
  WithTopology.toTopology _ (ULift.up b)

def pointPairInclusion : testPoint.{u} ⟶ testPair.{u} :=
  TopCat.ofHom (ContinuousMap.const _ (pointInPair false))

theorem testPair_sameOpens (x y : testPair.{u}) : sameOpens x y := by
  intro s hs
  letI : TopologicalSpace (ULift.{u} Bool) := pairTopology
  have H := (WithTopology.continuous_toTopology pairTopology.{u}).isOpen_preimage s hs
  have h : ∀ a b, (WithTopology.toTopology pairTopology.{u}) a ∈ s →
      (WithTopology.toTopology pairTopology.{u}) b ∈ s := H
  exact ⟨h x.ofTopology y.ofTopology, h y.ofTopology x.ofTopology⟩

theorem pointPairInflation : inflationMaps pointPairInclusion.{u} := by
  refine ⟨TopCat.ofHom (ContinuousMap.const _ PUnit.unit), ?_, fun _ => testPair_sameOpens _ _⟩
  apply TopCat.ext
  intro x
  exact Subsingleton.elim _ _

theorem pairNotMixed : ¬ mixedCofibrations pointPairInclusion.{u} := by
  let j := pointPairInclusion.{u}
  let p := timedEnd j
  have pw : weakHomotopyEquivalences p :=
    weakOfPrecomp (timedStart j) p (timedStart_weak j) ((timedFac j).symm ▸ inflationWeak pointPairInflation)
  intro hj
  haveI : HasLiftingProperty j p := hj _ ⟨timedEnd_hurewicz j, pw⟩
  have sq : CommSq (timedStart j) j p (𝟙 testPair.{u}) :=
    ⟨(timedFac j).trans (Category.comp_id _).symm⟩
  let len : C(testPair.{u}, ℝ) :=
    ⟨fun z => (sq.lift z).val.2.1, (timedLength j).comp sq.lift.hom.continuous⟩
  have hzero : len (pointInPair false) = 0 := by
    have e := congrArg (fun k : testPoint.{u} ⟶ timedSpace j => k PUnit.unit) sq.fac_left
    change sq.lift (pointInPair false) = timedStart j PUnit.unit at e
    exact congrArg (fun z : timedPath j => z.val.2.1) e
  have hlen : len (pointInPair true) = 0 := by
    have e := (testPair_sameOpens (pointInPair false) (pointInPair true)).map len
    by_contra hn
    have hp : 0 < len (pointInPair true) :=
      lt_of_le_of_ne (sq.lift (pointInPair true)).property.1 (Ne.symm hn)
    have h := (e (Set.Ioi 0) isOpen_Ioi).mpr hp
    rw [Set.mem_Ioi, hzero] at h
    exact (lt_irrefl _) h
  have he := congrArg (fun k : testPair.{u} ⟶ testPair.{u} => k (pointInPair true)) sq.fac_right
  change p (sq.lift (pointInPair true)) = pointInPair true at he
  let z := sq.lift (pointInPair true)
  change z.val.2.2 z.val.2.1 = pointInPair true at he
  change z.val.2.1 = 0 at hlen
  rw [hlen, z.property.2.1] at he
  change pointInPair false = pointInPair true at he
  exact Bool.noConfusion (congrArg (fun t : testPair.{u} => (WithTopology.ofTopology t).down) he)

theorem extendedModel
    (hfacC : ((extendedFibrations.{u} ⊓ weakHomotopyEquivalences).llp).HasFactorization
      (extendedFibrations ⊓ weakHomotopyEquivalences)) :
    ∃ M : ModelCategory TopCat.{u},
      M.categoryWithWeakEquivalences.weakEquivalences = weakHomotopyEquivalences ∧
      mixedCofibrations < M.categoryWithCofibrations.cofibrations := by
  let F : MorphismProperty TopCat.{u} := extendedFibrations
  letI : CategoryWithWeakEquivalences TopCat.{u} := ⟨weakHomotopyEquivalences⟩
  letI : CategoryWithFibrations TopCat.{u} := ⟨F⟩
  letI : CategoryWithCofibrations TopCat.{u} := ⟨(F ⊓ weakHomotopyEquivalences).llp⟩
  letI : (weakEquivalences TopCat.{u}).HasTwoOutOfThreeProperty :=
    inferInstanceAs weakHomotopyEquivalences.HasTwoOutOfThreeProperty
  letI : (fibrations TopCat.{u}).IsStableUnderComposition :=
    inferInstanceAs extendedFibrations.IsStableUnderComposition
  letI : (fibrations TopCat.{u}).IsStableUnderBaseChange :=
    inferInstanceAs extendedFibrations.IsStableUnderBaseChange
  let hfacA' : (trivialCofibrations TopCat.{u}).HasFactorization F := ⟨fun f => by
    obtain ⟨d⟩ := extendedFirstFactorization.nonempty_mapFactorizationData f
    exact ⟨⟨d.Z, d.i, d.p, d.fac, ⟨MorphismProperty.antitone_llp inf_le_left _ d.hi,
      extendedAcyclic _ d.hi⟩, d.hp⟩⟩⟩
  letI : (trivialCofibrations TopCat.{u}).HasFactorization (fibrations TopCat.{u}) := hfacA'
  have hlift : ∀ {A B X Y : TopCat.{u}} (i : A ⟶ B) (p : X ⟶ Y)
      [Cofibration i] [WeakEquivalence p] [Fibration p], HasLiftingProperty i p := by
    intro A B X Y i p hi hp hf
    exact hi.1 p ⟨hf.1, hp.1⟩
  let M : ModelCategory TopCat.{u} := {
    categoryWithWeakEquivalences := ⟨weakHomotopyEquivalences⟩
    categoryWithCofibrations := ⟨(F ⊓ weakHomotopyEquivalences).llp⟩
    categoryWithFibrations := ⟨F⟩
    cm2 := inferInstanceAs weakHomotopyEquivalences.HasTwoOutOfThreeProperty
    cm3a := inferInstanceAs weakHomotopyEquivalences.IsStableUnderRetracts
    cm3b := inferInstanceAs extendedFibrations.IsStableUnderRetracts
    cm3c := MorphismProperty.llp_isStableUnderRetracts _
    cm5a := hfacA'
    cm5b := hfacC
    cm4a := by
      intro A B X Y i p hi hw hf
      exact ModelCategory.hasLiftingProperty_of_joyalTrickDual hlift i p
    cm4b := by
      intro A B X Y i p hi hf hw
      exact hlift i p
  }
  refine ⟨M, rfl, lt_of_le_of_ne (MorphismProperty.antitone_llp (inf_le_inf_right _ inf_le_left)) ?_⟩
  intro heq
  have h : (F ⊓ weakHomotopyEquivalences).llp pointPairInclusion.{u} :=
    by
      intro X Y p hp
      exact hp.1.2 _ pointPairInflation
  exact pairNotMixed (heq.symm ▸ h)

end OMA.Mo212974

namespace OMA.Mo212974

theorem extendedSecondFactorization :
    ((extendedFibrations.{u} ⊓ weakHomotopyEquivalences).llp).HasFactorization
      (extendedFibrations ⊓ weakHomotopyEquivalences) := by
  constructor
  intro X Y f
  obtain ⟨d⟩ := boundaryFactorization.nonempty_mapFactorizationData f
  obtain ⟨e⟩ := extendedFirstFactorization.nonempty_mapFactorizationData d.p
  have hle : extendedFibrations.{u} ⊓ weakHomotopyEquivalences ≤ boundaryTests.rlp :=
    fun _ _ p hp => (boundaryTests_iff p).mpr (hurewiczBoundary p hp.1.1 hp.2)
  have heq : weakHomotopyEquivalences (e.i ≫ e.p) :=
    e.fac.symm ▸ (boundaryWeak ((boundaryTests_iff d.p).mp d.hp))
  refine ⟨⟨e.Z, d.i ≫ e.i, e.p, ?_, ?_,
    ⟨e.hp, weakOfPrecomp e.i e.p (extendedAcyclic _ e.hi) heq⟩⟩⟩
  · rw [Category.assoc, e.fac, d.fac]
  · exact ((extendedFibrations ⊓ weakHomotopyEquivalences).llp).comp_mem _ _
      (MorphismProperty.antitone_llp hle _ d.hi)
      (MorphismProperty.antitone_llp inf_le_left _ e.hi)

end OMA.Mo212974

open OMA.Mo212974

theorem OMA.solution : @OMA.S_mo_212974.claim := by
  exact extendedModel extendedSecondFactorization
