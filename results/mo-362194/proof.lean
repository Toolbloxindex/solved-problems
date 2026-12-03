-- sprint: S66
import OMAStatements.S_mo_362194

open Set Function Topology
open scoped unitInterval

namespace S66Telescope

noncomputable section

theorem circle_identity_not_nullhomotopic : ¬ (ContinuousMap.id Circle).Nullhomotopic := by
  rintro ⟨c, ⟨H⟩⟩
  let q := H.symm
  let r : C(Circle, ℝ) := .const _ (Complex.arg (c : ℂ))
  have h0 (a : Circle) : q (0, a) = Circle.exp (r a) := by
    change q (0, a) = Circle.exp (Complex.arg (c : ℂ))
    rw [q.apply_zero, Circle.exp_arg]
    rfl
  let lift := Circle.isCoveringMap_exp.liftHomotopy (q : C(I × Circle, Circle)) r h0
  let s : Circle → ℝ := fun z => lift (1, z)
  have cs : Continuous s := lift.continuous.comp (continuous_const.prodMk continuous_id)
  have hs (z : Circle) : Circle.exp (s z) = z := by
    have hl := congr_fun
      (Circle.isCoveringMap_exp.liftHomotopy_lifts (q : C(I × Circle, Circle)) r h0) (1, z)
    exact hl.trans (q.apply_one z)
  let f : ℝ → ℝ := s ∘ Circle.exp
  let g : ℝ → ℝ := fun x => x + s 1
  have fg : (Circle.exp : ℝ → Circle) ∘ f = Circle.exp ∘ g := by
    funext x
    change Circle.exp (s (Circle.exp x)) = Circle.exp (x + s 1)
    rw [hs, Circle.exp_add, hs, mul_one]
  have eq := Circle.isCoveringMap_exp.eq_of_comp_eq
    (cs.comp Circle.exp.continuous) (continuous_id.add continuous_const) fg 0 (by
      change s (Circle.exp 0) = 0 + s 1
      rw [Circle.exp_zero, zero_add])
  have h := congr_fun eq (2 * Real.pi)
  change s (Circle.exp (2 * Real.pi)) = 2 * Real.pi + s 1 at h
  rw [Circle.exp_two_pi] at h
  linarith [Real.pi_pos]

theorem circle_not_contractible : ¬ ContractibleSpace Circle := by
  rw [contractible_iff_id_nullhomotopic]
  exact circle_identity_not_nullhomotopic

instance circleLocPath : LocallyPathConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace

/-- A surjective circle map factoring through a real interval. -/
def angle (z : Circle) : ℝ := Real.pi * (1 - (z : ℂ).re)

def fold (z : Circle) : Circle := Circle.exp (angle z)

theorem continuous_angle : Continuous angle := by unfold angle; fun_prop

theorem continuous_fold : Continuous fold := Circle.exp.continuous.comp continuous_angle

@[simp] theorem angle_one : angle 1 = 0 := by simp [angle]
@[simp] theorem fold_one : fold 1 = 1 := by simp [fold]

@[simp] theorem angle_neg_one : angle (-1) = 2 * Real.pi := by simp [angle]; ring

theorem fold_surjective : Surjective fold := by
  intro z
  have h0 : 0 ∈ range angle := ⟨1, angle_one⟩
  have h1 : 2 * Real.pi ∈ range angle := ⟨-1, angle_neg_one⟩
  have hcc : IsPreconnected (range angle) := isPreconnected_range continuous_angle
  let a := Complex.arg (z : ℂ)
  let t := if 0 ≤ a then a else a + 2 * Real.pi
  have ht : t ∈ Icc 0 (2 * Real.pi) := by
    have h₁ := Complex.neg_pi_lt_arg (z : ℂ)
    have h₂ := Complex.arg_le_pi (z : ℂ)
    dsimp [t]
    split <;> constructor <;> dsimp [a] at * <;> linarith [Real.pi_pos]
  obtain ⟨w, hw⟩ := hcc.ordConnected.out h0 h1 ht
  refine ⟨w, ?_⟩
  rw [fold, hw]
  dsimp [t]
  split <;> simp [a]

abbrev Ambient := ℝ × ℂ × ℂ

/-- Realize a cylinder with separate coordinates for height, its boundary and its interior. -/
def frame (n : ℕ) (x : Circle × I) : Ambient :=
  let z := x.1
  let t : ℝ := x.2
  ((n : ℝ) + t,
    (1 - (t : ℂ)) * (z : ℂ) + (t : ℂ) * (fold z : ℂ),
    ((t : ℂ) * (1 - (t : ℂ))) * ((z : ℂ) - 1))

theorem continuous_frame (n : ℕ) : Continuous (frame n) := by
  have hr : Continuous (fun x : Circle × I => (x.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous (fun x : Circle × I => ((x.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hr
  have hz : Continuous (fun x : Circle × I => (x.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous (fun x : Circle × I => (fold x.1 : ℂ)) :=
    continuous_subtype_val.comp (continuous_fold.comp continuous_fst)
  exact (continuous_const.add hr).prodMk
    ((((continuous_const.sub ht).mul hz).add (ht.mul hf)).prodMk
      ((ht.mul (continuous_const.sub ht)).mul (hz.sub continuous_const)))

@[simp] theorem frame_one (n : ℕ) (z : Circle) :
    frame n (z, 1) = frame (n + 1) (fold z, 0) := by
  simp [frame, Nat.cast_add]

def Telescope := ⋃ n : ℕ, range (frame n)

abbrev Space := Telescope

def stage (n : ℕ) (x : Circle × I) : Space :=
  ⟨frame n x, mem_iUnion.mpr ⟨n, mem_range_self x⟩⟩

theorem continuous_stage (n : ℕ) : Continuous (stage n) :=
  (continuous_frame n).subtype_mk _

@[simp] theorem stage_one (n : ℕ) (z : Circle) :
    stage n (z, 1) = stage (n + 1) (fold z, 0) := Subtype.ext (frame_one n z)

def height (x : Space) : ℝ := x.val.1

theorem continuous_height : Continuous height := continuous_subtype_val.fst

@[simp] theorem height_stage (n : ℕ) (z : Circle) (s : I) :
    height (stage n (z, s)) = (n : ℝ) + (s : ℝ) := rfl

theorem stages_locallyFinite : LocallyFinite (fun n => range (stage n)) := by
  intro x
  refine ⟨height ⁻¹' Iio (height x + 1), ?_, ?_⟩
  · apply (isOpen_Iio.preimage continuous_height).mem_nhds
    change height x < height x + 1
    linarith
  · apply (Set.finite_le_nat ⌈height x + 1⌉₊).subset
    rintro n ⟨y, ⟨z, rfl⟩, hy⟩
    change (n : ℝ) + (z.2 : ℝ) < height x + 1 at hy
    have hn : (n : ℝ) ≤ height x + 1 := by linarith [z.2.2.1]
    exact_mod_cast hn.trans (Nat.le_ceil _)

def assembly (x : Σ _ : ℕ, Circle × I) : Space := stage x.1 x.2

theorem assembly_surj : Surjective assembly := by
  rintro ⟨x, hx⟩
  obtain ⟨n, a, rfl⟩ := mem_iUnion.mp hx
  exact ⟨⟨n, a⟩, rfl⟩

theorem continuous_assembly : Continuous assembly :=
  continuous_sigma fun n => continuous_stage n

theorem assembly_closed : IsClosedMap assembly := by
  intro s hs
  have he : assembly '' s = ⋃ n : ℕ, stage n '' ((@Sigma.mk ℕ (fun _ => Circle × I) n) ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨⟨n, a⟩, ha, rfl⟩
      exact mem_iUnion.mpr ⟨n, a, ha, rfl⟩
    · intro hx
      obtain ⟨n, a, ha, rfl⟩ := mem_iUnion.mp hx
      exact ⟨⟨n, a⟩, ha, rfl⟩
  rw [he]
  apply (stages_locallyFinite.subset fun n => image_subset_range ..).isClosed_iUnion
  intro n
  exact ((hs.preimage continuous_sigmaMk).isCompact.image (continuous_stage n)).isClosed

theorem assembly_quotient : IsQuotientMap assembly :=
  assembly_closed.isQuotientMap continuous_assembly assembly_surj

instance intervalLocPath : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

instance spaceLocPath : LocallyPathConnectedSpace Space :=
  assembly_quotient.locallyPathConnectedSpace

/-- A path-independent obstruction exhibited by retracting each punctured telescope. -/
theorem no_compact_contractible_enlargement
    {X : Type*} [TopologicalSpace X] (g : ℕ → Circle → X) (h : X → ℝ)
    (hh : Continuous h) (hg : ∀ i, Continuous (g i)) (height_eq : ∀ i z, h (g i z) = i)
    (obstruction : ∀ i z, ∃ r : C({x : X // x ≠ g (i + 1) z}, Circle),
      ∀ a ha, r ⟨g i a, ha⟩ = a) :
    ¬ ∃ L : Set X, IsCompact L ∧ Set.range (g 0) ⊆ L ∧ ContractibleSpace L := by
  rintro ⟨L, hL, h0, hcon⟩
  have hall (i : ℕ) : Set.range (g i) ⊆ L := by
    induction i with
    | zero => exact h0
    | succ i hi =>
      rintro _ ⟨z, rfl⟩
      by_contra hn
      obtain ⟨r, hr⟩ := obstruction i z
      let a : C(Circle, L) := ⟨fun w => ⟨g i w, hi (mem_range_self w)⟩,
        (hg i).subtype_mk _⟩
      let b : C(L, {x : X // x ≠ g (i + 1) z}) :=
        ⟨fun x => ⟨x, fun he => hn (he ▸ x.property)⟩, continuous_subtype_val.subtype_mk _⟩
      let _ : ContractibleSpace L := hcon
      apply circle_identity_not_nullhomotopic
      have he : (r.comp b).comp ((ContinuousMap.id L).comp a) = ContinuousMap.id Circle := by
        apply ContinuousMap.ext
        intro w
        exact hr w _
      rw [← he]
      exact ((id_nullhomotopic L).comp_left a).comp_right (r.comp b)
  obtain ⟨B, hB⟩ := (hL.image hh).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  apply not_lt_of_ge (hB ?_) hn
  exact ⟨g n 1, hall n (mem_range_self 1), height_eq n 1⟩

end
end S66Telescope


namespace S66Telescope

noncomputable section

open Set Function Topology
open scoped unitInterval

theorem stage_inj_below_top (n m : ℕ) (a b : Circle × I)
    (ha : a.2 ≠ 1) (hb : b.2 ≠ 1) (h : stage n a = stage m b) : n = m ∧ a = b := by
  obtain ⟨z, s⟩ := a
  obtain ⟨w, t⟩ := b
  have hst : (n : ℝ) + (s : ℝ) = (m : ℝ) + (t : ℝ) := congrArg height h
  have hs : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun he => ha (Subtype.ext he))
  have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun he => hb (Subtype.ext he))
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | heq | hgt
    · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      linarith [t.2.1]
    · exact heq
    · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hgt
      linarith [s.2.1]
  subst m
  have hst' : s = t := Subtype.ext (add_left_cancel hst)
  subst t
  refine ⟨rfl, Prod.ext (Circle.ext ?_) rfl⟩
  by_cases hs0 : s = 0
  · subst s
    simpa [stage, frame] using congrArg (fun x : Space => x.val.2.1) h
  · have hsne : ((s : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (s : ℝ) ≠ 0 from fun he => hs0 (Subtype.ext he))
    have hsne' : (1 - ((s : ℝ) : ℂ)) ≠ 0 := by
      intro hh
      have he := sub_eq_zero.mp hh
      have hre := congrArg Complex.re he
      simp at hre
      linarith
    exact sub_left_injective (mul_left_cancel₀ (mul_ne_zero hsne hsne')
      (congrArg (fun x : Space => x.val.2.2) h))

theorem stage_descend_eq {Y : Type*} (F : ℕ → Circle × I → Y)
    (seam : ∀ n z, F n (z, 1) = F (n + 1) (fold z, 0))
    (n m : ℕ) (a b : Circle × I) (h : stage n a = stage m b) : F n a = F m b := by
  have norm (k : ℕ) (x : Circle × I) : ∃ l y, y.2 ≠ 1 ∧
      stage k x = stage l y ∧ F k x = F l y := by
    obtain ⟨z, t⟩ := x
    by_cases ht : t = 1
    · subst t
      exact ⟨k + 1, (fold z, 0), zero_ne_one, stage_one k z, seam k z⟩
    · exact ⟨k, (z, t), ht, rfl, rfl⟩
  obtain ⟨l, x, hx, h₁, hf₁⟩ := norm n a
  obtain ⟨k, y, hy, h₂, hf₂⟩ := norm m b
  obtain ⟨rfl, rfl⟩ := stage_inj_below_top l k x y hx hy (h₁.symm.trans (h.trans h₂))
  exact hf₁.trans hf₂.symm

def glue {Y : Type*} (F : ℕ → Circle × I → Y) (x : Space) : Y :=
  let a := (assembly_surj x).choose
  F a.1 a.2

theorem glue_stage {Y : Type*} (F : ℕ → Circle × I → Y)
    (seam : ∀ n z, F n (z, 1) = F (n + 1) (fold z, 0)) (n : ℕ) (a : Circle × I) :
    glue F (stage n a) = F n a :=
  stage_descend_eq F seam _ _ _ _ (assembly_surj (stage n a)).choose_spec

theorem continuous_glue {Y : Type*} [TopologicalSpace Y] (F : ℕ → Circle × I → Y)
    (seam : ∀ n z, F n (z, 1) = F (n + 1) (fold z, 0)) (h : ∀ n, Continuous (F n)) :
    Continuous (glue F) := by
  rw [assembly_quotient.continuous_iff]
  apply continuous_sigma
  intro n
  simp only [Function.comp_apply, assembly, glue_stage F seam]
  exact h n

theorem continuous_glue_params {T Y : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace Y] (F : ℕ → Circle × I → T → Y)
    (seam : ∀ n z t, F n (z, 1) t = F (n + 1) (fold z, 0) t)
    (h : ∀ n, Continuous fun p : (Circle × I) × T => F n p.1 p.2) :
    Continuous fun p : Space × T => glue (fun n a => F n a p.2) p.1 := by
  let G (n : ℕ) : C(Circle × I, C(T, Y)) := ContinuousMap.curry ⟨_, h n⟩
  have hG (n : ℕ) (z : Circle) : G n (z, 1) = G (n + 1) (fold z, 0) := by
    apply ContinuousMap.ext
    exact seam n z
  have hc : Continuous (glue fun n => G n) := continuous_glue _ hG (fun n => (G n).continuous)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, hc⟩

end
end S66Telescope


namespace S66Telescope

noncomputable section

open Set Function Topology
open scoped unitInterval

def clip (r : ℝ) : I := projIcc 0 1 zero_le_one r

theorem continuous_clip : Continuous clip := continuous_projIcc (h := zero_le_one)

@[simp] theorem clip_coe (s : I) : clip (s : ℝ) = s := projIcc_of_mem _ s.2
@[simp] theorem clip_zero : clip 0 = 0 := clip_coe 0
@[simp] theorem clip_one : clip 1 = 1 := clip_coe 1

theorem clip_ge_one {r : ℝ} (h : 1 ≤ r) : clip r = 1 := projIcc_of_right_le _ h

def shifted (n : ℕ) (a : Circle × I) : Space := stage (n + 1) (fold a.1, clip (2 * (a.2 : ℝ)))

@[simp] theorem shifted_seam (n : ℕ) (z : Circle) :
    shifted n (z, 1) = shifted (n + 1) (fold z, 0) := by
  simp [shifted, clip_ge_one (by norm_num : (1 : ℝ) ≤ 2)]

def shiftedMap : C(Space, Space) :=
  ⟨glue shifted, continuous_glue shifted shifted_seam (fun n =>
    (continuous_stage (n + 1)).comp ((continuous_fold.comp continuous_fst).prodMk
      (continuous_clip.comp (by fun_prop))))⟩

/-- Move forward by one stage, then pause once the image reaches that stage’s top. -/
def advanceHeight (p : (Circle × I) × I) : ℝ :=
  (1 - (p.2 : ℝ)) * (p.1.2 : ℝ) + (p.2 : ℝ) * (1 + (clip (2 * (p.1.2 : ℝ)) : ℝ))

theorem continuous_advanceHeight : Continuous advanceHeight := by
  have hc : Continuous (fun p : (Circle × I) × I => (clip (2 * (p.1.2 : ℝ)) : ℝ)) :=
    continuous_subtype_val.comp (continuous_clip.comp (by fun_prop))
  unfold advanceHeight
  fun_prop

def advance (n : ℕ) (a : Circle × I) (t : I) : Space :=
  if advanceHeight (a, t) ≤ 1 then stage n (a.1, clip (advanceHeight (a, t)))
  else stage (n + 1) (fold a.1, clip (advanceHeight (a, t) - 1))

theorem continuous_advance (n : ℕ) : Continuous fun p : (Circle × I) × I => advance n p.1 p.2 := by
  unfold advance
  apply Continuous.if_le
    ((continuous_stage n).comp (continuous_fst.fst.prodMk
      (continuous_clip.comp continuous_advanceHeight)))
    ((continuous_stage (n + 1)).comp ((continuous_fold.comp continuous_fst.fst).prodMk
      (continuous_clip.comp (continuous_advanceHeight.sub continuous_const))))
    continuous_advanceHeight continuous_const
  intro x hx
  simp [hx]

theorem advance_seam (n : ℕ) (z : Circle) (t : I) :
    advance n (z, 1) t = advance (n + 1) (fold z, 0) t := by
  have h0 : advanceHeight ((fold z, 0), t) = (t : ℝ) := by simp [advanceHeight]
  have h1 : advanceHeight ((z, 1), t) = 1 + (t : ℝ) := by
    simp [advanceHeight, clip_ge_one (by norm_num : (1 : ℝ) ≤ 2)]
    ring
  simp only [advance, h0, h1, if_pos t.2.2, clip_coe]
  by_cases ht : (t : ℝ) = 0
  · have htt : t = 0 := Subtype.ext ht
    simp [htt]
  · have ht' : ¬ (1 + (t : ℝ) ≤ 1) := by linarith [lt_of_le_of_ne t.2.1 (Ne.symm ht)]
    rw [if_neg ht']
    congr 2
    rw [add_sub_cancel_left, clip_coe]

theorem advance_zero (n : ℕ) (a : Circle × I) : advance n a 0 = stage n a := by
  obtain ⟨z, s⟩ := a
  simp [advance, advanceHeight, s.2.2]

theorem advance_one (n : ℕ) (a : Circle × I) : advance n a 1 = shifted n a := by
  obtain ⟨z, s⟩ := a
  let r := clip (2 * (s : ℝ))
  have he : advanceHeight ((z, s), 1) = 1 + (r : ℝ) := by simp [advanceHeight, r]
  change (if advanceHeight ((z, s), 1) ≤ 1 then stage n (z, clip (advanceHeight ((z, s), 1)))
    else stage (n + 1) (fold z, clip (advanceHeight ((z, s), 1) - 1))) = stage (n + 1) (fold z, r)
  rw [he]
  by_cases ht : (r : ℝ) = 0
  · have htt : r = 0 := Subtype.ext ht
    simp [htt]
  · have ht' : ¬ (1 + (r : ℝ) ≤ 1) := by linarith [lt_of_le_of_ne r.2.1 (Ne.symm ht)]
    rw [if_neg ht', add_sub_cancel_left, clip_coe]

theorem homotopic_glued (F : ℕ → Circle × I → I → Space)
    (seam : ∀ n z t, F n (z, 1) t = F (n + 1) (fold z, 0) t)
    (h : ∀ n, Continuous fun p : (Circle × I) × I => F n p.1 p.2)
    (f g : C(Space, Space)) (h0 : ∀ n a, F n a 0 = f (stage n a))
    (h1 : ∀ n a, F n a 1 = g (stage n a)) : f.Homotopic g := by
  refine ⟨{
    toContinuousMap := ⟨fun p => glue (fun n a => F n a p.1) p.2,
      (continuous_glue_params F seam h).comp continuous_swap⟩
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    obtain ⟨⟨n, a⟩, rfl⟩ := assembly_surj x
    exact (glue_stage _ (fun n z => seam n z 0) n a).trans (h0 n a)
  · intro x
    obtain ⟨⟨n, a⟩, rfl⟩ := assembly_surj x
    exact (glue_stage _ (fun n z => seam n z 1) n a).trans (h1 n a)

theorem id_homotopic_shifted : (ContinuousMap.id Space).Homotopic shiftedMap := by
  apply homotopic_glued advance advance_seam continuous_advance
  · exact advance_zero
  · intro n a
    rw [advance_one]
    exact (glue_stage shifted shifted_seam n a).symm

def rayPoint (y : NNReal) : Ambient := (y, 1, 0)

theorem rayPoint_mem (y : NNReal) : rayPoint y ∈ Telescope := by
  let n : ℕ := ⌊(y : ℝ)⌋₊
  have hn : (n : ℝ) ≤ y := Nat.floor_le y.2
  have hn' : (y : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  let t : I := ⟨(y : ℝ) - n, ⟨sub_nonneg.mpr hn, by linarith⟩⟩
  refine mem_iUnion.mpr ⟨n, (1, t), ?_⟩
  dsimp [rayPoint, frame, t]
  simp [sub_add_cancel]

def ray (y : NNReal) : Space := ⟨rayPoint y, rayPoint_mem y⟩

theorem continuous_ray : Continuous ray := by
  apply Continuous.subtype_mk
  unfold rayPoint
  fun_prop

def stageRay (n : ℕ) (s : I) : NNReal := ⟨(n : ℝ) + (s : ℝ), add_nonneg (by positivity) s.2.1⟩

theorem stage_one_angle (n : ℕ) (s : I) : stage n (1, s) = ray (stageRay n s) := by
  apply Subtype.ext
  simp [stage, frame, ray, rayPoint, stageRay]
  rfl

def angleAt (z : Circle) (t : I) : Circle := Circle.exp ((1 - (t : ℝ)) * angle z)

@[simp] theorem angleAt_zero (z : Circle) : angleAt z 0 = fold z := by simp [angleAt, fold]
@[simp] theorem angleAt_one (z : Circle) : angleAt z 1 = 1 := by simp [angleAt]

theorem continuous_angleAt : Continuous fun p : Circle × I => angleAt p.1 p.2 := by
  unfold angleAt
  have ha := continuous_angle.comp (continuous_fst : Continuous (Prod.fst : Circle × I → Circle))
  exact Circle.exp.continuous.comp (by fun_prop)

/-- Contract the angular maps using their real lifts. At the top, interpolate the lifts to match
the next stage’s bottom boundary. -/
def stretch (n : ℕ) (a : Circle × I) (t : I) : Space :=
  let u := 2 * (a.2 : ℝ)
  if u ≤ 1 then stage (n + 1) (angleAt a.1 t, clip u)
  else stage (n + 1 + 1) (Circle.exp ((2 - u) * angle (angleAt a.1 t) +
          (u - 1) * ((1 - (t : ℝ)) * angle (fold a.1))), 0)

theorem continuous_circleExp : Continuous (Circle.exp : ℝ → Circle) := Circle.exp.continuous

theorem continuous_stretch (n : ℕ) : Continuous fun p : (Circle × I) × I => stretch n p.1 p.2 := by
  unfold stretch
  have hu : Continuous (fun p : (Circle × I) × I => 2 * (p.1.2 : ℝ)) := by fun_prop
  have hf : Continuous (fun p : (Circle × I) × I => angleAt p.1.1 p.2) :=
    continuous_angleAt.comp (continuous_fst.fst.prodMk continuous_snd)
  have he : Continuous (fun p : (Circle × I) × I => angle (angleAt p.1.1 p.2)) :=
    continuous_angle.comp hf
  have hg : Continuous (fun p : (Circle × I) × I => angle (fold p.1.1)) :=
    continuous_angle.comp (continuous_fold.comp continuous_fst.fst)
  apply Continuous.if_le ((continuous_stage (n + 1)).comp (hf.prodMk (continuous_clip.comp hu)))
    ((continuous_stage (n + 1 + 1)).comp ((continuous_circleExp.comp (by fun_prop)).prodMk
      continuous_const)) hu continuous_const
  intro x hx
  change 2 * (x.1.2 : ℝ) = 1 at hx
  norm_num [hx, fold]

theorem stretch_seam (n : ℕ) (z : Circle) (t : I) :
    stretch n (z, 1) t = stretch (n + 1) (fold z, 0) t := by
  norm_num [stretch, angleAt]

theorem stretch_zero (n : ℕ) (a : Circle × I) : stretch n a 0 = shifted n a := by
  obtain ⟨z,s⟩ := a
  by_cases ht : 2 * (s : ℝ) ≤ 1
  · simp [stretch, shifted, ht]
  · have hc : clip (2 * (s : ℝ)) = 1 := clip_ge_one (le_of_not_ge ht)
    simp only [stretch, ht, if_false, angleAt_zero, (show ((0 : I) : ℝ) = 0 from rfl), sub_zero, one_mul,
      shifted, hc, stage_one]
    rw [show (2 - 2 * (s : ℝ)) * angle (fold z) + (2 * (s : ℝ) - 1) * angle (fold z) =
      angle (fold z) by ring]
    rfl

def onRay (n : ℕ) (a : Circle × I) : NNReal := stageRay (n + 1) (clip (2 * (a.2 : ℝ)))

theorem onRay_seam (n : ℕ) (z : Circle) : onRay n (z, 1) = onRay (n + 1) (fold z, 0) := by
  apply Subtype.ext
  simp [onRay, stageRay, clip_ge_one (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_add]

def collapsedHeight : C(Space, NNReal) := ⟨glue onRay, continuous_glue onRay onRay_seam
  (by
    intro n
    have hc : Continuous (fun a : Circle × I => (clip (2 * (a.2 : ℝ)) : ℝ)) :=
      continuous_subtype_val.comp (continuous_clip.comp (by fun_prop))
    unfold onRay stageRay
    exact (continuous_const.add hc).subtype_mk _)⟩

def collapsedMap : C(Space, Space) := (⟨ray, continuous_ray⟩ : C(NNReal, Space)).comp collapsedHeight

theorem stretch_one (n : ℕ) (a : Circle × I) : stretch n a 1 = ray (onRay n a) := by
  obtain ⟨z,s⟩ := a
  by_cases ht : 2 * (s : ℝ) ≤ 1
  · simp [stretch, ht, onRay, stage_one_angle]
  · have hc : clip (2 * (s : ℝ)) = 1 := clip_ge_one (le_of_not_ge ht)
    simp [stretch, ht, onRay, hc, ← stage_one_angle]

theorem shifted_homotopic_collapsed : shiftedMap.Homotopic collapsedMap := by
  apply homotopic_glued stretch stretch_seam continuous_stretch
  · intro n a
    rw [stretch_zero]
    exact (glue_stage shifted shifted_seam n a).symm
  · intro n a
    rw [stretch_one]
    change _ = ray (glue onRay (stage n a))
    rw [glue_stage onRay onRay_seam]

theorem collapsed_nullhomotopic : collapsedMap.Nullhomotopic := by
  refine ⟨ray 0, ⟨{
    toContinuousMap := ⟨fun p => ray (⟨(1 - (p.1 : ℝ)) *
      (collapsedHeight p.2 : ℝ), mul_nonneg (sub_nonneg.mpr p.1.2.2) (collapsedHeight p.2).2⟩), ?_⟩
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · have hc := collapsedHeight.continuous
    apply continuous_ray.comp
    apply Continuous.subtype_mk
    fun_prop
  · intro x
    change ray (⟨(1 - ((0 : I) : ℝ)) * (collapsedHeight x : ℝ), _⟩) = collapsedMap x
    congr 1
    apply Subtype.ext
    simp
  · intro x
    change ray (⟨(1 - ((1 : I) : ℝ)) * (collapsedHeight x : ℝ), _⟩) = ray 0
    congr 1
    apply Subtype.ext
    simp

instance spaceContractible : ContractibleSpace Space := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  obtain ⟨c, hc⟩ := collapsed_nullhomotopic
  exact ⟨c, (id_homotopic_shifted.trans shifted_homotopic_collapsed).trans hc⟩

end
end S66Telescope


namespace S66Telescope

noncomputable section

open Set Function Topology ComplexConjugate
open scoped unitInterval

def movingDifference (b z : Circle) (s : I) : ℂ := ((z / b : Circle) : ℂ) - (s : ℝ)

theorem continuous_movingDifference (b : Circle) :
    Continuous fun a : Circle × I => movingDifference b a.1 a.2 := by
  unfold movingDifference
  fun_prop

theorem movingDifference_ne_zero {b z : Circle} {s : I} (h : s ≠ 1 ∨ z ≠ b) :
    movingDifference b z s ≠ 0 := by
  intro he
  have hz : ((z / b : Circle) : ℂ) = (s : ℝ) := sub_eq_zero.mp he
  have hs : (s : ℝ) = 1 := by
    have hnorm := congrArg (fun c : ℂ => ‖c‖) hz
    rw [Circle.norm_coe, Complex.norm_of_nonneg s.2.1] at hnorm
    exact hnorm.symm
  have hzb : z = b := by
    have hq : z / b = 1 := Circle.ext (by simpa only [hs, Complex.ofReal_one, Circle.coe_one] using hz)
    exact div_eq_one.mp hq
  exact h.elim (fun h => h (Subtype.ext hs)) (fun h => h hzb)

/-- On a punctured cylinder, this collapses the top edge to 1 and rotates its bottom circle. -/
def pinchValue (b z : Circle) (s : I) : ℂ :=
  -(((z / b : Circle) : ℂ)⁻¹) * (movingDifference b z s / conj (movingDifference b z s))

theorem norm_pinchValue {b z : Circle} {s : I} (h : movingDifference b z s ≠ 0) :
    ‖pinchValue b z s‖ = 1 := by
  simp [pinchValue, Circle.norm_coe, norm_ne_zero_iff.mpr h]

theorem pinchValue_zero (b z : Circle) : pinchValue b z 0 = -((z / b : Circle) : ℂ) := by
  let w := z / b
  have hw : (w : ℂ) ≠ 0 := w.coe_ne_zero
  have he : conj (w : ℂ) = (w : ℂ)⁻¹ := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  change -((w : ℂ)⁻¹) * (((w : ℂ) - ↑((0 : I) : ℝ)) /
    conj ((w : ℂ) - ↑((0 : I) : ℝ))) = -(w : ℂ)
  simp only [(show ((0 : I) : ℝ) = 0 from rfl), Complex.ofReal_zero, sub_zero, he]
  field_simp

theorem pinchValue_one {b z : Circle} (hz : z ≠ b) : pinchValue b z 1 = 1 := by
  let w := z / b
  have hw : (w : ℂ) ≠ 0 := w.coe_ne_zero
  have hw' : movingDifference b z 1 ≠ 0 := movingDifference_ne_zero (Or.inr hz)
  have hv : (w : ℂ) - 1 ≠ 0 := by simpa [movingDifference, w] using hw'
  have he : conj ((w : ℂ) - 1) = -((w : ℂ)⁻¹) * ((w : ℂ) - 1) := by
    rw [map_sub, map_one, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    field_simp
    ring
  have hd : conj ((w : ℂ) - 1) ≠ 0 := by rw [he]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hw)) hv
  change -((w : ℂ)⁻¹) * (((w : ℂ) - ↑((1 : I) : ℝ)) /
    conj ((w : ℂ) - ↑((1 : I) : ℝ))) = 1
  simp only [(show ((1 : I) : ℝ) = 1 from rfl), Complex.ofReal_one]
  rw [← mul_div_assoc, div_eq_iff hd, one_mul, he]

theorem continuousOn_pinchValue (b : Circle) : ContinuousOn
    (fun a : Circle × I => pinchValue b a.1 a.2)
    {a | movingDifference b a.1 a.2 ≠ 0} := by
  have hv := continuous_movingDifference b
  have hc := Complex.continuous_conj.comp hv
  have hw : Continuous (fun a : Circle × I => -(((a.1 / b : Circle) : ℂ)⁻¹)) := by
    simp only [← Circle.coe_inv, ← Circle.coe_neg]
    fun_prop
  unfold pinchValue
  apply hw.continuousOn.mul
  exact hv.continuousOn.div hc.continuousOn (fun a ha => by simpa using ha)

def level (n : ℕ) (z : Circle) : Space := stage n (z, 0)

theorem continuous_level (n : ℕ) : Continuous (level n) :=
  (continuous_stage n).comp (continuous_id.prodMk continuous_const)

@[simp] theorem height_level (n : ℕ) (z : Circle) : height (level n z) = n := by simp [level]

def beforePinch (b z : Circle) (s : I) : ℂ := -((Circle.exp ((s : ℝ) * angle z) / b : Circle) : ℂ)

theorem continuous_beforePinch (b : Circle) :
    Continuous fun a : Circle × I => beforePinch b a.1 a.2 := by
  have ha := continuous_angle.comp (continuous_fst : Continuous (Prod.fst : Circle × I → Circle))
  have harg : Continuous (fun p : Circle × I => (p.2 : ℝ) * angle p.1) := by fun_prop
  have he := continuous_circleExp.comp harg
  unfold beforePinch
  fun_prop

@[simp] theorem beforePinch_zero (b z : Circle) : beforePinch b z 0 = -((b : ℂ)⁻¹) := by
  simp [beforePinch]

@[simp] theorem beforePinch_one (b z : Circle) : beforePinch b z 1 = -((fold z / b : Circle) : ℂ) := by
  simp [beforePinch, fold]

/-- Extend the punctured-cylinder map over the adjacent stage using the lift of `fold`. -/
def punctureStage (i : ℕ) (b : Circle) (n : ℕ) (a : Circle × I) : ℂ :=
  if n + 1 < i then -((b : ℂ)⁻¹)
  else if n + 1 = i then beforePinch b a.1 a.2
  else if n = i then if a.2 = 1 then 1 else pinchValue b a.1 a.2
  else 1

theorem punctureStage_seam (i : ℕ) (b : Circle) (n : ℕ) (z : Circle) :
    punctureStage i b n (z, 1) = punctureStage i b (n + 1) (fold z, 0) := by
  by_cases h₁ : n + 2 < i
  · simp [punctureStage, h₁, show n + 1 < i by omega]
  by_cases h₂ : n + 2 = i
  · simp [punctureStage, h₂, show n + 1 < i by omega]
  by_cases h₃ : n + 1 = i
  · simp [punctureStage, h₃, pinchValue_zero]
  by_cases h₄ : n = i
  · subst n
    simp [punctureStage, show ¬ i + 1 + 1 < i by omega, show i + 1 + 1 ≠ i by omega]
  · simp [punctureStage, h₁, h₂, h₃, h₄, show ¬ n + 1 < i by omega]

theorem punctureStage_of_self (i : ℕ) (b z : Circle) (s : I) :
    punctureStage i b i (z, s) = if s = 1 then 1 else pinchValue b z s := by
  simp [punctureStage]

theorem movingDifference_ne_zero_of_stage {b z c : Circle} {s : I} (i : ℕ)
    (hb : fold b = c) (h : stage i (z, s) ≠ level (i + 1) c) : movingDifference b z s ≠ 0 := by
  apply movingDifference_ne_zero
  by_contra! hbad
  rcases hbad with ⟨rfl, rfl⟩
  exact h (by simp [level, hb])

theorem punctureStage_self_eq {b z c : Circle} {s : I} (i : ℕ)
    (hb : fold b = c) (h : stage i (z, s) ≠ level (i + 1) c) :
    punctureStage i b i (z, s) = pinchValue b z s := by
  rw [punctureStage_of_self]
  split
  · next hs =>
    subst s
    symm
    apply pinchValue_one
    rintro rfl
    exact h (by simp [level, hb])
  · rfl

theorem continuousOn_punctureStage (i n : ℕ) {b c : Circle} (hb : fold b = c) :
    ContinuousOn (punctureStage i b n) {a | stage n a ≠ level (i + 1) c} := by
  by_cases hn : n = i
  · subst n
    apply ContinuousOn.congr ((continuousOn_pinchValue b).mono ?_)
    · rintro ⟨z, s⟩ h
      exact punctureStage_self_eq i hb h
    · rintro ⟨z, s⟩ h
      exact movingDifference_ne_zero_of_stage i hb h
  · unfold punctureStage
    simp only [hn, if_false]
    split
    · exact continuousOn_const
    · split
      · exact (continuous_beforePinch b).continuousOn
      · exact continuousOn_const

theorem norm_punctureStage (i n : ℕ) {b c : Circle} (hb : fold b = c) (a : Circle × I)
    (h : stage n a ≠ level (i + 1) c) : ‖punctureStage i b n a‖ = 1 := by
  obtain ⟨z, s⟩ := a
  by_cases hn : n = i
  · subst n
    rw [punctureStage_self_eq i hb h]
    exact norm_pinchValue (movingDifference_ne_zero_of_stage i hb h)
  · simp only [punctureStage, hn, if_false]
    split
    · simp [Circle.norm_coe]
    · split
      · simp only [beforePinch, norm_neg, Circle.norm_coe]
      · exact norm_one

theorem continuousOn_glue_of_open {Y : Type*} [TopologicalSpace Y] (F : ℕ → Circle × I → Y)
    (seam : ∀ n z, F n (z, 1) = F (n + 1) (fold z, 0)) {U : Set Space} (hU : IsOpen U)
    (h : ∀ n, ContinuousOn (F n) (stage n ⁻¹' U)) : ContinuousOn (glue F) U := by
  rw [assembly_quotient.continuousOn_isOpen_iff hU, continuousOn_iff]
  rintro ⟨n, a⟩ ha V hV hv
  have hv' : F n a ∈ V := by
    simpa only [Function.comp_apply, assembly, glue_stage F seam] using hv
  obtain ⟨W, hW, haW, hWV⟩ := continuousOn_iff.mp (h n) a ha V hV hv'
  refine ⟨Sigma.mk n '' W, isOpenMap_sigmaMk _ hW, ⟨a, haW, rfl⟩, ?_⟩
  rintro x ⟨⟨b, hb, rfl⟩, hx⟩
  simp only [mem_preimage, Function.comp_apply, assembly, glue_stage F seam]
  exact hWV ⟨hb, hx⟩

theorem retraction_punctured (i : ℕ) (c : Circle) :
    ∃ r : C({x : Space // x ≠ level (i + 1) c}, Circle),
      ∀ a ha, r ⟨level i a, ha⟩ = a := by
  obtain ⟨b, hb⟩ := fold_surjective c
  let f := glue (punctureStage i b)
  let U := {x : Space | x ≠ level (i + 1) c}
  have hU : IsOpen U := isOpen_compl_singleton
  have hc : ContinuousOn f U := continuousOn_glue_of_open _ (punctureStage_seam i b) hU
    (fun n => continuousOn_punctureStage i n hb)
  have hf (x : U) : ‖f x‖ = 1 := by
    obtain ⟨⟨n, a⟩, he⟩ := assembly_surj x.val
    change stage n a = x.val at he
    change ‖glue (punctureStage i b) x.val‖ = 1
    rw [← he, glue_stage _ (punctureStage_seam i b)]
    apply norm_punctureStage i n hb a
    rw [he]
    exact x.property
  let F : C(U, Circle) := ⟨fun x => ⟨f x, mem_sphere_zero_iff_norm.mpr (hf x)⟩,
    hc.domRestrict.subtype_mk _⟩
  let r : C(U, Circle) := ⟨fun x => (- F x) * b, by fun_prop⟩
  refine ⟨r, fun a ha => ?_⟩
  apply Circle.ext
  change (- f (level i a)) * (b : ℂ) = (a : ℂ)
  simp only [f, level, glue_stage _ (punctureStage_seam i b), punctureStage_of_self,
    zero_ne_one, if_false, pinchValue_zero, neg_neg, Circle.coe_div, div_mul_cancel₀ _ (Circle.coe_ne_zero b)]

theorem no_compact_telescope_enlargement :
    ¬ ∃ L : Set Space, IsCompact L ∧ Set.range (level 0) ⊆ L ∧ ContractibleSpace L :=
  no_compact_contractible_enlargement level height continuous_height continuous_level height_level
    retraction_punctured

end
end S66Telescope


namespace S66Telescope

noncomputable section

open Set Function Topology
open scoped unitInterval

theorem level_injective (n : ℕ) : Injective (level n) := by
  intro a b hab
  exact congrArg Prod.fst (stage_inj_below_top n n (a, 0) (b, 0) zero_ne_one zero_ne_one hab).2

theorem exact_counterexample.{u} : ¬ (type_of% @OMA.S_mo_362194.main.{u}) := by
  intro h
  let X := ULift.{u} Space
  let e : X ≃ₜ Space := Homeomorph.ulift
  let _ : LocallyPathConnectedSpace X := e.isOpenEmbedding.locallyPathConnectedSpace
  let _ : ContractibleSpace X := e.contractibleSpace
  let g : Circle → X := e.symm ∘ level 0
  let K := range g
  have cg : Continuous g := e.symm.continuous.comp (continuous_level 0)
  have ig : Injective g := e.symm.injective.comp (level_injective 0)
  have emb : IsEmbedding g := (cg.isClosedEmbedding ig).isEmbedding
  have hK : OMA.S_mo_362194.IsPeanoContinuum K := by
    refine ⟨isCompact_range cg, isConnected_range cg, ?_⟩
    let _ : LocallyPathConnectedSpace K := emb.toHomeomorph.symm.isOpenEmbedding.locallyPathConnectedSpace
    infer_instance
  obtain ⟨L, hL, hKL, hLC⟩ := (h X).2 inferInstance K hK
  apply no_compact_telescope_enlargement
  refine ⟨e '' L, hL.image e.continuous, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨g z, hKL (mem_range_self z), ?_⟩
    exact e.apply_symm_apply _
  · let _ : ContractibleSpace L := hLC
    exact (e.image L).symm.contractibleSpace

end
end S66Telescope

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362194.main) :=
  S66Telescope.exact_counterexample
