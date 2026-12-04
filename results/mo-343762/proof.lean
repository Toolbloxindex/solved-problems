import OMAStatements.S_mo_343762

namespace OMA.P_mo_343762

open scoped unitInterval
open OMA.S_mo_343762

noncomputable def hills (t : ℝ) : ℝ :=
  max (min (4 * t) (2 - 4 * t)) (min (8 * t - 4) (8 - 8 * t))

private lemma hills_first {t : ℝ} (ht : t ≤ 1 / 4) : hills t = 4 * t := by
  unfold hills
  have h : min (4 * t) (2 - 4 * t) = 4 * t := min_eq_left (by linarith)
  rw [h, max_eq_left ((min_le_left _ _).trans (by linarith))]

private lemma hills_second {t : ℝ} (hl : 1 / 4 ≤ t) (hr : t ≤ 1 / 2) :
    hills t = 2 - 4 * t := by
  unfold hills
  have h : min (4 * t) (2 - 4 * t) = 2 - 4 * t := min_eq_right (by linarith)
  rw [h, max_eq_left ((min_le_left _ _).trans (by linarith))]

private lemma hills_third {t : ℝ} (hl : 1 / 2 ≤ t) (hr : t ≤ 3 / 4) :
    hills t = 8 * t - 4 := by
  unfold hills
  have h : min (8 * t - 4) (8 - 8 * t) = 8 * t - 4 := min_eq_left (by linarith)
  rw [h, max_eq_right ((min_le_right _ _).trans (by linarith))]

private lemma hills_fourth {t : ℝ} (ht : 3 / 4 ≤ t) (h1 : t ≤ 1) :
    hills t = 8 - 8 * t := by
  unfold hills
  have h : min (8 * t - 4) (8 - 8 * t) = 8 - 8 * t := min_eq_right (by linarith)
  rw [h, max_eq_right ((min_le_right _ _).trans (by linarith))]

private lemma hills_cases (t : ℝ) (h1 : t ≤ 1) :
    (t ≤ 1 / 4 ∧ hills t = 4 * t) ∨
    (1 / 4 ≤ t ∧ t ≤ 1 / 2 ∧ hills t = 2 - 4 * t) ∨
    (1 / 2 ≤ t ∧ t ≤ 3 / 4 ∧ hills t = 8 * t - 4) ∨
    (3 / 4 ≤ t ∧ hills t = 8 - 8 * t) := by
  rcases le_total t (1 / 4) with h₁ | h₁
  · exact Or.inl ⟨h₁, hills_first h₁⟩
  rcases le_total t (1 / 2) with h₂ | h₂
  · exact Or.inr (Or.inl ⟨h₁, h₂, hills_second h₁ h₂⟩)
  rcases le_total t (3 / 4) with h₃ | h₃
  · exact Or.inr (Or.inr (Or.inl ⟨h₂, h₃, hills_third h₂ h₃⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h₃, hills_fourth h₃ h1⟩))

noncomputable def forward : C(I, ℝ) :=
  ⟨fun t => hills t.val, by unfold hills; fun_prop⟩

noncomputable def backward : C(I, ℝ) :=
  forward.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

private lemma symm_lt_symm {a b : I} (h : a < b) :
    unitInterval.symm b < unitInterval.symm a := by
  change (1 : ℝ) - b.val < 1 - a.val
  exact sub_lt_sub_left (show a.val < b.val from h) 1

private lemma exists_ne_of_affine (p : I → ℝ) {a b : I} (hab : a < b)
    {r m k : ℝ} (har : a.val < r) (hm : m ≠ 0)
    (h : ∀ t : I, a ≤ t → t.val ≤ r → p t = m * t.val + k) :
    ∃ c ∈ Set.Icc a b, p c ≠ p a := by
  obtain ⟨x, hax, hx⟩ := exists_between (lt_min (show a.val < b.val from hab) har)
  have hxb := hx.trans_le (min_le_left b.val r)
  have hxr := hx.trans_le (min_le_right b.val r)
  let c : I := ⟨x, (unitInterval.nonneg a).trans hax.le, hxb.le.trans (unitInterval.le_one b)⟩
  refine ⟨c, ⟨hax.le, hxb.le⟩, ?_⟩
  rw [h c hax.le hxr.le, h a le_rfl har.le]
  intro he
  exact hax.ne (mul_left_cancel₀ hm (add_right_cancel he)).symm

private lemma regular_forward : RegularPath forward := by
  intro a b hab
  rcases lt_or_ge a.val (1 / 4) with h₁ | h₁
  · apply exists_ne_of_affine forward hab h₁ (show (4 : ℝ) ≠ 0 by norm_num) (k := 0)
    intro t _ ht
    change hills t.val = 4 * t.val + 0
    rw [add_zero, hills_first ht]
  rcases lt_or_ge a.val (1 / 2) with h₂ | h₂
  · apply exists_ne_of_affine forward hab h₂ (show (-4 : ℝ) ≠ 0 by norm_num) (k := 2)
    intro t hat ht
    change hills t.val = -4 * t.val + 2
    rw [hills_second (h₁.trans (show a.val ≤ t.val from hat)) ht]
    ring
  rcases lt_or_ge a.val (3 / 4) with h₃ | h₃
  · apply exists_ne_of_affine forward hab h₃ (show (8 : ℝ) ≠ 0 by norm_num) (k := -4)
    intro t hat ht
    change hills t.val = 8 * t.val + -4
    rw [hills_third (h₂.trans (show a.val ≤ t.val from hat)) ht, sub_eq_add_neg]
  · have h₄ : a.val < 1 := (show a.val < b.val from hab).trans_le (unitInterval.le_one b)
    apply exists_ne_of_affine forward hab h₄ (show (-8 : ℝ) ≠ 0 by norm_num) (k := 8)
    intro t hat ht
    change hills t.val = -8 * t.val + 8
    rw [hills_fourth (h₃.trans (show a.val ≤ t.val from hat)) ht]
    ring

private lemma regular_backward : RegularPath backward := by
  intro a b hab
  by_cases he : backward b = backward a
  · obtain ⟨c, hc, hne⟩ := regular_forward _ _ (symm_lt_symm hab)
    refine ⟨unitInterval.symm c, ⟨?_, ?_⟩, ?_⟩
    · have h : a.val ≤ 1 - c.val := by
        have hc' : c.val ≤ 1 - a.val := hc.2
        linarith
      exact h
    · have h : 1 - c.val ≤ b.val := by
        have hc' : 1 - b.val ≤ c.val := hc.1
        linarith
      exact h
    · change forward (unitInterval.symm (unitInterval.symm c)) ≠ backward a
      rw [unitInterval.symm_symm, ← he]
      exact hne
  · exact ⟨b, ⟨hab.le, le_rfl⟩, he⟩

private lemma forward_bounds (t : I) : 0 ≤ forward t ∧ forward t ≤ 2 := by
  change 0 ≤ hills t.val ∧ hills t.val ≤ 2
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.le_one t
  rcases hills_cases t.val (unitInterval.le_one t) with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
    constructor <;> linarith

private lemma forward_peak {t : I} (ht : forward t = 2) : t.val = 3 / 4 := by
  change hills t.val = 2 at ht
  rcases hills_cases t.val (unitInterval.le_one t) with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
    linarith

private lemma forward_zero {t : I} (ht : forward t = 0) (h0 : 0 < t.val) (h1 : t.val < 1) :
    t.val = 1 / 2 := by
  change hills t.val = 0 at ht
  rcases hills_cases t.val (unitInterval.le_one t) with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
    linarith

private lemma forward_visits {x y : ℝ} (hx₀ : 0 ≤ x) (hx₂ : x ≤ 2)
    (hy₀ : 0 ≤ y) (hy₂ : y ≤ 2) (hxy : x + y < 4) :
    ∃ c d : I, c < d ∧ forward c = x ∧ forward d = y := by
  let c : I := ⟨1 / 2 + x / 8, by constructor <;> linarith⟩
  let d : I := ⟨1 - y / 8, by constructor <;> linarith⟩
  refine ⟨c, d, ?_, ?_, ?_⟩
  · change 1 / 2 + x / 8 < 1 - y / 8
    linarith
  · change hills (1 / 2 + x / 8) = x
    rw [hills_third (by linarith) (by linarith)]
    ring
  · change hills (1 - y / 8) = y
    rw [hills_fourth (by linarith) (by linarith)]
    ring

private lemma forward_pair_lt {a b : I} (hne : a ≠ b) : forward a + forward b < 4 := by
  have ha := (forward_bounds a).2
  have hb := (forward_bounds b).2
  by_contra! h
  exact hne (Subtype.ext ((forward_peak (by linarith)).trans (forward_peak (by linarith)).symm))

private lemma forward_to_backward : OrderedVisits forward backward := by
  intro a b hab
  obtain ⟨c, d, hcd, hc, hd⟩ := forward_visits (forward_bounds b).1 (forward_bounds b).2
    (forward_bounds a).1 (forward_bounds a).2 (forward_pair_lt hab.ne.symm)
  refine ⟨unitInterval.symm d, unitInterval.symm c, symm_lt_symm hcd, ?_, ?_⟩
  · change forward (unitInterval.symm (unitInterval.symm d)) = forward a
    rwa [unitInterval.symm_symm]
  · change forward (unitInterval.symm (unitInterval.symm c)) = forward b
    rwa [unitInterval.symm_symm]

private lemma backward_to_forward : OrderedVisits backward forward := by
  intro a b hab
  exact forward_visits (forward_bounds (unitInterval.symm a)).1
    (forward_bounds (unitInterval.symm a)).2 (forward_bounds (unitInterval.symm b)).1
    (forward_bounds (unitInterval.symm b)).2 (forward_pair_lt (symm_lt_symm hab).ne.symm)

private noncomputable def forward_fiber_equiv (y : ℝ) :
    {t : I // forward t = y} ≃ {t : I // backward t = y} where
  toFun t := ⟨unitInterval.symm t.val, by
    change forward (unitInterval.symm (unitInterval.symm t.val)) = y
    rw [unitInterval.symm_symm]
    exact t.property⟩
  invFun t := ⟨unitInterval.symm t.val, t.property⟩
  left_inv t := Subtype.ext (unitInterval.symm_symm t.val)
  right_inv t := Subtype.ext (unitInterval.symm_symm t.val)

private lemma no_increasing_reparam :
    ¬ ∃ e : I ≃ₜ I, StrictMono e ∧ ∀ t, forward t = backward (e t) := by
  rintro ⟨e, he, h⟩
  let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let k : I := ⟨3 / 4, by constructor <;> norm_num⟩
  have hm : forward m = 0 := by
    change hills (1 / 2) = 0
    rw [hills_third (by norm_num) (by norm_num)]
    norm_num
  have hk : forward k = 2 := by
    change hills (3 / 4) = 2
    rw [hills_third (by norm_num) (by norm_num)]
    norm_num
  have hem₀ : 0 < (e m).val := (unitInterval.nonneg (e 0)).trans_lt
    (show (e 0).val < (e m).val from he (show (0 : I) < m by change (0 : ℝ) < 1 / 2; norm_num))
  have hem₁ : (e m).val < 1 :=
    (show (e m).val < (e 1).val from he (show m < (1 : I) by change (1 / 2 : ℝ) < 1; norm_num)).trans_le
      (unitInterval.le_one (e 1))
  have hem : (1 : ℝ) - (e m).val = 1 / 2 :=
    forward_zero ((h m).symm.trans hm) (by change 0 < 1 - (e m).val; linarith)
      (by change (1 : ℝ) - (e m).val < 1; linarith)
  have hek : (1 : ℝ) - (e k).val = 3 / 4 :=
    forward_peak ((h k).symm.trans hk)
  have hmk : (e m).val < (e k).val := he (show m < k by change (1 / 2 : ℝ) < 3 / 4; norm_num)
  linarith

end OMA.P_mo_343762

open OMA.P_mo_343762 in
theorem OMA.solution : type_of% @OMA.S_mo_343762.main := by
  refine ⟨forward, backward, regular_forward, regular_backward, ?_, ?_, ?_,
    fun y => ⟨forward_fiber_equiv y⟩, forward_to_backward, backward_to_forward,
    no_increasing_reparam⟩
  · change forward 0 = forward (unitInterval.symm 0)
    rw [unitInterval.symm_zero]
    change hills 0 = hills 1
    rw [hills_first (t := 0) (by norm_num), hills_fourth (t := 1) (by norm_num) le_rfl]
    norm_num
  · change forward 1 = forward (unitInterval.symm 1)
    rw [unitInterval.symm_one]
    change hills 1 = hills 0
    rw [hills_first (t := 0) (by norm_num), hills_fourth (t := 1) (by norm_num) le_rfl]
    norm_num
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t, congrArg forward (unitInterval.symm_symm t)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t, rfl⟩
