import OMAStatements.S_mo_114059

open Set MeasureTheory Filter Function

theorem mo114059_left_expansion {f : ℝ → ℝ} {d : ℝ}
    (hcv : ConvexOn ℝ (Icc 0 (1 / 2)) f)
    (hd : HasDerivWithinAt f d unitInterval 0) :
    ∀ ⦃x y : ℝ⦄, x ∈ Icc 0 (1 / 2) → y ∈ Icc 0 (1 / 2) →
      x ≤ y → d * (y - x) ≤ f y - f x := by
  intro x y hx hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hz : (0 : ℝ) ∈ Icc 0 (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hy0 : 0 < y := hx.1.trans_lt hxy
  have hds := hd.mono (show Icc 0 (1 / 2 : ℝ) ⊆ unitInterval from
    fun t ht => ⟨ht.1, ht.2.trans (by norm_num)⟩)
  have hs₀ := hcv.le_slope_of_hasDerivWithinAt hz hy hy0 hds
  have hs₁ := hcv.slope_mono hy (show 0 ∈ Icc 0 (1 / 2) \ {y} from
    ⟨hz, hy0.ne⟩) (show x ∈ Icc 0 (1 / 2) \ {y} from ⟨hx, hxy.ne⟩) hx.1
  rw [slope_comm] at hs₀
  rw [slope_comm f y x] at hs₁
  have ht' := hs₀.trans hs₁
  rw [slope_def_field] at ht'
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp ht'

theorem mo114059_inverse {f : ℝ → ℝ} {d : ℝ}
    (hmono : StrictMonoOn f (Icc 0 (1 / 2))) (hzero : f 0 = 0)
    (hmid : f (1 / 2) = 1) (hcont : ContinuousOn f unitInterval)
    (hcv : ConvexOn ℝ (Icc 0 (1 / 2)) f)
    (hd : HasDerivWithinAt f d unitInterval 0) (hd₁ : 1 < d) :
    ∃ g : ℝ → ℝ, MapsTo g unitInterval (Icc 0 (1 / 2)) ∧
      (∀ y ∈ unitInterval, f (g y) = y) ∧
      StrictMonoOn g unitInterval ∧ ConcaveOn ℝ unitInterval g ∧
      (∀ ⦃x y : ℝ⦄, x ∈ unitInterval → y ∈ unitInterval → x ≤ y →
        g y - g x ≤ d⁻¹ * (y - x)) := by
  have half : Icc (0 : ℝ) (1 / 2) ⊆ unitInterval :=
    fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hsurj : SurjOn f (Icc 0 (1 / 2)) unitInterval := by
    intro x hx
    apply intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (hcont.mono half)
    rwa [hzero, hmid]
  choose g hg hgInv using fun y (hy : y ∈ unitInterval) => hsurj hy
  classical
  let G (y : ℝ) : ℝ := if h : y ∈ unitInterval then g y h else 0
  have hG : MapsTo G unitInterval (Icc 0 (1 / 2)) := by
    intro y hy
    dsimp only [G]
    rw [dif_pos hy]
    exact hg y hy
  have hGi : ∀ y ∈ unitInterval, f (G y) = y := by
    intro y hy
    dsimp only [G]
    rw [dif_pos hy]
    exact hgInv y hy
  have hm : StrictMonoOn G unitInterval := by
    intro x hx y hy hxy
    by_contra! h
    have := hmono.monotoneOn (hG hy) (hG hx) h
    rw [hGi x hx, hGi y hy] at this
    exact hxy.not_ge this
  refine ⟨G, hG, hGi, hm, ⟨convex_Icc 0 1, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    have ht := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
    have hs := hcv.1 (hG hx) (hG hy) ha hb hab
    have hh := hcv.2 (hG hx) (hG hy) ha hb hab
    rw [hGi x hx, hGi y hy] at hh
    by_contra! h
    have hh' := hmono (hG ht) hs h
    rw [hGi _ ht] at hh'
    exact hh'.not_ge hh
  · intro x y hx hy hxy
    have h := mo114059_left_expansion hcv hd (hG hx) (hG hy) (hm.monotoneOn hx hy hxy)
    rw [hGi x hx, hGi y hy] at h
    rw [← div_eq_inv_mul, le_div_iff₀ (by linarith : 0 < d)]
    simpa [mul_comm] using h

namespace Mo114059

abbrev J := unitInterval

theorem zJ : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
theorem oJ : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
theorem midJ : (1 / 2 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩

theorem between {l r x : ℝ} (hl : l ∈ J) (hr : r ∈ J)
    (hx : x ∈ Icc l r) : x ∈ J :=
  ⟨hl.1.trans hx.1, hx.2.trans hr.2⟩

noncomputable def sec (F : ℝ → ℝ) (x y : ℝ) := (F y - F x) / (y - x)

-- A monotone control bounds the oscillation of secant slopes inside each interval.
def Osc (K : ℝ → ℝ → ℝ) (W : ℝ → ℝ) : Prop :=
  MonotoneOn W J ∧
  ∀ ⦃l r x y u v : ℝ⦄, l ∈ J → r ∈ J →
    x ∈ Icc l r → y ∈ Icc l r → u ∈ Icc l r → v ∈ Icc l r →
    x < y → u < v → |K x y - K u v| ≤ W r - W l

def pull (B F : ℝ → ℝ) (x : ℝ) := |F (B x) - F (B 0)|

def transfer (g F : ℝ → ℝ) (x : ℝ) :=
  F (g x) - F 0 + (F 1 - F (1 - g x))

structure Branch (B : ℝ → ℝ) : Prop where
  maps : MapsTo B J J
  ord : StrictMonoOn B J ∨ StrictAntiOn B J

def lo (B : ℝ → ℝ) (x y : ℝ) := min (B x) (B y)
def hi (B : ℝ → ℝ) (x y : ℝ) := max (B x) (B y)

theorem Branch.endpoints {B : ℝ → ℝ} (hB : Branch B)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    lo B x y ∈ J ∧ hi B x y ∈ J := by
  rcases le_total (B x) (B y) with h | h
  · simpa [lo, hi, min_eq_left h, max_eq_right h] using And.intro (hB.maps hx) (hB.maps hy)
  · simpa [lo, hi, min_eq_right h, max_eq_left h] using And.intro (hB.maps hy) (hB.maps hx)

theorem Branch.lt {B : ℝ → ℝ} (hB : Branch B)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) : lo B x y < hi B x y := by
  rcases hB.ord with h | h
  · have hb := h hx hy hxy
    simpa [lo, hi, min_eq_left hb.le, max_eq_right hb.le] using hb
  · have hb := h hx hy hxy
    simpa [lo, hi, min_eq_right hb.le, max_eq_left hb.le] using hb

theorem Branch.image_mem {B : ℝ → ℝ} (hB : Branch B)
    {l r x : ℝ} (hl : l ∈ J) (hr : r ∈ J) (hx : x ∈ Icc l r) :
    B x ∈ Icc (lo B l r) (hi B l r) := by
  have hxJ := between hl hr hx
  rcases hB.ord with h | h
  · exact ⟨(min_le_left _ _).trans (h.monotoneOn hl hxJ hx.1),
      (h.monotoneOn hxJ hr hx.2).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (h.antitoneOn hxJ hr hx.2),
      (h.antitoneOn hl hxJ hx.1).trans (le_max_left _ _)⟩

theorem Branch.image_ends {B : ℝ → ℝ} (hB : Branch B)
    {l r x y : ℝ} (hl : l ∈ J) (hr : r ∈ J) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    lo B x y ∈ Icc (lo B l r) (hi B l r) ∧
    hi B x y ∈ Icc (lo B l r) (hi B l r) := by
  have hx' := hB.image_mem hl hr hx
  have hy' := hB.image_mem hl hr hy
  rcases le_total (B x) (B y) with h | h
  · simpa [lo, hi, min_eq_left h, max_eq_right h] using And.intro hx' hy'
  · simpa [lo, hi, min_eq_right h, max_eq_left h] using And.intro hy' hx'

theorem Branch.comp {B D : ℝ → ℝ} (hB : Branch B) (hD : Branch D) :
    Branch (B ∘ D) := by
  refine ⟨hB.maps.comp hD.maps, ?_⟩
  rcases hB.ord with hB | hB <;> rcases hD.ord with hD' | hD'
  · exact Or.inl (hB.comp hD' hD.maps)
  · exact Or.inr (hB.comp_strictAntiOn hD' hD.maps)
  · exact Or.inr (hB.comp_strictMonoOn hD' hD.maps)
  · exact Or.inl (hB.comp hD' hD.maps)

theorem Branch.pull_diff {B F : ℝ → ℝ} (hB : Branch B) (hF : MonotoneOn F J)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) :
    pull B F y - pull B F x = F (hi B x y) - F (lo B x y) := by
  rcases hB.ord with h | h
  · have hh := h.monotoneOn
    have H := hh hx hy hxy
    have Hx := hF (hB.maps zJ) (hB.maps hx) (hh zJ hx hx.1)
    have Hy := hF (hB.maps zJ) (hB.maps hy) (hh zJ hy hy.1)
    simp only [pull, lo, hi, min_eq_left H, max_eq_right H, abs_of_nonneg (sub_nonneg.mpr Hx),
      abs_of_nonneg (sub_nonneg.mpr Hy)]
    ring
  · have hh := h.antitoneOn
    have H := hh hx hy hxy
    have Hx := hF (hB.maps hx) (hB.maps zJ) (hh zJ hx hx.1)
    have Hy := hF (hB.maps hy) (hB.maps zJ) (hh zJ hy hy.1)
    simp only [pull, lo, hi, min_eq_right H, max_eq_left H, abs_of_nonpos (sub_nonpos.mpr Hx),
      abs_of_nonpos (sub_nonpos.mpr Hy)]
    ring

theorem Branch.pull_mono {B F : ℝ → ℝ} (hB : Branch B) (hF : MonotoneOn F J) :
    MonotoneOn (pull B F) J := by
  intro x hx y hy hxy
  apply sub_nonneg.mp
  rw [hB.pull_diff hF hx hy hxy]
  exact sub_nonneg.mpr (hF (hB.endpoints hx hy).1 (hB.endpoints hx hy).2
    ((min_le_left _ _).trans (le_max_left _ _)))

theorem sec_nonneg {F : ℝ → ℝ} (hF : MonotoneOn F J)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) : 0 ≤ sec F x y :=
  div_nonneg (sub_nonneg.mpr (hF hx hy hxy.le)) (sub_nonneg.mpr hxy.le)

theorem abs_sec_eq (B : ℝ → ℝ) {x y : ℝ} (hxy : x < y) :
    |sec B x y| = (hi B x y - lo B x y) / (y - x) := by
  rw [sec, abs_div, abs_of_pos (sub_pos.mpr hxy)]
  rcases le_total (B x) (B y) with h | h
  · simp [lo, hi, min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  · simp [lo, hi, min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]

theorem Branch.pull_sec {B F : ℝ → ℝ} (hB : Branch B) (hF : MonotoneOn F J)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
    sec (pull B F) x y = |sec B x y| * sec F (lo B x y) (hi B x y) := by
  have h := hB.lt hx hy hxy
  rw [abs_sec_eq B hxy]
  unfold sec
  rw [hB.pull_diff hF hx hy hxy.le]
  field_simp [ne_of_gt (sub_pos.mpr h), ne_of_gt (sub_pos.mpr hxy)]

theorem Branch.abs_sec_comp {B D : ℝ → ℝ} (hD : Branch D)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
    |sec (B ∘ D) x y| = |sec D x y| * |sec B (lo D x y) (hi D x y)| := by
  have hn := ne_of_gt (sub_pos.mpr (hD.lt hx hy hxy))
  rw [abs_sec_eq D hxy]
  simp only [sec, Function.comp_apply, abs_div, abs_of_pos (sub_pos.mpr hxy),
    abs_of_pos (sub_pos.mpr (hD.lt hx hy hxy))]
  have hh : |B (D y) - B (D x)| = |B (hi D x y) - B (lo D x y)| := by
    rcases le_total (D x) (D y) with h | h
    · simp [lo, hi, min_eq_left h, max_eq_right h]
    · simp [lo, hi, min_eq_right h, max_eq_left h, abs_sub_comm]
  rw [hh]
  field_simp [hn, ne_of_gt (sub_pos.mpr hxy)]

theorem product_osc {a b c d P Q : ℝ}
    (ha : 0 ≤ a) (haP : a ≤ P) (hd : 0 ≤ d) (hdQ : d ≤ Q) :
    |a * b - c * d| ≤ P * |b - d| + Q * |a - c| := by
  calc
    |a * b - c * d| = |a * (b - d) + (a - c) * d| := by ring_nf
    _ ≤ |a * (b - d)| + |(a - c) * d| := abs_add_le _ _
    _ = a * |b - d| + d * |a - c| := by rw [abs_mul, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg hd, mul_comm |a - c|]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right haP (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hdQ (abs_nonneg _))

structure Control (B : ℝ → ℝ) (p A : ℝ) : Prop where
  branch : Branch B
  cap : ∀ ⦃x y : ℝ⦄, x ∈ J → y ∈ J → x < y → |sec B x y| ≤ p
  osc : ∃ W, Osc (fun x y => |sec B x y|) W ∧ W 1 - W 0 ≤ A

theorem Control.comp {B D : ℝ → ℝ} {p q A C : ℝ}
    (hB : Control B p A) (hD : Control D q C) :
    Control (B ∘ D) (q * p) (q * A + p * C) := by
  have hp := (abs_nonneg _).trans (hB.cap zJ oJ zero_lt_one)
  have hq := (abs_nonneg _).trans (hD.cap zJ oJ zero_lt_one)
  obtain ⟨W, hW, hWA⟩ := hB.osc
  obtain ⟨U, hU, hUC⟩ := hD.osc
  refine ⟨hB.branch.comp hD.branch, ?_, ?_⟩
  · intro x y hx hy hxy
    rw [hD.branch.abs_sec_comp hx hy hxy]
    exact mul_le_mul (hD.cap hx hy hxy)
      (hB.cap (hD.branch.endpoints hx hy).1 (hD.branch.endpoints hx hy).2
        (hD.branch.lt hx hy hxy))
      (abs_nonneg _) hq
  · refine ⟨fun x => q * pull D W x + p * U x, ⟨?_, ?_⟩, ?_⟩
    · intro l hl r hr hlr
      exact add_le_add (mul_le_mul_of_nonneg_left (hD.branch.pull_mono hW.1 hl hr hlr) hq)
        (mul_le_mul_of_nonneg_left (hU.1 hl hr hlr) hp)
    · intro l r x y u v hl hr hx hy hu hv hxy huv
      have hX := hD.branch.image_ends hl hr hx hy
      have hY := hD.branch.image_ends hl hr hu hv
      have hE := hD.branch.endpoints hl hr
      have hlr := hx.1.trans (lt_of_lt_of_le hxy hy.2).le
      have hxyJ := fun {t} (ht : t ∈ Icc l r) => between hl hr ht
      dsimp only
      rw [hD.branch.abs_sec_comp (hxyJ hx) (hxyJ hy) hxy,
        hD.branch.abs_sec_comp (hxyJ hu) (hxyJ hv) huv]
      calc
        _ ≤ q * abs (abs (sec B (lo D x y) (hi D x y)) - abs (sec B (lo D u v) (hi D u v))) +
            p * abs (abs (sec D x y) - abs (sec D u v)) :=
          product_osc (abs_nonneg _) (hD.cap (hxyJ hx) (hxyJ hy) hxy) (abs_nonneg _)
            (hB.cap (hD.branch.endpoints (hxyJ hu) (hxyJ hv)).1
              (hD.branch.endpoints (hxyJ hu) (hxyJ hv)).2
              (hD.branch.lt (hxyJ hu) (hxyJ hv) huv))
        _ ≤ q * (W (hi D l r) - W (lo D l r)) + p * (U r - U l) :=
          add_le_add (mul_le_mul_of_nonneg_left (hW.2 hE.1 hE.2 hX.1 hX.2 hY.1 hY.2
            (hD.branch.lt (hxyJ hx) (hxyJ hy) hxy)
            (hD.branch.lt (hxyJ hu) (hxyJ hv) huv)) hq)
            (mul_le_mul_of_nonneg_left (hU.2 hl hr hx hy hu hv hxy huv) hp)
        _ = _ := by rw [← hD.branch.pull_diff hW.1 hl hr hlr]; ring
    · dsimp only
      have hE := hD.branch.endpoints zJ oJ
      have hdiff : W (hi D 0 1) - W (lo D 0 1) ≤ A := by
        have h1 := hW.1 hE.2 oJ hE.2.2
        have h0 := hW.1 zJ hE.1 hE.1.1
        linarith
      rw [show (q * pull D W 1 + p * U 1) - (q * pull D W 0 + p * U 0) =
        q * (pull D W 1 - pull D W 0) + p * (U 1 - U 0) by ring,
        hD.branch.pull_diff hW.1 zJ oJ zero_le_one]
      exact add_le_add (mul_le_mul_of_nonneg_left hdiff hq)
        (mul_le_mul_of_nonneg_left hUC hp)

def ref (g : ℝ → ℝ) (x : ℝ) := 1 - g x

structure Pair (g : ℝ → ℝ) (q : ℝ) : Prop where
  left : Control g q q
  right : Control (ref g) q q
  zero : g 0 = 0
  one : g 1 = 1 / 2

theorem concave_control {g : ℝ → ℝ} {q : ℝ}
    (hg : MapsTo g J (Icc 0 (1 / 2))) (hg' : StrictMonoOn g J)
    (hc : ConcaveOn ℝ J g)
    (hq : 0 ≤ q)
    (hcap : ∀ ⦃x y : ℝ⦄, x ∈ J → y ∈ J → x ≤ y → g y - g x ≤ q * (y - x))
    (h0 : g 0 = 0) (h1 : g 1 = 1 / 2) : Pair g q := by
  have cap : ∀ ⦃x y : ℝ⦄, x ∈ J → y ∈ J → x < y → sec g x y ≤ q :=
    by
      intro x y hx hy hxy
      exact (div_le_iff₀ (sub_pos.mpr hxy)).mpr (hcap hx hy hxy.le)
  let S (x : ℝ) : Set ℝ := insert 0 {t | ∃ y ∈ J, x < y ∧ t = sec g x y}
  let w (x : ℝ) := sSup (S x)
  have Sb {x} (hx : x ∈ J) : BddAbove (S x) := by
    refine ⟨q, ?_⟩
    rintro t (he | ⟨y, hy, hxy, rfl⟩)
    · simpa only [mem_singleton_iff.mp he] using hq
    · exact cap hx hy hxy
  have Sw0 (x : ℝ) : 0 ∈ S x := mem_insert _ _
  have wnon {x} (hx : x ∈ J) : 0 ≤ w x := le_csSup (Sb hx) (Sw0 x)
  have wcap {x} (hx : x ∈ J) : w x ≤ q := by
    apply csSup_le ⟨0, Sw0 x⟩
    rintro t (he | ⟨y, hy, hxy, rfl⟩)
    · simpa only [mem_singleton_iff.mp he] using hq
    · exact cap hx hy hxy
  have sec_le {x y} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) : sec g x y ≤ w x :=
    le_csSup (Sb hx) (Or.inr ⟨y, hy, hxy, rfl⟩)
  have w_le {x y} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) : w y ≤ sec g x y := by
    apply csSup_le ⟨0, Sw0 y⟩
    rintro t (he | ⟨z, hz, hyz, rfl⟩)
    · simpa only [mem_singleton_iff.mp he] using sec_nonneg hg'.monotoneOn hx hy hxy
    · have h := hc.slope_anti hy
        (show x ∈ J \ {y} from ⟨hx, hxy.ne⟩)
        (show z ∈ J \ {y} from ⟨hz, hyz.ne'⟩) (hxy.trans hyz).le
      rw [slope_comm g y x] at h
      simpa only [slope_def_field, sec] using h
  have wa : AntitoneOn w J := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    · exact (w_le hx hy hxy).trans (sec_le hx hy hxy)
  have hO : Osc (fun x y => |sec g x y|) (fun x => -w x) := by
    refine ⟨fun x hx y hy hxy => neg_le_neg (wa hx hy hxy), ?_⟩
    intro l r x y u v hl hr hx hy hu hv hxy huv
    have X := between hl hr hx
    have Y := between hl hr hy
    have U := between hl hr hu
    have V := between hl hr hv
    dsimp only
    rw [abs_of_nonneg (sec_nonneg hg'.monotoneOn X Y hxy),
      abs_of_nonneg (sec_nonneg hg'.monotoneOn U V huv), abs_le]
    constructor <;>
      linarith [sec_le X Y hxy, (wa hl X hx.1), w_le U V huv, wa V hr hv.2,
        sec_le U V huv, wa hl U hu.1, w_le X Y hxy, wa Y hr hy.2]
  have hbudget : -w 1 - -w 0 ≤ q := by linarith [wcap zJ, wnon oJ]
  have gmaps : MapsTo g J J := fun _ hx => ⟨(hg hx).1, (hg hx).2.trans (by norm_num)⟩
  have rmaps : MapsTo (ref g) J J := by
    intro x hx
    exact ⟨sub_nonneg.mpr (gmaps hx).2, sub_le_self _ (gmaps hx).1⟩
  have rsec (x y : ℝ) : |sec (ref g) x y| = |sec g x y| := by
    rw [show sec (ref g) x y = -sec g x y by
      unfold sec ref
      rw [← neg_div]
      congr 1
      ring, abs_neg]
  refine ⟨⟨⟨gmaps, Or.inl hg'⟩, ?_, ⟨_, hO, hbudget⟩⟩,
    ⟨⟨rmaps, Or.inr ?_⟩, ?_, ?_⟩, h0, h1⟩
  · intro x y hx hy hxy
    rw [abs_of_nonneg (sec_nonneg hg'.monotoneOn hx hy hxy)]
    exact cap hx hy hxy
  · intro x hx y hy hxy
    exact sub_lt_sub_left (hg' hx hy hxy) 1
  · intro x y hx hy hxy
    rw [rsec, abs_of_nonneg (sec_nonneg hg'.monotoneOn hx hy hxy)]
    exact cap hx hy hxy
  · refine ⟨fun x => -w x, ⟨hO.1, ?_⟩, hbudget⟩
    intro l r x y u v hl hr hx hy hu hv hxy huv
    simpa only [rsec] using hO.2 hl hr hx hy hu hv hxy huv

theorem Branch.pull_diff_abs {B F : ℝ → ℝ} (hB : Branch B)
    (hF : MonotoneOn F J) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) :
    pull B F y - pull B F x = |F (B y) - F (B x)| := by
  rw [hB.pull_diff hF hx hy hxy]
  rcases le_total (B x) (B y) with h | h
  · simp [lo, hi, min_eq_left h, max_eq_right h,
      abs_of_nonneg (sub_nonneg.mpr (hF (hB.maps hx) (hB.maps hy) h))]
  · simp [lo, hi, min_eq_right h, max_eq_left h,
      abs_of_nonpos (sub_nonpos.mpr (hF (hB.maps hy) (hB.maps hx) h))]

theorem Pair.pull_split {g B F : ℝ → ℝ} {q : ℝ} (hg : Pair g q)
    (hB : Branch B) (hF : MonotoneOn F J) {x : ℝ} (hx : x ∈ J) :
    transfer g (pull B F) x = pull (B ∘ g) F x + pull (B ∘ ref g) F x := by
  have hR := hg.right.branch.maps hx
  unfold transfer
  rw [show (1 - g x) = ref g x from rfl, hB.pull_diff_abs hF hR oJ hR.2]
  simp [pull, hg.zero, ref, abs_sub_comm (F (B 1)) (F (B (1 - g x)))]

theorem Pair.split_end {g B W : ℝ → ℝ} {q : ℝ} (hg : Pair g q) (hB : Branch B) :
    (W (hi (B ∘ g) 0 1) - W (lo (B ∘ g) 0 1)) +
      (W (hi (B ∘ ref g) 0 1) - W (lo (B ∘ ref g) 0 1)) =
      W (hi B 0 1) - W (lo B 0 1) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rcases hB.ord with h | h
  · have H0 := h.monotoneOn zJ midJ h0
    have H1 := h.monotoneOn midJ oJ h1
    simp only [lo, hi, Function.comp_apply, ref, hg.zero, hg.one, sub_zero, hh,
      min_eq_left H0, max_eq_right H0, min_eq_right H1, max_eq_left H1,
      min_eq_left (H0.trans H1), max_eq_right (H0.trans H1)]
    ring
  · have H0 := h.antitoneOn zJ midJ h0
    have H1 := h.antitoneOn midJ oJ h1
    simp only [lo, hi, Function.comp_apply, ref, hg.zero, hg.one, sub_zero, hh,
      min_eq_right H0, max_eq_left H0, min_eq_left H1, max_eq_right H1,
      min_eq_right (H1.trans H0), max_eq_left (H1.trans H0)]
    ring

theorem Control.leaf {B : ℝ → ℝ} {p A : ℝ} (hB : Control B p A) :
    ∃ C ≥ 0, ∀ {F V : ℝ → ℝ}, MonotoneOn F J → Osc (sec F) V →
      ∃ W, Osc (sec (pull B F)) W ∧
        W 1 - W 0 ≤ (p + A) * (V (hi B 0 1) - V (lo B 0 1)) +
          C * (F (hi B 0 1) - F (lo B 0 1)) := by
  obtain ⟨U, hU, hUA⟩ := hB.osc
  have hB' := hB.branch
  have hp := (abs_nonneg _).trans (hB.cap zJ oJ zero_lt_one)
  have hA := (sub_nonneg.mpr (hU.1 zJ oJ zero_le_one)).trans hUA
  let l := lo B 0 1
  let r := hi B 0 1
  have lr : l < r := hB'.lt zJ oJ zero_lt_one
  have hE := hB'.endpoints zJ oJ
  refine ⟨A / (r - l), div_nonneg hA (sub_nonneg.mpr lr.le), ?_⟩
  intro F V hF hV
  let P := sec F l r + (V r - V l)
  have hP : 0 ≤ P := add_nonneg (sec_nonneg hF hE.1 hE.2 lr)
      (sub_nonneg.mpr (hV.1 hE.1 hE.2 lr.le))
  have cap {x y} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
      sec F (lo B x y) (hi B x y) ≤ P := by
    have H := hB'.image_ends zJ oJ hx hy
    have h := hV.2 hE.1 hE.2 H.1 H.2 ⟨le_rfl, lr.le⟩ ⟨lr.le, le_rfl⟩
      (hB'.lt hx hy hxy) lr
    dsimp [P]
    linarith [(abs_le.mp h).2]
  refine ⟨fun x => p * pull B V x + P * U x, ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    exact add_le_add (mul_le_mul_of_nonneg_left (hB'.pull_mono hV.1 ha hb hab) hp)
      (mul_le_mul_of_nonneg_left (hU.1 ha hb hab) hP)
  · intro a b x y u v ha hb hx hy hu hv hxy huv
    have X := between ha hb hx
    have Y := between ha hb hy
    have U' := between ha hb hu
    have V' := between ha hb hv
    have he := hB'.endpoints ha hb
    have hX := hB'.image_ends ha hb hx hy
    have hY := hB'.image_ends ha hb hu hv
    have hab := hx.1.trans (hxy.le.trans hy.2)
    rw [hB'.pull_sec hF X Y hxy, hB'.pull_sec hF U' V' huv]
    calc
      _ ≤ p * |sec F (lo B x y) (hi B x y) - sec F (lo B u v) (hi B u v)| +
          P * abs (abs (sec B x y) - abs (sec B u v)) :=
        product_osc (abs_nonneg _) (hB.cap X Y hxy)
          (sec_nonneg hF (hB'.endpoints U' V').1 (hB'.endpoints U' V').2
            (hB'.lt U' V' huv)) (cap U' V' huv)
      _ ≤ p * (V (hi B a b) - V (lo B a b)) + P * (U b - U a) :=
        add_le_add (mul_le_mul_of_nonneg_left (hV.2 he.1 he.2 hX.1 hX.2 hY.1 hY.2
          (hB'.lt X Y hxy) (hB'.lt U' V' huv)) hp)
          (mul_le_mul_of_nonneg_left (hU.2 ha hb hx hy hu hv hxy huv) hP)
      _ = _ := by dsimp only; rw [← hB'.pull_diff hV.1 ha hb hab]; ring
  · change p * pull B V 1 + P * U 1 - (p * pull B V 0 + P * U 0) ≤ _
    have hh := mul_le_mul_of_nonneg_left hUA hP
    have hh' := hB'.pull_diff hV.1 zJ oJ zero_le_one
    change pull B V 1 - pull B V 0 = V r - V l at hh'
    have hprod : A * sec F l r = (A / (r - l)) * (F r - F l) := by
      unfold sec
      ring
    dsimp only [P] at hh
    nlinarith only [hh, hh', hprod, congrArg (fun t => p * t) hh']

theorem osc_add_congr {F G H W U : ℝ → ℝ} (hf : Osc (sec F) W) (hg : Osc (sec G) U)
    (hH : ∀ x ∈ J, H x = F x + G x) :
    Osc (sec H) (fun x => W x + U x) := by
  refine ⟨fun x hx y hy hxy => add_le_add (hf.1 hx hy hxy) (hg.1 hx hy hxy), ?_⟩
  intro a b x y u v ha hb hx hy hu hv hxy huv
  have hs {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
      sec H x y = sec F x y + sec G x y := by
    unfold sec
    rw [hH x hx, hH y hy, ← add_div]
    congr 1
    ring
  rw [hs (between ha hb hx) (between ha hb hy), hs (between ha hb hu) (between ha hb hv)]
  calc
    _ = |(sec F x y - sec F u v) + (sec G x y - sec G u v)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ (W b - W a) + (U b - U a) := add_le_add
      (hf.2 ha hb hx hy hu hv hxy huv) (hg.2 ha hb hx hy hu hv hxy huv)
    _ = _ := by ring

def iter (g : ℝ → ℝ) (n : ℕ) (F : ℝ → ℝ) : ℝ → ℝ :=
  (transfer g)^[n] F

theorem iter_succ {g F : ℝ → ℝ} {n : ℕ} : iter g (n + 1) F = iter g n (transfer g F) :=
  Function.iterate_succ_apply _ _ _

theorem iter_succ' {g F : ℝ → ℝ} {n : ℕ} : iter g (n + 1) F = transfer g (iter g n F) :=
  Function.iterate_succ_apply' _ _ _

theorem iter_add_congr {g F G H : ℝ → ℝ} {q : ℝ} (hg : Pair g q)
    (hH : ∀ x ∈ J, H x = F x + G x) (n : ℕ) :
    ∀ x ∈ J, iter g n H x = iter g n F x + iter g n G x := by
  induction n with
  | zero => exact hH
  | succ n ih =>
    intro x hx
    have hr : 1 - g x ∈ J := hg.right.branch.maps hx
    simp only [iter_succ', transfer, ih _ (hg.left.branch.maps hx), ih _ zJ, ih _ oJ,
      ih _ hr]
    ring

-- Each split partitions the image of the parent branch, so endpoint differences telescope.
theorem block_control {g : ℝ → ℝ} {q : ℝ} (hg : Pair g q)
    (n k : ℕ) {B : ℝ → ℝ} (hB : Control B (q ^ k) ((k : ℝ) * q ^ k)) :
    ∃ C ≥ 0, ∀ {F V : ℝ → ℝ}, MonotoneOn F J → Osc (sec F) V →
      ∃ W, Osc (sec (iter g n (pull B F))) W ∧
        W 1 - W 0 ≤ (((k + n : ℕ) : ℝ) + 1) * q ^ (k + n) *
          (V (hi B 0 1) - V (lo B 0 1)) + C * (F (hi B 0 1) - F (lo B 0 1)) := by
  induction n generalizing k B with
  | zero =>
    obtain ⟨C, hC, h⟩ := hB.leaf
    refine ⟨C, hC, ?_⟩
    intro F V hF hV
    obtain ⟨W, hW, hWV⟩ := h hF hV
    refine ⟨W, hW, ?_⟩
    have hh : q ^ k + (k : ℝ) * q ^ k = ((k : ℝ) + 1) * q ^ k := by ring
    simpa only [Nat.add_zero, hh] using hWV
  | succ n ih =>
    have H {D : ℝ → ℝ} (hD : Control D q q) :
        Control (B ∘ D) (q ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * q ^ (k + 1)) := by
      convert hB.comp hD using 1 <;> push_cast <;> rw [pow_succ] <;> ring
    obtain ⟨C₁, hC₁, hw₁⟩ := ih (k + 1) (H hg.left)
    obtain ⟨C₂, hC₂, hw₂⟩ := ih (k + 1) (H hg.right)
    refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
    intro F V hF hV
    obtain ⟨W₁, hW₁, hB₁⟩ := hw₁ hF hV
    obtain ⟨W₂, hW₂, hB₂⟩ := hw₂ hF hV
    refine ⟨fun x => W₁ x + W₂ x, osc_add_congr hW₁ hW₂ ?_, ?_⟩
    · rw [iter_succ]
      exact iter_add_congr hg (fun x hx => hg.pull_split hB.branch hF hx) n
    · have he₁ := (hB.branch.comp hg.left.branch).endpoints zJ oJ
      have he₂ := (hB.branch.comp hg.right.branch).endpoints zJ oJ
      have hN₁ := sub_nonneg.mpr (hF he₁.1 he₁.2 (show lo _ 0 1 ≤ hi _ 0 1 from (min_le_left _ _).trans (le_max_left _ _)))
      have hN₂ := sub_nonneg.mpr (hF he₂.1 he₂.2 (show lo _ 0 1 ≤ hi _ 0 1 from (min_le_left _ _).trans (le_max_left _ _)))
      have hh₁ := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hN₁
      have hh₂ := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hN₂
      have hk : k + n.succ = k + 1 + n := by omega
      rw [hk]
      have hSV := congrArg (fun x => (((k + 1 + n : ℕ) : ℝ) + 1) * q ^ (k + 1 + n) * x)
        (hg.split_end (W := V) hB.branch)
      have hSF := congrArg (fun x => max C₁ C₂ * x) (hg.split_end (W := F) hB.branch)
      dsimp only at hSV hSF ⊢
      linarith only [hB₁, hB₂, hh₁, hh₂, hSV, hSF]

def Dist (F : ℝ → ℝ) : Prop := MonotoneOn F J ∧ F 0 = 0 ∧ F 1 = 1

theorem Dist.maps {F : ℝ → ℝ} (h : Dist F) : MapsTo F J J := by
  intro x hx
  exact ⟨h.2.1 ▸ h.1 zJ hx hx.1, h.2.2 ▸ h.1 hx oJ hx.2⟩

theorem Pair.mono {g : ℝ → ℝ} {q : ℝ} (h : Pair g q) : MonotoneOn g J := by
  rcases h.left.branch.ord with hg | hg
  · exact hg.monotoneOn
  · have hh := hg zJ oJ zero_lt_one
    rw [h.zero, h.one] at hh
    norm_num at hh

theorem Pair.dist {g F : ℝ → ℝ} {q : ℝ} (hg : Pair g q) (hF : Dist F) :
    Dist (transfer g F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have H := hg.mono hx hy hxy
    have h₁ := hF.1 (hg.left.branch.maps hx) (hg.left.branch.maps hy) H
    have h₂ := hF.1 (hg.right.branch.maps hy) (hg.right.branch.maps hx)
      (show 1 - g y ≤ 1 - g x from sub_le_sub_left H 1)
    dsimp [transfer, ref] at *
    linarith only [h₁, h₂]
  · simp [transfer, hg.zero]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [transfer, hg.one, h, hF.2.1, hF.2.2]
    ring

theorem iter_dist {g : ℝ → ℝ} {q : ℝ} (hg : Pair g q) :
    ∀ n : ℕ, Dist (iter g n id)
  | 0 => ⟨fun _ _ _ _ h => h, rfl, rfl⟩
  | n + 1 => by rw [iter_succ']; exact hg.dist (iter_dist hg n)

theorem iter_congr {g F H : ℝ → ℝ} {q : ℝ} (hg : Pair g q)
    (hH : ∀ x ∈ J, F x = H x) (n : ℕ) :
    ∀ x ∈ J, iter g n F x = iter g n H x := by
  induction n with
  | zero => exact hH
  | succ n ih =>
    intro x hx
    have hr : 1 - g x ∈ J := hg.right.branch.maps hx
    simp only [iter_succ', transfer, ih _ (hg.left.branch.maps hx), ih _ zJ, ih _ oJ,
      ih _ hr]

theorem osc_congr {F H W : ℝ → ℝ} (hF : Osc (sec F) W) (h : ∀ x ∈ J, H x = F x) :
    Osc (sec H) W := by
  refine ⟨hF.1, ?_⟩
  intro a b x y u v ha hb hx hy hu hv hxy huv
  simpa only [sec, h _ (between ha hb hx), h _ (between ha hb hy), h _ (between ha hb hu),
    h _ (between ha hb hv)] using hF.2 ha hb hx hy hu hv hxy huv

theorem sec_id {x y : ℝ} (h : x < y) : sec id x y = 1 :=
  div_self (sub_ne_zero.mpr h.ne')

theorem osc_id : Osc (sec id) (fun _ => 0) := by
  refine ⟨fun _ _ _ _ _ => le_rfl, ?_⟩
  intro a b x y u v ha hb hx hy hu hv hxy huv
  simp [sec_id hxy, sec_id huv]

theorem id_control (q : ℝ) : Control id (q ^ (0 : ℕ)) (((0 : ℕ) : ℝ) * q ^ (0 : ℕ)) := by
  refine ⟨⟨fun _ h => h, Or.inl (fun _ _ _ _ h => h)⟩, ?_, ?_⟩
  · intro x y hx hy hxy
    simp [sec_id hxy]
  · refine ⟨fun _ => 0, ⟨fun _ _ _ _ _ => le_rfl, ?_⟩, by simp⟩
    intro a b x y u v ha hb hx hy hu hv hxy huv
    simp [sec_id hxy, sec_id huv]

theorem Pair.block {g : ℝ → ℝ} {q : ℝ} (hg : Pair g q) (n : ℕ) :
    ∃ C ≥ 0, ∀ {F V : ℝ → ℝ}, Dist F → Osc (sec F) V →
      ∃ W, Osc (sec (iter g n F)) W ∧
        W 1 - W 0 ≤ ((n : ℝ) + 1) * q ^ n * (V 1 - V 0) + C := by
  obtain ⟨C, hC, h⟩ := block_control hg n 0 (id_control q)
  refine ⟨C, hC, ?_⟩
  intro F V hF hV
  obtain ⟨W, hW, hbound⟩ := h hF.1 hV
  have hh (x : ℝ) (hx : x ∈ J) : F x = pull id F x := by
    have hn := (hF.maps hx).1
    change 0 ≤ F x at hn
    simp [pull, hF.2.1, abs_of_nonneg hn]
  refine ⟨W, osc_congr hW (iter_congr hg hh n), ?_⟩
  simpa [lo, hi, hF.2.1, hF.2.2] using hbound

theorem block_contract {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ n : ℕ, 0 < n ∧ ((n : ℝ) + 1) * q ^ n < 1 := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) atTop (nhds 0) := by
    have h₁ : Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (nhds 0) := by
      exact tendsto_self_mul_const_pow_of_lt_one hq hq'
    have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
    simpa [add_mul] using h₁.add h₂
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 1 zero_lt_one).exists
  refine ⟨n, ?_, hn⟩
  by_contra! h
  have ht : n = 0 := by omega
  subst n
  norm_num at hn

theorem iter_add {g F : ℝ → ℝ} (n m : ℕ) :
    iter g (n + m) F = iter g n (iter g m F) :=
  Function.iterate_add_apply _ _ _ _

-- Choose a block length for which the coefficient of the previous oscillation is below one.
theorem uniform_sec {g : ℝ → ℝ} {q : ℝ} (hg : Pair g q) (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ K ≥ 0, ∀ n : ℕ, ∀ ⦃x y : ℝ⦄, x ∈ J → y ∈ J → x ≤ y →
      iter g n id y - iter g n id x ≤ K * (y - x) := by
  classical
  obtain ⟨N, hN, hNc⟩ := block_contract hq hq'
  let a := ((N : ℝ) + 1) * q ^ N
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : 0 < 1 - a := sub_pos.mpr hNc
  choose C hC hCV using fun n => hg.block n
  let K := max ((Finset.range N).sum C) (C N / (1 - a))
  have hK : 0 ≤ K := (div_nonneg (hC N) ha'.le).trans (le_max_right _ _)
  have hCK : C N ≤ (1 - a) * K := by
    rw [mul_comm, ← div_le_iff₀ ha']
    exact le_max_right _ _
  have aux (n : ℕ) : ∃ V, Osc (sec (iter g n id)) V ∧ V 1 - V 0 ≤ K := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N
      · obtain ⟨V, hV, hVK⟩ := hCV n (iter_dist hg 0) osc_id
        refine ⟨V, hV, ?_⟩
        have hCn := Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_range.mpr hn)
        exact (by simpa using hVK : V 1 - V 0 ≤ C n).trans (hCn.trans (le_max_left _ _))
      · let m := n - N
        have hm : m < n := by omega
        have he : N + m = n := by omega
        obtain ⟨V, hV, hVK⟩ := ih m hm
        obtain ⟨W, hW, hWK⟩ := hCV N (iter_dist hg m) hV
        rw [← iter_add, he] at hW
        exact ⟨W, hW, hWK.trans ((add_le_add (mul_le_mul_of_nonneg_left hVK ha) hCK).trans_eq (by ring))⟩
  refine ⟨1 + K, by linarith, ?_⟩
  intro n x y hx hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨V, hV, hVK⟩ := aux n
  have hd := iter_dist hg n
  have hh := hV.2 zJ oJ hx hy zJ oJ hxy zero_lt_one
  have h01 : sec (iter g n id) 0 1 = 1 := by simp [sec, hd.2.1, hd.2.2]
  rw [h01] at hh
  have hL : sec (iter g n id) x y ≤ 1 + K := by linarith only [(abs_le.mp hh).2, hVK]
  exact (div_le_iff₀ (sub_pos.mpr hxy)).mp hL

noncomputable def average (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), iter g i id x) / ((n : ℝ) + 1)

theorem average_dist {g : ℝ → ℝ} {q : ℝ} (hg : Pair g q) (n : ℕ) :
    Dist (average g n) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => (iter_dist hg i).1 hx hy hxy) hn.le
  · simp [average, fun i => (iter_dist hg i).2.1]
  · simp [average, fun i => (iter_dist hg i).2.2, Nat.cast_add, hn.ne']

theorem average_bound {g : ℝ → ℝ} {K : ℝ}
    (hK : ∀ n : ℕ, ∀ ⦃x y : ℝ⦄, x ∈ J → y ∈ J → x ≤ y →
        iter g n id y - iter g n id x ≤ K * (y - x))
    (n : ℕ) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) :
    average g n y - average g n x ≤ K * (y - x) := by
  unfold average
  rw [← sub_div, ← Finset.sum_sub_distrib]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  calc
    _ ≤ ∑ _i ∈ Finset.range (n + 1), K * (y - x) :=
      Finset.sum_le_sum fun i _ => hK i hx hy hxy
    _ = _ := by simp [Nat.cast_add]; ring

theorem average_err {g : ℝ → ℝ} (n : ℕ) (x : ℝ) :
    transfer g (average g n) x - average g n x =
      (iter g (n + 1) id x - x) / ((n : ℝ) + 1) := by
  have hsum : transfer g (average g n) x =
      (∑ i ∈ Finset.range (n + 1), iter g (i + 1) id x) / ((n : ℝ) + 1) := by
    simp only [iter_succ', transfer, average, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sub_div, add_div]
  rw [hsum, average, ← sub_div]
  congr 1
  let f (i : ℕ) := iter g i id x
  change (∑ i ∈ Finset.range (n + 1), f (i + 1)) -
    (∑ i ∈ Finset.range (n + 1), f i) = f (n + 1) - x
  have h₁ := Finset.sum_range_succ f (n + 1)
  have h₂ := Finset.sum_range_succ' f (n + 1)
  have h₀ : f 0 = x := rfl
  linarith only [h₁, h₂, h₀]

def clip (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clip_mem (x : ℝ) : clip x ∈ J :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_eq {x : ℝ} (hx : x ∈ J) : clip x = x := by
  rw [clip, min_eq_right hx.2, max_eq_right hx.1]

theorem clip_mono : Monotone clip :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

theorem clip_diff {x y : ℝ} (h : x ≤ y) : clip y - clip x ≤ y - x := by
  unfold clip
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem clip_left {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  rw [clip, min_eq_right (h.trans zero_le_one), max_eq_left h]

theorem clip_right {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  rw [clip, min_eq_left h, max_eq_right zero_le_one]

theorem fixed_dist {g : ℝ → ℝ} {q : ℝ} (hg : Pair g q) (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ (F : ℝ → ℝ) (K : ℝ), 0 ≤ K ∧ Monotone F ∧ F 0 = 0 ∧ F 1 = 1 ∧
      (∀ x y : ℝ, x ≤ y → F y - F x ≤ K * (y - x)) ∧
      (∀ x ∈ J, transfer g F x = F x) := by
  classical
  obtain ⟨K, hK, hKb⟩ := uniform_sec hg hq hq'
  -- The same ultrafilter gives pointwise limits at every argument.
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let A (n : ℕ) (x : ℝ) := average g n (clip x)
  have hEx (x : ℝ) : ∃ t ∈ J, Tendsto (fun n => A n x) (↑U : Filter ℕ) (nhds t) := by
    apply isCompact_Icc.ultrafilter_le_nhds (U.map (fun n => A n x))
    rw [Filter.le_principal_iff]
    change ∀ᶠ n : ℕ in (↑U : Filter ℕ), A n x ∈ J
    exact Filter.Eventually.of_forall fun n => (average_dist hg n).maps (clip_mem x)
  choose F hF hL using hEx
  have hA {x : ℝ} (hx : x ∈ J) (n : ℕ) : A n x = average g n x := by
    dsimp only [A]
    rw [clip_eq hx]
  have hF0 : F 0 = 0 := by
    apply tendsto_nhds_unique (hL 0)
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) (↑U) (nhds 0)) using 1
    ext n
    exact (hA zJ n).trans (average_dist hg n).2.1
  have hF1 : F 1 = 1 := by
    apply tendsto_nhds_unique (hL 1)
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) (↑U) (nhds 1)) using 1
    ext n
    exact (hA oJ n).trans (average_dist hg n).2.2
  refine ⟨F, K, hK, ?_, hF0, hF1, ?_, ?_⟩
  · intro x y hxy
    exact le_of_tendsto_of_tendsto (hL x) (hL y)
      (Filter.Eventually.of_forall fun n =>
        (average_dist hg n).1 (clip_mem x) (clip_mem y) (clip_mono hxy))
  · intro x y hxy
    exact le_of_tendsto ((hL y).sub (hL x)) (Filter.Eventually.of_forall fun n =>
      (average_bound hKb n (clip_mem x) (clip_mem y) (clip_mono hxy)).trans
        (mul_le_mul_of_nonneg_left (clip_diff hxy) hK))
  · intro x hx
    have H := ((((hL (g x)).sub (hL 0)).add ((hL 1).sub (hL (1 - g x)))).sub (hL x)).abs
    have hZ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) (↑U : Filter ℕ) (nhds 0) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).mono_left hU
    have hbr : 1 - g x ∈ J := hg.right.branch.maps hx
    have hless : |transfer g F x - F x| ≤ 0 := by
      apply le_of_tendsto_of_tendsto H hZ
      apply Filter.Eventually.of_forall
      intro n
      change |transfer g (A n) x - A n x| ≤ ((n : ℝ) + 1)⁻¹
      have ht : transfer g (A n) x = transfer g (average g n) x := by
        unfold transfer
        rw [hA (hg.left.branch.maps hx) n, hA zJ n, hA oJ n, hA hbr n]
      rw [ht, hA hx n, average_err, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
        inv_eq_one_div, div_le_div_iff_of_pos_right (by positivity : 0 < (n : ℝ) + 1)]
      have hh := (iter_dist hg (n + 1)).maps hx
      exact abs_le.mpr ⟨by linarith [hh.1, hx.2], by linarith [hh.2, hx.1]⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hless (abs_nonneg _)))

theorem measure_from_fixed {f g F : ℝ → ℝ} {K : ℝ}
    (hf : MapsTo f J J) (hmono : StrictMonoOn f (Icc 0 (1 / 2)))
    (hsym : ∀ x ∈ J, f x = f (1 - x)) (hcont : ContinuousOn f J)
    (hg : MapsTo g J (Icc 0 (1 / 2))) (hgi : ∀ y ∈ J, f (g y) = y)
    (hK : 0 ≤ K) (hF : Monotone F) (hF0 : F 0 = 0) (hF1 : F 1 = 1)
    (hb : ∀ x y : ℝ, x ≤ y → F y - F x ≤ K * (y - x))
    (hfix : ∀ x ∈ J, transfer g F x = F x) :
    ∃ μ : Measure J, IsProbabilityMeasure μ ∧
      μ ≪ Measure.comap ((↑) : J → ℝ) volume ∧
      MeasurePreserving (fun x : J => ⟨f x, hf x.property⟩) μ μ := by
  have hc : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) ?_).continuous
    intro x y
    rw [Real.coe_toNNReal _ hK]
    rcases le_total x y with h | h
    · rw [dist_comm (F x) (F y), dist_comm x y, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hF h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hb x y h
    · rw [Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hF h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hb y x h
  -- The complementary Stieltjes measure gives domination by a multiple of Lebesgue measure.
  let G (x : ℝ) := K * x - F x
  have hG : Monotone G := by
    intro x y hxy
    dsimp [G]
    linarith only [hb x y hxy]
  have hGc : Continuous G := (continuous_const.mul continuous_id).sub hc
  let S : StieltjesFunction ℝ := ⟨F, hF, fun _ => hc.continuousWithinAt⟩
  let T : StieltjesFunction ℝ := ⟨G, hG, fun _ => hGc.continuousWithinAt⟩
  letI : IsLocallyFiniteMeasure (S.measure + T.measure) := by
    constructor
    intro x
    refine ⟨Ioc (x - 1) (x + 1), ?_, ?_⟩
    · exact mem_of_superset
        (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1))
        Ioo_subset_Ioc_self
    · rw [Measure.add_apply, S.measure_Ioc, T.measure_Ioc]
      simp
  have hst : S.measure + T.measure = ENNReal.ofReal K • volume := by
    apply Measure.ext_of_Ioc
    intro a b hab
    rw [Measure.add_apply, S.measure_Ioc, T.measure_Ioc, Measure.smul_apply, Real.volume_Ioc]
    change ENNReal.ofReal (F b - F a) + ENNReal.ofReal (G b - G a) =
      ENNReal.ofReal K * ENNReal.ofReal (b - a)
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hF hab.le)) (sub_nonneg.mpr (hG hab.le)),
      ← ENNReal.ofReal_mul hK]
    congr 1
    dsimp [G]
    ring
  have habs : S.measure ≪ volume := by
    have hle : S.measure ≤ ENNReal.ofReal K • volume := by
      rw [← hst]
      exact Measure.le_add_right le_rfl
    exact (Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous
  have hs (a : ℝ) : S.measure {a} = 0 := habs Real.volume_singleton
  have union_single (s : Set ℝ) (a : ℝ) : S.measure (s ∪ {a}) = S.measure s :=
    le_antisymm (by simpa only [hs a, add_zero] using measure_union_le (μ := S.measure) s ({a} : Set ℝ))
      (measure_mono subset_union_left)
  have hcdf (a b : ℝ) (h : a ≤ b) :
      S.measure (Icc a b) = ENNReal.ofReal (F b - F a) := by
    have hh : Icc a b = Ioc a b ∪ {a} := by
      ext x
      constructor
      · intro hx
        rcases hx.1.eq_or_lt with he | he
        · exact Or.inr he.symm
        · exact Or.inl ⟨he, hx.2⟩
      · rintro (hx | he)
        · exact ⟨hx.1.le, hx.2⟩
        · have e : x = a := he
          subst x
          exact ⟨le_rfl, h⟩
    rw [hh, union_single, S.measure_Ioc]
  let μ : Measure J := Measure.comap ((↑) : J → ℝ) S.measure
  have hsub : MeasurableEmbedding ((↑) : J → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hPr : IsProbabilityMeasure μ := by
    constructor
    change (Measure.comap ((↑) : J → ℝ) S.measure) univ = 1
    rw [hsub.comap_apply, image_univ, Subtype.range_coe]
    change S.measure (Icc 0 1) = 1
    rw [hcdf _ _ zero_le_one, hF1, hF0]
    simp
  refine ⟨μ, hPr, ?_, ?_⟩
  · intro s hs
    change (Measure.comap ((↑) : J → ℝ) volume) s = 0 at hs
    change (Measure.comap ((↑) : J → ℝ) S.measure) s = 0
    rw [hsub.comap_apply] at hs ⊢
    exact habs hs
  · let τ (x : J) : J := ⟨f x, hf x.property⟩
    have hτ : Measurable τ := by
      have hh : Continuous (fun x : J => f (x : ℝ)) := hcont.domRestrict
      exact (hh.subtype_mk _).measurable
    refine ⟨hτ, ?_⟩
    symm
    apply Measure.ext_of_Iic
    intro a
    rw [Measure.map_apply hτ measurableSet_Iic]
    change (Measure.comap ((↑) : J → ℝ) S.measure) (Iic a) =
      (Measure.comap ((↑) : J → ℝ) S.measure) (τ ⁻¹' Iic a)
    rw [hsub.comap_apply, hsub.comap_apply]
    have hI : ((↑) : J → ℝ) '' Iic a = Icc 0 (a : ℝ) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property.1, hz⟩
      · intro hx
        exact ⟨⟨x, ⟨hx.1, hx.2.trans a.property.2⟩⟩, hx.2, rfl⟩
    have hga := hg a.property
    have hleft {x : ℝ} (hx : x ∈ Icc 0 (1 / 2)) : f x ≤ (a : ℝ) ↔ x ≤ g a := by
      calc
        f x ≤ (a : ℝ) ↔ f x ≤ f (g a) := by rw [hgi _ a.property]
        _ ↔ x ≤ g a := by
          constructor
          · intro h
            exact le_of_not_gt fun h' => h.not_gt (hmono hga hx h')
          · exact fun h => hmono.monotoneOn hx hga h
    have hfull {x : ℝ} (hx : x ∈ J) :
        f x ≤ (a : ℝ) ↔ x ∈ Icc 0 (g a) ∨ x ∈ Icc (1 - g a) 1 := by
      rcases le_total x (1 / 2 : ℝ) with h | h
      · rw [hleft ⟨hx.1, h⟩]
        constructor
        · exact fun h' => Or.inl ⟨hx.1, h'⟩
        · rintro (h' | h')
          · exact h'.2
          · linarith only [h, h'.1, hga.2]
      · have hh : 1 - x ∈ Icc 0 (1 / 2) := ⟨sub_nonneg.mpr hx.2, by linarith⟩
        rw [hsym x hx, hleft hh]
        constructor
        · intro h'
          exact Or.inr ⟨by linarith, hx.2⟩
        · rintro (h' | h') <;> linarith only [h, h'.1, h'.2, hga.2]
    have hpre : ((↑) : J → ℝ) '' (τ ⁻¹' Iic a) =
        Icc 0 (g a) ∪ Icc (1 - g a) 1 := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (hfull z.property).mp hz
      · intro hx
        have hxJ : x ∈ J := by
          rcases hx with hx | hx
          · exact ⟨hx.1, hx.2.trans (hga.2.trans (by norm_num))⟩
          · exact ⟨(sub_nonneg.mpr (hga.2.trans (by norm_num))).trans hx.1, hx.2⟩
        exact ⟨⟨x, hxJ⟩, (hfull hxJ).mpr hx, rfl⟩
    have hsplit : Icc 0 (g a) ∪ Icc (1 - g a) 1 =
        (Icc 0 (g a) ∪ Ioc (1 - g a) 1) ∪ {1 - g a} := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inl (Or.inl hx)
        · rcases hx.1.eq_or_lt with he | he
          · exact Or.inr he.symm
          · exact Or.inl (Or.inr ⟨he, hx.2⟩)
      · rintro ((hx | hx) | he)
        · exact Or.inl hx
        · exact Or.inr ⟨hx.1.le, hx.2⟩
        · have he' : x = 1 - g a := he
          subst x
          exact Or.inr ⟨le_rfl, sub_le_self _ hga.1⟩
    have hd : Disjoint (Icc 0 (g a)) (Ioc (1 - g a) 1) := by
      rw [Set.disjoint_left]
      intro x hx hy
      linarith only [hx.2, hy.1, hga.2]
    rw [hI, hpre, hsplit, union_single, measure_union hd measurableSet_Ioc,
      hcdf _ _ a.property.1, hcdf _ _ hga.1, S.measure_Ioc]
    change ENNReal.ofReal (F a - F 0) =
      ENNReal.ofReal (F (g a) - F 0) + ENNReal.ofReal (F 1 - F (1 - g a))
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hF hga.1))
      (sub_nonneg.mpr (hF (sub_le_self _ hga.1))), hF0, sub_zero, sub_zero]
    simpa [transfer, hF0] using congrArg ENNReal.ofReal (hfix a a.property).symm

end Mo114059


theorem OMA.solution : type_of% @OMA.S_mo_114059.main := by
  intro f hf hleft hsym hder hconv hcont
  obtain ⟨d, hd, hd₁⟩ := hder
  obtain ⟨g, hg, hgi, hgm, hgc, hgl⟩ :=
    mo114059_inverse hleft.1 hleft.2.1 hleft.2.2 hcont hconv.1 hd hd₁
  have hdpos : 0 < d := zero_lt_one.trans hd₁
  have hq : 0 ≤ d⁻¹ := inv_nonneg.mpr hdpos.le
  have hq' : d⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hdpos, one_mul]
    exact hd₁
  have h0 : g 0 = 0 := hleft.1.injOn (hg Mo114059.zJ) (by norm_num)
    ((hgi 0 Mo114059.zJ).trans hleft.2.1.symm)
  have h1 : g 1 = 1 / 2 := hleft.1.injOn (hg Mo114059.oJ) (by norm_num)
    ((hgi 1 Mo114059.oJ).trans hleft.2.2.symm)
  have hpair := Mo114059.concave_control hg hgm hgc hq hgl h0 h1
  obtain ⟨F, K, hK, hF, hF0, hF1, hb, hfix⟩ := Mo114059.fixed_dist hpair hq hq'
  exact Mo114059.measure_from_fixed hf hleft.1 hsym hcont hg hgi hK hF hF0 hF1 hb hfix
