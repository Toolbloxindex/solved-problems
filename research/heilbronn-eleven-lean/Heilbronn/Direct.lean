import Heilbronn.Partition

namespace Heilbronn

def Family.leftPair (f : Family) : Fin 11 × Fin 11 :=
  (0, if f = .f4 then 2 else 1)

def Family.bottomPair : Family → Fin 11 × Fin 11
  | .f4 => (0, 1)
  | .f5 => (0, 2)
  | .f6 => (2, 3)

def leftSpan (f : Family) (b : SupportBox) : ℤ :=
  (intervalPlacement f b f.leftPair.2).y.hi - (intervalPlacement f b f.leftPair.1).y.lo

def bottomSpan (f : Family) (b : SupportBox) : ℤ :=
  (intervalPlacement f b f.bottomPair.2).x.hi - (intervalPlacement f b f.bottomPair.1).x.lo

abbrev OtherThan (pair : Fin 11 × Fin 11) (i : Fin 11) : Prop :=
  pair.1 ≠ i ∧ pair.2 ≠ i

private theorem leftPair_ne (f : Family) : f.leftPair.1 ≠ f.leftPair.2 := by cases f <;> decide
private theorem bottomPair_ne (f : Family) : f.bottomPair.1 ≠ f.bottomPair.2 := by cases f <;> decide

private theorem leftPair_geometry {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ}
    (hn : Normalized f u p) :
    (p f.leftPair.1).1 = 0 ∧ (p f.leftPair.2).1 = 0 ∧
      (p f.leftPair.1).2 ≤ (p f.leftPair.2).2 := by
  have sq := hn.1
  have ho := hn.2.2.1
  have hh := hn.2.2.2
  cases f <;> simp only [Family.leftPair, SupportOrder] at * <;>
    rcases hh with ⟨h0, h1, h2, hrest⟩
  · have hb := (sq 2).2.1
    rw [h2] at hb
    simpa [h0, h2] using hb
  · have hb := (sq 1).2.1
    rw [h1] at hb
    simpa [h0, h1] using hb
  · simpa [h0, h1] using ho.1.le

private theorem bottomPair_geometry {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ}
    (hn : Normalized f u p) :
    (p f.bottomPair.1).2 = 0 ∧ (p f.bottomPair.2).2 = 0 ∧
      (p f.bottomPair.1).1 ≤ (p f.bottomPair.2).1 := by
  have sq := hn.1
  have ho := hn.2.2.1
  have hh := hn.2.2.2
  cases f <;> simp only [Family.bottomPair, SupportOrder] at * <;>
    rcases hh with ⟨h0, h1, h2, hrest⟩
  · norm_num [h0, h1]
  · have hd := (sq 2).1.1
    rw [h2] at hd
    simpa [h0, h2] using hd
  · obtain ⟨h3, -, -⟩ := hrest
    simpa [h2, h3] using ho.2.1.le

private theorem sub_le_scaled {a b : ℝ} {aBox bBox : Interval}
    (ha : aBox.Contains a) (hb : bBox.Contains b) :
    b - a ≤ ((bBox.hi - aBox.lo : ℤ) : ℝ) / (scale : ℝ) := by
  have hQ : (0 : ℝ) < scale := by norm_num [scale]
  apply (le_div_iff₀ hQ).2
  push_cast
  linarith [ha.1, hb.2]

private theorem left_necessary {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ}
    {b : SupportBox} {i : Fin 11} (hn : Normalized f u p) (hu : InSupportBox b u)
    (hs : Strict p) (hi : OtherThan f.leftPair i) :
    2 / 27 < ((leftSpan f b : ℤ) : ℝ) / (scale : ℝ) * (p i).1 := by
  obtain ⟨h₁, h₂, hlen⟩ := leftPair_geometry hn
  exact left_strip h₁ h₂ (sub_nonneg.mpr hlen)
    (sub_le_scaled (intervalPlacement_contains hn hu f.leftPair.1).2
      (intervalPlacement_contains hn hu f.leftPair.2).2)
    (hn.1 i).1.1 (hs.distinct (leftPair_ne f) hi.2 hi.1)

private theorem bottom_necessary {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ}
    {b : SupportBox} {i : Fin 11} (hn : Normalized f u p) (hu : InSupportBox b u)
    (hs : Strict p) (hi : OtherThan f.bottomPair i) :
    2 / 27 < ((bottomSpan f b : ℤ) : ℝ) / (scale : ℝ) * (p i).2 := by
  obtain ⟨h₁, h₂, hlen⟩ := bottomPair_geometry hn
  exact bottom_strip h₁ h₂ (sub_nonneg.mpr hlen)
    (sub_le_scaled (intervalPlacement_contains hn hu f.bottomPair.1).1
      (intervalPlacement_contains hn hu f.bottomPair.2).1)
    (hn.1 i).2.1 (hs.distinct (bottomPair_ne f) hi.2 hi.1)

private theorem span_positive {L x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (h : 2 / 27 < L * x) :
    2 / 27 < L := by
  have hp : 0 < L := by
    by_contra! hL
    have := mul_nonpos_of_nonpos_of_nonneg hL hx.1
    linarith
  linarith [mul_le_mul_of_nonneg_left hx.2 hp.le]

private theorem strict_injective {p : Fin 11 → Point ℝ} (h : Strict p) : Function.Injective p := by
  intro i j eq
  by_contra ne
  have ht : ∃ k : Fin 11, i ≠ k ∧ j ≠ k := by
    by_cases h0 : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0, h0⟩
    by_cases h1 : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨k, hik, hjk⟩ := ht
  have hpos := h.distinct ne hjk hik
  rw [eq] at hpos
  norm_num [area, det, threshold] at hpos

private def outsideLeft : Family → Fin 8 → Fin 11
  | .f4 => ![1, 3, 4, 5, 6, 7, 8, 9]
  | _ => ![2, 3, 4, 5, 6, 7, 8, 9]

private def outsideBottom : Family → Fin 8 → Fin 11
  | .f4 => ![2, 3, 4, 5, 6, 7, 8, 9]
  | .f5 => ![1, 3, 4, 5, 6, 7, 8, 9]
  | .f6 => ![0, 1, 4, 5, 6, 7, 8, 9]

private def remaining : Family → ℕ
  | .f6 => 7
  | _ => 8

private def outsideBoth : (f : Family) → Fin (remaining f) → Fin 11
  | .f6 => ![4, 5, 6, 7, 8, 9, 10]
  | .f4 | .f5 => ![3, 4, 5, 6, 7, 8, 9, 10]

set_option maxRecDepth 8192 in
private theorem outsideLeft_ok (f : Family) :
    (∀ i j, outsideLeft f i = outsideLeft f j → i = j) ∧
      ∀ i, OtherThan f.leftPair (outsideLeft f i) := by cases f <;> decide

set_option maxRecDepth 8192 in
private theorem outsideBottom_ok (f : Family) :
    (∀ i j, outsideBottom f i = outsideBottom f j → i = j) ∧
      ∀ i, OtherThan f.bottomPair (outsideBottom f i) := by cases f <;> decide

set_option maxRecDepth 8192 in
private theorem outsideBoth_ok (f : Family) :
    (∀ i j, outsideBoth f i = outsideBoth f j → i = j) ∧
      ∀ i, OtherThan f.leftPair (outsideBoth f i) ∧ OtherThan f.bottomPair (outsideBoth f i) := by
  cases f <;> decide

private theorem strict_subset {p : Fin 11 → Point ℝ} {n : ℕ} {sel : Fin n → Fin 11}
    (hs : Strict p) (hi : Function.Injective sel) : Strict (p ∘ sel) := by
  intro i j k hij hjk
  exact hs.distinct (hi.ne hij.ne) (hi.ne hjk.ne) (hi.ne (lt_trans hij hjk).ne)

/-- The seven-point bound used in §5, derived from Zeng–Chen (pp. 196–197). -/
def ZengChenSeven : Prop := SmallSquareUpper 7 (4193 / 50000)

/-- The eight-point bound used in §5, derived there from Dehbi–Zeng, Theorem 1.1. -/
def DehbiZengEight : Prop := SmallSquareUpper 8 (181 / 2500)

private def boundNum : Family → ℤ
  | .f6 => 4193
  | _ => 181

private def boundDen : Family → ℤ
  | .f6 => 50000
  | _ => 2500

private theorem remaining_bound (f : Family) (seven : ZengChenSeven) (eight : DehbiZengEight) :
    SmallSquareUpper (remaining f) ((boundNum f : ℤ) / (boundDen f : ℝ)) := by
  cases f
  · simpa [remaining, boundNum, boundDen, DehbiZengEight] using eight
  · simpa [remaining, boundNum, boundDen, DehbiZengEight] using eight
  · simpa [remaining, boundNum, boundDen, ZengChenSeven] using seven

private theorem span_limit {L x : ℝ} (hp : 2 / 27 < L) (hx : 2 / 27 < L * x) :
    (2 / 27) / L ≤ x :=
  (div_le_iff₀ (by linarith)).2 (by linarith)

private theorem left_limit {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ} {b : SupportBox}
    (hn : Normalized f u p) (hu : InSupportBox b u) (hs : Strict p) :
    2 / 27 < ((leftSpan f b : ℤ) : ℝ) / (scale : ℝ) :=
  span_positive (hn.1 (outsideLeft f 0)).1
    (left_necessary hn hu hs ((outsideLeft_ok f).2 0))

private theorem bottom_limit {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ} {b : SupportBox}
    (hn : Normalized f u p) (hu : InSupportBox b u) (hs : Strict p) :
    2 / 27 < ((bottomSpan f b : ℤ) : ℝ) / (scale : ℝ) :=
  span_positive (hn.1 (outsideBottom f 0)).2
    (bottom_necessary hn hu hs ((outsideBottom_ok f).2 0))

/-- The arithmetic comparison for a single removed pair, cleared of denominators. -/
def singleStrip (L : ℤ) : Bool :=
  decide (181 * (27 * L - 2 * scale) ≤ 2500 * L)

/-- The arithmetic comparison for both removed pairs, cleared of denominators. -/
def bothStrips (f : Family) (L D : ℤ) : Bool :=
  decide (boundNum f * (27 * L - 2 * scale) * (27 * D - 2 * scale) ≤ 27 * boundDen f * L * D)

private theorem single_arithmetic {L : ℤ} (h : singleStrip L = true)
    (hL : (2 : ℝ) / 27 < (L : ℝ) / (scale : ℝ)) :
    (1 - (2 / 27) / ((L : ℝ) / (scale : ℝ))) * (181 / 2500) ≤ threshold := by
  have hp : (0 : ℝ) < L := by norm_num [scale] at hL; linarith
  have hc : (181 : ℝ) * (27 * L - 2 * (scale : ℝ)) ≤ 2500 * L := by
    exact_mod_cast of_decide_eq_true h
  rw [threshold]
  field_simp
  norm_num [scale] at *
  linarith

private theorem both_arithmetic {f : Family} {L D : ℤ} (h : bothStrips f L D = true)
    (hL : (2 : ℝ) / 27 < (L : ℝ) / (scale : ℝ))
    (hD : (2 : ℝ) / 27 < (D : ℝ) / (scale : ℝ)) :
    (1 - (2 / 27) / ((L : ℝ) / (scale : ℝ))) *
      (1 - (2 / 27) / ((D : ℝ) / (scale : ℝ))) * ((boundNum f : ℤ) / (boundDen f : ℝ)) ≤
      threshold := by
  have hp : (0 : ℝ) < L := by norm_num [scale] at hL; linarith
  have hq : (0 : ℝ) < D := by norm_num [scale] at hD; linarith
  have hc : (boundNum f : ℝ) * (27 * L - 2 * (scale : ℝ)) * (27 * D - 2 * (scale : ℝ)) ≤
      27 * (boundDen f : ℝ) * L * D := by exact_mod_cast of_decide_eq_true h
  cases f <;> norm_num [threshold, boundNum, boundDen, scale] at * <;>
    field_simp <;> nlinarith

theorem single_left_sound {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ} {b : SupportBox}
    (eight : DehbiZengEight) (hn : Normalized f u p) (hu : InSupportBox b u)
    (hc : singleStrip (leftSpan f b) = true) : ¬Strict p := by
  intro hs
  have hL := left_limit hn hu hs
  have hp : 0 < ((leftSpan f b : ℤ) : ℝ) / (scale : ℝ) := by linarith
  have hi := (outsideLeft_ok f).1
  have hcut := single_arithmetic hc hL
  have hrect := strip_rectangle eight ((div_lt_one hp).2 hL) (by norm_num : (0 : ℝ) < 1)
    (p := p ∘ outsideLeft f)
    (fun i => ⟨⟨span_limit hL (left_necessary hn hu hs ((outsideLeft_ok f).2 i)),
      (hn.1 _).1.2⟩, (hn.1 _).2⟩)
    ((strict_injective hs).comp hi) (by simpa using hcut)
  exact hrect (strict_subset hs hi)

theorem single_bottom_sound {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ} {b : SupportBox}
    (eight : DehbiZengEight) (hn : Normalized f u p) (hu : InSupportBox b u)
    (hc : singleStrip (bottomSpan f b) = true) : ¬Strict p := by
  intro hs
  have hD := bottom_limit hn hu hs
  have hp : 0 < ((bottomSpan f b : ℤ) : ℝ) / (scale : ℝ) := by linarith
  have hi := (outsideBottom_ok f).1
  have hcut := single_arithmetic hc hD
  have hrect := strip_rectangle eight (by norm_num : (0 : ℝ) < 1) ((div_lt_one hp).2 hD)
    (p := p ∘ outsideBottom f)
    (fun i => ⟨(hn.1 _).1, ⟨span_limit hD (bottom_necessary hn hu hs ((outsideBottom_ok f).2 i)),
      (hn.1 _).2.2⟩⟩)
    ((strict_injective hs).comp hi) (by simpa using hcut)
  exact hrect (strict_subset hs hi)

theorem both_strips_sound {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ} {b : SupportBox}
    (seven : ZengChenSeven) (eight : DehbiZengEight) (hn : Normalized f u p) (hu : InSupportBox b u)
    (hc : bothStrips f (leftSpan f b) (bottomSpan f b) = true) : ¬Strict p := by
  intro hs
  have hL := left_limit hn hu hs
  have hD := bottom_limit hn hu hs
  have hp : 0 < ((leftSpan f b : ℤ) : ℝ) / (scale : ℝ) := by linarith
  have hq : 0 < ((bottomSpan f b : ℤ) : ℝ) / (scale : ℝ) := by linarith
  have hi := (outsideBoth_ok f).1
  have hrect := strip_rectangle (remaining_bound f seven eight)
    ((div_lt_one hp).2 hL) ((div_lt_one hq).2 hD) (p := p ∘ outsideBoth f)
    (fun i => ⟨⟨span_limit hL (left_necessary hn hu hs ((outsideBoth_ok f).2 i).1),
      (hn.1 _).1.2⟩, ⟨span_limit hD (bottom_necessary hn hu hs ((outsideBoth_ok f).2 i).2),
      (hn.1 _).2.2⟩⟩) ((strict_injective hs).comp hi) (both_arithmetic hc hL hD)
  exact hrect (strict_subset hs hi)

#print axioms single_left_sound
#print axioms single_bottom_sound
#print axioms both_strips_sound

end Heilbronn

namespace Heilbronn

/-- Outward-rounded bounds from the vertical and horizontal flush triangles in §5. -/
def clipPlacement (f : Family) (b : SupportBox) (i : Fin 11) : Rectangle :=
  let B := intervalPlacement f b i
  let lx := if OtherThan f.leftPair i then
    max B.x.lo (2 * scale ^ 2 / (27 * leftSpan f b)) else B.x.lo
  let ly := if OtherThan f.bottomPair i then
    max B.y.lo (2 * scale ^ 2 / (27 * bottomSpan f b)) else B.y.lo
  ⟨⟨lx, B.x.hi⟩, ⟨ly, B.y.hi⟩⟩

private theorem rounded_lower {L : ℤ} {x : ℝ}
    (hL : (2 : ℝ) / 27 < (L : ℝ) / (scale : ℝ))
    (h : (2 : ℝ) / 27 < (L : ℝ) / (scale : ℝ) * x) :
    ((2 * scale ^ 2 / (27 * L) : ℤ) : ℝ) ≤ (scale : ℝ) * x := by
  have hpos : (0 : ℝ) < L := by norm_num [scale] at hL; linarith
  have hi : L ≠ 0 := by exact_mod_cast hpos.ne'
  have hm := Int.ediv_mul_le (2 * scale ^ 2) (mul_ne_zero (by decide : (27 : ℤ) ≠ 0) hi)
  have hc : ((2 * scale ^ 2 / (27 * L) : ℤ) : ℝ) * (27 * L) ≤ 2 * (scale : ℝ) ^ 2 := by
    exact_mod_cast hm
  have hright : (2 : ℝ) / 27 * scale < L * x := by
    rw [div_mul_eq_mul_div] at h
    exact (lt_div_iff₀ (by norm_num [scale] : (0 : ℝ) < scale)).1 h
  norm_num [scale] at hc hright ⊢
  by_contra! hn
  have hz : (0 : ℝ) < (27 : ℝ) * (L : ℝ) := by positivity
  have hm := mul_lt_mul_of_pos_right hn hz
  nlinarith

theorem clipPlacement_contains {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ}
    {b : SupportBox} (hn : Normalized f u p) (hu : InSupportBox b u) (hs : Strict p) (i : Fin 11) :
    (clipPlacement f b i).Contains (p i) := by
  have hb := intervalPlacement_contains hn hu i
  refine ⟨⟨?_, hb.1.2⟩, ?_, hb.2.2⟩
  · unfold clipPlacement
    dsimp
    split
    · rename_i h
      rw [Int.cast_max, max_le_iff]
      exact ⟨hb.1.1, rounded_lower (left_limit hn hu hs) (left_necessary hn hu hs h)⟩
    · exact hb.1.1
  · unfold clipPlacement
    dsimp
    split
    · rename_i h
      rw [Int.cast_max, max_le_iff]
      exact ⟨hb.2.1, rounded_lower (bottom_limit hn hu hs) (bottom_necessary hn hu hs h)⟩
    · exact hb.2.1

theorem short_left_sound {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ} {b : SupportBox}
    (hn : Normalized f u p) (hu : InSupportBox b u)
    (hc : 27 * leftSpan f b ≤ 2 * scale) : ¬Strict p := by
  intro hs
  have h := left_limit hn hu hs
  have hc' : (27 : ℝ) * leftSpan f b ≤ 2 * (scale : ℝ) := by exact_mod_cast hc
  norm_num [scale] at *
  linarith

theorem short_bottom_sound {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ} {b : SupportBox}
    (hn : Normalized f u p) (hu : InSupportBox b u)
    (hc : 27 * bottomSpan f b ≤ 2 * scale) : ¬Strict p := by
  intro hs
  have h := bottom_limit hn hu hs
  have hc' : (27 : ℝ) * bottomSpan f b ≤ 2 * (scale : ℝ) := by exact_mod_cast hc
  norm_num [scale] at *
  linarith

#print axioms clipPlacement_contains
#print axioms short_left_sound
#print axioms short_bottom_sound

end Heilbronn
