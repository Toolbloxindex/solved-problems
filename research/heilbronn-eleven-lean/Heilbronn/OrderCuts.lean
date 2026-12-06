import Heilbronn.Support

namespace Heilbronn

private def lower (b : SupportBox) (i : Fin 6) (l : ℤ) : SupportBox :=
  fun j => if j = i then ⟨max (b j).lo l, (b j).hi⟩ else b j

private def upper (b : SupportBox) (i : Fin 6) (h : ℤ) : SupportBox :=
  fun j => if j = i then ⟨(b j).lo, min (b j).hi h⟩ else b j

private theorem lower_sound {b : SupportBox} {u : Parameters} (hb : InSupportBox b u)
    {i : Fin 6} {l : ℤ} (h : (l : ℝ) ≤ (scale : ℝ) * u i) :
    InSupportBox (lower b i l) u := by
  intro j
  by_cases hj : j = i
  · subst j
    simp [lower, Interval.Contains, Int.cast_max, (hb i).1, (hb i).2, h]
  · simpa [lower, hj] using hb j

private theorem upper_sound {b : SupportBox} {u : Parameters} (hb : InSupportBox b u)
    {i : Fin 6} {r : ℤ} (h : (scale : ℝ) * u i ≤ (r : ℝ)) :
    InSupportBox (upper b i r) u := by
  intro j
  by_cases hj : j = i
  · subst j
    simp [upper, Interval.Contains, Int.cast_min, (hb i).1, (hb i).2, h]
  · simpa [upper, hj] using hb j

private def restrictLE (b : SupportBox) (i j : Fin 6) : SupportBox :=
  lower (upper b i (b j).hi) j (b i).lo

private theorem restrictLE_sound {b : SupportBox} {u : Parameters} {i j : Fin 6}
    (hb : InSupportBox b u) (h : u i ≤ u j) : InSupportBox (restrictLE b i j) u := by
  have hm := mul_le_mul_of_nonneg_left h (by norm_num [scale] : (0 : ℝ) ≤ scale)
  exact lower_sound (upper_sound hb (hm.trans (hb j).2)) ((hb i).1.trans hm)

private def restrictFlush (b : SupportBox) : SupportBox :=
  lower (lower
    (upper (upper b 0 ((b 1).hi + (b 2).hi - (b 3).lo)) 3 ((b 1).hi + (b 2).hi - (b 0).lo))
    1 ((b 0).lo + (b 3).lo - (b 2).hi))
    2 ((b 0).lo + (b 3).lo - (b 1).hi)

private theorem restrictFlush_sound {b : SupportBox} {u : Parameters}
    (hb : InSupportBox b u) (h : u 0 + u 3 ≤ u 1 + u 2) :
    InSupportBox (restrictFlush b) u := by
  have hm := mul_le_mul_of_nonneg_left h (by norm_num [scale] : (0 : ℝ) ≤ scale)
  unfold restrictFlush
  refine lower_sound (lower_sound (upper_sound (upper_sound hb ?_) ?_) ?_) ?_
  · push_cast
    linarith [(hb 1).2, (hb 2).2, (hb 3).1]
  · push_cast
    linarith [(hb 1).2, (hb 2).2, (hb 0).1]
  · push_cast
    linarith [(hb 0).1, (hb 3).1, (hb 2).2]
  · push_cast
    linarith [(hb 0).1, (hb 3).1, (hb 1).2]

/-- §4 contact overlap and longer flush side constraints, rounded outwards at scale Q. -/
def tightenOrder (f : Family) (b : SupportBox) : SupportBox :=
  match f with
  | .f4 => b
  | .f5 => restrictLE (restrictLE (restrictLE b 2 0) 3 1) 1 0
  | .f6 => restrictFlush (restrictLE (restrictLE (restrictLE (restrictLE b 0 4) 4 1) 2 5) 5 3)

theorem tightenOrder_sound {f : Family} {b : SupportBox} {u : Parameters}
    (hb : InSupportBox b u) (h : SupportOrder f u) : InSupportBox (tightenOrder f b) u := by
  cases f
  · exact hb
  · exact restrictLE_sound (restrictLE_sound (restrictLE_sound hb h.1) h.2.1) h.2.2
  · exact restrictFlush_sound (restrictLE_sound
      (restrictLE_sound (restrictLE_sound (restrictLE_sound hb h.2.2.1) h.2.2.2.1)
        h.2.2.2.2.1) h.2.2.2.2.2.1) h.2.2.2.2.2.2

#print axioms tightenOrder_sound

end Heilbronn
