import Heilbronn.Corner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Heilbronn

theorem area_swap_front (p q r : Point ℝ) : area p q r = area q p r := by
  have hd : det p q r = -det q p r := by unfold det; ring
  simp only [area, hd, abs_neg]

theorem area_swap_back (p q r : Point ℝ) : area p q r = area p r q := by
  have hd : det p q r = -det p r q := by unfold det; ring
  simp only [area, hd, abs_neg]

theorem Strict.distinct {n : ℕ} {p : Fin n → Point ℝ} (h : Strict p) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : threshold < area (p i) (p j) (p k) := by
  rcases lt_or_gt_of_ne hij with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hjk with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hik with h₃ | h₃
  · exact h i j k h₁ h₂
  · exact False.elim (lt_asymm (lt_trans h₁ h₂) h₃)
  · rw [area_swap_back (p i) (p j) (p k)]
    exact h i k j h₃ h₂
  · rw [area_swap_back (p i) (p j) (p k), area_swap_front (p i) (p k) (p j)]
    exact h k i j h₃ h₁
  · rw [area_swap_front (p i) (p j) (p k)]
    exact h j i k h₁ h₃
  · rw [area_swap_front (p i) (p j) (p k), area_swap_back (p j) (p i) (p k)]
    exact h j k i h₂ h₃
  · exact False.elim (lt_asymm (lt_trans h₂ h₁) h₃)
  · rw [area_swap_front (p i) (p j) (p k), area_swap_back (p j) (p i) (p k),
      area_swap_front (p j) (p k) (p i)]
    exact h k j i h₂ h₁

/-- A unit-square upper bound for an n-point set, in ordinary area units. -/
def SmallSquareUpper (n : ℕ) (u : ℝ) : Prop :=
  ∀ p : Fin n → Point ℝ, Function.Injective p → (∀ i, InSquare (p i)) →
    ∃ i j k : Fin n, i < j ∧ j < k ∧ area (p i) (p j) (p k) ≤ u

/-- A vertical support pair on x = 0 supplies the left strip cut in §5. -/
theorem left_strip {p q r : Point ℝ} {L : ℝ}
    (hp : p.1 = 0) (hq : q.1 = 0) (hspan : 0 ≤ q.2 - p.2)
    (hL : q.2 - p.2 ≤ L) (hx : 0 ≤ r.1) (ha : threshold < area p q r) :
    2 / 27 < L * r.1 := by
  have hd : det p q r = -(q.2 - p.2) * r.1 := by simp [det, hp, hq]; ring
  have hnon := mul_nonneg hspan hx
  have hle := mul_le_mul_of_nonneg_right hL hx
  rw [area, hd, neg_mul, abs_neg, abs_of_nonneg hnon, threshold] at ha
  linarith

/-- A horizontal support pair on y = 0 supplies the bottom strip cut in §5. -/
theorem bottom_strip {p q r : Point ℝ} {D : ℝ}
    (hp : p.2 = 0) (hq : q.2 = 0) (hspan : 0 ≤ q.1 - p.1)
    (hD : q.1 - p.1 ≤ D) (hy : 0 ≤ r.2) (ha : threshold < area p q r) :
    2 / 27 < D * r.2 := by
  have hd : det p q r = (q.1 - p.1) * r.2 := by simp [det, hp, hq]
  have hnon := mul_nonneg hspan hy
  have hle := mul_le_mul_of_nonneg_right hD hy
  rw [area, hd, abs_of_nonneg hnon, threshold] at ha
  linarith

/-- The area scaling used for all three strip rectangle tests in §5. -/
theorem strip_rectangle {n : ℕ} {p : Fin n → Point ℝ} {x y u : ℝ}
    (bound : SmallSquareUpper n u) (hx : x < 1) (hy : y < 1)
    (inside : ∀ i, (x ≤ (p i).1 ∧ (p i).1 ≤ 1) ∧ (y ≤ (p i).2 ∧ (p i).2 ≤ 1))
    (inj : Function.Injective p) (hcut : (1 - x) * (1 - y) * u ≤ threshold) :
    ¬Strict p := by
  let q (i : Fin n) : Point ℝ := (((p i).1 - x) / (1 - x), ((p i).2 - y) / (1 - y))
  have hx' : 0 < 1 - x := sub_pos.mpr hx
  have hy' : 0 < 1 - y := sub_pos.mpr hy
  have hq i : InSquare (q i) := by
    obtain ⟨⟨hxl, hxh⟩, hyl, hyh⟩ := inside i
    exact ⟨⟨div_nonneg (sub_nonneg.mpr hxl) hx'.le, (div_le_one hx').mpr (by linarith)⟩,
      div_nonneg (sub_nonneg.mpr hyl) hy'.le, (div_le_one hy').mpr (by linarith)⟩
  have hqinj : Function.Injective q := by
    intro i j h
    apply inj
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change ((p i).1 - x) / (1 - x) = ((p j).1 - x) / (1 - x) at h₁
    change ((p i).2 - y) / (1 - y) = ((p j).2 - y) / (1 - y) at h₂
    rw [div_eq_div_iff hx'.ne' hx'.ne'] at h₁
    rw [div_eq_div_iff hy'.ne' hy'.ne'] at h₂
    exact Prod.ext (by nlinarith [mul_left_cancel₀ hx'.ne' (by linarith : (1-x) * ((p i).1 - x) = (1-x) * ((p j).1 - x))])
      (by nlinarith [mul_left_cancel₀ hy'.ne' (by linarith : (1-y) * ((p i).2 - y) = (1-y) * ((p j).2 - y))])
  obtain ⟨i, j, k, hij, hjk, hsmall⟩ := bound q hqinj hq
  have hd : det (p i) (p j) (p k) = (1 - x) * (1 - y) * det (q i) (q j) (q k) := by
    unfold q det
    field_simp
    ring
  have ha : area (p i) (p j) (p k) = (1 - x) * (1 - y) * area (q i) (q j) (q k) := by
    rw [area, area, hd, abs_mul, abs_of_nonneg (mul_nonneg hx'.le hy'.le)]
    ring
  intro hs
  exact (not_lt_of_ge (ha.trans_le ((mul_le_mul_of_nonneg_left hsmall
    (mul_nonneg hx'.le hy'.le)).trans hcut))) (hs i j k hij hjk)

#print axioms left_strip
#print axioms bottom_strip
#print axioms strip_rectangle

end Heilbronn
