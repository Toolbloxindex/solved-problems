module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.CubicDiscriminant

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiDiagonalControls

noncomputable def f2 (u x : ℝ) : ℝ :=
  (1 + u)^2 + (14 + 10*u)*x + (21 - 6*u - 3*u^2)*x^2 + 2*(2-u)*(1-u)*x^3

noncomputable def cubicDisc (a b c d : ℝ) : ℝ :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

/-- The cubic discriminant of the second diagonal numerator after removing its factor x. -/
noncomputable def disc (u : ℝ) : ℝ :=
  let a := 2*(2-u)*(1-u)
  let b := 21 - 6*u - 3*u^2
  let c := 14 + 10*u
  let d := (1+u)^2
  cubicDisc a b c d

theorem disc_pos_shift (s : ℝ) :
    disc (2+s) = 11376-198368*s-274352*s^2-164928*s^3-53744*s^4-9440*s^5-720*s^6 := by
  unfold disc cubicDisc
  ring

theorem disc_neg_shift (s : ℝ) :
    disc (-1-s) = 6144-25600*s-18176*s^2-19200*s^3-9344*s^4-3520*s^5-720*s^6 := by
  unfold disc cubicDisc
  ring

theorem f2_at_two (x : ℝ) : f2 2 x = 9 + 34*x - 3*x^2 := by
  unfold f2
  ring

theorem f2_at_three_pos {x : ℝ} (hx : 0 ≤ x) : 0 < f2 3 x := by
  have h : f2 3 x = 4*(x*(x-3)^2+2*x+4) := by unfold f2; ring
  rw [h]
  positivity

theorem disc_positive_cut_bracket : 0 < disc (41/20) ∧ disc (33/16) < 0 := by
  norm_num [disc, cubicDisc]

theorem disc_negative_cut_bracket : 0 < disc (-(6/5)) ∧ disc (-(121/100)) < 0 := by
  norm_num [disc, cubicDisc]

theorem f2_at_three_disc : disc 3 = -690176 := by
  norm_num [disc, cubicDisc]

theorem signed_sample :
    f2 (-(6/5)) (-2) < 0 ∧ 0 < f2 (-(6/5)) (-1) ∧
    f2 (-(6/5)) (-(1/20)) < 0 ∧ 0 < f2 (-(6/5)) 0 := by
  norm_num [f2]

noncomputable def weight (u : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + u)

/-- The source entries J(n+k,n;u), reindexed by rank k and column n. -/
noncomputable def diagonal (u : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | k+1 => Nat.rec 0 (fun n residue => residue + weight u (n+1) * diagonal u k (n+1))

private noncomputable def diagonalOne (u n : ℝ) : ℝ :=
  n * (n+1) * (2*n+1+3*u) / 6

private theorem diagonal_one (u : ℝ) (n : ℕ) :
    diagonal u 1 n = diagonalOne u n := by
  induction n with
  | zero => norm_num [diagonal, diagonalOne]
  | succ n ih =>
    change diagonal u 1 n + weight u (n+1) * 1 = _
    rw [mul_one, ih]
    simp only [weight, Nat.cast_succ]
    unfold diagonalOne
    ring

noncomputable def chooseSix (n : ℝ) : ℝ :=
  n * (n-1) * (n-2) * (n-3) * (n-4) * (n-5) / 720

/-- Falling-factorial form for the n-th coefficient of x F₂(x;u) / (1-x)⁷. -/
noncomputable def secondSeriesCoeff (u n : ℝ) : ℝ :=
  (1+u)^2 * chooseSix (n+5) + (14+10*u) * chooseSix (n+4) +
    (21-6*u-3*u^2) * chooseSix (n+3) + 2*(2-u)*(1-u) * chooseSix (n+2)

theorem diagonal_two (u : ℝ) (n : ℕ) :
    diagonal u 2 n = secondSeriesCoeff u n := by
  induction n with
  | zero => norm_num [diagonal, secondSeriesCoeff, chooseSix]
  | succ n ih =>
    change diagonal u 2 n + weight u (n+1) * diagonal u 1 (n+1) = _
    rw [ih, diagonal_one]
    simp only [weight, Nat.cast_succ]
    unfold diagonalOne secondSeriesCoeff chooseSix
    ring

/-- If r is a root, division by x-r leaves the quadratic with coefficients a, B, C. -/
theorem cubic_at_root_factored {a b c d r : ℝ} (h : a*r^3+b*r^2+c*r+d=0)
    (x : ℝ) :
    a*x^3+b*x^2+c*x+d = (x-r)*(a*x^2+(b+a*r)*x+(c+b*r+a*r^2)) := by
  have hd : d = -(a*r^3+b*r^2+c*r) := by linarith
  rw [hd]
  ring

theorem cubic_disc_at_root {a b c d r : ℝ} (h : a*r^3+b*r^2+c*r+d=0) :
    cubicDisc a b c d =
      ((b+a*r)^2-4*a*(c+b*r+a*r^2))*(a*r^2+(b+a*r)*r+(c+b*r+a*r^2))^2 := by
  have hd : d = -(a*r^3+b*r^2+c*r) := by linarith
  rw [hd]
  unfold cubicDisc
  ring

theorem cubic_disc_criterion_at_root {a b c d r : ℝ} (h : a*r^3+b*r^2+c*r+d=0) :
    0 ≤ cubicDisc a b c d ↔ 0 ≤ (b+a*r)^2-4*a*(c+b*r+a*r^2) := by
  rw [cubic_disc_at_root h]
  constructor
  · intro hh
    by_cases hq : a*r^2+(b+a*r)*r+(c+b*r+a*r^2) = 0
    · have he : (b+a*r)^2-4*a*(c+b*r+a*r^2) = (2*a*r+(b+a*r))^2 := by
        calc
          _ = (2*a*r+(b+a*r))^2 -
                4*a*(a*r^2+(b+a*r)*r+(c+b*r+a*r^2)) := by ring
          _ = _ := by rw [hq, mul_zero, sub_zero]
      rw [he]
      positivity
    · by_contra! hneg
      exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hq))
  · intro hh
    exact mul_nonneg hh (sq_nonneg _)

end JacobiDiagonalControls

namespace JacobiDiscriminantInterval

open JacobiDiagonalControls

theorem disc_mid_pos {u : ℝ} (hl : -1 ≤ u) (hr : u ≤ 2) :
    0 < disc u := by
  let t : ℝ := (u+1)/3
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 ≤ 1-t := by dsimp [t]; linarith
  have h : disc u =
      6144*(1-t)^6 + 113664*t*(1-t)^5 + 312576*t^2*(1-t)^4 +
      754944*t^3*(1-t)^3 + 676992*t^4*(1-t)^2 + 663360*t^5*(1-t) + 11376*t^6 := by
    dsimp [t, disc, cubicDisc]
    ring
  rw [h]
  by_cases hzero : t = 0
  · simp [hzero]
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
    positivity

theorem disc_right_strict {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) :
    disc y < disc x := by
  rw [show x = 2+(x-2) by ring, show y = 2+(y-2) by ring, disc_pos_shift, disc_pos_shift]
  have hx' : 0 ≤ x-2 := sub_nonneg.mpr hx
  have hxy' : x-2 ≤ y-2 := sub_le_sub_right hxy.le 2
  have hp (n : ℕ) : (x-2)^n ≤ (y-2)^n := pow_le_pow_left₀ hx' hxy' n
  linarith only [hxy, hp 2, hp 3, hp 4, hp 5, hp 6]

theorem disc_left_strict {x y : ℝ} (hy : y ≤ -1) (hxy : x < y) :
    disc x < disc y := by
  rw [show x = -1-(-1-x) by ring, show y = -1-(-1-y) by ring, disc_neg_shift, disc_neg_shift]
  have hy' : 0 ≤ -1-y := sub_nonneg.mpr hy
  have hxy' : -1-y ≤ -1-x := sub_le_sub_left hxy.le (-1)
  have hp (n : ℕ) : (-1-y)^n ≤ (-1-x)^n := pow_le_pow_left₀ hy' hxy' n
  linarith only [hxy, hp 2, hp 3, hp 4, hp 5, hp 6]

/-- Once the two endpoint equations are checked, no other component of the discriminant
superlevel set can occur. -/
theorem disc_nonneg_iff_between {left right : ℝ} (hl : left ≤ -1) (hr : 2 ≤ right)
    (hleft : disc left = 0) (hright : disc right = 0) (u : ℝ) :
    0 ≤ disc u ↔ left ≤ u ∧ u ≤ right := by
  constructor
  · intro hu
    constructor
    · by_contra! hut
      have h := disc_left_strict hl hut
      linarith
    · by_contra! hut
      have h := disc_right_strict hr hut
      linarith
  · rintro ⟨hlu, hur⟩
    rcases lt_trichotomy u (-1) with hum | hum | hum
    · rcases hlu.eq_or_lt with h | h
      · rw [← h, hleft]
      · have h' := disc_left_strict hum.le h
        linarith
    · exact (disc_mid_pos hum.ge (by linarith)).le
    · by_cases hu : u ≤ 2
      · exact (disc_mid_pos hum.le hu).le
      · rcases hur.eq_or_lt with h | h
        · rw [h, hright]
        · have h' := disc_right_strict (le_of_not_ge hu) h
          linarith

end JacobiDiscriminantInterval

namespace JacobiRankTwo

open JacobiDiagonalControls JacobiDiscriminantInterval Set

private theorem monic_cubic_has_root (b c d : ℝ) :
    ∃ r : ℝ, r^3 + b*r^2 + c*r + d = 0 := by
  let R := 1 + |b| + |c| + |d|
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have hR0 : 0 ≤ R := by linarith
  have hR2 : 1 ≤ R^2 := by nlinarith
  have hRr : R ≤ R^2 := by nlinarith [mul_nonneg hR0 (sub_nonneg.mpr hR)]
  have hB : |b*R^2| ≤ |b| *R^2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg R)]
  have hC : |c*R| ≤ |c| *R^2 := by
    rw [abs_mul, abs_of_nonneg hR0]
    exact mul_le_mul_of_nonneg_left hRr (abs_nonneg c)
  have hD : |d| ≤ |d| *R^2 := by
    simpa using mul_le_mul_of_nonneg_left hR2 (abs_nonneg d)
  have hs : (|b|+|c|+|d|)*R^2 < R^3 := by
    have he : |b|+|c|+|d| = R-1 := by dsimp [R]; ring
    rw [he]
    nlinarith [sq_pos_of_ne_zero (ne_of_gt (show R > 0 by linarith))]
  have negAbs (x : ℝ) : -(|x|) ≤ x := (abs_le.mp (le_rfl : |x| ≤ |x|)).1
  have hlo : (-R)^3 + b*(-R)^2 + c*(-R) + d ≤ 0 := by
    nlinarith [le_abs_self (b*R^2), negAbs (c*R), le_abs_self d]
  have hhi : 0 ≤ R^3 + b*R^2 + c*R + d := by
    nlinarith [negAbs (b*R^2), negAbs (c*R), negAbs d]
  let f : ℝ → ℝ := fun x => x^3 + b*x^2+c*x+d
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (show -R ≤ R by linarith)
    hf.continuousOn (show (0 : ℝ) ∈ Icc (f (-R)) (f R) from ⟨hlo,hhi⟩)
  exact ⟨r, hr⟩

private theorem cubic_has_root {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    ∃ r : ℝ, a*r^3+b*r^2+c*r+d=0 := by
  obtain ⟨r,hr⟩ := monic_cubic_has_root (b/a) (c/a) (d/a)
  exact ⟨r, by
    field_simp [ha] at hr
    linear_combination hr⟩

private theorem quadratic_factors {a : ℝ} (ha : a ≠ 0) {b c : ℝ}
    (h : 0 ≤ b^2-4*a*c) :
    ∃ s t : ℝ, ∀ x : ℝ, a*x^2+b*x+c = a*(x-s)*(x-t) := by
  let z := Real.sqrt (b^2-4*a*c)
  have hz : z^2 = b^2-4*a*c := Real.sq_sqrt h
  refine ⟨(-b+z)/(2*a), (-b-z)/(2*a), fun x => ?_⟩
  field_simp [ha]
  linear_combination hz

/-- A nondegenerate real cubic splits into three real linear factors iff its discriminant
is nonnegative. The factors may repeat. -/
theorem cubic_factors_iff {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (∃ r s t : ℝ, ∀ x : ℝ, a*x^3+b*x^2+c*x+d = a*(x-r)*(x-s)*(x-t)) ↔
      0 ≤ cubicDisc a b c d := by
  constructor
  · rintro ⟨r,s,t,h⟩
    have h0 := h 0
    have h1 := h 1
    have hm := h (-1)
    have hd : d = -a*r*s*t := by linear_combination h0
    have hb : b = -a*(r+s+t) := by linear_combination (h1+hm)/2-h0
    have hc : c = a*(r*s+r*t+s*t) := by linear_combination (h1-hm)/2
    rw [hb,hc,hd]
    have id : cubicDisc a (-a*(r+s+t)) (a*(r*s+r*t+s*t)) (-a*r*s*t) =
        a^4*(r-s)^2*(r-t)^2*(s-t)^2 := by unfold cubicDisc; ring
    rw [id]
    positivity
  · intro h
    obtain ⟨r,hr⟩ := cubic_has_root ha b c d
    have hq := (cubic_disc_criterion_at_root hr).mp h
    obtain ⟨s,t,hs⟩ := quadratic_factors ha hq
    refine ⟨r,s,t,fun x => ?_⟩
    rw [cubic_at_root_factored hr x, hs x]
    ring

/-- The endpoint equations and strict outer monotonicity determine a single discriminant
interval. The rational endpoint brackets resolve the quadratic degree drops at 1 and 2. -/
theorem disc_interval :
    ∃ left ∈ Ioo (-(121/100) : ℝ) (-(6/5)),
      ∃ right ∈ Ioo (41/20 : ℝ) (33/16),
        disc left = 0 ∧ disc right = 0 ∧
          ∀ u : ℝ, 0 ≤ disc u ↔ left ≤ u ∧ u ≤ right := by
  let l₀ : ℝ := -(121/100)
  let l₁ : ℝ := -(6/5)
  let r₀ : ℝ := 41/20
  let r₁ : ℝ := 33/16
  have hc : Continuous disc := by unfold disc cubicDisc; fun_prop
  obtain ⟨left, ⟨hll, hlr⟩, hl⟩ := intermediate_value_Icc
    (show l₀ ≤ l₁ by norm_num [l₀, l₁]) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (disc l₀) (disc l₁) from
      ⟨disc_negative_cut_bracket.2.le, disc_negative_cut_bracket.1.le⟩)
  obtain ⟨right, ⟨hrl, hrr⟩, hr⟩ := intermediate_value_Icc'
    (show r₀ ≤ r₁ by norm_num [r₀, r₁]) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (disc r₁) (disc r₀) from
      ⟨disc_positive_cut_bracket.2.le, disc_positive_cut_bracket.1.le⟩)
  have hall : l₀ < left ∧ left < l₁ := by
    refine ⟨lt_of_le_of_ne hll ?_, lt_of_le_of_ne hlr ?_⟩
    · intro h
      rw [← h] at hl
      exact (ne_of_lt disc_negative_cut_bracket.2) hl
    · intro h
      rw [h] at hl
      exact (ne_of_gt disc_negative_cut_bracket.1) hl
  have harr : r₀ < right ∧ right < r₁ := by
    refine ⟨lt_of_le_of_ne hrl ?_, lt_of_le_of_ne hrr ?_⟩
    · intro h
      rw [← h] at hr
      exact (ne_of_gt disc_positive_cut_bracket.1) hr
    · intro h
      rw [h] at hr
      exact (ne_of_lt disc_positive_cut_bracket.2) hr
  refine ⟨left, hall, right, harr, hl, hr, disc_nonneg_iff_between ?_ ?_ hl hr⟩
  · dsimp [l₁] at hlr
    linarith
  · dsimp [r₀] at hrl
    linarith

/-- The rank-two numerator's real factorization, including both quadratic parameters.
The removed factor of x contributes one additional real zero. -/
def factors (u : ℝ) : Prop :=
  let a := 2*(2-u)*(1-u)
  let b := 21-6*u-3*u^2
  if a = 0 then
    ∃ r s : ℝ, ∀ x : ℝ, f2 u x = b*(x-r)*(x-s)
  else
    ∃ r s t : ℝ, ∀ x : ℝ, f2 u x = a*(x-r)*(x-s)*(x-t)

private theorem f2_at_one (x : ℝ) : f2 1 x = 4+24*x+12*x^2 := by
  unfold f2
  ring

theorem factors_iff_disc (u : ℝ) : factors u ↔ 0 ≤ disc u := by
  unfold factors
  dsimp only
  split
  · rename_i ha
    have hu : u = 2 ∨ u = 1 := by
      rcases mul_eq_zero.mp ha with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hu with rfl | rfl
    · have hd : 0 ≤ disc 2 := le_of_lt (disc_mid_pos (by norm_num) le_rfl)
      refine iff_of_true ?_ hd
      obtain ⟨r,s,hr⟩ := quadratic_factors (a := -3) (b := 34) (c := 9)
        (by norm_num) (by norm_num)
      exact ⟨r,s, fun x => by rw [f2_at_two]; linear_combination hr x⟩
    · have hd : 0 ≤ disc 1 := le_of_lt (disc_mid_pos (by norm_num) (by norm_num))
      refine iff_of_true ?_ hd
      obtain ⟨r,s,hr⟩ := quadratic_factors (a := 12) (b := 24) (c := 4)
        (by norm_num) (by norm_num)
      exact ⟨r,s, fun x => by rw [f2_at_one]; linear_combination hr x⟩
  · rename_i ha
    have h := cubic_factors_iff ha (21-6*u-3*u^2) (14+10*u) ((1+u)^2)
    have hx (x : ℝ) : f2 u x =
        (2*(2-u)*(1-u))*x^3+(21-6*u-3*u^2)*x^2+(14+10*u)*x+(1+u)^2 := by
      unfold f2
      ring
    simpa only [hx, disc] using h

theorem rank_two_sharp :
    ∃ left ∈ Ioo (-(121/100) : ℝ) (-(6/5)),
      ∃ right ∈ Ioo (41/20 : ℝ) (33/16),
        disc left = 0 ∧ disc right = 0 ∧
          ∀ u : ℝ, factors u ↔ left ≤ u ∧ u ≤ right := by
  obtain ⟨l, hl, r, hr, hdl, hdr, h⟩ := disc_interval
  exact ⟨l, hl, r, hr, hdl, hdr, fun u => (factors_iff_disc u).trans (h u)⟩

end JacobiRankTwo

namespace JacobiRankTwoSource

open Polynomial JacobiDiagonalControls JacobiRankTwo Set

private instance : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective

noncomputable def reduced (u : ℝ) : Cubic ℝ :=
  ⟨2*(2-u)*(1-u), 21-6*u-3*u^2, 14+10*u, (1+u)^2⟩

/-- The literal second-diagonal numerator in Lin–Zeng's denominator convention. -/
noncomputable def secondNumerator (u : ℝ) : ℝ[X] := X * (reduced u).toPoly

theorem reduced_eval (u x : ℝ) : (reduced u).toPoly.eval x = f2 u x := by
  simp [reduced, Cubic.toPoly, f2]
  ring

theorem secondNumerator_eval (u x : ℝ) : (secondNumerator u).eval x = x * f2 u x := by
  simp [secondNumerator, reduced_eval]

private theorem b_ne_zero_of_a_zero {u : ℝ} (ha : (reduced u).a = 0) :
    (reduced u).b ≠ 0 := by
  change 2*(2-u)*(1-u) = 0 at ha
  rcases mul_eq_zero.mp ha with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · have hu : u = 2 := by linarith
      norm_num [hu, reduced]
  · have hu : u = 1 := by linarith
    norm_num [hu, reduced]

theorem splits_iff_factors (u : ℝ) : (secondNumerator u).Splits ↔ factors u := by
  rw [secondNumerator, splits_X_mul]
  change (reduced u).toPoly.Splits ↔
    if (reduced u).a = 0 then
      ∃ r s : ℝ, ∀ x : ℝ, f2 u x = (reduced u).b*(x-r)*(x-s)
    else
      ∃ r s t : ℝ, ∀ x : ℝ, f2 u x = (reduced u).a*(x-r)*(x-s)*(x-t)
  split
  · rename_i ha
    have hb := b_ne_zero_of_a_zero ha
    constructor
    · intro hs
      have hcard : (reduced u).toPoly.roots.card = 2 :=
        hs.natDegree_eq_card_roots.symm.trans (Cubic.natDegree_of_b_ne_zero ha hb)
      obtain ⟨r,s,hroots⟩ := Multiset.card_eq_two.mp hcard
      refine ⟨r,s,fun x => ?_⟩
      have hx := hs.eval_eq_prod_roots x
      rw [reduced_eval, Cubic.leadingCoeff_of_b_ne_zero ha hb, hroots] at hx
      simpa [mul_assoc] using hx
    · rintro ⟨r,s,h⟩
      have hp : (reduced u).toPoly = C (reduced u).b * (X-C r) * (X-C s) :=
        Polynomial.funext (fun x => by simpa [reduced_eval] using h x)
      rw [hp]
      exact (((Splits.C _).mul (Splits.X_sub_C r)).mul (Splits.X_sub_C s))
  · rename_i ha
    constructor
    · intro hs
      have hcard : (reduced u).toPoly.roots.card = 3 :=
        hs.natDegree_eq_card_roots.symm.trans (Cubic.natDegree_of_a_ne_zero ha)
      obtain ⟨r,s,t,hroots⟩ := Multiset.card_eq_three.mp hcard
      refine ⟨r,s,t,fun x => ?_⟩
      have hx := hs.eval_eq_prod_roots x
      rw [reduced_eval, Cubic.leadingCoeff_of_a_ne_zero ha, hroots] at hx
      simpa [mul_assoc] using hx
    · rintro ⟨r,s,t,h⟩
      have hp : (reduced u).toPoly = C (reduced u).a * (X-C r) * (X-C s) * (X-C t) :=
        Polynomial.funext (fun x => by simpa [reduced_eval] using h x)
      rw [hp]
      exact ((((Splits.C _).mul (Splits.X_sub_C r)).mul (Splits.X_sub_C s)).mul (Splits.X_sub_C t))

/-- Over all real parameters, the second Jacobi–Stirling diagonal numerator splits
over the reals exactly on the interval between the two indicated discriminant zeros. -/
theorem secondNumerator_splits_sharp :
    ∃ left ∈ Ioo (-(121/100) : ℝ) (-(6/5)),
      ∃ right ∈ Ioo (41/20 : ℝ) (33/16),
        disc left = 0 ∧ disc right = 0 ∧
          ∀ u : ℝ, (secondNumerator u).Splits ↔ left ≤ u ∧ u ≤ right := by
  obtain ⟨l, hl, r, hr, hdl, hdr, h⟩ := rank_two_sharp
  exact ⟨l, hl, r, hr, hdl, hdr, fun u => (splits_iff_factors u).trans (h u)⟩

end JacobiRankTwoSource
