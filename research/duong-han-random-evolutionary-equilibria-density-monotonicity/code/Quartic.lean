import Certificates

namespace DuongHan

noncomputable section

/-- Legendre polynomials evaluated at x, normalized by P₀ = 1 and P₁ = x. -/
def P : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => ((2*((n : ℝ)+1)+1)*x*P (n+1) x - ((n : ℝ)+1)*P n x)/((n : ℝ)+2)

lemma recP (n : ℕ) (x : ℝ) :
    ((n : ℝ)+2)*P (n+2) x = (2*((n : ℝ)+1)+1)*x*P (n+1) x - ((n : ℝ)+1)*P n x := by
  rw [P]
  field_simp

lemma P_growth {x : ℝ} (hx : 1 < x) (n : ℕ) : 0 < P n x ∧ P n x < P (n+1) x := by
  induction n with
  | zero => simpa [P] using And.intro (by norm_num : (0 : ℝ) < 1) hx
  | succ n ih =>
    have h : 0 < (2*((n : ℝ)+1)+1)*(x-1)*P (n+1) x + ((n : ℝ)+1)*(P (n+1) x-P n x) :=
      add_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hx)) (ih.1.trans ih.2))
        (mul_pos (by positivity) (sub_pos.mpr ih.2))
    have hr := recP n x
    have hscale : 0 < ((n : ℝ)+2)*(P (n+2) x-P (n+1) x) := by linarith only [hr, h]
    exact ⟨ih.1.trans ih.2, sub_pos.mp (pos_of_mul_pos_right hscale (by positivity))⟩

def L (d next current previous : ℝ) : ℝ :=
  (2*d+1)*current^4 - previous^2*((2*d-1)*next^2 + 2*current^2)

def Q (d x r : ℝ) : ℝ :=
  (2*d+1)*(d+1)^2*r^4 - (2*d-1)*((2*d+1)*x*r-d)^2 - 2*(d+1)^2*r^2

def Q1 (d x r : ℝ) : ℝ :=
  4*(2*d+1)*(d+1)^2*r^3 - 2*(2*d-1)*(2*d+1)*x*((2*d+1)*x*r-d) - 4*(d+1)^2*r

def Q2 (d x r : ℝ) : ℝ :=
  12*(2*d+1)*(d+1)^2*r^2 - 2*(2*d-1)*(2*d+1)^2*x^2 - 4*(d+1)^2

def F (d x r : ℝ) : ℝ := d*(d-2)*r^2 - 2*(d^2-3*d+1)*x*r + (d-1)^2 - (2*d-1)*x^2

def T (d x r : ℝ) : ℝ := ((2*d+1)*x-d/r)/(d+1)

private def Xnum (d u : ℝ) := d*u^2+d-2
private def Bnum (d u : ℝ) := (2*d-1)*u^2-1
private def Den (d u : ℝ) := 2*(d-1)*u

private lemma parts_pos {d u : ℝ} (hd : 3 ≤ d) (hu : 1 < u) :
    0 < Den d u ∧ 0 < Bnum d u := by
  have hd' : 0 < d-1 := by linarith
  have hu' : 0 < u-1 := by linarith
  have hu2 : 0 < u^2-1 := by nlinarith [mul_pos hu' (show 0 < u+1 by linarith)]
  constructor
  · unfold Den
    positivity
  · unfold Bnum
    have h : 0 < (2*d-1)*(u^2-1) := mul_pos (by linarith) hu2
    linarith

private lemma param_step (d u : ℝ) (hd : 3 ≤ d) (hu : 1 < u) :
    0 < F (d+1) (Xnum d u / Den d u) (T d (Xnum d u / Den d u) (Bnum d u / Den d u)) := by
  obtain ⟨hD, hM⟩ := parts_pos hd hu
  have he : 0 < d+1 := by linarith
  have hm : 0 < d-1 := by linarith
  have hd' : 0 < d := by linarith
  have h2d : 0 < 2*d-1 := by linarith
  have hu2 : 0 < u^2-1 := by nlinarith [mul_pos (show 0 < u-1 by linarith) (show 0 < u+1 by linarith)]
  have hid :
      F (d+1) (Xnum d u / Den d u) (T d (Xnum d u / Den d u) (Bnum d u / Den d u)) =
      (4*(2*d-1)*(d-1)^3*(d+1)*d^2*u^2*(u^2-1)^2)/((Den d u)^2*((d+1)*Bnum d u)^2) := by
    unfold F T
    field_simp [hD.ne', hM.ne', he.ne']
    unfold Xnum Bnum Den
    ring
  rw [hid]
  positivity

private lemma param_quartic (d u : ℝ) (hd : 3 ≤ d) (hu : 1 < u) :
    0 < Q d (Xnum d u / Den d u) (Bnum d u / Den d u) ∧
    0 < Q1 d (Xnum d u / Den d u) (Bnum d u / Den d u) ∧
    0 < Q2 d (Xnum d u / Den d u) (Bnum d u / Den d u) := by
  obtain ⟨hD, _⟩ := parts_pos hd hu
  have hk : 0 ≤ d-3 := by linarith
  have hw : 0 < u-1 := by linarith
  have h0 := cert_quartic_pos (d-3) (u-1) hk hw.le
  have h1 := cert_first_pos (d-3) (u-1) hk hw.le
  have h2 := cert_second_pos (d-3) (u-1) hk hw.le
  have i0 : Q d (Xnum d u / Den d u) (Bnum d u / Den d u) =
      (u-1)*cert_quartic (d-3) (u-1)/(Den d u)^4 := by
    unfold Q
    field_simp [hD.ne']
    unfold Xnum Bnum Den cert_quartic
    ring
  have i1 : Q1 d (Xnum d u / Den d u) (Bnum d u / Den d u) =
      cert_first (d-3) (u-1)/(Den d u)^3 := by
    unfold Q1
    field_simp [hD.ne']
    unfold Xnum Bnum Den cert_first
    ring
  have i2 : Q2 d (Xnum d u / Den d u) (Bnum d u / Den d u) =
      cert_second (d-3) (u-1)/(Den d u)^2 := by
    unfold Q2
    field_simp [hD.ne']
    unfold Xnum Bnum Den cert_second
    ring
  rw [i0, i1, i2]
  exact ⟨by positivity, by positivity, by positivity⟩

def B (d x : ℝ) : ℝ :=
  ((d^2-3*d+1)*x + (d-1)*Real.sqrt ((d-1)^2*x^2-d*(d-2)))/(d*(d-2))

private lemma rad_pos {d x : ℝ} (hd : 3 ≤ d) (hx : 1 < x) :
    1 < (d-1)^2*x^2-d*(d-2) := by
  have hx2 : 0 < x^2-1 := by nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < x+1 by linarith)]
  have h : 0 < (d-1)^2*(x^2-1) := mul_pos (sq_pos_of_pos (by linarith : 0 < d-1)) hx2
  linarith

private lemma bound_root {d x : ℝ} (hd : 3 ≤ d) (hx : 1 < x) :
    F d x (B d x) = 0 := by
  have hd0 : d ≠ 0 := by linarith
  have hm0 : d-2 ≠ 0 := by linarith
  let s := Real.sqrt ((d-1)^2*x^2-d*(d-2))
  have hs := Real.sq_sqrt (show 0 ≤ (d-1)^2*x^2-d*(d-2) by linarith [rad_pos hd hx])
  change s^2 = _ at hs
  change F d x (((d^2-3*d+1)*x+(d-1)*s)/(d*(d-2))) = 0
  unfold F
  field_simp [hd0, hm0]
  linear_combination (d-1)^2 * hs

private lemma bound_above_x {d x : ℝ} (hd : 3 ≤ d) (hx : 1 < x) :
    x < B d x := by
  let s := Real.sqrt ((d-1)^2*x^2-d*(d-2))
  have hs := Real.sq_sqrt (show 0 ≤ (d-1)^2*x^2-d*(d-2) by linarith [rad_pos hd hx])
  change s^2 = _ at hs
  have hxx : 0 < x^2-1 := by nlinarith
  have hh : 0 < d*(d-2)*(x^2-1) := mul_pos (mul_pos (by linarith) (by linarith)) hxx
  have hsx : x < s := by nlinarith [Real.sqrt_nonneg ((d-1)^2*x^2-d*(d-2))]
  unfold B
  apply (lt_div_iff₀ (mul_pos (by linarith : 0 < d) (by linarith : 0 < d-2))).2
  change _ < (d^2-3*d+1)*x + (d-1)*s
  linarith only [mul_pos (show 0 < d-1 by linarith) (sub_pos.mpr hsx)]

private lemma bound_param {d x : ℝ} (hd : 3 ≤ d) (hx : 1 < x) :
    ∃ u : ℝ, 1 < u ∧ x = Xnum d u / Den d u ∧ B d x = Bnum d u / Den d u := by
  let s := Real.sqrt ((d-1)^2*x^2-d*(d-2))
  let u := ((d-1)*x+s)/d
  have hd' : 0 < d := by linarith
  have hs1 : 1 < s := by
    change 1 < Real.sqrt _
    exact (Real.lt_sqrt (by norm_num)).2 (by simpa using rad_pos hd hx)
  have hs := Real.sq_sqrt (show 0 ≤ (d-1)^2*x^2-d*(d-2) by linarith [rad_pos hd hx])
  change s^2 = _ at hs
  have hu : 1 < u := by
    dsimp [u]
    apply (lt_div_iff₀ hd').2
    linarith [mul_pos (show 0 < d-1 by linarith) (sub_pos.mpr hx)]
  obtain ⟨hD, _⟩ := parts_pos hd hu
  refine ⟨u, hu, ?_, ?_⟩
  · apply (eq_div_iff hD.ne').2
    unfold Xnum Den
    dsimp [u]
    field_simp [hd'.ne']
    linear_combination -hs
  · apply (eq_div_iff hD.ne').2
    unfold B Bnum Den
    change (((d^2-3*d+1)*x + (d-1)*s)/(d*(d-2))) * (2*(d-1)*u) = _
    dsimp [u]
    field_simp [hd'.ne', show d-2 ≠ 0 by linarith]
    linear_combination d*hs

private lemma bound_compare {d x y : ℝ} (hd : 3 ≤ d) (hx : 1 < x)
    (hy : x < y) (hf : 0 < F d x y) : B d x < y := by
  have hb := bound_above_x hd hx
  have hroot := bound_root hd hx
  have ha : 0 < d*(d-2) := mul_pos (by linarith) (by linarith)
  have hfactor : 0 < d*(d-2)*(y+B d x) - 2*(d^2-3*d+1)*x := by
    linarith only [mul_pos ha (show 0 < (y-x)+(B d x-x) by linarith),
      mul_pos (show 0 < d-1 by linarith) (show 0 < x by linarith)]
  have hid : F d x y - F d x (B d x) =
      (y-B d x)*(d*(d-2)*(y+B d x)-2*(d^2-3*d+1)*x) := by unfold F; ring
  rw [hroot, sub_zero] at hid
  rw [hid] at hf
  exact sub_pos.mp (pos_of_mul_pos_left hf (le_of_lt hfactor))

private lemma T_gt_x {d x r : ℝ} (hd : 3 ≤ d) (hx : 1 < x) (hr : x < r) :
    x < T d x r := by
  have hr' : 0 < r := by linarith
  have hx' : 0 < x := by linarith
  have h1 : 1/r < 1 := (div_lt_iff₀ hr').2 (by linarith)
  unfold T
  apply (lt_div_iff₀ (show 0 < d+1 by linarith)).2
  rw [div_eq_mul_one_div]
  linarith only [mul_pos (show 0 < d by linarith) (show 0 < x-1/r by linarith)]

private lemma ratio_step (n : ℕ) {x : ℝ} (hx : 1 < x) :
    P (n+2) x / P (n+1) x = T ((n : ℝ)+1) x (P (n+1) x / P n x) := by
  have h0 := (P_growth hx n).1.ne'
  have h1 := (P_growth hx (n+1)).1.ne'
  unfold T
  rw [div_div_eq_mul_div, P]
  field_simp [h0, h1]
  ring

private lemma bound_base {x : ℝ} (hx : 1 < x) : B 3 x < P 3 x / P 2 x := by
  let s := Real.sqrt (4*x^2-3)
  have hs := Real.sq_sqrt (show 0 ≤ 4*x^2-3 by nlinarith)
  change s^2 = _ at hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hx2 : 0 < x^2-1 := by nlinarith
  have hA : 0 < 12*x^3-8*x := by nlinarith [mul_pos (show 0 < x by linarith) hx2]
  have hC : 0 < 3*x^2-1 := by nlinarith
  have hb : (12*x^3-8*x)^2 - (2*(3*x^2-1)*s)^2 = 12*(x^2-1)^2 := by
    linear_combination -4*(3*x^2-1)^2 * hs
  have hlt : 2*(3*x^2-1)*s < 12*x^3-8*x := by
    have hsum : 0 < 12*x^3-8*x + 2*(3*x^2-1)*s := add_pos_of_pos_of_nonneg hA (by positivity)
    have hprod : 0 < (12*x^3-8*x-2*(3*x^2-1)*s)*(12*x^3-8*x+2*(3*x^2-1)*s) := by
      calc
        _ = (12*x^3-8*x)^2 - (2*(3*x^2-1)*s)^2 := by ring
        _ = 12*(x^2-1)^2 := hb
        _ > 0 := by positivity
    exact sub_pos.mp (pos_of_mul_pos_left hprod hsum.le)
  have hp2 : P 2 x = (3*x^2-1)/2 := by norm_num [P]; ring
  have hp3 : P 3 x = (5*x^3-3*x)/2 := by norm_num [P]; ring
  have hB : B 3 x = (x+2*s)/3 := by norm_num [B, s]
  rw [hp2, hp3, hB]
  apply (lt_div_iff₀ (by positivity : 0 < (3*x^2-1)/2)).2
  linarith only [hlt]

theorem ratio_bound (k : ℕ) {x : ℝ} (hx : 1 < x) :
    B ((k : ℝ)+3) x < P (k+3) x / P (k+2) x := by
  induction k with
  | zero => simpa using bound_base hx
  | succ k ih =>
    let d := (k : ℝ)+3
    have hd : 3 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hb := bound_above_x hd hx
    have hb0 : 0 < B d x := by linarith
    have hstep : B (d+1) x < T d x (B d x) := by
      apply bound_compare (by linarith : 3 ≤ d+1) hx (T_gt_x hd hx hb)
      obtain ⟨u, hu, hx', hb'⟩ := bound_param hd hx
      simpa only [← hx', ← hb'] using param_step d u hd hu
    have hmon : T d x (B d x) < T d x (P (k+3) x / P (k+2) x) := by
      unfold T
      apply div_lt_div_of_pos_right _ (by linarith)
      have hd' : 0 < d := by linarith
      have hh := div_lt_div_of_pos_left hd' hb0 ih
      linarith
    have hh := hstep.trans hmon
    rw [show (↑(k+1) : ℝ)+3 = d+1 by push_cast; dsimp [d]; ring]
    have hr := ratio_step (k+2) hx
    rw [show (↑(k+2) : ℝ)+1 = d by push_cast; dsimp [d]; ring] at hr
    exact hr ▸ hh

theorem legendre_quartic (n : ℕ) {x : ℝ} (hx : 1 < x) :
    0 < L ((n : ℝ)+1) (P (n+2) x) (P (n+1) x) (P n x) := by
  have hxx : 0 < x^2 - 1 := by nlinarith
  rcases n with _ | _ | k
  · have hid : L 1 (P 2 x) (P 1 x) (P 0 x) = (x^2-1)*(3*x^2+1)/4 := by
      norm_num [L,P]
      ring
    norm_num
    rw [hid]
    positivity
  · have hid : L 2 (P 3 x) (P 2 x) (P 1 x) =
        (x^2-1)*(105*(x^2-1)^3+168*(x^2-1)^2+84*(x^2-1)+16)/16 := by
      norm_num [L,P]
      ring
    norm_num
    rw [hid]
    positivity
  · let d := (k : ℝ)+3
    let r := P (k+3) x / P (k+2) x
    have hd : 3 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd1 : 0 < 2*d+1 := by linarith
    have hR : B d x < r := ratio_bound k hx
    have hB : 0 < B d x := (show 0 < x by linarith).trans (bound_above_x hd hx)
    have hdiff : 0 < r-B d x := sub_pos.mpr hR
    have ⟨h0, h1, h2⟩ : 0 < Q d x (B d x) ∧ 0 < Q1 d x (B d x) ∧ 0 < Q2 d x (B d x) := by
      obtain ⟨u, hu, hex, heb⟩ := bound_param hd hx
      convert param_quartic d u hd hu using 1 <;> rw [← hex, ← heb]
    have hid : Q d x r = Q d x (B d x) + Q1 d x (B d x)*(r-B d x)
        + Q2 d x (B d x)*(r-B d x)^2/2 +
        (2*d+1)*(d+1)^2*(r-B d x)^3*(r+3*B d x) := by
      unfold Q Q1 Q2
      ring
    have hrp : 0 < r := hB.trans hR
    have hqp : 0 < Q d x r := by rw [hid]; positivity
    have hp := (P_growth hx (k+2)).1
    have hd' : 0 < d+1 := by linarith
    have heq : (d+1)*P (k+4) x = (2*d+1)*x*P (k+3) x-d*P (k+2) x := by
      convert recP (k+2) x using 1 <;> simp only [d, Nat.cast_add, Nat.cast_ofNat] <;> ring
    have hid2 : Q d x r*(P (k+2) x)^4 =
        (d+1)^2 * L d (P (k+4) x) (P (k+3) x) (P (k+2) x) := by
      unfold Q L r
      field_simp [hp.ne']
      linear_combination -(2*d-1)*(P (k+2) x)^2 *
        ((2*d+1)*x*P (k+3) x-d*P (k+2) x+(d+1)*P (k+4) x) * (-heq)
    have hL : 0 < L d (P (k+4) x) (P (k+3) x) (P (k+2) x) := by
      have hpq : 0 < Q d x r*(P (k+2) x)^4 := by positivity
      rw [hid2] at hpq
      exact pos_of_mul_pos_right hpq (by positivity)
    convert hL using 2
    push_cast
    dsimp [d]
    ring

#print axioms legendre_quartic

end

end DuongHan
