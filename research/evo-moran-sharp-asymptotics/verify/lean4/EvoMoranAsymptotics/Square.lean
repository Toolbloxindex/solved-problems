module

public import EvoMoranAsymptotics.Sensitivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real

/-- Scalar form of the optimization in the ancestry estimate. -/
def lossConstant (I a b : ℝ) := 156 * I + 4 * b / a

lemma square_bound {N l Y J I a b : ℝ} (hi : 0 < I) (ha : 0 < a) (hb : 0 ≤ b)
    (hl : 1 ≤ l) (hy : l/2 ≤ Y) (hz : Y ≤ 2*l) (hj : a ≤ J) (he : I ≤ J + b/l)
    (hn : 4*J*(N-39*l) ≤ Y^2) :
    4*I*N ≤ (Y + lossConstant I a b)^2 := by
  let d := N-39*l
  have lp := zero_lt_one.trans_le hl
  have yb : Y^2 ≤ 4*l^2 := by nlinarith
  have c : d ≤ l^2/a := by
    rcases le_or_gt d 0 with e|e
    · exact e.trans (by positivity)
    rw [le_div_iff₀ ha]
    unfold d at e ⊢
    linarith only [hn,yb,mul_le_mul_of_nonneg_right hj e.le]
  have z : 4 * I * d ≤ Y^2 + 4 * b / a * l := by
    rcases le_or_gt d 0 with e|e
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) e).trans (by positivity)
    have h := mul_le_mul_of_nonneg_left c (div_nonneg hb lp.le)
    rw [show b/l * (l^2/a) = b/a*l by field_simp] at h
    change 4*J*d ≤ Y^2 at hn
    rw [show 4*b/a*l = 4*(b/a*l) by ring]
    linarith only [hn,h,mul_le_mul_of_nonneg_right he e.le]
  have pos : 0 ≤ lossConstant I a b := by unfold lossConstant; positivity
  have bd := mul_le_mul_of_nonneg_right hy pos
  unfold d at z
  have q := sq_nonneg (lossConstant I a b)
  rw [add_sq]
  have id : lossConstant I a b * l = 156 * I * l + 4 * b / a * l := by
    rw [lossConstant,add_mul]
  linarith only [z,bd,q,id]

lemma length_bound {k N M C J : ℝ} (hj : 0 < J) (hk : 0 ≤ k)
    (hm : 0 < M) (hc : 1 ≤ C) (hl : 1 ≤ log M) (hcl : log C ≤ log M)
    (hn : N - 36*log M ≤ (k+1) * log (C*M/(k+1)) - k^2*J) :
    4*J*(N-39*log M) ≤ (log M - log (log M) + log C)^2 := by
  let l := log M
  let Y := l - log l + log C
  have lp : 0 < l := zero_lt_one.trans_le hl
  have cp := zero_lt_one.trans_le hc
  have z : Y ≤ 2*l := by
    unfold Y l
    linarith [log_nonneg hl]
  have a := log_le_sub_one_of_pos (div_pos lp (by positivity : 0 < k+1))
  rw [log_div lp.ne' (by positivity)] at a
  have b := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ k+1)
  rw [sub_mul (l / _),div_mul_cancel₀ _ (by positivity)] at b
  rw [log_div (by positivity) (by positivity),log_mul cp.ne' hm.ne'] at hn
  have e : N-39*l ≤ k*Y - k^2*J := by
    unfold Y at *
    unfold l at *
    linarith only [z,b,hn,hk]
  change 4*J*(N-39*l) ≤ Y^2
  linarith only [mul_le_mul_of_nonneg_left e hj.le,sq_nonneg (Y-2*k*J)]

lemma log_half (x : ℝ) (hx : 0 < x) : log x ≤ x / 2 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < x/2)
  rw [log_div hx.ne' (by norm_num)] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def sharpFactor (I a b C : ℝ) :=
  ((2 + lossConstant I a b)/(2 * √I)) * C * exp (lossConstant I a b)

lemma sharp_factor_pos {I a b C : ℝ} (hi : 0 < I) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < C) :
    0 < sharpFactor I a b C := by unfold sharpFactor lossConstant; positivity

theorem scalar_lower {N M C J I a b : ℝ} (hi : 0 < I) (ha : 0 < a) (hb : 0 ≤ b)
    (hn : 0 ≤ N) (hm : 0 < M) (hc : 1 ≤ C) (hl : 1 ≤ log M) (hcl : log C ≤ log M)
    (hj : a ≤ J) (he : I ≤ J + b / log M)
    (h : 4*J*(N-39*log M) ≤ (log M - log (log M) + log C)^2) :
    √N * exp (2 * √(I*N)) ≤ sharpFactor I a b C * M := by
  let l := log M
  let Y := l - log l + log C
  let D := lossConstant I a b
  have dp : 0 ≤ D := by unfold D lossConstant; positivity
  have cp := zero_lt_one.trans_le hc
  have lp : 0 < l := zero_lt_one.trans_le hl
  have yl : l/2 ≤ Y := by unfold Y; linarith [log_half l lp,log_nonneg hc]
  have yu : Y ≤ 2*l := by
    unfold Y l
    linarith [log_nonneg hl]
  have z := square_bound hi ha hb hl yl yu hj he h
  have x : 2 * √(I*N) ≤ Y+D := by
    have s := sq_sqrt (mul_nonneg hi.le hn)
    change 4*I*N ≤ (Y+D)^2 at z
    nlinarith
  have e : exp (2 * √(I*N)) ≤ M/l*C*exp D := by
    apply (exp_le_exp.mpr x).trans
    unfold Y
    rw [exp_add,exp_add,exp_sub,exp_log cp,exp_log lp]
    unfold l
    rw [exp_log hm]
  have u : √N ≤ (2+D)/(2 * √I)*l := by
    rw [sqrt_mul hi.le] at x
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    change 1 ≤ l at hl
    linarith only [x,yu,mul_le_mul_of_nonneg_left hl dp]
  apply (mul_le_mul u e (exp_pos _).le (by positivity)).trans
  change _ ≤ (2+D)/(2 * √I)*C*exp D*M
  rw [show M/l*C*exp D = M*C*exp D/l by ring]
  exact le_of_eq (by field_simp)

end EvoMoranAsymptotics
