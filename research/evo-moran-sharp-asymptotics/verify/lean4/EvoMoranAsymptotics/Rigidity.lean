module

public import EvoMoranAsymptotics.RigidityGap
public import EvoMoranAsymptotics.Excess

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real Filter
namespace Rigidity
variable {R d η : ℝ}

lemma sq_top : Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma cost_bound {C B x y z : ℝ} (hc : C ≤ exp y) (hx : 0 ≤ x) (hb : x ≤ exp z)
    (hy : y+z ≤ B) : C*x ≤ exp B :=
  (mul_le_mul hc hb hx (exp_pos y).le).trans (by rw [← exp_add]; exact exp_le_exp.mpr hy)

lemma contradiction (c : Choice r R d η) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, Valid G →
      n * rho G r ≤ exp ((2*√(I r)+d)*√(log n)) → n * rho G R ≤ exp (d*log n) → False := by
  have hd := c.dp
  have ip := I_pos c.fit
  have rp := zero_lt_one.trans c.fit
  have Rp := rp.trans c.lt
  filter_upwards [sq_top.eventually (payable (η := η) hd c.ep),sq_top.eventually (ceiling c.ep'),
    sq_top.eventually (headroom hd (coeff r d)),sq_top.eventually (eventually_ge_atTop 1),
    sq_top.eventually (headroom hd (factorCost r)),sq_top.eventually (headroom hd (factorCost R)),
    sq_top.eventually (headroom hd 32),sq_top.eventually (headroom hd R),
    sq_top.eventually (headroom hd (goal r c.p)),sq_top.eventually (headroom hd (goal R c.P))]
      with n pay jbound big y1 fr fR a b gr gR
  intro G h mr mR
  let y := √(log n)
  change 1 ≤ y at y1
  have yp := zero_lt_one.trans_le y1
  have np := h.npos
  have s : y^2 = log n := sq_sqrt (log_nonneg (by
    exact_mod_cast (show 1 ≤ n by have := h.size; omega)))
  let J := ⌈η*y⌉₊
  let A := exp (coeff r d * y)
  let H := exp (2*d*y^2)
  let U := exp ((2*√(I r)+2*d)*y)
  have ap : 0 < A := exp_pos _
  have u1 : 1 ≤ U := one_le_exp_iff.mpr (by positivity)
  have eu : A = U * exp (d*y) := by
    unfold A U coeff
    rw [← exp_add]
    congr 1
    ring
  have aa : A ≤ H := exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right (show coeff r d ≤ d*y from big.1) yp.le,
      mul_nonneg hd.le (sq_nonneg y)])
  have es : d*y ≤ d*y^2 := mul_le_mul_of_nonneg_left (by nlinarith) hd.le
  have eh : d*y ≤ 2*d*y^2 := by linarith [mul_nonneg hd.le (sq_nonneg y)]
  have uh : U ≤ H/2 := by
    have e : 2 ≤ exp (d*y) := le_trans (by norm_num : (2:ℝ) ≤ 32) a.2
    rw [eu] at aa
    linarith only [aa,mul_le_mul_of_nonneg_left e (zero_le_one.trans u1)]
  have hh : 32 ≤ H := a.2.trans (exp_le_exp.mpr eh)
  have rh : R ≤ H := b.2.trans (exp_le_exp.mpr eh)
  have hlog : log H = 2*d*y^2 := log_exp _
  have hn : H^36 ≤ n := by
    rw [← log_le_log_iff (by unfold H; positivity) np,log_pow,hlog,← s]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right c.small.le (sq_nonneg y),
      mul_nonneg hd.le (sq_nonneg y)]
  have z : factorCost r * (n * rho G r) ≤ U :=
    cost_bound fr.2 (mul_pos np (rho_pos h rp)).le mr (by unfold y; linarith)
  have w : factorCost R * (n * rho G R) ≤ H :=
    cost_bound fR.2 (mul_pos np (rho_pos h Rp)).le mR (by rw [← s,sqrt_sq yp.le]; linarith)
  have hb : (1/c.ε + J) * (U+U+2/H^3*A) < c.ε/2*A :=
    pay U A H J u1 (by linarith) eu aa jbound.2 (Nat.cast_nonneg _)
  obtain ⟨i,hi⟩ := c.toSettings.order h ap hh rh (gr.1.trans (eh.trans_eq hlog.symm))
    (gR.1.trans (eh.trans_eq hlog.symm)) uh z w hn hb
  have alog : log A = coeff r d*y := log_exp _
  rw [hlog,alog,← s] at hi
  exact impossible c yp big.1 (Nat.cast_nonneg i) jbound.1 jbound.2 hi

end Rigidity

/-- Uniform two-fitness dichotomy of Section 7.5. -/
theorem two_fitness_rigidity {R : ℝ} (hr : 1 < r) (hR : r < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, G.Connected →
      exp ((2*√(I r)+δ)*√(log n)) ≤ n*rho G r ∨ (n:ℝ)^δ ≤ n*rho G R := by
  obtain ⟨d,η,⟨c⟩⟩ := Rigidity.choice hr hR
  refine ⟨d,c.dp,?_⟩
  filter_upwards [Rigidity.contradiction c,eventually_ge_atTop (2:ℕ)] with n f hn
  intro G hg
  have h : Valid G := ⟨hn,hg⟩
  rw [rpow_def_of_pos h.npos,mul_comm (log _)]
  by_contra! e
  exact f G h e.1.le e.2.le

theorem optimal_forces_polynomial {R : ℝ} (hr : 1 < r) (hR : r < R)
    (F : ∀ n, Graph n) (hc : ∀ᶠ n in atTop, (F n).Connected)
    (ho : Tendsto (fun n : ℕ => log (n * rho (F n) r) / √(log n)) atTop (nhds (2*√(I r)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^δ ≤ n * rho (F n) R := by
  obtain ⟨d,hd,z⟩ := two_fitness_rigidity hr hR
  refine ⟨d,hd,?_⟩
  filter_upwards [hc,z,ho.eventually (gt_mem_nhds (lt_add_of_pos_right (2*√(I r)) hd)),
    eventually_ge_atTop (2:ℕ)] with n hg w a hn
  apply (w _ hg).resolve_left
  have h : Valid (F n) := ⟨hn,hg⟩
  have yp := sqrt_pos_of_pos (log_pos (show (1:ℝ) < n by exact_mod_cast
    (show 1 < n from hn)))
  exact not_le.mpr ((log_lt_iff_lt_exp (mul_pos h.npos (rho_pos h (zero_lt_one.trans hr)))).mp
    ((div_lt_iff₀ yp).mp a))

end EvoMoranAsymptotics
