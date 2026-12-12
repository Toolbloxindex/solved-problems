module

public import EvoMoranAsymptotics.DualFlow

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Rigidity
variable {t u : Fin n → ℝ} {a b p P ε : ℝ}

def blend (t u : Fin n → ℝ) (a b : ℝ) (v w : Fin n) :=
  if 0 < t v then a * (t w / t v) + b * (u w / u v) else 1

structure Blend (G : Graph n) (t u : Fin n → ℝ) (a b p P ε : ℝ) : Prop where
  valid : Valid G
  first : 1 < a
  snd : 0 ≤ b
  fp : 0 < p
  sp : 0 < P
  slack : ε ≤ 1 - a/p - b/P
  tn : 0 ≤ t
  un : 0 ≤ u
  both : ∀ v, 0 < t v → 0 < u v
  ht : ∀ v, 0 < t v → p * incoming G t v ≤ theta G v * t v
  hu : ∀ v, 0 < t v → P * incoming G u v ≤ theta G v * u v

lemma two_ratios {x y : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y) :
    (a+b)^2 ≤ (a*x + b*y)*(a*x⁻¹ + b*y⁻¹) ∧ 2 ≤ a*x + b*y + (a*x⁻¹ + b*y⁻¹) := by
  have ap := zero_lt_one.trans ha
  have z : 2 ≤ x+x⁻¹ := by field_simp; linarith [sq_nonneg (x-1)]
  constructor
  · field_simp
    linarith only [mul_nonneg (mul_nonneg ap.le hb) (sq_nonneg (x-y))]
  · have c := mul_le_mul_of_nonneg_left z ap.le
    linarith [mul_nonneg hb hy.le,mul_nonneg hb (inv_pos.mpr hy).le]

namespace Blend
variable (d : Blend G t u a b p P ε)
include d

lemma dec (v w : Fin n) (e : blend t u a b v w < 1) : a * t w < t v ∧ t w < t v := by
  unfold blend at e
  split at e
  next hv =>
    have x : a * t w < t v := by
      rw [← div_lt_one hv,mul_div_assoc]
      exact lt_of_le_of_lt (le_add_of_nonneg_right
        (mul_nonneg d.snd (div_nonneg (d.un _) (d.un _)))) e
    exact ⟨x,(le_mul_of_one_le_left (show 0 ≤ t w from d.tn w) d.first.le).trans_lt x⟩
  next => exact (lt_irrefl _ e).elim

lemma ratio (v w : Fin n) (e : blend t u a b v w < 1) (hw : 0 < t w) :
    (a+b)^2 ≤ blend t u a b w v * blend t u a b v w ∧
      2 ≤ blend t u a b v w + blend t u a b w v := by
  have hv := hw.trans (d.dec v w e).2
  have z := two_ratios d.first d.snd (div_pos hw hv) (div_pos (d.both w hw) (d.both v hv))
  rw [inv_div,inv_div,mul_comm (a * (t w / t v) + _)] at z
  simpa only [blend,ite_eq_left hv,ite_eq_left hw] using z

lemma budget (v : Fin n) (hv : 0 < t v) : ε * (theta G v / deg G v) ≤
    ∑ w, conduct G v w * (1-blend t u a b v w) := by
  have s := d.valid
  have vp := d.both v hv
  have c := Path.drift_flow s hv (d.ht v hv)
  have f := Path.drift_flow s vp (d.hu v hv)
  have e : 0 ≤ theta G v / deg G v :=
    div_nonneg (theta_nonneg G v) (s.deg_pos v).le
  have ap := zero_lt_one.trans d.first
  have pp := d.fp
  have qp := d.sp
  apply (mul_le_mul_of_nonneg_right d.slack e).trans
  apply le_trans (b := (1-a/p-b/P)*(theta G v / deg G v) +
      a/p * (∑ w, conduct G v w * (1-p*t w/t v)) +
      b/P * (∑ w, conduct G v w * (1-P*u w/u v)))
  · exact (le_add_of_nonneg_right (mul_nonneg (by positivity) c)).trans
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg d.snd qp.le) f))
  rw [← Path.sum_conduct,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun w _ => le_of_eq ?_
  rw [conduct_symm G w v,blend,ite_eq_left hv]
  field_simp
  ring

def rule (d : Blend G t u a b p P ε) : Rule G t ε where
  s := blend t u a b
  nn := fun v w => by
    unfold blend
    split
    · exact add_nonneg (mul_nonneg (zero_lt_one.trans d.first).le (div_nonneg (d.tn _) (d.tn _)))
        (mul_nonneg d.snd (div_nonneg (d.un _) (d.un _)))
    · exact zero_le_one
  dec := fun v w e => (d.dec v w e).2
  sym := fun v w e hw => (d.ratio v w e hw).2
  budget := d.budget

lemma premium_bound (v w) (e : 0 < d.rule.flow.b v w) (hw : 0 < t w) :
    profile (a+b) 0 ≤ log (d.rule.flow.g v w) := by
  have g : blend t u a b v w < 1 := d.rule.forward v w e
  have hv := hw.trans (d.dec v w g).2
  have z : 0 < blend t u a b v w := by
    rw [blend,ite_eq_left hv]
    exact add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans d.first) (div_pos hw hv))
      (mul_nonneg d.snd (div_nonneg (d.un _) (d.un _)))
  change _ ≤ log (factor t (blend t u a b) v w)
  rw [factor,ite_eq_left ⟨g,hw⟩]
  exact gamma_log (d.first.trans_le (le_add_of_nonneg_right d.snd)) z g (d.ratio v w g hw).1

omit d in
lemma pure (d : Blend G t u a 0 p P ε) (v w) (e : 0 < d.rule.flow.b v w) (hw : 0 < t w) :
    a < t v / t w ∧ d.rule.flow.g v w = Gamma a (t v / t w) := by
  have g : blend t u a 0 v w < 1 := d.rule.forward v w e
  have hv := hw.trans (d.dec v w g).2
  refine ⟨(lt_div_iff₀ hw).mpr (d.dec v w g).1,?_⟩
  change factor t (blend t u a 0) v w = _
  rw [factor,ite_eq_left ⟨g,hw⟩,Gamma,div_div_eq_mul_div]
  simp [blend,hv,hw,mul_div_assoc]

end Blend
end Rigidity

end EvoMoranAsymptotics
