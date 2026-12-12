module

public import EvoMoranAsymptotics.AncestralLabels
public import EvoMoranAsymptotics.Escape

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

def Gamma (q a : ℝ) : ℝ := (q*a-1) / (1-q/a)

lemma gamma_lower {q a : ℝ} (hq : 1 < q) (ha : q < a) : q ≤ Gamma q a := by
  have hp := zero_lt_one.trans hq
  have ap := hp.trans ha
  have b := sub_pos.mpr ((div_lt_one ap).mpr ha)
  rw [Gamma,le_div_iff₀ b]
  have z : 1-q/a ≤ a-q := by
    rw [← div_self ap.ne',← sub_div]
    exact div_le_self (sub_nonneg.mpr ha.le) (hq.trans ha).le
  linarith [mul_le_mul_of_nonneg_left z hp.le,mul_self_lt_mul_self zero_le_one hq]

namespace Path

def out (G : Graph n) (q : ℝ) (t : Fin n → ℝ) (v u : Fin n) :=
  if q * t u < t v then conduct G v u * (1 - q * t u / t v) else 0

def stretch (q : ℝ) (t : Fin n → ℝ) (v u : Fin n) :=
  if q * t u < t v ∧ 0 < t u then Gamma q (t v / t u) else q

def cost (G : Graph n) (t : Fin n → ℝ) (v u : Fin n) :=
  deg G v / deg G u * max 1 (t u)

variable {q : ℝ} {t : Fin n → ℝ}

lemma edge_bounds (G : Graph n) (hq : 1 < q) (ht : 0 ≤ t) (v u : Fin n) :
    0 ≤ out G q t v u ∧ out G q t v u ≤ conduct G v u := by
  unfold out
  split
  next e =>
    have nn := mul_nonneg (zero_lt_one.trans hq).le (show 0 ≤ t u from ht u)
    have hp := nn.trans_lt e
    have d := conduct_nonneg G v u
    exact ⟨mul_nonneg d (sub_nonneg.mpr ((div_le_one hp).mpr e.le)),
      mul_le_of_le_one_right d (sub_le_self _ (div_nonneg nn hp.le))⟩
  · exact ⟨le_rfl,conduct_nonneg _ _ _⟩

lemma stretch_ge (hq : 1 < q) (t : Fin n → ℝ) (v u : Fin n) : q ≤ stretch q t v u := by
  unfold stretch
  split
  next e => exact gamma_lower hq ((lt_div_iff₀ e.2).mpr e.1)
  · exact le_rfl

lemma edge_inflow (G : Graph n) (hq : 1 < q) (t : Fin n → ℝ) (v u : Fin n) (hv : 0 < t v) :
    conduct G v u * (1 - q*t u/t v) + out G q t u v * stretch q t u v ≤ out G q t v u := by
  have a : 0 ≤ out G q t v u := by
    unfold out
    split
    next e => exact mul_nonneg (conduct_nonneg _ _ _) (sub_nonneg.mpr ((div_le_one hv).mpr e.le))
    · exact le_rfl
  by_cases e : q*t v < t u
  · have d : 0 < t u := (mul_pos (zero_lt_one.trans hq) hv).trans e
    have den : 0 < 1 - q*t v/t u := sub_pos.mpr ((div_lt_one d).mpr e)
    have eq : q/(t u/t v) = q*t v/t u := by rw [div_div_eq_mul_div]
    apply le_trans _ a
    rw [out,ite_eq_left e,stretch,ite_eq_left ⟨e,hv⟩,Gamma,eq,conduct_symm G u v,← mul_div_assoc q,
      mul_assoc (conduct _ _ _),mul_div_cancel₀ _ den.ne']
    linarith only
  rw [out,ite_eq_right e,zero_mul,add_zero]
  by_cases b : q*t u < t v
  · rw [out,ite_eq_left b]
  · exact (mul_nonpos_of_nonneg_of_nonpos (conduct_nonneg G v u)
      (sub_nonpos.mpr ((one_le_div hv).mpr (not_lt.mp b)))).trans a

lemma drift_flow (h : Valid G) {v : Fin n} (hv : 0 < t v)
    (ht : q * incoming G t v ≤ theta G v * t v) :
    0 ≤ ∑ u, conduct G v u * (1 - q*t u/t v) := by
  have e : ∑ u, conduct G v u * (1 - q*t u/t v) =
      (theta G v * t v - q * incoming G t v) / (deg G v * t v) := by
    unfold theta incoming
    rw [sum_mul,mul_sum,← sum_sub_distrib,div_eq_mul_inv _ (deg G v * _),sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [conduct_symm,conduct, ← div_eq_mul_inv]
    field_simp [h.deg_pos v]
  rw [e]
  exact div_nonneg (sub_nonneg.mpr ht) (mul_pos (h.deg_pos v) hv).le

lemma inflow_pos (h : Valid G) (hq : 1 < q) {v : Fin n} (hv : 0 < t v)
    (ht : q * incoming G t v ≤ theta G v * t v) :
    ∑ u, out G q t u v * stretch q t u v ≤ ∑ u, out G q t v u := by
  have a := sum_le_sum (s := univ) (fun u _ => edge_inflow G hq t v u hv)
  rw [sum_add_distrib] at a
  exact (le_add_of_nonneg_left (drift_flow h hv ht)).trans a

end Path

end EvoMoranAsymptotics
