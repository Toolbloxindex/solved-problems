module

public import EvoMoranAsymptotics.CutSpeed

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
variable {a K : ℝ}

def GoodCuts (G : Graph n) (K : ℝ) : Prop :=
  ∀ S, Interior S → 1 + min (phi G S) (phi G Sᶜ) ≤ K * capacity G S

lemma derivative_lower (h : Valid G) (ha : 1 ≤ a) (hc : GoodCuts G K)
    (hs : Interior S) : 1 ≤ a * K * derivative G a S * capacity G S := by
  let m := min (phi G S) (phi G Sᶜ)
  have nn : 0 ≤ m := le_min (phi_nonneg h S) (phi_nonneg h _)
  have ha' := zero_lt_one.trans_le ha
  have b : a + m ≤ a * K * capacity G S := by
    have d := mul_le_mul_of_nonneg_left (hc S hs) ha'.le
    change a * (1 + m) ≤ _ at d
    linarith [mul_le_mul_of_nonneg_right ha nn]
  have z : 1 / (a + m) ≤ derivative G a S := by
    unfold m derivative
    rcases le_total (phi G S) (phi G Sᶜ) with e|e
    · rw [min_eq_left e]
      exact le_add_of_nonneg_right (one_div_pos.mpr
        (add_pos_of_pos_of_nonneg ha' (phi_nonneg h _))).le
    · rw [min_eq_right e]
      exact le_add_of_nonneg_left (one_div_pos.mpr
        (add_pos_of_pos_of_nonneg ha' (phi_nonneg h _))).le
  have p := add_pos_of_pos_of_nonneg ha' nn
  have d := mul_le_mul b z (one_div_pos.mpr p).le (p.le.trans b)
  rw [mul_one_div_cancel p.ne'] at d
  linarith only [d]

lemma logScore_range (h : Valid G) (ha : 0 < a) (S : State n) :
    let l := log (1 + phi G univ / a)
    (-l) ≤ logScore G a S ∧ logScore G a S ≤ l := by
  have e : log (1 + phi G univ / a) = log (a + phi G univ) - log a := by
    rw [← log_div (add_pos_of_pos_of_nonneg ha (phi_nonneg h univ)).ne' ha.ne',
      add_div,div_self ha.ne']
  have p (T : State n) : log a ≤ log (a + phi G T) ∧ log (a + phi G T) ≤ log (a + phi G univ) :=
    ⟨log_le_log ha (le_add_of_nonneg_right (phi_nonneg h T)),
    log_le_log (add_pos_of_pos_of_nonneg ha (phi_nonneg h T))
      (by linarith [phi_compl G T,phi_nonneg h Tᶜ])⟩
  dsimp only [logScore]
  constructor <;> linarith [p S,p Sᶜ]

lemma total_upper (hr : 1 ≤ r) (S : State n) : total r S ≤ r * n := by
  have e : (S.card : ℝ) ≤ n := by exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S)
  unfold total
  linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hr)]

theorem absorption_cut_bound (h : Valid G) (hr : 1 < r) (ha : 1 ≤ a) (hz : 0 < speed r a)
    (hk : 0 < K) (hc : GoodCuts G K) (S : State n) :
    absorption G r S ≤ 2 * a * K * r * n / speed r a * log (1 + phi G univ / a) := by
  let l := log (1 + phi G univ / a)
  let c := a * K * (r * n) / speed r a
  let f := fun T => c * (l - logScore G a T)
  have hp := zero_lt_one.trans hr
  have ap := zero_lt_one.trans_le ha
  have np := h.npos
  have cp : 0 ≤ c := by unfold c; positivity
  have nn (T) : 0 ≤ f T :=
    mul_nonneg cp (sub_nonneg.mpr (logScore_range h ap T).2)
  have bound : absorption G r ≤ f := by
    obtain ⟨x,y,z⟩ := absorption_spec h hp
    apply compare h hp (x.le.trans (nn _)) (y.le.trans (nn _))
    intro T ht _
    have eq := (equation_iff h hp T _ _).mp (z T ht)
    simp only [Pi.one_apply,mul_one] at eq
    have id : gen G r T f = -(c * gen G r T (logScore G a)) := by
      unfold f
      rw [gen_mul]
      have d : gen G r T (fun U => l - logScore G a U) =
          gen G r T ((fun _ => l) - logScore G a) := rfl
      rw [d,gen_sub]
      simp [gen]
    rw [id,neg_eq_iff_eq_neg.mp eq,neg_le_neg_iff]
    apply (total_upper hr.le T).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (logScore_gen h ap hp T) cp)
    have d := mul_le_mul_of_nonneg_left (derivative_lower h ha hc ht) (mul_nonneg hp.le np.le)
    unfold c
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right d hz.le]
  have e := (bound S).trans (mul_le_mul_of_nonneg_left
    (show l - logScore G a S ≤ 2 * l by
      have u : -l ≤ logScore G a S := (logScore_range h ap S).1
      linarith) cp)
  apply e.trans
  unfold c l
  exact le_of_eq (by ring)

end EvoMoranAsymptotics
