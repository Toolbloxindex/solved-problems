module

public import EvoMoranAsymptotics.Coverage

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real

lemma gen_mul (G : Graph n) (r : ℝ) (S : State n) (c : ℝ) (f : State n → ℝ) :
    gen G r S (fun T => c * f T) = c * gen G r S f := by
  simp only [gen, mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring

theorem coverage_pointwise (h : Valid G) (hr : 1 < r) {U : State n} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ u ∈ U, theta G u ≤ t) (S : State n) :
    entropy G r U S ≤ (r * t / n) * jointTime G r S := by
  have hp := zero_lt_one.trans hr
  refine compare h hp (f := entropy G r U) (g := fun T => (r * t / n) * jointTime G r T)
    ?_ ?_ ?_ S
  · simp [entropy,(fixation_spec h hp).1,(joint_spec h hp).1]
  · simp [entropy,missing, show U \ univ = ∅ by ext; simp, (fixation_spec h hp).2.1,(joint_spec h hp).2.1]
  · intro T hT _
    have a := (equation_iff h hp T _ _).mp ((joint_spec h hp).2.2 T hT)
    rw [gen_mul, neg_eq_iff_eq_neg.mp a]
    apply le_trans _ (entropy_gen h hr ht hu hT)
    have b : (n : ℝ) ≤ total r T := le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr hr.le) (Nat.cast_nonneg _))
    have c := mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg hp.le ht)
      (show 0 ≤ fixationProb G r T from fix_nonneg h hp T))
    rw [div_mul_eq_mul_div, div_le_iff₀ h.npos]
    linarith only [c]

lemma missing_singleton (U : State n) (v : Fin n) : (U.card : ℝ) ≤ missing U {v} + 1 := by
  unfold missing
  rw [sdiff_singleton_eq_erase]
  by_cases hv : v ∈ U
  · rw [card_erase_of_mem hv]
    exact_mod_cast (show U.card ≤ U.card - 1 + 1 by omega)
  · rw [erase_eq_of_notMem hv]
    linarith

theorem coverage_bound (h : Valid G) (hr : 1 < r) {U : State n} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ u ∈ U, theta G u ≤ t) (hc : n ≤ 2 * U.card) :
    log ((n : ℝ) / 2 * rho G r) ≤ r * t / n * fixTime G r := by
  have hp := zero_lt_one.trans hr
  have hq := rho_pos h hp
  have hn := h.npos
  let L := log ((n : ℝ) / 2 * rho G r)
  have bd (v : Fin n) :
      (1 + L) * fixationProb G r {v} - rho G r ≤ r * t / n * jointTime G r {v} := by
    have a : (n : ℝ) / 2 ≤ missing U {v} + 1 := by
      have hh : (n : ℝ) ≤ 2 * U.card := by exact_mod_cast hc
      linarith [missing_singleton U v]
    have b := lt_of_lt_of_le (by positivity : 0 < (n : ℝ) / 2) a
    have z := entropy_tangent hq (show 0 ≤ fixationProb G r {v} from fix_nonneg h hp _)
      (show 0 < (n : ℝ) / 2 by positivity) b
    refine le_trans (sub_le_sub le_rfl ?_) (z.trans (coverage_pointwise h hr ht hu _))
    exact (div_le_iff₀ b).mpr (by rw [mul_comm (rho G r)]; exact mul_le_mul_of_nonneg_right a hq.le)
  have sum := sum_le_sum (s := univ) (fun v _ => bd v)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← scale_rho h, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul,← scale_mean h,← fixTime_mean h hp] at sum
  apply le_of_mul_le_mul_left _ (mul_pos hn hq)
  change n * rho G r * L ≤ _
  linarith only [sum]

lemma speed_log (h : Valid G) (hr : 1 < r) {c : ℝ} (hc : 0 < c)
    (hq : c ≤ rho G r) (hn : 4 ≤ n * c ^ 2) :
    log n / 2 ≤ r * (slowConstant r * extinction G r ^ 2) / n * fixTime G r := by
  obtain ⟨U,hu,hv⟩ := slow_vertices h hr
  have np := h.npos
  have rp := hc.trans_le hq
  have hr' := zero_lt_one.trans hr
  have a : (n : ℝ) ≤ (n / 2 * rho G r) ^ 2 := by
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hq 2) np.le
    linarith only [mul_le_mul_of_nonneg_left (hn.trans b) np.le]
  have z := log_le_log np a
  rw [log_pow] at z
  apply le_trans _ (coverage_bound h hr (by unfold slowConstant; positivity) hv hu)
  norm_num at z
  linarith

/-- Uniform in the graph and in the extinction probability. The hypotheses on c
are satisfied eventually along any family with fixation bounded below by c. -/
theorem amplifier_lower (h : Valid G) (hr : 1 < r) {c : ℝ} (hc : 0 < c)
    (hq : c ≤ rho G r) (hn : 4 ≤ n * c ^ 2) :
    let scale := (n : ℝ) * log n / extinction G r ^ 2
    (1 / (2 * r * slowConstant r)) * scale ≤ fixTime G r ∧
    (c / (2 * r * slowConstant r)) * scale ≤ absTime G r := by
  have hr' := zero_lt_one.trans hr
  have he := extinction_pos h hr'
  have np := h.npos
  have hs : 0 < slowConstant r := by unfold slowConstant; positivity
  have z := speed_log h hr hc hq hn
  have l : 1 / (2 * r * slowConstant r) * (n * log n / extinction G r ^ 2) ≤ fixTime G r := by
    field_simp at z ⊢
    linarith only [z]
  have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by have := h.size; omega)
  have ln := log_nonneg n1
  have fp : 0 ≤ fixTime G r := le_trans (by positivity) l
  refine ⟨l,le_trans ?_ (time_comparison h hr')⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hq fp)
  convert mul_le_mul_of_nonneg_left l hc.le using 1
  ring

end EvoMoranAsymptotics
