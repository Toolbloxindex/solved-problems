module

public import EvoMoranAsymptotics.Cut
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

lemma score_nonneg (h : Valid G) {t : Fin n → ℝ} (ht : ∀ v, 0 ≤ t v) (S : State n) :
    0 ≤ score G t S := sum_nonneg fun v _ => div_nonneg (ht _) (h.deg_pos v).le

theorem upper_drift_test (h : Valid G) (hr : 1 ≤ r) {Z : State n} (hz : Z.Nonempty)
    {t : Fin n → ℝ} (ht : ∀ v, 0 ≤ t v) (hw : ∀ z ∈ Z, 1 ≤ t z / deg G z)
    (hb : ∀ v ∉ Z, 0 ≤ balance G r t v) :
    (∀ S, fixationProb G r S ≤ score G t S) ∧
    (∀ v, fixationProb G r {v} ≤ t v / deg G v) ∧
    n * rho G r ≤ ∑ v, t v / deg G v := by
  have hr' := zero_lt_one.trans_le hr
  have hit {A : State n} {v : Fin n} (hv : v ∈ A) (hvz : v ∈ Z) : 1 ≤ score G t A :=
    (hw _ hvz).trans (single_le_sum (f := weight G t)
      (fun i _ => div_nonneg (ht _) (h.deg_pos i).le) hv)
  have bd : fixationProb G r ≤ score G t := by
    apply compare h hr'
    · exact (fixation_spec h hr').1.le.trans (score_nonneg h ht _)
    · obtain ⟨z,hz'⟩ := hz
      exact (fixation_spec h hr').2.1.le.trans (hit (mem_univ _) hz')
    · intro A ha hyp
      rw [fix_gen h hr' ha, score_gen, ← neg_nonneg, cut_identity]
      refine add_nonneg (sum_nonneg fun v hv => hb v fun hvz => ?_)
        (mul_nonneg (sub_nonneg.mpr hr) (sum_nonneg fun v _ => sum_nonneg fun u _ =>
          mul_nonneg (conduct_nonneg _ _ _) (ht _)))
      exact hyp.not_ge ((fix_le_one h hr' A).trans (hit hv hvz))
  have one (v : Fin n) : fixationProb G r {v} ≤ t v / deg G v := by
    simpa [score, weight] using bd {v}
  rw [scale_rho h]
  exact ⟨bd,one,sum_le_sum fun v _ => one v⟩

def phi (G : Graph n) := score G (fun _ => 1)

lemma recip_unit (h : Valid G) (v : Fin n) : 1 / deg G v ≤ 1 :=
  (div_le_iff₀ (h.deg_pos v)).mpr (by simpa using h.deg_one v)

lemma exp_chord (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (x * a) ≤ x * Real.exp a + (1 - x) := by
  simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ 0)
    hx (sub_nonneg.mpr hx') (show x + (1 - x) = 1 by ring)

lemma chord_lo (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1 - 1 / r) * x ≤ 1 - Real.exp (-x * Real.log r) := by
  have e := exp_chord (-Real.log r) hx hx'
  rw [mul_neg, Real.exp_neg (Real.log r), Real.exp_log hr] at e
  rw [neg_mul, one_div]
  linarith

lemma exp_edge (h : Valid G) (hr : 0 < r) (S : State n) {v u : Fin n} (hv : v ∈ S)
    (hu : u ∉ S) :
    let f := fun T => 1 - Real.exp (-phi G T * Real.log r)
    0 ≤ arrow G v u * (r * (f (insert u S) - f S)) + arrow G u v * (f (S.erase v) - f S) := by
  let a := Real.log r
  let E := Real.exp (-phi G S * a)
  have ep : 0 ≤ E := (Real.exp_pos _).le
  have rise : (r - 1) * (1 / deg G u) ≤ r * (1 - Real.exp (-(1 / deg G u) * a)) := by
    have H := mul_le_mul_of_nonneg_left (chord_lo hr (one_div_pos.mpr (h.deg_pos u)).le
      (recip_unit h u)) hr.le
    rw [← mul_assoc, mul_sub, mul_one, mul_one_div_cancel hr.ne'] at H
    exact H
  have fall : (r - 1) * (1 / deg G v) ≥ Real.exp (1 / deg G v * a) - 1 := by
    have H := exp_chord (Real.log r) (one_div_pos.mpr (h.deg_pos v)).le (recip_unit h v)
    rw [Real.exp_log hr] at H
    unfold a
    linarith
  have e := conduct_symm G v u
  unfold conduct at e
  have e' : arrow G v u * ((r - 1) * (1 / deg G u)) =
      arrow G u v * ((r - 1) * (1 / deg G v)) := by
    rw [mul_left_comm, e, mul_left_comm]
  have z := (mul_le_mul_of_nonneg_left fall (arrow_nonneg G u v)).trans
    (e'.ge.trans (mul_le_mul_of_nonneg_left rise (arrow_nonneg G v u)))
  have add : -phi G (insert u S) * a = -phi G S * a + -(1 / deg G u) * a := by
    unfold phi
    rw [score_insert hu, weight]
    ring
  have del : -phi G (S.erase v) * a = -phi G S * a + 1 / deg G v * a := by
    unfold phi
    rw [score_erase hv, weight]
    ring
  dsimp only
  unfold a at add del
  rw [add, del, Real.exp_add, Real.exp_add]
  have hz := mul_le_mul_of_nonneg_left z ep
  unfold E a at hz
  linarith only [hz]

theorem lower_drift_test (h : Valid G) (hr : 1 < r) :
    (∀ S, 1 - r ^ (-phi G S) ≤ fixationProb G r S) ∧
    (1 - 1 / r) * (∑ v, 1 / deg G v) ≤ n * rho G r := by
  have hp := zero_lt_one.trans hr
  let f := fun T => 1 - Real.exp (-phi G T * Real.log r)
  have bd : f ≤ fixationProb G r := by
    apply compare h hp
    · simp [f, phi, score, (fixation_spec h hp).1]
    · rw [(fixation_spec h hp).2.1]
      exact sub_le_self _ (Real.exp_pos _).le
    · intro A ha _
      rw [fix_gen h hp ha, gen_cut]
      exact sum_nonneg fun v hv => sum_nonneg fun u hu => exp_edge h hp A hv (mem_compl.mp hu)
  constructor
  · intro A
    rw [Real.rpow_def_of_pos hp, mul_comm]
    exact bd A
  · rw [scale_rho h, mul_sum]
    refine sum_le_sum fun v _ => le_trans ?_ (bd {v})
    simpa [f, phi, score, weight] using
      chord_lo hp (one_div_pos.mpr (h.deg_pos v)).le (recip_unit h v)

end EvoMoranAsymptotics
