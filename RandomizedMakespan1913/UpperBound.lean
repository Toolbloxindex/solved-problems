module

public import RandomizedMakespan1913.Cert.Soundness
public import RandomizedMakespan1913.Potential
public import RandomizedMakespan1913.Reduction

@[expose] public section

namespace RandomizedMakespan1913

open scoped Classical
open Cert

/-!
# Sections 4 and 5: Upper Bound Proof of Theorem 1 (`1.913`-Competitiveness)

Connects the pure-kernel certified interval cover (`Cert/Cover.lean`, `Cert/Soundness.lean`)
to the coordinated two-schedule algorithm `alg1913` via:
- Assertion (1): `min(A) < X` (`assertion1_minA_lt_X`)
- Lemma 4.1 (`lem_capB`): piecewise cap lower bound `cap_B ≥ G(v)` for `v ≥ Q`
- Schedule `B` extra-omitted-rank starting state (`lem_B_start_extra`)
- Direct contradiction (`direct_contradiction`) and Joint synchronization (`joint_contradiction`)
- Theorem 1 (`thm_upper_1913`): `R_m m ≤ 1913 / 1000` for all `m ≥ 10,000`.
-/

noncomputable section

/-- Trace of schedule `A` on prefix `τ`. -/
def traceA (m : ℕ) (hm : 10000 ≤ m) (τ : List ℝ) :
    SchedTrace (km m) (two_km_lt hm) alpha_val τ where
  states k := loadsOf (schedA m hm) (τ.take k)
  caps k := c_val * ((τ.take (k + 1)).sum / (m : ℝ))
  init := by simp [loadsOf_nil]
  step k hk := by
    have htake : τ.take (k + 1) = τ.take k ++ [τ.get ⟨k, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp [List.get_eq_getElem]
    have hsum : (τ.take k ++ [τ.get ⟨k, hk⟩]).sum = (τ.take k).sum + τ.get ⟨k, hk⟩ := by
      rw [List.sum_append, List.sum_singleton]
    have hassign : (schedA m hm).assign (τ.take k) (τ.get ⟨k, hk⟩) =
        schedChoice (km m) (two_km_lt hm) alpha_val (loadsOf (schedA m hm) (τ.take k))
          (τ.get ⟨k, hk⟩) (c_val * ((τ.take (k + 1)).sum / (m : ℝ))) := by
      show (coupledStep m hm (coupledState m hm (τ.take k)) (τ.get ⟨k, hk⟩)).2.1 = _
      rw [coupledState_eq, htake, hsum]; rfl
    dsimp only
    conv_lhs => rw [htake, loadsOf_append_singleton]
    rw [hassign]

/-- Trace of schedule `B` on prefix `τ`. -/
def traceB (m : ℕ) (hm : 10000 ≤ m) (τ : List ℝ) :
    SchedTrace (lm m) (two_lm_lt hm) beta_val τ where
  states k := loadsOf (schedB m hm) (τ.take k)
  caps k := coupledCapB m hm (loadsOf (schedA m hm) (τ.take (k + 1))) ((τ.take (k + 1)).sum / (m : ℝ))
  init := by simp [loadsOf_nil]
  step k hk := by
    have htake : τ.take (k + 1) = τ.take k ++ [τ.get ⟨k, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp [List.get_eq_getElem]
    have hsum : (τ.take k ++ [τ.get ⟨k, hk⟩]).sum = (τ.take k).sum + τ.get ⟨k, hk⟩ := by
      rw [List.sum_append, List.sum_singleton]
    have hA_def : (schedA m hm).assign (τ.take k) (τ.get ⟨k, hk⟩) =
        schedChoice (km m) (two_km_lt hm) alpha_val (loadsOf (schedA m hm) (τ.take k))
          (τ.get ⟨k, hk⟩) (c_val * (((τ.take k).sum + τ.get ⟨k, hk⟩) / (m : ℝ))) := by
      show (coupledStep m hm (coupledState m hm (τ.take k)) (τ.get ⟨k, hk⟩)).2.1 = _
      rw [coupledState_eq]; rfl
    have hB_def : (schedB m hm).assign (τ.take k) (τ.get ⟨k, hk⟩) =
        schedChoice (lm m) (two_lm_lt hm) beta_val (loadsOf (schedB m hm) (τ.take k))
          (τ.get ⟨k, hk⟩)
          (coupledCapB m hm (loadsOf (schedA m hm) (τ.take (k + 1)))
            ((τ.take (k + 1)).sum / (m : ℝ))) := by
      show (coupledStep m hm (coupledState m hm (τ.take k)) (τ.get ⟨k, hk⟩)).2.2 = _
      rw [coupledState_eq, htake, loadsOf_append_singleton, hsum]
      change schedChoice (lm m) (two_lm_lt hm) beta_val (loadsOf (schedB m hm) (τ.take k))
        (τ.get ⟨k, hk⟩) (coupledCapB m hm (Function.update (loadsOf (schedA m hm) (τ.take k)) _ _) _) = _
      rw [← hA_def]
    dsimp only
    conv_lhs => rw [htake, loadsOf_append_singleton]
    rw [hB_def]

lemma traceA_sum {m : ℕ} (hm : 10000 ≤ m) (τ : List ℝ) (k : ℕ) :
    ∑ j : Fin m, (traceA m hm τ).states k j = (τ.take k).sum :=
  loadsOf_sum (schedA m hm) (τ.take k)

lemma traceB_sum {m : ℕ} (hm : 10000 ≤ m) (τ : List ℝ) (k : ℕ) :
    ∑ j : Fin m, (traceB m hm τ).states k j = (τ.take k).sum :=
  loadsOf_sum (schedB m hm) (τ.take k)

/-- Every critical crossing of `A` with `r ≤ k` and threshold `z ≥ 0.911` uses a large job (`p > 1/2`). -/
lemma schedA_crit_crossing_large {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidJobs τ)
    {z : ℝ} (hz : cut_val ≤ z) (k : Fin τ.length)
    (hle : nonfullCount z ((traceA m hm τ).states k.1) ≤ km m)
    (hcr : isCrossingStep (traceA m hm τ) z k.1)
    (hcrit : isCritical (km m) (two_km_lt hm) alpha_val ((traceA m hm τ).states k.1)) :
    (1 : ℝ) / 2 < τ.get k := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hrej := critical_crossing_rejected (traceA m hm τ) hτ z k.2 hle hcr hcrit
  set a := sortedLoads ((traceA m hm τ).states k.1) ⟨km m, by have := two_km_lt hm; omega⟩
  have ha_ge_z : z ≤ a := ge_of_nonfullCount_le z _ _ hle
  -- Lower bound v_before ≥ (1 - k + k * alpha) * a
  have hv_before : (1 - (km m : ℝ) / (m : ℝ) + ((km m : ℝ) / (m : ℝ)) * alpha_val) * a ≤
      (τ.take k.1).sum / (m : ℝ) := by
    have hsum_eq := bottom_plus_top_eq_sum (km m) (by have := two_km_lt hm; omega) ((traceA m hm τ).states k.1)
    rw [traceA_sum] at hsum_eq
    have hbot : (km m : ℝ) * (alpha_val * a) ≤
        ∑ i : Fin (km m), sortedLoads ((traceA m hm τ).states k.1) ⟨i.1, by have := two_km_lt hm; omega⟩ := by
      unfold isCritical bottomMean at hcrit
      have hkm_pos : (0 : ℝ) < km m := Nat.cast_pos.mpr (km_pos hm)
      have h1 : alpha_val * sortedLoads ((traceA m hm τ).states k.1) ⟨2 * km m, two_km_lt hm⟩ * (km m : ℝ) <
          ∑ i : Fin (km m), sortedLoads ((traceA m hm τ).states k.1) ⟨i.1, by have := two_km_lt hm; omega⟩ := by
        rwa [gt_iff_lt, lt_div_iff₀ hkm_pos] at hcrit
      have ha_le : a ≤ sortedLoads ((traceA m hm τ).states k.1) ⟨2 * km m, two_km_lt hm⟩ :=
        sortedLoads_monotone _ (by change km m ≤ 2 * km m; omega)
      have hα_pos : (0 : ℝ) < alpha_val := by unfold alpha_val; norm_num
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le (le_of_lt hα_pos)) (le_of_lt hkm_pos)
      linarith
    have htop : ((m - km m : ℕ) : ℝ) * a ≤
        ∑ i : Fin (m - km m), sortedLoads ((traceA m hm τ).states k.1) ⟨km m + i.1, by omega⟩ := by
      calc ((m - km m : ℕ) : ℝ) * a = ∑ _i : Fin (m - km m), a := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ =>
            sortedLoads_monotone _ (by change km m ≤ km m + i.1; omega))
    rw [Nat.cast_sub (by have := two_km_lt hm; omega)] at htop
    rw [le_div_iff₀ hm_pos]
    have hmul : (1 - (km m : ℝ) / (m : ℝ) + (km m : ℝ) / (m : ℝ) * alpha_val) * a * (m : ℝ) =
        ((m : ℝ) - (km m : ℝ)) * a + (km m : ℝ) * (alpha_val * a) := by
      field_simp [ne_of_gt hm_pos]
    linarith
  have hv_after : (τ.take k.1).sum / (m : ℝ) ≤ (τ.take (k.1 + 1)).sum / (m : ℝ) := by
    have htake : τ.take (k.1 + 1) = τ.take k.1 ++ [τ.get k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem k.2]; simp [List.get_eq_getElem]
    rw [htake, List.sum_append, List.sum_singleton]
    have hp : 0 < τ.get k := hτ _ (List.get_mem _ _)
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
  have hk_le : (km m : ℝ) / (m : ℝ) ≤ K_val := (k_bounds hm).2
  have h1k_ge : 1 - K_val + K_val * alpha_val ≤ 1 - (km m : ℝ) / (m : ℝ) + ((km m : ℝ) / (m : ℝ)) * alpha_val := by
    unfold alpha_val; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by unfold cut_val; norm_num) (hz.trans ha_ge_z)
  have hc_pos : 0 < c_val := c_val_pos
  have hcoef : (1 : ℝ) / 2 < (c_val * (1 - K_val + K_val * alpha_val) - 1) * cut_val := by
    unfold c_val K_val alpha_val cut_val; norm_num
  have hpos_coef : 0 < c_val * (1 - K_val + K_val * alpha_val) - 1 := by
    unfold c_val K_val alpha_val; norm_num
  change c_val * ((τ.take (k.1 + 1)).sum / (m : ℝ)) < a + τ.get k at hrej
  have h1 : (1 - K_val + K_val * alpha_val) * a ≤ (τ.take (k.1 + 1)).sum / (m : ℝ) :=
    (mul_le_mul_of_nonneg_right h1k_ge (le_of_lt ha_pos)).trans (hv_before.trans hv_after)
  have h2 : c_val * ((1 - K_val + K_val * alpha_val) * a) < a + τ.get k :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)) hrej
  have h3 : (c_val * (1 - K_val + K_val * alpha_val) - 1) * cut_val ≤
      (c_val * (1 - K_val + K_val * alpha_val) - 1) * a :=
    mul_le_mul_of_nonneg_left (hz.trans ha_ge_z) (le_of_lt hpos_coef)
  linarith

/-- Fixed-point bounds for `schedA_start_elim`: `rLo / S ≤ R`, `sLo / S ≤ SA`, `slopeLo / S ≤ γA`. -/
private lemma schedA_fp_bounds {m : ℕ} (hm : 10000 ≤ m) {x0 x1 z : ℝ}
    (hx0 : x0 ≤ z) (hx1 : z ≤ x1) {loLo hiUp tLo : ℕ}
    (htLo_pos : 0 < tLo) (htLo_lt : tLo < loLo)
    (hloLo : (loLo : ℝ) / (S : ℝ) ≤ x0) (hhiUp : x1 ≤ (hiUp : ℝ) / (S : ℝ)) :
    let t : ℝ := (tLo : ℝ) / (S : ℝ)
    let k : ℝ := (km m : ℝ) / (m : ℝ)
    let R : ℝ := min k (k * (1 - alpha_val) * z / (z - t))
    let SA : ℝ := z - (z - t) * R
    let γA : ℝ := (z - t) * (1 + (1 - 2 * k) / (k * alpha_val))
    let rLo := if 25 * hiUp ≥ 53 * (hiUp - tLo) then (2999 * S) / 10000
      else (2999 * (25 * hiUp) * S) / (10000 * (53 * (hiUp - tLo)))
    let sLo := max ((7 * loLo + 3 * tLo) / 10) ((91 * loLo) / 106)
    let slopeLo := (74 * (loLo - tLo)) / 21
    (rLo : ℝ) / (S : ℝ) ≤ R ∧ (sLo : ℝ) / (S : ℝ) ≤ SA ∧ (slopeLo : ℝ) / (S : ℝ) ≤ γA := by
  intro t k R SA γA rLo sLo slopeLo
  have hm_pos : (0 : ℝ) < m := by positivity
  have ht0 : 0 < t := div_pos (Nat.cast_pos.mpr htLo_pos) S_pos
  have hlo_gt_t : t < (loLo : ℝ) / (S : ℝ) := div_lt_div_of_pos_right (by exact_mod_cast htLo_lt) S_pos
  have htz : t < z := lt_of_lt_of_le hlo_gt_t (hloLo.trans hx0)
  have hk_b := k_bounds hm
  have hrLo_le_R : (rLo : ℝ) / (S : ℝ) ≤ R := by
    have hk_lo : (2999 : ℝ) / 10000 ≤ k := by
      have := hk_b.1; unfold K_val eta_val at this; linarith
    have hhi_gt_t : t < (hiUp : ℝ) / (S : ℝ) := lt_of_lt_of_le htz (hx1.trans hhiUp)
    have hfrac_ge : (25 / 53 : ℝ) * ((hiUp : ℝ) / (S : ℝ)) / ((hiUp : ℝ) / (S : ℝ) - t) ≤
        (1 - alpha_val) * z / (z - t) := by
      have h1a : 1 - alpha_val = 25 / 53 := by unfold alpha_val; norm_num
      rw [h1a]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hle_z : z ≤ (hiUp : ℝ) / (S : ℝ) := hx1.trans hhiUp
      nlinarith
    dsimp only [rLo, R]
    split_ifs with hcond
    · have h1 : (1 : ℝ) ≤ (25 / 53 : ℝ) * ((hiUp : ℝ) / (S : ℝ)) / ((hiUp : ℝ) / (S : ℝ) - t) := by
        rw [one_le_div (by linarith)]
        have hsub : ((hiUp - tLo : ℕ) : ℝ) = (hiUp : ℝ) - (tLo : ℝ) := Nat.cast_sub (by
          have : (tLo : ℝ) < (hiUp : ℝ) := by
            have := mul_lt_mul_of_pos_right hhi_gt_t S_pos
            rwa [div_mul_cancel₀ _ (ne_of_gt S_pos), div_mul_cancel₀ _ (ne_of_gt S_pos)] at this
          exact_mod_cast le_of_lt this)
        have hcond_r : (53 : ℝ) * ((hiUp : ℝ) - (tLo : ℝ)) ≤ 25 * (hiUp : ℝ) := by
          rw [← hsub]; exact_mod_cast hcond
        have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcond_r (le_of_lt S_pos)) (show (0 : ℝ) ≤ 1 / 53 by norm_num)
        have hrew1 : 53 * ((hiUp : ℝ) - (tLo : ℝ)) / (S : ℝ) * (1 / 53) = (hiUp : ℝ) / (S : ℝ) - t := by dsimp only [t]; ring
        have hrew2 : 25 * (hiUp : ℝ) / (S : ℝ) * (1 / 53) = (25 / 53 : ℝ) * ((hiUp : ℝ) / (S : ℝ)) := by ring
        linarith
      have hdiv := div_le_div_of_nonneg_right (nat_div_le_real_div (2999 * S) 10000) (le_of_lt S_pos)
      have hsimp : ((2999 * S : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) / (S : ℝ) = 2999 / 10000 := by
        push_cast; field_simp [ne_of_gt S_pos]
      rw [hsimp] at hdiv
      refine le_min (hdiv.trans hk_lo) ?_
      have hk_nn : 0 ≤ k := by linarith
      have : k * (1 - alpha_val) * z / (z - t) = k * ((1 - alpha_val) * z / (z - t)) := by ring
      rw [this]; nlinarith
    · have hdiv := div_le_div_of_nonneg_right
        (nat_div_le_real_div (2999 * (25 * hiUp) * S) (10000 * (53 * (hiUp - tLo)))) (le_of_lt S_pos)
      have hlt_t : tLo < hiUp := by
        have : (tLo : ℝ) < (hiUp : ℝ) := by
          have := mul_lt_mul_of_pos_right hhi_gt_t S_pos
          rwa [div_mul_cancel₀ _ (ne_of_gt S_pos), div_mul_cancel₀ _ (ne_of_gt S_pos)] at this
        exact_mod_cast this
      have hsub : ((hiUp - tLo : ℕ) : ℝ) = (hiUp : ℝ) - (tLo : ℝ) := Nat.cast_sub (le_of_lt hlt_t)
      have hne_sub : (hiUp : ℝ) - (tLo : ℝ) ≠ 0 := by
        have : (tLo : ℝ) < (hiUp : ℝ) := by exact_mod_cast hlt_t
        linarith
      have hsimp : ((2999 * (25 * hiUp) * S : ℕ) : ℝ) / ((10000 * (53 * (hiUp - tLo)) : ℕ) : ℝ) / (S : ℝ) =
          (2999 / 10000 : ℝ) * ((25 / 53 : ℝ) * ((hiUp : ℝ) / (S : ℝ)) / ((hiUp : ℝ) / (S : ℝ) - t)) := by
        push_cast; rw [hsub]; dsimp only [t]
        have hne2 : (hiUp : ℝ) / (S : ℝ) - (tLo : ℝ) / (S : ℝ) ≠ 0 := by linarith
        field_simp [ne_of_gt S_pos, hne_sub, hne2]
      rw [hsimp] at hdiv
      have hlt_1 : (25 / 53 : ℝ) * ((hiUp : ℝ) / (S : ℝ)) / ((hiUp : ℝ) / (S : ℝ) - t) < 1 := by
        rw [div_lt_one (by linarith)]
        have hnot_r : 25 * (hiUp : ℝ) < 53 * ((hiUp : ℝ) - (tLo : ℝ)) := by
          rw [← hsub]; exact_mod_cast not_le.mp hcond
        have hmul := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hnot_r S_pos) (show (0 : ℝ) < 1 / 53 by norm_num)
        have hrew1 : 53 * ((hiUp : ℝ) - (tLo : ℝ)) / (S : ℝ) * (1 / 53) = (hiUp : ℝ) / (S : ℝ) - t := by dsimp only [t]; ring
        have hrew2 : 25 * (hiUp : ℝ) / (S : ℝ) * (1 / 53) = (25 / 53 : ℝ) * ((hiUp : ℝ) / (S : ℝ)) := by ring
        linarith
      refine le_min ?_ ?_
      · have hpos_f : 0 ≤ (25 / 53 : ℝ) * ((hiUp : ℝ) / (S : ℝ)) / ((hiUp : ℝ) / (S : ℝ) - t) := by positivity
        nlinarith
      · have h2 : (2999 / 10000 : ℝ) * ((25 / 53 : ℝ) * ((hiUp : ℝ) / (S : ℝ)) / ((hiUp : ℝ) / (S : ℝ) - t)) ≤
            k * ((1 - alpha_val) * z / (z - t)) := by
          have hpos_f : 0 ≤ (25 / 53 : ℝ) * ((hiUp : ℝ) / (S : ℝ)) / ((hiUp : ℝ) / (S : ℝ) - t) := by positivity
          exact mul_le_mul hk_lo hfrac_ge hpos_f (by linarith)
        have hrew : k * (1 - alpha_val) * z / (z - t) = k * ((1 - alpha_val) * z / (z - t)) := by ring
        rw [hrew]; exact hdiv.trans h2
  have hsLo_le_SA : (sLo : ℝ) / (S : ℝ) ≤ SA := by
    have hSA_ge1 : (7 / 10 : ℝ) * z + (3 / 10 : ℝ) * t ≤ SA := by
      have hRb : R ≤ k := min_le_left _ _
      have hk_le : k ≤ 3 / 10 := by have := hk_b.2; unfold K_val at this; exact this
      dsimp only [SA]; nlinarith
    have hSA_ge2 : (91 / 106 : ℝ) * z ≤ SA := by
      have hRf : R ≤ k * (1 - alpha_val) * z / (z - t) := min_le_right _ _
      have hk_le : k ≤ 3 / 10 := by have := hk_b.2; unfold K_val at this; exact this
      have hmul : (z - t) * R ≤ k * (1 - alpha_val) * z := by
        have := mul_le_mul_of_nonneg_left hRf (le_of_lt (sub_pos.mpr htz))
        rwa [mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr htz))] at this
      dsimp only [SA]; unfold alpha_val at hmul; nlinarith
    dsimp only [sLo]
    rw [Nat.cast_max, div_le_iff₀ S_pos]
    refine max_le ?_ ?_
    · rw [← div_le_iff₀ S_pos]
      have hdiv := div_le_div_of_nonneg_right (nat_div_le_real_div (7 * loLo + 3 * tLo) 10) (le_of_lt S_pos)
      have h1 : ((7 * loLo + 3 * tLo : ℕ) : ℝ) / ((10 : ℕ) : ℝ) / (S : ℝ) = (7 / 10 : ℝ) * ((loLo : ℝ) / (S : ℝ)) + (3 / 10 : ℝ) * t := by
        push_cast; dsimp only [t]; ring
      rw [h1] at hdiv; linarith [hloLo.trans hx0]
    · rw [← div_le_iff₀ S_pos]
      have hdiv := div_le_div_of_nonneg_right (nat_div_le_real_div (91 * loLo) 106) (le_of_lt S_pos)
      have h1 : ((91 * loLo : ℕ) : ℝ) / ((106 : ℕ) : ℝ) / (S : ℝ) = (91 / 106 : ℝ) * ((loLo : ℝ) / (S : ℝ)) := by
        push_cast; ring
      rw [h1] at hdiv; linarith [hloLo.trans hx0]
  have hslope_le_γ : (slopeLo : ℝ) / (S : ℝ) ≤ γA := by
    have hk_le : k ≤ 3 / 10 := by have := hk_b.2; unfold K_val at this; exact this
    have hk_pos : 0 < k := div_pos (Nat.cast_pos.mpr (km_pos hm)) hm_pos
    have h74 : (74 / 21 : ℝ) ≤ 1 + (1 - 2 * k) / (k * alpha_val) := by
      have hα_pos : 0 < alpha_val := by unfold alpha_val; norm_num
      have h1 : (1 - 2 * (3 / 10 : ℝ)) / ((3 / 10 : ℝ) * alpha_val) ≤ (1 - 2 * k) / (k * alpha_val) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        unfold alpha_val; nlinarith
      have hval : (74 / 21 : ℝ) = 1 + (1 - 2 * (3 / 10 : ℝ)) / ((3 / 10 : ℝ) * alpha_val) := by
        unfold alpha_val; norm_num
      linarith
    have hdiv := div_le_div_of_nonneg_right (nat_div_le_real_div (74 * (loLo - tLo)) 21) (le_of_lt S_pos)
    have hsub : ((loLo - tLo : ℕ) : ℝ) = (loLo : ℝ) - (tLo : ℝ) := Nat.cast_sub (le_of_lt htLo_lt)
    have h1 : ((74 * (loLo - tLo) : ℕ) : ℝ) / ((21 : ℕ) : ℝ) / (S : ℝ) = (74 / 21 : ℝ) * ((loLo : ℝ) / (S : ℝ) - t) := by
      push_cast; rw [hsub]; dsimp only [t]; ring
    rw [h1] at hdiv
    dsimp only [γA]
    have hzt : (loLo : ℝ) / (S : ℝ) - t ≤ z - t := by linarith only [hloLo, hx0]
    have hzt_nn : 0 ≤ (loLo : ℝ) / (S : ℝ) - t := le_of_lt (sub_pos.mpr hlo_gt_t)
    have hmul : (74 / 21 : ℝ) * ((loLo : ℝ) / (S : ℝ) - t) ≤
        (1 + (1 - 2 * k) / (k * alpha_val)) * (z - t) :=
      mul_le_mul h74 hzt hzt_nn (by linarith only [h74])
    linarith only [hdiv, hmul]
  exact ⟨hrLo_le_R, hsLo_le_SA, hslope_le_γ⟩

/-- Generic elimination of schedule `A` reaching threshold `z ∈ [x0, x1]` with starting
parameter `t < x0` when the fixed-point `a_start` checks pass. -/
lemma schedA_start_elim {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {x0 x1 z : ℝ} (hx0 : x0 ≤ z) (hx1 : z ≤ x1) (hx1_lt : x1 < 1)
    {loLo hiUp tLo : ℕ} (htLo_pos : 0 < tLo) (htLo_lt : tLo < loLo)
    (hloLo : (loLo : ℝ) / (S : ℝ) ≤ x0) (hhiUp : x1 ≤ (hiUp : ℝ) / (S : ℝ))
    (hhiUp_lt : (hiUp : ℝ) / (S : ℝ) < c_val)
    (h_hyp :
      (cut_val ≤ z ∧ (tLo : ℝ) / (S : ℝ) = min (alpha_val * z) (z - 1 / 2)) ∨
      (∀ tb ≤ τ.length, nonfullCount z ((traceA m hm τ).states tb) = km m →
        (tLo : ℝ) / (S : ℝ) ≤ bottomMean (km m) (by have := two_km_lt hm; omega) ((traceA m hm τ).states tb)))
    (hminA : z ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τ))
    (hr_ge : EPS_FP ≤
      if 25 * hiUp ≥ 53 * (hiUp - tLo) then (2999 * S) / 10000
      else (2999 * (25 * hiUp) * S) / (10000 * (53 * (hiUp - tLo))))
    (hs_gt : divUp (((74 * (loLo - tLo)) / 21) * EPS_FP) S <
      max ((7 * loLo + 3 * tLo) / 10) ((91 * loLo) / 106))
    (hend0 : S < max ((7 * loLo + 3 * tLo) / 10) ((91 * loLo) / 106) +
      (((74 * (loLo - tLo)) / 21) *
        ((if 25 * hiUp ≥ 53 * (hiUp - tLo) then (2999 * S) / 10000
          else (2999 * (25 * hiUp) * S) / (10000 * (53 * (hiUp - tLo)))) - EPS_FP)) / S)
    (hendR : S < linearFlowFP
      (max ((7 * loLo + 3 * tLo) / 10) ((91 * loLo) / 106) - divUp (((74 * (loLo - tLo)) / 21) * EPS_FP) S)
      (if 25 * hiUp ≥ 53 * (hiUp - tLo) then (2999 * S) / 10000
       else (2999 * (25 * hiUp) * S) / (10000 * (53 * (hiUp - tLo))))
      hiUp 361 200) :
    False := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m_le_eta : 1 / (m : ℝ) ≤ eta_val := by
    unfold eta_val; exact one_div_le_one_div_of_le (by norm_num) hm_ge
  let rLo := if 25 * hiUp ≥ 53 * (hiUp - tLo) then (2999 * S) / 10000
    else (2999 * (25 * hiUp) * S) / (10000 * (53 * (hiUp - tLo)))
  let sLo := max ((7 * loLo + 3 * tLo) / 10) ((91 * loLo) / 106)
  let slopeLo := (74 * (loLo - tLo)) / 21
  let slopeEpsUp := divUp (slopeLo * EPS_FP) S
  change EPS_FP ≤ rLo at hr_ge
  change slopeEpsUp < sLo at hs_gt
  change S < sLo + (slopeLo * (rLo - EPS_FP)) / S at hend0
  change S < linearFlowFP (sLo - slopeEpsUp) rLo hiUp 361 200 at hendR
  revert hr_ge hs_gt hend0 hendR
  let t : ℝ := (tLo : ℝ) / (S : ℝ)
  have ht0 : 0 < t := div_pos (Nat.cast_pos.mpr htLo_pos) S_pos
  have hlo_gt_t : t < (loLo : ℝ) / (S : ℝ) := div_lt_div_of_pos_right (by exact_mod_cast htLo_lt) S_pos
  have htz : t < z := lt_of_lt_of_le hlo_gt_t (hloLo.trans hx0)
  have hz_pos : 0 < z := lt_trans ht0 htz
  have hmin_tr : z ≤ vecMinLoad (by omega) ((traceA m hm τ).states τ.length) := by
    simpa [traceA] using hminA
  have hstart_hyp :
      (largeCount τ < m ∧ (1 : ℝ) / 2 < z ∧ t = min (alpha_val * z) (z - 1 / 2) ∧
        ∀ k : Fin τ.length, nonfullCount z ((traceA m hm τ).states k.1) ≤ km m →
          isCrossingStep (traceA m hm τ) z k.1 →
          isCritical (km m) (two_km_lt hm) alpha_val ((traceA m hm τ).states k.1) →
          (1 : ℝ) / 2 < τ.get k)
      ∨
      (∀ tb ≤ τ.length, nonfullCount z ((traceA m hm τ).states tb) = km m →
        t ≤ bottomMean (km m) (by have := two_km_lt hm; omega) ((traceA m hm τ).states tb)) := by
    rcases h_hyp with ⟨hcut, hteq⟩ | hb
    · refine Or.inl ⟨hτ.2.2, lt_of_lt_of_le (by unfold cut_val; norm_num) hcut, hteq, ?_⟩
      intro k hle hcr hcrit
      exact schedA_crit_crossing_large hm hτ.1 hcut k hle hcr hcrit
    · exact Or.inr hb
  obtain ⟨t_start, ht_le, hsm_le, hall_crit, hF_ge_S, hF_ge_lin, _⟩ :=
    lem_start_unified (km_pos hm) (two_km_lt hm) (by unfold alpha_val; norm_num)
      (by unfold alpha_val; norm_num) (traceA m hm τ) hτ.1 hz_pos ht0 htz hmin_tr hstart_hyp
  set k : ℝ := (km m : ℝ) / (m : ℝ)
  set R : ℝ := min k (k * (1 - alpha_val) * z / (z - t))
  set SA : ℝ := z - (z - t) * R
  set γA : ℝ := (z - t) * (1 + (1 - 2 * k) / (k * alpha_val))
  set sm : ℕ := nonfullCount z ((traceA m hm τ).states t_start)
  set s : ℝ := (sm : ℝ) / (m : ℝ)
  have hRm_le : Nat.floor (R * (m : ℝ)) ≤ km m := by
    have hRb : R ≤ k := min_le_left _ _
    have h1 : R * (m : ℝ) ≤ (km m : ℝ) := by
      have : k * (m : ℝ) = (km m : ℝ) := by dsimp only [k]; field_simp [ne_of_gt hm_pos]
      nlinarith
    exact Nat.floor_le_of_le h1
  have hsm_le_km : sm ≤ km m := hsm_le.trans hRm_le
  obtain ⟨hrLo_le_R, hsLo_le_SA, hslope_le_γ⟩ :=
    schedA_fp_bounds hm hx0 hx1 htLo_pos htLo_lt hloLo hhiUp
  intro hr_ge hs_gt hend0 hendR
  have hslope_pos : (0 : ℝ) < (slopeLo : ℝ) / (S : ℝ) := by
    have hpos_nat : 0 < slopeLo := by
      by_contra h0
      have hs0 : slopeLo = 0 := by omega
      have hse0 : slopeEpsUp = 0 := by dsimp only [slopeEpsUp]; rw [hs0]; unfold divUp; simp [S]
      -- If slopeLo = 0 then hend0 gives S < sLo, impossible since sLo ≤ loLo ≤ S!
      have hsLo_le : sLo ≤ loLo := by
        dsimp only [sLo]; exact max_le (by omega) (by omega)
      have hloLo_lt_S : loLo < S := by
        have h1 : (loLo : ℝ) / (S : ℝ) < 1 := lt_of_le_of_lt (hloLo.trans (hx0.trans hx1)) hx1_lt
        have h2 := (div_lt_one S_pos).mp h1
        exact_mod_cast h2
      rw [hs0] at hend0
      simp at hend0
      omega
    exact div_pos (Nat.cast_pos.mpr hpos_nat) S_pos
  -- Apply linear evolution of schedule A from t_start to τ.length!
  let N := τ.length - t_start
  let F' : ℕ → ℝ := fun i =>
    let t' := min (t_start + i) τ.length
    let nf := nonfullCount z ((traceA m hm τ).states t')
    potF (km m) z nf (by
      have hle' := trace_nonfull_anti (traceA m hm τ) hτ.1 z (le_min (Nat.le_add_right t_start i) ht_le) (min_le_right _ _)
      dsimp only [nf, t']; have := two_km_lt hm; omega) ((traceA m hm τ).states t')
  let C_steps : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => isCrossingStep (traceA m hm τ) z (t_start + k.1))
  have hC_card : C_steps.card = sm := by
    have hcr := trace_crossings_card (traceA m hm τ) hτ.1 z ht_le le_rfl
    have hend : nonfullCount z ((traceA m hm τ).states τ.length) = 0 :=
      nonfullCount_eq_zero_of_min_ge (by omega) hmin_tr
    rw [hend, Nat.sub_zero] at hcr
    dsimp only [sm]
    rw [← hcr]
    refine Finset.card_bij (fun k _ => (⟨t_start + k.1, by omega⟩ : Fin τ.length))
      (fun k hk => by
        simp only [C_steps, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨by omega, by omega, hk⟩)
      (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1 - t_start, by omega⟩, by simp only [C_steps, Finset.mem_filter, Finset.mem_univ, true_and]; convert hj.2.2; omega,
          Fin.ext (by simp; omega)⟩)
  have hF0_eq : F' 0 = potF (km m) z sm (by have := two_km_lt hm; omega) ((traceA m hm τ).states t_start) := by
    simp [F', sm, Nat.min_eq_left ht_le]
  have hFN_le_1 : F' N ≤ 1 := by
    have hmin_N : min (t_start + N) τ.length = τ.length := by omega
    have hend : nonfullCount z ((traceA m hm τ).states τ.length) = 0 :=
      nonfullCount_eq_zero_of_min_ge (by omega) hmin_tr
    dsimp only [F']
    simp only [hmin_N, hend]
    rw [potF_zero, traceA_sum, List.take_length]
    exact hτ.2.1
  have hF0_gt : z / c_val < F' 0 := by
    rw [hF0_eq]
    have h1 : (sLo : ℝ) / (S : ℝ) ≤ SA := hsLo_le_SA
    have h2 : SA ≤ potF (km m) z sm (by have := two_km_lt hm; omega) ((traceA m hm τ).states t_start) := hF_ge_S
    have h3 : z / c_val < (sLo : ℝ) / (S : ℝ) := by
      -- From hendR: linearFlowFP (sLo - slopeEpsUp) rLo hiUp 361 200 > S > 0, so (sLo - slopeEpsUp)*361 ≥ hiUp*200 -> sLo/S > z/c_val!
      have hlf_pos : 0 < linearFlowFP (sLo - slopeEpsUp) rLo hiUp 361 200 := lt_trans (by unfold S; omega) hendR
      have hcond : (sLo - slopeEpsUp) * 361 ≥ hiUp * 200 := by
        by_contra hnot; unfold linearFlowFP at hlf_pos; simp [hnot] at hlf_pos
      have hcond_r : ((hiUp : ℝ) / (S : ℝ)) / c_val ≤ ((sLo - slopeEpsUp : ℕ) : ℝ) / (S : ℝ) := by
        unfold c_val
        have h1' : (hiUp : ℝ) * 200 ≤ ((sLo - slopeEpsUp : ℕ) : ℝ) * 361 := by exact_mod_cast hcond
        rw [div_le_div_iff₀ (by norm_num) S_pos]
        field_simp [ne_of_gt S_pos]; linarith
      have hsub_lt : ((sLo - slopeEpsUp : ℕ) : ℝ) / (S : ℝ) < (sLo : ℝ) / (S : ℝ) := by
        have hse_pos : 0 < slopeEpsUp := by
          dsimp only [slopeEpsUp]; unfold divUp
          have hsp : 0 < slopeLo := by
            have : (0 : ℝ) < (slopeLo : ℝ) := by
              have := mul_pos hslope_pos S_pos; rwa [div_mul_cancel₀ _ (ne_of_gt S_pos)] at this
            exact_mod_cast this
          have h1' : S ≤ slopeLo * EPS_FP + S - 1 := by
            have : 1 ≤ slopeLo * EPS_FP := Nat.mul_pos hsp (by unfold EPS_FP; omega)
            omega
          exact Nat.div_pos h1' (by unfold S; omega)
        exact div_lt_div_of_pos_right (by exact_mod_cast Nat.sub_lt (by omega) hse_pos) S_pos
      have hz_le : z / c_val ≤ ((hiUp : ℝ) / (S : ℝ)) / c_val :=
        div_le_div_of_nonneg_right (hx1.trans hhiUp) (le_of_lt c_val_pos)
      linarith only [hz_le, hcond_r, hsub_lt]
    linarith only [h1, h2, h3]
  have hF_mono : ∀ k : Fin N, F' k.1 ≤ F' (k.1 + 1) := by
    intro k
    have hk_lt : t_start + k.1 < τ.length := by omega
    have hmin1 : min (t_start + k.1) τ.length = t_start + k.1 := Nat.min_eq_left (by omega)
    have hmin2 : min (t_start + (k.1 + 1)) τ.length = t_start + k.1 + 1 := Nat.min_eq_left (by omega)
    dsimp only [F']; simp only [hmin1, hmin2]
    rcases trace_nonfull_step_cases (traceA m hm τ) hτ.1 z hk_lt with hcr | hncr
    · have hnf_le : nonfullCount z ((traceA m hm τ).states (t_start + k.1)) ≤ km m :=
        (trace_nonfull_anti (traceA m hm τ) hτ.1 z (Nat.le_add_right t_start k.1) (le_of_lt hk_lt)).trans hsm_le_km
      have hfull : z ≤ sortedLoads ((traceA m hm τ).states (t_start + k.1)) ⟨km m, by have := two_km_lt hm; omega⟩ :=
        ge_of_nonfullCount_le z _ _ hnf_le
      have hp : 0 < τ.get ⟨t_start + k.1, hk_lt⟩ := hτ.1 _ (List.get_mem _ _)
      have hstep := potF_step (by omega) (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1 + 1)))
        (by unfold isCrossingStep at hcr; have := two_km_lt hm; omega)
        ((traceA m hm τ).states (t_start + k.1))
        (schedChoice (km m) (two_km_lt hm) alpha_val ((traceA m hm τ).states (t_start + k.1))
          (τ.get ⟨t_start + k.1, hk_lt⟩) ((traceA m hm τ).caps (t_start + k.1)))
        (τ.get ⟨t_start + k.1, hk_lt⟩)
      rw [← (traceA m hm τ).step (t_start + k.1) hk_lt] at hstep
      have hEq : potF (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1)))
          (by have := two_km_lt hm; omega) ((traceA m hm τ).states (t_start + k.1)) =
          potF (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1 + 1)) + 1)
          (by unfold isCrossingStep at hcr; have := two_km_lt hm; omega) ((traceA m hm τ).states (t_start + k.1)) := by
        congr 1; unfold isCrossingStep at hcr; exact hcr.symm
      rw [hEq]
      have hnn : 0 ≤ (τ.get ⟨t_start + k.1, hk_lt⟩ +
          sortedLoads ((traceA m hm τ).states (t_start + k.1)) ⟨km m, by have := two_km_lt hm; omega⟩ - z) / (m : ℝ) :=
        div_nonneg (by linarith only [hp, hfull]) (le_of_lt hm_pos)
      linarith only [hstep, hnn]
    · have hnf_le2 : nonfullCount z ((traceA m hm τ).states (t_start + k.1)) ≤ km m :=
        (trace_nonfull_anti (traceA m hm τ) hτ.1 z (Nat.le_add_right t_start k.1) (le_of_lt hk_lt)).trans hsm_le_km
      have hEq : potF (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1 + 1)))
          (by have := two_km_lt hm; omega) ((traceA m hm τ).states (t_start + k.1 + 1)) =
          potF (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1)))
          (by have := two_km_lt hm; omega) ((traceA m hm τ).states (t_start + k.1 + 1)) := by
        congr 1
      rw [hEq]
      exact potF_mono (km m) z _ _ (trace_mono (traceA m hm τ) hτ.1 (Nat.le_succ _) (by omega))
  have hF_crit : ∀ k : Fin N, k ∈ C_steps → (c_val * F' (k.1 + 1) - z) / (m : ℝ) ≤ F' (k.1 + 1) - F' k.1 := by
    intro k hk
    simp only [C_steps, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_lt : t_start + k.1 < τ.length := by omega
    have hmin1 : min (t_start + k.1) τ.length = t_start + k.1 := Nat.min_eq_left (by omega)
    have hmin2 : min (t_start + (k.1 + 1)) τ.length = t_start + k.1 + 1 := Nat.min_eq_left (by omega)
    dsimp only [F']; simp only [hmin1, hmin2]
    have hnf_le : nonfullCount z ((traceA m hm τ).states (t_start + k.1)) ≤ km m :=
      (trace_nonfull_anti (traceA m hm τ) hτ.1 z (Nat.le_add_right t_start k.1) (le_of_lt hk_lt)).trans hsm_le_km
    have hcrit := hall_crit ⟨t_start + k.1, hk_lt⟩ (Nat.le_add_right t_start k.1) hk
    have hrej := critical_crossing_rejected (traceA m hm τ) hτ.1 z hk_lt hnf_le hk hcrit
    have hF_le_v : potF (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1 + 1)))
        (by unfold isCrossingStep at hk; have := two_km_lt hm; omega)
        ((traceA m hm τ).states (t_start + k.1 + 1)) ≤ (τ.take (t_start + k.1 + 1)).sum / (m : ℝ) := by
      rw [← traceA_sum hm τ (t_start + k.1 + 1)]
      exact potF_le_avg (by omega) _ _ _ _ _ (fun i =>
        ge_of_nonfullCount_le z _ _ (by
          have hnf_le' : nonfullCount z ((traceA m hm τ).states (t_start + k.1 + 1)) ≤ km m :=
            (trace_nonfull_anti (traceA m hm τ) hτ.1 z (Nat.le_succ (t_start + k.1)) (by omega)).trans hnf_le
          change nonfullCount z _ ≤ km m + i.1; omega))
    have hstep := potF_step (by omega) (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1 + 1)))
      (by unfold isCrossingStep at hk; have := two_km_lt hm; omega)
      ((traceA m hm τ).states (t_start + k.1))
      (schedChoice (km m) (two_km_lt hm) alpha_val ((traceA m hm τ).states (t_start + k.1))
        (τ.get ⟨t_start + k.1, hk_lt⟩) ((traceA m hm τ).caps (t_start + k.1)))
      (τ.get ⟨t_start + k.1, hk_lt⟩)
    rw [← (traceA m hm τ).step (t_start + k.1) hk_lt] at hstep
    have hEq : potF (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1)))
        (by have := two_km_lt hm; omega) ((traceA m hm τ).states (t_start + k.1)) =
        potF (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1 + 1)) + 1)
        (by unfold isCrossingStep at hk; have := two_km_lt hm; omega) ((traceA m hm τ).states (t_start + k.1)) := by
      congr 1; unfold isCrossingStep at hk; exact hk.symm
    rw [hEq]
    change c_val * ((τ.take (t_start + k.1 + 1)).sum / (m : ℝ)) < _ at hrej
    have hnum : c_val * potF (km m) z (nonfullCount z ((traceA m hm τ).states (t_start + k.1 + 1)))
        (by unfold isCrossingStep at hk; have := two_km_lt hm; omega)
        ((traceA m hm τ).states (t_start + k.1 + 1)) - z ≤
        τ.get ⟨t_start + k.1, hk_lt⟩ + sortedLoads ((traceA m hm τ).states (t_start + k.1))
          ⟨km m, by have := two_km_lt hm; omega⟩ - z := by
      have hmul := mul_le_mul_of_nonneg_left hF_le_v (le_of_lt c_val_pos)
      linarith only [hmul, hrej]
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hm_pos)
    linarith only [hstep, hdiv]
  have hevol := lem_linear_evolution c_val_pos (by omega) F' C_steps hF0_gt hF_mono hF_crit
  rw [hC_card, hF0_eq] at hevol
  have hFs_le_U : potF (km m) z sm (by have := two_km_lt hm; omega) ((traceA m hm τ).states t_start) ≤
      z / c_val + (1 - z / c_val) * Real.exp (-c_val * s) := by
    have h1 : (potF (km m) z sm (by have := two_km_lt hm; omega) ((traceA m hm τ).states t_start) - z / c_val) *
        Real.exp (c_val * s) ≤ 1 - z / c_val := by linarith only [hevol, hFN_le_1]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-c_val * s)))
    rw [mul_assoc, ← Real.exp_add] at h2
    have h0 : c_val * s + -c_val * s = 0 := by ring
    rw [h0, Real.exp_zero, mul_one] at h2
    linarith only [h2]
  -- Apply lem_conv_elim!
  have hend0_real : 1 < (sLo : ℝ) / (S : ℝ) + ((slopeLo : ℝ) / (S : ℝ)) * ((rLo : ℝ) / (S : ℝ) - eta_val) := by
    have h1 : (S : ℝ) < (sLo : ℝ) + (((slopeLo * (rLo - EPS_FP)) / S : ℕ) : ℝ) := by exact_mod_cast hend0
    have h2 := nat_div_le_real_div (slopeLo * (rLo - EPS_FP)) S
    have h12 : (S : ℝ) < (sLo : ℝ) + ((slopeLo * (rLo - EPS_FP) : ℕ) : ℝ) / (S : ℝ) := by linarith only [h1, h2]
    have h3 : (1 : ℝ) < (sLo : ℝ) / (S : ℝ) + (((slopeLo * (rLo - EPS_FP) : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
      have := div_lt_div_of_pos_right h12 S_pos
      rwa [div_self (ne_of_gt S_pos), add_div] at this
    have hsub : ((rLo - EPS_FP : ℕ) : ℝ) = (rLo : ℝ) - (EPS_FP : ℝ) := Nat.cast_sub hr_ge
    have heta_eq : (EPS_FP : ℝ) / (S : ℝ) = eta_val := by unfold EPS_FP S eta_val; norm_num
    refine h3.trans_eq ?_
    push_cast; rw [hsub, ← heta_eq]; ring
  have hendR_real : 1 < ((hiUp : ℝ) / (S : ℝ)) / c_val +
      ((sLo : ℝ) / (S : ℝ) - ((slopeLo : ℝ) / (S : ℝ)) * eta_val - ((hiUp : ℝ) / (S : ℝ)) / c_val) *
        Real.exp (c_val * ((rLo : ℝ) / (S : ℝ))) := by
    have hlf_pos : 0 < linearFlowFP (sLo - slopeEpsUp) rLo hiUp 361 200 := lt_trans (by unfold S; decide) hendR
    obtain ⟨_, hlf_le⟩ := linearFlowFP_sound (by decide) (by decide) hlf_pos
    have hc_eq : ((361 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) = c_val := by unfold c_val; norm_num
    rw [hc_eq] at hlf_le
    have h1 : (1 : ℝ) < ((linearFlowFP (sLo - slopeEpsUp) rLo hiUp 361 200 : ℕ) : ℝ) / (S : ℝ) := by
      rw [one_lt_div S_pos]; exact_mod_cast hendR
    have hse_ge : ((slopeLo : ℝ) / (S : ℝ)) * eta_val ≤ (slopeEpsUp : ℝ) / (S : ℝ) := by
      have hup := real_div_le_divUp (slopeLo * EPS_FP) S (by unfold S; omega)
      have hdiv := div_le_div_of_nonneg_right hup (le_of_lt S_pos)
      have heta_eq : (EPS_FP : ℝ) / (S : ℝ) = eta_val := by unfold EPS_FP S eta_val; norm_num
      refine le_trans ?_ hdiv
      push_cast; rw [← heta_eq]; ring_nf; exact le_rfl
    have hsub : ((sLo - slopeEpsUp : ℕ) : ℝ) / (S : ℝ) ≤ (sLo : ℝ) / (S : ℝ) - ((slopeLo : ℝ) / (S : ℝ)) * eta_val := by
      rw [Nat.cast_sub (le_of_lt hs_gt), sub_div]; linarith only [hse_ge]
    have hexp_nn : 0 ≤ Real.exp (c_val * ((rLo : ℝ) / (S : ℝ))) := le_of_lt (Real.exp_pos _)
    have hmono : ((hiUp : ℝ) / (S : ℝ)) / c_val +
        (((sLo - slopeEpsUp : ℕ) : ℝ) / (S : ℝ) - ((hiUp : ℝ) / (S : ℝ)) / c_val) *
          Real.exp (c_val * ((rLo : ℝ) / (S : ℝ))) ≤
        ((hiUp : ℝ) / (S : ℝ)) / c_val +
        ((sLo : ℝ) / (S : ℝ) - ((slopeLo : ℝ) / (S : ℝ)) * eta_val - ((hiUp : ℝ) / (S : ℝ)) / c_val) *
          Real.exp (c_val * ((rLo : ℝ) / (S : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right
        (show ((sLo - slopeEpsUp : ℕ) : ℝ) / (S : ℝ) - ((hiUp : ℝ) / (S : ℝ)) / c_val ≤
          (sLo : ℝ) / (S : ℝ) - ((slopeLo : ℝ) / (S : ℝ)) * eta_val - ((hiUp : ℝ) / (S : ℝ)) / c_val by
          linarith only [hsub]) hexp_nn
      linarith only [hmul]
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 hlf_le) hmono
  refine lem_conv_elim c_val_pos (hx1.trans hhiUp) hhiUp_lt (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos))
    hslope_pos (by unfold eta_val; norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos))
    (hsLo_le_SA.trans hF_ge_S) ?_ hFs_le_U hend0_real hendR_real
  have hlin := hF_ge_lin ((slopeLo : ℝ) / (S : ℝ)) hslope_pos hslope_le_γ
  have hmul_step := mul_le_mul_of_nonneg_left (show (rLo : ℝ) / (S : ℝ) - s - eta_val ≤ R - s - 1 / (m : ℝ) by linarith only [hrLo_le_R, h1m_le_eta]) (le_of_lt hslope_pos)
  linarith only [hsLo_le_SA, hlin, hmul_step]

/-- Assertion (1) of Lemma 2.1: on every valid normalized prefix, `min(A) < X`. -/
theorem assertion1_minA_lt_X {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ) :
    vecMinLoad (by omega) (loadsOf (schedA m hm) τ) < X_val := by
  by_contra hge
  push Not at hge
  have hchk := Cert.checkATerminal_ok
  unfold checkATerminal at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hr_ge, hs_gt⟩, hend0⟩, hendR⟩ := hchk
  let xFp : ℕ := (9533 * S) / 10000
  let tFp : ℕ := (4533 * S) / 10000
  have hxFp_eq : (xFp : ℝ) / (S : ℝ) = X_val := by
    dsimp only [xFp]; unfold S X_val; norm_num
  have htFp_eq : (tFp : ℝ) / (S : ℝ) = min (alpha_val * X_val) (X_val - 1 / 2) := by
    dsimp only [tFp]; unfold S X_val alpha_val; norm_num
  exact schedA_start_elim hm hτ (x0 := X_val) (x1 := X_val) (z := X_val) le_rfl le_rfl
    (by unfold X_val; norm_num) (by dsimp only [tFp]; unfold S; omega) (by dsimp only [tFp, xFp]; unfold S; omega)
    (le_of_eq hxFp_eq) (le_of_eq hxFp_eq.symm) (by rw [hxFp_eq]; unfold X_val c_val; norm_num)
    (Or.inl ⟨by unfold cut_val X_val; norm_num, htFp_eq⟩) hge hr_ge hs_gt hend0 hendR

private lemma if_prop_none_eq_some {α : Type*} {p : Prop} [Decidable p] {x : Option α} {v : α}
    (h : (if p then none else x) = some v) : ¬ p ∧ x = some v := by
  by_cases hp : p
  · simp [hp] at h
  · simp [hp] at h; exact ⟨hp, h⟩

private lemma if_prop_false_eq_true {p : Prop} [Decidable p] {x : Bool}
    (h : (if p then false else x) = true) : ¬ p ∧ x = true := by
  by_cases hp : p
  · simp [hp] at h
  · simp [hp] at h; exact ⟨hp, h⟩

private lemma real_min_div_of_nonneg (a b c : ℝ) (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

/-- Unpacking `computeOuterCommon loN hiN eN = some c` into exact real inequalities. -/
structure OuterCommonProps (loN hiN eN : ℕ) (c : OuterCommon) : Prop where
  lo_ge : 23705600 ≤ loN
  lo_lt_hi : loN < hiN
  hi_le : hiN ≤ 26844928
  hiUp_eq : c.hiUp = divUp (hiN * S) D_OUT
  y0Up_eq : c.y0Up = divUp ((913 * D_OUT - 550 * loN) * S) (450 * D_OUT)
  y1Lo_eq : c.y1Lo = ((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT)
  q0Lo_eq : c.q0Lo = (237 * c.y1Lo) / 302
  e_ge_D : D_val ≤ (eN : ℝ) / (E_DEN : ℝ)
  e_le_C : (eN : ℝ) / (E_DEN : ℝ) ≤ C_val
  loLo_le : (c.loLo : ℝ) / (S : ℝ) ≤ (loN : ℝ) / (D_OUT : ℝ)
  hi_le_hiUp : (hiN : ℝ) / (D_OUT : ℝ) ≤ (c.hiUp : ℝ) / (S : ℝ)
  y0_le_y0Up : (T_val - w_val * ((loN : ℝ) / (D_OUT : ℝ))) / (1 - w_val) ≤ (c.y0Up : ℝ) / (S : ℝ)
  y1Lo_le_y1 : (c.y1Lo : ℝ) / (S : ℝ) ≤ (T_val - w_val * ((hiN : ℝ) / (D_OUT : ℝ))) / (1 - w_val)
  y1Lo_pos : 0 < c.y1Lo
  y0Up_pos : 0 < c.y0Up
  capLo_le_M : (c.capLo : ℝ) / (S : ℝ) ≤ D_val * (1 - K_val) * ((loN : ℝ) / (D_OUT : ℝ)) / (1 - K_val * X_val)
  p0Lo_le : (c.p0Lo : ℝ) / (S : ℝ) ≤ (L_val - eta_val) * min 1 ((c.y1Lo : ℝ) / (S : ℝ) / tB_val)
  q0Lo_le : (c.q0Lo : ℝ) / (S : ℝ) ≤ (c.y1Lo : ℝ) / (S : ℝ) * (1 - L_val / (2 * tB_val))
  q0Lo_pos : 0 < c.q0Lo
  thetaNum_pos : 642694797 * eN < 1677370000000000
  tLo_pos : 0 < (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000)
  tLo_lt_loLo : (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000) < c.loLo
  a_r_ge : EPS_FP ≤
    if 25 * c.hiUp ≥ 53 * (c.hiUp - (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))
    then (2999 * S) / 10000
    else (2999 * (25 * c.hiUp) * S) /
      (10000 * (53 * (c.hiUp - (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))))
  a_s_gt : divUp (((74 * (c.loLo - (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))) / 21) * EPS_FP) S <
    max ((7 * c.loLo + 3 * ((c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))) / 10) ((91 * c.loLo) / 106)
  a_end0 : S < max ((7 * c.loLo + 3 * ((c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))) / 10) ((91 * c.loLo) / 106) +
    (((74 * (c.loLo - (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))) / 21) *
      ((if 25 * c.hiUp ≥ 53 * (c.hiUp - (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))
        then (2999 * S) / 10000
        else (2999 * (25 * c.hiUp) * S) /
          (10000 * (53 * (c.hiUp - (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))))) - EPS_FP)) / S
  a_endR : S < linearFlowFP
    (max ((7 * c.loLo + 3 * ((c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))) / 10) ((91 * c.loLo) / 106) -
      divUp (((74 * (c.loLo - (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))) / 21) * EPS_FP) S)
    (if 25 * c.hiUp ≥ 53 * (c.hiUp - (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000))
     then (2999 * S) / 10000
     else (2999 * (25 * c.hiUp) * S) /
       (10000 * (53 * (c.hiUp - (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000)))))
    c.hiUp 361 200
  b_cap_large : (1 : ℝ) / 2 + (1 - L_val * ((c.y1Lo : ℝ) / (S : ℝ))) / (1 - L_val) < (c.capLo : ℝ) / (S : ℝ)
  b_e_large : (1 : ℝ) / 2 < (((eN : ℝ) / (E_DEN : ℝ)) * (1 - L_val + L_val * beta_val) - 1) * ((c.y1Lo : ℝ) / (S : ℝ))

lemma computeOuterCommon_sound {loN hiN eN : ℕ} {c : OuterCommon}
    (h : computeOuterCommon loN hiN eN = some c) : OuterCommonProps loN hiN eN c := by
  unfold computeOuterCommon at h
  obtain ⟨h1, h⟩ := if_prop_none_eq_some h
  obtain ⟨h2, h⟩ := if_prop_none_eq_some h
  dsimp only at h
  obtain ⟨h3, h⟩ := if_prop_none_eq_some h
  obtain ⟨h4, h⟩ := if_prop_none_eq_some h
  obtain ⟨h5, h⟩ := if_prop_none_eq_some h
  obtain ⟨h6, h⟩ := if_prop_none_eq_some h
  obtain ⟨h7, h⟩ := if_prop_none_eq_some h
  obtain ⟨h8, h⟩ := if_prop_none_eq_some h
  obtain ⟨h9, h⟩ := if_prop_none_eq_some h
  obtain ⟨h10, h⟩ := if_prop_none_eq_some h
  obtain ⟨h11, h⟩ := if_prop_none_eq_some h
  injection h with hc
  subst hc
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not,
    beq_iff_eq] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨⟨hlo_ge, hlo_lt⟩, hhi_le⟩ := h1
  obtain ⟨heD_nat, heC_nat⟩ := h2
  refine {
    lo_ge := hlo_ge
    lo_lt_hi := hlo_lt
    hi_le := hhi_le
    hiUp_eq := rfl
    y0Up_eq := rfl
    y1Lo_eq := rfl
    q0Lo_eq := rfl
    e_ge_D := by
      rw [D_val_eq_ratio, div_le_div_iff₀ D_DEN_pos E_DEN_pos]; exact_mod_cast heD_nat
    e_le_C := by
      unfold C_val; rw [div_le_div_iff₀ E_DEN_pos (by norm_num)]; exact_mod_cast heC_nat
    loLo_le := by
      have hdiv := div_le_div_of_nonneg_right (nat_div_le_real_div (loN * S) D_OUT) (le_of_lt S_pos)
      refine hdiv.trans_eq ?_; push_cast; field_simp [ne_of_gt S_pos, ne_of_gt D_OUT_pos]
    hi_le_hiUp := by
      have hup := div_le_div_of_nonneg_right (real_div_le_divUp (hiN * S) D_OUT (by unfold D_OUT; omega)) (le_of_lt S_pos)
      refine le_trans ?_ hup; push_cast; field_simp [ne_of_gt S_pos, ne_of_gt D_OUT_pos]; exact le_rfl
    y0_le_y0Up := by
      have hsub : ((913 * D_OUT - 550 * loN : ℕ) : ℝ) = 913 * (D_OUT : ℝ) - 550 * (loN : ℝ) := by
        rw [Nat.cast_sub (by unfold D_OUT; omega)]; push_cast; rfl
      have hup := div_le_div_of_nonneg_right
        (real_div_le_divUp ((913 * D_OUT - 550 * loN) * S) (450 * D_OUT) (by unfold D_OUT; omega)) (le_of_lt S_pos)
      refine le_trans ?_ hup
      unfold T_val w_val; push_cast; rw [hsub]
      field_simp [ne_of_gt S_pos, ne_of_gt D_OUT_pos]; ring_nf; exact le_rfl
    y1Lo_le_y1 := by
      have hsub : ((913 * D_OUT - 550 * hiN : ℕ) : ℝ) = 913 * (D_OUT : ℝ) - 550 * (hiN : ℝ) := by
        rw [Nat.cast_sub (by unfold D_OUT; omega)]; push_cast; rfl
      have hdiv := div_le_div_of_nonneg_right
        (nat_div_le_real_div ((913 * D_OUT - 550 * hiN) * S) (450 * D_OUT)) (le_of_lt S_pos)
      refine hdiv.trans_eq ?_
      unfold T_val w_val; push_cast; rw [hsub]
      field_simp [ne_of_gt S_pos, ne_of_gt D_OUT_pos]; ring
    y1Lo_pos := Nat.pos_of_ne_zero h3
    y0Up_pos := by
      unfold divUp
      have : 450 * D_OUT ≤ (913 * D_OUT - 550 * loN) * S + 450 * D_OUT - 1 := by
        unfold D_OUT S; omega
      exact Nat.div_pos this (by unfold D_OUT; omega)
    capLo_le_M := by
      have hdiv := div_le_div_of_nonneg_right
        (nat_div_le_real_div (1174159 * loN * S) (642609 * D_OUT)) (le_of_lt S_pos)
      refine hdiv.trans_eq ?_
      unfold D_val K_val X_val; push_cast
      field_simp [ne_of_gt S_pos, ne_of_gt D_OUT_pos]; ring
    p0Lo_le := by
      set y1Lo := ((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT)
      have h1' := div_le_div_of_nonneg_right (nat_div_le_real_div (3899 * min S ((500 * y1Lo) / 453)) 10000) (le_of_lt S_pos)
      have h2' : ((min S ((500 * y1Lo) / 453) : ℕ) : ℝ) / (S : ℝ) ≤ min 1 ((y1Lo : ℝ) / (S : ℝ) / tB_val) := by
        rw [Nat.cast_min, real_min_div_of_nonneg _ _ _ (le_of_lt S_pos), div_self (ne_of_gt S_pos)]
        refine min_le_min le_rfl ?_
        have hd := div_le_div_of_nonneg_right (nat_div_le_real_div (500 * y1Lo) 453) (le_of_lt S_pos)
        refine hd.trans_eq ?_; unfold tB_val; push_cast; ring
      have hL_eq : L_val - eta_val = 3899 / 10000 := by unfold L_val eta_val; norm_num
      rw [hL_eq]
      refine h1'.trans ?_
      have hrew : ((3899 * min S ((500 * y1Lo) / 453) : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) / (S : ℝ) =
          (3899 / 10000 : ℝ) * (((min S ((500 * y1Lo) / 453) : ℕ) : ℝ) / (S : ℝ)) := by
        rw [Nat.cast_mul]; norm_num; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left h2' (by norm_num)
    q0Lo_le := by
      set y1Lo := ((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT)
      have h1' := div_le_div_of_nonneg_right (nat_div_le_real_div (237 * y1Lo) 302) (le_of_lt S_pos)
      refine h1'.trans_eq ?_
      unfold L_val tB_val; push_cast; ring
    q0Lo_pos := h4.1
    thetaNum_pos := h4.2
    tLo_pos := h5.1
    tLo_lt_loLo := h5.2
    a_r_ge := not_lt.mp h6
    a_s_gt := h7
    a_end0 := h8
    a_endR := h9
    b_cap_large := by
      have h10r : (261 : ℝ) * (S : ℝ) < 122 * (((1174159 * loN * S) / (642609 * D_OUT) : ℕ) : ℝ) +
          78 * ((((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT) : ℕ) : ℝ) := by exact_mod_cast h10
      unfold L_val
      have hdiv := div_lt_div_of_pos_right h10r S_pos
      rw [mul_div_cancel_right₀ _ (ne_of_gt S_pos), add_div, mul_div_assoc, mul_div_assoc] at hdiv
      have hmul : (1 : ℝ) / 2 + (1 - 39 / 100 * (((((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT) : ℕ) : ℝ) / (S : ℝ))) / (1 - 39 / 100) =
          (261 - 78 * (((((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT) : ℕ) : ℝ) / (S : ℝ))) / 122 := by ring
      rw [hmul]; linarith only [hdiv]
    b_e_large := by
      obtain ⟨he1, he2⟩ := h11
      have hsub : ((237 * eN - 302 * E_DEN : ℕ) : ℝ) = 237 * (eN : ℝ) - 302 * (E_DEN : ℝ) := by
        rw [Nat.cast_sub (le_of_lt he1)]; push_cast; rfl
      have he2r : (151 : ℝ) * (E_DEN : ℝ) * (S : ℝ) <
          (237 * (eN : ℝ) - 302 * (E_DEN : ℝ)) * ((((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT) : ℕ) : ℝ) := by
        rw [← hsub]; exact_mod_cast he2
      have hdiv := div_lt_div_of_pos_right he2r (mul_pos E_DEN_pos S_pos)
      unfold L_val beta_val
      have h1' : (151 : ℝ) * (E_DEN : ℝ) * (S : ℝ) / ((E_DEN : ℝ) * (S : ℝ)) = 151 := by
        field_simp [ne_of_gt E_DEN_pos, ne_of_gt S_pos]
      have h2' : (237 * (eN : ℝ) - 302 * (E_DEN : ℝ)) *
          ((((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT) : ℕ) : ℝ) / ((E_DEN : ℝ) * (S : ℝ)) =
          302 * (((eN : ℝ) / (E_DEN : ℝ) * (1 - 39 / 100 + 39 / 100 * (203 / 453)) - 1) *
            (((((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT) : ℕ) : ℝ) / (S : ℝ))) := by
        field_simp [ne_of_gt E_DEN_pos, ne_of_gt S_pos]; ring
      rw [h1', h2'] at hdiv; linarith only [hdiv]
  }

/-- Lemma 4.1 (`lem:capB`): Under `computeOuterCommon loN hiN eN = some c`, at every arrival
step `k` where `v ≥ Q`, schedule `B`'s coupled cap satisfies `cap_B ≥ G_fn e M_lo v`. -/
theorem lem_capB {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {loN hiN eN : ℕ} {c : OuterCommon} (hcomm : computeOuterCommon loN hiN eN = some c)
    {x : ℝ} (hx_lo : (loN : ℝ) / (D_OUT : ℝ) ≤ x) (hx_hi : x ≤ (hiN : ℝ) / (D_OUT : ℝ))
    (hminA : x ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τ))
    (k : Fin τ.length)
    (hvQ : (c.q0Lo : ℝ) / (S : ℝ) ≤ (τ.take (k.1 + 1)).sum / (m : ℝ)) :
    G_fn ((eN : ℝ) / (E_DEN : ℝ)) ((c.capLo : ℝ) / (S : ℝ)) ((τ.take (k.1 + 1)).sum / (m : ℝ)) ≤
      (traceB m hm τ).caps k.1 := by
  have hp := computeOuterCommon_sound hcomm
  set e : ℝ := (eN : ℝ) / (E_DEN : ℝ)
  set Mlo : ℝ := (c.capLo : ℝ) / (S : ℝ)
  set v : ℝ := (τ.take (k.1 + 1)).sum / (m : ℝ)
  set loadsA' := loadsOf (schedA m hm) (τ.take (k.1 + 1))
  set kfrac : ℝ := (km m : ℝ) / (m : ℝ)
  set lam : ℝ := topLambda (km m) (by have := two_km_lt hm; omega) loadsA'
  have hm_pos : (0 : ℝ) < m := by positivity
  have hv_nn : 0 ≤ v := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)) hvQ
  have hk_b := k_bounds hm
  have h1kX_pos : 0 < 1 - kfrac * X_val := by
    have hk_le := hk_b.2; have hk_nn : 0 ≤ kfrac := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
    unfold K_val at hk_le; unfold X_val; nlinarith
  -- Goal: max (D_val * v) (min (e * v) Mlo) ≤ min (C_val * v) (max (D_val * v) (D_val * lam / (1 - kfrac * X_val)))
  change G_fn e Mlo v ≤ coupledCapB m hm loadsA' v
  unfold coupledCapB
  refine le_min (G_fn_le_C hp.e_le_C hv_nn) ?_
  unfold G_fn
  refine max_le (le_max_left _ _) ?_
  refine le_trans ?_ (le_max_right _ _)
  -- Suffices to show min (e * v) Mlo ≤ D_val * lam / (1 - kfrac * X_val)
  by_cases hnf : nonfullCount x loadsA' ≤ km m
  · -- Case 1: At least (1 - k) m machines in loadsA' have load ≥ x -> lam ≥ (1 - k) * x -> D * lam / (1 - k X) ≥ Mlo!
    refine (min_le_right _ _).trans (hp.capLo_le_M.trans ?_)
    have hlam_ge : (1 - kfrac) * x ≤ lam := by
      dsimp only [lam, kfrac]
      unfold topLambda
      rw [le_div_iff₀ hm_pos]
      have h1 : (1 - (km m : ℝ) / (m : ℝ)) * x * (m : ℝ) = ((m - km m : ℕ) : ℝ) * x := by
        rw [Nat.cast_sub (by have := two_km_lt hm; omega)]
        field_simp [ne_of_gt hm_pos]
      rw [h1]
      calc ((m - km m : ℕ) : ℝ) * x = ∑ _i : Fin (m - km m), x := by simp
        _ ≤ ∑ i : Fin (m - km m), sortedLoads loadsA' ⟨km m + i.1, by omega⟩ :=
            Finset.sum_le_sum (fun i _ => ge_of_nonfullCount_le x loadsA' _ (by simp; omega))
    have hratio : (1 - K_val) / (1 - K_val * X_val) ≤ (1 - kfrac) / (1 - kfrac * X_val) := by
      have h1KX_pos : 0 < 1 - K_val * X_val := by unfold K_val X_val; norm_num
      rw [div_le_div_iff₀ h1KX_pos h1kX_pos]
      have hX_lt1 : X_val < 1 := by unfold X_val; norm_num
      nlinarith [hk_b.2]
    have hx_nn : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt D_OUT_pos)) hx_lo
    have hD_nn : 0 ≤ D_val := le_of_lt D_val_pos
    calc D_val * (1 - K_val) * ((loN : ℝ) / (D_OUT : ℝ)) / (1 - K_val * X_val)
        ≤ D_val * (1 - K_val) * x / (1 - K_val * X_val) := by
            have h1KX_pos : 0 < 1 - K_val * X_val := by unfold K_val X_val; norm_num
            have h1K_nn : 0 ≤ 1 - K_val := by unfold K_val; norm_num
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lo (mul_nonneg hD_nn h1K_nn)) (le_of_lt h1KX_pos)
      _ = D_val * x * ((1 - K_val) / (1 - K_val * X_val)) := by ring
      _ ≤ D_val * x * ((1 - kfrac) / (1 - kfrac * X_val)) :=
            mul_le_mul_of_nonneg_left hratio (mul_nonneg hD_nn hx_nn)
      _ = D_val * ((1 - kfrac) * x) / (1 - kfrac * X_val) := by ring
      _ ≤ D_val * lam / (1 - kfrac * X_val) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_ge hD_nn) (le_of_lt h1kX_pos)
  · -- Case 2: A has not yet reached r_A = k -> D * lam / (1 - k X) ≥ e * v, else mu > t contradicts a_start!
    push Not at hnf
    refine (min_le_left _ _).trans ?_
    by_contra hlt_ev
    push Not at hlt_ev
    -- Express lam = v - kfrac * μ
    set μ := bottomMean (km m) (by have := two_km_lt hm; omega) loadsA'
    have hlam_eq : lam = v - kfrac * μ := by
      have hsum_eq := bottom_plus_top_eq_sum (km m) (by have := two_km_lt hm; omega) loadsA'
      rw [loadsOf_sum] at hsum_eq
      dsimp only [lam, v, kfrac, μ, topLambda, bottomMean]
      have hkm_ne : (km m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (km_pos hm))
      field_simp [ne_of_gt hm_pos, hkm_ne]
      linarith
    change D_val * lam / (1 - kfrac * X_val) < e * v at hlt_ev
    rw [hlam_eq] at hlt_ev
    have hk_pos : 0 < kfrac := div_pos (Nat.cast_pos.mpr (km_pos hm)) hm_pos
    have hμ_gt : (1 - e * (1 - kfrac * X_val) / D_val) / kfrac * v < μ := by
      have h1 : D_val * (v - kfrac * μ) < e * v * (1 - kfrac * X_val) := (div_lt_iff₀ h1kX_pos).mp hlt_ev
      have h2 : v * (D_val - e * (1 - kfrac * X_val)) < D_val * kfrac * μ := by linarith
      have h3 := (div_lt_iff₀ (mul_pos D_val_pos hk_pos)).mpr (by linarith : v * (D_val - e * (1 - kfrac * X_val)) < μ * (D_val * kfrac))
      refine lt_of_eq_of_lt ?_ h3
      field_simp [ne_of_gt D_val_pos, ne_of_gt hk_pos]
    -- Show (1 - e * (1 - (K - eta) * X) / D) / (K - eta) * (q0Lo / S) ≤ (1 - e * (1 - kfrac * X) / D) / kfrac * v
    have hcoef_mono : (1 - e * (1 - (K_val - eta_val) * X_val) / D_val) / (K_val - eta_val) ≤
        (1 - e * (1 - kfrac * X_val) / D_val) / kfrac := by
      have hKeta_pos : 0 < K_val - eta_val := by unfold K_val eta_val; norm_num
      have he_ge_D : D_val ≤ e := hp.e_ge_D
      have hdiff : (1 - e * (1 - kfrac * X_val) / D_val) / kfrac -
          (1 - e * (1 - (K_val - eta_val) * X_val) / D_val) / (K_val - eta_val) =
          (e - D_val) * (kfrac - (K_val - eta_val)) / (D_val * kfrac * (K_val - eta_val)) := by
        field_simp [ne_of_gt D_val_pos, ne_of_gt hk_pos, ne_of_gt hKeta_pos]; ring
      have hnn : 0 ≤ (e - D_val) * (kfrac - (K_val - eta_val)) / (D_val * kfrac * (K_val - eta_val)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith [hk_b.1]))
          (le_of_lt (mul_pos (mul_pos D_val_pos hk_pos) hKeta_pos))
      linarith
    set tLo := (c.q0Lo * (1677370000000000 - 642694797 * eN)) / (2999 * 167737 * 1000000)
    have htLo_le : (tLo : ℝ) / (S : ℝ) ≤
        (1 - e * (1 - (K_val - eta_val) * X_val) / D_val) / (K_val - eta_val) * ((c.q0Lo : ℝ) / (S : ℝ)) := by
      have hsub : ((1677370000000000 - 642694797 * eN : ℕ) : ℝ) = 1677370000000000 - 642694797 * (eN : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hp.thetaNum_pos)]; push_cast; rfl
      have hdiv := div_le_div_of_nonneg_right
        (nat_div_le_real_div (c.q0Lo * (1677370000000000 - 642694797 * eN)) (2999 * 167737 * 1000000))
        (le_of_lt S_pos)
      refine hdiv.trans_eq ?_
      dsimp only [e]; unfold K_val eta_val X_val D_val E_DEN
      push_cast; rw [hsub]
      field_simp [ne_of_gt S_pos]; ring
    have hcoef_pos : 0 < (1 - e * (1 - (K_val - eta_val) * X_val) / D_val) / (K_val - eta_val) := by
      have hsub : ((1677370000000000 - 642694797 * eN : ℕ) : ℝ) = 1677370000000000 - 642694797 * (eN : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hp.thetaNum_pos)]; push_cast; rfl
      have hnum_pos : (0 : ℝ) < 1677370000000000 - 642694797 * (eN : ℝ) := by
        rw [← hsub]; exact Nat.cast_pos.mpr (by have := hp.thetaNum_pos; omega)
      have heq : (1 - e * (1 - (K_val - eta_val) * X_val) / D_val) / (K_val - eta_val) =
          (1677370000000000 - 642694797 * (eN : ℝ)) / (2999 * 167737 * 1000000) := by
        dsimp only [e]; unfold K_val eta_val X_val D_val E_DEN; ring
      rw [heq]; positivity
    have hμ_ge_tLo : (tLo : ℝ) / (S : ℝ) ≤ μ := by
      have h1 : (1 - e * (1 - (K_val - eta_val) * X_val) / D_val) / (K_val - eta_val) * ((c.q0Lo : ℝ) / (S : ℝ)) ≤
          (1 - e * (1 - kfrac * X_val) / D_val) / kfrac * v :=
        mul_le_mul hcoef_mono hvQ (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)) (le_of_lt (lt_of_lt_of_le hcoef_pos hcoef_mono))
      linarith
    -- At any time tb with nonfullCount x = km m, we must have k + 1 ≤ tb, so bottomMean (states tb) ≥ μ ≥ tLo / S!
    have hhiUp_lt_c : (c.hiUp : ℝ) / (S : ℝ) < c_val := by
      have h1 : (c.hiUp : ℝ) ≤ (hiN * S + D_OUT - 1 : ℕ) / (D_OUT : ℝ) := by
        rw [hp.hiUp_eq]; unfold divUp; exact nat_div_le_real_div _ _
      have hhi_r : (hiN : ℝ) ≤ 26844928 := by exact_mod_cast hp.hi_le
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt S_pos)
      have hsub : ((hiN * S + D_OUT - 1 : ℕ) : ℝ) ≤ (hiN : ℝ) * (S : ℝ) + (D_OUT : ℝ) := by
        have : hiN * S + D_OUT - 1 ≤ hiN * S + D_OUT := Nat.sub_le _ _
        exact_mod_cast this
      have h3 : ((hiN * S + D_OUT - 1 : ℕ) : ℝ) / (D_OUT : ℝ) / (S : ℝ) ≤
          (hiN : ℝ) / (D_OUT : ℝ) + 1 / (S : ℝ) := by
        have hle := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsub (le_of_lt D_OUT_pos)) (le_of_lt S_pos)
        refine hle.trans_eq ?_; field_simp [ne_of_gt D_OUT_pos, ne_of_gt S_pos]
      have h4 : (26844928 : ℝ) / (D_OUT : ℝ) + 1 / (S : ℝ) < c_val := by
        unfold D_OUT S c_val; norm_num
      have h5 : (hiN : ℝ) / (D_OUT : ℝ) ≤ 26844928 / (D_OUT : ℝ) :=
        div_le_div_of_nonneg_right hhi_r (le_of_lt D_OUT_pos)
      linarith
    have hhi_lt_1 : (hiN : ℝ) / (D_OUT : ℝ) < 1 := by
      have hhi_r : (hiN : ℝ) ≤ 26844928 := by exact_mod_cast hp.hi_le
      have h1 : (26844928 : ℝ) / (D_OUT : ℝ) < 1 := by unfold D_OUT; norm_num
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hhi_r (le_of_lt D_OUT_pos)) h1
    refine schedA_start_elim hm hτ hx_lo hx_hi hhi_lt_1 hp.tLo_pos hp.tLo_lt_loLo
      hp.loLo_le hp.hi_le_hiUp hhiUp_lt_c (Or.inr ?_) hminA hp.a_r_ge hp.a_s_gt hp.a_end0 hp.a_endR
    intro tb htb_le htb_eq
    have hk_le_tb : k.1 + 1 ≤ tb := by
      by_contra hgt; push Not at hgt
      have hanti := trace_nonfull_anti (traceA m hm τ) hτ.1 x (le_of_lt hgt) (by omega)
      change nonfullCount x loadsA' ≤ nonfullCount x ((traceA m hm τ).states tb) at hanti
      omega
    have hbm_mono : μ ≤ bottomMean (km m) (by have := two_km_lt hm; omega) ((traceA m hm τ).states tb) := by
      unfold bottomMean
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun i _ =>
        sortedLoads_mono_of_le (trace_mono (traceA m hm τ) hτ.1 hk_le_tb htb_le) _)
    exact hμ_ge_tLo.trans hbm_mono

/-- Elementary Taylor bound `exp(C * δ) ≤ 1 + C * δ + 3 * δ^2` for `0 ≤ δ ≤ L`. -/
lemma exp_C_mul_le_quad {δ : ℝ} (h0 : 0 ≤ δ) (hL : δ ≤ L_val) :
    Real.exp (C_val * δ) ≤ 1 + C_val * δ + 3 * δ ^ 2 := by
  have hx0 : 0 ≤ C_val * δ := mul_nonneg (le_of_lt C_val_pos) h0
  have hx1 : C_val * δ ≤ 1 := by
    have : C_val * L_val ≤ 1 := by unfold C_val L_val; norm_num
    nlinarith [C_val_pos]
  have hbound := Real.exp_bound (x := C_val * δ) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 4) (by omega)
  have hle : Real.exp (C_val * δ) ≤
      (∑ k ∈ Finset.range 4, (C_val * δ) ^ k / (k.factorial : ℝ)) +
      (C_val * δ) ^ 4 * (5 / ((4 : ℕ).factorial * 4 : ℝ)) := by
    have h1 := (abs_le.mp hbound).2
    rw [abs_of_nonneg hx0] at h1
    linarith
  have hsum : (∑ k ∈ Finset.range 4, (C_val * δ) ^ k / (k.factorial : ℝ)) +
      (C_val * δ) ^ 4 * (5 / ((4 : ℕ).factorial * 4 : ℝ)) =
      1 + C_val * δ + δ ^ 2 * (C_val ^ 2 / 2 + C_val ^ 3 * δ / 6 + C_val ^ 4 * δ ^ 2 * (5 / 96)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    ring
  rw [hsum] at hle
  have hcoef : C_val ^ 2 / 2 + C_val ^ 3 * δ / 6 + C_val ^ 4 * δ ^ 2 * (5 / 96) ≤ 3 := by
    have h1 : C_val ^ 2 / 2 + C_val ^ 3 * L_val / 6 + C_val ^ 4 * L_val ^ 2 * (5 / 96) ≤ 3 := by
      unfold C_val L_val; norm_num
    have hδ2 : δ ^ 2 ≤ L_val ^ 2 := by nlinarith
    have hC3 : 0 ≤ C_val ^ 3 := by unfold C_val; norm_num
    have hC4 : 0 ≤ C_val ^ 4 := by unfold C_val; norm_num
    nlinarith
  nlinarith [sq_nonneg δ]

/-- Helper for `lem_B_start_extra`: basic parameter bounds and large-job/cap properties
for schedule `B` critical crossings with `r ≤ l`. -/
private lemma lem_B_crit_large_and_cap {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {loN hiN eN : ℕ} {c : OuterCommon} (hcomm : computeOuterCommon loN hiN eN = some c)
    {x : ℝ} (hx_lo : (loN : ℝ) / (D_OUT : ℝ) ≤ x) (hx_hi : x ≤ (hiN : ℝ) / (D_OUT : ℝ))
    (hminA : x ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τ))
    (hminB : (T_val - w_val * x) / (1 - w_val) ≤ vecMinLoad (by omega) (loadsOf (schedB m hm) τ)) :
    let y : ℝ := (T_val - w_val * x) / (1 - w_val)
    let y0R : ℝ := (c.y0Up : ℝ) / (S : ℝ)
    let eR : ℝ := (eN : ℝ) / (E_DEN : ℝ)
    let Mlo : ℝ := (c.capLo : ℝ) / (S : ℝ)
    let q0R : ℝ := (c.q0Lo : ℝ) / (S : ℝ)
    ((c.y1Lo : ℝ) / (S : ℝ) ≤ y) ∧ (y ≤ y0R) ∧ ((1 : ℝ) / 2 < y) ∧ (0 < y) ∧
    (y0R ≤ 1001 / 1000) ∧ (y0R < Mlo) ∧ (y0R / D_val < q0R) ∧
    (∀ k : Fin τ.length, nonfullCount y ((traceB m hm τ).states k.1) ≤ lm m →
      isCrossingStep (traceB m hm τ) y k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1) →
      G_fn eR Mlo ((τ.take (k.1 + 1)).sum / (m : ℝ)) ≤ (traceB m hm τ).caps k.1) ∧
    (∀ k : Fin τ.length, nonfullCount y ((traceB m hm τ).states k.1) ≤ lm m →
      isCrossingStep (traceB m hm τ) y k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1) →
      (1 : ℝ) / 2 < τ.get k) := by
  intro y y0R eR Mlo q0R
  have hp := computeOuterCommon_sound hcomm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hl_b := l_bounds hm
  set l : ℝ := (lm m : ℝ) / (m : ℝ)
  have hy_ge_y1 : (c.y1Lo : ℝ) / (S : ℝ) ≤ y := by
    refine hp.y1Lo_le_y1.trans ?_
    dsimp only [y]; unfold w_val
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hy_le_y0 : y ≤ y0R := by
    refine le_trans ?_ hp.y0_le_y0Up
    dsimp only [y]; unfold w_val
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hy1_gt_half : (1 : ℝ) / 2 < (c.y1Lo : ℝ) / (S : ℝ) := by
    have h1 := hp.b_e_large
    have heC := hp.e_le_C
    have hcoef_le : eR * (1 - L_val + L_val * beta_val) - 1 ≤ 1 := by
      unfold C_val at heC; unfold L_val beta_val; dsimp only [eR]; linarith
    have hy1_nn : 0 ≤ (c.y1Lo : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
    change (1 : ℝ) / 2 < (eR * (1 - L_val + L_val * beta_val) - 1) * ((c.y1Lo : ℝ) / (S : ℝ)) at h1
    nlinarith
  have hy_gt_half : (1 : ℝ) / 2 < y := lt_of_lt_of_le hy1_gt_half hy_ge_y1
  have hy_pos : 0 < y := by linarith
  have hy0R_le : y0R ≤ 1001 / 1000 := by
    have h2 : c.y0Up ≤ ((913 * D_OUT - 550 * 23705600) * S + 450 * D_OUT - 1) / (450 * D_OUT) := by
      rw [hp.y0Up_eq]; unfold divUp
      apply Nat.div_le_div_right
      have := hp.lo_ge
      have hsub_le : 913 * D_OUT - 550 * loN ≤ 913 * D_OUT - 550 * 23705600 := by omega
      have hmul_le := Nat.mul_le_mul_right S hsub_le
      omega
    have h3 : ((913 * D_OUT - 550 * 23705600) * S + 450 * D_OUT - 1) / (450 * D_OUT) ≤ (1001 * S) / 1000 := by
      unfold D_OUT S; omega
    have h4 : (c.y0Up : ℝ) ≤ (1001 * S / 1000 : ℕ) := by exact_mod_cast h2.trans h3
    dsimp only [y0R]; rw [div_le_iff₀ S_pos]
    have h5 : ((1001 * S / 1000 : ℕ) : ℝ) = (1001 / 1000 : ℝ) * (S : ℝ) := by unfold S; norm_num
    linarith
  have hMlo_gt_y0R : y0R < Mlo := by
    have h1 := hp.b_cap_large
    have h2 : (c.y1Lo : ℝ) / (S : ℝ) ≤ 1001 / 1000 := hy_ge_y1.trans (hy_le_y0.trans hy0R_le)
    unfold L_val at h1
    change (1 : ℝ) / 2 + (1 - 39 / 100 * ((c.y1Lo : ℝ) / (S : ℝ))) / (1 - 39 / 100) < Mlo at h1
    have hsimp : (1 : ℝ) / 2 + (1 - 39 / 100 * ((c.y1Lo : ℝ) / (S : ℝ))) / (1 - 39 / 100) =
        1305 / 610 - 39 / 61 * ((c.y1Lo : ℝ) / (S : ℝ)) := by ring
    linarith only [h1, hsimp, h2, hy0R_le]
  have hy0_div_D_lt_q0 : y0R / D_val < q0R := by
    have hy1_ge_num : ((913 * D_OUT - 550 * 26844928) * S) / (450 * D_OUT) ≤ c.y1Lo := by
      rw [hp.y1Lo_eq]; apply Nat.div_le_div_right
      have := hp.hi_le
      have hsub_le : 913 * D_OUT - 550 * 26844928 ≤ 913 * D_OUT - 550 * hiN := by omega
      exact Nat.mul_le_mul_right S hsub_le
    have hq0_ge_num : (67 * S) / 100 ≤ c.q0Lo := by
      rw [hp.q0Lo_eq]
      have hmin_y1 : (86 * S) / 100 ≤ c.y1Lo :=
        le_trans (by unfold D_OUT S; omega) hy1_ge_num
      have : (67 * S) / 100 ≤ (237 * ((86 * S) / 100)) / 302 := by unfold S; omega
      exact this.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 237 hmin_y1))
    have hq0R_ge : (67 / 100 : ℝ) ≤ q0R := by
      have h1 : ((67 * S / 100 : ℕ) : ℝ) ≤ (c.q0Lo : ℝ) := by exact_mod_cast hq0_ge_num
      dsimp only [q0R]; rw [le_div_iff₀ S_pos]
      have h2 : ((67 * S / 100 : ℕ) : ℝ) = (67 / 100 : ℝ) * (S : ℝ) := by unfold S; norm_num
      linarith
    have hcmp : (1001 / 1000 : ℝ) / D_val < 67 / 100 := by unfold D_val; norm_num
    have hdiv := div_le_div_of_nonneg_right hy0R_le (le_of_lt D_val_pos)
    linarith
  have hB_crit_v_ge : ∀ k : Fin τ.length,
      nonfullCount y ((traceB m hm τ).states k.1) ≤ lm m →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1) →
      q0R ≤ (τ.take (k.1 + 1)).sum / (m : ℝ) ∧
      (1 - l + l * beta_val) * sortedLoads ((traceB m hm τ).states k.1) ⟨lm m, by have := two_lm_lt hm; omega⟩ ≤
        (τ.take (k.1 + 1)).sum / (m : ℝ) := by
    intro k hnf hcrit
    set a := sortedLoads ((traceB m hm τ).states k.1) ⟨lm m, by have := two_lm_lt hm; omega⟩
    have ha_ge_y : y ≤ a := ge_of_nonfullCount_le y _ _ hnf
    have hv_bef : (1 - l + l * beta_val) * a ≤ (τ.take k.1).sum / (m : ℝ) := by
      have hsum_eq := bottom_plus_top_eq_sum (lm m) (by have := two_lm_lt hm; omega) ((traceB m hm τ).states k.1)
      rw [traceB_sum] at hsum_eq
      have hbot : (lm m : ℝ) * (beta_val * a) ≤
          ∑ i : Fin (lm m), sortedLoads ((traceB m hm τ).states k.1) ⟨i.1, by have := two_lm_lt hm; omega⟩ := by
        unfold isCritical bottomMean at hcrit
        have hlm_pos : (0 : ℝ) < lm m := Nat.cast_pos.mpr (lm_pos hm)
        have h1 : beta_val * sortedLoads ((traceB m hm τ).states k.1) ⟨2 * lm m, two_lm_lt hm⟩ * (lm m : ℝ) <
            ∑ i : Fin (lm m), sortedLoads ((traceB m hm τ).states k.1) ⟨i.1, by have := two_lm_lt hm; omega⟩ := by
          rwa [gt_iff_lt, lt_div_iff₀ hlm_pos] at hcrit
        have ha_le : a ≤ sortedLoads ((traceB m hm τ).states k.1) ⟨2 * lm m, two_lm_lt hm⟩ :=
          sortedLoads_monotone _ (by change lm m ≤ 2 * lm m; omega)
        have hβ_pos : (0 : ℝ) < beta_val := by unfold beta_val; norm_num
        have h2 : beta_val * a * (lm m : ℝ) ≤
            beta_val * sortedLoads ((traceB m hm τ).states k.1) ⟨2 * lm m, two_lm_lt hm⟩ * (lm m : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le (le_of_lt hβ_pos)) (le_of_lt hlm_pos)
        linarith only [h1, h2]
      have htop : ((m - lm m : ℕ) : ℝ) * a ≤
          ∑ i : Fin (m - lm m), sortedLoads ((traceB m hm τ).states k.1) ⟨lm m + i.1, by omega⟩ := by
        calc ((m - lm m : ℕ) : ℝ) * a = ∑ _i : Fin (m - lm m), a := by simp
          _ ≤ _ := Finset.sum_le_sum (fun i _ =>
              sortedLoads_monotone _ (by change lm m ≤ lm m + i.1; omega))
      rw [Nat.cast_sub (by have := two_lm_lt hm; omega)] at htop
      rw [le_div_iff₀ hm_pos]
      have hmul : (1 - l + l * beta_val) * a * (m : ℝ) =
          ((m : ℝ) - (lm m : ℝ)) * a + (lm m : ℝ) * (beta_val * a) := by
        dsimp only [l]; field_simp [ne_of_gt hm_pos]
      linarith only [hsum_eq, hbot, htop, hmul]
    have hv_aft : (τ.take k.1).sum / (m : ℝ) ≤ (τ.take (k.1 + 1)).sum / (m : ℝ) := by
      have htake : τ.take (k.1 + 1) = τ.take k.1 ++ [τ.get k] := by
        rw [List.take_add_one, List.getElem?_eq_getElem k.2]; simp [List.get_eq_getElem]
      rw [htake, List.sum_append, List.sum_singleton]
      have hp_pos : 0 < τ.get k := hτ.1 (τ.get k) (List.get_mem τ k)
      exact div_le_div_of_nonneg_right (by linarith only [hp_pos]) (le_of_lt hm_pos)
    have h1l_ge : 1 - L_val / (2 * tB_val) ≤ 1 - l + l * beta_val := by
      have hβ : 1 - beta_val = 1 / (2 * tB_val) := by unfold beta_val tB_val; norm_num
      have hrew : 1 - l + l * beta_val = 1 - l * (1 - beta_val) := by ring
      rw [hrew, hβ]
      have hl_le := hl_b.2
      have h2tB : (2 * tB_val : ℝ) = 453 / 250 := by unfold tB_val; norm_num
      rw [h2tB]; linarith only [hl_le]
    have hQ_le : q0R ≤ (1 - l + l * beta_val) * a := by
      have h1 := hp.q0Lo_le
      have h1l_nn : 0 ≤ 1 - L_val / (2 * tB_val) := by unfold L_val tB_val; norm_num
      have hy1_nn : 0 ≤ (c.y1Lo : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
      have hmul : (1 - L_val / (2 * tB_val)) * ((c.y1Lo : ℝ) / (S : ℝ)) ≤ (1 - l + l * beta_val) * a :=
        mul_le_mul h1l_ge (hy_ge_y1.trans ha_ge_y) hy1_nn (h1l_nn.trans h1l_ge)
      linarith only [h1, hmul]
    exact ⟨hQ_le.trans (hv_bef.trans hv_aft), hv_bef.trans hv_aft⟩
  have hB_crit_cap : ∀ k : Fin τ.length,
      nonfullCount y ((traceB m hm τ).states k.1) ≤ lm m →
      isCrossingStep (traceB m hm τ) y k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1) →
      G_fn eR Mlo ((τ.take (k.1 + 1)).sum / (m : ℝ)) ≤ (traceB m hm τ).caps k.1 := by
    intro k hnf _ hcrit
    exact lem_capB hm hτ hcomm hx_lo hx_hi hminA k (hB_crit_v_ge k hnf hcrit).1
  have hB_crit_large : ∀ k : Fin τ.length,
      nonfullCount y ((traceB m hm τ).states k.1) ≤ lm m →
      isCrossingStep (traceB m hm τ) y k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1) →
      (1 : ℝ) / 2 < τ.get k := by
    intro k hnf hcr hcrit
    set a := sortedLoads ((traceB m hm τ).states k.1) ⟨lm m, by have := two_lm_lt hm; omega⟩
    have ha_ge_y : y ≤ a := ge_of_nonfullCount_le y _ _ hnf
    have hrej := critical_crossing_rejected (traceB m hm τ) hτ.1 y k.2 hnf hcr hcrit
    have hcap := hB_crit_cap k hnf hcr hcrit
    have hv_ge := (hB_crit_v_ge k hnf hcrit).2
    have ha_le : a ≤ (1 - L_val * ((c.y1Lo : ℝ) / (S : ℝ))) / (1 - L_val) := by
      have hsum_end := bottom_plus_top_eq_sum (lm m) (by have := two_lm_lt hm; omega) ((traceB m hm τ).states τ.length)
      rw [traceB_sum, List.take_length] at hsum_end
      have hbot_end : (lm m : ℝ) * y ≤
          ∑ i : Fin (lm m), sortedLoads ((traceB m hm τ).states τ.length) ⟨i.1, by have := two_lm_lt hm; omega⟩ := by
        calc (lm m : ℝ) * y = ∑ _i : Fin (lm m), y := by simp
          _ ≤ _ := Finset.sum_le_sum (fun i _ => hminB.trans (by
              simpa [traceB, sortedLoads] using vecMinLoad_le (by omega) (loadsOf (schedB m hm) τ)
                (Tuple.sort (loadsOf (schedB m hm) τ) ⟨i.1, by have := two_lm_lt hm; omega⟩)))
      have htop_end : ((m - lm m : ℕ) : ℝ) * a ≤
          ∑ i : Fin (m - lm m), sortedLoads ((traceB m hm τ).states τ.length) ⟨lm m + i.1, by omega⟩ := by
        calc ((m - lm m : ℕ) : ℝ) * a = ∑ _i : Fin (m - lm m), a := by simp
          _ ≤ _ := Finset.sum_le_sum (fun i _ => by
              have h1 := sortedLoads_monotone ((traceB m hm τ).states k.1)
                (show (⟨lm m, by have := two_lm_lt hm; omega⟩ : Fin m) ≤ ⟨lm m + i.1, by omega⟩ by change lm m ≤ lm m + i.1; omega)
              have h2 := sortedLoads_mono_of_le (trace_mono (traceB m hm τ) hτ.1 (le_of_lt k.2) le_rfl) ⟨lm m + i.1, by omega⟩
              exact h1.trans h2)
      rw [Nat.cast_sub (by have := two_lm_lt hm; omega)] at htop_end
      have hsum_le_m : τ.sum ≤ (m : ℝ) := (div_le_iff₀ hm_pos).mp hτ.2.1 |> fun h => by linarith
      have hl_ineq : l * y + (1 - l) * a ≤ 1 := by
        dsimp only [l]
        have hmul : (lm m : ℝ) * y + ((m : ℝ) - (lm m : ℝ)) * a ≤ (m : ℝ) := by linarith
        have := div_le_div_of_nonneg_right hmul (le_of_lt hm_pos)
        field_simp [ne_of_gt hm_pos] at this ⊢; linarith
      have ha_le_l : a ≤ (1 - l * y) / (1 - l) := by
        have h1l_pos : 0 < 1 - l := by unfold L_val at hl_b; linarith [hl_b.2]
        rw [le_div_iff₀ h1l_pos]; linarith
      have hy_le_1 : y ≤ 1 := by
        have hmin_avg : vecMinLoad (by omega) (loadsOf (schedB m hm) τ) ≤ τ.sum / (m : ℝ) := by
          rw [← loadsOf_sum (schedB m hm) τ]; exact vecMinLoad_le_avg (by omega) _
        linarith [hτ.2.1]
      have hmono_l : (1 - l * y) / (1 - l) ≤ (1 - L_val * y) / (1 - L_val) := by
        have h1l_pos : 0 < 1 - l := by unfold L_val at hl_b; linarith [hl_b.2]
        have h1L_pos : 0 < 1 - L_val := by unfold L_val; norm_num
        rw [div_le_div_iff₀ h1l_pos h1L_pos]
        nlinarith [hl_b.2]
      have hmono_y : (1 - L_val * y) / (1 - L_val) ≤ (1 - L_val * ((c.y1Lo : ℝ) / (S : ℝ))) / (1 - L_val) := by
        have h1L_pos : 0 < 1 - L_val := by unfold L_val; norm_num
        have hL_nn : 0 ≤ L_val := by unfold L_val; norm_num
        exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt h1L_pos)
      exact ha_le_l.trans (hmono_l.trans hmono_y)
    have hmin_le_cap : min (eR * ((τ.take (k.1 + 1)).sum / (m : ℝ))) Mlo ≤ (traceB m hm τ).caps k.1 :=
      (le_max_right _ _).trans hcap
    rcases min_cases (eR * ((τ.take (k.1 + 1)).sum / (m : ℝ))) Mlo with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hmin_le_cap
      have h1l_ge : 1 - L_val + L_val * beta_val ≤ 1 - l + l * beta_val := by
        unfold beta_val; linarith only [hl_b.2]
      have he_pos : 0 < eR := lt_of_lt_of_le D_val_pos hp.e_ge_D
      have hcoef_pos : 0 < eR * (1 - L_val + L_val * beta_val) - 1 := by
        have h1 := hp.b_e_large
        have hy1_pos : 0 < (c.y1Lo : ℝ) / (S : ℝ) := div_pos (Nat.cast_pos.mpr hp.y1Lo_pos) S_pos
        change (1 : ℝ) / 2 < (eR * (1 - L_val + L_val * beta_val) - 1) * ((c.y1Lo : ℝ) / (S : ℝ)) at h1
        nlinarith only [h1, hy1_pos]
      have hbe := hp.b_e_large
      change (traceB m hm τ).caps k.1 < a + τ.get k at hrej
      change (1 - l + l * beta_val) * a ≤ (τ.take (k.1 + 1)).sum / (m : ℝ) at hv_ge
      have ha_nn : 0 ≤ a := le_of_lt (lt_of_lt_of_le hy_pos ha_ge_y)
      have hv1 : (1 - L_val + L_val * beta_val) * a ≤ (τ.take (k.1 + 1)).sum / (m : ℝ) :=
        (mul_le_mul_of_nonneg_right h1l_ge ha_nn).trans hv_ge
      have hv2 : eR * ((1 - L_val + L_val * beta_val) * a) ≤ eR * ((τ.take (k.1 + 1)).sum / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hv1 (le_of_lt he_pos)
      have hv3 : (eR * (1 - L_val + L_val * beta_val) - 1) * ((c.y1Lo : ℝ) / (S : ℝ)) ≤
          (eR * (1 - L_val + L_val * beta_val) - 1) * a :=
        mul_le_mul_of_nonneg_left (hy_ge_y1.trans ha_ge_y) (le_of_lt hcoef_pos)
      change (1 : ℝ) / 2 < (eR * (1 - L_val + L_val * beta_val) - 1) * ((c.y1Lo : ℝ) / (S : ℝ)) at hbe
      linarith only [hrej, hmin_le_cap, hv2, hv3, hbe]
    · rw [hmin] at hmin_le_cap
      have hbc := hp.b_cap_large
      change (traceB m hm τ).caps k.1 < a + τ.get k at hrej
      change (1 : ℝ) / 2 + (1 - L_val * ((c.y1Lo : ℝ) / (S : ℝ))) / (1 - L_val) < Mlo at hbc
      linarith only [hrej, hmin_le_cap, ha_le, hbc]
  exact ⟨hy_ge_y1, hy_le_y0, hy_gt_half, hy_pos, hy0R_le, hMlo_gt_y0R, hy0_div_D_lt_q0, hB_crit_cap, hB_crit_large⟩

/-- Evolution helper for `lem_B_start_extra`: propagates the extra-omitted-rank bound `eq:br`
from `tB_start` to any subsequent time `t ∈ [tB_start, τ.length]`. -/
private lemma lem_B_evol_to_t {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {y y0R eR Mlo q0R p0R P Q : ℝ}
    (hy_pos : 0 < y) (hy_le_y0 : y ≤ y0R) (hp_eD : D_val ≤ eR)
    (hMlo_gt_y0R : y0R < Mlo) (hy0_div_D_lt_q0 : y0R / D_val < q0R)
    (hP_ge_p0 : p0R ≤ P) (hQ_ge_q0 : q0R ≤ Q)
    {tB_start : ℕ} (hum_le_lm : nonfullCount y ((traceB m hm τ).states tB_start) ≤ lm m)
    (hall_critB : ∀ k : Fin τ.length, tB_start ≤ k.1 → isCrossingStep (traceB m hm τ) y k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1))
    (hB_crit_cap : ∀ k : Fin τ.length, nonfullCount y ((traceB m hm τ).states k.1) ≤ lm m →
      isCrossingStep (traceB m hm τ) y k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1) →
      G_fn eR Mlo ((τ.take (k.1 + 1)).sum / (m : ℝ)) ≤ (traceB m hm τ).caps k.1)
    (hbstart :
      let um := nonfullCount y ((traceB m hm τ).states tB_start)
      let dm := (195 * m) / 1000
      y / D_val < potF (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega)
        ((traceB m hm τ).states tB_start) ∧
      transitT y eR Mlo Q + max 0 (P - (um : ℝ) / (m : ℝ) - eta_val) ≤
        transitT y eR Mlo (potF (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega)
          ((traceB m hm τ).states tB_start)))
    (t : ℕ) (ht1 : tB_start ≤ t) (ht2 : t ≤ τ.length) :
    let rm := nonfullCount y ((traceB m hm τ).states t)
    let dm := (195 * m) / 1000
    y0R / D_val < potF (lm m) y (rm + dm) (by
      have h1 := trace_nonfull_anti (traceB m hm τ) hτ.1 y ht1 ht2
      dsimp only [rm, dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states t) ∧
    transitT y0R eR Mlo q0R + max 0 (p0R - (rm : ℝ) / (m : ℝ) - eta_val) ≤
      transitT y0R eR Mlo (potF (lm m) y (rm + dm) (by
        have h1 := trace_nonfull_anti (traceB m hm τ) hτ.1 y ht1 ht2
        dsimp only [rm, dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states t)) := by
  intro rm dm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlm_eq : lm m = (39 * m) / 100 := rfl
  set um := nonfullCount y ((traceB m hm τ).states tB_start)
  have hQ_gt_yD : y / D_val < Q := by
    have h1 : y / D_val ≤ y0R / D_val := div_le_div_of_nonneg_right hy_le_y0 (le_of_lt D_val_pos)
    linarith only [h1, hy0_div_D_lt_q0, hQ_ge_q0]
  have hMy : y < Mlo := lt_of_le_of_lt hy_le_y0 hMlo_gt_y0R
  let N := t - tB_start
  let Fe : ℕ → ℝ := fun i =>
    let t' := min (tB_start + i) t
    let nf := nonfullCount y ((traceB m hm τ).states t')
    potF (lm m) y (nf + dm) (by
      have h1 := trace_nonfull_anti (traceB m hm τ) hτ.1 y (le_min (Nat.le_add_right tB_start i) ht1) ((min_le_right _ _).trans ht2)
      change nonfullCount y ((traceB m hm τ).states t') ≤ um at h1
      dsimp only [nf, dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states t')
  let C_steps : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => isCrossingStep (traceB m hm τ) y (tB_start + k.1))
  have hC_card : C_steps.card = um - rm := by
    have hcr := trace_crossings_card (traceB m hm τ) hτ.1 y ht1 ht2
    rw [← hcr]
    refine Finset.card_bij (fun k _ => (⟨tB_start + k.1, by omega⟩ : Fin τ.length))
      (fun k hk => by simp only [C_steps, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact ⟨by omega, by omega, hk⟩)
      (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1 - tB_start, by omega⟩, by simp only [C_steps, Finset.mem_filter, Finset.mem_univ, true_and]; convert hj.2.2; omega,
          Fin.ext (by simp; omega)⟩)
  have hFe0 : Fe 0 = potF (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states tB_start) := by
    simp [Fe, um, Nat.min_eq_left ht1]
  have hFeN : Fe N = potF (lm m) y (rm + dm) (by
      have := trace_nonfull_anti (traceB m hm τ) hτ.1 y ht1 ht2
      dsimp only [rm, dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states t) := by
    have hminN : min (tB_start + N) t = t := by omega
    simp [Fe, rm, hminN]
  have hFe_mono : ∀ k : Fin N, Fe k.1 ≤ Fe (k.1 + 1) := by
    intro k
    have hk_lt : tB_start + k.1 < τ.length := by omega
    have hmin1 : min (tB_start + k.1) t = tB_start + k.1 := Nat.min_eq_left (by omega)
    have hmin2 : min (tB_start + (k.1 + 1)) t = tB_start + k.1 + 1 := Nat.min_eq_left (by omega)
    dsimp only [Fe]; simp only [hmin1, hmin2]
    rcases trace_nonfull_step_cases (traceB m hm τ) hτ.1 y hk_lt with hcr | hncr
    · have hnf_le := (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_add_right tB_start k.1) (le_of_lt hk_lt)).trans hum_le_lm
      have hfull := ge_of_nonfullCount_le y ((traceB m hm τ).states (tB_start + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ hnf_le
      have hstep := potF_step (by omega) (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)) + dm)
        (by unfold isCrossingStep at hcr; dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega)
        ((traceB m hm τ).states (tB_start + k.1))
        (schedChoice (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states (tB_start + k.1))
          (τ.get ⟨tB_start + k.1, hk_lt⟩) ((traceB m hm τ).caps (tB_start + k.1)))
        (τ.get ⟨tB_start + k.1, hk_lt⟩)
      rw [← (traceB m hm τ).step (tB_start + k.1) hk_lt] at hstep
      have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1)) + dm)
          (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states (tB_start + k.1)) =
          potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)) + dm + 1)
          (by unfold isCrossingStep at hcr; dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states (tB_start + k.1)) := by
        congr 1; unfold isCrossingStep at hcr; omega
      rw [hEq]
      have hp_pos : 0 < τ.get ⟨tB_start + k.1, hk_lt⟩ := hτ.1 _ (List.get_mem τ ⟨tB_start + k.1, hk_lt⟩)
      have hnn : 0 ≤ (τ.get ⟨tB_start + k.1, hk_lt⟩ + sortedLoads ((traceB m hm τ).states (tB_start + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ - y) / (m : ℝ) :=
        div_nonneg (by linarith only [hp_pos, hfull]) (le_of_lt hm_pos)
      linarith only [hstep, hnn]
    · have hnf_le := (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_add_right tB_start k.1) (le_of_lt hk_lt)).trans hum_le_lm
      have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)) + dm)
          (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states (tB_start + k.1 + 1)) =
          potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1)) + dm)
          (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states (tB_start + k.1 + 1)) := by
        congr 1; omega
      rw [hEq]
      exact potF_mono (lm m) y _ _ (trace_mono (traceB m hm τ) hτ.1 (Nat.le_succ _) (by omega))
  have hFe_C : ∀ k : Fin N, k ∈ C_steps →
      Fe k.1 ≤ Fe (k.1 + 1) ∧
      (y / D_val < Fe k.1 → transitT y eR Mlo (Fe k.1) + 1 / (m : ℝ) ≤ transitT y eR Mlo (Fe (k.1 + 1))) := by
    intro k hk
    refine ⟨hFe_mono k, fun hgt => ?_⟩
    simp only [C_steps, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_lt : tB_start + k.1 < τ.length := by omega
    have hmin1 : min (tB_start + k.1) t = tB_start + k.1 := Nat.min_eq_left (by omega)
    have hmin2 : min (tB_start + (k.1 + 1)) t = tB_start + k.1 + 1 := Nat.min_eq_left (by omega)
    have hnf_le := (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_add_right tB_start k.1) (le_of_lt hk_lt)).trans hum_le_lm
    have hcrit := hall_critB ⟨tB_start + k.1, hk_lt⟩ (Nat.le_add_right tB_start k.1) hk
    have hrej := critical_crossing_rejected (traceB m hm τ) hτ.1 y hk_lt hnf_le hk hcrit
    have hcap := hB_crit_cap ⟨tB_start + k.1, hk_lt⟩ hnf_le hk hcrit
    have hF_le_v : Fe (k.1 + 1) ≤ (τ.take (tB_start + k.1 + 1)).sum / (m : ℝ) := by
      dsimp only [Fe]; simp only [hmin2]
      rw [← traceB_sum hm τ (tB_start + k.1 + 1)]
      exact potF_le_avg (by omega) _ _ _ _ _ (fun i =>
        ge_of_nonfullCount_le y _ _ (by
          have hnf_le' : nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)) ≤ lm m :=
            (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_succ (tB_start + k.1)) (by omega)).trans hnf_le
          change nonfullCount y _ ≤ lm m + i.1; omega))
    have hstep := potF_step (by omega) (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)) + dm)
      (by unfold isCrossingStep at hk; dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega)
      ((traceB m hm τ).states (tB_start + k.1))
      (schedChoice (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states (tB_start + k.1))
        (τ.get ⟨tB_start + k.1, hk_lt⟩) ((traceB m hm τ).caps (tB_start + k.1)))
      (τ.get ⟨tB_start + k.1, hk_lt⟩)
    rw [← (traceB m hm τ).step (tB_start + k.1) hk_lt] at hstep
    have hF_diff : (G_fn eR Mlo (Fe (k.1 + 1)) - y) / (m : ℝ) ≤ Fe (k.1 + 1) - Fe k.1 := by
      have hG_mono := G_fn_mono (M := Mlo) (le_of_lt (lt_of_lt_of_le D_val_pos hp_eD)) hF_le_v
      have h1 : G_fn eR Mlo (Fe (k.1 + 1)) - y ≤
          τ.get ⟨tB_start + k.1, hk_lt⟩ + sortedLoads ((traceB m hm τ).states (tB_start + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ - y := by
        linarith only [hG_mono, hcap, hrej]
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
      dsimp only [Fe] at hdiv ⊢; simp only [hmin1, hmin2] at hdiv ⊢
      have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1)) + dm)
          (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states (tB_start + k.1)) =
          potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)) + dm + 1)
          (by unfold isCrossingStep at hk; dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states (tB_start + k.1)) := by
        congr 1; unfold isCrossingStep at hk; omega
      rw [hEq]; linarith only [hstep, hdiv]
    have hT_step := transitT_step_ge hy_pos hp_eD hMy hgt (hFe_mono k)
    have hG_pos : 0 < G_fn eR Mlo (Fe (k.1 + 1)) - y := by
      linarith only [G_fn_gt_z (z := y) (e := eR) (M := Mlo) (lt_of_lt_of_le hgt (hFe_mono k))]
    have h1m_le : 1 / (m : ℝ) ≤ (Fe (k.1 + 1) - Fe k.1) / (G_fn eR Mlo (Fe (k.1 + 1)) - y) := by
      rw [div_le_div_iff₀ hm_pos hG_pos, one_mul]
      have := (div_le_iff₀ hm_pos).mp hF_diff
      linarith only [this]
    linarith only [hT_step, h1m_le]
  have hevol := lem_evolution hy_pos hp_eD hMy (by omega) Fe C_steps ∅ (Finset.disjoint_empty_right _)
    hbstart.1 le_rfl (by rw [add_zero, hFe0]) hFe_C (fun _ h => absurd h (Finset.notMem_empty _)) hFe_mono
  simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, sub_zero] at hevol
  rw [hC_card, hFeN] at hevol
  have hrm_le_um : rm ≤ um := trace_nonfull_anti (traceB m hm τ) hτ.1 y ht1 ht2
  have hsub_u : ((um - rm : ℕ) : ℝ) / (m : ℝ) = (um : ℝ) / (m : ℝ) - (rm : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub hrm_le_um, sub_div]
  rw [hsub_u] at hevol
  set F0 : ℝ := potF (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states tB_start)
  have hb2 : transitT y eR Mlo Q + max 0 (P - (um : ℝ) / (m : ℝ) - eta_val) ≤ transitT y eR Mlo F0 := hbstart.2
  have hF_ge_Q : Q ≤ potF (lm m) y (rm + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states t) := by
    have hQ_le_F0 : Q ≤ F0 := by
      have hmax_nn : 0 ≤ max 0 (P - (um : ℝ) / (m : ℝ) - eta_val) := le_max_left _ _
      by_contra hlt; push Not at hlt
      have hb1 : y / D_val < F0 := hbstart.1
      have hst : transitT y eR Mlo F0 < transitT y eR Mlo Q :=
        transitT_strictMono hy_pos hp_eD hMy hb1 hQ_gt_yD hlt
      linarith only [hb2, hmax_nn, hst]
    have hevol1 : F0 ≤ potF (lm m) y (rm + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states t) := hevol.1
    exact hQ_le_F0.trans hevol1
  have hF_gt_y0D : y0R / D_val < potF (lm m) y (rm + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states t) :=
    lt_of_lt_of_le hy0_div_D_lt_q0 (hQ_ge_q0.trans hF_ge_Q)
  refine ⟨hF_gt_y0D, ?_⟩
  have hTy_ge : transitT y eR Mlo q0R + max 0 (p0R - (rm : ℝ) / (m : ℝ) - eta_val) ≤
      transitT y eR Mlo (potF (lm m) y (rm + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states t)) := by
    have hTq : transitT y eR Mlo q0R ≤ transitT y eR Mlo Q :=
      transitT_mono hy_pos hp_eD hMy (lt_of_le_of_lt (div_le_div_of_nonneg_right hy_le_y0 (le_of_lt D_val_pos)) hy0_div_D_lt_q0) hQ_ge_q0
    have hmax_le : max 0 (p0R - (rm : ℝ) / (m : ℝ) - eta_val) ≤
        max 0 (P - (um : ℝ) / (m : ℝ) - eta_val) + ((um : ℝ) / (m : ℝ) - (rm : ℝ) / (m : ℝ)) := by
      refine max_le ?_ ?_
      · have h1 : 0 ≤ max 0 (P - (um : ℝ) / (m : ℝ) - eta_val) := le_max_left _ _
        have h2 : 0 ≤ (um : ℝ) / (m : ℝ) - (rm : ℝ) / (m : ℝ) := by
          have : (rm : ℝ) ≤ (um : ℝ) := Nat.cast_le.mpr hrm_le_um
          exact sub_nonneg.mpr (div_le_div_of_nonneg_right this (le_of_lt hm_pos))
        linarith only [h1, h2]
      · have h1 := le_max_right (0 : ℝ) (P - (um : ℝ) / (m : ℝ) - eta_val)
        linarith only [h1, hP_ge_p0]
    have hev2 : transitT y eR Mlo (potF (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states tB_start)) +
        ((um : ℝ) / (m : ℝ) - (rm : ℝ) / (m : ℝ)) ≤
        transitT y eR Mlo (potF (lm m) y (rm + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states t)) := hevol.2
    linarith only [hTq, hmax_le, hb2, hev2]
  have hz_mono := transitT_z_mono hy_pos hy_le_y0 hp_eD hMlo_gt_y0R hy0_div_D_lt_q0 (hQ_ge_q0.trans hF_ge_Q)
  linarith only [hTy_ge, hz_mono]

/-- Delayed (non-critical last crossing) branch of `lem_B_start_extra`: converts the
non-critical excess at `k_last` into the `transitT` lower bound at `tB_start`. -/
private lemma lem_B_start_noncrit {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {y eR Mlo tB P Q : ℝ}
    (hy_pos : 0 < y) (htB_lt_y : tB < y) (hp_eD : D_val ≤ eR) (hp_eC : eR ≤ C_val) (hMy : y < Mlo)
    (hP_nn : 0 ≤ P) (hP_le_l : P ≤ (lm m : ℝ) / (m : ℝ))
    (hP_frac : P * (y - tB) ≤ ((lm m : ℝ) / (m : ℝ)) * (1 - beta_val) * y)
    (hj0_ge : y / (2 * tB_val) ≤ y - tB)
    (hQ_def : Q = y - P * (y - tB))
    (hQ_eq : Q = y * (1 - ((lm m : ℝ) / (m : ℝ)) / (2 * tB_val)))
    (hQ_gt_yD : y / D_val < Q)
    {tB_start : ℕ} (k_last : Fin τ.length) (htB_eq : tB_start = k_last.1 + 1)
    (hnc_k : ¬ isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k_last.1))
    (hnf_eq : nonfullCount y ((traceB m hm τ).states k_last.1) =
      nonfullCount y ((traceB m hm τ).states tB_start) + 1)
    (hnf_le_P : nonfullCount y ((traceB m hm τ).states k_last.1) ≤ Nat.floor (P * (m : ℝ)))
    (hPm_le_lm : Nat.floor (P * (m : ℝ)) ≤ lm m)
    (hsum_k : (nonfullCount y ((traceB m hm τ).states k_last.1) : ℝ) * tB ≤
      nonfullSum y ((traceB m hm τ).states k_last.1))
    (hum_le_lm : nonfullCount y ((traceB m hm τ).states tB_start) ≤ lm m) :
    let um := nonfullCount y ((traceB m hm τ).states tB_start)
    let dm := (195 * m) / 1000
    y / D_val < potF (lm m) y (um + dm) (by unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states tB_start) ∧
      transitT y eR Mlo Q + max 0 (P - (um : ℝ) / (m : ℝ) - eta_val) ≤
        transitT y eR Mlo (potF (lm m) y (um + dm) (by unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states tB_start)) := by
  dsimp only
  set um := nonfullCount y ((traceB m hm τ).states tB_start)
  set dm := (195 * m) / 1000
  set l : ℝ := (lm m : ℝ) / (m : ℝ)
  set j0 : ℝ := y - tB
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hl_b := l_bounds hm
  have h1m_le_eta : 1 / (m : ℝ) ≤ eta_val := by
    unfold eta_val; rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith only [hmR]
  set r'm := nonfullCount y ((traceB m hm τ).states k_last.1)
  set r' : ℝ := (r'm : ℝ) / (m : ℝ)
  set d : ℝ := (dm : ℝ) / (m : ℝ)
  set δ : ℝ := P - r'
  have hr'_le_P : r' ≤ P := by
    dsimp only [r']; rw [div_le_iff₀ hm_pos]
    exact (Nat.cast_le.mpr hnf_le_P).trans (Nat.floor_le (mul_nonneg hP_nn (le_of_lt hm_pos)))
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith only [hr'_le_P]
  have hδ_le_L : δ ≤ L_val := by
    have hr'_nn : 0 ≤ r' := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
    have hδ_eq : δ = P - r' := rfl
    linarith only [hδ_eq, hP_le_l, hl_b.2, hr'_nn]
  have hd_le : d ≤ reserve_val := by
    dsimp only [d, dm]; unfold reserve_val
    rw [div_le_iff₀ hm_pos]
    have h1 : 1000 * ((195 * m) / 1000) ≤ 195 * m := by omega
    have h1r : 1000 * (((195 * m) / 1000 : ℕ) : ℝ) ≤ 195 * (m : ℝ) := by exact_mod_cast h1
    linarith only [h1r]
  have hr'm_le_lm : r'm ≤ lm m := hnf_le_P.trans hPm_le_lm
  have hnc_pot := potF_noncrit (by omega) (lm m) (lm_pos hm) (two_lm_lt hm)
    (by unfold beta_val; norm_num) y tB (r'm + dm) (by dsimp only [dm]; unfold lm at hr'm_le_lm ⊢; omega)
    ((traceB m hm τ).states k_last.1) hr'm_le_lm hsum_k hnc_k
  set Fst : ℝ := potF (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega)
    ((traceB m hm τ).states tB_start)
  have hstep_F : potF (lm m) y (r'm + dm) (by dsimp only [dm]; unfold lm at hr'm_le_lm ⊢; omega)
      ((traceB m hm τ).states k_last.1) ≤ Fst := by
    have hst := potF_step (by omega) (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega)
      ((traceB m hm τ).states k_last.1)
      (schedChoice (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k_last.1)
        (τ.get k_last) ((traceB m hm τ).caps k_last.1))
      (τ.get k_last)
    rw [← (traceB m hm τ).step k_last.1 k_last.2, ← htB_eq] at hst
    have hfull : y ≤ sortedLoads ((traceB m hm τ).states k_last.1) ⟨lm m, by have := two_lm_lt hm; omega⟩ :=
      ge_of_nonfullCount_le y _ _ hr'm_le_lm
    have hp_pos : 0 < τ.get k_last := hτ.1 _ (List.get_mem τ k_last)
    have hinc_nn : 0 ≤ (τ.get k_last + sortedLoads ((traceB m hm τ).states k_last.1) ⟨lm m, by have := two_lm_lt hm; omega⟩ - y) / (m : ℝ) :=
      div_nonneg (by linarith only [hp_pos, hfull]) (le_of_lt hm_pos)
    have hEq : potF (lm m) y (r'm + dm) (by dsimp only [dm]; unfold lm at hr'm_le_lm ⊢; omega)
        ((traceB m hm τ).states k_last.1) =
        potF (lm m) y (um + dm + 1) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega)
        ((traceB m hm τ).states k_last.1) := by congr 1; omega
    rw [hEq]; linarith only [hst, hinc_nn]
  have hmin_ge : 1 - 2 * L_val - reserve_val + (reserve_val / L_val) * δ ≤
      min (1 - 2 * l) (1 - l - ((r'm + dm : ℕ) : ℝ) / (m : ℝ)) := by
    have hcast : ((r'm + dm : ℕ) : ℝ) / (m : ℝ) = r' + d := by push_cast; dsimp only [r', d]; ring
    rw [hcast]
    refine le_min ?_ ?_
    · have h1 : (reserve_val / L_val) * δ ≤ reserve_val := by
        have hL_pos : 0 < L_val := by unfold L_val; norm_num
        have hres_nn : 0 ≤ reserve_val := by unfold reserve_val; norm_num
        have hdiv : δ / L_val ≤ 1 := (div_le_one hL_pos).mpr hδ_le_L
        have hrew : (reserve_val / L_val) * δ = reserve_val * (δ / L_val) := by ring
        rw [hrew]; nlinarith only [hres_nn, hdiv]
      linarith only [h1, hl_b.2]
    · have h1 : (reserve_val / L_val) * δ ≤ δ := by
        have hle : reserve_val / L_val ≤ 1 := by unfold reserve_val L_val; norm_num
        nlinarith only [hle, hδ_nn]
      have : r' = P - δ := by dsimp only [δ]; ring
      linarith only [h1, this, hl_b.2, hd_le, hP_le_l]
  have hex_ge : j0 * δ / (L_val * beta_val) ≤
      max 0 ((y - r' * j0 / l) / beta_val - y) := by
    refine le_trans ?_ (le_max_right _ _)
    have hl_pos : 0 < l := div_pos (Nat.cast_pos.mpr (lm_pos hm)) hm_pos
    have hβ_pos : 0 < beta_val := by unfold beta_val; norm_num
    have h1 : j0 * δ / (l * beta_val) ≤ (y - r' * j0 / l) / beta_val - y := by
      rw [div_le_iff₀ (mul_pos hl_pos hβ_pos)]
      have hrhs : ((y - r' * j0 / l) / beta_val - y) * (l * beta_val) =
          l * (1 - beta_val) * y - r' * j0 := by
        field_simp [ne_of_gt hl_pos, ne_of_gt hβ_pos]; ring
      rw [hrhs]; dsimp only [δ]; linarith only [hP_frac]
    have h2 : j0 * δ / (L_val * beta_val) ≤ j0 * δ / (l * beta_val) :=
      div_le_div_of_nonneg_left (mul_nonneg (by dsimp only [j0]; linarith only [htB_lt_y]) hδ_nn)
        (mul_pos hl_pos hβ_pos) (mul_le_mul_of_nonneg_right hl_b.2 (le_of_lt hβ_pos))
    exact h2.trans h1
  have hQ_gt_yC : 0 < Q - y / C_val := by
    rw [hQ_eq]
    have h1 : 1 / C_val < 1 - L_val / (2 * tB_val) := by unfold C_val L_val tB_val; norm_num
    have h2 : 1 - L_val / (2 * tB_val) ≤ 1 - l / (2 * tB_val) := by
      have h2tB : (2 * tB_val : ℝ) = 453 / 250 := by unfold tB_val; norm_num
      rw [h2tB]; linarith only [hl_b.2]
    have hmul : y * (1 / C_val) < y * (1 - l / (2 * tB_val)) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) hy_pos
    have hdiv : y * (1 / C_val) = y / C_val := by ring
    linarith only [hmul, hdiv]
  have hF_ge_LC : y / C_val + (Q - y / C_val) * Real.exp (C_val * δ) ≤ Fst := by
    have hexp_le := exp_C_mul_le_quad hδ_nn hδ_le_L
    have hLC_le : y / C_val + (Q - y / C_val) * Real.exp (C_val * δ) ≤
        Q + (Q - y / C_val) * (C_val * δ + 3 * δ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hQ_gt_yC)
      linarith only [hmul]
    set qbar : ℝ := 1 - (L_val - eta_val) / (2 * tB_val)
    have hQy_le : Q / y ≤ qbar := by
      rw [hQ_eq, mul_div_cancel_left₀ _ (ne_of_gt hy_pos)]
      dsimp only [qbar]
      have h2tB : (2 * tB_val : ℝ) = 453 / 250 := by unfold tB_val; norm_num
      rw [h2tB]; linarith only [hl_b.1]
    have hlin_num : C_val * qbar - 1 ≤ (1 + (1 - 2 * L_val - reserve_val) / (L_val * beta_val)) / (2 * tB_val) := by
      dsimp only [qbar]; unfold C_val L_val eta_val tB_val reserve_val beta_val; norm_num
    have hquad_num : 3 * (qbar - 1 / C_val) ≤ (reserve_val / L_val) / (2 * tB_val * L_val * beta_val) := by
      dsimp only [qbar]; unfold C_val L_val eta_val tB_val reserve_val beta_val; norm_num
    have hlin_coef : (Q - y / C_val) * C_val ≤ j0 * (1 + (1 - 2 * L_val - reserve_val) / (L_val * beta_val)) := by
      have hy_ne : y ≠ 0 := ne_of_gt hy_pos
      have hC_ne : C_val ≠ 0 := ne_of_gt C_val_pos
      have h1 : (Q - y / C_val) * C_val = y * (C_val * (Q / y) - 1) := by field_simp [hy_ne, hC_ne]
      have h2 : y * (C_val * (Q / y) - 1) ≤ y * (C_val * qbar - 1) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hQy_le, C_val_pos]) (le_of_lt hy_pos)
      have h2b : y * (C_val * qbar - 1) ≤ y * ((1 + (1 - 2 * L_val - reserve_val) / (L_val * beta_val)) / (2 * tB_val)) :=
        mul_le_mul_of_nonneg_left hlin_num (le_of_lt hy_pos)
      have h3 : y * ((1 + (1 - 2 * L_val - reserve_val) / (L_val * beta_val)) / (2 * tB_val)) ≤
          j0 * (1 + (1 - 2 * L_val - reserve_val) / (L_val * beta_val)) := by
        have hnn : 0 ≤ 1 + (1 - 2 * L_val - reserve_val) / (L_val * beta_val) := by
          unfold L_val reserve_val beta_val; norm_num
        have : y * ((1 + (1 - 2 * L_val - reserve_val) / (L_val * beta_val)) / (2 * tB_val)) =
            (y / (2 * tB_val)) * (1 + (1 - 2 * L_val - reserve_val) / (L_val * beta_val)) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hj0_ge hnn
      linarith only [h1, h2, h2b, h3]
    have hquad_coef : 3 * (Q - y / C_val) ≤ j0 * ((reserve_val / L_val) / (L_val * beta_val)) := by
      have hy_ne : y ≠ 0 := ne_of_gt hy_pos
      have hC_ne : C_val ≠ 0 := ne_of_gt C_val_pos
      have h1 : 3 * (Q - y / C_val) = y * (3 * (Q / y - 1 / C_val)) := by field_simp [hy_ne, hC_ne]
      have h2 : y * (3 * (Q / y - 1 / C_val)) ≤ y * (3 * (qbar - 1 / C_val)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hQy_le]) (le_of_lt hy_pos)
      have h2b : y * (3 * (qbar - 1 / C_val)) ≤ y * ((reserve_val / L_val) / (2 * tB_val * L_val * beta_val)) :=
        mul_le_mul_of_nonneg_left hquad_num (le_of_lt hy_pos)
      have h3 : y * ((reserve_val / L_val) / (2 * tB_val * L_val * beta_val)) ≤
          j0 * ((reserve_val / L_val) / (L_val * beta_val)) := by
        have hnn : 0 ≤ (reserve_val / L_val) / (L_val * beta_val) := by
          unfold reserve_val L_val beta_val; positivity
        have : y * ((reserve_val / L_val) / (2 * tB_val * L_val * beta_val)) =
            (y / (2 * tB_val)) * ((reserve_val / L_val) / (L_val * beta_val)) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hj0_ge hnn
      linarith only [h1, h2, h2b, h3]
    have hnc_quad : Q + j0 * (1 + (1 - 2 * L_val - reserve_val) / (L_val * beta_val)) * δ +
        j0 * ((reserve_val / L_val) / (L_val * beta_val)) * δ ^ 2 ≤
        potF (lm m) y (r'm + dm) (by dsimp only [dm]; unfold lm at hr'm_le_lm ⊢; omega)
          ((traceB m hm τ).states k_last.1) := by
      have h1 : y - r' * j0 = Q + j0 * δ := by rw [hQ_def]; dsimp only [δ]; ring
      have h2 : (1 - 2 * L_val - reserve_val + (reserve_val / L_val) * δ) * (j0 * δ / (L_val * beta_val)) =
          j0 * ((1 - 2 * L_val - reserve_val) / (L_val * beta_val)) * δ +
          j0 * ((reserve_val / L_val) / (L_val * beta_val)) * δ ^ 2 := by ring
      have hnn1 : 0 ≤ 1 - 2 * L_val - reserve_val + (reserve_val / L_val) * δ := by
        have hA : 0 ≤ 1 - 2 * L_val - reserve_val := by unfold L_val reserve_val; norm_num
        have hB : 0 ≤ (reserve_val / L_val) * δ := mul_nonneg (by unfold reserve_val L_val; norm_num) hδ_nn
        linarith only [hA, hB]
      have hnn2 : 0 ≤ j0 * δ / (L_val * beta_val) := by
        unfold L_val beta_val; exact div_nonneg (mul_nonneg (by dsimp only [j0]; linarith only [htB_lt_y]) hδ_nn) (by norm_num)
      have hprod : (1 - 2 * L_val - reserve_val + (reserve_val / L_val) * δ) * (j0 * δ / (L_val * beta_val)) ≤
          min (1 - 2 * l) (1 - l - ((r'm + dm : ℕ) : ℝ) / (m : ℝ)) *
            max 0 ((y - r' * j0 / l) / beta_val - y) :=
        mul_le_mul hmin_ge hex_ge hnn2 (hnn1.trans hmin_ge)
      have hnc_pot' : y - r' * j0 +
          min (1 - 2 * l) (1 - l - ((r'm + dm : ℕ) : ℝ) / (m : ℝ)) *
            max 0 ((y - r' * j0 / l) / beta_val - y) ≤
          potF (lm m) y (r'm + dm) (by dsimp only [dm]; unfold lm at hr'm_le_lm ⊢; omega)
            ((traceB m hm τ).states k_last.1) := hnc_pot
      linarith only [hnc_pot', h1, h2, hprod]
    have hm1 := mul_le_mul_of_nonneg_right hlin_coef hδ_nn
    have hm2 := mul_le_mul_of_nonneg_right hquad_coef (sq_nonneg δ)
    have hdist : (Q - y / C_val) * (C_val * δ + 3 * δ ^ 2) =
        (Q - y / C_val) * C_val * δ + 3 * (Q - y / C_val) * δ ^ 2 := by ring
    linarith only [hLC_le, hdist, hnc_quad, hstep_F, hm1, hm2]
  have hF_ge_Q : Q ≤ Fst := by
    have h1 : 1 ≤ Real.exp (C_val * δ) := Real.one_le_exp (mul_nonneg (le_of_lt C_val_pos) hδ_nn)
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hQ_gt_yC)
    linarith only [hF_ge_LC, hmul]
  have hTC : (1 / C_val) * Real.log ((C_val * Fst - y) / (C_val * Q - y)) ≤
      transitT y eR Mlo Fst - transitT y eR Mlo Q :=
    transitT_ge_linear_C hy_pos hp_eD hp_eC hMy hQ_gt_yD hF_ge_Q
  have hCQ : 0 < C_val * Q - y := by
    have : y < D_val * Q := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hQ_gt_yD
    have hQ_pos : 0 < Q := lt_trans (div_pos hy_pos D_val_pos) hQ_gt_yD
    nlinarith only [this, hQ_pos, D_val_lt_C_val]
  have hCF_ge : (C_val * Q - y) * Real.exp (C_val * δ) ≤ C_val * Fst - y := by
    have hmul := mul_le_mul_of_nonneg_left hF_ge_LC (le_of_lt C_val_pos)
    have hrew : C_val * (y / C_val + (Q - y / C_val) * Real.exp (C_val * δ)) =
        y + (C_val * Q - y) * Real.exp (C_val * δ) := by
      have hCne : C_val ≠ 0 := ne_of_gt C_val_pos
      field_simp [hCne]
    linarith only [hmul, hrew]
  have hlog_ge : C_val * δ ≤ Real.log ((C_val * Fst - y) / (C_val * Q - y)) := by
    rw [← Real.log_exp (C_val * δ)]
    exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hCQ).mpr (by linarith only [hCF_ge]))
  have hdiv_ge : δ ≤ (1 / C_val) * Real.log ((C_val * Fst - y) / (C_val * Q - y)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt (one_div_pos.mpr C_val_pos))
    have h2 : (1 / C_val) * (C_val * δ) = δ := by
      have hCne : C_val ≠ 0 := ne_of_gt C_val_pos
      field_simp [hCne]
    linarith only [h1, h2]
  have hδ_ge_max : max 0 (P - (um : ℝ) / (m : ℝ) - eta_val) ≤ δ := by
    refine max_le hδ_nn ?_
    have hr'_eq : r' = (um : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
      dsimp only [r']; rw [hnf_eq]; push_cast; ring
    have hδ_eq : δ = P - r' := rfl
    linarith only [hδ_eq, hr'_eq, h1m_le_eta]
  exact ⟨lt_of_lt_of_le hQ_gt_yD hF_ge_Q, by linarith only [hTC, hdiv_ge, hδ_ge_max]⟩

/-- Schedule `B` critical crossings with `r ≤ l` use large jobs (`p > 1/2`), and the
starting state `tB_start` with extra omitted ranks `d_m = ⌊0.195 m⌋` satisfies `eq:bstart`
and `eq:br` at every subsequent time `t ≥ tB_start`. -/
theorem lem_B_start_extra {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {loN hiN eN : ℕ} {c : OuterCommon} (hcomm : computeOuterCommon loN hiN eN = some c)
    {x : ℝ} (hx_lo : (loN : ℝ) / (D_OUT : ℝ) ≤ x) (hx_hi : x ≤ (hiN : ℝ) / (D_OUT : ℝ))
    (hminA : x ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τ))
    (hminB : (T_val - w_val * x) / (1 - w_val) ≤ vecMinLoad (by omega) (loadsOf (schedB m hm) τ)) :
    let y : ℝ := (T_val - w_val * x) / (1 - w_val)
    let y0R : ℝ := (c.y0Up : ℝ) / (S : ℝ)
    let eR : ℝ := (eN : ℝ) / (E_DEN : ℝ)
    let Mlo : ℝ := (c.capLo : ℝ) / (S : ℝ)
    let q0R : ℝ := (c.q0Lo : ℝ) / (S : ℝ)
    let p0R : ℝ := (c.p0Lo : ℝ) / (S : ℝ)
    let dm : ℕ := (195 * m) / 1000
    0 < y ∧ y ≤ y0R ∧ y0R < Mlo ∧ y0R / D_val < q0R ∧
    (∃ (tB_start : ℕ) (_htB_le : tB_start ≤ τ.length)
      (hum_le : nonfullCount y ((traceB m hm τ).states tB_start) ≤ lm m),
      let um := nonfullCount y ((traceB m hm τ).states tB_start)
      (∀ k : Fin τ.length, tB_start ≤ k.1 → isCrossingStep (traceB m hm τ) y k.1 →
        isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1)) ∧
      (∀ k : Fin τ.length, nonfullCount y ((traceB m hm τ).states k.1) ≤ lm m →
        isCrossingStep (traceB m hm τ) y k.1 →
        isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1) →
        G_fn eR Mlo ((τ.take (k.1 + 1)).sum / (m : ℝ)) ≤ (traceB m hm τ).caps k.1) ∧
      (q0R ≤ potF (lm m) y um (by have := two_lm_lt hm; omega) ((traceB m hm τ).states tB_start)) ∧
      (q0R + (112 / 100 : ℝ) * (p0R - (um : ℝ) / (m : ℝ) - eta_val) ≤
        potF (lm m) y um (by have := two_lm_lt hm; omega) ((traceB m hm τ).states tB_start)) ∧
      (∀ (t : ℕ) (ht1 : tB_start ≤ t) (ht2 : t ≤ τ.length),
        let rm := nonfullCount y ((traceB m hm τ).states t)
        y0R / D_val < potF (lm m) y (rm + dm) (by
          have h1 := trace_nonfull_anti (traceB m hm τ) hτ.1 y ht1 ht2
          dsimp only [rm, dm]; unfold lm at hum_le ⊢; omega) ((traceB m hm τ).states t) ∧
        transitT y0R eR Mlo q0R + max 0 (p0R - (rm : ℝ) / (m : ℝ) - eta_val) ≤
          transitT y0R eR Mlo (potF (lm m) y (rm + dm) (by
            have h1 := trace_nonfull_anti (traceB m hm τ) hτ.1 y ht1 ht2
            dsimp only [rm, dm]; unfold lm at hum_le ⊢; omega) ((traceB m hm τ).states t)))) := by
  intro y y0R eR Mlo q0R p0R dm
  have hp := computeOuterCommon_sound hcomm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m_le_eta : 1 / (m : ℝ) ≤ eta_val := by
    unfold eta_val; exact one_div_le_one_div_of_le (by norm_num) hm_ge
  have hl_b := l_bounds hm
  set l : ℝ := (lm m : ℝ) / (m : ℝ)
  obtain ⟨hy_ge_y1, hy_le_y0, hy_gt_half, hy_pos, _hy0R_le, hMlo_gt_y0R, hy0_div_D_lt_q0, hB_crit_cap, hB_crit_large⟩ :=
    lem_B_crit_large_and_cap hm hτ hcomm hx_lo hx_hi hminA hminB
  have hp_p0 := hp.p0Lo_le
  have hp_q0 := hp.q0Lo_le
  have hp_eD := hp.e_ge_D
  have hp_eC := hp.e_le_C
  clear hcomm hp
  -- Apply lem_start_unified (part a) to traceB at threshold y!
  set tB : ℝ := min (beta_val * y) (y - 1 / 2)
  have htB_pos : 0 < tB := lt_min (mul_pos (by unfold beta_val; norm_num) hy_pos) (by linarith)
  have htB_lt_y : tB < y := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hminB_tr : y ≤ vecMinLoad (by omega) ((traceB m hm τ).states τ.length) := by
    simpa [traceB] using hminB
  obtain ⟨tB_start, htB_le, hum_le, hall_critB, hFB_ge_S, hFB_ge_lin, hB_cases⟩ :=
    lem_start_unified (lm_pos hm) (two_lm_lt hm) (by unfold beta_val; norm_num)
      (by unfold beta_val; norm_num) (traceB m hm τ) hτ.1 hy_pos htB_pos htB_lt_y hminB_tr
      (Or.inl ⟨hτ.2.2, hy_gt_half, rfl, hB_crit_large⟩)
  set j0 : ℝ := y - tB
  set P : ℝ := min l (l * (1 - beta_val) * y / j0)
  set Q : ℝ := y - j0 * P
  set γB : ℝ := j0 * (1 + (1 - 2 * l) / (l * beta_val))
  set um : ℕ := nonfullCount y ((traceB m hm τ).states tB_start)
  -- Identify j0 = max (1/2) (y / (2 * tB_val)), P = l * min 1 (y / tB_val), Q = y * (1 - l / (2 * tB_val))
  have hj0_eq : j0 = max (1 / 2) (y / (2 * tB_val)) := by
    dsimp only [j0, tB]
    have h1β : 1 - beta_val = 1 / (2 * tB_val) := by unfold beta_val tB_val; norm_num
    have h1 : y - beta_val * y = y / (2 * tB_val) := by
      have : y - beta_val * y = y * (1 - beta_val) := by ring
      rw [this, h1β]; ring
    have h2 : y - (y - 1 / 2) = 1 / 2 := by ring
    rcases le_total (beta_val * y) (y - 1 / 2) with h | h
    · rw [min_eq_left h, h1, max_eq_right (by linarith only [h, h1, h2])]
    · rw [min_eq_right h, h2, max_eq_left (by linarith only [h, h1, h2])]
  have hP_ge_p0 : p0R ≤ P := by
    have h1β : 1 - beta_val = 1 / (2 * tB_val) := by unfold beta_val tB_val; norm_num
    refine hp_p0.trans (le_min ?_ ?_)
    · have hl_lo := hl_b.1
      have hm1 : min 1 ((c.y1Lo : ℝ) / (S : ℝ) / tB_val) ≤ 1 := min_le_left _ _
      have hLeta_nn : 0 ≤ L_val - eta_val := by unfold L_val eta_val; norm_num
      nlinarith
    · by_cases hy_le_tB : y ≤ tB_val
      · have hj0_half : j0 = 1 / 2 := by
          rw [hj0_eq]; apply max_eq_left
          rw [div_le_iff₀ (by unfold tB_val; norm_num)]; linarith
        have hfrac : l * (1 - beta_val) * y / j0 = l * (y / tB_val) := by
          rw [hj0_half, h1β]; ring
        rw [hfrac]
        have h1 : min 1 ((c.y1Lo : ℝ) / (S : ℝ) / tB_val) ≤ y / tB_val :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_right hy_ge_y1 (by unfold tB_val; norm_num))
        have h2 : 0 ≤ min 1 ((c.y1Lo : ℝ) / (S : ℝ) / tB_val) :=
          le_min (by norm_num) (div_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)) (by unfold tB_val; norm_num))
        exact mul_le_mul hl_b.1 h1 h2 (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos))
      · push Not at hy_le_tB
        have hj0_y : j0 = y / (2 * tB_val) := by
          rw [hj0_eq]; apply max_eq_right
          rw [le_div_iff₀ (by unfold tB_val; norm_num)]; linarith
        have hfrac : l * (1 - beta_val) * y / j0 = l := by
          rw [hj0_y, h1β]
          have htB_ne : (tB_val : ℝ) ≠ 0 := by unfold tB_val; norm_num
          field_simp [ne_of_gt hy_pos, htB_ne]
          exact mul_div_cancel_right₀ l (ne_of_gt hy_pos)
        rw [hfrac]
        have hm1 : min 1 ((c.y1Lo : ℝ) / (S : ℝ) / tB_val) ≤ 1 := min_le_left _ _
        have hLeta_nn : 0 ≤ L_val - eta_val := by unfold L_val eta_val; norm_num
        nlinarith [hl_b.1]
  have hQ_eq : Q = y * (1 - l / (2 * tB_val)) := by
    have h1β : 1 - beta_val = 1 / (2 * tB_val) := by unfold beta_val tB_val; norm_num
    dsimp only [Q, P]
    by_cases hy_le_tB : y ≤ tB_val
    · have hj0_half : j0 = 1 / 2 := by
        rw [hj0_eq]; apply max_eq_left
        rw [div_le_iff₀ (by unfold tB_val; norm_num)]; linarith
      have hmin_eq : min l (l * (1 - beta_val) * y / j0) = l * (y / tB_val) := by
        rw [hj0_half, h1β]
        have : l * (1 / (2 * tB_val)) * y / (1 / 2) = l * (y / tB_val) := by ring
        rw [this]; apply min_eq_right
        have hdiv : y / tB_val ≤ 1 := (div_le_one (by unfold tB_val; norm_num)).mpr hy_le_tB
        have hl_nn : 0 ≤ l := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
        nlinarith
      rw [hmin_eq, hj0_half]; ring
    · push Not at hy_le_tB
      have hj0_y : j0 = y / (2 * tB_val) := by
        rw [hj0_eq]; apply max_eq_right
        rw [le_div_iff₀ (by unfold tB_val; norm_num)]; linarith
      have hmin_eq : min l (l * (1 - beta_val) * y / j0) = l := by
        rw [hj0_y, h1β]
        have : l * (1 / (2 * tB_val)) * y / (y / (2 * tB_val)) = l := by
          have htB_ne : (tB_val : ℝ) ≠ 0 := by unfold tB_val; norm_num
          field_simp [ne_of_gt hy_pos, htB_ne]
          exact mul_div_cancel_right₀ l (ne_of_gt hy_pos)
        rw [this, min_self]
      rw [hmin_eq, hj0_y]; ring
  have hQ_ge_q0 : q0R ≤ Q := by
    rw [hQ_eq]
    have h2 : 1 - L_val / (2 * tB_val) ≤ 1 - l / (2 * tB_val) := by
      have h2tB : (2 * tB_val : ℝ) = 453 / 250 := by unfold tB_val; norm_num
      rw [h2tB]; linarith only [hl_b.2]
    have h3 : 0 ≤ 1 - L_val / (2 * tB_val) := by unfold L_val tB_val; norm_num
    have hy1_nn : 0 ≤ (c.y1Lo : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
    have hmul : ((c.y1Lo : ℝ) / (S : ℝ)) * (1 - L_val / (2 * tB_val)) ≤ y * (1 - l / (2 * tB_val)) :=
      mul_le_mul hy_ge_y1 h2 h3 (hy1_nn.trans hy_ge_y1)
    linarith only [hp_q0, hmul]
  have hγB_ge : (112 / 100 : ℝ) ≤ γB := by
    have hj0_ge : (1 / 2 : ℝ) ≤ j0 := by rw [hj0_eq]; exact le_max_left _ _
    have hl_le := hl_b.2
    have hl_pos : 0 < l := div_pos (Nat.cast_pos.mpr (lm_pos hm)) hm_pos
    have h1 : (1 - 2 * L_val) / (L_val * beta_val) ≤ (1 - 2 * l) / (l * beta_val) := by
      have hβ_pos : 0 < beta_val := by unfold beta_val; norm_num
      have hL_pos : 0 < L_val := by unfold L_val; norm_num
      rw [div_le_div_iff₀ (mul_pos hL_pos hβ_pos) (mul_pos hl_pos hβ_pos)]
      nlinarith only [hl_le, hβ_pos]
    have hval : (112 / 100 : ℝ) ≤ (1 / 2) * (1 + (1 - 2 * L_val) / (L_val * beta_val)) := by
      unfold L_val beta_val; norm_num
    dsimp only [γB]
    have hnn : 0 ≤ 1 + (1 - 2 * L_val) / (L_val * beta_val) := by unfold L_val beta_val; norm_num
    nlinarith only [hj0_ge, h1, hval, hnn]
  have hPm_le_lm : Nat.floor (P * (m : ℝ)) ≤ lm m := by
    have hPl : P ≤ l := min_le_left _ _
    have h1 : P * (m : ℝ) ≤ (lm m : ℝ) := by
      have : l * (m : ℝ) = (lm m : ℝ) := by dsimp only [l]; field_simp [ne_of_gt hm_pos]
      nlinarith only [hPl, this, hm_pos]
    exact Nat.floor_le_of_le h1
  have hum_le_lm : um ≤ lm m := hum_le.trans hPm_le_lm
  have hQ_gt_yD : y / D_val < Q := by
    have h1 : y / D_val ≤ y0R / D_val := div_le_div_of_nonneg_right hy_le_y0 (le_of_lt D_val_pos)
    linarith
  have hMy : y < Mlo := lt_of_le_of_lt hy_le_y0 hMlo_gt_y0R
  -- Prove eq:bstart: transitT y eR Mlo Q + max 0 (P - um/m - eta) ≤ transitT y eR Mlo (potF (lm m) y (um + dm) _ (states tB_start))!
  have hbstart : y / D_val < potF (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states tB_start) ∧
      transitT y eR Mlo Q + max 0 (P - (um : ℝ) / (m : ℝ) - eta_val) ≤
        transitT y eR Mlo (potF (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states tB_start)) := by
    rcases hB_cases with ⟨hum_eq, hbase⟩ | ⟨k_last, htB_eq, hcr_k, hnc_k, hnf_eq, hnf_le_P, hsum_k⟩
    · -- No delay case: P - um/m < 1/m ≤ eta_val -> max 0 (...) = 0, and potF ≥ Q!
      have hP_lt : P - (um : ℝ) / (m : ℝ) < 1 / (m : ℝ) := by
        rw [hum_eq]
        have hlt := Nat.lt_floor_add_one (P * (m : ℝ))
        have h1 := div_lt_div_of_pos_right (show P * (m : ℝ) - (Nat.floor (P * (m : ℝ)) : ℝ) < 1 by linarith only [hlt]) hm_pos
        rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hm_pos)] at h1
        exact h1
      have hmax0 : max 0 (P - (um : ℝ) / (m : ℝ) - eta_val) = 0 :=
        max_eq_left (by linarith only [hP_lt, h1m_le_eta])
      have hP_nn : 0 ≤ P := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)) hP_ge_p0
      have hum_le_P : (um : ℝ) / (m : ℝ) ≤ P := by
        rw [hum_eq, div_le_iff₀ hm_pos]; exact Nat.floor_le (mul_nonneg hP_nn (le_of_lt hm_pos))
      have hQ_le_F : Q ≤ potF (lm m) y (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega) ((traceB m hm τ).states tB_start) := by
        have hb := hbase (um + dm) (by dsimp only [dm]; unfold lm at hum_le_lm ⊢; omega)
        dsimp only [Q, j0]; nlinarith only [hb, hum_le_P, htB_lt_y]
      rw [hmax0, add_zero]
      exact ⟨lt_of_lt_of_le hQ_gt_yD hQ_le_F, transitT_mono hy_pos hp_eD hMy hQ_gt_yD hQ_le_F⟩
    · -- Delayed case: delegate to `lem_B_start_noncrit`!
      have hP_nn : 0 ≤ P := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)) hP_ge_p0
      have hP_frac : P * (y - tB) ≤ l * (1 - beta_val) * y :=
        (le_div_iff₀ (by linarith only [htB_lt_y])).mp (min_le_right _ _)
      have hj0_ge : y / (2 * tB_val) ≤ y - tB := by
        change y / (2 * tB_val) ≤ j0; rw [hj0_eq]; exact le_max_right _ _
      exact lem_B_start_noncrit hm hτ hy_pos htB_lt_y hp_eD hp_eC hMy hP_nn (min_le_left _ _)
        hP_frac hj0_ge (by dsimp only [Q, j0]; ring) hQ_eq hQ_gt_yD k_last htB_eq hnc_k hnf_eq hnf_le_P hPm_le_lm hsum_k hum_le_lm
  -- Assemble all conclusions!
  refine ⟨hy_pos, hy_le_y0, hMlo_gt_y0R, hy0_div_D_lt_q0, tB_start, htB_le, hum_le_lm, hall_critB, hB_crit_cap, ?_, ?_, ?_⟩
  · exact hQ_ge_q0.trans hFB_ge_S
  · have hlin := hFB_ge_lin (112 / 100) (by norm_num) hγB_ge
    linarith only [hlin, hQ_ge_q0, hP_ge_p0, h1m_le_eta]
  · intro t ht1 ht2
    exact lem_B_evol_to_t hm hτ hy_pos hy_le_y0 hp_eD hMlo_gt_y0R hy0_div_D_lt_q0
      hP_ge_p0 hQ_ge_q0 hum_le_lm hall_critB hB_crit_cap hbstart t ht1 ht2

/-- Direct contradiction on a certified direct outer interval `[loN / D_OUT, hiN / D_OUT]`. -/
theorem direct_contradiction {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {loN hiN eN : ℕ} (hdir : checkDirect loN hiN eN = true)
    {x : ℝ} (hx_lo : (loN : ℝ) / (D_OUT : ℝ) ≤ x) (hx_hi : x ≤ (hiN : ℝ) / (D_OUT : ℝ))
    (hminA : x ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τ))
    (hminB : (T_val - w_val * x) / (1 - w_val) ≤ vecMinLoad (by omega) (loadsOf (schedB m hm) τ)) :
    False := by
  unfold checkDirect at hdir
  cases hcomm : computeOuterCommon loN hiN eN with
  | none => rw [hcomm] at hdir; cases hdir
  | some c =>
    rw [hcomm] at hdir
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdir
    obtain ⟨hp_ge, hflow_gt⟩ := hdir
    have hp := computeOuterCommon_sound hcomm
    obtain ⟨hy_pos, hy_le_y0, hMy0, hq0_gt, tB_start, htB_le, _, _, _, _, _, hBt⟩ :=
      lem_B_start_extra hm hτ hcomm hx_lo hx_hi hminA hminB
    -- Evaluate at t = τ.length where rm = 0!
    have hendB := hBt τ.length htB_le le_rfl
    have hnf0 : nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states τ.length) = 0 :=
      nonfullCount_eq_zero_of_min_ge (by omega) (by simpa [traceB] using hminB)
    have hF_le_1 : potF (lm m) ((T_val - w_val * x) / (1 - w_val))
        (nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states τ.length) + (195 * m) / 1000)
        (by rw [hnf0]; unfold lm; omega) ((traceB m hm τ).states τ.length) ≤ 1 := by
      have h1 : potF (lm m) ((T_val - w_val * x) / (1 - w_val))
          (nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states τ.length) + (195 * m) / 1000)
          (by rw [hnf0]; unfold lm; omega) ((traceB m hm τ).states τ.length) ≤ τ.sum / (m : ℝ) := by
        have hsum_eq : (∑ j : Fin m, (traceB m hm τ).states τ.length j) / (m : ℝ) = τ.sum / (m : ℝ) := by
          rw [traceB_sum hm τ τ.length, List.take_length]
        rw [← hsum_eq]
        exact potF_le_avg (by omega) _ _ _ _ _ (fun _ => ge_of_nonfullCount_le _ _ _ (by omega))
      exact h1.trans hτ.2.1
    have hT_le_1 : transitT ((c.y0Up : ℝ) / (S : ℝ)) ((eN : ℝ) / (E_DEN : ℝ)) ((c.capLo : ℝ) / (S : ℝ))
        ((c.q0Lo : ℝ) / (S : ℝ)) + ((c.p0Lo : ℝ) / (S : ℝ) - eta_val) ≤
        transitT ((c.y0Up : ℝ) / (S : ℝ)) ((eN : ℝ) / (E_DEN : ℝ)) ((c.capLo : ℝ) / (S : ℝ)) 1 := by
      have h1 := hendB.2
      have hmax_eq : max (0 : ℝ) ((c.p0Lo : ℝ) / (S : ℝ) -
          (nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states τ.length) : ℝ) / (m : ℝ) - eta_val) =
          max (0 : ℝ) ((c.p0Lo : ℝ) / (S : ℝ) - eta_val) := by
        rw [hnf0, Nat.cast_zero, zero_div, sub_zero]
      rw [hmax_eq] at h1
      have h2 := le_max_right (0 : ℝ) ((c.p0Lo : ℝ) / (S : ℝ) - eta_val)
      have h3 := transitT_mono (lt_of_lt_of_le hy_pos hy_le_y0) hp.e_ge_D hMy0 hendB.1 hF_le_1
      linarith
    have hfl_pos : 0 < flowFP c.q0Lo (c.p0Lo - EPS_FP) c.y0Up eN c.capLo := lt_trans (by unfold S; omega) hflow_gt
    obtain ⟨_, _, _, _, hT_fl⟩ := flowFP_sound hp.y0Up_pos hfl_pos
    have hsub_p : ((c.p0Lo - EPS_FP : ℕ) : ℝ) / (S : ℝ) = (c.p0Lo : ℝ) / (S : ℝ) - eta_val := by
      rw [Nat.cast_sub hp_ge, sub_div]
      have : (EPS_FP : ℝ) / (S : ℝ) = eta_val := by unfold EPS_FP S eta_val; norm_num
      rw [this]
    rw [hsub_p] at hT_fl
    have hw_gt_1 : (1 : ℝ) < ((flowFP c.q0Lo (c.p0Lo - EPS_FP) c.y0Up eN c.capLo : ℕ) : ℝ) / (S : ℝ) := by
      rw [one_lt_div S_pos]; exact_mod_cast hflow_gt
    have h1_gt : ((c.y0Up : ℝ) / (S : ℝ)) / D_val < 1 := lt_of_lt_of_le hendB.1 hF_le_1
    have hstrict := transitT_strictMono (lt_of_lt_of_le hy_pos hy_le_y0) hp.e_ge_D hMy0 h1_gt (lt_trans h1_gt hw_gt_1) hw_gt_1
    linarith

/-- Step 2 of joint synchronization: schedule `B`'s starting nonfull fraction `u = um / m`
strictly exceeds `rrAUp / S` (else `B` contradicts `hB_end0` and `hB_endR` via `D`-evolution). -/
private lemma joint_B_um_gt_Rplus {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {loN hiN eN : ℕ} {c : OuterCommon} (hp : OuterCommonProps loN hiN eN c)
    {x : ℝ} (hminB : (T_val - w_val * x) / (1 - w_val) ≤ vecMinLoad (by omega) (loadsOf (schedB m hm) τ))
    {tB_start : ℕ} (htB_le : tB_start ≤ τ.length)
    (hum_le : nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states tB_start) ≤ lm m)
    (hy_le_y0 : (T_val - w_val * x) / (1 - w_val) ≤ (c.y0Up : ℝ) / (S : ℝ))
    (hq0_gt : (c.y0Up : ℝ) / (S : ℝ) / D_val < (c.q0Lo : ℝ) / (S : ℝ))
    (hall_critB : ∀ k : Fin τ.length, tB_start ≤ k.1 →
      isCrossingStep (traceB m hm τ) ((T_val - w_val * x) / (1 - w_val)) k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1))
    (hB_crit_cap : ∀ k : Fin τ.length,
      nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states k.1) ≤ lm m →
      isCrossingStep (traceB m hm τ) ((T_val - w_val * x) / (1 - w_val)) k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1) →
      G_fn ((eN : ℝ) / (E_DEN : ℝ)) ((c.capLo : ℝ) / (S : ℝ)) ((τ.take (k.1 + 1)).sum / (m : ℝ)) ≤
        (traceB m hm τ).caps k.1)
    (hFB_ge_q0 : (c.q0Lo : ℝ) / (S : ℝ) ≤
      potF (lm m) ((T_val - w_val * x) / (1 - w_val))
        (nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states tB_start))
        (by have := two_lm_lt hm; omega) ((traceB m hm τ).states tB_start))
    (hFB_ge_lin : (c.q0Lo : ℝ) / (S : ℝ) + (112 / 100 : ℝ) * ((c.p0Lo : ℝ) / (S : ℝ) -
        (nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states tB_start) : ℝ) / (m : ℝ) - eta_val) ≤
      potF (lm m) ((T_val - w_val * x) / (1 - w_val))
        (nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states tB_start))
        (by have := two_lm_lt hm; omega) ((traceB m hm τ).states tB_start))
    (hp_gt : divUp (15 * c.hiUp) 53 + EPS_FP < c.p0Lo)
    (hB_end0 : S < c.q0Lo + (112 * (c.p0Lo - EPS_FP)) / 100)
    (hB_endR : S < linearFlowFP (c.q0Lo + (112 * (c.p0Lo - divUp (15 * c.hiUp) 53 - EPS_FP)) / 100)
      (divUp (15 * c.hiUp) 53) c.y0Up D_NUM D_DEN) :
    ((divUp (15 * c.hiUp) 53 : ℕ) : ℝ) / (S : ℝ) <
      (nonfullCount ((T_val - w_val * x) / (1 - w_val)) ((traceB m hm τ).states tB_start) : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  set y : ℝ := (T_val - w_val * x) / (1 - w_val)
  set y0R : ℝ := (c.y0Up : ℝ) / (S : ℝ)
  set q0R : ℝ := (c.q0Lo : ℝ) / (S : ℝ)
  set p0R : ℝ := (c.p0Lo : ℝ) / (S : ℝ)
  set rrAUp := divUp (15 * c.hiUp) 53
  set um := nonfullCount y ((traceB m hm τ).states tB_start)
  by_contra hle_Rplus
  push Not at hle_Rplus
  revert hB_end0 hB_endR
  -- Run linear D-evolution on B from tB_start to τ.length (since capB ≥ D * v everywhere!)
  let NB := τ.length - tB_start
  let FB : ℕ → ℝ := fun i =>
    let t' := min (tB_start + i) τ.length
    let nf := nonfullCount y ((traceB m hm τ).states t')
    potF (lm m) y nf (by
      have h1 := trace_nonfull_anti (traceB m hm τ) hτ.1 y (le_min (Nat.le_add_right tB_start i) htB_le) (min_le_right _ _)
      change nonfullCount y ((traceB m hm τ).states t') ≤ um at h1
      dsimp only [nf]; have := two_lm_lt hm; omega) ((traceB m hm τ).states t')
  let CB_steps : Finset (Fin NB) := Finset.univ.filter (fun k : Fin NB => isCrossingStep (traceB m hm τ) y (tB_start + k.1))
  have hCB_card : CB_steps.card = um := by
    have hcr := trace_crossings_card (traceB m hm τ) hτ.1 y htB_le le_rfl
    have hend : nonfullCount y ((traceB m hm τ).states τ.length) = 0 :=
      nonfullCount_eq_zero_of_min_ge (m := m) (by omega) (by simpa [traceB] using hminB)
    rw [hend, Nat.sub_zero] at hcr; dsimp only [um]; rw [← hcr]
    refine Finset.card_bij (fun k _ => (⟨tB_start + k.1, by omega⟩ : Fin τ.length))
      (fun k hk => by simp only [CB_steps, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact ⟨by omega, by omega, hk⟩)
      (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1 - tB_start, by omega⟩, by simp only [CB_steps, Finset.mem_filter, Finset.mem_univ, true_and]; convert hj.2.2; omega,
          Fin.ext (by simp; omega)⟩)
  have hFB0_eq : FB 0 = potF (lm m) y um (by have := two_lm_lt hm; omega) ((traceB m hm τ).states tB_start) := by
    simp [FB, um, Nat.min_eq_left htB_le]
  have hFB0_gt : y / D_val < FB 0 := by
    rw [hFB0_eq]
    have h1 : y / D_val ≤ y0R / D_val := div_le_div_of_nonneg_right hy_le_y0 (le_of_lt D_val_pos)
    linarith [hFB_ge_q0, hq0_gt]
  have hFBN_le_1 : FB NB ≤ 1 := by
    have hminN : min (tB_start + NB) τ.length = τ.length := by omega
    have hend : nonfullCount y ((traceB m hm τ).states τ.length) = 0 :=
      nonfullCount_eq_zero_of_min_ge (m := m) (by omega) (by simpa [traceB] using hminB)
    dsimp only [FB]; simp only [hminN, hend]; rw [potF_zero, traceB_sum, List.take_length]; exact hτ.2.1
  have hFB_mono : ∀ k : Fin NB, FB k.1 ≤ FB (k.1 + 1) := by
    intro k
    have hk_lt : tB_start + k.1 < τ.length := by omega
    have hmin1 : min (tB_start + k.1) τ.length = tB_start + k.1 := Nat.min_eq_left (by omega)
    have hmin2 : min (tB_start + (k.1 + 1)) τ.length = tB_start + k.1 + 1 := Nat.min_eq_left (by omega)
    dsimp only [FB]; simp only [hmin1, hmin2]
    rcases trace_nonfull_step_cases (traceB m hm τ) hτ.1 y hk_lt with hcr | hncr
    · have hnf_le := (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_add_right tB_start k.1) (le_of_lt hk_lt)).trans hum_le
      have hfull := ge_of_nonfullCount_le y ((traceB m hm τ).states (tB_start + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ hnf_le
      have hstep := potF_step (by omega) (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)))
        (by unfold isCrossingStep at hcr; have := two_lm_lt hm; omega)
        ((traceB m hm τ).states (tB_start + k.1))
        (schedChoice (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states (tB_start + k.1))
          (τ.get ⟨tB_start + k.1, hk_lt⟩) ((traceB m hm τ).caps (tB_start + k.1)))
        (τ.get ⟨tB_start + k.1, hk_lt⟩)
      rw [← (traceB m hm τ).step (tB_start + k.1) hk_lt] at hstep
      have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1)))
          (by have := two_lm_lt hm; omega) ((traceB m hm τ).states (tB_start + k.1)) =
          potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)) + 1)
          (by unfold isCrossingStep at hcr; have := two_lm_lt hm; omega) ((traceB m hm τ).states (tB_start + k.1)) := by
        congr 1; unfold isCrossingStep at hcr; exact hcr.symm
      rw [hEq]
      have hp_pos : 0 < τ.get ⟨tB_start + k.1, hk_lt⟩ := hτ.1 _ (List.get_mem τ ⟨tB_start + k.1, hk_lt⟩)
      have hnn : 0 ≤ (τ.get ⟨tB_start + k.1, hk_lt⟩ + sortedLoads ((traceB m hm τ).states (tB_start + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ - y) / (m : ℝ) :=
        div_nonneg (by linarith only [hp_pos, hfull]) (le_of_lt hm_pos)
      linarith only [hstep, hnn]
    · have hnf_le := (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_add_right tB_start k.1) (le_of_lt hk_lt)).trans hum_le
      have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)))
          (by have := two_lm_lt hm; omega) ((traceB m hm τ).states (tB_start + k.1 + 1)) =
          potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1)))
          (by have := two_lm_lt hm; omega) ((traceB m hm τ).states (tB_start + k.1 + 1)) := by
        congr 1
      rw [hEq]; exact potF_mono (lm m) y _ _ (trace_mono (traceB m hm τ) hτ.1 (Nat.le_succ _) (by omega))
  have hFB_crit : ∀ k : Fin NB, k ∈ CB_steps → (D_val * FB (k.1 + 1) - y) / (m : ℝ) ≤ FB (k.1 + 1) - FB k.1 := by
    intro k hk
    simp only [CB_steps, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_lt : tB_start + k.1 < τ.length := by omega
    have hmin1 : min (tB_start + k.1) τ.length = tB_start + k.1 := Nat.min_eq_left (by omega)
    have hmin2 : min (tB_start + (k.1 + 1)) τ.length = tB_start + k.1 + 1 := Nat.min_eq_left (by omega)
    have hnf_le := (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_add_right tB_start k.1) (le_of_lt hk_lt)).trans hum_le
    have hcrit := hall_critB ⟨tB_start + k.1, hk_lt⟩ (Nat.le_add_right tB_start k.1) hk
    have hrej := critical_crossing_rejected (traceB m hm τ) hτ.1 y hk_lt hnf_le hk hcrit
    have hcap_ge_D : D_val * ((τ.take (tB_start + k.1 + 1)).sum / (m : ℝ)) ≤ (traceB m hm τ).caps (tB_start + k.1) := by
      have hcap := hB_crit_cap ⟨tB_start + k.1, hk_lt⟩ hnf_le hk hcrit
      exact (G_fn_ge_D _ _ _).trans hcap
    have hF_le_v : FB (k.1 + 1) ≤ (τ.take (tB_start + k.1 + 1)).sum / (m : ℝ) := by
      dsimp only [FB]; simp only [hmin2]
      rw [← traceB_sum hm τ (tB_start + k.1 + 1)]
      exact potF_le_avg (by omega) _ _ _ _ _ (fun i =>
        ge_of_nonfullCount_le y _ _ (by
          have hnf_le' : nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)) ≤ lm m :=
            (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_succ (tB_start + k.1)) (by omega)).trans hnf_le
          change nonfullCount y _ ≤ lm m + i.1; omega))
    have hstep := potF_step (by omega) (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)))
      (by unfold isCrossingStep at hk; have := two_lm_lt hm; omega)
      ((traceB m hm τ).states (tB_start + k.1))
      (schedChoice (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states (tB_start + k.1))
        (τ.get ⟨tB_start + k.1, hk_lt⟩) ((traceB m hm τ).caps (tB_start + k.1)))
      (τ.get ⟨tB_start + k.1, hk_lt⟩)
    rw [← (traceB m hm τ).step (tB_start + k.1) hk_lt] at hstep
    have hnum : D_val * FB (k.1 + 1) - y ≤
        τ.get ⟨tB_start + k.1, hk_lt⟩ + sortedLoads ((traceB m hm τ).states (tB_start + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ - y := by
      have hmul := mul_le_mul_of_nonneg_left hF_le_v (le_of_lt D_val_pos)
      linarith only [hmul, hcap_ge_D, hrej]
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hm_pos)
    dsimp only [FB] at hdiv ⊢; simp only [hmin1, hmin2] at hdiv ⊢
    have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1)))
        (by have := two_lm_lt hm; omega) ((traceB m hm τ).states (tB_start + k.1)) =
        potF (lm m) y (nonfullCount y ((traceB m hm τ).states (tB_start + k.1 + 1)) + 1)
        (by unfold isCrossingStep at hk; have := two_lm_lt hm; omega) ((traceB m hm τ).states (tB_start + k.1)) := by
      congr 1; unfold isCrossingStep at hk; exact hk.symm
    rw [hEq]; linarith only [hstep, hdiv]
  have hevolB := lem_linear_evolution D_val_pos (by omega) FB CB_steps hFB0_gt hFB_mono hFB_crit
  rw [hCB_card, hFB0_eq] at hevolB
  have hFB_le_U : potF (lm m) y um (by have := two_lm_lt hm; omega) ((traceB m hm τ).states tB_start) ≤
      y / D_val + (1 - y / D_val) * Real.exp (-D_val * ((um : ℝ) / (m : ℝ))) := by
    have h1 : (potF (lm m) y um (by have := two_lm_lt hm; omega) ((traceB m hm τ).states tB_start) - y / D_val) *
        Real.exp (D_val * ((um : ℝ) / (m : ℝ))) ≤ 1 - y / D_val := by linarith only [hevolB, hFBN_le_1]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-D_val * ((um : ℝ) / (m : ℝ)))))
    rw [mul_assoc, ← Real.exp_add] at h2
    have h0 : D_val * ((um : ℝ) / (m : ℝ)) + -D_val * ((um : ℝ) / (m : ℝ)) = 0 := by ring
    rw [h0, Real.exp_zero, mul_one] at h2; linarith only [h2]
  intro hB_end0 hB_endR
  -- Apply lem_conv_elim on [0, rrAUp/S] with S0' = q0R + 1.12 * (p0R - rrAUp/S - eta) and η' = 0!
  set S0' : ℝ := q0R + (112 / 100 : ℝ) * (p0R - (rrAUp : ℝ) / (S : ℝ) - eta_val)
  have hlin_S0' : S0' + (112 / 100 : ℝ) * ((rrAUp : ℝ) / (S : ℝ) - (um : ℝ) / (m : ℝ) - 0) ≤
      potF (lm m) y um (by have := two_lm_lt hm; omega) ((traceB m hm τ).states tB_start) := by
    dsimp only [S0']; linarith only [hFB_ge_lin]
  have hS0'_le : S0' ≤ potF (lm m) y um (by have := two_lm_lt hm; omega) ((traceB m hm τ).states tB_start) := by
    linarith only [hlin_S0', hle_Rplus]
  have hy0_lt_D : y0R < D_val := by
    have h2 : c.y0Up ≤ (1001 * S) / 1000 := by
      rw [hp.y0Up_eq]; unfold divUp
      have h3 : ((913 * D_OUT - 550 * loN) * S + 450 * D_OUT - 1) / (450 * D_OUT) ≤
          ((913 * D_OUT - 550 * 23705600) * S + 450 * D_OUT - 1) / (450 * D_OUT) := by
        apply Nat.div_le_div_right
        have := hp.lo_ge
        have hsub_le : 913 * D_OUT - 550 * loN ≤ 913 * D_OUT - 550 * 23705600 := by omega
        have hmul_le := Nat.mul_le_mul_right S hsub_le
        omega
      exact h3.trans (by unfold D_OUT S; omega)
    have h3 : y0R ≤ 1001 / 1000 := by
      have : (c.y0Up : ℝ) ≤ (1001 * S / 1000 : ℕ) := by exact_mod_cast h2
      dsimp only [y0R]; rw [div_le_iff₀ S_pos]
      have h4 : ((1001 * S / 1000 : ℕ) : ℝ) = (1001 / 1000 : ℝ) * (S : ℝ) := by unfold S; norm_num
      linarith only [this, h4]
    have hD_gt : (1001 / 1000 : ℝ) < D_val := by unfold D_val; norm_num
    linarith only [h3, hD_gt]
  have hend0' : 1 < S0' + (112 / 100 : ℝ) * ((rrAUp : ℝ) / (S : ℝ) - 0) := by
    have h1 : (S : ℝ) < (c.q0Lo : ℝ) + ((112 * (c.p0Lo - EPS_FP) / 100 : ℕ) : ℝ) := by exact_mod_cast hB_end0
    have h2 := nat_div_le_real_div (112 * (c.p0Lo - EPS_FP)) 100
    have h12 : (S : ℝ) < (c.q0Lo : ℝ) + ((112 * (c.p0Lo - EPS_FP) : ℕ) : ℝ) / ((100 : ℕ) : ℝ) := by
      linarith only [h1, h2]
    have hsub : ((c.p0Lo - EPS_FP : ℕ) : ℝ) = (c.p0Lo : ℝ) - (EPS_FP : ℝ) := Nat.cast_sub (by omega)
    have hdiv := div_lt_div_of_pos_right h12 S_pos
    rw [div_self (ne_of_gt S_pos), add_div] at hdiv
    have heta : (EPS_FP : ℝ) / (S : ℝ) = eta_val := by unfold EPS_FP S eta_val; norm_num
    dsimp only [S0', q0R, p0R]
    push_cast at hdiv; rw [hsub] at hdiv
    have hrw : (112 * ((c.p0Lo : ℝ) - (EPS_FP : ℝ))) / 100 / (S : ℝ) =
        (112 / 100 : ℝ) * ((c.p0Lo : ℝ) / (S : ℝ) - eta_val) := by rw [← heta]; ring
    rw [hrw] at hdiv; linarith only [hdiv]
  have hendR' : 1 < y0R / D_val + (S0' - (112 / 100 : ℝ) * 0 - y0R / D_val) *
      Real.exp (D_val * ((rrAUp : ℝ) / (S : ℝ))) := by
    have hlf_pos : 0 < linearFlowFP (c.q0Lo + (112 * (c.p0Lo - rrAUp - EPS_FP)) / 100) rrAUp c.y0Up D_NUM D_DEN :=
      lt_trans (by unfold S; omega) hB_endR
    obtain ⟨_, hlf_le⟩ := linearFlowFP_sound (by unfold D_NUM; omega) (by unfold D_DEN; omega) hlf_pos
    rw [← D_val_eq_ratio] at hlf_le
    have h1 : (1 : ℝ) < ((linearFlowFP (c.q0Lo + (112 * (c.p0Lo - rrAUp - EPS_FP)) / 100) rrAUp c.y0Up D_NUM D_DEN : ℕ) : ℝ) / (S : ℝ) := by
      rw [one_lt_div S_pos]; exact_mod_cast hB_endR
    have harg_le : ((c.q0Lo + (112 * (c.p0Lo - rrAUp - EPS_FP)) / 100 : ℕ) : ℝ) / (S : ℝ) ≤ S0' := by
      have hdiv := nat_div_le_real_div (112 * (c.p0Lo - rrAUp - EPS_FP)) 100
      have hsub : ((c.p0Lo - rrAUp - EPS_FP : ℕ) : ℝ) = (c.p0Lo : ℝ) - (rrAUp : ℝ) - (EPS_FP : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have heta : (EPS_FP : ℝ) / (S : ℝ) = eta_val := by unfold EPS_FP S eta_val; norm_num
      dsimp only [S0', q0R, p0R]; push_cast; rw [add_div]
      have h2 := div_le_div_of_nonneg_right hdiv (le_of_lt S_pos)
      push_cast at h2; rw [hsub] at h2
      have hrw : (112 * ((c.p0Lo : ℝ) - (rrAUp : ℝ) - (EPS_FP : ℝ))) / 100 / (S : ℝ) =
          (112 / 100 : ℝ) * ((c.p0Lo : ℝ) / (S : ℝ) - (rrAUp : ℝ) / (S : ℝ) - eta_val) := by
        rw [← heta]; ring
      linarith only [h2, hrw]
    have hexp_nn : 0 ≤ Real.exp (D_val * ((rrAUp : ℝ) / (S : ℝ))) := le_of_lt (Real.exp_pos _)
    simp only [mul_zero, sub_zero]
    have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_right harg_le (y0R / D_val)) hexp_nn
    linarith only [h1, hlf_le, hmul]
  exact lem_conv_elim D_val_pos hy_le_y0 hy0_lt_D (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos))
    (by norm_num) le_rfl (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos))
    hS0'_le hlin_S0' hFB_le_U hend0' hendR'

/-- Step 3 of joint synchronization: starting state `tA_start` of schedule `A` at `x ≥ cut_val`. -/
private lemma joint_A_start {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {loN hiN eN : ℕ} {c : OuterCommon} (hp : OuterCommonProps loN hiN eN c)
    (hcut_lo : 25653760 ≤ loN)
    (hs0_gt : divUp (11 * S) 62500 < (91 * c.loLo) / 106)
    {x : ℝ} (hx_lo : (loN : ℝ) / (D_OUT : ℝ) ≤ x) (hx_hi : x ≤ (hiN : ℝ) / (D_OUT : ℝ))
    (hminA : x ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τ)) :
    let rALo := (2999 * c.loLo) / 10600
    let rrAUp := divUp (15 * c.hiUp) 53
    let s0Lo := (91 * c.loLo) / 106 - divUp (11 * S) 62500
    cut_val ≤ x ∧
    ∃ (tA_start : ℕ) (_htA_le : tA_start ≤ τ.length),
      let sm := nonfullCount x ((traceA m hm τ).states tA_start)
      sm ≤ km m ∧
      (sm : ℝ) / (m : ℝ) ≤ (rrAUp : ℝ) / (S : ℝ) ∧
      (∀ k : Fin τ.length, tA_start ≤ k.1 → isCrossingStep (traceA m hm τ) x k.1 →
        isCritical (km m) (two_km_lt hm) alpha_val ((traceA m hm τ).states k.1)) ∧
      ((s0Lo : ℝ) / (S : ℝ) + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) ≤
        (τ.take tA_start).sum / (m : ℝ)) := by
  intro rALo rrAUp s0Lo
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m_le_eta : 1 / (m : ℝ) ≤ eta_val := by
    unfold eta_val; exact one_div_le_one_div_of_le (by norm_num) hm_ge
  have hx_ge_cut : cut_val ≤ x := by
    have h1 : cut_val ≤ (loN : ℝ) / (D_OUT : ℝ) := by
      have : (25653760 : ℝ) ≤ (loN : ℝ) := by exact_mod_cast hcut_lo
      have h2 : cut_val = 25653760 / (D_OUT : ℝ) := by unfold cut_val D_OUT; norm_num
      rw [h2]; exact div_le_div_of_nonneg_right this (le_of_lt D_OUT_pos)
    exact h1.trans hx_lo
  have hx_le_X : x ≤ X_val := by
    have h1 : (hiN : ℝ) / (D_OUT : ℝ) ≤ X_val := by
      have : (hiN : ℝ) ≤ 26844928 := by exact_mod_cast hp.hi_le
      have h2 : X_val = 26844928 / (D_OUT : ℝ) := by unfold X_val D_OUT; norm_num
      rw [h2]; exact div_le_div_of_nonneg_right this (le_of_lt D_OUT_pos)
    exact hx_hi.trans h1
  have htA_eq : min (alpha_val * x) (x - 1 / 2) = x - 1 / 2 := by
    apply min_eq_right
    unfold alpha_val X_val at *; linarith
  obtain ⟨tA_start, htA_le, hsm_le, hall_critA, hFA_ge_S, hFA_ge_lin, _⟩ :=
    lem_start_unified (km_pos hm) (two_km_lt hm) (by unfold alpha_val; norm_num)
      (by unfold alpha_val; norm_num) (traceA m hm τ) hτ.1
      (lt_of_lt_of_le (by unfold cut_val; norm_num) hx_ge_cut)
      (by rw [htA_eq]; unfold cut_val at hx_ge_cut; linarith)
      (by rw [htA_eq]; linarith)
      (by simpa [traceA] using hminA)
      (Or.inl ⟨hτ.2.2, lt_of_lt_of_le (by unfold cut_val; norm_num) hx_ge_cut, rfl,
        fun k hle hcr hcrit => schedA_crit_crossing_large hm hτ.1 hx_ge_cut k hle hcr hcrit⟩)
  set sm := nonfullCount x ((traceA m hm τ).states tA_start)
  set kfrac : ℝ := (km m : ℝ) / (m : ℝ)
  have hk_b := k_bounds hm
  have hRA_eq : min kfrac (kfrac * (1 - alpha_val) * x / (x - min (alpha_val * x) (x - 1 / 2))) = kfrac * x / tA_val := by
    rw [htA_eq]
    have h1 : kfrac * (1 - alpha_val) * x / (x - (x - 1 / 2)) = kfrac * x / tA_val := by
      unfold alpha_val tA_val; ring
    rw [h1]; apply min_eq_right
    have hk_nn : 0 ≤ kfrac := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
    have hxt : x / tA_val ≤ 1 := by unfold X_val tA_val at *; linarith
    rw [mul_div_assoc]; nlinarith
  have hsm_le_km : sm ≤ km m := by
    have h1 : Nat.floor (kfrac * x / tA_val * (m : ℝ)) ≤ km m := by
      have hxt : x / tA_val ≤ 1 := by unfold X_val tA_val at *; linarith
      have hk_nn : 0 ≤ kfrac := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
      have hkm_eq : kfrac * (m : ℝ) = (km m : ℝ) := by dsimp only [kfrac]; field_simp [ne_of_gt hm_pos]
      have hmul : kfrac * x / tA_val * (m : ℝ) = (km m : ℝ) * (x / tA_val) := by rw [← hkm_eq]; ring
      rw [hmul]; exact Nat.floor_le_of_le (by nlinarith)
    rw [hRA_eq] at hsm_le; omega
  have hRA_lo : (rALo : ℝ) / (S : ℝ) ≤ kfrac * x / tA_val := by
    have hdiv := div_le_div_of_nonneg_right (nat_div_le_real_div (2999 * c.loLo) 10600) (le_of_lt S_pos)
    have h1 : ((2999 * c.loLo : ℕ) : ℝ) / ((10600 : ℕ) : ℝ) / (S : ℝ) = (K_val - eta_val) * ((c.loLo : ℝ) / (S : ℝ)) / tA_val := by
      unfold K_val eta_val tA_val; push_cast; ring
    rw [h1] at hdiv
    refine hdiv.trans (div_le_div_of_nonneg_right ?_ (by unfold tA_val; norm_num))
    exact mul_le_mul hk_b.1 (hp.loLo_le.trans hx_lo) (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos))
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos))
  have hRA_hi : kfrac * x / tA_val ≤ (rrAUp : ℝ) / (S : ℝ) := by
    have hup := div_le_div_of_nonneg_right (real_div_le_divUp (15 * c.hiUp) 53 (by omega)) (le_of_lt S_pos)
    have h1 : ((15 * c.hiUp : ℕ) : ℝ) / ((53 : ℕ) : ℝ) / (S : ℝ) = K_val * ((c.hiUp : ℝ) / (S : ℝ)) / tA_val := by
      unfold K_val tA_val; push_cast; ring
    rw [h1] at hup
    refine le_trans (div_le_div_of_nonneg_right ?_ (by unfold tA_val; norm_num)) hup
    exact mul_le_mul hk_b.2 (hx_hi.trans hp.hi_le_hiUp)
      (le_trans (by unfold cut_val; norm_num) hx_ge_cut) (by unfold K_val; norm_num)
  have hsm_le_Rplus : (sm : ℝ) / (m : ℝ) ≤ (rrAUp : ℝ) / (S : ℝ) := by
    rw [hRA_eq] at hsm_le
    have hR_nn : 0 ≤ kfrac * x / tA_val := by
      have : 0 ≤ kfrac := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
      have : 0 ≤ x := by unfold cut_val at hx_ge_cut; linarith
      unfold tA_val; positivity
    have h1 : (sm : ℝ) / (m : ℝ) ≤ kfrac * x / tA_val := by
      rw [div_le_iff₀ hm_pos]
      exact (Nat.cast_le.mpr hsm_le).trans (Nat.floor_le (mul_nonneg hR_nn (le_of_lt hm_pos)))
    exact h1.trans hRA_hi
  have hγA_ge : gammaA_val ≤ (x - min (alpha_val * x) (x - 1 / 2)) * (1 + (1 - 2 * kfrac) / (kfrac * alpha_val)) := by
    rw [htA_eq]
    have hk_pos : 0 < kfrac := div_pos (Nat.cast_pos.mpr (km_pos hm)) hm_pos
    have hα_pos : 0 < alpha_val := by unfold alpha_val; norm_num
    have h1 : (1 - 2 * K_val) / (K_val * alpha_val) ≤ (1 - 2 * kfrac) / (kfrac * alpha_val) := by
      rw [div_le_div_iff₀ (by unfold K_val alpha_val; norm_num) (mul_pos hk_pos hα_pos)]
      nlinarith [hk_b.2]
    have hval : gammaA_val ≤ (1 / 2 : ℝ) * (1 + (1 - 2 * K_val) / (K_val * alpha_val)) := by
      unfold gammaA_val K_val alpha_val; norm_num
    have : x - (x - 1 / 2) = 1 / 2 := by ring
    rw [this]; linarith
  have hvA_ge : (s0Lo : ℝ) / (S : ℝ) + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) ≤
      (τ.take tA_start).sum / (m : ℝ) := by
    have hSA_ge : (s0Lo : ℝ) / (S : ℝ) + gammaA_val * eta_val ≤
        x - (x - min (alpha_val * x) (x - 1 / 2)) * (kfrac * x / tA_val) := by
      rw [htA_eq]
      have h1 : x - (x - (x - 1 / 2)) * (kfrac * x / tA_val) = x * (1 - kfrac / (2 * tA_val)) := by ring
      rw [h1]
      have h2 : (91 / 106 : ℝ) ≤ 1 - kfrac / (2 * tA_val) := by
        have hk_le := hk_b.2; unfold K_val at hk_le
        have h2tA : (2 * tA_val : ℝ) = 53 / 25 := by unfold tA_val; norm_num
        rw [h2tA]; linarith only [hk_le]
      have h3 : (((91 * c.loLo) / 106 : ℕ) : ℝ) / (S : ℝ) ≤ (91 / 106 : ℝ) * ((c.loLo : ℝ) / (S : ℝ)) := by
        have hd := div_le_div_of_nonneg_right (nat_div_le_real_div (91 * c.loLo) 106) (le_of_lt S_pos)
        refine hd.trans_eq ?_; push_cast; ring
      have h4 : gammaA_val * eta_val ≤ (divUp (11 * S) 62500 : ℝ) / (S : ℝ) := by
        have hup := div_le_div_of_nonneg_right (real_div_le_divUp (11 * S) 62500 (by omega)) (le_of_lt S_pos)
        refine le_trans ?_ hup
        unfold gammaA_val eta_val; push_cast; field_simp [ne_of_gt S_pos]; norm_num
      have hsub : (s0Lo : ℝ) / (S : ℝ) = (((91 * c.loLo) / 106 : ℕ) : ℝ) / (S : ℝ) - (divUp (11 * S) 62500 : ℝ) / (S : ℝ) := by
        dsimp only [s0Lo]; rw [Nat.cast_sub (le_of_lt hs0_gt), sub_div]
      have hx_ge : (c.loLo : ℝ) / (S : ℝ) ≤ x := hp.loLo_le.trans hx_lo
      have hlo_nn : 0 ≤ (c.loLo : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
      rw [hsub]; nlinarith
    have hF_le_v : potF (km m) x sm (by have := two_km_lt hm; omega) ((traceA m hm τ).states tA_start) ≤
        (τ.take tA_start).sum / (m : ℝ) := by
      rw [← traceA_sum hm τ tA_start]
      exact potF_le_avg (by omega) _ _ _ _ _ (fun i => ge_of_nonfullCount_le x _ _ (by change nonfullCount x _ ≤ km m + i.1; omega))
    have hFA_ge_S' : x - (x - min (alpha_val * x) (x - 1 / 2)) * (kfrac * x / tA_val) ≤
        potF (km m) x sm (by have := two_km_lt hm; omega) ((traceA m hm τ).states tA_start) := by
      have hS_eq : x - (x - min (alpha_val * x) (x - 1 / 2)) *
          min kfrac (kfrac * (1 - alpha_val) * x / (x - min (alpha_val * x) (x - 1 / 2))) =
          x - (x - min (alpha_val * x) (x - 1 / 2)) * (kfrac * x / tA_val) := by rw [hRA_eq]
      rw [← hS_eq]; exact hFA_ge_S
    have hlin : (x - (x - min (alpha_val * x) (x - 1 / 2)) * (kfrac * x / tA_val)) +
        gammaA_val * (kfrac * x / tA_val - (sm : ℝ) / (m : ℝ) - 1 / (m : ℝ)) ≤
        potF (km m) x sm (by have := two_km_lt hm; omega) ((traceA m hm τ).states tA_start) := by
      have hlin0 := hFA_ge_lin gammaA_val (by unfold gammaA_val; norm_num) hγA_ge
      have hL_eq : (x - (x - min (alpha_val * x) (x - 1 / 2)) *
            min kfrac (kfrac * (1 - alpha_val) * x / (x - min (alpha_val * x) (x - 1 / 2)))) +
          gammaA_val * (min kfrac (kfrac * (1 - alpha_val) * x / (x - min (alpha_val * x) (x - 1 / 2))) -
            (sm : ℝ) / (m : ℝ) - 1 / (m : ℝ)) =
          (x - (x - min (alpha_val * x) (x - 1 / 2)) * (kfrac * x / tA_val)) +
          gammaA_val * (kfrac * x / tA_val - (sm : ℝ) / (m : ℝ) - 1 / (m : ℝ)) := by rw [hRA_eq]
      rw [← hL_eq]; exact hlin0
    have hγ_pos : 0 < gammaA_val := by unfold gammaA_val; norm_num
    have hγ_eta_nn : 0 ≤ gammaA_val * eta_val := by unfold gammaA_val eta_val; norm_num
    rcases max_choice 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) with hmax | hmax
    · rw [hmax, mul_zero, add_zero]; linarith only [hSA_ge, hFA_ge_S', hF_le_v, hγ_eta_nn]
    · rw [hmax]; nlinarith only [hSA_ge, hlin, hF_le_v, hRA_lo, h1m_le_eta, hγ_pos]
  exact ⟨hx_ge_cut, tA_start, htA_le, hsm_le_km, hsm_le_Rplus, hall_critA, hvA_ge⟩

private lemma unpack_checkJointBox {jp : JointParams} {aN bN : ℕ}
    (h : checkJointBox jp aN bN = true) :
    let aLo := (aN * S) / D_IN
    let bUp := divUp (bN * S) D_IN
    let vLo := flowFP jp.q0Lo (jp.p0Lo - (bUp + EPS_FP)) jp.y0Up jp.eN jp.capLo
    let dFp := (195 * S) / 1000 - EPS_FP
    let hUp := min (S / 10) (jp.rrAUp - aLo)
    let gainLo := ((dFp - hUp) * S) / (bUp + dFp)
    let startLo := vLo + (gainLo * (jp.s0Lo - vLo)) / S
    let jUp := divUp ((vLo - jp.s0Lo) * 25) 44
    let c1 := min (S / 2) ((gainLo * 44) / 25)
    let c2 := min (S / 10 - EPS_FP) (jp.rALo - (bUp + jUp))
    let creditLo := (c1 * c2) / S
    (aN < bN ∧ bN ≤ 19968) ∧
    (jp.y0Up * D_DEN < vLo * D_NUM) ∧
    (hUp < dFp) ∧
    (0 < gainLo ∧ gainLo < S) ∧
    (S < flowFP startLo aLo jp.y0Up jp.eN jp.capLo + creditLo) := by
  unfold checkJointBox at h
  dsimp only at h
  obtain ⟨h1, h⟩ := if_prop_false_eq_true h
  obtain ⟨h2, h⟩ := if_prop_false_eq_true h
  obtain ⟨h3, h⟩ := if_prop_false_eq_true h
  obtain ⟨h4, h⟩ := if_prop_false_eq_true h
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not,
    decide_eq_true_eq] at h1 h2 h3 h4 h
  exact ⟨h1, h2, h3, h4, h⟩

/-- Step 7 of joint synchronization: propagate `B`'s potential from `t_joint` to `τ.length`
via `lem_evolution` with `CB_rem` (size `rm`) and `L_steps` (size `hm_cnt`). -/
private lemma joint_B_final_evol {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {y y0R eR Mlo w0 Δ0 : ℝ}
    (hy_pos : 0 < y) (hy_le_y0 : y ≤ y0R) (hp_eD : D_val ≤ eR) (hMy0 : y0R < Mlo)
    (hw0_gt : y0R / D_val < w0) (hΔ0_nn : 0 ≤ Δ0)
    (hminB : y ≤ vecMinLoad (by omega) (loadsOf (schedB m hm) τ))
    {tB_start t_joint : ℕ} (htB_le_j : tB_start ≤ t_joint) (ht_joint_le : t_joint ≤ τ.length)
    (hrm_le_lm : nonfullCount y ((traceB m hm τ).states t_joint) ≤ lm m)
    {hm_cnt : ℕ} (hhm_le_dm : hm_cnt ≤ (195 * m) / 1000)
    (hall_critB : ∀ k : Fin τ.length, tB_start ≤ k.1 → isCrossingStep (traceB m hm τ) y k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1))
    (hB_crit_cap : ∀ k : Fin τ.length, nonfullCount y ((traceB m hm τ).states k.1) ≤ lm m →
      isCrossingStep (traceB m hm τ) y k.1 →
      isCritical (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states k.1) →
      G_fn eR Mlo ((τ.take (k.1 + 1)).sum / (m : ℝ)) ≤ (traceB m hm τ).caps k.1)
    {L_steps : Finset (Fin (τ.length - t_joint))}
    (hdisj_BL : Disjoint (Finset.univ.filter (fun k : Fin (τ.length - t_joint) => isCrossingStep (traceB m hm τ) y (t_joint + k.1))) L_steps)
    (hL_card : L_steps.card = hm_cnt)
    (hL_large : ∀ k ∈ L_steps, (1 : ℝ) / 2 < τ.get ⟨t_joint + k.1, by omega⟩)
    (hCB_rem_card : (Finset.univ.filter (fun k : Fin (τ.length - t_joint) => isCrossingStep (traceB m hm τ) y (t_joint + k.1))).card =
      nonfullCount y ((traceB m hm τ).states t_joint))
    (hstart : w0 + Δ0 ≤ potF (lm m) y (nonfullCount y ((traceB m hm τ).states t_joint) + hm_cnt)
      (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states t_joint)) :
    let rm := nonfullCount y ((traceB m hm τ).states t_joint)
    ∃ Fend : ℝ, Fend ≤ 1 ∧
      y0R / D_val < Fend - Δ0 - (hm_cnt : ℝ) / (2 * (m : ℝ)) ∧
      transitT y0R eR Mlo w0 + (rm : ℝ) / (m : ℝ) ≤
        transitT y0R eR Mlo (Fend - Δ0 - (hm_cnt : ℝ) / (2 * (m : ℝ))) := by
  intro rm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlm_eq : lm m = (39 * m) / 100 := rfl
  let NJ := τ.length - t_joint
  let CB_rem : Finset (Fin NJ) := Finset.univ.filter (fun k : Fin NJ => isCrossingStep (traceB m hm τ) y (t_joint + k.1))
  let remL : ℕ → ℕ := fun i => (L_steps.filter (fun k : Fin NJ => i ≤ k.1)).card
  let Fj : ℕ → ℝ := fun i =>
    let t' := min (t_joint + i) τ.length
    let nf := nonfullCount y ((traceB m hm τ).states t')
    potF (lm m) y (nf + remL i) (by
      have h1 := trace_nonfull_anti (traceB m hm τ) hτ.1 y (le_min (Nat.le_add_right t_joint i) ht_joint_le) (min_le_right _ _)
      change nonfullCount y ((traceB m hm τ).states t') ≤ rm at h1
      have h2 : remL i ≤ hm_cnt := by
        dsimp only [remL]; rw [← hL_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
      dsimp only [nf]; unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states t')
  have hFj0 : Fj 0 = potF (lm m) y (rm + hm_cnt) (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states t_joint) := by
    have hrem0 : remL 0 = hm_cnt := by
      dsimp only [remL]
      rw [Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _), hL_card]
    dsimp only [Fj]; simp only [add_zero, Nat.min_eq_left ht_joint_le, hrem0]; rfl
  have hFjN : Fj NJ ≤ 1 := by
    have hminN : min (t_joint + NJ) τ.length = τ.length := by omega
    have hend : nonfullCount y ((traceB m hm τ).states τ.length) = 0 :=
      nonfullCount_eq_zero_of_min_ge (m := m) (by omega) (by simpa [traceB] using hminB)
    have hremN : remL NJ = 0 := by
      dsimp only [remL]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; exact not_le.mpr k.2
    dsimp only [Fj]; simp only [hminN, hend, hremN, add_zero]
    rw [potF_zero, traceB_sum, List.take_length]; exact hτ.2.1
  have hremL_step : ∀ k : Fin NJ,
      (k ∈ L_steps → remL k.1 = remL (k.1 + 1) + 1) ∧
      (k ∉ L_steps → remL k.1 = remL (k.1 + 1)) := by
    intro k
    constructor
    · intro hk
      dsimp only [remL]
      have heq : L_steps.filter (fun j : Fin NJ => k.1 ≤ j.1) =
          insert k (L_steps.filter (fun j : Fin NJ => k.1 + 1 ≤ j.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hjL, hle⟩
          rcases eq_or_lt_of_le hle with heq' | hlt'
          · exact Or.inl (Fin.ext heq'.symm)
          · exact Or.inr ⟨hjL, hlt'⟩
        · rintro (rfl | ⟨hjL, hle⟩)
          · exact ⟨hk, le_rfl⟩
          · exact ⟨hjL, by omega⟩
      have hnot : k ∉ L_steps.filter (fun j : Fin NJ => k.1 + 1 ≤ j.1) := by simp
      rw [heq, Finset.card_insert_of_notMem hnot]
    · intro hk
      dsimp only [remL]
      congr 1; ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hjL, hle⟩
        refine ⟨hjL, ?_⟩
        rcases eq_or_lt_of_le hle with heq' | hlt'
        · exact absurd (show k ∈ L_steps by convert hjL; exact Fin.ext heq') hk
        · exact hlt'
      · rintro ⟨hjL, hle⟩; exact ⟨hjL, by omega⟩
  have hFj_mono : ∀ k : Fin NJ, Fj k.1 ≤ Fj (k.1 + 1) := by
    intro k
    have hk_lt : t_joint + k.1 < τ.length := by omega
    have hmin1 : min (t_joint + k.1) τ.length = t_joint + k.1 := Nat.min_eq_left (by omega)
    have hmin2 : min (t_joint + (k.1 + 1)) τ.length = t_joint + k.1 + 1 := Nat.min_eq_left (by omega)
    have hnf_le := (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_add_right t_joint k.1) (le_of_lt hk_lt)).trans hrm_le_lm
    have hfull := ge_of_nonfullCount_le y ((traceB m hm τ).states (t_joint + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ hnf_le
    dsimp only [Fj]; simp only [hmin1, hmin2]
    by_cases hkL : k ∈ L_steps
    · have hkB : ¬ isCrossingStep (traceB m hm τ) y (t_joint + k.1) := by
        have hnot := Finset.disjoint_right.mp hdisj_BL hkL
        simpa [CB_rem] using hnot
      have hnf_eq : nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) =
          nonfullCount y ((traceB m hm τ).states (t_joint + k.1)) :=
        (trace_nonfull_step_cases (traceB m hm τ) hτ.1 y hk_lt).resolve_left hkB
      have hrem_eq := (hremL_step k).1 hkL
      have hrem_le : remL (k.1 + 1) + 1 ≤ hm_cnt := by
        rw [← hrem_eq, ← hL_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
      have hstep := potF_step (by omega) (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) + remL (k.1 + 1))
        (by unfold lm at hrm_le_lm ⊢; omega)
        ((traceB m hm τ).states (t_joint + k.1))
        (schedChoice (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states (t_joint + k.1))
          (τ.get ⟨t_joint + k.1, hk_lt⟩) ((traceB m hm τ).caps (t_joint + k.1)))
        (τ.get ⟨t_joint + k.1, hk_lt⟩)
      rw [← (traceB m hm τ).step (t_joint + k.1) hk_lt] at hstep
      have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1)) + remL k.1)
          (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1)) =
          potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) + remL (k.1 + 1) + 1)
          (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1)) := by
        congr 1; omega
      rw [hEq]
      have hp_pos : 0 < τ.get ⟨t_joint + k.1, hk_lt⟩ := hτ.1 _ (List.get_mem τ ⟨t_joint + k.1, hk_lt⟩)
      have hnn : 0 ≤ (τ.get ⟨t_joint + k.1, hk_lt⟩ + sortedLoads ((traceB m hm τ).states (t_joint + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ - y) / (m : ℝ) :=
        div_nonneg (by linarith only [hp_pos, hfull]) (le_of_lt hm_pos)
      linarith only [hstep, hnn]
    · have hrem_eq := (hremL_step k).2 hkL
      have hrem_le : remL (k.1 + 1) ≤ hm_cnt := by
        rw [← hrem_eq, ← hL_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
      rcases trace_nonfull_step_cases (traceB m hm τ) hτ.1 y hk_lt with hcr | hncr
      · have hstep := potF_step (by omega) (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) + remL (k.1 + 1))
          (by unfold isCrossingStep at hcr; unfold lm at hrm_le_lm ⊢; omega)
          ((traceB m hm τ).states (t_joint + k.1))
          (schedChoice (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states (t_joint + k.1))
            (τ.get ⟨t_joint + k.1, hk_lt⟩) ((traceB m hm τ).caps (t_joint + k.1)))
          (τ.get ⟨t_joint + k.1, hk_lt⟩)
        rw [← (traceB m hm τ).step (t_joint + k.1) hk_lt] at hstep
        have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1)) + remL k.1)
            (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1)) =
            potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) + remL (k.1 + 1) + 1)
            (by unfold isCrossingStep at hcr; unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1)) := by
          congr 1; unfold isCrossingStep at hcr; omega
        rw [hEq]
        have hp_pos : 0 < τ.get ⟨t_joint + k.1, hk_lt⟩ := hτ.1 _ (List.get_mem τ ⟨t_joint + k.1, hk_lt⟩)
        have hnn : 0 ≤ (τ.get ⟨t_joint + k.1, hk_lt⟩ + sortedLoads ((traceB m hm τ).states (t_joint + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ - y) / (m : ℝ) :=
          div_nonneg (by linarith only [hp_pos, hfull]) (le_of_lt hm_pos)
        linarith only [hstep, hnn]
      · have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) + remL (k.1 + 1))
            (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1 + 1)) =
            potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1)) + remL k.1)
            (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1 + 1)) := by
          congr 1; omega
        rw [hEq]; exact potF_mono (lm m) y _ _ (trace_mono (traceB m hm τ) hτ.1 (Nat.le_succ _) (by omega))
  have hFj_L : ∀ k : Fin NJ, k ∈ L_steps → Fj k.1 + 1 / (2 * (m : ℝ)) ≤ Fj (k.1 + 1) := by
    intro k hkL
    have hk_lt : t_joint + k.1 < τ.length := by omega
    have hmin1 : min (t_joint + k.1) τ.length = t_joint + k.1 := Nat.min_eq_left (by omega)
    have hmin2 : min (t_joint + (k.1 + 1)) τ.length = t_joint + k.1 + 1 := Nat.min_eq_left (by omega)
    have hkB : ¬ isCrossingStep (traceB m hm τ) y (t_joint + k.1) := by
      have hnot := Finset.disjoint_right.mp hdisj_BL hkL
      simpa [CB_rem] using hnot
    have hnf_eq : nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) =
        nonfullCount y ((traceB m hm τ).states (t_joint + k.1)) :=
      (trace_nonfull_step_cases (traceB m hm τ) hτ.1 y hk_lt).resolve_left hkB
    have hrem_eq := (hremL_step k).1 hkL
    have hrem_le : remL (k.1 + 1) + 1 ≤ hm_cnt := by
      rw [← hrem_eq, ← hL_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hnf_le := (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_add_right t_joint k.1) (le_of_lt hk_lt)).trans hrm_le_lm
    have hfull := ge_of_nonfullCount_le y ((traceB m hm τ).states (t_joint + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ hnf_le
    have hlarge := hL_large k hkL
    dsimp only [Fj]; simp only [hmin1, hmin2]
    have hstep := potF_step (by omega) (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) + remL (k.1 + 1))
      (by unfold lm at hrm_le_lm ⊢; omega)
      ((traceB m hm τ).states (t_joint + k.1))
      (schedChoice (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states (t_joint + k.1))
        (τ.get ⟨t_joint + k.1, hk_lt⟩) ((traceB m hm τ).caps (t_joint + k.1)))
      (τ.get ⟨t_joint + k.1, hk_lt⟩)
    rw [← (traceB m hm τ).step (t_joint + k.1) hk_lt] at hstep
    have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1)) + remL k.1)
        (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1)) =
        potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) + remL (k.1 + 1) + 1)
        (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1)) := by
      congr 1; omega
    rw [hEq]
    have hinc : 1 / (2 * (m : ℝ)) ≤ (τ.get ⟨t_joint + k.1, hk_lt⟩ + sortedLoads ((traceB m hm τ).states (t_joint + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ - y) / (m : ℝ) := by
      have : 1 / (2 * (m : ℝ)) = ((1 : ℝ) / 2) / (m : ℝ) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith only [hlarge, hfull]) (le_of_lt hm_pos)
    linarith only [hstep, hinc]
  have hFj_C : ∀ k : Fin NJ, k ∈ CB_rem →
      Fj k.1 ≤ Fj (k.1 + 1) ∧
      (y0R / D_val < Fj k.1 → transitT y0R eR Mlo (Fj k.1) + 1 / (m : ℝ) ≤ transitT y0R eR Mlo (Fj (k.1 + 1))) := by
    intro k hkC
    refine ⟨hFj_mono k, fun hgt => ?_⟩
    have hkL : k ∉ L_steps := Finset.disjoint_left.mp hdisj_BL hkC
    have hrem_eq := (hremL_step k).2 hkL
    have hrem_le : remL (k.1 + 1) ≤ hm_cnt := by
      rw [← hrem_eq, ← hL_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
    simp only [CB_rem, Finset.mem_filter, Finset.mem_univ, true_and] at hkC
    have hk_lt : t_joint + k.1 < τ.length := by omega
    have hmin1 : min (t_joint + k.1) τ.length = t_joint + k.1 := Nat.min_eq_left (by omega)
    have hmin2 : min (t_joint + (k.1 + 1)) τ.length = t_joint + k.1 + 1 := Nat.min_eq_left (by omega)
    have hnf_le := (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_add_right t_joint k.1) (le_of_lt hk_lt)).trans hrm_le_lm
    have hcrit := hall_critB ⟨t_joint + k.1, hk_lt⟩ (by change tB_start ≤ t_joint + k.1; omega) hkC
    have hrej := critical_crossing_rejected (traceB m hm τ) hτ.1 y hk_lt hnf_le hkC hcrit
    have hcap := hB_crit_cap ⟨t_joint + k.1, hk_lt⟩ hnf_le hkC hcrit
    have hF_le_v : Fj (k.1 + 1) ≤ (τ.take (t_joint + k.1 + 1)).sum / (m : ℝ) := by
      dsimp only [Fj]; simp only [hmin2]
      rw [← traceB_sum hm τ (t_joint + k.1 + 1)]
      exact potF_le_avg (by omega) _ _ _ _ _ (fun i =>
        ge_of_nonfullCount_le y _ _ (by
          have hnf_le' : nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) ≤ lm m :=
            (trace_nonfull_anti (traceB m hm τ) hτ.1 y (Nat.le_succ (t_joint + k.1)) (by omega)).trans hnf_le
          change nonfullCount y _ ≤ lm m + i.1; omega))
    have hstep := potF_step (by omega) (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) + remL (k.1 + 1))
      (by unfold isCrossingStep at hkC; unfold lm at hrm_le_lm ⊢; omega)
      ((traceB m hm τ).states (t_joint + k.1))
      (schedChoice (lm m) (two_lm_lt hm) beta_val ((traceB m hm τ).states (t_joint + k.1))
        (τ.get ⟨t_joint + k.1, hk_lt⟩) ((traceB m hm τ).caps (t_joint + k.1)))
      (τ.get ⟨t_joint + k.1, hk_lt⟩)
    rw [← (traceB m hm τ).step (t_joint + k.1) hk_lt] at hstep
    have hF_diff : (G_fn eR Mlo (Fj (k.1 + 1)) - y0R) / (m : ℝ) ≤ Fj (k.1 + 1) - Fj k.1 := by
      have hG_mono := G_fn_mono (M := Mlo) (le_of_lt (lt_of_lt_of_le D_val_pos hp_eD)) hF_le_v
      have h1 : G_fn eR Mlo (Fj (k.1 + 1)) - y0R ≤
          τ.get ⟨t_joint + k.1, hk_lt⟩ + sortedLoads ((traceB m hm τ).states (t_joint + k.1)) ⟨lm m, by have := two_lm_lt hm; omega⟩ - y := by
        linarith only [hG_mono, hcap, hrej, hy_le_y0]
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
      dsimp only [Fj] at hdiv ⊢; simp only [hmin1, hmin2] at hdiv ⊢
      have hEq : potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1)) + remL k.1)
          (by unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1)) =
          potF (lm m) y (nonfullCount y ((traceB m hm τ).states (t_joint + k.1 + 1)) + remL (k.1 + 1) + 1)
          (by unfold isCrossingStep at hkC; unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states (t_joint + k.1)) := by
        congr 1; unfold isCrossingStep at hkC; omega
      rw [hEq]; linarith only [hstep, hdiv]
    have hT_step := transitT_step_ge (lt_of_lt_of_le hy_pos hy_le_y0) hp_eD hMy0 hgt (hFj_mono k)
    have hG_pos : 0 < G_fn eR Mlo (Fj (k.1 + 1)) - y0R := by
      linarith only [G_fn_gt_z (z := y0R) (e := eR) (M := Mlo) (lt_of_lt_of_le hgt (hFj_mono k))]
    have h1m_le : 1 / (m : ℝ) ≤ (Fj (k.1 + 1) - Fj k.1) / (G_fn eR Mlo (Fj (k.1 + 1)) - y0R) := by
      rw [div_le_div_iff₀ hm_pos hG_pos, one_mul]
      have := (div_le_iff₀ hm_pos).mp hF_diff
      linarith only [this]
    linarith only [hT_step, h1m_le]
  have hevol := lem_evolution (lt_of_lt_of_le hy_pos hy_le_y0) hp_eD hMy0 (by omega)
    Fj CB_rem L_steps hdisj_BL hw0_gt hΔ0_nn (by rw [hFj0]; exact hstart)
    hFj_C hFj_L hFj_mono
  rw [hCB_rem_card, hL_card] at hevol
  exact ⟨Fj NJ, hFjN, by linarith only [hw0_gt, hevol.1], hevol.2⟩

/-- Joint synchronization contradiction on a certified joint outer interval (`eq:joint`). -/
theorem joint_contradiction {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {loN hiN eN : ℕ} {boxes : List (ℕ × ℕ)} (hjoint : checkJointItem loN hiN eN boxes = true)
    {x : ℝ} (hx_lo : (loN : ℝ) / (D_OUT : ℝ) ≤ x) (hx_hi : x ≤ (hiN : ℝ) / (D_OUT : ℝ))
    (hminA : x ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τ))
    (hminB : (T_val - w_val * x) / (1 - w_val) ≤ vecMinLoad (by omega) (loadsOf (schedB m hm) τ)) :
    False := by
  unfold checkJointItem at hjoint
  cases hjo : computeJointOuter loN hiN eN with
  | none => rw [hjo] at hjoint; cases hjoint
  | some jp =>
    rw [hjo] at hjoint
    simp only [Bool.and_eq_true] at hjoint
    obtain ⟨hcov_boxes, hchk_boxes⟩ := hjoint
    -- Unpack computeJointOuter linearly
    unfold computeJointOuter at hjo
    obtain ⟨hcut_lo, hjo⟩ := if_prop_none_eq_some hjo
    cases hcomm : computeOuterCommon loN hiN eN with
    | none => rw [hcomm] at hjo; cases hjo
    | some c =>
      rw [hcomm] at hjo
      dsimp only at hjo
      obtain ⟨hs0_gt, hjo⟩ := if_prop_none_eq_some hjo
      obtain ⟨hp_gt, hjo⟩ := if_prop_none_eq_some hjo
      obtain ⟨hB_end0, hjo⟩ := if_prop_none_eq_some hjo
      obtain ⟨hB_endR, hjo⟩ := if_prop_none_eq_some hjo
      injection hjo with hjp_eq
      subst hjp_eq
      push Not at hcut_lo
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hs0_gt hp_gt hB_end0 hB_endR
      have hp := computeOuterCommon_sound hcomm
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm_ge : (10000 : ℝ) ≤ m := by exact_mod_cast hm
      have hl_b := l_bounds hm
      set y : ℝ := (T_val - w_val * x) / (1 - w_val)
      set y0R : ℝ := (c.y0Up : ℝ) / (S : ℝ)
      set eR : ℝ := (eN : ℝ) / (E_DEN : ℝ)
      set Mlo : ℝ := (c.capLo : ℝ) / (S : ℝ)
      set q0R : ℝ := (c.q0Lo : ℝ) / (S : ℝ)
      set p0R : ℝ := (c.p0Lo : ℝ) / (S : ℝ)
      set rALo := (2999 * c.loLo) / 10600
      set rrAUp := divUp (15 * c.hiUp) 53
      set s0Base := (91 * c.loLo) / 106
      set s0Sub := divUp (11 * S) 62500
      set s0Lo := s0Base - s0Sub
      set dm := (195 * m) / 1000
      -- 1. Get B's starting state via lem_B_start_extra
      obtain ⟨hy_pos, hy_le_y0, hMy0, hq0_gt, tB_start, htB_le, hum_le, hall_critB, hB_crit_cap,
        hFB_ge_q0, hFB_ge_lin, hBt⟩ :=
        lem_B_start_extra hm hτ hcomm hx_lo hx_hi hminA hminB
      set um := nonfullCount y ((traceB m hm τ).states tB_start)
      -- 2. Prove um / m > rrAUp / S (u > R_+) via joint_B_um_gt_Rplus!
      have hu_gt_Rplus : (rrAUp : ℝ) / (S : ℝ) < (um : ℝ) / (m : ℝ) :=
        joint_B_um_gt_Rplus hm hτ hp hminB htB_le hum_le hy_le_y0 hq0_gt hall_critB hB_crit_cap
          hFB_ge_q0 hFB_ge_lin hp_gt hB_end0 hB_endR
      -- 3. Get A's starting state via joint_A_start!
      obtain ⟨hx_ge_cut, tA_start, htA_le, hsm_le_km, hsm_le_Rplus, hall_critA, hvA_ge⟩ :=
        joint_A_start hm hτ hp hcut_lo hs0_gt hx_lo hx_hi hminA
      set sm := nonfullCount x ((traceA m hm τ).states tA_start)
      clear hp_gt hB_end0 hB_endR
      -- 4. Synchronize at t_joint = max tA_start tB_start!
      set t_joint := max tA_start tB_start
      have ht_joint_le : t_joint ≤ τ.length := max_le htA_le htB_le
      set rm := nonfullCount y ((traceB m hm τ).states t_joint)
      have hrm_le_um : rm ≤ um := trace_nonfull_anti (traceB m hm τ) hτ.1 y (le_max_right _ _) ht_joint_le
      have hrm_le_lm : rm ≤ lm m := hrm_le_um.trans hum_le
      have hr_in_range : ((0 : ℕ) : ℝ) ≤ ((rm : ℝ) / (m : ℝ)) * (D_IN : ℝ) ∧ ((rm : ℝ) / (m : ℝ)) * (D_IN : ℝ) ≤ (19968 : ℕ) := by
        constructor
        · rw [Nat.cast_zero]; positivity
        · have hl_le := hl_b.2
          have h1 : (rm : ℝ) / (m : ℝ) ≤ L_val :=
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hrm_le_lm) (le_of_lt hm_pos)).trans hl_le
          have h2 : L_val * (D_IN : ℝ) = ((19968 : ℕ) : ℝ) := by unfold L_val D_IN; norm_num
          calc ((rm : ℝ) / (m : ℝ)) * (D_IN : ℝ)
              ≤ L_val * (D_IN : ℝ) := mul_le_mul_of_nonneg_right h1 (le_of_lt D_IN_pos)
            _ = ((19968 : ℕ) : ℝ) := h2
      -- Pick certified inner box (aN, bN) ∈ boxes covering r = rm / m!
      obtain ⟨⟨aN, bN⟩, hbox_mem, haN_le, hbN_ge⟩ :=
        mem_of_coversChain hcov_boxes (by omega) hr_in_range.1 hr_in_range.2
      have hbox_ok0 := checkJointBox_of_mem hchk_boxes hbox_mem
      have ha_le_r : (aN : ℝ) / (D_IN : ℝ) ≤ (rm : ℝ) / (m : ℝ) := (div_le_iff₀ D_IN_pos).mpr haN_le
      have hr_le_b : (rm : ℝ) / (m : ℝ) ≤ (bN : ℝ) / (D_IN : ℝ) := (le_div_iff₀ D_IN_pos).mpr hbN_ge
      obtain ⟨hbox1, hbox2, hbox3, hbox4, hbox_ok⟩ := unpack_checkJointBox hbox_ok0
      dsimp only at hbox1 hbox2 hbox3 hbox4 hbox_ok
      have hp_y0Up_pos := hp.y0Up_pos
      have hp_eD := hp.e_ge_D
      clear hbox_ok0 hchk_boxes hcov_boxes hbox_mem hcomm hp hjo
      set aLo := (aN * S) / D_IN
      set bUp := divUp (bN * S) D_IN
      set vLo := flowFP c.q0Lo (c.p0Lo - (bUp + EPS_FP)) c.y0Up eN c.capLo
      set dFp := (195 * S) / 1000 - EPS_FP
      set hUp := min (S / 10) (rrAUp - aLo)
      set gainLo := ((dFp - hUp) * S) / (bUp + dFp)
      set startLo := vLo + (gainLo * (s0Lo - vLo)) / S
      set jUp := divUp ((vLo - s0Lo) * 25) 44
      set c1 := min (S / 2) ((gainLo * 44) / 25)
      set c2 := min (S / 10 - EPS_FP) (rALo - (bUp + jUp))
      set creditLo := (c1 * c2) / S
      revert hbox_ok
      -- Bounds on aLo, bUp, vLo
      have haLo_le_r : (aLo : ℝ) / (S : ℝ) ≤ (rm : ℝ) / (m : ℝ) := by
        have h1 := div_le_div_of_nonneg_right (nat_div_le_real_div (aN * S) D_IN) (le_of_lt S_pos)
        have h2 : ((aN * S : ℕ) : ℝ) / (D_IN : ℝ) / (S : ℝ) = (aN : ℝ) / (D_IN : ℝ) := by
          push_cast; field_simp [ne_of_gt S_pos, ne_of_gt D_IN_pos]
        rw [h2] at h1; exact h1.trans ha_le_r
      have hr_le_bUp : (rm : ℝ) / (m : ℝ) ≤ (bUp : ℝ) / (S : ℝ) := by
        have h1 := div_le_div_of_nonneg_right (real_div_le_divUp (bN * S) D_IN (by unfold D_IN; omega)) (le_of_lt S_pos)
        have h2 : ((bN * S : ℕ) : ℝ) / (D_IN : ℝ) / (S : ℝ) = (bN : ℝ) / (D_IN : ℝ) := by
          push_cast; field_simp [ne_of_gt S_pos, ne_of_gt D_IN_pos]
        rw [h2] at h1; exact hr_le_b.trans h1
      -- Show V := vLo / S ≤ potF (lm m) y (rm + dm) _ (statesB t_joint)
      have hvLo_pos : 0 < vLo := by
        have h1 : c.y0Up * D_DEN < vLo * D_NUM := hbox2
        have : 0 < vLo * D_NUM := lt_of_le_of_lt (Nat.zero_le _) h1
        exact Nat.pos_of_mul_pos_right this
      obtain ⟨_, _, _, _, hT_vLo⟩ := flowFP_sound hp_y0Up_pos hvLo_pos
      have hBt_joint := hBt t_joint (le_max_right _ _) ht_joint_le
      set F_rd := potF (lm m) y (rm + dm) (by dsimp only [dm]; unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states t_joint)
      have hV_le_Frd : (vLo : ℝ) / (S : ℝ) ≤ F_rd := by
        have htime_le : ((c.p0Lo - (bUp + EPS_FP) : ℕ) : ℝ) / (S : ℝ) ≤ max 0 (p0R - (rm : ℝ) / (m : ℝ) - eta_val) := by
          by_cases hsub : bUp + EPS_FP ≤ c.p0Lo
          · rw [Nat.cast_sub hsub, Nat.cast_add, sub_div, add_div]
            have heta : (EPS_FP : ℝ) / (S : ℝ) = eta_val := by unfold EPS_FP S eta_val; norm_num
            rw [heta]; refine le_trans ?_ (le_max_right _ _)
            dsimp only [p0R]; linarith only [hr_le_bUp]
          · have h0 : c.p0Lo - (bUp + EPS_FP) = 0 := Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hsub))
            rw [h0, Nat.cast_zero, zero_div]; exact le_max_left _ _
        have hT_le : transitT y0R eR Mlo ((vLo : ℝ) / (S : ℝ)) ≤ transitT y0R eR Mlo F_rd := by
          have hBt2 : transitT y0R eR Mlo q0R + max 0 (p0R - (rm : ℝ) / (m : ℝ) - eta_val) ≤ transitT y0R eR Mlo F_rd := hBt_joint.2
          have hTv : transitT y0R eR Mlo ((vLo : ℝ) / (S : ℝ)) ≤ transitT y0R eR Mlo q0R + ((c.p0Lo - (bUp + EPS_FP) : ℕ) : ℝ) / (S : ℝ) := hT_vLo
          linarith only [hTv, hBt2, htime_le]
        have hvLo_gt : y0R / D_val < (vLo : ℝ) / (S : ℝ) := by
          rw [div_lt_iff₀ D_val_pos, D_val_eq_ratio]
          dsimp only [y0R]
          have h1 : (c.y0Up : ℝ) * (D_DEN : ℝ) < (vLo : ℝ) * (D_NUM : ℝ) := by exact_mod_cast hbox2
          have h2 := div_lt_div_of_pos_right h1 (mul_pos S_pos D_DEN_pos)
          refine lt_of_eq_of_lt ?_ (h2.trans_eq ?_)
          · field_simp [ne_of_gt S_pos, ne_of_gt D_DEN_pos]
          · field_simp [ne_of_gt S_pos, ne_of_gt D_DEN_pos]
        by_contra hgt; push Not at hgt
        have hBt1 : y0R / D_val < F_rd := hBt_joint.1
        have hst := transitT_strictMono (lt_of_lt_of_le hy_pos hy_le_y0) hp_eD hMy0 hBt1 hvLo_gt hgt
        exact not_lt_of_ge hT_le hst
      -- 5. Count h_m = min (sm - rm) (m / 10) distinct large jobs after t_joint that are NOT crossings of B!
      set hm_cnt := min (sm - rm) (m / 10)
      let NJ := τ.length - t_joint
      let CB_rem : Finset (Fin NJ) := Finset.univ.filter (fun k : Fin NJ => isCrossingStep (traceB m hm τ) y (t_joint + k.1))
      have hCB_rem_card : CB_rem.card = rm := by
        have hcr := trace_crossings_card (traceB m hm τ) hτ.1 y ht_joint_le le_rfl
        have hend : nonfullCount y ((traceB m hm τ).states τ.length) = 0 :=
          nonfullCount_eq_zero_of_min_ge (m := m) (by omega) (by simpa [traceB] using hminB)
        rw [hend, Nat.sub_zero] at hcr; dsimp only [rm]; rw [← hcr]
        refine Finset.card_bij (fun k _ => (⟨t_joint + k.1, by omega⟩ : Fin τ.length))
          (fun k hk => by simp only [CB_rem, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact ⟨by omega, by omega, hk⟩)
          (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.1 - t_joint, by omega⟩, by simp only [CB_rem, Finset.mem_filter, Finset.mem_univ, true_and]; convert hj.2.2; omega,
              Fin.ext (by simp; omega)⟩)
      have hex_L : ∃ L_steps : Finset (Fin NJ),
          Disjoint CB_rem L_steps ∧ L_steps.card = hm_cnt ∧
          ∀ k ∈ L_steps, (1 : ℝ) / 2 < τ.get ⟨t_joint + k.1, by omega⟩ := by
        by_cases hAB_order : tB_start ≤ tA_start
        · -- A's start is later (or tied): t_joint = tA_start, so all sm remaining crossings of A are after t_joint!
          have htJ_eq : t_joint = tA_start := max_eq_left hAB_order
          let CA_rem : Finset (Fin NJ) := Finset.univ.filter (fun k : Fin NJ => isCrossingStep (traceA m hm τ) x (t_joint + k.1))
          have hCA_card : CA_rem.card = sm := by
            have hcr := trace_crossings_card (traceA m hm τ) hτ.1 x htA_le le_rfl
            have hend : nonfullCount x ((traceA m hm τ).states τ.length) = 0 :=
              nonfullCount_eq_zero_of_min_ge (m := m) (by omega) (by simpa [traceA] using hminA)
            rw [hend, Nat.sub_zero] at hcr; dsimp only [sm]; rw [← hcr]
            refine Finset.card_bij (fun k _ => (⟨t_joint + k.1, by omega⟩ : Fin τ.length))
              (fun k hk => by simp only [CA_rem, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact ⟨by omega, by omega, hk⟩)
              (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
              (fun j hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨⟨j.1 - t_joint, by omega⟩, by simp only [CA_rem, Finset.mem_filter, Finset.mem_univ, true_and]; convert hj.2.2; omega,
                  Fin.ext (by simp; omega)⟩)
          have hsdiff_card : hm_cnt ≤ (CA_rem \ CB_rem).card := by
            have h1 := Finset.le_card_sdiff CB_rem CA_rem
            rw [hCA_card, hCB_rem_card] at h1
            exact (Nat.min_le_left _ _).trans h1
          obtain ⟨L_steps, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hsdiff_card
          refine ⟨L_steps, Finset.disjoint_of_subset_right hL_sub disjoint_sdiff_self_right, hL_card, fun k hk => ?_⟩
          have hk_sdiff := hL_sub hk
          rw [Finset.mem_sdiff] at hk_sdiff
          simp only [CA_rem, Finset.mem_filter, Finset.mem_univ, true_and] at hk_sdiff
          have hk_lt : t_joint + k.1 < τ.length := by omega
          have htA_le_j : tA_start ≤ t_joint := le_max_left _ _
          have hcritA := hall_critA ⟨t_joint + k.1, hk_lt⟩ (by change tA_start ≤ t_joint + k.1; omega) hk_sdiff.1
          have hnfA : nonfullCount x ((traceA m hm τ).states (t_joint + k.1)) ≤ km m :=
            (trace_nonfull_anti (traceA m hm τ) hτ.1 x (by omega : tA_start ≤ t_joint + k.1) (le_of_lt hk_lt)).trans hsm_le_km
          exact schedA_crit_crossing_large hm hτ.1 hx_ge_cut ⟨t_joint + k.1, hk_lt⟩ hnfA hk_sdiff.1 hcritA
        · -- B's start is strictly later: t_joint = tB_start, so rm = um > rrAUp/S * m ≥ sm -> hm_cnt = 0!
          push Not at hAB_order
          have htJ_eq : t_joint = tB_start := max_eq_right (le_of_lt hAB_order)
          have hrm_eq_um : rm = um := by dsimp only [rm, um]; rw [htJ_eq]
          have hsm_le_rm : sm ≤ rm := by
            rw [hrm_eq_um]
            have : (sm : ℝ) / (m : ℝ) < (um : ℝ) / (m : ℝ) := lt_of_le_of_lt hsm_le_Rplus hu_gt_Rplus
            have h2 := (div_lt_div_iff_of_pos_right hm_pos).mp this
            exact_mod_cast le_of_lt h2
          have hhm0 : hm_cnt = 0 := by dsimp only [hm_cnt]; omega
          exact ⟨∅, Finset.disjoint_empty_right _, by simp [hhm0], fun _ h => absurd h (Finset.notMem_empty _)⟩
      obtain ⟨L_steps, hdisj_BL, hL_card, hL_large⟩ := hex_L
      -- 6. Apply potF_interp at t_joint + case-split identity -> F_{rm + hm_cnt} ≥ startLo / S + Δ_0!
      have hhm_le_dm : hm_cnt ≤ dm := by
        dsimp only [hm_cnt, dm]; omega
      have hdm_pos : 0 < rm + dm := by dsimp only [dm]; omega
      have hfull_joint : y ≤ sortedLoads ((traceB m hm τ).states t_joint) ⟨lm m, by have := two_lm_lt hm; omega⟩ :=
        ge_of_nonfullCount_le y _ _ hrm_le_lm
      have hinterp := potF_interp (by omega) (lm m) y (rm + hm_cnt) (rm + dm)
        (by omega) hdm_pos (by dsimp only [dm]; unfold lm at hrm_le_lm ⊢; omega)
        ((traceB m hm τ).states t_joint) hfull_joint
      rw [traceB_sum] at hinterp
      set v_joint : ℝ := (τ.take t_joint).sum / (m : ℝ)
      have hv_joint_ge_A : (s0Lo : ℝ) / (S : ℝ) + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) ≤ v_joint := by
        refine hvA_ge.trans ?_
        dsimp only [v_joint]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hm_pos)
        have hpre : τ.take tA_start <+: τ.take t_joint := by
          have : τ.take tA_start = (τ.take t_joint).take tA_start := by
            rw [List.take_take, Nat.min_eq_left (le_max_left _ _)]
          rw [this]; exact List.take_prefix _ _
        rcases hpre with ⟨suf, hsuf⟩
        rw [← hsuf, List.sum_append]
        have hsuf_nn : 0 ≤ suf.sum := List.sum_nonneg (fun q hq =>
          le_of_lt (hτ.1 q (List.mem_of_mem_take (by rw [← hsuf]; exact List.mem_append_right _ hq))))
        linarith
      have hFrd_le_vj : F_rd ≤ v_joint := by
        dsimp only [F_rd, v_joint]; rw [← traceB_sum hm τ t_joint]
        exact potF_le_avg (by omega) _ _ _ _ _ (fun _ => ge_of_nonfullCount_le y _ _ (by simp; omega))
      -- Bound gainLo / S ≤ ((rm + dm) - (rm + hm_cnt)) / (rm + dm) = (d - h) / (r + d)
      have hgain_le : (gainLo : ℝ) / (S : ℝ) ≤ (((rm + dm : ℕ) : ℝ) - ((rm + hm_cnt : ℕ) : ℝ)) / ((rm + dm : ℕ) : ℝ) := by
        have hd_ge : (dFp : ℝ) / (S : ℝ) ≤ (dm : ℝ) / (m : ℝ) := by
          have hd_eq : (dFp : ℝ) / (S : ℝ) = 195 / 1000 - eta_val := by
            dsimp only [dFp]; unfold S EPS_FP eta_val; norm_num
          rw [hd_eq]; dsimp only [dm]
          have h1 : 195 * m ≤ 1000 * ((195 * m) / 1000) + 999 := by omega
          have h1r : 195 * (m : ℝ) ≤ 1000 * (((195 * m) / 1000 : ℕ) : ℝ) + 999 := by exact_mod_cast h1
          rw [le_div_iff₀ hm_pos]; unfold eta_val; nlinarith only [h1r, hm_ge]
        have hh_le : (hm_cnt : ℝ) / (m : ℝ) ≤ (hUp : ℝ) / (S : ℝ) := by
          rw [show (hUp : ℝ) / (S : ℝ) = min ((S / 10 : ℕ) : ℝ) ((rrAUp - aLo : ℕ) : ℝ) / (S : ℝ) by
                dsimp only [hUp]; rw [Nat.cast_min],
              real_min_div_of_nonneg _ _ _ (le_of_lt S_pos)]
          refine le_min ?_ ?_
          · have h1 : (hm_cnt : ℝ) / (m : ℝ) ≤ 1 / 10 := by
              have hle : hm_cnt ≤ m / 10 := Nat.min_le_right _ _
              have h2 : 10 * (m / 10) ≤ m := by omega
              have h2r : 10 * (hm_cnt : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 10 * hm_cnt ≤ m by omega)
              rw [div_le_iff₀ hm_pos]; linarith
            have hS10 : (S / 10 : ℕ) / (S : ℝ) = 1 / 10 := by unfold S; norm_num
            rw [hS10]; exact h1
          · by_cases hsr : rm ≤ sm
            · have hle : (hm_cnt : ℝ) / (m : ℝ) ≤ (sm : ℝ) / (m : ℝ) - (rm : ℝ) / (m : ℝ) := by
                have h1 : hm_cnt ≤ sm - rm := Nat.min_le_left _ _
                have h2 : (hm_cnt : ℝ) ≤ ((sm - rm : ℕ) : ℝ) := Nat.cast_le.mpr h1
                rw [Nat.cast_sub hsr] at h2
                exact (div_le_div_of_nonneg_right h2 (le_of_lt hm_pos)).trans_eq (sub_div _ _ _)
              have hle2 : (sm : ℝ) / (m : ℝ) - (rm : ℝ) / (m : ℝ) ≤ (rrAUp : ℝ) / (S : ℝ) - (aLo : ℝ) / (S : ℝ) := by
                linarith [hsm_le_Rplus, haLo_le_r]
              have ha_le_rr : aLo ≤ rrAUp := by
                have : (aLo : ℝ) / (S : ℝ) ≤ (rrAUp : ℝ) / (S : ℝ) := haLo_le_r.trans (by
                  have : (rm : ℝ) / (m : ℝ) ≤ (sm : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr hsr) (le_of_lt hm_pos)
                  exact this.trans hsm_le_Rplus)
                have h2 := (div_le_div_iff_of_pos_right S_pos).mp this
                exact_mod_cast h2
              rw [Nat.cast_sub ha_le_rr, sub_div]; linarith
            · have h0 : hm_cnt = 0 := by dsimp only [hm_cnt]; omega
              rw [h0, Nat.cast_zero, zero_div]
              exact div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
        have hgain_div : (gainLo : ℝ) / (S : ℝ) ≤ ((dFp : ℝ) / (S : ℝ) - (hUp : ℝ) / (S : ℝ)) / ((bUp : ℝ) / (S : ℝ) + (dFp : ℝ) / (S : ℝ)) := by
          have hd1 := div_le_div_of_nonneg_right (nat_div_le_real_div ((dFp - hUp) * S) (bUp + dFp)) (le_of_lt S_pos)
          refine hd1.trans_eq ?_
          have hsub : ((dFp - hUp : ℕ) : ℝ) = (dFp : ℝ) - (hUp : ℝ) := Nat.cast_sub (le_of_lt hbox3)
          push_cast; rw [hsub]
          have hden_ne : (bUp : ℝ) + (dFp : ℝ) ≠ 0 := by
            have : 0 < dFp := by dsimp only [dFp]; unfold S EPS_FP; omega
            positivity
          have hden_ne2 : (bUp : ℝ) / (S : ℝ) + (dFp : ℝ) / (S : ℝ) ≠ 0 := by
            rw [← add_div]; exact div_ne_zero hden_ne (ne_of_gt S_pos)
          field_simp [ne_of_gt S_pos, hden_ne, hden_ne2]
        have hrhs_eq : (((rm + dm : ℕ) : ℝ) - ((rm + hm_cnt : ℕ) : ℝ)) / ((rm + dm : ℕ) : ℝ) =
            ((dm : ℝ) / (m : ℝ) - (hm_cnt : ℝ) / (m : ℝ)) / ((rm : ℝ) / (m : ℝ) + (dm : ℝ) / (m : ℝ)) := by
          push_cast; field_simp [ne_of_gt hm_pos]; ring
        rw [hrhs_eq]
        refine hgain_div.trans ?_
        have hden1 : 0 < (bUp : ℝ) / (S : ℝ) + (dFp : ℝ) / (S : ℝ) :=
          add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos))
            (div_pos (Nat.cast_pos.mpr (by dsimp only [dFp]; unfold S EPS_FP; omega)) S_pos)
        have hden2 : 0 < (rm : ℝ) / (m : ℝ) + (dm : ℝ) / (m : ℝ) :=
          add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos))
            (div_pos (Nat.cast_pos.mpr (by dsimp only [dm]; omega)) hm_pos)
        -- Compare (d0 - H)/(b + d0) ≤ (d - h)/(r + d) via cross-multiplication!
        rw [div_le_div_iff₀ hden1 hden2]
        have h1 : (hUp : ℝ) / (S : ℝ) ≤ (dFp : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hbox3)) (le_of_lt S_pos)
        have h2 : 0 ≤ (rm : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
        have h3 : 0 ≤ (hm_cnt : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
        nlinarith only [hd_ge, hh_le, hr_le_bUp, h1, h2, h3]
      -- Combine interpolation with V ≤ F_rd ≤ v_joint and 0 < κ < 1!
      set κ : ℝ := (gainLo : ℝ) / (S : ℝ)
      set V : ℝ := (vLo : ℝ) / (S : ℝ)
      set S0R : ℝ := (s0Lo : ℝ) / (S : ℝ)
      have hκ_pos : 0 < κ := div_pos (Nat.cast_pos.mpr hbox4.1) S_pos
      have hκ_lt1 : κ < 1 := (div_lt_one S_pos).mpr (by exact_mod_cast hbox4.2)
      have hFrh_ge : V + κ * max 0 (S0R + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) - V) ≤
          potF (lm m) y (rm + hm_cnt) (by dsimp only [dm] at hhm_le_dm; unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states t_joint) := by
        have h1 : F_rd + κ * (v_joint - F_rd) ≤
            potF (lm m) y (rm + hm_cnt) (by dsimp only [dm] at hhm_le_dm; unfold lm at hrm_le_lm ⊢; omega) ((traceB m hm τ).states t_joint) := by
          have := mul_le_mul_of_nonneg_right hgain_le (sub_nonneg.mpr hFrd_le_vj)
          linarith only [hinterp, this]
        have h2 : V + κ * (v_joint - V) ≤ F_rd + κ * (v_joint - F_rd) := by nlinarith only [hV_le_Frd, hκ_lt1]
        have h3 : max 0 (S0R + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) - V) ≤ v_joint - V :=
          max_le (by linarith only [hV_le_Frd, hFrd_le_vj]) (by linarith only [hv_joint_ge_A])
        nlinarith only [h1, h2, h3, hκ_pos]
      -- Case-split identity: (S0 + Γ * α_+ - V)_+ = (S0 - V)_+ + Γ * (α - (V - S0)_+ / Γ)_+
      set J : ℝ := max 0 (V - S0R) / gammaA_val
      have hident : max 0 (S0R + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) - V) =
          max 0 (S0R - V) + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ) - J) := by
        have hγ_pos : 0 < gammaA_val := by unfold gammaA_val; norm_num
        by_cases hSV : V ≤ S0R
        · have hJ0 : J = 0 := by dsimp only [J]; rw [max_eq_left (by linarith only [hSV]), zero_div]
          rw [hJ0, sub_zero, max_eq_right (by linarith only [hSV] : 0 ≤ S0R - V)]
          have hnn : 0 ≤ S0R - V + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) := by
            have h0 := le_max_left (0 : ℝ) ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ))
            nlinarith only [hSV, hγ_pos, h0]
          have hrew : S0R + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) - V =
              S0R - V + gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) := by ring
          rw [hrew, max_eq_right hnn]
        · push Not at hSV
          have hJ_eq : J = (V - S0R) / gammaA_val := by dsimp only [J]; rw [max_eq_right (by linarith only [hSV])]
          rw [max_eq_left (by linarith only [hSV] : S0R - V ≤ 0), zero_add]
          by_cases hα : (rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ) ≤ 0
          · rw [max_eq_left hα, mul_zero, add_zero, max_eq_left (by linarith only [hSV])]
            have hJ_pos : 0 < J := by rw [hJ_eq]; exact div_pos (by linarith only [hSV]) hγ_pos
            rw [max_eq_left (by linarith only [hα, hJ_pos]), mul_zero]
          · push Not at hα
            rw [max_eq_right (le_of_lt hα), hJ_eq]
            have hrew : S0R + gammaA_val * ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ)) - V =
                gammaA_val * ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ) - (V - S0R) / gammaA_val) := by
              field_simp [ne_of_gt hγ_pos]; ring
            rw [hrew, mul_max_of_nonneg _ _ (le_of_lt hγ_pos), mul_zero]
      rw [hident, mul_add] at hFrh_ge
      -- Bound startLo / S ≤ V + κ * max 0 (S0R - V)
      have hstart_le : (startLo : ℝ) / (S : ℝ) ≤ V + κ * max 0 (S0R - V) := by
        dsimp only [startLo, V, κ, S0R]
        push_cast; rw [add_div]
        have hdiv := div_le_div_of_nonneg_right (nat_div_le_real_div (gainLo * (s0Lo - vLo)) S) (le_of_lt S_pos)
        refine add_le_add le_rfl (hdiv.trans ?_)
        have hsub : ((s0Lo - vLo : ℕ) : ℝ) / (S : ℝ) ≤ max 0 ((s0Lo : ℝ) / (S : ℝ) - (vLo : ℝ) / (S : ℝ)) := by
          by_cases hle : vLo ≤ s0Lo
          · rw [Nat.cast_sub hle, sub_div]; exact le_max_right _ _
          · rw [Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hle)), Nat.cast_zero, zero_div]; exact le_max_left _ _
        have hrew : ((gainLo * (s0Lo - vLo) : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) =
            ((gainLo : ℝ) / (S : ℝ)) * (((s0Lo - vLo : ℕ) : ℝ) / (S : ℝ)) := by push_cast; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hsub (div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos))
      -- 7. Apply joint_B_final_evol on [t_joint, τ.length) with CB_rem and L_steps!
      set w0 : ℝ := (startLo : ℝ) / (S : ℝ)
      set Δ0 : ℝ := κ * (gammaA_val * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ) - J))
      have hΔ0_nn : 0 ≤ Δ0 := by
        dsimp only [Δ0]; have : 0 < gammaA_val := by unfold gammaA_val; norm_num
        exact mul_nonneg (le_of_lt hκ_pos) (mul_nonneg (le_of_lt this) (le_max_left _ _))
      have hw0_gt : y0R / D_val < w0 := by
        have hv_gt : y0R / D_val < V := by
          rw [div_lt_iff₀ D_val_pos, D_val_eq_ratio]; dsimp only [y0R, V]
          have h1 : (c.y0Up : ℝ) * (D_DEN : ℝ) < (vLo : ℝ) * (D_NUM : ℝ) := by exact_mod_cast hbox2
          have h2 := div_lt_div_of_pos_right h1 (mul_pos S_pos D_DEN_pos)
          refine lt_of_eq_of_lt ?_ (h2.trans_eq ?_)
          · field_simp [ne_of_gt S_pos, ne_of_gt D_DEN_pos]
          · field_simp [ne_of_gt S_pos, ne_of_gt D_DEN_pos]
        have hv_le_st : V ≤ w0 := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right vLo _)) (le_of_lt S_pos)
        exact lt_of_lt_of_le hv_gt hv_le_st
      obtain ⟨Fend, hFend_le_1, hrhs_gt, hevol_T⟩ :=
        joint_B_final_evol hm hτ hy_pos hy_le_y0 hp_eD hMy0 hw0_gt hΔ0_nn hminB
          (le_max_right _ _) ht_joint_le hrm_le_lm hhm_le_dm hall_critB hB_crit_cap
          hdisj_BL hL_card hL_large hCB_rem_card (by linarith only [hFrh_ge, hstart_le])
      -- 8. Combine with creditLo and flowFP_sound on flowFP startLo aLo y0Up eN capLo + creditLo > S!
      intro hbox_ok
      set flEnd := flowFP startLo aLo c.y0Up eN c.capLo
      have hflEnd_pos : 0 < flEnd := by
        -- Notice c1 ≤ S/2 and c2 ≤ S/10, so creditLo ≤ S/20 < S, hence flEnd > 0!
        have hc1_le : c1 ≤ S / 2 := Nat.min_le_left _ _
        have hc2_le : c2 ≤ S / 10 - EPS_FP := Nat.min_le_left _ _
        have hcred_lt : creditLo < S := by
          dsimp only [creditLo]
          have hmul : c1 * c2 ≤ (S / 2) * (S / 10 - EPS_FP) := Nat.mul_le_mul hc1_le hc2_le
          have hlt : (S / 2) * (S / 10 - EPS_FP) < S * S := by unfold S EPS_FP; omega
          exact (Nat.div_lt_iff_lt_mul (by unfold S; omega)).mpr (lt_of_le_of_lt hmul hlt)
        have hgt : S < flEnd + creditLo := hbox_ok
        omega
      obtain ⟨hfl_ge_st, _, _, _, hT_end⟩ := flowFP_sound hp_y0Up_pos hflEnd_pos
      have hW_le_Fend : (flEnd : ℝ) / (S : ℝ) ≤ Fend - Δ0 - (hm_cnt : ℝ) / (2 * (m : ℝ)) := by
        have hT_end' : transitT y0R eR Mlo ((flEnd : ℝ) / (S : ℝ)) ≤
            transitT y0R eR Mlo w0 + (aLo : ℝ) / (S : ℝ) := hT_end
        have hT_cmp : transitT y0R eR Mlo ((flEnd : ℝ) / (S : ℝ)) ≤
            transitT y0R eR Mlo (Fend - Δ0 - (hm_cnt : ℝ) / (2 * (m : ℝ))) := by
          linarith only [hT_end', hevol_T, haLo_le_r]
        have hfl_gt : y0R / D_val < (flEnd : ℝ) / (S : ℝ) :=
          lt_of_lt_of_le hw0_gt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hfl_ge_st) (le_of_lt S_pos))
        by_contra hgt; push Not at hgt
        have hst := transitT_strictMono (lt_of_lt_of_le hy_pos hy_le_y0) hp_eD hMy0 hrhs_gt hfl_gt hgt
        exact not_lt_of_ge hT_cmp hst
      -- Show creditLo / S ≤ Δ0 + hm_cnt / (2 * m)!
      have hcredit_le : (creditLo : ℝ) / (S : ℝ) ≤ Δ0 + (hm_cnt : ℝ) / (2 * (m : ℝ)) := by
        have hc1_le : (c1 : ℝ) / (S : ℝ) ≤ min (1 / 2) (κ * gammaA_val) := by
          rw [show (c1 : ℝ) / (S : ℝ) = min ((S / 2 : ℕ) : ℝ) (((gainLo * 44) / 25 : ℕ) : ℝ) / (S : ℝ) by
                dsimp only [c1]; rw [Nat.cast_min],
              real_min_div_of_nonneg _ _ _ (le_of_lt S_pos)]
          refine min_le_min ?_ ?_
          · unfold S; norm_num
          · have h1 := div_le_div_of_nonneg_right (nat_div_le_real_div (gainLo * 44) 25) (le_of_lt S_pos)
            refine h1.trans_eq ?_; dsimp only [κ]; unfold gammaA_val; push_cast; ring
        have hjUp_ge : J ≤ (jUp : ℝ) / (S : ℝ) := by
          have hup := div_le_div_of_nonneg_right (real_div_le_divUp ((vLo - s0Lo) * 25) 44 (by omega)) (le_of_lt S_pos)
          refine le_trans ?_ hup
          dsimp only [J, V, S0R]; unfold gammaA_val
          by_cases hvs : s0Lo ≤ vLo
          · rw [Nat.cast_mul, Nat.cast_sub hvs]; push_cast
            rw [max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hvs) (le_of_lt S_pos)))]
            ring_nf; exact le_rfl
          · have hle : vLo ≤ s0Lo := le_of_lt (not_le.mp hvs)
            rw [max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt S_pos))), zero_div]
            exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (le_of_lt S_pos)
        have hc2_le : (c2 : ℝ) / (S : ℝ) ≤
            min (1 / 10 - eta_val) (max 0 ((rALo : ℝ) / (S : ℝ) - (rm : ℝ) / (m : ℝ) - J)) := by
          rw [show (c2 : ℝ) / (S : ℝ) = min ((S / 10 - EPS_FP : ℕ) : ℝ) ((rALo - (bUp + jUp) : ℕ) : ℝ) / (S : ℝ) by
                dsimp only [c2]; rw [Nat.cast_min],
              real_min_div_of_nonneg _ _ _ (le_of_lt S_pos)]
          refine min_le_min ?_ ?_
          · unfold S EPS_FP eta_val; norm_num
          · by_cases hsub : bUp + jUp ≤ rALo
            · rw [Nat.cast_sub hsub, Nat.cast_add, sub_div, add_div]
              refine le_trans ?_ (le_max_right _ _)
              linarith only [hr_le_bUp, hjUp_ge]
            · rw [Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hsub)), Nat.cast_zero, zero_div]
              exact le_max_left _ _
        -- Elementary inequality: α_+ + min(β_+, M) ≥ min(M, (α + β)_+)
        have helem : min (1 / 10 - eta_val) (max 0 ((rALo : ℝ) / (S : ℝ) - (rm : ℝ) / (m : ℝ) - J)) ≤
            max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ) - J) + (hm_cnt : ℝ) / (m : ℝ) := by
          -- Note hm_cnt / m ≥ min (max 0 (sm/m - rm/m)) (1/10 - eta_val)!
          have hhm_ge : min (1 / 10 - eta_val) (max 0 ((sm : ℝ) / (m : ℝ) - (rm : ℝ) / (m : ℝ))) ≤ (hm_cnt : ℝ) / (m : ℝ) := by
            rw [show (hm_cnt : ℝ) / (m : ℝ) = min ((sm - rm : ℕ) : ℝ) ((m / 10 : ℕ) : ℝ) / (m : ℝ) by
                  dsimp only [hm_cnt]; rw [Nat.cast_min],
                real_min_div_of_nonneg _ _ _ (le_of_lt hm_pos)]
            refine le_min ?_ ?_
            · refine (min_le_right _ _).trans ?_
              by_cases hsr : rm ≤ sm
              · rw [Nat.cast_sub hsr, sub_div]; exact le_of_eq (max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsr) (le_of_lt hm_pos))))
              · rw [Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hsr)), Nat.cast_zero, zero_div]
                exact le_of_eq (max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_lt (not_le.mp hsr))) (le_of_lt hm_pos))))
            · refine (min_le_left _ _).trans ?_
              have h1 : m ≤ 10 * (m / 10) + 9 := by omega
              have h1r : (m : ℝ) ≤ 10 * ((m / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast h1
              rw [le_div_iff₀ hm_pos]; unfold eta_val; nlinarith only [h1r, hm_ge]
          set α := (rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ) - J
          set β := (sm : ℝ) / (m : ℝ) - (rm : ℝ) / (m : ℝ)
          have hsum_αβ : α + β = (rALo : ℝ) / (S : ℝ) - (rm : ℝ) / (m : ℝ) - J := by dsimp only [α, β]; ring
          rw [← hsum_αβ]
          have h1 : min (1 / 10 - eta_val) (max 0 (α + β)) ≤ max 0 α + min (1 / 10 - eta_val) (max 0 β) := by
            rcases min_cases (1 / 10 - eta_val) (max 0 β) with ⟨hm1, _⟩ | ⟨hm1, _⟩
            · rw [hm1]; linarith only [min_le_left (1 / 10 - eta_val) (max 0 (α + β)), le_max_left (0 : ℝ) α]
            · rw [hm1]
              refine (min_le_right _ _).trans (max_le ?_ ?_)
              · linarith only [le_max_left (0 : ℝ) α, le_max_left (0 : ℝ) β]
              · linarith only [le_max_right (0 : ℝ) α, le_max_right (0 : ℝ) β]
          linarith only [h1, hhm_ge]
        have hcred_div : (creditLo : ℝ) / (S : ℝ) ≤ ((c1 : ℝ) / (S : ℝ)) * ((c2 : ℝ) / (S : ℝ)) := by
          have hd := div_le_div_of_nonneg_right (nat_div_le_real_div (c1 * c2) S) (le_of_lt S_pos)
          refine hd.trans_eq ?_; push_cast; ring
        have hc2_nn : 0 ≤ (c2 : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
        have hmin_nn : 0 ≤ min (1 / 2 : ℝ) (κ * gammaA_val) :=
          le_min (by norm_num) (mul_nonneg (le_of_lt hκ_pos) (by unfold gammaA_val; norm_num))
        have hmul1 : ((c1 : ℝ) / (S : ℝ)) * ((c2 : ℝ) / (S : ℝ)) ≤
            min (1 / 2) (κ * gammaA_val) *
              (max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ) - J) + (hm_cnt : ℝ) / (m : ℝ)) :=
          mul_le_mul hc1_le (hc2_le.trans helem) hc2_nn hmin_nn
        have hmul2 : min (1 / 2) (κ * gammaA_val) *
              (max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ) - J) + (hm_cnt : ℝ) / (m : ℝ)) ≤
            Δ0 + (hm_cnt : ℝ) / (2 * (m : ℝ)) := by
          rw [mul_add]
          have h1 : min (1 / 2) (κ * gammaA_val) * max 0 ((rALo : ℝ) / (S : ℝ) - (sm : ℝ) / (m : ℝ) - J) ≤ Δ0 := by
            dsimp only [Δ0]; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (le_max_left _ _)
          have h2 : min (1 / 2) (κ * gammaA_val) * ((hm_cnt : ℝ) / (m : ℝ)) ≤ (hm_cnt : ℝ) / (2 * (m : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) (κ * gammaA_val))
              (div_nonneg (Nat.cast_nonneg hm_cnt) (le_of_lt hm_pos))
            have hrew : (1 / 2 : ℝ) * ((hm_cnt : ℝ) / (m : ℝ)) = (hm_cnt : ℝ) / (2 * (m : ℝ)) := by ring
            linarith only [hmul, hrew]
          linarith only [h1, h2]
        exact hcred_div.trans (hmul1.trans hmul2)
      -- Final contradiction: 1 < (flEnd + creditLo) / S ≤ Fend ≤ 1!
      have hgt_1 : (1 : ℝ) < (flEnd : ℝ) / (S : ℝ) + (creditLo : ℝ) / (S : ℝ) := by
        have h1 : (S : ℝ) < (flEnd : ℝ) + (creditLo : ℝ) := by exact_mod_cast hbox_ok
        have h2 := div_lt_div_of_pos_right h1 S_pos
        rwa [div_self (ne_of_gt S_pos), add_div] at h2
      linarith only [hgt_1, hW_le_Fend, hcredit_le, hFend_le_1]

/-- Assertion (2) of Lemma 2.1: on every valid normalized prefix, for every `x ∈ [x_*, X]`
and `y = (T - w x)/(1 - w)`, schedules `A` and `B` cannot simultaneously satisfy
`min(A) ≥ x` and `min(B) ≥ y`. -/
theorem assertion2_no_joint_min {m : ℕ} (hm : 10000 ≤ m) {τ : List ℝ} (hτ : ValidNormPrefix m τ)
    {x : ℝ} (hx_lo : xMin_val ≤ x) (hx_hi : x ≤ X_val) :
    ¬ (x ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τ) ∧
       (T_val - w_val * x) / (1 - w_val) ≤ vecMinLoad (by omega) (loadsOf (schedB m hm) τ)) := by
  rintro ⟨hminA, hminB⟩
  have hx_range : ((23705600 : ℕ) : ℝ) ≤ x * (D_OUT : ℝ) ∧ x * (D_OUT : ℝ) ≤ ((26844928 : ℕ) : ℝ) := by
    have h1 : xMin_val * (D_OUT : ℝ) = (23705600 : ℕ) := by unfold xMin_val D_OUT; norm_num
    have h2 : X_val * (D_OUT : ℝ) = (26844928 : ℕ) := by unfold X_val D_OUT; norm_num
    constructor
    · rw [← h1]; exact mul_le_mul_of_nonneg_right hx_lo (le_of_lt D_OUT_pos)
    · rw [← h2]; exact mul_le_mul_of_nonneg_right hx_hi (le_of_lt D_OUT_pos)
  obtain ⟨p, hp_mem, hp1, hp2⟩ :=
    mem_of_coversChain Cert.allOuterEntries_covers (by omega) hx_range.1 hx_range.2
  rw [List.mem_map] at hp_mem
  obtain ⟨entry, hentry_mem, rfl⟩ := hp_mem
  have hentry_valid : entry.valid = true :=
    valid_of_mem_checkOuterList Cert.allOuterEntries_valid hentry_mem
  have hx_lo' : (entry.bounds.1 : ℝ) / (D_OUT : ℝ) ≤ x := (div_le_iff₀ D_OUT_pos).mpr hp1
  have hx_hi' : x ≤ (entry.bounds.2 : ℝ) / (D_OUT : ℝ) := (le_div_iff₀ D_OUT_pos).mpr hp2
  cases entry with
  | direct loN hiN eN =>
    exact direct_contradiction hm hτ hentry_valid hx_lo' hx_hi' hminA hminB
  | joint loN hiN eN boxes =>
    exact joint_contradiction hm hτ hentry_valid hx_lo' hx_hi' hminA hminB

/-- Competitiveness of `alg1913`: `E[alg1913(σ)] ≤ (1913 / 1000) * OPT(σ)` for all `m ≥ 10,000`. -/
theorem alg1913_competitive (m : ℕ) (hm : 10000 ≤ m) :
    IsCompetitive (by omega) (alg1913 m hm) (1913 / 1000) :=
  lem_reduce m hm
    (fun _ hτ => assertion1_minA_lt_X hm hτ)
    (fun _ hτ _ hx1 hx2 => assertion2_no_joint_min hm hτ hx1 hx2)

/-- Theorem 1 (`thm_upper_1913`): For every integer `m ≥ 10,000`, the optimal randomized
competitive ratio satisfies `R_m ≤ 1913 / 1000 = 1.913`. -/
theorem thm_upper_1913 (m : ℕ) (hm : 10000 ≤ m) :
    R_m m ≤ 1913 / 1000 :=
  R_m_le_of_isCompetitive (by omega) (alg1913_competitive m hm)

end

end RandomizedMakespan1913
