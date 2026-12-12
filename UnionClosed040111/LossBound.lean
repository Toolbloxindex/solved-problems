module

public import UnionClosed040111.SizeBias

@[expose] public section

namespace UnionClosed040111
open Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

lemma perMass_threshold : 3/10000 < 59889/100000*perMass (15999/16000) := by
  have hc := low_constants
  simp only [lowConstants,Bool.and_eq_true,Nat.blt_eq] at hc
  have hh : 3*100000*15999*(S:ℝ) < 59889*10000*entropyFloor 15999 16000 := by
    exact_mod_cast hc.1.1
  have h := floor_h (show 15999 ≤ 16000 by decide) (by decide)
  push_cast at h
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  unfold perMass
  linarith

lemma choose_q {m e : ℝ} (hm : 59889/100000 ≤ m) (he : 0 < e) (he' : e ≤ 3/10000) :
    ∃ q ∈ Set.Ioo (15999/16000:ℝ) 1, e = m*perMass q := by
  have hp : 0 < m := by linarith
  have ha : 0 < perMass (15999/16000) := by linarith [perMass_threshold]
  have hl : e < m*perMass (15999/16000) := by
    linarith [perMass_threshold,mul_le_mul_of_nonneg_right hm ha.le]
  have hr : m*perMass 1 < e := by simpa [perMass]
  have hcont : ContinuousOn (fun x => m*perMass x) (Set.Icc (15999/16000:ℝ) 1) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hn : x ≠ 0 := by linarith [hx.1]
    unfold perMass
    fun_prop (disch := assumption)
  obtain ⟨q,hq,h⟩ := intermediate_value_Icc' (by norm_num) hcont (show e ∈
    Set.Icc (m*perMass 1) (m*perMass (15999/16000)) from ⟨hr.le,hl.le⟩)
  change m*perMass q = e at h
  exact ⟨q,⟨lt_of_le_of_ne hq.1 (by intro h'; rw [← h'] at h; linarith),
    lt_of_le_of_ne hq.2 (by intro h'; rw [h'] at h; linarith)⟩,h.symm⟩

lemma threshold_log : 2*log 2 < 13/100*(15999/16000)*(15999/16000+log 16000) := by
  have hc := low_constants
  simp only [lowConstants,Bool.and_eq_true,Nat.blt_eq] at hc
  have hh : 2*(lnHi 2:ℝ)*100*16000^2 < 13*15999*(16000*lnLo 16000+15999*(S:ℝ)) := by
    exact_mod_cast hc.1.2
  have h1 := (log_enclosure 2 (by decide)).2
  have h2 := (log_enclosure 16000 (by decide)).1
  push_cast at h1 h2
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  linarith

theorem near_one {q : ℝ} (hq : q ∈ Set.Ioo (15999/16000:ℝ) 1) :
    diagLoss q ≤ 13/100*q*binEntropy q := by
  have hp : 0 < q := by linarith [hq.1]
  have hn := sub_pos.mpr hq.2
  have hl : log 16000 ≤ -log (1-q) := by
    rw [← log_inv]
    exact log_le_log (by norm_num) ((le_inv_comm₀ (by norm_num) hn).mpr (by
      norm_num; linarith [hq.1]))
  have h1 := log_nonpos hn.le (show 1-q ≤ 1 by linarith)
  have h2 := log_le_log (show 0 < 1+q by positivity) (show 1+q ≤ 2 by linarith [hq.2])
  have hd : diagLoss q ≤ 2*log 2*(1-q) := by
    rw [diag_formula ⟨hp.le,hq.2.le⟩]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-q)) h1,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-q^2 by nlinarith [hq.2]),
      mul_nonneg (sq_nonneg (1-q)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  have hh : (1-q)*(q-log (1-q)) ≤ binEntropy q := by
    simp only [binEntropy_log_inv,log_inv]
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le]
  have hb : 2*log 2 ≤ 13/100*q*(q-log (1-q)) := by
    refine threshold_log.le.trans (mul_le_mul (by linarith [hq.1]) (by linarith [hq.1])
      (by have := log_nonneg (by norm_num : (1:ℝ) ≤ 16000); linarith) (by positivity))
  linarith [mul_le_mul_of_nonneg_right hb hn.le,
    mul_le_mul_of_nonneg_left hh hp.le]

variable {α : Type*} [Fintype α]

theorem loss_bound (X : Dist α) (f : α → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {m e : ℝ} (hm : 59889/100000 ≤ m) (he : 0 < e) (he' : e ≤ 3/10000)
    (hmean : avg X f = m) (hent : avg X (fun i => binEntropy (f i)) = e) :
    2*m*e - avg (X.prod X) (fun ij => binEntropy (f ij.1*f ij.2)) ≤ 13/100*m*e := by
  obtain ⟨q,hq,h⟩ := choose_q hm he he'
  have hp : 0 < q := by linarith [hq.1]
  have hh := size_bias X f hf (q := q) ⟨hp,hq.2⟩ (by rw [hent,hmean,h])
  rw [hmean] at hh
  have hd := near_one hq
  unfold diagLoss loss at hd
  rw [h,perMass]
  have hb := mul_le_mul_of_nonneg_left hd (sq_nonneg (m/q))
  field_simp at hh hb ⊢
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,mul_le_mul_of_nonneg_left hb (sq_nonneg m)]

end
end UnionClosed040111
