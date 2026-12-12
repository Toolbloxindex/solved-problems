module

public import UnionClosed040111.Rounding

@[expose] public section

namespace UnionClosed040111.Cert
open Real
set_option Elab.async false
set_option maxHeartbeats 600000

theorem Chain.locate_real {lo hi : ℕ} (h : Chain lo hi) (x : ℝ)
    (hx : lo/(N:ℝ) ≤ x) (hy : x ≤ hi/(N:ℝ)) :
    ∃ b : Band, Verified b ∧ b.lo/(N:ℝ) ≤ x ∧ x ≤ b.hi/(N:ℝ) := by
  induction h with
  | single h => exact ⟨_,h,hx,hy⟩
  | @cons b _ hb _ ih =>
    rcases le_total x (b.hi/(N:ℝ)) with he|he
    · exact ⟨_,hb,hx,he⟩
    · exact ih he hy

lemma log_two_top : log 2 ≤ (7:ℝ)/10 := by
  have hc : 10*(field table 256 72 + 25) ≤ 7*S := by decide +kernel
  have hr : 10*((field table 256 72 : ℝ)+25) ≤ 7*(S:ℝ) := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ scale_pos
  linarith [table_log_two.2]

theorem continuum (h : Chain 300000 700000000) (e : ℝ) (hl : 3/10000 ≤ e)
    (hr : e ≤ log 2) :
    ∃ b : Band, Verified b ∧ b.lo/(N:ℝ) ≤ e ∧ e ≤ b.hi/(N:ℝ) := by
  apply h.locate_real
  · norm_num [N]
    linarith
  · norm_num [N]
    linarith [log_two_top]

end UnionClosed040111.Cert
