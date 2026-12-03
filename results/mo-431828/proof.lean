import OMAStatements.S_mo_431828

open OMA.S_mo_431828

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hεκ ht
  have hκ : 0 < κ := hε.trans_le hεκ
  have hdenom : 0 < 1 + t * κ := by positivity
  constructor
  · have hnum : HasDerivAt (fun _ : ℝ => κ) 0 t := hasDerivAt_const t κ
    have hden : HasDerivAt (fun s : ℝ => 1 + s * κ) κ t := by
      simpa using ((hasDerivAt_id t).mul_const κ).const_add (1 : ℝ)
    have hquot :
        HasDerivAt (parallel κ) ((0 * (1 + t * κ) - κ * κ) / (1 + t * κ) ^ 2) t :=
      hnum.div hden hdenom.ne'
    convert hquot using 1
    unfold parallel
    field_simp [hdenom.ne'] <;> ring
  · have hsum : 0 < t + 1 / ε := by positivity
    rw [← one_div, parallel, div_le_div_iff₀ hsum hdenom]
    have hratio : 1 ≤ κ / ε := (le_div_iff₀ hε).2 (by simpa using hεκ)
    calc
      1 * (1 + t * κ) = 1 + t * κ := one_mul _
      _ ≤ κ / ε + t * κ := add_le_add_left hratio _
      _ = κ * (t + 1 / ε) := by ring
