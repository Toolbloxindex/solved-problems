import OMAStatements.S_mo_89047

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  let a := ∫ x, X x ∂μ
  let b := ∫ x, Y x ∂μ
  have hXb : Integrable (fun x => X x * b) μ := hX.mul_const b
  have haY : Integrable (fun x => a * Y x) μ := hY.const_mul a
  have hsub : Integrable (fun x => X x * Y x - X x * b) μ := hXY.sub hXb
  have hsub' : Integrable (fun x => X x * Y x - X x * b - a * Y x) μ :=
    hsub.sub haY
  change (∫ x, X x * Y x ∂μ) = a * b + ∫ x, (X x - a) * (Y x - b) ∂μ
  have hexpand :
      (∫ x, (X x - a) * (Y x - b) ∂μ) =
        ∫ x, X x * Y x - X x * b - a * Y x + a * b ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  rw [hexpand, integral_add hsub' (integrable_const (a * b)),
    integral_sub hsub haY, integral_sub hXY hXb, integral_mul_const, integral_const_mul]
  simp [integral_const]
  change (∫ x, X x * Y x ∂μ) = a * b + ((∫ x, X x * Y x ∂μ) - a * b - a * b + a * b)
  ring
