import OMAStatements.S_mo_386211

open scoped MatrixGroups Real
open UpperHalfPlane EisensteinSeries OMA.S_mo_386211

private def mo386211Rows (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := Matrix.vecMul v γ
  invFun v := Matrix.vecMul v (γ⁻¹ : SL(2, ℤ))
  left_inv v := by
    change Matrix.vecMul (Matrix.vecMul v (γ : Matrix (Fin 2) (Fin 2) ℤ))
      (↑(γ⁻¹ : SL(2, ℤ))) = v
    rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    exact Matrix.vecMul_one v
  right_inv v := by
    change Matrix.vecMul (Matrix.vecMul v (↑(γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (↑γ) = v
    rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
    exact Matrix.vecMul_one v

private theorem mo386211Lattice (γ : SL(2, ℤ)) (τ : ℍ) (m : ℕ) :
    (∑' v : Fin 2 → ℤ, eisSummand (m : ℤ) v (γ • τ)) =
      denom γ τ ^ m * ∑' v : Fin 2 → ℤ, eisSummand (m : ℤ) v τ := by
  rw [tsum_congr (fun v => eisSummand_SL2_apply (m : ℤ) v γ τ)]
  simp only [zpow_natCast, tsum_mul_left]
  exact congrArg (fun s : ℂ => denom γ τ ^ m * s)
    ((mo386211Rows γ).tsum_eq (fun v => eisSummand (m : ℤ) v τ))

private theorem mo386211Higher (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) (n : ℕ) :
    higherTerm (γ • τ) (z / denom γ τ) n = higherTerm τ z n := by
  by_cases hn : Even (n + 4)
  · simp only [higherTerm, if_pos hn, mo386211Lattice, div_pow]
    have hd : denom γ τ ≠ 0 := denom_ne_zero _ τ
    congr 1
    field_simp [hd]
  · simp [higherTerm, hn]

private theorem mo386211G2 (γ : SL(2, ℤ)) (τ : ℍ) :
    G2 (γ • τ) = denom γ τ ^ 2 * G2 τ -
      2 * π * Complex.I * γ 1 0 * denom γ τ := by
  have hs : SlashAction.map (2 : ℤ) γ G2 τ =
      G2 (γ • τ) * (denom γ τ ^ 2)⁻¹ := by
    simp [ModularForm.SL_slash_apply, zpow_neg]
  have h := congrFun (G2_slash_action γ) τ
  dsimp [D2] at h
  rw [hs] at h
  have hd : denom γ τ ≠ 0 := denom_ne_zero _ τ
  field_simp [hd] at h
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_mo_386211.main := by
  intro γ τ z
  have hd : denom γ τ ≠ 0 := denom_ne_zero _ τ
  have hsum : (∑' n, higherTerm (γ • τ) (z / denom γ τ) n) =
      ∑' n, higherTerm τ z n := tsum_congr (mo386211Higher γ τ z)
  have harg :
      G2 (γ • τ) * (z / denom γ τ) ^ 2 / 2 +
          (∑' n, higherTerm (γ • τ) (z / denom γ τ) n) =
        (G2 τ * z ^ 2 / 2 + ∑' n, higherTerm τ z n) -
          π * Complex.I * γ 1 0 * z ^ 2 / denom γ τ := by
    rw [hsum, mo386211G2]
    field_simp [hd]
    ring
  simp only [sigmaL, harg, Complex.exp_sub]
  field_simp [hd, Complex.exp_ne_zero]
