import OMAStatements.S_mo_218699

open Matrix

-- Credit: @Toolbloxindex
theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  have hQ : Q *ᵥ (fun _ => 1) = (1 / 2 : ℝ) • (fun _ => 1) := by
    dsimp only [Q]
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ' Q, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hQ,
          smul_smul, pow_succ (1 / 2 : ℝ)]
  · intro k
    rw [pow_succ]
    ring
