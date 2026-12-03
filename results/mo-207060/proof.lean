import OMAStatements.S_mo_207060

-- Problem: Kinematics of rolling knots
-- Credit: @Toolbloxindex

private lemma mo207060_dependent_of_crossProduct_eq_zero (a b : Fin 3 → ℝ)
    (hb : b ≠ 0) (h : crossProduct a b = 0) :
    ¬ LinearIndependent ℝ ![a, b] := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  change a 1 * b 2 - a 2 * b 1 = 0 at h0
  change a 2 * b 0 - a 0 * b 2 = 0 at h1
  change a 0 * b 1 - a 1 * b 0 = 0 at h2
  have minor (i j : Fin 3) : a i * b j - a j * b i = 0 := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact sub_self _
      | exact h0
      | exact h1
      | exact h2
      | exact sub_eq_zero.mpr (sub_eq_zero.mp h0).symm
      | exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
      | exact sub_eq_zero.mpr (sub_eq_zero.mp h2).symm
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! hzeros
    exact hb (funext hzeros)
  intro hli
  let c : Fin 2 → ℝ := ![b i, -a i]
  have hc : ∑ k, c k • (![a, b] : Fin 2 → Fin 3 → ℝ) k = 0 := by
    rw [Fin.sum_univ_two]
    funext j
    change b i * a j + (-a i) * b j = 0
    linear_combination -(minor i j)
  exact hi (Fintype.linearIndependent_iff.mp hli c hc 0)

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hpq hp hq
  have hcross : crossProduct ω (p - q) = 0 := by
    rw [LinearMap.map_sub, sub_eq_zero]
    exact add_left_cancel (hp.trans hq.symm)
  exact ⟨hcross, mo207060_dependent_of_crossProduct_eq_zero ω (p - q)
    (fun h => hpq (sub_eq_zero.mp h)) hcross⟩
