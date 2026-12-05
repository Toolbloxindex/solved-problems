import OMAStatements.S_arxiv_2409_15691

open OMA.S_arxiv_2409_15691

lemma arxiv240915691_permutations :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl _, Equiv.swap 0 1} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have hne : Equiv.refl (Fin 2) ≠ Equiv.swap 0 1 := by
    intro heq
    have h := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) heq
    simp at h
  simp [hne, Fintype.card_perm]

lemma arxiv240915691_m_at_one (k : ℕ) :
    m (Fin.cons k (fun _ : Fin 1 => 1)) (fun _ => 1) =
      if k = 1 then 1 else 2 := by
  unfold m
  rw [arxiv240915691_permutations]
  simp only [Finset.image_insert, Finset.image_singleton, one_pow, Finset.prod_const_one]
  split_ifs with hk
  · subst k
    have hconst : (Fin.cons 1 (fun _ : Fin 1 => 1)) = fun _ => 1 := by
      funext i
      fin_cases i <;> rfl
    simp [hconst, Function.comp_def]
  · have hne :
        Fin.cons k (fun _ : Fin 1 => 1) ≠
          (Fin.cons k (fun _ : Fin 1 => 1)) ∘ ⇑(Equiv.swap 0 1) := by
      intro heq
      apply hk
      have h := congrFun heq (0 : Fin 2)
      simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_zero] at h
      exact h
    simp [Finset.card_insert_of_notMem, hne]

lemma arxiv240915691_esymm_at_one (j : ℕ) :
    MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ)) (MvPolynomial.esymm (Fin 2) ℚ j) =
      (Nat.choose 2 j : ℚ) := by
  simp [MvPolynomial.esymm, Finset.card_powersetCard]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro h
  have hh := h 1 (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => 1)
  change (∑ k ∈ Finset.range 3,
    (-1 : ℚ) ^ (2 - k) * MvPolynomial.eval (fun _ : Fin 2 => 1)
      (MvPolynomial.esymm (Fin 2) ℚ (2 - k)) * m (Fin.cons k (fun _ : Fin 1 => 1))
        (fun _ => 1)) = 0 at hh
  norm_num [Finset.sum_range_succ, arxiv240915691_m_at_one,
    arxiv240915691_esymm_at_one, Nat.choose] at hh
