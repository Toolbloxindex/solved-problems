import OMAStatements.S_arxiv_2609_19692

open OMA.S_arxiv_2609_19692

lemma OMA.normalizedTangents_of_equation {m n : ℕ} (hmn : m < n)
    {a b : ℂ} (hb : b ≠ 0) (hab : b ^ (n - m) = a ^ n) :
    (a, b) ∈ normalizedTangents m n := by
  have hn : n ≠ 0 := by omega
  have ha : a ≠ 0 := by
    intro ha
    apply pow_ne_zero (n - m) hb
    simpa [ha, hn] using hab
  refine ⟨(b / a, b), ⟨div_ne_zero hb ha, ?_⟩, ?_⟩
  · change b ^ m = (b / a) ^ n
    symm
    rw [div_pow, div_eq_iff (pow_ne_zero n ha), ← hab, ← pow_add,
      Nat.add_sub_of_le hmn.le]
  · refine Prod.ext ?_ rfl
    exact div_div_cancel₀ hb

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19692.main := by
  intro m n hm hmn
  have hk : n - m ≠ 0 := by omega
  have hn : n ≠ 0 := by omega
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
      change y ^ m = x ^ n at hxy
      change y ^ (n - m) = (y / x) ^ n
      symm
      rw [div_pow, div_eq_iff (pow_ne_zero n hx), ← hxy, ← pow_add,
        Nat.sub_add_cancel hmn.le]
    · apply isClosed_eq <;> fun_prop
  · rintro ⟨a, b⟩ hab
    change b ^ (n - m) = a ^ n at hab
    by_cases hb : b = 0
    · have ha : a = 0 := by
        by_contra ha
        exact pow_ne_zero n ha (by simpa [hb, hk] using hab.symm)
      subst a
      subst b
      let f : ℂ → ℂ × ℂ := fun t => (t ^ (n - m), t ^ n)
      have hf : Continuous f := by fun_prop
      have himage : f '' ({0} : Set ℂ)ᶜ ⊆ normalizedTangents m n := by
        rintro _ ⟨t, ht, rfl⟩
        have ht0 : t ≠ 0 := ht
        apply OMA.normalizedTangents_of_equation hmn (pow_ne_zero n ht0)
        rw [← pow_mul, ← pow_mul, Nat.mul_comm n]
      have hzero : (0 : ℂ) ∈ closure (({0} : Set ℂ)ᶜ) := by
        rw [(dense_compl_singleton (0 : ℂ)).closure_eq]
        exact Set.mem_univ _
      have hpre : ({0} : Set ℂ)ᶜ ⊆ f ⁻¹' closure (normalizedTangents m n) :=
        fun t ht => subset_closure (himage ⟨t, ht, rfl⟩)
      have hlimit := closure_minimal hpre (isClosed_closure.preimage hf) hzero
      change f 0 ∈ closure (normalizedTangents m n) at hlimit
      simpa only [f, zero_pow hk, zero_pow hn] using hlimit
    · exact subset_closure (OMA.normalizedTangents_of_equation hmn hb hab)
