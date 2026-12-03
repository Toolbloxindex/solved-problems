import OMAStatements.S_mo_239166

private lemma mo239166_filter {n : ℕ} (hn : 0 < n) :
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun p => p.1 * p.2 = n)) = n.divisorsAntidiagonal := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.mem_divisorsAntidiagonal, Nat.lt_succ_iff]
  constructor
  · exact fun h => ⟨h.2, Nat.ne_of_gt hn⟩
  · rintro ⟨hmul, _⟩
    exact ⟨⟨Nat.le_of_dvd hn ⟨p.2, hmul.symm⟩,
      Nat.le_of_dvd hn ⟨p.1, by simpa [Nat.mul_comm] using hmul.symm⟩⟩, hmul⟩

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  calc
    _ = ∑ p ∈ Finset.range 7 ×ˢ Finset.range 7,
          if p.1 * p.2 = 6 then a p.1 else 0 := by
      rw [Finset.sum_product]
    _ = ∑ p ∈ Nat.divisorsAntidiagonal 6, a p.1 := by
      rw [← Finset.sum_filter, mo239166_filter (by decide : 0 < 6)]
    _ = _ := Nat.sum_divisorsAntidiagonal (fun d _ => a d)
