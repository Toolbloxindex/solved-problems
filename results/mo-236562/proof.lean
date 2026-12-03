import OMAStatements.S_mo_236562

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C hzero hadd hfixed p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have hback : F (-t) (F t p) = p := by
      rw [← hadd, neg_add_cancel, hzero]
    rw [ht, hfixed c hc (-t)] at hback
    exact hback ▸ hc
  · intro hp
    exact ⟨p, hp, 0, hzero p⟩
