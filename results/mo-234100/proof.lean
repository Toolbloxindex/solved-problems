import OMAStatements.S_mo_234100

-- Problem: the least point on a variety over a finite field
-- Upstream: formal-conjectures statements/mo-234100.lean:0 (declaration OMA.S_mo_234100.main)
-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  have noSmallZero (B : ℕ) (hB : B < p) :
      ¬ ∃ a : ℕ, 1 ≤ a ∧ a ≤ B ∧ (a : ZMod p) = 0 := by
    rintro ⟨a, ha, haB, haz⟩
    have hpa : p ∣ a := (CharP.cast_eq_zero_iff (ZMod p) p a).mp haz
    exact (not_lt_of_ge ((Nat.le_of_dvd ha hpa).trans haB)) hB
  refine ⟨noSmallZero, CharP.cast_eq_zero (ZMod p) p, ?_⟩
  intro h
  exact noSmallZero 1 hp ⟨1, le_rfl, le_rfl, by simpa only [Nat.cast_one] using h⟩
