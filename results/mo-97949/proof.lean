import OMAStatements.S_mo_97949

open OMA.S_mo_97949

lemma mo97949_adj_iff {A : Type} (u v : Fin 2 → A) :
    adj u v ↔ u 1 = v 0 := by
  constructor
  · rintro ⟨t, _, hu, hv, _⟩
    exact hu.symm.trans hv
  · intro h
    exact ⟨![u 0, u 1, v 1], rfl, rfl, h, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  refine ⟨![u 1, v 0], ⟨(mo97949_adj_iff _ _).mpr rfl, (mo97949_adj_iff _ _).mpr rfl⟩, ?_⟩
  rintro w ⟨huw, hwv⟩
  funext i
  fin_cases i
  · exact ((mo97949_adj_iff _ _).mp huw).symm
  · exact (mo97949_adj_iff _ _).mp hwv
