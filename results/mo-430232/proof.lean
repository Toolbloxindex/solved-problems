import OMAStatements.S_mo_430232

namespace OMA.S_mo_430232

lemma evalWord_append_mo430232 {α G : Type*} [Group G] (letter : α → G)
    (u v : List α) : evalWord letter (u ++ v) = evalWord letter u * evalWord letter v := by
  simp only [evalWord, List.map_append, List.prod_append]

end OMA.S_mo_430232

open OMA.S_mo_430232

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  intro α G _ _ letter hsurj
  constructor
  · rintro ⟨σ, hσ, M, hM⟩
    let : Fintype σ := hσ
    obtain ⟨representative, hrepresentative⟩ := hsurj.hasRightInverse
    refine Finite.of_injective (fun g : G => M.eval (representative g)) ?_
    intro g h hstate
    obtain ⟨suffix, hsuffix⟩ := hsurj h⁻¹
    have eval_append (w : List α) :
        M.eval (w ++ suffix) = M.evalFrom (M.eval w) suffix := by
      simp only [DFA.eval, DFA.evalFrom, List.foldl_append]
    have same_state : M.eval (representative g ++ suffix) =
        M.eval (representative h ++ suffix) := by
      simp only [eval_append, hstate]
    have accepts_iff (w : List α) : M.eval w ∈ M.accept ↔ evalWord letter w = 1 := by
      change M.eval w ∈ M.accept ↔ w ∈ ({u | evalWord letter u = 1} : Language α)
      rw [← hM]
      exact (M.mem_accepts (x := w)).symm
    have accepts_h : M.eval (representative h ++ suffix) ∈ M.accept := by
      apply (accepts_iff _).mpr
      rw [evalWord_append_mo430232, hrepresentative h, hsuffix, mul_inv_cancel]
    have accepts_g : M.eval (representative g ++ suffix) ∈ M.accept := by
      rw [same_state]
      exact accepts_h
    have product_eq := (accepts_iff _).mp accepts_g
    rw [evalWord_append_mo430232, hrepresentative g, hsuffix] at product_eq
    exact mul_inv_eq_one.mp product_eq
  · intro hG
    let : Finite G := hG
    let e := Finite.equivFin G
    let M : DFA α (Fin (Nat.card G)) :=
      { step := fun s a => e (e.symm s * letter a)
        start := e 1
        accept := {s | s = e 1} }
    have eval_from (w : List α) (g : G) :
        M.evalFrom (e g) w = e (g * evalWord letter w) := by
      induction w generalizing g with
      | nil => simp [DFA.evalFrom, evalWord]
      | cons a w ih =>
        change M.evalFrom (e (e.symm (e g) * letter a)) w = _
        rw [e.symm_apply_apply, ih]
        simp only [evalWord, List.map_cons, List.prod_cons, mul_assoc]
    refine ⟨_, inferInstance, M, ?_⟩
    ext w
    rw [M.mem_accepts]
    change M.evalFrom (e 1) w = e 1 ↔ evalWord letter w = 1
    rw [eval_from, one_mul, e.apply_eq_iff_eq]
