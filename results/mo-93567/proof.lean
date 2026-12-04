import OMAStatements.S_mo_93567

open CategoryTheory CategoryTheory.Limits

private theorem mo93567_pullback_of_le {C : Type*} [Category C]
    {A B : ℕ ⥤ C} (α : B ⟶ A)
    (hs : ∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n)
      (α.app (n + 1)) (A.map (homOfLE (Nat.le_succ n))))
    {m n : ℕ} (hmn : m ≤ n) :
    IsPullback (B.map (homOfLE hmn)) (α.app m) (α.app n) (A.map (homOfLE hmn)) := by
  induction hmn with
  | refl =>
    have e : homOfLE (le_refl m) = 𝟙 m := Subsingleton.elim _ _
    rw [e, B.map_id, A.map_id]
    exact IsPullback.id_horiz (α.app m)
  | @step k h ih =>
    rw [← homOfLE_comp h (Nat.le_succ k), B.map_comp, A.map_comp]
    exact ih.paste_horiz (hs k)

theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro ha B b α f hf hs
    apply ha b α f hf
    intro m n g
    rw [← homOfLE_leOfHom g]
    exact mo93567_pullback_of_le α hs (leOfHom g)
  · intro ha B b α f hf hα
    exact ha B b α f hf (fun n => hα (homOfLE (Nat.le_succ n)))
