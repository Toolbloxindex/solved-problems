import OMAStatements.S_mo_373265

open ContinuousLinearMap

lemma mo373265_projection : ∃ T : StrongDual ℝ (StrongDual ℝ (ℝ × ℝ)) →L[ℝ]
    StrongDual ℝ (StrongDual ℝ ℝ),
    Function.Surjective T ∧
      Continuous (fun x : WeakDual ℝ (StrongDual ℝ (ℝ × ℝ)) =>
        (T x : WeakDual ℝ (StrongDual ℝ ℝ))) ∧
      ¬ Function.Injective T := by
  let d : StrongDual ℝ ℝ →L[ℝ] StrongDual ℝ (ℝ × ℝ) :=
    (fst ℝ ℝ ℝ).precomp ℝ
  let T : StrongDual ℝ (StrongDual ℝ (ℝ × ℝ)) →L[ℝ]
      StrongDual ℝ (StrongDual ℝ ℝ) := d.precomp ℝ
  refine ⟨T, ?_, ?_, ?_⟩
  · intro y
    let e : StrongDual ℝ (ℝ × ℝ) →L[ℝ] StrongDual ℝ ℝ :=
      (inl ℝ ℝ ℝ).precomp ℝ
    refine ⟨y.comp e, ?_⟩
    ext a
    change y ((a.comp (fst ℝ ℝ ℝ)).comp (inl ℝ ℝ ℝ)) = y a
    congr 1
  · let ev : StrongDual ℝ (StrongDual ℝ ℝ) :=
      ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    have hT (x : WeakDual ℝ (StrongDual ℝ (ℝ × ℝ))) :
        T x = x (d (ContinuousLinearMap.id ℝ ℝ)) • ev := by
      ext a
      have ha (r : ℝ) : a r = r * a 1 := by
        simpa only [smul_eq_mul, mul_one] using (map_smul a r (1 : ℝ))
      have hrepr : a = a 1 • ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext
        intro r
        change a r = a 1 * r
        rw [ha, mul_comm]
      change x (d a) = x (d (ContinuousLinearMap.id ℝ ℝ)) * a 1
      calc
        x (d a) = x (d (a 1 • ContinuousLinearMap.id ℝ ℝ)) :=
          congrArg (fun c => x (d c)) hrepr
        _ = a 1 * x (d (ContinuousLinearMap.id ℝ ℝ)) := by
          rw [map_smul, map_smul]
          rfl
        _ = _ := mul_comm _ _
    rw [funext hT]
    exact (WeakDual.eval_continuous (d (ContinuousLinearMap.id ℝ ℝ))).smul continuous_const
  · intro h
    let b : StrongDual ℝ (StrongDual ℝ (ℝ × ℝ)) :=
      ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)
    have hb : T b = T 0 := by
      rw [map_zero]
      ext a
      change a 0 = 0
      exact map_zero a
    have he := congrArg (fun z : StrongDual ℝ (StrongDual ℝ (ℝ × ℝ)) =>
      z (snd ℝ ℝ ℝ)) (h hb)
    change (1 : ℝ) = 0 at he
    exact one_ne_zero he

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373265.main) := by
  intro h
  obtain ⟨T, hsurj, hcont, hnoninj⟩ := mo373265_projection
  obtain ⟨g, _, hg⟩ := h (ℝ × ℝ) ℝ T hsurj hcont
  apply hnoninj
  intro x y heq
  exact (hg x).symm.trans ((congrArg g heq).trans (hg y))
