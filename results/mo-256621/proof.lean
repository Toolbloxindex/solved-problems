import OMAStatements.S_mo_256621

open OMA.S_mo_256621
open scoped RealInnerProductSpace

namespace OMA.Mo256621

theorem closed_graph_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ.[ℝ] E) :
    A.IsClosable ∧ A.closure = A := by
  have heq : A.graph.topologicalClosure = A.graph :=
    le_antisymm
      (A.graph.topologicalClosure_minimal le_rfl A.graph.closed_of_finiteDimensional)
      A.graph.le_topologicalClosure
  have hc : A.IsClosable := ⟨A, heq⟩
  refine ⟨hc, LinearPMap.eq_of_eq_graph ?_⟩
  rw [LinearPMap.closure, dif_pos hc, ← hc.choose_spec]
  exact heq

theorem adjoint_domain_of_restriction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (D : Submodule ℝ E) :
    (A.toPMap D).adjoint.domain = ⊤ := by
  apply top_unique
  intro y _
  change Continuous (fun x : D => inner ℝ y (A x))
  exact continuous_const.inner (A.continuous.comp continuous_subtype_val)

theorem identity_essentiallySelfAdjoint :
    EssentiallySelfAdjoint ((ContinuousLinearMap.id ℝ ℝ).toPMap ⊤) := by
  let A := (ContinuousLinearMap.id ℝ ℝ).toPMap ⊤
  obtain ⟨hc, heq⟩ := closed_graph_closure A
  change A.IsClosable ∧ IsSelfAdjoint A.closure
  refine ⟨hc, ?_⟩
  rw [heq]
  change A.adjoint = A
  have hd : Dense (A.domain : Set ℝ) := by
    change Dense ((⊤ : Submodule ℝ ℝ) : Set ℝ)
    simpa using (dense_univ : Dense (Set.univ : Set ℝ))
  apply LinearPMap.ext (adjoint_domain_of_restriction (ContinuousLinearMap.id ℝ ℝ) ⊤)
  intro x hx hy
  exact LinearPMap.adjoint_apply_eq hd ⟨x, hx⟩ (fun _ => rfl)

end OMA.Mo256621

theorem OMA.solution : type_of% @OMA.S_mo_256621.main := by
  let T : ℝ →L[ℝ] Target :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (1, 0))
  have happ (x : ℝ) : T x = WithLp.toLp 2 (x, 0) := by
    change WithLp.toLp 2 (x * 1, x * 0) = _
    simp
  have hcomp : T.adjoint.comp T = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    have h := T.adjoint_inner_left 1 (T x)
    simpa [WithLp.prod_inner_apply, Real.inner_apply, happ] using h
  have hleft : Function.LeftInverse T.adjoint T := fun x =>
    DFunLike.congr_fun hcomp x
  refine ⟨T, hleft.injective, hcomp, ?_, ?_⟩
  · rw [hcomp]
    exact OMA.Mo256621.identity_essentiallySelfAdjoint
  · let A := (T.comp T.adjoint).toPMap T.toLinearMap.range
    intro h
    change A.IsClosable ∧ IsSelfAdjoint A.closure at h
    rw [(OMA.Mo256621.closed_graph_closure A).2] at h
    have hs : A.adjoint = A := h.2
    have htop : A.domain = ⊤ := (congrArg LinearPMap.domain hs).symm.trans
      (OMA.Mo256621.adjoint_domain_of_restriction (T.comp T.adjoint) T.toLinearMap.range)
    have hmem : WithLp.toLp 2 ((0, 1) : ℝ × ℝ) ∈ A.domain := by
      rw [htop]
      exact Submodule.mem_top
    change WithLp.toLp 2 ((0, 1) : ℝ × ℝ) ∈ T.toLinearMap.range at hmem
    obtain ⟨x, hx⟩ := hmem
    change T x = _ at hx
    rw [happ] at hx
    have hzero : (0 : ℝ) = 1 :=
      congrArg (fun v : Target => v.ofLp.2) hx
    exact zero_ne_one hzero
