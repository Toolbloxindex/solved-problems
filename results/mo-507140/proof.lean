import OMAStatements.S_mo_507140

open scoped ContDiff Manifold
open Manifold OMA.S_mo_507140

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507140.main) := by
  intro h
  classical
  let M := E 0 ⊕ E 0
  let G := Equiv.Perm M
  let ρ : Representation ℝ G (E 0) := 1
  have smoothAction : SmoothAction G 0 M := fun _ => contMDiff_of_discreteTopology
  have framing : Nonempty (EquivStableFraming G 0 M (E 0) (E 0) ρ ρ) := by
    refine ⟨{
      e := ?_
      smooth := contMDiff_of_subsingleton
      equivariant := fun _ _ _ _ => Subsingleton.elim _ _ }⟩
    intro x
    letI : Subsingleton (TangentSpace 𝓘(ℝ, E 0) x) :=
      inferInstanceAs (Subsingleton (E 0))
    exact (LinearEquiv.ofSubsingleton _ _).toContinuousLinearEquiv
  obtain ⟨n, f, embedding, equivariant⟩ :=
    h G 0 M smoothAction (E 0) (E 0) ρ ρ framing
  let x : M := Sum.inl 0
  let y : M := Sum.inr 0
  let g : G := Equiv.swap x y
  have fixed : g • x = x := embedding.isEmbedding.injective (by
    simpa [ρ] using equivariant g x)
  change Equiv.swap x y x = x at fixed
  rw [Equiv.swap_apply_left] at fixed
  change Sum.inr (0 : E 0) = Sum.inl (0 : E 0) at fixed
  cases fixed
