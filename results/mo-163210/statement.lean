import Mathlib

/-!
# Products of spaces containing no copies of $\ell_2(\Gamma)$

Source: https://mathoverflow.net/questions/163210 (M.González, 2014-04-12; CC BY-SA).
Credit: @Toolbloxindex

"Given an infinite set $\Gamma$, I would like to know if the class of Banach spaces containing no copies of $\ell_2(\Gamma)$ is stable under finite products." The statement asserts this closure for every infinite index set, including the countable case described in the question.

Conventions: The index set is a type `Γ` with `Infinite Γ`. The real and complex scalar conventions are expressed uniformly by `RCLike 𝕜`, with the same field for all spaces and maps. A Banach space is a complete normed `𝕜`-vector space. The space $\ell_2(\Gamma)$ is Mathlib's `lp` of the constant scalar family on `Γ` at exponent `2 : ENNReal`. A copy is a submodule with its inherited norm that is continuously linearly equivalent to this `lp` space over `𝕜`. A finite product is the dependent function space of a family indexed by `Fin n` for `n : ℕ`, with Mathlib's supremum norm, including the empty product when `n = 0`.

Not stated here: The total-incomparability characterization used as background for the countable case, and the question comment's $\ell_p(\Gamma)$ variants, including the $p = 1$ case and the assertions about complemented embeddings.
-/

namespace OMA.S_mo_163210

universe u v w

/-- A Banach-space copy of the scalar square-summable space on `Γ` inside `X`. -/
def ContainsL2Copy (𝕜 : Type v) [RCLike 𝕜] (Γ : Type u) (X : Type w)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ S : Submodule 𝕜 X, Nonempty (lp (fun _ : Γ => 𝕜) (2 : ENNReal) ≃L[𝕜] S)

theorem main :
    ∀ (Γ : Type u) [Infinite Γ] (𝕜 : Type v) [RCLike 𝕜]
      (n : ℕ) (X : Fin n → Type w)
      [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
      [∀ i, CompleteSpace (X i)],
      ((∀ i : Fin n, ¬ ContainsL2Copy 𝕜 Γ (X i)) →
        ¬ ContainsL2Copy 𝕜 Γ ((i : Fin n) → X i)) := by sorry

end OMA.S_mo_163210
