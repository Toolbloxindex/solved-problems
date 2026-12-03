import Mathlib

/-!
# Increasing a nowhere dense set in complete Erdős space

Source: https://mathoverflow.net/questions/386098 (D.S. Lipham, 2021-03-10; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be a closed nowhere dense subset of the complete Erdos space $$\mathfrak E_{\mathrm{c}}=\{x\in \ell^2:x_n\notin \mathbb Q\text{ for all }n<\omega\}.$$

Can you always find a closed nowhere dense set $Y\subset \mathfrak E_{\mathrm{c}}$ such that

• $X\subset Y$,

• $X$ is nowhere dense in $Y$, and

• $Y$ is homeomorphic to $\mathfrak E_{\mathrm{c}}$?

Conventions: The ambient real sequence space is Mathlib's `lp (fun _ : ℕ => ℝ) 2`
with its norm topology. Coordinates run over all `ℕ`, starting at zero. Complete
Erdős space is the subtype whose coordinates are `Irrational` reals, with the
induced topology. `IsClosed` and `IsNowhereDense` on `X` and `Y` refer to this
space. Nowhere density of `X` in `Y` is `IsNowhereDense` of the preimage of `X`
under the subtype inclusion of `Y`, with `Y` carrying its induced topology.
Inclusion is written `⊆`. Both inclusions are proper since complete Erdős space
is nonempty, `Y` is homeomorphic to it, and each included set is nowhere dense
in its containing space. Homeomorphism is the existence of a Mathlib `Homeomorph`.

Not stated here: nothing.
-/

namespace OMA.S_mo_386098

/-- The subspace of real square-summable sequences with all coordinates irrational. -/
abbrev CompleteErdosSpace :=
  {x : lp (fun _ : ℕ => ℝ) 2 // ∀ n : ℕ, Irrational (x n)}

theorem main :
    ∀ X : Set CompleteErdosSpace,
      ((IsClosed X ∧ IsNowhereDense X) →
        ∃ Y : Set CompleteErdosSpace,
          IsClosed Y ∧ IsNowhereDense Y ∧ X ⊆ Y ∧
            IsNowhereDense (Set.preimage (Subtype.val : Y → CompleteErdosSpace) X) ∧
            Nonempty (Y ≃ₜ CompleteErdosSpace)) := by
  sorry

end OMA.S_mo_386098
