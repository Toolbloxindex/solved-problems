import Mathlib

/-!
# Finding a cyclic cubic extension of a field

Source: https://mathoverflow.net/questions/298362 (thierry stulemeijer, 2018-04-20; CC BY-SA).
Credit: @Toolbloxindex

Let $E/K$ be a Galois extension of degree $6$ with Galois group $S_3$, and choose distinct
transpositions $s_1,s_2$. Suppose $s_1(x)=s_2(x)=x^{-1}$ and $x$ is not of the form
$y(s_1s_2)(y)(s_1s_2)^2(y)$ for any $y\in E$. How to prove that there exists a degree $3$ extension $L$ of $E$ which is Galois over $K$ with Galois group $\mathbf{Z}/3\mathbf{Z}\times S_3$ and such that there exists $y\in L$ satisfying $y.(s_1s_2)(y).(s_1s_2)^2(y)=x$?

Conventions: Fields and their inclusions use Mathlib's `Field`, `Algebra`, and `IsScalarTower`.
Degrees are natural-valued `Module.finrank` and Galois extensions use `IsGalois`. The chosen
identification of the group of $K$-algebra automorphisms of $E$ with `Equiv.Perm (Fin 3)`
specifies the transpositions via `Equiv.Perm.IsSwap`. Automorphism products act by composition.
The group $\mathbf{Z}/3\mathbf{Z}$ is the additive group of `ZMod 3` written multiplicatively.
The splitting is a group homomorphism right inverse to `AlgEquiv.restrictNormalHom`. In $L$,
the norm expression uses the image of $x$ under `algebraMap E L` and the lifted automorphisms.
The non-norm hypothesis excludes $x=0$ by taking $y=0$.
The witness field $L$ is taken in the universe of $E$, which suffices for any finite extension
of $E$ by transporting its structure along a finite basis.

Not stated here: The parenthetical descriptions via the quadratic subextension, the
background on cyclicity of degree $3$ division algebras, and the proposed cube-root approach.
-/

namespace OMA.S_mo_298362

universe u v

theorem main :
    ∀ (K : Type u) [Field K] (E : Type v) [Field E] [Algebra K E] [IsGalois K E]
      (_ : Module.finrank K E = 6)
      (identify : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3))
      (s₁ s₂ : E ≃ₐ[K] E) (_ : (identify s₁).IsSwap) (_ : (identify s₂).IsSwap)
      (_ : s₁ ≠ s₂) (x : E) (_ : s₁ x = x⁻¹) (_ : s₂ x = x⁻¹)
      (_ : ¬ (∃ y : E, y * (s₁ * s₂) y * ((s₁ * s₂) ^ 2) y = x)),
      ∃ (L : Type v) (fieldL : Field L),
        letI := fieldL
        ∃ algebraKL : Algebra K L,
          letI := algebraKL
          ∃ algebraEL : Algebra E L,
            letI := algebraEL
            ∃ tower : IsScalarTower K E L,
              letI := tower
              Module.finrank E L = 3 ∧ IsGalois K L ∧
                Nonempty ((L ≃ₐ[K] L) ≃* (Multiplicative (ZMod 3) × Equiv.Perm (Fin 3))) ∧
                ∃ lift : (E ≃ₐ[K] E) →* (L ≃ₐ[K] L),
                  (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E).comp lift =
                    MonoidHom.id (E ≃ₐ[K] E) ∧
                  ∃ y : L, y * (lift (s₁ * s₂)) y * ((lift (s₁ * s₂)) ^ 2) y = algebraMap E L x := by
  sorry

end OMA.S_mo_298362
