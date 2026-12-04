import Mathlib

/-!
# An infinite semidirect factor in a finite-index subquotient

Source: https://mathoverflow.net/questions/509693 (ghc1997, 2026-03-30; CC BY-SA).
Credit: @Toolbloxindex

The question assumes that $G$ is finitely generated, residually finite, and residually nilpotent,
that its proper quotients are virtually nilpotent with a common nonnegative Hirsch length bound,
and that it has an infinite normal subgroup whose lower central terms all have finite index.
Here $\mathcal{C}(G)$ consists of the quotients of finite-index subgroups of $G$.
Does there exist a group $G_{*} \in \mathcal{C}(G)$ such that $G_{*} \cong K_{*} \rtimes Q_{*}$, where $K_{*}$ is an infinite group satisfying $[K_* : \gamma_c(K_*)] < \infty$ for all $c \geq 1$?

Publication title: Structure of residually nilpotent groups with nilpotent quotients

Formal reading: For every finitely generated residually finite group with trivial intersection of
its lower central series, assume one Hirsch length bound works for the virtually nilpotent quotients
by all nontrivial normal subgroups, and assume some infinite normal subgroup has a lower central
series consisting of subgroups of finite index in it. Then some finite-index subgroup maps onto
a group isomorphic to a semidirect product with an infinite normal factor in which every term
of the factor's own lower central series has finite index.

Conventions: Mathlib supplies finite generation, residual finiteness, nilpotence, subgroup
normality, subgroup index finiteness, lower central series, quotient groups and semidirect
products. Mathlib starts the lower central series of the full group at index zero, corresponding
to $\gamma_1$, so all natural indices implement $c \geq 1$. A proper quotient has nontrivial
kernel and can be trivial. The Hirsch bound is a natural number, representing a nonnegative
integer. The Hirsch length of a virtually nilpotent quotient is computed in a finite-index
nilpotent subgroup by counting infinite cyclic factors of a finite subnormal cyclic series.
Subquotient membership is expressed by a surjective homomorphism from a finite-index subgroup.
The semidirect product uses a homomorphism from the second factor to the automorphisms of the
first, and the second factor may be trivial. The ambient group and existential group types use
the same arbitrary universe, in which subgroups, quotients and both factors have representatives.

Not stated here: The motivation concerning just non-virtually nilpotent groups, maximal
torsion-free nilpotent quotients, and analogues for soluble groups.
-/

namespace OMA.S_mo_509693

universe u

/-- A group whose full lower central series has trivial intersection is residually nilpotent. -/
def ResiduallyNilpotent (G : Type u) [Group G] : Prop :=
  (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥

/-- Every term of the lower central series of the group has finite index. -/
def HasFiniteLowerCentralQuotients (G : Type u) [Group G] : Prop :=
  ∀ n : ℕ, ((⊤ : Subgroup G).lowerCentralSeries n).FiniteIndex

/-- A finite subnormal cyclic series with at most `h` infinite factors witnesses the
Hirsch length bound for a polycyclic group. -/
def HasHirschLengthAtMost (G : Type u) [Group G] (h : ℕ) : Prop :=
  ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G),
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧
    (∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
      ∃ _ : ((S i.castSucc).comap (S i.succ).subtype).Normal,
        IsCyclic (S i.succ ⧸ (S i.castSucc).comap (S i.succ).subtype)) ∧
    Nat.card {i : Fin n // ¬ ((S i.castSucc).comap (S i.succ).subtype).FiniteIndex} ≤ h

/-- A finite-index nilpotent subgroup witnesses virtual nilpotence and carries the
Hirsch length of the ambient virtually nilpotent group. -/
def VirtuallyNilpotentWithHirschBound (G : Type u) [Group G] (h : ℕ) : Prop :=
  ∃ N : Subgroup G, Group.IsNilpotent N ∧ N.FiniteIndex ∧ HasHirschLengthAtMost N h

/-- Membership in the class of quotients of finite-index subgroups of the ambient group. -/
def IsFiniteIndexSubquotient (G H : Type u) [Group G] [Group H] : Prop :=
  ∃ U : Subgroup G, U.FiniteIndex ∧ ∃ f : U →* H, Function.Surjective f

theorem main :
    ∀ (G : Type u) [Group G], Group.FG G → Group.ResiduallyFinite G →
      ResiduallyNilpotent G →
      (∃ h : ℕ, ∀ (N : Subgroup G) (_ : N.Normal),
        (N ≠ ⊥ → VirtuallyNilpotentWithHirschBound (G ⧸ N) h)) →
      (∃ (K : Subgroup G) (_ : K.Normal), Infinite K ∧ HasFiniteLowerCentralQuotients K) →
      ∃ (Gstar : Type u) (_ : Group Gstar),
        IsFiniteIndexSubquotient G Gstar ∧
        ∃ (Kstar Qstar : Type u) (_ : Group Kstar) (_ : Group Qstar)
          (action : Qstar →* MulAut Kstar),
          Nonempty (Gstar ≃* SemidirectProduct Kstar Qstar action) ∧
          Infinite Kstar ∧ HasFiniteLowerCentralQuotients Kstar := by
  sorry

end OMA.S_mo_509693
