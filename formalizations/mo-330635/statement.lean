import Mathlib

/-!
# Ccc forcings and measurable cardinals

Source: https://mathoverflow.net/questions/330635 (Ashutosh, 2019-05-03; CC BY-SA).
Credit: @Toolbloxindex

Suppose $\kappa$ is measurable with a witnessing normal ultrafilter $U$ and $P$ is a ccc forcing. Let $\langle p_i: i < \kappa \rangle$ be a sequence of conditions in $P$ such that for every $X \in U$, $\{p_i: i \in X\}$ is predense in $P$. Must there exist an infinite $X \subseteq \kappa$ such that for every infinite $Y \subseteq X$, $\{p_i: i \in Y \}$ is predense in $P$?

Conventions: The indices form the well-ordered type `κ.ord.ToType` of the initial ordinal of the Mathlib cardinal `κ`. A witnessing normal measure is a Mathlib `Ultrafilter` on this type, with `κ` uncountable, no singleton in the ultrafilter, `CardinalInterFilter` completeness for families of size strictly below `κ`, and normality in the form that a regressive function on a member of the ultrafilter is constant on a member. Forcing conditions form a `PartialOrder` in an independent universe, with stronger conditions below weaker conditions. Compatibility means having a common stronger condition. The ccc requires every set of pairwise incompatible conditions to be `Set.Countable`, using `IsAntichain` for the compatibility relation. A set is predense if every condition is compatible with some member of the set. The sequence is a function, its indexed subfamilies give set images, and infinity means `Set.Infinite`.

Not stated here: The comments' special cases involving small separative posets with a greatest element, Cohen and random forcings, splitting reals, and finite-support iterations, or the variant with uncountable sets in a complete ccc Boolean algebra.
-/

namespace OMA.S_mo_330635

universe u v

/-- A nonprincipal, `κ`-complete, normal ultrafilter witnessing that `κ` is measurable. -/
def IsNormalMeasure (κ : Cardinal.{u}) (U : Ultrafilter κ.ord.ToType) : Prop :=
  (Cardinal.aleph0 < κ) ∧
  (∀ i : κ.ord.ToType, {i} ∉ U) ∧
  CardinalInterFilter (U : Filter κ.ord.ToType) κ ∧
  (∀ (A : Set κ.ord.ToType) (f : κ.ord.ToType → κ.ord.ToType),
    (A ∈ U → ((∀ i ∈ A, f i < i) → ∃ j, {i ∈ A | f i = j} ∈ U)))

/-- Two forcing conditions are compatible if they have a common stronger condition. -/
def Compatible {P : Type v} [PartialOrder P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

/-- Every set of pairwise incompatible forcing conditions is countable. -/
def CountableChainCondition (P : Type v) [PartialOrder P] : Prop :=
  ∀ A : Set P, (IsAntichain Compatible A → A.Countable)

/-- A set of forcing conditions is predense if each condition is compatible with a member. -/
def Predense {P : Type v} [PartialOrder P] (D : Set P) : Prop :=
  ∀ q : P, ∃ d ∈ D, Compatible q d

theorem main :
    ∀ (κ : Cardinal.{u}) (U : Ultrafilter κ.ord.ToType) (_ : IsNormalMeasure κ U)
      (P : Type v) [PartialOrder P] (_ : CountableChainCondition P)
      (p : κ.ord.ToType → P),
      ((∀ X : Set κ.ord.ToType, (X ∈ U → Predense (p '' X))) →
        ∃ X : Set κ.ord.ToType, X.Infinite ∧
          (∀ Y : Set κ.ord.ToType, (Y ⊆ X → (Y.Infinite → Predense (p '' Y))))) := by
  sorry

end OMA.S_mo_330635
