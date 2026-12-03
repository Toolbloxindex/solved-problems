import Mathlib

/-!
# When every subset of a metric space is Borel

Source: https://mathoverflow.net/questions/224562 (Donald, 2015-11-26; CC BY-SA).
Credit: @Toolbloxindex

Assume Martin's axiom and the negation of the continuum hypothesis. Suppose every
subset of a metric space $X$ is Borel. “Must every subset of $X$ be $F_{\sigma}$?”

Conventions: The statement is universe-polymorphic, with forcing posets, cardinals,
and metric spaces in the same universe. In a forcing poset, smaller conditions are
stronger. The countable chain condition means that every `IsAntichain` for the
compatibility relation is `Set.Countable`. Conditions are compatible when they have
a common lower bound. Dense sets are `IsCoinitial`, and filters are `Order.PFilter`s.
Martin's axiom concerns families of dense sets of cardinality strictly less than
`Cardinal.continuum`. The continuum hypothesis is equality of the continuum and
`Cardinal.aleph 1`. The space $X$ carries a `MetricSpace` structure. Borel sets are
`MeasurableSet` for `borel X`. The $F_{\sigma}$ property uses the same metric
topology, and is expressed by the complement being $G_{\delta}$ via `IsGδ`.

Not stated here: The introductory fact about sets of reals of size less than the
continuum, or the answer's consistency example without the stated axioms.
-/

namespace OMA.S_mo_224562

universe u

/-- Martin's axiom for nonempty partially ordered sets in universe `u`. -/
def MartinsAxiom : Prop :=
  ∀ (P : Type u) [PartialOrder P] [Nonempty P],
    (∀ A : Set P,
      (IsAntichain (fun p q => ∃ r : P, r ≤ p ∧ r ≤ q) A → A.Countable)) →
    (∀ D : Set (Set P),
      (Cardinal.mk ↥D < Cardinal.continuum →
        ((∀ d ∈ D, IsCoinitial d) →
          ∃ G : Order.PFilter P, ∀ d ∈ D, ∃ p ∈ d, p ∈ G)))

/-- A set is a countable union of closed sets when its complement is a countable
intersection of open sets. -/
def IsFSigma {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  IsGδ sᶜ

theorem main :
    (MartinsAxiom.{u} →
      (Cardinal.continuum.{u} ≠ Cardinal.aleph 1 →
        ∀ (X : Type u) [MetricSpace X],
          ((∀ s : Set X, @MeasurableSet X (borel X) s) →
            (∀ s : Set X, IsFSigma s)))) := by sorry

end OMA.S_mo_224562
