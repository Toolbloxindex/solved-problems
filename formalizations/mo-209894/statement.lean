import Mathlib

/-!
# Sierpiński sets from Lebesgue measure extensions

Source: https://mathoverflow.net/questions/209894 (Ashutosh, 2015-06-22; CC BY-SA).
Credit: @Toolbloxindex

Suppose every countably generated σ-algebra extending the Borel σ-algebra on [0, 1] admits a
measure extending Lebesgue measure. The question is “Must there exist a Sierpinski set, i.e., an uncountable set of reals all of whose uncountable subsets are Lebesgue non null?”

Publication title: Sierpiński sets and extensions of Lebesgue measure

Formal reading: Assume that for each countably generated σ-algebra on the closed real unit interval
containing its Borel σ-algebra, some countably additive measure agrees with Lebesgue measure on
the Borel sets of the interval. Then there is an uncountable set of reals such that each of its
uncountable subsets has strictly positive Lebesgue outer measure.

Conventions: Mathlib’s `unitInterval` is the real subtype [0, 1] with its usual Borel measurable
space. `MeasurableSpace.CountablyGenerated` means generation by a countable family of subsets.
The order on measurable spaces is inclusion of their measurable sets. `Measure.trim` restricts
a measure to the smaller σ-algebra, and `volume` on `unitInterval` is the induced Lebesgue
measure. For arbitrary subsets of ℝ, `volume` evaluates Lebesgue outer measure. Countable sets
include finite sets.

Not stated here: The claims about Carlson’s random-real model and about a total extension of
Lebesgue measure via the Gitik–Shelah theorem.
-/

namespace OMA.S_mo_209894

open MeasureTheory

theorem main :
    ((∀ m : MeasurableSpace unitInterval,
        (@MeasurableSpace.CountablyGenerated unitInterval m →
          ∀ h : unitInterval.instMeasureSpaceElemReal.toMeasurableSpace ≤ m,
            ∃ μ : @Measure unitInterval m,
              μ.trim h = @volume unitInterval unitInterval.instMeasureSpaceElemReal)) →
      ∃ S : Set ℝ, ¬ S.Countable ∧
        ∀ T : Set ℝ, (T ⊆ S → (¬ T.Countable → (volume : Measure ℝ) T ≠ 0))) := by
  sorry

end OMA.S_mo_209894
