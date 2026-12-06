import Heilbronn.Symmetry
import Heilbronn.F4
import Heilbronn.F5
import Heilbronn.F6

namespace Heilbronn

def certificate : Family → SplitTree DirectCertificate
  | .f4 => F4.tree
  | .f5 => F5.tree
  | .f6 => F6.tree

/-- The outstanding part of the certificate, indexed by its actual open leaves.
A subsequent replay should replace this premise with proofs for those leaves. -/
def RemainingExclusions : Prop :=
  ∀ f B, (B, .openBox) ∈ (certificate f).leaves unitSupportBox →
    ∀ u p, Normalized f u p → InSupportBox B u → ¬AlignsWithGoldberg (1/120) p → ¬Strict p

theorem verified_exclusion_count :
    F4.tree.checkedCount (checkDirect .f4) unitSupportBox +
    F5.tree.checkedCount (checkDirect .f5) unitSupportBox +
    F6.tree.checkedCount (checkDirect .f6) unitSupportBox = 618 := by
  rw [F4.checked_count, F5.checked_count, F6.checked_count]

theorem no_strict_counterexample
    (reduction : AffineBoundaryReduction)
    (zengChen : ZengChenTheorem) (dehbiZeng : DehbiZengTheorem) (shen : ShenIsolation)
    (remainingBoxes : RemainingExclusions)
    {p : Fin 11 → Point ℝ} (square : ∀ i, InSquare (p i)) : ¬Strict p := by
  intro hs
  obtain ⟨f, u, q, hn, hq⟩ := reduction p square hs
  let tree := certificate f
  obtain ⟨B, c, hm, hu⟩ := tree.covers unitSupportBox hn.2.1
  have ha : tree.checkedCount (auditDirect f) unitSupportBox = tree.count := by
    cases f
    · exact F4.supplied_checks
    · exact F5.supplied_checks
    · exact F6.supplied_checks
  have hchecked := tree.mem_checked (auditDirect f) unitSupportBox B c hm ha
  by_cases hopen : c = .openBox
  · subst c
    by_cases aligned : AlignsWithGoldberg (1/120) q
    · exact shen_symmetry_excludes shen hn.1 aligned hq
    · exact remainingBoxes f B hm u q hn hu aligned hq
  · have hc : checkDirect f B c = true := by
      cases c <;> first | exact hchecked | exact False.elim (hopen rfl)
    exact checkDirect_sound zengChen.coarse dehbiZeng.coarse hn hu hc hq

/-- Conditional finite maximin value of eleven distinct points in the closed unit square.
The affine reduction and two square bounds are imported mathematical hypotheses.
The open published leaves are listed by `RemainingExclusions`. -/
theorem heilbronn_eleven_conditional
    (reduction : AffineBoundaryReduction)
    (zengChen : ZengChenTheorem) (dehbiZeng : DehbiZengTheorem) (shen : ShenIsolation)
    (remainingBoxes : RemainingExclusions) :
    IsGreatest {t : ℝ | Achievable t} threshold := by
  refine ⟨goldberg_attains, ?_⟩
  intro t ht
  change Achievable t at ht
  by_contra! h
  obtain ⟨p, -, square, ha⟩ := ht
  exact no_strict_counterexample reduction zengChen dehbiZeng shen remainingBoxes square
    (fun i j k hij hjk => h.trans_le (ha i j k hij hjk))

#print axioms verified_exclusion_count
#print axioms no_strict_counterexample
#print axioms heilbronn_eleven_conditional

end Heilbronn
