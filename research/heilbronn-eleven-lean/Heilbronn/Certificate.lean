import Heilbronn.Direct
import Heilbronn.OrderCuts

namespace Heilbronn

inductive DirectCertificate
  | openBox
  | shortLeft
  | shortBottom
  | left
  | bottom
  | both
  | emptyX (i : Fin 11)
  | emptyY (i : Fin 11)
  | corner (i j k : Fin 11)
  | split (axis : Fin 6) (cut : ℤ) (left right : DirectCertificate)
  deriving DecidableEq

/-- Check each leaf after necessary support-order cuts. Both children of a
subdivision must pass. Failure, including an explicit open input, makes no claim. -/
def checkDirect (f : Family) (input : SupportBox) : DirectCertificate → Bool
  | .openBox => false
  | .shortLeft => decide (27 * leftSpan f (tightenOrder f input) ≤ 2 * scale)
  | .shortBottom => decide (27 * bottomSpan f (tightenOrder f input) ≤ 2 * scale)
  | .left => singleStrip (leftSpan f (tightenOrder f input))
  | .bottom => singleStrip (bottomSpan f (tightenOrder f input))
  | .both => let b := tightenOrder f input; bothStrips f (leftSpan f b) (bottomSpan f b)
  | .emptyX i =>
    let B := clipPlacement f (tightenOrder f input) i
    decide (B.x.hi < B.x.lo)
  | .emptyY i =>
    let B := clipPlacement f (tightenOrder f input) i
    decide (B.y.hi < B.y.lo)
  | .corner i j k =>
    let b := tightenOrder f input
    decide (i < j ∧ j < k) &&
      cornerExcludes (clipPlacement f b i) (clipPlacement f b j) (clipPlacement f b k)
  | .split i v l r =>
    decide ((input i).lo < v ∧ v < (input i).hi) &&
      checkDirect f (below input i v) l && checkDirect f (above input i v) r

/-- Require each supplied witness to pass. An explicit open box makes no exclusion claim. -/
def auditDirect (f : Family) (b : SupportBox) : DirectCertificate → Bool
  | .openBox => true
  | c => checkDirect f b c

private theorem Interval.nonempty {b : Interval} {x : ℝ} (h : b.Contains x) : b.lo ≤ b.hi := by
  exact_mod_cast h.1.trans h.2

theorem checkDirect_sound {f : Family} {u : Parameters} {p : Fin 11 → Point ℝ}
    {b : SupportBox} {c : DirectCertificate}
    (seven : ZengChenSeven) (eight : DehbiZengEight) (hn : Normalized f u p) (hu : InSupportBox b u)
    (hc : checkDirect f b c = true) : ¬Strict p := by
  have ht := tightenOrder_sound hu hn.2.2.1
  induction c generalizing b with
  | openBox => simp [checkDirect] at hc
  | shortLeft => exact short_left_sound hn ht (of_decide_eq_true hc)
  | shortBottom => exact short_bottom_sound hn ht (of_decide_eq_true hc)
  | left => exact single_left_sound eight hn ht hc
  | bottom => exact single_bottom_sound eight hn ht hc
  | both => exact both_strips_sound seven eight hn ht hc
  | emptyX i =>
    exact fun hs => (not_lt_of_ge (Interval.nonempty (clipPlacement_contains hn ht hs i).1))
      (of_decide_eq_true hc)
  | emptyY i =>
    exact fun hs => (not_lt_of_ge (Interval.nonempty (clipPlacement_contains hn ht hs i).2))
      (of_decide_eq_true hc)
  | corner i j k =>
    obtain ⟨hord, hcorn⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hij, hjk⟩ := of_decide_eq_true hord
    exact fun hs => (not_lt_of_ge (cornerExcludes_sound hcorn
      (clipPlacement_contains hn ht hs i) (clipPlacement_contains hn ht hs j)
      (clipPlacement_contains hn ht hs k))) (hs i j k hij hjk)

  | split axis cut lowerCert upperCert hl hr =>
    obtain ⟨hlc, hrc⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨_, hlc⟩ := Bool.and_eq_true_iff.mp hlc
    rcases split_covers hu axis cut with hleft | hright
    · exact hl hleft hlc (tightenOrder_sound hleft hn.2.2.1)
    · exact hr hright hrc (tightenOrder_sound hright hn.2.2.1)

#print axioms checkDirect_sound

end Heilbronn
