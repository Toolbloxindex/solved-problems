module

public import PFRLogM.Inverse.Lift
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PFRLogM.Inverse.BSG

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def PairCover (p : ℕ) [Fact p.Prime] (C : ℝ) : Prop :=
  ∀ {d : ℕ} {T : Finset (Pair p d)}, T.Nonempty → ∀ {K : ℝ}, ((T-T).card:ℝ) ≤ K*T.card →
    ∃ (H : AddSubgroup (Pair p d)) (X : Finset (Pair p d)), Nat.card H ≤ T.card ∧
      (X.card:ℝ) ≤ p*K^C ∧ ∀ a ∈ T, ∃ x ∈ X, a-x ∈ H

def linearMean (f : V p n → ℂ) (M : MatrixMap p n) (w : V p n) :=
  𝔼 h, bias f h (M h + w)

theorem large_linearMean {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {C : ℝ}
    (hC : PairCover p C) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : 2*r = a^4) (hu : 2*a ≤ cube f) :
    ∃ (M : MatrixMap p n) (w : V p n),
      a^2 * r / (4 * ((p:ℝ) * (16384/r^10)^C)^2) ≤ linearMean f M w := by
  obtain ⟨S,hi,hs,hc,he⟩ := graph_energy hf ha hu
  have hp : (0:ℝ) < S.card := lt_of_lt_of_le (by positivity) hc
  rw [← hra] at he
  obtain ⟨T,ht,hn,hd⟩ := bsg (Finset.card_pos.mp (by exact_mod_cast hp)) hr he
  have ht' : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) hn
  have ht0 := Finset.card_pos.mp (show 0 < T.card by exact_mod_cast ht')
  obtain ⟨H,X,hh,hX,hx⟩ := hC ht0 hd
  obtain ⟨M,w,B,hb,hb',hg⟩ := covered_graph ht0 (hi.mono ht) hh hx
  refine ⟨M,w,?_⟩
  let R := (p:ℝ) * (16384/r^10)^C
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have hR : 0 < R := by unfold R; positivity
  have h1 : (T.card:ℝ) ≤ R^2 * B.card := by
    refine le_trans (b := (X.card:ℝ)^2*B.card) (by exact_mod_cast hb') ?_
    unfold R
    gcongr
  have h2 : (B.card:ℝ)*a ≤ ∑ h, bias f h (M h + w) := by
    refine le_trans (b := ∑ h ∈ B.image Prod.fst, bias f h (M h + w)) ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    rw [Finset.sum_image (hi.mono (hb.trans ht)),← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro u hu'
    rw [← hg u hu']
    exact hs u (ht (hb hu'))
  rw [linearMean,Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc
    _ = r*(a * Fintype.card (V p n))/4 * a * 4 := by ring
    _ ≤ (T.card:ℝ)*a*4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((by gcongr : r*(a * Fintype.card (V p n))/4 ≤ r*S.card/4).trans hn) ha.le) (by norm_num)
    _ ≤ R^2*B.card*a*4 := by gcongr
    _ = (B.card:ℝ)*a*(4*R^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

end
end PFRLogM.Inverse
