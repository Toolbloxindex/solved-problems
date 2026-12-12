module

public import PFRLogM.Inverse.Moment
public import PFRLogM.Inverse.Paths

@[expose] public section

/-!
The popular differences define a bipartite graph. A neighbourhood with few
bad pairs gives many paths of length four for every surviving pair of endpoints.
Counting these paths by their four differences bounds the difference set.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem bsg [Fintype G] {S : Finset G} (hs : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (he : 2*r*(S.card:ℝ)^3 ≤ ∑ d, rep S d ^ 2) :
    ∃ T ⊆ S, r*S.card/4 ≤ T.card ∧ ((T-T).card:ℝ) ≤ (16384/r^10)*T.card := by
  obtain ⟨D,hD,hd⟩ := popular hs hr he
  obtain ⟨U,hu,hc,hl⟩ := neighborhood hs hr hd
  have hp : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  obtain ⟨T,ht,hn,hz⟩ := trim (lt_of_lt_of_le (by positivity) hc) hl
  have hsize : r*S.card/4 ≤ T.card := by linarith
  refine ⟨T,ht.trans hu,hsize,?_⟩
  have hh : ((T-T).card:ℝ) * (r^5*(S.card:ℝ)^3/4096) ≤ (D.card:ℝ)^4 := by
    have hg : ((quad D).card:ℝ) = (D.card:ℝ)^4 := by simp [quad]; ring
    rw [← hg,← nsmul_eq_mul,← Finset.sum_const]
    have hb := card_filter_le (quad D) (fun x => gap x ∈ T-T)
    rw [← sum_card_fiberwise_eq_card_filter] at hb
    refine le_trans ?_ (Nat.cast_le.mpr hb)
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro d hd'
    obtain ⟨u,hu',v,hv,rfl⟩ := mem_sub.mp hd'
    obtain ⟨Z,hZ,hz'⟩ := hz u hu' v hv
    refine le_trans ?_ (paths (by positivity) hz')
    calc
      _ = (r*S.card/4)*(r^2*S.card/32)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (S.card:ℝ)^3 by positivity)
  calc
    _ = (((T-T).card:ℝ) * (r^5*(S.card:ℝ)^3/4096) * r^4) * (4096*r) := by ring
    _ ≤ ((D.card:ℝ)*r)^4 * (4096*r) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
    _ ≤ (S.card:ℝ)^4 * (4096*r) := by gcongr
    _ = 16384 * (r*S.card/4) * (S.card:ℝ)^3 := by ring
    _ ≤ _ := by gcongr

end
end PFRLogM.Inverse
