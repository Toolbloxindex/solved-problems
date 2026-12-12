module

public import PFRLogM.Inverse.Energy

@[expose] public section

/-!
The graph has at most one frequency above each point. Summing the transform
identity over this graph gives a large weighted moment. Two Cauchy-Schwarz
inequalities and the fourth moment of the character sum give additive energy.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

theorem weighted_sq {ι : Type} [Fintype ι] {w : ι → ℝ} (g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {N : ℝ} (hN : ∑ i, w i ≤ N) :
    (∑ i, w i * g i)^2 ≤ N * ∑ i, w i * (g i)^2 := by
  have hn (i : ι) (_ : i ∈ univ) := mul_nonneg (hw i) (sq_nonneg (g i))
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => hw i) hn ?_).trans
    (mul_le_mul_of_nonneg_right hN (sum_nonneg hn))
  intro i _
  exact le_of_eq (by ring)

theorem graph_energy {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (hu : 2*a ≤ cube f) :
    ∃ S : Finset (Pair p n), Set.InjOn Prod.fst (S : Set (Pair p n)) ∧
      (∀ u ∈ S, a ≤ mass f u) ∧ a * Fintype.card (V p n) ≤ S.card ∧
      a^4 * (S.card:ℝ)^3 ≤ ∑ d, rep S d ^ 2 := by
  obtain ⟨S,hi,hs,hm⟩ := large_graph hf ha hu
  let N := (Fintype.card (V p n):ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hc : (S.card:ℝ) ≤ N := by
    unfold N
    exact_mod_cast (Finset.card_image_of_injOn hi).symm.trans_le (Finset.card_le_univ _)
  refine ⟨S,hi,hs,hm.trans ?_,?_⟩
  · simpa using Finset.sum_le_sum (s := S) (fun u _ => mass_le hf u)
  have bound : a*N*N ≤ ∑ v, mass f v * ‖waves S v‖ := by
    have h : ((∑ u ∈ S, mass f u) * N : ℝ) = ‖∑ v, (mass f v:ℂ) * waves S v‖ := by
      have hh : (((∑ u ∈ S, mass f u) * N : ℝ):ℂ) = ∑ v, (mass f v:ℂ) * waves S v := by
        simp only [N,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,Finset.sum_mul,dual_mass,
          waves,Finset.mul_sum]
        exact Finset.sum_comm
      rw [← hh,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (sum_nonneg (fun _ _ => mass_nn _ _)) hn.le)]
    refine (mul_le_mul_of_nonneg_right hm hn.le).trans (h.trans_le ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_nn _ _)]
  have h1 := (pow_le_pow_left₀ (by positivity) bound 2).trans
    (weighted_sq (fun v => ‖waves S v‖) (mass_nn f) (mass_total hf))
  have h2 := weighted_sq (fun v => ‖waves S v‖^2) (mass_nn f) (mass_total hf)
  apply le_of_mul_le_mul_left _ (show 0 < N^5 by positivity)
  calc
    _ ≤ N^5 * (a^4 * N^3) := by gcongr
    _ = ((a*N*N)^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = N^2 * (∑ v, mass f v * ‖waves S v‖^2)^2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg N)
    _ ≤ N^2 * (N * ∑ v, (‖waves S v‖^2)^2) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hn.le) (sq_nonneg _)
      intro v _
      exact mul_le_of_le_one_left (sq_nonneg _) (mass_le hf v)
    _ = _ := by rw [waves_four]; unfold N; ring

end
end PFRLogM.Inverse
