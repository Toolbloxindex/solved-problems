module

public import PFRLogM.Inverse.Dual

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

abbrev Pair (p n : ℕ) := V p n × V p n

theorem large_graph {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (hu : 2*a ≤ cube f) :
    ∃ S : Finset (Pair p n), Set.InjOn Prod.fst (S : Set (Pair p n)) ∧
      (∀ u ∈ S, a ≤ mass f u) ∧ a * Fintype.card (V p n) ≤ ∑ u ∈ S, mass f u := by
  classical
  choose v hv using fun h => Finset.exists_max_image univ (bias f h) univ_nonempty
  let T := univ.filter (fun h => a ≤ bias f h (v h))
  let g : V p n → Pair p n := fun h => (h,v h)
  refine ⟨T.image g, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact fun he => congrArg g he
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  · have hm (h : V p n) : ∑ u, bias f h u ^ 2 ≤ a + if a ≤ bias f h (v h) then bias f h (v h) else 0 := by
      calc
        _ ≤ ∑ u, bias f h (v h) * bias f h u := Finset.sum_le_sum fun u _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right ((hv h).2 u (mem_univ _)) (sq_nonneg _)
        _ ≤ bias f h (v h) := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (sq_nonneg _) (sum_bias_le hf h)
        _ ≤ _ := by split <;> linarith
    have hh := Finset.sum_le_sum (s := univ) (fun h _ => hm h)
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,card_univ,nsmul_eq_mul] at hh
    have he := spec_sum f
    rw [Fintype.sum_prod_type] at he
    rw [Finset.sum_image (show Set.InjOn g ↑T from fun _ _ _ _ h => congrArg Prod.fst h)]
    change a * _ ≤ ∑ i ∈ T, bias f i (v i)
    unfold mass at he
    dsimp only at he
    unfold T
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (Fintype.card (V p n)))]

end
end PFRLogM.Inverse
