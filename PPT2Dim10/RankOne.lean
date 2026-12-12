module

public import PPT2Dim10.Index
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker
noncomputable section

lemma rank_proj {ι : Type} [Fintype ι] {x : ι → ℝ} (h : x ≠ 0) : (proj x).rank = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  change x i ≠ 0 at hi
  let f : Fin 1 → ι := fun _ => i
  have d : ((proj x).submatrix f f).det ≠ 0 := by
    simp [proj, vecMulVec_apply, f, hi]
  have low := rank_submatrix_le (proj x) f f
  rw [rank_of_det_ne_zero d, Fintype.card_fin] at low
  exact le_antisymm (rank_vecMulVec_le _ _) low

/-- Drop vanishing terms so every summand has rank exactly one. -/
theorem Sep.rank_one {M : Big ℝ} (h : Sep M) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (u v : ι → D → ℝ),
      (∀ i, 0 < c i ∧ (proj (u i)).rank = 1 ∧ (proj (v i)).rank = 1 ∧
        (proj (u i) ⊗ₖ proj (v i)).rank = 1) ∧
      M = ∑ i, c i • (proj (u i) ⊗ₖ proj (v i)) := by
  classical
  obtain ⟨ι, _, c, u, v, hc, e⟩ := h.finite
  let p := fun i => 0 < c i ∧ u i ≠ 0 ∧ v i ≠ 0
  refine ⟨Subtype p, inferInstance, fun i => c i, fun i => u i, fun i => v i, ?_, ?_⟩
  · rintro ⟨i, hp, hu, hv⟩
    refine ⟨hp, rank_proj hu, rank_proj hv, ?_⟩
    change (atom (u i) (v i)).rank = 1
    rw [atom_eq]
    apply rank_proj
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨(a,b), mul_ne_zero ha hb⟩
  · let f := fun i => c i • atom (u i) (v i)
    have hz : ∑ i : {i // ¬ p i}, f i.val = 0 := by
      refine sum_eq_zero fun ⟨i, hi⟩ _ => ?_
      by_cases h0 : c i = 0
      · simp [f, h0]
      have h' : u i = 0 ∨ v i = 0 := by
        by_contra! hh
        exact hi ⟨lt_of_le_of_ne (hc i) (Ne.symm h0), hh⟩
      rcases h' with hu | hv <;> ext x y <;> simp [f, atom, proj, vecMulVec_apply, *]
    rw [e, ← Fintype.sum_subtype_add_sum_subtype p f, hz, add_zero]
    rfl

end
end QCh
