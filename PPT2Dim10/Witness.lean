module

public import PPT2Dim10.Channel
public import PPT2Dim10.Gap

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

def Block (W : Big ℝ) := ∀ u v : D → ℝ, 0 ≤ trace (W * atom u v)

lemma trace_proj {K ι : Type} [RCLike K] [Fintype ι] (A : Matrix ι ι K) (x : ι → K) :
    trace (A * proj x) = star x ⬝ᵥ A *ᵥ x := by
  rw [proj, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

lemma pp (x y : D → ℝ) : trace (proj x * proj y) = (x ⬝ᵥ y)^2 := by
  rw [trace_proj, proj, vecMulVec_mulVec, star_trivial, star_trivial, dotProduct_smul,
    dotProduct_comm y, sq]
  rfl

lemma gram_trace (n : ℕ) (u : Tab) (x : D → ℝ) :
    trace (m10 (gramZ n u) * proj x) =
      let y := (mat u : Matrix (Fin n) D ℝ) *ᵥ x
      y ⬝ᵥ y := by
  rw [trace_proj, star_trivial, m10, gram_mat, ← mulVec_mulVec, dotProduct_transpose_mulVec]

def rowVec (u : Tab) (k : Rows) : D → ℝ := (m10 u)ᵀ *ᵥ z k

lemma row_apply (u : Tab) (k : Rows) (i : D) : rowVec u k i = ↑(mulZ Z u k i) := by
  simp [rowVec, mulVec, m10, z, dotProduct, mulZ, total_cast, mul_comm]

lemma pulled_eq : big pulled =
    (∑ k : Rows, atom (rowVec R k) (rowVec S k)) +
    (2:ℝ)^640 • (m10 (gramZ 3 R) ⊗ₖ m10 (gramZ 3 S)) -
    (2:ℝ)^520 • (m10 (gramZ 10 R) ⊗ₖ m10 (gramZ 10 S)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [big_apply, pulled, kronZ, Int.cast_sub, Int.cast_add, total_cast, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, Matrix.sum_apply, atom, proj, star_trivial, vecMulVec_apply,
    row_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    kroneckerMap_apply, m10, mat_apply]

theorem pulled_block : Block (big pulled) := by
  intro u v
  rw [pulled_eq, atom, sub_mul, add_mul, Finset.sum_mul, Matrix.smul_mul, Matrix.smul_mul,
    trace_sub, trace_add, trace_sum, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  simp only [atom, ← mul_kronecker_mul, trace_kronecker, pp, gram_trace]
  have dot (M : Tab) (k : Rows) (x : D → ℝ) :
      rowVec M k ⬝ᵥ x = z k ⬝ᵥ m10 M *ᵥ x := by
    rw [rowVec, dotProduct_comm, dotProduct_transpose_mulVec]
  simp_rw [dot]
  have h := product_gap (m10 R *ᵥ u) (m10 S *ᵥ v)
  change 2^520 * ((m10 R *ᵥ u) ⬝ᵥ (m10 R *ᵥ u)) * ((m10 S *ᵥ v) ⬝ᵥ (m10 S *ᵥ v)) ≤
    2^640 * ( ((mat R : Matrix (Fin 3) D ℝ) *ᵥ u) ⬝ᵥ ((mat R : Matrix (Fin 3) D ℝ) *ᵥ u) ) *
      ( ((mat S : Matrix (Fin 3) D ℝ) *ᵥ v) ⬝ᵥ ((mat S : Matrix (Fin 3) D ℝ) *ᵥ v) ) + _ at h
  unfold m10 at *
  linarith only [h]

lemma pulled_ipt : IPT (big pulled) := by
  have g (n : ℕ) (u : Tab) (i j : ℕ) : gramZ n u i j = gramZ n u j i := by
    unfold gramZ
    simp_rw [mul_comm (u _ i)]
  constructor <;> intro i j a b <;> simp only [big_apply, pulled, kronZ]
  · simp_rw [g _ R j i, mul_comm (mulZ Z R _ j) (mulZ Z R _ i)]
  · simp_rw [g _ S b a, mul_comm (mulZ Z S _ b) (mulZ Z S _ a)]

lemma trace_local (A B : Big ℝ) (U V : Mat ℝ) :
    trace (localMap U V A * B) = trace (A * localMap Uᵀ Vᵀ B) := by
  have ht : Uᵀ ⊗ₖ Vᵀ = (U ⊗ₖ V)ᵀ := rfl
  rw [localMap, localMap, ht, transpose_transpose, mul_assoc, mul_assoc, trace_mul_comm (U ⊗ₖ V)]
  simp [mul_assoc]

lemma local_atom (x y : D → ℝ) (U V : Mat ℝ) :
    localMap U V (atom x y) = atom (U *ᵥ x) (V *ᵥ y) := by
  have e : (U ⊗ₖ V)ᵀ = Uᵀ ⊗ₖ Vᵀ := rfl
  rw [localMap, e, atom, ← mul_kronecker_mul, ← mul_kronecker_mul, proj_local, proj_local, atom]

lemma Block.localMap {A : Big ℝ} (h : Block A) (U V : Mat ℝ) :
    Block (QCh.localMap U V A) := by
  intro x y
  rw [trace_local, local_atom]
  exact h _ _

def raw := localMap bmat (bmat⁻¹)ᵀ (big pulled)
def score : ℝ := trace (big pulled * big square)
def W : Big ℝ := (-(gain^2 * score))⁻¹ • raw

theorem W_ipt : IPT W := (pulled_ipt.localMap _ _).scale _
theorem W_symm : Wᵀ = W := W_ipt.symm

lemma raw_pairing : trace (raw * choi (twice Phi)) = gain^2 * score := by
  rw [choi_two, phys, Matrix.mul_smul, trace_smul, smul_eq_mul, raw, trace_local, transpose_transpose]
  change gain^2 * trace (big pulled * (Back * (Fwd * big square * Fwdᵀ) * Backᵀ)) = _
  rw [← mul_assoc Back (Fwd * big square), ← mul_assoc Back Fwd, bf, Matrix.one_mul, mul_assoc (big square), ← transpose_mul, bf,
    transpose_one, Matrix.mul_one]
  rfl

theorem W_block_of_score (h : score < 0) : Block W := by
  intro u v
  rw [W, Matrix.smul_mul, trace_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg _) h.le))) ((pulled_block.localMap _ _) u v)

theorem pairing_of_score (h : score < 0) : trace (W * choi (twice Phi)) = -1 := by
  rw [W, Matrix.smul_mul, trace_smul, smul_eq_mul, raw_pairing, inv_neg, neg_mul,
    inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ gain_pos.ne') h.ne)]

end
end QCh
