module

public import PPT2Dim10.Schur
public import PPT2Dim10.SpecNum
public import PPT2Dim10.Data

@[expose] public section

namespace QCh
open Matrix Finset
noncomputable section

set_option exponentiation.threshold 1024
abbrev Rows := Fin 16
abbrev z : Rows → D → ℝ := mat Z

def shifted (n : ℕ) (u : Tab) : Tab := fun i j =>
  (total n fun k => u i k * u j k) - diagZ (2^268) i j

def tailZ : Tab := fun i k => Z i (3+k)
set_option maxHeartbeats 0 in
theorem test10 : eqT 16 16 s10 (shifted 10 Z) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem test7 : eqT 16 16 s7 (shifted 7 tailZ) = true := by decide +kernel
theorem zsmall : every 16 (fun k => decide (total 3 (fun i => Z k i * Z k i) ≤ 2^322)) = true :=
  by decide +kernel

theorem length_nn {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

lemma swap_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c)
    (h : (A * Aᵀ - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (x : Fin n → ℝ) : c * (x ⬝ᵥ x) ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  have hp : (A * Aᵀ).PosDef := by
    have := (PosDef.one (n := Fin n) (R := ℝ)).smul hc
    simpa using this.add_posSemidef h
  have hi : Function.Injective Aᵀ.mulVec := by
    intro u v e
    apply mulVec_injective_of_isUnit hp.isUnit
    rw [← mulVec_mulVec, ← mulVec_mulVec, e]
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp hi) x
  have hh := h.dotProduct_mulVec_nonneg y
  rw [star_trivial, sub_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hh
  have hs := length_nn (A *ᵥ Aᵀ *ᵥ y - c • y)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm (A *ᵥ Aᵀ *ᵥ y) y] at hs
  rw [dotProduct_transpose_mulVec A]
  linarith only [hs, mul_nonneg hc.le hh]

theorem row_bound {n : ℕ} {u a : Tab} (h : ck 16 n a 1 = true)
    (he : eqT 16 16 a (shifted n u) = true) (f : Fin n ↪ Rows) (x : Fin n → ℝ) :
    2^268 * (x ⬝ᵥ x) ≤ ∑ i, ((mat u : Matrix Rows (Fin n) ℝ) (f i) ⬝ᵥ x)^2 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i => mat u (f i)
  have e : (mat a : Matrix Rows Rows ℝ) =
      (mat u : Matrix Rows (Fin n) ℝ) * (mat u)ᵀ - (2:ℝ)^268 • (1 : Matrix Rows Rows ℝ) := by
    rw [eq_of_test he]
    ext i j
    simp [shifted, diagZ, total_cast, Matrix.mul_apply, Matrix.one_apply, Fin.val_inj]
    norm_num
  have hs : SymT 16 a := by
    intro i hi j hj
    have t : (mat a : Matrix Rows Rows ℝ)ᵀ = mat a := by rw [e]; simp
    have := congrArg (fun M : Matrix Rows Rows ℝ => M ⟨j,hj⟩ ⟨i,hi⟩) t
    simpa using this
  have hh := (ck_good hs (by decide : (0 : ℤ)<1) h).sub hs (fun i => (f i).val)
    (Fin.val_injective.comp f.injective) (fun i => (f i).isLt) le_rfl
  change ((mat a : Matrix Rows Rows ℝ).submatrix f f).PosSemidef at hh
  rw [e] at hh
  have et : ((mat u : Matrix Rows (Fin n) ℝ) * (mat u)ᵀ -
      (2:ℝ)^268 • (1 : Matrix Rows Rows ℝ)).submatrix f f = A * Aᵀ -
        (2:ℝ)^268 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [A, Matrix.mul_apply, Matrix.one_apply, Function.swap]
  rw [et] at hh
  simpa only [A, dotProduct, mulVec, of_apply, sq] using
    (swap_bound (by positivity) hh x)

end
end QCh
