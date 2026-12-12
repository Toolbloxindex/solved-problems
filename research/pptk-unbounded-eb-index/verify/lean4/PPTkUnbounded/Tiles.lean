module
public import PPTkUnbounded.Array

/-! Sum the repaired terms over ordered word pairs and divide by two. The total
over all output blocks is the projector of the word sum plus a small positive
budget. The size of the correction on label differences drops out of this sum. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A I W : Type} [Fintype W]

lemma sum_sym (v : W → Vec A) :
    (2:ℝ)⁻¹ • (∑ i, ∑ j, sym (v i) (v j)) = proj (∑ i, v i) := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, sym_entry, proj, vecMulVec_apply,
    star_trivial, Finset.sum_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

lemma sum_proj (v : W → Vec A) :
    (2:ℝ)⁻¹ • (∑ i, ∑ j, (proj (v i) + proj (v j))) =
      (Fintype.card W : ℝ) • ∑ i, proj (v i) := by
  simp only [sum_add_distrib, sum_const, card_univ, ← smul_sum, ← Nat.cast_smul_eq_nsmul ℝ]
  module

variable [Fintype I] [DecidableEq I]

def tiles (t : ℝ) (v : W → Vec A) (f : W → W → I) :=
  (2:ℝ)⁻¹ • ∑ i, ∑ j, tile t (v i) (v j) (f i i) (f j j) (f i j)

def budget (v : W → Vec A) := (Fintype.card W : ℝ) • ∑ i, proj (v i)

lemma tiles_psd [Fintype A] {t : ℝ} (ht : 0 < t) (v : W → Vec A) (f : W → W → I) :
    (tiles t v f).PosSemidef := by
  let p := fun i => tag (v i) (f i i)
  have e : (tiles t v f - proj (∑ i, p i)).PosSemidef := by
    rw [tiles, ← sum_sym, ← smul_sub, ← sum_sub_distrib]
    apply PosSemidef.smul _ (by norm_num : (0:ℝ) ≤ 2⁻¹)
    refine posSemidef_sum _ fun i _ => ?_
    rw [← sum_sub_distrib]
    exact posSemidef_sum _ fun j _ => repair_psd ht (p i) (p j)
      (tag (v i) (f i j)) (tag (v j) (f i j))
  simpa using e.add (proj_psd (∑ i, p i))

omit [Fintype I] in
lemma tiles_r {t : ℝ} (ht : Rq t) {v : W → Vec A} (hv : ∀ i, RV (v i)) (f : W → W → I) :
    RM (tiles t v f) :=
  (RM.sum fun i => RM.sum fun j => tile_r ht (hv i) (hv j) _ _ _).smul
    (Rq.inv ⟨2, by norm_num⟩)

omit [Fintype I] in
lemma tiles_ipt (t : ℝ) (v : W → Vec A) (f : W → W → I) : IPT (tiles t v f) :=
  (IPT.sum fun i => IPT.sum fun j => tile_ipt t (v i) (v j) _ _ _).scale _

def totLin : M (A × I) →ₗ[ℝ] M A where
  toFun := total
  map_add' X Y := by ext; simp [total, Matrix.sum_apply, sum_add_distrib]
  map_smul' c X := by ext; simp [total, Matrix.sum_apply, mul_sum]

lemma total_tiles (t : ℝ) (v : W → Vec A) (f : W → W → I) :
    total (tiles t v f) = proj (∑ i, v i) + t • budget v := by
  have e (i j : W) : totLin (tile t (v i) (v j) (f i i) (f j j) (f i j)) =
      sym (v i) (v j) + t • (proj (v i) + proj (v j)) := tile_total ..
  change totLin (tiles t v f) = _
  simp only [tiles, map_smul, map_sum, e, sum_add_distrib, ← smul_sum, smul_add, sum_sym]
  rw [budget, ← sum_proj]
  simp only [sum_add_distrib, smul_add]
  module

omit [Fintype I] in
lemma tiles_kill [Fintype A] (H : I → M A) (hp : ∀ i, (H i).PosSemidef)
    (t : ℝ) (v : W → Vec A) (f : W → W → I)
    (h : ∀ i j, en (H (f i j)) (v i) = 0 ∧ en (H (f i j)) (v j) = 0) (a : I) :
    cost (H a) (part (tiles t v f) a a) = 0 := by
  have e : part (tiles t v f) a a = (2:ℝ)⁻¹ • ∑ i, ∑ j,
      part (tile t (v i) (v j) (f i i) (f j j) (f i j)) a a := by
    ext; simp [tiles, Matrix.sum_apply]
  rw [e, cost_smul, cost_sum]
  have z (i j : W) := tile_kill H hp t (v i) (v j) (f i i) (f j j) (f i j)
    (h i i).1 (h j j).1 (h i j).1 (h i j).2 a
  simp only [cost_sum, z, sum_const_zero, mul_zero]
