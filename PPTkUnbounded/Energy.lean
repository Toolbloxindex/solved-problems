module
public import PPTkUnbounded.Mix

/-! Write en H x for the quadratic form of H on x. Positivity supplies the
finite sum bound and upgrades zero energy to annihilation by H. The final
identities evaluate product projectors against a Choi matrix. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A B I J : Type}

def vt (u : Vec A) (v : Vec B) : Vec (A × B) := fun p => u p.1 * v p.2
lemma proj_vt (u : Vec A) (v : Vec B) : proj (vt u v) = proj u ⊗ₖ proj v := by
  ext i j; simp [vt, proj, vecMulVec_apply]; ring

def RV (x : Vec A) := ∀ i, Rq (x i)
lemma RV.proj {x : Vec A} (h : RV x) : RM (PPT.proj x) :=
  fun i j => (h i).mul (h j)
lemma RV.vt {x : Vec A} {y : Vec B} (h : RV x) (g : RV y) : RV (PPT.vt x y) :=
  fun i => (h i.1).mul (g i.2)
lemma RV.sub {x y : Vec A} (h : RV x) (g : RV y) : RV (x-y) :=
  fun i => (h i).sub (g i)
lemma RV.sum [Fintype I] {x : I → Vec A} (h : ∀ i, RV (x i)) : RV (∑ i, x i) := by
  intro a
  rw [Finset.sum_apply]
  exact Rq.sum fun i => h i a
lemma RV.scale {c : ℝ} {x : Vec A} (h : RV x) (g : Rq c) : RV (c • x) :=
  fun i => g.mul (h i)

lemma proj_psd [Fintype A] (x : Vec A) : (proj x).PosSemidef := posSemidef_vecMulVec_self_star _
lemma proj_scale (c : ℝ) (x : Vec A) : proj (c • x) = c^2 • proj x := by
  ext; simp [proj, vecMulVec_apply]; ring

variable [Fintype A] [Fintype B] [Fintype I] [Fintype J]

def cost (H X : M A) := trace (X * H)
def en (H : M A) (x : Vec A) := cost H (proj x)

lemma cost_add (H X Y : M A) : cost H (X+Y) = cost H X + cost H Y := by
  simp [cost, add_mul]
lemma cost_sub (H X Y : M A) : cost H (X-Y) = cost H X - cost H Y := by
  simp [cost, sub_mul]
lemma cost_smul (H X : M A) (c : ℝ) : cost H (c • X) = c * cost H X := by
  simp [cost]
lemma cost_sum (H : M A) (X : I → M A) : cost H (∑ i, X i) = ∑ i, cost H (X i) := by
  simp [cost, sum_mul]
lemma en_dot (H : M A) (x : Vec A) : en H x = x ⬝ᵥ H *ᵥ x := by
  rw [en, cost, trace_mul_comm, proj, mul_vecMulVec, trace_vecMulVec, star_trivial]
  exact dotProduct_comm _ _
lemma en_nn {H : M A} (h : H.PosSemidef) (x : Vec A) : 0 ≤ en H x := by
  rw [en_dot]; exact h.dotProduct_mulVec_nonneg _
lemma cost_nn {H X : M A} (h : H.PosSemidef) (g : X.PosSemidef) : 0 ≤ cost H X := by
  classical
  obtain ⟨v,rfl⟩ := proj_decomp g
  rw [cost_sum]
  exact sum_nonneg fun i _ => en_nn h _
lemma en_proj (x y : Vec A) : en (proj x) y = (y ⬝ᵥ x)^2 := by
  rw [en_dot, proj, vecMulVec_mulVec, star_trivial, dotProduct_smul,
    dotProduct_comm x, sq]; rfl
lemma en_scale (H : M A) (x : Vec A) (c : ℝ) : en H (c • x) = c^2 * en H x := by
  rw [en, proj_scale, cost_smul]; rfl
lemma en_vt (H : M A) (K : M B) (x : Vec A) (y : Vec B) :
    en (H ⊗ₖ K) (vt x y) = en H x * en K y := by
  simp only [en, cost, proj_vt, ← mul_kronecker_mul, trace_kronecker]

lemma en_sum_le {H : M A} (h : H.PosSemidef) (x : I → Vec A) :
    en H (∑ i, x i) ≤ Fintype.card I * ∑ i, en H (x i) := by
  classical
  obtain ⟨v,rfl⟩ := proj_decomp h
  have e (y : Vec A) : en (∑ i, proj (v i)) y = ∑ i, (y ⬝ᵥ v i)^2 := by
    simp only [← en_proj, en, cost, mul_sum, trace_sum]
  simp only [e]
  rw [show (∑ i, ∑ j, (x i ⬝ᵥ v j)^2) = ∑ j, ∑ i, (x i ⬝ᵥ v j)^2 from sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa [sum_dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun j => x j ⬝ᵥ v i)

lemma en_add_le {H : M A} (h : H.PosSemidef) (x y : Vec A) :
    en H (x+y) ≤ 2 * (en H x + en H y) := by
  have e := en_nn h (x-y)
  simp only [en_dot, mulVec_sub, mulVec_add, sub_dotProduct, add_dotProduct,
    dotProduct_add, dotProduct_sub] at *
  linarith

lemma en_sub_le {H : M A} (h : H.PosSemidef) (x y : Vec A) :
    en H (x-y) ≤ 2 * (en H x + en H y) := by
  have e := en_nn h (x+y)
  simp only [en_dot, mulVec_sub, mulVec_add, sub_dotProduct, add_dotProduct,
    dotProduct_add, dotProduct_sub] at *
  linarith

lemma en_sum_zero {H : M A} (h : H.PosSemidef) {x : I → Vec A}
    (g : ∀ i, en H (x i) = 0) : en H (∑ i, x i) = 0 :=
  le_antisymm ((en_sum_le h x).trans (by simp [g])) (en_nn h _)

lemma en_kill {H : M A} (h : H.PosSemidef) {x : Vec A} (g : en H x = 0) : H *ᵥ x = 0 :=
  h.dotProduct_mulVec_zero_iff.mp ((en_dot H x).symm.trans g)

lemma cost_pair {H : M A} (h : H.PosSemidef) {x : Vec A} (g : en H x = 0) (y : Vec A) :
    cost H (vecMulVec x y) = 0 := by
  rw [cost, trace_mul_comm, mul_vecMulVec, en_kill h g]; simp

lemma cost_both {H : M A} (h : H.PosSemidef) {x y : Vec A}
    (g : en H x = 0 ∨ en H y = 0) : cost H (vecMulVec x y) = 0 := by
  rcases g with g|g
  · exact cost_pair h g y
  · rw [cost, vecMulVec_mul, ← mulVec_transpose, show Hᵀ = H from h.1, en_kill h g]; simp

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
lemma en_act (X : M (A × B)) (H : M A) (x : Vec B) :
    en (act X H) x = cost X (Hᵀ ⊗ₖ proj x) := by
  rw [en_dot, cost, trace_mul_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, proj, vecMulVec_apply, star_trivial, dotProduct, mulVec, act_apply, sum_mul, mul_sum]
  have swap (f : B → B → A → A → ℝ) :
      ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := by
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
  rw [swap]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

omit [DecidableEq B] in
lemma score_atom (P : MapR A B) (x : Vec A) (y : Vec B) :
    trace (atom x y * choi P) = en (P (proj x)) y := by
  conv_rhs => rw [← act_choi P, en_act, show (proj x)ᵀ = proj x from (proj_psd _).1]
  rfl
