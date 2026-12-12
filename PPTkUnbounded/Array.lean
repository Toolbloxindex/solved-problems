module
public import PPTkUnbounded.Seed

/-! Two words carry a common label. Moving their cross term to that label
preserves the two partial transpose symmetries. The repair identity is a
sum of three positive squares, with a controllably small diagonal cost. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A I W : Type}

def part (X : M (A × I)) (i j : I) : M A := X.submatrix (·,i) (·,j)
@[simp] lemma part_apply (X : M (A × I)) (i j : I) (a b : A) :
    part X i j a b = X (a,i) (b,j) := rfl
def total [Fintype I] (X : M (A × I)) := ∑ i, ∑ j, part X i j

def unitV [DecidableEq I] (i : I) : Vec I := Pi.single i 1
@[simp] lemma unitV_apply [DecidableEq I] (i j : I) : unitV i j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _
lemma unitV_r [DecidableEq I] (i : I) : RV (unitV i) := by
  intro j; rw [unitV_apply]; split
  · exact .one
  · exact .zero
lemma en_unit [DecidableEq I] [Fintype I] (X : M I) (i : I) : en X (unitV i) = X i i := by
  simp [en_dot, dotProduct, mulVec]

lemma IPT.add {X Y : M (A × I)} (x : IPT X) (y : IPT Y) : IPT (X+Y) :=
  ⟨fun i j a b => congrArg₂ (· + ·) (x.fst i j a b) (y.fst i j a b),
    fun i j a b => congrArg₂ (· + ·) (x.snd i j a b) (y.snd i j a b)⟩
lemma IPT.scale {X : M (A × I)} (x : IPT X) (c : ℝ) : IPT (c • X) :=
  ⟨fun i j a b => congrArg (c * ·) (x.fst i j a b),
    fun i j a b => congrArg (c * ·) (x.snd i j a b)⟩
lemma IPT.sum [Fintype W] {X : W → M (A × I)} (h : ∀ i, IPT (X i)) : IPT (∑ i, X i) := by
  constructor <;> intro i j a b <;> rw [Matrix.sum_apply, Matrix.sum_apply]
  · exact sum_congr rfl fun r _ => (h r).fst _ _ _ _
  · exact sum_congr rfl fun r _ => (h r).snd _ _ _ _

def sym (x y : Vec A) := vecMulVec x y + vecMulVec y x

lemma sym_entry (x y : Vec A) (a b : A) : sym x y a b = x a * y b + y a * x b := rfl
lemma sym_r {x y : Vec A} (hx : RV x) (hy : RV y) : RM (sym x y) :=
  fun i j => ((hx i).mul (hy j)).add ((hy i).mul (hx j))

def repair (t : ℝ) (x y u v : Vec A) :=
  sym u v + t • (proj x + proj y) + (1+t⁻¹) • (proj (u-x) + proj (v-y))

lemma repair_psd [Fintype A] {t : ℝ} (ht : 0 < t) (x y u v : Vec A) :
    (repair t x y u v - sym x y).PosSemidef := by
  have e : repair t x y u v - sym x y =
      t⁻¹ • (proj (t • x + (v-y)) + proj (t • y + (u-x))) + proj ((u-x)+(v-y)) := by
    ext i j
    simp only [repair, sym_entry, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      proj, vecMulVec_apply, star_trivial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact (((proj_psd _).add (proj_psd _)).smul (inv_nonneg.mpr ht.le)).add (proj_psd _)

variable [DecidableEq I]

def tag (x : Vec A) (i : I) := vt x (unitV i)
lemma tag_ipt (x : Vec A) (i : I) : IPT (proj (tag x i)) := by
  rw [tag, proj_vt]; exact (Sep.pure x (unitV i)).ipt
lemma tag_dif (x : Vec A) (i j : I) :
    tag x i - tag x j = vt x (unitV i - unitV j) := by
  funext p; simp [tag, vt, mul_sub]
lemma diff_ipt (x : Vec A) (i j : I) : IPT (proj (tag x i - tag x j)) := by
  rw [tag_dif, proj_vt]; exact (Sep.pure x _).ipt
lemma tag_sym (x y : Vec A) (i : I) : IPT (sym (tag x i) (tag y i)) := by
  constructor <;> intros <;> simp only [sym_entry, tag, vt] <;> ring

def tile (t : ℝ) (x y : Vec A) (i j l : I) :=
  repair t (tag x i) (tag y j) (tag x l) (tag y l)

lemma tile_ipt (t : ℝ) (x y : Vec A) (i j l : I) : IPT (tile t x y i j l) :=
  ((tag_sym x y l).add (((tag_ipt x i).add (tag_ipt y j)).scale t)).add
    (((diff_ipt x l i).add (diff_ipt y l j)).scale _)

lemma tile_r {t : ℝ} {x y : Vec A} (h : Rq t) (hx : RV x) (hy : RV y) (i j l : I) :
    RM (tile t x y i j l) := by
  have a (k : I) : RV (tag x k) := hx.vt (unitV_r k)
  have b (k : I) : RV (tag y k) := hy.vt (unitV_r k)
  exact ((sym_r (a l) (b l)).add (((a i).proj.add (b j).proj).smul h)).add
    ((((a l).sub (a i)).proj.add ((b l).sub (b j)).proj).smul (Rq.one.add h.inv))

variable [Fintype I]

lemma tile_total (t : ℝ) (x y : Vec A) (i j l : I) :
    total (tile t x y i j l) = sym x y + t • (proj x + proj y) := by
  ext a b
  simp only [total, Matrix.sum_apply, part_apply, tile, repair, sym_entry, Matrix.add_apply,
    Matrix.smul_apply, proj, vecMulVec_apply, star_trivial, tag, vt, Pi.sub_apply, smul_eq_mul]
  simp only [sub_mul, mul_sub, mul_add, add_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_assoc]
  simp [mul_assoc]

variable [Fintype A]

omit [Fintype I] in
lemma tag_kill (H : I → M A) (x : Vec A) (i : I) (h : en (H i) x = 0)
    (a : I) : en (H a) (fun b => tag x i (b,a)) = 0 := by
  by_cases e : a = i
  · subst a; simpa [tag, vt] using h
  · simp [tag, vt, e, en_dot, dotProduct, mulVec]

omit [Fintype I] in
lemma tile_kill (H : I → M A) (hp : ∀ i, (H i).PosSemidef)
    (t : ℝ) (x y : Vec A) (i j l : I) (hi : en (H i) x = 0) (hj : en (H j) y = 0)
    (hl : en (H l) x = 0) (hm : en (H l) y = 0)
    (a : I) : cost (H a) (part (tile t x y i j l) a a) = 0 := by
  let X (i : I) : Vec A := fun b => tag x i (b,a)
  let Y (j : I) : Vec A := fun b => tag y j (b,a)
  have e : part (tile t x y i j l) a a = repair t (X i) (Y j) (X l) (Y l) := rfl
  have hx : en (H a) (X i) = 0 := tag_kill H x i hi a
  have hy : en (H a) (Y j) = 0 := tag_kill H y j hj a
  have hu : en (H a) (X l) = 0 := tag_kill H x l hl a
  have hv : en (H a) (Y l) = 0 := tag_kill H y l hm a
  have sub (u v : Vec A) (h : en (H a) u = 0) (g : en (H a) v = 0) :
      en (H a) (u-v) = 0 := le_antisymm ((en_sub_le (hp a) _ _).trans (by simp [h,g])) (en_nn (hp a) _)
  rw [e]
  simp only [repair, sym, cost_add, cost_smul, cost_pair (hp a) hu, cost_pair (hp a) hv,
    ← en.eq_def, hx, hy, sub _ _ hu hx, sub _ _ hv hy, add_zero, mul_zero]
