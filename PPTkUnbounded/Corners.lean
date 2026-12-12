module
public import PPTkUnbounded.Calculus

/-! Restriction and extension by zero along coordinate injections. The trace
pairing makes these operations adjoint. This lets a witness on a single corner
detect an iterate of a channel on the whole space. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A B C D : Type}

def cut (f : A → B) : MapR B A where
  toFun X := X.submatrix f f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma cut_apply (f : A → B) (X : M B) (i j : A) : cut f X i j = X (f i) (f j) := rfl

lemma cut_psd (f : A → B) {X : M B} (h : X.PosSemidef) :
    (cut f X).PosSemidef := h.submatrix f

variable [Fintype A] [DecidableEq B]

def inc (f : A → B) : Matrix B A ℝ := Matrix.of fun b a => if b = f a then 1 else 0
def pad (f : A → B) : MapR A B where
  toFun X := inc f * X * (inc f)ᵀ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp

lemma pad_apply (f : A → B) (X : M A) : pad f X = inc f * X * (inc f)ᵀ := rfl

lemma pad_entry (f : A → B) (X : M A) (b c : B) :
    pad f X b c = ∑ i, ∑ j, if b = f i ∧ c = f j then X i j else 0 := by
  simp only [pad_apply, Matrix.mul_apply, inc, of_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp_all

lemma pad_psd [Fintype B] (f : A → B) {X : M A} (h : X.PosSemidef) :
    (pad f X).PosSemidef := by
  simpa only [pad_apply, conjTranspose_eq_transpose_of_trivial] using
    h.mul_mul_conjTranspose_same (inc f)

lemma RM.pad (f : A → B) {X : M A} (h : RM X) : RM (PPT.pad f X) := by
  have g : RM (inc f) := by
    intro i j
    simp only [inc, of_apply]
    split
    · exact .one
    · exact .zero
  exact (g.mul h).mul g.trans

lemma cut_pad {f : A → B} (hf : Function.Injective f) (X : M A) : cut f (pad f X) = X := by
  classical
  ext i j
  change pad f X (f i) (f j) = _
  simp [pad_entry, hf.eq_iff, ite_and]

lemma cut_pad_zero {E : Type} {f : A → B} {g : E → B}
    (h : ∀ i j, g i ≠ f j) (X : M A) : cut g (pad f X) = 0 := by
  ext i j
  change pad f X (g i) (g j) = _
  simp [pad_entry, h]

lemma trace_pad [Fintype B] {f : A → B} (hf : Function.Injective f) (X : M A) :
    trace (pad f X) = trace X := by
  classical
  have e : (inc f)ᵀ * inc f = 1 := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, inc, of_apply, Matrix.one_apply]
    simp [hf.eq_iff, eq_comm]
  rw [pad_apply, trace_mul_cycle, e, one_mul]

lemma pad_trace_cut [Fintype B] (f : A → B) (X : M A) (Y : M B) :
    trace (pad f X * Y) = trace (X * cut f Y) := by
  have e : (inc f)ᵀ * Y * inc f = cut f Y := by
    ext i j
    simp [inc, Matrix.mul_apply]
  rw [pad_apply, Matrix.mul_assoc, trace_mul_cycle, e, trace_mul_comm]

variable [Fintype C] [DecidableEq D]

lemma pad_kron (f : A → B) (g : C → D) (X : M A) (Y : M C) :
    pad (Prod.map f g) (X ⊗ₖ Y) = pad f X ⊗ₖ pad g Y := by
  have e : inc (Prod.map f g) = inc f ⊗ₖ inc g := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp [inc, ite_and]; split_ifs <;> rfl
  rw [pad_apply, e, pad_apply, pad_apply, ← mul_kronecker_mul, show (inc f ⊗ₖ inc g)ᵀ = (inc f)ᵀ ⊗ₖ (inc g)ᵀ from rfl, ← mul_kronecker_mul]

lemma Sep.pad [Fintype B] [Fintype D] {X : M (A × C)} (s : Sep X) (f : A → B) (g : C → D) :
    Sep (PPT.pad (Prod.map f g) X) := by
  classical
  induction s with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact .add h k
  | scale hc _ h => rw [map_smul]; exact .scale hc h
  | pure x y =>
    rw [atom, pad_kron]
    exact sep_kron (pad_psd _ (posSemidef_vecMulVec_self_star _))
      (pad_psd _ (posSemidef_vecMulVec_self_star _))

lemma IPT.pad {X : M (A × C)} (s : IPT X) (f : A → B) (g : C → D) :
    IPT (PPT.pad (Prod.map f g) X) := by
  constructor <;> intro i j a b <;>
    simp only [pad_entry, Fintype.sum_prod_type, Prod.ext_iff, Prod.map_fst, Prod.map_snd]
  · have swap (F : A → C → A → C → ℝ) :
        ∑ u, ∑ v, ∑ w, ∑ z, F u v w z = ∑ w, ∑ v, ∑ u, ∑ z, F u v w z := by
      conv_lhs => arg 2; ext; rw [sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [swap]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by rw [s.fst]; simp only [and_assoc, and_left_comm]
  · refine sum_congr rfl fun _ _ => ?_
    have swap (F : C → A → C → ℝ) :
        ∑ v, ∑ w, ∑ z, F v w z = ∑ z, ∑ w, ∑ v, F v w z := by
      conv_lhs => arg 2; ext; rw [sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [swap]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by rw [s.snd]; simp only [and_assoc, and_left_comm, and_comm]

variable [DecidableEq A] [Fintype B] [DecidableEq C] [Fintype D]

def corner (f : A → B) (g : C → D) (P : MapR A C) : MapR B D :=
  (pad g).comp (P.comp (cut f))

omit [Fintype B] [DecidableEq C] [Fintype D] in
lemma choi_corner (f : A → B) (g : C → D) (P : MapR A C) :
    choi (corner f g P) = pad (Prod.map f g) (choi P) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change pad g (P (cut f (Matrix.single i j 1))) a b = _
  rw [pad_entry, pad_entry, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; arg 2; ext; rw [← act_choi P, act_apply]
  simp only [Fintype.sum_prod_type, Prod.ext_iff, Prod.map_fst, Prod.map_snd, cut_apply, Matrix.single_apply, ite_mul, one_mul,
    zero_mul]
  have distr (p : Prop) [Decidable p] (F : A → ℝ) :
      (if p then ∑ i, F i else 0) = ∑ i, if p then F i else 0 := by split <;> simp_all
  simp only [distr]
  have swap (F : C → C → A → A → ℝ) :
      ∑ a, ∑ b, ∑ i, ∑ j, F a b i j = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j := by
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
  rw [swap]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by simp only [ite_and, eq_comm]; split_ifs <;> simp_all

omit [DecidableEq C] in
lemma Good.corner {P : MapR A C} (h : Good P) (f : A → B) (g : C → D) :
    Good (PPT.corner f g P) := by
  unfold Good
  rw [choi_corner]
  exact ⟨h.1.pad _, pad_psd _ h.2.1, h.2.2.pad _ _⟩
