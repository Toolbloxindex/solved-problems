module

public import PPT2Dim10.Base

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {K : Type} [instK : RCLike K]

def prodVec (u v : D → K) : Cell → K := fun p => u p.1 * v p.2
def proj {ι : Type} (x : ι → K) := vecMulVec x (star x)
def atom (u v : D → K) := kroneckerMap (fun x y => x * y) (proj u) (proj v)

lemma atom_eq (u v : D → K) : atom u v = proj (prodVec u v) := by
  ext i j
  simp [atom, proj, vecMulVec_apply, prodVec, mul_assoc, mul_comm, mul_left_comm]

/-- The cone of finite sums of nonnegatively weighted product projectors. -/
inductive Sep : Big K → Prop where
  | zero : Sep 0
  | pure (u v : D → K) : Sep (atom u v)
  | add {A B} : Sep A → Sep B → Sep (A+B)
  | scale {c : ℝ} {A} : 0 ≤ c → Sep A → Sep (c • A)

theorem Sep.sum {ι : Type} (s : Finset ι) (f : ι → Big K) (h : ∀ i ∈ s, Sep (f i)) :
    Sep (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Sep.finite {M : Big K} (h : Sep M) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (u v : ι → D → K),
      (∀ i, 0 ≤ c i) ∧ M = ∑ i, c i • atom (u i) (v i) := by
  classical
  induction h with
  | zero => exact ⟨Empty, inferInstance, 0, 0, 0, by simp, by simp⟩
  | pure u v => exact ⟨Unit, inferInstance, fun _ => 1, fun _ => u, fun _ => v, by simp, by simp⟩
  | @scale c M hc _ ih =>
    obtain ⟨ι, _, d, u, v, hd, rfl⟩ := ih
    exact ⟨ι, inferInstance, fun i => c * d i, u, v, fun i => mul_nonneg hc (hd i),
      by simp [Finset.smul_sum, mul_smul]⟩
  | add _ _ h g =>
    obtain ⟨ι, _, c, u, v, hc, rfl⟩ := h
    obtain ⟨κ, _, d, x, y, hd, rfl⟩ := g
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim u x, Sum.elim v y, ?_, ?_⟩
    · rintro (i|i)
      · exact hc i
      · exact hd i
    · simp [Fintype.sum_sum_type]

theorem proj_decomp {A : Mat K} (ha : A.PosSemidef) :
    ∃ v : D → D → K, A = ∑ i, proj (v i) := by
  obtain ⟨m, hm⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  refine ⟨fun i j => star (m i j), ?_⟩
  rw [hm]
  ext i j
  simp [star_eq_conjTranspose, Matrix.mul_apply, Matrix.sum_apply, proj, vecMulVec_apply]

theorem sep_kron {X Y : Mat K} (hx : X.PosSemidef) (hy : Y.PosSemidef) : Sep (X ⊗ₖ Y) := by
  obtain ⟨x, rfl⟩ := proj_decomp hx
  obtain ⟨y, rfl⟩ := proj_decomp hy
  convert Sep.sum univ (fun i => ∑ j, atom (x i) (y j))
    (fun i _ => Sep.sum univ _ (fun j _ => .pure _ _)) using 1
  ext i j
  simp [atom, Matrix.sum_apply, sum_mul, mul_sum]
  rw [sum_comm]

def pt₁ (C : Big K) : Big K := Matrix.of fun u v => C (v.1,u.2) (u.1,v.2)
def pt₂ (C : Big K) : Big K := Matrix.of fun u v => C (u.1,v.2) (v.1,u.2)

structure IPT (C : Big K) : Prop where
  fst : ∀ i j a b, C (i,a) (j,b) = C (j,a) (i,b)
  snd : ∀ i j a b, C (i,a) (j,b) = C (i,b) (j,a)

omit [RCLike K] in
theorem IPT.eq {C : Big K} (h : IPT C) : pt₁ C = C ∧ pt₂ C = C := by
  constructor
  · ext ⟨i,a⟩ ⟨j,b⟩
    exact h.fst j i a b
  · ext ⟨i,a⟩ ⟨j,b⟩
    exact h.snd i j b a

omit [RCLike K] in
theorem IPT.symm {C : Big K} (h : IPT C) : Cᵀ = C := by
  ext ⟨i,a⟩ ⟨j,b⟩
  exact (h.fst j i b a).trans (h.snd i j b a)

theorem IPT.scale {C : Big K} (h : IPT C) (c : K) : IPT (c • C) :=
  ⟨fun i j a b => congrArg (c * ·) (h.fst i j a b),
    fun i j a b => congrArg (c * ·) (h.snd i j a b)⟩

theorem IPT.sub {C E : Big K} (h : IPT C) (g : IPT E) : IPT (C-E) :=
  ⟨fun i j a b => congrArg₂ (· - ·) (h.fst i j a b) (g.fst i j a b),
   fun i j a b => congrArg₂ (· - ·) (h.snd i j a b) (g.snd i j a b)⟩

theorem Sep.ipt {M : Big ℝ} (h : Sep M) : IPT M := by
  induction h with
  | zero => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | pure x y =>
    constructor <;> intros <;> simp [atom, proj, vecMulVec_apply, mul_comm]
  | add _ _ h g =>
    exact ⟨fun i j a b => congrArg₂ (· + ·) (h.fst i j a b) (g.fst i j a b),
      fun i j a b => congrArg₂ (· + ·) (h.snd i j a b) (g.snd i j a b)⟩
  | scale _ _ ih => exact ih.scale _

def localMap (X Y : Mat ℝ) (C : Big ℝ) := (X ⊗ₖ Y) * C * (X ⊗ₖ Y)ᵀ

lemma proj_local (X : Mat ℝ) (x : D → ℝ) :
    X * proj x * Xᵀ = proj (X *ᵥ x) := by
  simp [proj, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem Sep.localMap {M : Big ℝ} (h : Sep M) (X Y : Mat ℝ) : Sep (QCh.localMap X Y M) := by
  induction h with
  | zero => simpa [QCh.localMap] using (Sep.zero (K := ℝ))
  | pure x y =>
    have t : (X ⊗ₖ Y)ᵀ = Xᵀ ⊗ₖ Yᵀ := rfl
    rw [QCh.localMap, t, atom, ← mul_kronecker_mul, ← mul_kronecker_mul, proj_local, proj_local]
    exact .pure _ _
  | add _ _ ih jh =>
    rw [QCh.localMap, mul_add, add_mul]
    exact .add ih jh
  | scale h _ ih =>
    rw [QCh.localMap, Matrix.mul_smul, Matrix.smul_mul]
    exact .scale h ih

end
end QCh
