module
public import PPTkUnbounded.Complex

/-! Rational entries, positive IPT Choi matrices and parallel composition. Maps in
the construction may have arbitrary finite input and output types. Normalization
is imposed in the cyclic completion. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A B C D : Type}

def Rq (x : ℝ) := ∃ q : ℚ, (q : ℝ) = x
def RM (X : Matrix A B ℝ) := ∀ i j, Rq (X i j)
lemma Rq.cast (q : ℚ) : Rq q := ⟨q,rfl⟩
lemma Rq.zero : Rq 0 := ⟨0, by simp⟩
lemma Rq.one : Rq 1 := ⟨1, by simp⟩
lemma Rq.nat (n : ℕ) : Rq n := ⟨n, by simp⟩
lemma Rq.add {x y : ℝ} (h : Rq x) (g : Rq y) : Rq (x+y) := by
  obtain ⟨q,rfl⟩ := h; obtain ⟨p,rfl⟩ := g; exact ⟨q+p, by simp⟩
lemma Rq.sub {x y : ℝ} (h : Rq x) (g : Rq y) : Rq (x-y) := by
  obtain ⟨q,rfl⟩ := h; obtain ⟨p,rfl⟩ := g; exact ⟨q-p, by simp⟩
lemma Rq.mul {x y : ℝ} (h : Rq x) (g : Rq y) : Rq (x*y) := by
  obtain ⟨q,rfl⟩ := h; obtain ⟨p,rfl⟩ := g; exact ⟨q*p, by simp⟩
lemma Rq.inv {x : ℝ} (h : Rq x) : Rq x⁻¹ := by
  obtain ⟨q,rfl⟩ := h; exact ⟨q⁻¹, by simp⟩
lemma Rq.sum {f : A → ℝ} [Fintype A] (h : ∀ i, Rq (f i)) : Rq (∑ i, f i) := by
  choose q hq using h
  exact ⟨∑ i, q i, by simp [hq]⟩
lemma RM.zero : RM (0 : Matrix A B ℝ) := fun _ _ => .zero
lemma RM.one [DecidableEq A] : RM (1 : M A) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact .one
  · exact .zero
lemma RM.add {X Y : Matrix A B ℝ} (h : RM X) (g : RM Y) : RM (X+Y) :=
  fun i j => (h i j).add (g i j)
lemma RM.sub {X Y : Matrix A B ℝ} (h : RM X) (g : RM Y) : RM (X-Y) :=
  fun i j => (h i j).sub (g i j)
lemma RM.smul {c : ℝ} {X : Matrix A B ℝ} (h : RM X) (g : Rq c) : RM (c • X) :=
  fun i j => g.mul (h i j)
lemma RM.kron {X : M A} {Y : M B} (h : RM X) (g : RM Y) : RM (X ⊗ₖ Y) :=
  fun i j => (h i.1 j.1).mul (g i.2 j.2)
lemma RM.tr [Fintype A] {X : M A} (h : RM X) : Rq X.trace := Rq.sum fun i => h i i
lemma RM.mul [Fintype B] {X : Matrix A B ℝ} {Y : Matrix B C ℝ}
    (h : RM X) (g : RM Y) : RM (X*Y) := fun i j => Rq.sum fun k => (h i k).mul (g k j)
lemma RM.trans {X : Matrix A B ℝ} (h : RM X) : RM Xᵀ := fun i j => h j i

def Good [DecidableEq A] (P : MapR A B) :=
  RM (choi P) ∧ (choi P).PosSemidef ∧ IPT (choi P)

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

omit [DecidableEq B] in
lemma Good.cp {P : MapR A B} (h : Good P) : CompletelyPositive P :=
  cp_of_choi _ h.2.1

omit [Fintype B] [DecidableEq B] in
lemma Good.rat {P : MapR A B} (h : Good P) {X : M A} (g : RM X) : RM (P X) := by
  intro i j
  rw [← act_choi P, act_apply]
  exact Rq.sum fun a => Rq.sum fun b => (g a b).mul (h.1 _ _)

omit [Fintype A] [Fintype B] [DecidableEq B] in
lemma Good.add {P Q : MapR A B} (h : Good P) (g : Good Q) : Good (P+Q) :=
  ⟨h.1.add g.1, h.2.1.add g.2.1,
   fun i j a b => congrArg₂ (· + ·) (h.2.2.fst i j a b) (g.2.2.fst i j a b),
   fun i j a b => congrArg₂ (· + ·) (h.2.2.snd i j a b) (g.2.2.snd i j a b)⟩

omit [Fintype A] [Fintype B] [DecidableEq B] in
lemma Good.scale {P : MapR A B} {c : ℝ} (h : Good P) (g : Rq c) (p : 0 ≤ c) :
    Good (c • P) :=
  ⟨h.1.smul g, h.2.1.smul p,
   fun i j a b => congrArg (c * ·) (h.2.2.fst i j a b),
   fun i j a b => congrArg (c * ·) (h.2.2.snd i j a b)⟩

omit [Fintype A] [Fintype B] [DecidableEq B] in
lemma Good.zero : Good (0 : MapR A B) :=
  ⟨.zero, .zero, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

omit [Fintype A] [Fintype B] [DecidableEq B] in
lemma Good.sum {ι : Type} [Fintype ι] {P : ι → MapR A B} (h : ∀ i, Good (P i)) :
    Good (∑ i, P i) := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

def par (P : MapR A B) (Q : MapR C D) : MapR (A × C) (B × D) :=
  act ((choi P ⊗ₖ choi Q).submatrix
    (fun p : (A × C) × B × D => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
    (fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))))

omit [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] in
lemma Good.par {P : MapR A B} {Q : MapR C D} (h : Good P) (g : Good Q) :
    Good (PPT.par P Q) := by
  unfold Good PPT.par
  rw [choi_act]
  refine ⟨fun _ _ => (h.1 _ _).mul (g.1 _ _), (h.2.1.kronecker g.2.1).submatrix _, ?_⟩
  constructor
  · exact fun i j a b => congrArg₂ (· * ·) (h.2.2.fst _ _ _ _) (g.2.2.fst _ _ _ _)
  · exact fun i j a b => congrArg₂ (· * ·) (h.2.2.snd _ _ _ _) (g.2.2.snd _ _ _ _)

omit [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] in
lemma par_apply (P : MapR A B) (Q : MapR C D) (X : M A) (Y : M C) :
    par P Q (X ⊗ₖ Y) = P X ⊗ₖ Q Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  conv_rhs => rw [← act_choi P, ← act_choi Q]
  simp only [par, act_apply, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply,
    sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype B] [DecidableEq B] in
lemma ext_kron {P Q : MapR (A × C) B}
    (h : ∀ X Y, P (X ⊗ₖ Y) = Q (X ⊗ₖ Y)) : P = Q := by
  rw [← act_choi P, ← act_choi Q]
  congr 1
  ext ⟨⟨i,a⟩,s⟩ ⟨⟨j,b⟩,t⟩
  have he : Matrix.single (i,a) (j,b) (1:ℝ) =
      Matrix.single i j (1:ℝ) ⊗ₖ Matrix.single a b (1:ℝ) := by
    ext ⟨k,c⟩ ⟨l,d⟩
    simp [Matrix.single_apply, Prod.mk.injEq, ite_and]
    split_ifs <;> simp_all
  simp only [choi, of_apply, he, h]

lemma par_pow (P : MapR A A) (Q : MapR B B) (n : ℕ) (X : M A) (Y : M B) :
    (par P Q ^ n) (X ⊗ₖ Y) = (P ^ n) X ⊗ₖ (Q ^ n) Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' P, pow_succ' Q, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, ih, par_apply]
