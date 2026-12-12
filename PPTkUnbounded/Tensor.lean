module
public import PPTkUnbounded.Glue

/-! Tensor products indexed by an arbitrary finite set of groups. A product
of sums expands into a sum over functions. This proves the action on simple
tensors, including matrix units, and preserves the vanishing power. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A G I : Type} [Fintype G]

def box (X : G → M A) : M (G → A) := Matrix.of fun i j => ∏ g, X g (i g) (j g)
def tens (x : G → Vec A) : Vec (G → A) := fun i => ∏ g, x g (i g)

lemma proj_tens (x : G → Vec A) : proj (tens x) = box (fun g => proj (x g)) := by
  ext i j; simp [proj, vecMulVec_apply, tens, box, prod_mul_distrib]

lemma Rq.prod {x : G → ℝ} (h : ∀ i, Rq (x i)) : Rq (∏ i, x i) := by
  choose q hq using h
  exact ⟨∏ i, q i, by simp [hq]⟩

lemma schur_prod [Fintype I] (X : G → M I) (h : ∀ i, (X i).PosSemidef) :
    (Matrix.of fun a b => ∏ i, X i a b).PosSemidef := by
  classical
  induction (univ : Finset G) using Finset.induction_on with
  | empty =>
    have e : (Matrix.of fun a b => ∏ i ∈ (∅ : Finset G), X i a b) = proj (fun _ : I => 1) := by
      ext; simp [proj, vecMulVec_apply]
    rw [e]; exact proj_psd _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).hadamard ih

variable [Fintype A] [DecidableEq G] [DecidableEq A]

omit [DecidableEq A] in
lemma box_sum (X : G → A → A → ℝ) :
    (∑ i : G → A, ∑ j : G → A, ∏ g, X g (i g) (j g)) =
      ∏ g, ∑ a, ∑ b, X g a b := by
  rw [Fintype.prod_sum (κ := fun _ : G => A)]
  exact sum_congr rfl fun i _ => (Fintype.prod_sum (κ := fun _ : G => A) _).symm

omit [DecidableEq A] in
lemma cost_box (H X : G → M A) : cost (box H) (box X) = ∏ g, cost (H g) (X g) := by
  simp only [cost, trace, diag_apply, Matrix.mul_apply, box, of_apply, ← prod_mul_distrib]
  exact box_sum (fun g i j => X g i j * H g j i)

def parallel (G : Type) [Fintype G] [DecidableEq G] (P : MapR A A) : MapR (G → A) (G → A) :=
  act (Matrix.of fun i j => ∏ g : G, choi P (i.1 g,i.2 g) (j.1 g,j.2 g))

set_option maxHeartbeats 600000 in
lemma Good.parallel {P : MapR A A} (h : Good P) : Good (PPT.parallel G P) := by
  unfold Good PPT.parallel
  rw [choi_act]
  refine ⟨fun _ _ => Rq.prod fun _ => h.1 _ _, ?_, ?_⟩
  · let f (g : G) (i : (G → A) × (G → A)) := (i.1 g,i.2 g)
    exact schur_prod (fun g : G => (choi P).submatrix (f g) (f g)) (fun g => h.2.1.submatrix (f g))
  · constructor
    · exact fun _ _ _ _ => prod_congr rfl fun _ _ => h.2.2.fst _ _ _ _
    · exact fun _ _ _ _ => prod_congr rfl fun _ _ => h.2.2.snd _ _ _ _

lemma parallel_apply (P : MapR A A) (X : G → M A) :
    parallel G P (box X) = box (fun g => P (X g)) := by
  ext i j
  conv_rhs => rw [← act_choi P]
  simp only [parallel, act_apply, box, of_apply, ← prod_mul_distrib]
  exact box_sum (fun g a b => X g a b * choi P (a,i g) (b,j g))

lemma parallel_pow (P : MapR A A) (n : ℕ) (X : G → M A) :
    (parallel G P ^ n) (box X) = box (fun g => (P^n) (X g)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' P, mul_apply_eq_comp, ih, parallel_apply]
    rfl

omit [DecidableEq G] [Fintype A] in
lemma box_single (i j : G → A) :
    box (fun g => Matrix.single (i g) (j g) (1:ℝ)) = Matrix.single i j 1 := by
  classical
  ext a b
  rw [Matrix.single_apply]
  split
  · rename_i h; obtain ⟨rfl,rfl⟩ := h; simp [box]
  · rename_i h
    have e : ∃ g, ¬ (i g = a g ∧ j g = b g) := by
      by_contra! e
      exact h ⟨funext fun g => (e g).1,funext fun g => (e g).2⟩
    obtain ⟨g,hg⟩ := e
    exact prod_eq_zero (mem_univ g) (by simp [hg])

lemma parallel_nil [Nonempty G] {P : MapR A A} {n : ℕ} (h : P^n = 0) : parallel G P ^ n = 0 := by
  rw [← act_choi (parallel G P ^ n), ← act_choi (0 : MapR (G → A) (G → A))]
  congr 1
  ext ⟨i,a⟩ ⟨j,b⟩
  change (parallel G P ^ n) (Matrix.single i j 1) a b = 0
  rw [← box_single, parallel_pow, h]
  simp [box]
