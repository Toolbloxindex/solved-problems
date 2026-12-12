module
public import PPTkUnbounded.Cycle

/-! A rational IPT witness with negative pairing passes to any larger channel
with the detected corner. Use this at the starting sector of the cycle,
then transport the resulting channel along an equivalence of finite types. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [DecidableEq A] in
lemma RM.sum {I : Type} [Fintype I] {X : I → M A} (h : ∀ i, RM (X i)) : RM (∑ i, X i) := by
  intro i j
  rw [Matrix.sum_apply]
  exact Rq.sum fun a => h a i j

lemma Good.power_rat {P : MapR A A} (h : Good P) (n : ℕ) : RM (choi (P^n)) := by
  have aux (X : M A) (q : RM X) : RM ((P^n) X) := by
    induction n with
    | zero => exact q
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact h.rat ih
  rintro ⟨i,a⟩ ⟨j,b⟩
  apply aux (Matrix.single i j 1) _ a b
  intro u v
  rw [Matrix.single_apply]
  split
  · exact .one
  · exact .zero

def Detected (P : MapR A A) :=
  ∃ W : Big A ℝ, RM W ∧ IPT W ∧ Block W ∧ trace (W * choi P) < 0

omit [DecidableEq A] in
lemma Block.pad {W : Big A ℝ} (h : Block W) (f : A → B) :
    Block (PPT.pad (Prod.map f f) W) := by
  intro u v
  rw [pad_trace_cut]
  exact h (u ∘ f) (v ∘ f)

omit [Fintype B] in
lemma pad_single (f : A → B) (i j : A) :
    pad f (Matrix.single i j 1) = Matrix.single (f i) (f j) 1 := by
  ext a b
  simp [pad_apply, Matrix.mul_apply, inc, Matrix.single_apply, ite_and]
  rw [sum_eq_single j]
  · split_ifs <;> simp_all
  · intro l _ hl; simp [Ne.symm hl]
  · simp

lemma Detected.lift {P : MapR A A} {Q : MapR B B} (h : Detected P)
    (f : A → B) (e : ∀ X, cut f (Q (pad f X)) = P X) : Detected Q := by
  obtain ⟨W,r,t,p,n⟩ := h
  refine ⟨pad (Prod.map f f) W, r.pad _, t.pad _ _, p.pad _, ?_⟩
  have g : cut (Prod.map f f) (choi Q) = choi P := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change cut f (Q (Matrix.single (f i) (f j) 1)) a b = _
    rw [← pad_single, e]; rfl
  rwa [pad_trace_cut, g]

lemma Detected.scale {P : MapR A A} {c : ℝ} (h : Detected P) (hc : 0 < c) :
    Detected (c • P) := by
  obtain ⟨W,r,t,p,n⟩ := h
  refine ⟨W,r,t,p,?_⟩
  change trace (W * (c • choi P)) < 0
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc n

lemma Detected.normal {P : MapR A A} (h : Detected P) (q : RM (choi P)) :
    ∃ W : Big A ℝ, RM W ∧ IPT W ∧ Block W ∧ trace (W * choi P) = -1 := by
  obtain ⟨W,r,t,p,n⟩ := h
  let c := -(trace (W * choi P))⁻¹
  have hc : 0 < c := neg_pos.mpr (inv_lt_zero.mpr n)
  have rc : Rq c := by simpa [c] using Rq.zero.sub ((r.mul q).tr.inv)
  refine ⟨c • W,r.smul rc, ⟨fun i j a b => congrArg (c * ·) (t.fst i j a b),
    fun i j a b => congrArg (c * ·) (t.snd i j a b)⟩, ?_, ?_⟩
  · intro x y
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
    exact mul_nonneg hc.le (p x y)
  · rw [Matrix.smul_mul, trace_smul, smul_eq_mul, show c = -(trace (W * choi P))⁻¹ from rfl, neg_mul,
      inv_mul_cancel₀ n.ne]

structure Balanced (P : MapR A A) (k : ℕ) : Prop where
  good : Good P
  unital : P 1 = 1
  tp : ∀ X, trace (P X) = trace X
  wit : Detected (P^k)
  eb : EB (P^(k+1))

lemma complete_cycle [Nonempty A] {k : ℕ} {P : MapR A A} (hp : Good P) (nil : P^(k+1) = 0)
    (neg : Detected (P^k)) : ∃ T : MapR (Fin (k+1) × A) (Fin (k+1) × A), Balanced T k := by
  obtain ⟨c,G,hc,q,g,s,u,t⟩ := complement hp
  let σ := finRotate (k+1)
  let T := route (Equiv.refl (Fin (k+1))) P + route σ G
  have h : Good T := (hp.route _).add (g.route _)
  have he : EB (T^(k+1)) :=
    nil_add_eb (hp.route _).2.1 (s.route _) h.cp (route_nil (Nat.succ_pos k) nil)
  refine ⟨c⁻¹ • T, h.scale q.inv (inv_pos.mpr hc).le, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.smul_apply, show T 1 = _ from cycle_unital u σ, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  · intro X
    rw [LinearMap.smul_apply, trace_smul, smul_eq_mul, show trace (T X) = _ from cycle_tp t σ X,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · rw [smul_pow]
    exact (neg.lift (Prod.mk 0) (cycle_return k P G)).scale (pow_pos (inv_pos.mpr hc) _)
  · rw [smul_pow]
    exact Sep.scale (pow_pos (inv_pos.mpr hc) _).le he


omit [Fintype B] [DecidableEq A] in
lemma pad_equiv (e : A ≃ B) (X : M A) : pad e X = cut e.symm X := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [cut_apply, e.symm_apply_apply, e.symm_apply_apply]
  exact congrArg (fun Z : M A => Z i j) (cut_pad e.injective X)

omit [Fintype A] [Fintype B] in
lemma cut_eq_one (e : A ≃ B) : cut e (1 : M B) = 1 := by
  ext i j
  simp [Matrix.one_apply]

lemma Balanced.transport {k : ℕ} {P : MapR A A} (h : Balanced P k) (e : A ≃ B) :
    Balanced (corner e e P) k := by
  have inv (X : M B) : pad e (cut e X) = X := by
    rw [pad_equiv]; ext i j; simp
  have p (n : ℕ) : corner e e P ^ n = corner e e (P^n) := by
    induction n with
    | zero => exact LinearMap.ext inv |>.symm
    | succ n ih =>
      rw [pow_succ', ih, pow_succ' P]
      apply LinearMap.ext
      intro X
      simp only [corner, mul_apply_eq_comp, LinearMap.comp_apply, cut_pad e.injective]
  refine ⟨h.good.corner _ _, ?_, ?_, ?_, ?_⟩
  · simp only [corner, LinearMap.comp_apply, cut_eq_one, h.unital, pad_equiv]
  · intro X
    simp only [corner, LinearMap.comp_apply, trace_pad e.injective, h.tp]
    exact (trace_pad e.injective (cut e X)).symm.trans (congrArg trace (inv X))
  · rw [p]
    apply h.wit.lift e
    intro X
    simp only [corner, LinearMap.comp_apply, cut_pad e.injective]
  · rw [p, EB, choi_corner]
    exact Sep.pad h.eb e e
