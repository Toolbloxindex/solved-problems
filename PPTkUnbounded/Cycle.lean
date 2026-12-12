module
public import PPTkUnbounded.Defects
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Cyclic completion. On each diagonal sector F stays in place and G advances
one step. No path containing an advance can return to its starting sector
in k steps on the cycle of length k+1. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

def route (σ : J ≃ J) (P : MapR A A) : MapR (J × A) (J × A) :=
  ∑ i, corner (Prod.mk i) (Prod.mk (σ i)) P

lemma Good.route {P : MapR A A} (h : Good P) (σ : J ≃ J) : Good (PPT.route σ P) :=
  Good.sum fun _ => h.corner _ _

lemma EB.route {P : MapR A A} (h : EB P) (σ : J ≃ J) : EB (PPT.route σ P) := by
  apply EB.sum
  intro i
  rw [EB, choi_corner]
  exact Sep.pad h _ _

lemma route_apply (σ : J ≃ J) (P : MapR A A) (X : M (J × A)) (i j : J) (a b : A) :
    route σ P X (i,a) (j,b) =
      if i = j then P (cut (Prod.mk (σ.symm i)) X) a b else 0 := by
  simp only [route, LinearMap.sum_apply, Matrix.sum_apply, corner, LinearMap.comp_apply, pad_entry,
    Prod.mk.injEq, ite_and]
  by_cases e : i = j
  · subst j; simp [← Equiv.symm_apply_eq σ]
  · have ee : ∀ s, i = σ s → j ≠ σ s := fun s h h' => e (h.trans h'.symm)
    simp [e]
    apply sum_eq_zero
    intro x _
    split
    · rename_i h; rw [ite_eq_right (ee x h)]
    · rfl

lemma cut_route (σ : J ≃ J) (P : MapR A A) (X : M (J × A)) (i : J) :
    cut (Prod.mk i) (route σ P X) = P (cut (Prod.mk (σ.symm i)) X) := by
  ext a b
  simp [route_apply]

lemma trace_route (σ : J ≃ J) (P : MapR A A) (X : M (J × A)) :
    trace (route σ P X) = ∑ i : J, trace (P (cut (Prod.mk i) X)) := by
  rw [trace, Fintype.sum_prod_type]
  simp only [diag_apply, route_apply, ↓reduceIte]
  exact Equiv.sum_comp σ.symm (fun i => trace (P (cut (Prod.mk i) X)))

lemma cycle_unital {c : ℝ} {F G : MapR A A} (h : (F+G) 1 = c • (1 : M A))
    (σ : J ≃ J) : (route (Equiv.refl J) F + route σ G) 1 = c • (1 : M (J × A)) := by
  have he (i : J) : cut (Prod.mk i) (1 : M (J × A)) = 1 := by
    ext a b; simp [Matrix.one_apply]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [LinearMap.add_apply, Matrix.add_apply, route_apply, he]
  split
  · subst j
    have e := congrArg (fun X : M A => X a b) h
    simpa [Matrix.one_apply] using e
  · rename_i hne
    simp [hne]

lemma cycle_tp {c : ℝ} {F G : MapR A A} (h : ∀ X, trace ((F+G) X) = c * trace X)
    (σ : J ≃ J) (X : M (J × A)) :
    trace ((route (Equiv.refl J) F + route σ G) X) = c * trace X := by
  rw [LinearMap.add_apply, trace_add, trace_route, trace_route, ← sum_add_distrib]
  simp only [LinearMap.add_apply, trace_add] at h
  simp only [h, ← mul_sum]
  simp [trace, Fintype.sum_prod_type]

lemma route_nil {n : ℕ} (hn : 0 < n) {F : MapR A A} (h : F^n = 0) :
    (route (Equiv.refl J) F)^n = 0 := by
  have aux (m : ℕ) (X : M (J × A)) (i : J) :
      cut (Prod.mk i) ((route (Equiv.refl J) F ^ m) X) = (F^m) (cut (Prod.mk i) X) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', pow_succ' F, mul_apply_eq_comp, mul_apply_eq_comp,
        cut_route, Equiv.refl_symm, Equiv.refl_apply, ih]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ'] at h ⊢
  apply LinearMap.ext
  intro X
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [mul_apply_eq_comp, route_apply, aux, ← mul_apply_eq_comp F (F ^ m), h]
  simp

lemma cycle_return (k : ℕ) (F G : MapR A A) (X : M A) :
    let T := route (Equiv.refl (Fin (k+1))) F + route (finRotate (k+1)) G
    cut (Prod.mk 0) ((T ^ k) (pad (Prod.mk 0) X)) = (F ^ k) X := by
  intro T
  have aux (m : ℕ) (hm : m ≤ k) (i : Fin (k+1)) (hi : i = 0 ∨ m < i.val) :
      cut (Prod.mk i) ((T ^ m) (pad (Prod.mk 0) X)) = if i = 0 then (F ^ m) X else 0 := by
    induction m generalizing i with
    | zero =>
      split
      · subst i
        exact cut_pad (fun _ _ h => (Prod.mk.inj h).2) X
      · rename_i hi'
        exact cut_pad_zero (fun _ _ e => hi' (Prod.mk.inj e).1) _
    | succ m ih =>
      let j := (finRotate (k+1)).symm i
      have hj : m < j.val := by
        rcases hi with rfl | hi
        · have e : j = Fin.last k := (Equiv.symm_apply_eq _).mpr finRotate_last.symm
          rw [e, Fin.val_last]; omega
        · have ne : i ≠ 0 := by intro e; subst i; simp at hi
          unfold j
          rw [coe_finRotate_symm_of_ne_zero ne]; omega
      have hj' : j ≠ 0 := fun e => by rw [e, Fin.val_zero] at hj; omega
      rw [pow_succ', mul_apply_eq_comp]
      unfold T at *
      rw [LinearMap.add_apply, map_add, cut_route, cut_route, Equiv.refl_symm, Equiv.refl_apply,
        ih (by omega) i (hi.imp_right fun h => by omega), ih (by omega) j (.inr hj),
        ite_eq_right hj', map_zero, add_zero, pow_succ' F, mul_apply_eq_comp]
      split <;> simp
  simpa using aux k le_rfl 0 (.inl rfl)
