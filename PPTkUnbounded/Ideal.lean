module
public import PPTkUnbounded.Corners

/-! Closure of entanglement breaking maps under sums and composition. In
particular, adding an entanglement breaking map to a nilpotent CP map makes
the sum entanglement breaking by the time the nilpotent term vanishes. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A B C : Type}

def flipM (X : M (A × B)) : M (B × A) := X.submatrix Prod.swap Prod.swap

lemma Sep.flip {X : M (A × B)} (s : Sep X) : Sep (flipM X) := by
  induction s with
  | zero => exact .zero
  | pure x y =>
    have e : flipM (atom x y) = atom y x := by ext; simp [flipM, atom, mul_comm]
    rw [e]; exact .pure _ _
  | add _ _ h g => exact .add h g
  | scale h _ g => exact .scale h g

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

def dual (P : MapR A B) := act (flipM (choi P))

omit [Fintype A] in
lemma choi_dual (P : MapR A B) : choi (dual P) = flipM (choi P) := choi_act _

lemma dual_cp {P : MapR A B} (h : (choi P).PosSemidef) : CompletelyPositive (dual P) := by
  apply cp_of_choi
  rw [choi_dual]
  exact h.submatrix _

omit [Fintype A] [DecidableEq C] [Fintype C] in
lemma choi_comp (P : MapR A B) (Q : MapR B C) (i j : A) (a b : C) :
    choi (Q.comp P) (i,a) (j,b) = ∑ s, ∑ t, choi P (i,s) (j,t) * choi Q (s,a) (t,b) := by
  change Q (P (Matrix.single i j 1)) a b = _
  conv_lhs => rw [← act_choi Q, act_apply]
  rfl

lemma psd_comp {P : MapR A B} {Q : MapR B C}
    (h : (choi P).PosSemidef) (g : (choi Q).PosSemidef) : (choi (Q.comp P)).PosSemidef := by
  let f : (A × C) × B → (A × B) × B × C :=
    fun p => ((p.1.1,p.2),(p.2,p.1.2))
  let J : Matrix ((A × C) × B) (A × C) ℝ :=
    Matrix.of fun p q => if p.1 = q then 1 else 0
  have hh := ((h.kronecker g).submatrix f).conjTranspose_mul_mul_same J
  suffices he : choi (Q.comp P) = Jᴴ * ((choi P ⊗ₖ choi Q).submatrix f f) * J by rw [he]; exact hh
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [choi_comp]
  simp [J, Matrix.mul_apply, Fintype.sum_prod_type, f]
  rw [sum_comm]

omit [DecidableEq C] in
lemma EB.pre {P : MapR A B} {Q : MapR B C} (s : EB Q) (h : (choi P).PosSemidef) :
    EB (Q.comp P) := by
  have t := Sep.post (Sep.flip s) (dual_cp h)
  have e : choi (Q.comp P) = flipM (amplify (dual P) (flipM (choi Q))) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [choi_comp]
    simp [flipM, amplify, dual, act_apply, mul_comm]
  rw [EB, e]
  exact t.flip

omit [Fintype A] [DecidableEq B] [Fintype B] in
lemma EB.sum {ι : Type} [Fintype ι] {P : ι → MapR A B} (s : ∀ i, EB (P i)) :
    EB (∑ i, P i) := by
  have e : choi (∑ i, P i) = ∑ i, choi (P i) := by
    ext a b; simp [choi, LinearMap.sum_apply, Matrix.sum_apply]
  rw [EB, e]
  exact Sep.sum _ _ fun i _ => s i

lemma nil_add_eb {F G : MapR A A} (h : (choi F).PosSemidef) (g : EB G)
    (cp : CompletelyPositive (F+G)) {n : ℕ} (nil : F ^ n = 0) : EB ((F+G)^n) := by
  have aux (m : ℕ) : ∃ E : MapR A A, (F+G)^m = F^m + E ∧ EB E ∧ (choi (F^m)).PosSemidef := by
    induction m with
    | zero =>
      refine ⟨0, by simp, Sep.zero, ?_⟩
      let x : Vec (A × A) := fun p => if p.1 = p.2 then 1 else 0
      have e : choi (F^0) = proj x := by
        ext ⟨i,a⟩ ⟨j,b⟩
        change Matrix.single i j (1:ℝ) a b = _
        simp [proj, vecMulVec_apply, x, Matrix.single_apply, ite_and]
        split_ifs <;> simp_all
      rw [e]; exact posSemidef_vecMulVec_self_star _
    | succ m ih =>
      obtain ⟨E,e,s,p⟩ := ih
      rw [pow_succ', pow_succ' F, e, mul_add, add_mul, add_assoc]
      exact ⟨_, rfl, Sep.add (g.pre p) (Sep.post s cp), psd_comp p h⟩
  obtain ⟨E,e,s,_⟩ := aux n
  rwa [e, nil, zero_add]

lemma proj_dom (x : Vec A) : (trace (proj x) • (1 : M A) - proj x).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (trace (proj x)))).sub
      (posSemidef_vecMulVec_self_star x).1
  intro y
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ x y
  simp only [pow_two] at h
  simp only [proj, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, star_trivial,
    dotProduct_sub, dotProduct_smul, trace, diag_apply, vecMulVec_apply, smul_eq_mul]
  rw [dotProduct_comm y x]
  exact sub_nonneg.mpr h

lemma trace_dom {X : M A} (h : X.PosSemidef) : (trace X • (1 : M A) - X).PosSemidef := by
  obtain ⟨v,rfl⟩ := proj_decomp h
  rw [trace_sum, sum_smul, ← sum_sub_distrib]
  exact posSemidef_sum _ fun i _ => proj_dom (v i)

lemma defect {X : M A} (h : X.PosSemidef) {c : ℝ} (hc : trace X < c) :
    (c • (1 : M A) - X).PosDef := by
  have e : c • (1 : M A) - X =
      (c - trace X) • (1 : M A) + (trace X • (1 : M A) - X) := by
    rw [sub_smul]; abel
  rw [e]
  exact (PosDef.one.smul (sub_pos.mpr hc)).add_posSemidef (trace_dom h)

lemma trace_dual (P : MapR A B) (X : M A) :
    trace (P X) = ∑ i, ∑ j, X i j * dual P 1 i j := by
  conv_lhs => rw [← act_choi P]
  simp [trace, dual, flipM, act_apply, Matrix.one_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma trace_dual_one (P : MapR A B) : trace (P 1) = trace (dual P 1) := by
  rw [trace_dual]; simp [Matrix.one_apply, trace]
