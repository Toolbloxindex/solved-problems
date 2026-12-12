module
public import PPTkUnbounded.LocalCost

/-! Interpolation gives an exact zero for the discrepancy between the distinguished
coordinate and the weighted base coordinates. The remaining error is a finite
sum of local errors. Its coefficient depends only on the question set. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
  [Fintype A]

def coeff (r : Groups Q → Q) := (weights r).choose
lemma coeff_spec (r : Groups Q → Q) : RV (coeff r) ∧
    ∑ g, coeff r g • rowV g.val (r g) = unitV none := (weights r).choose_spec

lemma nr_nn (g : Groups Q) (q : Q) : 0 ≤ nr g q :=
  sum_nonneg fun _ _ => mul_self_nonneg _

def overhead (r : Groups Q → Q) : ℝ :=
  2 * Fintype.card (Groups Q) * (∑ g, (coeff r g)^2 * nr g (r g))

lemma precision (Q : Type) [Fintype Q] [DecidableEq Q] {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : Groups Q → Q, overhead r * ε ≤ δ := by
  have hn (r : Groups Q → Q) : 0 ≤ overhead r :=
    mul_nonneg (by positivity) (sum_nonneg fun g _ => mul_nonneg (sq_nonneg _) (nr_nn _ _))
  obtain ⟨t,_,p,h⟩ := tiny_mul hd (sum_nonneg (s := univ) (fun r _ => hn r))
  refine ⟨t,p,fun r => ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (single_le_sum (f := overhead)
    (fun s _ => hn s) (mem_univ r)) p.le).trans h.le

def nextX (r : Groups Q → Q) (p : Groups Q × I) : Vec (Out Q I) :=
  coeff r p.1 • unitV (dest p.1 (r p.1) (some p.2))

omit [Fintype I] in
lemma nextX_r (r : Groups Q → Q) (p : Groups Q × I) : RV (nextX r p) :=
  (unitV_r _).scale ((coeff_spec r).1 _)

lemma ctrl_kernel (C : M (A × Labels Q I)) {H : M A} (p : H.PosSemidef)
    (r : Groups Q → Q) :
    en (act (control C) (box fun _ => H))
      (unitV none - ∑ g, coeff r g • unitV (dest g (r g) none)) = 0 := by
  rw [en_dot]
  suffices h : (act (control C) (box fun _ => H)) *ᵥ
      (unitV none - ∑ g, coeff r g • unitV (dest g (r g) none)) = 0 by rw [h,dotProduct_zero]
  funext z
  have e (T : M (Out Q I)) (i : Out Q I) : (T *ᵥ unitV i) z = T z i := by
    simp [mulVec, dotProduct]
  have f : flag (none : Out Q I) = ∑ g, coeff r g • rowV g.val (r g) :=
    (coeff_spec r).2.symm
  have d : flag z ⬝ᵥ flag (none : Out Q I) =
      ∑ g, coeff r g * (flag z ⬝ᵥ rowV g.val (r g)) := by
    rw [f, dotProduct_sum]; simp [dotProduct_smul]
  simp only [mulVec_sub, Matrix.mulVec_sum, mulVec_smul, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, e, Pi.zero_apply, sub_eq_zero, control_apply C _ (fun _ => p)]
  rw [d, sum_mul]
  exact sum_congr rfl fun g _ => (mul_assoc _ _ _)

lemma cost_bound {C : M (A × Labels Q I)} {K : M A} {X : Q → M (A × I)}
    (h : Shared K X C) {H : M A} (p : H.PosSemidef)
    (ps : (act (control C) (box fun _ => H)).PosSemidef)
    (hk : 0 < cost H K) {ε δ : ℝ}
    (small : ∀ q, cost H K - cost H (total (X q)) ≤ ε * cost H K)
    (r : Groups Q → Q) (b : overhead r * ε ≤ δ) :
    let T := act (control C) (box fun _ => H)
    en T (unitV none - ∑ a, nextX r a) ≤ δ * en T (unitV none) := by
  intro T
  let μ := en T (unitV none)
  have he : μ = cost H K ^ Fintype.card (Groups Q) := cost_main h p
  have hμ : 0 < μ := he.symm ▸ pow_pos hk _
  have aux (g : Groups Q) : en T (remV g (r g)) ≤ nr g (r g) * (ε * μ) := by
    have e : cost H K * (∏ _u ∈ univ.erase g, cost H K) = μ := by
      rw [mul_prod_erase _ (fun _ => cost H K) (mem_univ g), prod_const, card_univ, he]
    unfold T
    rw [cost_rem h p ps]
    apply mul_le_mul_of_nonneg_left _ (nr_nn _ _)
    apply le_trans (mul_le_mul_of_nonneg_right (small (r g))
      (prod_nonneg fun _ _ => hk.le))
    rw [mul_assoc, e]
  let F (g : Groups Q) := coeff r g • remV (I := I) g (r g)
  have aux' : (∑ g, en T (F g)) ≤ (∑ g, coeff r g ^ 2 * nr g (r g)) * (ε * μ) := by
    rw [sum_mul]
    refine sum_le_sum fun g _ => ?_
    unfold F; rw [en_scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (aux g) (sq_nonneg _)
  let Z : Vec (Out Q I) := unitV none - ∑ g, coeff r g • unitV (dest g (r g) none)
  have z : en T Z = 0 := ctrl_kernel C p r
  have e : unitV none - ∑ a, nextX (I := I) r a = Z + ∑ g, F g := by
    simp only [F, remV, smul_sub, smul_sum, sum_sub_distrib, Fintype.sum_prod_type, nextX, Z]
    abel
  rw [e]
  apply le_trans (en_add_le ps _ _)
  rw [z, zero_add]
  apply le_trans (mul_le_mul_of_nonneg_left ((en_sum_le ps F).trans
    (mul_le_mul_of_nonneg_left aux' (Nat.cast_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
  change _ ≤ δ * μ
  apply le_trans _ (mul_le_mul_of_nonneg_right b hμ.le)
  unfold overhead
  exact le_of_eq (by ring)
