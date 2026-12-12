module

public import PPT2Dim10.Separable
public import PPT2Dim10.Data

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker
noncomputable section

abbrev Chan (K : Type) [instK : Field K] := Mat K →ₗ[K] Mat K
variable {K : Type} [instK : RCLike K]

def choi (P : Chan K) : Big K :=
  Matrix.of fun u v => P (Matrix.single u.1 v.1 1) u.2 v.2

def act (C : Big K) : Chan K where
  toFun X := Matrix.of fun a b => ∑ i, ∑ j, X i j * C (i,a) (j,b)
  map_add' X Y := by ext i j; simp [add_mul, sum_add_distrib]
  map_smul' c X := by ext i j; simp [mul_sum, mul_assoc]

theorem act_apply (C : Big K) (X : Mat K) (a b : D) :
    act C X a b = ∑ i, ∑ j, X i j * C (i,a) (j,b) := rfl

theorem choi_act (C : Big K) : choi (act C) = C := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [choi, act_apply, Matrix.single_apply, ite_and]

theorem act_choi (P : Chan K) : act (choi P) = P := by
  have e (X : Mat K) : ∑ i, ∑ j, X i j • Matrix.single i j (1 : K) = X := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  apply LinearMap.ext
  intro X
  ext a b
  conv_rhs => rw [← e X]
  simp only [act_apply, choi, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

def twice (P : Chan K) : Chan K := P.comp P
def thrice (P : Chan K) : Chan K := P.comp (twice P)

def contract (A B : Big K) : Big K :=
  Matrix.of fun u v => ∑ i, ∑ j, A (u.1,i) (v.1,j) * B (i,u.2) (j,v.2)

lemma choi_comp (P Q : Chan K) : choi (Q.comp P) = contract (choi P) (choi Q) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change Q (P (Matrix.single i j 1)) a b = _
  conv_lhs => rw [← act_choi Q, act_apply]
  rfl

lemma IPT.contract {A B : Big K} (ha : IPT A) (hb : IPT B) : IPT (QCh.contract A B) := by
  constructor
  · intro i j a b
    simp only [QCh.contract, of_apply, ha.fst i j]
  · intro i j a b
    simp only [QCh.contract, of_apply, hb.snd _ _ a b]

lemma big_compose (A B : Four) : big (compose A B) = contract (big A) (big B) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [compose, contract, total_cast]

lemma act_compose (A B : Four) (X : Mat ℝ) :
    act (big B) (act (big A) X) = act (big (compose A B)) X := by
  have h := choi_comp (act (big A)) (act (big B))
  rw [choi_act, choi_act, ← big_compose] at h
  rw [← h, act_choi]; rfl

def ad (X : Mat ℝ) : Chan ℝ where
  toFun Y := X * Y * Xᵀ
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by simp

lemma ad_apply (X Y : Mat ℝ) : ad X Y = X * Y * Xᵀ := rfl

lemma ad_comp (X Y M : Mat ℝ) : ad X (ad Y M) = ad (X*Y) M := by
  simp [ad_apply, mul_assoc]

lemma ad_entry (X Y : Mat ℝ) (i j : D) :
    ad X Y i j = ∑ k, ∑ l, X i k * X j l * Y k l := by
  simp only [ad_apply, Matrix.mul_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma local_entry (U V : Mat ℝ) (C : Big ℝ) (i j a b : D) :
    localMap U V C (i,a) (j,b) =
      ∑ k, ∑ l, ∑ c, ∑ d, U i k * U j l * (V a c * V b d) * C (k,c) (l,d) := by
  simp only [localMap, Matrix.mul_apply, transpose_apply, sum_mul,
    kroneckerMap_apply]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma IPT.localMap {C : Big ℝ} (h : IPT C) (U V : Mat ℝ) : IPT (QCh.localMap U V C) := by
  constructor <;> intro i j a b <;> simp only [local_entry]
  · rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [h.fst, mul_comm (U i l)]
  · refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [h.snd, mul_comm (V a d)]

lemma choi_local (U V : Mat ℝ) (C : Big ℝ) :
    choi ((ad V).comp ((act C).comp (ad Uᵀ))) = localMap U V C := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [local_entry]
  change ad V (act C (ad Uᵀ (Matrix.single i j 1))) a b = _
  have e (k l : D) : ad Uᵀ (Matrix.single i j 1) k l = U i k * U j l := by
    simp [ad_entry, Matrix.single_apply, ite_and]
  rw [ad_entry]
  simp only [act_apply, e, mul_sum]
  have swap (f : D → D → D → D → ℝ) :
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    simpa only [Fintype.sum_prod_type] using
      sum_comm (s := (univ : Finset Cell)) (t := (univ : Finset Cell))
        (f := fun u v => f u.1 u.2 v.1 v.2)
  rw [swap]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end QCh
