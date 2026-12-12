module
public import PPTkUnbounded.Basic

/-! The Choi and operational definitions of entanglement breaking agree. Applying
a positive channel to the output of a separable ensemble preserves separability.
This gives the least positive index from two adjacent powers. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {K A B C : Type} [RCLike K]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def EB (P : Ch A B K) := Sep (choi P)

def compress {n : ℕ} (u : A → K) : Matrix (Fin n × A) (Fin n) K :=
  Matrix.of fun p i => if p.1 = i then star (u p.2) else 0

omit [DecidableEq A] in
lemma compress_apply {n : ℕ} (X : Sq (Fin n × A) K)
    (u : A → K) (s t : Fin n) :
    ((compress (n := n) u)ᴴ * X * compress (n := n) u) s t =
      ∑ i, ∑ j, X (s,i) (t,j) * proj u i j := by
  simp [compress, Matrix.mul_apply, Fintype.sum_prod_type, proj, vecMulVec_apply, apply_ite (starRingEnd K)]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem breaks_of_eb (P : Ch A B K) (hp : EB P) : BreaksEntanglement P := by
  intro n X ha
  obtain ⟨ι, _, c, u, v, hc, h⟩ := Sep.finite hp
  convert Sep.sum univ (fun i => (c i • ((compress (u i))ᴴ * X * compress (u i))) ⊗ₖ proj (v i))
    (fun i _ => sep_kron ((ha.conjTranspose_mul_mul_same _).smul (hc i))
      (posSemidef_vecMulVec_self_star _)) using 1
  ext ⟨s,a⟩ ⟨t,b⟩
  conv_lhs => rw [← act_choi P, h]
  simp only [amplify, act_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, atom,
    kroneckerMap_apply, compress_apply, smul_sum, sum_mul, mul_sum]
  have swap (f : A → A → ι → K) :
      ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
    simpa only [Fintype.sum_prod_type] using
      sum_comm (s := (univ : Finset (A × A))) (t := (univ : Finset ι))
        (f := fun p k => f p.1 p.2 k)
  rw [swap]
  refine sum_congr rfl fun k _ => ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

theorem eb_iff_breaks {d : ℕ} (P : Ch (Fin d) B K) : EB P ↔ BreaksEntanglement P := by
  refine ⟨breaks_of_eb P, fun hp => ?_⟩
  let x : Fin d × Fin d → K := fun p => if p.1 = p.2 then 1 else 0
  have e : amplify P (proj x) = choi P := by
    ext ⟨i,a⟩ ⟨j,b⟩
    have hh : (Matrix.of fun r s => proj x (i,r) (j,s)) = Matrix.single i j (1 : K) := by
      ext r s
      simp [proj, vecMulVec_apply, x, Matrix.single_apply, ite_and]
      split_ifs <;> simp_all
    change P (Matrix.of fun r s => proj x (i,r) (j,s)) a b = _
    rw [hh]
    rfl
  unfold EB
  rw [← e]
  exact hp d _ (posSemidef_vecMulVec_self_star x)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
lemma amplify_kron (P : Ch B C K) (X : Sq A K) (Y : Sq B K) :
    amplify P (X ⊗ₖ Y) = X ⊗ₖ P Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change P (X i j • Y) a b = X i j * P Y a b
  rw [map_smul]; rfl

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem Sep.post [Fintype C] [DecidableEq C] {X : Sq (A × B) K} (h : Sep X)
    {P : Ch B C K} (hp : CompletelyPositive P) : Sep (amplify P X) := by
  classical
  induction h with
  | zero =>
    have e : amplify P (0 : Sq (A × B) K) = 0 := by
      ext i j
      change P 0 _ _ = _
      rw [map_zero]; rfl
    rw [e]; exact .zero
  | pure x y =>
    rw [atom, amplify_kron]
    exact sep_kron (posSemidef_vecMulVec_self_star x)
      (cp_pos hp (posSemidef_vecMulVec_self_star y))
  | @add X Y _ _ g k =>
    have e : amplify P (X+Y) = amplify P X + amplify P Y := by
      ext i j
      change P ((Matrix.of fun a b => X (i.1,a) (j.1,b)) +
        (Matrix.of fun a b => Y (i.1,a) (j.1,b))) i.2 j.2 = _
      rw [map_add]; rfl
    rw [e]; exact .add g k
  | @scale c X hc _ g =>
    have e : amplify P (c • X) = c • amplify P X := by
      ext i j
      change P (c • Matrix.of fun a b => X (i.1,a) (j.1,b)) i.2 j.2 = _
      rw [RCLike.real_smul_eq_coe_smul (K := K), map_smul, ← RCLike.real_smul_eq_coe_smul]
      rfl
    rw [e]; exact .scale hc g

def powerChoi (P : Ch A A K) (n : ℕ) := choi (P ^ n)

omit [Fintype A] [DecidableEq A] in
lemma power_apply (P : Ch A A K) (n : ℕ) (X : Sq A K) :
    (P ^ n) X = P^[n] X := pow_apply_eq_iterate P n X

lemma eb_mono {P : Ch A A K} (hp : CompletelyPositive P)
    {n m : ℕ} (le : n ≤ m) (h : EB (P ^ n)) : EB (P ^ m) := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [pow_succ']
    exact Sep.post ih hp

structure ExactIndex {d : ℕ} (P : Ch (Fin d) (Fin d) K) (k : ℕ) : Prop where
  fails : ¬ Sep (powerChoi P k)
  succeeds : Sep (powerChoi P (k+1))
  least : IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} (k+1)

theorem exactIndex_of_gap {k d : ℕ} {P : Ch (Fin d) (Fin d) K} (hp : CompletelyPositive P)
    (hf : ¬ EB (P ^ k)) (hs : EB (P ^ (k+1))) : ExactIndex P k := by
  refine ⟨hf, hs, ⟨Nat.succ_pos _, breaks_of_eb _ hs⟩, ?_⟩
  intro m hm
  by_contra! h
  exact hf (eb_mono hp (Nat.le_of_lt_succ h) ((eb_iff_breaks _).mpr hm.2))
