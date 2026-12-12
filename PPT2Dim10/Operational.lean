module

public import PPT2Dim10.Index

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type} [instK : RCLike K]

/-- Every positive input becomes a sum of positive product matrices, for each
finite reference dimension. The second system has dimension ten. -/
def BreaksEntanglement (P : Chan K) :=
  ∀ (n : ℕ) (A : Matrix (Fin n × D) (Fin n × D) K), A.PosSemidef →
    ∃ (ι : Type) (_ft : Fintype ι) (X : ι → Matrix (Fin n) (Fin n) K) (Y : ι → Mat K),
      (∀ i, (X i).PosSemidef) ∧ (∀ i, (Y i).PosSemidef) ∧
        amplify P A = ∑ i, kroneckerMap (fun x y => x * y) (X i) (Y i)

def compress {n : ℕ} (u : D → K) : Matrix (Fin n × D) (Fin n) K :=
  Matrix.of fun p i => if p.1 = i then star (u p.2) else 0

lemma compress_apply {n : ℕ} (A : Matrix (Fin n × D) (Fin n × D) K)
    (u : D → K) (s t : Fin n) :
    ((compress (n := n) u)ᴴ * A * compress (n := n) u) s t =
      ∑ i, ∑ j, A (s,i) (t,j) * proj u i j := by
  simp [compress, Matrix.mul_apply, Fintype.sum_prod_type, proj, vecMulVec_apply, apply_ite (starRingEnd K)]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem eb_iff_breaks (P : Chan K) : EB P ↔ BreaksEntanglement P := by
  constructor
  · intro hp n A ha
    obtain ⟨ι, _, c, u, v, hc, h⟩ := Sep.finite hp
    refine ⟨ι, inferInstance, fun i => c i • ((compress (u i))ᴴ * A * compress (u i)),
      fun i => proj (v i), fun i => (ha.conjTranspose_mul_mul_same _).smul (hc i),
      fun i => posSemidef_vecMulVec_self_star _, ?_⟩
    ext ⟨s,a⟩ ⟨t,b⟩
    conv_lhs => rw [← act_choi P, h]
    simp only [amplify, act_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, atom,
      kroneckerMap_apply, compress_apply, smul_sum, sum_mul, mul_sum]
    have swap (f : D → D → ι → K) :
        ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
      simpa only [Fintype.sum_prod_type] using
        sum_comm (s := (univ : Finset Cell)) (t := (univ : Finset ι))
          (f := fun p k => f p.1 p.2 k)
    rw [swap]
    refine sum_congr rfl fun k _ => ?_
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  · intro hp
    let x : Cell → K := fun p => if p.1 = p.2 then 1 else 0
    have e : amplify P (proj x) = choi P := by
      ext ⟨i,a⟩ ⟨j,b⟩
      have hh : (Matrix.of fun r s => proj x (i,r) (j,s)) = Matrix.single i j (1 : K) := by
        ext r s
        simp [proj, vecMulVec_apply, x, Matrix.single_apply, ite_and]
        split_ifs <;> simp_all
      change P (Matrix.of fun r s => proj x (i,r) (j,s)) a b = _
      rw [hh]
      rfl
    apply sep_iff_psd.mpr
    rw [← e]
    exact hp 10 _ (posSemidef_vecMulVec_self_star x)

def iterateChannel (P : Chan K) : ℕ → Chan K
  | 0 => LinearMap.id
  | n+1 => (iterateChannel P n).comp P

lemma iterate_apply (P : Chan K) (n : ℕ) (X : Mat K) :
    iterateChannel P n X = (P : Mat K → Mat K)^[n] X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact ih (P X)

theorem IndexThree.operational {P : Chan K} (h : IndexThree P) :
    IsLeast {n : ℕ | 0 < n ∧ BreaksEntanglement (iterateChannel P n)} 3 := by
  convert h.least using 1
  ext n
  have e : choi (iterateChannel P n) = powerChoi P n := by
    ext i j
    simp [choi, powerChoi, iterate_apply]
  simp only [Set.mem_ofPred_eq, ← eb_iff_breaks, EB, e]

end
end QCh
