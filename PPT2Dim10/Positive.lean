module

public import PPT2Dim10.Complexification

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type} [instK : RCLike K]

/-- Apply the map independently to each block of an arbitrary sized matrix. -/
def amplify {n : ℕ} (P : Chan K) (A : Matrix (Fin n × D) (Fin n × D) K) :
    Matrix (Fin n × D) (Fin n × D) K :=
  Matrix.of fun u v => P (Matrix.of fun i j => A (u.1,i) (v.1,j)) u.2 v.2

def CompletelyPositive (P : Chan K) :=
  ∀ (n : ℕ) (A : Matrix (Fin n × D) (Fin n × D) K), A.PosSemidef → (amplify P A).PosSemidef

theorem cp_of_choi (P : Chan K) (h : (choi P).PosSemidef) : CompletelyPositive P := by
  intro n A ha
  let f : (Fin n × D) × D → (Fin n × D) × Cell :=
    fun p => ((p.1.1,p.2),(p.2,p.1.2))
  let J : Matrix ((Fin n × D) × D) (Fin n × D) K :=
    Matrix.of fun p q => if p.1 = q then 1 else 0
  have g := ((ha.kronecker h).submatrix f).conjTranspose_mul_mul_same J
  convert g using 1
  ext ⟨s,a⟩ ⟨t,b⟩
  conv_lhs => rw [← act_choi P]
  simp [amplify, act_apply, J, Matrix.mul_apply, Fintype.sum_prod_type, f]
  rw [sum_comm]

lemma cp_pos {P : Chan K} (h : CompletelyPositive P) {X : Mat K} (hx : X.PosSemidef) :
    (P X).PosSemidef := by
  have g := h 1 _ (hx.submatrix (fun p : Fin 1 × D => p.2))
  exact g.submatrix (fun a => (0,a))

def CPTP (P : Chan K) :=
  CompletelyPositive P ∧ ∀ X, trace (P X) = trace X

theorem cptp_real : CPTP Phi := ⟨cp_of_choi _ phi_pd.posSemidef, trace_phi⟩
theorem cptp_complex : CPTP PhiC := ⟨cp_of_choi _ phiC_pd.posSemidef, trace_phiC⟩

lemma Sep.post {M : Big K} (s : Sep M) {P : Chan K} (hp : CompletelyPositive P) :
    Sep (contract M (choi P)) := by
  induction s with
  | zero =>
    have e : contract 0 (choi P) = 0 := by ext; simp [contract]
    rw [e]; exact .zero
  | pure u v =>
    have e : contract (atom u v) (choi P) = proj u ⊗ₖ P (proj v) := by
      ext ⟨i,a⟩ ⟨j,b⟩
      conv_rhs => rw [← act_choi P]
      simp [contract, atom, act_apply, mul_sum, mul_assoc]
    rw [e]
    exact sep_kron (posSemidef_vecMulVec_self_star u)
      (cp_pos hp (posSemidef_vecMulVec_self_star v))
  | @add A B _ _ g k =>
    have e : contract (A+B) (choi P) = contract A (choi P) + contract B (choi P) := by
      ext; simp [contract, add_mul, sum_add_distrib]
    rw [e]; exact .add g k
  | @scale c A hc _ g =>
    have e : contract (c • A) (choi P) = c • contract A (choi P) := by
      ext; simp [contract, smul_sum]
    rw [e]; exact .scale hc g

def EB (P : Chan K) := Sep (choi P)

def IndexThree (P : Chan K) := ¬ EB P ∧ ¬ EB (twice P) ∧ EB (thrice P)

theorem index_three {P : Chan K} (hp : CompletelyPositive P) (h : ¬ EB (twice P))
    (h3 : EB (thrice P)) : IndexThree P := by
  refine ⟨fun g => h ?_, h, h3⟩
  rw [EB, twice, choi_comp]
  exact Sep.post g hp

end
end QCh
