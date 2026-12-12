module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import PFRLogM.Inverse.Explicit

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

open MvPolynomial

def rowPoly (u : V p n) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ i, MvPolynomial.C (u i) * X i

def phasePoly (M : MatrixMap p n) (u : V p n) : MvPolynomial (Fin n) (ZMod p) :=
  (∑ j, rowPoly (fun i => M (Pi.single i 1) j) * X j) * MvPolynomial.C (2:ZMod p)⁻¹ + rowPoly u

theorem row_degree (u : V p n) : (rowPoly u).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])

theorem phase_degree (M : MatrixMap p n) (u : V p n) : (phasePoly M u).totalDegree ≤ 2 := by
  unfold phasePoly
  refine (totalDegree_add _ _).trans (max_le ?_ ((row_degree u).trans (by decide)))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,add_zero]
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  exact Nat.add_le_add_right (row_degree _) _

theorem row_eval (u x : V p n) : MvPolynomial.eval x (rowPoly u) = dot u x := by
  simp [rowPoly,dot]

theorem phase_eval (M : MatrixMap p n) (u x : V p n) :
    MvPolynomial.eval x (phasePoly M u) = qphase M u x := by
  have hh (j : Fin n) : dot (fun i => M (Pi.single i 1) j) x = M x j := by
    have he : x = ∑ i, x i • (Pi.single i 1 : V p n) := by
      ext k
      rw [Finset.sum_apply,Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    conv_rhs => rw [he,map_sum,Finset.sum_apply]
    simp [dot,mul_comm]
  simp only [phasePoly,map_add,map_mul,map_sum,eval_X,eval_C,row_eval,hh,qphase,quadPart,div_eq_mul_inv]
  rfl

theorem inverse_u3 (hp : 3 ≤ p) {C : ℝ} (hc : 1 ≤ C) (hC : Cover p C)
    {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ 2 ∧
      η^(147 + 5*(Nat.clog 2 p:ℝ) + 1920*C) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖ := by
  obtain ⟨M,u,he⟩ := inverse_explicit hp hc hC hη hhalf hf hu
  refine ⟨phasePoly M u,phase_degree M u,?_⟩
  simpa only [phase_eval] using he

theorem inverse_log (hp : 3 ≤ p) {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ 2 ∧
      η^(360965*(Nat.clog 2 p:ℝ)-138093) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖ := by
  have hl : 1 ≤ Nat.clog 2 p := by
    by_contra! h
    have he := Nat.le_pow_clog (by decide : 1 < 2) p
    rw [show Nat.clog 2 p = 0 by omega,pow_zero] at he
    omega
  have hc : 1 ≤ 188*(Nat.clog 2 p:ℝ)-72 := by
    linarith [show (1:ℝ) ≤ Nat.clog 2 p by exact_mod_cast hl]
  rw [show 360965*(Nat.clog 2 p:ℝ)-138093 =
    147 + 5*(Nat.clog 2 p:ℝ) + 1920*(188*(Nat.clog 2 p:ℝ)-72) by ring]
  exact inverse_u3 hp hc (cover_log hp) hη hhalf hf hu

theorem inverse_three {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V 3 n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod 3), q.totalDegree ≤ 2 ∧
      η^(153809/5:ℝ) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖ := by
  rw [show (153809/5:ℝ) = 147 + 5*(Nat.clog 2 3:ℝ) + 1920*(797/50) by
    rw [show Nat.clog 2 3 = 2 by decide]
    norm_num]
  exact inverse_u3 (by decide : 3 ≤ 3) (by norm_num) cover_three hη hhalf hf hu

end
end PFRLogM.Inverse
