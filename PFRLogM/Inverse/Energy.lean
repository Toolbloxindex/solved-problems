module

public import PFRLogM.Inverse.Graph

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def rep (S : Finset G) (d : G) : ℝ := (S.filter fun x => x-d ∈ S).card

omit [Fintype G] in
theorem rep_nn (S : Finset G) (d : G) : 0 ≤ rep S d := Nat.cast_nonneg _

theorem sum_rep {R : Type} [CommRing R] (S : Finset G) (f : G → R) :
    ∑ d, ((S.filter fun x => x-d ∈ S).card : R) * f d =
      ∑ x ∈ S, ∑ y ∈ S, f (x-y) := by
  simp_rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he := Fintype.sum_equiv (Equiv.subLeft x)
    (fun d => if x-d ∈ S then f d else 0) (fun y => if y ∈ S then f (x-y) else 0)
    (fun d => by simp)
  simpa [← Finset.sum_filter] using he

variable {p n : ℕ} [Fact p.Prime]

def waves (S : Finset (Pair p n)) (v : Pair p n) := ∑ u ∈ S, angle u v

theorem angle_sub (x y v : Pair p n) :
    angle (x-y) v = angle x v * conj (angle y v) := by
  simp only [angle,Prod.fst_sub,Prod.snd_sub,chi_sub,chi_sub',map_mul,starRingEnd_self_apply]
  ring

theorem waves_sq (S : Finset (Pair p n)) (v : Pair p n) :
    ((‖waves S v‖^2:ℝ):ℂ) = ∑ d, (rep S d:ℂ) * angle d v := by
  simp only [rep,Complex.ofReal_natCast,sum_rep,angle_sub,cast_norm_sq,waves,map_sum,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem angle_sum (x y : Pair p n) :
    ∑ v, angle (x-y) v = if x=y then (Fintype.card (V p n):ℂ)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [angle,Prod.fst_sub,Prod.snd_sub,← Finset.mul_sum,← Finset.sum_mul,← map_sum,
    fun u => chi_comm u (x.1 - y.1),chi_sum,sub_eq_zero,Prod.ext_iff]
  split_ifs <;> simp_all [sq]


theorem waves_four (S : Finset (Pair p n)) :
    ∑ v, (‖waves S v‖^2)^2 = (Fintype.card (V p n):ℝ)^2 * ∑ d, rep S d ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum,Finset.mul_sum]
  have he (v : Pair p n) :
      (((‖waves S v‖^2)^2:ℝ):ℂ) =
      ∑ x, ∑ y, ((rep S x:ℂ)*rep S y)*angle (x-y) v := by
    rw [Complex.ofReal_pow,sq]
    conv_lhs => rhs; rw [← Complex.conj_ofReal]
    rw [waves_sq,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [angle_sub,map_mul,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,angle_sum,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq]
  simp [mul_comm,sq,mul_assoc]

end
end PFRLogM.Inverse
