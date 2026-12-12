module

public import PFRLogM.Inverse.Energy

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def nb (S D : Finset G) (v : G) := S.filter fun u => u-v ∈ D

theorem popular [Fintype G] {S : Finset G} (hs : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (he : 2*r*(S.card:ℝ)^3 ≤ ∑ d, rep S d ^ 2) :
    ∃ D : Finset G, (D.card:ℝ)*r ≤ S.card ∧
      r*(S.card:ℝ)^2 ≤ ∑ v ∈ S, ((nb S D v).card : ℝ) := by
  let D := univ.filter (fun d => r*S.card ≤ rep S d)
  have ht : ∑ d, rep S d = (S.card:ℝ)^2 := by
    simpa [rep,sq] using sum_rep S (fun _ => (1:ℝ))
  have hh : ∑ d ∈ D, rep S d = ∑ v ∈ S, ((nb S D v).card : ℝ) := by
    have hh := sum_rep S (fun d => if d ∈ D then (1:ℝ) else 0)
    conv_rhs at hh => rw [Finset.sum_comm]
    simpa [rep,nb,mul_ite,← Finset.sum_filter] using hh
  have hp : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  refine ⟨D,?_,?_⟩
  · have hh' := Finset.sum_le_sum (s := D) (f := fun _ => r*S.card) (g := rep S)
      (fun d hd => (mem_filter.mp hd).2)
    rw [Finset.sum_const,nsmul_eq_mul] at hh'
    have h := hh'.trans (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun d _ _ => rep_nn S d))
    rw [ht,← mul_assoc,sq] at h
    exact le_of_mul_le_mul_right h hp
  · have h (d : G) (_ : d ∈ univ) :
        rep S d ^ 2 ≤ r*S.card * rep S d + S.card * (if d ∈ D then rep S d else 0) := by
      have h := rep_nn S d
      have hl : rep S d ≤ S.card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      rw [sq]
      split
      · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right hl h)
      · rename_i hn
        simp only [D,mem_filter,mem_univ,true_and,not_le] at hn
        rw [mul_zero,add_zero]
        exact mul_le_mul_of_nonneg_right hn.le h
    have hx := he.trans (Finset.sum_le_sum h)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ht,← Finset.sum_filter] at hx
    simp only [filter_mem_eq_inter,univ_inter,hh] at hx
    apply le_of_mul_le_mul_left _ hp
    linarith


def joint (S D : Finset G) (u z : G) := S.filter fun w => u-w ∈ D ∧ z-w ∈ D

def bad (S D : Finset G) (t : ℝ) (U : Finset G) (u : G) :=
  U.filter (fun z => ((joint S D u z).card : ℝ) < t)

def loss (S D : Finset G) (t : ℝ) (U : Finset G) : ℝ :=
  ∑ u ∈ U, ((bad S D t U u).card:ℝ)

theorem loss_total (S D : Finset G) {t : ℝ} (ht : 0 ≤ t) :
    ∑ w ∈ S, loss S D t (nb S D w) ≤ (S.card:ℝ)^2 * t := by
  let F (u z w : G) : ℝ := if ((joint S D u z).card:ℝ) < t then
    (if u-w ∈ D ∧ z-w ∈ D then 1 else 0) else 0
  have he (w : G) : loss S D t (nb S D w) = ∑ u ∈ S, ∑ z ∈ S, F u z w := by
    unfold loss bad nb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcard (s : Finset G) : (s.card:ℝ) = ∑ _x ∈ s, (1:ℝ) := by simp
    rw [hcard,Finset.sum_filter,Finset.sum_filter]
    split
    · rename_i h
      exact Finset.sum_congr rfl fun z _ => by simp only [F,h,true_and]; split_ifs <;> rfl
    · rename_i h
      simp [F,h]
  simp_rw [he]
  rw [Finset.sum_comm, sq, mul_assoc, ← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z _
  by_cases h : ((joint S D u z).card:ℝ) < t
  · simp [F,h]
    exact h.le
  · simpa [F,h] using ht

end
end PFRLogM.Inverse
