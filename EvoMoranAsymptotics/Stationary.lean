module

public import EvoMoranAsymptotics.Drift

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

/-- Finite, constant total rate, possibly with holding transitions. -/
structure Rates (α : Type) [Fintype α] where
  rate : α → α → ℝ
  mass : ℝ
  pos : ∀ i j, 0 ≤ rate i j
  rows : ∀ i, ∑ j, rate i j = mass

namespace Rates
variable {α : Type} [Fintype α] (P : Rates α)

/-- Forward action on unnormalized signed distributions. -/
def flux : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun x j := (∑ i, P.rate i j * x i) - P.mass * x j
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c x := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    · ring

lemma zero_sum (x : α → ℝ) : ∑ i, P.flux x i = 0 := by
  simp only [flux,LinearMap.coe_mk,AddHom.coe_mk,sum_sub_distrib]
  rw [sum_comm]
  simp_rw [← sum_mul, P.rows]
  exact sub_self _

lemma eq_zero_of_nonneg {x : α → ℝ} (hx : ∀ i, 0 ≤ P.flux x i) : P.flux x = 0 := by
  funext i
  exact le_antisymm ((single_le_sum (f := P.flux x) (fun j _ => hx j)
    (mem_univ i)).trans (P.zero_sum x).le) (hx i)

lemma signed [Nonempty α] : ∃ x, x ≠ 0 ∧ P.flux x = 0 := by
  by_contra! h
  have inj : Function.Injective P.flux := by
    intro x y he
    by_contra hn
    exact h (x - y) (sub_ne_zero.mpr hn) (by rw [map_sub,he,sub_self])
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj 1
  have a := P.zero_sum x
  rw [hx] at a
  exact (sum_pos (fun _ _ => zero_lt_one) univ_nonempty).ne' a

lemma abs_flux {x : α → ℝ} (hx : P.flux x = 0) : P.flux (fun i => |x i|) = 0 := by
  apply P.eq_zero_of_nonneg
  intro j
  have e : ∑ i, P.rate i j * x i = P.mass * x j := sub_eq_zero.mp (congrFun hx j)
  apply sub_nonneg.mpr
  calc
    _ ≤ |P.mass| * |x j| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ = |∑ i, P.rate i j * x i| := by rw [← abs_mul,← e]
    _ ≤ ∑ i, |P.rate i j * x i| := abs_sum_le_sum_abs _ _
    _ = _ := sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (P.pos i j)]

def IsStationary (p : α → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
  ∀ f : α → ℝ, (∑ i, p i * ∑ j, P.rate i j * (f j - f i)) = 0

theorem stationary [Nonempty α] : ∃ p, P.IsStationary p := by
  obtain ⟨x,hx,he⟩ := P.signed
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let c := ∑ j, |x j|
  have cp : 0 < c := sum_pos' (fun _ _ => abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr hi⟩
  let p := c⁻¹ • (fun j => |x j|)
  have eq : P.flux p = 0 := by unfold p; rw [map_smul,P.abs_flux he,smul_zero]
  refine ⟨p,fun j => mul_nonneg (inv_nonneg.mpr cp.le) (abs_nonneg _),?_,?_⟩
  · simp only [p,Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact inv_mul_cancel₀ cp.ne'
  intro f
  have e (j) : ∑ i, P.rate i j * p i = P.mass * p j := sub_eq_zero.mp (congrFun eq j)
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,P.rows,mul_sub,sum_sub_distrib]
  apply sub_eq_zero.mpr
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = (∑ i, P.rate i j * p i) * f j := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [e]; ring

end Rates

end EvoMoranAsymptotics
