module

public import EvoMoranAsymptotics.LayerBound

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Construction

def unitSize (h B C : ℕ) := ∑ i ∈ range (h+1), C^h * B^i
def factor (h C : ℕ) := (h+2) * C^(h+1)

lemma size_bounds {h B C : ℕ} (hb : 0 < B) :
    (B*C)^h ≤ unitSize h B C ∧ unitSize h B C ≤ (h+1) * (B*C)^h := by
  unfold unitSize
  rw [mul_pow,mul_comm (B^h)]
  refine ⟨single_le_sum (f := fun i => C^h * B^i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self h)),?_⟩
  apply le_trans (sum_le_sum (g := fun _ => C^h * B^h) ?_)
  · simp
  · intro i hi
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma fill {h B C : ℕ} (hb : h+1 ≤ B) (hc : 0 < C) (hn : factor h C * B^(h+2) ≤ n) :
    ∃ M H, B * (B*C) ≤ M ∧ B * (B*C)^h ≤ H ∧ H ≤ 2 * (B * (B*C)^h) ∧
      n = M * unitSize h B C + H := by
  have bp : 0 < B := by omega
  let W := unitSize h B C
  let D := B * (B*C)^h
  have wp : 0 < W := lt_of_lt_of_le (by positivity) (size_bounds bp).1
  have wu : W ≤ D := (size_bounds bp).2.trans (Nat.mul_le_mul_right _ hb)
  have suff : W * (B * (B*C)) + D ≤ n := by
    have d : D ≤ (B*C)^h * (B * (B*C)) := by
      unfold D
      rw [mul_comm B ((B*C)^h)]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
    apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (size_bounds bp).2) d)
    apply le_trans _ hn
    unfold factor
    rw [mul_pow, pow_succ C, pow_add B]
    exact le_of_eq (by ring)
  refine ⟨(n-D) / W, (n-D) % W + D, (Nat.le_div_iff_mul_le wp).mpr ?_, by omega, ?_, ?_⟩
  · rw [mul_comm]
    omega
  · have := Nat.mod_lt (n-D) wp
    change _ ≤ 2 * D
    omega
  · change n = (n-D) / W * W + ((n-D) % W + D)
    rw [mul_comm _ W]
    have := Nat.mod_add_div (n-D) W
    omega

lemma layer_data {h B C M H : ℕ} (bp : 0 < B) (cp : 0 < C)
    (large : B * (B*C) ≤ M) (h₁ : B * (B*C)^h ≤ H) (h₂ : H ≤ 2 * (B * (B*C)^h))
    (eq : n = M * unitSize h B C + H) :
    ∃ L : Layers n, L.h = h ∧ Scaled L B C M := by
  let s := fun i => if i ≤ h then M * C^h * B^i else H
  have mp : 0 < M := lt_of_lt_of_le (by positivity) large
  have hp : 0 < H := lt_of_lt_of_le (by positivity) h₁
  have pos (i : ℕ) (_ : i ≤ h+1) : 0 < s i := by unfold s; split <;> positivity
  have sum : ∑ i ∈ range (h+2), s i = n := by
    rw [sum_range_succ,eq,unitSize,mul_sum,show s (h+1) = H by simp [s]]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [show s i = _ from ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]
  have blocks (i : ℕ) (hi : i < h) :
      ∃ k, s i = k * (B*C)^i ∧ s (i+1) = k * (B * (B*C)^i) := by
    refine ⟨M * C^(h-i),?_⟩
    have e : C^h = C^(h-i) * C^i := by rw [← pow_add,Nat.sub_add_cancel hi.le]
    simp only [s,ite_eq_left hi.le,ite_eq_left (show i + 1 ≤ h from hi),e,mul_pow,pow_succ B i]
    constructor <;> ring
  have card : Fintype.card (Fin n) = Fintype.card (Σ i : Fin (h+2), Fin (s i.val)) := by
    simp only [Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_eq_sum_range s,sum]
  let L : Layers n :=
    ⟨h,s,pos,fun i => (B*C)^i,fun i => B*(B*C)^i,blocks,Fintype.equivOfCardEq card⟩
  refine ⟨L,rfl,bp,cp,large,fun _ => rfl,fun _ => rfl,fun i hi => ?_,?_⟩
  · exact ite_eq_left hi
  · change B * (B*C)^h ≤ s (h+1) ∧ s (h+1) ≤ 2 * (B * (B*C)^h)
    simpa [s] using And.intro h₁ h₂

end Construction

end EvoMoranAsymptotics
