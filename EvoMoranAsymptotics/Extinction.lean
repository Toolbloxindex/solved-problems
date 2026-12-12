module

public import EvoMoranAsymptotics.Late
public import EvoMoranAsymptotics.FrameGood

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
namespace Frame
variable (F : Frame X Y n m b)

open Real Filter

lemma extinction_bound (hn : 2 ≤ n) (hr : 1 < r) (hm : Adequate r m)
    (hh : b ≤ exp ((b-1:ℝ)*log r))
    (he : exp (-(b^2 * pressure r m / 2)) * (r*b * (102*(b:ℝ)^2)) ≤ (r-1)/b^2) :
    extinction F.graph r ≤ errorFactor r m / b := by
  have h := F.valid hn
  have rp := zero_lt_one.trans hr
  have bp : (0:ℝ) < b := by have := F.bp; positivity
  let f := failure F.graph r
  let c := 1/stake r m+2
  have cp : 0 < c := by have := stake_pos hr m; unfold c; positivity
  have a (g : X → Fin n) : ∑ x, f (g x) ≤ (Fintype.card X:ℝ) := by
    apply le_trans (b := ∑ _x : X, (1:ℝ))
    · exact sum_le_sum fun x _ => sub_le_self _ (fix_nonneg h rp _)
    · simp
  have l : ∑ y, f (F.low y) ≤ Fintype.card Y * (c/b) := by
    apply le_trans (b := ∑ _y : Y, c/b)
    · exact sum_le_sum fun y _ => F.low_failure h hr hm hh he y
    · simp
  have s := Equiv.sum_comp F.coord f
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at s
  change (∑ x, f (F.gate x)) + ((∑ x, f (F.core x)) + (∑ y, f (F.low y))) = ∑ v, failure F.graph r v at s
  rw [failure_sum h] at s
  have w : (Fintype.card X:ℝ)*b ≤ n := by
    exact_mod_cast F.many.trans (show Fintype.card Y ≤ n by have := F.order; omega)
  have u : (Fintype.card Y:ℝ) ≤ n := by
    exact_mod_cast (show Fintype.card Y ≤ n by have := F.order; omega)
  apply le_of_mul_le_mul_left _ h.npos
  have t := (le_div_iff₀ bp).mpr w
  rw [show errorFactor r m = c + 2 by unfold c errorFactor; ring]
  have z : (n:ℝ)*((c+2)/b) = n*(c/b) + 2*(n/b) := by ring
  linarith only [s,z,t,l,a F.gate,a F.core,mul_le_mul_of_nonneg_right u (div_pos cp bp).le]

theorem frame_estimate (hr : 1 < r) (mp : 1 ≤ m) (hm : Adequate r m) :
    ∀ᶠ b : ℕ in atTop, ∀ {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
      (F : Frame X Y n m b), 2 ≤ n →
      extinction F.graph r ≤ errorFactor r m / b ∧
        GoodCuts F.graph (2000*102*(b:ℝ)^2) := by
  filter_upwards [late_bound hr mp] with b hb
  intro X Y _ _ n G hn
  rw [mul_assoc]
  exact ⟨G.extinction_bound hn hr hm hb.1 hb.2,G.cuts⟩

end Frame
end Amplifier

end EvoMoranAsymptotics
