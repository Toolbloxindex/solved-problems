module

public import EvoMoranAsymptotics.OptimalSizes
public import EvoMoranAsymptotics.TileBound

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Optimal
variable {h i : ℕ}

namespace Ready
variable (d : Ready n r h)
include d

lemma next_degree (hi : i < h) :
    volumeAt r n h (i+1) * W r h (i+1) ≤ width r n h (i+2) := by
  rcases (show i+1 ≤ h from hi).eq_or_lt with g|g
  · rw [show i+2 = h+1 by omega,g,d.toDepth.order_eq,
      show width r n h (h+1) = n by simp [width]]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (W_top d.fit d.toDepth.hp)
  · rw [Depth.ws g]

lemma drift (hi : i < h) :
    margin h ^ 14 * ((r * τ r h (i+2) - τ r h (i+1)) *
      (width r n h (i+1) / width r n h (i+2))) ≤
      (τ r h (i+1) - r * τ r h i) *
        (rows r n h i / groups r n h i / width r n h i) := by

  have w := d.toDepth.wp i
  have v := volume_pos r n h i
  have u := volume_pos r n h (i+1)
  have z := d.toDepth.wp (i+2)
  have e : rows r n h i / groups r n h i / width r n h i =
      volumeAt r n h i / volumeAt r n h (i+1) := by
    rw [proportion hi]
    field_simp
  have a := sub_pos.mpr (τ_grow d.fit d.toDepth.hp i)
  have b := W_step d.fit hi
  rw [e,Depth.ws hi]
  simp only [← mul_div_assoc]
  rw [div_le_div_iff₀ z u]
  have c := mul_le_mul_of_nonneg_left (d.next_degree hi) (mul_pos a v).le
  linarith only [c,mul_le_mul_of_nonneg_right b (mul_pos v u).le]

def design (d : Ready n r h) : Design n r (C r * M r h) where
  h := h
  height := d.height
  s := rows r n h
  D := width r n h
  k := groups r n h
  t := τ r h
  large := fun _ hi => d.large hi
  degree := fun i _ => d.toDepth.wp i
  step := fun i hi => by
    rw [rows,ite_eq_left hi.le,rows,ite_eq_left (show i+1 ≤ h from hi)]
    exact d.toDepth.next hi
  scale := fun _ a hi => d.space a hi
  parts := fun _ hi => d.cover hi
  up := fun _ hi => count hi
  thin := fun _ hi => d.thin hi
  leaves := by
    have hh := d.height
    simp [rows,groups,show 1 ≤ h by omega,width,τ,volumeAt]
  bulk := by rw [rows,ite_eq_left le_rfl,d.toDepth.order_eq]
  fill := d.total
  hub := by simp [rows,width]
  pos := fun i _ => τ_pos r h i
  grow := fun i _ => τ_grow d.fit d.toDepth.hp i
  score := fun _ hi => d.toDepth.score_bound hi
  drift := fun _ hi => d.drift hi

theorem finite_upper (hn : 2 ≤ n) :
    ∃ G : Graph n, G.Connected ∧ n * rho G r ≤ ((h:ℝ)+2) * (32*(C r * M r h)) :=
  d.design.realize hn d.fit

end Ready
end Optimal

end EvoMoranAsymptotics
