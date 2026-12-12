module

public import EvoMoranAsymptotics.Tiles

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Optimal

structure Near (e x y : ℝ) : Prop where
  pos : 0 < y
  hi : x ≤ e*y
  lo : y ≤ e*x

namespace Near
variable {e f x y z w : ℝ}

lemma left (h : Near e x y) (he : 0 < e) : 0 < x :=
  pos_of_mul_pos_right (h.pos.trans_le h.lo) he.le

lemma widen (h : Near e x y) (he : 0 < e) (hf : e ≤ f) : Near f x y :=
  ⟨h.pos,h.hi.trans (by gcongr; exact h.pos.le),h.lo.trans
    (mul_le_mul_of_nonneg_right hf (h.left he).le)⟩

lemma refl (he : 1 ≤ e) (hy : 0 < y) : Near e y y :=
  ⟨hy,le_mul_of_one_le_left hy.le he,le_mul_of_one_le_left hy.le he⟩

lemma trans (h : Near e x y) (k : Near f y z) (he : 0 < e) (hf : 0 < f) :
    Near (e*f) x z := by
  refine ⟨k.pos, h.hi.trans ?_, k.lo.trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left k.hi he.le
  · rw [mul_comm e f,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.lo hf.le

lemma div (h : Near e x y) (k : Near f z w) (he : 0 < e) (hf : 0 < f) :
    Near (e*f) (x/z) (y/w) := by
  have zp := k.left hf
  have wp := k.pos
  have xp := h.left he
  have yp := h.pos
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    linarith only [mul_le_mul h.hi k.lo wp.le (by positivity)]
  · field_simp
    linarith only [mul_le_mul h.lo k.hi zp.le (by positivity)]

lemma unit {H : ℝ} (hh : 1 ≤ H) (hy : 2*H ≤ y) (a : x ≤ y+1) (b : y ≤ x+1) :
    Near (1+1/H) x y := by
  have hp := zero_lt_one.trans_le hh
  refine ⟨by linarith,?_,?_⟩ <;> field_simp <;> nlinarith

lemma floor {H : ℝ} (hh : 1 ≤ H) (hy : 2*H ≤ y) :
    Near (1+1/H) ⌊y⌋₊ y :=
  unit hh hy (by linarith [Nat.floor_le (show 0 ≤ y by linarith)])
    (Nat.lt_floor_add_one _).le

lemma bucket {H : ℝ} (hh : 1 ≤ H) {s k m : ℕ} (hk : 0 < k)
    (a : s/k ≤ m) (b : m ≤ s/k+1) (hy : 2*H ≤ (s:ℝ)/k) :
    Near (1+1/H) m ((s:ℝ)/k) := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  apply unit hh hy
  · rw [← sub_le_iff_le_add,le_div_iff₀ kp]
    have z := (Nat.mul_le_mul_right k b).trans (show (s/k+1)*k ≤ s+k by
      rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self s k) _)
    have d : (m:ℝ)*k ≤ s+k := by exact_mod_cast z
    linarith
  · rw [div_le_iff₀ kp]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_of_le a)).le

lemma counts {H : ℝ} (hh : 1 ≤ H) {s k m : ℕ} (hk : 0 < k)
    (a : s/k ≤ m) (b : m ≤ s/k+1)
    (u : Near (1+1/H) s x) (v : Near (1+1/H) k y) (z : 8*H ≤ x/y) :
    Near ((1+1/H)^3) m (x/y) := by
  let E := 1+1/H
  have hp := zero_lt_one.trans_le hh
  have ep : 0 < E := by unfold E; positivity
  have eu : E ≤ 2 := by unfold E; linarith [(div_le_one hp).mpr hh]
  have q := u.div v ep ep
  have p := q.left (by positivity)
  have w : 2*H ≤ (s:ℝ)/k := by
    have d : E*E ≤ 4 := by nlinarith
    linarith only [z,q.lo,mul_le_mul_of_nonneg_right d p.le]
  rw [show (1+1/H)^3 = E*(E*E) by unfold E; ring]
  exact (bucket hh hk a b w).trans q ep (by positivity)

end Near
end Optimal

end EvoMoranAsymptotics
