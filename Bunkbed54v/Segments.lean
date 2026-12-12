module

public import Bunkbed54v.Coordinates
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Interpretation of the determinant tests in the real plane. -/
namespace Bunkbed.Planar.Drawing

abbrev Point := ℝ × ℝ

def point (v : Vertex) : Point := (x v, y v)

def mix (p q : Point) (t : ℝ) : Point :=
  ((1-t)*p.1 + t*q.1, (1-t)*p.2 + t*q.2)

def interior (e : Arc) : Set Point :=
  {p | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = mix (point e.1) (point e.2) t}

def area (e : Arc) (p : Point) :=
  ((point e.2).1 - (point e.1).1) * (p.2 - (point e.1).2) -
  ((point e.2).2 - (point e.1).2) * (p.1 - (point e.1).1)

theorem area_vertex (e : Arc) (v : Vertex) :
    area e (point v) = (cyc e.1 e.2 v : ℝ) - (cyc e.2 e.1 v : ℝ) := by
  simp only [area,point,cyc,Nat.cast_add,Nat.cast_mul]
  ring

theorem area_mix (e : Arc) (p q : Point) (t : ℝ) :
    area e (mix p q t) = (1-t) * area e p + t * area e q := by
  unfold mix area
  dsimp
  ring

theorem area_line {e : Arc} {p : Point} (h : p ∈ interior e) : area e p = 0 := by
  obtain ⟨t,_,_,rfl⟩ := h
  rw [area_mix]
  unfold area
  ring

theorem area_rev (e : Arc) (p : Point) : area e.swap p = -area e p := by
  simp only [area,Prod.fst_swap,Prod.snd_swap]
  ring

theorem area_pos {e f : Arc} {p : Point} (hc : onSide e f = true) (hp : p ∈ interior f) :
    0 < area e p := by
  obtain ⟨t,ht,hu,rfl⟩ := hp
  have ht' := sub_pos.mpr hu
  rw [area_mix,area_vertex,area_vertex]
  simp only [onSide,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨a,b⟩,c|c⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' (sub_pos.mpr (Nat.cast_lt.mpr c)))
      (mul_nonneg ht.le (sub_nonneg.mpr (Nat.cast_le.mpr b)))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht'.le (sub_nonneg.mpr (Nat.cast_le.mpr a)))
      (mul_pos ht (sub_pos.mpr (Nat.cast_lt.mpr c)))

theorem disjoint_of_check {e f : Arc} (hne : e ≠ f) (h : separate e f = true) :
    Disjoint (interior e) (interior f) := by
  rw [Set.disjoint_left]
  intro p he hf
  have a := area_line he
  have b := area_line hf
  simp only [separate,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (((h|h)|h)|h)|h
  · exact (area_pos h hf).ne' a
  · have c := area_pos h hf
    rw [area_rev,a,neg_zero] at c
    exact lt_irrefl _ c
  · exact (area_pos h he).ne' b
  · have c := area_pos h he
    rw [area_rev,b,neg_zero] at c
    exact lt_irrefl _ c
  · exact hne h

theorem injective : Function.Injective point := by
  intro a b e
  have ha : x a = x b := Nat.cast_injective (R := ℝ) (congrArg Prod.fst e)
  have hb : y a = y b := Nat.cast_injective (R := ℝ) (congrArg Prod.snd e)
  have hc := List.all_eq_true.mp (List.all_eq_true.mp distinct a (mem_vertices a)) b (mem_vertices b)
  simpa [ha,hb] using hc

end Bunkbed.Planar.Drawing
