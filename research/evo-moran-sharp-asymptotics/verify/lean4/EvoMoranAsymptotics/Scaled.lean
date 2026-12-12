module

public import EvoMoranAsymptotics.LayerGraph

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

structure Scaled (L : Layers n) (B C M : ℕ) : Prop where
  bpos : 0 < B
  cpos : 0 < C
  mlarge : B * (B*C) ≤ M
  widths : ∀ i, L.width i = (B*C)^i
  backs : ∀ i, L.back i = B * (B*C)^i
  rows : ∀ i, i ≤ L.h → L.size i = M * C^L.h * B^i
  hubs : B * (B*C)^L.h ≤ L.size (L.h+1) ∧ L.size (L.h+1) ≤ 2 * (B * (B*C)^L.h)

namespace Scaled
variable {L : Layers n} {B C M : ℕ} (p : Scaled L B C M)
include p

lemma small_up {v : Fin n} {i : ℕ} (hv : L.level v = i) (hi : i ≤ L.h) :
    B * (B*C)^i ≤ (L.up v).card ∧ (L.up v).card ≤ 2 * (B * (B*C)^i) := by
  rcases hi.eq_or_lt with e|e
  · rw [e] at hv ⊢
    rw [L.bulk_degree hv]
    exact p.hubs
  rw [L.up_card hv e,p.backs]
  omega

lemma degree_regular {v : Fin n} {i : ℕ} (hv : L.level v = i) (hi : i ≤ L.h) :
    B * (B*C)^i ≤ L.graph.degree v ∧ L.graph.degree v ≤ 3 * (B * (B*C)^i) := by
  have a := p.small_up hv hi
  have b : (L.down v).card ≤ B * (B*C)^i := by
    cases i with
    | zero => simp [(L.ends v).1 hv]
    | succ i =>
      rw [L.down_card hv (by omega),p.widths]
      exact le_trans (Nat.pow_le_pow_right (Nat.mul_pos p.bpos p.cpos) (Nat.le_succ i))
        (Nat.le_mul_of_pos_left _ p.bpos)
  rw [L.degree]
  omega

lemma bulk_size : L.size L.h = M * (B*C)^L.h := by
  rw [p.rows _ le_rfl,mul_pow]
  ring

lemma degree_lower {v : Fin n} {i : ℕ} (hv : L.level v = i) :
    B * (B*C)^i ≤ L.graph.degree v := by
  have a := L.level_le v
  by_cases e : i ≤ L.h
  · exact (p.degree_regular hv e).1
  have eq : i = L.h+1 := by omega
  rw [eq] at hv ⊢
  rw [L.hub_degree hv,p.bulk_size,pow_succ',← mul_assoc]
  exact Nat.mul_le_mul_right _ p.mlarge

lemma bottom (hh : 0 < L.h) {v : Fin n} (hv : L.level v = 0) : L.graph.degree v = B := by
  rw [L.degree,(L.ends v).1 hv,card_empty,add_zero]
  rw [L.up_card hv hh,p.backs,pow_zero,mul_one]

lemma pressure_up (h : Valid L.graph) {v : Fin n} {i : ℕ} (hv : L.level v = i)
    (hi : i ≤ L.h) : L.pressure (L.up v) ≤ 2 / ((B : ℝ) * C) := by
  have bp : (0:ℝ) < B := by exact_mod_cast p.bpos
  have cp : (0:ℝ) < C := by exact_mod_cast p.cpos
  have d (w) (hw : w ∈ L.up v) :
      (B:ℝ) * (B*C)^(i+1) ≤ deg L.graph w ∧ deg L.graph w ≤ n := by
    constructor
    · unfold deg
      exact_mod_cast p.degree_lower ((L.mem_up.mp hw).1.trans (congrArg (· + 1) hv))
    · unfold deg
      exact_mod_cast (show L.graph.degree w ≤ n by simpa using
        (L.graph.degree_lt_card_verts w).le)
  apply le_trans (L.pressure_bounds h _ (by positivity) d).2
  have bd : ((L.up v).card : ℝ) ≤ 2 * (B * ((B:ℝ)*C)^i) := by
    exact_mod_cast (p.small_up hv hi).2
  rw [pow_succ]
  apply le_trans (div_le_div_of_nonneg_right bd (by positivity))
  exact le_of_eq (by field_simp)

lemma pressure_down (h : Valid L.graph) {v : Fin n} {i : ℕ} (hv : L.level v = i+1)
    (hi : i < L.h) : 1 / (3 * (B:ℝ)) ≤ L.pressure (L.down v) := by
  have bp : (0:ℝ) < B := by exact_mod_cast p.bpos
  have cp : (0:ℝ) < C := by exact_mod_cast p.cpos
  have d (w) (hw : w ∈ L.down v) :
      (B:ℝ) * (B*C)^i ≤ deg L.graph w ∧ deg L.graph w ≤ 3 * (B * ((B:ℝ)*C)^i) := by
    have e := (L.mem_down.mp hw).1
    unfold deg
    exact_mod_cast p.degree_regular (by omega : L.level w = i) hi.le
  apply le_trans _ (L.pressure_bounds h _ (by positivity) d).1
  rw [L.down_card hv hi,p.widths]
  push_cast
  exact le_of_eq (by field_simp)

end Scaled

end EvoMoranAsymptotics
