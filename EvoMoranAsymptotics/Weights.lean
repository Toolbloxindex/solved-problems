module

public import EvoMoranAsymptotics.FrameBounds
public import EvoMoranAsymptotics.ProductTest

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

open Real
def seed (r : ℝ) (m : ℕ) := fraction ((r-1)/2) / (4*102*202*((m:ℝ)^3+1))

def stake (r : ℝ) (m : ℕ) := seed r m / 8

def bets (r : ℝ) (v : Fin n) :=
  match F.coord.symm v with
  | .inl _ => seed r m / b
  | .inr (.inl x) => if F.active x then (r-1)/2 else 0
  | .inr (.inr _) => stake r m * b

@[simp] lemma bet_gate (r : ℝ) (x : X) : F.bets r (F.gate x) = seed r m / b :=
  by simp [bets,gate]

@[simp] lemma bet_core (r : ℝ) (x : X) : F.bets r (F.core x) = if F.active x then (r-1)/2 else 0 :=
  by simp [bets,core]

@[simp] lemma bet_low (r : ℝ) (y : Y) : F.bets r (F.low y) = stake r m * b :=
  by simp [bets,low]

lemma seed_bounds (hr : 1 < r) (m : ℕ) : 0 < seed r m ∧ seed r m ≤ 1 := by
  have p := sub_pos.mpr hr
  have q : fraction ((r-1)/2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  unfold seed
  refine ⟨by unfold fraction; positivity, (div_le_one (by positivity)).mpr ?_⟩
  linarith [show 0 ≤ (m:ℝ)^3 by positivity]

lemma stake_pos (hr : 1 < r) (m : ℕ) : 0 < stake r m := div_pos (seed_bounds hr m).1 (by norm_num)

lemma bets_nn (hr : 1 < r) : 0 ≤ F.bets r := by
  intro v
  change 0 ≤ F.bets r v
  rcases F.cases v with ⟨x,rfl⟩|⟨x,rfl⟩|⟨y,rfl⟩
  · rw [bet_gate]; exact div_nonneg (seed_bounds hr m).1.le (Nat.cast_nonneg _)
  · rw [bet_core]; split <;> linarith
  · rw [bet_low]; exact mul_nonneg (stake_pos hr m).le (Nat.cast_nonneg _)

lemma bets_max (hr : 1 < r) (v : Fin n) : F.bets r v ≤ r*b := by
  have a : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := F.bp; omega)
  have w := le_mul_of_one_le_right (zero_lt_one.trans hr).le a
  have e := (seed_bounds hr m).2
  rcases F.cases v with ⟨x,rfl⟩|⟨x,rfl⟩|⟨y,rfl⟩
  · rw [bet_gate]
    exact ((div_le_one (by linarith)).mpr (e.trans a)).trans (hr.le.trans w)
  · rw [bet_core]; split <;> linarith
  · rw [bet_low,stake]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

lemma low_profit (hr : 1 < r) (y : Y) (w : Fin n) :
    0 ≤ profit F.graph r (F.bets r) (F.low y) w := by
  unfold profit
  by_cases a : F.graph.Adj (F.low y) w
  · obtain ⟨x,rfl⟩ := F.mem_low a
    rw [arrow,ite_eq_left a,arrow,ite_eq_left a.symm,bet_low,bet_gate]
    have bp : (0:ℝ) < b := by have := F.bp; positivity
    have e : (b:ℝ)^2 ≤ deg F.graph (F.gate x) :=
      (F.gate_bounds x).1
    have sp := (seed_bounds hr m).1
    have u : seed r m ≤ b := (seed_bounds hr m).2.trans
      (by exact_mod_cast (show 1 ≤ b by have := F.bp; omega))
    have z : seed r m / b ≤ 1 := (div_le_one bp).mpr u
    have t : seed r m / b / 2 ≤ fraction (seed r m / b) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    apply sub_nonneg.mpr
    apply (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) e)
      (mul_nonneg (stake_pos hr m).le bp.le)).trans
    apply le_trans _ (mul_le_mul (one_div_le_one_div_of_le (F.positive _) (F.low_bounds y).2)
      (t.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ seed r m / b / 2).trans t) hr.le))
      (by positivity) (one_div_pos.mpr (F.positive _)).le)
    unfold stake
    field_simp
    linarith
  · rw [arrow,ite_eq_right a,arrow,ite_eq_right (mt SimpleGraph.Adj.symm a),zero_mul,zero_mul,sub_zero]

lemma core_gain (hr : 1 < r) : 0 < r * fraction ((r-1)/2) - (r-1)/2 := by
  have p := sub_pos.mpr hr
  rw [fraction,← mul_div_assoc,sub_pos,lt_div_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos p]

def Adequate (r : ℝ) (m : ℕ) :=
  4*((r-1)/2) ≤ m * (r * fraction ((r-1)/2) - (r-1)/2)

lemma enough (hr : 1 < r) : ∃ j : ℕ, 1 ≤ j ∧ Adequate r (2^j) := by
  have p := core_gain hr
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt
    (4*((r-1)/2) / (r * fraction ((r-1)/2) - (r-1)/2)) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ p] at h
  refine ⟨j+1,by omega,?_⟩
  unfold Adequate
  push_cast
  exact h.le.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) p.le)

end Frame
end Amplifier

end EvoMoranAsymptotics
