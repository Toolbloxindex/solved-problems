module

public import EvoMoranAsymptotics.Assembly
public import Mathlib.Data.Nat.Log

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
open Spectrum

def layers (B : ℕ) := Nat.log 8 (B / 32)

lemma growth (l : ℕ) : width l = 8^l := by
  rw [width,pow_mul]
  rfl

lemma limits {B : ℕ} (h : 32 ≤ B) :
    32 * width (layers B) ≤ B ∧ B ≤ 256 * width (layers B) := by
  rw [growth,layers]
  have u := Nat.pow_log_le_self 8 (show B / 32 ≠ 0 by omega)
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 8) (B / 32)
  rw [pow_succ] at a
  omega

lemma fits {B : ℕ} (h : 32 ≤ B) (hn : B^2*(B+3) ≤ n) : bundle (width (layers B)) ≤ n := by
  have a := (limits h).1
  apply le_trans _ hn
  rw [bundle,mul_comm (B^2)]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

lemma available {B j : ℕ} (h : 32 * 8^j ≤ B) (hj : 1 ≤ j) :
    ∃ t : Fin (layers B + 1), ratio t = 2^j := by
  have e : j ≤ layers B :=
    Nat.le_log_of_pow_le (by decide : 1 < 8) ((Nat.le_div_iff_mul_le (by decide)).mpr
      (by rw [mul_comm]; exact h))
  refine ⟨⟨layers B - j + 1,by omega⟩,?_⟩
  unfold ratio cut
  congr 1
  change layers B - (layers B - j + 1 - 1) = j
  omega

/-- All edge choices are independent of fitness. -/
def network (B n : ℕ) : Graph n :=
  if h : 2 ≤ width (layers B) ∧ bundle (width (layers B)) ≤ n
  then (blueprint 0 h.1 h.2).graph else ⊤

lemma network_spec {B j : ℕ} (hj : 1 ≤ j) (h : 32 * 8^j ≤ B)
    (hb : 2 ≤ width (layers B)) (hn : B^2*(B+3) ≤ n) :
    let b := width (layers B)
    let X := Site (n / bundle b) (layers B)
    ∃ F : Frame X (Wire X b (n % bundle b)) n (2^j) b, network B n = F.graph := by
  have p := Nat.one_le_pow j 8 (by decide)
  have w := fits (show 32 ≤ B by omega) hn
  obtain ⟨t,ht⟩ := available h hj
  rw [network,dite_eq_left ⟨hb,w⟩,← ht]
  exact ⟨blueprint t hb w,same_graph 0 t hb w⟩
end Amplifier

end EvoMoranAsymptotics
