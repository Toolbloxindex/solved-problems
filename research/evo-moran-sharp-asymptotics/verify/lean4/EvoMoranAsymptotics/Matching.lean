module

public import EvoMoranAsymptotics.Extinction
public import EvoMoranAsymptotics.ScaleChoice
public import EvoMoranAsymptotics.CutMeans

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
open Real Filter
open EvoMoranAsymptotics.Amplifier.Frame Spectrum

def largeError (r : ℝ) (m : ℕ) := errorFactor r m * 256
def capacityFactor : ℝ := 2000*102

lemma estimates (hr : 1 < r) {j : ℕ} (hj : 1 ≤ j) (ha : Adequate r (2^j)) :
    ∀ᶠ B : ℕ in atTop, ∀ n : ℕ, B^2*(B+3) ≤ n →
      let G := network B n
      16 ≤ n ∧ Valid G ∧ extinction G r ≤ largeError r (2^j) / B ∧
        GoodCuts G (capacityFactor * B^2) := by
  obtain ⟨i,hi⟩ := eventually_atTop.1 (frame_estimate hr (Nat.one_le_pow j 2 (by decide)) ha)
  filter_upwards [eventually_ge_atTop (32*8^j),eventually_ge_atTop (256*i),
    eventually_ge_atTop 512] with B hb hu hw
  intro n hn G
  have nn : 16 ≤ n := (by omega : 16 ≤ B).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < B+3)).trans hn))
  let b := width (layers B)
  have t : 32*b ≤ B ∧ B ≤ 256*b := limits (by omega)
  have jp : i ≤ b := by omega
  have bp : 2 ≤ b := by omega
  obtain ⟨F,e⟩ := network_spec hj hb bp hn
  unfold G
  rw [e]
  have h := F.valid (by omega)
  obtain ⟨l,u⟩ := hi b jp F (by omega)
  have ep := factor_positive hr (2^j)
  refine ⟨nn,h,l.trans ?_,?_⟩
  · have s : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have q : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [largeError,div_le_div_iff₀ q s,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast t.2) ep.le
  · intro S hs
    apply (u S hs).trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => conduct_nonneg _ _ _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show b ≤ B by omega)) _

/-- Uniform in order and in the parameter, which may grow arbitrarily slowly.
The graph is the same at all fitnesses. -/
theorem matching_amplifiers (hr : 1 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      ∀ n : ℕ, B^2*(B+3) ≤ n →
        let G := network B n
        let L := (n:ℝ)*B^2*log n
        Valid G ∧ (c/B ≤ extinction G r ∧ extinction G r ≤ C/B) ∧
        (c*L ≤ absTime G r ∧ absTime G r ≤ C*L) ∧
        (c*L ≤ fixTime G r ∧ fixTime G r ≤ C*L) := by
  obtain ⟨j,hj,ha⟩ := enough hr
  have hp : 0 < largeError r (2^j) :=
    mul_pos (factor_positive hr _) (by norm_num)
  have kp : 0 < capacityFactor := by unfold capacityFactor; positivity
  obtain ⟨c,C,cp,Cp,t⟩ := time_pair hr hp kp
  refine ⟨c,C,cp,Cp,eventually_atTop.mp ?_⟩
  filter_upwards [estimates hr hj ha,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * largeError r (2^j)))]
    with B u bp hb
  intro n hn
  obtain ⟨nn,h,l,k⟩ := u n hn
  exact ⟨h,t h nn bp hb l k⟩
end Amplifier

end EvoMoranAsymptotics
