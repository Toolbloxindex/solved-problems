module

public import EvoMoranAsymptotics.Rounding

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Optimal

def margin (h : ℕ) : ℝ := 1 + 1/(h:ℝ)

structure Design (n : ℕ) (r B : ℝ) where
  h : ℕ
  height : 3 ≤ h
  s : ℕ → ℝ
  D : ℕ → ℝ
  k : ℕ → ℝ
  t : ℕ → ℝ
  large : ∀ i, i ≤ h+1 → 2 * h ≤ s i
  degree : ∀ i, i ≤ h+1 → 0 < D i
  step : ∀ i, i < h → s i ≤ s (i+1)
  scale : ∀ i, 0 < i → i < h → 8 * h ≤ s i / k i
  parts : ∀ i, i < h → 2 * h ≤ k i
  up : ∀ i, i < h → s (i+1) / k i = D i
  thin : ∀ i, i < h → h * (s i / k i) ≤ D (i+1)
  leaves : s 0 = k 0 ∧ s 1 = k 0 ∧ t 0 = 1
  bulk : s h = n
  fill : (∑ i ∈ range h, s i) + s (h+1) ≤ n / ((h:ℝ)+1)
  hub : D h = s (h+1) ∧ D (h+1) = n
  pos : ∀ i, i ≤ h+1 → 0 < t i
  grow : ∀ i, i ≤ h → r * t i < t (i+1)
  score : ∀ i, i ≤ h+1 → s i * t i ≤ B * D i
  drift : ∀ i, i < h →
    margin h ^ 14 * ((r * t (i+2) - t (i+1)) * (D (i+1) / D (i+2))) ≤
      (t (i+1) - r * t i) * ((s i / k i) / D i)

namespace Design
variable {B : ℝ} (p : Design n r B)
lemma h1 : (1:ℝ) ≤ p.h := by exact_mod_cast (show 1 ≤ p.h by have := p.height; omega)
lemma hp : (0:ℝ) < p.h := zero_lt_one.trans_le p.h1
lemma ep : 1 ≤ margin p.h := le_add_of_nonneg_right (by have := p.hp; positivity)
lemma epos : 0 < margin p.h := zero_lt_one.trans_le p.ep
lemma eu : margin p.h ≤ 2 := by unfold margin; linarith [(div_le_one p.hp).mpr p.h1]
lemma sp (i : ℕ) (hi : i ≤ p.h+1) : 0 < p.s i :=
  lt_of_lt_of_le (by have := p.hp; positivity) (p.large i hi)
lemma kp (i : ℕ) (hi : i < p.h) : 0 < p.k i :=
  lt_of_lt_of_le (by have := p.hp; positivity) (p.parts i hi)

structure Realizes (L : Tiles n) : Prop where
  height : L.h = p.h
  sizes : ∀ i, i ≤ p.h+1 → Near (margin p.h) (L.size i) (p.s i)
  parts : ∀ i, i < p.h → Near (margin p.h) (L.parts i) (p.k i)
  base : L.size 0 = L.parts 0 ∧ L.size 1 = L.parts 0

def rowSum := (∑ i ∈ range p.h, ⌊p.s i⌋₊) + ⌊p.s (p.h+1)⌋₊

lemma rowSum_bound : (p.rowSum : ℝ) ≤ n / ((p.h:ℝ)+1) := by
  apply le_trans _ p.fill
  unfold rowSum
  push_cast
  apply add_le_add _ (Nat.floor_le (p.sp _ le_rfl).le)
  exact sum_le_sum fun i hi => Nat.floor_le (p.sp i (by have := mem_range.mp hi; omega)).le

lemma allocate : ∃ L : Tiles n, p.Realizes L := by
  let s := fun i => if i = p.h then n-p.rowSum else ⌊p.s i⌋₊
  let k := fun i => ⌊p.k i⌋₊
  have hh := p.height
  have hp := p.hp
  have hn : (0:ℝ) < n := by rw [← p.bulk]; exact p.sp _ (Nat.le_succ p.h)
  have bd := (le_div_iff₀ (by positivity)).mp p.rowSum_bound
  have l : p.rowSum ≤ n := by
    exact_mod_cast (show (p.rowSum : ℝ) ≤ n by nlinarith)
  have a (i) (hi : i ≤ p.h+1) : Near (margin p.h) (s i) (p.s i) := by
    unfold s
    split
    next e =>
      rw [e,p.bulk,Nat.cast_sub l]
      refine ⟨hn, le_trans (sub_le_self _ (Nat.cast_nonneg _))
        (le_mul_of_one_le_left hn.le p.ep), ?_⟩
      unfold margin
      field_simp
      linarith
    next => exact Near.floor p.h1 (p.large i hi)
  have b (i) (hi : i < p.h) : Near (margin p.h) (k i) (p.k i) :=
    Near.floor p.h1 (p.parts i hi)
  have sp (i) (hi : i ≤ p.h+1) : 0 < s i := by exact_mod_cast (a i hi).left p.epos
  have kp (i) (hi : i < p.h) : 0 < k i := by exact_mod_cast (b i hi).left p.epos
  have base : s 0 = k 0 ∧ s 1 = k 0 := by
    simp [s,k,show 0 ≠ p.h by omega,show 1 ≠ p.h by omega,p.leaves.1,p.leaves.2.1]
  have cov (i) (hi : i < p.h) : k i ≤ s (i+1) := by
    by_cases e : i = 0
    · rw [e,base.2]
    have z := (le_div_iff₀ (p.kp i hi)).mp (p.scale i (by omega) hi)
    have m := (a (i+1) (by omega)).lo
    have d := (b i hi).hi
    have u := mul_le_mul_of_nonneg_right p.eu (p.kp i hi).le
    have v := mul_le_mul_of_nonneg_right p.eu (Nat.cast_nonneg (α := ℝ) (s (i+1)))
    exact_mod_cast (show (k i:ℝ) ≤ s (i+1) by
      linarith only [z,p.step i hi,m,d,u,v,mul_le_mul_of_nonneg_right p.h1 (p.kp i hi).le])
  have sum : ∑ i ∈ range (p.h+2), s i = n := by
    rw [sum_range_succ,sum_range_succ]
    have e : ∑ i ∈ range p.h, s i = ∑ i ∈ range p.h, ⌊p.s i⌋₊ :=
      sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne
    rw [e]
    simp only [s,ite_true,Nat.succ_ne_self,ite_false]
    unfold rowSum at *
    omega
  have card : Fintype.card (Fin n) = Fintype.card (Σ i : Fin (p.h+2), Fin (s i.val)) := by
    simp only [Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_eq_sum_range s,sum]
  exact ⟨⟨p.h,s,sp,k,kp,cov,Fintype.equivOfCardEq card⟩,rfl,a,b,base⟩

end Design
end Optimal
end EvoMoranAsymptotics
