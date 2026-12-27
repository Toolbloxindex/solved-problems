module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Merging Lemma, Six-Orbit SOS Decomposition, and Universal Degree-6 Inequality

This module establishes the sharp homogeneous symmetric inequality over `ℤ`:
`∑ i ∈ s, f i ^ 6 + 726 * e_3(f^2) ≤ (∑ i ∈ s, f i) ^ 6`
for every finite index set `s` and nonnegative integer weights `f : ι → ℤ`, together
with its exact equality characterization (Proposition 7 of the manuscript).
-/

@[expose] public section

namespace CzabarkaDaryTree

section Sums

variable {ι : Type*}

/-- First power sum `∑ i ∈ s, f i`. -/
def sum1 (s : Finset ι) (f : ι → ℤ) : ℤ :=
  ∑ i ∈ s, f i

/-- Sixth power sum `∑ i ∈ s, f i ^ 6`. -/
def sum6 (s : Finset ι) (f : ι → ℤ) : ℤ :=
  ∑ i ∈ s, f i ^ 6

/-- `k`-th elementary symmetric polynomial evaluated at squared weights `f i ^ 2`. -/
def eSq (k : ℕ) (s : Finset ι) (f : ι → ℤ) : ℤ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i ^ 2

theorem sum1_congr {s : Finset ι} {f g : ι → ℤ} (h : ∀ i ∈ s, f i = g i) :
    sum1 s f = sum1 s g :=
  Finset.sum_congr rfl h

theorem sum6_congr {s : Finset ι} {f g : ι → ℤ} (h : ∀ i ∈ s, f i = g i) :
    sum6 s f = sum6 s g :=
  Finset.sum_congr rfl (fun i hi => by rw [h i hi])

theorem eSq_congr {k : ℕ} {s : Finset ι} {f g : ι → ℤ} (h : ∀ i ∈ s, f i = g i) :
    eSq k s f = eSq k s g := by
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have hsub : t ⊆ s := (Finset.mem_powersetCard.mp ht).1
  exact Finset.prod_congr rfl (fun i hi => by rw [h i (hsub hi)])

theorem eSq_zero (s : Finset ι) (f : ι → ℤ) : eSq 0 s f = 1 := by
  simp [eSq]

theorem eSq_one (s : Finset ι) (f : ι → ℤ) : eSq 1 s f = ∑ i ∈ s, f i ^ 2 := by
  unfold eSq
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

theorem eSq_eq_zero_of_card_lt {k : ℕ} {s : Finset ι} (h : s.card < k) (f : ι → ℤ) :
    eSq k s f = 0 := by
  simp [eSq, Finset.powersetCard_eq_empty.mpr h]

theorem eSq_insert [DecidableEq ι] {x : ι} {s : Finset ι} (hx : x ∉ s) (k : ℕ) (f : ι → ℤ) :
    eSq (k + 1) (insert x s) f = eSq (k + 1) s f + f x ^ 2 * eSq k s f := by
  unfold eSq
  rw [Finset.powersetCard_succ_insert hx, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl (fun t ht => ?_)
      have hxt : x ∉ t := fun hmem => hx ((Finset.mem_powersetCard.mp ht).1 hmem)
      rw [Finset.prod_insert hxt]
    · intro t₁ ht₁ t₂ ht₂ hEq
      have hx₁ : x ∉ t₁ := fun hmem => hx ((Finset.mem_powersetCard.mp ht₁).1 hmem)
      have hx₂ : x ∉ t₂ := fun hmem => hx ((Finset.mem_powersetCard.mp ht₂).1 hmem)
      have h1 := congrArg (fun u => u.erase x) hEq
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using h1
  · rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have hx₁ : x ∉ t := fun hmem => hx ((Finset.mem_powersetCard.mp ht₁).1 hmem)
    rcases Finset.mem_image.mp ht₂ with ⟨u, _, rfl⟩
    exact hx₁ (Finset.mem_insert_self x u)

theorem two_mul_eSq_two [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    2 * eSq 2 s f = ∑ i ∈ s, f i ^ 2 * ∑ j ∈ s.erase i, f j ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [eSq_eq_zero_of_card_lt (by simp) f]
    simp
  | @insert x s hx ih =>
    rw [eSq_insert hx 1 f, eSq_one, Finset.sum_insert hx, Finset.erase_insert hx]
    have hsplit :
        ∑ i ∈ s, f i ^ 2 * ∑ j ∈ (insert x s).erase i, f j ^ 2 =
          f x ^ 2 * (∑ i ∈ s, f i ^ 2) + ∑ i ∈ s, f i ^ 2 * ∑ j ∈ s.erase i, f j ^ 2 := by
      have hterm : ∀ i ∈ s,
          f i ^ 2 * ∑ j ∈ (insert x s).erase i, f j ^ 2 =
            f x ^ 2 * f i ^ 2 + f i ^ 2 * ∑ j ∈ s.erase i, f j ^ 2 := by
        intro i hi
        have hxi : x ≠ i := fun hEq => hx (hEq ▸ hi)
        rw [Finset.erase_insert_of_ne hxi,
          Finset.sum_insert (fun h => hx (Finset.mem_of_mem_erase h))]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, ← ih]
    ring

theorem eSq_three_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ι → ℤ) :
    eSq 3 ({a, b, c} : Finset ι) f = f a ^ 2 * f b ^ 2 * f c ^ 2 := by
  have ha : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset ι) := by simp [hbc]
  rw [eSq_insert ha 2 f, eSq_eq_zero_of_card_lt (by simp [hbc]) f,
    eSq_insert hb 1 f, eSq_eq_zero_of_card_lt (by simp) f, eSq_one, Finset.sum_singleton]
  ring

theorem sum1_nonneg {s : Finset ι} {f : ι → ℤ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ sum1 s f :=
  Finset.sum_nonneg hf

theorem eSq_nonneg (k : ℕ) {s : Finset ι} {f : ι → ℤ} :
    0 ≤ eSq k s f :=
  Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))

end Sums

/-! ### Lemma 2: Pairwise Merging Lemma (`s.card >= 4`) -/

section Merging

variable {ι : Type*} [DecidableEq ι]

/-- **Lemma 2 (Merging Lemma).**
Given `s` with `|s| >= 4` and nonnegative weights `f : ι → ℤ`, coalescing the two
smallest elements `p, q ∈ s` into `p` with weight `f p + f q` produces a set `s'`
of cardinality `|s| - 1` and nonnegative weights `f'` with identical sum,
nondecreasing `sum6` (strictly increasing if `f p > 0`), and nondecreasing `eSq 3`. -/
theorem merging_lemma {s : Finset ι} (hs : 4 ≤ s.card) (f : ι → ℤ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∃ (p q : ι), p ∈ s ∧ q ∈ s ∧ p ≠ q ∧
      (∀ i ∈ s, f p ≤ f i) ∧
      (∀ i ∈ s.erase p, f q ≤ f i) ∧
      let R := (s.erase p).erase q
      let s' := insert p R
      let f' := Function.update f p (f p + f q)
      s'.card = s.card - 1 ∧
      (∀ i ∈ s', 0 ≤ f' i) ∧
      sum1 s' f' = sum1 s f ∧
      sum6 s' f' - sum6 s f = (f p + f q) ^ 6 - f p ^ 6 - f q ^ 6 ∧
      0 ≤ sum6 s' f' - sum6 s f ∧
      (0 < f p → 0 < sum6 s' f' - sum6 s f) ∧
      eSq 3 s' f' - eSq 3 s f = f p * f q * (2 * eSq 2 R f - f p * f q * eSq 1 R f) ∧
      0 ≤ eSq 3 s' f' - eSq 3 s f ∧
      sum6 s f + 726 * eSq 3 s f ≤ sum6 s' f' + 726 * eSq 3 s' f' ∧
      (0 < f p → sum6 s f + 726 * eSq 3 s f < sum6 s' f' + 726 * eSq 3 s' f') := by
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image s f hs_ne
  have hs1_card : (s.erase p).card = s.card - 1 := Finset.card_erase_of_mem hp_mem
  have hs1_ne : (s.erase p).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q, hq_mem1, hq_min⟩ := Finset.exists_min_image (s.erase p) f hs1_ne
  have hqp : q ≠ p := Finset.ne_of_mem_erase hq_mem1
  have hq_mem : q ∈ s := Finset.mem_of_mem_erase hq_mem1
  let R : Finset ι := (s.erase p).erase q
  let s' : Finset ι := insert p R
  let f' : ι → ℤ := Function.update f p (f p + f q)
  have hp_not_R : p ∉ R := fun h => (Finset.notMem_erase p s) (Finset.mem_of_mem_erase h)
  have hq_not_R : q ∉ R := Finset.notMem_erase q (s.erase p)
  have hp_not_qR : p ∉ insert q R := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hqp.symm, hp_not_R⟩
  have hR_sub : R ⊆ s := fun i hi => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hR_card : R.card = s.card - 2 := by
    change ((s.erase p).erase q).card = s.card - 2
    have := Finset.card_erase_of_mem hq_mem1
    omega
  have hs_eq : s = insert p (insert q R) := by
    have h1 : insert q R = s.erase p := Finset.insert_erase hq_mem1
    rw [h1, Finset.insert_erase hp_mem]
  have hs'_card : s'.card = s.card - 1 := by
    rw [Finset.card_insert_of_notMem hp_not_R, hR_card]
    omega
  have hfp_nn : 0 ≤ f p := hf p hp_mem
  have hfq_nn : 0 ≤ f q := hf q hq_mem
  have hpq_le : f p ≤ f q := hp_min q hq_mem
  have hf'_R : ∀ i ∈ R, f' i = f i := fun i hi =>
    Function.update_of_ne (fun hEq => hp_not_R (by rwa [← hEq])) _ f
  have hf'_p : f' p = f p + f q := Function.update_self p (f p + f q) f
  have hf'_nn : ∀ i ∈ s', 0 ≤ f' i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiR
    · rw [hf'_p]; linarith
    · rw [hf'_R i hiR]; exact hf i (hR_sub hiR)
  have hsum1 : sum1 s' f' = sum1 s f := by
    simp only [sum1, s']
    rw [Finset.sum_insert hp_not_R, hf'_p, Finset.sum_congr rfl hf'_R,
      hs_eq, Finset.sum_insert hp_not_qR, Finset.sum_insert hq_not_R]
    ring
  have hsum6_eq : sum6 s' f' - sum6 s f = (f p + f q) ^ 6 - f p ^ 6 - f q ^ 6 := by
    simp only [sum6, s']
    rw [Finset.sum_insert hp_not_R, hf'_p,
      Finset.sum_congr rfl (fun i hi => by rw [hf'_R i hi]),
      hs_eq, Finset.sum_insert hp_not_qR, Finset.sum_insert hq_not_R]
    ring
  have hsum6_exp :
      (f p + f q) ^ 6 - f p ^ 6 - f q ^ 6 =
        6 * f p ^ 5 * f q + 15 * f p ^ 4 * f q ^ 2 + 20 * f p ^ 3 * f q ^ 3 +
          15 * f p ^ 2 * f q ^ 4 + 6 * f p * f q ^ 5 := by ring
  have hsum6_nn : 0 ≤ sum6 s' f' - sum6 s f := by
    rw [hsum6_eq, hsum6_exp]
    positivity
  have hsum6_pos : 0 < f p → 0 < sum6 s' f' - sum6 s f := by
    intro hpos
    have hfq_pos : 0 < f q := lt_of_lt_of_le hpos hpq_le
    rw [hsum6_eq, hsum6_exp]
    positivity
  have heSq_s : eSq 3 s f =
      eSq 3 R f + (f p ^ 2 + f q ^ 2) * eSq 2 R f + f p ^ 2 * f q ^ 2 * eSq 1 R f := by
    conv_lhs => rw [hs_eq]
    rw [eSq_insert hp_not_qR 2 f, eSq_insert hq_not_R 2 f, eSq_insert hq_not_R 1 f]
    ring
  have heSq_s' : eSq 3 s' f' = eSq 3 R f + (f p + f q) ^ 2 * eSq 2 R f := by
    change eSq 3 (insert p R) f' = _
    rw [eSq_insert hp_not_R 2 f', hf'_p, eSq_congr hf'_R, eSq_congr hf'_R]
  have heSq_diff :
      eSq 3 s' f' - eSq 3 s f = f p * f q * (2 * eSq 2 R f - f p * f q * eSq 1 R f) := by
    rw [heSq_s', heSq_s]
    ring
  have h2e2 : f p * f q * eSq 1 R f ≤ 2 * eSq 2 R f := by
    rw [two_mul_eSq_two, eSq_one, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hiR => ?_)
    have hRerase_card : 1 ≤ (R.erase i).card := by
      have := Finset.card_erase_of_mem hiR
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (R.erase i).card)
    have hjR : j ∈ R := Finset.mem_of_mem_erase hj
    have hj_ge_q : f q ≤ f j := hq_min j (Finset.mem_of_mem_erase hjR)
    have hfj_sq : f p * f q ≤ f j ^ 2 := by nlinarith
    have hinner : f p * f q ≤ ∑ k ∈ R.erase i, f k ^ 2 := by
      calc
        f p * f q ≤ f j ^ 2 := hfj_sq
        _ ≤ ∑ k ∈ R.erase i, f k ^ 2 :=
          Finset.single_le_sum (f := fun k => f k ^ 2) (fun _ _ => sq_nonneg _) hj
    have hfi_sq : 0 ≤ f i ^ 2 := sq_nonneg (f i)
    have hmul := mul_le_mul_of_nonneg_left hinner hfi_sq
    linarith
  have heSq_nn : 0 ≤ eSq 3 s' f' - eSq 3 s f := by
    rw [heSq_diff]
    exact mul_nonneg (mul_nonneg hfp_nn hfq_nn) (by linarith)
  exact ⟨p, q, hp_mem, hq_mem, hqp.symm, hp_min, hq_min,
    hs'_card, hf'_nn, hsum1, hsum6_eq, hsum6_nn, hsum6_pos, heSq_diff, heSq_nn,
    by linarith, fun hpos => by have := hsum6_pos hpos; linarith⟩

end Merging

/-! ### Lemma 3: Six-Orbit SOS Identity and Equality Characterization (`m = 3`) -/

/-- Exact integer polynomial SOS decomposition of the six-orbit AM-GM gap
`(x + y + z)^6 - (x^6 + y^6 + z^6 + 726 * x^2 * y^2 * z^2)`. -/
theorem six_orbit_sos_identity (x y z : ℤ) :
    (x + y + z) ^ 6 - (x ^ 6 + y ^ 6 + z ^ 6 + 726 * x ^ 2 * y ^ 2 * z ^ 2) =
      6 * (x * y * (x ^ 2 - y ^ 2) ^ 2 + y * z * (y ^ 2 - z ^ 2) ^ 2 + z * x * (z ^ 2 - x ^ 2) ^ 2) +
      16 * ((x * y + y * z + z * x) * ((x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2)) +
      15 * (x ^ 2 * (y ^ 2 - z ^ 2) ^ 2 + y ^ 2 * (z ^ 2 - x ^ 2) ^ 2 + z ^ 2 * (x ^ 2 - y ^ 2) ^ 2) +
      15 * (x * y * z * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2)) +
      60 * (x * y * z * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2)) := by
  ring

/-- **Lemma 3 (Six-orbit AM-GM inequality for `m = 3`).** -/
theorem six_orbit_amgm {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x ^ 6 + y ^ 6 + z ^ 6 + 726 * x ^ 2 * y ^ 2 * z ^ 2 ≤ (x + y + z) ^ 6 := by
  have hgap : 0 ≤ (x + y + z) ^ 6 - (x ^ 6 + y ^ 6 + z ^ 6 + 726 * x ^ 2 * y ^ 2 * z ^ 2) := by
    rw [six_orbit_sos_identity]
    positivity
  linarith

/-- Exact equality characterization for Lemma 3. -/
theorem six_orbit_amgm_eq_iff {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x ^ 6 + y ^ 6 + z ^ 6 + 726 * x ^ 2 * y ^ 2 * z ^ 2 = (x + y + z) ^ 6 ↔
      (x = y ∧ y = z) ∨ (x = 0 ∧ y = 0) ∨ (y = 0 ∧ z = 0) ∨ (z = 0 ∧ x = 0) := by
  constructor
  · intro heq
    have hzero :
        6 * (x * y * (x ^ 2 - y ^ 2) ^ 2 + y * z * (y ^ 2 - z ^ 2) ^ 2 + z * x * (z ^ 2 - x ^ 2) ^ 2) +
        16 * ((x * y + y * z + z * x) * ((x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2)) +
        15 * (x ^ 2 * (y ^ 2 - z ^ 2) ^ 2 + y ^ 2 * (z ^ 2 - x ^ 2) ^ 2 + z ^ 2 * (x ^ 2 - y ^ 2) ^ 2) +
        15 * (x * y * z * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2)) +
        60 * (x * y * z * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2)) = 0 := by
      rw [← six_orbit_sos_identity, heq, sub_self]
    have h1 : 0 ≤ 6 * (x * y * (x ^ 2 - y ^ 2) ^ 2 + y * z * (y ^ 2 - z ^ 2) ^ 2 + z * x * (z ^ 2 - x ^ 2) ^ 2) := by positivity
    have h2 : 0 ≤ 16 * ((x * y + y * z + z * x) * ((x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2)) := by positivity
    have h3 : 0 ≤ 15 * (x ^ 2 * (y ^ 2 - z ^ 2) ^ 2 + y ^ 2 * (z ^ 2 - x ^ 2) ^ 2 + z ^ 2 * (x ^ 2 - y ^ 2) ^ 2) := by positivity
    have h4 : 0 ≤ 15 * (x * y * z * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2)) := by positivity
    have h5 : 0 ≤ 60 * (x * y * z * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2)) := by positivity
    have h4z : x * y * z * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) = 0 := by linarith
    by_cases hxyz : 0 < x ∧ 0 < y ∧ 0 < z
    · rcases hxyz with ⟨hx', hy', hz'⟩
      have hpos : 0 < x * y * z * (x + y + z) := by positivity
      have hsq : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 0 := by nlinarith
      left
      constructor <;> nlinarith
    · have hzero_one : x = 0 ∨ y = 0 ∨ z = 0 := by omega
      rcases hzero_one with rfl | rfl | rfl
      · have hbin : (y + z) ^ 6 - y ^ 6 - z ^ 6 = 0 := by linarith
        have hyz : y * z = 0 := by
          have hexp : (y + z) ^ 6 - y ^ 6 - z ^ 6 =
              y * z * (6 * y ^ 4 + 15 * y ^ 3 * z + 20 * y ^ 2 * z ^ 2 + 15 * y * z ^ 3 + 6 * z ^ 4) := by ring
          by_contra hne
          have hy' : 0 < y := by
            by_contra hle; have : y = 0 := by omega
            exact hne (by simp [this])
          have hz' : 0 < z := by
            by_contra hle; have : z = 0 := by omega
            exact hne (by simp [this])
          have : 0 < (y + z) ^ 6 - y ^ 6 - z ^ 6 := by rw [hexp]; positivity
          linarith
        rcases mul_eq_zero.mp hyz with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · have hbin : (x + z) ^ 6 - x ^ 6 - z ^ 6 = 0 := by linarith
        have hxz : x * z = 0 := by
          have hexp : (x + z) ^ 6 - x ^ 6 - z ^ 6 =
              x * z * (6 * x ^ 4 + 15 * x ^ 3 * z + 20 * x ^ 2 * z ^ 2 + 15 * x * z ^ 3 + 6 * z ^ 4) := by ring
          by_contra hne
          have hx' : 0 < x := by
            by_contra hle; have : x = 0 := by omega
            exact hne (by simp [this])
          have hz' : 0 < z := by
            by_contra hle; have : z = 0 := by omega
            exact hne (by simp [this])
          have : 0 < (x + z) ^ 6 - x ^ 6 - z ^ 6 := by rw [hexp]; positivity
          linarith
        rcases mul_eq_zero.mp hxz with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · have hbin : (x + y) ^ 6 - x ^ 6 - y ^ 6 = 0 := by linarith
        have hxy : x * y = 0 := by
          have hexp : (x + y) ^ 6 - x ^ 6 - y ^ 6 =
              x * y * (6 * x ^ 4 + 15 * x ^ 3 * y + 20 * x ^ 2 * y ^ 2 + 15 * x * y ^ 3 + 6 * y ^ 4) := by ring
          by_contra hne
          have hx' : 0 < x := by
            by_contra hle; have : x = 0 := by omega
            exact hne (by simp [this])
          have hy' : 0 < y := by
            by_contra hle; have : y = 0 := by omega
            exact hne (by simp [this])
          have : 0 < (x + y) ^ 6 - x ^ 6 - y ^ 6 := by rw [hexp]; positivity
          linarith
        rcases mul_eq_zero.mp hxy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-! ### Proposition 7: Universal Homogeneous Degree-6 Inequality -/

section Homog

variable {ι : Type*} [DecidableEq ι]

private theorem homog_degree6_bound_aux :
    ∀ (n : ℕ) (s : Finset ι), s.card = n →
      ∀ (f : ι → ℤ), (∀ i ∈ s, 0 ≤ f i) →
        sum6 s f + 726 * eSq 3 s f ≤ (sum1 s f) ^ 6 := by
  intro n
  induction n with
  | zero =>
    intro s hs f _
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
    subst hs0
    rw [eSq_eq_zero_of_card_lt (by simp) f]
    simp [sum6, sum1]
  | succ n ih =>
    intro s hs f hf
    by_cases hn0 : n = 0
    · subst hn0
      rcases Finset.card_eq_one.mp hs with ⟨a, rfl⟩
      rw [eSq_eq_zero_of_card_lt (by simp) f]
      simp [sum6, sum1]
    · by_cases hn1 : n = 1
      · subst hn1
        rcases Finset.card_eq_two.mp hs with ⟨a, b, hab, rfl⟩
        rw [eSq_eq_zero_of_card_lt (by simp [hab]) f]
        simp only [sum6, sum1, Finset.sum_pair hab, mul_zero, add_zero]
        have ha : 0 ≤ f a := hf a (by simp)
        have hb : 0 ≤ f b := hf b (by simp)
        have hexp :
            (f a + f b) ^ 6 - (f a ^ 6 + f b ^ 6) =
              6 * f a ^ 5 * f b + 15 * f a ^ 4 * f b ^ 2 + 20 * f a ^ 3 * f b ^ 3 +
                15 * f a ^ 2 * f b ^ 4 + 6 * f a * f b ^ 5 := by ring
        have hnn : 0 ≤ (f a + f b) ^ 6 - (f a ^ 6 + f b ^ 6) := by
          rw [hexp]; positivity
        linarith
      · by_cases hn2 : n = 2
        · subst hn2
          rcases Finset.card_eq_three.mp hs with ⟨a, b, c, hab, hac, hbc, rfl⟩
          have ha : 0 ≤ f a := hf a (by simp)
          have hb : 0 ≤ f b := hf b (by simp)
          have hc : 0 ≤ f c := hf c (by simp)
          have h1 : sum1 ({a, b, c} : Finset ι) f = f a + f b + f c := by
            have ha' : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
            simp [sum1, Finset.sum_insert ha', Finset.sum_pair hbc, add_assoc]
          have h6 : sum6 ({a, b, c} : Finset ι) f = f a ^ 6 + f b ^ 6 + f c ^ 6 := by
            have ha' : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
            simp [sum6, Finset.sum_insert ha', Finset.sum_pair hbc, add_assoc]
          rw [h1, h6, eSq_three_triple hab hac hbc]
          have h3 := six_orbit_amgm ha hb hc
          linarith
        · have hs4 : 4 ≤ s.card := by omega
          obtain ⟨p, q, _, _, _, _, _, hs'_card, hf'_nn, hsum1, _, _, _, _, _, hstep, _⟩ :=
            merging_lemma hs4 f hf
          have hs'_eq : (insert p ((s.erase p).erase q)).card = n := by omega
          have hih := ih (insert p ((s.erase p).erase q)) hs'_eq (Function.update f p (f p + f q)) hf'_nn
          rw [hsum1] at hih
          exact le_trans hstep hih

/-- **Proposition 7 (Universal homogeneous degree-6 inequality).**
For every finite index set `s` and nonnegative weights `f : ι → ℤ`,
`∑ i ∈ s, f i ^ 6 + 726 * e_3(f^2) ≤ (∑ i ∈ s, f i) ^ 6`. -/
theorem homog_degree6_bound (s : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    sum6 s f + 726 * eSq 3 s f ≤ (sum1 s f) ^ 6 :=
  homog_degree6_bound_aux s.card s rfl f hf

/-- Strict inequality in the binary (`|s| = 2`) case when both weights are positive. -/
theorem homog_degree6_strict_of_card_two {s : Finset ι} (hs : s.card = 2)
    (f : ι → ℤ) (hf : ∀ i ∈ s, 0 < f i) :
    sum6 s f + 726 * eSq 3 s f < (sum1 s f) ^ 6 := by
  rcases Finset.card_eq_two.mp hs with ⟨a, b, hab, rfl⟩
  rw [eSq_eq_zero_of_card_lt (by simp [hab]) f]
  simp only [sum6, sum1, Finset.sum_pair hab, mul_zero, add_zero]
  have ha : 0 < f a := hf a (by simp)
  have hb : 0 < f b := hf b (by simp)
  have hexp :
      (f a + f b) ^ 6 - (f a ^ 6 + f b ^ 6) =
        6 * f a ^ 5 * f b + 15 * f a ^ 4 * f b ^ 2 + 20 * f a ^ 3 * f b ^ 3 +
          15 * f a ^ 2 * f b ^ 4 + 6 * f a * f b ^ 5 := by ring
  have hpos : 0 < (f a + f b) ^ 6 - (f a ^ 6 + f b ^ 6) := by
    rw [hexp]; positivity
  linarith

private theorem homog_degree6_eq_iff_aux :
    ∀ (n : ℕ) (s : Finset ι), s.card = n →
      ∀ (f : ι → ℤ), (∀ i ∈ s, 0 ≤ f i) →
        (sum6 s f + 726 * eSq 3 s f = (sum1 s f) ^ 6 ↔
          (s.filter (fun i => 0 < f i)).card ≤ 1 ∨
            ((s.filter (fun i => 0 < f i)).card = 3 ∧
              ∀ i ∈ s, ∀ j ∈ s, 0 < f i → 0 < f j → f i = f j)) := by
  intro n
  induction n with
  | zero =>
    intro s hs f _
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
    subst hs0
    rw [eSq_eq_zero_of_card_lt (by simp) f]
    simp [sum6, sum1]
  | succ n ih =>
    intro s hs f hf
    by_cases hn0 : n = 0
    · subst hn0
      rcases Finset.card_eq_one.mp hs with ⟨a, rfl⟩
      rw [eSq_eq_zero_of_card_lt (by simp) f]
      simp only [sum6, sum1, Finset.sum_singleton, mul_zero, add_zero, true_iff]
      left
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    · by_cases hn1 : n = 1
      · subst hn1
        rcases Finset.card_eq_two.mp hs with ⟨a, b, hab, rfl⟩
        rw [eSq_eq_zero_of_card_lt (by simp [hab]) f]
        simp only [sum6, sum1, Finset.sum_pair hab, mul_zero, add_zero]
        have ha : 0 ≤ f a := hf a (by simp)
        have hb : 0 ≤ f b := hf b (by simp)
        constructor
        · intro heq
          left
          have hab0 : f a = 0 ∨ f b = 0 := by
            by_contra hboth
            push Not at hboth
            have ha' : 0 < f a := by omega
            have hb' : 0 < f b := by omega
            have hexp :
                (f a + f b) ^ 6 - (f a ^ 6 + f b ^ 6) =
                  6 * f a ^ 5 * f b + 15 * f a ^ 4 * f b ^ 2 + 20 * f a ^ 3 * f b ^ 3 +
                    15 * f a ^ 2 * f b ^ 4 + 6 * f a * f b ^ 5 := by ring
            have hpos : 0 < (f a + f b) ^ 6 - (f a ^ 6 + f b ^ 6) := by rw [hexp]; positivity
            linarith
          rcases hab0 with ha0 | hb0
          · have hsub : ({a, b} : Finset ι).filter (fun i => 0 < f i) ⊆ {b} := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
              rcases hi.1 with rfl | rfl
              · omega
              · rfl
            exact le_trans (Finset.card_le_card hsub) (by simp)
          · have hsub : ({a, b} : Finset ι).filter (fun i => 0 < f i) ⊆ {a} := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
              rcases hi.1 with rfl | rfl
              · rfl
              · omega
            exact le_trans (Finset.card_le_card hsub) (by simp)
        · rintro (hcard | ⟨h3, _⟩)
          · have hzero : f a = 0 ∨ f b = 0 := by
              by_contra hboth
              push Not at hboth
              have ha' : 0 < f a := by omega
              have hb' : 0 < f b := by omega
              have hEq : ({a, b} : Finset ι).filter (fun i => 0 < f i) = {a, b} := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  and_iff_left_iff_imp]
                rintro (rfl | rfl) <;> assumption
              rw [hEq, Finset.card_pair hab] at hcard
              omega
            rcases hzero with h0 | h0 <;> simp [h0]
          · have hle : (({a, b} : Finset ι).filter (fun i => 0 < f i)).card ≤ 2 :=
              le_trans (Finset.card_filter_le _ _) (by simp [Finset.card_pair hab])
            omega
      · by_cases hn2 : n = 2
        · subst hn2
          rcases Finset.card_eq_three.mp hs with ⟨a, b, c, hab, hac, hbc, rfl⟩
          have ha : 0 ≤ f a := hf a (by simp)
          have hb : 0 ≤ f b := hf b (by simp)
          have hc : 0 ≤ f c := hf c (by simp)
          have ha' : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
          have hsum1_3 : sum1 ({a, b, c} : Finset ι) f = f a + f b + f c := by
            simp [sum1, Finset.sum_insert ha', Finset.sum_pair hbc, add_assoc]
          have hsum6_3 : sum6 ({a, b, c} : Finset ι) f = f a ^ 6 + f b ^ 6 + f c ^ 6 := by
            simp [sum6, Finset.sum_insert ha', Finset.sum_pair hbc, add_assoc]
          rw [hsum1_3, hsum6_3, eSq_three_triple hab hac hbc]
          have hmul : 726 * (f a ^ 2 * f b ^ 2 * f c ^ 2) = 726 * f a ^ 2 * f b ^ 2 * f c ^ 2 := by ring
          rw [hmul, six_orbit_amgm_eq_iff ha hb hc]
          constructor
          · rintro (⟨hab_eq, hbc_eq⟩ | ⟨ha0, hb0⟩ | ⟨hb0, hc0⟩ | ⟨hc0, ha0⟩)
            · by_cases hfa0 : f a = 0
              · left
                have hemp : ({a, b, c} : Finset ι).filter (fun i => 0 < f i) = ∅ := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                    Finset.notMem_empty, iff_false, not_and]
                  rintro (rfl | rfl | rfl) <;> omega
                simp [hemp]
              · right
                have hposa : 0 < f a := by omega
                have hposb : 0 < f b := by omega
                have hposc : 0 < f c := by omega
                have hEq : ({a, b, c} : Finset ι).filter (fun i => 0 < f i) = {a, b, c} := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                    and_iff_left_iff_imp]
                  rintro (rfl | rfl | rfl) <;> assumption
                refine ⟨by rw [hEq, Finset.card_insert_of_notMem ha', Finset.card_pair hbc], ?_⟩
                intro i hi j hj _ _
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
                rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega
            · left
              have hsub : ({a, b, c} : Finset ι).filter (fun i => 0 < f i) ⊆ {c} := by
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
                rcases hi.1 with rfl | rfl | rfl
                · omega
                · omega
                · rfl
              exact le_trans (Finset.card_le_card hsub) (by simp)
            · left
              have hsub : ({a, b, c} : Finset ι).filter (fun i => 0 < f i) ⊆ {a} := by
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
                rcases hi.1 with rfl | rfl | rfl
                · rfl
                · omega
                · omega
              exact le_trans (Finset.card_le_card hsub) (by simp)
            · left
              have hsub : ({a, b, c} : Finset ι).filter (fun i => 0 < f i) ⊆ {b} := by
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
                rcases hi.1 with rfl | rfl | rfl
                · omega
                · rfl
                · omega
              exact le_trans (Finset.card_le_card hsub) (by simp)
          · rintro (hcard | ⟨h3, heqAll⟩)
            · by_cases hfa : 0 < f a
              · have hfb0 : f b = 0 := by
                  by_contra hne
                  have hfb : 0 < f b := by omega
                  have hsub : ({a, b} : Finset ι) ⊆ ({a, b, c} : Finset ι).filter (fun i => 0 < f i) := by
                    intro i hi
                    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hi ⊢
                    rcases hi with rfl | rfl <;> simp [hfa, hfb]
                  have := Finset.card_le_card hsub
                  rw [Finset.card_pair hab] at this
                  omega
                have hfc0 : f c = 0 := by
                  by_contra hne
                  have hfc : 0 < f c := by omega
                  have hsub : ({a, c} : Finset ι) ⊆ ({a, b, c} : Finset ι).filter (fun i => 0 < f i) := by
                    intro i hi
                    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hi ⊢
                    rcases hi with rfl | rfl <;> simp [hfa, hfc]
                  have := Finset.card_le_card hsub
                  rw [Finset.card_pair hac] at this
                  omega
                exact Or.inr (Or.inr (Or.inl ⟨hfb0, hfc0⟩))
              · have hfa0 : f a = 0 := by omega
                by_cases hfb : 0 < f b
                · have hfc0 : f c = 0 := by
                    by_contra hne
                    have hfc : 0 < f c := by omega
                    have hsub : ({b, c} : Finset ι) ⊆ ({a, b, c} : Finset ι).filter (fun i => 0 < f i) := by
                      intro i hi
                      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hi ⊢
                      rcases hi with rfl | rfl <;> simp [hfb, hfc]
                    have := Finset.card_le_card hsub
                    rw [Finset.card_pair hbc] at this
                    omega
                  exact Or.inr (Or.inr (Or.inr ⟨hfc0, hfa0⟩))
                · exact Or.inr (Or.inl ⟨hfa0, by omega⟩)
            · have hall : ({a, b, c} : Finset ι).filter (fun i => 0 < f i) = {a, b, c} := by
                apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                rw [h3, Finset.card_insert_of_notMem ha', Finset.card_pair hbc]
              have hpa : 0 < f a := by
                have hm : a ∈ ({a, b, c} : Finset ι).filter (fun i => 0 < f i) := by rw [hall]; simp
                exact (Finset.mem_filter.mp hm).2
              have hpb : 0 < f b := by
                have hm : b ∈ ({a, b, c} : Finset ι).filter (fun i => 0 < f i) := by rw [hall]; simp
                exact (Finset.mem_filter.mp hm).2
              have hpc : 0 < f c := by
                have hm : c ∈ ({a, b, c} : Finset ι).filter (fun i => 0 < f i) := by rw [hall]; simp
                exact (Finset.mem_filter.mp hm).2
              left
              exact ⟨heqAll a (by simp) b (by simp) hpa hpb, heqAll b (by simp) c (by simp) hpb hpc⟩
        · -- n + 1 >= 4: split on f p > 0 versus f p = 0
          have hs4 : 4 ≤ s.card := by omega
          obtain ⟨p, q, hp_mem, hq_mem, hpq, hp_min, _, hs'_card, hf'_nn, hsum1, hsum6_eq, _, _,
            heSq_diff, _, _, hstep_strict⟩ := merging_lemma hs4 f hf
          let R := (s.erase p).erase q
          let s' := insert p R
          let f' := Function.update f p (f p + f q)
          have hs'_card' : s'.card = n := by
            change (insert p ((s.erase p).erase q)).card = n
            omega
          have hsum1' : sum1 s' f' = sum1 s f := hsum1
          have hsum6_eq' : sum6 s' f' - sum6 s f = (f p + f q) ^ 6 - f p ^ 6 - f q ^ 6 := hsum6_eq
          have heSq_diff' :
              eSq 3 s' f' - eSq 3 s f = f p * f q * (2 * eSq 2 R f - f p * f q * eSq 1 R f) := heSq_diff
          have hfp_nn : 0 ≤ f p := hf p hp_mem
          have hih_bound : sum6 s' f' + 726 * eSq 3 s' f' ≤ (sum1 s' f') ^ 6 :=
            homog_degree6_bound s' f' hf'_nn
          have hp_not_R : p ∉ R := fun h => (Finset.notMem_erase p s) (Finset.mem_of_mem_erase h)
          have hq_not_R : q ∉ R := Finset.notMem_erase q (s.erase p)
          have hR_sub : R ⊆ s := fun i hi => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
          have hs_eq : s = insert p (insert q R) := by
            have hq_mem1 : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq_mem⟩
            rw [show insert q R = s.erase p from Finset.insert_erase hq_mem1, Finset.insert_erase hp_mem]
          by_cases hfp_pos : 0 < f p
          · -- All elements of s are strictly positive, so |pos| = |s| >= 4 and inequality is strict
            have hstrict : sum6 s f + 726 * eSq 3 s f < (sum1 s f) ^ 6 := by
              have h1 : sum6 s f + 726 * eSq 3 s f < sum6 s' f' + 726 * eSq 3 s' f' :=
                hstep_strict hfp_pos
              rw [hsum1'] at hih_bound
              exact lt_of_lt_of_le h1 hih_bound
            have hall_pos : s.filter (fun i => 0 < f i) = s := by
              ext i
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro hi
              exact lt_of_lt_of_le hfp_pos (hp_min i hi)
            constructor
            · intro heq; omega
            · rintro (hle1 | ⟨h3, _⟩)
              · rw [hall_pos] at hle1; omega
              · rw [hall_pos] at h3; omega
          · -- f p = 0: s' with f' has the exact same positive values (with multiplicities) as s with f
            have hfp0 : f p = 0 := by omega
            have hf'_p : f' p = f q := by simp [f', hfp0]
            have hf'_R : ∀ i ∈ R, f' i = f i := fun i hi =>
              Function.update_of_ne (fun hEq => hp_not_R (by rwa [← hEq])) _ f
            have heq_step : sum6 s' f' + 726 * eSq 3 s' f' = sum6 s f + 726 * eSq 3 s f := by
              have h1 : sum6 s' f' - sum6 s f = 0 := by
                rw [hsum6_eq', hfp0]
                ring
              have h2 : eSq 3 s' f' - eSq 3 s f = 0 := by
                rw [heSq_diff', hfp0]
                ring
              linarith
            have hih_eq := ih s' hs'_card' f' hf'_nn
            rw [heq_step, hsum1'] at hih_eq
            rw [hih_eq]
            -- Bijection between positive elements of s' under f' and positive elements of s under f
            let swap : ι → ι := fun i => if i = p then q else i
            have hcard_pos :
                (s'.filter (fun i => 0 < f' i)).card = (s.filter (fun i => 0 < f i)).card := by
              refine Finset.card_bij (fun i _ => swap i) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, s', Finset.mem_insert] at hi
                rcases hi with ⟨hip | hiR, hpos⟩
                · rw [hip] at hpos ⊢
                  simp only [swap, ↓reduceIte, Finset.mem_filter]
                  exact ⟨hq_mem, by rwa [hf'_p] at hpos⟩
                · have hip : i ≠ p := fun hEq => hp_not_R (by rwa [← hEq])
                  simp only [swap, ite_eq_right hip, Finset.mem_filter]
                  exact ⟨hR_sub hiR, by rwa [hf'_R i hiR] at hpos⟩
              · intro i₁ hi₁ i₂ hi₂ hEq
                simp only [Finset.mem_filter, s', Finset.mem_insert] at hi₁ hi₂
                rcases hi₁.1 with h1p | hi₁R <;> rcases hi₂.1 with h2p | hi₂R
                · rw [h1p, h2p]
                · have h2np : i₂ ≠ p := fun h => hp_not_R (by rwa [← h])
                  rw [h1p] at hEq
                  simp only [swap, ↓reduceIte, ite_eq_right h2np] at hEq
                  exact (hq_not_R (by rwa [hEq])).elim
                · have h1np : i₁ ≠ p := fun h => hp_not_R (by rwa [← h])
                  rw [h2p] at hEq
                  simp only [swap, ↓reduceIte, ite_eq_right h1np] at hEq
                  exact (hq_not_R (by rwa [← hEq])).elim
                · have h1np : i₁ ≠ p := fun h => hp_not_R (by rwa [← h])
                  have h2np : i₂ ≠ p := fun h => hp_not_R (by rwa [← h])
                  simpa only [swap, ite_eq_right h1np, ite_eq_right h2np] using hEq
              · intro j hj
                simp only [Finset.mem_filter] at hj
                rw [hs_eq, Finset.mem_insert, Finset.mem_insert] at hj
                rcases hj.1 with hjp | hjq | hjR
                · rw [hjp] at hj; omega
                · refine ⟨p, ?_, by simp [swap, hjq]⟩
                  simp only [Finset.mem_filter, s', Finset.mem_insert, true_or, true_and, hf'_p]
                  rw [← hjq]
                  exact hj.2
                · have hjnp : j ≠ p := fun h => hp_not_R (by rwa [← h])
                  refine ⟨j, ?_, by simp [swap, hjnp]⟩
                  simp only [Finset.mem_filter, s', Finset.mem_insert, hjR, or_true, true_and,
                    hf'_R j hjR]
                  exact hj.2
            have hall_eq_iff :
                (∀ i ∈ s', ∀ j ∈ s', 0 < f' i → 0 < f' j → f' i = f' j) ↔
                  (∀ i ∈ s, ∀ j ∈ s, 0 < f i → 0 < f j → f i = f j) := by
              constructor
              · intro h' i hi j hj hpi hpj
                have hi_case : (i = q ∨ i ∈ R) := by
                  rw [hs_eq, Finset.mem_insert, Finset.mem_insert] at hi
                  rcases hi with hip | hiq | hiR
                  · rw [hip] at hpi; omega
                  · exact Or.inl hiq
                  · exact Or.inr hiR
                have hj_case : (j = q ∨ j ∈ R) := by
                  rw [hs_eq, Finset.mem_insert, Finset.mem_insert] at hj
                  rcases hj with hjp | hjq | hjR
                  · rw [hjp] at hpj; omega
                  · exact Or.inl hjq
                  · exact Or.inr hjR
                rcases hi_case with hiq | hiR <;> rcases hj_case with hjq | hjR
                · rw [hiq, hjq]
                · rw [hiq] at hpi ⊢
                  have := h' p (Finset.mem_insert_self p R) j (Finset.mem_insert_of_mem hjR)
                    (by rw [hf'_p]; exact hpi) (by rw [hf'_R j hjR]; exact hpj)
                  simpa [hf'_p, hf'_R j hjR] using this
                · rw [hjq] at hpj ⊢
                  have := h' i (Finset.mem_insert_of_mem hiR) p (Finset.mem_insert_self p R)
                    (by rw [hf'_R i hiR]; exact hpi) (by rw [hf'_p]; exact hpj)
                  simpa [hf'_p, hf'_R i hiR] using this
                · have := h' i (Finset.mem_insert_of_mem hiR) j (Finset.mem_insert_of_mem hjR)
                    (by rw [hf'_R i hiR]; exact hpi) (by rw [hf'_R j hjR]; exact hpj)
                  simpa [hf'_R i hiR, hf'_R j hjR] using this
              · intro h i hi j hj hpi hpj
                rcases Finset.mem_insert.mp hi with hip | hiR <;>
                  rcases Finset.mem_insert.mp hj with hjp | hjR
                · rw [hip, hjp]
                · rw [hip] at hpi ⊢
                  rw [hf'_p] at hpi ⊢
                  rw [hf'_R j hjR] at hpj ⊢
                  exact h q hq_mem j (hR_sub hjR) hpi hpj
                · rw [hjp] at hpj ⊢
                  rw [hf'_R i hiR] at hpi ⊢
                  rw [hf'_p] at hpj ⊢
                  exact h i (hR_sub hiR) q hq_mem hpi hpj
                · rw [hf'_R i hiR] at hpi ⊢
                  rw [hf'_R j hjR] at hpj ⊢
                  exact h i (hR_sub hiR) j (hR_sub hjR) hpi hpj
            rw [hcard_pos, hall_eq_iff]

/-- Complete equality characterization for Proposition 7. -/
theorem homog_degree6_eq_iff (s : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    sum6 s f + 726 * eSq 3 s f = (sum1 s f) ^ 6 ↔
      (s.filter (fun i => 0 < f i)).card ≤ 1 ∨
        ((s.filter (fun i => 0 < f i)).card = 3 ∧
          ∀ i ∈ s, ∀ j ∈ s, 0 < f i → 0 < f j → f i = f j) :=
  homog_degree6_eq_iff_aux s.card s rfl f hf

end Homog

end CzabarkaDaryTree
