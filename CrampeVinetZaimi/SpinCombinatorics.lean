module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# SpinCombinatorics: Doubled-Spin Clebsch-Gordan Intervals and Darboux Shifts

Physical spins `j ∈ (1/2) ℕ` are encoded as doubled nonnegative integers `a = 2j : ℕ`.
With this encoding, the Clebsch-Gordan coupling of `a` and `b` is the step-2 interval
`couple a b = { |a - b|, |a - b| + 2, ..., a + b }`, and for a triple `(a, b, c)` and
total spin `k ∈ totalSpins a b c`, the intermediate spin intervals in the three channels
are `channelA a b c k`, `channelB a b c k`, and `channelD a b c k`, all of cardinality
`blockDim a b c k`.

This file also proves the exact Darboux-shift combinatorics needed for the 1-step
characteristic-polynomial induction in both the quantum Askey-Wilson and classical Racah
matrix representations.
-/

namespace CrampeVinetZaimi

/-- Absolute difference of two natural numbers. -/
def absDiff (a b : ℕ) : ℕ := max a b - min a b

theorem absDiff_comm (a b : ℕ) : absDiff a b = absDiff b a := by
  simp only [absDiff, max_comm, min_comm]

theorem absDiff_le_add (a b : ℕ) : absDiff a b ≤ a + b := by
  simp only [absDiff]; omega

theorem absDiff_parity (a b : ℕ) : (absDiff a b + a + b) % 2 = 0 := by
  simp only [absDiff]; omega

/-- Doubled-spin Clebsch-Gordan coupling interval `J(a/2, b/2)` in doubled units. -/
def couple (a b : ℕ) : Finset ℕ :=
  (Finset.Icc (absDiff a b) (a + b)).filter (fun r => (r + a + b) % 2 = 0)

theorem mem_couple_iff {a b r : ℕ} :
    r ∈ couple a b ↔ absDiff a b ≤ r ∧ r ≤ a + b ∧ (r + a + b) % 2 = 0 := by
  simp [couple, Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem couple_comm (a b : ℕ) : couple a b = couple b a := by
  ext r
  simp only [mem_couple_iff, absDiff_comm]
  omega

theorem add_mem_couple (a b : ℕ) : a + b ∈ couple a b := by
  rw [mem_couple_iff]
  simp only [absDiff]
  omega

theorem couple_nonempty (a b : ℕ) : (couple a b).Nonempty :=
  ⟨a + b, add_mem_couple a b⟩

theorem mem_couple_symm {a b c : ℕ} : c ∈ couple a b ↔ a ∈ couple c b := by
  simp only [mem_couple_iff, absDiff]
  omega

/-- Admissible intermediate-to-total spin pairs `(r, k)` for `(a, b; c)`. -/
def admissiblePairs (a b c : ℕ) : Finset (ℕ × ℕ) :=
  (couple a b).biUnion (fun r => (couple r c).image (fun k => (r, k)))

theorem mem_admissiblePairs_iff {a b c r k : ℕ} :
    (r, k) ∈ admissiblePairs a b c ↔ r ∈ couple a b ∧ k ∈ couple r c := by
  simp [admissiblePairs]

/-- Set of admissible total doubled spins `J(a/2, b/2, c/2)`. -/
def totalSpins (a b c : ℕ) : Finset ℕ :=
  (couple a b).biUnion (fun r => couple r c)

theorem mem_totalSpins_iff {a b c k : ℕ} :
    k ∈ totalSpins a b c ↔ ∃ r ∈ couple a b, k ∈ couple r c := by
  simp [totalSpins]

/-- Lower and upper endpoints of the `A`-channel intermediate spin interval `S_A`. -/
def lowA (a b c k : ℕ) : ℕ := max (absDiff a b) (absDiff c k)
def highA (a b c k : ℕ) : ℕ := min (a + b) (c + k)

/-- Intermediate spin interval `S_A` for channel `(12)3`. -/
def channelA (a b c k : ℕ) : Finset ℕ :=
  (couple a b).filter (fun r => k ∈ couple r c)

/-- Intermediate spin interval `S_B` for channel `(23)1`. -/
def channelB (a b c k : ℕ) : Finset ℕ := channelA b c a k

/-- Intermediate spin interval `S_D` for channel `(13)2`. -/
def channelD (a b c k : ℕ) : Finset ℕ := channelA a c b k

/-- Multiplicity `d_k` of total spin `k/2` in `V_{a/2} ⊗ V_{b/2} ⊗ V_{c/2}`. -/
def blockDim (a b c k : ℕ) : ℕ := (highA a b c k - lowA a b c k) / 2 + 1

theorem blockDim_pos (a b c k : ℕ) : 0 < blockDim a b c k := by
  simp [blockDim]

theorem mem_channelA_iff {a b c k r : ℕ} :
    r ∈ channelA a b c k ↔
      lowA a b c k ≤ r ∧ r ≤ highA a b c k ∧
      (r + a + b) % 2 = 0 ∧ (a + b + c + k) % 2 = 0 := by
  simp only [channelA, Finset.mem_filter, mem_couple_iff, lowA, highA, absDiff]
  omega

theorem mem_totalSpins_iff_lowA_le_highA {a b c k : ℕ} :
    k ∈ totalSpins a b c ↔ lowA a b c k ≤ highA a b c k ∧ (a + b + c + k) % 2 = 0 := by
  rw [mem_totalSpins_iff]
  constructor
  · rintro ⟨r, hr1, hr2⟩
    have hmem : r ∈ channelA a b c k := Finset.mem_filter.mpr ⟨hr1, hr2⟩
    rw [mem_channelA_iff] at hmem
    exact ⟨le_trans hmem.1 hmem.2.1, hmem.2.2.2⟩
  · rintro ⟨hle, hpar⟩
    refine ⟨lowA a b c k, ?_, ?_⟩
    · rw [mem_couple_iff]
      simp only [lowA, highA, absDiff] at hle ⊢
      omega
    · rw [mem_couple_iff]
      simp only [lowA, highA, absDiff] at hle ⊢
      omega

theorem add_mem_totalSpins (a b c : ℕ) : a + b + c ∈ totalSpins a b c := by
  rw [mem_totalSpins_iff_lowA_le_highA]
  simp only [lowA, highA, absDiff]
  omega

theorem totalSpins_nonempty (a b c : ℕ) : (totalSpins a b c).Nonempty :=
  ⟨a + b + c, add_mem_totalSpins a b c⟩

theorem lowA_parity {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    (lowA a b c k + a + b) % 2 = 0 := by
  rw [mem_totalSpins_iff_lowA_le_highA] at hk
  simp only [lowA, absDiff]
  omega

theorem highA_sub_lowA_even {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    (highA a b c k - lowA a b c k) % 2 = 0 := by
  rw [mem_totalSpins_iff_lowA_le_highA] at hk
  simp only [lowA, highA, absDiff] at hk ⊢
  omega

theorem channelA_eq_image_fin {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    channelA a b c k = Finset.univ.image (fun i : Fin (blockDim a b c k) => lowA a b c k + 2 * i.val) := by
  have hle : lowA a b c k ≤ highA a b c k := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
  have hpar : (a + b + c + k) % 2 = 0 := (mem_totalSpins_iff_lowA_le_highA.mp hk).2
  have hlpar := lowA_parity hk
  have heven := highA_sub_lowA_even hk
  ext r
  simp only [mem_channelA_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3, _⟩
    refine ⟨⟨(r - lowA a b c k) / 2, ?_⟩, ?_⟩
    · simp only [blockDim]; omega
    · dsimp; omega
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    simp only [blockDim] at hi
    omega

theorem card_channelA {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    (channelA a b c k).card = blockDim a b c k := by
  rw [channelA_eq_image_fin hk, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    dsimp at hij
    ext; omega

theorem channelA_nonempty {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    (channelA a b c k).Nonempty := by
  rw [← Finset.card_pos, card_channelA hk]
  exact blockDim_pos a b c k

theorem lowA_comm_12 (a b c k : ℕ) : lowA b a c k = lowA a b c k := by
  simp only [lowA, absDiff_comm]

theorem highA_comm_12 (a b c k : ℕ) : highA b a c k = highA a b c k := by
  simp only [highA, add_comm a b]

theorem blockDim_comm_12 (a b c k : ℕ) : blockDim b a c k = blockDim a b c k := by
  simp only [blockDim, lowA_comm_12, highA_comm_12]

theorem channelA_comm_12 (a b c k : ℕ) : channelA b a c k = channelA a b c k := by
  simp only [channelA, couple_comm]

theorem totalSpins_comm_12 (a b c : ℕ) : totalSpins b a c = totalSpins a b c := by
  simp only [totalSpins, couple_comm]

/-- Permutation invariance of `highA - lowA` under swapping `b` and `c` (and hence all permutations). -/
theorem highA_sub_lowA_perm_23 (a b c k : ℕ) (hle : lowA a b c k ≤ highA a b c k) :
    lowA a c b k ≤ highA a c b k ∧
    highA a c b k - lowA a c b k = highA a b c k - lowA a b c k := by
  simp only [lowA, highA, absDiff] at hle ⊢
  omega

theorem totalSpins_perm_23 (a b c : ℕ) : totalSpins a c b = totalSpins a b c := by
  ext k
  simp only [mem_totalSpins_iff_lowA_le_highA]
  constructor
  · rintro ⟨hle, hpar⟩
    exact ⟨(highA_sub_lowA_perm_23 a c b k hle).1, by omega⟩
  · rintro ⟨hle, hpar⟩
    exact ⟨(highA_sub_lowA_perm_23 a b c k hle).1, by omega⟩

theorem totalSpins_cycle (a b c : ℕ) : totalSpins b c a = totalSpins a b c := by
  calc
    totalSpins b c a = totalSpins b a c := (totalSpins_perm_23 b c a).symm
    _ = totalSpins a b c := totalSpins_comm_12 a b c

theorem blockDim_perm_23 {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    blockDim a c b k = blockDim a b c k := by
  have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
  simp only [blockDim, (highA_sub_lowA_perm_23 a b c k hle).2]

theorem blockDim_cycle {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    blockDim b c a k = blockDim a b c k := by
  have hk1 : k ∈ totalSpins b a c := by rwa [totalSpins_comm_12]
  have hk2 : k ∈ totalSpins b c a := by rwa [totalSpins_perm_23]
  calc
    blockDim b c a k = blockDim b a c k := (blockDim_perm_23 hk2).symm
    _ = blockDim a b c k := blockDim_comm_12 a b c k

theorem card_channelB {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    (channelB a b c k).card = blockDim a b c k := by
  have hk' : k ∈ totalSpins b c a := by rwa [totalSpins_cycle]
  rw [channelB, card_channelA hk', blockDim_cycle hk]

theorem card_channelD {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    (channelD a b c k).card = blockDim a b c k := by
  have hk' : k ∈ totalSpins a c b := by rwa [totalSpins_perm_23]
  rw [channelD, card_channelA hk', blockDim_perm_23 hk]

theorem channelB_nonempty {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    (channelB a b c k).Nonempty := by
  have hk' : k ∈ totalSpins b c a := by rwa [totalSpins_cycle]
  exact channelA_nonempty hk'

theorem channelD_nonempty {a b c k : ℕ} (hk : k ∈ totalSpins a b c) :
    (channelD a b c k).Nonempty := by
  have hk' : k ∈ totalSpins a c b := by rwa [totalSpins_perm_23]
  exact channelA_nonempty hk'

/-! ### Darboux-Shift Combinatorics -/

/-- Case 1 Darboux shift (`b + c ≤ a + k`, `2 ≤ blockDim a b c k`):
shifting `(a, b, c, k) ↦ (a, b - 1, c - 1, k)` increases `lowA` by 1, decreases `highA` by 1,
decreases `blockDim` by 1, and removes the top element `highA b c a k` from `channelB`. -/
theorem darboux_shift_case1 {a b c k : ℕ} (hk : k ∈ totalSpins a b c)
    (hdim : 2 ≤ blockDim a b c k) (hle : b + c ≤ a + k) :
    1 ≤ b ∧ 1 ≤ c ∧
    k ∈ totalSpins a (b - 1) (c - 1) ∧
    lowA a (b - 1) (c - 1) k = lowA a b c k + 1 ∧
    highA a (b - 1) (c - 1) k = highA a b c k - 1 ∧
    blockDim a (b - 1) (c - 1) k + 1 = blockDim a b c k ∧
    highA b c a k = b + c ∧
    channelB a b c k = insert (b + c) (channelB a (b - 1) (c - 1) k) ∧
    b + c ∉ channelB a (b - 1) (c - 1) k := by
  have hmem := mem_totalSpins_iff_lowA_le_highA.mp hk
  have heven := highA_sub_lowA_even hk
  have hlt : lowA a b c k + 2 ≤ highA a b c k := by
    simp only [blockDim] at hdim; omega
  have hb : 1 ≤ b := by
    simp only [lowA, highA, absDiff] at hlt; omega
  have hc : 1 ≤ c := by
    simp only [lowA, highA, absDiff] at hlt; omega
  have hlow : lowA a (b - 1) (c - 1) k = lowA a b c k + 1 := by
    simp only [lowA, absDiff] at hlt ⊢; omega
  have hhigh : highA a (b - 1) (c - 1) k = highA a b c k - 1 := by
    simp only [highA] at hlt ⊢; omega
  have hk' : k ∈ totalSpins a (b - 1) (c - 1) := by
    rw [mem_totalSpins_iff_lowA_le_highA, hlow, hhigh]
    omega
  have hdim' : blockDim a (b - 1) (c - 1) k + 1 = blockDim a b c k := by
    simp only [blockDim, hlow, hhigh]; omega
  have hHB : highA b c a k = b + c := by
    simp only [highA]; omega
  have hnot : b + c ∉ channelB a (b - 1) (c - 1) k := by
    rw [channelB, mem_channelA_iff]
    simp only [highA]; omega
  have hlowB : lowA (b - 1) (c - 1) a k = lowA b c a k := by
    simp only [lowA, absDiff]; omega
  have hhighB : highA (b - 1) (c - 1) a k = b + c - 2 := by
    simp only [highA]; omega
  have hlow_le : lowA b c a k ≤ b + c := by
    have hkB : k ∈ totalSpins b c a := by rwa [totalSpins_cycle]
    have h := (mem_totalSpins_iff_lowA_le_highA.mp hkB).1
    omega
  have hins : channelB a b c k = insert (b + c) (channelB a (b - 1) (c - 1) k) := by
    ext r
    simp only [channelB, Finset.mem_insert, mem_channelA_iff, hlowB, hhighB, hHB]
    have hpar := hmem.2
    omega
  exact ⟨hb, hc, hk', hlow, hhigh, hdim', hHB, hins, hnot⟩

/-- Case 2 Darboux shift (`a + k < b + c`, `2 ≤ blockDim a b c k`):
shifting `(a, b, c, k) ↦ (a - 1, b, c, k - 1)` increases `lowA` by 1, decreases `highA` by 1,
decreases `blockDim` by 1, and removes the top element `highA b c a k = a + k` from `channelB`. -/
theorem darboux_shift_case2 {a b c k : ℕ} (hk : k ∈ totalSpins a b c)
    (hdim : 2 ≤ blockDim a b c k) (hlt_bc : a + k < b + c) :
    1 ≤ a ∧ 1 ≤ k ∧
    k - 1 ∈ totalSpins (a - 1) b c ∧
    lowA (a - 1) b c (k - 1) = lowA a b c k + 1 ∧
    highA (a - 1) b c (k - 1) = highA a b c k - 1 ∧
    blockDim (a - 1) b c (k - 1) + 1 = blockDim a b c k ∧
    highA b c a k = a + k ∧
    channelB a b c k = insert (a + k) (channelB (a - 1) b c (k - 1)) ∧
    a + k ∉ channelB (a - 1) b c (k - 1) := by
  have hmem := mem_totalSpins_iff_lowA_le_highA.mp hk
  have heven := highA_sub_lowA_even hk
  have hlt : lowA a b c k + 2 ≤ highA a b c k := by
    simp only [blockDim] at hdim; omega
  have ha : 1 ≤ a := by
    simp only [lowA, highA, absDiff] at hlt; omega
  have hk1 : 1 ≤ k := by
    simp only [lowA, highA, absDiff] at hlt; omega
  have hlow : lowA (a - 1) b c (k - 1) = lowA a b c k + 1 := by
    simp only [lowA, absDiff] at hlt ⊢; omega
  have hhigh : highA (a - 1) b c (k - 1) = highA a b c k - 1 := by
    simp only [highA] at hlt ⊢; omega
  have hk' : k - 1 ∈ totalSpins (a - 1) b c := by
    rw [mem_totalSpins_iff_lowA_le_highA, hlow, hhigh]
    omega
  have hdim' : blockDim (a - 1) b c (k - 1) + 1 = blockDim a b c k := by
    simp only [blockDim, hlow, hhigh]; omega
  have hHB : highA b c a k = a + k := by
    simp only [highA]; omega
  have hnot : a + k ∉ channelB (a - 1) b c (k - 1) := by
    rw [channelB, mem_channelA_iff]
    simp only [highA]; omega
  have hlowB : lowA b c (a - 1) (k - 1) = lowA b c a k := by
    simp only [lowA, absDiff]; omega
  have hhighB : highA b c (a - 1) (k - 1) = a + k - 2 := by
    simp only [highA]; omega
  have hlow_le : lowA b c a k ≤ a + k := by
    have hkB : k ∈ totalSpins b c a := by rwa [totalSpins_cycle]
    have h := (mem_totalSpins_iff_lowA_le_highA.mp hkB).1
    omega
  have hins : channelB a b c k = insert (a + k) (channelB (a - 1) b c (k - 1)) := by
    ext r
    simp only [channelB, Finset.mem_insert, mem_channelA_iff, hlowB, hhighB, hHB]
    have hpar := hmem.2
    omega
  exact ⟨ha, hk1, hk', hlow, hhigh, hdim', hHB, hins, hnot⟩

/-- When `blockDim a b c k = 1`, `channelB a b c k = {highA b c a k}`. -/
theorem channelB_eq_singleton_of_dim_one {a b c k : ℕ} (hk : k ∈ totalSpins a b c)
    (hdim : blockDim a b c k = 1) :
    channelB a b c k = {highA b c a k} := by
  have hk' : k ∈ totalSpins b c a := by rwa [totalSpins_cycle]
  have hdimB : blockDim b c a k = 1 := by rw [blockDim_cycle hk, hdim]
  have hleB : lowA b c a k ≤ highA b c a k := (mem_totalSpins_iff_lowA_le_highA.mp hk').1
  have hevB := highA_sub_lowA_even hk'
  have heq : lowA b c a k = highA b c a k := by
    simp only [blockDim] at hdimB; omega
  ext r
  rw [channelB, mem_channelA_iff, Finset.mem_singleton]
  have hpar := (mem_totalSpins_iff_lowA_le_highA.mp hk').2
  have hlpar := lowA_parity hk'
  omega

/-! ### Equal-Spin Specialization -/

theorem equal_spin_mem_totalSpins (ts : ℕ) : ts ∈ totalSpins ts ts ts := by
  rw [mem_totalSpins_iff_lowA_le_highA]
  simp only [lowA, highA, absDiff]
  omega

theorem equal_spin_lowA (ts : ℕ) : lowA ts ts ts ts = 0 := by
  simp only [lowA, absDiff]; omega

theorem equal_spin_highA (ts : ℕ) : highA ts ts ts ts = 2 * ts := by
  simp only [highA]; omega

theorem equal_spin_blockDim (ts : ℕ) : blockDim ts ts ts ts = ts + 1 := by
  simp only [blockDim, equal_spin_lowA, equal_spin_highA]; omega

theorem equal_spin_channelA_eq_couple (ts : ℕ) : channelA ts ts ts ts = couple ts ts := by
  ext r
  simp only [mem_channelA_iff, mem_couple_iff, equal_spin_lowA, equal_spin_highA, absDiff]
  omega

end CrampeVinetZaimi
