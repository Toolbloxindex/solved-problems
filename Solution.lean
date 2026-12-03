module

public import Mathlib

/-!
# A free Klein four action on the infinite sphere

The Klein four group acts freely by homeomorphisms on the union of finite-dimensional spheres with the weak topology determined by the inclusions.

Mathematical source: https://mathoverflow.net/questions/208110
-/

@[expose] public section

namespace OMA.S_mo_208110

/-- The real unit `n`-sphere with all coordinates after `n` set to zero. -/
def finiteSphere (n : ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ i : ℕ, (n < i → x i = 0)) ∧ (∑ i ∈ Finset.range (n + 1), x i ^ 2) = 1}

/-- The underlying set of the union of the finite spheres. -/
def InfiniteSphere : Type :=
  ↥(⋃ n : ℕ, finiteSphere n)

/-- The inclusion of the `n`-sphere into the union. -/
def stageInclusion (n : ℕ) (x : ↥(finiteSphere n)) : InfiniteSphere :=
  ⟨x.val, Set.mem_iUnion.mpr ⟨n, x.property⟩⟩

/-- The final topology for the inclusions of the finite spheres. -/
instance : TopologicalSpace InfiniteSphere :=
  ⨆ n : ℕ, TopologicalSpace.coinduced (stageInclusion n) inferInstance

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∃ ρ : Multiplicative (ZMod 2 × ZMod 2) →* (InfiniteSphere ≃ₜ InfiniteSphere),
      ∀ g x, (ρ g x = x → g = 1)

end OMA.S_mo_208110

open OMA.S_mo_208110
open Filter Topology
open scoped BigOperators

namespace OMA.Mo208110

abbrev Seq := ℕ → ℝ

def Cut (n : ℕ) (x : Seq) : Prop := ∀ i, n < i → x i = 0

def energy (n : ℕ) (x : Seq) : ℝ := ∑ i ∈ Finset.range (n + 1), x i ^ 2

lemma cut_mono {n m : ℕ} {x : Seq} (h : Cut n x) (hnm : n ≤ m) : Cut m x :=
  fun i hi => h i (lt_of_le_of_lt hnm hi)

lemma energy_eq {n m : ℕ} {x : Seq} (hx : Cut n x) (h : n ≤ m) :
    energy n x = energy m x := by
  apply Finset.sum_subset
  · intro i
    simp only [Finset.mem_range]
    omega
  · intro i _ hi
    rw [hx i (by simp only [Finset.mem_range] at hi; omega)]
    norm_num

lemma sphere_mono {n m : ℕ} {x : Seq} (h : x ∈ finiteSphere n) (hnm : n ≤ m) :
    x ∈ finiteSphere m :=
  ⟨cut_mono h.1 hnm, (energy_eq h.1 hnm).symm.trans h.2⟩

lemma sphere_stage_of_cut (x : InfiniteSphere) {n : ℕ} (h : Cut n x.val) :
    x.val ∈ finiteSphere n := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp x.property
  refine ⟨h, ?_⟩
  exact (energy_eq h (le_max_left n m)).trans (sphere_mono hm (le_max_right n m)).2

def axis (j : ℕ) : Seq := fun i => if i = j then 1 else 0

lemma axis_mem (j : ℕ) : axis j ∈ finiteSphere j := by
  refine ⟨fun i hi => if_neg (by omega), ?_⟩
  rw [show (∑ i ∈ Finset.range (j + 1), axis j i ^ 2) = axis j j ^ 2 by
    apply Finset.sum_eq_single j
    · intro i _ hi
      simp [axis, hi]
    · simp]
  simp [axis]

def pole (n : ℕ) : InfiniteSphere :=
  stageInclusion (3 * n) ⟨axis (3 * n), axis_mem _⟩

lemma coord_sq_add_le {x : Seq} {n i j : ℕ} (hx : x ∈ finiteSphere n)
    (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) : x i ^ 2 + x j ^ 2 ≤ 1 := by
  have hh : ({i, j} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [Finset.mem_range] <;> omega
  have hh' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => x k ^ 2) hh
    (fun k _ _ => sq_nonneg (x k))
  have hnot : i ∉ ({j} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hij
  simpa only [Finset.sum_insert hnot, Finset.sum_singleton, hx.2] using hh'

lemma coord_sq_le {x : Seq} {n i : ℕ} (hx : x ∈ finiteSphere n) (hi : i ≤ n) :
    x i ^ 2 ≤ 1 := by
  have hh : ({i} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    subst k
    simp [Finset.mem_range]
    omega
  have hh' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => x k ^ 2) hh
    (fun k _ _ => sq_nonneg (x k))
  simpa only [Finset.sum_singleton, hx.2] using hh'

lemma sphere_coord_le_one {x : Seq} {n i : ℕ} (hx : x ∈ finiteSphere n) (hi : i ≤ n) :
    x i ≤ 1 := by
  have := coord_sq_le hx hi
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x i + 1 by linarith)]

lemma coord_eq_one {x : Seq} {n j : ℕ} (hx : x ∈ finiteSphere n) (hj : j ≤ n)
    (h : x j = 1) : x = axis j := by
  funext i
  by_cases hij : i = j
  · simpa [axis, hij] using h
  · simp only [axis, hij, if_false]
    by_cases hi : i ≤ n
    · have h' := coord_sq_add_le hx hi hj hij
      rw [h] at h'
      nlinarith
    · exact hx.1 i (by omega)

-- The angle vanishes below a threshold that approaches one.
noncomputable def angle (n : ℕ) (s : ℝ) : ℝ :=
  Real.pi * max 0 (((n : ℝ) + 2) * s - ((n : ℝ) + 1))

-- Keep the two pair sums fixed and rotate the two pair differences.
noncomputable def rot (n : ℕ) (e : ℝ) (x : Seq) : Seq :=
  let a := x (3 * n)
  let b := x (3 * n + 1)
  let c := x (3 * n + 2)
  let d := x (3 * n + 3)
  let θ := e * angle n (a + d)
  let p := (a - d) / 2 * Real.cos θ - (b - c) / 2 * Real.sin θ
  let q := (a - d) / 2 * Real.sin θ + (b - c) / 2 * Real.cos θ
  fun i =>
    if i = 3 * n then (a + d) / 2 + p
    else if i = 3 * n + 1 then (b + c) / 2 + q
    else if i = 3 * n + 2 then (b + c) / 2 - q
    else if i = 3 * n + 3 then (a + d) / 2 - p
    else x i

lemma rot_other (n : ℕ) (e : ℝ) (x : Seq) {i : ℕ}
    (h : i < 3 * n ∨ 3 * n + 3 < i) : rot n e x i = x i := by
  unfold rot
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma rot_coords (n : ℕ) (e : ℝ) (x : Seq) :
    let a := x (3 * n)
    let b := x (3 * n + 1)
    let c := x (3 * n + 2)
    let d := x (3 * n + 3)
    let θ := e * angle n (a + d)
    let p := (a - d) / 2 * Real.cos θ - (b - c) / 2 * Real.sin θ
    let q := (a - d) / 2 * Real.sin θ + (b - c) / 2 * Real.cos θ
    rot n e x (3 * n) = (a + d) / 2 + p ∧
    rot n e x (3 * n + 1) = (b + c) / 2 + q ∧
    rot n e x (3 * n + 2) = (b + c) / 2 - q ∧
    rot n e x (3 * n + 3) = (a + d) / 2 - p := by
  dsimp only [rot]
  norm_num

lemma rot_idle (n : ℕ) (e : ℝ) (x : Seq)
    (h : ((n : ℝ) + 2) * (x (3 * n) + x (3 * n + 3)) ≤ (n : ℝ) + 1) :
    rot n e x = x := by
  have ha : angle n (x (3 * n) + x (3 * n + 3)) = 0 := by
    simp [angle, max_eq_left (sub_nonpos.mpr h)]
  obtain ⟨ha', hb, hc, hd⟩ := rot_coords n e x
  rw [ha] at ha' hb hc hd
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, zero_add]
    at ha' hb hc hd
  funext i
  by_cases h₀ : i = 3 * n
  · subst i
    linarith
  by_cases h₁ : i = 3 * n + 1
  · subst i
    linarith
  by_cases h₂ : i = 3 * n + 2
  · subst i
    linarith
  by_cases h₃ : i = 3 * n + 3
  · subst i
    linarith
  exact rot_other n e x (by omega)

lemma rot_inverse (n : ℕ) (e : ℝ) (x : Seq) :
    rot n (-e) (rot n e x) = x := by
  obtain ⟨ha, hb, hc, hd⟩ := rot_coords n e x
  obtain ⟨ha', hb', hc', hd'⟩ := rot_coords n (-e) (rot n e x)
  have hs : rot n e x (3 * n) + rot n e x (3 * n + 3) = x (3 * n) + x (3 * n + 3) := by
    rw [ha, hd]
    ring
  simp only [hs, neg_mul, Real.cos_neg, Real.sin_neg] at ha' hb' hc' hd'
  rw [ha, hb, hc, hd] at ha' hb' hc' hd'
  have htrig := Real.sin_sq_add_cos_sq (e * angle n (x (3 * n) + x (3 * n + 3)))
  funext i
  by_cases h₀ : i = 3 * n
  · subst i
    rw [ha']
    linear_combination ((x (3 * n) - x (3 * n + 3)) / 2) * htrig
  by_cases h₁ : i = 3 * n + 1
  · subst i
    rw [hb']
    linear_combination ((x (3 * n + 1) - x (3 * n + 2)) / 2) * htrig
  by_cases h₂ : i = 3 * n + 2
  · subst i
    rw [hc']
    linear_combination (-(x (3 * n + 1) - x (3 * n + 2)) / 2) * htrig
  by_cases h₃ : i = 3 * n + 3
  · subst i
    rw [hd']
    linear_combination (-(x (3 * n) - x (3 * n + 3)) / 2) * htrig
  have hi : i < 3 * n ∨ 3 * n + 3 < i := by omega
  rw [rot_other n (-e) _ hi, rot_other n e _ hi]

lemma rot_cut {n m : ℕ} (e : ℝ) {x : Seq} (h : Cut m x) (hn : 3 * n + 3 ≤ m) :
    Cut m (rot n e x) :=
  fun i hi => (rot_other n e x (Or.inr (lt_of_le_of_lt hn hi))).trans (h i hi)

lemma rot_energy (n : ℕ) (e : ℝ) (x : Seq) {m : ℕ} (hm : 3 * n + 3 ≤ m) :
    energy m (rot n e x) = energy m x := by
  obtain ⟨ha, hb, hc, hd⟩ := rot_coords n e x
  let s : Finset ℕ := {3 * n, 3 * n + 1, 3 * n + 2, 3 * n + 3}
  have hs : s ⊆ Finset.range (m + 1) := by
    intro i hi
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at *
    omega
  have hrest : ∑ i ∈ Finset.range (m + 1) \ s, rot n e x i ^ 2 =
      ∑ i ∈ Finset.range (m + 1) \ s, x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hh := (Finset.mem_sdiff.mp hi).2
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hh
    rw [rot_other n e x (by omega)]
  have he : ∑ i ∈ s, rot n e x i ^ 2 = ∑ i ∈ s, x i ^ 2 := by
    have hn₀ : 3 * n ∉ ({3 * n + 1, 3 * n + 2, 3 * n + 3} : Finset ℕ) := by simp
    have hn₁ : 3 * n + 1 ∉ ({3 * n + 2, 3 * n + 3} : Finset ℕ) := by simp
    have hn₂ : 3 * n + 2 ∉ ({3 * n + 3} : Finset ℕ) := by simp
    simp only [s, Finset.sum_insert hn₀, Finset.sum_insert hn₁, Finset.sum_insert hn₂,
      Finset.sum_singleton, ha, hb, hc, hd]
    have htrig := Real.sin_sq_add_cos_sq (e * angle n (x (3 * n) + x (3 * n + 3)))
    linear_combination (((x (3 * n) - x (3 * n + 3)) ^ 2 +
      (x (3 * n + 1) - x (3 * n + 2)) ^ 2) / 2) * htrig
  unfold energy
  rw [← Finset.sum_sdiff hs (f := fun i => rot n e x i ^ 2),
    ← Finset.sum_sdiff hs (f := fun i => x i ^ 2), he, hrest]

lemma continuous_rot (n : ℕ) (e : ℝ) : Continuous (rot n e) := by
  apply continuous_pi
  intro i
  unfold rot angle
  split_ifs <;> fun_prop

lemma rot_stage {n m : ℕ} (e : ℝ) {x : Seq} (h : x ∈ finiteSphere m)
    (hn : 3 * n + 3 ≤ m) : rot n e x ∈ finiteSphere m :=
  ⟨rot_cut e h.1 hn, (rot_energy n e x hn).trans h.2⟩

noncomputable def turn (n : ℕ) (e : ℝ) (x : InfiniteSphere) : InfiniteSphere := by
  refine ⟨rot n e x.val, Set.mem_iUnion.mpr ?_⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp x.property
  exact ⟨max m (3 * n + 3),
    rot_stage e (sphere_mono hm (le_max_left _ _)) (le_max_right _ _)⟩

noncomputable def turnEquiv (n : ℕ) : InfiniteSphere ≃ InfiniteSphere where
  toFun := turn n 1
  invFun := turn n (-1)
  left_inv x := Subtype.ext (rot_inverse n 1 x.val)
  right_inv x := by
    apply Subtype.ext
    change rot n 1 (rot n (-1) x.val) = x.val
    simpa only [neg_neg] using rot_inverse n (-1) x.val

noncomputable def push : ℕ → InfiniteSphere ≃ InfiniteSphere
  | 0 => Equiv.refl _
  | n + 1 => (push n).trans (turnEquiv n)

noncomputable def pushSeq : ℕ → Seq → Seq
  | 0 => id
  | n + 1 => rot n 1 ∘ pushSeq n

noncomputable def pullSeq : ℕ → Seq → Seq
  | 0 => id
  | n + 1 => pullSeq n ∘ rot n (-1)

lemma push_val (n : ℕ) (x : InfiniteSphere) : (push n x).val = pushSeq n x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change rot n 1 (push n x).val = rot n 1 (pushSeq n x.val)
    rw [ih]

lemma pull_val (n : ℕ) (x : InfiniteSphere) : ((push n).symm x).val = pullSeq n x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change ((push n).symm (turn n (-1) x)).val = pullSeq n (rot n (-1) x.val)
    exact ih _

lemma continuous_pushSeq (n : ℕ) : Continuous (pushSeq n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (continuous_rot n 1).comp ih

lemma continuous_pullSeq (n : ℕ) : Continuous (pullSeq n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp (continuous_rot n (-1))

lemma push_stage (n m : ℕ) {x : InfiniteSphere} (hx : x.val ∈ finiteSphere m)
    (hn : 3 * n ≤ m) : (push n x).val ∈ finiteSphere m := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    change rot n 1 (push n x).val ∈ finiteSphere m
    exact rot_stage 1 (ih (by omega)) (by omega)

lemma pull_stage (n m : ℕ) {x : InfiniteSphere} (hx : x.val ∈ finiteSphere m)
    (hn : 3 * n ≤ m) : ((push n).symm x).val ∈ finiteSphere m := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    change ((push n).symm (turn n (-1) x)).val ∈ finiteSphere m
    exact ih (rot_stage (-1) hx (by omega)) (by omega)

lemma turn_pole (n : ℕ) : turn n 1 (pole n) = pole (n + 1) := by
  apply Subtype.ext
  change rot n 1 (axis (3 * n)) = axis (3 * (n + 1))
  obtain ⟨ha, hb, hc, hd⟩ := rot_coords n 1 (axis (3 * n))
  have hangle : angle n 1 = Real.pi := by
    unfold angle
    rw [show ((n : ℝ) + 2) * 1 - ((n : ℝ) + 1) = 1 by ring]
    norm_num
  have h₁ : 3 * n + 1 ≠ 3 * n := by omega
  have h₂ : 3 * n + 2 ≠ 3 * n := by omega
  have h₃ : 3 * n + 3 ≠ 3 * n := by omega
  simp only [axis, h₁, h₂, h₃, if_false, if_true, add_zero, hangle, one_mul,
    Real.cos_pi, Real.sin_pi] at ha hb hc hd
  norm_num at ha hb hc hd
  funext i
  rw [show 3 * (n + 1) = 3 * n + 3 by omega]
  by_cases h₀ : i = 3 * n
  · subst i
    simpa [axis, show 3 * n ≠ 3 * n + 3 by omega] using ha
  by_cases h₁' : i = 3 * n + 1
  · subst i
    simpa [axis, show 3 * n + 1 ≠ 3 * n + 3 by omega] using hb
  by_cases h₂' : i = 3 * n + 2
  · subst i
    simpa [axis, show 3 * n + 2 ≠ 3 * n + 3 by omega] using hc
  by_cases h₃' : i = 3 * n + 3
  · subst i
    simpa [axis] using hd
  rw [rot_other n 1 _ (by omega)]
  simp [axis, h₀, h₃']

lemma push_pole (n : ℕ) : push n (pole 0) = pole n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change turn n 1 (push n (pole 0)) = pole (n + 1)
    rw [ih, turn_pole]


lemma turn_idle_of_cut {m n : ℕ} (e : ℝ) {x : InfiniteSphere}
    (hx : Cut (3 * m) x.val) (hmn : m < n) : turn n e x = x := by
  apply Subtype.ext
  apply rot_idle
  rw [hx (3 * n) (by omega), hx (3 * n + 3) (by omega), add_zero, mul_zero]
  positivity

lemma pull_stable {m : ℕ} {x : InfiniteSphere} (hx : Cut (3 * m) x.val)
    {k : ℕ} (hk : m + 1 ≤ k) : (push k).symm x = (push (m + 1)).symm x := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    change (push k).symm (turn k (-1) x) = _
    rw [turn_idle_of_cut (-1) hx (by omega), ih]

lemma push_coord_bound {n : ℕ} {x : InfiniteSphere} {b : ℝ}
    (hx : Cut (3 * n) x.val) (hb : 0 ≤ b) (h : x.val (3 * n) ≤ b) :
    (turn n 1 x).val (3 * (n + 1)) ≤ b := by
  obtain ⟨_, _, _, hd⟩ := rot_coords n 1 x.val
  rw [hx (3 * n + 1) (by omega), hx (3 * n + 2) (by omega),
    hx (3 * n + 3) (by omega)] at hd
  rw [show 3 * (n + 1) = 3 * n + 3 by omega]
  change rot n 1 x.val (3 * n + 3) ≤ b
  rw [hd]
  simp only [add_zero, sub_zero, zero_div, zero_mul, one_mul]
  let c := Real.cos (angle n (x.val (3 * n)))
  change x.val (3 * n) / 2 - x.val (3 * n) / 2 * c ≤ b
  have hc₀ : 0 ≤ (1 - c) / 2 := by
    have := Real.cos_le_one (angle n (x.val (3 * n)))
    dsimp [c]
    linarith
  have hc₁ : (1 - c) / 2 ≤ 1 := by
    have := Real.neg_one_le_cos (angle n (x.val (3 * n)))
    dsimp [c]
    linarith
  calc
    _ = x.val (3 * n) * ((1 - c) / 2) := by ring
    _ ≤ b * ((1 - c) / 2) := mul_le_mul_of_nonneg_right h hc₀
    _ ≤ b := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc₁ hb

-- A bound on the leading coordinate persists under later rotations.
lemma push_stable_from {x : InfiniteSphere} {m N : ℕ} {b : ℝ}
    (hx : x.val ∈ finiteSphere (3 * m)) (hb : 0 ≤ b)
    (hcoord : (push m x).val (3 * m) ≤ b) (hmN : m ≤ N)
    (hthreshold : ∀ n : ℕ, N ≤ n → ((n : ℝ) + 2) * b ≤ (n : ℝ) + 1) :
    ∀ j : ℕ, N ≤ j → push j x = push N x := by
  have hcut (j : ℕ) (hj : m ≤ j) :
      (push j x).val ∈ finiteSphere (3 * j) :=
    push_stage j _ (sphere_mono hx (by omega)) le_rfl
  have hbound (j : ℕ) (hj : m ≤ j) : (push j x).val (3 * j) ≤ b := by
    induction j, hj using Nat.le_induction with
    | base => exact hcoord
    | succ j hj ih => exact push_coord_bound (hcut j hj).1 hb ih
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hmj : m ≤ j := le_trans hmN hj
    change turn j 1 (push j x) = push N x
    rw [← ih]
    apply Subtype.ext
    apply rot_idle
    rw [(hcut j hmj).1 (3 * j + 3) (by omega), add_zero]
    exact (mul_le_mul_of_nonneg_left (hbound j hmj) (by positivity)).trans (hthreshold j hj)

lemma enough_threshold {b : ℝ} (hb : b < 1) (m : ℕ) :
    ∃ N : ℕ, m ≤ N ∧ ∀ n : ℕ, N ≤ n → ((n : ℝ) + 2) * b ≤ (n : ℝ) + 1 := by
  have hpos : 0 < 1 - b := sub_pos.mpr hb
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - b))
  refine ⟨max m k, le_max_left _ _, ?_⟩
  intro n hn
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (le_max_right m k).trans hn
  have h₁ := (div_lt_iff₀ hpos).mp hk
  have h₂ := mul_le_mul_of_nonneg_right hkn hpos.le
  nlinarith

abbrev Punctured := {x : InfiniteSphere // x ≠ pole 0}

lemma exists_triple_cut (x : InfiniteSphere) : ∃ m : ℕ, Cut (3 * m) x.val := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp x.property
  exact ⟨m, cut_mono hm.1 (by omega)⟩

lemma push_coord_lt_one (x : Punctured) {m : ℕ} (hm : Cut (3 * m) x.val.val) :
    (push m x.val).val (3 * m) < 1 := by
  have hx := push_stage m _ (sphere_stage_of_cut x.val hm) le_rfl
  refine lt_of_le_of_ne (sphere_coord_le_one hx le_rfl) ?_
  intro h
  apply x.property
  apply (push m).injective
  rw [push_pole]
  exact Subtype.ext (coord_eq_one hx le_rfl h)

lemma push_eventual (x : Punctured) : ∃ N, ∀ j : ℕ, N ≤ j → push j x.val = push N x.val := by
  obtain ⟨m, hm⟩ := exists_triple_cut x.val
  let b := max 0 ((push m x.val).val (3 * m))
  have hb : b < 1 := max_lt (by norm_num) (push_coord_lt_one x hm)
  obtain ⟨N, hN, ht⟩ := enough_threshold hb m
  exact ⟨N, push_stable_from (sphere_stage_of_cut x.val hm) (le_max_left _ _)
    (le_max_right _ _) hN ht⟩

noncomputable def pushLimit (x : Punctured) : InfiniteSphere := by
  classical
  exact push (Nat.find (push_eventual x)) x.val

lemma pushLimit_eq (x : Punctured) {N : ℕ}
    (hN : ∀ j : ℕ, N ≤ j → push j x.val = push N x.val) :
    pushLimit x = push N x.val := by
  classical
  unfold pushLimit
  let k := Nat.find (push_eventual x)
  exact (Nat.find_spec (push_eventual x) (max k N) (le_max_left _ _)).symm.trans
    (hN _ (le_max_right _ _))

noncomputable def pullLimit (x : InfiniteSphere) : Punctured := by
  classical
  let m := Nat.find (exists_triple_cut x)
  refine ⟨(push (m + 1)).symm x, ?_⟩
  intro h
  have he : x = pole (m + 1) := by
    have he := congrArg (push (m + 1)) h
    simpa only [Equiv.apply_symm_apply, push_pole] using he
  have hz := Nat.find_spec (exists_triple_cut x) (3 * (m + 1)) (by omega)
  rw [he] at hz
  change axis (3 * (m + 1)) (3 * (m + 1)) = 0 at hz
  simp [axis] at hz

lemma pullLimit_eq (x : InfiniteSphere) {m : ℕ} (hm : Cut (3 * m) x.val) :
    (pullLimit x).val = (push (m + 1)).symm x := by
  classical
  change (push (Nat.find (exists_triple_cut x) + 1)).symm x = _
  let k := Nat.find (exists_triple_cut x)
  exact (pull_stable (Nat.find_spec (exists_triple_cut x))
    (k := max (k + 1) (m + 1)) (le_max_left _ _)).symm.trans
    (pull_stable hm (le_max_right _ _))

lemma pullLimit_eq_of_le (x : InfiniteSphere) {m N : ℕ} (hm : Cut (3 * m) x.val)
    (hN : m + 1 ≤ N) : (pullLimit x).val = (push N).symm x :=
  (pullLimit_eq x hm).trans (pull_stable hm hN).symm

-- Match the two stabilized limits using a common finite composition.
noncomputable def punctureEquiv : InfiniteSphere ≃ Punctured where
  toFun := pullLimit
  invFun := pushLimit
  left_inv x := by
    obtain ⟨m, hm⟩ := exists_triple_cut x
    obtain ⟨N, hN⟩ := push_eventual (pullLimit x)
    let k := max (m + 1) N
    have hk₁ : m + 1 ≤ k := le_max_left _ _
    have hk₂ : N ≤ k := le_max_right _ _
    rw [pushLimit_eq _ hN, ← hN k hk₂, pullLimit_eq_of_le x hm hk₁]
    exact Equiv.apply_symm_apply _ _
  right_inv x := by
    obtain ⟨m, hm⟩ := exists_triple_cut (pushLimit x)
    obtain ⟨N, hN⟩ := push_eventual x
    let k := max (m + 1) N
    have hk₁ : m + 1 ≤ k := le_max_left _ _
    have hk₂ : N ≤ k := le_max_right _ _
    apply Subtype.ext
    rw [pullLimit_eq_of_le _ hm hk₁, pushLimit_eq _ hN, ← hN k hk₂]
    exact Equiv.symm_apply_apply _ _

-- A coordinate map is continuous at the point and has locally bounded support.
def Controlled {X : Type*} [TopologicalSpace X] (f : X → Seq) (x : X) : Prop :=
  ContinuousAt f x ∧ ∃ n : ℕ, ∀ᶠ y in 𝓝 x, Cut n (f y)

lemma Controlled.triple {X : Type*} [TopologicalSpace X] {f : X → Seq} {x : X}
    (h : Controlled f x) : ∃ m : ℕ, ∀ᶠ y in 𝓝 x, Cut (3 * m) (f y) := by
  obtain ⟨m, hm⟩ := h.2
  exact ⟨m, hm.mono fun _ hy => cut_mono hy (by omega)⟩

lemma controlled_pullLimit {X : Type*} [TopologicalSpace X] (f : X → InfiniteSphere) (x : X)
    (h : Controlled (fun y => (f y).val) x) :
    Controlled (fun y => (pullLimit (f y)).val.val) x := by
  obtain ⟨m, hm⟩ := h.triple
  have he : (fun y => (pullLimit (f y)).val.val) =ᶠ[𝓝 x]
      fun y => pullSeq (m + 1) (f y).val :=
    hm.mono fun y hy => by
      change (pullLimit (f y)).val.val = pullSeq (m + 1) (f y).val
      rw [pullLimit_eq (f y) hy, pull_val]
  refine ⟨(continuousAt_congr he).mpr ((continuous_pullSeq (m + 1)).continuousAt.comp h.1), ?_⟩
  refine ⟨3 * (m + 1), hm.mono fun y hy => ?_⟩
  change Cut (3 * (m + 1)) (pullLimit (f y)).val.val
  rw [pullLimit_eq (f y) hy]
  exact (pull_stage (m + 1) _ (sphere_mono (sphere_stage_of_cut _ hy) (by omega)) le_rfl).1

lemma controlled_pushLimit {X : Type*} [TopologicalSpace X] (f : X → Punctured) (x : X)
    (h : Controlled (fun y => (f y).val.val) x) :
    Controlled (fun y => (pushLimit (f y)).val) x := by
  obtain ⟨m, hm⟩ := h.triple
  let a : X → ℝ := fun y => (push m (f y).val).val (3 * m)
  have ha : ContinuousAt a x := by
    change ContinuousAt (fun y => (push m (f y).val).val (3 * m)) x
    simp only [push_val]
    exact (continuous_apply (3 * m)).continuousAt.comp
      ((continuous_pushSeq _).continuousAt.comp h.1)
  have ha₁ : a x < 1 := push_coord_lt_one _ (mem_of_mem_nhds hm)
  let b := max 0 ((a x + 1) / 2)
  have hb₀ : 0 ≤ b := le_max_left _ _
  have hb₁ : b < 1 := max_lt (by norm_num) (by linarith)
  have hab : a x < b := lt_of_lt_of_le (by linarith : a x < (a x + 1) / 2) (le_max_right _ _)
  have he₁ : ∀ᶠ y in 𝓝 x, a y < b := ha.eventually_lt continuousAt_const hab
  obtain ⟨N, hN, ht⟩ := enough_threshold hb₁ m
  have he : ∀ᶠ y in 𝓝 x, pushLimit (f y) = push N (f y).val :=
    (hm.and he₁).mono fun y ⟨hy, hyb⟩ =>
      pushLimit_eq _ (push_stable_from (sphere_stage_of_cut _ hy) hb₀ hyb.le hN ht)
  have he' : (fun y => (pushLimit (f y)).val) =ᶠ[𝓝 x]
      fun y => pushSeq N (f y).val.val :=
    he.mono fun y hy => by
      change (pushLimit (f y)).val = pushSeq N (f y).val.val
      rw [hy, push_val]
  refine ⟨(continuousAt_congr he').mpr ((continuous_pushSeq N).continuousAt.comp h.1), ?_⟩
  refine ⟨3 * N, (hm.and he).mono fun y ⟨hy, heq⟩ => ?_⟩
  change Cut (3 * N) (pushLimit (f y)).val
  rw [heq]
  exact (push_stage N _ (sphere_mono (sphere_stage_of_cut _ hy) (by omega)) le_rfl).1

abbrev FiniteVec := {x : Seq // ∃ n : ℕ, Cut n x}

noncomputable def squareNorm (x : FiniteVec) : ℝ := by
  classical
  exact energy (Nat.find x.property) x.val

lemma squareNorm_eq (x : FiniteVec) {n : ℕ} (h : Cut n x.val) :
    squareNorm x = energy n x.val := by
  classical
  exact energy_eq (Nat.find_spec x.property) (Nat.find_min' x.property h)

lemma squareNorm_nonneg (x : FiniteVec) : 0 ≤ squareNorm x := by
  unfold squareNorm energy
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x.val i)

lemma energy_head (n : ℕ) (x : Seq) :
    energy (n + 1) x = x 0 ^ 2 + energy n (fun i => x (i + 1)) := by
  unfold energy
  rw [Finset.sum_range_succ']
  ac_rfl

lemma energy_scale (n : ℕ) (x : Seq) (c : ℝ) :
    energy n (fun i => x i * c) = energy n x * c ^ 2 := by
  simp only [energy, Finset.sum_mul, mul_pow]

lemma continuous_energy (n : ℕ) : Continuous (energy n) := by
  unfold energy
  fun_prop

lemma punctured_zero_ne (x : Punctured) : x.val.val 0 ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.val.property
  exact x.property (Subtype.ext (coord_eq_one hn (Nat.zero_le n) h))

-- Project from the pole on coordinate zero.
noncomputable def stereoSeq (x : Seq) : Seq :=
  fun i => x (i + 1) / (1 - x 0)

noncomputable def unstereoSeq (r : ℝ) (x : Seq) : Seq
  | 0 => (r - 1) / (r + 1)
  | i + 1 => x i * (2 / (r + 1))

lemma stereo_cut {n : ℕ} {x : Seq} (h : Cut n x) : Cut n (stereoSeq x) := by
  intro i hi
  simp [stereoSeq, h _ (by omega : n < i + 1)]

lemma unstereo_cut {n : ℕ} {x : Seq} (r : ℝ) (h : Cut n x) :
    Cut (n + 1) (unstereoSeq r x) := by
  intro i hi
  cases i with
  | zero => omega
  | succ i => simp [unstereoSeq, h _ (by omega : n < i)]

noncomputable def toVec (x : Punctured) : FiniteVec := by
  refine ⟨stereoSeq x.val.val, ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.val.property
  exact ⟨n, stereo_cut hn.1⟩

lemma fromVec_stage (x : FiniteVec) {n : ℕ} (hn : Cut n x.val) :
    unstereoSeq (squareNorm x) x.val ∈ finiteSphere (n + 1) := by
  refine ⟨unstereo_cut _ hn, ?_⟩
  let r := squareNorm x
  have hr : r + 1 ≠ 0 := by
    have := squareNorm_nonneg x
    change squareNorm x + 1 ≠ 0
    linarith
  change energy (n + 1) (unstereoSeq r x.val) = 1
  rw [energy_head]
  change ((r - 1) / (r + 1)) ^ 2 + energy n (fun i => x.val i * (2 / (r + 1))) = 1
  rw [energy_scale, ← squareNorm_eq x hn]
  change ((r - 1) / (r + 1)) ^ 2 + r * (2 / (r + 1)) ^ 2 = 1
  field_simp
  ring

noncomputable def fromVec (x : FiniteVec) : Punctured := by
  classical
  let r := squareNorm x
  let y : InfiniteSphere := ⟨unstereoSeq r x.val,
    Set.mem_iUnion.mpr ⟨Nat.find x.property + 1, fromVec_stage x (Nat.find_spec x.property)⟩⟩
  refine ⟨y, ?_⟩
  intro h
  have he := congrArg (fun z : InfiniteSphere => z.val 0) h
  change (r - 1) / (r + 1) = axis 0 0 at he
  rw [show axis 0 0 = 1 by rfl] at he
  have hr : r + 1 ≠ 0 := by
    have := squareNorm_nonneg x
    change squareNorm x + 1 ≠ 0
    linarith
  have := (div_eq_iff hr).mp he
  linarith

lemma stereo_round_trip (x : Punctured) : fromVec (toVec x) = x := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.val.property
  let a := x.val.val 0
  let r := squareNorm (toVec x)
  have ha : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (punctured_zero_ne x))
  have hr : r + 1 ≠ 0 := by
    have := squareNorm_nonneg (toVec x)
    change squareNorm (toVec x) + 1 ≠ 0
    linarith
  have hs : a ^ 2 + energy n (fun i => x.val.val (i + 1)) = 1 := by
    rw [← energy_head n x.val.val]
    exact (sphere_mono hn (by omega : n ≤ n + 1)).2
  have he : r = energy n (fun i => x.val.val (i + 1)) / (1 - a) ^ 2 := by
    unfold r
    rw [squareNorm_eq _ (show Cut n (toVec x).val from stereo_cut hn.1)]
    change energy n (fun i => x.val.val (i + 1) / (1 - x.val.val 0)) = _
    simp only [div_eq_mul_inv, energy_scale, inv_pow, a]
  have hp : (r + 1) * (1 - a) = 2 := by
    rw [he, show energy n (fun i => x.val.val (i + 1)) = 1 - a ^ 2 by linarith]
    field_simp
    ring
  have hscale : 2 / (r + 1) = 1 - a :=
    (div_eq_iff hr).mpr (by rw [mul_comm]; exact hp.symm)
  apply Subtype.ext
  apply Subtype.ext
  funext i
  cases i with
  | zero =>
    change (r - 1) / (r + 1) = a
    apply (div_eq_iff hr).mpr
    nlinarith [hp]
  | succ i =>
    change (x.val.val (i + 1) / (1 - a)) * (2 / (r + 1)) = x.val.val (i + 1)
    rw [hscale, div_mul_cancel₀ _ ha]

lemma unstereo_round_trip (x : FiniteVec) : toVec (fromVec x) = x := by
  let r := squareNorm x
  have hr : r + 1 ≠ 0 := by
    have := squareNorm_nonneg x
    change squareNorm x + 1 ≠ 0
    linarith
  have he : 1 - (r - 1) / (r + 1) = 2 / (r + 1) := by
    field_simp
    ring
  apply Subtype.ext
  funext i
  change (x.val i * (2 / (r + 1))) / (1 - (r - 1) / (r + 1)) = x.val i
  rw [he, mul_div_cancel_right₀ _ (div_ne_zero (by norm_num) hr)]

noncomputable def stereoEquiv : Punctured ≃ FiniteVec where
  toFun := toVec
  invFun := fromVec
  left_inv := stereo_round_trip
  right_inv := unstereo_round_trip

lemma controlled_toVec {X : Type*} [TopologicalSpace X] (f : X → Punctured) (x : X)
    (h : Controlled (fun y => (f y).val.val) x) :
    Controlled (fun y => (toVec (f y)).val) x := by
  have hc (i : ℕ) : ContinuousAt (fun y => (f y).val.val i) x :=
    (continuous_apply i).continuousAt.comp h.1
  refine ⟨continuousAt_pi.mpr fun i => ?_, ?_⟩
  · exact (hc (i + 1)).div (continuousAt_const.sub (hc 0))
      (sub_ne_zero.mpr (Ne.symm (punctured_zero_ne (f x))))
  · obtain ⟨n, hn⟩ := h.2
    exact ⟨n, hn.mono fun _ hy => stereo_cut hy⟩

lemma controlled_fromVec {X : Type*} [TopologicalSpace X] (f : X → FiniteVec) (x : X)
    (h : Controlled (fun y => (f y).val) x) :
    Controlled (fun y => (fromVec (f y)).val.val) x := by
  obtain ⟨n, hn⟩ := h.2
  have he : (fun y => squareNorm (f y)) =ᶠ[𝓝 x] fun y => energy n (f y).val :=
    hn.mono fun y hy => squareNorm_eq (f y) hy
  have hc : ContinuousAt (fun y => squareNorm (f y)) x :=
    (continuousAt_congr he).mpr ((continuous_energy n).continuousAt.comp h.1)
  have hcd : ContinuousAt (fun y => squareNorm (f y) + 1) x :=
    hc.add continuousAt_const
  have hp : squareNorm (f x) + 1 ≠ 0 := by linarith [squareNorm_nonneg (f x)]
  refine ⟨continuousAt_pi.mpr fun i => ?_, ⟨n + 1, hn.mono fun _ hy => unstereo_cut _ hy⟩⟩
  cases i with
  | zero => exact (hc.sub continuousAt_const).div hcd hp
  | succ i =>
    exact ((continuous_apply i).continuousAt.comp h.1).mul (continuousAt_const.div hcd hp)

noncomputable def chart : InfiniteSphere ≃ FiniteVec :=
  punctureEquiv.trans stereoEquiv

lemma controlled_chart {X : Type*} [TopologicalSpace X] (f : X → InfiniteSphere) (x : X)
    (h : Controlled (fun y => (f y).val) x) :
    Controlled (fun y => (chart (f y)).val) x :=
  controlled_toVec _ _ (controlled_pullLimit f x h)

lemma controlled_chart_symm {X : Type*} [TopologicalSpace X] (f : X → FiniteVec) (x : X)
    (h : Controlled (fun y => (f y).val) x) :
    Controlled (fun y => (chart.symm (f y)).val) x :=
  controlled_pushLimit _ _ (controlled_fromVec f x h)

def evenVec (x : FiniteVec) : FiniteVec := by
  refine ⟨fun i => x.val (2 * i), ?_⟩
  obtain ⟨n, hn⟩ := x.property
  exact ⟨n, fun i hi => hn _ (by omega)⟩

def oddVec (x : FiniteVec) : FiniteVec := by
  refine ⟨fun i => x.val (2 * i + 1), ?_⟩
  obtain ⟨n, hn⟩ := x.property
  exact ⟨n, fun i hi => hn _ (by omega)⟩

def interleaveSeq (x y : Seq) : Seq :=
  fun i => if i % 2 = 0 then x (i / 2) else y (i / 2)

lemma interleave_cut {n m : ℕ} {x y : Seq} (hx : Cut n x) (hy : Cut m y) :
    Cut (2 * max n m + 1) (interleaveSeq x y) := by
  intro i hi
  unfold interleaveSeq
  have hn := le_max_left n m
  have hm := le_max_right n m
  split_ifs
  · exact hx _ (by omega)
  · exact hy _ (by omega)

def interleave (x y : FiniteVec) : FiniteVec := by
  refine ⟨interleaveSeq x.val y.val, ?_⟩
  obtain ⟨n, hn⟩ := x.property
  obtain ⟨m, hm⟩ := y.property
  exact ⟨_, interleave_cut hn hm⟩

def splitVec : FiniteVec ≃ FiniteVec × FiniteVec where
  toFun x := (evenVec x, oddVec x)
  invFun x := interleave x.1 x.2
  left_inv x := by
    apply Subtype.ext
    funext i
    change (if i % 2 = 0 then x.val (2 * (i / 2)) else x.val (2 * (i / 2) + 1)) = x.val i
    have hdiv := Nat.div_add_mod i 2
    split_ifs with h
    · exact congrArg x.val (by simpa only [h, add_zero] using hdiv)
    · have hmod : i % 2 = 1 := by omega
      exact congrArg x.val (by simpa only [hmod] using hdiv)
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · change interleaveSeq x.1.val x.2.val (2 * i) = x.1.val i
      simp only [interleaveSeq, if_pos (show (2 * i) % 2 = 0 by omega),
        show 2 * i / 2 = i by omega]
    · change interleaveSeq x.1.val x.2.val (2 * i + 1) = x.2.val i
      simp only [interleaveSeq, if_neg (show (2 * i + 1) % 2 ≠ 0 by omega),
        show (2 * i + 1) / 2 = i by omega]

lemma controlled_even {X : Type*} [TopologicalSpace X] (f : X → FiniteVec) (x : X)
    (h : Controlled (fun y => (f y).val) x) :
    Controlled (fun y => (evenVec (f y)).val) x := by
  refine ⟨continuousAt_pi.mpr fun i => (continuous_apply (2 * i)).continuousAt.comp h.1, ?_⟩
  obtain ⟨n, hn⟩ := h.2
  exact ⟨n, hn.mono fun _ hy i hi => hy (2 * i) (by omega)⟩

lemma controlled_odd {X : Type*} [TopologicalSpace X] (f : X → FiniteVec) (x : X)
    (h : Controlled (fun y => (f y).val) x) :
    Controlled (fun y => (oddVec (f y)).val) x := by
  refine ⟨continuousAt_pi.mpr fun i => (continuous_apply (2 * i + 1)).continuousAt.comp h.1, ?_⟩
  obtain ⟨n, hn⟩ := h.2
  exact ⟨n, hn.mono fun _ hy i hi => hy (2 * i + 1) (by omega)⟩

lemma controlled_interleave {X : Type*} [TopologicalSpace X] (f g : X → FiniteVec) (x : X)
    (hf : Controlled (fun y => (f y).val) x) (hg : Controlled (fun y => (g y).val) x) :
    Controlled (fun y => (interleave (f y) (g y)).val) x := by
  refine ⟨continuousAt_pi.mpr fun i => ?_, ?_⟩
  · change ContinuousAt (fun y => if i % 2 = 0 then (f y).val (i / 2) else (g y).val (i / 2)) x
    by_cases hi : i % 2 = 0
    · simp only [hi, if_true]
      exact (continuous_apply (i / 2)).continuousAt.comp hf.1
    · simp only [hi, if_false]
      exact (continuous_apply (i / 2)).continuousAt.comp hg.1
  · obtain ⟨n, hn⟩ := hf.2
    obtain ⟨m, hm⟩ := hg.2
    exact ⟨_, (hn.and hm).mono fun _ ⟨hy, hz⟩ => interleave_cut hy hz⟩

-- Split the vector chart into even and odd coordinates and return each to the sphere.
noncomputable def encode : InfiniteSphere ≃ InfiniteSphere × InfiniteSphere :=
  chart.trans (splitVec.trans (Equiv.prodCongr chart.symm chart.symm))

lemma controlled_encode {X : Type*} [TopologicalSpace X] (f : X → InfiniteSphere) (x : X)
    (h : Controlled (fun y => (f y).val) x) :
    Controlled (fun y => (encode (f y)).1.val) x ∧
    Controlled (fun y => (encode (f y)).2.val) x := by
  have hc := controlled_chart f x h
  exact ⟨controlled_chart_symm (fun y => evenVec (chart (f y))) x (controlled_even _ x hc),
    controlled_chart_symm (fun y => oddVec (chart (f y))) x (controlled_odd _ x hc)⟩

lemma controlled_decode {X : Type*} [TopologicalSpace X] (f g : X → InfiniteSphere) (x : X)
    (hf : Controlled (fun y => (f y).val) x) (hg : Controlled (fun y => (g y).val) x) :
    Controlled (fun y => (encode.symm (f y, g y)).val) x :=
  controlled_chart_symm (fun y => interleave (chart (f y)) (chart (g y))) x
    (controlled_interleave _ _ x (controlled_chart f x hf) (controlled_chart g x hg))

def antipode (x : InfiniteSphere) : InfiniteSphere := by
  refine ⟨fun i => -x.val i, Set.mem_iUnion.mpr ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.property
  refine ⟨n, ?_, ?_⟩
  · intro i hi
    exact (congrArg Neg.neg (hn.1 i hi)).trans neg_zero
  · change (∑ i ∈ Finset.range (n + 1), (-x.val i) ^ 2) = 1
    simpa only [neg_sq] using hn.2

lemma antipode_antipode (x : InfiniteSphere) : antipode (antipode x) = x := by
  apply Subtype.ext
  funext i
  exact neg_neg _

lemma antipode_ne (x : InfiniteSphere) : antipode x ≠ x := by
  intro h
  have hz (i : ℕ) : x.val i = 0 := by
    have he := congrArg (fun z : InfiniteSphere => z.val i) h
    change -x.val i = x.val i at he
    linarith
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.property
  have he : energy n x.val = 1 := hn.2
  simp [energy, hz] at he

def flip (a : ZMod 2) (x : InfiniteSphere) : InfiniteSphere :=
  if a = 0 then x else antipode x

lemma zmod_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma flip_add (a b : ZMod 2) (x : InfiniteSphere) :
    flip (a + b) x = flip a (flip b x) := by
  have h₀ : (1 : ZMod 2) + 1 = 0 := by decide
  have h₁ : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_cases a with rfl | rfl <;> rcases zmod_cases b with rfl | rfl <;>
    simp [flip, h₀, h₁, antipode_antipode]

lemma flip_fixed (a : ZMod 2) (x : InfiniteSphere) (h : flip a x = x) : a = 0 := by
  by_contra ha
  exact antipode_ne x (by simpa only [flip, if_neg ha] using h)

lemma controlled_flip {X : Type*} [TopologicalSpace X] (a : ZMod 2)
    (f : X → InfiniteSphere) (x : X) (h : Controlled (fun y => (f y).val) x) :
    Controlled (fun y => (flip a (f y)).val) x := by
  by_cases ha : a = 0
  · simpa only [flip, if_pos ha] using h
  simp only [flip, if_neg ha]
  refine ⟨continuousAt_pi.mpr fun i => ((continuous_apply i).continuousAt.comp h.1).neg, ?_⟩
  obtain ⟨n, hn⟩ := h.2
  refine ⟨n, hn.mono fun y hy i hi => ?_⟩
  change -(f y).val i = 0
  exact (congrArg Neg.neg (hy i hi)).trans neg_zero

noncomputable def move (a : ZMod 2 × ZMod 2) (x : InfiniteSphere) : InfiniteSphere :=
  encode.symm (flip a.1 (encode x).1, flip a.2 (encode x).2)

lemma encode_move (a : ZMod 2 × ZMod 2) (x : InfiniteSphere) :
    encode (move a x) = (flip a.1 (encode x).1, flip a.2 (encode x).2) :=
  encode.apply_symm_apply _

lemma move_zero (x : InfiniteSphere) : move 0 x = x := by
  apply encode.injective
  simp only [encode_move, Prod.fst_zero, Prod.snd_zero, flip, if_true, Prod.eta]

lemma move_add (a b : ZMod 2 × ZMod 2) (x : InfiniteSphere) :
    move (a + b) x = move a (move b x) := by
  apply encode.injective
  simp only [encode_move, Prod.fst_add, Prod.snd_add, flip_add]

lemma move_fixed (a : ZMod 2 × ZMod 2) (x : InfiniteSphere) (h : move a x = x) : a = 0 := by
  have he := (encode_move a x).symm.trans (congrArg encode h)
  exact Prod.ext (flip_fixed _ _ (congrArg Prod.fst he)) (flip_fixed _ _ (congrArg Prod.snd he))

lemma move_involutive (a : ZMod 2 × ZMod 2) : Function.Involutive (move a) := by
  intro x
  have hz (b : ZMod 2) : b + b = 0 := by
    rcases zmod_cases b with rfl | rfl <;> decide
  have ha : a + a = 0 := Prod.ext (hz a.1) (hz a.2)
  rw [← move_add, ha, move_zero]

lemma controlled_move {X : Type*} [TopologicalSpace X] (a : ZMod 2 × ZMod 2)
    (f : X → InfiniteSphere) (x : X) (h : Controlled (fun y => (f y).val) x) :
    Controlled (fun y => (move a (f y)).val) x := by
  obtain ⟨h₁, h₂⟩ := controlled_encode f x h
  exact controlled_decode _ _ x (controlled_flip a.1 _ x h₁) (controlled_flip a.2 _ x h₂)

lemma continuous_stage (n : ℕ) : Continuous (stageInclusion n) :=
  continuous_iSup_rng (i := n) continuous_coinduced_rng

lemma controlled_continuousAt {X : Type*} [TopologicalSpace X] (f : X → InfiniteSphere) (x : X)
    (h : Controlled (fun y => (f y).val) x) : ContinuousAt f x := by
  classical
  obtain ⟨n, hn⟩ := h.2
  let z : ↥(finiteSphere n) := ⟨(f x).val, sphere_stage_of_cut _ (mem_of_mem_nhds hn)⟩
  let lift : X → ↥(finiteSphere n) := fun y =>
    if hy : Cut n (f y).val then ⟨(f y).val, sphere_stage_of_cut _ hy⟩ else z
  have hl : ∀ᶠ y in 𝓝 x, (lift y).val = (f y).val := by
    filter_upwards [hn] with y hy
    simp [lift, hy]
  have hc : ContinuousAt lift x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    ((continuousAt_congr hl).mpr h.1)
  have he : (stageInclusion n ∘ lift) =ᶠ[𝓝 x] f :=
    hl.mono fun y hy => Subtype.ext hy
  exact (continuousAt_congr he).mp ((continuous_stage n).continuousAt.comp hc)

-- Test continuity in the weak topology on each finite stage.
lemma move_continuous (a : ZMod 2 × ZMod 2) : Continuous (move a) := by
  apply continuous_iSup_dom.mpr
  intro n
  apply continuous_coinduced_dom.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : Controlled (fun y : ↥(finiteSphere n) => (stageInclusion n y).val) x :=
    ⟨continuous_subtype_val.continuousAt, ⟨n, Eventually.of_forall fun y => y.property.1⟩⟩
  exact controlled_continuousAt _ x (controlled_move a (stageInclusion n) x h)

noncomputable def moveHomeomorph (a : ZMod 2 × ZMod 2) : InfiniteSphere ≃ₜ InfiniteSphere where
  toEquiv := ⟨move a, move a, move_involutive a, move_involutive a⟩
  continuous_toFun := move_continuous a
  continuous_invFun := move_continuous a

noncomputable def kleinAction :
    Multiplicative (ZMod 2 × ZMod 2) →* (InfiniteSphere ≃ₜ InfiniteSphere) where
  toFun a := moveHomeomorph a.toAdd
  map_one' := Homeomorph.ext (fun x => move_zero x)
  map_mul' a b := Homeomorph.ext (fun x => move_add a.toAdd b.toAdd x)

end OMA.Mo208110

theorem OMA.solution : @OMA.S_mo_208110.claim := by
  refine ⟨OMA.Mo208110.kleinAction, ?_⟩
  intro g x hx
  exact OMA.Mo208110.move_fixed g.toAdd x hx
