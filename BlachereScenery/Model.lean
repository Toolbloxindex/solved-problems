module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Finite-Horizon RWRS Model, Path Combinatorics, and Exact `p = 1` Formula

This file formalizes the finite-horizon random walk in random scenery (RWRS) model from
Blachère, den Hollander, and Steif (2011) and `RESULT.md`:
- Step distribution `P(ΔS = 1) = (1 - ε) p`, `P(ΔS = -1) = (1 - ε)(1 - p)`, `P(ΔS = 0) = ε`.
- Paths `Path N` starting at `0` with steps in `{-1, 0, 1}`, step counts, range, height `H(x)`,
  and the discrete intermediate value theorem `range0 s = Finset.Icc s.minVal s.maxVal`.
- Literal independent product probability space `(Path n) × (SiteBox n → Bool)` with i.i.d.
  fair binary colors on `[-n, n]`.
- Exact scenery marginalization yielding `W_w(s) = P(S = s) * 2^{-R(s)}` for compatible paths
  and `0` otherwise, and `W0_w(b, s)` for `(Y_0 = b, Y_{1:n} = w)`.
- Positive cylinder probability `0 < cylinderProb p eps w` for all `0 < p ≤ 1`, `0 ≤ ε < 1`.
- Tower marginalization across word extensions `m ≤ n`.
- Exact `p = 1` conditional probability formula `g_n 1 ε w = ε * w_1 + (1 - ε) / 2`.
-/

@[expose] public section

namespace BlachereScenery

open scoped BigOperators

/-! ## 1. Walk Steps and Increment Probabilities -/

/-- A single increment of the lazy nearest-neighbor walk on `ℤ`. -/
inductive Step : Type
  | left
  | hold
  | right
  deriving DecidableEq, Repr

instance : Fintype Step where
  elems := {.left, .hold, .right}
  complete := fun s => by cases s <;> simp

/-- Integer value of a step in `{-1, 0, 1}`. -/
def Step.toInt : Step → ℤ
  | .left => -1
  | .hold => 0
  | .right => 1

/-- Convert an integer in `{-1, 0, 1}` to a `Step`. -/
def Step.ofInt (z : ℤ) : Step :=
  if z = 1 then .right else if z = -1 then .left else .hold

@[simp]
lemma Step.ofInt_toInt (st : Step) : Step.ofInt st.toInt = st := by
  cases st <;> rfl

lemma Step.toInt_ofInt {z : ℤ} (hz : |z| ≤ 1) : (Step.ofInt z).toInt = z := by
  have h1 : (-1 : ℤ) ≤ z := (abs_le.mp hz).1
  have h2 : z ≤ 1 := (abs_le.mp hz).2
  by_cases hz1 : z = 1
  · subst hz1; rfl
  · by_cases hzm1 : z = -1
    · subst hzm1; rfl
    · have hz0 : z = 0 := le_antisymm
        (Int.lt_add_one_iff.mp (lt_of_le_of_ne h2 hz1))
        (Int.le_of_sub_one_lt (lt_of_le_of_ne h1 (Ne.symm hzm1)))
      subst hz0; rfl

lemma Step.abs_toInt_le (st : Step) : |st.toInt| ≤ 1 := by
  cases st <;> decide

lemma Step.card_eq_three : Fintype.card Step = 3 := by
  decide

/-- Single-step probability `P(ΔS = st)` with bias `p` and holding probability `eps`. -/
def stepProb (p eps : ℝ) : Step → ℝ
  | .right => (1 - eps) * p
  | .left => (1 - eps) * (1 - p)
  | .hold => eps

lemma sum_stepProb (p eps : ℝ) : ∑ st : Step, stepProb p eps st = 1 := by
  have h : (Finset.univ : Finset Step) = {.left, .hold, .right} := rfl
  rw [h]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, stepProb]
  ring

lemma stepProb_nonneg {p eps : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (st : Step) : 0 ≤ stepProb p eps st := by
  cases st <;> simp only [stepProb] <;> nlinarith

lemma stepProb_right_pos {p eps : ℝ} (hp0 : 0 < p) (he1 : eps < 1) :
    0 < stepProb p eps .right := by
  simp only [stepProb]
  nlinarith

lemma stepProb_left_pos {p eps : ℝ} (hp1 : p < 1) (he1 : eps < 1) :
    0 < stepProb p eps .left := by
  simp only [stepProb]
  nlinarith

/-! ## 2. Lattice Paths Starting at `0` -/

/-- A lattice path `s = (s_0, ..., s_N)` starting at `s_0 = 0` with steps in `{-1, 0, 1}`. -/
structure Path (N : ℕ) where
  val : Fin (N + 1) → ℤ
  start : val 0 = 0
  step_bound : ∀ i : Fin N, |val i.succ - val i.castSucc| ≤ 1

@[ext]
theorem Path.ext {N : ℕ} {s t : Path N} (h : s.val = t.val) : s = t :=
  Path.casesOn (motive := fun s => ∀ t : Path N, s.val = t.val → s = t) s
    (fun sv ss sb t =>
      Path.casesOn (motive := fun t => sv = t.val → Path.mk sv ss sb = t) t
        (fun _tv ts tb h =>
          Eq.rec
            (motive := fun tv (_ : sv = tv) =>
              ∀ (ts : tv 0 = 0) (tb : ∀ i : Fin N, |tv i.succ - tv i.castSucc| ≤ 1),
                Path.mk sv ss sb = Path.mk tv ts tb)
            (fun _ _ => rfl) h ts tb))
    t h

instance {N : ℕ} : CoeFun (Path N) (fun _ => Fin (N + 1) → ℤ) := ⟨Path.val⟩

instance {N : ℕ} : DecidableEq (Path N) := fun s t =>
  decidable_of_iff (s.val = t.val) ⟨fun h => Path.ext h, fun h => congrArg Path.val h⟩

/-- The `i`-th step of path `s` (between time `i` and `i + 1`). -/
def Path.step {N : ℕ} (s : Path N) (i : Fin N) : Step :=
  Step.ofInt (s i.succ - s i.castSucc)

lemma Path.step_toInt {N : ℕ} (s : Path N) (i : Fin N) :
    (s.step i).toInt = s i.succ - s i.castSucc :=
  Step.toInt_ofInt (s.step_bound i)

lemma Path.val_succ {N : ℕ} (s : Path N) (i : Fin N) :
    s i.succ = s i.castSucc + (s.step i).toInt := by
  rw [s.step_toInt i, add_sub_cancel]

/-- Reconstruct a path from its sequence of `N` steps. -/
def Path.ofSteps {N : ℕ} (steps : Fin N → Step) : Path N where
  val i := ∑ j : Fin N, if j.val < i.val then (steps j).toInt else 0
  start := Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.not_lt_zero j.val)
  step_bound i := by
    have hdiff :
        (∑ j : Fin N, if j.val < i.succ.val then (steps j).toInt else 0) -
          (∑ j : Fin N, if j.val < i.castSucc.val then (steps j).toInt else 0) =
          (steps i).toInt := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · change (if i.val < i.val + 1 then (steps i).toInt else 0) -
            (if i.val < i.val then (steps i).toInt else 0) = (steps i).toInt
        rw [ite_eq_left (Nat.lt_succ_self i.val), ite_eq_right (Nat.lt_irrefl i.val), sub_zero]
      · intro j _ hji
        have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        change (if j.val < i.val + 1 then (steps j).toInt else 0) -
            (if j.val < i.val then (steps j).toInt else 0) = 0
        by_cases hlt : j.val < i.val
        · have hlt2 : j.val < i.val + 1 := Nat.lt_succ_of_lt hlt
          rw [ite_eq_left hlt2, ite_eq_left hlt, sub_self]
        · have hge : ¬ j.val < i.val + 1 :=
            Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm))
          rw [ite_eq_right hge, ite_eq_right hlt, sub_self]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiff]
    exact (steps i).abs_toInt_le

lemma Path.ofSteps_step {N : ℕ} (steps : Fin N → Step) (i : Fin N) :
    (Path.ofSteps steps).step i = steps i := by
  unfold Path.step
  have hdiff : (Path.ofSteps steps) i.succ - (Path.ofSteps steps) i.castSucc = (steps i).toInt := by
    change (∑ j : Fin N, if j.val < i.succ.val then (steps j).toInt else 0) -
      (∑ j : Fin N, if j.val < i.castSucc.val then (steps j).toInt else 0) = (steps i).toInt
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · change (if i.val < i.val + 1 then (steps i).toInt else 0) -
          (if i.val < i.val then (steps i).toInt else 0) = (steps i).toInt
      rw [ite_eq_left (Nat.lt_succ_self i.val), ite_eq_right (Nat.lt_irrefl i.val), sub_zero]
    · intro j _ hji
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      change (if j.val < i.val + 1 then (steps j).toInt else 0) -
          (if j.val < i.val then (steps j).toInt else 0) = 0
      by_cases hlt : j.val < i.val
      · have hlt2 : j.val < i.val + 1 := Nat.lt_succ_of_lt hlt
        rw [ite_eq_left hlt2, ite_eq_left hlt, sub_self]
      · have hge : ¬ j.val < i.val + 1 :=
          Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm))
        rw [ite_eq_right hge, ite_eq_right hlt, sub_self]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hdiff, Step.ofInt_toInt]

lemma Path.val_eq_sum_steps {N : ℕ} (s : Path N) (i : Fin (N + 1)) :
    s i = ∑ j : Fin N, if j.val < i.val then (s.step j).toInt else 0 := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    change s 0 = ∑ j : Fin N, if j.val < 0 then (s.step j).toInt else 0
    rw [s.start, Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.not_lt_zero j.val)]
  | succ m ih =>
    have hm' : m < N := Nat.lt_of_succ_lt_succ hm
    let k : Fin N := ⟨m, hm'⟩
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hstep := s.val_succ k
    have h1 : (⟨m + 1, hm⟩ : Fin (N + 1)) = k.succ := rfl
    have h2 : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (N + 1)) = k.castSucc := rfl
    rw [h1, hstep, ← h2, hprev]
    have hsplit :
        (∑ j : Fin N, if j.val < k.succ.val then (s.step j).toInt else 0) -
          (∑ j : Fin N, if j.val < k.castSucc.val then (s.step j).toInt else 0) =
          (s.step k).toInt := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · change (if k.val < k.val + 1 then (s.step k).toInt else 0) -
            (if k.val < k.val then (s.step k).toInt else 0) = (s.step k).toInt
        rw [ite_eq_left (Nat.lt_succ_self k.val), ite_eq_right (Nat.lt_irrefl k.val), sub_zero]
      · intro j _ hjk
        have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        change (if j.val < k.val + 1 then (s.step j).toInt else 0) -
            (if j.val < k.val then (s.step j).toInt else 0) = 0
        by_cases hlt : j.val < k.val
        · have hlt2 : j.val < k.val + 1 := Nat.lt_succ_of_lt hlt
          rw [ite_eq_left hlt2, ite_eq_left hlt, sub_self]
        · have hge : ¬ j.val < k.val + 1 :=
            Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm))
          rw [ite_eq_right hge, ite_eq_right hlt, sub_self]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hcast : (∑ j : Fin N, if j.val < m then (s.step j).toInt else 0) =
        ∑ j : Fin N, if j.val < k.castSucc.val then (s.step j).toInt else 0 := rfl
    rw [hcast, ← hsplit, add_sub_cancel]

/-- Bijection between paths of length `N` and step sequences `Fin N → Step`. -/
def Path.equivSteps (N : ℕ) : Path N ≃ (Fin N → Step) where
  toFun := Path.step
  invFun := Path.ofSteps
  left_inv s := by
    ext i
    exact (s.val_eq_sum_steps i).symm
  right_inv steps := by
    funext i
    exact Path.ofSteps_step steps i

instance {N : ℕ} : Fintype (Path N) :=
  Fintype.ofEquiv (Fin N → Step) (Path.equivSteps N).symm

/-- The all-right path `s_i = i`. -/
def Path.allRight (N : ℕ) : Path N where
  val i := (i.val : ℤ)
  start := by simp
  step_bound i := by simp

lemma Path.allRight_step (N : ℕ) (i : Fin N) : (Path.allRight N).step i = .right := by
  unfold Path.step Path.allRight
  have : ((i.succ.val : ℤ) - (i.castSucc.val : ℤ)) = 1 := by simp
  rw [this]
  rfl

lemma Path.abs_sub_le {N : ℕ} (s : Path N) (i j : Fin (N + 1)) :
    |s j - s i| ≤ |(j.val : ℤ) - (i.val : ℤ)| := by
  suffices h : ∀ a b : ℕ, (ha : a ≤ N) → (hb : b ≤ N) → a ≤ b →
      |s ⟨b, by omega⟩ - s ⟨a, by omega⟩| ≤ ((b - a : ℕ) : ℤ) by
    rcases le_total i.val j.val with hij | hji
    · have h1 := h i.val j.val (by omega) (by omega) hij
      have hcast : ((j.val - i.val : ℕ) : ℤ) = |(j.val : ℤ) - (i.val : ℤ)| := by
        rw [Nat.cast_sub hij, abs_of_nonneg (by omega)]
      rw [hcast] at h1
      exact h1
    · have h1 := h j.val i.val (by omega) (by omega) hji
      have hcast : ((i.val - j.val : ℕ) : ℤ) = |(j.val : ℤ) - (i.val : ℤ)| := by
        rw [Nat.cast_sub hji, abs_sub_comm, abs_of_nonneg (by omega)]
      rw [abs_sub_comm] at h1
      rw [hcast] at h1
      exact h1
  intro a b ha hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    let k : Fin N := ⟨a + d, by omega⟩
    have hstep := s.step_bound k
    have heq : s ⟨a + (d + 1), by omega⟩ - s ⟨a, by omega⟩ =
        (s k.succ - s k.castSucc) + (s ⟨a + d, by omega⟩ - s ⟨a, by omega⟩) := by
      change s ⟨a + d + 1, _⟩ - s ⟨a, _⟩ =
        (s ⟨a + d + 1, _⟩ - s ⟨a + d, _⟩) + (s ⟨a + d, _⟩ - s ⟨a, _⟩)
      ring
    rw [heq]
    calc |s k.succ - s k.castSucc + (s ⟨a + d, by omega⟩ - s ⟨a, by omega⟩)|
        ≤ |s k.succ - s k.castSucc| + |s ⟨a + d, by omega⟩ - s ⟨a, by omega⟩| := abs_add_le _ _
      _ ≤ 1 + ((a + d - a : ℕ) : ℤ) := add_le_add hstep hprev
      _ = ((a + (d + 1) - a : ℕ) : ℤ) := by omega

lemma Path.abs_le_idx {N : ℕ} (s : Path N) (i : Fin (N + 1)) : |s i| ≤ (i.val : ℤ) := by
  have h := s.abs_sub_le 0 i
  simp [s.start] at h
  exact h

lemma Path.abs_le_length {N : ℕ} (s : Path N) (i : Fin (N + 1)) : |s i| ≤ (N : ℤ) := by
  have hidx : ∀ m : ℕ, (hm : m ≤ N) → |s ⟨m, Nat.lt_succ_of_le hm⟩| ≤ (m : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro _
      change |s 0| ≤ (0 : ℤ)
      rw [s.start, abs_zero]
    | succ m ih =>
      intro hm
      let k : Fin N := ⟨m, hm⟩
      have hprev := ih (Nat.le_of_succ_le hm)
      have hstep := s.step_bound k
      have heq : s ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
          (s k.succ - s k.castSucc) + s ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ :=
        (sub_add_cancel _ _).symm
      rw [heq]
      calc |(s k.succ - s k.castSucc) + s ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩|
          ≤ |s k.succ - s k.castSucc| + |s ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩| := abs_add_le _ _
        _ ≤ 1 + (m : ℤ) := add_le_add hstep hprev
        _ = ((m + 1 : ℕ) : ℤ) := by rw [Int.natCast_add, Int.natCast_one, add_comm]
  exact (hidx i.val (Nat.le_of_lt_succ i.isLt)).trans
    (Int.ofNat_le.mpr (Nat.le_of_lt_succ i.isLt))

/-! ## 3. Range, Extrema, Height, and Discrete IVT -/

/-- All sites visited by `s` at times `0, ..., N`. -/
def Path.range0 {N : ℕ} (s : Path N) : Finset ℤ :=
  Finset.univ.image s.val

/-- All sites visited by `s` at times `1, ..., N`. -/
def Path.range1 {N : ℕ} (s : Path N) : Finset ℤ :=
  Finset.univ.image (fun i : Fin N => s i.succ)

/-- Number of distinct sites visited at times `1, ..., N` (`R(s)` in `RESULT.md`). -/
def Path.R {N : ℕ} (s : Path N) : ℕ := s.range1.card

/-- Number of distinct sites visited at times `0, ..., N`. -/
def Path.R0 {N : ℕ} (s : Path N) : ℕ := s.range0.card

lemma Path.range0_nonempty {N : ℕ} (s : Path N) : s.range0.Nonempty :=
  Finset.image_nonempty.mpr Finset.univ_nonempty

lemma Path.zero_mem_range0 {N : ℕ} (s : Path N) : (0 : ℤ) ∈ s.range0 :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, s.start⟩

lemma Path.range0_eq_insert_range1 {N : ℕ} (s : Path N) :
    s.range0 = insert 0 s.range1 := by
  ext z
  simp only [Path.range0, Path.range1, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ ?_ i
    · left; exact s.start
    · intro j; right; exact ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, s.start⟩
    · exact ⟨j.succ, rfl⟩

lemma Path.R_le_R0 {N : ℕ} (s : Path N) : s.R ≤ s.R0 := by
  unfold Path.R Path.R0
  rw [s.range0_eq_insert_range1]
  exact Finset.card_le_card (Finset.subset_insert 0 s.range1)

lemma Path.R0_le_R_add_one {N : ℕ} (s : Path N) : s.R0 ≤ s.R + 1 := by
  unfold Path.R Path.R0
  rw [s.range0_eq_insert_range1]
  exact Finset.card_insert_le 0 s.range1

/-- Minimum site visited by `s`. -/
def Path.minVal {N : ℕ} (s : Path N) : ℤ :=
  s.range0.min' s.range0_nonempty

/-- Maximum site visited by `s`. -/
def Path.maxVal {N : ℕ} (s : Path N) : ℤ :=
  s.range0.max' s.range0_nonempty

/-- Height / width `H(s) = max_i s_i - min_i s_i`. -/
def Path.height {N : ℕ} (s : Path N) : ℤ :=
  s.maxVal - s.minVal

/-- Nonnegative deficit `d = -min_i s_i`. -/
def Path.deficit {N : ℕ} (s : Path N) : ℕ :=
  (-s.minVal).toNat

lemma Path.minVal_le {N : ℕ} (s : Path N) (i : Fin (N + 1)) : s.minVal ≤ s i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma Path.le_maxVal {N : ℕ} (s : Path N) (i : Fin (N + 1)) : s i ≤ s.maxVal :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma Path.minVal_le_zero {N : ℕ} (s : Path N) : s.minVal ≤ 0 := by
  simpa [s.start] using s.minVal_le 0

lemma Path.zero_le_maxVal {N : ℕ} (s : Path N) : 0 ≤ s.maxVal := by
  simpa [s.start] using s.le_maxVal 0

lemma Path.neg_deficit_eq_minVal {N : ℕ} (s : Path N) : -(s.deficit : ℤ) = s.minVal := by
  have h := s.minVal_le_zero
  unfold Path.deficit
  omega

lemma Path.deficit_eq_neg_minVal {N : ℕ} (s : Path N) : (s.deficit : ℤ) = -s.minVal := by
  have := s.neg_deficit_eq_minVal
  omega

lemma Path.exists_eq_minVal {N : ℕ} (s : Path N) : ∃ i : Fin (N + 1), s i = s.minVal := by
  have hmem := Finset.min'_mem s.range0 s.range0_nonempty
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

lemma Path.exists_eq_maxVal {N : ℕ} (s : Path N) : ∃ i : Fin (N + 1), s i = s.maxVal := by
  have hmem := Finset.max'_mem s.range0 s.range0_nonempty
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

lemma Path.height_nonneg {N : ℕ} (s : Path N) : 0 ≤ s.height := by
  unfold Path.height
  linarith [s.minVal_le_zero, s.zero_le_maxVal]

/-- Discrete intermediate value theorem for nearest-neighbor paths. -/
lemma Path.exists_val_eq_of_between {N : ℕ} (s : Path N) (i j : Fin (N + 1)) (z : ℤ)
    (hlo : s i ≤ z) (hhi : z ≤ s j) : ∃ t : Fin (N + 1), s t = z := by
  rcases le_total i.val j.val with hij | hji
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing i with
    | zero =>
      have heq : i = j := Fin.ext (by omega)
      subst heq
      exact ⟨i, by omega⟩
    | succ d ih =>
      by_cases hiz : s i = z
      · exact ⟨i, hiz⟩
      · let k : Fin N := ⟨i.val, by omega⟩
        have hstep := s.step_bound k
        have hnext_le : s k.succ ≤ z := by
          have hk0 : s k.castSucc = s i := rfl
          have : s k.succ - s k.castSucc ≤ 1 := (abs_le.mp hstep).2
          omega
        exact ih k.succ hnext_le (by simp [k]; omega) (by simp [k]; omega)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hji
    induction d generalizing i with
    | zero =>
      have heq : i = j := Fin.ext (by omega)
      subst heq
      exact ⟨i, by omega⟩
    | succ d ih =>
      by_cases hiz : s i = z
      · exact ⟨i, hiz⟩
      · let k : Fin N := ⟨i.val - 1, by omega⟩
        have hstep := s.step_bound k
        have hk1 : k.succ = i := Fin.ext (by simp [k]; omega)
        have hprev_le : s k.castSucc ≤ z := by
          have : -(1 : ℤ) ≤ s k.succ - s k.castSucc := (abs_le.mp hstep).1
          rw [hk1] at this
          omega
        exact ih k.castSucc hprev_le (by simp [k]; omega) (by simp [k]; omega)

/-- Every lattice path visits a contiguous integer interval `[minVal, maxVal]`. -/
lemma Path.range0_eq_Icc {N : ℕ} (s : Path N) :
    s.range0 = Finset.Icc s.minVal s.maxVal := by
  ext z
  simp only [Finset.mem_Icc]
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    exact ⟨s.minVal_le i, s.le_maxVal i⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨i, hi⟩ := s.exists_eq_minVal
    obtain ⟨j, hj⟩ := s.exists_eq_maxVal
    rw [← hi] at hlo
    rw [← hj] at hhi
    obtain ⟨t, ht⟩ := s.exists_val_eq_of_between i j z hlo hhi
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩

lemma Path.R0_eq_height_add_one {N : ℕ} (s : Path N) :
    (s.R0 : ℤ) = s.height + 1 := by
  unfold Path.R0 Path.height
  rw [s.range0_eq_Icc, Int.card_Icc]
  have hle : s.minVal ≤ s.maxVal := le_trans s.minVal_le_zero s.zero_le_maxVal
  omega

/-! ## 4. Step Counts and Walk Probability -/

/-- Probability of realizing path `s` under `(p, eps)`. -/
def Path.walkProb (p eps : ℝ) {N : ℕ} (s : Path N) : ℝ :=
  ∏ i : Fin N, stepProb p eps (s.step i)

lemma Path.walkProb_nonneg {p eps : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    {N : ℕ} (s : Path N) : 0 ≤ s.walkProb p eps :=
  Finset.prod_nonneg fun i _ => stepProb_nonneg hp0 hp1 he0 he1 (s.step i)

lemma Path.walkProb_allRight (p eps : ℝ) (N : ℕ) :
    (Path.allRight N).walkProb p eps = ((1 - eps) * p) ^ N := by
  unfold Path.walkProb
  have : ∀ i : Fin N, stepProb p eps ((Path.allRight N).step i) = (1 - eps) * p := by
    intro i
    rw [Path.allRight_step]
    rfl
  simp [this]

lemma sum_walkProb (p eps : ℝ) (N : ℕ) : ∑ s : Path N, s.walkProb p eps = 1 := by
  rw [Fintype.sum_equiv (Path.equivSteps N) _
    (fun steps : Fin N → Step => ∏ i : Fin N, stepProb p eps (steps i))]
  · rw [← Fintype.prod_sum (fun (_ : Fin N) (st : Step) => stepProb p eps st)]
    simp [sum_stepProb]
  · intro s; rfl

/-- Number of occurrences of step `st` in path `s`. -/
def Path.countStep {N : ℕ} (st : Step) (s : Path N) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => s.step i = st)).card

def Path.countRight {N : ℕ} (s : Path N) : ℕ := s.countStep .right
def Path.countLeft {N : ℕ} (s : Path N) : ℕ := s.countStep .left
def Path.countHold {N : ℕ} (s : Path N) : ℕ := s.countStep .hold

lemma Path.count_sum {N : ℕ} (s : Path N) :
    s.countRight + s.countLeft + s.countHold = N := by
  have h1 :
      ∑ st : Step, (Finset.univ.filter (fun i : Fin N => s.step i = st)).card =
        (Finset.univ : Finset (Fin N)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.symm.trans hb)
  have hstep : (Finset.univ : Finset Step) = {.left, .hold, .right} := rfl
  rw [hstep] at h1
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, Finset.card_univ, Fintype.card_fin] at h1
  unfold Path.countRight Path.countLeft Path.countHold Path.countStep
  omega

lemma Path.displacement_eq_countRight_sub_countLeft {N : ℕ} (s : Path N) :
    s (Fin.last N) = (s.countRight : ℤ) - (s.countLeft : ℤ) := by
  have hval := s.val_eq_sum_steps (Fin.last N)
  have hlt : ∀ j : Fin N, j.val < (Fin.last N).val := fun j => j.isLt
  simp only [hlt, ↓reduceIte] at hval
  rw [hval]
  have hsplit : ∀ j : Fin N, (s.step j).toInt =
      (if s.step j = .right then (1 : ℤ) else 0) -
      (if s.step j = .left then (1 : ℤ) else 0) := by
    intro j
    cases s.step j <;> simp [Step.toInt]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
  unfold Path.countRight Path.countLeft Path.countStep
  rfl

lemma Path.walkProb_eq_pow_counts (p eps : ℝ) {N : ℕ} (s : Path N) :
    s.walkProb p eps =
      ((1 - eps) * p) ^ s.countRight *
      ((1 - eps) * (1 - p)) ^ s.countLeft *
      eps ^ s.countHold := by
  unfold Path.walkProb
  have hpart : (Finset.univ : Finset (Fin N)) =
      Finset.univ.biUnion (fun st : Step => Finset.univ.filter (fun i : Fin N => s.step i = st)) := by
    ext i; simp
  conv_lhs => rw [hpart]
  rw [Finset.prod_biUnion]
  · have hstep : (Finset.univ : Finset Step) = {.left, .hold, .right} := rfl
    rw [hstep]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      reduceCtorEq, or_self, not_false_eq_true]
    have hprod : ∀ st : Step,
        ∏ i ∈ Finset.univ.filter (fun i : Fin N => s.step i = st), stepProb p eps (s.step i) =
          (stepProb p eps st) ^ (s.countStep st) := by
      intro st
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin N => s.step i = st), stepProb p eps (s.step i)
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => s.step i = st), stepProb p eps st := by
            refine Finset.prod_congr rfl fun i hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hi]
        _ = (stepProb p eps st) ^ (s.countStep st) := by
            rw [Finset.prod_const]; rfl
    rw [hprod .left, hprod .hold, hprod .right]
    unfold Path.countRight Path.countLeft Path.countHold
    simp only [stepProb]
    ring
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hab (ha.symm.trans hb)

/-! ## 5. Compatibility and Literal Independent RWRS Probability Space -/

/-- Compatibility of path `s` with color word `w : Fin n → Bool` at times `1, ..., n`. -/
def Compatible {n : ℕ} (s : Path n) (w : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, s i.succ = s j.succ → w i = w j

instance {n : ℕ} (s : Path n) (w : Fin n → Bool) : Decidable (Compatible s w) := by
  unfold Compatible; infer_instance

/-- Extended word `(b, w_1, ..., w_n)` indexed by `Fin (n + 1)`. -/
def extendWord0 {n : ℕ} (b : Bool) (w : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases b w

/-- Compatibility of path `s` with initial color `b` and future word `w` at times `0, ..., n`. -/
def Compatible0 {n : ℕ} (s : Path n) (b : Bool) (w : Fin n → Bool) : Prop :=
  ∀ i j : Fin (n + 1), s i = s j → extendWord0 b w i = extendWord0 b w j

instance {n : ℕ} (s : Path n) (b : Bool) (w : Fin n → Bool) : Decidable (Compatible0 s b w) := by
  unfold Compatible0; infer_instance

/-- Compatibility of path `s` with an `(n + 1)`-symbol word at ALL times `0, ..., n`. -/
def CompatibleFull {n : ℕ} (s : Path n) (w : Fin (n + 1) → Bool) : Prop :=
  ∀ i j : Fin (n + 1), s i = s j → w i = w j

instance {n : ℕ} (s : Path n) (w : Fin (n + 1) → Bool) : Decidable (CompatibleFull s w) := by
  unfold CompatibleFull; infer_instance

/-- Path transformation `x ↦ y` preserves compatibility (`y i = y j → x i = x j`). -/
def PreservesCompat {N : ℕ} (x y : Path N) : Prop :=
  ∀ i j : Fin (N + 1), y i = y j → x i = x j

lemma Compatible.of_preservesCompat {n : ℕ} {x y : Path n} {w : Fin n → Bool}
    (hpres : PreservesCompat x y) (hcompat : Compatible x w) : Compatible y w :=
  fun i j hij => hcompat i j (hpres i.succ j.succ hij)

lemma Path.allRight_compatible {n : ℕ} (w : Fin n → Bool) :
    Compatible (Path.allRight n) w := by
  intro i j hij
  have : i = j := Fin.ext (by
    change ((i.val + 1 : ℕ) : ℤ) = ((j.val + 1 : ℕ) : ℤ) at hij
    omega)
  rw [this]

lemma Path.allRight_compatibleFull {n : ℕ} (w : Fin (n + 1) → Bool) :
    CompatibleFull (Path.allRight n) w := by
  intro i j hij
  have : i = j := Fin.ext (by
    change (i.val : ℤ) = (j.val : ℤ) at hij
    omega)
  rw [this]

noncomputable section

/-- The finite box of sites `[-n, n]` reachable in `n` steps. -/
abbrev SiteBox (n : ℕ) := { z : ℤ // z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) }

/-- Map position `s i` into `SiteBox n`. -/
def Path.siteBox {n : ℕ} (s : Path n) (i : Fin (n + 1)) : SiteBox n :=
  ⟨s i, Finset.mem_Icc.mpr (abs_le.mp (s.abs_le_length i))⟩

/-- Observed color `Y_i = C(S_i)`. -/
def observedColor {n : ℕ} (s : Path n) (c : SiteBox n → Bool) (i : Fin (n + 1)) : Bool :=
  c (s.siteBox i)

/-- Uniform probability of a single scenery configuration on `SiteBox n`. -/
def sceneryProb (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (Fintype.card (SiteBox n))

/-- Literal joint probability in the finite-horizon independent RWRS space. -/
def rwrsProb (p eps : ℝ) {n : ℕ}
    (E : Path n × (SiteBox n → Bool) → Prop) [DecidablePred E] : ℝ :=
  ∑ s : Path n, s.walkProb p eps *
    ∑ c : SiteBox n → Bool, if E (s, c) then sceneryProb n else 0

/-- Joint mass `W_w(s) = P(S = s, Y_{1:n} = w)` (closed-form expression). -/
def W (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (s : Path n) : ℝ :=
  if Compatible s w then s.walkProb p eps * (1 / 2 : ℝ) ^ s.R else 0

/-- Joint mass `W0_w(b, s) = P(S = s, Y_0 = b, Y_{1:n} = w)` (closed-form expression). -/
def W0 (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (b : Bool) (s : Path n) : ℝ :=
  if Compatible0 s b w then s.walkProb p eps * (1 / 2 : ℝ) ^ s.R0 else 0

/-- Joint mass `WFull_w(s)` observing colors at ALL times `0, ..., n`. -/
def WFull (p eps : ℝ) {n : ℕ} (w : Fin (n + 1) → Bool) (s : Path n) : ℝ :=
  if CompatibleFull s w then s.walkProb p eps * (1 / 2 : ℝ) ^ s.R0 else 0

/-- General scenery marginalization over any subset `T ⊆ Fin (n + 1)` of observed times. -/
lemma sum_scenery_matching {n : ℕ} (s : Path n) (T : Finset (Fin (n + 1)))
    (f : Fin (n + 1) → Bool) :
    (∑ c : SiteBox n → Bool,
        if (∀ i ∈ T, observedColor s c i = f i) then sceneryProb n else 0) =
      if (∀ i ∈ T, ∀ j ∈ T, s i = s j → f i = f j) then
        (1 / 2 : ℝ) ^ (T.image s.val).card
      else 0 := by
  by_cases hcompat : ∀ i ∈ T, ∀ j ∈ T, s i = s j → f i = f j
  · rw [ite_eq_left hcompat]
    let S : Finset (SiteBox n) := T.image s.siteBox
    have hScard : S.card = (T.image s.val).card := by
      have himg : T.image s.val = S.image Subtype.val := by
        ext z
        simp only [S, Finset.mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨s.siteBox i, ⟨i, hi, rfl⟩, rfl⟩
        · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨i, hi, rfl⟩
      rw [himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hfixed : ∃ g : S → Bool, ∀ (i : Fin (n + 1)) (hi : i ∈ T),
        g ⟨s.siteBox i, Finset.mem_image_of_mem _ hi⟩ = f i := by
      classical
      refine ⟨fun x => f (Classical.choose (Finset.mem_image.mp x.2)), fun i hi => ?_⟩
      let x : S := ⟨s.siteBox i, Finset.mem_image_of_mem _ hi⟩
      have hch := Classical.choose_spec (Finset.mem_image.mp x.2)
      have hseq : s (Classical.choose (Finset.mem_image.mp x.2)) = s i :=
        congrArg Subtype.val hch.2
      exact hcompat _ hch.1 i hi hseq
    obtain ⟨g, hg⟩ := hfixed
    have hiff : ∀ c : SiteBox n → Bool,
        (∀ i ∈ T, observedColor s c i = f i) ↔ (∀ (x : S), c x.1 = g x) := by
      intro c
      constructor
      · intro hc x
        rcases Finset.mem_image.mp x.2 with ⟨i, hi, hix⟩
        have hx : x = ⟨s.siteBox i, Finset.mem_image_of_mem _ hi⟩ := Subtype.ext hix.symm
        rw [hx, hg i hi]
        exact hc i hi
      · intro hc i hi
        have := hc ⟨s.siteBox i, Finset.mem_image_of_mem _ hi⟩
        rw [hg i hi] at this
        exact this
    have hsum :
        (∑ c : SiteBox n → Bool,
            if (∀ i ∈ T, observedColor s c i = f i) then sceneryProb n else 0) =
          ((Finset.univ.filter (fun c : SiteBox n → Bool => ∀ x : S, c x.1 = g x)).card : ℝ) *
            sceneryProb n := by
      simp_rw [hiff]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    let e : { c : SiteBox n → Bool // ∀ x : S, c x.1 = g x } ≃ ({ z : SiteBox n // z ∉ S } → Bool) :=
      { toFun := fun c z => c.1 z.1
        invFun := fun h => ⟨fun z => if hz : z ∈ S then g ⟨z, hz⟩ else h ⟨z, hz⟩,
          fun x => by simp [x.2]⟩
        left_inv := fun c => by
          apply Subtype.ext
          funext z
          by_cases hz : z ∈ S
          · simp [hz, c.2 ⟨z, hz⟩]
          · simp [hz]
        right_inv := fun h => by
          funext z
          simp [z.2] }
    have hcard :
        (Finset.univ.filter (fun c : SiteBox n → Bool => ∀ x : S, c x.1 = g x)).card =
          2 ^ (Fintype.card (SiteBox n) - S.card) := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
    rw [hcard, sceneryProb, ← hScard]
    have hle : S.card ≤ Fintype.card (SiteBox n) := S.card_le_univ
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hpow : ((1 / 2 : ℝ) ^ (Fintype.card (SiteBox n))) =
        ((1 / 2 : ℝ) ^ (Fintype.card (SiteBox n) - S.card)) * ((1 / 2 : ℝ) ^ S.card) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, ← mul_assoc, ← mul_pow]
    norm_num
  · rw [ite_eq_right hcompat]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right]
    intro hc
    apply hcompat
    intro i hi j hj hsij
    have hbox : s.siteBox i = s.siteBox j := Subtype.ext hsij
    have hi' := hc i hi
    have hj' := hc j hj
    unfold observedColor at hi' hj'
    rw [hbox] at hi'
    exact hi'.symm.trans hj'

/-- Cylinder event probability `P(Y_{1:n} = w)` in the literal RWRS space. -/
def cylinderProb (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  rwrsProb p eps (fun sc => ∀ i : Fin n, observedColor sc.1 sc.2 i.succ = w i)

/-- Joint event probability `P(Y_0 = b, Y_{1:n} = w)` in the literal RWRS space. -/
def cylinderProb0 (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (b : Bool) : ℝ :=
  rwrsProb p eps (fun sc =>
    observedColor sc.1 sc.2 0 = b ∧ ∀ i : Fin n, observedColor sc.1 sc.2 i.succ = w i)

/-- Exact formula `P(S = s, Y_{1:n} = w) = W_w(s)` derived from the literal RWRS space. -/
lemma cylinderProb_eq_sum_W (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) :
    cylinderProb p eps w = ∑ s : Path n, W p eps w s := by
  unfold cylinderProb rwrsProb W
  refine Finset.sum_congr rfl fun s _ => ?_
  let T : Finset (Fin (n + 1)) := Finset.univ.image Fin.succ
  let f : Fin (n + 1) → Bool := extendWord0 false w
  have hiff : ∀ c : SiteBox n → Bool,
      (∀ i : Fin n, observedColor s c i.succ = w i) ↔ (∀ j ∈ T, observedColor s c j = f j) := by
    intro c
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, f, extendWord0, Fin.cases_succ]
  have hcomp :
      (∀ i ∈ T, ∀ j ∈ T, s i = s j → f i = f j) ↔ Compatible s w := by
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, f, extendWord0, Fin.cases_succ, Compatible]
  have himg : T.image s.val = s.range1 := by
    ext z
    simp only [T, Path.range1, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.succ, ⟨i, rfl⟩, rfl⟩
  simp_rw [hiff]
  rw [sum_scenery_matching s T f, himg]
  by_cases hc : Compatible s w
  · rw [ite_eq_left (hcomp.mpr hc), ite_eq_left hc]; rfl
  · rw [ite_eq_right (mt hcomp.mp hc), ite_eq_right hc, mul_zero]

/-- Exact formula `P(S = s, Y_0 = b, Y_{1:n} = w) = W0_w(b, s)` derived from the literal RWRS space. -/
lemma cylinderProb0_eq_sum_W0 (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    cylinderProb0 p eps w b = ∑ s : Path n, W0 p eps w b s := by
  unfold cylinderProb0 rwrsProb W0
  refine Finset.sum_congr rfl fun s _ => ?_
  let T : Finset (Fin (n + 1)) := Finset.univ
  let f : Fin (n + 1) → Bool := extendWord0 b w
  have hiff : ∀ c : SiteBox n → Bool,
      (observedColor s c 0 = b ∧ ∀ i : Fin n, observedColor s c i.succ = w i) ↔
        (∀ j ∈ T, observedColor s c j = f j) := by
    intro c
    simp only [T, Finset.mem_univ, forall_true_left, f, extendWord0]
    constructor
    · rintro ⟨h0, hsucc⟩ j
      exact Fin.cases h0 hsucc j
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩
  have hcomp :
      (∀ i ∈ T, ∀ j ∈ T, s i = s j → f i = f j) ↔ Compatible0 s b w := by
    simp [T, f, Compatible0]
  have himg : T.image s.val = s.range0 := rfl
  simp_rw [hiff]
  rw [sum_scenery_matching s T f, himg]
  by_cases hc : Compatible0 s b w
  · rw [ite_eq_left (hcomp.mpr hc), ite_eq_left hc]; rfl
  · rw [ite_eq_right (mt hcomp.mp hc), ite_eq_right hc, mul_zero]

lemma W_nonneg {p eps : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    {n : ℕ} (w : Fin n → Bool) (s : Path n) : 0 ≤ W p eps w s := by
  unfold W
  split_ifs
  · exact mul_nonneg (s.walkProb_nonneg hp0 hp1 he0 he1) (by positivity)
  · exact le_rfl

lemma W0_nonneg {p eps : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    {n : ℕ} (w : Fin n → Bool) (b : Bool) (s : Path n) : 0 ≤ W0 p eps w b s := by
  unfold W0
  split_ifs
  · exact mul_nonneg (s.walkProb_nonneg hp0 hp1 he0 he1) (by positivity)
  · exact le_rfl

lemma WFull_nonneg {p eps : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    {n : ℕ} (w : Fin (n + 1) → Bool) (s : Path n) : 0 ≤ WFull p eps w s := by
  unfold WFull
  split_ifs
  · exact mul_nonneg (s.walkProb_nonneg hp0 hp1 he0 he1) (by positivity)
  · exact le_rfl

/-- Summing `W0` over `b ∈ {true, false}` recovers `W`. -/
lemma W0_true_add_false (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (s : Path n) :
    W0 p eps w true s + W0 p eps w false s = W p eps w s := by
  unfold W0 W
  by_cases h0 : (0 : ℤ) ∈ s.range1
  · have hR0 : s.R0 = s.R := by
      unfold Path.R0 Path.R
      rw [s.range0_eq_insert_range1, Finset.insert_eq_of_mem h0]
    rcases Finset.mem_image.mp h0 with ⟨k, _, hk⟩
    have hiff : ∀ b : Bool, Compatible0 s b w ↔ Compatible s w ∧ w k = b := by
      intro b
      constructor
      · intro hc
        refine ⟨fun i j hij => ?_, ?_⟩
        · simpa [extendWord0] using hc i.succ j.succ hij
        · have := hc k.succ 0 (by rw [hk, s.start])
          simpa [extendWord0] using this
      · rintro ⟨hc, hwk⟩ i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
        · rfl
        · have hj0 : s j'.succ = 0 := by rw [← hij, s.start]
          have := hc k j' (by rw [hk, hj0])
          simpa [extendWord0] using hwk.symm.trans this
        · have hi0 : s i'.succ = 0 := by rw [hij, s.start]
          have := hc i' k (by rw [hi0, hk])
          simpa [extendWord0] using this.trans hwk
        · simpa [extendWord0] using hc i' j' hij
    rw [hR0]
    by_cases hc : Compatible s w
    · cases hwk : w k
      · rw [ite_eq_right (by rw [hiff]; simp [hwk]), ite_eq_left ((hiff false).mpr ⟨hc, hwk⟩), ite_eq_left hc,
          zero_add]
      · rw [ite_eq_left ((hiff true).mpr ⟨hc, hwk⟩), ite_eq_right (by rw [hiff]; simp [hwk]), ite_eq_left hc,
          add_zero]
    · rw [ite_eq_right (by rw [hiff]; simp [hc]), ite_eq_right (by rw [hiff]; simp [hc]), ite_eq_right hc, add_zero]
  · have hR0 : s.R0 = s.R + 1 := by
      unfold Path.R0 Path.R
      rw [s.range0_eq_insert_range1, Finset.card_insert_of_notMem h0]
    have hne0 : ∀ i : Fin n, s i.succ ≠ 0 := fun i hi =>
      h0 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    have hiff : ∀ b : Bool, Compatible0 s b w ↔ Compatible s w := by
      intro b
      constructor
      · intro hc i j hij
        simpa [extendWord0] using hc i.succ j.succ hij
      · intro hc i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
        · rfl
        · exact absurd (by rw [← hij, s.start]) (hne0 j')
        · exact absurd (by rw [hij, s.start]) (hne0 i')
        · simpa [extendWord0] using hc i' j' hij
    rw [hR0, pow_succ]
    by_cases hc : Compatible s w
    · rw [ite_eq_left ((hiff true).mpr hc), ite_eq_left ((hiff false).mpr hc), ite_eq_left hc]
      ring
    · rw [ite_eq_right (mt (hiff true).mp hc), ite_eq_right (mt (hiff false).mp hc), ite_eq_right hc, add_zero]

lemma cylinderProb0_true_add_false (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) :
    cylinderProb0 p eps w true + cylinderProb0 p eps w false = cylinderProb p eps w := by
  rw [cylinderProb0_eq_sum_W0, cylinderProb0_eq_sum_W0, cylinderProb_eq_sum_W,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => W0_true_add_false p eps w s

/-- Every finite word `w` has strictly positive cylinder probability (witnessed by `allRight n`). -/
lemma cylinderProb_pos {p eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (w : Fin n → Bool) : 0 < cylinderProb p eps w := by
  rw [cylinderProb_eq_sum_W]
  have hall : 0 < W p eps w (Path.allRight n) := by
    unfold W
    rw [ite_eq_left (Path.allRight_compatible w), Path.walkProb_allRight]
    have hq : 0 < (1 - eps) * p := by nlinarith
    positivity
  exact lt_of_lt_of_le hall (Finset.single_le_sum
    (fun s _ => W_nonneg (le_of_lt hp0) hp1 he0 (le_of_lt he1) w s)
    (Finset.mem_univ (Path.allRight n)))

/-- Conditional probability `g_n(w) = P(Y_0 = 1 | Y_{1:n} = w)`. -/
def g_n (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  cylinderProb0 p eps w true / cylinderProb p eps w

/-! ## 6. Tower Marginalization Across Word Extensions (`m ≤ n`) -/

/-- Prefix restriction of a word `w : Fin n → Bool` to its first `m ≤ n` symbols. -/
def wordPrefix {n m : ℕ} (hmn : m ≤ n) (w : Fin n → Bool) : Fin m → Bool :=
  fun i => w ⟨i.val, by omega⟩

/-- Prefix restriction of a path `s : Path n` to its first `m ≤ n` steps. -/
def Path.take {n m : ℕ} (hmn : m ≤ n) (s : Path n) : Path m where
  val i := s ⟨i.val, by omega⟩
  start := s.start
  step_bound i := s.step_bound ⟨i.val, by omega⟩

lemma Path.take_step {n m : ℕ} (hmn : m ≤ n) (s : Path n) (i : Fin m) :
    (s.take hmn).step i = s.step ⟨i.val, by omega⟩ := rfl

lemma sum_walkProb_take {n m : ℕ} (hmn : m ≤ n) (p eps : ℝ) (s0 : Path m) :
    (∑ s : Path n with s.take hmn = s0, s.walkProb p eps) = s0.walkProb p eps := by
  let e : { s : Path n // s.take hmn = s0 } ≃ (Fin (n - m) → Step) :=
    { toFun := fun s j => s.1.step ⟨m + j.val, by omega⟩
      invFun := fun tail =>
        ⟨Path.ofSteps (fun i : Fin n =>
            if hi : i.val < m then s0.step ⟨i.val, hi⟩ else tail ⟨i.val - m, by omega⟩), by
          apply (Path.equivSteps m).injective
          funext i
          change (Path.ofSteps _).step ⟨i.val, by omega⟩ = s0.step i
          rw [Path.ofSteps_step]
          simp [i.isLt]⟩
      left_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext
        apply (Path.equivSteps n).injective
        funext i
        change (Path.ofSteps _).step i = s.step i
        rw [Path.ofSteps_step]
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte]
          rw [← hs]
          rfl
        · simp only [hi, ↓reduceDIte]
          congr 1
          ext
          dsimp
          omega
      right_inv := fun tail => by
        funext j
        change (Path.ofSteps _).step ⟨m + j.val, by omega⟩ = tail j
        rw [Path.ofSteps_step]
        have hnot : ¬ (m + j.val < m) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1
        ext
        dsimp
        omega }
  have hsub :
      (∑ s : Path n with s.take hmn = s0, s.walkProb p eps) =
        ∑ s : { s : Path n // s.take hmn = s0 }, s.1.walkProb p eps :=
    Finset.sum_subtype (Finset.univ.filter (fun s : Path n => s.take hmn = s0))
      (p := fun s : Path n => s.take hmn = s0)
      (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun s => s.walkProb p eps)
  rw [hsub]
  rw [Fintype.sum_equiv e _
    (fun tail => s0.walkProb p eps * ∏ j : Fin (n - m), stepProb p eps (tail j))]
  · rw [← Finset.mul_sum,
      ← Fintype.prod_sum (fun (_ : Fin (n - m)) (st : Step) => stepProb p eps st)]
    simp [sum_stepProb]
  · rintro ⟨s, hs⟩
    unfold Path.walkProb
    have hsplit : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter (fun i : Fin n => i.val < m)) ∪
        (Finset.univ.filter (fun i : Fin n => ¬ i.val < m)) := by
      ext i; simp [lt_or_ge]
    rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    · refine Finset.prod_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩)
        (fun i hi => by
          change stepProb p eps (s.step i) = stepProb p eps (s0.step ⟨i.val, _⟩)
          rw [← hs]
          rfl)
    · refine Finset.prod_bij (fun i hi => (⟨i.val - m, by
          have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - m)))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hval := congrArg Fin.val hab
          dsimp at hval
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨m + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩)
        (fun i hi => by
          have hi' := (Finset.mem_filter.mp hi).2
          dsimp [e]
          congr 2
          ext
          dsimp
          omega)

/-- Marginalization over all extensions `w : Fin n → Bool` of `v : Fin m → Bool`. -/
lemma sum_cylinderProb_extensions (p eps : ℝ) {n m : ℕ} (hmn : m ≤ n) (v : Fin m → Bool) :
    (∑ w : Fin n → Bool with wordPrefix hmn w = v, cylinderProb p eps w) =
      cylinderProb p eps v := by
  unfold cylinderProb rwrsProb
  rw [Finset.sum_comm]
  have hstep1 : ∀ s : Path n,
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => wordPrefix hmn w = v),
        s.walkProb p eps *
          ∑ c : SiteBox n → Bool,
            if (∀ i : Fin n, observedColor s c i.succ = w i) then sceneryProb n else 0) =
      s.walkProb p eps *
        ∑ c : SiteBox n → Bool,
          if (∀ i : Fin m, observedColor s c ⟨i.val + 1, by omega⟩ = v i) then sceneryProb n else 0 := by
    intro s
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    let w_c : Fin n → Bool := fun i => observedColor s c i.succ
    by_cases hmatch : ∀ i : Fin m, observedColor s c ⟨i.val + 1, by omega⟩ = v i
    · rw [ite_eq_left hmatch]
      rw [Finset.sum_eq_single w_c]
      · simp [w_c]
      · intro w _ hne
        rw [ite_eq_right]
        intro hw
        apply hne
        funext i
        exact (hw i).symm
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext i
        exact hmatch i
    · rw [ite_eq_right hmatch]
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [Finset.mem_filter] at hw
      rw [ite_eq_right]
      intro hwc
      apply hmatch
      intro i
      have := hwc ⟨i.val, by omega⟩
      have hv := congrFun hw.2 i
      simpa [wordPrefix] using this.trans hv
  simp_rw [hstep1]
  have hmarg : ∀ s : Path n,
      (∑ c : SiteBox n → Bool,
          if (∀ i : Fin m, observedColor s c ⟨i.val + 1, by omega⟩ = v i) then sceneryProb n else 0) =
        if Compatible (s.take hmn) v then (1 / 2 : ℝ) ^ (s.take hmn).R else 0 := by
    intro s
    let T : Finset (Fin (n + 1)) :=
      Finset.univ.image (fun i : Fin m => (⟨i.val + 1, by omega⟩ : Fin (n + 1)))
    let f : Fin (n + 1) → Bool := fun j =>
      if hj : 1 ≤ j.val ∧ j.val ≤ m then v ⟨j.val - 1, by omega⟩ else false
    have hiff : ∀ c : SiteBox n → Bool,
        (∀ i : Fin m, observedColor s c ⟨i.val + 1, by omega⟩ = v i) ↔
          (∀ j ∈ T, observedColor s c j = f j) := by
      intro c
      constructor
      · intro hc j hj
        rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
        have hcond : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m := ⟨by omega, by omega⟩
        simp only [f, hcond, Nat.add_sub_cancel]
        exact hc i
      · intro hc i
        have hi : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ∈ T :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have := hc _ hi
        have hcond : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m := ⟨by omega, by omega⟩
        simpa [f, hcond] using this
    have hcomp :
        (∀ i ∈ T, ∀ j ∈ T, s i = s j → f i = f j) ↔ Compatible (s.take hmn) v := by
      constructor
      · intro hc i j hij
        have hi : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ∈ T :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hj : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ T :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have h := hc _ hi _ hj hij
        have hci : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m := ⟨by omega, by omega⟩
        have hcj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ m := ⟨by omega, by omega⟩
        simpa [f, hci, hcj] using h
      · intro hc a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        have hci : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m := ⟨by omega, by omega⟩
        have hcj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ m := ⟨by omega, by omega⟩
        simp only [f, hci, hcj, Nat.add_sub_cancel]
        exact hc i j hab
    have himg : T.image s.val = (s.take hmn).range1 := by
      ext z
      simp only [T, Path.range1, Path.take, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨i.val + 1, by omega⟩, ⟨i, rfl⟩, rfl⟩
    simp_rw [hiff]
    rw [sum_scenery_matching s T f, himg]
    by_cases hc : Compatible (s.take hmn) v
    · rw [ite_eq_left (hcomp.mpr hc), ite_eq_left hc]; rfl
    · rw [ite_eq_right (mt hcomp.mp hc), ite_eq_right hc]
  simp_rw [hmarg]
  have hgroup :
      (∑ s : Path n, s.walkProb p eps *
          if Compatible (s.take hmn) v then (1 / 2 : ℝ) ^ (s.take hmn).R else 0) =
      ∑ s0 : Path m, ∑ s ∈ Finset.univ.filter (fun s : Path n => s.take hmn = s0),
        s.walkProb p eps * if Compatible s0 v then (1 / 2 : ℝ) ^ s0.R else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Path.take hmn) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hgroup]
  have hfinal : ∀ s0 : Path m,
      (∑ s ∈ Finset.univ.filter (fun s : Path n => s.take hmn = s0),
          s.walkProb p eps * if Compatible s0 v then (1 / 2 : ℝ) ^ s0.R else 0) =
        W p eps v s0 := by
    intro s0
    rw [← Finset.sum_mul, sum_walkProb_take hmn p eps s0]
    unfold W
    split_ifs <;> ring
  simp_rw [hfinal]
  rw [← cylinderProb_eq_sum_W]
  rfl

/-- Marginalization of `(Y_0 = b, Y_{1:n} = w)` over all extensions `w` of `v`. -/
lemma sum_cylinderProb0_extensions (p eps : ℝ) {n m : ℕ} (hmn : m ≤ n) (v : Fin m → Bool)
    (b : Bool) :
    (∑ w : Fin n → Bool with wordPrefix hmn w = v, cylinderProb0 p eps w b) =
      cylinderProb0 p eps v b := by
  unfold cylinderProb0 rwrsProb
  rw [Finset.sum_comm]
  have hstep1 : ∀ s : Path n,
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => wordPrefix hmn w = v),
        s.walkProb p eps *
          ∑ c : SiteBox n → Bool,
            if (observedColor s c 0 = b ∧ ∀ i : Fin n, observedColor s c i.succ = w i)
            then sceneryProb n else 0) =
      s.walkProb p eps *
        ∑ c : SiteBox n → Bool,
          if (observedColor s c 0 = b ∧ ∀ i : Fin m, observedColor s c ⟨i.val + 1, by omega⟩ = v i)
          then sceneryProb n else 0 := by
    intro s
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    let w_c : Fin n → Bool := fun i => observedColor s c i.succ
    by_cases hmatch : observedColor s c 0 = b ∧
        ∀ i : Fin m, observedColor s c ⟨i.val + 1, by omega⟩ = v i
    · rw [ite_eq_left hmatch]
      rw [Finset.sum_eq_single w_c]
      · simp [w_c, hmatch.1]
      · intro w _ hne
        rw [ite_eq_right]
        rintro ⟨_, hw⟩
        apply hne
        funext i
        exact (hw i).symm
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext i
        exact hmatch.2 i
    · rw [ite_eq_right hmatch]
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [Finset.mem_filter] at hw
      rw [ite_eq_right]
      rintro ⟨h0, hwc⟩
      apply hmatch
      refine ⟨h0, fun i => ?_⟩
      have := hwc ⟨i.val, by omega⟩
      have hv := congrFun hw.2 i
      simpa [wordPrefix] using this.trans hv
  simp_rw [hstep1]
  have hmarg : ∀ s : Path n,
      (∑ c : SiteBox n → Bool,
          if (observedColor s c 0 = b ∧ ∀ i : Fin m, observedColor s c ⟨i.val + 1, by omega⟩ = v i)
          then sceneryProb n else 0) =
        if Compatible0 (s.take hmn) b v then (1 / 2 : ℝ) ^ (s.take hmn).R0 else 0 := by
    intro s
    let T : Finset (Fin (n + 1)) :=
      Finset.univ.image (fun i : Fin (m + 1) => (⟨i.val, by omega⟩ : Fin (n + 1)))
    let f : Fin (n + 1) → Bool := fun j =>
      if hj : j.val ≤ m then extendWord0 b v ⟨j.val, by omega⟩ else false
    have hiff : ∀ c : SiteBox n → Bool,
        (observedColor s c 0 = b ∧ ∀ i : Fin m, observedColor s c ⟨i.val + 1, by omega⟩ = v i) ↔
          (∀ j ∈ T, observedColor s c j = f j) := by
      intro c
      constructor
      · rintro ⟨h0, hc⟩ j hj
        rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
        have hle : i.val ≤ m := by omega
        simp only [f, hle, ↓reduceDIte]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
        · simpa [extendWord0] using h0
        · simpa [extendWord0] using hc k
      · intro hc
        refine ⟨?_, fun i => ?_⟩
        · have hmem : (0 : Fin (n + 1)) ∈ T :=
            Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
          have := hc 0 hmem
          simpa [f, extendWord0] using this
        · have hmem : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ∈ T :=
            Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ i.succ, rfl⟩
          have := hc _ hmem
          have hle : i.val + 1 ≤ m := by omega
          simpa [f, hle, extendWord0] using this
    have hcomp :
        (∀ i ∈ T, ∀ j ∈ T, s i = s j → f i = f j) ↔ Compatible0 (s.take hmn) b v := by
      constructor
      · intro hc i j hij
        have hi : (⟨i.val, by omega⟩ : Fin (n + 1)) ∈ T :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hj : (⟨j.val, by omega⟩ : Fin (n + 1)) ∈ T :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have h := hc _ hi _ hj hij
        have hli : i.val ≤ m := by omega
        have hlj : j.val ≤ m := by omega
        simpa [f, hli, hlj] using h
      · intro hc a ha b' hb hab
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        have hli : i.val ≤ m := by omega
        have hlj : j.val ≤ m := by omega
        simp only [f, hli, hlj, ↓reduceDIte]
        exact hc i j hab
    have himg : T.image s.val = (s.take hmn).range0 := by
      ext z
      simp only [T, Path.range0, Path.take, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, ⟨i, rfl⟩, rfl⟩
    simp_rw [hiff]
    rw [sum_scenery_matching s T f, himg]
    by_cases hc : Compatible0 (s.take hmn) b v
    · rw [ite_eq_left (hcomp.mpr hc), ite_eq_left hc]; rfl
    · rw [ite_eq_right (mt hcomp.mp hc), ite_eq_right hc]
  simp_rw [hmarg]
  have hgroup :
      (∑ s : Path n, s.walkProb p eps *
          if Compatible0 (s.take hmn) b v then (1 / 2 : ℝ) ^ (s.take hmn).R0 else 0) =
      ∑ s0 : Path m, ∑ s ∈ Finset.univ.filter (fun s : Path n => s.take hmn = s0),
        s.walkProb p eps * if Compatible0 s0 b v then (1 / 2 : ℝ) ^ s0.R0 else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Path.take hmn) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hgroup]
  have hfinal : ∀ s0 : Path m,
      (∑ s ∈ Finset.univ.filter (fun s : Path n => s.take hmn = s0),
          s.walkProb p eps * if Compatible0 s0 b v then (1 / 2 : ℝ) ^ s0.R0 else 0) =
        W0 p eps v b s0 := by
    intro s0
    rw [← Finset.sum_mul, sum_walkProb_take hmn p eps s0]
    unfold W0
    split_ifs <;> ring
  simp_rw [hfinal]
  rw [← cylinderProb0_eq_sum_W0]
  rfl

/-! ## 7. Exact `p = 1` Conditional Probability Formula -/

/-- A path is nondecreasing if it takes no left steps. -/
def NondecPath {N : ℕ} (s : Path N) : Prop :=
  ∀ i : Fin N, s.step i ≠ .left

instance {N : ℕ} (s : Path N) : Decidable (NondecPath s) := by
  unfold NondecPath; infer_instance

lemma NondecPath.nonneg {N : ℕ} {s : Path N} (hs : NondecPath s) (i : Fin (N + 1)) :
    0 ≤ s i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => simp [s.start]
  | succ m ih =>
    let k : Fin N := ⟨m, by omega⟩
    have hprev := ih (by omega)
    have hstep := s.val_succ k
    have hne := hs k
    have hge : 0 ≤ (s.step k).toInt := by
      cases h : s.step k
      · exact absurd h hne
      · decide
      · decide
    change 0 ≤ s k.succ
    rw [hstep]
    change 0 ≤ s k.castSucc at hprev
    omega

lemma Path.walkProb_one_eq_zero_of_not_nondec {eps : ℝ} {N : ℕ} {s : Path N}
    (hs : ¬ NondecPath s) : s.walkProb 1 eps = 0 := by
  unfold NondecPath at hs
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  unfold Path.walkProb
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hi]
  simp [stepProb]

/-- Prepend a step `st` to a path `q : Path m` to obtain a path of length `m + 1`. -/
def Path.cons {m : ℕ} (st : Step) (q : Path m) : Path (m + 1) :=
  Path.ofSteps (Fin.cases st q.step)

lemma Path.cons_step_zero {m : ℕ} (st : Step) (q : Path m) :
    (Path.cons st q).step 0 = st := by
  unfold Path.cons
  rw [Path.ofSteps_step]
  rfl

lemma Path.cons_step_succ {m : ℕ} (st : Step) (q : Path m) (i : Fin m) :
    (Path.cons st q).step i.succ = q.step i := by
  unfold Path.cons
  rw [Path.ofSteps_step]
  rfl

lemma Path.cons_val_succ {m : ℕ} (st : Step) (q : Path m) (i : Fin (m + 1)) :
    (Path.cons st q) i.succ = st.toInt + q i := by
  rcases i with ⟨r, hr⟩
  induction r with
  | zero =>
    have h := (Path.cons st q).val_succ 0
    have h0 : (Path.cons st q) (0 : Fin (m + 1)).castSucc = 0 := (Path.cons st q).start
    rw [h0, Path.cons_step_zero] at h
    have hq0 : q ⟨0, hr⟩ = 0 := q.start
    change (Path.cons st q) (0 : Fin (m + 1)).succ = st.toInt + q ⟨0, hr⟩
    rw [h, hq0]
    omega
  | succ r ih =>
    let k : Fin m := ⟨r, by omega⟩
    have hprev := ih (by omega)
    have h1 := (Path.cons st q).val_succ k.succ
    have h2 := q.val_succ k
    rw [Path.cons_step_succ] at h1
    change (Path.cons st q) k.succ.succ = st.toInt + q k.succ
    rw [h1, h2]
    change (Path.cons st q) k.succ.castSucc = st.toInt + q k.castSucc at hprev
    omega

lemma Path.cons_walkProb {m : ℕ} (p eps : ℝ) (st : Step) (q : Path m) :
    (Path.cons st q).walkProb p eps = stepProb p eps st * q.walkProb p eps := by
  unfold Path.walkProb
  rw [Fin.prod_univ_succ, Path.cons_step_zero]
  simp_rw [Path.cons_step_succ]

/-- Drop the first step of a path `s : Path (m + 1)`, shifting so it starts at `0`. -/
def Path.tail {m : ℕ} (s : Path (m + 1)) : Path m :=
  Path.ofSteps (fun i : Fin m => s.step i.succ)

lemma Path.cons_tail {m : ℕ} (s : Path (m + 1)) :
    Path.cons (s.step 0) s.tail = s := by
  apply (Path.equivSteps (m + 1)).injective
  funext i
  change (Path.cons (s.step 0) s.tail).step i = s.step i
  refine Fin.cases ?_ ?_ i
  · exact Path.cons_step_zero _ _
  · intro j
    rw [Path.cons_step_succ]
    unfold Path.tail
    exact Path.ofSteps_step _ j

lemma Path.tail_cons {m : ℕ} (st : Step) (q : Path m) :
    (Path.cons st q).tail = q := by
  apply (Path.equivSteps m).injective
  funext i
  change (Path.cons st q).tail.step i = q.step i
  unfold Path.tail
  rw [Path.ofSteps_step, Path.cons_step_succ]

lemma Path.cons_range1_eq_image {m : ℕ} (st : Step) (q : Path m) :
    (Path.cons st q).range1 = q.range0.image (fun z => st.toInt + z) := by
  ext z
  simp only [Path.range1, Path.range0, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨q i, ⟨i, rfl⟩, (Path.cons_val_succ st q i).symm⟩
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, Path.cons_val_succ st q i⟩

lemma Path.cons_R_eq_R0 {m : ℕ} (st : Step) (q : Path m) :
    (Path.cons st q).R = q.R0 := by
  unfold Path.R Path.R0
  rw [Path.cons_range1_eq_image, Finset.card_image_of_injective]
  intro a b hab
  dsimp at hab
  omega

lemma Path.cons_compatible_iff {m : ℕ} (st : Step) (q : Path m) (w : Fin (m + 1) → Bool) :
    Compatible (Path.cons st q) w ↔ CompatibleFull q w := by
  constructor
  · intro hc i j hij
    exact hc i j (by rw [Path.cons_val_succ, Path.cons_val_succ, hij])
  · intro hc i j hij
    rw [Path.cons_val_succ, Path.cons_val_succ] at hij
    exact hc i j (by omega)

/-- Exact formula for `p = 1` (`RESULT.md`, Section "Comparing cylinders"):
`g_n(1, ε, w) = ε * w_1 + (1 - ε) / 2` for every `n ≥ 1`, `0 ≤ ε < 1`, and word `w`. -/
theorem g_n_one_eq {eps : ℝ} (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    g_n 1 eps w = eps * (if w ⟨0, hn⟩ then (1 : ℝ) else 0) + (1 - eps) / 2 := by
  cases n with
  | zero => omega
  | succ m =>
    let Q : ℝ := ∑ q : Path m with NondecPath q, WFull 1 eps w q
    have hQpos : 0 < Q := by
      have hall_nd : NondecPath (Path.allRight m) := fun i => by
        rw [Path.allRight_step]; decide
      have hall_pos : 0 < WFull 1 eps w (Path.allRight m) := by
        unfold WFull
        rw [ite_eq_left (Path.allRight_compatibleFull w), Path.walkProb_allRight]
        have h1 : 0 < (1 - eps) * 1 := by linarith
        positivity
      exact lt_of_lt_of_le hall_pos (Finset.single_le_sum
        (fun q _ => WFull_nonneg (by norm_num) le_rfl he0 (le_of_lt he1) w q)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_nd⟩))
    let eSplit : Path (m + 1) ≃ Step × Path m :=
      { toFun := fun s => (s.step 0, s.tail)
        invFun := fun sq => Path.cons sq.1 sq.2
        left_inv := fun s => Path.cons_tail s
        right_inv := fun ⟨st, q⟩ => Prod.ext (Path.cons_step_zero st q) (Path.tail_cons st q) }
    have hW_cons : ∀ (st : Step) (q : Path m),
        W 1 eps w (Path.cons st q) = stepProb 1 eps st * WFull 1 eps w q := by
      intro st q
      unfold W WFull
      rw [Path.cons_walkProb, Path.cons_R_eq_R0]
      by_cases hcf : CompatibleFull q w
      · rw [ite_eq_left ((Path.cons_compatible_iff st q w).mpr hcf), ite_eq_left hcf]; ring
      · rw [ite_eq_right (mt (Path.cons_compatible_iff st q w).mp hcf), ite_eq_right hcf, mul_zero]
    have hW0_hold : ∀ (q : Path m),
        W0 1 eps w true (Path.cons .hold q) =
          eps * (if w 0 then (1 : ℝ) else 0) * WFull 1 eps w q := by
      intro q
      have h0mem : (0 : ℤ) ∈ (Path.cons .hold q).range1 := by
        refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, ?_⟩
        rw [Path.cons_val_succ, q.start]
        rfl
      have hR0 : (Path.cons .hold q).R0 = q.R0 := by
        rw [← Path.cons_R_eq_R0 .hold q]
        unfold Path.R0 Path.R
        rw [(Path.cons .hold q).range0_eq_insert_range1, Finset.insert_eq_of_mem h0mem]
      have hcompat0 : Compatible0 (Path.cons .hold q) true w ↔ CompatibleFull q w ∧ w 0 = true := by
        constructor
        · intro hc
          refine ⟨(Path.cons_compatible_iff .hold q w).mp (fun i j hij => ?_), ?_⟩
          · simpa [extendWord0] using hc i.succ j.succ hij
          · have h10 : (Path.cons .hold q) (0 : Fin (m + 1)).succ = (Path.cons .hold q) 0 := by
              rw [Path.cons_val_succ, q.start, (Path.cons .hold q).start]; rfl
            have := hc (0 : Fin (m + 1)).succ 0 h10
            simpa only [extendWord0, Fin.cases_succ, Fin.cases_zero] using this
        · rintro ⟨hc, hw0⟩ i j
          have hc' := (Path.cons_compatible_iff .hold q w).mpr hc
          have h01 : (Path.cons .hold q) (0 : Fin (m + 1)).succ = 0 := by
            rw [Path.cons_val_succ, q.start]; rfl
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
          · rfl
          · have hj0 : (Path.cons .hold q) j'.succ = 0 := by
              rw [← hij, (Path.cons .hold q).start]
            have := hc' 0 j' (by rw [h01, hj0])
            simpa [extendWord0, hw0] using this
          · have hi0 : (Path.cons .hold q) i'.succ = 0 := by
              rw [hij, (Path.cons .hold q).start]
            have := hc' i' 0 (by rw [hi0, h01])
            simpa [extendWord0, hw0] using this
          · simpa [extendWord0] using hc' i' j' hij
      unfold W0 WFull
      rw [hR0, Path.cons_walkProb]
      simp only [stepProb]
      by_cases hcf : CompatibleFull q w <;> cases hw0 : w 0
      · rw [ite_eq_right (by rw [hcompat0]; simp [hw0]), ite_eq_left hcf]; simp
      · rw [ite_eq_left (hcompat0.mpr ⟨hcf, hw0⟩), ite_eq_left hcf]; simp; ring
      · rw [ite_eq_right (by rw [hcompat0]; simp [hcf]), ite_eq_right hcf]; simp
      · rw [ite_eq_right (by rw [hcompat0]; simp [hcf]), ite_eq_right hcf]; simp
    have hW0_right : ∀ (q : Path m), NondecPath q →
        W0 1 eps w true (Path.cons .right q) =
          ((1 - eps) / 2) * WFull 1 eps w q := by
      intro q hq
      have h0not : (0 : ℤ) ∉ (Path.cons .right q).range1 := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        rw [Path.cons_val_succ] at hi
        have hqi := hq.nonneg i
        change (1 : ℤ) + q i = 0 at hi
        omega
      have hR0 : (Path.cons .right q).R0 = q.R0 + 1 := by
        rw [← Path.cons_R_eq_R0 .right q]
        unfold Path.R0 Path.R
        rw [(Path.cons .right q).range0_eq_insert_range1, Finset.card_insert_of_notMem h0not]
      have hne0 : ∀ i : Fin (m + 1), (Path.cons .right q) i.succ ≠ 0 := fun i hi =>
        h0not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      have hcompat0 : Compatible0 (Path.cons .right q) true w ↔ CompatibleFull q w := by
        rw [← Path.cons_compatible_iff .right q w]
        constructor
        · intro hc i j hij
          simpa [extendWord0] using hc i.succ j.succ hij
        · intro hc i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
          · rfl
          · exact absurd (by rw [← hij, (Path.cons .right q).start]) (hne0 j')
          · exact absurd (by rw [hij, (Path.cons .right q).start]) (hne0 i')
          · simpa [extendWord0] using hc i' j' hij
      unfold W0 WFull
      rw [hR0, pow_succ, Path.cons_walkProb]
      simp only [stepProb]
      by_cases hcf : CompatibleFull q w
      · rw [ite_eq_left (hcompat0.mpr hcf), ite_eq_left hcf]; ring
      · rw [ite_eq_right (mt hcompat0.mp hcf), ite_eq_right hcf, mul_zero]
    have hden : cylinderProb 1 eps w = Q := by
      rw [cylinderProb_eq_sum_W, Fintype.sum_equiv eSplit _ (fun sq => W 1 eps w (Path.cons sq.1 sq.2))]
      · rw [Fintype.sum_prod_type]
        have hstep : (Finset.univ : Finset Step) = {.left, .hold, .right} := rfl
        rw [hstep]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          reduceCtorEq, or_self, not_false_eq_true, hW_cons, stepProb]
        have hfilter : ∑ q : Path m, WFull 1 eps w q = Q := by
          unfold Q
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
          have hnd : ¬ NondecPath q := by simpa using hnot
          unfold WFull
          split_ifs
          · rw [Path.walkProb_one_eq_zero_of_not_nondec hnd, zero_mul]
          · rfl
        simp_rw [← Finset.mul_sum, hfilter]
        ring
      · intro s; dsimp [eSplit]; rw [Path.cons_tail]
    have hnum : cylinderProb0 1 eps w true =
        (eps * (if w ⟨0, hn⟩ then (1 : ℝ) else 0) + (1 - eps) / 2) * Q := by
      rw [cylinderProb0_eq_sum_W0,
        Fintype.sum_equiv eSplit _ (fun sq => W0 1 eps w true (Path.cons sq.1 sq.2))]
      · rw [Fintype.sum_prod_type]
        have hstep : (Finset.univ : Finset Step) = {.left, .hold, .right} := rfl
        rw [hstep]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          reduceCtorEq, or_self, not_false_eq_true]
        have hleft : ∑ q : Path m, W0 1 eps w true (Path.cons .left q) = 0 := by
          refine Finset.sum_eq_zero fun q _ => ?_
          unfold W0
          rw [Path.cons_walkProb]
          simp [stepProb]
        have hhold : ∑ q : Path m, W0 1 eps w true (Path.cons .hold q) =
            eps * (if w 0 then (1 : ℝ) else 0) * Q := by
          simp_rw [hW0_hold, ← Finset.mul_sum]
          congr 1
          unfold Q
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
          have hnd : ¬ NondecPath q := by simpa using hnot
          unfold WFull
          split_ifs
          · rw [Path.walkProb_one_eq_zero_of_not_nondec hnd, zero_mul]
          · rfl
        have hright : ∑ q : Path m, W0 1 eps w true (Path.cons .right q) =
            ((1 - eps) / 2) * Q := by
          have hsub : ∑ q : Path m, W0 1 eps w true (Path.cons .right q) =
              ∑ q ∈ Finset.univ.filter (fun q : Path m => NondecPath q),
                W0 1 eps w true (Path.cons .right q) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
            have hnd : ¬ NondecPath q := by simpa using hnot
            unfold W0
            rw [Path.cons_walkProb, Path.walkProb_one_eq_zero_of_not_nondec hnd, mul_zero, zero_mul]
            split_ifs <;> rfl
          rw [hsub]
          calc ∑ q ∈ Finset.univ.filter (fun q : Path m => NondecPath q),
                  W0 1 eps w true (Path.cons .right q)
              = ∑ q ∈ Finset.univ.filter (fun q : Path m => NondecPath q),
                  ((1 - eps) / 2) * WFull 1 eps w q := by
                refine Finset.sum_congr rfl fun q hq => hW0_right q (Finset.mem_filter.mp hq).2
            _ = ((1 - eps) / 2) * Q := by rw [← Finset.mul_sum]
        rw [hleft, hhold, hright]
        have hw0eq : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
        rw [hw0eq]
        ring
      · intro s; dsimp [eSplit]; rw [Path.cons_tail]
    unfold g_n
    rw [hnum, hden, mul_div_cancel_right₀ _ (ne_of_gt hQpos)]

end

end BlachereScenery
