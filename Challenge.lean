module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Constructions

/-!
# No Bad Configurations Above Four-Fifths Bias in One-Dimensional Random Walk in Random Scenery

Challenge interface for Theorem 1, absence of bad configurations (Conjecture 1.4 and `(EG2)`
of Blachère, den Hollander, and Steif, *Ann. Probab.* 39(5), 2011, 2018-2041), existence of a
globally continuous version `g_inf : (ℕ → Bool) → ℝ`, the exact `p = 1` formula, and strict
positivity of cylinder probabilities from
[Zenodo DOI 10.5281/zenodo.24990469](https://doi.org/10.5281/zenodo.24990469).
-/

@[expose] public section

namespace BlachereScenery

open scoped BigOperators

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

/-- Single-step probability `P(ΔS = st)` with bias `p` and holding probability `eps`. -/
def stepProb (p eps : ℝ) : Step → ℝ
  | .right => (1 - eps) * p
  | .left => (1 - eps) * (1 - p)
  | .hold => eps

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

/-- Probability of realizing path `s` under `(p, eps)`. -/
def Path.walkProb (p eps : ℝ) {N : ℕ} (s : Path N) : ℝ :=
  ∏ i : Fin N, stepProb p eps (s.step i)

/-- The finite box of sites `[-n, n]` reachable in `n` steps. -/
abbrev SiteBox (n : ℕ) := { z : ℤ // z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) }

/-- Map position `s i` into `SiteBox n`. -/
def Path.siteBox {n : ℕ} (s : Path n) (i : Fin (n + 1)) : SiteBox n :=
  ⟨s i, Finset.mem_Icc.mpr (abs_le.mp (s.abs_le_length i))⟩

/-- Observed color `Y_i = C(S_i)`. -/
def observedColor {n : ℕ} (s : Path n) (c : SiteBox n → Bool) (i : Fin (n + 1)) : Bool :=
  c (s.siteBox i)

noncomputable section

/-- Uniform probability of a single scenery configuration on `SiteBox n`. -/
def sceneryProb (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (Fintype.card (SiteBox n))

/-- Literal joint probability in the finite-horizon independent RWRS space. -/
def rwrsProb (p eps : ℝ) {n : ℕ}
    (E : Path n × (SiteBox n → Bool) → Prop) [DecidablePred E] : ℝ :=
  ∑ s : Path n, s.walkProb p eps *
    ∑ c : SiteBox n → Bool, if E (s, c) then sceneryProb n else 0

/-- Cylinder event probability `P(Y_{1:n} = w)` in the literal RWRS space. -/
def cylinderProb (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  rwrsProb p eps (fun sc => ∀ i : Fin n, observedColor sc.1 sc.2 i.succ = w i)

/-- Joint event probability `P(Y_0 = b, Y_{1:n} = w)` in the literal RWRS space. -/
def cylinderProb0 (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (b : Bool) : ℝ :=
  rwrsProb p eps (fun sc =>
    observedColor sc.1 sc.2 0 = b ∧ ∀ i : Fin n, observedColor sc.1 sc.2 i.succ = w i)

/-- Conditional probability `g_n(w) = P(Y_0 = 1 | Y_{1:n} = w)`. -/
def g_n (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  cylinderProb0 p eps w true / cylinderProb p eps w

end

/-- The finite prefix of length `n` of an infinite color record `η : ℕ → Bool`. -/
def prefixWord (η : ℕ → Bool) (n : ℕ) : Fin n → Bool :=
  fun i => η i.val

/-- Definition 1.1 of Blachère, den Hollander, and Steif (2011):
a future color record `η : ℕ → Bool` is **bad** if finite-cylinder conditional probabilities
can oscillate by at least some `δ > 0` across arbitrarily long matching prefixes. -/
def IsBadConfiguration (p eps : ℝ) (η : ℕ → Bool) : Prop :=
  ∃ δ > 0, ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, m ≤ n ∧ ∃ ζ : ℕ → Bool,
    (∀ i : ℕ, i < m → ζ i = η i) ∧
    δ ≤ |g_n p eps (prefixWord η n) - g_n p eps (prefixWord ζ n)|

end BlachereScenery

open BlachereScenery

set_option warn.sorry false

/-- **Theorem 1 (Exponential Cylinder Continuity):**
For every `4/5 < p ≤ 1` and `0 ≤ ε < 1`, there exists `c > 0` depending only on `p` and `ε`
such that for all `1 ≤ m ≤ n` and any two words `w, w' : Fin n → Bool` agreeing on their
first `m` symbols, `|g_n(w) - g_n(w')| ≤ exp(-c * m)`. -/
theorem theorem1_cylinder_continuity :
    ∀ (p eps : ℝ), (4 / 5 : ℝ) < p → p ≤ 1 → 0 ≤ eps → eps < 1 →
      ∃ c > 0, ∀ (n m : ℕ) (w w' : Fin n → Bool), 1 ≤ m → m ≤ n →
        (∀ i : Fin n, i.val < m → w i = w' i) →
        |g_n p eps w - g_n p eps w'| ≤ Real.exp (-c * (m : ℝ)) := by sorry

/-- **Conjecture 1.4 and `(EG2)` of Blachère, den Hollander, and Steif (2011):**
For every `4/5 < p ≤ 1` and `0 ≤ ε < 1`, there are no bad configurations: every infinite
color record `η : ℕ → Bool` satisfies `¬ IsBadConfiguration p eps η`. -/
theorem theorem1_no_bad_configurations {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) :
    ∀ η : ℕ → Bool, ¬ IsBadConfiguration p eps η := by sorry

/-- **Globally Continuous Version on `{0, 1}^ℕ`:**
For every `4/5 < p ≤ 1` and `0 ≤ ε < 1`, the finite-horizon conditional probabilities
`η ↦ g_n(η_{1:n})` converge uniformly at exponential rate `exp(-c * m)` to a globally
continuous limit function `g_inf : (ℕ → Bool) → ℝ` with exponential modulus of continuity. -/
theorem theorem1_continuous_version {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) :
    ∃ (c : ℝ) (g_inf : (ℕ → Bool) → ℝ),
      0 < c ∧
      Continuous g_inf ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ η : ℕ → Bool,
        |g_n p eps (prefixWord η m) - g_inf η| ≤ Real.exp (-c * (m : ℝ))) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ η ζ : ℕ → Bool,
        (∀ i : ℕ, i < m → η i = ζ i) →
        |g_inf η - g_inf ζ| ≤ Real.exp (-c * (m : ℝ))) := by sorry

/-- **Exact `p = 1` Conditional Probability Formula:**
When `p = 1` and `0 ≤ ε < 1`, `g_n(1, ε, w) = ε * w_1 + (1 - ε) / 2` for every `n ≥ 1`
and every word `w : Fin n → Bool`. -/
theorem g_n_one_eq {eps : ℝ} (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    g_n 1 eps w = eps * (if w ⟨0, hn⟩ then (1 : ℝ) else 0) + (1 - eps) / 2 := by sorry

/-- **Strict Positivity of Cylinder Probabilities:**
For every `0 < p ≤ 1`, `0 ≤ ε < 1`, and finite word `w : Fin n → Bool`, the cylinder event
probability `P(Y_{1:n} = w)` is strictly positive. -/
theorem cylinder_prob_pos {p eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) {n : ℕ} (w : Fin n → Bool) :
    0 < cylinderProb p eps w := by sorry
