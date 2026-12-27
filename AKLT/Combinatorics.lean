module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Combinatorial Foundations for Adjacent Maximal-Spin AKLT Projectors

This module defines `IsHalfIntPos` and the exact rational eigenvalue formula `lambda k a b c`,
and proves all finite binomial and rational identities needed for Theorem 1 and Chen-Li-Zhu
Conjecture 1 purely via Pascal's rule (zero generating functions or power series):

* Dual Chu-Vandermonde identity (`dual_chu_vandermonde`)
* Signed triple Chu-Vandermonde identity (`signed_triple_chu_vandermonde`)
* Clebsch-Gordan highest-weight norm sum (`norm_sum_eq`)
* Partial-trace binomial sum (`partial_trace_sum_fin`)
* Sector dimension identities (`sum_sector_dims`, `sum_shared_dims`)
* Exact product representation, strict monotonicity, and injectivity of `lambda`
* Full-octant rational characterization of the `1/4` threshold and Conjecture 1 bound
-/

@[expose] public section

namespace AKLT

/-- Positive half-integer spins `S ∈ (1/2) ℤ_{>0}`, parameterized by `n = 2S > 0`. -/
def IsHalfIntPos (S : ℚ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ S = (n : ℚ) / 2

/-- Exact rational eigenvalue formula `λ_k(a, b, c)` of Eq. (4). -/
def lambda (k a b c : ℕ) : ℚ :=
  ((a.choose k * c.choose k : ℕ) : ℚ) / (((a + b).choose k * (b + c).choose k : ℕ) : ℚ)

/-! ### Elementary Binomial Identities -/

lemma choose_flip {n k j : ℕ} (hj : j ≤ k) :
    n.choose k * k.choose j = n.choose j * (n - j).choose (k - j) :=
  Nat.choose_mul hj

lemma sum_range_add_choose_eq (C k : ℕ) :
    ∑ q ∈ Finset.range (k + 1), (C + q).choose q = (C + k + 1).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (C + k + 1) k
    have h1 : C + (k + 1) = C + k + 1 := by omega
    rw [h1]
    linarith

/-- Dual Chu-Vandermonde identity in range form, proved purely by Pascal's rule. -/
theorem dual_chu_vandermonde (A C k : ℕ) :
    ∑ p ∈ Finset.range (k + 1), (A + p).choose p * (C + (k - p)).choose (k - p) =
      (A + C + 1 + k).choose k := by
  induction A generalizing C k with
  | zero =>
    simp only [zero_add, Nat.choose_self, one_mul]
    have hrefl := Finset.sum_range_reflect (fun q => (C + q).choose q) (k + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hrefl]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using sum_range_add_choose_eq C k
  | succ A ihA =>
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ']
      simp only [add_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero]
      have hsplit :
          ∑ p ∈ Finset.range (k + 1),
            (A + 1 + (p + 1)).choose (p + 1) * (C + (k + 1 - (p + 1))).choose (k + 1 - (p + 1)) =
          ∑ p ∈ Finset.range (k + 1),
            (A + 1 + p).choose p * (C + (k - p)).choose (k - p) +
          ∑ p ∈ Finset.range (k + 1),
            (A + (p + 1)).choose (p + 1) * (C + (k + 1 - (p + 1))).choose (k + 1 - (p + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hsub : k + 1 - (p + 1) = k - p := by omega
        have hpas : (A + 1 + (p + 1)).choose (p + 1) =
            (A + 1 + p).choose p + (A + (p + 1)).choose (p + 1) := by
          have h1 : A + 1 + (p + 1) = (A + p + 1) + 1 := by omega
          have h2 : A + 1 + p = A + p + 1 := by omega
          have h3 : A + (p + 1) = A + p + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        rw [hsub, hpas, add_mul]
      rw [hsplit]
      have hA : ∑ p ∈ Finset.range (k + 1),
            (A + (p + 1)).choose (p + 1) * (C + (k + 1 - (p + 1))).choose (k + 1 - (p + 1)) +
          (C + (k + 1)).choose (k + 1) = (A + C + 1 + (k + 1)).choose (k + 1) := by
        have h := ihA C (k + 1)
        rw [Finset.sum_range_succ'] at h
        simpa [add_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero] using h
      rw [add_assoc, hA, ihk]
      have hpas2 : (A + 1 + C + 1 + (k + 1)).choose (k + 1) =
          (A + 1 + C + 1 + k).choose k + (A + C + 1 + (k + 1)).choose (k + 1) := by
        have h1 : A + 1 + C + 1 + (k + 1) = (A + C + k + 2) + 1 := by omega
        have h2 : A + 1 + C + 1 + k = A + C + k + 2 := by omega
        have h3 : A + C + 1 + (k + 1) = A + C + k + 2 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ]
      omega

theorem dual_chu_vandermonde_antidiagonal (A C k : ℕ) :
    ∑ ij ∈ Finset.antidiagonal k, (A + ij.1).choose ij.1 * (C + ij.2).choose ij.2 =
      (A + C + 1 + k).choose k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (A + i).choose i * (C + j).choose j) k]
  exact dual_chu_vandermonde A C k

/-- Signed binomial difference identity in `ℤ` for `b ≤ D`. -/
theorem signed_chu_vandermonde (D b k : ℕ) (hb : b ≤ D) :
    ∑ s ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ s * (b.choose s : ℤ) * ((D + (k - s)).choose (k - s) : ℤ) =
    ((D - b + k).choose k : ℤ) := by
  induction b generalizing D k with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hs)]
    · simp
  | succ b ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero]
      have hsplit :
          ∑ s ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (s + 1) * ((b + 1).choose (s + 1) : ℤ) *
              ((D + (k + 1 - (s + 1))).choose (k + 1 - (s + 1)) : ℤ) =
          ∑ s ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (s + 1) * (b.choose (s + 1) : ℤ) *
              ((D + (k + 1 - (s + 1))).choose (k + 1 - (s + 1)) : ℤ) -
          ∑ s ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ s * (b.choose s : ℤ) * ((D + (k - s)).choose (k - s) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hsub : k + 1 - (s + 1) = k - s := by omega
        have hpas : ((b + 1).choose (s + 1) : ℤ) = (b.choose s : ℤ) + (b.choose (s + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ b s
        rw [hpas, hsub]
        ring
      rw [hsplit]
      have hbD : b ≤ D := by omega
      have h1 := ih D (k + 1) hbD
      rw [Finset.sum_range_succ'] at h1
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero] at h1
      have h2 := ih D k hbD
      have hcomb :
          (∑ s ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (s + 1) * (b.choose (s + 1) : ℤ) *
              ((D + (k + 1 - (s + 1))).choose (k + 1 - (s + 1)) : ℤ) -
           ∑ s ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ s * (b.choose s : ℤ) * ((D + (k - s)).choose (k - s) : ℤ)) +
          ((D + (k + 1)).choose (k + 1) : ℤ) =
          ((D - b + (k + 1)).choose (k + 1) : ℤ) - ((D - b + k).choose k : ℤ) := by
        linarith
      rw [hcomb]
      have hpasNat : (D - b + (k + 1)).choose (k + 1) =
          (D - b + k).choose k + (D - (b + 1) + (k + 1)).choose (k + 1) := by
        have h1' : D - b + (k + 1) = (D - (b + 1) + k + 1) + 1 := by omega
        have h2' : D - b + k = D - (b + 1) + k + 1 := by omega
        have h3' : D - (b + 1) + (k + 1) = D - (b + 1) + k + 1 := by omega
        rw [h1', h2', h3', Nat.choose_succ_succ]
      have hpasZ : ((D - b + (k + 1)).choose (k + 1) : ℤ) =
          ((D - b + k).choose k : ℤ) + ((D - (b + 1) + (k + 1)).choose (k + 1) : ℤ) := by
        exact_mod_cast hpasNat
      linarith

/-- Signed triple Chu-Vandermonde overlap identity used for `⟪v12 k, v23 k⟫_ℂ`. -/
theorem signed_triple_chu_vandermonde (A C b k : ℕ) (hb : b ≤ A + C + 1) :
    ∑ s ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ s * (b.choose s : ℤ) *
        (∑ r ∈ Finset.range (k - s + 1),
          ((A + (k - s - r)).choose (k - s - r) : ℤ) * ((C + r).choose r : ℤ)) =
    ((A + C + 1 - b + k).choose k : ℤ) := by
  have hinner : ∀ s ∈ Finset.range (k + 1),
      ∑ r ∈ Finset.range (k - s + 1),
        ((A + (k - s - r)).choose (k - s - r) : ℤ) * ((C + r).choose r : ℤ) =
      ((A + C + 1 + (k - s)).choose (k - s) : ℤ) := by
    intro s _
    have hnat := dual_chu_vandermonde C A (k - s)
    have hnat' : ∑ r ∈ Finset.range (k - s + 1),
        (A + (k - s - r)).choose (k - s - r) * (C + r).choose r =
        (A + C + 1 + (k - s)).choose (k - s) := by
      have hcomm : C + A + 1 + (k - s) = A + C + 1 + (k - s) := by omega
      rw [← hcomm, ← hnat]
      refine Finset.sum_congr rfl fun r _ => Nat.mul_comm _ _
    exact_mod_cast hnat'
  calc
    ∑ s ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ s * (b.choose s : ℤ) *
          (∑ r ∈ Finset.range (k - s + 1),
            ((A + (k - s - r)).choose (k - s - r) : ℤ) * ((C + r).choose r : ℤ))
      = ∑ s ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ s * (b.choose s : ℤ) * ((A + C + 1 + (k - s)).choose (k - s) : ℤ) := by
            refine Finset.sum_congr rfl fun s hs => by rw [hinner s hs]
    _ = ((A + C + 1 - b + k).choose k : ℤ) :=
          signed_chu_vandermonde (A + C + 1) b k hb

/-- Exact rational sum giving `‖hwVec m n k‖^2` for all `0 ≤ k ≤ min m n`. -/
theorem norm_sum_eq (m n k : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) ^ 2) / ((m.choose j * n.choose (k - j) : ℕ) : ℝ) =
    ((m + n - k + 1).choose k : ℝ) / ((m.choose k * n.choose k : ℕ) : ℝ) := by
  have hmpos : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hnpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) ^ 2) / ((m.choose j * n.choose (k - j) : ℕ) : ℝ) =
      (((m - k + (k - j)).choose (k - j) * (n - k + j).choose j : ℕ) : ℝ) /
        ((m.choose k * n.choose k : ℕ) : ℝ) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjm : j ≤ m := le_trans hjk hm
    have hkjn : k - j ≤ n := le_trans (Nat.sub_le k j) hn
    have hmjpos : (0 : ℝ) < (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjm
    have hnjpos : (0 : ℝ) < (n.choose (k - j) : ℝ) := by exact_mod_cast Nat.choose_pos hkjn
    have h1Nat : m.choose k * k.choose j = m.choose j * (m - j).choose (k - j) := choose_flip hjk
    have h2Nat : n.choose k * k.choose (k - j) = n.choose (k - j) * (n - (k - j)).choose j := by
      have h := choose_flip (n := n) (k := k) (j := k - j) (Nat.sub_le k j)
      simpa [Nat.sub_sub_self hjk] using h
    have hsym : k.choose (k - j) = k.choose j := Nat.choose_symm hjk
    rw [hsym] at h2Nat
    have heq1 : m - j = m - k + (k - j) := by omega
    have heq2 : n - (k - j) = n - k + j := by omega
    rw [heq1] at h1Nat
    rw [heq2] at h2Nat
    have h1R : (m.choose k : ℝ) * (k.choose j : ℝ) =
        (m.choose j : ℝ) * ((m - k + (k - j)).choose (k - j) : ℝ) := by exact_mod_cast h1Nat
    have h2R : (n.choose k : ℝ) * (k.choose j : ℝ) =
        (n.choose (k - j) : ℝ) * ((n - k + j).choose j : ℝ) := by exact_mod_cast h2Nat
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc
      (k.choose j : ℝ) ^ 2 * ((m.choose k : ℝ) * (n.choose k : ℝ))
        = ((m.choose k : ℝ) * (k.choose j : ℝ)) * ((n.choose k : ℝ) * (k.choose j : ℝ)) := by ring
      _ = ((m.choose j : ℝ) * ((m - k + (k - j)).choose (k - j) : ℝ)) *
          ((n.choose (k - j) : ℝ) * ((n - k + j).choose j : ℝ)) := by rw [h1R, h2R]
      _ = ((m - k + (k - j)).choose (k - j) : ℝ) * ((n - k + j).choose j : ℝ) *
          ((m.choose j : ℝ) * (n.choose (k - j) : ℝ)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  have hsumNat : ∑ j ∈ Finset.range (k + 1),
      (m - k + (k - j)).choose (k - j) * (n - k + j).choose j =
      (m + n - k + 1).choose k := by
    have h := dual_chu_vandermonde (n - k) (m - k) k
    have hidx : (n - k) + (m - k) + 1 + k = m + n - k + 1 := by omega
    rw [← hidx, ← h]
    refine Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
  exact_mod_cast hsumNat

/-! ### Partial-Trace Binomial Identity -/

lemma partial_trace_binom_id (a b p q : ℕ) (hp : p ≤ a) (hq : q ≤ b) :
    a.choose p * b.choose q * (a + b).choose b =
      (q + p).choose p * ((b - q) + (a - p)).choose (a - p) * (a + b).choose (p + q) := by
  have hpos : 0 < Nat.factorial p * Nat.factorial (a - p) * Nat.factorial q * Nat.factorial (b - q) *
      Nat.factorial a * Nat.factorial b * Nat.factorial (p + q) * Nat.factorial (a + b - (p + q)) := by
    positivity
  apply Nat.mul_right_cancel hpos
  have h1 := Nat.choose_mul_factorial_mul_factorial hp
  have h2 := Nat.choose_mul_factorial_mul_factorial hq
  have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
  have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left p q)
  have h5 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (a - p) (b - q))
  have h6 := Nat.choose_mul_factorial_mul_factorial (by omega : p + q ≤ a + b)
  have he1 : a + b - b = a := by omega
  have he2 : q + p - p = q := by omega
  have he3 : (b - q) + (a - p) - (a - p) = b - q := by omega
  have he4 : q + p = p + q := by omega
  have he5 : (b - q) + (a - p) = a + b - (p + q) := by omega
  rw [he1] at h3
  rw [he2, he4] at h4
  rw [he3, he5] at h5
  calc
    a.choose p * b.choose q * (a + b).choose b *
        (Nat.factorial p * Nat.factorial (a - p) * Nat.factorial q * Nat.factorial (b - q) *
         Nat.factorial a * Nat.factorial b * Nat.factorial (p + q) * Nat.factorial (a + b - (p + q)))
      = (a.choose p * Nat.factorial p * Nat.factorial (a - p)) *
        (b.choose q * Nat.factorial q * Nat.factorial (b - q)) *
        ((a + b).choose b * Nat.factorial b * Nat.factorial a) *
        (Nat.factorial (p + q) * Nat.factorial (a + b - (p + q))) := by ring
    _ = Nat.factorial a * Nat.factorial b * Nat.factorial (a + b) *
        (Nat.factorial (p + q) * Nat.factorial (a + b - (p + q))) := by rw [h1, h2, h3]
    _ = (Nat.factorial (p + q) * Nat.factorial (a + b - (p + q)) * Nat.factorial (a + b)) *
        (Nat.factorial a * Nat.factorial b) := by ring
    _ = (((q + p).choose p * Nat.factorial p * Nat.factorial q) *
         (((b - q) + (a - p)).choose (a - p) * Nat.factorial (a - p) * Nat.factorial (b - q)) *
         ((a + b).choose (p + q) * Nat.factorial (p + q) * Nat.factorial (a + b - (p + q)))) *
        (Nat.factorial a * Nat.factorial b) := by rw [he4, he5, h4, h5, h6]
    _ = (q + p).choose p * ((b - q) + (a - p)).choose (a - p) * (a + b).choose (p + q) *
        (Nat.factorial p * Nat.factorial (a - p) * Nat.factorial q * Nat.factorial (b - q) *
         Nat.factorial a * Nat.factorial b * Nat.factorial (p + q) * Nat.factorial (a + b - (p + q))) := by
        ring

theorem partial_trace_sum_real (a b q : ℕ) (hq : q ≤ b) :
    ∑ p ∈ Finset.range (a + 1),
      ((a.choose p * b.choose q : ℕ) : ℝ) / (((a + b).choose (p + q) : ℕ) : ℝ) =
    ((a + b + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) := by
  have habb : (0 : ℝ) < ((a + b).choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left b a)
  have hterm : ∀ p ∈ Finset.range (a + 1),
      ((a.choose p * b.choose q : ℕ) : ℝ) / (((a + b).choose (p + q) : ℕ) : ℝ) =
      (((q + p).choose p * ((b - q) + (a - p)).choose (a - p) : ℕ) : ℝ) /
        (((a + b).choose b : ℕ) : ℝ) := by
    intro p hp
    have hpa : p ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hden : (0 : ℝ) < (((a + b).choose (p + q) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : p + q ≤ a + b)
    rw [div_eq_div_iff (ne_of_gt hden) (ne_of_gt habb)]
    exact_mod_cast partial_trace_binom_id a b p q hpa hq
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum : ∑ p ∈ Finset.range (a + 1),
      (((q + p).choose p * ((b - q) + (a - p)).choose (a - p) : ℕ) : ℝ) =
      ((a + b + 1).choose a : ℝ) := by
    have hnat := dual_chu_vandermonde q (b - q) a
    have hidx : q + (b - q) + 1 + a = a + b + 1 := by omega
    rw [hidx] at hnat
    exact_mod_cast hnat
  rw [hsum]
  rw [div_eq_div_iff (ne_of_gt habb) (by positivity)]
  have hfinalNat : (a + b + 1).choose a * (b + 1) = (a + b + 1) * (a + b).choose b := by
    have hpos : 0 < Nat.factorial a * Nat.factorial b := by positivity
    apply Nat.mul_right_cancel hpos
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ a + b + 1)
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
    have he1 : a + b + 1 - a = b + 1 := by omega
    have he2 : a + b - b = a := by omega
    rw [he1, Nat.factorial_succ] at h1
    rw [he2] at h2
    calc
      (a + b + 1).choose a * (b + 1) * (Nat.factorial a * Nat.factorial b)
        = (a + b + 1).choose a * Nat.factorial a * ((b + 1) * Nat.factorial b) := by ring
      _ = Nat.factorial (a + b + 1) := h1
      _ = (a + b + 1) * Nat.factorial (a + b) := Nat.factorial_succ (a + b)
      _ = (a + b + 1) * ((a + b).choose b * Nat.factorial b * Nat.factorial a) := by rw [← h2]
      _ = (a + b + 1) * (a + b).choose b * (Nat.factorial a * Nat.factorial b) := by ring
  exact_mod_cast hfinalNat

theorem partial_trace_sum_fin (a b : ℕ) (q : Fin (b + 1)) :
    ∑ p : Fin (a + 1),
      ((a.choose p.1 * b.choose q.1 : ℕ) : ℝ) / (((a + b).choose (p.1 + q.1) : ℕ) : ℝ) =
    ((a + b + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun p => ((a.choose p * b.choose q.1 : ℕ) : ℝ) / (((a + b).choose (p + q.1) : ℕ) : ℝ))
    (a + 1)]
  exact partial_trace_sum_real a b q.1 (Nat.lt_succ_iff.mp q.2)

/-! ### Sector Dimension Sums -/

lemma sum_sector_dims_aux (M m : ℕ) (hm : 2 * m ≤ M) :
    ∑ k ∈ Finset.range (m + 1), (M - 2 * k + 1) = (m + 1) * (M - m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : M - m + 1 = (M - (m + 1) + 1) + 1 := by omega
    have h2 : M - 2 * (m + 1) + 1 + (m + 1) = M - m := by omega
    zify [show m ≤ M by omega, show m + 1 ≤ M by omega, show 2 * (m + 1) ≤ M by omega]
    ring

theorem sum_sector_dims (m n : ℕ) :
    ∑ k ∈ Finset.range (min m n + 1), (m + n - 2 * k + 1) = (m + 1) * (n + 1) := by
  rw [sum_sector_dims_aux (m + n) (min m n) (by omega)]
  rcases le_total m n with h | h
  · rw [min_eq_left h]
    have : m + n - m + 1 = n + 1 := by omega
    rw [this]
  · rw [min_eq_right h]
    have : m + n - n + 1 = m + 1 := by omega
    rw [this, Nat.mul_comm]

theorem sum_shared_dims (a b c : ℕ) :
    ∑ k ∈ Finset.range (min a c + 1), (a + b + c - 2 * k + 1) =
      min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) := by
  rw [sum_sector_dims_aux (a + b + c) (min a c) (by omega)]
  rcases le_total a c with h | h
  · rw [min_eq_left h]
    have h1 : a + b + c - a + 1 = b + c + 1 := by omega
    rw [h1]
    have hle : (a + 1) * (b + c + 1) ≤ (a + b + 1) * (c + 1) := by nlinarith
    rw [min_eq_right hle]
  · rw [min_eq_right h]
    have h1 : a + b + c - c + 1 = a + b + 1 := by omega
    rw [h1, Nat.mul_comm]
    have hle : (a + b + 1) * (c + 1) ≤ (a + 1) * (b + c + 1) := by nlinarith
    rw [min_eq_left hle]

/-! ### Exact Properties of `lambda` -/

@[simp]
theorem lambda_zero (a b c : ℕ) : lambda 0 a b c = 1 := by
  simp [lambda]

theorem lambda_one (a b c : ℕ) :
    lambda 1 a b c = ((a * c : ℕ) : ℚ) / (((a + b) * (b + c) : ℕ) : ℚ) := by
  simp [lambda]

theorem lambda_pos {k a b c : ℕ} (hk : k ≤ min a c) : 0 < lambda k a b c := by
  have ha : k ≤ a := le_trans hk (min_le_left a c)
  have hc : k ≤ c := le_trans hk (min_le_right a c)
  have hab : k ≤ a + b := le_trans ha (Nat.le_add_right a b)
  have hbc : k ≤ b + c := le_trans hc (Nat.le_add_left c b)
  unfold lambda
  have h1 : 0 < a.choose k := Nat.choose_pos ha
  have h2 : 0 < c.choose k := Nat.choose_pos hc
  have h3 : 0 < (a + b).choose k := Nat.choose_pos hab
  have h4 : 0 < (b + c).choose k := Nat.choose_pos hbc
  positivity

theorem lambda_succ_eq {k a b c : ℕ} (hk : k < min a c) :
    lambda (k + 1) a b c =
      lambda k a b c *
        (((a - k : ℕ) * (c - k : ℕ) : ℚ) / (((a + b - k : ℕ) * (b + c - k : ℕ)) : ℚ)) := by
  have ha : k < a := lt_of_lt_of_le hk (min_le_left a c)
  have hc : k < c := lt_of_lt_of_le hk (min_le_right a c)
  have hab : k < a + b := lt_of_lt_of_le ha (Nat.le_add_right a b)
  have hbc : k < b + c := lt_of_lt_of_le hc (Nat.le_add_left c b)
  unfold lambda
  have h_ab : (0 : ℚ) < ((a + b).choose k : ℚ) := by exact_mod_cast Nat.choose_pos (le_of_lt hab)
  have h_bc : (0 : ℚ) < ((b + c).choose k : ℚ) := by exact_mod_cast Nat.choose_pos (le_of_lt hbc)
  have h_ab1 : (0 : ℚ) < ((a + b).choose (k + 1) : ℚ) := by exact_mod_cast Nat.choose_pos hab
  have h_bc1 : (0 : ℚ) < ((b + c).choose (k + 1) : ℚ) := by exact_mod_cast Nat.choose_pos hbc
  have h_dab : (0 : ℚ) < ((a + b - k : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  have h_dbc : (0 : ℚ) < ((b + c - k : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hbc
  have hca : (a.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) = (a.choose k : ℚ) * ((a - k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq a k
  have hcc : (c.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) = (c.choose k : ℚ) * ((c - k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq c k
  have hcab : ((a + b).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
      ((a + b).choose k : ℚ) * ((a + b - k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq (a + b) k
  have hcbc : ((b + c).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
      ((b + c).choose k : ℚ) * ((b + c - k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq (b + c) k
  push_cast
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ (pow_ne_zero 2 hk1)
  calc
    (a.choose (k + 1) : ℚ) * (c.choose (k + 1) : ℚ) *
        ((a + b).choose k * (b + c).choose k * (((a + b - k : ℕ) : ℚ) * ((b + c - k : ℕ) : ℚ))) *
        ((k + 1 : ℕ) : ℚ) ^ 2
      = ((a.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) *
        ((c.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) *
        ((a + b).choose k * (b + c).choose k * (((a + b - k : ℕ) : ℚ) * ((b + c - k : ℕ) : ℚ))) := by
        ring
    _ = ((a.choose k : ℚ) * ((a - k : ℕ) : ℚ)) * ((c.choose k : ℚ) * ((c - k : ℕ) : ℚ)) *
        ((a + b).choose k * (b + c).choose k * (((a + b - k : ℕ) : ℚ) * ((b + c - k : ℕ) : ℚ))) := by
        rw [hca, hcc]
    _ = (a.choose k : ℚ) * (c.choose k : ℚ) * (((a - k : ℕ) : ℚ) * ((c - k : ℕ) : ℚ)) *
        (((a + b).choose k * ((a + b - k : ℕ) : ℚ)) *
         ((b + c).choose k * ((b + c - k : ℕ) : ℚ))) := by ring
    _ = (a.choose k : ℚ) * (c.choose k : ℚ) * (((a - k : ℕ) : ℚ) * ((c - k : ℕ) : ℚ)) *
        (((a + b).choose (k + 1) * ((k + 1 : ℕ) : ℚ)) *
         ((b + c).choose (k + 1) * ((k + 1 : ℕ) : ℚ))) := by rw [← hcab, ← hcbc]
    _ = (a.choose k : ℚ) * (c.choose k : ℚ) * (((a - k : ℕ) : ℚ) * ((c - k : ℕ) : ℚ)) *
        ((a + b).choose (k + 1) * (b + c).choose (k + 1)) * ((k + 1 : ℕ) : ℚ) ^ 2 := by ring

theorem lambda_eq_prod {k a b c : ℕ} (hk : k ≤ min a c) :
    lambda k a b c =
      ∏ j ∈ Finset.range k,
        (((a - j : ℕ) * (c - j : ℕ) : ℚ) / (((a + b - j : ℕ) * (b + c - j : ℕ)) : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hk)]
    exact lambda_succ_eq hk

theorem lambda_strictAnti_step {k a b c : ℕ} (hb : 0 < b) (hk : k < min a c) :
    lambda (k + 1) a b c < lambda k a b c := by
  rw [lambda_succ_eq hk]
  have hlam : 0 < lambda k a b c := lambda_pos (le_of_lt hk)
  have ha : k < a := lt_of_lt_of_le hk (min_le_left a c)
  have hc : k < c := lt_of_lt_of_le hk (min_le_right a c)
  have hratio_lt :
      (((a - k : ℕ) * (c - k : ℕ) : ℚ) / (((a + b - k : ℕ) * (b + c - k : ℕ)) : ℚ)) < 1 := by
    have hden : (0 : ℚ) < (((a + b - k : ℕ) * (b + c - k : ℕ)) : ℚ) := by
      have h1 : 0 < a + b - k := by omega
      have h2 : 0 < b + c - k := by omega
      positivity
    rw [div_lt_one hden]
    have h1 : a - k < a + b - k := by omega
    have h2 : c - k < b + c - k := by omega
    have h1q : ((a - k : ℕ) : ℚ) < ((a + b - k : ℕ) : ℚ) := by exact_mod_cast h1
    have h2q : ((c - k : ℕ) : ℚ) < ((b + c - k : ℕ) : ℚ) := by exact_mod_cast h2
    have h0a : (0 : ℚ) < ((a - k : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt ha
    have h0c : (0 : ℚ) < ((c - k : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hc
    nlinarith
  nlinarith

theorem lambda_strictAnti {j k a b c : ℕ} (hb : 0 < b) (hjk : j < k) (hk : k ≤ min a c) :
    lambda k a b c < lambda j a b c := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with h | rfl
    · exact lt_trans (lambda_strictAnti_step hb hk) (ih h (Nat.le_of_succ_le hk))
    · exact lambda_strictAnti_step hb hk

theorem lambda_le_one {k a b c : ℕ} (hb : 0 < b) (hk : k ≤ min a c) :
    lambda k a b c ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp
  · rw [← lambda_zero a b c]
    exact le_of_lt (lambda_strictAnti hb hpos hk)

theorem lambda_lt_one {k a b c : ℕ} (hb : 0 < b) (hk0 : 0 < k) (hk : k ≤ min a c) :
    lambda k a b c < 1 := by
  rw [← lambda_zero a b c]
  exact lambda_strictAnti hb hk0 hk

theorem lambda_inj {j k a b c : ℕ} (hb : 0 < b)
    (hj : j ≤ min a c) (hk : k ≤ min a c) (heq : lambda j a b c = lambda k a b c) :
    j = k := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact absurd heq (ne_of_gt (lambda_strictAnti hb h hk))
  · rfl
  · exact absurd heq (ne_of_lt (lambda_strictAnti hb h hj))

theorem lambda_one_half_int {a b c : ℕ} (S₁ S₂ S₃ : ℚ)
    (h1 : S₁ = (a : ℚ) / 2) (h2 : S₂ = (b : ℚ) / 2) (h3 : S₃ = (c : ℚ) / 2) :
    lambda 1 a b c = S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃)) := by
  rw [lambda_one, h1, h2, h3]
  push_cast
  have hnum : ((a : ℚ) / 2) * ((c : ℚ) / 2) = ((a : ℚ) * (c : ℚ)) / 4 := by ring
  have hden : ((a : ℚ) / 2 + (b : ℚ) / 2) * ((b : ℚ) / 2 + (c : ℚ) / 2) =
      (((a : ℚ) + (b : ℚ)) * ((b : ℚ) + (c : ℚ))) / 4 := by ring
  rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num : (4 : ℚ) ≠ 0)]

/-! ### Conjecture 1 & Full-Octant Threshold Algebra -/

theorem s2_le_quarter_iff {S₁ S₂ S₃ : ℚ} (h1 : 0 < S₁) (h2 : 0 < S₂) (h3 : 0 < S₃) :
    S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃)) ≤ 1 / 4 ↔ 3 * S₁ * S₃ ≤ S₂ * (S₁ + S₂ + S₃) := by
  have hden : 0 < (S₁ + S₂) * (S₂ + S₃) := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 4)]
  constructor <;> intro h <;> linarith

theorem s2_le_quarter_iff_factored {S₁ S₂ S₃ : ℚ} (h1 : 0 < S₁) (h2 : 0 < S₂) (h3 : 0 < S₃) :
    S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃)) ≤ 1 / 4 ↔
      (3 * S₁ - S₂) * (3 * S₃ - S₂) ≤ 4 * S₂ ^ 2 := by
  rw [s2_le_quarter_iff h1 h2 h3]
  constructor <;> intro h <;> nlinarith

theorem s2_eq_quarter_iff {S₁ S₂ S₃ : ℚ} (h1 : 0 < S₁) (h2 : 0 < S₂) (h3 : 0 < S₃) :
    S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃)) = 1 / 4 ↔
      (3 * S₁ - S₂) * (3 * S₃ - S₂) = 4 * S₂ ^ 2 := by
  have hden : 0 < (S₁ + S₂) * (S₂ + S₃) := by positivity
  rw [div_eq_div_iff (ne_of_gt hden) (by norm_num : (4 : ℚ) ≠ 0)]
  constructor <;> intro h <;> nlinarith

theorem conjecture1_rational_bound {S₁ S₂ S₃ : ℚ} (h1 : 0 < S₁) (h2 : 0 < S₂) (h3 : 0 < S₃)
    (hle1 : S₁ ≤ S₂) (hle3 : S₃ ≤ S₂) :
    S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃)) ≤ 1 / 4 ∧
      (S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃)) = 1 / 4 ↔ S₁ = S₂ ∧ S₂ = S₃) := by
  refine ⟨?_, ?_⟩
  · rw [s2_le_quarter_iff h1 h2 h3]
    nlinarith
  · rw [s2_eq_quarter_iff h1 h2 h3]
    constructor
    · intro heq
      have hdiff : 4 * S₂ ^ 2 - (3 * S₁ - S₂) * (3 * S₃ - S₂) =
          3 * (S₂ + S₃) * (S₂ - S₁) + 6 * S₁ * (S₂ - S₃) := by ring
      have hsum0 : 3 * (S₂ + S₃) * (S₂ - S₁) + 6 * S₁ * (S₂ - S₃) = 0 := by linarith
      have ht1 : 0 ≤ 3 * (S₂ + S₃) * (S₂ - S₁) := by nlinarith
      have ht2 : 0 ≤ 6 * S₁ * (S₂ - S₃) := by nlinarith
      have hz1 : 3 * (S₂ + S₃) * (S₂ - S₁) = 0 := by linarith
      have hz2 : 6 * S₁ * (S₂ - S₃) = 0 := by linarith
      have heq1 : S₁ = S₂ := by nlinarith
      have heq3 : S₂ = S₃ := by nlinarith
      exact ⟨heq1, heq3⟩
    · rintro ⟨rfl, rfl⟩
      ring

/-- Universal degree bound `Corollary 2(iii)`: for `2 ≤ b` and `a, c ≤ Δ`, `λ_1 ≤ (Δ/(Δ+2))^2`. -/
theorem graph_degree_bound {a b c Δ : ℕ} (hb : 2 ≤ b) (ha : a ≤ Δ) (hc : c ≤ Δ) :
    lambda 1 a b c ≤ ((Δ : ℚ) / ((Δ : ℚ) + 2)) ^ 2 := by
  rw [lambda_one]
  push_cast
  have hb2 : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have haΔ : (a : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast ha
  have hcΔ : (c : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hc
  have h1 : (a : ℚ) / ((a : ℚ) + (b : ℚ)) ≤ (Δ : ℚ) / ((Δ : ℚ) + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (c : ℚ) / ((b : ℚ) + (c : ℚ)) ≤ (Δ : ℚ) / ((Δ : ℚ) + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [← div_mul_div_comm, sq]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end AKLT
