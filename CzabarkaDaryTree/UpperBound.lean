module

public import CzabarkaDaryTree.Recursion
public import CzabarkaDaryTree.Inequality
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Universal Copy-Count and Asymptotic Density Upper Bounds for `E_6^3`

This module proves Theorem 1(a) (`univ_copyCount_bound_int`, `univ_copyCount_bound_nat`,
`univ_copyCount_bound`, plus strictness for `|T| >= 2`), the finite density upper bound
Eq. (4) (`density_E63_le_finite`), and the asymptotic density upper bound `15/121`
(`density_E63_le_asymptotic`).
-/

@[expose] public section

namespace CzabarkaDaryTree

open TopoTree

private theorem two_mul_choose_two (r : ℕ) : 2 * r.choose 2 = r * (r - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose r 2
  simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, mul_comm] using h.symm

private theorem two_mul_choose_two_lt_sq {r : ℕ} (hr : 1 ≤ r) :
    (2 * r.choose 2 : ℤ) < (r : ℤ) ^ 2 := by
  have hnat : 2 * r.choose 2 = r * (r - 1) := two_mul_choose_two r
  have hcast : (2 * r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
    have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Int.ofNat_sub hr
    calc
      (2 * r.choose 2 : ℤ) = ((2 * r.choose 2 : ℕ) : ℤ) := by push_cast; rfl
      _ = ((r * (r - 1) : ℕ) : ℤ) := by rw [hnat]
      _ = (r : ℤ) * ((r - 1 : ℕ) : ℤ) := by push_cast; rfl
      _ = (r : ℤ) * ((r : ℤ) - 1) := by rw [hsub]
  have hrpos : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  nlinarith

private theorem eight_mul_prod_choose_two_lt {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.card = 3) (f : ι → ℕ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    8 * (∏ i ∈ s, ((f i).choose 2 : ℤ)) < ∏ i ∈ s, (f i : ℤ) ^ 2 := by
  rcases Finset.card_eq_three.mp hs with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have ha_not : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
  rw [Finset.prod_insert ha_not, Finset.prod_pair hbc,
    Finset.prod_insert ha_not, Finset.prod_pair hbc]
  have ha1 : (2 * (f a).choose 2 : ℤ) < (f a : ℤ) ^ 2 := two_mul_choose_two_lt_sq (hf a (by simp))
  have hb1 : (2 * (f b).choose 2 : ℤ) < (f b : ℤ) ^ 2 := two_mul_choose_two_lt_sq (hf b (by simp))
  have hc1 : (2 * (f c).choose 2 : ℤ) < (f c : ℤ) ^ 2 := two_mul_choose_two_lt_sq (hf c (by simp))
  have ha0 : (0 : ℤ) ≤ 2 * ((f a).choose 2 : ℤ) := by positivity
  have hb0 : (0 : ℤ) ≤ 2 * ((f b).choose 2 : ℤ) := by positivity
  have hc0 : (0 : ℤ) ≤ 2 * ((f c).choose 2 : ℤ) := by positivity
  have ha_sq : (0 : ℤ) < (f a : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ (f a : ℤ) := by exact_mod_cast hf a (by simp)
    nlinarith
  have hb_sq : (0 : ℤ) < (f b : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ (f b : ℤ) := by exact_mod_cast hf b (by simp)
    nlinarith
  have hc_sq : (0 : ℤ) < (f c : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ (f c : ℤ) := by exact_mod_cast hf c (by simp)
    nlinarith
  have hprod :
      (2 * ((f a).choose 2 : ℤ)) * (2 * ((f b).choose 2 : ℤ)) * (2 * ((f c).choose 2 : ℤ)) <
        (f a : ℤ) ^ 2 * (f b : ℤ) ^ 2 * (f c : ℤ) ^ 2 := by
    have h12 : (2 * ((f a).choose 2 : ℤ)) * (2 * ((f b).choose 2 : ℤ)) <
        (f a : ℤ) ^ 2 * (f b : ℤ) ^ 2 := by
      have hA : (2 * ((f a).choose 2 : ℤ)) * (2 * ((f b).choose 2 : ℤ)) ≤
          (f a : ℤ) ^ 2 * (2 * ((f b).choose 2 : ℤ)) := by
        exact mul_le_mul_of_nonneg_right (le_of_lt (by exact_mod_cast ha1)) hb0
      have hB : (f a : ℤ) ^ 2 * (2 * ((f b).choose 2 : ℤ)) < (f a : ℤ) ^ 2 * (f b : ℤ) ^ 2 :=
        mul_lt_mul_of_pos_left (by exact_mod_cast hb1) ha_sq
      exact lt_of_le_of_lt hA hB
    have h12c : (2 * ((f a).choose 2 : ℤ)) * (2 * ((f b).choose 2 : ℤ)) * (2 * ((f c).choose 2 : ℤ)) ≤
        ((f a : ℤ) ^ 2 * (f b : ℤ) ^ 2) * (2 * ((f c).choose 2 : ℤ)) :=
      mul_le_mul_of_nonneg_right (le_of_lt h12) hc0
    have hC : ((f a : ℤ) ^ 2 * (f b : ℤ) ^ 2) * (2 * ((f c).choose 2 : ℤ)) <
        ((f a : ℤ) ^ 2 * (f b : ℤ) ^ 2) * (f c : ℤ) ^ 2 :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hc1) (mul_pos ha_sq hb_sq)
    exact lt_of_le_of_lt h12c hC
  linarith

/-- Simultaneous proof of the universal copy-count upper bound and strictness on all
non-leaf rooted topological trees. -/
private theorem univ_copyCount_bound_int_and_strict :
    (T : TopoTree) →
      5808 * (copyCount .E63 T : ℤ) ≤ (T.leafCount : ℤ) ^ 6 - (T.leafCount : ℤ) ∧
      (2 ≤ T.leafCount →
        5808 * (copyCount .E63 T : ℤ) < (T.leafCount : ℤ) ^ 6 - (T.leafCount : ℤ))
  | .leaf => by
    constructor
    · simp [copyCount_E63_leaf, leafCount]
    · intro h
      simp [leafCount] at h
  | .node m hm ch => by
    have hih : ∀ i : Fin m,
        5808 * (copyCount .E63 (ch i) : ℤ) ≤ ((ch i).leafCount : ℤ) ^ 6 - ((ch i).leafCount : ℤ) :=
      fun i => (univ_copyCount_bound_int_and_strict (ch i)).1
    let f : Fin m → ℤ := fun i => ((ch i).leafCount : ℤ)
    have hf_pos : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 < f i := fun i _ => by
      have := leafCount_pos (ch i)
      dsimp only [f]
      omega
    have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ f i := fun i hi => le_of_lt (hf_pos i hi)
    have hleaf : ((TopoTree.node m hm ch).leafCount : ℤ) = sum1 Finset.univ f := by
      simp [leafCount, sum1, f]
    have hrec : (5808 : ℤ) * (copyCount .E63 (.node m hm ch) : ℤ) =
        ∑ i : Fin m, 5808 * (copyCount .E63 (ch i) : ℤ) +
        726 * ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          (8 * ∏ i ∈ s, (((ch i).leafCount.choose 2) : ℤ)) := by
      rw [copyCount_E63_node]
      push_cast
      rw [mul_add, Finset.mul_sum, show (5808 : ℤ) = 726 * 8 by norm_num, mul_assoc,
        Finset.mul_sum]
    have hpart1 : ∑ i : Fin m, 5808 * (copyCount .E63 (ch i) : ℤ) ≤
        sum6 Finset.univ f - sum1 Finset.univ f := by
      calc
        ∑ i : Fin m, 5808 * (copyCount .E63 (ch i) : ℤ)
            ≤ ∑ i : Fin m, (f i ^ 6 - f i) := Finset.sum_le_sum (fun i _ => hih i)
        _ = sum6 Finset.univ f - sum1 Finset.univ f := by
            rw [Finset.sum_sub_distrib]; rfl
    have hstrict :
        5808 * (copyCount .E63 (.node m hm ch) : ℤ) <
          ((TopoTree.node m hm ch).leafCount : ℤ) ^ 6 - ((TopoTree.node m hm ch).leafCount : ℤ) := by
      rw [hrec, hleaf]
      by_cases hm2 : m = 2
      · have hemp : (Finset.univ : Finset (Fin m)).powersetCard 3 = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by simp; omega)
        have hhom := homog_degree6_strict_of_card_two (s := (Finset.univ : Finset (Fin m)))
          (by simp [hm2]) f hf_pos
        rw [eSq_eq_zero_of_card_lt (by simp; omega) f] at hhom
        rw [hemp, Finset.sum_empty]
        linarith
      · have hm3 : 3 ≤ m := by omega
        have hne : ((Finset.univ : Finset (Fin m)).powersetCard 3).Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro hemp
          have hcard := congrArg Finset.card hemp
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hcard
          have hpos : 0 < m.choose 3 := Nat.choose_pos hm3
          omega
        have hpart2 :
            ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
              (8 * ∏ i ∈ s, (((ch i).leafCount.choose 2) : ℤ)) <
            eSq 3 Finset.univ f := by
          unfold eSq
          exact Finset.sum_lt_sum_of_nonempty hne (fun s hs =>
            eight_mul_prod_choose_two_lt (Finset.mem_powersetCard.mp hs).2
              (fun i => (ch i).leafCount) (fun i _ => leafCount_pos (ch i)))
        have hhom := homog_degree6_bound (Finset.univ : Finset (Fin m)) f hf_nn
        linarith
    exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

/-- **Theorem 1(a) in `ℤ`**: `5808 * c(E_6^3, T) ≤ |T|^6 - |T|` for every finite rooted
topological tree `T`. -/
theorem univ_copyCount_bound_int (T : TopoTree) :
    5808 * (copyCount .E63 T : ℤ) ≤ (T.leafCount : ℤ) ^ 6 - (T.leafCount : ℤ) :=
  (univ_copyCount_bound_int_and_strict T).1

/-- Strict version of Theorem 1(a) in `ℤ` for every rooted topological tree with `|T| >= 2`. -/
theorem univ_copyCount_bound_int_strict {T : TopoTree} (hT : 2 ≤ T.leafCount) :
    5808 * (copyCount .E63 T : ℤ) < (T.leafCount : ℤ) ^ 6 - (T.leafCount : ℤ) :=
  (univ_copyCount_bound_int_and_strict T).2 hT

/-- **Theorem 1(a) in `ℕ`**: `5808 * c(E_6^3, T) ≤ |T|^6 - |T|`. -/
theorem univ_copyCount_bound_nat (T : TopoTree) :
    5808 * copyCount .E63 T ≤ T.leafCount ^ 6 - T.leafCount := by
  have hint := univ_copyCount_bound_int T
  have hle : T.leafCount ≤ T.leafCount ^ 6 := by
    have hpos := leafCount_pos T
    calc
      T.leafCount = T.leafCount * 1 := (Nat.mul_one _).symm
      _ ≤ T.leafCount * T.leafCount ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.one_le_pow 5 _ (by omega))
      _ = T.leafCount ^ 6 := by ring
  have hcast : ((T.leafCount ^ 6 - T.leafCount : ℕ) : ℤ) =
      (T.leafCount : ℤ) ^ 6 - (T.leafCount : ℤ) := by
    rw [Int.ofNat_sub hle]
    push_cast
    rfl
  rw [← hcast] at hint
  exact_mod_cast hint

/-- **Theorem 1(a) in `ℝ`**: `c(E_6^3, T) ≤ (|T|^6 - |T|) / 5808` for every finite rooted
topological tree `T`. -/
theorem univ_copyCount_bound (T : TopoTree) :
    (copyCount .E63 T : ℝ) ≤ ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808 := by
  have hint : (5808 : ℝ) * (copyCount .E63 T : ℝ) ≤ (T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ) := by
    exact_mod_cast univ_copyCount_bound_int T
  linarith

/-- Strict version of Theorem 1(a) in `ℝ` for every rooted topological tree with `|T| >= 2`. -/
theorem univ_copyCount_bound_strict {T : TopoTree} (hT : 2 ≤ T.leafCount) :
    (copyCount .E63 T : ℝ) < ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808 := by
  have hint : (5808 : ℝ) * (copyCount .E63 T : ℝ) < (T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ) := by
    exact_mod_cast univ_copyCount_bound_int_strict hT
  linarith

/-- Exact falling-factorial formula for `720 * choose(n, 6)` over `ℝ` when `n >= 6`. -/
theorem choose_six_real {n : ℕ} (hn : 6 ≤ n) :
    (Nat.choose n 6 : ℝ) =
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((n : ℝ) - 4) * ((n : ℝ) - 5)) / 720 := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 6
  have hfac : Nat.factorial 6 = 720 := by decide
  have hnat : 720 * n.choose 6 =
      n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
    rw [← hfac, ← hdesc]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  have hreal : (720 : ℝ) * (n.choose 6 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((n : ℝ) - 4) * ((n : ℝ) - 5) := by
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n))
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 2 ≤ n))
    have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 3 ≤ n))
    have h4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 4 ≤ n))
    have h5 : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 5 ≤ n))
    calc
      (720 : ℝ) * (n.choose 6 : ℝ) = ((720 * n.choose 6 : ℕ) : ℝ) := by push_cast; rfl
      _ = ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) : ℕ) : ℝ) := by rw [hnat]
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) *
            ((n - 4 : ℕ) : ℝ) * ((n - 5 : ℕ) : ℝ) := by push_cast; rfl
      _ = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
            ((n : ℝ) - 4) * ((n : ℝ) - 5) := by rw [h1, h2, h3, h4, h5]
  linarith

/-- **Finite density upper bound (Eq. (4) of the manuscript).** -/
theorem density_E63_le_finite {T : TopoTree} (hT : 6 ≤ T.leafCount) :
    density .E63 T ≤
      (15 / 121 : ℝ) * (((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) /
        ((T.leafCount : ℝ) * ((T.leafCount : ℝ) - 1) * ((T.leafCount : ℝ) - 2) *
          ((T.leafCount : ℝ) - 3) * ((T.leafCount : ℝ) - 4) * ((T.leafCount : ℝ) - 5))) := by
  unfold density
  rw [E63_leafCount, choose_six_real hT]
  set n : ℝ := (T.leafCount : ℝ)
  have hn6 : (6 : ℝ) ≤ n := by
    change (6 : ℝ) ≤ (T.leafCount : ℝ)
    exact_mod_cast hT
  have hDpos : 0 < n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
    have : 0 < n := by linarith
    have : 0 < n - 1 := by linarith
    have : 0 < n - 2 := by linarith
    have : 0 < n - 3 := by linarith
    have : 0 < n - 4 := by linarith
    have : 0 < n - 5 := by linarith
    positivity
  have hbound := univ_copyCount_bound T
  have hstep : (copyCount .E63 T : ℝ) / (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720) ≤
      ((n ^ 6 - n) / 5808) / (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720) :=
    div_le_div_of_nonneg_right hbound (by positivity)
  calc
    (copyCount .E63 T : ℝ) / (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720)
        ≤ ((n ^ 6 - n) / 5808) / (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720) := hstep
    _ = (15 / 121 : ℝ) * ((n ^ 6 - n) / (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5))) := by
        field_simp
        ring

/-- Explicit `O(1/|T|)` density upper bound valid for all rooted topological trees with
`|T| >= 30` leaves. -/
theorem density_E63_le_explicit {T : TopoTree} (hT : 30 ≤ T.leafCount) :
    density .E63 T ≤ 15 / 121 + 4 / (T.leafCount : ℝ) := by
  have hfin := density_E63_le_finite (by omega : 6 ≤ T.leafCount)
  set n : ℝ := (T.leafCount : ℝ)
  have hn30 : (30 : ℝ) ≤ n := by
    change (30 : ℝ) ≤ (T.leafCount : ℝ)
    exact_mod_cast hT
  have hn_pos : 0 < n := by linarith
  set D : ℝ := n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5)
  have hD_ge : n ^ 6 - 15 * n ^ 5 ≤ D := by
    have hdiff : D - (n ^ 6 - 15 * n ^ 5) =
        n * (n ^ 2 * (85 * n - 225) + (274 * n - 120)) := by
      dsimp only [D]
      ring
    have h1 : 0 ≤ 85 * n - 225 := by linarith
    have h2 : 0 ≤ 274 * n - 120 := by linarith
    have hnn : 0 ≤ D - (n ^ 6 - 15 * n ^ 5) := by
      rw [hdiff]
      positivity
    linarith
  have hD_half : n ^ 6 / 2 ≤ D := by
    have : n ^ 6 / 2 ≤ n ^ 6 - 15 * n ^ 5 := by
      have hfac : (n ^ 6 - 15 * n ^ 5) - n ^ 6 / 2 = n ^ 5 * (n - 30) / 2 := by ring
      have : 0 ≤ n - 30 := by linarith
      have : 0 ≤ n ^ 5 * (n - 30) / 2 := by positivity
      linarith
    linarith
  have hD_pos : 0 < D := by
    have : 0 < n ^ 6 / 2 := by positivity
    linarith
  have hratio : (n ^ 6 - n) / D ≤ 1 + 30 / n := by
    rw [div_le_iff₀ hD_pos]
    have h1 : n ^ 6 - n ≤ n ^ 6 := by linarith
    have h2 : n ^ 6 - D ≤ 15 * n ^ 5 := by linarith
    have h3 : 15 * n ^ 5 ≤ 30 / n * D := by
      have hmul : 15 * n ^ 5 = 30 / n * (n ^ 6 / 2) := by field_simp; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left hD_half (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 15 / 121)
  have htail : (15 / 121 : ℝ) * (1 + 30 / n) ≤ 15 / 121 + 4 / n := by
    have : (15 / 121 : ℝ) * (1 + 30 / n) = 15 / 121 + (450 / 121) / n := by ring
    rw [this]
    have hcoeff : (450 / 121 : ℝ) ≤ 4 := by norm_num
    have := div_le_div_of_nonneg_right hcoeff (le_of_lt hn_pos)
    linarith
  exact le_trans hfin (le_trans hmul htail)

/-- Asymptotic universal density upper bound: for every `ε > 0`, every sufficiently large
rooted topological tree satisfies `gamma(E_6^3, T) <= 15/121 + ε`. -/
theorem density_E63_le_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ T : TopoTree, N ≤ T.leafCount → density .E63 T ≤ 15 / 121 + ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  refine ⟨max 30 M, fun T hT => ?_⟩
  have h30 : 30 ≤ T.leafCount := le_trans (le_max_left 30 M) hT
  have hMle : (M : ℝ) ≤ (T.leafCount : ℝ) := by
    exact_mod_cast le_trans (le_max_right 30 M) hT
  have hgt : 4 / ε < (T.leafCount : ℝ) := lt_of_lt_of_le hM hMle
  have hnpos : (0 : ℝ) < (T.leafCount : ℝ) := by
    have : (30 : ℝ) ≤ (T.leafCount : ℝ) := by exact_mod_cast h30
    linarith
  have hdiv : 4 / (T.leafCount : ℝ) ≤ ε := by
    rw [div_le_iff₀ hnpos]
    have h1 : 4 < ε * (T.leafCount : ℝ) := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    linarith
  exact le_trans (density_E63_le_explicit h30) (by linarith)

end CzabarkaDaryTree
