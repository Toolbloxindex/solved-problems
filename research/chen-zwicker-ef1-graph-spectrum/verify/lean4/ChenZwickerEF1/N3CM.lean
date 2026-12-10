import ChenZwickerEF1.GraphG8
import Mathlib.Tactic.Linarith

/-!
# Regime `n = 3` (`yes`, `CM`, `EF1_outer`) on `G_8^+`

This module formalizes Section 4 (Lemma 4.1 and Theorem 4.2) of the manuscript:
for every common monotone valuation `v : MonotoneVal G8`, there exists a connected
`EF1_outer` allocation of `G_8^+` to `n = 3` agents, given constructively by the exact
eight-branch monotonicity decision tree (Branches A1, A2, A3, B1a, B1b, B2a, B2b, B2c).
-/

namespace ChenZwickerEF1

section N3Helpers

/-- Helper to assemble a 3-agent connected allocation from three explicit vertex subsets. -/
def mkAlloc3 (X0 X1 X2 : Finset V8)
    (hc0 : IsConnected G8 X0) (hc1 : IsConnected G8 X1) (hc2 : IsConnected G8 X2)
    (hd01 : Disjoint X0 X1) (hd02 : Disjoint X0 X2) (hd12 : Disjoint X1 X2)
    (hcov : X0 ∪ X1 ∪ X2 = Finset.univ) : ConnectedAllocation G8 3 where
  bundle
    | ⟨0, _⟩ => X0
    | ⟨1, _⟩ => X1
    | ⟨2, _⟩ => X2
  connected i := by fin_cases i <;> assumption
  disjoint i j hne := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · exact hd01
    · exact hd02
    · exact hd01.symm
    · exact absurd rfl hne
    · exact hd12
    · exact hd02.symm
    · exact hd12.symm
    · exact absurd rfl hne
  cover := by
    ext x
    have hmem : x ∈ X0 ∪ X1 ∪ X2 := by rw [hcov]; exact Finset.mem_univ x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h0 | h1) | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

/-- Helper to certify `IsEF1Outer` for a 3-agent common-monotone allocation built with `mkAlloc3`. -/
lemma isEF1Outer_mkAlloc3 (v : MonotoneVal G8) (X0 X1 X2 : Finset V8)
    (hc0 : IsConnected G8 X0) (hc1 : IsConnected G8 X1) (hc2 : IsConnected G8 X2)
    (hd01 : Disjoint X0 X1) (hd02 : Disjoint X0 X2) (hd12 : Disjoint X1 X2)
    (hcov : X0 ∪ X1 ∪ X2 = Finset.univ)
    (hw0 : ∃ x, IsOuter G8 X0 x ∧
      v.val (X0.erase x) ≤ v.val X0 ∧
      v.val (X0.erase x) ≤ v.val X1 ∧
      v.val (X0.erase x) ≤ v.val X2)
    (hw1 : ∃ x, IsOuter G8 X1 x ∧
      v.val (X1.erase x) ≤ v.val X0 ∧
      v.val (X1.erase x) ≤ v.val X1 ∧
      v.val (X1.erase x) ≤ v.val X2)
    (hw2 : ∃ x, IsOuter G8 X2 x ∧
      v.val (X2.erase x) ≤ v.val X0 ∧
      v.val (X2.erase x) ≤ v.val X1 ∧
      v.val (X2.erase x) ≤ v.val X2) :
    IsEF1Outer (fun _ => v) (mkAlloc3 X0 X1 X2 hc0 hc1 hc2 hd01 hd02 hd12 hcov) := by
  apply isEF1Outer_cm_of_outer_witness
  intro j
  fin_cases j
  · rcases hw0 with ⟨x, hx, h0, h1, h2⟩
    refine ⟨x, hx, fun i => ?_⟩
    fin_cases i <;> assumption
  · rcases hw1 with ⟨x, hx, h0, h1, h2⟩
    refine ⟨x, hx, fun i => ?_⟩
    fin_cases i <;> assumption
  · rcases hw2 with ⟨x, hx, h0, h1, h2⟩
    refine ⟨x, hx, fun i => ?_⟩
    fin_cases i <;> assumption

/-- Any three real numbers can be sorted in nonincreasing order by a permutation in `S_3`. -/
lemma exists_perm_sort3 (f : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 2) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 0) := by
  by_cases h01 : f 1 ≤ f 0
  · by_cases h12 : f 2 ≤ f 1
    · exact ⟨1, h12, h01⟩
    · by_cases h02 : f 2 ≤ f 0
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> linarith
      · refine ⟨Equiv.swap 0 2 * Equiv.swap 1 2, ?_, ?_⟩
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; linarith
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; linarith
  · by_cases h02 : f 2 ≤ f 0
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> linarith
    · by_cases h12 : f 2 ≤ f 1
      · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_⟩
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; linarith
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; linarith
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> linarith

-- Canonical subsets used in the 8 branches (with arm 0 = {a,la}, arm 1 = {b,lb}, arm 2 = {c,lc}).
private def sA1 : Finset V8 := {.a, .la}
private def sA2 : Finset V8 := {.b, .lb}
private def sA3 : Finset V8 := {.c, .lc}
private def sA3u : Finset V8 := {.c, .lc, .u}
private def sA2v : Finset V8 := {.b, .lb, .v}
private def sB3 : Finset V8 := {.c, .lc, .u, .v}
private def sA3u_a : Finset V8 := {.c, .lc, .u, .a}
private def sA2v_a : Finset V8 := {.b, .lb, .v, .a}
private def sA2_a : Finset V8 := {.b, .lb, .a}
private def sB3_a : Finset V8 := {.c, .lc, .u, .v, .a}
private def sB3_ab : Finset V8 := {.c, .lc, .u, .v, .a, .b}

-- Connectivity certificates (paper Lemma 4.1).
private lemma hc_la : IsConnected G8 {.la} := isConnected_singleton G8 .la
private lemma hc_lb : IsConnected G8 {.lb} := isConnected_singleton G8 .lb
private lemma hc_a : IsConnected G8 {.a} := isConnected_singleton G8 .a
private lemma hc_b : IsConnected G8 {.b} := isConnected_singleton G8 .b
private lemma hc_A1 : IsConnected G8 sA1 := (isConnected_G8_iff sA1).mpr (Or.inr (by decide))
private lemma hc_A2 : IsConnected G8 sA2 := (isConnected_G8_iff sA2).mpr (Or.inr (by decide))
private lemma hc_A3 : IsConnected G8 sA3 := (isConnected_G8_iff sA3).mpr (Or.inr (by decide))
private lemma hc_A3u : IsConnected G8 sA3u := (isConnected_G8_iff sA3u).mpr (Or.inr (by decide))
private lemma hc_A2v : IsConnected G8 sA2v := (isConnected_G8_iff sA2v).mpr (Or.inr (by decide))
private lemma hc_B3 : IsConnected G8 sB3 := (isConnected_G8_iff sB3).mpr (Or.inr (by decide))
private lemma hc_A3u_a : IsConnected G8 sA3u_a := (isConnected_G8_iff sA3u_a).mpr (Or.inr (by decide))
private lemma hc_A2v_a : IsConnected G8 sA2v_a := (isConnected_G8_iff sA2v_a).mpr (Or.inr (by decide))
private lemma hc_A2_a : IsConnected G8 sA2_a := (isConnected_G8_iff sA2_a).mpr (Or.inr (by decide))
private lemma hc_B3_a : IsConnected G8 sB3_a := (isConnected_G8_iff sB3_a).mpr (Or.inr (by decide))
private lemma hc_B3_ab : IsConnected G8 sB3_ab := (isConnected_G8_iff sB3_ab).mpr (Or.inr (by decide))

-- Outer-vertex certificates (paper Lemma 4.1).
private lemma ho_A1_a : IsOuter G8 sA1 .a := by
  refine ⟨by decide, ?_⟩
  have h : sA1.erase .a = {.la} := by decide
  rw [h]; exact hc_la

private lemma ho_A1_la : IsOuter G8 sA1 .la := by
  refine ⟨by decide, ?_⟩
  have h : sA1.erase .la = {.a} := by decide
  rw [h]; exact hc_a

private lemma ho_A2_b : IsOuter G8 sA2 .b := by
  refine ⟨by decide, ?_⟩
  have h : sA2.erase .b = {.lb} := by decide
  rw [h]; exact hc_lb

private lemma ho_A2_lb : IsOuter G8 sA2 .lb := by
  refine ⟨by decide, ?_⟩
  have h : sA2.erase .lb = {.b} := by decide
  rw [h]; exact hc_b

private lemma ho_A3u_u : IsOuter G8 sA3u .u := by
  refine ⟨by decide, ?_⟩
  have h : sA3u.erase .u = sA3 := by decide
  rw [h]; exact hc_A3

private lemma ho_A2v_v : IsOuter G8 sA2v .v := by
  refine ⟨by decide, ?_⟩
  have h : sA2v.erase .v = sA2 := by decide
  rw [h]; exact hc_A2

private lemma ho_B3_v : IsOuter G8 sB3 .v := by
  refine ⟨by decide, ?_⟩
  have h : sB3.erase .v = sA3u := by decide
  rw [h]; exact hc_A3u

private lemma ho_A3u_a_a : IsOuter G8 sA3u_a .a := by
  refine ⟨by decide, ?_⟩
  have h : sA3u_a.erase .a = sA3u := by decide
  rw [h]; exact hc_A3u

private lemma ho_A2v_a_a : IsOuter G8 sA2v_a .a := by
  refine ⟨by decide, ?_⟩
  have h : sA2v_a.erase .a = sA2v := by decide
  rw [h]; exact hc_A2v

private lemma ho_A2_a_a : IsOuter G8 sA2_a .a := by
  refine ⟨by decide, ?_⟩
  have h : sA2_a.erase .a = sA2 := by decide
  rw [h]; exact hc_A2

private lemma ho_B3_a_a : IsOuter G8 sB3_a .a := by
  refine ⟨by decide, ?_⟩
  have h : sB3_a.erase .a = sB3 := by decide
  rw [h]; exact hc_B3

private lemma ho_B3_ab_b : IsOuter G8 sB3_ab .b := by
  refine ⟨by decide, ?_⟩
  have h : sB3_ab.erase .b = sB3_a := by decide
  rw [h]; exact hc_B3_a

private lemma exists_outer_A1_eq_min (v : MonotoneVal G8) :
    ∃ x, IsOuter G8 sA1 x ∧ v.val (sA1.erase x) = min (v.val {.la}) (v.val {.a}) := by
  by_cases h : v.val {.la} ≤ v.val {.a}
  · refine ⟨.a, ho_A1_a, ?_⟩
    have he : sA1.erase .a = {.la} := by decide
    rw [he, min_eq_left h]
  · refine ⟨.la, ho_A1_la, ?_⟩
    have he : sA1.erase .la = {.a} := by decide
    rw [he, min_eq_right (le_of_not_ge h)]

private lemma exists_outer_A2_eq_min (v : MonotoneVal G8) :
    ∃ x, IsOuter G8 sA2 x ∧ v.val (sA2.erase x) = min (v.val {.lb}) (v.val {.b}) := by
  by_cases h : v.val {.lb} ≤ v.val {.b}
  · refine ⟨.b, ho_A2_b, ?_⟩
    have he : sA2.erase .b = {.lb} := by decide
    rw [he, min_eq_left h]
  · refine ⟨.lb, ho_A2_lb, ?_⟩
    have he : sA2.erase .lb = {.b} := by decide
    rw [he, min_eq_right (le_of_not_ge h)]

/-- Subcase B2 with `v({lb}) ≤ v({la})`, `v(B3) < v(A1)`, and `v(B3) < v(A2)`
(paper Branches B2a, B2b, B2c). -/
private lemma n3_subcase_B2_ordered (v : MonotoneVal G8)
    (hl : v.val {.lb} ≤ v.val {.la})
    (h1 : v.val sB3 < v.val sA1)
    (h2 : v.val sB3 < v.val sA2) :
    ∃ A : ConnectedAllocation G8 3, IsEF1Outer (fun _ => v) A := by
  let m1 := min (v.val {.la}) (v.val {.a})
  let m2 := min (v.val {.lb}) (v.val {.b})
  have hm1_le_la : m1 ≤ v.val {.la} := min_le_left _ _
  have hm2_le_lb : m2 ≤ v.val {.lb} := min_le_left _ _
  have hla_le_A1 : v.val {.la} ≤ v.val sA1 := v.val_mono hc_la hc_A1 (by decide)
  have hlb_le_A2 : v.val {.lb} ≤ v.val sA2 := v.val_mono hc_lb hc_A2 (by decide)
  have hA3u_le_B3 : v.val sA3u ≤ v.val sB3 := v.val_mono hc_A3u hc_B3 (by decide)
  have hB3_le_B3a : v.val sB3 ≤ v.val sB3_a := v.val_mono hc_B3 hc_B3_a (by decide)
  have hB3a_le_B3ab : v.val sB3_a ≤ v.val sB3_ab := v.val_mono hc_B3_a hc_B3_ab (by decide)
  have h0_le_B3 : 0 ≤ v.val sB3 := v.val_nonneg _ hc_B3
  have h0_le_la : 0 ≤ v.val {.la} := v.val_nonneg _ hc_la
  have h0_le_lb : 0 ≤ v.val {.lb} := v.val_nonneg _ hc_lb
  have h0_le_A2 : 0 ≤ v.val sA2 := v.val_nonneg _ hc_A2
  have h0_le_B3a : 0 ≤ v.val sB3_a := v.val_nonneg _ hc_B3_a
  have h0_le_B3ab : 0 ≤ v.val sB3_ab := v.val_nonneg _ hc_B3_ab
  by_cases hB2a : max m1 m2 ≤ v.val sB3
  · -- Branch B2a: `(sA1, sA2, sB3)`
    have hm1_le : m1 ≤ v.val sB3 := le_trans (le_max_left _ _) hB2a
    have hm2_le : m2 ≤ v.val sB3 := le_trans (le_max_right _ _) hB2a
    refine ⟨mkAlloc3 sA1 sA2 sB3 hc_A1 hc_A2 hc_B3 (by decide) (by decide) (by decide) (by decide), ?_⟩
    apply isEF1Outer_mkAlloc3
    · obtain ⟨x, hx, hval⟩ := exists_outer_A1_eq_min v
      exact ⟨x, hx, by rw [hval]; linarith, by rw [hval]; linarith, by rw [hval]; linarith⟩
    · obtain ⟨x, hx, hval⟩ := exists_outer_A2_eq_min v
      exact ⟨x, hx, by rw [hval]; linarith, by rw [hval]; linarith, by rw [hval]; linarith⟩
    · refine ⟨.v, ho_B3_v, ?_, ?_, ?_⟩
      all_goals
        have he : sB3.erase .v = sA3u := by decide
        rw [he]; linarith
  · -- `max m1 m2 > v(B3)`
    have hgt : v.val sB3 < max m1 m2 := lt_of_not_ge hB2a
    have hla_gt_B3 : v.val sB3 < v.val {.la} := by
      have : max m1 m2 ≤ v.val {.la} := max_le hm1_le_la (le_trans hm2_le_lb hl)
      linarith
    have hm2_le_la : m2 ≤ v.val {.la} := le_trans hm2_le_lb hl
    by_cases hB2b : m2 ≤ v.val sB3_a
    · -- Branch B2b: `(sB3_a, sA2, {.la})`
      refine ⟨mkAlloc3 sB3_a sA2 {.la} hc_B3_a hc_A2 hc_la
        (by decide) (by decide) (by decide) (by decide), ?_⟩
      apply isEF1Outer_mkAlloc3
      · refine ⟨.a, ho_B3_a_a, ?_, ?_, ?_⟩
        all_goals
          have he : sB3_a.erase .a = sB3 := by decide
          rw [he]; linarith
      · obtain ⟨x, hx, hval⟩ := exists_outer_A2_eq_min v
        exact ⟨x, hx, by rw [hval]; linarith, by rw [hval]; linarith, by rw [hval]; linarith⟩
      · refine ⟨.la, isOuter_singleton G8 .la, ?_, ?_, ?_⟩
        all_goals simp [v.val_empty]; linarith
    · -- Branch B2c: `({.la}, {.lb}, sB3_ab)`
      have hB3a_lt_m2 : v.val sB3_a < m2 := lt_of_not_ge hB2b
      refine ⟨mkAlloc3 {.la} {.lb} sB3_ab hc_la hc_lb hc_B3_ab
        (by decide) (by decide) (by decide) (by decide), ?_⟩
      apply isEF1Outer_mkAlloc3
      · refine ⟨.la, isOuter_singleton G8 .la, ?_, ?_, ?_⟩
        all_goals simp [v.val_empty]; linarith
      · refine ⟨.lb, isOuter_singleton G8 .lb, ?_, ?_, ?_⟩
        all_goals simp [v.val_empty]; linarith
      · refine ⟨.b, ho_B3_ab_b, ?_, ?_, ?_⟩
        all_goals
          have he : sB3_ab.erase .b = sB3_a := by decide
          rw [he]; linarith

/-- Complete 8-branch proof for sorted arms `v(A3) ≤ v(A2) ≤ v(A1)` (paper Theorem 4.2). -/
private lemma n3_cm_sorted (v : MonotoneVal G8)
    (h32 : v.val sA3 ≤ v.val sA2) (h21 : v.val sA2 ≤ v.val sA1) :
    ∃ A : ConnectedAllocation G8 3, IsEF1Outer (fun _ => v) A := by
  let m1 := min (v.val {.la}) (v.val {.a})
  let m2 := min (v.val {.lb}) (v.val {.b})
  have hm1_le_la : m1 ≤ v.val {.la} := min_le_left _ _
  have hm2_le_lb : m2 ≤ v.val {.lb} := min_le_left _ _
  have hla_le_A1 : v.val {.la} ≤ v.val sA1 := v.val_mono hc_la hc_A1 (by decide)
  have hlb_le_A2 : v.val {.lb} ≤ v.val sA2 := v.val_mono hc_lb hc_A2 (by decide)
  have hA2_le_A2v : v.val sA2 ≤ v.val sA2v := v.val_mono hc_A2 hc_A2v (by decide)
  have hA3_le_A3u : v.val sA3 ≤ v.val sA3u := v.val_mono hc_A3 hc_A3u (by decide)
  have hA3u_le_B3 : v.val sA3u ≤ v.val sB3 := v.val_mono hc_A3u hc_B3 (by decide)
  have hA3u_le_A3ua : v.val sA3u ≤ v.val sA3u_a := v.val_mono hc_A3u hc_A3u_a (by decide)
  have hA2v_le_A2va : v.val sA2v ≤ v.val sA2v_a := v.val_mono hc_A2v hc_A2v_a (by decide)
  have hA2_le_A2a : v.val sA2 ≤ v.val sA2_a := v.val_mono hc_A2 hc_A2_a (by decide)
  have h0_le_la : 0 ≤ v.val {.la} := v.val_nonneg _ hc_la
  have h0_le_A3u : 0 ≤ v.val sA3u := v.val_nonneg _ hc_A3u
  have h0_le_A2v : 0 ≤ v.val sA2v := v.val_nonneg _ hc_A2v
  have h0_le_A3ua : 0 ≤ v.val sA3u_a := v.val_nonneg _ hc_A3u_a
  have h0_le_A2va : 0 ≤ v.val sA2v_a := v.val_nonneg _ hc_A2v_a
  have h0_le_B3 : 0 ≤ v.val sB3 := v.val_nonneg _ hc_B3
  have h0_le_A2a : 0 ≤ v.val sA2_a := v.val_nonneg _ hc_A2_a
  by_cases hCaseA : v.val sA2 ≤ v.val sA3u
  · -- Case A: `v(A2) ≤ v(A3^u)`
    by_cases hA1 : m1 ≤ min (v.val sA2v) (v.val sA3u)
    · -- Branch A1: `(sA1, sA2v, sA3u)`
      have hm1_A2v : m1 ≤ v.val sA2v := le_trans hA1 (min_le_left _ _)
      have hm1_A3u : m1 ≤ v.val sA3u := le_trans hA1 (min_le_right _ _)
      refine ⟨mkAlloc3 sA1 sA2v sA3u hc_A1 hc_A2v hc_A3u
        (by decide) (by decide) (by decide) (by decide), ?_⟩
      apply isEF1Outer_mkAlloc3
      · obtain ⟨x, hx, hval⟩ := exists_outer_A1_eq_min v
        exact ⟨x, hx, by rw [hval]; linarith, by rw [hval]; linarith, by rw [hval]; linarith⟩
      · refine ⟨.v, ho_A2v_v, ?_, ?_, ?_⟩
        all_goals
          have he : sA2v.erase .v = sA2 := by decide
          rw [he]; linarith
      · refine ⟨.u, ho_A3u_u, ?_, ?_, ?_⟩
        all_goals
          have he : sA3u.erase .u = sA3 := by decide
          rw [he]; linarith
    · have hgt : min (v.val sA2v) (v.val sA3u) < m1 := lt_of_not_ge hA1
      by_cases hA2 : v.val sA3u ≤ v.val sA2v
      · -- Branch A2: `(sA3u_a, sA2v, {.la})`
        have hmin : min (v.val sA2v) (v.val sA3u) = v.val sA3u := min_eq_right hA2
        rw [hmin] at hgt
        refine ⟨mkAlloc3 sA3u_a sA2v {.la} hc_A3u_a hc_A2v hc_la
          (by decide) (by decide) (by decide) (by decide), ?_⟩
        apply isEF1Outer_mkAlloc3
        · refine ⟨.a, ho_A3u_a_a, ?_, ?_, ?_⟩
          all_goals
            have he : sA3u_a.erase .a = sA3u := by decide
            rw [he]; linarith
        · refine ⟨.v, ho_A2v_v, ?_, ?_, ?_⟩
          all_goals
            have he : sA2v.erase .v = sA2 := by decide
            rw [he]; linarith
        · refine ⟨.la, isOuter_singleton G8 .la, ?_, ?_, ?_⟩
          all_goals simp [v.val_empty]; linarith
      · -- Branch A3: `(sA2v_a, sA3u, {.la})`
        have hlt : v.val sA2v < v.val sA3u := lt_of_not_ge hA2
        have hmin : min (v.val sA2v) (v.val sA3u) = v.val sA2v := min_eq_left (le_of_lt hlt)
        rw [hmin] at hgt
        refine ⟨mkAlloc3 sA2v_a sA3u {.la} hc_A2v_a hc_A3u hc_la
          (by decide) (by decide) (by decide) (by decide), ?_⟩
        apply isEF1Outer_mkAlloc3
        · refine ⟨.a, ho_A2v_a_a, ?_, ?_, ?_⟩
          all_goals
            have he : sA2v_a.erase .a = sA2v := by decide
            rw [he]; linarith
        · refine ⟨.u, ho_A3u_u, ?_, ?_, ?_⟩
          all_goals
            have he : sA3u.erase .u = sA3 := by decide
            rw [he]; linarith
        · refine ⟨.la, isOuter_singleton G8 .la, ?_, ?_, ?_⟩
          all_goals simp [v.val_empty]; linarith
  · -- Case B: `v(A3^u) < v(A2)`
    have hA3u_lt_A2 : v.val sA3u < v.val sA2 := lt_of_not_ge hCaseA
    by_cases hSubB1 : v.val sA2 ≤ v.val sB3
    · -- Subcase B1: `v(A3^u) < v(A2) ≤ v(B3)`
      by_cases hB1a : m1 ≤ v.val sA2
      · -- Branch B1a: `(sA1, sA2, sB3)`
        refine ⟨mkAlloc3 sA1 sA2 sB3 hc_A1 hc_A2 hc_B3
          (by decide) (by decide) (by decide) (by decide), ?_⟩
        apply isEF1Outer_mkAlloc3
        · obtain ⟨x, hx, hval⟩ := exists_outer_A1_eq_min v
          exact ⟨x, hx, by rw [hval]; linarith, by rw [hval]; linarith, by rw [hval]; linarith⟩
        · obtain ⟨x, hx, hval⟩ := exists_outer_A2_eq_min v
          exact ⟨x, hx, by rw [hval]; linarith, by rw [hval]; linarith, by rw [hval]; linarith⟩
        · refine ⟨.v, ho_B3_v, ?_, ?_, ?_⟩
          all_goals
            have he : sB3.erase .v = sA3u := by decide
            rw [he]; linarith
      · -- Branch B1b: `(sB3, sA2_a, {.la})`
        have hm1_gt : v.val sA2 < m1 := lt_of_not_ge hB1a
        refine ⟨mkAlloc3 sB3 sA2_a {.la} hc_B3 hc_A2_a hc_la
          (by decide) (by decide) (by decide) (by decide), ?_⟩
        apply isEF1Outer_mkAlloc3
        · refine ⟨.v, ho_B3_v, ?_, ?_, ?_⟩
          all_goals
            have he : sB3.erase .v = sA3u := by decide
            rw [he]; linarith
        · refine ⟨.a, ho_A2_a_a, ?_, ?_, ?_⟩
          all_goals
            have he : sA2_a.erase .a = sA2 := by decide
            rw [he]; linarith
        · refine ⟨.la, isOuter_singleton G8 .la, ?_, ?_, ?_⟩
          all_goals simp [v.val_empty]; linarith
    · -- Subcase B2: `v(B3) < v(A2) ≤ v(A1)`
      have hB3_lt_A2 : v.val sB3 < v.val sA2 := lt_of_not_ge hSubB1
      have hB3_lt_A1 : v.val sB3 < v.val sA1 := lt_of_lt_of_le hB3_lt_A2 h21
      by_cases hleaf : v.val {.lb} ≤ v.val {.la}
      · exact n3_subcase_B2_ordered v hleaf hB3_lt_A1 hB3_lt_A2
      · -- Swap arms 0 and 1 via `armAut (Equiv.swap 0 1)`
        let e : G8 ≃g G8 := armAut (Equiv.swap 0 1)
        let v' : MonotoneVal G8 := v.comapIso e
        have hmap_la : ({V8.la} : Finset V8).map e.toEquiv.toEmbedding = {.lb} := by decide
        have hmap_lb : ({V8.lb} : Finset V8).map e.toEquiv.toEmbedding = {.la} := by decide
        have hmap_A1 : sA1.map e.toEquiv.toEmbedding = sA2 := by decide
        have hmap_A2 : sA2.map e.toEquiv.toEmbedding = sA1 := by decide
        have hmap_B3 : sB3.map e.toEquiv.toEmbedding = sB3 := by decide
        have hl' : v'.val {.lb} ≤ v'.val {.la} := by
          change v.val (({V8.lb} : Finset V8).map e.toEquiv.toEmbedding) ≤
            v.val (({V8.la} : Finset V8).map e.toEquiv.toEmbedding)
          rw [hmap_lb, hmap_la]
          linarith
        have h1' : v'.val sB3 < v'.val sA1 := by
          change v.val (sB3.map e.toEquiv.toEmbedding) < v.val (sA1.map e.toEquiv.toEmbedding)
          rw [hmap_B3, hmap_A1]
          exact hB3_lt_A2
        have h2' : v'.val sB3 < v'.val sA2 := by
          change v.val (sB3.map e.toEquiv.toEmbedding) < v.val (sA2.map e.toEquiv.toEmbedding)
          rw [hmap_B3, hmap_A2]
          exact hB3_lt_A1
        obtain ⟨A', hA'⟩ := n3_subcase_B2_ordered v' hl' h1' h2'
        exact ⟨A'.mapIso e, isEF1Outer_mapIso e hA'⟩

end N3Helpers

/-- Regime `n = 3` (`yes` under all common monotone `CM` valuations and `EF1_outer`,
paper Theorem 4.2). -/
theorem G8_n3_yes_CM : YesEF1Outer G8 (CMClass G8) 3 := by
  rintro prof ⟨v, rfl⟩
  obtain ⟨σ, h32, h21⟩ := exists_perm_sort3 (fun i => v.val (arm i))
  let e : G8 ≃g G8 := armAut σ
  let v' : MonotoneVal G8 := v.comapIso e
  have hA1 : sA1 = arm 0 := by decide
  have hA2 : sA2 = arm 1 := by decide
  have hA3 : sA3 = arm 2 := by decide
  have h32' : v'.val sA3 ≤ v'.val sA2 := by
    change v.val (sA3.map e.toEquiv.toEmbedding) ≤ v.val (sA2.map e.toEquiv.toEmbedding)
    rw [hA3, hA2, armAut_arm, armAut_arm]
    exact h32
  have h21' : v'.val sA2 ≤ v'.val sA1 := by
    change v.val (sA2.map e.toEquiv.toEmbedding) ≤ v.val (sA1.map e.toEquiv.toEmbedding)
    rw [hA2, hA1, armAut_arm, armAut_arm]
    exact h21
  obtain ⟨A', hA'⟩ := n3_cm_sorted v' h32' h21'
  exact ⟨A'.mapIso e, isEF1Outer_mapIso e hA'⟩

end ChenZwickerEF1
