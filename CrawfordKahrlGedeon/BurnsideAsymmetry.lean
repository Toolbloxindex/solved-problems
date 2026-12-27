module

public import CrawfordKahrlGedeon.Concentration
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

/-!
# Burnside Transfer, Edge-Slot Orbit Deficit, and All-8-Models Resolution

This module formalizes Section 5 of the paper:
* **Lemma 7** (`lemma7_burnside_transfer`): Exact Burnside transfer inequality from any
  `S_n`-invariant labeled subset `W` to its unlabeled isomorphism quotient `W / S_n`.
* **Lemma 8** (`lemma8_orbit_deficit`): Edge-slot orbit deficit `M - c(π) ≥ s(n - 2)/4`
  across all four graph models (`undirLoopless`, `undirLooped`, `dirLoopless`, `dirLooped`).
* **Proposition 2** (`prop2_asymmetry_bound`): Explicit asymmetry tail bound
  `∑_{π ≠ 1} |Fix(π)| / |G_n| ≤ 2 n^2 (q + 1)^{-(n - 2)/2} = R_aut(n, q)` for `n ≥ 16, q ≥ 2`.
* **Theorem 2** (`theorem2_quantitative_conjecture415`): Quantitative resolution and
  asymptotic convergence to `1` of Conjecture 4.15 across all 8 models (4 labeled + 4 unlabeled).
* **Corollary 1** (`cor1_pointwise_deviation_decrease`): Pointwise decrease of the
  distinguishability deviation `Δ(D_d(G)) < Δ(G)` for every `G ∈ U_n^pt` and every `d`.
-/

namespace CrawfordKahrlGedeon

open Finset BigOperators

-- ============================================================================
-- Section 1: Unlabeled Cardinalities, Fixed-Point Counts, and Orbit Counts
-- ============================================================================

open scoped Classical in
/-- Classical `Fintype` instance on the unlabeled isomorphism quotient `UnlabeledGraph m n q`. -/
noncomputable instance instFintypeUnlabeledGraph (m : GraphModel) (n q : ℕ) :
    Fintype (UnlabeledGraph m n q) :=
  inferInstance

open scoped Classical in
/-- Cardinality of the image of a labeled graph subset `W` in `UnlabeledGraph m n q`. -/
noncomputable def unlabeledCount {m : GraphModel} {n q : ℕ}
    (W : Finset (LGraph m n q)) : ℕ :=
  (W.image (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (LGraph m n q)))).card

open scoped Classical in
/-- Number of unlabeled isomorphism classes in `U_n / S_n`. -/
noncomputable def unlabeledUnCard (m : GraphModel) (n q : ℕ) : ℕ :=
  unlabeledCount (Finset.univ.filter fun G : LGraph m n q => inUn G)

/-- Number of unlabeled isomorphism classes in `U_n^pt / S_n`. -/
noncomputable def unlabeledUnPtCard (m : GraphModel) (n q : ℕ) : ℕ := by
  classical
  exact unlabeledCount (Finset.univ.filter fun G : LGraph m n q => inUnPt G)

/-- Number of labeled graphs fixed by a vertex permutation `π ∈ S_n`. -/
noncomputable def fixedCount (m : GraphModel) (n q : ℕ) (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : LGraph m n q => π • G = G).card

/-- Number `c(π)` of `⟨π⟩`-orbits on the edge-slot set `Slot m n`. -/
noncomputable def slotOrbitCount (m : GraphModel) (n : ℕ) (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers π) (Slot m n)))

/-- Explicit asymmetry tail bound `R_aut(n, q) := 2 n^2 (q + 1)^{-(n - 2)/2}`. -/
noncomputable def R_aut (n q : ℕ) : ℝ :=
  ((2 : ℕ) : ℝ) * (n : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ (-(((n - 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)))

theorem R_aut_nonneg (n q : ℕ) : 0 ≤ R_aut n q := by
  unfold R_aut
  positivity

-- ============================================================================
-- Section 2: Lemma 7 - Exact Burnside Transfer Inequality
-- ============================================================================

private theorem card_fixedBy_eq_fixedCount (m : GraphModel) (n q : ℕ)
    (π : Equiv.Perm (Fin n)) :
    Fintype.card (MulAction.fixedBy (LGraph m n q) π) = fixedCount m n q π := by
  classical
  unfold fixedCount
  rw [Fintype.card_subtype]
  rfl

/-- **Lemma 7 (Exact Burnside Transfer Inequality):**
For any `S_n`-invariant subset `W ⊆ G_n`,
`1 - |W / S_n| / |G̃_n| ≤ (1 - |W| / |G_n|) + ∑_{π ≠ 1} |Fix(π)| / |G_n|`. -/
theorem lemma7_burnside_transfer (m : GraphModel) (n q : ℕ)
    (W : Finset (LGraph m n q)) (hW : ∀ π : Equiv.Perm (Fin n), ∀ G, G ∈ W → π • G ∈ W) :
    1 - (unlabeledCount W : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤
      (1 - (W.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ)) +
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        (fixedCount m n q π : ℝ) / (Fintype.card (LGraph m n q) : ℝ) := by
  classical
  let GGrp := Equiv.Perm (Fin n)
  let α := LGraph m n q
  let r := MulAction.orbitRel GGrp α
  let mk : α → UnlabeledGraph m n q := Quotient.mk r
  let Wtilde : Finset (UnlabeledGraph m n q) := W.image mk
  have hWtilde_card : unlabeledCount W = Wtilde.card := by
    unfold unlabeledCount
    convert rfl
  let fib : UnlabeledGraph m n q → Finset α := fun c =>
    Finset.univ.filter fun x => mk x = c
  -- Each fiber is the image of `GGrp` acting on `Quotient.out c`, so `|fib c| ≤ |GGrp|`.
  have hfib_le : ∀ c : UnlabeledGraph m n q, (fib c).card ≤ Fintype.card GGrp := by
    intro c
    let y : α := Quotient.out c
    have hsub : fib c ⊆ Finset.univ.image (fun g : GGrp => g • y) := by
      intro x hx
      have hmk : mk x = c := (Finset.mem_filter.mp hx).2
      have hrel : r.r x y := Quotient.exact (hmk.trans (Quotient.out_eq c).symm)
      rcases hrel with ⟨g, hg⟩
      exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, hg⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  -- Disjoint fibers partition `Finset.univ` and `Finset.univ \ W`.
  have hsum_all : ∑ c : UnlabeledGraph m n q, (fib c).card = Fintype.card α := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset (UnlabeledGraph m n q)))
      (f := mk) (fun x _ => Finset.mem_univ _)
    simpa [fib] using h.symm
  have hmem_W_iff : ∀ x : α, mk x ∈ Wtilde ↔ x ∈ W := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hyW, hyx⟩
      have hrel : r.r y x := Quotient.exact hyx
      rcases hrel with ⟨g, hg⟩
      have hg' : g⁻¹ • y = x := by
        rw [← hg, inv_smul_smul]
      rw [← hg']
      exact hW g⁻¹ y hyW
    · intro hx
      exact Finset.mem_image_of_mem mk hx
  have hsum_compl : ∑ c ∈ (Finset.univ \ Wtilde), (fib c).card = (Finset.univ \ W).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ \ W)) (t := (Finset.univ \ Wtilde)) (f := mk)
      (fun x hx => by
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact fun hmem => hx ((hmem_W_iff x).mp hmem))
    rw [h]
    refine Finset.sum_congr rfl fun c hc => ?_
    congr 1
    ext x
    simp only [fib, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hxc
      refine ⟨fun hxW => ?_, hxc⟩
      have hmc : c ∈ Wtilde := hxc ▸ (hmem_W_iff x).mpr hxW
      exact (Finset.mem_sdiff.mp hc).2 hmc
    · exact fun h => h.2
  -- Exact Burnside lemma from Mathlib.
  have hburnside : ∑ π : GGrp, fixedCount m n q π =
      Fintype.card (UnlabeledGraph m n q) * Fintype.card GGrp := by
    have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group GGrp α
    have hcard_q : Fintype.card (MulAction.orbitRel.Quotient GGrp α) =
        Fintype.card (UnlabeledGraph m n q) :=
      Fintype.card_congr (Equiv.refl _)
    rw [hcard_q] at hb
    rw [← hb]
    refine Finset.sum_congr rfl fun π _ => ?_
    exact (card_fixedBy_eq_fixedCount m n q π).symm
  have hfix_one : fixedCount m n q 1 = Fintype.card α := by
    unfold fixedCount
    have hfil : (Finset.univ.filter fun G : LGraph m n q => (1 : Equiv.Perm (Fin n)) • G = G) =
        Finset.univ := by
      ext G
      simp
    rw [hfil, Finset.card_univ]
  have hburnside_split : (Fintype.card (UnlabeledGraph m n q) : ℝ) * (Fintype.card GGrp : ℝ) =
      (Fintype.card α : ℝ) +
      ∑ π ∈ Finset.univ.erase (1 : GGrp), (fixedCount m n q π : ℝ) := by
    have hsplit : ∑ π : GGrp, fixedCount m n q π =
        fixedCount m n q 1 + ∑ π ∈ Finset.univ.erase (1 : GGrp), fixedCount m n q π :=
      (Finset.add_sum_erase Finset.univ (fun π => fixedCount m n q π) (Finset.mem_univ 1)).symm
    have heq : Fintype.card (UnlabeledGraph m n q) * Fintype.card GGrp =
        Fintype.card α + ∑ π ∈ Finset.univ.erase (1 : GGrp), fixedCount m n q π := by
      rw [← hburnside, hsplit, hfix_one]
    exact_mod_cast heq
  -- Positivity of cardinalities.
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    change (0 : ℝ) < (Fintype.card (LGraph m n q) : ℝ)
    rw [card_LGraph]; positivity
  have hG_pos : (0 : ℝ) < (Fintype.card GGrp : ℝ) := by
    have h1 : 0 < Fintype.card GGrp := Fintype.card_pos
    exact_mod_cast h1
  have hQ_ge : (Fintype.card α : ℝ) / (Fintype.card GGrp : ℝ) ≤
      (Fintype.card (UnlabeledGraph m n q) : ℝ) := by
    have hsum_le : Fintype.card α ≤ Fintype.card (UnlabeledGraph m n q) * Fintype.card GGrp := by
      rw [← hsum_all]
      calc ∑ c : UnlabeledGraph m n q, (fib c).card
          ≤ ∑ _c : UnlabeledGraph m n q, Fintype.card GGrp :=
            Finset.sum_le_sum fun c _ => hfib_le c
        _ = Fintype.card (UnlabeledGraph m n q) * Fintype.card GGrp := by simp
    have hsum_le_r : (Fintype.card α : ℝ) ≤
        (Fintype.card (UnlabeledGraph m n q) : ℝ) * (Fintype.card GGrp : ℝ) := by
      exact_mod_cast hsum_le
    exact (div_le_iff₀ hG_pos).mpr hsum_le_r
  have hQ_pos : (0 : ℝ) < (Fintype.card (UnlabeledGraph m n q) : ℝ) :=
    lt_of_lt_of_le (div_pos hα_pos hG_pos) hQ_ge
  -- Core inequality: `|U \ W̃| ≤ |U \ W| / |GGrp| + (|Q| - |α| / |GGrp|)`.
  have hcompl_ineq : ((Finset.univ \ Wtilde).card : ℝ) ≤
      ((Finset.univ \ W).card : ℝ) / (Fintype.card GGrp : ℝ) +
      (∑ π ∈ Finset.univ.erase (1 : GGrp), (fixedCount m n q π : ℝ)) / (Fintype.card GGrp : ℝ) := by
    have hsplit_c : ((Finset.univ \ Wtilde).card : ℝ) =
        ∑ c ∈ (Finset.univ \ Wtilde), ((fib c).card : ℝ) / (Fintype.card GGrp : ℝ) +
        ∑ c ∈ (Finset.univ \ Wtilde), (1 - ((fib c).card : ℝ) / (Fintype.card GGrp : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      simp
    have hnonneg : ∀ c : UnlabeledGraph m n q,
        0 ≤ 1 - ((fib c).card : ℝ) / (Fintype.card GGrp : ℝ) := by
      intro c
      have hle : ((fib c).card : ℝ) ≤ (Fintype.card GGrp : ℝ) := by exact_mod_cast hfib_le c
      have hdiv : ((fib c).card : ℝ) / (Fintype.card GGrp : ℝ) ≤ 1 := (div_le_one hG_pos).mpr hle
      linarith
    have hsum_sub_le :
        ∑ c ∈ (Finset.univ \ Wtilde), (1 - ((fib c).card : ℝ) / (Fintype.card GGrp : ℝ)) ≤
        ∑ c : UnlabeledGraph m n q, (1 - ((fib c).card : ℝ) / (Fintype.card GGrp : ℝ)) :=
      Finset.sum_le_univ_sum_of_nonneg hnonneg
    have hsum_first :
        ∑ c ∈ (Finset.univ \ Wtilde), ((fib c).card : ℝ) / (Fintype.card GGrp : ℝ) =
        ((Finset.univ \ W).card : ℝ) / (Fintype.card GGrp : ℝ) := by
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast hsum_compl
    have hsum_all_sub :
        ∑ c : UnlabeledGraph m n q, (1 - ((fib c).card : ℝ) / (Fintype.card GGrp : ℝ)) =
        (∑ π ∈ Finset.univ.erase (1 : GGrp), (fixedCount m n q π : ℝ)) / (Fintype.card GGrp : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      have h1 : (∑ _c : UnlabeledGraph m n q, (1 : ℝ)) =
          (Fintype.card (UnlabeledGraph m n q) : ℝ) := by simp
      have h2 : (∑ c : UnlabeledGraph m n q, ((fib c).card : ℝ)) = (Fintype.card α : ℝ) := by
        exact_mod_cast hsum_all
      rw [h1, h2]
      field_simp [ne_of_gt hG_pos]
      linarith [hburnside_split]
    linarith
  -- Rewrite LHS and RHS as fractions and divide by `|Q| ≥ |α| / |GGrp|`.
  have hWtilde_le : Wtilde.card ≤ Fintype.card (UnlabeledGraph m n q) := by
    simpa using Finset.card_le_univ Wtilde
  have hW_le : W.card ≤ Fintype.card α := by
    change W.card ≤ Fintype.card (LGraph m n q)
    exact Finset.card_le_univ W
  have hlhs : 1 - (unlabeledCount W : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) =
      ((Finset.univ \ Wtilde).card : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) := by
    rw [hWtilde_card]
    have hsc : (Finset.univ \ Wtilde).card = Fintype.card (UnlabeledGraph m n q) - Wtilde.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rw [hsc, Nat.cast_sub hWtilde_le]
    field_simp [ne_of_gt hQ_pos]
  have hrhs : (1 - (W.card : ℝ) / (Fintype.card α : ℝ)) +
      ∑ π ∈ Finset.univ.erase (1 : GGrp), (fixedCount m n q π : ℝ) / (Fintype.card α : ℝ) =
      (((Finset.univ \ W).card : ℝ) / (Fintype.card GGrp : ℝ) +
       (∑ π ∈ Finset.univ.erase (1 : GGrp), (fixedCount m n q π : ℝ)) / (Fintype.card GGrp : ℝ)) /
      ((Fintype.card α : ℝ) / (Fintype.card GGrp : ℝ)) := by
    rw [← Finset.sum_div]
    have hsc : (Finset.univ \ W).card = Fintype.card α - W.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rw [hsc, Nat.cast_sub hW_le]
    field_simp [ne_of_gt hα_pos, ne_of_gt hG_pos]
  rw [hlhs, hrhs]
  have hnum_nonneg : 0 ≤ ((Finset.univ \ W).card : ℝ) / (Fintype.card GGrp : ℝ) +
      (∑ π ∈ Finset.univ.erase (1 : GGrp), (fixedCount m n q π : ℝ)) / (Fintype.card GGrp : ℝ) :=
    add_nonneg
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hG_pos))
      (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hG_pos))
  calc ((Finset.univ \ Wtilde).card : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ)
      ≤ (((Finset.univ \ W).card : ℝ) / (Fintype.card GGrp : ℝ) +
          (∑ π ∈ Finset.univ.erase (1 : GGrp), (fixedCount m n q π : ℝ)) /
            (Fintype.card GGrp : ℝ)) /
        (Fintype.card (UnlabeledGraph m n q) : ℝ) :=
        div_le_div_of_nonneg_right hcompl_ineq (le_of_lt hQ_pos)
    _ ≤ (((Finset.univ \ W).card : ℝ) / (Fintype.card GGrp : ℝ) +
          (∑ π ∈ Finset.univ.erase (1 : GGrp), (fixedCount m n q π : ℝ)) /
            (Fintype.card GGrp : ℝ)) /
        ((Fintype.card α : ℝ) / (Fintype.card GGrp : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nonneg (div_pos hα_pos hG_pos) hQ_ge

-- ============================================================================
-- Section 3: Fixed-Point Formula `|Fix(π)| = (q + 1)^{c(π)}`
-- ============================================================================

private theorem fixed_slot_zpow {m : GraphModel} {n q : ℕ} {π : Equiv.Perm (Fin n)}
    {G : LGraph m n q} (hfix : π • G = G) (k : ℤ) (s : Slot m n) :
    G (slotAct (π ^ k) s) = G s := by
  have hstep_inv : ∀ t : Slot m n, G (slotAct π⁻¹ t) = G t := by
    intro t
    have h := congr_fun hfix t
    simpa [smul_eq_smulGraph, smulGraph] using h
  have hstep_pos : ∀ t : Slot m n, G (slotAct π t) = G t := by
    intro t
    have h := hstep_inv (slotAct π t)
    rw [← slotAct_mul, inv_mul_cancel, slotAct_one] at h
    exact h.symm
  induction k using Int.induction_on generalizing s with
  | zero =>
    rw [zpow_zero, slotAct_one]
  | succ i ih =>
    rw [zpow_add, zpow_one, slotAct_mul]
    rw [ih (slotAct π s), hstep_pos s]
  | pred i ih =>
    rw [zpow_sub, zpow_one, slotAct_mul]
    rw [ih (slotAct π⁻¹ s), hstep_inv s]

/-- Exact fixed-point count: `|Fix(π)| = (q + 1) ^ c(π)` via functions on `⟨π⟩`-orbits of slots. -/
theorem card_fixedBy_eq_pow_slotOrbitCount (m : GraphModel) (n q : ℕ)
    (π : Equiv.Perm (Fin n)) :
    fixedCount m n q π = (q + 1) ^ slotOrbitCount m n π := by
  classical
  let H := Subgroup.zpowers π
  let r := MulAction.orbitRel H (Slot m n)
  let Qs := Quotient r
  let e : {G : LGraph m n q // π • G = G} ≃ (Qs → Option (Fin q)) :=
    { toFun := fun ⟨G, hG⟩ =>
        Quotient.lift G (by
          intro s₁ s₂ hrel
          rcases hrel with ⟨⟨g, hg⟩, hgs⟩
          rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
          have hs : slotAct (π ^ k) s₂ = s₁ := hgs
          rw [← hs]
          exact fixed_slot_zpow hG k s₂)
      invFun := fun f =>
        ⟨fun s => f (Quotient.mk r s), by
          funext s
          change f (Quotient.mk r (slotAct π⁻¹ s)) = f (Quotient.mk r s)
          congr 1
          apply Quotient.sound
          refine ⟨⟨π⁻¹, Subgroup.inv_mem _ (Subgroup.mem_zpowers π)⟩, ?_⟩
          rfl⟩
      left_inv := fun ⟨G, _⟩ => by
        ext s
        rfl
      right_inv := fun f => by
        funext c
        refine Quotient.inductionOn c fun s => rfl }
  have hcard1 : fixedCount m n q π = Fintype.card {G : LGraph m n q // π • G = G} := by
    unfold fixedCount
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  rfl

-- ============================================================================
-- Section 4: Lemma 8 - Edge-Slot Orbit Deficit `M - c(π) ≥ s(n - 2)/4`
-- ============================================================================

theorem slotOrbitCount_le_card_slot (m : GraphModel) (n : ℕ) (π : Equiv.Perm (Fin n)) :
    slotOrbitCount m n π ≤ Fintype.card (Slot m n) := by
  classical
  let H := Subgroup.zpowers π
  let r := MulAction.orbitRel H (Slot m n)
  have hsurj : Function.Surjective (Quotient.mk r) := Quotient.mk_surjective
  unfold slotOrbitCount
  exact Fintype.card_le_of_surjective _ hsurj

/-- Number of moved slots is at most twice the orbit deficit `M - c(π)`. -/
private theorem moved_slots_le_two_mul_deficit (m : GraphModel) (n : ℕ)
    (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun s : Slot m n => slotAct π s ≠ s).card ≤
      2 * (Fintype.card (Slot m n) - slotOrbitCount m n π) := by
  classical
  let H := Subgroup.zpowers π
  let r := MulAction.orbitRel H (Slot m n)
  let Qs := Quotient r
  let mk : Slot m n → Qs := Quotient.mk r
  let fib : Qs → Finset (Slot m n) := fun o => Finset.univ.filter fun s => mk s = o
  let Smoved : Finset (Slot m n) := Finset.univ.filter fun s => slotAct π s ≠ s
  have hfib_pos : ∀ o : Qs, 1 ≤ (fib o).card := by
    intro o
    refine Finset.card_pos.mpr ⟨Quotient.out o, ?_⟩
    simp [fib, mk]
  have hsum_all : ∑ o : Qs, (fib o).card = Fintype.card (Slot m n) := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Slot m n))) (t := (Finset.univ : Finset Qs))
      (f := mk) (fun _ _ => Finset.mem_univ _)
    simpa [fib] using h.symm
  have hdeficit_eq : Fintype.card (Slot m n) - slotOrbitCount m n π =
      ∑ o : Qs, ((fib o).card - 1) := by
    have hadd : ∑ o : Qs, ((fib o).card - 1) + Fintype.card Qs = Fintype.card (Slot m n) := by
      rw [← hsum_all]
      have h1 : Fintype.card Qs = ∑ _o : Qs, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun o _ => ?_
      have := hfib_pos o
      omega
    have hsc : slotOrbitCount m n π = Fintype.card Qs := rfl
    omega
  have hsum_moved : Smoved.card = ∑ o : Qs, (Smoved.filter fun s => mk s = o).card := by
    exact Finset.card_eq_sum_card_fiberwise (s := Smoved) (t := (Finset.univ : Finset Qs))
      (f := mk) (fun _ _ => Finset.mem_univ _)
  rw [hdeficit_eq, hsum_moved, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  by_cases h1 : (fib o).card ≤ 1
  · -- Orbit of size 1: every element is fixed by `π`, so no element lies in `Smoved`.
    have hempty : (Smoved.filter fun s => mk s = o) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      simp only [Smoved, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hs_mem : s ∈ fib o := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩
      have hps_mem : slotAct π s ∈ fib o := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hs.2]
        apply Quotient.sound
        refine ⟨⟨π, Subgroup.mem_zpowers π⟩, rfl⟩
      have hpair_sub : ({s, slotAct π s} : Finset (Slot m n)) ⊆ fib o := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hs_mem
        · rw [Finset.mem_singleton.mp hx2]; exact hps_mem
      have hpair_card : ({s, slotAct π s} : Finset (Slot m n)).card = 2 :=
        Finset.card_pair hs.1.symm
      have h2le : 2 ≤ (fib o).card := hpair_card ▸ Finset.card_le_card hpair_sub
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have hsub : (Smoved.filter fun s => mk s = o) ⊆ fib o := by
      intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
    have hle : (Smoved.filter fun s => mk s = o).card ≤ (fib o).card :=
      Finset.card_le_card hsub
    omega

/-- Counting moved slots across all four graph models: `s * (n - 2) ≤ 2 * |S_moved(π)|`. -/
private theorem support_mul_le_two_mul_moved_slots (m : GraphModel) (n : ℕ) (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    π.support.card * (n - 2) ≤
      2 * (Finset.univ.filter fun s : Slot m n => slotAct π s ≠ s).card := by
  classical
  let Smoved : Finset (Slot m n) := Finset.univ.filter fun s => slotAct π s ≠ s
  cases m with
  | undirLoopless =>
    -- Ordered pairs `(u, w)` with `u ∈ π.support`, `w ≠ u`, `w ≠ π u` map at most 2-to-1 into `Smoved`.
    let P : Finset (Σ _u : Fin n, Fin n) :=
      π.support.sigma fun u => (Finset.univ.erase u).erase (π u)
    have hP_card : P.card = π.support.card * (n - 2) := by
      rw [Finset.card_sigma]
      have hinner : ∀ u ∈ π.support, ((Finset.univ.erase u).erase (π u)).card = n - 2 := by
        intro u hu
        have hpu : π u ≠ u := Equiv.Perm.mem_support.mp hu
        have hmem : π u ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨hpu, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    let φ : (Σ _u : Fin n, Fin n) → Sym2 (Fin n) := fun p => s(p.1, p.2)
    let SmovedS2 : Finset (Sym2 (Fin n)) := Smoved.image Subtype.val
    have hS2_card : SmovedS2.card = Smoved.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hmaps : ∀ p ∈ P, φ p ∈ SmovedS2 := by
      intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hu, hw⟩
      have hpu : π p.1 ≠ p.1 := Equiv.Perm.mem_support.mp hu
      have hw1 : p.2 ≠ π p.1 := (Finset.mem_erase.mp hw).1
      have hw2 : p.2 ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have hnd : ¬ (s(p.1, p.2)).IsDiag := by
        rw [Sym2.mk_isDiag_iff]
        exact hw2.symm
      refine Finset.mem_image.mpr ⟨⟨s(p.1, p.2), hnd⟩, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro heq
      have hval : (s(p.1, p.2)).map π = s(p.1, p.2) := congr_arg Subtype.val heq
      rw [Sym2.map_mk, Sym2.eq_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hpu h1
      · exact hw1 h1.symm
    have hfiber_le : ∀ e ∈ SmovedS2, (P.filter fun p => φ p = e).card ≤ 2 := by
      intro e _
      refine e.ind fun a b => ?_
      have hsub : (P.filter fun p => φ p = s(a, b)) ⊆ ({⟨a, b⟩, ⟨b, a⟩} : Finset (Σ _u : Fin n, Fin n)) := by
        intro p hp
        have heq : s(p.1, p.2) = s(a, b) := (Finset.mem_filter.mp hp).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_insert.mpr (Or.inl (Sigma.ext h1 (heq_of_eq h2)))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Sigma.ext h1 (heq_of_eq h2)))
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hP_le : P.card ≤ 2 * SmovedS2.card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ e ∈ SmovedS2, (P.filter fun p => φ p = e).card
          ≤ ∑ _e ∈ SmovedS2, 2 := Finset.sum_le_sum hfiber_le
        _ = 2 * SmovedS2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hP_card, ← hS2_card]
    exact hP_le
  | undirLooped =>
    let P : Finset (Σ _u : Fin n, Fin n) :=
      π.support.sigma fun u => (Finset.univ.erase u).erase (π u)
    have hP_card : P.card = π.support.card * (n - 2) := by
      rw [Finset.card_sigma]
      have hinner : ∀ u ∈ π.support, ((Finset.univ.erase u).erase (π u)).card = n - 2 := by
        intro u hu
        have hpu : π u ≠ u := Equiv.Perm.mem_support.mp hu
        have hmem : π u ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨hpu, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    let φ : (Σ _u : Fin n, Fin n) → Sym2 (Fin n) := fun p => s(p.1, p.2)
    have hmaps : ∀ p ∈ P, φ p ∈ Smoved := by
      intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hu, hw⟩
      have hpu : π p.1 ≠ p.1 := Equiv.Perm.mem_support.mp hu
      have hw1 : p.2 ≠ π p.1 := (Finset.mem_erase.mp hw).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro heq
      have hval : (s(p.1, p.2)).map π = s(p.1, p.2) := heq
      rw [Sym2.map_mk, Sym2.eq_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hpu h1
      · exact hw1 h1.symm
    have hfiber_le : ∀ e ∈ Smoved, (P.filter fun p => φ p = e).card ≤ 2 := by
      intro e _
      refine e.ind fun a b => ?_
      have hsub : (P.filter fun p => φ p = s(a, b)) ⊆ ({⟨a, b⟩, ⟨b, a⟩} : Finset (Σ _u : Fin n, Fin n)) := by
        intro p hp
        have heq : s(p.1, p.2) = s(a, b) := (Finset.mem_filter.mp hp).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_insert.mpr (Or.inl (Sigma.ext h1 (heq_of_eq h2)))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Sigma.ext h1 (heq_of_eq h2)))
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hP_le : P.card ≤ 2 * Smoved.card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ e ∈ Smoved, (P.filter fun p => φ p = e).card
          ≤ ∑ _e ∈ Smoved, 2 := Finset.sum_le_sum hfiber_le
        _ = 2 * Smoved.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hP_card]
    exact hP_le
  | dirLoopless =>
    let T : Finset (Σ _u : Fin n, Fin n) := π.support.sigma fun u => Finset.univ.erase u
    have hT_card : T.card = π.support.card * (n - 1) := by
      rw [Finset.card_sigma]
      have hinner : ∀ u ∈ π.support, (Finset.univ.erase u).card = n - 1 := by
        intro u _
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    let SmovedPair : Finset (Fin n × Fin n) := Smoved.image Subtype.val
    have hSP_card : SmovedPair.card = Smoved.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hT_le : T.card ≤ SmovedPair.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hu, hw⟩
        have hpu : π p.1 ≠ p.1 := Equiv.Perm.mem_support.mp hu
        have hne : p.1 ≠ p.2 := (Finset.mem_erase.mp hw).1.symm
        refine Finset.mem_image.mpr ⟨⟨(p.1, p.2), hne⟩, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro heq
        have h1 : π p.1 = p.1 := congr_arg (fun x : Slot .dirLoopless n => x.1.1) heq
        exact hpu h1
      · intro p₁ _ p₂ _ heq
        cases p₁; cases p₂
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext heq.1 (heq_of_eq heq.2)
    have hmul : π.support.card * (n - 2) ≤ π.support.card * (n - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    change π.support.card * (n - 2) ≤ 2 * Smoved.card
    omega
  | dirLooped =>
    let T : Finset (Σ _u : Fin n, Fin n) := π.support.sigma fun u => Finset.univ.erase u
    have hT_card : T.card = π.support.card * (n - 1) := by
      rw [Finset.card_sigma]
      have hinner : ∀ u ∈ π.support, (Finset.univ.erase u).card = n - 1 := by
        intro u _
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hT_le : T.card ≤ Smoved.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hu, _⟩
        have hpu : π p.1 ≠ p.1 := Equiv.Perm.mem_support.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro heq
        have h1 : π p.1 = p.1 := congr_arg Prod.fst heq
        exact hpu h1
      · intro p₁ _ p₂ _ heq
        cases p₁; cases p₂
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext heq.1 (heq_of_eq heq.2)
    have hmul : π.support.card * (n - 2) ≤ π.support.card * (n - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    change π.support.card * (n - 2) ≤ 2 * Smoved.card
    omega

/-- **Lemma 8 (Edge-Slot Orbit Deficit Bound):**
For every `n ≥ 2` and every non-identity `π ∈ S_n` moving `s` vertices,
`s(n - 2) / 4 ≤ M - c(π)` across all four graph models. -/
theorem lemma8_orbit_deficit (m : GraphModel) (n : ℕ) (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (_hπ : π ≠ 1) :
    ((π.support.card * (n - 2) : ℕ) : ℝ) / 4 ≤
      (Fintype.card (Slot m n) : ℝ) - (slotOrbitCount m n π : ℝ) := by
  have h1 := support_mul_le_two_mul_moved_slots m n hn π
  have h2 := moved_slots_le_two_mul_deficit m n π
  have hle_nat : π.support.card * (n - 2) ≤ 4 * (Fintype.card (Slot m n) - slotOrbitCount m n π) := by
    omega
  have hc_le : slotOrbitCount m n π ≤ Fintype.card (Slot m n) :=
    slotOrbitCount_le_card_slot m n π
  have hle_r : ((π.support.card * (n - 2) : ℕ) : ℝ) ≤
      4 * ((Fintype.card (Slot m n) - slotOrbitCount m n π : ℕ) : ℝ) := by
    exact_mod_cast hle_nat
  rw [Nat.cast_sub hc_le] at hle_r
  linarith

-- ============================================================================
-- Section 5: Proposition 2 - Explicit Asymmetry Bound (`n ≥ 16, q ≥ 2`)
-- ============================================================================

/-- Number of permutations of `Fin n` with exact support size `s` is at most `n ^ s`. -/
private theorem card_perm_support_eq_le (n s : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π.support.card = s).card ≤ n ^ s := by
  classical
  let P_s := Finset.univ.filter fun π : Equiv.Perm (Fin n) => π.support.card = s
  let sets := (Finset.univ : Finset (Fin n)).powersetCard s
  have hmaps : ∀ π ∈ P_s, π.support ∈ sets := by
    intro π hπ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hπ).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ A ∈ sets, (P_s.filter fun π => π.support = A).card ≤ s.factorial := by
    intro A hA
    have hA_card : A.card = s := (Finset.mem_powersetCard.mp hA).2
    let f : Equiv.Perm (Fin n) → Equiv.Perm {x : Fin n // x ∈ A} := fun π =>
      if h : ∀ x : Fin n, π x ∈ A ↔ x ∈ A then π.subtypePerm h else 1
    have hinj : Set.InjOn f (P_s.filter fun π => π.support = A) := by
      intro π₁ h₁ π₂ h₂ heq
      have hsup1 : π₁.support = A := (Finset.mem_filter.mp h₁).2
      have hsup2 : π₂.support = A := (Finset.mem_filter.mp h₂).2
      have hinv : ∀ π : Equiv.Perm (Fin n), π.support = A → ∀ x : Fin n, π x ∈ A ↔ x ∈ A := by
        intro π hsup x
        rw [← hsup, Equiv.Perm.mem_support, Equiv.Perm.mem_support]
        exact ⟨fun h hEq => h (congr_arg π hEq), fun h hEq => h (π.injective hEq)⟩
      have h1_inv := hinv π₁ hsup1
      have h2_inv := hinv π₂ hsup2
      simp only [f, dite_eq_left h1_inv, dite_eq_left h2_inv] at heq
      ext x
      by_cases hx : x ∈ A
      · have hsub := Equiv.Perm.congr_fun heq ⟨x, hx⟩
        have hval : π₁ x = π₂ x := by simpa using congr_arg Subtype.val hsub
        exact congr_arg Fin.val hval
      · have hx1 : x ∉ π₁.support := hsup1 ▸ hx
        have hx2 : x ∉ π₂.support := hsup2 ▸ hx
        rw [Equiv.Perm.notMem_support.mp hx1, Equiv.Perm.notMem_support.mp hx2]
    have hle : (P_s.filter fun π => π.support = A).card ≤
        (Finset.univ : Finset (Equiv.Perm {x : Fin n // x ∈ A})).card :=
      Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hA_card] at hle
    exact hle
  calc ∑ A ∈ sets, (P_s.filter fun π => π.support = A).card
      ≤ ∑ _A ∈ sets, s.factorial := Finset.sum_le_sum hfib
    _ = sets.card * s.factorial := by rw [Finset.sum_const, smul_eq_mul]
    _ = n.choose s * s.factorial := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = n.descFactorial s := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ n ^ s := Nat.descFactorial_le_pow n s

/-- Elementary exponential growth: `16 * n ^ 4 ≤ 3 ^ (n - 2)` for all `n ≥ 16`. -/
private theorem sixteen_mul_pow4_le_three_pow (n : ℕ) (hn : 16 ≤ n) :
    16 * n ^ 4 ≤ 3 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub, pow_succ]
    have hstep : (k + 1) ^ 4 ≤ 3 * k ^ 4 := by
      have hk16 : (16 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hk2 : 16 * (k : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
      have hk3 : 16 * (k : ℤ) ^ 2 ≤ (k : ℤ) ^ 3 := by nlinarith
      have hk4 : 16 * (k : ℤ) ^ 3 ≤ (k : ℤ) ^ 4 := by nlinarith
      have hz : ((k + 1 : ℤ)) ^ 4 ≤ 3 * (k : ℤ) ^ 4 := by nlinarith
      exact_mod_cast hz
    calc 16 * (k + 1) ^ 4 ≤ 16 * (3 * k ^ 4) := Nat.mul_le_mul_left 16 hstep
      _ = 16 * k ^ 4 * 3 := by ring
      _ ≤ 3 ^ (k - 2) * 3 := Nat.mul_le_mul_right 3 ih

/-- For `n ≥ 16` and `q ≥ 2`, `ρ_n := n * (q + 1)^{-(n - 2)/4} ≤ 1 / 2`. -/
private theorem rho_le_half (n q : ℕ) (hn : 16 ≤ n) (hq : 2 ≤ q) :
    (n : ℝ) * ((q + 1 : ℕ) : ℝ) ^ (-(((n - 2 : ℕ) : ℝ) / 4)) ≤ 1 / 2 := by
  let ρ : ℝ := (n : ℝ) * ((q + 1 : ℕ) : ℝ) ^ (-(((n - 2 : ℕ) : ℝ) / 4))
  have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ4 : ρ ^ 4 = (n : ℝ) ^ 4 / ((q + 1 : ℕ) : ℝ) ^ (n - 2) := by
    dsimp only [ρ]
    rw [mul_pow, ← Real.rpow_natCast (((q + 1 : ℕ) : ℝ) ^ _) 4,
      ← Real.rpow_mul (le_of_lt hq1_pos)]
    have hexp : -(((n - 2 : ℕ) : ℝ) / 4) * (4 : ℕ) = -((n - 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_neg (le_of_lt hq1_pos), Real.rpow_natCast, div_eq_mul_inv]
  have h3_le : (3 : ℝ) ^ (n - 2) ≤ ((q + 1 : ℕ) : ℝ) ^ (n - 2) := by
    have h3q : (3 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ q + 1)
    exact pow_le_pow_left₀ (by norm_num) h3q (n - 2)
  have h16 : (16 : ℝ) * (n : ℝ) ^ 4 ≤ (3 : ℝ) ^ (n - 2) := by
    exact_mod_cast sixteen_mul_pow4_le_three_pow n hn
  have hρ4_le : ρ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by
    rw [hρ4]
    have hden_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) ^ (n - 2) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hq_ineq : (16 : ℝ) * (n : ℝ) ^ 4 ≤ ((q + 1 : ℕ) : ℝ) ^ (n - 2) :=
      le_trans h16 h3_le
    linarith
  by_contra hgt
  push Not at hgt
  have hpow_lt : (1 / 2 : ℝ) ^ 4 < ρ ^ 4 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

/-- **Proposition 2 (Explicit Asymmetry Bound for Edge-Labeled Graphs):**
For every `q ≥ 2`, every `n ≥ 16`, and all four graph models,
`∑_{π ≠ 1} |Fix(π)| / |G_n| ≤ 2 n^2 (q + 1)^{-(n - 2)/2} = R_aut(n, q)`. -/
theorem prop2_asymmetry_bound (m : GraphModel) (n q : ℕ) (hn : 16 ≤ n) (hq : 2 ≤ q) :
    ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      (fixedCount m n q π : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ R_aut n q := by
  classical
  let q1 : ℝ := ((q + 1 : ℕ) : ℝ)
  have hq1_pos : 0 < q1 := by positivity
  have hq1_ge1 : (1 : ℝ) ≤ q1 := by
    dsimp only [q1]
    exact_mod_cast (by omega : 1 ≤ q + 1)
  let base : ℝ := q1 ^ (-(((n - 2 : ℕ) : ℝ) / 4))
  let ρ : ℝ := (n : ℝ) * base
  have hbase_nonneg : 0 ≤ base := by positivity
  have hρ_nonneg : 0 ≤ ρ := by positivity
  -- Individual term bound: `|Fix(π)| / |G_n| ≤ base ^ s`.
  have hterm : ∀ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      (fixedCount m n q π : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ base ^ π.support.card := by
    intro π hπ
    have hne : π ≠ 1 := (Finset.mem_erase.mp hπ).1
    rw [card_fixedBy_eq_pow_slotOrbitCount, card_LGraph]
    have hc_le : slotOrbitCount m n π ≤ Fintype.card (Slot m n) :=
      slotOrbitCount_le_card_slot m n π
    have hdiv : ((q + 1 : ℕ) : ℝ) ^ (slotOrbitCount m n π) /
        ((q + 1 : ℕ) : ℝ) ^ (Fintype.card (Slot m n)) =
        q1 ^ (-((Fintype.card (Slot m n) : ℝ) - (slotOrbitCount m n π : ℝ))) := by
      dsimp only [q1]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hq1_pos]
      congr 1; ring
    have hpow : base ^ π.support.card =
        q1 ^ (-(((π.support.card * (n - 2) : ℕ) : ℝ) / 4)) := by
      dsimp only [base]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq1_pos)]
      congr 1
      push_cast; ring
    have hdef := lemma8_orbit_deficit m n (by omega) π hne
    have hcast : (((q + 1) ^ slotOrbitCount m n π : ℕ) : ℝ) /
        (((q + 1) ^ Fintype.card (Slot m n) : ℕ) : ℝ) =
        ((q + 1 : ℕ) : ℝ) ^ slotOrbitCount m n π /
        ((q + 1 : ℕ) : ℝ) ^ Fintype.card (Slot m n) := by
      push_cast; rfl
    rw [hcast, hdiv, hpow]
    exact Real.rpow_le_rpow_of_exponent_le hq1_ge1 (by linarith)
  -- Group `π ≠ 1` by support cardinality `s ∈ {2, ..., n}`.
  have hmaps : ∀ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      π.support.card ∈ Finset.Icc 2 n := by
    intro π hπ
    have hne : π ≠ 1 := (Finset.mem_erase.mp hπ).1
    refine Finset.mem_Icc.mpr ⟨Equiv.Perm.two_le_card_support_of_ne_one hne, ?_⟩
    simpa using Finset.card_le_univ π.support
  have hsum_group :
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        (fixedCount m n q π : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤
      ∑ s ∈ Finset.Icc 2 n, ρ ^ s := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun s hs => ?_
    calc ∑ π ∈ (Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter (fun π => π.support.card = s),
            (fixedCount m n q π : ℝ) / (Fintype.card (LGraph m n q) : ℝ)
        ≤ ∑ _π ∈ (Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter (fun π => π.support.card = s),
            base ^ s := by
          refine Finset.sum_le_sum fun π hπ => ?_
          have hmem := (Finset.mem_filter.mp hπ).1
          have hcard := (Finset.mem_filter.mp hπ).2
          rw [← hcard]
          exact hterm π hmem
      _ = (((Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter
            (fun π => π.support.card = s)).card : ℝ) * base ^ s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ s * base ^ s := by
          have hsub : (Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter
                (fun π => π.support.card = s) ⊆
              Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π.support.card = s) :=
            Finset.filter_subset_filter _ (Finset.erase_subset _ _)
          have hcard_le : ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter
              (fun π => π.support.card = s)).card ≤ n ^ s :=
            le_trans (Finset.card_le_card hsub) (card_perm_support_eq_le n s)
          have hcard_r : (((Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter
              (fun π => π.support.card = s)).card : ℝ) ≤ (n : ℝ) ^ s := by
            exact_mod_cast hcard_le
          exact mul_le_mul_of_nonneg_right hcard_r (pow_nonneg hbase_nonneg s)
      _ = ρ ^ s := by rw [← mul_pow]
  -- Bound the geometric sum `∑_{s=2}^n ρ^s ≤ 2 ρ^2 = R_aut n q`.
  have hρ_half : ρ ≤ 1 / 2 := rho_le_half n q hn hq
  have hgeom : ∑ s ∈ Finset.Icc 2 n, ρ ^ s ≤ 2 * ρ ^ 2 := by
    have hshift : ∑ s ∈ Finset.Icc 2 n, ρ ^ s = ∑ k ∈ Finset.range (n - 1), ρ ^ 2 * ρ ^ k := by
      refine Finset.sum_bij (fun s _ => s - 2) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_Icc] at hs
        rw [Finset.mem_range]; omega
      · intro s₁ h₁ s₂ h₂ heq
        rw [Finset.mem_Icc] at h₁ h₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs
        rw [Finset.mem_Icc] at hs
        rw [← pow_add]
        congr 1; omega
    rw [hshift, ← Finset.mul_sum]
    have h1sub : (1 / 2 : ℝ) ≤ 1 - ρ := by linarith
    have h1sub_pos : 0 < 1 - ρ := by linarith
    have hsum_le : ∑ k ∈ Finset.range (n - 1), ρ ^ k ≤ 2 := by
      have hmul := geom_sum_mul_neg ρ (n - 1)
      have hpow_nonneg : 0 ≤ ρ ^ (n - 1) := pow_nonneg hρ_nonneg _
      have hle1 : (∑ k ∈ Finset.range (n - 1), ρ ^ k) * (1 - ρ) ≤ 1 := by
        rw [hmul]; linarith
      have hdiv : ∑ k ∈ Finset.range (n - 1), ρ ^ k ≤ 1 / (1 - ρ) :=
        (le_div_iff₀ h1sub_pos).mpr hle1
      have hinv : 1 / (1 - ρ) ≤ 2 := by
        rw [div_le_iff₀ h1sub_pos]
        linarith
      exact le_trans hdiv hinv
    calc ρ ^ 2 * ∑ k ∈ Finset.range (n - 1), ρ ^ k
        ≤ ρ ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg ρ)
      _ = 2 * ρ ^ 2 := by ring
  have h2ρ2 : 2 * ρ ^ 2 = R_aut n q := by
    unfold R_aut
    simp only [Nat.cast_ofNat]
    dsimp only [ρ, base, q1]
    rw [mul_pow, ← Real.rpow_natCast (((q + 1 : ℕ) : ℝ) ^ _) 2,
      ← Real.rpow_mul (le_of_lt hq1_pos)]
    have hexp : -(((n - 2 : ℕ) : ℝ) / 4) * (2 : ℕ) = -(((n - 2 : ℕ) : ℝ) / 2) := by
      push_cast; ring
    rw [hexp]
    ring
  exact le_trans hsum_group (h2ρ2 ▸ hgeom)

-- ============================================================================
-- Section 6: Asymptotic Decay of `B_lab(n, q)` and `R_aut(n, q)`
-- ============================================================================

/-- Elementary polynomial-vs-exponential decay: `n^k * exp(-c * n) → 0` for `c > 0`. -/
private theorem tendsto_pow_mul_exp_neg_mul_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-c * (n : ℝ)))
      Filter.atTop (nhds 0) := by
  let C : ℝ := ((k + 1).factorial : ℝ) / c ^ (k + 1)
  have htop : Filter.Tendsto (fun n : ℕ => C / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  refine squeeze_zero' ?_ ?_ htop
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcn_nonneg : 0 ≤ c * (n : ℝ) := by positivity
    have hexp_ge : (c * (n : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (c * (n : ℝ)) :=
      Real.pow_div_factorial_le_exp (c * (n : ℝ)) hcn_nonneg (k + 1)
    have hexp_pos : 0 < Real.exp (c * (n : ℝ)) := Real.exp_pos _
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
    have hcn_pos : 0 < (c * (n : ℝ)) ^ (k + 1) := by positivity
    have hinv_le : Real.exp (-c * (n : ℝ)) ≤
        ((k + 1).factorial : ℝ) / (c * (n : ℝ)) ^ (k + 1) := by
      have hneg : -c * (n : ℝ) = -(c * (n : ℝ)) := by ring
      rw [hneg, Real.exp_neg, ← one_div]
      rw [div_le_div_iff₀ hexp_pos hcn_pos]
      have := (div_le_iff₀ hfac_pos).mp hexp_ge
      linarith
    calc (n : ℝ) ^ k * Real.exp (-c * (n : ℝ))
        ≤ (n : ℝ) ^ k * (((k + 1).factorial : ℝ) / (c * (n : ℝ)) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = C / (n : ℝ) := by
          dsimp only [C]
          rw [mul_pow, pow_succ (n : ℝ) k]
          field_simp [ne_of_gt hn_pos, ne_of_gt hc]

private theorem tendsto_B_lab_zero (q : ℕ) (hq : 2 ≤ q) :
    Filter.Tendsto (fun n : ℕ => B_lab n q) Filter.atTop (nhds 0) := by
  let p : ℝ := p_val q
  have hp_pos : 0 < p := by
    dsimp only [p, p_val]
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  -- Term 1: `C(n, 2) * exp(-p^4 * (n - 2) / 2) → 0`.
  have ht1 : Filter.Tendsto
      (fun n : ℕ => (n.choose 2 : ℝ) * Real.exp (-p ^ 4 * ((n - 2 : ℕ) : ℝ) / 2))
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto
        (fun n : ℕ => Real.exp (p ^ 4) * ((n : ℝ) ^ 2 * Real.exp (-(p ^ 4 / 2) * (n : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_mul_exp_neg_mul_zero 2 (c := p ^ 4 / 2) (by positivity)).const_mul
        (Real.exp (p ^ 4))
    refine squeeze_zero' ?_ ?_ hdom
    · exact Filter.Eventually.of_forall fun n => by positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hch : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnat : n.choose 2 ≤ n ^ 2 := by
          rw [Nat.choose_two_right]
          exact le_trans (Nat.div_le_self _ _) (by
            rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1))
        exact_mod_cast hnat
      have hexp_eq : Real.exp (-p ^ 4 * ((n - 2 : ℕ) : ℝ) / 2) =
          Real.exp (p ^ 4) * Real.exp (-(p ^ 4 / 2) * (n : ℝ)) := by
        rw [← Real.exp_add, Nat.cast_sub hn]
        congr 1; push_cast; ring
      rw [hexp_eq]
      have h1 : (n.choose 2 : ℝ) * (Real.exp (p ^ 4) * Real.exp (-(p ^ 4 / 2) * (n : ℝ))) ≤
          (n : ℝ) ^ 2 * (Real.exp (p ^ 4) * Real.exp (-(p ^ 4 / 2) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
      linarith
  -- Term 2: `n * exp(-p^2 * (n - 1) / 2) → 0`.
  have ht2 : Filter.Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-p ^ 2 * ((n - 1 : ℕ) : ℝ) / 2))
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto
        (fun n : ℕ => Real.exp (p ^ 2 / 2) * ((n : ℝ) ^ 1 * Real.exp (-(p ^ 2 / 2) * (n : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_mul_exp_neg_mul_zero 1 (c := p ^ 2 / 2) (by positivity)).const_mul
        (Real.exp (p ^ 2 / 2))
    refine squeeze_zero' ?_ ?_ hdom
    · exact Filter.Eventually.of_forall fun n => by positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hexp_eq : Real.exp (-p ^ 2 * ((n - 1 : ℕ) : ℝ) / 2) =
          Real.exp (p ^ 2 / 2) * Real.exp (-(p ^ 2 / 2) * (n : ℝ)) := by
        rw [← Real.exp_add, Nat.cast_sub hn]
        congr 1; push_cast; ring
      rw [hexp_eq, pow_one]
      linarith
  -- Term 3: `2 * q * exp(-n(n - 1) / (64 (q + 1)^2)) → 0`.
  have ht3 : Filter.Tendsto
      (fun n : ℕ => 2 * (q : ℝ) * Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)))
      Filter.atTop (nhds 0) := by
    let c3 : ℝ := 1 / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)
    have hc3 : 0 < c3 := by positivity
    have hdom : Filter.Tendsto
        (fun n : ℕ => (2 * (q : ℝ)) * ((n : ℝ) ^ 0 * Real.exp (-c3 * (n : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_mul_exp_neg_mul_zero 0 hc3).const_mul (2 * (q : ℝ))
    refine squeeze_zero' ?_ ?_ hdom
    · exact Filter.Eventually.of_forall fun n => by positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hmul_ge : n ≤ n * (n - 1) := by
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
      have hmul_r : (n : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hmul_ge
      have hden_pos : (0 : ℝ) < 64 * ((q + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hexp_le : -((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2) ≤ -c3 * (n : ℝ) := by
        have h1 : (n : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2) ≤
            ((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hmul_r (le_of_lt hden_pos)
        have h2 : -c3 * (n : ℝ) = -(n : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2) := by
          dsimp only [c3]; ring
        have h3 : -((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2) =
            -(((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by ring
        have h4 : -(n : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2) =
            -((n : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by ring
        linarith
      rw [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  have hsum : Filter.Tendsto
      (fun n : ℕ =>
        ((n.choose 2 : ℝ) * Real.exp (-p ^ 4 * ((n - 2 : ℕ) : ℝ) / 2) +
         (n : ℝ) * Real.exp (-p ^ 2 * ((n - 1 : ℕ) : ℝ) / 2)) +
        2 * (q : ℝ) * Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)))
      Filter.atTop (nhds 0) := by
    simpa using (ht1.add ht2).add ht3
  refine hsum.congr fun n => ?_
  unfold B_lab
  dsimp only [p]
  have h1 : -p_val q ^ 4 * ((n - 2 : ℕ) : ℝ) / 2 = -(1 / 2) * p_val q ^ 4 * ((n - 2 : ℕ) : ℝ) := by
    ring
  have h2 : -p_val q ^ 2 * ((n - 1 : ℕ) : ℝ) / 2 = -(1 / 2) * p_val q ^ 2 * ((n - 1 : ℕ) : ℝ) := by
    ring
  have h3 : -((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2) =
      -((n : ℝ) * ((n - 1 : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by
    push_cast; ring
  rw [h1, h2, h3]

private theorem tendsto_R_aut_zero (q : ℕ) (hq : 2 ≤ q) :
    Filter.Tendsto (fun n : ℕ => R_aut n q) Filter.atTop (nhds 0) := by
  let q1 : ℝ := ((q + 1 : ℕ) : ℝ)
  have hq1_gt1 : 1 < q1 := by
    dsimp only [q1]
    exact_mod_cast (by omega : 1 < q + 1)
  have hq1_pos : 0 < q1 := by linarith
  have hlog_pos : 0 < Real.log q1 := Real.log_pos hq1_gt1
  let c : ℝ := Real.log q1 / 2
  have hc : 0 < c := by positivity
  have hdom : Filter.Tendsto
      (fun n : ℕ => (2 * q1) * ((n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_mul_zero 2 hc).const_mul (2 * q1)
  refine squeeze_zero' ?_ ?_ hdom
  · exact Filter.Eventually.of_forall fun n => R_aut_nonneg n q
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    unfold R_aut
    have hrpow : q1 ^ (-(((n - 2 : ℕ) : ℝ) / 2)) =
        q1 * Real.exp (-c * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hq1_pos, Nat.cast_sub hn]
      have h1 : q1 = Real.exp (Real.log q1) := (Real.exp_log hq1_pos).symm
      conv_rhs => rw [h1, ← Real.exp_add]
      congr 1
      dsimp only [c]
      push_cast; ring
    change 2 * (n : ℝ) ^ 2 * q1 ^ (-(((n - 2 : ℕ) : ℝ) / 2)) ≤
      (2 * q1) * ((n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ)))
    rw [hrpow]
    linarith

-- ============================================================================
-- Section 7: Theorem 2 (All 8 Models) & Corollary 1 (Pointwise Deviation)
-- ============================================================================

/-- **Theorem 2 (Quantitative Resolution of Conjecture 4.15 across All 8 Models):**
For every graph model `m ∈ {undirLoopless, undirLooped, dirLoopless, dirLooped}` and
every alphabet size `q ≥ 2`:
1. For all `n ≥ 74`, `1 - |U_n| / |G_n| ≤ B_lab(n, q)` (labeled).
2. For all `n ≥ 74`, `1 - |U_n / S_n| / |G̃_n| ≤ B_lab(n, q) + R_aut(n, q)` (unlabeled).
3. `|U_n| / |G_n| → 1` as `n → ∞` (labeled).
4. `|U_n / S_n| / |G̃_n| → 1` as `n → ∞` (unlabeled). -/
theorem theorem2_quantitative_conjecture415 (m : GraphModel) (q : ℕ) (hq : 2 ≤ q) :
    (∀ n ≥ 74, 1 - (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q) ∧
    (∀ n ≥ 74, 1 - (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤
      B_lab n q + R_aut n q) ∧
    Filter.Tendsto (fun n => (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  have hlab : ∀ n ≥ 74,
      1 - (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q := by
    intro n hn
    have h := labeled_quantitative_bound m n q hn hq
    exact le_trans h.1 h.2
  have hunlab : ∀ n ≥ 74,
      1 - (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤
        B_lab n q + R_aut n q := by
    intro n hn
    let Wpt : Finset (LGraph m n q) := Finset.univ.filter fun G => inUnPt G
    let Wun : Finset (LGraph m n q) := Finset.univ.filter fun G => inUn G
    have hWpt_inv : ∀ π : Equiv.Perm (Fin n), ∀ G, G ∈ Wpt → π • G ∈ Wpt := by
      intro π G hG
      simp only [Wpt, Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
      exact (inUnPt_smul π G).mpr hG
    have hpt_sub : Wpt ⊆ Wun := by
      intro G hG
      simp only [Wpt, Wun, Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
      exact inUn_of_inUnPt (by omega) hG
    have hpt_le_un : unlabeledCount Wpt ≤ unlabeledUnCard m n q := by
      unfold unlabeledUnCard unlabeledCount
      exact Finset.card_le_card (Finset.image_subset_image hpt_sub)
    have hQ_pos : (0 : ℝ) < (Fintype.card (UnlabeledGraph m n q) : ℝ) := by
      have hne : Nonempty (UnlabeledGraph m n q) :=
        ⟨Quotient.mk _ (fun _ => none)⟩
      exact_mod_cast Fintype.card_pos
    have hstep1 : 1 - (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤
        1 - (unlabeledCount Wpt : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) := by
      have hle : (unlabeledCount Wpt : ℝ) ≤ (unlabeledUnCard m n q : ℝ) := by
        exact_mod_cast hpt_le_un
      have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hQ_pos)
      linarith
    have hburn := lemma7_burnside_transfer m n q Wpt hWpt_inv
    have hlab_pt : 1 - (Wpt.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q := by
      have hcard : Wpt.card = labeledUnPtCard m n q := by
        unfold labeledUnPtCard
        convert rfl
      rw [hcard]
      exact (labeled_quantitative_bound m n q hn hq).2
    have hasym := prop2_asymmetry_bound m n q (by omega) hq
    linarith
  have hlab_lim : Filter.Tendsto
      (fun n => (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ))
      Filter.atTop (nhds 1) := by
    have hlow : Filter.Tendsto (fun n => 1 - B_lab n q) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_B_lab_zero q hq)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 74] with n hn
      linarith [hlab n hn]
    · refine Filter.Eventually.of_forall fun n => ?_
      have hle : labeledUnCard m n q ≤ Fintype.card (LGraph m n q) := by
        unfold labeledUnCard
        simpa using Finset.card_le_univ (Finset.univ.filter fun G : LGraph m n q => inUn G)
      have hpos : (0 : ℝ) < (Fintype.card (LGraph m n q) : ℝ) := by
        rw [card_LGraph]; positivity
      exact (div_le_one hpos).mpr (by exact_mod_cast hle)
  have hunlab_lim : Filter.Tendsto
      (fun n => (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ))
      Filter.atTop (nhds 1) := by
    have hlow : Filter.Tendsto (fun n => 1 - (B_lab n q + R_aut n q)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_B_lab_zero q hq).add (tendsto_R_aut_zero q hq))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 74] with n hn
      linarith [hunlab n hn]
    · refine Filter.Eventually.of_forall fun n => ?_
      have hle : unlabeledUnCard m n q ≤ Fintype.card (UnlabeledGraph m n q) := by
        unfold unlabeledUnCard unlabeledCount
        simpa using Finset.card_le_univ
          ((Finset.univ.filter fun G : LGraph m n q => inUn G).image
            (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (LGraph m n q))))
      have hpos : (0 : ℝ) < (Fintype.card (UnlabeledGraph m n q) : ℝ) := by
        have hne : Nonempty (UnlabeledGraph m n q) := ⟨Quotient.mk _ (fun _ => none)⟩
        exact_mod_cast Fintype.card_pos
      exact (div_le_one hpos).mpr (by exact_mod_cast hle)
  exact ⟨hlab, hunlab, hlab_lim, hunlab_lim⟩

/-- **Corollary 1 (Pointwise Decrease of the Distinguishability Deviation):**
For every graph `G ∈ U_n^pt` and every vertex `d ∈ Fin n`,
`Δ(D_d(G)) < Δ(G)`. -/
theorem cor1_pointwise_deviation_decrease {m : GraphModel} {n q : ℕ}
    (G : LGraph m n q) (hpt : inUnPt G) (d : Fin n) :
    distDev (dupVertex G d) < distDev G := by
  unfold distDev
  have hD : (Dnum (dupVertex G d) : ℝ) ≤ (Dnum G : ℝ) := by
    exact_mod_cast cor4_12_dupVertex_Dnum_le G d
  have hE1 : (n : ℝ) < expectedD (dupVertex G d) := (hpt d).1
  have hE2 : expectedD G ≤ (n : ℝ) := (hpt d).2
  linarith

end CrawfordKahrlGedeon
