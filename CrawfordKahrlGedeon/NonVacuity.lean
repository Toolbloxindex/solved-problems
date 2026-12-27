module

public import CrawfordKahrlGedeon.Basic
public import CrawfordKahrlGedeon.DisjointnessAndAlteration
public import CrawfordKahrlGedeon.Concentration
public import CrawfordKahrlGedeon.Counterexamples
public import CrawfordKahrlGedeon.BurnsideAsymmetry

@[expose] public section

/-!
# Concrete Non-Vacuity Controls and Combined Headline Theorem

This file certifies four concrete non-vacuity controls against the primary source
(Crawford-Kahrl, Nerem, Cummins, and Gedeon, *J. Theor. Biol.* 541, 2022, 111092,
`arXiv:2107.12352v1`) and our quantitative resolution, and packages the combined headline theorem:

1. **Control 1 (CKNCG 2022, Figure 1):** Verbatim 3-vertex directed looped signed graph with
   `D(G) = 2`, vertex-1 duplication having `8` edges, indistinguishable duplicated pair `{1, 3}`,
   and `D(D_1(G)) = 2`.
2. **Control 2 (Small-order exact censuses, Table 1):** Exact labeled counts
   `labeledUnCard .undirLoopless 2 2 = 0` (out of `3` graphs) and
   `labeledUnCard .undirLoopless 3 2 = 12` (out of `27` graphs).
3. **Control 3 (Sharp integer threshold `n = 74, q = 2`):** Exact verification that
   `c0_val 74 2 = 16`, `75.choose 2 * (3 / 5)^16 < 1`, and `74.choose 2 * (3 / 5)^15 > 1`.
4. **Control 4 (Explicit balanced bipartite collapse at `r = 6`, Table 2):** Concrete certification
   that `expectedD (dupVertex (bipCollapseG 6) (bipHub 6)) < expectedD (bipCollapseG 6)`.
5. **Combined Headline Theorem (`crawford_kahrl_gedeon_conjecture_4_15`):** Packages CKNCG
   Corollary 4.12, Theorem 1(a)-(c), Theorem 2 across all 8 models (4 labeled + 4 unlabeled),
   and Corollary 1.
-/

namespace CrawfordKahrlGedeon

open scoped BigOperators

/-! ### Control 1: Verbatim CKNCG (2022) Figure 1 Witness -/

/-- Exact signed graph from Figure 1 of Crawford-Kahrl, Nerem, Cummins, and Gedeon (2022)
(`arXiv:2107.12352v1`): directed looped graph on `Fin 3` (`0,1,2` corresponding to `1,2,3`),
labels `-1 ↦ 0, +1 ↦ 1`, edges `(0,2) ↦ 0`, `(2,0) ↦ 1`, `(1,0) ↦ 0`, `(1,1) ↦ 1`. -/
def fig1Graph : LGraph .dirLooped 3 2 := fun e =>
  if (e.1.val = 0 ∧ e.2.val = 2) ∨ (e.1.val = 1 ∧ e.2.val = 0) then some ⟨0, Nat.zero_lt_two⟩
  else if (e.1.val = 2 ∧ e.2.val = 0) ∨ (e.1.val = 1 ∧ e.2.val = 1) then some ⟨1, Nat.one_lt_two⟩
  else none

/-- **Control 1 (CKNCG 2022 Figure 1):** Reproduces Figure 1 verbatim:
`(0,1)` and `(1,2)` are distinguishable, `(0,2)` is not, `D(G) = 2`; duplicating vertex `1`
(vertex `2` in 1-indexed notation) yields `8` edges, leaves `{1, 3}` indistinguishable, and
keeps `D(D_1(G)) = 2`. -/
theorem control1_fig1_ckncg :
    Distinguishable fig1Graph 0 1 ∧
    Distinguishable fig1Graph 1 2 ∧
    ¬ Distinguishable fig1Graph 0 2 ∧
    Dnum fig1Graph = 2 ∧
    (edgeSet (dupVertex fig1Graph 1)).card = 8 ∧
    ¬ Distinguishable (dupVertex fig1Graph 1) 1 3 ∧
    Dnum (dupVertex fig1Graph 1) = 2 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_⟩
  · rw [Dnum_eq_dnumMask]; decide
  · exact not_distinguishable_dup_pair fig1Graph 1
  · rw [Dnum_eq_dnumMask]; decide

/-! ### Control 2: Small-Order Exact Censuses (`n = 2` and `n = 3`, Table 1) -/

/-- Monochromatic (including empty) graphs have `expectedD G = 1`. -/
theorem expectedD_eq_one_of_monochromatic {m : GraphModel} {n q : ℕ} (hn : 1 ≤ n)
    (G : LGraph m n q) (a : Fin q) (hmono : ∀ e ∈ edgeSet G, G e = some a) :
    expectedD G = 1 := by
  classical
  unfold expectedD
  by_cases hne : (edgeSet G).Nonempty
  · rw [ite_eq_left hne]
    have hEpos : 0 < (edgeSet G).card := Finset.card_pos.mpr hne
    have hEa : labelCount G a = (edgeSet G).card := by
      unfold labelCount
      have hsub : (Finset.univ.filter fun e : Slot m n => G e = some a) = edgeSet G := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeSet]
        constructor
        · intro h; simp [h]
        · intro h; exact hmono e (mem_edgeSet.mpr h)
      rw [hsub]
    have hpa : empDist G a = 1 := by
      unfold empDist; rw [hEa]
      have hne0 : ((edgeSet G).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hEpos)
      exact div_self hne0
    have hpb : ∀ b : Fin q, b ≠ a → empDist G b = 0 := by
      intro b hba
      have hzero : labelCount G b = 0 := by
        unfold labelCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ he
        have hm : G e = some a := hmono e (mem_edgeSet.mpr (by simp [he]))
        exact hba (Option.some.inj (he.symm.trans hm))
      unfold empDist; rw [hzero]; simp
    let c0 : {e : Slot m n // e ∈ edgeSet G} → Fin q := fun _ => a
    rw [Finset.sum_eq_single c0]
    · have hprob1 : relabelProb G c0 = 1 := by
        unfold relabelProb
        exact Finset.prod_eq_one fun _ _ => hpa
      rw [hprob1, one_mul, Dnum_relabelGraph_const hn G a]
      norm_num
    · intro lr _ hlr
      have hex : ∃ e : {e : Slot m n // e ∈ edgeSet G}, lr e ≠ a := by
        by_contra hall; push Not at hall; exact hlr (funext hall)
      rcases hex with ⟨e0, he0⟩
      have hprob0 : relabelProb G lr = 0 := by
        unfold relabelProb
        exact Finset.prod_eq_zero (Finset.mem_univ e0) (hpb (lr e0) he0)
      rw [hprob0, zero_mul]
    · intro h; exact (h (Finset.mem_univ c0)).elim
  · rw [ite_eq_right hne]

/-- Every edge of `dupVertex G d` inherits its label from some edge of `G`. -/
private theorem dupVertex_monochromatic {m : GraphModel} {n q : ℕ}
    (G : LGraph m n q) (d : Fin n) (a : Fin q) (hmono : ∀ e ∈ edgeSet G, G e = some a) :
    ∀ e ∈ edgeSet (dupVertex G d), dupVertex G d e = some a := by
  intro e he
  have his : (dupVertex G d e).isSome = true := mem_edgeSet.mp he
  cases m with
  | undirLoopless =>
    dsimp only [dupVertex] at his ⊢
    by_cases hd : (e.1.map (collapseVert d)).IsDiag
    · rw [dite_eq_left hd] at his; simp at his
    · rw [dite_eq_right hd] at his ⊢
      exact hmono ⟨e.1.map (collapseVert d), hd⟩ (mem_edgeSet.mpr his)
  | undirLooped =>
    exact hmono (e.map (collapseVert d)) (mem_edgeSet.mpr his)
  | dirLoopless =>
    dsimp only [dupVertex] at his ⊢
    by_cases hd : collapseVert d e.1.1 = collapseVert d e.1.2
    · rw [dite_eq_left hd] at his; simp at his
    · rw [dite_eq_right hd] at his ⊢
      exact hmono ⟨(collapseVert d e.1.1, collapseVert d e.1.2), hd⟩ (mem_edgeSet.mpr his)
  | dirLooped =>
    exact hmono (collapseVert d e.1, collapseVert d e.2) (mem_edgeSet.mpr his)

/-- No monochromatic (or empty) graph on `n ≥ 1` vertices belongs to `U_n`. -/
private theorem not_inUn_of_monochromatic {m : GraphModel} {n q : ℕ} (hn : 1 ≤ n)
    (G : LGraph m n q) (a : Fin q) (hmono : ∀ e ∈ edgeSet G, G e = some a) :
    ¬ inUn G := by
  intro hU
  unfold inUn at hU
  have h1 := expectedD_eq_one_of_monochromatic hn G a hmono
  have h2 : ∀ d : Fin n, expectedD (dupVertex G d) = 1 := fun d =>
    expectedD_eq_one_of_monochromatic (by omega) (dupVertex G d) a
      (dupVertex_monochromatic G d a hmono)
  simp_rw [h2, h1] at hU
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hn0] at hU

/-- Label-flip involution on binary (`q = 2`) labeled graphs swapping `0 ↔ 1`. -/
def swapBit (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

theorem swapBit_swapBit (a : Fin 2) : swapBit (swapBit a) = a := by
  fin_cases a <;> rfl

def swapBitEquiv : Fin 2 ≃ Fin 2 where
  toFun := swapBit
  invFun := swapBit
  left_inv := swapBit_swapBit
  right_inv := swapBit_swapBit

def flipLabel {m : GraphModel} {n : ℕ} (G : LGraph m n 2) : LGraph m n 2 :=
  fun e => (G e).map swapBit

private theorem edgeSet_flipLabel {m : GraphModel} {n : ℕ} (G : LGraph m n 2) :
    edgeSet (flipLabel G) = edgeSet G := by
  ext e; simp [mem_edgeSet, flipLabel]

private theorem distinguishable_flipLabel_iff {m : GraphModel} {n : ℕ}
    (G : LGraph m n 2) (u v : Fin n) :
    Distinguishable (flipLabel G) u v ↔ Distinguishable G u v := by
  have hmap : ∀ (o : Option (Fin 2)) (a : Fin 2),
      o.map swapBit = some a ↔ o = some (swapBit a) := by
    intro o a
    cases o with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => by rw [← h, swapBit_swapBit], fun h => by rw [h, swapBit_swapBit]⟩
  have hne_swap : ∀ a b : Fin 2, swapBit a ≠ swapBit b ↔ a ≠ b :=
    fun a b => swapBitEquiv.injective.ne_iff
  cases m with
  | undirLoopless =>
    simp only [Distinguishable, flipLabel, hmap]
    constructor
    · rintro ⟨huv, k, huk, hvk, a, b, ha, hb, hab⟩
      exact ⟨huv, k, huk, hvk, swapBit a, swapBit b, ha, hb, (hne_swap a b).mpr hab⟩
    · rintro ⟨huv, k, huk, hvk, a, b, ha, hb, hab⟩
      refine ⟨huv, k, huk, hvk, swapBit a, swapBit b, ?_, ?_, (hne_swap a b).mpr hab⟩
      · rwa [swapBit_swapBit]
      · rwa [swapBit_swapBit]
  | undirLooped =>
    simp only [Distinguishable, flipLabel, hmap]
    constructor
    · rintro ⟨huv, k, a, b, ha, hb, hab⟩
      exact ⟨huv, k, swapBit a, swapBit b, ha, hb, (hne_swap a b).mpr hab⟩
    · rintro ⟨huv, k, a, b, ha, hb, hab⟩
      refine ⟨huv, k, swapBit a, swapBit b, ?_, ?_, (hne_swap a b).mpr hab⟩
      · rwa [swapBit_swapBit]
      · rwa [swapBit_swapBit]
  | dirLoopless =>
    simp only [Distinguishable, flipLabel, hmap]
    constructor
    · rintro ⟨huv, ⟨k, huk, hvk, a, b, ha, hb, hab⟩ | ⟨k, hku, hkv, a, b, ha, hb, hab⟩⟩
      · exact ⟨huv, Or.inl ⟨k, huk, hvk, swapBit a, swapBit b, ha, hb, (hne_swap a b).mpr hab⟩⟩
      · exact ⟨huv, Or.inr ⟨k, hku, hkv, swapBit a, swapBit b, ha, hb, (hne_swap a b).mpr hab⟩⟩
    · rintro ⟨huv, ⟨k, huk, hvk, a, b, ha, hb, hab⟩ | ⟨k, hku, hkv, a, b, ha, hb, hab⟩⟩
      · refine ⟨huv, Or.inl ⟨k, huk, hvk, swapBit a, swapBit b, ?_, ?_, (hne_swap a b).mpr hab⟩⟩
        · rwa [swapBit_swapBit]
        · rwa [swapBit_swapBit]
      · refine ⟨huv, Or.inr ⟨k, hku, hkv, swapBit a, swapBit b, ?_, ?_, (hne_swap a b).mpr hab⟩⟩
        · rwa [swapBit_swapBit]
        · rwa [swapBit_swapBit]
  | dirLooped =>
    simp only [Distinguishable, flipLabel, hmap]
    constructor
    · rintro ⟨huv, ⟨k, a, b, ha, hb, hab⟩ | ⟨k, a, b, ha, hb, hab⟩⟩
      · exact ⟨huv, Or.inl ⟨k, swapBit a, swapBit b, ha, hb, (hne_swap a b).mpr hab⟩⟩
      · exact ⟨huv, Or.inr ⟨k, swapBit a, swapBit b, ha, hb, (hne_swap a b).mpr hab⟩⟩
    · rintro ⟨huv, ⟨k, a, b, ha, hb, hab⟩ | ⟨k, a, b, ha, hb, hab⟩⟩
      · refine ⟨huv, Or.inl ⟨k, swapBit a, swapBit b, ?_, ?_, (hne_swap a b).mpr hab⟩⟩
        · rwa [swapBit_swapBit]
        · rwa [swapBit_swapBit]
      · refine ⟨huv, Or.inr ⟨k, swapBit a, swapBit b, ?_, ?_, (hne_swap a b).mpr hab⟩⟩
        · rwa [swapBit_swapBit]
        · rwa [swapBit_swapBit]

private theorem Dnum_flipLabel {m : GraphModel} {n : ℕ} (G : LGraph m n 2) :
    Dnum (flipLabel G) = Dnum G := by
  have hg : distGraph (flipLabel G) = distGraph G := by
    ext u v; exact distinguishable_flipLabel_iff G u v
  unfold Dnum; rw [hg]

private theorem expectedD_flipLabel {m : GraphModel} {n : ℕ} (G : LGraph m n 2) :
    expectedD (flipLabel G) = expectedD G := by
  classical
  have hE : edgeSet (flipLabel G) = edgeSet G := edgeSet_flipLabel G
  have hlc : ∀ a : Fin 2, labelCount (flipLabel G) a = labelCount G (swapBit a) := by
    intro a
    unfold labelCount
    have hset : (Finset.univ.filter fun e : Slot m n => flipLabel G e = some a) =
        (Finset.univ.filter fun e : Slot m n => G e = some (swapBit a)) := by
      ext e
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      cases hge : G e with
      | none => simp [flipLabel, hge]
      | some x =>
        simp only [flipLabel, hge, Option.map_some, Option.some.injEq]
        exact ⟨fun h => by rw [← h, swapBit_swapBit], fun h => by rw [h, swapBit_swapBit]⟩
    rw [hset]
  have hemp : ∀ a : Fin 2, empDist (flipLabel G) a = empDist G (swapBit a) := by
    intro a; unfold empDist; rw [hlc, hE]
  unfold expectedD
  by_cases hne : (edgeSet G).Nonempty
  · have hne' : (edgeSet (flipLabel G)).Nonempty := hE ▸ hne
    rw [ite_eq_left hne', ite_eq_left hne]
    let eCast : {e : Slot m n // e ∈ edgeSet G} ≃ {e : Slot m n // e ∈ edgeSet (flipLabel G)} :=
      Equiv.subtypeEquivRight (fun _ => by rw [hE])
    let eFun : ({e : Slot m n // e ∈ edgeSet G} → Fin 2) ≃
        ({e : Slot m n // e ∈ edgeSet (flipLabel G)} → Fin 2) :=
      Equiv.arrowCongr eCast swapBitEquiv
    rw [← Equiv.sum_comp eFun]
    refine Finset.sum_congr rfl fun lr _ => ?_
    have hprob : relabelProb (flipLabel G) (eFun lr) = relabelProb G lr := by
      unfold relabelProb
      rw [← Equiv.prod_comp eCast]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hev : eFun lr (eCast e) = swapBit (lr e) := by simp [eFun, swapBitEquiv]
      rw [hev, hemp, swapBit_swapBit]
    have hrel : relabelGraph (flipLabel G) (eFun lr) = flipLabel (relabelGraph G lr) := by
      funext e
      by_cases he : e ∈ edgeSet G
      · have he' : e ∈ edgeSet (flipLabel G) := hE ▸ he
        dsimp only [relabelGraph, flipLabel]
        rw [dite_eq_left he, dite_eq_left he']
        simp only [Option.map_some, Option.some.injEq]
        exact show eFun lr ⟨e, he'⟩ = swapBit (lr ⟨e, he⟩) by
          have : (⟨e, he'⟩ : {x // x ∈ edgeSet (flipLabel G)}) = eCast ⟨e, he⟩ := rfl
          rw [this]; simp [eFun, swapBitEquiv]
      · have he' : e ∉ edgeSet (flipLabel G) := hE ▸ he
        simp [relabelGraph, flipLabel, dite_eq_right he, dite_eq_right he']
    rw [hprob, hrel, Dnum_flipLabel]
  · have hne' : ¬ (edgeSet (flipLabel G)).Nonempty := hE ▸ hne
    rw [ite_eq_right hne', ite_eq_right hne]

private theorem dupVertex_flipLabel {m : GraphModel} {n : ℕ} (G : LGraph m n 2) (d : Fin n) :
    dupVertex (flipLabel G) d = flipLabel (dupVertex G d) := by
  funext e
  cases m with
  | undirLoopless =>
    dsimp only [dupVertex, flipLabel]
    split_ifs <;> rfl
  | undirLooped => rfl
  | dirLoopless =>
    dsimp only [dupVertex, flipLabel]
    split_ifs <;> rfl
  | dirLooped => rfl

private theorem inUn_flipLabel {m : GraphModel} {n : ℕ} (G : LGraph m n 2) :
    inUn (flipLabel G) ↔ inUn G := by
  unfold inUn
  simp_rw [dupVertex_flipLabel, expectedD_flipLabel]

/-- Canonical bichromatic path `P_3` on `Fin 3`: `{0,1} ↦ 0`, `{0,2} ↦ 1`, `{1,2} ↦ none`. -/
def canonP3 : LGraph .undirLoopless 3 2 := fun e =>
  if e.1 = s((0 : Fin 3), 1) then some 0
  else if e.1 = s((0 : Fin 3), 2) then some 1
  else none

/-- Canonical bichromatic triangle `K_3` on `Fin 3`: `{0,1} ↦ 0`, `{0,2} ↦ 0`, `{1,2} ↦ 1`. -/
def canonK3 : LGraph .undirLoopless 3 2 := fun e =>
  if e.1 = s((0 : Fin 3), 1) ∨ e.1 = s((0 : Fin 3), 2) then some 0
  else if e.1 = s((1 : Fin 3), 2) then some 1
  else none

private theorem inUn_canonP3 : inUn canonP3 := by
  have hE0 : expectedD canonP3 = 3 / 2 := by
    have hc : (edgeSet canonP3).card = 2 := by decide
    have h0 : labelCount canonP3 0 = 1 := by decide
    have h1 : labelCount canonP3 1 = 1 := by decide
    let eIdx : Fin 2 ≃ {e : Slot .undirLoopless 3 // e ∈ edgeSet canonP3} :=
      { toFun := ![⟨⟨s(0, 1), by decide⟩, by decide⟩, ⟨⟨s(0, 2), by decide⟩, by decide⟩]
        invFun := fun e => if e.1.1 = s(0, 1) then 0 else 1
        left_inv := by decide
        right_inv := by decide }
    rw [expectedD_binary (by omega) canonP3 (1 / 2) (1 / 2)
      (by unfold empDist; rw [hc, h0]; norm_num)
      (by unfold empDist; rw [hc, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 4 | _ => 1) (by decide)]
    rw [Fin.sum_univ_three]; norm_num
  have hD0 : expectedD (dupVertex canonP3 0) = 15 / 8 := by
    let G' := dupVertex canonP3 0
    have hc : (edgeSet G').card = 4 := by decide
    have h0 : labelCount G' 0 = 2 := by decide
    have h1 : labelCount G' 1 = 2 := by decide
    let eIdx : Fin 4 ≃ {e : Slot .undirLoopless 4 // e ∈ edgeSet G'} :=
      { toFun := ![⟨⟨s(0, 1), by decide⟩, by decide⟩, ⟨⟨s(0, 2), by decide⟩, by decide⟩,
                   ⟨⟨s(3, 1), by decide⟩, by decide⟩, ⟨⟨s(3, 2), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = s(0, 1) then 0 else if e.1.1 = s(0, 2) then 1
          else if e.1.1 = s(3, 1) then 2 else 3
        left_inv := by decide
        right_inv := by decide }
    change expectedD G' = 15 / 8
    rw [expectedD_binary (by omega) G' (1 / 2) (1 / 2)
      (by unfold empDist; rw [hc, h0]; norm_num)
      (by unfold empDist; rw [hc, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 8 | 2 => 12 | 3 => 8 | _ => 1) (by decide)]
    rw [Fin.sum_univ_five]; norm_num
  have hD1 : expectedD (dupVertex canonP3 1) = 5 / 3 := by
    let G' := dupVertex canonP3 1
    have hc : (edgeSet G').card = 3 := by decide
    have h0 : labelCount G' 0 = 2 := by decide
    have h1 : labelCount G' 1 = 1 := by decide
    let eIdx : Fin 3 ≃ {e : Slot .undirLoopless 4 // e ∈ edgeSet G'} :=
      { toFun := ![⟨⟨s(0, 1), by decide⟩, by decide⟩, ⟨⟨s(0, 2), by decide⟩, by decide⟩,
                   ⟨⟨s(0, 3), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = s(0, 1) then 0 else if e.1.1 = s(0, 2) then 1 else 2
        left_inv := by decide
        right_inv := by decide }
    change expectedD G' = 5 / 3
    rw [expectedD_binary (by omega) G' (2 / 3) (1 / 3)
      (by unfold empDist; rw [hc, h0]; norm_num)
      (by unfold empDist; rw [hc, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 6 | 2 => 6 | _ => 1) (by decide)]
    rw [Fin.sum_univ_four]; norm_num
  have hD2 : expectedD (dupVertex canonP3 2) = 5 / 3 := by
    let G' := dupVertex canonP3 2
    have hc : (edgeSet G').card = 3 := by decide
    have h0 : labelCount G' 0 = 1 := by decide
    have h1 : labelCount G' 1 = 2 := by decide
    let eIdx : Fin 3 ≃ {e : Slot .undirLoopless 4 // e ∈ edgeSet G'} :=
      { toFun := ![⟨⟨s(0, 1), by decide⟩, by decide⟩, ⟨⟨s(0, 2), by decide⟩, by decide⟩,
                   ⟨⟨s(0, 3), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = s(0, 1) then 0 else if e.1.1 = s(0, 2) then 1 else 2
        left_inv := by decide
        right_inv := by decide }
    change expectedD G' = 5 / 3
    rw [expectedD_binary (by omega) G' (1 / 3) (2 / 3)
      (by unfold empDist; rw [hc, h0]; norm_num)
      (by unfold empDist; rw [hc, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 6 | 2 => 6 | _ => 1) (by decide)]
    rw [Fin.sum_univ_four]; norm_num
  unfold inUn
  rw [Fin.sum_univ_three, hE0, hD0, hD1, hD2]
  norm_num

private theorem inUn_canonK3 : inUn canonK3 := by
  have hE0 : expectedD canonK3 = 5 / 3 := by
    have hc : (edgeSet canonK3).card = 3 := by decide
    have h0 : labelCount canonK3 0 = 2 := by decide
    have h1 : labelCount canonK3 1 = 1 := by decide
    let eIdx : Fin 3 ≃ {e : Slot .undirLoopless 3 // e ∈ edgeSet canonK3} :=
      { toFun := ![⟨⟨s(0, 1), by decide⟩, by decide⟩, ⟨⟨s(0, 2), by decide⟩, by decide⟩,
                   ⟨⟨s(1, 2), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = s(0, 1) then 0 else if e.1.1 = s(0, 2) then 1 else 2
        left_inv := by decide
        right_inv := by decide }
    rw [expectedD_binary (by omega) canonK3 (2 / 3) (1 / 3)
      (by unfold empDist; rw [hc, h0]; norm_num)
      (by unfold empDist; rw [hc, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 6 | 2 => 6 | _ => 1) (by decide)]
    rw [Fin.sum_univ_four]; norm_num
  have hD0 : expectedD (dupVertex canonK3 0) = 1109 / 625 := by
    let G' := dupVertex canonK3 0
    have hc : (edgeSet G').card = 5 := by decide
    have h0 : labelCount G' 0 = 4 := by decide
    have h1 : labelCount G' 1 = 1 := by decide
    let eIdx : Fin 5 ≃ {e : Slot .undirLoopless 4 // e ∈ edgeSet G'} :=
      { toFun := ![⟨⟨s(0, 1), by decide⟩, by decide⟩, ⟨⟨s(0, 2), by decide⟩, by decide⟩,
                   ⟨⟨s(1, 2), by decide⟩, by decide⟩, ⟨⟨s(3, 1), by decide⟩, by decide⟩,
                   ⟨⟨s(3, 2), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = s(0, 1) then 0 else if e.1.1 = s(0, 2) then 1
          else if e.1.1 = s(1, 2) then 2 else if e.1.1 = s(3, 1) then 3 else 4
        left_inv := by decide
        right_inv := by decide }
    change expectedD G' = 1109 / 625
    rw [expectedD_binary (by omega) G' (4 / 5) (1 / 5)
      (by unfold empDist; rw [hc, h0]; norm_num)
      (by unfold empDist; rw [hc, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 10 | 2 => 24 | 3 => 24 | 4 => 10 | _ => 1) (by decide)]
    rw [Fin.sum_univ_six]; norm_num
  have hD1 : expectedD (dupVertex canonK3 1) = 1339 / 625 := by
    let G' := dupVertex canonK3 1
    have hc : (edgeSet G').card = 5 := by decide
    have h0 : labelCount G' 0 = 3 := by decide
    have h1 : labelCount G' 1 = 2 := by decide
    let eIdx : Fin 5 ≃ {e : Slot .undirLoopless 4 // e ∈ edgeSet G'} :=
      { toFun := ![⟨⟨s(0, 1), by decide⟩, by decide⟩, ⟨⟨s(0, 2), by decide⟩, by decide⟩,
                   ⟨⟨s(1, 2), by decide⟩, by decide⟩, ⟨⟨s(0, 3), by decide⟩, by decide⟩,
                   ⟨⟨s(3, 2), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = s(0, 1) then 0 else if e.1.1 = s(0, 2) then 1
          else if e.1.1 = s(1, 2) then 2 else if e.1.1 = s(0, 3) then 3 else 4
        left_inv := by decide
        right_inv := by decide }
    change expectedD G' = 1339 / 625
    rw [expectedD_binary (by omega) G' (3 / 5) (2 / 5)
      (by unfold empDist; rw [hc, h0]; norm_num)
      (by unfold empDist; rw [hc, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 10 | 2 => 24 | 3 => 24 | 4 => 10 | _ => 1) (by decide)]
    rw [Fin.sum_univ_six]; norm_num
  have hD2 : expectedD (dupVertex canonK3 2) = 1339 / 625 := by
    let G' := dupVertex canonK3 2
    have hc : (edgeSet G').card = 5 := by decide
    have h0 : labelCount G' 0 = 3 := by decide
    have h1 : labelCount G' 1 = 2 := by decide
    let eIdx : Fin 5 ≃ {e : Slot .undirLoopless 4 // e ∈ edgeSet G'} :=
      { toFun := ![⟨⟨s(0, 1), by decide⟩, by decide⟩, ⟨⟨s(0, 2), by decide⟩, by decide⟩,
                   ⟨⟨s(1, 2), by decide⟩, by decide⟩, ⟨⟨s(0, 3), by decide⟩, by decide⟩,
                   ⟨⟨s(1, 3), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = s(0, 1) then 0 else if e.1.1 = s(0, 2) then 1
          else if e.1.1 = s(1, 2) then 2 else if e.1.1 = s(0, 3) then 3 else 4
        left_inv := by decide
        right_inv := by decide }
    change expectedD G' = 1339 / 625
    rw [expectedD_binary (by omega) G' (3 / 5) (2 / 5)
      (by unfold empDist; rw [hc, h0]; norm_num)
      (by unfold empDist; rw [hc, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 10 | 2 => 24 | 3 => 24 | 4 => 10 | _ => 1) (by decide)]
    rw [Fin.sum_univ_six]; norm_num
  unfold inUn
  rw [Fin.sum_univ_three, hE0, hD0, hD1, hD2]
  norm_num

/-- Computable orbit decomposition of all 12 bichromatic `n = 3` binary undirected loopless graphs. -/
private theorem n3_bichromatic_orbits (G : LGraph .undirLoopless 3 2)
    (hbi : (∃ e, G e = some 0) ∧ (∃ e, G e = some 1)) :
    ∃ π : Equiv.Perm (Fin 3),
      G = smulGraph π canonP3 ∨ G = smulGraph π canonK3 ∨ G = smulGraph π (flipLabel canonK3) := by
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let perms : List (Equiv.Perm (Fin 3)) := [1, s01, s02, s12, s01 * s12, s12 * s01]
  have hmem : ∀ H : LGraph .undirLoopless 3 2,
      ((∃ e, H e = some 0) ∧ (∃ e, H e = some 1)) →
      ∃ π ∈ perms,
        H = smulGraph π canonP3 ∨ H = smulGraph π canonK3 ∨ H = smulGraph π (flipLabel canonK3) := by
    decide
  rcases hmem G hbi with ⟨π, _, h⟩
  exact ⟨π, h⟩

/-- Computable exact count of bichromatic `n = 3` binary undirected loopless graphs (`12` of `27`). -/
private theorem n3_bichromatic_card :
    (Finset.univ.filter fun G : LGraph .undirLoopless 3 2 =>
      (∃ e, G e = some 0) ∧ (∃ e, G e = some 1)).card = 12 := by
  decide

/-- **Control 2 (Small-order exact censuses, Table 1):**
At `n = 2`, `0` of `3` binary undirected loopless graphs lie in `U_2`;
at `n = 3`, exactly `12` of `27` lie in `U_3` (failure count `15 = 2^4 - 1`). -/
theorem control2_small_order_censuses :
    Fintype.card (LGraph .undirLoopless 2 2) = 3 ∧
    labeledUnCard .undirLoopless 2 2 = 0 ∧
    Fintype.card (LGraph .undirLoopless 3 2) = 27 ∧
    labeledUnCard .undirLoopless 3 2 = 12 := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_LGraph, card_slot_undirLoopless]; norm_num
  · unfold labeledUnCard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro G _
    have hmono : ∃ a : Fin 2, ∀ e ∈ edgeSet G, G e = some a := by
      let e0 : Slot .undirLoopless 2 := ⟨s(0, 1), by decide⟩
      have hall : ∀ e : Slot .undirLoopless 2, e = e0 := by decide
      cases hg : G e0 with
      | none =>
        refine ⟨0, fun e he => ?_⟩
        rw [hall e, mem_edgeSet, hg] at he; simp at he
      | some a =>
        exact ⟨a, fun e _ => by rw [hall e, hg]⟩
    rcases hmono with ⟨a, ha⟩
    exact not_inUn_of_monochromatic (by omega) G a ha
  · rw [card_LGraph, card_slot_undirLoopless]; norm_num
  · unfold labeledUnCard
    have hiff : ∀ G : LGraph .undirLoopless 3 2,
        inUn G ↔ (∃ e, G e = some 0) ∧ (∃ e, G e = some 1) := by
      intro G
      constructor
      · intro hU
        by_contra hnot
        by_cases h0 : ∃ e, G e = some 0
        · have h1 : ¬ ∃ e, G e = some 1 := fun h => hnot ⟨h0, h⟩
          push Not at h1
          have hmono : ∀ e ∈ edgeSet G, G e = some 0 := by
            intro e he
            cases hge : G e with
            | none => rw [mem_edgeSet, hge] at he; simp at he
            | some a =>
              fin_cases a
              · rfl
              · exact (h1 e hge).elim
          exact not_inUn_of_monochromatic (by omega) G 0 hmono hU
        · push Not at h0
          have hmono : ∀ e ∈ edgeSet G, G e = some 1 := by
            intro e he
            cases hge : G e with
            | none => rw [mem_edgeSet, hge] at he; simp at he
            | some a =>
              fin_cases a
              · exact (h0 e hge).elim
              · rfl
          exact not_inUn_of_monochromatic (by omega) G 1 hmono hU
      · intro hbi
        rcases n3_bichromatic_orbits G hbi with ⟨π, rfl | rfl | rfl⟩
        · rw [← smul_eq_smulGraph]; exact (inUn_smul π canonP3).mpr inUn_canonP3
        · rw [← smul_eq_smulGraph]; exact (inUn_smul π canonK3).mpr inUn_canonK3
        · rw [← smul_eq_smulGraph]; exact (inUn_smul π (flipLabel canonK3)).mpr ((inUn_flipLabel canonK3).mpr inUn_canonK3)
    have hfil : (Finset.univ.filter fun G : LGraph .undirLoopless 3 2 => inUn G) =
        (Finset.univ.filter fun G : LGraph .undirLoopless 3 2 =>
          (∃ e, G e = some 0) ∧ (∃ e, G e = some 1)) := by
      ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff G]
    rw [hfil]
    convert n3_bichromatic_card

/-! ### Control 3: Exact Sharp Threshold Certification (`n = 74, q = 2`, Lemma 6) -/

/-- **Control 3 (Sharp threshold `n = 74, q = 2`):**
Verifies `c0_val 74 2 = 16`, `75.choose 2 * (3 / 5)^16 < 1`, and
`74.choose 2 * (3 / 5)^15 > 1` (confirming `n = 74` is the exact sharp integer threshold). -/
theorem control3_sharp_threshold_74 :
    c0_val 74 2 = 16 ∧
    ((75 : ℕ).choose 2 : ℝ) * (3 / 5 : ℝ) ^ 16 < 1 ∧
    1 < ((74 : ℕ).choose 2 : ℝ) * (3 / 5 : ℝ) ^ 15 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold c0_val p_val
    have hval : (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ)) ^ 2 * ((74 - 2 : ℕ) : ℝ) = ((16 : ℕ) : ℝ) := by
      norm_num
    rw [hval, Nat.floor_natCast]
  · have h75 : Nat.choose 75 2 = 2775 := by decide
    rw [h75]; norm_num
  · have h74 : Nat.choose 74 2 = 2701 := by decide
    rw [h74]; norm_num

/-! ### Control 4: Concrete Balanced Bipartite Collapse Witness (`r = 6`, Table 2) -/

/-- Repeated-squaring lower bound for `x ^ 64` via 6 squarings. -/
private theorem pow64_ge_of_chain {x a1 a2 a3 a4 a5 a6 : ℝ}
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5)
    (c1 : a1 ≤ x ^ 2) (c2 : a2 ≤ a1 ^ 2) (c3 : a3 ≤ a2 ^ 2)
    (c4 : a4 ≤ a3 ^ 2) (c5 : a5 ≤ a4 ^ 2) (c6 : a6 ≤ a5 ^ 2) :
    a6 ≤ x ^ 64 := by
  have q2 : a2 ≤ x ^ 4 := le_trans c2 (by
    have := pow_le_pow_left₀ h1 c1 2; linarith [show (x ^ 2) ^ 2 = x ^ 4 by ring])
  have q3 : a3 ≤ x ^ 8 := le_trans c3 (by
    have := pow_le_pow_left₀ h2 q2 2; linarith [show (x ^ 4) ^ 2 = x ^ 8 by ring])
  have q4 : a4 ≤ x ^ 16 := le_trans c4 (by
    have := pow_le_pow_left₀ h3 q3 2; linarith [show (x ^ 8) ^ 2 = x ^ 16 by ring])
  have q5 : a5 ≤ x ^ 32 := le_trans c5 (by
    have := pow_le_pow_left₀ h4 q4 2; linarith [show (x ^ 16) ^ 2 = x ^ 32 by ring])
  exact le_trans c6 (by
    have := pow_le_pow_left₀ h5 q5 2; linarith [show (x ^ 32) ^ 2 = x ^ 64 by ring])

/-- Repeated-squaring upper bound for `x ^ 64` via 6 squarings. -/
private theorem pow64_le_of_chain {x b1 b2 b3 b4 b5 b6 : ℝ}
    (c1 : x ^ 2 ≤ b1) (c2 : b1 ^ 2 ≤ b2) (c3 : b2 ^ 2 ≤ b3)
    (c4 : b3 ^ 2 ≤ b4) (c5 : b4 ^ 2 ≤ b5) (c6 : b5 ^ 2 ≤ b6) :
    x ^ 64 ≤ b6 := by
  have q2 : x ^ 4 ≤ b2 := le_trans (by
    have := pow_le_pow_left₀ (sq_nonneg x) c1 2; linarith [show (x ^ 2) ^ 2 = x ^ 4 by ring]) c2
  have q3 : x ^ 8 ≤ b3 := le_trans (by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ x ^ 4) q2 2; linarith [show (x ^ 4) ^ 2 = x ^ 8 by ring]) c3
  have q4 : x ^ 16 ≤ b4 := le_trans (by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ x ^ 8) q3 2; linarith [show (x ^ 8) ^ 2 = x ^ 16 by ring]) c4
  have q5 : x ^ 32 ≤ b5 := le_trans (by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ x ^ 16) q4 2; linarith [show (x ^ 16) ^ 2 = x ^ 32 by ring]) c5
  exact le_trans (by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ x ^ 32) q5 2; linarith [show (x ^ 32) ^ 2 = x ^ 64 by ring]) c6

/-- **Control 4 (Concrete bipartite collapse witness at `r = 6`, Table 2):**
Explicitly certifies `expectedD (dupVertex (bipCollapseG 6) (bipHub 6)) < expectedD (bipCollapseG 6)`
via `bipCollapseG_expectedDA_sandwich` and 3-digit repeated-squaring bounds
(`40397/1000 < 40448/1000`). -/
theorem control4_bipartite_r6_witness :
    expectedD (dupVertex (bipCollapseG 6) (bipHub 6)) < expectedD (bipCollapseG 6) := by
  have hsand := bipCollapseG_expectedDA_sandwich 6 (by omega)
  -- Lower bound: expectedDA 6 (1/2) ≥ 40448 / 1000
  have hlb : (40448 / 1000 : ℝ) ≤ expectedDA 6 (1 / 2) := by
    unfold expectedDA
    have h64 : ((63 / 64 : ℝ) ^ 64) ≤ 46 / 125 :=
      pow64_le_of_chain (b1 := 969 / 1000) (b2 := 939 / 1000) (b3 := 441 / 500)
        (b4 := 389 / 500) (b5 := 303 / 500) (b6 := 46 / 125)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hexpand : ∑ j ∈ Finset.range 7,
        ((Nat.choose 6 j : ℕ) : ℝ) * (1 - (1 - (1 / 2 : ℝ) ^ j * (1 - 1 / 2) ^ (6 - j)) ^ 64) =
        64 * (1 - (63 / 64 : ℝ) ^ 64) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      norm_num [Nat.choose]
    have heq64 : (2 ^ 6 : ℕ) = 64 := rfl
    rw [heq64, hexpand]
    linarith
  -- Upper bound: expectedDA 6 (1/3) + max 6 4 ≤ 40397 / 1000
  have hub : expectedDA 6 (1 / 3) + (max (6 : ℕ) 4 : ℝ) ≤ 40397 / 1000 := by
    unfold expectedDA
    have hb0 : (1 / 500 : ℝ) ≤ (1 - (1 / 3 : ℝ) ^ 0 * (1 - 1 / 3) ^ 6) ^ 64 :=
      pow64_ge_of_chain (a1 := 104 / 125) (a2 := 173 / 250) (a3 := 239 / 500)
        (a4 := 57 / 250) (a5 := 51 / 1000) (a6 := 1 / 500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb1 : (11 / 200 : ℝ) ≤ (1 - (1 / 3 : ℝ) ^ 1 * (1 - 1 / 3) ^ 5) ^ 64 :=
      pow64_ge_of_chain (a1 := 457 / 500) (a2 := 167 / 200) (a3 := 697 / 1000)
        (a4 := 97 / 200) (a5 := 47 / 200) (a6 := 11 / 200)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb2 : (23 / 100 : ℝ) ≤ (1 - (1 / 3 : ℝ) ^ 2 * (1 - 1 / 3) ^ 4) ^ 64 :=
      pow64_ge_of_chain (a1 := 239 / 250) (a2 := 913 / 1000) (a3 := 833 / 1000)
        (a4 := 693 / 1000) (a5 := 12 / 25) (a6 := 23 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb3 : (12 / 25 : ℝ) ≤ (1 - (1 / 3 : ℝ) ^ 3 * (1 - 1 / 3) ^ 3) ^ 64 :=
      pow64_ge_of_chain (a1 := 489 / 500) (a2 := 239 / 250) (a3 := 913 / 1000)
        (a4 := 833 / 1000) (a5 := 693 / 1000) (a6 := 12 / 25)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb4 : (693 / 1000 : ℝ) ≤ (1 - (1 / 3 : ℝ) ^ 4 * (1 - 1 / 3) ^ 2) ^ 64 :=
      pow64_ge_of_chain (a1 := 989 / 1000) (a2 := 489 / 500) (a3 := 239 / 250)
        (a4 := 913 / 1000) (a5 := 833 / 1000) (a6 := 693 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb5 : (41 / 50 : ℝ) ≤ (1 - (1 / 3 : ℝ) ^ 5 * (1 - 1 / 3) ^ 1) ^ 64 :=
      pow64_ge_of_chain (a1 := 497 / 500) (a2 := 247 / 250) (a3 := 122 / 125)
        (a4 := 119 / 125) (a5 := 453 / 500) (a6 := 41 / 50)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb6 : (453 / 500 : ℝ) ≤ (1 - (1 / 3 : ℝ) ^ 6 * (1 - 1 / 3) ^ 0) ^ 64 :=
      pow64_ge_of_chain (a1 := 997 / 1000) (a2 := 497 / 500) (a3 := 247 / 250)
        (a4 := 122 / 125) (a5 := 119 / 125) (a6 := 453 / 500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq64 : (2 ^ 6 : ℕ) = 64 := rfl
    rw [heq64, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hc0 : (Nat.choose 6 0 : ℝ) = 1 := by norm_num [Nat.choose]
    have hc1 : (Nat.choose 6 1 : ℝ) = 6 := by norm_num [Nat.choose]
    have hc2 : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]
    have hc3 : (Nat.choose 6 3 : ℝ) = 20 := by norm_num [Nat.choose]
    have hc4 : (Nat.choose 6 4 : ℝ) = 15 := by norm_num [Nat.choose]
    have hc5 : (Nat.choose 6 5 : ℝ) = 6 := by norm_num [Nat.choose]
    have hc6 : (Nat.choose 6 6 : ℝ) = 1 := by norm_num [Nat.choose]
    have hmax6 : (max (6 : ℕ) 4 : ℝ) = 6 := by norm_num
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hmax6]
    linarith
  linarith [hsand.1, hsand.2]

/-! ### Combined Headline Theorem -/

/-- **Combined Headline Theorem (Resolution of Crawford-Kahrl, Nerem, Cummins, and Gedeon
Conjecture 4.15 across all 8 graph models plus counterexamples to variable-`p_G` monotonicity):**

1. **CKNCG Corollary 4.12 (Pointwise monotonicity):** `Dnum (dupVertex G d) ≤ Dnum G` for all
   models `m`, orders `n`, label sizes `q`, graphs `G`, and duplicated vertices `d`.
2. **Theorem 1(a)-(c) (Variable-`p_G` counterexamples):**
   - Minimal 4-vertex paw counterexamples (`215/128 → 209/125`) in both undirected and directed
     loopless models, and minimal 3-vertex looped counterexample (`7/4 → 1093/625`).
   - Exact balanced 112-vertex counterexample `K_6 ⊔ K_{1,45} ⊔ 30 K_2` (`84115/16384 > 2636516/531441`).
   - Unbounded balanced bipartite collapse family `K_{2^r, r} ⊔ K_{1, r 2^r}` with additive drop
     `→ -∞` and multiplicative ratio `→ 0`.
3. **Theorem 2 (Quantitative resolution across all 8 models):** For every `m : GraphModel`
   (`undirLoopless`, `undirLooped`, `dirLoopless`, `dirLooped`) and every `q ≥ 2`, both the
   labeled and unlabeled `U_n`-proportions are at least `1 - B_lab n q` (resp.
   `1 - B_lab n q - R_aut n q`) for all `n ≥ 74`, and tend to `1` as `n → ∞`.
4. **Corollary 1 (Pointwise deviation decrease):** For every `G ∈ U_n^pt` and every `d : Fin n`,
   `distDev (dupVertex G d) < distDev G`. -/
theorem crawford_kahrl_gedeon_conjecture_4_15 :
    (∀ {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n),
      Dnum (dupVertex G d) ≤ Dnum G) ∧
    (expectedD pawUndir = 215 / 128 ∧ expectedD (dupVertex pawUndir 0) = 209 / 125 ∧
      expectedD pawDir = 215 / 128 ∧ expectedD (dupVertex pawDir 0) = 209 / 125 ∧
      expectedD looped3v = 7 / 4 ∧ expectedD (dupVertex looped3v 0) = 1093 / 625) ∧
    (empDist balancedG 0 = 1 / 2 ∧ empDist (dupVertex balancedG balancedHub) 0 = 2 / 3 ∧
      (84115 : ℝ) / 16384 ≤ expectedD balancedG ∧
      expectedD (dupVertex balancedG balancedHub) ≤ (2636516 : ℝ) / 531441 ∧
      expectedD (dupVertex balancedG balancedHub) < expectedD balancedG) ∧
    (Filter.Tendsto (fun r => expectedD (dupVertex (bipCollapseG r) (bipHub r)) -
        expectedD (bipCollapseG r)) Filter.atTop Filter.atBot ∧
      Filter.Tendsto (fun r => expectedD (dupVertex (bipCollapseG r) (bipHub r)) /
        expectedD (bipCollapseG r)) Filter.atTop (nhds 0)) ∧
    (∀ (m : GraphModel) (q : ℕ), 2 ≤ q →
      (∀ n ≥ 74,
        1 - (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q) ∧
      (∀ n ≥ 74,
        1 - (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤
          B_lab n q + R_aut n q) ∧
      Filter.Tendsto (fun n => (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n => (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ))
        Filter.atTop (nhds 1)) ∧
    (∀ {m : GraphModel} {n q : ℕ} (G : LGraph m n q), inUnPt G → ∀ d : Fin n,
      distDev (dupVertex G d) < distDev G) :=
  ⟨fun G d => cor4_12_dupVertex_Dnum_le G d,
   theorem1a_minimal_witnesses,
   ⟨theorem1b_balanced_witness.1, theorem1b_balanced_witness.2.1,
    theorem1b_balanced_witness.2.2.1, theorem1b_balanced_witness.2.2.2,
    by linarith [theorem1b_balanced_witness.2.2.1, theorem1b_balanced_witness.2.2.2]⟩,
   theorem1c_bipartite_limits,
   fun m q hq => theorem2_quantitative_conjecture415 m q hq,
   fun G hpt d => cor1_pointwise_deviation_decrease G hpt d⟩

end CrawfordKahrlGedeon
