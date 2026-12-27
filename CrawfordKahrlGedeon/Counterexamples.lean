module

public import CrawfordKahrlGedeon.Concentration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Ring
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Counterexamples to Variable-`p_G` Monotonicity and Unbounded Bipartite Collapse

Formalizes Theorem 1(a)-(c) of the paper:
- **Theorem 1(a) (`theorem1a_minimal_witnesses`):** Minimal 4-vertex paw counterexample
  (`pawUndir` in `.undirLoopless` and `pawDir` in `.dirLoopless`: `215/128 → 209/125`)
  and minimal 3-vertex looped counterexample (`looped3v` in `.undirLooped`: `7/4 → 1093/625`).
- **Theorem 1(b) (`theorem1b_balanced_witness`):** Balanced binary witness
  `K_6 ⊔ K_{1,45} ⊔ 30 K_2` (`p_G = (1/2, 1/2) → (2/3, 1/3)`) achieving
  `84115/16384 ≤ ⟨D(G)⟩` and `⟨D(D_h(G))⟩ ≤ 2636516/531441`, proved purely algebraically
  via the `K_6` indistinguishability equivalence relation and exact partition-lattice
  Möbius inversion (pure kernel proof without brute-force enumeration).
- **Theorem 1(c) (`theorem1c_bipartite_collapse`, `theorem1c_bipartite_limits`):**
  Balanced bipartite collapse family `G_{2^r, r} = K_{2^r, r} ⊔ K_{1, r 2^r}` with exact
  closed form `E_p[D_A] = ∑_{j=0}^r C(r, j) (1 - (1 - p^j (1 - p)^{r - j})^{2^r})`,
  unbounded additive drop `→ -∞`, and multiplicative collapse ratio `→ 0`.
-/

namespace CrawfordKahrlGedeon

open Finset

/-! ### Section 1: General Relabeling & Expected-Value Helpers -/

/-- Helper: every element of `Fin 2` is `0` or `1`. -/
private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- For any constant relabeling (`∀ e, lr e = c`), no two vertices are distinguishable,
so `D(G_r) = 1` (for `n ≥ 1`). -/
theorem Dnum_relabelGraph_const {m : GraphModel} {n q : ℕ} (hn : 1 ≤ n)
    (G : LGraph m n q) (c : Fin q) :
    Dnum (relabelGraph G (fun _ => c)) = 1 := by
  apply le_antisymm
  · unfold Dnum
    obtain ⟨S, hS⟩ := (distGraph (relabelGraph G (fun _ => c))).exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    by_contra hgt
    have h2 : 1 < S.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    have hdist : Distinguishable (relabelGraph G (fun _ => c)) u v := hS.isClique hu hv huv
    cases m with
    | undirLoopless =>
      rcases hdist.2 with ⟨k, huk, hvk, a, b, ha, hb, hab⟩
      simp only [relabelGraph] at ha hb
      split_ifs at ha hb
      exact hab ((Option.some.inj ha).symm.trans (Option.some.inj hb))
    | undirLooped =>
      rcases hdist.2 with ⟨k, a, b, ha, hb, hab⟩
      simp only [relabelGraph] at ha hb
      split_ifs at ha hb
      exact hab ((Option.some.inj ha).symm.trans (Option.some.inj hb))
    | dirLoopless =>
      rcases hdist.2 with ⟨k, huk, hvk, a, b, ha, hb, hab⟩ | ⟨k, hku, hkv, a, b, ha, hb, hab⟩
      · simp only [relabelGraph] at ha hb
        split_ifs at ha hb
        exact hab ((Option.some.inj ha).symm.trans (Option.some.inj hb))
      · simp only [relabelGraph] at ha hb
        split_ifs at ha hb
        exact hab ((Option.some.inj ha).symm.trans (Option.some.inj hb))
    | dirLooped =>
      rcases hdist.2 with ⟨k, a, b, ha, hb, hab⟩ | ⟨k, a, b, ha, hb, hab⟩
      · simp only [relabelGraph] at ha hb
        split_ifs at ha hb
        exact hab ((Option.some.inj ha).symm.trans (Option.some.inj hb))
      · simp only [relabelGraph] at ha hb
        split_ifs at ha hb
        exact hab ((Option.some.inj ha).symm.trans (Option.some.inj hb))
  · exact one_le_Dnum hn _

/-- Exact formula for `expectedD G` on a binary graph (`q = 2`) where `D(G_r) = 1` on the two
constant relabelings and `D(G_r) = 2` on all non-constant relabelings. -/
theorem expectedD_of_dichotomy {m : GraphModel} {n : ℕ} (G : LGraph m n 2)
    (hne : (edgeSet G).Nonempty)
    (hdich : ∀ lr : {e : Slot m n // e ∈ edgeSet G} → Fin 2,
      Dnum (relabelGraph G lr) = if (lr = fun _ => 0) ∨ (lr = fun _ => 1) then 1 else 2) :
    expectedD G = 2 - (empDist G 0) ^ (edgeSet G).card - (empDist G 1) ^ (edgeSet G).card := by
  unfold expectedD
  rw [ite_eq_left hne]
  have hne01 : (fun _ : {e : Slot m n // e ∈ edgeSet G} => (0 : Fin 2)) ≠ (fun _ => 1) := by
    intro h
    obtain ⟨e, he⟩ := hne
    have h01 := congrFun h ⟨e, he⟩
    exact absurd h01 (by decide)
  have hrew : ∀ lr : {e : Slot m n // e ∈ edgeSet G} → Fin 2,
      relabelProb G lr * (Dnum (relabelGraph G lr) : ℝ) =
      2 * relabelProb G lr -
        (if lr = fun _ => 0 then relabelProb G lr else 0) -
        (if lr = fun _ => 1 then relabelProb G lr else 0) := by
    intro lr
    rw [hdich lr]
    by_cases h0 : lr = fun _ => 0
    · have h1 : lr ≠ fun _ => 1 := fun h => hne01 (h0.symm.trans h)
      rw [ite_eq_left (Or.inl h0), ite_eq_left h0, ite_eq_right h1]
      norm_num
      ring
    · by_cases h1 : lr = fun _ => 1
      · rw [ite_eq_left (Or.inr h1), ite_eq_right h0, ite_eq_left h1]
        norm_num
        ring
      · rw [ite_eq_right (not_or.mpr ⟨h0, h1⟩), ite_eq_right h0, ite_eq_right h1]
        norm_num
        ring
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_relabelProb G hne, mul_one]
  simp [relabelProb]

/-- Marginalization lemma for product expectations: if `S ⊆ edgeSet G` and a function
`f : ({e // e ∈ S} → Fin q) → ℝ` bounds `Dnum (relabelGraph G lr)` from below (or above)
uniformly via restriction `lr|_S`, then `expectedD G` is bounded by the `S`-marginal sum. -/
theorem expectedD_ge_marginal {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (hne : (edgeSet G).Nonempty) (S : Finset (Slot m n)) (hS : S ⊆ edgeSet G)
    (f : ({e : Slot m n // e ∈ S} → Fin q) → ℝ)
    (hf : ∀ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q,
      f (fun e => lr ⟨e.1, hS e.2⟩) ≤ (Dnum (relabelGraph G lr) : ℝ)) :
    (∑ lrS : {e : Slot m n // e ∈ S} → Fin q,
      (∏ e : {e : Slot m n // e ∈ S}, empDist G (lrS e)) * f lrS) ≤ expectedD G := by
  classical
  unfold expectedD
  rw [ite_eq_left hne]
  let E := {e : Slot m n // e ∈ edgeSet G}
  let Rest := {e : E // e.1 ∉ S}
  let eDom : {e : Slot m n // e ∈ S} ⊕ Rest ≃ E :=
    { toFun := Sum.elim (fun e => ⟨e.1, hS e.2⟩) Subtype.val
      invFun := fun e => if h : e.1 ∈ S then Sum.inl ⟨e.1, h⟩ else Sum.inr ⟨e, h⟩
      left_inv := fun x => by
        cases x with
        | inl e => simp [e.2]
        | inr e => simp [e.2]
      right_inv := fun e => by
        by_cases h : e.1 ∈ S <;> simp [h] }
  let eFun : (E → Fin q) ≃ ({e : Slot m n // e ∈ S} → Fin q) × (Rest → Fin q) :=
    (Equiv.arrowCongr eDom (Equiv.refl (Fin q))).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have h1 :
      (∑ lr : E → Fin q, relabelProb G lr * f (fun e => lr ⟨e.1, hS e.2⟩)) ≤
      (∑ lr : E → Fin q, relabelProb G lr * (Dnum (relabelGraph G lr) : ℝ)) :=
    Finset.sum_le_sum fun lr _ => mul_le_mul_of_nonneg_left (hf lr) (relabelProb_nonneg G lr)
  refine le_trans ?_ h1
  have hprod : ∀ lr : E → Fin q,
      relabelProb G lr =
        (∏ e : {e : Slot m n // e ∈ S}, empDist G ((eFun lr).1 e)) *
        (∏ r : Rest, empDist G ((eFun lr).2 r)) := by
    intro lr
    unfold relabelProb
    rw [← Equiv.prod_comp eDom, Fintype.prod_sum_type]
    rfl
  have hreidx :
      (∑ lr : E → Fin q, relabelProb G lr * f (fun e => lr ⟨e.1, hS e.2⟩)) =
      ∑ pr : ({e : Slot m n // e ∈ S} → Fin q) × (Rest → Fin q),
        ((∏ e : {e : Slot m n // e ∈ S}, empDist G (pr.1 e)) *
         (∏ r : Rest, empDist G (pr.2 r))) * f pr.1 := by
    rw [← Equiv.sum_comp eFun]
    refine Finset.sum_congr rfl fun lr _ => ?_
    rw [hprod lr]
    rfl
  rw [hreidx, Fintype.sum_prod_type]
  have hrest : ∑ r : Rest → Fin q, ∏ x : Rest, empDist G (r x) = 1 := by
    rw [← Fintype.prod_sum]
    simp [sum_empDist G hne]
  have heq :
      (∑ p : {e : Slot m n // e ∈ S} → Fin q, ∑ r : Rest → Fin q,
        ((∏ e : {e : Slot m n // e ∈ S}, empDist G (p e)) *
         (∏ x : Rest, empDist G (r x))) * f p) =
      ∑ p : {e : Slot m n // e ∈ S} → Fin q,
        (∏ e : {e : Slot m n // e ∈ S}, empDist G (p e)) * f p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpull :
        (∑ r : Rest → Fin q,
          ((∏ e : {e : Slot m n // e ∈ S}, empDist G (p e)) *
           (∏ x : Rest, empDist G (r x))) * f p) =
        ((∏ e : {e : Slot m n // e ∈ S}, empDist G (p e)) * f p) *
          (∑ r : Rest → Fin q, ∏ x : Rest, empDist G (r x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpull, hrest, mul_one]
  exact le_of_eq heq.symm

/-- Upper-bound counterpart of `expectedD_ge_marginal`. -/
theorem expectedD_le_marginal {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (hne : (edgeSet G).Nonempty) (S : Finset (Slot m n)) (hS : S ⊆ edgeSet G)
    (f : ({e : Slot m n // e ∈ S} → Fin q) → ℝ)
    (hf : ∀ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q,
      (Dnum (relabelGraph G lr) : ℝ) ≤ f (fun e => lr ⟨e.1, hS e.2⟩)) :
    expectedD G ≤
      ∑ lrS : {e : Slot m n // e ∈ S} → Fin q,
        (∏ e : {e : Slot m n // e ∈ S}, empDist G (lrS e)) * f lrS := by
  classical
  unfold expectedD
  rw [ite_eq_left hne]
  let E := {e : Slot m n // e ∈ edgeSet G}
  let Rest := {e : E // e.1 ∉ S}
  let eDom : {e : Slot m n // e ∈ S} ⊕ Rest ≃ E :=
    { toFun := Sum.elim (fun e => ⟨e.1, hS e.2⟩) Subtype.val
      invFun := fun e => if h : e.1 ∈ S then Sum.inl ⟨e.1, h⟩ else Sum.inr ⟨e, h⟩
      left_inv := fun x => by
        cases x with
        | inl e => simp [e.2]
        | inr e => simp [e.2]
      right_inv := fun e => by
        by_cases h : e.1 ∈ S <;> simp [h] }
  let eFun : (E → Fin q) ≃ ({e : Slot m n // e ∈ S} → Fin q) × (Rest → Fin q) :=
    (Equiv.arrowCongr eDom (Equiv.refl (Fin q))).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have h1 :
      (∑ lr : E → Fin q, relabelProb G lr * (Dnum (relabelGraph G lr) : ℝ)) ≤
      (∑ lr : E → Fin q, relabelProb G lr * f (fun e => lr ⟨e.1, hS e.2⟩)) :=
    Finset.sum_le_sum fun lr _ => mul_le_mul_of_nonneg_left (hf lr) (relabelProb_nonneg G lr)
  refine le_trans h1 ?_
  have hprod : ∀ lr : E → Fin q,
      relabelProb G lr =
        (∏ e : {e : Slot m n // e ∈ S}, empDist G ((eFun lr).1 e)) *
        (∏ r : Rest, empDist G ((eFun lr).2 r)) := by
    intro lr
    unfold relabelProb
    rw [← Equiv.prod_comp eDom, Fintype.prod_sum_type]
    rfl
  have hreidx :
      (∑ lr : E → Fin q, relabelProb G lr * f (fun e => lr ⟨e.1, hS e.2⟩)) =
      ∑ pr : ({e : Slot m n // e ∈ S} → Fin q) × (Rest → Fin q),
        ((∏ e : {e : Slot m n // e ∈ S}, empDist G (pr.1 e)) *
         (∏ r : Rest, empDist G (pr.2 r))) * f pr.1 := by
    rw [← Equiv.sum_comp eFun]
    refine Finset.sum_congr rfl fun lr _ => ?_
    rw [hprod lr]
    rfl
  rw [hreidx, Fintype.sum_prod_type]
  have hrest : ∑ r : Rest → Fin q, ∏ x : Rest, empDist G (r x) = 1 := by
    rw [← Fintype.prod_sum]
    simp [sum_empDist G hne]
  have heq :
      (∑ p : {e : Slot m n // e ∈ S} → Fin q, ∑ r : Rest → Fin q,
        ((∏ e : {e : Slot m n // e ∈ S}, empDist G (p e)) *
         (∏ x : Rest, empDist G (r x))) * f p) =
      ∑ p : {e : Slot m n // e ∈ S} → Fin q,
        (∏ e : {e : Slot m n // e ∈ S}, empDist G (p e)) * f p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpull :
        (∑ r : Rest → Fin q,
          ((∏ e : {e : Slot m n // e ∈ S}, empDist G (p e)) *
           (∏ x : Rest, empDist G (r x))) * f p) =
        ((∏ e : {e : Slot m n // e ∈ S}, empDist G (p e)) * f p) *
          (∑ r : Rest → Fin q, ∏ x : Rest, empDist G (r x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpull, hrest, mul_one]
  exact le_of_eq heq

/-! ### Computable Bitmask `Dnum` Bridge (Fast Kernel Verification for Small `n ≤ 5`) -/

/-- Decidable computable test for `Distinguishable G u v` across all four graph models. -/
def distBool {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (u v : Fin n) : Bool :=
  (u != v) &&
  match m with
  | .undirLoopless =>
      (List.finRange n).any fun k =>
        if huk : ¬ (s(u, k)).IsDiag then
          if hvk : ¬ (s(v, k)).IsDiag then
            match G ⟨s(u, k), huk⟩, G ⟨s(v, k), hvk⟩ with
            | some a, some b => a != b
            | _, _ => false
          else false
        else false
  | .undirLooped =>
      (List.finRange n).any fun k =>
        match G s(u, k), G s(v, k) with
        | some a, some b => a != b
        | _, _ => false
  | .dirLoopless =>
      ((List.finRange n).any fun k =>
        if huk : u ≠ k then
          if hvk : v ≠ k then
            match G ⟨(u, k), huk⟩, G ⟨(v, k), hvk⟩ with
            | some a, some b => a != b
            | _, _ => false
          else false
        else false) ||
      ((List.finRange n).any fun k =>
        if hku : k ≠ u then
          if hkv : k ≠ v then
            match G ⟨(k, u), hku⟩, G ⟨(k, v), hkv⟩ with
            | some a, some b => a != b
            | _, _ => false
          else false
        else false)
  | .dirLooped =>
      ((List.finRange n).any fun k =>
        match G (u, k), G (v, k) with
        | some a, some b => a != b
        | _, _ => false) ||
      ((List.finRange n).any fun k =>
        match G (k, u), G (k, v) with
        | some a, some b => a != b
        | _, _ => false)

theorem distBool_eq_true_iff {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (u v : Fin n) :
    distBool G u v = true ↔ Distinguishable G u v := by
  unfold distBool Distinguishable
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine and_congr Iff.rfl ?_
  cases m with
  | undirLoopless =>
    simp only [List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, hk⟩
      by_cases huk : ¬ (s(u, k)).IsDiag
      · rw [dite_eq_left huk] at hk
        by_cases hvk : ¬ (s(v, k)).IsDiag
        · rw [dite_eq_left hvk] at hk
          cases ha : G ⟨s(u, k), huk⟩ with
          | none => simp [ha] at hk
          | some a =>
            cases hb : G ⟨s(v, k), hvk⟩ with
            | none => simp [ha, hb] at hk
            | some b =>
              simp only [ha, hb, bne_iff_ne, ne_eq] at hk
              exact ⟨k, huk, hvk, a, b, ha, hb, hk⟩
        · rw [dite_eq_right hvk] at hk; cases hk
      · rw [dite_eq_right huk] at hk; cases hk
    · rintro ⟨k, huk, hvk, a, b, ha, hb, hab⟩
      exact ⟨k, by rw [dite_eq_left huk, dite_eq_left hvk, ha, hb]; simpa using hab⟩
  | undirLooped =>
    simp only [List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, hk⟩
      cases ha : G s(u, k) with
      | none => simp [ha] at hk
      | some a =>
        cases hb : G s(v, k) with
        | none => simp [ha, hb] at hk
        | some b =>
          simp only [ha, hb, bne_iff_ne, ne_eq] at hk
          exact ⟨k, a, b, ha, hb, hk⟩
    · rintro ⟨k, a, b, ha, hb, hab⟩
      exact ⟨k, by rw [ha, hb]; simpa using hab⟩
  | dirLoopless =>
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨k, hk⟩
        by_cases huk : u ≠ k
        · rw [dite_eq_left huk] at hk
          by_cases hvk : v ≠ k
          · rw [dite_eq_left hvk] at hk
            cases ha : G ⟨(u, k), huk⟩ with
            | none => simp [ha] at hk
            | some a =>
              cases hb : G ⟨(v, k), hvk⟩ with
              | none => simp [ha, hb] at hk
              | some b =>
                simp only [ha, hb, bne_iff_ne, ne_eq] at hk
                exact ⟨k, huk, hvk, a, b, ha, hb, hk⟩
          · rw [dite_eq_right hvk] at hk; cases hk
        · rw [dite_eq_right huk] at hk; cases hk
      · rintro ⟨k, huk, hvk, a, b, ha, hb, hab⟩
        exact ⟨k, by rw [dite_eq_left huk, dite_eq_left hvk, ha, hb]; simpa using hab⟩
    · constructor
      · rintro ⟨k, hk⟩
        by_cases hku : k ≠ u
        · rw [dite_eq_left hku] at hk
          by_cases hkv : k ≠ v
          · rw [dite_eq_left hkv] at hk
            cases ha : G ⟨(k, u), hku⟩ with
            | none => simp [ha] at hk
            | some a =>
              cases hb : G ⟨(k, v), hkv⟩ with
              | none => simp [ha, hb] at hk
              | some b =>
                simp only [ha, hb, bne_iff_ne, ne_eq] at hk
                exact ⟨k, hku, hkv, a, b, ha, hb, hk⟩
          · rw [dite_eq_right hkv] at hk; cases hk
        · rw [dite_eq_right hku] at hk; cases hk
      · rintro ⟨k, hku, hkv, a, b, ha, hb, hab⟩
        exact ⟨k, by rw [dite_eq_left hku, dite_eq_left hkv, ha, hb]; simpa using hab⟩
  | dirLooped =>
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨k, hk⟩
        cases ha : G (u, k) with
        | none => simp [ha] at hk
        | some a =>
          cases hb : G (v, k) with
          | none => simp [ha, hb] at hk
          | some b =>
            simp only [ha, hb, bne_iff_ne, ne_eq] at hk
            exact ⟨k, a, b, ha, hb, hk⟩
      · rintro ⟨k, a, b, ha, hb, hab⟩
        exact ⟨k, by rw [ha, hb]; simpa using hab⟩
    · constructor
      · rintro ⟨k, hk⟩
        cases ha : G (k, u) with
        | none => simp [ha] at hk
        | some a =>
          cases hb : G (k, v) with
          | none => simp [ha, hb] at hk
          | some b =>
            simp only [ha, hb, bne_iff_ne, ne_eq] at hk
            exact ⟨k, a, b, ha, hb, hk⟩
      · rintro ⟨k, a, b, ha, hb, hab⟩
        exact ⟨k, by rw [ha, hb]; simpa using hab⟩

/-- Fast computable clique number of a boolean adjacency matrix on `Fin n` via bitmasks. -/
def isCliqueMask {n : ℕ} (adj : Fin n → Fin n → Bool) (mask : ℕ) : Bool :=
  (List.finRange n).all fun u =>
    if mask.testBit u.val then
      (List.finRange n).all fun v =>
        if mask.testBit v.val && (u != v) then adj u v else true
    else true

def popcountFin (n : ℕ) (mask : ℕ) : ℕ :=
  ((List.finRange n).filter fun u => mask.testBit u.val).length

def dnumMask {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ :=
  (List.range (2 ^ n)).foldl (fun acc mask =>
    if isCliqueMask adj mask then max acc (popcountFin n mask) else acc) 0

private theorem foldl_max_ge (f : ℕ → ℕ) (L : List ℕ) (init : ℕ) :
    init ≤ L.foldl (fun acc x => max acc (f x)) init := by
  induction L generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init (f a)) (ih (max init (f a)))

private theorem foldl_max_mem_le (f : ℕ → ℕ) (L : List ℕ) (init : ℕ) {x : ℕ} (hx : x ∈ L) :
    f x ≤ L.foldl (fun acc y => max acc (f y)) init := by
  induction L generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_trans (le_max_right init (f x)) (foldl_max_ge f t (max init (f x)))
    · exact ih (max init (f a)) ht

private theorem foldl_max_le (f : ℕ → ℕ) (L : List ℕ) (init k : ℕ)
    (hinit : init ≤ k) (hL : ∀ x ∈ L, f x ≤ k) :
    L.foldl (fun acc y => max acc (f y)) init ≤ k := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (max init (f a)) (max_le hinit (hL a (List.mem_cons_self ..)))
      (fun x hx => hL x (List.mem_cons_of_mem a hx))

private theorem sum_range_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range n, 2 ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private theorem maskOfFinset_lt {n : ℕ} (S : Finset (Fin n)) :
    (∑ i ∈ S, 2 ^ i.val) < 2 ^ n := by
  have hle : ∑ i ∈ S, 2 ^ i.val ≤ ∑ i : Fin n, 2 ^ i.val :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have htot : ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k)]
    exact sum_range_two_pow n
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private theorem testBit_two_pow_add (a x k : ℕ) (hx : x.testBit a = false) :
    (2 ^ a + x).testBit k = (decide (a = k) || x.testBit k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.testBit_eq_decide_div_mod_eq] at hx
  have hx0 : (x / 2 ^ a) % 2 = 0 := by
    have hne : (x / 2 ^ a) % 2 ≠ 1 := of_decide_eq_false hx
    omega
  rcases lt_trichotomy k a with hka | rfl | hak
  · have hpow : 2 ^ a = 2 ^ k * 2 ^ (a - k) := by
      rw [← pow_add]; congr 1; omega
    have hdiv : (2 ^ a + x) / 2 ^ k = 2 ^ (a - k) + x / 2 ^ k := by
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]
    have heven : 2 ^ (a - k) % 2 = 0 := by
      have h1 : 2 ^ (a - k) = 2 * 2 ^ (a - k - 1) := by
        conv_lhs => rw [show a - k = (a - k - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      rw [h1, Nat.mul_mod_right]
    have hne : a ≠ k := by omega
    rw [hdiv, decide_eq_false hne, Bool.false_or, Nat.add_mod, heven, zero_add, Nat.mod_mod]
  · have hdiv : (2 ^ k + x) / 2 ^ k = 1 + x / 2 ^ k := by
      have h1 : 2 ^ k + x = 2 ^ k * 1 + x := by ring
      rw [h1, Nat.mul_add_div (Nat.two_pow_pos k)]
    rw [hdiv, decide_eq_true rfl, Bool.true_or]
    exact decide_eq_true (by omega)
  · have hne : a ≠ k := by omega
    rw [decide_eq_false hne, Bool.false_or]
    have hrem : x % 2 ^ a < 2 ^ a := Nat.mod_lt x (Nat.two_pow_pos a)
    set q := x / 2 ^ a / 2
    have hxq : x / 2 ^ a = 2 * q := by omega
    have hx_decomp : x = 2 ^ (a + 1) * q + x % 2 ^ a := by
      have hdm := Nat.div_add_mod x (2 ^ a)
      rw [hxq] at hdm
      have hpow : 2 ^ (a + 1) = 2 ^ a * 2 := by rw [pow_succ]
      conv_lhs => rw [← hdm]
      rw [hpow]; ring
    have hadd_decomp : 2 ^ a + x = 2 ^ (a + 1) * q + (2 ^ a + x % 2 ^ a) := by linarith
    have hdvd : 2 ^ (a + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rcases hdvd with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      omega
    have h2 : 2 ^ a + x % 2 ^ a < 2 ^ (a + 1) := by
      have : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
      omega
    have hdiv_eq : (2 ^ a + x) / 2 ^ k = x / 2 ^ k := by
      conv_lhs => rw [hadd_decomp, hm]
      conv_rhs => rw [hx_decomp, hm]
      have hq1 : (2 ^ (a + 1) * q + (2 ^ a + x % 2 ^ a)) / (2 ^ (a + 1) * m) = q / m := by
        rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos (a + 1)),
          Nat.div_eq_of_lt h2, add_zero]
      have hq2 : (2 ^ (a + 1) * q + x % 2 ^ a) / (2 ^ (a + 1) * m) = q / m := by
        rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos (a + 1)),
          Nat.div_eq_of_lt (by omega : x % 2 ^ a < 2 ^ (a + 1)), add_zero]
      rw [hq1, hq2]
    rw [hdiv_eq]

/-- Constructive decidability of `Distinguishable` via `distBool`. -/
instance instDecidableDistinguishable {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (u v : Fin n) :
    Decidable (Distinguishable G u v) :=
  decidable_of_iff (distBool G u v = true) (distBool_eq_true_iff G u v)

/-- Exact bridge: `Dnum G = dnumMask (distBool G)` for every finite edge-labeled graph `G`. -/
theorem Dnum_eq_dnumMask {m : GraphModel} {n q : ℕ} (G : LGraph m n q) :
    Dnum G = dnumMask (distBool G) := by
  have hbit : ∀ (S : Finset (Fin n)) (u : Fin n),
      (∑ i ∈ S, 2 ^ i.val).testBit u.val = decide (u ∈ S) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => intro u; simp
    | @insert a S ha ih =>
      intro u
      rw [Finset.sum_insert ha]
      have hfalse : (∑ i ∈ S, 2 ^ i.val).testBit a.val = false := by
        rw [ih a]; exact decide_eq_false ha
      rw [testBit_two_pow_add a.val _ u.val hfalse, ih u]
      by_cases hua : u = a
      · subst hua; simp
      · have hne : a.val ≠ u.val := fun h => hua (Fin.ext h.symm)
        simp [hne, hua]
  let setOfMask : ℕ → Finset (Fin n) := fun mask =>
    Finset.univ.filter fun u : Fin n => mask.testBit u.val = true
  have hpop : ∀ mask : ℕ, popcountFin n mask = (setOfMask mask).card := by
    intro mask
    unfold popcountFin setOfMask
    have hnodup : ((List.finRange n).filter fun u : Fin n => mask.testBit u.val).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext u
    simp
  have hclique_iff : ∀ mask : ℕ,
      isCliqueMask (distBool G) mask = true ↔ (distGraph G).IsClique (setOfMask mask : Set (Fin n)) := by
    intro mask
    unfold isCliqueMask setOfMask
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro h u hu v hv huv
      have hu' : mask.testBit u.val = true := (Finset.mem_filter.mp hu).2
      have hv' : mask.testBit v.val = true := (Finset.mem_filter.mp hv).2
      have h1 := h u
      rw [ite_eq_left hu', List.all_eq_true] at h1
      have h2 := h1 v (List.mem_finRange v)
      have hcond : (mask.testBit v.val && (u != v)) = true := by
        simp [hv', huv]
      rw [ite_eq_left hcond] at h2
      exact (distBool_eq_true_iff G u v).mp h2
    · intro hcl u
      by_cases hu : mask.testBit u.val = true
      · rw [ite_eq_left hu, List.all_eq_true]
        intro v _
        by_cases hcond : (mask.testBit v.val && (u != v)) = true
        · rw [ite_eq_left hcond]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
          have hu' : u ∈ setOfMask mask := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          have hv' : v ∈ setOfMask mask := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1⟩
          exact (distBool_eq_true_iff G u v).mpr (hcl hu' hv' hcond.2)
        · rw [ite_eq_right hcond]
      · rw [ite_eq_right hu]
  -- Now prove equality using foldl_max_mem_le and foldl_max_le
  let f : ℕ → ℕ := fun mask => if isCliqueMask (distBool G) mask then popcountFin n mask else 0
  have hdnum_eq : dnumMask (distBool G) = (List.range (2 ^ n)).foldl (fun acc x => max acc (f x)) 0 := by
    unfold dnumMask
    have hstep : ∀ (L : List ℕ) (init : ℕ),
        L.foldl (fun acc mask => if isCliqueMask (distBool G) mask then max acc (popcountFin n mask) else acc) init =
        L.foldl (fun acc mask => max acc (f mask)) init := by
      intro L
      induction L with
      | nil => intro init; rfl
      | cons a t ih =>
        intro init
        simp only [List.foldl_cons]
        by_cases h : isCliqueMask (distBool G) a = true
        · simp only [h, ↓reduceIte, f]; exact ih _
        · simp only [h, Bool.false_eq_true, ↓reduceIte, f, Nat.max_zero]; exact ih _
    exact hstep _ 0
  rw [hdnum_eq]
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (distGraph G).exists_isNClique_cliqueNum
    let mask := ∑ i ∈ S, 2 ^ i.val
    have hmask_lt : mask ∈ List.range (2 ^ n) := List.mem_range.mpr (maskOfFinset_lt S)
    have hset : setOfMask mask = S := by
      ext u; simp [setOfMask, mask, hbit]
    have hcl : isCliqueMask (distBool G) mask = true := by
      rw [hclique_iff, hset]; exact hS.isClique
    have hfm : f mask = S.card := by simp [f, hcl, hpop, hset]
    calc Dnum G = S.card := hS.card_eq.symm
      _ = f mask := hfm.symm
      _ ≤ (List.range (2 ^ n)).foldl (fun acc x => max acc (f x)) 0 :=
          foldl_max_mem_le f _ 0 hmask_lt
  · refine foldl_max_le f (List.range (2 ^ n)) 0 (Dnum G) (Nat.zero_le _) fun mask _ => ?_
    dsimp [f]
    by_cases h : isCliqueMask (distBool G) mask = true
    · rw [ite_eq_left h, hpop]
      exact ((hclique_iff mask).mp h).card_le_cliqueNum
    · rw [ite_eq_right h]; exact Nat.zero_le _

/-! ### Section 2: Theorem 1(a) - Minimal 4-Vertex Paw and 3-Vertex Looped Witnesses -/

/-- Minimal 4-vertex undirected loopless paw graph:
edges `{0,3}, {1,2}, {1,3}` labeled `0`, `{2,3}` labeled `1`. -/
def pawUndir : LGraph .undirLoopless 4 2 := fun e =>
  if e.1 = s((0 : Fin 4), 3) ∨ e.1 = s((1 : Fin 4), 2) ∨ e.1 = s((1 : Fin 4), 3) then some 0
  else if e.1 = s((2 : Fin 4), 3) then some 1
  else none

/-- Minimal 4-vertex directed loopless paw graph:
edges `(0,3), (1,3), (2,3)` labeled `0`, `(1,2)` labeled `1`. -/
def pawDir : LGraph .dirLoopless 4 2 := fun e =>
  if e.1 = ((0 : Fin 4), 3) ∨ e.1 = ((1 : Fin 4), 3) ∨ e.1 = ((2 : Fin 4), 3) then some 0
  else if e.1 = ((1 : Fin 4), 2) then some 1
  else none

/-- Minimal 3-vertex undirected looped witness:
edges `{1,1}, {2,2}, {0,2}` labeled `0`, `{1,2}` labeled `1`. -/
def looped3v : LGraph .undirLooped 3 2 := fun e =>
  if e = s((1 : Fin 3), 1) ∨ e = s((2 : Fin 3), 2) ∨ e = s((0 : Fin 3), 2) then some 0
  else if e = s((1 : Fin 3), 2) then some 1
  else none

/-- Explicit list of all `2^d` binary vectors `Fin d → Fin 2`, built via `Fin.snoc`. -/
def listFin2Vec : (d : ℕ) → List (Fin d → Fin 2)
  | 0 => [Fin.elim0]
  | d + 1 => (listFin2Vec d).flatMap fun v => [Fin.snoc v 0, Fin.snoc v 1]

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem fin_sum_eq_list_sum {d : ℕ} (f : Fin d → ℕ) :
    (∑ i : Fin d, f i) = ((List.finRange d).map f).sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons,
      List.map_map, ih (fun i => f i.succ)]
    rfl

private theorem sum_fin2_vec (d : ℕ) (g : (Fin d → Fin 2) → ℕ) :
    (∑ v : Fin d → Fin 2, g v) = ((listFin2Vec d).map g).sum := by
  induction d with
  | zero =>
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [listFin2Vec]
    · intro v _ hv; exact (hv (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ d ih =>
    let e : (Fin d → Fin 2) × Fin 2 ≃ (Fin (d + 1) → Fin 2) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun v => (Fin.init v, v (Fin.last d))
        left_inv := fun ⟨v, a⟩ =>
          Prod.ext (funext fun i => by simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
        right_inv := fun v => Fin.snoc_init_self v }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have h2 : ∀ v : Fin d → Fin 2,
        ∑ a : Fin 2, g (e (v, a)) = g (Fin.snoc v 0) + g (Fin.snoc v 1) := fun v => by
      rw [Fin.sum_univ_two]; rfl
    simp_rw [h2]
    rw [ih (fun v => g (Fin.snoc v 0) + g (Fin.snoc v 1)), listFin2Vec, List.map_flatMap,
      list_sum_flatMap]
    exact congrArg List.sum (congrArg (fun f => (listFin2Vec d).map f) (funext fun v => by simp))

private theorem prod_binary_weight {k : ℕ} (p0 p1 : ℝ) (v : Fin k → Fin 2) :
    (∏ i : Fin k, if v i = 0 then p0 else p1) =
    p1 ^ (∑ i : Fin k, (v i).val) * p0 ^ (k - ∑ i : Fin k, (v i).val) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih (fun i => v i.castSucc)]
    have hsum_le : ∑ i : Fin m, (v i.castSucc).val ≤ m := by
      calc ∑ i : Fin m, (v i.castSucc).val
          ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by omega
        _ = m := by simp
    rcases fin2_eq_zero_or_one (v (Fin.last m)) with h | h
    · rw [h]
      have hsub : m + 1 - ∑ i : Fin m, (v i.castSucc).val =
          (m - ∑ i : Fin m, (v i.castSucc).val) + 1 := by omega
      simp only [↓reduceIte, Fin.val_zero, add_zero]
      rw [hsub, pow_succ]
      ring
    · rw [h]
      have hsub : m + 1 - (∑ i : Fin m, (v i.castSucc).val + 1) =
          m - ∑ i : Fin m, (v i.castSucc).val := by omega
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Fin.val_one, hsub, pow_succ]
      ring

/-- Exact rational evaluator for `expectedD G` on any binary graph `G` with `d ≥ 1` edges via
`Dnum_eq_dnumMask`, `listFin2Vec`, and a `d`-element edge enumeration `eIdx`. -/
theorem expectedD_binary {m : GraphModel} {n d : ℕ} (hd : 1 ≤ d) (G : LGraph m n 2)
    (p0 p1 : ℝ) (hp0 : empDist G 0 = p0) (hp1 : empDist G 1 = p1)
    (eIdx : Fin d ≃ {e : Slot m n // e ∈ edgeSet G})
    (S : Fin (d + 1) → ℕ)
    (hS : ∀ k : Fin (d + 1),
      ((listFin2Vec d).map fun v =>
        if ((List.finRange d).map fun i => (v i).val).sum == k.val then
          dnumMask (distBool (relabelGraph G (fun e => v (eIdx.symm e))))
        else 0).sum = S k) :
    expectedD G = ∑ k : Fin (d + 1), (S k : ℝ) * p1 ^ k.val * p0 ^ (d - k.val) := by
  have hne : (edgeSet G).Nonempty := ⟨(eIdx ⟨0, by omega⟩).1, (eIdx ⟨0, by omega⟩).2⟩
  let eFun : (Fin d → Fin 2) ≃ ({e : Slot m n // e ∈ edgeSet G} → Fin 2) :=
    Equiv.arrowCongr eIdx (Equiv.refl (Fin 2))
  unfold expectedD
  rw [ite_eq_left hne, ← Equiv.sum_comp eFun]
  have hprob : ∀ v : Fin d → Fin 2,
      relabelProb G (eFun v) =
      p1 ^ (∑ i : Fin d, (v i).val) * p0 ^ (d - ∑ i : Fin d, (v i).val) := by
    intro v
    unfold relabelProb
    rw [← Equiv.prod_comp eIdx]
    have hterm : ∀ i : Fin d, empDist G (eFun v (eIdx i)) = if v i = 0 then p0 else p1 := by
      intro i
      have hi : eFun v (eIdx i) = v i := by simp [eFun]
      rw [hi]
      rcases fin2_eq_zero_or_one (v i) with h | h <;> simp [h, hp0, hp1]
    rw [Finset.prod_congr rfl fun i _ => hterm i, prod_binary_weight]
  have hrew : ∀ v : Fin d → Fin 2,
      relabelProb G (eFun v) * (Dnum (relabelGraph G (eFun v)) : ℝ) =
      ∑ k : Fin (d + 1),
        ((if (∑ i : Fin d, (v i).val) == k.val then
          dnumMask (distBool (relabelGraph G (fun e => v (eIdx.symm e))))
        else 0 : ℕ) : ℝ) * p1 ^ k.val * p0 ^ (d - k.val) := by
    intro v
    rw [hprob v, Dnum_eq_dnumMask]
    have he : eFun v = fun e => v (eIdx.symm e) := rfl
    rw [he]
    have hsum_le : ∑ i : Fin d, (v i).val ≤ d := by
      calc ∑ i : Fin d, (v i).val
          ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => by omega
        _ = d := by simp
    let k0 : Fin (d + 1) := ⟨∑ i : Fin d, (v i).val, by omega⟩
    rw [Finset.sum_eq_single k0]
    · simp only [k0, beq_self_eq_true, ↓reduceIte]; ring
    · intro k _ hk
      have hne' : ((∑ i : Fin d, (v i).val) == k.val) = false :=
        beq_false_of_ne (fun h => hk (Fin.ext h.symm))
      simp [hne']
    · intro h; exact (h (Finset.mem_univ k0)).elim
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum]
  congr 2
  have hnat : (∑ v : Fin d → Fin 2,
      if (∑ i : Fin d, (v i).val) == k.val then
        dnumMask (distBool (relabelGraph G (fun e => v (eIdx.symm e))))
      else 0) = S k := by
    rw [sum_fin2_vec d]
    have hlist : ((listFin2Vec d).map fun v =>
        if (∑ i : Fin d, (v i).val) == k.val then
          dnumMask (distBool (relabelGraph G (fun e => v (eIdx.symm e))))
        else 0) =
      ((listFin2Vec d).map fun v =>
        if ((List.finRange d).map fun i => (v i).val).sum == k.val then
          dnumMask (distBool (relabelGraph G (fun e => v (eIdx.symm e))))
        else 0) :=
      congrArg (fun f => (listFin2Vec d).map f) (funext fun v => by rw [fin_sum_eq_list_sum])
    rw [hlist]
    exact hS k
  exact_mod_cast hnat

/-- **Theorem 1(a):** Minimal 4-vertex paw counterexamples (both undirected and directed:
`215/128 → 209/125`) and minimal 3-vertex looped counterexample (`7/4 → 1093/625`). -/
theorem theorem1a_minimal_witnesses :
    expectedD pawUndir = 215 / 128 ∧ expectedD (dupVertex pawUndir 0) = 209 / 125 ∧
    expectedD pawDir = 215 / 128 ∧ expectedD (dupVertex pawDir 0) = 209 / 125 ∧
    expectedD looped3v = 7 / 4 ∧ expectedD (dupVertex looped3v 0) = 1093 / 625 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- pawUndir: weight-sum vector [1, 8, 12, 8, 1] -> 215/128
    have hcard : (edgeSet pawUndir).card = 4 := by decide
    have h0 : labelCount pawUndir 0 = 3 := by decide
    have h1 : labelCount pawUndir 1 = 1 := by decide
    let eIdx : Fin 4 ≃ {e : Slot .undirLoopless 4 // e ∈ edgeSet pawUndir} :=
      { toFun := ![⟨⟨s(0, 3), by decide⟩, by decide⟩, ⟨⟨s(1, 2), by decide⟩, by decide⟩,
                   ⟨⟨s(1, 3), by decide⟩, by decide⟩, ⟨⟨s(2, 3), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = s(0, 3) then 0 else if e.1.1 = s(1, 2) then 1
          else if e.1.1 = s(1, 3) then 2 else 3
        left_inv := by decide
        right_inv := by decide }
    rw [expectedD_binary (by omega) pawUndir (3 / 4) (1 / 4)
      (by unfold empDist; rw [hcard, h0]; norm_num)
      (by unfold empDist; rw [hcard, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 8 | 2 => 12 | 3 => 8 | _ => 1) (by decide)]
    rw [Fin.sum_univ_five]
    norm_num
  · -- dupVertex pawUndir 0: weight-sum vector [1, 10, 20, 20, 10, 1] -> 209/125
    let G' := dupVertex pawUndir 0
    have hcard : (edgeSet G').card = 5 := by decide
    have h0 : labelCount G' 0 = 4 := by decide
    have h1 : labelCount G' 1 = 1 := by decide
    let eIdx : Fin 5 ≃ {e : Slot .undirLoopless 5 // e ∈ edgeSet G'} :=
      { toFun := ![⟨⟨s(0, 3), by decide⟩, by decide⟩, ⟨⟨s(4, 3), by decide⟩, by decide⟩,
                   ⟨⟨s(1, 2), by decide⟩, by decide⟩, ⟨⟨s(1, 3), by decide⟩, by decide⟩,
                   ⟨⟨s(2, 3), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = s(0, 3) then 0 else if e.1.1 = s(4, 3) then 1
          else if e.1.1 = s(1, 2) then 2 else if e.1.1 = s(1, 3) then 3 else 4
        left_inv := by decide
        right_inv := by decide }
    change expectedD G' = 209 / 125
    rw [expectedD_binary (by omega) G' (4 / 5) (1 / 5)
      (by unfold empDist; rw [hcard, h0]; norm_num)
      (by unfold empDist; rw [hcard, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 10 | 2 => 20 | 3 => 20 | 4 => 10 | _ => 1) (by decide)]
    rw [Fin.sum_univ_six]
    norm_num
  · -- pawDir: weight-sum vector [1, 8, 12, 8, 1] -> 215/128
    have hcard : (edgeSet pawDir).card = 4 := by decide
    have h0 : labelCount pawDir 0 = 3 := by decide
    have h1 : labelCount pawDir 1 = 1 := by decide
    let eIdx : Fin 4 ≃ {e : Slot .dirLoopless 4 // e ∈ edgeSet pawDir} :=
      { toFun := ![⟨⟨(0, 3), by decide⟩, by decide⟩, ⟨⟨(1, 3), by decide⟩, by decide⟩,
                   ⟨⟨(2, 3), by decide⟩, by decide⟩, ⟨⟨(1, 2), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = (0, 3) then 0 else if e.1.1 = (1, 3) then 1
          else if e.1.1 = (2, 3) then 2 else 3
        left_inv := by decide
        right_inv := by decide }
    rw [expectedD_binary (by omega) pawDir (3 / 4) (1 / 4)
      (by unfold empDist; rw [hcard, h0]; norm_num)
      (by unfold empDist; rw [hcard, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 8 | 2 => 12 | 3 => 8 | _ => 1) (by decide)]
    rw [Fin.sum_univ_five]
    norm_num
  · -- dupVertex pawDir 0: weight-sum vector [1, 10, 20, 20, 10, 1] -> 209/125
    let G' := dupVertex pawDir 0
    have hcard : (edgeSet G').card = 5 := by decide
    have h0 : labelCount G' 0 = 4 := by decide
    have h1 : labelCount G' 1 = 1 := by decide
    let eIdx : Fin 5 ≃ {e : Slot .dirLoopless 5 // e ∈ edgeSet G'} :=
      { toFun := ![⟨⟨(0, 3), by decide⟩, by decide⟩, ⟨⟨(4, 3), by decide⟩, by decide⟩,
                   ⟨⟨(1, 3), by decide⟩, by decide⟩, ⟨⟨(2, 3), by decide⟩, by decide⟩,
                   ⟨⟨(1, 2), by decide⟩, by decide⟩]
        invFun := fun e =>
          if e.1.1 = (0, 3) then 0 else if e.1.1 = (4, 3) then 1
          else if e.1.1 = (1, 3) then 2 else if e.1.1 = (2, 3) then 3 else 4
        left_inv := by decide
        right_inv := by decide }
    change expectedD G' = 209 / 125
    rw [expectedD_binary (by omega) G' (4 / 5) (1 / 5)
      (by unfold empDist; rw [hcard, h0]; norm_num)
      (by unfold empDist; rw [hcard, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 10 | 2 => 20 | 3 => 20 | 4 => 10 | _ => 1) (by decide)]
    rw [Fin.sum_univ_six]
    norm_num
  · -- looped3v: weight-sum vector [1, 8, 14, 8, 1] -> 7/4
    have hcard : (edgeSet looped3v).card = 4 := by decide
    have h0 : labelCount looped3v 0 = 3 := by decide
    have h1 : labelCount looped3v 1 = 1 := by decide
    let eIdx : Fin 4 ≃ {e : Slot .undirLooped 3 // e ∈ edgeSet looped3v} :=
      { toFun := ![⟨s(1, 1), by decide⟩, ⟨s(2, 2), by decide⟩,
                   ⟨s(0, 2), by decide⟩, ⟨s(1, 2), by decide⟩]
        invFun := fun e =>
          if e.1 = s(1, 1) then 0 else if e.1 = s(2, 2) then 1
          else if e.1 = s(0, 2) then 2 else 3
        left_inv := by decide
        right_inv := by decide }
    rw [expectedD_binary (by omega) looped3v (3 / 4) (1 / 4)
      (by unfold empDist; rw [hcard, h0]; norm_num)
      (by unfold empDist; rw [hcard, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 8 | 2 => 14 | 3 => 8 | _ => 1) (by decide)]
    rw [Fin.sum_univ_five]
    norm_num
  · -- dupVertex looped3v 0: weight-sum vector [1, 10, 23, 23, 10, 1] -> 1093/625
    let G' := dupVertex looped3v 0
    have hcard : (edgeSet G').card = 5 := by decide
    have h0 : labelCount G' 0 = 4 := by decide
    have h1 : labelCount G' 1 = 1 := by decide
    let eIdx : Fin 5 ≃ {e : Slot .undirLooped 4 // e ∈ edgeSet G'} :=
      { toFun := ![⟨s(1, 1), by decide⟩, ⟨s(2, 2), by decide⟩,
                   ⟨s(0, 2), by decide⟩, ⟨s(1, 2), by decide⟩, ⟨s(3, 2), by decide⟩]
        invFun := fun e =>
          if e.1 = s(1, 1) then 0 else if e.1 = s(2, 2) then 1
          else if e.1 = s(0, 2) then 2 else if e.1 = s(1, 2) then 3 else 4
        left_inv := by decide
        right_inv := by decide }
    change expectedD G' = 1093 / 625
    rw [expectedD_binary (by omega) G' (4 / 5) (1 / 5)
      (by unfold empDist; rw [hcard, h0]; norm_num)
      (by unfold empDist; rw [hcard, h1]; norm_num)
      eIdx (fun i => match i.val with | 0 => 1 | 1 => 10 | 2 => 23 | 3 => 23 | 4 => 10 | _ => 1) (by decide)]
    rw [Fin.sum_univ_six]
    norm_num

/-! ### Section 3: Theorem 1(b) - Balanced Witness `K_6 ⊔ K_{1,45} ⊔ 30 K_2` via Exact `K_6` Partition Algebra -/

/-- Binary edge-coloring of `K_6` viewed as an undirected loopless labeled graph. -/
def k6Graph (c : Slot .undirLoopless 6 → Fin 2) : LGraph .undirLoopless 6 2 :=
  fun e => some (c e)

/-- Indistinguishability relation on `K_6`: `u ~ v` iff `u = v` or `u, v` are indistinguishable. -/
def k6Equiv (c : Slot .undirLoopless 6 → Fin 2) (u v : Fin 6) : Prop :=
  u = v ∨ ¬ Distinguishable (k6Graph c) u v

instance instDecidableK6Equiv (c : Slot .undirLoopless 6 → Fin 2) (u v : Fin 6) :
    Decidable (k6Equiv c u v) := by
  unfold k6Equiv; infer_instance

theorem k6Equiv_iff_edges (c : Slot .undirLoopless 6 → Fin 2) (u v : Fin 6) :
    k6Equiv c u v ↔
      ∀ k : Fin 6, (huk : ¬ (s(u, k)).IsDiag) → (hvk : ¬ (s(v, k)).IsDiag) →
        c ⟨s(u, k), huk⟩ = c ⟨s(v, k), hvk⟩ := by
  constructor
  · rintro (rfl | hnd) k huk hvk
    · rfl
    · by_contra hne
      have huv : u ≠ v := fun h => hne (by subst h; rfl)
      exact hnd ⟨huv, k, huk, hvk, c ⟨s(u, k), huk⟩, c ⟨s(v, k), hvk⟩, rfl, rfl, hne⟩
  · intro hall
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      rintro ⟨_, k, huk, hvk, a, b, ha, hb, hab⟩
      simp only [k6Graph, Option.some.injEq] at ha hb
      exact hab (ha.symm.trans ((hall k huk hvk).trans hb))

/-- Indistinguishability on `K_6` is an equivalence relation! -/
theorem k6Equiv_equivalence (c : Slot .undirLoopless 6 → Fin 2) :
    Equivalence (k6Equiv c) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · rintro u v (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr fun hd => h (distinguishable_symm _ hd)
  · intro u v w huv hvw
    rw [k6Equiv_iff_edges] at huv hvw ⊢
    intro k huk hwk
    by_cases hkv : k = v
    · subst hkv
      by_cases huw : u = w
      · subst huw; rfl
      · have hkw : ¬ (s(k, w)).IsDiag :=
          Sym2.mk_isDiag_iff.not.mpr (Ne.symm (Sym2.mk_isDiag_iff.not.mp hwk))
        have hku : ¬ (s(k, u)).IsDiag :=
          Sym2.mk_isDiag_iff.not.mpr (Ne.symm (Sym2.mk_isDiag_iff.not.mp huk))
        have h1 : c ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr huw⟩ =
            c ⟨s(k, w), hkw⟩ := huv w (Sym2.mk_isDiag_iff.not.mpr huw) hkw
        have h2 : c ⟨s(k, u), hku⟩ =
            c ⟨s(w, u), Sym2.mk_isDiag_iff.not.mpr (Ne.symm huw)⟩ :=
          hvw u hku (Sym2.mk_isDiag_iff.not.mpr (Ne.symm huw))
        have hs1 : (⟨s(k, u), hku⟩ : Slot .undirLoopless 6) = ⟨s(u, k), huk⟩ :=
          Subtype.ext Sym2.eq_swap
        have hs2 : (⟨s(w, u), Sym2.mk_isDiag_iff.not.mpr (Ne.symm huw)⟩ :
            Slot .undirLoopless 6) = ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr huw⟩ :=
          Subtype.ext Sym2.eq_swap
        have hs3 : (⟨s(k, w), hkw⟩ : Slot .undirLoopless 6) = ⟨s(w, k), hwk⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [hs1, hs2] at h2
        rw [← hs3]
        exact h2.trans h1
    · have hvk : ¬ (s(v, k)).IsDiag := Sym2.mk_isDiag_iff.not.mpr (Ne.symm hkv)
      exact (huv k huk hvk).trans (hvw k hvk hwk)

/-- Equivalence-class partition `P(c)` of `Fin 6` induced by `k6Equiv c`. -/
noncomputable def k6Part (c : Slot .undirLoopless 6 → Fin 2) : Finset (Finset (Fin 6)) := by
  classical
  exact Finset.univ.image fun u : Fin 6 => Finset.univ.filter fun v : Fin 6 => k6Equiv c u v

theorem k6Part_mem_iff (c : Slot .undirLoopless 6 → Fin 2) {B : Finset (Fin 6)}
    (hB : B ∈ k6Part c) {u v : Fin 6} (hu : u ∈ B) :
    v ∈ B ↔ k6Equiv c u v := by
  classical
  unfold k6Part at hB
  rcases Finset.mem_image.mp hB with ⟨w, _, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  have heq := k6Equiv_equivalence c
  exact ⟨fun hwv => heq.trans (heq.symm hu) hwv, fun huv => heq.trans hu huv⟩

theorem k6Part_pairwise_disjoint (c : Slot .undirLoopless 6 → Fin 2) :
    Set.PairwiseDisjoint (k6Part c : Set (Finset (Fin 6))) id := by
  classical
  intro B₁ hB₁ B₂ hB₂ hne
  change Disjoint B₁ B₂
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  apply hne
  ext v
  rw [k6Part_mem_iff c hB₁ hu1, k6Part_mem_iff c hB₂ hu2]

theorem k6Part_biUnion_eq_univ (c : Slot .undirLoopless 6 → Fin 2) :
    (k6Part c).biUnion id = Finset.univ := by
  classical
  ext u
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  refine ⟨Finset.univ.filter (fun v => k6Equiv c u v), ?_, ?_⟩
  · unfold k6Part
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (k6Equiv_equivalence c).refl u⟩

theorem k6Part_sum_card (c : Slot .undirLoopless 6 → Fin 2) :
    ∑ B ∈ k6Part c, B.card = 6 := by
  have h := Finset.card_biUnion (s := k6Part c) (t := id) (k6Part_pairwise_disjoint c)
  rw [k6Part_biUnion_eq_univ c] at h
  simpa using h.symm

theorem k6Part_nonempty_block (c : Slot .undirLoopless 6 → Fin 2) {B : Finset (Fin 6)}
    (hB : B ∈ k6Part c) : B.Nonempty := by
  classical
  unfold k6Part at hB
  rcases Finset.mem_image.mp hB with ⟨u, _, rfl⟩
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (k6Equiv_equivalence c).refl u⟩⟩

/-- Exact characterization: for every binary coloring of `K_6`, `Dnum (k6Graph c) = |k6Part c|`. -/
theorem Dnum_k6Graph_eq_card_part (c : Slot .undirLoopless 6 → Fin 2) :
    Dnum (k6Graph c) = (k6Part c).card := by
  classical
  apply le_antisymm
  · unfold Dnum
    obtain ⟨S, hS⟩ := (distGraph (k6Graph c)).exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    let f : Fin 6 → Finset (Fin 6) := fun u => Finset.univ.filter fun v => k6Equiv c u v
    have hsub : S.image f ⊆ k6Part c := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨u, _, rfl⟩
      unfold k6Part
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    have hinj : Set.InjOn f (S : Set (Fin 6)) := by
      intro u hu v hv heq
      by_contra huv
      have hdist : Distinguishable (k6Graph c) u v := hS.isClique hu hv huv
      have hv_in : v ∈ f u := by
        rw [heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (k6Equiv_equivalence c).refl v⟩
      rcases (Finset.mem_filter.mp hv_in).2 with rfl | hnd
      · exact huv rfl
      · exact hnd hdist
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (k6Part c).card := Finset.card_le_card hsub
  · let pick : {B : Finset (Fin 6) // B ∈ k6Part c} → Fin 6 :=
      fun B => (k6Part_nonempty_block c B.2).choose
    have hpick_mem : ∀ B : {B : Finset (Fin 6) // B ∈ k6Part c}, pick B ∈ B.1 :=
      fun B => (k6Part_nonempty_block c B.2).choose_spec
    have hpick_inj : Function.Injective pick := by
      intro B₁ B₂ heq
      apply Subtype.ext
      by_contra hne
      have hdisj := k6Part_pairwise_disjoint c B₁.2 B₂.2 hne
      exact Finset.disjoint_left.mp hdisj (hpick_mem B₁) (heq ▸ hpick_mem B₂)
    let U : Finset (Fin 6) := Finset.univ.image pick
    have hcl : (distGraph (k6Graph c)).IsClique (U : Set (Fin 6)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, U] at hx hy
      rcases hx with ⟨B₁, rfl⟩
      rcases hy with ⟨B₂, rfl⟩
      have hBne : B₁ ≠ B₂ := fun h => hxy (congrArg pick h)
      by_contra hnd
      have heq : k6Equiv c (pick B₁) (pick B₂) := Or.inr hnd
      have hmem2 : pick B₂ ∈ B₁.1 := (k6Part_mem_iff c B₁.2 (hpick_mem B₁)).mpr heq
      have hdisj := k6Part_pairwise_disjoint c B₁.2 B₂.2 (fun h => hBne (Subtype.ext h))
      exact Finset.disjoint_left.mp hdisj hmem2 (hpick_mem B₂)
    calc (k6Part c).card = Fintype.card {B : Finset (Fin 6) // B ∈ k6Part c} := (Fintype.card_coe _).symm
      _ = U.card := by rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
      _ ≤ Dnum (k6Graph c) := hcl.card_le_cliqueNum

/-- Predicate: `S` lies inside a single `k6Equiv c` equivalence class. -/
def IsK6Block (c : Slot .undirLoopless 6 → Fin 2) (S : Finset (Fin 6)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, k6Equiv c u v

instance instDecidableIsK6Block (c : Slot .undirLoopless 6 → Fin 2) (S : Finset (Fin 6)) :
    Decidable (IsK6Block c S) := by
  unfold IsK6Block; infer_instance

theorem isK6Block_iff_exists_part (c : Slot .undirLoopless 6 → Fin 2) {S : Finset (Fin 6)}
    (hne : S.Nonempty) :
    IsK6Block c S ↔ ∃ B ∈ k6Part c, S ⊆ B := by
  constructor
  · intro hS
    obtain ⟨u, hu⟩ := hne
    have hmem : u ∈ (k6Part c).biUnion id := by rw [k6Part_biUnion_eq_univ]; exact Finset.mem_univ u
    rcases Finset.mem_biUnion.mp hmem with ⟨B, hB, huB⟩
    refine ⟨B, hB, fun v hv => (k6Part_mem_iff c hB huB).mpr (hS u hu v hv)⟩
  · rintro ⟨B, hB, hsub⟩ u hu v hv
    exact (k6Part_mem_iff c hB (hsub hu)).mp (hsub hv)

/-- Universal product formula for the probability that an i.i.d. binary coloring `c : E → Fin 2`
is constant on every block of a disjoint partition `G` of `E`. -/
theorem bernoulli_const_on_partition {E : Type*} [Fintype E] [DecidableEq E]
    (G : Finset (Finset E)) (hdisj : Set.PairwiseDisjoint (G : Set (Finset E)) id)
    (hcov : G.biUnion id = Finset.univ) (hpos : ∀ g ∈ G, g.Nonempty)
    (w : Fin 2 → ℝ) :
    (∑ c : E → Fin 2,
      if ∀ g ∈ G, ∃ a : Fin 2, ∀ e ∈ g, c e = a then ∏ e : E, w (c e) else 0) =
    ∏ g ∈ G, (w 0 ^ g.card + w 1 ^ g.card) := by
  classical
  -- Bijection between constant-on-G colorings and maps G → Fin 2
  let Good := Finset.univ.filter fun c : E → Fin 2 => ∀ g ∈ G, ∃ a : Fin 2, ∀ e ∈ g, c e = a
  have hsum_good :
      (∑ c : E → Fin 2,
        if ∀ g ∈ G, ∃ a : Fin 2, ∀ e ∈ g, c e = a then ∏ e : E, w (c e) else 0) =
      ∑ c ∈ Good, ∏ e : E, w (c e) := by
    rw [Finset.sum_filter]
  rw [hsum_good]
  -- For each e : E, there is a unique g ∈ G containing e
  have hex_blk : ∀ e : E, ∃ g ∈ G, e ∈ g := fun e => by
    have : e ∈ G.biUnion id := by rw [hcov]; exact Finset.mem_univ e
    exact Finset.mem_biUnion.mp this
  let blkOf : E → {g : Finset E // g ∈ G} := fun e =>
    ⟨(hex_blk e).choose, (hex_blk e).choose_spec.1⟩
  have hmem_blkOf : ∀ e : E, e ∈ (blkOf e).1 := fun e => (hex_blk e).choose_spec.2
  have hblkOf_eq : ∀ {g : Finset E} (hg : g ∈ G) {e : E} (he : e ∈ g), blkOf e = ⟨g, hg⟩ := by
    intro g hg e he
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj (blkOf e).2 hg hne) (hmem_blkOf e) he
  let toCol : ({g : Finset E // g ∈ G} → Fin 2) → (E → Fin 2) := fun φ e => φ (blkOf e)
  have hbij :
      (∑ c ∈ Good, ∏ e : E, w (c e)) =
      ∑ φ : {g : Finset E // g ∈ G} → Fin 2, ∏ g : {g : Finset E // g ∈ G}, w (φ g) ^ g.1.card := by
    symm
    refine Finset.sum_bij (fun φ _ => toCol φ) ?_ ?_ ?_ ?_
    · intro φ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g hg => ⟨φ ⟨g, hg⟩, fun e he => ?_⟩⟩
      simp [toCol, hblkOf_eq hg he]
    · intro φ₁ _ φ₂ _ heq
      funext ⟨g, hg⟩
      obtain ⟨e, he⟩ := hpos g hg
      have h1 := congrFun heq e
      simpa [toCol, hblkOf_eq hg he] using h1
    · intro c hc
      have hgood := (Finset.mem_filter.mp hc).2
      refine ⟨fun g => (hgood g.1 g.2).choose, Finset.mem_univ _, ?_⟩
      funext e
      have hspec := (hgood (blkOf e).1 (blkOf e).2).choose_spec
      exact (hspec e (hmem_blkOf e)).symm
    · intro φ _
      have hprod : ∏ e : E, w (toCol φ e) = ∏ g ∈ G, ∏ e ∈ g, w (toCol φ e) := by
        have h1 : ∏ e ∈ G.biUnion id, w (toCol φ e) = ∏ g ∈ G, ∏ e ∈ g, w (toCol φ e) :=
          Finset.prod_biUnion hdisj
        rwa [hcov] at h1
      rw [hprod, ← Finset.prod_attach G]
      refine Finset.prod_congr rfl fun g _ => ?_
      have hconst : ∀ e ∈ g.1, w (toCol φ e) = w (φ g) := fun e he => by
        simp [toCol, hblkOf_eq g.2 he]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hps := Fintype.prod_sum (fun (g : {g : Finset E // g ∈ G}) (a : Fin 2) => w a ^ g.1.card)
  rw [hbij, ← hps, ← Finset.prod_attach G]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [Fin.sum_univ_two]

/-- For any vertex partition `P` of `Fin 6`, `c` respects `P` (every block of `P` is a `k6Equiv`
block) iff `c` is constant on every intra-block and inter-block edge group induced by `P`. -/
def k6EdgeGroups (P : Finset (Finset (Fin 6))) : Finset (Finset (Slot .undirLoopless 6)) :=
  let f : Slot .undirLoopless 6 → Sym2 (Finset (Fin 6)) := fun e =>
    e.1.map fun u => (P.filter fun B => u ∈ B).biUnion id
  (Finset.univ.image f).image fun tag =>
    Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag

theorem k6_prob_respects_part (P : Finset (Finset (Fin 6)))
    (hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin 6))) id)
    (hcov : P.biUnion id = Finset.univ)
    (w : Fin 2 → ℝ) :
    (∑ c : Slot .undirLoopless 6 → Fin 2,
      if (∀ B ∈ P, IsK6Block c B) then ∏ e : Slot .undirLoopless 6, w (c e) else 0) =
    ∏ g ∈ k6EdgeGroups P, (w 0 ^ g.card + w 1 ^ g.card) := by
  classical
  -- Map each vertex u to its unique block B(u) ∈ P
  have hblk_uniq : ∀ u : Fin 6, ∀ B ∈ P, u ∈ B → (P.filter fun C => u ∈ C).biUnion id = B := by
    intro u B hB huB
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
    constructor
    · rintro ⟨C, ⟨hC, huC⟩, hxC⟩
      have hCB : C = B := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hC hB hne) huC huB
      rwa [← hCB]
    · intro hxB
      exact ⟨B, ⟨hB, huB⟩, hxB⟩
  have hex_u : ∀ u : Fin 6, ∃ B ∈ P, u ∈ B := fun u => by
    have : u ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ u
    exact Finset.mem_biUnion.mp this
  let blk : Fin 6 → Finset (Fin 6) := fun u => (P.filter fun C => u ∈ C).biUnion id
  have hblk_mem : ∀ u : Fin 6, blk u ∈ P ∧ u ∈ blk u := fun u => by
    obtain ⟨B, hB, huB⟩ := hex_u u
    rw [show blk u = B from hblk_uniq u B hB huB]
    exact ⟨hB, huB⟩
  have hblk_eq_iff : ∀ u v : Fin 6, blk u = blk v ↔ ∃ B ∈ P, u ∈ B ∧ v ∈ B := by
    intro u v
    constructor
    · intro heq
      exact ⟨blk u, (hblk_mem u).1, (hblk_mem u).2, heq ▸ (hblk_mem v).2⟩
    · rintro ⟨B, hB, hu, hv⟩
      dsimp only [blk]
      rw [hblk_uniq u B hB hu, hblk_uniq v B hB hv]
  let f : Slot .undirLoopless 6 → Sym2 (Finset (Fin 6)) := fun e => e.1.map blk
  have hcond_iff : ∀ c : Slot .undirLoopless 6 → Fin 2,
      (∀ B ∈ P, IsK6Block c B) ↔
        ∀ g ∈ k6EdgeGroups P, ∃ a : Fin 2, ∀ e ∈ g, c e = a := by
    intro c
    constructor
    · intro hP g hg
      unfold k6EdgeGroups at hg
      rcases Finset.mem_image.mp hg with ⟨tag, htag, rfl⟩
      rcases Finset.mem_image.mp htag with ⟨e0, _, rfl⟩
      refine ⟨c e0, fun e he => ?_⟩
      have hf : f e = f e0 := (Finset.mem_filter.mp he).2
      rcases e with ⟨s, hs⟩
      rcases e0 with ⟨s0, hs0⟩
      induction s using Sym2.ind with
      | _ u₁ v₁ =>
        induction s0 using Sym2.ind with
        | _ u₂ v₂ =>
          have huv1 : u₁ ≠ v₁ := Sym2.mk_isDiag_iff.not.mp hs
          have huv2 : u₂ ≠ v₂ := Sym2.mk_isDiag_iff.not.mp hs0
          simp only [f, Sym2.map_mk, Sym2.eq_iff] at hf
          have hstep : ∀ x y z : Fin 6, blk x = blk y → (hxz : ¬ (s(x, z)).IsDiag) →
              (hyz : ¬ (s(y, z)).IsDiag) → c ⟨s(x, z), hxz⟩ = c ⟨s(y, z), hyz⟩ := by
            intro x y z hxy hxz hyz
            rcases (hblk_eq_iff x y).mp hxy with ⟨B, hB, hxB, hyB⟩
            exact (k6Equiv_iff_edges c x y).mp (hP B hB x hxB y hyB) z hxz hyz
          have hmatch : ∀ x₁ y₁ x₂ y₂ : Fin 6, blk x₁ = blk x₂ → blk y₁ = blk y₂ →
              (h1 : ¬ (s(x₁, y₁)).IsDiag) → (h2 : ¬ (s(x₂, y₂)).IsDiag) →
              c ⟨s(x₁, y₁), h1⟩ = c ⟨s(x₂, y₂), h2⟩ := by
            intro x₁ y₁ x₂ y₂ hx hy h1 h2
            have hne1 : x₁ ≠ y₁ := Sym2.mk_isDiag_iff.not.mp h1
            have hne2 : x₂ ≠ y₂ := Sym2.mk_isDiag_iff.not.mp h2
            by_cases h12 : x₁ = y₂
            · subst h12
              by_cases h21 : y₁ = x₂
              · subst h21; congr 1; exact Subtype.ext Sym2.eq_swap
              · have hmid : ¬ (s(y₁, x₂)).IsDiag := Sym2.mk_isDiag_iff.not.mpr h21
                have hs2 : (⟨s(x₂, x₁), h2⟩ : Slot .undirLoopless 6) =
                    ⟨s(x₁, x₂), Sym2.mk_isDiag_iff.not.mpr hne2.symm⟩ := Subtype.ext Sym2.eq_swap
                have hblk_all : blk y₁ = blk x₁ := hy
                have hc1 : c ⟨s(x₁, y₁), h1⟩ = c ⟨s(x₂, y₁), Sym2.mk_isDiag_iff.not.mpr (Ne.symm h21)⟩ :=
                  hstep x₁ x₂ y₁ hx h1 (Sym2.mk_isDiag_iff.not.mpr (Ne.symm h21))
                have hc2 : c ⟨s(y₁, x₂), hmid⟩ = c ⟨s(x₁, x₂), Sym2.mk_isDiag_iff.not.mpr hne2.symm⟩ :=
                  hstep y₁ x₁ x₂ hblk_all hmid (Sym2.mk_isDiag_iff.not.mpr hne2.symm)
                have hsw : (⟨s(x₂, y₁), Sym2.mk_isDiag_iff.not.mpr (Ne.symm h21)⟩ :
                    Slot .undirLoopless 6) = ⟨s(y₁, x₂), hmid⟩ := Subtype.ext Sym2.eq_swap
                rw [hc1, hsw, hc2, ← hs2]
            · have hmid : ¬ (s(x₁, y₂)).IsDiag := Sym2.mk_isDiag_iff.not.mpr h12
              have hmid' : ¬ (s(y₂, x₁)).IsDiag := Sym2.mk_isDiag_iff.not.mpr (Ne.symm h12)
              have hc1 : c ⟨s(y₁, x₁), Sym2.mk_isDiag_iff.not.mpr hne1.symm⟩ =
                  c ⟨s(y₂, x₁), hmid'⟩ := hstep y₁ y₂ x₁ hy _ hmid'
              have hc2 : c ⟨s(x₁, y₂), hmid⟩ = c ⟨s(x₂, y₂), h2⟩ := hstep x₁ x₂ y₂ hx hmid h2
              have hs1 : (⟨s(x₁, y₁), h1⟩ : Slot .undirLoopless 6) =
                  ⟨s(y₁, x₁), Sym2.mk_isDiag_iff.not.mpr hne1.symm⟩ := Subtype.ext Sym2.eq_swap
              have hs2 : (⟨s(y₂, x₁), hmid'⟩ : Slot .undirLoopless 6) = ⟨s(x₁, y₂), hmid⟩ :=
                Subtype.ext Sym2.eq_swap
              rw [hs1, hc1, hs2, hc2]
          rcases hf with ⟨hu, hv⟩ | ⟨huv, hvu⟩
          · exact hmatch u₁ v₁ u₂ v₂ hu hv hs hs0
          · have hs' : (⟨s(v₁, u₁), Sym2.mk_isDiag_iff.not.mpr huv1.symm⟩ : Slot .undirLoopless 6) =
                ⟨s(u₁, v₁), hs⟩ := Subtype.ext Sym2.eq_swap
            rw [← hs']
            exact hmatch v₁ u₁ u₂ v₂ hvu huv _ hs0
    · intro hG B hB u hu v hv
      rw [k6Equiv_iff_edges]
      intro k huk hvk
      have hbuv : blk u = blk v := (hblk_eq_iff u v).mpr ⟨B, hB, hu, hv⟩
      let e1 : Slot .undirLoopless 6 := ⟨s(u, k), huk⟩
      let e2 : Slot .undirLoopless 6 := ⟨s(v, k), hvk⟩
      have hfeq : f e1 = f e2 := by
        simp [f, e1, e2, Sym2.map_mk, hbuv]
      let g := Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = f e1
      have hg_mem : g ∈ k6EdgeGroups P := by
        unfold k6EdgeGroups
        exact Finset.mem_image.mpr ⟨f e1, Finset.mem_image.mpr ⟨e1, Finset.mem_univ _, rfl⟩, rfl⟩
      rcases hG g hg_mem with ⟨a, ha⟩
      have h1 : c e1 = a := ha e1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      have h2 : c e2 = a := ha e2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq.symm⟩)
      exact h1.trans h2.symm
  simp_rw [hcond_iff]
  refine bernoulli_const_on_partition (k6EdgeGroups P) ?_ ?_ ?_ w
  · intro g₁ hg₁ g₂ hg₂ hne
    unfold k6EdgeGroups at hg₁ hg₂
    rcases Finset.mem_image.mp hg₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hg₂ with ⟨t₂, _, rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he1 he2
    have ht1 : f e = t₁ := (Finset.mem_filter.mp he1).2
    have ht2 : f e = t₂ := (Finset.mem_filter.mp he2).2
    have hteq : t₁ = t₂ := ht1.symm.trans ht2
    exact hne (by subst hteq; rfl)
  · ext e
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    refine ⟨Finset.univ.filter fun e' => f e' = f e, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    unfold k6EdgeGroups
    exact Finset.mem_image.mpr ⟨f e, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩, rfl⟩
  · intro g hg
    unfold k6EdgeGroups at hg
    rcases Finset.mem_image.mp hg with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨e, _, rfl⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Exact probability `P_p(∀ B ∈ P, IsK6Block c B)` for any partition `P` of `Fin 6`. -/
private theorem k6_prob_canon (P : Finset (Finset (Fin 6)))
    (hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin 6))) id)
    (hcov : P.biUnion id = Finset.univ)
    (p : ℝ) :
    (∑ c : Slot .undirLoopless 6 → Fin 2,
      if (∀ B ∈ P, IsK6Block c B) then
        ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0) =
    ∏ g ∈ k6EdgeGroups P, ((1 - p) ^ g.card + p ^ g.card) := by
  simpa using k6_prob_respects_part P hdisj hcov (fun a => if a = 0 then 1 - p else p)

/-- Exact tag-indexed product formula for `k6EdgeGroups P` on any partition `P` of `Fin 6`. -/
private theorem k6EdgeGroups_prod_tags (P : Finset (Finset (Fin 6))) (p : ℝ) :
    let blk : Fin 6 → Finset (Fin 6) := fun u => (P.filter fun B => u ∈ B).biUnion id
    let f : Slot .undirLoopless 6 → Sym2 (Finset (Fin 6)) := fun e => e.1.map blk
    (∏ g ∈ k6EdgeGroups P, ((1 - p) ^ g.card + p ^ g.card)) =
    ∏ tag ∈ Finset.univ.image f,
      ((1 - p) ^ (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag).card +
        p ^ (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag).card) := by
  intro blk f
  unfold k6EdgeGroups
  rw [Finset.prod_image]
  intro t₁ ht₁ t₂ ht₂ heq
  rcases Finset.mem_image.mp ht₁ with ⟨e₁, _, rfl⟩
  have hm1 : e₁ ∈ Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = f e₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  dsimp only [f, blk] at hm1 heq ⊢
  rw [heq] at hm1
  exact (Finset.mem_filter.mp hm1).2

private theorem k6_blk_uniq (P : Finset (Finset (Fin 6)))
    (hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin 6))) id)
    {u : Fin 6} {B : Finset (Fin 6)} (hB : B ∈ P) (hu : u ∈ B) :
    (P.filter fun C => u ∈ C).biUnion id = B := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨C, ⟨hC, huC⟩, hxC⟩
    have hCB : C = B := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hC hB hne) huC hu
    rwa [← hCB]
  · intro hxB
    exact ⟨B, ⟨hB, hu⟩, hxB⟩

/-- Fiber cardinality of an intra-block tag `s(B, B)` is `B.card.choose 2`. -/
private theorem k6_fiber_card_diag (P : Finset (Finset (Fin 6)))
    (hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin 6))) id)
    (hcov : P.biUnion id = Finset.univ)
    {B : Finset (Fin 6)} (hB : B ∈ P) :
    let blk : Fin 6 → Finset (Fin 6) := fun u => (P.filter fun C => u ∈ C).biUnion id
    (Finset.univ.filter fun e : Slot .undirLoopless 6 => e.1.map blk = s(B, B)).card =
      B.card.choose 2 := by
  intro blk
  have hmem_blk : ∀ u : Fin 6, blk u = B → u ∈ B := by
    intro u hub
    have hu : u ∈ P.biUnion id := hcov ▸ Finset.mem_univ u
    rcases Finset.mem_biUnion.mp hu with ⟨C, hCP, huC⟩
    have hC : blk u = C := k6_blk_uniq P hdisj hCP huC
    rw [hC] at hub
    exact hub ▸ huC
  have hbij : (Finset.univ.filter fun e : Slot .undirLoopless 6 => e.1.map blk = s(B, B)).card =
      (Finset.powersetCard 2 B).card := by
    refine Finset.card_bij (fun e _ => e.1.toFinset) ?_ ?_ ?_
    · intro ⟨s, hs⟩ he
      have hf : s.map blk = s(B, B) := (Finset.mem_filter.mp he).2
      induction s using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
        rw [Sym2.map_mk, Sym2.eq_iff] at hf
        have hbu : blk u = B := by rcases hf with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hbv : blk v = B := by rcases hf with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        have hto : s(u, v).toFinset = {u, v} := by
          ext x; simp [Sym2.mem_iff]
        rw [hto, Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair huv⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hmem_blk x hbu
        · rw [Finset.mem_singleton.mp hx2]; exact hmem_blk v hbv
    · intro ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ heq
      apply Subtype.ext
      induction s₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction s₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : u₁ ≠ v₁ := Sym2.mk_isDiag_iff.not.mp hs₁
          have h2 : u₂ ≠ v₂ := Sym2.mk_isDiag_iff.not.mp hs₂
          have hto1 : s(u₁, v₁).toFinset = {u₁, v₁} := by ext x; simp [Sym2.mem_iff]
          have hto2 : s(u₂, v₂).toFinset = {u₂, v₂} := by ext x; simp [Sym2.mem_iff]
          rw [hto1, hto2] at heq
          have hu1 : u₁ ∈ ({u₂, v₂} : Finset (Fin 6)) := heq ▸ Finset.mem_insert_self u₁ {v₁}
          have hv1 : v₁ ∈ ({u₂, v₂} : Finset (Fin 6)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
          rw [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
          rw [Sym2.eq_iff]
          rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
          · exact (h1 rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (h1 rfl).elim
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTB, hT2⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT2
      have huB : u ∈ B := hTB (Finset.mem_insert_self u {v})
      have hvB : v ∈ B := hTB (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      refine ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [blk]
        rw [Sym2.map_mk, k6_blk_uniq P hdisj hB huB, k6_blk_uniq P hdisj hB hvB]
      · ext x; simp [Sym2.mem_iff]
  rw [hbij, Finset.card_powersetCard]

/-- Fiber cardinality of an inter-block tag `s(B₁, B₂)` (`B₁ ≠ B₂`) is `B₁.card * B₂.card`. -/
private theorem k6_fiber_card_offdiag (P : Finset (Finset (Fin 6)))
    (hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin 6))) id)
    (hcov : P.biUnion id = Finset.univ)
    {B₁ B₂ : Finset (Fin 6)} (hB₁ : B₁ ∈ P) (hB₂ : B₂ ∈ P) (hne : B₁ ≠ B₂) :
    let blk : Fin 6 → Finset (Fin 6) := fun u => (P.filter fun C => u ∈ C).biUnion id
    (Finset.univ.filter fun e : Slot .undirLoopless 6 => e.1.map blk = s(B₁, B₂)).card =
      B₁.card * B₂.card := by
  intro blk
  have hd12 : Disjoint B₁ B₂ := hdisj hB₁ hB₂ hne
  have hmem_blk : ∀ (B : Finset (Fin 6)) (u : Fin 6), blk u = B → u ∈ B := by
    intro B u hub
    have hu : u ∈ P.biUnion id := hcov ▸ Finset.mem_univ u
    rcases Finset.mem_biUnion.mp hu with ⟨C, hCP, huC⟩
    have hC : blk u = C := k6_blk_uniq P hdisj hCP huC
    rw [hC] at hub
    exact hub ▸ huC
  have hbij : (B₁ ×ˢ B₂).card =
      (Finset.univ.filter fun e : Slot .undirLoopless 6 => e.1.map blk = s(B₁, B₂)).card := by
    refine Finset.card_bij
      (fun p hp =>
        ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr fun heq =>
          Finset.disjoint_left.mp hd12 (Finset.mem_product.mp hp).1
            (heq ▸ (Finset.mem_product.mp hp).2)⟩)
      ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [blk]
      rw [Sym2.map_mk, k6_blk_uniq P hdisj hB₁ h1, k6_blk_uniq P hdisj hB₂ h2]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hs := Sym2.eq_iff.mp (congrArg Subtype.val heq)
      rcases Finset.mem_product.mp hp₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_product.mp hp₂ with ⟨h2a, h2b⟩
      rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exact (Finset.disjoint_left.mp hd12 h1a (ha ▸ h2b)).elim
    · intro ⟨s, hs⟩ he
      have hf : s.map blk = s(B₁, B₂) := (Finset.mem_filter.mp he).2
      induction s using Sym2.ind with
      | _ u v =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hf
        rcases hf with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨(u, v), Finset.mem_product.mpr ⟨hmem_blk B₁ u hu, hmem_blk B₂ v hv⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_product.mpr ⟨hmem_blk B₁ v hv, hmem_blk B₂ u hu⟩,
            Subtype.ext Sym2.eq_swap⟩
  rw [← hbij, Finset.card_product]

private theorem k6_prob_single_block (p : ℝ) (S : Finset (Fin 6)) :
    (∑ c : Slot .undirLoopless 6 → Fin 2,
      if IsK6Block c S then ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0) =
    if S.card = 1 then 1
    else if S.card = 2 then ((1 - p) ^ 2 + p ^ 2) ^ 4
    else if S.card = 3 then ((1 - p) ^ 3 + p ^ 3) ^ 4
    else if S.card = 4 then ((1 - p) ^ 6 + p ^ 6) * ((1 - p) ^ 4 + p ^ 4) ^ 2
    else if S.card = 5 then ((1 - p) ^ 10 + p ^ 10) * ((1 - p) ^ 5 + p ^ 5)
    else if S.card = 6 then (1 - p) ^ 15 + p ^ 15
    else 1 := by
  by_cases h0 : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    subst hSe
    have htriv : ∀ c : Slot .undirLoopless 6 → Fin 2, IsK6Block c ∅ := fun _ _ h => by cases h
    simp only [htriv, ↓reduceIte, Finset.card_empty]
    have hps := Fintype.prod_sum (fun (_e : Slot .undirLoopless 6) (a : Fin 2) =>
      if a = 0 then (1 - p) else p)
    rw [← hps]
    have hsum1 : ∀ _e : Slot .undirLoopless 6,
        ∑ a : Fin 2, (if a = 0 then (1 - p) else p) = 1 := fun _ => by simp [Fin.sum_univ_two]
    exact Finset.prod_eq_one fun e _ => hsum1 e
  · have hSpos : 1 ≤ S.card := by omega
    have hSle : S.card ≤ 6 := by simpa using Finset.card_le_univ S
    let P : Finset (Finset (Fin 6)) := insert S ((Finset.univ \ S).image fun i => {i})
    have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin 6))) id := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint B₁ B₂
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hB₁ hB₂
      rcases hB₁ with rfl | ⟨i, hi, rfl⟩ <;> rcases hB₂ with rfl | ⟨j, hj, rfl⟩
      · exact (hne rfl).elim
      · exact Finset.disjoint_singleton_right.mpr hj
      · exact Finset.disjoint_singleton_left.mpr hi
      · exact Finset.disjoint_singleton.mpr (fun h => hne (by subst h; rfl))
    have hcov : P.biUnion id = Finset.univ := by
      ext x
      simp only [P, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and, id_eq, iff_true]
      by_cases hx : x ∈ S
      · exact ⟨S, Or.inl rfl, hx⟩
      · exact ⟨{x}, Or.inr ⟨x, hx, rfl⟩, Finset.mem_singleton_self x⟩
    have hiff : ∀ c : Slot .undirLoopless 6 → Fin 2,
        IsK6Block c S ↔ ∀ B ∈ P, IsK6Block c B := by
      intro c
      constructor
      · intro hS B hB
        simp only [P, Finset.mem_insert, Finset.mem_image] at hB
        rcases hB with rfl | ⟨i, _, rfl⟩
        · exact hS
        · intro u hu v hv
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]; exact Or.inl rfl
      · intro hall; exact hall S (Finset.mem_insert_self _ _)
    have heq_sum :
        (∑ c : Slot .undirLoopless 6 → Fin 2,
          if IsK6Block c S then ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0) =
        (∑ c : Slot .undirLoopless 6 → Fin 2,
          if (∀ B ∈ P, IsK6Block c B) then
            ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0) := by
      refine Finset.sum_congr rfl fun c _ => by simp only [hiff c]
    rw [heq_sum, k6_prob_canon P hdisj hcov p, k6EdgeGroups_prod_tags P p]
    let blk : Fin 6 → Finset (Fin 6) := fun u => (P.filter fun B => u ∈ B).biUnion id
    let f : Slot .undirLoopless 6 → Sym2 (Finset (Fin 6)) := fun e => e.1.map blk
    let F : ℕ → ℝ := fun d => (1 - p) ^ d + p ^ d
    have hF1 : F 1 = 1 := by dsimp only [F]; ring
    have hblk_S : ∀ u ∈ S, blk u = S := fun u hu => k6_blk_uniq P hdisj (Finset.mem_insert_self _ _) hu
    have hblk_out : ∀ u ∉ S, blk u = {u} := fun u hu =>
      k6_blk_uniq P hdisj
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩))
        (Finset.mem_singleton_self u)
    let Tdiag : Finset (Sym2 (Finset (Fin 6))) := if 2 ≤ S.card then {s(S, S)} else ∅
    let Tcross : Finset (Sym2 (Finset (Fin 6))) := (Finset.univ \ S).image fun j => s(S, {j})
    let Trest : Finset (Sym2 (Finset (Fin 6))) := (Finset.univ.image f) \ (Tdiag ∪ Tcross)
    have hsub_dc : Tdiag ∪ Tcross ⊆ Finset.univ.image f := by
      intro tag htag
      rcases Finset.mem_union.mp htag with hd | hc
      · by_cases h2 : 2 ≤ S.card
        · simp only [Tdiag, ite_eq_left h2, Finset.mem_singleton] at hd
          subst hd
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          refine Finset.mem_image.mpr ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, Finset.mem_univ _, ?_⟩
          simp [f, Sym2.map_mk, hblk_S u hu, hblk_S v hv]
        · simp [Tdiag, ite_eq_right h2] at hd
      · rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
        have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have huj : u ≠ j := fun h => hjS (h ▸ hu)
        refine Finset.mem_image.mpr ⟨⟨s(u, j), Sym2.mk_isDiag_iff.not.mpr huj⟩, Finset.mem_univ _, ?_⟩
        simp [f, Sym2.map_mk, hblk_S u hu, hblk_out j hjS]
    have hsplit_im : Finset.univ.image f = (Tdiag ∪ Tcross) ∪ Trest :=
      (Finset.union_sdiff_of_subset hsub_dc).symm
    have hdisj_dc : Disjoint Tdiag Tcross := by
      rw [Finset.disjoint_left]
      intro tag hd hc
      by_cases h2 : 2 ≤ S.card
      · simp only [Tdiag, ite_eq_left h2, Finset.mem_singleton] at hd
        rcases Finset.mem_image.mp hc with ⟨j, hj, hEq⟩
        have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
        rw [hd, Sym2.eq_iff] at hEq
        have hSj : S = {j} := by rcases hEq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h.symm
        have : S.card = 1 := by rw [hSj]; simp
        omega
      · simp [Tdiag, ite_eq_right h2] at hd
    have hprod_rest : ∏ tag ∈ Trest,
        F (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag).card = 1 := by
      refine Finset.prod_eq_one fun tag htag => ?_
      rcases Finset.mem_sdiff.mp htag with ⟨him, hnot⟩
      rcases Finset.mem_image.mp him with ⟨⟨s, hs⟩, _, rfl⟩
      induction s using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · exfalso
          have h2 : 2 ≤ S.card := by
            have hsub : ({u, v} : Finset (Fin 6)) ⊆ S := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact hu
              · rw [Finset.mem_singleton.mp hx2]; exact hv
            exact (Finset.card_pair huv) ▸ Finset.card_le_card hsub
          apply hnot
          refine Finset.mem_union_left _ ?_
          simp [Tdiag, ite_eq_left h2, f, Sym2.map_mk, hblk_S u hu, hblk_S v hv]
        · exfalso; apply hnot; refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩,
            by simp [f, Sym2.map_mk, hblk_S u hu, hblk_out v hv]⟩
        · exfalso; apply hnot; refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩,
            by simp [f, Sym2.map_mk, hblk_out u hu, hblk_S v hv, Sym2.eq_swap]⟩
        · have hfuv : f ⟨s(u, v), hs⟩ = s({u}, {v}) := by
            simp [f, Sym2.map_mk, hblk_out u hu, hblk_out v hv]
          rw [hfuv]
          have hPu : ({u} : Finset (Fin 6)) ∈ P :=
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
          have hPv : ({v} : Finset (Fin 6)) ∈ P :=
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
          have hne_uv : ({u} : Finset (Fin 6)) ≠ {v} := fun h =>
            huv (Finset.singleton_injective h)
          have hfc := k6_fiber_card_offdiag P hdisj hcov hPu hPv hne_uv
          dsimp only [f]
          rw [hfc]; simp [hF1]
    have hprod_cross : ∏ tag ∈ Tcross,
        F (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag).card =
        F S.card ^ (6 - S.card) := by
      have hinj : Set.InjOn (fun j : Fin 6 => s(S, ({j} : Finset (Fin 6)))) (↑(Finset.univ \ S) : Set (Fin 6)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
        · exact Finset.singleton_injective h
        · have hj1S : j₁ ∉ S := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hj₁)).2
          have : j₁ ∈ S := h2 ▸ Finset.mem_singleton_self j₁
          exact (hj1S this).elim
      rw [Finset.prod_image hinj]
      have hterm : ∀ j ∈ Finset.univ \ S,
          F (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = s(S, {j})).card = F S.card := by
        intro j hj
        have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
        have hPj : ({j} : Finset (Fin 6)) ∈ P :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        have hne_Sj : S ≠ {j} := fun h => hjS (h ▸ Finset.mem_singleton_self j)
        have hfc := k6_fiber_card_offdiag P hdisj hcov (Finset.mem_insert_self _ _) hPj hne_Sj
        dsimp only [f]
        rw [hfc]; simp
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hprod_diag : ∏ tag ∈ Tdiag,
        F (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag).card =
        if 2 ≤ S.card then F (S.card.choose 2) else 1 := by
      by_cases h2 : 2 ≤ S.card
      · simp only [Tdiag, ite_eq_left h2, Finset.prod_singleton]
        have hfc := k6_fiber_card_diag P hdisj hcov (Finset.mem_insert_self _ _)
        dsimp only [f]
        rw [hfc]
      · simp [Tdiag, ite_eq_right h2]
    change ∏ tag ∈ Finset.univ.image f,
        F (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag).card = _
    rw [hsplit_im, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union hdisj_dc,
      hprod_diag, hprod_cross, hprod_rest, mul_one]
    generalize S.card = k at hSpos hSle ⊢
    (interval_cases k <;> simp [F, hF1, Nat.choose])
    ring

/-- Exact expectation `E_p[Dnum(K_6)]` for ANY `p ∈ ℝ` via 6-term subset inclusion-exclusion! -/
theorem k6_expectedD_exact (p : ℝ) :
    (∑ c : Slot .undirLoopless 6 → Fin 2,
      (∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p)) * (Dnum (k6Graph c) : ℝ)) =
    6 - 15 * ((1 - p) ^ 2 + p ^ 2) ^ 4
      + 20 * ((1 - p) ^ 3 + p ^ 3) ^ 4
      - 15 * (((1 - p) ^ 6 + p ^ 6) * ((1 - p) ^ 4 + p ^ 4) ^ 2)
      + 6  * (((1 - p) ^ 10 + p ^ 10) * ((1 - p) ^ 5 + p ^ 5))
      - ((1 - p) ^ 15 + p ^ 15) := by
  classical
  -- Step 1: Pointwise inclusion-exclusion `Dnum (k6Graph c) = ∑_{∅ ≠ S} (-1)^{|S|-1} 1_{IsK6Block c S}`
  have hIE : ∀ c : Slot .undirLoopless 6 → Fin 2,
      (Dnum (k6Graph c) : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 6))).filter Finset.Nonempty,
        if IsK6Block c S then (-1 : ℝ) ^ (S.card - 1) else 0 := by
    intro c
    rw [Dnum_k6Graph_eq_card_part c]
    have hbi : ((Finset.univ : Finset (Finset (Fin 6))).filter fun S => S.Nonempty ∧ IsK6Block c S) =
        (k6Part c).biUnion fun B => B.powerset.filter Finset.Nonempty := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powerset]
      constructor
      · rintro ⟨hne, hblk⟩
        rcases (isK6Block_iff_exists_part c hne).mp hblk with ⟨B, hB, hsub⟩
        exact ⟨B, hB, hsub, hne⟩
      · rintro ⟨B, hB, hsub, hne⟩
        exact ⟨hne, (isK6Block_iff_exists_part c hne).mpr ⟨B, hB, hsub⟩⟩
    have hdisj_pow : Set.PairwiseDisjoint (k6Part c : Set (Finset (Fin 6)))
        (fun B => B.powerset.filter Finset.Nonempty) := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      obtain ⟨x, hx⟩ := h1'.2
      exact Finset.disjoint_left.mp (k6Part_pairwise_disjoint c hB₁ hB₂ hne)
        (Finset.mem_powerset.mp h1'.1 hx) (Finset.mem_powerset.mp h2'.1 hx)
    have hpow_one : ∀ B ∈ k6Part c,
        ∑ S ∈ B.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card - 1) = 1 := by
      intro B hB
      have hneB : B.Nonempty := k6Part_nonempty_block c hB
      have hbin : ∑ S ∈ B.powerset, (-1 : ℝ) ^ S.card = 0 := by
        have h := Finset.sum_powerset_apply_card (x := B) (f := fun k => (-1 : ℝ) ^ k)
        rw [h]
        simp_rw [nsmul_eq_mul]
        have h0 : ∑ k ∈ Finset.range (B.card + 1), (B.card.choose k : ℝ) * (-1 : ℝ) ^ k =
            ((-1 : ℝ) + 1) ^ B.card := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h0]
        have hpos : B.card ≠ 0 := Finset.card_ne_zero.mpr hneB
        simp [hpos]
      have hsplit : ∑ S ∈ B.powerset, (-1 : ℝ) ^ S.card =
          1 + ∑ S ∈ B.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ S.card := by
        have hempty : (∅ : Finset (Fin 6)) ∈ B.powerset := Finset.empty_mem_powerset B
        rw [← Finset.add_sum_erase _ _ hempty]
        have herase : B.powerset.erase ∅ = B.powerset.filter Finset.Nonempty := by
          ext S
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.ne_empty_iff_nonempty, and_comm]
        rw [herase]
        simp
      have hneg : ∑ S ∈ B.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ S.card =
          -(∑ S ∈ B.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card - 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.mem_filter.mp hS).2
        conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega]
        rw [pow_succ]
        ring
      linarith
    have hrew :
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin 6))).filter Finset.Nonempty,
          if IsK6Block c S then (-1 : ℝ) ^ (S.card - 1) else 0) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.Nonempty ∧ IsK6Block c S),
          (-1 : ℝ) ^ (S.card - 1) := by
      rw [← Finset.sum_filter, Finset.filter_filter]
    rw [hrew, hbi, Finset.sum_biUnion hdisj_pow]
    calc ((k6Part c).card : ℝ)
        = ∑ _B ∈ k6Part c, (1 : ℝ) := by simp
      _ = ∑ B ∈ k6Part c, ∑ S ∈ B.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card - 1) :=
          Finset.sum_congr rfl fun B hB => (hpow_one B hB).symm
  simp_rw [hIE, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 6))).filter Finset.Nonempty,
      (∑ c : Slot .undirLoopless 6 → Fin 2,
        (∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p)) *
          (if IsK6Block c S then (-1 : ℝ) ^ (S.card - 1) else 0)) =
      (-1 : ℝ) ^ (S.card - 1) *
        (if S.card = 1 then 1
         else if S.card = 2 then ((1 - p) ^ 2 + p ^ 2) ^ 4
         else if S.card = 3 then ((1 - p) ^ 3 + p ^ 3) ^ 4
         else if S.card = 4 then ((1 - p) ^ 6 + p ^ 6) * ((1 - p) ^ 4 + p ^ 4) ^ 2
         else if S.card = 5 then ((1 - p) ^ 10 + p ^ 10) * ((1 - p) ^ 5 + p ^ 5)
         else if S.card = 6 then (1 - p) ^ 15 + p ^ 15
         else 1) := by
    intro S _
    rw [← k6_prob_single_block p S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  -- Group nonempty subsets of Fin 6 by cardinality k ∈ {1..6}
  have hgroup : ((Finset.univ : Finset (Finset (Fin 6))).filter Finset.Nonempty) =
      (Finset.Icc 1 6).biUnion fun k => Finset.powersetCard k (Finset.univ : Finset (Fin 6)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hne
      exact ⟨S.card, ⟨Finset.card_pos.mpr hne, by simpa using Finset.card_le_univ S⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, _⟩, hcard⟩
      exact Finset.card_pos.mp (by omega)
  rw [hgroup, Finset.sum_biUnion]
  · have hstep : ∀ k ∈ Finset.Icc 1 6,
        (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin 6)),
          (-1 : ℝ) ^ (S.card - 1) *
            (if S.card = 1 then 1
             else if S.card = 2 then ((1 - p) ^ 2 + p ^ 2) ^ 4
             else if S.card = 3 then ((1 - p) ^ 3 + p ^ 3) ^ 4
             else if S.card = 4 then ((1 - p) ^ 6 + p ^ 6) * ((1 - p) ^ 4 + p ^ 4) ^ 2
             else if S.card = 5 then ((1 - p) ^ 10 + p ^ 10) * ((1 - p) ^ 5 + p ^ 5)
             else if S.card = 6 then (1 - p) ^ 15 + p ^ 15
             else 1)) =
        ((6 : ℕ).choose k : ℝ) * ((-1 : ℝ) ^ (k - 1) *
            (if k = 1 then 1
             else if k = 2 then ((1 - p) ^ 2 + p ^ 2) ^ 4
             else if k = 3 then ((1 - p) ^ 3 + p ^ 3) ^ 4
             else if k = 4 then ((1 - p) ^ 6 + p ^ 6) * ((1 - p) ^ 4 + p ^ 4) ^ 2
             else if k = 5 then ((1 - p) ^ 10 + p ^ 10) * ((1 - p) ^ 5 + p ^ 5)
             else if k = 6 then (1 - p) ^ 15 + p ^ 15
             else 1)) := by
      intro k _
      have hconst : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin 6)),
          (-1 : ℝ) ^ (S.card - 1) *
            (if S.card = 1 then 1
             else if S.card = 2 then ((1 - p) ^ 2 + p ^ 2) ^ 4
             else if S.card = 3 then ((1 - p) ^ 3 + p ^ 3) ^ 4
             else if S.card = 4 then ((1 - p) ^ 6 + p ^ 6) * ((1 - p) ^ 4 + p ^ 4) ^ 2
             else if S.card = 5 then ((1 - p) ^ 10 + p ^ 10) * ((1 - p) ^ 5 + p ^ 5)
             else if S.card = 6 then (1 - p) ^ 15 + p ^ 15
             else 1) =
          (-1 : ℝ) ^ (k - 1) *
            (if k = 1 then 1
             else if k = 2 then ((1 - p) ^ 2 + p ^ 2) ^ 4
             else if k = 3 then ((1 - p) ^ 3 + p ^ 3) ^ 4
             else if k = 4 then ((1 - p) ^ 6 + p ^ 6) * ((1 - p) ^ 4 + p ^ 4) ^ 2
             else if k = 5 then ((1 - p) ^ 10 + p ^ 10) * ((1 - p) ^ 5 + p ^ 5)
             else if k = 6 then (1 - p) ^ 15 + p ^ 15
             else 1) := fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hstep]
    have hIcc : (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      ↓reduceIte]
    norm_num [Nat.choose]
    ring
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-- Exact two-block / three-block partition probabilities on `K_6` for the 4 non-single-block shapes
needed for `max(Dnum(K_6), 4)`: `(2,2,2)`, `(3,2,1)`, `(3,3)`, `(4,2)`. -/
private theorem k6_prob_two_blocks (p : ℝ) (a b : ℕ) (hab : (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 2) ∨
    (a = 3 ∧ b = 3) ∨ (a = 4 ∧ b = 2))
    (A B : Finset (Fin 6)) (hA : A.card = a) (hB : B.card = b) (hdisjAB : Disjoint A B) :
    (∑ c : Slot .undirLoopless 6 → Fin 2,
      if IsK6Block c A ∧ IsK6Block c B ∧ (if a + b = 4 then IsK6Block c (A ∪ B)ᶜ else True) then
        ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0) =
    if a = 2 ∧ b = 2 then ((1 - p) ^ 4 + p ^ 4) ^ 3
    else if a = 3 ∧ b = 2 then
      ((1 - p) ^ 6 + p ^ 6) * ((1 - p) ^ 3 + p ^ 3) ^ 2 * ((1 - p) ^ 2 + p ^ 2)
    else if a = 3 ∧ b = 3 then ((1 - p) ^ 9 + p ^ 9) * ((1 - p) ^ 3 + p ^ 3) ^ 2
    else ((1 - p) ^ 8 + p ^ 8) * ((1 - p) ^ 6 + p ^ 6) := by
  let F : ℕ → ℝ := fun d => (1 - p) ^ d + p ^ d
  have hF1 : F 1 = 1 := by dsimp only [F]; ring
  let C : Finset (Fin 6) := (A ∪ B)ᶜ
  have hC_card : C.card = 6 - (a + b) := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisjAB, Fintype.card_fin, hA, hB]
  have hAneB : A ≠ B := fun h => by
    have hpos : 0 < A.card := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact Finset.disjoint_left.mp hdisjAB hx (h ▸ hx)
  -- Two-block case (a + b = 6): P = {A, B}
  have htwo : a + b = 6 → 2 ≤ a → 2 ≤ b →
      (∑ c : Slot .undirLoopless 6 → Fin 2,
        if IsK6Block c A ∧ IsK6Block c B ∧ (if a + b = 4 then IsK6Block c C else True) then
          ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0) =
      F (a.choose 2) * F (b.choose 2) * F (a * b) := by
    intro hab6 ha2 hb2
    let P : Finset (Finset (Fin 6)) := {A, B}
    have hdisjP : Set.PairwiseDisjoint (P : Set (Finset (Fin 6))) id := by
      intro X hX Y hY hne
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hne rfl).elim
      · exact hdisjAB
      · exact hdisjAB.symm
      · exact (hne rfl).elim
    have hcovP : P.biUnion id = Finset.univ := by
      have hu : A ∪ B = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisjAB, hA, hB, Fintype.card_fin]; omega)
      simpa [P] using hu
    have hiff : ∀ c, (IsK6Block c A ∧ IsK6Block c B ∧ (if a + b = 4 then IsK6Block c C else True)) ↔
        (∀ X ∈ P, IsK6Block c X) := fun c => by simp [P, hab6]
    have hsum : (∑ c : Slot .undirLoopless 6 → Fin 2,
        if IsK6Block c A ∧ IsK6Block c B ∧ (if a + b = 4 then IsK6Block c C else True) then
          ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0) =
        ∑ c : Slot .undirLoopless 6 → Fin 2,
          if (∀ X ∈ P, IsK6Block c X) then
            ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0 :=
      Finset.sum_congr rfl fun c _ => by simp only [hiff c]
    rw [hsum, k6_prob_canon P hdisjP hcovP p, k6EdgeGroups_prod_tags P p]
    let blk : Fin 6 → Finset (Fin 6) := fun u => (P.filter fun X => u ∈ X).biUnion id
    let f : Slot .undirLoopless 6 → Sym2 (Finset (Fin 6)) := fun e => e.1.map blk
    have hAP : A ∈ P := Finset.mem_insert_self _ _
    have hBP : B ∈ P := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have him : Finset.univ.image f = {s(A, A), s(B, B), s(A, B)} := by
      ext tag
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨s, hs⟩, rfl⟩
        induction s using Sym2.ind with
        | _ u v =>
          have hbu : blk u ∈ P := by
            have hu : u ∈ P.biUnion id := hcovP ▸ Finset.mem_univ u
            rcases Finset.mem_biUnion.mp hu with ⟨X, hXP, huX⟩
            dsimp only [blk]; rwa [k6_blk_uniq P hdisjP hXP huX]
          have hbv : blk v ∈ P := by
            have hv : v ∈ P.biUnion id := hcovP ▸ Finset.mem_univ v
            rcases Finset.mem_biUnion.mp hv with ⟨X, hXP, hvX⟩
            dsimp only [blk]; rwa [k6_blk_uniq P hdisjP hXP hvX]
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hbu hbv
          rcases hbu with hu | hu <;> rcases hbv with hv | hv <;>
            simp [f, Sym2.map_mk, hu, hv, Sym2.eq_swap]
      · rintro (rfl | rfl | rfl)
        · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
          exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, by
            dsimp only [f, blk]; rw [Sym2.map_mk, k6_blk_uniq P hdisjP hAP hu, k6_blk_uniq P hdisjP hAP hv]⟩
        · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
          exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, by
            dsimp only [f, blk]; rw [Sym2.map_mk, k6_blk_uniq P hdisjP hBP hu, k6_blk_uniq P hdisjP hBP hv]⟩
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisjAB hu (h ▸ hv)
          exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, by
            dsimp only [f, blk]; rw [Sym2.map_mk, k6_blk_uniq P hdisjP hAP hu, k6_blk_uniq P hdisjP hBP hv]⟩
    change ∏ tag ∈ Finset.univ.image f,
        F (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag).card = _
    rw [him]
    have hne1 : s(A, A) ∉ ({s(B, B), s(A, B)} : Finset (Sym2 (Finset (Fin 6)))) := by
      simp [hAneB]
    have hne2 : s(B, B) ∉ ({s(A, B)} : Finset (Sym2 (Finset (Fin 6)))) := by
      simp [hAneB.symm]
    rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton]
    have h1 := k6_fiber_card_diag P hdisjP hcovP hAP
    have h2 := k6_fiber_card_diag P hdisjP hcovP hBP
    have h3 := k6_fiber_card_offdiag P hdisjP hcovP hAP hBP hAneB
    dsimp only [f]
    rw [h1, h2, h3, hA, hB]; ring
  -- Three-block case (a + b < 6): P = {A, B, C}
  have hthree : a + b < 6 → 2 ≤ a → 2 ≤ b →
      (∑ c : Slot .undirLoopless 6 → Fin 2,
        if IsK6Block c A ∧ IsK6Block c B ∧ (if a + b = 4 then IsK6Block c C else True) then
          ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0) =
      F (a.choose 2) * F (b.choose 2) * (if 2 ≤ 6 - (a + b) then F ((6 - (a + b)).choose 2) else 1) *
        F (a * b) * F (a * (6 - (a + b))) * F (b * (6 - (a + b))) := by
    intro hablt ha2 hb2
    have hdisjAC : Disjoint A C := disjoint_compl_right.mono_left Finset.subset_union_left
    have hdisjBC : Disjoint B C := disjoint_compl_right.mono_left Finset.subset_union_right
    have hAneC : A ≠ C := fun h => by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.disjoint_left.mp hdisjAC hx (h ▸ hx)
    have hBneC : B ≠ C := fun h => by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact Finset.disjoint_left.mp hdisjBC hx (h ▸ hx)
    let P : Finset (Finset (Fin 6)) := {A, B, C}
    have hdisjP : Set.PairwiseDisjoint (P : Set (Finset (Fin 6))) id := by
      intro X hX Y hY hne
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hdisjAB
      · exact hdisjAC
      · exact hdisjAB.symm
      · exact (hne rfl).elim
      · exact hdisjBC
      · exact hdisjAC.symm
      · exact hdisjBC.symm
      · exact (hne rfl).elim
    have hcovP : P.biUnion id = Finset.univ := by
      ext x; simp only [P, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq,
        Finset.mem_univ, iff_true]
      by_cases hx : x ∈ A ∪ B
      · rcases Finset.mem_union.mp hx with h | h
        · exact ⟨A, Or.inl rfl, h⟩
        · exact ⟨B, Or.inr (Or.inl rfl), h⟩
      · exact ⟨C, Or.inr (Or.inr rfl), Finset.mem_compl.mpr hx⟩
    have hiff : ∀ c, (IsK6Block c A ∧ IsK6Block c B ∧ (if a + b = 4 then IsK6Block c C else True)) ↔
        (∀ X ∈ P, IsK6Block c X) := by
      intro c
      by_cases h4 : a + b = 4
      · simp [P, h4]
      · have hC1 : C.card = 1 := by omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hC1
        have htriv : IsK6Block c C := by
          rw [hz]; intro u hu v hv; simp at hu hv; rw [hu, hv]; exact Or.inl rfl
        simp [P, h4, htriv]
    have hsum : (∑ c : Slot .undirLoopless 6 → Fin 2,
        if IsK6Block c A ∧ IsK6Block c B ∧ (if a + b = 4 then IsK6Block c C else True) then
          ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0) =
        ∑ c : Slot .undirLoopless 6 → Fin 2,
          if (∀ X ∈ P, IsK6Block c X) then
            ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - p) else p) else 0 :=
      Finset.sum_congr rfl fun c _ => by simp only [hiff c]
    rw [hsum, k6_prob_canon P hdisjP hcovP p, k6EdgeGroups_prod_tags P p]
    let blk : Fin 6 → Finset (Fin 6) := fun u => (P.filter fun X => u ∈ X).biUnion id
    let f : Slot .undirLoopless 6 → Sym2 (Finset (Fin 6)) := fun e => e.1.map blk
    have hAP : A ∈ P := Finset.mem_insert_self _ _
    have hBP : B ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hCP : C ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let Base : Finset (Sym2 (Finset (Fin 6))) := {s(A, A), s(B, B), s(A, B), s(A, C), s(B, C)}
    have him : Finset.univ.image f = if 2 ≤ C.card then insert s(C, C) Base else Base := by
      ext tag
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hmem_base : ∀ t, t ∈ Base ↔
          t = s(A, A) ∨ t = s(B, B) ∨ t = s(A, B) ∨ t = s(A, C) ∨ t = s(B, C) := by
        intro t; simp [Base]
      constructor
      · rintro ⟨⟨s, hs⟩, rfl⟩
        induction s using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
          have hbu : blk u ∈ P := by
            have hu : u ∈ P.biUnion id := hcovP ▸ Finset.mem_univ u
            rcases Finset.mem_biUnion.mp hu with ⟨X, hXP, huX⟩
            dsimp only [blk]; rwa [k6_blk_uniq P hdisjP hXP huX]
          have hbv : blk v ∈ P := by
            have hv : v ∈ P.biUnion id := hcovP ▸ Finset.mem_univ v
            rcases Finset.mem_biUnion.mp hv with ⟨X, hXP, hvX⟩
            dsimp only [blk]; rwa [k6_blk_uniq P hdisjP hXP hvX]
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hbu hbv
          rcases hbu with hu | hu | hu <;> rcases hbv with hv | hv | hv
          · split_ifs <;> simp [f, Sym2.map_mk, hu, hv, Base]
          · split_ifs <;> simp [f, Sym2.map_mk, hu, hv, Base]
          · split_ifs <;> simp [f, Sym2.map_mk, hu, hv, Base]
          · split_ifs <;> simp [f, Sym2.map_mk, hu, hv, Base, Sym2.eq_swap]
          · split_ifs <;> simp [f, Sym2.map_mk, hu, hv, Base]
          · split_ifs <;> simp [f, Sym2.map_mk, hu, hv, Base]
          · split_ifs <;> simp [f, Sym2.map_mk, hu, hv, Base, Sym2.eq_swap]
          · split_ifs <;> simp [f, Sym2.map_mk, hu, hv, Base, Sym2.eq_swap]
          · have huC : u ∈ C := by
              have h1 : u ∈ P.biUnion id := hcovP ▸ Finset.mem_univ u
              rcases Finset.mem_biUnion.mp h1 with ⟨X, hXP, huX⟩
              have := k6_blk_uniq P hdisjP hXP huX; dsimp only [blk] at hu; rw [hu] at this; exact this ▸ huX
            have hvC : v ∈ C := by
              have h1 : v ∈ P.biUnion id := hcovP ▸ Finset.mem_univ v
              rcases Finset.mem_biUnion.mp h1 with ⟨X, hXP, hvX⟩
              have := k6_blk_uniq P hdisjP hXP hvX; dsimp only [blk] at hv; rw [hv] at this; exact this ▸ hvX
            have h2C : 2 ≤ C.card := by
              have hsub : ({u, v} : Finset (Fin 6)) ⊆ C := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
                · exact huC
                · rw [Finset.mem_singleton.mp hx2]; exact hvC
              exact (Finset.card_pair huv) ▸ Finset.card_le_card hsub
            rw [ite_eq_left h2C]; simp [f, Sym2.map_mk, hu, hv]
      · intro ht
        have hex_base : tag ∈ Base → ∃ e : Slot .undirLoopless 6, f e = tag := by
          intro hb
          rw [hmem_base] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl
          · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
            exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, by
              dsimp only [f, blk]; rw [Sym2.map_mk, k6_blk_uniq P hdisjP hAP hu, k6_blk_uniq P hdisjP hAP hv]⟩
          · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
            exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, by
              dsimp only [f, blk]; rw [Sym2.map_mk, k6_blk_uniq P hdisjP hBP hu, k6_blk_uniq P hdisjP hBP hv]⟩
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr fun h => Finset.disjoint_left.mp hdisjAB hu (h ▸ hv)⟩, by
              dsimp only [f, blk]; rw [Sym2.map_mk, k6_blk_uniq P hdisjP hAP hu, k6_blk_uniq P hdisjP hBP hv]⟩
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
            exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr fun h => Finset.disjoint_left.mp hdisjAC hu (h ▸ hv)⟩, by
              dsimp only [f, blk]; rw [Sym2.map_mk, k6_blk_uniq P hdisjP hAP hu, k6_blk_uniq P hdisjP hCP hv]⟩
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
            exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr fun h => Finset.disjoint_left.mp hdisjBC hu (h ▸ hv)⟩, by
              dsimp only [f, blk]; rw [Sym2.map_mk, k6_blk_uniq P hdisjP hBP hu, k6_blk_uniq P hdisjP hCP hv]⟩
        by_cases h2C : 2 ≤ C.card
        · rw [ite_eq_left h2C, Finset.mem_insert] at ht
          rcases ht with rfl | hb
          · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
            exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, by
              dsimp only [f, blk]; rw [Sym2.map_mk, k6_blk_uniq P hdisjP hCP hu, k6_blk_uniq P hdisjP hCP hv]⟩
          · exact hex_base hb
        · rw [ite_eq_right h2C] at ht; exact hex_base ht
    have hprod_base : ∏ tag ∈ Base,
        F (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag).card =
        F (a.choose 2) * F (b.choose 2) * F (a * b) * F (a * (6 - (a + b))) * F (b * (6 - (a + b))) := by
      have hn1 : s(A, A) ∉ ({s(B, B), s(A, B), s(A, C), s(B, C)} : Finset (Sym2 (Finset (Fin 6)))) := by
        simp [hAneB, hAneC]
      have hn2 : s(B, B) ∉ ({s(A, B), s(A, C), s(B, C)} : Finset (Sym2 (Finset (Fin 6)))) := by
        simp [hAneB.symm, hBneC]
      have hn3 : s(A, B) ∉ ({s(A, C), s(B, C)} : Finset (Sym2 (Finset (Fin 6)))) := by
        simp [hAneB, hAneC, hBneC]
      have hn4 : s(A, C) ∉ ({s(B, C)} : Finset (Sym2 (Finset (Fin 6)))) := by
        simp [hAneB, hAneC, hBneC.symm]
      dsimp only [Base]
      rw [Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
        Finset.prod_insert hn4, Finset.prod_singleton]
      have h1 := k6_fiber_card_diag P hdisjP hcovP hAP
      have h2 := k6_fiber_card_diag P hdisjP hcovP hBP
      have h3 := k6_fiber_card_offdiag P hdisjP hcovP hAP hBP hAneB
      have h4 := k6_fiber_card_offdiag P hdisjP hcovP hAP hCP hAneC
      have h5 := k6_fiber_card_offdiag P hdisjP hcovP hBP hCP hBneC
      dsimp only [f]
      rw [h1, h2, h3, h4, h5, hA, hB, hC_card]; ring
    change ∏ tag ∈ Finset.univ.image f,
        F (Finset.univ.filter fun e : Slot .undirLoopless 6 => f e = tag).card = _
    rw [him]
    by_cases h2C : 2 ≤ C.card
    · have h2n : 2 ≤ 6 - (a + b) := by omega
      have hCC : s(C, C) ∉ Base := by simp [Base, hAneC.symm, hBneC.symm]
      rw [ite_eq_left h2C, ite_eq_left h2n, Finset.prod_insert hCC, hprod_base]
      have h6 := k6_fiber_card_diag P hdisjP hcovP hCP
      dsimp only [f]
      rw [h6, hC_card]; ring
    · have h2n : ¬ (2 ≤ 6 - (a + b)) := by omega
      rw [ite_eq_right h2C, ite_eq_right h2n, hprod_base]; ring
  have hch2 : Nat.choose 2 2 = 1 := rfl
  have hch3 : Nat.choose 3 2 = 3 := rfl
  have hch4 : Nat.choose 4 2 = 6 := rfl
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hthree (by omega) (by omega) (by omega), ite_eq_left (by decide : 2 ≤ 6 - (2 + 2)),
      ite_eq_left (⟨rfl, rfl⟩ : 2 = 2 ∧ 2 = 2), show 6 - (2 + 2) = 2 from rfl, hch2]
    dsimp only [F]; ring
  · rw [hthree (by omega) (by omega) (by omega), ite_eq_right (by decide : ¬ (2 ≤ 6 - (3 + 2))),
      ite_eq_right (by decide : ¬ (3 = 2 ∧ 2 = 2)), ite_eq_left (⟨rfl, rfl⟩ : 3 = 3 ∧ 2 = 2),
      show 6 - (3 + 2) = 1 from rfl, hch3, hch2]
    dsimp only [F]; ring
  · rw [htwo (by omega) (by omega) (by omega), ite_eq_right (by decide : ¬ (3 = 2 ∧ 3 = 2)),
      ite_eq_right (by decide : ¬ (3 = 3 ∧ 3 = 2)), ite_eq_left (⟨rfl, rfl⟩ : 3 = 3 ∧ 3 = 3), hch3]
    dsimp only [F]; ring
  · rw [htwo (by omega) (by omega) (by omega), ite_eq_right (by decide : ¬ (4 = 2 ∧ 2 = 2)),
      ite_eq_right (by decide : ¬ (4 = 3 ∧ 2 = 2)), ite_eq_right (by decide : ¬ (4 = 3 ∧ 2 = 3)), hch4, hch2]
    dsimp only [F]; ring

/-- Disjoint-pair index sets on `Fin 6` built via `biUnion` (avoids 4096-element `Finset.univ` filters). -/
def k6I222 : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
  (Finset.powersetCard 2 (Finset.univ : Finset (Fin 6))).biUnion fun A =>
    (Finset.powersetCard 2 Aᶜ).image fun B => (A, B)

def k6I321 : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
  (Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).biUnion fun A =>
    (Finset.powersetCard 2 Aᶜ).image fun B => (A, B)

def k6I4 : Finset (Finset (Fin 6)) := Finset.powersetCard 4 (Finset.univ : Finset (Fin 6))
def k6I3 : Finset (Finset (Fin 6)) := Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))
def k6I5 : Finset (Finset (Fin 6)) := Finset.powersetCard 5 (Finset.univ : Finset (Fin 6))

private theorem mem_k6I222 {ab : Finset (Fin 6) × Finset (Fin 6)} :
    ab ∈ k6I222 ↔ ab.1.card = 2 ∧ ab.2.card = 2 ∧ Disjoint ab.1 ab.2 := by
  rcases ab with ⟨A, B⟩
  simp only [k6I222, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_image, Prod.mk.injEq, Finset.subset_compl_iff_disjoint_left]
  constructor
  · rintro ⟨A', hA', B', ⟨hd, hB'⟩, rfl, rfl⟩; exact ⟨hA', hB', hd⟩
  · rintro ⟨hA, hB, hd⟩; exact ⟨A, hA, B, ⟨hd, hB⟩, rfl, rfl⟩

private theorem mem_k6I321 {ab : Finset (Fin 6) × Finset (Fin 6)} :
    ab ∈ k6I321 ↔ ab.1.card = 3 ∧ ab.2.card = 2 ∧ Disjoint ab.1 ab.2 := by
  rcases ab with ⟨A, B⟩
  simp only [k6I321, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_image, Prod.mk.injEq, Finset.subset_compl_iff_disjoint_left]
  constructor
  · rintro ⟨A', hA', B', ⟨hd, hB'⟩, rfl, rfl⟩; exact ⟨hA', hB', hd⟩
  · rintro ⟨hA, hB, hd⟩; exact ⟨A, hA, B, ⟨hd, hB⟩, rfl, rfl⟩

private theorem card_k6I222 : k6I222.card = 90 := by
  unfold k6I222
  rw [Finset.card_biUnion]
  · have hterm : ∀ A ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)),
        ((Finset.powersetCard 2 Aᶜ).image fun B => (A, B)).card = 6 := by
      intro A hA
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
        (Finset.mem_powersetCard.mp hA).2]; decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]; decide
  · intro A₁ _ A₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ab h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, he1⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, he2⟩
    exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)

private theorem card_k6I321 : k6I321.card = 60 := by
  unfold k6I321
  rw [Finset.card_biUnion]
  · have hterm : ∀ A ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)),
        ((Finset.powersetCard 2 Aᶜ).image fun B => (A, B)).card = 3 := by
      intro A hA
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
        (Finset.mem_powersetCard.mp hA).2]; decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]; decide
  · intro A₁ _ A₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ab h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, he1⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, he2⟩
    exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)

private theorem card_k6I4 : k6I4.card = 15 := by
  unfold k6I4; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

private theorem card_k6I3 : k6I3.card = 20 := by
  unfold k6I3; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

private theorem card_k6I5 : k6I5.card = 6 := by
  unfold k6I5; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

/-- Pure-arithmetic helper: any partition of 6 other than `{6}`, `{4,2}`, `{2,2,2}` has an odd block. -/
private theorem k6_odd_block_of_sum6 (n1 n2 n3 n4 n5 n6 : ℕ)
    (hsum : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 = 6)
    (hn6 : n6 ≠ 1) (h42 : ¬(n4 = 1 ∧ n2 = 1)) (h222 : n2 ≠ 3) :
    1 ≤ n1 ∨ 1 ≤ n3 ∨ 1 ≤ n5 := by omega

/-- Pure-arithmetic helper: the 11 integer partitions of 6. -/
private theorem k6_partitions_of_6 (m1 m2 m3 m4 m5 m6 : ℕ)
    (hsum : m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5 + 6 * m6 = 6) :
    (m6 = 1 ∧ m5 = 0 ∧ m4 = 0 ∧ m3 = 0 ∧ m2 = 0 ∧ m1 = 0) ∨
    (m6 = 0 ∧ m5 = 1 ∧ m4 = 0 ∧ m3 = 0 ∧ m2 = 0 ∧ m1 = 1) ∨
    (m6 = 0 ∧ m5 = 0 ∧ m4 = 1 ∧ m3 = 0 ∧ m2 = 1 ∧ m1 = 0) ∨
    (m6 = 0 ∧ m5 = 0 ∧ m4 = 1 ∧ m3 = 0 ∧ m2 = 0 ∧ m1 = 2) ∨
    (m6 = 0 ∧ m5 = 0 ∧ m4 = 0 ∧ m3 = 2 ∧ m2 = 0 ∧ m1 = 0) ∨
    (m6 = 0 ∧ m5 = 0 ∧ m4 = 0 ∧ m3 = 1 ∧ m2 = 1 ∧ m1 = 1) ∨
    (m6 = 0 ∧ m5 = 0 ∧ m4 = 0 ∧ m3 = 1 ∧ m2 = 0 ∧ m1 = 3) ∨
    (m6 = 0 ∧ m5 = 0 ∧ m4 = 0 ∧ m3 = 0 ∧ m2 = 3 ∧ m1 = 0) ∨
    (m6 = 0 ∧ m5 = 0 ∧ m4 = 0 ∧ m3 = 0 ∧ m2 = 2 ∧ m1 = 2) ∨
    (m6 = 0 ∧ m5 = 0 ∧ m4 = 0 ∧ m3 = 0 ∧ m2 = 1 ∧ m1 = 4) ∨
    (m6 = 0 ∧ m5 = 0 ∧ m4 = 0 ∧ m3 = 0 ∧ m2 = 0 ∧ m1 = 6) := by
  rcases (show m6 = 0 ∨ m6 = 1 by omega) with rfl | rfl
  · rcases (show m5 = 0 ∨ m5 = 1 by omega) with rfl | rfl
    · rcases (show m4 = 0 ∨ m4 = 1 by omega) with rfl | rfl
      · rcases (show m3 = 0 ∨ m3 = 1 ∨ m3 = 2 by omega) with rfl | rfl | rfl
        · rcases (show m2 = 0 ∨ m2 = 1 ∨ m2 = 2 ∨ m2 = 3 by omega) with rfl | rfl | rfl | rfl
          · have h1 : m1 = 6 := by omega
            subst h1; simp
          · have h1 : m1 = 4 := by omega
            subst h1; simp
          · have h1 : m1 = 2 := by omega
            subst h1; simp
          · have h1 : m1 = 0 := by omega
            subst h1; simp
        · rcases (show m2 = 0 ∨ m2 = 1 by omega) with rfl | rfl
          · have h1 : m1 = 3 := by omega
            subst h1; simp
          · have h1 : m1 = 1 := by omega
            subst h1; simp
        · have h2 : m2 = 0 := by omega
          have h1 : m1 = 0 := by omega
          subst h2; subst h1; simp
      · have h3 : m3 = 0 := by omega
        subst h3
        rcases (show m2 = 0 ∨ m2 = 1 by omega) with rfl | rfl
        · have h1 : m1 = 2 := by omega
          subst h1; simp
        · have h1 : m1 = 0 := by omega
          subst h1; simp
    · have h4 : m4 = 0 := by omega
      have h3 : m3 = 0 := by omega
      have h2 : m2 = 0 := by omega
      have h1 : m1 = 1 := by omega
      subst h4; subst h3; subst h2; subst h1; simp
  · have h5 : m5 = 0 := by omega
    have h4 : m4 = 0 := by omega
    have h3 : m3 = 0 := by omega
    have h2 : m2 = 0 := by omega
    have h1 : m1 = 0 := by omega
    subst h5; subst h4; subst h3; subst h2; subst h1; simp

/-- Integer form of the 11-partition deficit identity (scaled by 6, zero ℝ arithmetic). -/
private theorem k6_max4_deficit_int (m1 m2 m3 m4 m5 m6 : ℕ)
    (hsum : m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5 + 6 * m6 = 6) :
    6 * (((max (m1 + m2 + m3 + m4 + m5 + m6) 4 : ℕ) : ℤ) - ((m1 + m2 + m3 + m4 + m5 + m6 : ℕ) : ℤ)) =
      ((90 * m6 + 18 * (m4 * m2) + (if m2 = 3 then 6 else 0) : ℕ) : ℤ)
      + 6 * (((10 * m5 + 60 * m6 : ℕ) : ℤ)
          + ((m3 + 4 * m4 + 10 * m5 + 20 * m6 : ℕ) : ℤ) *
              ((m2 + 3 * m3 + 6 * m4 + 10 * m5 + 15 * m6 : ℕ) : ℤ)
          - ((3 * m3 + 24 * m4 + 100 * m5 + 300 * m6 : ℕ) : ℤ))
      + 6 * ((m4 + 5 * m5 + 15 * m6 : ℕ) : ℤ)
      - 12 * ((m3 * (m3 - 1) + 20 * m6 : ℕ) : ℤ)
      - 36 * ((m4 * m2 + 15 * m6 : ℕ) : ℤ)
      - 78 * ((m5 + 6 * m6 : ℕ) : ℤ)
      + 726 * (m6 : ℤ) := by
  rcases k6_partitions_of_6 m1 m2 m3 m4 m5 m6 hsum with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> decide

/-- Pure-arithmetic helper: verifies the 11-partition deficit identity on block-size multiplicities. -/
private theorem k6_max4_deficit_arith (m1 m2 m3 m4 m5 m6 : ℕ)
    (hsum : m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5 + 6 * m6 = 6) :
    ((max (m1 + m2 + m3 + m4 + m5 + m6) 4 : ℕ) : ℝ) - ((m1 + m2 + m3 + m4 + m5 + m6 : ℕ) : ℝ) =
      (1 / 6 : ℝ) * ((90 * m6 + 18 * (m4 * m2) + (if m2 = 3 then 6 else 0) : ℕ) : ℝ)
      + (((10 * m5 + 60 * m6 : ℕ) : ℝ)
          + ((m3 + 4 * m4 + 10 * m5 + 20 * m6 : ℕ) : ℝ) *
              ((m2 + 3 * m3 + 6 * m4 + 10 * m5 + 15 * m6 : ℕ) : ℝ)
          - ((3 * m3 + 24 * m4 + 100 * m5 + 300 * m6 : ℕ) : ℝ))
      + ((m4 + 5 * m5 + 15 * m6 : ℕ) : ℝ)
      - 2 * ((m3 * (m3 - 1) + 20 * m6 : ℕ) : ℝ)
      - 6 * ((m4 * m2 + 15 * m6 : ℕ) : ℝ)
      - 13 * ((m5 + 6 * m6 : ℕ) : ℝ)
      + 121 * (m6 : ℝ) := by
  have hint : ((6 : ℤ) : ℝ) * (((max (m1 + m2 + m3 + m4 + m5 + m6) 4 : ℕ) : ℝ) -
        ((m1 + m2 + m3 + m4 + m5 + m6 : ℕ) : ℝ)) =
      ((90 * m6 + 18 * (m4 * m2) + (if m2 = 3 then 6 else 0) : ℕ) : ℝ)
      + 6 * (((10 * m5 + 60 * m6 : ℕ) : ℝ)
          + ((m3 + 4 * m4 + 10 * m5 + 20 * m6 : ℕ) : ℝ) *
              ((m2 + 3 * m3 + 6 * m4 + 10 * m5 + 15 * m6 : ℕ) : ℝ)
          - ((3 * m3 + 24 * m4 + 100 * m5 + 300 * m6 : ℕ) : ℝ))
      + 6 * ((m4 + 5 * m5 + 15 * m6 : ℕ) : ℝ)
      - 12 * ((m3 * (m3 - 1) + 20 * m6 : ℕ) : ℝ)
      - 36 * ((m4 * m2 + 15 * m6 : ℕ) : ℝ)
      - 78 * ((m5 + 6 * m6 : ℕ) : ℝ)
      + 726 * (m6 : ℝ) := by
    exact_mod_cast k6_max4_deficit_int m1 m2 m3 m4 m5 m6 hsum
  push_cast at hint ⊢
  linarith

/-- Pointwise exact partition-lattice Mobius identity on `Fin 6` for `(4 - |P|)_+`:
for EVERY partition `P` of `Fin 6` into nonempty disjoint blocks,
`max(|P|, 4) - |P| = (1/6) n222 + n321 + n411 - 2 n33 - 6 n42 - 13 n51 + 121 n6`. -/
private theorem k6_max4_deficit_identity (c : Slot .undirLoopless 6 → Fin 2) :
    let I222 := k6I222
    let I321 := k6I321
    let I4 := k6I4
    let I3 := k6I3
    let I5 := k6I5
    ((max (Dnum (k6Graph c)) 4 : ℕ) : ℝ) - (Dnum (k6Graph c) : ℝ) =
      (1 / 6 : ℝ) * ((I222.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2 ∧ IsK6Block c (ab.1 ∪ ab.2)ᶜ).card : ℝ)
      + ((I321.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2).card : ℝ)
      + ((I4.filter fun A => IsK6Block c A).card : ℝ)
      - 2 * ((I3.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ).card : ℝ)
      - 6 * ((I4.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ).card : ℝ)
      - 13 * ((I5.filter fun A => IsK6Block c A).card : ℝ)
      + 121 * (if IsK6Block c Finset.univ then (1 : ℝ) else 0) := by
  classical
  intro I222 I321 I4 I3 I5
  rw [Dnum_k6Graph_eq_card_part c]
  let P := k6Part c
  have hsum6 : ∑ B ∈ P, B.card = 6 := k6Part_sum_card c
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin 6))) id := k6Part_pairwise_disjoint c
  have hne_blk : ∀ B ∈ P, 1 ≤ B.card := fun B hB => Finset.card_pos.mpr (k6Part_nonempty_block c hB)
  have hcov : P.biUnion id = Finset.univ := k6Part_biUnion_eq_univ c
  have hblk_iff : ∀ S : Finset (Fin 6), S.Nonempty → (IsK6Block c S ↔ ∃ B ∈ P, S ⊆ B) :=
    fun S hS => isK6Block_iff_exists_part c hS
  have huniq : ∀ {S B₁ B₂ : Finset (Fin 6)}, S.Nonempty → B₁ ∈ P → B₂ ∈ P → S ⊆ B₁ → S ⊆ B₂ →
      B₁ = B₂ := by
    intro S B₁ B₂ ⟨x, hx⟩ hB₁ hB₂ h1 h2
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hB₁ hB₂ hne) (h1 hx) (h2 hx)
  -- Block-size multiplicity counts n_k = #{B ∈ P | B.card = k}
  let n : ℕ → ℕ := fun k => (P.filter fun B => B.card = k).card
  have hsum_f : ∀ f : ℕ → ℕ,
      ∑ B ∈ P, f B.card = n 1 * f 1 + n 2 * f 2 + n 3 * f 3 + n 4 * f 4 + n 5 * f 5 + n 6 * f 6 := by
    intro f
    have hmaps : ∀ B ∈ P, B.card ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by
      intro B hB
      have h1 := hne_blk B hB
      have h6 : B.card ≤ 6 := by simpa using Finset.card_le_univ B
      interval_cases h : B.card <;> decide
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ k ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
        ∑ B ∈ P.filter (fun B => B.card = k), f B.card = n k * f k := by
      intro k _
      have hc : ∀ B ∈ P.filter (fun B => B.card = k), f B.card = f k := fun B hB => by
        rw [(Finset.mem_filter.mp hB).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hfib]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  have hsum_n : n 1 + 2 * n 2 + 3 * n 3 + 4 * n 4 + 5 * n 5 + 6 * n 6 = 6 := by
    have h := hsum_f id
    dsimp only [id] at h
    rw [hsum6] at h
    omega
  have hcard_P : P.card = n 1 + n 2 + n 3 + n 4 + n 5 + n 6 := by
    have h := hsum_f (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h
  have hcount_single : ∀ k : ℕ, 1 ≤ k →
      ((Finset.powersetCard k (Finset.univ : Finset (Fin 6))).filter
        fun A => IsK6Block c A).card = ∑ B ∈ P, B.card.choose k := by
    intro k hk
    have hbi : ((Finset.powersetCard k (Finset.univ : Finset (Fin 6))).filter
        fun A => IsK6Block c A) = P.biUnion fun B => Finset.powersetCard k B := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hAk, hblk⟩
        rcases (hblk_iff A (Finset.card_pos.mp (by omega))).mp hblk with ⟨B, hB, hsub⟩
        exact ⟨B, hB, hsub, hAk⟩
      · rintro ⟨B, hB, hsub, hAk⟩
        exact ⟨hAk, (hblk_iff A (Finset.card_pos.mp (by omega))).mpr ⟨B, hB, hsub⟩⟩
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun B _ => Finset.card_powersetCard k B
    · intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A h1 h2
      have hAc := (Finset.mem_powersetCard.mp h1).2
      exact hne (huniq (Finset.card_pos.mp (by omega)) hB₁ hB₂
        (Finset.mem_powersetCard.mp h1).1 (Finset.mem_powersetCard.mp h2).1)
  -- Helper: if n 6 = 1 then IsK6Block c S holds for every S
  have h6_iff : IsK6Block c Finset.univ ↔ n 6 = 1 := by
    constructor
    · intro huniv
      rcases (hblk_iff Finset.univ (by decide)).mp huniv with ⟨B, hB, hsub⟩
      have hB6 : B.card = 6 := by
        have h1 : 6 ≤ B.card := by simpa using Finset.card_le_card hsub
        have h2 : B.card ≤ 6 := by simpa using Finset.card_le_univ B
        omega
      have hpos : 1 ≤ n 6 := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hB6⟩⟩
      omega
    · intro hn6
      obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < n 6)
      have hBP := (Finset.mem_filter.mp hB).1
      have hB6 := (Finset.mem_filter.mp hB).2
      have hBu : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hB6)
      exact (hblk_iff Finset.univ (by decide)).mpr ⟨B, hBP, hBu ▸ Subset.rfl⟩
  have hblk_of_n6 : n 6 = 1 → ∀ S : Finset (Fin 6), IsK6Block c S := by
    intro hn6 S u _ v _
    exact h6_iff.mpr hn6 u (Finset.mem_univ _) v (Finset.mem_univ _)
  -- Term 7: indicator of IsK6Block c univ
  have hT7 : (if IsK6Block c Finset.univ then (1 : ℝ) else 0) = (n 6 : ℝ) := by
    by_cases h : n 6 = 1
    · rw [ite_eq_left (h6_iff.mpr h), h]; norm_num
    · have h0 : n 6 = 0 := by omega
      rw [ite_eq_right (fun hu => h (h6_iff.mp hu)), h0]; norm_num
  -- Term 6: I5 single-block count = n 5 + 6 * n 6
  have hT6 : (I5.filter fun A => IsK6Block c A).card = n 5 + 6 * n 6 := by
    change ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 6))).filter fun A => IsK6Block c A).card = _
    rw [hcount_single 5 (by omega), hsum_f (fun k => k.choose 5)]
    norm_num [Nat.choose]; omega
  -- Term 3: I4 single-block count = n 4 + 5 * n 5 + 15 * n 6
  have hT3 : (I4.filter fun A => IsK6Block c A).card = n 4 + 5 * n 5 + 15 * n 6 := by
    change ((Finset.powersetCard 4 (Finset.univ : Finset (Fin 6))).filter fun A => IsK6Block c A).card = _
    rw [hcount_single 4 (by omega), hsum_f (fun k => k.choose 4)]
    norm_num [Nat.choose]; omega
  -- Term 5: I4 complementary-block count = n 4 * n 2 + 15 * n 6
  have hT5 : (I4.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ).card = n 4 * n 2 + 15 * n 6 := by
    by_cases hn6 : n 6 = 1
    · have hfil : (I4.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ) = I4 := by
        ext A; simp [hblk_of_n6 hn6]
      have hI4_card : I4.card = 15 := card_k6I4
      rw [hfil, hI4_card]
      have h40 : n 4 = 0 := by omega
      rw [h40, hn6]; norm_num
    · have hn60 : n 6 = 0 := by omega
      have hmem_char : ∀ A : Finset (Fin 6),
          A ∈ (I4.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ) ↔
            A ∈ P ∧ A.card = 4 ∧ Aᶜ ∈ P := by
        intro A
        simp only [I4, k6I4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨hA4, hblkA, hblkAc⟩
          have hAc2 : Aᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hA4]
          rcases (hblk_iff A (Finset.card_pos.mp (by omega))).mp hblkA with ⟨B₁, hB₁, hAB₁⟩
          rcases (hblk_iff Aᶜ (Finset.card_pos.mp (by omega))).mp hblkAc with ⟨B₂, hB₂, hAcB₂⟩
          have hBne : B₁ ≠ B₂ := by
            intro heq; subst heq
            have huniv : Finset.univ ⊆ B₁ := by
              intro x _; by_cases hx : x ∈ A; exact hAB₁ hx; exact hAcB₂ (Finset.mem_compl.mpr hx)
            have h6 : B₁.card = 6 := le_antisymm (by simpa using Finset.card_le_univ B₁)
              (by simpa using Finset.card_le_card huniv)
            have : 1 ≤ n 6 := Finset.card_pos.mpr ⟨B₁, Finset.mem_filter.mpr ⟨hB₁, h6⟩⟩
            omega
          have hdisj12 : Disjoint B₁ B₂ := hdisj hB₁ hB₂ hBne
          have hsum12 : B₁.card + B₂.card ≤ 6 := by
            rw [← Finset.card_union_of_disjoint hdisj12]
            simpa using Finset.card_le_univ (B₁ ∪ B₂)
          have hle1 : 4 ≤ B₁.card := hA4 ▸ Finset.card_le_card hAB₁
          have hle2 : 2 ≤ B₂.card := hAc2 ▸ Finset.card_le_card hAcB₂
          have hAB1_eq : A = B₁ := Finset.eq_of_subset_of_card_le hAB₁ (by omega)
          have hAcB2_eq : Aᶜ = B₂ := Finset.eq_of_subset_of_card_le hAcB₂ (by omega)
          exact ⟨hAB1_eq ▸ hB₁, hA4, hAcB2_eq ▸ hB₂⟩
        · rintro ⟨hAP, hA4, hAcP⟩
          have hAc2 : Aᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hA4]
          exact ⟨hA4,
            (hblk_iff A (Finset.card_pos.mp (by omega))).mpr ⟨A, hAP, Subset.rfl⟩,
            (hblk_iff Aᶜ (Finset.card_pos.mp (by omega))).mpr ⟨Aᶜ, hAcP, Subset.rfl⟩⟩
      by_cases h42 : n 4 = 1 ∧ n 2 = 1
      · obtain ⟨B4, hB4⟩ := Finset.card_eq_one.mp h42.1
        obtain ⟨B2, hB2⟩ := Finset.card_eq_one.mp h42.2
        have hB4m : B4 ∈ P ∧ B4.card = 4 := by
          have : B4 ∈ P.filter fun B => B.card = 4 := by rw [hB4]; exact Finset.mem_singleton_self _
          exact Finset.mem_filter.mp this
        have hB2m : B2 ∈ P ∧ B2.card = 2 := by
          have : B2 ∈ P.filter fun B => B.card = 2 := by rw [hB2]; exact Finset.mem_singleton_self _
          exact Finset.mem_filter.mp this
        have hB42ne : B4 ≠ B2 := fun h => by rw [h, hB2m.2] at hB4m; omega
        have hB4c : B4ᶜ = B2 := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            by_contra hx2
            have hdisj42 : Disjoint B4 B2 := hdisj hB4m.1 hB2m.1 hB42ne
            have hcardu : (B4 ∪ B2).card = 6 := by
              rw [Finset.card_union_of_disjoint hdisj42, hB4m.2, hB2m.2]
            have hu : B4 ∪ B2 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcardu)
            have hxmem : x ∈ B4 ∪ B2 := hu ▸ Finset.mem_univ x
            rcases Finset.mem_union.mp hxmem with h1 | h2
            · exact (Finset.mem_compl.mp hx) h1
            · exact hx2 h2
          · rw [Finset.card_compl, Fintype.card_fin, hB4m.2, hB2m.2]
        have heq : (I4.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ) = {B4} := by
          ext A
          rw [hmem_char, Finset.mem_singleton]
          constructor
          · rintro ⟨hAP, hA4, _⟩
            have : A ∈ P.filter fun B => B.card = 4 := Finset.mem_filter.mpr ⟨hAP, hA4⟩
            rw [hB4] at this; exact Finset.mem_singleton.mp this
          · rintro rfl
            exact ⟨hB4m.1, hB4m.2, hB4c ▸ hB2m.1⟩
        rw [heq, Finset.card_singleton, h42.1, h42.2, hn60]
      · have hempty : (I4.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro A hA
          rcases (hmem_char A).mp hA with ⟨hAP, hA4, hAcP⟩
          have hAc2 : Aᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hA4]
          have h4pos : 1 ≤ n 4 := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, hA4⟩⟩
          have h2pos : 1 ≤ n 2 := Finset.card_pos.mpr ⟨Aᶜ, Finset.mem_filter.mpr ⟨hAcP, hAc2⟩⟩
          omega
        rw [hempty, Finset.card_empty]
        have hzero : n 4 = 0 ∨ n 2 = 0 := by omega
        rcases hzero with h | h <;> simp [h, hn60]
  -- Term 4: I3 complementary-block count = n 3 * (n 3 - 1) + 20 * n 6
  have hT4 : (I3.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ).card =
      n 3 * (n 3 - 1) + 20 * n 6 := by
    by_cases hn6 : n 6 = 1
    · have hfil : (I3.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ) = I3 := by
        ext A; simp [hblk_of_n6 hn6]
      have hI3_card : I3.card = 20 := card_k6I3
      rw [hfil, hI3_card]
      have h30 : n 3 = 0 := by omega
      rw [h30, hn6]
    · have hn60 : n 6 = 0 := by omega
      have hmem_char : ∀ A : Finset (Fin 6),
          A ∈ (I3.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ) ↔
            A ∈ P ∧ A.card = 3 ∧ Aᶜ ∈ P := by
        intro A
        simp only [I3, k6I3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨hA3, hblkA, hblkAc⟩
          have hAc3 : Aᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hA3]
          rcases (hblk_iff A (Finset.card_pos.mp (by omega))).mp hblkA with ⟨B₁, hB₁, hAB₁⟩
          rcases (hblk_iff Aᶜ (Finset.card_pos.mp (by omega))).mp hblkAc with ⟨B₂, hB₂, hAcB₂⟩
          have hBne : B₁ ≠ B₂ := by
            intro heq; subst heq
            have huniv : Finset.univ ⊆ B₁ := by
              intro x _; by_cases hx : x ∈ A; exact hAB₁ hx; exact hAcB₂ (Finset.mem_compl.mpr hx)
            have h6 : B₁.card = 6 := le_antisymm (by simpa using Finset.card_le_univ B₁)
              (by simpa using Finset.card_le_card huniv)
            have : 1 ≤ n 6 := Finset.card_pos.mpr ⟨B₁, Finset.mem_filter.mpr ⟨hB₁, h6⟩⟩
            omega
          have hdisj12 : Disjoint B₁ B₂ := hdisj hB₁ hB₂ hBne
          have hsum12 : B₁.card + B₂.card ≤ 6 := by
            rw [← Finset.card_union_of_disjoint hdisj12]
            simpa using Finset.card_le_univ (B₁ ∪ B₂)
          have hle1 : 3 ≤ B₁.card := hA3 ▸ Finset.card_le_card hAB₁
          have hle2 : 3 ≤ B₂.card := hAc3 ▸ Finset.card_le_card hAcB₂
          have hAB1_eq : A = B₁ := Finset.eq_of_subset_of_card_le hAB₁ (by omega)
          have hAcB2_eq : Aᶜ = B₂ := Finset.eq_of_subset_of_card_le hAcB₂ (by omega)
          exact ⟨hAB1_eq ▸ hB₁, hA3, hAcB2_eq ▸ hB₂⟩
        · rintro ⟨hAP, hA3, hAcP⟩
          have hAc3 : Aᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hA3]
          exact ⟨hA3,
            (hblk_iff A (Finset.card_pos.mp (by omega))).mpr ⟨A, hAP, Subset.rfl⟩,
            (hblk_iff Aᶜ (Finset.card_pos.mp (by omega))).mpr ⟨Aᶜ, hAcP, Subset.rfl⟩⟩
      by_cases h33 : n 3 = 2
      · have heq : (I3.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ) =
            P.filter fun B => B.card = 3 := by
          ext A
          rw [hmem_char, Finset.mem_filter]
          constructor
          · exact fun h => ⟨h.1, h.2.1⟩
          · rintro ⟨hAP, hA3⟩
            refine ⟨hAP, hA3, ?_⟩
            have hmem : A ∈ P.filter fun B => B.card = 3 := Finset.mem_filter.mpr ⟨hAP, hA3⟩
            have her : ((P.filter fun B => B.card = 3).erase A).card = 1 := by
              rw [Finset.card_erase_of_mem hmem]; change n 3 - 1 = 1; omega
            obtain ⟨B₂, hB₂⟩ := Finset.card_pos.mp (by omega : 0 < ((P.filter fun B => B.card = 3).erase A).card)
            have hne : B₂ ≠ A := (Finset.mem_erase.mp hB₂).1
            have hB₂m := Finset.mem_filter.mp (Finset.mem_erase.mp hB₂).2
            have hAc_eq : Aᶜ = B₂ := by
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                by_contra hx2
                have hdisjAB : Disjoint A B₂ := hdisj hAP hB₂m.1 hne.symm
                have hcardu : (A ∪ B₂).card = 6 := by
                  rw [Finset.card_union_of_disjoint hdisjAB, hA3, hB₂m.2]
                have hu : A ∪ B₂ = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcardu)
                rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h1 | h2
                · exact (Finset.mem_compl.mp hx) h1
                · exact hx2 h2
              · rw [Finset.card_compl, Fintype.card_fin, hA3, hB₂m.2]
            exact hAc_eq ▸ hB₂m.1
        rw [heq]; change n 3 = n 3 * (n 3 - 1) + 20 * n 6; rw [h33, hn60]
      · have hempty : (I3.filter fun A => IsK6Block c A ∧ IsK6Block c Aᶜ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro A hA
          rcases (hmem_char A).mp hA with ⟨hAP, hA3, hAcP⟩
          have hAc3 : Aᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hA3]
          have hne : A ≠ Aᶜ := by
            intro h
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            have : x ∈ Aᶜ := h ▸ hx
            exact (Finset.mem_compl.mp this) hx
          have hsub : ({A, Aᶜ} : Finset (Finset (Fin 6))) ⊆ P.filter fun B => B.card = 3 := by
            intro B hB
            rcases Finset.mem_insert.mp hB with rfl | hB2
            · exact Finset.mem_filter.mpr ⟨hAP, hA3⟩
            · rw [Finset.mem_singleton.mp hB2]; exact Finset.mem_filter.mpr ⟨hAcP, hAc3⟩
          have h2le : 2 ≤ n 3 := (Finset.card_pair hne) ▸ Finset.card_le_card hsub
          omega
        rw [hempty, Finset.card_empty]
        have hle1 : n 3 ≤ 1 := by omega
        have : n 3 * (n 3 - 1) = 0 := by interval_cases (n 3) <;> simp
        omega
  -- Term 2: I321 count via disjoint split into same-block and distinct-block pairs
  have hT2 : (I321.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2).card +
      (3 * n 3 + 24 * n 4 + 100 * n 5 + 300 * n 6) =
      (10 * n 5 + 60 * n 6) +
      (n 3 + 4 * n 4 + 10 * n 5 + 20 * n 6) * (n 2 + 3 * n 3 + 6 * n 4 + 10 * n 5 + 15 * n 6) := by
    let Ssame := P.biUnion fun B =>
      (Finset.powersetCard 3 B).biUnion fun A =>
        (Finset.powersetCard 2 (B \ A)).image fun C => (A, C)
    let Sdiff := P.biUnion fun B₁ =>
      (P.erase B₁).biUnion fun B₂ =>
        (Finset.powersetCard 3 B₁).biUnion fun A =>
          (Finset.powersetCard 2 B₂).image fun C => (A, C)
    have hunion : (I321.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2) = Ssame ∪ Sdiff := by
      ext ⟨A, C⟩
      simp only [I321, mem_k6I321, Ssame, Sdiff, Finset.mem_filter, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hA3, hC2, hAC⟩, hblkA, hblkC⟩
        rcases (hblk_iff A (Finset.card_pos.mp (by omega))).mp hblkA with ⟨B₁, hB₁, hAB₁⟩
        rcases (hblk_iff C (Finset.card_pos.mp (by omega))).mp hblkC with ⟨B₂, hB₂, hCB₂⟩
        by_cases hEq : B₁ = B₂
        · subst hEq
          left
          refine ⟨B₁, hB₁, A, ⟨hAB₁, hA3⟩, C, ⟨Finset.subset_sdiff.mpr ⟨hCB₂, hAC.symm⟩, hC2⟩, rfl, rfl⟩
        · right
          exact ⟨B₁, hB₁, B₂, ⟨Ne.symm hEq, hB₂⟩, A, ⟨hAB₁, hA3⟩, C, ⟨hCB₂, hC2⟩, rfl, rfl⟩
      · rintro (⟨B, hB, A', ⟨hA'B, hA'3⟩, C', ⟨hC'B, hC'2⟩, rfl, rfl⟩ |
                ⟨B₁, hB₁, B₂, ⟨hBne, hB₂⟩, A', ⟨hA'B, hA'3⟩, C', ⟨hC'B, hC'2⟩, rfl, rfl⟩)
        · have hsd := Finset.subset_sdiff.mp hC'B
          exact ⟨⟨hA'3, hC'2, hsd.2.symm⟩,
            (hblk_iff A' (Finset.card_pos.mp (by omega))).mpr ⟨B, hB, hA'B⟩,
            (hblk_iff C' (Finset.card_pos.mp (by omega))).mpr ⟨B, hB, hsd.1⟩⟩
        · exact ⟨⟨hA'3, hC'2, (hdisj hB₁ hB₂ hBne.symm).mono hA'B hC'B⟩,
            (hblk_iff A' (Finset.card_pos.mp (by omega))).mpr ⟨B₁, hB₁, hA'B⟩,
            (hblk_iff C' (Finset.card_pos.mp (by omega))).mpr ⟨B₂, hB₂, hC'B⟩⟩
    have hsd_disj : Disjoint Ssame Sdiff := by
      rw [Finset.disjoint_left]
      intro ⟨A, C⟩ h1 h2
      simp only [Ssame, Sdiff, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨B, hB, A₁, ⟨hAB, hA3⟩, C₁, ⟨hCB, hC2⟩, rfl, rfl⟩
      rcases h2 with ⟨B₁, hB₁, B₂, ⟨hBne, hB₂⟩, A₂, ⟨hAB₁, _⟩, C₂, ⟨hCB₂, _⟩, hAe, hCe⟩
      subst hAe; subst hCe
      have h1e := huniq (Finset.card_pos.mp (by omega)) hB hB₁ hAB hAB₁
      have h2e := huniq (Finset.card_pos.mp (by omega)) hB hB₂ (Finset.subset_sdiff.mp hCB).1 hCB₂
      exact hBne (h2e.symm.trans h1e)
    have hsame_card : Ssame.card = ∑ B ∈ P, B.card.choose 3 * (B.card - 3).choose 2 := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.card_biUnion]
        · have hterm : ∀ A ∈ Finset.powersetCard 3 B,
              ((Finset.powersetCard 2 (B \ A)).image fun C => (A, C)).card = (B.card - 3).choose 2 := by
            intro A hA
            have hA' := Finset.mem_powersetCard.mp hA
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
              Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hA'.1, hA'.2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
        · intro A₁ _ A₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro ⟨A, C⟩ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, he1⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, he2⟩
          exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
      · intro B₁ hB₁ B₂ hB₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨A, C⟩ h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨A₁, ⟨hAB₁, hA3⟩, _, _, rfl, _⟩
        rcases h2 with ⟨A₂, ⟨hAB₂, _⟩, _, _, hAe, _⟩
        subst hAe
        exact hne (huniq (Finset.card_pos.mp (by omega)) hB₁ hB₂ hAB₁ hAB₂)
    have hdiff_card : Sdiff.card =
        ∑ B₁ ∈ P, ∑ B₂ ∈ P.erase B₁, B₁.card.choose 3 * B₂.card.choose 2 := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun B₁ _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun B₂ _ => ?_
          rw [Finset.card_biUnion]
          · have hterm : ∀ A ∈ Finset.powersetCard 3 B₁,
                ((Finset.powersetCard 2 B₂).image fun C => (A, C)).card = B₂.card.choose 2 := by
              intro A _
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                Finset.card_powersetCard]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
          · intro A₁ _ A₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro ⟨A, C⟩ h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, he1⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, he2⟩
            exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
        · intro B₂ hB₂ B₂' hB₂' hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro ⟨A, C⟩ h1 h2
          simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨_, _, C₁, ⟨hCB, hC2⟩, _, rfl⟩
          rcases h2 with ⟨_, _, C₂, ⟨hCB', _⟩, _, hCe⟩
          subst hCe
          exact hne (huniq (Finset.card_pos.mp (by omega))
            (Finset.mem_of_mem_erase hB₂) (Finset.mem_of_mem_erase hB₂') hCB hCB')
      · intro B₁ hB₁ B₁' hB₁' hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨A, C⟩ h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, A₁, ⟨hAB, hA3⟩, _, _, rfl, _⟩
        rcases h2 with ⟨_, _, A₂, ⟨hAB', _⟩, _, _, hAe, _⟩
        subst hAe
        exact hne (huniq (Finset.card_pos.mp (by omega)) hB₁ hB₁' hAB hAB')
    have hdiag_add :
        (∑ B₁ ∈ P, ∑ B₂ ∈ P.erase B₁, B₁.card.choose 3 * B₂.card.choose 2) +
        (∑ B ∈ P, B.card.choose 3 * B.card.choose 2) =
        (∑ B ∈ P, B.card.choose 3) * (∑ B ∈ P, B.card.choose 2) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B₁ hB₁ => ?_
      rw [Finset.mul_sum, add_comm]
      exact Finset.add_sum_erase P (fun B₂ => B₁.card.choose 3 * B₂.card.choose 2) hB₁
    have hs_same : ∑ B ∈ P, B.card.choose 3 * (B.card - 3).choose 2 = 10 * n 5 + 60 * n 6 := by
      rw [hsum_f (fun k => k.choose 3 * (k - 3).choose 2)]; norm_num [Nat.choose]; omega
    have hs_diag : ∑ B ∈ P, B.card.choose 3 * B.card.choose 2 =
        3 * n 3 + 24 * n 4 + 100 * n 5 + 300 * n 6 := by
      rw [hsum_f (fun k => k.choose 3 * k.choose 2)]; norm_num [Nat.choose]; omega
    have hs_c3 : ∑ B ∈ P, B.card.choose 3 = n 3 + 4 * n 4 + 10 * n 5 + 20 * n 6 := by
      rw [hsum_f (fun k => k.choose 3)]; norm_num [Nat.choose]; omega
    have hs_c2 : ∑ B ∈ P, B.card.choose 2 = n 2 + 3 * n 3 + 6 * n 4 + 10 * n 5 + 15 * n 6 := by
      rw [hsum_f (fun k => k.choose 2)]; norm_num [Nat.choose]; omega
    rw [hunion, Finset.card_union_of_disjoint hsd_disj, hsame_card, hdiff_card]
    rw [hs_same]
    rw [hs_diag, hs_c3, hs_c2] at hdiag_add
    omega
  -- Term 1: I222 count = 90 * n 6 + 18 * (n 4 * n 2) + 6 * (if n 2 = 3 then 1 else 0)
  have hT1 : (I222.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2 ∧ IsK6Block c (ab.1 ∪ ab.2)ᶜ).card =
      90 * n 6 + 18 * (n 4 * n 2) + (if n 2 = 3 then 6 else 0) := by
    by_cases hn6 : n 6 = 1
    · have hfil : (I222.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2 ∧ IsK6Block c (ab.1 ∪ ab.2)ᶜ) =
          I222 := by
        ext ab; simp [hblk_of_n6 hn6]
      have hcard : I222.card = 90 := card_k6I222
      rw [hfil, hcard]
      have h40 : n 4 = 0 := by omega
      have h20 : n 2 = 0 := by omega
      simp [hn6, h40, h20]
    · by_cases h42 : n 4 = 1 ∧ n 2 = 1
      · obtain ⟨B4, hB4⟩ := Finset.card_eq_one.mp h42.1
        obtain ⟨B2, hB2⟩ := Finset.card_eq_one.mp h42.2
        have hB4m : B4 ∈ P ∧ B4.card = 4 :=
          Finset.mem_filter.mp (hB4 ▸ Finset.mem_singleton_self B4)
        have hB2m : B2 ∈ P ∧ B2.card = 2 :=
          Finset.mem_filter.mp (hB2 ▸ Finset.mem_singleton_self B2)
        have hBne : B4 ≠ B2 := fun h => by rw [h, hB2m.2] at hB4m; omega
        have hdisj42 : Disjoint B4 B2 := hdisj hB4m.1 hB2m.1 hBne
        have hu42 : B4 ∪ B2 = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj42, hB4m.2, hB2m.2]; decide)
        have hPeq : P = {B4, B2} := by
          ext B
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hB
            by_contra hnot
            push Not at hnot
            obtain ⟨x, hx⟩ := k6Part_nonempty_block c hB
            rcases Finset.mem_union.mp (hu42 ▸ Finset.mem_univ x) with h4 | h2
            · exact Finset.disjoint_left.mp (hdisj hB hB4m.1 hnot.1) hx h4
            · exact Finset.disjoint_left.mp (hdisj hB hB2m.1 hnot.2) hx h2
          · rintro (rfl | rfl); exact hB4m.1; exact hB2m.1
        have hB4c : B4ᶜ = B2 := by
          ext x; simp only [Finset.mem_compl]
          constructor
          · intro hx4
            rcases Finset.mem_union.mp (hu42 ▸ Finset.mem_univ x) with h4 | h2
            · exact (hx4 h4).elim
            · exact h2
          · exact fun hx2 hx4 => Finset.disjoint_left.mp hdisj42 hx4 hx2
        let F1 := (Finset.powersetCard 2 B4).image fun C => (B2, C)
        let F2 := (Finset.powersetCard 2 B4).image fun A => (A, B2)
        let F3 := (Finset.powersetCard 2 B4).image fun A => (A, B4 \ A)
        have heq_u : (I222.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2 ∧ IsK6Block c (ab.1 ∪ ab.2)ᶜ) =
            (F1 ∪ F2) ∪ F3 := by
          ext ⟨A, C⟩
          simp only [I222, mem_k6I222, F1, F2, F3, Finset.mem_filter,
            Finset.mem_union, Finset.mem_image, Finset.mem_powersetCard, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hA2, hC2, hAC⟩, hblkA, hblkC, hblkD⟩
            have hD2 : (A ∪ C)ᶜ.card = 2 := by
              rw [Finset.card_compl, Finset.card_union_of_disjoint hAC, Fintype.card_fin, hA2, hC2]
            have hsub_or : ∀ S : Finset (Fin 6), S.card = 2 → IsK6Block c S → S = B2 ∨ S ⊆ B4 := by
              intro S hS2 hblk
              rcases (hblk_iff S (Finset.card_pos.mp (by omega))).mp hblk with ⟨B, hB, hSB⟩
              rw [hPeq] at hB
              rcases Finset.mem_insert.mp hB with rfl | hB2'
              · exact Or.inr hSB
              · rw [Finset.mem_singleton.mp hB2'] at hSB
                exact Or.inl (Finset.eq_of_subset_of_card_le hSB (by omega))
            rcases hsub_or A hA2 hblkA with rfl | hAB4
            · left; left
              have hCB4 : C ⊆ B4 := by
                intro x hx
                rcases Finset.mem_union.mp (hu42 ▸ Finset.mem_univ x) with h4 | h2
                · exact h4
                · exact (Finset.disjoint_left.mp hAC h2 hx).elim
              exact ⟨C, ⟨hCB4, hC2⟩, rfl, rfl⟩
            · rcases hsub_or C hC2 hblkC with rfl | hCB4
              · left; right; exact ⟨A, ⟨hAB4, hA2⟩, rfl, rfl⟩
              · right
                have hAC_eq : A ∪ C = B4 :=
                  Finset.eq_of_subset_of_card_le (Finset.union_subset hAB4 hCB4)
                    (by rw [Finset.card_union_of_disjoint hAC, hA2, hC2, hB4m.2])
                have hC_eq : C = B4 \ A := by
                  rw [← hAC_eq]; ext x
                  simp only [Finset.mem_sdiff, Finset.mem_union]
                  exact ⟨fun hx => ⟨Or.inr hx, fun ha => Finset.disjoint_left.mp hAC ha hx⟩,
                    fun ⟨h1, h2⟩ => h1.resolve_left h2⟩
                exact ⟨A, ⟨hAB4, hA2⟩, rfl, hC_eq.symm⟩
          · rintro ((⟨C', ⟨hC'B4, hC'2⟩, rfl, rfl⟩ | ⟨A', ⟨hA'B4, hA'2⟩, rfl, rfl⟩) |
                    ⟨A', ⟨hA'B4, hA'2⟩, rfl, rfl⟩)
            · have hDc : (B2 ∪ C')ᶜ = B4 \ C' := by
                ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
                constructor
                · intro h; push Not at h
                  rcases Finset.mem_union.mp (hu42 ▸ Finset.mem_univ x) with h4 | h2
                  · exact ⟨h4, h.2⟩
                  · exact (h.1 h2).elim
                · rintro ⟨h4, hnc⟩ (h2 | hc)
                  · exact Finset.disjoint_left.mp hdisj42 h4 h2
                  · exact hnc hc
              have hdisj_c := hdisj42.symm.mono_right hC'B4
              have hD2 : (B2 ∪ C')ᶜ.card = 2 := by
                rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj_c, Fintype.card_fin, hB2m.2, hC'2]
              exact ⟨⟨hB2m.2, hC'2, hdisj_c⟩,
                (hblk_iff B2 (Finset.card_pos.mp (by omega))).mpr ⟨B2, hB2m.1, Subset.rfl⟩,
                (hblk_iff C' (Finset.card_pos.mp (by omega))).mpr ⟨B4, hB4m.1, hC'B4⟩,
                (hblk_iff (B2 ∪ C')ᶜ (Finset.card_pos.mp (by omega))).mpr ⟨B4, hB4m.1, hDc ▸ Finset.sdiff_subset⟩⟩
            · have hDc : (A' ∪ B2)ᶜ = B4 \ A' := by
                ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
                constructor
                · intro h; push Not at h
                  rcases Finset.mem_union.mp (hu42 ▸ Finset.mem_univ x) with h4 | h2
                  · exact ⟨h4, h.1⟩
                  · exact (h.2 h2).elim
                · rintro ⟨h4, hna⟩ (ha | h2)
                  · exact hna ha
                  · exact Finset.disjoint_left.mp hdisj42 h4 h2
              have hdisj_a := hdisj42.mono_left hA'B4
              have hD2 : (A' ∪ B2)ᶜ.card = 2 := by
                rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj_a, Fintype.card_fin, hA'2, hB2m.2]
              exact ⟨⟨hA'2, hB2m.2, hdisj_a⟩,
                (hblk_iff A' (Finset.card_pos.mp (by omega))).mpr ⟨B4, hB4m.1, hA'B4⟩,
                (hblk_iff B2 (Finset.card_pos.mp (by omega))).mpr ⟨B2, hB2m.1, Subset.rfl⟩,
                (hblk_iff (A' ∪ B2)ᶜ (Finset.card_pos.mp (by omega))).mpr ⟨B4, hB4m.1, hDc ▸ Finset.sdiff_subset⟩⟩
            · have hsd2 : (B4 \ A').card = 2 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA'B4, hB4m.2, hA'2]
              have huA : A' ∪ (B4 \ A') = B4 := Finset.union_sdiff_of_subset hA'B4
              exact ⟨⟨hA'2, hsd2, Finset.disjoint_sdiff⟩,
                (hblk_iff A' (Finset.card_pos.mp (by omega))).mpr ⟨B4, hB4m.1, hA'B4⟩,
                (hblk_iff (B4 \ A') (Finset.card_pos.mp (by omega))).mpr ⟨B4, hB4m.1, Finset.sdiff_subset⟩,
                (hblk_iff (A' ∪ (B4 \ A'))ᶜ (by rw [huA, hB4c]; exact Finset.card_pos.mp (by omega))).mpr
                  ⟨B2, hB2m.1, by rw [huA, hB4c]⟩⟩
        have hF12 : Disjoint F1 F2 := by
          rw [Finset.disjoint_left]
          intro ⟨A, C⟩ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, h1e⟩
          rcases Finset.mem_image.mp h2 with ⟨A', hA', h2e⟩
          have hAeq : A' = B2 := (Prod.mk.inj h2e).1.trans (Prod.mk.inj h1e).1.symm
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B2.card)
          exact Finset.disjoint_left.mp hdisj42 ((Finset.mem_powersetCard.mp hA').1 (hAeq ▸ hx)) hx
        have hF123 : Disjoint (F1 ∪ F2) F3 := by
          rw [Finset.disjoint_left]
          intro ⟨A, C⟩ h12 h3
          rcases Finset.mem_image.mp h3 with ⟨A', hA', h3e⟩
          have hA'B4 := (Finset.mem_powersetCard.mp hA').1
          rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨_, _, h1e⟩
            have hAeq : A' = B2 := (Prod.mk.inj h3e).1.trans (Prod.mk.inj h1e).1.symm
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B2.card)
            exact Finset.disjoint_left.mp hdisj42 (hA'B4 (hAeq ▸ hx)) hx
          · rcases Finset.mem_image.mp h2 with ⟨_, _, h2e⟩
            have hCeq : B4 \ A' = B2 := (Prod.mk.inj h3e).2.trans (Prod.mk.inj h2e).2.symm
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B2.card)
            exact Finset.disjoint_left.mp hdisj42 (Finset.sdiff_subset (hCeq ▸ hx)) hx
        have hcF1 : F1.card = 6 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_powersetCard, hB4m.2]; decide
        have hcF2 : F2.card = 6 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_powersetCard, hB4m.2]; decide
        have hcF3 : F3.card = 6 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_powersetCard, hB4m.2]; decide
        rw [heq_u, Finset.card_union_of_disjoint hF123, Finset.card_union_of_disjoint hF12,
          hcF1, hcF2, hcF3]
        have hn60 : n 6 = 0 := by omega
        simp [hn60, h42.1, h42.2]
      · by_cases h222 : n 2 = 3
        · have hall2 : ∀ B ∈ P, B.card = 2 := by
            intro B hB
            have h1 := hne_blk B hB
            have h6 : B.card ≤ 6 := by simpa using Finset.card_le_univ B
            have hne1 : B.card ≠ 1 := fun h => by
              have : 1 ≤ n 1 := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, h⟩⟩; omega
            have hne3 : B.card ≠ 3 := fun h => by
              have : 1 ≤ n 3 := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, h⟩⟩; omega
            have hne4 : B.card ≠ 4 := fun h => by
              have : 1 ≤ n 4 := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, h⟩⟩; omega
            have hne5 : B.card ≠ 5 := fun h => by
              have : 1 ≤ n 5 := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, h⟩⟩; omega
            have hne6 : B.card ≠ 6 := fun h => by
              have : 1 ≤ n 6 := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, h⟩⟩; omega
            omega
          have hP3 : P.card = 3 := by omega
          have heq : (I222.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2 ∧ IsK6Block c (ab.1 ∪ ab.2)ᶜ) =
              P.biUnion fun B₁ => (P.erase B₁).image fun B₂ => (B₁, B₂) := by
            ext ⟨A, C⟩
            simp only [I222, mem_k6I222, Finset.mem_filter, Finset.mem_biUnion,
              Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hA2, hC2, hAC⟩, hblkA, hblkC, _⟩
              rcases (hblk_iff A (Finset.card_pos.mp (by omega))).mp hblkA with ⟨B₁, hB₁, hAB₁⟩
              rcases (hblk_iff C (Finset.card_pos.mp (by omega))).mp hblkC with ⟨B₂, hB₂, hCB₂⟩
              have hAeq : A = B₁ := Finset.eq_of_subset_of_card_le hAB₁ (by rw [hall2 B₁ hB₁, hA2])
              have hCeq : C = B₂ := Finset.eq_of_subset_of_card_le hCB₂ (by rw [hall2 B₂ hB₂, hC2])
              have hne : B₂ ≠ B₁ := by
                intro heq
                obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
                have hxC : x ∈ C := by rwa [hCeq, heq, ← hAeq]
                exact Finset.disjoint_left.mp hAC hx hxC
              exact ⟨B₁, hB₁, B₂, ⟨hne, hB₂⟩, hAeq.symm, hCeq.symm⟩
            · rintro ⟨B₁, hB₁, B₂, ⟨hne, hB₂⟩, rfl, rfl⟩
              have hB12 : Disjoint B₁ B₂ := hdisj hB₁ hB₂ hne.symm
              have hrem_card : ((P.erase B₁).erase B₂).card = 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hB₂⟩),
                  Finset.card_erase_of_mem hB₁, hP3]
              obtain ⟨B₃, hB₃⟩ := Finset.card_pos.mp (by omega : 0 < ((P.erase B₁).erase B₂).card)
              have h3ne2 : B₃ ≠ B₂ := (Finset.mem_erase.mp hB₃).1
              have h3ne1 : B₃ ≠ B₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hB₃).2).1
              have hB₃P : B₃ ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hB₃).2).2
              have hDc : (B₁ ∪ B₂)ᶜ = B₃ := by
                apply Finset.eq_of_subset_of_card_le
                · intro x hx
                  have hx' : x ∈ P.biUnion id := hcov ▸ Finset.mem_univ x
                  rcases Finset.mem_biUnion.mp hx' with ⟨B, hBP, hxB⟩
                  have hne1 : B ≠ B₁ := fun h => (Finset.mem_compl.mp hx) (Finset.mem_union_left _ (h ▸ hxB))
                  have hne2 : B ≠ B₂ := fun h => (Finset.mem_compl.mp hx) (Finset.mem_union_right _ (h ▸ hxB))
                  have hBin : B ∈ (P.erase B₁).erase B₂ :=
                    Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hBP⟩⟩
                  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem_card
                  have h1 : B = z := Finset.mem_singleton.mp (hz ▸ hBin)
                  have h2 : B₃ = z := Finset.mem_singleton.mp (hz ▸ hB₃)
                  exact (h1.trans h2.symm) ▸ hxB
                · rw [Finset.card_compl, Finset.card_union_of_disjoint hB12, Fintype.card_fin,
                    hall2 B₁ hB₁, hall2 B₂ hB₂, hall2 B₃ hB₃P]
              exact ⟨⟨hall2 B₁ hB₁, hall2 B₂ hB₂, hB12⟩,
                (hblk_iff B₁ (Finset.card_pos.mp (by rw [hall2 B₁ hB₁]; omega))).mpr ⟨B₁, hB₁, Subset.rfl⟩,
                (hblk_iff B₂ (Finset.card_pos.mp (by rw [hall2 B₂ hB₂]; omega))).mpr ⟨B₂, hB₂, Subset.rfl⟩,
                (hblk_iff (B₁ ∪ B₂)ᶜ (Finset.card_pos.mp (by rw [hDc, hall2 B₃ hB₃P]; omega))).mpr
                  ⟨B₃, hB₃P, hDc ▸ Subset.rfl⟩⟩
          rw [heq, Finset.card_biUnion]
          · have hterm : ∀ B₁ ∈ P, ((P.erase B₁).image fun B₂ => (B₁, B₂)).card = 2 := by
              intro B₁ hB₁
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                Finset.card_erase_of_mem hB₁, hP3]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hP3]
            have hn60 : n 6 = 0 := by omega
            have hn40 : n 4 = 0 := by omega
            simp [hn60, hn40, h222]
          · intro B₁ _ B₁' _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro ⟨A, C⟩ h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, h1e⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, h2e⟩
            exact hne ((Prod.mk.inj h1e).1.trans (Prod.mk.inj h2e).1.symm)
        · -- Remaining partitions all have at least one odd-sized block, so I222 filter is empty!
          have hodd : ∃ B₀ ∈ P, B₀.card % 2 = 1 := by
            have h135 := k6_odd_block_of_sum6 (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) hsum_n hn6 h42 h222
            rcases h135 with h1 | h3 | h5
            · obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < n 1)
              have hm := Finset.mem_filter.mp hB
              exact ⟨B, hm.1, by omega⟩
            · obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < n 3)
              have hm := Finset.mem_filter.mp hB
              exact ⟨B, hm.1, by omega⟩
            · obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < n 5)
              have hm := Finset.mem_filter.mp hB
              exact ⟨B, hm.1, by omega⟩
          obtain ⟨B₀, hB₀, hB₀odd⟩ := hodd
          have hempty : (I222.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2 ∧ IsK6Block c (ab.1 ∪ ab.2)ᶜ) =
              ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            rintro ⟨A, C⟩ hACm
            simp only [I222, mem_k6I222, Finset.mem_filter] at hACm
            rcases hACm with ⟨⟨hA2, hC2, hAC⟩, hblkA, hblkC, hblkD⟩
            let D := (A ∪ C)ᶜ
            have hD2 : D.card = 2 := by
              rw [Finset.card_compl, Finset.card_union_of_disjoint hAC, Fintype.card_fin, hA2, hC2]
            have heven_inter : ∀ S : Finset (Fin 6), S.card = 2 → IsK6Block c S → (B₀ ∩ S).card % 2 = 0 := by
              intro S hS2 hblk
              rcases (hblk_iff S (Finset.card_pos.mp (by omega))).mp hblk with ⟨B, hB, hSB⟩
              by_cases hEq : B = B₀
              · subst hEq
                rw [Finset.inter_eq_right.mpr hSB, hS2]
              · have hd : Disjoint B₀ S := (hdisj hB₀ hB (Ne.symm hEq)).mono_right hSB
                rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
            have hB0_eq : B₀ = ((B₀ ∩ A) ∪ (B₀ ∩ C)) ∪ (B₀ ∩ D) := by
              ext x
              simp only [D, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
              by_cases hxA : x ∈ A
              · exact ⟨fun h => Or.inl (Or.inl ⟨h, hxA⟩), fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
              · by_cases hxC : x ∈ C
                · exact ⟨fun h => Or.inl (Or.inr ⟨h, hxC⟩), fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
                · exact ⟨fun h => Or.inr ⟨h, fun h' => h'.elim hxA hxC⟩, fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
            have hd1 : Disjoint (B₀ ∩ A) (B₀ ∩ C) := hAC.mono Finset.inter_subset_right Finset.inter_subset_right
            have hd2 : Disjoint ((B₀ ∩ A) ∪ (B₀ ∩ C)) (B₀ ∩ D) := by
              rw [Finset.disjoint_left]
              intro x h1 h2
              have hxD := (Finset.mem_inter.mp h2).2
              rcases Finset.mem_union.mp h1 with hA | hC
              · exact (Finset.mem_compl.mp hxD) (Finset.mem_union_left _ (Finset.mem_inter.mp hA).2)
              · exact (Finset.mem_compl.mp hxD) (Finset.mem_union_right _ (Finset.mem_inter.mp hC).2)
            have hcard_even : B₀.card % 2 = 0 := by
              rw [hB0_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
              have eA := heven_inter A hA2 hblkA
              have eC := heven_inter C hC2 hblkC
              have eD := heven_inter D hD2 hblkD
              omega
            omega
          rw [hempty, Finset.card_empty]
          have hn60 : n 6 = 0 := by clear * - hsum_n hn6; omega
          have h42z : n 4 * n 2 = 0 := by
            have : n 4 = 0 ∨ n 2 = 0 := by clear * - hsum_n h42; omega
            rcases this with h | h <;> simp [h]
          simp [hn60, h42z, h222]
  -- Combine all 7 terms and discharge all 11 partitions of 6 via k6_max4_deficit_arith!
  rw [hT1, hT3, hT4, hT5, hT6, hT7, hcard_P]
  have hT2_r : ((I321.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2).card : ℝ) =
      ((10 * n 5 + 60 * n 6 : ℕ) : ℝ) +
      ((n 3 + 4 * n 4 + 10 * n 5 + 20 * n 6 : ℕ) : ℝ) *
        ((n 2 + 3 * n 3 + 6 * n 4 + 10 * n 5 + 15 * n 6 : ℕ) : ℝ) -
      ((3 * n 3 + 24 * n 4 + 100 * n 5 + 300 * n 6 : ℕ) : ℝ) := by
    have hcast : ((I321.filter fun ab => IsK6Block c ab.1 ∧ IsK6Block c ab.2).card : ℝ) +
        ((3 * n 3 + 24 * n 4 + 100 * n 5 + 300 * n 6 : ℕ) : ℝ) =
        ((10 * n 5 + 60 * n 6 : ℕ) : ℝ) +
        ((n 3 + 4 * n 4 + 10 * n 5 + 20 * n 6 : ℕ) : ℝ) *
          ((n 2 + 3 * n 3 + 6 * n 4 + 10 * n 5 + 15 * n 6 : ℕ) : ℝ) := by
      exact_mod_cast hT2
    linarith
  rw [hT2_r]
  exact k6_max4_deficit_arith (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) hsum_n

/-- Exact closed-form evaluation of `E_{1/2}[Dnum(K_6)] = 84115/16384`. -/
theorem k6_expectedD_half :
    (∑ c : Slot .undirLoopless 6 → Fin 2,
      (∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 / 2 : ℝ) else 1 / 2)) *
        (Dnum (k6Graph c) : ℝ)) = 84115 / 16384 := by
  have h := k6_expectedD_exact (1 / 2 : ℝ)
  norm_num at h ⊢
  exact h

/-- Exact closed-form evaluation of `E_{1/3}[max(Dnum(K_6), 4)] = 2636516/531441`. -/
theorem k6_expected_max4_third :
    (∑ c : Slot .undirLoopless 6 → Fin 2,
      (∏ e : Slot .undirLoopless 6, (if c e = 0 then (2 / 3 : ℝ) else 1 / 3)) *
        ((max (Dnum (k6Graph c)) 4 : ℕ) : ℝ)) = 2636516 / 531441 := by
  classical
  let w : Slot .undirLoopless 6 → Fin 2 → ℝ := fun _ a => if a = 0 then (1 - 1 / 3 : ℝ) else 1 / 3
  have hw : ∀ c : Slot .undirLoopless 6 → Fin 2,
      (∏ e : Slot .undirLoopless 6, (if c e = 0 then (2 / 3 : ℝ) else 1 / 3)) =
      (∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - (1 / 3 : ℝ)) else 1 / 3)) := by
    intro c; refine Finset.prod_congr rfl fun e _ => by split_ifs <;> norm_num
  simp_rw [hw]
  -- Split max(D, 4) = D + (max(D, 4) - D)
  have hsplit :
      (∑ c : Slot .undirLoopless 6 → Fin 2,
        (∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - (1 / 3 : ℝ)) else 1 / 3)) *
          ((max (Dnum (k6Graph c)) 4 : ℕ) : ℝ)) =
      (∑ c : Slot .undirLoopless 6 → Fin 2,
        (∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - (1 / 3 : ℝ)) else 1 / 3)) *
          (Dnum (k6Graph c) : ℝ)) +
      (∑ c : Slot .undirLoopless 6 → Fin 2,
        (∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - (1 / 3 : ℝ)) else 1 / 3)) *
          (((max (Dnum (k6Graph c)) 4 : ℕ) : ℝ) - (Dnum (k6Graph c) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hsplit, k6_expectedD_exact (1 / 3 : ℝ)]
  -- Evaluate the 7 terms of the deficit via k6_max4_deficit_identity + sum exchange
  let I222 := k6I222
  let I321 := k6I321
  let I4 := k6I4
  let I3 := k6I3
  let I5 := k6I5
  let W : (Slot .undirLoopless 6 → Fin 2) → ℝ := fun c =>
    ∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - (1 / 3 : ℝ)) else 1 / 3)
  have hsum_card : ∀ {ι : Type} (S : Finset ι) (P : (Slot .undirLoopless 6 → Fin 2) → ι → Prop)
      [∀ c, DecidablePred (P c)],
      (∑ c : Slot .undirLoopless 6 → Fin 2, W c * ((S.filter (P c)).card : ℝ)) =
      ∑ x ∈ S, ∑ c : Slot .undirLoopless 6 → Fin 2, if P c x then W c else 0 := by
    intro ι S P _
    have h1 : ∀ c : Slot .undirLoopless 6 → Fin 2,
        W c * ((S.filter (P c)).card : ℝ) = ∑ x ∈ S, if P c x then W c else 0 := by
      intro c
      have hcard : ((S.filter (P c)).card : ℝ) = ∑ x ∈ S, if P c x then (1 : ℝ) else 0 := by
        simp
      rw [hcard, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp_rw [h1]
    exact Finset.sum_comm
  have hdef :
      (∑ c : Slot .undirLoopless 6 → Fin 2,
        W c * (((max (Dnum (k6Graph c)) 4 : ℕ) : ℝ) - (Dnum (k6Graph c) : ℝ))) =
      (1 / 6 : ℝ) * (∑ ab ∈ I222, ∑ c : Slot .undirLoopless 6 → Fin 2,
          if IsK6Block c ab.1 ∧ IsK6Block c ab.2 ∧ IsK6Block c (ab.1 ∪ ab.2)ᶜ then W c else 0)
      + (∑ ab ∈ I321, ∑ c : Slot .undirLoopless 6 → Fin 2,
          if IsK6Block c ab.1 ∧ IsK6Block c ab.2 then W c else 0)
      + (∑ A ∈ I4, ∑ c : Slot .undirLoopless 6 → Fin 2, if IsK6Block c A then W c else 0)
      - 2 * (∑ A ∈ I3, ∑ c : Slot .undirLoopless 6 → Fin 2,
          if IsK6Block c A ∧ IsK6Block c Aᶜ then W c else 0)
      - 6 * (∑ A ∈ I4, ∑ c : Slot .undirLoopless 6 → Fin 2,
          if IsK6Block c A ∧ IsK6Block c Aᶜ then W c else 0)
      - 13 * (∑ A ∈ I5, ∑ c : Slot .undirLoopless 6 → Fin 2, if IsK6Block c A then W c else 0)
      + 121 * (∑ c : Slot .undirLoopless 6 → Fin 2, if IsK6Block c Finset.univ then W c else 0) := by
    simp_rw [k6_max4_deficit_identity]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h6 : ∑ c : Slot .undirLoopless 6 → Fin 2,
        W c * (if IsK6Block c Finset.univ then (1 : ℝ) else 0) =
        ∑ c : Slot .undirLoopless 6 → Fin 2, if IsK6Block c Finset.univ then W c else 0 := by
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    have hmul_c : ∀ (a : ℝ) (f : (Slot .undirLoopless 6 → Fin 2) → ℝ),
        (∑ c, W c * (a * f c)) = a * ∑ c, W c * f c := fun a f => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hmul_c]
    rw [hsum_card k6I222, hsum_card k6I321, hsum_card k6I4, hsum_card k6I3, hsum_card k6I4, hsum_card k6I5, h6]
  have hT222 :
      (∑ ab ∈ I222, ∑ c : Slot .undirLoopless 6 → Fin 2,
        if IsK6Block c ab.1 ∧ IsK6Block c ab.2 ∧ IsK6Block c (ab.1 ∪ ab.2)ᶜ then W c else 0) =
      90 * ((1 - (1 / 3 : ℝ)) ^ 4 + (1 / 3 : ℝ) ^ 4) ^ 3 := by
    have hterm : ∀ ab ∈ I222,
        (∑ c : Slot .undirLoopless 6 → Fin 2,
          if IsK6Block c ab.1 ∧ IsK6Block c ab.2 ∧ IsK6Block c (ab.1 ∪ ab.2)ᶜ then W c else 0) =
        ((1 - (1 / 3 : ℝ)) ^ 4 + (1 / 3 : ℝ) ^ 4) ^ 3 := by
      intro ⟨A, B⟩ hab
      rcases mem_k6I222.mp hab with ⟨hA, hB, hd⟩
      simpa [W] using k6_prob_two_blocks (1 / 3 : ℝ) 2 2 (Or.inl ⟨rfl, rfl⟩) A B hA hB hd
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : I222.card = 90 := card_k6I222
    rw [hcard]; norm_num
  have hT321 :
      (∑ ab ∈ I321, ∑ c : Slot .undirLoopless 6 → Fin 2,
        if IsK6Block c ab.1 ∧ IsK6Block c ab.2 then W c else 0) =
      60 * (((1 - (1 / 3 : ℝ)) ^ 6 + (1 / 3 : ℝ) ^ 6) *
            ((1 - (1 / 3 : ℝ)) ^ 3 + (1 / 3 : ℝ) ^ 3) ^ 2 *
            ((1 - (1 / 3 : ℝ)) ^ 2 + (1 / 3 : ℝ) ^ 2)) := by
    have hterm : ∀ ab ∈ I321,
        (∑ c : Slot .undirLoopless 6 → Fin 2,
          if IsK6Block c ab.1 ∧ IsK6Block c ab.2 then W c else 0) =
        ((1 - (1 / 3 : ℝ)) ^ 6 + (1 / 3 : ℝ) ^ 6) *
        ((1 - (1 / 3 : ℝ)) ^ 3 + (1 / 3 : ℝ) ^ 3) ^ 2 *
        ((1 - (1 / 3 : ℝ)) ^ 2 + (1 / 3 : ℝ) ^ 2) := by
      intro ⟨A, B⟩ hab
      rcases mem_k6I321.mp hab with ⟨hA, hB, hd⟩
      simpa [W] using k6_prob_two_blocks (1 / 3 : ℝ) 3 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) A B hA hB hd
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : I321.card = 60 := card_k6I321
    rw [hcard]; norm_num
  have hT411 :
      (∑ A ∈ I4, ∑ c : Slot .undirLoopless 6 → Fin 2, if IsK6Block c A then W c else 0) =
      15 * (((1 - (1 / 3 : ℝ)) ^ 6 + (1 / 3 : ℝ) ^ 6) *
            ((1 - (1 / 3 : ℝ)) ^ 4 + (1 / 3 : ℝ) ^ 4) ^ 2) := by
    have hterm : ∀ A ∈ I4,
        (∑ c : Slot .undirLoopless 6 → Fin 2, if IsK6Block c A then W c else 0) =
        ((1 - (1 / 3 : ℝ)) ^ 6 + (1 / 3 : ℝ) ^ 6) * ((1 - (1 / 3 : ℝ)) ^ 4 + (1 / 3 : ℝ) ^ 4) ^ 2 := by
      intro A hA
      have hAc : A.card = 4 := (Finset.mem_powersetCard.mp hA).2
      simpa [W, hAc] using k6_prob_single_block (1 / 3 : ℝ) A
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : I4.card = 15 := card_k6I4
    rw [hcard]; norm_num
  have hT33 :
      (∑ A ∈ I3, ∑ c : Slot .undirLoopless 6 → Fin 2,
        if IsK6Block c A ∧ IsK6Block c Aᶜ then W c else 0) =
      20 * (((1 - (1 / 3 : ℝ)) ^ 9 + (1 / 3 : ℝ) ^ 9) *
            ((1 - (1 / 3 : ℝ)) ^ 3 + (1 / 3 : ℝ) ^ 3) ^ 2) := by
    have hterm : ∀ A ∈ I3,
        (∑ c : Slot .undirLoopless 6 → Fin 2,
          if IsK6Block c A ∧ IsK6Block c Aᶜ then W c else 0) =
        ((1 - (1 / 3 : ℝ)) ^ 9 + (1 / 3 : ℝ) ^ 9) * ((1 - (1 / 3 : ℝ)) ^ 3 + (1 / 3 : ℝ) ^ 3) ^ 2 := by
      intro A hA
      have hAc : A.card = 3 := (Finset.mem_powersetCard.mp hA).2
      have hAcc : Aᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hAc]
      simpa [W] using k6_prob_two_blocks (1 / 3 : ℝ) 3 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        A Aᶜ hAc hAcc disjoint_compl_right
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : I3.card = 20 := card_k6I3
    rw [hcard]; norm_num
  have hT42 :
      (∑ A ∈ I4, ∑ c : Slot .undirLoopless 6 → Fin 2,
        if IsK6Block c A ∧ IsK6Block c Aᶜ then W c else 0) =
      15 * (((1 - (1 / 3 : ℝ)) ^ 8 + (1 / 3 : ℝ) ^ 8) *
            ((1 - (1 / 3 : ℝ)) ^ 6 + (1 / 3 : ℝ) ^ 6)) := by
    have hterm : ∀ A ∈ I4,
        (∑ c : Slot .undirLoopless 6 → Fin 2,
          if IsK6Block c A ∧ IsK6Block c Aᶜ then W c else 0) =
        ((1 - (1 / 3 : ℝ)) ^ 8 + (1 / 3 : ℝ) ^ 8) * ((1 - (1 / 3 : ℝ)) ^ 6 + (1 / 3 : ℝ) ^ 6) := by
      intro A hA
      have hAc : A.card = 4 := (Finset.mem_powersetCard.mp hA).2
      have hAcc : Aᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hAc]
      simpa [W] using k6_prob_two_blocks (1 / 3 : ℝ) 4 2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        A Aᶜ hAc hAcc disjoint_compl_right
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : I4.card = 15 := card_k6I4
    rw [hcard]; norm_num
  have hT51 :
      (∑ A ∈ I5, ∑ c : Slot .undirLoopless 6 → Fin 2, if IsK6Block c A then W c else 0) =
      6 * (((1 - (1 / 3 : ℝ)) ^ 10 + (1 / 3 : ℝ) ^ 10) *
           ((1 - (1 / 3 : ℝ)) ^ 5 + (1 / 3 : ℝ) ^ 5)) := by
    have hterm : ∀ A ∈ I5,
        (∑ c : Slot .undirLoopless 6 → Fin 2, if IsK6Block c A then W c else 0) =
        ((1 - (1 / 3 : ℝ)) ^ 10 + (1 / 3 : ℝ) ^ 10) * ((1 - (1 / 3 : ℝ)) ^ 5 + (1 / 3 : ℝ) ^ 5) := by
      intro A hA
      have hAc : A.card = 5 := (Finset.mem_powersetCard.mp hA).2
      simpa [W, hAc] using k6_prob_single_block (1 / 3 : ℝ) A
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : I5.card = 6 := card_k6I5
    rw [hcard]; norm_num
  have hT6 :
      (∑ c : Slot .undirLoopless 6 → Fin 2, if IsK6Block c Finset.univ then W c else 0) =
      (1 - (1 / 3 : ℝ)) ^ 15 + (1 / 3 : ℝ) ^ 15 := by
    have hcard : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
    simpa [W, hcard] using k6_prob_single_block (1 / 3 : ℝ) Finset.univ
  rw [show (∑ c : Slot .undirLoopless 6 → Fin 2,
        (∏ e : Slot .undirLoopless 6, (if c e = 0 then (1 - (1 / 3 : ℝ)) else 1 / 3)) *
          (((max (Dnum (k6Graph c)) 4 : ℕ) : ℝ) - (Dnum (k6Graph c) : ℝ))) = _ from hdef]
  rw [hT222, hT321, hT411, hT33, hT42, hT51, hT6]
  norm_num

/-- Balanced-probability witness `G = K_6 ⊔ K_{1, 45} ⊔ 30 K_2` on `Fin 112`:
- Vertices `0..5`: `K_6` (15 edges, label `1`)
- Vertices `6..51`: star `K_{1, 45}` with hub `6` and leaves `7..51` (45 edges, label `0`)
- Vertices `52..111`: matching `30 K_2` pairing `52 + 2j` with `52 + 2j + 1` (30 edges, label `1`) -/
def balancedHub : Fin 112 := ⟨6, by decide⟩

def isBalancedEdge0 (u v : Fin 112) : Bool :=
  (u.val == 6 && 7 ≤ v.val && v.val ≤ 51) || (v.val == 6 && 7 ≤ u.val && u.val ≤ 51)

def isBalancedEdge1 (u v : Fin 112) : Bool :=
  (u.val < 6 && v.val < 6 && u ≠ v) ||
  (52 ≤ u.val && 52 ≤ v.val &&
    ((u.val % 2 == 0 && v.val == u.val + 1) || (v.val % 2 == 0 && u.val == v.val + 1)))

def balancedG : LGraph .undirLoopless 112 2 := fun e =>
  Sym2.lift ⟨fun u v =>
    if isBalancedEdge0 u v then some 0
    else if isBalancedEdge1 u v then some 1
    else none,
    fun u v => by
      have h0 : isBalancedEdge0 u v = isBalancedEdge0 v u := by
        unfold isBalancedEdge0; exact Bool.or_comm _ _
      have h1 : isBalancedEdge1 u v = isBalancedEdge1 v u := by
        unfold isBalancedEdge1
        by_cases hu : u.val < 6 <;> by_cases hv : v.val < 6 <;>
          simp [hu, hv, ne_comm, Bool.and_comm, Bool.or_comm]
      dsimp only
      rw [h0, h1]⟩ e.1

/-- Canonical embedding of `K_6` vertices into `Fin 112` (and `Fin 113`). -/
def k6Emb112 (i : Fin 6) : Fin 112 := ⟨i.val, by omega⟩
def k6Emb113 (i : Fin 6) : Fin 113 := ⟨i.val, by omega⟩

def k6Slot112 (e : Slot .undirLoopless 6) : Slot .undirLoopless 112 :=
  ⟨e.1.map k6Emb112, fun h => e.2 ((sym2_map_isDiag_iff (fun _ _ h' => Fin.ext (Fin.mk.inj h')) e.1).mp h)⟩

def k6Slot113 (e : Slot .undirLoopless 6) : Slot .undirLoopless 113 :=
  ⟨e.1.map k6Emb113, fun h => e.2 ((sym2_map_isDiag_iff (fun _ _ h' => Fin.ext (Fin.mk.inj h')) e.1).mp h)⟩

private theorem balancedG_counts :
    labelCount balancedG 0 = 45 ∧ labelCount balancedG 1 = 45 ∧ (edgeSet balancedG).card = 90 ∧
    labelCount (dupVertex balancedG balancedHub) 0 = 90 ∧
    labelCount (dupVertex balancedG balancedHub) 1 = 45 ∧
    (edgeSet (dupVertex balancedG balancedHub)).card = 135 := by
  -- Count each edge class cleanly via explicit bijections (zero 6,216-slot kernel scan!)
  have h0_eq : (Finset.univ.filter fun e : Slot .undirLoopless 112 => balancedG e = some 0) =
      (Finset.univ : Finset (Fin 45)).image fun j =>
        (⟨s(balancedHub, ⟨7 + j.val, by omega⟩), by
          rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [balancedHub] at this; omega⟩ :
          Slot .undirLoopless 112) := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Subtype.mk.injEq,
        Sym2.eq_iff]
      constructor
      · intro h
        change (if isBalancedEdge0 u v then some 0 else if isBalancedEdge1 u v then some 1 else none) = some 0 at h
        have h0 : isBalancedEdge0 u v = true := by
          by_cases hc : isBalancedEdge0 u v = true
          · exact hc
          · simp [hc] at h
        unfold isBalancedEdge0 at h0
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
        rcases h0 with ⟨⟨hu, hv1⟩, hv2⟩ | ⟨⟨hv, hu1⟩, hu2⟩
        · refine ⟨⟨v.val - 7, by omega⟩, Or.inl ⟨Fin.ext (by simp [balancedHub, hu]), Fin.ext (by dsimp; omega)⟩⟩
        · refine ⟨⟨u.val - 7, by omega⟩, Or.inr ⟨Fin.ext (by simp [balancedHub, hv]), Fin.ext (by dsimp; omega)⟩⟩
      · rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · change (if isBalancedEdge0 balancedHub ⟨7 + j.val, by omega⟩ then some 0 else
            if isBalancedEdge1 balancedHub ⟨7 + j.val, by omega⟩ then some 1 else none) = some 0
          have h0 : isBalancedEdge0 balancedHub ⟨7 + j.val, by omega⟩ = true := by
            unfold isBalancedEdge0; simp [balancedHub]; omega
          simp [h0]
        · change (if isBalancedEdge0 ⟨7 + j.val, by omega⟩ balancedHub then some 0 else
            if isBalancedEdge1 ⟨7 + j.val, by omega⟩ balancedHub then some 1 else none) = some 0
          have h0 : isBalancedEdge0 ⟨7 + j.val, by omega⟩ balancedHub = true := by
            unfold isBalancedEdge0; simp [balancedHub]; omega
          simp [h0]
  have h0_card : labelCount balancedG 0 = 45 := by
    unfold labelCount; rw [h0_eq, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases h' with ⟨_, hv⟩ | ⟨h1, _⟩
      · exact Fin.ext (by have := congrArg Fin.val hv; dsimp at this; omega)
      · have := congrArg Fin.val h1; simp [balancedHub] at this; omega
  have h1_eq : (Finset.univ.filter fun e : Slot .undirLoopless 112 => balancedG e = some 1) =
      ((Finset.univ : Finset (Slot .undirLoopless 6)).image k6Slot112) ∪
      ((Finset.univ : Finset (Fin 30)).image fun j =>
        (⟨s(⟨52 + 2 * j.val, by omega⟩, ⟨52 + 2 * j.val + 1, by omega⟩), by
          rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ :
          Slot .undirLoopless 112)) := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · intro h
        change (if isBalancedEdge0 u v then some 0 else if isBalancedEdge1 u v then some 1 else none) = some 1 at h
        have h1 : isBalancedEdge1 u v = true := by
          by_cases hc : isBalancedEdge0 u v = true
          · simp [hc] at h
          · simp [hc] at h; exact h
        unfold isBalancedEdge1 at h1
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
        rcases h1 with ⟨⟨hu, hv⟩, hne⟩ | ⟨⟨hu52, hv52⟩, ⟨heven, hsucc⟩ | ⟨heven, hsucc⟩⟩
        · left
          refine ⟨⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩),
            Sym2.mk_isDiag_iff.not.mpr (fun he => hne (Fin.ext (Fin.mk.inj he)))⟩, ?_⟩
          apply Subtype.ext; simp [k6Slot112, k6Emb112, Sym2.map_mk]
        · right
          refine ⟨⟨(u.val - 52) / 2, by omega⟩, ?_⟩
          apply Subtype.ext
          have hu' : (⟨52 + 2 * ((u.val - 52) / 2), by omega⟩ : Fin 112) = u := Fin.ext (by dsimp; omega)
          have hv' : (⟨52 + 2 * ((u.val - 52) / 2) + 1, by omega⟩ : Fin 112) = v := Fin.ext (by dsimp; omega)
          simp [hu', hv']
        · right
          refine ⟨⟨(v.val - 52) / 2, by omega⟩, ?_⟩
          apply Subtype.ext
          have hv' : (⟨52 + 2 * ((v.val - 52) / 2), by omega⟩ : Fin 112) = v := Fin.ext (by dsimp; omega)
          have hu' : (⟨52 + 2 * ((v.val - 52) / 2) + 1, by omega⟩ : Fin 112) = u := Fin.ext (by dsimp; omega)
          simp [hu', hv', Sym2.eq_swap]
      · rintro (⟨⟨e6, he6⟩, hEq⟩ | ⟨j, hEq⟩)
        · induction e6 using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he6
            have hs_eq : s(u, v) = s(k6Emb112 a, k6Emb112 b) := by
              simpa [k6Slot112, Sym2.map_mk] using (congrArg Subtype.val hEq).symm
            change (if isBalancedEdge0 u v then some 0 else if isBalancedEdge1 u v then some 1 else none) = some 1
            rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have h0 : isBalancedEdge0 (k6Emb112 a) (k6Emb112 b) = false := by
                unfold isBalancedEdge0 k6Emb112; simp; omega
              have h1 : isBalancedEdge1 (k6Emb112 a) (k6Emb112 b) = true := by
                unfold isBalancedEdge1 k6Emb112; simp [a.isLt, b.isLt]; left; exact fun h => hab (Fin.ext h)
              simp [h0, h1]
            · have h0 : isBalancedEdge0 (k6Emb112 b) (k6Emb112 a) = false := by
                unfold isBalancedEdge0 k6Emb112; simp; omega
              have h1 : isBalancedEdge1 (k6Emb112 b) (k6Emb112 a) = true := by
                unfold isBalancedEdge1 k6Emb112; simp [a.isLt, b.isLt]; left; exact fun h => hab.symm (Fin.ext h)
              simp [h0, h1]
        · have hs_eq : s(u, v) = s(⟨52 + 2 * j.val, by omega⟩, ⟨52 + 2 * j.val + 1, by omega⟩) :=
            (congrArg Subtype.val hEq).symm
          change (if isBalancedEdge0 u v then some 0 else if isBalancedEdge1 u v then some 1 else none) = some 1
          rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h0 : isBalancedEdge0 ⟨52 + 2 * j.val, by omega⟩ ⟨52 + 2 * j.val + 1, by omega⟩ = false := by
              unfold isBalancedEdge0; simp; omega
            have h1 : isBalancedEdge1 ⟨52 + 2 * j.val, by omega⟩ ⟨52 + 2 * j.val + 1, by omega⟩ = true := by
              unfold isBalancedEdge1; simp; omega
            simp [h0, h1]
          · have h0 : isBalancedEdge0 ⟨52 + 2 * j.val + 1, by omega⟩ ⟨52 + 2 * j.val, by omega⟩ = false := by
              unfold isBalancedEdge0; simp; omega
            have h1 : isBalancedEdge1 ⟨52 + 2 * j.val + 1, by omega⟩ ⟨52 + 2 * j.val, by omega⟩ = true := by
              unfold isBalancedEdge1; simp; omega
            simp [h0, h1]
  have h1_card : labelCount balancedG 1 = 45 := by
    unfold labelCount
    rw [h1_eq, Finset.card_union_of_disjoint]
    · have hk6_inj : Function.Injective k6Slot112 := fun e₁ e₂ h =>
        Subtype.ext (Sym2.map.injective (fun _ _ h' => Fin.ext (Fin.mk.inj h')) (congrArg Subtype.val h))
      have hm_inj : Function.Injective (fun j : Fin 30 =>
          (⟨s(⟨52 + 2 * j.val, by omega⟩, ⟨52 + 2 * j.val + 1, by omega⟩), by
            rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ :
            Slot .undirLoopless 112)) := by
        intro j₁ j₂ h
        have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
        rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
        · have := congrArg Fin.val h1; dsimp at this; omega
      rw [Finset.card_image_of_injective _ hk6_inj, Finset.card_image_of_injective _ hm_inj,
        Finset.card_univ, Finset.card_univ, card_slot_undirLoopless, Fintype.card_fin]
      decide
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨⟨s6, _⟩, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨j, _, hEq⟩
      induction s6 using Sym2.ind with
      | _ a b =>
        have h' := Sym2.eq_iff.mp (by simpa [k6Slot112, Sym2.map_mk] using congrArg Subtype.val hEq)
        rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h1; simp [k6Emb112] at this; omega
        · have := congrArg Fin.val h1; simp [k6Emb112] at this; omega
  have hE_card : (edgeSet balancedG).card = 90 := by
    have h := sum_labelCount balancedG
    rw [Fin.sum_univ_two, h0_card, h1_card] at h
    exact h.symm
  -- Now count edges in dupVertex balancedG balancedHub:
  -- Every slot in Fin 113 either casts from Fin 112 (same label) or has one endpoint Fin.last 112.
  -- A slot {u.castSucc, Fin.last 112} gets balancedG {u, 6}, which is some 0 iff 7 ≤ u.val ≤ 51, else none!
  have hd0_eq : (Finset.univ.filter fun e : Slot .undirLoopless 113 =>
      dupVertex balancedG balancedHub e = some 0) =
      ((Finset.univ.filter fun e : Slot .undirLoopless 112 => balancedG e = some 0).image castSlot) ∪
      ((Finset.univ : Finset (Fin 45)).image fun j =>
        (⟨s(Fin.last 112, ⟨7 + j.val, by omega⟩), by
          rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp at this; omega⟩ :
          Slot .undirLoopless 113)) := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      revert hs
      refine Fin.lastCases ?_ (fun u' => ?_) u
      · refine Fin.lastCases ?_ (fun v' => ?_) v
        · intro hs; exact absurd (Sym2.mk_isDiag_iff.mpr rfl) hs
        · intro hs; constructor
          · intro h
            right
            have hnv : collapseVert balancedHub (Fin.last 112) = balancedHub := collapseVert_last _
            have hcv : collapseVert balancedHub v'.castSucc = v' := collapseVert_castSucc _ _
            change (if hd : (s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub)).IsDiag
              then none else balancedG ⟨s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub), hd⟩) = some 0 at h
            by_cases hd : (s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub)).IsDiag
            · rw [dite_eq_left hd] at h; cases h
            · rw [dite_eq_right hd] at h
              have hmap : s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub) = s(balancedHub, v') := by
                rw [Sym2.map_mk, hnv, hcv]
              have hval : balancedG ⟨s(balancedHub, v'), by rw [← hmap]; exact hd⟩ = some 0 := by
                convert h using 2; exact Subtype.ext hmap.symm
              change (if isBalancedEdge0 balancedHub v' then some 0 else
                if isBalancedEdge1 balancedHub v' then some 1 else none) = some 0 at hval
              have h0 : isBalancedEdge0 balancedHub v' = true := by
                by_cases hc : isBalancedEdge0 balancedHub v' = true
                · exact hc
                · simp [hc] at hval
              unfold isBalancedEdge0 at h0
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
              have hbv : balancedHub.val = 6 := rfl
              rw [hbv] at h0
              have hv_range : 7 ≤ v'.val ∧ v'.val ≤ 51 := by omega
              refine ⟨⟨v'.val - 7, by omega⟩, ?_⟩
              apply Subtype.ext
              change s(Fin.last 112, (⟨7 + (v'.val - 7), by omega⟩ : Fin 113)) = s(Fin.last 112, v'.castSucc)
              rw [Sym2.eq_iff]; left; exact ⟨rfl, Fin.ext (by simp; omega)⟩
          · rintro (⟨e, _, hEq⟩ | ⟨j, hEq⟩)
            · exfalso
              rcases e with ⟨s0, _⟩
              induction s0 using Sym2.ind with
              | _ a b =>
                have h' := congrArg Subtype.val hEq
                simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
                rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Fin.castSucc_ne_last a h1
                · exact Fin.castSucc_ne_last b h2
            · have h' := Sym2.eq_iff.mp (congrArg Subtype.val hEq)
              have hv' : v'.val = 7 + j.val := by
                rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
                · have := congrArg Fin.val h2; simpa using this.symm
                · have := congrArg Fin.val h1; simp at this; omega
              change (if hd : (s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub)).IsDiag
                then none else balancedG ⟨s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub), hd⟩) = some 0
              have hmap : s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub) = s(balancedHub, v') := by
                rw [Sym2.map_mk, collapseVert_last, collapseVert_castSucc]
              have hnd : ¬ (s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub)).IsDiag := by
                rw [hmap, Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [balancedHub] at this; omega
              rw [dite_eq_right hnd]
              have hsub : (⟨s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub), hnd⟩ :
                  Slot .undirLoopless 112) = ⟨s(balancedHub, v'), by rw [← hmap]; exact hnd⟩ :=
                Subtype.ext hmap
              rw [hsub]
              change (if isBalancedEdge0 balancedHub v' then some 0 else
                if isBalancedEdge1 balancedHub v' then some 1 else none) = some 0
              have h0 : isBalancedEdge0 balancedHub v' = true := by
                unfold isBalancedEdge0; simp [balancedHub]; omega
              simp [h0]
      · refine Fin.lastCases (fun hs => ?_) (fun v' hs => ?_) v
        · constructor
          · intro h
            right
            change (if hd : (s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub)).IsDiag
              then none else balancedG ⟨s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub), hd⟩) = some 0 at h
            by_cases hd : (s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub)).IsDiag
            · rw [dite_eq_left hd] at h; cases h
            · rw [dite_eq_right hd] at h
              have hmap : s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub) = s(u', balancedHub) := by
                rw [Sym2.map_mk, collapseVert_castSucc, collapseVert_last]
              have hval : balancedG ⟨s(u', balancedHub), by rw [← hmap]; exact hd⟩ = some 0 := by
                convert h using 2; exact Subtype.ext hmap.symm
              change (if isBalancedEdge0 u' balancedHub then some 0 else
                if isBalancedEdge1 u' balancedHub then some 1 else none) = some 0 at hval
              have h0 : isBalancedEdge0 u' balancedHub = true := by
                by_cases hc : isBalancedEdge0 u' balancedHub = true
                · exact hc
                · simp [hc] at hval
              unfold isBalancedEdge0 at h0
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
              have hbv : balancedHub.val = 6 := rfl
              rw [hbv] at h0
              have hu_range : 7 ≤ u'.val ∧ u'.val ≤ 51 := by omega
              refine ⟨⟨u'.val - 7, by omega⟩, ?_⟩
              apply Subtype.ext
              change s(Fin.last 112, (⟨7 + (u'.val - 7), by omega⟩ : Fin 113)) = s(u'.castSucc, Fin.last 112)
              rw [Sym2.eq_iff]; right; exact ⟨rfl, Fin.ext (by simp; omega)⟩
          · rintro (⟨e, _, hEq⟩ | ⟨j, hEq⟩)
            · exfalso
              rcases e with ⟨s0, _⟩
              induction s0 using Sym2.ind with
              | _ a b =>
                have h' := congrArg Subtype.val hEq
                simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
                rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact Fin.castSucc_ne_last b h2
                · exact Fin.castSucc_ne_last a h1
            · have h' := Sym2.eq_iff.mp (congrArg Subtype.val hEq)
              have hu' : u'.val = 7 + j.val := by
                rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
                · have := congrArg Fin.val h1; simp at this; omega
                · have := congrArg Fin.val h2; simpa using this.symm
              change (if hd : (s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub)).IsDiag
                then none else balancedG ⟨s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub), hd⟩) = some 0
              have hmap : s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub) = s(u', balancedHub) := by
                rw [Sym2.map_mk, collapseVert_castSucc, collapseVert_last]
              have hnd : ¬ (s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub)).IsDiag := by
                rw [hmap, Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [balancedHub] at this; omega
              rw [dite_eq_right hnd]
              have hsub : (⟨s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub), hnd⟩ :
                  Slot .undirLoopless 112) = ⟨s(u', balancedHub), by rw [← hmap]; exact hnd⟩ :=
                Subtype.ext hmap
              rw [hsub]
              change (if isBalancedEdge0 u' balancedHub then some 0 else
                if isBalancedEdge1 u' balancedHub then some 1 else none) = some 0
              have h0 : isBalancedEdge0 u' balancedHub = true := by
                unfold isBalancedEdge0; simp [balancedHub]; omega
              simp [h0]
        · have huv' : ¬ (s(u', v')).IsDiag := fun h =>
            hs ((sym2_map_isDiag_iff (Fin.castSucc_injective 112) s(u', v')).mpr h)
          have hcast : castSlot (m := .undirLoopless) ⟨s(u', v'), huv'⟩ = ⟨s(u'.castSucc, v'.castSucc), hs⟩ := by
            apply Subtype.ext; simp [castSlot, Sym2.map_mk]
          rw [← hcast, dupVertex_castSlot]
          constructor
          · intro h; left; exact ⟨⟨s(u', v'), huv'⟩, h, rfl⟩
          · rintro (⟨e, he, hEq⟩ | ⟨j, hEq⟩)
            · rwa [← castSlot_injective hEq]
            · exfalso
              have h' := congrArg Subtype.val hEq
              rw [hcast] at h'
              simp only [Sym2.eq_iff] at h'
              rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (Fin.castSucc_ne_last u').symm h1
              · exact (Fin.castSucc_ne_last v').symm h1
  have hd0_card : labelCount (dupVertex balancedG balancedHub) 0 = 90 := by
    unfold labelCount
    rw [hd0_eq, Finset.card_union_of_disjoint]
    · have hj_inj : Function.Injective (fun j : Fin 45 =>
          (⟨s(Fin.last 112, ⟨7 + j.val, by omega⟩), by
            rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp at this; omega⟩ :
            Slot .undirLoopless 113)) := by
        intro j₁ j₂ h
        have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
        rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
        · have := congrArg Fin.val h1; simp at this; omega
      rw [Finset.card_image_of_injective _ castSlot_injective,
        Finset.card_image_of_injective _ hj_inj, Finset.card_univ, Fintype.card_fin]
      change labelCount balancedG 0 + 45 = 90
      rw [h0_card]
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨⟨s0, _⟩, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨j, _, hEq⟩
      induction s0 using Sym2.ind with
      | _ a b =>
        have h' := congrArg Subtype.val hEq
        simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
        rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Fin.castSucc_ne_last a).symm h1
        · exact (Fin.castSucc_ne_last b).symm h1
  have hd1_eq : (Finset.univ.filter fun e : Slot .undirLoopless 113 =>
      dupVertex balancedG balancedHub e = some 1) =
      (Finset.univ.filter fun e : Slot .undirLoopless 112 => balancedG e = some 1).image castSlot := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      revert hs
      refine Fin.lastCases ?_ (fun u' => ?_) u
      · refine Fin.lastCases ?_ (fun v' => ?_) v
        · intro hs; exact absurd (Sym2.mk_isDiag_iff.mpr rfl) hs
        · intro hs; constructor
          · intro h
            exfalso
            change (if hd : (s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub)).IsDiag
              then none else balancedG ⟨s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub), hd⟩) = some 1 at h
            by_cases hd : (s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub)).IsDiag
            · rw [dite_eq_left hd] at h; cases h
            · rw [dite_eq_right hd] at h
              have hmap : s(Fin.last 112, v'.castSucc).map (collapseVert balancedHub) = s(balancedHub, v') := by
                rw [Sym2.map_mk, collapseVert_last, collapseVert_castSucc]
              have hval : balancedG ⟨s(balancedHub, v'), by rw [← hmap]; exact hd⟩ = some 1 := by
                convert h using 2; exact Subtype.ext hmap.symm
              change (if isBalancedEdge0 balancedHub v' then some 0 else
                if isBalancedEdge1 balancedHub v' then some 1 else none) = some 1 at hval
              have h1 : isBalancedEdge1 balancedHub v' = false := by
                unfold isBalancedEdge1 balancedHub; simp
              simp [h1] at hval
          · rintro ⟨⟨s0, _⟩, _, hEq⟩
            exfalso
            induction s0 using Sym2.ind with
            | _ a b =>
              have h' := congrArg Subtype.val hEq
              simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
              rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Fin.castSucc_ne_last a h1
              · exact Fin.castSucc_ne_last b h2
      · refine Fin.lastCases (fun hs => ?_) (fun v' hs => ?_) v
        · constructor
          · intro h
            exfalso
            change (if hd : (s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub)).IsDiag
              then none else balancedG ⟨s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub), hd⟩) = some 1 at h
            by_cases hd : (s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub)).IsDiag
            · rw [dite_eq_left hd] at h; cases h
            · rw [dite_eq_right hd] at h
              have hmap : s(u'.castSucc, Fin.last 112).map (collapseVert balancedHub) = s(u', balancedHub) := by
                rw [Sym2.map_mk, collapseVert_castSucc, collapseVert_last]
              have hval : balancedG ⟨s(u', balancedHub), by rw [← hmap]; exact hd⟩ = some 1 := by
                convert h using 2; exact Subtype.ext hmap.symm
              change (if isBalancedEdge0 u' balancedHub then some 0 else
                if isBalancedEdge1 u' balancedHub then some 1 else none) = some 1 at hval
              have h1 : isBalancedEdge1 u' balancedHub = false := by
                unfold isBalancedEdge1 balancedHub; simp
              simp [h1] at hval
          · rintro ⟨⟨s0, _⟩, _, hEq⟩
            exfalso
            induction s0 using Sym2.ind with
            | _ a b =>
              have h' := congrArg Subtype.val hEq
              simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
              rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Fin.castSucc_ne_last b h2
              · exact Fin.castSucc_ne_last a h1
        · have huv' : ¬ (s(u', v')).IsDiag := fun h =>
            hs ((sym2_map_isDiag_iff (Fin.castSucc_injective 112) s(u', v')).mpr h)
          have hcast : castSlot (m := .undirLoopless) ⟨s(u', v'), huv'⟩ = ⟨s(u'.castSucc, v'.castSucc), hs⟩ := by
            apply Subtype.ext; simp [castSlot, Sym2.map_mk]
          rw [← hcast, dupVertex_castSlot]
          constructor
          · intro h; exact ⟨⟨s(u', v'), huv'⟩, h, rfl⟩
          · rintro ⟨e, he, hEq⟩; rwa [← castSlot_injective hEq]
  have hd1_card : labelCount (dupVertex balancedG balancedHub) 1 = 45 := by
    unfold labelCount
    rw [hd1_eq, Finset.card_image_of_injective _ castSlot_injective]
    exact h1_card
  have hdE_card : (edgeSet (dupVertex balancedG balancedHub)).card = 135 := by
    have h := sum_labelCount (dupVertex balancedG balancedHub)
    rw [Fin.sum_univ_two, hd0_card, hd1_card] at h
    exact h.symm
  exact ⟨h0_card, h1_card, hE_card, hd0_card, hd1_card, hdE_card⟩

/-- **Theorem 1(b):** Balanced-probability witness `G = K_6 ⊔ K_{1,45} ⊔ 30 K_2`:
`p_G = (1/2, 1/2)`, `p_{D_h(G)} = (2/3, 1/3)`, `84115/16384 ≤ ⟨D(G)⟩`, and
`⟨D(D_h(G))⟩ ≤ 2636516/531441`. -/
theorem theorem1b_balanced_witness :
    empDist balancedG 0 = 1 / 2 ∧ empDist (dupVertex balancedG balancedHub) 0 = 2 / 3 ∧
    (84115 : ℝ) / 16384 ≤ expectedD balancedG ∧
    expectedD (dupVertex balancedG balancedHub) ≤ (2636516 : ℝ) / 531441 := by
  rcases balancedG_counts with ⟨h0, h1, hE, hd0, hd1, hdE⟩
  have hp0 : empDist balancedG 0 = 1 / 2 := by unfold empDist; rw [h0, hE]; norm_num
  have hp1 : empDist balancedG 1 = 1 / 2 := by unfold empDist; rw [h1, hE]; norm_num
  have hdp0 : empDist (dupVertex balancedG balancedHub) 0 = 2 / 3 := by
    unfold empDist; rw [hd0, hdE]; norm_num
  have hdp1 : empDist (dupVertex balancedG balancedHub) 1 = 1 / 3 := by
    unfold empDist; rw [hd1, hdE]; norm_num
  refine ⟨hp0, hdp0, ?_, ?_⟩
  · -- Lower bound: expectedD balancedG ≥ E_{1/2}[Dnum(K_6)] = 84115/16384
    let S6 : Finset (Slot .undirLoopless 112) := Finset.univ.image k6Slot112
    have hk6_inj : Function.Injective k6Slot112 := fun e₁ e₂ h =>
      Subtype.ext (Sym2.map.injective (fun _ _ h' => Fin.ext (Fin.mk.inj h')) (congrArg Subtype.val h))
    have hS6_sub : S6 ⊆ edgeSet balancedG := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨s6, hs6⟩, _, rfl⟩
      induction s6 using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs6
        rw [mem_edgeSet]
        change (if isBalancedEdge0 (k6Emb112 a) (k6Emb112 b) then some (0 : Fin 2)
          else if isBalancedEdge1 (k6Emb112 a) (k6Emb112 b) then some 1 else none).isSome = true
        have h1' : isBalancedEdge1 (k6Emb112 a) (k6Emb112 b) = true := by
          unfold isBalancedEdge1 k6Emb112
          simp [a.isLt, b.isLt]; left; exact fun h => hab (Fin.ext h)
        simp only [h1', ↓reduceIte]; split_ifs <;> rfl
    let eS6 : Slot .undirLoopless 6 ≃ {e : Slot .undirLoopless 112 // e ∈ S6} :=
      { toFun := fun e => ⟨k6Slot112 e, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩
        invFun := fun e => (Finset.mem_image.mp e.2).choose
        left_inv := fun e => hk6_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)).choose_spec.2
        right_inv := fun e => Subtype.ext (Finset.mem_image.mp e.2).choose_spec.2 }
    have hD_ge : ∀ lr : {e : Slot .undirLoopless 112 // e ∈ edgeSet balancedG} → Fin 2,
        (Dnum (k6Graph (fun e6 => lr ⟨(eS6 e6).1, hS6_sub (eS6 e6).2⟩)) : ℝ) ≤
          (Dnum (relabelGraph balancedG lr) : ℝ) := by
      intro lr
      exact_mod_cast (by
        let c : Slot .undirLoopless 6 → Fin 2 := fun e6 => lr ⟨(eS6 e6).1, hS6_sub (eS6 e6).2⟩
        obtain ⟨U, hU⟩ := (distGraph (k6Graph c)).exists_isNClique_cliqueNum
        have hcl : (distGraph (relabelGraph balancedG lr)).IsClique (U.image k6Emb112) := by
          intro x hx y hy hxy
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
          rcases hx with ⟨u, hu, rfl⟩
          rcases hy with ⟨v, hv, rfl⟩
          have huv : u ≠ v := fun h => hxy (congrArg k6Emb112 h)
          rcases (hU.isClique hu hv huv).2 with ⟨k, huk, hvk, a, b, ha, hb, hab⟩
          have huk' : ¬ (s(k6Emb112 u, k6Emb112 k)).IsDiag := fun hd => by
            have heq : k6Emb112 u = k6Emb112 k := Sym2.mk_isDiag_iff.mp hd
            have hval : (k6Emb112 u).val = (k6Emb112 k).val := congrArg Fin.val heq
            exact huk (Sym2.mk_isDiag_iff.mpr (Fin.ext hval))
          have hvk' : ¬ (s(k6Emb112 v, k6Emb112 k)).IsDiag := fun hd => by
            have heq : k6Emb112 v = k6Emb112 k := Sym2.mk_isDiag_iff.mp hd
            have hval : (k6Emb112 v).val = (k6Emb112 k).val := congrArg Fin.val heq
            exact hvk (Sym2.mk_isDiag_iff.mpr (Fin.ext hval))
          refine ⟨hxy, k6Emb112 k, huk', hvk', a, b, ?_, ?_, hab⟩
          · have hm : (⟨s(k6Emb112 u, k6Emb112 k), huk'⟩ : Slot .undirLoopless 112) =
                (eS6 ⟨s(u, k), huk⟩).1 := Subtype.ext (by simp [eS6, k6Slot112, Sym2.map_mk])
            rw [hm]; simp only [relabelGraph, dite_eq_left (hS6_sub (eS6 ⟨s(u, k), huk⟩).2)]; exact ha
          · have hm : (⟨s(k6Emb112 v, k6Emb112 k), hvk'⟩ : Slot .undirLoopless 112) =
                (eS6 ⟨s(v, k), hvk⟩).1 := Subtype.ext (by simp [eS6, k6Slot112, Sym2.map_mk])
            rw [hm]; simp only [relabelGraph, dite_eq_left (hS6_sub (eS6 ⟨s(v, k), hvk⟩).2)]; exact hb
        calc Dnum (k6Graph c) = U.card := hU.card_eq.symm
          _ = (U.image k6Emb112).card := (Finset.card_image_of_injective U (fun _ _ h => Fin.ext (Fin.mk.inj h))).symm
          _ ≤ Dnum (relabelGraph balancedG lr) := hcl.card_le_cliqueNum :
        Dnum (k6Graph (fun e6 => lr ⟨(eS6 e6).1, hS6_sub (eS6 e6).2⟩)) ≤ Dnum (relabelGraph balancedG lr))
    have hmarg := expectedD_ge_marginal balancedG (Finset.card_pos.mp (by omega)) S6 hS6_sub
      (fun lrS => (Dnum (k6Graph (fun e6 => lrS (eS6 e6))) : ℝ)) hD_ge
    refine le_trans ?_ hmarg
    let eFun : (Slot .undirLoopless 6 → Fin 2) ≃ ({e : Slot .undirLoopless 112 // e ∈ S6} → Fin 2) :=
      Equiv.arrowCongr eS6 (Equiv.refl (Fin 2))
    rw [← Equiv.sum_comp eFun, ← k6_expectedD_half]
    refine le_of_eq (Finset.sum_congr rfl fun c _ => ?_)
    have hfun : (fun e6 => eFun c (eS6 e6)) = c := by funext e6; simp [eFun]
    rw [hfun]
    refine congrArg (· * (Dnum (k6Graph c) : ℝ)) ?_
    rw [← Equiv.prod_comp eS6]
    refine Finset.prod_congr rfl fun e6 _ => ?_
    have hev : eFun c (eS6 e6) = c e6 := by simp [eFun]
    rw [hev]
    rcases fin2_eq_zero_or_one (c e6) with h | h <;> simp [h, hp0, hp1]
  · -- Upper bound: expectedD (dupVertex balancedG balancedHub) ≤ E_{1/3}[max(Dnum(K_6), 4)] = 2636516/531441
    let G' := dupVertex balancedG balancedHub
    let S6 : Finset (Slot .undirLoopless 113) := Finset.univ.image k6Slot113
    have hk6_inj : Function.Injective k6Slot113 := fun e₁ e₂ h =>
      Subtype.ext (Sym2.map.injective (fun _ _ h' => Fin.ext (Fin.mk.inj h')) (congrArg Subtype.val h))
    have hS6_sub : S6 ⊆ edgeSet G' := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨s6, hs6⟩, _, rfl⟩
      induction s6 using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs6
        have hcast : k6Slot113 ⟨s(a, b), hs6⟩ = castSlot (k6Slot112 ⟨s(a, b), hs6⟩) := by
          apply Subtype.ext; simp [k6Slot113, k6Slot112, castSlot, Sym2.map_mk]; left; exact ⟨rfl, rfl⟩
        rw [hcast, mem_edgeSet]
        dsimp only [G']
        rw [dupVertex_castSlot]
        change (if isBalancedEdge0 (k6Emb112 a) (k6Emb112 b) then some (0 : Fin 2)
          else if isBalancedEdge1 (k6Emb112 a) (k6Emb112 b) then some 1 else none).isSome = true
        have h1' : isBalancedEdge1 (k6Emb112 a) (k6Emb112 b) = true := by
          unfold isBalancedEdge1 k6Emb112
          simp [a.isLt, b.isLt]; left; exact fun h => hab (Fin.ext h)
        simp only [h1', ↓reduceIte]; split_ifs <;> rfl
    let eS6 : Slot .undirLoopless 6 ≃ {e : Slot .undirLoopless 113 // e ∈ S6} :=
      { toFun := fun e => ⟨k6Slot113 e, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩
        invFun := fun e => (Finset.mem_image.mp e.2).choose
        left_inv := fun e => hk6_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)).choose_spec.2
        right_inv := fun e => Subtype.ext (Finset.mem_image.mp e.2).choose_spec.2 }
    -- Helper: adjacency of G' decomposes into disjoint components:
    -- (1) K_6 on {0..5}, (2) K_{2,45} with A={6, 112} and B={7..51}, (3) 30 K_2 on {52..111}
    have hedge_G' : ∀ u k : Fin 113, (huk : ¬ (s(u, k)).IsDiag) →
        (⟨s(u, k), huk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' →
        (u.val < 6 ∧ k.val < 6) ∨
        ((u.val = 6 ∨ u.val = 112) ∧ 7 ≤ k.val ∧ k.val ≤ 51) ∨
        (7 ≤ u.val ∧ u.val ≤ 51 ∧ (k.val = 6 ∨ k.val = 112)) ∨
        (52 ≤ u.val ∧ u.val ≤ 111 ∧ 52 ≤ k.val ∧ k.val ≤ 111 ∧
          ((u.val % 2 = 0 ∧ k.val = u.val + 1) ∨ (k.val % 2 = 0 ∧ u.val = k.val + 1))) := by
      intro u k huk hm
      rw [mem_edgeSet] at hm
      change (if hd : (s(u, k).map (collapseVert balancedHub)).IsDiag then none
        else balancedG ⟨s(u, k).map (collapseVert balancedHub), hd⟩).isSome = true at hm
      by_cases hd : (s(u, k).map (collapseVert balancedHub)).IsDiag
      · rw [dite_eq_left hd] at hm; simp at hm
      · rw [dite_eq_right hd] at hm
        have hmap : s(u, k).map (collapseVert balancedHub) = s(collapseVert balancedHub u, collapseVert balancedHub k) :=
          Sym2.map_mk _ _ _
        have hval : (balancedG ⟨s(collapseVert balancedHub u, collapseVert balancedHub k),
            by rw [← hmap]; exact hd⟩).isSome = true := by
          convert hm using 3; exact Subtype.ext hmap.symm
        let u' := collapseVert balancedHub u
        let k' := collapseVert balancedHub k
        have hu'_val : u'.val = if u.val < 112 then u.val else 6 := by
          dsimp [u', collapseVert, balancedHub]; split_ifs <;> rfl
        have hk'_val : k'.val = if k.val < 112 then k.val else 6 := by
          dsimp [k', collapseVert, balancedHub]; split_ifs <;> rfl
        change (if isBalancedEdge0 u' k' then some (0 : Fin 2)
          else if isBalancedEdge1 u' k' then some 1 else none).isSome = true at hval
        have hor : isBalancedEdge0 u' k' = true ∨ isBalancedEdge1 u' k' = true := by
          by_cases h0' : isBalancedEdge0 u' k' = true
          · exact Or.inl h0'
          · by_cases h1' : isBalancedEdge1 u' k' = true
            · exact Or.inr h1'
            · simp [h0', h1'] at hval
        rcases hor with h0' | h1'
        · unfold isBalancedEdge0 at h0'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0'
          rcases h0' with ⟨⟨h1a, h1b⟩, h1c⟩ | ⟨⟨h2a, h2b⟩, h2c⟩
          · right; left; split_ifs at hu'_val hk'_val <;> omega
          · right; right; left; split_ifs at hu'_val hk'_val <;> omega
        · unfold isBalancedEdge1 at h1'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1'
          rcases h1' with ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, ⟨hc, hd'⟩ | ⟨hc, hd'⟩⟩
          · left; split_ifs at hu'_val hk'_val <;> omega
          · right; right; right; split_ifs at hu'_val hk'_val <;> omega
          · right; right; right; split_ifs at hu'_val hk'_val <;> omega
    -- Show Dnum (relabelGraph G' lr) ≤ max (Dnum (k6Graph c)) 4 for every relabeling lr
    have hD_le : ∀ lr : {e : Slot .undirLoopless 113 // e ∈ edgeSet G'} → Fin 2,
        (Dnum (relabelGraph G' lr) : ℝ) ≤
          ((max (Dnum (k6Graph (fun e6 => lr ⟨(eS6 e6).1, hS6_sub (eS6 e6).2⟩))) 4 : ℕ) : ℝ) := by
      intro lr
      exact_mod_cast (by
        let c : Slot .undirLoopless 6 → Fin 2 := fun e6 => lr ⟨(eS6 e6).1, hS6_sub (eS6 e6).2⟩
        obtain ⟨U, hU⟩ := (distGraph (relabelGraph G' lr)).exists_isNClique_cliqueNum
        rw [Dnum, ← hU.card_eq]
        -- Any pair of distinguishable vertices in G' lies in the same class:
        -- (a) both < 6, (b) both in {6, 112}, or (c) both in {7..51} (no vertex in {52..111} is distinguishable from ANY vertex!)
        have hdist_class : ∀ u v : Fin 113, Distinguishable (relabelGraph G' lr) u v →
            (u.val < 6 ∧ v.val < 6) ∨
            ((u.val = 6 ∨ u.val = 112) ∧ (v.val = 6 ∨ v.val = 112)) ∨
            (7 ≤ u.val ∧ u.val ≤ 51 ∧ 7 ≤ v.val ∧ v.val ≤ 51) := by
          intro u v hdist
          rcases hdist.2 with ⟨k, huk, hvk, a, b, ha, hb, _⟩
          have hmu : (⟨s(u, k), huk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' := by
            by_contra hnm; simp [relabelGraph, hnm] at ha
          have hmv : (⟨s(v, k), hvk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' := by
            by_contra hnm; simp [relabelGraph, hnm] at hb
          have hcu := hedge_G' u k huk hmu
          have hcv := hedge_G' v k hvk hmv
          have huv_ne : u.val ≠ v.val := fun h => hdist.1 (Fin.ext h)
          omega
        by_cases hU1 : U.card ≤ 1
        · omega
        · obtain ⟨u0, hu0, v0, hv0, huv0⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
          rcases hdist_class u0 v0 (hU.isClique hu0 hv0 huv0) with ⟨hu6, _⟩ | ⟨huH, _⟩ | ⟨huL1, huL2, _, _⟩
          · -- All vertices in U have val < 6 -> pull back to a clique in k6Graph c
            have hall6 : ∀ x ∈ U, x.val < 6 := by
              intro x hx
              by_cases hxu : x = u0
              · subst hxu; exact hu6
              · rcases hdist_class x u0 (hU.isClique hx hu0 hxu) with ⟨hx6, _⟩ | ⟨_, h2⟩ | ⟨_, _, h2, _⟩
                · exact hx6
                · omega
                · omega
            let U6 : Finset (Fin 6) := U.attach.image fun x => ⟨x.1.val, hall6 x.1 x.2⟩
            have hcl6 : (distGraph (k6Graph c)).IsClique (U6 : Set (Fin 6)) := by
              intro a ha b hb hab
              simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and, U6] at ha hb
              rcases ha with ⟨⟨x, hx⟩, rfl⟩
              rcases hb with ⟨⟨y, hy⟩, rfl⟩
              have hxy : x ≠ y := fun h => hab (Fin.ext (by subst h; rfl))
              rcases (hU.isClique hx hy hxy).2 with ⟨k, hxk, hyk, a1, b1, ha1, hb1, hab1⟩
              have hmx : (⟨s(x, k), hxk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' := by
                by_contra hnm; simp [relabelGraph, hnm] at ha1
              have hmy : (⟨s(y, k), hyk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' := by
                by_contra hnm; simp [relabelGraph, hnm] at hb1
              have hk6 : k.val < 6 := by
                have hcx := hedge_G' x k hxk hmx
                have hx6 := hall6 x hx
                omega
              let x6 : Fin 6 := ⟨x.val, hall6 x hx⟩
              let y6 : Fin 6 := ⟨y.val, hall6 y hy⟩
              let k6 : Fin 6 := ⟨k.val, hk6⟩
              have hxk6 : ¬ (s(x6, k6)).IsDiag := fun hd => by
                have heq : x6 = k6 := Sym2.mk_isDiag_iff.mp hd
                have hval : x6.val = k6.val := congrArg Fin.val heq
                exact hxk (Sym2.mk_isDiag_iff.mpr (Fin.ext hval))
              have hyk6 : ¬ (s(y6, k6)).IsDiag := fun hd => by
                have heq : y6 = k6 := Sym2.mk_isDiag_iff.mp hd
                have hval : y6.val = k6.val := congrArg Fin.val heq
                exact hyk (Sym2.mk_isDiag_iff.mpr (Fin.ext hval))
              refine ⟨hab, k6, hxk6, hyk6, a1, b1, ?_, ?_, hab1⟩
              · have heq1 : (eS6 ⟨s(x6, k6), hxk6⟩).1 = ⟨s(x, k), hxk⟩ := by
                  apply Subtype.ext; simp [eS6, k6Slot113, k6Emb113, x6, k6, Sym2.map_mk]
                have hsub1 : (⟨(eS6 ⟨s(x6, k6), hxk6⟩).1, hS6_sub (eS6 ⟨s(x6, k6), hxk6⟩).2⟩ :
                    {e : Slot .undirLoopless 113 // e ∈ edgeSet G'}) = ⟨⟨s(x, k), hxk⟩, hmx⟩ :=
                  Subtype.ext heq1
                simp only [relabelGraph, dite_eq_left hmx] at ha1
                change some (lr ⟨(eS6 ⟨s(x6, k6), hxk6⟩).1, hS6_sub (eS6 ⟨s(x6, k6), hxk6⟩).2⟩) = some a1
                rw [hsub1]; exact ha1
              · have heq2 : (eS6 ⟨s(y6, k6), hyk6⟩).1 = ⟨s(y, k), hyk⟩ := by
                  apply Subtype.ext; simp [eS6, k6Slot113, k6Emb113, y6, k6, Sym2.map_mk]
                have hsub2 : (⟨(eS6 ⟨s(y6, k6), hyk6⟩).1, hS6_sub (eS6 ⟨s(y6, k6), hyk6⟩).2⟩ :
                    {e : Slot .undirLoopless 113 // e ∈ edgeSet G'}) = ⟨⟨s(y, k), hyk⟩, hmy⟩ :=
                  Subtype.ext heq2
                simp only [relabelGraph, dite_eq_left hmy] at hb1
                change some (lr ⟨(eS6 ⟨s(y6, k6), hyk6⟩).1, hS6_sub (eS6 ⟨s(y6, k6), hyk6⟩).2⟩) = some b1
                rw [hsub2]; exact hb1
            have hU6card : U6.card = U.card := by
              rw [Finset.card_image_of_injective, Finset.card_attach]
              intro ⟨x, _⟩ ⟨y, _⟩ h; exact Subtype.ext (Fin.ext (Fin.mk.inj h))
            exact le_trans (hU6card ▸ hcl6.card_le_cliqueNum) (Nat.le_max_left _ _)
          · -- All vertices in U lie in {6, 112} -> U.card ≤ 2 ≤ 4
            have hsub : U ⊆ {⟨6, by decide⟩, ⟨112, by decide⟩} := by
              intro x hx
              by_cases hxu : x = u0
              · subst hxu; rcases huH with h | h <;> simp [Fin.ext_iff, h]
              · rcases hdist_class x u0 (hU.isClique hx hu0 hxu) with ⟨_, h2⟩ | ⟨hxH, _⟩ | ⟨_, _, h2, _⟩
                · omega
                · rcases hxH with h | h <;> simp [Fin.ext_iff, h]
                · omega
            have hle2 : U.card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
            exact le_trans (by omega : U.card ≤ 4) (Nat.le_max_right _ _)
          · -- All vertices in U lie in {7..51} -> pigeonhole into Fin 2 × Fin 2 gives U.card ≤ 4!
            have hallL : ∀ x ∈ U, 7 ≤ x.val ∧ x.val ≤ 51 := by
              intro x hx
              by_cases hxu : x = u0
              · subst hxu; exact ⟨huL1, huL2⟩
              · rcases hdist_class x u0 (hU.isClique hx hu0 hxu) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨hx1, hx2, _, _⟩
                · omega
                · omega
                · exact ⟨hx1, hx2⟩
            have hmem6 : ∀ (x : Fin 113) (hx : 7 ≤ x.val ∧ x.val ≤ 51),
                (⟨s(x, ⟨6, by decide⟩), by rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ :
                  Slot .undirLoopless 113) ∈ edgeSet G' := by
              intro x ⟨hx1, hx2⟩
              rw [mem_edgeSet]
              let x112 : Fin 112 := ⟨x.val, by omega⟩
              have hcast : castSlot (m := .undirLoopless) ⟨s(x112, balancedHub), by
                  rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [x112, balancedHub] at this; omega⟩ =
                  ⟨s(x, ⟨6, by decide⟩), by rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ := by
                apply Subtype.ext; simp [castSlot, Sym2.map_mk, x112, balancedHub]
              rw [← hcast]
              dsimp only [G']
              rw [dupVertex_castSlot]
              change (if isBalancedEdge0 x112 balancedHub then some (0 : Fin 2)
                else if isBalancedEdge1 x112 balancedHub then some 1 else none).isSome = true
              have h0' : isBalancedEdge0 x112 balancedHub = true := by
                unfold isBalancedEdge0 x112 balancedHub; simp; omega
              simp [h0']
            have hmem112 : ∀ (x : Fin 113) (hx : 7 ≤ x.val ∧ x.val ≤ 51),
                (⟨s(x, Fin.last 112), by rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp at this; omega⟩ :
                  Slot .undirLoopless 113) ∈ edgeSet G' := by
              intro x ⟨hx1, hx2⟩
              rw [mem_edgeSet]
              let x112 : Fin 112 := ⟨x.val, by omega⟩
              have hmap : s(x, Fin.last 112).map (collapseVert balancedHub) = s(x112, balancedHub) := by
                rw [Sym2.map_mk, collapseVert_last]
                have hxcast : x = x112.castSucc := Fin.ext rfl
                rw [hxcast, collapseVert_castSucc]
              change (if hd : (s(x, Fin.last 112).map (collapseVert balancedHub)).IsDiag then none
                else balancedG ⟨s(x, Fin.last 112).map (collapseVert balancedHub), hd⟩).isSome = true
              have hnd : ¬ (s(x, Fin.last 112).map (collapseVert balancedHub)).IsDiag := by
                rw [hmap, Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [x112, balancedHub] at this; omega
              rw [dite_eq_right hnd]
              have hsub : (⟨s(x, Fin.last 112).map (collapseVert balancedHub), hnd⟩ : Slot .undirLoopless 112) =
                  ⟨s(x112, balancedHub), by rw [← hmap]; exact hnd⟩ := Subtype.ext hmap
              rw [hsub]
              change (if isBalancedEdge0 x112 balancedHub then some (0 : Fin 2)
                else if isBalancedEdge1 x112 balancedHub then some 1 else none).isSome = true
              have h0' : isBalancedEdge0 x112 balancedHub = true := by
                unfold isBalancedEdge0 x112 balancedHub; simp; omega
              simp [h0']
            let sig : {x : Fin 113 // x ∈ U} → Fin 2 × Fin 2 := fun x =>
              (lr ⟨_, hmem6 x.1 (hallL x.1 x.2)⟩, lr ⟨_, hmem112 x.1 (hallL x.1 x.2)⟩)
            have hsig_inj : Function.Injective sig := by
              intro ⟨x, hx⟩ ⟨y, hy⟩ hsig
              apply Subtype.ext
              by_contra hxy
              rcases (hU.isClique hx hy hxy).2 with ⟨k, hxk, hyk, a, b, ha, hb, hab⟩
              have hmx : (⟨s(x, k), hxk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' := by
                by_contra hnm; simp [relabelGraph, hnm] at ha
              have hcx := hedge_G' x k hxk hmx
              have hxL := hallL x hx
              have hk6112 : k = ⟨6, by decide⟩ ∨ k = Fin.last 112 := by
                have hkval : k.val = 6 ∨ k.val = 112 := by omega
                rcases hkval with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext h)
              rcases hk6112 with rfl | rfl
              · have hmx' : (⟨s(x, ⟨6, by decide⟩), hxk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' := hmem6 x hxL
                have hmy' : (⟨s(y, ⟨6, by decide⟩), hyk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' := hmem6 y (hallL y hy)
                rw [relabelGraph, dite_eq_left hmx'] at ha
                rw [relabelGraph, dite_eq_left hmy'] at hb
                have ha' := Option.some.inj ha
                have hb' := Option.some.inj hb
                have heq : lr ⟨⟨s(x, ⟨6, by decide⟩), hxk⟩, hmx'⟩ = lr ⟨⟨s(y, ⟨6, by decide⟩), hyk⟩, hmy'⟩ :=
                  congrArg Prod.fst hsig
                exact hab (ha'.symm.trans (heq.trans hb'))
              · have hmx' : (⟨s(x, Fin.last 112), hxk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' := hmem112 x hxL
                have hmy' : (⟨s(y, Fin.last 112), hyk⟩ : Slot .undirLoopless 113) ∈ edgeSet G' := hmem112 y (hallL y hy)
                rw [relabelGraph, dite_eq_left hmx'] at ha
                rw [relabelGraph, dite_eq_left hmy'] at hb
                have ha' := Option.some.inj ha
                have hb' := Option.some.inj hb
                have heq : lr ⟨⟨s(x, Fin.last 112), hxk⟩, hmx'⟩ = lr ⟨⟨s(y, Fin.last 112), hyk⟩, hmy'⟩ :=
                  congrArg Prod.snd hsig
                exact hab (ha'.symm.trans (heq.trans hb'))
            have hcard4 : U.card ≤ 4 := by
              have hle := Fintype.card_le_of_injective sig hsig_inj
              simpa using hle
            exact le_trans hcard4 (Nat.le_max_right _ _) :
        Dnum (relabelGraph G' lr) ≤
          max (Dnum (k6Graph (fun e6 => lr ⟨(eS6 e6).1, hS6_sub (eS6 e6).2⟩))) 4)
    have hmarg := expectedD_le_marginal G' (Finset.card_pos.mp (by rw [hdE]; omega)) S6 hS6_sub
      (fun lrS => ((max (Dnum (k6Graph (fun e6 => lrS (eS6 e6)))) 4 : ℕ) : ℝ)) hD_le
    refine le_trans hmarg ?_
    let eFun : (Slot .undirLoopless 6 → Fin 2) ≃ ({e : Slot .undirLoopless 113 // e ∈ S6} → Fin 2) :=
      Equiv.arrowCongr eS6 (Equiv.refl (Fin 2))
    rw [← Equiv.sum_comp eFun, ← k6_expected_max4_third]
    refine le_of_eq (Finset.sum_congr rfl fun c _ => ?_)
    have hfun : (fun e6 => eFun c (eS6 e6)) = c := by funext e6; simp [eFun]
    rw [hfun]
    refine congrArg (· * ((max (Dnum (k6Graph c)) 4 : ℕ) : ℝ)) ?_
    rw [← Equiv.prod_comp eS6]
    refine Finset.prod_congr rfl fun e6 _ => ?_
    have hev : eFun c (eS6 e6) = c e6 := by simp [eFun]
    rw [hev]
    rcases fin2_eq_zero_or_one (c e6) with h | h
    · rw [h, ite_eq_left rfl]; exact hdp0
    · rw [h, ite_eq_right (by decide)]; exact hdp1

/-! ### Section 4: Theorem 1(c) - Unbounded Bipartite Collapse Family `K_{2^r, r} ⊔ K_{1, r 2^r}` -/

/-- Vertex count of `G_{2^r, r} = K_{2^r, r} ⊔ K_{1, r 2^r}`:
`A = [0, 2^r)`, `B = [2^r, 2^r + r)`, `hub = 2^r + r`, `leaves = [2^r + r + 1, 2^r + r + 1 + r * 2^r)`. -/
def bipVertCount (r : ℕ) : ℕ :=
  2 ^ r + r + 1 + 2 ^ r * r

def bipHub (r : ℕ) : Fin (bipVertCount r) :=
  ⟨2 ^ r + r, by unfold bipVertCount; omega⟩

def isBipEdge0 (r : ℕ) (u v : Fin (bipVertCount r)) : Bool :=
  (u.val == 2 ^ r + r && 2 ^ r + r + 1 ≤ v.val) ||
  (v.val == 2 ^ r + r && 2 ^ r + r + 1 ≤ u.val)

def isBipEdge1 (r : ℕ) (u v : Fin (bipVertCount r)) : Bool :=
  (u.val < 2 ^ r && 2 ^ r ≤ v.val && v.val < 2 ^ r + r) ||
  (v.val < 2 ^ r && 2 ^ r ≤ u.val && u.val < 2 ^ r + r)

/-- Balanced bipartite collapse graph `G_{2^r, r} = K_{2^r, r} ⊔ K_{1, r 2^r}` in `.undirLoopless`. -/
def bipCollapseG (r : ℕ) : LGraph .undirLoopless (bipVertCount r) 2 := fun e =>
  Sym2.lift ⟨fun u v =>
    if isBipEdge0 r u v then some 0
    else if isBipEdge1 r u v then some 1
    else none,
    fun u v => by
      have h0 : isBipEdge0 r u v = isBipEdge0 r v u := by
        unfold isBipEdge0; exact Bool.or_comm _ _
      have h1 : isBipEdge1 r u v = isBipEdge1 r v u := by
        unfold isBipEdge1; exact Bool.or_comm _ _
      dsimp only; rw [h0, h1]⟩ e.1

/-- Closed-form expected row-distinctness `E_p[D_A]` on `K_{2^r, r}` (Eq. (3) of the paper). -/
noncomputable def expectedDA (r : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    (r.choose j : ℝ) * (1 - (1 - p ^ j * (1 - p) ^ (r - j)) ^ (2 ^ r))

/-- Exact closed form: under i.i.d. `Bernoulli(p)` entries on `Fin (2^r) × Fin r`, the expected
number of distinct rows `E_p[|{row_i : i ∈ Fin (2^r)}|]` equals `expectedDA r p`. -/
theorem expected_distinct_rows_eq (r : ℕ) (p : ℝ) :
    (∑ M : Fin (2 ^ r) → Fin r → Fin 2,
      (∏ i : Fin (2 ^ r), ∏ b : Fin r, (if M i b = 1 then p else 1 - p)) *
        ((Finset.univ.image M).card : ℝ)) =
    expectedDA r p := by
  classical
  let wRow : (Fin r → Fin 2) → ℝ := fun x => ∏ b : Fin r, (if x b = 1 then p else 1 - p)
  have hsum_row : ∑ x : Fin r → Fin 2, wRow x = 1 := by
    have hps := Fintype.prod_sum (fun (_b : Fin r) (a : Fin 2) => if a = 1 then p else 1 - p)
    dsimp only [wRow]
    rw [← hps]
    have h1 : ∀ _b : Fin r, ∑ a : Fin 2, (if a = 1 then p else 1 - p) = 1 := fun _ => by
      rw [Fin.sum_univ_two]; norm_num
    exact Finset.prod_eq_one fun b _ => h1 b
  -- Rewrite |image M| = ∑ x, 1_{∃ i, M i = x} and exchange sums
  have hcard_eq : ∀ M : Fin (2 ^ r) → Fin r → Fin 2,
      ((Finset.univ.image M).card : ℝ) =
      ∑ x : Fin r → Fin 2, if ∃ i : Fin (2 ^ r), M i = x then (1 : ℝ) else 0 := by
    intro M
    have hfilt : Finset.univ.image M = Finset.univ.filter fun x => ∃ i : Fin (2 ^ r), M i = x := by
      ext x; simp
    rw [hfilt]
    simp
  simp_rw [hcard_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- For each fixed vector x : Fin r → Fin 2, P(∃ i, M i = x) = 1 - (1 - wRow x)^(2^r)
  have hper_x : ∀ x : Fin r → Fin 2,
      (∑ M : Fin (2 ^ r) → Fin r → Fin 2,
        (∏ i : Fin (2 ^ r), wRow (M i)) * (if ∃ i : Fin (2 ^ r), M i = x then (1 : ℝ) else 0)) =
      1 - (1 - wRow x) ^ (2 ^ r) := by
    intro x
    have hsum_all : ∑ M : Fin (2 ^ r) → Fin r → Fin 2, ∏ i : Fin (2 ^ r), wRow (M i) = 1 := by
      rw [← Fintype.prod_sum]
      simp [hsum_row]
    have hsplit :
        (∑ M : Fin (2 ^ r) → Fin r → Fin 2,
          (∏ i : Fin (2 ^ r), wRow (M i)) * (if ∃ i : Fin (2 ^ r), M i = x then (1 : ℝ) else 0)) =
        (∑ M : Fin (2 ^ r) → Fin r → Fin 2, ∏ i : Fin (2 ^ r), wRow (M i)) -
        (∑ M : Fin (2 ^ r) → Fin r → Fin 2,
          ∏ i : Fin (2 ^ r), (if M i = x then 0 else wRow (M i))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun M _ => ?_
      by_cases hex : ∃ i : Fin (2 ^ r), M i = x
      · rcases hex with ⟨i0, hi0⟩
        have hzero : ∏ i : Fin (2 ^ r), (if M i = x then (0 : ℝ) else wRow (M i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
        rw [ite_eq_left ⟨i0, hi0⟩, mul_one, hzero, sub_zero]
      · rw [ite_eq_right hex, mul_zero]
        push Not at hex
        have hpeq : ∏ i : Fin (2 ^ r), (if M i = x then 0 else wRow (M i)) =
            ∏ i : Fin (2 ^ r), wRow (M i) :=
          Finset.prod_congr rfl fun i _ => ite_eq_right (hex i)
        rw [hpeq, sub_self]
    have hps2 := Fintype.prod_sum (fun (_i : Fin (2 ^ r)) (y : Fin r → Fin 2) =>
      if y = x then (0 : ℝ) else wRow y)
    rw [hsplit, hsum_all, ← hps2]
    congr 1
    have hrow_ne : ∑ y : Fin r → Fin 2, (if y = x then (0 : ℝ) else wRow y) = 1 - wRow x := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin r → Fin 2)) wRow (Finset.mem_univ x)
      rw [hsum_row] at h
      have hite : ∑ y : Fin r → Fin 2, (if y = x then (0 : ℝ) else wRow y) =
          ∑ y ∈ Finset.univ.erase x, wRow y := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun y hy => ite_eq_right (Finset.mem_erase.mp hy).1
      linarith
    simp [hrow_ne]
  have h1 :
      (∑ x : Fin r → Fin 2, ∑ M : Fin (2 ^ r) → Fin r → Fin 2,
        (∏ i : Fin (2 ^ r), ∏ b : Fin r, (if M i b = 1 then p else 1 - p)) *
          (if ∃ i : Fin (2 ^ r), M i = x then (1 : ℝ) else 0)) =
      ∑ x : Fin r → Fin 2, (1 - (1 - wRow x) ^ (2 ^ r)) :=
    Finset.sum_congr rfl fun x _ => hper_x x
  rw [h1]
  -- Group x : Fin r → Fin 2 by Hamming weight j = #{b | x b = 1}
  have hwRow_wt : ∀ x : Fin r → Fin 2,
      wRow x = p ^ (Finset.univ.filter fun b : Fin r => x b = 1).card *
        (1 - p) ^ (r - (Finset.univ.filter fun b : Fin r => x b = 1).card) := by
    intro x
    let S := Finset.univ.filter fun b : Fin r => x b = 1
    have hsplit_b : wRow x = (∏ b ∈ S, (if x b = 1 then p else 1 - p)) *
        (∏ b ∈ Sᶜ, (if x b = 1 then p else 1 - p)) := by
      dsimp [wRow]
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit_b]
    have hp1 : ∏ b ∈ S, (if x b = 1 then p else 1 - p) = p ^ S.card := by
      have h : ∀ b ∈ S, (if x b = 1 then p else 1 - p) = p := fun b hb =>
        ite_eq_left (Finset.mem_filter.mp hb).2
      rw [Finset.prod_congr rfl h, Finset.prod_const]
    have hp2 : ∏ b ∈ Sᶜ, (if x b = 1 then p else 1 - p) = (1 - p) ^ (r - S.card) := by
      have h : ∀ b ∈ Sᶜ, (if x b = 1 then p else 1 - p) = 1 - p := fun b hb => by
        have hnb : x b ≠ 1 := by
          intro heq; exact (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        exact ite_eq_right hnb
      rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    rw [hp1, hp2]
  simp_rw [hwRow_wt]
  -- Partition Fin r → Fin 2 by support S = {b | x b = 1} (bijection with Finset (Fin r))
  let eSet : (Fin r → Fin 2) ≃ Finset (Fin r) :=
    { toFun := fun x => Finset.univ.filter fun b => x b = 1
      invFun := fun S b => if b ∈ S then 1 else 0
      left_inv := fun x => by
        funext b
        rcases fin2_eq_zero_or_one (x b) with h | h <;> simp [h]
      right_inv := fun S => by
        ext b; by_cases hb : b ∈ S <;> simp [hb] }
  rw [← Equiv.sum_comp eSet.symm]
  have hrew2 :
      (∑ S : Finset (Fin r),
        (1 - (1 - p ^ (Finset.univ.filter fun b => eSet.symm S b = 1).card *
          (1 - p) ^ (r - (Finset.univ.filter fun b => eSet.symm S b = 1).card)) ^ (2 ^ r))) =
      ∑ S : Finset (Fin r), (1 - (1 - p ^ S.card * (1 - p) ^ (r - S.card)) ^ (2 ^ r)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have h : (Finset.univ.filter fun b => eSet.symm S b = 1) = S := eSet.apply_symm_apply S
    rw [h]
  rw [hrew2]
  have hpow : ∑ S : Finset (Fin r), (1 - (1 - p ^ S.card * (1 - p) ^ (r - S.card)) ^ (2 ^ r)) =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        (1 - (1 - p ^ S.card * (1 - p) ^ (r - S.card)) ^ (2 ^ r)) :=
    Finset.sum_congr (by ext S; simp) (fun _ _ => rfl)
  rw [hpow]
  have hcard_sum := Finset.sum_powerset_apply_card
    (x := (Finset.univ : Finset (Fin r)))
    (f := fun j => 1 - (1 - p ^ j * (1 - p) ^ (r - j)) ^ (2 ^ r))
  rw [hcard_sum, Finset.card_univ, Fintype.card_fin]
  simp_rw [nsmul_eq_mul]
  rfl

/-- Bernoulli's inequality: `1 - (1 - w)^k ≤ k * w` for `0 ≤ w ≤ 1`. -/
private theorem one_sub_pow_le_mul (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (k : ℕ) :
    1 - (1 - w) ^ k ≤ (k : ℝ) * w := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    have hpow : (1 - w) ^ m ≤ 1 := pow_le_one₀ h1w (by linarith)
    nlinarith

/-- Lower bound on `expectedDA r (1 / 2)` for all `r ≥ 1`. -/
theorem expectedDA_half_ge (r : ℕ) :
    (1 - Real.exp (-1)) * (2 : ℝ) ^ r ≤ expectedDA r (1 / 2) := by
  unfold expectedDA
  have hterm : ∀ j ∈ Finset.range (r + 1),
      (r.choose j : ℝ) * (1 - (1 - (1 / 2 : ℝ) ^ j * (1 - 1 / 2) ^ (r - j)) ^ (2 ^ r)) =
      (r.choose j : ℝ) * (1 - (1 - (1 / (2 : ℝ) ^ r)) ^ (2 ^ r)) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12, ← pow_add, Nat.add_sub_of_le hjr, one_div_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum_choose : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [hsum_choose]
  have hexp : (1 - 1 / (2 : ℝ) ^ r) ^ (2 ^ r) ≤ Real.exp (-1) := by
    have h1 : 1 - 1 / (2 : ℝ) ^ r ≤ Real.exp (-(1 / (2 : ℝ) ^ r)) := by
      have h := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ r))
      linarith
    have hnn : 0 ≤ 1 - 1 / (2 : ℝ) ^ r := by
      have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hdiv : 1 / (2 : ℝ) ^ r ≤ 1 := div_le_one_of_le₀ h2r (by positivity)
      linarith
    calc (1 - 1 / (2 : ℝ) ^ r) ^ (2 ^ r)
        ≤ (Real.exp (-(1 / (2 : ℝ) ^ r))) ^ (2 ^ r) := pow_le_pow_left₀ hnn h1 _
      _ = Real.exp (((2 ^ r : ℕ) : ℝ) * (-(1 / (2 : ℝ) ^ r))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (-1) := by
          congr 1
          have hpos : (2 : ℝ) ^ r ≠ 0 := by positivity
          push_cast
          field_simp [hpos]
  have h2r_pos : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
  nlinarith

/-- Upper bound on `expectedDA r (1 / 3)` via `hoeffding_bin_lower` and `hoeffding_bin_upper`. -/
theorem expectedDA_third_le (r : ℕ) (hr : 1 ≤ r) :
    expectedDA r (1 / 3) ≤ 2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) := by
  unfold expectedDA
  let S_lo := (Finset.range (r + 1)).filter fun j : ℕ => (j : ℝ) ≤ (5 / 12 : ℝ) * (r : ℝ)
  let S_hi := (Finset.range (r + 1)).filter fun j : ℕ => ¬ ((j : ℝ) ≤ (5 / 12 : ℝ) * (r : ℝ))
  have hsplit :
      (∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * (1 - (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r))) =
      (∑ j ∈ S_lo, (r.choose j : ℝ) * (1 - (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r))) +
      (∑ j ∈ S_hi, (r.choose j : ℝ) * (1 - (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r))) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1))
      (fun j : ℕ => (j : ℝ) ≤ (5 / 12 : ℝ) * (r : ℝ)) _).symm
  rw [hsplit]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  -- Part 1: j ≤ (5/12) r -> bound 1 - (1 - w)^(2^r) ≤ 1 and apply hoeffding_bin_lower at θ = 1/2
  have hlo :
      (∑ j ∈ S_lo, (r.choose j : ℝ) * (1 - (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r))) ≤
      (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) := by
    have h1 : ∀ j ∈ S_lo,
        (r.choose j : ℝ) * (1 - (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r)) ≤
        (r.choose j : ℝ) := by
      intro j _
      have hw1 : (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j) ≤ 1 := by
        have h1' : (1 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2' : (1 - (1 / 3 : ℝ)) ^ (r - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact (mul_le_of_le_one_left (by positivity) h1').trans h2'
      have hpow_nn : 0 ≤ (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r) :=
        pow_nonneg (sub_nonneg.mpr hw1) _
      have hc_nn : (0 : ℝ) ≤ (r.choose j : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : (∑ j ∈ S_lo, (r.choose j : ℝ)) =
        (2 : ℝ) ^ r * ∑ j ∈ S_lo, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2) ^ (r - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12, mul_assoc ((r.choose j : ℝ)), ← pow_add, Nat.add_sub_of_le hjr, one_div_pow]
      have h2r_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
      field_simp [h2r_ne]
    have hfilt_eq : S_lo = (Finset.range (r + 1)).filter
        (fun j : ℕ => (j : ℝ) ≤ (r : ℝ) * (1 / 2 : ℝ) - (r : ℝ) / 12) := by
      ext j; simp only [S_lo, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    calc (∑ j ∈ S_lo, (r.choose j : ℝ) * (1 - (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r)))
        ≤ ∑ j ∈ S_lo, (r.choose j : ℝ) := Finset.sum_le_sum h1
      _ = (2 : ℝ) ^ r * ∑ j ∈ S_lo, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2) ^ (r - j) := h2
      _ ≤ (2 : ℝ) ^ r * Real.exp (-2 * ((r : ℝ) / 12) ^ 2 / (r : ℝ)) := by
          rw [hfilt_eq]
          exact mul_le_mul_of_nonneg_left
            (hoeffding_bin_lower r hr (1 / 2) (by norm_num) (by norm_num) ((r : ℝ) / 12) (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) := by
          congr 2; field_simp [hr_ne]; ring
  -- Part 2: j > (5/12) r -> Bernoulli inequality + hoeffding_bin_upper at θ = 1/3
  have hhi :
      (∑ j ∈ S_hi, (r.choose j : ℝ) * (1 - (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r))) ≤
      (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) := by
    have h1 : ∀ j ∈ S_hi,
        (r.choose j : ℝ) * (1 - (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r)) ≤
        (2 : ℝ) ^ r * ((r.choose j : ℝ) * (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) := by
      intro j _
      have hw0 : 0 ≤ (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j) := by positivity
      have hw1 : (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j) ≤ 1 := by
        have h1' : (1 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2' : (1 - (1 / 3 : ℝ)) ^ (r - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact (mul_le_of_le_one_left (by positivity) h1').trans h2'
      have hbern := one_sub_pow_le_mul _ hw0 hw1 (2 ^ r)
      push_cast at hbern
      have hc_nn : (0 : ℝ) ≤ (r.choose j : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsub : S_hi ⊆ (Finset.range (r + 1)).filter
        (fun j : ℕ => (r : ℝ) * (1 / 3 : ℝ) + (r : ℝ) / 12 ≤ (j : ℝ)) := by
      intro j hj
      simp only [S_hi, Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, by linarith⟩
    calc (∑ j ∈ S_hi, (r.choose j : ℝ) * (1 - (1 - (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) ^ (2 ^ r)))
        ≤ ∑ j ∈ S_hi, (2 : ℝ) ^ r * ((r.choose j : ℝ) * (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j)) :=
          Finset.sum_le_sum h1
      _ = (2 : ℝ) ^ r * ∑ j ∈ S_hi, (r.choose j : ℝ) * (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ r * ∑ j ∈ (Finset.range (r + 1)).filter
            (fun j : ℕ => (r : ℝ) * (1 / 3 : ℝ) + (r : ℝ) / 12 ≤ (j : ℝ)),
            (r.choose j : ℝ) * (1 / 3 : ℝ) ^ j * (1 - 1 / 3) ^ (r - j) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ r * Real.exp (-2 * ((r : ℝ) / 12) ^ 2 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (hoeffding_bin_upper r hr (1 / 3) (by norm_num) (by norm_num) ((r : ℝ) / 12) (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) := by
          congr 2; field_simp [hr_ne]; ring
  linarith

/-- Exact edge counts and empirical distributions for `bipCollapseG r` and its hub duplication. -/
private theorem bipCollapseG_counts (r : ℕ) (hr : 1 ≤ r) :
    labelCount (bipCollapseG r) 0 = 2 ^ r * r ∧
    labelCount (bipCollapseG r) 1 = 2 ^ r * r ∧
    (edgeSet (bipCollapseG r)).card = 2 * (2 ^ r * r) ∧
    labelCount (dupVertex (bipCollapseG r) (bipHub r)) 0 = 2 * (2 ^ r * r) ∧
    labelCount (dupVertex (bipCollapseG r) (bipHub r)) 1 = 2 ^ r * r ∧
    (edgeSet (dupVertex (bipCollapseG r) (bipHub r))).card = 3 * (2 ^ r * r) := by
  let N := bipVertCount r
  let k := 2 ^ r
  have h0_eq : (Finset.univ.filter fun e : Slot .undirLoopless N => bipCollapseG r e = some 0) =
      (Finset.univ : Finset (Fin (k * r))).image fun j =>
        (⟨s(bipHub r, ⟨k + r + 1 + j.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩), by
          rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [bipHub, k] at this; omega⟩ :
          Slot .undirLoopless N) := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Subtype.mk.injEq,
        Sym2.eq_iff]
      constructor
      · intro h
        change (if isBipEdge0 r u v then some 0 else if isBipEdge1 r u v then some 1 else none) = some 0 at h
        have h0 : isBipEdge0 r u v = true := by
          by_cases hc : isBipEdge0 r u v = true
          · exact hc
          · simp [hc] at h
        unfold isBipEdge0 at h0
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
        rcases h0 with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · have hvlt : v.val < k + r + 1 + k * r := by simpa [N, bipVertCount, k] using v.isLt
          refine ⟨⟨v.val - (k + r + 1), by dsimp only [k] at *; omega⟩,
            Or.inl ⟨Fin.ext (by simp [bipHub, hu]), Fin.ext (by dsimp only [k] at *; omega)⟩⟩
        · have hult : u.val < k + r + 1 + k * r := by simpa [N, bipVertCount, k] using u.isLt
          refine ⟨⟨u.val - (k + r + 1), by dsimp only [k] at *; omega⟩,
            Or.inr ⟨Fin.ext (by simp [bipHub, hv]), Fin.ext (by dsimp only [k] at *; omega)⟩⟩
      · rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · change (if isBipEdge0 r (bipHub r) ⟨k + r + 1 + j.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ then some 0
            else if isBipEdge1 r (bipHub r) ⟨k + r + 1 + j.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ then some 1 else none) = some 0
          have h0 : isBipEdge0 r (bipHub r) ⟨k + r + 1 + j.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ = true := by
            unfold isBipEdge0; simp [bipHub, k]
          simp [h0]
        · change (if isBipEdge0 r ⟨k + r + 1 + j.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ (bipHub r) then some 0
            else if isBipEdge1 r ⟨k + r + 1 + j.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ (bipHub r) then some 1 else none) = some 0
          have h0 : isBipEdge0 r ⟨k + r + 1 + j.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ (bipHub r) = true := by
            unfold isBipEdge0; simp [bipHub, k]
          simp [h0]
  have h0_card : labelCount (bipCollapseG r) 0 = k * r := by
    unfold labelCount
    rw [h0_eq, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
      · have := congrArg Fin.val h1; simp [bipHub, k] at this; omega
  have h1_eq : (Finset.univ.filter fun e : Slot .undirLoopless N => bipCollapseG r e = some 1) =
      (Finset.univ : Finset (Fin k × Fin r)).image fun ib =>
        (⟨s(⟨ib.1.val, by unfold N bipVertCount; omega⟩, ⟨k + ib.2.val, by unfold N bipVertCount; omega⟩), by
          rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ :
          Slot .undirLoopless N) := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Subtype.mk.injEq,
        Sym2.eq_iff]
      constructor
      · intro h
        change (if isBipEdge0 r u v then some 0 else if isBipEdge1 r u v then some 1 else none) = some 1 at h
        have h1 : isBipEdge1 r u v = true := by
          by_cases hc : isBipEdge0 r u v = true
          · simp [hc] at h
          · simp [hc] at h; exact h
        unfold isBipEdge1 at h1
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
        rcases h1 with ⟨⟨hu, hv1⟩, hv2⟩ | ⟨⟨hv, hu1⟩, hu2⟩
        · refine ⟨(⟨u.val, hu⟩, ⟨v.val - k, by dsimp only [k] at *; omega⟩),
            Or.inl ⟨Fin.ext rfl, Fin.ext (by dsimp only [k] at *; omega)⟩⟩
        · refine ⟨(⟨v.val, hv⟩, ⟨u.val - k, by dsimp only [k] at *; omega⟩),
            Or.inr ⟨Fin.ext rfl, Fin.ext (by dsimp only [k] at *; omega)⟩⟩
      · rintro ⟨⟨i, b⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · change (if isBipEdge0 r _ _ then some 0 else if isBipEdge1 r _ _ then some 1 else none) = some 1
          have h0 : isBipEdge0 r ⟨i.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ ⟨k + b.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ = false := by
            unfold isBipEdge0; simp [k]; omega
          have h1 : isBipEdge1 r ⟨i.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ ⟨k + b.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ = true := by
            unfold isBipEdge1; simp [k, i.isLt, b.isLt]
          simp [h0, h1]
        · change (if isBipEdge0 r _ _ then some 0 else if isBipEdge1 r _ _ then some 1 else none) = some 1
          have h0 : isBipEdge0 r ⟨k + b.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ ⟨i.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ = false := by
            unfold isBipEdge0; simp [k]; omega
          have h1 : isBipEdge1 r ⟨k + b.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ ⟨i.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ = true := by
            unfold isBipEdge1; simp [k, i.isLt, b.isLt]
          simp [h0, h1]
  have h1_card : labelCount (bipCollapseG r) 1 = k * r := by
    unfold labelCount
    rw [h1_eq, Finset.card_image_of_injective]
    · simp
    · rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
      have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases h' with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hi : i₁.val = i₂.val := congrArg (Fin.val : Fin N → ℕ) h1
        have hb : k + b₁.val = k + b₂.val := congrArg (Fin.val : Fin N → ℕ) h2
        exact Prod.ext (Fin.ext hi) (Fin.ext (Nat.add_left_cancel hb))
      · have hi : i₁.val = k + b₂.val := congrArg (Fin.val : Fin N → ℕ) h1
        exact absurd hi (Nat.ne_of_lt (Nat.lt_of_lt_of_le i₁.isLt (Nat.le_add_right k b₂.val)))
  have hE_card : (edgeSet (bipCollapseG r)).card = 2 * (k * r) := by
    have h := sum_labelCount (bipCollapseG r)
    rw [Fin.sum_univ_two, h0_card, h1_card] at h; omega
  -- Now dupVertex (bipCollapseG r) (bipHub r): adds k*r label-0 edges to Fin.last N and 0 label-1 edges
  have hd0_eq : (Finset.univ.filter fun e : Slot .undirLoopless (N + 1) =>
      dupVertex (bipCollapseG r) (bipHub r) e = some 0) =
      ((Finset.univ.filter fun e : Slot .undirLoopless N => bipCollapseG r e = some 0).image castSlot) ∪
      ((Finset.univ : Finset (Fin (k * r))).image fun j =>
        (⟨s(Fin.last N, ⟨k + r + 1 + j.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩), by
          rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [N, bipVertCount, k] at this; omega⟩ :
          Slot .undirLoopless (N + 1))) := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      revert hs
      refine Fin.lastCases ?_ (fun u' => ?_) u
      · refine Fin.lastCases ?_ (fun v' => ?_) v
        · intro hs; exact absurd (Sym2.mk_isDiag_iff.mpr rfl) hs
        · intro hs; constructor
          · intro h
            right
            change (if hd : (s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r))).IsDiag
              then none else bipCollapseG r ⟨s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r)), hd⟩) = some 0 at h
            by_cases hd : (s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r))).IsDiag
            · rw [dite_eq_left hd] at h; cases h
            · rw [dite_eq_right hd] at h
              have hmap : s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r)) = s(bipHub r, v') := by
                rw [Sym2.map_mk, collapseVert_last, collapseVert_castSucc]
              have hval : bipCollapseG r ⟨s(bipHub r, v'), by rw [← hmap]; exact hd⟩ = some 0 := by
                convert h using 2; exact Subtype.ext hmap.symm
              change (if isBipEdge0 r (bipHub r) v' then some 0 else
                if isBipEdge1 r (bipHub r) v' then some 1 else none) = some 0 at hval
              have h0 : isBipEdge0 r (bipHub r) v' = true := by
                by_cases hc : isBipEdge0 r (bipHub r) v' = true
                · exact hc
                · simp [hc] at hval
              unfold isBipEdge0 at h0
              simp only [bipHub, Fin.val_mk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
              have hvlt : v'.val < k + r + 1 + k * r := by simpa [N, bipVertCount, k] using v'.isLt
              have hvge : k + r + 1 ≤ v'.val := by
                dsimp only [k]
                rcases h0 with ⟨_, h0a⟩ | ⟨_, h0b⟩
                · exact h0a
                · exact absurd (of_decide_eq_true h0b) (Nat.not_succ_le_self (2 ^ r + r))
              refine ⟨⟨v'.val - (k + r + 1), by dsimp only [k] at *; omega⟩, ?_⟩
              apply Subtype.ext
              change s(Fin.last N, (⟨k + r + 1 + (v'.val - (k + r + 1)), _⟩ : Fin (N + 1))) = s(Fin.last N, v'.castSucc)
              rw [Sym2.eq_iff]; left; exact ⟨rfl, Fin.ext (by simp; omega)⟩
          · rintro (⟨e, _, hEq⟩ | ⟨j, hEq⟩)
            · exfalso
              rcases e with ⟨s0, _⟩
              induction s0 using Sym2.ind with
              | _ a b =>
                have h' := congrArg Subtype.val hEq
                simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
                rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Fin.castSucc_ne_last a h1
                · exact Fin.castSucc_ne_last b h2
            · have h' := Sym2.eq_iff.mp (congrArg Subtype.val hEq)
              have hv' : v'.val = k + r + 1 + j.val := by
                rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
                · have := congrArg Fin.val h2; simpa using this.symm
                · exact absurd h1.symm (Fin.castSucc_ne_last v')
              change (if hd : (s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r))).IsDiag
                then none else bipCollapseG r ⟨s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r)), hd⟩) = some 0
              have hmap : s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r)) = s(bipHub r, v') := by
                rw [Sym2.map_mk, collapseVert_last, collapseVert_castSucc]
              have hnd : ¬ (s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r))).IsDiag := by
                rw [hmap, Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [bipHub] at this; dsimp only [k] at hv'; omega
              rw [dite_eq_right hnd]
              have hsub : (⟨s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r)), hnd⟩ : Slot .undirLoopless N) =
                  ⟨s(bipHub r, v'), by rw [← hmap]; exact hnd⟩ := Subtype.ext hmap
              rw [hsub]
              change (if isBipEdge0 r (bipHub r) v' then some 0 else
                if isBipEdge1 r (bipHub r) v' then some 1 else none) = some 0
              have h0 : isBipEdge0 r (bipHub r) v' = true := by unfold isBipEdge0; simp [bipHub]; dsimp only [k] at hv'; omega
              simp [h0]
      · refine Fin.lastCases (fun hs => ?_) (fun v' hs => ?_) v
        · constructor
          · intro h
            right
            change (if hd : (s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r))).IsDiag
              then none else bipCollapseG r ⟨s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r)), hd⟩) = some 0 at h
            by_cases hd : (s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r))).IsDiag
            · rw [dite_eq_left hd] at h; cases h
            · rw [dite_eq_right hd] at h
              have hmap : s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r)) = s(u', bipHub r) := by
                rw [Sym2.map_mk, collapseVert_castSucc, collapseVert_last]
              have hval : bipCollapseG r ⟨s(u', bipHub r), by rw [← hmap]; exact hd⟩ = some 0 := by
                convert h using 2; exact Subtype.ext hmap.symm
              change (if isBipEdge0 r u' (bipHub r) then some 0 else
                if isBipEdge1 r u' (bipHub r) then some 1 else none) = some 0 at hval
              have h0 : isBipEdge0 r u' (bipHub r) = true := by
                by_cases hc : isBipEdge0 r u' (bipHub r) = true
                · exact hc
                · simp [hc] at hval
              unfold isBipEdge0 at h0
              simp only [bipHub, Fin.val_mk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
              have hult : u'.val < k + r + 1 + k * r := by simpa [N, bipVertCount, k] using u'.isLt
              have huge : k + r + 1 ≤ u'.val := by
                dsimp only [k]
                rcases h0 with ⟨_, h0a⟩ | ⟨_, h0b⟩
                · exact absurd (of_decide_eq_true h0a) (Nat.not_succ_le_self (2 ^ r + r))
                · exact h0b
              refine ⟨⟨u'.val - (k + r + 1), by dsimp only [k] at *; omega⟩, ?_⟩
              apply Subtype.ext
              change s(Fin.last N, (⟨k + r + 1 + (u'.val - (k + r + 1)), _⟩ : Fin (N + 1))) = s(u'.castSucc, Fin.last N)
              rw [Sym2.eq_iff]; right; exact ⟨rfl, Fin.ext (by simp; omega)⟩
          · rintro (⟨e, _, hEq⟩ | ⟨j, hEq⟩)
            · exfalso
              rcases e with ⟨s0, _⟩
              induction s0 using Sym2.ind with
              | _ a b =>
                have h' := congrArg Subtype.val hEq
                simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
                rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact Fin.castSucc_ne_last b h2
                · exact Fin.castSucc_ne_last a h1
            · have h' := Sym2.eq_iff.mp (congrArg Subtype.val hEq)
              have hu' : u'.val = k + r + 1 + j.val := by
                rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact absurd h1.symm (Fin.castSucc_ne_last u')
                · have := congrArg Fin.val h2; simpa using this.symm
              change (if hd : (s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r))).IsDiag
                then none else bipCollapseG r ⟨s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r)), hd⟩) = some 0
              have hmap : s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r)) = s(u', bipHub r) := by
                rw [Sym2.map_mk, collapseVert_castSucc, collapseVert_last]
              have hnd : ¬ (s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r))).IsDiag := by
                rw [hmap, Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [bipHub] at this; dsimp only [k] at hu'; omega
              rw [dite_eq_right hnd]
              have hsub : (⟨s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r)), hnd⟩ : Slot .undirLoopless N) =
                  ⟨s(u', bipHub r), by rw [← hmap]; exact hnd⟩ := Subtype.ext hmap
              rw [hsub]
              change (if isBipEdge0 r u' (bipHub r) then some 0 else
                if isBipEdge1 r u' (bipHub r) then some 1 else none) = some 0
              have h0 : isBipEdge0 r u' (bipHub r) = true := by unfold isBipEdge0; simp [bipHub]; dsimp only [k] at hu'; omega
              simp [h0]
        · have huv' : ¬ (s(u', v')).IsDiag := fun h =>
            hs ((sym2_map_isDiag_iff (Fin.castSucc_injective N) s(u', v')).mpr h)
          have hcast : castSlot (m := .undirLoopless) ⟨s(u', v'), huv'⟩ = ⟨s(u'.castSucc, v'.castSucc), hs⟩ := by
            apply Subtype.ext; simp [castSlot, Sym2.map_mk]
          rw [← hcast, dupVertex_castSlot]
          constructor
          · intro h; left; exact ⟨⟨s(u', v'), huv'⟩, h, rfl⟩
          · rintro (⟨e, he, hEq⟩ | ⟨j, hEq⟩)
            · rwa [← castSlot_injective hEq]
            · exfalso
              have h' := congrArg Subtype.val hEq
              rw [hcast] at h'
              simp only [Sym2.eq_iff] at h'
              rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (Fin.castSucc_ne_last u').symm h1
              · exact (Fin.castSucc_ne_last v').symm h1
  have hd0_card : labelCount (dupVertex (bipCollapseG r) (bipHub r)) 0 = 2 * (k * r) := by
    unfold labelCount
    rw [hd0_eq, Finset.card_union_of_disjoint]
    · have hj_inj : Function.Injective (fun j : Fin (k * r) =>
          (⟨s(Fin.last N, ⟨k + r + 1 + j.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩), by
            rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [N, bipVertCount, k] at this; omega⟩ :
            Slot .undirLoopless (N + 1))) := by
        intro j₁ j₂ h
        have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
        rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
        · have := congrArg Fin.val h1; simp [N, bipVertCount, k] at this; omega
      rw [Finset.card_image_of_injective _ castSlot_injective,
        Finset.card_image_of_injective _ hj_inj, Finset.card_univ, Fintype.card_fin]
      change labelCount (bipCollapseG r) 0 + k * r = 2 * (k * r)
      rw [h0_card]; omega
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨⟨s0, _⟩, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨j, _, hEq⟩
      induction s0 using Sym2.ind with
      | _ a b =>
        have h' := congrArg Subtype.val hEq
        simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
        rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Fin.castSucc_ne_last a).symm h1
        · exact (Fin.castSucc_ne_last b).symm h1
  have hd1_eq : (Finset.univ.filter fun e : Slot .undirLoopless (N + 1) =>
      dupVertex (bipCollapseG r) (bipHub r) e = some 1) =
      (Finset.univ.filter fun e : Slot .undirLoopless N => bipCollapseG r e = some 1).image castSlot := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      revert hs
      refine Fin.lastCases ?_ (fun u' => ?_) u
      · refine Fin.lastCases ?_ (fun v' => ?_) v
        · intro hs; exact absurd (Sym2.mk_isDiag_iff.mpr rfl) hs
        · intro hs; constructor
          · intro h
            exfalso
            change (if hd : (s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r))).IsDiag
              then none else bipCollapseG r ⟨s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r)), hd⟩) = some 1 at h
            by_cases hd : (s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r))).IsDiag
            · rw [dite_eq_left hd] at h; cases h
            · rw [dite_eq_right hd] at h
              have hmap : s(Fin.last N, v'.castSucc).map (collapseVert (bipHub r)) = s(bipHub r, v') := by
                rw [Sym2.map_mk, collapseVert_last, collapseVert_castSucc]
              have hval : bipCollapseG r ⟨s(bipHub r, v'), by rw [← hmap]; exact hd⟩ = some 1 := by
                convert h using 2; exact Subtype.ext hmap.symm
              change (if isBipEdge0 r (bipHub r) v' then some 0 else
                if isBipEdge1 r (bipHub r) v' then some 1 else none) = some 1 at hval
              have h1 : isBipEdge1 r (bipHub r) v' = false := by
                unfold isBipEdge1 bipHub; simp
              simp [h1] at hval
          · rintro ⟨⟨s0, _⟩, _, hEq⟩
            exfalso
            induction s0 using Sym2.ind with
            | _ a b =>
              have h' := congrArg Subtype.val hEq
              simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
              rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Fin.castSucc_ne_last a h1
              · exact Fin.castSucc_ne_last b h2
      · refine Fin.lastCases (fun hs => ?_) (fun v' hs => ?_) v
        · constructor
          · intro h
            exfalso
            change (if hd : (s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r))).IsDiag
              then none else bipCollapseG r ⟨s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r)), hd⟩) = some 1 at h
            by_cases hd : (s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r))).IsDiag
            · rw [dite_eq_left hd] at h; cases h
            · rw [dite_eq_right hd] at h
              have hmap : s(u'.castSucc, Fin.last N).map (collapseVert (bipHub r)) = s(u', bipHub r) := by
                rw [Sym2.map_mk, collapseVert_castSucc, collapseVert_last]
              have hval : bipCollapseG r ⟨s(u', bipHub r), by rw [← hmap]; exact hd⟩ = some 1 := by
                convert h using 2; exact Subtype.ext hmap.symm
              change (if isBipEdge0 r u' (bipHub r) then some 0 else
                if isBipEdge1 r u' (bipHub r) then some 1 else none) = some 1 at hval
              have h1 : isBipEdge1 r u' (bipHub r) = false := by
                unfold isBipEdge1 bipHub; simp
              simp [h1] at hval
          · rintro ⟨⟨s0, _⟩, _, hEq⟩
            exfalso
            induction s0 using Sym2.ind with
            | _ a b =>
              have h' := congrArg Subtype.val hEq
              simp only [castSlot, Sym2.map_mk, Sym2.eq_iff] at h'
              rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Fin.castSucc_ne_last b h2
              · exact Fin.castSucc_ne_last a h1
        · have huv' : ¬ (s(u', v')).IsDiag := fun h =>
            hs ((sym2_map_isDiag_iff (Fin.castSucc_injective N) s(u', v')).mpr h)
          have hcast : castSlot (m := .undirLoopless) ⟨s(u', v'), huv'⟩ = ⟨s(u'.castSucc, v'.castSucc), hs⟩ := by
            apply Subtype.ext; simp [castSlot, Sym2.map_mk]
          rw [← hcast, dupVertex_castSlot]
          constructor
          · intro h; exact ⟨⟨s(u', v'), huv'⟩, h, rfl⟩
          · rintro ⟨e, he, hEq⟩; rwa [← castSlot_injective hEq]
  have hd1_card : labelCount (dupVertex (bipCollapseG r) (bipHub r)) 1 = k * r := by
    unfold labelCount
    rw [hd1_eq, Finset.card_image_of_injective _ castSlot_injective]
    exact h1_card
  have hdE_card : (edgeSet (dupVertex (bipCollapseG r) (bipHub r))).card = 3 * (k * r) := by
    have h := sum_labelCount (dupVertex (bipCollapseG r) (bipHub r))
    rw [Fin.sum_univ_two, hd0_card, hd1_card] at h; omega
  exact ⟨h0_card, h1_card, hE_card, hd0_card, hd1_card, hdE_card⟩

/-- Exact sandwich on `bipCollapseG r` connecting `expectedD` directly to `expectedDA`. -/
theorem bipCollapseG_expectedDA_sandwich (r : ℕ) (hr : 1 ≤ r) :
    expectedDA r (1 / 2) ≤ expectedD (bipCollapseG r) ∧
    expectedD (dupVertex (bipCollapseG r) (bipHub r)) ≤ expectedDA r (1 / 3) + (max r 4 : ℝ) := by
  classical
  let N := bipVertCount r
  let k := 2 ^ r
  have hkr_pos : 0 < k * r := Nat.mul_pos (Nat.two_pow_pos r) hr
  rcases bipCollapseG_counts r hr with ⟨h0, h1, hE, hd0, hd1, hdE⟩
  have hkr_ne : ((k * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkr_pos)
  have hp0 : empDist (bipCollapseG r) 0 = 1 / 2 := by
    unfold empDist; rw [h0, hE]; push_cast; field_simp [hkr_ne]
  have hp1 : empDist (bipCollapseG r) 1 = 1 / 2 := by
    unfold empDist; rw [h1, hE]; push_cast; field_simp [hkr_ne]
  have hdp0 : empDist (dupVertex (bipCollapseG r) (bipHub r)) 0 = 2 / 3 := by
    unfold empDist; rw [hd0, hdE]; push_cast; field_simp [hkr_ne]
  have hdp1 : empDist (dupVertex (bipCollapseG r) (bipHub r)) 1 = 1 / 3 := by
    unfold empDist; rw [hd1, hdE]; push_cast; field_simp [hkr_ne]
  let mkSlotN : Fin k × Fin r → Slot .undirLoopless N := fun ib =>
    ⟨s(⟨ib.1.val, by unfold N bipVertCount; omega⟩, ⟨k + ib.2.val, by unfold N bipVertCount; omega⟩), by
      rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  have hmkN_inj : Function.Injective mkSlotN := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
    rcases h' with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hi : i₁.val = i₂.val := congrArg (Fin.val : Fin N → ℕ) h1
      have hb : k + b₁.val = k + b₂.val := congrArg (Fin.val : Fin N → ℕ) h2
      exact Prod.ext (Fin.ext hi) (Fin.ext (Nat.add_left_cancel hb))
    · have hi : i₁.val = k + b₂.val := congrArg (Fin.val : Fin N → ℕ) h1
      exact absurd hi (Nat.ne_of_lt (Nat.lt_of_lt_of_le i₁.isLt (Nat.le_add_right k b₂.val)))
  have hmkN_mem : ∀ ib : Fin k × Fin r, mkSlotN ib ∈ edgeSet (bipCollapseG r) := by
    rintro ⟨i, b⟩
    rw [mem_edgeSet]
    change (if isBipEdge0 r _ _ then some (0 : Fin 2) else if isBipEdge1 r _ _ then some 1 else none).isSome = true
    have h1' : isBipEdge1 r ⟨i.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ ⟨k + b.val, by dsimp only [N, k]; unfold bipVertCount; omega⟩ = true := by
      unfold isBipEdge1; simp [k, i.isLt, b.isLt]
    simp only [h1', ↓reduceIte]; split_ifs <;> rfl
  constructor
  · -- Lower bound: expectedDA r (1/2) ≤ expectedD (bipCollapseG r)
    let S := Finset.univ.image mkSlotN
    have hS_sub : S ⊆ edgeSet (bipCollapseG r) := by
      intro e he; rcases Finset.mem_image.mp he with ⟨ib, _, rfl⟩; exact hmkN_mem ib
    let eS : Fin k × Fin r ≃ {e : Slot .undirLoopless N // e ∈ S} :=
      { toFun := fun ib => ⟨mkSlotN ib, Finset.mem_image.mpr ⟨ib, Finset.mem_univ _, rfl⟩⟩
        invFun := fun e => (Finset.mem_image.mp e.2).choose
        left_inv := fun ib => hmkN_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨ib, Finset.mem_univ _, rfl⟩)).choose_spec.2
        right_inv := fun e => Subtype.ext (Finset.mem_image.mp e.2).choose_spec.2 }
    have hD_ge : ∀ lr : {e : Slot .undirLoopless N // e ∈ edgeSet (bipCollapseG r)} → Fin 2,
        ((Finset.univ.image fun i : Fin k => fun b : Fin r => lr ⟨(eS (i, b)).1, hS_sub (eS (i, b)).2⟩).card : ℝ) ≤
          (Dnum (relabelGraph (bipCollapseG r) lr) : ℝ) := by
      intro lr
      exact_mod_cast (by
        let row : Fin k → Fin r → Fin 2 := fun i b => lr ⟨(eS (i, b)).1, hS_sub (eS (i, b)).2⟩
        let R := Finset.univ.image row
        let pick : {x : Fin r → Fin 2 // x ∈ R} → Fin N := fun x =>
          ⟨((Finset.mem_image.mp x.2).choose).val, by unfold N bipVertCount; omega⟩
        have hpick_row : ∀ x : {x : Fin r → Fin 2 // x ∈ R},
            row ((Finset.mem_image.mp x.2).choose) = x.1 := fun x =>
          (Finset.mem_image.mp x.2).choose_spec.2
        have hpick_inj : Function.Injective pick := by
          intro x y h
          apply Subtype.ext
          have hi : (Finset.mem_image.mp x.2).choose = (Finset.mem_image.mp y.2).choose :=
            Fin.ext (by have := congrArg Fin.val h; simpa [pick] using this)
          rw [← hpick_row x, ← hpick_row y, hi]
        let U : Finset (Fin N) := Finset.univ.image pick
        have hcl : (distGraph (relabelGraph (bipCollapseG r) lr)).IsClique (U : Set (Fin N)) := by
          intro u hu v hv huv
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, U] at hu hv
          rcases hu with ⟨x, rfl⟩
          rcases hv with ⟨y, rfl⟩
          have hxy : x.1 ≠ y.1 := fun h => huv (congrArg pick (Subtype.ext h))
          have hrow_ne : row (Finset.mem_image.mp x.2).choose ≠ row (Finset.mem_image.mp y.2).choose := by
            rwa [hpick_row x, hpick_row y]
          have hex_b : ∃ b : Fin r, row (Finset.mem_image.mp x.2).choose b ≠
              row (Finset.mem_image.mp y.2).choose b := by
            by_contra hall; push Not at hall; exact hrow_ne (funext hall)
          rcases hex_b with ⟨b, hb⟩
          let i1 := (Finset.mem_image.mp x.2).choose
          let i2 := (Finset.mem_image.mp y.2).choose
          let kb : Fin N := ⟨k + b.val, by unfold N bipVertCount; omega⟩
          have h1k : ¬ (s(pick x, kb)).IsDiag := by
            rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [pick, kb] at this; omega
          have h2k : ¬ (s(pick y, kb)).IsDiag := by
            rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [pick, kb] at this; omega
          have he1 : (⟨s(pick x, kb), h1k⟩ : Slot .undirLoopless N) = (eS (i1, b)).1 := by
            apply Subtype.ext; rfl
          have he2 : (⟨s(pick y, kb), h2k⟩ : Slot .undirLoopless N) = (eS (i2, b)).1 := by
            apply Subtype.ext; rfl
          refine ⟨huv, kb, h1k, h2k, row i1 b, row i2 b, ?_, ?_, hb⟩
          · rw [he1]; simp only [relabelGraph, dite_eq_left (hS_sub (eS (i1, b)).2)]; rfl
          · rw [he2]; simp only [relabelGraph, dite_eq_left (hS_sub (eS (i2, b)).2)]; rfl
        calc R.card = Fintype.card {x : Fin r → Fin 2 // x ∈ R} := (Fintype.card_coe R).symm
          _ = U.card := by rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
          _ ≤ Dnum (relabelGraph (bipCollapseG r) lr) := hcl.card_le_cliqueNum :
        (Finset.univ.image fun i : Fin k => fun b : Fin r => lr ⟨(eS (i, b)).1, hS_sub (eS (i, b)).2⟩).card ≤
          Dnum (relabelGraph (bipCollapseG r) lr))
    have hmarg := expectedD_ge_marginal (bipCollapseG r)
      (Finset.card_pos.mp (by rw [hE]; dsimp only [k] at hkr_pos; omega)) S hS_sub
      (fun lrS => ((Finset.univ.image fun i : Fin k => fun b : Fin r => lrS (eS (i, b))).card : ℝ)) hD_ge
    refine le_trans ?_ hmarg
    let eMat : (Fin k → Fin r → Fin 2) ≃ ({e : Slot .undirLoopless N // e ∈ S} → Fin 2) :=
      (Equiv.curry (Fin k) (Fin r) (Fin 2)).symm.trans (Equiv.arrowCongr eS (Equiv.refl (Fin 2)))
    rw [← Equiv.sum_comp eMat, ← expected_distinct_rows_eq r (1 / 2 : ℝ)]
    refine le_of_eq (Finset.sum_congr rfl fun M _ => ?_)
    have hfun : (fun i b => eMat M (eS (i, b))) = M := by funext i b; simp [eMat]
    rw [hfun]
    congr 1
    rw [← Equiv.prod_comp eS, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun b _ => ?_
    have hev : eMat M (eS (i, b)) = M i b := by simp [eMat]
    rw [hev]
    rcases fin2_eq_zero_or_one (M i b) with h | h
    · rw [h, ite_eq_right (by decide), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact hp0.symm
    · rw [h, ite_eq_left rfl]; exact hp1.symm
  · -- Upper bound: expectedD (dupVertex (bipCollapseG r) (bipHub r)) ≤ expectedDA r (1/3) + max r 4
    let G' := dupVertex (bipCollapseG r) (bipHub r)
    let mkSlotN1 : Fin k × Fin r → Slot .undirLoopless (N + 1) := fun ib => castSlot (mkSlotN ib)
    have hmkN1_inj : Function.Injective mkSlotN1 := castSlot_injective.comp hmkN_inj
    have hmkN1_mem : ∀ ib : Fin k × Fin r, mkSlotN1 ib ∈ edgeSet G' := fun ib => by
      rw [mem_edgeSet]; dsimp [G', mkSlotN1]; rw [dupVertex_castSlot]; exact mem_edgeSet.mp (hmkN_mem ib)
    let S := Finset.univ.image mkSlotN1
    have hS_sub : S ⊆ edgeSet G' := by
      intro e he; rcases Finset.mem_image.mp he with ⟨ib, _, rfl⟩; exact hmkN1_mem ib
    let eS : Fin k × Fin r ≃ {e : Slot .undirLoopless (N + 1) // e ∈ S} :=
      { toFun := fun ib => ⟨mkSlotN1 ib, Finset.mem_image.mpr ⟨ib, Finset.mem_univ _, rfl⟩⟩
        invFun := fun e => (Finset.mem_image.mp e.2).choose
        left_inv := fun ib => hmkN1_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨ib, Finset.mem_univ _, rfl⟩)).choose_spec.2
        right_inv := fun e => Subtype.ext (Finset.mem_image.mp e.2).choose_spec.2 }
    -- Classify every edge of G' into the 4 bipartite-star edge classes
    have hedge_G' : ∀ u w : Fin (N + 1), (huw : ¬ (s(u, w)).IsDiag) →
        (⟨s(u, w), huw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' →
        (u.val < k ∧ k ≤ w.val ∧ w.val < k + r) ∨
        (k ≤ u.val ∧ u.val < k + r ∧ w.val < k) ∨
        ((u.val = k + r ∨ u.val = N) ∧ k + r + 1 ≤ w.val ∧ w.val < N) ∨
        (k + r + 1 ≤ u.val ∧ u.val < N ∧ (w.val = k + r ∨ w.val = N)) := by
      intro u w huw hm
      rw [mem_edgeSet] at hm
      change (if hd : (s(u, w).map (collapseVert (bipHub r))).IsDiag then none
        else bipCollapseG r ⟨s(u, w).map (collapseVert (bipHub r)), hd⟩).isSome = true at hm
      by_cases hd : (s(u, w).map (collapseVert (bipHub r))).IsDiag
      · rw [dite_eq_left hd] at hm; simp at hm
      · rw [dite_eq_right hd] at hm
        have hmap : s(u, w).map (collapseVert (bipHub r)) =
            s(collapseVert (bipHub r) u, collapseVert (bipHub r) w) := Sym2.map_mk _ _ _
        have hval : (bipCollapseG r ⟨s(collapseVert (bipHub r) u, collapseVert (bipHub r) w),
            by rw [← hmap]; exact hd⟩).isSome = true := by
          convert hm using 3; exact Subtype.ext hmap.symm
        let u' := collapseVert (bipHub r) u
        let w' := collapseVert (bipHub r) w
        have hu'_v : u'.val = if u.val < N then u.val else k + r := by
          dsimp [u', collapseVert, bipHub, k]; split_ifs <;> rfl
        have hw'_v : w'.val = if w.val < N then w.val else k + r := by
          dsimp [w', collapseVert, bipHub, k]; split_ifs <;> rfl
        change (if isBipEdge0 r u' w' then some (0 : Fin 2)
          else if isBipEdge1 r u' w' then some 1 else none).isSome = true at hval
        have hor : isBipEdge0 r u' w' = true ∨ isBipEdge1 r u' w' = true := by
          by_cases h0' : isBipEdge0 r u' w' = true
          · exact Or.inl h0'
          · by_cases h1' : isBipEdge1 r u' w' = true
            · exact Or.inr h1'
            · simp [h0', h1'] at hval
        have huN : u.val ≤ N := Nat.lt_succ_iff.mp u.isLt
        have hwN : w.val ≤ N := Nat.lt_succ_iff.mp w.isLt
        rcases hor with h0' | h1'
        · unfold isBipEdge0 at h0'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0'
          rcases h0' with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
          · right; right; left; split_ifs at hu'_v hw'_v <;> omega
          · right; right; right; split_ifs at hu'_v hw'_v <;> omega
        · unfold isBipEdge1 at h1'
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1'
          rcases h1' with ⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩
          · left; split_ifs at hu'_v hw'_v <;> omega
          · right; left; split_ifs at hu'_v hw'_v <;> omega
    have hD_le : ∀ lr : {e : Slot .undirLoopless (N + 1) // e ∈ edgeSet G'} → Fin 2,
        (Dnum (relabelGraph G' lr) : ℝ) ≤
          ((Finset.univ.image fun i : Fin k => fun b : Fin r => lr ⟨(eS (i, b)).1, hS_sub (eS (i, b)).2⟩).card : ℝ) +
          (max r 4 : ℝ) := by
      intro lr
      have hnat : Dnum (relabelGraph G' lr) ≤
          (Finset.univ.image fun i : Fin k => fun b : Fin r => lr ⟨(eS (i, b)).1, hS_sub (eS (i, b)).2⟩).card +
          max r 4 := by
        let row : Fin k → Fin r → Fin 2 := fun i b => lr ⟨(eS (i, b)).1, hS_sub (eS (i, b)).2⟩
        obtain ⟨U, hU⟩ := (distGraph (relabelGraph G' lr)).exists_isNClique_cliqueNum
        rw [Dnum, ← hU.card_eq]
        have hdist_cls : ∀ u v : Fin (N + 1), Distinguishable (relabelGraph G' lr) u v →
            (u.val < k ∧ v.val < k) ∨
            (k ≤ u.val ∧ u.val < k + r ∧ k ≤ v.val ∧ v.val < k + r) ∨
            ((u.val = k + r ∨ u.val = N) ∧ (v.val = k + r ∨ v.val = N)) ∨
            (k + r + 1 ≤ u.val ∧ u.val < N ∧ k + r + 1 ≤ v.val ∧ v.val < N) := by
          intro u v hdist
          rcases hdist.2 with ⟨w, huw, hvw, a, b, ha, hb, _⟩
          have hmu : (⟨s(u, w), huw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' := by
            by_contra hnm; rw [relabelGraph, dite_eq_right hnm] at ha; cases ha
          have hmv : (⟨s(v, w), hvw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' := by
            by_contra hnm; rw [relabelGraph, dite_eq_right hnm] at hb; cases hb
          have hcu := hedge_G' u w huw hmu
          have hcv := hedge_G' v w hvw hmv
          omega
        by_cases hU1 : U.card ≤ 1
        · omega
        · obtain ⟨u0, hu0, v0, hv0, huv0⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
          rcases hdist_cls u0 v0 (hU.isClique hu0 hv0 huv0) with ⟨huA, _⟩ | ⟨huB1, huB2, _, _⟩ | ⟨huH, _⟩ | ⟨huL1, huL2, _, _⟩
          · -- All of U lies in A = [0, k) -> row map is injective on U!
            have hallA : ∀ x ∈ U, x.val < k := by
              intro x hx
              by_cases hxu : x = u0
              · subst hxu; exact huA
              · rcases hdist_cls x u0 (hU.isClique hx hu0 hxu) with ⟨hxA, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, h2⟩ | ⟨_, _, h2, _⟩
                · exact hxA
                · omega
                · unfold N bipVertCount at h2; omega
                · omega
            let f : {x : Fin (N + 1) // x ∈ U} → Fin r → Fin 2 := fun x => row ⟨x.1.val, hallA x.1 x.2⟩
            have hf_inj : Function.Injective f := by
              intro ⟨x, hx⟩ ⟨y, hy⟩ hfeq
              apply Subtype.ext
              by_contra hxy
              rcases (hU.isClique hx hy hxy).2 with ⟨w, hxw, hyw, a, b, ha, hb, hab⟩
              have hmx : (⟨s(x, w), hxw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' := by
                by_contra hnm; rw [relabelGraph, dite_eq_right hnm] at ha; cases ha
              have hmy : (⟨s(y, w), hyw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' := by
                by_contra hnm; rw [relabelGraph, dite_eq_right hnm] at hb; cases hb
              have hcx := hedge_G' x w hxw hmx
              have hxA := hallA x hx
              have hwB : k ≤ w.val ∧ w.val < k + r := by
                have hN : k + r < N := by dsimp only [N, k]; unfold bipVertCount; omega
                omega
              let b0 : Fin r := ⟨w.val - k, by omega⟩
              have he1 : (eS (⟨x.val, hxA⟩, b0)).1 = ⟨s(x, w), hxw⟩ := by
                apply Subtype.ext
                simp only [eS, mkSlotN1, mkSlotN, castSlot, Sym2.map_mk, Equiv.coe_fn_mk]
                rw [Sym2.eq_iff]; left
                exact ⟨Fin.ext rfl, Fin.ext (by dsimp [b0]; omega)⟩
              have he2 : (eS (⟨y.val, hallA y hy⟩, b0)).1 = ⟨s(y, w), hyw⟩ := by
                apply Subtype.ext
                simp only [eS, mkSlotN1, mkSlotN, castSlot, Sym2.map_mk, Equiv.coe_fn_mk]
                rw [Sym2.eq_iff]; left
                exact ⟨Fin.ext rfl, Fin.ext (by dsimp [b0]; omega)⟩
              have hfb := congrFun hfeq b0
              rw [relabelGraph, dite_eq_left hmx] at ha
              rw [relabelGraph, dite_eq_left hmy] at hb
              have ha1 := Option.some.inj ha
              have hb1 := Option.some.inj hb
              have hsub1 : (⟨(eS (⟨x.val, hxA⟩, b0)).1, hS_sub (eS (⟨x.val, hxA⟩, b0)).2⟩ :
                  {e : Slot .undirLoopless (N + 1) // e ∈ edgeSet G'}) = ⟨⟨s(x, w), hxw⟩, hmx⟩ :=
                Subtype.ext he1
              have hsub2 : (⟨(eS (⟨y.val, hallA y hy⟩, b0)).1, hS_sub (eS (⟨y.val, hallA y hy⟩, b0)).2⟩ :
                  {e : Slot .undirLoopless (N + 1) // e ∈ edgeSet G'}) = ⟨⟨s(y, w), hyw⟩, hmy⟩ :=
                Subtype.ext he2
              have ha' : a = row ⟨x.val, hxA⟩ b0 := by dsimp only [row]; rw [hsub1]; exact ha1.symm
              have hb' : b = row ⟨y.val, hallA y hy⟩ b0 := by dsimp only [row]; rw [hsub2]; exact hb1.symm
              exact hab (ha'.trans (hfb.trans hb'.symm))
            have hsub : (Finset.univ.image f) ⊆ Finset.univ.image row := by
              intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
              exact Finset.mem_image.mpr ⟨⟨x.1.val, hallA x.1 x.2⟩, Finset.mem_univ _, rfl⟩
            have hle : U.card ≤ (Finset.univ.image row).card := by
              calc U.card = Fintype.card {x : Fin (N + 1) // x ∈ U} := (Fintype.card_coe U).symm
                _ = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
                _ ≤ (Finset.univ.image row).card := Finset.card_le_card hsub
            exact le_trans hle (Nat.le_add_right _ _)
          · -- All of U lies in B = [k, k + r) -> U.card ≤ r ≤ max r 4
            have hallB : ∀ x ∈ U, k ≤ x.val ∧ x.val < k + r := by
              intro x hx
              by_cases hxu : x = u0
              · subst hxu; exact ⟨huB1, huB2⟩
              · rcases hdist_cls x u0 (hU.isClique hx hu0 hxu) with ⟨_, h2⟩ | ⟨hx1, hx2, _, _⟩ | ⟨_, h2⟩ | ⟨_, _, h2, _⟩
                · omega
                · exact ⟨hx1, hx2⟩
                · dsimp only [N, k] at *; unfold bipVertCount at *; omega
                · omega
            let f : {x : Fin (N + 1) // x ∈ U} → Fin r := fun x => ⟨x.1.val - k, by have := hallB x.1 x.2; omega⟩
            have hf_inj : Function.Injective f := fun ⟨x, hx⟩ ⟨y, hy⟩ h => by
              have hxB := hallB x hx; have hyB := hallB y hy
              have hval : x.val - k = y.val - k := congrArg Fin.val h
              exact Subtype.ext (Fin.ext (show x.val = y.val by omega))
            have hle : U.card ≤ r := by simpa using Fintype.card_le_of_injective f hf_inj
            have hmax : r ≤ max r 4 := le_max_left r 4
            omega
          · -- All of U lies in {hub, hub'} -> U.card ≤ 2 ≤ max r 4
            have hsub : U ⊆ {⟨k + r, by dsimp only [N, k]; unfold bipVertCount; omega⟩, Fin.last N} := by
              intro x hx
              by_cases hxu : x = u0
              · subst hxu; rcases huH with h | h <;> simp [Fin.ext_iff, h]
              · rcases hdist_cls x u0 (hU.isClique hx hu0 hxu) with ⟨_, h2⟩ | ⟨_, _, _, h2⟩ | ⟨hxH, _⟩ | ⟨_, _, _, h2⟩
                · dsimp only [N, k] at *; unfold bipVertCount at *; omega
                · dsimp only [N, k] at *; unfold bipVertCount at *; omega
                · rcases hxH with h | h <;> simp [Fin.ext_iff, h]
                · dsimp only [N, k] at *; unfold bipVertCount at *; omega
            have hle2 : U.card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
            have hmax : 4 ≤ max r 4 := le_max_right r 4
            omega
          · -- All of U lies in star leaves L = [k + r + 1, N) -> pigeonhole into Fin 2 × Fin 2 gives U.card ≤ 4!
            have hallL : ∀ x ∈ U, k + r + 1 ≤ x.val ∧ x.val < N := by
              intro x hx
              by_cases hxu : x = u0
              · subst hxu; exact ⟨huL1, huL2⟩
              · rcases hdist_cls x u0 (hU.isClique hx hu0 hxu) with ⟨_, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, h2⟩ | ⟨hx1, hx2, _, _⟩
                · omega
                · omega
                · omega
                · exact ⟨hx1, hx2⟩
            have hmemH : ∀ (x : Fin (N + 1)) (hx : k + r + 1 ≤ x.val ∧ x.val < N),
                (⟨s(x, (bipHub r).castSucc), by rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [bipHub] at this; dsimp only [k] at hx; omega⟩ :
                  Slot .undirLoopless (N + 1)) ∈ edgeSet G' := by
              intro x hx
              rw [mem_edgeSet]
              let xN : Fin N := ⟨x.val, hx.2⟩
              have hcast : castSlot (m := .undirLoopless) ⟨s(xN, bipHub r), by
                  rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [xN, bipHub] at this; dsimp only [k] at hx; omega⟩ =
                  ⟨s(x, (bipHub r).castSucc), by rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [bipHub] at this; dsimp only [k] at hx; omega⟩ := by
                apply Subtype.ext; simp [castSlot, Sym2.map_mk, xN]
              rw [← hcast]
              dsimp only [G']
              rw [dupVertex_castSlot]
              change (if isBipEdge0 r xN (bipHub r) then some (0 : Fin 2)
                else if isBipEdge1 r xN (bipHub r) then some 1 else none).isSome = true
              have h0' : isBipEdge0 r xN (bipHub r) = true := by
                simp only [isBipEdge0, xN, bipHub, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                right; exact ⟨trivial, hx.1⟩
              simp [h0']
            have hmemH' : ∀ (x : Fin (N + 1)) (hx : k + r + 1 ≤ x.val ∧ x.val < N),
                (⟨s(x, Fin.last N), by rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp at this; omega⟩ :
                  Slot .undirLoopless (N + 1)) ∈ edgeSet G' := by
              intro x hx
              rw [mem_edgeSet]
              let xN : Fin N := ⟨x.val, hx.2⟩
              have hmap : s(x, Fin.last N).map (collapseVert (bipHub r)) = s(xN, bipHub r) := by
                rw [Sym2.map_mk, collapseVert_last]
                have hxcast : x = xN.castSucc := Fin.ext rfl
                rw [hxcast, collapseVert_castSucc]
              change (if hd : (s(x, Fin.last N).map (collapseVert (bipHub r))).IsDiag then none
                else bipCollapseG r ⟨s(x, Fin.last N).map (collapseVert (bipHub r)), hd⟩).isSome = true
              have hnd : ¬ (s(x, Fin.last N).map (collapseVert (bipHub r))).IsDiag := by
                rw [hmap, Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; simp [xN, bipHub] at this; dsimp only [k] at hx; omega
              rw [dite_eq_right hnd]
              have hsub : (⟨s(x, Fin.last N).map (collapseVert (bipHub r)), hnd⟩ : Slot .undirLoopless N) =
                  ⟨s(xN, bipHub r), by rw [← hmap]; exact hnd⟩ := Subtype.ext hmap
              rw [hsub]
              change (if isBipEdge0 r xN (bipHub r) then some (0 : Fin 2)
                else if isBipEdge1 r xN (bipHub r) then some 1 else none).isSome = true
              have h0' : isBipEdge0 r xN (bipHub r) = true := by
                simp only [isBipEdge0, xN, bipHub, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                right; exact ⟨trivial, hx.1⟩
              simp [h0']
            let sig : {x : Fin (N + 1) // x ∈ U} → Fin 2 × Fin 2 := fun x =>
              (lr ⟨_, hmemH x.1 (hallL x.1 x.2)⟩, lr ⟨_, hmemH' x.1 (hallL x.1 x.2)⟩)
            have hsig_inj : Function.Injective sig := by
              intro ⟨x, hx⟩ ⟨y, hy⟩ hsig
              apply Subtype.ext
              by_contra hxy
              rcases (hU.isClique hx hy hxy).2 with ⟨w, hxw, hyw, a, b, ha, hb, hab⟩
              have hmx : (⟨s(x, w), hxw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' := by
                by_contra hnm; rw [relabelGraph, dite_eq_right hnm] at ha; cases ha
              have hcx := hedge_G' x w hxw hmx
              have hxL := hallL x hx
              have hwH : w = (bipHub r).castSucc ∨ w = Fin.last N := by
                have hwv : w.val = k + r ∨ w.val = N := by omega
                rcases hwv with h | h
                · exact Or.inl (Fin.ext (by simp [bipHub, k, h]))
                · exact Or.inr (Fin.ext (by simp [h]))
              rcases hwH with rfl | rfl
              · have hmx' : (⟨s(x, (bipHub r).castSucc), hxw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' :=
                  hmemH x hxL
                have hmy' : (⟨s(y, (bipHub r).castSucc), hyw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' :=
                  hmemH y (hallL y hy)
                rw [relabelGraph, dite_eq_left hmx'] at ha
                rw [relabelGraph, dite_eq_left hmy'] at hb
                have ha' := Option.some.inj ha
                have hb' := Option.some.inj hb
                have heq : lr ⟨⟨s(x, (bipHub r).castSucc), hxw⟩, hmx'⟩ =
                    lr ⟨⟨s(y, (bipHub r).castSucc), hyw⟩, hmy'⟩ := congrArg Prod.fst hsig
                exact hab (ha'.symm.trans (heq.trans hb'))
              · have hmx' : (⟨s(x, Fin.last N), hxw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' :=
                  hmemH' x hxL
                have hmy' : (⟨s(y, Fin.last N), hyw⟩ : Slot .undirLoopless (N + 1)) ∈ edgeSet G' :=
                  hmemH' y (hallL y hy)
                rw [relabelGraph, dite_eq_left hmx'] at ha
                rw [relabelGraph, dite_eq_left hmy'] at hb
                have ha' := Option.some.inj ha
                have hb' := Option.some.inj hb
                have heq : lr ⟨⟨s(x, Fin.last N), hxw⟩, hmx'⟩ =
                    lr ⟨⟨s(y, Fin.last N), hyw⟩, hmy'⟩ := congrArg Prod.snd hsig
                exact hab (ha'.symm.trans (heq.trans hb'))
            have hcard4 : U.card ≤ 4 := by simpa using Fintype.card_le_of_injective sig hsig_inj
            have hmax : 4 ≤ max r 4 := le_max_right r 4
            omega
      have hcast : (Dnum (relabelGraph G' lr) : ℝ) ≤
          (((Finset.univ.image fun i : Fin k => fun b : Fin r =>
              lr ⟨(eS (i, b)).1, hS_sub (eS (i, b)).2⟩).card + max r 4 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hmarg := expectedD_le_marginal G'
      (Finset.card_pos.mp (by rw [hdE]; dsimp only [k] at hkr_pos; omega)) S hS_sub
      (fun lrS => ((Finset.univ.image fun i : Fin k => fun b : Fin r => lrS (eS (i, b))).card : ℝ) +
        (max r 4 : ℝ)) hD_le
    refine le_trans hmarg ?_
    let eMat : (Fin k → Fin r → Fin 2) ≃ ({e : Slot .undirLoopless (N + 1) // e ∈ S} → Fin 2) :=
      (Equiv.curry (Fin k) (Fin r) (Fin 2)).symm.trans (Equiv.arrowCongr eS (Equiv.refl (Fin 2)))
    rw [← Equiv.sum_comp eMat]
    have hsum_prob : ∑ M : Fin k → Fin r → Fin 2,
        ∏ e : {e : Slot .undirLoopless (N + 1) // e ∈ S}, empDist G' (eMat M e) = 1 := by
      have hps := Fintype.prod_sum (fun (_e : {e : Slot .undirLoopless (N + 1) // e ∈ S}) (a : Fin 2) => empDist G' a)
      rw [Equiv.sum_comp eMat (fun f => ∏ e, empDist G' (f e)), ← hps]
      have h1 : ∀ _e : {e : Slot .undirLoopless (N + 1) // e ∈ S}, ∑ a : Fin 2, empDist G' a = 1 :=
        fun _ => sum_empDist G' (Finset.card_pos.mp (by rw [hdE]; dsimp only [k] at hkr_pos; omega))
      exact Finset.prod_eq_one fun e _ => h1 e
    have hsplit :
        (∑ M : Fin k → Fin r → Fin 2,
          (∏ e : {e : Slot .undirLoopless (N + 1) // e ∈ S}, empDist G' (eMat M e)) *
            (((Finset.univ.image fun i : Fin k => fun b : Fin r => eMat M (eS (i, b))).card : ℝ) +
              (max r 4 : ℝ))) =
        (∑ M : Fin k → Fin r → Fin 2,
          (∏ e : {e : Slot .undirLoopless (N + 1) // e ∈ S}, empDist G' (eMat M e)) *
            ((Finset.univ.image M).card : ℝ)) + (max r 4 : ℝ) := by
      have hfun : ∀ M, (fun i b => eMat M (eS (i, b))) = M := fun M => by funext i b; simp [eMat]
      simp_rw [hfun, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_prob, one_mul]
    rw [hsplit, ← expected_distinct_rows_eq r (1 / 3 : ℝ)]
    refine le_of_eq (congrArg (· + (max r 4 : ℝ)) (Finset.sum_congr rfl fun M _ => ?_))
    congr 1
    rw [← Equiv.prod_comp eS, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun b _ => ?_
    have hev : eMat M (eS (i, b)) = M i b := by simp [eMat]
    rw [hev]
    rcases fin2_eq_zero_or_one (M i b) with h | h
    · rw [h, ite_eq_right (by decide), show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]; exact hdp0
    · rw [h, ite_eq_left rfl]; exact hdp1

/-- **Theorem 1(c) (Quantitative Bounds):**
For every `r ≥ 1`, `(1 - e^{-1}) 2^r ≤ ⟨D(G_{2^r, r})⟩` and
`⟨D(D_h(G_{2^r, r}))⟩ ≤ 2 · 2^r e^{-r/72} + max(r, 4)`. -/
theorem theorem1c_bipartite_collapse (r : ℕ) (hr : 1 ≤ r) :
    (1 - Real.exp (-1)) * (2 : ℝ) ^ r ≤ expectedD (bipCollapseG r) ∧
    expectedD (dupVertex (bipCollapseG r) (bipHub r)) ≤
      2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) + (max r 4 : ℝ) := by
  have hsand := bipCollapseG_expectedDA_sandwich r hr
  exact ⟨le_trans (expectedDA_half_ge r) hsand.1,
         le_trans hsand.2 (add_le_add (expectedDA_third_le r hr) le_rfl)⟩

/-- Helper: `r.choose 2 ≤ 2 ^ r` for all `r : ℕ`, giving `r / 2^r → 0` completely elementarily. -/
private theorem choose_two_le_two_pow (r : ℕ) : r.choose 2 ≤ 2 ^ r := by
  have hsum : ∑ j ∈ Finset.range (r + 1), r.choose j = 2 ^ r := Nat.sum_range_choose r
  by_cases hr2 : r < 2
  · rw [Nat.choose_eq_zero_of_lt hr2]; exact Nat.zero_le _
  · rw [← hsum]
    exact Finset.single_le_sum (f := r.choose) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))

/-- **Theorem 1(c) (Asymptotic Collapse):**
As `r → ∞`, `⟨D(D_h(G_{2^r, r}))⟩ - ⟨D(G_{2^r, r})⟩ → -∞` and
`⟨D(D_h(G_{2^r, r}))⟩ / ⟨D(G_{2^r, r})⟩ → 0`. -/
theorem theorem1c_bipartite_limits :
    Filter.Tendsto (fun r => expectedD (dupVertex (bipCollapseG r) (bipHub r)) -
      expectedD (bipCollapseG r)) Filter.atTop Filter.atBot ∧
    Filter.Tendsto (fun r => expectedD (dupVertex (bipCollapseG r) (bipHub r)) /
      expectedD (bipCollapseG r)) Filter.atTop (nhds 0) := by
  have he1_lt : Real.exp (-1) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [Real.exp_neg, inv_lt_comm₀ hpos (by norm_num)]
    linarith
  have hc_pos : 0 < 1 - Real.exp (-1) := by linarith
  -- Auxiliary limit: exp(-r / 72) → 0
  have hexp_zero : Filter.Tendsto (fun r : ℕ => Real.exp (-(r : ℝ) / 72)) Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun r : ℕ => -(r : ℝ) / 72) Filter.atTop Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro M
      obtain ⟨N, hN⟩ := exists_nat_gt (-(72 * M))
      refine Filter.eventually_atTop.mpr ⟨N, fun r hr => ?_⟩
      have hNr : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    exact Real.tendsto_exp_atBot.comp hbot
  -- Auxiliary limit: (max r 4 : ℝ) / 2^r → 0
  have hpoly_zero : Filter.Tendsto (fun r : ℕ => (max (r : ℝ) 4) / (2 : ℝ) ^ r) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun r : ℕ => (2 : ℝ) / ((r - 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) * ((n : ℝ)⁻¹)) Filter.atTop (nhds (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat
      rw [mul_zero] at h1
      have hshift : Filter.Tendsto (fun r : ℕ => r - 1) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b; exact ⟨b + 1, fun r hr => by omega⟩
      simpa [Function.comp_def, div_eq_mul_inv] using h1.comp hshift
    refine squeeze_zero' ?_ ?_ hinv
    · exact Filter.Eventually.of_forall fun r => div_nonneg (by positivity) (by positivity)
    · refine Filter.eventually_atTop.mpr ⟨4, fun r hr => ?_⟩
      have hmax : max (r : ℝ) 4 = (r : ℝ) := max_eq_left (by exact_mod_cast hr)
      rw [hmax]
      have hch : (r : ℝ) * ((r - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ r := by
        have hc := choose_two_le_two_pow r
        rw [Nat.choose_two_right] at hc
        have heven : 2 ∣ r * (r - 1) := (Nat.even_mul_pred_self r).two_dvd
        have h2 : r * (r - 1) = 2 * (r * (r - 1) / 2) := (Nat.mul_div_cancel' heven).symm
        have hnat : r * (r - 1) ≤ 2 * 2 ^ r := by omega
        exact_mod_cast hnat
      have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
      rw [div_le_div_iff₀ (by positivity) hr1_pos]
      exact hch
  -- Upper bound on ratio → 0
  have hratio_ub : Filter.Tendsto
      (fun r : ℕ => (2 * Real.exp (-(r : ℝ) / 72) + (max (r : ℝ) 4) / (2 : ℝ) ^ r) / (1 - Real.exp (-1)))
      Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto
        (fun r : ℕ => 2 * Real.exp (-(r : ℝ) / 72) + (max (r : ℝ) 4) / (2 : ℝ) ^ r)
        Filter.atTop (nhds (2 * 0 + 0)) :=
      (tendsto_const_nhds.mul hexp_zero).add hpoly_zero
    simpa using hnum.div_const (1 - Real.exp (-1))
  constructor
  · -- Additive difference → -∞
    rw [Filter.tendsto_atBot]
    intro M
    -- Eventually 2 * exp(-r/72) + (max r 4) / 2^r ≤ (1 - exp(-1)) / 2
    have hev : ∀ᶠ r : ℕ in Filter.atTop,
        2 * Real.exp (-(r : ℝ) / 72) + (max (r : ℝ) 4) / (2 : ℝ) ^ r < (1 - Real.exp (-1)) / 2 := by
      have hnum : Filter.Tendsto
          (fun r : ℕ => 2 * Real.exp (-(r : ℝ) / 72) + (max (r : ℝ) 4) / (2 : ℝ) ^ r)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul hexp_zero).add hpoly_zero
      exact hnum.eventually (gt_mem_nhds (by linarith))
    rcases Filter.eventually_atTop.mp hev with ⟨N1, hN1⟩
    obtain ⟨N2, hN2⟩ := exists_nat_gt (-(4 * M))
    refine Filter.eventually_atTop.mpr ⟨max (max N1 N2) 1, fun r hr => ?_⟩
    have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
    have hrN1 : N1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
    have hrN2 : N2 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
    rcases theorem1c_bipartite_collapse r hr1 with ⟨hlb, hub⟩
    have hsmall := hN1 r hrN1
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have h2r_ge : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self)
    have hNr : (N2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrN2
    have hmul : (2 * Real.exp (-(r : ℝ) / 72) + (max (r : ℝ) 4) / (2 : ℝ) ^ r) * (2 : ℝ) ^ r =
        2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) + max (r : ℝ) 4 := by
      field_simp [ne_of_gt h2r_pos]
    have hdiff_le : expectedD (dupVertex (bipCollapseG r) (bipHub r)) - expectedD (bipCollapseG r) ≤
        -((1 - Real.exp (-1)) / 2) * (2 : ℝ) ^ r := by
      have h1 : 2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) + max (r : ℝ) 4 <
          ((1 - Real.exp (-1)) / 2) * (2 : ℝ) ^ r := by
        rw [← hmul]; exact mul_lt_mul_of_pos_right hsmall h2r_pos
      linarith
    have hstep : -((1 - Real.exp (-1)) / 2) * (2 : ℝ) ^ r ≤ -(1 / 4 : ℝ) * (2 : ℝ) ^ r := by
      nlinarith
    linarith
  · -- Multiplicative ratio → 0
    refine squeeze_zero' ?_ ?_ hratio_ub
    · refine Filter.eventually_atTop.mpr ⟨1, fun r hr => ?_⟩
      have h1 : (0 : ℝ) ≤ expectedD (dupVertex (bipCollapseG r) (bipHub r)) := by
        have := one_le_expectedD (by unfold bipVertCount; have := Nat.one_le_two_pow (n := r); omega : 1 ≤ bipVertCount r + 1)
          (dupVertex (bipCollapseG r) (bipHub r))
        linarith
      have h2 : (0 : ℝ) ≤ expectedD (bipCollapseG r) := by
        have := one_le_expectedD (by unfold bipVertCount; have := Nat.one_le_two_pow (n := r); omega : 1 ≤ bipVertCount r) (bipCollapseG r)
        linarith
      exact div_nonneg h1 h2
    · refine Filter.eventually_atTop.mpr ⟨1, fun r hr => ?_⟩
      rcases theorem1c_bipartite_collapse r hr with ⟨hlb, hub⟩
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hden_pos : 0 < (1 - Real.exp (-1)) * (2 : ℝ) ^ r := mul_pos hc_pos h2r_pos
      calc expectedD (dupVertex (bipCollapseG r) (bipHub r)) / expectedD (bipCollapseG r)
          ≤ (2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) + max (r : ℝ) 4) /
              ((1 - Real.exp (-1)) * (2 : ℝ) ^ r) := by
            have hnum_nn : 0 ≤ 2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) + max (r : ℝ) 4 := by
              positivity
            exact div_le_div₀ hnum_nn hub hden_pos hlb
        _ = (2 * Real.exp (-(r : ℝ) / 72) + (max (r : ℝ) 4) / (2 : ℝ) ^ r) / (1 - Real.exp (-1)) := by
            field_simp [ne_of_gt h2r_pos, ne_of_gt hc_pos]

end CrawfordKahrlGedeon
