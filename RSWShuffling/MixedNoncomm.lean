module

public import RSWShuffling.MixedContrast

@[expose] public section

open scoped BigOperators

namespace RSWShuffling

/-!
# Matching Spectrum on `W_n` and Large-Block-Plus-Doubles Noncommutativity (Sections 3.4 and 3.5)

This module proves:
1. Unified placement-column formulas (`colVec`) on `V^-` and their projections onto `W_n`
   for all pairs of blocks of size at most 2 (`colVec_same_double`, `colVec_two_singletons`,
   `colVec_two_doubles_same_rank`, `colVec_double_singleton`, `colVec_two_doubles_opp_rank`).
2. **Proposition 6 (`prop_matching_spectrum_W`)**: on `W_n`, `nu_{(2^k, 1^m)}` has rank one,
   image spanned by `gVec n`, and unique nonzero eigenvalue
   `n! * (n - 2)! / (6 * 4^(k - 1) * (k - 1)! * m!)`.
3. Affine `k`-dependence `T_k|_W = T_0|_W + k * B` for `(L, 2^k, 1^{n - L - 2k})`.
4. Proposition `prop:mixed`(3) (`prop_mixed_part2_eq_two`) and the combined
   **Proposition `prop:mixed` (`prop_mixed_noncomm`)**.
-/

/-! ## Section 1: Placement Columns `colVec` and Unified Rank-One Projections onto `W_n` -/

/-- The `p`-th placement column of `K_elem ℝ L hsum` on `V^eps`. -/
def colVec {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (eps : ℝ) (p : PairIdx n) : PairVec n :=
  fun q => ∑ s : LabeledWord L hsum,
    if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then 1
    else if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then eps
    else 0

lemma pairDot_colVec {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    {eps : ℝ} (heps : eps * eps = 1) (p : PairIdx n) (w : PairVec n) :
    pairDot (colVec L hsum eps p) w =
      evalRep (rhoPair n eps heps) (K_elem_adj ℝ L hsum) w p := by
  rw [evalRep_K_elem_adj_rhoPair]
  unfold pairDot colVec
  have h2 : (∑ q : PairIdx n,
      (∑ s : LabeledWord L hsum,
        if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ)
        else if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then eps else 0) * w q) =
      ∑ s : LabeledWord L hsum, ∑ q : PairIdx n,
        (if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ)
         else if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then eps else 0) * w q := by
    have hmul : ∀ q : PairIdx n,
        (∑ s : LabeledWord L hsum,
          if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ)
          else if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then eps else 0) * w q =
        ∑ s : LabeledWord L hsum,
          (if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ)
           else if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then eps else 0) * w q :=
      fun q => Finset.sum_mul _ _ _
    rw [Finset.sum_congr rfl fun q _ => hmul q, Finset.sum_comm]
  rw [h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hne : s.1 p.1.1 ≠ s.1 p.1.2 := fun h => ne_of_lt p.2 (s.1.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [pairExt_lt eps w hlt]
    let q0 : PairIdx n := ⟨(s.1 p.1.1, s.1 p.1.2), hlt⟩
    rw [Finset.sum_eq_single q0]
    · simp [q0]
    · intro q _ hqne
      have h1' : ¬ (s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2) := by
        rintro ⟨ha, hb⟩; exact hqne (Subtype.ext (Prod.ext ha.symm hb.symm))
      have h2' : ¬ (s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1) := by
        rintro ⟨ha, hb⟩; exact lt_asymm hlt (ha ▸ hb ▸ q.2)
      rw [ite_eq_right h1', ite_eq_right h2', zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ q0) hnot
  · rw [pairExt_gt eps w hgt]
    let q0 : PairIdx n := ⟨(s.1 p.1.2, s.1 p.1.1), hgt⟩
    rw [Finset.sum_eq_single q0]
    · have h1' : ¬ (s.1 p.1.1 = q0.1.1 ∧ s.1 p.1.2 = q0.1.2) := by
        rintro ⟨ha, _⟩; exact hne ha
      rw [ite_eq_right h1', ite_eq_left ⟨rfl, rfl⟩]
    · intro q _ hqne
      have h1' : ¬ (s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2) := by
        rintro ⟨ha, hb⟩; exact lt_asymm hgt (ha ▸ hb ▸ q.2)
      have h2' : ¬ (s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1) := by
        rintro ⟨ha, hb⟩; exact hqne (Subtype.ext (Prod.ext hb.symm ha.symm))
      rw [ite_eq_right h1', ite_eq_right h2', zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ q0) hnot

lemma pairDot_A_op_eq_sum_colVec {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (lam : Nat.Partition n) (u v : PairVec n) :
    (D_factor lam : ℝ) * pairDot u (A_op n eps heps lam v) =
      ∑ p : PairIdx n,
        pairDot (colVec (sortedParts lam) (sortedParts_sum lam) eps p) u *
        pairDot (colVec (sortedParts lam) (sortedParts_sum lam) eps p) v := by
  rw [pairDot_A_op_gram]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← pairDot_colVec _ _ heps p u, ← pairDot_colVec _ _ heps p v]

lemma pairDot_A_op_W_eq_sum_projW_colVec {n : ℕ} (hn : 1 ≤ n)
    (lam : Nat.Partition n) {u v : PairVec n} (hu : isInW u) (hv : isInW v) :
    (D_factor lam : ℝ) * pairDot u (A_op n (-1) (by norm_num) lam v) =
      ∑ p : PairIdx n,
        pairDot (projW n (colVec (sortedParts lam) (sortedParts_sum lam) (-1) p)) u *
        pairDot (projW n (colVec (sortedParts lam) (sortedParts_sum lam) (-1) p)) v := by
  rw [pairDot_A_op_eq_sum_colVec]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pairDot_projW_left hn, pairDot_projW_left hn, projW_eq_self_of_mem_W hu, projW_eq_self_of_mem_W hv]

/-- Helper: `projW n` sends `fun q => (q.1.2.val : ℝ) - (q.1.1.val : ℝ) - 1` to `-gVec n`. -/
lemma projW_gap_eq_neg_gVec {n : ℕ} (hn : 1 ≤ n) :
    projW n (fun q : PairIdx n => (q.1.2.val : ℝ) - (q.1.1.val : ℝ) - 1) = -gVec n := by
  have hsplit : (fun q : PairIdx n => (q.1.2.val : ℝ) - (q.1.1.val : ℝ) - 1) =
      (fun q : PairIdx n => (q.1.2.val : ℝ) - (q.1.1.val : ℝ)) - fVec n := by
    funext q; simp [fVec]
  rw [hsplit, map_sub]
  have hgrad : projW n (fun q : PairIdx n => (q.1.2.val : ℝ) - (q.1.1.val : ℝ)) = 0 := by
    have heq : (fun q : PairIdx n => (q.1.2.val : ℝ) - (q.1.1.val : ℝ)) =
        fun q : PairIdx n => (-(q.1.1.val : ℝ)) - (-(q.1.2.val : ℝ)) := by
      funext q; ring
    rw [heq]
    exact projW_eq_zero_of_gradient hn (fun i : Fin n => -(i.val : ℝ))
  rw [hgrad, zero_sub]
  rfl

/-- Helper: cardinality of `LabeledWord L hsum` is always positive. -/
lemma card_labeledWord_pos {n : ℕ} (L : List ℕ) (hsum : L.sum = n) :
    0 < Fintype.card (LabeledWord L hsum) := by
  have hcard := card_labeledWord_mul_prod_fact L hsum
  by_contra h0; push Not at h0
  rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hcard
  exact Nat.factorial_ne_zero _ hcard.symm

/-- Helper: exact ratio `|GenColoring (Fin (n - k)) cnt'|` when a subset of colors is depleted
by removing complete blocks `R : Finset (Fin L.length)`. -/
lemma card_remove_blocks {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (R : Finset (Fin L.length)) :
    let m := ∑ B ∈ R, L[B.val]
    let cnt' : Fin L.length → ℕ := fun C => if C ∈ R then 0 else L[C.val]
    Fintype.card (GenColoring (Fin (n - m)) cnt') * n.descFactorial m =
      Fintype.card (LabeledWord L hsum) * ∏ B ∈ R, (L[B.val]).factorial := by
  intro m cnt'
  have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by
    simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
  have hm_le : m ≤ n := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun C : Fin L.length => L[C.val]) (Finset.subset_univ R)
    omega
  have hsum_cnt' : (∑ C : Fin L.length, cnt' C) = Fintype.card (Fin (n - m)) := by
    rw [Fintype.card_fin]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun C : Fin L.length => C ∈ R) (fun C => L[C.val])).symm
    have h1 : (Finset.univ.filter (fun C : Fin L.length => C ∈ R)) = R := by ext C; simp
    rw [h1, hsumL] at hsplit
    have h2 : ∑ C : Fin L.length, cnt' C = ∑ C ∈ Finset.univ.filter (fun C => C ∉ R), L[C.val] := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun C => C ∈ R) cnt']
      have ha : ∑ C ∈ Finset.univ.filter (fun C => C ∈ R), cnt' C = 0 :=
        Finset.sum_eq_zero fun C hC => ite_eq_left (Finset.mem_filter.mp hC).2
      have hb : ∑ C ∈ Finset.univ.filter (fun C => C ∉ R), cnt' C =
          ∑ C ∈ Finset.univ.filter (fun C => C ∉ R), L[C.val] :=
        Finset.sum_congr rfl fun C hC => ite_eq_right (Finset.mem_filter.mp hC).2
      rw [ha, zero_add, hb]
    omega
  have hc1 := card_genColoring_mul_prod_fact (Fin (n - m)) cnt' hsum_cnt'
  rw [Fintype.card_fin] at hc1
  have hc2 := card_labeledWord_mul_prod_fact L hsum
  have hprod : (∏ C : Fin L.length, (L[C.val]).factorial) =
      (∏ B ∈ R, (L[B.val]).factorial) * ∏ C : Fin L.length, (cnt' C).factorial := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun C : Fin L.length => C ∈ R)
      (fun C => (L[C.val]).factorial)]
    have h1 : Finset.univ.filter (fun C : Fin L.length => C ∈ R) = R := by ext C; simp
    rw [h1]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun C : Fin L.length => C ∈ R)
      (fun C => (cnt' C).factorial)]
    have ha : ∏ C ∈ Finset.univ.filter (fun C : Fin L.length => C ∈ R), (cnt' C).factorial = 1 :=
      Finset.prod_eq_one fun C hC => by simp [cnt', (Finset.mem_filter.mp hC).2]
    have hb : ∏ C ∈ Finset.univ.filter (fun C : Fin L.length => C ∉ R), (cnt' C).factorial =
        ∏ C ∈ Finset.univ.filter (fun C : Fin L.length => C ∉ R), (L[C.val]).factorial :=
      Finset.prod_congr rfl fun C hC => by simp [cnt', (Finset.mem_filter.mp hC).2]
    rw [ha, one_mul, hb]
  have hpos : 0 < ∏ C : Fin L.length, (cnt' C).factorial :=
    Finset.prod_pos fun C _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hd := Nat.factorial_mul_descFactorial hm_le
  calc
    Fintype.card (GenColoring (Fin (n - m)) cnt') * n.descFactorial m * ∏ C, (cnt' C).factorial
        = (Fintype.card (GenColoring (Fin (n - m)) cnt') * ∏ C, (cnt' C).factorial) * n.descFactorial m := by ring
    _ = (n - m).factorial * n.descFactorial m := by rw [hc1]
    _ = n.factorial := hd
    _ = Fintype.card (LabeledWord L hsum) * ∏ C : Fin L.length, (L[C.val]).factorial := hc2.symm
    _ = Fintype.card (LabeledWord L hsum) * (∏ B ∈ R, (L[B.val]).factorial) * ∏ C, (cnt' C).factorial := by
        rw [hprod]; ring

/-- Helper: counting colorings extending a fixed partial coloring `f` on `S` where `S` exhausts
the exact complete blocks `R` (`used B = L[B]` for `B ∈ R`, `0` otherwise). -/
lemma card_colorings_exact_blocks {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (R : Finset (Fin L.length)) (S : Finset (Fin n)) (f : S → Fin L.length)
    (hused : ∀ C : Fin L.length, (Finset.univ.filter (fun k : S => f k = C)).card = if C ∈ R then L[C.val] else 0) :
    let m := ∑ B ∈ R, L[B.val]
    let cnt' : Fin L.length → ℕ := fun C => if C ∈ R then 0 else L[C.val]
    ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => ∀ k : S, c.1 k.1 = f k)).card =
      Fintype.card (GenColoring (Fin (n - m)) cnt') := by
  intro m cnt'
  have hsumL : (∑ C : Fin L.length, L[C.val]) = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
  have hle : ∀ C : Fin L.length, (Finset.univ.filter (fun k : S => f k = C)).card ≤ L[C.val] := by
    intro C; rw [hused C]; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hScard : S.card = m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset (Fin L.length))) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_coe] at h1
    rw [h1, Finset.sum_congr rfl fun C _ => hused C, ← Finset.sum_filter]
    have h2 : Finset.univ.filter (fun C : Fin L.length => C ∈ R) = R := by ext C; simp
    rw [h2]
  have hcard_f : ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => ∀ k : S, c.1 k.1 = f k)).card =
      Fintype.card { c : BlockColoring (n := n) L // ∀ k : S, c.1 k.1 = f k } := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ => ⟨c, (Finset.mem_filter.mp hc).2⟩
        invFun := fun ⟨c, hc⟩ => ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcard_f]
  have hc1 := card_genColoring_restrict (fun C : Fin L.length => L[C.val]) hsumL S f hle
  rw [Fintype.card_fin, hScard] at hc1
  have hcnt_eq : ∀ C : Fin L.length, L[C.val] - (Finset.univ.filter (fun k : S => f k = C)).card = cnt' C := by
    intro C; rw [hused C]; dsimp only [cnt']; split_ifs <;> simp
  rw [Finset.prod_congr rfl fun C _ => by rw [hcnt_eq C]] at hc1
  have hsum_cnt' : (∑ C : Fin L.length, cnt' C) = Fintype.card (Fin (n - m)) := by
    rw [Fintype.card_fin]
    have hadd : (∑ C : Fin L.length, cnt' C) + S.card = n := by
      have h1 : (∑ C : Fin L.length, (Finset.univ.filter (fun k : S => f k = C)).card) = S.card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset S))
          (t := (Finset.univ : Finset (Fin L.length))) (fun _ _ => Finset.mem_univ _)
        simpa [Fintype.card_coe] using h.symm
      rw [← h1, ← Finset.sum_add_distrib]
      have hall : ∀ C : Fin L.length, cnt' C + (Finset.univ.filter (fun k : S => f k = C)).card = L[C.val] := by
        intro C; rw [← hcnt_eq C]; exact Nat.sub_add_cancel (hle C)
      rw [Finset.sum_congr rfl fun C _ => hall C]
      simpa [Fintype.card_fin] using hsumL
    omega
  have hc2 := card_genColoring_mul_prod_fact (Fin (n - m)) cnt' hsum_cnt'
  rw [Fintype.card_fin] at hc2
  have hpos : 0 < ∏ C : Fin L.length, (cnt' C).factorial :=
    Finset.prod_pos fun C _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_right hpos (hc1.trans hc2.symm)

/-- Helper: color-swap involution on `BlockColoring L` when two distinct blocks have equal size. -/
def swapColorBlock {n : ℕ} (L : List ℕ) (A B : Fin L.length) (heq : L[A.val] = L[B.val]) :
    BlockColoring (n := n) L ≃ BlockColoring (n := n) L where
  toFun := fun c => ⟨fun k => Equiv.swap A B (c.1 k), by
    intro C
    have hbij : (Finset.univ.filter (fun k : Fin n => Equiv.swap A B (c.1 k) = C)).card =
        (Finset.univ.filter (fun k : Fin n => c.1 k = Equiv.swap A B C)).card := by
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Equiv.swap_apply_eq_iff
    rw [hbij, c.2 (Equiv.swap A B C)]
    by_cases hCA : C = A
    · subst hCA; rw [Equiv.swap_apply_left]; exact heq.symm
    · by_cases hCB : C = B
      · subst hCB; rw [Equiv.swap_apply_right]; exact heq
      · rw [Equiv.swap_apply_of_ne_of_ne hCA hCB]⟩
  invFun := fun c => ⟨fun k => Equiv.swap A B (c.1 k), by
    intro C
    have hbij : (Finset.univ.filter (fun k : Fin n => Equiv.swap A B (c.1 k) = C)).card =
        (Finset.univ.filter (fun k : Fin n => c.1 k = Equiv.swap A B C)).card := by
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Equiv.swap_apply_eq_iff
    rw [hbij, c.2 (Equiv.swap A B C)]
    by_cases hCA : C = A
    · subst hCA; rw [Equiv.swap_apply_left]; exact heq.symm
    · by_cases hCB : C = B
      · subst hCB; rw [Equiv.swap_apply_right]; exact heq
      · rw [Equiv.swap_apply_of_ne_of_ne hCA hCB]⟩
  left_inv := fun c => Subtype.ext (funext fun k => Equiv.swap_apply_self A B (c.1 k))
  right_inv := fun c => Subtype.ext (funext fun k => Equiv.swap_apply_self A B (c.1 k))

/-- Express `colVec L hsum (-1) p q` as forward minus backward count on `LabeledWord`. -/
lemma colVec_minus_eq_sub {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (p q : PairIdx n) :
    colVec L hsum (-1) p q =
      (((Finset.univ : Finset (LabeledWord L hsum)).filter
          (fun s => s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2)).card : ℝ) -
      (((Finset.univ : Finset (LabeledWord L hsum)).filter
          (fun s => s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1)).card : ℝ) := by
  unfold colVec
  have hrew : ∀ s : LabeledWord L hsum,
      (if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ)
       else if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then -1 else 0) =
      (if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ) else 0) -
      (if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then (1 : ℝ) else 0) := by
    intro s
    split_ifs with h1 h2 h2'
    · exact absurd (h1.1.symm.trans h2.1) (ne_of_lt q.2)
    · norm_num
    · norm_num
    · norm_num
  rw [Finset.sum_congr rfl fun s _ => hrew s, Finset.sum_sub_distrib,
      Finset.sum_boole, Finset.sum_boole]

/-- Helper: indexing `L` at `blockOf (blockElem b r)` equals `L[b]`. -/
lemma get_blockOf_blockElem {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (b : Fin L.length) (r : ℕ) (hr : r < L[b.val]) :
    L[(blockOf L hsum (blockElem L hsum b r hr)).val] = L[b.val] :=
  congrArg (fun c : Fin L.length => L[c.val]) (blockOf_blockElem L hsum b r hr)

/-- Helper: under `e = labeledWordEquivColoring`, `s (blockElem A r) = k` iff
`c k = A` and `(univ.filter (fun m => m < k ∧ c m = A)).card = r`! -/
private lemma labeledWord_apply_blockElem_iff {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (s : LabeledWord L hsum) (A : Fin L.length) (r : ℕ) (hr : r < L[A.val]) (k : Fin n) :
    s.1 (blockElem L hsum A r hr) = k ↔
      (labeledWordEquivColoring L hsum s).1 k = A ∧
      (Finset.univ.filter (fun m : Fin n => m < k ∧ (labeledWordEquivColoring L hsum s).1 m = A)).card = r := by
  let c := (labeledWordEquivColoring L hsum s).1
  change s.1 (blockElem L hsum A r hr) = k ↔ c k = A ∧ (Finset.univ.filter (fun m : Fin n => m < k ∧ c m = A)).card = r
  constructor
  · intro heq
    have hck : c k = A := by
      dsimp only [c]
      rw [labeledWordEquivColoring_apply]
      have hinv : s.1⁻¹ k = blockElem L hsum A r hr := by
        rw [← heq]; change s.1.symm (s.1 _) = _; exact s.1.symm_apply_apply _
      rw [hinv]; exact blockOf_blockElem L hsum A r hr
    refine ⟨hck, ?_⟩
    rcases labeledWord_inv_eq_blockElem L hsum s k with ⟨hrk, hk_eq⟩
    have hinv : s.1⁻¹ k = blockElem L hsum A r hr := by
      rw [← heq]; change s.1.symm (s.1 _) = _; exact s.1.symm_apply_apply _
    rw [hinv] at hk_eq
    have hcongr : ∀ (b₁ b₂ : Fin L.length) (r₁ : ℕ) (h₁ : r₁ < L[b₁.val]) (h₂ : r₁ < L[b₂.val]),
        b₁ = b₂ → blockElem L hsum b₁ r₁ h₁ = blockElem L hsum b₂ r₁ h₂ := by
      rintro b _ r₁ _ _ rfl; rfl
    have hcard_eq : (Finset.univ.filter (fun m : Fin n => m < k ∧ c m = c k)).card =
        (Finset.univ.filter (fun m : Fin n => m < k ∧ c m = A)).card := by rw [hck]
    have hrk' : (Finset.univ.filter (fun m : Fin n => m < k ∧ c m = c k)).card < L[A.val] := by
      have hlen : L[(c k).val] = L[A.val] := congrArg (fun b : Fin L.length => L[b.val]) hck
      rw [← hlen]; exact hrk
    have hbe : blockElem L hsum A r hr = blockElem L hsum A
        (Finset.univ.filter (fun m : Fin n => m < k ∧ c m = c k)).card hrk' :=
      hk_eq.trans (hcongr _ _ _ hrk hrk' hck)
    have hreq := (blockElem_eq_iff L hsum A hr hrk').mp hbe
    rw [← hcard_eq]; exact hreq.symm
  · rintro ⟨hck, hrank⟩
    rcases labeledWord_inv_eq_blockElem L hsum s k with ⟨hrk, hk_eq⟩
    have hcard_eq : (Finset.univ.filter (fun m : Fin n => m < k ∧ c m = c k)).card = r := by
      rw [hck]; exact hrank
    have hcongr : ∀ (b₁ b₂ : Fin L.length) (r₁ r₂ : ℕ) (h₁ : r₁ < L[b₁.val]) (h₂ : r₂ < L[b₂.val]),
        b₁ = b₂ → r₁ = r₂ → blockElem L hsum b₁ r₁ h₁ = blockElem L hsum b₂ r₂ h₂ := by
      rintro b _ r₁ _ _ _ rfl rfl; rfl
    have hinv : s.1⁻¹ k = blockElem L hsum A r hr :=
      hk_eq.trans (hcongr _ _ _ _ hrk hr hck hcard_eq)
    rw [← hinv]; change s.1 (s.1.symm k) = k; exact s.1.apply_symm_apply k

/-- Case 1 (same double): if `x = A_0, y = A_1` in a block `A` of size `2`,
`colVec L hsum (-1) (x, y) = (2 * |LW| / (n * (n - 1))) • fVec n`. -/
lemma colVec_same_double {n : ℕ} (hn : 2 ≤ n) (L : List ℕ) (hsum : L.sum = n)
    (A : Fin L.length) (hA : L[A.val] = 2) :
    let p : PairIdx n := ⟨(blockElem L hsum A 0 (by omega), blockElem L hsum A 1 (by omega)),
      blockElem_strictMono L hsum A (by omega) (by omega) (by omega)⟩
    colVec L hsum (-1) p =
      (2 * (Fintype.card (LabeledWord L hsum) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) • fVec n := by
  intro p
  funext q
  rw [colVec_minus_eq_sub]
  -- Backward count is `0` since `p.1.1 < p.1.2` in same block `A` forces `s p.1.1 < s p.1.2`.
  have hback : ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun s => s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _; rintro ⟨h1, h2⟩
    have hlt := s.2 p.1.1 p.1.2
      ((blockOf_blockElem L hsum A 0 (by omega)).trans (blockOf_blockElem L hsum A 1 (by omega)).symm) p.2
    rw [h1, h2] at hlt
    exact lt_asymm q.2 hlt
  -- Forward count equals `|{c : BlockColoring | c q.1.1 = A ∧ c q.1.2 = A}|`!
  let e := labeledWordEquivColoring L hsum
  have hfwd : ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun s => s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2)).card =
      ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
        (fun c => c.1 q.1.1 = A ∧ c.1 q.1.2 = A)).card := by
    refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
    · intro s hs
      have h := (Finset.mem_filter.mp hs).2
      have h1 := (labeledWord_apply_blockElem_iff L hsum s A 0 (by omega) q.1.1).mp h.1
      have h2 := (labeledWord_apply_blockElem_iff L hsum s A 1 (by omega) q.1.2).mp h.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h2.1⟩
    · intro s₁ _ s₂ _ h; exact e.injective h
    · intro c hc
      have h := (Finset.mem_filter.mp hc).2
      refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply c⟩
      · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
        refine ⟨h.1, ?_⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _; rintro ⟨hlt, hmA⟩
        have hsub : ({m, q.1.1, q.1.2} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => c.1 k = A) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmA⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
        have h3 : ({m, q.1.1, q.1.2} : Finset (Fin n)).card = 3 := by
          simp [ne_of_lt hlt, ne_of_lt (lt_trans hlt q.2), ne_of_lt q.2]
        have hle := Finset.card_le_card hsub; rw [h3, c.2 A] at hle; dsimp only at hle; omega
      · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
        refine ⟨h.2, ?_⟩
        have heq : Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A) = {q.1.1} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, hmA⟩
            by_contra hne
            have hsub : ({m, q.1.1, q.1.2} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => c.1 k = A) := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmA⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
            have h3 : ({m, q.1.1, q.1.2} : Finset (Fin n)).card = 3 := by
              simp [hne, ne_of_lt hlt, ne_of_lt q.2]
            have hle := Finset.card_le_card hsub; rw [h3, c.2 A] at hle; dsimp only at hle; omega
          · rintro rfl; exact ⟨q.2, h.1⟩
        rw [heq, Finset.card_singleton]
  -- Evaluate forward count via `card_colorings_exact_blocks` + `card_remove_blocks`!
  let S : Finset (Fin n) := {q.1.1, q.1.2}
  let f : S → Fin L.length := fun _ => A
  have hS2 : S.card = 2 := Finset.card_pair (ne_of_lt q.2)
  have hused : ∀ C : Fin L.length,
      (Finset.univ.filter (fun k : S => f k = C)).card = if C ∈ ({A} : Finset (Fin L.length)) then L[C.val] else 0 := by
    intro C; by_cases hCA : C = A
    · subst hCA; simp [f, hS2, hA]
    · simp [f, hCA, Ne.symm hCA]
  have hmatch : ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
      (fun c => c.1 q.1.1 = A ∧ c.1 q.1.2 = A)).card =
      ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => ∀ k : S, c.1 k.1 = f k)).card := by
    congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, f]
    constructor
    · rintro ⟨h1, h2⟩ ⟨k, hk⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    · intro hall
      exact ⟨hall ⟨q.1.1, Finset.mem_insert_self _ _⟩,
             hall ⟨q.1.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
  rw [hback, Nat.cast_zero, sub_zero, hfwd, hmatch, card_colorings_exact_blocks L hsum {A} S f hused]
  have hrem := card_remove_blocks L hsum {A}
  dsimp only at hrem
  simp only [Finset.sum_singleton, Finset.prod_singleton, hA] at hrem
  have hdesc2 : n.descFactorial 2 = n * (n - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]; ring
  rw [hdesc2] at hrem
  have hfact2 : Nat.factorial 2 = 2 := rfl
  rw [hfact2] at hrem
  have hsumA : ∑ B ∈ ({A} : Finset (Fin L.length)), L[B.val] = 2 := by simp [hA]
  rw [hsumA] at hrem
  have hcast : (Fintype.card (GenColoring (Fin (n - 2)) (fun C => if C ∈ ({A} : Finset (Fin L.length)) then 0 else L[C.val])) : ℝ) *
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) =
      2 * (Fintype.card (LabeledWord L hsum) : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hrem
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h; linarith
  have hden : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have h1 : (n : ℝ) ≠ 0 := by positivity
    have h2 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero h1 h2
  simp only [Pi.smul_apply, smul_eq_mul, fVec, mul_one]
  rw [hsumA]
  exact (eq_div_iff hden).mpr hcast

/-- Cases 2 & 3 (two distinct equal-size blocks at the same rank): `colVec L hsum (-1) p = 0`. -/
lemma colVec_equal_size_same_rank {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A B : Fin L.length) (_hAB : A ≠ B) (heq : L[A.val] = L[B.val])
    (r : ℕ) (hrA : r < L[A.val]) (hrB : r < L[B.val])
    (hlt : blockElem L hsum A r hrA < blockElem L hsum B r hrB) :
    colVec L hsum (-1) ⟨(blockElem L hsum A r hrA, blockElem L hsum B r hrB), hlt⟩ = 0 := by
  funext q
  rw [colVec_minus_eq_sub, Pi.zero_apply]
  suffices hcard :
      ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 (blockElem L hsum A r hrA) = q.1.1 ∧ s.1 (blockElem L hsum B r hrB) = q.1.2)).card =
      ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 (blockElem L hsum A r hrA) = q.1.2 ∧ s.1 (blockElem L hsum B r hrB) = q.1.1)).card by
    rw [hcard, sub_self]
  let e := labeledWordEquivColoring L hsum
  let sw := swapColorBlock (n := n) L A B heq
  refine Finset.card_bij (fun s _ => e.symm (sw (e s))) ?_ ?_ ?_
  · intro s hs
    have h := (Finset.mem_filter.mp hs).2
    have h1 := (labeledWord_apply_blockElem_iff L hsum s A r hrA q.1.1).mp h.1
    have h2 := (labeledWord_apply_blockElem_iff L hsum s B r hrB q.1.2).mp h.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
      have hswA : (sw (e s)).1 q.1.2 = A := by dsimp [sw, swapColorBlock]; rw [h2.1, Equiv.swap_apply_right]
      refine ⟨hswA, ?_⟩
      have hfilt : Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ (sw (e s)).1 m = A) =
          Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ (e s).1 m = B) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sw, swapColorBlock, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨hm, hsw⟩; exact ⟨hm, by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hsw; exact hsw⟩
        · rintro ⟨hm, hB⟩; exact ⟨hm, by rw [hB, Equiv.swap_apply_right]⟩
      rw [hfilt, h2.2]
    · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
      have hswB : (sw (e s)).1 q.1.1 = B := by dsimp [sw, swapColorBlock]; rw [h1.1, Equiv.swap_apply_left]
      refine ⟨hswB, ?_⟩
      have hfilt : Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ (sw (e s)).1 m = B) =
          Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ (e s).1 m = A) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sw, swapColorBlock, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨hm, hsw⟩; exact ⟨hm, by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hsw; exact hsw⟩
        · rintro ⟨hm, hA⟩; exact ⟨hm, by rw [hA, Equiv.swap_apply_left]⟩
      rw [hfilt, h1.2]
  · intro s₁ _ s₂ _ h; exact e.injective (sw.injective (e.symm.injective h))
  · intro s hs
    have h := (Finset.mem_filter.mp hs).2
    have h1 := (labeledWord_apply_blockElem_iff L hsum s A r hrA q.1.2).mp h.1
    have h2 := (labeledWord_apply_blockElem_iff L hsum s B r hrB q.1.1).mp h.2
    refine ⟨e.symm (sw (e s)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
      have hswA : (sw (e s)).1 q.1.1 = A := by dsimp [sw, swapColorBlock]; rw [h2.1, Equiv.swap_apply_right]
      refine ⟨hswA, ?_⟩
      have hfilt : Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ (sw (e s)).1 m = A) =
          Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ (e s).1 m = B) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sw, swapColorBlock, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨hm, hsw⟩; exact ⟨hm, by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hsw; exact hsw⟩
        · rintro ⟨hm, hB⟩; exact ⟨hm, by rw [hB, Equiv.swap_apply_right]⟩
      rw [hfilt, h2.2]
    · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
      have hswB : (sw (e s)).1 q.1.2 = B := by dsimp [sw, swapColorBlock]; rw [h1.1, Equiv.swap_apply_left]
      refine ⟨hswB, ?_⟩
      have hfilt : Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ (sw (e s)).1 m = B) =
          Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ (e s).1 m = A) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sw, swapColorBlock, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨hm, hsw⟩; exact ⟨hm, by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hsw; exact hsw⟩
        · rintro ⟨hm, hA⟩; exact ⟨hm, by rw [hA, Equiv.swap_apply_left]⟩
      rw [hfilt, h1.2]
    · rw [e.apply_symm_apply]
      have hinv : sw (sw (e s)) = e s := sw.left_inv (e s)
      rw [hinv, e.symm_apply_apply]

/-- Case 4 (double vs singleton): for `A ≠ B` with `L[A] = 2, L[B] = 1`,
`projW n (colVec L hsum (-1) (A_r, B_0))` equals `(-1)^(r + 1) * (2 * |LW| / (n*(n-1)*(n-2))) • gVec n`
(and the negative if `B_0 < A_r`). -/
lemma projW_colVec_double_singleton {n : ℕ} (hn : 3 ≤ n) (L : List ℕ) (hsum : L.sum = n)
    (A B : Fin L.length) (hAB : A ≠ B) (hA : L[A.val] = 2) (hB : L[B.val] = 1)
    (r : ℕ) (hr : r < 2) (p : PairIdx n)
    (hp : (p.1.1 = blockElem L hsum A r (by omega) ∧ p.1.2 = blockElem L hsum B 0 (by omega)) ∨
          (p.1.1 = blockElem L hsum B 0 (by omega) ∧ p.1.2 = blockElem L hsum A r (by omega))) :
    ∃ sgn : ℝ, sgn * sgn = 1 ∧
      projW n (colVec L hsum (-1) p) =
        (sgn * (2 * (Fintype.card (LabeledWord L hsum) : ℝ) /
          ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) • gVec n := by
  let M3 := Fintype.card (GenColoring (Fin (n - 3))
    (fun C => if C ∈ ({A, B} : Finset (Fin L.length)) then 0 else L[C.val]))
  have hM3_rel : (M3 : ℝ) = 2 * (Fintype.card (LabeledWord L hsum) : ℝ) /
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
    have hrem := card_remove_blocks L hsum {A, B}
    dsimp only at hrem
    rw [Finset.sum_pair hAB, Finset.prod_pair hAB, hA, hB] at hrem
    have h21 : 2 + 1 = 3 := rfl
    rw [h21] at hrem
    have hdesc3 : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
          show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]; ring
    rw [hdesc3] at hrem
    have hf21 : Nat.factorial 2 * Nat.factorial 1 = 2 := rfl
    rw [hf21] at hrem
    have hcast : (M3 : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) =
        2 * (Fintype.card (LabeledWord L hsum) : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hrem
      simp only [Nat.cast_mul, Nat.cast_ofNat] at h; linarith
    have hden : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ≠ 0 := by
      have h1 : (n : ℝ) ≠ 0 := by positivity
      have h2 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    exact (eq_div_iff hden).mpr hcast
  -- Count `|{s | s(A_r) = u ∧ s(B_0) = v}|` for ANY distinct `u ≠ v : Fin n`!
  -- For `r = 0`: the other token `A_1` can go at any `k > u, k ≠ v`, each giving `M3` colorings.
  -- For `r = 1`: the other token `A_0` can go at any `k < u, k ≠ v`, each giving `M3` colorings.
  have hcount : ∀ (u v : Fin n), u ≠ v →
      ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 (blockElem L hsum A r (by omega)) = u ∧ s.1 (blockElem L hsum B 0 (by omega)) = v)).card =
      (if r = 0 then (Finset.univ.filter (fun k : Fin n => u < k ∧ k ≠ v)).card
       else (Finset.univ.filter (fun k : Fin n => k < u ∧ k ≠ v)).card) * M3 := by
    intro u v huv
    let e := labeledWordEquivColoring L hsum
    let K : Finset (Fin n) := if r = 0 then Finset.univ.filter (fun k : Fin n => u < k ∧ k ≠ v)
      else Finset.univ.filter (fun k : Fin n => k < u ∧ k ≠ v)
    -- Fiber over the unique other position `k` of color `A` (`k ≠ u`)!
    have hbij_col : ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 (blockElem L hsum A r (by omega)) = u ∧ s.1 (blockElem L hsum B 0 (by omega)) = v)).card =
        ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
          (fun c => c.1 u = A ∧ c.1 v = B ∧ ∃ k ∈ K, c.1 k = A)).card := by
      refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
      · intro s hs
        have h := (Finset.mem_filter.mp hs).2
        have h1 := (labeledWord_apply_blockElem_iff L hsum s A r (by omega) u).mp h.1
        have h2 := (labeledWord_apply_blockElem_iff L hsum s B 0 (by omega) v).mp h.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h2.1, ?_⟩
        -- Since `L[A] = 2`, there is a unique other `k ≠ u` with `(e s).1 k = A`.
        have hex : ∃ k : Fin n, k ≠ u ∧ (e s).1 k = A := by
          by_contra hno; push Not at hno
          have hsub : Finset.univ.filter (fun k : Fin n => (e s).1 k = A) ⊆ {u} := by
            intro k hk; rw [Finset.mem_singleton]
            by_contra hne; exact hno k hne (Finset.mem_filter.mp hk).2
          have hc := Finset.card_le_card hsub; rw [(e s).2 A, Finset.card_singleton] at hc; dsimp only at hc; omega
        rcases hex with ⟨k, hku, hkA⟩
        have hkv : k ≠ v := fun hkv => hAB (hkA.symm.trans (hkv ▸ h2.1))
        refine ⟨k, ?_, hkA⟩
        by_cases hr0 : r = 0
        · dsimp only [K]; rw [ite_eq_left hr0]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hkv⟩
          rcases lt_or_gt_of_ne hku with hlt | hgt
          · exfalso
            have hm : k ∈ Finset.univ.filter (fun m : Fin n => m < u ∧ (e s).1 m = A) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hkA⟩
            have hc := Finset.card_pos.mpr ⟨k, hm⟩; rw [h1.2, hr0] at hc; omega
          · exact hgt
        · dsimp only [K]; rw [ite_eq_right hr0]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hkv⟩
          have hr1 : r = 1 := by omega
          rcases lt_or_gt_of_ne hku with hlt | hgt
          · exact hlt
          · exfalso
            have heq0 : (Finset.univ.filter (fun m : Fin n => m < u ∧ (e s).1 m = A)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro m _; rintro ⟨hmu, hmA⟩
              have hsub : ({m, u, k} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => (e s).1 z = A) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmA⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkA⟩
              have h3 : ({m, u, k} : Finset (Fin n)).card = 3 := by
                simp [ne_of_lt hmu, ne_of_lt (lt_trans hmu hgt), ne_of_lt hgt]
              have hc := Finset.card_le_card hsub; rw [h3, (e s).2 A] at hc; dsimp only at hc; omega
            rw [h1.2, hr1] at heq0; omega
      · intro s₁ _ s₂ _ h; exact e.injective h
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨hcA, hcB, k, hkK, hkA⟩
        refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply c⟩
        · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
          refine ⟨hcA, ?_⟩
          by_cases hr0 : r = 0
          · dsimp only [K] at hkK; rw [ite_eq_left hr0] at hkK
            have huk : u < k := (Finset.mem_filter.mp hkK).2.1
            rw [hr0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro m _; rintro ⟨hmu, hmA⟩
            have hsub : ({m, u, k} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => c.1 z = A) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmA⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkA⟩
            have h3 : ({m, u, k} : Finset (Fin n)).card = 3 := by
              simp [ne_of_lt hmu, ne_of_lt (lt_trans hmu huk), ne_of_lt huk]
            have hc' := Finset.card_le_card hsub; rw [h3, c.2 A] at hc'; dsimp only at hc'; omega
          · have hr1 : r = 1 := by omega
            dsimp only [K] at hkK; rw [ite_eq_right hr0] at hkK
            have hku : k < u := (Finset.mem_filter.mp hkK).2.1
            have heq : Finset.univ.filter (fun m : Fin n => m < u ∧ c.1 m = A) = {k} := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hmu, hmA⟩; by_contra hmk
                have hsub : ({m, k, u} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => c.1 z = A) := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmA⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkA⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA⟩
                have h3 : ({m, k, u} : Finset (Fin n)).card = 3 := by
                  simp [hmk, ne_of_lt hmu, ne_of_lt hku]
                have hc' := Finset.card_le_card hsub; rw [h3, c.2 A] at hc'; dsimp only at hc'; omega
              · rintro rfl; exact ⟨hku, hkA⟩
            rw [heq, Finset.card_singleton, hr1]
        · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
          refine ⟨hcB, ?_⟩
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro m _; rintro ⟨hmv, hmB⟩
          have hsub : ({m, v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => c.1 z = B) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmB⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcB⟩
          have hc' := Finset.card_le_card hsub; rw [Finset.card_pair (ne_of_lt hmv), c.2 B] at hc'; dsimp only at hc'; omega
    rw [hbij_col]
    -- The sets `{c | c u = A ∧ c v = B ∧ c k = A}` for `k ∈ K` are pairwise disjoint and each has size `M3`!
    have hunion : (Finset.univ : Finset (BlockColoring (n := n) L)).filter
        (fun c => c.1 u = A ∧ c.1 v = B ∧ ∃ k ∈ K, c.1 k = A) =
        K.biUnion (fun k => (Finset.univ : Finset (BlockColoring (n := n) L)).filter
          (fun c => c.1 u = A ∧ c.1 v = B ∧ c.1 k = A)) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]; tauto
    rw [hunion, Finset.card_biUnion]
    · have hterm : ∀ k ∈ K,
          ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
            (fun c => c.1 u = A ∧ c.1 v = B ∧ c.1 k = A)).card = M3 := by
        intro k hk
        have hku : k ≠ u := by
          dsimp only [K] at hk; split_ifs at hk
          · exact ne_of_gt (Finset.mem_filter.mp hk).2.1
          · exact ne_of_lt (Finset.mem_filter.mp hk).2.1
        have hkv : k ≠ v := by
          dsimp only [K] at hk; split_ifs at hk
          · exact (Finset.mem_filter.mp hk).2.2
          · exact (Finset.mem_filter.mp hk).2.2
        let S : Finset (Fin n) := {u, k, v}
        let f : S → Fin L.length := fun m => if m.1 = v then B else A
        have hused : ∀ C : Fin L.length,
            (Finset.univ.filter (fun m : S => f m = C)).card =
              if C ∈ ({A, B} : Finset (Fin L.length)) then L[C.val] else 0 := by
          intro C
          by_cases hCA : C = A
          · subst hCA; rw [ite_eq_left (Finset.mem_insert_self _ _), hA]
            have heq : (Finset.univ.filter (fun m : S => f m = C)).card = ({u, k} : Finset (Fin n)).card := by
              refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
              · intro m hm
                have hfm := (Finset.mem_filter.mp hm).2
                have hmv : m.1 ≠ v := by intro h; dsimp only [f] at hfm; rw [ite_eq_left h] at hfm; exact hAB hfm.symm
                have hmS := m.2; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmS
                rcases hmS with h1 | h2 | h3
                · exact h1 ▸ Finset.mem_insert_self _ _
                · exact h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                · exact absurd h3 hmv
              · intro m₁ _ m₂ _ h; exact Subtype.ext h
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact ⟨⟨z, Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right huv⟩, rfl⟩
                · exact ⟨⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right hkv⟩, rfl⟩
            rw [heq, Finset.card_pair hku.symm]
          · by_cases hCB : C = B
            · subst hCB; rw [ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hB]
              have heq : Finset.univ.filter (fun m : S => f m = C) =
                  {⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩} := by
                ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff, f]
                constructor
                · intro hfm; by_contra hmv; rw [ite_eq_right hmv] at hfm; exact hAB hfm
                · intro hmv; rw [ite_eq_left hmv]
              rw [heq, Finset.card_singleton]
            · rw [ite_eq_right (by simp [hCA, hCB]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro m _; dsimp only [f]; split_ifs
              · exact Ne.symm hCB
              · exact Ne.symm hCA
        have hmatch : ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
            (fun c => c.1 u = A ∧ c.1 v = B ∧ c.1 k = A)).card =
            ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => ∀ m : S, c.1 m.1 = f m)).card := by
          congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, f]
          constructor
          · rintro ⟨h1, h2, h3⟩ ⟨m, hm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · rw [ite_eq_right huv]; exact h1
            · rw [ite_eq_right hkv]; exact h3
            · rw [ite_eq_left rfl]; exact h2
          · intro hall
            exact ⟨(hall ⟨u, Finset.mem_insert_self _ _⟩).trans (ite_eq_right huv),
                   (hall ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩).trans (ite_eq_left rfl),
                   (hall ⟨k, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩).trans (ite_eq_right hkv)⟩
        rw [hmatch, card_colorings_exact_blocks L hsum {A, B} S f hused]
        have hsumAB : ∑ C ∈ ({A, B} : Finset (Fin L.length)), L[C.val] = 3 := by
          rw [Finset.sum_pair hAB, hA, hB]
        rw [hsumAB]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      dsimp only [K]; split_ifs <;> rfl
    · intro k₁ hk₁ k₂ hk₂ hne
      rw [Function.onFun, Finset.disjoint_left]; intro c hc1 hc2
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      have hk1u : k₁ ≠ u := by
        dsimp only [K] at hk₁; split_ifs at hk₁
        · exact ne_of_gt (Finset.mem_filter.mp hk₁).2.1
        · exact ne_of_lt (Finset.mem_filter.mp hk₁).2.1
      have hk2u : k₂ ≠ u := by
        dsimp only [K] at hk₂; split_ifs at hk₂
        · exact ne_of_gt (Finset.mem_filter.mp hk₂).2.1
        · exact ne_of_lt (Finset.mem_filter.mp hk₂).2.1
      have hsub : ({u, k₁, k₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => c.1 z = A) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.2⟩
      have h3 : ({u, k₁, k₂} : Finset (Fin n)).card = 3 := by simp [hk1u.symm, hk2u.symm, hne]
      have hc := Finset.card_le_card hsub; rw [h3, c.2 A] at hc; dsimp only at hc; omega
  -- Evaluate the difference of counts for `q = (i, j)` (`i < j`):
  -- For `r = 0`: `#{k > i, k ≠ j} - #{k > j} = (n - 2 - i) - (n - 1 - j) = j - i - 1`.
  -- For `r = 1`: `#{k < i} - #{k < j, k ≠ i} = i - (j - 1) = -(j - i - 1)`.
  have hgt_card : ∀ (u v : Fin n), u < v →
      (Finset.univ.filter (fun k : Fin n => u < k ∧ k ≠ v)).card = n - 2 - u.val ∧
      (Finset.univ.filter (fun k : Fin n => v < k ∧ k ≠ u)).card = n - 1 - v.val ∧
      (Finset.univ.filter (fun k : Fin n => k < u ∧ k ≠ v)).card = u.val ∧
      (Finset.univ.filter (fun k : Fin n => k < v ∧ k ≠ u)).card = v.val - 1 := by
    intro u v huv
    have h1 : (Finset.univ.filter (fun k : Fin n => u < k)).card = n - 1 - u.val := by
      have hd : Disjoint (insert u (Finset.Iio u)) (Finset.univ.filter (fun k : Fin n => u < k)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        rcases hk1 with rfl | hlt
        · exact lt_irrefl _ hk2
        · exact lt_asymm hlt hk2
      have hu : insert u (Finset.Iio u) ∪ Finset.univ.filter (fun k : Fin n => u < k) = Finset.univ := by
        ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy k u with h | rfl | h
        · left; right; exact h
        · left; left; rfl
        · right; exact h
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem (by simp), Fin.card_Iio, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have h2 : (Finset.univ.filter (fun k : Fin n => v < k)).card = n - 1 - v.val := by
      have hd : Disjoint (insert v (Finset.Iio v)) (Finset.univ.filter (fun k : Fin n => v < k)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        rcases hk1 with rfl | hlt
        · exact lt_irrefl _ hk2
        · exact lt_asymm hlt hk2
      have hu : insert v (Finset.Iio v) ∪ Finset.univ.filter (fun k : Fin n => v < k) = Finset.univ := by
        ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy k v with h | rfl | h
        · left; right; exact h
        · left; left; rfl
        · right; exact h
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem (by simp), Fin.card_Iio, Finset.card_univ, Fintype.card_fin] at hc
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : Finset.univ.filter (fun k : Fin n => u < k ∧ k ≠ v) =
          (Finset.univ.filter (fun k : Fin n => u < k)).erase v := by ext k; simp [and_comm]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩), h1]; omega
    · have heq : Finset.univ.filter (fun k : Fin n => v < k ∧ k ≠ u) =
          Finset.univ.filter (fun k : Fin n => v < k) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro hvk hequ; subst hequ; exact lt_asymm huv hvk
      rw [heq, h2]
    · have heq : Finset.univ.filter (fun k : Fin n => k < u ∧ k ≠ v) = Finset.Iio u := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, and_iff_left_iff_imp]
        intro hku heqv; subst heqv; exact lt_asymm huv hku
      rw [heq, Fin.card_Iio]
    · have heq : Finset.univ.filter (fun k : Fin n => k < v ∧ k ≠ u) = (Finset.Iio v).erase u := by
        ext k; simp [and_comm]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_Iio.mpr huv), Fin.card_Iio]
  -- Finish the two orientations `hp` and two ranks `r = 0, 1`.
  have hcol_form : ∃ sgn : ℝ, sgn * sgn = 1 ∧
      colVec L hsum (-1) p = (sgn * (M3 : ℝ)) • (fun q : PairIdx n => (q.1.2.val : ℝ) - (q.1.1.val : ℝ) - 1) := by
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · refine ⟨if r = 0 then 1 else -1, by split_ifs <;> norm_num, ?_⟩
      funext q
      rw [colVec_minus_eq_sub, hp1, hp2, hcount q.1.1 q.1.2 (ne_of_lt q.2), hcount q.1.2 q.1.1 (ne_of_gt q.2)]
      rcases hgt_card q.1.1 q.1.2 q.2 with ⟨hc1, hc2, hc3, hc4⟩
      have hlt_v : q.1.1.val < q.1.2.val := q.2
      have hjn : q.1.2.val < n := q.1.2.isLt
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hr0 : r = 0
      · rw [ite_eq_left hr0, ite_eq_left hr0, ite_eq_left hr0, hc1, hc2]
        have hdiff : ((n - 2 - q.1.1.val : ℕ) : ℝ) - ((n - 1 - q.1.2.val : ℕ) : ℝ) =
            (q.1.2.val : ℝ) - (q.1.1.val : ℝ) - 1 := by
          have h1 : (n - 2 - q.1.1.val) + (q.1.1.val + 2) = n := by omega
          have h2 : (n - 1 - q.1.2.val) + (q.1.2.val + 1) = n := by omega
          have h1r : ((n - 2 - q.1.1.val : ℕ) : ℝ) + ((q.1.1.val : ℝ) + 2) = (n : ℝ) := by exact_mod_cast h1
          have h2r : ((n - 1 - q.1.2.val : ℕ) : ℝ) + ((q.1.2.val : ℝ) + 1) = (n : ℝ) := by exact_mod_cast h2
          linarith
        push_cast; linear_combination (M3 : ℝ) * hdiff
      · rw [ite_eq_right hr0, ite_eq_right hr0, ite_eq_right hr0, hc3, hc4]
        have hdiff : (q.1.1.val : ℝ) - ((q.1.2.val - 1 : ℕ) : ℝ) = -((q.1.2.val : ℝ) - (q.1.1.val : ℝ) - 1) := by
          have h1 : (q.1.2.val - 1) + 1 = q.1.2.val := by omega
          have h1r : ((q.1.2.val - 1 : ℕ) : ℝ) + 1 = (q.1.2.val : ℝ) := by exact_mod_cast h1
          linarith
        push_cast; linear_combination (M3 : ℝ) * hdiff
    · refine ⟨if r = 0 then -1 else 1, by split_ifs <;> norm_num, ?_⟩
      funext q
      rw [colVec_minus_eq_sub, hp1, hp2]
      have hsw1 : ((Finset.univ : Finset (LabeledWord L hsum)).filter
          (fun s => s.1 (blockElem L hsum B 0 (by omega)) = q.1.1 ∧ s.1 (blockElem L hsum A r (by omega)) = q.1.2)).card =
          ((Finset.univ : Finset (LabeledWord L hsum)).filter
            (fun s => s.1 (blockElem L hsum A r (by omega)) = q.1.2 ∧ s.1 (blockElem L hsum B 0 (by omega)) = q.1.1)).card := by
        congr 1; ext s; simp [and_comm]
      have hsw2 : ((Finset.univ : Finset (LabeledWord L hsum)).filter
          (fun s => s.1 (blockElem L hsum B 0 (by omega)) = q.1.2 ∧ s.1 (blockElem L hsum A r (by omega)) = q.1.1)).card =
          ((Finset.univ : Finset (LabeledWord L hsum)).filter
            (fun s => s.1 (blockElem L hsum A r (by omega)) = q.1.1 ∧ s.1 (blockElem L hsum B 0 (by omega)) = q.1.2)).card := by
        congr 1; ext s; simp [and_comm]
      rw [hsw1, hsw2, hcount q.1.2 q.1.1 (ne_of_gt q.2), hcount q.1.1 q.1.2 (ne_of_lt q.2)]
      rcases hgt_card q.1.1 q.1.2 q.2 with ⟨hc1, hc2, hc3, hc4⟩
      have hlt_v : q.1.1.val < q.1.2.val := q.2
      have hjn : q.1.2.val < n := q.1.2.isLt
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hr0 : r = 0
      · rw [ite_eq_left hr0, ite_eq_left hr0, ite_eq_left hr0, hc1, hc2]
        have hdiff : ((n - 1 - q.1.2.val : ℕ) : ℝ) - ((n - 2 - q.1.1.val : ℕ) : ℝ) =
            -((q.1.2.val : ℝ) - (q.1.1.val : ℝ) - 1) := by
          have h1 : (n - 2 - q.1.1.val) + (q.1.1.val + 2) = n := by omega
          have h2 : (n - 1 - q.1.2.val) + (q.1.2.val + 1) = n := by omega
          have h1r : ((n - 2 - q.1.1.val : ℕ) : ℝ) + ((q.1.1.val : ℝ) + 2) = (n : ℝ) := by exact_mod_cast h1
          have h2r : ((n - 1 - q.1.2.val : ℕ) : ℝ) + ((q.1.2.val : ℝ) + 1) = (n : ℝ) := by exact_mod_cast h2
          linarith
        push_cast; linear_combination (M3 : ℝ) * hdiff
      · rw [ite_eq_right hr0, ite_eq_right hr0, ite_eq_right hr0, hc3, hc4]
        have hdiff : ((q.1.2.val - 1 : ℕ) : ℝ) - (q.1.1.val : ℝ) = (q.1.2.val : ℝ) - (q.1.1.val : ℝ) - 1 := by
          have h1 : (q.1.2.val - 1) + 1 = q.1.2.val := by omega
          have h1r : ((q.1.2.val - 1 : ℕ) : ℝ) + 1 = (q.1.2.val : ℝ) := by exact_mod_cast h1
          linarith
        push_cast; linear_combination (M3 : ℝ) * hdiff
  rcases hcol_form with ⟨sgn, hsgn, hcol⟩
  refine ⟨-sgn, by linarith, ?_⟩
  rw [hcol, map_smul, projW_gap_eq_neg_gVec (by omega), hM3_rel]
  ext q; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Helper: counting compatible `(kA, kB)` pairs for `projW_colVec_two_doubles_opp`. -/
lemma two_doubles_opp_pair_cards {n : ℕ} (i j : Fin n) (hij : i < j) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun kv => i < kv.1 ∧ kv.1 ≠ j ∧ kv.2 < j ∧ kv.2 ≠ i ∧ kv.1 ≠ kv.2)).card =
      (n - 2 - i.val) * (j.val - 1) - (j.val - i.val - 1) ∧
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun kv => j < kv.1 ∧ kv.1 ≠ i ∧ kv.2 < i ∧ kv.2 ≠ j ∧ kv.1 ≠ kv.2)).card =
      (n - 1 - j.val) * i.val := by
  let S1 := Finset.univ.filter (fun k : Fin n => i < k ∧ k ≠ j)
  let S2 := Finset.univ.filter (fun k : Fin n => k < j ∧ k ≠ i)
  let Mid := Finset.univ.filter (fun k : Fin n => i < k ∧ k < j)
  have hS1 : S1.card = n - 2 - i.val := by
    have hgt : (Finset.univ.filter (fun k : Fin n => i < k)).card = n - 1 - i.val := by
      have hd : Disjoint (insert i (Finset.Iio i)) (Finset.univ.filter (fun k : Fin n => i < k)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with rfl | hlt
        · exact lt_irrefl _ h2
        · exact lt_asymm hlt h2
      have hu : insert i (Finset.Iio i) ∪ Finset.univ.filter (fun k : Fin n => i < k) = Finset.univ := by
        ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy k i with h | rfl | h
        · left; right; exact h
        · left; left; rfl
        · right; exact h
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem (by simp), Fin.card_Iio, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have heq : S1 = (Finset.univ.filter (fun k : Fin n => i < k)).erase j := by ext k; simp [S1, and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩), hgt]; omega
  have hS2 : S2.card = j.val - 1 := by
    have heq : S2 = (Finset.Iio j).erase i := by ext k; simp [S2, and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_Iio.mpr hij), Fin.card_Iio]
  have hMid : Mid.card = j.val - i.val - 1 := by
    have hsub : insert i (Finset.Iio i) ⊆ Finset.Iio j := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_Iio] at hk ⊢
      rcases hk with rfl | hlt
      · exact hij
      · exact lt_trans hlt hij
    have heq : Mid = Finset.Iio j \ insert i (Finset.Iio i) := by
      ext k; simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h2, ?_⟩; rintro (rfl | hlt)
        · exact lt_irrefl _ h1
        · exact lt_asymm h1 hlt
      · rintro ⟨h2, hnot⟩
        refine ⟨?_, h2⟩
        rcases lt_trichotomy k i with h | rfl | h
        · exact absurd (Or.inr h) hnot
        · exact absurd (Or.inl rfl) hnot
        · exact h
    rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem (by simp), Fin.card_Iio, Fin.card_Iio]
    omega
  constructor
  · have hprod : (S1 ×ˢ S2) =
        ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun kv => i < kv.1 ∧ kv.1 ≠ j ∧ kv.2 < j ∧ kv.2 ≠ i ∧ kv.1 ≠ kv.2)) ∪
        (Mid.image (fun k => (k, k))) := by
      ext ⟨k1, k2⟩
      simp only [S1, S2, Mid, Finset.mem_product, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        by_cases h12 : k1 = k2
        · right; exact ⟨k1, ⟨h1, h12 ▸ h3⟩, rfl, h12⟩
        · left; exact ⟨h1, h2, h3, h4, h12⟩
      · rintro (⟨h1, h2, h3, h4, _⟩ | ⟨k, ⟨h1, h2⟩, rfl, rfl⟩)
        · exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        · exact ⟨⟨h1, ne_of_lt h2⟩, ⟨h2, ne_of_gt h1⟩⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun kv => i < kv.1 ∧ kv.1 ≠ j ∧ kv.2 < j ∧ kv.2 ≠ i ∧ kv.1 ≠ kv.2))
        (Mid.image (fun k => (k, k))) := by
      rw [Finset.disjoint_left]; intro ⟨k1, k2⟩ h1 h2
      rcases Finset.mem_image.mp h2 with ⟨k, _, heq⟩
      have h12 : k1 = k2 := (congrArg Prod.fst heq).symm.trans (congrArg Prod.snd heq)
      exact (Finset.mem_filter.mp h1).2.2.2.2.2 h12
    have hc := congrArg Finset.card hprod
    rw [Finset.card_product, hS1, hS2, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hMid] at hc
    omega
  · let T1 := Finset.univ.filter (fun k : Fin n => j < k)
    let T2 := Finset.Iio i
    have hT1 : T1.card = n - 1 - j.val := by
      have hd : Disjoint (insert j (Finset.Iio j)) T1 := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [T1, Finset.mem_insert, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with rfl | hlt
        · exact lt_irrefl _ h2
        · exact lt_asymm hlt h2
      have hu : insert j (Finset.Iio j) ∪ T1 = Finset.univ := by
        ext k; simp only [T1, Finset.mem_union, Finset.mem_insert, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy k j with h | rfl | h
        · left; right; exact h
        · left; left; rfl
        · right; exact h
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem (by simp), Fin.card_Iio, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have heq : (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun kv => j < kv.1 ∧ kv.1 ≠ i ∧ kv.2 < i ∧ kv.2 ≠ j ∧ kv.1 ≠ kv.2) = T1 ×ˢ T2 := by
      ext ⟨k1, k2⟩
      simp only [T1, T2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_Iio]
      constructor
      · rintro ⟨h1, _, h3, _, _⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, ne_of_gt (lt_trans hij h1), h3, ne_of_lt (lt_trans h3 hij),
          ne_of_gt (lt_trans h3 (lt_trans hij h1))⟩
    rw [heq, Finset.card_product, hT1, Fin.card_Iio]

lemma two_doubles_opp_hcount {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A B : Fin L.length) (hAB : A ≠ B) (hA : L[A.val] = 2) (hB : L[B.val] = 2)
    (u v : Fin n) (huv : u ≠ v) :
    let M4 := Fintype.card (GenColoring (Fin (n - 4))
      (fun C => if C ∈ ({A, B} : Finset (Fin L.length)) then 0 else L[C.val]))
    ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun s => s.1 (blockElem L hsum A 0 (by omega)) = u ∧ s.1 (blockElem L hsum B 1 (by omega)) = v)).card =
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun kv => u < kv.1 ∧ kv.1 ≠ v ∧ kv.2 < v ∧ kv.2 ≠ u ∧ kv.1 ≠ kv.2)).card * M4 := by
  intro M4
  let e := labeledWordEquivColoring L hsum
  let Pairs := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun kv => u < kv.1 ∧ kv.1 ≠ v ∧ kv.2 < v ∧ kv.2 ≠ u ∧ kv.1 ≠ kv.2)
  have hbij_col : ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun s => s.1 (blockElem L hsum A 0 (by omega)) = u ∧ s.1 (blockElem L hsum B 1 (by omega)) = v)).card =
      ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
        (fun c => c.1 u = A ∧ c.1 v = B ∧ ∃ kv ∈ Pairs, c.1 kv.1 = A ∧ c.1 kv.2 = B)).card := by
    refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
    · intro s hs
      have h := (Finset.mem_filter.mp hs).2
      have h1 := (labeledWord_apply_blockElem_iff L hsum s A 0 (by omega) u).mp h.1
      have h2 := (labeledWord_apply_blockElem_iff L hsum s B 1 (by omega) v).mp h.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h2.1, ?_⟩
      have hexA : ∃ kA : Fin n, kA ≠ u ∧ (e s).1 kA = A := by
        by_contra hno; push Not at hno
        have hsub : Finset.univ.filter (fun k : Fin n => (e s).1 k = A) ⊆ {u} := by
          intro k hk; rw [Finset.mem_singleton]
          by_contra hne; exact hno k hne (Finset.mem_filter.mp hk).2
        have hc := Finset.card_le_card hsub; rw [(e s).2 A, Finset.card_singleton] at hc; dsimp only at hc; omega
      have hexB : ∃ kB : Fin n, kB ≠ v ∧ (e s).1 kB = B := by
        by_contra hno; push Not at hno
        have hsub : Finset.univ.filter (fun k : Fin n => (e s).1 k = B) ⊆ {v} := by
          intro k hk; rw [Finset.mem_singleton]
          by_contra hne; exact hno k hne (Finset.mem_filter.mp hk).2
        have hc := Finset.card_le_card hsub; rw [(e s).2 B, Finset.card_singleton] at hc; dsimp only at hc; omega
      rcases hexA with ⟨kA, hkAu, hkAA⟩
      rcases hexB with ⟨kB, hkBv, hkBB⟩
      have hkAv : kA ≠ v := fun heq => hAB (hkAA.symm.trans (heq ▸ h2.1))
      have hkBu : kB ≠ u := fun heq => hAB ((heq ▸ h1.1).symm.trans hkBB)
      have hkAB : kA ≠ kB := fun heq => hAB (hkAA.symm.trans (heq ▸ hkBB))
      have hukA : u < kA := by
        rcases lt_or_gt_of_ne hkAu with hlt | hgt
        · exfalso
          have hm : kA ∈ Finset.univ.filter (fun m : Fin n => m < u ∧ (e s).1 m = A) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hkAA⟩
          have hc := Finset.card_pos.mpr ⟨kA, hm⟩; rw [h1.2] at hc; omega
        · exact hgt
      have hkBv_lt : kB < v := by
        rcases lt_or_gt_of_ne hkBv with hlt | hgt
        · exact hlt
        · exfalso
          have hz : (Finset.univ.filter (fun m : Fin n => m < v ∧ (e s).1 m = B)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro m _; rintro ⟨hmv, hmB⟩
            have hsub : ({m, v, kB} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => (e s).1 z = B) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmB⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkBB⟩
            have h3 : ({m, v, kB} : Finset (Fin n)).card = 3 := by
              simp [ne_of_lt hmv, ne_of_lt (lt_trans hmv hgt), ne_of_lt hgt]
            have hc := Finset.card_le_card hsub; rw [h3, (e s).2 B] at hc; dsimp only at hc; omega
          rw [h2.2] at hz; omega
      exact ⟨(kA, kB), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hukA, hkAv, hkBv_lt, hkBu, hkAB⟩, hkAA, hkBB⟩
    · intro s₁ _ s₂ _ h; exact e.injective h
    · intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hcA, hcB, ⟨kA, kB⟩, hkv, hkAA, hkBB⟩
      rcases (Finset.mem_filter.mp hkv).2 with ⟨hukA, _, hkBv, _, _⟩
      refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply c⟩
      · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
        refine ⟨hcA, ?_⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _; rintro ⟨hmu, hmA⟩
        have hsub : ({m, u, kA} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => c.1 z = A) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmA⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkAA⟩
        have h3 : ({m, u, kA} : Finset (Fin n)).card = 3 := by
          simp [ne_of_lt hmu, ne_of_lt (lt_trans hmu hukA), ne_of_lt hukA]
        have hc' := Finset.card_le_card hsub; rw [h3, c.2 A] at hc'; dsimp only at hc'; omega
      · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]
        refine ⟨hcB, ?_⟩
        have heq : Finset.univ.filter (fun m : Fin n => m < v ∧ c.1 m = B) = {kB} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hmv, hmB⟩; by_contra hmk
            have hsub : ({m, kB, v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => c.1 z = B) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmB⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkBB⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcB⟩
            have h3 : ({m, kB, v} : Finset (Fin n)).card = 3 := by
              simp [hmk, ne_of_lt hmv, ne_of_lt hkBv]
            have hc' := Finset.card_le_card hsub; rw [h3, c.2 B] at hc'; dsimp only at hc'; omega
          · rintro rfl; exact ⟨hkBv, hkBB⟩
        rw [heq, Finset.card_singleton]
  rw [hbij_col]
  have hunion : (Finset.univ : Finset (BlockColoring (n := n) L)).filter
      (fun c => c.1 u = A ∧ c.1 v = B ∧ ∃ kv ∈ Pairs, c.1 kv.1 = A ∧ c.1 kv.2 = B) =
      Pairs.biUnion (fun kv => (Finset.univ : Finset (BlockColoring (n := n) L)).filter
        (fun c => c.1 u = A ∧ c.1 v = B ∧ c.1 kv.1 = A ∧ c.1 kv.2 = B)) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]; tauto
  rw [hunion, Finset.card_biUnion]
  · have hterm : ∀ kv ∈ Pairs,
        ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
          (fun c => c.1 u = A ∧ c.1 v = B ∧ c.1 kv.1 = A ∧ c.1 kv.2 = B)).card = M4 := by
      intro ⟨kA, kB⟩ hkv
      rcases (Finset.mem_filter.mp hkv).2 with ⟨hukA, hkAv, hkBv, hkBu, hkAB⟩
      let S : Finset (Fin n) := {u, kA, v, kB}
      let f : S → Fin L.length := fun m => if m.1 = u ∨ m.1 = kA then A else B
      have hused : ∀ C : Fin L.length,
          (Finset.univ.filter (fun m : S => f m = C)).card =
            if C ∈ ({A, B} : Finset (Fin L.length)) then L[C.val] else 0 := by
        intro C
        by_cases hCA : C = A
        · subst hCA; rw [ite_eq_left (Finset.mem_insert_self _ _), hA]
          have heq : (Finset.univ.filter (fun m : S => f m = C)).card = ({u, kA} : Finset (Fin n)).card := by
            refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
            · intro m hm
              have hfm := (Finset.mem_filter.mp hm).2
              dsimp only [f] at hfm
              by_cases hor : m.1 = u ∨ m.1 = kA
              · rcases hor with h1 | h2
                · exact h1 ▸ Finset.mem_insert_self _ _
                · exact h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · rw [ite_eq_right hor] at hfm; exact absurd hfm.symm hAB
            · intro m₁ _ m₂ _ h; exact Subtype.ext h
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact ⟨⟨z, by simp [S]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left (Or.inl rfl)⟩, rfl⟩
              · exact ⟨⟨z, by simp [S]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left (Or.inr rfl)⟩, rfl⟩
          rw [heq, Finset.card_pair (ne_of_lt hukA)]
        · by_cases hCB : C = B
          · subst hCB; rw [ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hB]
            have heq : (Finset.univ.filter (fun m : S => f m = C)).card = ({v, kB} : Finset (Fin n)).card := by
              refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
              · intro m hm
                have hfm := (Finset.mem_filter.mp hm).2
                dsimp only [f] at hfm
                have hnot : ¬ (m.1 = u ∨ m.1 = kA) := by intro hor; rw [ite_eq_left hor] at hfm; exact hAB hfm
                have hmS := m.2; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmS
                rcases hmS with h1 | h2 | h3 | h4
                · exact absurd (Or.inl h1) hnot
                · exact absurd (Or.inr h2) hnot
                · exact h3 ▸ Finset.mem_insert_self _ _
                · exact h4 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · intro m₁ _ m₂ _ h; exact Subtype.ext h
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact ⟨⟨z, by simp [S]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    ite_eq_right (by rintro (h | h); exact huv h.symm; exact hkAv h.symm)⟩, rfl⟩
                · exact ⟨⟨z, by simp [S]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    ite_eq_right (by rintro (h | h); exact hkBu h; exact hkAB h.symm)⟩, rfl⟩
            rw [heq, Finset.card_pair (ne_of_gt hkBv)]
          · rw [ite_eq_right (by simp [hCA, hCB]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro m _; dsimp only [f]; split_ifs
            · exact Ne.symm hCA
            · exact Ne.symm hCB
      have hmatch : ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
          (fun c => c.1 u = A ∧ c.1 v = B ∧ c.1 kA = A ∧ c.1 kB = B)).card =
          ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => ∀ m : S, c.1 m.1 = f m)).card := by
        congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, f]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩ ⟨m, hm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · rw [ite_eq_left (Or.inl rfl)]; exact h1
          · rw [ite_eq_left (Or.inr rfl)]; exact h3
          · rw [ite_eq_right (by rintro (h | h); exact huv h.symm; exact hkAv h.symm)]; exact h2
          · rw [ite_eq_right (by rintro (h | h); exact hkBu h; exact hkAB h.symm)]; exact h4
        · intro hall
          refine ⟨(hall ⟨u, by simp⟩).trans (ite_eq_left (Or.inl rfl)),
                  (hall ⟨v, by simp⟩).trans (ite_eq_right (by rintro (h | h); exact huv h.symm; exact hkAv h.symm)),
                  (hall ⟨kA, by simp⟩).trans (ite_eq_left (Or.inr rfl)),
                  (hall ⟨kB, by simp⟩).trans (ite_eq_right (by rintro (h | h); exact hkBu h; exact hkAB h.symm))⟩
      rw [hmatch, card_colorings_exact_blocks L hsum {A, B} S f hused]
      have hsumAB : ∑ C ∈ ({A, B} : Finset (Fin L.length)), L[C.val] = 4 := by
        rw [Finset.sum_pair hAB, hA, hB]
      rw [hsumAB]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  · intro ⟨kA₁, kB₁⟩ h1 ⟨kA₂, kB₂⟩ h2 hne
    rw [Function.onFun, Finset.disjoint_left]; intro c hc1 hc2
    rcases (Finset.mem_filter.mp hc1).2 with ⟨hcA, hcB, hkA1, hkB1⟩
    rcases (Finset.mem_filter.mp hc2).2 with ⟨_, _, hkA2, hkB2⟩
    rcases (Finset.mem_filter.mp h1).2 with ⟨hu1, _, hv1, _, _⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨hu2, _, hv2, _, _⟩
    by_cases hAeq : kA₁ = kA₂
    · have hBne : kB₁ ≠ kB₂ := fun hB => hne (Prod.ext hAeq hB)
      have hsub : ({v, kB₁, kB₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => c.1 z = B) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcB⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkB1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkB2⟩
      have h3 : ({v, kB₁, kB₂} : Finset (Fin n)).card = 3 := by
        simp [ne_of_gt hv1, ne_of_gt hv2, hBne]
      have hc := Finset.card_le_card hsub; rw [h3, c.2 B] at hc; dsimp only at hc; omega
    · have hsub : ({u, kA₁, kA₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => c.1 z = A) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkA1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkA2⟩
      have h3 : ({u, kA₁, kA₂} : Finset (Fin n)).card = 3 := by
        simp [ne_of_lt hu1, ne_of_lt hu2, hAeq]
      have hc := Finset.card_le_card hsub; rw [h3, c.2 A] at hc; dsimp only at hc; omega

/-- Case 5 (opposite ranks in two distinct doubles): for `A ≠ B` with `L[A] = 2, L[B] = 2`,
`projW n (colVec L hsum (-1) (A_0, B_1))` (or `(A_1, B_0)`) equals `± (4 * |LW| / (n*(n-1)*(n-2))) • gVec n`! -/
lemma projW_colVec_two_doubles_opp {n : ℕ} (hn : 4 ≤ n) (L : List ℕ) (hsum : L.sum = n)
    (A B : Fin L.length) (hAB : A ≠ B) (hA : L[A.val] = 2) (hB : L[B.val] = 2)
    (p : PairIdx n)
    (hp : (p.1.1 = blockElem L hsum A 0 (by omega) ∧ p.1.2 = blockElem L hsum B 1 (by omega)) ∨
          (p.1.1 = blockElem L hsum B 1 (by omega) ∧ p.1.2 = blockElem L hsum A 0 (by omega))) :
    ∃ sgn : ℝ, sgn * sgn = 1 ∧
      projW n (colVec L hsum (-1) p) =
        (sgn * (4 * (Fintype.card (LabeledWord L hsum) : ℝ) /
          ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) • gVec n := by
  let M4 := Fintype.card (GenColoring (Fin (n - 4))
    (fun C => if C ∈ ({A, B} : Finset (Fin L.length)) then 0 else L[C.val]))
  have hM4_rel : ((n - 3 : ℕ) : ℝ) * (M4 : ℝ) = 4 * (Fintype.card (LabeledWord L hsum) : ℝ) /
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
    have hrem := card_remove_blocks L hsum {A, B}
    dsimp only at hrem
    rw [Finset.sum_pair hAB, Finset.prod_pair hAB, hA, hB] at hrem
    have h22 : 2 + 2 = 4 := rfl
    rw [h22] at hrem
    have hdesc4 : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.descFactorial_succ,
          show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
          show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]; ring
    rw [hdesc4] at hrem
    have hf22 : Nat.factorial 2 * Nat.factorial 2 = 4 := rfl
    rw [hf22] at hrem
    have hcast : ((n - 3 : ℕ) : ℝ) * (M4 : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) =
        4 * (Fintype.card (LabeledWord L hsum) : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hrem
      simp only [Nat.cast_mul, Nat.cast_ofNat] at h; linarith
    have hden : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ≠ 0 := by
      have h1 : (n : ℝ) ≠ 0 := by positivity
      have h2 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    exact (eq_div_iff hden).mpr hcast
  have hcount : ∀ (u v : Fin n), u ≠ v →
      ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 (blockElem L hsum A 0 (by omega)) = u ∧ s.1 (blockElem L hsum B 1 (by omega)) = v)).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun kv => u < kv.1 ∧ kv.1 ≠ v ∧ kv.2 < v ∧ kv.2 ≠ u ∧ kv.1 ≠ kv.2)).card * M4 :=
    fun u v huv => two_doubles_opp_hcount L hsum A B hAB hA hB u v huv
  -- Evaluate the pair counts for `i < j`:
  -- forward: `(n - 2 - i) * (j - 1) - (j - i - 1)`; backward: `(n - 1 - j) * i`.
  -- Difference: `(n - 3) * (j - i - 1)`!
  have hpair_cards : ∀ (i j : Fin n), i < j →
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun kv => i < kv.1 ∧ kv.1 ≠ j ∧ kv.2 < j ∧ kv.2 ≠ i ∧ kv.1 ≠ kv.2)).card =
        (n - 2 - i.val) * (j.val - 1) - (j.val - i.val - 1) ∧
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun kv => j < kv.1 ∧ kv.1 ≠ i ∧ kv.2 < i ∧ kv.2 ≠ j ∧ kv.1 ≠ kv.2)).card =
        (n - 1 - j.val) * i.val := fun i j hij => two_doubles_opp_pair_cards i j hij
  have hcol_form : ∃ sgn : ℝ, sgn * sgn = 1 ∧
      colVec L hsum (-1) p =
        (sgn * (((n - 3 : ℕ) : ℝ) * (M4 : ℝ))) •
          (fun q : PairIdx n => (q.1.2.val : ℝ) - (q.1.1.val : ℝ) - 1) := by
    have hdiff_id : ∀ (i j : Fin n), i < j →
        (((n - 2 - i.val) * (j.val - 1) - (j.val - i.val - 1) : ℕ) : ℝ) -
        (((n - 1 - j.val) * i.val : ℕ) : ℝ) =
        ((n - 3 : ℕ) : ℝ) * ((j.val : ℝ) - (i.val : ℝ) - 1) := by
      intro i j hij
      have hi : i.val < j.val := hij
      have hj : j.val < n := j.isLt
      have hle_sub : j.val - i.val - 1 ≤ (n - 2 - i.val) * (j.val - 1) := by
        by_cases h0 : i.val + 1 = j.val
        · rw [show j.val - i.val - 1 = 0 by omega]; exact Nat.zero_le _
        · have h1 : 1 ≤ n - 2 - i.val := by omega
          have h2 : j.val - i.val - 1 ≤ j.val - 1 := by omega
          nlinarith
      rw [Nat.cast_sub hle_sub]
      have ha : ((n - 2 - i.val : ℕ) : ℝ) = (n : ℝ) - 2 - (i.val : ℝ) := by
        have h : (n - 2 - i.val) + (i.val + 2) = n := by omega
        have hr : ((n - 2 - i.val : ℕ) : ℝ) + ((i.val : ℝ) + 2) = (n : ℝ) := by exact_mod_cast h
        linarith
      have hb : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
        have h : (j.val - 1) + 1 = j.val := by omega
        have hr : ((j.val - 1 : ℕ) : ℝ) + 1 = (j.val : ℝ) := by exact_mod_cast h
        linarith
      have hc : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
        have h : (j.val - i.val - 1) + (i.val + 1) = j.val := by omega
        have hr : ((j.val - i.val - 1 : ℕ) : ℝ) + ((i.val : ℝ) + 1) = (j.val : ℝ) := by exact_mod_cast h
        linarith
      have hd : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
        have h : (n - 1 - j.val) + (j.val + 1) = n := by omega
        have hr : ((n - 1 - j.val : ℕ) : ℝ) + ((j.val : ℝ) + 1) = (n : ℝ) := by exact_mod_cast h
        linarith
      have he : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
        have h : (n - 3) + 3 = n := by omega
        have hr : ((n - 3 : ℕ) : ℝ) + 3 = (n : ℝ) := by exact_mod_cast h
        linarith
      push_cast; rw [ha, hb, hc, hd, he]; ring
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · refine ⟨1, by norm_num, ?_⟩
      funext q
      rw [colVec_minus_eq_sub, hp1, hp2, hcount q.1.1 q.1.2 (ne_of_lt q.2), hcount q.1.2 q.1.1 (ne_of_gt q.2)]
      rcases hpair_cards q.1.1 q.1.2 q.2 with ⟨hc1, hc2⟩
      rw [hc1, hc2, Nat.cast_mul, Nat.cast_mul]; simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (M4 : ℝ) * hdiff_id q.1.1 q.1.2 q.2
    · refine ⟨-1, by norm_num, ?_⟩
      funext q
      rw [colVec_minus_eq_sub, hp1, hp2]
      have hsw1 : ((Finset.univ : Finset (LabeledWord L hsum)).filter
          (fun s => s.1 (blockElem L hsum B 1 (by omega)) = q.1.1 ∧ s.1 (blockElem L hsum A 0 (by omega)) = q.1.2)).card =
          ((Finset.univ : Finset (LabeledWord L hsum)).filter
            (fun s => s.1 (blockElem L hsum A 0 (by omega)) = q.1.2 ∧ s.1 (blockElem L hsum B 1 (by omega)) = q.1.1)).card := by
        congr 1; ext s; simp [and_comm]
      have hsw2 : ((Finset.univ : Finset (LabeledWord L hsum)).filter
          (fun s => s.1 (blockElem L hsum B 1 (by omega)) = q.1.2 ∧ s.1 (blockElem L hsum A 0 (by omega)) = q.1.1)).card =
          ((Finset.univ : Finset (LabeledWord L hsum)).filter
            (fun s => s.1 (blockElem L hsum A 0 (by omega)) = q.1.1 ∧ s.1 (blockElem L hsum B 1 (by omega)) = q.1.2)).card := by
        congr 1; ext s; simp [and_comm]
      rw [hsw1, hsw2, hcount q.1.2 q.1.1 (ne_of_gt q.2), hcount q.1.1 q.1.2 (ne_of_lt q.2)]
      rcases hpair_cards q.1.1 q.1.2 q.2 with ⟨hc1, hc2⟩
      rw [hc1, hc2]; simp only [Nat.cast_mul, Pi.smul_apply, smul_eq_mul]
      have hd := hdiff_id q.1.1 q.1.2 q.2; simp only [Nat.cast_mul] at hd
      linear_combination -(M4 : ℝ) * hd
  rcases hcol_form with ⟨sgn, hsgn, hcol⟩
  refine ⟨-sgn, by linarith, ?_⟩
  rw [hcol, map_smul, projW_gap_eq_neg_gVec (by omega), hM4_rel]
  ext q; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

lemma blockElem_congr {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    {b₁ b₂ : Fin L.length} {r₁ r₂ : ℕ} (h₁ : r₁ < L[b₁.val]) (h₂ : r₂ < L[b₂.val])
    (hb : b₁ = b₂) (hr : r₁ = r₂) :
    blockElem L hsum b₁ r₁ h₁ = blockElem L hsum b₂ r₂ h₂ := by
  subst hb; subst hr; rfl

lemma blockElem_ne_of_block_ne {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    {A B : Fin L.length} (hAB : A ≠ B) {r₁ r₂ : ℕ} (h₁ : r₁ < L[A.val]) (h₂ : r₂ < L[B.val]) :
    blockElem L hsum A r₁ h₁ ≠ blockElem L hsum B r₂ h₂ := by
  intro h
  have hB := blockOf_blockElem L hsum B r₂ h₂
  rw [← h] at hB
  exact hAB ((blockOf_blockElem L hsum A r₁ h₁).symm.trans hB)

def rankOf {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (x : Fin n) : ℕ :=
  (Finset.univ.filter (fun z : Fin n => z < x ∧ blockOf L hsum z = blockOf L hsum x)).card

lemma rankOf_lt_and_eq {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (x : Fin n) :
    ∃ hr : rankOf L hsum x < L[(blockOf L hsum x).val],
      x = blockElem L hsum (blockOf L hsum x) (rankOf L hsum x) hr := by
  let B := blockOf L hsum x
  have hxB : x ∈ refBlock L hsum B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let eB := (refBlock L hsum B).orderIsoOfFin (card_refBlock L hsum B)
  let r0 := eB.symm ⟨x, hxB⟩
  have hr_eq : rankOf L hsum x = r0.val := by
    have hb : (Finset.univ.filter (fun z : Fin n => z < x ∧ blockOf L hsum z = B)).card =
        (Finset.Iio r0).card := by
      refine Finset.card_bij (fun z hz => eB.symm ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩⟩) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_Iio, ← eB.lt_iff_lt]
        simp only [r0, OrderIso.apply_symm_apply]
        exact (Finset.mem_filter.mp hz).2.1
      · intro z₁ _ z₂ _ h
        have := congrArg (fun t => (eB t).1) h; simpa using this
      · intro j hj
        have hlt : (eB j).1 < x := by
          have h1 := eB.strictMono (Finset.mem_Iio.mp hj)
          have h2 : (eB r0).1 = x := congrArg Subtype.val (eB.apply_symm_apply ⟨x, hxB⟩)
          exact h2 ▸ h1
        exact ⟨(eB j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (Finset.mem_filter.mp (eB j).2).2⟩,
          eB.symm_apply_apply j⟩
    unfold rankOf
    change (Finset.univ.filter (fun z : Fin n => z < x ∧ blockOf L hsum z = B)).card = r0.val
    rw [hb, Fin.card_Iio]
  refine ⟨hr_eq ▸ r0.isLt, ?_⟩
  unfold blockElem
  change x = (eB ⟨rankOf L hsum x, hr_eq ▸ r0.isLt⟩).1
  rw [show (⟨rankOf L hsum x, hr_eq ▸ r0.isLt⟩ : Fin L[B.val]) = r0 from Fin.ext hr_eq]
  exact (congrArg Subtype.val (eB.apply_symm_apply ⟨x, hxB⟩)).symm

lemma rankOf_blockElem {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A : Fin L.length) (r : ℕ) (hr : r < L[A.val]) :
    rankOf L hsum (blockElem L hsum A r hr) = r := by
  rcases rankOf_lt_and_eq L hsum (blockElem L hsum A r hr) with ⟨hrx, hx⟩
  have hbx : blockOf L hsum (blockElem L hsum A r hr) = A := blockOf_blockElem L hsum A r hr
  have hrx' : rankOf L hsum (blockElem L hsum A r hr) < L[A.val] := by
    have hlen : L[(blockOf L hsum (blockElem L hsum A r hr)).val] = L[A.val] :=
      get_blockOf_blockElem L hsum A r hr
    rw [← hlen]; exact hrx
  have hbe : blockElem L hsum A r hr = blockElem L hsum A (rankOf L hsum (blockElem L hsum A r hr)) hrx' :=
    hx.trans (blockElem_congr L hsum hrx hrx' hbx rfl)
  exact ((blockElem_eq_iff L hsum A hr hrx').mp hbe).symm

noncomputable def smallBlocksCVal {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (p : PairIdx n) : ℝ :=
  let C' : ℝ := 2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
  let D' : ℝ := 2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))
  let A := blockOf L hsum p.1.1; let B := blockOf L hsum p.1.2
  if A = B ∧ L[A.val] = 2 then C' ^ 2
  else if A ≠ B ∧ ((L[A.val] = 2 ∧ L[B.val] = 1) ∨ (L[A.val] = 1 ∧ L[B.val] = 2)) then D' ^ 2
  else if A ≠ B ∧ L[A.val] = 2 ∧ L[B.val] = 2 ∧ rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2 then 4 * D' ^ 2
  else 0

lemma small_blocks_term_eval {n : ℕ} (hn : 3 ≤ n) (L : List ℕ) (hsum : L.sum = n)
    (u v : PairVec n) (p : PairIdx n)
    (h1_le : L[(blockOf L hsum p.1.1).val] ≤ 2) (h2_le : L[(blockOf L hsum p.1.2).val] ≤ 2) :
    let NLW : ℝ := (Fintype.card (LabeledWord L hsum) : ℝ)
    pairDot (projW n (colVec L hsum (-1) p)) u * pairDot (projW n (colVec L hsum (-1) p)) v =
      (NLW ^ 2 * smallBlocksCVal L hsum p) * pairDot (gVec n) u * pairDot (gVec n) v := by
  intro NLW
  suffices hgen : ∀ (A B : Fin L.length), blockOf L hsum p.1.1 = A → blockOf L hsum p.1.2 = B →
      pairDot (projW n (colVec L hsum (-1) p)) u * pairDot (projW n (colVec L hsum (-1) p)) v =
        (NLW ^ 2 * smallBlocksCVal L hsum p) * pairDot (gVec n) u * pairDot (gVec n) v from
    hgen _ _ rfl rfl
  intro A B hA_eq hB_eq
  have hLA_eq : L[(blockOf L hsum p.1.1).val] = L[A.val] := congrArg (fun c : Fin L.length => L[c.val]) hA_eq
  have hLB_eq : L[(blockOf L hsum p.1.2).val] = L[B.val] := congrArg (fun c : Fin L.length => L[c.val]) hB_eq
  have h1_le' : L[A.val] ≤ 2 := hLA_eq ▸ h1_le
  have h2_le' : L[B.val] ≤ 2 := hLB_eq ▸ h2_le
  rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1_0, hx1_0⟩
  rcases rankOf_lt_and_eq L hsum p.1.2 with ⟨hr2_0, hx2_0⟩
  have hr1 : rankOf L hsum p.1.1 < L[A.val] := hLA_eq ▸ hr1_0
  have hr2 : rankOf L hsum p.1.2 < L[B.val] := hLB_eq ▸ hr2_0
  have hx1 : p.1.1 = blockElem L hsum A (rankOf L hsum p.1.1) hr1 :=
    hx1_0.trans (blockElem_congr L hsum hr1_0 hr1 hA_eq rfl)
  have hx2 : p.1.2 = blockElem L hsum B (rankOf L hsum p.1.2) hr2 :=
    hx2_0.trans (blockElem_congr L hsum hr2_0 hr2 hB_eq rfl)
  have hc_eval : smallBlocksCVal L hsum p =
      if A = B ∧ L[A.val] = 2 then (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) ^ 2
      else if A ≠ B ∧ ((L[A.val] = 2 ∧ L[B.val] = 1) ∨ (L[A.val] = 1 ∧ L[B.val] = 2)) then
        (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2
      else if A ≠ B ∧ L[A.val] = 2 ∧ L[B.val] = 2 ∧ rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2 then
        4 * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2
      else 0 := by
    unfold smallBlocksCVal
    dsimp only
    rw [hLA_eq, hLB_eq, hA_eq, hB_eq]
  rw [hc_eval]
  have hApos : 1 ≤ L[A.val] := by omega
  have hBpos : 1 ≤ L[B.val] := by omega
  by_cases hAB : A = B
  · have hr2' : rankOf L hsum p.1.2 < L[A.val] := by
      have hlen : L[B.val] = L[A.val] := congrArg (fun c : Fin L.length => L[c.val]) hAB.symm
      rw [← hlen]; exact hr2
    have h2' : p.1.2 = blockElem L hsum A (rankOf L hsum p.1.2) hr2' :=
      hx2.trans (blockElem_congr L hsum hr2 hr2' hAB.symm rfl)
    have hlt_r : rankOf L hsum p.1.1 < rankOf L hsum p.1.2 := by
      have hbe : blockElem L hsum A (rankOf L hsum p.1.1) hr1 < blockElem L hsum A (rankOf L hsum p.1.2) hr2' := by
        rw [← hx1, ← h2']; exact p.2
      exact (blockElem_lt_iff L hsum A hr1 hr2').mp hbe
    have hA2 : L[A.val] = 2 := by omega
    have hr10 : rankOf L hsum p.1.1 = 0 := by omega
    have hr21 : rankOf L hsum p.1.2 = 1 := by omega
    have hp_eq : p = ⟨(blockElem L hsum A 0 (by omega), blockElem L hsum A 1 (by omega)),
        blockElem_strictMono L hsum A (by omega) (by omega) (by omega)⟩ := by
      apply Subtype.ext; apply Prod.ext
      · exact hx1.trans (blockElem_congr L hsum hr1 (by omega) rfl hr10)
      · exact hx2.trans (blockElem_congr L hsum hr2 (by omega) hAB.symm hr21)
    have hcol := colVec_same_double (by omega) L hsum A hA2
    rw [← hp_eq] at hcol
    rw [hcol, map_smul]
    change pairDot ((2 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) • gVec n) u *
        pairDot ((2 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) • gVec n) v = _
    rw [pairDot_smul_left, pairDot_smul_left, ite_eq_left ⟨hAB, hA2⟩]
    ring
  · rw [ite_eq_right (fun h => hAB h.1)]
    have hA_cases : L[A.val] = 1 ∨ L[A.val] = 2 := by omega
    have hB_cases : L[B.val] = 1 ∨ L[B.val] = 2 := by omega
    rcases hA_cases with hA1 | hA2 <;> rcases hB_cases with hB1 | hB2
    · rw [ite_eq_right (by intro h; rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega),
          ite_eq_right (by intro h; have := h.2.1; omega)]
      have hr10 : rankOf L hsum p.1.1 = 0 := by omega
      have hr20 : rankOf L hsum p.1.2 = 0 := by omega
      have hlt_b : blockElem L hsum A 0 (by omega) < blockElem L hsum B 0 (by omega) := by
        have h1 : p.1.1 = blockElem L hsum A 0 (by omega) := hx1.trans (blockElem_congr L hsum hr1 (by omega) rfl hr10)
        have h2 : p.1.2 = blockElem L hsum B 0 (by omega) := hx2.trans (blockElem_congr L hsum hr2 (by omega) rfl hr20)
        rw [← h1, ← h2]; exact p.2
      have hp_eq : p = ⟨(blockElem L hsum A 0 (by omega), blockElem L hsum B 0 (by omega)), hlt_b⟩ := by
        apply Subtype.ext; apply Prod.ext
        · exact hx1.trans (blockElem_congr L hsum hr1 (by omega) rfl hr10)
        · exact hx2.trans (blockElem_congr L hsum hr2 (by omega) rfl hr20)
      rw [hp_eq, colVec_equal_size_same_rank L hsum A B hAB (by omega) 0 (by omega) (by omega) hlt_b]
      simp [pairDot]
    · rw [ite_eq_left ⟨hAB, Or.inr ⟨hA1, hB2⟩⟩]
      have hr10 : rankOf L hsum p.1.1 = 0 := by omega
      have hp_or : (p.1.1 = blockElem L hsum B (rankOf L hsum p.1.2) (by omega) ∧ p.1.2 = blockElem L hsum A 0 (by omega)) ∨
          (p.1.1 = blockElem L hsum A 0 (by omega) ∧ p.1.2 = blockElem L hsum B (rankOf L hsum p.1.2) (by omega)) :=
        Or.inr ⟨hx1.trans (blockElem_congr L hsum hr1 (by omega) rfl hr10), hx2⟩
      rcases projW_colVec_double_singleton hn L hsum B A (Ne.symm hAB) hB2 hA1 (rankOf L hsum p.1.2) (by omega) p hp_or with
        ⟨sgn, hsgn, hproj⟩
      rw [hproj, pairDot_smul_left, pairDot_smul_left]
      calc (sgn * (2 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) * pairDot (gVec n) u *
            ((sgn * (2 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) * pairDot (gVec n) v)
          = (sgn * sgn) * (NLW ^ 2 * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2) *
              pairDot (gVec n) u * pairDot (gVec n) v := by ring
        _ = _ := by rw [hsgn, one_mul]
    · rw [ite_eq_left ⟨hAB, Or.inl ⟨hA2, hB1⟩⟩]
      have hr20 : rankOf L hsum p.1.2 = 0 := by omega
      have hp_or : (p.1.1 = blockElem L hsum A (rankOf L hsum p.1.1) (by omega) ∧ p.1.2 = blockElem L hsum B 0 (by omega)) ∨
          (p.1.1 = blockElem L hsum B 0 (by omega) ∧ p.1.2 = blockElem L hsum A (rankOf L hsum p.1.1) (by omega)) :=
        Or.inl ⟨hx1, hx2.trans (blockElem_congr L hsum hr2 (by omega) rfl hr20)⟩
      rcases projW_colVec_double_singleton hn L hsum A B hAB hA2 hB1 (rankOf L hsum p.1.1) (by omega) p hp_or with
        ⟨sgn, hsgn, hproj⟩
      rw [hproj, pairDot_smul_left, pairDot_smul_left]
      calc (sgn * (2 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) * pairDot (gVec n) u *
            ((sgn * (2 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) * pairDot (gVec n) v)
          = (sgn * sgn) * (NLW ^ 2 * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2) *
              pairDot (gVec n) u * pairDot (gVec n) v := by ring
        _ = _ := by rw [hsgn, one_mul]
    · rw [ite_eq_right (by intro h; rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)]
      by_cases hreq : rankOf L hsum p.1.1 = rankOf L hsum p.1.2
      · rw [ite_eq_right (fun h => h.2.2.2 hreq)]
        have hlt_b : blockElem L hsum A (rankOf L hsum p.1.1) hr1 < blockElem L hsum B (rankOf L hsum p.1.1) (by omega) := by
          have h2 : p.1.2 = blockElem L hsum B (rankOf L hsum p.1.1) (by omega) :=
            hx2.trans (blockElem_congr L hsum hr2 (by omega) rfl hreq.symm)
          rw [← hx1, ← h2]; exact p.2
        have hp_eq : p = ⟨(blockElem L hsum A (rankOf L hsum p.1.1) hr1, blockElem L hsum B (rankOf L hsum p.1.1) (by omega)), hlt_b⟩ := by
          apply Subtype.ext; apply Prod.ext
          · exact hx1
          · exact hx2.trans (blockElem_congr L hsum hr2 (by omega) rfl hreq.symm)
        rw [hp_eq, colVec_equal_size_same_rank L hsum A B hAB (by omega) (rankOf L hsum p.1.1) hr1 (by omega) hlt_b]
        simp [pairDot]
      · rw [ite_eq_left ⟨hAB, hA2, hB2, hreq⟩]
        have hn4 : 4 ≤ n := by
          have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by
            simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
          have h1 := Finset.sum_le_sum_of_subset (f := fun C : Fin L.length => L[C.val])
            (show ({A, B} : Finset (Fin L.length)) ⊆ Finset.univ from Finset.subset_univ _)
          rw [Finset.sum_pair hAB, hA2, hB2, hsumL] at h1; exact h1
        have hcases : (rankOf L hsum p.1.1 = 0 ∧ rankOf L hsum p.1.2 = 1) ∨
            (rankOf L hsum p.1.1 = 1 ∧ rankOf L hsum p.1.2 = 0) := by omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · have hp_or : (p.1.1 = blockElem L hsum A 0 (by omega) ∧ p.1.2 = blockElem L hsum B 1 (by omega)) ∨
              (p.1.1 = blockElem L hsum B 1 (by omega) ∧ p.1.2 = blockElem L hsum A 0 (by omega)) :=
            Or.inl ⟨hx1.trans (blockElem_congr L hsum hr1 (by omega) rfl h0),
                    hx2.trans (blockElem_congr L hsum hr2 (by omega) rfl h1)⟩
          rcases projW_colVec_two_doubles_opp hn4 L hsum A B hAB hA2 hB2 p hp_or with ⟨sgn, hsgn, hproj⟩
          rw [hproj, pairDot_smul_left, pairDot_smul_left]
          calc (sgn * (4 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) * pairDot (gVec n) u *
                ((sgn * (4 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) * pairDot (gVec n) v)
              = (sgn * sgn) * (NLW ^ 2 * (4 * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2)) *
                  pairDot (gVec n) u * pairDot (gVec n) v := by ring
            _ = _ := by rw [hsgn, one_mul]
        · have hp_or : (p.1.1 = blockElem L hsum B 0 (by omega) ∧ p.1.2 = blockElem L hsum A 1 (by omega)) ∨
              (p.1.1 = blockElem L hsum A 1 (by omega) ∧ p.1.2 = blockElem L hsum B 0 (by omega)) :=
            Or.inr ⟨hx1.trans (blockElem_congr L hsum hr1 (by omega) rfl h1),
                    hx2.trans (blockElem_congr L hsum hr2 (by omega) rfl h0)⟩
          rcases projW_colVec_two_doubles_opp hn4 L hsum B A (Ne.symm hAB) hB2 hA2 p hp_or with ⟨sgn, hsgn, hproj⟩
          rw [hproj, pairDot_smul_left, pairDot_smul_left]
          calc (sgn * (4 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) * pairDot (gVec n) u *
                ((sgn * (4 * NLW / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) * pairDot (gVec n) v)
              = (sgn * sgn) * (NLW ^ 2 * (4 * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2)) *
                  pairDot (gVec n) u * pairDot (gVec n) v := by ring
            _ = _ := by rw [hsgn, one_mul]

lemma small_blocks_cards {n : ℕ} (L : List ℕ) (hsum : L.sum = n) :
    let S := (Finset.univ : Finset (PairIdx n)).filter
      (fun p => L[(blockOf L hsum p.1.1).val] ≤ 2 ∧ L[(blockOf L hsum p.1.2).val] ≤ 2)
    let k := (Finset.univ.filter (fun B : Fin L.length => L[B.val] = 2)).card
    let m := (Finset.univ.filter (fun B : Fin L.length => L[B.val] = 1)).card
    (S.filter (fun p => blockOf L hsum p.1.1 = blockOf L hsum p.1.2 ∧ L[(blockOf L hsum p.1.1).val] = 2)).card = k ∧
    (S.filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
      ((L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 1) ∨
       (L[(blockOf L hsum p.1.1).val] = 1 ∧ L[(blockOf L hsum p.1.2).val] = 2)))).card = 2 * k * m ∧
    (S.filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
      L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 2 ∧
      rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2)).card = k * (k - 1) := by
  intro S k m
  let Dbs := Finset.univ.filter (fun B : Fin L.length => L[B.val] = 2)
  let Sgs := Finset.univ.filter (fun B : Fin L.length => L[B.val] = 1)
  have hc1_card : (S.filter (fun p => blockOf L hsum p.1.1 = blockOf L hsum p.1.2 ∧ L[(blockOf L hsum p.1.1).val] = 2)).card = k := by
    refine Finset.card_bij (fun p _ => blockOf L hsum p.1.1) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
    · intro p₁ hp₁ p₂ hp₂ hblk
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      have huniq : ∀ (p : PairIdx n) (hpeq : blockOf L hsum p.1.1 = blockOf L hsum p.1.2)
            (hp2 : L[(blockOf L hsum p.1.1).val] = 2),
          p.1.1 = blockElem L hsum (blockOf L hsum p.1.1) 0 (by omega) ∧
          p.1.2 = blockElem L hsum (blockOf L hsum p.1.1) 1 (by omega) := by
        intro p hpeq hp2
        rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1, hx1⟩
        rcases rankOf_lt_and_eq L hsum p.1.2 with ⟨hr2, hx2⟩
        have hr2' : rankOf L hsum p.1.2 < L[(blockOf L hsum p.1.1).val] := by
          have hlen : L[(blockOf L hsum p.1.2).val] = L[(blockOf L hsum p.1.1).val] :=
            congrArg (fun c : Fin L.length => L[c.val]) hpeq.symm
          rw [← hlen]; exact hr2
        have h2' : p.1.2 = blockElem L hsum (blockOf L hsum p.1.1) (rankOf L hsum p.1.2) hr2' :=
          hx2.trans (blockElem_congr L hsum hr2 hr2' hpeq.symm rfl)
        have hlt_r : rankOf L hsum p.1.1 < rankOf L hsum p.1.2 := by
          have hbe : blockElem L hsum (blockOf L hsum p.1.1) (rankOf L hsum p.1.1) hr1 <
              blockElem L hsum (blockOf L hsum p.1.1) (rankOf L hsum p.1.2) hr2' := by
            rw [← hx1, ← h2']; exact p.2
          exact (blockElem_lt_iff L hsum _ hr1 hr2').mp hbe
        have h0 : rankOf L hsum p.1.1 = 0 := by omega
        have h1' : rankOf L hsum p.1.2 = 1 := by omega
        exact ⟨hx1.trans (blockElem_congr L hsum hr1 (by omega) rfl h0),
               hx2.trans (blockElem_congr L hsum hr2 (by omega) hpeq.symm h1')⟩
      have hu1 := huniq p₁ h1.1 h1.2; have hu2 := huniq p₂ h2.1 h2.2
      apply Subtype.ext; apply Prod.ext
      · exact hu1.1.trans ((blockElem_congr L hsum (by omega) (by omega) hblk rfl).trans hu2.1.symm)
      · exact hu1.2.trans ((blockElem_congr L hsum (by omega) (by omega) hblk rfl).trans hu2.2.symm)
    · intro A hA
      have hA2 : L[A.val] = 2 := (Finset.mem_filter.mp hA).2
      let p : PairIdx n := ⟨(blockElem L hsum A 0 (by omega), blockElem L hsum A 1 (by omega)),
        blockElem_strictMono L hsum A (by omega) (by omega) (by omega)⟩
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_⟩,
        blockOf_blockElem L hsum A 0 (by omega)⟩
      · rw [get_blockOf_blockElem]; omega
      · rw [get_blockOf_blockElem]; omega
      · rw [blockOf_blockElem, blockOf_blockElem]
      · rw [get_blockOf_blockElem]; exact hA2
  have hc2_card : (S.filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
      ((L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 1) ∨
       (L[(blockOf L hsum p.1.1).val] = 1 ∧ L[(blockOf L hsum p.1.2).val] = 2)))).card = 2 * k * m := by
    have hcard_rhs : (Dbs ×ˢ Sgs ×ˢ (Finset.univ : Finset (Fin 2))).card = 2 * k * m := by
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
    rw [← hcard_rhs]
    refine Finset.card_bij
      (fun p hp =>
        if h1 : L[(blockOf L hsum p.1.1).val] = 2 then
          (blockOf L hsum p.1.1, blockOf L hsum p.1.2, ⟨rankOf L hsum p.1.1, by
            have := (rankOf_lt_and_eq L hsum p.1.1).1; omega⟩)
        else
          (blockOf L hsum p.1.2, blockOf L hsum p.1.1, ⟨rankOf L hsum p.1.2, by
            have h := (Finset.mem_filter.mp hp).2.2
            have := (rankOf_lt_and_eq L hsum p.1.2).1; omega⟩)) ?_ ?_ ?_
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [dite_eq_left h1]
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, Finset.mem_univ _⟩⟩
      · rw [dite_eq_right (by omega)]
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_univ _⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hset : ∀ (p : PairIdx n) (hp : p ∈ S.filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
            ((L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 1) ∨
             (L[(blockOf L hsum p.1.1).val] = 1 ∧ L[(blockOf L hsum p.1.2).val] = 2))))
          (A B : Fin L.length) (r : Fin 2),
          (if h1 : L[(blockOf L hsum p.1.1).val] = 2 then
            (blockOf L hsum p.1.1, blockOf L hsum p.1.2, (⟨rankOf L hsum p.1.1, by have := (rankOf_lt_and_eq L hsum p.1.1).1; omega⟩ : Fin 2))
           else
            (blockOf L hsum p.1.2, blockOf L hsum p.1.1, (⟨rankOf L hsum p.1.2, by
              have h := (Finset.mem_filter.mp hp).2.2; have := (rankOf_lt_and_eq L hsum p.1.2).1; omega⟩ : Fin 2))) = (A, B, r) →
          ∃ (hA2 : L[A.val] = 2) (hB1 : L[B.val] = 1),
            ({p.1.1, p.1.2} : Finset (Fin n)) = {blockElem L hsum A r.val (by omega), blockElem L hsum B 0 (by omega)} := by
        intro p hp A B r hval
        have h := (Finset.mem_filter.mp hp).2
        rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1, hx1⟩
        rcases rankOf_lt_and_eq L hsum p.1.2 with ⟨hr2, hx2⟩
        rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [dite_eq_left h1] at hval
          have hAeq : blockOf L hsum p.1.1 = A := congrArg Prod.fst hval
          have hBeq : blockOf L hsum p.1.2 = B := congrArg (fun x => x.2.1) hval
          have hreq : rankOf L hsum p.1.1 = r.val := congrArg (fun x => x.2.2.val) hval
          have hA2 : L[A.val] = 2 := (congrArg (fun c : Fin L.length => L[c.val]) hAeq.symm).trans h1
          have hB1 : L[B.val] = 1 := (congrArg (fun c : Fin L.length => L[c.val]) hBeq.symm).trans h2
          refine ⟨hA2, hB1, ?_⟩
          have hr20 : rankOf L hsum p.1.2 = 0 := by omega
          rw [hx1.trans (blockElem_congr L hsum hr1 (by omega) hAeq hreq),
              hx2.trans (blockElem_congr L hsum hr2 (by omega) hBeq hr20)]
        · rw [dite_eq_right (by omega)] at hval
          have hAeq : blockOf L hsum p.1.2 = A := congrArg Prod.fst hval
          have hBeq : blockOf L hsum p.1.1 = B := congrArg (fun x => x.2.1) hval
          have hreq : rankOf L hsum p.1.2 = r.val := congrArg (fun x => x.2.2.val) hval
          have hA2 : L[A.val] = 2 := (congrArg (fun c : Fin L.length => L[c.val]) hAeq.symm).trans h2
          have hB1 : L[B.val] = 1 := (congrArg (fun c : Fin L.length => L[c.val]) hBeq.symm).trans h1
          refine ⟨hA2, hB1, ?_⟩
          have hr10 : rankOf L hsum p.1.1 = 0 := by omega
          rw [hx1.trans (blockElem_congr L hsum hr1 (by omega) hBeq hr10),
              hx2.trans (blockElem_congr L hsum hr2 (by omega) hAeq hreq), Finset.pair_comm]
      rcases hset p₁ hp₁ _ _ _ rfl with ⟨hA2, hB1, hs1⟩
      rcases hset p₂ hp₂ _ _ _ heq.symm with ⟨_, _, hs2⟩
      have hpair_eq : ({p₁.1.1, p₁.1.2} : Finset (Fin n)) = {p₂.1.1, p₂.1.2} := hs1.trans hs2.symm
      have h1_mem : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := hpair_eq ▸ Finset.mem_insert_self _ _
      have h2_mem : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1_mem h2_mem
      apply Subtype.ext; apply Prod.ext
      · rcases h1_mem with h1 | h1
        · exact h1
        · exfalso; rcases h2_mem with h2 | h2
          · exact lt_asymm p₁.2 (h1.symm ▸ h2.symm ▸ p₂.2)
          · exact ne_of_lt p₁.2 (h1.trans h2.symm)
      · rcases h2_mem with h2 | h2
        · exfalso; rcases h1_mem with h1 | h1
          · exact ne_of_lt p₁.2 (h1.trans h2.symm)
          · exact lt_asymm p₁.2 (h1.symm ▸ h2.symm ▸ p₂.2)
        · exact h2
    · intro ⟨A, B, r⟩ hABr
      rcases Finset.mem_product.mp hABr with ⟨hA, hBr⟩
      rcases Finset.mem_product.mp hBr with ⟨hB, _⟩
      have hA2 : L[A.val] = 2 := (Finset.mem_filter.mp hA).2
      have hB1 : L[B.val] = 1 := (Finset.mem_filter.mp hB).2
      have hAB : A ≠ B := fun h => by rw [h] at hA2; omega
      let x := blockElem L hsum A r.val (by omega)
      let y := blockElem L hsum B 0 (by omega)
      have hxy : x ≠ y := blockElem_ne_of_block_ne L hsum hAB (by omega) (by omega)
      have hrx : rankOf L hsum x = r.val := rankOf_blockElem L hsum A r.val (by omega)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · refine ⟨⟨(x, y), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · rw [get_blockOf_blockElem]; omega
        · rw [get_blockOf_blockElem]; omega
        · rw [blockOf_blockElem, blockOf_blockElem]; exact hAB
        · left; rw [get_blockOf_blockElem, get_blockOf_blockElem]; exact ⟨hA2, hB1⟩
        · dsimp only [x, y]
          simp only [hA2, ↓reduceDIte, blockOf_blockElem]
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext hrx))
      · refine ⟨⟨(y, x), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · rw [get_blockOf_blockElem]; omega
        · rw [get_blockOf_blockElem]; omega
        · rw [blockOf_blockElem, blockOf_blockElem]; exact hAB.symm
        · right; rw [get_blockOf_blockElem, get_blockOf_blockElem]; exact ⟨hB1, hA2⟩
        · dsimp only [x, y]
          simp only [hB1, show ¬ (1 = 2) by omega, ↓reduceDIte, blockOf_blockElem]
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext hrx))
  have hc3_card : (S.filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
      L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 2 ∧ rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2)).card =
      k * (k - 1) := by
    let Off := (Dbs ×ˢ Dbs).filter (fun AB => AB.1 ≠ AB.2)
    have hOff_card : Off.card = k * (k - 1) := by
      have hdiag : (Dbs ×ˢ Dbs) = Off ∪ Dbs.image (fun A => (A, A)) := by
        ext ⟨A, B⟩; simp only [Off, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hA, hB⟩; by_cases h : A = B
          · right; exact ⟨A, hA, rfl, h⟩
          · left; exact ⟨⟨hA, hB⟩, h⟩
        · rintro (⟨h, _⟩ | ⟨A', hA', rfl, rfl⟩)
          · exact h
          · exact ⟨hA', hA'⟩
      have hd : Disjoint Off (Dbs.image (fun A => (A, A))) := by
        rw [Finset.disjoint_left]; intro ⟨A, B⟩ h1 h2
        rcases Finset.mem_image.mp h2 with ⟨A', _, heq⟩
        exact (Finset.mem_filter.mp h1).2 ((congrArg Prod.fst heq).symm.trans (congrArg Prod.snd heq))
      have hc := congrArg Finset.card hdiag
      rw [Finset.card_product, Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)] at hc
      have hmul : k * k = k * (k - 1) + k := by
        cases k with
        | zero => simp
        | succ k' => simp [Nat.mul_succ]
      change k * k = Off.card + k at hc
      omega
    rw [← hOff_card]
    refine Finset.card_bij
      (fun p _ => if rankOf L hsum p.1.1 = 0 then (blockOf L hsum p.1.1, blockOf L hsum p.1.2)
                  else (blockOf L hsum p.1.2, blockOf L hsum p.1.1)) ?_ ?_ ?_
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      by_cases h0 : rankOf L hsum p.1.1 = 0
      · rw [ite_eq_left h0]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2.1⟩⟩, h.1⟩
      · rw [ite_eq_right h0]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩⟩, Ne.symm h.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hset : ∀ p, p ∈ S.filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
            L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 2 ∧ rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2) →
          ∀ (A B : Fin L.length),
          (if rankOf L hsum p.1.1 = 0 then (blockOf L hsum p.1.1, blockOf L hsum p.1.2)
           else (blockOf L hsum p.1.2, blockOf L hsum p.1.1)) = (A, B) →
          ∃ (hA2 : L[A.val] = 2) (hB2 : L[B.val] = 2),
            ({p.1.1, p.1.2} : Finset (Fin n)) = {blockElem L hsum A 0 (by omega), blockElem L hsum B 1 (by omega)} := by
        intro p hp A B hval
        have h := (Finset.mem_filter.mp hp).2
        rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1, hx1⟩
        rcases rankOf_lt_and_eq L hsum p.1.2 with ⟨hr2, hx2⟩
        by_cases h0 : rankOf L hsum p.1.1 = 0
        · rw [ite_eq_left h0] at hval
          have hAeq : blockOf L hsum p.1.1 = A := congrArg Prod.fst hval
          have hBeq : blockOf L hsum p.1.2 = B := congrArg Prod.snd hval
          have h1 : rankOf L hsum p.1.2 = 1 := by omega
          have hA2 : L[A.val] = 2 := (congrArg (fun c : Fin L.length => L[c.val]) hAeq.symm).trans h.2.1
          have hB2 : L[B.val] = 2 := (congrArg (fun c : Fin L.length => L[c.val]) hBeq.symm).trans h.2.2.1
          refine ⟨hA2, hB2, ?_⟩
          have hp1_eq : p.1.1 = blockElem L hsum A 0 (by omega) :=
            hx1.trans (blockElem_congr L hsum hr1 (by omega) hAeq h0)
          have hp2_eq : p.1.2 = blockElem L hsum B 1 (by omega) :=
            hx2.trans (blockElem_congr L hsum hr2 (by omega) hBeq h1)
          exact congrArg₂ (fun x y => ({x, y} : Finset (Fin n))) hp1_eq hp2_eq
        · rw [ite_eq_right h0] at hval
          have hAeq : blockOf L hsum p.1.2 = A := congrArg Prod.fst hval
          have hBeq : blockOf L hsum p.1.1 = B := congrArg Prod.snd hval
          have h1 : rankOf L hsum p.1.1 = 1 := by omega
          have h0' : rankOf L hsum p.1.2 = 0 := by omega
          have hA2 : L[A.val] = 2 := (congrArg (fun c : Fin L.length => L[c.val]) hAeq.symm).trans h.2.2.1
          have hB2 : L[B.val] = 2 := (congrArg (fun c : Fin L.length => L[c.val]) hBeq.symm).trans h.2.1
          refine ⟨hA2, hB2, ?_⟩
          have hp1_eq : p.1.1 = blockElem L hsum B 1 (by omega) :=
            hx1.trans (blockElem_congr L hsum hr1 (by omega) hBeq h1)
          have hp2_eq : p.1.2 = blockElem L hsum A 0 (by omega) :=
            hx2.trans (blockElem_congr L hsum hr2 (by omega) hAeq h0')
          rw [Finset.pair_comm]
          exact congrArg₂ (fun x y => ({x, y} : Finset (Fin n))) hp2_eq hp1_eq
      rcases hset p₁ hp₁ _ _ rfl with ⟨_, _, hs1⟩
      rcases hset p₂ hp₂ _ _ heq.symm with ⟨_, _, hs2⟩
      have hpair_eq : ({p₁.1.1, p₁.1.2} : Finset (Fin n)) = {p₂.1.1, p₂.1.2} := hs1.trans hs2.symm
      have h1_mem : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := hpair_eq ▸ Finset.mem_insert_self _ _
      have h2_mem : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1_mem h2_mem
      apply Subtype.ext; apply Prod.ext
      · rcases h1_mem with h1 | h1
        · exact h1
        · exfalso; rcases h2_mem with h2 | h2
          · exact lt_asymm p₁.2 (h1.symm ▸ h2.symm ▸ p₂.2)
          · exact ne_of_lt p₁.2 (h1.trans h2.symm)
      · rcases h2_mem with h2 | h2
        · exfalso; rcases h1_mem with h1 | h1
          · exact ne_of_lt p₁.2 (h1.trans h2.symm)
          · exact lt_asymm p₁.2 (h1.symm ▸ h2.symm ▸ p₂.2)
        · exact h2
    · intro ⟨A, B⟩ hABm
      rcases Finset.mem_filter.mp hABm with ⟨hprod, hAB⟩
      dsimp only at hAB
      rcases Finset.mem_product.mp hprod with ⟨hA, hB⟩
      dsimp only at hA hB
      have hA2 : L[A.val] = 2 := (Finset.mem_filter.mp hA).2
      have hB2 : L[B.val] = 2 := (Finset.mem_filter.mp hB).2
      let x := blockElem L hsum A 0 (by omega)
      let y := blockElem L hsum B 1 (by omega)
      have hxy : x ≠ y := blockElem_ne_of_block_ne L hsum hAB (by omega) (by omega)
      have hrx : rankOf L hsum x = 0 := rankOf_blockElem L hsum A 0 (by omega)
      have hry : rankOf L hsum y = 1 := rankOf_blockElem L hsum B 1 (by omega)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · refine ⟨⟨(x, y), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [get_blockOf_blockElem]; omega
        · rw [get_blockOf_blockElem]; omega
        · rw [blockOf_blockElem, blockOf_blockElem]; exact hAB
        · rw [get_blockOf_blockElem]; exact hA2
        · rw [get_blockOf_blockElem]; exact hB2
        · rw [hrx, hry]; omega
        · dsimp only; rw [hrx, ite_eq_left rfl, blockOf_blockElem, blockOf_blockElem]
      · refine ⟨⟨(y, x), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [get_blockOf_blockElem]; omega
        · rw [get_blockOf_blockElem]; omega
        · rw [blockOf_blockElem, blockOf_blockElem]; exact Ne.symm hAB
        · rw [get_blockOf_blockElem]; exact hB2
        · rw [get_blockOf_blockElem]; exact hA2
        · rw [hrx, hry]; omega
        · dsimp only; rw [hry, ite_eq_right (by omega), blockOf_blockElem, blockOf_blockElem]
  exact ⟨hc1_card, hc2_card, hc3_card⟩

/-- Unified bilinear sum over all token pairs `p : PairIdx n` whose endpoints lie in blocks
of size at most 2 (i.e., `k` doubles and `m` singletons). -/
lemma sum_projW_colVec_small_blocks {n : ℕ} (hn : 3 ≤ n) (L : List ℕ) (hsum : L.sum = n)
    (u v : PairVec n) :
    let k := (Finset.univ.filter (fun B : Fin L.length => L[B.val] = 2)).card
    let m := (Finset.univ.filter (fun B : Fin L.length => L[B.val] = 1)).card
    let NLW : ℝ := (Fintype.card (LabeledWord L hsum) : ℝ)
    let C' : ℝ := 2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
    let D' : ℝ := 2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))
    (∑ p ∈ (Finset.univ : Finset (PairIdx n)).filter
        (fun p => L[(blockOf L hsum p.1.1).val] ≤ 2 ∧ L[(blockOf L hsum p.1.2).val] ≤ 2),
      pairDot (projW n (colVec L hsum (-1) p)) u * pairDot (projW n (colVec L hsum (-1) p)) v) =
      (NLW ^ 2 * ((k : ℝ) * C' ^ 2 + 2 * (k : ℝ) * (m : ℝ) * D' ^ 2 + 4 * (k : ℝ) * ((k : ℝ) - 1) * D' ^ 2)) *
        pairDot (gVec n) u * pairDot (gVec n) v := by
  intro k m NLW C' D'
  let S := (Finset.univ : Finset (PairIdx n)).filter
    (fun p => L[(blockOf L hsum p.1.1).val] ≤ 2 ∧ L[(blockOf L hsum p.1.2).val] ≤ 2)
  let c_val : PairIdx n → ℝ := smallBlocksCVal L hsum
  have hterm : ∀ p ∈ S,
      pairDot (projW n (colVec L hsum (-1) p)) u * pairDot (projW n (colVec L hsum (-1) p)) v =
      (NLW ^ 2 * c_val p) * pairDot (gVec n) u * pairDot (gVec n) v := by
    intro p hp
    have hp_le := (Finset.mem_filter.mp hp).2
    exact small_blocks_term_eval hn L hsum u v p hp_le.1 hp_le.2
  rw [Finset.sum_congr rfl hterm]
  have hfactor :
      (∑ p ∈ S, (NLW ^ 2 * c_val p) * pairDot (gVec n) u * pairDot (gVec n) v) =
      (NLW ^ 2 * ∑ p ∈ S, c_val p) * pairDot (gVec n) u * pairDot (gVec n) v := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hfactor]
  congr 3
  rcases small_blocks_cards L hsum with ⟨hc1_card, hc2_card, hc3_card⟩
  have hsum_c : (∑ p ∈ S, c_val p) =
      (S.filter (fun p => blockOf L hsum p.1.1 = blockOf L hsum p.1.2 ∧ L[(blockOf L hsum p.1.1).val] = 2)).card * C' ^ 2 +
      (S.filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
        ((L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 1) ∨
         (L[(blockOf L hsum p.1.1).val] = 1 ∧ L[(blockOf L hsum p.1.2).val] = 2)))).card * D' ^ 2 +
      (S.filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
        L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 2 ∧ rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2)).card * (4 * D' ^ 2) := by
    have hrew : ∀ p ∈ S, c_val p =
        (if blockOf L hsum p.1.1 = blockOf L hsum p.1.2 ∧ L[(blockOf L hsum p.1.1).val] = 2 then C' ^ 2 else 0) +
        (if blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
            ((L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 1) ∨
             (L[(blockOf L hsum p.1.1).val] = 1 ∧ L[(blockOf L hsum p.1.2).val] = 2)) then D' ^ 2 else 0) +
        (if blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
            L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 2 ∧
            rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2 then 4 * D' ^ 2 else 0) := by
      intro p _; dsimp only [c_val, smallBlocksCVal, C', D']
      by_cases h1 : blockOf L hsum p.1.1 = blockOf L hsum p.1.2 ∧ L[(blockOf L hsum p.1.1).val] = 2
      · have hn2 : ¬ (blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
            ((L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 1) ∨
             (L[(blockOf L hsum p.1.1).val] = 1 ∧ L[(blockOf L hsum p.1.2).val] = 2))) := fun h => h.1 h1.1
        have hn3 : ¬ (blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
            L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 2 ∧
            rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2) := fun h => h.1 h1.1
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right hn2, ite_eq_right hn3]; ring
      · by_cases h2 : blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
            ((L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 1) ∨
             (L[(blockOf L hsum p.1.1).val] = 1 ∧ L[(blockOf L hsum p.1.2).val] = 2))
        · have hn3 : ¬ (blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
              L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 2 ∧
              rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2) := by
            intro h3; rcases h2.2 with ⟨_, hB1⟩ | ⟨hA1, _⟩ <;> [have := h3.2.2.1; have := h3.2.1] <;> omega
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_right hn3]; ring
        · by_cases h3 : blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 ∧
              L[(blockOf L hsum p.1.1).val] = 2 ∧ L[(blockOf L hsum p.1.2).val] = 2 ∧
              rankOf L hsum p.1.1 ≠ rankOf L hsum p.1.2
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h1, ite_eq_right h2]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  rw [hsum_c, hc1_card, hc2_card, hc3_card]
  have hk_mul : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    cases k with
    | zero => simp
    | succ k' => push_cast; ring
  rw [hk_mul]; push_cast; ring

/-! ## Section 2: Proposition 6 (`prop_matching_spectrum_W`) -/

lemma list_eq_of_perm_of_pairwise_ge :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: t₁, b :: t₂, hp, h₁, h₂ => by
      have hab : a = b := by
        have ha_mem : a ∈ b :: t₂ := hp.subset (List.mem_cons_self ..)
        have hb_mem : b ∈ a :: t₁ := hp.symm.subset (List.mem_cons_self ..)
        have hle1 : b ≤ a := by
          rcases List.mem_cons.mp hb_mem with rfl | hmem
          · exact le_rfl
          · exact List.rel_of_pairwise_cons h₁ hmem
        have hle2 : a ≤ b := by
          rcases List.mem_cons.mp ha_mem with rfl | hmem
          · exact le_rfl
          · exact List.rel_of_pairwise_cons h₂ hmem
        omega
      subst hab
      congr 1
      exact list_eq_of_perm_of_pairwise_ge ((List.perm_cons a).mp hp)
        (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2

lemma card_filter_getElem_eq (L : List ℕ) (x : ℕ) :
    (Finset.univ.filter (fun B : Fin L.length => L[B.val] = x)).card = L.count x := by
  induction L with
  | nil => simp
  | cons a t ih =>
      rw [List.count_cons]
      have hcard : (Finset.univ.filter (fun B : Fin (a :: t).length => (a :: t)[B.val] = x)).card =
          (if a = x then 1 else 0) + (Finset.univ.filter (fun B : Fin t.length => t[B.val] = x)).card := by
        rw [Finset.card_filter, Finset.card_filter]
        change (∑ i : Fin (t.length + 1), if (a :: t)[i.val] = x then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]; rfl
      rw [hcard, ih]
      by_cases hax : a = x <;> simp [hax, add_comm]

lemma prod_getElem_eq_map_prod (L : List ℕ) (f : ℕ → ℕ) :
    (∏ B : Fin L.length, f L[B.val]) = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
      change (∏ B : Fin (t.length + 1), f (a :: t)[B.val]) = _
      rw [Fin.prod_univ_succ]
      simp [ih]

/-- Exact `sortedParts` and `D_factor` for `matchingPartition n k hk`. -/
lemma sortedParts_matchingPartition {n k : ℕ} (hk : 2 * k ≤ n) :
    sortedParts (matchingPartition n k hk) = List.replicate k 2 ++ List.replicate (n - 2 * k) 1 := by
  have hperm : (sortedParts (matchingPartition n k hk)).Perm
      (List.replicate k 2 ++ List.replicate (n - 2 * k) 1) := by
    rw [← Multiset.coe_eq_coe, sortedParts_coe]
    dsimp only [matchingPartition]
    rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
  have hpw : (List.replicate k 2 ++ List.replicate (n - 2 * k) 1).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
            List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro a ha b hb
    rw [List.mem_replicate] at ha hb; omega
  exact list_eq_of_perm_of_pairwise_ge hperm (sortedParts_pairwise _) hpw

lemma D_factor_matchingPartition {n k : ℕ} (hk : 2 * k ≤ n) :
    D_factor (matchingPartition n k hk) = k.factorial * (n - 2 * k).factorial := by
  unfold D_factor
  change ∏ b ∈ (Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1).toFinset,
      ((Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1).count b).factorial = _
  by_cases hk0 : k = 0 <;> by_cases hm0 : n - 2 * k = 0
  · have hn0 : n = 0 := by omega
    simp [hk0, hn0]
  · have hn_ne : n ≠ 0 := by omega
    have hfs : (Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1).toFinset = {1} := by
      ext x; simp [hk0, hn_ne]
    rw [hfs, Finset.prod_singleton, hk0]; simp
  · have hfs : (Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1).toFinset = {2} := by
      ext x; simp [hk0, hm0]
    rw [hfs, Finset.prod_singleton, hm0]; simp
  · have hfs : (Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1).toFinset = {2, 1} := by
      ext x; simp [hk0, hm0]
    rw [hfs, Finset.prod_pair (by omega)]
    simp [Multiset.count_replicate]

/-- **Proposition 6 (`prop:matching`)**: On `W_n`, `nu_{(2^k, 1^m)}` (`n ≥ 3, 1 ≤ k, 2k ≤ n`)
has rank one, image spanned by `gVec n`, and unique nonzero eigenvalue
`n! * (n - 2)! / (6 * 4^(k - 1) * (k - 1)! * m!)`. -/
theorem prop_matching_spectrum_W {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    let lam := matchingPartition n k hk
    let m := n - 2 * k
    let eig : ℝ := ((n.factorial : ℝ) * ((n - 2).factorial : ℝ)) /
      (6 * (4 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℕ) : ℝ) * (m.factorial : ℝ))
    (∀ v : PairVec n, isInW v →
      A_op n (-1) (by norm_num) lam v = (eig * pairDot (gVec n) v / pairDot (gVec n) (gVec n)) • gVec n) ∧
    A_op n (-1) (by norm_num) lam (gVec n) = eig • gVec n := by
  intro lam m eig
  let L := sortedParts lam
  let hsum := sortedParts_sum lam
  have hL_eq : L = List.replicate k 2 ++ List.replicate m 1 := sortedParts_matchingPartition hk
  have hD_eq : D_factor lam = k.factorial * m.factorial := D_factor_matchingPartition hk
  -- Every block of `L` has size `≤ 2`, with `k` doubles and `m` singletons!
  have hall_le2 : ∀ B : Fin L.length, L[B.val] ≤ 2 := by
    intro B
    have hmem : L[B.val] ∈ List.replicate k 2 ++ List.replicate m 1 :=
      hL_eq ▸ List.getElem_mem B.isLt
    rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hmem
    rcases hmem with ⟨_, h2⟩ | ⟨_, h1⟩ <;> omega
  have hcount2 : (Finset.univ.filter (fun B : Fin L.length => L[B.val] = 2)).card = k := by
    rw [card_filter_getElem_eq, hL_eq, List.count_append, List.count_replicate_self, List.count_replicate]
    simp
  have hcount1 : (Finset.univ.filter (fun B : Fin L.length => L[B.val] = 1)).card = m := by
    rw [card_filter_getElem_eq, hL_eq, List.count_append, List.count_replicate, List.count_replicate_self]
    simp
  -- Compute `|LW| * 2^k = n!`!
  have hLW_eq : (Fintype.card (LabeledWord L hsum) : ℝ) = (n.factorial : ℝ) / (2 : ℝ) ^ k := by
    have hc := card_labeledWord_mul_prod_fact L hsum
    have hprod : (∏ B : Fin L.length, (L[B.val]).factorial) = 2 ^ k := by
      rw [prod_getElem_eq_map_prod L Nat.factorial, hL_eq, List.map_append, List.prod_append,
          List.map_replicate, List.map_replicate, List.prod_replicate, List.prod_replicate]
      norm_num
    rw [hprod] at hc
    have hcast : (Fintype.card (LabeledWord L hsum) : ℝ) * (2 : ℝ) ^ k = (n.factorial : ℝ) := by
      exact_mod_cast hc
    have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2ne]; linarith
  -- Compute the scalar factor for `pairDot u (A_op lam v)` on `W_n`!
  have hbilin : ∀ u v : PairVec n, isInW u → isInW v →
      pairDot u (A_op n (-1) (by norm_num) lam v) =
        (eig / pairDot (gVec n) (gVec n)) * pairDot (gVec n) u * pairDot (gVec n) v := by
    intro u v hu hv
    have hA := pairDot_A_op_W_eq_sum_projW_colVec (by omega) lam hu hv
    have hfilt : (Finset.univ : Finset (PairIdx n)).filter
        (fun p => L[(blockOf L hsum p.1.1).val] ≤ 2 ∧ L[(blockOf L hsum p.1.2).val] ≤ 2) = Finset.univ := by
      ext p; simp [hall_le2]
    have hsm := sum_projW_colVec_small_blocks hn L hsum u v
    rw [hfilt, hcount2, hcount1] at hsm
    rw [hsm] at hA
    -- Simplify the scalar coefficient!
    have hg_sq : pairDot (gVec n) (gVec n) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := pairDot_gVec_self (by omega)
    have hD_ne : (D_factor lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (D_factor_pos lam))
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h : (n - 1) + 1 = n := by omega
      have hr : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h
      linarith
    have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      have h : (n - 2) + 2 = n := by omega
      have hr : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast h
      linarith
    have hm_eq : (m : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
      have h : m + 2 * k = n := by omega
      have hr : (m : ℝ) + 2 * (k : ℝ) = (n : ℝ) := by exact_mod_cast h
      linarith
    have hfk : (k.factorial : ℝ) = (k : ℝ) * (((k - 1).factorial : ℕ) : ℝ) := by
      have h := (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      exact_mod_cast h
    have hfn : (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
      have h1 := (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
      have h2 := (Nat.mul_factorial_pred (n := n - 1) (by omega)).symm
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub] at h2
      have h3 : n.factorial = n * (n - 1) * (n - 2).factorial := by rw [h1, h2]; ring
      have hr : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by exact_mod_cast h3
      rwa [hsub1] at hr
    have hpow2 : ((2 : ℝ) ^ k) ^ 2 = 4 * (4 : ℝ) ^ (k - 1) := by
      have hk_s : k = (k - 1) + 1 := by omega
      rw [hk_s, pow_succ]; ring_nf; rw [show (2 : ℝ) ^ ((k - 1) * 2) = ((2 : ℝ) ^ 2) ^ (k - 1) by rw [mul_comm, pow_mul]]
      norm_num
    have hD_cast : (D_factor lam : ℝ) = (k.factorial : ℝ) * (m.factorial : ℝ) := by exact_mod_cast hD_eq
    have hcoeff_eq :
        ((Fintype.card (LabeledWord L hsum) : ℝ) ^ 2 *
          ((k : ℝ) * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) ^ 2 +
           2 * (k : ℝ) * (m : ℝ) * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2 +
           4 * (k : ℝ) * ((k : ℝ) - 1) * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2)) /
          (D_factor lam : ℝ) =
        eig / pairDot (gVec n) (gVec n) := by
      dsimp only [eig]
      rw [hg_sq, hD_cast, hLW_eq, div_pow, hpow2, hsub1, hsub2, hm_eq, hfk, hfn]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hk1f_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf_ne : (m.factorial : ℝ) ≠ 0 := by positivity
      have h4_ne : (4 : ℝ) ^ (k - 1) ≠ 0 := by positivity
      have hn1_ne' : (n : ℝ) - 1 ≠ 0 := by rw [← hsub1]; exact hn1_ne
      have hn2_ne' : (n : ℝ) - 2 ≠ 0 := by rw [← hsub2]; exact hn2_ne
      field_simp [hn_ne, hn1_ne', hn2_ne', hk_ne, hk1f_ne, hmf_ne, h4_ne]
      ring
    have hdiv : pairDot u (A_op n (-1) (by norm_num) lam v) =
        (((Fintype.card (LabeledWord L hsum) : ℝ) ^ 2 *
          ((k : ℝ) * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) ^ 2 +
           2 * (k : ℝ) * (m : ℝ) * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2 +
           4 * (k : ℝ) * ((k : ℝ) - 1) * (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) ^ 2)) /
          (D_factor lam : ℝ)) * pairDot (gVec n) u * pairDot (gVec n) v := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hD_ne]; linarith
    rw [hdiv, hcoeff_eq]
  have hmain : ∀ v : PairVec n, isInW v →
      A_op n (-1) (by norm_num) lam v = (eig * pairDot (gVec n) v / pairDot (gVec n) (gVec n)) • gVec n := by
    intro v hv
    let diff := A_op n (-1) (by norm_num) lam v - (eig * pairDot (gVec n) v / pairDot (gVec n) (gVec n)) • gVec n
    have hdiffW : isInW diff := by
      have hAvW : isInW (A_op n (-1) (by norm_num) lam v) := evalRep_preserves_W (nu ℝ lam) hv
      have hgW : isInW (gVec n) := projW_mem_W (by omega) (fVec n)
      intro i
      have h1 := vertexSum_add (-1) diff ((eig * pairDot (gVec n) v / pairDot (gVec n) (gVec n)) • gVec n) i
      rw [sub_add_cancel, hAvW i, vertexSum_smul, hgW i, mul_zero] at h1
      linarith
    have hdot0 : pairDot diff diff = 0 := by
      calc pairDot diff diff
          = pairDot diff (A_op n (-1) (by norm_num) lam v -
              (eig * pairDot (gVec n) v / pairDot (gVec n) (gVec n)) • gVec n) := rfl
        _ = pairDot diff (A_op n (-1) (by norm_num) lam v) -
              (eig * pairDot (gVec n) v / pairDot (gVec n) (gVec n)) * pairDot diff (gVec n) := by
                rw [pairDot_sub_right, pairDot_smul_right]
        _ = (eig / pairDot (gVec n) (gVec n)) * pairDot (gVec n) diff * pairDot (gVec n) v -
              (eig * pairDot (gVec n) v / pairDot (gVec n) (gVec n)) * pairDot (gVec n) diff := by
                rw [hbilin diff v hdiffW hv, pairDot_comm diff (gVec n)]
        _ = 0 := by ring
    have hzero := (pairDot_self_eq_zero_iff diff).mp hdot0
    exact sub_eq_zero.mp hzero
  refine ⟨hmain, ?_⟩
  have hgW : isInW (gVec n) := projW_mem_W (by omega) (fVec n)
  have hg_ne : pairDot (gVec n) (gVec n) ≠ 0 := by
    intro h0; exact gVec_ne_zero hn ((pairDot_self_eq_zero_iff _).mp h0)
  rw [hmain (gVec n) hgW]
  congr 1
  field_simp [hg_ne]

/-! ## Section 3: Affine `k`-Dependence on `W_n` and Proposition `prop:mixed`(3) (Section 3.5) -/

/-- The mixed/hook family `(Lt, 2^k, 1^{n - Lt - 2*k})` (`Lt ≥ 3`, `Lt + 2k ≤ n`). -/
def largeDoublePartition (n Lt k : ℕ) (hLt : 3 ≤ Lt) (hk : Lt + 2 * k ≤ n) : Nat.Partition n where
  parts := Lt ::ₘ (Multiset.replicate k 2 + Multiset.replicate (n - Lt - 2 * k) 1)
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | h
    · omega
    · rcases Multiset.mem_add.mp h with h2 | h1
      · rw [Multiset.mem_replicate] at h2; omega
      · rw [Multiset.mem_replicate] at h1; omega
  parts_sum := by
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

lemma sortedParts_largeDoublePartition {n Lt k : ℕ} (hLt : 3 ≤ Lt) (hk : Lt + 2 * k ≤ n) :
    sortedParts (largeDoublePartition n Lt k hLt hk) =
      Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1) := by
  have hperm : (sortedParts (largeDoublePartition n Lt k hLt hk)).Perm
      (Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1)) := by
    rw [← Multiset.coe_eq_coe, sortedParts_coe]
    change Lt ::ₘ (Multiset.replicate k 2 + Multiset.replicate (n - Lt - 2 * k) 1) =
      ↑(Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1))
    rw [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
  have hpw : (Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
              List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro a ha b hb; rw [List.mem_replicate] at ha hb; omega
  exact list_eq_of_perm_of_pairwise_ge hperm (sortedParts_pairwise _) hpw

/-- Every mixed partition `lam` with `part1 lam = Lt ≥ 3` and `part2 lam = 2` is of the form
`largeDoublePartition n Lt k` for some `1 ≤ k`! -/
lemma eq_largeDoublePartition_of_part2_eq_two {n : ℕ} (lam : Nat.Partition n)
    (hp1 : 3 ≤ part1 lam) (hp2 : part2 lam = 2) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (hk : part1 lam + 2 * k ≤ n),
      lam = largeDoublePartition n (part1 lam) k hp1 hk := by
  set L := sortedParts lam
  have hparts : ∃ tail, L = part1 lam :: 2 :: tail := by
    unfold part1 part2 at *
    change (L[1]?.getD 0) = 2 at hp2
    cases hL : L with
    | nil => simp [hL] at hp2
    | cons a rest =>
        cases rest with
        | nil => simp [hL] at hp2
        | cons b tail =>
            simp [hL] at hp2
            refine ⟨tail, ?_⟩
            have hL' : sortedParts lam = a :: b :: tail := hL
            rw [hL', hp2]; simp
  rcases hparts with ⟨tail, htail⟩
  have htail' : sortedParts lam = part1 lam :: 2 :: tail := htail
  have hpw : L.Pairwise (· ≥ ·) := sortedParts_pairwise lam
  rw [htail] at hpw
  have htail_le2 : ∀ x ∈ 2 :: tail, x ≤ 2 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_rfl
    · exact List.rel_of_pairwise_cons (List.pairwise_cons.mp hpw).2 ht
  have htail_pos : ∀ x ∈ 2 :: tail, 1 ≤ x := fun x hx =>
    sortedParts_pos lam (by rw [htail']; exact List.mem_cons_of_mem _ hx)
  set k := (2 :: tail).count 2
  set m := (2 :: tail).count 1
  have hk1 : 1 ≤ k := by dsimp only [k]; rw [List.count_cons_self]; omega
  have hperm_tail : (2 :: tail).Perm (List.replicate k 2 ++ List.replicate m 1) := by
    rw [List.perm_iff_count]
    intro x
    rw [List.count_append, List.count_replicate, List.count_replicate]
    by_cases hx2 : x = 2
    · subst hx2; simp [k]
    · by_cases hx1 : x = 1
      · subst hx1; simp [m]
      · rw [ite_eq_right (by simp [Ne.symm hx2]), ite_eq_right (by simp [Ne.symm hx1]), add_zero, List.count_eq_zero]
        intro hmem; have := htail_le2 x hmem; have := htail_pos x hmem; omega
  have hsum_tail : (2 :: tail).sum = 2 * k + m := by
    rw [hperm_tail.sum_eq, List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
    ring
  have hsum_all : part1 lam + 2 * k + m = n := by
    have hs := sortedParts_sum lam
    rw [htail', List.sum_cons, hsum_tail] at hs; omega
  refine ⟨k, hk1, by omega, ?_⟩
  apply Nat.Partition.ext
  rw [← sortedParts_coe lam, htail']
  change (part1 lam ::ₘ ((2 :: tail : List ℕ) : Multiset ℕ)) =
    part1 lam ::ₘ (Multiset.replicate k 2 + Multiset.replicate (n - part1 lam - 2 * k) 1)
  congr 1
  have hm_eq : m = n - part1 lam - 2 * k := by omega
  rw [← hm_eq]
  have hcoe : ((2 :: tail : List ℕ) : Multiset ℕ) = ((List.replicate k 2 ++ List.replicate m 1 : List ℕ) : Multiset ℕ) :=
    Multiset.coe_eq_coe.mpr hperm_tail
  rw [hcoe, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]

/-- Word-normalized operator `T_op n lam` on `V^-`. -/
noncomputable def T_op (n : ℕ) (lam : Nat.Partition n) : PairVec n →ₗ[ℝ] PairVec n :=
  ((D_factor lam : ℝ) / (Fintype.card (LabeledWord (sortedParts lam) (sortedParts_sum lam)) : ℝ) ^ 2) •
    A_op n (-1) (by norm_num) lam

/-- Normalized single-block placement column depends ONLY on `(n, a, r, s)`. -/
lemma colVec_norm_same_block_indep {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A : Fin L.length) (r s : ℕ) (hrs : r < s) (hs : s < L[A.val]) :
    let a := L[A.val]
    let p : PairIdx n := ⟨(blockElem L hsum A r (by omega), blockElem L hsum A s hs),
      blockElem_strictMono L hsum A (by omega) hs hrs⟩
    ∀ q : PairIdx n,
      colVec L hsum (-1) p q / (Fintype.card (LabeledWord L hsum) : ℝ) =
        ((q.1.1.val.choose r * (q.1.2.val - q.1.1.val - 1).choose (s - r - 1) *
          (n - 1 - q.1.2.val).choose (a - 1 - s) : ℕ) : ℝ) / (n.choose a : ℝ) := by
  intro a p q
  rw [colVec_minus_eq_sub]
  have hback : ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun w => w.1 p.1.1 = q.1.2 ∧ w.1 p.1.2 = q.1.1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _; rintro ⟨h1, h2⟩
    have hlt := w.2 p.1.1 p.1.2
      ((blockOf_blockElem L hsum A r (by omega)).trans (blockOf_blockElem L hsum A s hs).symm) p.2
    rw [h1, h2] at hlt; exact lt_asymm q.2 hlt
  rw [hback, Nat.cast_zero, sub_zero]
  -- Count forward words by choosing the `a`-subset `T` of block `A` containing `q.1.1` (rank `r`) and `q.1.2` (rank `s`)!
  let e := labeledWordEquivColoring L hsum
  let Mrest := Fintype.card (GenColoring (Fin (n - a))
    (fun C => if C ∈ ({A} : Finset (Fin L.length)) then 0 else L[C.val]))
  have hfwd_nat : ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun w => w.1 p.1.1 = q.1.1 ∧ w.1 p.1.2 = q.1.2)).card =
      (q.1.1.val.choose r * (q.1.2.val - q.1.1.val - 1).choose (s - r - 1) *
        (n - 1 - q.1.2.val).choose (a - 1 - s)) * Mrest := by
    let lo := Finset.Iio q.1.1
    let mid := Finset.univ.filter (fun z : Fin n => q.1.1 < z ∧ z < q.1.2)
    let hi := Finset.Ioi q.1.2
    have hlo : lo.card = q.1.1.val := Fin.card_Iio q.1.1
    have hmid : mid.card = q.1.2.val - q.1.1.val - 1 := by
      have hsub : insert q.1.1 (Finset.Iio q.1.1) ⊆ Finset.Iio q.1.2 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_Iio] at hz ⊢
        rcases hz with rfl | hlt
        · exact q.2
        · exact lt_trans hlt q.2
      have heq : mid = Finset.Iio q.1.2 \ insert q.1.1 (Finset.Iio q.1.1) := by
        ext z; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨h2, ?_⟩; rintro (rfl | hlt)
          · exact lt_irrefl _ h1
          · exact lt_asymm h1 hlt
        · rintro ⟨h2, hn⟩; refine ⟨?_, h2⟩
          rcases lt_trichotomy z q.1.1 with h | rfl | h
          · exact absurd (Or.inr h) hn
          · exact absurd (Or.inl rfl) hn
          · exact h
      rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem (by simp), Fin.card_Iio, Fin.card_Iio]; omega
    have hhi : hi.card = n - 1 - q.1.2.val := by
      have hd : Disjoint (insert q.1.2 (Finset.Iio q.1.2)) hi := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [hi, Finset.mem_insert, Finset.mem_Iio, Finset.mem_Ioi] at h1 h2
        rcases h1 with rfl | hlt
        · exact lt_irrefl _ h2
        · exact lt_asymm hlt h2
      have hu : insert q.1.2 (Finset.Iio q.1.2) ∪ hi = Finset.univ := by
        ext z; simp only [hi, Finset.mem_union, Finset.mem_insert, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_univ, iff_true]
        rcases lt_trichotomy z q.1.2 with h | rfl | h
        · left; right; exact h
        · left; left; rfl
        · right; exact h
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem (by simp), Fin.card_Iio, Finset.card_univ, Fintype.card_fin] at hc
      omega
    let Triples := lo.powersetCard r ×ˢ mid.powersetCard (s - r - 1) ×ˢ hi.powersetCard (a - 1 - s)
    have hT_card : Triples.card =
        q.1.1.val.choose r * (q.1.2.val - q.1.1.val - 1).choose (s - r - 1) * (n - 1 - q.1.2.val).choose (a - 1 - s) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_powersetCard, hlo, hmid, hhi]; ring
    rw [← hT_card]
    -- Transport to `BlockColoring` and fiber over `(c⁻¹(A) ∩ lo, c⁻¹(A) ∩ mid, c⁻¹(A) ∩ hi)`!
    have hbij : ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun w => w.1 p.1.1 = q.1.1 ∧ w.1 p.1.2 = q.1.2)).card =
        ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
          (fun c => c.1 q.1.1 = A ∧ c.1 q.1.2 = A ∧
            (Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ c.1 m = A)).card = r ∧
            (Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A)).card = s)).card := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        have h := (Finset.mem_filter.mp hw).2
        have h1 := (labeledWord_apply_blockElem_iff L hsum w A r (by omega) q.1.1).mp h.1
        have h2 := (labeledWord_apply_blockElem_iff L hsum w A s hs q.1.2).mp h.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h2.1, h1.2, h2.2⟩
      · intro w₁ _ w₂ _ h; exact e.injective h
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨h1, h2, h3, h4⟩
        refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply c⟩
        · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]; exact ⟨h1, h3⟩
        · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]; exact ⟨h2, h4⟩
    rw [hbij]
    let fTrip (c : BlockColoring (n := n) L) : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) :=
      (lo.filter (fun z => c.1 z = A), mid.filter (fun z => c.1 z = A), hi.filter (fun z => c.1 z = A))
    have hmaps : ∀ c ∈ (Finset.univ : Finset (BlockColoring (n := n) L)).filter
        (fun c => c.1 q.1.1 = A ∧ c.1 q.1.2 = A ∧
          (Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ c.1 m = A)).card = r ∧
          (Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A)).card = s),
        fTrip c ∈ Triples := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hc1, hc2, hr_c, hs_c⟩
      have hlo_c : (lo.filter (fun z => c.1 z = A)).card = r := by
        convert hr_c using 2; ext z; simp [lo]
      have hmid_c : (mid.filter (fun z => c.1 z = A)).card = s - r - 1 := by
        have hd : Disjoint (insert q.1.1 (lo.filter (fun z => c.1 z = A))) (mid.filter (fun z => c.1 z = A)) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [lo, mid, Finset.mem_insert, Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with rfl | ⟨hlt, _⟩
          · exact lt_irrefl _ h2.1.1
          · exact lt_asymm hlt h2.1.1
        have hu : insert q.1.1 (lo.filter (fun z => c.1 z = A)) ∪ mid.filter (fun z => c.1 z = A) =
            Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A) := by
          ext z; simp only [lo, mid, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and]
          constructor
          · rintro ((rfl | ⟨h1, h2⟩) | ⟨⟨_, h1⟩, h2⟩)
            · exact ⟨q.2, hc1⟩
            · exact ⟨lt_trans h1 q.2, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            rcases lt_trichotomy z q.1.1 with h | rfl | h
            · left; right; exact ⟨h, h2⟩
            · left; left; rfl
            · right; exact ⟨⟨h, h1⟩, h2⟩
        have hc' := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem (by simp [lo]), hlo_c, hs_c] at hc'
        omega
      have hhi_c : (hi.filter (fun z => c.1 z = A)).card = a - 1 - s := by
        have hd : Disjoint (insert q.1.2 (Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A)))
            (hi.filter (fun z => c.1 z = A)) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [hi, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with rfl | ⟨hlt, _⟩
          · exact lt_irrefl _ h2.1
          · exact lt_asymm hlt h2.1
        have hu : insert q.1.2 (Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A)) ∪
            hi.filter (fun z => c.1 z = A) = Finset.univ.filter (fun z : Fin n => c.1 z = A) := by
          ext z; simp only [hi, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and]
          constructor
          · rintro ((rfl | ⟨_, h⟩) | ⟨_, h⟩) <;> assumption
          · intro h; rcases lt_trichotomy z q.1.2 with h1 | rfl | h1
            · left; right; exact ⟨h1, h⟩
            · left; left; rfl
            · right; exact ⟨h1, h⟩
        have hc' := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem (by simp), hs_c, c.2 A] at hc'
        dsimp only at hc'
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hlo_c⟩,
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hmid_c⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hhi_c⟩⟩⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ T ∈ Triples,
        (((Finset.univ : Finset (BlockColoring (n := n) L)).filter
          (fun c => c.1 q.1.1 = A ∧ c.1 q.1.2 = A ∧
            (Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ c.1 m = A)).card = r ∧
            (Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A)).card = s)).filter
          (fun c => fTrip c = T)).card = Mrest := by
      intro ⟨U, V, W⟩ hT
      rcases Finset.mem_product.mp hT with ⟨hU, hVW⟩
      rcases Finset.mem_product.mp hVW with ⟨hV, hW⟩
      have hUp := Finset.mem_powersetCard.mp hU
      have hVp := Finset.mem_powersetCard.mp hV
      have hWp := Finset.mem_powersetCard.mp hW
      let Sset : Finset (Fin n) := {q.1.1, q.1.2} ∪ (U ∪ V ∪ W)
      have hScard : Sset.card = a := by
        have hdUV : Disjoint U V := by
          rw [Finset.disjoint_left]; intro z hzU hzV
          exact lt_asymm (Finset.mem_Iio.mp (hUp.1 hzU)) (Finset.mem_filter.mp (hVp.1 hzV)).2.1
        have hdUVW : Disjoint (U ∪ V) W := by
          rw [Finset.disjoint_left]; intro z hz1 hzW
          have hgz := Finset.mem_Ioi.mp (hWp.1 hzW)
          rcases Finset.mem_union.mp hz1 with hzU | hzV
          · exact lt_asymm (lt_trans (Finset.mem_Iio.mp (hUp.1 hzU)) q.2) hgz
          · exact lt_asymm (Finset.mem_filter.mp (hVp.1 hzV)).2.2 hgz
        have hdq : Disjoint ({q.1.1, q.1.2} : Finset (Fin n)) (U ∪ V ∪ W) := by
          rw [Finset.disjoint_left]; intro z hzq hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzq
          rcases Finset.mem_union.mp hz2 with h12 | hzW
          · rcases Finset.mem_union.mp h12 with hzU | hzV
            · have hlt := Finset.mem_Iio.mp (hUp.1 hzU)
              rcases hzq with rfl | rfl
              · exact lt_irrefl _ hlt
              · exact lt_asymm q.2 hlt
            · have h := (Finset.mem_filter.mp (hVp.1 hzV)).2
              rcases hzq with rfl | rfl
              · exact lt_irrefl _ h.1
              · exact lt_irrefl _ h.2
          · have hgt := Finset.mem_Ioi.mp (hWp.1 hzW)
            rcases hzq with rfl | rfl
            · exact lt_asymm q.2 hgt
            · exact lt_irrefl _ hgt
        rw [Finset.card_union_of_disjoint hdq, Finset.card_pair (ne_of_lt q.2),
            Finset.card_union_of_disjoint hdUVW, Finset.card_union_of_disjoint hdUV, hUp.2, hVp.2, hWp.2]
        omega
      let f : Sset → Fin L.length := fun _ => A
      have hused : ∀ C : Fin L.length, (Finset.univ.filter (fun m : Sset => f m = C)).card =
          if C ∈ ({A} : Finset (Fin L.length)) then L[C.val] else 0 := by
        intro C; by_cases hCA : C = A
        · subst hCA; simp [f, hScard, a]
        · simp [f, hCA, Ne.symm hCA]
      have hmatch :
          (((Finset.univ : Finset (BlockColoring (n := n) L)).filter
            (fun c => c.1 q.1.1 = A ∧ c.1 q.1.2 = A ∧
              (Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ c.1 m = A)).card = r ∧
              (Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A)).card = s)).filter
            (fun c => fTrip c = (U, V, W))).card =
          ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => ∀ m : Sset, c.1 m.1 = f m)).card := by
        congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨⟨hc1, hc2, _, _⟩, hft⟩ ⟨m, hm⟩
          have hUeq : lo.filter (fun z => c.1 z = A) = U := congrArg Prod.fst hft
          have hVeq : mid.filter (fun z => c.1 z = A) = V := congrArg (fun x => x.2.1) hft
          have hWeq : hi.filter (fun z => c.1 z = A) = W := congrArg (fun x => x.2.2) hft
          rcases Finset.mem_union.mp hm with hq | hrest
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          · rcases Finset.mem_union.mp hrest with h12 | hmW
            · rcases Finset.mem_union.mp h12 with hmU | hmV
              · have hmU' : m ∈ lo.filter (fun z => c.1 z = A) := by rwa [hUeq]
                exact (Finset.mem_filter.mp hmU').2
              · have hmV' : m ∈ mid.filter (fun z => c.1 z = A) := by rwa [hVeq]
                exact (Finset.mem_filter.mp hmV').2
            · have hmW' : m ∈ hi.filter (fun z => c.1 z = A) := by rwa [hWeq]
              exact (Finset.mem_filter.mp hmW').2
        · intro hall
          have hsub : Sset ⊆ Finset.univ.filter (fun z : Fin n => c.1 z = A) :=
            fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall ⟨z, hz⟩⟩
          have heq_A : Finset.univ.filter (fun z : Fin n => c.1 z = A) = Sset :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [hScard, c.2 A])).symm
          have hUeq : lo.filter (fun z => c.1 z = A) = U := by
            ext z; have hzA : c.1 z = A ↔ z ∈ Sset := by
              have := Finset.ext_iff.mp heq_A z; simpa using this
            simp only [Finset.mem_filter, hzA]
            constructor
            · rintro ⟨hloz, hS⟩
              have hlt := Finset.mem_Iio.mp hloz
              rcases Finset.mem_union.mp hS with hq | hrest
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact absurd hlt (lt_irrefl _)
                · exact absurd hlt (lt_asymm q.2)
              · rcases Finset.mem_union.mp hrest with h12 | hW'
                · rcases Finset.mem_union.mp h12 with hU' | hV'
                  · exact hU'
                  · exact absurd hlt (lt_asymm (Finset.mem_filter.mp (hVp.1 hV')).2.1)
                · exact absurd (lt_trans hlt q.2) (lt_asymm (Finset.mem_Ioi.mp (hWp.1 hW')))
            · intro hU'; exact ⟨hUp.1 hU', Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hU'))⟩
          have hVeq : mid.filter (fun z => c.1 z = A) = V := by
            ext z; have hzA : c.1 z = A ↔ z ∈ Sset := by
              have := Finset.ext_iff.mp heq_A z; simpa using this
            simp only [Finset.mem_filter, hzA]
            constructor
            · rintro ⟨hmidz, hS⟩
              have hm := (Finset.mem_filter.mp hmidz).2
              rcases Finset.mem_union.mp hS with hq | hrest
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact absurd hm.1 (lt_irrefl _)
                · exact absurd hm.2 (lt_irrefl _)
              · rcases Finset.mem_union.mp hrest with h12 | hW'
                · rcases Finset.mem_union.mp h12 with hU' | hV'
                  · exact absurd hm.1 (lt_asymm (Finset.mem_Iio.mp (hUp.1 hU')))
                  · exact hV'
                · exact absurd hm.2 (lt_asymm (Finset.mem_Ioi.mp (hWp.1 hW')))
            · intro hV'; exact ⟨hVp.1 hV', Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hV'))⟩
          have hWeq : hi.filter (fun z => c.1 z = A) = W := by
            ext z; have hzA : c.1 z = A ↔ z ∈ Sset := by
              have := Finset.ext_iff.mp heq_A z; simpa using this
            simp only [Finset.mem_filter, hzA]
            constructor
            · rintro ⟨hhiz, hS⟩
              have hgt := Finset.mem_Ioi.mp hhiz
              rcases Finset.mem_union.mp hS with hq | hrest
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact absurd q.2 (lt_asymm hgt)
                · exact absurd hgt (lt_irrefl _)
              · rcases Finset.mem_union.mp hrest with h12 | hW'
                · rcases Finset.mem_union.mp h12 with hU' | hV'
                  · exact absurd (lt_trans (Finset.mem_Iio.mp (hUp.1 hU')) q.2) (lt_asymm hgt)
                  · exact absurd (Finset.mem_filter.mp (hVp.1 hV')).2.2 (lt_asymm hgt)
                · exact hW'
            · intro hW'; exact ⟨hWp.1 hW', Finset.mem_union_right _ (Finset.mem_union_right _ hW')⟩
          have hr_c : (Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ c.1 m = A)).card = r := by
            have heq : Finset.univ.filter (fun m : Fin n => m < q.1.1 ∧ c.1 m = A) = lo.filter (fun z => c.1 z = A) := by
              ext z; simp [lo]
            rw [heq, hUeq, hUp.2]
          have hs_c : (Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A)).card = s := by
            have hd : Disjoint (insert q.1.1 U) V := by
              rw [Finset.disjoint_left]; intro z h1 h2
              have hgt := (Finset.mem_filter.mp (hVp.1 h2)).2.1
              rcases Finset.mem_insert.mp h1 with rfl | hU'
              · exact lt_irrefl _ hgt
              · exact lt_asymm (Finset.mem_Iio.mp (hUp.1 hU')) hgt
            have hu : insert q.1.1 U ∪ V = Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ c.1 m = A) := by
              ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← hUeq, ← hVeq]; simp only [lo, mid, Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and]
              constructor
              · rintro ((rfl | ⟨h1, h2⟩) | ⟨⟨_, h1⟩, h2⟩)
                · exact ⟨q.2, hall ⟨q.1.1, by simp [Sset]⟩⟩
                · exact ⟨lt_trans h1 q.2, h2⟩
                · exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩
                rcases lt_trichotomy z q.1.1 with h | rfl | h
                · left; right; exact ⟨h, h2⟩
                · left; left; rfl
                · right; exact ⟨⟨h, h1⟩, h2⟩
            rw [← hu, Finset.card_union_of_disjoint hd,
                Finset.card_insert_of_notMem (fun hm => lt_irrefl _ (Finset.mem_Iio.mp (hUp.1 hm))),
                hUp.2, hVp.2]
            omega
          exact ⟨⟨hall ⟨q.1.1, by simp [Sset]⟩, hall ⟨q.1.2, by simp [Sset]⟩, hr_c, hs_c⟩,
            Prod.ext hUeq (Prod.ext hVeq hWeq)⟩
      rw [hmatch, card_colorings_exact_blocks L hsum {A} Sset f hused]
      have hsumA : ∑ B ∈ ({A} : Finset (Fin L.length)), L[B.val] = a := by simp [a]
      rw [hsumA]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [hfwd_nat]
  have hrem := card_remove_blocks L hsum {A}
  simp only [Finset.sum_singleton, Finset.prod_singleton] at hrem
  have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
  have han : a ≤ n := by
    have h1 := Finset.single_le_sum (f := fun C : Fin L.length => L[C.val]) (fun _ _ => Nat.zero_le _) (Finset.mem_univ A)
    omega
  -- `n.descFactorial a = n.choose a * a!` -> `Mrest * n.choose a = |LW|`!
  have hratio : Mrest * n.choose a = Fintype.card (LabeledWord L hsum) := by
    have hpos : 0 < a.factorial := Nat.factorial_pos a
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hch : n.choose a * a.factorial = n.descFactorial a := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    calc Mrest * n.choose a * a.factorial = Mrest * (n.choose a * a.factorial) := by ring
      _ = Mrest * n.descFactorial a := by rw [hch]
      _ = Fintype.card (LabeledWord L hsum) * a.factorial := hrem
  have hLW_ne : (Fintype.card (LabeledWord L hsum) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_labeledWord_pos L hsum))
  have hch_ne : (n.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos han))
  have hcast : (Mrest : ℝ) * (n.choose a : ℝ) = (Fintype.card (LabeledWord L hsum) : ℝ) := by exact_mod_cast hratio
  push_cast
  field_simp [hLW_ne, hch_ne]
  linear_combination ((q.1.1.val.choose r : ℝ) * ((q.1.2.val - q.1.1.val - 1).choose (s - r - 1) : ℝ) *
    ((n - 1 - q.1.2.val).choose (a - 1 - s) : ℝ)) * hcast

/-- Normalized two-block placement column depends ONLY on `(n, L[A], L[B], r, s)` (independent of
all other blocks of `L`!). -/
lemma colVec_norm_diff_block_indep {n : ℕ} (L₁ L₂ : List ℕ) (hsum₁ : L₁.sum = n) (hsum₂ : L₂.sum = n)
    (A₁ B₁ : Fin L₁.length) (A₂ B₂ : Fin L₂.length) (hAB₁ : A₁ ≠ B₁) (hAB₂ : A₂ ≠ B₂)
    (hA : L₁[A₁.val] = L₂[A₂.val]) (hB : L₁[B₁.val] = L₂[B₂.val])
    (r s : ℕ) (hr₁ : r < L₁[A₁.val]) (hs₁ : s < L₁[B₁.val])
    (hlt₁ : blockElem L₁ hsum₁ A₁ r hr₁ < blockElem L₁ hsum₁ B₁ s hs₁)
    (hlt₂ : blockElem L₂ hsum₂ A₂ r (hA ▸ hr₁) < blockElem L₂ hsum₂ B₂ s (hB ▸ hs₁)) :
    ((Fintype.card (LabeledWord L₁ hsum₁) : ℝ)⁻¹) •
      colVec L₁ hsum₁ (-1) ⟨(blockElem L₁ hsum₁ A₁ r hr₁, blockElem L₁ hsum₁ B₁ s hs₁), hlt₁⟩ =
    ((Fintype.card (LabeledWord L₂ hsum₂) : ℝ)⁻¹) •
      colVec L₂ hsum₂ (-1) ⟨(blockElem L₂ hsum₂ A₂ r (hA ▸ hr₁), blockElem L₂ hsum₂ B₂ s (hB ▸ hs₁)), hlt₂⟩ := by
  -- For ANY `(L, A, B)` with `L[A] = a, L[B] = b` and any distinct `u ≠ v : Fin n`,
  -- `|{w | w(A_r) = u ∧ w(B_s) = v}| / |LW| = (1 / (C(n, a + b) * C(a + b, a))) * #{(UA, UB) disjoint subsets of Fin n | ...}`!
  let a := L₁[A₁.val]; let b := L₁[B₁.val]
  let validPairs (u v : Fin n) : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ.powersetCard a ×ˢ Finset.univ.powersetCard b).filter
      (fun UV => Disjoint UV.1 UV.2 ∧ u ∈ UV.1 ∧ v ∈ UV.2 ∧
        (UV.1.filter (· < u)).card = r ∧ (UV.2.filter (· < v)).card = s)
  have hgen : ∀ (L : List ℕ) (hsum : L.sum = n) (A B : Fin L.length) (hAB : A ≠ B)
      (hLA : L[A.val] = a) (hLB : L[B.val] = b) (u v : Fin n),
      (((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun w => w.1 (blockElem L hsum A r (by omega)) = u ∧ w.1 (blockElem L hsum B s (by omega)) = v)).card : ℝ) /
        (Fintype.card (LabeledWord L hsum) : ℝ) =
      ((validPairs u v).card : ℝ) * ((a.factorial * b.factorial : ℕ) : ℝ) / ((n.descFactorial (a + b) : ℕ) : ℝ) := by
    intro L hsum A B hAB hLA hLB u v
    let e := labeledWordEquivColoring L hsum
    let Mrest := Fintype.card (GenColoring (Fin (n - (a + b)))
      (fun C => if C ∈ ({A, B} : Finset (Fin L.length)) then 0 else L[C.val]))
    have hcount_nat : ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun w => w.1 (blockElem L hsum A r (by omega)) = u ∧ w.1 (blockElem L hsum B s (by omega)) = v)).card =
        (validPairs u v).card * Mrest := by
      have hbij : ((Finset.univ : Finset (LabeledWord L hsum)).filter
          (fun w => w.1 (blockElem L hsum A r (by omega)) = u ∧ w.1 (blockElem L hsum B s (by omega)) = v)).card =
          ((Finset.univ : Finset (BlockColoring (n := n) L)).filter
            (fun c => c.1 u = A ∧ c.1 v = B ∧
              (Finset.univ.filter (fun m : Fin n => m < u ∧ c.1 m = A)).card = r ∧
              (Finset.univ.filter (fun m : Fin n => m < v ∧ c.1 m = B)).card = s)).card := by
        refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
        · intro w hw
          have h := (Finset.mem_filter.mp hw).2
          have h1 := (labeledWord_apply_blockElem_iff L hsum w A r (by omega) u).mp h.1
          have h2 := (labeledWord_apply_blockElem_iff L hsum w B s (by omega) v).mp h.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h2.1, h1.2, h2.2⟩
        · intro w₁ _ w₂ _ h; exact e.injective h
        · intro c hc
          rcases (Finset.mem_filter.mp hc).2 with ⟨h1, h2, h3, h4⟩
          refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply c⟩
          · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]; exact ⟨h1, h3⟩
          · rw [labeledWord_apply_blockElem_iff, e.apply_symm_apply]; exact ⟨h2, h4⟩
      rw [hbij]
      let fUV (c : BlockColoring (n := n) L) : Finset (Fin n) × Finset (Fin n) :=
        (Finset.univ.filter (fun z => c.1 z = A), Finset.univ.filter (fun z => c.1 z = B))
      have hmaps : ∀ c ∈ (Finset.univ : Finset (BlockColoring (n := n) L)).filter
          (fun c => c.1 u = A ∧ c.1 v = B ∧
            (Finset.univ.filter (fun m : Fin n => m < u ∧ c.1 m = A)).card = r ∧
            (Finset.univ.filter (fun m : Fin n => m < v ∧ c.1 m = B)).card = s),
          fUV c ∈ validPairs u v := by
        intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨hc1, hc2, hrc, hsc⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (c.2 A).trans hLA⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (c.2 B).trans hLB⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          exact hAB ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩
        · convert hrc using 2; ext z; simp [fUV, and_comm]
        · convert hsc using 2; ext z; simp [fUV, and_comm]
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfiber : ∀ UV ∈ validPairs u v,
          (((Finset.univ : Finset (BlockColoring (n := n) L)).filter
            (fun c => c.1 u = A ∧ c.1 v = B ∧
              (Finset.univ.filter (fun m : Fin n => m < u ∧ c.1 m = A)).card = r ∧
              (Finset.univ.filter (fun m : Fin n => m < v ∧ c.1 m = B)).card = s)).filter
            (fun c => fUV c = UV)).card = Mrest := by
        intro ⟨U, V⟩ hUV
        rcases Finset.mem_filter.mp hUV with ⟨hprod, hdisj, huU, hvV, hUr, hVs⟩
        rcases Finset.mem_product.mp hprod with ⟨hU, hV⟩
        have hUc : U.card = a := (Finset.mem_powersetCard.mp hU).2
        have hVc : V.card = b := (Finset.mem_powersetCard.mp hV).2
        let Sset := U ∪ V
        let f : Sset → Fin L.length := fun m => if m.1 ∈ U then A else B
        have hused : ∀ C : Fin L.length, (Finset.univ.filter (fun m : Sset => f m = C)).card =
            if C ∈ ({A, B} : Finset (Fin L.length)) then L[C.val] else 0 := by
          intro C
          by_cases hCA : C = A
          · subst hCA; rw [ite_eq_left (Finset.mem_insert_self _ _), hLA]
            have hb : (Finset.univ.filter (fun m : Sset => f m = C)).card = U.card := by
              refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
              · intro m hm; have hf := (Finset.mem_filter.mp hm).2; dsimp only [f] at hf
                by_contra hnot; rw [ite_eq_right hnot] at hf; exact hAB hf.symm
              · intro m₁ _ m₂ _ h; exact Subtype.ext h
              · intro z hz; exact ⟨⟨z, Finset.mem_union_left _ hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left hz⟩, rfl⟩
            rw [hb, hUc]
          · by_cases hCB : C = B
            · subst hCB; rw [ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hLB]
              have hb : (Finset.univ.filter (fun m : Sset => f m = C)).card = V.card := by
                refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
                · intro m hm; have hf := (Finset.mem_filter.mp hm).2; dsimp only [f] at hf
                  have hnot : m.1 ∉ U := fun hU' => by rw [ite_eq_left hU'] at hf; exact hAB hf
                  exact (Finset.mem_union.mp m.2).resolve_left hnot
                · intro m₁ _ m₂ _ h; exact Subtype.ext h
                · intro z hz
                  have hnot : z ∉ U := fun hU' => Finset.disjoint_left.mp hdisj hU' hz
                  exact ⟨⟨z, Finset.mem_union_right _ hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right hnot⟩, rfl⟩
              rw [hb, hVc]
            · rw [ite_eq_right (by simp [hCA, hCB]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro m _; dsimp only [f]; split_ifs
              · exact Ne.symm hCA
              · exact Ne.symm hCB
        have hmatch :
            (((Finset.univ : Finset (BlockColoring (n := n) L)).filter
              (fun c => c.1 u = A ∧ c.1 v = B ∧
                (Finset.univ.filter (fun m : Fin n => m < u ∧ c.1 m = A)).card = r ∧
                (Finset.univ.filter (fun m : Fin n => m < v ∧ c.1 m = B)).card = s)).filter
              (fun c => fUV c = (U, V))).card =
            ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => ∀ m : Sset, c.1 m.1 = f m)).card := by
          congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          constructor
          · rintro ⟨_, hft⟩ ⟨m, hm⟩
            have hUeq : Finset.univ.filter (fun z => c.1 z = A) = U := congrArg Prod.fst hft
            have hVeq : Finset.univ.filter (fun z => c.1 z = B) = V := congrArg Prod.snd hft
            by_cases hmU : m ∈ U
            · rw [ite_eq_left hmU]
              have hmU' : m ∈ Finset.univ.filter (fun z => c.1 z = A) := by rwa [hUeq]
              exact (Finset.mem_filter.mp hmU').2
            · rw [ite_eq_right hmU]
              have hmV : m ∈ V := (Finset.mem_union.mp hm).resolve_left hmU
              have hmV' : m ∈ Finset.univ.filter (fun z => c.1 z = B) := by rwa [hVeq]
              exact (Finset.mem_filter.mp hmV').2
          · intro hall
            have hUsub : U ⊆ Finset.univ.filter (fun z => c.1 z = A) :=
              fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hall ⟨z, Finset.mem_union_left _ hz⟩).trans (ite_eq_left hz)⟩
            have hVsub : V ⊆ Finset.univ.filter (fun z => c.1 z = B) :=
              fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hall ⟨z, Finset.mem_union_right _ hz⟩).trans (ite_eq_right (fun hU' => Finset.disjoint_left.mp hdisj hU' hz))⟩
            have hUeq : Finset.univ.filter (fun z => c.1 z = A) = U :=
              (Finset.eq_of_subset_of_card_le hUsub (by rw [hUc, c.2 A]; dsimp only; rw [hLA])).symm
            have hVeq : Finset.univ.filter (fun z => c.1 z = B) = V :=
              (Finset.eq_of_subset_of_card_le hVsub (by rw [hVc, c.2 B]; dsimp only; rw [hLB])).symm
            have huA : c.1 u = A := by
              have huU' : u ∈ Finset.univ.filter (fun z => c.1 z = A) := by rwa [hUeq]
              exact (Finset.mem_filter.mp huU').2
            have hvB : c.1 v = B := by
              have hvV' : v ∈ Finset.univ.filter (fun z => c.1 z = B) := by rwa [hVeq]
              exact (Finset.mem_filter.mp hvV').2
            refine ⟨⟨huA, hvB, ?_, ?_⟩, Prod.ext hUeq hVeq⟩
            · have heq : Finset.univ.filter (fun m : Fin n => m < u ∧ c.1 m = A) = U.filter (· < u) := by
                ext m; have hmA : c.1 m = A ↔ m ∈ U := by have := Finset.ext_iff.mp hUeq m; simpa using this
                simp [hmA, and_comm]
              rw [heq, hUr]
            · have heq : Finset.univ.filter (fun m : Fin n => m < v ∧ c.1 m = B) = V.filter (· < v) := by
                ext m; have hmB : c.1 m = B ↔ m ∈ V := by have := Finset.ext_iff.mp hVeq m; simpa using this
                simp [hmB, and_comm]
              rw [heq, hVs]
        rw [hmatch, card_colorings_exact_blocks L hsum {A, B} Sset f hused]
        have hsumAB : ∑ C ∈ ({A, B} : Finset (Fin L.length)), L[C.val] = a + b := by
          rw [Finset.sum_pair hAB, hLA, hLB]
        rw [hsumAB]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    rw [hcount_nat]
    have hrem := card_remove_blocks L hsum {A, B}
    rw [Finset.sum_pair hAB, Finset.prod_pair hAB, hLA, hLB] at hrem
    have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
    have hab_le : a + b ≤ n := by
      have h1 := Finset.sum_le_sum_of_subset (f := fun C : Fin L.length => L[C.val])
        (show ({A, B} : Finset (Fin L.length)) ⊆ Finset.univ from Finset.subset_univ _)
      rw [Finset.sum_pair hAB, hLA, hLB, hsumL] at h1; exact h1
    have hLW_ne : (Fintype.card (LabeledWord L hsum) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_labeledWord_pos L hsum))
    have hdesc_ne : ((n.descFactorial (a + b) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hab_le))
    have hcast : (Mrest : ℝ) * ((n.descFactorial (a + b) : ℕ) : ℝ) =
        (Fintype.card (LabeledWord L hsum) : ℝ) * ((a.factorial * b.factorial : ℕ) : ℝ) := by
      exact_mod_cast hrem
    push_cast at hcast ⊢
    field_simp [hLW_ne, hdesc_ne]
    linear_combination ((validPairs u v).card : ℝ) * hcast
  funext q
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [colVec_minus_eq_sub, colVec_minus_eq_sub]
  have h1 := hgen L₁ hsum₁ A₁ B₁ hAB₁ rfl rfl q.1.1 q.1.2
  have h2 := hgen L₁ hsum₁ A₁ B₁ hAB₁ rfl rfl q.1.2 q.1.1
  have h3 := hgen L₂ hsum₂ A₂ B₂ hAB₂ hA.symm hB.symm q.1.1 q.1.2
  have h4 := hgen L₂ hsum₂ A₂ B₂ hAB₂ hA.symm hB.symm q.1.2 q.1.1
  have hL1 : (Fintype.card (LabeledWord L₁ hsum₁) : ℝ)⁻¹ * (
      (((Finset.univ : Finset (LabeledWord L₁ hsum₁)).filter
        (fun w => w.1 (blockElem L₁ hsum₁ A₁ r hr₁) = q.1.1 ∧ w.1 (blockElem L₁ hsum₁ B₁ s hs₁) = q.1.2)).card : ℝ) -
      (((Finset.univ : Finset (LabeledWord L₁ hsum₁)).filter
        (fun w => w.1 (blockElem L₁ hsum₁ A₁ r hr₁) = q.1.2 ∧ w.1 (blockElem L₁ hsum₁ B₁ s hs₁) = q.1.1)).card : ℝ)) =
      (((Finset.univ : Finset (LabeledWord L₁ hsum₁)).filter
        (fun w => w.1 (blockElem L₁ hsum₁ A₁ r hr₁) = q.1.1 ∧ w.1 (blockElem L₁ hsum₁ B₁ s hs₁) = q.1.2)).card : ℝ) /
        (Fintype.card (LabeledWord L₁ hsum₁) : ℝ) -
      (((Finset.univ : Finset (LabeledWord L₁ hsum₁)).filter
        (fun w => w.1 (blockElem L₁ hsum₁ A₁ r hr₁) = q.1.2 ∧ w.1 (blockElem L₁ hsum₁ B₁ s hs₁) = q.1.1)).card : ℝ) /
        (Fintype.card (LabeledWord L₁ hsum₁) : ℝ) := by ring
  have hL2 : (Fintype.card (LabeledWord L₂ hsum₂) : ℝ)⁻¹ * (
      (((Finset.univ : Finset (LabeledWord L₂ hsum₂)).filter
        (fun w => w.1 (blockElem L₂ hsum₂ A₂ r (hA ▸ hr₁)) = q.1.1 ∧ w.1 (blockElem L₂ hsum₂ B₂ s (hB ▸ hs₁)) = q.1.2)).card : ℝ) -
      (((Finset.univ : Finset (LabeledWord L₂ hsum₂)).filter
        (fun w => w.1 (blockElem L₂ hsum₂ A₂ r (hA ▸ hr₁)) = q.1.2 ∧ w.1 (blockElem L₂ hsum₂ B₂ s (hB ▸ hs₁)) = q.1.1)).card : ℝ)) =
      (((Finset.univ : Finset (LabeledWord L₂ hsum₂)).filter
        (fun w => w.1 (blockElem L₂ hsum₂ A₂ r (hA ▸ hr₁)) = q.1.1 ∧ w.1 (blockElem L₂ hsum₂ B₂ s (hB ▸ hs₁)) = q.1.2)).card : ℝ) /
        (Fintype.card (LabeledWord L₂ hsum₂) : ℝ) -
      (((Finset.univ : Finset (LabeledWord L₂ hsum₂)).filter
        (fun w => w.1 (blockElem L₂ hsum₂ A₂ r (hA ▸ hr₁)) = q.1.2 ∧ w.1 (blockElem L₂ hsum₂ B₂ s (hB ▸ hs₁)) = q.1.1)).card : ℝ) /
        (Fintype.card (LabeledWord L₂ hsum₂) : ℝ) := by ring
  rw [hL1, hL2, h1, h2, h3, h4]

lemma T_op_preserves_W {n : ℕ} (lam : Nat.Partition n) {v : PairVec n} (hv : isInW v) :
    isInW (T_op n lam v) := by
  dsimp only [T_op, A_op, LinearMap.smul_apply]
  intro i; rw [vertexSum_smul, evalRep_preserves_W (nu ℝ lam) hv i, mul_zero]

lemma blockElem_zero_lt_pos {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (B : Fin L.length) (hB : 0 < B.val)
    (r s : ℕ) (hr : r < L[0]'(by omega)) (hs : s < L[B.val]) :
    blockElem L hsum ⟨0, by omega⟩ r hr < blockElem L hsum B s hs := by
  have hlt_a : ∀ (M : List ℕ) (off a : ℕ) (rest : List ℕ), M = a :: rest →
      ∀ x : ℕ, off ≤ x → (blockOfAux M off x = 0 ↔ x < off + a) := by
    intro M off a rest hM x _
    rw [hM]; dsimp only [blockOfAux]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · constructor
      · intro h0; omega
      · intro hlt; exact absurd hlt h
  rcases List.exists_cons_of_length_pos (by omega : 0 < L.length) with ⟨a, rest, hL⟩
  have h1 : (blockElem L hsum ⟨0, by omega⟩ r hr).val < a := by
    have hval := congrArg Fin.val (blockOf_blockElem L hsum ⟨0, by omega⟩ r hr)
    dsimp only [blockOf] at hval
    have := (hlt_a L 0 a rest hL (blockElem L hsum ⟨0, by omega⟩ r hr).val (Nat.zero_le _)).mp hval
    omega
  have h2 : a ≤ (blockElem L hsum B s hs).val := by
    have hval := congrArg Fin.val (blockOf_blockElem L hsum B s hs)
    dsimp only [blockOf] at hval
    by_contra hlt; push Not at hlt
    have h0 := (hlt_a L 0 a rest hL (blockElem L hsum B s hs).val (Nat.zero_le _)).mpr (by omega)
    omega
  simp only [Fin.lt_def]; omega

lemma largeDouble_block_sizes {n Lt k : ℕ} (hLt : 3 ≤ Lt) (hk : Lt + 2 * k ≤ n) :
    let L := sortedParts (largeDoublePartition n Lt k hLt hk)
    ∀ B : Fin L.length,
      (B.val = 0 → L[B.val] = Lt) ∧
      (1 ≤ B.val ∧ B.val ≤ k → L[B.val] = 2) ∧
      (k + 1 ≤ B.val → L[B.val] = 1) := by
  intro L B
  have hL_eq : L = Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1) :=
    sortedParts_largeDoublePartition hLt hk
  refine ⟨fun h0 => by simp [h0, hL_eq], fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : B.val ≠ 0) with ⟨j, hj⟩
    have hB_lt : B.val < (Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1)).length :=
      hL_eq ▸ B.isLt
    have hj_lt : j < (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1).length := by
      simp at hB_lt ⊢; omega
    have hval : L[B.val] = (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1)[j]'hj_lt := by
      simp [hL_eq, hj]
    rw [hval, List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : B.val ≠ 0) with ⟨j, hj⟩
    have hB_lt : B.val < (Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1)).length :=
      hL_eq ▸ B.isLt
    have hj_lt : j < (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1).length := by
      simp at hB_lt ⊢; omega
    have hval : L[B.val] = (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1)[j]'hj_lt := by
      simp [hL_eq, hj]
    rw [hval, List.getElem_append_right (by simp; omega)]
    simp [List.getElem_replicate]

lemma largeDouble_P_in_sum {n Lt k : ℕ} (hLt : 3 ≤ Lt) (hLt2 : Lt + 2 ≤ n) (hk : Lt + 2 * k ≤ n)
    (u v : PairVec n) :
    let lam := largeDoublePartition n Lt k hLt hk
    let L := sortedParts lam
    let hsum := sortedParts_sum lam
    let lam0 := largeDoublePartition n Lt 0 hLt (by omega)
    let L0 := sortedParts lam0
    let hs0 := sortedParts_sum lam0
    have hL_pos : 0 < L.length := by dsimp only [L, lam]; rw [sortedParts_largeDoublePartition hLt hk]; simp
    have hL0_pos : 0 < L0.length := by dsimp only [L0, lam0]; rw [sortedParts_largeDoublePartition hLt (by omega)]; simp
    let A0 : Fin L.length := ⟨0, hL_pos⟩
    let A0_0 : Fin L0.length := ⟨0, hL0_pos⟩
    have hL0_0 : L0[A0_0.val] = Lt := by
      have h := sortedParts_largeDoublePartition (n := n) (k := 0) hLt (by omega)
      simp [A0_0, L0, lam0, h]
    (∑ p ∈ (Finset.univ : Finset (PairIdx n)).filter
        (fun p => blockOf L hsum p.1.1 = A0 ∧ blockOf L hsum p.1.2 = A0),
      pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) u *
      pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) v) =
    ∑ rs ∈ (Finset.range Lt ×ˢ Finset.range Lt).filter (fun rs => rs.1 < rs.2),
      if h : rs.1 < rs.2 ∧ rs.2 < Lt then
        let p0 : PairIdx n := ⟨(blockElem L0 hs0 A0_0 rs.1 (by rw [hL0_0]; omega),
          blockElem L0 hs0 A0_0 rs.2 (by rw [hL0_0]; omega)),
          blockElem_strictMono L0 hs0 A0_0 (by rw [hL0_0]; omega) (by rw [hL0_0]; omega) h.1⟩
        let w := ((Fintype.card (LabeledWord L0 hs0) : ℝ)⁻¹) • colVec L0 hs0 (-1) p0
        pairDot (projW n w) u * pairDot (projW n w) v
      else 0 := by
  intro lam L hsum lam0 L0 hs0 hL_pos hL0_pos A0 A0_0 hL0_0
  have hLA0 : L[A0.val] = Lt := by
    have h := sortedParts_largeDoublePartition hLt hk
    simp [A0, L, lam, h]
  refine Finset.sum_bij (fun p _ => (rankOf L hsum p.1.1, rankOf L hsum p.1.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1, hx1⟩
    rcases rankOf_lt_and_eq L hsum p.1.2 with ⟨hr2, hx2⟩
    have hL1 : L[(blockOf L hsum p.1.1).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) h.1).trans hLA0
    have hL2 : L[(blockOf L hsum p.1.2).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) h.2).trans hLA0
    have hr1' : rankOf L hsum p.1.1 < L[A0.val] := by rw [hLA0, ← hL1]; exact hr1
    have hr2' : rankOf L hsum p.1.2 < L[A0.val] := by rw [hLA0, ← hL2]; exact hr2
    have h1' : p.1.1 = blockElem L hsum A0 (rankOf L hsum p.1.1) hr1' :=
      hx1.trans (blockElem_congr L hsum hr1 hr1' h.1 rfl)
    have h2' : p.1.2 = blockElem L hsum A0 (rankOf L hsum p.1.2) hr2' :=
      hx2.trans (blockElem_congr L hsum hr2 hr2' h.2 rfl)
    have hrs : rankOf L hsum p.1.1 < rankOf L hsum p.1.2 :=
      (blockElem_lt_iff L hsum A0 hr1' hr2').mp (by rw [← h1', ← h2']; exact p.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hrs⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
    rcases rankOf_lt_and_eq L hsum p₁.1.1 with ⟨hr11, hx11⟩
    rcases rankOf_lt_and_eq L hsum p₁.1.2 with ⟨hr12, hx12⟩
    rcases rankOf_lt_and_eq L hsum p₂.1.1 with ⟨hr21, hx21⟩
    rcases rankOf_lt_and_eq L hsum p₂.1.2 with ⟨hr22, hx22⟩
    have hreq : rankOf L hsum p₁.1.1 = rankOf L hsum p₂.1.1 := congrArg Prod.fst heq
    have hseq : rankOf L hsum p₁.1.2 = rankOf L hsum p₂.1.2 := congrArg Prod.snd heq
    apply Subtype.ext; apply Prod.ext
    · exact hx11.trans ((blockElem_congr L hsum hr11 hr21 (h1.1.trans h2.1.symm) hreq).trans hx21.symm)
    · exact hx12.trans ((blockElem_congr L hsum hr12 hr22 (h1.2.trans h2.2.symm) hseq).trans hx22.symm)
  · intro ⟨r, s⟩ hrs_mem
    rcases Finset.mem_filter.mp hrs_mem with ⟨hprod, hrs⟩
    rcases Finset.mem_product.mp hprod with ⟨hr, hs⟩
    have hrlt : r < Lt := Finset.mem_range.mp hr
    have hslt : s < Lt := Finset.mem_range.mp hs
    let p : PairIdx n := ⟨(blockElem L hsum A0 r (by rw [hLA0]; omega),
      blockElem L hsum A0 s (by rw [hLA0]; omega)),
      blockElem_strictMono L hsum A0 (by rw [hLA0]; omega) (by rw [hLA0]; omega) hrs⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_blockElem _ _ _ _ _, blockOf_blockElem _ _ _ _ _⟩,
      Prod.ext (rankOf_blockElem _ _ _ _ _) (rankOf_blockElem _ _ _ _ _)⟩
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1, hx1⟩
    rcases rankOf_lt_and_eq L hsum p.1.2 with ⟨hr2, hx2⟩
    have hL1 : L[(blockOf L hsum p.1.1).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) h.1).trans hLA0
    have hL2 : L[(blockOf L hsum p.1.2).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) h.2).trans hLA0
    have hr1' : rankOf L hsum p.1.1 < L[A0.val] := by rw [hLA0, ← hL1]; exact hr1
    have hr2' : rankOf L hsum p.1.2 < L[A0.val] := by rw [hLA0, ← hL2]; exact hr2
    have h1' : p.1.1 = blockElem L hsum A0 (rankOf L hsum p.1.1) hr1' :=
      hx1.trans (blockElem_congr L hsum hr1 hr1' h.1 rfl)
    have h2' : p.1.2 = blockElem L hsum A0 (rankOf L hsum p.1.2) hr2' :=
      hx2.trans (blockElem_congr L hsum hr2 hr2' h.2 rfl)
    have hrs : rankOf L hsum p.1.1 < rankOf L hsum p.1.2 :=
      (blockElem_lt_iff L hsum A0 hr1' hr2').mp (by rw [← h1', ← h2']; exact p.2)
    have hslt : rankOf L hsum p.1.2 < Lt := by rw [← hLA0]; exact hr2'
    have hp_eq : p = ⟨(blockElem L hsum A0 (rankOf L hsum p.1.1) hr1',
      blockElem L hsum A0 (rankOf L hsum p.1.2) hr2'),
      blockElem_strictMono L hsum A0 hr1' hr2' hrs⟩ :=
      Subtype.ext (Prod.ext h1' h2')
    have hcol_eq : ((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p =
        ((Fintype.card (LabeledWord L0 hs0) : ℝ)⁻¹) •
          colVec L0 hs0 (-1) ⟨(blockElem L0 hs0 A0_0 (rankOf L hsum p.1.1) (by rw [hL0_0]; omega),
            blockElem L0 hs0 A0_0 (rankOf L hsum p.1.2) (by rw [hL0_0]; omega)),
            blockElem_strictMono L0 hs0 A0_0 (by rw [hL0_0]; omega) (by rw [hL0_0]; omega) hrs⟩ := by
      funext q; simp only [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
      conv_lhs => rw [hp_eq]
      rw [colVec_norm_same_block_indep L hsum A0 _ _ hrs hr2' q,
          colVec_norm_same_block_indep L0 hs0 A0_0 _ _ hrs (by rw [hL0_0]; omega) q, hLA0, hL0_0]
    rw [dite_eq_left ⟨hrs, hslt⟩, hcol_eq]

lemma largeDouble_P_db_sum {n Lt k : ℕ} (hLt : 3 ≤ Lt) (hLt2 : Lt + 2 ≤ n) (hk : Lt + 2 * k ≤ n)
    (u v : PairVec n) :
    let lam := largeDoublePartition n Lt k hLt hk
    let L := sortedParts lam
    let hsum := sortedParts_sum lam
    let lam1 := largeDoublePartition n Lt 1 hLt (by omega)
    let L1 := sortedParts lam1
    let hs1 := sortedParts_sum lam1
    have hL_pos : 0 < L.length := by dsimp only [L, lam]; rw [sortedParts_largeDoublePartition hLt hk]; simp
    have hL1_len : 2 ≤ L1.length := by
      dsimp only [L1, lam1]; rw [sortedParts_largeDoublePartition (n := n) (k := 1) hLt (by omega)]; simp
    let A0 : Fin L.length := ⟨0, hL_pos⟩
    let A1_0 : Fin L1.length := ⟨0, by omega⟩
    let D1_1 : Fin L1.length := ⟨1, by omega⟩
    have hL1_0 : L1[A1_0.val] = Lt := by
      have h := sortedParts_largeDoublePartition (n := n) (k := 1) hLt (by omega)
      simp [A1_0, L1, lam1, h]
    have hL1_1 : L1[D1_1.val] = 2 := by
      have h := sortedParts_largeDoublePartition (n := n) (k := 1) hLt (by omega)
      simp [D1_1, L1, lam1, h]
    (∑ p ∈ (Finset.univ : Finset (PairIdx n)).filter
        (fun p => blockOf L hsum p.1.1 = A0 ∧ L[(blockOf L hsum p.1.2).val] = 2),
      pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) u *
      pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) v) =
    (k : ℝ) * ∑ r ∈ Finset.range Lt, ∑ s ∈ Finset.range 2,
      if hr : r < Lt then if hs : s < 2 then
        let p1 : PairIdx n := ⟨(blockElem L1 hs1 A1_0 r (by rw [hL1_0]; omega),
          blockElem L1 hs1 D1_1 s (by rw [hL1_1]; omega)),
          blockElem_zero_lt_pos L1 hs1 D1_1 (by simp [D1_1]) r s
            (by change r < L1[A1_0.val]; rw [hL1_0]; omega) (by rw [hL1_1]; omega)⟩
        let w := ((Fintype.card (LabeledWord L1 hs1) : ℝ)⁻¹) • colVec L1 hs1 (-1) p1
        pairDot (projW n w) u * pairDot (projW n w) v
      else 0 else 0 := by
  intro lam L hsum lam1 L1 hs1 hL_pos hL1_len A0 A1_0 D1_1 hL1_0 hL1_1
  have hL_eq : L = Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1) :=
    sortedParts_largeDoublePartition hLt hk
  have hLA0 : L[A0.val] = Lt := by simp [A0, hL_eq]
  have hL_block := largeDouble_block_sizes hLt hk
  let Dbs := Finset.univ.filter (fun B : Fin L.length => L[B.val] = 2)
  have hDbs_card : Dbs.card = k := by
    rw [card_filter_getElem_eq, hL_eq, List.count_cons_of_ne (by omega), List.count_append,
        List.count_replicate_self, List.count_replicate]
    simp
  suffices hbij :
      (∑ p ∈ (Finset.univ : Finset (PairIdx n)).filter
          (fun p => blockOf L hsum p.1.1 = A0 ∧ L[(blockOf L hsum p.1.2).val] = 2),
        pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) u *
        pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) v) =
      ∑ _B ∈ Dbs, ∑ r ∈ Finset.range Lt, ∑ s ∈ Finset.range 2,
        if hr : r < Lt then if hs : s < 2 then
          let p1 : PairIdx n := ⟨(blockElem L1 hs1 A1_0 r (by rw [hL1_0]; omega),
            blockElem L1 hs1 D1_1 s (by rw [hL1_1]; omega)),
            blockElem_zero_lt_pos L1 hs1 D1_1 (by simp [D1_1]) r s
              (by change r < L1[A1_0.val]; rw [hL1_0]; omega) (by rw [hL1_1]; omega)⟩
          let w := ((Fintype.card (LabeledWord L1 hs1) : ℝ)⁻¹) • colVec L1 hs1 (-1) p1
          pairDot (projW n w) u * pairDot (projW n w) v
        else 0 else 0 by
    rw [hbij, Finset.sum_const, hDbs_card, nsmul_eq_mul]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => ((blockOf L hsum p.1.2, rankOf L hsum p.1.1), rankOf L hsum p.1.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1, _⟩
    rcases rankOf_lt_and_eq L hsum p.1.2 with ⟨hr2, _⟩
    have hL1' : L[(blockOf L hsum p.1.1).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) h.1).trans hLA0
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, Finset.mem_range.mpr ?_⟩,
      Finset.mem_range.mpr ?_⟩
    · dsimp only; omega
    · dsimp only; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
    rcases rankOf_lt_and_eq L hsum p₁.1.1 with ⟨hr11, hx11⟩
    rcases rankOf_lt_and_eq L hsum p₁.1.2 with ⟨hr12, hx12⟩
    rcases rankOf_lt_and_eq L hsum p₂.1.1 with ⟨hr21, hx21⟩
    rcases rankOf_lt_and_eq L hsum p₂.1.2 with ⟨hr22, hx22⟩
    have hBeq : blockOf L hsum p₁.1.2 = blockOf L hsum p₂.1.2 := congrArg (fun x => x.1.1) heq
    have hreq : rankOf L hsum p₁.1.1 = rankOf L hsum p₂.1.1 := congrArg (fun x => x.1.2) heq
    have hseq : rankOf L hsum p₁.1.2 = rankOf L hsum p₂.1.2 := congrArg Prod.snd heq
    apply Subtype.ext; apply Prod.ext
    · exact hx11.trans ((blockElem_congr L hsum hr11 hr21 (h1.1.trans h2.1.symm) hreq).trans hx21.symm)
    · exact hx12.trans ((blockElem_congr L hsum hr12 hr22 hBeq hseq).trans hx22.symm)
  · intro ⟨⟨B, r⟩, s⟩ hmem
    rcases Finset.mem_product.mp hmem with ⟨hBr, hs⟩
    rcases Finset.mem_product.mp hBr with ⟨hB, hr⟩
    have hB2 : L[B.val] = 2 := (Finset.mem_filter.mp hB).2
    have hBpos : 0 < B.val := by
      by_contra h0; have hB0 : B.val = 0 := by omega
      have hBLt : L[B.val] = Lt := (hL_block B).1 hB0
      omega
    have hrlt : r < Lt := Finset.mem_range.mp hr
    have hslt : s < 2 := Finset.mem_range.mp hs
    let p : PairIdx n := ⟨(blockElem L hsum A0 r (by rw [hLA0]; omega), blockElem L hsum B s (by omega)),
      blockElem_zero_lt_pos L hsum B hBpos r s (by change r < L[A0.val]; rw [hLA0]; omega) (by omega)⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_blockElem _ _ _ _ _,
      by rw [get_blockOf_blockElem]; exact hB2⟩, ?_⟩
    exact Prod.ext (Prod.ext (blockOf_blockElem _ _ _ _ _) (rankOf_blockElem _ _ _ _ _)) (rankOf_blockElem _ _ _ _ _)
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1, hx1⟩
    rcases rankOf_lt_and_eq L hsum p.1.2 with ⟨hr2, hx2⟩
    have hL1' : L[(blockOf L hsum p.1.1).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) h.1).trans hLA0
    have hr1' : rankOf L hsum p.1.1 < L[A0.val] := by rw [hLA0, ← hL1']; exact hr1
    have hx1' : p.1.1 = blockElem L hsum A0 (rankOf L hsum p.1.1) hr1' :=
      hx1.trans (blockElem_congr L hsum hr1 hr1' h.1 rfl)
    have hrlt : rankOf L hsum p.1.1 < Lt := by rw [← hLA0]; exact hr1'
    have hslt : rankOf L hsum p.1.2 < 2 := by rw [← h.2]; exact hr2
    have hAB : A0 ≠ blockOf L hsum p.1.2 := fun heq => by
      have h2 := (congrArg (fun c : Fin L.length => L[c.val]) heq).trans h.2; omega
    have hA1D1 : A1_0 ≠ D1_1 := by intro heq; have := congrArg Fin.val heq; dsimp [A1_0, D1_1] at this; omega
    have hlt1 : blockElem L hsum A0 (rankOf L hsum p.1.1) hr1' <
        blockElem L hsum (blockOf L hsum p.1.2) (rankOf L hsum p.1.2) hr2 := by rw [← hx1', ← hx2]; exact p.2
    have hlt2 : blockElem L1 hs1 A1_0 (rankOf L hsum p.1.1) (by rw [hL1_0]; omega) <
        blockElem L1 hs1 D1_1 (rankOf L hsum p.1.2) (by rw [hL1_1]; omega) :=
      blockElem_zero_lt_pos L1 hs1 D1_1 (by simp [D1_1]) _ _
        (by change _ < L1[A1_0.val]; rw [hL1_0]; omega) (by rw [hL1_1]; omega)
    have hcol := colVec_norm_diff_block_indep L L1 hsum hs1 A0 (blockOf L hsum p.1.2) A1_0 D1_1 hAB hA1D1
      (hLA0.trans hL1_0.symm) (h.2.trans hL1_1.symm) _ _ hr1' hr2 hlt1 hlt2
    have hp_eq : p = ⟨(blockElem L hsum A0 (rankOf L hsum p.1.1) hr1',
        blockElem L hsum (blockOf L hsum p.1.2) (rankOf L hsum p.1.2) hr2), hlt1⟩ :=
      Subtype.ext (Prod.ext hx1' hx2)
    have hcol' : ((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p =
        ((Fintype.card (LabeledWord L1 hs1) : ℝ)⁻¹) •
          colVec L1 hs1 (-1) ⟨(blockElem L1 hs1 A1_0 (rankOf L hsum p.1.1) (by rw [hL1_0]; omega),
            blockElem L1 hs1 D1_1 (rankOf L hsum p.1.2) (by rw [hL1_1]; omega)), hlt2⟩ := by
      conv_lhs => rw [hp_eq]
      exact hcol
    dsimp only
    rw [dite_eq_left hrlt, dite_eq_left hslt, hcol']

lemma largeDouble_P_sg_sum {n Lt k : ℕ} (hLt : 3 ≤ Lt) (hLt2 : Lt + 2 ≤ n) (hk : Lt + 2 * k ≤ n)
    (u v : PairVec n) :
    let lam := largeDoublePartition n Lt k hLt hk
    let L := sortedParts lam
    let hsum := sortedParts_sum lam
    let lam0 := largeDoublePartition n Lt 0 hLt (by omega)
    let L0 := sortedParts lam0
    let hs0 := sortedParts_sum lam0
    have hL_pos : 0 < L.length := by dsimp only [L, lam]; rw [sortedParts_largeDoublePartition hLt hk]; simp
    have hL0_len : 2 ≤ L0.length := by
      dsimp only [L0, lam0]; rw [sortedParts_largeDoublePartition (n := n) (k := 0) hLt (by omega)]; simp; omega
    let A0 : Fin L.length := ⟨0, hL_pos⟩
    let A0_0 : Fin L0.length := ⟨0, by omega⟩
    let S0_1 : Fin L0.length := ⟨1, by omega⟩
    have hL0_0 : L0[A0_0.val] = Lt := by
      have h := sortedParts_largeDoublePartition (n := n) (k := 0) hLt (by omega)
      simp [A0_0, L0, lam0, h]
    have hL0_1 : L0[S0_1.val] = 1 := by
      have h := sortedParts_largeDoublePartition (n := n) (k := 0) hLt (by omega)
      simp [S0_1, L0, lam0, h]
    (∑ p ∈ (Finset.univ : Finset (PairIdx n)).filter
        (fun p => blockOf L hsum p.1.1 = A0 ∧ L[(blockOf L hsum p.1.2).val] = 1),
      pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) u *
      pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) v) =
    (((n - Lt : ℕ) : ℝ) - 2 * (k : ℝ)) * ∑ r ∈ Finset.range Lt,
      if hr : r < Lt then
        let p0 : PairIdx n := ⟨(blockElem L0 hs0 A0_0 r (by rw [hL0_0]; omega),
          blockElem L0 hs0 S0_1 0 (by rw [hL0_1]; omega)),
          blockElem_zero_lt_pos L0 hs0 S0_1 (by simp [S0_1]) r 0
            (by change r < L0[A0_0.val]; rw [hL0_0]; omega) (by rw [hL0_1]; omega)⟩
        let w := ((Fintype.card (LabeledWord L0 hs0) : ℝ)⁻¹) • colVec L0 hs0 (-1) p0
        pairDot (projW n w) u * pairDot (projW n w) v
      else 0 := by
  intro lam L hsum lam0 L0 hs0 hL_pos hL0_len A0 A0_0 S0_1 hL0_0 hL0_1
  have hL_eq : L = Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1) :=
    sortedParts_largeDoublePartition hLt hk
  have hLA0 : L[A0.val] = Lt := by simp [A0, hL_eq]
  have hL_block := largeDouble_block_sizes hLt hk
  let Sgs := Finset.univ.filter (fun B : Fin L.length => L[B.val] = 1)
  have hSgs_card : Sgs.card = n - Lt - 2 * k := by
    rw [card_filter_getElem_eq, hL_eq, List.count_cons_of_ne (by omega), List.count_append,
        List.count_replicate, List.count_replicate_self]
    simp
  have hcast_m : ((n - Lt - 2 * k : ℕ) : ℝ) = ((n - Lt : ℕ) : ℝ) - 2 * (k : ℝ) := by
    have h : (n - Lt - 2 * k) + 2 * k = n - Lt := by omega
    have hr : ((n - Lt - 2 * k : ℕ) : ℝ) + 2 * (k : ℝ) = ((n - Lt : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  suffices hbij :
      (∑ p ∈ (Finset.univ : Finset (PairIdx n)).filter
          (fun p => blockOf L hsum p.1.1 = A0 ∧ L[(blockOf L hsum p.1.2).val] = 1),
        pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) u *
        pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) v) =
      ∑ _B ∈ Sgs, ∑ r ∈ Finset.range Lt,
        if hr : r < Lt then
          let p0 : PairIdx n := ⟨(blockElem L0 hs0 A0_0 r (by rw [hL0_0]; omega),
            blockElem L0 hs0 S0_1 0 (by rw [hL0_1]; omega)),
            blockElem_zero_lt_pos L0 hs0 S0_1 (by simp [S0_1]) r 0
              (by change r < L0[A0_0.val]; rw [hL0_0]; omega) (by rw [hL0_1]; omega)⟩
          let w := ((Fintype.card (LabeledWord L0 hs0) : ℝ)⁻¹) • colVec L0 hs0 (-1) p0
          pairDot (projW n w) u * pairDot (projW n w) v
        else 0 by
    rw [hbij, Finset.sum_const, hSgs_card, nsmul_eq_mul, hcast_m]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => (blockOf L hsum p.1.2, rankOf L hsum p.1.1)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1, _⟩
    have hL1' : L[(blockOf L hsum p.1.1).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) h.1).trans hLA0
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, Finset.mem_range.mpr (by omega)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
    rcases rankOf_lt_and_eq L hsum p₁.1.1 with ⟨hr11, hx11⟩
    rcases rankOf_lt_and_eq L hsum p₁.1.2 with ⟨hr12, hx12⟩
    rcases rankOf_lt_and_eq L hsum p₂.1.1 with ⟨hr21, hx21⟩
    rcases rankOf_lt_and_eq L hsum p₂.1.2 with ⟨hr22, hx22⟩
    have hBeq : blockOf L hsum p₁.1.2 = blockOf L hsum p₂.1.2 := congrArg Prod.fst heq
    have hreq : rankOf L hsum p₁.1.1 = rankOf L hsum p₂.1.1 := congrArg Prod.snd heq
    have hseq : rankOf L hsum p₁.1.2 = rankOf L hsum p₂.1.2 := by omega
    apply Subtype.ext; apply Prod.ext
    · exact hx11.trans ((blockElem_congr L hsum hr11 hr21 (h1.1.trans h2.1.symm) hreq).trans hx21.symm)
    · exact hx12.trans ((blockElem_congr L hsum hr12 hr22 hBeq hseq).trans hx22.symm)
  · intro ⟨B, r⟩ hBr
    rcases Finset.mem_product.mp hBr with ⟨hB, hr⟩
    have hB1 : L[B.val] = 1 := (Finset.mem_filter.mp hB).2
    have hBpos : 0 < B.val := by
      by_contra h0; have hB0 : B.val = 0 := by omega
      have hBLt : L[B.val] = Lt := (hL_block B).1 hB0
      omega
    have hrlt : r < Lt := Finset.mem_range.mp hr
    let p : PairIdx n := ⟨(blockElem L hsum A0 r (by rw [hLA0]; omega), blockElem L hsum B 0 (by omega)),
      blockElem_zero_lt_pos L hsum B hBpos r 0 (by change r < L[A0.val]; rw [hLA0]; omega) (by omega)⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_blockElem _ _ _ _ _,
      by rw [get_blockOf_blockElem]; exact hB1⟩,
      Prod.ext (blockOf_blockElem _ _ _ _ _) (rankOf_blockElem _ _ _ _ _)⟩
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rcases rankOf_lt_and_eq L hsum p.1.1 with ⟨hr1, hx1⟩
    rcases rankOf_lt_and_eq L hsum p.1.2 with ⟨hr2, hx2⟩
    have hL1' : L[(blockOf L hsum p.1.1).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) h.1).trans hLA0
    have hr1' : rankOf L hsum p.1.1 < L[A0.val] := by rw [hLA0, ← hL1']; exact hr1
    have hx1' : p.1.1 = blockElem L hsum A0 (rankOf L hsum p.1.1) hr1' :=
      hx1.trans (blockElem_congr L hsum hr1 hr1' h.1 rfl)
    have hr2_0 : rankOf L hsum p.1.2 = 0 := by omega
    have hx2' : p.1.2 = blockElem L hsum (blockOf L hsum p.1.2) 0 (by omega) :=
      hx2.trans (blockElem_congr L hsum hr2 (by omega) rfl hr2_0)
    have hrlt : rankOf L hsum p.1.1 < Lt := by rw [← hLA0]; exact hr1'
    have hAB : A0 ≠ blockOf L hsum p.1.2 := fun heq => by
      have h2 := (congrArg (fun c : Fin L.length => L[c.val]) heq).trans h.2; omega
    have hA0S0 : A0_0 ≠ S0_1 := by intro heq; have := congrArg Fin.val heq; dsimp [A0_0, S0_1] at this; omega
    have hlt1 : blockElem L hsum A0 (rankOf L hsum p.1.1) hr1' <
        blockElem L hsum (blockOf L hsum p.1.2) 0 (by omega) := by rw [← hx1', ← hx2']; exact p.2
    have hlt2 : blockElem L0 hs0 A0_0 (rankOf L hsum p.1.1) (by rw [hL0_0]; omega) <
        blockElem L0 hs0 S0_1 0 (by rw [hL0_1]; omega) :=
      blockElem_zero_lt_pos L0 hs0 S0_1 (by simp [S0_1]) _ 0
        (by change _ < L0[A0_0.val]; rw [hL0_0]; omega) (by rw [hL0_1]; omega)
    have hcol := colVec_norm_diff_block_indep L L0 hsum hs0 A0 (blockOf L hsum p.1.2) A0_0 S0_1 hAB hA0S0
      (hLA0.trans hL0_0.symm) (h.2.trans hL0_1.symm) _ 0 hr1' (by omega) hlt1 hlt2
    have hp_eq : p = ⟨(blockElem L hsum A0 (rankOf L hsum p.1.1) hr1',
        blockElem L hsum (blockOf L hsum p.1.2) 0 (by omega)), hlt1⟩ :=
      Subtype.ext (Prod.ext hx1' hx2')
    have hcol' : ((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p =
        ((Fintype.card (LabeledWord L0 hs0) : ℝ)⁻¹) •
          colVec L0 hs0 (-1) ⟨(blockElem L0 hs0 A0_0 (rankOf L hsum p.1.1) (by rw [hL0_0]; omega),
            blockElem L0 hs0 S0_1 0 (by rw [hL0_1]; omega)), hlt2⟩ := by
      conv_lhs => rw [hp_eq]
      exact hcol
    dsimp only
    rw [dite_eq_left hrlt, hcol']

/-- Affine `k`-dependence on `W_n`: for `Lt ≥ 3`, `Lt + 2 ≤ n`, and `k, l` with `Lt + 2*k ≤ n`,
`Lt + 2*l ≤ n`, there exists a `k`-independent linear map `B_op : PairVec n →ₗ[ℝ] PairVec n`
(preserving `W_n`) such that for every `k` (`Lt + 2*k ≤ n`) and every `v ∈ W_n`,
`T_op n (largeDoublePartition n Lt k _ _) v = T_op n (largeDoublePartition n Lt 0 _ _) v + (k : ℝ) • B_op v`! -/
theorem T_op_largeDouble_affine_W {n Lt : ℕ} (hLt : 3 ≤ Lt) (hLt2 : Lt + 2 ≤ n) :
    ∃ B_op : PairVec n →ₗ[ℝ] PairVec n,
      (∀ v, isInW v → isInW (B_op v)) ∧
      ∀ (k : ℕ) (hk : Lt + 2 * k ≤ n) (v : PairVec n), isInW v →
        T_op n (largeDoublePartition n Lt k hLt hk) v =
          T_op n (largeDoublePartition n Lt 0 hLt (by omega)) v + (k : ℝ) • B_op v := by
  let lam0 := largeDoublePartition n Lt 0 hLt (by omega)
  let lam1 := largeDoublePartition n Lt 1 hLt (by omega)
  let B_op : PairVec n →ₗ[ℝ] PairVec n := T_op n lam1 - T_op n lam0
  have hB_W : ∀ v, isInW v → isInW (B_op v) := by
    intro v hv
    have h0 : isInW (T_op n lam0 v) := T_op_preserves_W lam0 hv
    have h1 : isInW (T_op n lam1 v) := T_op_preserves_W lam1 hv
    intro i
    have hadd := vertexSum_add (-1) (T_op n lam1 v - T_op n lam0 v) (T_op n lam0 v) i
    rw [sub_add_cancel, h1 i, h0 i] at hadd
    change vertexSum (-1) (T_op n lam1 v - T_op n lam0 v) i = 0
    linarith
  refine ⟨B_op, hB_W, ?_⟩
  let L0 := sortedParts lam0; let hs0 := sortedParts_sum lam0
  let L1 := sortedParts lam1; let hs1 := sortedParts_sum lam1
  have hL0_len : 2 ≤ L0.length := by
    dsimp only [L0, lam0]; rw [sortedParts_largeDoublePartition (n := n) (k := 0) hLt (by omega)]; simp; omega
  have hL1_len : 2 ≤ L1.length := by
    dsimp only [L1, lam1]; rw [sortedParts_largeDoublePartition (n := n) (k := 1) hLt (by omega)]; simp
  let A0_0 : Fin L0.length := ⟨0, by omega⟩
  let S0_1 : Fin L0.length := ⟨1, by omega⟩
  let A1_0 : Fin L1.length := ⟨0, by omega⟩
  let D1_1 : Fin L1.length := ⟨1, by omega⟩
  have hL0_0 : L0[A0_0.val] = Lt := by
    have h := sortedParts_largeDoublePartition (n := n) (k := 0) hLt (by omega); simp [A0_0, L0, lam0, h]
  have hL0_1 : L0[S0_1.val] = 1 := by
    have h := sortedParts_largeDoublePartition (n := n) (k := 0) hLt (by omega); simp [S0_1, L0, lam0, h]
  have hL1_0 : L1[A1_0.val] = Lt := by
    have h := sortedParts_largeDoublePartition (n := n) (k := 1) hLt (by omega); simp [A1_0, L1, lam1, h]
  have hL1_1 : L1[D1_1.val] = 2 := by
    have h := sortedParts_largeDoublePartition (n := n) (k := 1) hLt (by omega); simp [D1_1, L1, lam1, h]
  let Q_in (u v : PairVec n) : ℝ :=
    ∑ rs ∈ (Finset.range Lt ×ˢ Finset.range Lt).filter (fun rs => rs.1 < rs.2),
      if h : rs.1 < rs.2 ∧ rs.2 < Lt then
        let p0 : PairIdx n := ⟨(blockElem L0 hs0 A0_0 rs.1 (by rw [hL0_0]; omega),
          blockElem L0 hs0 A0_0 rs.2 (by rw [hL0_0]; omega)),
          blockElem_strictMono L0 hs0 A0_0 (by rw [hL0_0]; omega) (by rw [hL0_0]; omega) h.1⟩
        let w := ((Fintype.card (LabeledWord L0 hs0) : ℝ)⁻¹) • colVec L0 hs0 (-1) p0
        pairDot (projW n w) u * pairDot (projW n w) v
      else 0
  let Q_db (u v : PairVec n) : ℝ :=
    ∑ r ∈ Finset.range Lt, ∑ s ∈ Finset.range 2,
      if hr : r < Lt then if hs : s < 2 then
        let p1 : PairIdx n := ⟨(blockElem L1 hs1 A1_0 r (by rw [hL1_0]; omega),
          blockElem L1 hs1 D1_1 s (by rw [hL1_1]; omega)),
          blockElem_zero_lt_pos L1 hs1 D1_1 (by simp [D1_1]) r s
            (by change r < L1[A1_0.val]; rw [hL1_0]; omega) (by rw [hL1_1]; omega)⟩
        let w := ((Fintype.card (LabeledWord L1 hs1) : ℝ)⁻¹) • colVec L1 hs1 (-1) p1
        pairDot (projW n w) u * pairDot (projW n w) v
      else 0 else 0
  let Q_sg (u v : PairVec n) : ℝ :=
    ∑ r ∈ Finset.range Lt,
      if hr : r < Lt then
        let p0 : PairIdx n := ⟨(blockElem L0 hs0 A0_0 r (by rw [hL0_0]; omega),
          blockElem L0 hs0 S0_1 0 (by rw [hL0_1]; omega)),
          blockElem_zero_lt_pos L0 hs0 S0_1 (by simp [S0_1]) r 0
            (by change r < L0[A0_0.val]; rw [hL0_0]; omega) (by rw [hL0_1]; omega)⟩
        let w := ((Fintype.card (LabeledWord L0 hs0) : ℝ)⁻¹) • colVec L0 hs0 (-1) p0
        pairDot (projW n w) u * pairDot (projW n w) v
      else 0
  let C' : ℝ := 2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
  let D' : ℝ := 2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))
  have hformula : ∀ (k : ℕ) (hk : Lt + 2 * k ≤ n) (u v : PairVec n), isInW u → isInW v →
      pairDot u (T_op n (largeDoublePartition n Lt k hLt hk) v) =
        Q_in u v + (k : ℝ) * Q_db u v + (((n - Lt : ℕ) : ℝ) - 2 * (k : ℝ)) * Q_sg u v +
        (k : ℝ) * (C' ^ 2 + 2 * ((n - Lt - 2 : ℕ) : ℝ) * D' ^ 2) * pairDot (gVec n) u * pairDot (gVec n) v := by
    intro k hk u v hu hv
    let lam := largeDoublePartition n Lt k hLt hk
    let L := sortedParts lam; let hsum := sortedParts_sum lam
    have hL_eq : L = Lt :: (List.replicate k 2 ++ List.replicate (n - Lt - 2 * k) 1) :=
      sortedParts_largeDoublePartition hLt hk
    have hL_pos : 0 < L.length := by rw [hL_eq]; simp
    let A0 : Fin L.length := ⟨0, hL_pos⟩
    have hLA0 : L[A0.val] = Lt := by simp [A0, hL_eq]
    have hL_block := largeDouble_block_sizes hLt hk
    have hLW_ne : (Fintype.card (LabeledWord L hsum) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_labeledWord_pos L hsum))
    let fNorm (p : PairIdx n) : ℝ :=
      pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) u *
      pairDot (projW n (((Fintype.card (LabeledWord L hsum) : ℝ)⁻¹) • colVec L hsum (-1) p)) v
    have hT_dot : pairDot u (T_op n lam v) = ∑ p : PairIdx n, fNorm p := by
      dsimp only [T_op, LinearMap.smul_apply]
      rw [pairDot_smul_right]
      have h1 : (D_factor lam : ℝ) / (Fintype.card (LabeledWord L hsum) : ℝ) ^ 2 *
          pairDot u (A_op n (-1) (by norm_num) lam v) =
          ((Fintype.card (LabeledWord L hsum) : ℝ) ^ 2)⁻¹ *
          ((D_factor lam : ℝ) * pairDot u (A_op n (-1) (by norm_num) lam v)) := by ring
      rw [h1, pairDot_A_op_W_eq_sum_projW_colVec (by omega) lam hu hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [fNorm]; rw [map_smul, pairDot_smul_left, pairDot_smul_left]; ring
    rw [hT_dot]
    have hA0_init : ∀ x y : Fin n, x < y → blockOf L hsum y = A0 → blockOf L hsum x = A0 := by
      intro x y hxy hy
      have hlt_a : ∀ z : Fin n, blockOf L hsum z = A0 ↔ z.val < Lt := by
        intro z
        have hval : (blockOf L hsum z).val = blockOfAux L 0 z.val := rfl
        rw [Fin.ext_iff, hval]; dsimp only [A0]
        rw [hL_eq]; dsimp only [blockOfAux]
        split_ifs with h
        · constructor <;> intro _ <;> omega
        · constructor <;> intro _ <;> omega
      exact (hlt_a x).mpr (lt_trans hxy ((hlt_a y).mp hy))
    let P_in := (Finset.univ : Finset (PairIdx n)).filter (fun p => blockOf L hsum p.1.1 = A0 ∧ blockOf L hsum p.1.2 = A0)
    let P_db := (Finset.univ : Finset (PairIdx n)).filter (fun p => blockOf L hsum p.1.1 = A0 ∧ L[(blockOf L hsum p.1.2).val] = 2)
    let P_sg := (Finset.univ : Finset (PairIdx n)).filter (fun p => blockOf L hsum p.1.1 = A0 ∧ L[(blockOf L hsum p.1.2).val] = 1)
    let P_sm := (Finset.univ : Finset (PairIdx n)).filter (fun p => L[(blockOf L hsum p.1.1).val] ≤ 2 ∧ L[(blockOf L hsum p.1.2).val] ≤ 2)
    have hsplit4 : ∑ p : PairIdx n, fNorm p =
        (∑ p ∈ P_in, fNorm p) + (∑ p ∈ P_db, fNorm p) + (∑ p ∈ P_sg, fNorm p) + (∑ p ∈ P_sm, fNorm p) := by
      have h_each : ∀ p : PairIdx n, fNorm p =
          (if p ∈ P_in then fNorm p else 0) + (if p ∈ P_db then fNorm p else 0) +
          (if p ∈ P_sg then fNorm p else 0) + (if p ∈ P_sm then fNorm p else 0) := by
        intro p
        have h1 := hL_block (blockOf L hsum p.1.1)
        have h2 := hL_block (blockOf L hsum p.1.2)
        by_cases hA1 : blockOf L hsum p.1.1 = A0
        · have hLA1 : L[(blockOf L hsum p.1.1).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) hA1).trans hLA0
          by_cases hA2 : blockOf L hsum p.1.2 = A0
          · have hLA2 : L[(blockOf L hsum p.1.2).val] = Lt := (congrArg (fun c : Fin L.length => L[c.val]) hA2).trans hLA0
            have hm1 : p ∈ P_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1, hA2⟩
            have hm2 : p ∉ P_db := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
            have hm3 : p ∉ P_sg := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
            have hm4 : p ∉ P_sm := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
            simp [hm1, hm2, hm3, hm4]
          · have hB2pos : 1 ≤ (blockOf L hsum p.1.2).val := by
              by_contra h0; exact hA2 (Fin.ext (by dsimp [A0]; omega))
            by_cases hB2k : (blockOf L hsum p.1.2).val ≤ k
            · have hLB2 : L[(blockOf L hsum p.1.2).val] = 2 := h2.2.1 ⟨hB2pos, hB2k⟩
              have hm1 : p ∉ P_in := fun h => hA2 (Finset.mem_filter.mp h).2.2
              have hm2 : p ∈ P_db := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1, hLB2⟩
              have hm3 : p ∉ P_sg := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
              have hm4 : p ∉ P_sm := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
              simp [hm1, hm2, hm3, hm4]
            · have hLB2 : L[(blockOf L hsum p.1.2).val] = 1 := h2.2.2 (by omega)
              have hm1 : p ∉ P_in := fun h => hA2 (Finset.mem_filter.mp h).2.2
              have hm2 : p ∉ P_db := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
              have hm3 : p ∈ P_sg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1, hLB2⟩
              have hm4 : p ∉ P_sm := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
              simp [hm1, hm2, hm3, hm4]
        · have hA2 : blockOf L hsum p.1.2 ≠ A0 := fun h => hA1 (hA0_init p.1.1 p.1.2 p.2 h)
          have h1le : L[(blockOf L hsum p.1.1).val] ≤ 2 := by
            have hp1 : 1 ≤ (blockOf L hsum p.1.1).val := by by_contra h0; exact hA1 (Fin.ext (by dsimp [A0]; omega))
            by_cases hk1 : (blockOf L hsum p.1.1).val ≤ k
            · have hL1 : L[(blockOf L hsum p.1.1).val] = 2 := h1.2.1 ⟨hp1, hk1⟩; omega
            · have hL1 : L[(blockOf L hsum p.1.1).val] = 1 := h1.2.2 (by omega); omega
          have h2le : L[(blockOf L hsum p.1.2).val] ≤ 2 := by
            have hp2 : 1 ≤ (blockOf L hsum p.1.2).val := by by_contra h0; exact hA2 (Fin.ext (by dsimp [A0]; omega))
            by_cases hk2 : (blockOf L hsum p.1.2).val ≤ k
            · have hL2 : L[(blockOf L hsum p.1.2).val] = 2 := h2.2.1 ⟨hp2, hk2⟩; omega
            · have hL2 : L[(blockOf L hsum p.1.2).val] = 1 := h2.2.2 (by omega); omega
          have hm1 : p ∉ P_in := fun h => hA1 (Finset.mem_filter.mp h).2.1
          have hm2 : p ∉ P_db := fun h => hA1 (Finset.mem_filter.mp h).2.1
          have hm3 : p ∉ P_sg := fun h => hA1 (Finset.mem_filter.mp h).2.1
          have hm4 : p ∈ P_sm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1le, h2le⟩
          simp [hm1, hm2, hm3, hm4]
      rw [Finset.sum_congr rfl fun p _ => h_each p, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsplit4]
    have hP_in : ∑ p ∈ P_in, fNorm p = Q_in u v := largeDouble_P_in_sum hLt hLt2 hk u v
    have hP_db : ∑ p ∈ P_db, fNorm p = (k : ℝ) * Q_db u v := largeDouble_P_db_sum hLt hLt2 hk u v
    have hP_sg : ∑ p ∈ P_sg, fNorm p = (((n - Lt : ℕ) : ℝ) - 2 * (k : ℝ)) * Q_sg u v :=
      largeDouble_P_sg_sum hLt hLt2 hk u v
    have hP_sm : ∑ p ∈ P_sm, fNorm p =
        (k : ℝ) * (C' ^ 2 + 2 * ((n - Lt - 2 : ℕ) : ℝ) * D' ^ 2) * pairDot (gVec n) u * pairDot (gVec n) v := by
      have hpull : ∑ p ∈ P_sm, fNorm p = ((Fintype.card (LabeledWord L hsum) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ P_sm, pairDot (projW n (colVec L hsum (-1) p)) u * pairDot (projW n (colVec L hsum (-1) p)) v := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [fNorm]; rw [map_smul, pairDot_smul_left, pairDot_smul_left]; ring
      rw [hpull, sum_projW_colVec_small_blocks (by omega) L hsum u v]
      have hcnt2 : (Finset.univ.filter (fun B : Fin L.length => L[B.val] = 2)).card = k := by
        rw [card_filter_getElem_eq, hL_eq, List.count_cons_of_ne (by omega), List.count_append,
            List.count_replicate_self, List.count_replicate]
        simp
      have hcnt1 : (Finset.univ.filter (fun B : Fin L.length => L[B.val] = 1)).card = n - Lt - 2 * k := by
        rw [card_filter_getElem_eq, hL_eq, List.count_cons_of_ne (by omega), List.count_append,
            List.count_replicate, List.count_replicate_self]
        simp
      rw [hcnt2, hcnt1]
      have hm_eq : ((n - Lt - 2 * k : ℕ) : ℝ) = ((n - Lt - 2 : ℕ) : ℝ) - 2 * (k : ℝ) + 2 := by
        have h : (n - Lt - 2 * k) + 2 * k = (n - Lt - 2) + 2 := by omega
        have hr : ((n - Lt - 2 * k : ℕ) : ℝ) + 2 * (k : ℝ) = ((n - Lt - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h
        linarith
      rw [hm_eq]
      dsimp only [C', D']
      field_simp [hLW_ne]
      ring
    rw [hP_in, hP_db, hP_sg, hP_sm]
  intro k hk v hv
  let diff := T_op n (largeDoublePartition n Lt k hLt hk) v -
    (T_op n lam0 v + (k : ℝ) • B_op v)
  have hdiffW : isInW diff := by
    have hTkW : isInW (T_op n (largeDoublePartition n Lt k hLt hk) v) := T_op_preserves_W _ hv
    have hT0W : isInW (T_op n lam0 v) := T_op_preserves_W lam0 hv
    have hBW := hB_W v hv
    intro i
    have h1 := vertexSum_add (-1) diff (T_op n lam0 v + (k : ℝ) • B_op v) i
    rw [sub_add_cancel, hTkW i, vertexSum_add, hT0W i, vertexSum_smul, hBW i] at h1
    linarith
  have hdot0 : pairDot diff diff = 0 := by
    have hfk := hformula k hk diff v hdiffW hv
    have hf0 := hformula 0 (by omega) diff v hdiffW hv
    have hf1 := hformula 1 (by omega) diff v hdiffW hv
    calc pairDot diff diff
        = pairDot diff ((T_op n (largeDoublePartition n Lt k hLt hk)) v -
            ((T_op n lam0) v + (k : ℝ) • ((T_op n lam1) v - (T_op n lam0) v))) := rfl
      _ = pairDot diff ((T_op n (largeDoublePartition n Lt k hLt hk)) v) -
            (pairDot diff ((T_op n lam0) v) +
              (k : ℝ) * (pairDot diff ((T_op n lam1) v) - pairDot diff ((T_op n lam0) v))) := by
              rw [pairDot_sub_right, pairDot_add_right, pairDot_smul_right, pairDot_sub_right]
      _ = 0 := by rw [hfk, hf0, hf1]; simp only [Nat.cast_zero, Nat.cast_one]; ring
  exact sub_eq_zero.mp ((pairDot_self_eq_zero_iff diff).mp hdot0)

/-- Helper: `hGridVec n x d hxd` lies in `W_n`! -/
lemma hGridVec_mem_W {n x d : ℕ} (hxd : x + d + 4 ≤ n) :
    isInW (hGridVec n x d hxd) := by
  intro k
  unfold hGridVec
  have hvs_pb : ∀ p : PairIdx n,
      vertexSum (-1) (pairBasis p) k = (if k = p.1.1 then 1 else 0) - (if k = p.1.2 then 1 else 0) := by
    intro p
    unfold vertexSum
    have hrew : ∀ j : Fin n,
        pairExt (-1) (pairBasis p) k j =
          (if k = p.1.1 ∧ j = p.1.2 then (1 : ℝ) else 0) -
          (if k = p.1.2 ∧ j = p.1.1 then (1 : ℝ) else 0) := by
      intro j
      rcases lt_trichotomy k j with hlt | rfl | hgt
      · rw [pairExt_lt (-1) (pairBasis p) hlt]
        have hnot : ¬ (k = p.1.2 ∧ j = p.1.1) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hlt p.2
        rw [ite_eq_right hnot, sub_zero]
        unfold pairBasis
        have hiff : (⟨(k, j), hlt⟩ : PairIdx n) = p ↔ k = p.1.1 ∧ j = p.1.2 := by
          simp [Subtype.ext_iff, Prod.ext_iff]
        by_cases h : k = p.1.1 ∧ j = p.1.2
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      · rw [pairExt_self]
        have h1 : ¬ (k = p.1.1 ∧ k = p.1.2) := by rintro ⟨h1, h2⟩; exact ne_of_lt p.2 (h1.symm.trans h2)
        have h2 : ¬ (k = p.1.2 ∧ k = p.1.1) := by rintro ⟨h1, h2⟩; exact ne_of_lt p.2 (h2.symm.trans h1)
        rw [ite_eq_right h1, ite_eq_right h2, sub_self]
      · rw [pairExt_gt (-1) (pairBasis p) hgt]
        have hnot : ¬ (k = p.1.1 ∧ j = p.1.2) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hgt p.2
        rw [ite_eq_right hnot, zero_sub]
        unfold pairBasis
        have hiff : (⟨(j, k), hgt⟩ : PairIdx n) = p ↔ k = p.1.2 ∧ j = p.1.1 := by
          simp [Subtype.ext_iff, Prod.ext_iff, and_comm]
        by_cases h : k = p.1.2 ∧ j = p.1.1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; ring
    rw [Finset.sum_congr rfl fun j _ => hrew j, Finset.sum_sub_distrib]
    have hs1 : (∑ j : Fin n, if k = p.1.1 ∧ j = p.1.2 then (1 : ℝ) else 0) = if k = p.1.1 then 1 else 0 := by
      by_cases hk : k = p.1.1
      · simp [hk]
      · simp [hk]
    have hs2 : (∑ j : Fin n, if k = p.1.2 ∧ j = p.1.1 then (1 : ℝ) else 0) = if k = p.1.2 then 1 else 0 := by
      by_cases hk : k = p.1.2
      · simp [hk]
      · simp [hk]
    rw [hs1, hs2]
  have hsub : ∀ u v : PairVec n, vertexSum (-1) (u - v) k = vertexSum (-1) u k - vertexSum (-1) v k := by
    intro u v
    have h := vertexSum_add (-1) (u - v) v k
    rw [sub_add_cancel] at h; linarith
  rw [hsub, hsub, vertexSum_add, hvs_pb, hvs_pb, hvs_pb, hvs_pb]
  ring

/-- Helper: `H_grid (gVec n) x d = 0` for all `x, d`. -/
lemma H_grid_gVec_eq_zero {n : ℕ} (hn : 1 ≤ n) (x d : ℕ) :
    H_grid (gVec n) x d = 0 := by
  unfold H_grid
  split_ifs with hxd
  · unfold hGridVec
    rw [pairDot_sub_left, pairDot_sub_left, pairDot_add_left,
        pairDot_pairBasis_left, pairDot_pairBasis_left, pairDot_pairBasis_left, pairDot_pairBasis_left,
        gVec_apply hn, gVec_apply hn, gVec_apply hn, gVec_apply hn]
    dsimp only
    push_cast
    ring
  · rfl

/-- Proposition `prop:mixed`(3): distinct mixed partitions with `part1 lam = part1 gam ≥ 3`
and `part2 lam = part2 gam = 2` never commute (detected on `W_n ⊂ V^-`). -/
theorem prop_mixed_part2_eq_two {n : ℕ} (lam gam : Nat.Partition n)
    (hne : lam ≠ gam) (hlam : IsMixed lam) (_hgam : IsMixed gam)
    (h1 : part1 lam = part1 gam) (h2l : part2 lam = 2) (h2g : part2 gam = 2) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  refine noncomm_ord_and_complex_of_pair (eps := -1) (by norm_num) lam gam ?_
  intro hcomm
  rcases (isMixed_iff_parts lam).mp hlam with ⟨hp1_l, _⟩
  set Lt := part1 lam
  rcases eq_largeDoublePartition_of_part2_eq_two lam hp1_l h2l with ⟨k, hk1, hk, hlam_eq⟩
  have hp1_g : 3 ≤ part1 gam := by omega
  rcases eq_largeDoublePartition_of_part2_eq_two gam hp1_g h2g with ⟨l, hl1, hl, hgam_eq⟩
  have hl' : Lt + 2 * l ≤ n := by omega
  have hgam_eq' : gam = largeDoublePartition n Lt l hp1_l hl' := by
    rw [hgam_eq]; apply Nat.Partition.ext; simp [largeDoublePartition, Lt, h1]
  have hkl : k ≠ l := by
    intro heq; subst heq; apply hne
    rw [hlam_eq, hgam_eq']
  have hLt2 : Lt + 2 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  -- `T_k` and `T_l` commute on `W_n`.
  let lam0 := largeDoublePartition n Lt 0 hp1_l (by omega)
  let lam1 := largeDoublePartition n Lt 1 hp1_l (by omega)
  have hT_comm : ∀ v : PairVec n, isInW v →
      T_op n lam (T_op n gam v) = T_op n gam (T_op n lam v) := by
    intro v _
    dsimp only [T_op, LinearMap.smul_apply]
    rw [map_smul, map_smul, smul_comm]
    congr 2
    have h := LinearMap.congr_fun hcomm v
    simpa [A_op] using h
  rcases T_op_largeDouble_affine_W hp1_l hLt2 with ⟨B_op, hB_W, haff⟩
  -- Expand `[T_k, T_l] = (l - k) [T_0, B_op] = 0` on `W_n`, hence `T_0` and `B_op` commute on `W_n`,
  -- hence `T_0` and `T_1 = T_0 + B_op` commute on `W_n`!
  have hT0_W : ∀ v, isInW v → isInW (T_op n lam0 v) := fun _ hv => T_op_preserves_W lam0 hv
  have hT0B_comm : ∀ v : PairVec n, isInW v →
      T_op n lam0 (B_op v) = B_op (T_op n lam0 v) := by
    intro v hv
    have hc := hT_comm v hv
    rw [hlam_eq, hgam_eq'] at hc
    have hTlW : isInW (T_op n (largeDoublePartition n Lt l hp1_l hl') v) := T_op_preserves_W _ hv
    have hTkW : isInW (T_op n (largeDoublePartition n Lt k hp1_l hk) v) := T_op_preserves_W _ hv
    rw [haff k hk _ hTlW, haff l hl' _ hTkW, haff l hl' v hv, haff k hk v hv] at hc
    simp only [map_add, map_smul] at hc
    have hdiff : ((l : ℝ) - (k : ℝ)) • (T_op n lam0 (B_op v) - B_op (T_op n lam0 v)) = 0 := by
      funext p
      have hp := congrFun hc p
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hp ⊢
      linarith
    have hkl_ne : (l : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (fun h => hkl (Nat.cast_injective h).symm)
    have hzero := (smul_eq_zero.mp hdiff).resolve_left hkl_ne
    exact sub_eq_zero.mp hzero
  -- `lam0` IS `hookPartition n Lt`!
  have hlam0_hook : lam0 = hookPartition n Lt (by omega) (by omega) := by
    apply Nat.Partition.ext; simp [lam0, largeDoublePartition, hookPartition]
  -- Apply `hT0B_comm` to `gVec n`: `T_0 (T_1 gVec) = T_1 (T_0 gVec)`!
  have hgW : isInW (gVec n) := projW_mem_W (by omega) (fVec n)
  have hT1_g_W : isInW (T_op n lam1 (gVec n)) := T_op_preserves_W lam1 hgW
  have hA0_eig : A_op n (-1) (by norm_num) lam0 (gVec n) = (muW n (n - Lt) : ℝ) • gVec n := by
    rw [hlam0_hook]
    unfold A_op
    rw [nu_hook_eq_R_hook ℝ (by omega) (by omega)]
    exact hook_W_eig_gVec n (by omega) (n - Lt) (by omega)
  have hA0_T1_eig : A_op n (-1) (by norm_num) lam0 (T_op n lam1 (gVec n)) =
      (muW n (n - Lt) : ℝ) • (T_op n lam1 (gVec n)) := by
    have hT01 : T_op n lam0 (T_op n lam1 (gVec n)) = T_op n lam1 (T_op n lam0 (gVec n)) := by
      have h1 := haff 1 hLt2 (gVec n) hgW
      have h2 := haff 1 hLt2 (T_op n lam0 (gVec n)) (hT0_W _ hgW)
      simp only [Nat.cast_one, one_smul] at h1 h2
      rw [h1, h2, map_add, hT0B_comm (gVec n) hgW]
    have hc0_pos : (0 : ℝ) < (D_factor lam0 : ℝ) / (Fintype.card (LabeledWord (sortedParts lam0) (sortedParts_sum lam0)) : ℝ) ^ 2 := by
      have h1 : (0 : ℝ) < (D_factor lam0 : ℝ) := Nat.cast_pos.mpr (D_factor_pos lam0)
      have h2 : (0 : ℝ) < (Fintype.card (LabeledWord (sortedParts lam0) (sortedParts_sum lam0)) : ℝ) :=
        Nat.cast_pos.mpr (card_labeledWord_pos _ _)
      positivity
    set c0 := (D_factor lam0 : ℝ) / (Fintype.card (LabeledWord (sortedParts lam0) (sortedParts_sum lam0)) : ℝ) ^ 2
    have hsm : c0 • A_op n (-1) (by norm_num) lam0 (T_op n lam1 (gVec n)) =
        c0 • ((muW n (n - Lt) : ℝ) • T_op n lam1 (gVec n)) := by
      calc c0 • A_op n (-1) (by norm_num) lam0 (T_op n lam1 (gVec n))
          = T_op n lam0 (T_op n lam1 (gVec n)) := rfl
        _ = T_op n lam1 (T_op n lam0 (gVec n)) := hT01
        _ = T_op n lam1 (c0 • A_op n (-1) (by norm_num) lam0 (gVec n)) := rfl
        _ = T_op n lam1 (c0 • ((muW n (n - Lt) : ℝ) • gVec n)) := by rw [hA0_eig]
        _ = c0 • ((muW n (n - Lt) : ℝ) • T_op n lam1 (gVec n)) := by rw [map_smul, map_smul]
    exact smul_right_injective (PairVec n) (ne_of_gt hc0_pos) hsm
  rw [hlam0_hook] at hA0_T1_eig
  rcases hook_W_eigenspace_simple (by omega) (by omega) (by omega) (T_op n lam1 (gVec n)) hT1_g_W hA0_T1_eig with ⟨c, hc⟩
  -- Deduce `A_op (-1) lam1 (gVec n) = c' • gVec n`, hence `H_grid (A_op (-1) lam1 (fVec n)) 0 d = 0` for all `d`!
  have hA1_g : ∃ c' : ℝ, A_op n (-1) (by norm_num) lam1 (gVec n) = c' • gVec n := by
    have hc1_pos : (0 : ℝ) < (D_factor lam1 : ℝ) / (Fintype.card (LabeledWord (sortedParts lam1) (sortedParts_sum lam1)) : ℝ) ^ 2 := by
      have h1 : (0 : ℝ) < (D_factor lam1 : ℝ) := Nat.cast_pos.mpr (D_factor_pos lam1)
      have h2 : (0 : ℝ) < (Fintype.card (LabeledWord (sortedParts lam1) (sortedParts_sum lam1)) : ℝ) :=
        Nat.cast_pos.mpr (card_labeledWord_pos _ _)
      positivity
    set c1 := (D_factor lam1 : ℝ) / (Fintype.card (LabeledWord (sortedParts lam1) (sortedParts_sum lam1)) : ℝ) ^ 2
    refine ⟨c1⁻¹ * c, ?_⟩
    have h1 : c1 • A_op n (-1) (by norm_num) lam1 (gVec n) = c • gVec n := hc
    calc A_op n (-1) (by norm_num) lam1 (gVec n)
        = c1⁻¹ • (c1 • A_op n (-1) (by norm_num) lam1 (gVec n)) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc1_pos), one_smul]
      _ = c1⁻¹ • (c • gVec n) := by rw [h1]
      _ = (c1⁻¹ * c) • gVec n := by rw [smul_smul]
  rcases hA1_g with ⟨c', hc'⟩
  -- Show `H_grid (A_op (-1) lam1 (fVec n)) 0 d = 0` for EVERY `d`, contradicting `fwdDiff_H_grid_A_op_fVec_ne_zero`!
  have hH_zero : ∀ d : ℕ, H_grid (A_op n (-1) (by norm_num) lam1 (fVec n)) 0 d = 0 := by
    intro d
    unfold H_grid
    split_ifs with hxd
    · have hW : isInW (hGridVec n 0 d hxd) := hGridVec_mem_W hxd
      have h1 : pairDot (hGridVec n 0 d hxd) (A_op n (-1) (by norm_num) lam1 (fVec n)) =
          pairDot (hGridVec n 0 d hxd) (A_op n (-1) (by norm_num) lam1 (gVec n)) := by
        calc pairDot (hGridVec n 0 d hxd) (A_op n (-1) (by norm_num) lam1 (fVec n))
            = pairDot (projW n (hGridVec n 0 d hxd)) (A_op n (-1) (by norm_num) lam1 (fVec n)) := by
                rw [projW_eq_self_of_mem_W hW]
          _ = pairDot (hGridVec n 0 d hxd) (projW n (A_op n (-1) (by norm_num) lam1 (fVec n))) := by
                rw [pairDot_projW_left (by omega)]
          _ = pairDot (hGridVec n 0 d hxd) (A_op n (-1) (by norm_num) lam1 (projW n (fVec n))) := by
                rw [A_op, projW_comm_evalRep]
          _ = pairDot (hGridVec n 0 d hxd) (A_op n (-1) (by norm_num) lam1 (gVec n)) := rfl
      rw [h1, hc', pairDot_smul_right]
      have hg0 := H_grid_gVec_eq_zero (n := n) (by omega) 0 d
      unfold H_grid at hg0; rw [dite_eq_left hxd] at hg0
      rw [hg0, mul_zero]
    · rfl
  have hlam1_mix : IsMixed lam1 := by
    rw [isMixed_iff_parts]
    have hL1 := sortedParts_largeDoublePartition (n := n) (k := 1) hp1_l (by omega)
    unfold part1 part2
    change (sortedParts (largeDoublePartition n Lt 1 hp1_l (by omega))).getD 0 0 ≥ 3 ∧
      (sortedParts (largeDoublePartition n Lt 1 hp1_l (by omega)))[1]?.getD 0 ≥ 2
    rw [hL1]; simp; omega
  rcases fwdDiff_H_grid_A_op_fVec_ne_zero lam1 hlam1_mix with ⟨_, _, hne_f⟩
  have hfn0 : H_grid (A_op n (-1) (by norm_num) lam1 (fVec n)) 0 = fun _ => 0 := funext hH_zero
  rw [hfn0, fwdDiff_iter_zero] at hne_f
  exact hne_f rfl

/-! ## Section 4: Combined Proposition `prop:mixed` -/

/-- **Proposition `prop:mixed`**: Every pair of distinct nontrivial partitions where at least one
is mixed fails to commute, unless both are mixed with equal largest two parts `≥ 3`
(handled in Section 4). -/
theorem prop_mixed_noncomm {n : ℕ} (lam gam : Nat.Partition n)
    (hne : lam ≠ gam) (hlam_nt : IsNontrivial lam) (hgam_nt : IsNontrivial gam)
    (hcase : (HasPartsLeTwo lam ∧ IsMixed gam) ∨
             (IsMixed lam ∧ HasPartsLeTwo gam) ∨
             (IsMixed lam ∧ IsMixed gam ∧ (part1 lam ≠ part1 gam ∨ part2 lam ≠ part2 gam)) ∨
             (IsMixed lam ∧ IsMixed gam ∧ part1 lam = part1 gam ∧ part2 lam = 2 ∧ part2 gam = 2)) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  rcases hcase with ⟨hl, hg⟩ | ⟨hl, hg⟩ | ⟨hl, hg, hne12⟩ | ⟨hl, hg, h1, h2l, h2g⟩
  · exact prop_mixed_1 lam gam hlam_nt hl hg
  · have h := prop_mixed_1 gam lam hgam_nt hg hl
    exact ⟨Ne.symm h.1, Ne.symm h.2⟩
  · rcases hne12 with hne1 | hne2
    · exact prop_mixed_part1_ne lam gam hl hg hne1
    · by_cases h1 : part1 lam = part1 gam
      · exact prop_mixed_part2_ne lam gam hl hg h1 hne2
      · exact prop_mixed_part1_ne lam gam hl hg h1
  · exact prop_mixed_part2_eq_two lam gam hne hl hg h1 h2l h2g

end RSWShuffling
