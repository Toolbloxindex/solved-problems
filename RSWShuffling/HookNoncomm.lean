module

public import RSWShuffling.HookSpectrum

@[expose] public section

/-!
# Noncommutativity for Hook Partitions (Sections 2.2 and 2.3)

This module establishes Theorem 1 whenever at least one of the two nontrivial partitions is a hook:
- general `LabeledWord` placement utilities: cardinality formula, adjacent-swap cancellation,
  4-edge contrast Gram identity, and exact projection to two-block `(a, b)`-shuffles;
- Section 2.2 (`noncomm_large_hook_of_not_isHook`): any large hook `(a, 1^{n-a})` (`3 <= a < n`)
  fails to commute with any non-hook nontrivial partition `gam` on `U_n` (subset of `V^+`);
- Section 2.3 (`noncomm_size_two_hook_of_mixed`): the size-two hook `(2, 1^{n-2})` fails to commute
  with any mixed partition `gam` on `W_n` (subset of `V^-`).
-/

namespace RSWShuffling

open Finset BigOperators

lemma perm_inv_apply_self {α : Type*} (p : Equiv.Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

lemma perm_apply_inv_self {α : Type*} (p : Equiv.Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

lemma perm_swap_inv {α : Type*} [DecidableEq α] (a b : α) :
    (Equiv.swap a b)⁻¹ = Equiv.swap a b :=
  Equiv.symm_swap a b

lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {U₁ U₂ : Finset α} {m : ℕ}
    (h1 : U₁.card = m) (h2 : U₂.card = m) (hU : U₁ = U₂) (k : Fin m) :
    (Finset.orderIsoOfFin U₁ h1 k).1 = (Finset.orderIsoOfFin U₂ h2 k).1 := by
  subst hU; rfl

lemma card_finset_card_eq (m k : ℕ) :
    Fintype.card { S : Finset (Fin m) // S.card = k } = Nat.choose m k := by
  rw [Fintype.card_subtype]
  have hEq : (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### General `LabeledWord` Combinatorics and Placement Utilities -/

/-- The `r`-th element (0-indexed) of `refBlock L hsum b`. -/
noncomputable def blockElem {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (b : Fin L.length)
    (r : ℕ) (hr : r < L[b.val]) : Fin n :=
  ((Finset.orderEmbOfFin (refBlock L hsum b) (card_refBlock L hsum b)) ⟨r, hr⟩)

lemma blockElem_mem_refBlock {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (b : Fin L.length)
    (r : ℕ) (hr : r < L[b.val]) :
    blockElem L hsum b r hr ∈ refBlock L hsum b :=
  Finset.orderEmbOfFin_mem (refBlock L hsum b) (card_refBlock L hsum b) ⟨r, hr⟩

lemma blockOf_blockElem {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (b : Fin L.length)
    (r : ℕ) (hr : r < L[b.val]) :
    blockOf L hsum (blockElem L hsum b r hr) = b := by
  have h := blockElem_mem_refBlock L hsum b r hr
  simpa [refBlock] using h

lemma blockElem_strictMono {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (b : Fin L.length)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < L[b.val]) (hr₂ : r₂ < L[b.val]) (h : r₁ < r₂) :
    blockElem L hsum b r₁ hr₁ < blockElem L hsum b r₂ hr₂ :=
  (Finset.orderEmbOfFin (refBlock L hsum b) (card_refBlock L hsum b)).strictMono (by exact h)

lemma blockElem_lt_iff {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (b : Fin L.length)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < L[b.val]) (hr₂ : r₂ < L[b.val]) :
    blockElem L hsum b r₁ hr₁ < blockElem L hsum b r₂ hr₂ ↔ r₁ < r₂ := by
  constructor
  · intro hlt
    exact (Finset.orderEmbOfFin (refBlock L hsum b) (card_refBlock L hsum b)).lt_iff_lt.mp hlt
  · exact blockElem_strictMono L hsum b hr₁ hr₂

lemma blockElem_eq_iff {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (b : Fin L.length)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < L[b.val]) (hr₂ : r₂ < L[b.val]) :
    blockElem L hsum b r₁ hr₁ = blockElem L hsum b r₂ hr₂ ↔ r₁ = r₂ := by
  constructor
  · intro heq
    have h := (Finset.orderEmbOfFin (refBlock L hsum b) (card_refBlock L hsum b)).injective heq
    exact congrArg Fin.val h
  · intro heq; subst heq; rfl

/-- Left-multiplying a labeled word by an adjacent swap `(i, i + 1)` yields a labeled word
whenever `s⁻¹ i` and `s⁻¹ (i + 1)` belong to distinct blocks. -/
def labeledWordSwapAdj {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (s : LabeledWord L hsum) (i j : Fin n) (hadj : j.val = i.val + 1)
    (hne : blockOf L hsum (s.1⁻¹ i) ≠ blockOf L hsum (s.1⁻¹ j)) :
    LabeledWord L hsum :=
  ⟨Equiv.swap i j * s.1, by
    intro x y hblk hxy
    have hsxy : s.1 x < s.1 y := s.2 x y hblk hxy
    change Equiv.swap i j (s.1 x) < Equiv.swap i j (s.1 y)
    have hnotboth : ¬ (s.1 x = i ∧ s.1 y = j) := by
      rintro ⟨hx, hy⟩
      apply hne
      have h1 : s.1⁻¹ i = x := by rw [← hx, perm_inv_apply_self]
      have h2 : s.1⁻¹ j = y := by rw [← hy, perm_inv_apply_self]
      rw [h1, h2]; exact hblk
    by_cases hxi : s.1 x = i
    · have hyj : s.1 y ≠ j := fun hy => hnotboth ⟨hxi, hy⟩
      have hyi : s.1 y ≠ i := ne_of_gt (hxi ▸ hsxy)
      rw [hxi, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyi hyj]
      have h1 : i.val < (s.1 y).val := hxi ▸ hsxy
      have h2 : (s.1 y).val ≠ j.val := fun h => hyj (Fin.ext h)
      show j.val < (s.1 y).val
      omega
    · by_cases hxj : s.1 x = j
      · have hyi : s.1 y ≠ i := fun hy => by
          have : j.val < i.val := by rw [← hxj, ← hy]; exact hsxy
          omega
        have hyj : s.1 y ≠ j := ne_of_gt (hxj ▸ hsxy)
        rw [hxj, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyi hyj]
        have h1 : j.val < (s.1 y).val := hxj ▸ hsxy
        show i.val < (s.1 y).val
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
        by_cases hyi : s.1 y = i
        · rw [hyi, Equiv.swap_apply_left]
          have h1 : (s.1 x).val < i.val := hyi ▸ hsxy
          show (s.1 x).val < j.val
          omega
        · by_cases hyj : s.1 y = j
          · rw [hyj, Equiv.swap_apply_right]
            have h1 : (s.1 x).val < j.val := hyj ▸ hsxy
            have h2 : (s.1 x).val ≠ i.val := fun h => hxi (Fin.ext h)
            show (s.1 x).val < i.val
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]
            exact hsxy⟩

/-- Adjacent-swap cancellation on a subset `S` of `LabeledWord L hsum`:
if `G` is negated by swapping adjacent positions `i, j` (`j = i + 1`) whenever their preimages
lie in distinct blocks (and `S` is closed under this swap), then those terms sum to zero. -/
lemma sum_labeledWord_swap_cancel {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (S : Finset (LabeledWord L hsum)) (i j : Fin n) (hadj : j.val = i.val + 1)
    (G : LabeledWord L hsum → ℝ)
    (hclosed : ∀ s ∈ S, (hne : blockOf L hsum (s.1⁻¹ i) ≠ blockOf L hsum (s.1⁻¹ j)) →
      labeledWordSwapAdj s i j hadj hne ∈ S)
    (hneg : ∀ s ∈ S, (hne : blockOf L hsum (s.1⁻¹ i) ≠ blockOf L hsum (s.1⁻¹ j)) →
      G (labeledWordSwapAdj s i j hadj hne) = -G s) :
    ∑ s ∈ S, G s =
      ∑ s ∈ S.filter (fun s => blockOf L hsum (s.1⁻¹ i) = blockOf L hsum (s.1⁻¹ j)), G s := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := S)
    (p := fun s => blockOf L hsum (s.1⁻¹ i) = blockOf L hsum (s.1⁻¹ j))]
  suffices h0 : ∑ s ∈ S.filter (fun s => blockOf L hsum (s.1⁻¹ i) ≠ blockOf L hsum (s.1⁻¹ j)), G s = 0 by
    rw [h0, add_zero]
  set T := S.filter (fun s => blockOf L hsum (s.1⁻¹ i) ≠ blockOf L hsum (s.1⁻¹ j))
  have hsum_neg : ∑ s ∈ T, G s = ∑ s ∈ T, (-G s) := by
    refine Finset.sum_bij (fun s hs =>
        labeledWordSwapAdj s i j hadj (Finset.mem_filter.mp hs).2) ?_ ?_ ?_ ?_
    · intro s hs
      have hsS := (Finset.mem_filter.mp hs).1
      have hne := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨hclosed s hsS hne, ?_⟩
      change blockOf L hsum ((Equiv.swap i j * s.1)⁻¹ i) ≠
        blockOf L hsum ((Equiv.swap i j * s.1)⁻¹ j)
      have hinv : (Equiv.swap i j * s.1)⁻¹ = s.1⁻¹ * Equiv.swap i j := by
        rw [mul_inv_rev, perm_swap_inv]
      rw [hinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact hne.symm
    · intro s₁ hs₁ s₂ hs₂ h
      have h1 : Equiv.swap i j * s₁.1 = Equiv.swap i j * s₂.1 := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel h1)
    · intro t ht
      have htS := (Finset.mem_filter.mp ht).1
      have hne := (Finset.mem_filter.mp ht).2
      let s := labeledWordSwapAdj t i j hadj hne
      have hsne : blockOf L hsum (s.1⁻¹ i) ≠ blockOf L hsum (s.1⁻¹ j) := by
        change blockOf L hsum ((Equiv.swap i j * t.1)⁻¹ i) ≠
          blockOf L hsum ((Equiv.swap i j * t.1)⁻¹ j)
        have hinv : (Equiv.swap i j * t.1)⁻¹ = t.1⁻¹ * Equiv.swap i j := by
          rw [mul_inv_rev, perm_swap_inv]
        rw [hinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        exact hne.symm
      refine ⟨s, Finset.mem_filter.mpr ⟨hclosed t htS hne, hsne⟩, ?_⟩
      apply Subtype.ext
      change Equiv.swap i j * (Equiv.swap i j * t.1) = t.1
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · intro s hs
      linarith [hneg s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2]
  rw [Finset.sum_neg_distrib] at hsum_neg
  linarith

/-- Evaluation of `K_elem_adj` on `PairVec n`. -/
lemma evalRep_K_elem_adj_rhoPair {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    {eps : ℝ} (heps : eps * eps = 1) (v : PairVec n) (p : PairIdx n) :
    evalRep (rhoPair n eps heps) (K_elem_adj ℝ L hsum) v p =
      ∑ s : LabeledWord L hsum, pairExt eps v (s.1 p.1.1) (s.1 p.1.2) := by
  unfold K_elem_adj
  rw [evalRep_sum]
  simp only [LinearMap.sum_apply, Finset.sum_apply, evalRep_single, one_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  change pairExt eps v ((s.1⁻¹)⁻¹ p.1.1) ((s.1⁻¹)⁻¹ p.1.2) = _
  rw [inv_inv]

/-- Extended evaluation of `K_elem_adj` on any pair `(i, j)`. -/
lemma pairExt_evalRep_K_elem_adj {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    {eps : ℝ} (heps : eps * eps = 1) (v : PairVec n) (i j : Fin n) :
    pairExt eps (evalRep (rhoPair n eps heps) (K_elem_adj ℝ L hsum) v) i j =
      ∑ s : LabeledWord L hsum, pairExt eps v (s.1 i) (s.1 j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [pairExt_lt eps _ hlt, evalRep_K_elem_adj_rhoPair]
  · simp [pairExt_self]
  · rw [pairExt_gt eps _ hgt, evalRep_K_elem_adj_rhoPair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (pairExt_swap heps v (s.1 j) (s.1 i)).symm

/-- Pairing `K_L^* (pairBasis p)` against any `u : PairVec n`. -/
lemma pairDot_K_elem_adj_pairBasis {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    {eps : ℝ} (heps : eps * eps = 1) (p : PairIdx n) (u : PairVec n) :
    pairDot (evalRep (rhoPair n eps heps) (K_elem_adj ℝ L hsum) (pairBasis p)) u =
      ∑ s : LabeledWord L hsum, pairExt eps u (s.1⁻¹ p.1.1) (s.1⁻¹ p.1.2) := by
  unfold K_elem_adj
  rw [evalRep_sum]
  simp only [LinearMap.sum_apply, evalRep_single, one_smul]
  have hsum : ∀ (S : Finset (LabeledWord L hsum)) (f : LabeledWord L hsum → PairVec n),
      pairDot (∑ s ∈ S, f s) u = ∑ s ∈ S, pairDot (f s) u := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [pairDot]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_left, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pairDot_rhoPair_adj, inv_inv, pairDot_pairBasis_left]
  rfl

/-- Master 4-edge contrast Gram identity (shared by Sections 2.2, 2.3, and 3):
for `i₀ < i₁ < j₀ < j₁` and `h = e_{i₀, j₁} + e_{i₁, j₀} - e_{i₀, j₀} - e_{i₁, j₁}`,
`D_gam * <h, A_gam v> = ∑_{s : LabeledWord} [F(s⁻¹ i₀, s⁻¹ j₁) + F(s⁻¹ i₁, s⁻¹ j₀) - F(s⁻¹ i₀, s⁻¹ j₀) - F(s⁻¹ i₁, s⁻¹ j₁)]`,
where `F x y = ∑_{t : LabeledWord} pairExt eps v (t x) (t y)`. -/
theorem pairDot_A_op_contrast {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (gam : Nat.Partition n) (v : PairVec n)
    (i₀ i₁ j₀ j₁ : Fin n) (h01 : i₀ < i₁) (h12 : i₁ < j₀) (h23 : j₀ < j₁) :
    (D_factor gam : ℝ) *
      pairDot (pairBasis ⟨(i₀, j₁), lt_trans h01 (lt_trans h12 h23)⟩ +
               pairBasis ⟨(i₁, j₀), h12⟩ -
               pairBasis ⟨(i₀, j₀), lt_trans h01 h12⟩ -
               pairBasis ⟨(i₁, j₁), lt_trans h12 h23⟩)
              (A_op n eps heps gam v) =
      ∑ s : LabeledWord (sortedParts gam) (sortedParts_sum gam),
        let F := fun x y : Fin n =>
          ∑ t : LabeledWord (sortedParts gam) (sortedParts_sum gam), pairExt eps v (t.1 x) (t.1 y)
        F (s.1⁻¹ i₀) (s.1⁻¹ j₁) + F (s.1⁻¹ i₁) (s.1⁻¹ j₀) -
          F (s.1⁻¹ i₀) (s.1⁻¹ j₀) - F (s.1⁻¹ i₁) (s.1⁻¹ j₁) := by
  rw [pairDot_A_op_gram]
  set Kv := evalRep (rhoPair n eps heps) (K_elem_adj ℝ (sortedParts gam) (sortedParts_sum gam)) v
  rw [map_sub, map_sub, map_add, pairDot_sub_left, pairDot_sub_left, pairDot_add_left,
    pairDot_K_elem_adj_pairBasis, pairDot_K_elem_adj_pairBasis,
    pairDot_K_elem_adj_pairBasis, pairDot_K_elem_adj_pairBasis]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Kv, pairExt_evalRep_K_elem_adj, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- Cardinality identity for `LabeledWord L hsum`:
`Fintype.card (LabeledWord L hsum) * ∏ b, (L[b])! = n!`. -/
theorem card_labeledWord_mul_prod_fact {n : ℕ} (L : List ℕ) (hsum : L.sum = n) :
    Fintype.card (LabeledWord L hsum) * (∏ b : Fin L.length, Nat.factorial L[b.val]) =
      Nat.factorial n := by
  let BlockPerm := ∀ b : Fin L.length, Equiv.Perm (refBlock L hsum b)
  have hcard_bp : Fintype.card BlockPerm = ∏ b : Fin L.length, Nat.factorial L[b.val] := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Fintype.card_perm, Fintype.card_coe, card_refBlock]
  rw [← hcard_bp, ← Fintype.card_prod]
  refine Eq.trans (b := Fintype.card (Equiv.Perm (Fin n))) ?_ (by rw [Fintype.card_perm, Fintype.card_fin])
  refine Fintype.card_congr ?_
  -- Map (s, pi) ↦ (i ↦ s (pi (blockOf i) i))
  have hbp_congr : ∀ (π : BlockPerm) {b₁ b₂ : Fin L.length} (_ : b₁ = b₂) (x : Fin n)
      (hx1 : x ∈ refBlock L hsum b₁) (hx2 : x ∈ refBlock L hsum b₂),
      (π b₁ ⟨x, hx1⟩).1 = (π b₂ ⟨x, hx2⟩).1 := by
    rintro π b _ rfl x hx1 hx2; rfl
  let toPerm : LabeledWord L hsum × BlockPerm → Equiv.Perm (Fin n) := fun ⟨s, π⟩ =>
    let f : Fin n → Fin n := fun i => s.1 (π (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).1
    have hinj : Function.Injective f := by
      intro i j hij
      have h1 := s.1.injective hij
      have hi : (π (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).1 ∈ refBlock L hsum (blockOf L hsum i) :=
        (π _ _).2
      have hj : (π (blockOf L hsum j) ⟨j, by simp [refBlock]⟩).1 ∈ refBlock L hsum (blockOf L hsum j) :=
        (π _ _).2
      simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hblk : blockOf L hsum i = blockOf L hsum j := hi.symm.trans (h1 ▸ hj)
      have h2 : (π (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).1 =
          (π (blockOf L hsum i) ⟨j, by simp [refBlock, hblk]⟩).1 :=
        h1.trans (hbp_congr π hblk.symm j _ _)
      have h3 := (π (blockOf L hsum i)).injective (Subtype.ext h2)
      exact congrArg Subtype.val h3
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hbij : Function.Bijective toPerm := by
    constructor
    · rintro ⟨s₁, π₁⟩ ⟨s₂, π₂⟩ h
      have hfun : ∀ i : Fin n,
          s₁.1 (π₁ (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).1 =
            s₂.1 (π₂ (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).1 := fun i =>
        Equiv.congr_fun h i
      -- For each block b, the sets s₁(refBlock b) and s₂(refBlock b) are identical!
      have himg : ∀ b : Fin L.length,
          (refBlock L hsum b).image s₁.1 = (refBlock L hsum b).image s₂.1 := by
        intro b
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          let z := (π₁ b)⁻¹ ⟨x, hx⟩
          have hzb : blockOf L hsum z.1 = b := by simpa [refBlock] using z.2
          have hz1 : (π₁ (blockOf L hsum z.1) ⟨z.1, by simp [refBlock]⟩).1 = x :=
            (hbp_congr π₁ hzb z.1 _ z.2).trans (congrArg Subtype.val ((π₁ b).apply_symm_apply ⟨x, hx⟩))
          refine ⟨(π₂ (blockOf L hsum z.1) ⟨z.1, by simp [refBlock]⟩).1, ?_, ?_⟩
          · have hmem := (π₂ (blockOf L hsum z.1) ⟨z.1, by simp [refBlock]⟩).2
            dsimp only [refBlock] at hmem ⊢
            rw [Finset.mem_filter] at hmem ⊢
            exact ⟨Finset.mem_univ _, hmem.2.trans hzb⟩
          · rw [← hfun z.1, hz1]
        · rintro ⟨x, hx, rfl⟩
          let z := (π₂ b)⁻¹ ⟨x, hx⟩
          have hzb : blockOf L hsum z.1 = b := by simpa [refBlock] using z.2
          have hz2 : (π₂ (blockOf L hsum z.1) ⟨z.1, by simp [refBlock]⟩).1 = x :=
            (hbp_congr π₂ hzb z.1 _ z.2).trans (congrArg Subtype.val ((π₂ b).apply_symm_apply ⟨x, hx⟩))
          refine ⟨(π₁ (blockOf L hsum z.1) ⟨z.1, by simp [refBlock]⟩).1, ?_, ?_⟩
          · have hmem := (π₁ (blockOf L hsum z.1) ⟨z.1, by simp [refBlock]⟩).2
            dsimp only [refBlock] at hmem ⊢
            rw [Finset.mem_filter] at hmem ⊢
            exact ⟨Finset.mem_univ _, hmem.2.trans hzb⟩
          · rw [hfun z.1, hz2]
      -- Since s₁ and s₂ are both strictly increasing on refBlock b with the same image, s₁ = s₂!
      have hs : s₁ = s₂ := by
        apply Subtype.ext; ext i
        set b := blockOf L hsum i
        let e₁ : refBlock L hsum b ≃o (refBlock L hsum b).image s₁.1 :=
          ⟨Equiv.ofBijective
            (fun x => ⟨s₁.1 x.1, Finset.mem_image_of_mem _ x.2⟩)
            ⟨fun x y hxy => Subtype.ext (s₁.1.injective (congrArg Subtype.val hxy)),
             fun ⟨y, hy⟩ => by
               rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
               exact ⟨⟨x, hx⟩, rfl⟩⟩,
           fun {x y} => by
             change s₁.1 x.1 ≤ s₁.1 y.1 ↔ x.1 ≤ y.1
             have hbx : blockOf L hsum x.1 = b := by simpa [refBlock] using x.2
             have hby : blockOf L hsum y.1 = b := by simpa [refBlock] using y.2
             constructor
             · intro hle
               by_contra hlt; push Not at hlt
               exact not_le_of_gt (s₁.2 y.1 x.1 (hby.trans hbx.symm) hlt) hle
             · intro hle
               rcases eq_or_lt_of_le hle with heq | hlt
               · rw [heq]
               · exact (s₁.2 x.1 y.1 (hbx.trans hby.symm) hlt).le⟩
        let e₂ : refBlock L hsum b ≃o (refBlock L hsum b).image s₁.1 :=
          ⟨Equiv.ofBijective
            (fun x => ⟨s₂.1 x.1, by rw [himg b]; exact Finset.mem_image_of_mem _ x.2⟩)
            ⟨fun x y hxy => Subtype.ext (s₂.1.injective (congrArg Subtype.val hxy)),
             fun ⟨y, hy⟩ => by
               rw [himg b] at hy
               rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
               exact ⟨⟨x, hx⟩, rfl⟩⟩,
           fun {x y} => by
             change s₂.1 x.1 ≤ s₂.1 y.1 ↔ x.1 ≤ y.1
             have hbx : blockOf L hsum x.1 = b := by simpa [refBlock] using x.2
             have hby : blockOf L hsum y.1 = b := by simpa [refBlock] using y.2
             constructor
             · intro hle
               by_contra hlt; push Not at hlt
               exact not_le_of_gt (s₂.2 y.1 x.1 (hby.trans hbx.symm) hlt) hle
             · intro hle
               rcases eq_or_lt_of_le hle with heq | hlt
               · rw [heq]
               · exact (s₂.2 x.1 y.1 (hbx.trans hby.symm) hlt).le⟩
        have heq : e₁ = e₂ := Subsingleton.elim _ _
        exact congrArg Fin.val (congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp heq) ⟨i, by simp [refBlock, b]⟩))
      have hπ : π₁ = π₂ := by
        subst hs
        funext b; ext ⟨i, hi⟩
        have hbi : blockOf L hsum i = b := by simpa [refBlock] using hi
        have h1 := s₁.1.injective (hfun i)
        cases hbi
        exact congrArg Fin.val h1
      exact Prod.ext hs hπ
    · intro w
      -- Given w, build s by sorting w(refBlock b) for each b, and π by matching!
      let iso : ∀ b : Fin L.length, refBlock L hsum b ≃o (refBlock L hsum b).image w := fun b =>
        (Finset.orderIsoOfFin (refBlock L hsum b) (card_refBlock L hsum b)).symm.trans
          (Finset.orderIsoOfFin ((refBlock L hsum b).image w)
            (by rw [Finset.card_image_of_injective _ w.injective, card_refBlock]))
      have hiso_congr : ∀ {b₁ b₂ : Fin L.length} (_ : b₁ = b₂) (x : Fin n)
          (hx1 : x ∈ refBlock L hsum b₁) (hx2 : x ∈ refBlock L hsum b₂),
          (iso b₁ ⟨x, hx1⟩).1 = (iso b₂ ⟨x, hx2⟩).1 := by
        rintro b _ rfl x hx1 hx2; rfl
      let sfun : Fin n → Fin n := fun i => (iso (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).1
      have hsinj : Function.Injective sfun := by
        intro i j hij
        have hi : sfun i ∈ (refBlock L hsum (blockOf L hsum i)).image w := (iso _ _).2
        have hj : sfun j ∈ (refBlock L hsum (blockOf L hsum j)).image w := (iso _ _).2
        rcases Finset.mem_image.mp hi with ⟨i', hi', hwi'⟩
        rcases Finset.mem_image.mp hj with ⟨j', hj', hwj'⟩
        have heq' : i' = j' := w.injective (hwi'.trans (hij.trans hwj'.symm))
        simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hj'
        have hblk : blockOf L hsum i = blockOf L hsum j := hi'.symm.trans (heq' ▸ hj')
        have h1 : (iso (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).1 =
            (iso (blockOf L hsum i) ⟨j, by simp [refBlock, hblk]⟩).1 :=
          hij.trans (hiso_congr hblk.symm j _ _)
        exact congrArg Subtype.val ((iso (blockOf L hsum i)).injective (Subtype.ext h1))
      let sPerm : Equiv.Perm (Fin n) := Equiv.ofBijective sfun (Finite.injective_iff_bijective.mp hsinj)
      let s : LabeledWord L hsum := ⟨sPerm, by
        intro i j hblk hij
        change sfun i < sfun j
        have hlt : (iso (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).1 <
            (iso (blockOf L hsum i) ⟨j, by simp [refBlock, hblk]⟩).1 :=
          (iso (blockOf L hsum i)).strictMono hij
        have hjeq : (iso (blockOf L hsum i) ⟨j, by simp [refBlock, hblk]⟩).1 = sfun j :=
          hiso_congr hblk j _ _
        rwa [hjeq] at hlt⟩
      let π : BlockPerm := fun b =>
        Equiv.ofBijective
          (fun x : refBlock L hsum b => (iso b).symm ⟨w x.1, Finset.mem_image_of_mem _ x.2⟩)
          (Finite.injective_iff_bijective.mp fun x y hxy => by
            have h1 := congrArg (fun z => (iso b z).1) hxy
            simp only [OrderIso.apply_symm_apply] at h1
            exact Subtype.ext (w.injective h1))
      refine ⟨(s, π), ?_⟩
      ext i
      apply congrArg Fin.val
      change sfun (π (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).1 = w i
      set b := blockOf L hsum i
      have hmem := (π b ⟨i, by simp [refBlock, b]⟩).2
      have hblk : blockOf L hsum (π b ⟨i, by simp [refBlock, b]⟩).1 = b :=
        (Finset.mem_filter.mp hmem).2
      have h1 : sfun (π b ⟨i, by simp [refBlock, b]⟩).1 =
          (iso b (π b ⟨i, by simp [refBlock, b]⟩)).1 :=
        hiso_congr hblk (π b ⟨i, by simp [refBlock, b]⟩).1 _ hmem
      rw [h1]
      change (iso b ((iso b).symm ⟨w i, Finset.mem_image_of_mem _ (by simp [refBlock, b])⟩)).1 = w i
      simp
  exact Equiv.ofBijective toPerm hbij

/-- Exact uniform-fiber projection from `LabeledWord L hsum` onto `(a, b)`-shuffles
(`S : Finset (Fin (a + b))` of cardinality `a`) for two distinct blocks `A ≠ B`. -/
noncomputable def projShuffle {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (s : LabeledWord L hsum) :
    { S : Finset (Fin (L[A.val] + L[B.val])) // S.card = L[A.val] } :=
  let U : Finset (Fin n) := (refBlock L hsum A ∪ refBlock L hsum B).image s.1
  have hdisj : Disjoint (refBlock L hsum A) (refBlock L hsum B) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    exact hAB (hxA.symm.trans hxB)
  have hcardU : U.card = L[A.val] + L[B.val] := by
    rw [Finset.card_image_of_injective _ s.1.injective, Finset.card_union_of_disjoint hdisj,
      card_refBlock, card_refBlock]
  let eU : Fin (L[A.val] + L[B.val]) ≃o U := Finset.orderIsoOfFin U hcardU
  let S : Finset (Fin (L[A.val] + L[B.val])) :=
    Finset.univ.filter (fun k => (eU k).1 ∈ (refBlock L hsum A).image s.1)
  have hcardS : S.card = L[A.val] := by
    refine Eq.trans ?_ (card_refBlock L hsum A)
    rw [← Finset.card_image_of_injective _ s.1.injective]
    refine Finset.card_bij (fun k _ => (eU k).1) ?_ ?_ ?_
    · intro k hk; exact (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ h; exact eU.injective (Subtype.ext h)
    · intro y hy
      have hyU : y ∈ U := by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx)
      refine ⟨eU.symm ⟨y, hyU⟩, ?_, by simp⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, OrderIso.apply_symm_apply]
      exact hy
  ⟨S, hcardS⟩

/-- Order-preservation of `projShuffle`: `s (blockElem A p) < s (blockElem B q)` iff
the `p`-th element of `S` is less than the `q`-th element of `Sᶜ`. -/
lemma projShuffle_lt_iff {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (s : LabeledWord L hsum)
    (p q : ℕ) (hp : p < L[A.val]) (hq : q < L[B.val]) :
    s.1 (blockElem L hsum A p hp) < s.1 (blockElem L hsum B q hq) ↔
      (Finset.orderEmbOfFin (projShuffle A B hAB s).1 (projShuffle A B hAB s).2 ⟨p, hp⟩) <
      (Finset.orderEmbOfFin ((projShuffle A B hAB s).1ᶜ)
        (by rw [Finset.card_compl, Fintype.card_fin, (projShuffle A B hAB s).2]; omega) ⟨q, hq⟩) := by
  set a := L[A.val]
  set b := L[B.val]
  let U : Finset (Fin n) := (refBlock L hsum A ∪ refBlock L hsum B).image s.1
  have hdisj : Disjoint (refBlock L hsum A) (refBlock L hsum B) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    exact hAB (hxA.symm.trans hxB)
  have hcardU : U.card = a + b := by
    rw [Finset.card_image_of_injective _ s.1.injective, Finset.card_union_of_disjoint hdisj,
      card_refBlock, card_refBlock]
  let eU : Fin (a + b) ≃o U := Finset.orderIsoOfFin U hcardU
  set S := (projShuffle A B hAB s).1
  have hS_card : S.card = a := (projShuffle A B hAB s).2
  have hSc_card : Sᶜ.card = b := by rw [Finset.card_compl, Fintype.card_fin, hS_card]; omega
  -- eU maps S order-isomorphically onto s(refBlock A), and Sᶜ onto s(refBlock B)!
  have hA_eq : s.1 (blockElem L hsum A p hp) = (eU (Finset.orderEmbOfFin S hS_card ⟨p, hp⟩)).1 := by
    let e₁ : Fin a ≃o (refBlock L hsum A).image s.1 :=
      (Finset.orderIsoOfFin (refBlock L hsum A) (card_refBlock L hsum A)).trans
        ⟨Equiv.ofBijective
          (fun x => ⟨s.1 x.1, Finset.mem_image_of_mem _ x.2⟩)
          ⟨fun x y hxy => Subtype.ext (s.1.injective (congrArg Subtype.val hxy)),
           fun ⟨y, hy⟩ => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩,
         fun {x y} => by
           change s.1 x.1 ≤ s.1 y.1 ↔ x.1 ≤ y.1
           have hbx : blockOf L hsum x.1 = A := by simpa [refBlock] using x.2
           have hby : blockOf L hsum y.1 = A := by simpa [refBlock] using y.2
           constructor
           · intro hle; by_contra hlt; push Not at hlt
             exact not_le_of_gt (s.2 y.1 x.1 (hby.trans hbx.symm) hlt) hle
           · intro hle; rcases eq_or_lt_of_le hle with heq | hlt
             · rw [heq]
             · exact (s.2 x.1 y.1 (hbx.trans hby.symm) hlt).le⟩
    let e₂ : Fin a ≃o (refBlock L hsum A).image s.1 :=
      (Finset.orderIsoOfFin S hS_card).trans
        ⟨Equiv.ofBijective
          (fun k : S => ⟨(eU k.1).1, by
            have hk := k.2; exact (Finset.mem_filter.mp hk).2⟩)
          ⟨fun k₁ k₂ h => by
            have h' : (eU k₁.1).1 = (eU k₂.1).1 := congrArg (Subtype.val (p := (· ∈ (refBlock L hsum A).image s.1))) h
            exact Subtype.ext (eU.injective (Subtype.ext h')),
           fun ⟨y, hy⟩ => by
             have hyU : y ∈ U := by
               rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
               exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx)
             refine ⟨⟨eU.symm ⟨y, hyU⟩, ?_⟩, Subtype.ext (congrArg (Subtype.val (p := (· ∈ U))) (eU.apply_symm_apply ⟨y, hyU⟩))⟩
             exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
               rw [show (eU (eU.symm ⟨y, hyU⟩)).1 = y from congrArg (Subtype.val (p := (· ∈ U))) (eU.apply_symm_apply ⟨y, hyU⟩)]
               exact hy⟩⟩,
         fun {k₁ k₂} => by
           change (eU k₁.1).1 ≤ (eU k₂.1).1 ↔ k₁.1 ≤ k₂.1
           exact eU.le_iff_le⟩
    have heq : e₁ = e₂ := Subsingleton.elim _ _
    change (e₁ ⟨p, hp⟩).1 = (e₂ ⟨p, hp⟩).1
    rw [heq]
  have hB_eq : s.1 (blockElem L hsum B q hq) = (eU (Finset.orderEmbOfFin Sᶜ hSc_card ⟨q, hq⟩)).1 := by
    have hmem_compl : ∀ k : Fin (a + b), k ∈ Sᶜ ↔ (eU k).1 ∈ (refBlock L hsum B).image s.1 := by
      intro k
      simp only [Finset.mem_compl, S, projShuffle, Finset.mem_filter, Finset.mem_univ, true_and]
      have hkU : (eU k).1 ∈ U := (eU k).2
      rcases Finset.mem_image.mp hkU with ⟨x, hx, hxk⟩
      rw [← hxk]
      constructor
      · intro hnotA
        rcases Finset.mem_union.mp hx with hxA | hxB
        · exact absurd (Finset.mem_image_of_mem _ hxA) hnotA
        · exact Finset.mem_image_of_mem _ hxB
      · intro hB hA
        rcases Finset.mem_image.mp hA with ⟨x₁, hx₁, hx₁eq⟩
        rcases Finset.mem_image.mp hB with ⟨x₂, hx₂, hx₂eq⟩
        have hx12 : x₁ = x₂ := s.1.injective (hx₁eq.trans hx₂eq.symm)
        exact Finset.disjoint_left.mp hdisj hx₁ (hx12 ▸ hx₂)
    let e₁ : Fin b ≃o (refBlock L hsum B).image s.1 :=
      (Finset.orderIsoOfFin (refBlock L hsum B) (card_refBlock L hsum B)).trans
        ⟨Equiv.ofBijective
          (fun x => ⟨s.1 x.1, Finset.mem_image_of_mem _ x.2⟩)
          ⟨fun x y hxy => Subtype.ext (s.1.injective (congrArg Subtype.val hxy)),
           fun ⟨y, hy⟩ => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩,
         fun {x y} => by
           change s.1 x.1 ≤ s.1 y.1 ↔ x.1 ≤ y.1
           have hbx : blockOf L hsum x.1 = B := by simpa [refBlock] using x.2
           have hby : blockOf L hsum y.1 = B := by simpa [refBlock] using y.2
           constructor
           · intro hle; by_contra hlt; push Not at hlt
             exact not_le_of_gt (s.2 y.1 x.1 (hby.trans hbx.symm) hlt) hle
           · intro hle; rcases eq_or_lt_of_le hle with heq | hlt
             · rw [heq]
             · exact (s.2 x.1 y.1 (hbx.trans hby.symm) hlt).le⟩
    let e₂ : Fin b ≃o (refBlock L hsum B).image s.1 :=
      (Finset.orderIsoOfFin Sᶜ hSc_card).trans
        ⟨Equiv.ofBijective
          (fun k : (Sᶜ : Finset _) => ⟨(eU k.1).1, (hmem_compl k.1).mp k.2⟩)
          ⟨fun k₁ k₂ h => by
            have h' : (eU k₁.1).1 = (eU k₂.1).1 := congrArg (Subtype.val (p := (· ∈ (refBlock L hsum B).image s.1))) h
            exact Subtype.ext (eU.injective (Subtype.ext h')),
           fun ⟨y, hy⟩ => by
             have hyU : y ∈ U := by
               rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
               exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx)
             refine ⟨⟨eU.symm ⟨y, hyU⟩, (hmem_compl _).mpr ?_⟩,
               Subtype.ext (congrArg (Subtype.val (p := (· ∈ U))) (eU.apply_symm_apply ⟨y, hyU⟩))⟩
             rw [show (eU (eU.symm ⟨y, hyU⟩)).1 = y from congrArg (Subtype.val (p := (· ∈ U))) (eU.apply_symm_apply ⟨y, hyU⟩)]
             exact hy⟩,
         fun {k₁ k₂} => by
           change (eU k₁.1).1 ≤ (eU k₂.1).1 ↔ k₁.1 ≤ k₂.1
           exact eU.le_iff_le⟩
    have heq : e₁ = e₂ := Subsingleton.elim _ _
    change (e₁ ⟨q, hq⟩).1 = (e₂ ⟨q, hq⟩).1
    rw [heq]
  rw [hA_eq, hB_eq]
  exact eU.lt_iff_lt

/-- All fibers of `projShuffle A B hAB` have identical cardinality! -/
lemma projShuffle_fiber_card_eq {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B)
    (S₁ S₂ : { S : Finset (Fin (L[A.val] + L[B.val])) // S.card = L[A.val] }) :
    ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s => projShuffle A B hAB s = S₁)).card =
    ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s => projShuffle A B hAB s = S₂)).card := by
  let a := L[A.val]
  let b := L[B.val]
  have hdisj : Disjoint (refBlock L hsum A) (refBlock L hsum B) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    exact hAB (hxA.symm.trans hxB)
  have hle : ∀ (T₁ T₂ : { S : Finset (Fin (a + b)) // S.card = a }),
      ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s => projShuffle A B hAB s = T₁)).card ≤
      ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s => projShuffle A B hAB s = T₂)).card := by
    intro T₁ T₂
    have hTc₁ : T₁.1ᶜ.card = b := by rw [Finset.card_compl, Fintype.card_fin, T₁.2]; omega
    have hTc₂ : T₂.1ᶜ.card = b := by rw [Finset.card_compl, Fintype.card_fin, T₂.2]; omega
    let fS : T₁.1 ≃o T₂.1 := (Finset.orderIsoOfFin T₁.1 T₁.2).symm.trans (Finset.orderIsoOfFin T₂.1 T₂.2)
    let fSc : (T₁.1ᶜ : Finset _) ≃o (T₂.1ᶜ : Finset _) :=
      (Finset.orderIsoOfFin T₁.1ᶜ hTc₁).symm.trans (Finset.orderIsoOfFin T₂.1ᶜ hTc₂)
    let ρFun : Fin (a + b) → Fin (a + b) := fun k =>
      if h : k ∈ T₁.1 then (fS ⟨k, h⟩).1 else (fSc ⟨k, Finset.mem_compl.mpr h⟩).1
    have hρInj : Function.Injective ρFun := by
      intro k₁ k₂ hk
      by_cases h1 : k₁ ∈ T₁.1 <;> by_cases h2 : k₂ ∈ T₁.1
      · simp only [ρFun, dite_eq_left h1, dite_eq_left h2] at hk
        exact congrArg Subtype.val (fS.injective (Subtype.ext hk))
      · simp only [ρFun, dite_eq_left h1, dite_eq_right h2] at hk
        exact absurd (hk ▸ (fS _).2) (Finset.mem_compl.mp (fSc _).2)
      · simp only [ρFun, dite_eq_right h1, dite_eq_left h2] at hk
        exact absurd (hk.symm ▸ (fS _).2) (Finset.mem_compl.mp (fSc _).2)
      · simp only [ρFun, dite_eq_right h1, dite_eq_right h2] at hk
        exact congrArg Subtype.val (fSc.injective (Subtype.ext hk))
    let ρ : Equiv.Perm (Fin (a + b)) := Equiv.ofBijective ρFun (Finite.injective_iff_bijective.mp hρInj)
    have hρ_mem : ∀ k : Fin (a + b), ρ k ∈ T₂.1 ↔ k ∈ T₁.1 := by
      intro k
      by_cases h : k ∈ T₁.1
      · simp only [h, iff_true]; change ρFun k ∈ T₂.1; simp only [ρFun, dite_eq_left h]; exact (fS _).2
      · simp only [h, iff_false]; change ρFun k ∉ T₂.1; simp only [ρFun, dite_eq_right h]
        exact Finset.mem_compl.mp (fSc _).2
    let φ (s : LabeledWord L hsum) (hs : projShuffle A B hAB s = T₁) : LabeledWord L hsum :=
      let U : Finset (Fin n) := (refBlock L hsum A ∪ refBlock L hsum B).image s.1
      have hcardU : U.card = a + b := by
        rw [Finset.card_image_of_injective _ s.1.injective, Finset.card_union_of_disjoint hdisj,
          card_refBlock, card_refBlock]
      let eU : Fin (a + b) ≃o U := Finset.orderIsoOfFin U hcardU
      let τFun : Fin n → Fin n := fun y =>
        if h : y ∈ U then (eU (ρ (eU.symm ⟨y, h⟩))).1 else y
      have hτInj : Function.Injective τFun := by
        intro y₁ y₂ hy
        by_cases h1 : y₁ ∈ U <;> by_cases h2 : y₂ ∈ U
        · simp only [τFun, dite_eq_left h1, dite_eq_left h2] at hy
          exact congrArg Subtype.val (eU.symm.injective (ρ.injective (eU.injective (Subtype.ext hy))))
        · simp only [τFun, dite_eq_left h1, dite_eq_right h2] at hy; exact absurd (hy ▸ (eU _).2) h2
        · simp only [τFun, dite_eq_right h1, dite_eq_left h2] at hy; exact absurd (hy.symm ▸ (eU _).2) h1
        · simpa [τFun, h1, h2] using hy
      let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτInj)
      ⟨τ * s.1, by
        intro x y hblk hxy
        have hsxy : s.1 x < s.1 y := s.2 x y hblk hxy
        change τFun (s.1 x) < τFun (s.1 y)
        by_cases hA : blockOf L hsum x = A
        · have hAy : blockOf L hsum y = A := hblk.symm.trans hA
          have hxU : s.1 x ∈ U := Finset.mem_image_of_mem _ (Finset.mem_union_left _ (by simp [refBlock, hA]))
          have hyU : s.1 y ∈ U := Finset.mem_image_of_mem _ (Finset.mem_union_left _ (by simp [refBlock, hAy]))
          simp only [τFun, dite_eq_left hxU, dite_eq_left hyU]
          have hk1 : eU.symm ⟨s.1 x, hxU⟩ ∈ T₁.1 := by
            rw [← hs]; dsimp only [projShuffle]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [show (Finset.orderIsoOfFin U _ (eU.symm ⟨s.1 x, hxU⟩)).1 = s.1 x from
              congrArg Subtype.val (eU.apply_symm_apply ⟨s.1 x, hxU⟩)]
            exact Finset.mem_image_of_mem _ (by simp [refBlock, hA])
          have hk2 : eU.symm ⟨s.1 y, hyU⟩ ∈ T₁.1 := by
            rw [← hs]; dsimp only [projShuffle]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [show (Finset.orderIsoOfFin U _ (eU.symm ⟨s.1 y, hyU⟩)).1 = s.1 y from
              congrArg Subtype.val (eU.apply_symm_apply ⟨s.1 y, hyU⟩)]
            exact Finset.mem_image_of_mem _ (by simp [refBlock, hAy])
          have hlt2 : ρ (eU.symm ⟨s.1 x, hxU⟩) < ρ (eU.symm ⟨s.1 y, hyU⟩) := by
            change ρFun _ < ρFun _
            simp only [ρFun, dite_eq_left hk1, dite_eq_left hk2]
            exact fS.strictMono (eU.symm.strictMono hsxy)
          exact eU.strictMono hlt2
        · by_cases hB : blockOf L hsum x = B
          · have hBy : blockOf L hsum y = B := hblk.symm.trans hB
            have hxU : s.1 x ∈ U := Finset.mem_image_of_mem _ (Finset.mem_union_right _ (by simp [refBlock, hB]))
            have hyU : s.1 y ∈ U := Finset.mem_image_of_mem _ (Finset.mem_union_right _ (by simp [refBlock, hBy]))
            simp only [τFun, dite_eq_left hxU, dite_eq_left hyU]
            have hk1 : eU.symm ⟨s.1 x, hxU⟩ ∉ T₁.1 := by
              rw [← hs]; dsimp only [projShuffle]; intro hmem
              have hA' := (Finset.mem_filter.mp hmem).2
              rw [show (Finset.orderIsoOfFin U _ (eU.symm ⟨s.1 x, hxU⟩)).1 = s.1 x from
                congrArg Subtype.val (eU.apply_symm_apply ⟨s.1 x, hxU⟩)] at hA'
              rcases Finset.mem_image.mp hA' with ⟨z, hz, hzx⟩
              have := s.1.injective hzx; subst this
              exact hA (by simpa [refBlock] using hz)
            have hk2 : eU.symm ⟨s.1 y, hyU⟩ ∉ T₁.1 := by
              rw [← hs]; dsimp only [projShuffle]; intro hmem
              have hA' := (Finset.mem_filter.mp hmem).2
              rw [show (Finset.orderIsoOfFin U _ (eU.symm ⟨s.1 y, hyU⟩)).1 = s.1 y from
                congrArg Subtype.val (eU.apply_symm_apply ⟨s.1 y, hyU⟩)] at hA'
              rcases Finset.mem_image.mp hA' with ⟨z, hz, hzy⟩
              have := s.1.injective hzy; subst this
              exact hA (hblk.trans (by simpa [refBlock] using hz))
            have hlt2 : ρ (eU.symm ⟨s.1 x, hxU⟩) < ρ (eU.symm ⟨s.1 y, hyU⟩) := by
              change ρFun _ < ρFun _
              simp only [ρFun, dite_eq_right hk1, dite_eq_right hk2]
              exact fSc.strictMono (eU.symm.strictMono hsxy)
            exact eU.strictMono hlt2
          · have hxU : s.1 x ∉ U := by
              intro hmem; rcases Finset.mem_image.mp hmem with ⟨z, hz, hzx⟩
              have := s.1.injective hzx; subst this
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact hA (by simpa [refBlock] using h1)
              · exact hB (by simpa [refBlock] using h2)
            have hyU : s.1 y ∉ U := by
              intro hmem; rcases Finset.mem_image.mp hmem with ⟨z, hz, hzy⟩
              have := s.1.injective hzy; subst this
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact hA (hblk.trans (by simpa [refBlock] using h1))
              · exact hB (hblk.trans (by simpa [refBlock] using h2))
            simp only [τFun, dite_eq_right hxU, dite_eq_right hyU]
            exact hsxy⟩
    refine Finset.card_le_card_of_injOn (fun s => if h : projShuffle A B hAB s = T₁ then φ s h else s) ?_ ?_
    · intro s hs
      have hs1 : projShuffle A B hAB s = T₁ := (Finset.mem_filter.mp hs).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hs1]
      apply Subtype.ext
      let U : Finset (Fin n) := (refBlock L hsum A ∪ refBlock L hsum B).image s.1
      have hcardU : U.card = a + b := by
        rw [Finset.card_image_of_injective _ s.1.injective, Finset.card_union_of_disjoint hdisj,
          card_refBlock, card_refBlock]
      let eU : Fin (a + b) ≃o U := Finset.orderIsoOfFin U hcardU
      have hU_eq : (refBlock L hsum A ∪ refBlock L hsum B).image (φ s hs1).1 = U := by
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxU : s.1 x ∈ U := Finset.mem_image_of_mem _ hx
          change (if h : s.1 x ∈ U then (eU (ρ (eU.symm ⟨s.1 x, h⟩))).1 else s.1 x) ∈ U
          rw [dite_eq_left hxU]; exact (eU _).2
        · intro hy
          let k := ρ⁻¹ (eU.symm ⟨y, hy⟩)
          rcases Finset.mem_image.mp (eU k).2 with ⟨x, hx, hxk⟩
          refine ⟨x, hx, ?_⟩
          have hxU : s.1 x ∈ U := Finset.mem_image_of_mem _ hx
          change (if h : s.1 x ∈ U then (eU (ρ (eU.symm ⟨s.1 x, h⟩))).1 else s.1 x) = y
          rw [dite_eq_left hxU]
          have hsub : (⟨s.1 x, hxU⟩ : U) = eU k := Subtype.ext hxk
          rw [hsub, OrderIso.symm_apply_apply]
          simp [k]
      ext k
      simp only [projShuffle, Finset.mem_filter, Finset.mem_univ, true_and]
      have heU_eq : (Finset.orderIsoOfFin ((refBlock L hsum A ∪ refBlock L hsum B).image (φ s hs1).1)
          (by rw [hU_eq]; exact hcardU) k).1 = (eU k).1 :=
        orderIsoOfFin_val_congr _ hcardU hU_eq k
      rw [heU_eq]
      constructor
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hxA, hxk⟩
        have hxU : s.1 x ∈ U := Finset.mem_image_of_mem _ (Finset.mem_union_left _ hxA)
        change (if h : s.1 x ∈ U then (eU (ρ (eU.symm ⟨s.1 x, h⟩))).1 else s.1 x) = (eU k).1 at hxk
        rw [dite_eq_left hxU] at hxk
        have hk_eq : ρ (eU.symm ⟨s.1 x, hxU⟩) = k := eU.injective (Subtype.ext hxk)
        rw [← hk_eq, hρ_mem, ← hs1]; dsimp only [projShuffle]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [show (Finset.orderIsoOfFin U _ (eU.symm ⟨s.1 x, hxU⟩)).1 = s.1 x from
          congrArg Subtype.val (eU.apply_symm_apply ⟨s.1 x, hxU⟩)]
        exact Finset.mem_image_of_mem _ hxA
      · intro hk2
        have hk1 : ρ⁻¹ k ∈ T₁.1 := by rw [← hρ_mem, perm_apply_inv_self]; exact hk2
        rw [← hs1] at hk1
        have hmemA := (Finset.mem_filter.mp hk1).2
        rcases Finset.mem_image.mp hmemA with ⟨x, hxA, hxk⟩
        refine Finset.mem_image.mpr ⟨x, hxA, ?_⟩
        have hxU : s.1 x ∈ U := Finset.mem_image_of_mem _ (Finset.mem_union_left _ hxA)
        change (if h : s.1 x ∈ U then (eU (ρ (eU.symm ⟨s.1 x, h⟩))).1 else s.1 x) = (eU k).1
        rw [dite_eq_left hxU]
        have hsub : (⟨s.1 x, hxU⟩ : U) = eU (ρ⁻¹ k) := Subtype.ext hxk
        rw [hsub, OrderIso.symm_apply_apply, perm_apply_inv_self]
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 : projShuffle A B hAB s₁ = T₁ := (Finset.mem_filter.mp hs₁).2
      have h2 : projShuffle A B hAB s₂ = T₁ := (Finset.mem_filter.mp hs₂).2
      simp only [dite_eq_left h1, dite_eq_left h2] at heq
      let U₁ := (refBlock L hsum A ∪ refBlock L hsum B).image s₁.1
      let U₂ := (refBlock L hsum A ∪ refBlock L hsum B).image s₂.1
      have hcardU₁ : U₁.card = a + b := by
        rw [Finset.card_image_of_injective _ s₁.1.injective, Finset.card_union_of_disjoint hdisj,
          card_refBlock, card_refBlock]
      have hcardU₂ : U₂.card = a + b := by
        rw [Finset.card_image_of_injective _ s₂.1.injective, Finset.card_union_of_disjoint hdisj,
          card_refBlock, card_refBlock]
      let eU₁ := Finset.orderIsoOfFin U₁ hcardU₁
      let eU₂ := Finset.orderIsoOfFin U₂ hcardU₂
      have hU_pres : ∀ (s : LabeledWord L hsum) (hs : projShuffle A B hAB s = T₁),
          (refBlock L hsum A ∪ refBlock L hsum B).image (φ s hs).1 =
          (refBlock L hsum A ∪ refBlock L hsum B).image s.1 := by
        intro s hs
        set U := (refBlock L hsum A ∪ refBlock L hsum B).image s.1
        have hcardU : U.card = a + b := by
          rw [Finset.card_image_of_injective _ s.1.injective, Finset.card_union_of_disjoint hdisj,
            card_refBlock, card_refBlock]
        let eU := Finset.orderIsoOfFin U hcardU
        ext y; simp only [Finset.mem_image]; constructor
        · rintro ⟨x, hx, rfl⟩
          have hxU : s.1 x ∈ U := Finset.mem_image_of_mem _ hx
          change (if h : s.1 x ∈ U then (eU (ρ (eU.symm ⟨s.1 x, h⟩))).1 else s.1 x) ∈ U
          rw [dite_eq_left hxU]; exact (eU _).2
        · intro hy
          rcases Finset.mem_image.mp (eU (ρ⁻¹ (eU.symm ⟨y, hy⟩))).2 with ⟨x, hx, hxk⟩
          refine ⟨x, hx, ?_⟩
          have hxU : s.1 x ∈ U := Finset.mem_image_of_mem _ hx
          change (if h : s.1 x ∈ U then (eU (ρ (eU.symm ⟨s.1 x, h⟩))).1 else s.1 x) = y
          rw [dite_eq_left hxU]
          have hsub : (⟨s.1 x, hxU⟩ : U) = eU (ρ⁻¹ (eU.symm ⟨y, hy⟩)) := Subtype.ext hxk
          rw [hsub, OrderIso.symm_apply_apply, perm_apply_inv_self, OrderIso.apply_symm_apply]
      have hU12 : U₁ = U₂ := by
        dsimp only [U₁, U₂]
        rw [← hU_pres s₁ h1, ← hU_pres s₂ h2, heq]
      apply Subtype.ext; apply Equiv.ext; intro x
      have hx := Equiv.congr_fun (congrArg Subtype.val heq) x
      by_cases hmem : x ∈ refBlock L hsum A ∪ refBlock L hsum B
      · have hx1 : s₁.1 x ∈ U₁ := Finset.mem_image_of_mem _ hmem
        have hx2 : s₂.1 x ∈ U₂ := Finset.mem_image_of_mem _ hmem
        change (if h : s₁.1 x ∈ U₁ then (eU₁ (ρ (eU₁.symm ⟨s₁.1 x, h⟩))).1 else s₁.1 x) =
               (if h : s₂.1 x ∈ U₂ then (eU₂ (ρ (eU₂.symm ⟨s₂.1 x, h⟩))).1 else s₂.1 x) at hx
        rw [dite_eq_left hx1, dite_eq_left hx2] at hx
        have heU12 : ∀ k, (eU₁ k).1 = (eU₂ k).1 := fun k =>
          orderIsoOfFin_val_congr hcardU₁ hcardU₂ hU12 k
        have hk_eq : ρ (eU₁.symm ⟨s₁.1 x, hx1⟩) = ρ (eU₂.symm ⟨s₂.1 x, hx2⟩) := by
          rw [heU12] at hx
          exact eU₂.injective (Subtype.ext hx)
        have hsymm := ρ.injective hk_eq
        have hval := congrArg (fun k => (eU₁ k).1) hsymm
        rw [OrderIso.apply_symm_apply, heU12, OrderIso.apply_symm_apply] at hval
        exact hval
      · have hx1 : s₁.1 x ∉ U₁ := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨z, hz, hzx⟩
          exact hmem (s₁.1.injective hzx ▸ hz)
        have hx2 : s₂.1 x ∉ U₂ := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨z, hz, hzx⟩
          exact hmem (s₂.1.injective hzx ▸ hz)
        change (if h : s₁.1 x ∈ U₁ then (eU₁ (ρ (eU₁.symm ⟨s₁.1 x, h⟩))).1 else s₁.1 x) =
               (if h : s₂.1 x ∈ U₂ then (eU₂ (ρ (eU₂.symm ⟨s₂.1 x, h⟩))).1 else s₂.1 x) at hx
        rwa [dite_eq_right hx1, dite_eq_right hx2] at hx
  exact le_antisymm (hle S₁ S₂) (hle S₂ S₁)

/-- Exact count of labeled words where `t(blockElem A p) < t(blockElem B q)` in terms of
`(a, b)`-shuffles `S ⊆ Fin (a + b)` of cardinality `a`. -/
theorem card_labeledWord_lt_mul_choose {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B)
    (p q : ℕ) (hp : p < L[A.val]) (hq : q < L[B.val]) :
    ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun t => t.1 (blockElem L hsum A p hp) < t.1 (blockElem L hsum B q hq))).card *
        Nat.choose (L[A.val] + L[B.val]) L[A.val] =
      Fintype.card (LabeledWord L hsum) *
        ((Finset.univ : Finset { S : Finset (Fin (L[A.val] + L[B.val])) // S.card = L[A.val] }).filter
          (fun S => (Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩) <
            (Finset.orderEmbOfFin S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) ⟨q, hq⟩))).card := by
  set a := L[A.val]
  set b := L[B.val]
  let Shuf := { S : Finset (Fin (a + b)) // S.card = a }
  have hcardShuf : Fintype.card Shuf = Nat.choose (a + b) a := card_finset_card_eq (a + b) a
  have hneShuf : Nonempty Shuf := by
    refine ⟨⟨Finset.univ.filter (fun k : Fin (a + b) => k.val < a), ?_⟩⟩
    have hEq : Finset.univ.filter (fun k : Fin (a + b) => k.val < a) =
        Finset.univ.image (fun i : Fin a => (⟨i.val, by omega⟩ : Fin (a + b))) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hk; exact ⟨⟨k.val, hk⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hEq, Finset.card_image_of_injective _ (fun i j h => Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  rcases hneShuf with ⟨S₀⟩
  set M := ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s => projShuffle A B hAB s = S₀)).card
  have hfiber : ∀ S : Shuf,
      ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s => projShuffle A B hAB s = S)).card = M :=
    fun S => projShuffle_fiber_card_eq A B hAB S S₀
  have htot : Fintype.card (LabeledWord L hsum) = Nat.choose (a + b) a * M := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := projShuffle A B hAB)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.sum_congr rfl (fun S _ => hfiber S), Finset.sum_const, Finset.card_univ, hcardShuf, smul_eq_mul]
  let goodShuf : Finset Shuf := Finset.univ.filter (fun S =>
    (Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩) <
    (Finset.orderEmbOfFin S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) ⟨q, hq⟩))
  have hfilt : ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun t => t.1 (blockElem L hsum A p hp) < t.1 (blockElem L hsum B q hq))).card =
      goodShuf.card * M := by
    have hmaps : ∀ t ∈ (Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun t => t.1 (blockElem L hsum A p hp) < t.1 (blockElem L hsum B q hq)),
        projShuffle A B hAB t ∈ goodShuf := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (projShuffle_lt_iff A B hAB t p q hp hq).mp (Finset.mem_filter.mp ht).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib2 : ∀ S ∈ goodShuf,
        (((Finset.univ : Finset (LabeledWord L hsum)).filter
          (fun t => t.1 (blockElem L hsum A p hp) < t.1 (blockElem L hsum B q hq))).filter
          (fun t => projShuffle A B hAB t = S)).card = M := by
      intro S hS
      rw [← hfiber S]
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        rw [projShuffle_lt_iff A B hAB t p q hp hq]
        rcases h with rfl
        exact (Finset.mem_filter.mp hS).2
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul]
  rw [hfilt, htot]; ring

/-! ### Exact `(a, b)`-Shuffle Difference Formula -/

/-- Exact count of `(a, b)`-shuffles `S` with `A_p < B_q`:
`A_p < B_q` iff `|S ∩ {0, ..., p + q}| >= p + 1`. -/
lemma shuf_lt_iff_card_prefix {a b : ℕ} (S : { S : Finset (Fin (a + b)) // S.card = a })
    (p q : ℕ) (hp : p < a) (hq : q < b) :
    (Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩) <
      (Finset.orderEmbOfFin S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) ⟨q, hq⟩) ↔
      p + 1 ≤ (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q)).card := by
  set Ap := Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩
  set Bq := Finset.orderEmbOfFin S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) ⟨q, hq⟩
  -- Number of elements of S strictly less than Ap is p; number of elements of Sᶜ strictly less than Bq is q!
  have hcard_S_lt : ∀ (m : ℕ), (p + 1 ≤ (S.1.filter (fun x : Fin (a + b) => x.val ≤ m)).card) ↔ Ap.val ≤ m := by
    intro m
    constructor
    · intro hcard
      by_contra hgt; push Not at hgt
      have hsub : S.1.filter (fun x : Fin (a + b) => x.val ≤ m) ⊆
          (Finset.Iio (⟨p, hp⟩ : Fin a)).image (Finset.orderEmbOfFin S.1 S.2) := by
        intro x hx
        have hxS : x ∈ S.1 := (Finset.mem_filter.mp hx).1
        have hxm : x.val ≤ m := (Finset.mem_filter.mp hx).2
        let k := (Finset.orderIsoOfFin S.1 S.2).symm ⟨x, hxS⟩
        refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
        · rw [Finset.mem_Iio]
          have hlt : Finset.orderEmbOfFin S.1 S.2 k < Ap := by
            have hk : Finset.orderEmbOfFin S.1 S.2 k = x :=
              congrArg Subtype.val ((Finset.orderIsoOfFin S.1 S.2).apply_symm_apply ⟨x, hxS⟩)
            rw [hk]; show x.val < Ap.val; omega
          exact (Finset.orderEmbOfFin S.1 S.2).lt_iff_lt.mp hlt
        · exact congrArg Subtype.val ((Finset.orderIsoOfFin S.1 S.2).apply_symm_apply ⟨x, hxS⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (Finset.orderEmbOfFin S.1 S.2).injective, Fin.card_Iio] at hle
      dsimp only at hle
      omega
    · intro hle
      have hsub : (Finset.Iic (⟨p, hp⟩ : Fin a)).image (Finset.orderEmbOfFin S.1 S.2) ⊆
          S.1.filter (fun x : Fin (a + b) => x.val ≤ m) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S.1 S.2 k, ?_⟩
        have hkm : Finset.orderEmbOfFin S.1 S.2 k ≤ Ap :=
          (Finset.orderEmbOfFin S.1 S.2).monotone (Finset.mem_Iic.mp hk)
        exact le_trans hkm hle
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (Finset.orderEmbOfFin S.1 S.2).injective, Fin.card_Iic] at hcard
      exact hcard
  have hcard_Sc_lt : ∀ (m : ℕ), (q + 1 ≤ (S.1ᶜ.filter (fun x : Fin (a + b) => x.val ≤ m)).card) ↔ Bq.val ≤ m := by
    intro m
    set hc := (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega : S.1ᶜ.card = b)
    constructor
    · intro hcard
      by_contra hgt; push Not at hgt
      have hsub : S.1ᶜ.filter (fun x : Fin (a + b) => x.val ≤ m) ⊆
          (Finset.Iio (⟨q, hq⟩ : Fin b)).image (Finset.orderEmbOfFin S.1ᶜ hc) := by
        intro x hx
        have hxS : x ∈ S.1ᶜ := (Finset.mem_filter.mp hx).1
        have hxm : x.val ≤ m := (Finset.mem_filter.mp hx).2
        let k := (Finset.orderIsoOfFin S.1ᶜ hc).symm ⟨x, hxS⟩
        refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
        · rw [Finset.mem_Iio]
          have hlt : Finset.orderEmbOfFin S.1ᶜ hc k < Bq := by
            have hk : Finset.orderEmbOfFin S.1ᶜ hc k = x :=
              congrArg Subtype.val ((Finset.orderIsoOfFin S.1ᶜ hc).apply_symm_apply ⟨x, hxS⟩)
            rw [hk]; show x.val < Bq.val; omega
          exact (Finset.orderEmbOfFin S.1ᶜ hc).lt_iff_lt.mp hlt
        · exact congrArg Subtype.val ((Finset.orderIsoOfFin S.1ᶜ hc).apply_symm_apply ⟨x, hxS⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (Finset.orderEmbOfFin S.1ᶜ hc).injective, Fin.card_Iio] at hle
      dsimp only at hle
      omega
    · intro hle
      have hsub : (Finset.Iic (⟨q, hq⟩ : Fin b)).image (Finset.orderEmbOfFin S.1ᶜ hc) ⊆
          S.1ᶜ.filter (fun x : Fin (a + b) => x.val ≤ m) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S.1ᶜ hc k, ?_⟩
        have hkm : Finset.orderEmbOfFin S.1ᶜ hc k ≤ Bq :=
          (Finset.orderEmbOfFin S.1ᶜ hc).monotone (Finset.mem_Iic.mp hk)
        exact le_trans hkm hle
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (Finset.orderEmbOfFin S.1ᶜ hc).injective, Fin.card_Iic] at hcard
      exact hcard
  have hsum_pq : (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q)).card +
      (S.1ᶜ.filter (fun x : Fin (a + b) => x.val ≤ p + q)).card = p + q + 1 := by
    have hdisj : Disjoint (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q))
        (S.1ᶜ.filter (fun x : Fin (a + b) => x.val ≤ p + q)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q) ∪
        S.1ᶜ.filter (fun x : Fin (a + b) => x.val ≤ p + q) =
        Finset.univ.filter (fun x : Fin (a + b) => x.val ≤ p + q) := by
      ext x; by_cases hx : x ∈ S.1 <;> simp [hx]
    rw [hunion]
    have hEq : Finset.univ.filter (fun x : Fin (a + b) => x.val ≤ p + q) =
        Finset.Iic (⟨p + q, by omega⟩ : Fin (a + b)) := by
      ext x; simp [Fin.le_iff_val_le_val]
    rw [hEq, Fin.card_Iic]
  have hne : Ap ≠ Bq := by
    intro heq
    have h1 : Ap ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 ⟨p, hp⟩
    have h2 : Bq ∈ S.1ᶜ := Finset.orderEmbOfFin_mem S.1ᶜ _ ⟨q, hq⟩
    exact Finset.mem_compl.mp h2 (heq ▸ h1)
  constructor
  · intro hlt
    rw [hcard_S_lt (p + q)]
    by_contra hgt; push Not at hgt
    have h1 : Bq.val ≤ p + q := by
      rw [← hcard_Sc_lt (p + q)]
      have : ¬ (p + 1 ≤ (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q)).card) := by
        rw [hcard_S_lt (p + q)]; exact not_le_of_gt hgt
      omega
    have : Ap.val < Bq.val := hlt
    omega
  · intro hcard
    have hA : Ap.val ≤ p + q := (hcard_S_lt (p + q)).mp hcard
    have hnotB : ¬ (Bq.val ≤ p + q) := by
      rw [← hcard_Sc_lt (p + q)]; omega
    show Ap.val < Bq.val
    omega

/-- Exact count of `(a, b)`-shuffles with `B_q < A_p < B_{q + 1}` (`p < a`, `q + 1 < b`):
equals `C(p + q + 1, p) * C(a + b - p - q - 2, a - p - 1)`. -/
theorem shuf_diff_q_card {a b : ℕ} (p q : ℕ) (hp : p < a) (hq : q + 1 < b) :
    ((Finset.univ : Finset { S : Finset (Fin (a + b)) // S.card = a }).filter
      (fun S => (Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩) <
        (Finset.orderEmbOfFin S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) ⟨q + 1, hq⟩))).card -
    ((Finset.univ : Finset { S : Finset (Fin (a + b)) // S.card = a }).filter
      (fun S => (Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩) <
        (Finset.orderEmbOfFin S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) (⟨q, by omega⟩ : Fin b)))).card =
      Nat.choose (p + q + 1) p * Nat.choose (a + b - p - q - 2) (a - p - 1) := by
  let Shuf := { S : Finset (Fin (a + b)) // S.card = a }
  let E1 : Finset Shuf := Finset.univ.filter (fun S => p + 1 ≤ (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q + 1)).card)
  let E0 : Finset Shuf := Finset.univ.filter (fun S => p + 1 ≤ (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q)).card)
  have hE1 : Finset.univ.filter (fun S : Shuf => (Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩) <
      (Finset.orderEmbOfFin S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) ⟨q + 1, hq⟩)) = E1 := by
    ext S; simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [add_assoc] using shuf_lt_iff_card_prefix S p (q + 1) hp hq
  have hE0 : Finset.univ.filter (fun S : Shuf => (Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩) <
      (Finset.orderEmbOfFin S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) (⟨q, by omega⟩ : Fin b))) = E0 := by
    ext S; simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and]
    exact shuf_lt_iff_card_prefix S p q hp (by omega)
  rw [hE1, hE0]
  have hsub : E0 ⊆ E1 := by
    intro S hS
    simp only [E0, E1, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact le_trans hS (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by have := (Finset.mem_filter.mp hx).2; omega⟩)
  rw [← Finset.card_sdiff_of_subset hsub]
  -- S ∈ E1 \ E0 ↔ |S ∩ [0..p+q]| = p ∧ (p+q+1) ∈ S!
  let m : Fin (a + b) := ⟨p + q + 1, by omega⟩
  have hdiff : E1 \ E0 = Finset.univ.filter (fun S : Shuf =>
      (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q)).card = p ∧ m ∈ S.1) := by
    ext S
    simp only [Finset.mem_sdiff, E1, E0, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsplit : (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q + 1)).card =
        (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q)).card + (if m ∈ S.1 then 1 else 0) := by
      by_cases hm : m ∈ S.1
      · rw [ite_eq_left hm]
        have hEq : S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q + 1) =
            insert m (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, hle⟩
            rcases eq_or_lt_of_le hle with heq | hlt
            · left; exact Fin.ext heq
            · right; exact ⟨hxS, by omega⟩
          · rintro (rfl | ⟨hxS, hle⟩)
            · exact ⟨hm, le_refl _⟩
            · exact ⟨hxS, by omega⟩
        rw [hEq, Finset.card_insert_of_notMem]
        simp [m]
      · rw [ite_eq_right hm, add_zero]
        congr 1; ext x; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxS, hle⟩
          refine ⟨hxS, ?_⟩
          have hne : x.val ≠ p + q + 1 := fun h => hm ((show x = m from Fin.ext h) ▸ hxS)
          omega
        · rintro ⟨hxS, hle⟩; exact ⟨hxS, by omega⟩
    rw [hsplit]
    by_cases hm : m ∈ S.1
    · simp only [hm, ite_true, and_true]; omega
    · simp [hm]
  rw [hdiff]
  -- Biject with (P ⊆ Fin (p+q+1) of card p) × (Q ⊆ Fin (a+b-p-q-2) of card a-p-1)!
  let Left := { P : Finset (Fin (p + q + 1)) // P.card = p }
  let Right := { Q : Finset (Fin (a + b - p - q - 2)) // Q.card = a - p - 1 }
  have hcardL : Fintype.card Left = Nat.choose (p + q + 1) p := card_finset_card_eq (p + q + 1) p
  have hcardR : Fintype.card Right = Nat.choose (a + b - p - q - 2) (a - p - 1) :=
    card_finset_card_eq (a + b - p - q - 2) (a - p - 1)
  rw [← hcardL, ← hcardR, ← Fintype.card_prod, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨S, hS⟩ =>
        have hS' := (Finset.mem_filter.mp hS).2
        let P : Finset (Fin (p + q + 1)) :=
          Finset.univ.filter (fun i => (⟨i.val, by omega⟩ : Fin (a + b)) ∈ S.1)
        let Q : Finset (Fin (a + b - p - q - 2)) :=
          Finset.univ.filter (fun j => (⟨p + q + 2 + j.val, by omega⟩ : Fin (a + b)) ∈ S.1)
        have hP : P.card = p := by
          refine Eq.trans ?_ hS'.1
          refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (a + b))) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, by show i.val ≤ p + q; omega⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro x hx
            have hxS := (Finset.mem_filter.mp hx).1
            have hxle := (Finset.mem_filter.mp hx).2
            exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩
        have hQ : Q.card = a - p - 1 := by
          have hrem : (S.1.filter (fun x : Fin (a + b) => p + q + 2 ≤ x.val)).card = a - p - 1 := by
            have hpart : S.1.card = (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q)).card +
                1 + (S.1.filter (fun x : Fin (a + b) => p + q + 2 ≤ x.val)).card := by
              have h1 : S.1 = S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q) ∪
                  ({m} ∪ S.1.filter (fun x : Fin (a + b) => p + q + 2 ≤ x.val)) := by
                ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · intro hx
                  by_cases h1 : x.val ≤ p + q
                  · left; exact ⟨hx, h1⟩
                  · by_cases h2 : x.val = p + q + 1
                    · right; left; exact Fin.ext h2
                    · right; right; exact ⟨hx, by omega⟩
                · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
                  · exact hx
                  · exact hS'.2
                  · exact hx
              have hd1 : Disjoint (S.1.filter (fun x : Fin (a + b) => x.val ≤ p + q))
                  ({m} ∪ S.1.filter (fun x : Fin (a + b) => p + q + 2 ≤ x.val)) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                have hle := (Finset.mem_filter.mp hx1).2
                simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, m] at hx2
                rcases hx2 with rfl | ⟨_, hge⟩
                · simp at hle
                · omega
              have hd2 : Disjoint ({m} : Finset (Fin (a + b)))
                  (S.1.filter (fun x : Fin (a + b) => p + q + 2 ≤ x.val)) := by
                rw [Finset.disjoint_singleton_left]; simp [m]
              conv_lhs => rw [h1]
              rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
                Finset.card_singleton]; omega
            rw [S.2, hS'.1] at hpart; omega
          rw [← hrem]
          refine Finset.card_bij (fun j _ => (⟨p + q + 2 + j.val, by omega⟩ : Fin (a + b))) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, show p + q + 2 ≤ p + q + 2 + j.val by omega⟩
          · intro j₁ _ j₂ _ h
            have := Fin.mk.inj h; exact Fin.ext (by omega)
          · intro x hx
            have hxS := (Finset.mem_filter.mp hx).1
            have hxge := (Finset.mem_filter.mp hx).2
            refine ⟨⟨x.val - (p + q + 2), by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp; omega)⟩
            have : (⟨p + q + 2 + (x.val - (p + q + 2)), by omega⟩ : Fin (a + b)) = x :=
              Fin.ext (by simp; omega)
            rwa [this]
        (⟨P, hP⟩, ⟨Q, hQ⟩)
      invFun := fun ⟨P, Q⟩ =>
        let S : Finset (Fin (a + b)) :=
          P.1.image (fun i => ⟨i.val, by omega⟩) ∪
            insert m (Q.1.image (fun j => ⟨p + q + 2 + j.val, by omega⟩))
        have hd2 : m ∉ Q.1.image (fun j => (⟨p + q + 2 + j.val, by omega⟩ : Fin (a + b))) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
          dsimp only [m] at hj; have := Fin.mk.inj hj; omega
        have hd1 : Disjoint (P.1.image (fun i => (⟨i.val, by omega⟩ : Fin (a + b))))
            (insert m (Q.1.image (fun j => (⟨p + q + 2 + j.val, by omega⟩ : Fin (a + b))))) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_image, m] at hx2
          rcases hx2 with h | ⟨j, _, hj⟩
          · have := Fin.mk.inj h; omega
          · have := Fin.mk.inj hj; omega
        have hcardS : S.card = a := by
          rw [Finset.card_union_of_disjoint hd1, Finset.card_insert_of_notMem hd2,
            Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj h)),
            Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)),
            P.2, Q.2]; omega
        have hpref : (S.filter (fun x : Fin (a + b) => x.val ≤ p + q)).card = p := by
          have hEq : S.filter (fun x : Fin (a + b) => x.val ≤ p + q) =
              P.1.image (fun i => (⟨i.val, by omega⟩ : Fin (a + b))) := by
            ext x; simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
              Finset.mem_image, m]
            constructor
            · rintro ⟨⟨i, hi, rfl⟩ | rfl | ⟨j, hj, rfl⟩, hle⟩
              · exact ⟨i, hi, rfl⟩
              · simp at hle
              · simp at hle; omega
            · rintro ⟨i, hi, rfl⟩
              exact ⟨Or.inl ⟨i, hi, rfl⟩, show i.val ≤ p + q by omega⟩
          rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj h)), P.2]
        have hmS : m ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        ⟨⟨S, hcardS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref, hmS⟩⟩
      left_inv := by
        rintro ⟨S, hS⟩
        have hS' := (Finset.mem_filter.mp hS).2
        apply Subtype.ext; apply Subtype.ext
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨i, hi, rfl⟩ | rfl | ⟨j, hj, rfl⟩)
          · exact hi
          · exact hS'.2
          · exact hj
        · intro hx
          by_cases h1 : x.val ≤ p + q
          · left; exact ⟨⟨x.val, by omega⟩, hx, rfl⟩
          · by_cases h2 : x.val = p + q + 1
            · right; left; exact Fin.ext h2
            · right; right
              refine ⟨⟨x.val - (p + q + 2), by omega⟩, ?_, Fin.ext (by simp; omega)⟩
              have : (⟨p + q + 2 + (x.val - (p + q + 2)), by omega⟩ : Fin (a + b)) = x :=
                Fin.ext (by simp; omega)
              rwa [this]
      right_inv := by
        rintro ⟨P, Q⟩
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_image, m]
          constructor
          · rintro (⟨i', hi', h⟩ | h | ⟨j, _, h⟩)
            · have : i' = i := Fin.ext (Fin.mk.inj h); rwa [← this]
            · have := Fin.mk.inj h; omega
            · have := Fin.mk.inj h; omega
          · intro hi; left; exact ⟨i, hi, rfl⟩
        · ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_image, m]
          constructor
          · rintro (⟨i, _, h⟩ | h | ⟨j', hj', h⟩)
            · have := Fin.mk.inj h; omega
            · have := Fin.mk.inj h; omega
            · have : j' = j := Fin.ext (by have := Fin.mk.inj h; omega); rwa [← this]
          · intro hj; right; right; exact ⟨j, hj, rfl⟩ }

/-! ### Section 2.2: Large Hooks vs Non-Hooks on `U_n` (`V^+`) -/

/-- Interval overlap inequality: for all reals `p ≤ q` and `r ≤ t`,
`|t - p| + |r - q| - |r - p| - |t - q| ≥ 0`. -/
lemma real_interval_overlap_nonneg {p q r t : ℝ} (hpq : p ≤ q) (hrt : r ≤ t) :
    0 ≤ |t - p| + |r - q| - |r - p| - |t - q| := by
  rcases abs_cases (t - p) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (r - q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (r - p) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases abs_cases (t - q) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    linarith

lemma pairExt_dVec {n : ℕ} (x y : Fin n) :
    pairExt 1 (dVec n) x y = |(y.val : ℝ) - (x.val : ℝ)| := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [pairExt_lt 1 _ hlt]; unfold dVec
    have h : (x.val : ℝ) ≤ (y.val : ℝ) := by exact_mod_cast hlt.le
    rw [abs_of_nonneg (by linarith)]
  · simp [pairExt_self]
  · rw [pairExt_gt 1 _ hgt, one_mul]; unfold dVec
    have h : (y.val : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast hgt.le
    rw [abs_of_nonpos (by linarith)]; ring

lemma blockOf_head_two {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (hLlen : 2 ≤ L.length)
    (k : Fin n) :
    (k.val < L[0]'(by omega) → (blockOf L hsum k).val = 0) ∧
    (L[0]'(by omega) ≤ k.val → k.val < L[0]'(by omega) + L[1]'(by omega) → (blockOf L hsum k).val = 1) ∧
    (L[0]'(by omega) + L[1]'(by omega) ≤ k.val → 2 ≤ (blockOf L hsum k).val) := by
  cases L with
  | nil => simp at hLlen
  | cons x L' =>
    cases L' with
    | nil => simp at hLlen
    | cons y rest =>
      refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
      · simp only [blockOf, blockOfAux, zero_add, List.getElem_cons_zero] at h1 ⊢; rw [ite_eq_left h1]
      · simp only [blockOf, blockOfAux, zero_add, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2 ⊢
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · simp only [blockOf, blockOfAux, zero_add, List.getElem_cons_zero, List.getElem_cons_succ] at h1 ⊢
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- Section 2.2: Every large hook `(a, 1^{n-a})` (`3 ≤ a < n`) fails to commute with every
non-hook partition `gam` on `V^+` (and hence on `rhoOrd n` and in `ℂ[S_n]`). -/
theorem noncomm_large_hook_of_not_isHook {n a : ℕ} (hn : 4 ≤ n) (ha3 : 3 ≤ a) (han : a < n)
    (gam : Nat.Partition n) (hng : ¬ IsHook gam) :
    evalRep (rhoPair n 1 (by norm_num)) (nu ℝ (hookPartition n a (by omega) (by omega))) *
      evalRep (rhoPair n 1 (by norm_num)) (nu ℝ gam) ≠
    evalRep (rhoPair n 1 (by norm_num)) (nu ℝ gam) *
      evalRep (rhoPair n 1 (by norm_num)) (nu ℝ (hookPartition n a (by omega) (by omega))) := by
  intro hcomm
  -- Step 1: If they commute on V^+, then A_gam (wVec n) is an eigenvector of A_hook in U_n with eigenvalue muU.
  let lam := hookPartition n a (by omega) (by omega)
  have hAvU : isInU (A_op n 1 (by norm_num) gam (wVec n)) :=
    evalRep_preserves_U _ (projU_mem_U (by omega) _)
  have hAw_eig : A_op n 1 (by norm_num) lam (wVec n) = (muU n (n - a) : ℝ) • wVec n := by
    unfold A_op
    rw [nu_hook_eq_R_hook ℝ (by omega) (by omega)]
    exact hook_U_eig_wVec n hn (n - a) (by omega)
  have hAgw_eig : A_op n 1 (by norm_num) lam (A_op n 1 (by norm_num) gam (wVec n)) =
      (muU n (n - a) : ℝ) • A_op n 1 (by norm_num) gam (wVec n) := by
    have h1 : (evalRep (rhoPair n 1 (by norm_num)) (nu ℝ lam) *
        evalRep (rhoPair n 1 (by norm_num)) (nu ℝ gam)) (wVec n) =
        (evalRep (rhoPair n 1 (by norm_num)) (nu ℝ gam) *
        evalRep (rhoPair n 1 (by norm_num)) (nu ℝ lam)) (wVec n) := by rw [hcomm]
    simp only [mul_apply_eq_comp] at h1
    change A_op n 1 (by norm_num) lam (A_op n 1 (by norm_num) gam (wVec n)) =
      A_op n 1 (by norm_num) gam (A_op n 1 (by norm_num) lam (wVec n)) at h1
    rw [h1, hAw_eig, map_smul]
  rcases hook_U_eigenspace_simple hn ha3 han _ hAvU hAgw_eig with ⟨c, hc⟩
  -- Step 2: Therefore <h4Vec, A_gam dVec> = <h4Vec, A_gam wVec> = c * <h4Vec, wVec> = 0!
  have hh4w : pairDot (h4Vec n hn) (wVec n) = 0 := by
    rw [wVec, ← pairDot_projU_left (by omega), projU_eq_self_of_mem_U (h4Vec_mem_U hn)]
    unfold h4Vec
    simp only [pairDot_sub_left, pairDot_add_left, pairDot_pairBasis_left, dVec]
    norm_num
  have hh4_Ad : pairDot (h4Vec n hn) (A_op n 1 (by norm_num) gam (dVec n)) = 0 := by
    have h1 : pairDot (h4Vec n hn) (A_op n 1 (by norm_num) gam (wVec n)) =
        pairDot (h4Vec n hn) (A_op n 1 (by norm_num) gam (dVec n)) := by
      unfold A_op wVec
      rw [← projU_comm_evalRep (by omega), ← pairDot_projU_left (by omega),
        projU_eq_self_of_mem_U (h4Vec_mem_U hn)]
    rw [← h1, hc, pairDot_smul_right, hh4w, mul_zero]
  -- Step 3: Prove D_gam * <h4Vec, A_gam dVec> > 0 via contrast Gram identity + swap cancellation!
  set L := sortedParts gam
  set hsum := sortedParts_sum gam
  have hgram := pairDot_A_op_contrast (by norm_num : (1 : ℝ) * 1 = 1) gam (dVec n)
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    (by simp) (by simp) (by simp)
  change (D_factor gam : ℝ) * pairDot (h4Vec n hn) (A_op n 1 (by norm_num) gam (dVec n)) = _ at hgram
  rw [hh4_Ad, mul_zero] at hgram
  let F : Fin n → Fin n → ℝ := fun x y =>
    ∑ t : LabeledWord L hsum, pairExt 1 (dVec n) (t.1 x) (t.1 y)
  let Φ : LabeledWord L hsum → ℝ := fun s =>
    F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) +
    F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨2, by omega⟩) -
    F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨2, by omega⟩) -
    F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩)
  have hsum_zero : ∑ s : LabeledWord L hsum, Φ s = 0 := hgram.symm
  -- Apply adjacent-swap cancellation at (0, 1) and (2, 3)!
  have hcancel1 : ∑ s : LabeledWord L hsum, Φ s =
      ∑ s ∈ Finset.univ.filter (fun s : LabeledWord L hsum =>
        blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩)), Φ s := by
    refine sum_labeledWord_swap_cancel Finset.univ ⟨0, by omega⟩ ⟨1, by omega⟩ rfl Φ
      (fun _ _ _ => Finset.mem_univ _) ?_
    intro s _ _
    dsimp only [Φ, labeledWordSwapAdj]
    have hinv : (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ * s.1)⁻¹ =
        s.1⁻¹ * Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ := by
      rw [mul_inv_rev, perm_swap_inv]
    have h2 : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ = ⟨2, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have h3 : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨3, by omega⟩ = ⟨3, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    simp only [hinv, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h2, h3]
    ring
  set S1 := Finset.univ.filter (fun s : LabeledWord L hsum =>
    blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩))
  have hcancel2 : ∑ s ∈ S1, Φ s =
      ∑ s ∈ S1.filter (fun s : LabeledWord L hsum =>
        blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩)), Φ s := by
    refine sum_labeledWord_swap_cancel S1 ⟨2, by omega⟩ ⟨3, by omega⟩ rfl Φ ?_ ?_
    · intro s hs _
      have hs1 := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [labeledWordSwapAdj]
      have hinv : (Equiv.swap (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ * s.1)⁻¹ =
          s.1⁻¹ * Equiv.swap (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ := by
        rw [mul_inv_rev, perm_swap_inv]
      have h0 : Equiv.swap (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have h1 : Equiv.swap (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      simp only [hinv, Equiv.Perm.mul_apply, h0, h1]
      exact hs1
    · intro s _ _
      dsimp only [Φ, labeledWordSwapAdj]
      have hinv : (Equiv.swap (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ * s.1)⁻¹ =
          s.1⁻¹ * Equiv.swap (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ := by
        rw [mul_inv_rev, perm_swap_inv]
      have h0 : Equiv.swap (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have h1 : Equiv.swap (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      simp only [hinv, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h0, h1]
      ring
  set Ssurv := S1.filter (fun s : LabeledWord L hsum =>
    blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩))
  rw [hcancel1, hcancel2] at hsum_zero
  -- Every s ∈ Ssurv has Φ s ≥ 0 by real_interval_overlap_nonneg!
  have hterm_nn : ∀ s ∈ Ssurv, 0 ≤ Φ s := by
    intro s hs
    have h01_blk : blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    have h23_blk : blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) :=
      (Finset.mem_filter.mp hs).2
    have h01_lt : s.1⁻¹ ⟨0, by omega⟩ < s.1⁻¹ ⟨1, by omega⟩ := by
      by_contra hle; push Not at hle
      have hgt : s.1⁻¹ ⟨1, by omega⟩ < s.1⁻¹ ⟨0, by omega⟩ :=
        lt_of_le_of_ne hle (fun heq => by
          have := congrArg s.1 heq; simp [Fin.ext_iff] at this)
      have := s.2 _ _ h01_blk.symm hgt
      simp only [perm_apply_inv_self] at this
      exact not_lt_of_gt this (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have h23_lt : s.1⁻¹ ⟨2, by omega⟩ < s.1⁻¹ ⟨3, by omega⟩ := by
      by_contra hle; push Not at hle
      have hgt : s.1⁻¹ ⟨3, by omega⟩ < s.1⁻¹ ⟨2, by omega⟩ :=
        lt_of_le_of_ne hle (fun heq => by
          have := congrArg s.1 heq; simp [Fin.ext_iff] at this)
      have := s.2 _ _ h23_blk.symm hgt
      simp only [perm_apply_inv_self] at this
      exact not_lt_of_gt this (Fin.mk_lt_mk.mpr (Nat.lt_succ_self 2))
    simp only [Φ, F, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, pairExt_dVec]
    refine Finset.sum_nonneg fun t _ => ?_
    have hpq : ((t.1 (s.1⁻¹ ⟨0, by omega⟩)).val : ℝ) ≤ ((t.1 (s.1⁻¹ ⟨1, by omega⟩)).val : ℝ) := by
      exact_mod_cast (t.2 _ _ h01_blk h01_lt).le
    have hrt : ((t.1 (s.1⁻¹ ⟨2, by omega⟩)).val : ℝ) ≤ ((t.1 (s.1⁻¹ ⟨3, by omega⟩)).val : ℝ) := by
      exact_mod_cast (t.2 _ _ h23_blk h23_lt).le
    exact real_interval_overlap_nonneg hpq hrt
  -- Since ¬ IsHook gam, L has at least two parts ≥ 2: L[0] ≥ 2 and L[1] ≥ 2!
  have hlen2 : 2 ≤ L.length ∧ 2 ≤ L[0]?.getD 0 ∧ 2 ≤ L[1]?.getD 0 := by
    have hsorted : (L : Multiset ℕ) = gam.parts := sortedParts_coe gam
    have hpair : List.Pairwise (· ≥ ·) L := sortedParts_pairwise gam
    match hL : L with
    | [] =>
      have h0 : n = 0 := by rw [← hsum]; change L.sum = 0; rw [hL]; rfl
      omega
    | [x] =>
      exfalso; apply hng; unfold IsHook
      rw [← hsorted, hL]; change (Multiset.filter (1 < ·) {x}).card ≤ 1
      simp only [Multiset.filter_singleton]
      split_ifs <;> simp
    | x :: y :: rest =>
      have hpair' : List.Pairwise (· ≥ ·) (x :: y :: rest) := hL ▸ hpair
      have hxy : y ≤ x := (List.pairwise_cons.mp hpair').1 y (by simp)
      have hy2 : 2 ≤ y := by
        by_contra hylt; have hyle : y ≤ 1 := by omega
        have hpair2 := (List.pairwise_cons.mp hpair').2
        have hrest : ∀ z ∈ rest, z ≤ 1 := fun z hz => le_trans ((List.pairwise_cons.mp hpair2).1 z hz) hyle
        apply hng; unfold IsHook
        rw [← hsorted, hL]
        have hrest0 : Multiset.filter (1 < ·) (rest : Multiset ℕ) = 0 := by
          rw [Multiset.filter_eq_nil]; intro z hz; have := hrest z (Multiset.mem_coe.mp hz); omega
        change (Multiset.filter (1 < ·) (x ::ₘ y ::ₘ (rest : Multiset ℕ))).card ≤ 1
        have hny : ¬ (1 < y) := by omega
        simp only [Multiset.filter_cons, hrest0, hny, ite_false]
        split_ifs
        · exact le_of_eq (Multiset.card_singleton x)
        · exact Nat.zero_le 1
      simp only [List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
      omega
  have hLlen : 2 ≤ L.length := hlen2.1
  set a0 := L[0]'(by omega)
  set a1 := L[1]'(by omega)
  have ha0 : 2 ≤ a0 := by simpa [a0, List.getElem?_eq_getElem (by omega : 0 < L.length)] using hlen2.2.1
  have ha1 : 2 ≤ a1 := by simpa [a1, List.getElem?_eq_getElem (by omega : 1 < L.length)] using hlen2.2.2
  have ha01 : a0 + a1 ≤ n := by
    match hL : L with
    | [] => simp [hL] at hLlen
    | [_] => simp [hL] at hLlen
    | x :: y :: rest =>
      have hx : a0 = x := by simp [a0, hL]
      have hy : a1 = y := by simp [a1, hL]
      have hsum' : x + y + rest.sum = n := by
        have hLsum : L.sum = n := hsum
        rw [hL] at hLsum; simpa [add_assoc] using hLsum
      omega
  -- Explicit witness s₀: shifts [2..a0-1] up by 2, sends a0 ↦ 2, a0+1 ↦ 3, identity elsewhere!
  let f₀ : Fin n → Fin n := fun k =>
    if h1 : k.val < 2 then k
    else if h2 : k.val < a0 then ⟨k.val + 2, by omega⟩
    else if h3 : k.val = a0 then ⟨2, by omega⟩
    else if h4 : k.val = a0 + 1 then ⟨3, by omega⟩
    else k
  have hf₀_inj : Function.Injective f₀ := by
    intro x y h
    unfold f₀ at h
    split_ifs at h <;> exact Fin.ext (by have := Fin.mk.inj h; omega)
  let s₀Perm : Equiv.Perm (Fin n) := Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf₀_inj)
  have hblk_01 : ∀ k : Fin n,
      (k.val < a0 → (blockOf L hsum k).val = 0) ∧
      (a0 ≤ k.val → k.val < a0 + a1 → (blockOf L hsum k).val = 1) ∧
      (a0 + a1 ≤ k.val → 2 ≤ (blockOf L hsum k).val) :=
    fun k => blockOf_head_two L hsum hLlen k
  let s₀ : LabeledWord L hsum := ⟨s₀Perm, by
    intro x y hblk hxy
    have hblk' : (blockOf L hsum x).val = (blockOf L hsum y).val := congrArg Fin.val hblk
    change f₀ x < f₀ y
    show (f₀ x).val < (f₀ y).val
    by_cases hx0 : x.val < a0
    · have hy0 : y.val < a0 := by
        by_contra hy; push Not at hy
        have hbx := (hblk_01 x).1 hx0
        by_cases hy1 : y.val < a0 + a1
        · have hby := (hblk_01 y).2.1 hy hy1; omega
        · have hby := (hblk_01 y).2.2 (by omega); omega
      unfold f₀; split_ifs <;> simp <;> omega
    · by_cases hx1 : x.val < a0 + a1
      · have hy0 : a0 ≤ y.val := by omega
        have hy1 : y.val < a0 + a1 := by
          by_contra hy; push Not at hy
          have hbx := (hblk_01 x).2.1 (by omega) hx1
          have hby := (hblk_01 y).2.2 (by omega); omega
        unfold f₀; split_ifs <;> simp <;> omega
      · have hy2 : a0 + a1 ≤ y.val := by omega
        unfold f₀; split_ifs <;> simp <;> omega⟩
  have hs0_0 : s₀.1 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    change f₀ ⟨0, by omega⟩ = _; simp [f₀]
  have hs0_1 : s₀.1 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    change f₀ ⟨1, by omega⟩ = _; simp [f₀]
  have hs0_2 : s₀.1 ⟨a0, by omega⟩ = ⟨2, by omega⟩ := by
    change f₀ ⟨a0, by omega⟩ = _
    unfold f₀
    rw [dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega), dite_eq_left rfl]
  have hs0_3 : s₀.1 ⟨a0 + 1, by omega⟩ = ⟨3, by omega⟩ := by
    change f₀ ⟨a0 + 1, by omega⟩ = _
    unfold f₀
    rw [dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega), dite_eq_left rfl]
  have hs0_inv0 : s₀.1⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    conv_lhs => rw [← hs0_0]; exact perm_inv_apply_self _ _
  have hs0_inv1 : s₀.1⁻¹ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    conv_lhs => rw [← hs0_1]; exact perm_inv_apply_self _ _
  have hs0_inv2 : s₀.1⁻¹ ⟨2, by omega⟩ = ⟨a0, by omega⟩ := by
    conv_lhs => rw [← hs0_2]; exact perm_inv_apply_self _ _
  have hs0_inv3 : s₀.1⁻¹ ⟨3, by omega⟩ = ⟨a0 + 1, by omega⟩ := by
    conv_lhs => rw [← hs0_3]; exact perm_inv_apply_self _ _
  have hs0_mem : s₀ ∈ Ssurv := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hs0_inv0, hs0_inv1]; apply Fin.ext
      rw [(hblk_01 ⟨0, by omega⟩).1 (show 0 < a0 by omega),
        (hblk_01 ⟨1, by omega⟩).1 (show 1 < a0 by omega)]
    · rw [hs0_inv2, hs0_inv3]; apply Fin.ext
      rw [(hblk_01 ⟨a0, by omega⟩).2.1 (show a0 ≤ a0 by omega) (show a0 < a0 + a1 by omega),
        (hblk_01 ⟨a0 + 1, by omega⟩).2.1 (show a0 ≤ a0 + 1 by omega) (show a0 + 1 < a0 + a1 by omega)]
  -- Build t₀ = Equiv.swap 1 2 * s₀!
  have hne12 : blockOf L hsum (s₀.1⁻¹ ⟨1, by omega⟩) ≠ blockOf L hsum (s₀.1⁻¹ ⟨2, by omega⟩) := by
    rw [hs0_inv1, hs0_inv2]; intro heq
    have hv := congrArg Fin.val heq
    rw [(hblk_01 ⟨1, by omega⟩).1 (show 1 < a0 by omega),
      (hblk_01 ⟨a0, by omega⟩).2.1 (show a0 ≤ a0 by omega) (show a0 < a0 + a1 by omega)] at hv
    omega
  let t₀ : LabeledWord L hsum := labeledWordSwapAdj s₀ ⟨1, by omega⟩ ⟨2, by omega⟩ rfl hne12
  have hΦ_pos : 0 < Φ s₀ := by
    simp only [Φ, F, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, pairExt_dVec]
    refine Finset.sum_pos' ?_ ⟨t₀, Finset.mem_univ _, ?_⟩
    · intro t _
      have h01_blk : blockOf L hsum (s₀.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s₀.1⁻¹ ⟨1, by omega⟩) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hs0_mem).1).2
      have h23_blk : blockOf L hsum (s₀.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s₀.1⁻¹ ⟨3, by omega⟩) :=
        (Finset.mem_filter.mp hs0_mem).2
      have hpq : ((t.1 (s₀.1⁻¹ ⟨0, by omega⟩)).val : ℝ) ≤ ((t.1 (s₀.1⁻¹ ⟨1, by omega⟩)).val : ℝ) := by
        exact_mod_cast (t.2 _ _ h01_blk (by rw [hs0_inv0, hs0_inv1]; simp)).le
      have hrt : ((t.1 (s₀.1⁻¹ ⟨2, by omega⟩)).val : ℝ) ≤ ((t.1 (s₀.1⁻¹ ⟨3, by omega⟩)).val : ℝ) := by
        exact_mod_cast (t.2 _ _ h23_blk (by rw [hs0_inv2, hs0_inv3]; simp)).le
      exact real_interval_overlap_nonneg hpq hrt
    · have ht0 : t₀.1 (s₀.1⁻¹ ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
        change Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ (s₀.1 (s₀.1⁻¹ ⟨0, by omega⟩)) = _
        rw [perm_apply_inv_self]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have ht1 : t₀.1 (s₀.1⁻¹ ⟨1, by omega⟩) = ⟨2, by omega⟩ := by
        change Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ (s₀.1 (s₀.1⁻¹ ⟨1, by omega⟩)) = _
        rw [perm_apply_inv_self, Equiv.swap_apply_left]
      have ht2 : t₀.1 (s₀.1⁻¹ ⟨2, by omega⟩) = ⟨1, by omega⟩ := by
        change Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ (s₀.1 (s₀.1⁻¹ ⟨2, by omega⟩)) = _
        rw [perm_apply_inv_self, Equiv.swap_apply_right]
      have ht3 : t₀.1 (s₀.1⁻¹ ⟨3, by omega⟩) = ⟨3, by omega⟩ := by
        change Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ (s₀.1 (s₀.1⁻¹ ⟨3, by omega⟩)) = _
        rw [perm_apply_inv_self]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      rw [ht0, ht1, ht2, ht3]
      norm_num
  have hsum_pos : 0 < ∑ s ∈ Ssurv, Φ s :=
    Finset.sum_pos' hterm_nn ⟨s₀, hs0_mem, hΦ_pos⟩
  linarith

/-! ### Section 2.3: The Size-Two Hook vs Mixed Partitions on `W_n` (`V^-`) -/

/-- The alternating 4-edge contrast `h_- = e_{04} + e_{13} - e_{03} - e_{14} ∈ W_n` (`n ≥ 5`). -/
def hMinusVec (n : ℕ) (hn : 5 ≤ n) : PairVec n :=
  pairBasis ⟨(⟨0, by omega⟩, ⟨4, by omega⟩), by simp⟩ +
  pairBasis ⟨(⟨1, by omega⟩, ⟨3, by omega⟩), by simp⟩ -
  pairBasis ⟨(⟨0, by omega⟩, ⟨3, by omega⟩), by simp⟩ -
  pairBasis ⟨(⟨1, by omega⟩, ⟨4, by omega⟩), by simp⟩

lemma hMinusVec_mem_W {n : ℕ} (hn : 5 ≤ n) : isInW (hMinusVec n hn) := by
  intro i
  have hvs_basis : ∀ (p : PairIdx n) (k : Fin n),
      vertexSum (-1) (pairBasis p) k = (if k = p.1.1 then 1 else 0) - (if k = p.1.2 then 1 else 0) := by
    intro p k
    unfold vertexSum
    have h1 : ∀ j : Fin n, pairExt (-1) (pairBasis p) k j =
        (if k = p.1.1 ∧ j = p.1.2 then 1 else 0) - (if k = p.1.2 ∧ j = p.1.1 then 1 else 0) := by
      intro j
      rcases lt_trichotomy k j with hlt | rfl | hgt
      · rw [pairExt_lt (-1) _ hlt]; unfold pairBasis
        have hne : ¬ (k = p.1.2 ∧ j = p.1.1) := by rintro ⟨rfl, rfl⟩; exact not_lt_of_gt p.2 hlt
        simp only [Subtype.ext_iff, Prod.ext_iff, hne, ite_false, sub_zero]
      · rw [pairExt_self]
        have hne1 : ¬ (k = p.1.1 ∧ k = p.1.2) := by rintro ⟨h1, h2⟩; exact (ne_of_lt p.2) (h1.symm.trans h2)
        have hne2 : ¬ (k = p.1.2 ∧ k = p.1.1) := by rintro ⟨h1, h2⟩; exact (ne_of_lt p.2) (h2.symm.trans h1)
        simp [hne1, hne2]
      · rw [pairExt_gt (-1) _ hgt]; unfold pairBasis
        have hne : ¬ (k = p.1.1 ∧ j = p.1.2) := by rintro ⟨rfl, rfl⟩; exact not_lt_of_gt p.2 hgt
        simp only [Subtype.ext_iff, Prod.ext_iff, hne, ite_false, zero_sub, neg_mul, one_mul, and_comm]
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    · by_cases hk1 : k = p.1.1
      · subst hk1; simp only [ite_true, true_and]
        rw [Finset.sum_eq_single p.1.2]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hk1]
    · by_cases hk2 : k = p.1.2
      · subst hk2; simp only [ite_true, true_and]
        rw [Finset.sum_eq_single p.1.1]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hk2]
  have hsub : ∀ f g : PairVec n, vertexSum (-1) (f - g) i = vertexSum (-1) f i - vertexSum (-1) g i := by
    intro f g; have h1 := vertexSum_add (-1) (f - g) g i; rw [sub_add_cancel] at h1; linarith
  unfold hMinusVec
  rw [hsub, hsub, vertexSum_add, hvs_basis, hvs_basis, hvs_basis, hvs_basis]
  ring

/-- Helper: exact evaluation of `S(p, q+1) - S(p, q)` for `fVec` on distinct blocks `A ≠ B`. -/
lemma F_fVec_diff_q {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B)
    (p q : ℕ) (hp : p < L[A.val]) (hq : q + 1 < L[B.val]) :
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 x) (t.1 y)
    (F (blockElem L hsum A p hp) (blockElem L hsum B (q + 1) hq) -
     F (blockElem L hsum A p hp) (blockElem L hsum B q (by omega))) *
      (Nat.choose (L[A.val] + L[B.val]) L[A.val] : ℝ) =
      2 * (Fintype.card (LabeledWord L hsum) : ℝ) *
        (Nat.choose (p + q + 1) p : ℝ) *
        (Nat.choose (L[A.val] + L[B.val] - p - q - 2) (L[A.val] - p - 1) : ℝ) := by
  intro F
  -- First express F(x, y) = 2 * #{t | t x < t y} - |LW| for distinct x ≠ y!
  have hF_eq : ∀ (x y : Fin n), x ≠ y →
      F x y = 2 * (((Finset.univ : Finset (LabeledWord L hsum)).filter (fun t => t.1 x < t.1 y)).card : ℝ) -
        (Fintype.card (LabeledWord L hsum) : ℝ) := by
    intro x y hxy
    unfold F
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t : LabeledWord L hsum => t.1 x < t.1 y)]
    have hpos : ∑ t ∈ Finset.univ.filter (fun t : LabeledWord L hsum => t.1 x < t.1 y),
        pairExt (-1) (fVec n) (t.1 x) (t.1 y) =
        (((Finset.univ : Finset (LabeledWord L hsum)).filter (fun t => t.1 x < t.1 y)).card : ℝ) := by
      have hc : ∀ t ∈ Finset.univ.filter (fun t : LabeledWord L hsum => t.1 x < t.1 y),
          pairExt (-1) (fVec n) (t.1 x) (t.1 y) = 1 := fun t ht => by
        rw [pairExt_lt (-1) (fVec n) (Finset.mem_filter.mp ht).2]; rfl
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hneg : ∑ t ∈ Finset.univ.filter (fun t : LabeledWord L hsum => ¬ t.1 x < t.1 y),
        pairExt (-1) (fVec n) (t.1 x) (t.1 y) =
        -(((Finset.univ : Finset (LabeledWord L hsum)).filter (fun t => ¬ t.1 x < t.1 y)).card : ℝ) := by
      have hc : ∀ t ∈ Finset.univ.filter (fun t : LabeledWord L hsum => ¬ t.1 x < t.1 y),
          pairExt (-1) (fVec n) (t.1 x) (t.1 y) = -1 := fun t ht => by
        have hnot := (Finset.mem_filter.mp ht).2
        have hgt : t.1 y < t.1 x := lt_of_le_of_ne (not_lt.mp hnot) (fun h => hxy (t.1.injective h.symm))
        rw [pairExt_gt (-1) (fVec n) hgt]; simp [fVec]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (LabeledWord L hsum)))
      (p := fun t : LabeledWord L hsum => t.1 x < t.1 y)
    rw [Finset.card_univ] at htot
    have htotR : (((Finset.univ : Finset (LabeledWord L hsum)).filter (fun t => t.1 x < t.1 y)).card : ℝ) +
        (((Finset.univ : Finset (LabeledWord L hsum)).filter (fun t => ¬ t.1 x < t.1 y)).card : ℝ) =
        (Fintype.card (LabeledWord L hsum) : ℝ) := by exact_mod_cast htot
    rw [hpos, hneg]; linarith
  have hne1 : blockElem L hsum A p hp ≠ blockElem L hsum B (q + 1) hq := fun h =>
    hAB ((blockOf_blockElem L hsum A p hp).symm.trans (h ▸ blockOf_blockElem L hsum B (q + 1) hq))
  have hne0 : blockElem L hsum A p hp ≠ blockElem L hsum B q (by omega) := fun h =>
    hAB ((blockOf_blockElem L hsum A p hp).symm.trans (h ▸ blockOf_blockElem L hsum B q (by omega)))
  rw [hF_eq _ _ hne1, hF_eq _ _ hne0]
  have h1 := card_labeledWord_lt_mul_choose (hsum := hsum) A B hAB p (q + 1) hp hq
  have h0 := card_labeledWord_lt_mul_choose (hsum := hsum) A B hAB p q hp (by omega)
  have hdiff := shuf_diff_q_card (a := L[A.val]) (b := L[B.val]) p q hp hq
  set N1 := ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun t => t.1 (blockElem L hsum A p hp) < t.1 (blockElem L hsum B (q + 1) hq))).card
  set N0 := ((Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun t => t.1 (blockElem L hsum A p hp) < t.1 (blockElem L hsum B q (by omega)))).card
  set C1 := ((Finset.univ : Finset { S : Finset (Fin (L[A.val] + L[B.val])) // S.card = L[A.val] }).filter
      (fun S => (Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩) <
        (Finset.orderEmbOfFin S.1ᶜ (show S.1ᶜ.card = L[B.val] by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) ⟨q + 1, hq⟩))).card
  set C0 := ((Finset.univ : Finset { S : Finset (Fin (L[A.val] + L[B.val])) // S.card = L[A.val] }).filter
      (fun S => (Finset.orderEmbOfFin S.1 S.2 ⟨p, hp⟩) <
        (Finset.orderEmbOfFin S.1ᶜ (show S.1ᶜ.card = L[B.val] by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega) ⟨q, by omega⟩))).card
  have hle_shuf : C0 ≤ C1 := by
    refine Finset.card_le_card fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact lt_trans hS
      ((Finset.orderEmbOfFin S.1ᶜ (show S.1ᶜ.card = L[B.val] by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega)).strictMono
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self q)))
  have h1R : (N1 : ℝ) * (Nat.choose (L[A.val] + L[B.val]) L[A.val] : ℝ) =
      (Fintype.card (LabeledWord L hsum) : ℝ) * (C1 : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) h1
    simpa only [Nat.cast_mul] using this
  have h0R : (N0 : ℝ) * (Nat.choose (L[A.val] + L[B.val]) L[A.val] : ℝ) =
      (Fintype.card (LabeledWord L hsum) : ℝ) * (C0 : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) h0
    simpa only [Nat.cast_mul] using this
  have hdiffR : (C1 : ℝ) - (C0 : ℝ) =
      (Nat.choose (p + q + 1) p : ℝ) * (Nat.choose (L[A.val] + L[B.val] - p - q - 2) (L[A.val] - p - 1) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hdiff
    rw [Nat.cast_sub hle_shuf, Nat.cast_mul] at this
    exact this
  calc (2 * (N1 : ℝ) - (Fintype.card (LabeledWord L hsum) : ℝ) -
        (2 * (N0 : ℝ) - (Fintype.card (LabeledWord L hsum) : ℝ))) *
          (Nat.choose (L[A.val] + L[B.val]) L[A.val] : ℝ)
      = 2 * ((N1 : ℝ) * (Nat.choose (L[A.val] + L[B.val]) L[A.val] : ℝ) -
          (N0 : ℝ) * (Nat.choose (L[A.val] + L[B.val]) L[A.val] : ℝ)) := by ring
    _ = 2 * (Fintype.card (LabeledWord L hsum) : ℝ) * ((C1 : ℝ) - (C0 : ℝ)) := by rw [h1R, h0R]; ring
    _ = 2 * (Fintype.card (LabeledWord L hsum) : ℝ) *
        (Nat.choose (p + q + 1) p : ℝ) *
        (Nat.choose (L[A.val] + L[B.val] - p - q - 2) (L[A.val] - p - 1) : ℝ) := by rw [hdiffR]; ring

lemma labeledWord_prefix_32_fix {n : ℕ} (hn : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (ha3 : 3 ≤ L[A.val]) (hb : 2 ≤ L[B.val])
    (s : LabeledWord L hsum)
    (h0 : blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A)
    (h1 : blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A)
    (h2 : blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = A)
    (h3 : blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B)
    (h4 : blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B) :
    s.1 (blockElem L hsum A 0 (by omega)) = ⟨0, by omega⟩ ∧
    s.1 (blockElem L hsum A 1 (by omega)) = ⟨1, by omega⟩ ∧
    s.1 (blockElem L hsum A 2 (by omega)) = ⟨2, by omega⟩ ∧
    s.1 (blockElem L hsum B 0 (by omega)) = ⟨3, by omega⟩ ∧
    s.1 (blockElem L hsum B 1 (by omega)) = ⟨4, by omega⟩ := by
  have hlt_inv : ∀ (u v : Fin n), blockOf L hsum (s.1⁻¹ u) = blockOf L hsum (s.1⁻¹ v) → u < v →
      s.1⁻¹ u < s.1⁻¹ v := by
    intro u v hbuv huv
    by_contra hle; push Not at hle
    have hgt : s.1⁻¹ v < s.1⁻¹ u := lt_of_le_of_ne hle (fun h => (ne_of_lt huv) (s.1⁻¹.injective h.symm))
    have := s.2 _ _ hbuv.symm hgt
    simp only [perm_apply_inv_self] at this
    exact not_lt_of_gt this huv
  have h01 : s.1⁻¹ ⟨0, by omega⟩ < s.1⁻¹ ⟨1, by omega⟩ := hlt_inv _ _ (h0.trans h1.symm) (by simp)
  have h12 : s.1⁻¹ ⟨1, by omega⟩ < s.1⁻¹ ⟨2, by omega⟩ := hlt_inv _ _ (h1.trans h2.symm) (by simp)
  have h34 : s.1⁻¹ ⟨3, by omega⟩ < s.1⁻¹ ⟨4, by omega⟩ := hlt_inv _ _ (h3.trans h4.symm) (by simp)
  have hA_other : ∀ x ∈ refBlock L hsum A, x ≠ s.1⁻¹ ⟨0, by omega⟩ → x ≠ s.1⁻¹ ⟨1, by omega⟩ →
      x ≠ s.1⁻¹ ⟨2, by omega⟩ → s.1⁻¹ ⟨2, by omega⟩ < x := by
    intro x hx hne0 hne1 hne2
    have hsx0 : (s.1 x).val ≠ 0 := Fin.val_ne_of_ne (fun (h : s.1 x = ⟨0, by omega⟩) => hne0 (by rw [← h, perm_inv_apply_self]))
    have hsx1 : (s.1 x).val ≠ 1 := Fin.val_ne_of_ne (fun (h : s.1 x = ⟨1, by omega⟩) => hne1 (by rw [← h, perm_inv_apply_self]))
    have hsx2 : (s.1 x).val ≠ 2 := Fin.val_ne_of_ne (fun (h : s.1 x = ⟨2, by omega⟩) => hne2 (by rw [← h, perm_inv_apply_self]))
    have hsxgt : (⟨2, by omega⟩ : Fin n) < s.1 x := by show 2 < (s.1 x).val; omega
    have hbx : blockOf L hsum x = A := by simpa [refBlock] using hx
    have := hlt_inv ⟨2, by omega⟩ (s.1 x) (by rw [h2, perm_inv_apply_self, hbx]) hsxgt
    simpa only [perm_inv_apply_self] using this
  have hB_other : ∀ x ∈ refBlock L hsum B, x ≠ s.1⁻¹ ⟨3, by omega⟩ → x ≠ s.1⁻¹ ⟨4, by omega⟩ →
      s.1⁻¹ ⟨4, by omega⟩ < x := by
    intro x hx hne3 hne4
    have hbx : blockOf L hsum x = B := by simpa [refBlock] using hx
    have hsx0 : (s.1 x).val ≠ 0 := Fin.val_ne_of_ne (fun (h : s.1 x = ⟨0, by omega⟩) => hAB (h0.symm.trans (by rw [← h, perm_inv_apply_self, hbx])))
    have hsx1 : (s.1 x).val ≠ 1 := Fin.val_ne_of_ne (fun (h : s.1 x = ⟨1, by omega⟩) => hAB (h1.symm.trans (by rw [← h, perm_inv_apply_self, hbx])))
    have hsx2 : (s.1 x).val ≠ 2 := Fin.val_ne_of_ne (fun (h : s.1 x = ⟨2, by omega⟩) => hAB (h2.symm.trans (by rw [← h, perm_inv_apply_self, hbx])))
    have hsx3 : (s.1 x).val ≠ 3 := Fin.val_ne_of_ne (fun (h : s.1 x = ⟨3, by omega⟩) => hne3 (by rw [← h, perm_inv_apply_self]))
    have hsx4 : (s.1 x).val ≠ 4 := Fin.val_ne_of_ne (fun (h : s.1 x = ⟨4, by omega⟩) => hne4 (by rw [← h, perm_inv_apply_self]))
    have hsxgt : (⟨4, by omega⟩ : Fin n) < s.1 x := by show 4 < (s.1 x).val; omega
    have := hlt_inv ⟨4, by omega⟩ (s.1 x) (by rw [h4, perm_inv_apply_self, hbx]) hsxgt
    simpa only [perm_inv_apply_self] using this
  let eA := Finset.orderIsoOfFin (refBlock L hsum A) (card_refBlock L hsum A)
  have hm0 : s.1⁻¹ ⟨0, by omega⟩ ∈ refBlock L hsum A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
  have hm1 : s.1⁻¹ ⟨1, by omega⟩ ∈ refBlock L hsum A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hm2 : s.1⁻¹ ⟨2, by omega⟩ ∈ refBlock L hsum A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  let r0 := eA.symm ⟨s.1⁻¹ ⟨0, by omega⟩, hm0⟩
  let r1 := eA.symm ⟨s.1⁻¹ ⟨1, by omega⟩, hm1⟩
  let r2 := eA.symm ⟨s.1⁻¹ ⟨2, by omega⟩, hm2⟩
  have hr01 : r0 < r1 := eA.symm.strictMono h01
  have hr12 : r1 < r2 := eA.symm.strictMono h12
  have hr2_le : r2.val ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hmem : ∀ k : Fin L[A.val], k < r2 → k = r0 ∨ k = r1 := by
      intro k hk
      by_contra hnot; push Not at hnot
      have hx_lt : (eA k).1 < s.1⁻¹ ⟨2, by omega⟩ := by
        have h : (eA k).1 < (eA r2).1 := eA.strictMono hk
        simpa [r2] using h
      have hx_gt := hA_other (eA k).1 (eA k).2
        (fun heq => hnot.1 (eA.injective (Subtype.ext (heq.trans (congrArg Subtype.val (eA.apply_symm_apply ⟨s.1⁻¹ ⟨0, by omega⟩, hm0⟩)).symm))))
        (fun heq => hnot.2 (eA.injective (Subtype.ext (heq.trans (congrArg Subtype.val (eA.apply_symm_apply ⟨s.1⁻¹ ⟨1, by omega⟩, hm1⟩)).symm))))
        (ne_of_lt hx_lt)
      exact not_lt_of_gt hx_lt hx_gt
    rcases hmem ⟨0, by omega⟩ (by show 0 < r2.val; omega) with h0e | h0e <;>
    rcases hmem ⟨1, by omega⟩ (by show 1 < r2.val; omega) with h1e | h1e <;>
    rcases hmem ⟨2, by omega⟩ (by show 2 < r2.val; omega) with h2e | h2e
    all_goals (have := congrArg Fin.val h0e; have := congrArg Fin.val h1e; have := congrArg Fin.val h2e; dsimp only at *; omega)
  have hr0_val : r0 = ⟨0, by omega⟩ := Fin.ext (by show r0.val = 0; have : r0.val < r1.val := hr01; have : r1.val < r2.val := hr12; omega)
  have hr1_val : r1 = ⟨1, by omega⟩ := Fin.ext (by show r1.val = 1; have : r0.val < r1.val := hr01; have : r1.val < r2.val := hr12; omega)
  have hr2_val : r2 = ⟨2, by omega⟩ := Fin.ext (by show r2.val = 2; have : r0.val < r1.val := hr01; have : r1.val < r2.val := hr12; omega)
  have ha0_eq : blockElem L hsum A 0 (by omega) = s.1⁻¹ ⟨0, by omega⟩ := by
    have := congrArg (fun k => (eA k).1) hr0_val; simpa [blockElem, r0, eA] using this.symm
  have ha1_eq : blockElem L hsum A 1 (by omega) = s.1⁻¹ ⟨1, by omega⟩ := by
    have := congrArg (fun k => (eA k).1) hr1_val; simpa [blockElem, r1, eA] using this.symm
  have ha2_eq : blockElem L hsum A 2 (by omega) = s.1⁻¹ ⟨2, by omega⟩ := by
    have := congrArg (fun k => (eA k).1) hr2_val; simpa [blockElem, r2, eA] using this.symm
  let eB := Finset.orderIsoOfFin (refBlock L hsum B) (card_refBlock L hsum B)
  have hm3 : s.1⁻¹ ⟨3, by omega⟩ ∈ refBlock L hsum B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
  have hm4 : s.1⁻¹ ⟨4, by omega⟩ ∈ refBlock L hsum B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
  let q0 := eB.symm ⟨s.1⁻¹ ⟨3, by omega⟩, hm3⟩
  let q1 := eB.symm ⟨s.1⁻¹ ⟨4, by omega⟩, hm4⟩
  have hq01 : q0 < q1 := eB.symm.strictMono h34
  have hq1_le : q1.val ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hmem : ∀ k : Fin L[B.val], k < q1 → k = q0 := by
      intro k hk
      by_contra hnot
      have hx_lt : (eB k).1 < s.1⁻¹ ⟨4, by omega⟩ := by
        have h : (eB k).1 < (eB q1).1 := eB.strictMono hk
        simpa [q1] using h
      have hx_gt := hB_other (eB k).1 (eB k).2
        (fun heq => hnot (eB.injective (Subtype.ext (heq.trans (congrArg Subtype.val (eB.apply_symm_apply ⟨s.1⁻¹ ⟨3, by omega⟩, hm3⟩)).symm))))
        (ne_of_lt hx_lt)
      exact not_lt_of_gt hx_lt hx_gt
    have e0 := congrArg Fin.val (hmem ⟨0, by omega⟩ (by show 0 < q1.val; omega))
    have e1 := congrArg Fin.val (hmem ⟨1, by omega⟩ (by show 1 < q1.val; omega))
    dsimp only at e0 e1; omega
  have hq0_val : q0 = ⟨0, by omega⟩ := Fin.ext (by show q0.val = 0; have : q0.val < q1.val := hq01; omega)
  have hq1_val : q1 = ⟨1, by omega⟩ := Fin.ext (by show q1.val = 1; have : q0.val < q1.val := hq01; omega)
  have hb0_eq : blockElem L hsum B 0 (by omega) = s.1⁻¹ ⟨3, by omega⟩ := by
    have := congrArg (fun k => (eB k).1) hq0_val; simpa [blockElem, q0, eB] using this.symm
  have hb1_eq : blockElem L hsum B 1 (by omega) = s.1⁻¹ ⟨4, by omega⟩ := by
    have := congrArg (fun k => (eB k).1) hq1_val; simpa [blockElem, q1, eB] using this.symm
  rw [ha0_eq, ha1_eq, ha2_eq, hb0_eq, hb1_eq]
  simp only [perm_apply_inv_self, and_self]

lemma exists_prefix32_embed {n : ℕ} (_hn : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (ha3 : 3 ≤ L[A.val]) (hb : 2 ≤ L[B.val])
    (L' : List ℕ) (hL'len : L'.length = L.length)
    (hL'get : ∀ D : Fin L.length, L'[D.val]'(by omega) =
      if D = A then L[A.val] - 3 else if D = B then L[B.val] - 2 else L[D.val])
    (hsum' : L'.sum = n - 5) :
    let prefixSet : Finset (Fin n) :=
      {blockElem L hsum A 0 (by omega), blockElem L hsum A 1 (by omega), blockElem L hsum A 2 (by omega),
       blockElem L hsum B 0 (by omega), blockElem L hsum B 1 (by omega)}
    ∃ embedX : Fin (n - 5) → Fin n,
      (∀ i : Fin (n - 5), blockOf L hsum (embedX i) = ⟨(blockOf L' hsum' i).val, by omega⟩) ∧
      Function.Injective embedX ∧
      (∀ i : Fin (n - 5), embedX i ∉ prefixSet) ∧
      (∀ x : Fin n, x ∉ prefixSet → ∃ i : Fin (n - 5), embedX i = x) ∧
      (∀ i j : Fin (n - 5), blockOf L' hsum' i = blockOf L' hsum' j → (embedX i < embedX j ↔ i < j)) := by
  intro prefixSet
  let a0 := blockElem L hsum A 0 (by omega)
  let a1 := blockElem L hsum A 1 (by omega)
  let a2 := blockElem L hsum A 2 (by omega)
  let b0 := blockElem L hsum B 0 (by omega)
  let b1 := blockElem L hsum B 1 (by omega)
  have ha01 : a0 ≠ a1 := ne_of_lt (blockElem_strictMono _ _ _ _ _ (by omega))
  have ha02 : a0 ≠ a2 := ne_of_lt (blockElem_strictMono _ _ _ _ _ (by omega))
  have ha12 : a1 ≠ a2 := ne_of_lt (blockElem_strictMono _ _ _ _ _ (by omega))
  have hb01 : b0 ≠ b1 := ne_of_lt (blockElem_strictMono _ _ _ _ _ (by omega))
  have hrem_card : ∀ D : Fin L.length, ((refBlock L hsum D) \ prefixSet).card = L'[D.val]'(by omega) := by
    intro D; rw [hL'get D]
    by_cases hDA : D = A
    · rw [hDA, ite_eq_left rfl]
      have hsub : {a0, a1, a2} ⊆ refBlock L hsum A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact blockElem_mem_refBlock _ _ _ _ _
      have hEq : refBlock L hsum A \ prefixSet = refBlock L hsum A \ {a0, a1, a2} := by
        ext x; simp only [Finset.mem_sdiff, prefixSet, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hnot⟩; exact ⟨hx, by tauto⟩
        · rintro ⟨hx, hnot⟩; refine ⟨hx, ?_⟩
          rintro (rfl | rfl | rfl | rfl | rfl)
          · exact hnot (Or.inl rfl)
          · exact hnot (Or.inr (Or.inl rfl))
          · exact hnot (Or.inr (Or.inr rfl))
          · exact hAB ((by simpa [refBlock] using hx : blockOf L hsum b0 = A).symm.trans
              (blockOf_blockElem L hsum B 0 (by omega)))
          · exact hAB ((by simpa [refBlock] using hx : blockOf L hsum b1 = A).symm.trans
              (blockOf_blockElem L hsum B 1 (by omega)))
      rw [hEq, Finset.card_sdiff_of_subset hsub, card_refBlock,
        Finset.card_insert_of_notMem (by simp [ha01, ha02]),
        Finset.card_insert_of_notMem (by simp [ha12]), Finset.card_singleton]
    · rw [ite_eq_right hDA]
      by_cases hDB : D = B
      · rw [hDB, ite_eq_left rfl]
        have hsub : {b0, b1} ⊆ refBlock L hsum B := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact blockElem_mem_refBlock _ _ _ _ _
        have hEq : refBlock L hsum B \ prefixSet = refBlock L hsum B \ {b0, b1} := by
          ext x; simp only [Finset.mem_sdiff, prefixSet, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hnot⟩; exact ⟨hx, by tauto⟩
          · rintro ⟨hx, hnot⟩; refine ⟨hx, ?_⟩
            rintro (rfl | rfl | rfl | rfl | rfl)
            · exact hAB ((blockOf_blockElem L hsum A 0 (by omega)).symm.trans (by simpa [refBlock] using hx))
            · exact hAB ((blockOf_blockElem L hsum A 1 (by omega)).symm.trans (by simpa [refBlock] using hx))
            · exact hAB ((blockOf_blockElem L hsum A 2 (by omega)).symm.trans (by simpa [refBlock] using hx))
            · exact hnot (Or.inl rfl)
            · exact hnot (Or.inr rfl)
        rw [hEq, Finset.card_sdiff_of_subset hsub, card_refBlock,
          Finset.card_insert_of_notMem (by simp [hb01]), Finset.card_singleton]
      · rw [ite_eq_right hDB]
        have hEq : refBlock L hsum D \ prefixSet = refBlock L hsum D := by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro x hxD hxP
          have hxblk : blockOf L hsum x = D := by simpa [refBlock] using hxD
          simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton] at hxP
          rcases hxP with rfl | rfl | rfl | rfl | rfl
          · exact hDA (hxblk.symm.trans (blockOf_blockElem _ _ _ _ _))
          · exact hDA (hxblk.symm.trans (blockOf_blockElem _ _ _ _ _))
          · exact hDA (hxblk.symm.trans (blockOf_blockElem _ _ _ _ _))
          · exact hDB (hxblk.symm.trans (blockOf_blockElem _ _ _ _ _))
          · exact hDB (hxblk.symm.trans (blockOf_blockElem _ _ _ _ _))
        rw [hEq, card_refBlock]
  let isoD : ∀ D : Fin L'.length,
      refBlock L' hsum' D ≃o ((refBlock L hsum ⟨D.val, by omega⟩ \ prefixSet) : Finset _) := fun D =>
    (Finset.orderIsoOfFin (refBlock L' hsum' D) (card_refBlock L' hsum' D)).symm.trans
      (Finset.orderIsoOfFin (refBlock L hsum ⟨D.val, by omega⟩ \ prefixSet)
        (hrem_card ⟨D.val, by omega⟩))
  have hiso_congr : ∀ {D₁ D₂ : Fin L'.length} (_ : D₁ = D₂) (x : Fin (n - 5))
      (hx1 : x ∈ refBlock L' hsum' D₁) (hx2 : x ∈ refBlock L' hsum' D₂),
      (isoD D₁ ⟨x, hx1⟩).1 = (isoD D₂ ⟨x, hx2⟩).1 := by
    rintro D _ rfl x hx1 hx2; rfl
  let embedX : Fin (n - 5) → Fin n := fun i =>
    (isoD (blockOf L' hsum' i) ⟨i, by simp [refBlock]⟩).1
  have hblk_embed : ∀ i : Fin (n - 5),
      blockOf L hsum (embedX i) = ⟨(blockOf L' hsum' i).val, by omega⟩ := fun i => by
    simpa [embedX, refBlock] using (Finset.mem_sdiff.mp (isoD (blockOf L' hsum' i) ⟨i, by simp [refBlock]⟩).2).1
  refine ⟨embedX, hblk_embed, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hblk : blockOf L' hsum' i = blockOf L' hsum' j :=
      Fin.ext (Fin.mk.inj ((hblk_embed i).symm.trans (hij ▸ hblk_embed j)))
    have h1 : (isoD (blockOf L' hsum' i) ⟨i, by simp [refBlock]⟩).1 =
        (isoD (blockOf L' hsum' i) ⟨j, by simp [refBlock, hblk]⟩).1 :=
      hij.trans (hiso_congr hblk.symm j _ _)
    exact congrArg Subtype.val ((isoD (blockOf L' hsum' i)).injective (Subtype.ext h1))
  · exact fun i => (Finset.mem_sdiff.mp (isoD (blockOf L' hsum' i) ⟨i, by simp [refBlock]⟩).2).2
  · intro x hx
    let D' : Fin L'.length := ⟨(blockOf L hsum x).val, by omega⟩
    have hxD : x ∈ refBlock L hsum ⟨D'.val, by omega⟩ \ prefixSet :=
      Finset.mem_sdiff.mpr ⟨by simp [refBlock, D'], hx⟩
    let y := (isoD D').symm ⟨x, hxD⟩
    refine ⟨y.1, ?_⟩
    have hby : blockOf L' hsum' y.1 = D' := by simpa [refBlock] using y.2
    exact (hiso_congr hby y.1 _ y.2).trans (congrArg Subtype.val ((isoD D').apply_symm_apply ⟨x, hxD⟩))
  · intro i j hblk
    change (isoD (blockOf L' hsum' i) ⟨i, by simp [refBlock]⟩).1 <
      (isoD (blockOf L' hsum' j) ⟨j, by simp [refBlock]⟩).1 ↔ i < j
    rw [hiso_congr hblk.symm j (by simp [refBlock]) (by simp [refBlock, hblk])]
    exact (isoD (blockOf L' hsum' i)).lt_iff_lt

lemma prefix32_not_lt_of_not_mem {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (ha3 : 3 ≤ L[A.val]) (hb : 2 ≤ L[B.val])
    {x y : Fin n}
    (hx : x ∉ ({blockElem L hsum A 0 (by omega), blockElem L hsum A 1 (by omega),
      blockElem L hsum A 2 (by omega), blockElem L hsum B 0 (by omega),
      blockElem L hsum B 1 (by omega)} : Finset (Fin n)))
    (hy : y ∈ ({blockElem L hsum A 0 (by omega), blockElem L hsum A 1 (by omega),
      blockElem L hsum A 2 (by omega), blockElem L hsum B 0 (by omega),
      blockElem L hsum B 1 (by omega)} : Finset (Fin n)))
    (hblk : blockOf L hsum x = blockOf L hsum y) (hxy : x < y) : False := by
  let a0 := blockElem L hsum A 0 (by omega)
  let a1 := blockElem L hsum A 1 (by omega)
  let a2 := blockElem L hsum A 2 (by omega)
  let b0 := blockElem L hsum B 0 (by omega)
  let b1 := blockElem L hsum B 1 (by omega)
  have hrank : ∀ (D : Fin L.length) (r : ℕ) (hr : r < L[D.val]),
      ((Finset.orderIsoOfFin (refBlock L hsum D) (card_refBlock L hsum D)).symm
        ⟨blockElem L hsum D r hr, blockElem_mem_refBlock L hsum D r hr⟩).val = r := by
    intro D r hr
    have h : (Finset.orderIsoOfFin (refBlock L hsum D) (card_refBlock L hsum D)) ⟨r, hr⟩ =
        ⟨blockElem L hsum D r hr, blockElem_mem_refBlock L hsum D r hr⟩ := rfl
    rw [← h, OrderIso.symm_apply_apply]
  have hback : ∀ (D : Fin L.length) (z : Fin n) (hzD : z ∈ refBlock L hsum D) (r : ℕ) (hr : r < L[D.val]),
      ((Finset.orderIsoOfFin (refBlock L hsum D) (card_refBlock L hsum D)).symm ⟨z, hzD⟩).val = r →
      z = blockElem L hsum D r hr := by
    intro D z hzD r hr heq
    have h : (Finset.orderIsoOfFin (refBlock L hsum D) (card_refBlock L hsum D)).symm ⟨z, hzD⟩ = ⟨r, hr⟩ :=
      Fin.ext heq
    have h2 := congrArg (fun k => ((Finset.orderIsoOfFin (refBlock L hsum D) (card_refBlock L hsum D)) k).1) h
    rw [OrderIso.apply_symm_apply] at h2
    exact h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · have hxA : x ∈ refBlock L hsum A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk.trans (blockOf_blockElem _ _ _ _ _)⟩
    let eA := Finset.orderIsoOfFin (refBlock L hsum A) (card_refBlock L hsum A)
    have h0 := eA.symm.strictMono (show (⟨x, hxA⟩ : refBlock L hsum A) < ⟨a0, blockElem_mem_refBlock _ _ _ _ _⟩ from hxy)
    have ha0r : (eA.symm ⟨a0, blockElem_mem_refBlock _ _ _ _ _⟩).val = 0 := hrank A 0 (by omega)
    have : (eA.symm ⟨x, hxA⟩).val < 0 := by rw [← ha0r]; exact h0
    omega
  · have hxA : x ∈ refBlock L hsum A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk.trans (blockOf_blockElem _ _ _ _ _)⟩
    let eA := Finset.orderIsoOfFin (refBlock L hsum A) (card_refBlock L hsum A)
    have h1 := eA.symm.strictMono (show (⟨x, hxA⟩ : refBlock L hsum A) < ⟨a1, blockElem_mem_refBlock _ _ _ _ _⟩ from hxy)
    have ha1r : (eA.symm ⟨a1, blockElem_mem_refBlock _ _ _ _ _⟩).val = 1 := hrank A 1 (by omega)
    have hlt1 : (eA.symm ⟨x, hxA⟩).val < 1 := by rw [← ha1r]; exact h1
    have hx0 : x = a0 := hback A x hxA 0 (by omega) (Nat.lt_one_iff.mp hlt1)
    exact hx (by rw [hx0]; exact Finset.mem_insert_self a0 _)
  · have hxA : x ∈ refBlock L hsum A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk.trans (blockOf_blockElem _ _ _ _ _)⟩
    let eA := Finset.orderIsoOfFin (refBlock L hsum A) (card_refBlock L hsum A)
    have h2 := eA.symm.strictMono (show (⟨x, hxA⟩ : refBlock L hsum A) < ⟨a2, blockElem_mem_refBlock _ _ _ _ _⟩ from hxy)
    have ha2r : (eA.symm ⟨a2, blockElem_mem_refBlock _ _ _ _ _⟩).val = 2 := hrank A 2 (by omega)
    have hlt2 : (eA.symm ⟨x, hxA⟩).val < 2 := by rw [← ha2r]; exact h2
    have hr : (eA.symm ⟨x, hxA⟩).val = 0 ∨ (eA.symm ⟨x, hxA⟩).val = 1 := by omega
    rcases hr with hr0 | hr1
    · exact hx (by rw [hback A x hxA 0 (by omega) hr0]; exact Finset.mem_insert_self a0 _)
    · exact hx (by rw [hback A x hxA 1 (by omega) hr1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self a1 _))
  · have hxB : x ∈ refBlock L hsum B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk.trans (blockOf_blockElem _ _ _ _ _)⟩
    let eB := Finset.orderIsoOfFin (refBlock L hsum B) (card_refBlock L hsum B)
    have h0 := eB.symm.strictMono (show (⟨x, hxB⟩ : refBlock L hsum B) < ⟨b0, blockElem_mem_refBlock _ _ _ _ _⟩ from hxy)
    have hb0r : (eB.symm ⟨b0, blockElem_mem_refBlock _ _ _ _ _⟩).val = 0 := hrank B 0 (by omega)
    have : (eB.symm ⟨x, hxB⟩).val < 0 := by rw [← hb0r]; exact h0
    omega
  · have hxB : x ∈ refBlock L hsum B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk.trans (blockOf_blockElem _ _ _ _ _)⟩
    let eB := Finset.orderIsoOfFin (refBlock L hsum B) (card_refBlock L hsum B)
    have h1 := eB.symm.strictMono (show (⟨x, hxB⟩ : refBlock L hsum B) < ⟨b1, blockElem_mem_refBlock _ _ _ _ _⟩ from hxy)
    have hb1r : (eB.symm ⟨b1, blockElem_mem_refBlock _ _ _ _ _⟩).val = 1 := hrank B 1 (by omega)
    have hlt1 : (eB.symm ⟨x, hxB⟩).val < 1 := by rw [← hb1r]; exact h1
    have hx0 : x = b0 := hback B x hxB 0 (by omega) (Nat.lt_one_iff.mp hlt1)
    exact hx (by rw [hx0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self b0 _))))

lemma exists_prefix32_backFun {n : ℕ} (hn : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (ha3 : 3 ≤ L[A.val]) (hb : 2 ≤ L[B.val])
    (L' : List ℕ) (hL'len : L'.length = L.length) (hsum' : L'.sum = n - 5)
    (embedX : Fin (n - 5) → Fin n)
    (hblk_embed : ∀ i : Fin (n - 5), blockOf L hsum (embedX i) = ⟨(blockOf L' hsum' i).val, by omega⟩)
    (hembed_inj : Function.Injective embedX)
    (hembed_not_pref : ∀ i : Fin (n - 5), embedX i ∉
      ({blockElem L hsum A 0 (by omega), blockElem L hsum A 1 (by omega), blockElem L hsum A 2 (by omega),
        blockElem L hsum B 0 (by omega), blockElem L hsum B 1 (by omega)} : Finset (Fin n)))
    (hembed_surj : ∀ x : Fin n, x ∉
      ({blockElem L hsum A 0 (by omega), blockElem L hsum A 1 (by omega), blockElem L hsum A 2 (by omega),
        blockElem L hsum B 0 (by omega), blockElem L hsum B 1 (by omega)} : Finset (Fin n)) →
      ∃ i : Fin (n - 5), embedX i = x)
    (hembed_lt_iff : ∀ i j : Fin (n - 5), blockOf L' hsum' i = blockOf L' hsum' j → (embedX i < embedX j ↔ i < j)) :
    ∃ backFun : LabeledWord L' hsum' → Fin n → Fin n,
      (∀ s', backFun s' (blockElem L hsum A 0 (by omega)) = ⟨0, by omega⟩) ∧
      (∀ s', backFun s' (blockElem L hsum A 1 (by omega)) = ⟨1, by omega⟩) ∧
      (∀ s', backFun s' (blockElem L hsum A 2 (by omega)) = ⟨2, by omega⟩) ∧
      (∀ s', backFun s' (blockElem L hsum B 0 (by omega)) = ⟨3, by omega⟩) ∧
      (∀ s', backFun s' (blockElem L hsum B 1 (by omega)) = ⟨4, by omega⟩) ∧
      (∀ s' (i : Fin (n - 5)), backFun s' (embedX i) = ⟨(s'.1 i).val + 5, by omega⟩) ∧
      (∀ s', Function.Injective (backFun s')) ∧
      (∀ s' (x y : Fin n), blockOf L hsum x = blockOf L hsum y → x < y → backFun s' x < backFun s' y) := by
  let a0 := blockElem L hsum A 0 (by omega)
  let a1 := blockElem L hsum A 1 (by omega)
  let a2 := blockElem L hsum A 2 (by omega)
  let b0 := blockElem L hsum B 0 (by omega)
  let b1 := blockElem L hsum B 1 (by omega)
  let prefixSet : Finset (Fin n) := {a0, a1, a2, b0, b1}
  have hABx : ∀ r hr s hs, blockElem L hsum A r hr ≠ blockElem L hsum B s hs := fun r hr s hs h =>
    hAB ((blockOf_blockElem L hsum A r hr).symm.trans (h ▸ blockOf_blockElem L hsum B s hs))
  have ha01 : a0 ≠ a1 := ne_of_lt (blockElem_strictMono _ _ _ _ _ (by omega))
  have ha02 : a0 ≠ a2 := ne_of_lt (blockElem_strictMono _ _ _ _ _ (by omega))
  have ha12 : a1 ≠ a2 := ne_of_lt (blockElem_strictMono _ _ _ _ _ (by omega))
  have hb01 : b0 ≠ b1 := ne_of_lt (blockElem_strictMono _ _ _ _ _ (by omega))
  have ha0b0 : a0 ≠ b0 := hABx _ _ _ _
  have ha0b1 : a0 ≠ b1 := hABx _ _ _ _
  have ha1b0 : a1 ≠ b0 := hABx _ _ _ _
  have ha1b1 : a1 ≠ b1 := hABx _ _ _ _
  have ha2b0 : a2 ≠ b0 := hABx _ _ _ _
  have ha2b1 : a2 ≠ b1 := hABx _ _ _ _
  have hnot_pref_eq : ∀ x : Fin n, x ≠ a0 → x ≠ a1 → x ≠ a2 → x ≠ b0 → x ≠ b1 → x ∉ prefixSet := by
    intro x h0 h1 h2 h3 h4 hm
    simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> contradiction
  let backFun (s' : LabeledWord L' hsum') (x : Fin n) : Fin n :=
    if h0 : x = a0 then ⟨0, by omega⟩
    else if h1 : x = a1 then ⟨1, by omega⟩
    else if h2 : x = a2 then ⟨2, by omega⟩
    else if h3 : x = b0 then ⟨3, by omega⟩
    else if h4 : x = b1 then ⟨4, by omega⟩
    else ⟨(s'.1 (Classical.choose (hembed_surj x (hnot_pref_eq x h0 h1 h2 h3 h4)))).val + 5, by omega⟩
  have hbf_a0 : ∀ s', backFun s' a0 = ⟨0, by omega⟩ := fun s' => by simp [backFun]
  have hbf_a1 : ∀ s', backFun s' a1 = ⟨1, by omega⟩ := fun s' => by simp [backFun, ha01.symm]
  have hbf_a2 : ∀ s', backFun s' a2 = ⟨2, by omega⟩ := fun s' => by simp [backFun, ha02.symm, ha12.symm]
  have hbf_b0 : ∀ s', backFun s' b0 = ⟨3, by omega⟩ := fun s' => by simp [backFun, ha0b0.symm, ha1b0.symm, ha2b0.symm]
  have hbf_b1 : ∀ s', backFun s' b1 = ⟨4, by omega⟩ := fun s' => by simp [backFun, ha0b1.symm, ha1b1.symm, ha2b1.symm, hb01.symm]
  have hbf_emb : ∀ s' (i : Fin (n - 5)), backFun s' (embedX i) = ⟨(s'.1 i).val + 5, by omega⟩ := by
    intro s' i
    have hnot := hembed_not_pref i
    have hn0 : embedX i ≠ a0 := fun h => hnot (by rw [h]; simp [a0])
    have hn1 : embedX i ≠ a1 := fun h => hnot (by rw [h]; simp [a1])
    have hn2 : embedX i ≠ a2 := fun h => hnot (by rw [h]; simp [a2])
    have hn3 : embedX i ≠ b0 := fun h => hnot (by rw [h]; simp [b0])
    have hn4 : embedX i ≠ b1 := fun h => hnot (by rw [h]; simp [b1])
    dsimp only [backFun]
    rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3, dite_eq_right hn4]
    apply Fin.ext; dsimp only
    rw [hembed_inj (Classical.choose_spec (hembed_surj (embedX i) hnot))]
  refine ⟨backFun, hbf_a0, hbf_a1, hbf_a2, hbf_b0, hbf_b1, hbf_emb, ?_, ?_⟩
  · intro s' x y h
    by_cases hx : x ∈ prefixSet <;> by_cases hy : y ∈ prefixSet
    · simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals (try rfl)
      all_goals (simp only [hbf_a0, hbf_a1, hbf_a2, hbf_b0, hbf_b1] at h; have := congrArg Fin.val h; dsimp only at this; omega)
    · rcases hembed_surj y hy with ⟨j, rfl⟩
      rw [hbf_emb] at h
      simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [hbf_a0] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hbf_a1] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hbf_a2] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hbf_b0] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hbf_b1] at h; have := congrArg Fin.val h; dsimp only at this; omega
    · rcases hembed_surj x hx with ⟨i, rfl⟩
      rw [hbf_emb] at h
      simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · rw [hbf_a0] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hbf_a1] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hbf_a2] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hbf_b0] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hbf_b1] at h; have := congrArg Fin.val h; dsimp only at this; omega
    · rcases hembed_surj x hx with ⟨i, rfl⟩
      rcases hembed_surj y hy with ⟨j, rfl⟩
      rw [hbf_emb, hbf_emb] at h
      have hij : s'.1 i = s'.1 j := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [s'.1.injective hij]
  · intro s' x y hblk hxy
    by_cases hx : x ∈ prefixSet <;> by_cases hy : y ∈ prefixSet
    · simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals (try exact absurd hxy (lt_irrefl _))
      all_goals (try exact absurd (by simpa [a0, a1, a2, b0, b1, blockOf_blockElem] using hblk) hAB)
      all_goals (try exact absurd (by simpa [a0, a1, a2, b0, b1, blockOf_blockElem] using hblk) hAB.symm)
      all_goals (try exact absurd hxy (not_lt_of_gt (blockElem_strictMono _ _ _ _ _ (by omega))))
      all_goals (simp only [hbf_a0, hbf_a1, hbf_a2, hbf_b0, hbf_b1]; exact Fin.mk_lt_mk.mpr (by omega))
    · rcases hembed_surj y hy with ⟨j, rfl⟩
      rw [hbf_emb]
      simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [hbf_a0]; exact Fin.mk_lt_mk.mpr (by omega)
      · rw [hbf_a1]; exact Fin.mk_lt_mk.mpr (by omega)
      · rw [hbf_a2]; exact Fin.mk_lt_mk.mpr (by omega)
      · rw [hbf_b0]; exact Fin.mk_lt_mk.mpr (by omega)
      · rw [hbf_b1]; exact Fin.mk_lt_mk.mpr (by omega)
    · exact absurd hxy (fun h => prefix32_not_lt_of_not_mem A B ha3 hb hx hy hblk h)
    · rcases hembed_surj x hx with ⟨i, rfl⟩
      rcases hembed_surj y hy with ⟨j, rfl⟩
      rw [hbf_emb, hbf_emb]
      have hblk' : blockOf L' hsum' i = blockOf L' hsum' j :=
        Fin.ext (Fin.mk.inj ((hblk_embed i).symm.trans (hblk.trans (hblk_embed j))))
      have hij : i < j := (hembed_lt_iff i j hblk').mp hxy
      have hs'lt : (s'.1 i).val < (s'.1 j).val := s'.2 i j hblk' hij
      exact Fin.mk_lt_mk.mpr (by omega)

lemma card_labeledWord_prefix_32_eq {n : ℕ} (hn : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (ha3 : 3 ≤ L[A.val]) (hb : 2 ≤ L[B.val])
    (L' : List ℕ) (hL'len : L'.length = L.length)
    (hL'get : ∀ D : Fin L.length, L'[D.val]'(by omega) =
      if D = A then L[A.val] - 3 else if D = B then L[B.val] - 2 else L[D.val])
    (hsum' : L'.sum = n - 5) :
    ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s =>
      blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B ∧
      blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B)).card =
    Fintype.card (LabeledWord L' hsum') := by
  let a0 := blockElem L hsum A 0 (by omega)
  let a1 := blockElem L hsum A 1 (by omega)
  let a2 := blockElem L hsum A 2 (by omega)
  let b0 := blockElem L hsum B 0 (by omega)
  let b1 := blockElem L hsum B 1 (by omega)
  let prefixSet : Finset (Fin n) := {a0, a1, a2, b0, b1}
  rcases exists_prefix32_embed hn A B hAB ha3 hb L' hL'len hL'get hsum' with
    ⟨embedX, hblk_embed, hembed_inj, hembed_not_pref, hembed_surj, hembed_lt_iff⟩
  rcases exists_prefix32_backFun hn A B hAB ha3 hb L' hL'len hsum' embedX
    hblk_embed hembed_inj hembed_not_pref hembed_surj hembed_lt_iff with
    ⟨backFun, hbf_a0, hbf_a1, hbf_a2, hbf_b0, hbf_b1, hbf_emb, hbf_inj, hbf_mono⟩
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨s, hs⟩ =>
        have hcond := (Finset.mem_filter.mp hs).2
        have hsf := labeledWord_prefix_32_fix hn A B hAB ha3 hb s hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
        have hge5 : ∀ i : Fin (n - 5), 5 ≤ (s.1 (embedX i)).val := by
          intro i
          have hnot := hembed_not_pref i
          have h0 : (s.1 (embedX i)).val ≠ 0 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨0, by omega⟩) => hnot (by rw [← hsf.1] at h; rw [s.1.injective h]; simp))
          have h1 : (s.1 (embedX i)).val ≠ 1 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨1, by omega⟩) => hnot (by rw [← hsf.2.1] at h; rw [s.1.injective h]; simp))
          have h2 : (s.1 (embedX i)).val ≠ 2 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨2, by omega⟩) => hnot (by rw [← hsf.2.2.1] at h; rw [s.1.injective h]; simp))
          have h3 : (s.1 (embedX i)).val ≠ 3 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨3, by omega⟩) => hnot (by rw [← hsf.2.2.2.1] at h; rw [s.1.injective h]; simp))
          have h4 : (s.1 (embedX i)).val ≠ 4 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨4, by omega⟩) => hnot (by rw [← hsf.2.2.2.2] at h; rw [s.1.injective h]; simp))
          omega
        let g : Fin (n - 5) → Fin (n - 5) := fun i => ⟨(s.1 (embedX i)).val - 5, by have := hge5 i; omega⟩
        have hginj : Function.Injective g := by
          intro i j h
          have hval : (s.1 (embedX i)).val = (s.1 (embedX j)).val := by
            have := Fin.mk.inj h; have := hge5 i; have := hge5 j; omega
          exact hembed_inj (s.1.injective (Fin.ext hval))
        ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), by
          intro i j hblk hij
          change (s.1 (embedX i)).val - 5 < (s.1 (embedX j)).val - 5
          have hblkL : blockOf L hsum (embedX i) = blockOf L hsum (embedX j) := by
            rw [hblk_embed i, hblk_embed j]; exact Fin.ext (by dsimp only; exact congrArg Fin.val hblk)
          have hex_lt : embedX i < embedX j := (hembed_lt_iff i j hblk).mpr hij
          have hslt : (s.1 (embedX i)).val < (s.1 (embedX j)).val := s.2 _ _ hblkL hex_lt
          have := hge5 i; omega⟩
      invFun := fun s' =>
        let s : LabeledWord L hsum := ⟨Equiv.ofBijective (backFun s') (Finite.injective_iff_bijective.mp (hbf_inj s')),
          fun x y hblk hxy => hbf_mono s' x y hblk hxy⟩
        have hs_mem : s ∈ Finset.univ.filter (fun s : LabeledWord L hsum =>
            blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A ∧
            blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A ∧
            blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = A ∧
            blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B ∧
            blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hi0 : s.1⁻¹ ⟨0, by omega⟩ = a0 := by rw [← hbf_a0 s']; exact perm_inv_apply_self s.1 a0
          have hi1 : s.1⁻¹ ⟨1, by omega⟩ = a1 := by rw [← hbf_a1 s']; exact perm_inv_apply_self s.1 a1
          have hi2 : s.1⁻¹ ⟨2, by omega⟩ = a2 := by rw [← hbf_a2 s']; exact perm_inv_apply_self s.1 a2
          have hi3 : s.1⁻¹ ⟨3, by omega⟩ = b0 := by rw [← hbf_b0 s']; exact perm_inv_apply_self s.1 b0
          have hi4 : s.1⁻¹ ⟨4, by omega⟩ = b1 := by rw [← hbf_b1 s']; exact perm_inv_apply_self s.1 b1
          rw [hi0, hi1, hi2, hi3, hi4]
          exact ⟨blockOf_blockElem _ _ _ _ _, blockOf_blockElem _ _ _ _ _,
            blockOf_blockElem _ _ _ _ _, blockOf_blockElem _ _ _ _ _, blockOf_blockElem _ _ _ _ _⟩
        ⟨s, hs_mem⟩
      left_inv := by
        rintro ⟨s, hs⟩
        have hcond := (Finset.mem_filter.mp hs).2
        have hsf := labeledWord_prefix_32_fix hn A B hAB ha3 hb s hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
        apply Subtype.ext; apply Subtype.ext; ext x
        change (backFun _ x).val = (s.1 x).val
        by_cases hx : x ∈ prefixSet
        · simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · rw [hbf_a0, hsf.1]
          · rw [hbf_a1, hsf.2.1]
          · rw [hbf_a2, hsf.2.2.1]
          · rw [hbf_b0, hsf.2.2.2.1]
          · rw [hbf_b1, hsf.2.2.2.2]
        · rcases hembed_surj x hx with ⟨i, rfl⟩
          rw [hbf_emb]
          have hnot := hembed_not_pref i
          have h0 : (s.1 (embedX i)).val ≠ 0 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨0, by omega⟩) => hnot (by rw [← hsf.1] at h; rw [s.1.injective h]; simp))
          have h1 : (s.1 (embedX i)).val ≠ 1 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨1, by omega⟩) => hnot (by rw [← hsf.2.1] at h; rw [s.1.injective h]; simp))
          have h2 : (s.1 (embedX i)).val ≠ 2 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨2, by omega⟩) => hnot (by rw [← hsf.2.2.1] at h; rw [s.1.injective h]; simp))
          have h3 : (s.1 (embedX i)).val ≠ 3 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨3, by omega⟩) => hnot (by rw [← hsf.2.2.2.1] at h; rw [s.1.injective h]; simp))
          have h4 : (s.1 (embedX i)).val ≠ 4 := Fin.val_ne_of_ne (fun (h : s.1 (embedX i) = ⟨4, by omega⟩) => hnot (by rw [← hsf.2.2.2.2] at h; rw [s.1.injective h]; simp))
          simp only [Equiv.ofBijective_apply]
          omega
      right_inv := by
        intro s'
        apply Subtype.ext; ext i
        change (backFun s' (embedX i)).val - 5 = (s'.1 i).val
        rw [hbf_emb]; dsimp only; omega }

/-- Count of labeled words placing `(0, 1, 2)` in block `A` and `(3, 4)` in block `B` (`A ≠ B`, `n ≥ 5`):
equals `((a - 2) * (n - 5)!) / ((a - 2)! * (b - 2)! * ∏_{D ∉ {A, B}} L[D]!)`. -/
lemma card_labeledWord_prefix_32 {n : ℕ} (hn : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (ha : 2 ≤ L[A.val]) (hb : 2 ≤ L[B.val]) :
    ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s =>
      blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B ∧
      blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B)).card *
      (Nat.factorial (L[A.val] - 2) * Nat.factorial (L[B.val] - 2) *
        ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val]) =
    (L[A.val] - 2) * Nat.factorial (n - 5) := by
  by_cases ha3 : 3 ≤ L[A.val]
  · let L' : List ℕ := List.ofFn (fun D : Fin L.length =>
      if D = A then L[A.val] - 3 else if D = B then L[B.val] - 2 else L[D.val])
    have hL'len : L'.length = L.length := List.length_ofFn
    have hL'get : ∀ D : Fin L.length, L'[D.val]'(by omega) =
        if D = A then L[A.val] - 3 else if D = B then L[B.val] - 2 else L[D.val] := fun D => by
      simp [L']
    have hsum' : L'.sum = n - 5 := by
      have h1 : L'.sum = ∑ D : Fin L.length,
          (if D = A then L[A.val] - 3 else if D = B then L[B.val] - 2 else L[D.val]) := by
        simp [L', List.sum_ofFn]
      have h2 : ∑ D : Fin L.length, L[D.val] = n := by
        rw [← hsum, ← List.sum_ofFn (f := fun D : Fin L.length => L[D.val])]
        congr 1; exact List.ofFn_getElem
      have hBmem : B ∈ Finset.univ.erase A := Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ _⟩
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ A), ite_eq_left rfl,
        ← Finset.add_sum_erase _ _ hBmem, ite_eq_right hAB.symm, ite_eq_left rfl]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A),
        ← Finset.add_sum_erase _ _ hBmem] at h2
      have hrest : ∑ D ∈ (Finset.univ.erase A).erase B,
          (if D = A then L[A.val] - 3 else if D = B then L[B.val] - 2 else L[D.val]) =
          ∑ D ∈ (Finset.univ.erase A).erase B, L[D.val] := by
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hD)),
          ite_eq_right (Finset.ne_of_mem_erase hD)]
      rw [hrest]; omega
    rw [card_labeledWord_prefix_32_eq hn A B hAB ha3 hb L' hL'len hL'get hsum']
    have hmul := card_labeledWord_mul_prod_fact L' hsum'
    -- Rewrite ∏ D : Fin L'.length, (L'[D])! as (L[A]-3)! * (L[B]-2)! * ∏_{D ∉ {A,B}} (L[D])!
    have hprod : (∏ D : Fin L'.length, Nat.factorial L'[D.val]) =
        Nat.factorial (L[A.val] - 3) * Nat.factorial (L[B.val] - 2) *
          ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val] := by
      have h1 : (∏ D : Fin L'.length, Nat.factorial L'[D.val]) =
          ∏ D : Fin L.length, Nat.factorial (if D = A then L[A.val] - 3 else if D = B then L[B.val] - 2 else L[D.val]) := by
        refine Finset.prod_bij (fun D _ => (⟨D.val, by omega⟩ : Fin L.length)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro D₁ _ D₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro D _; exact ⟨⟨D.val, by omega⟩, Finset.mem_univ _, rfl⟩
        · intro D _; exact congrArg Nat.factorial (hL'get ⟨D.val, by omega⟩)
      rw [h1]
      have hBmem : B ∈ Finset.univ.erase A := Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ A), ite_eq_left rfl,
        ← Finset.mul_prod_erase _ _ hBmem, ite_eq_right hAB.symm, ite_eq_left rfl, ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun D hD => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hD)),
        ite_eq_right (Finset.ne_of_mem_erase hD)]
    rw [hprod] at hmul
    have hfactA : Nat.factorial (L[A.val] - 2) = (L[A.val] - 2) * Nat.factorial (L[A.val] - 3) := by
      have hsub : L[A.val] - 2 = (L[A.val] - 3) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    rw [hfactA]
    calc Fintype.card (LabeledWord L' hsum') *
          ((L[A.val] - 2) * Nat.factorial (L[A.val] - 3) * Nat.factorial (L[B.val] - 2) *
            ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val])
        = (L[A.val] - 2) * (Fintype.card (LabeledWord L' hsum') *
            (Nat.factorial (L[A.val] - 3) * Nat.factorial (L[B.val] - 2) *
              ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val])) := by ring
      _ = (L[A.val] - 2) * Nat.factorial (n - 5) := by rw [hmul]
  · -- When L[A] = 2, no word can place 3 distinct elements 0, 1, 2 in block A!
    have hA2 : L[A.val] = 2 := by omega
    have hempty : (Finset.univ : Finset (LabeledWord L hsum)).filter (fun s =>
        blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A ∧
        blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A ∧
        blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = A ∧
        blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B ∧
        blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro s _ ⟨h0, h1, h2, _, _⟩
      have hsub : ({s.1⁻¹ ⟨0, by omega⟩, s.1⁻¹ ⟨1, by omega⟩, s.1⁻¹ ⟨2, by omega⟩} : Finset (Fin n)) ⊆
          refBlock L hsum A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2
      have hle := Finset.card_le_card hsub
      rw [card_refBlock, hA2] at hle
      have hne01 : s.1⁻¹ ⟨0, by omega⟩ ≠ s.1⁻¹ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val (s.1⁻¹.injective h); simp at this
      have hne02 : s.1⁻¹ ⟨0, by omega⟩ ≠ s.1⁻¹ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val (s.1⁻¹.injective h); simp at this
      have hne12 : s.1⁻¹ ⟨1, by omega⟩ ≠ s.1⁻¹ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val (s.1⁻¹.injective h); simp at this
      have hm1 : s.1⁻¹ ⟨0, by omega⟩ ∉ ({s.1⁻¹ ⟨1, by omega⟩, s.1⁻¹ ⟨2, by omega⟩} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩
      have hm2 : s.1⁻¹ ⟨1, by omega⟩ ∉ ({s.1⁻¹ ⟨2, by omega⟩} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]; exact hne12
      rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2, Finset.card_singleton] at hle
      omega
    rw [hempty, Finset.card_empty, hA2]; simp

lemma exists_cyclic_perm_23 {n : ℕ} (hn : 5 ≤ n) :
    ∃ ρ : Equiv.Perm (Fin n),
      ρ ⟨0, by omega⟩ = ⟨3, by omega⟩ ∧
      ρ ⟨1, by omega⟩ = ⟨4, by omega⟩ ∧
      ρ ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
      ρ ⟨3, by omega⟩ = ⟨1, by omega⟩ ∧
      ρ ⟨4, by omega⟩ = ⟨2, by omega⟩ ∧
      ∀ k : Fin n, 5 ≤ k.val → ρ k = k := by
  let ρFun : Fin n → Fin n := fun k =>
    if k.val = 0 then ⟨3, by omega⟩
    else if k.val = 1 then ⟨4, by omega⟩
    else if k.val = 2 then ⟨0, by omega⟩
    else if k.val = 3 then ⟨1, by omega⟩
    else if k.val = 4 then ⟨2, by omega⟩
    else k
  let ρInvFun : Fin n → Fin n := fun k =>
    if k.val = 0 then ⟨2, by omega⟩
    else if k.val = 1 then ⟨3, by omega⟩
    else if k.val = 2 then ⟨4, by omega⟩
    else if k.val = 3 then ⟨0, by omega⟩
    else if k.val = 4 then ⟨1, by omega⟩
    else k
  have hρ_li : Function.LeftInverse ρInvFun ρFun := by
    intro k
    by_cases h0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext h0]; simp [ρFun, ρInvFun]
    · by_cases h1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext h1]; simp [ρFun, ρInvFun]
      · by_cases h2 : k.val = 2
        · rw [show k = ⟨2, by omega⟩ from Fin.ext h2]; simp [ρFun, ρInvFun]
        · by_cases h3 : k.val = 3
          · rw [show k = ⟨3, by omega⟩ from Fin.ext h3]; simp [ρFun, ρInvFun]
          · by_cases h4 : k.val = 4
            · rw [show k = ⟨4, by omega⟩ from Fin.ext h4]; simp [ρFun, ρInvFun]
            · simp [ρFun, ρInvFun, h0, h1, h2, h3, h4]
  have hρ_ri : Function.RightInverse ρInvFun ρFun := by
    intro k
    by_cases h0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext h0]; simp [ρFun, ρInvFun]
    · by_cases h1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext h1]; simp [ρFun, ρInvFun]
      · by_cases h2 : k.val = 2
        · rw [show k = ⟨2, by omega⟩ from Fin.ext h2]; simp [ρFun, ρInvFun]
        · by_cases h3 : k.val = 3
          · rw [show k = ⟨3, by omega⟩ from Fin.ext h3]; simp [ρFun, ρInvFun]
          · by_cases h4 : k.val = 4
            · rw [show k = ⟨4, by omega⟩ from Fin.ext h4]; simp [ρFun, ρInvFun]
            · simp [ρFun, ρInvFun, h0, h1, h2, h3, h4]
  refine ⟨⟨ρFun, ρInvFun, hρ_li, hρ_ri⟩, by simp [ρFun], by simp [ρFun], by simp [ρFun], by simp [ρFun], by simp [ρFun], ?_⟩
  intro k hk; dsimp only [Equiv.coe_fn_mk, ρFun]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Count of labeled words placing `(0, 1)` in block `A` and `(2, 3, 4)` in block `B` (`A ≠ B`, `n ≥ 5`):
equals `((b - 2) * (n - 5)!) / ((a - 2)! * (b - 2)! * ∏_{D ∉ {A, B}} L[D]!)` (via the
order-reversing / cyclic prefix bijection with `card_labeledWord_prefix_32` for `(B, A)`!). -/
lemma card_labeledWord_prefix_23 {n : ℕ} (hn : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (ha : 2 ≤ L[A.val]) (hb : 2 ≤ L[B.val]) :
    ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s =>
      blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = B ∧
      blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B ∧
      blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B)).card *
      (Nat.factorial (L[A.val] - 2) * Nat.factorial (L[B.val] - 2) *
        ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val]) =
    (L[B.val] - 2) * Nat.factorial (n - 5) := by
  rcases exists_cyclic_perm_23 hn with ⟨ρ, hρ0, hρ1, hρ2, hρ3, hρ4, hρ_ge⟩
  have hi0 : ρ⁻¹ ⟨0, by omega⟩ = ⟨2, by omega⟩ := by rw [← hρ2, perm_inv_apply_self]
  have hi1 : ρ⁻¹ ⟨1, by omega⟩ = ⟨3, by omega⟩ := by rw [← hρ3, perm_inv_apply_self]
  have hi2 : ρ⁻¹ ⟨2, by omega⟩ = ⟨4, by omega⟩ := by rw [← hρ4, perm_inv_apply_self]
  have hi3 : ρ⁻¹ ⟨3, by omega⟩ = ⟨0, by omega⟩ := by rw [← hρ0, perm_inv_apply_self]
  have hi4 : ρ⁻¹ ⟨4, by omega⟩ = ⟨1, by omega⟩ := by rw [← hρ1, perm_inv_apply_self]
  have hi_ge : ∀ k : Fin n, 5 ≤ k.val → ρ⁻¹ k = k := by
    intro k hk; conv_lhs => rw [← hρ_ge k hk]; exact perm_inv_apply_self ρ k
  have hcard_bij :
      ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s =>
        blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A ∧
        blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A ∧
        blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = B ∧
        blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B ∧
        blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B)).card =
      ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun s =>
        blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = B ∧
        blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = B ∧
        blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = B ∧
        blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = A ∧
        blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = A)).card := by
    refine Finset.card_bij (fun s hs =>
        ⟨ρ * s.1, by
          have ⟨h0, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hs).2
          intro x y hblk hxy
          have hlt : (s.1 x).val < (s.1 y).val := s.2 x y hblk hxy
          have hnot_cross : ¬ ((s.1 x).val ≤ 1 ∧ 2 ≤ (s.1 y).val ∧ (s.1 y).val ≤ 4) := by
            rintro ⟨hu, hv1, hv2⟩
            have hbu : blockOf L hsum x = A := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with h | h
              · rw [← perm_inv_apply_self s.1 x, show s.1 x = ⟨0, by omega⟩ from Fin.ext h]; exact h0
              · rw [← perm_inv_apply_self s.1 x, show s.1 x = ⟨1, by omega⟩ from Fin.ext h]; exact h1
            have hbv : blockOf L hsum y = B := by
              have : (s.1 y).val = 2 ∨ (s.1 y).val = 3 ∨ (s.1 y).val = 4 := by omega
              rcases this with h | h | h
              · rw [← perm_inv_apply_self s.1 y, show s.1 y = ⟨2, by omega⟩ from Fin.ext h]; exact h2
              · rw [← perm_inv_apply_self s.1 y, show s.1 y = ⟨3, by omega⟩ from Fin.ext h]; exact h3
              · rw [← perm_inv_apply_self s.1 y, show s.1 y = ⟨4, by omega⟩ from Fin.ext h]; exact h4
            exact hAB (hbu.symm.trans (hblk.trans hbv))
          change (ρ (s.1 x)).val < (ρ (s.1 y)).val
          by_cases hx5 : 5 ≤ (s.1 x).val
          · rw [hρ_ge _ hx5, hρ_ge _ (by omega)]; exact hlt
          · by_cases hy5 : 5 ≤ (s.1 y).val
            · rw [hρ_ge _ hy5]
              have hlt5 : (ρ (s.1 x)).val < 5 := by
                have : (s.1 x).val = 0 ∨ (s.1 x).val = 1 ∨ (s.1 x).val = 2 ∨ (s.1 x).val = 3 ∨ (s.1 x).val = 4 := by omega
                rcases this with h | h | h | h | h
                · rw [show s.1 x = ⟨0, by omega⟩ from Fin.ext h, hρ0]; simp
                · rw [show s.1 x = ⟨1, by omega⟩ from Fin.ext h, hρ1]; simp
                · rw [show s.1 x = ⟨2, by omega⟩ from Fin.ext h, hρ2]; simp
                · rw [show s.1 x = ⟨3, by omega⟩ from Fin.ext h, hρ3]; simp
                · rw [show s.1 x = ⟨4, by omega⟩ from Fin.ext h, hρ4]; simp
              omega
            · by_cases hx1 : (s.1 x).val ≤ 1
              · have hx0 : (s.1 x).val = 0 := by omega
                have hy1 : (s.1 y).val = 1 := by omega
                rw [show s.1 x = ⟨0, by omega⟩ from Fin.ext hx0, show s.1 y = ⟨1, by omega⟩ from Fin.ext hy1, hρ0, hρ1]; simp
              · have hx_c : (s.1 x).val = 2 ∨ (s.1 x).val = 3 := by omega
                have hy_c : (s.1 y).val = 3 ∨ (s.1 y).val = 4 := by omega
                rcases hx_c with hx' | hx' <;> rcases hy_c with hy' | hy'
                · rw [show s.1 x = ⟨2, by omega⟩ from Fin.ext hx', show s.1 y = ⟨3, by omega⟩ from Fin.ext hy', hρ2, hρ3]; simp
                · rw [show s.1 x = ⟨2, by omega⟩ from Fin.ext hx', show s.1 y = ⟨4, by omega⟩ from Fin.ext hy', hρ2, hρ4]; simp
                · omega
                · rw [show s.1 x = ⟨3, by omega⟩ from Fin.ext hx', show s.1 y = ⟨4, by omega⟩ from Fin.ext hy', hρ3, hρ4]; simp⟩) ?_ ?_ ?_
    · intro s hs
      have ⟨h0, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hinv : (ρ * s.1)⁻¹ = s.1⁻¹ * ρ⁻¹ := mul_inv_rev ρ s.1
      simp only [hinv, Equiv.Perm.mul_apply, hi0, hi1, hi2, hi3, hi4]
      exact ⟨h2, h3, h4, h0, h1⟩
    · intro s₁ _ s₂ _ h
      exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
    · intro t ht
      have ⟨h0, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp ht).2
      let s : LabeledWord L hsum := ⟨ρ⁻¹ * t.1, by
        intro x y hblk hxy
        have hlt : (t.1 x).val < (t.1 y).val := t.2 x y hblk hxy
        have hnot_cross : ¬ ((t.1 x).val ≤ 2 ∧ 3 ≤ (t.1 y).val ∧ (t.1 y).val ≤ 4) := by
          rintro ⟨hx, hy1, hy2⟩
          have hbx : blockOf L hsum x = B := by
            have : (t.1 x).val = 0 ∨ (t.1 x).val = 1 ∨ (t.1 x).val = 2 := by omega
            rcases this with h | h | h
            · rw [← perm_inv_apply_self t.1 x, show t.1 x = ⟨0, by omega⟩ from Fin.ext h]; exact h0
            · rw [← perm_inv_apply_self t.1 x, show t.1 x = ⟨1, by omega⟩ from Fin.ext h]; exact h1
            · rw [← perm_inv_apply_self t.1 x, show t.1 x = ⟨2, by omega⟩ from Fin.ext h]; exact h2
          have hby : blockOf L hsum y = A := by
            have : (t.1 y).val = 3 ∨ (t.1 y).val = 4 := by omega
            rcases this with h | h
            · rw [← perm_inv_apply_self t.1 y, show t.1 y = ⟨3, by omega⟩ from Fin.ext h]; exact h3
            · rw [← perm_inv_apply_self t.1 y, show t.1 y = ⟨4, by omega⟩ from Fin.ext h]; exact h4
          exact hAB (hby.symm.trans (hblk.symm.trans hbx))
        change (ρ⁻¹ (t.1 x)).val < (ρ⁻¹ (t.1 y)).val
        by_cases hx5 : 5 ≤ (t.1 x).val
        · rw [hi_ge _ hx5, hi_ge _ (by omega)]; exact hlt
        · by_cases hy5 : 5 ≤ (t.1 y).val
          · rw [hi_ge _ hy5]
            have hlt5 : (ρ⁻¹ (t.1 x)).val < 5 := by
              have : (t.1 x).val = 0 ∨ (t.1 x).val = 1 ∨ (t.1 x).val = 2 ∨ (t.1 x).val = 3 ∨ (t.1 x).val = 4 := by omega
              rcases this with h | h | h | h | h
              · rw [show t.1 x = ⟨0, by omega⟩ from Fin.ext h, hi0]; simp
              · rw [show t.1 x = ⟨1, by omega⟩ from Fin.ext h, hi1]; simp
              · rw [show t.1 x = ⟨2, by omega⟩ from Fin.ext h, hi2]; simp
              · rw [show t.1 x = ⟨3, by omega⟩ from Fin.ext h, hi3]; simp
              · rw [show t.1 x = ⟨4, by omega⟩ from Fin.ext h, hi4]; simp
            omega
          · by_cases hx2 : (t.1 x).val ≤ 2
            · have hy2 : (t.1 y).val ≤ 2 := by omega
              have hx_c : (t.1 x).val = 0 ∨ (t.1 x).val = 1 := by omega
              have hy_c : (t.1 y).val = 1 ∨ (t.1 y).val = 2 := by omega
              rcases hx_c with hx' | hx' <;> rcases hy_c with hy' | hy'
              · rw [show t.1 x = ⟨0, by omega⟩ from Fin.ext hx', show t.1 y = ⟨1, by omega⟩ from Fin.ext hy', hi0, hi1]; simp
              · rw [show t.1 x = ⟨0, by omega⟩ from Fin.ext hx', show t.1 y = ⟨2, by omega⟩ from Fin.ext hy', hi0, hi2]; simp
              · omega
              · rw [show t.1 x = ⟨1, by omega⟩ from Fin.ext hx', show t.1 y = ⟨2, by omega⟩ from Fin.ext hy', hi1, hi2]; simp
            · have hx3 : (t.1 x).val = 3 := by omega
              have hy4 : (t.1 y).val = 4 := by omega
              rw [show t.1 x = ⟨3, by omega⟩ from Fin.ext hx3, show t.1 y = ⟨4, by omega⟩ from Fin.ext hy4, hi3, hi4]; simp⟩
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hinv : (ρ⁻¹ * t.1)⁻¹ = t.1⁻¹ * ρ := by rw [mul_inv_rev, inv_inv]
        simp only [s, hinv, Equiv.Perm.mul_apply, hρ0, hρ1, hρ2, hρ3, hρ4]
        exact ⟨h3, h4, h0, h1, h2⟩
      · apply Subtype.ext; change ρ * (ρ⁻¹ * t.1) = t.1; group
  rw [hcard_bij]
  have hBA := card_labeledWord_prefix_32 (hsum := hsum) hn B A hAB.symm hb ha
  have herase : (Finset.univ.erase A).erase B = (Finset.univ.erase B).erase A := by
    ext D; simp [and_comm]
  rw [herase, Nat.mul_comm (Nat.factorial (L[A.val] - 2)) (Nat.factorial (L[B.val] - 2))]
  exact hBA

/-- Algebraic negativity identity (`eq:H5` in `paper.tex`) for the unordered block pair `{A, B}`:
for all integers `a ≥ 2, b ≥ 2` (`s = a + b`),
`(a - b) E(0, 0) + (b - 2) E(0, 1) - (a - 2) E(1, 0) = -2ab/(s)_4 * (xy(x+y) + 2(x^2+y^2+xy+x+y))`
with `x = a - 2 ≥ 0, y = b - 2 ≥ 0`! -/
lemma size_two_hook_pair_contrib_formula {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    let s : ℝ := (a : ℝ) + (b : ℝ)
    let x : ℝ := (a : ℝ) - 2
    let y : ℝ := (b : ℝ) - 2
    let E00 : ℝ := 2 * (a : ℝ) * (b : ℝ) * ((b : ℝ) - (a : ℝ)) / (s * (s - 1) * (s - 2))
    let E01 : ℝ := 2 * (a : ℝ) * (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2 * (a : ℝ)) /
      (s * (s - 1) * (s - 2) * (s - 3))
    let E10 : ℝ := 2 * (a : ℝ) * (b : ℝ) * ((a : ℝ) - 1) * (2 * (b : ℝ) - (a : ℝ)) /
      (s * (s - 1) * (s - 2) * (s - 3))
    ((a : ℝ) - (b : ℝ)) * E00 + ((b : ℝ) - 2) * E01 - ((a : ℝ) - 2) * E10 =
      -(2 * (a : ℝ) * (b : ℝ) / (s * (s - 1) * (s - 2) * (s - 3))) *
        (x * y * (x + y) + 2 * (x ^ 2 + y ^ 2 + x * y + x + y)) := by
  intro s x y E00 E01 E10
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs2 : s - 2 ≠ 0 := by dsimp [s]; linarith
  have hs3 : s - 3 ≠ 0 := by dsimp [s]; linarith
  dsimp only [E00, E01, E10, x, y]
  field_simp [hs0, hs1, hs2, hs3]
  dsimp only [s]
  ring

/-- Helper: evaluate the three exact contrasts `E_{a, b}(0, 0)`, `E_{a, b}(0, 1)`, `E_{a, b}(1, 0)`
from `F_fVec_diff_q` (scaled by `|LW|`). -/
lemma F_fVec_contrasts {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (ha : 2 ≤ L[A.val]) (hb : 2 ≤ L[B.val]) :
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 x) (t.1 y)
    let a : ℝ := (L[A.val] : ℝ)
    let b : ℝ := (L[B.val] : ℝ)
    let s : ℝ := a + b
    let N : ℝ := (Fintype.card (LabeledWord L hsum) : ℝ)
    (F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 1 (by omega)) +
     F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 0 (by omega)) -
     F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 0 (by omega)) -
     F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 1 (by omega)) =
       N * (2 * a * b * (b - a) / (s * (s - 1) * (s - 2)))) ∧
    (∀ hb3 : 3 ≤ L[B.val],
     F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 2 (by omega)) +
     F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 1 (by omega)) -
     F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 1 (by omega)) -
     F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 2 (by omega)) =
       N * (2 * a * b * (b - 1) * (b - 2 * a) / (s * (s - 1) * (s - 2) * (s - 3)))) ∧
    (∀ ha3 : 3 ≤ L[A.val],
     F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 1 (by omega)) +
     F (blockElem L hsum A 2 (by omega)) (blockElem L hsum B 0 (by omega)) -
     F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 0 (by omega)) -
     F (blockElem L hsum A 2 (by omega)) (blockElem L hsum B 1 (by omega)) =
       N * (2 * a * b * (a - 1) * (2 * b - a) / (s * (s - 1) * (s - 2) * (s - 3)))) := by
  intro F a b s N
  set an := L[A.val]
  set bn := L[B.val]
  have haR : (2 : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ b := by dsimp only [b]; exact_mod_cast hb
  have hch_pos : (0 : ℝ) < (Nat.choose (an + bn) an : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : an ≤ an + bn)
  have hch_ne : (Nat.choose (an + bn) an : ℝ) ≠ 0 := hch_pos.ne'
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs2 : s - 2 ≠ 0 := by dsimp [s]; linarith
  have hs3 : s - 3 ≠ 0 := by dsimp [s]; linarith
  -- Exact binomial ratios (using Nat.choose_mul_factorial_mul_factorial):
  have hratio : ∀ (k r : ℕ), r ≤ k → k ≤ an + bn → r ≤ an → k - r ≤ bn →
      (Nat.choose (an + bn - k) (an - r) : ℝ) * (Nat.descFactorial (an + bn) k : ℝ) =
      (Nat.choose (an + bn) an : ℝ) * (Nat.descFactorial an r : ℝ) * (Nat.descFactorial bn (k - r) : ℝ) := by
    intro k r hrk hk hr hkr
    -- Multiply both sides by (an - r)! * (bn - (k - r))! * r! ... or prove via Nat factorial identity!
    have hnat : Nat.choose (an + bn - k) (an - r) * Nat.descFactorial (an + bn) k =
        Nat.choose (an + bn) an * Nat.descFactorial an r * Nat.descFactorial bn (k - r) := by
      have hpos : 0 < Nat.factorial (an - r) * Nat.factorial (bn - (k - r)) :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      have h1 : Nat.choose (an + bn - k) (an - r) * Nat.factorial (an - r) *
          Nat.factorial (bn - (k - r)) = Nat.factorial (an + bn - k) := by
        have hsub : an + bn - k - (an - r) = bn - (k - r) := by omega
        rw [← hsub]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      have h2 : Nat.factorial (an + bn - k) * Nat.descFactorial (an + bn) k = Nat.factorial (an + bn) :=
        Nat.factorial_mul_descFactorial hk
      have h3 : Nat.factorial (an - r) * Nat.descFactorial an r = Nat.factorial an :=
        Nat.factorial_mul_descFactorial hr
      have h4 : Nat.factorial (bn - (k - r)) * Nat.descFactorial bn (k - r) = Nat.factorial bn :=
        Nat.factorial_mul_descFactorial hkr
      have h5 : Nat.choose (an + bn) an * Nat.factorial an * Nat.factorial bn = Nat.factorial (an + bn) := by
        have := Nat.choose_mul_factorial_mul_factorial (show an ≤ an + bn by omega)
        rwa [Nat.add_sub_cancel_left] at this
      calc Nat.choose (an + bn - k) (an - r) * Nat.descFactorial (an + bn) k *
            (Nat.factorial (an - r) * Nat.factorial (bn - (k - r)))
          = (Nat.choose (an + bn - k) (an - r) * Nat.factorial (an - r) *
              Nat.factorial (bn - (k - r))) * Nat.descFactorial (an + bn) k := by ring
        _ = Nat.factorial (an + bn - k) * Nat.descFactorial (an + bn) k := by rw [h1]
        _ = Nat.factorial (an + bn) := h2
        _ = Nat.choose (an + bn) an * Nat.factorial an * Nat.factorial bn := h5.symm
        _ = Nat.choose (an + bn) an * (Nat.factorial (an - r) * Nat.descFactorial an r) *
            (Nat.factorial (bn - (k - r)) * Nat.descFactorial bn (k - r)) := by rw [h3, h4]
        _ = Nat.choose (an + bn) an * Nat.descFactorial an r * Nat.descFactorial bn (k - r) *
            (Nat.factorial (an - r) * Nat.factorial (bn - (k - r))) := by ring
    exact_mod_cast hnat
  -- Helper to cast descFactorial for small k = 2, 3, 4:
  have hdesc1 : ∀ m : ℕ, (Nat.descFactorial m 1 : ℝ) = (m : ℝ) := fun m => by simp
  have hdesc2 : ∀ m : ℕ, 1 ≤ m → (Nat.descFactorial m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    intro m hm; rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hm]; simp; ring
  have hdesc3 : ∀ m : ℕ, 2 ≤ m → (Nat.descFactorial m 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    intro m hm
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hdesc4 : ∀ m : ℕ, 3 ≤ m → (Nat.descFactorial m 4 : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
    intro m hm
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · -- E(0, 0)
    have hd0 := F_fVec_diff_q (hsum := hsum) A B hAB 0 0 (by omega) (by omega)
    have hd1 := F_fVec_diff_q (hsum := hsum) A B hAB 1 0 (by omega) (by omega)
    have hr0 := hratio 2 1 (by omega) (by omega) (by omega) (by omega)
    have hr1 := hratio 3 2 (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.reduceSub, Nat.sub_sub, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
      mul_one] at hd0 hd1 hr0 hr1
    rw [hdesc2 (an + bn) (by omega), hdesc1 an, hdesc1 bn, Nat.cast_add] at hr0
    rw [hdesc3 (an + bn) (by omega), hdesc2 an (by omega), hdesc1 bn, Nat.cast_add] at hr1
    have hcomb : (F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 1 (by omega)) +
        F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 0 (by omega)) -
        F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 0 (by omega)) -
        F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 1 (by omega))) *
        (Nat.choose (an + bn) an : ℝ) =
        2 * N * (Nat.choose (an + bn - 2) (an - 1) : ℝ) -
        4 * N * (Nat.choose (an + bn - 3) (an - 2) : ℝ) := by
      have h1 : (F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 1 (by omega)) -
          F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 0 (by omega))) *
          (Nat.choose (an + bn) an : ℝ) = 2 * N * (Nat.choose (an + bn - 2) (an - 1) : ℝ) := by
        simpa [F, N, an, bn] using hd0
      have h2 : (F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 1 (by omega)) -
          F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 0 (by omega))) *
          (Nat.choose (an + bn) an : ℝ) = 2 * N * 2 * (Nat.choose (an + bn - 3) (an - 2) : ℝ) := by
        simpa [F, N, an, bn] using hd1
      linarith
    apply mul_right_cancel₀ hch_ne
    rw [hcomb]
    have hch1 : (Nat.choose (an + bn - 2) (an - 1) : ℝ) =
        (Nat.choose (an + bn) an : ℝ) * a * b / (s * (s - 1)) := by
      dsimp only [a, b, s]; rw [eq_div_iff (mul_ne_zero hs0 hs1)]; linarith
    have hch2 : (Nat.choose (an + bn - 3) (an - 2) : ℝ) =
        (Nat.choose (an + bn) an : ℝ) * a * (a - 1) * b / (s * (s - 1) * (s - 2)) := by
      dsimp only [a, b, s]; rw [eq_div_iff (mul_ne_zero (mul_ne_zero hs0 hs1) hs2)]; linarith
    rw [hch1, hch2]
    field_simp [hs0, hs1, hs2]
    ring
  · -- E(0, 1)
    intro hb3
    have hd0 := F_fVec_diff_q (hsum := hsum) A B hAB 0 1 (by omega) (by omega)
    have hd1 := F_fVec_diff_q (hsum := hsum) A B hAB 1 1 (by omega) (by omega)
    have hr0 := hratio 3 1 (by omega) (by omega) (by omega) (by omega)
    have hr1 := hratio 4 2 (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.reduceSub, Nat.sub_sub, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
      mul_one] at hd0 hd1 hr0 hr1
    rw [hdesc3 (an + bn) (by omega), hdesc1 an, hdesc2 bn (by omega), Nat.cast_add] at hr0
    rw [hdesc4 (an + bn) (by omega), hdesc2 an (by omega), hdesc2 bn (by omega), Nat.cast_add] at hr1
    have hcomb : (F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 2 (by omega)) +
        F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 1 (by omega)) -
        F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 1 (by omega)) -
        F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 2 (by omega))) *
        (Nat.choose (an + bn) an : ℝ) =
        2 * N * (Nat.choose (an + bn - 3) (an - 1) : ℝ) -
        6 * N * (Nat.choose (an + bn - 4) (an - 2) : ℝ) := by
      have h1 : (F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 2 (by omega)) -
          F (blockElem L hsum A 0 (by omega)) (blockElem L hsum B 1 (by omega))) *
          (Nat.choose (an + bn) an : ℝ) = 2 * N * (Nat.choose (an + bn - 3) (an - 1) : ℝ) := by
        simpa [F, N, an, bn] using hd0
      have h2 : (F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 2 (by omega)) -
          F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 1 (by omega))) *
          (Nat.choose (an + bn) an : ℝ) = 2 * N * 3 * (Nat.choose (an + bn - 4) (an - 2) : ℝ) := by
        simpa [F, N, an, bn] using hd1
      linarith
    apply mul_right_cancel₀ hch_ne
    rw [hcomb]
    have hch1 : (Nat.choose (an + bn - 3) (an - 1) : ℝ) =
        (Nat.choose (an + bn) an : ℝ) * a * b * (b - 1) / (s * (s - 1) * (s - 2)) := by
      dsimp only [a, b, s]; rw [eq_div_iff (mul_ne_zero (mul_ne_zero hs0 hs1) hs2)]; linarith
    have hch2 : (Nat.choose (an + bn - 4) (an - 2) : ℝ) =
        (Nat.choose (an + bn) an : ℝ) * a * (a - 1) * b * (b - 1) / (s * (s - 1) * (s - 2) * (s - 3)) := by
      dsimp only [a, b, s]; rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hs2) hs3)]; linarith
    rw [hch1, hch2]
    field_simp [hs0, hs1, hs2, hs3]
    ring
  · -- E(1, 0)
    intro ha3
    have hd0 := F_fVec_diff_q (hsum := hsum) A B hAB 1 0 (by omega) (by omega)
    have hd1 := F_fVec_diff_q (hsum := hsum) A B hAB 2 0 (by omega) (by omega)
    have hr0 := hratio 3 2 (by omega) (by omega) (by omega) (by omega)
    have hr1 := hratio 4 3 (by omega) (by omega) (by omega) (by omega)
    have hch32 : Nat.choose 3 2 = 3 := by decide
    simp only [Nat.reduceSub, Nat.sub_sub, Nat.choose_one_right, hch32, Nat.cast_ofNat] at hd0 hd1 hr0 hr1
    rw [hdesc3 (an + bn) (by omega), hdesc2 an (by omega), hdesc1 bn, Nat.cast_add] at hr0
    rw [hdesc4 (an + bn) (by omega), hdesc3 an (by omega), hdesc1 bn, Nat.cast_add] at hr1
    have hcomb : (F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 1 (by omega)) +
        F (blockElem L hsum A 2 (by omega)) (blockElem L hsum B 0 (by omega)) -
        F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 0 (by omega)) -
        F (blockElem L hsum A 2 (by omega)) (blockElem L hsum B 1 (by omega))) *
        (Nat.choose (an + bn) an : ℝ) =
        4 * N * (Nat.choose (an + bn - 3) (an - 2) : ℝ) -
        6 * N * (Nat.choose (an + bn - 4) (an - 3) : ℝ) := by
      have h1 : (F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 1 (by omega)) -
          F (blockElem L hsum A 1 (by omega)) (blockElem L hsum B 0 (by omega))) *
          (Nat.choose (an + bn) an : ℝ) = 2 * N * 2 * (Nat.choose (an + bn - 3) (an - 2) : ℝ) := by
        simpa [F, N, an, bn] using hd0
      have h2 : (F (blockElem L hsum A 2 (by omega)) (blockElem L hsum B 1 (by omega)) -
          F (blockElem L hsum A 2 (by omega)) (blockElem L hsum B 0 (by omega))) *
          (Nat.choose (an + bn) an : ℝ) = 2 * N * 3 * (Nat.choose (an + bn - 4) (an - 3) : ℝ) := by
        simpa [F, N, an, bn] using hd1
      linarith
    apply mul_right_cancel₀ hch_ne
    rw [hcomb]
    have hch1 : (Nat.choose (an + bn - 3) (an - 2) : ℝ) =
        (Nat.choose (an + bn) an : ℝ) * a * (a - 1) * b / (s * (s - 1) * (s - 2)) := by
      dsimp only [a, b, s]; rw [eq_div_iff (mul_ne_zero (mul_ne_zero hs0 hs1) hs2)]; linarith
    have hch2 : (Nat.choose (an + bn - 4) (an - 3) : ℝ) =
        (Nat.choose (an + bn) an : ℝ) * a * (a - 1) * (a - 2) * b / (s * (s - 1) * (s - 2) * (s - 3)) := by
      dsimp only [a, b, s]; rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hs2) hs3)]; linarith
    rw [hch1, hch2]
    field_simp [hs0, hs1, hs2, hs3]
    ring

lemma labeledWord_size_two_gap_cancel {n : ℕ} (hn5 : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (F : Fin n → Fin n → ℝ) (hF_skew : ∀ x y : Fin n, F y x = -F x y) :
    let Φ : LabeledWord L hsum → ℝ := fun s =>
      F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩) +
      F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
      F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
      F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩)
    let Sdiff : Finset (LabeledWord L hsum) := Finset.univ.filter (fun s =>
      blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) ∧
      blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) ∧
      blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) ≠ blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩))
    ∑ s ∈ Sdiff.filter (fun s =>
      ¬ (blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) ∨
         blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩))), Φ s = 0 := by
  intro Φ Sdiff
  set T := Sdiff.filter (fun s =>
    ¬ (blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) ∨
       blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩)))
  let σ : Equiv.Perm (Fin n) :=
    Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨3, by omega⟩ * Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨4, by omega⟩
  have hσ0 : σ ⟨0, by omega⟩ = ⟨3, by omega⟩ := by
    simp only [σ, Equiv.Perm.mul_apply]
    have hi : Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    rw [hi, Equiv.swap_apply_left]
  have hσ3 : σ ⟨3, by omega⟩ = ⟨0, by omega⟩ := by
    simp only [σ, Equiv.Perm.mul_apply]
    have hi : Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨3, by omega⟩ = ⟨3, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    rw [hi, Equiv.swap_apply_right]
  have hσ1 : σ ⟨1, by omega⟩ = ⟨4, by omega⟩ := by
    simp only [σ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have hσ4 : σ ⟨4, by omega⟩ = ⟨1, by omega⟩ := by
    simp only [σ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have hσ2 : σ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    simp only [σ, Equiv.Perm.mul_apply]
    have hi : Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨2, by omega⟩ = ⟨2, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    rw [hi]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have hσ_ge5 : ∀ k : Fin n, 5 ≤ k.val → σ k = k := by
    intro k hk
    simp only [σ, Equiv.Perm.mul_apply]
    have hi : Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨4, by omega⟩ k = k :=
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    rw [hi]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
  have hσ_val : ∀ k : Fin n, (σ k).val =
      if k.val = 0 then 3 else if k.val = 1 then 4 else if k.val = 2 then 2
      else if k.val = 3 then 0 else if k.val = 4 then 1 else k.val := by
    intro k
    by_cases k0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext k0, hσ0]; simp
    · by_cases k1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext k1, hσ1]; simp
      · by_cases k2 : k.val = 2
        · rw [show k = ⟨2, by omega⟩ from Fin.ext k2, hσ2]; simp
        · by_cases k3 : k.val = 3
          · rw [show k = ⟨3, by omega⟩ from Fin.ext k3, hσ3]; simp
          · by_cases k4 : k.val = 4
            · rw [show k = ⟨4, by omega⟩ from Fin.ext k4, hσ4]; simp
            · rw [hσ_ge5 k (by omega)]; simp [k0, k1, k2, k3, k4]
  have hσ_sq : σ * σ = 1 := by
    ext k; simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases k0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext k0, hσ0, hσ3]
    · by_cases k1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext k1, hσ1, hσ4]
      · by_cases k2 : k.val = 2
        · rw [show k = ⟨2, by omega⟩ from Fin.ext k2, hσ2, hσ2]
        · by_cases k3 : k.val = 3
          · rw [show k = ⟨3, by omega⟩ from Fin.ext k3, hσ3, hσ0]
          · by_cases k4 : k.val = 4
            · rw [show k = ⟨4, by omega⟩ from Fin.ext k4, hσ4, hσ1]
            · rw [hσ_ge5 k (by omega), hσ_ge5 k (by omega)]
  have hσ_inv : σ⁻¹ = σ := by
    have : σ⁻¹ * (σ * σ) = σ⁻¹ * 1 := congrArg (σ⁻¹ * ·) hσ_sq
    simpa [mul_assoc] using this.symm
  let actT (s : LabeledWord L hsum) (hs : s ∈ T) : LabeledWord L hsum :=
    ⟨σ * s.1, by
      have hsD := (Finset.mem_filter.mp hs).1
      have hnot2 := (Finset.mem_filter.mp hs).2
      have ⟨h01, h34, hneAB⟩ := (Finset.mem_filter.mp hsD).2
      intro x y hblk hxy
      have hsxy : (s.1 x).val < (s.1 y).val := s.2 x y hblk hxy
      have hblk_ne : ∀ u v : Fin n, blockOf L hsum u = blockOf L hsum v →
          ¬ ((s.1 u).val ≤ 1 ∧ 2 ≤ (s.1 v).val ∧ (s.1 v).val ≤ 4) ∧
          ¬ ((s.1 u).val = 2 ∧ 3 ≤ (s.1 v).val ∧ (s.1 v).val ≤ 4) := by
        intro u v huv
        constructor
        · rintro ⟨hu, hv1, hv2⟩
          have hbu : blockOf L hsum u = blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) := by
            have : (s.1 u).val = 0 ∨ (s.1 u).val = 1 := by omega
            rcases this with h | h
            · rw [← perm_inv_apply_self s.1 u, show s.1 u = ⟨0, by omega⟩ from Fin.ext h]
            · rw [← perm_inv_apply_self s.1 u, show s.1 u = ⟨1, by omega⟩ from Fin.ext h, h01]
          have : (s.1 v).val = 2 ∨ (s.1 v).val = 3 ∨ (s.1 v).val = 4 := by omega
          rcases this with h | h | h
          · apply hnot2; left
            rw [← show s.1 v = ⟨2, by omega⟩ from Fin.ext h, perm_inv_apply_self, ← huv, hbu]
          · apply hneAB; rw [← hbu, huv, ← perm_inv_apply_self s.1 v, show s.1 v = ⟨3, by omega⟩ from Fin.ext h]
          · apply hneAB; rw [← hbu, huv, ← perm_inv_apply_self s.1 v, show s.1 v = ⟨4, by omega⟩ from Fin.ext h, ← h34]
        · rintro ⟨hu, hv1, hv2⟩
          have hbu : blockOf L hsum u = blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) := by
            rw [← perm_inv_apply_self s.1 u, show s.1 u = ⟨2, by omega⟩ from Fin.ext hu]
          have : (s.1 v).val = 3 ∨ (s.1 v).val = 4 := by omega
          rcases this with h | h
          · apply hnot2; right
            rw [← hbu, huv, ← perm_inv_apply_self s.1 v, show s.1 v = ⟨3, by omega⟩ from Fin.ext h]
          · apply hnot2; right
            rw [← hbu, huv, ← perm_inv_apply_self s.1 v, show s.1 v = ⟨4, by omega⟩ from Fin.ext h, ← h34]
      have hnc := hblk_ne x y hblk
      change (σ (s.1 x)).val < (σ (s.1 y)).val
      rw [hσ_val, hσ_val]
      split_ifs <;> omega⟩
  have hsum_neg : ∑ s ∈ T, Φ s = ∑ s ∈ T, (-Φ s) := by
    refine Finset.sum_bij (fun s hs => actT s hs) ?_ ?_ ?_ ?_
    · intro s hs
      have hsD := (Finset.mem_filter.mp hs).1
      have hnot2 := (Finset.mem_filter.mp hs).2
      have ⟨h01, h34, hneAB⟩ := (Finset.mem_filter.mp hsD).2
      have hinv : (σ * s.1)⁻¹ = s.1⁻¹ * σ := by rw [mul_inv_rev, hσ_inv]
      simp only [T, Sdiff, Finset.mem_filter, Finset.mem_univ, true_and, actT,
        hinv, Equiv.Perm.mul_apply, hσ0, hσ1, hσ2, hσ3, hσ4]
      exact ⟨⟨h34, h01, hneAB.symm⟩, by tauto⟩
    · intro s₁ _ s₂ _ h; exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
    · intro t ht
      have hmem : actT t ht ∈ T := by
        have htD := (Finset.mem_filter.mp ht).1
        have hnot2 := (Finset.mem_filter.mp ht).2
        have ⟨h01, h34, hneAB⟩ := (Finset.mem_filter.mp htD).2
        have hinv : (σ * t.1)⁻¹ = t.1⁻¹ * σ := by rw [mul_inv_rev, hσ_inv]
        simp only [T, Sdiff, Finset.mem_filter, Finset.mem_univ, true_and, actT,
          hinv, Equiv.Perm.mul_apply, hσ0, hσ1, hσ2, hσ3, hσ4]
        exact ⟨⟨h34, h01, hneAB.symm⟩, by tauto⟩
      refine ⟨actT t ht, hmem, ?_⟩
      apply Subtype.ext; change σ * (σ * t.1) = t.1; rw [← mul_assoc, hσ_sq, one_mul]
    · intro s hs
      have hinv : (σ * s.1)⁻¹ = s.1⁻¹ * σ := by rw [mul_inv_rev, hσ_inv]
      dsimp only [Φ, actT]
      simp only [hinv, Equiv.Perm.mul_apply, hσ0, hσ1, hσ3, hσ4]
      rw [hF_skew (s.1⁻¹ ⟨3, by omega⟩) (s.1⁻¹ ⟨1, by omega⟩),
        hF_skew (s.1⁻¹ ⟨4, by omega⟩) (s.1⁻¹ ⟨0, by omega⟩),
        hF_skew (s.1⁻¹ ⟨3, by omega⟩) (s.1⁻¹ ⟨0, by omega⟩),
        hF_skew (s.1⁻¹ ⟨4, by omega⟩) (s.1⁻¹ ⟨1, by omega⟩)]
      ring
  rw [Finset.sum_neg_distrib] at hsum_neg; linarith

lemma labeledWord_W32_eval {n : ℕ} (hn5 : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (s : LabeledWord L hsum)
    (h0 : blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A)
    (h1 : blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A)
    (h2 : blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = A)
    (h3 : blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B)
    (h4 : blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B) :
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 x) (t.1 y)
    2 ≤ L[A.val] ∧ 2 ≤ L[B.val] ∧
    F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩) +
    F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
    F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
    F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩) =
      (Fintype.card (LabeledWord L hsum) : ℝ) *
      (2 * (L[A.val] : ℝ) * (L[B.val] : ℝ) * ((L[B.val] : ℝ) - (L[A.val] : ℝ)) /
        (((L[A.val] : ℝ) + (L[B.val] : ℝ)) * (((L[A.val] : ℝ) + (L[B.val] : ℝ)) - 1) *
          (((L[A.val] : ℝ) + (L[B.val] : ℝ)) - 2))) := by
  intro F
  have ha3 : 3 ≤ L[A.val] := by
    have hsub : ({s.1⁻¹ ⟨0, by omega⟩, s.1⁻¹ ⟨1, by omega⟩, s.1⁻¹ ⟨2, by omega⟩} : Finset (Fin n)) ⊆
        refBlock L hsum A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hle := Finset.card_le_card hsub; rw [card_refBlock] at hle
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton] at hle
    omega
  have hb2 : 2 ≤ L[B.val] := by
    have hsub : ({s.1⁻¹ ⟨3, by omega⟩, s.1⁻¹ ⟨4, by omega⟩} : Finset (Fin n)) ⊆ refBlock L hsum B := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
    have hle := Finset.card_le_card hsub; rw [card_refBlock] at hle
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton] at hle; omega
  have hfix := labeledWord_prefix_32_fix hn5 A B hAB ha3 hb2 s h0 h1 h2 h3 h4
  have ha0 : s.1⁻¹ ⟨0, by omega⟩ = blockElem L hsum A 0 (by omega) := by
    rw [← hfix.1, perm_inv_apply_self]
  have ha1 : s.1⁻¹ ⟨1, by omega⟩ = blockElem L hsum A 1 (by omega) := by
    rw [← hfix.2.1, perm_inv_apply_self]
  have hb0 : s.1⁻¹ ⟨3, by omega⟩ = blockElem L hsum B 0 (by omega) := by
    rw [← hfix.2.2.2.1, perm_inv_apply_self]
  have hb1 : s.1⁻¹ ⟨4, by omega⟩ = blockElem L hsum B 1 (by omega) := by
    rw [← hfix.2.2.2.2, perm_inv_apply_self]
  refine ⟨by omega, hb2, ?_⟩
  rw [ha0, ha1, hb0, hb1]
  exact (F_fVec_contrasts (hsum := hsum) A B hAB (by omega) hb2).1

lemma labeledWord_W23_eval {n : ℕ} (hn5 : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) (s : LabeledWord L hsum)
    (h0 : blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A)
    (h1 : blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A)
    (h2 : blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = B)
    (h3 : blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B)
    (h4 : blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B) :
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 x) (t.1 y)
    2 ≤ L[A.val] ∧ 3 ≤ L[B.val] ∧
    F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩) +
    F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
    F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
    F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩) =
      (Fintype.card (LabeledWord L hsum) : ℝ) *
      (2 * (L[A.val] : ℝ) * (L[B.val] : ℝ) * ((L[B.val] : ℝ) - 1) * ((L[B.val] : ℝ) - 2 * (L[A.val] : ℝ)) /
        (((L[A.val] : ℝ) + (L[B.val] : ℝ)) * (((L[A.val] : ℝ) + (L[B.val] : ℝ)) - 1) *
          (((L[A.val] : ℝ) + (L[B.val] : ℝ)) - 2) * (((L[A.val] : ℝ) + (L[B.val] : ℝ)) - 3))) := by
  intro F
  have ha2 : 2 ≤ L[A.val] := by
    have hsub : ({s.1⁻¹ ⟨0, by omega⟩, s.1⁻¹ ⟨1, by omega⟩} : Finset (Fin n)) ⊆ refBlock L hsum A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have hle := Finset.card_le_card hsub; rw [card_refBlock] at hle
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton] at hle; omega
  have hb3 : 3 ≤ L[B.val] := by
    have hsub : ({s.1⁻¹ ⟨2, by omega⟩, s.1⁻¹ ⟨3, by omega⟩, s.1⁻¹ ⟨4, by omega⟩} : Finset (Fin n)) ⊆
        refBlock L hsum B := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
    have hle := Finset.card_le_card hsub; rw [card_refBlock] at hle
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton] at hle; omega
  have hlt_inv : ∀ (u v : Fin n), blockOf L hsum (s.1⁻¹ u) = blockOf L hsum (s.1⁻¹ v) → u < v →
      s.1⁻¹ u < s.1⁻¹ v := by
    intro u v hbuv huv; by_contra hle; push Not at hle
    have hgt : s.1⁻¹ v < s.1⁻¹ u := lt_of_le_of_ne hle (fun h => (ne_of_lt huv) (s.1⁻¹.injective h.symm))
    have := s.2 _ _ hbuv.symm hgt; simp only [perm_apply_inv_self] at this; exact not_lt_of_gt this huv
  have hA_min : s.1⁻¹ ⟨0, by omega⟩ = blockElem L hsum A 0 (by omega) ∧
      s.1⁻¹ ⟨1, by omega⟩ = blockElem L hsum A 1 (by omega) := by
    let eA := Finset.orderIsoOfFin (refBlock L hsum A) (card_refBlock L hsum A)
    have hm0 : s.1⁻¹ ⟨0, by omega⟩ ∈ refBlock L hsum A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    have hm1 : s.1⁻¹ ⟨1, by omega⟩ ∈ refBlock L hsum A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    let r0 := eA.symm ⟨s.1⁻¹ ⟨0, by omega⟩, hm0⟩
    let r1 := eA.symm ⟨s.1⁻¹ ⟨1, by omega⟩, hm1⟩
    have hr01 : r0 < r1 := eA.symm.strictMono (hlt_inv _ _ (h0.trans h1.symm) (by simp))
    have hr1_le : r1.val ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hmem : ∀ k : Fin L[A.val], k < r1 → k = r0 := by
        intro k hk; by_contra hne
        have hlt_x : (eA k).1 < s.1⁻¹ ⟨1, by omega⟩ := by
          have h : (eA k).1 < (eA r1).1 := eA.strictMono hk
          simpa [r1] using h
        have hbx : blockOf L hsum (eA k).1 = A := (Finset.mem_filter.mp (eA k).2).2
        have hlt_s : s.1 (eA k).1 < ⟨1, by omega⟩ := by
          have := s.2 _ _ (hbx.trans h1.symm) hlt_x; simpa only [perm_apply_inv_self] using this
        have hx0 : s.1 (eA k).1 = ⟨0, by omega⟩ := Fin.ext (by show (s.1 (eA k).1).val = 0; have : (s.1 (eA k).1).val < 1 := hlt_s; omega)
        have hxeq : (eA k).1 = s.1⁻¹ ⟨0, by omega⟩ := by rw [← hx0, perm_inv_apply_self]
        exact hne (eA.injective (Subtype.ext (hxeq.trans (congrArg Subtype.val (eA.apply_symm_apply ⟨s.1⁻¹ ⟨0, by omega⟩, hm0⟩)).symm)))
      have e0 := congrArg Fin.val (hmem ⟨0, by omega⟩ (by show 0 < r1.val; omega))
      have e1 := congrArg Fin.val (hmem ⟨1, by omega⟩ (by show 1 < r1.val; omega))
      dsimp only at e0 e1; omega
    have hr0_eq : r0 = ⟨0, by omega⟩ := Fin.ext (by show r0.val = 0; have : r0.val < r1.val := hr01; omega)
    have hr1_eq : r1 = ⟨1, by omega⟩ := Fin.ext (by show r1.val = 1; have : r0.val < r1.val := hr01; omega)
    exact ⟨by have := congrArg (fun k => (eA k).1) hr0_eq; simpa [blockElem, r0, eA] using this,
      by have := congrArg (fun k => (eA k).1) hr1_eq; simpa [blockElem, r1, eA] using this⟩
  have hB_min : s.1⁻¹ ⟨3, by omega⟩ = blockElem L hsum B 1 (by omega) ∧
      s.1⁻¹ ⟨4, by omega⟩ = blockElem L hsum B 2 (by omega) := by
    let eB := Finset.orderIsoOfFin (refBlock L hsum B) (card_refBlock L hsum B)
    have hm2 : s.1⁻¹ ⟨2, by omega⟩ ∈ refBlock L hsum B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hm3 : s.1⁻¹ ⟨3, by omega⟩ ∈ refBlock L hsum B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
    have hm4 : s.1⁻¹ ⟨4, by omega⟩ ∈ refBlock L hsum B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
    let q0 := eB.symm ⟨s.1⁻¹ ⟨2, by omega⟩, hm2⟩
    let q1 := eB.symm ⟨s.1⁻¹ ⟨3, by omega⟩, hm3⟩
    let q2 := eB.symm ⟨s.1⁻¹ ⟨4, by omega⟩, hm4⟩
    have hq01 : q0 < q1 := eB.symm.strictMono (hlt_inv _ _ (h2.trans h3.symm) (by simp))
    have hq12 : q1 < q2 := eB.symm.strictMono (hlt_inv _ _ (h3.trans h4.symm) (by simp))
    have hq2_le : q2.val ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hmem : ∀ k : Fin L[B.val], k < q2 → k = q0 ∨ k = q1 := by
        intro k hk; by_contra hnot; push Not at hnot
        have hlt_x : (eB k).1 < s.1⁻¹ ⟨4, by omega⟩ := by
          have h : (eB k).1 < (eB q2).1 := eB.strictMono hk
          simpa [q2] using h
        have hbx : blockOf L hsum (eB k).1 = B := (Finset.mem_filter.mp (eB k).2).2
        have hlt_s : s.1 (eB k).1 < ⟨4, by omega⟩ := by
          have := s.2 _ _ (hbx.trans h4.symm) hlt_x; simpa only [perm_apply_inv_self] using this
        have hn0 : (s.1 (eB k).1).val ≠ 0 := Fin.val_ne_of_ne (fun (h : s.1 (eB k).1 = ⟨0, by omega⟩) => hAB (h0.symm.trans (by rw [← h, perm_inv_apply_self, hbx])))
        have hn1 : (s.1 (eB k).1).val ≠ 1 := Fin.val_ne_of_ne (fun (h : s.1 (eB k).1 = ⟨1, by omega⟩) => hAB (h1.symm.trans (by rw [← h, perm_inv_apply_self, hbx])))
        have hval : (s.1 (eB k).1).val = 2 ∨ (s.1 (eB k).1).val = 3 := by
          have : (s.1 (eB k).1).val < 4 := hlt_s; omega
        rcases hval with h | h
        · have hxeq : (eB k).1 = s.1⁻¹ ⟨2, by omega⟩ := by
            rw [← show s.1 (eB k).1 = ⟨2, by omega⟩ from Fin.ext h, perm_inv_apply_self]
          exact hnot.1 (eB.injective (Subtype.ext (hxeq.trans (congrArg Subtype.val (eB.apply_symm_apply ⟨s.1⁻¹ ⟨2, by omega⟩, hm2⟩)).symm)))
        · have hxeq : (eB k).1 = s.1⁻¹ ⟨3, by omega⟩ := by
            rw [← show s.1 (eB k).1 = ⟨3, by omega⟩ from Fin.ext h, perm_inv_apply_self]
          exact hnot.2 (eB.injective (Subtype.ext (hxeq.trans (congrArg Subtype.val (eB.apply_symm_apply ⟨s.1⁻¹ ⟨3, by omega⟩, hm3⟩)).symm)))
      rcases hmem ⟨0, by omega⟩ (by show 0 < q2.val; omega) with e0 | e0 <;>
      rcases hmem ⟨1, by omega⟩ (by show 1 < q2.val; omega) with e1 | e1 <;>
      rcases hmem ⟨2, by omega⟩ (by show 2 < q2.val; omega) with e2 | e2
      all_goals (have := congrArg Fin.val e0; have := congrArg Fin.val e1; have := congrArg Fin.val e2; dsimp only at *; omega)
    have hq1_eq : q1 = ⟨1, by omega⟩ := Fin.ext (by show q1.val = 1; have : q0.val < q1.val := hq01; have : q1.val < q2.val := hq12; omega)
    have hq2_eq : q2 = ⟨2, by omega⟩ := Fin.ext (by show q2.val = 2; have : q0.val < q1.val := hq01; have : q1.val < q2.val := hq12; omega)
    exact ⟨by have := congrArg (fun k => (eB k).1) hq1_eq; simpa [blockElem, q1, eB] using this,
      by have := congrArg (fun k => (eB k).1) hq2_eq; simpa [blockElem, q2, eB] using this⟩
  refine ⟨ha2, hb3, ?_⟩
  rw [hA_min.1, hA_min.2, hB_min.1, hB_min.2]
  exact (F_fVec_contrasts (hsum := hsum) A B hAB ha2 (by omega)).2.1 hb3

lemma labeledWord_size_two_pairSum_neg {n : ℕ} (hn5 : 5 ≤ n) {L : List ℕ} {hsum : L.sum = n}
    (A B : Fin L.length) (hAB : A ≠ B) :
    let F : Fin n → Fin n → ℝ := fun x y =>
      ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 x) (t.1 y)
    let Φ : LabeledWord L hsum → ℝ := fun s =>
      F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩) +
      F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
      F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
      F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩)
    let W32 (X Y : Fin L.length) : Finset (LabeledWord L hsum) :=
      Finset.univ.filter (fun s =>
        blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = X ∧
        blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = X ∧
        blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = X ∧
        blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = Y ∧
        blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = Y)
    let W23 (X Y : Fin L.length) : Finset (LabeledWord L hsum) :=
      Finset.univ.filter (fun s =>
        blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = X ∧
        blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = X ∧
        blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = Y ∧
        blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = Y ∧
        blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = Y)
    let ps : ℝ := (∑ s ∈ W32 A B, Φ s) + (∑ s ∈ W23 A B, Φ s) + (∑ s ∈ W32 B A, Φ s) + (∑ s ∈ W23 B A, Φ s)
    ps ≤ 0 ∧ (3 ≤ L[A.val] → 2 ≤ L[B.val] → ps < 0) := by
  intro F Φ W32 W23 ps
  have hPhi_W32 : ∀ (X Y : Fin L.length) (_ : X ≠ Y) (s : LabeledWord L hsum), s ∈ W32 X Y →
      2 ≤ L[X.val] ∧ 2 ≤ L[Y.val] ∧
      Φ s = (Fintype.card (LabeledWord L hsum) : ℝ) *
        (2 * (L[X.val] : ℝ) * (L[Y.val] : ℝ) * ((L[Y.val] : ℝ) - (L[X.val] : ℝ)) /
          (((L[X.val] : ℝ) + (L[Y.val] : ℝ)) * (((L[X.val] : ℝ) + (L[Y.val] : ℝ)) - 1) *
            (((L[X.val] : ℝ) + (L[Y.val] : ℝ)) - 2))) := fun X Y hXY s hs => by
    have ⟨h0, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hs).2
    exact labeledWord_W32_eval (hsum := hsum) hn5 X Y hXY s h0 h1 h2 h3 h4
  have hPhi_W23 : ∀ (X Y : Fin L.length) (_ : X ≠ Y) (s : LabeledWord L hsum), s ∈ W23 X Y →
      2 ≤ L[X.val] ∧ 3 ≤ L[Y.val] ∧
      Φ s = (Fintype.card (LabeledWord L hsum) : ℝ) *
        (2 * (L[X.val] : ℝ) * (L[Y.val] : ℝ) * ((L[Y.val] : ℝ) - 1) * ((L[Y.val] : ℝ) - 2 * (L[X.val] : ℝ)) /
          (((L[X.val] : ℝ) + (L[Y.val] : ℝ)) * (((L[X.val] : ℝ) + (L[Y.val] : ℝ)) - 1) *
            (((L[X.val] : ℝ) + (L[Y.val] : ℝ)) - 2) * (((L[X.val] : ℝ) + (L[Y.val] : ℝ)) - 3))) := fun X Y hXY s hs => by
    have ⟨h0, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hs).2
    exact labeledWord_W23_eval (hsum := hsum) hn5 X Y hXY s h0 h1 h2 h3 h4
  by_cases hge2 : 2 ≤ L[A.val] ∧ 2 ≤ L[B.val]
  · rcases hge2 with ⟨ha, hb⟩
    set a : ℝ := (L[A.val] : ℝ)
    set b : ℝ := (L[B.val] : ℝ)
    set s : ℝ := a + b
    set N : ℝ := (Fintype.card (LabeledWord L hsum) : ℝ)
    set denom : ℝ := ((Nat.factorial (L[A.val] - 2) * Nat.factorial (L[B.val] - 2) *
      ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val] : ℕ) : ℝ)
    have hdenom_pos : 0 < denom := by
      dsimp only [denom]
      have hpos : 0 < Nat.factorial (L[A.val] - 2) * Nat.factorial (L[B.val] - 2) *
          ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val] :=
        Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
      exact_mod_cast hpos
    have hN_pos : 0 < N := by
      dsimp only [N]
      have hm := card_labeledWord_mul_prod_fact L hsum
      have hpos : 0 < Fintype.card (LabeledWord L hsum) := by
        by_contra h0; push Not at h0
        have hzero : Fintype.card (LabeledWord L hsum) = 0 := by omega
        rw [hzero, zero_mul] at hm
        exact absurd hm.symm (Nat.factorial_ne_zero n)
      exact_mod_cast hpos
    have hfact_pos : (0 : ℝ) < (Nat.factorial (n - 5) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 5)
    have hc32AB : ((W32 A B).card : ℝ) = (a - 2) * (Nat.factorial (n - 5) : ℝ) / denom := by
      have hnat := card_labeledWord_prefix_32 (hsum := hsum) hn5 A B hAB ha hb
      have hR : ((W32 A B).card : ℝ) * denom = ((L[A.val] - 2 : ℕ) : ℝ) * (Nat.factorial (n - 5) : ℝ) := by
        dsimp only [denom, W32]; exact_mod_cast hnat
      rw [Nat.cast_sub ha] at hR; push_cast at hR
      rw [eq_div_iff hdenom_pos.ne']; exact hR
    have hc23AB : ((W23 A B).card : ℝ) = (b - 2) * (Nat.factorial (n - 5) : ℝ) / denom := by
      have hnat := card_labeledWord_prefix_23 (hsum := hsum) hn5 A B hAB ha hb
      have hR : ((W23 A B).card : ℝ) * denom = ((L[B.val] - 2 : ℕ) : ℝ) * (Nat.factorial (n - 5) : ℝ) := by
        dsimp only [denom, W23]; exact_mod_cast hnat
      rw [Nat.cast_sub hb] at hR; push_cast at hR
      rw [eq_div_iff hdenom_pos.ne']; exact hR
    have herase : (Finset.univ.erase B).erase A = (Finset.univ.erase A).erase B := by
      ext D; simp [and_comm]
    have hc32BA : ((W32 B A).card : ℝ) = (b - 2) * (Nat.factorial (n - 5) : ℝ) / denom := by
      have hnat := card_labeledWord_prefix_32 (hsum := hsum) hn5 B A hAB.symm hb ha
      rw [herase] at hnat
      have hR : ((W32 B A).card : ℝ) * denom = ((L[B.val] - 2 : ℕ) : ℝ) * (Nat.factorial (n - 5) : ℝ) := by
        have : (Nat.factorial (L[B.val] - 2) * Nat.factorial (L[A.val] - 2) *
            ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val] : ℕ) =
            (Nat.factorial (L[A.val] - 2) * Nat.factorial (L[B.val] - 2) *
            ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val] : ℕ) := by ring
        rw [this] at hnat; dsimp only [denom, W32]; exact_mod_cast hnat
      rw [Nat.cast_sub hb] at hR; push_cast at hR
      rw [eq_div_iff hdenom_pos.ne']; exact hR
    have hc23BA : ((W23 B A).card : ℝ) = (a - 2) * (Nat.factorial (n - 5) : ℝ) / denom := by
      have hnat := card_labeledWord_prefix_23 (hsum := hsum) hn5 B A hAB.symm hb ha
      rw [herase] at hnat
      have hR : ((W23 B A).card : ℝ) * denom = ((L[A.val] - 2 : ℕ) : ℝ) * (Nat.factorial (n - 5) : ℝ) := by
        have : (Nat.factorial (L[B.val] - 2) * Nat.factorial (L[A.val] - 2) *
            ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val] : ℕ) =
            (Nat.factorial (L[A.val] - 2) * Nat.factorial (L[B.val] - 2) *
            ∏ D ∈ (Finset.univ.erase A).erase B, Nat.factorial L[D.val] : ℕ) := by ring
        rw [this] at hnat; dsimp only [denom, W23]; exact_mod_cast hnat
      rw [Nat.cast_sub ha] at hR; push_cast at hR
      rw [eq_div_iff hdenom_pos.ne']; exact hR
    let E00 : ℝ := 2 * a * b * (b - a) / (s * (s - 1) * (s - 2))
    let E01 : ℝ := 2 * a * b * (b - 1) * (b - 2 * a) / (s * (s - 1) * (s - 2) * (s - 3))
    let E10 : ℝ := 2 * a * b * (a - 1) * (2 * b - a) / (s * (s - 1) * (s - 2) * (s - 3))
    have hS1 : ∑ w ∈ W32 A B, Φ w = ((W32 A B).card : ℝ) * (N * E00) := by
      rw [Finset.sum_congr rfl (fun w hw => (hPhi_W32 A B hAB w hw).2.2), Finset.sum_const, nsmul_eq_mul]
    have hS2 : ∑ w ∈ W23 A B, Φ w = ((W23 A B).card : ℝ) * (N * E01) := by
      rw [Finset.sum_congr rfl (fun w hw => (hPhi_W23 A B hAB w hw).2.2), Finset.sum_const, nsmul_eq_mul]
    have hS3 : ∑ w ∈ W32 B A, Φ w = ((W32 B A).card : ℝ) * (N * (-E00)) := by
      rw [Finset.sum_congr rfl (fun w hw => (hPhi_W32 B A hAB.symm w hw).2.2),
        Finset.sum_const, nsmul_eq_mul]
      dsimp only [E00, a, b, s]; ring
    have hS4 : ∑ w ∈ W23 B A, Φ w = ((W23 B A).card : ℝ) * (N * (-E10)) := by
      rw [Finset.sum_congr rfl (fun w hw => (hPhi_W23 B A hAB.symm w hw).2.2),
        Finset.sum_const, nsmul_eq_mul]
      dsimp only [E10, a, b, s]; ring
    have hps : ps = (N * (Nat.factorial (n - 5) : ℝ) / denom) *
        (((a - b) * E00 + (b - 2) * E01 - (a - 2) * E10)) := by
      dsimp only [ps]
      rw [hS1, hS2, hS3, hS4, hc32AB, hc23AB, hc32BA, hc23BA]
      ring
    have halg := size_two_hook_pair_contrib_formula ha hb
    dsimp only at halg
    rw [hps, halg]
    set x : ℝ := a - 2
    set y : ℝ := b - 2
    have haR : (2 : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast ha
    have hbR : (2 : ℝ) ≤ b := by dsimp only [b]; exact_mod_cast hb
    have hx0 : 0 ≤ x := sub_nonneg.mpr haR
    have hy0 : 0 ≤ y := sub_nonneg.mpr hbR
    have ha_pos : 0 < a := by linarith only [haR]
    have hb_pos : 0 < b := by linarith only [hbR]
    have hs_pos : 0 < s * (s - 1) * (s - 2) * (s - 3) := by
      have h1 : 0 < s := by dsimp only [s]; linarith only [haR, hbR]
      have h2 : 0 < s - 1 := by dsimp only [s]; linarith only [haR, hbR]
      have h3 : 0 < s - 2 := by dsimp only [s]; linarith only [haR, hbR]
      have h4 : 0 < s - 3 := by dsimp only [s]; linarith only [haR, hbR]
      exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4
    have hpref_pos : 0 < (N * (Nat.factorial (n - 5) : ℝ) / denom) *
        (2 * a * b / (s * (s - 1) * (s - 2) * (s - 3))) :=
      mul_pos (div_pos (mul_pos hN_pos hfact_pos) hdenom_pos)
        (div_pos (mul_pos (mul_pos (by norm_num) ha_pos) hb_pos) hs_pos)
    have hpoly_nn : 0 ≤ x * y * (x + y) + 2 * (x ^ 2 + y ^ 2 + x * y + x + y) :=
      add_nonneg (mul_nonneg (mul_nonneg hx0 hy0) (add_nonneg hx0 hy0))
        (mul_nonneg (by norm_num)
          (add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y))
            (mul_nonneg hx0 hy0)) hx0) hy0))
    refine ⟨?_, fun ha3 _ => ?_⟩
    · rw [neg_mul, mul_neg, ← mul_assoc]
      exact neg_nonpos.mpr (mul_nonneg hpref_pos.le hpoly_nn)
    · have hx1 : (1 : ℝ) ≤ x := by
        have h3 : (3 : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast ha3
        dsimp only [x]; linarith only [h3]
      have hpoly_pos : 0 < x * y * (x + y) + 2 * (x ^ 2 + y ^ 2 + x * y + x + y) := by
        have h1 : 0 ≤ x * y * (x + y) := mul_nonneg (mul_nonneg hx0 hy0) (add_nonneg hx0 hy0)
        have h2 : 0 ≤ x ^ 2 + y ^ 2 + x * y + y :=
          add_nonneg (add_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (mul_nonneg hx0 hy0)) hy0
        linarith only [h1, h2, hx1]
      rw [neg_mul, mul_neg, ← mul_assoc]
      exact neg_lt_zero.mpr (mul_pos hpref_pos hpoly_pos)
  · have h1 : W32 A B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro s hs
      have h := hPhi_W32 A B hAB s hs; exact hge2 ⟨h.1, h.2.1⟩
    have h2 : W23 A B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro s hs
      have h := hPhi_W23 A B hAB s hs; exact hge2 ⟨h.1, by omega⟩
    have h3 : W32 B A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro s hs
      have h := hPhi_W32 B A hAB.symm s hs; exact hge2 ⟨h.2.1, h.1⟩
    have h4 : W23 B A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro s hs
      have h := hPhi_W23 B A hAB.symm s hs; exact hge2 ⟨by omega, h.1⟩
    have hps0 : ps = 0 := by simp [ps, h1, h2, h3, h4]
    exact ⟨le_of_eq hps0, fun ha3 hb2 => absurd ⟨by omega, hb2⟩ hge2⟩

/-- Section 2.3: The size-two hook `(2, 1^{n-2})` fails to commute with every mixed partition `gam`
on `W_n` (subset of `V^-`), and hence on `rhoOrd n` and in `ℂ[S_n]`. -/
theorem noncomm_size_two_hook_of_mixed {n : ℕ} (gam : Nat.Partition n) (hmix : IsMixed gam) :
    evalRep (rhoPair n (-1) (by norm_num)) (nu ℝ (hookPartition n 2 (by omega)
        (by
          have h := (isMixed_iff_parts gam).mp hmix
          have hsum := sortedParts_sum gam
          match hL : sortedParts gam with
          | [] => simp [part1, hL] at h
          | [_] => simp [part2, hL] at h
          | x :: y :: rest =>
            simp only [part1, part2, hL, List.getD_cons_zero, List.getD_cons_succ] at h
            simp only [hL, List.sum_cons] at hsum; omega))) *
      evalRep (rhoPair n (-1) (by norm_num)) (nu ℝ gam) ≠
    evalRep (rhoPair n (-1) (by norm_num)) (nu ℝ gam) *
      evalRep (rhoPair n (-1) (by norm_num)) (nu ℝ (hookPartition n 2 (by omega)
        (by
          have h := (isMixed_iff_parts gam).mp hmix
          have hsum := sortedParts_sum gam
          match hL : sortedParts gam with
          | [] => simp [part1, hL] at h
          | [_] => simp [part2, hL] at h
          | x :: y :: rest =>
            simp only [part1, part2, hL, List.getD_cons_zero, List.getD_cons_succ] at h
            simp only [hL, List.sum_cons] at hsum; omega))) := by
  have h12 := (isMixed_iff_parts gam).mp hmix
  set L := sortedParts gam
  set hsum := sortedParts_sum gam
  have hLlen : 2 ≤ L.length ∧ 3 ≤ L[0]?.getD 0 ∧ 2 ≤ L[1]?.getD 0 ∧ 5 ≤ n := by
    match hL : L with
    | [] => simp [part1, L, hL] at h12
    | [_] => simp [part2, L, hL] at h12
    | x :: y :: rest =>
      have h1 : 3 ≤ x := by simpa [part1, L, hL] using h12.1
      have h2 : 2 ≤ y := by simpa [part2, L, hL] using h12.2
      have hsum' : x + y + rest.sum = n := by
        have hLsum : L.sum = n := hsum
        rw [hL] at hLsum; simpa [add_assoc] using hLsum
      simp only [List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      omega
  have hn5 : 5 ≤ n := hLlen.2.2.2
  intro hcomm
  -- Step 1: Commutation on V^- forces A_gam (gVec n) = c • gVec n via hook_W_eigenspace_simple!
  let lam := hookPartition n 2 (by omega) (by omega)
  have hAgW : isInW (A_op n (-1) (by norm_num) gam (gVec n)) :=
    evalRep_preserves_W _ (projW_mem_W (by omega) _)
  have hAw_eig : A_op n (-1) (by norm_num) lam (gVec n) = (muW n (n - 2) : ℝ) • gVec n := by
    unfold A_op
    rw [nu_hook_eq_R_hook ℝ (by omega) (by omega)]
    exact hook_W_eig_gVec n (by omega) (n - 2) (by omega)
  have hAgw_eig : A_op n (-1) (by norm_num) lam (A_op n (-1) (by norm_num) gam (gVec n)) =
      (muW n (n - 2) : ℝ) • A_op n (-1) (by norm_num) gam (gVec n) := by
    have h1 : (evalRep (rhoPair n (-1) (by norm_num)) (nu ℝ lam) *
        evalRep (rhoPair n (-1) (by norm_num)) (nu ℝ gam)) (gVec n) =
        (evalRep (rhoPair n (-1) (by norm_num)) (nu ℝ gam) *
        evalRep (rhoPair n (-1) (by norm_num)) (nu ℝ lam)) (gVec n) := by rw [hcomm]
    simp only [mul_apply_eq_comp] at h1
    change A_op n (-1) (by norm_num) lam (A_op n (-1) (by norm_num) gam (gVec n)) =
      A_op n (-1) (by norm_num) gam (A_op n (-1) (by norm_num) lam (gVec n)) at h1
    rw [h1, hAw_eig, map_smul]
  rcases hook_W_eigenspace_simple (by omega) (by omega) (by omega) _ hAgW hAgw_eig with ⟨c, hc⟩
  -- Step 2: Therefore <hMinusVec, A_gam fVec> = <hMinusVec, A_gam gVec> = c * <hMinusVec, gVec> = 0!
  have hhmg : pairDot (hMinusVec n hn5) (gVec n) = 0 := by
    rw [gVec, ← pairDot_projW_left (by omega), projW_eq_self_of_mem_W (hMinusVec_mem_W hn5)]
    unfold hMinusVec
    simp only [pairDot_sub_left, pairDot_add_left, pairDot_pairBasis_left, fVec]
    norm_num
  have hhm_Af : pairDot (hMinusVec n hn5) (A_op n (-1) (by norm_num) gam (fVec n)) = 0 := by
    have h1 : pairDot (hMinusVec n hn5) (A_op n (-1) (by norm_num) gam (gVec n)) =
        pairDot (hMinusVec n hn5) (A_op n (-1) (by norm_num) gam (fVec n)) := by
      unfold A_op gVec
      rw [← projW_comm_evalRep, ← pairDot_projW_left (by omega),
        projW_eq_self_of_mem_W (hMinusVec_mem_W hn5)]
    rw [← h1, hc, pairDot_smul_right, hhmg, mul_zero]
  -- Step 3: Prove D_gam * <hMinusVec, A_gam fVec> < 0!
  have hgram := pairDot_A_op_contrast (by norm_num : (-1 : ℝ) * (-1) = 1) gam (fVec n)
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
    (by simp) (by simp) (by simp)
  change (D_factor gam : ℝ) * pairDot (hMinusVec n hn5) (A_op n (-1) (by norm_num) gam (fVec n)) = _ at hgram
  rw [hhm_Af, mul_zero] at hgram
  let F : Fin n → Fin n → ℝ := fun x y =>
    ∑ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 x) (t.1 y)
  have hF_skew : ∀ x y : Fin n, F y x = -F x y := by
    intro x y; unfold F; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := pairExt_swap (by norm_num : (-1 : ℝ) * (-1) = 1) (fVec n) (t.1 x) (t.1 y)
    linarith
  let Φ : LabeledWord L hsum → ℝ := fun s =>
    F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩) +
    F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
    F (s.1⁻¹ ⟨0, by omega⟩) (s.1⁻¹ ⟨3, by omega⟩) -
    F (s.1⁻¹ ⟨1, by omega⟩) (s.1⁻¹ ⟨4, by omega⟩)
  have hsum_zero : ∑ s : LabeledWord L hsum, Φ s = 0 := hgram.symm
  -- Swap cancellations at (0, 1) and (3, 4)!
  have hcancel1 : ∑ s : LabeledWord L hsum, Φ s =
      ∑ s ∈ Finset.univ.filter (fun s : LabeledWord L hsum =>
        blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩)), Φ s := by
    refine sum_labeledWord_swap_cancel Finset.univ ⟨0, by omega⟩ ⟨1, by omega⟩ rfl Φ
      (fun _ _ _ => Finset.mem_univ _) ?_
    intro s _ _
    have hinv : (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ * s.1)⁻¹ =
        s.1⁻¹ * Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ := by
      rw [mul_inv_rev, perm_swap_inv]
    have h3 : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨3, by omega⟩ = ⟨3, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have h4 : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨4, by omega⟩ = ⟨4, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    dsimp only [Φ, labeledWordSwapAdj]
    simp only [hinv, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h3, h4]
    ring
  set S1 := Finset.univ.filter (fun s : LabeledWord L hsum =>
    blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩))
  have hcancel2 : ∑ s ∈ S1, Φ s =
      ∑ s ∈ S1.filter (fun s : LabeledWord L hsum =>
        blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩)), Φ s := by
    refine sum_labeledWord_swap_cancel S1 ⟨3, by omega⟩ ⟨4, by omega⟩ rfl Φ ?_ ?_
    · intro s hs _
      have hs1 := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hinv : (Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ * s.1)⁻¹ =
          s.1⁻¹ * Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ := by
        rw [mul_inv_rev, perm_swap_inv]
      have h0 : Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have h1 : Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      dsimp only [labeledWordSwapAdj]
      simp only [hinv, Equiv.Perm.mul_apply, h0, h1]
      exact hs1
    · intro s _ _
      have hinv : (Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ * s.1)⁻¹ =
          s.1⁻¹ * Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ := by
        rw [mul_inv_rev, perm_swap_inv]
      have h0 : Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have h1 : Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      dsimp only [Φ, labeledWordSwapAdj]
      simp only [hinv, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h0, h1]
      ring
  set S2 := S1.filter (fun s : LabeledWord L hsum =>
    blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩))
  -- Step 3a: Eliminate A = B (same block gives Φ = 0 identically)!
  have hsame_zero : ∀ s ∈ S2,
      blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) → Φ s = 0 := by
    intro s hs hABeq
    have h01 : blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    have h34 : blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) :=
      (Finset.mem_filter.mp hs).2
    have hF_same : ∀ u v : Fin n, blockOf L hsum (s.1⁻¹ u) = blockOf L hsum (s.1⁻¹ v) → u < v →
        F (s.1⁻¹ u) (s.1⁻¹ v) = (Fintype.card (LabeledWord L hsum) : ℝ) := by
      intro u v hbuv huv
      have hlt_inv : s.1⁻¹ u < s.1⁻¹ v := by
        by_contra hle; push Not at hle
        have hgt : s.1⁻¹ v < s.1⁻¹ u := lt_of_le_of_ne hle (fun h => (ne_of_lt huv) (s.1⁻¹.injective h.symm))
        have := s.2 _ _ hbuv.symm hgt; simp at this; exact not_lt_of_gt this huv
      unfold F
      have hc : ∀ t : LabeledWord L hsum, pairExt (-1) (fVec n) (t.1 (s.1⁻¹ u)) (t.1 (s.1⁻¹ v)) = 1 :=
        fun t => by rw [pairExt_lt (-1) (fVec n) (t.2 _ _ hbuv hlt_inv)]; rfl
      simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold Φ
    rw [hF_same _ _ (hABeq.trans h34) (by simp),
      hF_same _ _ (h01.symm.trans hABeq) (by simp),
      hF_same _ _ hABeq (by simp),
      hF_same _ _ (h01.symm.trans (hABeq.trans h34)) (by simp)]
    ring
  set Sdiff := S2.filter (fun s : LabeledWord L hsum =>
    blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) ≠ blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩))
  have hcancel_same : ∑ s ∈ S2, Φ s = ∑ s ∈ Sdiff, Φ s := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S2)
      (p := fun s => blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) ≠ blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩))]
    have h0 : ∑ s ∈ S2.filter (fun s => ¬ blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) ≠ blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩)),
        Φ s = 0 := by
      refine Finset.sum_eq_zero fun s hs =>
        hsame_zero s (Finset.mem_filter.mp hs).1 (not_not.mp (Finset.mem_filter.mp hs).2)
    rw [h0, add_zero]
  -- Step 3b: Eliminate gap label C ∉ {A, B} via the helper lemma!
  set Sgap := Sdiff.filter (fun s : LabeledWord L hsum =>
    blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) ∨
    blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩))
  have hcancel_gap : ∑ s ∈ Sdiff, Φ s = ∑ s ∈ Sgap, Φ s := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Sdiff)
      (p := fun s => blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) ∨
        blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩))]
    have hSdiff_eq : Sdiff = Finset.univ.filter (fun s : LabeledWord L hsum =>
        blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) ∧
        blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) ∧
        blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) ≠ blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩)) := by
      ext s; simp only [Sdiff, S2, S1, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    have h0 := labeledWord_size_two_gap_cancel (hsum := hsum) hn5 F hF_skew
    dsimp only at h0
    rw [← hSdiff_eq] at h0
    rw [h0, add_zero]
  rw [hcancel1, hcancel2, hcancel_same, hcancel_gap] at hsum_zero
  -- Step 4: Partition Sgap by ordered pairs (A, B) with A ≠ B and gap ∈ {A, B}!
  let blk0 (s : LabeledWord L hsum) : Fin L.length := blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩)
  let blk3 (s : LabeledWord L hsum) : Fin L.length := blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩)
  let W32 (A B : Fin L.length) : Finset (LabeledWord L hsum) :=
    Finset.univ.filter (fun s =>
      blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B ∧
      blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B)
  let W23 (A B : Fin L.length) : Finset (LabeledWord L hsum) :=
    Finset.univ.filter (fun s =>
      blockOf L hsum (s.1⁻¹ ⟨0, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨1, by omega⟩) = A ∧
      blockOf L hsum (s.1⁻¹ ⟨2, by omega⟩) = B ∧
      blockOf L hsum (s.1⁻¹ ⟨3, by omega⟩) = B ∧
      blockOf L hsum (s.1⁻¹ ⟨4, by omega⟩) = B)
  -- Group Sgap by unordered pairs (A, B) with A < B!
  let pairSum (A B : Fin L.length) : ℝ :=
    (∑ s ∈ W32 A B, Φ s) + (∑ s ∈ W23 A B, Φ s) + (∑ s ∈ W32 B A, Φ s) + (∑ s ∈ W23 B A, Φ s)
  have hSgap_decomp : ∑ s ∈ Sgap, Φ s =
      ∑ p : PairIdx L.length, pairSum p.1.1 p.1.2 := by
    -- Biject Sgap with ∑_{(A, B) with A ≠ B} (∑_{W32 A B} + ∑_{W23 A B})!
    have hord : ∑ s ∈ Sgap, Φ s =
        ∑ A : Fin L.length, ∑ B : Fin L.length,
          if A ≠ B then (∑ s ∈ W32 A B, Φ s) + (∑ s ∈ W23 A B, Φ s) else 0 := by
      have hfib : ∑ s ∈ Sgap, Φ s =
          ∑ p ∈ (Finset.univ : Finset (Fin L.length × Fin L.length)),
            ∑ s ∈ Sgap.filter (fun s => (blk0 s, blk3 s) = p), Φ s := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => (blk0 s, blk3 s)) (fun _ _ => Finset.mem_univ _)]
      rw [hfib, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      by_cases hAB : A ≠ B
      · rw [ite_eq_left hAB]
        have hdisj : Disjoint (W32 A B) (W23 A B) := by
          rw [Finset.disjoint_left]; intro s h1 h2
          exact hAB ((Finset.mem_filter.mp h1).2.2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.2.1)
        have hEq : Sgap.filter (fun s => (blk0 s, blk3 s) = (A, B)) = W32 A B ∪ W23 A B := by
          ext s
          simp only [Sgap, Sdiff, S2, S1, W32, W23, blk0, blk3, Finset.mem_filter, Finset.mem_union,
            Finset.mem_univ, true_and, Prod.ext_iff]
          constructor
          · rintro ⟨⟨⟨⟨h01, h34⟩, _⟩, h2⟩, hA, hB⟩
            rcases h2 with h2A | h2B
            · left; exact ⟨hA, h01.symm.trans hA, h2A.trans hA, hB, h34.symm.trans hB⟩
            · right; exact ⟨hA, h01.symm.trans hA, h2B.trans hB, hB, h34.symm.trans hB⟩
          · rintro (⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩)
            · exact ⟨⟨⟨⟨h0.trans h1.symm, h3.trans h4.symm⟩, by rw [h0, h3]; exact hAB⟩,
                Or.inl (h2.trans h0.symm)⟩, h0, h3⟩
            · exact ⟨⟨⟨⟨h0.trans h1.symm, h3.trans h4.symm⟩, by rw [h0, h3]; exact hAB⟩,
                Or.inr (h2.trans h3.symm)⟩, h0, h3⟩
        rw [hEq, Finset.sum_union hdisj]
      · rw [ite_eq_right hAB]
        have hEq : Sgap.filter (fun s => (blk0 s, blk3 s) = (A, B)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro s hs heq
          have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
          have hAB' : A = B := not_not.mp hAB
          have h1 : blk0 s = A := congrArg Prod.fst heq
          have h2 : blk3 s = B := congrArg Prod.snd heq
          exact hne (h1.trans (hAB'.trans h2.symm))
        rw [hEq, Finset.sum_empty]
    rw [hord]
    -- Fold ∑ A, ∑ B, if A ≠ B then g A B else 0 = ∑ p : PairIdx, (g p.1 p.2 + g p.2 p.1)!
    let g (A B : Fin L.length) : ℝ := (∑ s ∈ W32 A B, Φ s) + (∑ s ∈ W23 A B, Φ s)
    have hsplit : (∑ A : Fin L.length, ∑ B : Fin L.length, if A ≠ B then g A B else 0) =
        (∑ q : Fin L.length × Fin L.length, if q.1 < q.2 then g q.1 q.2 else 0) +
        (∑ q : Fin L.length × Fin L.length, if q.2 < q.1 then g q.1 q.2 else 0) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases lt_trichotomy q.1 q.2 with hlt | heq | hgt
      · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp [heq]
      · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    rw [hsplit]
    have h1 : (∑ q : Fin L.length × Fin L.length, if q.1 < q.2 then g q.1 q.2 else 0) =
        ∑ p : PairIdx L.length, g p.1.1 p.1.2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun q hq => ⟨q, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro p _; exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩
      · intro _ _; rfl
    have h2 : (∑ q : Fin L.length × Fin L.length, if q.2 < q.1 then g q.1 q.2 else 0) =
        ∑ p : PairIdx L.length, g p.1.2 p.1.1 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun q hq => ⟨(q.2, q.1), (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; have h' := congrArg Subtype.val h
        exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
      · intro p _; exact ⟨(p.1.2, p.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩
      · intro _ _; rfl
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by simp only [pairSum, g]; ring
  -- Step 5: Every pairSum p ≤ 0, and for p = (0, 1) (since L[0] ≥ 3, L[1] ≥ 2), pairSum (0, 1) < 0!
  have hpair_neg : ∀ p : PairIdx L.length, pairSum p.1.1 p.1.2 ≤ 0 ∧
      (3 ≤ L[p.1.1.val] → 2 ≤ L[p.1.2.val] → pairSum p.1.1 p.1.2 < 0) := fun p =>
    labeledWord_size_two_pairSum_neg (hsum := hsum) hn5 p.1.1 p.1.2 (ne_of_lt p.2)
  -- Apply strict negativity at p₀ = (0, 1) (since L[0] ≥ 3 and L[1] ≥ 2)!
  let p₀ : PairIdx L.length := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  have hL0 : 3 ≤ L[0]'(by omega) := by
    simpa [List.getElem?_eq_getElem (by omega : 0 < L.length)] using hLlen.2.1
  have hL1 : 2 ≤ L[1]'(by omega) := by
    simpa [List.getElem?_eq_getElem (by omega : 1 < L.length)] using hLlen.2.2.1
  have hsum_neg : ∑ p : PairIdx L.length, pairSum p.1.1 p.1.2 < 0 := by
    have hneg_pos : 0 < ∑ p : PairIdx L.length, (-pairSum p.1.1 p.1.2) := by
      refine Finset.sum_pos' (fun p _ => neg_nonneg.mpr (hpair_neg p).1)
        ⟨p₀, Finset.mem_univ _, neg_pos.mpr ((hpair_neg p₀).2 hL0 hL1)⟩
    rw [Finset.sum_neg_distrib] at hneg_pos
    linarith
  rw [hSgap_decomp] at hsum_zero
  linarith

/-- Combined Theorem 1 hook noncommutativity: if `lam` is a nontrivial hook and `gam` is a distinct
nontrivial partition such that `¬ (IsHook lam ∧ IsHook gam)` and
`¬ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)`, then `nu_lam` and `nu_gam` fail to commute on `rhoOrd n`
and in `ℂ[S_n]`. -/
theorem noncomm_of_hook_left {n : ℕ} (lam gam : Nat.Partition n)
    (hlam : IsNontrivial lam) (_hgam : IsNontrivial gam)
    (hHook : IsHook lam)
    (hnotHook : ¬ (IsHook lam ∧ IsHook gam))
    (hnotLe2 : ¬ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  have hng : ¬ IsHook gam := fun hg => hnotHook ⟨hHook, hg⟩
  -- Since lam is a nontrivial hook, lam = hookPartition n a for some 2 ≤ a < n!
  have hex : ∃ (a : ℕ) (ha2 : 2 ≤ a) (han : a < n), lam = hookPartition n a (by omega) (by omega) := by
    -- Extract the unique part > 1 of lam!
    have hcard_le1 : (lam.parts.filter (1 < ·)).card ≤ 1 := hHook
    have hcard_ne0 : (lam.parts.filter (1 < ·)).card ≠ 0 := by
      intro h0
      have hall1 : ∀ b ∈ lam.parts, b = 1 := by
        intro b hb
        have hpos := lam.parts_pos hb
        have hnotgt : ¬ (1 < b) := by
          intro hgt
          have hmem : b ∈ lam.parts.filter (1 < ·) := Multiset.mem_filter.mpr ⟨hb, hgt⟩
          have : 0 < (lam.parts.filter (1 < ·)).card :=
            Multiset.card_pos_iff_exists_mem.mpr ⟨b, hmem⟩
          omega
        omega
      apply hlam.2
      apply Nat.Partition.ext
      have hlen : lam.parts.card = n := by
        have h1 : lam.parts = Multiset.replicate lam.parts.card 1 :=
          Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
        have hsum := lam.parts_sum
        rw [h1, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
        exact hsum
      show lam.parts = Multiset.replicate n 1
      exact Multiset.eq_replicate.mpr ⟨hlen, hall1⟩
    have hcard1 : (lam.parts.filter (1 < ·)).card = 1 := by omega
    rcases Multiset.card_eq_one.mp hcard1 with ⟨a, ha_filt⟩
    have ha_mem : a ∈ lam.parts ∧ 1 < a := by
      have : a ∈ lam.parts.filter (1 < ·) := by rw [ha_filt]; simp
      exact Multiset.mem_filter.mp this
    have hrest : lam.parts.filter (fun b => ¬ (1 < b)) = Multiset.replicate (n - a) 1 := by
      have hall1 : ∀ b ∈ lam.parts.filter (fun b => ¬ (1 < b)), b = 1 := by
        intro b hb
        have ⟨hb', hnot⟩ := Multiset.mem_filter.mp hb
        have := lam.parts_pos hb'; omega
      have hsum_split : (lam.parts.filter (1 < ·)).sum + (lam.parts.filter (fun b => ¬ (1 < b))).sum = n := by
        rw [← Multiset.sum_add, Multiset.filter_add_not, lam.parts_sum]
      rw [ha_filt, Multiset.sum_singleton] at hsum_split
      have hrep := Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
      have hcard_r : (lam.parts.filter (fun b => ¬ (1 < b))).card = n - a := by
        have hsum_r := congrArg Multiset.sum hrep
        rw [Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum_r
        omega
      rwa [hcard_r] at hrep
    have hparts_eq : lam.parts = a ::ₘ Multiset.replicate (n - a) 1 := by
      rw [← Multiset.filter_add_not (1 < ·) lam.parts, ha_filt, hrest]; simp
    have han_le : a ≤ n := by
      have hsum := lam.parts_sum; rw [hparts_eq] at hsum
      simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum; omega
    have han_lt : a < n := by
      by_contra hge; have haeq : a = n := by omega
      apply hlam.1
      apply Nat.Partition.ext
      show lam.parts = (Nat.Partition.indiscrete n).parts
      rw [hparts_eq, haeq, Nat.sub_self, Multiset.replicate_zero]
      simp only [Nat.Partition.indiscrete, Nat.Partition.ofSums, Multiset.cons_zero]
      rw [Multiset.filter_singleton, ite_eq_left (by omega)]
    refine ⟨a, by omega, han_lt, ?_⟩
    exact Nat.Partition.ext hparts_eq
  rcases hex with ⟨a, ha2, han, rfl⟩
  by_cases ha3 : 3 ≤ a
  · -- Large hook (a ≥ 3) vs non-hook gam -> V^+!
    exact noncomm_ord_and_complex_of_pair (by norm_num : (1 : ℝ) * 1 = 1) _ gam
      (noncomm_large_hook_of_not_isHook (by omega) ha3 han gam hng)
  · -- Size-two hook (a = 2): gam must be mixed (since not HasPartsLeTwo and not IsHook)!
    have haeq : a = 2 := by omega
    subst haeq
    have hle2_lam : HasPartsLeTwo (hookPartition n 2 (by omega) (by omega)) := by
      intro b hb
      change b ∈ (2 ::ₘ Multiset.replicate (n - 2) 1) at hb
      rcases Multiset.mem_cons.mp hb with rfl | hb'
      · omega
      · rw [Multiset.mem_replicate] at hb'; omega
    have hnotLe2_gam : ¬ HasPartsLeTwo gam := fun hg => hnotLe2 ⟨hle2_lam, hg⟩
    have hmix_gam : IsMixed gam := ⟨hng, hnotLe2_gam⟩
    exact noncomm_ord_and_complex_of_pair (by norm_num : (-1 : ℝ) * (-1) = 1) _ gam
      (noncomm_size_two_hook_of_mixed gam hmix_gam)

end RSWShuffling
