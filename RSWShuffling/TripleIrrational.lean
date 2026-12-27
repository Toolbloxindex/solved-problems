module

public import RSWShuffling.TriplePairSector
public import RSWShuffling.TripleGram

@[expose] public section

/-!
# Theorem 2: Irrational Eigenvalues for `(3, 2^k, 1^m)`

This file completes the end-to-end proof of Theorem 2 (`thm:triple`) of Reiner-Saliola-Welker:
for every `k >= 1` and `m >= 0`, `nu_{(3, 2^k, 1^m)}` has an irrational eigenvalue, with explicit
eigenvalue witnesses on `Λ³ V₀` (when `k = 1`, `n = 5 + m >= 6`, `n ∉ {6, 13}`) and on `Λ² V₀`
(when `k = 1`, `n ∈ {5, 6, 13}`).

## Proof Structure
1. **Elementary signed-matching and prefix-sign theorem**:
   - `sum_signed_matchings`: over all permutations of `Fin (2 * j)` increasing on each pair
     `(2t, 2t + 1)`, the sum of permutation signs equals `j!`.
   - `sum_signed_prefix_matchings`: factoring out `s` special prefix tokens leaves `j!` times
     the sum of `prefixSign f`.
2. **Interval sums (`S_int, P_int, T_int`) and Table 2 (`tab:triple-cols`)**:
   Exact column formulas for `Q_rev((-1)^k) (K_elem (stdBasis A))` on all `C(2k + 3, 2)` core
   `(2k + 1)`-subsets `A` of `Fin (3 + 2k + m)`.
3. **Decks with singletons (`m >= 1`)**:
   - Weight matrix `W_triple_mat` (`eq:T3`) via `singleton_elim_gram`.
   - Exact discriminant `eq:T5` combining `W_triple_mat` and `triple_gram_mpos` (`eq:T4`).
   - Exact divisor elimination (`eq:T6`) leaving the 9 exceptional pairs discharged by
     `triple_nine_exceptions_irrational`.
4. **Decks without singletons (`m = 0`)**:
   - Complementary projection `Q0 = (I - projAlt) ∘ Q_rev((-1)^k)` with weight matrix
     `W0_triple_mat` and Gram matrix `G0_triple_mat` (`triple_gram_m0`).
   - Strict square squeeze `S^2 < Q(k) < (S + 1)^2` for `S = 12k^2 + 18k - 3`.
5. **Main Export**: `theorem_2_triple_irrational`.
-/

namespace RSWShuffling

open scoped BigOperators

/-! ## Section 1: Elementary Signed Matchings and Prefix Sign Factorization -/

section SignedMatchings

/-- Helper: `∑ j : Fin (2 * m + 1), (-1 : ℝ) ^ j.val = 1`. -/
lemma sum_neg_one_odd_fin (m : ℕ) :
    (∑ j : Fin (2 * m + 1), (-1 : ℝ) ^ j.val) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
      rw [h1, h2]; ring

/-- Inversion count of a permutation `w : Equiv.Perm (Fin n)`. -/
def invCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ w p.2 < w p.1)).card

/-- Helper: `permSetSign (Equiv.swap a b) Finset.univ = -1` for `a ≠ b`. -/
lemma permSetSign_swap_univ {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    permSetSign (Equiv.swap a b) (Finset.univ : Finset (Fin n)) = -1 := by
  wlog hlt : a < b generalizing a b
  · rw [Equiv.swap_comm]; exact this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  let M := (Finset.univ : Finset (Fin n)).filter (fun z => a < z ∧ z < b)
  let P_inv := (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)).filter
    (fun p => Equiv.swap a b p.2 < Equiv.swap a b p.1)
  have hP_eq : P_inv = insert (a, b) (M.image (fun z => (a, z)) ∪ M.image (fun z => (z, b))) := by
    ext ⟨x, y⟩
    simp only [P_inv, M, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hinv⟩
      by_cases hx1 : x = a
      · subst hx1; rw [Equiv.swap_apply_left] at hinv
        by_cases hy2 : y = b
        · subst hy2; left; exact ⟨rfl, rfl⟩
        · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hxy) hy2] at hinv
          right; left; exact ⟨y, ⟨hxy, hinv⟩, rfl, rfl⟩
      · by_cases hx2 : x = b
        · subst hx2; rw [Equiv.swap_apply_right] at hinv
          rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hlt hxy)) (ne_of_gt hxy)] at hinv
          exact absurd hinv (not_lt.mpr (le_of_lt (lt_trans hlt hxy)))
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hinv
          by_cases hy1 : y = a
          · subst hy1; rw [Equiv.swap_apply_left] at hinv
            exact absurd hinv (not_lt.mpr (le_of_lt (lt_trans hxy hlt)))
          · by_cases hy2 : y = b
            · subst hy2; rw [Equiv.swap_apply_right] at hinv
              right; right; exact ⟨x, ⟨hinv, hxy⟩, rfl, rfl⟩
            · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2] at hinv
              exact absurd hinv (not_lt.mpr (le_of_lt hxy))
    · rintro (⟨rfl, rfl⟩ | ⟨z, ⟨hz1, hz2⟩, rfl, rfl⟩ | ⟨z, ⟨hz1, hz2⟩, rfl, rfl⟩)
      · exact ⟨hlt, by rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hlt⟩
      · exact ⟨hz1, by rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hz1) (ne_of_lt hz2)]; exact hz2⟩
      · exact ⟨hz2, by rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hz1) (ne_of_lt hz2)]; exact hz1⟩
  have hcard : P_inv.card = 2 * M.card + 1 := by
    have hd : Disjoint (M.image (fun z => (a, z))) (M.image (fun z => (z, b))) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨z1, hz1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨z2, _, heq⟩
        exact ne_of_lt (Finset.mem_filter.mp hz1).2.2 (Prod.mk.inj heq).2.symm
    have hnot : (a, b) ∉ M.image (fun z => (a, z)) ∪ M.image (fun z => (z, b)) := fun hm => by
      rcases Finset.mem_union.mp hm with hm1 | hm2
      · rcases Finset.mem_image.mp hm1 with ⟨z, hz, heq⟩
        exact ne_of_lt (Finset.mem_filter.mp hz).2.2 (Prod.mk.inj heq).2
      · rcases Finset.mem_image.mp hm2 with ⟨z, hz, heq⟩
        exact ne_of_gt (Finset.mem_filter.mp hz).2.1 (Prod.mk.inj heq).1
    rw [hP_eq, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; omega
  unfold permSetSign
  rw [← Finset.prod_filter_mul_prod_filter_not (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2))
    (fun p => Equiv.swap a b p.2 < Equiv.swap a b p.1)]
  have hL : (∏ x ∈ P_inv, if Equiv.swap a b x.2 < Equiv.swap a b x.1 then (-1 : ℝ) else 1) = (-1 : ℝ) ^ P_inv.card := by
    rw [Finset.prod_congr rfl fun x hx => ite_eq_left (Finset.mem_filter.mp hx).2, Finset.prod_const]
  have hR : (∏ x ∈ (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)).filter
      (fun p => ¬ Equiv.swap a b p.2 < Equiv.swap a b p.1),
      if Equiv.swap a b x.2 < Equiv.swap a b x.1 then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one fun x hx => ite_eq_right (Finset.mem_filter.mp hx).2
  change (∏ x ∈ P_inv, _) * _ = -1
  rw [hL, hR, mul_one, hcard, pow_add, pow_mul]; norm_num

lemma permSetSign_univ {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permSetSign w (Finset.univ : Finset (Fin n)) = (Equiv.Perm.sign w : ℝ) := by
  induction w using Equiv.Perm.swap_induction_on with
  | one => rw [permSetSign_one]; simp
  | swap_mul f x y hne ih =>
      rw [permSetSign_mul, Finset.map_univ_equiv, permSetSign_swap_univ hne, ih,
        map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Int.cast_mul]; simp

/-- Permutation sign equals `(-1)^(invCount w)` in `ℝ`! -/
lemma perm_sign_eq_neg_one_pow_invCount {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign w : ℝ) = (-1 : ℝ) ^ invCount w := by
  have h1 : permSetSign w (Finset.univ : Finset (Fin n)) = (Equiv.Perm.sign w : ℝ) :=
    permSetSign_univ w
  rw [← h1]
  unfold permSetSign invCount
  rw [← Finset.prod_filter_mul_prod_filter_not
    (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2))
    (fun p => w p.2 < w p.1)]
  have hL : (∏ x ∈ (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)).filter
      (fun p => w p.2 < w p.1), if w x.2 < w x.1 then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ w p.2 < w p.1)).card := by
    have hset : (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)).filter
        (fun p => w p.2 < w p.1) =
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ w p.2 < w p.1) := by
      ext ⟨a, b⟩; simp
    rw [hset]
    rw [Finset.prod_congr rfl fun x hx => ite_eq_left (Finset.mem_filter.mp hx).2.2, Finset.prod_const]
  have hR : (∏ x ∈ (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)).filter
      (fun p => ¬ w p.2 < w p.1), if w x.2 < w x.1 then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one fun x hx => ite_eq_right (Finset.mem_filter.mp hx).2
  rw [hL, hR, mul_one]

/-- Helper: sign of a permutation that maps a subset `S` and its complement `Sᶜ` in strictly
increasing order is `(-1)^(∑_{x ∈ S} (w x).val - |S|*(|S|-1)/2 + ...)`, or more generally:
if `f : Fin s → Fin r` is injective (`s <= r`), define the canonical `prefixPerm f hf` sending
`i < s` to `f i` and `s + u` to the `u`-th remaining element in ascending order. -/
noncomputable def prefixPerm {s r : ℕ} (hsr : s ≤ r) (f : Fin s → Fin r)
    (hf : Function.Injective f) : Equiv.Perm (Fin r) :=
  let img : Finset (Fin r) := Finset.univ.image f
  let comp : Finset (Fin r) := Finset.univ \ img
  have hcard : comp.card = r - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let remEmb : Fin (r - s) ↪o Fin r := comp.orderEmbOfFin hcard
  let toFun : Fin r → Fin r := fun x =>
    if h : x.val < s then f ⟨x.val, h⟩
    else remEmb ⟨x.val - s, by omega⟩
  have hinj : Function.Injective toFun := by
    intro x y hxy
    dsimp only [toFun] at hxy
    by_cases hx : x.val < s <;> by_cases hy : y.val < s
    · rw [dite_eq_left hx, dite_eq_left hy] at hxy
      have := congrArg Fin.val (hf hxy)
      exact Fin.ext this
    · rw [dite_eq_left hx, dite_eq_right hy] at hxy
      exfalso
      have hmem : remEmb ⟨y.val - s, by omega⟩ ∈ comp := Finset.orderEmbOfFin_mem comp hcard _
      rw [← hxy] at hmem
      have hmem2 : f ⟨x.val, hx⟩ ∈ img := Finset.mem_image.mpr ⟨⟨x.val, hx⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_sdiff.mp hmem).2 hmem2
    · rw [dite_eq_right hx, dite_eq_left hy] at hxy
      exfalso
      have hmem : remEmb ⟨x.val - s, by omega⟩ ∈ comp := Finset.orderEmbOfFin_mem comp hcard _
      rw [hxy] at hmem
      have hmem2 : f ⟨y.val, hy⟩ ∈ img := Finset.mem_image.mpr ⟨⟨y.val, hy⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_sdiff.mp hmem).2 hmem2
    · rw [dite_eq_right hx, dite_eq_right hy] at hxy
      have := congrArg Fin.val (remEmb.injective hxy)
      dsimp at this; exact Fin.ext (by omega)
  Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)

lemma prefixPerm_apply_lt {s r : ℕ} (hsr : s ≤ r) (f : Fin s → Fin r)
    (hf : Function.Injective f) (i : Fin s) :
    prefixPerm hsr f hf ⟨i.val, lt_of_lt_of_le i.isLt hsr⟩ = f i := by
  change (if h : i.val < s then f ⟨i.val, h⟩ else _) = f i
  rw [dite_eq_left i.isLt]

lemma prefixPerm_apply_ge_mono {s r : ℕ} (hsr : s ≤ r) (f : Fin s → Fin r)
    (hf : Function.Injective f) {x y : Fin r} (hx : s ≤ x.val) (hy : s ≤ y.val) :
    prefixPerm hsr f hf x < prefixPerm hsr f hf y ↔ x < y := by
  change (if h : x.val < s then _ else _) < (if h : y.val < s then _ else _) ↔ x < y
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [OrderEmbedding.lt_iff_lt]
  simp only [Fin.lt_def]; omega

/-- Explicit formula for the prefix sign of an injective `f : Fin s → Fin r`. -/
def prefixSign {s r : ℕ} (f : Fin s → Fin r) : ℝ :=
  (-1 : ℝ) ^ ((∑ i : Fin s, (f i).val) - s * (s - 1) / 2 +
    ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)).card)

/-- For any injective `f : Fin s → Fin r`, `sum_i (f i).val >= s * (s - 1) / 2`. -/
lemma sum_val_ge_choose_two {s r : ℕ} (f : Fin s → Fin r) (hf : Function.Injective f) :
    s * (s - 1) / 2 ≤ ∑ i : Fin s, (f i).val := by
  let S : Finset (Fin r) := Finset.univ.image f
  have hcard : S.card = s := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ i : Fin s, (f i).val = ∑ u : Fin s, (S.orderEmbOfFin hcard u).val := by
    rw [← Finset.sum_image (f := fun x : Fin r => x.val) (fun _ _ _ _ h => hf h)]
    symm
    refine Finset.sum_bij (fun u _ => S.orderEmbOfFin hcard u)
      (fun u _ => Finset.orderEmbOfFin_mem S hcard u)
      (fun _ _ _ _ h => (S.orderEmbOfFin hcard).injective h)
      (fun x hx => by
        have hxR : x ∈ Set.range (S.orderEmbOfFin hcard) := by rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hxR with ⟨u, rfl⟩; exact ⟨u, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum]
  have hge : ∀ u : Fin s, u.val ≤ (S.orderEmbOfFin hcard u).val := by
    suffices h : ∀ (m : ℕ) (hm : m < s), m ≤ (S.orderEmbOfFin hcard ⟨m, hm⟩).val from fun u => h u.val u.isLt
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
        intro hm
        have hlt : (S.orderEmbOfFin hcard ⟨m, by omega⟩).val < (S.orderEmbOfFin hcard ⟨m + 1, hm⟩).val :=
          (S.orderEmbOfFin hcard).strictMono (show (⟨m, by omega⟩ : Fin s) < ⟨m + 1, hm⟩ by simp only [Fin.lt_def]; omega)
        have := ih (by omega); omega
  calc s * (s - 1) / 2 = ∑ u : Fin s, u.val := by
        rw [Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id]
    _ ≤ ∑ u : Fin s, (S.orderEmbOfFin hcard u).val := Finset.sum_le_sum fun u _ => hge u

/-- Exact sign of `prefixPerm hsr f hf` equals `prefixSign f`! -/
lemma sign_prefixPerm {s r : ℕ} (hsr : s ≤ r) (f : Fin s → Fin r) (hf : Function.Injective f) :
    (Equiv.Perm.sign (prefixPerm hsr f hf) : ℝ) = prefixSign f := by
  rw [perm_sign_eq_neg_one_pow_invCount]
  unfold prefixSign invCount
  congr 1
  -- Partition inversions of `prefixPerm hsr f hf` into (i < j < s) and (i < s <= j)!
  -- There are NO inversions with `s <= i < j` by `prefixPerm_apply_ge_mono`!
  let Inv := (Finset.univ : Finset (Fin r × Fin r)).filter
    (fun p => p.1 < p.2 ∧ prefixPerm hsr f hf p.2 < prefixPerm hsr f hf p.1)
  let InvA := Inv.filter (fun p => p.2.val < s)
  let InvB := Inv.filter (fun p => p.1.val < s ∧ s ≤ p.2.val)
  have hpart : Inv = InvA ∪ InvB := by
    ext ⟨x, y⟩
    simp only [Inv, InvA, InvB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxy, hinv⟩
      by_cases hy : y.val < s
      · exact Or.inl ⟨⟨hxy, hinv⟩, hy⟩
      · by_cases hx : x.val < s
        · exact Or.inr ⟨⟨hxy, hinv⟩, hx, by omega⟩
        · exfalso
          have hmono := (prefixPerm_apply_ge_mono hsr f hf (by omega) (by omega)).mpr hxy
          exact lt_asymm hmono hinv
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdj : Disjoint InvA InvB := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2; omega
  rw [show ((Finset.univ : Finset (Fin r × Fin r)).filter
      (fun p => p.1 < p.2 ∧ prefixPerm hsr f hf p.2 < prefixPerm hsr f hf p.1)).card = Inv.card from rfl]
  rw [hpart, Finset.card_union_of_disjoint hdj, add_comm]
  congr 1
  · -- InvB.card = (sum_i (f i).val) - s * (s - 1) / 2!
    let img : Finset (Fin r) := Finset.univ.image f
    let comp : Finset (Fin r) := Finset.univ \ img
    have hInvB_card : InvB.card = ∑ i : Fin s, (comp.filter (fun y => y < f i)).card := by
      have hbij : InvB.card = ((Finset.univ : Finset (Fin s)).sigma (fun i => comp.filter (fun y => y < f i))).card := by
        refine Finset.card_bij
          (fun p hp => ⟨⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩, prefixPerm hsr f hf p.2⟩) ?_ ?_ ?_
        · intro ⟨x, y⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hInv, hx, hy⟩
          rcases Finset.mem_filter.mp hInv with ⟨_, _, hlt⟩
          change x.val < s at hx; change s ≤ y.val at hy
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hm
            rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
            have hEq : prefixPerm hsr f hf y = prefixPerm hsr f hf ⟨j.val, lt_of_lt_of_le j.isLt hsr⟩ := by
              rw [prefixPerm_apply_lt, hj]
            have := congrArg Fin.val ((prefixPerm hsr f hf).injective hEq)
            dsimp at this; omega
          · rw [← prefixPerm_apply_lt hsr f hf ⟨x.val, hx⟩]; exact hlt
        · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
          have e1 : x₁.val = x₂.val := congrArg (fun a : Σ _ : Fin s, Fin r => a.1.val) heq
          have e2 : prefixPerm hsr f hf y₁ = prefixPerm hsr f hf y₂ := by
            have := congrArg (fun a : Σ _ : Fin s, Fin r => a.2) heq; exact this
          exact Prod.ext (Fin.ext e1) ((prefixPerm hsr f hf).injective e2)
        · intro ⟨i, z⟩ hiz
          rcases Finset.mem_sigma.mp hiz with ⟨_, hz⟩
          rcases Finset.mem_filter.mp hz with ⟨hzcomp, hzlt⟩
          let y := (prefixPerm hsr f hf).symm z
          have hy_ge : s ≤ y.val := by
            by_contra hlt
            have hy_lt : y.val < s := by omega
            have hmem : z ∈ img := by
              refine Finset.mem_image.mpr ⟨⟨y.val, hy_lt⟩, Finset.mem_univ _, ?_⟩
              rw [← prefixPerm_apply_lt hsr f hf ⟨y.val, hy_lt⟩]
              exact (prefixPerm hsr f hf).apply_symm_apply z
            exact (Finset.mem_sdiff.mp hzcomp).2 hmem
          refine ⟨(⟨i.val, lt_of_lt_of_le i.isLt hsr⟩, y), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by change i.val < y.val; omega, ?_⟩, i.isLt, hy_ge⟩
            rw [prefixPerm_apply_lt, (prefixPerm hsr f hf).apply_symm_apply]; exact hzlt
          · exact Sigma.ext (Fin.ext rfl) (heq_of_eq ((prefixPerm hsr f hf).apply_symm_apply z))
      rw [hbij, Finset.card_sigma]
    rw [hInvB_card]
    -- For each `i`, `(comp.filter (< f i)).card + (img.filter (< f i)).card = (f i).val`!
    have hsplit_i : ∀ i : Fin s,
        (comp.filter (fun y => y < f i)).card + (img.filter (fun y => y < f i)).card = (f i).val := by
      intro i
      have hun : comp.filter (fun y => y < f i) ∪ img.filter (fun y => y < f i) =
          Finset.univ.filter (fun y : Fin r => y < f i) := by
        ext y; simp only [comp, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hd : Disjoint (comp.filter (fun y => y < f i)) (img.filter (fun y => y < f i)) :=
        Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      rw [← Finset.card_union_of_disjoint hd, hun]
      have hcard_lt : (Finset.univ.filter (fun y : Fin r => y < f i)).card = (Finset.range (f i).val).card := by
        refine Finset.card_bij (fun y _ => y.val)
          (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun v hv => ⟨⟨v, lt_trans (Finset.mem_range.mp hv) (f i).isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hv⟩, rfl⟩)
      rw [hcard_lt, Finset.card_range]
    -- And `∑ i : Fin s, (img.filter (< f i)).card = s * (s - 1) / 2`!
    have himg_sum : (∑ i : Fin s, (img.filter (fun y => y < f i)).card) = s * (s - 1) / 2 := by
      have hpair : (∑ i : Fin s, (img.filter (fun y => y < f i)).card) =
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => f p.1 < f p.2)).card := by
        have h1 : ∀ i : Fin s, (img.filter (fun y => y < f i)).card =
            ((Finset.univ : Finset (Fin s)).filter (fun j => f j < f i)).card := fun i => by
          refine Finset.card_bij (fun y hy => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hy).1)) ?_ ?_ ?_
          · intro y hy
            have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hy).1)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ (Finset.mem_filter.mp hy).2⟩
          · intro y₁ h₁ y₂ h₂ h
            have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h₁).1)).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h₂).1)).2
            rw [← h1, ← h2, h]
          · intro j hj
            have hmem_fj : f j ∈ img.filter (fun y => y < f i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hj).2⟩
            refine ⟨f j, hmem_fj, ?_⟩
            apply hf
            exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hmem_fj).1)).2
        rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => by rcases Finset.mem_sigma.mp hp with ⟨_, h2⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩)
          (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun ⟨j, i⟩ hij => ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩⟩, rfl⟩)
      rw [hpair]
      -- `{(j, i) | f j < f i}` has the same card as `{(j, i) | j < i}` = `s*(s-1)/2`!
      have hcard_lt : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => f p.1 < f p.2)).card =
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2)).card := by
        let A := (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => f p.1 < f p.2)
        let B := (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => f p.2 < f p.1)
        let C := (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2)
        let D := (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1)
        have hAB : A.card = B.card := Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun ⟨a, b⟩ h => ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)
        have hCD : C.card = D.card := Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun ⟨a, b⟩ h => ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)
        have hu1 : A ∪ B = (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≠ p.2) := by
          ext ⟨x, y⟩; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (h | h) <;> (intro heq; subst heq; exact lt_irrefl _ h)
          · intro hne; exact lt_or_gt_of_ne (fun h => hne (hf h))
        have hu2 : C ∪ D = (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≠ p.2) := by
          ext ⟨x, y⟩; simp only [C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => by rcases h with h | h <;> [exact ne_of_lt h; exact ne_of_gt h], lt_or_gt_of_ne⟩
        have hd1 : Disjoint A B := Finset.disjoint_left.mpr fun p h1 h2 =>
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hd2 : Disjoint C D := Finset.disjoint_left.mpr fun p h1 h2 =>
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hEq : (A ∪ B).card = (C ∪ D).card := by rw [hu1, hu2]
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hAB, hCD] at hEq
        change B.card + B.card = D.card + D.card at hEq
        rw [hAB, hCD]; omega
      rw [hcard_lt]
      have htri : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2)).card = ∑ i : Fin s, i.val := by
        have h1 : ∀ i : Fin s, ((Finset.univ : Finset (Fin s)).filter (fun j => j < i)).card = i.val := fun i => by
          have hb : ((Finset.univ : Finset (Fin s)).filter (fun j => j < i)).card = (Finset.range i.val).card :=
            Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun v hv => ⟨⟨v, lt_trans (Finset.mem_range.mp hv) i.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hv⟩, rfl⟩)
          rw [hb, Finset.card_range]
        rw [← Finset.sum_congr rfl fun i _ => h1 i, ← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩)
          (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
          (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by
            have e1 := congrArg Sigma.fst h; have e2 := congrArg (fun x : Σ _ : Fin s, Fin s => x.2) h
            exact Prod.ext e2 e1)
          (fun ⟨i, j⟩ hij => ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hij).2).2⟩, rfl⟩)
      rw [htri, Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id]
    have hadd : (∑ i : Fin s, (comp.filter (fun y => y < f i)).card) +
        (∑ i : Fin s, (img.filter (fun y => y < f i)).card) = ∑ i : Fin s, (f i).val := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hsplit_i i
    rw [himg_sum] at hadd; omega
  · -- InvA.card = {(i, l) : Fin s x Fin s | i < l /\ f l < f i}.card!
    refine Finset.card_bij
      (fun p hp => (⟨p.1.val, lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1 (Finset.mem_filter.mp hp).2⟩,
        ⟨p.2.val, (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hInv, hy⟩
      rcases Finset.mem_filter.mp hInv with ⟨_, hxy, hinv⟩
      have hx : x.val < s := lt_trans hxy hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, ?_⟩
      rwa [← prefixPerm_apply_lt hsr f hf ⟨y.val, hy⟩, ← prefixPerm_apply_lt hsr f hf ⟨x.val, hx⟩]
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have h1v : x₁.val = x₂.val := congrArg (Fin.val (n := s)) h1
      have h2v : y₁.val = y₂.val := congrArg (Fin.val (n := s)) h2
      exact Prod.ext (Fin.ext h1v) (Fin.ext h2v)
    · intro ⟨i, l⟩ hil
      rcases Finset.mem_filter.mp hil with ⟨_, hil_lt, hfl⟩
      refine ⟨(⟨i.val, lt_of_lt_of_le i.isLt hsr⟩, ⟨l.val, lt_of_lt_of_le l.isLt hsr⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil_lt, ?_⟩, l.isLt⟩
      rw [prefixPerm_apply_lt, prefixPerm_apply_lt]; exact hfl

/-- Pair-increasing permutations of `Fin (2 * j)`. -/
def pairMatchings (j : ℕ) : Finset (Equiv.Perm (Fin (2 * j))) :=
  Finset.univ.filter (fun w => ∀ t : Fin j, w ⟨2 * t.val, by omega⟩ < w ⟨2 * t.val + 1, by omega⟩)

/-- **Signed Matching Sum Theorem**:
`∑_{w ∈ pairMatchings j} sign(w) = j!` for all `j : ℕ`. -/
theorem sum_signed_matchings (j : ℕ) :
    (∑ w ∈ pairMatchings j, (Equiv.Perm.sign w : ℝ)) = (j.factorial : ℝ) := by
  induction j with
  | zero =>
      have h1 : pairMatchings 0 = {1} := by
        ext w; simp only [pairMatchings, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
        exact ⟨fun _ => Equiv.ext fun x => Fin.elim0 x, fun _ t => Fin.elim0 t⟩
      rw [h1, Finset.sum_singleton]; simp
  | succ j ih =>
      -- Move block `t` to position `0` (even perm!) and map `0 -> 0`, `1 -> y.succ` (`sign = (-1)^y.val`),
      -- rest by `w' ∈ pairMatchings j`!
      have hblk_inj : ∀ t : Fin (j + 1),
          Function.Injective (fun i : Fin 2 => (⟨2 * t.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) :=
        fun t a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      let blockSwap (t : Fin (j + 1)) : Equiv.Perm (Fin (2 * (j + 1))) :=
        prefixPerm (by omega : 2 ≤ 2 * (j + 1)) (fun i : Fin 2 => (⟨2 * t.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) (hblk_inj t)
      have hblockSwap_sign : ∀ t : Fin (j + 1), (Equiv.Perm.sign (blockSwap t) : ℝ) = 1 := by
        intro t
        dsimp only [blockSwap]
        rw [sign_prefixPerm]
        unfold prefixSign
        have hsum : (∑ i : Fin 2, (2 * t.val + i.val)) = 4 * t.val + 1 := by
          rw [Fin.sum_univ_two]; dsimp; omega
        have hinv : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
            (fun p => p.1 < p.2 ∧ (⟨2 * t.val + p.2.val, by omega⟩ : Fin (2 * (j + 1))) < ⟨2 * t.val + p.1.val, by omega⟩)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨a, b⟩ _; simp only [Fin.lt_def]; omega
        rw [hsum, hinv, add_zero, show 2 * (2 - 1) / 2 = 1 by decide, show 4 * t.val + 1 - 1 = 2 * (2 * t.val) by omega,
          pow_mul]; norm_num
      have htgt_inj : ∀ y : Fin (2 * j + 1),
          Function.Injective (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) :=
        fun y a b h => by
          have hv := congrArg Fin.val h
          fin_cases a <;> fin_cases b <;> dsimp at hv ⊢ <;> omega
      let tgtPerm (y : Fin (2 * j + 1)) : Equiv.Perm (Fin (2 * (j + 1))) :=
        prefixPerm (by omega : 2 ≤ 2 * (j + 1)) (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) (htgt_inj y)
      have htgtPerm_sign : ∀ y : Fin (2 * j + 1), (Equiv.Perm.sign (tgtPerm y) : ℝ) = (-1 : ℝ) ^ y.val := by
        intro y
        dsimp only [tgtPerm]
        rw [sign_prefixPerm]
        unfold prefixSign
        have hsum : (∑ i : Fin 2, ((![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) i).val) = y.val + 1 := by
          rw [Fin.sum_univ_two]; simp
        have hinv : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
            (fun p => p.1 < p.2 ∧ (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) p.2 <
              (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) p.1)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨a, b⟩ _; fin_cases a <;> fin_cases b <;> simp only [Fin.lt_def] <;> dsimp <;> omega
        rw [hsum, hinv, add_zero, show 2 * (2 - 1) / 2 = 1 by decide, show y.val + 1 - 1 = y.val by omega]
      -- Embed `w' : Equiv.Perm (Fin (2 * j))` on coordinates `{2, ..., 2j + 1}` fixing `{0, 1}`!
      let embedTail (w' : Equiv.Perm (Fin (2 * j))) : Equiv.Perm (Fin (2 * (j + 1))) :=
        let toFun : Fin (2 * (j + 1)) → Fin (2 * (j + 1)) := fun x =>
          if h : x.val < 2 then x else ⟨(w' ⟨x.val - 2, by omega⟩).val + 2, by omega⟩
        let invFun : Fin (2 * (j + 1)) → Fin (2 * (j + 1)) := fun x =>
          if h : x.val < 2 then x else ⟨(w'.symm ⟨x.val - 2, by omega⟩).val + 2, by omega⟩
        { toFun := toFun
          invFun := invFun
          left_inv := fun x => by
            dsimp only [toFun, invFun]
            by_cases hx : x.val < 2
            · rw [dite_eq_left hx, dite_eq_left hx]
            · rw [dite_eq_right hx, dite_eq_right (by dsimp; omega)]
              apply Fin.ext; dsimp
              have hEq : (⟨(w' ⟨x.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (2 * j)) = w' ⟨x.val - 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hEq, w'.symm_apply_apply]; dsimp; omega
          right_inv := fun x => by
            dsimp only [toFun, invFun]
            by_cases hx : x.val < 2
            · rw [dite_eq_left hx, dite_eq_left hx]
            · rw [dite_eq_right hx, dite_eq_right (by dsimp; omega)]
              apply Fin.ext; dsimp
              have hEq : (⟨(w'.symm ⟨x.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (2 * j)) = w'.symm ⟨x.val - 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hEq, w'.apply_symm_apply]; dsimp; omega }
      have hembedTail_sign : ∀ w' : Equiv.Perm (Fin (2 * j)),
          (Equiv.Perm.sign (embedTail w') : ℝ) = (Equiv.Perm.sign w' : ℝ) := by
        intro w'
        rw [perm_sign_eq_neg_one_pow_invCount, perm_sign_eq_neg_one_pow_invCount]
        congr 1; unfold invCount
        have hge2 : ∀ p ∈ (Finset.univ : Finset (Fin (2 * (j + 1)) × Fin (2 * (j + 1)))).filter
            (fun p => p.1 < p.2 ∧ embedTail w' p.2 < embedTail w' p.1), 2 ≤ p.1.val ∧ 2 ≤ p.2.val := by
          intro ⟨a, b⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨_, hlt, hinv⟩
          change a.val < b.val at hlt
          change (embedTail w' b).val < (embedTail w' a).val at hinv
          dsimp [embedTail] at hinv
          have ha2 : 2 ≤ a.val := by
            by_contra ha; push Not at ha
            rw [dite_eq_left ha] at hinv
            by_cases hb : b.val < 2
            · rw [dite_eq_left hb] at hinv; omega
            · rw [dite_eq_right hb] at hinv; dsimp at hinv; omega
          exact ⟨ha2, by dsimp; omega⟩
        refine Finset.card_bij
          (fun p hp => (⟨p.1.val - 2, by have := (hge2 p hp).1; have := p.1.isLt; omega⟩,
            ⟨p.2.val - 2, by have := (hge2 p hp).2; have := p.2.isLt; omega⟩)) ?_ ?_ ?_
        · intro ⟨a, b⟩ hp
          have ⟨ha2, hb2⟩ := hge2 (a, b) hp
          dsimp only at ha2 hb2
          rcases Finset.mem_filter.mp hp with ⟨_, hlt, hinv⟩
          change a.val < b.val at hlt
          change (embedTail w' b).val < (embedTail w' a).val at hinv
          dsimp [embedTail] at hinv
          rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hinv; dsimp at hinv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change a.val - 2 < b.val - 2; omega,
            by change (w' ⟨b.val - 2, by omega⟩).val < (w' ⟨a.val - 2, by omega⟩).val; omega⟩
        · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
          have ⟨ha1, hb1⟩ := hge2 (a₁, b₁) h₁
          have ⟨ha2, hb2⟩ := hge2 (a₂, b₂) h₂
          dsimp only at ha1 hb1 ha2 hb2
          rcases Prod.mk.inj heq with ⟨e1, e2⟩
          have e1v : a₁.val - 2 = a₂.val - 2 := congrArg Fin.val e1
          have e2v : b₁.val - 2 = b₂.val - 2 := congrArg Fin.val e2
          exact Prod.ext (Fin.ext (show a₁.val = a₂.val by omega)) (Fin.ext (show b₁.val = b₂.val by omega))
        · intro ⟨a, b⟩ hab
          rcases Finset.mem_filter.mp hab with ⟨_, hlt, hinv⟩
          change a.val < b.val at hlt; change (w' b).val < (w' a).val at hinv
          refine ⟨(⟨a.val + 2, by omega⟩, ⟨b.val + 2, by omega⟩), ?_, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change a.val + 2 < b.val + 2; omega, ?_⟩
          change (embedTail w' ⟨b.val + 2, by omega⟩).val < (embedTail w' ⟨a.val + 2, by omega⟩).val
          dsimp [embedTail]
          have ea : (⟨a.val + 2 - 2, by omega⟩ : Fin (2 * j)) = a := Fin.ext (by dsimp; omega)
          have eb : (⟨b.val + 2 - 2, by omega⟩ : Fin (2 * j)) = b := Fin.ext (by dsimp; omega)
          rw [ea, eb]; omega
      -- Bijection `(t, y, w') -> tgtPerm y * embedTail w' * (blockSwap t)⁻¹` onto `pairMatchings (j + 1)`!
      let build (p : (Fin (j + 1) × Fin (2 * j + 1)) × Equiv.Perm (Fin (2 * j))) : Equiv.Perm (Fin (2 * (j + 1))) :=
        tgtPerm p.1.2 * embedTail p.2 * (blockSwap p.1.1)⁻¹
      -- Helper: `blockSwap t` preserves the `j` remaining pairs in order on coordinates `2..2j+1`!
      have hblockSwap_ge : ∀ (t : Fin (j + 1)) (u : Fin j),
          let s : Fin (j + 1) := if u.val < t.val then ⟨u.val, by omega⟩ else ⟨u.val + 1, by omega⟩
          blockSwap t ⟨2 + 2 * u.val, by omega⟩ = ⟨2 * s.val, by omega⟩ ∧
          blockSwap t ⟨2 + 2 * u.val + 1, by omega⟩ = ⟨2 * s.val + 1, by omega⟩ := by
        intro t u
        let s : Fin (j + 1) := if u.val < t.val then ⟨u.val, by omega⟩ else ⟨u.val + 1, by omega⟩
        have hord : ∀ (m : Fin (2 * j)),
            let img : Finset (Fin (2 * (j + 1))) :=
              Finset.univ.image (fun i : Fin 2 => (⟨2 * t.val + i.val, by omega⟩ : Fin (2 * (j + 1))))
            let comp := Finset.univ \ img
            have hc : comp.card = 2 * (j + 1) - 2 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
                Finset.card_univ, Fintype.card_fin]
            (comp.orderEmbOfFin hc ⟨m.val, by omega⟩).val = if m.val < 2 * t.val then m.val else m.val + 2 := by
          intro m
          let img : Finset (Fin (2 * (j + 1))) :=
            Finset.univ.image (fun i : Fin 2 => (⟨2 * t.val + i.val, by omega⟩ : Fin (2 * (j + 1))))
          let comp := Finset.univ \ img
          have hc : comp.card = 2 * (j + 1) - 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
              Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
              Finset.card_univ, Fintype.card_fin]
          let gfun : Fin (2 * (j + 1) - 2) → Fin (2 * (j + 1)) :=
            fun x => if x.val < 2 * t.val then ⟨x.val, by omega⟩ else ⟨x.val + 2, by omega⟩
          have hg_mono : StrictMono gfun := fun a b hab => by
            dsimp only [gfun]; simp only [Fin.lt_def] at hab ⊢; split_ifs <;> dsimp <;> omega
          have hg_mem : ∀ x : Fin (2 * (j + 1) - 2), gfun x ∈ comp := fun x =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
              rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
              have hv := congrArg Fin.val hi; dsimp only [gfun] at hv; split_ifs at hv <;> dsimp at hv <;> omega⟩
          let g' : Fin (2 * (j + 1) - 2) → comp := fun x => ⟨gfun x, hg_mem x⟩
          have hg'_bij : Function.Bijective g' :=
            (Fintype.bijective_iff_injective_and_card g').mpr
              ⟨fun a b h => hg_mono.injective (congrArg Subtype.val h), by rw [Fintype.card_fin, Fintype.card_coe, hc]⟩
          have hiso : comp.orderIsoOfFin hc = ⟨Equiv.ofBijective g' hg'_bij, fun {a b} => hg_mono.le_iff_le⟩ :=
            Subsingleton.elim _ _
          have hEq := congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp hiso) ⟨m.val, by omega⟩)
          change (comp.orderEmbOfFin hc ⟨m.val, by omega⟩).val = _
          rw [show comp.orderEmbOfFin hc ⟨m.val, by omega⟩ = gfun ⟨m.val, by omega⟩ from hEq]
          dsimp only [gfun]; split_ifs <;> rfl
        constructor
        · apply Fin.ext
          change ((if h : (⟨2 + 2 * u.val, by omega⟩ : Fin (2 * (j + 1))).val < 2 then _ else _) : Fin (2 * (j + 1))).val = _
          rw [dite_eq_right (by dsimp; omega)]
          have h1 := hord ⟨2 * u.val, by omega⟩; dsimp only at h1
          have he : (⟨(⟨2 + 2 * u.val, by omega⟩ : Fin (2 * (j + 1))).val - 2, by dsimp; omega⟩ : Fin (2 * (j + 1) - 2)) = ⟨2 * u.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [he, h1]; dsimp only [s]; split_ifs <;> dsimp <;> omega
        · apply Fin.ext
          change ((if h : (⟨2 + 2 * u.val + 1, by omega⟩ : Fin (2 * (j + 1))).val < 2 then _ else _) : Fin (2 * (j + 1))).val = _
          rw [dite_eq_right (by dsimp; omega)]
          have h1 := hord ⟨2 * u.val + 1, by omega⟩; dsimp only at h1
          have he : (⟨(⟨2 + 2 * u.val + 1, by omega⟩ : Fin (2 * (j + 1))).val - 2, by dsimp; omega⟩ : Fin (2 * (j + 1) - 2)) = ⟨2 * u.val + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [he, h1]; dsimp only [s]; split_ifs <;> dsimp <;> omega
      have hbij_sum : (∑ w ∈ pairMatchings (j + 1), (Equiv.Perm.sign w : ℝ)) =
          ∑ p ∈ ((Finset.univ : Finset (Fin (j + 1))) ×ˢ (Finset.univ : Finset (Fin (2 * j + 1)))) ×ˢ pairMatchings j,
            (Equiv.Perm.sign (build p) : ℝ) := by
        symm
        refine Finset.sum_bij (fun p _ => build p) ?_ ?_ ?_ (fun _ _ => rfl)
        · -- build p ∈ pairMatchings (j + 1)
          intro ⟨⟨t, y⟩, w'⟩ hp
          have hw' : ∀ u : Fin j, w' ⟨2 * u.val, by omega⟩ < w' ⟨2 * u.val + 1, by omega⟩ :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
          by_cases hst : s = t
          · subst hst
            have h0 : (blockSwap s)⁻¹ ⟨2 * s.val, by omega⟩ = ⟨0, by omega⟩ := by
              rw [Equiv.Perm.inv_eq_iff_eq]
              exact (prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (fun i : Fin 2 => (⟨2 * s.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) _ 0).symm
            have h1 : (blockSwap s)⁻¹ ⟨2 * s.val + 1, by omega⟩ = ⟨1, by omega⟩ := by
              rw [Equiv.Perm.inv_eq_iff_eq]
              exact (prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (fun i : Fin 2 => (⟨2 * s.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) _ 1).symm
            simp only [build, Equiv.Perm.coe_mul, Function.comp_apply, h0, h1]
            have he0 : embedTail w' ⟨0, by omega⟩ = ⟨0, by omega⟩ := by dsimp [embedTail]
            have he1 : embedTail w' ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
              dsimp [embedTail]; rw [dite_eq_left (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
            rw [he0, he1]
            have ht0 : tgtPerm y ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
              prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) _ 0
            have ht1 : tgtPerm y ⟨1, by omega⟩ = ⟨y.val + 1, by omega⟩ :=
              prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) _ 1
            rw [ht0, ht1]; change 0 < y.val + 1; omega
          · have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
            let u : Fin j := if h : s.val < t.val then ⟨s.val, by have := t.isLt; omega⟩ else ⟨s.val - 1, by have := s.isLt; omega⟩
            have hge := hblockSwap_ge t u
            have hs_eq : (if u.val < t.val then (⟨u.val, by omega⟩ : Fin (j + 1)) else ⟨u.val + 1, by omega⟩) = s := by
              apply Fin.ext; dsimp only [u]
              by_cases hlt : s.val < t.val <;> simp only [hlt, ↓reduceDIte] <;> split_ifs <;> dsimp <;> omega
            have h0 : (blockSwap t)⁻¹ ⟨2 * s.val, by omega⟩ = ⟨2 + 2 * u.val, by omega⟩ := by
              rw [Equiv.Perm.inv_eq_iff_eq]
              exact (hge.1.trans (Fin.ext (by dsimp; rw [hs_eq]))).symm
            have h1 : (blockSwap t)⁻¹ ⟨2 * s.val + 1, by omega⟩ = ⟨2 + 2 * u.val + 1, by omega⟩ := by
              rw [Equiv.Perm.inv_eq_iff_eq]
              exact (hge.2.trans (Fin.ext (by dsimp; rw [hs_eq]))).symm
            simp only [build, Equiv.Perm.coe_mul, Function.comp_apply, h0, h1]
            have he0 : embedTail w' ⟨2 + 2 * u.val, by omega⟩ = ⟨(w' ⟨2 * u.val, by omega⟩).val + 2, by omega⟩ := by
              dsimp only [embedTail, Equiv.coe_fn_mk]; rw [dite_eq_right (by omega)]
              exact Fin.ext (congrArg (fun z : Fin (2 * j) => (w' z).val + 2) (Fin.ext (by dsimp; omega)))
            have he1 : embedTail w' ⟨2 + 2 * u.val + 1, by omega⟩ = ⟨(w' ⟨2 * u.val + 1, by omega⟩).val + 2, by omega⟩ := by
              dsimp only [embedTail, Equiv.coe_fn_mk]; rw [dite_eq_right (by omega)]
              exact Fin.ext (congrArg (fun z : Fin (2 * j) => (w' z).val + 2) (Fin.ext (by dsimp; omega)))
            rw [he0, he1]
            dsimp only [tgtPerm]
            rw [prefixPerm_apply_ge_mono (by omega : 2 ≤ 2 * (j + 1))
              (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) (htgt_inj y) (by dsimp; omega) (by dsimp; omega)]
            have hlt := hw' u; simp only [Fin.lt_def] at hlt ⊢; omega
        · -- Injectivity of `build`
          intro ⟨⟨t₁, y₁⟩, w₁⟩ _ ⟨⟨t₂, y₂⟩, w₂⟩ _ heq
          have h01 : build ((t₁, y₁), w₁) ⟨2 * t₁.val, by omega⟩ = ⟨0, by omega⟩ := by
            simp only [build, Equiv.Perm.coe_mul, Function.comp_apply]
            have hb : (blockSwap t₁)⁻¹ ⟨2 * t₁.val, by omega⟩ = ⟨0, by omega⟩ := by
              rw [Equiv.Perm.inv_eq_iff_eq]
              exact (prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (fun i : Fin 2 => (⟨2 * t₁.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) _ 0).symm
            rw [hb, show embedTail w₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ by dsimp [embedTail]]
            exact prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (![⟨0, by omega⟩, ⟨y₁.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) _ 0
          have h02 : build ((t₂, y₂), w₂) ⟨2 * t₂.val, by omega⟩ = ⟨0, by omega⟩ := by
            simp only [build, Equiv.Perm.coe_mul, Function.comp_apply]
            have hb : (blockSwap t₂)⁻¹ ⟨2 * t₂.val, by omega⟩ = ⟨0, by omega⟩ := by
              rw [Equiv.Perm.inv_eq_iff_eq]
              exact (prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (fun i : Fin 2 => (⟨2 * t₂.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) _ 0).symm
            rw [hb, show embedTail w₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ by dsimp [embedTail]]
            exact prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (![⟨0, by omega⟩, ⟨y₂.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) _ 0
          have ht : t₁ = t₂ := by
            rw [heq] at h01
            have := congrArg Fin.val ((build ((t₂, y₂), w₂)).injective (h01.trans h02.symm))
            dsimp at this; exact Fin.ext (by omega)
          subst ht
          have hy : y₁ = y₂ := by
            have h11 : build ((t₁, y₁), w₁) ⟨2 * t₁.val + 1, by omega⟩ = ⟨y₁.val + 1, by omega⟩ := by
              simp only [build, Equiv.Perm.coe_mul, Function.comp_apply]
              have hb : (blockSwap t₁)⁻¹ ⟨2 * t₁.val + 1, by omega⟩ = ⟨1, by omega⟩ := by
                rw [Equiv.Perm.inv_eq_iff_eq]
                exact (prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (fun i : Fin 2 => (⟨2 * t₁.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) _ 1).symm
              rw [hb, show embedTail w₁ ⟨1, by omega⟩ = ⟨1, by omega⟩ by dsimp [embedTail]; rw [dite_eq_left (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]]
              exact prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (![⟨0, by omega⟩, ⟨y₁.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) _ 1
            have h12 : build ((t₁, y₂), w₂) ⟨2 * t₁.val + 1, by omega⟩ = ⟨y₂.val + 1, by omega⟩ := by
              simp only [build, Equiv.Perm.coe_mul, Function.comp_apply]
              have hb : (blockSwap t₁)⁻¹ ⟨2 * t₁.val + 1, by omega⟩ = ⟨1, by omega⟩ := by
                rw [Equiv.Perm.inv_eq_iff_eq]
                exact (prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (fun i : Fin 2 => (⟨2 * t₁.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) _ 1).symm
              rw [hb, show embedTail w₂ ⟨1, by omega⟩ = ⟨1, by omega⟩ by dsimp [embedTail]; rw [dite_eq_left (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]]
              exact prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (![⟨0, by omega⟩, ⟨y₂.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) _ 1
            rw [heq] at h11
            have := congrArg Fin.val (h11.symm.trans h12); dsimp at this; exact Fin.ext (by omega)
          subst hy
          have hw : w₁ = w₂ := by
            dsimp only [build] at heq
            have he2 : embedTail w₁ = embedTail w₂ := mul_left_cancel (mul_right_cancel heq)
            ext u
            have hu := congrArg (fun g : Equiv.Perm (Fin (2 * (j + 1))) => (g ⟨u.val + 2, by omega⟩).val) he2
            dsimp [embedTail] at hu
            have e : (⟨u.val + 2 - 2, by omega⟩ : Fin (2 * j)) = u := Fin.ext (by dsimp; omega)
            rw [e] at hu; omega
          subst hw; rfl
        · -- Surjectivity of `build` onto `pairMatchings (j + 1)`
          intro w hw
          have hpair : ∀ s : Fin (j + 1), w ⟨2 * s.val, by omega⟩ < w ⟨2 * s.val + 1, by omega⟩ :=
            (Finset.mem_filter.mp hw).2
          let x0 := w.symm ⟨0, by omega⟩
          have hx0_even : x0.val % 2 = 0 := by
            by_contra hodd
            let s : Fin (j + 1) := ⟨x0.val / 2, by omega⟩
            have hs1 : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * (j + 1))) = x0 := Fin.ext (by dsimp [s]; omega)
            have hlt := hpair s
            rw [hs1, w.apply_symm_apply] at hlt
            exact absurd hlt (by simp only [Fin.lt_def]; omega)
          let t : Fin (j + 1) := ⟨x0.val / 2, by omega⟩
          have ht0 : w ⟨2 * t.val, by omega⟩ = ⟨0, by omega⟩ := by
            have : (⟨2 * t.val, by omega⟩ : Fin (2 * (j + 1))) = x0 := Fin.ext (by dsimp [t]; omega)
            rw [this, w.apply_symm_apply]
          have ht1_pos : 0 < (w ⟨2 * t.val + 1, by omega⟩).val := by
            have hlt := hpair t; rw [ht0] at hlt; exact hlt
          let y : Fin (2 * j + 1) := ⟨(w ⟨2 * t.val + 1, by omega⟩).val - 1, by omega⟩
          let q : Equiv.Perm (Fin (2 * (j + 1))) := (tgtPerm y)⁻¹ * w * blockSwap t
          have hq0 : q ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            simp only [q, Equiv.Perm.coe_mul, Function.comp_apply]
            have hb0 : blockSwap t ⟨0, by omega⟩ = ⟨2 * t.val, by omega⟩ :=
              prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (fun i : Fin 2 => (⟨2 * t.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) _ 0
            rw [hb0, ht0, Equiv.Perm.inv_eq_iff_eq]
            exact (prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) _ 0).symm
          have hq1 : q ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
            simp only [q, Equiv.Perm.coe_mul, Function.comp_apply]
            have hb1 : blockSwap t ⟨1, by omega⟩ = ⟨2 * t.val + 1, by omega⟩ :=
              prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (fun i : Fin 2 => (⟨2 * t.val + i.val, by omega⟩ : Fin (2 * (j + 1)))) _ 1
            rw [hb1, Equiv.Perm.inv_eq_iff_eq]
            have hy1 : tgtPerm y ⟨1, by omega⟩ = ⟨y.val + 1, by omega⟩ :=
              prefixPerm_apply_lt (by omega : 2 ≤ 2 * (j + 1)) (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) _ 1
            rw [hy1]; exact Fin.ext (by dsimp [y]; omega)
          have hq_ge : ∀ x : Fin (2 * (j + 1)), 2 ≤ x.val → 2 ≤ (q x).val := by
            intro x hx
            by_contra hlt; push Not at hlt
            have h01 : q x = ⟨0, by omega⟩ ∨ q x = ⟨1, by omega⟩ := by
              rcases (by omega : (q x).val = 0 ∨ (q x).val = 1) with h | h <;> [left; right] <;> exact Fin.ext h
            rcases h01 with h | h
            · have := congrArg Fin.val (q.injective (h.trans hq0.symm)); dsimp at this; omega
            · have := congrArg Fin.val (q.injective (h.trans hq1.symm))
              dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
          let w' : Equiv.Perm (Fin (2 * j)) :=
            Equiv.ofBijective (fun u : Fin (2 * j) => ⟨(q ⟨u.val + 2, by omega⟩).val - 2, by
              have := hq_ge ⟨u.val + 2, by omega⟩ (by dsimp; omega); omega⟩)
              (Finite.injective_iff_bijective.mp fun u₁ u₂ h => by
                have hv := congrArg Fin.val h; dsimp at hv
                have hg1 := hq_ge ⟨u₁.val + 2, by omega⟩ (by dsimp; omega)
                have hg2 := hq_ge ⟨u₂.val + 2, by omega⟩ (by dsimp; omega)
                have hqeq : q ⟨u₁.val + 2, by omega⟩ = q ⟨u₂.val + 2, by omega⟩ := Fin.ext (by omega)
                have := congrArg Fin.val (q.injective hqeq); dsimp at this; exact Fin.ext (by omega))
          have hq_emb : embedTail w' = q := by
            ext x
            by_cases hx : x.val < 2
            · dsimp [embedTail]; rw [dite_eq_left hx]
              rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
              · have hx0 : x = ⟨0, by omega⟩ := Fin.ext h; rw [hx0, hq0]
              · have hx1 : x = ⟨1, by omega⟩ := Fin.ext h; rw [hx1, hq1]
            · dsimp [embedTail]; rw [dite_eq_right hx]
              have hge := hq_ge x (by omega)
              have heq : (⟨x.val - 2 + 2, by omega⟩ : Fin (2 * (j + 1))) = x := Fin.ext (by dsimp; omega)
              change ((q ⟨x.val - 2 + 2, by omega⟩).val - 2) + 2 = (q x).val
              rw [heq]; omega
          refine ⟨((t, y), w'), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => ?_⟩
            rcases hblockSwap_ge t u with ⟨hs0, hs1⟩
            let s : Fin (j + 1) := if u.val < t.val then ⟨u.val, by omega⟩ else ⟨u.val + 1, by omega⟩
            have hg0 := hq_ge ⟨2 + 2 * u.val, by omega⟩ (by dsimp; omega)
            have hg1 := hq_ge ⟨2 + 2 * u.val + 1, by omega⟩ (by dsimp; omega)
            have hqlt : q ⟨2 + 2 * u.val, by omega⟩ < q ⟨2 + 2 * u.val + 1, by omega⟩ := by
              rw [← prefixPerm_apply_ge_mono (by omega : 2 ≤ 2 * (j + 1))
                (![⟨0, by omega⟩, ⟨y.val + 1, by omega⟩] : Fin 2 → Fin (2 * (j + 1))) (htgt_inj y) hg0 hg1]
              change (tgtPerm y * q) ⟨2 + 2 * u.val, by omega⟩ < (tgtPerm y * q) ⟨2 + 2 * u.val + 1, by omega⟩
              have htq : tgtPerm y * q = w * blockSwap t := by dsimp only [q]; group
              rw [htq]; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hs0, hs1]
              exact hpair s
            change (q ⟨2 * u.val + 2, by omega⟩).val - 2 < (q ⟨2 * u.val + 1 + 2, by omega⟩).val - 2
            have e0 : (⟨2 * u.val + 2, by omega⟩ : Fin (2 * (j + 1))) = ⟨2 + 2 * u.val, by omega⟩ := Fin.ext (by dsimp; omega)
            have e1 : (⟨2 * u.val + 1 + 2, by omega⟩ : Fin (2 * (j + 1))) = ⟨2 + 2 * u.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [e0, e1]; simp only [Fin.lt_def] at hqlt; omega
          · dsimp only [build]; rw [hq_emb]; dsimp only [q]; group
      rw [hbij_sum]
      have hsign_build : ∀ p : (Fin (j + 1) × Fin (2 * j + 1)) × Equiv.Perm (Fin (2 * j)),
          (Equiv.Perm.sign (build p) : ℝ) = (-1 : ℝ) ^ p.1.2.val * (Equiv.Perm.sign p.2 : ℝ) := by
        intro ⟨⟨t, y⟩, w'⟩
        dsimp only [build]
        simp only [map_mul, map_inv, Units.val_mul, Int.cast_mul]
        have hinv_eq : ((((Equiv.Perm.sign (blockSwap t))⁻¹ : ℤˣ) : ℤ) : ℝ) =
            ((Equiv.Perm.sign (blockSwap t) : ℤ) : ℝ) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign (blockSwap t)) with h | h <;> simp [h]
        rw [hinv_eq, hblockSwap_sign t, htgtPerm_sign y, hembedTail_sign w', mul_one]
      rw [Finset.sum_congr rfl fun p _ => hsign_build p, Finset.sum_product, Finset.sum_product]
      simp_rw [← Finset.mul_sum, ih, ← Finset.sum_mul]
      have hodd : (∑ y ∈ (Finset.univ : Finset (Fin (2 * j + 1))), (-1 : ℝ) ^ y.val) = 1 := sum_neg_one_odd_fin j
      rw [Finset.sum_congr rfl (fun _ _ => hodd)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.factorial_succ]
      push_cast; ring

/-- **Master Prefix-Matching Signed Sum Theorem**:
For `r = s + 2 * j` and ANY predicate `P` on `Fin s → Fin r`, the signed sum over all permutations
`w : Equiv.Perm (Fin r)` whose `s`-prefix satisfies `P` and whose `j` trailing pairs
`(s + 2t, s + 2t + 1)` are each increasing equals `j! * ∑_{f injective, P f} prefixSign f`! -/
theorem sum_signed_prefix_matchings {s j r : ℕ} (hr : s + 2 * j = r)
    (P : (Fin s → Fin r) → Prop) [DecidablePred P] :
    (∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))).filter
      (fun w => P (fun i => w ⟨i.val, by omega⟩) ∧
        ∀ t : Fin j, w ⟨s + 2 * t.val, by omega⟩ < w ⟨s + 2 * t.val + 1, by omega⟩),
      (Equiv.Perm.sign w : ℝ)) =
    (j.factorial : ℝ) *
      ∑ f ∈ (Finset.univ : Finset (Fin s → Fin r)).filter (fun f => Function.Injective f ∧ P f),
        prefixSign f := by
  have hsr : s ≤ r := by omega
  -- Embed `w' : Equiv.Perm (Fin (2 * j))` into `Equiv.Perm (Fin r)` fixing `0..s-1`!
  let embedTailS (w' : Equiv.Perm (Fin (2 * j))) : Equiv.Perm (Fin r) :=
    let toFun : Fin r → Fin r := fun x =>
      if h : x.val < s then x else ⟨(w' ⟨x.val - s, by omega⟩).val + s, by omega⟩
    let invFun : Fin r → Fin r := fun x =>
      if h : x.val < s then x else ⟨(w'.symm ⟨x.val - s, by omega⟩).val + s, by omega⟩
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        dsimp only [toFun, invFun]
        by_cases hx : x.val < s
        · rw [dite_eq_left hx, dite_eq_left hx]
        · rw [dite_eq_right hx, dite_eq_right (by dsimp; omega)]
          apply Fin.ext; dsimp
          have he : (⟨(w' ⟨x.val - s, by omega⟩).val + s - s, by omega⟩ : Fin (2 * j)) = w' ⟨x.val - s, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [he, w'.symm_apply_apply]; dsimp; omega
      right_inv := fun x => by
        dsimp only [toFun, invFun]
        by_cases hx : x.val < s
        · rw [dite_eq_left hx, dite_eq_left hx]
        · rw [dite_eq_right hx, dite_eq_right (by dsimp; omega)]
          apply Fin.ext; dsimp
          have he : (⟨(w'.symm ⟨x.val - s, by omega⟩).val + s - s, by omega⟩ : Fin (2 * j)) = w'.symm ⟨x.val - s, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [he, w'.apply_symm_apply]; dsimp; omega }
  have hembed_sign : ∀ w' : Equiv.Perm (Fin (2 * j)),
      (Equiv.Perm.sign (embedTailS w') : ℝ) = (Equiv.Perm.sign w' : ℝ) := by
    intro w'
    rw [perm_sign_eq_neg_one_pow_invCount, perm_sign_eq_neg_one_pow_invCount]
    congr 1; unfold invCount
    have hges : ∀ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter
        (fun p => p.1 < p.2 ∧ embedTailS w' p.2 < embedTailS w' p.1), s ≤ p.1.val ∧ s ≤ p.2.val := by
      intro ⟨a, b⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨_, hlt, hinv⟩
      change a.val < b.val at hlt; change (embedTailS w' b).val < (embedTailS w' a).val at hinv
      dsimp [embedTailS] at hinv
      have ha : s ≤ a.val := by
        by_contra h; push Not at h; rw [dite_eq_left h] at hinv
        by_cases hb : b.val < s
        · rw [dite_eq_left hb] at hinv; omega
        · rw [dite_eq_right hb] at hinv; dsimp at hinv; omega
      exact ⟨ha, by dsimp; omega⟩
    refine Finset.card_bij
      (fun p hp => (⟨p.1.val - s, by have := (hges p hp).1; have := p.1.isLt; omega⟩,
        ⟨p.2.val - s, by have := (hges p hp).2; have := p.2.isLt; omega⟩)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      have ⟨ha, hb⟩ := hges (a, b) hp
      dsimp only at ha hb
      rcases Finset.mem_filter.mp hp with ⟨_, hlt, hinv⟩
      change a.val < b.val at hlt; change (embedTailS w' b).val < (embedTailS w' a).val at hinv
      dsimp [embedTailS] at hinv
      rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hinv; dsimp at hinv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change a.val - s < b.val - s; omega,
        by change (w' ⟨b.val - s, by omega⟩).val < (w' ⟨a.val - s, by omega⟩).val; omega⟩
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      have ⟨ha1, hb1⟩ := hges (a₁, b₁) h₁
      have ⟨ha2, hb2⟩ := hges (a₂, b₂) h₂
      dsimp only at ha1 hb1 ha2 hb2
      rcases Prod.mk.inj heq with ⟨e1, e2⟩
      have e1v : a₁.val - s = a₂.val - s := congrArg Fin.val e1
      have e2v : b₁.val - s = b₂.val - s := congrArg Fin.val e2
      exact Prod.ext (Fin.ext (show a₁.val = a₂.val by omega)) (Fin.ext (show b₁.val = b₂.val by omega))
    · intro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨_, hlt, hinv⟩
      change a.val < b.val at hlt; change (w' b).val < (w' a).val at hinv
      refine ⟨(⟨a.val + s, by omega⟩, ⟨b.val + s, by omega⟩), ?_, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change a.val + s < b.val + s; omega, ?_⟩
      change (embedTailS w' ⟨b.val + s, by omega⟩).val < (embedTailS w' ⟨a.val + s, by omega⟩).val
      dsimp only [embedTailS, Equiv.coe_fn_mk]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp
      have ea : (⟨a.val + s - s, by omega⟩ : Fin (2 * j)) = a := Fin.ext (by dsimp; omega)
      have eb : (⟨b.val + s - s, by omega⟩ : Fin (2 * j)) = b := Fin.ext (by dsimp; omega)
      rw [ea, eb]; omega
  let Fset := (Finset.univ : Finset (Fin s → Fin r)).filter (fun f => Function.Injective f ∧ P f)
  let Wset := (Finset.univ : Finset (Equiv.Perm (Fin r))).filter
    (fun w => P (fun i => w ⟨i.val, by omega⟩) ∧
      ∀ t : Fin j, w ⟨s + 2 * t.val, by omega⟩ < w ⟨s + 2 * t.val + 1, by omega⟩)
  -- Bijection `(f, w') ∈ Fset × pairMatchings j ↦ prefixPerm hsr f hf * embedTailS w'` onto `Wset`!
  have hbij : (∑ w ∈ Wset, (Equiv.Perm.sign w : ℝ)) =
      ∑ p ∈ Fset ×ˢ pairMatchings j, prefixSign p.1 * (Equiv.Perm.sign p.2 : ℝ) := by
    symm
    refine Finset.sum_bij (fun p hp => prefixPerm hsr p.1 (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2.1 * embedTailS p.2)
      ?_ ?_ ?_ ?_
    · intro ⟨f, w'⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hf_mem, hw_mem⟩
      rcases (Finset.mem_filter.mp hf_mem).2 with ⟨hf_inj, hf_P⟩
      have hw' : ∀ t : Fin j, w' ⟨2 * t.val, by omega⟩ < w' ⟨2 * t.val + 1, by omega⟩ :=
        (Finset.mem_filter.mp hw_mem).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hpfx : (fun i : Fin s => (prefixPerm hsr f hf_inj * embedTailS w') ⟨i.val, by omega⟩) = f := by
          funext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          have he : embedTailS w' ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by dsimp [embedTailS]; rw [dite_eq_left i.isLt]
          rw [he]; exact prefixPerm_apply_lt hsr f hf_inj i
        rw [hpfx]; exact hf_P
      · intro t
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have he0 : embedTailS w' ⟨s + 2 * t.val, by omega⟩ = ⟨(w' ⟨2 * t.val, by omega⟩).val + s, by omega⟩ := by
          dsimp only [embedTailS, Equiv.coe_fn_mk]; rw [dite_eq_right (by omega)]
          exact Fin.ext (congrArg (fun z : Fin (2 * j) => (w' z).val + s) (Fin.ext (by dsimp; omega)))
        have he1 : embedTailS w' ⟨s + 2 * t.val + 1, by omega⟩ = ⟨(w' ⟨2 * t.val + 1, by omega⟩).val + s, by omega⟩ := by
          dsimp only [embedTailS, Equiv.coe_fn_mk]; rw [dite_eq_right (by omega)]
          exact Fin.ext (congrArg (fun z : Fin (2 * j) => (w' z).val + s) (Fin.ext (by dsimp; omega)))
        rw [he0, he1, prefixPerm_apply_ge_mono hsr f hf_inj (by dsimp; omega) (by dsimp; omega)]
        have hlt := hw' t; simp only [Fin.lt_def] at hlt ⊢; omega
    · intro ⟨f₁, w₁⟩ h₁ ⟨f₂, w₂⟩ h₂ heq
      have hf1 := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2.1
      have hf2 := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2.1
      have hf_eq : f₁ = f₂ := by
        funext i
        have h1' : (prefixPerm hsr f₁ hf1 * embedTailS w₁) ⟨i.val, by omega⟩ = f₁ i := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          rw [show embedTailS w₁ ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ by dsimp [embedTailS]; rw [dite_eq_left i.isLt]]
          exact prefixPerm_apply_lt hsr f₁ hf1 i
        have h2' : (prefixPerm hsr f₂ hf2 * embedTailS w₂) ⟨i.val, by omega⟩ = f₂ i := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          rw [show embedTailS w₂ ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ by dsimp [embedTailS]; rw [dite_eq_left i.isLt]]
          exact prefixPerm_apply_lt hsr f₂ hf2 i
        rw [← h1', ← h2', heq]
      subst hf_eq
      have hw_eq : w₁ = w₂ := by
        have he2 : embedTailS w₁ = embedTailS w₂ := mul_left_cancel heq
        ext u
        have hu := congrArg (fun g : Equiv.Perm (Fin r) => (g ⟨u.val + s, by omega⟩).val) he2
        dsimp only [embedTailS, Equiv.coe_fn_mk] at hu
        rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hu; dsimp at hu
        have e : (⟨u.val + s - s, by omega⟩ : Fin (2 * j)) = u := Fin.ext (by dsimp; omega)
        rw [e] at hu; omega
      subst hw_eq; rfl
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwP, hwpair⟩
      let f : Fin s → Fin r := fun i => w ⟨i.val, by omega⟩
      have hf_inj : Function.Injective f := fun i₁ i₂ h => Fin.ext (by
        have := congrArg Fin.val (w.injective h); dsimp at this; omega)
      let q : Equiv.Perm (Fin r) := (prefixPerm hsr f hf_inj)⁻¹ * w
      have hq_lt : ∀ x : Fin r, x.val < s → q x = x := fun x hx => by
        simp only [q, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_eq_iff_eq]
        exact (prefixPerm_apply_lt hsr f hf_inj ⟨x.val, hx⟩).symm
      have hq_ge : ∀ x : Fin r, s ≤ x.val → s ≤ (q x).val := fun x hx => by
        by_contra hlt; push Not at hlt
        have h1 : q ⟨(q x).val, by omega⟩ = q x := by
          rw [hq_lt ⟨(q x).val, by omega⟩ (by dsimp; omega)]
        have := congrArg Fin.val (q.injective h1); dsimp at this; omega
      let w' : Equiv.Perm (Fin (2 * j)) :=
        Equiv.ofBijective (fun u : Fin (2 * j) => ⟨(q ⟨u.val + s, by omega⟩).val - s, by
          have := hq_ge ⟨u.val + s, by omega⟩ (by dsimp; omega); omega⟩)
          (Finite.injective_iff_bijective.mp fun u₁ u₂ h => by
            have hv := congrArg Fin.val h; dsimp at hv
            have hg1 := hq_ge ⟨u₁.val + s, by omega⟩ (by dsimp; omega)
            have hg2 := hq_ge ⟨u₂.val + s, by omega⟩ (by dsimp; omega)
            have hqeq : q ⟨u₁.val + s, by omega⟩ = q ⟨u₂.val + s, by omega⟩ := Fin.ext (by omega)
            have := congrArg Fin.val (q.injective hqeq); dsimp at this; exact Fin.ext (by omega))
      have hq_emb : embedTailS w' = q := by
        ext x
        by_cases hx : x.val < s
        · dsimp [embedTailS]; rw [dite_eq_left hx, hq_lt x hx]
        · dsimp [embedTailS]; rw [dite_eq_right hx]
          have hge := hq_ge x (by omega)
          have heq : (⟨x.val - s + s, by omega⟩ : Fin r) = x := Fin.ext (by dsimp; omega)
          change ((q ⟨x.val - s + s, by omega⟩).val - s) + s = (q x).val
          rw [heq]; omega
      refine ⟨(f, w'), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inj, hwP⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => ?_⟩⟩, ?_⟩
      · have hg0 := hq_ge ⟨s + 2 * t.val, by omega⟩ (by dsimp; omega)
        have hg1 := hq_ge ⟨s + 2 * t.val + 1, by omega⟩ (by dsimp; omega)
        have hqlt : q ⟨s + 2 * t.val, by omega⟩ < q ⟨s + 2 * t.val + 1, by omega⟩ := by
          rw [← prefixPerm_apply_ge_mono hsr f hf_inj hg0 hg1]
          change (prefixPerm hsr f hf_inj * q) ⟨s + 2 * t.val, by omega⟩ <
            (prefixPerm hsr f hf_inj * q) ⟨s + 2 * t.val + 1, by omega⟩
          have hpq : prefixPerm hsr f hf_inj * q = w := by dsimp only [q]; group
          rw [hpq]
          exact hwpair t
        change (q ⟨2 * t.val + s, by omega⟩).val - s < (q ⟨2 * t.val + 1 + s, by omega⟩).val - s
        have e0 : (⟨2 * t.val + s, by omega⟩ : Fin r) = ⟨s + 2 * t.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have e1 : (⟨2 * t.val + 1 + s, by omega⟩ : Fin r) = ⟨s + 2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [e0, e1]; simp only [Fin.lt_def] at hqlt; omega
      · rw [hq_emb]; simp only [q, mul_inv_cancel_left]
    · intro ⟨f, w'⟩ hp
      simp only [map_mul, Units.val_mul, Int.cast_mul, sign_prefixPerm, hembed_sign]
  rw [hbij, Finset.sum_product]
  simp_rw [← Finset.mul_sum, sum_signed_matchings j, ← Finset.sum_mul, mul_comm]
  rfl

end SignedMatchings

/-! ## Section 2: Elementary Interval Sums (`S_int, P_int, T_int`) and Table 2 (`tab:triple-cols`) -/

section TableTwoSums

/-- Interval alternating sum `S_int lo hi = sum_{lo <= x < hi} (-1)^x`. -/
def S_int (lo hi : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico lo hi, (-1 : ℝ) ^ x

/-- Interval alternating pair sum `P_int lo hi = sum_{lo <= x < y < hi} -(-1)^(x + y)`. -/
def P_int (lo hi : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico lo hi, ∑ y ∈ Finset.Ico (x + 1) hi, -((-1 : ℝ) ^ (x + y))

/-- Interval alternating triple sum `T_int lo hi = sum_{lo <= x < y < z < hi} -(-1)^(x + y + z)`. -/
def T_int (lo hi : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico lo hi, ∑ y ∈ Finset.Ico (x + 1) hi, ∑ z ∈ Finset.Ico (y + 1) hi,
    -((-1 : ℝ) ^ (x + y + z))

lemma S_int_eq {lo hi : ℕ} (h : lo ≤ hi) :
    S_int lo hi = if (hi - lo) % 2 = 0 then 0 else (-1 : ℝ) ^ lo := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [show lo + d - lo = d by omega]
  unfold S_int
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show lo + (d + 1) = (lo + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
      by_cases hd : d % 2 = 0
      · have hd1 : (d + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left hd, ite_eq_right hd1, zero_add, pow_add, show d = 2 * (d / 2) by omega, pow_mul]; norm_num
      · have hd1 : (d + 1) % 2 = 0 := by omega
        rw [ite_eq_right hd, ite_eq_left hd1, pow_add, show d = 2 * (d / 2) + 1 by omega, pow_succ, pow_mul]; norm_num

lemma P_int_eq {lo hi : ℕ} (h : lo ≤ hi) :
    P_int lo hi = (((hi - lo) / 2 : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [show lo + d - lo = d by omega]
  unfold P_int
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show lo + (d + 1) = (lo + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
        Finset.Ico_self, Finset.sum_empty, add_zero]
      have hstep : ∀ x ∈ Finset.Ico lo (lo + d),
          (∑ y ∈ Finset.Ico (x + 1) (lo + d + 1), -((-1 : ℝ) ^ (x + y))) =
          (∑ y ∈ Finset.Ico (x + 1) (lo + d), -((-1 : ℝ) ^ (x + y))) + -((-1 : ℝ) ^ (x + (lo + d))) := by
        intro x hx; exact Finset.sum_Ico_succ_top (by have := (Finset.mem_Ico.mp hx).2; omega) _
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih]
      have htail : (∑ x ∈ Finset.Ico lo (lo + d), -((-1 : ℝ) ^ (x + (lo + d)))) =
          -((-1 : ℝ) ^ (lo + d)) * S_int lo (lo + d) := by
        unfold S_int; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [pow_add]; ring
      rw [htail, S_int_eq (by omega), show lo + d - lo = d by omega]
      by_cases hd : d % 2 = 0
      · rw [ite_eq_left hd, mul_zero, add_zero, show (d + 1) / 2 = d / 2 by omega]
      · rw [ite_eq_right hd, show (d + 1) / 2 = d / 2 + 1 by omega]
        have hsign : -((-1 : ℝ) ^ (lo + d)) * (-1 : ℝ) ^ lo = 1 := by
          rw [pow_add, show d = 2 * (d / 2) + 1 by omega, pow_succ, pow_mul]
          have h2 : (-1 : ℝ) ^ lo * (-1 : ℝ) ^ lo = 1 := by rw [← mul_pow]; norm_num
          calc -((-1 : ℝ) ^ lo * (((-1 : ℝ) ^ 2) ^ (d / 2) * -1)) * (-1 : ℝ) ^ lo
              = ((-1 : ℝ) ^ lo * (-1 : ℝ) ^ lo) * ((-1 : ℝ) ^ 2) ^ (d / 2) := by ring
            _ = 1 := by rw [h2]; norm_num
        rw [hsign]; push_cast; ring

lemma T_int_eq {lo hi : ℕ} (h : lo ≤ hi) :
    T_int lo hi = if (hi - lo) % 2 = 0 then 0 else (-1 : ℝ) ^ lo * (((hi - lo) / 2 : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [show lo + d - lo = d by omega]
  unfold T_int
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show lo + (d + 1) = (lo + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
        Finset.Ico_self, Finset.sum_empty, add_zero]
      have hstep : ∀ x ∈ Finset.Ico lo (lo + d),
          (∑ y ∈ Finset.Ico (x + 1) (lo + d + 1), ∑ z ∈ Finset.Ico (y + 1) (lo + d + 1), -((-1 : ℝ) ^ (x + y + z))) =
          (∑ y ∈ Finset.Ico (x + 1) (lo + d), ∑ z ∈ Finset.Ico (y + 1) (lo + d), -((-1 : ℝ) ^ (x + y + z))) +
          (∑ y ∈ Finset.Ico (x + 1) (lo + d), -((-1 : ℝ) ^ (x + y + (lo + d)))) := by
        intro x hx
        rw [Finset.sum_Ico_succ_top (by have := (Finset.mem_Ico.mp hx).2; omega),
          Finset.Ico_self, Finset.sum_empty, add_zero]
        have hin : ∀ y ∈ Finset.Ico (x + 1) (lo + d),
            (∑ z ∈ Finset.Ico (y + 1) (lo + d + 1), -((-1 : ℝ) ^ (x + y + z))) =
            (∑ z ∈ Finset.Ico (y + 1) (lo + d), -((-1 : ℝ) ^ (x + y + z))) + -((-1 : ℝ) ^ (x + y + (lo + d))) :=
          fun y hy => Finset.sum_Ico_succ_top (by have := (Finset.mem_Ico.mp hy).2; omega) _
        rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih]
      have htail : (∑ x ∈ Finset.Ico lo (lo + d), ∑ y ∈ Finset.Ico (x + 1) (lo + d), -((-1 : ℝ) ^ (x + y + (lo + d)))) =
          (-1 : ℝ) ^ (lo + d) * P_int lo (lo + d) := by
        unfold P_int; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [pow_add]; ring
      rw [htail, P_int_eq (by omega), show lo + d - lo = d by omega]
      by_cases hd : d % 2 = 0
      · have hd1 : (d + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left hd, ite_eq_right hd1, zero_add, show (d + 1) / 2 = d / 2 by omega,
          pow_add, show d = 2 * (d / 2) by omega, pow_mul]; norm_num
      · have hd1 : (d + 1) % 2 = 0 := by omega
        rw [ite_eq_right hd, ite_eq_left hd1, pow_add, show d = 2 * (d / 2) + 1 by omega, pow_succ, pow_mul]
        norm_num

/-! ### Exact `prefixSign` Formulas for `s = 1, 3, 5` -/

lemma prefixSign_fin1 {r : ℕ} (f : Fin 1 → Fin r) :
    prefixSign f = (-1 : ℝ) ^ (f 0).val := by
  unfold prefixSign
  have hsum : (∑ i : Fin 1, (f i).val) = (f 0).val := by simp
  have hinv : ((Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨a, b⟩ _; fin_cases a; fin_cases b; simp
  rw [hsum, hinv]; simp

lemma prefixSign_fin3 {r : ℕ} (f : Fin 3 → Fin r) (h01 : f 0 < f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    prefixSign f =
      if f 0 < f 2 ∧ f 2 < f 1 then (-1 : ℝ) ^ ((f 0).val + (f 1).val + (f 2).val)
      else -((-1 : ℝ) ^ ((f 0).val + (f 1).val + (f 2).val)) := by
  unfold prefixSign
  have hsum : (∑ i : Fin 3, (f i).val) = (f 0).val + (f 1).val + (f 2).val := by
    rw [Fin.sum_univ_three]
  have hge3 : 3 ≤ (f 0).val + (f 1).val + (f 2).val := by
    have h01v : (f 0).val < (f 1).val := h01
    have h02v : (f 0).val ≠ (f 2).val := fun h => h02 (Fin.ext h)
    have h12v : (f 1).val ≠ (f 2).val := fun h => h12 (Fin.ext h)
    omega
  -- Compute inversion count directly among the 3 pairs `(0,1), (0,2), (1,2)`!
  have hinv_set : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)) =
      ({((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3)).filter
        (fun p => f p.2 < f p.1) := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  have hinv_card : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)).card =
      if f 2 < f 0 then 2 else if f 2 < f 1 then 1 else 0 := by
    rw [hinv_set]
    have hne01 : ¬ f 1 < f 0 := not_lt.mpr (le_of_lt h01)
    by_cases hc1 : f 2 < f 0
    · have hc2 : f 2 < f 1 := lt_trans hc1 h01
      rw [ite_eq_left hc1]
      have hEq : ({((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3)).filter
          (fun p => f p.2 < f p.1) = {((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [hne01, hc1, hc2]
      rw [hEq, Finset.card_pair (by decide)]
    · rw [ite_eq_right hc1]
      by_cases hc2 : f 2 < f 1
      · rw [ite_eq_left hc2]
        have hEq : ({((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3)).filter
            (fun p => f p.2 < f p.1) = {((1 : Fin 3), (2 : Fin 3))} := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [hne01, hc1, hc2]
        rw [hEq, Finset.card_singleton]
      · rw [ite_eq_right hc2]
        have hEq : ({((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3)).filter
            (fun p => f p.2 < f p.1) = ∅ := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [hne01, hc1, hc2]
        rw [hEq, Finset.card_empty]
  rw [hsum, hinv_card, show 3 * (3 - 1) / 2 = 3 by decide]
  have hneg3 : ∀ m : ℕ, 3 ≤ m → (-1 : ℝ) ^ (m - 3) = -((-1 : ℝ) ^ m) := fun m hm => by
    have h1 : m = (m - 3) + 3 := by omega
    conv_rhs => rw [h1, pow_add]
    norm_num
  by_cases hc1 : f 2 < f 0
  · rw [ite_eq_left hc1, ite_eq_right (by intro h; exact lt_asymm hc1 h.1)]
    rw [pow_add, hneg3 _ hge3]; norm_num
  · rw [ite_eq_right hc1]
    by_cases hc2 : f 2 < f 1
    · have h02lt : f 0 < f 2 := lt_of_le_of_ne (not_lt.mp hc1) h02
      rw [ite_eq_left hc2, ite_eq_left ⟨h02lt, hc2⟩, pow_add, hneg3 _ hge3]; norm_num
    · rw [ite_eq_right hc2, ite_eq_right (by intro h; exact hc2 h.2), add_zero, hneg3 _ hge3]

/-- Swapping `f 3` and `f 4` in an injective `f : Fin 5 → Fin r` negates `prefixSign f`! -/
lemma prefixSign_fin5_swap34 {r : ℕ} (f : Fin 5 → Fin r) (hf : Function.Injective f) :
    let g : Fin 5 → Fin r := fun i => f (Equiv.swap (3 : Fin 5) 4 i)
    prefixSign g = -prefixSign f := by
  intro g
  have hsr : 5 ≤ r := by
    have := Fintype.card_le_of_injective f hf
    simpa using this
  have hg : Function.Injective g := hf.comp (Equiv.swap (3 : Fin 5) 4).injective
  rw [← sign_prefixPerm hsr f hf, ← sign_prefixPerm hsr g hg]
  -- `prefixPerm hsr g hg = prefixPerm hsr f hf * embedSwap34`!
  let sw : Equiv.Perm (Fin r) := Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩
  have hEq : prefixPerm hsr g hg = prefixPerm hsr f hf * sw := by
    ext x
    by_cases hx : x.val < 5
    · have hx' : x = ⟨(⟨x.val, hx⟩ : Fin 5).val, lt_of_lt_of_le hx hsr⟩ := Fin.ext rfl
      rw [hx', prefixPerm_apply_lt]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, sw, g]
      have hsw_val : (Equiv.swap (⟨3, by omega⟩ : Fin r) ⟨4, by omega⟩ ⟨x.val, lt_of_lt_of_le hx hsr⟩) =
          ⟨(Equiv.swap (3 : Fin 5) 4 ⟨x.val, hx⟩).val, lt_of_lt_of_le (Equiv.swap (3 : Fin 5) 4 ⟨x.val, hx⟩).isLt hsr⟩ := by
        have h5 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by omega
        rcases h5 with h | h | h | h | h <;>
          (apply Fin.ext; simp [Equiv.swap_apply_def, Fin.ext_iff, h])
      rw [hsw_val, prefixPerm_apply_lt]
    · have hsw_fix : sw x = x := by
        dsimp only [sw]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hsw_fix]
      simp only [prefixPerm, Equiv.ofBijective_apply, dite_eq_right hx]
      have himg : (Finset.univ.image g : Finset (Fin r)) = Finset.univ.image f := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
        exact ⟨fun ⟨i, hi⟩ => ⟨Equiv.swap 3 4 i, hi⟩,
          fun ⟨i, hi⟩ => ⟨Equiv.swap 3 4 i, by simpa using hi⟩⟩
      congr 1; simp only [himg]
  rw [hEq, map_mul, Units.val_mul, Int.cast_mul]
  have hsw_ne : (⟨3, by omega⟩ : Fin r) ≠ ⟨4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  rw [Equiv.Perm.sign_swap hsw_ne]; simp

/-- Pointwise cancellation on any 4-subset `X ⊆ Fin r \ {d2}`: summing `prefixSign (t0 < t1 < t2, d1, d2)`
over the 4 choices of `d1 ∈ X` gives `0`! -/
lemma sum_prefixSign_fin5_four_subset {r : ℕ} (d2 : Fin r) (X : Finset (Fin r))
    (hX : X.card = 4) (hd2 : d2 ∉ X) :
    (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter
      (fun f => Function.Injective f ∧ f 0 < f 1 ∧ f 1 < f 2 ∧
        f 0 ∈ X ∧ f 1 ∈ X ∧ f 2 ∈ X ∧ f 3 ∈ X ∧ f 4 = d2), prefixSign f) = 0 := by
  let e : Fin 4 ↪o Fin r := X.orderEmbOfFin hX
  -- Biject the 4 functions with `u : Fin 4` (choosing `f 3 = e u`, and `{f 0 < f 1 < f 2} = X \ {e u}`)!
  let mkF (u : Fin 4) : Fin 5 → Fin r :=
    ![e (if (0 : ℕ) < u.val then ⟨0, by omega⟩ else ⟨1, by omega⟩),
      e (if (1 : ℕ) < u.val then ⟨1, by omega⟩ else ⟨2, by omega⟩),
      e (if (2 : ℕ) < u.val then ⟨2, by omega⟩ else ⟨3, by omega⟩),
      e u, d2]
  have hmkF_inj : ∀ u : Fin 4, Function.Injective (mkF u) := by
    intro u a b h
    have hne : ∀ v : Fin 4, e v ≠ d2 := fun v heq => hd2 (heq ▸ Finset.orderEmbOfFin_mem X hX v)
    fin_cases u <;> fin_cases a <;> fin_cases b <;> simp [mkF] at h ⊢
    all_goals first
      | exact absurd h (hne _)
      | exact absurd h.symm (hne _)
  have hsum4 : (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter
      (fun f => Function.Injective f ∧ f 0 < f 1 ∧ f 1 < f 2 ∧
        f 0 ∈ X ∧ f 1 ∈ X ∧ f 2 ∈ X ∧ f 3 ∈ X ∧ f 4 = d2), prefixSign f) =
      ∑ u : Fin 4, prefixSign (mkF u) := by
    symm
    refine Finset.sum_bij (fun u _ => mkF u) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkF_inj u, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · fin_cases u <;> simp [mkF, OrderEmbedding.lt_iff_lt]
      · fin_cases u <;> simp [mkF, OrderEmbedding.lt_iff_lt]
      · fin_cases u <;> exact Finset.orderEmbOfFin_mem X hX _
      · fin_cases u <;> exact Finset.orderEmbOfFin_mem X hX _
      · fin_cases u <;> exact Finset.orderEmbOfFin_mem X hX _
      · exact Finset.orderEmbOfFin_mem X hX u
    · intro u₁ _ u₂ _ h
      have := congrFun h 3; dsimp [mkF] at this; exact e.injective this
    · intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hfinj, h01, h12, h0X, h1X, h2X, h3X, h4⟩
      have hmem_rng : ∀ x ∈ X, ∃ v : Fin 4, e v = x := fun x hx => by
        have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        exact this
      rcases hmem_rng (f 0) h0X with ⟨v0, hv0⟩
      rcases hmem_rng (f 1) h1X with ⟨v1, hv1⟩
      rcases hmem_rng (f 2) h2X with ⟨v2, hv2⟩
      rcases hmem_rng (f 3) h3X with ⟨v3, hv3⟩
      refine ⟨v3, Finset.mem_univ _, ?_⟩
      have h01' : v0.val < v1.val := e.lt_iff_lt.mp (by rw [hv0, hv1]; exact h01)
      have h12' : v1.val < v2.val := e.lt_iff_lt.mp (by rw [hv1, hv2]; exact h12)
      have h03' : v0.val ≠ v3.val := fun h => by
        have := hfinj (hv0.symm.trans (congrArg e (Fin.ext h)) |>.trans hv3); exact absurd this (by decide)
      have h13' : v1.val ≠ v3.val := fun h => by
        have := hfinj (hv1.symm.trans (congrArg e (Fin.ext h)) |>.trans hv3); exact absurd this (by decide)
      have h23' : v2.val ≠ v3.val := fun h => by
        have := hfinj (hv2.symm.trans (congrArg e (Fin.ext h)) |>.trans hv3); exact absurd this (by decide)
      have ev0 : v0 = if (0 : ℕ) < v3.val then (0 : Fin 4) else (1 : Fin 4) :=
        Fin.ext (by have := v0.isLt; have := v1.isLt; have := v2.isLt; have := v3.isLt; split_ifs <;> dsimp <;> omega)
      have ev1 : v1 = if (1 : ℕ) < v3.val then (1 : Fin 4) else (2 : Fin 4) :=
        Fin.ext (by have := v0.isLt; have := v1.isLt; have := v2.isLt; have := v3.isLt; split_ifs <;> dsimp <;> omega)
      have ev2 : v2 = if (2 : ℕ) < v3.val then (2 : Fin 4) else (3 : Fin 4) :=
        Fin.ext (by have := v0.isLt; have := v1.isLt; have := v2.isLt; have := v3.isLt; split_ifs <;> dsimp <;> omega)
      funext i
      fin_cases i
      · dsimp [mkF]; rw [← ev0, hv0]
      · dsimp [mkF]; rw [← ev1, hv1]
      · dsimp [mkF]; rw [← ev2, hv2]
      · dsimp [mkF]; exact hv3
      · dsimp [mkF]; exact h4.symm
  rw [hsum4, Fin.sum_univ_four]
  -- Pair `u = 0` with `u = 1` (differs by swapping 0th and 3rd entries -> odd!) and `u = 2` with `u = 3`!
  have hpair_neg : ∀ u₁ u₂ : Fin 4,
      (∃ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = -1 ∧ ∀ i, mkF u₂ i = mkF u₁ (σ i)) →
      prefixSign (mkF u₂) = -prefixSign (mkF u₁) := by
    intro u₁ u₂ ⟨σ, hσ_sgn, hσ_eq⟩
    have hsr : 5 ≤ r := by have := Fintype.card_le_of_injective (mkF u₁) (hmkF_inj u₁); simpa using this
    rw [← sign_prefixPerm hsr (mkF u₁) (hmkF_inj u₁), ← sign_prefixPerm hsr (mkF u₂) (hmkF_inj u₂)]
    let σr : Equiv.Perm (Fin r) :=
      Equiv.ofBijective (fun x : Fin r => if h : x.val < 5 then ⟨(σ ⟨x.val, h⟩).val, by omega⟩ else x)
        (Finite.injective_iff_bijective.mp fun x y hxy => by
          by_cases hx : x.val < 5 <;> by_cases hy : y.val < 5
          · rw [dite_eq_left hx, dite_eq_left hy] at hxy
            have hv : (σ ⟨x.val, hx⟩).val = (σ ⟨y.val, hy⟩).val := congrArg (Fin.val (n := r)) hxy
            have := congrArg Fin.val (σ.injective (Fin.ext hv))
            exact Fin.ext this
          · rw [dite_eq_left hx, dite_eq_right hy] at hxy
            have := congrArg (Fin.val (n := r)) hxy; dsimp at this; omega
          · rw [dite_eq_right hx, dite_eq_left hy] at hxy
            have := congrArg (Fin.val (n := r)) hxy; dsimp at this; omega
          · rw [dite_eq_right hx, dite_eq_right hy] at hxy; exact hxy)
    have hσr_app : ∀ x : Fin r, σr x = if h : x.val < 5 then ⟨(σ ⟨x.val, h⟩).val, by omega⟩ else x := fun _ => rfl
    have hEq : prefixPerm hsr (mkF u₂) (hmkF_inj u₂) = prefixPerm hsr (mkF u₁) (hmkF_inj u₁) * σr := by
      ext x
      by_cases hx : x.val < 5
      · have hx' : x = ⟨(⟨x.val, hx⟩ : Fin 5).val, lt_of_lt_of_le hx hsr⟩ := Fin.ext rfl
        rw [hx', prefixPerm_apply_lt]
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have hσx : σr ⟨x.val, lt_of_lt_of_le hx hsr⟩ = ⟨(σ ⟨x.val, hx⟩).val, lt_of_lt_of_le (σ ⟨x.val, hx⟩).isLt hsr⟩ := by
          rw [hσr_app, dite_eq_left hx]
        rw [hσx, prefixPerm_apply_lt, hσ_eq]
      · have hfix : σr x = x := by rw [hσr_app, dite_eq_right hx]
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix]
        simp only [prefixPerm, Equiv.ofBijective_apply, dite_eq_right hx]
        have himg : (Finset.univ.image (mkF u₂) : Finset (Fin r)) = Finset.univ.image (mkF u₁) := by
          ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => ⟨σ i, by rw [← hσ_eq]; exact hi⟩,
            fun ⟨i, hi⟩ => ⟨σ.symm i, by rw [hσ_eq, σ.apply_symm_apply]; exact hi⟩⟩
        have hord_congr : ∀ (s₁ s₂ : Finset (Fin r)) (h₁ : s₁.card = r - 5) (h₂ : s₂.card = r - 5),
            s₁ = s₂ → s₁.orderEmbOfFin h₁ ⟨x.val - 5, by omega⟩ = s₂.orderEmbOfFin h₂ ⟨x.val - 5, by omega⟩ := by
          rintro s _ h₁ h₂ rfl; rfl
        exact congrArg (Fin.val (n := r)) (hord_congr (Finset.univ \ Finset.univ.image (mkF u₂))
          (Finset.univ \ Finset.univ.image (mkF u₁)) _ _ (by rw [himg]))
    have hσr_sgn : (Equiv.Perm.sign σr : ℝ) = -1 := by
      rw [perm_sign_eq_neg_one_pow_invCount]
      have hσ_sgnR : (Equiv.Perm.sign σ : ℝ) = -1 := by rw [hσ_sgn]; simp
      rw [perm_sign_eq_neg_one_pow_invCount] at hσ_sgnR
      rw [← hσ_sgnR]; congr 1; unfold invCount
      have hlt5 : ∀ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2 ∧ σr p.2 < σr p.1),
          p.1.val < 5 ∧ p.2.val < 5 := by
        intro ⟨a, b⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hinv⟩
        have hb5 : b.val < 5 := by
          by_contra hge; push Not at hge
          rw [hσr_app b, dite_eq_right (by omega), hσr_app a] at hinv
          split_ifs at hinv with h1
          · exact absurd hinv (by simp only [Fin.lt_def]; omega)
          · exact lt_asymm hlt hinv
        exact ⟨lt_trans hlt hb5, hb5⟩
      refine Finset.card_bij
        (fun p hp => (⟨p.1.val, (hlt5 p hp).1⟩, ⟨p.2.val, (hlt5 p hp).2⟩)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        have ⟨ha5, hb5⟩ := hlt5 (a, b) hp
        dsimp only at ha5 hb5
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hinv⟩
        rw [hσr_app a, hσr_app b, dite_eq_left ha5, dite_eq_left hb5] at hinv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hinv⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        rcases Prod.mk.inj h with ⟨e1, e2⟩
        have e1v : a₁.val = a₂.val := congrArg (Fin.val (n := 5)) e1
        have e2v : b₁.val = b₂.val := congrArg (Fin.val (n := 5)) e2
        exact Prod.ext (Fin.ext e1v) (Fin.ext e2v)
      · intro ⟨a, b⟩ hab
        rcases Finset.mem_filter.mp hab with ⟨_, hlt, hinv⟩
        refine ⟨(⟨a.val, lt_of_lt_of_le a.isLt hsr⟩, ⟨b.val, lt_of_lt_of_le b.isLt hsr⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
        rw [hσr_app, hσr_app, dite_eq_left a.isLt, dite_eq_left b.isLt]; exact hinv
    rw [hEq, map_mul, Units.val_mul, Int.cast_mul, hσr_sgn]; ring
  have h01 : prefixSign (mkF 1) = -prefixSign (mkF 0) :=
    hpair_neg 0 1 ⟨Equiv.swap 0 3, Equiv.Perm.sign_swap (by decide), fun i => by fin_cases i <;> rfl⟩
  have h23 : prefixSign (mkF 3) = -prefixSign (mkF 2) :=
    hpair_neg 2 3 ⟨Equiv.swap 2 3, Equiv.Perm.sign_swap (by decide), fun i => by fin_cases i <;> rfl⟩
  rw [h01, h23]; ring

/-! ### Elementary `Fin 3` Prefix Sums and Exact Table 2 (`tab:triple-cols`) Coefficient Identities -/

/-- Helper: reindex injective `f : Fin 3 → Fin r` with `f 0 < f 1` as triples `(x, y, z) ∈ Fin r × Fin r × Fin r`. -/
lemma sum_pfx3_eq_triple {r : ℕ} (P : ℕ → ℕ → ℕ → Prop) [∀ x y z, Decidable (P x y z)] :
    (∑ f ∈ (Finset.univ : Finset (Fin 3 → Fin r)).filter
      (fun f => Function.Injective f ∧ f 0 < f 1 ∧ P (f 0).val (f 1).val (f 2).val), prefixSign f) =
    ∑ x ∈ Finset.range r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.range r,
      if z ≠ x ∧ z ≠ y ∧ P x y z then
        (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
      else 0 := by
  let S := (Finset.range r ×ˢ (Finset.range r ×ˢ Finset.range r)).filter
    (fun t => t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧ P t.1 t.2.1 t.2.2)
  have hsig : (∑ x ∈ Finset.range r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.range r,
      if z ≠ x ∧ z ≠ y ∧ P x y z then
        (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
      else 0) =
      ∑ t ∈ S, (if t.1 < t.2.2 ∧ t.2.2 < t.2.1 then (-1 : ℝ) ^ (t.1 + t.2.1 + t.2.2) else -((-1 : ℝ) ^ (t.1 + t.2.1 + t.2.2))) := by
    simp only [S, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsub : Finset.Ico (x + 1) r = (Finset.range r).filter (fun y => x < y) := by
      ext y; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    · rw [ite_eq_left hxy]; refine Finset.sum_congr rfl fun z _ => by simp only [hxy, true_and]
    · rw [ite_eq_right hxy]; symm; exact Finset.sum_eq_zero fun z _ => by simp only [hxy, false_and, ↓reduceIte]
  rw [hsig]
  refine Finset.sum_bij (fun f _ => ((f 0).val, ((f 1).val, (f 2).val))) ?_ ?_ ?_ ?_
  · intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hfinj, h01, hP⟩
    have h02 : (f 2).val ≠ (f 0).val := fun h => absurd (hfinj (Fin.ext h)) (by decide)
    have h12 : (f 2).val ≠ (f 1).val := fun h => absurd (hfinj (Fin.ext h)) (by decide)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (f 0).isLt,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (f 1).isLt, Finset.mem_range.mpr (f 2).isLt⟩⟩,
      h01, h02, h12, hP⟩
  · intro f₁ _ f₂ _ h
    rcases Prod.mk.inj h with ⟨e0, h23⟩
    rcases Prod.mk.inj h23 with ⟨e1, e2⟩
    funext i; fin_cases i <;> exact Fin.ext (by assumption)
  · intro ⟨x, ⟨y, z⟩⟩ ht
    rcases Finset.mem_filter.mp ht with ⟨hS, hxy, hzx, hzy, hP⟩
    dsimp only at hxy hzx hzy hP
    rcases Finset.mem_product.mp hS with ⟨hx, hyz⟩
    rcases Finset.mem_product.mp hyz with ⟨hy, hz⟩
    have hxr : x < r := Finset.mem_range.mp hx
    have hyr : y < r := Finset.mem_range.mp hy
    have hzr : z < r := Finset.mem_range.mp hz
    let f : Fin 3 → Fin r := ![⟨x, hxr⟩, ⟨y, hyr⟩, ⟨z, hzr⟩]
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hxy, hP⟩, rfl⟩
    intro a b h; fin_cases a <;> fin_cases b <;> simp [f, Fin.ext_iff] at h ⊢ <;> omega
  · intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hfinj, h01, _⟩
    have h02 : f 0 ≠ f 2 := fun h => absurd (hfinj h) (by decide)
    have h12 : f 1 ≠ f 2 := fun h => absurd (hfinj h) (by decide)
    rw [prefixSign_fin3 f h01 h02 h12]; rfl

/-- Same-interval `Fin 3` sum: `x < y` and `z` all in `[lo, hi)` (distinct) sums to `T_int lo hi`! -/
lemma sum_triple_same_Ico (lo hi : ℕ) (_h : lo ≤ hi) :
    (∑ x ∈ Finset.Ico lo hi, ∑ y ∈ Finset.Ico (x + 1) hi, ∑ z ∈ Finset.Ico lo hi,
      if z ≠ x ∧ z ≠ y then
        (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
      else 0) = T_int lo hi := by
  -- Split `z ∈ Ico lo hi` into `Ico lo x`, `Ico (x+1) y`, `Ico (y+1) hi`!
  have hinner : ∀ x ∈ Finset.Ico lo hi, ∀ y ∈ Finset.Ico (x + 1) hi,
      (∑ z ∈ Finset.Ico lo hi,
        if z ≠ x ∧ z ≠ y then
          (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
        else 0) =
      (∑ z ∈ Finset.Ico lo x, -((-1 : ℝ) ^ (x + y + z))) +
      (∑ z ∈ Finset.Ico (x + 1) y, (-1 : ℝ) ^ (x + y + z)) +
      (∑ z ∈ Finset.Ico (y + 1) hi, -((-1 : ℝ) ^ (x + y + z))) := by
    intro x hx y hy
    rcases Finset.mem_Ico.mp hx with ⟨hlo_x, hx_hi⟩
    rcases Finset.mem_Ico.mp hy with ⟨hxy, hy_hi⟩
    have hpart : Finset.Ico lo hi =
        Finset.Ico lo x ∪ {x} ∪ Finset.Ico (x + 1) y ∪ {y} ∪ Finset.Ico (y + 1) hi := by
      ext z; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Ico lo x) {x} := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
    have hd2 : Disjoint (Finset.Ico lo x ∪ {x}) (Finset.Ico (x + 1) y) := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
    have hd3 : Disjoint (Finset.Ico lo x ∪ {x} ∪ Finset.Ico (x + 1) y) {y} := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
    have hd4 : Disjoint (Finset.Ico lo x ∪ {x} ∪ Finset.Ico (x + 1) y ∪ {y}) (Finset.Ico (y + 1) hi) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
    rw [hpart, Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_singleton, Finset.sum_singleton]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun z hz => by
          have := (Finset.mem_Ico.mp hz).2; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      · refine Finset.sum_congr rfl fun z hz => by
          rcases Finset.mem_Ico.mp hz with ⟨h1, h2⟩; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · refine Finset.sum_congr rfl fun z hz => by
        have := (Finset.mem_Ico.mp hz).1; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hinner x hx y hy]
  simp_rw [Finset.sum_add_distrib]
  -- Express all three triple sums over non-dependent subsets of `Ico lo hi ×ˢ (Ico lo hi ×ˢ Ico lo hi)`!
  let I := Finset.Ico lo hi
  let T3 := (I ×ˢ (I ×ˢ I)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  have hT3 : T_int lo hi = ∑ t ∈ T3, -((-1 : ℝ) ^ (t.1 + t.2.1 + t.2.2)) := by
    unfold T_int
    simp only [T3, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h1 : Finset.Ico (u + 1) hi = I.filter (fun v => u < v) := by
      ext v; simp only [I, Finset.mem_Ico, Finset.mem_filter]; have := (Finset.mem_Ico.mp hu).1; omega
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    by_cases huv : u < v
    · rw [ite_eq_left huv]
      have h2 : Finset.Ico (v + 1) hi = I.filter (fun w => v < w) := by
        ext w; simp only [I, Finset.mem_Ico, Finset.mem_filter]; have := (Finset.mem_Ico.mp hv).1; omega
      rw [h2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => by simp only [huv, true_and]
    · rw [ite_eq_right huv]; symm; exact Finset.sum_eq_zero fun w _ => by simp only [huv, false_and, ↓reduceIte]
  have h1_eq : (∑ x ∈ Finset.Ico lo hi, ∑ y ∈ Finset.Ico (x + 1) hi, ∑ z ∈ Finset.Ico lo x, -((-1 : ℝ) ^ (x + y + z))) =
      T_int lo hi := by
    rw [hT3]
    have hL : (∑ x ∈ Finset.Ico lo hi, ∑ y ∈ Finset.Ico (x + 1) hi, ∑ z ∈ Finset.Ico lo x, -((-1 : ℝ) ^ (x + y + z))) =
        ∑ t ∈ (I ×ˢ (I ×ˢ I)).filter (fun t => t.1 < t.2.1 ∧ t.2.2 < t.1), -((-1 : ℝ) ^ (t.1 + t.2.1 + t.2.2)) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h1 : Finset.Ico (x + 1) hi = I.filter (fun y => x < y) := by
        ext y; simp only [I, Finset.mem_Ico, Finset.mem_filter]; have := (Finset.mem_Ico.mp hx).1; omega
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x < y
      · rw [ite_eq_left hxy]
        have h2 : Finset.Ico lo x = I.filter (fun z => z < x) := by
          ext z; simp only [I, Finset.mem_Ico, Finset.mem_filter]; have := (Finset.mem_Ico.mp hx).2; omega
        rw [h2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => by simp only [hxy, true_and]
      · rw [ite_eq_right hxy]; symm; exact Finset.sum_eq_zero fun z _ => by simp only [hxy, false_and, ↓reduceIte]
    rw [hL]
    refine Finset.sum_bij (fun t _ => (t.2.2, (t.1, t.2.1))) ?_ ?_ ?_ ?_
    · intro ⟨x, ⟨y, z⟩⟩ ht; simp only [T3, Finset.mem_filter, Finset.mem_product] at ht ⊢; tauto
    · intro ⟨x₁, ⟨y₁, z₁⟩⟩ _ ⟨x₂, ⟨y₂, z₂⟩⟩ _ heq
      rcases Prod.mk.inj heq with ⟨ez, hxy⟩; rcases Prod.mk.inj hxy with ⟨ex, ey⟩; subst ex; subst ey; subst ez; rfl
    · intro ⟨u, ⟨v, w⟩⟩ ht; simp only [T3, Finset.mem_filter, Finset.mem_product] at ht
      exact ⟨(v, (w, u)), by simp only [Finset.mem_filter, Finset.mem_product]; tauto, rfl⟩
    · intro ⟨x, ⟨y, z⟩⟩ _; congr 2; ring
  have h2_eq : (∑ x ∈ Finset.Ico lo hi, ∑ y ∈ Finset.Ico (x + 1) hi, ∑ z ∈ Finset.Ico (x + 1) y, (-1 : ℝ) ^ (x + y + z)) =
      -T_int lo hi := by
    rw [hT3, ← Finset.sum_neg_distrib]
    simp_rw [neg_neg]
    have hL : (∑ x ∈ Finset.Ico lo hi, ∑ y ∈ Finset.Ico (x + 1) hi, ∑ z ∈ Finset.Ico (x + 1) y, (-1 : ℝ) ^ (x + y + z)) =
        ∑ t ∈ (I ×ˢ (I ×ˢ I)).filter (fun t => t.1 < t.2.2 ∧ t.2.2 < t.2.1), (-1 : ℝ) ^ (t.1 + t.2.1 + t.2.2) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h1 : Finset.Ico (x + 1) hi = I.filter (fun y => x < y) := by
        ext y; simp only [I, Finset.mem_Ico, Finset.mem_filter]; have := (Finset.mem_Ico.mp hx).1; omega
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases hxy : x < y
      · rw [ite_eq_left hxy]
        have h2 : Finset.Ico (x + 1) y = I.filter (fun z => x < z ∧ z < y) := by
          ext z; simp only [I, Finset.mem_Ico, Finset.mem_filter]
          have := (Finset.mem_Ico.mp hx).1; have := (Finset.mem_Ico.mp hy).2; omega
        rw [h2, Finset.sum_filter]
      · rw [ite_eq_right hxy]; symm; exact Finset.sum_eq_zero fun z _ => by rw [ite_eq_right (by omega)]
    rw [hL]
    refine Finset.sum_bij (fun t _ => (t.1, (t.2.2, t.2.1))) ?_ ?_ ?_ ?_
    · intro ⟨x, ⟨y, z⟩⟩ ht; simp only [T3, Finset.mem_filter, Finset.mem_product] at ht ⊢; tauto
    · intro ⟨x₁, ⟨y₁, z₁⟩⟩ _ ⟨x₂, ⟨y₂, z₂⟩⟩ _ heq
      rcases Prod.mk.inj heq with ⟨ex, hzy⟩; rcases Prod.mk.inj hzy with ⟨ez, ey⟩; subst ex; subst ey; subst ez; rfl
    · intro ⟨u, ⟨v, w⟩⟩ ht; simp only [T3, Finset.mem_filter, Finset.mem_product] at ht
      exact ⟨(u, (w, v)), by simp only [Finset.mem_filter, Finset.mem_product]; tauto, rfl⟩
    · intro ⟨x, ⟨y, z⟩⟩ _; congr 1; ring
  have h3_eq : (∑ x ∈ Finset.Ico lo hi, ∑ y ∈ Finset.Ico (x + 1) hi, ∑ z ∈ Finset.Ico (y + 1) hi, -((-1 : ℝ) ^ (x + y + z))) =
      T_int lo hi := rfl
  rw [h1_eq, h2_eq, h3_eq]; ring

/-- Cancellation helper: when `y, z` range over the same interval `[lo, hi)` (distinct) and `x < lo`:
`∑_{y, z ∈ Ico lo hi, z ≠ y} (if x < z ∧ z < y then (-1)^(x+y+z) else -(-1)^(x+y+z)) = 0`! -/
lemma sum_cancel_yz_Ico (x lo hi : ℕ) (hxl : x < lo) :
    (∑ y ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
      if z ≠ x ∧ z ≠ y then
        (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
      else 0) = 0 := by
  have hsym : ∀ y ∈ Finset.Ico lo hi, ∀ z ∈ Finset.Ico lo hi,
      (if z ≠ x ∧ z ≠ y then
        (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
      else 0) +
      (if y ≠ x ∧ y ≠ z then
        (if x < y ∧ y < z then (-1 : ℝ) ^ (x + z + y) else -((-1 : ℝ) ^ (x + z + y)))
      else 0) = 0 := by
    intro y hy z hz
    have hylo : lo ≤ y := (Finset.mem_Ico.mp hy).1
    have hzlo : lo ≤ z := (Finset.mem_Ico.mp hz).1
    by_cases hyz : y = z
    · subst hyz; simp
    · rcases lt_or_gt_of_ne hyz with hlt | hgt
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [show x + z + y = x + y + z by omega]; ring
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
        rw [show x + z + y = x + y + z by omega]; ring
  set S := ∑ y ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
    if z ≠ x ∧ z ≠ y then
      (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
    else 0
  have h2S : S + S = 0 := by
    calc S + S = (∑ y ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
          if z ≠ x ∧ z ≠ y then (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z))) else 0) +
        (∑ y ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
          if y ≠ x ∧ y ≠ z then (if x < y ∧ y < z then (-1 : ℝ) ^ (x + z + y) else -((-1 : ℝ) ^ (x + z + y))) else 0) := by
          congr 1; dsimp only [S]; exact Finset.sum_comm
      _ = ∑ y ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
          ((if z ≠ x ∧ z ≠ y then (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z))) else 0) +
           (if y ≠ x ∧ y ≠ z then (if x < y ∧ y < z then (-1 : ℝ) ^ (x + z + y) else -((-1 : ℝ) ^ (x + z + y))) else 0)) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun z hz => hsym y hy z hz
  linarith

/-- Symmetric cancellation helper: when `x, z` range over `[lo, hi)` (distinct) and `hi <= y`! -/
lemma sum_cancel_xz_Ico (y lo hi : ℕ) (hhy : hi ≤ y) :
    (∑ x ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
      if z ≠ x ∧ z ≠ y then
        (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
      else 0) = 0 := by
  have hsym : ∀ x ∈ Finset.Ico lo hi, ∀ z ∈ Finset.Ico lo hi,
      (if z ≠ x ∧ z ≠ y then
        (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
      else 0) +
      (if x ≠ z ∧ x ≠ y then
        (if z < x ∧ x < y then (-1 : ℝ) ^ (z + y + x) else -((-1 : ℝ) ^ (z + y + x)))
      else 0) = 0 := by
    intro x hx z hz
    have hxhi : x < hi := (Finset.mem_Ico.mp hx).2
    have hzhi : z < hi := (Finset.mem_Ico.mp hz).2
    by_cases hxz : x = z
    · subst hxz; simp
    · rcases lt_or_gt_of_ne hxz with hlt | hgt
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
        rw [show z + y + x = x + y + z by omega]; ring
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [show z + y + x = x + y + z by omega]; ring
  set S := ∑ x ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
    if z ≠ x ∧ z ≠ y then
      (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
    else 0
  have h2S : S + S = 0 := by
    calc S + S = (∑ x ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
          if z ≠ x ∧ z ≠ y then (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z))) else 0) +
        (∑ x ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
          if x ≠ z ∧ x ≠ y then (if z < x ∧ x < y then (-1 : ℝ) ^ (z + y + x) else -((-1 : ℝ) ^ (z + y + x))) else 0) := by
          congr 1; dsimp only [S]; exact Finset.sum_comm
      _ = ∑ x ∈ Finset.Ico lo hi, ∑ z ∈ Finset.Ico lo hi,
          ((if z ≠ x ∧ z ≠ y then (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z))) else 0) +
           (if x ≠ z ∧ x ≠ y then (if z < x ∧ x < y then (-1 : ℝ) ^ (z + y + x) else -((-1 : ℝ) ^ (z + y + x))) else 0)) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun z hz => hsym x hx z hz
  linarith

/-- Disjoint interval helper: `x < y` in `[lo1, hi1)` and `z` in `[lo2, hi2)` with `hi1 <= lo2` or `hi2 <= lo1`
gives `P_int lo1 hi1 * S_int lo2 hi2`! -/
lemma sum_triple_disjoint_Ico {lo1 hi1 lo2 hi2 : ℕ} (hdj : hi1 ≤ lo2 ∨ hi2 ≤ lo1) :
    (∑ x ∈ Finset.Ico lo1 hi1, ∑ y ∈ Finset.Ico (x + 1) hi1, ∑ z ∈ Finset.Ico lo2 hi2,
      if z ≠ x ∧ z ≠ y then
        (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
      else 0) = P_int lo1 hi1 * S_int lo2 hi2 := by
  unfold P_int S_int
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
  rcases Finset.mem_Ico.mp hy with ⟨h3, h4⟩
  rcases Finset.mem_Ico.mp hz with ⟨h5, h6⟩
  have hne : z ≠ x ∧ z ≠ y := by rcases hdj with h | h <;> omega
  have hnotmid : ¬ (x < z ∧ z < y) := by rcases hdj with h | h <;> omega
  rw [ite_eq_left hne, ite_eq_right hnotmid, pow_add]; ring

/-- Split an `Ico lo hi` sum at `mid` (`lo <= mid <= hi`). -/
lemma sum_Ico_split {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (f : ℕ → ℝ) :
    (∑ x ∈ Finset.Ico lo hi, f x) = (∑ x ∈ Finset.Ico lo mid, f x) + (∑ x ∈ Finset.Ico mid hi, f x) :=
  (Finset.sum_Ico_consecutive f h1 h2).symm

/-- Exact evaluation of the single-assignment mixed prefix sum `mixedOne r rt rd gt gd` for all 6 pairs `(rt, rd)`! -/
def mixedPred (rt rd gt gd x y z : ℕ) : Prop :=
  (if rt = 0 then gt ≤ x else if rt = 1 then x < gt ∧ gt ≤ y else y < gt) ∧
  (if rd = 0 then gd ≤ z else z < gd)

instance (rt rd gt gd x y z : ℕ) : Decidable (mixedPred rt rd gt gd x y z) := by
  unfold mixedPred; infer_instance

noncomputable def mixedSum (r rt rd gt gd : ℕ) : ℝ :=
  ∑ f ∈ (Finset.univ : Finset (Fin 3 → Fin r)).filter
    (fun f => Function.Injective f ∧ f 0 < f 1 ∧ mixedPred rt rd gt gd (f 0).val (f 1).val (f 2).val),
    prefixSign f

lemma eval_mixedOne {r gt gd : ℕ} (_rt _rd : ℕ) (hgt : gt ≤ r) (hgd : gd ≤ r) :
    (gt ≤ gd → mixedSum r 0 0 gt gd = P_int gt gd * S_int gd r + T_int gd r) ∧
    (gd ≤ gt → mixedSum r 0 0 gt gd = S_int gd gt * P_int gt r + T_int gt r) ∧
    (gt ≤ gd → mixedSum r 2 1 gt gd = P_int 0 gt * S_int gt gd + T_int 0 gt) ∧
    (gd ≤ gt → mixedSum r 2 1 gt gd = S_int 0 gd * P_int gd gt + T_int 0 gd) ∧
    (gt ≤ gd → mixedSum r 0 1 gt gd = S_int 0 gt * P_int gt r + T_int gt gd + S_int gt gd * P_int gd r) ∧
    (gd ≤ gt → mixedSum r 0 1 gt gd = S_int 0 gd * P_int gt r) ∧
    (gt ≤ gd → mixedSum r 2 0 gt gd = P_int 0 gt * S_int gd r) ∧
    (gd ≤ gt → mixedSum r 2 0 gt gd = P_int 0 gd * S_int gd gt + T_int gd gt + P_int 0 gt * S_int gt r) ∧
    (gt ≤ gd → mixedSum r 1 0 gt gd = -(S_int 0 gt * S_int gt gd * S_int gd r)) ∧
    (gd ≤ gt → mixedSum r 1 0 gt gd = S_int 0 gd * S_int gd gt * S_int gt r) ∧
    (gt ≤ gd → mixedSum r 1 1 gt gd = S_int 0 gt * S_int gt gd * S_int gd r) ∧
    (gd ≤ gt → mixedSum r 1 1 gt gd = -(S_int 0 gd * S_int gd gt * S_int gt r)) := by
  -- Common shorthand for the `(x, y, z)` integrand:
  let F (x y z : ℕ) : ℝ :=
    if z ≠ x ∧ z ≠ y then
      (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
    else 0
  have hM_eq : ∀ rt' rd', mixedSum r rt' rd' gt gd =
      ∑ x ∈ Finset.Ico 0 r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.Ico 0 r,
        if mixedPred rt' rd' gt gd x y z then F x y z else 0 := by
    intro rt' rd'
    unfold mixedSum
    rw [sum_pfx3_eq_triple (mixedPred rt' rd' gt gd)]
    simp only [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    dsimp only [F]; by_cases h1 : z ≠ x ∧ z ≠ y <;> by_cases h2 : mixedPred rt' rd' gt gd x y z <;> simp [h1, h2]
  -- Helper to restrict ranges of `x, y, z` for `rt = 0`, `rt = 2`, `rt = 1`!
  have hM0 : ∀ (loZ hiZ : ℕ), loZ ≤ hiZ → hiZ ≤ r →
      (∑ x ∈ Finset.Ico 0 r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.Ico 0 r,
        if (gt ≤ x ∧ loZ ≤ z ∧ z < hiZ) then F x y z else 0) =
      ∑ x ∈ Finset.Ico gt r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.Ico loZ hiZ, F x y z := by
    intro loZ hiZ h1 h2
    rw [sum_Ico_split (Nat.zero_le gt) hgt]
    have hlow : (∑ x ∈ Finset.Ico 0 gt, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.Ico 0 r,
        if (gt ≤ x ∧ loZ ≤ z ∧ z < hiZ) then F x y z else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        have := (Finset.mem_Ico.mp hx).2; rw [ite_eq_right (by omega)]
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun _ _ => ?_
    have hgx : gt ≤ x := (Finset.mem_Ico.mp hx).1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext z; simp only [Finset.mem_filter, Finset.mem_Ico]; omega) fun _ _ => rfl
  have hM2 : ∀ (loZ hiZ : ℕ), loZ ≤ hiZ → hiZ ≤ r →
      (∑ x ∈ Finset.Ico 0 r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.Ico 0 r,
        if (y < gt ∧ loZ ≤ z ∧ z < hiZ) then F x y z else 0) =
      ∑ x ∈ Finset.Ico 0 gt, ∑ y ∈ Finset.Ico (x + 1) gt, ∑ z ∈ Finset.Ico loZ hiZ, F x y z := by
    intro loZ hiZ h1 h2
    rw [sum_Ico_split (Nat.zero_le gt) hgt]
    have hhi : (∑ x ∈ Finset.Ico gt r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.Ico 0 r,
        if (y < gt ∧ loZ ≤ z ∧ z < hiZ) then F x y z else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun _ _ => by
        have := (Finset.mem_Ico.mp hx).1; have := (Finset.mem_Ico.mp hy).1; rw [ite_eq_right (by omega)]
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxlt : x + 1 ≤ gt := (Finset.mem_Ico.mp hx).2
    rw [sum_Ico_split hxlt hgt]
    have hhi2 : (∑ y ∈ Finset.Ico gt r, ∑ z ∈ Finset.Ico 0 r,
        if (y < gt ∧ loZ ≤ z ∧ z < hiZ) then F x y z else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun _ _ => by
        have := (Finset.mem_Ico.mp hy).1; rw [ite_eq_right (by omega)]
    rw [hhi2, add_zero]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hygt : y < gt := (Finset.mem_Ico.mp hy).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext z; simp only [Finset.mem_filter, Finset.mem_Ico]; omega) fun _ _ => rfl
  have hM1 : ∀ (loZ hiZ : ℕ), loZ ≤ hiZ → hiZ ≤ r →
      (∑ x ∈ Finset.Ico 0 r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.Ico 0 r,
        if ((x < gt ∧ gt ≤ y) ∧ loZ ≤ z ∧ z < hiZ) then F x y z else 0) =
      ∑ x ∈ Finset.Ico 0 gt, ∑ y ∈ Finset.Ico gt r, ∑ z ∈ Finset.Ico loZ hiZ, F x y z := by
    intro loZ hiZ h1 h2
    rw [sum_Ico_split (Nat.zero_le gt) hgt]
    have hhi : (∑ x ∈ Finset.Ico gt r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.Ico 0 r,
        if ((x < gt ∧ gt ≤ y) ∧ loZ ≤ z ∧ z < hiZ) then F x y z else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        have := (Finset.mem_Ico.mp hx).1; rw [ite_eq_right (by omega)]
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxlt : x + 1 ≤ gt := (Finset.mem_Ico.mp hx).2
    rw [sum_Ico_split hxlt hgt]
    have hlo2 : (∑ y ∈ Finset.Ico (x + 1) gt, ∑ z ∈ Finset.Ico 0 r,
        if ((x < gt ∧ gt ≤ y) ∧ loZ ≤ z ∧ z < hiZ) then F x y z else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun _ _ => by
        have := (Finset.mem_Ico.mp hy).2; rw [ite_eq_right (by omega)]
    rw [hlo2, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hxgt : x < gt := (Finset.mem_Ico.mp hx).2
    have hgy : gt ≤ y := (Finset.mem_Ico.mp hy).1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext z; simp only [Finset.mem_filter, Finset.mem_Ico]; omega) fun _ _ => rfl
  -- Helper: split `(x < y in Ico lo hi)` at `mid` (`lo <= mid <= hi`) into `(x<y in [lo,mid)) + (x in [lo,mid), y in [mid,hi)) + (x<y in [mid,hi))`!
  have hxy_split : ∀ (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) (G : ℕ → ℕ → ℝ),
      (∑ x ∈ Finset.Ico lo hi, ∑ y ∈ Finset.Ico (x + 1) hi, G x y) =
      (∑ x ∈ Finset.Ico lo mid, ∑ y ∈ Finset.Ico (x + 1) mid, G x y) +
      (∑ x ∈ Finset.Ico lo mid, ∑ y ∈ Finset.Ico mid hi, G x y) +
      (∑ x ∈ Finset.Ico mid hi, ∑ y ∈ Finset.Ico (x + 1) hi, G x y) := by
    intro lo mid hi h1 h2 G
    rw [sum_Ico_split h1 h2]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxm : x + 1 ≤ mid := (Finset.mem_Ico.mp hx).2
    exact sum_Ico_split hxm h2 (G x)
  -- Three-disjoint-intervals helper:
  have h3disj_lt : ∀ (a b c d : ℕ), a ≤ b → b ≤ c → c ≤ d →
      (∑ x ∈ Finset.Ico a b, ∑ y ∈ Finset.Ico b c, ∑ z ∈ Finset.Ico c d, F x y z) =
      -(S_int a b * S_int b c * S_int c d) := by
    intro a b c d hab hbc hcd
    unfold S_int
    have h1 : ∀ x ∈ Finset.Ico a b, ∀ y ∈ Finset.Ico b c, ∀ z ∈ Finset.Ico c d,
        F x y z = -((-1 : ℝ) ^ x * (-1 : ℝ) ^ y * (-1 : ℝ) ^ z) := by
      intro x hx y hy z hz
      rcases Finset.mem_Ico.mp hx with ⟨_, h1⟩; rcases Finset.mem_Ico.mp hy with ⟨h2, h3⟩; rcases Finset.mem_Ico.mp hz with ⟨h4, _⟩
      dsimp only [F]; rw [ite_eq_left (by omega), ite_eq_right (by omega), pow_add, pow_add]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => h1 x hx y hy z hz]
    simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have h3disj_mid : ∀ (a b c d : ℕ), a ≤ b → b ≤ c → c ≤ d →
      (∑ x ∈ Finset.Ico a b, ∑ y ∈ Finset.Ico c d, ∑ z ∈ Finset.Ico b c, F x y z) =
      S_int a b * S_int b c * S_int c d := by
    intro a b c d hab hbc hcd
    unfold S_int
    have h1 : ∀ x ∈ Finset.Ico a b, ∀ y ∈ Finset.Ico c d, ∀ z ∈ Finset.Ico b c,
        F x y z = (-1 : ℝ) ^ x * (-1 : ℝ) ^ y * (-1 : ℝ) ^ z := by
      intro x hx y hy z hz
      rcases Finset.mem_Ico.mp hx with ⟨_, h1⟩; rcases Finset.mem_Ico.mp hy with ⟨h2, _⟩; rcases Finset.mem_Ico.mp hz with ⟨h3, h4⟩
      dsimp only [F]; rw [ite_eq_left (by omega), ite_eq_left (by omega), pow_add, pow_add]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => h1 x hx y hy z hz]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  -- Helper rewriting `mixedPred` to `(cond_xy ∧ loZ ≤ z ∧ z < hiZ)` for `z ∈ Ico 0 r`!
  have hMP : ∀ rt' rd' loZ hiZ,
      (∀ z < r, (if rd' = 0 then gd ≤ z else z < gd) ↔ (loZ ≤ z ∧ z < hiZ)) →
      mixedSum r rt' rd' gt gd = ∑ x ∈ Finset.Ico 0 r, ∑ y ∈ Finset.Ico (x + 1) r, ∑ z ∈ Finset.Ico 0 r,
        if ((if rt' = 0 then gt ≤ x else if rt' = 1 then x < gt ∧ gt ≤ y else y < gt) ∧ loZ ≤ z ∧ z < hiZ) then F x y z else 0 := by
    intro rt' rd' loZ hiZ hz
    rw [hM_eq]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z hzr => ?_
    have hzr' : z < r := (Finset.mem_Ico.mp hzr).2
    have heq : mixedPred rt' rd' gt gd x y z ↔
        ((if rt' = 0 then gt ≤ x else if rt' = 1 then x < gt ∧ gt ≤ y else y < gt) ∧ loZ ≤ z ∧ z < hiZ) := by
      unfold mixedPred; rw [hz z hzr']
    simp only [heq]
  have hZ0 : ∀ z < r, (if (0 : ℕ) = 0 then gd ≤ z else z < gd) ↔ (gd ≤ z ∧ z < r) := fun z hz => by simp [hz]
  have hZ1 : ∀ z < r, (if (1 : ℕ) = 0 then gd ≤ z else z < gd) ↔ (0 ≤ z ∧ z < gd) := fun z _ => by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. M 0 0, gt <= gd
    intro hle; rw [hMP 0 0 gd r hZ0]; simp only [↓reduceIte]; rw [hM0 gd r hgd le_rfl]
    rw [hxy_split gt gd r hle hgd]
    rw [sum_triple_disjoint_Ico (Or.inl le_rfl), sum_triple_same_Ico gd r hgd]
    have h0 : (∑ x ∈ Finset.Ico gt gd, ∑ y ∈ Finset.Ico gd r, ∑ z ∈ Finset.Ico gd r, F x y z) = 0 :=
      Finset.sum_eq_zero fun x hx => sum_cancel_yz_Ico x gd r (Finset.mem_Ico.mp hx).2
    rw [h0, add_zero]
  · -- 2. M 0 0, gd <= gt
    intro hle; rw [hMP 0 0 gd r hZ0]; simp only [↓reduceIte]; rw [hM0 gd r hgd le_rfl]
    simp_rw [sum_Ico_split hle hgt (fun z => F _ _ z), Finset.sum_add_distrib]
    rw [sum_triple_disjoint_Ico (Or.inr le_rfl), sum_triple_same_Ico gt r hgt]; ring
  · -- 3. M 2 1, gt <= gd
    intro hle; rw [hMP 2 1 0 gd hZ1]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [hM2 0 gd (Nat.zero_le gd) hgd]
    simp_rw [sum_Ico_split (Nat.zero_le gt) hle (fun z => F _ _ z), Finset.sum_add_distrib]
    rw [sum_triple_same_Ico 0 gt (Nat.zero_le gt), sum_triple_disjoint_Ico (Or.inl le_rfl)]; ring
  · -- 4. M 2 1, gd <= gt
    intro hle; rw [hMP 2 1 0 gd hZ1]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [hM2 0 gd (Nat.zero_le gd) hgd]
    rw [hxy_split 0 gd gt (Nat.zero_le gd) hle]
    rw [sum_triple_same_Ico 0 gd (Nat.zero_le gd), sum_triple_disjoint_Ico (Or.inr le_rfl)]
    have h0 : (∑ x ∈ Finset.Ico 0 gd, ∑ y ∈ Finset.Ico gd gt, ∑ z ∈ Finset.Ico 0 gd, F x y z) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y hy => sum_cancel_xz_Ico y 0 gd (Finset.mem_Ico.mp hy).1
    rw [h0, add_zero]; ring
  · -- 5. M 0 1, gt <= gd
    intro hle; rw [hMP 0 1 0 gd hZ1]; simp only [↓reduceIte]; rw [hM0 0 gd (Nat.zero_le gd) hgd]
    simp_rw [sum_Ico_split (Nat.zero_le gt) hle (fun z => F _ _ z), Finset.sum_add_distrib]
    rw [sum_triple_disjoint_Ico (Or.inr le_rfl)]
    rw [hxy_split gt gd r hle hgd]
    rw [sum_triple_same_Ico gt gd hle, sum_triple_disjoint_Ico (Or.inr le_rfl)]
    have h0 : (∑ x ∈ Finset.Ico gt gd, ∑ y ∈ Finset.Ico gd r, ∑ z ∈ Finset.Ico gt gd, F x y z) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y hy => sum_cancel_xz_Ico y gt gd (Finset.mem_Ico.mp hy).1
    rw [h0, add_zero]; ring
  · -- 6. M 0 1, gd <= gt
    intro hle; rw [hMP 0 1 0 gd hZ1]; simp only [↓reduceIte]; rw [hM0 0 gd (Nat.zero_le gd) hgd]
    rw [sum_triple_disjoint_Ico (Or.inr hle)]; ring
  · -- 7. M 2 0, gt <= gd
    intro hle; rw [hMP 2 0 gd r hZ0]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [hM2 gd r hgd le_rfl]
    exact sum_triple_disjoint_Ico (Or.inl hle)
  · -- 8. M 2 0, gd <= gt
    intro hle; rw [hMP 2 0 gd r hZ0]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [hM2 gd r hgd le_rfl]
    simp_rw [sum_Ico_split hle hgt (fun z => F _ _ z), Finset.sum_add_distrib]
    rw [sum_triple_disjoint_Ico (Or.inl le_rfl)]
    rw [hxy_split 0 gd gt (Nat.zero_le gd) hle]
    rw [sum_triple_disjoint_Ico (Or.inl le_rfl), sum_triple_same_Ico gd gt hle]
    have h0 : (∑ x ∈ Finset.Ico 0 gd, ∑ y ∈ Finset.Ico gd gt, ∑ z ∈ Finset.Ico gd gt, F x y z) = 0 :=
      Finset.sum_eq_zero fun x hx => sum_cancel_yz_Ico x gd gt (Finset.mem_Ico.mp hx).2
    rw [h0, add_zero]
  · -- 9. M 1 0, gt <= gd
    intro hle; rw [hMP 1 0 gd r hZ0]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rw [hM1 gd r hgd le_rfl]
    simp_rw [sum_Ico_split hle hgd (fun y => ∑ z ∈ Finset.Ico gd r, F _ y z), Finset.sum_add_distrib]
    rw [h3disj_lt 0 gt gd r (Nat.zero_le gt) hle hgd]
    have h0 : (∑ x ∈ Finset.Ico 0 gt, ∑ y ∈ Finset.Ico gd r, ∑ z ∈ Finset.Ico gd r, F x y z) = 0 :=
      Finset.sum_eq_zero fun x hx => sum_cancel_yz_Ico x gd r (lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hle)
    rw [h0, add_zero]
  · -- 10. M 1 0, gd <= gt
    intro hle; rw [hMP 1 0 gd r hZ0]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rw [hM1 gd r hgd le_rfl]
    simp_rw [sum_Ico_split hle hgt (fun z => F _ _ z), Finset.sum_add_distrib]
    have h0 : (∑ x ∈ Finset.Ico 0 gt, ∑ y ∈ Finset.Ico gt r, ∑ z ∈ Finset.Ico gt r, F x y z) = 0 :=
      Finset.sum_eq_zero fun x hx => sum_cancel_yz_Ico x gt r (Finset.mem_Ico.mp hx).2
    rw [h0, add_zero]
    rw [sum_Ico_split (Nat.zero_le gd) hle]
    rw [h3disj_mid 0 gd gt r (Nat.zero_le gd) hle hgt]
    have h0' : (∑ x ∈ Finset.Ico gd gt, ∑ y ∈ Finset.Ico gt r, ∑ z ∈ Finset.Ico gd gt, F x y z) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y hy => sum_cancel_xz_Ico y gd gt (Finset.mem_Ico.mp hy).1
    rw [h0', add_zero]
  · -- 11. M 1 1, gt <= gd
    intro hle; rw [hMP 1 1 0 gd hZ1]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rw [hM1 0 gd (Nat.zero_le gd) hgd]
    simp_rw [sum_Ico_split (Nat.zero_le gt) hle (fun z => F _ _ z), Finset.sum_add_distrib]
    have h0 : (∑ x ∈ Finset.Ico 0 gt, ∑ y ∈ Finset.Ico gt r, ∑ z ∈ Finset.Ico 0 gt, F x y z) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y hy => sum_cancel_xz_Ico y 0 gt (Finset.mem_Ico.mp hy).1
    rw [h0, zero_add]
    simp_rw [sum_Ico_split hle hgd (fun y => ∑ z ∈ Finset.Ico gt gd, F _ y z), Finset.sum_add_distrib]
    rw [h3disj_mid 0 gt gd r (Nat.zero_le gt) hle hgd]
    have h0' : (∑ x ∈ Finset.Ico 0 gt, ∑ y ∈ Finset.Ico gt gd, ∑ z ∈ Finset.Ico gt gd, F x y z) = 0 :=
      Finset.sum_eq_zero fun x hx => sum_cancel_yz_Ico x gt gd (Finset.mem_Ico.mp hx).2
    rw [h0', zero_add]
  · -- 12. M 1 1, gd <= gt
    intro hle; rw [hMP 1 1 0 gd hZ1]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rw [hM1 0 gd (Nat.zero_le gd) hgd]
    rw [sum_Ico_split (Nat.zero_le gd) hle]
    have h0 : (∑ x ∈ Finset.Ico 0 gd, ∑ y ∈ Finset.Ico gt r, ∑ z ∈ Finset.Ico 0 gd, F x y z) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y hy => sum_cancel_xz_Ico y 0 gd (le_trans hle (Finset.mem_Ico.mp hy).1)
    rw [h0, zero_add]
    -- `x ∈ [gd, gt)`, `y ∈ [gt, r)`, `z ∈ [0, gd)` -> `z < x < y` => `-(-1)^(x+y+z) = -S(0,gd)*S(gd,gt)*S(gt,r)`!
    unfold S_int
    have h1 : ∀ x ∈ Finset.Ico gd gt, ∀ y ∈ Finset.Ico gt r, ∀ z ∈ Finset.Ico 0 gd,
        F x y z = -((-1 : ℝ) ^ x * (-1 : ℝ) ^ y * (-1 : ℝ) ^ z) := by
      intro x hx y hy z hz
      rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩; rcases Finset.mem_Ico.mp hy with ⟨h3, _⟩; rcases Finset.mem_Ico.mp hz with ⟨_, h4⟩
      dsimp only [F]; rw [ite_eq_left (by omega), ite_eq_right (by omega), pow_add, pow_add]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => h1 x hx y hy z hz]
    simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- Reversal-averaged closed forms of ALL Table 2 rows in terms of `1, U_tr_coeff k, V_tr_coeff k`! -/
lemma table2_rev_avg (k a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 * k + 1) :
    let r := 2 * k + 1
    (S_int 0 a + S_int 0 (r - b)) = 1 - V_tr_coeff k a b ∧
    (S_int a b + S_int (r - b) (r - a)) = 2 * V_tr_coeff k a b ∧
    (S_int b r + S_int (r - a) r) = 1 - V_tr_coeff k a b ∧
    T_int 0 r = (k : ℝ) ∧
    ((P_int a b * S_int b r + T_int b r + (S_int a b * P_int b r + T_int b r)) +
     (P_int (r - b) (r - a) * S_int (r - a) r + T_int (r - a) r +
      (S_int (r - b) (r - a) * P_int (r - a) r + T_int (r - a) r))) = U_tr_coeff k a b ∧
    ((P_int 0 a * S_int a b + T_int 0 a + (S_int 0 a * P_int a b + T_int 0 a)) +
     (P_int 0 (r - b) * S_int (r - b) (r - a) + T_int 0 (r - b) +
      (S_int 0 (r - b) * P_int (r - b) (r - a) + T_int 0 (r - b)))) = U_tr_coeff k a b ∧
    ((S_int 0 a * P_int a r + T_int a b + S_int a b * P_int b r + S_int 0 a * P_int b r) +
     (S_int 0 (r - b) * P_int (r - b) r + T_int (r - b) (r - a) +
      S_int (r - b) (r - a) * P_int (r - a) r + S_int 0 (r - b) * P_int (r - a) r)) =
      2 * (k : ℝ) - U_tr_coeff k a b ∧
    ((P_int 0 a * S_int b r + (P_int 0 a * S_int a b + T_int a b + P_int 0 b * S_int b r)) +
     (P_int 0 (r - b) * S_int (r - a) r +
      (P_int 0 (r - b) * S_int (r - b) (r - a) + T_int (r - b) (r - a) + P_int 0 (r - a) * S_int (r - a) r))) =
      2 * (k : ℝ) - U_tr_coeff k a b := by
  intro r
  have hneg : ∀ m : ℕ, (-1 : ℝ) ^ m = if m % 2 = 0 then 1 else -1 := fun m => by
    by_cases h : m % 2 = 0
    · rw [ite_eq_left h, show m = 2 * (m / 2) by omega, pow_mul]; norm_num
    · rw [ite_eq_right h, show m = 2 * (m / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
  -- Rewrite every `S_int, P_int, T_int` via `S_int_eq, P_int_eq, T_int_eq`!
  dsimp only [r]
  simp only [S_int_eq (Nat.zero_le a), S_int_eq (Nat.zero_le (2 * k + 1 - b)), S_int_eq hab,
    S_int_eq (by omega : 2 * k + 1 - b ≤ 2 * k + 1 - a), S_int_eq hb, S_int_eq (by omega : 2 * k + 1 - a ≤ 2 * k + 1),
    P_int_eq (Nat.zero_le a), P_int_eq (Nat.zero_le b), P_int_eq (Nat.zero_le (2 * k + 1 - b)),
    P_int_eq (Nat.zero_le (2 * k + 1 - a)), P_int_eq hab, P_int_eq (by omega : 2 * k + 1 - b ≤ 2 * k + 1 - a),
    P_int_eq hb, P_int_eq (by omega : a ≤ 2 * k + 1), P_int_eq (by omega : 2 * k + 1 - a ≤ 2 * k + 1),
    P_int_eq (by omega : 2 * k + 1 - b ≤ 2 * k + 1),
    T_int_eq (Nat.zero_le (2 * k + 1)), T_int_eq (Nat.zero_le a), T_int_eq (Nat.zero_le (2 * k + 1 - b)),
    T_int_eq hab, T_int_eq (by omega : 2 * k + 1 - b ≤ 2 * k + 1 - a), T_int_eq hb, T_int_eq (by omega : 2 * k + 1 - a ≤ 2 * k + 1)]
  unfold U_tr_coeff V_tr_coeff
  have hsub1 : ∀ x, x - 0 = x := fun _ => Nat.sub_zero _
  have hsub2 : 2 * k + 1 - a - (2 * k + 1 - b) = b - a := by omega
  have hsub3 : 2 * k + 1 - (2 * k + 1 - a) = a := by omega
  have hsub4 : 2 * k + 1 - (2 * k + 1 - b) = b := by omega
  rw [hsub2, hsub3, hsub4]
  simp only [hsub1, hneg]
  set x := a / 2; set y := (b - a) / 2; set z := (2 * k + 1 - b) / 2
  have hpar : (a % 2 = 1 ∧ (b - a) % 2 = 0 ∧ (2 * k + 1 - b) % 2 = 0) ∨
      (a % 2 = 0 ∧ (b - a) % 2 = 1 ∧ (2 * k + 1 - b) % 2 = 0) ∨
      (a % 2 = 0 ∧ (b - a) % 2 = 0 ∧ (2 * k + 1 - b) % 2 = 1) ∨
      (a % 2 = 1 ∧ (b - a) % 2 = 1 ∧ (2 * k + 1 - b) % 2 = 1) := by omega
  rcases hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- 100: a = 2x + 1, b - a = 2y, r - b = 2z, x + y + z = k
    have hk : x + y + z = k := by omega
    have hb_eq : b / 2 = x + y := by omega
    have hrb_eq : (2 * k + 1 - a) / 2 = y + z := by omega
    have hram : (2 * k + 1 - a) % 2 = 0 := by omega
    have hrm : (2 * k + 1) % 2 = 1 := by omega
    have hrk : (2 * k + 1) / 2 = k := by omega
    rw [hb_eq, hrb_eq, hrk]
    simp only [h1, h2, h3, hram, hrm]; simp
    rw [← hk]; push_cast; repeat' (first | constructor | ring)
  · -- 010: a = 2x, b - a = 2y + 1, r - b = 2z, x + y + z = k
    have hk : x + y + z = k := by omega
    have hb_eq : b / 2 = x + y := by omega
    have hrb_eq : (2 * k + 1 - a) / 2 = y + z := by omega
    have hrm : (2 * k + 1) % 2 = 1 := by omega
    have hrk : (2 * k + 1) / 2 = k := by omega
    rw [hb_eq, hrb_eq, hrk]
    simp only [h1, h2, h3, hrm]; simp
    rw [← hk]; push_cast; repeat' (first | constructor | ring)
  · -- 001: a = 2x, b - a = 2y, r - b = 2z + 1, x + y + z = k
    have hk : x + y + z = k := by omega
    have hb_eq : b / 2 = x + y := by omega
    have hrb_eq : (2 * k + 1 - a) / 2 = y + z := by omega
    have hbm : b % 2 = 0 := by omega
    have hrm : (2 * k + 1) % 2 = 1 := by omega
    have hrk : (2 * k + 1) / 2 = k := by omega
    rw [hb_eq, hrb_eq, hrk]
    simp only [h1, h2, h3, hbm, hrm]; simp
    rw [← hk]; push_cast; repeat' (first | constructor | ring)
  · -- 111: a = 2x + 1, b - a = 2y + 1, r - b = 2z + 1, x + y + z + 1 = k
    have hk : x + y + z + 1 = k := by omega
    have hb_eq : b / 2 = x + y + 1 := by omega
    have hrb_eq : (2 * k + 1 - a) / 2 = y + z + 1 := by omega
    have hbm : b % 2 = 0 := by omega
    have hram : (2 * k + 1 - a) % 2 = 0 := by omega
    have hrm : (2 * k + 1) % 2 = 1 := by omega
    have hrk : (2 * k + 1) / 2 = k := by omega
    rw [hb_eq, hrb_eq, hrk]
    simp only [h1, h2, h3, hbm, hram, hrm]; simp
    rw [← hk]; push_cast; repeat' (first | constructor | ring)

/-- Distinct doubles cancellation (`s = 5`, `r1, r2 ∈ {0, 1}`): summing `prefixSign f` over both
assignments `(g1, g2) ∈ {(a, b), (b, a)}` yields `0` for ALL `a <= b <= r`! -/
lemma sum_distinct_doubles_zero {r a b : ℕ} (r1 r2 : ℕ) (_ha : a ≤ r) (_hb : b ≤ r) :
    let P5 (r1 r2 g1 g2 : ℕ) (f : Fin 5 → Fin r) : Prop :=
      f 0 < f 1 ∧ f 1 < f 2 ∧
      (if r1 = 0 then g1 ≤ (f 3).val else (f 3).val < g1) ∧
      (if r2 = 0 then g2 ≤ (f 4).val else (f 4).val < g2)
    (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 r1 r2 a b f), prefixSign f) +
    (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 r1 r2 b a f), prefixSign f) = 0 := by
  intro P5
  -- Helper: when `r1` and `r2` have the SAME direction (`r1 = 0 ∧ r2 = 0` or `r1 ≠ 0 ∧ r2 ≠ 0`),
  -- swapping `f 3 ↔ f 4` maps `(a, b)` to `(b, a)` with negated `prefixSign`!
  have hsame : ∀ (c1 c2 : ℕ), ((c1 = 0) ↔ (c2 = 0)) →
      (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 c1 c2 a b f), prefixSign f) +
      (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 c1 c2 b a f), prefixSign f) = 0 := by
    intro c1 c2 hiff
    have hneg : (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 c1 c2 b a f), prefixSign f) =
        -(∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 c1 c2 a b f), prefixSign f) := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun f _ => fun i => f (Equiv.swap (3 : Fin 5) 4 i)) ?_ ?_ ?_ ?_
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hfinj, h01, h12, h3, h4⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinj.comp (Equiv.swap (3 : Fin 5) 4).injective, h01, h12, ?_, ?_⟩
        · simp only [Equiv.swap_apply_left]; by_cases hc1 : c1 = 0
          · have hc2 : c2 = 0 := hiff.mp hc1; simp only [hc1, hc2, ↓reduceIte] at h4 ⊢; exact h4
          · have hc2 : c2 ≠ 0 := fun h => hc1 (hiff.mpr h); simp only [hc1, hc2, ↓reduceIte] at h4 ⊢; exact h4
        · simp only [Equiv.swap_apply_right]; by_cases hc2 : c2 = 0
          · have hc1 : c1 = 0 := hiff.mpr hc2; simp only [hc1, hc2, ↓reduceIte] at h3 ⊢; exact h3
          · have hc1 : c1 ≠ 0 := fun h => hc2 (hiff.mp h); simp only [hc1, hc2, ↓reduceIte] at h3 ⊢; exact h3
      · intro f₁ _ f₂ _ h
        funext i
        have := congrFun h (Equiv.swap (3 : Fin 5) 4 i)
        simpa using this
      · intro g hg
        rcases (Finset.mem_filter.mp hg).2 with ⟨hginj, h01, h12, h3, h4⟩
        refine ⟨fun i => g (Equiv.swap (3 : Fin 5) 4 i), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hginj.comp (Equiv.swap (3 : Fin 5) 4).injective, h01, h12, ?_, ?_⟩,
          by funext i; simp⟩
        · simp only [Equiv.swap_apply_left]; by_cases hc1 : c1 = 0
          · have hc2 : c2 = 0 := hiff.mp hc1; simp only [hc1, hc2, ↓reduceIte] at h4 ⊢; exact h4
          · have hc2 : c2 ≠ 0 := fun h => hc1 (hiff.mpr h); simp only [hc1, hc2, ↓reduceIte] at h4 ⊢; exact h4
        · simp only [Equiv.swap_apply_right]; by_cases hc2 : c2 = 0
          · have hc1 : c1 = 0 := hiff.mpr hc2; simp only [hc1, hc2, ↓reduceIte] at h3 ⊢; exact h3
          · have hc1 : c1 ≠ 0 := fun h => hc2 (hiff.mp h); simp only [hc1, hc2, ↓reduceIte] at h3 ⊢; exact h3
      · intro f hf
        rw [prefixSign_fin5_swap34 f (Finset.mem_filter.mp hf).2.1]
    rw [hneg]; ring
  -- Helper: unrestricted `f 3` (fixed `f 4` condition `Q (f 4)`) sums to `0` by grouping by `f 4` and 4-subset `{f 0, f 1, f 2, f 3}`!
  have hunrest : ∀ (Q : Fin r → Prop) [DecidablePred Q],
      (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter
        (fun f => Function.Injective f ∧ f 0 < f 1 ∧ f 1 < f 2 ∧ Q (f 4)), prefixSign f) = 0 := by
    intro Q _
    let F := (Finset.univ : Finset (Fin 5 → Fin r)).filter
      (fun f => Function.Injective f ∧ f 0 < f 1 ∧ f 1 < f 2 ∧ Q (f 4))
    let key (f : Fin 5 → Fin r) : Fin r × Finset (Fin r) := (f 4, {f 0, f 1, f 2, f 3})
    change (∑ f ∈ F, prefixSign f) = 0
    rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image key) (g := key) (fun f hf => Finset.mem_image.mpr ⟨f, hf, rfl⟩)]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases Finset.mem_image.mp hp with ⟨f0, hf0, rfl⟩
    rcases (Finset.mem_filter.mp hf0).2 with ⟨hf0_inj, _, _, hQ⟩
    let d2 := f0 4
    let X : Finset (Fin r) := {f0 0, f0 1, f0 2, f0 3}
    have hXcard : X.card = 4 := by
      have hne : ∀ a b : Fin 5, a ≠ b → f0 a ≠ f0 b := fun a b h heq => h (hf0_inj heq)
      dsimp only [X]
      rw [Finset.card_insert_of_notMem (by simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]),
        Finset.card_insert_of_notMem (by simp [hne 1 2 (by decide), hne 1 3 (by decide)]),
        Finset.card_insert_of_notMem (by simp [hne 2 3 (by decide)]), Finset.card_singleton]
    have hd2X : d2 ∉ X := by
      have hne : ∀ a : Fin 5, a ≠ 4 → d2 ≠ f0 a := fun a h heq => h.symm (hf0_inj heq)
      simp [X, hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide)]
    have hfib : F.filter (fun f => key f = (d2, X)) =
        (Finset.univ : Finset (Fin 5 → Fin r)).filter
          (fun f => Function.Injective f ∧ f 0 < f 1 ∧ f 1 < f 2 ∧
            f 0 ∈ X ∧ f 1 ∈ X ∧ f 2 ∈ X ∧ f 3 ∈ X ∧ f 4 = d2) := by
      ext f; simp only [F, key, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hfinj, h01, h12, _⟩, h4, hset⟩
        refine ⟨hfinj, h01, h12, ?_, ?_, ?_, ?_, h4⟩ <;> (rw [← hset]; simp)
      · rintro ⟨hfinj, h01, h12, h0X, h1X, h2X, h3X, h4⟩
        refine ⟨⟨hfinj, h01, h12, h4.symm ▸ hQ⟩, h4, ?_⟩
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · have hne : ∀ a b : Fin 5, a ≠ b → f a ≠ f b := fun a b h heq => h (hfinj heq)
          rw [hXcard, Finset.card_insert_of_notMem (by simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]),
            Finset.card_insert_of_notMem (by simp [hne 1 2 (by decide), hne 1 3 (by decide)]),
            Finset.card_insert_of_notMem (by simp [hne 2 3 (by decide)]), Finset.card_singleton]
    rw [hfib]
    exact sum_prefixSign_fin5_four_subset d2 X hXcard hd2X
  by_cases h1 : r1 = 0 <;> by_cases h2 : r2 = 0
  · exact hsame r1 r2 (by simp [h1, h2])
  · -- r1 = 0 (`g1 <= f 3`), r2 != 0 (`f 4 < g2`): write `(g1 <= f 3)` as `True \ (f 3 < g1)`!
    have hsplit : ∀ g1 g2 : ℕ,
        (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 r1 r2 g1 g2 f), prefixSign f) +
        (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 1 r2 g1 g2 f), prefixSign f) = 0 := by
      intro g1 g2
      have hun : (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 r1 r2 g1 g2 f) ∪
          (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 1 r2 g1 g2 f) =
          (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ f 0 < f 1 ∧ f 1 < f 2 ∧ (f 4).val < g2) := by
        ext f; simp only [P5, h1, h2, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, h01, h12, _, h4⟩ | ⟨h, h01, h12, _, h4⟩) <;> exact ⟨h, h01, h12, h4⟩
        · rintro ⟨h, h01, h12, h4⟩
          by_cases hg : g1 ≤ (f 3).val
          · exact Or.inl ⟨h, h01, h12, hg, h4⟩
          · exact Or.inr ⟨h, h01, h12, by omega, h4⟩
      have hdj : Disjoint ((Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 r1 r2 g1 g2 f))
          ((Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 1 r2 g1 g2 f)) :=
        Finset.disjoint_left.mpr fun f ha hb => by
          simp only [P5, h1, h2, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Finset.mem_filter] at ha hb; omega
      rw [← Finset.sum_union hdj, hun]
      exact hunrest (fun x => x.val < g2)
    have hA := hsplit a b; have hB := hsplit b a
    have hS := hsame 1 r2 (by simp [h2])
    linarith
  · -- r1 != 0 (`f 3 < g1`), r2 = 0 (`g2 <= f 4`): symmetric to previous case!
    have hsplit : ∀ g1 g2 : ℕ,
        (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 r1 r2 g1 g2 f), prefixSign f) +
        (∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 0 r2 g1 g2 f), prefixSign f) = 0 := by
      intro g1 g2
      have hun : (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 r1 r2 g1 g2 f) ∪
          (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 0 r2 g1 g2 f) =
          (Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ f 0 < f 1 ∧ f 1 < f 2 ∧ g2 ≤ (f 4).val) := by
        ext f; simp only [P5, h1, h2, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, h01, h12, _, h4⟩ | ⟨h, h01, h12, _, h4⟩) <;> exact ⟨h, h01, h12, h4⟩
        · rintro ⟨h, h01, h12, h4⟩
          by_cases hg : (f 3).val < g1
          · exact Or.inl ⟨h, h01, h12, hg, h4⟩
          · exact Or.inr ⟨h, h01, h12, by omega, h4⟩
      have hdj : Disjoint ((Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 r1 r2 g1 g2 f))
          ((Finset.univ : Finset (Fin 5 → Fin r)).filter (fun f => Function.Injective f ∧ P5 0 r2 g1 g2 f)) :=
        Finset.disjoint_left.mpr fun f ha hb => by
          simp only [P5, h1, h2, ↓reduceIte, Finset.mem_filter] at ha hb; omega
      rw [← Finset.sum_union hdj, hun]
      exact hunrest (fun x => g2 ≤ x.val)
    have hA := hsplit a b; have hB := hsplit b a
    have hS := hsame 0 r2 (by simp [h2])
    linarith
  · exact hsame r1 r2 (by simp [h1, h2])

end TableTwoSums

/-! ## Section 2B: Core Column Decomposition and Table 2 (`tab:triple-cols`) -/

section CoreColumns

/-- Exact `blockOfAux` formula on `List.replicate k 2 ++ List.replicate m 1`. -/
lemma blockOfAux_rep2_append_rep1 (k m off i : ℕ) (hi : off ≤ i) (hi' : i < off + 2 * k + m) :
    blockOfAux (List.replicate k 2 ++ List.replicate m 1) off i =
      if i < off + 2 * k then (i - off) / 2 else k + (i - (off + 2 * k)) := by
  induction k generalizing off with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, mul_zero, add_zero, zero_add] at hi' ⊢
      rw [ite_eq_right (by omega)]
      induction m generalizing off with
      | zero => omega
      | succ m ih =>
          rw [List.replicate_succ]; simp only [blockOfAux]
          by_cases h : i < off + 1
          · rw [ite_eq_left h]; omega
          · rw [ite_eq_right h, ih (off + 1) (by omega) (by omega)]; omega
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append]; simp only [blockOfAux]
      by_cases h : i < off + 2
      · rw [ite_eq_left h, ite_eq_left (by omega)]; omega
      · rw [ite_eq_right h, ih (off + 2) (by omega) (by omega)]
        by_cases h2 : i < off + 2 * (k + 1)
        · rw [ite_eq_left h2, ite_eq_left (by omega)]; omega
        · rw [ite_eq_right h2, ite_eq_right (by omega)]; omega

/-- Exact block index of any token `x : Fin (3 + 2 * k + m)` in `tripleFamilyPartition k m`. -/
private lemma triple_blockOf_val (k m : ℕ) (x : Fin (3 + 2 * k + m)) :
    (blockOf (sortedParts (tripleFamilyPartition k m))
      (sortedParts_sum (tripleFamilyPartition k m)) x).val =
      if x.val < 3 then 0
      else if x.val < 3 + 2 * k then 1 + (x.val - 3) / 2
      else 1 + k + (x.val - (3 + 2 * k)) := by
  change blockOfAux (sortedParts (tripleFamilyPartition k m)) 0 x.val = _
  rw [sortedParts_tripleFamily k m]
  simp only [blockOfAux, zero_add]
  by_cases h3 : x.val < 3
  · rw [ite_eq_left h3, ite_eq_left h3]
  · rw [ite_eq_right h3, ite_eq_right h3, blockOfAux_rep2_append_rep1 k m 3 x.val (by omega) (by have := x.isLt; omega)]
    split_ifs <;> omega

/-- Every token `x >= 2 * k + 3` in `tripleFamilyPartition k m` has block size `1`. -/
lemma triple_sing_size (k m : ℕ) (x : Fin (3 + 2 * k + m)) (hx : 2 * k + 3 ≤ x.val) :
    (sortedParts (tripleFamilyPartition k m))[(blockOf (sortedParts (tripleFamilyPartition k m))
      (sortedParts_sum (tripleFamilyPartition k m)) x).val] = 1 := by
  have hb := triple_blockOf_val k m x
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hb
  set L := sortedParts (tripleFamilyPartition k m)
  have hL : L = 3 :: (List.replicate k 2 ++ List.replicate m 1) := sortedParts_tripleFamily k m
  have hidx : (blockOf L (sortedParts_sum (tripleFamilyPartition k m)) x).val =
      1 + k + (x.val - (3 + 2 * k)) := hb
  have hlt : 1 + k + (x.val - (3 + 2 * k)) < L.length := by
    rw [← hidx]; exact (blockOf L _ x).isLt
  have hget : L[(blockOf L (sortedParts_sum (tripleFamilyPartition k m)) x).val] =
      (3 :: (List.replicate k 2 ++ List.replicate m 1))[1 + k + (x.val - (3 + 2 * k))]'(by rw [← hL]; exact hlt) := by
    congr 1
  rw [hget]
  have hget1 : (3 :: (List.replicate k 2 ++ List.replicate m 1))[1 + k + (x.val - (3 + 2 * k))]'(by rw [← hL]; exact hlt) =
      (List.replicate k 2 ++ List.replicate m 1)[k + (x.val - (3 + 2 * k))]'(by
        have := x.isLt; simp [List.length_append, List.length_replicate]; omega) := by
    have hidx1 : 1 + k + (x.val - (3 + 2 * k)) = (k + (x.val - (3 + 2 * k))) + 1 := by omega
    simp only [hidx1, List.getElem_cons_succ]
  rw [hget1, List.getElem_append_right (by simp [List.length_replicate])]
  simp [List.length_replicate]

/-- Same-block characterization for `x < y` in `tripleFamilyPartition k m`. -/
lemma triple_sameBlock_iff (k m : ℕ) (x y : Fin (3 + 2 * k + m)) (hxy : x < y) :
    blockOf (sortedParts (tripleFamilyPartition k m)) (sortedParts_sum (tripleFamilyPartition k m)) x =
      blockOf (sortedParts (tripleFamilyPartition k m)) (sortedParts_sum (tripleFamilyPartition k m)) y ↔
      (x.val < 3 ∧ y.val < 3) ∨ (3 ≤ x.val ∧ y.val < 3 + 2 * k ∧ (x.val - 3) / 2 = (y.val - 3) / 2) := by
  rw [Fin.ext_iff, triple_blockOf_val, triple_blockOf_val]
  have hlt : x.val < y.val := hxy
  split_ifs <;> omega

/-- Pure `ℕ` predicate for two core indices `< 2 * k + 3` belonging to the same block. -/
def tripleSameBlockNat (x y : ℕ) : Prop :=
  (x < 3 ∧ y < 3) ∨ (3 ≤ x ∧ 3 ≤ y ∧ (x - 3) / 2 = (y - 3) / 2)

instance (x y : ℕ) : Decidable (tripleSameBlockNat x y) := by
  unfold tripleSameBlockNat; infer_instance

/-- Gap index of `p : Fin n` relative to `S : AltIdx n r`: number of elements of `S` strictly below `p`. -/
def gapIdx {n r : ℕ} (S : AltIdx n r) (p : Fin n) : Fin (r + 1) :=
  ⟨(S.1.filter (fun y => y < p)).card, by
    have hle : (S.1.filter (fun y => y < p)).card ≤ S.1.card := Finset.card_filter_le _ _
    rw [S.2] at hle; omega⟩

/-- For `p ∉ S.1` and `i : Fin r`, `eS i < p ↔ i.val < (gapIdx S p).val`. -/
lemma gapIdx_lt_iff {n r : ℕ} (S : AltIdx n r) {p : Fin n} (hp : p ∉ S.1) (i : Fin r) :
    (S.1.orderEmbOfFin S.2 i < p ↔ i.val < (gapIdx S p).val) ∧
    (p < S.1.orderEmbOfFin S.2 i ↔ (gapIdx S p).val ≤ i.val) := by
  let e := S.1.orderEmbOfFin S.2
  have hcard : (S.1.filter (fun y => y < p)).card =
      ((Finset.univ : Finset (Fin r)).filter (fun j => e j < p)).card := by
    symm
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S.1 S.2 j, (Finset.mem_filter.mp hj).2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hyp⟩
      have hr : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hyS
      rcases hr with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyp⟩, rfl⟩
  have hlt_iff : e i < p ↔ i.val < (gapIdx S p).val := by
    change e i < p ↔ i.val < (S.1.filter (fun y => y < p)).card
    rw [hcard]
    constructor
    · intro hi
      have hsub : (Finset.univ : Finset (Fin r)).filter (fun j => j ≤ i) ⊆
          (Finset.univ : Finset (Fin r)).filter (fun j => e j < p) := by
        intro j hj
        have hji : j ≤ i := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (e.monotone hji) hi⟩
      have hc1 : ((Finset.univ : Finset (Fin r)).filter (fun j => j ≤ i)).card = i.val + 1 := by
        have hbij : ((Finset.univ : Finset (Fin r)).filter (fun j => j ≤ i)).card = (Finset.range (i.val + 1)).card := by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; simp only [Fin.le_def] at this; omega))
            (fun _ _ _ _ h => Fin.ext h)
            (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.le_def]; have := Finset.mem_range.mp ht; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hle := Finset.card_le_card hsub
      omega
    · intro hilt
      by_contra hnot
      have hpi : p < e i := lt_of_le_of_ne (not_lt.mp hnot) (fun h => hp (h ▸ Finset.orderEmbOfFin_mem S.1 S.2 i))
      have hsub : (Finset.univ : Finset (Fin r)).filter (fun j => e j < p) ⊆
          (Finset.univ : Finset (Fin r)).filter (fun j => j < i) := by
        intro j hj
        have hjp : e j < p := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.lt_iff_lt.mp (lt_trans hjp hpi)⟩
      have hc1 : ((Finset.univ : Finset (Fin r)).filter (fun j => j < i)).card = i.val := by
        have hbij : ((Finset.univ : Finset (Fin r)).filter (fun j => j < i)).card = (Finset.range i.val).card := by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun t ht => ⟨⟨t, lt_trans (Finset.mem_range.mp ht) i.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hle := Finset.card_le_card hsub
      omega
  refine ⟨hlt_iff, ?_⟩
  have hne : p ≠ e i := fun h => hp (h ▸ Finset.orderEmbOfFin_mem S.1 S.2 i)
  constructor
  · intro hpi; by_contra hlt; push Not at hlt
    exact lt_asymm hpi (hlt_iff.mpr hlt)
  · intro hge
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact absurd (hlt_iff.mp h) (by omega)

/-- Elements of `S.1ᶜ` with `gapIdx S p = a` have cardinality `gapVec S a` (`1 <= r`). -/
lemma card_gapIdx_eq {n r : ℕ} (hr : 1 ≤ r) (S : AltIdx n r) (a : Fin (r + 1)) :
    (Finset.univ.filter (fun p : Fin n => p ∉ S.1 ∧ gapIdx S p = a)).card = gapVec S a := by
  let e := S.1.orderEmbOfFin S.2
  have hmem_iff : ∀ p : Fin n, (p ∉ S.1 ∧ gapIdx S p = a) ↔
      (if ha0 : a.val = 0 then p < e ⟨0, by omega⟩
       else if har : a.val = r then e ⟨r - 1, by omega⟩ < p
       else e ⟨a.val - 1, by have := a.isLt; omega⟩ < p ∧ p < e ⟨a.val, by have := a.isLt; omega⟩) := by
    intro p
    constructor
    · rintro ⟨hp, ha⟩
      by_cases ha0 : a.val = 0
      · rw [dite_eq_left ha0]
        exact (gapIdx_lt_iff S hp ⟨0, by omega⟩).2.mpr (by rw [ha, ha0])
      · rw [dite_eq_right ha0]
        by_cases har : a.val = r
        · rw [dite_eq_left har]
          exact (gapIdx_lt_iff S hp ⟨r - 1, by omega⟩).1.mpr (by rw [ha, har]; dsimp; omega)
        · rw [dite_eq_right har]
          exact ⟨(gapIdx_lt_iff S hp ⟨a.val - 1, by have := a.isLt; omega⟩).1.mpr (by rw [ha]; dsimp; omega),
                 (gapIdx_lt_iff S hp ⟨a.val, by have := a.isLt; omega⟩).2.mpr (by rw [ha])⟩
    · intro hcond
      have hp : p ∉ S.1 := by
        intro hpS
        have hrng : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hpS
        rcases hrng with ⟨j, rfl⟩
        by_cases ha0 : a.val = 0
        · rw [dite_eq_left ha0] at hcond
          have hlt := e.lt_iff_lt.mp hcond; simp only [Fin.lt_def] at hlt; omega
        · rw [dite_eq_right ha0] at hcond
          by_cases har : a.val = r
          · rw [dite_eq_left har] at hcond
            have hlt := e.lt_iff_lt.mp hcond; simp only [Fin.lt_def] at hlt; omega
          · rw [dite_eq_right har] at hcond
            have h1 := e.lt_iff_lt.mp hcond.1; have h2 := e.lt_iff_lt.mp hcond.2
            simp only [Fin.lt_def] at h1 h2; omega
      refine ⟨hp, Fin.ext ?_⟩
      by_cases ha0 : a.val = 0
      · rw [dite_eq_left ha0] at hcond
        have hnot : ¬ (0 < (gapIdx S p).val) := fun hlt =>
          lt_asymm hcond ((gapIdx_lt_iff S hp ⟨0, by omega⟩).1.mpr hlt)
        omega
      · rw [dite_eq_right ha0] at hcond
        by_cases har : a.val = r
        · rw [dite_eq_left har] at hcond
          have hgt := (gapIdx_lt_iff S hp ⟨r - 1, by omega⟩).1.mp hcond
          have hle := (gapIdx S p).isLt
          dsimp at hgt; omega
        · rw [dite_eq_right har] at hcond
          have h1 := (gapIdx_lt_iff S hp ⟨a.val - 1, by have := a.isLt; omega⟩).1.mp hcond.1
          have h2 := (gapIdx_lt_iff S hp ⟨a.val, by have := a.isLt; omega⟩).2.mp hcond.2
          dsimp at h1 h2; omega
  have hfilt : Finset.univ.filter (fun p : Fin n => p ∉ S.1 ∧ gapIdx S p = a) =
      Finset.univ.filter (fun p : Fin n =>
        if ha0 : a.val = 0 then p < e ⟨0, by omega⟩
        else if har : a.val = r then e ⟨r - 1, by omega⟩ < p
        else e ⟨a.val - 1, by have := a.isLt; omega⟩ < p ∧ p < e ⟨a.val, by have := a.isLt; omega⟩) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmem_iff p
  rw [hfilt]
  unfold gapVec; rw [dite_eq_right (by omega)]
  by_cases ha0 : a.val = 0
  · rw [dite_eq_left ha0]
    simp only [ha0, ↓reduceDIte]
    have hbij : (Finset.univ.filter (fun p : Fin n => p < e ⟨0, by omega⟩)).card =
        (Finset.range (e ⟨0, by omega⟩).val).card :=
      Finset.card_bij (fun p _ => p.val)
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, lt_trans (Finset.mem_range.mp ht) (e ⟨0, by omega⟩).isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  · rw [dite_eq_right ha0]
    by_cases har : a.val = r
    · rw [dite_eq_left har]
      simp only [har, show r ≠ 0 by omega, ↓reduceDIte]
      have hbij : (Finset.univ.filter (fun p : Fin n => e ⟨r - 1, by omega⟩ < p)).card =
          (Finset.Ioo (e ⟨r - 1, by omega⟩).val n).card :=
        Finset.card_bij (fun p _ => p.val)
          (fun p hp => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hp).2, p.isLt⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, (Finset.mem_Ioo.mp ht).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp ht).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ioo]; dsimp only [e]; omega
    · rw [dite_eq_right har]
      simp only [ha0, har, ↓reduceDIte]
      have hbij : (Finset.univ.filter (fun p : Fin n => e ⟨a.val - 1, by have := a.isLt; omega⟩ < p ∧ p < e ⟨a.val, by have := a.isLt; omega⟩)).card =
          (Finset.Ioo (e ⟨a.val - 1, by have := a.isLt; omega⟩).val (e ⟨a.val, by have := a.isLt; omega⟩).val).card :=
        Finset.card_bij (fun p _ => p.val)
          (fun p hp => let h := (Finset.mem_filter.mp hp).2; Finset.mem_Ioo.mpr ⟨h.1, h.2⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => let h := Finset.mem_Ioo.mp ht
            ⟨⟨t, lt_trans h.2 (e ⟨a.val, by have := a.isLt; omega⟩).isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩, rfl⟩)
      rw [hbij, Nat.card_Ioo]

/-- Pairs `(p < q)` in `S.1ᶜ` with gap indices `(a, b)` (`a <= b`) have count `M2Vec n r a b S`. -/
lemma card_pair_gapIdx_eq {n r : ℕ} (hr : 1 ≤ r) (S : AltIdx n r)
    {a b : Fin (r + 1)} (hab : a ≤ b) :
    (((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun pq => pq.1 ∉ S.1 ∧ pq.2 ∉ S.1 ∧ pq.1 < pq.2 ∧ gapIdx S pq.1 = a ∧ gapIdx S pq.2 = b)).card : ℝ) =
      M2Vec n r a b S := by
  let Ga := Finset.univ.filter (fun p : Fin n => p ∉ S.1 ∧ gapIdx S p = a)
  let Gb := Finset.univ.filter (fun p : Fin n => p ∉ S.1 ∧ gapIdx S p = b)
  have hGa : Ga.card = gapVec S a := card_gapIdx_eq hr S a
  have hGb : Gb.card = gapVec S b := card_gapIdx_eq hr S b
  have hM2 : M2Vec n r a b S = if a = b then ((gapVec S a).choose 2 : ℝ) else (gapVec S a : ℝ) * (gapVec S b : ℝ) := by
    unfold M2Vec gapMonom
    by_cases hEq : a = b
    · subst hEq; rw [ite_eq_left rfl, Finset.prod_eq_single a]
      · simp [pairExp]
      · intro i _ hne; simp [pairExp, hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [ite_eq_right hEq]
      have hprod : (∏ i : Fin (r + 1), ((gapVec S i).choose (pairExp a b i) : ℝ)) =
          ∏ i ∈ ({a, b} : Finset (Fin (r + 1))), ((gapVec S i).choose (pairExp a b i) : ℝ) := by
        symm; refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [pairExp, hi.1, hi.2]
      rw [hprod, Finset.prod_pair hEq]; simp [pairExp, hEq, Ne.symm hEq]
  rw [hM2]
  by_cases hEq : a = b
  · subst hEq; rw [ite_eq_left rfl]
    have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun pq => pq.1 ∉ S.1 ∧ pq.2 ∉ S.1 ∧ pq.1 < pq.2 ∧ gapIdx S pq.1 = a ∧ gapIdx S pq.2 = a)).card =
        (Ga.powersetCard 2).card := by
      refine Finset.card_bij (fun pq _ => {pq.1, pq.2}) ?_ ?_ ?_
      · intro ⟨p, q⟩ hpq
        rcases (Finset.mem_filter.mp hpq).2 with ⟨hp, hq, hlt, hga, hgb⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hga⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hgb⟩
      · intro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 hset
        have hlt1 : p₁ < q₁ := (Finset.mem_filter.mp h1).2.2.2.1
        have hlt2 : p₂ < q₂ := (Finset.mem_filter.mp h2).2.2.2.1
        have hp1 : p₁ ∈ ({p₂, q₂} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self _ _
        have hq1 : q₁ ∈ ({p₂, q₂} : Finset (Fin n)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hq1
        rcases hp1 with rfl | rfl <;> rcases hq1 with rfl | rfl
        · exact absurd hlt1 (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
        · exact absurd hlt1 (lt_irrefl _)
      · intro P hP
        rcases Finset.mem_powersetCard.mp hP with ⟨hPG, hPc⟩
        let eP := P.orderEmbOfFin hPc
        have h01 : eP 0 < eP 1 := eP.strictMono (by decide)
        have h0 := Finset.mem_filter.mp (hPG (Finset.orderEmbOfFin_mem P hPc 0))
        have h1 := Finset.mem_filter.mp (hPG (Finset.orderEmbOfFin_mem P hPc 1))
        refine ⟨(eP 0, eP 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.2.1, h1.2.1, h01, h0.2.2, h1.2.2⟩, ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem P hPc _
        · intro hx
          have hrng : x ∈ Set.range eP := by rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hrng with ⟨j, rfl⟩; fin_cases j <;> simp
    rw [hbij, Finset.card_powersetCard, hGa]
  · rw [ite_eq_right hEq]
    have halt : a < b := lt_of_le_of_ne hab hEq
    have hlt_ab : ∀ p ∈ Ga, ∀ q ∈ Gb, p < q := by
      intro p hp q hq
      rcases (Finset.mem_filter.mp hp).2 with ⟨hpS, hpa⟩
      rcases (Finset.mem_filter.mp hq).2 with ⟨hqS, hqb⟩
      have ha_lt : a.val < r := by have h1 : a.val < b.val := halt; have h2 := b.isLt; omega
      have h1 : p < S.1.orderEmbOfFin S.2 ⟨a.val, ha_lt⟩ :=
        (gapIdx_lt_iff S hpS ⟨a.val, ha_lt⟩).2.mpr (by rw [hpa])
      have h2 : S.1.orderEmbOfFin S.2 ⟨a.val, ha_lt⟩ < q :=
        (gapIdx_lt_iff S hqS ⟨a.val, ha_lt⟩).1.mpr (by rw [hqb]; exact halt)
      exact lt_trans h1 h2
    have hset : (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun pq => pq.1 ∉ S.1 ∧ pq.2 ∉ S.1 ∧ pq.1 < pq.2 ∧ gapIdx S pq.1 = a ∧ gapIdx S pq.2 = b) =
        Ga ×ˢ Gb := by
      ext ⟨p, q⟩
      simp only [Ga, Gb, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hp, hq, _, hga, hgb⟩; exact ⟨⟨hp, hga⟩, ⟨hq, hgb⟩⟩
      · rintro ⟨⟨hp, hga⟩, ⟨hq, hgb⟩⟩
        exact ⟨hp, hq, hlt_ab p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hga⟩)
          q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hgb⟩), hga, hgb⟩
    rw [hset, Finset.card_product, hGa, hGb, Nat.cast_mul]

/-- The core `AltIdx (3 + 2 * k + m) (2 * k + 1)` omitting `u < v` in `Fin (2 * k + 3)`. -/
def coreAltIdx (k m : ℕ) (u v : Fin (2 * k + 3)) (huv : u < v) :
    AltIdx (3 + 2 * k + m) (2 * k + 1) :=
  let Core : Finset (Fin (3 + 2 * k + m)) := Finset.univ.filter (fun x => x.val < 2 * k + 3)
  let u' : Fin (3 + 2 * k + m) := ⟨u.val, by omega⟩
  let v' : Fin (3 + 2 * k + m) := ⟨v.val, by omega⟩
  ⟨(Core.erase u').erase v', by
    have hCore : Core.card = 2 * k + 3 := by
      have hbij : Core.card = (Finset.range (2 * k + 3)).card :=
        Finset.card_bij (fun x _ => x.val)
          (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hu_in : u' ∈ Core := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩
    have hv_in : v' ∈ Core.erase u' := Finset.mem_erase.mpr
      ⟨fun h => ne_of_lt huv (Fin.ext (congrArg Fin.val h).symm),
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩⟩
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu_in, hCore]; omega⟩

/-- Exact formula for `orderEmbOfFin` on `coreAltIdx k m u v huv`! -/
lemma coreAltIdx_orderEmb (k m : ℕ) (u v : Fin (2 * k + 3)) (huv : u < v) (i : Fin (2 * k + 1)) :
    ((coreAltIdx k m u v huv).1.orderEmbOfFin (coreAltIdx k m u v huv).2 i).val =
      if i.val < u.val then i.val else if i.val + 1 < v.val then i.val + 1 else i.val + 2 := by
  let A := coreAltIdx k m u v huv
  let f : Fin (2 * k + 1) → Fin (3 + 2 * k + m) := fun j =>
    if j.val < u.val then ⟨j.val, by omega⟩
    else if j.val + 1 < v.val then ⟨j.val + 1, by omega⟩
    else ⟨j.val + 2, by omega⟩
  have hf_mono : StrictMono f := by
    intro a b hab
    have hlt : a.val < b.val := hab
    have huv' : u.val < v.val := huv
    dsimp only [f]
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  have hf_mem : ∀ j : Fin (2 * k + 1), f j ∈ A.1 := by
    intro j
    have huv' : u.val < v.val := huv
    dsimp only [A, coreAltIdx, f]
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
    split_ifs <;> dsimp only <;> omega
  let g : Fin (2 * k + 1) → A.1 := fun j => ⟨f j, hf_mem j⟩
  have hg_mono : StrictMono g := fun a b hab => hf_mono hab
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_mono.injective, by rw [Fintype.card_fin, Fintype.card_coe, A.2]⟩
  have hiso : A.1.orderIsoOfFin A.2 = ⟨Equiv.ofBijective g hg_bij, fun {a b} => hg_mono.le_iff_le⟩ :=
    Subsingleton.elim _ _
  have hval : (A.1.orderEmbOfFin A.2 i).val = (f i).val :=
    congrArg (fun x : A.1 => x.1.val) (congrFun (OrderIso.ext_iff.mp hiso) i)
  rw [hval]; dsimp only [f]; split_ifs <;> rfl

/-- Any core `AltIdx` (`∀ x ∈ A.1, x.val < 2 * k + 3`) equals `coreAltIdx k m u v huv` for unique `u < v`. -/
lemma exists_coreAltIdx_of_core (k m : ℕ) (A : AltIdx (3 + 2 * k + m) (2 * k + 1))
    (hA : ∀ x ∈ A.1, x.val < 2 * k + 3) :
    ∃ (u v : Fin (2 * k + 3)) (huv : u < v), A = coreAltIdx k m u v huv := by
  let Core : Finset (Fin (3 + 2 * k + m)) := Finset.univ.filter (fun x => x.val < 2 * k + 3)
  have hsub : A.1 ⊆ Core := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA x hx⟩
  have hCore : Core.card = 2 * k + 3 := by
    have hbij : Core.card = (Finset.range (2 * k + 3)).card :=
      Finset.card_bij (fun x _ => x.val)
        (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hdiff_card : (Core \ A.1).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hCore, A.2]; omega
  let eD := (Core \ A.1).orderEmbOfFin hdiff_card
  have h01 : eD 0 < eD 1 := eD.strictMono (by decide)
  have h0c : (eD 0).val < 2 * k + 3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ hdiff_card 0)).1).2
  have h1c : (eD 1).val < 2 * k + 3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ hdiff_card 1)).1).2
  refine ⟨⟨(eD 0).val, h0c⟩, ⟨(eD 1).val, h1c⟩, h01, Subtype.ext ?_⟩
  ext x; dsimp only [coreAltIdx]
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpair : Core \ A.1 = {eD 0, eD 1} := by
    ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      have hrng : y ∈ Set.range eD := by rw [Finset.range_orderEmbOfFin]; exact hy
      rcases hrng with ⟨j, rfl⟩; fin_cases j <;> simp
    · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem _ hdiff_card _
  constructor
  · intro hx
    have hxc := hA x hx
    have hxnot : x ∉ Core \ A.1 := fun h => (Finset.mem_sdiff.mp h).2 hx
    rw [hpair] at hxnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
    exact ⟨fun h => hxnot.2 (Fin.ext (congrArg Fin.val h)),
           fun h => hxnot.1 (Fin.ext (congrArg Fin.val h)), hxc⟩
  · rintro ⟨hne1, hne0, hxc⟩
    by_contra hxA
    have hxin : x ∈ Core \ A.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩, hxA⟩
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hxin
    rcases hxin with h | h
    · exact hne0 (Fin.ext (by rw [h]))
    · exact hne1 (Fin.ext (by rw [h]))

/-- `permSetSign w A.1` equals the sign of the induced core permutation `π : Equiv.Perm (Fin r)`. -/
lemma permSetSign_eq_sign_core {n r : ℕ} (A S : AltIdx n r) (w : Equiv.Perm (Fin n))
    (_hw : mapAltIdx w A = S) (π : Equiv.Perm (Fin r))
    (hπ : ∀ i : Fin r, w (A.1.orderEmbOfFin A.2 i) = S.1.orderEmbOfFin S.2 (π i)) :
    permSetSign w A.1 = (Equiv.Perm.sign π : ℝ) := by
  rw [perm_sign_eq_neg_one_pow_invCount]
  unfold permSetSign invCount
  rw [← Finset.prod_filter_mul_prod_filter_not ((A.1 ×ˢ A.1).filter (fun p => p.1 < p.2))
    (fun p => w p.2 < w p.1)]
  have hL : (∏ x ∈ ((A.1 ×ˢ A.1).filter (fun p => p.1 < p.2)).filter (fun p => w p.2 < w p.1),
      if w x.2 < w x.1 then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (((A.1 ×ˢ A.1).filter (fun p => p.1 < p.2)).filter (fun p => w p.2 < w p.1)).card := by
    rw [Finset.prod_congr rfl fun x hx => ite_eq_left (Finset.mem_filter.mp hx).2, Finset.prod_const]
  have hR : (∏ x ∈ ((A.1 ×ˢ A.1).filter (fun p => p.1 < p.2)).filter (fun p => ¬ w p.2 < w p.1),
      if w x.2 < w x.1 then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one fun x hx => ite_eq_right (Finset.mem_filter.mp hx).2
  rw [hL, hR, mul_one]; congr 1
  let eA := A.1.orderEmbOfFin A.2
  let eS := S.1.orderEmbOfFin S.2
  symm
  refine Finset.card_bij (fun ij _ => (eA ij.1, eA ij.2)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hij
    rcases (Finset.mem_filter.mp hij).2 with ⟨hlt, hinv⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.orderEmbOfFin_mem A.1 A.2 i, Finset.orderEmbOfFin_mem A.1 A.2 j⟩, eA.strictMono hlt⟩, ?_⟩
    rw [hπ i, hπ j]; exact eS.strictMono hinv
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    exact Prod.ext (eA.injective (congrArg Prod.fst heq)) (eA.injective (congrArg Prod.snd heq))
  · intro ⟨x, y⟩ hxy
    rcases Finset.mem_filter.mp hxy with ⟨hxy1, hinv⟩
    rcases Finset.mem_filter.mp hxy1 with ⟨hprod, hlt⟩
    rcases Finset.mem_product.mp hprod with ⟨hxA, hyA⟩
    have hxr : x ∈ Set.range eA := by rw [Finset.range_orderEmbOfFin]; exact hxA
    have hyr : y ∈ Set.range eA := by rw [Finset.range_orderEmbOfFin]; exact hyA
    rcases hxr with ⟨i, rfl⟩; rcases hyr with ⟨j, rfl⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, eA.lt_iff_lt.mp hlt, ?_⟩, rfl⟩
    rw [hπ i, hπ j] at hinv; exact eS.lt_iff_lt.mp hinv

/-- Core permutation validity predicate for omitted core tokens `u < v` at gap indices `(g₁, g₂)`. -/
def corePermOk (k : ℕ) (u v : Fin (2 * k + 3)) (_huv : u < v) (g₁ g₂ : ℕ)
    (π : Equiv.Perm (Fin (2 * k + 1))) : Prop :=
  let tok (i : Fin (2 * k + 1)) : ℕ :=
    if i.val < u.val then i.val else if i.val + 1 < v.val then i.val + 1 else i.val + 2
  (∀ i j : Fin (2 * k + 1), i < j → tripleSameBlockNat (tok i) (tok j) → π i < π j) ∧
  (∀ i : Fin (2 * k + 1), tripleSameBlockNat (tok i) u.val →
    if tok i < u.val then (π i).val < g₁ else g₁ ≤ (π i).val) ∧
  (∀ i : Fin (2 * k + 1), tripleSameBlockNat (tok i) v.val →
    if tok i < v.val then (π i).val < g₂ else g₂ ≤ (π i).val)

instance (k : ℕ) (u v : Fin (2 * k + 3)) (huv : u < v) (g₁ g₂ : ℕ) :
    DecidablePred (corePermOk k u v huv g₁ g₂) := by
  intro π; unfold corePermOk; infer_instance

/-- Signed sum of valid core permutations for omitted pair `u < v` at gap indices `(g₁, g₂)`. -/
def corePermSum (k : ℕ) (u v : Fin (2 * k + 3)) (huv : u < v) (g₁ g₂ : ℕ) : ℝ :=
  ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter (corePermOk k u v huv g₁ g₂),
    (Equiv.Perm.sign π : ℝ)

/-- **Master Core-Column Decomposition**: for every `1 <= k`, `m >= 0`, and core omitted pair `u < v < 2k + 3`,
`evalRep (rhoAlt n (2k + 1)) (K_elem L) (stdBasis (coreAltIdx k m u v huv))` expands directly in
the gap-pair basis `M2Vec n (2k + 1) a b` with coefficient `m! * (corePermSum a b + [diff block] corePermSum b a)`. -/
lemma evalRep_K_triple_core_decomp {k m : ℕ} (hk : 1 ≤ k) (u v : Fin (2 * k + 3)) (huv : u < v) :
    let n := 3 + 2 * k + m
    let r := 2 * k + 1
    let L := sortedParts (tripleFamilyPartition k m)
    let hsum := sortedParts_sum (tripleFamilyPartition k m)
    evalRep (rhoAlt n r) (K_elem ℝ L hsum) (stdBasis (coreAltIdx k m u v huv)) =
      (m.factorial : ℝ) • ∑ ab ∈ ordPairs (r + 1),
        (corePermSum k u v huv ab.1.val ab.2.val +
          if tripleSameBlockNat u.val v.val then 0 else corePermSum k u v huv ab.2.val ab.1.val) •
        M2Vec n r ab.1 ab.2 := by
  intro n r L hsum
  set A := coreAltIdx k m u v huv
  let eA := A.1.orderEmbOfFin A.2
  let u' : Fin n := ⟨u.val, by omega⟩
  let v' : Fin n := ⟨v.val, by omega⟩
  let Sing : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => 2 * k + 3 ≤ x.val)
  have hSing_card : Sing.card = m := by
    have hbij : Sing.card = (Finset.Ico (2 * k + 3) n).card :=
      Finset.card_bij (fun x _ => x.val)
        (fun x hx => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, x.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, (Finset.mem_Ico.mp ht).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ht).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hA_compl : ∀ x : Fin n, x ∉ A.1 ↔ x = u' ∨ x = v' ∨ x ∈ Sing := by
    intro x; simp only [A, coreAltIdx, Sing, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, not_and, Fin.ext_iff, u', v']
    constructor
    · intro h
      by_cases hx2 : x.val = v.val
      · exact Or.inr (Or.inl hx2)
      · by_cases hx1 : x.val = u.val
        · exact Or.inl hx1
        · exact Or.inr (Or.inr (by have := h (fun e => hx2 (congrArg Fin.val e)) (fun e => hx1 (congrArg Fin.val e)); omega))
    · rintro (h | h | h) hx2 hx1 hlt
      · exact hx1 (Fin.ext h)
      · exact hx2 (Fin.ext h)
      · omega
  have htok : ∀ i : Fin r, (eA i).val =
      if i.val < u.val then i.val else if i.val + 1 < v.val then i.val + 1 else i.val + 2 :=
    coreAltIdx_orderEmb k m u v huv
  funext S
  rw [evalRep_rhoAlt_K_stdBasis]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  let eS := S.1.orderEmbOfFin S.2
  -- Restrict sum over `LabeledWord L hsum` to `{w | mapAltIdx w.1 A = S}`!
  have hfilt_sum : (∑ w : LabeledWord L hsum, if mapAltIdx w.1 A = S then permSetSign w.1 A.1 else 0) =
      ∑ w ∈ (Finset.univ : Finset (LabeledWord L hsum)).filter (fun w => mapAltIdx w.1 A = S),
        permSetSign w.1 A.1 := by
    rw [Finset.sum_filter]
  rw [hfilt_sum]
  -- Group by the unordered pair `{w u', w v'} = {p, q}` with `p < q` in `S.1ᶜ`!
  let Pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun pq => pq.1 ∉ S.1 ∧ pq.2 ∉ S.1 ∧ pq.1 < pq.2)
  let pairOf (w : LabeledWord L hsum) : Fin n × Fin n :=
    if w.1 u' < w.1 v' then (w.1 u', w.1 v') else (w.1 v', w.1 u')
  have hmaps : ∀ w ∈ (Finset.univ : Finset (LabeledWord L hsum)).filter (fun w => mapAltIdx w.1 A = S),
      pairOf w ∈ Pairs := by
    intro w hw
    have hmap : mapAltIdx w.1 A = S := (Finset.mem_filter.mp hw).2
    have hnot : ∀ x : Fin n, x ∉ A.1 → w.1 x ∉ S.1 := fun x hx hmem => by
      have hEq : A.1.map w.1.toEmbedding = S.1 := congrArg Subtype.val hmap
      rw [← hEq, Finset.mem_map] at hmem
      rcases hmem with ⟨y, hyA, hyx⟩
      exact hx (w.1.injective hyx ▸ hyA)
    have hu_not : w.1 u' ∉ S.1 := hnot u' ((hA_compl u').mpr (Or.inl rfl))
    have hv_not : w.1 v' ∉ S.1 := hnot v' ((hA_compl v').mpr (Or.inr (Or.inl rfl)))
    have hne : w.1 u' ≠ w.1 v' := fun h => ne_of_lt huv (Fin.ext (congrArg (Fin.val (n := n)) (w.1.injective h)))
    dsimp only [pairOf, Pairs]
    split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_not, hv_not, hlt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not, hu_not, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- Evaluate the fiber over each `(p, q) ∈ Pairs`!
  have hfib_pq : ∀ pq ∈ Pairs,
      (∑ w ∈ ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun w => mapAltIdx w.1 A = S)).filter
          (fun w => pairOf w = pq), permSetSign w.1 A.1) =
        (m.factorial : ℝ) *
          (corePermSum k u v huv (gapIdx S pq.1).val (gapIdx S pq.2).val +
           if tripleSameBlockNat u.val v.val then 0
           else corePermSum k u v huv (gapIdx S pq.2).val (gapIdx S pq.1).val) := by
    intro ⟨p, q⟩ hpq
    rcases (Finset.mem_filter.mp hpq).2 with ⟨hpS, hqS, hpq_lt⟩
    let Rem : Finset (Fin n) := (Finset.univ \ S.1).erase p |>.erase q
    have hRem_card : Rem.card = m := by
      have hS_compl : (Finset.univ \ S.1).card = m + 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, S.2]; omega
      have hp_in : p ∈ Finset.univ \ S.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpS⟩
      have hq_in : q ∈ (Finset.univ \ S.1).erase p :=
        Finset.mem_erase.mpr ⟨ne_of_gt hpq_lt, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqS⟩⟩
      rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hp_in, hS_compl]; omega
    -- Helper: given an ordered assignment `(wp, wq) ∈ {(p, q), (q, p)}` with `g₁ = gapIdx S wp, g₂ = gapIdx S wq`,
    -- the sum of `permSetSign w A` over `w` sending `(u', v') ↦ (wp, wq)` equals `m! * corePermSum k u v huv g₁ g₂`!
    have hdir : ∀ (wp wq : Fin n), (wp = p ∧ wq = q) ∨ (wp = q ∧ wq = p) →
        (tripleSameBlockNat u.val v.val → wp < wq) →
        (∑ w ∈ ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun w => mapAltIdx w.1 A = S)).filter
            (fun w => w.1 u' = wp ∧ w.1 v' = wq), permSetSign w.1 A.1) =
          (m.factorial : ℝ) * corePermSum k u v huv (gapIdx S wp).val (gapIdx S wq).val := by
      intro wp wq hpair hsame_ord
      have hwpS : wp ∉ S.1 := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hwqS : wq ∉ S.1 := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hne_pq : wp ≠ wq := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ne_of_lt hpq_lt; exact ne_of_gt hpq_lt]
      have hRem_eq : ∀ y : Fin n, y ∈ Rem ↔ y ∉ S.1 ∧ y ≠ wp ∧ y ≠ wq := by
        intro y; dsimp only [Rem]; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      -- Bijection between `w` in the fiber and `(π, τ)` where `π ∈ corePermOk` and `τ : Equiv.Perm (Fin m)`!
      let eSing := Sing.orderIsoOfFin hSing_card
      let eRem := Rem.orderIsoOfFin hRem_card
      let Wset := ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun w => mapAltIdx w.1 A = S)).filter
          (fun w => w.1 u' = wp ∧ w.1 v' = wq)
      let Pset := (Finset.univ : Finset (Equiv.Perm (Fin r))).filter
          (corePermOk k u v huv (gapIdx S wp).val (gapIdx S wq).val)
      have hbij_card : (∑ w ∈ Wset, permSetSign w.1 A.1) =
          ∑ x ∈ Pset ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m))), (Equiv.Perm.sign x.1 : ℝ) := by
        -- Construct bijection `Wset ↔ Pset ×ˢ univ`!
        let toPair (w : LabeledWord L hsum) (hw : w ∈ Wset) : Equiv.Perm (Fin r) × Equiv.Perm (Fin m) :=
          have hmap : mapAltIdx w.1 A = S := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
          have hEqS : A.1.map w.1.toEmbedding = S.1 := congrArg Subtype.val hmap
          have hwu : w.1 u' = wp := (Finset.mem_filter.mp hw).2.1
          have hwv : w.1 v' = wq := (Finset.mem_filter.mp hw).2.2
          let fCore : Fin r → Fin r := fun i =>
            (S.1.orderIsoOfFin S.2).symm ⟨w.1 (eA i), hEqS ▸ Finset.mem_map.mpr ⟨eA i, Finset.orderEmbOfFin_mem A.1 A.2 i, rfl⟩⟩
          have hfCore_inj : Function.Injective fCore := fun i j h => by
            have h1 := congrArg (fun idx => ((S.1.orderIsoOfFin S.2) idx).1) h
            dsimp only [fCore] at h1; simp only [OrderIso.apply_symm_apply] at h1
            exact eA.injective (w.1.injective h1)
          let π : Equiv.Perm (Fin r) := Equiv.ofBijective fCore (Finite.injective_iff_bijective.mp hfCore_inj)
          let fSing : Fin m → Fin m := fun j =>
            eRem.symm ⟨w.1 (eSing j).1, (hRem_eq _).mpr ⟨fun hmem => by
                rw [← hEqS, Finset.mem_map] at hmem
                rcases hmem with ⟨y, hyA, hyx⟩
                have := w.1.injective hyx
                have hxSing := (Finset.mem_filter.mp (eSing j).2).2
                have hyA' : y.val < 2 * k + 3 := by
                  have h' := (hA_compl y).not.mp (not_not.mpr hyA); simp only [Sing, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h'; omega
                omega,
              fun h => by
                have := w.1.injective (h.trans hwu.symm)
                have hxSing := (Finset.mem_filter.mp (eSing j).2).2; have : (eSing j).1.val = u.val := congrArg Fin.val this; omega,
              fun h => by
                have := w.1.injective (h.trans hwv.symm)
                have hxSing := (Finset.mem_filter.mp (eSing j).2).2; have : (eSing j).1.val = v.val := congrArg Fin.val this; omega⟩⟩
          have hfSing_inj : Function.Injective fSing := fun i j h => by
            have h1 := congrArg (fun idx => (eRem idx).1) h
            dsimp only [fSing] at h1; simp only [OrderIso.apply_symm_apply] at h1
            exact eSing.injective (Subtype.ext (w.1.injective h1))
          let τ : Equiv.Perm (Fin m) := Equiv.ofBijective fSing (Finite.injective_iff_bijective.mp hfSing_inj)
          (π, τ)
        let fromPair (x : Equiv.Perm (Fin r) × Equiv.Perm (Fin m))
            (hx : x ∈ Pset ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))) : LabeledWord L hsum :=
          let π := x.1; let τ := x.2
          let f : Fin n → Fin n := fun y =>
            if hyA : y ∈ A.1 then eS (π ((A.1.orderIsoOfFin A.2).symm ⟨y, hyA⟩))
            else if hyu : y = u' then wp
            else if hyv : y = v' then wq
            else (eRem (τ (eSing.symm ⟨y, by
              have h := (hA_compl y).mp hyA
              rcases h with rfl | rfl | hs
              · exact absurd rfl hyu
              · exact absurd rfl hyv
              · exact hs⟩))).1
          have hf_inj : Function.Injective f := by
            intro y₁ y₂ heq
            dsimp only [f] at heq
            have hrem_in : ∀ t, (eRem t).1 ∈ Rem := fun t => (eRem t).2
            by_cases h1A : y₁ ∈ A.1 <;> by_cases h2A : y₂ ∈ A.1
            · rw [dite_eq_left h1A, dite_eq_left h2A] at heq
              have := π.injective (eS.injective heq)
              have := congrArg (fun idx => ((A.1.orderIsoOfFin A.2) idx).1) this
              simpa using this
            · rw [dite_eq_left h1A, dite_eq_right h2A] at heq
              by_cases h2u : y₂ = u'
              · rw [dite_eq_left h2u] at heq; exact absurd (heq ▸ Finset.orderEmbOfFin_mem S.1 S.2 _) hwpS
              · rw [dite_eq_right h2u] at heq
                by_cases h2v : y₂ = v'
                · rw [dite_eq_left h2v] at heq; exact absurd (heq ▸ Finset.orderEmbOfFin_mem S.1 S.2 _) hwqS
                · rw [dite_eq_right h2v] at heq; exact absurd (heq ▸ Finset.orderEmbOfFin_mem S.1 S.2 _) ((hRem_eq _).mp (hrem_in _)).1
            · rw [dite_eq_right h1A, dite_eq_left h2A] at heq
              by_cases h1u : y₁ = u'
              · rw [dite_eq_left h1u] at heq; exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem S.1 S.2 _) hwpS
              · rw [dite_eq_right h1u] at heq
                by_cases h1v : y₁ = v'
                · rw [dite_eq_left h1v] at heq; exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem S.1 S.2 _) hwqS
                · rw [dite_eq_right h1v] at heq; exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem S.1 S.2 _) ((hRem_eq _).mp (hrem_in _)).1
            · rw [dite_eq_right h1A, dite_eq_right h2A] at heq
              by_cases h1u : y₁ = u' <;> by_cases h2u : y₂ = u'
              · rw [h1u, h2u]
              · rw [dite_eq_left h1u, dite_eq_right h2u] at heq
                by_cases h2v : y₂ = v'
                · rw [dite_eq_left h2v] at heq; exact absurd heq hne_pq
                · rw [dite_eq_right h2v] at heq; exact absurd heq.symm ((hRem_eq _).mp (hrem_in _)).2.1
              · rw [dite_eq_right h1u, dite_eq_left h2u] at heq
                by_cases h1v : y₁ = v'
                · rw [dite_eq_left h1v] at heq; exact absurd heq.symm hne_pq
                · rw [dite_eq_right h1v] at heq; exact absurd heq ((hRem_eq _).mp (hrem_in _)).2.1
              · rw [dite_eq_right h1u, dite_eq_right h2u] at heq
                by_cases h1v : y₁ = v' <;> by_cases h2v : y₂ = v'
                · rw [h1v, h2v]
                · rw [dite_eq_left h1v, dite_eq_right h2v] at heq; exact absurd heq.symm ((hRem_eq _).mp (hrem_in _)).2.2
                · rw [dite_eq_right h1v, dite_eq_left h2v] at heq; exact absurd heq ((hRem_eq _).mp (hrem_in _)).2.2
                · rw [dite_eq_right h1v, dite_eq_right h2v] at heq
                  have := τ.injective (eRem.injective (Subtype.ext heq))
                  have := congrArg (fun idx => (eSing idx).1) this
                  simpa using this
          let perm : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
          ⟨perm, by
            intro y₁ y₂ hblk hlt
            have hok := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
            have hsb := (triple_sameBlock_iff k m y₁ y₂ hlt).mp hblk
            have hy1_c : y₁.val < 2 * k + 3 := by rcases hsb with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
            have hy2_c : y₂.val < 2 * k + 3 := by rcases hsb with ⟨_, h2⟩ | ⟨_, h2, _⟩ <;> omega
            have htsb : tripleSameBlockNat y₁.val y₂.val := by
              rcases hsb with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨h1, by have : y₁.val < y₂.val := hlt; omega, h3⟩
            have htsb_symm : tripleSameBlockNat y₂.val y₁.val := by
              rcases htsb with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h2, h1⟩
              · exact Or.inr ⟨h2, h1, h3.symm⟩
            change f y₁ < f y₂
            dsimp only [f]
            by_cases h1A : y₁ ∈ A.1 <;> by_cases h2A : y₂ ∈ A.1
            · rw [dite_eq_left h1A, dite_eq_left h2A]
              let i₁ := (A.1.orderIsoOfFin A.2).symm ⟨y₁, h1A⟩
              let i₂ := (A.1.orderIsoOfFin A.2).symm ⟨y₂, h2A⟩
              have hi1 : eA i₁ = y₁ := by change ((A.1.orderIsoOfFin A.2) i₁).1 = y₁; simp [i₁]
              have hi2 : eA i₂ = y₂ := by change ((A.1.orderIsoOfFin A.2) i₂).1 = y₂; simp [i₂]
              have hi_lt : i₁ < i₂ := eA.lt_iff_lt.mp (by rw [hi1, hi2]; exact hlt)
              have htok1 : (if i₁.val < u.val then i₁.val else if i₁.val + 1 < v.val then i₁.val + 1 else i₁.val + 2) = y₁.val := by
                rw [← htok i₁, hi1]
              have htok2 : (if i₂.val < u.val then i₂.val else if i₂.val + 1 < v.val then i₂.val + 1 else i₂.val + 2) = y₂.val := by
                rw [← htok i₂, hi2]
              exact eS.strictMono (hok.1 i₁ i₂ hi_lt (by dsimp only; rw [htok1, htok2]; exact htsb))
            · rw [dite_eq_left h1A, dite_eq_right h2A]
              let i₁ := (A.1.orderIsoOfFin A.2).symm ⟨y₁, h1A⟩
              have hi1 : eA i₁ = y₁ := by change ((A.1.orderIsoOfFin A.2) i₁).1 = y₁; simp [i₁]
              have htok1 : (if i₁.val < u.val then i₁.val else if i₁.val + 1 < v.val then i₁.val + 1 else i₁.val + 2) = y₁.val := by
                rw [← htok i₁, hi1]
              have h2uv : y₂ = u' ∨ y₂ = v' := by
                rcases (hA_compl y₂).mp h2A with h | h | hs
                · exact Or.inl h
                · exact Or.inr h
                · have := (Finset.mem_filter.mp hs).2; omega
              have hvne : v' ≠ u' := fun h => ne_of_lt huv (Fin.ext (congrArg (Fin.val (n := n)) h).symm)
              rcases h2uv with rfl | rfl
              · rw [dite_eq_left rfl]
                have hcond := hok.2.1 i₁ (by dsimp only; rw [htok1]; exact htsb)
                dsimp only at hcond; simp only [htok1] at hcond
                rw [ite_eq_left (show y₁.val < u.val from hlt)] at hcond
                exact (gapIdx_lt_iff S hwpS (π i₁)).1.mpr hcond
              · rw [dite_eq_right hvne, dite_eq_left rfl]
                have hcond := hok.2.2 i₁ (by dsimp only; rw [htok1]; exact htsb)
                dsimp only at hcond; simp only [htok1] at hcond
                rw [ite_eq_left (show y₁.val < v.val from hlt)] at hcond
                exact (gapIdx_lt_iff S hwqS (π i₁)).1.mpr hcond
            · rw [dite_eq_right h1A, dite_eq_left h2A]
              let i₂ := (A.1.orderIsoOfFin A.2).symm ⟨y₂, h2A⟩
              have hi2 : eA i₂ = y₂ := by change ((A.1.orderIsoOfFin A.2) i₂).1 = y₂; simp [i₂]
              have htok2 : (if i₂.val < u.val then i₂.val else if i₂.val + 1 < v.val then i₂.val + 1 else i₂.val + 2) = y₂.val := by
                rw [← htok i₂, hi2]
              have h1uv : y₁ = u' ∨ y₁ = v' := by
                rcases (hA_compl y₁).mp h1A with h | h | hs
                · exact Or.inl h
                · exact Or.inr h
                · have := (Finset.mem_filter.mp hs).2; omega
              have hvne : v' ≠ u' := fun h => ne_of_lt huv (Fin.ext (congrArg (Fin.val (n := n)) h).symm)
              rcases h1uv with rfl | rfl
              · rw [dite_eq_left rfl]
                have hcond := hok.2.1 i₂ (by dsimp only; rw [htok2]; exact htsb_symm)
                dsimp only at hcond; simp only [htok2] at hcond
                rw [ite_eq_right (show ¬ y₂.val < u.val by have : u.val < y₂.val := hlt; omega)] at hcond
                exact (gapIdx_lt_iff S hwpS (π i₂)).2.mpr hcond
              · rw [dite_eq_right hvne, dite_eq_left rfl]
                have hcond := hok.2.2 i₂ (by dsimp only; rw [htok2]; exact htsb_symm)
                dsimp only at hcond; simp only [htok2] at hcond
                rw [ite_eq_right (show ¬ y₂.val < v.val by have : v.val < y₂.val := hlt; omega)] at hcond
                exact (gapIdx_lt_iff S hwqS (π i₂)).2.mpr hcond
            · rw [dite_eq_right h1A, dite_eq_right h2A]
              have h1uv : y₁ = u' ∨ y₁ = v' := by
                rcases (hA_compl y₁).mp h1A with h | h | hs
                · exact Or.inl h
                · exact Or.inr h
                · have := (Finset.mem_filter.mp hs).2; omega
              have h2uv : y₂ = u' ∨ y₂ = v' := by
                rcases (hA_compl y₂).mp h2A with h | h | hs
                · exact Or.inl h
                · exact Or.inr h
                · have := (Finset.mem_filter.mp hs).2; omega
              have hvne : v' ≠ u' := fun h => ne_of_lt huv (Fin.ext (congrArg (Fin.val (n := n)) h).symm)
              rcases h1uv with rfl | rfl <;> rcases h2uv with rfl | rfl
              · exact absurd hlt (lt_irrefl _)
              · rw [dite_eq_left rfl, dite_eq_right hvne, dite_eq_left rfl]
                exact hsame_ord htsb
              · exact absurd (lt_trans huv hlt) (lt_irrefl _)
              · exact absurd hlt (lt_irrefl _)⟩
        refine Finset.sum_bij' toPair fromPair ?_ ?_ ?_ ?_ ?_
        · intro w hw
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          have hwu : w.1 u' = wp := (Finset.mem_filter.mp hw).2.1
          have hwv : w.1 v' = wq := (Finset.mem_filter.mp hw).2.2
          have hπ_app : ∀ i : Fin r, eS ((toPair w hw).1 i) = w.1 (eA i) := fun i => by
            change ((S.1.orderIsoOfFin S.2) ((S.1.orderIsoOfFin S.2).symm _)).1 = _
            simp
          refine ⟨?_, ?_, ?_⟩
          · intro i j hij hsb
            dsimp only at hsb; rw [← htok i, ← htok j] at hsb
            have heA_lt : eA i < eA j := eA.strictMono hij
            have hblk : blockOf L hsum (eA i) = blockOf L hsum (eA j) := by
              rw [triple_sameBlock_iff k m (eA i) (eA j) heA_lt]
              have hje : (eA j).val < 3 + 2 * k := by
                have := (eA j).isLt; have hm := Finset.orderEmbOfFin_mem A.1 A.2 j
                have h' := (hA_compl (eA j)).not.mp (not_not.mpr hm)
                simp only [Sing, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h'; omega
              rcases hsb with ⟨h1, h2⟩ | ⟨h1, _, h3⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨h1, hje, h3⟩
            have hw_lt : w.1 (eA i) < w.1 (eA j) := w.2 (eA i) (eA j) hblk heA_lt
            rw [← hπ_app i, ← hπ_app j] at hw_lt
            exact eS.lt_iff_lt.mp hw_lt
          · intro i hsb
            dsimp only at hsb ⊢; simp only [← htok i] at hsb ⊢
            have hne : eA i ≠ u' := fun h => ((hA_compl u').mpr (Or.inl rfl)) (h ▸ Finset.orderEmbOfFin_mem A.1 A.2 i)
            have hie : (eA i).val < 3 + 2 * k := by
              have hm := Finset.orderEmbOfFin_mem A.1 A.2 i
              have h' := (hA_compl (eA i)).not.mp (not_not.mpr hm)
              simp only [Sing, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h'; omega
            split_ifs with hlt
            · have hblk : blockOf L hsum (eA i) = blockOf L hsum u' := by
                rw [triple_sameBlock_iff k m (eA i) u' hlt]
                rcases hsb with ⟨h1, h2⟩ | ⟨h1, _, h3⟩
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨h1, by dsimp [u']; omega, h3⟩
              have hw_lt : eS ((toPair w hw).1 i) < wp := by rw [hπ_app i, ← hwu]; exact w.2 _ _ hblk hlt
              exact (gapIdx_lt_iff S hwpS _).1.mp hw_lt
            · have hgt : u' < eA i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
              have hblk : blockOf L hsum u' = blockOf L hsum (eA i) := by
                rw [triple_sameBlock_iff k m u' (eA i) hgt]
                rcases hsb with ⟨h1, h2⟩ | ⟨_, h2, h3⟩
                · exact Or.inl ⟨h2, h1⟩
                · exact Or.inr ⟨h2, hie, h3.symm⟩
              have hw_lt : wp < eS ((toPair w hw).1 i) := by rw [hπ_app i, ← hwu]; exact w.2 _ _ hblk hgt
              exact (gapIdx_lt_iff S hwpS _).2.mp hw_lt
          · intro i hsb
            dsimp only at hsb ⊢; simp only [← htok i] at hsb ⊢
            have hne : eA i ≠ v' := fun h => ((hA_compl v').mpr (Or.inr (Or.inl rfl))) (h ▸ Finset.orderEmbOfFin_mem A.1 A.2 i)
            have hie : (eA i).val < 3 + 2 * k := by
              have hm := Finset.orderEmbOfFin_mem A.1 A.2 i
              have h' := (hA_compl (eA i)).not.mp (not_not.mpr hm)
              simp only [Sing, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h'; omega
            split_ifs with hlt
            · have hblk : blockOf L hsum (eA i) = blockOf L hsum v' := by
                rw [triple_sameBlock_iff k m (eA i) v' hlt]
                rcases hsb with ⟨h1, h2⟩ | ⟨h1, _, h3⟩
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨h1, by dsimp [v']; omega, h3⟩
              have hw_lt : eS ((toPair w hw).1 i) < wq := by rw [hπ_app i, ← hwv]; exact w.2 _ _ hblk hlt
              exact (gapIdx_lt_iff S hwqS _).1.mp hw_lt
            · have hgt : v' < eA i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
              have hblk : blockOf L hsum v' = blockOf L hsum (eA i) := by
                rw [triple_sameBlock_iff k m v' (eA i) hgt]
                rcases hsb with ⟨h1, h2⟩ | ⟨_, h2, h3⟩
                · exact Or.inl ⟨h2, h1⟩
                · exact Or.inr ⟨h2, hie, h3.symm⟩
              have hw_lt : wq < eS ((toPair w hw).1 i) := by rw [hπ_app i, ← hwv]; exact w.2 _ _ hblk hgt
              exact (gapIdx_lt_iff S hwqS _).2.mp hw_lt
        · intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, ?_⟩
          · apply Subtype.ext; ext z
            simp only [mapAltIdx, Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨y, hyA, rfl⟩
              change (if hy : y ∈ A.1 then eS (x.1 ((A.1.orderIsoOfFin A.2).symm ⟨y, hy⟩)) else _) ∈ S.1
              rw [dite_eq_left hyA]; exact Finset.orderEmbOfFin_mem S.1 S.2 _
            · intro hzS
              let j := (S.1.orderIsoOfFin S.2).symm ⟨z, hzS⟩
              let y := eA (x.1.symm j)
              refine ⟨y, Finset.orderEmbOfFin_mem A.1 A.2 _, ?_⟩
              change (if hy : y ∈ A.1 then eS (x.1 ((A.1.orderIsoOfFin A.2).symm ⟨y, hy⟩)) else _) = z
              rw [dite_eq_left (Finset.orderEmbOfFin_mem A.1 A.2 _)]
              have hyi : (A.1.orderIsoOfFin A.2).symm ⟨y, Finset.orderEmbOfFin_mem A.1 A.2 _⟩ = x.1.symm j :=
                (A.1.orderIsoOfFin A.2).symm_apply_apply (x.1.symm j)
              rw [hyi, x.1.apply_symm_apply]
              change ((S.1.orderIsoOfFin S.2) j).1 = z; simp [j]
          · change (if hy : u' ∈ A.1 then _ else if hu : u' = u' then wp else _) = wp
            rw [dite_eq_right ((hA_compl u').mpr (Or.inl rfl)), dite_eq_left rfl]
          · change (if hy : v' ∈ A.1 then _ else if hu : v' = u' then wp else if hv : v' = v' then wq else _) = wq
            have hvne : v' ≠ u' := fun h => ne_of_lt huv (Fin.ext (congrArg (Fin.val (n := n)) h).symm)
            rw [dite_eq_right ((hA_compl v').mpr (Or.inr (Or.inl rfl))), dite_eq_right hvne, dite_eq_left rfl]
        · intro w hw
          apply Subtype.ext; apply Equiv.ext; intro y
          change (if hyA : y ∈ A.1 then eS ((toPair w hw).1 ((A.1.orderIsoOfFin A.2).symm ⟨y, hyA⟩))
            else if hyu : y = u' then wp
            else if hyv : y = v' then wq
            else (eRem ((toPair w hw).2 (eSing.symm ⟨y, _⟩))).1) = w.1 y
          by_cases hyA : y ∈ A.1
          · rw [dite_eq_left hyA]
            have hEqS : A.1.map w.1.toEmbedding = S.1 :=
              congrArg Subtype.val (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
            have hyw : w.1 (eA ((A.1.orderIsoOfFin A.2).symm ⟨y, hyA⟩)) ∈ S.1 :=
              hEqS ▸ Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem A.1 A.2 _, rfl⟩
            change ((S.1.orderIsoOfFin S.2) ((S.1.orderIsoOfFin S.2).symm
                ⟨w.1 (eA ((A.1.orderIsoOfFin A.2).symm ⟨y, hyA⟩)), hyw⟩)).1 = w.1 y
            rw [(S.1.orderIsoOfFin S.2).apply_symm_apply]
            have hy' : eA ((A.1.orderIsoOfFin A.2).symm ⟨y, hyA⟩) = y := by
              change ((A.1.orderIsoOfFin A.2) ((A.1.orderIsoOfFin A.2).symm ⟨y, hyA⟩)).1 = y; simp
            exact congrArg w.1 hy'
          · rw [dite_eq_right hyA]
            by_cases hyu : y = u'
            · subst hyu; rw [dite_eq_left rfl, (Finset.mem_filter.mp hw).2.1]
            · rw [dite_eq_right hyu]
              by_cases hyv : y = v'
              · subst hyv; rw [dite_eq_left rfl, (Finset.mem_filter.mp hw).2.2]
              · rw [dite_eq_right hyv]
                change (eRem (eRem.symm _)).1 = w.1 y
                simp only [OrderIso.apply_symm_apply]
        · intro x hx
          apply Prod.ext
          · apply Equiv.ext; intro i
            change (S.1.orderIsoOfFin S.2).symm ⟨(fromPair x hx).1 (eA i), _⟩ = x.1 i
            have h1 : (fromPair x hx).1 (eA i) = eS (x.1 i) := by
              change (if hyA : eA i ∈ A.1 then eS (x.1 ((A.1.orderIsoOfFin A.2).symm ⟨eA i, hyA⟩)) else _) = eS (x.1 i)
              rw [dite_eq_left (Finset.orderEmbOfFin_mem A.1 A.2 i)]
              have : (A.1.orderIsoOfFin A.2).symm ⟨eA i, Finset.orderEmbOfFin_mem A.1 A.2 i⟩ = i :=
                (A.1.orderIsoOfFin A.2).symm_apply_apply i
              rw [this]
            apply (S.1.orderIsoOfFin S.2).injective
            apply Subtype.ext; simp [h1, eS]
          · apply Equiv.ext; intro j
            change eRem.symm ⟨(fromPair x hx).1 (eSing j).1, _⟩ = x.2 j
            have h1 : (fromPair x hx).1 (eSing j).1 = (eRem (x.2 j)).1 := by
              have hjs := (Finset.mem_filter.mp (eSing j).2).2
              have hnotA : (eSing j).1 ∉ A.1 := (hA_compl _).mpr (Or.inr (Or.inr (eSing j).2))
              have hneu : (eSing j).1 ≠ u' := fun h => by have := congrArg Fin.val h; dsimp [u'] at this; omega
              have hnev : (eSing j).1 ≠ v' := fun h => by have := congrArg Fin.val h; dsimp [v'] at this; omega
              change (if hyA : (eSing j).1 ∈ A.1 then _ else if hyu : (eSing j).1 = u' then _ else if hyv : (eSing j).1 = v' then _
                else (eRem (x.2 (eSing.symm ⟨(eSing j).1, _⟩))).1) = (eRem (x.2 j)).1
              rw [dite_eq_right hnotA, dite_eq_right hneu, dite_eq_right hnev]
              have : eSing.symm ⟨(eSing j).1, (eSing j).2⟩ = j := eSing.symm_apply_apply j
              rw [this]
            apply eRem.injective
            apply Subtype.ext; simp [h1]
        · intro w hw
          have hmap : mapAltIdx w.1 A = S := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
          exact permSetSign_eq_sign_core A S w.1 hmap (toPair w hw).1 fun i => by
            change w.1 (eA i) = ((S.1.orderIsoOfFin S.2) ((S.1.orderIsoOfFin S.2).symm _)).1
            simp
      rw [hbij_card, Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      rfl
    -- Split the fiber `pairOf w = (p, q)` into `(w u' = p ∧ w v' = q)` and `(w u' = q ∧ w v' = p)`!
    let F := ((Finset.univ : Finset (LabeledWord L hsum)).filter (fun w => mapAltIdx w.1 A = S))
    have hsplit_pq : F.filter (fun w => pairOf w = (p, q)) =
        F.filter (fun w => w.1 u' = p ∧ w.1 v' = q) ∪ F.filter (fun w => w.1 u' = q ∧ w.1 v' = p) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_union, pairOf]
      constructor
      · rintro ⟨hw, hpq'⟩
        split_ifs at hpq' with hlt
        · exact Or.inl ⟨hw, Prod.mk.inj hpq'⟩
        · rcases Prod.mk.inj hpq' with ⟨h1, h2⟩
          exact Or.inr ⟨hw, h2, h1⟩
      · rintro (⟨hw, h1, h2⟩ | ⟨hw, h1, h2⟩)
        · exact ⟨hw, by rw [h1, h2, ite_eq_left hpq_lt]⟩
        · exact ⟨hw, by rw [h1, h2, ite_eq_right (not_lt.mpr (le_of_lt hpq_lt))]⟩
    have hdj_pq : Disjoint (F.filter (fun w => w.1 u' = p ∧ w.1 v' = q))
        (F.filter (fun w => w.1 u' = q ∧ w.1 v' = p)) :=
      Finset.disjoint_left.mpr fun w h1 h2 =>
        ne_of_lt hpq_lt ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    change (∑ w ∈ F.filter (fun w => pairOf w = (p, q)), permSetSign w.1 A.1) = _
    rw [hsplit_pq, Finset.sum_union hdj_pq]
    have hfwd := hdir p q (Or.inl ⟨rfl, rfl⟩) (fun _ => hpq_lt)
    rw [hfwd]
    by_cases hsb : tripleSameBlockNat u.val v.val
    · rw [ite_eq_left hsb, add_zero]
      have hrev0 : (∑ w ∈ F.filter (fun w => w.1 u' = q ∧ w.1 v' = p), permSetSign w.1 A.1) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        exfalso
        have hblk : blockOf L hsum u' = blockOf L hsum v' := by
          rw [triple_sameBlock_iff k m u' v' huv]
          rcases hsb with ⟨h1, h2⟩ | ⟨h1, _, h3⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, by dsimp [v']; omega, h3⟩
        have hlt := w.2 u' v' hblk huv
        rw [(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2] at hlt
        exact lt_asymm hpq_lt hlt
      rw [hrev0, add_zero]
    · rw [ite_eq_right hsb, hdir q p (Or.inr ⟨rfl, rfl⟩) (fun h => absurd h hsb), mul_add]
  rw [Finset.sum_congr rfl hfib_pq, ← Finset.mul_sum]
  congr 1
  -- Group `Pairs` by `(gapIdx S p, gapIdx S q) ∈ ordPairs (r + 1)`!
  have hmaps_ab : ∀ pq ∈ Pairs, (gapIdx S pq.1, gapIdx S pq.2) ∈ ordPairs (r + 1) := by
    intro ⟨p, q⟩ hpq
    rcases (Finset.mem_filter.mp hpq).2 with ⟨_, _, hlt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (S.1.filter (fun y => y < p)).card ≤ (S.1.filter (fun y => y < q)).card
    exact Finset.card_le_card fun y hy => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hy).1, lt_trans (Finset.mem_filter.mp hy).2 hlt⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_ab]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
  have hle : a ≤ b := (Finset.mem_filter.mp hab).2
  have hconst : ∀ pq ∈ Pairs.filter (fun pq => (gapIdx S pq.1, gapIdx S pq.2) = (a, b)),
      (corePermSum k u v huv (gapIdx S pq.1).val (gapIdx S pq.2).val +
        if tripleSameBlockNat u.val v.val then 0
        else corePermSum k u v huv (gapIdx S pq.2).val (gapIdx S pq.1).val) =
      (corePermSum k u v huv a.val b.val +
        if tripleSameBlockNat u.val v.val then 0
        else corePermSum k u v huv b.val a.val) := by
    intro pq hpq
    rcases Prod.mk.inj (Finset.mem_filter.mp hpq).2 with ⟨h1, h2⟩
    rw [h1, h2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hfilt_eq : Pairs.filter (fun pq => (gapIdx S pq.1, gapIdx S pq.2) = (a, b)) =
      (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun pq => pq.1 ∉ S.1 ∧ pq.2 ∉ S.1 ∧ pq.1 < pq.2 ∧ gapIdx S pq.1 = a ∧ gapIdx S pq.2 = b) := by
    ext ⟨p, q⟩; simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
  rw [hfilt_eq]
  exact card_pair_gapIdx_eq (by omega) S hle

/-- Reversal-symmetrization projector `(1/2)(I + (-1)^k R)` on `AltVec n (2 * k + 1)`. -/
noncomputable def revSymAlt (n k : ℕ) : AltVec n (2 * k + 1) →ₗ[ℝ] AltVec n (2 * k + 1) :=
  (1 / 2 : ℝ) • (LinearMap.id + (-1 : ℝ) ^ k • revAlt n (2 * k + 1))

lemma projRevAlt_eq_comp_revSymAlt (n k : ℕ) :
    projRevAlt n (2 * k) ((-1 : ℝ) ^ k) = (projAlt n (2 * k)).comp (revSymAlt n k) := rfl

lemma revSymAlt_ordPairs_sum {n k : ℕ} (C : ℕ → ℕ → ℝ) :
    revSymAlt n k (∑ ab ∈ ordPairs (2 * k + 2), C ab.1.val ab.2.val • M2Vec n (2 * k + 1) ab.1 ab.2) =
      ∑ ab ∈ ordPairs (2 * k + 2),
        ((C ab.1.val ab.2.val + C (2 * k + 1 - ab.2.val) (2 * k + 1 - ab.1.val)) / 2) •
        M2Vec n (2 * k + 1) ab.1 ab.2 := by
  change (1 / 2 : ℝ) •
      ((∑ ab ∈ ordPairs (2 * k + 2), C ab.1.val ab.2.val • M2Vec n (2 * k + 1) ab.1 ab.2) +
       (-1 : ℝ) ^ k • revAlt n (2 * k + 1)
         (∑ ab ∈ ordPairs (2 * k + 2), C ab.1.val ab.2.val • M2Vec n (2 * k + 1) ab.1 ab.2)) = _
  simp only [map_sum, map_smul]
  have hR : (-1 : ℝ) ^ k • (∑ ab ∈ ordPairs (2 * k + 2),
      C ab.1.val ab.2.val • revAlt n (2 * k + 1) (M2Vec n (2 * k + 1) ab.1 ab.2)) =
      ∑ ab ∈ ordPairs (2 * k + 2),
        C (2 * k + 1 - ab.2.val) (2 * k + 1 - ab.1.val) • M2Vec n (2 * k + 1) ab.1 ab.2 := by
    rw [Finset.smul_sum]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    refine Finset.sum_bij (fun ab _ => (ab.2.rev, ab.1.rev)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      have hle : a.val ≤ b.val := (Finset.mem_filter.mp hab).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change 2 * k + 2 - (b.val + 1) ≤ 2 * k + 2 - (a.val + 1); omega
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      rcases Prod.mk.inj h with ⟨hb, ha⟩
      exact Prod.ext (Fin.rev_injective ha) (Fin.rev_injective hb)
    · intro ⟨c, d⟩ hcd
      have hle : c.val ≤ d.val := (Finset.mem_filter.mp hcd).2
      refine ⟨(d.rev, c.rev), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      change 2 * k + 2 - (d.val + 1) ≤ 2 * k + 2 - (c.val + 1); omega
    · intro ⟨a, b⟩ hab
      rw [revAlt_M2Vec, smul_comm (C a.val b.val), smul_smul, hsq, one_smul]
      congr 1
      have ha' : a.rev.val = 2 * k + 1 - a.val := by rw [Fin.val_rev]; omega
      have hb' : b.rev.val = 2 * k + 1 - b.val := by rw [Fin.val_rev]; omega
      rw [ha', hb']
      have h1 : 2 * k + 1 - (2 * k + 1 - a.val) = a.val := by omega
      have h2 : 2 * k + 1 - (2 * k + 1 - b.val) = b.val := by omega
      rw [h1, h2]
  rw [hR, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← add_smul, smul_smul]; congr 1; ring

/-- Reduction of `corePermSum` via an EVEN reordering `σ = prefixPerm _ spec _` to `j! * ∑ prefixSign f`! -/
lemma corePermSum_via_prefix {k s j : ℕ} (hsj : s + 2 * j = 2 * k + 1)
    (u v : Fin (2 * k + 3)) (huv : u < v) (g₁ g₂ : ℕ)
    (spec : Fin s → Fin (2 * k + 1)) (hspec_mono : StrictMono spec)
    (heven : (∑ i : Fin s, (spec i).val - s * (s - 1) / 2) % 2 = 0)
    (P : (Fin s → Fin (2 * k + 1)) → Prop) [DecidablePred P]
    (hiff : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
      let σ := prefixPerm (by omega : s ≤ 2 * k + 1) spec hspec_mono.injective
      corePermOk k u v huv g₁ g₂ (π * σ⁻¹) ↔
        P (fun i : Fin s => π ⟨i.val, by omega⟩) ∧
        ∀ t : Fin j, π ⟨s + 2 * t.val, by omega⟩ < π ⟨s + 2 * t.val + 1, by omega⟩) :
    corePermSum k u v huv g₁ g₂ =
      (j.factorial : ℝ) *
        ∑ f ∈ (Finset.univ : Finset (Fin s → Fin (2 * k + 1))).filter
          (fun f => Function.Injective f ∧ P f), prefixSign f := by
  let σ := prefixPerm (by omega : s ≤ 2 * k + 1) spec hspec_mono.injective
  have hσ_sign : (Equiv.Perm.sign σ : ℝ) = 1 := by
    rw [sign_prefixPerm]
    unfold prefixSign
    have hinv0 : ((Finset.univ : Finset (Fin s × Fin s)).filter
        (fun p => p.1 < p.2 ∧ spec p.2 < spec p.1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨a, b⟩ _ ⟨h1, h2⟩; exact lt_asymm (hspec_mono h1) h2
    rw [hinv0, add_zero]
    set m := (∑ i : Fin s, (spec i).val) - s * (s - 1) / 2
    rw [show m = 2 * (m / 2) by omega, pow_mul]; norm_num
  unfold corePermSum
  have hsub : (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter
      (corePermOk k u v huv g₁ g₂), (Equiv.Perm.sign π : ℝ)) =
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter
        (fun π => P (fun i : Fin s => π ⟨i.val, by omega⟩) ∧
          ∀ t : Fin j, π ⟨s + 2 * t.val, by omega⟩ < π ⟨s + 2 * t.val + 1, by omega⟩),
        (Equiv.Perm.sign π : ℝ) := by
    symm
    refine Finset.sum_bij (fun π _ => π * σ⁻¹) ?_ ?_ ?_ ?_
    · intro π hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff π).mpr (Finset.mem_filter.mp hπ).2⟩
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (τ * σ)).mp (by
        rw [show τ * σ * (prefixPerm (by omega : s ≤ 2 * k + 1) spec hspec_mono.injective)⁻¹ = τ by
          exact mul_inv_cancel_right τ σ]
        exact (Finset.mem_filter.mp hτ).2)⟩, by simp⟩
    · intro π _
      have hσ1 : Equiv.Perm.sign σ = 1 :=
        Units.ext (show (Equiv.Perm.sign σ : ℤ) = 1 by exact_mod_cast hσ_sign)
      rw [map_mul, map_inv, hσ1]; simp
  rw [hsub]
  exact sum_signed_prefix_matchings hsj P

/-- Table 2 (`tab:triple-cols`) rational coefficients `(t2H, t2U, t2V)` for omitted core pair `u < v < 2k + 3`. -/
noncomputable def t2H (k u v : ℕ) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then (k : ℝ) / 2
  else if 3 ≤ u ∧ (u - 3) / 2 = (v - 3) / 2 then (k : ℝ)
  else if (u = 0 ∧ 3 ≤ v ∧ v % 2 = 0) ∨ (u = 2 ∧ 3 ≤ v ∧ v % 2 = 1) then (k : ℝ)
  else 0

noncomputable def t2U (_k u v : ℕ) : ℝ :=
  if (u = 0 ∧ 3 ≤ v ∧ v % 2 = 1) ∨ (u = 2 ∧ 3 ≤ v ∧ v % 2 = 0) then 1 / 2
  else if (u = 0 ∧ 3 ≤ v ∧ v % 2 = 0) ∨ (u = 2 ∧ 3 ≤ v ∧ v % 2 = 1) then -(1 / 2)
  else 0

noncomputable def t2V (k u v : ℕ) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then -(k : ℝ) / 2
  else if u = 0 ∧ v = 2 then (k : ℝ)
  else 0

/-- Helper: compute the remaining `2j` entries of `prefixPerm` when `spec` is strictly monotone. -/
lemma prefixPerm_rem_eq {k s j : ℕ} (hsj : s + 2 * j = 2 * k + 1) (spec : Fin s → Fin (2 * k + 1))
    (hmono : StrictMono spec) (g : Fin (2 * j) → Fin (2 * k + 1)) (hg_mono : StrictMono g)
    (hdisj : ∀ t : Fin (2 * j), ∀ i : Fin s, g t ≠ spec i) :
    ∀ t : Fin (2 * j),
      prefixPerm (by omega : s ≤ 2 * k + 1) spec hmono.injective ⟨s + t.val, by omega⟩ = g t := by
  let img : Finset (Fin (2 * k + 1)) := Finset.univ.image spec
  let comp : Finset (Fin (2 * k + 1)) := Finset.univ \ img
  have hcard : comp.card = 2 * k + 1 - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  have hg_mem : ∀ t : Fin (2 * j), g t ∈ comp := fun t =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
      rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩; exact hdisj t i hi.symm⟩
  let g' : Fin (2 * k + 1 - s) → comp := fun t => ⟨g ⟨t.val, by omega⟩, hg_mem ⟨t.val, by omega⟩⟩
  have hg'_mono : StrictMono g' := fun x y hxy => hg_mono (show (⟨x.val, by omega⟩ : Fin (2 * j)) < ⟨y.val, by omega⟩ from hxy)
  have hg'_bij : Function.Bijective g' :=
    (Fintype.bijective_iff_injective_and_card g').mpr
      ⟨hg'_mono.injective, by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
  have hiso : comp.orderIsoOfFin hcard = ⟨Equiv.ofBijective g' hg'_bij, fun {x y} => hg'_mono.le_iff_le⟩ :=
    Subsingleton.elim _ _
  intro t
  change (if h : s + t.val < s then _ else comp.orderEmbOfFin hcard ⟨s + t.val - s, by omega⟩) = g t
  rw [dite_eq_right (by omega)]
  have hEq : comp.orderEmbOfFin hcard ⟨s + t.val - s, by omega⟩ = g ⟨s + t.val - s, by omega⟩ :=
    congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp hiso) ⟨s + t.val - s, by omega⟩)
  rw [hEq]; exact congrArg g (Fin.ext (by dsimp; omega))

/-- Case 1 (`u < v < 3`): closed form of `corePermSum` via `S_int`. -/
lemma corePermSum_case1 {k : ℕ} (hk : 1 ≤ k) (u v : Fin (2 * k + 3)) (huv : u < v)
    (hv3 : v.val < 3) (g₁ g₂ : ℕ) (hg12 : g₁ ≤ g₂) (hg2r : g₂ ≤ 2 * k + 1) :
    corePermSum k u v huv g₁ g₂ =
      (k.factorial : ℝ) *
        if u.val = 1 ∧ v.val = 2 then S_int 0 g₁
        else if u.val = 0 ∧ v.val = 2 then S_int g₁ g₂
        else S_int g₂ (2 * k + 1) := by
  have huv_lt : u.val < v.val := huv
  let spec : Fin 1 → Fin (2 * k + 1) := fun _ => ⟨0, by omega⟩
  have hmono : StrictMono spec := fun x y hxy => by fin_cases x; fin_cases y; simp at hxy
  let P1 (f : Fin 1 → Fin (2 * k + 1)) : Prop :=
    if u.val = 1 ∧ v.val = 2 then (f 0).val < g₁
    else if u.val = 0 ∧ v.val = 2 then g₁ ≤ (f 0).val ∧ (f 0).val < g₂
    else g₂ ≤ (f 0).val
  have hcore := corePermSum_via_prefix (k := k) (s := 1) (j := k) (by omega) u v huv g₁ g₂
    spec hmono (by simp [spec]) P1 ?_
  · rw [hcore]; congr 1
    unfold S_int
    have hbij : (∑ f ∈ (Finset.univ : Finset (Fin 1 → Fin (2 * k + 1))).filter
        (fun f => Function.Injective f ∧ P1 f), prefixSign f) =
        ∑ x ∈ (Finset.range (2 * k + 1)).filter (fun x =>
          if u.val = 1 ∧ v.val = 2 then x < g₁
          else if u.val = 0 ∧ v.val = 2 then g₁ ≤ x ∧ x < g₂
          else g₂ ≤ x), (-1 : ℝ) ^ x := by
      refine Finset.sum_bij (fun f _ => (f 0).val) ?_ ?_ ?_ ?_
      · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (f 0).isLt, (Finset.mem_filter.mp hf).2.2⟩
      · intro f₁ _ f₂ _ h; funext i; fin_cases i; exact Fin.ext h
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxr, hpx⟩
        refine ⟨fun _ => ⟨x, Finset.mem_range.mp hxr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b _ => Subsingleton.elim a b, hpx⟩, rfl⟩
      · intro f _; exact prefixSign_fin1 f
    rw [hbij]
    split_ifs with h12 h02
    · refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega) fun _ _ => rfl
    · refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega) fun _ _ => rfl
    · refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega) fun _ _ => rfl
  · intro π σ
    have hσ_id : σ = 1 := by
      ext i
      by_cases hi0 : i.val = 0
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi']; simp [σ, prefixPerm, spec]
      · have hrem := prefixPerm_rem_eq (by omega : 1 + 2 * k = 2 * k + 1) spec hmono
          (fun t => ⟨t.val + 1, by omega⟩) (fun a b hab => by simp only [Fin.lt_def] at hab ⊢; omega)
          (fun t i' => by simp [spec, Fin.ext_iff]) ⟨i.val - 1, by omega⟩
        have hi' : (⟨1 + (i.val - 1), by omega⟩ : Fin (2 * k + 1)) = i := Fin.ext (by dsimp; omega)
        rw [hi'] at hrem
        change (σ i).val = i.val
        rw [show σ i = ⟨(i.val - 1) + 1, by omega⟩ from hrem]; dsimp; omega
    rw [hσ_id, inv_one, mul_one]
    unfold corePermOk P1
    dsimp only
    have hcases3 : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 2) := by omega
    have htok_pos : ∀ i : Fin (2 * k + 1), 1 ≤ i.val →
        (if i.val < u.val then i.val else if i.val + 1 < v.val then i.val + 1 else i.val + 2) = i.val + 2 := by
      intro i hi; split_ifs <;> omega
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_⟩
      · rcases hcases3 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have h30 := h3 ⟨0, by omega⟩ (Or.inl ⟨by simp [hu, hv], by omega⟩)
          simp [hu, hv] at h30 ⊢; exact h30
        · have h20 := h2 ⟨0, by omega⟩ (Or.inl ⟨by simp [hu, hv], by omega⟩)
          have h30 := h3 ⟨0, by omega⟩ (Or.inl ⟨by simp [hu, hv], by omega⟩)
          simp [hu, hv] at h20 h30 ⊢; exact ⟨h20, h30⟩
        · have h20 := h2 ⟨0, by omega⟩ (Or.inl ⟨by simp [hu], by omega⟩)
          simp [hu, hv] at h20 ⊢; exact h20
      · intro t
        have hlt : (⟨1 + 2 * t.val, by omega⟩ : Fin (2 * k + 1)) < ⟨1 + 2 * t.val + 1, by omega⟩ := by
          simp only [Fin.lt_def]; omega
        refine h1 _ _ hlt ?_
        rw [htok_pos _ (by dsimp; omega), htok_pos _ (by dsimp; omega)]
        exact Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨hP, hpair⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij hsb
        by_cases hi0 : i.val = 0
        · have hj1 : 1 ≤ j.val := by have : i.val < j.val := hij; omega
          rw [htok_pos j hj1] at hsb
          rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩
          · omega
          · split_ifs at h1 <;> omega
        · rw [htok_pos i (by omega), htok_pos j (by have : i.val < j.val := hij; omega)] at hsb
          rcases hsb with ⟨h1, _⟩ | ⟨_, _, hdiv⟩
          · omega
          · have hijv : i.val < j.val := hij
            have hj_eq : j.val = i.val + 1 ∧ i.val % 2 = 1 := by omega
            let t : Fin k := ⟨(i.val - 1) / 2, by omega⟩
            have hi_eq : i = ⟨1 + 2 * t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            have hj_eq' : j = ⟨1 + 2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            have hp := hpair t; rwa [← hi_eq, ← hj_eq'] at hp
      · intro i hsb
        by_cases hi0 : i.val = 0
        · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi']
          rcases hcases3 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv] at hP ⊢
          · exact le_trans hg12 hP
          · exact hP.1
          · exact hP
        · rw [htok_pos i (by omega)] at hsb; rcases hsb with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
      · intro i hsb
        by_cases hi0 : i.val = 0
        · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi']
          rcases hcases3 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv] at hP ⊢
          · exact hP
          · exact hP.2
          · exact lt_of_lt_of_le hP hg12
        · rw [htok_pos i (by omega)] at hsb; rcases hsb with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega

/-- Case 3 (`u < 3 <= v`): closed form of `corePermSum` via `mixedSum`. -/
lemma corePermSum_case3 {k : ℕ} (hk : 1 ≤ k) (u v : Fin (2 * k + 3)) (huv : u < v)
    (hu3 : u.val < 3) (hv3 : 3 ≤ v.val) (gt gd : ℕ) :
    corePermSum k u v huv gt gd =
      ((k - 1).factorial : ℝ) * mixedSum (2 * k + 1) u.val ((v.val - 3) % 2) gt gd := by
  have huv_lt : u.val < v.val := huv
  let tok (i : Fin (2 * k + 1)) : ℕ :=
    if i.val < u.val then i.val else if i.val + 1 < v.val then i.val + 1 else i.val + 2
  let d : ℕ := (v.val - 3) / 2 + 1
  have hd1 : 1 ≤ d := by omega
  have hdk : d ≤ k := by have := v.isLt; omega
  let rt : ℕ := u.val
  let rd : ℕ := (v.val - 3) % 2
  change corePermSum k u v huv gt gd = ((k - 1).factorial : ℝ) * mixedSum (2 * k + 1) rt rd gt gd
  unfold mixedSum
  let spec : Fin 3 → Fin (2 * k + 1) := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2 * d, by omega⟩]
  have hmono : StrictMono spec := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp [spec, Fin.lt_def] at hxy ⊢ <;> omega
  have heven : (∑ i : Fin 3, (spec i).val - 3 * (3 - 1) / 2) % 2 = 0 := by
    rw [Fin.sum_univ_three]; simp [spec]; omega
  let P3 (f : Fin 3 → Fin (2 * k + 1)) : Prop :=
    f 0 < f 1 ∧ mixedPred rt rd gt gd (f 0).val (f 1).val (f 2).val
  refine corePermSum_via_prefix (k := k) (s := 3) (j := k - 1) (by omega) u v huv gt gd
    spec hmono heven P3 ?_
  intro π σ
  -- Explicit formula for `σ` on `3 + t` (`t : Fin (2 * (k - 1))`)!
  let g : Fin (2 * (k - 1)) → Fin (2 * k + 1) := fun t =>
    if t.val < 2 * (d - 1) then ⟨t.val + 2, by omega⟩ else ⟨t.val + 3, by omega⟩
  have hσ_rem : ∀ t : Fin (2 * (k - 1)), σ ⟨3 + t.val, by omega⟩ = g t :=
    prefixPerm_rem_eq (by omega : 3 + 2 * (k - 1) = 2 * k + 1) spec hmono g
      (fun a b hab => by dsimp only [g]; split_ifs <;> simp only [Fin.lt_def] at hab ⊢ <;> omega)
      (fun t i' => by fin_cases i' <;> dsimp only [g, spec] <;> split_ifs <;> simp [Fin.ext_iff] <;> omega)
  have hσ_pref : ∀ i : Fin 3, σ ⟨i.val, by omega⟩ = spec i := fun i => by
    change (if h : i.val < 3 then spec ⟨i.val, h⟩ else _) = spec i
    rw [dite_eq_left i.isLt]
  have hσ0 : σ ⟨0, by omega⟩ = spec 0 := hσ_pref 0
  have hσ1 : σ ⟨1, by omega⟩ = spec 1 := hσ_pref 1
  have hσ2 : σ ⟨2, by omega⟩ = spec 2 := hσ_pref 2
  -- Helper: `tok (σ x)` for every `x : Fin (2 * k + 1)`!
  have htok_p0 : tok (spec 0) = if u.val = 0 then 1 else 0 := by
    change (if 0 < u.val then 0 else if 0 + 1 < v.val then 0 + 1 else 0 + 2) = _; split_ifs <;> omega
  have htok_p1 : tok (spec 1) = if u.val = 2 then 1 else 2 := by
    change (if 1 < u.val then 1 else if 1 + 1 < v.val then 1 + 1 else 1 + 2) = _; split_ifs <;> omega
  have htok_p2 : tok (spec 2) = if rd = 0 then v.val + 1 else v.val - 1 := by
    change (if 2 * d < u.val then 2 * d else if 2 * d + 1 < v.val then 2 * d + 1 else 2 * d + 2) = _
    dsimp only [rd, d]; split_ifs <;> omega
  have htok_pair : ∀ t : Fin (k - 1),
      let blk : ℕ := if t.val < d - 1 then t.val else t.val + 1
      tok (σ ⟨3 + 2 * t.val, by omega⟩) = 3 + 2 * blk ∧
      tok (σ ⟨3 + 2 * t.val + 1, by omega⟩) = 3 + 2 * blk + 1 := by
    intro t; dsimp only
    have hidx1 : (⟨3 + 2 * t.val + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨3 + (2 * t.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hσ_rem ⟨2 * t.val, by omega⟩, hσ_rem ⟨2 * t.val + 1, by omega⟩]
    by_cases ht : t.val < d - 1
    · have hg0 : g ⟨2 * t.val, by omega⟩ = ⟨2 * t.val + 2, by omega⟩ := by dsimp only [g]; rw [ite_eq_left (by omega)]
      have hg1 : g ⟨2 * t.val + 1, by omega⟩ = ⟨2 * t.val + 3, by omega⟩ := by dsimp only [g]; rw [ite_eq_left (by omega)]
      rw [hg0, hg1, ite_eq_left ht]; dsimp only [tok, d]
      constructor <;> (split_ifs <;> omega)
    · have hg0 : g ⟨2 * t.val, by omega⟩ = ⟨2 * t.val + 3, by omega⟩ := by dsimp only [g]; rw [ite_eq_right (by omega)]
      have hg1 : g ⟨2 * t.val + 1, by omega⟩ = ⟨2 * t.val + 4, by omega⟩ := by dsimp only [g]; rw [ite_eq_right (by omega)]
      rw [hg0, hg1, ite_eq_right ht]; dsimp only [tok, d]
      constructor <;> (split_ifs <;> omega)
  -- Rewrite `corePermOk ... (π * σ⁻¹)` by reindexing `i, j` via `σ`!
  have hrew : corePermOk k u v huv gt gd (π * σ⁻¹) ↔
      (∀ x y : Fin (2 * k + 1), σ x < σ y → tripleSameBlockNat (tok (σ x)) (tok (σ y)) → π x < π y) ∧
      (∀ x : Fin (2 * k + 1), tripleSameBlockNat (tok (σ x)) u.val →
        if tok (σ x) < u.val then (π x).val < gt else gt ≤ (π x).val) ∧
      (∀ x : Fin (2 * k + 1), tripleSameBlockNat (tok (σ x)) v.val →
        if tok (σ x) < v.val then (π x).val < gd else gd ≤ (π x).val) := by
    unfold corePermOk
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x y hxy hsb => by simpa using h1 (σ x) (σ y) hxy hsb,
              fun x hsb => by simpa using h2 (σ x) hsb,
              fun x hsb => by simpa using h3 (σ x) hsb⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i j hij hsb => by
                have := h1 (σ⁻¹ i) (σ⁻¹ j) (by simpa using hij) (by simpa using hsb)
                simpa using this,
              fun i hsb => by simpa using h2 (σ⁻¹ i) (by simpa using hsb),
              fun i hsb => by simpa using h3 (σ⁻¹ i) (by simpa using hsb)⟩
  rw [hrew]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · have hlt01 : σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ := by
        rw [hσ0, hσ1]; simp [spec, Fin.lt_def]
      refine h1 ⟨0, by omega⟩ ⟨1, by omega⟩ hlt01 ?_
      rw [hσ0, hσ1, htok_p0, htok_p1]; exact Or.inl ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
    · have h20 := h2 ⟨0, by omega⟩ (by rw [hσ0, htok_p0]; exact Or.inl ⟨by split_ifs <;> omega, hu3⟩)
      have h21 := h2 ⟨1, by omega⟩ (by rw [hσ1, htok_p1]; exact Or.inl ⟨by split_ifs <;> omega, hu3⟩)
      rw [hσ0, htok_p0] at h20; rw [hσ1, htok_p1] at h21
      dsimp only [rt]; split_ifs at h20 h21 ⊢ <;> first | exact h20 | exact h21 | exact ⟨h20, h21⟩ | omega
    · have h32 := h3 ⟨2, by omega⟩ (by
        rw [hσ2, htok_p2]; exact Or.inr ⟨by dsimp [rd]; split_ifs <;> omega, by omega, by dsimp [rd]; split_ifs <;> omega⟩)
      rw [hσ2, htok_p2] at h32
      dsimp only [rd] at h32 ⊢; split_ifs at h32 ⊢ <;> first | exact h32 | omega
    · intro t
      have hlt : σ ⟨3 + 2 * t.val, by omega⟩ < σ ⟨3 + 2 * t.val + 1, by omega⟩ := by
        have hidx1 : (⟨3 + 2 * t.val + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨3 + (2 * t.val + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1, hσ_rem ⟨2 * t.val, by omega⟩, hσ_rem ⟨2 * t.val + 1, by omega⟩]
        dsimp only [g]; split_ifs <;> simp only [Fin.lt_def] <;> omega
      refine h1 _ _ hlt ?_
      rcases htok_pair t with ⟨ha, hb⟩; rw [ha, hb]
      exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro ⟨⟨h01, hmt, hmd⟩, hpair⟩
    -- Helper: characterize `tok (σ x)` for `x >= 3`!
    have htok_ge3 : ∀ (x : Fin (2 * k + 1)) (_hx : 3 ≤ x.val),
        let t : Fin (k - 1) := ⟨(x.val - 3) / 2, by have := x.isLt; omega⟩
        let blk : ℕ := if t.val < d - 1 then t.val else t.val + 1
        tok (σ x) = 3 + 2 * blk + (x.val - 3) % 2 ∧ blk ≠ d - 1 := by
      intro x hx
      let t : Fin (k - 1) := ⟨(x.val - 3) / 2, by have := x.isLt; omega⟩
      rcases htok_pair t with ⟨ha, hb⟩
      by_cases hpar : (x.val - 3) % 2 = 0
      · have hx' : x = ⟨3 + 2 * t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        have h1 : tok (σ x) = tok (σ ⟨3 + 2 * t.val, by omega⟩) := congrArg (fun z => tok (σ z)) hx'
        dsimp only; rw [h1, ha, hpar, add_zero]; exact ⟨rfl, by split_ifs <;> omega⟩
      · have hpar1 : (x.val - 3) % 2 = 1 := by omega
        have hx' : x = ⟨3 + 2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        have h1 : tok (σ x) = tok (σ ⟨3 + 2 * t.val + 1, by omega⟩) := congrArg (fun z => tok (σ z)) hx'
        dsimp only; rw [h1, hb, hpar1]; exact ⟨rfl, by split_ifs <;> omega⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy hsb
      by_cases hx3 : x.val < 3 <;> by_cases hy3 : y.val < 3
      · have hx' : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ := by
          rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        have hy' : y = ⟨0, by omega⟩ ∨ y = ⟨1, by omega⟩ ∨ y = ⟨2, by omega⟩ := by
          rcases (by omega : y.val = 0 ∨ y.val = 1 ∨ y.val = 2) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases hx' with hx0 | hx1 | hx2 <;> rcases hy' with hy0 | hy1 | hy2
        · rw [hx0, hy0] at hxy; exact absurd hxy (lt_irrefl _)
        · rw [hx0, hy1]; exact h01
        · rw [hx0, hy2, hσ0, hσ2, htok_p0, htok_p2] at hsb
          dsimp [rd] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [hx1, hy0, hσ1, hσ0] at hxy; simp [spec] at hxy
        · rw [hx1, hy1] at hxy; exact absurd hxy (lt_irrefl _)
        · rw [hx1, hy2, hσ1, hσ2, htok_p1, htok_p2] at hsb
          dsimp [rd] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [hx2, hy0, hσ2, hσ0] at hxy; simp [spec] at hxy
        · rw [hx2, hy1, hσ2, hσ1] at hxy; simp [spec] at hxy
        · rw [hx2, hy2] at hxy; exact absurd hxy (lt_irrefl _)
      · rcases htok_ge3 y (by omega) with ⟨htoky, hne_d⟩
        rw [htoky] at hsb
        rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h
        · rw [show x = ⟨0, by omega⟩ from Fin.ext h, hσ0, htok_p0] at hsb
          split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [show x = ⟨1, by omega⟩ from Fin.ext h, hσ1, htok_p1] at hsb
          split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [show x = ⟨2, by omega⟩ from Fin.ext h, hσ2, htok_p2] at hsb
          dsimp [rd, d] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
      · rcases htok_ge3 x (by omega) with ⟨htokx, hne_d⟩
        rw [htokx] at hsb
        rcases (by omega : y.val = 0 ∨ y.val = 1 ∨ y.val = 2) with h | h | h
        · rw [show y = ⟨0, by omega⟩ from Fin.ext h, hσ0, htok_p0] at hsb
          split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [show y = ⟨1, by omega⟩ from Fin.ext h, hσ1, htok_p1] at hsb
          split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [show y = ⟨2, by omega⟩ from Fin.ext h, hσ2, htok_p2] at hsb
          dsimp [rd, d] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
      · rcases htok_ge3 x (by omega) with ⟨htokx, _⟩
        rcases htok_ge3 y (by omega) with ⟨htoky, _⟩
        rw [htokx, htoky] at hsb
        rcases hsb with ⟨h1, _⟩ | ⟨_, _, hdiv⟩
        · omega
        · have hsame_t : (x.val - 3) / 2 = (y.val - 3) / 2 := by
            dsimp only at hdiv; split_ifs at hdiv <;> omega
          have hσ_lt : x.val < y.val := by
            have hx' := hσ_rem ⟨x.val - 3, by have := x.isLt; omega⟩
            have hy' := hσ_rem ⟨y.val - 3, by have := y.isLt; omega⟩
            rw [show (⟨3 + (x.val - 3), by omega⟩ : Fin (2 * k + 1)) = x from Fin.ext (by dsimp; omega)] at hx'
            rw [show (⟨3 + (y.val - 3), by omega⟩ : Fin (2 * k + 1)) = y from Fin.ext (by dsimp; omega)] at hy'
            rw [hx', hy'] at hxy; dsimp only [g] at hxy; split_ifs at hxy <;> simp only [Fin.lt_def] at hxy <;> omega
          let t : Fin (k - 1) := ⟨(x.val - 3) / 2, by have := x.isLt; omega⟩
          have hx_eq : x = ⟨3 + 2 * t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hy_eq : y = ⟨3 + 2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hp := hpair t; rwa [← hx_eq, ← hy_eq] at hp
    · intro x hsb
      by_cases hx3 : x.val < 3
      · rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h
        · rw [show x = ⟨0, by omega⟩ from Fin.ext h, hσ0, htok_p0]; dsimp only [rt] at hmt
          split_ifs at hmt ⊢ <;> first | exact hmt | exact hmt.1 | exact lt_trans h01 hmt | omega
        · rw [show x = ⟨1, by omega⟩ from Fin.ext h, hσ1, htok_p1]; dsimp only [rt] at hmt
          split_ifs at hmt ⊢ <;> first | exact hmt | exact hmt.2 | exact le_trans hmt (le_of_lt h01) | omega
        · rw [show x = ⟨2, by omega⟩ from Fin.ext h, hσ2, htok_p2] at hsb
          dsimp [rd] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
      · rcases htok_ge3 x (by omega) with ⟨htokx, _⟩
        rw [htokx] at hsb; rcases hsb with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
    · intro x hsb
      by_cases hx3 : x.val < 3
      · rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h
        · rw [show x = ⟨0, by omega⟩ from Fin.ext h, hσ0, htok_p0] at hsb
          split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [show x = ⟨1, by omega⟩ from Fin.ext h, hσ1, htok_p1] at hsb
          split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [show x = ⟨2, by omega⟩ from Fin.ext h, hσ2, htok_p2]; dsimp only [rd] at hmd ⊢
          split_ifs at hmd ⊢ <;> first | exact hmd | omega
      · rcases htok_ge3 x (by omega) with ⟨htokx, hne_d⟩
        rw [htokx] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨_, _, hdiv⟩ <;> (dsimp [d] at *; omega)

/-- Case 2 (`3 <= u < v`, same double): `corePermSum` equals `(k - 1)! * k`. -/
lemma corePermSum_case2 {k : ℕ} (hk : 1 ≤ k) (u v : Fin (2 * k + 3)) (huv : u < v)
    (hu3 : 3 ≤ u.val) (hsame : (u.val - 3) / 2 = (v.val - 3) / 2) (g₁ g₂ : ℕ) :
    corePermSum k u v huv g₁ g₂ = ((k - 1).factorial : ℝ) * (k : ℝ) := by
  have huv_lt : u.val < v.val := huv
  let spec : Fin 3 → Fin (2 * k + 1) := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  have hmono : StrictMono spec := by intro x y hxy; fin_cases x <;> fin_cases y <;> simp [spec, Fin.lt_def] at hxy ⊢
  let P3 (f : Fin 3 → Fin (2 * k + 1)) : Prop := f 0 < f 1 ∧ (f 1).val < (f 2).val
  have hcore := corePermSum_via_prefix (k := k) (s := 3) (j := k - 1) (by omega) u v huv g₁ g₂
    spec hmono (by rw [Fin.sum_univ_three]; simp [spec]) P3 ?_
  · rw [hcore]; congr 1
    have hT : (∑ f ∈ (Finset.univ : Finset (Fin 3 → Fin (2 * k + 1))).filter
        (fun f => Function.Injective f ∧ P3 f), prefixSign f) = T_int 0 (2 * k + 1) := by
      dsimp only [P3]
      rw [sum_pfx3_eq_triple (fun _ y z => y < z)]
      unfold T_int
      have hEq : (∑ x ∈ Finset.range (2 * k + 1), ∑ y ∈ Finset.Ico (x + 1) (2 * k + 1),
          ∑ z ∈ Finset.range (2 * k + 1),
            if z ≠ x ∧ z ≠ y ∧ y < z then
              (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
            else 0) =
          ∑ x ∈ Finset.Ico 0 (2 * k + 1), ∑ y ∈ Finset.Ico (x + 1) (2 * k + 1),
            ∑ z ∈ Finset.Ico (y + 1) (2 * k + 1), -((-1 : ℝ) ^ (x + y + z)) := by
        rw [Nat.Ico_zero_eq_range]
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        have hxy : x < y := by have := (Finset.mem_Ico.mp hy).1; omega
        have hyr : y + 1 ≤ 2 * k + 1 := (Finset.mem_Ico.mp hy).2
        rw [← Nat.Ico_zero_eq_range, sum_Ico_split (Nat.zero_le (y + 1)) hyr]
        have hlo : (∑ z ∈ Finset.Ico 0 (y + 1),
            if z ≠ x ∧ z ≠ y ∧ y < z then
              (if x < z ∧ z < y then (-1 : ℝ) ^ (x + y + z) else -((-1 : ℝ) ^ (x + y + z)))
            else 0) = 0 :=
          Finset.sum_eq_zero fun z hz => by have := (Finset.mem_Ico.mp hz).2; rw [ite_eq_right (by omega)]
        rw [hlo, zero_add]
        refine Finset.sum_congr rfl fun z hz => by
          have hyz : y < z := (Finset.mem_Ico.mp hz).1
          rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      have hT_sign : T_int 0 (2 * k + 1) =
          ∑ x ∈ Finset.Ico 0 (2 * k + 1), ∑ y ∈ Finset.Ico (x + 1) (2 * k + 1),
            ∑ z ∈ Finset.Ico (y + 1) (2 * k + 1), -((-1 : ℝ) ^ (x + y + z)) := rfl
      rw [hEq, ← hT_sign]
    rw [hT, (table2_rev_avg k 0 0 le_rfl (by omega)).2.2.2.1]
  · intro π σ
    have hσ_id : σ = 1 := by
      ext i
      by_cases hi3 : i.val < 3
      · have hp : σ i = spec ⟨i.val, hi3⟩ :=
          (congrArg σ (Fin.ext rfl)).trans (prefixPerm_apply_lt (by omega) spec hmono.injective ⟨i.val, hi3⟩)
        change (σ i).val = i.val; rw [hp]
        rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h <;> simp [spec, h]
      · have hrem := prefixPerm_rem_eq (by omega : 3 + 2 * (k - 1) = 2 * k + 1) spec hmono
          (fun t => ⟨t.val + 3, by omega⟩) (fun a b hab => by simp only [Fin.lt_def] at hab ⊢; omega)
          (fun t i' => by fin_cases i' <;> simp [spec, Fin.ext_iff]) ⟨i.val - 3, by omega⟩
        have hi' : (⟨3 + (i.val - 3), by omega⟩ : Fin (2 * k + 1)) = i := Fin.ext (by dsimp; omega)
        rw [hi'] at hrem
        change (σ i).val = i.val
        rw [show σ i = ⟨(i.val - 3) + 3, by omega⟩ from hrem]; dsimp; omega
    rw [hσ_id, inv_one, mul_one]
    unfold corePermOk P3
    dsimp only
    have huv_eq : u.val % 2 = 1 ∧ v.val = u.val + 1 := by omega
    have htok_lt : ∀ i : Fin (2 * k + 1), i.val < 3 →
        (if i.val < u.val then i.val else if i.val + 1 < v.val then i.val + 1 else i.val + 2) = i.val := fun i hi => by
      split_ifs <;> omega
    have htok_ge : ∀ i : Fin (2 * k + 1), 3 ≤ i.val →
        (if i.val < u.val then i.val else if i.val + 1 < v.val then i.val + 1 else i.val + 2) =
          if i.val < u.val then i.val else i.val + 2 := fun i hi => by
      split_ifs <;> omega
    constructor
    · rintro ⟨h1, _, _⟩
      refine ⟨⟨h1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp only [Fin.lt_def]; omega) (by rw [htok_lt _ (by dsimp; omega), htok_lt _ (by dsimp; omega)]; exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩),
               h1 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp only [Fin.lt_def]; omega) (by rw [htok_lt _ (by dsimp; omega), htok_lt _ (by dsimp; omega)]; exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)⟩, ?_⟩
      intro t
      refine h1 ⟨3 + 2 * t.val, by omega⟩ ⟨3 + 2 * t.val + 1, by omega⟩ (by simp only [Fin.lt_def]; omega) ?_
      rw [htok_ge _ (by dsimp; omega), htok_ge _ (by dsimp; omega)]
      exact Or.inr ⟨by dsimp; split_ifs <;> omega, by dsimp; split_ifs <;> omega, by dsimp; split_ifs <;> omega⟩
    · rintro ⟨⟨h01, h12⟩, hpair⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij hsb
        by_cases hi3 : i.val < 3 <;> by_cases hj3 : j.val < 3
        · have hijv : i.val < j.val := hij
          rcases (by omega : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2)) with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, show j = ⟨1, by omega⟩ from Fin.ext hj]; exact h01
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, show j = ⟨2, by omega⟩ from Fin.ext hj]; exact lt_trans h01 h12
          · rw [show i = ⟨1, by omega⟩ from Fin.ext hi, show j = ⟨2, by omega⟩ from Fin.ext hj]; exact h12
        · rw [htok_lt i hi3, htok_ge j (by omega)] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · have : i.val < j.val := hij; omega
        · rw [htok_ge i (by omega), htok_ge j (by omega)] at hsb
          rcases hsb with ⟨h1, _⟩ | ⟨_, _, hdiv⟩
          · split_ifs at h1 <;> omega
          · have hijv : i.val < j.val := hij
            have hpar : j.val = i.val + 1 ∧ (i.val - 3) % 2 = 0 := by split_ifs at hdiv <;> omega
            let t : Fin (k - 1) := ⟨(i.val - 3) / 2, by have := i.isLt; omega⟩
            have hi_eq : i = ⟨3 + 2 * t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            have hj_eq : j = ⟨3 + 2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            have hp := hpair t; rwa [← hi_eq, ← hj_eq] at hp
      · intro i hsb
        by_cases hi3 : i.val < 3
        · rw [htok_lt i hi3] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [htok_ge i (by omega)] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
      · intro i hsb
        by_cases hi3 : i.val < 3
        · rw [htok_lt i hi3] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [htok_ge i (by omega)] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)

set_option maxHeartbeats 400000 in
/-- Case 4 (`3 <= u < v`, distinct doubles): `corePermSum` via `Fin 5` prefix sum. -/
lemma corePermSum_case4 {k : ℕ} (hk : 1 ≤ k) (u v : Fin (2 * k + 3)) (huv : u < v)
    (hu3 : 3 ≤ u.val) (hnsame : (u.val - 3) / 2 ≠ (v.val - 3) / 2) (g₁ g₂ : ℕ) :
    corePermSum k u v huv g₁ g₂ =
      ((k - 2).factorial : ℝ) *
        ∑ f ∈ (Finset.univ : Finset (Fin 5 → Fin (2 * k + 1))).filter
          (fun f => Function.Injective f ∧ f 0 < f 1 ∧ f 1 < f 2 ∧
            (if (u.val - 3) % 2 = 0 then g₁ ≤ (f 3).val else (f 3).val < g₁) ∧
            (if (v.val - 3) % 2 = 0 then g₂ ≤ (f 4).val else (f 4).val < g₂)),
          prefixSign f := by
  have huv_lt : u.val < v.val := huv
  have hvlt : v.val < 2 * k + 3 := v.isLt
  let tok (i : Fin (2 * k + 1)) : ℕ :=
    if i.val < u.val then i.val else if i.val + 1 < v.val then i.val + 1 else i.val + 2
  let d₁ : ℕ := (u.val - 3) / 2 + 1
  let d₂ : ℕ := (v.val - 3) / 2 + 1
  have hd12 : 1 ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  let r₁ : ℕ := (u.val - 3) % 2
  let r₂ : ℕ := (v.val - 3) % 2
  let spec : Fin 5 → Fin (2 * k + 1) :=
    ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2 * d₁ + 1, by omega⟩, ⟨2 * d₂, by omega⟩]
  have hmono : StrictMono spec := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp [spec, Fin.lt_def] at hxy ⊢ <;> omega
  have heven : (∑ i : Fin 5, (spec i).val - 5 * (5 - 1) / 2) % 2 = 0 := by
    rw [Fin.sum_univ_five]; simp [spec]; omega
  let P5 (f : Fin 5 → Fin (2 * k + 1)) : Prop :=
    f 0 < f 1 ∧ f 1 < f 2 ∧
    (if r₁ = 0 then g₁ ≤ (f 3).val else (f 3).val < g₁) ∧
    (if r₂ = 0 then g₂ ≤ (f 4).val else (f 4).val < g₂)
  refine corePermSum_via_prefix (k := k) (s := 5) (j := k - 2) (by omega) u v huv g₁ g₂
    spec hmono heven P5 ?_
  intro π σ
  let g : Fin (2 * (k - 2)) → Fin (2 * k + 1) := fun t =>
    if t.val < 2 * (d₁ - 1) then ⟨t.val + 3, by omega⟩
    else if t.val < 2 * (d₂ - 2) then ⟨t.val + 4, by omega⟩
    else ⟨t.val + 5, by omega⟩
  have hσ_rem : ∀ t : Fin (2 * (k - 2)), σ ⟨5 + t.val, by omega⟩ = g t :=
    prefixPerm_rem_eq (by omega : 5 + 2 * (k - 2) = 2 * k + 1) spec hmono g
      (fun a b hab => by dsimp only [g]; split_ifs <;> simp only [Fin.lt_def] at hab ⊢ <;> omega)
      (fun t i' => by fin_cases i' <;> dsimp only [g, spec] <;> split_ifs <;> simp [Fin.ext_iff] <;> omega)
  have hσ_pref : ∀ i : Fin 5, σ ⟨i.val, by omega⟩ = spec i := fun i => by
    change (if h : i.val < 5 then spec ⟨i.val, h⟩ else _) = spec i
    rw [dite_eq_left i.isLt]
  have hσ0 : σ ⟨0, by omega⟩ = spec 0 := hσ_pref 0
  have hσ1 : σ ⟨1, by omega⟩ = spec 1 := hσ_pref 1
  have hσ2 : σ ⟨2, by omega⟩ = spec 2 := hσ_pref 2
  have hσ3 : σ ⟨3, by omega⟩ = spec 3 := hσ_pref 3
  have hσ4 : σ ⟨4, by omega⟩ = spec 4 := hσ_pref 4
  have htok_0 : tok (spec 0) = 0 := by
    change (if 0 < u.val then 0 else if 0 + 1 < v.val then 0 + 1 else 0 + 2) = 0; split_ifs <;> omega
  have htok_1 : tok (spec 1) = 1 := by
    change (if 1 < u.val then 1 else if 1 + 1 < v.val then 1 + 1 else 1 + 2) = 1; split_ifs <;> omega
  have htok_2 : tok (spec 2) = 2 := by
    change (if 2 < u.val then 2 else if 2 + 1 < v.val then 2 + 1 else 2 + 2) = 2; split_ifs <;> omega
  have htok_3 : tok (spec 3) = if r₁ = 0 then u.val + 1 else u.val - 1 := by
    change (if 2 * d₁ + 1 < u.val then 2 * d₁ + 1 else if 2 * d₁ + 1 + 1 < v.val then 2 * d₁ + 1 + 1 else 2 * d₁ + 1 + 2) = _
    dsimp only [r₁, d₁]; split_ifs <;> omega
  have htok_4 : tok (spec 4) = if r₂ = 0 then v.val + 1 else v.val - 1 := by
    change (if 2 * d₂ < u.val then 2 * d₂ else if 2 * d₂ + 1 < v.val then 2 * d₂ + 1 else 2 * d₂ + 2) = _
    dsimp only [r₂, d₂]; split_ifs <;> omega
  have htok_pair : ∀ t : Fin (k - 2),
      let blk : ℕ := if t.val < d₁ - 1 then t.val else if t.val < d₂ - 2 then t.val + 1 else t.val + 2
      tok (σ ⟨5 + 2 * t.val, by omega⟩) = 3 + 2 * blk ∧
      tok (σ ⟨5 + 2 * t.val + 1, by omega⟩) = 3 + 2 * blk + 1 := by
    intro t; dsimp only
    have hidx1 : (⟨5 + 2 * t.val + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨5 + (2 * t.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hσ_rem ⟨2 * t.val, by omega⟩, hσ_rem ⟨2 * t.val + 1, by omega⟩]
    by_cases ht1 : t.val < d₁ - 1
    · have hg0 : g ⟨2 * t.val, by omega⟩ = ⟨2 * t.val + 3, by omega⟩ := by dsimp only [g]; rw [ite_eq_left (by omega)]
      have hg1 : g ⟨2 * t.val + 1, by omega⟩ = ⟨2 * t.val + 4, by omega⟩ := by dsimp only [g]; rw [ite_eq_left (by omega)]
      rw [hg0, hg1, ite_eq_left ht1]; dsimp only [tok, d₁, d₂]
      constructor <;> (split_ifs <;> omega)
    · by_cases ht2 : t.val < d₂ - 2
      · have hg0 : g ⟨2 * t.val, by omega⟩ = ⟨2 * t.val + 4, by omega⟩ := by dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have hg1 : g ⟨2 * t.val + 1, by omega⟩ = ⟨2 * t.val + 5, by omega⟩ := by dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hg0, hg1, ite_eq_right ht1, ite_eq_left ht2]; dsimp only [tok, d₁, d₂]
        constructor <;> (split_ifs <;> omega)
      · have hg0 : g ⟨2 * t.val, by omega⟩ = ⟨2 * t.val + 5, by omega⟩ := by dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hg1 : g ⟨2 * t.val + 1, by omega⟩ = ⟨2 * t.val + 6, by omega⟩ := by dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hg0, hg1, ite_eq_right ht1, ite_eq_right ht2]; dsimp only [tok, d₁, d₂]
        constructor <;> (split_ifs <;> omega)
  have hrew : corePermOk k u v huv g₁ g₂ (π * σ⁻¹) ↔
      (∀ x y : Fin (2 * k + 1), σ x < σ y → tripleSameBlockNat (tok (σ x)) (tok (σ y)) → π x < π y) ∧
      (∀ x : Fin (2 * k + 1), tripleSameBlockNat (tok (σ x)) u.val →
        if tok (σ x) < u.val then (π x).val < g₁ else g₁ ≤ (π x).val) ∧
      (∀ x : Fin (2 * k + 1), tripleSameBlockNat (tok (σ x)) v.val →
        if tok (σ x) < v.val then (π x).val < g₂ else g₂ ≤ (π x).val) := by
    unfold corePermOk
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x y hxy hsb => by simpa using h1 (σ x) (σ y) hxy hsb,
              fun x hsb => by simpa using h2 (σ x) hsb,
              fun x hsb => by simpa using h3 (σ x) hsb⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i j hij hsb => by
                have := h1 (σ⁻¹ i) (σ⁻¹ j) (by simpa using hij) (by simpa using hsb)
                simpa using this,
              fun i hsb => by simpa using h2 (σ⁻¹ i) (by simpa using hsb),
              fun i hsb => by simpa using h3 (σ⁻¹ i) (by simpa using hsb)⟩
  rw [hrew]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · refine h1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by rw [hσ0, hσ1]; simp [spec, Fin.lt_def])
        (by rw [hσ0, hσ1, htok_0, htok_1]; exact Or.inl ⟨by decide, by decide⟩)
    · refine h1 ⟨1, by omega⟩ ⟨2, by omega⟩ (by rw [hσ1, hσ2]; simp [spec, Fin.lt_def])
        (by rw [hσ1, hσ2, htok_1, htok_2]; exact Or.inl ⟨by decide, by decide⟩)
    · have h23 := h2 ⟨3, by omega⟩ (by
        rw [hσ3, htok_3]; exact Or.inr ⟨by dsimp [r₁]; split_ifs <;> omega, by omega, by dsimp [r₁]; split_ifs <;> omega⟩)
      rw [hσ3, htok_3] at h23; dsimp [r₁] at h23 ⊢; split_ifs at h23 ⊢ <;> first | exact h23 | omega
    · have h34 := h3 ⟨4, by omega⟩ (by
        rw [hσ4, htok_4]; exact Or.inr ⟨by dsimp [r₂]; split_ifs <;> omega, by omega, by dsimp [r₂]; split_ifs <;> omega⟩)
      rw [hσ4, htok_4] at h34; dsimp [r₂] at h34 ⊢; split_ifs at h34 ⊢ <;> first | exact h34 | omega
    · intro t
      have hlt : σ ⟨5 + 2 * t.val, by omega⟩ < σ ⟨5 + 2 * t.val + 1, by omega⟩ := by
        have hidx1 : (⟨5 + 2 * t.val + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨5 + (2 * t.val + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1, hσ_rem ⟨2 * t.val, by omega⟩, hσ_rem ⟨2 * t.val + 1, by omega⟩]
        dsimp only [g]; split_ifs <;> simp only [Fin.lt_def] <;> omega
      refine h1 _ _ hlt ?_
      rcases htok_pair t with ⟨ha, hb⟩; rw [ha, hb]; exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro ⟨⟨h01, h12, hm1, hm2⟩, hpair⟩
    have htok_ge5 : ∀ (x : Fin (2 * k + 1)) (_hx : 5 ≤ x.val),
        let t : Fin (k - 2) := ⟨(x.val - 5) / 2, by have := x.isLt; omega⟩
        let blk : ℕ := if t.val < d₁ - 1 then t.val else if t.val < d₂ - 2 then t.val + 1 else t.val + 2
        tok (σ x) = 3 + 2 * blk + (x.val - 5) % 2 ∧ blk ≠ d₁ - 1 ∧ blk ≠ d₂ - 1 := by
      intro x hx
      let t : Fin (k - 2) := ⟨(x.val - 5) / 2, by have := x.isLt; omega⟩
      rcases htok_pair t with ⟨ha, hb⟩
      by_cases hpar : (x.val - 5) % 2 = 0
      · have hx' : x = ⟨5 + 2 * t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        have h1 : tok (σ x) = tok (σ ⟨5 + 2 * t.val, by omega⟩) := congrArg (fun z => tok (σ z)) hx'
        dsimp only; rw [h1, ha, hpar, add_zero]; exact ⟨rfl, by split_ifs <;> omega, by split_ifs <;> omega⟩
      · have hpar1 : (x.val - 5) % 2 = 1 := by omega
        have hx' : x = ⟨5 + 2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        have h1 : tok (σ x) = tok (σ ⟨5 + 2 * t.val + 1, by omega⟩) := congrArg (fun z => tok (σ z)) hx'
        dsimp only; rw [h1, hb, hpar1]; exact ⟨rfl, by split_ifs <;> omega, by split_ifs <;> omega⟩
    have htok_ge5_blk : ∀ (z : Fin (2 * k + 1)), 5 ≤ z.val →
        3 ≤ tok (σ z) ∧ (tok (σ z) - 3) / 2 ≠ d₁ - 1 ∧ (tok (σ z) - 3) / 2 ≠ d₂ - 1 := by
      intro z hz; rcases htok_ge5 z hz with ⟨h1, h2, h3⟩; rw [h1]; exact ⟨by omega, by omega, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy hsb
      by_cases hx5 : x.val < 5 <;> by_cases hy5 : y.val < 5
      · have hσ_val : ∀ (z : Fin (2 * k + 1)) (hz : z.val < 5), σ z = spec ⟨z.val, hz⟩ := fun z hz =>
          (congrArg σ (Fin.ext rfl)).trans (prefixPerm_apply_lt (by omega) spec hmono.injective ⟨z.val, hz⟩)
        rw [hσ_val x hx5, hσ_val y hy5] at hxy hsb
        have hxy_lt : x.val < y.val := hmono.lt_iff_lt.mp hxy
        by_cases hy3 : y.val < 3
        · rcases (by omega : (x.val = 0 ∧ y.val = 1) ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 2)) with
            ⟨hx0, hy1⟩ | ⟨hx0, hy2⟩ | ⟨hx1, hy2⟩
          · have hx' : x = ⟨0, by omega⟩ := Fin.ext hx0
            have hy' : y = ⟨1, by omega⟩ := Fin.ext hy1
            have hp : π ⟨0, by omega⟩ < π ⟨1, by omega⟩ := h01
            rwa [← hx', ← hy'] at hp
          · have hx' : x = ⟨0, by omega⟩ := Fin.ext hx0
            have hy' : y = ⟨2, by omega⟩ := Fin.ext hy2
            have hp : π ⟨0, by omega⟩ < π ⟨2, by omega⟩ := lt_trans h01 h12
            rwa [← hx', ← hy'] at hp
          · have hx' : x = ⟨1, by omega⟩ := Fin.ext hx1
            have hy' : y = ⟨2, by omega⟩ := Fin.ext hy2
            have hp : π ⟨1, by omega⟩ < π ⟨2, by omega⟩ := h12
            rwa [← hx', ← hy'] at hp
        · have hy_tok : 3 ≤ tok (spec ⟨y.val, hy5⟩) ∧ (tok (spec ⟨y.val, hy5⟩) - 3) / 2 = if y.val = 3 then d₁ - 1 else d₂ - 1 := by
            rcases (by omega : y.val = 3 ∨ y.val = 4) with hy3' | hy4'
            · rw [show (⟨y.val, hy5⟩ : Fin 5) = 3 from Fin.ext hy3', htok_3, ite_eq_left hy3']
              dsimp [r₁, d₁]; split_ifs <;> omega
            · rw [show (⟨y.val, hy5⟩ : Fin 5) = 4 from Fin.ext hy4', htok_4, ite_eq_right (show y.val ≠ 3 by omega)]
              dsimp [r₂, d₂]; split_ifs <;> omega
          by_cases hx3 : x.val < 3
          · have hx_tok : tok (spec ⟨x.val, hx5⟩) < 3 := by
              rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h
              · rw [show (⟨x.val, hx5⟩ : Fin 5) = 0 from Fin.ext h, htok_0]; omega
              · rw [show (⟨x.val, hx5⟩ : Fin 5) = 1 from Fin.ext h, htok_1]; omega
              · rw [show (⟨x.val, hx5⟩ : Fin 5) = 2 from Fin.ext h, htok_2]; omega
            rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
          · have hx3' : x.val = 3 := by omega
            have hy4' : y.val = 4 := by omega
            rw [show (⟨x.val, hx5⟩ : Fin 5) = 3 from Fin.ext hx3', htok_3] at hsb
            rw [ite_eq_right (show y.val ≠ 3 by omega)] at hy_tok
            rcases hsb with ⟨_, h2⟩ | ⟨_, _, h3⟩
            · omega
            · dsimp [r₁, d₁] at h3; split_ifs at h3 <;> omega
      · rcases htok_ge5_blk y (by omega) with ⟨hy3', hne1, hne2⟩
        rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4) with h | h | h | h | h
        · rw [show x = ⟨0, by omega⟩ from Fin.ext h, hσ0, htok_0] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [show x = ⟨1, by omega⟩ from Fin.ext h, hσ1, htok_1] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [show x = ⟨2, by omega⟩ from Fin.ext h, hσ2, htok_2] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [show x = ⟨3, by omega⟩ from Fin.ext h, hσ3, htok_3] at hsb
          dsimp [r₁, d₁] at hsb hne1; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [show x = ⟨4, by omega⟩ from Fin.ext h, hσ4, htok_4] at hsb
          dsimp [r₂, d₂] at hsb hne2; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
      · rcases htok_ge5_blk x (by omega) with ⟨hx3', hne1, hne2⟩
        rcases (by omega : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4) with h | h | h | h | h
        · rw [show y = ⟨0, by omega⟩ from Fin.ext h, hσ0, htok_0] at hsb; rcases hsb with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
        · rw [show y = ⟨1, by omega⟩ from Fin.ext h, hσ1, htok_1] at hsb; rcases hsb with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
        · rw [show y = ⟨2, by omega⟩ from Fin.ext h, hσ2, htok_2] at hsb; rcases hsb with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
        · rw [show y = ⟨3, by omega⟩ from Fin.ext h, hσ3, htok_3] at hsb
          dsimp [r₁, d₁] at hsb hne1; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [show y = ⟨4, by omega⟩ from Fin.ext h, hσ4, htok_4] at hsb
          dsimp [r₂, d₂] at hsb hne2; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
      · rcases htok_ge5 x (by omega) with ⟨htokx, _, _⟩
        rcases htok_ge5 y (by omega) with ⟨htoky, _, _⟩
        rw [htokx, htoky] at hsb
        rcases hsb with ⟨h1, _⟩ | ⟨_, _, hdiv⟩
        · omega
        · have hsame_t : (x.val - 5) / 2 = (y.val - 5) / 2 := by dsimp only at hdiv; split_ifs at hdiv <;> omega
          have hσ_lt : x.val < y.val := by
            have hx' := hσ_rem ⟨x.val - 5, by have := x.isLt; omega⟩
            have hy' := hσ_rem ⟨y.val - 5, by have := y.isLt; omega⟩
            rw [show (⟨5 + (x.val - 5), by omega⟩ : Fin (2 * k + 1)) = x from Fin.ext (by dsimp; omega)] at hx'
            rw [show (⟨5 + (y.val - 5), by omega⟩ : Fin (2 * k + 1)) = y from Fin.ext (by dsimp; omega)] at hy'
            rw [hx', hy'] at hxy; dsimp only [g] at hxy; split_ifs at hxy <;> simp only [Fin.lt_def] at hxy <;> omega
          let t : Fin (k - 2) := ⟨(x.val - 5) / 2, by have := x.isLt; omega⟩
          have hx_eq : x = ⟨5 + 2 * t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hy_eq : y = ⟨5 + 2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hp := hpair t; rwa [← hx_eq, ← hy_eq] at hp
    · intro x hsb
      by_cases hx5 : x.val < 5
      · rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4) with h | h | h | h | h
        · rw [show x = ⟨0, by omega⟩ from Fin.ext h, hσ0, htok_0] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [show x = ⟨1, by omega⟩ from Fin.ext h, hσ1, htok_1] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [show x = ⟨2, by omega⟩ from Fin.ext h, hσ2, htok_2] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [show x = ⟨3, by omega⟩ from Fin.ext h, hσ3, htok_3]
          dsimp [r₁] at hm1 ⊢; split_ifs at hm1 ⊢ <;> first | exact hm1 | omega
        · rw [show x = ⟨4, by omega⟩ from Fin.ext h, hσ4, htok_4] at hsb
          dsimp [r₂, d₁, d₂] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
      · rcases htok_ge5_blk x (by omega) with ⟨hx3', hne1, _⟩
        dsimp [d₁] at hne1; rcases hsb with ⟨_, h2⟩ | ⟨_, _, hdiv⟩ <;> omega
    · intro x hsb
      by_cases hx5 : x.val < 5
      · rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4) with h | h | h | h | h
        · rw [show x = ⟨0, by omega⟩ from Fin.ext h, hσ0, htok_0] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [show x = ⟨1, by omega⟩ from Fin.ext h, hσ1, htok_1] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [show x = ⟨2, by omega⟩ from Fin.ext h, hσ2, htok_2] at hsb; rcases hsb with ⟨_, h2⟩ | ⟨h1, _, _⟩ <;> omega
        · rw [show x = ⟨3, by omega⟩ from Fin.ext h, hσ3, htok_3] at hsb
          dsimp [r₁, d₁, d₂] at hsb; split_ifs at hsb <;> (rcases hsb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        · rw [show x = ⟨4, by omega⟩ from Fin.ext h, hσ4, htok_4]
          dsimp [r₂] at hm2 ⊢; split_ifs at hm2 ⊢ <;> first | exact hm2 | omega
      · rcases htok_ge5_blk x (by omega) with ⟨hx3', _, hne2⟩
        dsimp [d₂] at hne2; rcases hsb with ⟨_, h2⟩ | ⟨_, _, hdiv⟩ <;> omega

/-- **Table 2 Theorem (`tab:triple-cols`)**: for ALL `1 <= k`, `m >= 0`, and EVERY core omitted pair
`u < v < 2k + 3`, `revSymAlt n k (K_elem (stdBasis (coreAltIdx k m u v huv)))` equals
`m! * (k - 1)! * (t2H k u v • H_tr + t2U k u v • U_tr + t2V k u v • V_tr)`! -/
theorem revSymAlt_K_triple_core_col {k m : ℕ} (hk : 1 ≤ k) (u v : Fin (2 * k + 3)) (huv : u < v) :
    let n := 3 + 2 * k + m
    let r := 2 * k + 1
    let L := sortedParts (tripleFamilyPartition k m)
    let hsum := sortedParts_sum (tripleFamilyPartition k m)
    revSymAlt n k (evalRep (rhoAlt n r) (K_elem ℝ L hsum) (stdBasis (coreAltIdx k m u v huv))) =
      ((m.factorial * (k - 1).factorial : ℕ) : ℝ) •
        (t2H k u.val v.val • H_tr n k + t2U k u.val v.val • U_tr n k + t2V k u.val v.val • V_tr n k) := by
  intro n r L hsum
  rw [evalRep_K_triple_core_decomp hk u v huv, map_smul]
  change (m.factorial : ℝ) • revSymAlt n k (∑ ab ∈ ordPairs (2 * k + 2),
    (corePermSum k u v huv ab.1.val ab.2.val +
      if tripleSameBlockNat u.val v.val then 0 else corePermSum k u v huv ab.2.val ab.1.val) •
    M2Vec n (2 * k + 1) ab.1 ab.2) = _
  rw [revSymAlt_ordPairs_sum (C := fun a b => corePermSum k u v huv a b +
    if tripleSameBlockNat u.val v.val then 0 else corePermSum k u v huv b a)]
  have hRHS_eq : ((m.factorial * (k - 1).factorial : ℕ) : ℝ) •
        (t2H k u.val v.val • H_tr n k + t2U k u.val v.val • U_tr n k + t2V k u.val v.val • V_tr n k) =
      (m.factorial : ℝ) • ∑ ab ∈ ordPairs (2 * k + 2),
        (((k - 1).factorial : ℝ) * (t2H k u.val v.val + t2U k u.val v.val * U_tr_coeff k ab.1.val ab.2.val +
          t2V k u.val v.val * V_tr_coeff k ab.1.val ab.2.val)) • M2Vec n (2 * k + 1) ab.1 ab.2 := by
    unfold H_tr U_tr V_tr
    simp only [Nat.cast_mul, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
    refine Finset.sum_congr rfl fun ab _ => by congr 1; ring
  rw [hRHS_eq]; congr 1
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
  congr 1
  have hab_le : a.val ≤ b.val := (Finset.mem_filter.mp hab).2
  have hb_le : b.val ≤ 2 * k + 1 := by omega
  have huv_lt : u.val < v.val := huv
  have hkf : (k.factorial : ℝ) = ((k - 1).factorial : ℝ) * (k : ℝ) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hsub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk]; simp
    conv_lhs => rw [hk_eq, Nat.factorial_succ]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub]; ring
  have htab := table2_rev_avg k a.val b.val hab_le hb_le
  dsimp only at htab
  by_cases hv3 : v.val < 3
  · have hsb_uv : tripleSameBlockNat u.val v.val := Or.inl ⟨by omega, hv3⟩
    rw [ite_eq_left hsb_uv, ite_eq_left hsb_uv, add_zero, add_zero,
        corePermSum_case1 hk u v huv hv3 a.val b.val hab_le hb_le,
        corePermSum_case1 hk u v huv hv3 (2 * k + 1 - b.val) (2 * k + 1 - a.val) (by omega) (by omega), hkf]
    have hcases : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 2) := by omega
    rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have ht : t2H k u.val v.val = (k : ℝ) / 2 ∧ t2U k u.val v.val = 0 ∧ t2V k u.val v.val = -(k : ℝ) / 2 := by
        unfold t2H t2U t2V; simp [hu, hv]
      rw [ht.1, ht.2.1, ht.2.2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      linear_combination ((k - 1).factorial : ℝ) * (k : ℝ) / 2 * htab.2.2.1
    · have ht : t2H k u.val v.val = 0 ∧ t2U k u.val v.val = 0 ∧ t2V k u.val v.val = (k : ℝ) := by
        unfold t2H t2U t2V; simp [hu, hv]
      rw [ht.1, ht.2.1, ht.2.2, ite_eq_right (by omega), ite_eq_left ⟨hu, hv⟩, ite_eq_right (by omega), ite_eq_left ⟨hu, hv⟩]
      linear_combination ((k - 1).factorial : ℝ) * (k : ℝ) / 2 * htab.2.1
    · have ht : t2H k u.val v.val = (k : ℝ) / 2 ∧ t2U k u.val v.val = 0 ∧ t2V k u.val v.val = -(k : ℝ) / 2 := by
        unfold t2H t2U t2V; simp [hu, hv]
      rw [ht.1, ht.2.1, ht.2.2, ite_eq_left ⟨hu, hv⟩, ite_eq_left ⟨hu, hv⟩]
      linear_combination ((k - 1).factorial : ℝ) * (k : ℝ) / 2 * htab.1
  · by_cases hu3 : u.val < 3
    · have hnsb : ¬ tripleSameBlockNat u.val v.val := by unfold tripleSameBlockNat; omega
      have hv_ge3 : 3 ≤ v.val := by omega
      rw [ite_eq_right hnsb, ite_eq_right hnsb,
          corePermSum_case3 hk u v huv hu3 hv_ge3 a.val b.val,
          corePermSum_case3 hk u v huv hu3 hv_ge3 b.val a.val,
          corePermSum_case3 hk u v huv hu3 hv_ge3 (2 * k + 1 - b.val) (2 * k + 1 - a.val),
          corePermSum_case3 hk u v huv hu3 hv_ge3 (2 * k + 1 - a.val) (2 * k + 1 - b.val)]
      have hev1 := eval_mixedOne (r := 2 * k + 1) (gt := a.val) (gd := b.val) 0 0 (by omega) hb_le
      have hev2 := eval_mixedOne (r := 2 * k + 1) (gt := b.val) (gd := a.val) 0 0 hb_le (by omega)
      have hev3 := eval_mixedOne (r := 2 * k + 1) (gt := 2 * k + 1 - b.val) (gd := 2 * k + 1 - a.val) 0 0 (by omega) (by omega)
      have hev4 := eval_mixedOne (r := 2 * k + 1) (gt := 2 * k + 1 - a.val) (gd := 2 * k + 1 - b.val) 0 0 (by omega) (by omega)
      have hrt : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
      have hrd : (v.val - 3) % 2 = 0 ∨ (v.val - 3) % 2 = 1 := by omega
      rcases hrt with hu0 | hu1 | hu2 <;> rcases hrd with hrd0 | hrd1
      · have hv_odd : v.val % 2 = 1 := by omega
        have ht : t2H k u.val v.val = 0 ∧ t2U k u.val v.val = 1 / 2 ∧ t2V k u.val v.val = 0 := by
          unfold t2H t2U t2V; simp [hu0, hv_odd, hv_ge3, show v.val ≠ 1 by omega, show v.val ≠ 2 by omega]
        rw [ht.1, ht.2.1, ht.2.2, hu0, hrd0, hev1.1 hab_le, hev2.2.1 hab_le, hev3.1 (by omega), hev4.2.1 (by omega)]
        linear_combination ((k - 1).factorial : ℝ) / 2 * htab.2.2.2.2.1
      · have hv_ev : v.val % 2 = 0 := by omega
        have ht : t2H k u.val v.val = (k : ℝ) ∧ t2U k u.val v.val = -(1 / 2 : ℝ) ∧ t2V k u.val v.val = 0 := by
          unfold t2H t2U t2V; simp [hu0, hv_ev, hv_ge3, show v.val ≠ 1 by omega, show v.val ≠ 2 by omega]
        rw [ht.1, ht.2.1, ht.2.2, hu0, hrd1,
            hev1.2.2.2.2.1 hab_le, hev2.2.2.2.2.2.1 hab_le, hev3.2.2.2.2.1 (by omega), hev4.2.2.2.2.2.1 (by omega)]
        linear_combination ((k - 1).factorial : ℝ) / 2 * htab.2.2.2.2.2.2.1
      · have hnv2 : v.val ≠ 2 := by omega
        have ht : t2H k u.val v.val = 0 ∧ t2U k u.val v.val = 0 ∧ t2V k u.val v.val = 0 := by
          unfold t2H t2U t2V; simp [hu1, hnv2]
        rw [ht.1, ht.2.1, ht.2.2, hu1, hrd0,
            hev1.2.2.2.2.2.2.2.2.1 hab_le, hev2.2.2.2.2.2.2.2.2.2.1 hab_le,
            hev3.2.2.2.2.2.2.2.2.1 (by omega), hev4.2.2.2.2.2.2.2.2.2.1 (by omega)]; ring
      · have hnv2 : v.val ≠ 2 := by omega
        have ht : t2H k u.val v.val = 0 ∧ t2U k u.val v.val = 0 ∧ t2V k u.val v.val = 0 := by
          unfold t2H t2U t2V; simp [hu1, hnv2]
        rw [ht.1, ht.2.1, ht.2.2, hu1, hrd1,
            hev1.2.2.2.2.2.2.2.2.2.2.1 hab_le, hev2.2.2.2.2.2.2.2.2.2.2.2 hab_le,
            hev3.2.2.2.2.2.2.2.2.2.2.1 (by omega), hev4.2.2.2.2.2.2.2.2.2.2.2 (by omega)]; ring
      · have hv_odd : v.val % 2 = 1 := by omega
        have ht : t2H k u.val v.val = (k : ℝ) ∧ t2U k u.val v.val = -(1 / 2 : ℝ) ∧ t2V k u.val v.val = 0 := by
          unfold t2H t2U t2V; simp [hu2, hv_odd, hv_ge3]
        rw [ht.1, ht.2.1, ht.2.2, hu2, hrd0,
            hev1.2.2.2.2.2.2.1 hab_le, hev2.2.2.2.2.2.2.2.1 hab_le,
            hev3.2.2.2.2.2.2.1 (by omega), hev4.2.2.2.2.2.2.2.1 (by omega)]
        linear_combination ((k - 1).factorial : ℝ) / 2 * htab.2.2.2.2.2.2.2
      · have hv_ev : v.val % 2 = 0 := by omega
        have ht : t2H k u.val v.val = 0 ∧ t2U k u.val v.val = 1 / 2 ∧ t2V k u.val v.val = 0 := by
          unfold t2H t2U t2V; simp [hu2, hv_ev, hv_ge3]
        rw [ht.1, ht.2.1, ht.2.2, hu2, hrd1,
            hev1.2.2.1 hab_le, hev2.2.2.2.1 hab_le, hev3.2.2.1 (by omega), hev4.2.2.2.1 (by omega)]
        linear_combination ((k - 1).factorial : ℝ) / 2 * htab.2.2.2.2.2.1
    · have hu_ge3 : 3 ≤ u.val := by omega
      by_cases hsame : (u.val - 3) / 2 = (v.val - 3) / 2
      · have hsb_uv : tripleSameBlockNat u.val v.val := Or.inr ⟨hu_ge3, by omega, hsame⟩
        rw [ite_eq_left hsb_uv, ite_eq_left hsb_uv, add_zero, add_zero,
            corePermSum_case2 hk u v huv hu_ge3 hsame a.val b.val,
            corePermSum_case2 hk u v huv hu_ge3 hsame (2 * k + 1 - b.val) (2 * k + 1 - a.val)]
        have ht : t2H k u.val v.val = (k : ℝ) ∧ t2U k u.val v.val = 0 ∧ t2V k u.val v.val = 0 := by
          unfold t2H t2U t2V; simp [hu_ge3, hsame, show u.val ≠ 0 by omega, show u.val ≠ 1 by omega, show u.val ≠ 2 by omega]
        rw [ht.1, ht.2.1, ht.2.2]; ring
      · have hnsb : ¬ tripleSameBlockNat u.val v.val := by unfold tripleSameBlockNat; omega
        rw [ite_eq_right hnsb, ite_eq_right hnsb,
            corePermSum_case4 hk u v huv hu_ge3 hsame a.val b.val,
            corePermSum_case4 hk u v huv hu_ge3 hsame b.val a.val,
            corePermSum_case4 hk u v huv hu_ge3 hsame (2 * k + 1 - b.val) (2 * k + 1 - a.val),
            corePermSum_case4 hk u v huv hu_ge3 hsame (2 * k + 1 - a.val) (2 * k + 1 - b.val)]
        have h0a := sum_distinct_doubles_zero (r := 2 * k + 1) (a := a.val) (b := b.val)
          ((u.val - 3) % 2) ((v.val - 3) % 2) (by omega) hb_le
        have h0b := sum_distinct_doubles_zero (r := 2 * k + 1) (a := 2 * k + 1 - b.val) (b := 2 * k + 1 - a.val)
          ((u.val - 3) % 2) ((v.val - 3) % 2) (by omega) (by omega)
        dsimp only at h0a h0b
        rw [← mul_add, h0a, mul_zero, ← mul_add, h0b, mul_zero]
        have ht : t2H k u.val v.val = 0 ∧ t2U k u.val v.val = 0 ∧ t2V k u.val v.val = 0 := by
          unfold t2H t2U t2V; simp [hsame, show u.val ≠ 0 by omega, show u.val ≠ 1 by omega, show u.val ≠ 2 by omega]
        rw [ht.1, ht.2.1, ht.2.2]; ring

end CoreColumns

/-! ## Section 3: Decks with Singletons (`m >= 1`), `eq:T3`, `eq:T5`, `eq:T6` -/

section TripleMPos

/-- Exact `2 x 2` weight matrix `W` from `paper.tex` `eq:T3` for `k >= 1, m >= 1`. -/
def W_triple_mat (k m : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(k : ℚ) * (m + 3) / m, 3 * (k : ℚ) ^ 2 / m;
     3 * (k : ℚ) ^ 2 / m, 3 * (k : ℚ) ^ 2 * (m + 2 * k) / (2 * m)]

/-- Helper: sum over core `(2k + 1)`-subsets equals sum over strict pairs `u < v` in `Fin (2k + 3)`. -/
lemma sum_core_altIdx {k m : ℕ} (F : AltIdx (3 + 2 * k + m) (2 * k + 1) → ℝ) :
    (∑ A ∈ (Finset.univ : Finset (AltIdx (3 + 2 * k + m) (2 * k + 1))).filter
      (fun A => ∀ x ∈ A.1, x.val < 2 * k + 3), F A) =
    ∑ u : Fin (2 * k + 3), ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * k + 3) => u < v),
      if huv : u < v then F (coreAltIdx k m u v huv) else 0 := by
  let S_pair := (Finset.univ : Finset (Fin (2 * k + 3) × Fin (2 * k + 3))).filter (fun p => p.1 < p.2)
  have hS_eq : (∑ u : Fin (2 * k + 3), ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * k + 3) => u < v),
      if huv : u < v then F (coreAltIdx k m u v huv) else 0) =
      ∑ p ∈ S_pair, if huv : p.1 < p.2 then F (coreAltIdx k m p.1 p.2 huv) else 0 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hx
      have hv := (Finset.mem_sigma.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · intro ⟨u, v⟩ hp
      exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [hS_eq]
  symm
  refine Finset.sum_bij
    (fun p hp => coreAltIdx k m p.1 p.2 (Finset.mem_filter.mp hp).2) ?_ ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    dsimp only [coreAltIdx] at hx
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).2
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    have hlt1 : u₁ < v₁ := (Finset.mem_filter.mp h₁).2
    have hlt2 : u₂ < v₂ := (Finset.mem_filter.mp h₂).2
    have hset : (coreAltIdx k m u₁ v₁ hlt1).1 = (coreAltIdx k m u₂ v₂ hlt2).1 := congrArg Subtype.val hEq
    have hmem : ∀ z : Fin (2 * k + 3), (⟨z.val, by omega⟩ : Fin (3 + 2 * k + m)) ∉ (coreAltIdx k m u₁ v₁ hlt1).1 ↔
        z = u₁ ∨ z = v₁ := fun z => by
      dsimp only [coreAltIdx]; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        Fin.ext_iff]; constructor
      · intro h; by_cases h1 : z.val = v₁.val; · exact Or.inr h1
        by_cases h2 : z.val = u₁.val; · exact Or.inl h2
        exact absurd z.isLt (h (fun e => h1 (congrArg (Fin.val (n := 3 + 2 * k + m)) e))
          (fun e => h2 (congrArg (Fin.val (n := 3 + 2 * k + m)) e)))
      · rintro (h | h) hv hu _
        · exact hu (Fin.ext h)
        · exact hv (Fin.ext h)
    have hmem2 : ∀ z : Fin (2 * k + 3), (⟨z.val, by omega⟩ : Fin (3 + 2 * k + m)) ∉ (coreAltIdx k m u₂ v₂ hlt2).1 ↔
        z = u₂ ∨ z = v₂ := fun z => by
      dsimp only [coreAltIdx]; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        Fin.ext_iff]; constructor
      · intro h; by_cases h1 : z.val = v₂.val; · exact Or.inr h1
        by_cases h2 : z.val = u₂.val; · exact Or.inl h2
        exact absurd z.isLt (h (fun e => h1 (congrArg (Fin.val (n := 3 + 2 * k + m)) e))
          (fun e => h2 (congrArg (Fin.val (n := 3 + 2 * k + m)) e)))
      · rintro (h | h) hv hu _
        · exact hu (Fin.ext h)
        · exact hv (Fin.ext h)
    have hu1 : u₁ = u₂ ∨ u₁ = v₂ := (hmem2 u₁).mp (hset ▸ (hmem u₁).mpr (Or.inl rfl))
    have hv1 : v₁ = u₂ ∨ v₁ = v₂ := (hmem2 v₁).mp (hset ▸ (hmem v₁).mpr (Or.inr rfl))
    have hu2 : u₂ = u₁ ∨ u₂ = v₁ := (hmem u₂).mp (hset.symm ▸ (hmem2 u₂).mpr (Or.inl rfl))
    have hlt1' : u₁.val < v₁.val := hlt1; have hlt2' : u₂.val < v₂.val := hlt2
    rcases hu1 with rfl | rfl <;> rcases hv1 with h | h
    · exact absurd h (ne_of_gt hlt1)
    · exact Prod.ext rfl h
    · exact absurd (lt_trans hlt2 (h ▸ hlt1)) (lt_irrefl _)
    · exact absurd h (ne_of_gt hlt1)
  · intro A hA
    rcases exists_coreAltIdx_of_core k m A (Finset.mem_filter.mp hA).2 with ⟨u, v, huv, rfl⟩
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
  · intro ⟨u, v⟩ hp; rw [dite_eq_left (Finset.mem_filter.mp hp).2]

/-- Core `2k`-subset omitting `u < v < w` in `Fin (2k + 3)`. -/
def coreTripleCompl (k m : ℕ) (u v w : Fin (2 * k + 3)) (huv : u < v) (hvw : v < w) :
    AltIdx (3 + 2 * k + m) (2 * k) :=
  let Core : Finset (Fin (3 + 2 * k + m)) := Finset.univ.filter (fun x => x.val < 2 * k + 3)
  let u' : Fin (3 + 2 * k + m) := ⟨u.val, by omega⟩
  let v' : Fin (3 + 2 * k + m) := ⟨v.val, by omega⟩
  let w' : Fin (3 + 2 * k + m) := ⟨w.val, by omega⟩
  ⟨((Core.erase u').erase v').erase w', by
    have hCore : Core.card = 2 * k + 3 := by
      have hbij : Core.card = (Finset.range (2 * k + 3)).card :=
        Finset.card_bij (fun x _ => x.val)
          (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hu : u' ∈ Core := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩
    have hv : v' ∈ Core.erase u' := Finset.mem_erase.mpr
      ⟨fun h => ne_of_lt huv (Fin.ext (congrArg Fin.val h).symm), Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩⟩
    have hw : w' ∈ (Core.erase u').erase v' := Finset.mem_erase.mpr
      ⟨fun h => ne_of_lt hvw (Fin.ext (congrArg Fin.val h).symm),
       Finset.mem_erase.mpr ⟨fun h => ne_of_lt (lt_trans huv hvw) (Fin.ext (congrArg Fin.val h).symm),
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.isLt⟩⟩⟩
    rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hCore]; omega⟩

/-- Sum over core `2k`-subsets equals sum over strict triples `u < v < w` in `Fin (2k + 3)`. -/
lemma sum_core_triple_altIdx {k m : ℕ} (F : AltIdx (3 + 2 * k + m) (2 * k) → ℝ) :
    (∑ D ∈ (Finset.univ : Finset (AltIdx (3 + 2 * k + m) (2 * k))).filter
      (fun D => ∀ x ∈ D.1, x.val < 2 * k + 3), F D) =
    ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 3) × Fin (2 * k + 3) × Fin (2 * k + 3))).filter
      (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2),
      if h : p.1 < p.2.1 ∧ p.2.1 < p.2.2 then F (coreTripleCompl k m p.1 p.2.1 p.2.2 h.1 h.2) else 0 := by
  symm
  refine Finset.sum_bij
    (fun p hp => coreTripleCompl k m p.1 p.2.1 p.2.2 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2)
    ?_ ?_ ?_ ?_
  · intro ⟨u, v, w⟩ hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    dsimp only [coreTripleCompl] at hx
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))).2
  · intro ⟨u₁, v₁, w₁⟩ h₁ ⟨u₂, v₂, w₂⟩ h₂ hEq
    rcases (Finset.mem_filter.mp h₁).2 with ⟨huv1, hvw1⟩
    rcases (Finset.mem_filter.mp h₂).2 with ⟨huv2, hvw2⟩
    have hset : (coreTripleCompl k m u₁ v₁ w₁ huv1 hvw1).1 = (coreTripleCompl k m u₂ v₂ w₂ huv2 hvw2).1 :=
      congrArg Subtype.val hEq
    have hmem : ∀ (u v w : Fin (2 * k + 3)) (h1 : u < v) (h2 : v < w) (z : Fin (2 * k + 3)),
        (⟨z.val, by omega⟩ : Fin (3 + 2 * k + m)) ∉ (coreTripleCompl k m u v w h1 h2).1 ↔ z = u ∨ z = v ∨ z = w := by
      intro u v w h1 h2 z
      dsimp only [coreTripleCompl]; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        Fin.ext_iff]; constructor
      · intro h; by_cases hz3 : z.val = w.val; · exact Or.inr (Or.inr hz3)
        by_cases hz2 : z.val = v.val; · exact Or.inr (Or.inl hz2)
        by_cases hz1 : z.val = u.val; · exact Or.inl hz1
        exact absurd z.isLt (h (fun e => hz3 (congrArg (Fin.val (n := 3 + 2 * k + m)) e))
          (fun e => hz2 (congrArg (Fin.val (n := 3 + 2 * k + m)) e))
          (fun e => hz1 (congrArg (Fin.val (n := 3 + 2 * k + m)) e)))
      · rintro (h | h | h) hw hv hu _
        · exact hu (Fin.ext h)
        · exact hv (Fin.ext h)
        · exact hw (Fin.ext h)
    have hs1 : ({u₁, v₁, w₁} : Finset (Fin (2 * k + 3))) = {u₂, v₂, w₂} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [← hmem u₁ v₁ w₁ huv1 hvw1 z, ← hmem u₂ v₂ w₂ huv2 hvw2 z, hset]
    have hc1 : ({u₁, v₁, w₁} : Finset (Fin (2 * k + 3))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt huv1, ne_of_lt (lt_trans huv1 hvw1)]),
          Finset.card_pair (ne_of_lt hvw1)]
    have hc2 : ({u₂, v₂, w₂} : Finset (Fin (2 * k + 3))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt huv2, ne_of_lt (lt_trans huv2 hvw2)]),
          Finset.card_pair (ne_of_lt hvw2)]
    let f1 : Fin 3 → Fin (2 * k + 3) := ![u₁, v₁, w₁]
    let f2 : Fin 3 → Fin (2 * k + 3) := ![u₂, v₂, w₂]
    have hf1 : StrictMono f1 := fun a b hab => by fin_cases a <;> fin_cases b <;> simp [f1, huv1, hvw1, lt_trans huv1 hvw1] at hab ⊢
    have hf2 : StrictMono f2 := fun a b hab => by fin_cases a <;> fin_cases b <;> simp [f2, huv2, hvw2, lt_trans huv2 hvw2] at hab ⊢
    have hord1 : ∀ j, ({u₁, v₁, w₁} : Finset (Fin (2 * k + 3))).orderEmbOfFin hc1 j = f1 j := by
      let g : Fin 3 → ({u₁, v₁, w₁} : Finset (Fin (2 * k + 3))) := fun j => ⟨f1 j, by fin_cases j <;> simp [f1]⟩
      have hiso : ({u₁, v₁, w₁} : Finset (Fin (2 * k + 3))).orderIsoOfFin hc1 =
          ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
            ⟨fun a b h => hf1.injective (congrArg Subtype.val h), by rw [Fintype.card_fin, Fintype.card_coe, hc1]⟩),
           fun {a b} => hf1.le_iff_le⟩ := Subsingleton.elim _ _
      intro j; exact congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp hiso) j)
    have hord2 : ∀ j, ({u₂, v₂, w₂} : Finset (Fin (2 * k + 3))).orderEmbOfFin hc2 j = f2 j := by
      let g : Fin 3 → ({u₂, v₂, w₂} : Finset (Fin (2 * k + 3))) := fun j => ⟨f2 j, by fin_cases j <;> simp [f2]⟩
      have hiso : ({u₂, v₂, w₂} : Finset (Fin (2 * k + 3))).orderIsoOfFin hc2 =
          ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
            ⟨fun a b h => hf2.injective (congrArg Subtype.val h), by rw [Fintype.card_fin, Fintype.card_coe, hc2]⟩),
           fun {a b} => hf2.le_iff_le⟩ := Subsingleton.elim _ _
      intro j; exact congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp hiso) j)
    have hEq_emb : ∀ j, f1 j = f2 j := fun j => by
      rw [← hord1 j, ← hord2 j]
      have hcongr : ∀ (s₁ s₂ : Finset (Fin (2 * k + 3))) (h₁ : s₁.card = 3) (h₂ : s₂.card = 3),
          s₁ = s₂ → s₁.orderEmbOfFin h₁ j = s₂.orderEmbOfFin h₂ j := by rintro s _ h₁ h₂ rfl; rfl
      exact hcongr _ _ hc1 hc2 hs1
    exact Prod.ext (hEq_emb 0) (Prod.ext (hEq_emb 1) (hEq_emb 2))
  · intro D hD
    have hDc := (Finset.mem_filter.mp hD).2
    let Core : Finset (Fin (3 + 2 * k + m)) := Finset.univ.filter (fun x => x.val < 2 * k + 3)
    have hsub : D.1 ⊆ Core := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDc x hx⟩
    have hCore : Core.card = 2 * k + 3 := by
      have hbij : Core.card = (Finset.range (2 * k + 3)).card :=
        Finset.card_bij (fun x _ => x.val)
          (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hdiff : (Core \ D.1).card = 3 := by rw [Finset.card_sdiff_of_subset hsub, hCore, D.2]; omega
    let eD := (Core \ D.1).orderEmbOfFin hdiff
    have h01 : eD 0 < eD 1 := eD.strictMono (by decide)
    have h12 : eD 1 < eD 2 := eD.strictMono (by decide)
    have h0c : (eD 0).val < 2 * k + 3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ hdiff 0)).1).2
    have h1c : (eD 1).val < 2 * k + 3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ hdiff 1)).1).2
    have h2c : (eD 2).val < 2 * k + 3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ hdiff 2)).1).2
    refine ⟨(⟨(eD 0).val, h0c⟩, ⟨(eD 1).val, h1c⟩, ⟨(eD 2).val, h2c⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, h12⟩, Subtype.ext ?_⟩
    have htr : Core \ D.1 = {eD 0, eD 1, eD 2} := by
      ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy; have hrng : y ∈ Set.range eD := by rw [Finset.range_orderEmbOfFin]; exact hy
        rcases hrng with ⟨j, rfl⟩; fin_cases j <;> simp
      · rintro (rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem _ hdiff _
    ext x; dsimp only [coreTripleCompl]; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hn2, hn1, hn0, hxc⟩
      by_contra hxD
      have hxin : x ∈ Core \ D.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩, hxD⟩
      rw [htr, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxin
      rcases hxin with h | h | h
      · exact hn0 (Fin.ext (by rw [h]))
      · exact hn1 (Fin.ext (by rw [h]))
      · exact hn2 (Fin.ext (by rw [h]))
    · intro hxD
      have hxnot : x ∉ Core \ D.1 := fun h => (Finset.mem_sdiff.mp h).2 hxD
      rw [htr] at hxnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      exact ⟨fun h => hxnot.2.2 (Fin.ext (congrArg Fin.val h)),
             fun h => hxnot.2.1 (Fin.ext (congrArg Fin.val h)),
             fun h => hxnot.1 (Fin.ext (congrArg Fin.val h)), hDc x hxD⟩
  · intro ⟨u, v, w⟩ hp; rw [dite_eq_left (Finset.mem_filter.mp hp).2]

/-- Exact `insertSign` values for inserting `u, v, w` into `coreTripleCompl k m u v w huv hvw`! -/
lemma insertSign_coreTripleCompl {k m : ℕ} (u v w : Fin (2 * k + 3)) (huv : u < v) (hvw : v < w) :
    let D := coreTripleCompl k m u v w huv hvw
    let u' : Fin (3 + 2 * k + m) := ⟨u.val, by omega⟩
    let v' : Fin (3 + 2 * k + m) := ⟨v.val, by omega⟩
    let w' : Fin (3 + 2 * k + m) := ⟨w.val, by omega⟩
    insertSign D.1 u' = (-1 : ℝ) ^ u.val ∧
    insertSign D.1 v' = -((-1 : ℝ) ^ v.val) ∧
    insertSign D.1 w' = (-1 : ℝ) ^ w.val ∧
    insertAlt D u' = stdBasis (coreAltIdx k m v w hvw) ∧
    insertAlt D v' = stdBasis (coreAltIdx k m u w (lt_trans huv hvw)) ∧
    insertAlt D w' = stdBasis (coreAltIdx k m u v huv) := by
  intro D u' v' w'
  have huv' : u.val < v.val := huv; have hvw' : v.val < w.val := hvw
  have hmemD : ∀ y : Fin (3 + 2 * k + m), y ∈ D.1 ↔ y.val < 2 * k + 3 ∧ y.val ≠ u.val ∧ y.val ≠ v.val ∧ y.val ≠ w.val := by
    intro y; dsimp only [D, coreTripleCompl]
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
    tauto
  have hcu : (D.1.filter (fun y => y < u')).card = u.val := by
    have hbij : (D.1.filter (fun y => y < u')).card = (Finset.range u.val).card :=
      Finset.card_bij (fun y _ => y.val)
        (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
          Finset.mem_filter.mpr ⟨(hmemD _).mpr ⟨by have := Finset.mem_range.mp ht; dsimp; omega,
            by have := Finset.mem_range.mp ht; dsimp; omega, by have := Finset.mem_range.mp ht; dsimp; omega,
            by have := Finset.mem_range.mp ht; dsimp; omega⟩, Finset.mem_range.mp ht⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hcv : (D.1.filter (fun y => y < v')).card = v.val - 1 := by
    have hbij : (D.1.filter (fun y => y < v')).card = ((Finset.range v.val).erase u.val).card :=
      Finset.card_bij (fun y _ => y.val)
        (fun y hy => Finset.mem_erase.mpr ⟨((hmemD y).mp (Finset.mem_filter.mp hy).1).2.1,
          Finset.mem_range.mpr (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp (Finset.mem_erase.mp ht).2; omega⟩,
          Finset.mem_filter.mpr ⟨(hmemD _).mpr ⟨by have := Finset.mem_range.mp (Finset.mem_erase.mp ht).2; dsimp; omega,
            (Finset.mem_erase.mp ht).1, by have := Finset.mem_range.mp (Finset.mem_erase.mp ht).2; dsimp; omega,
            by have := Finset.mem_range.mp (Finset.mem_erase.mp ht).2; dsimp; omega⟩,
            Finset.mem_range.mp (Finset.mem_erase.mp ht).2⟩, rfl⟩)
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_range.mpr huv'), Finset.card_range]
  have hcw : (D.1.filter (fun y => y < w')).card = w.val - 2 := by
    have hbij : (D.1.filter (fun y => y < w')).card = (((Finset.range w.val).erase u.val).erase v.val).card :=
      Finset.card_bij (fun y _ => y.val)
        (fun y hy => Finset.mem_erase.mpr ⟨((hmemD y).mp (Finset.mem_filter.mp hy).1).2.2.1,
          Finset.mem_erase.mpr ⟨((hmemD y).mp (Finset.mem_filter.mp hy).1).2.1,
            Finset.mem_range.mpr (Finset.mem_filter.mp hy).2⟩⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2; omega⟩,
          Finset.mem_filter.mpr ⟨(hmemD _).mpr ⟨by have := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2; dsimp; omega,
            (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1, (Finset.mem_erase.mp ht).1,
            by have := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2; dsimp; omega⟩,
            Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2⟩, rfl⟩)
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt huv', Finset.mem_range.mpr hvw'⟩),
        Finset.card_erase_of_mem (Finset.mem_range.mpr (lt_trans huv' hvw')), Finset.card_range]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold insertSign; rw [hcu]
  · unfold insertSign; rw [hcv]
    have hv1 : v.val = (v.val - 1) + 1 := by omega
    conv_rhs => rw [hv1, pow_succ]
    ring
  · unfold insertSign; rw [hcw]
    have hw2 : w.val = (w.val - 2) + 2 := by omega
    conv_rhs => rw [hw2, pow_add]; norm_num
  · have hnot : u' ∉ D.1 := fun h => ((hmemD u').mp h).2.1 rfl
    rw [insertAlt_of_notMem D hnot]; congr 1; apply Subtype.ext; ext y
    simp only [Finset.mem_insert, hmemD, coreAltIdx, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Fin.ext_iff, u']; constructor
    · rintro (h | ⟨h1, h2, h3, h4⟩) <;> omega
    · rintro ⟨h1, h2, h3⟩; by_cases hy : y.val = u.val; · exact Or.inl hy
      exact Or.inr ⟨h3, hy, h2, h1⟩
  · have hnot : v' ∉ D.1 := fun h => ((hmemD v').mp h).2.2.1 rfl
    rw [insertAlt_of_notMem D hnot]; congr 1; apply Subtype.ext; ext y
    simp only [Finset.mem_insert, hmemD, coreAltIdx, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Fin.ext_iff, v']; constructor
    · rintro (h | ⟨h1, h2, h3, h4⟩) <;> omega
    · rintro ⟨h1, h2, h3⟩; by_cases hy : y.val = v.val; · exact Or.inl hy
      exact Or.inr ⟨h3, h2, hy, h1⟩
  · have hnot : w' ∉ D.1 := fun h => ((hmemD w').mp h).2.2.2 rfl
    rw [insertAlt_of_notMem D hnot]; congr 1; apply Subtype.ext; ext y
    simp only [Finset.mem_insert, hmemD, coreAltIdx, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Fin.ext_iff, w']; constructor
    · rintro (h | ⟨h1, h2, h3, h4⟩) <;> omega
    · rintro ⟨h1, h2, h3⟩; by_cases hy : y.val = w.val; · exact Or.inl hy
      exact Or.inr ⟨h3, h2, h1, hy⟩

/-- **Exact `eq:T3` Gram-Weight Operator Formula** for all `k >= 1, m >= 1` (`n = 3 + 2k + m`)! -/
theorem triple_mpos_gram_weight {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    let n := 3 + 2 * k + m
    let Q := projRevAlt n (2 * k) ((-1 : ℝ) ^ k)
    let v : Fin 2 → AltVec n (2 * k + 1) := ![projAlt n (2 * k) (U_tr n k), projAlt n (2 * k) (V_tr n k)]
    let c_scale : ℚ := (D_factor (tripleFamilyPartition k m) : ℚ) / (((m.factorial * (k - 1).factorial : ℕ) : ℚ) ^ 2)
    (0 : ℚ) < c_scale ∧
    ∀ u w : AltVec n (2 * k + 1),
      (c_scale : ℝ) * vecDot u (evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k m)) (Q w)) =
        ∑ a : Fin 2, ∑ b : Fin 2, (W_triple_mat k m a b : ℝ) * vecDot (v a) u * vecDot (v b) w := by
  intro n Q v c_scale
  have hscale_pos : (0 : ℚ) < ((m.factorial * (k - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (k - 1))
  have hc_pos : (0 : ℚ) < c_scale := div_pos (by exact_mod_cast D_factor_pos _) (sq_pos_of_pos hscale_pos)
  refine ⟨hc_pos, fun u w => ?_⟩
  let S_sc : ℝ := ((m.factorial * (k - 1).factorial : ℕ) : ℝ)
  have hS_ne : S_sc ≠ 0 := by dsimp only [S_sc]; exact_mod_cast ne_of_gt hscale_pos
  have hS2_ne : S_sc ^ 2 ≠ 0 := pow_ne_zero 2 hS_ne
  -- Apply `vecDot_evalRep_nu_gram` and `singleton_elim_gram`!
  have hsgn_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hsum_cols := vecDot_evalRep_nu_gram (rhoAlt n (2 * k + 1)) (vecDot_rhoAlt)
    (tripleFamilyPartition k m) Q (projRevAlt_symm _) (projRevAlt_idem (by omega) hsgn_sq)
    (projRevAlt_comm_evalRep_nu _ _) u w
  have helim := singleton_elim_gram (n := n) (r := 2 * k) (c := 2 * k + 3)
    (sortedParts (tripleFamilyPartition k m)) (sortedParts_sum (tripleFamilyPartition k m))
    (by omega) (fun x hx => triple_sing_size k m x hx) ((-1 : ℝ) ^ k) u w
  rw [helim] at hsum_cols
  -- Every core column `Q (K (stdBasis (coreAltIdx u' v'))) = S_sc • (t2U u' v' • v 0 + t2V u' v' • v 1)`!
  have hcol : ∀ (a b : Fin (2 * k + 3)) (hab : a < b),
      Q (evalRep (rhoAlt n (2 * k + 1)) (K_elem ℝ (sortedParts (tripleFamilyPartition k m))
        (sortedParts_sum (tripleFamilyPartition k m))) (stdBasis (coreAltIdx k m a b hab))) =
      S_sc • (t2U k a.val b.val • v 0 + t2V k a.val b.val • v 1) := by
    intro a b hab
    change projAlt n (2 * k) (revSymAlt n k (evalRep (rhoAlt n (2 * k + 1)) _ (stdBasis (coreAltIdx k m a b hab)))) = _
    rw [revSymAlt_K_triple_core_col hk a b hab, map_smul, map_add, map_add, map_smul, map_smul, map_smul,
        projAlt_H_tr_zero (by omega), smul_zero, zero_add]; rfl
  -- Compute core sum = `S_sc^2 * (k * u0 w0 + (3k^2/2) * u1 w1)`!
  set u0 := vecDot (v 0) u; set u1 := vecDot (v 1) u
  set w0 := vecDot (v 0) w; set w1 := vecDot (v 1) w
  have hcore_sum :
      (∑ A ∈ (Finset.univ : Finset (AltIdx n (2 * k + 1))).filter (fun A => ∀ x ∈ A.1, x.val < 2 * k + 3),
        vecDot (Q (evalRep (rhoAlt n (2 * k + 1)) (K_elem ℝ (sortedParts (tripleFamilyPartition k m))
          (sortedParts_sum (tripleFamilyPartition k m))) (stdBasis A))) u *
        vecDot (Q (evalRep (rhoAlt n (2 * k + 1)) (K_elem ℝ (sortedParts (tripleFamilyPartition k m))
          (sortedParts_sum (tripleFamilyPartition k m))) (stdBasis A))) w) =
      S_sc ^ 2 * ((k : ℝ) * u0 * w0 + (3 * (k : ℝ) ^ 2 / 2) * u1 * w1) := by
    rw [sum_core_altIdx]
    have hterm : ∀ a : Fin (2 * k + 3), ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => a < b),
        (if hab : a < b then
          vecDot (Q (evalRep (rhoAlt n (2 * k + 1)) (K_elem ℝ (sortedParts (tripleFamilyPartition k m))
            (sortedParts_sum (tripleFamilyPartition k m))) (stdBasis (coreAltIdx k m a b hab)))) u *
          vecDot (Q (evalRep (rhoAlt n (2 * k + 1)) (K_elem ℝ (sortedParts (tripleFamilyPartition k m))
            (sortedParts_sum (tripleFamilyPartition k m))) (stdBasis (coreAltIdx k m a b hab)))) w
        else 0) =
        S_sc ^ 2 * ((t2U k a.val b.val * u0 + t2V k a.val b.val * u1) *
                    (t2U k a.val b.val * w0 + t2V k a.val b.val * w1)) := by
      intro a b hb
      have hab : a < b := (Finset.mem_filter.mp hb).2
      rw [dite_eq_left hab, hcol a b hab, vecDot_smul_left, vecDot_smul_left, vecDot_add_left, vecDot_add_left,
          vecDot_smul_left, vecDot_smul_left, vecDot_smul_left, vecDot_smul_left]
      ring
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hterm a b hb]
    simp_rw [← Finset.mul_sum]
    congr 1
    -- Split `a : Fin (2k + 3)` into `a = 0, 1, 2` and `a >= 3` (all `a >= 3` have `t2U = t2V = 0`)!
    have hsum_a : ∀ a : Fin (2 * k + 3),
        (∑ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => a < b),
          (t2U k a.val b.val * u0 + t2V k a.val b.val * u1) *
          (t2U k a.val b.val * w0 + t2V k a.val b.val * w1)) =
        if a.val = 0 then (k : ℝ) / 2 * u0 * w0 + 5 * (k : ℝ) ^ 2 / 4 * u1 * w1
        else if a.val = 1 then (k : ℝ) ^ 2 / 4 * u1 * w1
        else if a.val = 2 then (k : ℝ) / 2 * u0 * w0
        else 0 := by
      intro a
      have hge3_count : ((Finset.univ : Finset (Fin (2 * k + 3))).filter (fun b => 3 ≤ b.val)).card = 2 * k := by
        have hbij : ((Finset.univ : Finset (Fin (2 * k + 3))).filter (fun b => 3 ≤ b.val)).card = (Finset.Ico 3 (2 * k + 3)).card :=
          Finset.card_bij (fun b _ => b.val)
            (fun b hb => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2, b.isLt⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun t ht => ⟨⟨t, (Finset.mem_Ico.mp ht).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ht).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]; omega
      by_cases h0 : a.val = 0
      · rw [ite_eq_left h0]
        have hsplit : Finset.univ.filter (fun b : Fin (2 * k + 3) => a < b) =
            {⟨1, by omega⟩, ⟨2, by omega⟩} ∪ Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]; omega
        have hdj : Disjoint ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * k + 3)))
            (Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val)) :=
          Finset.disjoint_left.mpr fun b h1 h2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at h1 h2
            have hm1 := Nat.mod_le 1 (2 * k + 3); have hm2 := Nat.mod_le 2 (2 * k + 3)
            rcases h1 with rfl | rfl <;> (dsimp at h2; omega)
        rw [hsplit, Finset.sum_union hdj, Finset.sum_pair (by simp [Fin.ext_iff])]
        have ht1 : t2U k a.val 1 = 0 ∧ t2V k a.val 1 = -(k : ℝ) / 2 := by unfold t2U t2V; rw [h0]; simp
        have ht2 : t2U k a.val 2 = 0 ∧ t2V k a.val 2 = (k : ℝ) := by unfold t2U t2V; rw [h0]; simp
        have hrest : ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val),
            (t2U k a.val b.val * u0 + t2V k a.val b.val * u1) *
            (t2U k a.val b.val * w0 + t2V k a.val b.val * w1) = (1 / 4 : ℝ) * u0 * w0 := by
          intro b hb; have hb3 : 3 ≤ b.val := (Finset.mem_filter.mp hb).2
          unfold t2U t2V; rw [h0]
          by_cases hpar : b.val % 2 = 1
          · simp [hb3, hpar, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega]; ring
          · have hpar0 : b.val % 2 = 0 := by omega
            simp [hb3, hpar0, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega]; ring
        rw [Finset.sum_congr rfl hrest, Finset.sum_const, hge3_count, nsmul_eq_mul, ht1.1, ht1.2, ht2.1, ht2.2]
        push_cast; ring
      · rw [ite_eq_right h0]
        by_cases h1 : a.val = 1
        · rw [ite_eq_left h1]
          rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (2 * k + 3))]
          · unfold t2U t2V; rw [h1]; simp; ring
          · intro b hb hne
            have hb3 : 3 ≤ b.val := by
              have hlt : a.val < b.val := (Finset.mem_filter.mp hb).2
              have hne' : b.val ≠ 2 := fun h => hne (Fin.ext h)
              omega
            unfold t2U t2V; rw [h1]; simp [show b.val ≠ 2 by omega]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.lt_def, h1]; omega⟩) h
        · rw [ite_eq_right h1]
          by_cases h2 : a.val = 2
          · rw [ite_eq_left h2]
            have hEq : Finset.univ.filter (fun b : Fin (2 * k + 3) => a < b) =
                Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val) := by
              ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
            rw [hEq]
            have hrest : ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val),
                (t2U k a.val b.val * u0 + t2V k a.val b.val * u1) *
                (t2U k a.val b.val * w0 + t2V k a.val b.val * w1) = (1 / 4 : ℝ) * u0 * w0 := by
              intro b hb; have hb3 : 3 ≤ b.val := (Finset.mem_filter.mp hb).2
              unfold t2U t2V; rw [h2]
              by_cases hpar : b.val % 2 = 0
              · simp [hb3, hpar]; ring
              · have hpar1 : b.val % 2 = 1 := by omega
                simp [hb3, hpar1]; ring
            rw [Finset.sum_congr rfl hrest, Finset.sum_const, hge3_count, nsmul_eq_mul]
            push_cast; ring
          · rw [ite_eq_right h2]
            refine Finset.sum_eq_zero fun b _ => ?_
            unfold t2U t2V; simp [h0, h1, h2]
    rw [Finset.sum_congr rfl fun a _ => hsum_a a]
    have hsplit_a : (Finset.univ : Finset (Fin (2 * k + 3))) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} ∪ Finset.univ.filter (fun a => 3 ≤ a.val) := by
      ext a; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, true_and, Fin.ext_iff, true_iff]; omega
    have hdj_a : Disjoint ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * k + 3)))
        (Finset.univ.filter (fun a => 3 ≤ a.val)) :=
      Finset.disjoint_left.mpr fun a h1 h2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at h1 h2
        have hm1 := Nat.mod_le 1 (2 * k + 3); have hm2 := Nat.mod_le 2 (2 * k + 3)
        rcases h1 with rfl | rfl | rfl <;> (dsimp at h2; omega)
    rw [hsplit_a, Finset.sum_union hdj_a,
        Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff]),
        Finset.sum_eq_zero fun a ha => by
          have := (Finset.mem_filter.mp ha).2; simp [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega]]
    simp; ring
  -- Compute boundary sum = `S_sc^2 * 3 * k * (u0 + k * u1) * (w0 + k * w1)`!
  have hbdry_sum :
      (∑ D ∈ (Finset.univ : Finset (AltIdx n (2 * k))).filter (fun D => ∀ x ∈ D.1, x.val < 2 * k + 3),
        (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 2 * k + 3)) \ D.1,
          insertSign D.1 x * vecDot (Q (evalRep (rhoAlt n (2 * k + 1))
            (K_elem ℝ (sortedParts (tripleFamilyPartition k m)) (sortedParts_sum (tripleFamilyPartition k m)))
            (insertAlt D x))) u) *
        (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 2 * k + 3)) \ D.1,
          insertSign D.1 x * vecDot (Q (evalRep (rhoAlt n (2 * k + 1))
            (K_elem ℝ (sortedParts (tripleFamilyPartition k m)) (sortedParts_sum (tripleFamilyPartition k m)))
            (insertAlt D x))) w)) =
      S_sc ^ 2 * (3 * (k : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)) := by
    rw [sum_core_triple_altIdx]
    let T3 := (Finset.univ : Finset (Fin (2 * k + 3) × Fin (2 * k + 3) × Fin (2 * k + 3))).filter
      (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2)
    have htriple : ∀ p ∈ T3,
        (if h : p.1 < p.2.1 ∧ p.2.1 < p.2.2 then
          (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 2 * k + 3)) \ (coreTripleCompl k m p.1 p.2.1 p.2.2 h.1 h.2).1,
            insertSign (coreTripleCompl k m p.1 p.2.1 p.2.2 h.1 h.2).1 x *
              vecDot (Q (evalRep (rhoAlt n (2 * k + 1))
                (K_elem ℝ (sortedParts (tripleFamilyPartition k m)) (sortedParts_sum (tripleFamilyPartition k m)))
                (insertAlt (coreTripleCompl k m p.1 p.2.1 p.2.2 h.1 h.2) x))) u) *
          (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 2 * k + 3)) \ (coreTripleCompl k m p.1 p.2.1 p.2.2 h.1 h.2).1,
            insertSign (coreTripleCompl k m p.1 p.2.1 p.2.2 h.1 h.2).1 x *
              vecDot (Q (evalRep (rhoAlt n (2 * k + 1))
                (K_elem ℝ (sortedParts (tripleFamilyPartition k m)) (sortedParts_sum (tripleFamilyPartition k m)))
                (insertAlt (coreTripleCompl k m p.1 p.2.1 p.2.2 h.1 h.2) x))) w)
        else 0) =
        S_sc ^ 2 *
          (if p.1.val = 0 ∧ p.2.1.val = 1 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
           else if p.1.val = 0 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
           else if p.1.val = 1 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
           else 0) := by
      intro ⟨a, b, c⟩ hp
      dsimp only
      rcases (Finset.mem_filter.mp hp).2 with ⟨hab, hbc⟩
      dsimp only at hab hbc
      rw [dite_eq_left ⟨hab, hbc⟩]
      let D := coreTripleCompl k m a b c hab hbc
      let a' : Fin n := ⟨a.val, by omega⟩
      let b' : Fin n := ⟨b.val, by omega⟩
      let c' : Fin n := ⟨c.val, by omega⟩
      have hdiff_eq : (Finset.univ.filter (fun x : Fin n => x.val < 2 * k + 3)) \ D.1 = {a', b', c'} := by
        ext x; dsimp only [D, coreTripleCompl, a', b', c']
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_and]
        have : a.val < b.val := hab; have : b.val < c.val := hbc
        constructor
        · rintro ⟨hxc, hnot⟩
          by_cases h3 : x.val = c.val; · exact Or.inr (Or.inr h3)
          by_cases h2 : x.val = b.val; · exact Or.inr (Or.inl h2)
          by_cases h1 : x.val = a.val; · exact Or.inl h1
          exact absurd hxc (hnot (fun e => h3 (congrArg (Fin.val (n := n)) e))
            (fun e => h2 (congrArg (Fin.val (n := n)) e))
            (fun e => h1 (congrArg (Fin.val (n := n)) e)))
        · rintro (h | h | h)
          · exact ⟨by omega, fun _ _ h1 _ => h1 (Fin.ext h)⟩
          · exact ⟨by omega, fun _ h2 _ _ => h2 (Fin.ext h)⟩
          · exact ⟨by omega, fun h3 _ _ _ => h3 (Fin.ext h)⟩
      have hne_ab : a' ≠ b' := fun h => ne_of_lt hab (Fin.ext (congrArg (Fin.val (n := n)) h))
      have hne_ac : a' ≠ c' := fun h => ne_of_lt (lt_trans hab hbc) (Fin.ext (congrArg (Fin.val (n := n)) h))
      have hne_bc : b' ≠ c' := fun h => ne_of_lt hbc (Fin.ext (congrArg (Fin.val (n := n)) h))
      have hins := insertSign_coreTripleCompl (m := m) a b c hab hbc
      dsimp only at hins
      have heval_lin : ∀ z0 z1 : ℝ, ∀ z : AltVec n (2 * k + 1),
          vecDot (v 0) z = z0 → vecDot (v 1) z = z1 →
          (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 2 * k + 3)) \ D.1,
            insertSign D.1 x * vecDot (Q (evalRep (rhoAlt n (2 * k + 1))
              (K_elem ℝ (sortedParts (tripleFamilyPartition k m)) (sortedParts_sum (tripleFamilyPartition k m)))
              (insertAlt D x))) z) =
          S_sc * (((-1 : ℝ) ^ a.val * t2U k b.val c.val - (-1 : ℝ) ^ b.val * t2U k a.val c.val +
                    (-1 : ℝ) ^ c.val * t2U k a.val b.val) * z0 +
                  ((-1 : ℝ) ^ a.val * t2V k b.val c.val - (-1 : ℝ) ^ b.val * t2V k a.val c.val +
                    (-1 : ℝ) ^ c.val * t2V k a.val b.val) * z1) := by
        intro z0 z1 z hz0 hz1
        rw [hdiff_eq, Finset.sum_insert (by simp [hne_ab, hne_ac]), Finset.sum_pair hne_bc]
        rw [hins.1, hins.2.1, hins.2.2.1, hins.2.2.2.1, hins.2.2.2.2.1, hins.2.2.2.2.2]
        rw [hcol b c hbc, hcol a c (lt_trans hab hbc), hcol a b hab]
        simp only [vecDot_smul_left, vecDot_add_left, hz0, hz1]; ring
      rw [heval_lin u0 u1 u rfl rfl, heval_lin w0 w1 w rfl rfl]
      have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
      have hneg_par : ∀ t : ℕ, (-1 : ℝ) ^ t = if t % 2 = 0 then 1 else -1 := fun t => by
        by_cases h : t % 2 = 0
        · rw [ite_eq_left h, show t = 2 * (t / 2) by omega, pow_mul]; norm_num
        · rw [ite_eq_right h, show t = 2 * (t / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
      -- Compute the two coefficients `cU`, `cV` by simple case split on `a, b, c`!
      by_cases hbc3 : c.val < 3
      · -- (a, b, c) = (0, 1, 2): both cU and cV vanish!
        have ha0 : a.val = 0 := by omega
        have hb1 : b.val = 1 := by omega
        have hc2 : c.val = 2 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
        unfold t2U t2V; rw [ha0, hb1, hc2]; norm_num; left; right; left; ring
      · by_cases hb3 : b.val < 3
        · -- Two in {0, 1, 2}, one >= 3:
          have hc3 : 3 ≤ c.val := by omega
          rcases (by omega : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2)) with
            ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ite_eq_left ⟨ha, hb, hc3⟩]
            unfold t2U t2V; rw [ha, hb, hneg_par c.val]
            by_cases hcp : c.val % 2 = 0
            · simp [hc3, hcp, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]; ring
            · have hcp1 : c.val % 2 = 1 := by omega
              simp [hc3, hcp1, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]; ring
          · rw [ite_eq_right (by omega), ite_eq_left ⟨ha, hb, hc3⟩]
            unfold t2U t2V; rw [ha, hb, hneg_par c.val]
            by_cases hcp : c.val % 2 = 0
            · simp [hc3, hcp, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]; ring
            · have hcp1 : c.val % 2 = 1 := by omega
              simp [hc3, hcp1, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]; ring
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨ha, hb, hc3⟩]
            unfold t2U t2V; rw [ha, hb, hneg_par c.val]
            by_cases hcp : c.val % 2 = 0
            · simp [hc3, hcp, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]; ring
            · have hcp1 : c.val % 2 = 1 := by omega
              simp [hc3, hcp1, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]; ring
        · -- `3 <= b.val < c.val`: ALL cancel to 0!
          have hb3' : 3 ≤ b.val := by omega
          have hc3' : 3 ≤ c.val := by omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
          unfold t2U t2V; rw [hneg_par b.val, hneg_par c.val]
          by_cases ha0 : a.val = 0
          · rw [ha0]
            by_cases hbp : b.val % 2 = 0 <;> by_cases hcp : c.val % 2 = 0
            · simp [hb3', hc3', hbp, hcp, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]
            · have hcp1 : c.val % 2 = 1 := by omega
              simp [hb3', hc3', hbp, hcp1, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]
            · have hbp1 : b.val % 2 = 1 := by omega
              simp [hb3', hc3', hbp1, hcp, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]
            · have hbp1 : b.val % 2 = 1 := by omega
              have hcp1 : c.val % 2 = 1 := by omega
              simp [hb3', hc3', hbp1, hcp1, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega, show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]
          · by_cases ha2 : a.val = 2
            · rw [ha2]
              by_cases hbp : b.val % 2 = 0 <;> by_cases hcp : c.val % 2 = 0
              · simp [hb3', hc3', hbp, hcp, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega]
              · have hcp1 : c.val % 2 = 1 := by omega
                simp [hb3', hc3', hbp, hcp1, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega]
              · have hbp1 : b.val % 2 = 1 := by omega
                simp [hb3', hc3', hbp1, hcp, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega]
              · have hbp1 : b.val % 2 = 1 := by omega
                have hcp1 : c.val % 2 = 1 := by omega
                simp [hb3', hc3', hbp1, hcp1, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega]
            · simp [ha0, ha2, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega,
                show c.val ≠ 1 by omega, show c.val ≠ 2 by omega]
    rw [Finset.sum_congr rfl htriple, ← Finset.mul_sum]; congr 1
    -- Count the `2k` triples for each of `(0, 1, c)`, `(0, 2, c)`, `(1, 2, c)` (`3 <= c < 2k + 3`)!
    have hcount_ab : ∀ a0 b0 : Fin (2 * k + 3), a0 < b0 → b0.val < 3 →
        (T3.filter (fun p => p.1.val = a0.val ∧ p.2.1.val = b0.val ∧ 3 ≤ p.2.2.val)).card = 2 * k := by
      intro a0 b0 hab0 hb0
      have hbij : (T3.filter (fun p => p.1.val = a0.val ∧ p.2.1.val = b0.val ∧ 3 ≤ p.2.2.val)).card =
          (Finset.Ico 3 (2 * k + 3)).card :=
        Finset.card_bij (fun p _ => p.2.2.val)
          (fun p hp => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hp).2.2.2, p.2.2.isLt⟩)
          (fun p₁ h1 p₂ h2 hc => by
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
            exact Prod.ext (Fin.ext (e1.1.trans e2.1.symm)) (Prod.ext (Fin.ext (e1.2.1.trans e2.2.1.symm)) (Fin.ext hc)))
          (fun t ht => ⟨(a0, b0, ⟨t, (Finset.mem_Ico.mp ht).2⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab0,
              by simp only [Fin.lt_def]; have := (Finset.mem_Ico.mp ht).1; omega⟩,
              rfl, rfl, (Finset.mem_Ico.mp ht).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ico]; omega
    let B01 := T3.filter (fun p => p.1.val = 0 ∧ p.2.1.val = 1 ∧ 3 ≤ p.2.2.val)
    let B02 := T3.filter (fun p => p.1.val = 0 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val)
    let B12 := T3.filter (fun p => p.1.val = 1 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val)
    let B0 := T3 \ (B01 ∪ B02 ∪ B12)
    have hsub : B01 ∪ B02 ∪ B12 ⊆ T3 := Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hd1 : Disjoint B01 B02 := Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (B01 ∪ B02) B12 := Finset.disjoint_left.mpr fun p h1 h2 => by
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
    rw [← Finset.sum_sdiff hsub, Finset.sum_union hd2, Finset.sum_union hd1]
    have hZ : (∑ p ∈ T3 \ (B01 ∪ B02 ∪ B12),
        if p.1.val = 0 ∧ p.2.1.val = 1 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else if p.1.val = 0 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else if p.1.val = 1 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases Finset.mem_sdiff.mp hp with ⟨hpT, hpnot⟩
      simp only [B01, B02, B12, Finset.mem_union, Finset.mem_filter, not_or] at hpnot
      rw [ite_eq_right (fun h => hpnot.1.1 ⟨hpT, h⟩), ite_eq_right (fun h => hpnot.1.2 ⟨hpT, h⟩), ite_eq_right (fun h => hpnot.2 ⟨hpT, h⟩)]
    have hS01 : (∑ p ∈ B01,
        if p.1.val = 0 ∧ p.2.1.val = 1 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else if p.1.val = 0 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else if p.1.val = 1 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else 0) = (2 * k : ℕ) * ((1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)) := by
      rw [Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2, Finset.sum_const, nsmul_eq_mul,
          hcount_ab ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp only [Fin.lt_def]; omega) (by change 1 < 3; decide)]
    have hS02 : (∑ p ∈ B02,
        if p.1.val = 0 ∧ p.2.1.val = 1 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else if p.1.val = 0 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else if p.1.val = 1 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else 0) = (2 * k : ℕ) * ((u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)) := by
      rw [Finset.sum_congr rfl fun p hp => by have h := (Finset.mem_filter.mp hp).2; rw [ite_eq_right (by omega), ite_eq_left h],
          Finset.sum_const, nsmul_eq_mul, hcount_ab ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp only [Fin.lt_def]; omega) (by change 2 < 3; decide)]
    have hS12 : (∑ p ∈ B12,
        if p.1.val = 0 ∧ p.2.1.val = 1 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else if p.1.val = 0 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else if p.1.val = 1 ∧ p.2.1.val = 2 ∧ 3 ≤ p.2.2.val then (1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)
        else 0) = (2 * k : ℕ) * ((1 / 4 : ℝ) * (u0 + (k : ℝ) * u1) * (w0 + (k : ℝ) * w1)) := by
      rw [Finset.sum_congr rfl fun p hp => by have h := (Finset.mem_filter.mp hp).2; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h],
          Finset.sum_const, nsmul_eq_mul, hcount_ab ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp only [Fin.lt_def]; omega) (by change 2 < 3; decide)]
    rw [hZ, zero_add, hS01, hS02, hS12]; push_cast; ring
  -- Divide both sides of `hsum_cols` by `S_sc ^ 2`!
  rw [hcore_sum, hbdry_sum, show n - (2 * k + 3) = m by omega] at hsum_cols
  have hc_cast : (c_scale : ℝ) = (D_factor (tripleFamilyPartition k m) : ℝ) / S_sc ^ 2 := by
    dsimp only [c_scale, S_sc]; push_cast; rfl
  rw [hc_cast, div_mul_eq_mul_div, hsum_cols]
  simp only [Fin.sum_univ_two, W_triple_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ = _ * u0 * w0 + _ * u0 * w1 + (_ * u1 * w0 + _ * u1 * w1)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hS2_ne, hm_ne]; ring

/-- Exact `eq:T6` divisor elimination: if `((k + 2)(n + 1) - 14)^2 + 48 k(k + 4)` is an integer
square (`1 <= k`, `1 <= m`, `n = 3 + 2k + m`), then `(k, n)` is one of the 9 exceptions of `eq:T6`. -/
lemma triple_mpos_disc_not_square {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hsq : IsSquare ((((k + 2 : ℤ) * ((3 + 2 * k + m : ℕ) + 1 : ℤ) - 14) ^ 2 +
        48 * (k : ℤ) * ((k : ℤ) + 4) : ℤ))) :
    let n := 3 + 2 * k + m
    (k = 1 ∧ n = 6) ∨ (k = 1 ∧ n = 13) ∨ (k = 2 ∧ n = 20) ∨
    (k = 3 ∧ n = 18) ∨ (k = 3 ∧ n = 52) ∨ (k = 4 ∧ n = 33) ∨
    (k = 5 ∧ n = 78) ∨ (k = 10 ∧ n = 70) ∨ (k = 33 ∧ n = 418) := by
  intro n
  rcases hsq with ⟨Y0, hY0⟩
  set Y : ℤ := |Y0|
  have hY : Y ^ 2 = ((k + 2 : ℤ) * (n + 1 : ℤ) - 14) ^ 2 + 48 * (k : ℤ) * ((k : ℤ) + 4) := by
    dsimp only [Y]; rw [sq_abs, sq]; exact hY0.symm
  set K : ℤ := (k : ℤ) + 2
  set X : ℤ := K * ((n : ℤ) + 1) - 14
  have hK3 : 3 ≤ K := by omega
  have hn_ge : 2 * K ≤ (n : ℤ) := by dsimp only [n, K]; omega
  have hX_ge : 2 * K ^ 2 + K - 14 ≤ X := by dsimp only [X]; nlinarith
  have hX_pos : 0 < X := by nlinarith
  have hY_nonneg : 0 ≤ Y := abs_nonneg Y0
  have hdiff : (Y - X) * (Y + X) = 48 * (K ^ 2 - 4) := by
    have hK4 : 48 * (k : ℤ) * ((k : ℤ) + 4) = 48 * (K ^ 2 - 4) := by dsimp only [K]; ring
    nlinarith
  have hYX_pos : 0 < Y - X := by nlinarith
  have heven : (Y - X) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one (Y - X) with h | h
    · exact h
    · exfalso
      have h2 : (Y + X) % 2 = 1 := by omega
      have h3 : ((Y - X) * (Y + X)) % 2 = 1 := by rw [Int.mul_emod, h, h2]; rfl
      rw [hdiff] at h3; omega
  set d : ℤ := (Y - X) / 2
  have hd2 : 2 * d = Y - X := by omega
  have hd_pos : 1 ≤ d := by omega
  have hd_eq : d * (X + d) = 12 * K ^ 2 - 48 := by nlinarith
  have hd_le5 : d ≤ 5 := by
    by_contra hgt; push Not at hgt
    have h1 : 6 * (2 * K ^ 2 + K - 8) ≤ d * (X + d) := by nlinarith
    nlinarith
  have hdiv_eq : K * (12 * K - d * ((n : ℤ) + 1)) = 48 - d * (14 - d) := by
    dsimp only [X] at hd_eq; linarith
  have hK_def : K = (k : ℤ) + 2 := rfl
  have hn_def : (n : ℤ) = 3 + 2 * (k : ℤ) + (m : ℤ) := by dsimp only [n]; push_cast; ring
  dsimp only [n]
  interval_cases d
  · -- d = 1: K * q = 35 => K ∈ {5, 7, 35}
    have hK_dvd : K ∣ 35 := ⟨12 * K - 1 * ((n : ℤ) + 1), by linarith⟩
    have hK_nat : K.toNat ∣ 35 := by
      have h1 : (K.toNat : ℤ) = K := Int.toNat_of_nonneg (by omega)
      rw [← Int.natCast_dvd_natCast, h1]; exact hK_dvd
    have hle : K.toNat ≤ 35 := by have := Int.le_of_dvd (by norm_num) hK_dvd; omega
    have hge : 3 ≤ K.toNat := by omega
    have hK_cases : K.toNat = 5 ∨ K.toNat = 7 ∨ K.toNat = 35 := by
      have hchk : ∀ t : Fin 36, 3 ≤ t.val → t.val ∣ 35 → t.val = 5 ∨ t.val = 7 ∨ t.val = 35 := by decide
      exact hchk ⟨K.toNat, by omega⟩ hge hK_nat
    rcases hK_cases with h | h | h <;> (have hK : K = (K.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm; rw [h] at hK; rw [hK] at hdiv_eq hK_def; omega)
  · -- d = 2: K * q = 24 => K ∈ {3, 4, 6, 8, 12, 24}
    have hK_dvd : K ∣ 24 := ⟨12 * K - 2 * ((n : ℤ) + 1), by linarith⟩
    have hK_nat : K.toNat ∣ 24 := by
      have h1 : (K.toNat : ℤ) = K := Int.toNat_of_nonneg (by omega)
      rw [← Int.natCast_dvd_natCast, h1]; exact hK_dvd
    have hle : K.toNat ≤ 24 := by have := Int.le_of_dvd (by norm_num) hK_dvd; omega
    have hge : 3 ≤ K.toNat := by omega
    have hK_cases : K.toNat = 3 ∨ K.toNat = 4 ∨ K.toNat = 6 ∨ K.toNat = 8 ∨ K.toNat = 12 ∨ K.toNat = 24 := by
      have hchk : ∀ t : Fin 25, 3 ≤ t.val → t.val ∣ 24 → t.val = 3 ∨ t.val = 4 ∨ t.val = 6 ∨ t.val = 8 ∨ t.val = 12 ∨ t.val = 24 := by decide
      exact hchk ⟨K.toNat, by omega⟩ hge hK_nat
    rcases hK_cases with h | h | h | h | h | h <;> (have hK : K = (K.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm; rw [h] at hK; rw [hK] at hdiv_eq hK_def; omega)
  · -- d = 3: K * q = 15 => K ∈ {3, 5, 15}
    have hK_dvd : K ∣ 15 := ⟨12 * K - 3 * ((n : ℤ) + 1), by linarith⟩
    have hK_nat : K.toNat ∣ 15 := by
      have h1 : (K.toNat : ℤ) = K := Int.toNat_of_nonneg (by omega)
      rw [← Int.natCast_dvd_natCast, h1]; exact hK_dvd
    have hle : K.toNat ≤ 15 := by have := Int.le_of_dvd (by norm_num) hK_dvd; omega
    have hge : 3 ≤ K.toNat := by omega
    have hK_cases : K.toNat = 3 ∨ K.toNat = 5 ∨ K.toNat = 15 := by
      have hchk : ∀ t : Fin 16, 3 ≤ t.val → t.val ∣ 15 → t.val = 3 ∨ t.val = 5 ∨ t.val = 15 := by decide
      exact hchk ⟨K.toNat, by omega⟩ hge hK_nat
    rcases hK_cases with h | h | h <;> (have hK : K = (K.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm; rw [h] at hK; rw [hK] at hdiv_eq hK_def; omega)
  · -- d = 4: K * q = 8 => K ∈ {4, 8}
    have hK_dvd : K ∣ 8 := ⟨12 * K - 4 * ((n : ℤ) + 1), by linarith⟩
    have hK_nat : K.toNat ∣ 8 := by
      have h1 : (K.toNat : ℤ) = K := Int.toNat_of_nonneg (by omega)
      rw [← Int.natCast_dvd_natCast, h1]; exact hK_dvd
    have hle : K.toNat ≤ 8 := by have := Int.le_of_dvd (by norm_num) hK_dvd; omega
    have hge : 3 ≤ K.toNat := by omega
    have hK_cases : K.toNat = 4 ∨ K.toNat = 8 := by
      have hchk : ∀ t : Fin 9, 3 ≤ t.val → t.val ∣ 8 → t.val = 4 ∨ t.val = 8 := by decide
      exact hchk ⟨K.toNat, by omega⟩ hge hK_nat
    rcases hK_cases with h | h <;> (have hK : K = (K.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm; rw [h] at hK; rw [hK] at hdiv_eq hK_def; omega)
  · -- d = 5: K * q = 3 => K = 3
    have hK_dvd : K ∣ 3 := ⟨12 * K - 5 * ((n : ℤ) + 1), by linarith⟩
    have hK_le : K ≤ 3 := Int.le_of_dvd (by norm_num) hK_dvd
    have hK : K = 3 := by omega
    rw [hK] at hdiv_eq hK_def; omega

/-- **Theorem 2 (`m >= 1`)**: `HasIrrationalEigenvalue (tripleFamilyPartition k m)` for all `k >= 1, m >= 1`! -/
theorem triple_mpos_irrational {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    HasIrrationalEigenvalue (tripleFamilyPartition k m) := by
  set n := 3 + 2 * k + m
  let B : ℤ := ((k + 2 : ℤ) * (n + 1 : ℤ) - 14) ^ 2 + 48 * (k : ℤ) * ((k : ℤ) + 4)
  by_cases hsq : IsSquare B
  · -- One of the 9 exceptions of `eq:T6`, already discharged on `Λ² V₀` by `triple_nine_exceptions_irrational`!
    exact triple_nine_exceptions_irrational k m (by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using triple_mpos_disc_not_square hk hm hsq)
  · -- Generic case: positive nonsquare discriminant `eq:T5` on `Λ^{2k+1} V₀`!
    rcases triple_mpos_gram_weight hk hm with ⟨hc_pos, hGram⟩
    let Q := projRevAlt n (2 * k) ((-1 : ℝ) ^ k)
    let v : Fin 2 → AltVec n (2 * k + 1) := ![projAlt n (2 * k) (U_tr n k), projAlt n (2 * k) (V_tr n k)]
    have hvQ : ∀ a : Fin 2, Q (v a) = v a := fun a => by
      fin_cases a
      · exact projRevAlt_of_revAlt_eq (by omega) (U_tr n k) (revAlt_U_tr n k)
      · exact projRevAlt_of_revAlt_eq (by omega) (V_tr n k) (revAlt_V_tr n k)
    have hG : ∀ a b : Fin 2, vecDot (v a) (v b) = (G_triple_mat k m a b : ℝ) :=
      triple_gram_mpos k m
    let q : ℚ := ((n.choose (2 * k + 3) : ℕ) : ℚ) * (k : ℚ) ^ 2 * ((k : ℚ) + 1) * ((n : ℚ) + 1) / (6 * (2 * (k : ℚ) + 5))
    have hq_pos : (0 : ℚ) < q := by
      have hch : (0 : ℚ) < ((n.choose (2 * k + 3) : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega : 2 * k + 3 ≤ n)
      have hk0 : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hΔ_eq :
        let M := W_triple_mat k m * G_triple_mat k m
        (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = q ^ 2 * (B : ℚ) := by
      simp only [W_triple_mat, G_triple_mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, q, B]
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hn_eq : (n : ℚ) = 3 + 2 * (k : ℚ) + (m : ℚ) := by dsimp only [n]; push_cast; ring
      have hne1 : (2 * (k : ℚ) + 5) ≠ 0 := by positivity
      have hne2 : (3 + 2 * (k : ℚ) + (m : ℚ)) ≠ 0 := by positivity
      push_cast; rw [hn_eq]; field_simp [hm_ne, hne1, hne2]; ring
    have hB_pos : (0 : ℚ) < (B : ℚ) := by
      exact_mod_cast (show (0 : ℤ) < B by dsimp only [B]; nlinarith)
    have hΔpos :
        let M := W_triple_mat k m * G_triple_mat k m
        (0 : ℚ) < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
      dsimp only at hΔ_eq ⊢; rw [hΔ_eq]; exact mul_pos (sq_pos_of_pos hq_pos) hB_pos
    have hΔnsq :
        let M := W_triple_mat k m * G_triple_mat k m
        ¬ IsSquare ((M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) := by
      dsimp only at hΔ_eq ⊢; rw [hΔ_eq]
      apply not_isSquare_of_mul_sq (r := q⁻¹)
      have hqne : q ≠ 0 := ne_of_gt hq_pos
      have hsimp : (q⁻¹) ^ 2 * (q ^ 2 * (B : ℚ)) = (B : ℚ) := by field_simp [hqne]
      rw [hsimp]
      exact not_isSquare_rat_of_int hsq
    exact (exists_two_irrational_eigs_of_gram_weight (rhoAlt n (2 * k + 1)) (tripleFamilyPartition k m)
      Q v hvQ (W_triple_mat k m) (G_triple_mat k m) hG (G_triple_mat_det_pos hk hm) _ hc_pos hGram hΔpos hΔnsq).2

end TripleMPos

/-! ## Section 4: Decks without Singletons (`m = 0`), `W_0`, `G_0`, and `S^2 < Q(k) < (S + 1)^2` -/

section TripleMZero

/-- Complementary reversal-symmetrized projector `Q0 = (I - projAlt) ∘ revSymAlt` for `m = 0`. -/
noncomputable def Q0_triple (k : ℕ) : AltVec (3 + 2 * k + 0) (2 * k + 1) →ₗ[ℝ] AltVec (3 + 2 * k + 0) (2 * k + 1) :=
  (LinearMap.id - projAlt (3 + 2 * k + 0) (2 * k)).comp (revSymAlt (3 + 2 * k + 0) k)

/-- Exact `2 x 2` weight matrix `W_0` from `paper.tex` Section 5.3 (`m = 0`). -/
def W0_triple_mat (k : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![2 * (k : ℚ) ^ 3 + (k : ℚ) ^ 2 / 2 + (k : ℚ) / 4, -((k : ℚ) ^ 2 / 2) - 3 * (k : ℚ) / 4;
     -((k : ℚ) ^ 2 / 2) - 3 * (k : ℚ) / 4, 3 * (k : ℚ) ^ 2 / 2 + 9 * (k : ℚ) / 4]

lemma Q0_triple_props (k : ℕ) :
    let n := 3 + 2 * k + 0
    (∀ u w, vecDot (Q0_triple k u) w = vecDot u (Q0_triple k w)) ∧
    (∀ u, Q0_triple k (Q0_triple k u) = Q0_triple k u) ∧
    (∀ u, Q0_triple k (evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) u) =
      evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) (Q0_triple k u)) := by
  intro n
  have hn1 : 1 ≤ n := by omega
  let P0 : AltVec n (2 * k + 1) →ₗ[ℝ] AltVec n (2 * k + 1) := LinearMap.id - projAlt n (2 * k)
  let R0 : AltVec n (2 * k + 1) →ₗ[ℝ] AltVec n (2 * k + 1) := revSymAlt n k
  have hP0_symm : ∀ u w, vecDot (P0 u) w = vecDot u (P0 w) := fun u w => by
    simp only [P0, LinearMap.sub_apply, LinearMap.id_apply, vecDot_sub_left, vecDot_sub_right, vecDot_projAlt_left]
  have hR0_symm : ∀ u w, vecDot (R0 u) w = vecDot u (R0 w) := fun u w => by
    simp only [R0, revSymAlt, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      vecDot_smul_left, vecDot_smul_right, vecDot_add_left, vecDot_add_right, vecDot_revAlt_left]
  have hP0R0 : ∀ u, P0 (R0 u) = R0 (P0 u) := fun u => by
    simp only [P0, R0, revSymAlt, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_sub, map_smul, map_add]
    unfold revAlt; rw [projAlt_rhoAlt_comm (revPerm n)]
    funext S; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hP0_idem : ∀ u, P0 (P0 u) = P0 u := fun u => by
    simp only [P0, LinearMap.sub_apply, LinearMap.id_apply, map_sub, projAlt_idempotent hn1]; abel
  have hR0_idem : ∀ u, R0 (R0 u) = R0 u := fun u => by
    have hsgn : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    funext S
    simp only [R0, revSymAlt, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
      revAlt_involutive, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    calc (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (u S + (-1 : ℝ) ^ k * revAlt n (2 * k + 1) u S) +
          (-1 : ℝ) ^ k * ((1 / 2 : ℝ) * (revAlt n (2 * k + 1) u S + (-1 : ℝ) ^ k * u S)))
        = (1 / 2 : ℝ) * (((1 + (-1 : ℝ) ^ k * (-1 : ℝ) ^ k) / 2) * u S + (-1 : ℝ) ^ k * revAlt n (2 * k + 1) u S) := by ring
      _ = (1 / 2 : ℝ) * (u S + (-1 : ℝ) ^ k * revAlt n (2 * k + 1) u S) := by rw [hsgn]; ring
  refine ⟨fun u w => ?_, fun u => ?_, fun u => ?_⟩
  · change vecDot (P0 (R0 u)) w = vecDot u (P0 (R0 w))
    rw [hP0_symm, hR0_symm, ← hP0R0]
  · change P0 (R0 (P0 (R0 u))) = P0 (R0 u)
    rw [← hP0R0 (R0 u), hP0_idem, hR0_idem]
  · change P0 (R0 (evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) u)) =
      evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) (P0 (R0 u))
    have hR : revAlt n (2 * k + 1) (evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) u) =
        evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) (revAlt n (2 * k + 1) u) := by
      have h := congrArg (fun T => T u) (rho_revPerm_comm_evalRep_nu (rhoAlt n (2 * k + 1)) (tripleFamilyPartition k 0))
      simpa [revAlt, mul_apply_eq_comp] using h
    have hR0 : R0 (evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) u) =
        evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) (R0 u) := by
      simp only [R0, revSymAlt, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add, hR]
    have hP0 : ∀ x, P0 (evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) x) =
        evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) (P0 x) := fun x => by
      simp only [P0, LinearMap.sub_apply, LinearMap.id_apply, map_sub, projAlt_comm_evalRep]
    rw [hR0, hP0]

/-- **Theorem 2 (`m = 0`)**: `HasIrrationalEigenvalue (tripleFamilyPartition k 0)` for all `k >= 1`! -/
theorem triple_m0_irrational {k : ℕ} (hk : 1 ≤ k) :
    HasIrrationalEigenvalue (tripleFamilyPartition k 0) := by
  set n := 3 + 2 * k + 0
  let P0 : AltVec n (2 * k + 1) →ₗ[ℝ] AltVec n (2 * k + 1) := LinearMap.id - projAlt n (2 * k)
  let v : Fin 2 → AltVec n (2 * k + 1) := ![P0 (H_tr n k), P0 (V_tr n k)]
  have hvQ : ∀ a : Fin 2, Q0_triple k (v a) = v a := by
    have hn1 : 1 ≤ n := by omega
    have hsgn : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hfix : ∀ X : AltVec n (2 * k + 1), revAlt n (2 * k + 1) X = (-1 : ℝ) ^ k • X →
        Q0_triple k (P0 X) = P0 X := fun X hX => by
      have hR0 : revSymAlt n k X = X := by
        funext S
        simp only [revSymAlt, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hX,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        calc (1 / 2 : ℝ) * (X S + (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * X S))
            = (1 / 2 : ℝ) * (1 + (-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * X S := by ring
          _ = X S := by rw [hsgn]; ring
      have hcomm : revSymAlt n k (P0 X) = P0 (revSymAlt n k X) := by
        simp only [P0, revSymAlt, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.id_apply, map_sub, map_smul, map_add]
        unfold revAlt; rw [projAlt_rhoAlt_comm (revPerm n)]
        funext S; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      change P0 (revSymAlt n k (P0 X)) = P0 X
      rw [hcomm, hR0]
      simp only [P0, LinearMap.sub_apply, LinearMap.id_apply, map_sub, projAlt_idempotent hn1]; abel
    intro a; fin_cases a
    · exact hfix (H_tr n k) (revAlt_H_tr n k)
    · exact hfix (V_tr n k) (revAlt_V_tr n k)
  let c_scale : ℚ := (D_factor (tripleFamilyPartition k 0) : ℚ) / (((Nat.factorial 0 * (k - 1).factorial : ℕ) : ℚ) ^ 2)
  have hscale_pos : (0 : ℚ) < ((Nat.factorial 0 * (k - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos 0) (Nat.factorial_pos (k - 1))
  have hc_pos : (0 : ℚ) < c_scale := div_pos (by exact_mod_cast D_factor_pos _) (sq_pos_of_pos hscale_pos)
  have hGram : ∀ u w : AltVec n (2 * k + 1),
      (c_scale : ℝ) * vecDot u (evalRep (rhoAlt n (2 * k + 1)) (nu ℝ (tripleFamilyPartition k 0)) (Q0_triple k w)) =
        ∑ a : Fin 2, ∑ b : Fin 2, (W0_triple_mat k a b : ℝ) * vecDot (v a) u * vecDot (v b) w := by
    intro u w
    let S_sc : ℝ := ((Nat.factorial 0 * (k - 1).factorial : ℕ) : ℝ)
    have hS_ne : S_sc ≠ 0 := by dsimp only [S_sc]; exact_mod_cast ne_of_gt hscale_pos
    have hS2_ne : S_sc ^ 2 ≠ 0 := pow_ne_zero 2 hS_ne
    rcases Q0_triple_props k with ⟨hQsymm, hQidem, hQcomm⟩
    have hsum_cols := vecDot_evalRep_nu_gram (rhoAlt n (2 * k + 1)) vecDot_rhoAlt
      (tripleFamilyPartition k 0) (Q0_triple k) hQsymm hQidem hQcomm u w
    -- Every `A : AltIdx (3 + 2k + 0) (2k + 1)` is automatically core (`x.val < 2k + 3`)!
    have hall_core : (Finset.univ : Finset (AltIdx n (2 * k + 1))) =
        Finset.univ.filter (fun A => ∀ x ∈ A.1, x.val < 2 * k + 3) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      intro x _; have := x.isLt; omega
    rw [hall_core, sum_core_altIdx] at hsum_cols
    -- Express `Q0_triple k (K (stdBasis (coreAltIdx a b)))` in `(v 0, v 1)` via `compl_projAlt_U_tr`!
    have hU0 := compl_projAlt_U_tr (n := n) (k := k) (by omega)
    have hcol : ∀ (a b : Fin (2 * k + 3)) (hab : a < b),
        Q0_triple k (evalRep (rhoAlt n (2 * k + 1)) (K_elem ℝ (sortedParts (tripleFamilyPartition k 0))
          (sortedParts_sum (tripleFamilyPartition k 0))) (stdBasis (coreAltIdx k 0 a b hab))) =
        S_sc • ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) • v 0 +
                (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) • v 1) := by
      intro a b hab
      change P0 (revSymAlt n k (evalRep (rhoAlt n (2 * k + 1)) _ (stdBasis (coreAltIdx k 0 a b hab)))) = _
      rw [revSymAlt_K_triple_core_col hk a b hab, map_smul, map_add, map_add, map_smul, map_smul, map_smul]
      have hP0U : P0 (U_tr n k) = ((2 * (k : ℝ) - 1) / 2) • v 0 + (3 / 2 : ℝ) • v 1 := hU0
      rw [hP0U]; congr 1
      change t2H k a.val b.val • v 0 + t2U k a.val b.val • (((2 * (k : ℝ) - 1) / 2) • v 0 + (3 / 2 : ℝ) • v 1) +
          t2V k a.val b.val • v 1 = _
      funext S; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    set u0 := vecDot (v 0) u; set u1 := vecDot (v 1) u
    set w0 := vecDot (v 0) w; set w1 := vecDot (v 1) w
    have hterm : ∀ a : Fin (2 * k + 3), ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => a < b),
        (if hab : a < b then
          vecDot (Q0_triple k (evalRep (rhoAlt n (2 * k + 1))
            (K_elem ℝ (sortedParts (tripleFamilyPartition k 0)) (sortedParts_sum (tripleFamilyPartition k 0)))
            (stdBasis (coreAltIdx k 0 a b hab)))) u *
          vecDot (Q0_triple k (evalRep (rhoAlt n (2 * k + 1))
            (K_elem ℝ (sortedParts (tripleFamilyPartition k 0)) (sortedParts_sum (tripleFamilyPartition k 0)))
            (stdBasis (coreAltIdx k 0 a b hab)))) w
        else 0) =
        S_sc ^ 2 * (((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * u0 +
                     (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * u1) *
                    ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * w0 +
                     (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * w1)) := by
      intro a b hb
      have hab : a < b := (Finset.mem_filter.mp hb).2
      rw [dite_eq_left hab, hcol a b hab, vecDot_smul_left, vecDot_smul_left, vecDot_add_left, vecDot_add_left,
          vecDot_smul_left, vecDot_smul_left, vecDot_smul_left, vecDot_smul_left]; ring
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hterm a b hb] at hsum_cols
    simp_rw [← Finset.mul_sum] at hsum_cols
    -- Evaluate the outer sum over `a : Fin (2k + 3)` directly!
    have hsum_eval :
        (∑ a : Fin (2 * k + 3), ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => a < b),
          ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * u0 +
           (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * u1) *
          ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * w0 +
           (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * w1)) =
        (2 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 / 2 + (k : ℝ) / 4) * u0 * w0 +
        (-((k : ℝ) ^ 2 / 2) - 3 * (k : ℝ) / 4) * u0 * w1 +
        (-((k : ℝ) ^ 2 / 2) - 3 * (k : ℝ) / 4) * u1 * w0 +
        (3 * (k : ℝ) ^ 2 / 2 + 9 * (k : ℝ) / 4) * u1 * w1 := by
      have hcnt_odd : ((Finset.univ : Finset (Fin (2 * k + 3))).filter (fun b => 3 ≤ b.val ∧ b.val % 2 = 1)).card = k := by
        have hbij : ((Finset.univ : Finset (Fin (2 * k + 3))).filter (fun b => 3 ≤ b.val ∧ b.val % 2 = 1)).card =
            (Finset.range k).card :=
          Finset.card_bij (fun b _ => (b.val - 3) / 2)
            (fun b hb => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hb).2; have := b.isLt; omega))
            (fun b₁ h1 b₂ h2 heq => Fin.ext (by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
            (fun t ht => ⟨⟨2 * t + 3, by have := Finset.mem_range.mp ht; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩)
        rw [hbij, Finset.card_range]
      have hcnt_even : ((Finset.univ : Finset (Fin (2 * k + 3))).filter (fun b => 3 ≤ b.val ∧ b.val % 2 = 0)).card = k := by
        have hbij : ((Finset.univ : Finset (Fin (2 * k + 3))).filter (fun b => 3 ≤ b.val ∧ b.val % 2 = 0)).card =
            (Finset.range k).card :=
          Finset.card_bij (fun b _ => (b.val - 3) / 2)
            (fun b hb => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hb).2; have := b.isLt; omega))
            (fun b₁ h1 b₂ h2 heq => Fin.ext (by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
            (fun t ht => ⟨⟨2 * t + 4, by have := Finset.mem_range.mp ht; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩)
        rw [hbij, Finset.card_range]
      have hge3_split : Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val) =
          Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val ∧ b.val % 2 = 1) ∪
          Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val ∧ b.val % 2 = 0) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
      have hge3_dj : Disjoint (Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val ∧ b.val % 2 = 1))
          (Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val ∧ b.val % 2 = 0)) :=
        Finset.disjoint_left.mpr fun b h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hsum_a : ∀ a : Fin (2 * k + 3),
          (∑ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => a < b),
            ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * u0 +
             (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * u1) *
            ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * w0 +
             (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * w1)) =
          if a.val = 0 then
            ((k : ℝ) ^ 2 / 4 * (u0 - u1) * (w0 - w1) + (k : ℝ) ^ 2 * u1 * w1) +
            (k : ℝ) * ((((2 * (k : ℝ) - 1) / 4) * u0 + (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) - 1) / 4) * w0 + (3 / 4 : ℝ) * w1) +
                       (((2 * (k : ℝ) + 1) / 4) * u0 - (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) + 1) / 4) * w0 - (3 / 4 : ℝ) * w1))
          else if a.val = 1 then (k : ℝ) ^ 2 / 4 * (u0 - u1) * (w0 - w1)
          else if a.val = 2 then
            (k : ℝ) * ((((2 * (k : ℝ) - 1) / 4) * u0 + (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) - 1) / 4) * w0 + (3 / 4 : ℝ) * w1) +
                       (((2 * (k : ℝ) + 1) / 4) * u0 - (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) + 1) / 4) * w0 - (3 / 4 : ℝ) * w1))
          else if a.val % 2 = 1 then (k : ℝ) ^ 2 * u0 * w0
          else 0 := by
        intro a
        by_cases h0 : a.val = 0
        · rw [ite_eq_left h0]
          have hsp : Finset.univ.filter (fun b : Fin (2 * k + 3) => a < b) =
              {⟨1, by omega⟩, ⟨2, by omega⟩} ∪ Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val) := by
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]; omega
          have hdj : Disjoint ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * k + 3)))
              (Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val)) :=
            Finset.disjoint_left.mpr fun b h1 h2 => by
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at h1 h2
              have hm1 := Nat.mod_le 1 (2 * k + 3); have hm2 := Nat.mod_le 2 (2 * k + 3)
              rcases h1 with rfl | rfl <;> (dsimp at h2; omega)
          rw [hsp, Finset.sum_union hdj, Finset.sum_pair (by simp [Fin.ext_iff]), hge3_split, Finset.sum_union hge3_dj]
          have hodd : ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val ∧ b.val % 2 = 1),
              ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * u0 +
               (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * u1) *
              ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * w0 +
               (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * w1) =
              (((2 * (k : ℝ) - 1) / 4) * u0 + (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) - 1) / 4) * w0 + (3 / 4 : ℝ) * w1) := by
            intro b hb; rcases (Finset.mem_filter.mp hb).2 with ⟨hb3, hbp⟩
            unfold t2H t2U t2V; rw [h0]; simp [hb3, hbp, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega]; ring
          have heven : ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val ∧ b.val % 2 = 0),
              ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * u0 +
               (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * u1) *
              ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * w0 +
               (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * w1) =
              (((2 * (k : ℝ) + 1) / 4) * u0 - (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) + 1) / 4) * w0 - (3 / 4 : ℝ) * w1) := by
            intro b hb; rcases (Finset.mem_filter.mp hb).2 with ⟨hb3, hbp⟩
            unfold t2H t2U t2V; rw [h0]; simp [hb3, hbp, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega]; ring
          rw [Finset.sum_congr rfl hodd, Finset.sum_congr rfl heven, Finset.sum_const, Finset.sum_const,
              hcnt_odd, hcnt_even, nsmul_eq_mul, nsmul_eq_mul]
          unfold t2H t2U t2V; rw [h0]; simp; ring
        · rw [ite_eq_right h0]
          by_cases h1 : a.val = 1
          · rw [ite_eq_left h1, Finset.sum_eq_single (⟨2, by omega⟩ : Fin (2 * k + 3))]
            · unfold t2H t2U t2V; rw [h1]; simp; ring
            · intro b hb hne
              have hb3 : 3 ≤ b.val := by have := (Finset.mem_filter.mp hb).2; have : b.val ≠ 2 := fun h => hne (Fin.ext h); simp only [Fin.lt_def] at *; omega
              unfold t2H t2U t2V; rw [h1]; simp [show b.val ≠ 2 by omega]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.lt_def, h1]; omega⟩) h
          · rw [ite_eq_right h1]
            by_cases h2 : a.val = 2
            · rw [ite_eq_left h2]
              have hEq : Finset.univ.filter (fun b : Fin (2 * k + 3) => a < b) =
                  Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val) := by
                ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
              rw [hEq, hge3_split, Finset.sum_union hge3_dj]
              have hodd : ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val ∧ b.val % 2 = 1),
                  ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * u0 +
                   (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * u1) *
                  ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * w0 +
                   (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * w1) =
                  (((2 * (k : ℝ) + 1) / 4) * u0 - (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) + 1) / 4) * w0 - (3 / 4 : ℝ) * w1) := by
                intro b hb; rcases (Finset.mem_filter.mp hb).2 with ⟨hb3, hbp⟩
                unfold t2H t2U t2V; rw [h2]; simp [hb3, hbp]; ring
              have heven : ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * k + 3) => 3 ≤ b.val ∧ b.val % 2 = 0),
                  ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * u0 +
                   (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * u1) *
                  ((t2H k a.val b.val + ((2 * (k : ℝ) - 1) / 2) * t2U k a.val b.val) * w0 +
                   (t2V k a.val b.val + (3 / 2 : ℝ) * t2U k a.val b.val) * w1) =
                  (((2 * (k : ℝ) - 1) / 4) * u0 + (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) - 1) / 4) * w0 + (3 / 4 : ℝ) * w1) := by
                intro b hb; rcases (Finset.mem_filter.mp hb).2 with ⟨hb3, hbp⟩
                unfold t2H t2U t2V; rw [h2]; simp [hb3, hbp]; ring
              rw [Finset.sum_congr rfl hodd, Finset.sum_congr rfl heven, Finset.sum_const, Finset.sum_const,
                  hcnt_odd, hcnt_even, nsmul_eq_mul, nsmul_eq_mul]; ring
            · rw [ite_eq_right h2]
              have ha3 : 3 ≤ a.val := by omega
              by_cases hap : a.val % 2 = 1
              · rw [ite_eq_left hap]
                have ha1_lt : a.val + 1 < 2 * k + 3 := by have := a.isLt; omega
                rw [Finset.sum_eq_single (⟨a.val + 1, ha1_lt⟩ : Fin (2 * k + 3))]
                · unfold t2H t2U t2V
                  simp [h0, h1, h2, ha3, show (a.val - 3) / 2 = (a.val + 1 - 3) / 2 by omega]; ring
                · intro b hb hne
                  have hlt : a.val < b.val := (Finset.mem_filter.mp hb).2
                  have hne' : b.val ≠ a.val + 1 := fun h => hne (Fin.ext h)
                  unfold t2H t2U t2V
                  simp [h0, h1, h2, show ¬ (a.val - 3) / 2 = (b.val - 3) / 2 by omega]
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.lt_def]; omega⟩) h
              · rw [ite_eq_right hap]
                refine Finset.sum_eq_zero fun b hb => ?_
                have hlt : a.val < b.val := (Finset.mem_filter.mp hb).2
                unfold t2H t2U t2V
                simp [h0, h1, h2, show ¬ (a.val - 3) / 2 = (b.val - 3) / 2 by omega]
      rw [Finset.sum_congr rfl fun a _ => hsum_a a]
      have hsplit_a : (Finset.univ : Finset (Fin (2 * k + 3))) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} ∪ Finset.univ.filter (fun a => 3 ≤ a.val) := by
        ext a; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, true_and, Fin.ext_iff, true_iff]; omega
      have hdj_a : Disjoint ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * k + 3)))
          (Finset.univ.filter (fun a => 3 ≤ a.val)) :=
        Finset.disjoint_left.mpr fun a h1 h2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at h1 h2
          have hm1 := Nat.mod_le 1 (2 * k + 3); have hm2 := Nat.mod_le 2 (2 * k + 3)
          rcases h1 with rfl | rfl | rfl <;> (dsimp at h2; omega)
      let termA (a : Fin (2 * k + 3)) : ℝ :=
        if a.val = 0 then
          ((k : ℝ) ^ 2 / 4 * (u0 - u1) * (w0 - w1) + (k : ℝ) ^ 2 * u1 * w1) +
          (k : ℝ) * ((((2 * (k : ℝ) - 1) / 4) * u0 + (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) - 1) / 4) * w0 + (3 / 4 : ℝ) * w1) +
                     (((2 * (k : ℝ) + 1) / 4) * u0 - (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) + 1) / 4) * w0 - (3 / 4 : ℝ) * w1))
        else if a.val = 1 then (k : ℝ) ^ 2 / 4 * (u0 - u1) * (w0 - w1)
        else if a.val = 2 then
          (k : ℝ) * ((((2 * (k : ℝ) - 1) / 4) * u0 + (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) - 1) / 4) * w0 + (3 / 4 : ℝ) * w1) +
                     (((2 * (k : ℝ) + 1) / 4) * u0 - (3 / 4 : ℝ) * u1) * (((2 * (k : ℝ) + 1) / 4) * w0 - (3 / 4 : ℝ) * w1))
        else if a.val % 2 = 1 then (k : ℝ) ^ 2 * u0 * w0
        else 0
      change (∑ a : Fin (2 * k + 3), termA a) = _
      rw [hsplit_a, Finset.sum_union hdj_a, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff]),
          hge3_split, Finset.sum_union hge3_dj]
      have hrodd : (∑ a ∈ Finset.univ.filter (fun a : Fin (2 * k + 3) => 3 ≤ a.val ∧ a.val % 2 = 1), termA a) =
          (k : ℝ) * ((k : ℝ) ^ 2 * u0 * w0) := by
        have hpt : ∀ a ∈ Finset.univ.filter (fun a : Fin (2 * k + 3) => 3 ≤ a.val ∧ a.val % 2 = 1),
            termA a = (k : ℝ) ^ 2 * u0 * w0 := fun a ha => by
          rcases (Finset.mem_filter.mp ha).2 with ⟨h3, hp⟩
          dsimp only [termA]
          simp [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega, hp]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcnt_odd, nsmul_eq_mul]
      have hreven : (∑ a ∈ Finset.univ.filter (fun a : Fin (2 * k + 3) => 3 ≤ a.val ∧ a.val % 2 = 0), termA a) = 0 :=
        Finset.sum_eq_zero fun a ha => by
          rcases (Finset.mem_filter.mp ha).2 with ⟨h3, hp⟩
          dsimp only [termA]
          simp [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega, hp]
      rw [hrodd, hreven, add_zero]; dsimp only [termA]; simp; ring
    rw [hsum_eval] at hsum_cols
    have hc_cast : (c_scale : ℝ) = (D_factor (tripleFamilyPartition k 0) : ℝ) / S_sc ^ 2 := by
      dsimp only [c_scale, S_sc]; push_cast; rfl
    rw [hc_cast, div_mul_eq_mul_div, hsum_cols]
    simp only [Fin.sum_univ_two, W0_triple_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    change _ = _ * u0 * w0 + _ * u0 * w1 + (_ * u1 * w0 + _ * u1 * w1)
    push_cast; field_simp [hS_ne, hS2_ne]; ring
  -- Discriminant squeeze `S^2 < Q(k) < (S + 1)^2` for `S = 12 k^2 + 18 k - 3`!
  let Qk : ℤ := 144 * (k : ℤ) ^ 4 + 432 * (k : ℤ) ^ 3 + 264 * (k : ℤ) ^ 2 - 84 * (k : ℤ) + 9
  have hQk_nsq : ¬ IsSquare Qk := by
    rintro ⟨y0, hy0⟩
    set y : ℤ := |y0|
    have hy : y ^ 2 = Qk := by dsimp only [y]; rw [sq_abs, sq]; exact hy0.symm
    set S : ℤ := 12 * (k : ℤ) ^ 2 + 18 * (k : ℤ) - 3
    have hlo : S ^ 2 < y ^ 2 := by rw [hy]; dsimp only [S, Qk]; nlinarith
    have hhi : y ^ 2 < (S + 1) ^ 2 := by rw [hy]; dsimp only [S, Qk]; nlinarith
    have hS_pos : 0 < S := by dsimp only [S]; nlinarith
    have hy_nn : 0 ≤ y := abs_nonneg y0
    have h1 : S < y := by nlinarith
    have h2 : y < S + 1 := by nlinarith
    omega
  let q : ℚ := (k : ℚ) ^ 2 * ((k : ℚ) + 1) / 3
  have hq_pos : (0 : ℚ) < q := by
    have hk0 : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hΔ_eq :
      let M := W0_triple_mat k * G0_triple_mat k
      (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = q ^ 2 * (Qk : ℚ) := by
    simp only [W0_triple_mat, G0_triple_mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, q, Qk]
    push_cast; ring
  have hQk_pos : (0 : ℚ) < (Qk : ℚ) := by
    exact_mod_cast (show (0 : ℤ) < Qk by dsimp only [Qk]; nlinarith)
  have hΔpos :
      let M := W0_triple_mat k * G0_triple_mat k
      (0 : ℚ) < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    dsimp only at hΔ_eq ⊢; rw [hΔ_eq]; exact mul_pos (sq_pos_of_pos hq_pos) hQk_pos
  have hΔnsq :
      let M := W0_triple_mat k * G0_triple_mat k
      ¬ IsSquare ((M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) := by
    dsimp only at hΔ_eq ⊢; rw [hΔ_eq]
    apply not_isSquare_of_mul_sq (r := q⁻¹)
    have hqne : q ≠ 0 := ne_of_gt hq_pos
    have hsimp : (q⁻¹) ^ 2 * (q ^ 2 * (Qk : ℚ)) = (Qk : ℚ) := by field_simp [hqne]
    rw [hsimp]
    exact not_isSquare_rat_of_int hQk_nsq
  exact (exists_two_irrational_eigs_of_gram_weight (rhoAlt n (2 * k + 1)) (tripleFamilyPartition k 0)
    (Q0_triple k) v hvQ (W0_triple_mat k) (G0_triple_mat k) (triple_gram_m0 k) (G0_triple_mat_det_pos hk)
    c_scale hc_pos hGram hΔpos hΔnsq).2

end TripleMZero

/-! ## Section 5: Main Export of Theorem 2 (`thm:triple`) -/

/-- **Theorem 2 (`paper.tex` Theorem `thm:triple`)**:
1. For every `k >= 1` and `m >= 0`, `nu_{(3, 2^k, 1^m)}` has an irrational eigenvalue.
2. For `k = 1`, `m >= 1` (`n = 5 + m >= 6`) and `n ∉ {6, 13}`, two distinct irrational eigenvalues
   occur on `Λ³ V₀` (`Fix(projAlt (5 + m) 2)`).
3. For `k = 1` and `n = 5 + m ∈ {5, 6, 13}`, two distinct irrational eigenvalues occur on
   `Λ² V₀` (`Fix(projAlt (5 + m) 1)`). -/
theorem theorem_2_triple_irrational :
    (∀ k m : ℕ, 1 ≤ k → HasIrrationalEigenvalue (tripleFamilyPartition k m)) ∧
    (∀ m : ℕ, 1 ≤ m → 5 + m ≠ 6 → 5 + m ≠ 13 →
      ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
        (∃ w₁ : AltVec (5 + m) 3, w₁ ≠ 0 ∧ projAlt (5 + m) 2 w₁ = w₁ ∧
          evalRep (rhoAlt (5 + m) 3) (nu ℝ (tripleFamilyPartition 1 m)) w₁ = μ₁ • w₁) ∧
        (∃ w₂ : AltVec (5 + m) 3, w₂ ≠ 0 ∧ projAlt (5 + m) 2 w₂ = w₂ ∧
          evalRep (rhoAlt (5 + m) 3) (nu ℝ (tripleFamilyPartition 1 m)) w₂ = μ₂ • w₂)) ∧
    (∀ m : ℕ, (5 + m = 5 ∨ 5 + m = 6 ∨ 5 + m = 13) →
      ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
        (∃ w₁ : AltVec (3 + 2 * 1 + m) 2, w₁ ≠ 0 ∧ projAlt (3 + 2 * 1 + m) 1 w₁ = w₁ ∧
          evalRep (rhoAlt (3 + 2 * 1 + m) 2) (nu ℝ (tripleFamilyPartition 1 m)) w₁ = μ₁ • w₁) ∧
        (∃ w₂ : AltVec (3 + 2 * 1 + m) 2, w₂ ≠ 0 ∧ projAlt (3 + 2 * 1 + m) 1 w₂ = w₂ ∧
          evalRep (rhoAlt (3 + 2 * 1 + m) 2) (nu ℝ (tripleFamilyPartition 1 m)) w₂ = μ₂ • w₂)) := by
  refine ⟨?_, fun m hm h6 h13 => (triple_k1_alt3_irrational m hm h6 h13).1,
    fun m hmem => (triple_k1_alt2_irrational m hmem).1⟩
  intro k m hk
  cases m with
  | zero => exact triple_m0_irrational hk
  | succ m' => exact triple_mpos_irrational hk (Nat.succ_pos m')

end RSWShuffling
