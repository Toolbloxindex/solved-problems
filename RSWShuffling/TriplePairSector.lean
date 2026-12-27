module

public import RSWShuffling.SharedPlacement

@[expose] public section

/-!
# Triple-Family Pair Sector (`eq:T7`) and Single-Double `Λ³ V₀` Sector (`eq:U1`-`eq:U4`)

This file proves:
1. The unified reversal-odd `Λ² V₀` rank-two Gram-weight reduction (`eq:T7`) for
   `tripleFamilyPartition k m` (`k ≥ 1`, `m ≥ 0`, `n = 3 + 2k + m`), together with exact
   nonsquare discriminant certificates for all 10 pairs:
   `{(1,5), (1,6), (1,13), (2,20), (3,18), (3,52), (4,33), (5,78), (10,70), (33,418)}`.
2. The explicit `k = 1` (`n = 5 + m ≥ 6`, `n ∉ {6, 13}`) witness on reversal-odd `Λ³ V₀`
   (`eq:U1`-`eq:U4`), establishing two distinct irrational eigenvalues on `Λ³ V₀`.
-/

namespace RSWShuffling

open scoped BigOperators

/-! ## Section 2: Unified Reversal-Odd `Λ² V₀` (`eq:T7`) and the 10 Exceptional Discriminants -/

section TripleAlt2Sector

/-- Reversal-odd basis vector `g = P(1)` on `Λ² V₀`. -/
noncomputable def gAlt2 (n : ℕ) : AltVec n 2 :=
  projAlt n 1 (gM3 n 0 0 0)

/-- Unprojected reversal-odd polynomial `f = y*(C(x,2)+C(z,2)) + (x+z)*C(y,2)` on `Λ² ℝⁿ`. -/
noncomputable def fAlt2 (n : ℕ) : AltVec n 2 :=
  gM3 n 2 1 0 + gM3 n 0 1 2 + gM3 n 1 2 0 + gM3 n 0 2 1

/-- Normalized reversal-odd second basis vector `h = P(f) / ((n - 3)(n - 4))` on `Λ² V₀`. -/
noncomputable def hAlt2 (n : ℕ) : AltVec n 2 :=
  (1 / (((n : ℝ) - 3) * ((n : ℝ) - 4))) • projAlt n 1 (fAlt2 n)

lemma gM3_revAlt {n : ℕ} (_hn : 2 ≤ n) (a0 a1 a2 : ℕ) :
    revAlt n 2 (gM3 n a0 a1 a2) = -(gM3 n a2 a1 a0) := by
  funext S
  rw [revAlt_apply]
  have h2c : (2 : ℕ).choose 2 = 1 := by decide
  rw [h2c, pow_one, neg_one_mul]
  change -(gM3 n a0 a1 a2 (mapAltIdx (revPerm n) S)) = -(gM3 n a2 a1 a0 S)
  congr 1
  simp only [gM3_apply]
  rw [gapVec_mapAltIdx_revPerm S 0, gapVec_mapAltIdx_revPerm S 1, gapVec_mapAltIdx_revPerm S 2]
  have h0 : (0 : Fin 3).rev = 2 := by decide
  have h1 : (1 : Fin 3).rev = 1 := by decide
  have h2 : (2 : Fin 3).rev = 0 := by decide
  rw [h0, h1, h2]
  ring

lemma projRevAlt_gAlt2 {n : ℕ} (hn : 2 ≤ n) :
    projRevAlt n 1 (-1) (gAlt2 n) = gAlt2 n := by
  have hrev : revAlt n 2 (gM3 n 0 0 0) = -(gM3 n 0 0 0) := gM3_revAlt hn 0 0 0
  have h1 : projRevAlt n 1 (-1) (gM3 n 0 0 0) = gAlt2 n := by
    change projAlt n 1 ((1 / 2 : ℝ) • (gM3 n 0 0 0 + (-1 : ℝ) • revAlt n 2 (gM3 n 0 0 0))) = gAlt2 n
    rw [hrev]
    have hsm : (1 / 2 : ℝ) • (gM3 n 0 0 0 + (-1 : ℝ) • -gM3 n 0 0 0) = gM3 n 0 0 0 := by
      funext S; simp; ring
    rw [hsm]; rfl
  rw [← h1, projRevAlt_idem (by omega) (by norm_num)]

lemma projRevAlt_hAlt2 {n : ℕ} (hn : 2 ≤ n) :
    projRevAlt n 1 (-1) (hAlt2 n) = hAlt2 n := by
  have hrev : revAlt n 2 (fAlt2 n) = -(fAlt2 n) := by
    unfold fAlt2
    simp only [map_add, gM3_revAlt hn]
    funext S; simp; ring
  have h1 : projRevAlt n 1 (-1) (fAlt2 n) = projAlt n 1 (fAlt2 n) := by
    change projAlt n 1 ((1 / 2 : ℝ) • (fAlt2 n + (-1 : ℝ) • revAlt n 2 (fAlt2 n))) = projAlt n 1 (fAlt2 n)
    rw [hrev]
    have hsm : (1 / 2 : ℝ) • (fAlt2 n + (-1 : ℝ) • -fAlt2 n) = fAlt2 n := by
      funext S; simp; ring
    rw [hsm]
  unfold hAlt2
  rw [map_smul, ← h1, projRevAlt_idem (by omega) (by norm_num)]

/-- Key identity on `Λ² V₀`: `P(y) = -P(1) = -gAlt2 n`, because `y + 1 = j - i` is a gradient! -/
lemma projAlt_gM3_010 {n : ℕ} (hn : 2 ≤ n) :
    projAlt n 1 (gM3 n 0 1 0) = -(gAlt2 n) := by
  -- Show `gM3 n 0 1 0 + gM3 n 0 0 0` is in the image of `wedgeU n 1`!
  -- Specifically, `wedgeU n 1 (fun T => -(T.1.orderEmbOfFin T.2 0).val)` at `{i < j}` equals `j - i = y + 1`!
  let b : AltVec n 1 := fun T => ((T.1.orderEmbOfFin T.2 0).val : ℝ)
  have hgrad : gM3 n 0 1 0 + gM3 n 0 0 0 = wedgeU n 1 b := by
    funext S
    let e := S.1.orderEmbOfFin S.2
    have hlt : e 0 < e 1 := e.strictMono (by decide)
    have hS : S.1 = {e 0, e 1} := by
      ext x
      have hr := Finset.range_orderEmbOfFin S.1 S.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hx' : x ∈ Set.range e := by rw [hr]; exact hx
        rcases hx' with ⟨k, rfl⟩
        fin_cases k
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S.1 S.2 _
    have hLHS : (gM3 n 0 1 0 + gM3 n 0 0 0) S = ((e 1).val : ℝ) - ((e 0).val : ℝ) := by
      simp only [Pi.add_apply, gM3_apply, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.cast_one, one_mul, mul_one]
      have hg1 : gapVec S 1 = (e 1).val - (e 0).val - 1 := by
        unfold gapVec
        rw [dite_eq_right (by decide : (2 : ℕ) ≠ 0), dite_eq_right (by decide : (1 : Fin 3).val ≠ 0),
          dite_eq_right (by decide : (1 : Fin 3).val ≠ 2)]
        rfl
      rw [hg1]
      have hsub : (((e 1).val - (e 0).val - 1 : ℕ) : ℝ) = ((e 1).val : ℝ) - ((e 0).val : ℝ) - 1 := by
        have h1 : (e 0).val < (e 1).val := hlt
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub]; ring
    have hRHS : wedgeU n 1 b S = ((e 1).val : ℝ) - ((e 0).val : ℝ) := by
      have h0S : e 0 ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 0
      have h1S : e 1 ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 1
      change (∑ x : Fin n, if hx : x ∈ S.1 then
          insertSign (S.1.erase x) x * b ⟨S.1.erase x, by rw [Finset.card_erase_of_mem hx, S.2]⟩
        else 0) = ((e 1).val : ℝ) - ((e 0).val : ℝ)
      rw [Finset.sum_eq_add (e 0) (e 1) (ne_of_lt hlt)
        (fun x _ hne => by rw [dite_eq_right (by rw [hS]; simp [hne.1, hne.2])])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      rw [dite_eq_left h0S, dite_eq_left h1S]
      have he0 : S.1.erase (e 0) = {e 1} := by rw [hS, Finset.erase_insert (by simp [ne_of_lt hlt])]
      have he1 : S.1.erase (e 1) = {e 0} := by
        rw [hS, Finset.pair_comm, Finset.erase_insert (by simp [ne_of_gt hlt])]
      have hs0 : insertSign (S.1.erase (e 0)) (e 0) = 1 := by
        unfold insertSign; rw [he0]
        have : ({e 1} : Finset (Fin n)).filter (fun y => y < e 0) = ∅ := by
          ext y; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro rfl; exact not_lt.mpr (le_of_lt hlt)
        rw [this, Finset.card_empty, pow_zero]
      have hs1 : insertSign (S.1.erase (e 1)) (e 1) = -1 := by
        unfold insertSign; rw [he1]
        have : ({e 0} : Finset (Fin n)).filter (fun y => y < e 1) = {e 0} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; exact hlt
        rw [this, Finset.card_singleton, pow_one]
      have hb0 : b ⟨S.1.erase (e 0), by rw [Finset.card_erase_of_mem h0S, S.2]⟩ = ((e 1).val : ℝ) := by
        dsimp only [b]
        have hm := Finset.orderEmbOfFin_mem (S.1.erase (e 0)) (by rw [Finset.card_erase_of_mem h0S, S.2]) 0
        have hm' : (S.1.erase (e 0)).orderEmbOfFin (by rw [Finset.card_erase_of_mem h0S, S.2]) 0 ∈ ({e 1} : Finset (Fin n)) :=
          he0 ▸ hm
        rw [Finset.mem_singleton.mp hm']
      have hb1 : b ⟨S.1.erase (e 1), by rw [Finset.card_erase_of_mem h1S, S.2]⟩ = ((e 0).val : ℝ) := by
        dsimp only [b]
        have hm := Finset.orderEmbOfFin_mem (S.1.erase (e 1)) (by rw [Finset.card_erase_of_mem h1S, S.2]) 0
        have hm' : (S.1.erase (e 1)).orderEmbOfFin (by rw [Finset.card_erase_of_mem h1S, S.2]) 0 ∈ ({e 0} : Finset (Fin n)) :=
          he1 ▸ hm
        rw [Finset.mem_singleton.mp hm']
      rw [hs0, hs1, hb0, hb1]; ring
    rw [hLHS, hRHS]
  have hp := congrArg (projAlt n 1) hgrad
  rw [map_add, projAlt_wedgeU (by omega)] at hp
  have : projAlt n 1 (gM3 n 0 1 0) + gAlt2 n = 0 := hp
  funext S
  have hS := congrFun this S
  simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hS ⊢
  linarith

/-- Exact Gram matrix `G_2` of `(gAlt2 n, hAlt2 n)` in `eq:T7` for all `n ≥ 5`. -/
def G2_mat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let nq : ℚ := n
  let pref : ℚ := (nq - 1) * (nq - 2) / 6
  let C : ℚ := (nq - 3) * (nq - 4)
  !![pref, pref * (nq - 5) / 30;
     pref * (nq - 5) / 30, pref * (7 * nq ^ 4 - 50 * nq ^ 3 + 263 * nq ^ 2 - 856 * nq + 840) / (2520 * C)]

/-- Exact weight matrix `W_2` in `eq:T7`. -/
def W2_mat (k n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let kq : ℚ := k
  let nq : ℚ := n
  !![nq * (nq - 1) / 8 + kq * (nq ^ 2 - 2 * nq + 3) / 36, kq / 2;
     kq / 2, 3 * kq]

lemma G2_mat_det_pos {n : ℕ} (hn : 5 ≤ n) :
    (0 : ℚ) < G2_mat n 0 0 * G2_mat n 1 1 - G2_mat n 0 1 * G2_mat n 1 0 := by
  have hn' : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < (n : ℚ) - 2 := by linarith
  have h3 : (0 : ℚ) < (n : ℚ) - 3 := by linarith
  have h4 : (0 : ℚ) < (n : ℚ) - 4 := by linarith
  have hC : (0 : ℚ) < ((n : ℚ) - 3) * ((n : ℚ) - 4) := mul_pos h3 h4
  have hfac : G2_mat n 0 0 * G2_mat n 1 1 - G2_mat n 0 1 * G2_mat n 1 0 =
      ((n : ℚ) - 1) ^ 2 * ((n : ℚ) - 2) ^ 2 * (n : ℚ) * ((n : ℚ) + 1) *
        (7 * (n : ℚ) ^ 2 - 11 * (n : ℚ) - 50) / (151200 * (((n : ℚ) - 3) * ((n : ℚ) - 4))) := by
    simp only [G2_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hCne : ((n : ℚ) - 3) * ((n : ℚ) - 4) ≠ 0 := ne_of_gt hC
    field_simp [hCne]; ring
  rw [hfac]
  have hquad : (0 : ℚ) < 7 * (n : ℚ) ^ 2 - 11 * (n : ℚ) - 50 := by nlinarith
  have hnum : (0 : ℚ) < ((n : ℚ) - 1) ^ 2 * ((n : ℚ) - 2) ^ 2 * (n : ℚ) * ((n : ℚ) + 1) *
      (7 * (n : ℚ) ^ 2 - 11 * (n : ℚ) - 50) := by positivity
  exact div_pos hnum (by positivity)

lemma vecDot_gAlt2_gAlt2 {n : ℕ} (hn : 5 ≤ n) :
    vecDot (gAlt2 n) (gAlt2 n) = (G2_mat n 0 0 : ℝ) := by
  unfold gAlt2
  rw [vecDot_projAlt_projAlt (by omega), iotaU_gM3 (by omega), vecDot_sub_left, vecDot_sub_right,
    vecDot_sub_right, vecDot_gM3 (by omega), vecDot_gM2 (by omega), vecDot_gM2 (by omega),
    vecDot_gM2 (by omega), vecDot_gM2 (by omega)]
  simp only [min_self, Nat.min_eq_left (Nat.zero_le _), Nat.min_eq_right (Nat.zero_le _),
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  rw [choose_cast_2 (by omega), choose_cast_3 (by omega)]
  simp only [G2_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
  push_cast
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hnne]; ring

lemma vecDot_gAlt2_hAlt2 {n : ℕ} (hn : 5 ≤ n) :
    vecDot (gAlt2 n) (hAlt2 n) = (G2_mat n 0 1 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  unfold gAlt2 hAlt2
  rw [vecDot_smul_right, vecDot_projAlt_projAlt hn1]
  have hraw : vecDot (gM3 n 0 0 0) (fAlt2 n) = 4 * (n.choose 5 : ℝ) := by
    unfold fAlt2
    simp only [vecDot_add_right, vecDot_gM3 hn2]
    norm_num [Finset.sum_range_succ, Nat.choose]; ring
  have hiota_f : iotaU n 1 (fAlt2 n) =
      (2 : ℝ) • gM2 n 4 0 + gM2 n 3 1 - gM2 n 1 3 - (2 : ℝ) • gM2 n 0 4 := by
    unfold fAlt2
    simp only [map_add, iotaU_gM3 hn2]
    funext T; simp; ring
  have hiota : vecDot (iotaU n 1 (gM3 n 0 0 0)) (iotaU n 1 (fAlt2 n)) =
      20 * (n.choose 5 : ℝ) + 20 * (n.choose 6 : ℝ) := by
    rw [iotaU_gM3 hn2, hiota_f]
    simp only [vecDot_sub_left, vecDot_sub_right, vecDot_add_right, vecDot_smul_right, vecDot_gM2 hn1]
    norm_num [Finset.sum_range_succ, Nat.choose]; ring
  rw [hraw, hiota, choose_cast_5 hn, choose_cast_6 hn]
  simp only [G2_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := by linarith
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have h4 : (n : ℝ) - 4 ≠ 0 := by linarith
  field_simp [hnne, h3, h4]; ring

lemma vecDot_hAlt2_hAlt2 {n : ℕ} (hn : 5 ≤ n) :
    vecDot (hAlt2 n) (hAlt2 n) = (G2_mat n 1 1 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  unfold hAlt2
  rw [vecDot_smul_left, vecDot_smul_right, vecDot_projAlt_projAlt hn1]
  have hraw : vecDot (fAlt2 n) (fAlt2 n) =
      4 * (n.choose 5 : ℝ) + 50 * (n.choose 6 : ℝ) + 142 * (n.choose 7 : ℝ) + 112 * (n.choose 8 : ℝ) := by
    unfold fAlt2
    simp only [vecDot_add_left, vecDot_add_right, vecDot_gM3 hn2]
    norm_num [Finset.sum_range_succ, Nat.choose]; ring
  have hiota_f : iotaU n 1 (fAlt2 n) =
      (2 : ℝ) • gM2 n 4 0 + gM2 n 3 1 - gM2 n 1 3 - (2 : ℝ) • gM2 n 0 4 := by
    unfold fAlt2
    simp only [map_add, iotaU_gM3 hn2]
    funext T; simp; ring
  have hiota : vecDot (iotaU n 1 (fAlt2 n)) (iotaU n 1 (fAlt2 n)) =
      10 * (n.choose 5 : ℝ) + 220 * (n.choose 6 : ℝ) + 1050 * (n.choose 7 : ℝ) +
        1680 * (n.choose 8 : ℝ) + 840 * (n.choose 9 : ℝ) := by
    rw [hiota_f]
    simp only [vecDot_sub_left, vecDot_sub_right, vecDot_add_left, vecDot_add_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_gM2 hn1]
    norm_num [Finset.sum_range_succ, Nat.choose]; ring
  rw [hraw, hiota, choose_cast_5 hn, choose_cast_6 hn, choose_cast_7 hn, choose_cast_8 hn, choose_cast_9 hn]
  simp only [G2_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one]
  push_cast
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := by linarith
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have h4 : (n : ℝ) - 4 ≠ 0 := by linarith
  field_simp [hnne, h3, h4]; ring

/-- Helper: `prodFactCompl` for `tripleFamilyPartition k m` when `B` omits `d` doubles (and maybe the triple). -/
lemma prodFactCompl_tripleFamily (k m : ℕ) (B : Finset (Fin (3 :: (List.replicate k 2 ++ List.replicate m 1)).length)) :
    let L := 3 :: (List.replicate k 2 ++ List.replicate m 1)
    let hasTriple : ℕ := if (⟨0, by simp [L]⟩ : Fin L.length) ∈ B then 0 else 1
    let numDoublesInB : ℕ := (B.filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card
    prodFactCompl L B = 6 ^ hasTriple * 2 ^ (k - numDoublesInB) := by
  intro L hasTriple numDoublesInB
  unfold prodFactCompl
  let S_t : Finset (Fin L.length) := (Finset.univ \ B).filter (fun b => b.val = 0)
  let S_d : Finset (Fin L.length) := (Finset.univ \ B).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)
  let S_s : Finset (Fin L.length) := (Finset.univ \ B).filter (fun b => k < b.val)
  have hun : Finset.univ \ B = S_t ∪ S_d ∪ S_s := by
    ext b; simp only [S_t, S_d, S_s, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      by_cases h0 : b.val = 0
      · exact Or.inl (Or.inl ⟨hb, h0⟩)
      · by_cases hk : b.val ≤ k
        · exact Or.inl (Or.inr ⟨hb, by omega, hk⟩)
        · exact Or.inr ⟨hb, by omega⟩
    · rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | ⟨hb, _⟩) <;> exact hb
  have hd1 : Disjoint S_t S_d := Finset.disjoint_left.mpr fun b h1 h2 => by
    simp only [S_t, S_d, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (S_t ∪ S_d) S_s := Finset.disjoint_left.mpr fun b h1 h2 => by
    simp only [S_t, S_d, S_s, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  rw [hun, Finset.prod_union hd2, Finset.prod_union hd1]
  have hget : ∀ b : Fin L.length,
      L[b.val] = if b.val = 0 then 3 else if b.val ≤ k then 2 else 1 := by
    intro ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ u =>
        simp only [L, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hu : u < k
        · rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate, ite_eq_left (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, ite_eq_right (by omega)]
  have hPt : (∏ b ∈ S_t, (L[b.val]).factorial) = 6 ^ hasTriple := by
    by_cases h0 : (⟨0, by simp [L]⟩ : Fin L.length) ∈ B
    · have hemp : S_t = ∅ := by
        ext b; simp only [S_t, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hnb, hv0⟩; exact hnb (by rw [show b = ⟨0, by simp [L]⟩ from Fin.ext hv0]; exact h0)
      rw [hemp, Finset.prod_empty]
      dsimp only [hasTriple]; rw [ite_eq_left h0, pow_zero]
    · have hsing : S_t = {⟨0, by simp [L]⟩} := by
        ext b; simp only [S_t, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun h => h.2, fun h => ⟨fun hm => h0 (by rw [show (⟨0, by simp [L]⟩ : Fin L.length) = b from Fin.ext h.symm]; exact hm), h⟩⟩
      rw [hsing, Finset.prod_singleton]
      dsimp only [hasTriple]; rw [ite_eq_right h0, pow_one]; rfl
  have hPd : (∏ b ∈ S_d, (L[b.val]).factorial) = 2 ^ (k - numDoublesInB) := by
    have hval : ∀ b ∈ S_d, (L[b.val]).factorial = 2 := fun b hb => by
      have h := (Finset.mem_filter.mp hb).2
      rw [hget b, ite_eq_right (by omega), ite_eq_left h.2]; rfl
    rw [Finset.prod_congr rfl hval, Finset.prod_const]
    congr 1
    have htot : (Finset.univ.filter (fun b : Fin L.length => 1 ≤ b.val ∧ b.val ≤ k)).card = k := by
      have hLlen : L.length = 1 + k + m := by simp [L]; omega
      have hbij : (Finset.univ.filter (fun b : Fin L.length => 1 ≤ b.val ∧ b.val ≤ k)).card =
          (Finset.Icc 1 k).card := by
        refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
        · intro b hb; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hb).2
        · intro _ _ _ _ h; exact Fin.ext h
        · intro v hv
          have hv' := Finset.mem_Icc.mp hv
          exact ⟨⟨v, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩, rfl⟩
      rw [hbij, Nat.card_Icc]; omega
    have hsplit : Finset.univ.filter (fun b : Fin L.length => 1 ≤ b.val ∧ b.val ≤ k) =
        S_d ∪ B.filter (fun b => 1 ≤ b.val ∧ b.val ≤ k) := by
      ext b; simp only [S_d, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hdd : Disjoint S_d (B.filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)) :=
      Finset.disjoint_left.mpr fun b h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [hsplit, Finset.card_union_of_disjoint hdd] at htot
    change S_d.card + numDoublesInB = k at htot; omega
  have hPs : (∏ b ∈ S_s, (L[b.val]).factorial) = 1 := by
    refine Finset.prod_eq_one fun b hb => ?_
    have h := (Finset.mem_filter.mp hb).2
    rw [hget b, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  rw [hPt, hPd, hPs, mul_one]

def tripleBlkIdx (k v : ℕ) : ℕ :=
  if v < 3 then 0 else if v < 3 + 2 * k then 1 + (v - 3) / 2 else 1 + k + (v - 3 - 2 * k)

def tripleRnkIdx (k v : ℕ) : ℕ :=
  if v < 3 then v else if v < 3 + 2 * k then (v - 3) % 2 else 0

noncomputable def tripleAlt2Coeff (k m : ℕ) (A : AltIdx (3 + 2 * k + m) 2) : ℝ × ℝ :=
  let n := 3 + 2 * k + m
  let b1 := tripleBlkIdx k (A.1.orderEmbOfFin A.2 0).val
  let b2 := tripleBlkIdx k (A.1.orderEmbOfFin A.2 1).val
  let r1 := tripleRnkIdx k (A.1.orderEmbOfFin A.2 0).val
  let r2 := tripleRnkIdx k (A.1.orderEmbOfFin A.2 1).val
  if b1 = 0 ∧ b2 = 0 then
    if r1 = 0 ∧ r2 = 2 then (-1 / 2, 0) else (((n : ℝ) - 1) / 4, 0)
  else if b1 = 0 ∧ 1 ≤ b2 ∧ b2 ≤ k then
    if r1 = 0 ∧ r2 = 0 then (0, 1 / 2)
    else if r1 = 0 ∧ r2 = 1 then (-1 / 2, -1 / 2)
    else if r1 = 1 ∧ r2 = 0 then (0, -1)
    else if r1 = 1 ∧ r2 = 1 then (0, 1)
    else if r1 = 2 ∧ r2 = 0 then (1 / 2, 1 / 2)
    else (0, -1 / 2)
  else if b1 = 0 ∧ k < b2 then
    if r1 = 0 then (-1 / 4, 0) else if r1 = 1 then (0, 0) else (1 / 4, 0)
  else if 1 ≤ b1 ∧ b1 ≤ k ∧ b2 = b1 then
    (((n : ℝ) - 2) / 6, 0)
  else if 1 ≤ b1 ∧ b1 ≤ k ∧ 1 ≤ b2 ∧ b2 ≤ k ∧ b1 ≠ b2 then
    if r1 = 0 ∧ r2 = 1 then (-1 / 3, 0)
    else if r1 = 1 ∧ r2 = 0 then (1 / 3, 0)
    else (0, 0)
  else if 1 ≤ b1 ∧ b1 ≤ k ∧ k < b2 then
    if r1 = 0 then (-1 / 6, 0) else (1 / 6, 0)
  else (0, 0)

lemma triple_alt2_coeff_sums (k m : ℕ) (hk : 1 ≤ k) :
    let n := 3 + 2 * k + m
    (∑ A : AltIdx n 2, (tripleAlt2Coeff k m A).1 * (tripleAlt2Coeff k m A).1) = (W2_mat k n 0 0 : ℝ) ∧
    (∑ A : AltIdx n 2, (tripleAlt2Coeff k m A).1 * (tripleAlt2Coeff k m A).2) = (W2_mat k n 0 1 : ℝ) ∧
    (∑ A : AltIdx n 2, (tripleAlt2Coeff k m A).2 * (tripleAlt2Coeff k m A).2) = (W2_mat k n 1 1 : ℝ) := by
  intro n
  have ha0_pair : ∀ p : PairIdx n, ((pairIdxEquivAltIdx2 n p).1.orderEmbOfFin (pairIdxEquivAltIdx2 n p).2 0) = p.1.1 := by
    intro p; exact congrArg (fun q : PairIdx n => q.1.1) ((pairIdxEquivAltIdx2 n).left_inv p)
  have ha1_pair : ∀ p : PairIdx n, ((pairIdxEquivAltIdx2 n p).1.orderEmbOfFin (pairIdxEquivAltIdx2 n p).2 1) = p.1.2 := by
    intro p; exact congrArg (fun q : PairIdx n => q.1.2) ((pairIdxEquivAltIdx2 n).left_inv p)
  let cPair (p : PairIdx n) : ℝ × ℝ := tripleAlt2Coeff k m (pairIdxEquivAltIdx2 n p)
  have hsum_eq : ∀ f : ℝ × ℝ → ℝ, (∑ A : AltIdx n 2, f (tripleAlt2Coeff k m A)) = ∑ p : PairIdx n, f (cPair p) := fun f =>
    (Fintype.sum_equiv (pairIdxEquivAltIdx2 n) (fun p => f (cPair p)) (fun A => f (tripleAlt2Coeff k m A)) (fun _ => rfl)).symm
  let P_tt := Finset.univ.filter (fun p : PairIdx n => p.1.1.val < 3 ∧ p.1.2.val < 3)
  let P_td := Finset.univ.filter (fun p : PairIdx n => p.1.1.val < 3 ∧ 3 ≤ p.1.2.val ∧ p.1.2.val < 3 + 2 * k)
  let P_ts := Finset.univ.filter (fun p : PairIdx n => p.1.1.val < 3 ∧ 3 + 2 * k ≤ p.1.2.val)
  let P_dsame := Finset.univ.filter (fun p : PairIdx n =>
    3 ≤ p.1.1.val ∧ p.1.2.val < 3 + 2 * k ∧ (p.1.1.val - 3) / 2 = (p.1.2.val - 3) / 2)
  let P_ddiff := Finset.univ.filter (fun p : PairIdx n =>
    3 ≤ p.1.1.val ∧ p.1.2.val < 3 + 2 * k ∧ (p.1.1.val - 3) / 2 ≠ (p.1.2.val - 3) / 2)
  let P_ds := Finset.univ.filter (fun p : PairIdx n =>
    3 ≤ p.1.1.val ∧ p.1.1.val < 3 + 2 * k ∧ 3 + 2 * k ≤ p.1.2.val)
  let P_ss := Finset.univ.filter (fun p : PairIdx n => 3 + 2 * k ≤ p.1.1.val)
  have hP_split : ∀ F : PairIdx n → ℝ,
      (∑ p : PairIdx n, F p) =
        (∑ p ∈ P_tt, F p) + (∑ p ∈ P_td, F p) + (∑ p ∈ P_ts, F p) +
        (∑ p ∈ P_dsame, F p) + (∑ p ∈ P_ddiff, F p) + (∑ p ∈ P_ds, F p) + (∑ p ∈ P_ss, F p) := by
    intro F
    have hdisj : ∀ (S₁ S₂ : Finset (PairIdx n)), (∀ p, p ∈ S₁ → p ∉ S₂) → Disjoint S₁ S₂ :=
      fun _ _ h => Finset.disjoint_left.mpr h
    have hun : (Finset.univ : Finset (PairIdx n)) = P_tt ∪ P_td ∪ P_ts ∪ P_dsame ∪ P_ddiff ∪ P_ds ∪ P_ss := by
      ext p; have hlt : p.1.1.val < p.1.2.val := p.2
      simp only [P_tt, P_td, P_ts, P_dsame, P_ddiff, P_ds, P_ss, Finset.mem_univ, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      omega
    rw [← Finset.sum_union (hdisj _ _ (by intro p h1 h2; simp only [P_tt, P_td, Finset.mem_filter] at h1 h2; omega)),
      ← Finset.sum_union (hdisj _ _ (by intro p h1 h2; simp only [P_tt, P_td, P_ts, Finset.mem_union, Finset.mem_filter] at h1 h2; omega)),
      ← Finset.sum_union (hdisj _ _ (by intro p h1 h2; simp only [P_tt, P_td, P_ts, P_dsame, Finset.mem_union, Finset.mem_filter] at h1 h2; omega)),
      ← Finset.sum_union (hdisj _ _ (by intro p h1 h2; simp only [P_tt, P_td, P_ts, P_dsame, P_ddiff, Finset.mem_union, Finset.mem_filter] at h1 h2; omega)),
      ← Finset.sum_union (hdisj _ _ (by intro p h1 h2; simp only [P_tt, P_td, P_ts, P_dsame, P_ddiff, P_ds, Finset.mem_union, Finset.mem_filter] at h1 h2; omega)),
      ← Finset.sum_union (hdisj _ _ (by intro p h1 h2; simp only [P_tt, P_td, P_ts, P_dsame, P_ddiff, P_ds, P_ss, Finset.mem_union, Finset.mem_filter] at h1 h2; omega)),
      ← hun]
  have hsum_class : ∀ (g : ℝ × ℝ → ℝ), g (0, 0) = 0 →
      (∑ p : PairIdx n, g (cPair p)) =
        (2 * g (((n : ℝ) - 1) / 4, 0) + g (-1 / 2, 0)) +
        (k : ℝ) * (g (0, 1 / 2) + g (-1 / 2, -1 / 2) + g (0, -1) + g (0, 1) + g (1 / 2, 1 / 2) + g (0, -1 / 2)) +
        (m : ℝ) * (g (-1 / 4, 0) + g (1 / 4, 0)) +
        (k : ℝ) * g (((n : ℝ) - 2) / 6, 0) +
        ((k.choose 2 : ℕ) : ℝ) * (g (-1 / 3, 0) + g (1 / 3, 0)) +
        ((k * m : ℕ) : ℝ) * (g (-1 / 6, 0) + g (1 / 6, 0)) := by
    intro g hg0
    rw [hP_split]
    -- 1. P_tt
    have h1 : (∑ p ∈ P_tt, g (cPair p)) = 2 * g (((n : ℝ) - 1) / 4, 0) + g (-1 / 2, 0) := by
      let p01 : PairIdx n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
      let p02 : PairIdx n := ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩
      let p12 : PairIdx n := ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩
      have hset : P_tt = {p01, p02, p12} := by
        ext p; have hlt : p.1.1.val < p.1.2.val := p.2
        simp only [P_tt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, p01, p02, p12]
        omega
      have hne1 : p01 ≠ p02 := by intro h; have := congrArg (fun q : PairIdx n => q.1.2.val) h; simp [p01, p02] at this
      have hne2 : p01 ≠ p12 := by intro h; have := congrArg (fun q : PairIdx n => q.1.1.val) h; simp [p01, p12] at this
      have hne3 : p02 ≠ p12 := by intro h; have := congrArg (fun q : PairIdx n => q.1.1.val) h; simp [p02, p12] at this
      rw [hset, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
      have hc01 : cPair p01 = (((n : ℝ) - 1) / 4, 0) := by
        dsimp only [cPair, tripleAlt2Coeff]; rw [ha0_pair, ha1_pair]; simp [p01, tripleBlkIdx, tripleRnkIdx, n]
      have hc02 : cPair p02 = (-1 / 2, 0) := by
        dsimp only [cPair, tripleAlt2Coeff]; rw [ha0_pair, ha1_pair]; simp [p02, tripleBlkIdx, tripleRnkIdx]
      have hc12 : cPair p12 = (((n : ℝ) - 1) / 4, 0) := by
        dsimp only [cPair, tripleAlt2Coeff]; rw [ha0_pair, ha1_pair]; simp [p12, tripleBlkIdx, tripleRnkIdx, n]
      rw [hc01, hc02, hc12]; ring
    -- 2. P_td
    have h2 : (∑ p ∈ P_td, g (cPair p)) =
        (k : ℝ) * (g (0, 1 / 2) + g (-1 / 2, -1 / 2) + g (0, -1) + g (0, 1) + g (1 / 2, 1 / 2) + g (0, -1 / 2)) := by
      have hbij : (∑ p ∈ P_td, g (cPair p)) =
          ∑ d : Fin k, ∑ r1 : Fin 3, ∑ r2 : Fin 2,
            g (cPair ⟨(⟨r1.val, by omega⟩, ⟨3 + 2 * d.val + r2.val, by omega⟩), by simp [Fin.lt_def]; omega⟩) := by
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun p hp =>
            ((⟨(p.1.2.val - 3) / 2, by have := (Finset.mem_filter.mp hp).2; omega⟩,
              ⟨p.1.1.val, (Finset.mem_filter.mp hp).2.1⟩),
             ⟨(p.1.2.val - 3) % 2, Nat.mod_lt _ (by omega)⟩)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have e1 := congrArg (fun x => x.1.1.val) heq
          have e2 := congrArg (fun x => x.1.2.val) heq
          have e3 := congrArg (fun x => x.2.val) heq
          dsimp only at e1 e2 e3
          exact Subtype.ext (Prod.ext (Fin.ext e2) (Fin.ext (by omega)))
        · intro ⟨⟨d, r1⟩, r2⟩ _
          have hd := d.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
          refine ⟨⟨(⟨r1.val, by omega⟩, ⟨3 + 2 * d.val + r2.val, by omega⟩), by simp [Fin.lt_def]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
          exact Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)) (Fin.ext (by dsimp; omega))
        · intro p hp
          have h1 := (Finset.mem_filter.mp hp).2
          congr 2; exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
      rw [hbij]
      have hinner : ∀ d : Fin k, (∑ r1 : Fin 3, ∑ r2 : Fin 2,
          g (cPair ⟨(⟨r1.val, by omega⟩, ⟨3 + 2 * d.val + r2.val, by omega⟩), by simp [Fin.lt_def]; omega⟩)) =
          g (0, 1 / 2) + g (-1 / 2, -1 / 2) + g (0, -1) + g (0, 1) + g (1 / 2, 1 / 2) + g (0, -1 / 2) := by
        intro d
        have hd := d.isLt
        rw [Fin.sum_univ_three]
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two]
        have heval : ∀ (r1 : ℕ) (hr1 : r1 < 3) (r2 : ℕ) (hr2 : r2 < 2),
            cPair ⟨(⟨r1, by omega⟩, ⟨3 + 2 * d.val + r2, by omega⟩), by simp [Fin.lt_def]; omega⟩ =
            if r1 = 0 ∧ r2 = 0 then (0, 1 / 2)
            else if r1 = 0 ∧ r2 = 1 then (-1 / 2, -1 / 2)
            else if r1 = 1 ∧ r2 = 0 then (0, -1)
            else if r1 = 1 ∧ r2 = 1 then (0, 1)
            else if r1 = 2 ∧ r2 = 0 then (1 / 2, 1 / 2)
            else (0, -1 / 2) := by
          intro r1 hr1 r2 hr2
          dsimp only [cPair, tripleAlt2Coeff]
          rw [ha0_pair, ha1_pair]
          have hb1 : tripleBlkIdx k r1 = 0 := by unfold tripleBlkIdx; rw [ite_eq_left hr1]
          have hb2 : tripleBlkIdx k (3 + 2 * d.val + r2) = 1 + d.val := by
            unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          have hrk1 : tripleRnkIdx k r1 = r1 := by unfold tripleRnkIdx; rw [ite_eq_left hr1]
          have hrk2 : tripleRnkIdx k (3 + 2 * d.val + r2) = r2 := by
            unfold tripleRnkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          dsimp only
          rw [hb1, hb2, hrk1, hrk2, ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [heval 0 (by omega) 0 (by omega), heval 0 (by omega) 1 (by omega),
          heval 1 (by omega) 0 (by omega), heval 1 (by omega) 1 (by omega),
          heval 2 (by omega) 0 (by omega), heval 2 (by omega) 1 (by omega)]
        norm_num; ring
      rw [Finset.sum_congr rfl fun d _ => hinner d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- 3. P_ts
    have h3 : (∑ p ∈ P_ts, g (cPair p)) = (m : ℝ) * (g (-1 / 4, 0) + g (1 / 4, 0)) := by
      have hbij : (∑ p ∈ P_ts, g (cPair p)) =
          ∑ s : Fin m, ∑ r1 : Fin 3,
            g (cPair ⟨(⟨r1.val, by omega⟩, ⟨3 + 2 * k + s.val, by omega⟩), by simp [Fin.lt_def]; omega⟩) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p hp =>
            (⟨p.1.2.val - (3 + 2 * k), by have := (Finset.mem_filter.mp hp).2; omega⟩,
             ⟨p.1.1.val, (Finset.mem_filter.mp hp).2.1⟩)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have e1 := congrArg (fun x => x.1.val) heq
          have e2 := congrArg (fun x => x.2.val) heq
          dsimp only at e1 e2
          exact Subtype.ext (Prod.ext (Fin.ext e2) (Fin.ext (by omega)))
        · intro ⟨s, r1⟩ _
          have hs := s.isLt; have hr1 := r1.isLt
          refine ⟨⟨(⟨r1.val, by omega⟩, ⟨3 + 2 * k + s.val, by omega⟩), by simp [Fin.lt_def]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)
        · intro p hp
          have h1 := (Finset.mem_filter.mp hp).2
          congr 2; exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
      rw [hbij]
      have hinner : ∀ s : Fin m, (∑ r1 : Fin 3,
          g (cPair ⟨(⟨r1.val, by omega⟩, ⟨3 + 2 * k + s.val, by omega⟩), by simp [Fin.lt_def]; omega⟩)) =
          g (-1 / 4, 0) + g (1 / 4, 0) := by
        intro s
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        have heval : ∀ (r1 : ℕ) (hr1 : r1 < 3),
            cPair ⟨(⟨r1, by omega⟩, ⟨3 + 2 * k + s.val, by omega⟩), by simp [Fin.lt_def]; omega⟩ =
            if r1 = 0 then (-1 / 4, 0) else if r1 = 1 then (0, 0) else (1 / 4, 0) := by
          intro r1 hr1
          dsimp only [cPair, tripleAlt2Coeff]
          rw [ha0_pair, ha1_pair]
          have hb1 : tripleBlkIdx k r1 = 0 := by unfold tripleBlkIdx; rw [ite_eq_left hr1]
          have hb2 : tripleBlkIdx k (3 + 2 * k + s.val) = 1 + k + s.val := by
            unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          have hrk1 : tripleRnkIdx k r1 = r1 := by unfold tripleRnkIdx; rw [ite_eq_left hr1]
          dsimp only
          rw [hb1, hb2, hrk1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [heval 0 (by omega), heval 1 (by omega), heval 2 (by omega)]
        simp [hg0]
      rw [Finset.sum_congr rfl fun s _ => hinner s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- 4. P_dsame
    have h4 : (∑ p ∈ P_dsame, g (cPair p)) = (k : ℝ) * g (((n : ℝ) - 2) / 6, 0) := by
      have hbij : (∑ p ∈ P_dsame, g (cPair p)) =
          ∑ d : Fin k, g (cPair ⟨(⟨3 + 2 * d.val, by omega⟩, ⟨3 + 2 * d.val + 1, by omega⟩), by simp [Fin.lt_def]⟩) := by
        refine Finset.sum_bij (fun p hp =>
            ⟨(p.1.1.val - 3) / 2, by have := (Finset.mem_filter.mp hp).2; have := p.2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have hlt1 : p₁.1.1.val < p₁.1.2.val := p₁.2
          have hlt2 : p₂.1.1.val < p₂.1.2.val := p₂.2
          have e := congrArg Fin.val heq; dsimp only at e
          exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        · intro d _
          have hd := d.isLt
          refine ⟨⟨(⟨3 + 2 * d.val, by omega⟩, ⟨3 + 2 * d.val + 1, by omega⟩), by simp [Fin.lt_def]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro p hp
          have h1 := (Finset.mem_filter.mp hp).2; have hlt : p.1.1.val < p.1.2.val := p.2
          congr 2; exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      rw [hbij]
      have heval : ∀ d : Fin k,
          cPair ⟨(⟨3 + 2 * d.val, by omega⟩, ⟨3 + 2 * d.val + 1, by omega⟩), by simp [Fin.lt_def]⟩ =
          (((n : ℝ) - 2) / 6, 0) := by
        intro d
        have hd := d.isLt
        dsimp only [cPair, tripleAlt2Coeff]
        rw [ha0_pair, ha1_pair]
        have hb1 : tripleBlkIdx k (3 + 2 * d.val) = 1 + d.val := by
          unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        have hb2 : tripleBlkIdx k (3 + 2 * d.val + 1) = 1 + d.val := by
          unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        dsimp only
        rw [hb1, hb2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [Finset.sum_congr rfl fun d _ => by rw [heval d], Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- 5. P_ddiff
    have h5 : (∑ p ∈ P_ddiff, g (cPair p)) = ((k.choose 2 : ℕ) : ℝ) * (g (-1 / 3, 0) + g (1 / 3, 0)) := by
      have hbij : (∑ p ∈ P_ddiff, g (cPair p)) =
          ∑ dd : PairIdx k, ∑ r1 : Fin 2, ∑ r2 : Fin 2,
            g (cPair ⟨(⟨3 + 2 * dd.1.1.val + r1.val, by omega⟩, ⟨3 + 2 * dd.1.2.val + r2.val, by omega⟩),
              by simp [Fin.lt_def]; have : dd.1.1.val < dd.1.2.val := dd.2; omega⟩) := by
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun p hp =>
            ((⟨(⟨(p.1.1.val - 3) / 2, by have := (Finset.mem_filter.mp hp).2; have := p.2; omega⟩,
                ⟨(p.1.2.val - 3) / 2, by have := (Finset.mem_filter.mp hp).2; omega⟩),
              by simp [Fin.lt_def]; have := (Finset.mem_filter.mp hp).2; have := p.2; omega⟩,
              ⟨(p.1.1.val - 3) % 2, Nat.mod_lt _ (by omega)⟩),
             ⟨(p.1.2.val - 3) % 2, Nat.mod_lt _ (by omega)⟩)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have e1 := congrArg (fun x => x.1.1.1.1.val) heq
          have e2 := congrArg (fun x => x.1.1.1.2.val) heq
          have e3 := congrArg (fun x => x.1.2.val) heq
          have e4 := congrArg (fun x => x.2.val) heq
          dsimp only at e1 e2 e3 e4
          exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        · intro ⟨⟨dd, r1⟩, r2⟩ _
          have hdd : dd.1.1.val < dd.1.2.val := dd.2
          have hd1 := dd.1.1.isLt; have hd2 := dd.1.2.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
          refine ⟨⟨(⟨3 + 2 * dd.1.1.val + r1.val, by omega⟩, ⟨3 + 2 * dd.1.2.val + r2.val, by omega⟩),
            by simp [Fin.lt_def]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
          exact Prod.ext (Prod.ext (Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))))
            (Fin.ext (by dsimp; omega))) (Fin.ext (by dsimp; omega))
        · intro p hp
          have h1 := (Finset.mem_filter.mp hp).2; have hlt : p.1.1.val < p.1.2.val := p.2
          congr 2; exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      rw [hbij]
      have hinner : ∀ dd : PairIdx k,
          (∑ r1 : Fin 2, ∑ r2 : Fin 2,
            g (cPair ⟨(⟨3 + 2 * dd.1.1.val + r1.val, by omega⟩, ⟨3 + 2 * dd.1.2.val + r2.val, by omega⟩),
              by simp [Fin.lt_def]; have : dd.1.1.val < dd.1.2.val := dd.2; omega⟩)) =
          g (-1 / 3, 0) + g (1 / 3, 0) := by
        intro dd
        have hdd : dd.1.1.val < dd.1.2.val := dd.2
        have hd1 := dd.1.1.isLt; have hd2 := dd.1.2.isLt
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
        have heval : ∀ (r1 r2 : ℕ) (hr1 : r1 < 2) (hr2 : r2 < 2),
            cPair ⟨(⟨3 + 2 * dd.1.1.val + r1, by omega⟩, ⟨3 + 2 * dd.1.2.val + r2, by omega⟩),
              by simp [Fin.lt_def]; omega⟩ =
            if r1 = 0 ∧ r2 = 1 then (-1 / 3, 0) else if r1 = 1 ∧ r2 = 0 then (1 / 3, 0) else (0, 0) := by
          intro r1 r2 hr1 hr2
          dsimp only [cPair, tripleAlt2Coeff]
          rw [ha0_pair, ha1_pair]
          have hb1 : tripleBlkIdx k (3 + 2 * dd.1.1.val + r1) = 1 + dd.1.1.val := by
            unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          have hb2 : tripleBlkIdx k (3 + 2 * dd.1.2.val + r2) = 1 + dd.1.2.val := by
            unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          have hrk1 : tripleRnkIdx k (3 + 2 * dd.1.1.val + r1) = r1 := by
            unfold tripleRnkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          have hrk2 : tripleRnkIdx k (3 + 2 * dd.1.2.val + r2) = r2 := by
            unfold tripleRnkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          dsimp only
          rw [hb1, hb2, hrk1, hrk2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [heval 0 0 (by omega) (by omega), heval 0 1 (by omega) (by omega),
          heval 1 0 (by omega) (by omega), heval 1 1 (by omega) (by omega)]
        simp [hg0]
      rw [Finset.sum_congr rfl fun dd _ => hinner dd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      have hcard_pair : Fintype.card (PairIdx k) = k.choose 2 := by
        rw [Fintype.card_congr (pairIdxEquivAltIdx2 k), Fintype.card_subtype]
        have hEq : (Finset.univ.filter (fun s : Finset (Fin k) => s.card = 2)) =
            (Finset.univ : Finset (Fin k)).powersetCard 2 := by ext s; simp [Finset.mem_powersetCard]
        rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcard_pair
    -- 6. P_ds
    have h6 : (∑ p ∈ P_ds, g (cPair p)) = ((k * m : ℕ) : ℝ) * (g (-1 / 6, 0) + g (1 / 6, 0)) := by
      have hbij : (∑ p ∈ P_ds, g (cPair p)) =
          ∑ d : Fin k, ∑ s : Fin m, ∑ r1 : Fin 2,
            g (cPair ⟨(⟨3 + 2 * d.val + r1.val, by omega⟩, ⟨3 + 2 * k + s.val, by omega⟩),
              by simp [Fin.lt_def]; omega⟩) := by
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun p hp =>
            ((⟨(p.1.1.val - 3) / 2, by have := (Finset.mem_filter.mp hp).2; omega⟩,
              ⟨p.1.2.val - (3 + 2 * k), by have := (Finset.mem_filter.mp hp).2; omega⟩),
             ⟨(p.1.1.val - 3) % 2, Nat.mod_lt _ (by omega)⟩)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have e1 := congrArg (fun x => x.1.1.val) heq
          have e2 := congrArg (fun x => x.1.2.val) heq
          have e3 := congrArg (fun x => x.2.val) heq
          dsimp only at e1 e2 e3
          exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        · intro ⟨⟨d, s⟩, r1⟩ _
          have hd := d.isLt; have hs := s.isLt; have hr1 := r1.isLt
          refine ⟨⟨(⟨3 + 2 * d.val + r1.val, by omega⟩, ⟨3 + 2 * k + s.val, by omega⟩),
            by simp [Fin.lt_def]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
          exact Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))) (Fin.ext (by dsimp; omega))
        · intro p hp
          have h1 := (Finset.mem_filter.mp hp).2
          congr 2; exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      rw [hbij]
      have hinner : ∀ (d : Fin k) (s : Fin m),
          (∑ r1 : Fin 2, g (cPair ⟨(⟨3 + 2 * d.val + r1.val, by omega⟩, ⟨3 + 2 * k + s.val, by omega⟩),
              by simp [Fin.lt_def]; omega⟩)) = g (-1 / 6, 0) + g (1 / 6, 0) := by
        intro d s
        have hd := d.isLt
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
        have heval : ∀ (r1 : ℕ) (hr1 : r1 < 2),
            cPair ⟨(⟨3 + 2 * d.val + r1, by omega⟩, ⟨3 + 2 * k + s.val, by omega⟩), by simp [Fin.lt_def]; omega⟩ =
            if r1 = 0 then (-1 / 6, 0) else (1 / 6, 0) := by
          intro r1 hr1
          dsimp only [cPair, tripleAlt2Coeff]
          rw [ha0_pair, ha1_pair]
          have hb1 : tripleBlkIdx k (3 + 2 * d.val + r1) = 1 + d.val := by
            unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          have hb2 : tripleBlkIdx k (3 + 2 * k + s.val) = 1 + k + s.val := by
            unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          have hrk1 : tripleRnkIdx k (3 + 2 * d.val + r1) = r1 := by
            unfold tripleRnkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          dsimp only
          rw [hb1, hb2, hrk1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [heval 0 (by omega), heval 1 (by omega)]; simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    -- 7. P_ss
    have h7 : (∑ p ∈ P_ss, g (cPair p)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 := (Finset.mem_filter.mp hp).2
      have hlt : p.1.1.val < p.1.2.val := p.2
      have hb1 : k < tripleBlkIdx k p.1.1.val := by
        unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      have hb2 : k < tripleBlkIdx k p.1.2.val := by
        unfold tripleBlkIdx; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      have hc0 : cPair p = (0, 0) := by
        dsimp only [cPair, tripleAlt2Coeff]; rw [ha0_pair, ha1_pair]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hc0, hg0]
    rw [h1, h2, h3, h4, h5, h6, h7, add_zero]
  have hn_cast : (n : ℝ) = 3 + 2 * (k : ℝ) + (m : ℝ) := by dsimp only [n]; push_cast; ring
  have hk_choose2 : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := nat_choose_two_real k
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_eq (fun x => x.1 * x.1), hsum_class (fun x => x.1 * x.1) (by norm_num), hk_choose2]
    simp only [W2_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    push_cast; rw [hn_cast]; ring
  · rw [hsum_eq (fun x => x.1 * x.2), hsum_class (fun x => x.1 * x.2) (by norm_num)]
    simp only [W2_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  · rw [hsum_eq (fun x => x.2 * x.2), hsum_class (fun x => x.2 * x.2) (by norm_num)]
    simp only [W2_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one]
    push_cast; ring

private lemma triple_blockOf_val (k m : ℕ)
    (hsumL : (3 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 3 + 2 * k + m)
    (x : Fin (3 + 2 * k + m)) :
    (blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL x).val = tripleBlkIdx k x.val := by
  dsimp only [tripleBlkIdx]
  have haux_rep2 : ∀ (j off v : ℕ), off ≤ v → v < off + 2 * j →
      blockOfAux (List.replicate j 2 ++ List.replicate m 1) off v = (v - off) / 2 := by
    intro j; induction j with
    | zero => intro off v h1 h2; omega
    | succ j ih =>
        intro off v h1 h2
        simp only [List.replicate_succ, List.cons_append, blockOfAux]
        by_cases hv : v < off + 2
        · rw [ite_eq_left hv]; omega
        · rw [ite_eq_right hv, ih (off + 2) v (by omega) (by omega)]; omega
  have haux_rep1 : ∀ (j off v : ℕ), off ≤ v → v < off + j →
      blockOfAux (List.replicate j 1) off v = v - off := by
    intro j; induction j with
    | zero => intro off v h1 h2; omega
    | succ j ih =>
        intro off v h1 h2
        simp only [List.replicate_succ, blockOfAux]
        by_cases hv : v < off + 1
        · rw [ite_eq_left hv]; omega
        · rw [ite_eq_right hv, ih (off + 1) v (by omega) (by omega)]; omega
  have haux_app : ∀ (M₁ M₂ : List ℕ) (off v : ℕ), off + M₁.sum ≤ v →
      blockOfAux (M₁ ++ M₂) off v = M₁.length + blockOfAux M₂ (off + M₁.sum) v := by
    intro M₁; induction M₁ with
    | nil => intros; simp
    | cons a tl ih =>
        intro M₂ off v hv
        simp only [List.cons_append, List.length_cons, List.sum_cons, blockOfAux] at hv ⊢
        rw [ite_eq_right (by omega), ih M₂ (off + a) v (by omega)]
        have : off + (a + tl.sum) = off + a + tl.sum := by omega
        rw [this]; omega
  change blockOfAux (3 :: (List.replicate k 2 ++ List.replicate m 1)) 0 x.val = _
  simp only [blockOfAux, zero_add]
  by_cases hx3 : x.val < 3
  · rw [ite_eq_left hx3, ite_eq_left hx3]
  · rw [ite_eq_right hx3, ite_eq_right hx3]
    by_cases hx2k : x.val < 3 + 2 * k
    · rw [ite_eq_left hx2k, haux_rep2 k 3 x.val (by omega) (by omega)]
    · rw [ite_eq_right hx2k, haux_app (List.replicate k 2) (List.replicate m 1) 3 x.val (by simp; omega)]
      simp only [List.length_replicate, List.sum_replicate, smul_eq_mul]
      rw [haux_rep1 m (3 + k * 2) x.val (by omega) (by omega)]; omega

lemma triple_rankOf_val (k m : ℕ)
    (hsumL : (3 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 3 + 2 * k + m)
    (x : Fin (3 + 2 * k + m)) :
    (Finset.univ.filter (fun z : Fin (3 + 2 * k + m) =>
      blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL z =
      blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL x ∧ z < x)).card =
      tripleRnkIdx k x.val := by
  have hblk_val := triple_blockOf_val k m hsumL
  dsimp only [tripleRnkIdx]
  by_cases hx3 : x.val < 3
  · rw [ite_eq_left hx3]
    have hbij : (Finset.univ.filter (fun z : Fin (3 + 2 * k + m) =>
        blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL z =
        blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL x ∧ z < x)).card =
        (Finset.range x.val).card := by
      refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
      · intro z hz; exact Finset.mem_range.mpr (Finset.mem_filter.mp hz).2.2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro v hv
        have hvx : v < x.val := Finset.mem_range.mp hv
        refine ⟨⟨v, lt_trans hvx x.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hvx⟩, rfl⟩
        apply Fin.ext; rw [hblk_val, hblk_val]; dsimp only [tripleBlkIdx]
        rw [ite_eq_left (by omega), ite_eq_left hx3]
    rw [hbij, Finset.card_range]
  · rw [ite_eq_right hx3]
    by_cases hx2k : x.val < 3 + 2 * k
    · rw [ite_eq_left hx2k]
      by_cases hev : (x.val - 3) % 2 = 0
      · rw [hev]
        have hemp : Finset.univ.filter (fun z : Fin (3 + 2 * k + m) =>
            blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL z =
            blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL x ∧ z < x) = ∅ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hblk, hlt⟩
          have h1 := congrArg Fin.val hblk
          rw [hblk_val z, hblk_val x] at h1
          dsimp only [tripleBlkIdx] at h1
          rw [ite_eq_right hx3, ite_eq_left hx2k] at h1
          split_ifs at h1 <;> omega
        rw [hemp, Finset.card_empty]
      · have hodd : (x.val - 3) % 2 = 1 := by omega
        rw [hodd]
        have hsing : Finset.univ.filter (fun z : Fin (3 + 2 * k + m) =>
            blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL z =
            blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL x ∧ z < x) =
            {⟨x.val - 1, by omega⟩} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro ⟨hblk, hlt⟩
            rw [hblk_val z, hblk_val x] at hblk
            dsimp only [tripleBlkIdx] at hblk
            rw [ite_eq_right hx3, ite_eq_left hx2k] at hblk
            split_ifs at hblk <;> omega
          · intro hzv
            refine ⟨?_, by change z.val < x.val; omega⟩
            rw [hblk_val z, hblk_val x]; dsimp only [tripleBlkIdx]
            rw [ite_eq_right hx3, ite_eq_left hx2k, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        rw [hsing, Finset.card_singleton]
    · rw [ite_eq_right hx2k]
      have hemp : Finset.univ.filter (fun z : Fin (3 + 2 * k + m) =>
          blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL z =
          blockOf (3 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL x ∧ z < x) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hblk, hlt⟩
        have h1 := congrArg Fin.val hblk
        rw [hblk_val z, hblk_val x] at h1
        dsimp only [tripleBlkIdx] at h1
        rw [ite_eq_right hx3, ite_eq_right hx2k] at h1
        split_ifs at h1 <;> omega
      rw [hemp, Finset.card_empty]

set_option maxHeartbeats 800000 in
/-- Master `eq:T7` Gram-weight identity for `tripleFamilyPartition k m` on reversal-odd `Λ² V₀`,
valid for ALL `k ≥ 1` and `m ≥ 0` (`n = 3 + 2k + m ≥ 5`). -/
theorem triple_alt2_gram_weight (k m : ℕ) (hk : 1 ≤ k) :
    let n := 3 + 2 * k + m
    let lam := tripleFamilyPartition k m
    let Q := projRevAlt n 1 (-1)
    let v : Fin 2 → AltVec n 2 := ![gAlt2 n, hAlt2 n]
    let S_scale : ℚ := ((n - 3).factorial : ℚ) / (2 : ℚ) ^ (k - 1)
    let c_scale : ℚ := (D_factor lam : ℚ) / S_scale ^ 2
    (0 : ℚ) < c_scale ∧
    (∀ u w : AltVec n 2,
      (c_scale : ℝ) * vecDot u (evalRep (rhoAlt n 2) (nu ℝ lam) (Q w)) =
        ∑ a : Fin 2, ∑ b : Fin 2, (W2_mat k n a b : ℝ) * vecDot (v a) u * vecDot (v b) w) := by
  intro n lam Q v S_scale c_scale
  have hn5 : 5 ≤ n := by omega
  have hS_pos : (0 : ℚ) < S_scale := by
    dsimp only [S_scale]
    exact div_pos (by exact_mod_cast Nat.factorial_pos _) (by positivity)
  have hc_pos : (0 : ℚ) < c_scale := div_pos (by exact_mod_cast D_factor_pos lam) (sq_pos_of_pos hS_pos)
  refine ⟨hc_pos, fun u w => ?_⟩
  have hS_ne : (S_scale : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
  have hgram := vecDot_evalRep_nu_gram (rhoAlt n 2) (fun σ x y => vecDot_rhoAlt σ x y) lam Q
    (projRevAlt_symm (-1)) (projRevAlt_idem (by omega) (by norm_num))
    (projRevAlt_comm_evalRep_nu lam (-1)) u w
  have hc_eq : (c_scale : ℝ) * vecDot u (evalRep (rhoAlt n 2) (nu ℝ lam) (Q w)) =
      ∑ A : AltIdx n 2,
        vecDot ((1 / (S_scale : ℝ)) • Q (evalRep (rhoAlt n 2) (K_elem ℝ (sortedParts lam) (sortedParts_sum lam)) (stdBasis A))) u *
        vecDot ((1 / (S_scale : ℝ)) • Q (evalRep (rhoAlt n 2) (K_elem ℝ (sortedParts lam) (sortedParts_sum lam)) (stdBasis A))) w := by
    simp only [vecDot_smul_left]
    have hfac : (c_scale : ℝ) = (1 / (S_scale : ℝ)) ^ 2 * (D_factor lam : ℝ) := by
      dsimp only [c_scale]; push_cast; ring
    rw [hfac, mul_assoc, hgram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => by ring
  rw [hc_eq]
  -- Rewrite sortedParts lam to L = 3 :: (replicate k 2 ++ replicate m 1)
  let L : List ℕ := 3 :: (List.replicate k 2 ++ List.replicate m 1)
  have hL : sortedParts lam = L := sortedParts_tripleFamily k m
  have hsumL : L.sum = n := by rw [← hL]; exact sortedParts_sum lam
  -- Helper: compute Q (K_elem (stdBasis A)) / S_scale for every pair A = {a₁ < a₂}
  -- First, note how each pair A corresponds to (b₁, r₁) and (b₂, r₂) in L!
  have hLlen : L.length = 1 + k + m := by simp [L]; omega
  have hLget : ∀ b : Fin L.length, L[b.val] = if b.val = 0 then 3 else if b.val ≤ k then 2 else 1 := by
    intro ⟨idx, hidx⟩
    cases idx with
    | zero => rfl
    | succ idx' =>
        simp only [L, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases h1 : idx' < k
        · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate, ite_eq_left (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, ite_eq_right (by omega)]
  -- Express every projected normalized column as c₀ • gAlt2 n + c₁ • hAlt2 n!
  let colVec (A : AltIdx n 2) : AltVec n 2 :=
    (1 / (S_scale : ℝ)) • Q (evalRep (rhoAlt n 2) (K_elem ℝ L hsumL) (stdBasis A))
  have hcol_eq_sorted : ∀ A : AltIdx n 2,
      (1 / (S_scale : ℝ)) • Q (evalRep (rhoAlt n 2) (K_elem ℝ (sortedParts lam) (sortedParts_sum lam)) (stdBasis A)) =
      colVec A := fun A => by
    have hKeq : ∀ (L₁ L₂ : List ℕ) (h₁ : L₁.sum = n) (h₂ : L₂.sum = n),
        L₁ = L₂ → K_elem ℝ L₁ h₁ = K_elem ℝ L₂ h₂ := by
      rintro L₁ _ h₁ h₂ rfl; rfl
    dsimp only [colVec]
    rw [hKeq (sortedParts lam) L (sortedParts_sum lam) hsumL hL]
  simp_rw [hcol_eq_sorted]
  -- Helper: Q (f) for a function f of gaps (x, y, z) on AltIdx n 2
  have hQ_apply : ∀ f : AltVec n 2,
      Q f = projAlt n 1 ((1 / 2 : ℝ) • (f + (-1 : ℝ) • revAlt n 2 f)) := fun _ => rfl
  -- Helper: evaluate gaps (x, y, z) of S = {i < j}
  have hS_gaps : ∀ S : AltIdx n 2,
      let e := S.1.orderEmbOfFin S.2
      gapVec S 0 = (e 0).val ∧
      gapVec S 1 = (e 1).val - (e 0).val - 1 ∧
      gapVec S 2 = n - 1 - (e 1).val ∧
      gapVec S 0 + gapVec S 1 + gapVec S 2 = n - 2 := by
    intro S
    let e := S.1.orderEmbOfFin S.2
    have hlt : (e 0).val < (e 1).val := e.strictMono (by decide)
    have h1 : (e 1).val < n := (e 1).isLt
    have hg0 : gapVec S 0 = (e 0).val := by
      unfold gapVec; rw [dite_eq_right (by decide : (2 : ℕ) ≠ 0), dite_eq_left (by decide : (0 : Fin 3).val = 0)]; rfl
    have hg1 : gapVec S 1 = (e 1).val - (e 0).val - 1 := by
      unfold gapVec
      rw [dite_eq_right (by decide : (2 : ℕ) ≠ 0), dite_eq_right (by decide : (1 : Fin 3).val ≠ 0),
        dite_eq_right (by decide : (1 : Fin 3).val ≠ 2)]
      rfl
    have hg2 : gapVec S 2 = n - 1 - (e 1).val := by
      unfold gapVec
      rw [dite_eq_right (by decide : (2 : ℕ) ≠ 0), dite_eq_right (by decide : (2 : Fin 3).val ≠ 0),
        dite_eq_left (by decide : (2 : Fin 3).val = 2)]
      rfl
    exact ⟨hg0, hg1, hg2, by omega⟩
  -- For any A = {a₁ < a₂}, compute its two block-rank pairs and evaluate colVec A!
  -- Rather than indexing by Fin n directly, re-index AltIdx n 2 by PairIdx n, then split by block types!
  -- Even cleaner: define explicit coefficient functions c0(A), c1(A) : ℝ on A : AltIdx n 2,
  -- prove colVec A = c0 A • gAlt2 n + c1 A • hAlt2 n for EVERY A, and sum c0^2, c0*c1, c1^2!
  have hS_scale_real : (S_scale : ℝ) = ((n - 3).factorial : ℝ) / (2 : ℝ) ^ (k - 1) := by
    dsimp only [S_scale]; push_cast; rfl
  -- Convenience: rank of token x in its block
  let rankOf (x : Fin n) : ℕ :=
    (Finset.univ.filter (fun z : Fin n => blockOf L hsumL z = blockOf L hsumL x ∧ z < x)).card
  have hrank_lt : ∀ x : Fin n, rankOf x < L[(blockOf L hsumL x).val] := by
    intro x
    let b := blockOf L hsumL x
    have hsub : Finset.univ.filter (fun z : Fin n => blockOf L hsumL z = b ∧ z < x) ⊂ refBlock L hsumL b := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, fun hm => lt_irrefl _ (Finset.mem_filter.mp hm).2.2⟩
      · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩
    have hc := Finset.card_lt_card hsub
    rwa [card_refBlock] at hc
  have hblockElem_self : ∀ x : Fin n, blockElem L hsumL (blockOf L hsumL x) (rankOf x) (hrank_lt x) = x := by
    intro x
    let b := blockOf L hsumL x
    let e := Finset.orderEmbOfFin (refBlock L hsumL b) (card_refBlock L hsumL b)
    have hxmem : x ∈ refBlock L hsumL b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hrange : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxmem
    rcases hrange with ⟨idx, hidx⟩
    have hreq : rankOf x = idx.val := by
      have hbij : (Finset.univ.filter (fun z : Fin n => blockOf L hsumL z = b ∧ z < x)).card =
          (Finset.univ.filter (fun j : Fin L[b.val] => j < idx)).card := by
        refine Finset.card_bij (fun z hz => (Finset.orderIsoOfFin (refBlock L hsumL b) (card_refBlock L hsumL b)).symm
            ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩⟩) ?_ ?_ ?_
        · intro z hz
          have h := (Finset.mem_filter.mp hz).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← e.lt_iff_lt, hidx]
          have hcoe : e ((Finset.orderIsoOfFin (refBlock L hsumL b) (card_refBlock L hsumL b)).symm
              ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩) = z := by
            exact congrArg Subtype.val ((Finset.orderIsoOfFin (refBlock L hsumL b) (card_refBlock L hsumL b)).apply_symm_apply _)
          rw [hcoe]; exact h.2
        · intro z₁ hz₁ z₂ hz₂ heq
          have h1 := congrArg (fun j => (Finset.orderIsoOfFin (refBlock L hsumL b) (card_refBlock L hsumL b) j).1) heq
          simpa using h1
        · intro j hj
          have hlt : j < idx := (Finset.mem_filter.mp hj).2
          refine ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hidx ▸ e.strictMono hlt⟩, ?_⟩
          · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (refBlock L hsumL b) (card_refBlock L hsumL b) j)).2
          · exact (Finset.orderIsoOfFin (refBlock L hsumL b) (card_refBlock L hsumL b)).symm_apply_apply j
      dsimp only [rankOf]; rw [hbij]
      have hflt : (Finset.univ.filter (fun j : Fin L[b.val] => j < idx)).card = (Finset.range idx.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro _ _ _ _ h; exact Fin.ext h
        · intro v hv; exact ⟨⟨v, lt_trans (Finset.mem_range.mp hv) idx.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hv⟩, rfl⟩
      rw [hflt, Finset.card_range]
    unfold blockElem
    have : (⟨rankOf x, hrank_lt x⟩ : Fin L[b.val]) = idx := Fin.ext hreq
    rw [this]; exact hidx
  -- Define exact (c0, c1) coefficients for every A : AltIdx n 2 in terms of blocks/ranks of its two elements
  let a0of (A : AltIdx n 2) : Fin n := A.1.orderEmbOfFin A.2 0
  let a1of (A : AltIdx n 2) : Fin n := A.1.orderEmbOfFin A.2 1
  have ha01_lt : ∀ A : AltIdx n 2, a0of A < a1of A := fun A =>
    (A.1.orderEmbOfFin A.2).strictMono (by decide)
  have hA_eq : ∀ A : AltIdx n 2, A = ⟨{a0of A, a1of A}, Finset.card_pair (ne_of_lt (ha01_lt A))⟩ := fun A => by
    apply Subtype.ext; ext x
    have hr := Finset.range_orderEmbOfFin A.1 A.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hx' : x ∈ Set.range (A.1.orderEmbOfFin A.2) := by rw [hr]; exact hx
      rcases hx' with ⟨idx, rfl⟩
      fin_cases idx <;> [left; right] <;> rfl
    · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem A.1 A.2 _
  -- Note: blockOf is weakly monotone on Fin n, so blockOf (a0of A) ≤ blockOf (a1of A)!
  have hblock_mono : ∀ {x y : Fin n}, x ≤ y → blockOf L hsumL x ≤ blockOf L hsumL y := by
    intro x y hxy
    have haux : ∀ (M : List ℕ) (off a b : ℕ), a ≤ b → blockOfAux M off a ≤ blockOfAux M off b := by
      intro M; induction M with
      | nil => intros; simp [blockOfAux]
      | cons hd tl ih =>
          intro off a b hab; simp only [blockOfAux]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · omega
          · omega
          · exact Nat.add_le_add_left (ih (off + hd) a b hab) 1
    exact haux L 0 x.val y.val hxy
  -- Coefficient pair (c0, c1) for each A : AltIdx n 2
  let coeff (A : AltIdx n 2) : ℝ × ℝ :=
    let b1 := (blockOf L hsumL (a0of A)).val
    let b2 := (blockOf L hsumL (a1of A)).val
    let r1 := rankOf (a0of A)
    let r2 := rankOf (a1of A)
    if b1 = 0 ∧ b2 = 0 then
      if r1 = 0 ∧ r2 = 2 then (-1 / 2, 0) else (((n : ℝ) - 1) / 4, 0)
    else if b1 = 0 ∧ 1 ≤ b2 ∧ b2 ≤ k then
      if r1 = 0 ∧ r2 = 0 then (0, 1 / 2)
      else if r1 = 0 ∧ r2 = 1 then (-1 / 2, -1 / 2)
      else if r1 = 1 ∧ r2 = 0 then (0, -1)
      else if r1 = 1 ∧ r2 = 1 then (0, 1)
      else if r1 = 2 ∧ r2 = 0 then (1 / 2, 1 / 2)
      else (0, -1 / 2)
    else if b1 = 0 ∧ k < b2 then
      if r1 = 0 then (-1 / 4, 0) else if r1 = 1 then (0, 0) else (1 / 4, 0)
    else if 1 ≤ b1 ∧ b1 ≤ k ∧ b2 = b1 then
      (((n : ℝ) - 2) / 6, 0)
    else if 1 ≤ b1 ∧ b1 ≤ k ∧ 1 ≤ b2 ∧ b2 ≤ k ∧ b1 ≠ b2 then
      if r1 = 0 ∧ r2 = 1 then (-1 / 3, 0)
      else if r1 = 1 ∧ r2 = 0 then (1 / 3, 0)
      else (0, 0)
    else if 1 ≤ b1 ∧ b1 ≤ k ∧ k < b2 then
      if r1 = 0 then (-1 / 6, 0) else (1 / 6, 0)
    else (0, 0)
  -- Helper: prove colVec A = (coeff A).1 • gAlt2 n + (coeff A).2 • hAlt2 n for EVERY A!
  have hcol_formula : ∀ A : AltIdx n 2, colVec A = (coeff A).1 • gAlt2 n + (coeff A).2 • hAlt2 n := by
    intro A
    let b1 := blockOf L hsumL (a0of A)
    let b2 := blockOf L hsumL (a1of A)
    let r1 := rankOf (a0of A)
    let r2 := rankOf (a1of A)
    have hr1 : r1 < L[b1.val] := hrank_lt (a0of A)
    have hr2 : r2 < L[b2.val] := hrank_lt (a1of A)
    have hb_le : b1.val ≤ b2.val := hblock_mono (le_of_lt (ha01_lt A))
    -- Note that K e_A at S is given by evalRep_rhoAlt2_K_stdBasis
    have hK_S : ∀ S : AltIdx n 2,
        let e := S.1.orderEmbOfFin S.2
        evalRep (rhoAlt n 2) (K_elem ℝ L hsumL) (stdBasis A) S =
          (Fintype.card { u : LabeledWord L hsumL // u.1 (a0of A) = e 0 ∧ u.1 (a1of A) = e 1 } : ℝ) -
          (Fintype.card { u : LabeledWord L hsumL // u.1 (a0of A) = e 1 ∧ u.1 (a1of A) = e 0 } : ℝ) := by
      intro S
      dsimp only
      have hS_eq : S = ⟨{S.1.orderEmbOfFin S.2 0, S.1.orderEmbOfFin S.2 1},
          Finset.card_pair (ne_of_lt ((S.1.orderEmbOfFin S.2).strictMono (by decide : (0 : Fin 2) < 1)))⟩ := hA_eq S
      conv_lhs => rw [hA_eq A, hS_eq]
      exact evalRep_rhoAlt2_K_stdBasis L hsumL (ha01_lt A) ((S.1.orderEmbOfFin S.2).strictMono (by decide : (0 : Fin 2) < 1))
    -- Auxiliary: Q_rev(-1) of K e_A evaluated at S with gaps (x, y, z)
    let Kodd : AltVec n 2 := (1 / 2 : ℝ) •
      (evalRep (rhoAlt n 2) (K_elem ℝ L hsumL) (stdBasis A) +
        (-1 : ℝ) • revAlt n 2 (evalRep (rhoAlt n 2) (K_elem ℝ L hsumL) (stdBasis A)))
    have hcol_Kodd : colVec A = (1 / (S_scale : ℝ)) • projAlt n 1 Kodd := by
      dsimp only [colVec, Kodd, Q, projRevAlt]; rfl
    have hKodd_apply : ∀ S : AltIdx n 2,
        Kodd S = (evalRep (rhoAlt n 2) (K_elem ℝ L hsumL) (stdBasis A) S +
          evalRep (rhoAlt n 2) (K_elem ℝ L hsumL) (stdBasis A) (mapAltIdx (revPerm n) S)) / 2 := by
      intro S
      dsimp only [Kodd]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, revAlt_apply]
      have h2c : (2 : ℕ).choose 2 = 1 := by decide
      rw [h2c, pow_one]; ring
    -- Case split on (b1.val, b2.val)!
    have hK_same : b1 = b2 →
        ∀ S : AltIdx n 2,
          evalRep (rhoAlt n 2) (K_elem ℝ L hsumL) (stdBasis A) S =
            (((gapVec S 0).choose r1 * (gapVec S 1).choose (r2 - r1 - 1) *
              (gapVec S 2).choose (L[b1.val] - 1 - r2) * (n - L[b1.val]).factorial : ℕ) : ℝ) /
            (prodFactCompl L {b1} : ℝ) := by
      intro hbEq S
      have hr12 : r1 < r2 := by
        have hlt := ha01_lt A
        rw [← hblockElem_self (a0of A), ← hblockElem_self (a1of A)] at hlt
        have hlt' : blockElem L hsumL b1 r1 hr1 < blockElem L hsumL b1 r2 (hbEq ▸ hr2) := by
          simpa [b1, b2, hbEq] using hlt
        exact (blockElem_lt_iff L hsumL b1 hr1 (hbEq ▸ hr2)).mp hlt'
      have hrev0 : Fintype.card { u : LabeledWord L hsumL // u.1 (a0of A) = S.1.orderEmbOfFin S.2 1 ∧
          u.1 (a1of A) = S.1.orderEmbOfFin S.2 0 } = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨u, hu1, hu2⟩ => ?_⟩
        have h1 := u.2 (a0of A) (a1of A) hbEq (ha01_lt A)
        rw [hu1, hu2] at h1
        exact lt_asymm h1 ((S.1.orderEmbOfFin S.2).strictMono (by decide))
      rw [hK_S S, hrev0, Nat.cast_zero, sub_zero]
      have hc := card_labeledWord_pair_same_block L hsumL b1 hr1 (hbEq ▸ hr2) hr12
        ((S.1.orderEmbOfFin S.2).strictMono (by decide : (0 : Fin 2) < 1))
      have ha0e : blockElem L hsumL b1 r1 hr1 = a0of A := hblockElem_self (a0of A)
      have ha1e : blockElem L hsumL b1 r2 (hbEq ▸ hr2) = a1of A := by
        have h := hblockElem_self (a1of A); simpa [b1, b2, hbEq] using h
      rw [ha0e, ha1e] at hc
      rcases hS_gaps S with ⟨hg0, hg1, hg2, _⟩
      rw [← hg1, ← hg2, ← hg0] at hc
      have hpf : (prodFactCompl L {b1} : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (prodFactCompl_pos L {b1})
      field_simp [hpf]
      exact_mod_cast hc
    have hK_diff : b1 ≠ b2 →
        ∀ S : AltIdx n 2,
          evalRep (rhoAlt n 2) (K_elem ℝ L hsumL) (stdBasis A) S =
            (((∑ p₁ ∈ Finset.range (L[b1.val] - r1), ∑ q₁ ∈ Finset.range (r2 + 1),
                ((gapVec S 0).choose (r1 + q₁) * (r1 + q₁).choose r1) *
                ((gapVec S 1).choose (p₁ + (r2 - q₁)) * (p₁ + (r2 - q₁)).choose p₁) *
                ((gapVec S 2).choose ((L[b1.val] - 1 - r1 - p₁) + (L[b2.val] - 1 - r2)) *
                  ((L[b1.val] - 1 - r1 - p₁) + (L[b2.val] - 1 - r2)).choose (L[b1.val] - 1 - r1 - p₁)) : ℕ) : ℝ) -
             ((∑ p₁ ∈ Finset.range (L[b2.val] - r2), ∑ q₁ ∈ Finset.range (r1 + 1),
                ((gapVec S 0).choose (r2 + q₁) * (r2 + q₁).choose r2) *
                ((gapVec S 1).choose (p₁ + (r1 - q₁)) * (p₁ + (r1 - q₁)).choose p₁) *
                ((gapVec S 2).choose ((L[b2.val] - 1 - r2 - p₁) + (L[b1.val] - 1 - r1)) *
                  ((L[b2.val] - 1 - r2 - p₁) + (L[b1.val] - 1 - r1)).choose (L[b2.val] - 1 - r2 - p₁)) : ℕ) : ℝ)) *
            ((n - (L[b1.val] + L[b2.val])).factorial : ℝ) / (prodFactCompl L {b1, b2} : ℝ) := by
      intro hbne S
      have h1 := card_labeledWord_pair_diff_block L hsumL hbne hr1 hr2
        ((S.1.orderEmbOfFin S.2).strictMono (by decide : (0 : Fin 2) < 1))
      have h2 := card_labeledWord_pair_diff_block L hsumL hbne.symm hr2 hr1
        ((S.1.orderEmbOfFin S.2).strictMono (by decide : (0 : Fin 2) < 1))
      rw [hblockElem_self (a0of A), hblockElem_self (a1of A)] at h1 h2
      have hswap_card : Fintype.card { u : LabeledWord L hsumL // u.1 (a0of A) = S.1.orderEmbOfFin S.2 1 ∧
          u.1 (a1of A) = S.1.orderEmbOfFin S.2 0 } =
          Fintype.card { u : LabeledWord L hsumL // u.1 (a1of A) = S.1.orderEmbOfFin S.2 0 ∧
          u.1 (a0of A) = S.1.orderEmbOfFin S.2 1 } :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
      rw [hK_S S, hswap_card]
      rcases hS_gaps S with ⟨hg0, hg1, hg2, _⟩
      rw [← hg1, ← hg2, ← hg0] at h1 h2
      have hpair_comm : ({b2, b1} : Finset (Fin L.length)) = {b1, b2} := Finset.pair_comm b2 b1
      rw [hpair_comm, add_comm L[b2.val] L[b1.val]] at h2
      have hpf : (prodFactCompl L {b1, b2} : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (prodFactCompl_pos L {b1, b2})
      have h1R := congrArg (Nat.cast (R := ℝ)) h1
      have h2R := congrArg (Nat.cast (R := ℝ)) h2
      simp only [Nat.cast_mul] at h1R h2R
      field_simp [hpf]
      linear_combination h1R - h2R
    -- Helper: gapVec of reversed S swaps 0 and 2, keeps 1
    have hgap_rev : ∀ S : AltIdx n 2,
        gapVec (mapAltIdx (revPerm n) S) 0 = gapVec S 2 ∧
        gapVec (mapAltIdx (revPerm n) S) 1 = gapVec S 1 ∧
        gapVec (mapAltIdx (revPerm n) S) 2 = gapVec S 0 := fun S =>
      ⟨by simpa using gapVec_mapAltIdx_revPerm S 0,
       by simpa using gapVec_mapAltIdx_revPerm S 1,
       by simpa using gapVec_mapAltIdx_revPerm S 2⟩
    -- Helper: factorial ratios against S_scale
    have hfac_n3_ne : ((n - 3).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 3)
    have hfac_n2 : ((n - 2).factorial : ℝ) = ((n : ℝ) - 2) * ((n - 3).factorial : ℝ) := by
      have h : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
        have : n - 2 = (n - 3) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      have hR : ((n - 2).factorial : ℝ) = ((n - 2 : ℕ) : ℝ) * ((n - 3).factorial : ℝ) := by exact_mod_cast h
      rw [hcast] at hR; exact hR
    have hfac_n3_n4 : ((n - 3).factorial : ℝ) = ((n : ℝ) - 3) * ((n - 4).factorial : ℝ) := by
      have h : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
        have : n - 3 = (n - 4) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
      have hR : ((n - 3).factorial : ℝ) = ((n - 3 : ℕ) : ℝ) * ((n - 4).factorial : ℝ) := by exact_mod_cast h
      rw [hcast] at hR; exact hR
    have hfac_n3_n5 : ((n - 3).factorial : ℝ) = ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n - 5).factorial : ℝ) := by
      have h : (n - 4).factorial = (n - 4) * (n - 5).factorial := by
        have : n - 4 = (n - 5) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hcast : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
      have h4R : ((n - 4).factorial : ℝ) = ((n : ℝ) - 4) * ((n - 5).factorial : ℝ) := by
        have hR : ((n - 4).factorial : ℝ) = ((n - 4 : ℕ) : ℝ) * ((n - 5).factorial : ℝ) := by exact_mod_cast h
        rw [hcast] at hR; exact hR
      rw [hfac_n3_n4, h4R]; ring
    have h2pow_ne : ((2 : ℝ) ^ (k - 1)) ≠ 0 := by positivity
    have h2pow_k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    -- Helper: evaluate gM3 n 0 0 0, gM3 n 0 1 0, fAlt2 n at S
    have hgM3_000 : ∀ S : AltIdx n 2, gM3 n 0 0 0 S = 1 := fun S => by
      simp [gM3_apply]
    have hgM3_010 : ∀ S : AltIdx n 2, gM3 n 0 1 0 S = (gapVec S 1 : ℝ) := fun S => by
      simp [gM3_apply]
    have hfAlt2_val : ∀ S : AltIdx n 2,
        fAlt2 n S = (gapVec S 1 : ℝ) * (((gapVec S 0).choose 2 : ℝ) + ((gapVec S 2).choose 2 : ℝ)) +
          ((gapVec S 0 : ℝ) + (gapVec S 2 : ℝ)) * ((gapVec S 1).choose 2 : ℝ) := fun S => by
      simp only [fAlt2, Pi.add_apply, gM3_apply, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
      ring
    -- Now dispatch the 7 mutually exclusive block-type cases!
    by_cases hcase1 : b1.val = 0 ∧ b2.val = 0
    · -- Case 1: Both tokens in the triple (block 0, size 3)
      have hbEq : b1 = b2 := Fin.ext (hcase1.1.trans hcase1.2.symm)
      have hLb : L[b1.val] = 3 := by rw [hLget, ite_eq_left hcase1.1]
      have hpf : prodFactCompl L {b1} = 2 ^ k := by
        have h := prodFactCompl_tripleFamily k m {b1}
        dsimp only at h
        have h0in : (⟨0, by simp [L]⟩ : Fin L.length) ∈ ({b1} : Finset (Fin L.length)) := by
          rw [Finset.mem_singleton]; exact Fin.ext hcase1.1.symm
        have hnd : (({b1} : Finset (Fin L.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro b hb; rw [Finset.mem_singleton.mp hb]; omega
        rw [ite_eq_left h0in, hnd, pow_zero, one_mul, Nat.sub_zero] at h; exact h
      have hr12 : r1 < r2 := by
        have hlt := ha01_lt A
        rw [← hblockElem_self (a0of A), ← hblockElem_self (a1of A)] at hlt
        have hlt' : blockElem L hsumL b1 r1 hr1 < blockElem L hsumL b1 r2 (hbEq ▸ hr2) := by
          simpa [b1, b2, hbEq] using hlt
        exact (blockElem_lt_iff L hsumL b1 hr1 (hbEq ▸ hr2)).mp hlt'
      have hr2_lt3 : r2 < 3 := by
        have hLb2 : L[b2.val] = 3 := by rw [hLget, ite_eq_left hcase1.2]
        omega
      have hcoeff_eq : coeff A = if r1 = 0 ∧ r2 = 2 then (-1 / 2, 0) else (((n : ℝ) - 1) / 4, 0) := by
        dsimp only [coeff, b1, b2, r1, r2]; rw [ite_eq_left hcase1]
      rw [hcoeff_eq, hcol_Kodd]
      have hr_cases : (r1 = 0 ∧ r2 = 1) ∨ (r1 = 0 ∧ r2 = 2) ∨ (r1 = 1 ∧ r2 = 2) := by omega
      rcases hr_cases with ⟨hr10, hr21⟩ | ⟨hr10, hr22⟩ | ⟨hr11, hr22⟩
      · -- (0, 1): Kodd = (S_scale / 4) * ((n - 2) * gM3 0 0 0 - gM3 0 1 0)
        rw [ite_eq_right (by omega)]; simp only [zero_smul, add_zero]
        have hKodd_eq : Kodd = ((S_scale : ℝ) / 4) • (((n : ℝ) - 2) • gM3 n 0 0 0 - gM3 n 0 1 0) := by
          funext S
          rw [hKodd_apply, hK_same hbEq S, hK_same hbEq (mapAltIdx (revPerm n) S), hLb, hpf, hr10, hr21]
          rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
          rcases hS_gaps S with ⟨_, _, _, hgsum⟩
          rw [hgr0, hgr1, hgr2]
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hgM3_000, hgM3_010,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          norm_num [Nat.choose]
          have hgsumR : (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) = (n : ℝ) - 2 := by
            have h : ((gapVec S 0 + gapVec S 1 + gapVec S 2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hgsum
            rw [Nat.cast_sub (by omega)] at h; push_cast at h; exact h
          have hn_eq : (n : ℝ) = (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) + 2 := by linarith
          rw [hS_scale_real, h2pow_k]
          field_simp [h2pow_ne]; rw [hn_eq]; ring
        rw [hKodd_eq, map_smul, map_sub, map_smul, projAlt_gM3_010 (by omega)]
        change (1 / (S_scale : ℝ)) • (((S_scale : ℝ) / 4) • (((n : ℝ) - 2) • gAlt2 n - -gAlt2 n)) = _
        funext S; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
        field_simp [hS_ne]; ring
      · -- (0, 2): Kodd = (S_scale / 2) * gM3 0 1 0
        rw [ite_eq_left ⟨hr10, hr22⟩]; simp only [zero_smul, add_zero]
        have hKodd_eq : Kodd = ((S_scale : ℝ) / 2) • gM3 n 0 1 0 := by
          funext S
          rw [hKodd_apply, hK_same hbEq S, hK_same hbEq (mapAltIdx (revPerm n) S), hLb, hpf, hr10, hr22]
          rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
          rw [hgr0, hgr1, hgr2]
          simp only [Pi.smul_apply, smul_eq_mul, hgM3_010, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          norm_num [Nat.choose]
          rw [hS_scale_real, h2pow_k]; field_simp [h2pow_ne]
        rw [hKodd_eq, map_smul, projAlt_gM3_010 (by omega)]
        funext S; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        field_simp [hS_ne]
      · -- (1, 2): same as (0, 1)
        rw [ite_eq_right (by omega)]; simp only [zero_smul, add_zero]
        have hKodd_eq : Kodd = ((S_scale : ℝ) / 4) • (((n : ℝ) - 2) • gM3 n 0 0 0 - gM3 n 0 1 0) := by
          funext S
          rw [hKodd_apply, hK_same hbEq S, hK_same hbEq (mapAltIdx (revPerm n) S), hLb, hpf, hr11, hr22]
          rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
          rcases hS_gaps S with ⟨_, _, _, hgsum⟩
          rw [hgr0, hgr1, hgr2]
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hgM3_000, hgM3_010,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          norm_num [Nat.choose]
          have hgsumR : (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) = (n : ℝ) - 2 := by
            have h : ((gapVec S 0 + gapVec S 1 + gapVec S 2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hgsum
            rw [Nat.cast_sub (by omega)] at h; push_cast at h; exact h
          have hn_eq : (n : ℝ) = (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) + 2 := by linarith
          rw [hS_scale_real, h2pow_k]
          field_simp [h2pow_ne]; rw [hn_eq]; ring
        rw [hKodd_eq, map_smul, map_sub, map_smul, projAlt_gM3_010 (by omega)]
        change (1 / (S_scale : ℝ)) • (((S_scale : ℝ) / 4) • (((n : ℝ) - 2) • gAlt2 n - -gAlt2 n)) = _
        funext S; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
        field_simp [hS_ne]; ring
    · by_cases hcase2 : b1.val = 0 ∧ 1 ≤ b2.val ∧ b2.val ≤ k
      · -- Case 2: Triple and Double (6 rank pairs)
        have hbne : b1 ≠ b2 := fun h => by have := congrArg Fin.val h; omega
        have hLb1 : L[b1.val] = 3 := by rw [hLget, ite_eq_left hcase2.1]
        have hLb2 : L[b2.val] = 2 := by rw [hLget, ite_eq_right (by omega), ite_eq_left hcase2.2.2]
        have hpf : prodFactCompl L {b1, b2} = 2 ^ (k - 1) := by
          have h := prodFactCompl_tripleFamily k m {b1, b2}
          dsimp only at h
          have h0in : (⟨0, by simp [L]⟩ : Fin L.length) ∈ ({b1, b2} : Finset (Fin L.length)) :=
            Finset.mem_insert.mpr (Or.inl (Fin.ext hcase2.1.symm))
          have hnd : (({b1, b2} : Finset (Fin L.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 1 := by
            have : ({b1, b2} : Finset (Fin L.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k) = {b2} := by
              ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, h1, _⟩
                · omega
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hcase2.2⟩
            rw [this, Finset.card_singleton]
          rw [ite_eq_left h0in, hnd, pow_zero, one_mul] at h; exact h
        have hC_ne : ((n : ℝ) - 3) * ((n : ℝ) - 4) ≠ 0 := by
          have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
          exact mul_ne_zero (by linarith) (by linarith)
        have h3ne : (n : ℝ) - 3 ≠ 0 := by
          have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
          linarith
        have h4ne : (n : ℝ) - 4 ≠ 0 := by
          have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
          linarith
        have hratio : ((n - 5).factorial : ℝ) / ((2 : ℝ) ^ (k - 1)) =
            (S_scale : ℝ) / (((n : ℝ) - 3) * ((n : ℝ) - 4)) := by
          rw [hS_scale_real, hfac_n3_n5]; field_simp [h2pow_ne, h3ne, h4ne]
        have hcoeff_eq : coeff A =
            if r1 = 0 ∧ r2 = 0 then (0, 1 / 2)
            else if r1 = 0 ∧ r2 = 1 then (-1 / 2, -1 / 2)
            else if r1 = 1 ∧ r2 = 0 then (0, -1)
            else if r1 = 1 ∧ r2 = 1 then (0, 1)
            else if r1 = 2 ∧ r2 = 0 then (1 / 2, 1 / 2)
            else (0, -1 / 2) := by
          dsimp only [coeff, b1, b2, r1, r2]; rw [ite_eq_right hcase1, ite_eq_left hcase2]
        rw [hcoeff_eq, hcol_Kodd]
        have hr1_lt3 : r1 < 3 := by rw [hLb1] at hr1; exact hr1
        have hr2_lt2 : r2 < 2 := by rw [hLb2] at hr2; exact hr2
        -- Evaluate all 6 cases of (r1, r2) ∈ {0,1,2} × {0,1}
        interval_cases r1 <;> interval_cases r2
        · -- (0, 0): Kodd = (S_scale / (2 C)) • fAlt2 n
          norm_num
          have hKodd_eq : Kodd = ((S_scale : ℝ) / (2 * (((n : ℝ) - 3) * ((n : ℝ) - 4)))) • fAlt2 n := by
            funext S
            rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
            rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [hgr0, hgr1, hgr2, hfAlt2_val]
            norm_num [Nat.choose]
            simp only [nat_choose_two_real, nat_choose_three_real, mul_div_assoc, hratio]
            field_simp [h3ne, h4ne]; ring
          rw [hKodd_eq, map_smul]; unfold hAlt2
          funext S; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hS_ne, hC_ne]
        · -- (0, 1): Kodd = (S_scale / (2 C)) • (C • gM3 0 1 0 - fAlt2 n)
          norm_num
          have hKodd_eq : Kodd = ((S_scale : ℝ) / (2 * (((n : ℝ) - 3) * ((n : ℝ) - 4)))) •
              ((((n : ℝ) - 3) * ((n : ℝ) - 4)) • gM3 n 0 1 0 - fAlt2 n) := by
            funext S
            rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
            rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
            rcases hS_gaps S with ⟨_, _, _, hgsum⟩
            have hgsumR : (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) = (n : ℝ) - 2 := by
              have h : ((gapVec S 0 + gapVec S 1 + gapVec S 2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hgsum
              rw [Nat.cast_sub (by omega)] at h; push_cast at h; exact h
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [hgr0, hgr1, hgr2, hfAlt2_val, hgM3_010]
            norm_num [Nat.choose]
            simp only [nat_choose_two_real, nat_choose_three_real, mul_div_assoc, hratio]
            have hn_eq : (n : ℝ) = (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) + 2 := by linarith
            field_simp [h3ne, h4ne]; rw [hn_eq]; ring
          rw [hKodd_eq, map_smul, map_sub, map_smul, projAlt_gM3_010 (by omega)]
          unfold hAlt2
          funext S; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
          field_simp [hS_ne, hC_ne]; ring
        · -- (1, 0): Kodd = -(S_scale / C) • fAlt2 n
          norm_num
          have hKodd_eq : Kodd = -((S_scale : ℝ) / (((n : ℝ) - 3) * ((n : ℝ) - 4))) • fAlt2 n := by
            funext S
            rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
            rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [hgr0, hgr1, hgr2, hfAlt2_val]
            norm_num [Nat.choose]
            simp only [nat_choose_two_real, mul_div_assoc, hratio]
            ring
          rw [hKodd_eq, map_smul]; unfold hAlt2
          funext S; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hS_ne, hC_ne]
        · -- (1, 1): Kodd = +(S_scale / C) • fAlt2 n
          norm_num
          have hKodd_eq : Kodd = ((S_scale : ℝ) / (((n : ℝ) - 3) * ((n : ℝ) - 4))) • fAlt2 n := by
            funext S
            rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
            rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [hgr0, hgr1, hgr2, hfAlt2_val]
            norm_num [Nat.choose]
            simp only [nat_choose_two_real, mul_div_assoc, hratio]
            ring
          rw [hKodd_eq, map_smul]; unfold hAlt2
          funext S; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hS_ne, hC_ne]
        · -- (2, 0): Kodd = -(S_scale / (2 C)) • (C • gM3 0 1 0 - fAlt2 n)
          norm_num
          have hKodd_eq : Kodd = -((S_scale : ℝ) / (2 * (((n : ℝ) - 3) * ((n : ℝ) - 4)))) •
              ((((n : ℝ) - 3) * ((n : ℝ) - 4)) • gM3 n 0 1 0 - fAlt2 n) := by
            funext S
            rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
            rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
            rcases hS_gaps S with ⟨_, _, _, hgsum⟩
            have hgsumR : (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) = (n : ℝ) - 2 := by
              have h : ((gapVec S 0 + gapVec S 1 + gapVec S 2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hgsum
              rw [Nat.cast_sub (by omega)] at h; push_cast at h; exact h
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [hgr0, hgr1, hgr2, hfAlt2_val, hgM3_010]
            norm_num [Nat.choose]
            simp only [nat_choose_two_real, nat_choose_three_real, mul_div_assoc, hratio]
            have hn_eq : (n : ℝ) = (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) + 2 := by linarith
            field_simp [h3ne, h4ne]; rw [hn_eq]; ring
          rw [hKodd_eq, map_smul, map_sub, map_smul, projAlt_gM3_010 (by omega)]
          unfold hAlt2
          funext S; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
          field_simp [hS_ne, hC_ne]; ring
        · -- (2, 1): Kodd = -(S_scale / (2 C)) • fAlt2 n
          norm_num
          have hKodd_eq : Kodd = -((S_scale : ℝ) / (2 * (((n : ℝ) - 3) * ((n : ℝ) - 4)))) • fAlt2 n := by
            funext S
            rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
            rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [hgr0, hgr1, hgr2, hfAlt2_val]
            norm_num [Nat.choose]
            simp only [nat_choose_two_real, mul_div_assoc, hratio]
            field_simp [h3ne, h4ne]; ring
          rw [hKodd_eq, map_smul]; unfold hAlt2
          funext S; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hS_ne, hC_ne]
      · by_cases hcase3 : b1.val = 0 ∧ k < b2.val
        · -- Case 3: Triple and Singleton
          have hbne : b1 ≠ b2 := fun h => by have := congrArg Fin.val h; omega
          have hLb1 : L[b1.val] = 3 := by rw [hLget, ite_eq_left hcase3.1]
          have hLb2 : L[b2.val] = 1 := by rw [hLget, ite_eq_right (by omega), ite_eq_right (by omega)]
          have hr20 : r2 = 0 := by rw [hLb2] at hr2; omega
          have hpf : prodFactCompl L {b1, b2} = 2 ^ k := by
            have h := prodFactCompl_tripleFamily k m {b1, b2}
            dsimp only at h
            have h0in : (⟨0, by simp [L]⟩ : Fin L.length) ∈ ({b1, b2} : Finset (Fin L.length)) :=
              Finset.mem_insert.mpr (Or.inl (Fin.ext hcase3.1.symm))
            have hnd : (({b1, b2} : Finset (Fin L.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb2
              · omega
              · rw [Finset.mem_singleton.mp hb2]; omega
            rw [ite_eq_left h0in, hnd, pow_zero, one_mul, Nat.sub_zero] at h; exact h
          have h3ne : (n : ℝ) - 3 ≠ 0 := by
            have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
            linarith
          have hratio : ((n - 4).factorial : ℝ) / ((2 : ℝ) ^ k) =
              (S_scale : ℝ) / (2 * ((n : ℝ) - 3)) := by
            rw [hS_scale_real, h2pow_k, hfac_n3_n4]; field_simp [h2pow_ne, h3ne]
          have hcoeff_eq : coeff A = if r1 = 0 then (-1 / 4, 0) else if r1 = 1 then (0, 0) else (1 / 4, 0) := by
            dsimp only [coeff, b1, b2, r1]; rw [ite_eq_right hcase1, ite_eq_right hcase2, ite_eq_left hcase3]
          rw [hcoeff_eq, hcol_Kodd]
          have hr1_lt3 : r1 < 3 := by rw [hLb1] at hr1; exact hr1
          interval_cases r1
          · norm_num
            have hKodd_eq : Kodd = ((S_scale : ℝ) / 4) • gM3 n 0 1 0 := by
              funext S
              rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf, hr20]
              rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
              rcases hS_gaps S with ⟨_, _, _, hgsum⟩
              have hgsumR : (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) = (n : ℝ) - 2 := by
                have h : ((gapVec S 0 + gapVec S 1 + gapVec S 2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hgsum
                rw [Nat.cast_sub (by omega)] at h; push_cast at h; exact h
              simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              rw [hgr0, hgr1, hgr2, hgM3_010]
              norm_num [Nat.choose]
              simp only [nat_choose_two_real, mul_div_assoc, hratio]
              have hn_eq : (n : ℝ) = (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) + 2 := by linarith
              field_simp [h3ne]; rw [hn_eq]; ring
            rw [hKodd_eq, map_smul, projAlt_gM3_010 (by omega)]
            funext S; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hS_ne]
          · norm_num
            have hKodd_eq : Kodd = 0 := by
              funext S
              rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf, hr20]
              rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
              rw [hgr0, hgr1, hgr2]
              simp only [Pi.zero_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              norm_num [Nat.choose]; ring
            rw [hKodd_eq, map_zero]; exact Or.inr rfl
          · norm_num
            have hKodd_eq : Kodd = -((S_scale : ℝ) / 4) • gM3 n 0 1 0 := by
              funext S
              rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf, hr20]
              rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
              rcases hS_gaps S with ⟨_, _, _, hgsum⟩
              have hgsumR : (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) = (n : ℝ) - 2 := by
                have h : ((gapVec S 0 + gapVec S 1 + gapVec S 2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hgsum
                rw [Nat.cast_sub (by omega)] at h; push_cast at h; exact h
              simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              rw [hgr0, hgr1, hgr2, hgM3_010]
              norm_num [Nat.choose]
              simp only [nat_choose_two_real, mul_div_assoc, hratio]
              have hn_eq : (n : ℝ) = (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) + 2 := by linarith
              field_simp [h3ne]; rw [hn_eq]; ring
            rw [hKodd_eq, map_smul, projAlt_gM3_010 (by omega)]
            funext S; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hS_ne]
        · by_cases hcase4 : 1 ≤ b1.val ∧ b1.val ≤ k ∧ b2.val = b1.val
          · -- Case 4: Both tokens in the same double
            have hbEq : b1 = b2 := Fin.ext hcase4.2.2.symm
            have hLb : L[b1.val] = 2 := by rw [hLget, ite_eq_right (by omega), ite_eq_left hcase4.2.1]
            have hr12 : r1 < r2 := by
              have hlt := ha01_lt A
              rw [← hblockElem_self (a0of A), ← hblockElem_self (a1of A)] at hlt
              have hlt' : blockElem L hsumL b1 r1 hr1 < blockElem L hsumL b1 r2 (hbEq ▸ hr2) := by
                simpa [b1, b2, hbEq] using hlt
              exact (blockElem_lt_iff L hsumL b1 hr1 (hbEq ▸ hr2)).mp hlt'
            have hr2_lt2 : r2 < 2 := by
              have hLb2 : L[b2.val] = 2 := by rw [hLget, ite_eq_right (by omega), ite_eq_left (by omega)]
              rw [hLb2] at hr2; exact hr2
            have hr10 : r1 = 0 := by omega
            have hr21 : r2 = 1 := by omega
            have hpf : prodFactCompl L {b1} = 6 * 2 ^ (k - 1) := by
              have h := prodFactCompl_tripleFamily k m {b1}
              dsimp only at h
              have h0not : (⟨0, by simp [L]⟩ : Fin L.length) ∉ ({b1} : Finset (Fin L.length)) := by
                rw [Finset.mem_singleton]; intro heq
                have h0v : (0 : ℕ) = b1.val := congrArg Fin.val heq; omega
              have hnd : (({b1} : Finset (Fin L.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 1 := by
                rw [Finset.filter_true_of_mem (fun b hb => by rw [Finset.mem_singleton.mp hb]; exact ⟨hcase4.1, hcase4.2.1⟩),
                  Finset.card_singleton]
              rw [ite_eq_right h0not, hnd, pow_one] at h; exact h
            have hcoeff_eq : coeff A = (((n : ℝ) - 2) / 6, 0) := by
              dsimp only [coeff, b1, b2]; rw [ite_eq_right hcase1, ite_eq_right hcase2, ite_eq_right hcase3, ite_eq_left hcase4]
            rw [hcoeff_eq, hcol_Kodd]; simp only [zero_smul, add_zero]
            have hKodd_eq : Kodd = ((S_scale : ℝ) * ((n : ℝ) - 2) / 6) • gM3 n 0 0 0 := by
              funext S
              rw [hKodd_apply, hK_same hbEq S, hK_same hbEq (mapAltIdx (revPerm n) S), hLb, hpf, hr10, hr21]
              simp only [Pi.smul_apply, smul_eq_mul, hgM3_000, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              norm_num [Nat.choose]
              rw [hS_scale_real, hfac_n2]; field_simp [h2pow_ne]
            rw [hKodd_eq, map_smul]
            change (1 / (S_scale : ℝ)) • (((S_scale : ℝ) * ((n : ℝ) - 2) / 6) • gAlt2 n) = _
            funext S; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hS_ne]
          · by_cases hcase5 : 1 ≤ b1.val ∧ b1.val ≤ k ∧ 1 ≤ b2.val ∧ b2.val ≤ k ∧ b1.val ≠ b2.val
            · -- Case 5: Two distinct doubles (4 rank pairs)
              have hbne : b1 ≠ b2 := fun h => hcase5.2.2.2.2 (congrArg Fin.val h)
              have hLb1 : L[b1.val] = 2 := by rw [hLget, ite_eq_right (by omega), ite_eq_left hcase5.2.1]
              have hLb2 : L[b2.val] = 2 := by rw [hLget, ite_eq_right (by omega), ite_eq_left hcase5.2.2.2.1]
              have hk2 : 2 ≤ k := by omega
              have hpf : prodFactCompl L {b1, b2} = 6 * 2 ^ (k - 2) := by
                have h := prodFactCompl_tripleFamily k m {b1, b2}
                dsimp only at h
                have h0not : (⟨0, by simp [L]⟩ : Fin L.length) ∉ ({b1, b2} : Finset (Fin L.length)) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun heq => by have h0v : (0 : ℕ) = b1.val := congrArg Fin.val heq; omega,
                    fun heq => by have h0v : (0 : ℕ) = b2.val := congrArg Fin.val heq; omega⟩
                have hnd : (({b1, b2} : Finset (Fin L.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 2 := by
                  rw [Finset.filter_true_of_mem (fun b hb => by
                    rcases Finset.mem_insert.mp hb with rfl | hb2
                    · exact ⟨hcase5.1, hcase5.2.1⟩
                    · rw [Finset.mem_singleton.mp hb2]; exact ⟨hcase5.2.2.1, hcase5.2.2.2.1⟩),
                    Finset.card_pair hbne]
                rw [ite_eq_right h0not, hnd, pow_one] at h; exact h
              have h3ne : (n : ℝ) - 3 ≠ 0 := by
                have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
                linarith
              have h2pow_k1 : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by
                have : k - 1 = (k - 2) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
                ring
              have h2pow2_ne : (2 : ℝ) ^ (k - 2) ≠ 0 := by positivity
              have hratio : ((n - 4).factorial : ℝ) / (6 * (2 : ℝ) ^ (k - 2)) =
                  (S_scale : ℝ) / (3 * ((n : ℝ) - 3)) := by
                rw [hS_scale_real, h2pow_k1, hfac_n3_n4]; field_simp [h2pow2_ne, h3ne]; ring
              have hcoeff_eq : coeff A =
                  if r1 = 0 ∧ r2 = 1 then (-1 / 3, 0) else if r1 = 1 ∧ r2 = 0 then (1 / 3, 0) else (0, 0) := by
                dsimp only [coeff, b1, b2, r1, r2]; rw [ite_eq_right hcase1, ite_eq_right hcase2, ite_eq_right hcase3,
                  ite_eq_right hcase4, ite_eq_left hcase5]
              rw [hcoeff_eq, hcol_Kodd]
              have hr1_lt2 : r1 < 2 := by rw [hLb1] at hr1; exact hr1
              have hr2_lt2 : r2 < 2 := by rw [hLb2] at hr2; exact hr2
              interval_cases r1 <;> interval_cases r2
              · norm_num
                have hKodd_eq : Kodd = 0 := by
                  funext S
                  rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
                  rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩; rw [hgr0, hgr1, hgr2]
                  simp only [Pi.zero_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
                  norm_num [Nat.choose]
                rw [hKodd_eq, map_zero]; exact Or.inr rfl
              · norm_num
                have hKodd_eq : Kodd = ((S_scale : ℝ) / 3) • gM3 n 0 1 0 := by
                  funext S
                  rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
                  rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
                  rcases hS_gaps S with ⟨_, _, _, hgsum⟩
                  have hgsumR : (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) = (n : ℝ) - 2 := by
                    have h : ((gapVec S 0 + gapVec S 1 + gapVec S 2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hgsum
                    rw [Nat.cast_sub (by omega)] at h; push_cast at h; exact h
                  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
                  rw [hgr0, hgr1, hgr2, hgM3_010]
                  norm_num [Nat.choose]
                  simp only [nat_choose_two_real, mul_div_assoc, hratio]
                  have hn_eq : (n : ℝ) = (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) + 2 := by linarith
                  field_simp [h3ne]; rw [hn_eq]; ring
                rw [hKodd_eq, map_smul, projAlt_gM3_010 (by omega)]
                funext S; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hS_ne]
              · norm_num
                have hKodd_eq : Kodd = -((S_scale : ℝ) / 3) • gM3 n 0 1 0 := by
                  funext S
                  rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
                  rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
                  rcases hS_gaps S with ⟨_, _, _, hgsum⟩
                  have hgsumR : (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) = (n : ℝ) - 2 := by
                    have h : ((gapVec S 0 + gapVec S 1 + gapVec S 2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hgsum
                    rw [Nat.cast_sub (by omega)] at h; push_cast at h; exact h
                  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
                  rw [hgr0, hgr1, hgr2, hgM3_010]
                  norm_num [Nat.choose]
                  simp only [nat_choose_two_real, mul_div_assoc, hratio]
                  have hn_eq : (n : ℝ) = (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) + 2 := by linarith
                  field_simp [h3ne]; rw [hn_eq]; ring
                rw [hKodd_eq, map_smul, projAlt_gM3_010 (by omega)]
                funext S; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hS_ne]
              · norm_num
                have hKodd_eq : Kodd = 0 := by
                  funext S
                  rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf]
                  rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩; rw [hgr0, hgr1, hgr2]
                  simp only [Pi.zero_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
                  norm_num [Nat.choose]
                rw [hKodd_eq, map_zero]; exact Or.inr rfl
            · by_cases hcase6 : 1 ≤ b1.val ∧ b1.val ≤ k ∧ k < b2.val
              · -- Case 6: Double and Singleton
                have hbne : b1 ≠ b2 := fun h => by have := congrArg Fin.val h; omega
                have hLb1 : L[b1.val] = 2 := by rw [hLget, ite_eq_right (by omega), ite_eq_left hcase6.2.1]
                have hLb2 : L[b2.val] = 1 := by rw [hLget, ite_eq_right (by omega), ite_eq_right (by omega)]
                have hr20 : r2 = 0 := by rw [hLb2] at hr2; omega
                have hpf : prodFactCompl L {b1, b2} = 6 * 2 ^ (k - 1) := by
                  have h := prodFactCompl_tripleFamily k m {b1, b2}
                  dsimp only at h
                  have h0not : (⟨0, by simp [L]⟩ : Fin L.length) ∉ ({b1, b2} : Finset (Fin L.length)) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun heq => by have h0v : (0 : ℕ) = b1.val := congrArg Fin.val heq; omega,
                      fun heq => by have h0v : (0 : ℕ) = b2.val := congrArg Fin.val heq; omega⟩
                  have hnd : (({b1, b2} : Finset (Fin L.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 1 := by
                    have : ({b1, b2} : Finset (Fin L.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k) = {b1} := by
                      ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro ⟨rfl | rfl, _, h2⟩
                        · rfl
                        · omega
                      · rintro rfl; exact ⟨Or.inl rfl, hcase6.1, hcase6.2.1⟩
                    rw [this, Finset.card_singleton]
                  rw [ite_eq_right h0not, hnd, pow_one] at h; exact h
                have hcoeff_eq : coeff A = if r1 = 0 then (-1 / 6, 0) else (1 / 6, 0) := by
                  dsimp only [coeff, b1, b2, r1]; rw [ite_eq_right hcase1, ite_eq_right hcase2, ite_eq_right hcase3,
                    ite_eq_right hcase4, ite_eq_right hcase5, ite_eq_left hcase6]
                rw [hcoeff_eq, hcol_Kodd]
                have hr1_lt2 : r1 < 2 := by rw [hLb1] at hr1; exact hr1
                interval_cases r1
                · norm_num
                  have hKodd_eq : Kodd = ((S_scale : ℝ) / 6) • gM3 n 0 1 0 := by
                    funext S
                    rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf, hr20]
                    rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
                    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
                    rw [hgr0, hgr1, hgr2, hgM3_010]
                    norm_num [Nat.choose]
                    rw [hS_scale_real]; field_simp [h2pow_ne]
                  rw [hKodd_eq, map_smul, projAlt_gM3_010 (by omega)]
                  funext S; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hS_ne]
                · norm_num
                  have hKodd_eq : Kodd = -((S_scale : ℝ) / 6) • gM3 n 0 1 0 := by
                    funext S
                    rw [hKodd_apply, hK_diff hbne S, hK_diff hbne (mapAltIdx (revPerm n) S), hLb1, hLb2, hpf, hr20]
                    rcases hgap_rev S with ⟨hgr0, hgr1, hgr2⟩
                    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
                    rw [hgr0, hgr1, hgr2, hgM3_010]
                    norm_num [Nat.choose]
                    rw [hS_scale_real]; field_simp [h2pow_ne]
                  rw [hKodd_eq, map_smul, projAlt_gM3_010 (by omega)]
                  funext S; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hS_ne]
              · -- Case 7: Two singletons -> K e_A = 0!
                have hsing1 : k < b1.val := by omega
                have hsing2 : k < b2.val := by omega
                have hLb1 : L[b1.val] = 1 := by rw [hLget, ite_eq_right (by omega), ite_eq_right (by omega)]
                have hLb2 : L[b2.val] = 1 := by rw [hLget, ite_eq_right (by omega), ite_eq_right (by omega)]
                have hcoeff_eq : coeff A = (0, 0) := by
                  dsimp only [coeff, b1, b2]; rw [ite_eq_right hcase1, ite_eq_right hcase2, ite_eq_right hcase3,
                    ite_eq_right hcase4, ite_eq_right hcase5, ite_eq_right hcase6]
                rw [hcoeff_eq]
                simp only [zero_smul, add_zero]
                have hKz : evalRep (rhoAlt n 2) (K_elem ℝ L hsumL) (stdBasis A) = 0 :=
                  evalRep_rhoAlt_K_two_singletons_zero L hsumL A (a0of A) (a1of A) (ha01_lt A)
                    (Finset.orderEmbOfFin_mem A.1 A.2 0) (Finset.orderEmbOfFin_mem A.1 A.2 1) hLb1 hLb2
                dsimp only [colVec]; rw [hKz, map_zero, smul_zero]
  -- Now expand the sum of outer products over all A : AltIdx n 2!
  have hsum_expand :
      (∑ A : AltIdx n 2, vecDot (colVec A) u * vecDot (colVec A) w) =
        (∑ A : AltIdx n 2, (coeff A).1 * (coeff A).1) * vecDot (gAlt2 n) u * vecDot (gAlt2 n) w +
        (∑ A : AltIdx n 2, (coeff A).1 * (coeff A).2) *
          (vecDot (gAlt2 n) u * vecDot (hAlt2 n) w + vecDot (hAlt2 n) u * vecDot (gAlt2 n) w) +
        (∑ A : AltIdx n 2, (coeff A).2 * (coeff A).2) * vecDot (hAlt2 n) u * vecDot (hAlt2 n) w := by
    simp only [Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hcol_formula A, vecDot_add_left, vecDot_add_left, vecDot_smul_left, vecDot_smul_left,
      vecDot_smul_left, vecDot_smul_left]
    ring
  rw [hsum_expand]
  have hblk_val : ∀ x : Fin n, (blockOf L hsumL x).val = tripleBlkIdx k x.val :=
    triple_blockOf_val k m hsumL
  have hrank_val : ∀ x : Fin n, rankOf x = tripleRnkIdx k x.val :=
    triple_rankOf_val k m hsumL
  have hcoeff_top : ∀ A : AltIdx n 2, coeff A = tripleAlt2Coeff k m A := by
    intro A
    dsimp only [coeff, tripleAlt2Coeff, a0of, a1of]
    rw [hblk_val, hblk_val, hrank_val, hrank_val]
  rcases triple_alt2_coeff_sums k m hk with ⟨hW00, hW01, hW11⟩
  have hW00' : (∑ A : AltIdx n 2, (coeff A).1 * (coeff A).1) = (W2_mat k n 0 0 : ℝ) := by
    simp_rw [hcoeff_top]; exact hW00
  have hW01' : (∑ A : AltIdx n 2, (coeff A).1 * (coeff A).2) = (W2_mat k n 0 1 : ℝ) := by
    simp_rw [hcoeff_top]; exact hW01
  have hW11' : (∑ A : AltIdx n 2, (coeff A).2 * (coeff A).2) = (W2_mat k n 1 1 : ℝ) := by
    simp_rw [hcoeff_top]; exact hW11
  rw [hW00', hW01', hW11']
  simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hWsym : W2_mat k n 1 0 = W2_mat k n 0 1 := by
    simp [W2_mat]
  rw [hWsym]; ring

/-- Unified `eq:T7` irrationality theorem on reversal-odd `Λ² V₀`: for ANY `k ≥ 1, m ≥ 0`
(`n = 3 + 2k + m`), if the `2 x 2` discriminant of `W2_mat k n * G2_mat n` is positive and nonsquare,
then `evalRep (rhoAlt n 2) (nu ℝ (tripleFamilyPartition k m))` has TWO DISTINCT irrational eigenvalues
on `Λ² V₀` (`Fix(projAlt n 1)`), and `HasIrrationalEigenvalue (tripleFamilyPartition k m)` holds. -/
theorem triple_alt2_irrational_of_disc (k m : ℕ) (hk : 1 ≤ k)
    (hΔpos : let M := W2_mat k (3 + 2 * k + m) * G2_mat (3 + 2 * k + m)
      (0 : ℚ) < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (hΔnsq : let M := W2_mat k (3 + 2 * k + m) * G2_mat (3 + 2 * k + m)
      ¬ IsSquare ((M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))) :
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : AltVec (3 + 2 * k + m) 2, w₁ ≠ 0 ∧ projAlt (3 + 2 * k + m) 1 w₁ = w₁ ∧
        evalRep (rhoAlt (3 + 2 * k + m) 2) (nu ℝ (tripleFamilyPartition k m)) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : AltVec (3 + 2 * k + m) 2, w₂ ≠ 0 ∧ projAlt (3 + 2 * k + m) 1 w₂ = w₂ ∧
        evalRep (rhoAlt (3 + 2 * k + m) 2) (nu ℝ (tripleFamilyPartition k m)) w₂ = μ₂ • w₂)) ∧
    HasIrrationalEigenvalue (tripleFamilyPartition k m) := by
  set n := 3 + 2 * k + m
  have hn5 : 5 ≤ n := by omega
  rcases triple_alt2_gram_weight k m hk with ⟨hc_pos, hGram⟩
  have hvQ : ∀ a : Fin 2, projRevAlt n 1 (-1) (![gAlt2 n, hAlt2 n] a) = ![gAlt2 n, hAlt2 n] a := by
    intro a; fin_cases a
    · exact projRevAlt_gAlt2 (by omega)
    · exact projRevAlt_hAlt2 (by omega)
  have hG : ∀ a b : Fin 2, vecDot (![gAlt2 n, hAlt2 n] a) (![gAlt2 n, hAlt2 n] b) = (G2_mat n a b : ℝ) := by
    intro a b; fin_cases a <;> fin_cases b
    · exact vecDot_gAlt2_gAlt2 hn5
    · exact vecDot_gAlt2_hAlt2 hn5
    · rw [vecDot_comm]; exact vecDot_gAlt2_hAlt2 hn5
    · exact vecDot_hAlt2_hAlt2 hn5
  rcases exists_two_irrational_eigs_of_gram_weight (rhoAlt n 2) (tripleFamilyPartition k m)
    (projRevAlt n 1 (-1)) ![gAlt2 n, hAlt2 n] hvQ (W2_mat k n) (G2_mat n) hG
    (G2_mat_det_pos hn5) _ hc_pos hGram hΔpos hΔnsq with ⟨⟨μ₁, μ₂, hne, hi1, hi2, ⟨w₁, hw10, hw1Q, hw1e⟩, ⟨w₂, hw20, hw2Q, hw2e⟩⟩, hirr⟩
  have hQ_to_P : ∀ w : AltVec n 2, projRevAlt n 1 (-1) w = w → projAlt n 1 w = w := fun w hw => by
    rw [← hw]; exact projAlt_idempotent (by omega) _
  exact ⟨⟨μ₁, μ₂, hne, hi1, hi2, ⟨w₁, hw10, hQ_to_P w₁ hw1Q, hw1e⟩, ⟨w₂, hw20, hQ_to_P w₂ hw2Q, hw2e⟩⟩, hirr⟩

/-- Helper lemma: certify `(0 < Δ) ∧ ¬ IsSquare Δ` from `den_sqrt^2 * Δ = (num : ℚ)` and
`s^2 < num < (s + 1)^2` in one line. -/
lemma disc_pos_and_nsq_of_cert {Δ : ℚ} {d : ℚ} {num s : ℤ}
    (hEq : d ^ 2 * Δ = (num : ℚ)) (hd : d ≠ 0) (hs : 0 ≤ s)
    (h1 : s ^ 2 < num) (h2 : num < (s + 1) ^ 2) :
    (0 : ℚ) < Δ ∧ ¬ IsSquare Δ := by
  have hd2 : (0 : ℚ) < d ^ 2 := sq_pos_of_ne_zero hd
  have hnum_pos : (0 : ℤ) < num := lt_of_le_of_lt (sq_nonneg s) h1
  have hnumQ : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hnum_pos
  have hpos : (0 : ℚ) < Δ := by
    have : (0 : ℚ) < d ^ 2 * Δ := hEq ▸ hnumQ
    nlinarith
  have hnsq : ¬ IsSquare Δ := by
    apply not_isSquare_of_mul_sq (r := d)
    rw [hEq]
    exact not_isSquare_rat_of_int (not_isSquare_of_between_sq hs h1 h2)
  exact ⟨hpos, hnsq⟩

/-- Concrete `Λ² V₀` witness for `k = 1, m = 0` (`n = 5`, discriminant `85/4`). -/
theorem triple_alt2_exc_1_5 :
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : AltVec (3 + 2 * 1 + 0) 2, w₁ ≠ 0 ∧ projAlt (3 + 2 * 1 + 0) 1 w₁ = w₁ ∧
        evalRep (rhoAlt (3 + 2 * 1 + 0) 2) (nu ℝ (tripleFamilyPartition 1 0)) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : AltVec (3 + 2 * 1 + 0) 2, w₂ ≠ 0 ∧ projAlt (3 + 2 * 1 + 0) 1 w₂ = w₂ ∧
        evalRep (rhoAlt (3 + 2 * 1 + 0) 2) (nu ℝ (tripleFamilyPartition 1 0)) w₂ = μ₂ • w₂)) ∧
    HasIrrationalEigenvalue (tripleFamilyPartition 1 0) := by
  have hc := disc_pos_and_nsq_of_cert (d := 2) (num := 85) (s := 9)
    (Δ := let M := W2_mat 1 5 * G2_mat 5; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact triple_alt2_irrational_of_disc 1 0 le_rfl hc.1 hc.2

/-- Concrete `Λ² V₀` witness for `k = 1, m = 1` (`n = 6`, discriminant `54721/324`). -/
theorem triple_alt2_exc_1_6 :
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : AltVec (3 + 2 * 1 + 1) 2, w₁ ≠ 0 ∧ projAlt (3 + 2 * 1 + 1) 1 w₁ = w₁ ∧
        evalRep (rhoAlt (3 + 2 * 1 + 1) 2) (nu ℝ (tripleFamilyPartition 1 1)) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : AltVec (3 + 2 * 1 + 1) 2, w₂ ≠ 0 ∧ projAlt (3 + 2 * 1 + 1) 1 w₂ = w₂ ∧
        evalRep (rhoAlt (3 + 2 * 1 + 1) 2) (nu ℝ (tripleFamilyPartition 1 1)) w₂ = μ₂ • w₂)) ∧
    HasIrrationalEigenvalue (tripleFamilyPartition 1 1) := by
  have hc := disc_pos_and_nsq_of_cert (d := 18) (num := 54721) (s := 233)
    (Δ := let M := W2_mat 1 6 * G2_mat 6; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact triple_alt2_irrational_of_disc 1 1 le_rfl hc.1 hc.2

/-- Concrete `Λ² V₀` witness for `k = 1, m = 8` (`n = 13`, discriminant `50400016381/202500`). -/
theorem triple_alt2_exc_1_13 :
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : AltVec (3 + 2 * 1 + 8) 2, w₁ ≠ 0 ∧ projAlt (3 + 2 * 1 + 8) 1 w₁ = w₁ ∧
        evalRep (rhoAlt (3 + 2 * 1 + 8) 2) (nu ℝ (tripleFamilyPartition 1 8)) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : AltVec (3 + 2 * 1 + 8) 2, w₂ ≠ 0 ∧ projAlt (3 + 2 * 1 + 8) 1 w₂ = w₂ ∧
        evalRep (rhoAlt (3 + 2 * 1 + 8) 2) (nu ℝ (tripleFamilyPartition 1 8)) w₂ = μ₂ • w₂)) ∧
    HasIrrationalEigenvalue (tripleFamilyPartition 1 8) := by
  have hc := disc_pos_and_nsq_of_cert (d := 450) (num := 50400016381) (s := 224499)
    (Δ := let M := W2_mat 1 13 * G2_mat 13; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact triple_alt2_irrational_of_disc 1 8 le_rfl hc.1 hc.2

/-- All remaining 7 exceptional pairs in `eq:T6` certified via `eq:T7`. -/
theorem triple_alt2_exc_2_20 : HasIrrationalEigenvalue (tripleFamilyPartition 2 13) := by
  have hc := disc_pos_and_nsq_of_cert (d := 136) (num := 254246778505) (s := 504228)
    (Δ := let M := W2_mat 2 20 * G2_mat 20; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (triple_alt2_irrational_of_disc 2 13 (by omega) hc.1 hc.2).2

theorem triple_alt2_exc_3_18 : HasIrrationalEigenvalue (tripleFamilyPartition 3 9) := by
  have hc := disc_pos_and_nsq_of_cert (d := 1225) (num := 10814384116516) (s := 3288523)
    (Δ := let M := W2_mat 3 18 * G2_mat 18; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (triple_alt2_irrational_of_disc 3 9 (by omega) hc.1 hc.2).2

theorem triple_alt2_exc_3_52 : HasIrrationalEigenvalue (tripleFamilyPartition 3 43) := by
  have hc := disc_pos_and_nsq_of_cert (d := 16464) (num := 13957168604148693625) (s := 3735929416)
    (Δ := let M := W2_mat 3 52 * G2_mat 52; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (triple_alt2_irrational_of_disc 3 43 (by omega) hc.1 hc.2).2

theorem triple_alt2_exc_4_33 : HasIrrationalEigenvalue (tripleFamilyPartition 4 22) := by
  have hc := disc_pos_and_nsq_of_cert (d := 6525) (num := 65314385067771136) (s := 255566791)
    (Δ := let M := W2_mat 4 33 * G2_mat 33; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (triple_alt2_irrational_of_disc 4 22 (by omega) hc.1 hc.2).2

theorem triple_alt2_exc_5_78 : HasIrrationalEigenvalue (tripleFamilyPartition 5 65) := by
  have hc := disc_pos_and_nsq_of_cert (d := 16650) (num := 619142765912675264689) (s := 24882579567)
    (Δ := let M := W2_mat 5 78 * G2_mat 78; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (triple_alt2_irrational_of_disc 5 65 (by omega) hc.1 hc.2).2

theorem triple_alt2_exc_10_70 : HasIrrationalEigenvalue (tripleFamilyPartition 10 47) := by
  have hc := disc_pos_and_nsq_of_cert (d := 13266) (num := 375585596219917129825) (s := 19380030862)
    (Δ := let M := W2_mat 10 70 * G2_mat 70; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (triple_alt2_irrational_of_disc 10 47 (by omega) hc.1 hc.2).2

theorem triple_alt2_exc_33_418 : HasIrrationalEigenvalue (tripleFamilyPartition 33 349) := by
  have hc := disc_pos_and_nsq_of_cert (d := 143175) (num := 540371923158705135707806174864) (s := 735099940932323)
    (Δ := let M := W2_mat 33 418 * G2_mat 418; (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0))
    (by simp [W2_mat, G2_mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (triple_alt2_irrational_of_disc 33 349 (by omega) hc.1 hc.2).2

/-- Combined dispatcher for the 9 exceptional pairs in `eq:T6`. -/
theorem triple_nine_exceptions_irrational (k m : ℕ)
    (hexc : (k, 3 + 2 * k + m) ∈ ({(1, 6), (1, 13), (2, 20), (3, 18), (3, 52),
      (4, 33), (5, 78), (10, 70), (33, 418)} : Finset (ℕ × ℕ))) :
    HasIrrationalEigenvalue (tripleFamilyPartition k m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hexc
  rcases hexc with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ |
    ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · have : m = 1 := by omega
    subst this; exact triple_alt2_exc_1_6.2
  · have : m = 8 := by omega
    subst this; exact triple_alt2_exc_1_13.2
  · have : m = 13 := by omega
    subst this; exact triple_alt2_exc_2_20
  · have : m = 9 := by omega
    subst this; exact triple_alt2_exc_3_18
  · have : m = 43 := by omega
    subst this; exact triple_alt2_exc_3_52
  · have : m = 22 := by omega
    subst this; exact triple_alt2_exc_4_33
  · have : m = 65 := by omega
    subst this; exact triple_alt2_exc_5_78
  · have : m = 47 := by omega
    subst this; exact triple_alt2_exc_10_70
  · have : m = 349 := by omega
    subst this; exact triple_alt2_exc_33_418

end TripleAlt2Sector

/-! ## Section 3: Single Double (`k = 1`) on Reversal-Odd `Λ³ V₀` (`eq:U1`-`eq:U4`) -/

section TripleK1Alt3Sector

/-- Unprojected reversal-odd vector `U = 2 C(g₀,2) + 2 C(g₃,2) + (g₀ + g₃)(g₁ + g₂)` on `Λ³ ℝⁿ`. -/
noncomputable def UAlt3 (n : ℕ) : AltVec n 3 :=
  (2 : ℝ) • gM4 n 2 0 0 0 + (2 : ℝ) • gM4 n 0 0 0 2 +
    gM4 n 1 1 0 0 + gM4 n 1 0 1 0 + gM4 n 0 1 0 1 + gM4 n 0 0 1 1

/-- Unprojected reversal-odd vector `V = g₂ g₃ - g₁ g₂ + g₀ g₃ + g₀ g₁` on `Λ³ ℝⁿ`. -/
noncomputable def VAlt3 (n : ℕ) : AltVec n 3 :=
  gM4 n 0 0 1 1 - gM4 n 0 1 1 0 + gM4 n 1 0 0 1 + gM4 n 1 1 0 0

lemma gM4_revAlt {n : ℕ} (_hn : 3 ≤ n) (a0 a1 a2 a3 : ℕ) :
    revAlt n 3 (gM4 n a0 a1 a2 a3) = -(gM4 n a3 a2 a1 a0) := by
  funext S
  rw [revAlt_apply]
  have h3c : (3 : ℕ).choose 2 = 3 := by decide
  rw [h3c]
  have hpow : (-1 : ℝ) ^ (3 : ℕ) = -1 := by norm_num
  rw [hpow, neg_one_mul]
  change -(gM4 n a0 a1 a2 a3 (mapAltIdx (revPerm n) S)) = -(gM4 n a3 a2 a1 a0 S)
  congr 1
  simp only [gM4_apply]
  rw [gapVec_mapAltIdx_revPerm S 0, gapVec_mapAltIdx_revPerm S 1,
    gapVec_mapAltIdx_revPerm S 2, gapVec_mapAltIdx_revPerm S 3]
  have h0 : (0 : Fin 4).rev = 3 := by decide
  have h1 : (1 : Fin 4).rev = 2 := by decide
  have h2 : (2 : Fin 4).rev = 1 := by decide
  have h3 : (3 : Fin 4).rev = 0 := by decide
  rw [h0, h1, h2, h3]; ring

lemma projRevAlt_PUAlt3 {n : ℕ} (hn : 3 ≤ n) :
    projRevAlt n 2 (-1) (projAlt n 2 (UAlt3 n)) = projAlt n 2 (UAlt3 n) := by
  have hrev : revAlt n 3 (UAlt3 n) = -(UAlt3 n) := by
    unfold UAlt3
    simp only [map_add, map_smul, gM4_revAlt hn]
    funext S; simp; ring
  have h1 : projRevAlt n 2 (-1) (UAlt3 n) = projAlt n 2 (UAlt3 n) := by
    change projAlt n 2 ((1 / 2 : ℝ) • (UAlt3 n + (-1 : ℝ) • revAlt n 3 (UAlt3 n))) = projAlt n 2 (UAlt3 n)
    rw [hrev]
    have hsm : (1 / 2 : ℝ) • (UAlt3 n + (-1 : ℝ) • -UAlt3 n) = UAlt3 n := by
      funext S; simp; ring
    rw [hsm]
  rw [← h1, projRevAlt_idem (by omega) (by norm_num)]

lemma projRevAlt_PVAlt3 {n : ℕ} (hn : 3 ≤ n) :
    projRevAlt n 2 (-1) (projAlt n 2 (VAlt3 n)) = projAlt n 2 (VAlt3 n) := by
  have hrev : revAlt n 3 (VAlt3 n) = -(VAlt3 n) := by
    unfold VAlt3
    simp only [map_add, map_sub, gM4_revAlt hn]
    funext S; simp; ring
  have h1 : projRevAlt n 2 (-1) (VAlt3 n) = projAlt n 2 (VAlt3 n) := by
    change projAlt n 2 ((1 / 2 : ℝ) • (VAlt3 n + (-1 : ℝ) • revAlt n 3 (VAlt3 n))) = projAlt n 2 (VAlt3 n)
    rw [hrev]
    have hsm : (1 / 2 : ℝ) • (VAlt3 n + (-1 : ℝ) • -VAlt3 n) = VAlt3 n := by
      funext S; simp; ring
    rw [hsm]
  rw [← h1, projRevAlt_idem (by omega) (by norm_num)]

/-- Any constant vector on `Λ³ ℝⁿ` is killed by `projAlt n 2` (since `wedgeU n 2 1 = 1`!). -/
lemma projAlt_const_r3 {n : ℕ} (hn : 3 ≤ n) (c : ℝ) :
    projAlt n 2 (fun _ : AltIdx n 3 => c) = 0 := by
  have h1 : (fun _ : AltIdx n 3 => c) = wedgeU n 2 (fun _ : AltIdx n 2 => c) := by
    funext S
    unfold wedgeU
    let e := S.1.orderEmbOfFin S.2
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    have h02 : e 0 < e 2 := lt_trans h01 h12
    have hS : S.1 = {e 0, e 1, e 2} := by
      ext x; have hr := Finset.range_orderEmbOfFin S.1 S.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hx' : x ∈ Set.range e := by rw [hr]; exact hx
        rcases hx' with ⟨idx, rfl⟩; fin_cases idx <;> simp
      · rintro (rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S.1 S.2 _
    have hm0 : e 0 ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 0
    have hm1 : e 1 ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 1
    have hm2 : e 2 ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 2
    change c = ∑ x : Fin n, if hx : x ∈ S.1 then
      insertSign (S.1.erase x) x * c else 0
    rw [← Finset.sum_subset (Finset.subset_univ ({e 0, e 1, e 2} : Finset (Fin n)))
      (fun x _ hx => dite_eq_right (by rwa [hS]))]
    rw [Finset.sum_insert (by simp [ne_of_lt h01, ne_of_lt h02]),
      Finset.sum_insert (by simp [ne_of_lt h12]), Finset.sum_singleton,
      dite_eq_left hm0, dite_eq_left hm1, dite_eq_left hm2]
    have hs0 : insertSign (S.1.erase (e 0)) (e 0) = 1 := by
      unfold insertSign
      have : (S.1.erase (e 0)).filter (fun y => y < e 0) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
        rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro ⟨⟨hne, rfl | rfl | rfl⟩, hlt⟩
        · exact hne rfl
        · exact lt_asymm h01 hlt
        · exact lt_asymm h02 hlt
      rw [this, Finset.card_empty, pow_zero]
    have hs1 : insertSign (S.1.erase (e 1)) (e 1) = -1 := by
      unfold insertSign
      have : (S.1.erase (e 1)).filter (fun y => y < e 1) = {e 0} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
        rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hne, rfl | rfl | rfl⟩, hlt⟩
          · rfl
          · exact absurd rfl hne
          · exact absurd hlt (lt_asymm h12)
        · rintro rfl; exact ⟨⟨ne_of_lt h01, Or.inl rfl⟩, h01⟩
      rw [this, Finset.card_singleton, pow_one]
    have hs2 : insertSign (S.1.erase (e 2)) (e 2) = 1 := by
      unfold insertSign
      have : (S.1.erase (e 2)).filter (fun y => y < e 2) = {e 0, e 1} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hne, rfl | rfl | rfl⟩, _⟩
          · left; rfl
          · right; rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · exact ⟨⟨ne_of_lt h02, Or.inl rfl⟩, h02⟩
          · exact ⟨⟨ne_of_lt h12, Or.inr (Or.inl rfl)⟩, h12⟩
      rw [this, Finset.card_pair (ne_of_lt h01)]; norm_num
    rw [hs0, hs1, hs2]; ring
  rw [h1, projAlt_wedgeU (by omega)]

/-- Exact Gram matrix `G` in `eq:U3` for `(P UAlt3, P VAlt3)`. -/
def G3_mat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let nq : ℚ := n
  let pref : ℚ := (nq + 1) * (nq - 1) * (nq - 2) * (nq - 3) * (nq - 4) / 2520
  !![pref * (9 * nq ^ 2 - 49 * nq + 90) / 2, pref * (30 - 13 * nq);
     pref * (30 - 13 * nq), pref * (nq ^ 2 - 2 * nq + 20)]

/-- Exact weight matrix `W` in `eq:U2` for `k = 1, m = n - 5 ≥ 1`. -/
def W3_mat (m : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let mq : ℚ := m
  !![1 + 3 / mq, 3 / mq;
     3 / mq, 3 / 2 + 3 / mq]

lemma G3_mat_det_pos {n : ℕ} (hn : 6 ≤ n) :
    (0 : ℚ) < G3_mat n 0 0 * G3_mat n 1 1 - G3_mat n 0 1 * G3_mat n 1 0 := by
  have hn' : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hfac : G3_mat n 0 0 * G3_mat n 1 1 - G3_mat n 0 1 * G3_mat n 1 0 =
      (((n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / 2520) ^ 2 *
        ((9 * (n : ℚ) ^ 4 - 67 * (n : ℚ) ^ 3 + 30 * (n : ℚ) ^ 2 + 400 * (n : ℚ)) / 2) := by
    simp only [G3_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hfac]
  have hpref : (0 : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / 2520 := by
    have : (0 : ℚ) < (n : ℚ) - 4 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 3 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 2 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    positivity
  have hpoly : (0 : ℚ) < 9 * (n : ℚ) ^ 4 - 67 * (n : ℚ) ^ 3 + 30 * (n : ℚ) ^ 2 + 400 * (n : ℚ) := by
    have ht : (0 : ℚ) ≤ (n : ℚ) - 6 := by linarith
    have hre : 9 * (n : ℚ) ^ 4 - 67 * (n : ℚ) ^ 3 + 30 * (n : ℚ) ^ 2 + 400 * (n : ℚ) =
        9 * ((n : ℚ) - 6) ^ 4 + 149 * ((n : ℚ) - 6) ^ 3 + 768 * ((n : ℚ) - 6) ^ 2 +
          1300 * ((n : ℚ) - 6) + 672 := by ring
    rw [hre]; positivity
  exact mul_pos (sq_pos_of_pos hpref) (by linarith)

lemma iotaU_UAlt3 {n : ℕ} (hn : 3 ≤ n) :
    iotaU n 2 (UAlt3 n) =
      (3 : ℝ) • gM3 n 3 0 0 + (3 : ℝ) • gM3 n 0 0 3 +
      (3 : ℝ) • gM3 n 2 0 1 + (3 : ℝ) • gM3 n 1 0 2 +
      (2 : ℝ) • gM3 n 1 1 1 -
      gM3 n 2 1 0 - gM3 n 0 1 2 -
      (2 : ℝ) • gM3 n 1 2 0 - (2 : ℝ) • gM3 n 0 2 1 := by
  unfold UAlt3
  simp only [map_add, map_smul, iotaU_gM4 hn]
  funext S; simp; ring

lemma iotaU_VAlt3 {n : ℕ} (hn : 3 ≤ n) :
    iotaU n 2 (VAlt3 n) =
      gM3 n 3 0 0 + gM3 n 0 0 3 + gM3 n 0 3 0 +
      gM3 n 2 0 1 + gM3 n 1 0 2 + gM3 n 1 1 1 -
      gM3 n 2 1 0 - gM3 n 0 1 2 - gM3 n 1 2 0 - gM3 n 0 2 1 := by
  unfold VAlt3
  simp only [map_add, map_sub, iotaU_gM4 hn]
  funext S; simp; ring

set_option maxHeartbeats 600000 in
lemma vecDot_PU_PU {n : ℕ} (hn : 6 ≤ n) :
    vecDot (projAlt n 2 (UAlt3 n)) (projAlt n 2 (UAlt3 n)) = (G3_mat n 0 0 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rw [vecDot_projAlt_projAlt hn1]
  have hraw : vecDot (UAlt3 n) (UAlt3 n) =
      12 * (n.choose 5 : ℝ) + 104 * (n.choose 6 : ℝ) + 156 * (n.choose 7 : ℝ) := by
    unfold UAlt3
    simp only [vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM4 hn3]
    norm_num [Finset.sum_range_succ, Nat.choose]; ring
  have hiota : vecDot (iotaU n 2 (UAlt3 n)) (iotaU n 2 (UAlt3 n)) =
      50 * (n.choose 5 : ℝ) + 636 * (n.choose 6 : ℝ) + 1698 * (n.choose 7 : ℝ) + 1176 * (n.choose 8 : ℝ) := by
    let U1 : AltVec n 2 := (3 : ℝ) • gM3 n 3 0 0 + (3 : ℝ) • gM3 n 0 0 3 + (3 : ℝ) • gM3 n 2 0 1
    let U2 : AltVec n 2 := (3 : ℝ) • gM3 n 1 0 2 + (2 : ℝ) • gM3 n 1 1 1 - gM3 n 2 1 0
    let U3 : AltVec n 2 := (-1 : ℝ) • gM3 n 0 1 2 - (2 : ℝ) • gM3 n 1 2 0 - (2 : ℝ) • gM3 n 0 2 1
    have hsplit : iotaU n 2 (UAlt3 n) = U1 + U2 + U3 := by
      rw [iotaU_UAlt3 hn3]; funext S; dsimp only [U1, U2, U3]; simp; ring
    have h11 : vecDot U1 U1 = 27 * (n.choose 5 : ℝ) + 342 * (n.choose 6 : ℝ) + 972 * (n.choose 7 : ℝ) + 738 * (n.choose 8 : ℝ) := by
      dsimp only [U1]; simp only [vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h12 : vecDot U1 U2 = 63 * (n.choose 6 : ℝ) + 267 * (n.choose 7 : ℝ) + 240 * (n.choose 8 : ℝ) := by
      dsimp only [U1, U2]; simp only [vecDot_add_left, vecDot_add_right, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h13 : vecDot U1 U3 = -9 * (n.choose 6 : ℝ) - 96 * (n.choose 7 : ℝ) - 132 * (n.choose 8 : ℝ) := by
      dsimp only [U1, U3]; simp only [vecDot_add_left, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h22 : vecDot U2 U2 = 14 * (n.choose 5 : ℝ) + 120 * (n.choose 6 : ℝ) + 272 * (n.choose 7 : ℝ) + 182 * (n.choose 8 : ℝ) := by
      dsimp only [U2]; simp only [vecDot_add_left, vecDot_add_right, vecDot_sub_left, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h23 : vecDot U2 U3 = -15 * (n.choose 6 : ℝ) - 77 * (n.choose 7 : ℝ) - 82 * (n.choose 8 : ℝ) := by
      dsimp only [U2, U3]; simp only [vecDot_add_left, vecDot_sub_left, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h33 : vecDot U3 U3 = 9 * (n.choose 5 : ℝ) + 96 * (n.choose 6 : ℝ) + 266 * (n.choose 7 : ℝ) + 204 * (n.choose 8 : ℝ) := by
      dsimp only [U3]; simp only [vecDot_sub_left, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    rw [hsplit]
    simp only [vecDot_add_left, vecDot_add_right]
    rw [vecDot_comm U2 U1, vecDot_comm U3 U1, vecDot_comm U3 U2, h11, h12, h13, h22, h23, h33]; ring
  rw [hraw, hiota, choose_cast_5 (by omega), choose_cast_6 (by omega), choose_cast_7 (by omega), choose_cast_8 (by omega)]
  simp only [G3_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
  push_cast
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hnne]; ring

set_option maxHeartbeats 600000 in
lemma vecDot_PU_PV {n : ℕ} (hn : 6 ≤ n) :
    vecDot (projAlt n 2 (UAlt3 n)) (projAlt n 2 (VAlt3 n)) = (G3_mat n 0 1 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rw [vecDot_projAlt_projAlt hn1]
  have hraw : vecDot (UAlt3 n) (VAlt3 n) =
      2 * (n.choose 5 : ℝ) + 28 * (n.choose 6 : ℝ) + 42 * (n.choose 7 : ℝ) := by
    unfold UAlt3 VAlt3
    simp only [vecDot_add_left, vecDot_add_right, vecDot_sub_right, vecDot_smul_left, vecDot_gM4 hn3]
    norm_num [Finset.sum_range_succ, Nat.choose]; ring
  have hiota : vecDot (iotaU n 2 (UAlt3 n)) (iotaU n 2 (VAlt3 n)) =
      20 * (n.choose 5 : ℝ) + 216 * (n.choose 6 : ℝ) + 516 * (n.choose 7 : ℝ) + 336 * (n.choose 8 : ℝ) := by
    let U1 : AltVec n 2 := (3 : ℝ) • gM3 n 3 0 0 + (3 : ℝ) • gM3 n 0 0 3 + (3 : ℝ) • gM3 n 2 0 1
    let U2 : AltVec n 2 := (3 : ℝ) • gM3 n 1 0 2 + (2 : ℝ) • gM3 n 1 1 1 - gM3 n 2 1 0
    let U3 : AltVec n 2 := (-1 : ℝ) • gM3 n 0 1 2 - (2 : ℝ) • gM3 n 1 2 0 - (2 : ℝ) • gM3 n 0 2 1
    let V1 : AltVec n 2 := gM3 n 3 0 0 + gM3 n 0 0 3 + gM3 n 0 3 0
    let V2 : AltVec n 2 := gM3 n 2 0 1 + gM3 n 1 0 2 + gM3 n 1 1 1
    let V3 : AltVec n 2 := (-1 : ℝ) • gM3 n 2 1 0 - gM3 n 0 1 2 - gM3 n 1 2 0 - gM3 n 0 2 1
    have hsplitU : iotaU n 2 (UAlt3 n) = U1 + U2 + U3 := by
      rw [iotaU_UAlt3 hn3]; funext S; dsimp only [U1, U2, U3]; simp; ring
    have hsplitV : iotaU n 2 (VAlt3 n) = V1 + V2 + V3 := by
      rw [iotaU_VAlt3 hn3]; funext S; dsimp only [V1, V2, V3]; simp; ring
    have h11 : vecDot U1 V1 = 6 * (n.choose 5 : ℝ) + 81 * (n.choose 6 : ℝ) + 225 * (n.choose 7 : ℝ) + 177 * (n.choose 8 : ℝ) := by
      dsimp only [U1, V1]; simp only [vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h12 : vecDot U1 V2 = 3 * (n.choose 5 : ℝ) + 60 * (n.choose 6 : ℝ) + 219 * (n.choose 7 : ℝ) + 189 * (n.choose 8 : ℝ) := by
      dsimp only [U1, V2]; simp only [vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h13 : vecDot U1 V3 = -21 * (n.choose 6 : ℝ) - 123 * (n.choose 7 : ℝ) - 138 * (n.choose 8 : ℝ) := by
      dsimp only [U1, V3]; simp only [vecDot_add_left, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h21 : vecDot U2 V1 = 6 * (n.choose 6 : ℝ) + 48 * (n.choose 7 : ℝ) + 54 * (n.choose 8 : ℝ) := by
      dsimp only [U2, V1]; simp only [vecDot_add_left, vecDot_add_right, vecDot_sub_left, vecDot_smul_left, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h22 : vecDot U2 V2 = 5 * (n.choose 5 : ℝ) + 59 * (n.choose 6 : ℝ) + 148 * (n.choose 7 : ℝ) + 106 * (n.choose 8 : ℝ) := by
      dsimp only [U2, V2]; simp only [vecDot_add_left, vecDot_add_right, vecDot_sub_left, vecDot_smul_left, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h23 : vecDot U2 V3 = (n.choose 5 : ℝ) - 7 * (n.choose 6 : ℝ) - 56 * (n.choose 7 : ℝ) - 64 * (n.choose 8 : ℝ) := by
      dsimp only [U2, V3]; simp only [vecDot_add_left, vecDot_sub_left, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h31 : vecDot U3 V1 = -15 * (n.choose 6 : ℝ) - 75 * (n.choose 7 : ℝ) - 75 * (n.choose 8 : ℝ) := by
      dsimp only [U3, V1]; simp only [vecDot_add_right, vecDot_sub_left, vecDot_smul_left, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h32 : vecDot U3 V2 = -11 * (n.choose 6 : ℝ) - 55 * (n.choose 7 : ℝ) - 59 * (n.choose 8 : ℝ) := by
      dsimp only [U3, V2]; simp only [vecDot_add_right, vecDot_sub_left, vecDot_smul_left, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h33 : vecDot U3 V3 = 5 * (n.choose 5 : ℝ) + 64 * (n.choose 6 : ℝ) + 185 * (n.choose 7 : ℝ) + 146 * (n.choose 8 : ℝ) := by
      dsimp only [U3, V3]; simp only [vecDot_sub_left, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    rw [hsplitU, hsplitV]
    simp only [vecDot_add_left, vecDot_add_right]
    rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]; ring
  rw [hraw, hiota, choose_cast_5 (by omega), choose_cast_6 (by omega), choose_cast_7 (by omega), choose_cast_8 (by omega)]
  simp only [G3_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hnne]; ring

set_option maxHeartbeats 600000 in
lemma vecDot_PV_PV {n : ℕ} (hn : 6 ≤ n) :
    vecDot (projAlt n 2 (VAlt3 n)) (projAlt n 2 (VAlt3 n)) = (G3_mat n 1 1 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rw [vecDot_projAlt_projAlt hn1]
  have hraw : vecDot (VAlt3 n) (VAlt3 n) =
      4 * (n.choose 5 : ℝ) + 16 * (n.choose 6 : ℝ) + 16 * (n.choose 7 : ℝ) := by
    unfold VAlt3
    simp only [vecDot_add_left, vecDot_add_right, vecDot_sub_left, vecDot_sub_right, vecDot_gM4 hn3]
    norm_num [Finset.sum_range_succ, Nat.choose]; ring
  have hiota : vecDot (iotaU n 2 (VAlt3 n)) (iotaU n 2 (VAlt3 n)) =
      10 * (n.choose 5 : ℝ) + 92 * (n.choose 6 : ℝ) + 190 * (n.choose 7 : ℝ) + 112 * (n.choose 8 : ℝ) := by
    let V1 : AltVec n 2 := gM3 n 3 0 0 + gM3 n 0 0 3 + gM3 n 0 3 0
    let V2 : AltVec n 2 := gM3 n 2 0 1 + gM3 n 1 0 2 + gM3 n 1 1 1
    let V3 : AltVec n 2 := (-1 : ℝ) • gM3 n 2 1 0 - gM3 n 0 1 2 - gM3 n 1 2 0 - gM3 n 0 2 1
    have hsplitV : iotaU n 2 (VAlt3 n) = V1 + V2 + V3 := by
      rw [iotaU_VAlt3 hn3]; funext S; dsimp only [V1, V2, V3]; simp; ring
    have h11 : vecDot V1 V1 = 3 * (n.choose 5 : ℝ) + 36 * (n.choose 6 : ℝ) + 90 * (n.choose 7 : ℝ) + 66 * (n.choose 8 : ℝ) := by
      dsimp only [V1]; simp only [vecDot_add_left, vecDot_add_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h12 : vecDot V1 V2 = 6 * (n.choose 6 : ℝ) + 39 * (n.choose 7 : ℝ) + 42 * (n.choose 8 : ℝ) := by
      dsimp only [V1, V2]; simp only [vecDot_add_left, vecDot_add_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h13 : vecDot V1 V3 = -12 * (n.choose 6 : ℝ) - 60 * (n.choose 7 : ℝ) - 60 * (n.choose 8 : ℝ) := by
      dsimp only [V1, V3]; simp only [vecDot_add_left, vecDot_sub_right, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h22 : vecDot V2 V2 = 3 * (n.choose 5 : ℝ) + 38 * (n.choose 6 : ℝ) + 100 * (n.choose 7 : ℝ) + 74 * (n.choose 8 : ℝ) := by
      dsimp only [V2]; simp only [vecDot_add_left, vecDot_add_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h23 : vecDot V2 V3 = -10 * (n.choose 6 : ℝ) - 50 * (n.choose 7 : ℝ) - 52 * (n.choose 8 : ℝ) := by
      dsimp only [V2, V3]; simp only [vecDot_add_left, vecDot_sub_right, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    have h33 : vecDot V3 V3 = 4 * (n.choose 5 : ℝ) + 50 * (n.choose 6 : ℝ) + 142 * (n.choose 7 : ℝ) + 112 * (n.choose 8 : ℝ) := by
      dsimp only [V3]; simp only [vecDot_sub_left, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right, vecDot_gM3 hn2]
      norm_num [Finset.sum_range_succ, Nat.choose]; ring
    rw [hsplitV]
    simp only [vecDot_add_left, vecDot_add_right]
    rw [vecDot_comm V2 V1, vecDot_comm V3 V1, vecDot_comm V3 V2, h11, h12, h13, h22, h23, h33]; ring
  rw [hraw, hiota, choose_cast_5 (by omega), choose_cast_6 (by omega), choose_cast_7 (by omega), choose_cast_8 (by omega)]
  simp only [G3_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one]
  push_cast
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hnne]; ring

/-- Computable helper to build an `Equiv.Perm (Fin 5)` with explicit inverse. -/
def mkPerm5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Fin 5)
    (hl : ∀ x : Fin 5, ![b0, b1, b2, b3, b4] (![a0, a1, a2, a3, a4] x) = x)
    (hr : ∀ x : Fin 5, ![a0, a1, a2, a3, a4] (![b0, b1, b2, b3, b4] x) = x) :
    Equiv.Perm (Fin 5) :=
  ⟨![a0, a1, a2, a3, a4], ![b0, b1, b2, b3, b4], hl, hr⟩

/-- The 10 interleavings `w : Equiv.Perm (Fin 5)` with `w 0 < w 1 < w 2` and `w 3 < w 4`. -/
def inter5 : Fin 10 → Equiv.Perm (Fin 5)
  | ⟨0, _⟩ => mkPerm5 0 1 2 3 4 0 1 2 3 4 (by decide) (by decide)
  | ⟨1, _⟩ => mkPerm5 0 1 3 2 4 0 1 3 2 4 (by decide) (by decide)
  | ⟨2, _⟩ => mkPerm5 0 1 4 2 3 0 1 3 4 2 (by decide) (by decide)
  | ⟨3, _⟩ => mkPerm5 0 2 3 1 4 0 3 1 2 4 (by decide) (by decide)
  | ⟨4, _⟩ => mkPerm5 0 2 4 1 3 0 3 1 4 2 (by decide) (by decide)
  | ⟨5, _⟩ => mkPerm5 0 3 4 1 2 0 3 4 1 2 (by decide) (by decide)
  | ⟨6, _⟩ => mkPerm5 1 2 3 0 4 3 0 1 2 4 (by decide) (by decide)
  | ⟨7, _⟩ => mkPerm5 1 2 4 0 3 3 0 1 4 2 (by decide) (by decide)
  | ⟨8, _⟩ => mkPerm5 1 3 4 0 2 3 0 4 1 2 (by decide) (by decide)
  | ⟨9, _⟩ => mkPerm5 2 3 4 0 1 3 4 0 1 2 (by decide) (by decide)

lemma orderEmbOfFin_eq_of_strictMono_tps {n r : ℕ} {S : Finset (Fin n)} (hS : S.card = r)
    (f : Fin r → Fin n) (hf : StrictMono f) (hmem : ∀ k, f k ∈ S) :
    ∀ k : Fin r, S.orderEmbOfFin hS k = f k := by
  let g : Fin r → S := fun k => ⟨f k, hmem k⟩
  have hg_mono : StrictMono g := fun _ _ hab => hf hab
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_mono.injective, by rw [Fintype.card_fin, Fintype.card_coe, hS]⟩
  let iso1 : Fin r ≃o S := S.orderIsoOfFin hS
  let iso2 : Fin r ≃o S := ⟨Equiv.ofBijective g hg_bij, fun {_ _} => hg_mono.le_iff_le⟩
  have heq : iso1 = iso2 := Subsingleton.elim _ _
  intro k
  exact congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp heq) k)

lemma inter5_mono (idx : Fin 10) :
    inter5 idx 0 < inter5 idx 1 ∧ inter5 idx 1 < inter5 idx 2 ∧ inter5 idx 3 < inter5 idx 4 := by
  fin_cases idx <;> decide

lemma inter5_bijective :
    Function.Bijective (fun idx : Fin 10 =>
      (⟨inter5 idx, inter5_mono idx⟩ :
        { w : Equiv.Perm (Fin 5) // w 0 < w 1 ∧ w 1 < w 2 ∧ w 3 < w 4 })) := by
  constructor
  · intro i j hij
    have h := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  · rintro ⟨w, hw01, hw12, hw34⟩
    have hlt01 : (w 0).val < (w 1).val := hw01
    have hlt12 : (w 1).val < (w 2).val := hw12
    have hlt34 : (w 3).val < (w 4).val := hw34
    have huniq : ∀ (idx : Fin 10),
        w 0 = inter5 idx 0 → w 1 = inter5 idx 1 → w 2 = inter5 idx 2 →
        (⟨inter5 idx, inter5_mono idx⟩ :
          { w : Equiv.Perm (Fin 5) // w 0 < w 1 ∧ w 1 < w 2 ∧ w 3 < w 4 }) = ⟨w, hw01, hw12, hw34⟩ := by
      intro idx h0 h1 h2
      apply Subtype.ext; ext x
      have hne3 : ∀ k : Fin 3, w 3 ≠ w ⟨k.val, by omega⟩ := fun k h => by
        have h1 := congrArg Fin.val (w.injective h); have hk := k.isLt; change (3 : ℕ) = k.val at h1; omega
      have hne4 : ∀ k : Fin 3, w 4 ≠ w ⟨k.val, by omega⟩ := fun k h => by
        have h1 := congrArg Fin.val (w.injective h); have hk := k.isLt; change (4 : ℕ) = k.val at h1; omega
      have hne3' : ∀ k : Fin 3, inter5 idx 3 ≠ inter5 idx ⟨k.val, by omega⟩ := fun k h => by
        have h1 := congrArg Fin.val ((inter5 idx).injective h); have hk := k.isLt; change (3 : ℕ) = k.val at h1; omega
      have hne4' : ∀ k : Fin 3, inter5 idx 4 ≠ inter5 idx ⟨k.val, by omega⟩ := fun k h => by
        have h1 := congrArg Fin.val ((inter5 idx).injective h); have hk := k.isLt; change (4 : ℕ) = k.val at h1; omega
      have h34_i := (inter5_mono idx).2.2
      have h30 : (w 3).val ≠ (w 0).val := fun h => hne3 0 (Fin.ext h)
      have h31 : (w 3).val ≠ (w 1).val := fun h => hne3 1 (Fin.ext h)
      have h32 : (w 3).val ≠ (w 2).val := fun h => hne3 2 (Fin.ext h)
      have h40 : (w 4).val ≠ (w 0).val := fun h => hne4 0 (Fin.ext h)
      have h41 : (w 4).val ≠ (w 1).val := fun h => hne4 1 (Fin.ext h)
      have h42 : (w 4).val ≠ (w 2).val := fun h => hne4 2 (Fin.ext h)
      have hi30 : (inter5 idx 3).val ≠ (inter5 idx 0).val := fun h => hne3' 0 (Fin.ext h)
      have hi31 : (inter5 idx 3).val ≠ (inter5 idx 1).val := fun h => hne3' 1 (Fin.ext h)
      have hi32 : (inter5 idx 3).val ≠ (inter5 idx 2).val := fun h => hne3' 2 (Fin.ext h)
      have hi40 : (inter5 idx 4).val ≠ (inter5 idx 0).val := fun h => hne4' 0 (Fin.ext h)
      have hi41 : (inter5 idx 4).val ≠ (inter5 idx 1).val := fun h => hne4' 1 (Fin.ext h)
      have hi42 : (inter5 idx 4).val ≠ (inter5 idx 2).val := fun h => hne4' 2 (Fin.ext h)
      have hv0 : (w 0).val = (inter5 idx 0).val := congrArg Fin.val h0
      have hv1 : (w 1).val = (inter5 idx 1).val := congrArg Fin.val h1
      have hv2 : (w 2).val = (inter5 idx 2).val := congrArg Fin.val h2
      fin_cases x
      · exact hv0.symm
      · exact hv1.symm
      · exact hv2.symm
      · change (inter5 idx 3).val = (w 3).val; omega
      · change (inter5 idx 4).val = (w 4).val; omega
    have hv0 : (w 0).val ≤ 2 := by omega
    have hv1 : (w 1).val ≤ 3 := by omega
    have hv2 : (w 2).val ≤ 4 := by omega
    have hcases :
        ((w 0).val = 0 ∧ (w 1).val = 1 ∧ (w 2).val = 2) ∨
        ((w 0).val = 0 ∧ (w 1).val = 1 ∧ (w 2).val = 3) ∨
        ((w 0).val = 0 ∧ (w 1).val = 1 ∧ (w 2).val = 4) ∨
        ((w 0).val = 0 ∧ (w 1).val = 2 ∧ (w 2).val = 3) ∨
        ((w 0).val = 0 ∧ (w 1).val = 2 ∧ (w 2).val = 4) ∨
        ((w 0).val = 0 ∧ (w 1).val = 3 ∧ (w 2).val = 4) ∨
        ((w 0).val = 1 ∧ (w 1).val = 2 ∧ (w 2).val = 3) ∨
        ((w 0).val = 1 ∧ (w 1).val = 2 ∧ (w 2).val = 4) ∨
        ((w 0).val = 1 ∧ (w 1).val = 3 ∧ (w 2).val = 4) ∨
        ((w 0).val = 2 ∧ (w 1).val = 3 ∧ (w 2).val = 4) := by
      have htri : ∀ a b c : ℕ, a < b → b < c → c < 5 →
          (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 4) ∨
          (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨ (a = 0 ∧ b = 3 ∧ c = 4) ∨
          (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 1 ∧ b = 3 ∧ c = 4) ∨
          (a = 2 ∧ b = 3 ∧ c = 4) := by
        intro a b c h1 h2 h3
        have ha : a < 5 := by omega
        have hb : b < 5 := by omega
        interval_cases a <;> interval_cases b <;> interval_cases c <;> simp
      exact htri _ _ _ hlt01 hlt12 (w 2).isLt
    rcases hcases with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ |
      ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
    · exact ⟨0, huniq 0 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩
    · exact ⟨1, huniq 1 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩
    · exact ⟨2, huniq 2 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩
    · exact ⟨3, huniq 3 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩
    · exact ⟨4, huniq 4 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩
    · exact ⟨5, huniq 5 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩
    · exact ⟨6, huniq 6 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩
    · exact ⟨7, huniq 7 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩
    · exact ⟨8, huniq 8 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩
    · exact ⟨9, huniq 9 (Fin.ext a) (Fin.ext b) (Fin.ext c)⟩

/-- Embed a `Fin 5` core `3`-subset `A_c` into `AltIdx (5 + m) 3`. -/
def embedCore3 (m : ℕ) (A_c : AltIdx 5 3) : AltIdx (5 + m) 3 :=
  ⟨A_c.1.map ⟨fun x : Fin 5 => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (congrArg Fin.val h : _)⟩, by
    rw [Finset.card_map, A_c.2]⟩

/-- Order-type formula for ANY core `3`-subset `A_c : AltIdx 5 3` of `tripleFamilyPartition 1 m`:
each of the 10 interleavings `inter5 idx` contributes `permSetSign (inter5 idx) A_c.1` times the
gap monomial `gapMonom (gapVec (mapAltIdx (inter5 idx) A_c))` multiplied by `m!`. -/
theorem K_col_triple1_core_r3 (m : ℕ) (A_c : AltIdx 5 3) (S : AltIdx (5 + m) 3) :
    let n := 5 + m
    let L : List ℕ := 3 :: (List.replicate 1 2 ++ List.replicate m 1)
    have hsumL : L.sum = n := by simp [L]; omega
    evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis (embedCore3 m A_c)) S =
      (m.factorial : ℝ) * ∑ idx : Fin 10,
        permSetSign (inter5 idx) A_c.1 *
          gapMonom (gapVec (mapAltIdx (inter5 idx) A_c)) S := by
  intro n L hsumL
  rw [evalRep_rhoAlt_K_stdBasis]
  let A := embedCore3 m A_c
  let emb5 : Fin 5 ↪ Fin n := ⟨fun x => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (congrArg Fin.val h : _)⟩
  -- Characterize LabeledWord L hsumL: u.1 is a perm of Fin n with u(0)<u(1)<u(2) and u(3)<u(4)!
  have hblk_L : ∀ x : Fin n,
      (blockOf L hsumL x).val = if x.val < 3 then 0 else if x.val < 5 then 1 else 2 + (x.val - 5) := by
    intro x
    change blockOfAux (3 :: (2 :: List.replicate m 1)) 0 x.val = _
    simp only [blockOfAux, zero_add]
    by_cases h3 : x.val < 3
    · rw [ite_eq_left h3, ite_eq_left h3]
    · rw [ite_eq_right h3, ite_eq_right h3]
      by_cases h5 : x.val < 5
      · rw [ite_eq_left h5, ite_eq_left h5]
      · rw [ite_eq_right h5, ite_eq_right h5]
        have haux : ∀ (j off v : ℕ), off ≤ v → v < off + j →
            blockOfAux (List.replicate j 1) off v = v - off := by
          intro j; induction j with
          | zero => intros; omega
          | succ j ih =>
              intro off v h1 h2; simp only [List.replicate_succ, blockOfAux]
              by_cases hv : v < off + 1
              · rw [ite_eq_left hv]; omega
              · rw [ite_eq_right hv, ih (off + 1) v (by omega) (by omega)]; omega
        rw [haux m 5 x.val (by omega) (by omega)]; omega
  have hword_iff : ∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, blockOf L hsumL x = blockOf L hsumL y → x < y → σ x < σ y) ↔
      (σ (emb5 0) < σ (emb5 1) ∧ σ (emb5 1) < σ (emb5 2) ∧ σ (emb5 3) < σ (emb5 4)) := by
    intro σ
    constructor
    · intro h
      have hemb : ∀ j : Fin 5, (emb5 j).val = j.val := fun _ => rfl
      refine ⟨h (emb5 0) (emb5 1) (Fin.ext (by simp only [hblk_L, hemb]; decide))
          (by dsimp [emb5]; exact Fin.mk_lt_mk.mpr (by decide)),
        h (emb5 1) (emb5 2) (Fin.ext (by simp only [hblk_L, hemb]; decide))
          (by dsimp [emb5]; exact Fin.mk_lt_mk.mpr (by decide)),
        h (emb5 3) (emb5 4) (Fin.ext (by simp only [hblk_L, hemb]; decide))
          (by dsimp [emb5]; exact Fin.mk_lt_mk.mpr (by decide))⟩
    · rintro ⟨h01, h12, h34⟩ x y hblk hxy
      have hv := congrArg Fin.val hblk
      rw [hblk_L x, hblk_L y] at hv
      have hxyv : x.val < y.val := hxy
      by_cases hx3 : x.val < 3
      · rw [ite_eq_left hx3] at hv
        have hy3 : y.val < 3 := by by_contra hy; rw [ite_eq_right hy] at hv; split_ifs at hv; omega
        have hcases : (x = emb5 0 ∧ y = emb5 1) ∨ (x = emb5 0 ∧ y = emb5 2) ∨ (x = emb5 1 ∧ y = emb5 2) := by
          have : (x.val = 0 ∧ y.val = 1) ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 2) := by omega
          rcases this with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
          · left; exact ⟨Fin.ext a, Fin.ext b⟩
          · right; left; exact ⟨Fin.ext a, Fin.ext b⟩
          · right; right; exact ⟨Fin.ext a, Fin.ext b⟩
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h01
        · exact lt_trans h01 h12
        · exact h12
      · rw [ite_eq_right hx3] at hv
        by_cases hx5 : x.val < 5
        · rw [ite_eq_left hx5] at hv
          have hy5 : y.val < 5 := by by_contra hy; rw [ite_eq_right (by omega), ite_eq_right hy] at hv; omega
          have hx3' : x = emb5 3 := Fin.ext (by show x.val = 3; omega)
          have hy4' : y = emb5 4 := Fin.ext (by show y.val = 4; omega)
          rw [hx3', hy4']; exact h34
        · rw [ite_eq_right hx5, ite_eq_right (by omega), ite_eq_right (by omega)] at hv; omega
  -- Restrict sum to { u : LabeledWord L hsumL // mapAltIdx u.1 A = S }
  let Good := { u : LabeledWord L hsumL // mapAltIdx u.1 A = S }
  rw [show (∑ u : LabeledWord L hsumL, if mapAltIdx u.1 A = S then permSetSign u.1 A.1 else 0) =
      ∑ u : Good, permSetSign u.1.1 A.1 by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun u : LabeledWord L hsumL => mapAltIdx u.1 A = S))
      (fun _ => by simp) (fun u => permSetSign u.1 A.1)]
    rw [Finset.sum_filter]]
  -- Partition Good by (idx : Fin 10, T_pos : Finset (Fin n) with |T_pos| = 5 and e_T(img) = S, rest : Fin m ≃ T_posᶜ)!
  let CoreSet (idx : Fin 10) : Type :=
    { T : Finset (Fin n) // T.card = 5 ∧
      ∀ hT : T.card = 5, (mapAltIdx (inter5 idx) A_c).1.map (T.orderEmbOfFin hT).toEmbedding = S.1 }
  have hCoreSet_card : ∀ idx : Fin 10,
      Fintype.card (CoreSet idx) =
        ∏ k : Fin 4, (gapVec S k).choose (gapVec (mapAltIdx (inter5 idx) A_c) k) := by
    intro idx
    let img := mapAltIdx (inter5 idx) A_c
    let eS := S.1.orderEmbOfFin S.2
    let eI := img.1.orderEmbOfFin img.2
    let I0 : Finset (Fin n) := Finset.univ.filter (fun m => m < eS 0)
    let I1 : Finset (Fin n) := Finset.univ.filter (fun m => eS 0 < m ∧ m < eS 1)
    let I2 : Finset (Fin n) := Finset.univ.filter (fun m => eS 1 < m ∧ m < eS 2)
    let I3 : Finset (Fin n) := Finset.univ.filter (fun m => eS 2 < m)
    have hlt01 : eS 0 < eS 1 := eS.strictMono (by decide)
    have hlt12 : eS 1 < eS 2 := eS.strictMono (by decide)
    have hlt02 : eS 0 < eS 2 := lt_trans hlt01 hlt12
    have hI0 : I0.card = gapVec S 0 := by
      have hbij : I0.card = (Finset.range (eS 0).val).card := by
        refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
        · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
        · intro _ _ _ _ h; exact Fin.ext h
        · intro k hk; exact ⟨⟨k, lt_trans (Finset.mem_range.mp hk) (eS 0).isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
      rw [hbij, Finset.card_range]; unfold gapVec
      rw [dite_eq_right (by decide : (3 : ℕ) ≠ 0), dite_eq_left (by decide : (0 : Fin 4).val = 0)]; rfl
    have hI1 : I1.card = gapVec S 1 := by
      have hbij : I1.card = (Finset.Ioo (eS 0).val (eS 1).val).card := by
        refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
        · intro m hm; have h := (Finset.mem_filter.mp hm).2; exact Finset.mem_Ioo.mpr ⟨h.1, h.2⟩
        · intro _ _ _ _ h; exact Fin.ext h
        · intro k hk; have h := Finset.mem_Ioo.mp hk
          exact ⟨⟨k, lt_trans h.2 (eS 1).isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]; unfold gapVec
      rw [dite_eq_right (by decide : (3 : ℕ) ≠ 0), dite_eq_right (by decide : (1 : Fin 4).val ≠ 0),
        dite_eq_right (by decide : (1 : Fin 4).val ≠ 3)]; rfl
    have hI2 : I2.card = gapVec S 2 := by
      have hbij : I2.card = (Finset.Ioo (eS 1).val (eS 2).val).card := by
        refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
        · intro m hm; have h := (Finset.mem_filter.mp hm).2; exact Finset.mem_Ioo.mpr ⟨h.1, h.2⟩
        · intro _ _ _ _ h; exact Fin.ext h
        · intro k hk; have h := Finset.mem_Ioo.mp hk
          exact ⟨⟨k, lt_trans h.2 (eS 2).isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]; unfold gapVec
      rw [dite_eq_right (by decide : (3 : ℕ) ≠ 0), dite_eq_right (by decide : (2 : Fin 4).val ≠ 0),
        dite_eq_right (by decide : (2 : Fin 4).val ≠ 3)]; rfl
    have hI3 : I3.card = gapVec S 3 := by
      have hbij : I3.card = (Finset.Ioo (eS 2).val n).card := by
        refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
        · intro m hm; exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hm).2, m.isLt⟩
        · intro _ _ _ _ h; exact Fin.ext h
        · intro k hk; have h := Finset.mem_Ioo.mp hk
          exact ⟨⟨k, h.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]; unfold gapVec
      rw [dite_eq_right (by decide : (3 : ℕ) ≠ 0), dite_eq_right (by decide : (3 : Fin 4).val ≠ 0),
        dite_eq_left (by decide : (3 : Fin 4).val = 3)]
      have h2eq : (⟨3 - 1, by omega⟩ : Fin 3) = 2 := rfl
      rw [h2eq]; dsimp only [eS]; omega
    -- Biject CoreSet idx with I0.powersetCard c0 × I1.powersetCard c1 × I2.powersetCard c2 × I3.powersetCard c3!
    let c0 := gapVec img 0
    let c1 := gapVec img 1
    let c2 := gapVec img 2
    let c3 := gapVec img 3
    have hc_sum : c0 + c1 + c2 + c3 = 2 := by
      have h := (altIdxEquivWeakComp (n := 5) (r := 3) (by omega) img).2
      simpa [altIdxEquivWeakComp, Fin.sum_univ_four, c0, c1, c2, c3, add_assoc] using h
    have hc0_eq : c0 = (eI 0).val := by
      unfold c0 gapVec; rw [dite_eq_right (by decide : (3 : ℕ) ≠ 0), dite_eq_left (by decide : (0 : Fin 4).val = 0)]; rfl
    have hc1_eq : c1 = (eI 1).val - (eI 0).val - 1 := by
      unfold c1 gapVec; rw [dite_eq_right (by decide : (3 : ℕ) ≠ 0),
        dite_eq_right (by decide : (1 : Fin 4).val ≠ 0), dite_eq_right (by decide : (1 : Fin 4).val ≠ 3)]; rfl
    have hc2_eq : c2 = (eI 2).val - (eI 1).val - 1 := by
      unfold c2 gapVec; rw [dite_eq_right (by decide : (3 : ℕ) ≠ 0),
        dite_eq_right (by decide : (2 : Fin 4).val ≠ 0), dite_eq_right (by decide : (2 : Fin 4).val ≠ 3)]; rfl
    have hc3_eq : c3 = 5 - 1 - (eI 2).val := by
      unfold c3 gapVec; rw [dite_eq_right (by decide : (3 : ℕ) ≠ 0),
        dite_eq_right (by decide : (3 : Fin 4).val ≠ 0), dite_eq_left (by decide : (3 : Fin 4).val = 3)]; rfl
    have heI01 : (eI 0).val < (eI 1).val := eI.strictMono (by decide)
    have heI12 : (eI 1).val < (eI 2).val := eI.strictMono (by decide)
    let Box := (I0.powersetCard c0 ×ˢ I1.powersetCard c1) ×ˢ (I2.powersetCard c2 ×ˢ I3.powersetCard c3)
    have hBox_card : Box.card = ∏ k : Fin 4, (gapVec S k).choose (gapVec img k) := by
      dsimp only [Box]
      rw [Finset.card_product, Finset.card_product, Finset.card_product,
        Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
        hI0, hI1, hI2, hI3, Fin.prod_univ_four]
      dsimp only [c0, c1, c2, c3]; ring
    rw [← hBox_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    -- Helper: orderEmbOfFin of T maps eI k to eS k iff T ⊇ S and |T ∩ I_k| = c_k!
    have hdisj_I : ∀ a b : Fin 4, a ≠ b →
        Disjoint (match a with | 0 => I0 | 1 => I1 | 2 => I2 | 3 => I3)
                 (match b with | 0 => I0 | 1 => I1 | 2 => I2 | 3 => I3) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (refine Finset.disjoint_left.mpr fun m h1 h2 => ?_;
         simp only [I0, I1, I2, I3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2;
         have := hlt01; have := hlt12; have := hlt02;
         change (eS 0).val < (eS 1).val at hlt01; change (eS 1).val < (eS 2).val at hlt12;
         omega)
    have hS_disj : ∀ k : Fin 4, Disjoint S.1 (match k with | 0 => I0 | 1 => I1 | 2 => I2 | 3 => I3) := by
      intro k; refine Finset.disjoint_left.mpr fun m hmS hmI => ?_
      have hmR : m ∈ Set.range eS := by rw [Finset.range_orderEmbOfFin]; exact hmS
      rcases hmR with ⟨j, rfl⟩
      fin_cases k <;> fin_cases j <;>
        (simp only [I0, I1, I2, I3, Finset.mem_filter, Finset.mem_univ, true_and] at hmI;
         first
           | exact lt_irrefl _ hmI
           | exact lt_irrefl _ hmI.1
           | exact lt_irrefl _ hmI.2
           | exact lt_asymm hlt01 hmI
           | exact lt_asymm hlt02 hmI
           | exact lt_asymm hlt12 hmI
           | exact lt_asymm hlt01 hmI.1
           | exact lt_asymm hlt12 hmI.2)
    have hcore_to_box : ∀ T : CoreSet idx,
        ((T.1 ∩ I0, T.1 ∩ I1), (T.1 ∩ I2, T.1 ∩ I3)) ∈ Box := by
      intro ⟨T, hT, hmapAll⟩
      have hmap := hmapAll hT
      let eT := T.orderEmbOfFin hT
      have hcomp : ∀ k : Fin 3, eT (eI k) = eS k := by
        have hcomp_emb := orderEmbOfFin_eq_of_strictMono_tps S.2 (fun k => eT (eI k))
          (eT.strictMono.comp eI.strictMono) (fun k => by
            rw [← hmap]; exact Finset.mem_map.mpr ⟨eI k, Finset.orderEmbOfFin_mem _ _ k, rfl⟩)
        intro k; exact (hcomp_emb k).symm
      have hcard_lt : ∀ (r : Fin 5), (T.filter (fun m => m < eT r)).card = r.val := by
        intro r
        have hbij : (T.filter (fun m => m < eT r)).card = (Finset.range r.val).card := by
          refine Finset.card_bij (fun m hm => ((T.orderIsoOfFin hT).symm ⟨m, (Finset.mem_filter.mp hm).1⟩).val) ?_ ?_ ?_
          · intro m hm
            have hlt : m < eT r := (Finset.mem_filter.mp hm).2
            rw [Finset.mem_range]
            have h1 : eT ((T.orderIsoOfFin hT).symm ⟨m, (Finset.mem_filter.mp hm).1⟩) = m :=
              congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
            exact eT.lt_iff_lt.mp (h1.symm ▸ hlt)
          · intro m₁ hm₁ m₂ hm₂ heq
            have h := Fin.ext heq
            have h1 := congrArg (fun k => (T.orderIsoOfFin hT k).1) h
            simpa using h1
          · intro v hv
            have hvr : v < r.val := Finset.mem_range.mp hv
            let vf : Fin 5 := ⟨v, lt_trans hvr r.isLt⟩
            refine ⟨eT vf, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem T hT vf, eT.strictMono hvr⟩, ?_⟩
            have := (T.orderIsoOfFin hT).symm_apply_apply vf
            exact congrArg Fin.val this
        rw [hbij, Finset.card_range]
      have h0 : (T ∩ I0).card = c0 := by
        have hEq : T ∩ I0 = T.filter (fun m => m < eT (eI 0)) := by
          ext m; simp [I0, hcomp 0]
        rw [hEq, hcard_lt (eI 0), hc0_eq]
      have h1 : (T ∩ I1).card = c1 := by
        have hEq : T.filter (fun m => m < eT (eI 1)) = insert (eS 0) ((T ∩ I0) ∪ (T ∩ I1)) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_inter, I0, I1, Finset.mem_univ, true_and]
          rw [hcomp 1]
          constructor
          · rintro ⟨hmT, hm1⟩
            rcases lt_trichotomy m (eS 0) with hlt | rfl | hgt
            · right; left; exact ⟨hmT, hlt⟩
            · left; rfl
            · right; right; exact ⟨hmT, hgt, hm1⟩
          · rintro (rfl | ⟨hmT, hm0⟩ | ⟨hmT, _, hm1⟩)
            · exact ⟨hcomp 0 ▸ Finset.orderEmbOfFin_mem T hT (eI 0), hlt01⟩
            · exact ⟨hmT, lt_trans hm0 hlt01⟩
            · exact ⟨hmT, hm1⟩
        have hni : eS 0 ∉ (T ∩ I0) ∪ (T ∩ I1) := by simp [I0, I1]
        have hd : Disjoint (T ∩ I0) (T ∩ I1) := (hdisj_I 0 1 (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right
        have hc := hcard_lt (eI 1)
        rw [hEq, Finset.card_insert_of_notMem hni, Finset.card_union_of_disjoint hd, h0, hc0_eq] at hc
        omega
      have h2 : (T ∩ I2).card = c2 := by
        have hEq : T.filter (fun m => m < eT (eI 2)) = insert (eS 1) (T.filter (fun m => m < eT (eI 1)) ∪ (T ∩ I2)) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_inter, I2, Finset.mem_univ, true_and]
          rw [hcomp 1, hcomp 2]
          constructor
          · rintro ⟨hmT, hm2⟩
            rcases lt_trichotomy m (eS 1) with hlt | rfl | hgt
            · right; left; exact ⟨hmT, hlt⟩
            · left; rfl
            · right; right; exact ⟨hmT, hgt, hm2⟩
          · rintro (rfl | ⟨hmT, hm1⟩ | ⟨hmT, _, hm2⟩)
            · exact ⟨hcomp 1 ▸ Finset.orderEmbOfFin_mem T hT (eI 1), hlt12⟩
            · exact ⟨hmT, lt_trans hm1 hlt12⟩
            · exact ⟨hmT, hm2⟩
        have hni : eS 1 ∉ T.filter (fun m => m < eT (eI 1)) ∪ (T ∩ I2) := by simp [I2, hcomp 1]
        have hd : Disjoint (T.filter (fun m => m < eT (eI 1))) (T ∩ I2) :=
          Finset.disjoint_left.mpr fun m ha hb => by
            have h1 := (Finset.mem_filter.mp ha).2; rw [hcomp 1] at h1
            exact lt_asymm h1 (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2.1
        have hc := hcard_lt (eI 2)
        rw [hEq, Finset.card_insert_of_notMem hni, Finset.card_union_of_disjoint hd, hcard_lt (eI 1)] at hc
        omega
      have h3 : (T ∩ I3).card = c3 := by
        have hEq : T = insert (eS 2) (T.filter (fun m => m < eT (eI 2)) ∪ (T ∩ I3)) := by
          ext m; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_inter, I3, Finset.mem_univ, true_and]
          rw [hcomp 2]
          constructor
          · intro hmT
            rcases lt_trichotomy m (eS 2) with hlt | rfl | hgt
            · right; left; exact ⟨hmT, hlt⟩
            · left; rfl
            · right; right; exact ⟨hmT, hgt⟩
          · rintro (rfl | ⟨hmT, _⟩ | ⟨hmT, _⟩)
            · exact hcomp 2 ▸ Finset.orderEmbOfFin_mem T hT (eI 2)
            · exact hmT
            · exact hmT
        have hni : eS 2 ∉ T.filter (fun m => m < eT (eI 2)) ∪ (T ∩ I3) := by simp [I3, hcomp 2]
        have hd : Disjoint (T.filter (fun m => m < eT (eI 2))) (T ∩ I3) :=
          Finset.disjoint_left.mpr fun m ha hb => by
            have h1 := (Finset.mem_filter.mp ha).2; rw [hcomp 2] at h1
            exact lt_asymm h1 (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
        have hc := hT
        rw [hEq, Finset.card_insert_of_notMem hni, Finset.card_union_of_disjoint hd, hcard_lt (eI 2)] at hc
        omega
      refine Finset.mem_product.mpr ⟨
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h0⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h1⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h2⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h3⟩⟩⟩
    exact
      { toFun := fun T => ⟨((T.1 ∩ I0, T.1 ∩ I1), (T.1 ∩ I2, T.1 ∩ I3)), hcore_to_box T⟩
        invFun := fun B => ⟨S.1 ∪ B.1.1.1 ∪ B.1.1.2 ∪ B.1.2.1 ∪ B.1.2.2, by
          rcases Finset.mem_product.mp B.2 with ⟨h01, h23⟩
          rcases Finset.mem_product.mp h01 with ⟨h0, h1⟩
          rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
          rcases Finset.mem_powersetCard.mp h0 with ⟨h0s, h0c⟩
          rcases Finset.mem_powersetCard.mp h1 with ⟨h1s, h1c⟩
          rcases Finset.mem_powersetCard.mp h2 with ⟨h2s, h2c⟩
          rcases Finset.mem_powersetCard.mp h3 with ⟨h3s, h3c⟩
          let T := S.1 ∪ B.1.1.1 ∪ B.1.1.2 ∪ B.1.2.1 ∪ B.1.2.2
          have hd01 : Disjoint B.1.1.1 B.1.1.2 := (hdisj_I 0 1 (by decide)).mono h0s h1s
          have hd02 : Disjoint B.1.1.1 B.1.2.1 := (hdisj_I 0 2 (by decide)).mono h0s h2s
          have hd03 : Disjoint B.1.1.1 B.1.2.2 := (hdisj_I 0 3 (by decide)).mono h0s h3s
          have hd12 : Disjoint B.1.1.2 B.1.2.1 := (hdisj_I 1 2 (by decide)).mono h1s h2s
          have hd13 : Disjoint B.1.1.2 B.1.2.2 := (hdisj_I 1 3 (by decide)).mono h1s h3s
          have hd23 : Disjoint B.1.2.1 B.1.2.2 := (hdisj_I 2 3 (by decide)).mono h2s h3s
          have hdS0 : Disjoint S.1 B.1.1.1 := (hS_disj 0).mono_right h0s
          have hdS1 : Disjoint S.1 B.1.1.2 := (hS_disj 1).mono_right h1s
          have hdS2 : Disjoint S.1 B.1.2.1 := (hS_disj 2).mono_right h2s
          have hdS3 : Disjoint S.1 B.1.2.2 := (hS_disj 3).mono_right h3s
          have hTcard : T.card = 5 := by
            dsimp only [T]
            rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdS3, hd03⟩, hd13⟩, hd23⟩),
              Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdS2, hd02⟩, hd12⟩),
              Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdS1, hd01⟩),
              Finset.card_union_of_disjoint hdS0, S.2, h0c, h1c, h2c, h3c]
            omega
          refine ⟨hTcard, fun hT' => ?_⟩
          -- Show eT (eI k) = eS k by counting elements of T strictly less than eS k!
          let eT := T.orderEmbOfFin hT'
          have hlt_count : ∀ (k : Fin 3), (T.filter (fun m => m < eS k)).card = (eI k).val := by
            intro k; fin_cases k
            · have hEq : T.filter (fun m => m < eS 0) = B.1.1.1 := by
                ext m; simp only [T, Finset.mem_filter, Finset.mem_union]
                constructor
                · rintro ⟨(((hmS | hm0) | hm1) | hm2) | hm3, hlt⟩
                  · have hmR : m ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hmS
                    rcases hmR with ⟨j, rfl⟩
                    fin_cases j
                    · exact absurd hlt (lt_irrefl _)
                    · exact absurd hlt (lt_asymm hlt01)
                    · exact absurd hlt (lt_asymm hlt02)
                  · exact hm0
                  · exact absurd hlt (lt_asymm (Finset.mem_filter.mp (h1s hm1)).2.1)
                  · exact absurd hlt (lt_asymm (lt_trans hlt01 (Finset.mem_filter.mp (h2s hm2)).2.1))
                  · exact absurd hlt (lt_asymm (lt_trans hlt02 (Finset.mem_filter.mp (h3s hm3)).2))
                · intro hm0; exact ⟨Or.inl (Or.inl (Or.inl (Or.inr hm0))), (Finset.mem_filter.mp (h0s hm0)).2⟩
              change (T.filter (fun m => m < eS 0)).card = (eI 0).val
              rw [hEq, h0c, hc0_eq]
            · have hEq : T.filter (fun m => m < eS 1) = insert (eS 0) (B.1.1.1 ∪ B.1.1.2) := by
                ext m; simp only [T, Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
                constructor
                · rintro ⟨(((hmS | hm0) | hm1) | hm2) | hm3, hlt⟩
                  · have hmR : m ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hmS
                    rcases hmR with ⟨j, rfl⟩
                    fin_cases j
                    · left; rfl
                    · exact absurd hlt (lt_irrefl _)
                    · exact absurd hlt (lt_asymm hlt12)
                  · right; left; exact hm0
                  · right; right; exact hm1
                  · exact absurd hlt (lt_asymm (Finset.mem_filter.mp (h2s hm2)).2.1)
                  · exact absurd hlt (lt_asymm (lt_trans hlt12 (Finset.mem_filter.mp (h3s hm3)).2))
                · rintro (rfl | hm0 | hm1)
                  · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (Finset.orderEmbOfFin_mem S.1 S.2 0)))), hlt01⟩
                  · exact ⟨Or.inl (Or.inl (Or.inl (Or.inr hm0))), lt_trans (Finset.mem_filter.mp (h0s hm0)).2 hlt01⟩
                  · exact ⟨Or.inl (Or.inl (Or.inr hm1)), (Finset.mem_filter.mp (h1s hm1)).2.2⟩
              have hni : eS 0 ∉ B.1.1.1 ∪ B.1.1.2 := fun hm => by
                rcases Finset.mem_union.mp hm with h0m | h1m
                · exact Finset.disjoint_left.mp hdS0 (Finset.orderEmbOfFin_mem S.1 S.2 0) h0m
                · exact Finset.disjoint_left.mp hdS1 (Finset.orderEmbOfFin_mem S.1 S.2 0) h1m
              change (T.filter (fun m => m < eS 1)).card = (eI 1).val
              rw [hEq, Finset.card_insert_of_notMem hni, Finset.card_union_of_disjoint hd01, h0c, h1c]
              omega
            · have hEq : T.filter (fun m => m < eS 2) = insert (eS 0) (insert (eS 1) (B.1.1.1 ∪ B.1.1.2 ∪ B.1.2.1)) := by
                ext m; simp only [T, Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
                constructor
                · rintro ⟨(((hmS | hm0) | hm1) | hm2) | hm3, hlt⟩
                  · have hmR : m ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hmS
                    rcases hmR with ⟨j, rfl⟩
                    fin_cases j
                    · left; rfl
                    · right; left; rfl
                    · exact absurd hlt (lt_irrefl _)
                  · right; right; left; left; exact hm0
                  · right; right; left; right; exact hm1
                  · right; right; right; exact hm2
                  · exact absurd hlt (lt_asymm (Finset.mem_filter.mp (h3s hm3)).2)
                · rintro (rfl | rfl | ((hm0 | hm1) | hm2))
                  · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (Finset.orderEmbOfFin_mem S.1 S.2 0)))), hlt02⟩
                  · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (Finset.orderEmbOfFin_mem S.1 S.2 1)))), hlt12⟩
                  · exact ⟨Or.inl (Or.inl (Or.inl (Or.inr hm0))), lt_trans (Finset.mem_filter.mp (h0s hm0)).2 hlt02⟩
                  · exact ⟨Or.inl (Or.inl (Or.inr hm1)), lt_trans (Finset.mem_filter.mp (h1s hm1)).2.2 hlt12⟩
                  · exact ⟨Or.inl (Or.inr hm2), (Finset.mem_filter.mp (h2s hm2)).2.2⟩
              have hni1 : eS 1 ∉ B.1.1.1 ∪ B.1.1.2 ∪ B.1.2.1 := fun hm => by
                rcases Finset.mem_union.mp hm with h01m | h2m
                · rcases Finset.mem_union.mp h01m with h0m | h1m
                  · exact Finset.disjoint_left.mp hdS0 (Finset.orderEmbOfFin_mem S.1 S.2 1) h0m
                  · exact Finset.disjoint_left.mp hdS1 (Finset.orderEmbOfFin_mem S.1 S.2 1) h1m
                · exact Finset.disjoint_left.mp hdS2 (Finset.orderEmbOfFin_mem S.1 S.2 1) h2m
              have hni0 : eS 0 ∉ insert (eS 1) (B.1.1.1 ∪ B.1.1.2 ∪ B.1.2.1) := fun hm => by
                rcases Finset.mem_insert.mp hm with heq | hrest
                · exact ne_of_lt hlt01 heq
                · rcases Finset.mem_union.mp hrest with h01m | h2m
                  · rcases Finset.mem_union.mp h01m with h0m | h1m
                    · exact Finset.disjoint_left.mp hdS0 (Finset.orderEmbOfFin_mem S.1 S.2 0) h0m
                    · exact Finset.disjoint_left.mp hdS1 (Finset.orderEmbOfFin_mem S.1 S.2 0) h1m
                  · exact Finset.disjoint_left.mp hdS2 (Finset.orderEmbOfFin_mem S.1 S.2 0) h2m
              change (T.filter (fun m => m < eS 2)).card = (eI 2).val
              rw [hEq, Finset.card_insert_of_notMem hni0, Finset.card_insert_of_notMem hni1,
                Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
                Finset.card_union_of_disjoint hd01, h0c, h1c, h2c]
              omega
          have heT_eI : ∀ k : Fin 3, eT (eI k) = eS k := by
            intro k
            have hmemT : eS k ∈ T := by
              dsimp only [T]; simp only [Finset.mem_union]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.orderEmbOfFin_mem S.1 S.2 k))))
            have hmemR : eS k ∈ Set.range (T.orderEmbOfFin hT') := by rw [Finset.range_orderEmbOfFin]; exact hmemT
            rcases hmemR with ⟨r, hr⟩
            have hcard_r : (T.filter (fun m => m < eT r)).card = r.val := by
              have hbij : (T.filter (fun m => m < eT r)).card = (Finset.range r.val).card := by
                refine Finset.card_bij (fun m hm => ((T.orderIsoOfFin hT').symm ⟨m, (Finset.mem_filter.mp hm).1⟩).val) ?_ ?_ ?_
                · intro m hm
                  rw [Finset.mem_range]
                  have h1 : eT ((T.orderIsoOfFin hT').symm ⟨m, (Finset.mem_filter.mp hm).1⟩) = m :=
                    congrArg Subtype.val ((T.orderIsoOfFin hT').apply_symm_apply _)
                  exact eT.lt_iff_lt.mp (h1.symm ▸ (Finset.mem_filter.mp hm).2)
                · intro m₁ _ m₂ _ heq
                  simpa using congrArg (fun j => (T.orderIsoOfFin hT' j).1) (Fin.ext heq)
                · intro v hv
                  let vf : Fin 5 := ⟨v, lt_trans (Finset.mem_range.mp hv) r.isLt⟩
                  refine ⟨eT vf, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem T hT' vf, eT.strictMono (Finset.mem_range.mp hv)⟩,
                    congrArg Fin.val ((T.orderIsoOfFin hT').symm_apply_apply vf)⟩
              rw [hbij, Finset.card_range]
            have hreq : r = eI k := Fin.ext (by rw [← hcard_r, hr, hlt_count k])
            rw [← hreq]; exact hr
          ext x
          simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hyR : y ∈ Set.range (img.1.orderEmbOfFin img.2) := by rw [Finset.range_orderEmbOfFin]; exact hy
            rcases hyR with ⟨k, rfl⟩
            rw [heT_eI k]; exact Finset.orderEmbOfFin_mem S.1 S.2 k
          · intro hx
            have hxR : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hxR with ⟨k, rfl⟩
            exact ⟨eI k, Finset.orderEmbOfFin_mem img.1 img.2 k, heT_eI k⟩⟩
        left_inv := fun ⟨T, hT, hmapAll⟩ => by
          have hmap := hmapAll hT
          apply Subtype.ext; dsimp only
          ext m; simp only [Finset.mem_union, Finset.mem_inter]
          have hST : S.1 ⊆ T := by
            intro x hx; rw [← hmap] at hx
            rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
            exact Finset.orderEmbOfFin_mem T hT y
          constructor
          · rintro ((((hS | ⟨hm, _⟩) | ⟨hm, _⟩) | ⟨hm, _⟩) | ⟨hm, _⟩)
            · exact hST hS
            · exact hm
            · exact hm
            · exact hm
            · exact hm
          · intro hmT
            by_cases hmS : m ∈ S.1
            · exact Or.inl (Or.inl (Or.inl (Or.inl hmS)))
            · have hne0 : m ≠ eS 0 := fun h => hmS (h ▸ Finset.orderEmbOfFin_mem S.1 S.2 0)
              have hne1 : m ≠ eS 1 := fun h => hmS (h ▸ Finset.orderEmbOfFin_mem S.1 S.2 1)
              have hne2 : m ≠ eS 2 := fun h => hmS (h ▸ Finset.orderEmbOfFin_mem S.1 S.2 2)
              rcases lt_or_gt_of_ne hne0 with h0 | h0
              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hmT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)))
              · rcases lt_or_gt_of_ne hne1 with h1 | h1
                · exact Or.inl (Or.inl (Or.inr ⟨hmT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩⟩))
                · rcases lt_or_gt_of_ne hne2 with h2 | h2
                  · exact Or.inl (Or.inr ⟨hmT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩)
                  · exact Or.inr ⟨hmT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        right_inv := fun B => by
          rcases Finset.mem_product.mp B.2 with ⟨h01, h23⟩
          rcases Finset.mem_product.mp h01 with ⟨h0, h1⟩
          rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
          rcases Finset.mem_powersetCard.mp h0 with ⟨h0s, _⟩
          rcases Finset.mem_powersetCard.mp h1 with ⟨h1s, _⟩
          rcases Finset.mem_powersetCard.mp h2 with ⟨h2s, _⟩
          rcases Finset.mem_powersetCard.mp h3 with ⟨h3s, _⟩
          apply Subtype.ext; dsimp only
          have hdisj_inter : ∀ {X Y : Finset (Fin n)}, Disjoint X Y → X ∩ Y = ∅ := fun h => Finset.disjoint_iff_inter_eq_empty.mp h
          have heq0 : (S.1 ∪ B.1.1.1 ∪ B.1.1.2 ∪ B.1.2.1 ∪ B.1.2.2) ∩ I0 = B.1.1.1 := by
            ext m; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(((hmS | hm0) | hm1) | hm2) | hm3, hmI⟩
              · exact absurd hmI (Finset.disjoint_left.mp (hS_disj 0) hmS)
              · exact hm0
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 1 0 (by decide)) (h1s hm1))
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 2 0 (by decide)) (h2s hm2))
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 3 0 (by decide)) (h3s hm3))
            · intro hm0; exact ⟨Or.inl (Or.inl (Or.inl (Or.inr hm0))), h0s hm0⟩
          have heq1 : (S.1 ∪ B.1.1.1 ∪ B.1.1.2 ∪ B.1.2.1 ∪ B.1.2.2) ∩ I1 = B.1.1.2 := by
            ext m; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(((hmS | hm0) | hm1) | hm2) | hm3, hmI⟩
              · exact absurd hmI (Finset.disjoint_left.mp (hS_disj 1) hmS)
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 0 1 (by decide)) (h0s hm0))
              · exact hm1
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 2 1 (by decide)) (h2s hm2))
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 3 1 (by decide)) (h3s hm3))
            · intro hm1; exact ⟨Or.inl (Or.inl (Or.inr hm1)), h1s hm1⟩
          have heq2 : (S.1 ∪ B.1.1.1 ∪ B.1.1.2 ∪ B.1.2.1 ∪ B.1.2.2) ∩ I2 = B.1.2.1 := by
            ext m; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(((hmS | hm0) | hm1) | hm2) | hm3, hmI⟩
              · exact absurd hmI (Finset.disjoint_left.mp (hS_disj 2) hmS)
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 0 2 (by decide)) (h0s hm0))
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 1 2 (by decide)) (h1s hm1))
              · exact hm2
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 3 2 (by decide)) (h3s hm3))
            · intro hm2; exact ⟨Or.inl (Or.inr hm2), h2s hm2⟩
          have heq3 : (S.1 ∪ B.1.1.1 ∪ B.1.1.2 ∪ B.1.2.1 ∪ B.1.2.2) ∩ I3 = B.1.2.2 := by
            ext m; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(((hmS | hm0) | hm1) | hm2) | hm3, hmI⟩
              · exact absurd hmI (Finset.disjoint_left.mp (hS_disj 3) hmS)
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 0 3 (by decide)) (h0s hm0))
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 1 3 (by decide)) (h1s hm1))
              · exact absurd hmI (Finset.disjoint_left.mp (hdisj_I 2 3 (by decide)) (h2s hm2))
              · exact hm3
            · intro hm3; exact ⟨Or.inr hm3, h3s hm3⟩
          exact Prod.ext (Prod.ext heq0 heq1) (Prod.ext heq2 heq3) }
  -- Now biject Good with Σ idx : Fin 10, Σ T : CoreSet idx, (Fin m ≃ { x : Fin n // x ∉ T.1 })!
  let inter5Equiv := Equiv.ofBijective _ inter5_bijective
  let decomp_inv : (Σ idx : Fin 10, Σ T : CoreSet idx, (Fin m ≃ { x : Fin n // x ∉ T.1 })) → Good :=
    fun ⟨idx, T, rest⟩ => by
      let hT : T.1.card = 5 := T.2.1
      let hmapT := T.2.2 hT
      let σfun : Fin n → Fin n := fun x =>
        if hx : x.val < 5 then (T.1.orderEmbOfFin hT) (inter5 idx ⟨x.val, hx⟩)
        else (rest ⟨x.val - 5, by omega⟩).1
      have hσ_bij : Function.Bijective σfun := by
        refine (Fintype.bijective_iff_injective_and_card σfun).mpr ⟨?_, rfl⟩
        intro x y heq
        dsimp only [σfun] at heq
        by_cases hx : x.val < 5 <;> by_cases hy : y.val < 5
        · rw [dite_eq_left hx, dite_eq_left hy] at heq
          have h1 := (inter5 idx).injective ((T.1.orderEmbOfFin hT).injective heq)
          exact Fin.ext (congrArg (Fin.val (n := 5)) h1)
        · rw [dite_eq_left hx, dite_eq_right hy] at heq
          exact absurd (heq ▸ Finset.orderEmbOfFin_mem T.1 hT _) (rest ⟨y.val - 5, by omega⟩).2
        · rw [dite_eq_right hx, dite_eq_left hy] at heq
          exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem T.1 hT _) (rest ⟨x.val - 5, by omega⟩).2
        · rw [dite_eq_right hx, dite_eq_right hy] at heq
          have h1 := rest.injective (Subtype.ext heq)
          have h2 := congrArg Fin.val h1; dsimp at h2; exact Fin.ext (by omega)
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σfun hσ_bij
      have hσ_emb : ∀ j : Fin 5, σ (emb5 j) = (T.1.orderEmbOfFin hT) (inter5 idx j) := fun j => by
        change (if hx : j.val < 5 then (T.1.orderEmbOfFin hT) (inter5 idx ⟨j.val, hx⟩) else _) = _
        rw [dite_eq_left j.isLt]
      have hσ_word : ∀ x y : Fin n, blockOf L hsumL x = blockOf L hsumL y → x < y → σ x < σ y :=
        (hword_iff σ).mpr (by
          rw [hσ_emb 0, hσ_emb 1, hσ_emb 2, hσ_emb 3, hσ_emb 4]
          have hm := inter5_mono idx
          exact ⟨(T.1.orderEmbOfFin hT).strictMono hm.1,
            (T.1.orderEmbOfFin hT).strictMono hm.2.1,
            (T.1.orderEmbOfFin hT).strictMono hm.2.2⟩)
      have hσ_map : mapAltIdx σ A = S := by
        apply Subtype.ext; rw [← hmapT]
        ext x
        simp only [mapAltIdx, A, embedCore3, Finset.mem_map, RelEmbedding.coe_toEmbedding,
          Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨inter5 idx z, ⟨z, hz, rfl⟩, (hσ_emb z).symm⟩
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨emb5 z, ⟨z, hz, rfl⟩, hσ_emb z⟩
      exact ⟨⟨σ, hσ_word⟩, hσ_map⟩
  have hdecomp_inv_apply : ∀ (idx : Fin 10) (T : CoreSet idx) (rest : Fin m ≃ { x : Fin n // x ∉ T.1 }) (x : Fin n),
      (decomp_inv ⟨idx, T, rest⟩).1.1 x =
        if hx : x.val < 5 then (T.1.orderEmbOfFin T.2.1) (inter5 idx ⟨x.val, hx⟩)
        else (rest ⟨x.val - 5, by omega⟩).1 := fun _ _ _ _ => rfl
  have hdecomp_inv_bij : Function.Bijective decomp_inv := by
    constructor
    · rintro ⟨idx1, ⟨T1, hT1, hmapT1⟩, r1⟩ ⟨idx2, ⟨T2, hT2, hmapT2⟩, r2⟩ heq
      have hfun : ∀ x : Fin n, (decomp_inv ⟨idx1, ⟨T1, hT1, hmapT1⟩, r1⟩).1.1 x =
          (decomp_inv ⟨idx2, ⟨T2, hT2, hmapT2⟩, r2⟩).1.1 x := fun x =>
        congrArg (fun g : Good => g.1.1 x) heq
      have h5 : ∀ j : Fin 5, (T1.orderEmbOfFin hT1) (inter5 idx1 j) = (T2.orderEmbOfFin hT2) (inter5 idx2 j) := by
        intro j
        have h := hfun ⟨j.val, by omega⟩
        rw [hdecomp_inv_apply, hdecomp_inv_apply] at h
        dsimp only at h
        rw [dite_eq_left j.isLt, dite_eq_left j.isLt] at h
        exact h
      have hT_eq : T1 = T2 := by
        have himg : ∀ (idx : Fin 10) (T : Finset (Fin n)) (hT : T.card = 5),
            Finset.univ.image (fun j : Fin 5 => (T.orderEmbOfFin hT) (inter5 idx j)) = T := by
          intro idx T hT; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem T hT _
          · intro hx
            have hxR : x ∈ Set.range (T.orderEmbOfFin hT) := by rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hxR with ⟨r, rfl⟩; exact ⟨(inter5 idx)⁻¹ r, by simp⟩
        rw [← himg idx1 T1 hT1, ← himg idx2 T2 hT2]
        exact Finset.image_congr fun j _ => h5 j
      have hidx_eq : idx1 = idx2 := by
        apply inter5Equiv.injective; apply Subtype.ext; ext j
        have hj := h5 j
        subst hT_eq
        exact congrArg Fin.val ((T1.orderEmbOfFin hT1).injective hj)
      subst hidx_eq; subst hT_eq
      have hrest : r1 = r2 := by
        apply Equiv.ext; intro s; apply Subtype.ext
        have h := hfun ⟨5 + s.val, by omega⟩
        rw [hdecomp_inv_apply, hdecomp_inv_apply] at h
        dsimp only at h
        rw [dite_eq_right (by omega), dite_eq_right (by omega)] at h
        have hs : (⟨5 + s.val - 5, by omega⟩ : Fin m) = s := Fin.ext (by dsimp; omega)
        simpa only [hs] using h
      subst hrest; rfl
    · rintro ⟨u, huS⟩
      let T : Finset (Fin n) := Finset.univ.image (fun j : Fin 5 => u.1 (emb5 j))
      have hT : T.card = 5 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => emb5.injective (u.1.injective h)),
          Finset.card_univ, Fintype.card_fin]
      let eT := T.orderIsoOfFin hT
      let wfun : Fin 5 → Fin 5 := fun j => eT.symm ⟨u.1 (emb5 j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      have hw_bij : Function.Bijective wfun := by
        refine (Fintype.bijective_iff_injective_and_card wfun).mpr ⟨?_, rfl⟩
        intro j1 j2 heq
        have h1 := congrArg (fun k => (eT k).1) heq
        simp only [wfun, OrderIso.apply_symm_apply] at h1
        exact emb5.injective (u.1.injective h1)
      let w : Equiv.Perm (Fin 5) := Equiv.ofBijective wfun hw_bij
      have hw_apply : ∀ j : Fin 5, (T.orderEmbOfFin hT) (w j) = u.1 (emb5 j) := fun j => by
        change (eT (wfun j)).1 = u.1 (emb5 j)
        simp [wfun]
      have hu_m := (hword_iff u.1).mp u.2
      have hw_mono : w 0 < w 1 ∧ w 1 < w 2 ∧ w 3 < w 4 :=
        ⟨(T.orderEmbOfFin hT).lt_iff_lt.mp (by rw [hw_apply 0, hw_apply 1]; exact hu_m.1),
         (T.orderEmbOfFin hT).lt_iff_lt.mp (by rw [hw_apply 1, hw_apply 2]; exact hu_m.2.1),
         (T.orderEmbOfFin hT).lt_iff_lt.mp (by rw [hw_apply 3, hw_apply 4]; exact hu_m.2.2)⟩
      let idx : Fin 10 := inter5Equiv.symm ⟨w, hw_mono⟩
      have hidx_eq : inter5 idx = w := congrArg Subtype.val (inter5Equiv.apply_symm_apply ⟨w, hw_mono⟩)
      have hmapT : ∀ hT' : T.card = 5, (mapAltIdx (inter5 idx) A_c).1.map (T.orderEmbOfFin hT').toEmbedding = S.1 := by
        intro hT'
        rw [hidx_eq]
        ext x
        have hSval : S.1 = A.1.map u.1.toEmbedding := (congrArg Subtype.val huS).symm
        rw [hSval]
        simp only [mapAltIdx, A, embedCore3, Finset.mem_map, RelEmbedding.coe_toEmbedding,
          Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨emb5 z, ⟨z, hz, rfl⟩, (hw_apply z).symm⟩
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨w z, ⟨z, hz, rfl⟩, hw_apply z⟩
      let rest_to : Fin m → { x : Fin n // x ∉ T } := fun s =>
        ⟨u.1 ⟨5 + s.val, by omega⟩, by
          intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
          have h1 := congrArg Fin.val (u.1.injective hj)
          have hjlt := j.isLt; change j.val = 5 + s.val at h1; omega⟩
      have hrest_bij : Function.Bijective rest_to := by
        refine (Fintype.bijective_iff_injective_and_card rest_to).mpr ⟨?_, ?_⟩
        · intro s1 s2 heq
          have h1 := u.1.injective (congrArg Subtype.val heq)
          have h2 := congrArg Fin.val h1; dsimp at h2; exact Fin.ext (by omega)
        · rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, hT, Fintype.card_fin]; omega
      refine ⟨⟨idx, ⟨T, hT, hmapT⟩, Equiv.ofBijective rest_to hrest_bij⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
      rw [hdecomp_inv_apply]
      by_cases hx : x.val < 5
      · rw [dite_eq_left hx]; dsimp only
        exact (congrArg (T.orderEmbOfFin hT) (congrFun (congrArg DFunLike.coe hidx_eq) ⟨x.val, hx⟩)).trans
          ((hw_apply ⟨x.val, hx⟩).trans (congrArg u.1 (Fin.ext rfl)))
      · rw [dite_eq_right hx]; simp only [Equiv.ofBijective_apply, rest_to]; congr 1; exact Fin.ext (by dsimp; omega)
  let decomp : Good ≃ Σ idx : Fin 10, Σ T : CoreSet idx, (Fin m ≃ { x : Fin n // x ∉ T.1 }) :=
    (Equiv.ofBijective decomp_inv hdecomp_inv_bij).symm
  -- Under decomp.symm ⟨idx, T, rest⟩, permSetSign σ A.1 = permSetSign (inter5 idx) A_c.1!
  have hsign_decomp : ∀ (idx : Fin 10) (T : CoreSet idx) (rest : Fin m ≃ { x : Fin n // x ∉ T.1 }),
      permSetSign (decomp.symm ⟨idx, T, rest⟩).1.1 A.1 = permSetSign (inter5 idx) A_c.1 := by
    intro idx ⟨T, hT, hmapT⟩ rest
    unfold permSetSign
    have hbij : (A.1 ×ˢ A.1).filter (fun p => p.1 < p.2) =
        ((A_c.1 ×ˢ A_c.1).filter (fun p => p.1 < p.2)).map
          ⟨fun p => (emb5 p.1, emb5 p.2), fun _ _ h => Prod.ext (emb5.injective (Prod.mk.inj h).1) (emb5.injective (Prod.mk.inj h).2)⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, A, embedCore3]
      constructor
      · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hlt⟩
        exact ⟨(a, b), ⟨⟨ha, hb⟩, hlt⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hlt⟩
    rw [hbij, Finset.prod_map]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hval : ∀ j : Fin 5, (decomp.symm ⟨idx, ⟨T, hT, hmapT⟩, rest⟩).1.1 (emb5 j) =
        (T.orderEmbOfFin hT) (inter5 idx j) := fun j => by
      change (decomp_inv ⟨idx, ⟨T, hT, hmapT⟩, rest⟩).1.1 (emb5 j) = _
      dsimp only [decomp_inv]
      change (if hx : j.val < 5 then (T.orderEmbOfFin hT) (inter5 idx ⟨j.val, hx⟩) else _) = _
      rw [dite_eq_left j.isLt]
    change (if (decomp.symm ⟨idx, ⟨T, hT, hmapT⟩, rest⟩).1.1 (emb5 p.2) <
        (decomp.symm ⟨idx, ⟨T, hT, hmapT⟩, rest⟩).1.1 (emb5 p.1) then (-1 : ℝ) else 1) = _
    rw [hval p.2, hval p.1]
    simp only [(T.orderEmbOfFin hT).lt_iff_lt]
  -- Evaluate ∑ u : Good via decomp.symm!
  rw [Fintype.sum_equiv decomp (fun u => permSetSign u.1.1 A.1)
      (fun x => permSetSign (decomp.symm x).1.1 A.1) (fun u => by rw [decomp.symm_apply_apply])]
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Fintype.sum_sigma]
  have hinner : ∀ T : CoreSet idx,
      (∑ rest : (Fin m ≃ { x : Fin n // x ∉ T.1 }), permSetSign (decomp.symm ⟨idx, T, rest⟩).1.1 A.1) =
        (m.factorial : ℝ) * permSetSign (inter5 idx) A_c.1 := by
    intro T
    rw [Finset.sum_congr rfl fun rest _ => hsign_decomp idx T rest, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have hcard_c : Fintype.card { x : Fin n // x ∉ T.1 } = m := by
      have hT := T.2.1
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hT, Fintype.card_fin]; omega
    have hcard_eq : Fintype.card (Fin m ≃ { x : Fin n // x ∉ T.1 }) = m.factorial := by
      let e : Fin m ≃ { x : Fin n // x ∉ T.1 } := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_c])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) e.symm), Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard_eq
  rw [Finset.sum_congr rfl fun T _ => hinner T, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCoreSet_card idx]
  unfold gapMonom
  push_cast; ring

/-- Computable integer version of `permSetSign` for `Fin 5` kernel checks. -/
def permSetSignInt {n : ℕ} (w : Equiv.Perm (Fin n)) (X : Finset (Fin n)) : ℤ :=
  ∏ p ∈ (X ×ˢ X).filter (fun p => p.1 < p.2), if w p.2 < w p.1 then (-1 : ℤ) else 1

/-- Computable `(sign, g0, g1, g2, g3)` table for `inter5` acting on `A_c : AltIdx 5 3`. -/
def core3Data (A_c : AltIdx 5 3) (idx : Fin 10) : ℤ × ℕ × ℕ × ℕ × ℕ :=
  (permSetSignInt (inter5 idx) A_c.1,
   gapVec (mapAltIdx (inter5 idx) A_c) 0,
   gapVec (mapAltIdx (inter5 idx) A_c) 1,
   gapVec (mapAltIdx (inter5 idx) A_c) 2,
   gapVec (mapAltIdx (inter5 idx) A_c) 3)

/-- Computable 3-element sorter on `ℕ` for kernel-verified `gapVec` on `AltIdx 5 3`. -/
def sort3Nat (x y z : ℕ) : ℕ × ℕ × ℕ :=
  let a := min x (min y z)
  let c := max x (max y z)
  (a, x + y + z - a - c, c)

/-- Computable `(sign, g0, g1, g2, g3)` table for `inter5` acting on `{a, b, c} ⊆ Fin 5`. -/
def core3DataComp (a b c : Fin 5) (idx : Fin 10) : ℤ × ℕ × ℕ × ℕ × ℕ :=
  let w := inter5 idx
  let t := sort3Nat (w a).val (w b).val (w c).val
  (permSetSignInt w {a, b, c}, t.1, t.2.1 - t.1 - 1, t.2.2 - t.2.1 - 1, 4 - t.2.2)

lemma core3Data_eq_comp (a b c : Fin 5) (hab : a < b) (hbc : b < c) (idx : Fin 10)
    (hcard : ({a, b, c} : Finset (Fin 5)).card = 3) :
    core3Data ⟨{a, b, c}, hcard⟩ idx = core3DataComp a b c idx := by
  set w := inter5 idx
  set A : AltIdx 5 3 := ⟨{a, b, c}, hcard⟩
  set M := mapAltIdx w A
  set x := (w a).val
  set y := (w b).val
  set z := (w c).val
  have hxy : x ≠ y := fun h => ne_of_lt hab (w.injective (Fin.ext h))
  have hxz : x ≠ z := fun h => ne_of_lt (lt_trans hab hbc) (w.injective (Fin.ext h))
  have hyz : y ≠ z := fun h => ne_of_lt hbc (w.injective (Fin.ext h))
  have hx5 : x < 5 := (w a).isLt
  have hy5 : y < 5 := (w b).isLt
  have hz5 : z < 5 := (w c).isLt
  set s0 := (sort3Nat x y z).1
  set s1 := (sort3Nat x y z).2.1
  set s2 := (sort3Nat x y z).2.2
  have hs01 : s0 < s1 := by dsimp only [s0, s1, sort3Nat]; omega
  have hs12 : s1 < s2 := by dsimp only [s1, s2, sort3Nat]; omega
  have hs25 : s2 < 5 := by dsimp only [s2, sort3Nat]; omega
  have hs_cases : (s0 = x ∨ s0 = y ∨ s0 = z) ∧ (s1 = x ∨ s1 = y ∨ s1 = z) ∧ (s2 = x ∨ s2 = y ∨ s2 = z) := by
    dsimp only [s0, s1, s2, sort3Nat]; omega
  let f : Fin 3 → Fin 5 := ![⟨s0, by omega⟩, ⟨s1, by omega⟩, ⟨s2, hs25⟩]
  have hf_mono : StrictMono f := by
    intro i j hij
    change (f i).val < (f j).val
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> omega
  have hf_mem : ∀ k : Fin 3, f k ∈ M.1 := by
    have hmem_of : ∀ v : ℕ, (hv : v < 5) → (v = x ∨ v = y ∨ v = z) → (⟨v, hv⟩ : Fin 5) ∈ M.1 := by
      intro v hv h
      simp only [M, mapAltIdx, A, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]
      rcases h with rfl | rfl | rfl
      · exact ⟨a, Or.inl rfl, Fin.ext rfl⟩
      · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext rfl⟩
      · exact ⟨c, Or.inr (Or.inr rfl), Fin.ext rfl⟩
    intro k; fin_cases k
    · exact hmem_of s0 (by omega) hs_cases.1
    · exact hmem_of s1 (by omega) hs_cases.2.1
    · exact hmem_of s2 hs25 hs_cases.2.2
  have hemb := orderEmbOfFin_eq_of_strictMono_tps M.2 f hf_mono hf_mem
  have h0 : gapVec M 0 = s0 := by
    simp only [gapVec, Fin.val_zero, OfNat.ofNat_ne_zero, ↓reduceDIte]
    have e0 : M.1.orderEmbOfFin M.2 ⟨0, by omega⟩ = f 0 := hemb 0
    rw [e0]; rfl
  have h1 : gapVec M 1 = s1 - s0 - 1 := by
    simp only [gapVec, Fin.val_one, OfNat.one_ne_ofNat, Nat.one_ne_zero, ↓reduceDIte]
    have e1 : M.1.orderEmbOfFin M.2 ⟨1, by omega⟩ = f 1 := hemb 1
    have e0 : M.1.orderEmbOfFin M.2 ⟨0, by omega⟩ = f 0 := hemb 0
    rw [e1, e0]; rfl
  have h2 : gapVec M 2 = s2 - s1 - 1 := by
    simp only [gapVec, Fin.val_two, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceDIte]
    have e2 : M.1.orderEmbOfFin M.2 ⟨2, by omega⟩ = f 2 := hemb 2
    have e1 : M.1.orderEmbOfFin M.2 ⟨1, by omega⟩ = f 1 := hemb 1
    rw [e2, e1]; rfl
  have h3 : gapVec M 3 = 4 - s2 := by
    simp only [gapVec, show (3 : Fin 4).val = 3 from rfl, OfNat.ofNat_ne_zero, ↓reduceDIte]
    have e2 : M.1.orderEmbOfFin M.2 ⟨2, by omega⟩ = f 2 := hemb 2
    rw [e2]; rfl
  simp only [core3Data, core3DataComp, Prod.mk.injEq]
  exact ⟨rfl, h0, h1, h2, h3⟩

/-- Integer-doubled `2 * coeff3` and `2 * bdry` on `Fin 5` for instant pure-`ℤ` kernel `decide`. -/
def coeff3Z (S : Finset (Fin 5)) : ℤ × ℤ :=
  if S = {0, 1, 3} ∨ S = {1, 2, 4} then (1, 0)
  else if S = {0, 1, 4} ∨ S = {1, 2, 3} then (-1, 0)
  else if S = {0, 3, 4} ∨ S = {2, 3, 4} then (0, -1)
  else if S = {1, 3, 4} then (0, 2)
  else (0, 0)

def insertSignZ {n : ℕ} (D : Finset (Fin n)) (x : Fin n) : ℤ :=
  (-1 : ℤ) ^ (D.filter (fun y => y < x)).card

def bdryZS (D : Finset (Fin 5)) : ℤ × ℤ :=
  (∑ x ∈ (Finset.univ \ D), insertSignZ D x * (coeff3Z (insert x D)).1,
   ∑ x ∈ (Finset.univ \ D), insertSignZ D x * (coeff3Z (insert x D)).2)

def bdryZ (D_c : AltIdx 5 2) : ℤ × ℤ := bdryZS D_c.1

set_option maxHeartbeats 600000 in
/-- Master `eq:U2` Gram-weight identity for `tripleFamilyPartition 1 m` (`m ≥ 1`, `n = 5 + m ≥ 6`)
on reversal-odd `Λ³ V₀`. -/
theorem triple_k1_alt3_gram_weight (m : ℕ) (hm : 1 ≤ m) :
    let n := 5 + m
    let lam := tripleFamilyPartition 1 m
    let Q := projRevAlt n 2 (-1)
    let v : Fin 2 → AltVec n 3 := ![projAlt n 2 (UAlt3 n), projAlt n 2 (VAlt3 n)]
    let c_scale : ℚ := 1 / (m.factorial : ℚ)
    (0 : ℚ) < c_scale ∧
    (∀ u w : AltVec n 3,
      (c_scale : ℝ) * vecDot u (evalRep (rhoAlt n 3) (nu ℝ lam) (Q w)) =
        ∑ a : Fin 2, ∑ b : Fin 2, (W3_mat m a b : ℝ) * vecDot (v a) u * vecDot (v b) w) := by
  intro n lam Q v c_scale
  have hc_pos : (0 : ℚ) < c_scale := div_pos zero_lt_one (by exact_mod_cast Nat.factorial_pos m)
  refine ⟨hc_pos, fun u w => ?_⟩
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hD : D_factor lam = m.factorial := by
    have := D_factor_tripleFamily 1 m le_rfl
    simpa [lam] using this
  have hgram := vecDot_evalRep_nu_gram (rhoAlt n 3) (fun σ x y => vecDot_rhoAlt σ x y) lam Q
    (projRevAlt_symm (-1)) (projRevAlt_idem (by omega) (by norm_num))
    (projRevAlt_comm_evalRep_nu lam (-1)) u w
  let L : List ℕ := 3 :: (List.replicate 1 2 ++ List.replicate m 1)
  have hL : sortedParts lam = L := sortedParts_tripleFamily 1 m
  have hsumL : L.sum = n := by rw [← hL]; exact sortedParts_sum lam
  have hKeq : K_elem ℝ (sortedParts lam) (sortedParts_sum lam) = K_elem ℝ L hsumL := by
    have haux : ∀ (L₁ L₂ : List ℕ) (h₁ : L₁.sum = n) (h₂ : L₂.sum = n),
        L₁ = L₂ → K_elem ℝ L₁ h₁ = K_elem ℝ L₂ h₂ := by
      rintro L₁ _ h₁ h₂ rfl; rfl
    exact haux _ _ _ _ hL
  -- Apply singleton_elim_gram with c = 5!
  have hsing : ∀ x : Fin n, 5 ≤ x.val → L[(blockOf L hsumL x).val] = 1 := by
    intro x hx
    have hblk_gt : 2 ≤ (blockOf L hsumL x).val := by
      change 2 ≤ blockOfAux (3 :: (2 :: List.replicate m 1)) 0 x.val
      simp only [blockOfAux, zero_add]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hget : ∀ b : Fin L.length, 2 ≤ b.val → L[b.val] = 1 := by
      intro ⟨idx, hidx⟩ h2
      dsimp only at h2
      rcases idx with _ | _ | idx'
      · omega
      · omega
      · simp [L]
    exact hget (blockOf L hsumL x) hblk_gt
  have hse := singleton_elim_gram (r := 2) (c := 5) L hsumL (by omega) hsing (-1) u w
  dsimp only at hse
  rw [hKeq] at hgram
  have hLHS : (c_scale : ℝ) * vecDot u (evalRep (rhoAlt n 3) (nu ℝ lam) (Q w)) =
      (1 / (m.factorial : ℝ) ^ 2) *
        ∑ A : AltIdx n 3,
          vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis A))) u *
          vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis A))) w := by
    rw [← hgram, hD]
    dsimp only [c_scale]; push_cast; field_simp [hmf_ne]
  rw [hLHS, hse]
  have hnm : n - 5 = m := by omega
  rw [hnm]
  -- Define L-coefficients (lU, lV) on AltIdx 5 3 for each of the 10 core 3-subsets!
  let coeff3 (A_c : AltIdx 5 3) : ℝ × ℝ := (((coeff3Z A_c.1).1 : ℝ) / 2, ((coeff3Z A_c.1).2 : ℝ) / 2)
  -- Helper: prove Q (K_elem (embedCore3 m A_c)) = m! • (lU • P UAlt3 + lV • P VAlt3) for ALL 10 A_c : AltIdx 5 3!
  have hcore_col : ∀ A_c : AltIdx 5 3,
      Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis (embedCore3 m A_c))) =
        (m.factorial : ℝ) • ((coeff3 A_c).1 • projAlt n 2 (UAlt3 n) + (coeff3 A_c).2 • projAlt n 2 (VAlt3 n)) := by
    intro A_c
    -- Evaluate K_col_triple1_core_r3 and average with reversal (Q = projAlt ∘ Q_rev(-1))!
    let F_c : AltVec n 3 := fun S =>
      ∑ idx : Fin 10, permSetSign (inter5 idx) A_c.1 * gapMonom (gapVec (mapAltIdx (inter5 idx) A_c)) S
    have hKF : evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis (embedCore3 m A_c)) = (m.factorial : ℝ) • F_c := by
      funext S; exact K_col_triple1_core_r3 m A_c S
    rw [hKF, map_smul]; congr 1
    -- Express F_c as a linear combination of gM4 a0 a1 a2 a3!
    have hF_eq : F_c = ∑ idx : Fin 10,
        permSetSign (inter5 idx) A_c.1 •
          gM4 n (gapVec (mapAltIdx (inter5 idx) A_c) 0)
                (gapVec (mapAltIdx (inter5 idx) A_c) 1)
                (gapVec (mapAltIdx (inter5 idx) A_c) 2)
                (gapVec (mapAltIdx (inter5 idx) A_c) 3) := by
      funext S; simp only [F_c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun idx _ => ?_
      refine congrArg (permSetSign (inter5 idx) A_c.1 * ·) ?_
      unfold gM4 gapMonom
      refine Finset.prod_congr rfl fun k _ => by fin_cases k <;> rfl
    -- Note that H = C(n - 3, 2) • 1 satisfies H = ∑_{a0+a1+a2+a3=2} gM4 a0 a1 a2 a3, and P H = 0!
    have hH_sum : ∀ S : AltIdx n 3,
        (((n - 3).choose 2 : ℕ) : ℝ) =
          gM4 n 2 0 0 0 S + gM4 n 0 2 0 0 S + gM4 n 0 0 2 0 S + gM4 n 0 0 0 2 S +
          gM4 n 1 1 0 0 S + gM4 n 1 0 1 0 S + gM4 n 1 0 0 1 S +
          gM4 n 0 1 1 0 S + gM4 n 0 1 0 1 S + gM4 n 0 0 1 1 S := by
      intro S
      have hgsum : gapVec S 0 + gapVec S 1 + gapVec S 2 + gapVec S 3 = n - 3 := by
        have h := (altIdxEquivWeakComp (n := n) (r := 3) (by omega) S).2
        simpa [altIdxEquivWeakComp, Fin.sum_univ_four, add_assoc] using h
      simp only [gM4_apply, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one]
      rw [nat_choose_two_real (n - 3), nat_choose_two_real (gapVec S 0), nat_choose_two_real (gapVec S 1),
        nat_choose_two_real (gapVec S 2), nat_choose_two_real (gapVec S 3)]
      have hsumR : ((n - 3 : ℕ) : ℝ) =
          (gapVec S 0 : ℝ) + (gapVec S 1 : ℝ) + (gapVec S 2 : ℝ) + (gapVec S 3 : ℝ) := by
        exact_mod_cast hgsum.symm
      rw [hsumR]; ring
    let H3 : AltVec n 3 := fun _ => (((n - 3).choose 2 : ℕ) : ℝ)
    have hPH0 : projAlt n 2 H3 = 0 := projAlt_const_r3 (by omega) _
    have hH3_eq : H3 = gM4 n 2 0 0 0 + gM4 n 0 2 0 0 + gM4 n 0 0 2 0 + gM4 n 0 0 0 2 +
        gM4 n 1 1 0 0 + gM4 n 1 0 1 0 + gM4 n 1 0 0 1 +
        gM4 n 0 1 1 0 + gM4 n 0 1 0 1 + gM4 n 0 0 1 1 := by
      funext S; exact hH_sum S
    -- Compute Q_rev(-1) F_c for each of the 10 explicit 3-subsets of Fin 5!
    have h10_all : ∀ X : Finset (Fin 5), X ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3 →
        X = {0, 1, 2} ∨ X = {0, 1, 3} ∨ X = {0, 1, 4} ∨
        X = {0, 2, 3} ∨ X = {0, 2, 4} ∨ X = {0, 3, 4} ∨
        X = {1, 2, 3} ∨ X = {1, 2, 4} ∨ X = {1, 3, 4} ∨ X = {2, 3, 4} := by decide
    have h10 := h10_all A_c.1 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A_c.2⟩)
    have hQ_of_odd : ∀ (cH cU cV : ℝ),
        (1 / 2 : ℝ) • (F_c + (-1 : ℝ) • revAlt n 3 F_c) = cH • H3 + cU • UAlt3 n + cV • VAlt3 n →
        Q F_c = cU • projAlt n 2 (UAlt3 n) + cV • projAlt n 2 (VAlt3 n) := by
      intro cH cU cV hodd
      change projAlt n 2 ((1 / 2 : ℝ) • (F_c + (-1 : ℝ) • revAlt n 3 F_c)) = _
      rw [hodd, map_add, map_add, map_smul, map_smul, map_smul, hPH0, smul_zero, zero_add]
    have hsign_int : ∀ (w : Equiv.Perm (Fin 5)) (X : Finset (Fin 5)),
        permSetSign w X = (permSetSignInt w X : ℝ) := by
      intro w X; unfold permSetSign permSetSignInt; push_cast
      refine Finset.prod_congr rfl fun p _ => by split_ifs <;> norm_num
    have hF_odd : (1 / 2 : ℝ) • (F_c + (-1 : ℝ) • revAlt n 3 F_c) =
        ∑ idx : Fin 10,
          let d := core3Data A_c idx
          ((d.1 : ℝ) / 2) •
            (gM4 n d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 +
             gM4 n d.2.2.2.2 d.2.2.2.1 d.2.2.1 d.2.1) := by
      rw [hF_eq, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [map_smul, gM4_revAlt (by omega), hsign_int]
      dsimp only [core3Data]
      funext S; simp; ring
    have hsum10 : ∀ f : Fin 10 → AltVec n 3,
        (∑ i : Fin 10, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
      funext S; simp [Fin.sum_univ_succ]; ring
    -- Handle each of the 10 explicit 3-subsets using pure-ℕ/ℤ kernel-verified core3DataComp!
    rcases h10 with hX | hX | hX | hX | hX | hX | hX | hX | hX | hX
    · have hAc : A_c = ⟨{0, 1, 2}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {0, 1, 2} = (0, 0) := by decide
      refine (hQ_of_odd 1 0 0 ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd, hH3_eq]
      have hd : ∀ idx : Fin 10, core3Data ⟨{0, 1, 2}, by decide⟩ idx =
          (![(1, 0, 0, 0, 2), (1, 0, 0, 1, 1), (1, 0, 0, 2, 0), (1, 0, 1, 0, 1), (1, 0, 1, 1, 0),
            (1, 0, 2, 0, 0), (1, 1, 0, 0, 1), (1, 1, 0, 1, 0), (1, 1, 1, 0, 0), (1, 2, 0, 0, 0)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 0 1 2 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
    · have hAc : A_c = ⟨{0, 1, 3}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {0, 1, 3} = (1, 0) := by decide
      refine (hQ_of_odd 0 (1 / 2) 0 ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd]
      have hd : ∀ idx : Fin 10, core3Data ⟨{0, 1, 3}, by decide⟩ idx =
          (![(1, 0, 0, 1, 1), (1, 0, 0, 0, 2), (1, 0, 0, 0, 2), (-1, 0, 0, 0, 2), (-1, 0, 0, 0, 2),
            (-1, 0, 0, 1, 1), (1, 0, 0, 0, 2), (1, 0, 0, 0, 2), (1, 0, 0, 1, 1), (1, 0, 1, 0, 1)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 0 1 3 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
    · have hAc : A_c = ⟨{0, 1, 4}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {0, 1, 4} = (-1, 0) := by decide
      refine (hQ_of_odd 1 (-1 / 2) 0 ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd, hH3_eq]
      have hd : ∀ idx : Fin 10, core3Data ⟨{0, 1, 4}, by decide⟩ idx =
          (![(1, 0, 0, 2, 0), (1, 0, 0, 2, 0), (1, 0, 0, 1, 1), (1, 0, 1, 1, 0), (1, 0, 1, 0, 1),
            (-1, 0, 1, 0, 1), (1, 1, 0, 1, 0), (1, 1, 0, 0, 1), (-1, 1, 0, 0, 1), (1, 1, 0, 0, 1)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 0 1 4 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
    · have hAc : A_c = ⟨{0, 2, 3}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {0, 2, 3} = (0, 0) := by decide
      refine (hQ_of_odd 0 0 0 ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd]
      have hd : ∀ idx : Fin 10, core3Data ⟨{0, 2, 3}, by decide⟩ idx =
          (![(1, 0, 1, 0, 1), (-1, 0, 1, 0, 1), (-1, 0, 1, 1, 0), (-1, 0, 0, 1, 1), (-1, 0, 0, 2, 0),
            (-1, 0, 0, 2, 0), (1, 0, 0, 1, 1), (1, 0, 0, 2, 0), (1, 0, 0, 2, 0), (1, 0, 1, 1, 0)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 0 2 3 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
    · have hAc : A_c = ⟨{0, 2, 4}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {0, 2, 4} = (0, 0) := by decide
      refine (hQ_of_odd 0 0 0 ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd]
      have hd : ∀ idx : Fin 10, core3Data ⟨{0, 2, 4}, by decide⟩ idx =
          (![(1, 0, 1, 1, 0), (1, 0, 2, 0, 0), (-1, 0, 2, 0, 0), (1, 0, 2, 0, 0), (-1, 0, 2, 0, 0),
            (-1, 0, 1, 1, 0), (1, 1, 1, 0, 0), (-1, 1, 1, 0, 0), (-1, 1, 0, 1, 0), (1, 1, 0, 1, 0)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 0 2 4 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
    · have hAc : A_c = ⟨{0, 3, 4}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {0, 3, 4} = (0, -1) := by decide
      refine (hQ_of_odd (1 / 2) 0 (-1 / 2) ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd, hH3_eq]
      have hd : ∀ idx : Fin 10, core3Data ⟨{0, 3, 4}, by decide⟩ idx =
          (![(1, 0, 2, 0, 0), (1, 0, 1, 1, 0), (1, 0, 1, 0, 1), (1, 0, 0, 2, 0), (1, 0, 0, 1, 1),
            (1, 0, 0, 0, 2), (-1, 0, 0, 2, 0), (-1, 0, 0, 1, 1), (-1, 0, 0, 0, 2), (1, 0, 0, 0, 2)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 0 3 4 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
    · have hAc : A_c = ⟨{1, 2, 3}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {1, 2, 3} = (-1, 0) := by decide
      refine (hQ_of_odd 1 (-1 / 2) 0 ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd, hH3_eq]
      have hd : ∀ idx : Fin 10, core3Data ⟨{1, 2, 3}, by decide⟩ idx =
          (![(1, 1, 0, 0, 1), (-1, 1, 0, 0, 1), (-1, 1, 0, 1, 0), (1, 1, 0, 0, 1), (1, 1, 0, 1, 0),
            (1, 1, 1, 0, 0), (1, 0, 1, 0, 1), (1, 0, 1, 1, 0), (1, 0, 2, 0, 0), (1, 0, 2, 0, 0)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 1 2 3 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
    · have hAc : A_c = ⟨{1, 2, 4}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {1, 2, 4} = (1, 0) := by decide
      refine (hQ_of_odd 0 (1 / 2) 0 ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd]
      have hd : ∀ idx : Fin 10, core3Data ⟨{1, 2, 4}, by decide⟩ idx =
          (![(1, 1, 0, 1, 0), (1, 1, 1, 0, 0), (-1, 1, 1, 0, 0), (1, 2, 0, 0, 0), (-1, 2, 0, 0, 0),
            (1, 2, 0, 0, 0), (1, 2, 0, 0, 0), (-1, 2, 0, 0, 0), (1, 2, 0, 0, 0), (1, 1, 1, 0, 0)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 1 2 4 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
    · have hAc : A_c = ⟨{1, 3, 4}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {1, 3, 4} = (0, 2) := by decide
      refine (hQ_of_odd 0 0 1 ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd]
      have hd : ∀ idx : Fin 10, core3Data ⟨{1, 3, 4}, by decide⟩ idx =
          (![(1, 1, 1, 0, 0), (1, 1, 0, 1, 0), (1, 1, 0, 0, 1), (-1, 1, 0, 1, 0), (-1, 1, 0, 0, 1),
            (1, 1, 0, 0, 1), (-1, 0, 1, 1, 0), (-1, 0, 1, 0, 1), (1, 0, 1, 0, 1), (1, 0, 0, 1, 1)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 1 3 4 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
    · have hAc : A_c = ⟨{2, 3, 4}, by decide⟩ := Subtype.ext hX
      subst hAc; have hc : coeff3Z {2, 3, 4} = (0, -1) := by decide
      refine (hQ_of_odd (1 / 2) 0 (-1 / 2) ?_).trans (by simp only [coeff3, hc]; funext S; simp)
      rw [hF_odd, hH3_eq]
      have hd : ∀ idx : Fin 10, core3Data ⟨{2, 3, 4}, by decide⟩ idx =
          (![(1, 2, 0, 0, 0), (-1, 2, 0, 0, 0), (1, 2, 0, 0, 0), (-1, 1, 1, 0, 0), (1, 1, 1, 0, 0),
            (1, 1, 0, 1, 0), (-1, 0, 2, 0, 0), (1, 0, 2, 0, 0), (1, 0, 1, 1, 0), (1, 0, 0, 2, 0)] :
            Fin 10 → ℤ × ℕ × ℕ × ℕ × ℕ) idx := fun idx => by
        rw [core3Data_eq_comp 2 3 4 (by decide) (by decide) idx]; revert idx; decide
      simp_rw [hd]; rw [hsum10]; funext S; simp [UAlt3, VAlt3]; ring
  -- Reindex the core 3-subset sum over AltIdx 5 3 and core 2-subset sum over AltIdx 5 2!
  let emb5 : Fin 5 ↪ Fin n := ⟨fun x => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (congrArg Fin.val h : _)⟩
  have hsum_core3 :
      (∑ A ∈ Finset.univ.filter (fun A : AltIdx n 3 => ∀ x ∈ A.1, x.val < 5),
        vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis A))) u *
        vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis A))) w) =
      (m.factorial : ℝ) ^ 2 *
        (1 * vecDot (v 0) u * vecDot (v 0) w + (3 / 2 : ℝ) * vecDot (v 1) u * vecDot (v 1) w) := by
    have hbij : (∑ A ∈ Finset.univ.filter (fun A : AltIdx n 3 => ∀ x ∈ A.1, x.val < 5),
        vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis A))) u *
        vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis A))) w) =
        ∑ A_c : AltIdx 5 3,
          vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis (embedCore3 m A_c)))) u *
          vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis (embedCore3 m A_c)))) w := by
      symm
      refine Finset.sum_bij (fun A_c _ => embedCore3 m A_c) ?_ ?_ ?_ ?_
      · intro A_c _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
        rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.isLt
      · intro A1 _ A2 _ heq
        apply Subtype.ext; ext y
        have h := congrArg (fun S : AltIdx n 3 => emb5 y ∈ S.1) heq
        simpa [embedCore3, emb5] using h
      · intro A hA
        have hc := (Finset.mem_filter.mp hA).2
        let S5 : Finset (Fin 5) := Finset.univ.filter (fun y : Fin 5 => emb5 y ∈ A.1)
        have hS5c : S5.card = 3 := by
          rw [← A.2]
          refine Finset.card_bij (fun y _ => emb5 y) ?_ ?_ ?_
          · intro y hy; exact (Finset.mem_filter.mp hy).2
          · intro _ _ _ _ h; exact emb5.injective h
          · intro x hx
            have hxe : emb5 ⟨x.val, hc x hx⟩ = x := Fin.ext rfl
            exact ⟨⟨x.val, hc x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe.symm ▸ hx⟩, hxe⟩
        refine ⟨⟨S5, hS5c⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; ext x
        simp only [embedCore3, Finset.mem_map, S5, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨y, hy, hEq⟩ => hEq ▸ hy, fun hx =>
          let hxe : emb5 ⟨x.val, hc x hx⟩ = x := Fin.ext rfl
          ⟨⟨x.val, hc x hx⟩, hxe.symm ▸ hx, hxe⟩⟩
      · intro _ _; rfl
    rw [hbij]
    have hstep : ∀ A_c : AltIdx 5 3,
        vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis (embedCore3 m A_c)))) u *
        vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (stdBasis (embedCore3 m A_c)))) w =
        (m.factorial : ℝ) ^ 2 *
          ((((coeff3Z A_c.1).1 * (coeff3Z A_c.1).1 : ℤ) : ℝ) / 4 * vecDot (v 0) u * vecDot (v 0) w +
           (((coeff3Z A_c.1).1 * (coeff3Z A_c.1).2 : ℤ) : ℝ) / 4 * (vecDot (v 0) u * vecDot (v 1) w + vecDot (v 1) u * vecDot (v 0) w) +
           (((coeff3Z A_c.1).2 * (coeff3Z A_c.1).2 : ℤ) : ℝ) / 4 * vecDot (v 1) u * vecDot (v 1) w) := by
      intro A_c
      rw [hcore_col A_c, vecDot_smul_left, vecDot_smul_left, vecDot_add_left, vecDot_add_left,
        vecDot_smul_left, vecDot_smul_left, vecDot_smul_left, vecDot_smul_left]
      dsimp only [v, coeff3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      push_cast; ring
    rw [Finset.sum_congr rfl fun A_c _ => hstep A_c, ← Finset.mul_sum]
    congr 1
    have hsum_pc3 : ∀ f : Finset (Fin 5) → ℤ,
        (∑ A_c : AltIdx 5 3, f A_c.1) = ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, f S := fun f =>
      Finset.sum_bij (fun A_c _ => A_c.1)
        (fun A_c _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A_c.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun S hS => ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hsumZ1 : (∑ A_c : AltIdx 5 3, (coeff3Z A_c.1).1 * (coeff3Z A_c.1).1) = (4 : ℤ) := by
      rw [hsum_pc3 (fun S => (coeff3Z S).1 * (coeff3Z S).1)]; decide
    have hsumZ12 : (∑ A_c : AltIdx 5 3, (coeff3Z A_c.1).1 * (coeff3Z A_c.1).2) = (0 : ℤ) := by
      rw [hsum_pc3 (fun S => (coeff3Z S).1 * (coeff3Z S).2)]; decide
    have hsumZ2 : (∑ A_c : AltIdx 5 3, (coeff3Z A_c.1).2 * (coeff3Z A_c.1).2) = (6 : ℤ) := by
      rw [hsum_pc3 (fun S => (coeff3Z S).2 * (coeff3Z S).2)]; decide
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Int.cast_sum]
    rw [hsumZ1, hsumZ12, hsumZ2]; norm_num
  have hsum_core2 :
      (∑ D ∈ Finset.univ.filter (fun D : AltIdx n 2 => ∀ x ∈ D.1, x.val < 5),
        (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 5)) \ D.1,
          insertSign D.1 x * vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (insertAlt D x))) u) *
        (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 5)) \ D.1,
          insertSign D.1 x * vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (insertAlt D x))) w)) =
      (m.factorial : ℝ) ^ 2 *
        (3 * (vecDot (v 0) u + vecDot (v 1) u) * (vecDot (v 0) w + vecDot (v 1) w)) := by
    let embedCore2 (D_c : AltIdx 5 2) : AltIdx n 2 := ⟨D_c.1.map emb5, by rw [Finset.card_map, D_c.2]⟩
    have hbij : (∑ D ∈ Finset.univ.filter (fun D : AltIdx n 2 => ∀ x ∈ D.1, x.val < 5),
        (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 5)) \ D.1,
          insertSign D.1 x * vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (insertAlt D x))) u) *
        (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 5)) \ D.1,
          insertSign D.1 x * vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (insertAlt D x))) w)) =
        ∑ D_c : AltIdx 5 2,
          (m.factorial : ℝ) ^ 2 *
            ((((bdryZ D_c).1 : ℝ) / 2) * vecDot (v 0) u + (((bdryZ D_c).2 : ℝ) / 2) * vecDot (v 1) u) *
            ((((bdryZ D_c).1 : ℝ) / 2) * vecDot (v 0) w + (((bdryZ D_c).2 : ℝ) / 2) * vecDot (v 1) w) := by
      symm
      refine Finset.sum_bij (fun D_c _ => embedCore2 D_c) ?_ ?_ ?_ ?_
      · intro D_c _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
        rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.isLt
      · intro D1 _ D2 _ heq
        apply Subtype.ext; ext y
        have h := congrArg (fun S : AltIdx n 2 => emb5 y ∈ S.1) heq
        simpa [embedCore2, emb5] using h
      · intro D hD
        have hc := (Finset.mem_filter.mp hD).2
        let S5 : Finset (Fin 5) := Finset.univ.filter (fun y : Fin 5 => emb5 y ∈ D.1)
        have hS5c : S5.card = 2 := by
          rw [← D.2]
          refine Finset.card_bij (fun y _ => emb5 y) ?_ ?_ ?_
          · intro y hy; exact (Finset.mem_filter.mp hy).2
          · intro _ _ _ _ h; exact emb5.injective h
          · intro x hx
            have hxe : emb5 ⟨x.val, hc x hx⟩ = x := Fin.ext rfl
            exact ⟨⟨x.val, hc x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe.symm ▸ hx⟩, hxe⟩
        refine ⟨⟨S5, hS5c⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; ext x
        simp only [embedCore2, Finset.mem_map, S5, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨y, hy, hEq⟩ => hEq ▸ hy, fun hx =>
          let hxe : emb5 ⟨x.val, hc x hx⟩ = x := Fin.ext rfl
          ⟨⟨x.val, hc x hx⟩, hxe.symm ▸ hx, hxe⟩⟩
      · intro D_c _
        have hvec : ∀ z : AltVec n 3,
            (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 5)) \ (embedCore2 D_c).1,
              insertSign (embedCore2 D_c).1 x *
                vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (insertAlt (embedCore2 D_c) x))) z) =
            (m.factorial : ℝ) * ((((bdryZ D_c).1 : ℝ) / 2) * vecDot (v 0) z + (((bdryZ D_c).2 : ℝ) / 2) * vecDot (v 1) z) := by
          intro z
          have hbijx : (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < 5)) \ (embedCore2 D_c).1,
              insertSign (embedCore2 D_c).1 x *
                vecDot (Q (evalRep (rhoAlt n 3) (K_elem ℝ L hsumL) (insertAlt (embedCore2 D_c) x))) z) =
              ∑ y ∈ (Finset.univ \ D_c.1),
                (insertSignZ D_c.1 y : ℝ) * ((m.factorial : ℝ) *
                  ((((coeff3Z (insert y D_c.1)).1 : ℝ) / 2) * vecDot (v 0) z +
                   (((coeff3Z (insert y D_c.1)).2 : ℝ) / 2) * vecDot (v 1) z)) := by
            symm
            refine Finset.sum_bij (fun y _ => emb5 y) ?_ ?_ ?_ ?_
            · intro y hy
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩,
                fun hm => (Finset.mem_sdiff.mp hy).2 (by simpa [embedCore2, emb5] using hm)⟩
            · intro _ _ _ _ h; exact emb5.injective h
            · intro x hx
              rcases Finset.mem_sdiff.mp hx with ⟨hx5, hxD⟩
              have hlt5 : x.val < 5 := (Finset.mem_filter.mp hx5).2
              refine ⟨⟨x.val, hlt5⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hxD ?_⟩, Fin.ext rfl⟩
              exact Finset.mem_map.mpr ⟨⟨x.val, hlt5⟩, hm, Fin.ext rfl⟩
            · intro y hy
              have hynot : y ∉ D_c.1 := (Finset.mem_sdiff.mp hy).2
              have hnot_emb : emb5 y ∉ (embedCore2 D_c).1 := fun hm => hynot (by simpa [embedCore2, emb5] using hm)
              have hsign_eq : insertSign (embedCore2 D_c).1 (emb5 y) = (insertSignZ D_c.1 y : ℝ) := by
                unfold insertSign insertSignZ; push_cast; congr 1
                refine Finset.card_bij (fun a ha => ⟨a.val, by
                  rcases Finset.mem_map.mp (Finset.mem_filter.mp ha).1 with ⟨b, _, rfl⟩; exact b.isLt⟩) ?_ ?_ ?_
                · intro a ha
                  rcases Finset.mem_filter.mp ha with ⟨haD, halt⟩
                  rcases Finset.mem_map.mp haD with ⟨b, hb, rfl⟩
                  exact Finset.mem_filter.mpr ⟨hb, halt⟩
                · intro _ _ _ _ h; exact Fin.ext (congrArg Fin.val h : _)
                · intro b hb
                  rcases Finset.mem_filter.mp hb with ⟨hbD, hblt⟩
                  exact ⟨emb5 b, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨b, hbD, rfl⟩, hblt⟩, Fin.ext rfl⟩
              have hidx_eq : (⟨insert (emb5 y) (embedCore2 D_c).1, by
                  rw [Finset.card_insert_of_notMem hnot_emb, (embedCore2 D_c).2]⟩ : AltIdx n 3) =
                  embedCore3 m ⟨insert y D_c.1, by rw [Finset.card_insert_of_notMem hynot, D_c.2]⟩ := by
                apply Subtype.ext; ext x; simp [embedCore2, embedCore3, emb5]
              rw [insertAlt_of_notMem (embedCore2 D_c) hnot_emb, hsign_eq, hidx_eq, hcore_col]
              rw [vecDot_smul_left, vecDot_add_left, vecDot_smul_left, vecDot_smul_left]
              rfl
          rw [hbijx]
          dsimp only [bdryZ, bdryZS]
          push_cast
          rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul, Finset.sum_mul, mul_add,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hvec u, hvec w]; ring
    rw [hbij]
    have hstep : ∀ D_c : AltIdx 5 2,
        (m.factorial : ℝ) ^ 2 *
          ((((bdryZ D_c).1 : ℝ) / 2) * vecDot (v 0) u + (((bdryZ D_c).2 : ℝ) / 2) * vecDot (v 1) u) *
          ((((bdryZ D_c).1 : ℝ) / 2) * vecDot (v 0) w + (((bdryZ D_c).2 : ℝ) / 2) * vecDot (v 1) w) =
        (m.factorial : ℝ) ^ 2 *
          ((((bdryZ D_c).1 * (bdryZ D_c).1 : ℤ) : ℝ) / 4 * vecDot (v 0) u * vecDot (v 0) w +
           (((bdryZ D_c).1 * (bdryZ D_c).2 : ℤ) : ℝ) / 4 * (vecDot (v 0) u * vecDot (v 1) w + vecDot (v 1) u * vecDot (v 0) w) +
           (((bdryZ D_c).2 * (bdryZ D_c).2 : ℤ) : ℝ) / 4 * vecDot (v 1) u * vecDot (v 1) w) := by
      intro D_c; push_cast; ring
    rw [Finset.sum_congr rfl fun D_c _ => hstep D_c, ← Finset.mul_sum]
    congr 1
    have hsum_pc2 : ∀ f : Finset (Fin 5) → ℤ,
        (∑ D_c : AltIdx 5 2, f D_c.1) = ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, f S := fun f =>
      Finset.sum_bij (fun D_c _ => D_c.1)
        (fun D_c _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, D_c.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun S hS => ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hZ1 : (∑ D_c : AltIdx 5 2, (bdryZ D_c).1 * (bdryZ D_c).1) = (12 : ℤ) := by
      simp only [bdryZ]; rw [hsum_pc2 (fun S => (bdryZS S).1 * (bdryZS S).1)]; decide
    have hZ12 : (∑ D_c : AltIdx 5 2, (bdryZ D_c).1 * (bdryZ D_c).2) = (12 : ℤ) := by
      simp only [bdryZ]; rw [hsum_pc2 (fun S => (bdryZS S).1 * (bdryZS S).2)]; decide
    have hZ2 : (∑ D_c : AltIdx 5 2, (bdryZ D_c).2 * (bdryZ D_c).2) = (12 : ℤ) := by
      simp only [bdryZ]; rw [hsum_pc2 (fun S => (bdryZS S).2 * (bdryZS S).2)]; decide
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Int.cast_sum]
    rw [hZ1, hZ12, hZ2]; push_cast; ring
  rw [hsum_core3, hsum_core2]
  simp only [Fin.sum_univ_two, W3_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp [hmf_ne, hm_ne]; ring

/-- Number-theoretic exclusion for `eq:U4`: `(3n - 11)^2 + 240` is a square for integer `n ≥ 6`
ONLY at `n = 6` and `n = 13`. -/
lemma k1_alt3_disc_not_square {n : ℕ} (hn : 6 ≤ n) (hn6 : n ≠ 6) (hn13 : n ≠ 13) :
    ¬ IsSquare (((3 * (n : ℤ) - 11) ^ 2 + 240 : ℤ)) := by
  rintro ⟨y, hy⟩
  have hsq : y ^ 2 = (3 * (n : ℤ) - 11) ^ 2 + 240 := by linarith [sq y]
  set Y : ℤ := |y|
  have hY0 : 0 ≤ Y := abs_nonneg y
  have hY2 : Y ^ 2 = (3 * (n : ℤ) - 11) ^ 2 + 240 := by rw [sq_abs, hsq]
  set X : ℤ := 3 * (n : ℤ) - 11
  have hXpos : 7 ≤ X := by omega
  have hYgt : X < Y := by nlinarith
  have hdiff : (Y - X) * (Y + X) = 240 := by nlinarith
  have hpar : (Y - X) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one (Y - X) with h | h
    · exact h
    · exfalso
      have h2 : (Y + X) % 2 = 1 := by omega
      have h3 : ((Y - X) * (Y + X)) % 2 = 1 := by rw [Int.mul_emod, h, h2]; rfl
      rw [hdiff] at h3; norm_num at h3
  set a : ℤ := (Y - X) / 2
  set b : ℤ := (Y + X) / 2
  have ha2 : 2 * a = Y - X := by omega
  have hb2 : 2 * b = Y + X := by omega
  have hab : a * b = 60 := by nlinarith
  have hba : b - a = X := by omega
  have ha_pos : 1 ≤ a := by omega
  have ha_le : a ≤ 7 := by nlinarith
  interval_cases a <;> omega

/-- Explicit `k = 1, Λ³ V₀` clause of Theorem 2 (`paper.tex` Theorem `thm:triple`):
for `m ≥ 1` (`n = 5 + m ≥ 6`) and `n ∉ {6, 13}`, `evalRep (rhoAlt (5 + m) 3) (nu ℝ (tripleFamilyPartition 1 m))`
has TWO DISTINCT irrational eigenvalues on `Λ³ V₀` (`Fix(projAlt (5 + m) 2)`), and
`HasIrrationalEigenvalue (tripleFamilyPartition 1 m)` holds. -/
theorem triple_k1_alt3_irrational (m : ℕ) (hm : 1 ≤ m) (h6 : 5 + m ≠ 6) (h13 : 5 + m ≠ 13) :
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : AltVec (5 + m) 3, w₁ ≠ 0 ∧ projAlt (5 + m) 2 w₁ = w₁ ∧
        evalRep (rhoAlt (5 + m) 3) (nu ℝ (tripleFamilyPartition 1 m)) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : AltVec (5 + m) 3, w₂ ≠ 0 ∧ projAlt (5 + m) 2 w₂ = w₂ ∧
        evalRep (rhoAlt (5 + m) 3) (nu ℝ (tripleFamilyPartition 1 m)) w₂ = μ₂ • w₂)) ∧
    HasIrrationalEigenvalue (tripleFamilyPartition 1 m) := by
  set n := 5 + m
  have hn6 : 6 ≤ n := by omega
  rcases triple_k1_alt3_gram_weight m hm with ⟨hc_pos, hGram⟩
  have hvQ : ∀ a : Fin 2, projRevAlt n 2 (-1) (![projAlt n 2 (UAlt3 n), projAlt n 2 (VAlt3 n)] a) =
      ![projAlt n 2 (UAlt3 n), projAlt n 2 (VAlt3 n)] a := by
    intro a; fin_cases a
    · exact projRevAlt_PUAlt3 (by omega)
    · exact projRevAlt_PVAlt3 (by omega)
  have hG : ∀ a b : Fin 2,
      vecDot (![projAlt n 2 (UAlt3 n), projAlt n 2 (VAlt3 n)] a)
             (![projAlt n 2 (UAlt3 n), projAlt n 2 (VAlt3 n)] b) = (G3_mat n a b : ℝ) := by
    intro a b; fin_cases a <;> fin_cases b
    · exact vecDot_PU_PU hn6
    · exact vecDot_PU_PV hn6
    · rw [vecDot_comm]; exact vecDot_PU_PV hn6
    · exact vecDot_PV_PV hn6
  -- Exact eq:U4 discriminant identity: Δ = q^2 * ((3n - 11)^2 + 240)!
  let q : ℚ := ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / 2520
  have hq_pos : (0 : ℚ) < q := by
    have hn' : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn6
    have : (0 : ℚ) < (n : ℚ) - 4 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 3 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 2 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    positivity
  have hΔ_eq :
      let M := W3_mat m * G3_mat n
      (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
        q ^ 2 * (((3 * (n : ℤ) - 11) ^ 2 + 240 : ℤ) : ℚ) := by
    simp only [W3_mat, G3_mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, q]
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hn_m : (n : ℚ) = 5 + (m : ℚ) := by dsimp only [n]; push_cast; ring
    push_cast
    field_simp [hm_ne]; rw [hn_m]; ring
  have hΔpos :
      let M := W3_mat m * G3_mat n
      (0 : ℚ) < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    dsimp only at hΔ_eq ⊢
    rw [hΔ_eq]
    have hbr : (0 : ℚ) < (((3 * (n : ℤ) - 11) ^ 2 + 240 : ℤ) : ℚ) := by
      exact_mod_cast (show (0 : ℤ) < (3 * (n : ℤ) - 11) ^ 2 + 240 by nlinarith)
    exact mul_pos (sq_pos_of_pos hq_pos) hbr
  have hΔnsq :
      let M := W3_mat m * G3_mat n
      ¬ IsSquare ((M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) := by
    dsimp only at hΔ_eq ⊢
    rw [hΔ_eq]
    apply not_isSquare_of_mul_sq (r := q⁻¹)
    have hqne : q ≠ 0 := ne_of_gt hq_pos
    have hsimp : (q⁻¹) ^ 2 * (q ^ 2 * (((3 * (n : ℤ) - 11) ^ 2 + 240 : ℤ) : ℚ)) =
        (((3 * (n : ℤ) - 11) ^ 2 + 240 : ℤ) : ℚ) := by field_simp [hqne]
    rw [hsimp]
    exact not_isSquare_rat_of_int (k1_alt3_disc_not_square hn6 h6 h13)
  rcases exists_two_irrational_eigs_of_gram_weight (rhoAlt n 3) (tripleFamilyPartition 1 m)
    (projRevAlt n 2 (-1)) ![projAlt n 2 (UAlt3 n), projAlt n 2 (VAlt3 n)] hvQ
    (W3_mat m) (G3_mat n) hG (G3_mat_det_pos hn6) _ hc_pos hGram hΔpos hΔnsq with
    ⟨⟨μ₁, μ₂, hne, hi1, hi2, ⟨w₁, hw10, hw1Q, hw1e⟩, ⟨w₂, hw20, hw2Q, hw2e⟩⟩, hirr⟩
  have hQ_to_P : ∀ w : AltVec n 3, projRevAlt n 2 (-1) w = w → projAlt n 2 w = w := fun w hw => by
    rw [← hw]; exact projAlt_idempotent (by omega) _
  exact ⟨⟨μ₁, μ₂, hne, hi1, hi2, ⟨w₁, hw10, hQ_to_P w₁ hw1Q, hw1e⟩, ⟨w₂, hw20, hQ_to_P w₂ hw2Q, hw2e⟩⟩, hirr⟩

/-- Explicit `k = 1, Λ² V₀` clause of Theorem 2 (`n = 5 + m ∈ {5, 6, 13}`). -/
theorem triple_k1_alt2_irrational (m : ℕ) (hmem : 5 + m = 5 ∨ 5 + m = 6 ∨ 5 + m = 13) :
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : AltVec (3 + 2 * 1 + m) 2, w₁ ≠ 0 ∧ projAlt (3 + 2 * 1 + m) 1 w₁ = w₁ ∧
        evalRep (rhoAlt (3 + 2 * 1 + m) 2) (nu ℝ (tripleFamilyPartition 1 m)) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : AltVec (3 + 2 * 1 + m) 2, w₂ ≠ 0 ∧ projAlt (3 + 2 * 1 + m) 1 w₂ = w₂ ∧
        evalRep (rhoAlt (3 + 2 * 1 + m) 2) (nu ℝ (tripleFamilyPartition 1 m)) w₂ = μ₂ • w₂)) ∧
    HasIrrationalEigenvalue (tripleFamilyPartition 1 m) := by
  rcases hmem with h5 | h6 | h13
  · have : m = 0 := by omega
    subst this; exact triple_alt2_exc_1_5
  · have : m = 1 := by omega
    subst this; exact triple_alt2_exc_1_6
  · have : m = 8 := by omega
    subst this; exact triple_alt2_exc_1_13

end TripleK1Alt3Sector

end RSWShuffling
