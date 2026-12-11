import RSWShuffling.SharedPlacement

/-!
# Theorem 3: Alternating-Pair Discriminant and Irrationality for `(4, 2^k, 1^m)`

This file proves Theorem 3 (`thm:four`) of Reiner-Saliola-Welker:
for `lambda = (4, 2^k, 1^m)` (`k >= 1`, `m >= 0`, `n = 4 + 2k + m`),
1. Reversal-even `Λ² V₀` rank-two Gram-weight reduction (`eq:A2`) and alternating
   discriminant `D(n, k)` (`eq:A3`), yielding `four_irrational_of_alt_disc`.
2. Fixed-singleton asymptotic theorem (`thm:four(b)`): for every fixed `m >= 0`,
   `D(n, (n - m - 4) / 2)` is never a square for all `n > max(1000*(m + 1), S_m / 160)`.
3. Complete coverage for `m = 0, 1` (`thm:four(a)`) and the affine symmetric-square ray
   `(k, m) = (3t, 8t)` (`thm:four(c)`) via strict cubic monotonicity (`m^3 f_d(n) - n^3 f_d(m) > 0`
   for `A > 0, B < 0, C < 0, D < 0`) and pure-kernel binary range checking (`decide` only).
4. Main export: `theorem_3_four_irrational`.
-/

namespace RSWShuffling

open scoped BigOperators

/-! ## Section 1: Binomial Casts (`10, 11`) and Curl-Zero Criterion on `Λ² V₀` -/

section Alt2Tools

lemma choose_cast_10 {n : ℕ} (hn : 6 ≤ n) :
    (n.choose 10 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
        ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7) * ((n : ℝ) - 8) * ((n : ℝ) - 9) / 3628800 := by
  by_cases h10 : 10 ≤ n
  · rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have h4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    have h5 : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
    have h6 : ((n - 6 : ℕ) : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    have h7 : ((n - 7 : ℕ) : ℝ) = (n : ℝ) - 7 := by rw [Nat.cast_sub (by omega)]; simp
    have h8 : ((n - 8 : ℕ) : ℝ) = (n : ℝ) - 8 := by rw [Nat.cast_sub (by omega)]; simp
    have h9 : ((n - 9 : ℕ) : ℝ) = (n : ℝ) - 9 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; ring
  · interval_cases n <;> norm_num [Nat.choose]

lemma choose_cast_11 {n : ℕ} (hn : 6 ≤ n) :
    (n.choose 11 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
        ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7) * ((n : ℝ) - 8) *
        ((n : ℝ) - 9) * ((n : ℝ) - 10) / 39916800 := by
  by_cases h11 : 11 ≤ n
  · rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have h4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    have h5 : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
    have h6 : ((n - 6 : ℕ) : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    have h7 : ((n - 7 : ℕ) : ℝ) = (n : ℝ) - 7 := by rw [Nat.cast_sub (by omega)]; simp
    have h8 : ((n - 8 : ℕ) : ℝ) = (n : ℝ) - 8 := by rw [Nat.cast_sub (by omega)]; simp
    have h9 : ((n - 9 : ℕ) : ℝ) = (n : ℝ) - 9 := by rw [Nat.cast_sub (by omega)]; simp
    have h10 : ((n - 10 : ℕ) : ℝ) = (n : ℝ) - 10 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; ring
  · interval_cases n <;> norm_num [Nat.choose]

/-- Helper: `gapVec` of `{i, j}` (`i < j`) equals `![i.val, j.val - i.val - 1, n - 1 - j.val]`. -/
lemma gapVec_pair {n : ℕ} {i j : Fin n} (hij : i < j) :
    let S : AltIdx n 2 := ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩
    gapVec S 0 = i.val ∧ gapVec S 1 = j.val - i.val - 1 ∧ gapVec S 2 = n - 1 - j.val := by
  intro S
  have he0 : S.1.orderEmbOfFin S.2 0 = i := by
    let f : Fin 2 → S.1 := fun k => if k = 0 then ⟨i, by simp [S]⟩ else ⟨j, by simp [S]⟩
    have hf : StrictMono f := fun a b hab => by fin_cases a <;> fin_cases b <;> simp [f, hij] at hab ⊢
    have hiso : S.1.orderIsoOfFin S.2 = ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf.injective, by rw [Fintype.card_fin, Fintype.card_coe, S.2]⟩), fun {a b} => hf.le_iff_le⟩ :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp hiso) 0)
  have he1 : S.1.orderEmbOfFin S.2 1 = j := by
    let f : Fin 2 → S.1 := fun k => if k = 0 then ⟨i, by simp [S]⟩ else ⟨j, by simp [S]⟩
    have hf : StrictMono f := fun a b hab => by fin_cases a <;> fin_cases b <;> simp [f, hij] at hab ⊢
    have hiso : S.1.orderIsoOfFin S.2 = ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf.injective, by rw [Fintype.card_fin, Fintype.card_coe, S.2]⟩), fun {a b} => hf.le_iff_le⟩ :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp hiso) 1)
  refine ⟨?_, ?_, ?_⟩
  · unfold gapVec; rw [dif_neg (by decide), dif_pos (by decide)]; exact congrArg Fin.val he0
  · unfold gapVec; rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide)]
    exact congrArg₂ (fun a b => a - b - 1) (congrArg Fin.val he1) (congrArg Fin.val he0)
  · unfold gapVec; rw [dif_neg (by decide), dif_neg (by decide), dif_pos (by decide)]
    exact congrArg (fun a => n - 1 - a) (congrArg Fin.val he1)

/-- **Curl-Zero Criterion on `Λ² V₀`**: if `f : AltVec n 2` (`2 <= n`) has vanishing curl
`f {i, j} + f {j, l} = f {i, l}` for all `i < j < l`, then `projAlt n 1 f = 0`. -/
lemma projAlt_eq_zero_of_curl_zero {n : ℕ} (hn : 2 ≤ n) (f : AltVec n 2)
    (hcurl : ∀ i j l : Fin n, (hij : i < j) → (hjl : j < l) →
      f ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ +
      f ⟨{j, l}, Finset.card_pair (ne_of_lt hjl)⟩ =
      f ⟨{i, l}, Finset.card_pair (ne_of_lt (lt_trans hij hjl))⟩) :
    projAlt n 1 f = 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let b : AltVec n 1 := fun T =>
    let x := T.1.orderEmbOfFin T.2 0
    if hx : z0 < x then f ⟨{z0, x}, Finset.card_pair (ne_of_lt hx)⟩ else 0
  have hwedge : f = wedgeU n 1 b := by
    funext S
    let e := S.1.orderEmbOfFin S.2
    have hlt : e 0 < e 1 := e.strictMono (by decide)
    have hS : S.1 = {e 0, e 1} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; have hr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hr with ⟨k, rfl⟩; fin_cases k <;> simp
      · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S.1 S.2 _
    have h0S : e 0 ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 0
    have h1S : e 1 ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 1
    have hRHS : wedgeU n 1 b S =
        b ⟨{e 1}, Finset.card_singleton _⟩ - b ⟨{e 0}, Finset.card_singleton _⟩ := by
      change (∑ x : Fin n, if hx : x ∈ S.1 then
          insertSign (S.1.erase x) x * b ⟨S.1.erase x, by rw [Finset.card_erase_of_mem hx, S.2]⟩
        else 0) = _
      rw [Finset.sum_eq_add (e 0) (e 1) (ne_of_lt hlt)
        (fun x _ hne => by rw [dif_neg (by rw [hS]; simp [hne.1, hne.2])])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      rw [dif_pos h0S, dif_pos h1S]
      have he0 : S.1.erase (e 0) = {e 1} := by rw [hS, Finset.erase_insert (by simp [ne_of_lt hlt])]
      have he1 : S.1.erase (e 1) = {e 0} := by rw [hS, Finset.pair_comm, Finset.erase_insert (by simp [ne_of_gt hlt])]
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
      have hsub0 : (⟨S.1.erase (e 0), by rw [Finset.card_erase_of_mem h0S, S.2]⟩ : AltIdx n 1) =
          ⟨{e 1}, Finset.card_singleton _⟩ := Subtype.ext he0
      have hsub1 : (⟨S.1.erase (e 1), by rw [Finset.card_erase_of_mem h1S, S.2]⟩ : AltIdx n 1) =
          ⟨{e 0}, Finset.card_singleton _⟩ := Subtype.ext he1
      rw [hs0, hs1, hsub0, hsub1]; ring
    rw [hRHS]
    have hb_sing : ∀ x : Fin n, b ⟨{x}, Finset.card_singleton _⟩ =
        if hx : z0 < x then f ⟨{z0, x}, Finset.card_pair (ne_of_lt hx)⟩ else 0 := fun x => by
      dsimp only [b]
      have hord : ({x} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton x) 0 = x :=
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {x} (Finset.card_singleton x) 0)
      rw [hord]
    rw [hb_sing (e 1), hb_sing (e 0)]
    have hSeq : S = ⟨{e 0, e 1}, Finset.card_pair (ne_of_lt hlt)⟩ := Subtype.ext hS
    rw [hSeq]
    by_cases h0 : z0 < e 0
    · have h1 : z0 < e 1 := lt_trans h0 hlt
      rw [dif_pos h1, dif_pos h0]
      linarith [hcurl z0 (e 0) (e 1) h0 hlt]
    · have he0_eq : e 0 = z0 := Fin.ext (by have : ¬ (0 < (e 0).val) := h0; dsimp [z0]; omega)
      have h1 : z0 < e 1 := he0_eq ▸ hlt
      rw [dif_pos h1, dif_neg h0, sub_zero]
      congr 1; apply Subtype.ext; change ({e 0, e 1} : Finset (Fin n)) = {z0, e 1}; rw [he0_eq]
  rw [hwedge]
  exact projAlt_wedgeU (by omega) b

lemma gM3_revAlt_four {n : ℕ} (a0 a1 a2 : ℕ) :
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
  rw [h0, h1, h2]; ring

/-- Reversal-even symmetrization `(1/2)(I + R)` on `AltVec n 2`: sends `gM3 a b c` to
`(1/2)(gM3 a b c - gM3 c b a)`. -/
noncomputable def revEvenAlt2 (n : ℕ) : AltVec n 2 →ₗ[ℝ] AltVec n 2 :=
  (1 / 2 : ℝ) • (LinearMap.id + (1 : ℝ) • revAlt n 2)

lemma projRevAlt_one_eq (n : ℕ) :
    projRevAlt n 1 1 = (projAlt n 1).comp (revEvenAlt2 n) := rfl

lemma revEvenAlt2_gM3 (n a b c : ℕ) :
    revEvenAlt2 n (gM3 n a b c) = (1 / 2 : ℝ) • (gM3 n a b c - gM3 n c b a) := by
  simp only [revEvenAlt2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    one_smul, gM3_revAlt_four]
  funext S; simp; ring

lemma revEvenAlt2_apply_pair {n : ℕ} (f : AltVec n 2) {i j : Fin n} (hij : i < j) :
    revEvenAlt2 n f ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ =
      (1 / 2 : ℝ) * (f ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ -
        f ⟨{revPerm n j, revPerm n i}, Finset.card_pair (ne_of_lt ((revPerm_lt_iff j i).mpr hij))⟩) := by
  simp only [revEvenAlt2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    one_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, revAlt_apply]
  have h2c : (2 : ℕ).choose 2 = 1 := by decide
  rw [h2c, pow_one, neg_one_mul]
  have hmap : mapAltIdx (revPerm n) ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ =
      ⟨{revPerm n j, revPerm n i}, Finset.card_pair (ne_of_lt ((revPerm_lt_iff j i).mpr hij))⟩ := by
    apply Subtype.ext; ext x
    simp only [mapAltIdx, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩ <;> [right; left] <;> rfl
    · rintro (rfl | rfl)
      · exact ⟨j, Or.inr rfl, rfl⟩
      · exact ⟨i, Or.inl rfl, rfl⟩
  rw [hmap]; ring

end Alt2Tools

/-! ## Section 2: Basis `(X_alt, Y_alt)`, Exact Gram Matrix, Columns, and Discriminant `eq:A3` -/

section FourAltGramWeight

/-- Unprojected reversal-even vector `A` (singleton + 4-block rank 0 marginal). -/
noncomputable def A_alt_raw (n : ℕ) : AltVec n 2 :=
  (1 / 2 : ℝ) • (gM3 n 2 1 0 + gM3 n 1 2 0 - gM3 n 0 2 1 - gM3 n 0 1 2)

/-- Unprojected reversal-even vector `B` (double rank 0 + 4-block rank 0 marginal). -/
noncomputable def B_alt_raw (n : ℕ) : AltVec n 2 :=
  gM3 n 3 1 0 + gM3 n 2 2 0 + (1 / 2 : ℝ) • gM3 n 1 3 0 -
    (1 / 2 : ℝ) • gM3 n 0 3 1 - gM3 n 0 2 2 - gM3 n 0 1 3

/-- Projected basis vector `X = (n - 5) P(A)` on reversal-even `Λ² V₀`. -/
noncomputable def X_alt (n : ℕ) : AltVec n 2 :=
  ((n : ℝ) - 5) • projAlt n 1 (A_alt_raw n)

/-- Projected basis vector `Y = P(B)` on reversal-even `Λ² V₀`. -/
noncomputable def Y_alt (n : ℕ) : AltVec n 2 :=
  projAlt n 1 (B_alt_raw n)

lemma projRevAlt_X_alt {n : ℕ} (hn : 2 ≤ n) :
    projRevAlt n 1 1 (X_alt n) = X_alt n := by
  have hrev : revAlt n 2 (A_alt_raw n) = A_alt_raw n := by
    unfold A_alt_raw
    simp only [map_smul, map_sub, map_add, gM3_revAlt_four]
    funext S; simp; ring
  have h1 : projRevAlt n 1 1 (A_alt_raw n) = projAlt n 1 (A_alt_raw n) := by
    change projAlt n 1 ((1 / 2 : ℝ) • (A_alt_raw n + (1 : ℝ) • revAlt n 2 (A_alt_raw n))) = _
    rw [hrev]
    have hsm : (1 / 2 : ℝ) • (A_alt_raw n + (1 : ℝ) • A_alt_raw n) = A_alt_raw n := by
      funext S; simp; ring
    rw [hsm]
  unfold X_alt; rw [map_smul, ← h1, projRevAlt_idem (by omega) (by norm_num)]

lemma projRevAlt_Y_alt {n : ℕ} (hn : 2 ≤ n) :
    projRevAlt n 1 1 (Y_alt n) = Y_alt n := by
  have hrev : revAlt n 2 (B_alt_raw n) = B_alt_raw n := by
    unfold B_alt_raw
    simp only [map_sub, map_add, map_smul, gM3_revAlt_four]
    funext S; simp; ring
  have h1 : projRevAlt n 1 1 (B_alt_raw n) = projAlt n 1 (B_alt_raw n) := by
    change projAlt n 1 ((1 / 2 : ℝ) • (B_alt_raw n + (1 : ℝ) • revAlt n 2 (B_alt_raw n))) = _
    rw [hrev]
    have hsm : (1 / 2 : ℝ) • (B_alt_raw n + (1 : ℝ) • B_alt_raw n) = B_alt_raw n := by
      funext S; simp; ring
    rw [hsm]
  unfold Y_alt; rw [← h1, projRevAlt_idem (by omega) (by norm_num)]

/-- Exact `2 x 2` Gram matrix of `(X_alt n, Y_alt n)` from `paper.tex` Section 6.2. -/
def G_fourAlt_mat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let nq : ℚ := n
  let d : ℚ := nq - 5
  let a0 : ℚ := (nq + 1) * (nq - 1) * (nq - 2) * (nq - 3) * (nq - 4) ^ 2 / 480
  let r : ℚ := (42 - nq) / 84
  let j : ℚ := nq * (nq + 2) * (nq + 3) * (27 * nq - 112) / (105840 * (nq - 4) * d)
  !![a0 * d ^ 2, a0 * d ^ 2 * r;
     a0 * d ^ 2 * r, a0 * d ^ 2 * (r ^ 2 + j)]

/-- Exact `2 x 2` weight matrix `W` from `paper.tex` `eq:A2`. -/
def W_fourAlt_mat (k n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(n : ℚ) * ((n : ℚ) - 2) / 2 + 10 * (k : ℚ), -20 * (k : ℚ);
     -20 * (k : ℚ), 40 * (k : ℚ)]

lemma G_fourAlt_mat_det_pos {n : ℕ} (hn : 6 ≤ n) :
    (0 : ℚ) < G_fourAlt_mat n 0 0 * G_fourAlt_mat n 1 1 -
      G_fourAlt_mat n 0 1 * G_fourAlt_mat n 1 0 := by
  have hn' : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < (n : ℚ) - 2 := by linarith
  have h3 : (0 : ℚ) < (n : ℚ) - 3 := by linarith
  have h4 : (0 : ℚ) < (n : ℚ) - 4 := by linarith
  have h5 : (0 : ℚ) < (n : ℚ) - 5 := by linarith
  have h27 : (0 : ℚ) < 27 * (n : ℚ) - 112 := by linarith
  have hne4 : (n : ℚ) - 4 ≠ 0 := ne_of_gt h4
  have hne5 : (n : ℚ) - 5 ≠ 0 := ne_of_gt h5
  simp only [G_fourAlt_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have hEq :
      (((n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) ^ 2 / 480 * ((n : ℚ) - 5) ^ 2) *
      (((n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) ^ 2 / 480 * ((n : ℚ) - 5) ^ 2 *
        (((42 - (n : ℚ)) / 84) ^ 2 + (n : ℚ) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * (27 * (n : ℚ) - 112) / (105840 * ((n : ℚ) - 4) * ((n : ℚ) - 5)))) -
      (((n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) ^ 2 / 480 * ((n : ℚ) - 5) ^ 2 * ((42 - (n : ℚ)) / 84)) *
      (((n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) ^ 2 / 480 * ((n : ℚ) - 5) ^ 2 * ((42 - (n : ℚ)) / 84)) =
      ((n : ℚ) + 1) ^ 2 * ((n : ℚ) - 1) ^ 2 * ((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) ^ 2 * ((n : ℚ) - 4) ^ 3 *
        ((n : ℚ) - 5) ^ 3 * (n : ℚ) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * (27 * (n : ℚ) - 112) / (480 ^ 2 * 105840) := by
    field_simp [hne4, hne5]; ring
  rw [hEq]; positivity

private lemma iotaU_A_alt_raw {n : ℕ} (hn : 2 ≤ n) :
    iotaU n 1 (A_alt_raw n) =
      gM2 n 0 4 - (1 / 2 : ℝ) • gM2 n 1 3 - gM2 n 2 2 - (1 / 2 : ℝ) • gM2 n 3 1 + gM2 n 4 0 := by
  unfold A_alt_raw
  simp only [map_smul, map_sub, map_add, iotaU_gM3 hn]
  funext T; simp; ring

private lemma iotaU_B_alt_raw {n : ℕ} (hn : 2 ≤ n) :
    iotaU n 1 (B_alt_raw n) =
      (5 / 2 : ℝ) • gM2 n 0 5 - (1 / 2 : ℝ) • gM2 n 1 4 - (2 : ℝ) • gM2 n 2 3 -
      (2 : ℝ) • gM2 n 3 2 - (1 / 2 : ℝ) • gM2 n 4 1 + (5 / 2 : ℝ) • gM2 n 5 0 := by
  unfold B_alt_raw
  simp only [map_sub, map_add, map_smul, iotaU_gM3 hn]
  funext T; simp; ring

private lemma four_alt_rawAA {n : ℕ} (hn2 : 2 ≤ n) :
    vecDot (A_alt_raw n) (A_alt_raw n) =
      (n.choose 5 : ℝ) + (23 / 2 : ℝ) * (n.choose 6 : ℝ) + (49 / 2 : ℝ) * (n.choose 7 : ℝ) +
      14 * (n.choose 8 : ℝ) := by
  unfold A_alt_raw
  simp only [vecDot_smul_left, vecDot_smul_right, vecDot_sub_left, vecDot_sub_right,
    vecDot_add_left, vecDot_add_right, vecDot_gM3 hn2]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

private lemma four_alt_cotAA {n : ℕ} (hn2 : 2 ≤ n) :
    vecDot (iotaU n 1 (A_alt_raw n)) (iotaU n 1 (A_alt_raw n)) =
      (7 / 2 : ℝ) * (n.choose 5 : ℝ) + 63 * (n.choose 6 : ℝ) + (483 / 2 : ℝ) * (n.choose 7 : ℝ) +
      308 * (n.choose 8 : ℝ) + 126 * (n.choose 9 : ℝ) := by
  rw [iotaU_A_alt_raw hn2]
  simp only [vecDot_add_left, vecDot_add_right, vecDot_sub_left, vecDot_sub_right,
    vecDot_smul_left, vecDot_smul_right, vecDot_gM2 (by omega : 1 ≤ n)]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

private lemma four_alt_rawAB {n : ℕ} (hn2 : 2 ≤ n) :
    vecDot (A_alt_raw n) (B_alt_raw n) =
      (17 / 2 : ℝ) * (n.choose 6 : ℝ) + (127 / 2 : ℝ) * (n.choose 7 : ℝ) +
      118 * (n.choose 8 : ℝ) + 63 * (n.choose 9 : ℝ) := by
  unfold A_alt_raw B_alt_raw
  simp only [vecDot_smul_left, vecDot_smul_right, vecDot_sub_left, vecDot_sub_right,
    vecDot_add_left, vecDot_add_right, vecDot_gM3 hn2]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

private lemma four_alt_cotAB {n : ℕ} (hn2 : 2 ≤ n) :
    vecDot (iotaU n 1 (A_alt_raw n)) (iotaU n 1 (B_alt_raw n)) =
      42 * (n.choose 6 : ℝ) + 462 * (n.choose 7 : ℝ) + 1428 * (n.choose 8 : ℝ) +
      1638 * (n.choose 9 : ℝ) + 630 * (n.choose 10 : ℝ) := by
  rw [iotaU_A_alt_raw hn2, iotaU_B_alt_raw hn2]
  simp only [vecDot_add_left, vecDot_add_right, vecDot_sub_left, vecDot_sub_right,
    vecDot_smul_left, vecDot_smul_right, vecDot_gM2 (by omega : 1 ≤ n)]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

private lemma four_alt_rawBB {n : ℕ} (hn2 : 2 ≤ n) :
    vecDot (B_alt_raw n) (B_alt_raw n) =
      (9 / 2 : ℝ) * (n.choose 6 : ℝ) + (189 / 2 : ℝ) * (n.choose 7 : ℝ) +
      433 * (n.choose 8 : ℝ) + 661 * (n.choose 9 : ℝ) + 318 * (n.choose 10 : ℝ) := by
  unfold B_alt_raw
  simp only [vecDot_smul_left, vecDot_smul_right, vecDot_sub_left, vecDot_sub_right,
    vecDot_add_left, vecDot_add_right, vecDot_gM3 hn2]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

private lemma four_alt_cotBB {n : ℕ} (hn2 : 2 ≤ n) :
    vecDot (iotaU n 1 (B_alt_raw n)) (iotaU n 1 (B_alt_raw n)) =
      21 * (n.choose 6 : ℝ) + 609 * (n.choose 7 : ℝ) + 3990 * (n.choose 8 : ℝ) +
      9702 * (n.choose 9 : ℝ) + 9765 * (n.choose 10 : ℝ) + 3465 * (n.choose 11 : ℝ) := by
  rw [iotaU_B_alt_raw hn2]
  simp only [vecDot_add_left, vecDot_add_right, vecDot_sub_left, vecDot_sub_right,
    vecDot_smul_left, vecDot_smul_right, vecDot_gM2 (by omega : 1 ≤ n)]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

/-- Exact Gram matrix of `(X_alt n, Y_alt n)` for ALL `n >= 6`! -/
private lemma four_alt_gram {n : ℕ} (hn : 6 ≤ n) (a b : Fin 2) :
    vecDot (![X_alt n, Y_alt n] a) (![X_alt n, Y_alt n] b) = (G_fourAlt_mat n a b : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn6R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne_n : (n : ℝ) ≠ 0 := by linarith
  have hne4 : (n : ℝ) - 4 ≠ 0 := by linarith
  have hne5 : (n : ℝ) - 5 ≠ 0 := by linarith
  have hrawAA := four_alt_rawAA hn2
  have hcotAA := four_alt_cotAA hn2
  have hrawAB := four_alt_rawAB hn2
  have hcotAB := four_alt_cotAB hn2
  have hrawBB := four_alt_rawBB hn2
  have hcotBB := four_alt_cotBB hn2
  fin_cases a <;> fin_cases b
  · change vecDot (X_alt n) (X_alt n) = _
    unfold X_alt
    rw [vecDot_smul_left, vecDot_smul_right, vecDot_projAlt_projAlt hn1, hrawAA, hcotAA,
      choose_cast_5 (by omega), choose_cast_6 (by omega), choose_cast_7 (by omega),
      choose_cast_8 (by omega), choose_cast_9 (by omega)]
    simp only [G_fourAlt_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne_n]; ring
  · change vecDot (X_alt n) (Y_alt n) = _
    unfold X_alt Y_alt
    rw [vecDot_smul_left, vecDot_projAlt_projAlt hn1, hrawAB, hcotAB,
      choose_cast_6 (by omega), choose_cast_7 (by omega), choose_cast_8 (by omega),
      choose_cast_9 (by omega), choose_cast_10 hn]
    simp only [G_fourAlt_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne_n]; ring
  · change vecDot (Y_alt n) (X_alt n) = _
    rw [vecDot_comm]
    unfold X_alt Y_alt
    rw [vecDot_smul_left, vecDot_projAlt_projAlt hn1, hrawAB, hcotAB,
      choose_cast_6 (by omega), choose_cast_7 (by omega), choose_cast_8 (by omega),
      choose_cast_9 (by omega), choose_cast_10 hn]
    simp only [G_fourAlt_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne_n]; ring
  · change vecDot (Y_alt n) (Y_alt n) = _
    unfold Y_alt
    rw [vecDot_projAlt_projAlt hn1, hrawBB, hcotBB,
      choose_cast_6 (by omega), choose_cast_7 (by omega), choose_cast_8 (by omega),
      choose_cast_9 (by omega), choose_cast_10 hn, choose_cast_11 hn]
    simp only [G_fourAlt_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne_n, hne4, hne5]; ring

/-! ### Block Structure & All 26 Alternating-Pair Column Projections -/

def fourBlkIdx (k v : ℕ) : ℕ :=
  if v < 4 then 0 else if v < 4 + 2 * k then 1 + (v - 4) / 2 else 1 + k + (v - 4 - 2 * k)

def fourRnkIdx (k v : ℕ) : ℕ :=
  if v < 4 then v else if v < 4 + 2 * k then (v - 4) % 2 else 0

lemma four_blockOf_val (k m : ℕ)
    (hsumL : (4 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 4 + 2 * k + m)
    (x : Fin (4 + 2 * k + m)) :
    (blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsumL x).val = fourBlkIdx k x.val := by
  have haux : ∀ (j mm off v : ℕ), off ≤ v → v < off + 2 * j + mm →
      blockOfAux (List.replicate j 2 ++ List.replicate mm 1) off v =
        if v < off + 2 * j then (v - off) / 2 else j + (v - (off + 2 * j)) := by
    intro j; induction j with
    | zero =>
        intro mm off v h1 h2
        simp only [List.replicate_zero, List.nil_append, mul_zero, add_zero] at h2 ⊢
        rw [if_neg (by omega), zero_add]
        induction mm generalizing off with
        | zero => omega
        | succ mm ih =>
            rw [List.replicate_succ]; simp only [blockOfAux]
            by_cases h : v < off + 1
            · rw [if_pos h]; omega
            · rw [if_neg h, ih (off + 1) (by omega) (by omega)]; omega
    | succ j ih =>
        intro mm off v h1 h2
        rw [List.replicate_succ, List.cons_append]; simp only [blockOfAux]
        by_cases h : v < off + 2
        · rw [if_pos h, if_pos (by omega)]; omega
        · rw [if_neg h, ih mm (off + 2) v (by omega) (by omega)]
          by_cases h2' : v < off + 2 * (j + 1)
          · rw [if_pos h2', if_pos (by omega)]; omega
          · rw [if_neg h2', if_neg (by omega)]; omega
  change blockOfAux (4 :: (List.replicate k 2 ++ List.replicate m 1)) 0 x.val = fourBlkIdx k x.val
  simp only [blockOfAux, zero_add, fourBlkIdx]
  by_cases h4 : x.val < 4
  · rw [if_pos h4, if_pos h4]
  · rw [if_neg h4, if_neg h4, haux k m 4 x.val (by omega) (by have := x.isLt; omega)]
    split_ifs <;> omega

lemma four_prodFactCompl (k m : ℕ)
    (B : Finset (Fin (4 :: (List.replicate k 2 ++ List.replicate m 1)).length)) :
    let L := 4 :: (List.replicate k 2 ++ List.replicate m 1)
    let hasFour : ℕ := if (⟨0, by simp [L]⟩ : Fin L.length) ∈ B then 0 else 1
    let numDbl : ℕ := (B.filter (fun b : Fin L.length => 1 ≤ b.val ∧ b.val ≤ k)).card
    prodFactCompl L B = 24 ^ hasFour * 2 ^ (k - numDbl) := by
  intro L hasFour numDbl
  unfold prodFactCompl
  let S_f : Finset (Fin L.length) := (Finset.univ \ B).filter (fun b => b.val = 0)
  let S_d : Finset (Fin L.length) := (Finset.univ \ B).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)
  let S_s : Finset (Fin L.length) := (Finset.univ \ B).filter (fun b => k < b.val)
  have hun : Finset.univ \ B = S_f ∪ S_d ∪ S_s := by
    ext b; simp only [S_f, S_d, S_s, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      by_cases h0 : b.val = 0
      · exact Or.inl (Or.inl ⟨hb, h0⟩)
      · by_cases hk : b.val ≤ k
        · exact Or.inl (Or.inr ⟨hb, by omega, hk⟩)
        · exact Or.inr ⟨hb, by omega⟩
    · rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | ⟨hb, _⟩) <;> exact hb
  have hd1 : Disjoint S_f S_d := Finset.disjoint_left.mpr fun b h1 h2 => by
    simp only [S_f, S_d, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (S_f ∪ S_d) S_s := Finset.disjoint_left.mpr fun b h1 h2 => by
    simp only [S_f, S_d, S_s, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  rw [hun, Finset.prod_union hd2, Finset.prod_union hd1]
  have hget : ∀ b : Fin L.length, L[b.val] = if b.val = 0 then 4 else if b.val ≤ k then 2 else 1 := by
    intro ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ u =>
        simp only [L, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hu : u < k
        · rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate, if_pos (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, if_neg (by omega)]
  have hPf : (∏ b ∈ S_f, (L[b.val]).factorial) = 24 ^ hasFour := by
    by_cases h0 : (⟨0, by simp [L]⟩ : Fin L.length) ∈ B
    · have hemp : S_f = ∅ := by
        ext b; simp only [S_f, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hnb, hv0⟩; exact hnb (by rw [show b = ⟨0, by simp [L]⟩ from Fin.ext hv0]; exact h0)
      rw [hemp, Finset.prod_empty]; dsimp only [hasFour]; rw [if_pos h0, pow_zero]
    · have hsing : S_f = {⟨0, by simp [L]⟩} := by
        ext b; simp only [S_f, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun h => h.2, fun h => ⟨fun hm => h0 (by rw [show (⟨0, by simp [L]⟩ : Fin L.length) = b from Fin.ext h.symm]; exact hm), h⟩⟩
      rw [hsing, Finset.prod_singleton]; dsimp only [hasFour]; rw [if_neg h0, pow_one]; rfl
  have hPd : (∏ b ∈ S_d, (L[b.val]).factorial) = 2 ^ (k - numDbl) := by
    have hval : ∀ b ∈ S_d, (L[b.val]).factorial = 2 := fun b hb => by
      have h := (Finset.mem_filter.mp hb).2; rw [hget b, if_neg (by omega), if_pos h.2]; rfl
    rw [Finset.prod_congr rfl hval, Finset.prod_const]; congr 1
    have htot : (Finset.univ.filter (fun b : Fin L.length => 1 ≤ b.val ∧ b.val ≤ k)).card = k := by
      have hLlen : L.length = 1 + k + m := by simp [L]; omega
      have hbij : (Finset.univ.filter (fun b : Fin L.length => 1 ≤ b.val ∧ b.val ≤ k)).card = (Finset.Icc 1 k).card :=
        Finset.card_bij (fun b _ => b.val)
          (fun b hb => Finset.mem_Icc.mpr (Finset.mem_filter.mp hb).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun v hv => ⟨⟨v, by have := Finset.mem_Icc.mp hv; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hv⟩, rfl⟩)
      rw [hbij, Nat.card_Icc]; omega
    have hsplit : Finset.univ.filter (fun b : Fin L.length => 1 ≤ b.val ∧ b.val ≤ k) =
        S_d ∪ B.filter (fun b => 1 ≤ b.val ∧ b.val ≤ k) := by
      ext b; simp only [S_d, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hdd : Disjoint S_d (B.filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)) :=
      Finset.disjoint_left.mpr fun b h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [hsplit, Finset.card_union_of_disjoint hdd] at htot
    change S_d.card + numDbl = k at htot; omega
  have hPs : (∏ b ∈ S_s, (L[b.val]).factorial) = 1 :=
    Finset.prod_eq_one fun b hb => by
      have h := (Finset.mem_filter.mp hb).2; rw [hget b, if_neg (by omega), if_neg (by omega)]; rfl
  rw [hPf, hPd, hPs, mul_one]

/-- Helper: `blockElem` inverse for `4 :: (replicate k 2 ++ replicate m 1)`. -/
lemma four_blockElem_eq (k m : ℕ)
    (hsumL : (4 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 4 + 2 * k + m)
    (x : Fin (4 + 2 * k + m)) :
    let L := 4 :: (List.replicate k 2 ++ List.replicate m 1)
    let b := blockOf L hsumL x
    let r := fourRnkIdx k x.val
    ∃ hr : r < L[b.val], blockElem L hsumL b r hr = x := by
  intro L b r
  have hb := four_blockOf_val k m hsumL x
  have hget : ∀ b' : Fin L.length, L[b'.val] = if b'.val = 0 then 4 else if b'.val ≤ k then 2 else 1 := by
    intro ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ u =>
        simp only [L, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hu : u < k
        · rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate, if_pos (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, if_neg (by omega)]
  have hr : r < L[b.val] := by
    dsimp only [r]; rw [hget b, hb]; unfold fourBlkIdx fourRnkIdx; split_ifs <;> omega
  refine ⟨hr, ?_⟩
  -- `blockElem L hsumL b r hr` is the `r`-th element of `refBlock L hsumL b`!
  -- Show `x` has exactly `r` elements of `refBlock L hsumL b` strictly below it!
  have hlt_cnt : ((refBlock L hsumL b).filter (fun y => y < x)).card = r := by
    have hmem : ∀ y : Fin (4 + 2 * k + m), (y ∈ refBlock L hsumL b ∧ y < x) ↔
        (if x.val < 4 then y.val < x.val
         else if x.val < 4 + 2 * k then 4 + 2 * ((x.val - 4) / 2) ≤ y.val ∧ y.val < x.val
         else False) := by
      intro y
      simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      rw [four_blockOf_val k m hsumL y, hb]; unfold fourBlkIdx
      have hlt_iff : y < x ↔ y.val < x.val := Iff.rfl
      rw [hlt_iff]
      have hx := x.isLt; have hy := y.isLt
      constructor
      · rintro ⟨hblk, hlt⟩; split_ifs at hblk ⊢ <;> omega
      · intro hcond; split_ifs at hcond ⊢ <;> omega
    have hbij : ((refBlock L hsumL b).filter (fun y => y < x)).card = (Finset.range r).card := by
      by_cases hx4 : x.val < 4
      · have hr_eq : r = x.val := by dsimp [r, fourRnkIdx]; rw [if_pos hx4]
        rw [hr_eq]
        refine Finset.card_bij (fun y _ => y.val)
          (fun y hy => Finset.mem_range.mpr (by have := (hmem y).mp (Finset.mem_filter.mp hy); rw [if_pos hx4] at this; exact this))
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ((hmem _).mpr (by rw [if_pos hx4]; exact Finset.mem_range.mp ht)), rfl⟩)
      · by_cases hxd : x.val < 4 + 2 * k
        · have hr_eq : r = (x.val - 4) % 2 := by dsimp [r, fourRnkIdx]; rw [if_neg hx4, if_pos hxd]
          rw [hr_eq]
          refine Finset.card_bij (fun y _ => y.val - (4 + 2 * ((x.val - 4) / 2)))
            (fun y hy => Finset.mem_range.mpr (by have := (hmem y).mp (Finset.mem_filter.mp hy); rw [if_neg hx4, if_pos hxd] at this; omega))
            (fun y₁ h1 y₂ h2 heq => Fin.ext (by
              have t1 := (hmem y₁).mp (Finset.mem_filter.mp h1); rw [if_neg hx4, if_pos hxd] at t1
              have t2 := (hmem y₂).mp (Finset.mem_filter.mp h2); rw [if_neg hx4, if_pos hxd] at t2; omega))
            (fun t ht => ⟨⟨4 + 2 * ((x.val - 4) / 2) + t, by have := Finset.mem_range.mp ht; omega⟩,
              Finset.mem_filter.mpr ((hmem _).mpr (by rw [if_neg hx4, if_pos hxd]; have := Finset.mem_range.mp ht; dsimp; omega)),
              by dsimp; omega⟩)
        · have hr_eq : r = 0 := by dsimp [r, fourRnkIdx]; rw [if_neg hx4, if_neg hxd]
          rw [hr_eq, Finset.range_zero, Finset.card_empty, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y hy hlt; have := (hmem y).mp ⟨hy, hlt⟩; rw [if_neg hx4, if_neg hxd] at this; exact this
    rw [hbij, Finset.card_range]
  -- Now identify `x` with `blockElem L hsumL b r hr` via `labeledWord_inv_eq_blockElem` at `id`!
  let idW : LabeledWord L hsumL := ⟨1, fun _ _ _ h => h⟩
  have hid := labeledWord_inv_eq_blockElem L hsumL idW x
  dsimp only at hid
  rcases hid with ⟨hr', hEq⟩
  have hcol : ∀ m : Fin (4 + 2 * k + m), (labeledWordEquivColoring L hsumL idW).1 m = blockOf L hsumL m := fun m => by
    rw [labeledWordEquivColoring_apply]; rfl
  have hfilt_eq : Finset.univ.filter (fun m : Fin (4 + 2 * k + m) =>
      m < x ∧ (labeledWordEquivColoring L hsumL idW).1 m = (labeledWordEquivColoring L hsumL idW).1 x) =
      (refBlock L hsumL b).filter (fun y => y < x) := by
    ext y; simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and, hcol]; tauto
  have hcard_eq : (Finset.univ.filter (fun m : Fin (4 + 2 * k + m) =>
      m < x ∧ (labeledWordEquivColoring L hsumL idW).1 m = (labeledWordEquivColoring L hsumL idW).1 x)).card = r := by
    rw [hfilt_eq, hlt_cnt]
  change x = _ at hEq
  have hb_col : (labeledWordEquivColoring L hsumL idW).1 x = b := hcol x
  have hcast : ∀ (b' : Fin L.length) (hb' : b' = b) (s : ℕ) (hs : s < L[b'.val]) (hEqs : s = r),
      blockElem L hsumL b' s hs = blockElem L hsumL b r hr := by
    intro b' hb' s hs hEqs; subst hb'; subst hEqs; rfl
  rw [← hcast _ hb_col _ hr' hcard_eq, ← hEq]

/-- Normalized column coefficient `(cX, cY)` in `(X_alt, Y_alt)` for `A : AltIdx (4 + 2k + m) 2`. -/
private noncomputable def fourAltCoeff (k m : ℕ) (A : AltIdx (4 + 2 * k + m) 2) : ℝ × ℝ :=
  let n := 4 + 2 * k + m
  let b1 := fourBlkIdx k (A.1.orderEmbOfFin A.2 0).val
  let b2 := fourBlkIdx k (A.1.orderEmbOfFin A.2 1).val
  let r1 := fourRnkIdx k (A.1.orderEmbOfFin A.2 0).val
  let r2 := fourRnkIdx k (A.1.orderEmbOfFin A.2 1).val
  if b1 = 0 ∧ b2 = 0 then
    if r1 = 0 ∧ r2 = 1 then (((n : ℝ) - 2) / 2, 0)
    else if r1 = 0 ∧ r2 = 2 then (-1, 0)
    else if r1 = 1 ∧ r2 = 3 then (1, 0)
    else if r1 = 2 ∧ r2 = 3 then ((2 - (n : ℝ)) / 2, 0)
    else (0, 0)
  else if b1 = 0 ∧ 1 ≤ b2 ∧ b2 ≤ k then
    if r2 = 0 then
      if r1 = 0 then (0, -1)
      else if r1 = 1 then (-1, 3)
      else if r1 = 2 then (2, -3)
      else (-1, 1)
    else
      if r1 = 0 then (-1, 1)
      else if r1 = 1 then (2, -3)
      else if r1 = 2 then (-1, 3)
      else (0, -1)
  else if b1 = 0 ∧ k < b2 then
    if r1 = 0 ∨ r1 = 3 then (-(1 / 2), 0) else (1 / 2, 0)
  else (0, 0)

/-- Sum of outer products of `fourAltCoeff k m A` over all `A : AltIdx n 2` equals `W_fourAlt_mat k n`! -/
private lemma four_alt_coeff_sums (k m : ℕ) :
    let n := 4 + 2 * k + m
    (∑ A : AltIdx n 2, (fourAltCoeff k m A).1 * (fourAltCoeff k m A).1) = (W_fourAlt_mat k n 0 0 : ℝ) ∧
    (∑ A : AltIdx n 2, (fourAltCoeff k m A).1 * (fourAltCoeff k m A).2) = (W_fourAlt_mat k n 0 1 : ℝ) ∧
    (∑ A : AltIdx n 2, (fourAltCoeff k m A).2 * (fourAltCoeff k m A).2) = (W_fourAlt_mat k n 1 1 : ℝ) := by
  intro n
  have ha0 : ∀ p : PairIdx n, ((pairIdxEquivAltIdx2 n p).1.orderEmbOfFin (pairIdxEquivAltIdx2 n p).2 0) = p.1.1 :=
    fun p => congrArg (fun q : PairIdx n => q.1.1) ((pairIdxEquivAltIdx2 n).left_inv p)
  have ha1 : ∀ p : PairIdx n, ((pairIdxEquivAltIdx2 n p).1.orderEmbOfFin (pairIdxEquivAltIdx2 n p).2 1) = p.1.2 :=
    fun p => congrArg (fun q : PairIdx n => q.1.2) ((pairIdxEquivAltIdx2 n).left_inv p)
  let cPair (p : PairIdx n) : ℝ × ℝ := fourAltCoeff k m (pairIdxEquivAltIdx2 n p)
  have hsum_eq : ∀ f : ℝ × ℝ → ℝ, (∑ A : AltIdx n 2, f (fourAltCoeff k m A)) = ∑ p : PairIdx n, f (cPair p) := fun f =>
    (Fintype.sum_equiv (pairIdxEquivAltIdx2 n) (fun p => f (cPair p)) (fun A => f (fourAltCoeff k m A)) (fun _ => rfl)).symm
  let P_44 := Finset.univ.filter (fun p : PairIdx n => p.1.1.val < 4 ∧ p.1.2.val < 4)
  let P_4d := Finset.univ.filter (fun p : PairIdx n => p.1.1.val < 4 ∧ 4 ≤ p.1.2.val ∧ p.1.2.val < 4 + 2 * k)
  let P_4s := Finset.univ.filter (fun p : PairIdx n => p.1.1.val < 4 ∧ 4 + 2 * k ≤ p.1.2.val)
  let P_rest := Finset.univ.filter (fun p : PairIdx n => 4 ≤ p.1.1.val)
  have hsum_class : ∀ g : ℝ × ℝ → ℝ, g (0, 0) = 0 →
      (∑ p : PairIdx n, g (cPair p)) =
        (g (((n : ℝ) - 2) / 2, 0) + g (-1, 0) + g (1, 0) + g ((2 - (n : ℝ)) / 2, 0)) +
        (k : ℝ) * (2 * (g (0, -1) + g (-1, 3) + g (2, -3) + g (-1, 1))) +
        (m : ℝ) * (2 * g (-(1 / 2), 0) + 2 * g (1 / 2, 0)) := by
    intro g hg0
    have hun : (Finset.univ : Finset (PairIdx n)) = P_44 ∪ P_4d ∪ P_4s ∪ P_rest := by
      ext p; simp only [P_44, P_4d, P_4s, P_rest, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; omega
    have hd1 : Disjoint P_44 P_4d := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [P_44, P_4d, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (P_44 ∪ P_4d) P_4s := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [P_44, P_4d, P_4s, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd3 : Disjoint (P_44 ∪ P_4d ∪ P_4s) P_rest := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [P_44, P_4d, P_4s, P_rest, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [hun, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    -- 1. P_44 (6 pairs in Fin 4)
    have h1 : (∑ p ∈ P_44, g (cPair p)) =
        g (((n : ℝ) - 2) / 2, 0) + g (-1, 0) + g (1, 0) + g ((2 - (n : ℝ)) / 2, 0) := by
      have hbij : (∑ p ∈ P_44, g (cPair p)) =
          ∑ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun q => q.1 < q.2),
            if hq : q.1 < q.2 then g (cPair ⟨(⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), hq⟩) else 0 := by
        refine Finset.sum_bij (fun p hp =>
            (⟨p.1.1.val, (Finset.mem_filter.mp hp).2.1⟩, ⟨p.1.2.val, (Finset.mem_filter.mp hp).2.2⟩))
          ?_ ?_ ?_ ?_
        · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
        · intro p₁ _ p₂ _ h
          exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun x : Fin 4 × Fin 4 => x.1.val) h))
            (Fin.ext (congrArg (fun x : Fin 4 × Fin 4 => x.2.val) h)))
        · intro ⟨i, j⟩ hij
          have hlt : i < j := (Finset.mem_filter.mp hij).2
          exact ⟨⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), hlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, j.isLt⟩, rfl⟩
        · intro p _; dsimp only; rw [dif_pos (show (⟨p.1.1.val, _⟩ : Fin 4) < ⟨p.1.2.val, _⟩ from p.2)]
      rw [hbij]
      have hset6 : (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun q => q.1 < q.2) =
          {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hset6, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      rw [dif_pos (by decide), dif_pos (by decide), dif_pos (by decide),
          dif_pos (by decide), dif_pos (by decide), dif_pos (by decide)]
      have hev : ∀ (i j : Fin 4) (hij : i < j),
          cPair ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), hij⟩ =
          if i.val = 0 ∧ j.val = 1 then (((n : ℝ) - 2) / 2, 0)
          else if i.val = 0 ∧ j.val = 2 then (-1, 0)
          else if i.val = 1 ∧ j.val = 3 then (1, 0)
          else if i.val = 2 ∧ j.val = 3 then ((2 - (n : ℝ)) / 2, 0)
          else (0, 0) := fun i j hij => by
        dsimp only [cPair, fourAltCoeff]; rw [ha0, ha1]
        have hi := i.isLt; have hj := j.isLt
        simp only [fourBlkIdx, fourRnkIdx, hi, hj, ↓reduceIte, and_self]; rfl
      rw [hev 0 1 (by decide), hev 0 2 (by decide), hev 0 3 (by decide),
          hev 1 2 (by decide), hev 1 3 (by decide), hev 2 3 (by decide)]
      simp [hg0]; ring
    -- 2. P_4d (`4 * 2 * k` pairs)
    have h2 : (∑ p ∈ P_4d, g (cPair p)) =
        (k : ℝ) * (2 * (g (0, -1) + g (-1, 3) + g (2, -3) + g (-1, 1))) := by
      have hbij : (∑ p ∈ P_4d, g (cPair p)) =
          ∑ d : Fin k, ∑ r2 : Fin 2, ∑ r1 : Fin 4,
            g (cPair ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * d.val + r2.val, by omega⟩),
              by change r1.val < 4 + 2 * d.val + r2.val; omega⟩) := by
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun p hp =>
            ((⟨(p.1.2.val - 4) / 2, by have := (Finset.mem_filter.mp hp).2; omega⟩,
              ⟨(p.1.2.val - 4) % 2, Nat.mod_lt _ (by omega)⟩),
             ⟨p.1.1.val, (Finset.mem_filter.mp hp).2.1⟩)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ h1 p₂ h2 heq
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          have c1 := congrArg (fun x => x.1.1.val) heq
          have c2 := congrArg (fun x => x.1.2.val) heq
          have c3 := congrArg (fun x => x.2.val) heq
          dsimp only at c1 c2 c3
          exact Subtype.ext (Prod.ext (Fin.ext c3) (Fin.ext (by omega)))
        · intro ⟨⟨d, r2⟩, r1⟩ _
          refine ⟨⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * d.val + r2.val, by omega⟩),
            by change r1.val < 4 + 2 * d.val + r2.val; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r1.isLt, by dsimp; omega, by dsimp; omega⟩,
            Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))) (Fin.ext rfl)⟩
        · intro p hp
          have e := (Finset.mem_filter.mp hp).2
          congr 2; exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
      rw [hbij]
      have hinner : ∀ d : Fin k,
          (∑ r2 : Fin 2, ∑ r1 : Fin 4,
            g (cPair ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * d.val + r2.val, by omega⟩),
              by change r1.val < 4 + 2 * d.val + r2.val; omega⟩)) =
          2 * (g (0, -1) + g (-1, 3) + g (2, -3) + g (-1, 1)) := by
        intro d
        have hd := d.isLt
        have hev : ∀ (r2 : Fin 2) (r1 : Fin 4),
            cPair ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * d.val + r2.val, by omega⟩),
              by change r1.val < 4 + 2 * d.val + r2.val; omega⟩ =
            if r2.val = 0 then
              if r1.val = 0 then (0, -1) else if r1.val = 1 then (-1, 3) else if r1.val = 2 then (2, -3) else (-1, 1)
            else
              if r1.val = 0 then (-1, 1) else if r1.val = 1 then (2, -3) else if r1.val = 2 then (-1, 3) else (0, -1) := by
          intro r2 r1; dsimp only [cPair, fourAltCoeff]; rw [ha0, ha1]
          have hb1 : fourBlkIdx k r1.val = 0 := by unfold fourBlkIdx; rw [if_pos r1.isLt]
          have hb2 : fourBlkIdx k (4 + 2 * d.val + r2.val) = 1 + d.val := by
            unfold fourBlkIdx; rw [if_neg (by omega), if_pos (by omega)]; omega
          have hr1 : fourRnkIdx k r1.val = r1.val := by unfold fourRnkIdx; rw [if_pos r1.isLt]
          have hr2 : fourRnkIdx k (4 + 2 * d.val + r2.val) = r2.val := by
            unfold fourRnkIdx; rw [if_neg (by omega), if_pos (by omega)]; omega
          dsimp only; rw [hb1, hb2, hr1, hr2, if_neg (by omega), if_pos (by omega)]
        simp_rw [hev, Fin.sum_univ_two, Fin.sum_univ_four]; simp; ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- 3. P_4s (`4 * m` pairs)
    have h3 : (∑ p ∈ P_4s, g (cPair p)) = (m : ℝ) * (2 * g (-(1 / 2), 0) + 2 * g (1 / 2, 0)) := by
      have hbij : (∑ p ∈ P_4s, g (cPair p)) =
          ∑ s : Fin m, ∑ r1 : Fin 4,
            g (cPair ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * k + s.val, by omega⟩),
              by change r1.val < 4 + 2 * k + s.val; omega⟩) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p hp =>
            (⟨p.1.2.val - (4 + 2 * k), by have := (Finset.mem_filter.mp hp).2; omega⟩,
             ⟨p.1.1.val, (Finset.mem_filter.mp hp).2.1⟩)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ h1 p₂ h2 heq
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          have c1 := congrArg (fun x => x.1.val) heq; have c2 := congrArg (fun x => x.2.val) heq
          dsimp only at c1 c2
          exact Subtype.ext (Prod.ext (Fin.ext c2) (Fin.ext (by omega)))
        · intro ⟨s, r1⟩ _
          exact ⟨⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * k + s.val, by omega⟩),
            by change r1.val < 4 + 2 * k + s.val; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r1.isLt, by dsimp; omega⟩,
            Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)⟩
        · intro p hp; have e := (Finset.mem_filter.mp hp).2
          congr 2; exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
      rw [hbij]
      have hinner : ∀ s : Fin m,
          (∑ r1 : Fin 4, g (cPair ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * k + s.val, by omega⟩),
            by change r1.val < 4 + 2 * k + s.val; omega⟩)) =
          2 * g (-(1 / 2), 0) + 2 * g (1 / 2, 0) := by
        intro s
        have hev : ∀ r1 : Fin 4,
            cPair ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * k + s.val, by omega⟩),
              by change r1.val < 4 + 2 * k + s.val; omega⟩ =
            if r1.val = 0 ∨ r1.val = 3 then (-(1 / 2), 0) else (1 / 2, 0) := by
          intro r1; dsimp only [cPair, fourAltCoeff]; rw [ha0, ha1]
          have hb1 : fourBlkIdx k r1.val = 0 := by unfold fourBlkIdx; rw [if_pos r1.isLt]
          have hb2 : fourBlkIdx k (4 + 2 * k + s.val) = 1 + k + s.val := by
            unfold fourBlkIdx; rw [if_neg (by omega), if_neg (by omega)]; omega
          have hr1 : fourRnkIdx k r1.val = r1.val := by unfold fourRnkIdx; rw [if_pos r1.isLt]
          dsimp only; rw [hb1, hb2, hr1, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp_rw [hev, Fin.sum_univ_four]; simp; ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- 4. P_rest (all 0)
    have h4 : (∑ p ∈ P_rest, g (cPair p)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 : 4 ≤ p.1.1.val := (Finset.mem_filter.mp hp).2
      have hb1 : fourBlkIdx k p.1.1.val ≠ 0 := by unfold fourBlkIdx; split_ifs <;> omega
      have hc0 : cPair p = (0, 0) := by
        dsimp only [cPair, fourAltCoeff]; rw [ha0, ha1]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hc0, hg0]
    rw [h1, h2, h3, h4, add_zero]
  have hn_cast : (n : ℝ) = 4 + 2 * (k : ℝ) + (m : ℝ) := by dsimp only [n]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_eq (fun x => x.1 * x.1), hsum_class (fun x => x.1 * x.1) (by norm_num)]
    simp only [W_fourAlt_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    push_cast; rw [hn_cast]; ring
  · rw [hsum_eq (fun x => x.1 * x.2), hsum_class (fun x => x.1 * x.2) (by norm_num)]
    simp only [W_fourAlt_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  · rw [hsum_eq (fun x => x.2 * x.2), hsum_class (fun x => x.2 * x.2) (by norm_num)]
    simp only [W_fourAlt_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one]
    push_cast; ring

private lemma four_alt_hcurl_proj {n : ℕ} (hn : 2 ≤ n) (S_sc : ℝ) (f : AltVec n 2) (cX cY : ℝ)
    (hcurl : ∀ (i j l : Fin n) (hij : i < j) (hjl : j < l),
      let g : AltVec n 2 := f - (cX * ((n : ℝ) - 5)) • A_alt_raw n - cY • B_alt_raw n
      g ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ +
      g ⟨{j, l}, Finset.card_pair (ne_of_lt hjl)⟩ =
      g ⟨{i, l}, Finset.card_pair (ne_of_lt (lt_trans hij hjl))⟩) :
    projAlt n 1 (S_sc • f) = S_sc • (cX • X_alt n + cY • Y_alt n) := by
  have h0 := projAlt_eq_zero_of_curl_zero hn
    (f - (cX * ((n : ℝ) - 5)) • A_alt_raw n - cY • B_alt_raw n) hcurl
  simp only [map_sub, map_smul] at h0
  have h1 : projAlt n 1 f = cX • X_alt n + cY • Y_alt n := by
    unfold X_alt Y_alt
    funext S
    have hS := congrFun h0 S
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hS ⊢
    linarith
  rw [map_smul, h1]

private def P42_poly (q1 q2 x y z : ℕ) : ℝ :=
  ((∑ p1 ∈ Finset.range (4 - q1), ∑ q' ∈ Finset.range (q2 + 1),
    (x.choose (q1 + q') * (q1 + q').choose q1) *
    (y.choose (p1 + (q2 - q')) * (p1 + (q2 - q')).choose p1) *
    (z.choose ((3 - q1 - p1) + (1 - q2)) * ((3 - q1 - p1) + (1 - q2)).choose (3 - q1 - p1)) : ℕ) : ℝ) -
  ((∑ p1 ∈ Finset.range (2 - q2), ∑ q' ∈ Finset.range (q1 + 1),
    (x.choose (q2 + q') * (q2 + q').choose q2) *
    (y.choose (p1 + (q1 - q')) * (p1 + (q1 - q')).choose p1) *
    (z.choose ((1 - q2 - p1) + (3 - q1)) * ((1 - q2 - p1) + (3 - q1)).choose (1 - q2 - p1)) : ℕ) : ℝ)

private def P41_poly (q1 x y z : ℕ) : ℝ :=
  ((∑ p1 ∈ Finset.range (4 - q1), x.choose q1 * y.choose p1 * z.choose (3 - q1 - p1) : ℕ) : ℝ) -
  ((∑ q' ∈ Finset.range (q1 + 1), x.choose q' * y.choose (q1 - q') * z.choose (3 - q1) : ℕ) : ℝ)

private lemma four_alt_curl_44 {n : ℕ} (hn : 2 ≤ n) (S_sc : ℝ) (r₁ r₂ : ℕ)
    (hr12 : r₁ < r₂) (hr2lt : r₂ < 4) :
    let c : ℝ × ℝ :=
      if r₁ = 0 ∧ r₂ = 1 then (((n : ℝ) - 2) / 2, 0)
      else if r₁ = 0 ∧ r₂ = 2 then (-1, 0)
      else if r₁ = 1 ∧ r₂ = 3 then (1, 0)
      else if r₁ = 2 ∧ r₂ = 3 then ((2 - (n : ℝ)) / 2, 0)
      else (0, 0)
    projAlt n 1 (S_sc • (((((n : ℝ) - 4) * ((n : ℝ) - 5)) / 4) •
        (gM3 n r₁ (r₂ - r₁ - 1) (3 - r₂) - gM3 n (3 - r₂) (r₂ - r₁ - 1) r₁))) =
      S_sc • (c.1 • X_alt n + c.2 • Y_alt n) := by
  intro c
  have h6 : (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 0 ∧ r₂ = 2) ∨ (r₁ = 0 ∧ r₂ = 3) ∨
      (r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 1 ∧ r₂ = 3) ∨ (r₁ = 2 ∧ r₂ = 3) := by omega
  rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    dsimp only [c]
    (try simp only [Nat.reduceEqDiff])
    (try simp only [true_and])
    (try simp only [false_and])
    (try simp only [↓reduceIte])
    apply four_alt_hcurl_proj hn
    intro i j l hij hjl
    have hil : i < l := lt_trans hij hjl
    rcases gapVec_pair hij with ⟨ij0, ij1, ij2⟩
    rcases gapVec_pair hjl with ⟨jl0, jl1, jl2⟩
    rcases gapVec_pair hil with ⟨il0, il1, il2⟩
    dsimp only [A_alt_raw, B_alt_raw]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gM3_apply,
      ij0, ij1, ij2, jl0, jl1, jl2, il0, il1, il2]
    try norm_num
  all_goals
    (try simp only [nat_choose_two_real])
    have hni : i.val < j.val := hij; have hnj : j.val < l.val := hjl; have hnl : l.val < n := l.isLt
    have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs2 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs4 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs5 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hs1, hs2, hs3, hs4, hs5]; ring

private lemma four_alt_curl_4d_0 {n : ℕ} (hn : 2 ≤ n) (S_sc : ℝ) (r₁ : ℕ) (hr1 : r₁ < 4) :
    let raw : AltVec n 2 := fun S =>
      (1 / 2 : ℝ) * (P42_poly r₁ 0 (gapVec S 0) (gapVec S 1) (gapVec S 2) -
        P42_poly r₁ 0 (gapVec S 2) (gapVec S 1) (gapVec S 0))
    let c : ℝ × ℝ :=
      if r₁ = 0 then (0, -1) else if r₁ = 1 then (-1, 3) else if r₁ = 2 then (2, -3) else (-1, 1)
    projAlt n 1 (S_sc • raw) = S_sc • (c.1 • X_alt n + c.2 • Y_alt n) := by
  intro raw c
  rcases (by omega : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3) with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [c]
    (try simp only [↓reduceIte, Nat.reduceEqDiff])
    apply four_alt_hcurl_proj hn
    intro i j l hij hjl
    have hil : i < l := lt_trans hij hjl
    rcases gapVec_pair hij with ⟨ij0, ij1, ij2⟩
    rcases gapVec_pair hjl with ⟨jl0, jl1, jl2⟩
    rcases gapVec_pair hil with ⟨il0, il1, il2⟩
    dsimp only [raw, P42_poly, A_alt_raw, B_alt_raw]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gM3_apply,
      ij0, ij1, ij2, jl0, jl1, jl2, il0, il1, il2,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_add, Nat.cast_mul]
    try norm_num
    (try simp only [nat_choose_two_real])
    (try simp only [nat_choose_three_real])
    (try simp only [nat_choose_four_real])
    have hni : i.val < j.val := hij; have hnj : j.val < l.val := hjl; have hnl : l.val < n := l.isLt
    have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs2 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs4 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs5 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hs1, hs2, hs3, hs4, hs5]; ring

private lemma four_alt_curl_4d_1 {n : ℕ} (hn : 2 ≤ n) (S_sc : ℝ) (r₁ : ℕ) (hr1 : r₁ < 4) :
    let raw : AltVec n 2 := fun S =>
      (1 / 2 : ℝ) * (P42_poly r₁ 1 (gapVec S 0) (gapVec S 1) (gapVec S 2) -
        P42_poly r₁ 1 (gapVec S 2) (gapVec S 1) (gapVec S 0))
    let c : ℝ × ℝ :=
      if r₁ = 0 then (-1, 1) else if r₁ = 1 then (2, -3) else if r₁ = 2 then (-1, 3) else (0, -1)
    projAlt n 1 (S_sc • raw) = S_sc • (c.1 • X_alt n + c.2 • Y_alt n) := by
  intro raw c
  rcases (by omega : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3) with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [c]
    (try simp only [↓reduceIte, Nat.reduceEqDiff])
    apply four_alt_hcurl_proj hn
    intro i j l hij hjl
    have hil : i < l := lt_trans hij hjl
    rcases gapVec_pair hij with ⟨ij0, ij1, ij2⟩
    rcases gapVec_pair hjl with ⟨jl0, jl1, jl2⟩
    rcases gapVec_pair hil with ⟨il0, il1, il2⟩
    dsimp only [raw, P42_poly, A_alt_raw, B_alt_raw]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gM3_apply,
      ij0, ij1, ij2, jl0, jl1, jl2, il0, il1, il2,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_add, Nat.cast_mul]
    try norm_num
    (try simp only [nat_choose_two_real])
    (try simp only [nat_choose_three_real])
    (try simp only [nat_choose_four_real])
    have hni : i.val < j.val := hij; have hnj : j.val < l.val := hjl; have hnl : l.val < n := l.isLt
    have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs2 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs4 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs5 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hs1, hs2, hs3, hs4, hs5]; ring

private lemma four_alt_curl_4s {n : ℕ} (hn : 2 ≤ n) (S_sc : ℝ) (r₁ : ℕ) (hr1 : r₁ < 4) :
    let raw : AltVec n 2 := fun S =>
      (((n : ℝ) - 5) / 4) * (P41_poly r₁ (gapVec S 0) (gapVec S 1) (gapVec S 2) -
        P41_poly r₁ (gapVec S 2) (gapVec S 1) (gapVec S 0))
    let c : ℝ × ℝ := if r₁ = 0 ∨ r₁ = 3 then (-(1 / 2), 0) else (1 / 2, 0)
    projAlt n 1 (S_sc • raw) = S_sc • (c.1 • X_alt n + c.2 • Y_alt n) := by
  intro raw c
  rcases (by omega : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3) with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [c]
    (try simp only [Nat.reduceEqDiff])
    (try simp only [true_or])
    (try simp only [or_true])
    (try simp only [false_or])
    (try simp only [↓reduceIte])
    apply four_alt_hcurl_proj hn
    intro i j l hij hjl
    have hil : i < l := lt_trans hij hjl
    rcases gapVec_pair hij with ⟨ij0, ij1, ij2⟩
    rcases gapVec_pair hjl with ⟨jl0, jl1, jl2⟩
    rcases gapVec_pair hil with ⟨il0, il1, il2⟩
    dsimp only [raw, P41_poly, A_alt_raw, B_alt_raw]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gM3_apply,
      ij0, ij1, ij2, jl0, jl1, jl2, il0, il1, il2,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_add, Nat.cast_mul]
    try norm_num
    (try simp only [nat_choose_two_real])
    (try simp only [nat_choose_three_real])
    have hni : i.val < j.val := hij; have hnj : j.val < l.val := hjl; have hnl : l.val < n := l.isLt
    have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs2 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs4 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs5 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hs1, hs2, hs3, hs4, hs5]; ring

private def Psmall_alt_diff (L1 r1 L2 r2 x y z : ℕ) : ℝ :=
  ((∑ p1 ∈ Finset.range (L1 - r1), ∑ q' ∈ Finset.range (r2 + 1),
      (x.choose (r1 + q') * (r1 + q').choose r1) *
      (y.choose (p1 + (r2 - q')) * (p1 + (r2 - q')).choose p1) *
      (z.choose ((L1 - 1 - r1 - p1) + (L2 - 1 - r2)) *
        ((L1 - 1 - r1 - p1) + (L2 - 1 - r2)).choose (L1 - 1 - r1 - p1)) : ℕ) : ℝ) -
  ((∑ p1 ∈ Finset.range (L2 - r2), ∑ q' ∈ Finset.range (r1 + 1),
      (x.choose (r2 + q') * (r2 + q').choose r2) *
      (y.choose (p1 + (r1 - q')) * (p1 + (r1 - q')).choose p1) *
      (z.choose ((L2 - 1 - r2 - p1) + (L1 - 1 - r1)) *
        ((L2 - 1 - r2 - p1) + (L1 - 1 - r1)).choose (L2 - 1 - r2 - p1)) : ℕ) : ℝ)

private lemma four_alt_small_diff_symm (L1 L2 r1 r2 x y z : ℕ)
    (hL1 : L1 = 2 ∨ L1 = 1) (hL2 : L2 = 2 ∨ L2 = 1) (hr1 : r1 < L1) (hr2 : r2 < L2) :
    Psmall_alt_diff L1 r1 L2 r2 x y z = Psmall_alt_diff L1 r1 L2 r2 z y x := by
  unfold Psmall_alt_diff
  rcases hL1 with rfl | rfl <;> rcases hL2 with rfl | rfl
  all_goals
    rcases (by omega : r1 = 0 ∨ r1 = 1) with rfl | rfl <;> rcases (by omega : r2 = 0 ∨ r2 = 1) with rfl | rfl
    all_goals try omega
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.cast_add, Nat.cast_mul]
      try norm_num
    all_goals ring

private lemma four_alt_col_rest_same {k m : ℕ}
    (hsum0 : (4 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 4 + 2 * k + m)
    (A : AltIdx (4 + 2 * k + m) 2)
    (hb1_pos : 1 ≤ fourBlkIdx k (A.1.orderEmbOfFin A.2 0).val)
    (hbEq : blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 (A.1.orderEmbOfFin A.2 0) =
      blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 (A.1.orderEmbOfFin A.2 1)) :
    let n := 4 + 2 * k + m
    let L0 := 4 :: (List.replicate k 2 ++ List.replicate m 1)
    revEvenAlt2 n (evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A)) = 0 := by
  intro n L0
  set a₁ := A.1.orderEmbOfFin A.2 0
  set a₂ := A.1.orderEmbOfFin A.2 1
  have ha12 : a₁ < a₂ := (A.1.orderEmbOfFin A.2).strictMono (by decide)
  have hA_eq : A = ⟨{a₁, a₂}, Finset.card_pair (ne_of_lt ha12)⟩ := by
    apply Subtype.ext; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; have hr : x ∈ Set.range (A.1.orderEmbOfFin A.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hr with ⟨idx, rfl⟩; fin_cases idx <;> simp [a₁, a₂]
    · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem A.1 A.2 _
  set b₁ := blockOf L0 hsum0 a₁
  set b₂ := blockOf L0 hsum0 a₂
  set r₁ := fourRnkIdx k a₁.val
  set r₂ := fourRnkIdx k a₂.val
  rcases four_blockElem_eq k m hsum0 a₁ with ⟨hr₁, he₁⟩
  rcases four_blockElem_eq k m hsum0 a₂ with ⟨hr₂, he₂⟩
  have hb1_val : b₁.val = fourBlkIdx k a₁.val := four_blockOf_val k m hsum0 a₁
  have hb2_val : b₂.val = fourBlkIdx k a₂.val := four_blockOf_val k m hsum0 a₂
  have hb1_p : 1 ≤ b₁.val := by rw [hb1_val]; exact hb1_pos
  have hLget : ∀ b : Fin L0.length, L0[b.val] = if b.val = 0 then 4 else if b.val ≤ k then 2 else 1 := by
    intro ⟨v, hv⟩; cases v with
    | zero => rfl
    | succ u =>
        simp only [L0, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hu : u < k
        · rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate, if_pos (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, if_neg (by omega)]
  have hK_pair : ∀ (i j : Fin n) (hij : i < j),
      evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A) ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ =
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } : ℝ) -
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = j ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = i } : ℝ) := fun i j hij => by
    conv_lhs => rw [hA_eq]
    rw [evalRep_rhoAlt2_K_stdBasis L0 hsum0 ha12 hij, he₁, he₂]
  have hL1_le2 : L0[b₁.val] = 2 ∨ L0[b₁.val] = 1 := by rw [hLget, if_neg (by omega)]; split_ifs <;> tauto
  have hL1 : L0[b₁.val] = 2 := by
    rcases hL1_le2 with h | h
    · exact h
    · exfalso; have hlt : a₁.val < a₂.val := ha12
      have : b₁.val = b₂.val := congrArg Fin.val hbEq
      rw [hLget, if_neg (by omega)] at h; split_ifs at h with hle
      · omega
      · rw [hb1_val] at hle; rw [hb1_val, hb2_val] at this; unfold fourBlkIdx at hle this; split_ifs at hle this <;> omega
  have hL1_2 : L0[b₂.val] = 2 := by
    rw [hLget, ← congrArg Fin.val hbEq]; rw [hLget] at hL1; exact hL1
  have hr12 : r₁ < r₂ := by
    have hr1_2 : r₁ < 2 := by have := hr₁; rw [hL1] at this; exact this
    have hr2_2 : r₂ < 2 := by have := hr₂; rw [hL1_2] at this; exact this
    have h1 : 4 ≤ a₁.val ∧ a₁.val < 4 + 2 * k := by
      rw [hLget, if_neg (by omega)] at hL1; split_ifs at hL1 with hle
      · rw [hb1_val] at hb1_p hle; unfold fourBlkIdx at hb1_p hle; split_ifs at hb1_p hle <;> omega
      · omega
    have h2 : 4 ≤ a₂.val ∧ a₂.val < 4 + 2 * k := by
      have := congrArg Fin.val hbEq; rw [hb1_val, hb2_val] at this; unfold fourBlkIdx at this; split_ifs at this <;> omega
    have hlt : a₁.val < a₂.val := ha12
    have hdiv : (a₁.val - 4) / 2 = (a₂.val - 4) / 2 := by
      have := congrArg Fin.val hbEq; rw [hb1_val, hb2_val] at this; unfold fourBlkIdx at this; split_ifs at this <;> omega
    dsimp only [r₁, r₂, fourRnkIdx]; rw [if_neg (by omega), if_pos h1.2, if_neg (by omega), if_pos h2.2]; omega
  funext S
  let i := S.1.orderEmbOfFin S.2 0; let j := S.1.orderEmbOfFin S.2 1
  have hij : i < j := (S.1.orderEmbOfFin S.2).strictMono (by decide)
  have hSeq : S = ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ := by
    apply Subtype.ext; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; have hr : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hr with ⟨idx, rfl⟩; fin_cases idx <;> simp [i, j]
    · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S.1 S.2 _
  rw [hSeq, revEvenAlt2_apply_pair _ hij, hK_pair i j hij,
      hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij), Pi.zero_apply]
  have hzero_rev : ∀ p q : Fin n, p < q →
      Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p } = 0 := fun p q hpq => by
    rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨u, hu1, hu2⟩ => ?_⟩
    dsimp only [b₁, b₂, r₁, r₂] at hu1 hu2
    rw [he₁] at hu1; rw [he₂] at hu2; have hlt := u.2 a₁ a₂ hbEq ha12; rw [hu1, hu2] at hlt; exact lt_asymm hpq hlt
  rw [hzero_rev i j hij, hzero_rev (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
  have hEq_f : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
      u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } =
      Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = revPerm n j ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = revPerm n i } := by
    have hcast : ∀ (b' : Fin L0.length) (hb' : b' = b₁) (h : r₂ < L0[b'.val]),
        blockElem L0 hsum0 b' r₂ h = blockElem L0 hsum0 b₁ r₂ (hb' ▸ h) := by intro b' hb' h; subst hb'; rfl
    have h1 := card_labeledWord_pair_same_block L0 hsum0 b₁ hr₁ (hbEq ▸ hr₂) hr12 hij
    have h2 := card_labeledWord_pair_same_block L0 hsum0 b₁ hr₁ (hbEq ▸ hr₂) hr12 ((revPerm_lt_iff j i).mpr hij)
    have hr10 : r₁ = 0 := by have t1 := hr₁; have t2 := hr₂; rw [hL1] at t1; rw [hL1_2] at t2; omega
    have hr21 : r₂ = 1 := by have t1 := hr₁; have t2 := hr₂; rw [hL1] at t1; rw [hL1_2] at t2; omega
    have hrhs1 : i.val.choose (fourRnkIdx k a₁.val) * (j.val - i.val - 1).choose (r₂ - fourRnkIdx k a₁.val - 1) *
        (n - 1 - j.val).choose (L0[b₁.val] - 1 - r₂) = 1 := by
      rw [hL1, show fourRnkIdx k a₁.val = 0 from hr10, hr21]; simp
    have hrhs2 : (revPerm n j).val.choose (fourRnkIdx k a₁.val) *
        ((revPerm n i).val - (revPerm n j).val - 1).choose (r₂ - fourRnkIdx k a₁.val - 1) *
        (n - 1 - (revPerm n i).val).choose (L0[b₁.val] - 1 - r₂) = 1 := by
      rw [hL1, show fourRnkIdx k a₁.val = 0 from hr10, hr21]; simp
    rw [hrhs1, one_mul] at h1
    rw [hrhs2, one_mul] at h2
    have hpos : 0 < prodFactCompl L0 {b₁} := prodFactCompl_pos L0 {b₁}
    have hE1 : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } =
        Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
          u.1 (blockElem L0 hsum0 b₁ r₂ (hbEq ▸ hr₂)) = j } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by rw [hcast b₂ hbEq.symm hr₂])
    have hE2 : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = revPerm n j ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = revPerm n i } =
        Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = revPerm n j ∧
          u.1 (blockElem L0 hsum0 b₁ r₂ (hbEq ▸ hr₂)) = revPerm n i } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by rw [hcast b₂ hbEq.symm hr₂])
    rw [hE1, hE2]; exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  rw [hEq_f]; ring

private lemma four_alt_col_rest_diff {k m : ℕ}
    (hsum0 : (4 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 4 + 2 * k + m)
    (A : AltIdx (4 + 2 * k + m) 2)
    (hb1_pos : 1 ≤ fourBlkIdx k (A.1.orderEmbOfFin A.2 0).val)
    (hbne : blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 (A.1.orderEmbOfFin A.2 0) ≠
      blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 (A.1.orderEmbOfFin A.2 1)) :
    let n := 4 + 2 * k + m
    let L0 := 4 :: (List.replicate k 2 ++ List.replicate m 1)
    revEvenAlt2 n (evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A)) = 0 := by
  intro n L0
  set a₁ := A.1.orderEmbOfFin A.2 0
  set a₂ := A.1.orderEmbOfFin A.2 1
  have ha12 : a₁ < a₂ := (A.1.orderEmbOfFin A.2).strictMono (by decide)
  have hA_eq : A = ⟨{a₁, a₂}, Finset.card_pair (ne_of_lt ha12)⟩ := by
    apply Subtype.ext; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; have hr : x ∈ Set.range (A.1.orderEmbOfFin A.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hr with ⟨idx, rfl⟩; fin_cases idx <;> simp [a₁, a₂]
    · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem A.1 A.2 _
  set b₁ := blockOf L0 hsum0 a₁
  set b₂ := blockOf L0 hsum0 a₂
  set r₁ := fourRnkIdx k a₁.val
  set r₂ := fourRnkIdx k a₂.val
  rcases four_blockElem_eq k m hsum0 a₁ with ⟨hr₁, he₁⟩
  rcases four_blockElem_eq k m hsum0 a₂ with ⟨hr₂, he₂⟩
  have hb1_val : b₁.val = fourBlkIdx k a₁.val := four_blockOf_val k m hsum0 a₁
  have hb2_val : b₂.val = fourBlkIdx k a₂.val := four_blockOf_val k m hsum0 a₂
  have hb1_p : 1 ≤ b₁.val := by rw [hb1_val]; exact hb1_pos
  have hLget : ∀ b : Fin L0.length, L0[b.val] = if b.val = 0 then 4 else if b.val ≤ k then 2 else 1 := by
    intro ⟨v, hv⟩; cases v with
    | zero => rfl
    | succ u =>
        simp only [L0, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hu : u < k
        · rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate, if_pos (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, if_neg (by omega)]
  have hK_pair : ∀ (i j : Fin n) (hij : i < j),
      evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A) ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ =
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } : ℝ) -
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = j ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = i } : ℝ) := fun i j hij => by
    conv_lhs => rw [hA_eq]
    rw [evalRep_rhoAlt2_K_stdBasis L0 hsum0 ha12 hij, he₁, he₂]
  have hL1_le2 : L0[b₁.val] = 2 ∨ L0[b₁.val] = 1 := by rw [hLget, if_neg (by omega)]; split_ifs <;> tauto
  have hL2_le2 : L0[b₂.val] = 2 ∨ L0[b₂.val] = 1 := by
    have : b₁.val ≤ b₂.val := by rw [hb1_val, hb2_val]; unfold fourBlkIdx; have : a₁.val < a₂.val := ha12; split_ifs <;> omega
    rw [hLget, if_neg (by omega)]; split_ifs <;> tauto
  have hp_ne : (prodFactCompl L0 {b₁, b₂} : ℝ) ≠ 0 := by exact_mod_cast (prodFactCompl_pos L0 {b₁, b₂}).ne'
  have hval : ∀ p q : Fin n, p < q →
      ((Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = p ∧
          u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = q } : ℝ) -
       (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q ∧
          u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p } : ℝ)) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
      Psmall_alt_diff L0[b₁.val] r₁ L0[b₂.val] r₂ p.val (q.val - p.val - 1) (n - 1 - q.val) *
        ((n - (L0[b₁.val] + L0[b₂.val])).factorial : ℝ) := by
    intro p q hpq
    have hf1 := card_labeledWord_pair_diff_block L0 hsum0 hbne hr₁ hr₂ hpq
    have hf2 := card_labeledWord_pair_diff_block L0 hsum0 (Ne.symm hbne) hr₂ hr₁ hpq
    have hsw : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p } =
        Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p ∧
          u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
    have hprod2 : prodFactCompl L0 {b₂, b₁} = prodFactCompl L0 {b₁, b₂} := by rw [Finset.pair_comm]
    rw [hsw]; rw [hprod2] at hf2
    have h1R := congrArg (Nat.cast (R := ℝ)) hf1
    rw [Nat.cast_mul, Nat.cast_mul] at h1R
    have h2R := congrArg (Nat.cast (R := ℝ)) hf2
    rw [Nat.cast_mul, Nat.cast_mul, add_comm L0[b₂.val] L0[b₁.val]] at h2R
    dsimp only [Psmall_alt_diff, r₁, r₂]; linarith
  funext S
  let i := S.1.orderEmbOfFin S.2 0; let j := S.1.orderEmbOfFin S.2 1
  have hij : i < j := (S.1.orderEmbOfFin S.2).strictMono (by decide)
  have hSeq : S = ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ := by
    apply Subtype.ext; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; have hr : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hr with ⟨idx, rfl⟩; fin_cases idx <;> simp [i, j]
    · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S.1 S.2 _
  rw [hSeq, revEvenAlt2_apply_pair _ hij, hK_pair i j hij,
      hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij), Pi.zero_apply]
  have rg1 : (revPerm n j).val = n - 1 - j.val := revPerm_val n j
  have rg2 : (revPerm n i).val - (revPerm n j).val - 1 = j.val - i.val - 1 := by
    have h1 := revPerm_val n i; have hlt : i.val < j.val := hij; have hj : j.val < n := j.isLt; omega
  have rg3 : n - 1 - (revPerm n i).val = i.val := by
    have h1 := revPerm_val n i; have hi : i.val < n := i.isLt; omega
  suffices hdiff0 :
      ((Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
          u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } : ℝ) -
       (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = j ∧
          u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = i } : ℝ)) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
      ((Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = revPerm n j ∧
          u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = revPerm n i } : ℝ) -
       (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = revPerm n i ∧
          u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = revPerm n j } : ℝ)) * (prodFactCompl L0 {b₁, b₂} : ℝ) by
    have := mul_right_cancel₀ hp_ne hdiff0; linarith
  rw [hval i j hij, hval (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij), rg2, rg1, rg3]
  exact congrArg (· * ((n - (L0[b₁.val] + L0[b₂.val])).factorial : ℝ))
    (four_alt_small_diff_symm L0[b₁.val] L0[b₂.val] r₁ r₂ i.val (j.val - i.val - 1) (n - 1 - j.val)
      hL1_le2 hL2_le2 hr₁ hr₂)

private lemma four_alt_col_rest {k m : ℕ}
    (hsum0 : (4 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 4 + 2 * k + m)
    (A : AltIdx (4 + 2 * k + m) 2)
    (hb1_pos : 1 ≤ fourBlkIdx k (A.1.orderEmbOfFin A.2 0).val) :
    let n := 4 + 2 * k + m
    let L0 := 4 :: (List.replicate k 2 ++ List.replicate m 1)
    revEvenAlt2 n (evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A)) = 0 := by
  by_cases hbEq : blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 (A.1.orderEmbOfFin A.2 0) =
      blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 (A.1.orderEmbOfFin A.2 1)
  · exact four_alt_col_rest_same hsum0 A hb1_pos hbEq
  · exact four_alt_col_rest_diff hsum0 A hb1_pos hbEq

/-- Exact column projection formula for EVERY `A : AltIdx (4 + 2k + m) 2` on reversal-even `Λ² V₀`! -/
private lemma four_alt_col_proj {k m : ℕ} (hk : 1 ≤ k) (A : AltIdx (4 + 2 * k + m) 2) :
    let n := 4 + 2 * k + m
    let S_sc : ℝ := ((n - 6).factorial : ℝ) / ((2 : ℝ) ^ (k - 1))
    projRevAlt n 1 1 (evalRep (rhoAlt n 2)
      (K_elem ℝ (sortedParts (fourFamilyPartition k m)) (sortedParts_sum (fourFamilyPartition k m)))
      (stdBasis A)) =
      S_sc • ((fourAltCoeff k m A).1 • X_alt n + (fourAltCoeff k m A).2 • Y_alt n) := by
  intro n S_sc
  have hn6 : 6 ≤ n := by omega
  let L0 := 4 :: (List.replicate k 2 ++ List.replicate m 1)
  have hL_eq : sortedParts (fourFamilyPartition k m) = L0 := sortedParts_fourFamily k m
  have hsum0 : L0.sum = n := by rw [← hL_eq]; exact sortedParts_sum (fourFamilyPartition k m)
  have hK_eq : K_elem ℝ (sortedParts (fourFamilyPartition k m)) (sortedParts_sum (fourFamilyPartition k m)) =
      K_elem ℝ L0 hsum0 := by
    have htr : ∀ (L₁ L₂ : List ℕ) (h1 : L₁.sum = n) (h2 : L₂.sum = n), L₁ = L₂ →
        K_elem ℝ L₁ h1 = K_elem ℝ L₂ h2 := by rintro _ _ _ _ rfl; rfl
    exact htr _ _ _ _ hL_eq
  rw [hK_eq, projRevAlt_one_eq, LinearMap.comp_apply]
  set a₁ := A.1.orderEmbOfFin A.2 0
  set a₂ := A.1.orderEmbOfFin A.2 1
  have ha12 : a₁ < a₂ := (A.1.orderEmbOfFin A.2).strictMono (by decide)
  have hA_eq : A = ⟨{a₁, a₂}, Finset.card_pair (ne_of_lt ha12)⟩ := by
    apply Subtype.ext; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; have hr : x ∈ Set.range (A.1.orderEmbOfFin A.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hr with ⟨idx, rfl⟩; fin_cases idx <;> simp [a₁, a₂]
    · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem A.1 A.2 _
  set b₁ := blockOf L0 hsum0 a₁
  set b₂ := blockOf L0 hsum0 a₂
  set r₁ := fourRnkIdx k a₁.val
  set r₂ := fourRnkIdx k a₂.val
  rcases four_blockElem_eq k m hsum0 a₁ with ⟨hr₁, he₁⟩
  rcases four_blockElem_eq k m hsum0 a₂ with ⟨hr₂, he₂⟩
  have hb1_val : b₁.val = fourBlkIdx k a₁.val := four_blockOf_val k m hsum0 a₁
  have hb2_val : b₂.val = fourBlkIdx k a₂.val := four_blockOf_val k m hsum0 a₂
  have hLget : ∀ b : Fin L0.length, L0[b.val] = if b.val = 0 then 4 else if b.val ≤ k then 2 else 1 := by
    intro ⟨v, hv⟩; cases v with
    | zero => rfl
    | succ u =>
        simp only [L0, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hu : u < k
        · rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate, if_pos (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, if_neg (by omega)]
  have hK_pair : ∀ (i j : Fin n) (hij : i < j),
      evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A) ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ =
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } : ℝ) -
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = j ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = i } : ℝ) := fun i j hij => by
    conv_lhs => rw [hA_eq]
    rw [evalRep_rhoAlt2_K_stdBasis L0 hsum0 ha12 hij, he₁, he₂]
  have hrev_gaps : ∀ (i j : Fin n) (hij : i < j),
      (revPerm n j).val = n - 1 - j.val ∧
      (revPerm n i).val - (revPerm n j).val - 1 = j.val - i.val - 1 ∧
      n - 1 - (revPerm n i).val = i.val := fun i j hij => by
    have h1 : (revPerm n j).val = n - 1 - j.val := revPerm_val n j
    have h2 : (revPerm n i).val = n - 1 - i.val := revPerm_val n i
    have hlt : i.val < j.val := hij; have hj : j.val < n := j.isLt
    exact ⟨h1, by omega, by omega⟩
  have h2km1_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
    ring
  have hfac4 : ((n - 4).factorial : ℝ) = ((n : ℝ) - 4) * ((n : ℝ) - 5) * ((n - 6).factorial : ℝ) := by
    have h1 : n - 4 = (n - 5) + 1 := by omega
    have h2 : n - 5 = (n - 6) + 1 := by omega
    rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
    have hc2 : ((n - 6 : ℕ) : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hc2]; ring
  have hfac5 : ((n - 5).factorial : ℝ) = ((n : ℝ) - 5) * ((n - 6).factorial : ℝ) := by
    have h2 : n - 5 = (n - 6) + 1 := by omega
    rw [h2, Nat.factorial_succ]
    have hc2 : ((n - 6 : ℕ) : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hc2]; ring
  -- Now split by the block pair `(b₁, b₂)`!
  by_cases h44 : b₁.val = 0 ∧ b₂.val = 0
  · -- CLASS 1: Both in 4-block (`0 <= r₁ < r₂ < 4`)!
    have hbEq : b₁ = b₂ := Fin.ext (h44.1.trans h44.2.symm)
    have hL4 : L0[b₁.val] = 4 := by rw [hLget, if_pos h44.1]
    have hL4_2 : L0[b₂.val] = 4 := by rw [hLget, if_pos h44.2]
    have hr12 : r₁ < r₂ := by
      have h1 : a₁.val < 4 := by unfold fourBlkIdx at hb1_val; split_ifs at hb1_val <;> omega
      have h2 : a₂.val < 4 := by unfold fourBlkIdx at hb2_val; split_ifs at hb2_val <;> omega
      have hlt : a₁.val < a₂.val := ha12
      dsimp only [r₁, r₂, fourRnkIdx]; rw [if_pos h1, if_pos h2]; exact hlt
    have hr2lt : r₂ < 4 := by rw [← hL4_2]; exact hr₂
    have hprod : (prodFactCompl L0 {b₁} : ℝ) = (2 : ℝ) ^ k := by
      have hp := four_prodFactCompl k m {b₁}
      dsimp only at hp
      have h0in : (⟨0, by simp [L0]⟩ : Fin L0.length) ∈ ({b₁} : Finset (Fin L0.length)) :=
        Finset.mem_singleton.mpr (Fin.ext h44.1.symm)
      have hnd : (({b₁} : Finset (Fin L0.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro b hb; rw [Finset.mem_singleton.mp hb]; omega
      rw [if_pos h0in, hnd, pow_zero, one_mul, Nat.sub_zero] at hp
      exact_mod_cast hp
    have hrev_eq : revEvenAlt2 n (evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A)) =
        S_sc • (((((n : ℝ) - 4) * ((n : ℝ) - 5)) / 4) •
          (gM3 n r₁ (r₂ - r₁ - 1) (3 - r₂) - gM3 n (3 - r₂) (r₂ - r₁ - 1) r₁)) := by
      funext S
      let i := S.1.orderEmbOfFin S.2 0; let j := S.1.orderEmbOfFin S.2 1
      have hij : i < j := (S.1.orderEmbOfFin S.2).strictMono (by decide)
      have hSeq : S = ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ := by
        apply Subtype.ext; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; have hr : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hr with ⟨idx, rfl⟩; fin_cases idx <;> simp [i, j]
        · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S.1 S.2 _
      rw [hSeq, revEvenAlt2_apply_pair _ hij, hK_pair i j hij,
          hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
      have hcard_zero : ∀ p q : Fin n, p < q →
          Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p } = 0 := fun p q hpq => by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨u, hu1, hu2⟩ => ?_⟩
        dsimp only [b₁, b₂, r₁, r₂] at hu1 hu2
        rw [he₁] at hu1; rw [he₂] at hu2
        have hlt := u.2 a₁ a₂ hbEq ha12
        rw [hu1, hu2] at hlt; exact lt_asymm hpq hlt
      rw [hcard_zero i j hij, hcard_zero (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
      simp only [Nat.cast_zero, sub_zero]
      have hcard_same : ∀ p q : Fin n, p < q →
          (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = p ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = q } : ℝ) =
          S_sc * (((n : ℝ) - 4) * ((n : ℝ) - 5) / 2) *
            ((p.val.choose r₁ : ℝ) * ((q.val - p.val - 1).choose (r₂ - r₁ - 1) : ℝ) *
              ((n - 1 - q.val).choose (3 - r₂) : ℝ)) := by
        intro p q hpq
        have hc := card_labeledWord_pair_same_block L0 hsum0 b₁ hr₁ (hbEq ▸ hr₂) hr12 hpq
        have hcast : ∀ (b' : Fin L0.length) (hb' : b' = b₁) (h : r₂ < L0[b'.val]),
            blockElem L0 hsum0 b' r₂ h = blockElem L0 hsum0 b₁ r₂ (hb' ▸ h) := by
          intro b' hb' h; subst hb'; rfl
        have hEq_card : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = p ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = q } =
            Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = p ∧
              u.1 (blockElem L0 hsum0 b₁ r₂ (hbEq ▸ hr₂)) = q } :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun u => by rw [hcast b₂ hbEq.symm hr₂])
        rw [hEq_card]
        have hcR : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = p ∧
            u.1 (blockElem L0 hsum0 b₁ r₂ (hbEq ▸ hr₂)) = q } : ℝ) * (prodFactCompl L0 {b₁} : ℝ) =
            ((p.val.choose r₁ : ℝ) * ((q.val - p.val - 1).choose (r₂ - r₁ - 1) : ℝ) *
              ((n - 1 - q.val).choose (L0[b₁.val] - 1 - r₂) : ℝ)) * ((n - L0[b₁.val]).factorial : ℝ) := by
          exact_mod_cast hc
        rw [hprod, hL4, show 4 - 1 - r₂ = 3 - r₂ by omega, hfac4, h2pow] at hcR
        dsimp only [S_sc]; field_simp [h2km1_ne] at hcR ⊢; linarith
      rw [hcard_same i j hij, hcard_same (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
      rcases hrev_gaps i j hij with ⟨rg1, rg2, rg3⟩
      rw [rg2, rg1, rg3]
      rcases gapVec_pair hij with ⟨g0, g1, g2⟩
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, gM3_apply, g0, g1, g2]; ring
    rw [hrev_eq]
    have hcoeff_eq : fourAltCoeff k m A =
        if r₁ = 0 ∧ r₂ = 1 then (((n : ℝ) - 2) / 2, 0)
        else if r₁ = 0 ∧ r₂ = 2 then (-1, 0)
        else if r₁ = 1 ∧ r₂ = 3 then (1, 0)
        else if r₁ = 2 ∧ r₂ = 3 then ((2 - (n : ℝ)) / 2, 0)
        else (0, 0) := by
      dsimp only [fourAltCoeff]; rw [← hb1_val, ← hb2_val, if_pos h44]
    rw [hcoeff_eq]
    exact four_alt_curl_44 (by omega) S_sc r₁ r₂ hr12 hr2lt
  · have h4d_or : (b₁.val = 0 ∧ 1 ≤ b₂.val ∧ b₂.val ≤ k) ∨ (b₁.val = 0 ∧ k < b₂.val) ∨ (1 ≤ b₁.val) := by
      have : b₁.val ≤ b₂.val := by
        rw [hb1_val, hb2_val]; unfold fourBlkIdx; have : a₁.val < a₂.val := ha12; split_ifs <;> omega
      omega
    rcases h4d_or with ⟨hb10, hb2_1, hb2_k⟩ | ⟨hb10, hb2_s⟩ | hb1_pos
    · -- CLASS 2: 4-block (`b₁ = 0`, rank `r₁ ∈ {0..3}`) + Double (`1 <= b₂ <= k`, rank `r₂ ∈ {0, 1}`)!
      have hbne : b₁ ≠ b₂ := fun h => by have := congrArg Fin.val h; omega
      have hL1 : L0[b₁.val] = 4 := by rw [hLget, if_pos hb10]
      have hL2 : L0[b₂.val] = 2 := by rw [hLget, if_neg (by omega), if_pos hb2_k]
      have hr1_lt : r₁ < 4 := by rw [← hL1]; exact hr₁
      have hr2_lt : r₂ < 2 := by rw [← hL2]; exact hr₂
      have hprod : (prodFactCompl L0 {b₁, b₂} : ℝ) = (2 : ℝ) ^ (k - 1) := by
        have hp := four_prodFactCompl k m {b₁, b₂}
        dsimp only at hp
        have h0in' : (⟨0, by simp [L0]⟩ : Fin L0.length) ∈ ({b₁, b₂} : Finset (Fin L0.length)) :=
          Finset.mem_insert.mpr (Or.inl (Fin.ext hb10.symm))
        have hnd : (({b₁, b₂} : Finset (Fin L0.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 1 := by
          have hEq : ({b₁, b₂} : Finset (Fin L0.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k) = {b₂} := by
            ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h1, _⟩; · omega
              rfl
            · rintro rfl; exact ⟨Or.inr rfl, hb2_1, hb2_k⟩
          rw [hEq, Finset.card_singleton]
        rw [if_pos h0in', hnd, pow_zero, one_mul] at hp
        exact_mod_cast hp
      let raw42 : AltVec n 2 := fun S =>
        (1 / 2 : ℝ) * (P42_poly r₁ r₂ (gapVec S 0) (gapVec S 1) (gapVec S 2) -
          P42_poly r₁ r₂ (gapVec S 2) (gapVec S 1) (gapVec S 0))
      have hrev_eq : revEvenAlt2 n (evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A)) = S_sc • raw42 := by
        funext S
        let i := S.1.orderEmbOfFin S.2 0; let j := S.1.orderEmbOfFin S.2 1
        have hij : i < j := (S.1.orderEmbOfFin S.2).strictMono (by decide)
        have hSeq : S = ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ := by
          apply Subtype.ext; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; have hr : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hr with ⟨idx, rfl⟩; fin_cases idx <;> simp [i, j]
          · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S.1 S.2 _
        rw [hSeq, revEvenAlt2_apply_pair _ hij, hK_pair i j hij,
            hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
        have hdiff_eval : ∀ p q : Fin n, p < q →
            (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = p ∧
                u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = q } : ℝ) -
            (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q ∧
                u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p } : ℝ) =
            S_sc * P42_poly r₁ r₂ p.val (q.val - p.val - 1) (n - 1 - q.val) := by
          intro p q hpq
          have hf1 := card_labeledWord_pair_diff_block L0 hsum0 hbne hr₁ hr₂ hpq
          have hf2 := card_labeledWord_pair_diff_block L0 hsum0 hbne.symm hr₂ hr₁ hpq
          have hswap_card : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q ∧
              u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p } =
              Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p ∧
                u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q } :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
          have hprod2 : prodFactCompl L0 {b₂, b₁} = prodFactCompl L0 {b₁, b₂} := by rw [Finset.pair_comm]
          rw [hswap_card]; rw [hprod2] at hf2
          have hf1R : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = p ∧
              u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = q } : ℝ) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
              ((∑ p1 ∈ Finset.range (4 - r₁), ∑ q' ∈ Finset.range (r₂ + 1),
                (p.val.choose (r₁ + q') * (r₁ + q').choose r₁) *
                ((q.val - p.val - 1).choose (p1 + (r₂ - q')) * (p1 + (r₂ - q')).choose p1) *
                ((n - 1 - q.val).choose ((3 - r₁ - p1) + (1 - r₂)) * ((3 - r₁ - p1) + (1 - r₂)).choose (3 - r₁ - p1)) : ℕ) : ℝ) *
              ((n - 6).factorial : ℝ) := by
            rw [hL1, hL2] at hf1; exact_mod_cast hf1
          have hf2R : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p ∧
              u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q } : ℝ) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
              ((∑ p1 ∈ Finset.range (2 - r₂), ∑ q' ∈ Finset.range (r₁ + 1),
                (p.val.choose (r₂ + q') * (r₂ + q').choose r₂) *
                ((q.val - p.val - 1).choose (p1 + (r₁ - q')) * (p1 + (r₁ - q')).choose p1) *
                ((n - 1 - q.val).choose ((1 - r₂ - p1) + (3 - r₁)) * ((1 - r₂ - p1) + (3 - r₁)).choose (1 - r₂ - p1)) : ℕ) : ℝ) *
              ((n - 6).factorial : ℝ) := by
            rw [hL1, hL2, show 2 + 4 = 6 by decide] at hf2; exact_mod_cast hf2
          rw [hprod] at hf1R hf2R
          dsimp only [S_sc, P42_poly]; field_simp [h2km1_ne] at hf1R hf2R ⊢; linarith
        rw [hdiff_eval i j hij, hdiff_eval (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
        rcases hrev_gaps i j hij with ⟨rg1, rg2, rg3⟩
        rw [rg2, rg1, rg3]
        rcases gapVec_pair hij with ⟨g0, g1, g2⟩
        simp only [Pi.smul_apply, smul_eq_mul, raw42, g0, g1, g2]; ring
      rw [hrev_eq]
      have hcoeff_eq : fourAltCoeff k m A =
          if r₂ = 0 then
            if r₁ = 0 then (0, -1) else if r₁ = 1 then (-1, 3) else if r₁ = 2 then (2, -3) else (-1, 1)
          else
            if r₁ = 0 then (-1, 1) else if r₁ = 1 then (2, -3) else if r₁ = 2 then (-1, 3) else (0, -1) := by
        dsimp only [fourAltCoeff]; rw [← hb1_val, ← hb2_val, if_neg h44, if_pos ⟨hb10, hb2_1, hb2_k⟩]
      rw [hcoeff_eq]
      rcases (by omega : r₂ = 0 ∨ r₂ = 1) with hr2_0 | hr2_1
      · dsimp only [raw42]; rw [hr2_0]; simp only [↓reduceIte]
        exact four_alt_curl_4d_0 (by omega) S_sc r₁ hr1_lt
      · dsimp only [raw42]; rw [hr2_1]; simp only [Nat.one_ne_zero, ↓reduceIte]
        exact four_alt_curl_4d_1 (by omega) S_sc r₁ hr1_lt
    · -- CLASS 3: 4-block (`b₁ = 0`, rank `r₁ ∈ {0..3}`) + Singleton (`k < b₂`, rank `r₂ = 0`)!
      have hbne : b₁ ≠ b₂ := fun h => by have := congrArg Fin.val h; omega
      have hL1 : L0[b₁.val] = 4 := by rw [hLget, if_pos hb10]
      have hL2 : L0[b₂.val] = 1 := by rw [hLget, if_neg (by omega), if_neg (by omega)]
      have hr1_lt : r₁ < 4 := by have := hr₁; rw [hL1] at this; exact this
      have hr2_0 : r₂ = 0 := by have := hr₂; rw [hL2] at this; omega
      have hprod : (prodFactCompl L0 {b₁, b₂} : ℝ) = (2 : ℝ) ^ k := by
        have hp := four_prodFactCompl k m {b₁, b₂}
        dsimp only at hp
        have h0in' : (⟨0, by simp [L0]⟩ : Fin L0.length) ∈ ({b₁, b₂} : Finset (Fin L0.length)) :=
          Finset.mem_insert.mpr (Or.inl (Fin.ext hb10.symm))
        have hnd : (({b₁, b₂} : Finset (Fin L0.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb2
          · omega
          · rw [Finset.mem_singleton.mp hb2]; omega
        rw [if_pos h0in', hnd, pow_zero, one_mul, Nat.sub_zero] at hp
        exact_mod_cast hp
      let raw41 : AltVec n 2 := fun S =>
        (((n : ℝ) - 5) / 4) * (P41_poly r₁ (gapVec S 0) (gapVec S 1) (gapVec S 2) -
          P41_poly r₁ (gapVec S 2) (gapVec S 1) (gapVec S 0))
      have hrev_eq : revEvenAlt2 n (evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A)) = S_sc • raw41 := by
        funext S
        let i := S.1.orderEmbOfFin S.2 0; let j := S.1.orderEmbOfFin S.2 1
        have hij : i < j := (S.1.orderEmbOfFin S.2).strictMono (by decide)
        have hSeq : S = ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ := by
          apply Subtype.ext; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; have hr : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hr with ⟨idx, rfl⟩; fin_cases idx <;> simp [i, j]
          · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S.1 S.2 _
        rw [hSeq, revEvenAlt2_apply_pair _ hij, hK_pair i j hij,
            hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
        have hdiff_eval : ∀ p q : Fin n, p < q →
            (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = p ∧
                u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = q } : ℝ) -
            (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q ∧
                u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p } : ℝ) =
            S_sc * (((n : ℝ) - 5) / 2) * P41_poly r₁ p.val (q.val - p.val - 1) (n - 1 - q.val) := by
          intro p q hpq
          have hf1 := card_labeledWord_pair_diff_block L0 hsum0 hbne hr₁ hr₂ hpq
          have hf2 := card_labeledWord_pair_diff_block L0 hsum0 hbne.symm hr₂ hr₁ hpq
          have hswap_card : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q ∧
              u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p } =
              Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p ∧
                u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q } :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
          have hprod2 : prodFactCompl L0 {b₂, b₁} = prodFactCompl L0 {b₁, b₂} := by rw [Finset.pair_comm]
          rw [hswap_card]; rw [hprod2] at hf2
          have hf1R : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = p ∧
              u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = q } : ℝ) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
              ((∑ p1 ∈ Finset.range (4 - r₁), p.val.choose r₁ * (q.val - p.val - 1).choose p1 *
                (n - 1 - q.val).choose (3 - r₁ - p1) : ℕ) : ℝ) * ((n - 5).factorial : ℝ) := by
            have hr2' : fourRnkIdx k a₂.val = 0 := hr2_0
            rw [hL1, hL2] at hf1
            have hsum_eq : (∑ p1 ∈ Finset.range (4 - fourRnkIdx k a₁.val), ∑ q' ∈ Finset.range (fourRnkIdx k a₂.val + 1),
                (p.val.choose (fourRnkIdx k a₁.val + q') * (fourRnkIdx k a₁.val + q').choose (fourRnkIdx k a₁.val)) *
                ((q.val - p.val - 1).choose (p1 + (fourRnkIdx k a₂.val - q')) * (p1 + (fourRnkIdx k a₂.val - q')).choose p1) *
                ((n - 1 - q.val).choose ((4 - 1 - fourRnkIdx k a₁.val - p1) + (1 - 1 - fourRnkIdx k a₂.val)) *
                  ((4 - 1 - fourRnkIdx k a₁.val - p1) + (1 - 1 - fourRnkIdx k a₂.val)).choose (4 - 1 - fourRnkIdx k a₁.val - p1))) =
                ∑ p1 ∈ Finset.range (4 - r₁), p.val.choose r₁ * (q.val - p.val - 1).choose p1 *
                  (n - 1 - q.val).choose (3 - r₁ - p1) := by
              rw [hr2']; dsimp only [r₁]; simp
            rw [hsum_eq] at hf1; exact_mod_cast hf1
          have hf2R : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = p ∧
              u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = q } : ℝ) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
              ((∑ q' ∈ Finset.range (r₁ + 1), p.val.choose q' * (q.val - p.val - 1).choose (r₁ - q') *
                (n - 1 - q.val).choose (3 - r₁) : ℕ) : ℝ) * ((n - 5).factorial : ℝ) := by
            have hr2' : fourRnkIdx k a₂.val = 0 := hr2_0
            rw [hL1, hL2, show 1 + 4 = 5 by decide] at hf2
            have hsum_eq : (∑ p1 ∈ Finset.range (1 - fourRnkIdx k a₂.val), ∑ q' ∈ Finset.range (fourRnkIdx k a₁.val + 1),
                (p.val.choose (fourRnkIdx k a₂.val + q') * (fourRnkIdx k a₂.val + q').choose (fourRnkIdx k a₂.val)) *
                ((q.val - p.val - 1).choose (p1 + (fourRnkIdx k a₁.val - q')) * (p1 + (fourRnkIdx k a₁.val - q')).choose p1) *
                ((n - 1 - q.val).choose ((1 - 1 - fourRnkIdx k a₂.val - p1) + (4 - 1 - fourRnkIdx k a₁.val)) *
                  ((1 - 1 - fourRnkIdx k a₂.val - p1) + (4 - 1 - fourRnkIdx k a₁.val)).choose (1 - 1 - fourRnkIdx k a₂.val - p1))) =
                ∑ q' ∈ Finset.range (r₁ + 1), p.val.choose q' * (q.val - p.val - 1).choose (r₁ - q') *
                  (n - 1 - q.val).choose (3 - r₁) := by
              rw [hr2']; dsimp only [r₁]; simp
            rw [hsum_eq] at hf2; exact_mod_cast hf2
          rw [hprod, h2pow, hfac5] at hf1R hf2R
          dsimp only [S_sc, P41_poly]; field_simp [h2km1_ne] at hf1R hf2R ⊢; linarith
        rw [hdiff_eval i j hij, hdiff_eval (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
        rcases hrev_gaps i j hij with ⟨rg1, rg2, rg3⟩
        rw [rg2, rg1, rg3]
        rcases gapVec_pair hij with ⟨g0, g1, g2⟩
        simp only [Pi.smul_apply, smul_eq_mul, raw41, g0, g1, g2]; ring
      rw [hrev_eq]
      have hcoeff_eq : fourAltCoeff k m A =
          if r₁ = 0 ∨ r₁ = 3 then (-(1 / 2), 0) else (1 / 2, 0) := by
        dsimp only [fourAltCoeff]; rw [← hb1_val, ← hb2_val, if_neg h44, if_neg (by omega), if_pos ⟨hb10, hb2_s⟩]
      rw [hcoeff_eq]
      exact four_alt_curl_4s (by omega) S_sc r₁ hr1_lt
    · -- CLASS 4: Neither token in 4-block (`1 <= b₁.val <= b₂.val`) -> `revEvenAlt2 (K_elem (stdBasis A)) = 0` IDENTICALLY!
      have hcoeff_eq : fourAltCoeff k m A = (0, 0) := by
        dsimp only [fourAltCoeff]; rw [← hb1_val, ← hb2_val, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hcoeff_eq, zero_smul, zero_smul, add_zero, smul_zero]
      have h0 : revEvenAlt2 n (evalRep (rhoAlt n 2) (K_elem ℝ L0 hsum0) (stdBasis A)) = 0 :=
        four_alt_col_rest hsum0 A (by rw [← hb1_val]; exact hb1_pos)
      rw [h0, map_zero]

/-- Alternating discriminant integer polynomial `D(n, k)` from `paper.tex` `eq:A3`. -/
def D_fourAlt (n k : ℤ) : ℤ :=
  (1323 * (n - 2) * (n - 4) * (n - 5) - 2 * k * (6 * n ^ 3 + 79 * n ^ 2 - 349 * n - 336)) ^ 2 +
    60 * k ^ 2 * n * (n + 2) * (n + 3) * (27 * n - 112) * (n - 4) * (n - 5)

/-- **Master Alternating Discriminant Criterion (`eq:A3`)**:
if `1 <= k` and `D_fourAlt (4 + 2 * k + m) k` is NOT a perfect integer square,
then `HasIrrationalEigenvalue (fourFamilyPartition k m)` holds! -/
theorem four_irrational_of_alt_disc {k m : ℕ} (hk : 1 ≤ k)
    (hnsq : ¬ IsSquare (D_fourAlt (4 + 2 * k + m : ℕ) k)) :
    HasIrrationalEigenvalue (fourFamilyPartition k m) := by
  set n := 4 + 2 * k + m
  have hn6 : 6 ≤ n := by omega
  let S_q : ℚ := ((n - 6).factorial : ℚ) / ((2 : ℚ) ^ (k - 1))
  have hS_pos : (0 : ℚ) < S_q := div_pos (by exact_mod_cast Nat.factorial_pos _) (by positivity)
  let c_scale : ℚ := (D_factor (fourFamilyPartition k m) : ℚ) / S_q ^ 2
  have hc_pos : (0 : ℚ) < c_scale := div_pos (by exact_mod_cast D_factor_pos _) (sq_pos_of_pos hS_pos)
  let v : Fin 2 → AltVec n 2 := ![X_alt n, Y_alt n]
  have hvQ : ∀ a : Fin 2, projRevAlt n 1 1 (v a) = v a := fun a => by
    fin_cases a
    · exact projRevAlt_X_alt (by omega)
    · exact projRevAlt_Y_alt (by omega)
  have hGram : ∀ u w : AltVec n 2,
      (c_scale : ℝ) * vecDot u (evalRep (rhoAlt n 2) (nu ℝ (fourFamilyPartition k m)) (projRevAlt n 1 1 w)) =
        ∑ a : Fin 2, ∑ b : Fin 2, (W_fourAlt_mat k n a b : ℝ) * vecDot (v a) u * vecDot (v b) w := by
    intro u w
    have hcols := vecDot_evalRep_nu_gram (rhoAlt n 2) vecDot_rhoAlt
      (fourFamilyPartition k m) (projRevAlt n 1 1) (projRevAlt_symm 1)
      (projRevAlt_idem (by omega) (by norm_num)) (projRevAlt_comm_evalRep_nu _ 1) u w
    have hS_cast : (S_q : ℝ) = ((n - 6).factorial : ℝ) / ((2 : ℝ) ^ (k - 1)) := by
      dsimp only [S_q]; push_cast; rfl
    have hS2_ne : (S_q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast ne_of_gt hS_pos)
    have hterm : ∀ A : AltIdx n 2,
        vecDot (projRevAlt n 1 1 (evalRep (rhoAlt n 2)
          (K_elem ℝ (sortedParts (fourFamilyPartition k m)) (sortedParts_sum (fourFamilyPartition k m)))
          (stdBasis A))) u *
        vecDot (projRevAlt n 1 1 (evalRep (rhoAlt n 2)
          (K_elem ℝ (sortedParts (fourFamilyPartition k m)) (sortedParts_sum (fourFamilyPartition k m)))
          (stdBasis A))) w =
        (S_q : ℝ) ^ 2 *
          (((fourAltCoeff k m A).1 * (fourAltCoeff k m A).1) * (vecDot (v 0) u * vecDot (v 0) w) +
           ((fourAltCoeff k m A).1 * (fourAltCoeff k m A).2) * (vecDot (v 0) u * vecDot (v 1) w) +
           ((fourAltCoeff k m A).1 * (fourAltCoeff k m A).2) * (vecDot (v 1) u * vecDot (v 0) w) +
           ((fourAltCoeff k m A).2 * (fourAltCoeff k m A).2) * (vecDot (v 1) u * vecDot (v 1) w)) := by
      intro A
      rw [four_alt_col_proj hk A, ← hS_cast, vecDot_smul_left, vecDot_smul_left, vecDot_add_left,
        vecDot_add_left, vecDot_smul_left, vecDot_smul_left, vecDot_smul_left, vecDot_smul_left]
      dsimp only [v]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [Finset.sum_congr rfl fun A _ => hterm A, ← Finset.mul_sum] at hcols
    rcases four_alt_coeff_sums k m with ⟨h00, h01, h11⟩
    have hsum_exp :
        (∑ A : AltIdx n 2,
          (((fourAltCoeff k m A).1 * (fourAltCoeff k m A).1) * (vecDot (v 0) u * vecDot (v 0) w) +
           ((fourAltCoeff k m A).1 * (fourAltCoeff k m A).2) * (vecDot (v 0) u * vecDot (v 1) w) +
           ((fourAltCoeff k m A).1 * (fourAltCoeff k m A).2) * (vecDot (v 1) u * vecDot (v 0) w) +
           ((fourAltCoeff k m A).2 * (fourAltCoeff k m A).2) * (vecDot (v 1) u * vecDot (v 1) w))) =
        (W_fourAlt_mat k n 0 0 : ℝ) * (vecDot (v 0) u * vecDot (v 0) w) +
        (W_fourAlt_mat k n 0 1 : ℝ) * (vecDot (v 0) u * vecDot (v 1) w) +
        (W_fourAlt_mat k n 0 1 : ℝ) * (vecDot (v 1) u * vecDot (v 0) w) +
        (W_fourAlt_mat k n 1 1 : ℝ) * (vecDot (v 1) u * vecDot (v 1) w) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [h00, h01, h11]
    rw [hsum_exp] at hcols
    have hc_cast : (c_scale : ℝ) = (D_factor (fourFamilyPartition k m) : ℝ) / (S_q : ℝ) ^ 2 := by
      dsimp only [c_scale]; push_cast; rfl
    rw [hc_cast, div_mul_eq_mul_div, hcols, mul_div_cancel_left₀ _ hS2_ne]
    simp only [Fin.sum_univ_two, W_fourAlt_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  -- Relate `disc(W_fourAlt_mat * G_fourAlt_mat)` to `D_fourAlt n k`!
  let a0 : ℚ := ((n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) ^ 2 / 480
  let q : ℚ := a0 * ((n : ℚ) - 5) ^ 2 * (n : ℚ) / (2646 * ((n : ℚ) - 4) * ((n : ℚ) - 5))
  have hq_pos : (0 : ℚ) < q := by
    have hn' : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn6
    have : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 2 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 3 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 4 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 5 := by linarith
    dsimp only [q, a0]; positivity
  have hΔ_eq :
      let M := W_fourAlt_mat k n * G_fourAlt_mat n
      (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
        q ^ 2 * (D_fourAlt (n : ℤ) (k : ℤ) : ℚ) := by
    simp only [W_fourAlt_mat, G_fourAlt_mat, D_fourAlt, q, a0, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hn' : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn6
    have hne4 : (n : ℚ) - 4 ≠ 0 := by linarith
    have hne5 : (n : ℚ) - 5 ≠ 0 := by linarith
    push_cast; field_simp [hne4, hne5]; ring
  have hD_pos : (0 : ℤ) < D_fourAlt (n : ℤ) (k : ℤ) := by
    unfold D_fourAlt
    have h1 : (0 : ℤ) ≤ (1323 * ((n : ℤ) - 2) * ((n : ℤ) - 4) * ((n : ℤ) - 5) -
        2 * (k : ℤ) * (6 * (n : ℤ) ^ 3 + 79 * (n : ℤ) ^ 2 - 349 * (n : ℤ) - 336)) ^ 2 := sq_nonneg _
    have h2 : (0 : ℤ) < 60 * (k : ℤ) ^ 2 * (n : ℤ) * ((n : ℤ) + 2) * ((n : ℤ) + 3) *
        (27 * (n : ℤ) - 112) * ((n : ℤ) - 4) * ((n : ℤ) - 5) := by
      have hk1 : (0 : ℤ) < (k : ℤ) := by omega
      have hn_p : (0 : ℤ) < (n : ℤ) := by omega
      have hn2_p : (0 : ℤ) < (n : ℤ) + 2 := by omega
      have hn3_p : (0 : ℤ) < (n : ℤ) + 3 := by omega
      have hn27_p : (0 : ℤ) < 27 * (n : ℤ) - 112 := by omega
      have hn4_p : (0 : ℤ) < (n : ℤ) - 4 := by omega
      have hn5_p : (0 : ℤ) < (n : ℤ) - 5 := by omega
      positivity
    linarith
  have hΔpos :
      let M := W_fourAlt_mat k n * G_fourAlt_mat n
      (0 : ℚ) < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    dsimp only at hΔ_eq ⊢; rw [hΔ_eq]
    exact mul_pos (sq_pos_of_pos hq_pos) (by exact_mod_cast hD_pos)
  have hΔnsq :
      let M := W_fourAlt_mat k n * G_fourAlt_mat n
      ¬ IsSquare ((M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) := by
    dsimp only at hΔ_eq ⊢; rw [hΔ_eq]
    apply not_isSquare_of_mul_sq (r := q⁻¹)
    have hqne : q ≠ 0 := ne_of_gt hq_pos
    have hsimp : (q⁻¹) ^ 2 * (q ^ 2 * (D_fourAlt (n : ℤ) (k : ℤ) : ℚ)) =
        (D_fourAlt (n : ℤ) (k : ℤ) : ℚ) := by field_simp [hqne]
    rw [hsimp]
    exact not_isSquare_rat_of_int hnsq
  exact (exists_two_irrational_eigs_of_gram_weight (rhoAlt n 2) (fourFamilyPartition k m)
    (projRevAlt n 1 1) v hvQ (W_fourAlt_mat k n) (G_fourAlt_mat n) (four_alt_gram hn6)
    (G_fourAlt_mat_det_pos hn6) c_scale hc_pos hGram hΔpos hΔnsq).2

end FourAltGramWeight

/-! ## Section 3: Theorem 3(b) - Fixed `m >= 0` Effective Asymptotic Threshold -/

section FixedMAsymptotic

/-- Scaled degree-4 approximation `8 F_m(n)` from `paper.tex` Section 6.3 (always ODD!). -/
def F8_fourAlt (m n : ℤ) : ℤ :=
  168 * n ^ 4 - (168 * m + 4144) * n ^ 3 + (448 * m + 292964) * n ^ 2 +
    (306572 * m + 406448) * n + (306180 * m ^ 2 + 6693288 * m - 184864813)

/-- Explicit effective `n`-threshold for fixed `m >= 0`: `max(1000*(m + 1), S_m / 160 + 1)`
where `S_m` bounds `|64 * P_m(n) - (8 F_m(n))^2| / n^3`. -/
def fixedMThreshold (m : ℕ) : ℕ :=
  let mz : ℤ := (m : ℤ)
  let c3 : ℤ := 102876480 * mz ^ 3 + 4511324160 * mz ^ 2 - 185582502000 * mz - 1866548509280
  let c2 : ℤ := -274337280 * mz ^ 3 - 279380450160 * mz ^ 2 - 4007495920960 * mz + 108403816323880
  let c1 : ℤ := -187732429920 * mz ^ 3 - 4352839767360 * mz ^ 2 + 107908008126520 * mz + 149933830382560
  let c0 : ℤ := -93746192400 * mz ^ 4 - 4098701839680 * mz ^ 3 + 68403719863080 * mz ^ 2 +
    2474709202736400 * mz - 34174810632296425
  let Sm : ℕ := (|c3| + |c2| + |c1| + |c0|).toNat
  max (1000 * (m + 1)) (Sm / 160 + 1)

/-- **Theorem 3(b)**: for every fixed `m >= 0` and every `k >= 1` with `4 + 2*k + m >= fixedMThreshold m`,
`D_fourAlt (4 + 2*k + m) k` is NOT a perfect square, hence `HasIrrationalEigenvalue (fourFamilyPartition k m)`. -/
theorem four_fixed_m_eventually_irrational (m : ℕ) :
    ∀ k : ℕ, 1 ≤ k → fixedMThreshold m ≤ 4 + 2 * k + m →
      HasIrrationalEigenvalue (fourFamilyPartition k m) := by
  intro k hk hthresh
  apply four_irrational_of_alt_disc hk
  set n : ℕ := 4 + 2 * k + m
  set mz : ℤ := (m : ℤ)
  set nz : ℤ := (n : ℤ)
  have h2k : 2 * (k : ℤ) = nz - mz - 4 := by dsimp only [nz, mz, n]; omega
  set c3 : ℤ := 102876480 * mz ^ 3 + 4511324160 * mz ^ 2 - 185582502000 * mz - 1866548509280
  set c2 : ℤ := -274337280 * mz ^ 3 - 279380450160 * mz ^ 2 - 4007495920960 * mz + 108403816323880
  set c1 : ℤ := -187732429920 * mz ^ 3 - 4352839767360 * mz ^ 2 + 107908008126520 * mz + 149933830382560
  set c0 : ℤ := -93746192400 * mz ^ 4 - 4098701839680 * mz ^ 3 + 68403719863080 * mz ^ 2 +
    2474709202736400 * mz - 34174810632296425
  -- Exact cubic remainder identity `64 * D(n, (n - m - 4)/2) - (F8 m n)^2 = c3 n^3 + c2 n^2 + c1 n + c0`!
  have hrem : 64 * D_fourAlt nz (k : ℤ) - (F8_fourAlt mz nz) ^ 2 =
      c3 * nz ^ 3 + c2 * nz ^ 2 + c1 * nz + c0 := by
    have hD_sub : 4 * D_fourAlt nz (k : ℤ) =
        4 * (1323 * (nz - 2) * (nz - 4) * (nz - 5) - (nz - mz - 4) * (6 * nz ^ 3 + 79 * nz ^ 2 - 349 * nz - 336)) ^ 2 +
        60 * (nz - mz - 4) ^ 2 * nz * (nz + 2) * (nz + 3) * (27 * nz - 112) * (nz - 4) * (nz - 5) := by
      unfold D_fourAlt; rw [← h2k]; ring
    have h64 : 64 * D_fourAlt nz (k : ℤ) = 16 * (4 * D_fourAlt nz (k : ℤ)) := by ring
    rw [h64, hD_sub]
    dsimp only [F8_fourAlt, c3, c2, c1, c0]; ring
  -- `F8_fourAlt mz nz` is strictly ODD!
  have hodd : F8_fourAlt mz nz % 2 = 1 := by
    have h2 : F8_fourAlt mz nz =
        2 * (84 * nz ^ 4 - (84 * mz + 2072) * nz ^ 3 + (224 * mz + 146482) * nz ^ 2 +
          (153286 * mz + 203224) * nz + (153090 * mz ^ 2 + 3346644 * mz - 92432407)) + 1 := by
      unfold F8_fourAlt; ring
    omega
  -- Threshold bounds: `1000 * (m + 1) <= n` and `|c3| + |c2| + |c1| + |c0| < 160 * n`!
  have hn_big : 1000 * (mz + 1) ≤ nz := by
    have : 1000 * (m + 1) ≤ n := le_trans (le_max_left _ _) hthresh
    dsimp only [mz, nz]; omega
  have hm_nn : 0 ≤ mz := Nat.cast_nonneg m
  have hn_pos : 1000 ≤ nz := by linarith
  have hSm_lt : |c3| + |c2| + |c1| + |c0| < 160 * nz := by
    have h1 : ((|c3| + |c2| + |c1| + |c0|).toNat) / 160 + 1 ≤ n := le_trans (le_max_right _ _) hthresh
    have hnn : 0 ≤ |c3| + |c2| + |c1| + |c0| := by positivity
    have h2 : (|c3| + |c2| + |c1| + |c0|).toNat < 160 * n := by omega
    have h3 : (((|c3| + |c2| + |c1| + |c0|).toNat : ℕ) : ℤ) = |c3| + |c2| + |c1| + |c0| := Int.toNat_of_nonneg hnn
    have h4 : (((|c3| + |c2| + |c1| + |c0|).toNat : ℕ) : ℤ) < 160 * nz := by dsimp only [nz]; exact_mod_cast h2
    linarith
  -- Direct domination `160 * nz ^ 4 < F8_fourAlt mz nz` for `nz >= 1000 * (mz + 1)`!
  have hF8_big : 160 * nz ^ 4 < F8_fourAlt mz nz := by
    unfold F8_fourAlt
    have h1 : 168 * mz * nz ^ 3 ≤ nz ^ 4 := by
      have : 168 * mz ≤ nz := by linarith
      have : 0 ≤ nz ^ 3 := by positivity
      nlinarith
    have h2 : 4144 * nz ^ 3 ≤ 5 * nz ^ 4 := by
      have : 4144 ≤ 5 * nz := by linarith
      have : 0 ≤ nz ^ 3 := by positivity
      nlinarith
    have h3 : 184864813 < nz ^ 4 := by
      have hn2 : 1000000 ≤ nz ^ 2 := by nlinarith
      nlinarith
    have h4 : 0 ≤ (448 * mz + 292964) * nz ^ 2 + (306572 * mz + 406448) * nz +
        306180 * mz ^ 2 + 6693288 * mz := by positivity
    linarith
  -- Cubic remainder bound `|64 * D - F8^2| < 160 * nz ^ 4`!
  have hrem_lt : |64 * D_fourAlt nz (k : ℤ) - (F8_fourAlt mz nz) ^ 2| < 160 * nz ^ 4 := by
    rw [hrem]
    have htri : |c3 * nz ^ 3 + c2 * nz ^ 2 + c1 * nz + c0| ≤
        |c3| * nz ^ 3 + |c2| * nz ^ 2 + |c1| * nz + |c0| := by
      have hnz_abs : |nz| = nz := abs_of_nonneg (by omega)
      have h1 := abs_add_le (c3 * nz ^ 3 + c2 * nz ^ 2 + c1 * nz) c0
      have h2 := abs_add_le (c3 * nz ^ 3 + c2 * nz ^ 2) (c1 * nz)
      have h3 := abs_add_le (c3 * nz ^ 3) (c2 * nz ^ 2)
      rw [abs_mul, abs_pow, hnz_abs] at h3
      rw [abs_mul, abs_pow, hnz_abs] at h3
      rw [abs_mul, hnz_abs] at h2
      linarith
    have hle1 : nz ^ 2 ≤ nz ^ 3 := by nlinarith
    have hle2 : nz ≤ nz ^ 3 := by nlinarith
    have hle3 : 1 ≤ nz ^ 3 := by nlinarith
    have hdom : |c3| * nz ^ 3 + |c2| * nz ^ 2 + |c1| * nz + |c0| ≤
        (|c3| + |c2| + |c1| + |c0|) * nz ^ 3 := by
      nlinarith [abs_nonneg c2, abs_nonneg c1, abs_nonneg c0]
    have hstrict : (|c3| + |c2| + |c1| + |c0|) * nz ^ 3 < 160 * nz ^ 4 := by
      have hnz3 : 0 < nz ^ 3 := by positivity
      nlinarith
    linarith
  -- Contradiction if `D_fourAlt nz k = y^2`: `8y` is even, `F8` is odd, so `|8y - F8| >= 1`!
  rintro ⟨y0, hy0⟩
  set y : ℤ := |y0|
  have hy_nn : 0 ≤ y := abs_nonneg y0
  have hy2 : (8 * y) ^ 2 = 64 * D_fourAlt nz (k : ℤ) := by
    have : y ^ 2 = D_fourAlt nz (k : ℤ) := by dsimp only [y]; rw [sq_abs, sq]; exact hy0.symm
    linarith
  have hdiff_ne : |8 * y - F8_fourAlt mz nz| ≥ 1 := by
    have hne : 8 * y ≠ F8_fourAlt mz nz := by intro h; omega
    have hpos : 0 < |8 * y - F8_fourAlt mz nz| := abs_pos.mpr (sub_ne_zero.mpr hne)
    omega
  have hsum_ge : 8 * y + F8_fourAlt mz nz ≥ F8_fourAlt mz nz := by linarith
  have h160_pos : 0 < 160 * nz ^ 4 := by positivity
  have hF8_pos : 0 < F8_fourAlt mz nz := by linarith
  have hprod_ge : F8_fourAlt mz nz ≤ |64 * D_fourAlt nz (k : ℤ) - (F8_fourAlt mz nz) ^ 2| := by
    rw [← hy2, show (8 * y) ^ 2 - (F8_fourAlt mz nz) ^ 2 =
        (8 * y - F8_fourAlt mz nz) * (8 * y + F8_fourAlt mz nz) by ring,
      abs_mul, abs_of_pos (by linarith : 0 < 8 * y + F8_fourAlt mz nz)]
    nlinarith
  linarith

end FixedMAsymptotic

/-! ## Section 4: Theorem 3(a) (`m = 0, 1`) and Theorem 3(c) (`k = 3t, m = 8t`) via Cubic Monotonicity -/

section CubicSplitChecks

/-- Pure structural binary-tree range checker over `[lo, lo + 2^d)` (zero well-founded recursion,
reduces natively in pure kernel `decide`). -/
def checkPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => checkPow2 P d lo && checkPow2 P d (lo + 2 ^ d)

lemma forall_of_checkPow2_eq_true (P : ℕ → Bool) (d lo : ℕ)
    (h : checkPow2 P d lo = true) :
    ∀ idx : ℕ, lo ≤ idx → idx < lo + 2 ^ d → P idx = true := by
  induction d generalizing lo with
  | zero =>
      intro idx h1 h2
      have hEq : idx = lo := by omega
      subst hEq; exact h
  | succ d ih =>
      intro idx h1 h2
      simp only [checkPow2, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      by_cases hlt : idx < lo + 2 ^ d
      · exact ih lo h.1 idx h1 hlt
      · exact ih (lo + 2 ^ d) h.2 idx (by omega) (by omega)

/-- Bounded-range pure structural checker over `[lo, min (lo + 2^d) hi)`. -/
def checkRange (P : ℕ → Bool) (lo len : ℕ) : Bool :=
  checkPow2 (fun i => if i < lo + len then P i else true) 10 lo

lemma forall_of_checkRange_eq_true (P : ℕ → Bool) (lo len : ℕ) (hlen : len ≤ 1024)
    (h : checkRange P lo len = true) :
    ∀ idx : ℕ, lo ≤ idx → idx < lo + len → P idx = true := by
  intro idx h1 h2
  have h' := forall_of_checkPow2_eq_true (fun i => if i < lo + len then P i else true) 10 lo h idx h1
    (by omega)
  simpa [h2] using h'

/-- Fixed 10-iteration Newton integer square-root approximation (ZERO recursion in kernel!). -/
def newtonApprox (val init : ℕ) : ℕ :=
  let s0 := max 1 init
  let s1 := (s0 + val / s0) / 2
  let s2 := (s1 + val / s1) / 2
  let s3 := (s2 + val / s2) / 2
  let s4 := (s3 + val / s3) / 2
  let s5 := (s4 + val / s4) / 2
  let s6 := (s5 + val / s5) / 2
  let s7 := (s6 + val / s6) / 2
  let s8 := (s7 + val / s7) / 2
  let s9 := (s8 + val / s8) / 2
  let s10 := (s9 + val / s9) / 2
  let s11 := if val < s10 * s10 then s10 - 1 else s10
  if (s11 + 1) * (s11 + 1) ≤ val then s11 + 1 else s11

/-- Check `s^2 < val < (s + 1)^2` for `s = newtonApprox val init`! -/
def checkNotSqNat (val init : ℕ) : Bool :=
  let s := newtonApprox val init
  decide (s * s < val) && decide (val < (s + 1) * (s + 1))

lemma not_isSquare_int_of_checkNotSqNat {val init : ℕ} (h : checkNotSqNat val init = true) :
    ¬ IsSquare (val : ℤ) := by
  unfold checkNotSqNat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlo, hhi⟩
  set s := newtonApprox val init
  rintro ⟨y0, hy0⟩
  set y : ℤ := |y0|
  have hy_nn : 0 ≤ y := abs_nonneg y0
  have hy2 : y ^ 2 = (val : ℤ) := by dsimp only [y]; rw [sq_abs, sq]; exact hy0.symm
  have hloZ : (s : ℤ) ^ 2 < y ^ 2 := by rw [hy2]; exact_mod_cast (by simpa [sq] using hlo : s ^ 2 < val)
  have hhiZ : y ^ 2 < ((s : ℤ) + 1) ^ 2 := by
    rw [hy2]; exact_mod_cast (by simpa [sq] using hhi : val < (s + 1) ^ 2)
  have h1 : (s : ℤ) < y := by nlinarith
  have h2 : y < (s : ℤ) + 1 := by nlinarith
  omega

/-- **Universal Strict-Monotonicity Cubic No-Root Theorem**:
if `A > 0` and `B, C, D < 0`, then `f(x) / x^3` is strictly increasing on `x > 0`.
Hence a single sign-change bracket `f(r) < 0 < f(r + step)` (`r > 0`) rules out EVERY
positive integer root `n` with `step ∣ (n - r)`! -/
lemma cubic_no_root_of_bracket (A B C D r step : ℤ)
    (_hA : 0 < A) (hB : B < 0) (hC : C < 0) (hD : D < 0)
    (hr : 0 < r) (hstep : 0 < step)
    (hneg : A * r ^ 3 + B * r ^ 2 + C * r + D < 0)
    (hpos : 0 < A * (r + step) ^ 3 + B * (r + step) ^ 2 + C * (r + step) + D)
    (n : ℤ) (hn_pos : 0 < n) (hcong : step ∣ (n - r)) :
    A * n ^ 3 + B * n ^ 2 + C * n + D ≠ 0 := by
  have hmono : ∀ u v : ℤ, 0 < u → u < v →
      u ^ 3 * (A * v ^ 3 + B * v ^ 2 + C * v + D) >
      v ^ 3 * (A * u ^ 3 + B * u ^ 2 + C * u + D) := by
    intro u v hu huv
    have hdiff : u ^ 3 * (A * v ^ 3 + B * v ^ 2 + C * v + D) -
        v ^ 3 * (A * u ^ 3 + B * u ^ 2 + C * u + D) =
        (-B) * u ^ 2 * v ^ 2 * (v - u) + (-C) * u * v * (v + u) * (v - u) +
        (-D) * (v ^ 2 + u * v + u ^ 2) * (v - u) := by ring
    have hv : 0 < v := lt_trans hu huv
    have hBn : 0 < -B := by linarith
    have hCn : 0 < -C := by linarith
    have hDn : 0 < -D := by linarith
    have hvu : 0 < v - u := by linarith
    have h1 : 0 < (-B) * u ^ 2 * v ^ 2 * (v - u) := by positivity
    have h2 : 0 < (-C) * u * v * (v + u) * (v - u) := by positivity
    have h3 : 0 < (-D) * (v ^ 2 + u * v + u ^ 2) * (v - u) := by positivity
    linarith
  rcases lt_trichotomy n r with hlt | rfl | hgt
  · have hm := hmono n r hn_pos hlt
    have hnr : n ^ 3 * (A * r ^ 3 + B * r ^ 2 + C * r + D) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    have hfn : r ^ 3 * (A * n ^ 3 + B * n ^ 2 + C * n + D) < 0 := by linarith
    intro h0; rw [h0, mul_zero] at hfn; exact lt_irrefl 0 hfn
  · exact ne_of_lt hneg
  · rcases hcong with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by nlinarith
    have hge : r + step ≤ n := by nlinarith
    rcases eq_or_lt_of_le hge with rfl | hgt2
    · exact ne_of_gt hpos
    · have hm := hmono (r + step) n (by linarith) hgt2
      have hpos2 : 0 < n ^ 3 * (A * (r + step) ^ 3 + B * (r + step) ^ 2 + C * (r + step) + D) :=
        mul_pos (by positivity) hpos
      have hfn : 0 < (r + step) ^ 3 * (A * n ^ 3 + B * n ^ 2 + C * n + D) := by linarith
      intro h0; rw [h0, mul_zero] at hfn; exact lt_irrefl 0 hfn

/-- Non-recursive 3-way cubic bracket checker around `r0` (verified `max_bracket_steps = 1`). -/
def checkCubic3 (A B C D r0 step : ℤ) : Bool :=
  let f (x : ℤ) : ℤ := A * x ^ 3 + B * x ^ 2 + C * x + D
  decide (0 < A) && decide (B < 0) && decide (C < 0) && decide (D < 0) &&
    ((decide (0 < r0 - step) && decide (f (r0 - step) < 0) && decide (0 < f r0)) ||
     (decide (0 < r0) && decide (f r0 < 0) && decide (0 < f (r0 + step))) ||
     (decide (0 < r0 + step) && decide (f (r0 + step) < 0) && decide (0 < f (r0 + 2 * step))))

lemma cubic_no_root_of_checkCubic3 {A B C D r0 step n : ℤ}
    (hstep : 0 < step) (hn_pos : 0 < n) (hcong : step ∣ (n - r0))
    (h : checkCubic3 A B C D r0 step = true) :
    A * n ^ 3 + B * n ^ 2 + C * n + D ≠ 0 := by
  unfold checkCubic3 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, (⟨⟨hr, hneg⟩, hpos⟩ | ⟨⟨hr, hneg⟩, hpos⟩) | ⟨⟨hr, hneg⟩, hpos⟩⟩
  · have hcong' : step ∣ (n - (r0 - step)) := by
      rcases hcong with ⟨q, hq⟩; exact ⟨q + 1, by linarith⟩
    have hpos' : 0 < A * ((r0 - step) + step) ^ 3 + B * ((r0 - step) + step) ^ 2 + C * ((r0 - step) + step) + D := by
      simpa [sub_add_cancel] using hpos
    exact cubic_no_root_of_bracket A B C D (r0 - step) step hA hB hC hD hr hstep hneg hpos' n hn_pos hcong'
  · exact cubic_no_root_of_bracket A B C D r0 step hA hB hC hD hr hstep hneg hpos n hn_pos hcong
  · have hcong' : step ∣ (n - (r0 + step)) := by
      rcases hcong with ⟨q, hq⟩; exact ⟨q - 1, by linarith⟩
    have hpos' : 0 < A * ((r0 + step) + step) ^ 3 + B * ((r0 + step) + step) ^ 2 + C * ((r0 + step) + step) + D := by
      simpa [show (r0 + step) + step = r0 + 2 * step by ring] using hpos
    exact cubic_no_root_of_bracket A B C D (r0 + step) step hA hB hC hD hr hstep hneg hpos' n hn_pos hcong'

/-! ### Part 4A: `m = 0` (`n = 4 + 2k` even, `k >= 1`) -/

private def C0_2 (n : ℤ) : ℤ := 42 * n ^ 3 - 868 * n ^ 2 + 69769 * n + 380688
private def E0_4 (n : ℤ) : ℤ := 3754249905 * n ^ 2 + 54088450080 * n + 144187207920

private def checkM0Small (i : ℕ) : Bool :=
  let n : ℕ := 6 + 2 * i
  let c2 : ℕ := (42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2
  let e4 : ℕ := 3754249905 * n ^ 2 + 54088450080 * n + 144187207920
  checkNotSqNat ((c2 * c2 - e4) / 4) (c2 / 2)

private def checkM0Div (i : ℕ) : Bool :=
  let d : ℤ := 2 * ((i : ℤ) + 1)
  let A : ℤ := 84 * d
  let B : ℤ := -1736 * d - 3754249905
  let C : ℤ := 139538 * d - 54088450080
  let D : ℤ := 761376 * d - 144187207920 - d * d
  let approx : ℤ := (3754249905 + 1736 * d) / (84 * d) + 14
  let r0 : ℤ := 6 + 2 * ((max approx 6 - 6) / 2)
  checkCubic3 A B C D r0 2

private lemma m0_small_0 : checkRange checkM0Small 0 1000 = true := by decide
private lemma m0_small_1 : checkRange checkM0Small 1000 1000 = true := by decide
private lemma m0_small_2 : checkRange checkM0Small 2000 1000 = true := by decide
private lemma m0_small_3 : checkRange checkM0Small 3000 1000 = true := by decide
private lemma m0_small_4 : checkRange checkM0Small 4000 1000 = true := by decide

private lemma m0_div_0 : checkRange checkM0Div 0 1000 = true := by decide
private lemma m0_div_1 : checkRange checkM0Div 1000 1000 = true := by decide
private lemma m0_div_2 : checkRange checkM0Div 2000 1000 = true := by decide
private lemma m0_div_3 : checkRange checkM0Div 3000 1000 = true := by decide
private lemma m0_div_4 : checkRange checkM0Div 4000 600 = true := by decide

theorem four_m0_irrational (k : ℕ) (hk : 1 ≤ k) :
    HasIrrationalEigenvalue (fourFamilyPartition k 0) := by
  apply four_irrational_of_alt_disc hk
  set n : ℕ := 4 + 2 * k + 0
  have hfac : 4 * D_fourAlt (n : ℤ) (k : ℤ) = ((n : ℤ) - 4) ^ 2 * ((C0_2 (n : ℤ)) ^ 2 - E0_4 (n : ℤ)) := by
    have hk2 : 2 * (k : ℤ) = (n : ℤ) - 4 := by dsimp only [n]; omega
    unfold D_fourAlt C0_2 E0_4
    have h1 : 4 * ((1323 * ((n : ℤ) - 2) * ((n : ℤ) - 4) * ((n : ℤ) - 5) -
        2 * (k : ℤ) * (6 * (n : ℤ) ^ 3 + 79 * (n : ℤ) ^ 2 - 349 * (n : ℤ) - 336)) ^ 2 +
        60 * (k : ℤ) ^ 2 * (n : ℤ) * ((n : ℤ) + 2) * ((n : ℤ) + 3) * (27 * (n : ℤ) - 112) *
          ((n : ℤ) - 4) * ((n : ℤ) - 5)) =
        4 * (1323 * ((n : ℤ) - 2) * ((n : ℤ) - 4) * ((n : ℤ) - 5) -
          ((n : ℤ) - 4) * (6 * (n : ℤ) ^ 3 + 79 * (n : ℤ) ^ 2 - 349 * (n : ℤ) - 336)) ^ 2 +
        60 * ((n : ℤ) - 4) ^ 2 * (n : ℤ) * ((n : ℤ) + 2) * ((n : ℤ) + 3) * (27 * (n : ℤ) - 112) *
          ((n : ℤ) - 4) * ((n : ℤ) - 5) := by rw [← hk2]; ring
    rw [h1]; ring
  have hC0_even : C0_2 (n : ℤ) % 2 = 0 := by
    unfold C0_2; have hn2 : (n : ℤ) % 2 = 0 := by dsimp only [n]; omega
    omega
  have hE0_mod4 : E0_4 (n : ℤ) % 4 = 0 := by
    unfold E0_4; have hn2 : (n : ℤ) % 2 = 0 := by dsimp only [n]; omega
    have hsq4 : ((n : ℤ) ^ 2) % 4 = 0 := by
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (n : ℤ) = 2 * t := ⟨(n : ℤ) / 2, by omega⟩
      rw [ht]; ring_nf; omega
    omega
  -- Reduce `IsSquare (D_fourAlt n k)` to `IsSquare (((C0_2 n)^2 - E0_4 n) / 4)`!
  rintro ⟨Y0, hY0⟩
  have hne4 : (n : ℤ) - 4 ≠ 0 := by dsimp only [n]; omega
  -- `2 * Y0 = ((n - 4) * y)`? Specifically `(n - 4)^2 ∣ 4 * Y0^2`, so `(n - 4) ∣ 2 * Y0`!
  have h4Y : (2 * Y0) ^ 2 = ((n : ℤ) - 4) ^ 2 * ((C0_2 (n : ℤ)) ^ 2 - E0_4 (n : ℤ)) := by
    have : D_fourAlt (n : ℤ) (k : ℤ) = Y0 * Y0 := hY0
    linarith
  have hdvd : ((n : ℤ) - 4) ∣ (2 * Y0) := by
    have hd2 : ((n : ℤ) - 4) ^ 2 ∣ (2 * Y0) ^ 2 := ⟨(C0_2 (n : ℤ)) ^ 2 - E0_4 (n : ℤ), h4Y⟩
    exact Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0) |>.mp hd2
  rcases hdvd with ⟨z0, hz0⟩
  set z : ℤ := |z0|
  have hz_nn : 0 ≤ z := abs_nonneg z0
  have hz2 : z ^ 2 = (C0_2 (n : ℤ)) ^ 2 - E0_4 (n : ℤ) := by
    have h1 : ((n : ℤ) - 4) ^ 2 * z ^ 2 = ((n : ℤ) - 4) ^ 2 * ((C0_2 (n : ℤ)) ^ 2 - E0_4 (n : ℤ)) := by
      have : z ^ 2 = z0 ^ 2 := by dsimp only [z]; rw [sq_abs]
      rw [this, ← mul_pow, ← hz0, h4Y]
    exact mul_left_cancel₀ (pow_ne_zero 2 hne4) h1
  have hz_even : z % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · exact h
    · exfalso
      have h1 : (z ^ 2) % 4 = 1 := by
        obtain ⟨t, ht⟩ : ∃ t : ℤ, z = 2 * t + 1 := ⟨z / 2, by omega⟩
        rw [ht]; ring_nf; omega
      have h2 : ((C0_2 (n : ℤ)) ^ 2) % 4 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t : ℤ, C0_2 (n : ℤ) = 2 * t := ⟨C0_2 (n : ℤ) / 2, by omega⟩
        rw [ht]; ring_nf; omega
      rw [hz2] at h1; omega
  set y : ℤ := z / 2
  have hy_nn : 0 ≤ y := by omega
  have hy2 : 4 * y ^ 2 = (C0_2 (n : ℤ)) ^ 2 - E0_4 (n : ℤ) := by
    have : z = 2 * y := by omega
    rw [← hz2, this]; ring
  by_cases hsmall : k - 1 < 5000
  · -- Small range (`n = 6 + 2 * (k - 1)`, `k - 1 < 5000`): discharged by `m0_small_0..4`!
    set i := k - 1
    have hchk : checkM0Small i = true := by
      by_cases h0 : i < 1000
      · exact forall_of_checkRange_eq_true _ 0 1000 (by decide) m0_small_0 i (by omega) (by omega)
      · by_cases h1 : i < 2000
        · exact forall_of_checkRange_eq_true _ 1000 1000 (by decide) m0_small_1 i (by omega) (by omega)
        · by_cases h2 : i < 3000
          · exact forall_of_checkRange_eq_true _ 2000 1000 (by decide) m0_small_2 i (by omega) (by omega)
          · by_cases h3 : i < 4000
            · exact forall_of_checkRange_eq_true _ 3000 1000 (by decide) m0_small_3 i (by omega) (by omega)
            · exact forall_of_checkRange_eq_true _ 4000 1000 (by decide) m0_small_4 i (by omega) (by omega)
    have hns := not_isSquare_int_of_checkNotSqNat hchk
    apply hns
    refine ⟨y, ?_⟩
    have hn_eq : n = 6 + 2 * i := by dsimp only [n, i]; omega
    have hc2_ge : 868 * n ^ 2 ≤ 42 * n ^ 3 + 69769 * n + 380688 := by
      have hn6 : 6 ≤ n := by omega
      nlinarith [Nat.pow_le_pow_left hn6 2]
    have hc2_cast : (((42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2 : ℕ) : ℤ) = C0_2 (n : ℤ) := by
      rw [Nat.cast_sub hc2_ge]; unfold C0_2; push_cast; ring
    have he4_cast : ((3754249905 * n ^ 2 + 54088450080 * n + 144187207920 : ℕ) : ℤ) = E0_4 (n : ℤ) := by
      unfold E0_4; push_cast; ring
    have hge_e : 3754249905 * n ^ 2 + 54088450080 * n + 144187207920 ≤
        ((42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2) * ((42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2) := by
      have h1 : (0 : ℤ) ≤ (C0_2 (n : ℤ)) ^ 2 - E0_4 (n : ℤ) := by nlinarith
      rw [← hc2_cast, ← he4_cast, sq] at h1
      exact_mod_cast sub_nonneg.mp h1
    have hdiv_cast : ((((((42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2) *
        ((42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2) -
        (3754249905 * n ^ 2 + 54088450080 * n + 144187207920)) / 4 : ℕ) : ℤ)) = y * y := by
      have hsub_z : (((((42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2) *
          ((42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2) -
          (3754249905 * n ^ 2 + 54088450080 * n + 144187207920) : ℕ) : ℤ)) = 4 * (y * y) := by
        rw [Nat.cast_sub hge_e, Nat.cast_mul, hc2_cast, he4_cast]; linarith
      have hnat : ((42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2) *
          ((42 * n ^ 3 + 69769 * n + 380688) - 868 * n ^ 2) -
          (3754249905 * n ^ 2 + 54088450080 * n + 144187207920) = 4 * (y.toNat * y.toNat) := by
        have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
        exact Nat.cast_injective (R := ℤ) (by rw [hsub_z]; push_cast; rw [hy_eq])
      rw [hnat, Nat.mul_div_right _ (by norm_num)]
      have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
      push_cast; rw [hy_eq]
    rw [← hn_eq]; exact hdiv_cast
  · -- Large range (`n >= 10004`): `d = C0_2(n) - 2*y` is even, `2 <= d <= 9200` (`i = d/2 - 1 < 4600`)!
    have hn_ge : (10004 : ℤ) ≤ (n : ℤ) := by dsimp only [n]; omega
    set d : ℤ := C0_2 (n : ℤ) - 2 * y
    have hE0_pos : 0 < E0_4 (n : ℤ) := by unfold E0_4; positivity
    have hC0_big : 9200 < C0_2 (n : ℤ) := by
      unfold C0_2; have hn2 : (100000000 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hC0_pos : 0 < C0_2 (n : ℤ) := by linarith
    have h9200 : E0_4 (n : ℤ) < 9200 * C0_2 (n : ℤ) := by
      unfold E0_4 C0_2
      have h1 : 9200 * (42 * (n : ℤ) ^ 3 - 868 * (n : ℤ) ^ 2 + 69769 * (n : ℤ) + 380688) -
          (3754249905 * (n : ℤ) ^ 2 + 54088450080 * (n : ℤ) + 144187207920) =
          386400 * (n : ℤ) ^ 3 - 3762235505 * (n : ℤ) ^ 2 - 53446575280 * (n : ℤ) - 140684878320 := by ring
      have h2 : 3762235505 * (n : ℤ) ^ 2 + 53446575280 * (n : ℤ) + 140684878320 < 386400 * (n : ℤ) ^ 3 := by
        have hn2 : (100000000 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
        nlinarith
      linarith
    have hy_pos : 0 < y := by nlinarith
    have hd_prod : d * (2 * C0_2 (n : ℤ) - d) = E0_4 (n : ℤ) := by dsimp only [d]; linarith
    have hd_pos : 0 < d := by nlinarith
    have hd_lt_C : d < C0_2 (n : ℤ) := by dsimp only [d]; linarith
    have hd_even : d % 2 = 0 := by dsimp only [d]; omega
    have hd_le : d ≤ 9200 := by nlinarith
    set idx : ℕ := (d / 2 - 1).toNat
    have hidx_lt : idx < 4600 := by dsimp only [idx]; omega
    have hd_eq : d = 2 * ((idx : ℤ) + 1) := by
      have : (idx : ℤ) = d / 2 - 1 := Int.toNat_of_nonneg (by omega)
      omega
    have hchk : checkM0Div idx = true := by
      by_cases h0 : idx < 1000
      · exact forall_of_checkRange_eq_true _ 0 1000 (by decide) m0_div_0 idx (by omega) (by omega)
      · by_cases h1 : idx < 2000
        · exact forall_of_checkRange_eq_true _ 1000 1000 (by decide) m0_div_1 idx (by omega) (by omega)
        · by_cases h2 : idx < 3000
          · exact forall_of_checkRange_eq_true _ 2000 1000 (by decide) m0_div_2 idx (by omega) (by omega)
          · by_cases h3 : idx < 4000
            · exact forall_of_checkRange_eq_true _ 3000 1000 (by decide) m0_div_3 idx (by omega) (by omega)
            · exact forall_of_checkRange_eq_true _ 4000 600 (by decide) m0_div_4 idx (by omega) (by omega)
    have hcong : (2 : ℤ) ∣ ((n : ℤ) - (6 + 2 * ((max ((3754249905 + 1736 * d) / (84 * d) + 14) 6 - 6) / 2))) := by
      refine ⟨(k : ℤ) - 1 - ((max ((3754249905 + 1736 * d) / (84 * d) + 14) 6 - 6) / 2), ?_⟩
      dsimp only [n]; omega
    have hno := cubic_no_root_of_checkCubic3 (by norm_num : (0 : ℤ) < 2) (by omega : (0 : ℤ) < (n : ℤ)) hcong
      (by simpa [checkM0Div, ← hd_eq] using hchk)
    apply hno
    have hf0 : 2 * d * C0_2 (n : ℤ) - E0_4 (n : ℤ) - d * d = 0 := by linarith
    unfold C0_2 E0_4 at hf0; linarith

/-! ### Part 4B: `m = 1` (`n = 5 + 2k` odd, `k >= 1`) -/

private def C1_2 (n : ℤ) : ℤ := 42 * n ^ 3 - 868 * n ^ 2 + 69013 * n + 523320
private def E1_4 (n : ℤ) : ℤ := 3515377845 * n ^ 2 + 72895547760 * n + 273386836800

private def checkM1Small (i : ℕ) : Bool :=
  let n : ℕ := 7 + 2 * i
  let c2 : ℕ := (42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2
  let e4 : ℕ := 3515377845 * n ^ 2 + 72895547760 * n + 273386836800
  checkNotSqNat ((c2 * c2 - e4) / 4) (c2 / 2)

private def checkM1Div (i : ℕ) : Bool :=
  let d : ℤ := 2 * (i : ℤ) + 1
  let A : ℤ := 84 * d
  let B : ℤ := -1736 * d - 3515377845
  let C : ℤ := 138026 * d - 72895547760
  let D : ℤ := 1046640 * d - 273386836800 - d * d
  let approx : ℤ := (3515377845 + 1736 * d) / (84 * d) + 20
  let r0 : ℤ := 7 + 2 * ((max approx 7 - 7) / 2)
  checkCubic3 A B C D r0 2

private lemma m1_small_0 : checkRange checkM1Small 0 1000 = true := by decide
private lemma m1_small_1 : checkRange checkM1Small 1000 1000 = true := by decide
private lemma m1_small_2 : checkRange checkM1Small 2000 1000 = true := by decide
private lemma m1_small_3 : checkRange checkM1Small 3000 1000 = true := by decide
private lemma m1_small_4 : checkRange checkM1Small 4000 1000 = true := by decide

private lemma m1_div_0 : checkRange checkM1Div 0 1000 = true := by decide
private lemma m1_div_1 : checkRange checkM1Div 1000 1000 = true := by decide
private lemma m1_div_2 : checkRange checkM1Div 2000 1000 = true := by decide
private lemma m1_div_3 : checkRange checkM1Div 3000 1000 = true := by decide
private lemma m1_div_4 : checkRange checkM1Div 4000 400 = true := by decide

theorem four_m1_irrational (k : ℕ) (hk : 1 ≤ k) :
    HasIrrationalEigenvalue (fourFamilyPartition k 1) := by
  apply four_irrational_of_alt_disc hk
  set n : ℕ := 4 + 2 * k + 1
  have hfac : 4 * D_fourAlt (n : ℤ) (k : ℤ) = ((n : ℤ) - 5) ^ 2 * ((C1_2 (n : ℤ)) ^ 2 - E1_4 (n : ℤ)) := by
    have hk2 : 2 * (k : ℤ) = (n : ℤ) - 5 := by dsimp only [n]; omega
    unfold D_fourAlt C1_2 E1_4
    have h1 : 4 * ((1323 * ((n : ℤ) - 2) * ((n : ℤ) - 4) * ((n : ℤ) - 5) -
        2 * (k : ℤ) * (6 * (n : ℤ) ^ 3 + 79 * (n : ℤ) ^ 2 - 349 * (n : ℤ) - 336)) ^ 2 +
        60 * (k : ℤ) ^ 2 * (n : ℤ) * ((n : ℤ) + 2) * ((n : ℤ) + 3) * (27 * (n : ℤ) - 112) *
          ((n : ℤ) - 4) * ((n : ℤ) - 5)) =
        4 * (1323 * ((n : ℤ) - 2) * ((n : ℤ) - 4) * ((n : ℤ) - 5) -
          ((n : ℤ) - 5) * (6 * (n : ℤ) ^ 3 + 79 * (n : ℤ) ^ 2 - 349 * (n : ℤ) - 336)) ^ 2 +
        60 * ((n : ℤ) - 5) ^ 2 * (n : ℤ) * ((n : ℤ) + 2) * ((n : ℤ) + 3) * (27 * (n : ℤ) - 112) *
          ((n : ℤ) - 4) * ((n : ℤ) - 5) := by rw [← hk2]; ring
    rw [h1]; ring
  have hC1_odd : C1_2 (n : ℤ) % 2 = 1 := by
    unfold C1_2; have hn2 : (n : ℤ) % 2 = 1 := by dsimp only [n]; omega
    omega
  have hE1_mod4 : E1_4 (n : ℤ) % 4 = 1 := by
    unfold E1_4
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (n : ℤ) = 2 * t + 1 := ⟨(n : ℤ) / 2, by dsimp only [n]; omega⟩
    rw [ht]; ring_nf; omega
  rintro ⟨Y0, hY0⟩
  have hne5 : (n : ℤ) - 5 ≠ 0 := by dsimp only [n]; omega
  have h4Y : (2 * Y0) ^ 2 = ((n : ℤ) - 5) ^ 2 * ((C1_2 (n : ℤ)) ^ 2 - E1_4 (n : ℤ)) := by
    have : D_fourAlt (n : ℤ) (k : ℤ) = Y0 * Y0 := hY0
    linarith
  have hdvd : ((n : ℤ) - 5) ∣ (2 * Y0) :=
    (Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp ⟨(C1_2 (n : ℤ)) ^ 2 - E1_4 (n : ℤ), h4Y⟩
  rcases hdvd with ⟨z0, hz0⟩
  set z : ℤ := |z0|
  have hz_nn : 0 ≤ z := abs_nonneg z0
  have hz2 : z ^ 2 = (C1_2 (n : ℤ)) ^ 2 - E1_4 (n : ℤ) := by
    have h1 : ((n : ℤ) - 5) ^ 2 * z ^ 2 = ((n : ℤ) - 5) ^ 2 * ((C1_2 (n : ℤ)) ^ 2 - E1_4 (n : ℤ)) := by
      have : z ^ 2 = z0 ^ 2 := by dsimp only [z]; rw [sq_abs]
      rw [this, ← mul_pow, ← hz0, h4Y]
    exact mul_left_cancel₀ (pow_ne_zero 2 hne5) h1
  have hz_even : z % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · exact h
    · exfalso
      have h1 : (z ^ 2) % 4 = 1 := by
        obtain ⟨t, ht⟩ : ∃ t : ℤ, z = 2 * t + 1 := ⟨z / 2, by omega⟩
        rw [ht]; ring_nf; omega
      have h2 : ((C1_2 (n : ℤ)) ^ 2) % 4 = 1 := by
        obtain ⟨t, ht⟩ : ∃ t : ℤ, C1_2 (n : ℤ) = 2 * t + 1 := ⟨C1_2 (n : ℤ) / 2, by omega⟩
        rw [ht]; ring_nf; omega
      rw [hz2] at h1; omega
  set y : ℤ := z / 2
  have hy_nn : 0 ≤ y := by omega
  have hy2 : 4 * y ^ 2 = (C1_2 (n : ℤ)) ^ 2 - E1_4 (n : ℤ) := by
    have : z = 2 * y := by omega
    rw [← hz2, this]; ring
  by_cases hsmall : k - 1 < 5000
  · set i := k - 1
    have hchk : checkM1Small i = true := by
      by_cases h0 : i < 1000
      · exact forall_of_checkRange_eq_true _ 0 1000 (by decide) m1_small_0 i (by omega) (by omega)
      · by_cases h1 : i < 2000
        · exact forall_of_checkRange_eq_true _ 1000 1000 (by decide) m1_small_1 i (by omega) (by omega)
        · by_cases h2 : i < 3000
          · exact forall_of_checkRange_eq_true _ 2000 1000 (by decide) m1_small_2 i (by omega) (by omega)
          · by_cases h3 : i < 4000
            · exact forall_of_checkRange_eq_true _ 3000 1000 (by decide) m1_small_3 i (by omega) (by omega)
            · exact forall_of_checkRange_eq_true _ 4000 1000 (by decide) m1_small_4 i (by omega) (by omega)
    have hns := not_isSquare_int_of_checkNotSqNat hchk
    apply hns
    refine ⟨y, ?_⟩
    have hn_eq : n = 7 + 2 * i := by dsimp only [n, i]; omega
    have hc2_ge : 868 * n ^ 2 ≤ 42 * n ^ 3 + 69013 * n + 523320 := by
      have hn7 : 7 ≤ n := by omega
      nlinarith [Nat.pow_le_pow_left hn7 2]
    have hc2_cast : (((42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2 : ℕ) : ℤ) = C1_2 (n : ℤ) := by
      rw [Nat.cast_sub hc2_ge]; unfold C1_2; push_cast; ring
    have he4_cast : ((3515377845 * n ^ 2 + 72895547760 * n + 273386836800 : ℕ) : ℤ) = E1_4 (n : ℤ) := by
      unfold E1_4; push_cast; ring
    have hge_e : 3515377845 * n ^ 2 + 72895547760 * n + 273386836800 ≤
        ((42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2) * ((42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2) := by
      have h1 : (0 : ℤ) ≤ (C1_2 (n : ℤ)) ^ 2 - E1_4 (n : ℤ) := by nlinarith
      rw [← hc2_cast, ← he4_cast, sq] at h1
      exact_mod_cast sub_nonneg.mp h1
    have hdiv_cast : ((((((42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2) *
        ((42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2) -
        (3515377845 * n ^ 2 + 72895547760 * n + 273386836800)) / 4 : ℕ) : ℤ)) = y * y := by
      have hsub_z : (((((42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2) *
          ((42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2) -
          (3515377845 * n ^ 2 + 72895547760 * n + 273386836800) : ℕ) : ℤ)) = 4 * (y * y) := by
        rw [Nat.cast_sub hge_e, Nat.cast_mul, hc2_cast, he4_cast]; linarith
      have hnat : ((42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2) *
          ((42 * n ^ 3 + 69013 * n + 523320) - 868 * n ^ 2) -
          (3515377845 * n ^ 2 + 72895547760 * n + 273386836800) = 4 * (y.toNat * y.toNat) := by
        have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
        exact Nat.cast_injective (R := ℤ) (by rw [hsub_z]; push_cast; rw [hy_eq])
      rw [hnat, Nat.mul_div_right _ (by norm_num)]
      have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
      push_cast; rw [hy_eq]
    rw [← hn_eq]; exact hdiv_cast
  · have hn_ge : (10005 : ℤ) ≤ (n : ℤ) := by dsimp only [n]; omega
    set d : ℤ := C1_2 (n : ℤ) - 2 * y
    have hE1_pos : 0 < E1_4 (n : ℤ) := by unfold E1_4; positivity
    have hC1_big : 8800 < C1_2 (n : ℤ) := by
      unfold C1_2; have hn2 : (100000000 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hC1_pos : 0 < C1_2 (n : ℤ) := by linarith
    have h8800 : E1_4 (n : ℤ) < 8800 * C1_2 (n : ℤ) := by
      unfold E1_4 C1_2
      have h1 : 8800 * (42 * (n : ℤ) ^ 3 - 868 * (n : ℤ) ^ 2 + 69013 * (n : ℤ) + 523320) -
          (3515377845 * (n : ℤ) ^ 2 + 72895547760 * (n : ℤ) + 273386836800) =
          369600 * (n : ℤ) ^ 3 - 3523016245 * (n : ℤ) ^ 2 - 72288233360 * (n : ℤ) - 268781620800 := by ring
      have h2 : 3523016245 * (n : ℤ) ^ 2 + 72288233360 * (n : ℤ) + 268781620800 < 369600 * (n : ℤ) ^ 3 := by
        have hn2 : (100000000 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
        nlinarith
      linarith
    have hy_pos : 0 < y := by nlinarith
    have hd_prod : d * (2 * C1_2 (n : ℤ) - d) = E1_4 (n : ℤ) := by dsimp only [d]; linarith
    have hd_pos : 0 < d := by nlinarith
    have hd_lt_C : d < C1_2 (n : ℤ) := by dsimp only [d]; linarith
    have hd_odd : d % 2 = 1 := by dsimp only [d]; omega
    have hd_lt8800 : d < 8800 := by nlinarith
    have hd_le : d ≤ 8799 := by omega
    set idx : ℕ := ((d - 1) / 2).toNat
    have hidx_lt : idx < 4400 := by dsimp only [idx]; omega
    have hd_eq : d = 2 * (idx : ℤ) + 1 := by
      have : (idx : ℤ) = (d - 1) / 2 := Int.toNat_of_nonneg (by omega)
      omega
    have hchk : checkM1Div idx = true := by
      by_cases h0 : idx < 1000
      · exact forall_of_checkRange_eq_true _ 0 1000 (by decide) m1_div_0 idx (by omega) (by omega)
      · by_cases h1 : idx < 2000
        · exact forall_of_checkRange_eq_true _ 1000 1000 (by decide) m1_div_1 idx (by omega) (by omega)
        · by_cases h2 : idx < 3000
          · exact forall_of_checkRange_eq_true _ 2000 1000 (by decide) m1_div_2 idx (by omega) (by omega)
          · by_cases h3 : idx < 4000
            · exact forall_of_checkRange_eq_true _ 3000 1000 (by decide) m1_div_3 idx (by omega) (by omega)
            · exact forall_of_checkRange_eq_true _ 4000 400 (by decide) m1_div_4 idx (by omega) (by omega)
    have hcong : (2 : ℤ) ∣ ((n : ℤ) - (7 + 2 * ((max ((3515377845 + 1736 * d) / (84 * d) + 20) 7 - 7) / 2))) := by
      refine ⟨(k : ℤ) - 1 - ((max ((3515377845 + 1736 * d) / (84 * d) + 20) 7 - 7) / 2), ?_⟩
      dsimp only [n]; omega
    have hno := cubic_no_root_of_checkCubic3 (by norm_num : (0 : ℤ) < 2) (by omega : (0 : ℤ) < (n : ℤ)) hcong
      (by simpa [checkM1Div, ← hd_eq] using hchk)
    apply hno
    have hf0 : 2 * d * C1_2 (n : ℤ) - E1_4 (n : ℤ) - d * d = 0 := by linarith
    unfold C1_2 E1_4 at hf0; linarith

/-! ### Part 4C: Affine Ray `(k, m) = (3t, 8t)` (`n = 14t + 4`, `t >= 1`) -/

private def H_aff_2 (n : ℤ) : ℤ := 42 * n ^ 3 - 1876 * n ^ 2 + 401065 * n + 11808328
private def E_aff_4 (n : ℤ) : ℤ := 113989510705 * n ^ 2 + 9477122461520 * n + 139432714897840

private def checkAffSmall (i : ℕ) : Bool :=
  let n : ℕ := 18 + 14 * i
  let c2 : ℕ := (42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2
  let e4 : ℕ := 113989510705 * n ^ 2 + 9477122461520 * n + 139432714897840
  checkNotSqNat ((c2 * c2 - e4) / 4) (c2 / 2)

private def checkAffDiv (i : ℕ) : Bool :=
  let d : ℤ := 2 * ((i : ℤ) + 1)
  let A : ℤ := 84 * d
  let B : ℤ := -3752 * d - 113989510705
  let C : ℤ := 802130 * d - 9477122461520
  let D : ℤ := 23616656 * d - 139432714897840 - d * d
  let approx : ℤ := (113989510705 + 3752 * d) / (84 * d) + 83
  let r0 : ℤ := 18 + 14 * ((max approx 18 - 18) / 14)
  checkCubic3 A B C D r0 14

private lemma aff_small_0 : checkRange checkAffSmall 0 1000 = true := by decide
private lemma aff_small_1 : checkRange checkAffSmall 1000 1000 = true := by decide
private lemma aff_small_2 : checkRange checkAffSmall 2000 1000 = true := by decide
private lemma aff_small_3 : checkRange checkAffSmall 3000 1000 = true := by decide
private lemma aff_small_4 : checkRange checkAffSmall 4000 1000 = true := by decide
private lemma aff_small_5 : checkRange checkAffSmall 5000 1000 = true := by decide
private lemma aff_small_6 : checkRange checkAffSmall 6000 1000 = true := by decide
private lemma aff_small_7 : checkRange checkAffSmall 7000 1000 = true := by decide
private lemma aff_small_8 : checkRange checkAffSmall 8000 1000 = true := by decide
private lemma aff_small_9 : checkRange checkAffSmall 9000 1000 = true := by decide

private lemma aff_div_0 : checkRange checkAffDiv 0 1000 = true := by decide
private lemma aff_div_1 : checkRange checkAffDiv 1000 1000 = true := by decide
private lemma aff_div_2 : checkRange checkAffDiv 2000 1000 = true := by decide
private lemma aff_div_3 : checkRange checkAffDiv 3000 1000 = true := by decide
private lemma aff_div_4 : checkRange checkAffDiv 4000 1000 = true := by decide
private lemma aff_div_5 : checkRange checkAffDiv 5000 1000 = true := by decide
private lemma aff_div_6 : checkRange checkAffDiv 6000 1000 = true := by decide
private lemma aff_div_7 : checkRange checkAffDiv 7000 1000 = true := by decide
private lemma aff_div_8 : checkRange checkAffDiv 8000 1000 = true := by decide
private lemma aff_div_9 : checkRange checkAffDiv 9000 1000 = true := by decide

theorem four_affine_irrational (t : ℕ) (ht : 1 ≤ t) :
    HasIrrationalEigenvalue (fourFamilyPartition (3 * t) (8 * t)) := by
  apply four_irrational_of_alt_disc (by omega)
  set n : ℕ := 4 + 2 * (3 * t) + 8 * t
  have hn_t : (n : ℤ) = 14 * (t : ℤ) + 4 := by dsimp only [n]; omega
  have hfac : 4 * D_fourAlt (n : ℤ) ((3 * t : ℕ) : ℤ) =
      (6 * (t : ℤ)) ^ 2 * ((H_aff_2 (n : ℤ)) ^ 2 - E_aff_4 (n : ℤ)) := by
    unfold D_fourAlt H_aff_2 E_aff_4; push_cast; rw [hn_t]; ring
  have hH_even : H_aff_2 (n : ℤ) % 2 = 0 := by unfold H_aff_2; rw [hn_t]; ring_nf; omega
  have hE_mod4 : E_aff_4 (n : ℤ) % 4 = 0 := by unfold E_aff_4; rw [hn_t]; ring_nf; omega
  rintro ⟨Y0, hY0⟩
  have hne6t : 6 * (t : ℤ) ≠ 0 := by omega
  have h4Y : (2 * Y0) ^ 2 = (6 * (t : ℤ)) ^ 2 * ((H_aff_2 (n : ℤ)) ^ 2 - E_aff_4 (n : ℤ)) := by
    have : D_fourAlt (n : ℤ) ((3 * t : ℕ) : ℤ) = Y0 * Y0 := hY0
    linarith
  have hdvd : (6 * (t : ℤ)) ∣ (2 * Y0) :=
    (Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp ⟨(H_aff_2 (n : ℤ)) ^ 2 - E_aff_4 (n : ℤ), h4Y⟩
  rcases hdvd with ⟨z0, hz0⟩
  set z : ℤ := |z0|
  have hz_nn : 0 ≤ z := abs_nonneg z0
  have hz2 : z ^ 2 = (H_aff_2 (n : ℤ)) ^ 2 - E_aff_4 (n : ℤ) := by
    have h1 : (6 * (t : ℤ)) ^ 2 * z ^ 2 = (6 * (t : ℤ)) ^ 2 * ((H_aff_2 (n : ℤ)) ^ 2 - E_aff_4 (n : ℤ)) := by
      have : z ^ 2 = z0 ^ 2 := by dsimp only [z]; rw [sq_abs]
      rw [this, ← mul_pow, ← hz0, h4Y]
    exact mul_left_cancel₀ (pow_ne_zero 2 hne6t) h1
  have hz_even : z % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · exact h
    · exfalso
      have h1 : (z ^ 2) % 4 = 1 := by
        obtain ⟨u, hu⟩ : ∃ u : ℤ, z = 2 * u + 1 := ⟨z / 2, by omega⟩
        rw [hu]; ring_nf; omega
      have h2 : ((H_aff_2 (n : ℤ)) ^ 2) % 4 = 0 := by
        obtain ⟨u, hu⟩ : ∃ u : ℤ, H_aff_2 (n : ℤ) = 2 * u := ⟨H_aff_2 (n : ℤ) / 2, by omega⟩
        rw [hu]; ring_nf; omega
      rw [hz2] at h1; omega
  set y : ℤ := z / 2
  have hy_nn : 0 ≤ y := by omega
  have hy2 : 4 * y ^ 2 = (H_aff_2 (n : ℤ)) ^ 2 - E_aff_4 (n : ℤ) := by
    have : z = 2 * y := by omega
    rw [← hz2, this]; ring
  by_cases hsmall : t - 1 < 10000
  · set i := t - 1
    have hchk : checkAffSmall i = true := by
      by_cases h0 : i < 1000
      · exact forall_of_checkRange_eq_true _ 0 1000 (by decide) aff_small_0 i (by omega) (by omega)
      · by_cases h1 : i < 2000
        · exact forall_of_checkRange_eq_true _ 1000 1000 (by decide) aff_small_1 i (by omega) (by omega)
        · by_cases h2 : i < 3000
          · exact forall_of_checkRange_eq_true _ 2000 1000 (by decide) aff_small_2 i (by omega) (by omega)
          · by_cases h3 : i < 4000
            · exact forall_of_checkRange_eq_true _ 3000 1000 (by decide) aff_small_3 i (by omega) (by omega)
            · by_cases h4 : i < 5000
              · exact forall_of_checkRange_eq_true _ 4000 1000 (by decide) aff_small_4 i (by omega) (by omega)
              · by_cases h5 : i < 6000
                · exact forall_of_checkRange_eq_true _ 5000 1000 (by decide) aff_small_5 i (by omega) (by omega)
                · by_cases h6 : i < 7000
                  · exact forall_of_checkRange_eq_true _ 6000 1000 (by decide) aff_small_6 i (by omega) (by omega)
                  · by_cases h7 : i < 8000
                    · exact forall_of_checkRange_eq_true _ 7000 1000 (by decide) aff_small_7 i (by omega) (by omega)
                    · by_cases h8 : i < 9000
                      · exact forall_of_checkRange_eq_true _ 8000 1000 (by decide) aff_small_8 i (by omega) (by omega)
                      · exact forall_of_checkRange_eq_true _ 9000 1000 (by decide) aff_small_9 i (by omega) (by omega)
    have hns := not_isSquare_int_of_checkNotSqNat hchk
    apply hns
    refine ⟨y, ?_⟩
    have hn_eq : n = 18 + 14 * i := by dsimp only [n, i]; omega
    have hc2_ge : 1876 * n ^ 2 ≤ 42 * n ^ 3 + 401065 * n + 11808328 := by
      have hn18 : 18 ≤ n := by omega
      by_cases h45 : 45 ≤ n
      · nlinarith [Nat.pow_le_pow_left h45 2]
      · interval_cases n <;> omega
    have hc2_cast : (((42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2 : ℕ) : ℤ) = H_aff_2 (n : ℤ) := by
      rw [Nat.cast_sub hc2_ge]; unfold H_aff_2; push_cast; ring
    have he4_cast : ((113989510705 * n ^ 2 + 9477122461520 * n + 139432714897840 : ℕ) : ℤ) = E_aff_4 (n : ℤ) := by
      unfold E_aff_4; push_cast; ring
    have hge_e : 113989510705 * n ^ 2 + 9477122461520 * n + 139432714897840 ≤
        ((42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2) *
        ((42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2) := by
      have h1 : (0 : ℤ) ≤ (H_aff_2 (n : ℤ)) ^ 2 - E_aff_4 (n : ℤ) := by nlinarith
      rw [← hc2_cast, ← he4_cast, sq] at h1
      exact_mod_cast sub_nonneg.mp h1
    have hdiv_cast : ((((((42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2) *
        ((42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2) -
        (113989510705 * n ^ 2 + 9477122461520 * n + 139432714897840)) / 4 : ℕ) : ℤ)) = y * y := by
      have hsub_z : (((((42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2) *
          ((42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2) -
          (113989510705 * n ^ 2 + 9477122461520 * n + 139432714897840) : ℕ) : ℤ)) = 4 * (y * y) := by
        rw [Nat.cast_sub hge_e, Nat.cast_mul, hc2_cast, he4_cast]; linarith
      have hnat : ((42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2) *
          ((42 * n ^ 3 + 401065 * n + 11808328) - 1876 * n ^ 2) -
          (113989510705 * n ^ 2 + 9477122461520 * n + 139432714897840) = 4 * (y.toNat * y.toNat) := by
        have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
        exact Nat.cast_injective (R := ℤ) (by rw [hsub_z]; push_cast; rw [hy_eq])
      rw [hnat, Nat.mul_div_right _ (by norm_num)]
      have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
      push_cast; rw [hy_eq]
    rw [← hn_eq]; exact hdiv_cast
  · have hn_ge : (140018 : ℤ) ≤ (n : ℤ) := by dsimp only [n]; omega
    set d : ℤ := H_aff_2 (n : ℤ) - 2 * y
    have hE_pos : 0 < E_aff_4 (n : ℤ) := by unfold E_aff_4; positivity
    have hH_big : 20000 < H_aff_2 (n : ℤ) := by
      unfold H_aff_2; have hn2 : (19600000000 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hH_pos : 0 < H_aff_2 (n : ℤ) := by linarith
    have h20000 : E_aff_4 (n : ℤ) < 20000 * H_aff_2 (n : ℤ) := by
      unfold E_aff_4 H_aff_2
      have h1 : 20000 * (42 * (n : ℤ) ^ 3 - 1876 * (n : ℤ) ^ 2 + 401065 * (n : ℤ) + 11808328) -
          (113989510705 * (n : ℤ) ^ 2 + 9477122461520 * (n : ℤ) + 139432714897840) =
          840000 * (n : ℤ) ^ 3 - 114027030705 * (n : ℤ) ^ 2 - 9469101161520 * (n : ℤ) - 139196548337840 := by ring
      have h2 : 114027030705 * (n : ℤ) ^ 2 + 9469101161520 * (n : ℤ) + 139196548337840 < 840000 * (n : ℤ) ^ 3 := by
        have hn2 : (19600000000 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
        nlinarith
      linarith
    have hy_pos : 0 < y := by nlinarith
    have hd_prod : d * (2 * H_aff_2 (n : ℤ) - d) = E_aff_4 (n : ℤ) := by dsimp only [d]; linarith
    have hd_pos : 0 < d := by nlinarith
    have hd_lt_H : d < H_aff_2 (n : ℤ) := by dsimp only [d]; linarith
    have hd_even : d % 2 = 0 := by dsimp only [d]; omega
    have hd_le : d ≤ 20000 := by nlinarith
    set idx : ℕ := (d / 2 - 1).toNat
    have hidx_lt : idx < 10000 := by dsimp only [idx]; omega
    have hd_eq : d = 2 * ((idx : ℤ) + 1) := by
      have : (idx : ℤ) = d / 2 - 1 := Int.toNat_of_nonneg (by omega)
      omega
    have hchk : checkAffDiv idx = true := by
      by_cases h0 : idx < 1000
      · exact forall_of_checkRange_eq_true _ 0 1000 (by decide) aff_div_0 idx (by omega) (by omega)
      · by_cases h1 : idx < 2000
        · exact forall_of_checkRange_eq_true _ 1000 1000 (by decide) aff_div_1 idx (by omega) (by omega)
        · by_cases h2 : idx < 3000
          · exact forall_of_checkRange_eq_true _ 2000 1000 (by decide) aff_div_2 idx (by omega) (by omega)
          · by_cases h3 : idx < 4000
            · exact forall_of_checkRange_eq_true _ 3000 1000 (by decide) aff_div_3 idx (by omega) (by omega)
            · by_cases h4 : idx < 5000
              · exact forall_of_checkRange_eq_true _ 4000 1000 (by decide) aff_div_4 idx (by omega) (by omega)
              · by_cases h5 : idx < 6000
                · exact forall_of_checkRange_eq_true _ 5000 1000 (by decide) aff_div_5 idx (by omega) (by omega)
                · by_cases h6 : idx < 7000
                  · exact forall_of_checkRange_eq_true _ 6000 1000 (by decide) aff_div_6 idx (by omega) (by omega)
                  · by_cases h7 : idx < 8000
                    · exact forall_of_checkRange_eq_true _ 7000 1000 (by decide) aff_div_7 idx (by omega) (by omega)
                    · by_cases h8 : idx < 9000
                      · exact forall_of_checkRange_eq_true _ 8000 1000 (by decide) aff_div_8 idx (by omega) (by omega)
                      · exact forall_of_checkRange_eq_true _ 9000 1000 (by decide) aff_div_9 idx (by omega) (by omega)
    have hchk' : checkCubic3 (84 * d) (-3752 * d - 113989510705) (802130 * d - 9477122461520)
        (23616656 * d - 139432714897840 - d * d)
        (18 + 14 * ((max ((113989510705 + 3752 * d) / (84 * d) + 83) 18 - 18) / 14)) 14 = true := by
      unfold checkAffDiv at hchk
      dsimp only at hchk
      rwa [← hd_eq] at hchk
    have hcong : (14 : ℤ) ∣ ((n : ℤ) - (18 + 14 * ((max ((113989510705 + 3752 * d) / (84 * d) + 83) 18 - 18) / 14))) := by
      refine ⟨(t : ℤ) - 1 - ((max ((113989510705 + 3752 * d) / (84 * d) + 83) 18 - 18) / 14), ?_⟩
      omega
    have hno := cubic_no_root_of_checkCubic3 (by norm_num : (0 : ℤ) < 14) (by omega : (0 : ℤ) < (n : ℤ)) hcong hchk'
    apply hno
    have hf0 : 2 * d * H_aff_2 (n : ℤ) - E_aff_4 (n : ℤ) - d * d = 0 := by rw [← hd_prod]; ring
    rw [← hf0]; unfold H_aff_2 E_aff_4; ring

end CubicSplitChecks

/-! ## Section 5: Main Export of Theorem 3 (`thm:four`) -/

/-- **Theorem 3 (`paper.tex` Theorem `thm:four`)**:
For `lambda = (4, 2^k, 1^m)` (`n = 4 + 2k + m`, `k >= 1`, `m >= 0`),
`nu_{(4, 2^k, 1^m)}` has an irrational eigenvalue:
(a) for every `k >= 1` when `m ∈ {0, 1}`;
(b) for all sufficiently large `k` at each fixed `m >= 0`, with explicit effective threshold
    `fixedMThreshold m`;
(c) along the affine ray `(k, m) = (3t, 8t)` for every `t >= 1`. -/
theorem theorem_3_four_irrational :
    (∀ k : ℕ, 1 ≤ k → HasIrrationalEigenvalue (fourFamilyPartition k 0) ∧
      HasIrrationalEigenvalue (fourFamilyPartition k 1)) ∧
    (∀ m : ℕ, ∀ k : ℕ, 1 ≤ k → fixedMThreshold m ≤ 4 + 2 * k + m →
      HasIrrationalEigenvalue (fourFamilyPartition k m)) ∧
    (∀ t : ℕ, 1 ≤ t → HasIrrationalEigenvalue (fourFamilyPartition (3 * t) (8 * t))) :=
  ⟨fun k hk => ⟨four_m0_irrational k hk, four_m1_irrational k hk⟩,
   four_fixed_m_eventually_irrational,
   four_affine_irrational⟩

end RSWShuffling
