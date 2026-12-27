module

public import BehrendGogMagog.MagogPaths
public import BehrendGogMagog.WeightedAveraging
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Magog Constant-Term / Iterated-Residue Formula (Eq. (2.5) of `paper.tex`)

This file completes the Magog side of the proof (Section 2.2 of `paper.tex`):
1. Universal Lagrange leading-coefficient vanishing (`lagrange_sum_eq_zero`) and the
   inductive step (`littlewood_lagrange_step`).
2. Classical Littlewood antisymmetrization identity (`littlewood_antisym_identity`,
   Zeilberger Subsublemma 1.1.3) in `RatField k`.
3. Power-series expansion of `∏_{i} (1 - ∏_{j ≥ i} X_j)⁻¹` (`mvPolyToPS_tailProdPoly_inv`)
   and determinant-column coefficient extraction (`coeff_polyDf_mul_inv_one_sub`).
4. `S_k`-averaging via `iterRes_wbPerm_of_regular` and `Matrix.det_vandermonde`, proving
   `magog_pentagon_eq_iterRes` (eq. (2.5) / Section 3 of `paper.tex`).
-/

open scoped BigOperators
open MvPolynomial

namespace BehrendGogMagog

/-! ## Part 1: Universal Lagrange Interpolation Identity and Littlewood Identity -/

/-- Universal Lagrange leading-coefficient vanishing: for any field `K`, any nonempty `S : Finset K`,
and any polynomial `P : Polynomial K` with `P.natDegree + 1 < S.card`,
`∑ a ∈ S, P.eval a / ∏ b ∈ S.erase a, (a - b) = 0`. -/
lemma lagrange_sum_eq_zero {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) (hS : 1 ≤ S.card) (P : Polynomial K) (hdeg : P.natDegree + 1 < S.card) :
    ∑ a ∈ S, P.eval a / (∏ b ∈ S.erase a, (a - b)) = 0 := by
  let L : Polynomial K :=
    ∑ a ∈ S, Polynomial.C (P.eval a / (∏ b ∈ S.erase a, (a - b))) *
      ∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b)
  have hL_eval : ∀ x ∈ S, L.eval x = P.eval x := by
    intro x hx
    dsimp only [L]
    rw [Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single x]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod_eq : (∏ b ∈ S.erase x, (Polynomial.X - Polynomial.C b).eval x) =
          ∏ b ∈ S.erase x, (x - b) :=
        Finset.prod_congr rfl fun b _ => by simp
      rw [hprod_eq]
      have hnz : (∏ b ∈ S.erase x, (x - b)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm
      exact div_mul_cancel₀ _ hnz
    · intro a ha hax
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hx_mem : x ∈ S.erase a := Finset.mem_erase.mpr ⟨hax.symm, hx⟩
      have hzero : (∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b).eval x) = 0 :=
        Finset.prod_eq_zero hx_mem (by simp)
      rw [hzero, mul_zero]
    · intro hnot; exact absurd hx hnot
  have hL_deg : L.natDegree ≤ S.card - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le S _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun a ha => ?_⟩
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    have hmon : ∀ b ∈ S.erase a, (Polynomial.X - Polynomial.C b).Monic := fun b _ =>
      Polynomial.monic_X_sub_C b
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem ha]
    exact le_rfl
  have hLP : L = P := by
    by_contra hne
    have hsub_ne : L - P ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (L - P).natDegree ≤ S.card - 1 :=
      le_trans (Polynomial.natDegree_sub_le L P) (max_le hL_deg (by omega))
    have hsub_roots : S.val ⊆ (L - P).roots := by
      intro x hx
      have hxS : x ∈ S := hx
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub, hL_eval x hxS, sub_self]
    have hcard_le : S.card ≤ (L - P).roots.card := by
      have hnd : S.val.Nodup := S.nodup
      exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub_roots)
    have hroots_deg : (L - P).roots.card ≤ (L - P).natDegree := Polynomial.card_roots' (L - P)
    omega
  have hcoeff := congrArg (fun Q : Polynomial K => Q.coeff (S.card - 1)) hLP
  have hP0 : P.coeff (S.card - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hP0] at hcoeff
  rw [← hcoeff]
  dsimp only [L]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  have hmon_prod : (∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C b
  have hdeg_prod : (∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b)).natDegree = S.card - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)]
    simp [Finset.card_erase_of_mem ha]
  have hlead : (∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b)).coeff (S.card - 1) = 1 := by
    simpa only [hdeg_prod] using hmon_prod.coeff_natDegree
  rw [hlead, mul_one]

/-- Helper: `ratX i ≠ -1` in `RatField k`. -/
lemma ratX_ne_neg_one {k : ℕ} (i : Fin k) : (ratX i : RatField k) ≠ -1 := by
  intro h
  have hpoly : (X i + 1 : MvPolynomial (Fin k) ℚ) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k) (by
      simp only [map_add, map_one, map_zero]
      change ratX i + 1 = 0
      rw [h]; ring)
  have hev := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) hpoly
  simp only [map_add, eval_X, map_one, map_zero, zero_add] at hev
  norm_num at hev

/-- Helper: `1 + ratX i ≠ 0` in `RatField k`. -/
lemma one_add_ratX_ne_zero {k : ℕ} (i : Fin k) : (1 + ratX i : RatField k) ≠ 0 := by
  intro h
  exact ratX_ne_neg_one i (by linear_combination h)

/-- Helper: `ratX i - ratX j ≠ 0` for `i ≠ j` in `RatField k`. -/
lemma ratX_sub_ne_zero {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    (ratX i - ratX j : RatField k) ≠ 0 :=
  sub_ne_zero.mpr (fun h => hij (ratX_injective h))

/-- Helper: `1 - ∏_{j ∈ s} ratX j ≠ 0` for any nonempty `s : Finset (Fin k)`. -/
lemma one_sub_prod_ratX_ne_zero {k : ℕ} (s : Finset (Fin k)) (hs : s.Nonempty) :
    (1 - ∏ j ∈ s, ratX j : RatField k) ≠ 0 := by
  intro h
  have hpoly : (1 - ∏ j ∈ s, (X j : MvPolynomial (Fin k) ℚ)) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k) (by
      simp only [map_sub, map_one, map_prod, map_zero]; exact h)
  have hev := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) hpoly
  rcases hs with ⟨j0, hj0⟩
  have hprod0 : (∏ j ∈ s, MvPolynomial.eval (fun _ => (0 : ℚ)) (X j : MvPolynomial (Fin k) ℚ)) = 0 :=
    Finset.prod_eq_zero hj0 (by simp)
  simp only [map_sub, map_one, map_prod, map_zero, hprod0, sub_zero] at hev
  norm_num at hev

/-- Inductive Lagrange identity for the Littlewood antisymmetrization step:
`∑ r, (∏_{m ≠ r} x_m) * (1 - x_r) * (∏_{m ≠ r} (1 - x_r x_m)) / (∏_{m ≠ r} (x_m - x_r)) = 1 - ∏_i x_i`. -/
lemma littlewood_lagrange_step (k : ℕ) :
    (∑ r : Fin k,
      (∏ m ∈ Finset.univ.erase r, ratX m) * (1 - ratX r) *
      (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) /
      (∏ m ∈ Finset.univ.erase r, (ratX m - ratX r))) =
    1 - ∏ i : Fin k, ratX i := by
  classical
  cases k with
  | zero => simp
  | succ k' =>
    let imgX : Finset (RatField (k' + 1)) := Finset.univ.image (fun i : Fin (k' + 1) => ratX i)
    let S : Finset (RatField (k' + 1)) := insert 0 (insert (-1) imgX)
    have h0_not_img : (0 : RatField (k' + 1)) ∉ imgX := by
      simp only [imgX, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i; exact ratX_ne_zero i
    have hm1_not_img : (-1 : RatField (k' + 1)) ∉ imgX := by
      simp only [imgX, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i; exact ratX_ne_neg_one i
    have h0_not_m1 : (0 : RatField (k' + 1)) ∉ insert (-1) imgX := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨by norm_num, h0_not_img⟩
    have hScard : S.card = k' + 3 := by
      rw [Finset.card_insert_of_notMem h0_not_m1, Finset.card_insert_of_notMem hm1_not_img,
        Finset.card_image_of_injective _ ratX_injective, Finset.card_univ, Fintype.card_fin]
    let P : Polynomial (RatField (k' + 1)) :=
      ∏ m : Fin (k' + 1), (1 - Polynomial.C (ratX m) * Polynomial.X)
    have hP_deg : P.natDegree ≤ k' + 1 := by
      have hle : ∀ s : Finset (Fin (k' + 1)),
          (∏ m ∈ s, (1 - Polynomial.C (ratX m) * Polynomial.X)).natDegree ≤ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          refine le_trans (Polynomial.natDegree_mul_le) ?_
          have h1 : (1 - Polynomial.C (ratX a) * Polynomial.X).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
          omega
      simpa using hle Finset.univ
    have hlag := lagrange_sum_eq_zero S (by omega) P (by omega)
    -- Split `∑ a ∈ S` into `a = 0`, `a = -1`, and `a ∈ imgX`!
    rw [Finset.sum_insert h0_not_m1, Finset.sum_insert hm1_not_img,
      Finset.sum_image (fun a _ b _ h => ratX_injective h)] at hlag
    -- Compute the `a = 0` term!
    have hterm0 : P.eval 0 / (∏ b ∈ S.erase 0, (0 - b)) =
        ((-1 : RatField (k' + 1)) ^ (k' + 1)) / (∏ m : Fin (k' + 1), ratX m) := by
      have hP0 : P.eval 0 = 1 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero,
          Finset.prod_const_one]
      have her0 : S.erase 0 = insert (-1) imgX := Finset.erase_insert h0_not_m1
      rw [hP0, her0, Finset.prod_insert hm1_not_img,
        Finset.prod_image (fun a _ b _ h => ratX_injective h)]
      have hneg : (∏ m : Fin (k' + 1), ((0 : RatField (k' + 1)) - ratX m)) =
          (-1 : RatField (k' + 1)) ^ (k' + 1) * ∏ m : Fin (k' + 1), ratX m := by
        calc (∏ m : Fin (k' + 1), ((0 : RatField (k' + 1)) - ratX m))
            = ∏ m : Fin (k' + 1), (-1 : RatField (k' + 1)) * ratX m :=
              Finset.prod_congr rfl fun _ _ => by ring
          _ = (∏ _m : Fin (k' + 1), (-1 : RatField (k' + 1))) * ∏ m : Fin (k' + 1), ratX m :=
              Finset.prod_mul_distrib
          _ = _ := by simp
      rw [hneg]
      have h0m1 : (0 : RatField (k' + 1)) - (-1) = 1 := by ring
      rw [h0m1, one_mul]
      have hsq : ((-1 : RatField (k' + 1)) ^ (k' + 1)) * ((-1 : RatField (k' + 1)) ^ (k' + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hnz1 : (-1 : RatField (k' + 1)) ^ (k' + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hnz2 : (∏ m : Fin (k' + 1), ratX m) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => ratX_ne_zero m
      rw [div_eq_div_iff (mul_ne_zero hnz1 hnz2) hnz2]
      calc 1 * (∏ m : Fin (k' + 1), ratX m)
          = (∏ m : Fin (k' + 1), ratX m) * 1 := by ring
        _ = (∏ m : Fin (k' + 1), ratX m) * (((-1 : RatField (k' + 1)) ^ (k' + 1)) * ((-1 : RatField (k' + 1)) ^ (k' + 1))) := by rw [hsq]
        _ = ((-1 : RatField (k' + 1)) ^ (k' + 1)) * (((-1 : RatField (k' + 1)) ^ (k' + 1)) * ∏ m : Fin (k' + 1), ratX m) := by ring
    -- Compute the `a = -1` term!
    have htermm1 : P.eval (-1) / (∏ b ∈ S.erase (-1), (-1 - b)) =
        -((-1 : RatField (k' + 1)) ^ (k' + 1)) := by
      have hPm1 : P.eval (-1) = ∏ m : Fin (k' + 1), (1 + ratX m) := by
        simp only [P, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun m _ => by simp
      have herm1 : S.erase (-1) = insert 0 imgX := by
        ext x
        simp only [S, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hne, rfl | rfl | hx⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr hx
        · rintro (rfl | hx)
          · exact ⟨by norm_num, Or.inl rfl⟩
          · exact ⟨fun h => hm1_not_img (h ▸ hx), Or.inr (Or.inr hx)⟩
      rw [hPm1, herm1, Finset.prod_insert h0_not_img,
        Finset.prod_image (fun a _ b _ h => ratX_injective h)]
      have hneg : (∏ m : Fin (k' + 1), ((-1 : RatField (k' + 1)) - ratX m)) =
          (-1 : RatField (k' + 1)) ^ (k' + 1) * ∏ m : Fin (k' + 1), (1 + ratX m) := by
        calc (∏ m : Fin (k' + 1), ((-1 : RatField (k' + 1)) - ratX m))
            = ∏ m : Fin (k' + 1), (-1 : RatField (k' + 1)) * (1 + ratX m) :=
              Finset.prod_congr rfl fun _ _ => by ring
          _ = (∏ _m : Fin (k' + 1), (-1 : RatField (k' + 1))) * ∏ m : Fin (k' + 1), (1 + ratX m) :=
              Finset.prod_mul_distrib
          _ = _ := by simp
      rw [hneg]
      have hm10 : (-1 : RatField (k' + 1)) - 0 = -1 := by ring
      rw [hm10]
      have hsq : ((-1 : RatField (k' + 1)) ^ (k' + 1)) * ((-1 : RatField (k' + 1)) ^ (k' + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hnz1 : (-1 : RatField (k' + 1)) ^ (k' + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hnz2 : (∏ m : Fin (k' + 1), (1 + ratX m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ => one_add_ratX_ne_zero m
      rw [div_eq_iff (mul_ne_zero (by norm_num) (mul_ne_zero hnz1 hnz2))]
      calc ∏ m : Fin (k' + 1), (1 + ratX m)
          = (∏ m : Fin (k' + 1), (1 + ratX m)) * 1 := (mul_one _).symm
        _ = (∏ m : Fin (k' + 1), (1 + ratX m)) * (((-1 : RatField (k' + 1)) ^ (k' + 1)) * ((-1 : RatField (k' + 1)) ^ (k' + 1))) := by rw [hsq]
        _ = -((-1 : RatField (k' + 1)) ^ (k' + 1)) * (-1 * (((-1 : RatField (k' + 1)) ^ (k' + 1)) * ∏ m : Fin (k' + 1), (1 + ratX m))) := by ring
    -- Compute each `a = ratX r` term!
    have htermr : ∀ r : Fin (k' + 1),
        P.eval (ratX r) / (∏ b ∈ S.erase (ratX r), (ratX r - b)) =
        -((-1 : RatField (k' + 1)) ^ (k' + 1)) *
          ((1 - ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) /
            (ratX r * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r))) := by
      intro r
      have hPr : P.eval (ratX r) =
          (1 - ratX r) * (1 + ratX r) * ∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m) := by
        simp only [P, Polynomial.eval_prod]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        have hself : (1 - Polynomial.C (ratX r) * Polynomial.X).eval (ratX r) =
            (1 - ratX r) * (1 + ratX r) := by simp; ring
        have hrest : ∏ m ∈ Finset.univ.erase r, (1 - Polynomial.C (ratX m) * Polynomial.X).eval (ratX r) =
            ∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m) :=
          Finset.prod_congr rfl fun m _ => by simp; ring
        rw [hself, hrest]
      have herr : S.erase (ratX r) = insert 0 (insert (-1) ((Finset.univ.erase r).image (fun i : Fin (k' + 1) => ratX i))) := by
        ext x
        simp only [S, imgX, Finset.mem_erase, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨hne, rfl | rfl | ⟨m, rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨m, fun h => hne (by rw [h]), rfl⟩)
        · rintro (rfl | rfl | ⟨m, hm, rfl⟩)
          · exact ⟨(ratX_ne_zero r).symm, Or.inl rfl⟩
          · exact ⟨(ratX_ne_neg_one r).symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨fun h => hm (ratX_injective h), Or.inr (Or.inr ⟨m, rfl⟩)⟩
      have h0_not : (0 : RatField (k' + 1)) ∉ insert (-1) ((Finset.univ.erase r).image (fun i : Fin (k' + 1) => ratX i)) := by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_or, not_exists]
        exact ⟨by norm_num, fun m ⟨_, hm⟩ => ratX_ne_zero m hm⟩
      have hm1_not : (-1 : RatField (k' + 1)) ∉ (Finset.univ.erase r).image (fun i : Fin (k' + 1) => ratX i) := by
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
        exact fun m ⟨_, hm⟩ => ratX_ne_neg_one m hm
      rw [hPr, herr, Finset.prod_insert h0_not, Finset.prod_insert hm1_not,
        Finset.prod_image (fun a _ b _ h => ratX_injective h)]
      have hflip : (∏ m ∈ Finset.univ.erase r, (ratX r - ratX m)) =
          (-1 : RatField (k' + 1)) ^ k' * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r) := by
        calc (∏ m ∈ Finset.univ.erase r, (ratX r - ratX m))
            = ∏ m ∈ Finset.univ.erase r, (-1 : RatField (k' + 1)) * (ratX m - ratX r) :=
              Finset.prod_congr rfl fun _ _ => by ring
          _ = (∏ _m ∈ Finset.univ.erase r, (-1 : RatField (k' + 1))) *
              ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r) := Finset.prod_mul_distrib
          _ = _ := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      rw [hflip]
      have hsign_eq : (-1 : RatField (k' + 1)) ^ k' = -((-1 : RatField (k' + 1)) ^ (k' + 1)) := by
        rw [pow_succ]; ring
      have hsq : (-((-1 : RatField (k' + 1)) ^ (k' + 1))) * (-((-1 : RatField (k' + 1)) ^ (k' + 1))) = 1 := by
        rw [neg_mul_neg, ← pow_add, ← two_mul, pow_mul]; norm_num
      have hnz_r : ratX r ≠ 0 := ratX_ne_zero r
      have hnz_1r : (1 + ratX r : RatField (k' + 1)) ≠ 0 := one_add_ratX_ne_zero r
      have hnz_p : (∏ m ∈ Finset.univ.erase r, (ratX m - ratX r)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm => ratX_sub_ne_zero (Finset.mem_erase.mp hm).1
      have hnz_s : (-1 : RatField (k' + 1)) ^ k' ≠ 0 := pow_ne_zero _ (by norm_num)
      have hr0 : ratX r - 0 = ratX r := sub_zero _
      have hr1 : ratX r - (-1) = 1 + ratX r := by ring
      rw [hr0, hr1]
      rw [mul_div_assoc', div_eq_div_iff
        (mul_ne_zero hnz_r (mul_ne_zero hnz_1r (mul_ne_zero hnz_s hnz_p)))
        (mul_ne_zero hnz_r hnz_p)]
      rw [hsign_eq]
      calc (1 - ratX r) * (1 + ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) *
            (ratX r * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r))
          = (1 - ratX r) * (1 + ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) *
            (ratX r * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r)) * 1 := (mul_one _).symm
        _ = (1 - ratX r) * (1 + ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) *
            (ratX r * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r)) *
            ((-((-1 : RatField (k' + 1)) ^ (k' + 1))) * (-((-1 : RatField (k' + 1)) ^ (k' + 1)))) := by rw [hsq]
        _ = -((-1 : RatField (k' + 1)) ^ (k' + 1)) * ((1 - ratX r) * ∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) *
            (ratX r * ((1 + ratX r) * (-((-1 : RatField (k' + 1)) ^ (k' + 1)) *
              ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r)))) := by ring
    rw [hterm0, htermm1] at hlag
    simp_rw [htermr, ← Finset.mul_sum] at hlag
    -- Multiply `hlag` by `(-1)^(k'+1) * ∏ i, ratX i`!
    have hmul := congrArg (fun t => ((-1 : RatField (k' + 1)) ^ (k' + 1) * ∏ i : Fin (k' + 1), ratX i) * t) hlag
    simp only [mul_zero, mul_add] at hmul
    have hsq : ((-1 : RatField (k' + 1)) ^ (k' + 1)) * ((-1 : RatField (k' + 1)) ^ (k' + 1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hnz_prod : (∏ i : Fin (k' + 1), ratX i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ratX_ne_zero i
    have h1 : ((-1 : RatField (k' + 1)) ^ (k' + 1) * ∏ i : Fin (k' + 1), ratX i) *
        ((-1 : RatField (k' + 1)) ^ (k' + 1) / ∏ m : Fin (k' + 1), ratX m) = 1 := by
      calc _ = (((-1 : RatField (k' + 1)) ^ (k' + 1)) * ((-1 : RatField (k' + 1)) ^ (k' + 1))) *
            ((∏ i : Fin (k' + 1), ratX i) / (∏ i : Fin (k' + 1), ratX i)) := by ring
        _ = 1 * 1 := by rw [hsq, div_self hnz_prod]
        _ = 1 := one_mul 1
    have h2 : ((-1 : RatField (k' + 1)) ^ (k' + 1) * ∏ i : Fin (k' + 1), ratX i) *
        (-((-1 : RatField (k' + 1)) ^ (k' + 1))) = -(∏ i : Fin (k' + 1), ratX i) := by
      calc _ = -((((-1 : RatField (k' + 1)) ^ (k' + 1)) * ((-1 : RatField (k' + 1)) ^ (k' + 1))) *
            ∏ i : Fin (k' + 1), ratX i) := by ring
        _ = -(1 * ∏ i : Fin (k' + 1), ratX i) := by rw [hsq]
        _ = -(∏ i : Fin (k' + 1), ratX i) := by rw [one_mul]
    have h3 : ((-1 : RatField (k' + 1)) ^ (k' + 1) * ∏ i : Fin (k' + 1), ratX i) *
        (-((-1 : RatField (k' + 1)) ^ (k' + 1)) *
          ∑ r : Fin (k' + 1), (1 - ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) /
            (ratX r * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r))) =
        -(∑ r : Fin (k' + 1),
          (∏ m ∈ Finset.univ.erase r, ratX m) * (1 - ratX r) *
          (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) /
          (∏ m ∈ Finset.univ.erase r, (ratX m - ratX r))) := by
      have hfactor : ((-1 : RatField (k' + 1)) ^ (k' + 1) * ∏ i : Fin (k' + 1), ratX i) *
          (-((-1 : RatField (k' + 1)) ^ (k' + 1)) *
            ∑ r : Fin (k' + 1), (1 - ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) /
              (ratX r * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r))) =
          -(∑ r : Fin (k' + 1), (∏ i : Fin (k' + 1), ratX i) *
            ((1 - ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) /
              (ratX r * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r)))) := by
        rw [← Finset.mul_sum]
        let S_sum : RatField (k' + 1) :=
          ∑ r : Fin (k' + 1), (1 - ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) /
            (ratX r * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r))
        change ((-1 : RatField (k' + 1)) ^ (k' + 1) * ∏ i : Fin (k' + 1), ratX i) *
            (-((-1 : RatField (k' + 1)) ^ (k' + 1)) * S_sum) =
          -((∏ i : Fin (k' + 1), ratX i) * S_sum)
        calc ((-1 : RatField (k' + 1)) ^ (k' + 1) * ∏ i : Fin (k' + 1), ratX i) *
              (-((-1 : RatField (k' + 1)) ^ (k' + 1)) * S_sum)
            = -((((-1 : RatField (k' + 1)) ^ (k' + 1)) * ((-1 : RatField (k' + 1)) ^ (k' + 1))) *
                ((∏ i : Fin (k' + 1), ratX i) * S_sum)) := by ring
          _ = -((∏ i : Fin (k' + 1), ratX i) * S_sum) := by rw [hsq, one_mul]
      rw [hfactor]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      have hnz_r : ratX r ≠ 0 := ratX_ne_zero r
      have hnz_p : (∏ m ∈ Finset.univ.erase r, (ratX m - ratX r)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm => ratX_sub_ne_zero (Finset.mem_erase.mp hm).1
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hnz_r hnz_p) hnz_p]; ring
    rw [h1, h2, h3] at hmul
    linear_combination -hmul

/-- Rational function `E_k = (∏ x_i^i) / ∏ (1 - ∏_{j ≥ i} x_j)` in `RatField k`. -/
noncomputable def littlewoodE (k : ℕ) : RatField k :=
  (∏ i : Fin k, ratX i ^ i.val) /
  (∏ i : Fin k, (1 - ∏ j ∈ Finset.univ.filter (fun j : Fin k => i ≤ j), ratX j))

/-- Vandermonde product `∏_{i < j} (x_j - x_i)` in `RatField k`. -/
noncomputable def vandermondeRat (k : ℕ) : RatField k :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (ratX j - ratX i)

/-- Symmetric Littlewood denominator `(∏ (1 - x_i)) * ∏_{i < j} (1 - x_i x_j)` in `RatField k`. -/
noncomputable def littlewoodSymDenom (k : ℕ) : RatField k :=
  (∏ i : Fin k, (1 - ratX i)) *
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (1 - ratX i * ratX j)

/-- Helper: permutation `insertZero r : Perm (Fin (k + 1))` sending `0 ↦ r` and `j.succ ↦ r.succAbove j`. -/
def insertZeroPerm {k : ℕ} (r : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  (Fin.cycleRange r).symm

lemma insertZeroPerm_zero {k : ℕ} (r : Fin (k + 1)) : insertZeroPerm r 0 = r := by
  unfold insertZeroPerm
  rw [Equiv.symm_apply_eq]
  simp [Fin.cycleRange_self]

lemma insertZeroPerm_succ {k : ℕ} (r : Fin (k + 1)) (j : Fin k) :
    insertZeroPerm r j.succ = r.succAbove j := by
  unfold insertZeroPerm
  rw [Equiv.symm_apply_eq]
  by_cases h : j.castSucc < r
  · rw [Fin.succAbove_of_castSucc_lt r j h, Fin.cycleRange_of_lt h]
    exact Fin.ext (by simp)
  · have hge : r ≤ j.castSucc := not_lt.mp h
    rw [Fin.succAbove_of_le_castSucc r j hge]
    have hgt : r < j.succ := lt_of_le_of_lt hge Fin.castSucc_lt_succ
    exact (Fin.cycleRange_of_gt hgt).symm

lemma sign_insertZeroPerm {k : ℕ} (r : Fin (k + 1)) :
    (Equiv.Perm.sign (insertZeroPerm r) : ℤ) = (-1 : ℤ) ^ r.val := by
  unfold insertZeroPerm
  change (Equiv.Perm.sign (Fin.cycleRange r)⁻¹ : ℤ) = (-1 : ℤ) ^ r.val
  rw [Equiv.Perm.sign_inv, Fin.sign_cycleRange]; simp

/-- Lift `τ : Perm (Fin k)` to `Perm (Fin (k + 1))` fixing `0` and acting as `τ` on successors. -/
def liftSuccPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun j => (τ j).succ)
  invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
  left_inv i := Fin.cases rfl (fun j => by simp) i
  right_inv i := Fin.cases rfl (fun j => by simp) i

lemma sign_liftSuccPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (liftSuccPerm τ) = Equiv.Perm.sign τ := by
  -- Use `Equiv.Perm.sign_of_subtype` or induction on `τ` via transpositions!
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : liftSuccPerm (1 : Equiv.Perm (Fin k)) = 1 := by
      ext i; refine Fin.cases rfl (fun j => rfl) i
    rw [h1, map_one, map_one]
  | swap_mul σ x y hxy ih =>
    have hmul : liftSuccPerm (Equiv.swap x y * σ) =
        Equiv.swap x.succ y.succ * liftSuccPerm σ := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [liftSuccPerm, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
      · simp only [liftSuccPerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk,
          Fin.cases_succ]
        by_cases h1 : σ j = x
        · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases h2 : σ j = y
          · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (fun h => h1 (Fin.succ_injective _ h))
                (fun h => h2 (Fin.succ_injective _ h))]
    rw [hmul, map_mul, map_mul, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap (fun h => hxy (Fin.succ_injective _ h)), ih]

/-- Bijection `Fin (k + 1) × Perm (Fin k) ≃ Perm (Fin (k + 1))` decomposing `π` by `r = π 0`. -/
def permSuccEquiv (k : ℕ) : Fin (k + 1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k + 1)) where
  toFun p := insertZeroPerm p.1 * liftSuccPerm p.2
  invFun π :=
    let r := π 0
    let σ := (insertZeroPerm r)⁻¹ * π
    have hσ0 : σ 0 = 0 := by
      simp only [σ, Equiv.Perm.mul_apply, r]
      change (insertZeroPerm (π 0)).symm (π 0) = 0
      rw [Equiv.symm_apply_eq]
      exact (insertZeroPerm_zero (π 0)).symm
    have hσ_ne : ∀ j : Fin k, σ j.succ ≠ 0 := fun j h =>
      Fin.succ_ne_zero j (σ.injective (h.trans hσ0.symm))
    have hσinv_ne : ∀ j : Fin k, σ.symm j.succ ≠ 0 := fun j h =>
      Fin.succ_ne_zero j (σ.symm.injective (h.trans ((Equiv.eq_symm_apply σ).mpr hσ0)))
    (r, { toFun := fun j => (σ j.succ).pred (hσ_ne j)
          invFun := fun j => (σ.symm j.succ).pred (hσinv_ne j)
          left_inv := fun j => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
          right_inv := fun j => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply] })
  left_inv p := by
    rcases p with ⟨r, τ⟩
    have hr : (insertZeroPerm r * liftSuccPerm τ) 0 = r := by
      simp [Equiv.Perm.mul_apply, liftSuccPerm, insertZeroPerm_zero]
    apply Prod.ext hr
    ext j
    simp only [inv_mul_cancel_left, hr, Equiv.coe_fn_mk]
    simp [liftSuccPerm]
  right_inv π := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Equiv.Perm.mul_apply, liftSuccPerm, insertZeroPerm_zero]
    · simp only [Equiv.Perm.mul_apply, liftSuccPerm, Equiv.coe_fn_mk, Fin.cases_succ,
        Fin.succ_pred]
      change ((insertZeroPerm (π 0)) ((insertZeroPerm (π 0)).symm (π j.succ))).val = (π j.succ).val
      rw [Equiv.apply_symm_apply]

/-- **Littlewood Antisymmetrization Identity (`littlewood_antisym_identity`, Zeilberger Subsublemma 1.1.3)**:
`∑ π : Perm (Fin k), sign π * π(E_k) = (∏_{i<j} (x_j - x_i)) / ((∏ (1 - x_i)) * ∏_{i<j} (1 - x_i x_j))`. -/
theorem littlewood_antisym_identity : ∀ k : ℕ,
    (∑ π : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign π : ℤ) : RatField k) * wbRatAction (wbPerm π) (littlewoodE k)) =
    vandermondeRat k / littlewoodSymDenom k
  | 0 => by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton]
    simp [littlewoodE, vandermondeRat, littlewoodSymDenom]
  | k + 1 => by
    have ih := littlewood_antisym_identity k
    rw [← Fintype.sum_equiv (permSuccEquiv k) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    -- For each `r : Fin (k + 1)`, evaluate the inner sum over `τ : Perm (Fin k)` via `embedRat r.succAbove`!
    have hinner : ∀ r : Fin (k + 1),
        (∑ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign (permSuccEquiv k (r, τ)) : ℤ) : RatField (k + 1)) *
            wbRatAction (wbPerm (permSuccEquiv k (r, τ))) (littlewoodE (k + 1))) =
        ((-1 : RatField (k + 1)) ^ r.val * (∏ m ∈ Finset.univ.erase r, ratX m) /
          (1 - ∏ i : Fin (k + 1), ratX i)) *
        embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩ (vandermondeRat k / littlewoodSymDenom k) := by
      intro r
      let emb : RatField k →+* RatField (k + 1) := embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩
      have hterm : ∀ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign (permSuccEquiv k (r, τ)) : ℤ) : RatField (k + 1)) *
            wbRatAction (wbPerm (permSuccEquiv k (r, τ))) (littlewoodE (k + 1)) =
          ((-1 : RatField (k + 1)) ^ r.val * (∏ m ∈ Finset.univ.erase r, ratX m) /
            (1 - ∏ i : Fin (k + 1), ratX i)) *
          emb (((Equiv.Perm.sign τ : ℤ) : RatField k) * wbRatAction (wbPerm τ) (littlewoodE k)) := by
        intro τ
        set π := permSuccEquiv k (r, τ)
        have hπ_sign : ((Equiv.Perm.sign π : ℤ) : RatField (k + 1)) =
            (-1 : RatField (k + 1)) ^ r.val * emb ((Equiv.Perm.sign τ : ℤ) : RatField k) := by
          change ((Equiv.Perm.sign (insertZeroPerm r * liftSuccPerm τ) : ℤ) : RatField (k + 1)) = _
          rw [map_mul, Units.val_mul, Int.cast_mul, sign_insertZeroPerm, sign_liftSuccPerm]
          simp [map_intCast]
        have hπ0 : π 0 = r := by simp [π, permSuccEquiv, liftSuccPerm, insertZeroPerm_zero]
        have hπs : ∀ j : Fin k, π j.succ = r.succAbove (τ j) := fun j => by
          simp [π, permSuccEquiv, liftSuccPerm, insertZeroPerm_succ]
        have hact_X : ∀ i : Fin (k + 1), wbRatAction (wbPerm π) (ratX i) = ratX (π i) := fun i => by
          rw [wbRatAction_ratX]; simp [wbPerm, flipExpr]
        have hact_X_k : ∀ j : Fin k, emb (wbRatAction (wbPerm τ) (ratX j)) = ratX (r.succAbove (τ j)) := fun j => by
          rw [wbRatAction_ratX]; simp [wbPerm, flipExpr, emb, embedRat_ratX]
        -- Numerator of `wbRatAction (wbPerm π) (littlewoodE (k + 1))`
        have hnum : wbRatAction (wbPerm π) (∏ i : Fin (k + 1), ratX i ^ i.val) =
            (∏ m ∈ Finset.univ.erase r, ratX m) *
            emb (wbRatAction (wbPerm τ) (∏ j : Fin k, ratX j ^ j.val)) := by
          rw [map_prod, Fin.prod_univ_succ]
          simp only [Fin.val_zero, pow_zero, map_one, one_mul, Fin.val_succ, pow_succ,
            map_mul, map_pow, hact_X, hπs, Finset.prod_mul_distrib, map_prod, hact_X_k]
          rw [mul_comm]
          congr 1
          -- `∏ j : Fin k, ratX (r.succAbove (τ j)) = ∏ m ∈ erase r, ratX m`
          rw [Fintype.prod_equiv τ _ (fun j : Fin k => ratX (r.succAbove j)) (fun _ => rfl)]
          refine Finset.prod_bij (fun j _ => r.succAbove j) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne r j, Finset.mem_univ _⟩
          · intro a _ b _ h; exact Fin.succAbove_right_injective h
          · intro m hm
            rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1 with ⟨j, rfl⟩
            exact ⟨j, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        -- Denominator of `wbRatAction (wbPerm π) (littlewoodE (k + 1))`
        have hden :
            wbRatAction (wbPerm π) (∏ i : Fin (k + 1), (1 - ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i ≤ j), ratX j)) =
            (1 - ∏ i : Fin (k + 1), ratX i) *
            emb (wbRatAction (wbPerm τ) (∏ a : Fin k, (1 - ∏ b ∈ Finset.univ.filter (fun b : Fin k => a ≤ b), ratX b))) := by
          rw [map_prod, Fin.prod_univ_succ]
          congr 1
          · rw [map_sub, map_one, map_prod]
            congr 1
            have hall : Finset.univ.filter (fun j : Fin (k + 1) => (0 : Fin (k + 1)) ≤ j) = Finset.univ := by
              ext j; simp
            rw [hall]
            simp_rw [hact_X]
            exact Fintype.prod_equiv π _ _ (fun _ => rfl)
          · rw [map_prod, map_prod]
            refine Finset.prod_congr rfl fun a _ => ?_
            rw [map_sub, map_one, map_sub, map_one, map_sub, map_one, map_prod, map_prod, map_prod]
            congr 1
            refine Finset.prod_bij (fun j hj => j.pred (by
                intro h0; subst h0
                have hle : a.succ ≤ 0 := (Finset.mem_filter.mp hj).2
                exact Fin.succ_ne_zero a (Fin.le_zero_iff.mp hle))) ?_ ?_ ?_ ?_
            · intro j hj
              have hle : a.succ ≤ j := (Finset.mem_filter.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have h1 : a.val + 1 ≤ j.val := hle
              show a.val ≤ j.val - 1; omega
            · intro x hx y hy h
              have hx' : 0 < x.val := lt_of_lt_of_le (Nat.succ_pos a.val) (Finset.mem_filter.mp hx).2
              have hy' : 0 < y.val := lt_of_lt_of_le (Nat.succ_pos a.val) (Finset.mem_filter.mp hy).2
              have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
            · intro b hb
              have hle : a ≤ b := (Finset.mem_filter.mp hb).2
              exact ⟨b.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_le_succ_iff.mpr hle⟩, by simp⟩
            · intro j hj
              rw [hact_X, hact_X_k, ← hπs, Fin.succ_pred]
        unfold littlewoodE
        rw [hπ_sign, map_mul, map_div₀, map_div₀, map_div₀, hnum, hden, mul_div_mul_comm]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← map_sum, ih]
      rfl
    simp_rw [hinner]
    -- Relate `emb (vandermondeRat k)` and `emb (littlewoodSymDenom k)` to `k + 1`!
    have hV_split : ∀ r : Fin (k + 1),
        vandermondeRat (k + 1) =
        (-1 : RatField (k + 1)) ^ r.val *
        (∏ m ∈ Finset.univ.erase r, (ratX m - ratX r)) *
        embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩ (vandermondeRat k) := by
      intro r
      let emb : RatField k →+* RatField (k + 1) := embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩
      have hsplit :
          (∏ p : Fin (k + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) => p < q), (ratX q - ratX p)) =
          (∏ j : Fin k, if r.succAbove j < r then ratX r - ratX (r.succAbove j) else ratX (r.succAbove j) - ratX r) *
          (∏ a : Fin k, ∏ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
            (ratX (r.succAbove b) - ratX (r.succAbove a))) :=
        prod_pairs_split_one r (fun p q => ratX q - ratX p)
      unfold vandermondeRat
      rw [hsplit]
      have hemb_V : emb (∏ a : Fin k, ∏ b ∈ Finset.univ.filter (fun b : Fin k => a < b), (ratX b - ratX a)) =
          ∏ a : Fin k, ∏ b ∈ Finset.univ.filter (fun b : Fin k => a < b), (ratX (r.succAbove b) - ratX (r.succAbove a)) := by
        simp only [map_prod, map_sub, emb, embedRat_ratX]; rfl
      rw [hemb_V]
      congr 1
      have hsign_prod :
          (∏ j : Fin k, if r.succAbove j < r then ratX r - ratX (r.succAbove j) else ratX (r.succAbove j) - ratX r) =
          (∏ j : Fin k, if r.succAbove j < r then (-1 : RatField (k + 1)) else 1) *
          (∏ j : Fin k, (ratX (r.succAbove j) - ratX r)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsign_prod]
      congr 1
      · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        have hcard_lt : (Finset.univ.filter (fun j : Fin k => r.succAbove j < r)).card = r.val := by
          have hfilt : Finset.univ.filter (fun j : Fin k => r.succAbove j < r) =
              Finset.univ.filter (fun j : Fin k => j.val < r.val) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h : j.castSucc < r
            · rw [Fin.succAbove_of_castSucc_lt r j h]; exact ⟨fun _ => h, fun _ => h⟩
            · have hge : r ≤ j.castSucc := not_lt.mp h
              rw [Fin.succAbove_of_le_castSucc r j hge]
              have h1 : r.val ≤ j.val := hge
              have h2 : ¬ (j.succ < r) := by show ¬ (j.val + 1 < r.val); omega
              have h3 : ¬ (j.val < r.val) := by omega
              simp [h2, h3]
          rw [hfilt]
          have h1 : (Finset.univ.filter (fun j : Fin k => j.val < r.val)).card = (Finset.univ : Finset (Fin r.val)).card := by
            refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
            · intro b _; exact ⟨⟨b.val, by have := r.isLt; have := b.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
          rw [h1, Finset.card_univ, Fintype.card_fin]
        exact hcard_lt
      · refine Finset.prod_bij (fun j _ => r.succAbove j) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne r j, Finset.mem_univ _⟩
        · intro a _ b _ h; exact Fin.succAbove_right_injective h
        · intro m hm
          rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1 with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
    have hS_split : ∀ r : Fin (k + 1),
        littlewoodSymDenom (k + 1) =
        (1 - ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) *
        embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩ (littlewoodSymDenom k) := by
      intro r
      let emb : RatField k →+* RatField (k + 1) := embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩
      unfold littlewoodSymDenom
      rw [map_mul, map_prod, map_prod]
      have hsingle : (∏ i : Fin (k + 1), (1 - ratX i)) =
          (1 - ratX r) * ∏ j : Fin k, emb (1 - ratX j) := by
        rw [Fin.prod_univ_succAbove _ r]
        congr 1; refine Finset.prod_congr rfl fun j _ => by simp [emb, embedRat_ratX]
      have hpair :
          (∏ p : Fin (k + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) => p < q), (1 - ratX p * ratX q)) =
          (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) *
          ∏ a : Fin k, emb (∏ b ∈ Finset.univ.filter (fun b : Fin k => a < b), (1 - ratX a * ratX b)) := by
        rw [prod_pairs_split_one r (fun p q => 1 - ratX p * ratX q)]
        congr 1
        · refine Finset.prod_bij (fun j _ => r.succAbove j) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne r j, Finset.mem_univ _⟩
          · intro a _ b _ h; exact Fin.succAbove_right_injective h
          · intro m hm
            rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1 with ⟨j, rfl⟩
            exact ⟨j, Finset.mem_univ _, rfl⟩
          · intro j _; split_ifs <;> ring
        · refine Finset.prod_congr rfl fun a _ => ?_
          rw [map_prod]
          refine Finset.prod_congr rfl fun b _ => by simp [emb, embedRat_ratX]
      rw [hsingle, hpair]; ring
    -- Combine using `littlewood_lagrange_step (k + 1)`!
    have hV_nz : ∀ r : Fin (k + 1), (∏ m ∈ Finset.univ.erase r, (ratX m - ratX r)) ≠ 0 := fun r =>
      Finset.prod_ne_zero_iff.mpr fun m hm => ratX_sub_ne_zero (Finset.mem_erase.mp hm).1
    have hS_nz : littlewoodSymDenom (k + 1) ≠ 0 := by
      unfold littlewoodSymDenom
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => one_sub_ratX_ne_zero i) ?_
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
      exact (gog_six_pair_factors_ne_zero i j hij).2.2.1
    have hterm_rewrite : ∀ r : Fin (k + 1),
        ((-1 : RatField (k + 1)) ^ r.val * (∏ m ∈ Finset.univ.erase r, ratX m) /
          (1 - ∏ i : Fin (k + 1), ratX i)) *
        embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩ (vandermondeRat k / littlewoodSymDenom k) =
        (vandermondeRat (k + 1) / littlewoodSymDenom (k + 1)) * (1 - ∏ i : Fin (k + 1), ratX i)⁻¹ *
        ((∏ m ∈ Finset.univ.erase r, ratX m) * (1 - ratX r) *
          (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) /
          (∏ m ∈ Finset.univ.erase r, (ratX m - ratX r))) := by
      intro r
      have h1 := hV_split r
      have h2 := hS_split r
      have hnz_er : (1 - ratX r) * (∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) ≠ 0 := by
        refine mul_ne_zero (one_sub_ratX_ne_zero r) (Finset.prod_ne_zero_iff.mpr fun m hm => ?_)
        exact (gog_six_pair_factors_ne_zero r m (Finset.mem_erase.mp hm).1.symm).2.2.1
      have hnz_embS : embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩ (littlewoodSymDenom k) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h2; exact hS_nz h2
      have hnz_1p : (1 - ∏ i : Fin (k + 1), ratX i : RatField (k + 1)) ≠ 0 :=
        one_sub_prod_ratX_ne_zero Finset.univ ⟨0, Finset.mem_univ _⟩
      have hnz_s : (-1 : RatField (k + 1)) ^ r.val ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [map_div₀]
      have hembV : embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩ (vandermondeRat k) =
          vandermondeRat (k + 1) / ((-1 : RatField (k + 1)) ^ r.val * ∏ m ∈ Finset.univ.erase r, (ratX m - ratX r)) :=
        eq_div_of_mul_eq (mul_ne_zero hnz_s (hV_nz r)) (by rw [mul_comm]; exact h1.symm)
      have hembS : embedRat ⟨r.succAbove, Fin.succAbove_right_injective⟩ (littlewoodSymDenom k) =
          littlewoodSymDenom (k + 1) / ((1 - ratX r) * ∏ m ∈ Finset.univ.erase r, (1 - ratX r * ratX m)) :=
        eq_div_of_mul_eq hnz_er (by rw [mul_comm]; exact h2.symm)
      rw [hembV, hembS]
      field_simp [hnz_1p, hnz_s, hV_nz r, hS_nz, hnz_er]
    simp_rw [hterm_rewrite, ← Finset.mul_sum, littlewood_lagrange_step (k + 1)]
    have hnz_1p : (1 - ∏ i : Fin (k + 1), ratX i : RatField (k + 1)) ≠ 0 :=
      one_sub_prod_ratX_ne_zero Finset.univ ⟨0, Finset.mem_univ _⟩
    rw [mul_assoc, inv_mul_cancel₀ hnz_1p, mul_one]

/-- Classical Vandermonde determinant in `RatField k`:
`∑ π, sign π * π(∏ x_i^i) = ∏_{i < j} (x_j - x_i)`. -/
lemma vandermonde_antisym_rat (k : ℕ) :
    (∑ π : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign π : ℤ) : RatField k) * wbRatAction (wbPerm π) (∏ i : Fin k, ratX i ^ i.val)) =
    vandermondeRat k := by
  have hdet := Matrix.det_vandermonde (fun i : Fin k => (ratX i : RatField k))
  rw [Matrix.det_apply] at hdet
  have hlhs : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ) • ∏ i : Fin k, Matrix.vandermonde (fun j : Fin k => (ratX j : RatField k)) (σ i) i) =
      ∑ π : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign π : ℤ) : RatField k) * wbRatAction (wbPerm π) (∏ i : Fin k, ratX i ^ i.val) := by
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.vandermonde_apply, map_prod, map_pow,
      wbRatAction_ratX, wbPerm, flipExpr, Bool.false_eq_true, ↓reduceIte]
  have hrhs : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((ratX j : RatField k) - ratX i)) = vandermondeRat k := by
    unfold vandermondeRat
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j; simp [Finset.mem_Ioi]
  rw [← hlhs, hdet, hrhs]

/-! ## Part 2: Power-Series Expansion of the Littlewood Tail Product and `polyDf` -/

/-- Tail-product polynomial `∏_{i} (1 - ∏_{j ≥ i} X_j)` in `ℚ[x_0, ..., x_{k-1}]`. -/
noncomputable def tailProdPoly (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∏ i : Fin k, (1 - ∏ j ∈ Finset.univ.filter (fun j : Fin k => i ≤ j), X j)

lemma tailProdPoly_cc (k : ℕ) : MvPolynomial.constantCoeff (tailProdPoly k) = 1 := by
  unfold tailProdPoly
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_sub, map_one, map_prod]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin k => i ≤ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  rw [Finset.prod_eq_zero hmem (by simp), sub_zero]

private lemma mvPS_coeff_fn {k : ℕ} (f : (Fin k →₀ ℕ) → ℚ) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (f : MvPowerSeries (Fin k) ℚ) = f d := rfl

private lemma mvPolyToPS_coeff {k : ℕ} (p : MvPolynomial (Fin k) ℚ) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (mvPolyToPS p) = p.coeff d :=
  MvPolynomial.coeff_coe p d

private lemma finsupp_of_fun_apply {k : ℕ} (g : Fin k → ℕ) (i : Fin k) :
    (Finsupp.equivFunOnFinite.symm g) i = g i := rfl

/-- Power-series inverse of `tailProdPoly k`: `[X^e] (tailProdPoly k)⁻¹` is `1` if `e` is weakly
increasing (`i ≤ j → e i ≤ e j`) and `0` otherwise. -/
theorem coeff_inv_tailProdPoly (k : ℕ) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e ((mvPolyToPS (tailProdPoly k))⁻¹) =
      if ∀ i j : Fin k, i ≤ j → e i ≤ e j then 1 else 0 := by
  classical
  -- Define `T s` (`0 ≤ s ≤ k`): indicator of `e i = 0` for `i < s` and weakly increasing on `≥ s`!
  let T (s : ℕ) : MvPowerSeries (Fin k) ℚ :=
    fun d =>
      if (∀ i : Fin k, i.val < s → d i = 0) ∧
         (∀ i j : Fin k, s ≤ i.val → i ≤ j → d i ≤ d j) then 1 else 0
  have hstep : ∀ (s : ℕ) (hs : s < k),
      mvPolyToPS (1 - ∏ j ∈ Finset.univ.filter (fun j : Fin k => (⟨s, hs⟩ : Fin k) ≤ j), X j : MvPolynomial (Fin k) ℚ) * T s =
        T (s + 1) := by
    intro s hs
    let r : Fin k := ⟨s, hs⟩
    let mask : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : Fin k => if r ≤ j then 1 else 0)
    have hprod_mon : (∏ j ∈ Finset.univ.filter (fun j : Fin k => r ≤ j), (X j : MvPolynomial (Fin k) ℚ)) =
        MvPolynomial.monomial mask 1 := by
      have hmon_set : ∀ S : Finset (Fin k),
          (∏ j ∈ S, (X j : MvPolynomial (Fin k) ℚ)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin k => if j ∈ S then 1 else 0) 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          have h0 : Finsupp.equivFunOnFinite.symm (fun j : Fin k => if j ∈ (∅ : Finset (Fin k)) then 1 else 0) = 0 := by
            ext j; simp
          rw [Finset.prod_empty, h0, MvPolynomial.monomial_zero', map_one]
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          congr 2; apply Finsupp.ext; intro j
          simp only [Finsupp.coe_add, Pi.add_apply, finsupp_of_fun_apply]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja, Finsupp.single_eq_of_ne hja]
      rw [hmon_set]
      congr 2; apply Finsupp.ext; intro j; simp [mask]
    have hps_mon : mvPolyToPS (MvPolynomial.monomial mask 1 : MvPolynomial (Fin k) ℚ) =
        MvPowerSeries.monomial mask 1 := by
      ext d
      rw [mvPolyToPS_coeff, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial]
      simp [eq_comm]
    ext d
    rw [map_sub, map_one, hprod_mon, hps_mon, sub_mul, one_mul, map_sub,
      mul_comm (MvPowerSeries.monomial mask 1), MvPowerSeries.coeff_mul_monomial]
    dsimp only [T]
    simp only [mvPS_coeff_fn, mul_one]
    have hmask_le : mask ≤ d ↔ ∀ j : Fin k, r ≤ j → 1 ≤ d j := by
      constructor
      · intro h j hj; have := h j; simp [mask, hj] at this; exact this
      · intro h j; by_cases hj : r ≤ j
        · simp [mask, hj]; exact h j hj
        · simp [mask, hj]
    by_cases hpre : ∀ i : Fin k, i.val < s → d i = 0
    · by_cases hinc : ∀ i j : Fin k, s ≤ i.val → i ≤ j → d i ≤ d j
      · by_cases hdr : d r = 0
        · have hnot : ¬ (mask ≤ d) := fun h => by
            have := hmask_le.mp h r le_rfl; omega
          have hpre' : ∀ i : Fin k, i.val < s + 1 → d i = 0 := fun i hi => by
            by_cases his : i.val < s
            · exact hpre i his
            · have hir : i = r := Fin.ext (by simp [r]; omega)
              rw [hir]; exact hdr
          have hinc' : ∀ i j : Fin k, s + 1 ≤ i.val → i ≤ j → d i ≤ d j :=
            fun i j hi hij => hinc i j (by omega) hij
          rw [ite_eq_left ⟨hpre, hinc⟩, ite_eq_right hnot, ite_eq_left ⟨hpre', hinc'⟩]; ring
        · have hle_m : mask ≤ d := hmask_le.mpr fun j hj => by
            have := hinc r j le_rfl hj; omega
          have hpre_sub : ∀ i : Fin k, i.val < s → (d - mask) i = 0 := fun i hi => by
            have h1 := hpre i hi
            have hnot : ¬ (r ≤ i) := by show ¬ (s ≤ i.val); omega
            simp [mask, hnot, h1]
          have hinc_sub : ∀ i j : Fin k, s ≤ i.val → i ≤ j → (d - mask) i ≤ (d - mask) j := fun i j hi hij => by
            have hri : r ≤ i := hi
            have hrj : r ≤ j := le_trans hri hij
            have h1 := hinc i j hi hij
            simp only [Finsupp.coe_tsub, Pi.sub_apply, mask, finsupp_of_fun_apply, hri, hrj, ↓reduceIte]
            omega
          have hnot_pre' : ¬ (∀ i : Fin k, i.val < s + 1 → d i = 0) := fun h => hdr (h r (by simp [r]))
          rw [ite_eq_left ⟨hpre, hinc⟩, ite_eq_left hle_m, ite_eq_left ⟨hpre_sub, hinc_sub⟩,
            ite_eq_right (fun h => hnot_pre' h.1)]; ring
      · have hnot_pre_inc : ¬ ((∀ i : Fin k, i.val < s + 1 → d i = 0) ∧
            (∀ i j : Fin k, s + 1 ≤ i.val → i ≤ j → d i ≤ d j)) := by
          rintro ⟨hpre', hinc'⟩
          apply hinc; intro i j hi hij
          by_cases his : i.val = s
          · rw [hpre' i (by omega)]; exact Nat.zero_le _
          · exact hinc' i j (by omega) hij
        by_cases hle_m : mask ≤ d
        · have hnot_sub : ¬ (∀ i j : Fin k, s ≤ i.val → i ≤ j → (d - mask) i ≤ (d - mask) j) := by
            intro hsub; apply hinc; intro i j hi hij
            have hri : r ≤ i := hi
            have hrj : r ≤ j := le_trans hri hij
            have h1 := hsub i j hi hij
            have hdi := hmask_le.mp hle_m i hri
            have hdj := hmask_le.mp hle_m j hrj
            simp only [Finsupp.coe_tsub, Pi.sub_apply, mask, finsupp_of_fun_apply, hri, hrj, ↓reduceIte] at h1
            omega
          rw [ite_eq_right (fun h => hinc h.2), ite_eq_left hle_m, ite_eq_right (fun h => hnot_sub h.2),
            ite_eq_right hnot_pre_inc]; ring
        · rw [ite_eq_right (fun h => hinc h.2), ite_eq_right hle_m, ite_eq_right hnot_pre_inc]; ring
    · have hnot_pre' : ¬ (∀ i : Fin k, i.val < s + 1 → d i = 0) := fun h =>
        hpre (fun i hi => h i (by omega))
      by_cases hle_m : mask ≤ d
      · have hnot_sub : ¬ (∀ i : Fin k, i.val < s → (d - mask) i = 0) := by
          intro hsub; apply hpre; intro i hi
          have hnot : ¬ (r ≤ i) := by show ¬ (s ≤ i.val); omega
          have h1 := hsub i hi
          simp only [Finsupp.coe_tsub, Pi.sub_apply, mask, finsupp_of_fun_apply, hnot, ↓reduceIte,
            Nat.sub_zero] at h1
          exact h1
        rw [ite_eq_right (fun h => hpre h.1), ite_eq_left hle_m, ite_eq_right (fun h => hnot_sub h.1),
          ite_eq_right (fun h => hnot_pre' h.1)]; ring
      · rw [ite_eq_right (fun h => hpre h.1), ite_eq_right hle_m, ite_eq_right (fun h => hnot_pre' h.1)]; ring
  -- Induct from `0` to `k`: `mvPolyToPS (tailProdPoly k) * T 0 = T k = 1`!
  have hprod_mul : ∀ (m : ℕ) (hm : m ≤ k),
      mvPolyToPS (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m),
        (1 - ∏ j ∈ Finset.univ.filter (fun j : Fin k => i ≤ j), X j)) * T 0 = T m := by
    intro m
    induction m with
    | zero =>
      intro _; simp
    | succ m ih =>
      intro hm
      have hfilt : Finset.univ.filter (fun i : Fin k => i.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin k => i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | h)
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt h
      have hnot : (⟨m, hm⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k => i.val < m) := by simp
      rw [hfilt, Finset.prod_insert hnot, map_mul, mul_assoc, ih (by omega), hstep m hm]
  have hfull : mvPolyToPS (tailProdPoly k) * T 0 = 1 := by
    have h1 := hprod_mul k le_rfl
    have hall : Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ := by
      ext i; simp
    rw [hall] at h1
    change mvPolyToPS (tailProdPoly k) * T 0 = T k at h1
    rw [h1]
    ext d
    dsimp only [T]
    simp only [mvPS_coeff_fn, MvPowerSeries.coeff_one]
    have hiff : ((∀ i : Fin k, i.val < k → d i = 0) ∧ ∀ i j : Fin k, k ≤ i.val → i ≤ j → d i ≤ d j) ↔ d = 0 := by
      constructor
      · intro ⟨h0, _⟩; ext i; exact h0 i i.isLt
      · rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ _ _ => le_rfl⟩
    by_cases hd : d = 0
    · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
    · have hnot : ¬ ((∀ i : Fin k, i.val < k → d i = 0) ∧ ∀ i j : Fin k, k ≤ i.val → i ≤ j → d i ≤ d j) :=
        fun h => hd (hiff.mp h)
      rw [ite_eq_right hnot, ite_eq_right hd]
  have hcc : MvPowerSeries.constantCoeff (mvPolyToPS (tailProdPoly k)) ≠ 0 := by
    rw [mvPolyToPS_constantCoeff, tailProdPoly_cc]; norm_num
  have hinv_eq : (mvPolyToPS (tailProdPoly k))⁻¹ = T 0 :=
    (MvPowerSeries.inv_eq_iff_mul_eq_one hcc).mpr (by rw [mul_comm]; exact hfull)
  rw [hinv_eq]
  dsimp only [T]
  simp only [mvPS_coeff_fn]
  have hcond : ((∀ i : Fin k, i.val < 0 → e i = 0) ∧ ∀ i j : Fin k, 0 ≤ i.val → i ≤ j → e i ≤ e j) ↔
      (∀ i j : Fin k, i ≤ j → e i ≤ e j) := by
    constructor
    · intro ⟨_, h⟩ i j hij; exact h i j (Nat.zero_le _) hij
    · intro h; exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun i j _ hij => h i j hij⟩
  by_cases h : ∀ i j : Fin k, i ≤ j → e i ≤ e j
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
  · have hnot : ¬ ((∀ i : Fin k, i.val < 0 → e i = 0) ∧ ∀ i j : Fin k, 0 ≤ i.val → i ≤ j → e i ≤ e j) :=
      fun hc => h (hcond.mp hc)
    rw [ite_eq_right hnot, ite_eq_right h]

/-- Multiplying `(tailProdPoly k)⁻¹` by `∏ i, X_i^i` gives the indicator of strictly increasing exponents. -/
lemma coeff_stair_mul_inv_tailProdPoly (k : ℕ) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e
      (mvPolyToPS (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ i.val) * (mvPolyToPS (tailProdPoly k))⁻¹) =
    if ∀ i j : Fin k, i < j → e i < e j then 1 else 0 := by
  let stair : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin k => i.val)
  have hmon : (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ i.val) = MvPolynomial.monomial stair 1 := by
    have hset : ∀ S : Finset (Fin k),
        (∏ i ∈ S, (X i : MvPolynomial (Fin k) ℚ) ^ i.val) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k => if i ∈ S then i.val else 0) 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0 : Finsupp.equivFunOnFinite.symm (fun i : Fin k => if i ∈ (∅ : Finset (Fin k)) then i.val else 0) = 0 := by
          ext i; simp
        rw [Finset.prod_empty, h0, MvPolynomial.monomial_zero', map_one]
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, ih, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        congr 2; apply Finsupp.ext; intro j
        simp only [Finsupp.coe_add, Pi.add_apply, finsupp_of_fun_apply]
        by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [hja, Finsupp.single_eq_of_ne hja]
    rw [hset Finset.univ]
    congr 2; apply Finsupp.ext; intro i; simp [stair]
  have hps : mvPolyToPS (MvPolynomial.monomial stair 1 : MvPolynomial (Fin k) ℚ) =
      MvPowerSeries.monomial stair 1 := by
    ext d; rw [mvPolyToPS_coeff, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial]; simp [eq_comm]
  rw [hmon, hps, mul_comm, MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : stair ≤ e
  · rw [ite_eq_left hle, coeff_inv_tailProdPoly]
    have hiff : (∀ i j : Fin k, i ≤ j → (e - stair) i ≤ (e - stair) j) ↔ (∀ i j : Fin k, i < j → e i < e j) := by
      constructor
      · intro h i j hij
        have h1 := h i j (le_of_lt hij)
        have hsi : i.val ≤ e i := hle i
        have hsj : j.val ≤ e j := hle j
        have : i.val < j.val := hij
        simp only [Finsupp.coe_tsub, Pi.sub_apply, stair, finsupp_of_fun_apply] at h1
        omega
      · intro h i j hij
        have hsi : i.val ≤ e i := hle i
        have hsj : j.val ≤ e j := hle j
        simp only [Finsupp.coe_tsub, Pi.sub_apply, stair, finsupp_of_fun_apply]
        suffices hgen : ∀ (d : ℕ) (a b : Fin k), a.val + d = b.val → e a + d ≤ e b by
          have := hgen (j.val - i.val) i j (by have : i.val ≤ j.val := hij; omega)
          have : i.val ≤ j.val := hij; omega
        intro d
        induction d with
        | zero => intro a b hab; have : a = b := Fin.ext (by omega); rw [this]; omega
        | succ d ih =>
          intro a b hab
          let b' : Fin k := ⟨b.val - 1, by omega⟩
          have hprev := ih a b' (by dsimp only [b']; omega)
          have hlt := h b' b (show b'.val < b.val by dsimp only [b']; omega)
          omega
    by_cases hs : ∀ i j : Fin k, i < j → e i < e j
    · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
    · have hnot : ¬ (∀ i j : Fin k, i ≤ j → (e - stair) i ≤ (e - stair) j) := fun hc => hs (hiff.mp hc)
      rw [ite_eq_right hnot, ite_eq_right hs]
  · rw [ite_eq_right hle]
    have hnot : ¬ (∀ i j : Fin k, i < j → e i < e j) := by
      intro h; apply hle; intro i
      change i.val ≤ e i
      induction hv : i.val generalizing i with
      | zero => exact Nat.zero_le _
      | succ d ih =>
        let i' : Fin k := ⟨d, by omega⟩
        have hprev := ih i' rfl
        have hlt := h i' i (show i'.val < i.val by dsimp only [i']; omega)
        omega
    rw [ite_eq_right hnot]

/-- Helper: univariate embedding `PowerSeries.subst` into coordinate `j` of `MvPowerSeries (Fin k) ℚ`:
for a product of single-variable power series `∏ j, embed_j (F j)`, its `[X^w]` coefficient is
`∏ j, PowerSeries.coeff (w j) (F j)`. -/
lemma coeff_prod_singleVar_mvPowerSeries {k : ℕ} (P : Fin k → Polynomial ℚ) (m : ℕ) (w : Fin k →₀ ℕ) :
    MvPowerSeries.coeff w
      (∏ j : Fin k,
        mvPolyToPS (Polynomial.aeval (X j : MvPolynomial (Fin k) ℚ) (P j)) *
        ((mvPolyToPS (1 - X j : MvPolynomial (Fin k) ℚ))⁻¹) ^ m) =
    ∏ j : Fin k, PowerSeries.coeff (w j) ((P j : PowerSeries ℚ) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ m) := by
  -- Prove for any subset `S : Finset (Fin k)` by `Finset.induction_on`, tracking vanishing outside `S`!
  let factor (j : Fin k) : MvPowerSeries (Fin k) ℚ :=
    mvPolyToPS (Polynomial.aeval (X j : MvPolynomial (Fin k) ℚ) (P j)) *
    ((mvPolyToPS (1 - X j : MvPolynomial (Fin k) ℚ))⁻¹) ^ m
  have hsingle : ∀ (j : Fin k) (d : Fin k →₀ ℕ),
      MvPowerSeries.coeff d (factor j) =
        if ∀ i : Fin k, i ≠ j → d i = 0 then
          PowerSeries.coeff (d j) ((P j : PowerSeries ℚ) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ m)
        else 0 := by
    intro j d
    -- Embed `PowerSeries ℚ →+* MvPowerSeries (Fin k) ℚ` via `X ↦ X_j` by constructing the series directly!
    let liftPS (S : PowerSeries ℚ) : MvPowerSeries (Fin k) ℚ :=
      fun e => if ∀ i : Fin k, i ≠ j → e i = 0 then PowerSeries.coeff (e j) S else 0
    have hlift_mul' : ∀ S₁ S₂ : PowerSeries ℚ, liftPS (S₁ * S₂) = liftPS S₁ * liftPS S₂ := by
      intro S₁ S₂
      ext e
      rw [MvPowerSeries.coeff_mul]
      dsimp only [liftPS]
      rw [mvPS_coeff_fn]
      by_cases hsupp : ∀ i : Fin k, i ≠ j → e i = 0
      · rw [ite_eq_left hsupp, PowerSeries.coeff_mul]
        have hsub : (Finset.HasAntidiagonal.antidiagonal (e j)).image
              (fun p => (Finsupp.single j p.1, Finsupp.single j p.2)) ⊆
            Finset.HasAntidiagonal.antidiagonal e := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
          have hab' : a + b = e j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          refine Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_
          ext i
          by_cases hij : i = j
          · subst hij; simp [hab']
          · simp [Finsupp.single_eq_of_ne hij, hsupp i hij]
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
            simp only [mvPS_coeff_fn]
            have ha0 : ∀ i : Fin k, i ≠ j → Finsupp.single j a i = 0 := fun i hi => Finsupp.single_eq_of_ne hi
            have hb0 : ∀ i : Fin k, i ≠ j → Finsupp.single j b i = 0 := fun i hi => Finsupp.single_eq_of_ne hi
            rw [ite_eq_left ha0, ite_eq_left hb0, Finsupp.single_eq_same, Finsupp.single_eq_same]
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
            have h1 := congrArg (fun p : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) => p.1 j) heq
            have h2 := congrArg (fun p : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) => p.2 j) heq
            simp at h1 h2; exact Prod.ext h1 h2
        · intro ⟨u, v⟩ huv hnot
          have huv' : u + v = e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
          have hzero : u = Finsupp.single j (u j) ∧ v = Finsupp.single j (v j) → False := by
            rintro ⟨hu, hv⟩
            apply hnot
            refine Finset.mem_image.mpr
              ⟨(u j, v j), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, Prod.ext hu.symm hv.symm⟩
            have := congrArg (fun f : Fin k →₀ ℕ => f j) huv'; simpa using this
          simp only [mvPS_coeff_fn]
          split_ifs with hu hv
          · exfalso; apply hzero
            constructor
            · ext i
              by_cases hij : i = j
              · subst hij; simp
              · rw [hu i hij, Finsupp.single_eq_of_ne hij]
            · ext i
              by_cases hij : i = j
              · subst hij; simp
              · rw [hv i hij, Finsupp.single_eq_of_ne hij]
          · ring
          · ring
          · ring
      · rw [ite_eq_right hsupp]
        symm
        refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
        have huv' : u + v = e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        simp only [mvPS_coeff_fn]
        split_ifs with hu hv
        · exfalso; apply hsupp; intro i hi
          have := congrArg (fun f : Fin k →₀ ℕ => f i) huv'
          simp [hu i hi, hv i hi] at this; exact this.symm
        · ring
        · ring
        · ring
    have hlift_one : liftPS 1 = 1 := by
      ext e; dsimp only [liftPS]; rw [mvPS_coeff_fn, MvPowerSeries.coeff_one]
      by_cases he : e = 0
      · subst he; simp
      · split_ifs with hs
        · have hej : e j ≠ 0 := by
            intro h; apply he; ext i
            by_cases hij : i = j
            · subst hij; simpa using h
            · simpa using hs i hij
          simp [PowerSeries.coeff_one, hej]
        · rfl
    have hlift_poly : ∀ q : Polynomial ℚ,
        liftPS (q : PowerSeries ℚ) = mvPolyToPS (Polynomial.aeval (X j : MvPolynomial (Fin k) ℚ) q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [Polynomial.coe_add, map_add, map_add, ← ih₁, ← ih₂]
        ext e
        rw [map_add]
        dsimp only [liftPS]
        simp only [mvPS_coeff_fn, map_add]
        split_ifs <;> ring
      | monomial n a =>
        rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial]
        ext e
        dsimp only [liftPS]
        rw [mvPS_coeff_fn, mvPolyToPS_coeff, MvPolynomial.coeff_monomial, Polynomial.coeff_coe,
          Polynomial.coeff_monomial_apply]
        by_cases he : Finsupp.single j n = e
        · subst he
          rw [ite_eq_left (fun i hi => Finsupp.single_eq_of_ne hi), ite_eq_left (by simp), ite_eq_left rfl]
        · rw [ite_eq_right he]
          split_ifs with hs hj
          · exfalso; apply he; ext i
            by_cases hij : i = j
            · subst hij; simp [hj]
            · simp [Finsupp.single_eq_of_ne hij, hs i hij]
          · rfl
          · rfl
    have hlift_inv : liftPS ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) =
        (mvPolyToPS (1 - X j : MvPolynomial (Fin k) ℚ))⁻¹ := by
      have hcc : MvPowerSeries.constantCoeff (mvPolyToPS (1 - X j : MvPolynomial (Fin k) ℚ)) ≠ 0 := by
        rw [mvPolyToPS_constantCoeff]; simp
      have h1X : liftPS (1 - PowerSeries.X : PowerSeries ℚ) = mvPolyToPS (1 - X j : MvPolynomial (Fin k) ℚ) := by
        have := hlift_poly (1 - Polynomial.X)
        simpa using this
      symm
      refine (MvPowerSeries.inv_eq_iff_mul_eq_one hcc).mpr ?_
      rw [← h1X, ← hlift_mul', PowerSeries.inv_mul_cancel _ (by simp), hlift_one]
    have hlift_pow : ∀ (S : PowerSeries ℚ) (t : ℕ), liftPS (S ^ t) = (liftPS S) ^ t := by
      intro S t
      induction t with
      | zero => rw [pow_zero, pow_zero, hlift_one]
      | succ t iht => rw [pow_succ, pow_succ, hlift_mul', iht]
    have hfac_eq : factor j = liftPS ((P j : PowerSeries ℚ) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ m) := by
      rw [hlift_mul', hlift_pow, hlift_poly, hlift_inv]
    rw [hfac_eq]
    dsimp only [liftPS]; rw [mvPS_coeff_fn]
  -- Now prove by `Finset.induction_on` for any `S : Finset (Fin k)`!
  suffices hS : ∀ (S : Finset (Fin k)) (d : Fin k →₀ ℕ),
      MvPowerSeries.coeff d (∏ j ∈ S, factor j) =
        if ∀ i : Fin k, i ∉ S → d i = 0 then
          ∏ j ∈ S, PowerSeries.coeff (d j) ((P j : PowerSeries ℚ) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ m)
        else 0 by
    have h := hS Finset.univ w
    rw [ite_eq_left (fun i hi => absurd (Finset.mem_univ i) hi)] at h
    exact h
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro d
    simp only [Finset.prod_empty, MvPowerSeries.coeff_one, Finset.notMem_empty, not_false_eq_true,
      forall_const]
    have hiff : (∀ i : Fin k, d i = 0) ↔ d = 0 := ⟨fun h => Finsupp.ext h, fun h i => by rw [h]; rfl⟩
    by_cases hd : d = 0
    · rw [ite_eq_left hd, ite_eq_left (hiff.mpr hd)]
    · rw [ite_eq_right hd, ite_eq_right (mt hiff.mp hd)]
  | insert a S ha ih =>
    intro d
    rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
    by_cases hsupp : ∀ i : Fin k, i ∉ insert a S → d i = 0
    · rw [ite_eq_left hsupp, Finset.prod_insert ha]
      let u0 : Fin k →₀ ℕ := Finsupp.single a (d a)
      let v0 : Fin k →₀ ℕ := d - u0
      have huv0 : u0 + v0 = d := by
        ext i; by_cases hia : i = a
        · subst hia; simp [u0, v0]
        · simp [u0, v0]
      rw [Finset.sum_eq_single (u0, v0)]
      · rw [hsingle a u0, ih v0]
        have hu0 : ∀ i : Fin k, i ≠ a → u0 i = 0 := fun i hi => Finsupp.single_eq_of_ne hi
        have hv0 : ∀ i : Fin k, i ∉ S → v0 i = 0 := fun i hi => by
          by_cases hia : i = a
          · subst hia; simp [u0, v0]
          · have hnot : i ∉ insert a S := by simp [hia, hi]
            simp [u0, v0, Finsupp.single_eq_of_ne hia, hsupp i hnot]
        rw [ite_eq_left hu0, ite_eq_left hv0]
        simp only [u0, Finsupp.single_eq_same]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        have hvj : v0 j = d j := by simp [v0, u0, Finsupp.single_eq_of_ne hja]
        rw [hvj]
      · intro ⟨u, v⟩ huv hne
        have huv' : u + v = d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        rw [hsingle a u, ih v]
        split_ifs with hu hv
        · exfalso; apply hne
          have hu_eq : u = u0 := by
            ext i
            by_cases hia : i = a
            · rw [hia]
              have h1 := congrArg (fun f : Fin k →₀ ℕ => f a) huv'
              simp [hv a ha, u0] at h1 ⊢; exact h1
            · simp [u0, Finsupp.single_eq_of_ne hia, hu i hia]
          have hv_eq : v = v0 := by
            ext i
            have h1 := congrArg (fun f : Fin k →₀ ℕ => f i) huv'
            have h2 := congrArg (fun f : Fin k →₀ ℕ => f i) huv0
            simp only [Finsupp.coe_add, Pi.add_apply] at h1 h2
            rw [hu_eq] at h1; omega
          exact Prod.ext hu_eq hv_eq
        · ring
        · ring
        · ring
      · intro hnot
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr huv0) hnot
    · rw [ite_eq_right hsupp]
      refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
      have huv' : u + v = d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      rw [hsingle a u, ih v]
      split_ifs with hu hv
      · exfalso; apply hsupp; intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a S)
        have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
        have h1 := congrArg (fun f : Fin k →₀ ℕ => f i) huv'
        simp [hu i hia, hv i hiS] at h1; exact h1.symm
      · ring
      · ring
      · ring

/-- Coefficient extraction for `polyDf k f * ∏ (1 - X_j)^{-(n+k)}`:
its `[∏ X_j^{w j}]` coefficient equals the `k × k` determinant of univariate coefficients
`[X^{w j}] (singleDfPoly k (f i) i * (1 - X)^{-(n+k)})`. -/
lemma coeff_polyDf_mul_inv_one_sub {n k : ℕ} (f : Fin k → ℕ) (w : Fin k →₀ ℕ) :
    MvPowerSeries.coeff w
      (mvPolyToPS (MvPolynomial.map (Int.castRingHom ℚ) (polyDf k f)) *
        (mvPolyToPS (∏ j : Fin k, (1 - X j : MvPolynomial (Fin k) ℚ) ^ (n + k)))⁻¹) =
    (Matrix.of fun i j : Fin k =>
      PowerSeries.coeff (w j)
        ((singleDfPoly k (f i) i.val : PowerSeries ℚ) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (n + k))).det := by
  have hinv_prod :
      (mvPolyToPS (∏ j : Fin k, (1 - X j : MvPolynomial (Fin k) ℚ) ^ (n + k)))⁻¹ =
      ∏ j : Fin k, ((mvPolyToPS (1 - X j : MvPolynomial (Fin k) ℚ))⁻¹) ^ (n + k) := by
    have hcc1 : ∀ j : Fin k, MvPowerSeries.constantCoeff (mvPolyToPS (1 - X j : MvPolynomial (Fin k) ℚ)) ≠ 0 := by
      intro j; rw [mvPolyToPS_constantCoeff]; simp
    have hcc_p : MvPowerSeries.constantCoeff (mvPolyToPS (∏ j : Fin k, (1 - X j : MvPolynomial (Fin k) ℚ) ^ (n + k))) ≠ 0 := by
      rw [mvPolyToPS_constantCoeff, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by simp
    refine (MvPowerSeries.inv_eq_iff_mul_eq_one hcc_p).mpr ?_
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [map_pow, ← mul_pow, MvPowerSeries.inv_mul_cancel _ (hcc1 j), one_pow]
  rw [hinv_prod]
  -- Expand `polyDf k f` by `Matrix.det_apply`!
  unfold polyDf
  rw [RingHom.map_det, Matrix.det_apply, Matrix.det_apply, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, map_mul, map_intCast, map_prod, mul_assoc]
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  congr 1
  rw [← Finset.prod_mul_distrib]
  have hent : ∀ j : Fin k,
      mvPolyToPS (MvPolynomial.map (Int.castRingHom ℚ) (matrixDf k f (σ j) j)) =
      mvPolyToPS (Polynomial.aeval (X j : MvPolynomial (Fin k) ℚ) (singleDfPoly k (f (σ j)) (σ j).val)) := fun j => by
    congr 1
    unfold matrixDf singleDfPoly
    simp only [Matrix.of_apply, map_sub, map_mul, map_pow, map_one, MvPolynomial.map_X,
      Polynomial.aeval_X]
  simp_rw [hent]
  exact coeff_prod_singleVar_mvPowerSeries (fun j => singleDfPoly k (f (σ j)) (σ j).val) (n + k) w

/-! ## Part 3: Main Magog Constant-Term / Iterated-Residue Theorem (Eq. (2.5)) -/

/-- **Magog Constant-Term / Iterated-Residue Theorem (`magog_pentagon_eq_iterRes`, Eq. (2.5) of `paper.tex`)**:
For every `(n, k, l)` in `WidthDomain n k l`,
`(Fintype.card (MagogPentagon n k (n + k - 2 - l)) : ℚ)` equals
`iterRes (intPolyToRat (polyDf k (cutoffVec k l)) / ((∏ x_i^{n+k-1-i} (1-x_i)^{n+k+1}) * ∏_{i<j} (1 - x_i x_j)))`. -/
theorem magog_pentagon_eq_iterRes {n k l : ℕ} (hdom : WidthDomain n k l) :
    (Fintype.card (MagogPentagon n k (n + k - 2 - l)) : ℚ) =
      iterRes (intPolyToRat (polyDf k (cutoffVec k l)) /
        ((∏ i : Fin k, ratX i ^ (n + k - 1 - i.val) * (1 - ratX i) ^ (n + k + 1)) *
         ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
           (1 - ratX i * ratX j))) := by
  have hk : 1 ≤ k := le_trans hdom.1 hdom.2.1
  have hlk : l ≤ k := hdom.2.1
  have hn : k + l + 1 ≤ n := hdom.2.2
  -- Define the `S_k`-alternating base factor `B = D_f / ∏ (x_i^{n+k-1} (1-x_i)^{n+k})`
  let f := cutoffVec k l
  let Df_q : MvPolynomial (Fin k) ℚ := MvPolynomial.map (Int.castRingHom ℚ) (polyDf k f)
  let Q1 : MvPolynomial (Fin k) ℚ := ∏ i : Fin k, (1 - X i) ^ (n + k)
  let B : RatField k := toRat Df_q / ((∏ i : Fin k, ratX i ^ (n + k - 1)) * toRat Q1)
  have hQ1_cc : MvPolynomial.constantCoeff Q1 ≠ 0 := by
    simp [Q1, map_prod, map_pow, map_sub, map_one]
  -- Step 1: Show `card (MagogPentagon) = iterRes (B * littlewoodE k)` via `iterRes_eq_mvPowerSeries_coeff`!
  have hstep1 : (Fintype.card (MagogPentagon n k (n + k - 2 - l)) : ℚ) =
      iterRes (B * littlewoodE k) := by
    let P_BE : MvPolynomial (Fin k) ℚ := Df_q * ∏ i : Fin k, X i ^ i.val
    let Q_BE : MvPolynomial (Fin k) ℚ := Q1 * tailProdPoly k
    have hQ_BE_cc : MvPolynomial.constantCoeff Q_BE ≠ 0 := by
      rw [map_mul, tailProdPoly_cc, mul_one]; exact hQ1_cc
    have hBE_eq : B * littlewoodE k =
        toRat P_BE / ((∏ i : Fin k, ratX i ^ (n + k - 1)) * toRat Q_BE) := by
      dsimp only [B, P_BE, Q_BE, littlewoodE, tailProdPoly]
      simp only [map_mul, map_prod, map_pow, map_sub, map_one, ratX]
      ring
    rw [hBE_eq, iterRes_eq_mvPowerSeries_coeff P_BE Q_BE hQ_BE_cc (fun _ => n + k - 1) (fun _ => by omega)]
    -- Rewrite the power series as `(Df_q * Q1⁻¹) * ((∏ X_i^i) * (tailProdPoly k)⁻¹)`!
    have hps_inv : (mvPolyToPS Q_BE)⁻¹ = (mvPolyToPS Q1)⁻¹ * (mvPolyToPS (tailProdPoly k))⁻¹ := by
      dsimp only [Q_BE]
      rw [map_mul]
      have hc1 : MvPowerSeries.constantCoeff (mvPolyToPS Q1) ≠ 0 := by rw [mvPolyToPS_constantCoeff]; exact hQ1_cc
      have hc2 : MvPowerSeries.constantCoeff (mvPolyToPS (tailProdPoly k)) ≠ 0 := by
        rw [mvPolyToPS_constantCoeff, tailProdPoly_cc]; norm_num
      refine (MvPowerSeries.inv_eq_iff_mul_eq_one (by rw [map_mul]; exact mul_ne_zero hc1 hc2)).mpr ?_
      calc (mvPolyToPS Q1)⁻¹ * (mvPolyToPS (tailProdPoly k))⁻¹ * (mvPolyToPS Q1 * mvPolyToPS (tailProdPoly k))
          = ((mvPolyToPS Q1)⁻¹ * mvPolyToPS Q1) * ((mvPolyToPS (tailProdPoly k))⁻¹ * mvPolyToPS (tailProdPoly k)) := by ring
        _ = 1 * 1 := by rw [MvPowerSeries.inv_mul_cancel _ hc1, MvPowerSeries.inv_mul_cancel _ hc2]
        _ = 1 := one_mul 1
    have hps_split : mvPolyToPS P_BE * (mvPolyToPS Q_BE)⁻¹ =
        (mvPolyToPS Df_q * (mvPolyToPS Q1)⁻¹) *
        (mvPolyToPS (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ i.val) * (mvPolyToPS (tailProdPoly k))⁻¹) := by
      dsimp only [P_BE]; rw [map_mul, hps_inv]; ring
    rw [hps_split, MvPowerSeries.coeff_mul, card_magogPentagon_eq_sum_det hdom]
    let topExp : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin k => n + k - 1 - 1)
    have htop_val : ∀ i : Fin k, topExp i = n + k - 2 := fun i => by
      dsimp only [topExp]; change n + k - 1 - 1 = n + k - 2; omega
    -- Restrict antidiagonal sum to pairs `(w, b)` where `b` is strictly increasing (equivalently `w` is `StrictDecrEndpts n k`)!
    let imgW : Finset ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) :=
      Finset.univ.image fun w : StrictDecrEndpts n k =>
        (Finsupp.equivFunOnFinite.symm w.1, Finsupp.equivFunOnFinite.symm (fun i => n + k - 2 - w.1 i))
    have hsub : imgW ⊆ Finset.HasAntidiagonal.antidiagonal topExp := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      refine Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_
      ext i
      rw [htop_val i]
      have := w.2.1 i
      change w.1 i + (n + k - 2 - w.1 i) = n + k - 2; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [coeff_stair_mul_inv_tailProdPoly]
        have hstrict : ∀ i j : Fin k, i < j →
            (Finsupp.equivFunOnFinite.symm (fun r => n + k - 2 - w.1 r)) i <
            (Finsupp.equivFunOnFinite.symm (fun r => n + k - 2 - w.1 r)) j := by
          intro i j hij
          have h1 := w.2.1 i; have h2 := w.2.1 j; have h3 := w.2.2 i j hij
          change n + k - 2 - w.1 i < n + k - 2 - w.1 j; omega
        rw [ite_eq_left hstrict, mul_one]
        simpa only [finsupp_of_fun_apply] using
          (coeff_polyDf_mul_inv_one_sub (n := n) f (Finsupp.equivFunOnFinite.symm w.1)).symm
      · intro w₁ _ w₂ _ heq
        have h1 := congrArg Prod.fst heq
        apply Subtype.ext; ext i
        have := congrArg (fun d : Fin k →₀ ℕ => d i) h1
        exact this
    · intro ⟨a, b⟩ hab hnot
      rw [coeff_stair_mul_inv_tailProdPoly]
      split_ifs with hstrict
      · exfalso; apply hnot
        have hab' : a + b = topExp := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have hle : ∀ i : Fin k, a i ≤ n + k - 2 := fun i => by
          have := congrArg (fun d : Fin k →₀ ℕ => d i) hab'
          rw [htop_val i] at this; simp at this; omega
        have hdecr : ∀ i j : Fin k, i < j → a j < a i := fun i j hij => by
          have hi := congrArg (fun d : Fin k →₀ ℕ => d i) hab'
          have hj := congrArg (fun d : Fin k →₀ ℕ => d j) hab'
          rw [htop_val i] at hi; rw [htop_val j] at hj
          simp at hi hj
          have hst := hstrict i j hij; dsimp only at hst; omega
        let w : StrictDecrEndpts n k := ⟨fun i => a i, hle, hdecr⟩
        refine Finset.mem_image.mpr ⟨w, Finset.mem_univ _, Prod.ext ?_ ?_⟩
        · ext i; rfl
        · ext i
          have hi := congrArg (fun d : Fin k →₀ ℕ => d i) hab'
          rw [htop_val i] at hi; simp at hi
          change n + k - 2 - a i = b i; omega
      · ring
  -- Step 2: `B` is `S_k`-alternating under `wbRatAction (wbPerm π)`!
  have hB_alt : ∀ π : Equiv.Perm (Fin k),
      wbRatAction (wbPerm π) B = ((Equiv.Perm.sign π : ℤ) : RatField k) * B := by
    intro π
    have hDf_alt : wbRatAction (wbPerm π) (toRat Df_q) = ((Equiv.Perm.sign π : ℤ) : RatField k) * toRat Df_q := by
      have h1 := polyDf_isWBAlternating k f (wbPerm π)
      have hcomm : (wbAction (R := ℚ) (wbPerm π)).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
          (MvPolynomial.map (Int.castRingHom ℚ)).comp (wbAction (R := ℤ) (wbPerm π)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [wbAction]
        · intro i; simp [wbAction_X, wbPerm, flipExpr]
      have hq : wbAction (R := ℚ) (wbPerm π) Df_q = ((Equiv.Perm.sign π : ℤ) : ℚ) • Df_q := by
        have := RingHom.congr_fun hcomm (polyDf k f)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
        change wbAction (R := ℚ) (wbPerm π) (MvPolynomial.map (Int.castRingHom ℚ) (polyDf k f)) = _
        rw [this, h1, map_zsmul]
        have hsgn : wbSign (wbPerm π) = Equiv.Perm.sign π := by simp [wbSign, wbPerm, flipCount]
        rw [hsgn]; simp [Algebra.smul_def]; rfl
      rw [wbRatAction_toRat, hq, Algebra.smul_def, map_mul]
      congr 1
      change toRat (MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : ℚ)) = ((Equiv.Perm.sign π : ℤ) : RatField k)
      simp [toRat]
    have hden_sym : wbRatAction (wbPerm π) ((∏ i : Fin k, ratX i ^ (n + k - 1)) * toRat Q1) =
        (∏ i : Fin k, ratX i ^ (n + k - 1)) * toRat Q1 := by
      rw [map_mul, map_prod, wbRatAction_toRat, wbAction_perm]
      congr 1
      · have hX : ∀ i : Fin k, wbRatAction (wbPerm π) (ratX i ^ (n + k - 1)) = ratX (π i) ^ (n + k - 1) := fun i => by
          rw [map_pow, wbRatAction_ratX]; simp [wbPerm, flipExpr]
        simp_rw [hX]
        exact Fintype.prod_equiv π _ _ (fun _ => rfl)
      · congr 1
        dsimp only [Q1]
        rw [map_prod]
        have h1 : ∀ i : Fin k, MvPolynomial.rename π ((1 - X i : MvPolynomial (Fin k) ℚ) ^ (n + k)) =
            (1 - X (π i) : MvPolynomial (Fin k) ℚ) ^ (n + k) := fun i => by simp
        simp_rw [h1]
        exact Fintype.prod_equiv π _ _ (fun _ => rfl)
    dsimp only [B]
    rw [map_div₀, hDf_alt, hden_sym, mul_div_assoc]
  -- Step 3: `littlewoodSymDenom k` is `S_k`-invariant!
  have hS_sym : ∀ π : Equiv.Perm (Fin k),
      wbRatAction (wbPerm π) (littlewoodSymDenom k) = littlewoodSymDenom k := by
    intro π
    unfold littlewoodSymDenom
    rw [map_mul, map_prod]
    congr 1
    · have h1 : ∀ i : Fin k, wbRatAction (wbPerm π) (1 - ratX i) = 1 - ratX (π i) := fun i => by
        rw [map_sub, map_one, wbRatAction_ratX]; simp [wbPerm, flipExpr]
      simp_rw [h1]
      exact Fintype.prod_equiv π _ _ (fun _ => rfl)
    · let F : Fin k → Fin k → RatField k := fun a b => 1 - ratX a * ratX b
      have hF_sym : ∀ a b, F a b = F b a := fun a b => by dsimp only [F]; ring
      have hF_act : ∀ a b, wbRatAction (wbPerm π) (F a b) = F (π a) (π b) := fun a b => by
        dsimp only [F]; rw [map_sub, map_one, map_mul, wbRatAction_ratX, wbRatAction_ratX]
        simp [wbPerm, flipExpr]
      change wbRatAction (wbPerm π) (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), F i j) = _
      simp only [map_prod, hF_act]
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => if π p.1 < π p.2 then ⟨π p.1, π p.2⟩ else ⟨π p.2, π p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        have hij : i < j := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        have hne : π i ≠ π j := fun h => ne_of_lt hij (π.injective h)
        split_ifs with hlt
        · simp [hlt]
        · simp [lt_of_le_of_ne (not_lt.mp hlt) hne.symm]
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
        have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).2
        have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).2
        dsimp only at heq
        split_ifs at heq with c1 c2 c2
        · have hfst := π.injective (congrArg Sigma.fst heq)
          have hsnd := π.injective (by simpa using congrArg Sigma.snd heq)
          exact Sigma.ext hfst (heq_of_eq hsnd)
        · have hfst := π.injective (congrArg Sigma.fst heq)
          have hsnd := π.injective (by simpa using congrArg Sigma.snd heq)
          have h1v := congrArg Fin.val hfst; have h2v := congrArg Fin.val hsnd
          have : i₁.val < j₁.val := hij₁; have : i₂.val < j₂.val := hij₂; omega
        · have hfst := π.injective (congrArg Sigma.fst heq)
          have hsnd := π.injective (by simpa using congrArg Sigma.snd heq)
          have h1v := congrArg Fin.val hfst; have h2v := congrArg Fin.val hsnd
          have : i₁.val < j₁.val := hij₁; have : i₂.val < j₂.val := hij₂; omega
        · have hfst := π.injective (congrArg Sigma.fst heq)
          have hsnd := π.injective (by simpa using congrArg Sigma.snd heq)
          exact Sigma.ext hsnd (heq_of_eq hfst)
      · intro ⟨a, b⟩ hab
        have hlt : a < b := (Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2).2
        have hne : π.symm a ≠ π.symm b := fun h => ne_of_lt hlt (π.symm.injective h)
        rcases lt_or_gt_of_ne hne with h1 | h2
        · refine ⟨⟨π.symm a, π.symm b⟩, by simp [h1], ?_⟩; simp [hlt]
        · refine ⟨⟨π.symm b, π.symm a⟩, by simp [h2], ?_⟩; simp [not_lt.mpr (le_of_lt hlt)]
      · intro ⟨i, j⟩ _
        split_ifs
        · rfl
        · exact hF_sym (π i) (π j)
  -- Step 4: Average `iterRes (B * littlewoodE k)` and `iterRes (B * (∏ x_i^i) / littlewoodSymDenom k)` over `S_k`!
  let rhsIntegrand : RatField k := B * ((∏ i : Fin k, ratX i ^ i.val) / littlewoodSymDenom k)
  have havg_lhs : (Fintype.card (Equiv.Perm (Fin k)) : ℚ) * iterRes (B * littlewoodE k) =
      iterRes (B * (vandermondeRat k / littlewoodSymDenom k)) := by
    have hconst : ∀ π : Equiv.Perm (Fin k),
        iterRes (wbRatAction (wbPerm π) (B * littlewoodE k)) = iterRes (B * littlewoodE k) := by
      intro π
      let P_BE : MvPolynomial (Fin k) ℚ := Df_q * ∏ i : Fin k, X i ^ i.val
      let Q_BE : MvPolynomial (Fin k) ℚ := Q1 * tailProdPoly k
      have hQ_BE_cc : MvPolynomial.constantCoeff Q_BE ≠ 0 := by
        rw [map_mul, tailProdPoly_cc, mul_one]; exact hQ1_cc
      have hBE_eq : B * littlewoodE k =
          toRat P_BE / ((∏ i : Fin k, ratX i ^ (n + k - 1)) * toRat Q_BE) := by
        dsimp only [B, P_BE, Q_BE, littlewoodE, tailProdPoly]
        simp only [map_mul, map_prod, map_pow, map_sub, map_one, ratX]; ring
      rw [hBE_eq]
      exact iterRes_wbPerm_of_regular P_BE Q_BE hQ_BE_cc (fun _ => n + k - 1) (fun _ => by omega) π
    have hsum : (Fintype.card (Equiv.Perm (Fin k)) : ℚ) * iterRes (B * littlewoodE k) =
        ∑ π : Equiv.Perm (Fin k), iterRes (wbRatAction (wbPerm π) (B * littlewoodE k)) := by
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum, ← iterRes_sum]
    congr 1
    rw [← littlewood_antisym_identity k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_mul, hB_alt π]; ring
  have havg_rhs : (Fintype.card (Equiv.Perm (Fin k)) : ℚ) * iterRes rhsIntegrand =
      iterRes (B * (vandermondeRat k / littlewoodSymDenom k)) := by
    have hconst : ∀ π : Equiv.Perm (Fin k),
        iterRes (wbRatAction (wbPerm π) rhsIntegrand) = iterRes rhsIntegrand := by
      intro π
      let P_R : MvPolynomial (Fin k) ℚ := Df_q * ∏ i : Fin k, X i ^ i.val
      let Q_S : MvPolynomial (Fin k) ℚ :=
        (∏ i : Fin k, (1 - X i)) *
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (1 - X i * X j)
      let Q_R : MvPolynomial (Fin k) ℚ := Q1 * Q_S
      have hQ_R_cc : MvPolynomial.constantCoeff Q_R ≠ 0 := by
        simp [Q_R, Q1, Q_S, map_mul, map_prod, map_pow, map_sub, map_one]
      have hR_eq : rhsIntegrand = toRat P_R / ((∏ i : Fin k, ratX i ^ (n + k - 1)) * toRat Q_R) := by
        dsimp only [rhsIntegrand, B, P_R, Q_R, Q_S, littlewoodSymDenom]
        simp only [map_mul, map_prod, map_pow, map_sub, map_one, ratX]; ring
      rw [hR_eq]
      exact iterRes_wbPerm_of_regular P_R Q_R hQ_R_cc (fun _ => n + k - 1) (fun _ => by omega) π
    have hsum : (Fintype.card (Equiv.Perm (Fin k)) : ℚ) * iterRes rhsIntegrand =
        ∑ π : Equiv.Perm (Fin k), iterRes (wbRatAction (wbPerm π) rhsIntegrand) := by
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum, ← iterRes_sum]
    congr 1
    rw [← vandermonde_antisym_rat k, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    dsimp only [rhsIntegrand]
    rw [map_mul, hB_alt π, map_div₀, hS_sym π]; ring
  have hcard_nz : (Fintype.card (Equiv.Perm (Fin k)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hres_eq : iterRes (B * littlewoodE k) = iterRes rhsIntegrand :=
    mul_left_cancel₀ hcard_nz (havg_lhs.trans havg_rhs.symm)
  rw [hstep1, hres_eq]
  -- Step 5: Simplify `rhsIntegrand` to the exact target integrand!
  congr 1
  dsimp only [rhsIntegrand, B, Df_q, Q1, littlewoodSymDenom, intPolyToRat]
  simp only [RingHom.comp_apply, map_prod, map_pow, map_sub, map_one, ratX]
  have hcancel_x : (∏ i : Fin k, ratX i ^ (n + k - 1)) =
      (∏ i : Fin k, ratX i ^ i.val) * (∏ i : Fin k, ratX i ^ (n + k - 1 - i.val)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add]; congr 1; have := i.isLt; omega
  have hcomb_1x : (∏ i : Fin k, (1 - ratX i) ^ (n + k)) * (∏ i : Fin k, (1 - ratX i)) =
      ∏ i : Fin k, (1 - ratX i) ^ (n + k + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [pow_succ]
  have hnz_x : (∏ i : Fin k, ratX i ^ i.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ratX_ne_zero i)
  have hsplit_den :
      (∏ i : Fin k, ratX i ^ (n + k - 1 - i.val) * (1 - ratX i) ^ (n + k + 1)) =
      (∏ i : Fin k, ratX i ^ (n + k - 1 - i.val)) * (∏ i : Fin k, (1 - ratX i) ^ (n + k + 1)) :=
    Finset.prod_mul_distrib
  simp only [ratX] at hcancel_x hcomb_1x hnz_x hsplit_den
  rw [hsplit_den, ← hcomb_1x, hcancel_x]
  have hcancel_gen : ∀ (A X D₁ D₂ D₃ D₄ : RatField k), X ≠ 0 →
      A / ((X * D₁) * D₂) * (X / (D₃ * D₄)) = A / ((D₁ * (D₂ * D₃)) * D₄) := by
    intro A X D₁ D₂ D₃ D₄ hX
    calc A / ((X * D₁) * D₂) * (X / (D₃ * D₄))
        = (A * X) / ((D₁ * (D₂ * D₃) * D₄) * X) := by ring
      _ = A / (D₁ * (D₂ * D₃) * D₄) := mul_div_mul_right A _ hX
      _ = A / ((D₁ * (D₂ * D₃)) * D₄) := by ring
  exact hcancel_gen _ _ _ _ _ _ hnz_x

end BehrendGogMagog
