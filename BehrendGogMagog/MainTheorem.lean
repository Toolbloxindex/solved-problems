module

public import BehrendGogMagog.Theorem12
public import BehrendGogMagog.GogConstantTerm
public import BehrendGogMagog.MagogConstantTerm

@[expose] public section

/-!
# End-to-End Proof of Theorem 1.1 (Resolution of the Behrend-Fischer-Gangl Conjecture)

This file assembles the complete end-to-end proof of Theorem 1.1 of `paper.tex`
(resolving Conjecture 6.6 in Gangl 2025 / Behrend-Fischer-Gangl):
1. `magog_iterRes_avg_eq`: applies `lemma_3_3_divisibility` (`D_f = Δ * evalZ Q_D` with
   individual degree `≤ l + 1`) and `prop_3_2_magog_averaging` to express
   `|W(B_k)| * M(n, k, l)` as `iterRes (D_f * 𝒜(V) / wbKernelDenom n k)`.
2. `polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV`: combines Theorem 1.2
   (`Δ * H_f = D_f * H_0`) with Zeilberger Sublemma 1.5 (`Δ * 𝒜(V) = (-1)^k H_0^2 = Φ_k * H_0`)
   and cancels `Δ ≠ 0` to prove `Φ_k * H_f = D_f * 𝒜(V)` in `ℤ[x_1, ..., x_k]`.
3. `theorem_1_1_width_domain`: proves
   `Fintype.card (GogPentagon n k (l + 1)) = Fintype.card (MagogPentagon n k (n + k - 2 - l))`
   for every `(n, k, l)` satisfying `WidthDomain n k l`.
4. `theorem_1_1_orig_domain`: proves the exact original-coordinate statement on `OrigDomain n l r`
   (`Fintype.card (MagogPentagon n (r + 2 - n).toNat (r - l).toNat) = Fintype.card (GogPentagon n (r + 2 - n).toNat (l + 1).toNat)`).
5. Concrete non-vacuity controls (`(n, k, l) = (3, 1, 1)` giving explicit cardinality `3` on both
   sides independently, plus `(n, l, r) = (3, 1, 2)` in `OrigDomain`).
-/

open scoped BigOperators
open MvPolynomial

namespace BehrendGogMagog

/-- **Polynomial Bridge (`polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV`)**:
Combining Theorem 1.2 (`Δ * H_f = D_f * H_0`) and Zeilberger Sublemma 1.5
(`Δ * 𝒜(V) = (-1)^k * H_0^2 = Φ_k * H_0`) yields `Φ_k * H_f = D_f * 𝒜(V)` in `ℤ[x_1, ..., x_k]`. -/
theorem polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV (k l : ℕ) (hk : 1 ≤ k) (hlk : l ≤ k) :
    polyPhi k * polyHf k (cutoffVec k l) = polyDf k (cutoffVec k l) * antisym (polyV k) := by
  have h12 := theorem_1_2_determinant_identity k l hk hlk
  have hz := zeilberger_sublemma_1_5 k
  have hphi_H0 : polyPhi k * polyH0 k = ((-1 : ℤ) ^ k) • (polyH0 k) ^ 2 := by
    unfold polyPhi
    rw [smul_mul_assoc, sq]
  have hmul : polyDelta k * (polyPhi k * polyHf k (cutoffVec k l)) =
      polyDelta k * (polyDf k (cutoffVec k l) * antisym (polyV k)) := by
    calc polyDelta k * (polyPhi k * polyHf k (cutoffVec k l))
        = polyPhi k * (polyDelta k * polyHf k (cutoffVec k l)) := by ring
      _ = polyPhi k * (polyDf k (cutoffVec k l) * polyH0 k) := by rw [h12]
      _ = polyDf k (cutoffVec k l) * (polyPhi k * polyH0 k) := by ring
      _ = polyDf k (cutoffVec k l) * (polyDelta k * antisym (polyV k)) := by rw [hphi_H0, ← hz]
      _ = polyDelta k * (polyDf k (cutoffVec k l) * antisym (polyV k)) := by ring
  exact mul_left_cancel₀ (polyDelta_ne_zero k) hmul

/-- **W(B_k)-Averaged Form of Magog Residue (`magog_iterRes_avg_eq`)**:
For every `(n, k, l)` in `WidthDomain n k l`,
`(|W(B_k)| : ℚ) * (card (MagogPentagon n k (n + k - 2 - l)) : ℚ)` equals
`iterRes (intPolyToRat (polyDf k (cutoffVec k l)) * intPolyToRat (antisym (polyV k)) / wbKernelDenom n k)`. -/
theorem magog_iterRes_avg_eq {n k l : ℕ} (hdom : WidthDomain n k l) :
    (Fintype.card (WB k) : ℚ) * (Fintype.card (MagogPentagon n k (n + k - 2 - l)) : ℚ) =
      iterRes (intPolyToRat (polyDf k (cutoffVec k l)) *
        intPolyToRat (antisym (polyV k)) / wbKernelDenom n k) := by
  have hk : 1 ≤ k := le_trans hdom.1 hdom.2.1
  have hn : (l + 1) + k ≤ n := by have := hdom.2.2; omega
  let f := cutoffVec k l
  -- Apply Lemma 3.3 to factor `D_f = Δ * evalZ Q_D` with individual degree `≤ l + 1`!
  rcases (lemma_3_3_divisibility k l).2 with ⟨Q_D, _hQD_sym, hDf_eq, hQD_deg⟩
  let M : MvPolynomial (Fin k) ℚ := MvPolynomial.map (Int.castRingHom ℚ) (evalZ Q_D)
  have hM_deg : ∀ j : Fin k, M.degreeOf j ≤ l + 1 := fun j =>
    le_trans (degreeOf_map_int_rat_le j (evalZ Q_D)) (hQD_deg j)
  -- Match `magog_pentagon_eq_iterRes` integrand with `toRat M * magogIntegrand0 n k`!
  have hmagog_eq :
      intPolyToRat (polyDf k f) /
        ((∏ i : Fin k, ratX i ^ (n + k - 1 - i.val) * (1 - ratX i) ^ (n + k + 1)) *
         ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (1 - ratX i * ratX j)) =
      toRat M * magogIntegrand0 n k := by
    unfold magogIntegrand0
    rw [hDf_eq, map_mul]
    change (intPolyToRat (polyDelta k) * toRat M) / _ = toRat M * (intPolyToRat (polyDelta k) / _)
    ring
  rw [magog_pentagon_eq_iterRes hdom, hmagog_eq]
  -- Rewrite `toRat M * magogIntegrand0 n k = intPolyToRat (polyDf k f) * intPolyToRat (polyV k) / wbKernelDenom n k`!
  have hintegrand : toRat M * magogIntegrand0 n k =
      intPolyToRat (polyDf k f) * intPolyToRat (polyV k) / wbKernelDenom n k := by
    rw [← hmagog_eq]
    unfold wbKernelDenom
    have hV : intPolyToRat (polyV k) =
        (∏ i : Fin k, ratX i ^ (i.val + 2)) *
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (1 - (1 - ratX i) * ratX j) * (1 - ratX i * (1 - ratX j)) *
          (1 - (1 - ratX i) * (1 - ratX j))) := by
      unfold polyV intPolyToRat
      simp only [RingHom.comp_apply, map_mul, map_prod, map_pow, map_sub, map_one,
        MvPolynomial.map_X, ratX]
    rw [hV]
    have hsingle_split :
        (∏ i : Fin k, ratX i ^ (n + k + 1) * (1 - ratX i) ^ (n + k + 1)) =
        (∏ i : Fin k, ratX i ^ (n + k - 1 - i.val) * (1 - ratX i) ^ (n + k + 1)) *
        (∏ i : Fin k, ratX i ^ (i.val + 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hexp : n + k + 1 = (n + k - 1 - i.val) + (i.val + 2) := by have := i.isLt; omega
      have hpow : ratX i ^ (n + k + 1) = ratX i ^ (n + k - 1 - i.val) * ratX i ^ (i.val + 2) := by
        rw [hexp, pow_add]
      rw [hpow]; ring
    have hpair_split :
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j) *
          (1 - ratX i * (1 - ratX j)) * (1 - (1 - ratX i) * (1 - ratX j))) =
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (1 - ratX i * ratX j)) *
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (1 - (1 - ratX i) * ratX j) * (1 - ratX i * (1 - ratX j)) *
          (1 - (1 - ratX i) * (1 - ratX j))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hsingle_split, hpair_split]
    have hnz1 : (∏ i : Fin k, ratX i ^ (i.val + 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ratX_ne_zero i)
    have hnz2 : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (1 - (1 - ratX i) * ratX j) * (1 - ratX i * (1 - ratX j)) *
        (1 - (1 - ratX i) * (1 - ratX j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => by
        have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
        have h6 := gog_six_pair_factors_ne_zero i j hij
        exact mul_ne_zero (mul_ne_zero h6.2.2.2.2.1 h6.2.2.2.1) h6.2.2.2.2.2
    have hcancel_mul : ∀ (B D₁ D₂ E₁ E₂ : RatField k),
        E₁ ≠ 0 → E₂ ≠ 0 →
        B / (D₁ * D₂) = B * (E₁ * E₂) / ((D₁ * E₁) * (D₂ * E₂)) := by
      intro B D₁ D₂ E₁ E₂ h1 h2
      have h12 : E₁ * E₂ ≠ 0 := mul_ne_zero h1 h2
      calc B / (D₁ * D₂)
          = (B * (E₁ * E₂)) / ((D₁ * D₂) * (E₁ * E₂)) := (mul_div_mul_right B (D₁ * D₂) h12).symm
        _ = B * (E₁ * E₂) / ((D₁ * E₁) * (D₂ * E₂)) := by ring
    exact hcancel_mul _ _ _ _ _ hnz1 hnz2
  -- Average over `WB k` via `prop_3_2_magog_averaging`!
  have hsum : (Fintype.card (WB k) : ℚ) * iterRes (toRat M * magogIntegrand0 n k) =
      ∑ g : WB k, iterRes (wbRatAction g (toRat M * magogIntegrand0 n k)) := by
    have hconst : ∀ g : WB k,
        iterRes (wbRatAction g (toRat M * magogIntegrand0 n k)) = iterRes (toRat M * magogIntegrand0 n k) :=
      prop_3_2_magog_averaging hn M hM_deg
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, ← iterRes_sum]
  congr 1
  have hDf_alt : ∀ g : WB k, wbRatAction g (intPolyToRat (polyDf k f)) =
      (wbSign g : ℚ) * intPolyToRat (polyDf k f) := by
    intro g
    have h1 := polyDf_isWBAlternating k f g
    have hcomm : (wbAction (R := ℚ) g).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.map (Int.castRingHom ℚ)).comp (wbAction (R := ℤ) g).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [wbAction]
      · intro i; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, wbAction_X]
        cases g.2 i <;> simp [flipExpr]
    have hq : wbAction (R := ℚ) g (MvPolynomial.map (Int.castRingHom ℚ) (polyDf k f)) =
        (wbSign g : ℚ) • MvPolynomial.map (Int.castRingHom ℚ) (polyDf k f) := by
      have := RingHom.congr_fun hcomm (polyDf k f)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [this, h1, map_zsmul]; simp [Algebra.smul_def]
    change wbRatAction g (toRat (MvPolynomial.map (Int.castRingHom ℚ) (polyDf k f))) = _
    rw [wbRatAction_toRat, hq, Algebra.smul_def, map_mul]
    congr 1
    change toRat (MvPolynomial.C (wbSign g : ℚ)) = (wbSign g : ℚ)
    simp [toRat]
  have hV_act : ∀ g : WB k, wbRatAction g (intPolyToRat (polyV k)) = intPolyToRat (wbAction g (polyV k)) := by
    intro g
    have hcomm : (wbAction (R := ℚ) g).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.map (Int.castRingHom ℚ)).comp (wbAction (R := ℤ) g).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [wbAction]
      · intro i; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, wbAction_X]
        cases g.2 i <;> simp [flipExpr]
    change wbRatAction g (toRat (MvPolynomial.map (Int.castRingHom ℚ) (polyV k))) = _
    rw [wbRatAction_toRat]
    exact congrArg toRat (RingHom.congr_fun hcomm (polyV k))
  have hterm : ∀ g : WB k,
      wbRatAction g (toRat M * magogIntegrand0 n k) =
      ((wbSign g : ℚ) * intPolyToRat (polyDf k f) * intPolyToRat (wbAction g (polyV k))) /
        wbKernelDenom n k := fun g => by
    rw [hintegrand, map_div₀, map_mul, wbRatAction_wbKernelDenom, hDf_alt, hV_act]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  congr 1
  unfold antisym
  simp only [intPolyToRat, RingHom.comp_apply, map_sum, zsmul_eq_mul, map_mul, map_intCast,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hsign : wbSign g = 1 ∨ wbSign g = -1 := by
    unfold wbSign
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with hs | hs <;> rw [hs] <;>
    rcases Nat.even_or_odd (flipCount g.2) with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [ht] <;>
    simp [← two_mul, pow_add, pow_mul]
  dsimp only [f]
  rcases hsign with h | h <;> rw [h] <;> simp

/-- **Theorem 1.1 (Width-Coordinate Form, `paper.tex` eq. (1.2))**:
For all integers `n, k, l` satisfying `WidthDomain n k l` (`1 ≤ l ≤ k` and `k + l + 1 ≤ n`),
the number of `(n, k, l + 1)`-Gog pentagons equals the number of `(n, k, n + k - 2 - l)`-Magog pentagons. -/
theorem theorem_1_1_width_domain {n k l : ℕ} (hdom : WidthDomain n k l) :
    Fintype.card (GogPentagon n k (l + 1)) = Fintype.card (MagogPentagon n k (n + k - 2 - l)) := by
  have hk : 1 ≤ k := le_trans hdom.1 hdom.2.1
  have hlk : l ≤ k := hdom.2.1
  have hn : (l + 1) + k ≤ n := by have := hdom.2.2; omega
  -- Gog side: `|W(B_k)| * G(n, k, l) = iterRes (Φ_k * H_f / wbKernelDenom n k)`
  have hgog : (Fintype.card (WB k) : ℚ) * (Fintype.card (GogPentagon n k (l + 1)) : ℚ) =
      iterRes (intPolyToRat (polyPhi k) * intPolyToRat (polyHf k (cutoffVec k l)) / wbKernelDenom n k) := by
    rw [gog_pentagon_eq_iterRes hdom]
    exact gog_iterRes_avg_eq hn (cutoffVec k l) (cutoffVec_le (k := k) (l := l))
  -- Magog side: `|W(B_k)| * M(n, k, l) = iterRes (D_f * 𝒜(V) / wbKernelDenom n k)`
  have hmagog : (Fintype.card (WB k) : ℚ) * (Fintype.card (MagogPentagon n k (n + k - 2 - l)) : ℚ) =
      iterRes (intPolyToRat (polyDf k (cutoffVec k l)) *
        intPolyToRat (antisym (polyV k)) / wbKernelDenom n k) :=
    magog_iterRes_avg_eq hdom
  -- Polynomial identity `Φ_k * H_f = D_f * 𝒜(V)` equates the two averaged residues!
  have hpoly : intPolyToRat (polyPhi k) * intPolyToRat (polyHf k (cutoffVec k l)) =
      intPolyToRat (polyDf k (cutoffVec k l)) * intPolyToRat (antisym (polyV k)) := by
    rw [← map_mul, ← map_mul, polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV k l hk hlk]
  have heq_q : (Fintype.card (WB k) : ℚ) * (Fintype.card (GogPentagon n k (l + 1)) : ℚ) =
      (Fintype.card (WB k) : ℚ) * (Fintype.card (MagogPentagon n k (n + k - 2 - l)) : ℚ) := by
    rw [hgog, hmagog, hpoly]
  have hwb_nz : (Fintype.card (WB k) : ℚ) ≠ 0 := by
    have hpos : 0 < Fintype.card (WB k) := Fintype.card_pos_iff.mpr ⟨wbOne k⟩
    exact_mod_cast hpos.ne'
  have hq : (Fintype.card (GogPentagon n k (l + 1)) : ℚ) =
      (Fintype.card (MagogPentagon n k (n + k - 2 - l)) : ℚ) :=
    mul_left_cancel₀ hwb_nz heq_q
  exact_mod_cast hq

/-- **Theorem 1.1 (Original-Coordinate Form, `paper.tex` eq. (1.1), Conjecture 6.6 in Gangl 2025)**:
For all integers `n, l, r` satisfying `OrigDomain n l r`, with `k = r + 2 - n`, the number of
`(n, k, r - l)`-Magog pentagons equals the number of `(n, k, l + 1)`-Gog pentagons. -/
theorem theorem_1_1_orig_domain {n : ℕ} {l r : ℤ} (hdom : OrigDomain n l r) :
    Fintype.card (MagogPentagon n (r + 2 - (n : ℤ)).toNat (r - l).toNat) =
      Fintype.card (GogPentagon n (r + 2 - (n : ℤ)).toNat (l + 1).toNat) := by
  rcases (origDomain_iff_widthDomain n l r).mp hdom with ⟨k, l', hl', hr', hw⟩
  have hk_eq : (r + 2 - (n : ℤ)).toNat = k := by omega
  have hrl_eq : (r - l).toNat = n + k - 2 - l' := by have := hw.1; have := hw.2.1; have := hw.2.2; omega
  have hl1_eq : (l + 1).toNat = l' + 1 := by omega
  rw [hk_eq, hrl_eq, hl1_eq]
  exact (theorem_1_1_width_domain hw).symm

/-! ## Concrete Non-Vacuity Controls (Direct Constructive Bijections) -/

/-- Admissibility control: `(n, k, l) = (3, 1, 1)` belongs to `WidthDomain`. -/
theorem control_widthDomain_3_1_1 : WidthDomain 3 1 1 := by
  unfold WidthDomain; omega

/-- Admissibility control: `(n, l, r) = (3, 1, 2)` belongs to `OrigDomain`. -/
theorem control_origDomain_3_1_2 : OrigDomain 3 1 2 := by
  unfold OrigDomain; omega

/-- Direct non-vacuity control: `card (GogPentagon 3 1 2) = 3` (verified directly via explicit bijection). -/
theorem control_card_gog_3_1_2 : Fintype.card (GogPentagon 3 1 2) = 3 := by
  have heq : Fintype.card (GogPentagon 3 1 2) = Fintype.card (Fin 3) := by
    refine Fintype.card_congr
      { toFun := fun g =>
          ⟨g.1.entry (mkGogCell 2 0 (by omega) (by omega) (by omega)) - 1, by
            have h1 := g.1.pos (mkGogCell 2 0 (by omega) (by omega) (by omega))
            have h2 := g.1.le_n (mkGogCell 2 0 (by omega) (by omega) (by omega))
            omega⟩
        invFun := fun a =>
          ⟨{ entry := fun p => if p.1.1.val = 2 then a.val + 1 else 1
             pos := fun p => by split_ifs <;> omega
             le_n := fun p => by split_ifs <;> have := a.isLt <;> omega
             row_lt := fun _ _ _ hj1 _ _ => by omega
             col_le := fun r _ _ _ _ _ => by dsimp only [mkGogCell]; split_ifs <;> omega
             diag_le := fun _ _ _ hj1 _ _ => by omega
             right_cap := fun r _ _ _ => by dsimp only [mkGogCell]; split_ifs <;> have := a.isLt <;> omega },
           fun c hc => by
             have h0 : c.1.2.val = 0 := by have := c.1.2.isLt; omega
             have hne : c.1.1.val ≠ 2 := by omega
             simp [hne]⟩
        left_inv := fun g => by
          apply Subtype.ext; ext ⟨⟨r, c⟩, hrc⟩
          have hc0 : c.val = 0 := by have := c.isLt; omega
          have hr_cases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by have := r.isLt; omega
          dsimp only
          rcases hr_cases with h0 | h1 | h2
          · rw [ite_eq_right (by omega)]
            have hg := g.2 ⟨(r, c), hrc⟩ (by dsimp only; omega)
            dsimp only at hg; omega
          · rw [ite_eq_right (by omega)]
            have hg := g.2 ⟨(r, c), hrc⟩ (by dsimp only; omega)
            dsimp only at hg; omega
          · rw [ite_eq_left h2]
            have hcell : mkGogCell (n := 3) (k := 1) 2 0 (by omega) (by omega) (by omega) = ⟨(r, c), hrc⟩ :=
              gogCell_ext (by dsimp only [mkGogCell]; omega) (by dsimp only [mkGogCell]; omega)
            rw [hcell]
            have hpos := g.1.pos ⟨(r, c), hrc⟩; omega
        right_inv := fun a => Fin.ext (by simp) }
  rw [heq, Fintype.card_fin]

/-- Direct non-vacuity control: `card (MagogPentagon 3 1 1) = 3` (verified directly via explicit bijection). -/
theorem control_card_magog_3_1_1 : Fintype.card (MagogPentagon 3 1 1) = 3 := by
  have heq : Fintype.card (MagogPentagon 3 1 1) = Fintype.card (Fin 3) := by
    refine Fintype.card_congr
      { toFun := fun m =>
          ⟨m.entry (mkMagogPentagonCell 0 2 (by omega) (by omega) (by omega) (by omega)) - 1, by
            have h1 := m.pos (mkMagogPentagonCell 0 2 (by omega) (by omega) (by omega) (by omega))
            have h2 := m.top_le (by omega) 2 (by omega) (by omega)
            omega⟩
        invFun := fun a =>
          { entry := fun _ => a.val + 1
            pos := fun _ => Nat.succ_pos _
            row_le := fun _ _ _ _ _ _ _ _ => le_rfl
            col_ge := fun _ _ hi1 _ _ _ _ _ => by omega
            top_le := fun _ c hc hd => by have := a.isLt; omega }
        left_inv := fun m => by
          ext ⟨⟨i, c⟩, hic, hd⟩
          dsimp only at hic hd ⊢
          have hi0 : i.val = 0 := by have := i.isLt; omega
          have hc2 : c.val = 2 := by have := c.isLt; omega
          have hcell : mkMagogPentagonCell (n := 3) (k := 1) (d := 1) 0 2
              (by omega) (by omega) (by omega) (by omega) = ⟨(i, c), hic, hd⟩ := by
            apply Subtype.ext; exact Prod.ext (Fin.ext hi0.symm) (Fin.ext hc2.symm)
          rw [hcell]
          have hpos := m.pos ⟨(i, c), hic, hd⟩; omega
        right_inv := fun a => Fin.ext (by simp) }
  rw [heq, Fintype.card_fin]

/-- Concrete consistency check matching `theorem_1_1_width_domain` at `(n, k, l) = (3, 1, 1)`. -/
theorem control_theorem_1_1_at_3_1_1 :
    Fintype.card (GogPentagon 3 1 2) = 3 ∧ Fintype.card (MagogPentagon 3 1 1) = 3 :=
  ⟨control_card_gog_3_1_2, (theorem_1_1_width_domain control_widthDomain_3_1_1).symm.trans control_card_gog_3_1_2⟩

end BehrendGogMagog
