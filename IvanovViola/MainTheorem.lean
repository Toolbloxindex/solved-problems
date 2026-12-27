module

public import IvanovViola.Comparison

/-!
# Theorem 1: Asymmetric Maximizers of Complex Mod-Five Correlation

This module assembles Sections 2 and 3 to prove Theorem 1 of `PAPER.md` and disprove
Conjecture 2 of Ivanov, Pavlovic, and Viola (*CCC* 2023):

For every positive multiple `n` of 30:
1. For any `a : Fin n -> Bool` with `|a| ≡ 2 (mod 5)`, the witness function
   `p_a(x) = 1_{|x| mod 5 in {0, 1}} + 1_{x = a}` over `ZMod 2` has exact multilinear degree
   `n - 1`, is strictly asymmetric, globally maximizes complex mod-five correlation among all
   F2-polynomials of degree `<= n - 1`, and strictly beats every symmetric F2-polynomial of
   degree `<= n - 1`.
2. Every global maximizer of degree `<= n - 1` is of the form `p_a(x)`, `p_a(x) + 1`,
   `p_a(compCube x)`, or `p_a(compCube x) + 1` for some `a` with `|a| ≡ 2 (mod 5)`, has
   exact degree `n - 1`, and is not symmetric.
3. Consequently, Conjecture 2 of Ivanov, Pavlovic, and Viola is false for every positive
   multiple of 30 (at degree `d = n - 1`).
-/

@[expose] public section


namespace IvanovViola

open scoped BigOperators

lemma pWitness_eq_singleFlip {n : ℕ} (a : Fin n → Bool) :
    pWitness a = singleFlip (basePair (n := n) 0) a := by
  funext x
  unfold pWitness singleFlip basePair baseSet
  rw [zero_add]

/-- Concrete vector of weight 2 in `{0, 1}^n` (for `n >= 2`). -/
def defaultWitnessVec (n : ℕ) : Fin n → Bool :=
  fun i => decide (i.val < 2)

lemma weight_defaultWitnessVec {n : ℕ} (hn : 2 ≤ n) :
    weight (defaultWitnessVec n) = 2 := by
  unfold weight support defaultWitnessVec
  have hEq : Finset.univ.filter (fun i : Fin n => decide (i.val < 2) = true) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hEq, Finset.card_pair]
  intro h
  have hv := congrArg Fin.val h
  simp at hv

lemma exists_weight_mod_five_eq_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : Fin n → Bool, ((weight a : ℕ) : ZMod 5) = 2 := by
  refine ⟨defaultWitnessVec n, ?_⟩
  rw [weight_defaultWitnessVec hn]
  rfl

lemma weight_pos_and_lt_of_mod_five_eq_two {n : ℕ} (h5 : 5 ∣ n)
    {a : Fin n → Bool} (ha : ((weight a : ℕ) : ZMod 5) = 2) :
    0 < weight a ∧ weight a < n := by
  have hle : weight a ≤ n := weight_le a
  have hne0 : weight a ≠ 0 := by
    intro h0
    rw [h0] at ha
    exact (by decide : (0 : ZMod 5) ≠ 2) ha
  have hnen : weight a ≠ n := by
    intro hn_eq
    rw [hn_eq] at ha
    have hn0 : (n : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff n 5).mpr h5
    rw [hn0] at ha
    exact (by decide : (0 : ZMod 5) ≠ 2) ha
  omega

lemma exists_true_and_false_of_weight {n : ℕ} {a : Fin n → Bool}
    (hpos : 0 < weight a) (hlt : weight a < n) :
    (∃ i : Fin n, a i = true) ∧ (∃ j : Fin n, a j = false) := by
  constructor
  · have hne : (support a).Nonempty := Finset.card_pos.mp hpos
    rcases hne with ⟨i, hi⟩
    exact ⟨i, mem_support.mp hi⟩
  · have hne : (support a) ≠ Finset.univ := by
      intro hEq
      have hcard := congrArg Finset.card hEq
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      unfold weight at hlt
      omega
    have hex : ∃ j : Fin n, j ∉ support a := by
      by_contra hall
      push Not at hall
      apply hne
      ext j
      simp [hall j]
    rcases hex with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    cases h : a j
    · rfl
    · exact False.elim (hj (mem_support.mpr h))

lemma isEvenTable_singleFlip_of_not_isEvenTable {n : ℕ}
    {q : (Fin n → Bool) → ZMod 2} (hq : ¬IsEvenTable q) (a : Fin n → Bool) :
    IsEvenTable (singleFlip q a) := by
  rw [isEvenTable_iff_sum_eq_zero] at hq ⊢
  have hq1 : ∑ x : Fin n → Bool, q x = 1 := by
    rcases zmod2_eq_zero_or_one (∑ x : Fin n → Bool, q x) with h0 | h1
    · exact False.elim (hq h0)
    · exact h1
  unfold singleFlip
  rw [Finset.sum_add_distrib]
  simp [hq1]
  decide

/-- Exact degree `n - 1` of any single-bit flip of an odd symmetric table at an interior weight
`0 < |a| < n` (Section 3, final paragraph of PAPER.md). -/
lemma polyDeg_singleFlip_of_isSymmetric {n : ℕ} (hn : 2 ≤ n)
    {q : (Fin n → Bool) → ZMod 2} (hsym : IsSymmetric q) (hodd : ¬IsEvenTable q)
    {a : Fin n → Bool} (hpos : 0 < weight a) (hlt : weight a < n) :
    polyDeg (singleFlip q a) = n - 1 := by
  have heven : IsEvenTable (singleFlip q a) := isEvenTable_singleFlip_of_not_isEvenTable hodd a
  rcases exists_true_and_false_of_weight hpos hlt with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hcoeff_i : anfCoeff (singleFlip q a) (Finset.univ.erase i) =
      anfCoeff q (Finset.univ.erase i) := by
    unfold singleFlip
    rw [anfCoeff_add, anfCoeff_singleton]
    have hnot : ¬(support a ⊆ Finset.univ.erase i) := by
      intro hsub
      have hmem := hsub (mem_support.mpr hi)
      simp at hmem
    simp [hnot]
  have hcoeff_j : anfCoeff (singleFlip q a) (Finset.univ.erase j) =
      anfCoeff q (Finset.univ.erase i) + 1 := by
    unfold singleFlip
    rw [anfCoeff_add, anfCoeff_singleton, anfCoeff_erase_of_isSymmetric hsym j i]
    have hsub : support a ⊆ Finset.univ.erase j := by
      intro k hk
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ k⟩
      intro hkj
      rw [hkj] at hk
      have ht : a j = true := mem_support.mp hk
      rw [hj] at ht
      cases ht
    simp [hsub]
  rcases zmod2_eq_zero_or_one (anfCoeff q (Finset.univ.erase i)) with hc0 | hc1
  · apply polyDeg_eq_pred_of_anfCoeff_erase_ne_zero (by omega) heven j
    rw [hcoeff_j, hc0, zero_add]
    decide
  · apply polyDeg_eq_pred_of_anfCoeff_erase_ne_zero (by omega) heven i
    rw [hcoeff_i, hc1]
    decide

/-- Strict asymmetry of any single-bit flip of a symmetric table at an interior weight
`0 < |a| < n`. -/
lemma not_isSymmetric_singleFlip_of_isSymmetric {n : ℕ}
    {q : (Fin n → Bool) → ZMod 2} (hsym : IsSymmetric q)
    {a : Fin n → Bool} (hpos : 0 < weight a) (hlt : weight a < n) :
    ¬IsSymmetric (singleFlip q a) := by
  rcases exists_true_and_false_of_weight hpos hlt with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  intro hsym_flip
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hne : a ∘ σ ≠ a := by
    intro hEq
    have hval := congrFun hEq i
    dsimp only [Function.comp, σ] at hval
    rw [Equiv.swap_apply_left, hi, hj] at hval
    cases hval
  have h1 := hsym_flip σ a
  unfold singleFlip at h1
  rw [ite_eq_right hne, ite_eq_left rfl, hsym σ a, add_zero] at h1
  have h01 : (0 : ZMod 2) = 1 := by
    have := congrArg (fun t => t - q a) h1
    simp at this
  exact (by decide : (0 : ZMod 2) ≠ 1) h01

lemma polyDeg_add_one_eq_pred {n : ℕ} (hn : 2 ≤ n)
    {p : (Fin n → Bool) → ZMod 2} (heven : IsEvenTable p) (hdeg : polyDeg p = n - 1) :
    polyDeg (fun x => p x + 1) = n - 1 := by
  have heven' : IsEvenTable (fun x => p x + 1) := (isEvenTable_add_const (by omega) p 1).mpr heven
  have hex : ∃ i : Fin n, anfCoeff p (Finset.univ.erase i) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle : polyDeg p ≤ n - 2 := by
      rw [polyDeg_le_iff]
      intro S hS
      have hcard_le : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hcases : S.card = n ∨ S.card = n - 1 := by omega
      rcases hcases with hcard | hcard
      · have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
        rw [hEq]
        exact (polyDeg_le_pred_iff_anfCoeff_univ (by omega) p).mp (le_of_eq hdeg)
      · have hcompl_card : Sᶜ.card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin]
          omega
        rcases Finset.card_eq_one.mp hcompl_card with ⟨i, hi⟩
        have hEq : S = Finset.univ.erase i := by
          ext k
          have hmem : k ∈ Sᶜ ↔ k = i := by rw [hi, Finset.mem_singleton]
          simp only [Finset.mem_compl] at hmem
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          tauto
        rw [hEq]
        exact hall i
    omega
  rcases hex with ⟨i, hi⟩
  apply polyDeg_eq_pred_of_anfCoeff_erase_ne_zero (by omega) heven' i
  rw [anfCoeff_add, anfCoeff_const]
  · simpa using hi
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega

lemma pWitness_compCube_eq {n : ℕ} (h5 : 5 ∣ n) (a : Fin n → Bool) :
    (fun x => pWitness a (compCube x)) = singleFlip (basePair (n := n) 4) (compCube a) := by
  funext x
  rw [pWitness_eq_singleFlip]
  unfold singleFlip
  rw [basePair_four_eq_compCube h5]
  have hiff : compCube x = a ↔ x = compCube a := by
    constructor
    · intro h; rw [← compCube_compCube x, h]
    · intro h; rw [h, compCube_compCube]
  simp [hiff]

lemma Qsum_pWitness {n : ℕ} (h10 : 10 ∣ n) {a : Fin n → Bool}
    (ha : ((weight a : ℕ) : ZMod 5) = 2) :
    Qsum (pWitness a) = Fsum n - 2 * zeta5 ^ 2 := by
  rw [pWitness_eq_singleFlip, Qsum_singleFlip_basePair_zero h10 a, ha]
  unfold repairSign
  have hnot : (2 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
  have hv2 : (2 : ZMod 5).val = 2 := rfl
  rw [ite_eq_right hnot, hv2]
  simp

lemma norm_Qsum_of_isMaximizerForm {n : ℕ} (h10 : 10 ∣ n)
    {p : (Fin n → Bool) → ZMod 2} (hp : IsMaximizerForm p) :
    ‖Qsum p‖ = ‖Fsum n - 2 * zeta5 ^ 2‖ := by
  have h5 : 5 ∣ n := dvd_trans (by decide) h10
  rcases hp with ⟨a, ha, rfl | rfl | rfl | rfl⟩
  · rw [Qsum_pWitness h10 ha]
  · rw [norm_Qsum_add_one, Qsum_pWitness h10 ha]
  · rw [norm_Qsum_compCube h5, Qsum_pWitness h10 ha]
  · rw [norm_Qsum_add_one, norm_Qsum_compCube h5, Qsum_pWitness h10 ha]

lemma polyDeg_pWitness {n : ℕ} (hpos : 0 < n) (h30 : 30 ∣ n)
    {a : Fin n → Bool} (ha : ((weight a : ℕ) : ZMod 5) = 2) :
    polyDeg (pWitness a) = n - 1 := by
  have hn30 : 30 ≤ n := Nat.le_of_dvd hpos h30
  have h5 : 5 ∣ n := dvd_trans (by decide) h30
  have h15 : 15 ∣ n := dvd_trans (by decide) h30
  have hw := weight_pos_and_lt_of_mod_five_eq_two h5 ha
  rw [pWitness_eq_singleFlip]
  exact polyDeg_singleFlip_of_isSymmetric (by omega) (isSymmetric_basePair 0)
    (not_isEvenTable_basePair_zero hpos h15) hw.1 hw.2

lemma not_isSymmetric_pWitness {n : ℕ} (h5 : 5 ∣ n)
    {a : Fin n → Bool} (ha : ((weight a : ℕ) : ZMod 5) = 2) :
    ¬IsSymmetric (pWitness a) := by
  have hw := weight_pos_and_lt_of_mod_five_eq_two h5 ha
  rw [pWitness_eq_singleFlip]
  exact not_isSymmetric_singleFlip_of_isSymmetric (isSymmetric_basePair 0) hw.1 hw.2

lemma polyDeg_of_isMaximizerForm {n : ℕ} (hpos : 0 < n) (h30 : 30 ∣ n)
    {p : (Fin n → Bool) → ZMod 2} (hp : IsMaximizerForm p) :
    polyDeg p = n - 1 := by
  have hn30 : 30 ≤ n := Nat.le_of_dvd hpos h30
  have h5 : 5 ∣ n := dvd_trans (by decide) h30
  have h15 : 15 ∣ n := dvd_trans (by decide) h30
  rcases hp with ⟨a, ha, rfl | rfl | rfl | rfl⟩
  · exact polyDeg_pWitness hpos h30 ha
  · have hdeg := polyDeg_pWitness hpos h30 ha
    have heven := (polyDeg_le_pred_iff_isEvenTable (by omega) _).mp (le_of_eq hdeg)
    exact polyDeg_add_one_eq_pred (by omega) heven hdeg
  · rw [pWitness_compCube_eq h5 a]
    have hw := weight_pos_and_lt_of_mod_five_eq_two h5 ha
    have hwc : 0 < weight (compCube a) ∧ weight (compCube a) < n := by
      rw [weight_compCube]
      omega
    exact polyDeg_singleFlip_of_isSymmetric (by omega) (isSymmetric_basePair 4)
      (not_isEvenTable_basePair_four hpos h15) hwc.1 hwc.2
  · have hdeg_c : polyDeg (fun x => pWitness a (compCube x)) = n - 1 := by
      rw [pWitness_compCube_eq h5 a]
      have hw := weight_pos_and_lt_of_mod_five_eq_two h5 ha
      have hwc : 0 < weight (compCube a) ∧ weight (compCube a) < n := by
        rw [weight_compCube]
        omega
      exact polyDeg_singleFlip_of_isSymmetric (by omega) (isSymmetric_basePair 4)
        (not_isEvenTable_basePair_four hpos h15) hwc.1 hwc.2
    have heven_c := (polyDeg_le_pred_iff_isEvenTable (by omega) _).mp (le_of_eq hdeg_c)
    exact polyDeg_add_one_eq_pred (by omega) heven_c hdeg_c

lemma not_isSymmetric_of_isMaximizerForm {n : ℕ} (h5 : 5 ∣ n)
    {p : (Fin n → Bool) → ZMod 2} (hp : IsMaximizerForm p) :
    ¬IsSymmetric p := by
  rcases hp with ⟨a, ha, rfl | rfl | rfl | rfl⟩
  · exact not_isSymmetric_pWitness h5 ha
  · rw [isSymmetric_add_const_iff]
    exact not_isSymmetric_pWitness h5 ha
  · rw [isSymmetric_compCube_iff]
    exact not_isSymmetric_pWitness h5 ha
  · rw [isSymmetric_add_const_iff, isSymmetric_compCube_iff]
    exact not_isSymmetric_pWitness h5 ha

/-- Core classification: any maximizer of `‖Qsum‖` over even truth tables for a positive multiple
`n` of 30 satisfies `IsMaximizerForm`. -/
lemma isMaximizerForm_of_norm_Qsum_maximizer {n : ℕ} (hpos : 0 < n) (h30 : 30 ∣ n)
    {p : (Fin n → Bool) → ZMod 2} (hp_even : IsEvenTable p)
    (hmax : ∀ q : (Fin n → Bool) → ZMod 2, IsEvenTable q → ‖Qsum q‖ ≤ ‖Qsum p‖) :
    IsMaximizerForm p := by
  have hn30 : 30 ≤ n := Nat.le_of_dvd hpos h30
  have h5 : 5 ∣ n := dvd_trans (by decide) h30
  have h10 : 10 ∣ n := dvd_trans (by decide) h30
  have h15 : 15 ∣ n := dvd_trans (by decide) h30
  rcases exists_weight_mod_five_eq_two (n := n) (by omega) with ⟨a0, ha0⟩
  have hge_target : ‖Fsum n - 2 * zeta5 ^ 2‖ ≤ ‖Qsum p‖ := by
    have ha0_even : IsEvenTable (pWitness a0) := by
      have hdeg := polyDeg_pWitness hpos h30 ha0
      exact (polyDeg_le_pred_iff_isEvenTable (by omega) _).mp (le_of_eq hdeg)
    have hle := hmax (pWitness a0) ha0_even
    rwa [Qsum_pWitness h10 ha0] at hle
  rcases maximizer_eq_basePair_or_singleFlip (by omega) hp_even hmax with ⟨k, b, hform⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
    have hd := zmod5_exhaust 0 k
    simpa using hd
  have hnorm_add_b : ∀ f : (Fin n → Bool) → ZMod 2, ‖Qsum (fun x => f x + b)‖ = ‖Qsum f‖ := by
    intro f
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp
    · exact norm_Qsum_add_one f
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · rcases hform with ⟨heven0, _⟩ | ⟨_, a, rfl⟩
    · exact False.elim (not_isEvenTable_basePair_zero hpos h15 heven0)
    · have hnorm_eq : ‖Qsum (fun x => singleFlip (basePair (n := n) 0) a x + b)‖ =
          ‖Fsum n - 2 * (repairSign ((weight a : ℕ) : ZMod 5) : ℂ) *
            zeta5 ^ ((weight a : ℕ) : ZMod 5).val‖ := by
        rw [hnorm_add_b, Qsum_singleFlip_basePair_zero h10 a]
      have ha2 : ((weight a : ℕ) : ZMod 5) = 2 := by
        by_contra hne
        have hlt := norm_repair_lt_two hn30 h10 hne
        linarith
      refine ⟨a, ha2, ?_⟩
      rcases zmod2_eq_zero_or_one b with rfl | rfl
      · left
        funext x
        rw [pWitness_eq_singleFlip]
        simp
      · right; left
        funext x
        rw [pWitness_eq_singleFlip]
  · rcases hform with ⟨_, rfl⟩ | ⟨hodd1, _⟩
    · have hnorm_eq : ‖Qsum (fun x => basePair (n := n) 1 x + b)‖ = ‖Gsum n‖ := by
        rw [hnorm_add_b, Qsum_basePair_one h10]
      have hlt := norm_Gsum_lt_repaired_Fsum hn30 h10
      linarith
    · exact False.elim (hodd1 (isEvenTable_basePair_one hpos h15))
  · rcases hform with ⟨_, rfl⟩ | ⟨hodd2, _⟩
    · have hnorm_eq : ‖Qsum (fun x => basePair (n := n) 2 x + b)‖ = ‖Hsum n‖ := by
        rw [hnorm_add_b, Qsum_basePair_two h10]
      have hlt := norm_Hsum_lt_repaired_Fsum hn30 h10
      linarith
    · exact False.elim (hodd2 (isEvenTable_basePair_two hpos h15))
  · rcases hform with ⟨_, rfl⟩ | ⟨hodd3, _⟩
    · have hnorm_eq : ‖Qsum (fun x => basePair (n := n) 3 x + b)‖ = ‖Gsum n‖ := by
        rw [hnorm_add_b, basePair_three_eq_compCube h5, norm_Qsum_compCube h5, Qsum_basePair_one h10]
      have hlt := norm_Gsum_lt_repaired_Fsum hn30 h10
      linarith
    · exact False.elim (hodd3 (isEvenTable_basePair_three hpos h15))
  · rcases hform with ⟨heven4, _⟩ | ⟨_, a, rfl⟩
    · exact False.elim (not_isEvenTable_basePair_four hpos h15 heven4)
    · set a' : Fin n → Bool := compCube a
      have hrew : (fun x => singleFlip (basePair (n := n) 4) a x + b) =
          fun x => pWitness a' (compCube x) + b := by
        funext x
        have hx := congrFun (pWitness_compCube_eq h5 a') x
        rw [hx]
        simp [a']
      have hnorm_eq : ‖Qsum (fun x => singleFlip (basePair (n := n) 4) a x + b)‖ =
          ‖Fsum n - 2 * (repairSign ((weight a' : ℕ) : ZMod 5) : ℂ) *
            zeta5 ^ ((weight a' : ℕ) : ZMod 5).val‖ := by
        rw [hrew, hnorm_add_b, norm_Qsum_compCube h5, pWitness_eq_singleFlip,
          Qsum_singleFlip_basePair_zero h10 a']
      have ha'2 : ((weight a' : ℕ) : ZMod 5) = 2 := by
        by_contra hne
        have hlt := norm_repair_lt_two hn30 h10 hne
        linarith
      refine ⟨a', ha'2, ?_⟩
      rcases zmod2_eq_zero_or_one b with rfl | rfl
      · right; right; left
        rw [hrew]
        funext x
        simp
      · right; right; right
        exact hrew

/-- Existence of a global maximizer of `‖Qsum‖` over all even truth tables, proving the sharp
upper bound `‖Qsum q‖ <= ‖Fsum n - 2 z^2‖` for every even truth table `q`. -/
lemma norm_Qsum_le_repaired_Fsum {n : ℕ} (hpos : 0 < n) (h30 : 30 ∣ n)
    {q : (Fin n → Bool) → ZMod 2} (hq_even : IsEvenTable q) :
    ‖Qsum q‖ ≤ ‖Fsum n - 2 * zeta5 ^ 2‖ := by
  classical
  have h10 : 10 ∣ n := dvd_trans (by decide) h30
  let E : Finset ((Fin n → Bool) → ZMod 2) := Finset.univ.filter IsEvenTable
  have hE_nonempty : E.Nonempty := ⟨q, by simp [E, hq_even]⟩
  rcases Finset.exists_max_image E (fun f => ‖Qsum f‖) hE_nonempty with ⟨pMax, hpMax_mem, hpMax⟩
  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hpMax_mem hpMax
  have hform : IsMaximizerForm pMax :=
    isMaximizerForm_of_norm_Qsum_maximizer hpos h30 hpMax_mem hpMax
  have hval : ‖Qsum pMax‖ = ‖Fsum n - 2 * zeta5 ^ 2‖ :=
    norm_Qsum_of_isMaximizerForm h10 hform
  rw [← hval]
  exact hpMax q hq_even

/-- **Theorem 1 (Verbatim Headline Theorem of `PAPER.md`):**
For every positive multiple `n` of 30:
1. For every `a : Fin n -> Bool` with `|a| ≡ 2 (mod 5)`, `p_a` has exact multilinear degree
   `n - 1`, is asymmetric, maximizes complex mod-five correlation `C` among all polynomials of
   degree `<= n - 1`, and strictly exceeds `C(s)` for every symmetric polynomial `s` of degree
   `<= n - 1`.
2. A polynomial `p` of degree `<= n - 1` maximizes `C` iff `p` is one of `p_a(x)`, `p_a(x) + 1`,
   `p_a(compCube x)`, or `p_a(compCube x) + 1` for some `a` with `|a| ≡ 2 (mod 5)`.
3. Every maximizer of degree `<= n - 1` has exact degree `n - 1` and is strictly asymmetric. -/
theorem theorem1_asymmetric_maximizers {n : ℕ} (hpos : 0 < n) (h30 : 30 ∣ n) :
    (∀ a : Fin n → Bool, ((weight a : ℕ) : ZMod 5) = 2 →
      polyDeg (pWitness a) = n - 1 ∧
      ¬IsSymmetric (pWitness a) ∧
      (∀ q : (Fin n → Bool) → ZMod 2, polyDeg q ≤ n - 1 →
        correlation q ≤ correlation (pWitness a)) ∧
      (∀ s : (Fin n → Bool) → ZMod 2, polyDeg s ≤ n - 1 → IsSymmetric s →
        correlation s < correlation (pWitness a))) ∧
    (∀ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ n - 1 →
      ((∀ q : (Fin n → Bool) → ZMod 2, polyDeg q ≤ n - 1 →
        correlation q ≤ correlation p) ↔ IsMaximizerForm p)) ∧
    (∀ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ n - 1 →
      (∀ q : (Fin n → Bool) → ZMod 2, polyDeg q ≤ n - 1 →
        correlation q ≤ correlation p) →
      polyDeg p = n - 1 ∧ ¬IsSymmetric p) := by
  have hn1 : 1 ≤ n := hpos
  have h5 : 5 ∣ n := dvd_trans (by decide) h30
  have h10 : 10 ∣ n := dvd_trans (by decide) h30
  have hchar : ∀ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ n - 1 →
      ((∀ q : (Fin n → Bool) → ZMod 2, polyDeg q ≤ n - 1 →
        correlation q ≤ correlation p) ↔ IsMaximizerForm p) := by
    intro p hp_deg
    have hp_even : IsEvenTable p := (polyDeg_le_pred_iff_isEvenTable hn1 p).mp hp_deg
    constructor
    · intro hmax
      apply isMaximizerForm_of_norm_Qsum_maximizer hpos h30 hp_even
      intro q hq_even
      have hq_deg : polyDeg q ≤ n - 1 := (polyDeg_le_pred_iff_isEvenTable hn1 q).mpr hq_even
      exact (correlation_le_iff_norm_Qsum_le q p).mp (hmax q hq_deg)
    · intro hform q hq_deg
      have hq_even : IsEvenTable q := (polyDeg_le_pred_iff_isEvenTable hn1 q).mp hq_deg
      rw [correlation_le_iff_norm_Qsum_le, norm_Qsum_of_isMaximizerForm h10 hform]
      exact norm_Qsum_le_repaired_Fsum hpos h30 hq_even
  refine ⟨?_, hchar, ?_⟩
  · intro a ha
    have hdeg := polyDeg_pWitness hpos h30 ha
    have hasym := not_isSymmetric_pWitness h5 ha
    have hform : IsMaximizerForm (pWitness a) := ⟨a, ha, Or.inl rfl⟩
    have hmax : ∀ q : (Fin n → Bool) → ZMod 2, polyDeg q ≤ n - 1 →
        correlation q ≤ correlation (pWitness a) :=
      (hchar (pWitness a) (le_of_eq hdeg)).mpr hform
    refine ⟨hdeg, hasym, hmax, ?_⟩
    intro s hs_deg hs_sym
    refine lt_of_le_of_ne (hmax s hs_deg) ?_
    intro hEq
    have hs_max : ∀ q : (Fin n → Bool) → ZMod 2, polyDeg q ≤ n - 1 →
        correlation q ≤ correlation s := by
      intro q hq_deg
      rw [hEq]
      exact hmax q hq_deg
    have hs_form : IsMaximizerForm s := (hchar s hs_deg).mp hs_max
    exact not_isSymmetric_of_isMaximizerForm h5 hs_form hs_sym
  · intro p hp_deg hmax
    have hform : IsMaximizerForm p := (hchar p hp_deg).mp hmax
    exact ⟨polyDeg_of_isMaximizerForm hpos h30 hform,
      not_isSymmetric_of_isMaximizerForm h5 hform⟩

/-- **Disproof of Conjecture 2 of Ivanov, Pavlovic, and Viola (*CCC* 2023):**
1. For every positive multiple `n` of 30, there exists an F2-polynomial `p` of degree `<= n - 1`
   whose complex mod-five correlation strictly beats every symmetric F2-polynomial of degree
   `<= n - 1`.
2. In particular, the universal symmetric-attainment statement of Conjecture 2 is false. -/
theorem conjecture2_disproved :
    (∀ n : ℕ, 0 < n → 30 ∣ n →
      ∃ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ n - 1 ∧
        ∀ s : (Fin n → Bool) → ZMod 2, polyDeg s ≤ n - 1 → IsSymmetric s →
          correlation s < correlation p) ∧
    ¬(∀ (n d : ℕ), ∃ s : (Fin n → Bool) → ZMod 2,
        polyDeg s ≤ d ∧ IsSymmetric s ∧
        ∀ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ d → correlation p ≤ correlation s) := by
  have hfamily : ∀ n : ℕ, 0 < n → 30 ∣ n →
      ∃ p : (Fin n → Bool) → ZMod 2, polyDeg p ≤ n - 1 ∧
        ∀ s : (Fin n → Bool) → ZMod 2, polyDeg s ≤ n - 1 → IsSymmetric s →
          correlation s < correlation p := by
    intro n hpos h30
    have hn30 : 30 ≤ n := Nat.le_of_dvd hpos h30
    rcases exists_weight_mod_five_eq_two (n := n) (by omega) with ⟨a, ha⟩
    have h1 := (theorem1_asymmetric_maximizers hpos h30).1 a ha
    exact ⟨pWitness a, le_of_eq h1.1, h1.2.2.2⟩
  refine ⟨hfamily, ?_⟩
  intro hconj
  rcases hconj 30 29 with ⟨s, hs_deg, hs_sym, hs_max⟩
  rcases hfamily 30 (by decide) (dvd_refl 30) with ⟨p, hp_deg, hp_gt⟩
  have hlt : correlation s < correlation p := hp_gt s hs_deg hs_sym
  have hle : correlation p ≤ correlation s := hs_max p hp_deg
  linarith

end IvanovViola
