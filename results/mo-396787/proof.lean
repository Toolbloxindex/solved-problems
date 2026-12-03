import OMAStatements.S_mo_396787

namespace Mo396787

open Polynomial
open scoped ComplexConjugate

noncomputable abbrev moStar : ℂ[X] →+* ℂ[X] := Polynomial.mapRingHom (starRingEnd ℂ)
noncomputable abbrev moLin (r : ℂ) : ℂ[X] := X - C r

@[simp] lemma mo_conj_conj (z : ℂ) : conj (conj z) = z := star_star z

lemma mo_evalStar (p : ℂ[X]) (z : ℂ) :
    (moStar p).eval z = conj (p.eval (conj z)) := by
  change (p.map (starRingEnd ℂ)).eval z = _
  rw [Polynomial.eval_map]
  simpa only [mo_conj_conj] using
    (Polynomial.eval₂_at_apply (p := p) (starRingEnd ℂ) (conj z))

lemma mo_starLin (z : ℂ) : moStar (moLin z) = moLin (conj z) := by
  change (moLin z).map (starRingEnd ℂ) = _
  simp [moLin]

lemma mo_starC (z : ℂ) : moStar (C z) = C (conj z) := by
  exact Polynomial.map_C _

lemma mo_starStar (p : ℂ[X]) : moStar (moStar p) = p := by
  ext j
  change ((p.map (starRingEnd ℂ)).map (starRingEnd ℂ)).coeff j = _
  simp

lemma mo_evalLin (z r : ℂ) : (moLin r).eval z = z - r := by
  simp [moLin]

lemma mo_linNe (z : ℂ) : moLin z ≠ 0 := by
  intro h
  have hh := natDegree_X_sub_C z
  change (moLin z).natDegree = 1 at hh
  rw [h, natDegree_zero] at hh
  omega

lemma mo_eq_of_real (p q : ℂ[X])
    (h : ∀ t : ℝ, p.eval (t : ℂ) = q.eval (t : ℂ)) : p = q := by
  apply eq_of_infinite_eval_eq
  exact (Set.infinite_range_of_injective Complex.ofReal_injective).mono (by
    rintro z ⟨t, rfl⟩
    exact h t)

lemma mo_star_of_real (p : ℂ[X]) (h : ∀ t : ℝ, (p.eval (t : ℂ)).im = 0) :
    moStar p = p := by
  apply mo_eq_of_real
  intro t
  rw [mo_evalStar, Complex.conj_ofReal]
  apply Complex.ext
  · simp
  · simp [h t]

lemma mo_real_of_star (p : ℂ[X]) (h : moStar p = p) (t : ℝ) :
    (p.eval (t : ℂ)).im = 0 := by
  have he : conj (p.eval (t : ℂ)) = p.eval (t : ℂ) := by
    simpa only [h, Complex.conj_ofReal] using (mo_evalStar p (t : ℂ)).symm
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  linarith

lemma mo_cont_reEval (p : ℂ[X]) : Continuous (fun t : ℝ => (p.eval (t : ℂ)).re) :=
  Complex.continuous_re.comp (p.continuous.comp Complex.continuous_ofReal)

lemma mo_conjFactor_ne (r : ℂ) : moLin r * moLin (conj r) ≠ 0 :=
  mul_ne_zero (mo_linNe _) (mo_linNe _)

lemma mo_conjFactor_star (r : ℂ) : moStar (moLin r * moLin (conj r)) =
    moLin r * moLin (conj r) := by
  rw [map_mul, mo_starLin, mo_starLin, mo_conj_conj, mul_comm]

lemma mo_quotient_pos {p s : ℂ[X]} {r : ℂ}
    (hps : p = (moLin r * moLin (conj r)) * s) (hstar : moStar p = p)
    (hpos : ∀ t : ℝ, 0 ≤ (p.eval (t : ℂ)).re) :
    moStar s = s ∧ ∀ t : ℝ, 0 ≤ (s.eval (t : ℂ)).re := by
  have hs : moStar s = s := by
    apply mul_left_cancel₀ (mo_conjFactor_ne r)
    rw [hps, map_mul, mo_conjFactor_star] at hstar
    exact hstar
  refine ⟨hs, ?_⟩
  let A : Set ℝ := {t | 0 ≤ (s.eval (t : ℂ)).re}
  have hc : IsClosed A := isClosed_le continuous_const (mo_cont_reEval s)
  have hsub : ({r.re} : Set ℝ)ᶜ ⊆ A := by
    intro t ht
    have hne : (t : ℂ) - r ≠ 0 := by
      intro he
      apply ht
      simpa using congrArg Complex.re (sub_eq_zero.mp he)
    have hconj : (t : ℂ) - conj r = conj ((t : ℂ) - r) := by
      rw [map_sub, Complex.conj_ofReal]
    have hp := hpos t
    rw [hps, eval_mul, eval_mul, mo_evalLin, mo_evalLin, hconj,
      Complex.mul_conj] at hp
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hp
    exact nonneg_of_mul_nonneg_right hp (Complex.normSq_pos.mpr hne)
  have hcl := closure_minimal hsub hc
  rw [closure_compl_singleton] at hcl
  exact fun t => hcl (Set.mem_univ t)

lemma mo_double_real_root {p s : ℂ[X]} (a : ℝ)
    (hps : p = moLin (a : ℂ) * s) (hstar : moStar p = p)
    (hpos : ∀ t : ℝ, 0 ≤ (p.eval (t : ℂ)).re) : s.eval (a : ℂ) = 0 := by
  have hs : moStar s = s := by
    apply mul_left_cancel₀ (mo_linNe (a : ℂ))
    simpa only [hps, map_mul, mo_starLin, Complex.conj_ofReal] using hstar
  have hp (t : ℝ) : 0 ≤ (t - a) * (s.eval (t : ℂ)).re := by
    simpa only [hps, eval_mul, mo_evalLin, ← Complex.ofReal_sub,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hpos t
  have hu : Set.Iio a ⊆ {t : ℝ | (s.eval (t : ℂ)).re ≤ 0} := by
    intro t ht
    exact nonpos_of_mul_nonneg_right (hp t) (sub_neg.mpr ht)
  have hl : Set.Ioi a ⊆ {t : ℝ | 0 ≤ (s.eval (t : ℂ)).re} := by
    intro t ht
    exact nonneg_of_mul_nonneg_right (hp t) (sub_pos.mpr ht)
  have hu' := closure_minimal hu (isClosed_le (mo_cont_reEval s) continuous_const)
  have hl' := closure_minimal hl (isClosed_le continuous_const (mo_cont_reEval s))
  rw [closure_Iio] at hu'
  rw [closure_Ioi] at hl'
  apply Complex.ext
  · exact le_antisymm (hu' (Set.mem_Iic.mpr le_rfl)) (hl' (Set.mem_Ici.mpr le_rfl))
  · simpa using mo_real_of_star s hs a

lemma mo_twoFactor {p : ℂ[X]} {r : ℂ} (hr : p.eval r = 0)
    (hstar : moStar p = p) (hpos : ∀ t : ℝ, 0 ≤ (p.eval (t : ℂ)).re) :
    ∃ s, p = (moLin r * moLin (conj r)) * s := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot r from hr)
  have hqroot : q.eval (conj r) = 0 := by
    by_cases h : conj r = r
    · have hri : r.im = 0 := by
        have hh := congrArg Complex.im h
        simp only [Complex.conj_im] at hh
        linarith
      have hre : (r.re : ℂ) = r := Complex.ext (by simp) (by simp [hri])
      rw [h, ← hre]
      apply mo_double_real_root r.re _ hstar hpos
      rwa [hre]
    · have hcr : p.eval (conj r) = 0 := by
        rw [← hstar, mo_evalStar, mo_conj_conj, hr, map_zero]
      rw [hq, eval_mul, mo_evalLin] at hcr
      exact (mul_eq_zero.mp hcr).resolve_left (sub_ne_zero.mpr h)
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr (show q.IsRoot (conj r) from hqroot)
  exact ⟨s, by rw [hq, hs, mul_assoc]⟩

lemma mo_existsFactor (p : ℂ[X]) (hstar : moStar p = p)
    (hpos : ∀ t : ℝ, 0 ≤ (p.eval (t : ℂ)).re) :
    ∃ q : ℂ[X], p = q * moStar q ∧
      (q ≠ 0 → ∀ z : ℂ, 0 < z.im → q.eval z ≠ 0) := by
  generalize hn : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases he : n = 0
    · have hp := eq_C_of_natDegree_eq_zero (hn.trans he)
      have hr : 0 ≤ (p.coeff 0).re := by
        have ht := hpos 0
        rwa [hp, eval_C] at ht
      have hi : (p.coeff 0).im = 0 := by
        have ht := mo_real_of_star p hstar 0
        rwa [hp, eval_C] at ht
      let a : ℂ := Real.sqrt (p.coeff 0).re
      have ha : a * conj a = p.coeff 0 := by
        change (Real.sqrt (p.coeff 0).re : ℂ) * conj (Real.sqrt (p.coeff 0).re : ℂ) = _
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hr]
        exact Complex.ext (by simp) (by simp [hi])
      refine ⟨C a, ?_, ?_⟩
      · rw [mo_starC, ← C_mul, ha]
        exact hp
      · intro hh z _
        simpa using hh
    · have hd : p.degree ≠ 0 := by
        intro hd
        change p.degree = (↑(0 : ℕ) : WithBot ℕ) at hd
        exact he (hn.symm.trans (natDegree_eq_of_degree_eq_some hd))
      obtain ⟨r, hr⟩ := (IsAlgClosed.splits p).exists_eval_eq_zero hd
      let a := if 0 < r.im then conj r else r
      have ha : p.eval a = 0 := by
        by_cases h : 0 < r.im
        · rw [show a = conj r from if_pos h, ← hstar, mo_evalStar, mo_conj_conj, hr, map_zero]
        · simpa [a, h] using hr
      have hal : a.im ≤ 0 := by
        by_cases h : 0 < r.im
        · simpa [a, h] using h.le
        · simpa [a, h] using le_of_not_gt h
      obtain ⟨s, hs⟩ := mo_twoFactor ha hstar hpos
      have hsn : s ≠ 0 := by
        intro hh
        simp [hs, hh] at hn
        exact he hn.symm
      have hds : s.natDegree < n := by
        rw [hs, natDegree_mul (mo_conjFactor_ne _) hsn,
          natDegree_mul (mo_linNe _) (mo_linNe _), natDegree_X_sub_C,
          natDegree_X_sub_C] at hn
        omega
      obtain ⟨q, hq, hqr⟩ := ih _ hds s (mo_quotient_pos hs hstar hpos).1
        (mo_quotient_pos hs hstar hpos).2 rfl
      refine ⟨moLin a * q, ?_, ?_⟩
      · rw [hs, hq, map_mul, mo_starLin]
        ring
      · intro hqn z hz
        rw [eval_mul, mo_evalLin]
        apply mul_ne_zero
        · intro hh
          have hai := congrArg Complex.im (sub_eq_zero.mp hh)
          linarith
        · exact hqr (fun hh => hqn (by simp [hh])) z hz
lemma mo_degStar (p : ℂ[X]) : (moStar p).natDegree = p.natDegree := by
  exact Polynomial.natDegree_map_eq_of_injective (f := starRingEnd ℂ)
    (fun x y h => by simpa using congrArg (starRingEnd ℂ) h) p

def moOuter (q : ℂ[X]) : Prop :=
  q ≠ 0 → ∀ z : ℂ, 0 < z.im → q.eval z ≠ 0

lemma mo_outer_of_mul {p q : ℂ[X]} (hp : p ≠ 0)
    (h : moOuter (p * q)) : moOuter q := by
  intro hq z hz hzero
  apply h (mul_ne_zero hp hq) z hz
  simp [hzero]

lemma mo_equal_up_to_constant (q r : ℂ[X]) (hq : moOuter q) (hr : moOuter r)
    (hqn : q ≠ 0) (hrn : r ≠ 0) (h : q * moStar q = r * moStar r) :
    ∃ a : ℂ, q = C a * r := by
  generalize hn : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing q r with
  | h n ih =>
    by_cases hz : n = 0
    · have hqdeg : q.natDegree = 0 := hn.trans hz
      have hstar_ne (p : ℂ[X]) (hp : p ≠ 0) : moStar p ≠ 0 := by
        intro he
        apply hp
        rw [← mo_starStar p, he, map_zero]
      have hdeg := congrArg natDegree h
      rw [natDegree_mul hqn (hstar_ne q hqn), natDegree_mul hrn (hstar_ne r hrn),
        mo_degStar, mo_degStar] at hdeg
      have hrdeg : r.natDegree = 0 := by omega
      have hrc : r.coeff 0 ≠ 0 := by
        intro he
        exact hrn ((eq_C_of_natDegree_eq_zero hrdeg).trans (by simp [he]))
      refine ⟨q.coeff 0 / r.coeff 0, ?_⟩
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hqdeg]
      conv_rhs => rw [eq_C_of_natDegree_eq_zero hrdeg]
      rw [coeff_C_zero, ← C_mul, div_mul_cancel₀ _ hrc]
    · have hd : q.degree ≠ 0 := by
        intro hd
        change q.degree = (↑(0 : ℕ) : WithBot ℕ) at hd
        exact hz (hn.symm.trans (natDegree_eq_of_degree_eq_some hd))
      obtain ⟨v, hv⟩ := (IsAlgClosed.splits q).exists_eval_eq_zero hd
      have hvi : v.im ≤ 0 := le_of_not_gt (fun h => hq hqn v h hv)
      have hvr : r.eval v = 0 := by
        have he := congrArg (eval v) h
        simp only [eval_mul, hv, zero_mul] at he
        rcases mul_eq_zero.mp he.symm with hh | hh
        · exact hh
        · rw [mo_evalStar] at hh
          have hg : r.eval (conj v) = 0 := by
            simpa using congrArg (starRingEnd ℂ) hh
          by_cases h0 : v.im = 0
          · rwa [show conj v = v from Complex.ext (by simp) (by simp [h0])] at hg
          · have hpos : 0 < (conj v).im := by
              rw [Complex.conj_im]
              exact neg_pos.mpr (lt_of_le_of_ne hvi h0)
            exact False.elim (hr hrn _ hpos hg)
      obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr (show q.IsRoot v from hv)
      obtain ⟨r', hr'⟩ := dvd_iff_isRoot.mpr (show r.IsRoot v from hvr)
      have hqn' : q' ≠ 0 := fun hh => hqn (by simp [hq', hh])
      have hrn' : r' ≠ 0 := fun hh => hrn (by simp [hr', hh])
      have hnew : q' * moStar q' = r' * moStar r' := by
        apply mul_left_cancel₀ (mo_conjFactor_ne v)
        rw [hq', hr', map_mul, map_mul, mo_starLin] at h
        calc
          _ = (moLin v * q') * (moLin (conj v) * moStar q') := by ring
          _ = (moLin v * r') * (moLin (conj v) * moStar r') := h
          _ = _ := by ring
      have hlt : q'.natDegree < n := by
        rw [hq', natDegree_mul (mo_linNe _) hqn', natDegree_X_sub_C] at hn
        omega
      obtain ⟨a, ha⟩ := ih _ hlt q' r'
        (mo_outer_of_mul (mo_linNe v) (hq' ▸ hq))
        (mo_outer_of_mul (mo_linNe v) (hr' ▸ hr)) hqn' hrn' hnew rfl
      refine ⟨a, ?_⟩
      rw [hq', hr', ha]
      ring

def moNormal (q : ℂ[X]) : Prop :=
  0 ≤ (q.eval Complex.I).re ∧ (q.eval Complex.I).im = 0

lemma mo_norm_unique {q r : ℂ[X]} (hq : moOuter q) (hr : moOuter r)
    (hqN : moNormal q) (hrN : moNormal r) (h : q * moStar q = r * moStar r) :
    q = r := by
  have hstar_ne (p : ℂ[X]) (hp : p ≠ 0) : moStar p ≠ 0 := by
    intro he
    apply hp
    rw [← mo_starStar p, he, map_zero]
  by_cases hqn : q = 0
  · have hh : r = 0 := by
      by_contra hn
      apply mul_ne_zero hn (hstar_ne r hn)
      simpa [hqn] using h.symm
    rw [hqn, hh]
  have hrn : r ≠ 0 := by
    intro hh
    exact mul_ne_zero hqn (hstar_ne q hqn) (by simpa [hh] using h)
  obtain ⟨a, ha⟩ := mo_equal_up_to_constant q r hq hr hqn hrn h
  have hh : C (a * conj a) = (1 : ℂ[X]) := by
    apply mul_right_cancel₀ (mul_ne_zero hrn (hstar_ne r hrn))
    rw [ha, map_mul, mo_starC] at h
    calc
      _ = (C a * r) * (C (conj a) * moStar r) := by rw [C_mul]; ring
      _ = _ := by simpa using h
  have hau : a * conj a = 1 := by
    simpa using congrArg (eval 0) hh
  have hre : 0 < (r.eval Complex.I).re := by
    refine lt_of_le_of_ne hrN.1 (fun he => ?_)
    apply hr hrn Complex.I (by simp)
    exact Complex.ext (by simpa using he.symm) (by simpa using hrN.2)
  have he := congrArg (eval Complex.I) ha
  simp only [eval_mul, eval_C] at he
  have hei := congrArg Complex.im he
  have her := congrArg Complex.re he
  simp only [Complex.mul_im, hrN.2, mul_zero, zero_add, hqN.2] at hei
  simp only [Complex.mul_re, hrN.2, mul_zero, sub_zero] at her
  have hai : a.im = 0 := (mul_eq_zero.mp hei.symm).resolve_right (ne_of_gt hre)
  have har := nonneg_of_mul_nonneg_left (her ▸ hqN.1) hre
  have hasq := congrArg Complex.re hau
  simp [Complex.mul_re, hai] at hasq
  have hone : a = 1 := Complex.ext (by change a.re = 1; nlinarith) (by simpa using hai)
  simpa [hone] using ha

lemma mo_exists_normal (p : ℂ[X]) (hstar : moStar p = p)
    (hpos : ∀ t : ℝ, 0 ≤ (p.eval (t : ℂ)).re) :
    ∃ q : ℂ[X], p = q * moStar q ∧ moOuter q ∧ moNormal q := by
  obtain ⟨q, hq, hqo⟩ := mo_existsFactor p hstar hpos
  by_cases hqn : q = 0
  · exact ⟨q, hq, hqo, by simp [hqn, moNormal]⟩
  let v : ℂ := q.eval Complex.I
  have hv : v ≠ 0 := hqo hqn Complex.I (by simp)
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let a : ℂ := (‖v‖ : ℂ) / v
  have hav : a * v = (‖v‖ : ℂ) := div_mul_cancel₀ _ hv
  have han : ‖a‖ = 1 := by simp [a, Complex.norm_real, hnv]
  have hau : a * conj a = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, han]; norm_num
  have ha0 : a ≠ 0 := by intro hh; simp [hh] at hau
  refine ⟨C a * q, ?_, ?_, ?_⟩
  · rw [hq, map_mul, mo_starC]
    calc
      q * moStar q = C (a * conj a) * (q * moStar q) := by rw [hau, map_one, one_mul]
      _ = (C a * q) * (C (conj a) * moStar q) := by rw [C_mul]; ring
  · intro _ z hz
    rw [eval_mul, eval_C]
    exact mul_ne_zero ha0 (hqo hqn z hz)
  · unfold moNormal
    rw [eval_mul, eval_C, hav]
    simp

lemma mo_eval_bound (q : ℂ[X]) (ho : moOuter q) (z v : ℂ) (hz : 0 < z.im) :
    ‖q.eval v‖ ≤ (1 + ‖v - z‖ / z.im)^q.natDegree * ‖q.eval z‖ := by
  let K := 1 + ‖v - z‖ / z.im
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change ‖q.eval v‖ ≤ K^q.natDegree * ‖q.eval z‖
  generalize hn : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases h0 : n = 0
    · obtain rfl := h0
      have hh := eq_C_of_natDegree_eq_zero hn
      rw [hh, eval_C, eval_C, pow_zero, one_mul]
    · have hqn : q ≠ 0 := by
        intro h
        simp [h] at hn
        exact h0 hn.symm
      have hd : q.degree ≠ 0 := by
        intro hd
        change q.degree = (↑(0 : ℕ) : WithBot ℕ) at hd
        exact h0 (hn.symm.trans (natDegree_eq_of_degree_eq_some hd))
      obtain ⟨r, hr⟩ := (IsAlgClosed.splits q).exists_eval_eq_zero hd
      have hri : r.im ≤ 0 := le_of_not_gt (fun h => ho hqn r h hr)
      obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr (show q.IsRoot r from hr)
      have hsn : s ≠ 0 := fun hh => hqn (by simp [hs, hh])
      have hdeg := hn
      rw [hs, natDegree_mul (mo_linNe _) hsn, natDegree_X_sub_C] at hdeg
      have hlt : s.natDegree < n := by omega
      have hrec := ih _ hlt s (mo_outer_of_mul (mo_linNe r) (hs ▸ ho)) rfl
      have hle : z.im ≤ ‖z - r‖ := calc
        z.im ≤ (z - r).im := by simp only [Complex.sub_im]; linarith
        _ ≤ |(z - r).im| := le_abs_self _
        _ ≤ ‖z - r‖ := Complex.abs_im_le_norm _
      have hnorm : ‖v - r‖ ≤ K * ‖z - r‖ := calc
        ‖v - r‖ = ‖(v - z) + (z - r)‖ := by ring_nf
        _ ≤ ‖v - z‖ + ‖z - r‖ := norm_add_le _ _
        _ ≤ K * ‖z - r‖ := by
          have hmul := mul_le_mul_of_nonneg_left hle
            (div_nonneg (norm_nonneg (v - z)) hz.le)
          have he : ‖v - z‖ / z.im * z.im = ‖v - z‖ := div_mul_cancel₀ _ hz.ne'
          rw [he] at hmul
          dsimp [K]
          linarith
      rw [hs, eval_mul, eval_mul, mo_evalLin, mo_evalLin, norm_mul, norm_mul]
      calc
        _ ≤ (K * ‖z - r‖) * (K^s.natDegree * ‖s.eval z‖) :=
          mul_le_mul hnorm hrec (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
        _ = _ := by rw [← hdeg, pow_add, pow_one]; ring

lemma mo_outer_iff_bound (q : ℂ[X]) (N : ℕ) (hN : q.natDegree ≤ N) :
    moOuter q ↔ ∀ (z v : ℂ), 0 < z.im →
      ‖q.eval v‖ ≤ (1 + ‖v - z‖ / z.im)^N * ‖q.eval z‖ := by
  constructor
  · intro h z v hz
    refine (mo_eval_bound q h z v hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact pow_le_pow_right₀ (by simp [div_nonneg (norm_nonneg _) hz.le]) hN
  · intro h hq z hz hzero
    apply hq
    apply mo_eq_of_real
    intro t
    have hh := h z (t : ℂ) hz
    rw [hzero, norm_zero, mul_zero] at hh
    simpa using norm_le_zero_iff.mp hh

noncomputable def moPoly {N : ℕ} (u : Fin (N + 1) → ℂ) : ℂ[X] :=
  ∑ j : Fin (N + 1), monomial j (u j)

lemma mo_poly_coeff {N : ℕ} (u : Fin (N + 1) → ℂ) (j : Fin (N + 1)) :
    (moPoly u).coeff j = u j := by
  classical
  rw [moPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro l _ h
    have hn : (l : ℕ) ≠ (j : ℕ) := fun hh => h (Fin.ext hh)
    simp [coeff_monomial, hn]
  · simp

lemma mo_poly_le {N : ℕ} (u : Fin (N + 1) → ℂ) : (moPoly u).natDegree ≤ N := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [moPoly, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro l _
  have hh := l.isLt
  have hn : (l : ℕ) ≠ j := by omega
  simp [coeff_monomial, hn]

lemma mo_poly_repr {N : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ N) :
    moPoly (fun j : Fin (N + 1) => p.coeff j) = p := by
  ext j
  by_cases hj : j < N + 1
  · exact mo_poly_coeff _ ⟨j, hj⟩
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
    · omega
    · exact lt_of_le_of_lt (mo_poly_le _) (by omega)

lemma mo_poly_eval {N : ℕ} (u : Fin (N + 1) → ℂ) (z : ℂ) :
    (moPoly u).eval z = ∑ j : Fin (N + 1), u j * z ^ (j : ℕ) := by
  rw [moPoly, eval_finsetSum]
  simp

lemma mo_cont_coeff_eval {N : ℕ} (z : ℂ) :
    Continuous (fun u : Fin (N + 1) → ℂ => (moPoly u).eval z) := by
  simp only [mo_poly_eval]
  fun_prop

lemma mo_poly_scale {N : ℕ} (u : Fin (N + 1) → ℂ) (a : ℂ) :
    moPoly (a • u) = C a * moPoly u := by
  apply mo_eq_of_real
  intro t
  rw [mo_poly_eval, eval_mul, eval_C, mo_poly_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (a * u j) * _ = _
  ring

lemma mo_outer_scale {q : ℂ[X]} (hq : moOuter q) (a : ℂ) :
    moOuter (C a * q) := by
  intro h z hz
  rw [eval_mul, eval_C]
  exact mul_ne_zero (fun ha => h (by simp [ha])) (hq (fun hq0 => h (by simp [hq0])) z hz)

lemma mo_normal_scale {q : ℂ[X]} (hq : moNormal q) {a : ℝ} (ha : 0 ≤ a) :
    moNormal (C (a : ℂ) * q) := by
  unfold moNormal
  rw [eval_mul, eval_C]
  constructor
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_nonneg ha hq.1
  · simp [Complex.mul_im, hq.2]

lemma mo_scaled_product (q : ℂ[X]) (a : ℝ) :
    (C (a : ℂ) * q) * moStar (C (a : ℂ) * q) =
      C ((a : ℂ)^2) * (q * moStar q) := by
  rw [map_mul, mo_starC, Complex.conj_ofReal, pow_two, C_mul]
  ring

lemma mo_closed_outer (N : ℕ) :
    IsClosed {u : Fin (N + 1) → ℂ | moOuter (moPoly u)} := by
  have he : {u : Fin (N + 1) → ℂ | moOuter (moPoly u)} =
      ⋂ (z : ℂ) (v : ℂ) (_ : 0 < z.im),
        {u : Fin (N + 1) → ℂ |
          ‖(moPoly u).eval v‖ ≤ (1 + ‖v-z‖ / z.im)^N * ‖(moPoly u).eval z‖} := by
    ext u
    simpa only [Set.mem_ofPred_eq, Set.mem_iInter] using
      (mo_outer_iff_bound _ N (mo_poly_le u))
  rw [he]
  exact isClosed_iInter fun z => isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_le (mo_cont_coeff_eval v).norm
      (continuous_const.mul (mo_cont_coeff_eval z).norm)

lemma mo_closed_normal (N : ℕ) :
    IsClosed {u : Fin (N + 1) → ℂ | moNormal (moPoly u)} := by
  exact (isClosed_le continuous_const (Complex.continuous_re.comp
    (mo_cont_coeff_eval Complex.I))).inter
      (isClosed_eq (Complex.continuous_im.comp (mo_cont_coeff_eval Complex.I)) continuous_const)

lemma mo_continuous_choice {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace B] (G : Set (A × B)) (hG : IsClosed G) (f : A → B)
    (hf : ∀ a b, (a, b) ∈ G ↔ b = f a) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hclosed : IsClosed (Prod.fst '' (G ∩ Prod.snd ⁻¹' s)) :=
    isClosedMap_fst_of_compactSpace _ (hG.inter (hs.preimage continuous_snd))
  convert hclosed using 1
  ext a
  constructor
  · intro ha
    exact ⟨(a, f a), ⟨(hf a (f a)).2 rfl, ha⟩, rfl⟩
  · rintro ⟨⟨a', b⟩, ⟨hg, hb⟩, rfl⟩
    change b ∈ s at hb
    change f a' ∈ s
    simpa only [(hf a' b).1 hg] using hb

lemma mo_norm_real_smul {N : ℕ} (a : ℝ) (u : Fin (N + 1) → ℂ) :
    ‖(a : ℂ) • u‖ = |a| * ‖u‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

lemma mo_cont_factor {A : Type*} [TopologicalSpace A] (N : ℕ) (p : A → ℂ[X])
    (hd : ∀ x, (p x).natDegree ≤ 2*N) (hs : ∀ x, moStar (p x) = p x)
    (hp : ∀ x (t : ℝ), 0 ≤ ((p x).eval (t : ℂ)).re)
    (hc : ∀ t : ℝ, Continuous fun x => (p x).eval (t : ℂ)) :
    ∃ Q : A → (Fin (N+1) → ℂ), Continuous Q ∧
      ∀ x, p x = moPoly (Q x) * moStar (moPoly (Q x)) := by
  classical
  choose q hq hqo hqn using fun x => mo_exists_normal (p x) (hs x) (hp x)
  let V := Fin (N+1) → ℂ
  let B := Metric.closedBall (0 : V) 1
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Q : A → V := fun x j => (q x).coeff j
  have hQ (x : A) : moPoly (Q x) = q x := by
    apply mo_poly_repr
    by_cases h : q x = 0
    · simp [h]
    · have hstar : moStar (q x) ≠ 0 := by
        intro he
        apply h
        rw [← mo_starStar (q x), he, map_zero]
      have hdeg := hd x
      rw [hq x, natDegree_mul h hstar, mo_degStar] at hdeg
      omega
  let scale (u : V) := 1 - ‖u‖
  let U (x : A) : V := (((1 + ‖Q x‖)⁻¹ : ℝ) : ℂ) • Q x
  have hu (x : A) : ‖U x‖ = ‖Q x‖ / (1 + ‖Q x‖) := by
    change ‖(((1 + ‖Q x‖)⁻¹ : ℝ) : ℂ) • Q x‖ = _
    rw [mo_norm_real_smul, abs_of_nonneg (by positivity), div_eq_inv_mul]
  have hUb (x : A) : U x ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right, hu]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hscale (x : A) : scale (U x) = (1 + ‖Q x‖)⁻¹ := by
    dsimp [scale]
    rw [hu]
    have hn : 1 + ‖Q x‖ ≠ 0 := by positivity
    field_simp
    ring
  let F (x : A) : B := ⟨U x, hUb x⟩
  let G : Set (A × B) := {y |
    moOuter (moPoly y.2.val) ∧ moNormal (moPoly y.2.val) ∧
      ∀ t : ℝ, (moPoly y.2.val * moStar (moPoly y.2.val)).eval (t : ℂ) =
        (scale y.2.val : ℂ)^2 * (p y.1).eval (t : ℂ)}
  have hG : IsClosed G := by
    have hcB : Continuous (fun y : A × B => y.2.val) :=
      continuous_subtype_val.comp continuous_snd
    refine ((mo_closed_outer N).preimage hcB).inter
      (((mo_closed_normal N).preimage hcB).inter ?_)
    change IsClosed {y : A × B | ∀ t : ℝ, _}
    rw [show {y : A × B | ∀ t : ℝ,
      (moPoly y.2.val * moStar (moPoly y.2.val)).eval (t : ℂ) =
        (scale y.2.val : ℂ)^2 * (p y.1).eval (t : ℂ)} =
      ⋂ t : ℝ, {y : A × B | (moPoly y.2.val * moStar (moPoly y.2.val)).eval (t : ℂ) =
        (scale y.2.val : ℂ)^2 * (p y.1).eval (t : ℂ)} from by
          ext y; simp]
    apply isClosed_iInter
    intro t
    simp only [eval_mul, mo_evalStar, Complex.conj_ofReal]
    have he := (mo_cont_coeff_eval (N := N) (t : ℂ)).comp hcB
    exact isClosed_eq (he.mul (Complex.continuous_conj.comp he))
      (((Complex.continuous_ofReal.comp (continuous_const.sub hcB.norm)).pow 2).mul
        ((hc t).comp continuous_fst))
  have hg (x : A) : (x, F x) ∈ G := by
    have hpoly : moPoly (U x) = C ((scale (U x) : ℝ) : ℂ) * q x := by
      rw [hscale]
      exact (mo_poly_scale (Q x) _).trans (by rw [hQ])
    change moOuter (moPoly (U x)) ∧ moNormal (moPoly (U x)) ∧ _
    refine ⟨hpoly ▸ mo_outer_scale (hqo x) _, hpoly ▸
      mo_normal_scale (hqn x) (show 0 ≤ scale (U x) by rw [hscale]; positivity), ?_⟩
    intro t
    change (moPoly (U x) * moStar (moPoly (U x))).eval (t : ℂ) =
      (scale (U x) : ℂ)^2 * (p x).eval (t : ℂ)
    rw [hpoly, mo_scaled_product, eval_mul, eval_C, ← hq]
  have huniq (x : A) (b : B) (hb : (x,b) ∈ G) : b = F x := by
    rcases hb with ⟨hbo, hbn, hbe⟩
    let u : V := b.val
    let a : ℝ := scale u
    have ha : 0 ≤ a := by
      have hh := b.property
      rw [Metric.mem_closedBall, dist_zero_right] at hh
      exact sub_nonneg.mpr hh
    have he : moPoly u * moStar (moPoly u) = C ((a : ℂ)^2) * p x := by
      apply mo_eq_of_real
      intro t
      rw [eval_mul (p := C ((a : ℂ)^2)), eval_C]
      exact hbe t
    have ha0 : a ≠ 0 := by
      intro haz
      have hu0 : moPoly u = 0 := by
        have hh : moPoly u * moStar (moPoly u) = 0 := by simpa [haz] using he
        rcases mul_eq_zero.mp hh with hh | hh
        · exact hh
        · rw [← mo_starStar (moPoly u), hh, map_zero]
      have huz : u = 0 := by
        funext j
        rw [← mo_poly_coeff u j, hu0]
        rfl
      simp [a, scale, huz] at haz
    have hinv : (↑a⁻¹ : ℂ) * (a : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ ha0, Complex.ofReal_one]
    have hscaled : (C (↑a⁻¹ : ℂ) * moPoly u) *
        moStar (C (↑a⁻¹ : ℂ) * moPoly u) = p x := by
      rw [mo_scaled_product, he, ← mul_assoc, ← C_mul, ← mul_pow, hinv]
      simp
    have hqeq : C (↑a⁻¹ : ℂ) * moPoly u = q x :=
      mo_norm_unique (mo_outer_scale hbo _) (hqo x)
        (mo_normal_scale hbn (inv_nonneg.mpr ha)) (hqn x)
        (hscaled.trans (hq x))
    have hup : moPoly u = C (a : ℂ) * q x := by
      rw [← hqeq, ← mul_assoc, ← C_mul, mul_comm (a : ℂ), hinv, map_one, one_mul]
    have huq : u = (a : ℂ) • Q x := by
      funext j
      rw [← mo_poly_coeff u j, hup, ← hQ x, ← mo_poly_scale, mo_poly_coeff]
    have hnorm : ‖u‖ = a * ‖Q x‖ := by
      conv_lhs => rw [huq]
      rw [mo_norm_real_smul, abs_of_nonneg ha]
    have hae : a = (1 + ‖Q x‖)⁻¹ := by
      have hh : a = 1 - ‖u‖ := rfl
      have hz : 1 + ‖Q x‖ ≠ 0 := by positivity
      rw [← one_div]
      apply (eq_div_iff hz).2
      nlinarith
    apply Subtype.ext
    exact huq.trans (by rw [hae])
  have hF : Continuous F :=
    mo_continuous_choice G hG F fun x b =>
      ⟨huniq x b, fun hb => hb.symm ▸ hg x⟩
  have hU : Continuous U := continuous_subtype_val.comp hF
  have hcont : Continuous fun x => ((↑(scale (U x)) : ℂ)⁻¹) • U x := by
    have hn (x : A) : (↑(scale (U x)) : ℂ) ≠ 0 := by
      rw [hscale]
      exact_mod_cast inv_ne_zero (show 1 + ‖Q x‖ ≠ 0 by positivity)
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub hU.norm)).inv₀ hn).smul hU
  have hrec (x : A) : ((↑(scale (U x)) : ℂ)⁻¹) • U x = Q x := by
    rw [hscale]
    change (((↑((1 + ‖Q x‖)⁻¹ : ℝ) : ℂ)⁻¹) •
      ((↑((1 + ‖Q x‖)⁻¹ : ℝ) : ℂ) • Q x)) = Q x
    rw [smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast inv_ne_zero (show 1 + ‖Q x‖ ≠ 0 by positivity)
  have hCQ : Continuous Q := by
    simpa only [hrec] using hcont
  refine ⟨Q, hCQ, fun x => ?_⟩
  rw [hQ, hq]

open OMA.S_mo_396787

lemma mo_cayley_ne (t : ℝ) : (t : ℂ) - Complex.I ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  norm_num [Complex.sub_im] at hh

lemma mo_cayley_ne' (t : ℝ) : (t : ℂ) + Complex.I ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  norm_num [Complex.add_im] at hh

noncomputable def moCayley (t : ℝ) : Circle :=
  ⟨((t : ℂ) + Complex.I) / ((t : ℂ) - Complex.I), by
    change ((t : ℂ) + Complex.I) / ((t : ℂ) - Complex.I) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    have hh : ‖(t : ℂ) + Complex.I‖ = ‖(t : ℂ) - Complex.I‖ := by
      have he : conj ((t : ℂ) - Complex.I) = (t : ℂ) + Complex.I := by simp
      rw [← he, Complex.norm_conj]
    rw [norm_div, hh, div_self (norm_ne_zero_iff.mpr (mo_cayley_ne t))]⟩

lemma mo_cayley_surj (z : Circle) (hz : z ≠ 1) : ∃ t : ℝ, moCayley t = z := by
  let u : ℂ := z
  have hu : u ≠ 0 := Circle.coe_ne_zero z
  have hu1 : u - 1 ≠ 0 := by
    intro he
    apply hz
    exact Circle.coe_injective (by rw [Circle.coe_one]; exact sub_eq_zero.mp he)
  have hc : conj u = u⁻¹ := by
    have h := Circle.norm_coe z
    change ‖u‖ = 1 at h
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
    simp
  let v : ℂ := Complex.I * (u + 1) / (u - 1)
  have hv : conj v = v := by
    dsimp [v]
    rw [map_div₀, map_mul, map_add, map_sub, Complex.conj_I, map_one, hc]
    have h1 : u⁻¹ - 1 ≠ 0 := by
      intro h
      have hh := congrArg (fun w : ℂ => u * w) h
      simp only [mul_sub, mul_inv_cancel₀ hu, mul_one, mul_zero] at hh
      exact hu1 (by linear_combination -hh)
    apply (div_eq_div_iff h1 hu1).2
    apply mul_left_cancel₀ hu
    linear_combination (-2 * Complex.I * u) * (inv_mul_cancel₀ hu)
  have hvr : (v.re : ℂ) = v := Complex.ext (by simp) (by
    simp [Complex.conj_eq_iff_im.mp hv])
  refine ⟨v.re, Circle.coe_injective ?_⟩
  change ((v.re : ℂ) + Complex.I) / ((v.re : ℂ) - Complex.I) = u
  apply (div_eq_iff (mo_cayley_ne _)).2
  rw [hvr]
  dsimp [v]
  field_simp
  ring

lemma mo_cayley_dense : DenseRange moCayley := by
  intro z
  by_cases hz : z = 1
  · subst z
    let S : Set Circle := closure (Set.range moCayley)
    have hS : IsClosed (Circle.exp ⁻¹' S) := isClosed_closure.preimage Circle.exp.continuous
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Circle.exp ⁻¹' S := by
      intro t ht
      apply subset_closure
      apply mo_cayley_surj
      intro hh
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hh
      have htl : 0 < t := ht.1
      have htu : t < 1 := ht.2
      by_cases h : n ≤ 0
      · have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast h
        have hbad := mul_nonpos_of_nonpos_of_nonneg hn0 (by positivity : 0 ≤ 2 * Real.pi)
        linarith
      · have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
        have hbad := mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ 2 * Real.pi)
        linarith [Real.pi_gt_three]
    have hh := closure_minimal hsub hS
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hh
    have he := hh (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
    change Circle.exp 0 ∈ S at he
    have hz0 : Circle.exp 0 = 1 := Circle.exp_eq_one.mpr ⟨0, by simp⟩
    rwa [hz0] at he
  · exact subset_closure (mo_cayley_surj z hz)

lemma mo_index_bounds {N : ℕ} (k : laurentExponents N) :
    -(N : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ (N : ℤ) :=
  Finset.mem_Icc.mp k.property

noncomputable def moCayleyPoly {A : Type*} [TopologicalSpace A] {N : ℕ}
    (c : laurentExponents N → C(A, ℂ)) (x : A) : ℂ[X] :=
  ∑ k : laurentExponents N, C (c k x) *
    ((X + C Complex.I)^((N : ℤ) + (k : ℤ)).toNat *
     (X - C Complex.I)^((N : ℤ) - (k : ℤ)).toNat)

lemma mo_cayley_deg {A : Type*} [TopologicalSpace A] {N : ℕ}
    (c : laurentExponents N → C(A, ℂ)) (x : A) :
    (moCayleyPoly c x).natDegree ≤ 2*N := by
  unfold moCayleyPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  have hk := mo_index_bounds k
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_pow_le) (natDegree_pow_le)).trans
  have hp : (X + C Complex.I : ℂ[X]).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    simp
  have hm : (X - C Complex.I : ℂ[X]).natDegree ≤ 1 := by simp
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hm)).trans
  simp only [mul_one]
  omega

lemma mo_cayley_coord_eval {A : Type*} [TopologicalSpace A] {N : ℕ}
    (c : laurentExponents N → C(A, ℂ)) (x : A) (t : ℝ) :
    (moCayleyPoly c x).eval (t : ℂ) =
      ∑ k : laurentExponents N, c k x *
        (((t : ℂ) + Complex.I)^((N : ℤ) + (k : ℤ)).toNat *
         ((t : ℂ) - Complex.I)^((N : ℤ) - (k : ℤ)).toNat) := by
  simp [moCayleyPoly, eval_finsetSum]

lemma mo_cayley_cont {A : Type*} [TopologicalSpace A] {N : ℕ}
    (c : laurentExponents N → C(A, ℂ)) (t : ℝ) :
    Continuous (fun x => (moCayleyPoly c x).eval (t : ℂ)) := by
  simp only [mo_cayley_coord_eval]
  fun_prop

lemma mo_cayley_eval {A : Type*} [TopologicalSpace A] {N : ℕ}
    (c : laurentExponents N → C(A, ℂ)) (x : A) (t : ℝ) :
    (moCayleyPoly c x).eval (t : ℂ) =
      evalLaurent c x (moCayley t) *
        (((t : ℂ) - Complex.I)^N * conj (((t : ℂ) - Complex.I)^N)) := by
  rw [mo_cayley_coord_eval, evalLaurent, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hk := mo_index_bounds k
  let a := (t : ℂ) + Complex.I
  let b := (t : ℂ) - Complex.I
  have ha : a ≠ 0 := mo_cayley_ne' t
  have hb : b ≠ 0 := mo_cayley_ne t
  have hab : conj b = a := by simp [a, b]
  change c k x * (a^((N : ℤ) + (k : ℤ)).toNat * b^((N : ℤ) - (k : ℤ)).toNat) =
    (c k x * (a/b)^(k : ℤ)) * (b^N * conj (b^N))
  have hplus : (↑((N : ℤ) + (k : ℤ)).toNat : ℤ) = (N : ℤ) + (k : ℤ) := by omega
  have hminus : (↑((N : ℤ) - (k : ℤ)).toNat : ℤ) = (N : ℤ) - (k : ℤ) := by omega
  rw [← zpow_natCast a, ← zpow_natCast b, hplus, hminus, zpow_add₀ ha, zpow_sub₀ hb,
    div_zpow, map_pow, hab, zpow_natCast, zpow_natCast]
  ring

noncomputable def moBasis (N : ℕ) (j : Fin (N+1)) : ℂ[X] :=
  ((X + C 1) * C (1/2))^(j : ℕ) *
    ((X - C 1) * C (1/(2 * Complex.I)))^(N - (j : ℕ))

noncomputable def moBack {N : ℕ} (u : Fin (N+1) → ℂ) : ℂ[X] :=
  ∑ j : Fin (N+1), C (u j) * moBasis N j

lemma mo_back_deg {N : ℕ} (u : Fin (N+1) → ℂ) : (moBack u).natDegree ≤ N := by
  unfold moBack
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_C_mul_le _ _).trans
  unfold moBasis
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_pow_le natDegree_pow_le).trans
  have hp : (((X + C 1) * C (1/2)) : ℂ[X]).natDegree ≤ 1 := by
    apply natDegree_mul_le.trans
    simp only [natDegree_C, add_zero]
    apply (natDegree_add_le _ _).trans
    simp
  have hm : (((X - C 1) * C (1/(2 * Complex.I))) : ℂ[X]).natDegree ≤ 1 := by
    apply natDegree_mul_le.trans
    simp only [natDegree_C, add_zero, natDegree_X_sub_C, le_refl]
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hm)).trans
  simp only [mul_one]
  have h := j.isLt
  omega

lemma mo_back_cont {A : Type*} [TopologicalSpace A] {N : ℕ}
    {Q : A → (Fin (N+1) → ℂ)} (hQ : Continuous Q) (j : ℕ) :
    Continuous (fun x => (moBack (Q x)).coeff j) := by
  simp only [moBack, finsetSum_coeff, coeff_C_mul]
  fun_prop

lemma mo_back_eval {N : ℕ} (u : Fin (N+1) → ℂ) (t : ℝ) :
    (moBack u).eval (moCayley t : ℂ) = (moPoly u).eval (t : ℂ) / ((t : ℂ) - Complex.I)^N := by
  let z : ℂ := moCayley t
  let b := (t : ℂ) - Complex.I
  have hb : b ≠ 0 := mo_cayley_ne t
  have hz : z = ((t : ℂ) + Complex.I) / b := rfl
  have hp : (z + 1) * (1/2) = (t : ℂ) / b := by
    rw [hz]
    field_simp
    dsimp [b]
    ring
  have hm : (z - 1) * (1/(2 * Complex.I)) = 1 / b := by
    rw [hz]
    field_simp [Complex.I_ne_zero]
    dsimp [b]
    ring
  change (moBack u).eval z = (moPoly u).eval (t : ℂ) / b^N
  simp only [moBack, moBasis, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_X, eval_C,
    eval_sub, hp, hm, mo_poly_eval, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (j : ℕ) + (N - (j : ℕ)) = N := by have := j.isLt; omega
  have he := pow_add b (j : ℕ) (N - (j : ℕ))
  rw [hj] at he
  rw [div_pow, div_pow, one_pow, he]
  ring

lemma mo_eval_nonnegative_exponents {N : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ N)
    (z : ℂ) :
    (∑ k : laurentExponents N,
      (if 0 ≤ (k : ℤ) then p.coeff (k : ℤ).toNat else 0) * z^(k : ℤ)) = p.eval z := by
  classical
  let e (j : Fin (N+1)) : laurentExponents N := ⟨((j : ℕ) : ℤ), by
    have hj := j.isLt
    apply Finset.mem_Icc.mpr
    omega⟩
  let f (k : laurentExponents N) : ℂ :=
    (if 0 ≤ (k : ℤ) then p.coeff (k : ℤ).toNat else 0) * z^(k : ℤ)
  have he : Function.Injective e := by
    intro a b h
    apply Fin.ext
    have hh := congrArg (fun k : laurentExponents N => (k : ℤ)) h
    simpa [e] using hh
  have hh : ∑ k ∈ Finset.univ.image e, f k = ∑ k, f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hne
    have hneg : ¬ 0 ≤ (k : ℤ) := by
      intro hk
      apply hne
      have hb := (mo_index_bounds k).2
      let j : Fin (N+1) := ⟨(k : ℤ).toNat, by omega⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Subtype.ext (Int.toNat_of_nonneg hk)⟩
    simp [f, hneg]
  change ∑ k, f k = _
  rw [← hh, Finset.sum_image he.injOn]
  calc
    _ = ∑ j : Fin (N+1), p.coeff j * z^(j : ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [f, e, zpow_natCast]
    _ = p.eval z := by rw [← mo_poly_eval, mo_poly_repr hp]

noncomputable def moCoeffs {A : Type*} [TopologicalSpace A] {N : ℕ}
    (Q : A → (Fin (N+1) → ℂ)) (hQ : Continuous Q)
    (k : laurentExponents N) : C(A, ℂ) :=
  if 0 ≤ (k : ℤ) then ⟨fun x => (moBack (Q x)).coeff (k : ℤ).toNat,
    mo_back_cont hQ _⟩ else 0

lemma mo_eval_coeffs {A : Type*} [TopologicalSpace A] {N : ℕ}
    (Q : A → (Fin (N+1) → ℂ)) (hQ : Continuous Q) (x : A) (z : Circle) :
    evalLaurent (moCoeffs Q hQ) x z = (moBack (Q x)).eval (z : ℂ) := by
  rw [evalLaurent]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (mo_eval_nonnegative_exponents _ (mo_back_deg _) _)
  by_cases hk : 0 ≤ (k : ℤ) <;> simp [moCoeffs, hk]

lemma mo_laurent_cont_circle {A : Type*} [TopologicalSpace A] {N : ℕ}
    (c : laurentExponents N → C(A, ℂ)) (x : A) :
    Continuous (evalLaurent c x) := by
  unfold evalLaurent
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul (continuous_subtype_val.zpow₀ _ (fun z : Circle =>
    Or.inl (Circle.coe_ne_zero z)))

end Mo396787

open Mo396787
open OMA.S_mo_396787
open Polynomial
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_396787.main := by
  intro A _ _ N c h
  let p := moCayleyPoly c
  have hstar (x : A) : moStar (p x) = p x := by
    apply mo_star_of_real
    intro t
    have hi := (h x (moCayley t)).2
    simp only [p, mo_cayley_eval, Complex.mul_conj, Complex.mul_im,
      Complex.ofReal_im, mul_zero, hi, zero_mul, add_zero]
  have hpos (x : A) (t : ℝ) : 0 ≤ ((p x).eval (t : ℂ)).re := by
    rw [show p x = moCayleyPoly c x from rfl, mo_cayley_eval, Complex.mul_conj]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using mul_nonneg (h x (moCayley t)).1 (Complex.normSq_nonneg _)
  obtain ⟨Q, hQ, hfactor⟩ := mo_cont_factor N p (mo_cayley_deg c) hstar hpos (mo_cayley_cont c)
  let d := moCoeffs Q hQ
  refine ⟨N, d, fun x z => ?_⟩
  let S : Set Circle := {w | evalLaurent c x w = Complex.ofReal (‖evalLaurent d x w‖ ^ 2)}
  have hS : IsClosed S := isClosed_eq (mo_laurent_cont_circle c x)
    (Complex.continuous_ofReal.comp ((mo_laurent_cont_circle d x).norm.pow 2))
  have hrange : Set.range moCayley ⊆ S := by
    rintro w ⟨t, rfl⟩
    change evalLaurent c x (moCayley t) = Complex.ofReal (‖evalLaurent d x (moCayley t)‖ ^ 2)
    have he := congrArg (eval (t : ℂ)) (hfactor x)
    rw [eval_mul, mo_evalStar, Complex.conj_ofReal, show p x = moCayleyPoly c x from rfl,
      mo_cayley_eval] at he
    have hb : ((t : ℂ) - Complex.I)^N ≠ 0 := pow_ne_zero _ (mo_cayley_ne t)
    have hb' : conj (((t : ℂ) - Complex.I)^N) ≠ 0 := by
      intro hh
      apply hb
      simpa only [mo_conj_conj, map_zero] using congrArg (starRingEnd ℂ) hh
    rw [mo_eval_coeffs, mo_back_eval, Complex.sq_norm, ← Complex.mul_conj, map_div₀,
      div_mul_div_comm]
    exact (eq_div_iff (mul_ne_zero hb hb')).2 he
  exact closure_minimal hrange hS (mo_cayley_dense z)
