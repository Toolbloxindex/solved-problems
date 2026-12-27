module

public import MatsuiMultistateASEP.FusedTL

@[expose] public section

namespace MatsuiMultistateASEP

open Finset Matrix

/-!
# Theorem 1: Exact Boundary Transition Rates and Disproof of Matsui Conjecture 1

Proves Theorem 1(a) (exact boundary transition rate `⟨0, i + 1 + s | M | i + 1, s⟩` in terms
of `L_{s, i}(c; q)` with true weight `q^{-(l - s + 1) k} [s; k]_q`) and Theorem 1(b)
(explicit disproof of Matsui Conjecture 1 for every `l ≥ 2` and every `0 < q < 1` via the
geometric family `c_r = γ^{r - 1}` for `γ ∈ (q^l, 1)`).
-/

/-- Matsui's original rescaled parameters `b̃_r^{(l)} = (-1)^{r - 1} c_r` (0-based `r : Fin l`). -/
def bTilde {l : ℕ} (c : Fin l → ℝ) (r : Fin l) : ℝ :=
  (-1 : ℝ) ^ r.val * c r

/-- Verbatim inequalities of Matsui Conjecture 1 (Eqs. (34)-(35) of Matsui 2015 / Eqs. (1.5)-(1.6)). -/
def matsuiConj1Ineqs (l : ℕ) (q : ℝ) (c : Fin l → ℝ) : Prop :=
  (∀ r : Fin l, 0 < (-1 : ℝ) ^ r.val * bTilde c r) ∧
  (∀ (s : ℕ), 1 ≤ s → s < l → ∀ (i : Fin l), i.val + 1 + s ≤ l →
    0 < ∑ k ∈ Finset.range (s + 1),
      q ^ ((s - 1) * k) * qBinom q s k *
        (if h : i.val + k < l then bTilde c ⟨i.val + k, h⟩ else 0) * (-1 : ℝ) ^ i.val)

/-- Theorem 1(a) (Exact boundary transition rate formula, Eq. (1.9)). -/
theorem theorem1a_exact_boundary (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q) (c : Fin l → ℝ)
    (s : ℕ) (hs : s < l) (i : Fin l) (hi : i.val + 1 + s ≤ l) :
    combM l q c (⟨0, by omega⟩, ⟨i.val + 1 + s, by omega⟩) (⟨i.val + 1, by omega⟩, ⟨s, by omega⟩) =
      q ^ ((i.val + 1) * (l + s)) * (qBinom q (l - (i.val + 1)) s / qBinom q l s) *
        L_si l s i.val c q := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  unfold combM
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  -- Evaluate fusedM at ((0, i+1+s), (i+1, s)) for each fusion index r : Fin l (r' = r.val + 1)
  have hterm : ∀ r : Fin l,
      (qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val * c r) *
        fusedM l (r.val + 1) q (⟨0, by omega⟩, ⟨i.val + 1 + s, by omega⟩)
          (⟨i.val + 1, by omega⟩, ⟨s, by omega⟩) =
      if i.val ≤ r.val ∧ r.val ≤ i.val + s then
        q ^ ((i.val + 1) * (l + s)) * (qBinom q (l - (i.val + 1)) s / qBinom q l s) *
          ((-1 : ℝ) ^ (r.val - i.val) * q ^ (-(((l - s + 1) * (r.val - i.val) : ℕ) : ℤ)) *
            qBinom q s (r.val - i.val) * c r)
      else 0 := by
    intro r
    simp only [fusedM, simConj, Matrix.neg_apply, Matrix.of_apply]
    rw [prop2_3_closed_form l (r.val + 1) hl (Nat.succ_pos r.val) r.isLt q hq]
    dsimp only
    have hcons : (0 : ℕ) + (i.val + 1 + s) = (i.val + 1) + s := by omega
    rw [ite_eq_left hcons]
    have hqbi0 : qBinomInt q (r.val + 1) 0 = 1 := by
      have : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
      rw [this, qBinomInt_ofNat, qBinom_zero_right hq]
    have ha0 :
        ∑ a ∈ Finset.range (l - (r.val + 1) + 1),
            q ^ ((((0 : ℕ) : ℤ) + ((i.val + 1 : ℕ) : ℤ) - ((r.val + 1 : ℕ) : ℤ) - 2 * a) * (l + 1) +
                ((r.val + 1 : ℕ) : ℤ) * ((s : ℤ) - (0 : ℕ))) *
              qBinom q (l - (r.val + 1)) a * qBinomInt q (r.val + 1) (((0 : ℕ) : ℤ) - a) *
              qBinomInt q (r.val + 1) (((i.val + 1 : ℕ) : ℤ) - a) *
              qBinomInt q (l - (r.val + 1)) (((i.val + 1 : ℕ) : ℤ) + s - ((r.val + 1 : ℕ) : ℤ) - a) =
          q ^ ((((i.val + 1 : ℕ) : ℤ) - ((r.val + 1 : ℕ) : ℤ)) * (l + 1) +
              ((r.val + 1 : ℕ) : ℤ) * (s : ℤ)) *
            qBinom q (r.val + 1) (i.val + 1) *
            qBinomInt q (l - (r.val + 1)) (((i.val + 1 + s : ℕ) : ℤ) - ((r.val + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.cast_zero, zero_add, mul_zero, sub_zero, qBinom_zero_right hq, hqbi0,
          qBinomInt_ofNat, mul_one]
        congr 2
      · intro a _ hne
        have hneg : (((0 : ℕ) : ℤ) - (a : ℤ)) < 0 := by omega
        rw [qBinomInt_eq_zero_of_neg q (r.val + 1) hneg]
        ring
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr (Nat.succ_pos _))
    rw [ha0]
    by_cases hrange : i.val ≤ r.val ∧ r.val ≤ i.val + s
    · rw [ite_eq_left hrange]
      set k : ℕ := r.val - i.val
      have hk_le : k ≤ s := by omega
      have hr_eq : r.val + 1 = (i.val + 1) + k := by omega
      have hsub_eq : (((i.val + 1 + s : ℕ) : ℤ) - ((r.val + 1 : ℕ) : ℤ)) = ((s - k : ℕ) : ℤ) := by
        omega
      rw [hsub_eq, qBinomInt_ofNat]
      -- Simplify sign: -((-1)^r * (-1)^{i + 1}) = (-1)^{r - i} = (-1)^k
      have hsign :
          (-1 : ℝ) ^ r.val * -((-1 : ℝ) ^ (((i.val + 1 + s : ℕ) : ℤ) - (s : ℤ))) =
            (-1 : ℝ) ^ k := by
        have hdiff : (((i.val + 1 + s : ℕ) : ℤ) - (s : ℤ)) = ((i.val + 1 : ℕ) : ℤ) := by omega
        rw [hdiff, zpow_natCast, pow_succ, mul_neg_one, neg_neg, ← pow_add]
        have hpar : r.val + i.val = k + 2 * i.val := by omega
        rw [hpar, pow_add, pow_mul]
        norm_num
      -- Simplify q-power
      have hqpow :
          q ^ ((l : ℤ) * (((i.val + 1 + s : ℕ) : ℤ) - (s : ℤ))) *
              q ^ ((((i.val + 1 : ℕ) : ℤ) - ((r.val + 1 : ℕ) : ℤ)) * (l + 1) +
                ((r.val + 1 : ℕ) : ℤ) * (s : ℤ)) =
            q ^ ((i.val + 1) * (l + s)) * q ^ (-(((l - s + 1) * k : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hq0, ← zpow_natCast q ((i.val + 1) * (l + s)), ← zpow_add₀ hq0]
        congr 1
        have hls : s ≤ l := by omega
        have hr_int : (r.val : ℤ) = (i.val : ℤ) + (k : ℤ) := by omega
        zify [hls]
        rw [hr_int]
        ring
      -- Simplify q-binomials via qBinom_mul_qBinom_boundary
      have hqb_id := qBinom_mul_qBinom_boundary hq (l := l) (i := i.val + 1) (s := s) (k := k) hi hk_le
      rw [← hr_eq] at hqb_id
      have hqbi_ne : qBinom q l (i.val + 1) ≠ 0 := qBinom_ne_zero hq (by omega)
      have hqbs_ne : qBinom q l s ≠ 0 := qBinom_ne_zero hq (by omega)
      have hqb_ratio :
          qBinom q l (r.val + 1) * qBinom q (r.val + 1) (i.val + 1) * qBinom q (l - (r.val + 1)) (s - k) /
              (qBinom q l (i.val + 1) * qBinom q l s) =
            qBinom q (l - (i.val + 1)) s / qBinom q l s * qBinom q s k := by
        rw [hqb_id]
        field_simp
      calc
        qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val * c r *
            -(q ^ ((l : ℤ) * (((i.val + 1 + s : ℕ) : ℤ) - (s : ℤ))) *
              ((-1 : ℝ) ^ (((i.val + 1 + s : ℕ) : ℤ) - (s : ℤ)) /
                  (qBinom q l (i.val + 1) * qBinom q l s) *
                (q ^ ((((i.val + 1 : ℕ) : ℤ) - ((r.val + 1 : ℕ) : ℤ)) * (l + 1) +
                    ((r.val + 1 : ℕ) : ℤ) * (s : ℤ)) *
                  qBinom q (r.val + 1) (i.val + 1) * qBinom q (l - (r.val + 1)) (s - k))))
            = ((-1 : ℝ) ^ r.val * -((-1 : ℝ) ^ (((i.val + 1 + s : ℕ) : ℤ) - (s : ℤ)))) *
              (q ^ ((l : ℤ) * (((i.val + 1 + s : ℕ) : ℤ) - (s : ℤ))) *
                q ^ ((((i.val + 1 : ℕ) : ℤ) - ((r.val + 1 : ℕ) : ℤ)) * (l + 1) +
                  ((r.val + 1 : ℕ) : ℤ) * (s : ℤ))) *
              (qBinom q l (r.val + 1) * qBinom q (r.val + 1) (i.val + 1) *
                  qBinom q (l - (r.val + 1)) (s - k) /
                (qBinom q l (i.val + 1) * qBinom q l s)) * c r := by ring
        _ = (-1 : ℝ) ^ k *
              (q ^ ((i.val + 1) * (l + s)) * q ^ (-(((l - s + 1) * k : ℕ) : ℤ))) *
              (qBinom q (l - (i.val + 1)) s / qBinom q l s * qBinom q s k) * c r := by
                rw [hsign, hqpow, hqb_ratio]
        _ = _ := by ring
    · rw [ite_eq_right hrange]
      by_cases hlo : r.val < i.val
      · rw [qBinom_eq_zero_of_lt q (by omega : r.val + 1 < i.val + 1)]
        ring
      · have hhi : i.val + s < r.val := by omega
        have hneg : (((i.val + 1 + s : ℕ) : ℤ) - ((r.val + 1 : ℕ) : ℤ)) < 0 := by omega
        rw [qBinomInt_eq_zero_of_neg q (l - (r.val + 1)) hneg]
        ring
  simp_rw [hterm]
  unfold L_si
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => r.val - i.val) ?_ ?_ ?_ ?_
  · intro r hr
    have h := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_range]; omega
  · intro r1 hr1 r2 hr2 heq
    have h1 := (Finset.mem_filter.mp hr1).2
    have h2 := (Finset.mem_filter.mp hr2).2
    exact Fin.ext (by omega)
  · intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨⟨i.val + k, by omega⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro r hr
    have h := (Finset.mem_filter.mp hr).2
    have hik : i.val + (r.val - i.val) < l := by omega
    rw [dite_eq_left hik]
    have hfin : (⟨i.val + (r.val - i.val), hik⟩ : Fin l) = r := by ext; dsimp; omega
    rw [hfin]

/-- Top-row specialization of Theorem 1(a) at `s = l - 1 - i.val` (used in Theorem 3). -/
theorem exact_top_row_boundary (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q) (c : Fin l → ℝ)
    (i : Fin l) :
    combM l q c (⟨0, by omega⟩, ⟨l, by omega⟩) (⟨i.val + 1, by omega⟩, ⟨l - 1 - i.val, by omega⟩) =
      (q ^ ((i.val + 1) * (2 * l - 1 - i.val)) / qBinom q l (i.val + 1)) * L_top l i c q := by
  have hs : l - 1 - i.val < l := by omega
  have hi : i.val + 1 + (l - 1 - i.val) ≤ l := by omega
  have h := theorem1a_exact_boundary l hl q hq c (l - 1 - i.val) hs i hi
  have hidx : (⟨i.val + 1 + (l - 1 - i.val), by omega⟩ : Fin (l + 1)) = ⟨l, by omega⟩ := by
    ext; dsimp; omega
  rw [hidx] at h
  rw [h]
  unfold L_top
  have hself : qBinom q (l - (i.val + 1)) (l - 1 - i.val) = 1 := by
    have heq : l - (i.val + 1) = l - 1 - i.val := by omega
    rw [heq, qBinom_self hq]
  have hsymm : qBinom q l (l - 1 - i.val) = qBinom q l (i.val + 1) := by
    have heq : l - 1 - i.val = l - (i.val + 1) := by omega
    rw [heq, qBinom_symm q (by omega : i.val + 1 ≤ l)]
  have hexp : l + (l - 1 - i.val) = 2 * l - 1 - i.val := by omega
  rw [hself, hsymm, hexp]
  ring

/-- Exact evaluation of Matsui's conjectured Eq. (1.6) on the geometric family `c_r = γ^{r - 1}`. -/
theorem matsui_eq35_geom_eval (l : ℕ) (q γ : ℝ) (hq : 0 < q) (s : ℕ) (hs : s < l)
    (i : Fin l) (hi : i.val + 1 + s ≤ l) :
    let c : Fin l → ℝ := fun r => γ ^ r.val
    ∑ k ∈ Finset.range (s + 1),
        q ^ ((s - 1) * k) * qBinom q s k *
          (if h : i.val + k < l then bTilde c ⟨i.val + k, h⟩ else 0) * (-1 : ℝ) ^ i.val =
      γ ^ i.val * ∏ j ∈ Finset.range s, (1 - q ^ (2 * j) * γ) := by
  have _ := hs
  intro c
  have hfactor :
      ∑ k ∈ Finset.range (s + 1),
          q ^ ((s - 1) * k) * qBinom q s k *
            (if h : i.val + k < l then bTilde c ⟨i.val + k, h⟩ else 0) * (-1 : ℝ) ^ i.val =
        γ ^ i.val *
          ∑ k ∈ Finset.range (s + 1), q ^ (k * (s - 1)) * qBinom q s k * (-γ) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hik : i.val + k < l := by omega
    rw [dite_eq_left hik]
    unfold bTilde
    simp only [c]
    have hsign : (-1 : ℝ) ^ (i.val + k) * (-1 : ℝ) ^ i.val = (-1 : ℝ) ^ k := by
      rw [pow_add]
      have hsq : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by rw [← mul_pow]; simp
      calc
        (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ k * (-1 : ℝ) ^ i.val
            = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) * (-1 : ℝ) ^ k := by ring
        _ = (-1 : ℝ) ^ k := by rw [hsq, one_mul]
    rw [pow_add γ i.val k, neg_eq_neg_one_mul γ, mul_pow, mul_comm (s - 1) k]
    calc
      q ^ (k * (s - 1)) * qBinom q s k * ((-1 : ℝ) ^ (i.val + k) * (γ ^ i.val * γ ^ k)) *
          (-1 : ℝ) ^ i.val
          = γ ^ i.val * (q ^ (k * (s - 1)) * qBinom q s k *
              (((-1 : ℝ) ^ (i.val + k) * (-1 : ℝ) ^ i.val) * γ ^ k)) := by ring
      _ = _ := by rw [hsign]
  rw [hfactor, ← lemma2_1_cauchy_qbinom s q (-γ) hq]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  ring

/-- Theorem 1(b) (Explicit disproof of Matsui Conjecture 1 for every `l ≥ 2` and `0 < q < 1`):
for any `γ ∈ (q^l, 1)`, the geometric family `c_r = γ^{r - 1}` strictly satisfies every
inequality of Matsui Conjecture 1 while yielding a strictly negative off-diagonal rate
`⟨0, 2 | M | 1, 1⟩ < 0`, hence failing `IsMarkovGen`. -/
theorem theorem1b_disproof_conj1 (l : ℕ) (hl : 2 ≤ l) (q γ : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hγ0 : q ^ l < γ) (hγ1 : γ < 1) :
    let c : Fin l → ℝ := fun r => γ ^ r.val
    matsuiConj1Ineqs l q c ∧
    combM l q c (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) < 0 ∧
    ¬ IsMarkovGen (combM l q c) := by
  intro c
  have hγpos : 0 < γ := lt_trans (pow_pos hq0 l) hγ0
  have hconj1 : matsuiConj1Ineqs l q c := by
    refine ⟨?_, ?_⟩
    · intro r
      unfold bTilde
      have hsq : (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val = 1 := by rw [← mul_pow]; simp
      calc
        0 < γ ^ r.val := pow_pos hγpos r.val
        _ = ((-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val) * γ ^ r.val := by rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ r.val * ((-1 : ℝ) ^ r.val * c r) := by ring
    · intro s _ hs i hi
      rw [matsui_eq35_geom_eval l q γ hq0 s hs i hi]
      apply mul_pos (pow_pos hγpos i.val)
      apply Finset.prod_pos
      intro j _
      have hqle : q ^ (2 * j) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
      have hmul : q ^ (2 * j) * γ < 1 := by nlinarith
      linarith
  have hneg : combM l q c (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) < 0 := by
    have hbd := theorem1a_exact_boundary l (by omega) q hq0 c 1 (by omega) ⟨0, by omega⟩ (by dsimp; omega)
    dsimp only at hbd
    rw [hbd]
    have hL : L_si l 1 0 c q = 1 - q ^ (-(l : ℤ)) * γ := by
      unfold L_si
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hlt0 : 0 + 0 < l := by omega
      have hlt1 : 0 + 1 < l := by omega
      rw [dite_eq_left hlt0, dite_eq_left hlt1, qBinom_zero_right hq0, qBinom_self hq0]
      simp only [c, pow_zero, pow_one, mul_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero]
      have hls : l - 1 + 1 = l := by omega
      rw [hls]
      ring
    rw [hL, qBinom_one_right hq0 (by omega : 1 ≤ l - 1), qBinom_one_right hq0 (by omega : 1 ≤ l)]
    have hpref : 0 < q ^ (1 * (l + 1)) * (qIntNat q (l - 1) / qIntNat q l) :=
      mul_pos (pow_pos hq0 _) (div_pos (qIntNat_pos hq0 (by omega)) (qIntNat_pos hq0 (by omega)))
    have hfact : 1 - q ^ (-(l : ℤ)) * γ < 0 := by
      have hql_pos : 0 < q ^ l := pow_pos hq0 l
      have hinv : q ^ (-(l : ℤ)) = (q ^ l)⁻¹ := by rw [zpow_neg, zpow_natCast]
      rw [hinv]
      have hgt : 1 < (q ^ l)⁻¹ * γ := by
        calc
          (1 : ℝ) = (q ^ l)⁻¹ * q ^ l := (inv_mul_cancel₀ (ne_of_gt hql_pos)).symm
          _ < (q ^ l)⁻¹ * γ := mul_lt_mul_of_pos_left hγ0 (inv_pos.mpr hql_pos)
      linarith
    exact mul_neg_of_pos_of_neg hpref hfact
  have hnot : ¬ IsMarkovGen (combM l q c) := by
    intro hM
    have hne : ((⟨0, by omega⟩, ⟨2, by omega⟩) : TwoSite l) ≠ (⟨1, by omega⟩, ⟨1, by omega⟩) := by
      intro heq
      have := congrArg (fun p : TwoSite l => p.1.val) heq
      dsimp at this
      omega
    have hge := hM.2.1 _ _ hne
    linarith
  exact ⟨hconj1, hneg, hnot⟩

end MatsuiMultistateASEP
