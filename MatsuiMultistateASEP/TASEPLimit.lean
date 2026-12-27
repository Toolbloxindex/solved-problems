module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Algebra.Order.Field
public import MatsuiMultistateASEP.FusedTL

@[expose] public section

namespace MatsuiMultistateASEP

open Finset Matrix Asymptotics Filter Topology

/-!
# Section 6: Exact `q → 0⁺` TASEP Limit, Resolution of Conjecture 2, and Mirror `q → +∞` Limit

Establishes Lemma 6.1 (exact `q → 0⁺` valuation of every summand in Proposition 2.3),
Theorem 4 (exact `O(q²)` convergence to the capacity-truncated multi-state TASEP, sharp
monotone positivity simplex `a₁ > ... > a_l > 0`, refutation of Conjecture 2 including
independent controllability for `l ≥ 2` and normalized `l ≥ 3`, facet convergence, and
batch-hopping extreme rays), and Corollary 6.2 (mirror `q → +∞` rightward-hopping TASEP limit).
-/

/-! ### Multi-state TASEP generator definitions -/

/-- Local leftward-hopping capacity `C(r, s) = min(s, l - r)`. -/
def localCap (l : ℕ) (r s : Fin (l + 1)) : ℕ :=
  min s.val (l - r.val)

/-- Exact `q → 0⁺` multi-state TASEP limit generator `M^{(l), TASEP}(a)` (Eqs. 1.17-1.19). -/
noncomputable def tasepLimitM (l : ℕ) (a : Fin l → ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  Matrix.of fun row col =>
    if row.1.val + row.2.val = col.1.val + col.2.val then
      if row = col then
        if 1 ≤ localCap l col.1 col.2 then
          -(if h : 0 < l then a ⟨0, h⟩ else 0)
        else 0
      else if col.1.val < row.1.val then
        let x := row.1.val - col.1.val
        let C := localCap l col.1 col.2
        if x < C then
          (if h1 : x - 1 < l then a ⟨x - 1, h1⟩ else 0) -
          (if h2 : x < l then a ⟨x, h2⟩ else 0)
        else
          (if h1 : x - 1 < l then a ⟨x - 1, h1⟩ else 0)
      else 0
    else 0

/-- Strict leftward-hopping multi-state TASEP predicate: Markov generator with vanishing rightward
rates, strictly positive rates for all allowed leftward hops (`col.1 < row.1`, particle-conserving),
and strictly negative diagonal entries on all active states (`1 ≤ localCap`). -/
def IsStrictLeftTASEP {l : ℕ} (M : Matrix (TwoSite l) (TwoSite l) ℝ) : Prop :=
  IsMarkovGen M ∧
  (∀ row col : TwoSite l, row.1.val < col.1.val → M row col = 0) ∧
  (∀ row col : TwoSite l, row.1.val + row.2.val = col.1.val + col.2.val →
    col.1.val < row.1.val → 0 < M row col) ∧
  (∀ col : TwoSite l, 1 ≤ localCap l col.1 col.2 → M col col < 0)

/-- Deterministic `min(m + 1, s, l - r)`-particle batch-hopping TASEP generator `M_batch^{(m+1)}`
(0-based `m : Fin l`), corresponding to the step vector `a^{(m)} = (1, ..., 1, 0, ..., 0)`. -/
noncomputable def batchTASEPM (l : ℕ) (m : Fin l) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  tasepLimitM l (fun i => if i.val ≤ m.val then 1 else 0)

/-! ### Purely algebraic `1 + O(q²)` calculus on `nhdsWithin 0 (Set.Ioi 0)` -/

/-- Shorthand for `f(q) = 1 + O(q²)` as `q → 0⁺`. -/
private def IsOnePlusO2 (f : ℝ → ℝ) : Prop :=
  (fun q : ℝ => f q - 1) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun q : ℝ => q ^ 2)

private theorem isBigO_sq_of_bound {f : ℝ → ℝ} (C δ : ℝ) (hδ : 0 < δ)
    (h : ∀ q : ℝ, 0 < q → q < δ → |f q| ≤ C * q ^ 2) :
    f =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun q : ℝ => q ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) ?_⟩
  intro q ⟨hq0, hqδ⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg q)] using h q hq0 hqδ

private theorem isOnePlusO2_iff_bound {f : ℝ → ℝ} :
    IsOnePlusO2 f ↔
      ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ → |f q - 1| ≤ C * q ^ 2 := by
  constructor
  · intro hf
    rw [IsOnePlusO2, Asymptotics.isBigO_iff] at hf
    obtain ⟨C, hEv⟩ := hf
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
    refine ⟨max C 0, δ, le_max_right _ _, hδ, ?_⟩
    intro q hq0 hqδ
    have hb : ‖f q - 1‖ ≤ C * ‖q ^ 2‖ := hsub ⟨hq0, hqδ⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg q)] at hb
    exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg q))
  · rintro ⟨C, δ, _, hδ, h⟩
    exact isBigO_sq_of_bound C δ hδ h

private theorem isOnePlusO2_const_one : IsOnePlusO2 (fun _ => 1) := by
  exact isBigO_sq_of_bound 0 1 zero_lt_one (fun q _ _ => by simp)

private theorem isOnePlusO2_mul {f g : ℝ → ℝ} (hf : IsOnePlusO2 f) (hg : IsOnePlusO2 g) :
    IsOnePlusO2 (fun q => f q * g q) := by
  obtain ⟨Cf, δf, hCf, hδf, hbf⟩ := isOnePlusO2_iff_bound.mp hf
  obtain ⟨Cg, δg, hCg, hδg, hbg⟩ := isOnePlusO2_iff_bound.mp hg
  let δ := min (min δf δg) 1
  have hδ : 0 < δ := lt_min (lt_min hδf hδg) zero_lt_one
  refine isBigO_sq_of_bound (Cf * (1 + Cg) + Cg) δ hδ ?_
  intro q hq0 hqδ
  have hqf : q < δf := lt_of_lt_of_le hqδ (le_trans (min_le_left _ _) (min_le_left _ _))
  have hqg : q < δg := lt_of_lt_of_le hqδ (le_trans (min_le_left _ _) (min_le_right _ _))
  have hq1 : q < 1 := lt_of_lt_of_le hqδ (min_le_right _ _)
  have hf1 := hbf q hq0 hqf
  have hg1 := hbg q hq0 hqg
  have hq2_le : q ^ 2 ≤ 1 := by nlinarith
  have hg_abs : |g q| ≤ 1 + Cg := by
    have htri : |g q| - |1| ≤ |g q - 1| := abs_sub_abs_le_abs_sub (g q) 1
    simp only [abs_one] at htri
    nlinarith
  have hsplit : f q * g q - 1 = (f q - 1) * g q + (g q - 1) := by ring
  rw [hsplit]
  calc
    |(f q - 1) * g q + (g q - 1)|
        ≤ |(f q - 1) * g q| + |g q - 1| := abs_add_le _ _
    _ = |f q - 1| * |g q| + |g q - 1| := by rw [abs_mul]
    _ ≤ (Cf * q ^ 2) * (1 + Cg) + Cg * q ^ 2 := by
      have h1 : |f q - 1| * |g q| ≤ (Cf * q ^ 2) * (1 + Cg) :=
        mul_le_mul hf1 hg_abs (abs_nonneg _) (mul_nonneg hCf (sq_nonneg q))
      linarith
    _ = (Cf * (1 + Cg) + Cg) * q ^ 2 := by ring

private theorem isOnePlusO2_inv {f : ℝ → ℝ} (hf : IsOnePlusO2 f) :
    IsOnePlusO2 (fun q => (f q)⁻¹) := by
  obtain ⟨Cf, δf, hCf, hδf, hbf⟩ := isOnePlusO2_iff_bound.mp hf
  let δ := min δf (min 1 (1 / (2 * (Cf + 1))))
  have hδ : 0 < δ := lt_min hδf (lt_min zero_lt_one (by positivity))
  refine isBigO_sq_of_bound (2 * Cf) δ hδ ?_
  intro q hq0 hqδ
  have hqf : q < δf := lt_of_lt_of_le hqδ (min_le_left _ _)
  have hq1 : q < 1 := lt_of_lt_of_le hqδ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hqc : q < 1 / (2 * (Cf + 1)) :=
    lt_of_lt_of_le hqδ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hf1 := hbf q hq0 hqf
  have hsmall : Cf * q ^ 2 ≤ 1 / 2 := by
    have hq2 : q ^ 2 ≤ q := by nlinarith
    have h1 : (Cf + 1) * q < 1 / 2 := by
      have hpos : 0 < 2 * (Cf + 1) := by positivity
      have := (lt_div_iff₀ hpos).mp hqc
      linarith
    nlinarith
  have hfq_ge : (1 : ℝ) / 2 ≤ f q := by
    have := (abs_le.mp hf1).1
    linarith
  have hfq_pos : 0 < f q := by linarith
  have heq : (f q)⁻¹ - 1 = -(f q - 1) / f q := by
    have hne : f q ≠ 0 := ne_of_gt hfq_pos
    field_simp
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos hfq_pos]
  rw [div_le_iff₀ hfq_pos]
  calc |f q - 1| ≤ Cf * q ^ 2 := hf1
    _ = (2 * Cf * q ^ 2) * (1 / 2) := by ring
    _ ≤ (2 * Cf * q ^ 2) * f q := mul_le_mul_of_nonneg_left hfq_ge (by positivity)

private theorem isOnePlusO2_div {f g : ℝ → ℝ} (hf : IsOnePlusO2 f) (hg : IsOnePlusO2 g) :
    IsOnePlusO2 (fun q => f q / g q) := by
  simpa [div_eq_mul_inv] using isOnePlusO2_mul hf (isOnePlusO2_inv hg)

private theorem isOnePlusO2_qIntNat (n : ℕ) (hn : 1 ≤ n) :
    IsOnePlusO2 (fun q : ℝ => q ^ ((n - 1 : ℕ) : ℤ) * qIntNat q n) := by
  refine isBigO_sq_of_bound ((n - 1 : ℕ) : ℝ) 1 zero_lt_one ?_
  intro q hq0 hq1
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hexp : q ^ ((n - 1 : ℕ) : ℤ) * qIntNat q n - 1 =
      ∑ j ∈ Finset.range (n - 1), q ^ (2 * (j + 1)) := by
    unfold qIntNat
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hn_eq, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [Nat.add_sub_cancel]
    have h0 : q ^ ((n - 1 : ℕ) : ℤ) * q ^ (2 * ((0 : ℕ) : ℤ) + 1 - (((n - 1) + 1 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_add₀ hqne]
      have hz : ((n - 1 : ℕ) : ℤ) + (2 * ((0 : ℕ) : ℤ) + 1 - (((n - 1) + 1 : ℕ) : ℤ)) = 0 := by
        push_cast; ring
      rw [hz, zpow_zero]
    rw [h0, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [← zpow_add₀ hqne, ← zpow_natCast]
    congr 1; push_cast; ring
  rw [hexp]
  have hnn : 0 ≤ ∑ j ∈ Finset.range (n - 1), q ^ (2 * (j + 1)) :=
    Finset.sum_nonneg (fun j _ => pow_nonneg (le_of_lt hq0) _)
  rw [abs_of_nonneg hnn]
  calc
    ∑ j ∈ Finset.range (n - 1), q ^ (2 * (j + 1))
        ≤ ∑ _j ∈ Finset.range (n - 1), q ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          exact pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by omega)
    _ = ((n - 1 : ℕ) : ℝ) * q ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem isOnePlusO2_qFact (n : ℕ) :
    IsOnePlusO2 (fun q : ℝ => q ^ ((n.choose 2 : ℕ) : ℤ) * qFact q n) := by
  induction n with
  | zero =>
    simpa [qFact] using isOnePlusO2_const_one
  | succ n ih =>
    have hmul := isOnePlusO2_mul ih (isOnePlusO2_qIntNat (n + 1) (Nat.succ_pos n))
    have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have heq : ∀ᶠ q : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (q ^ ((n.choose 2 : ℕ) : ℤ) * qFact q n) *
          (q ^ (((n + 1) - 1 : ℕ) : ℤ) * qIntNat q (n + 1)) =
        q ^ (((n + 1).choose 2 : ℕ) : ℤ) * qFact q (n + 1) := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
      intro q hq
      have hqne : q ≠ 0 := ne_of_gt hq
      rw [qFact_succ, Nat.add_sub_cancel, hchoose]
      calc
        q ^ ((n.choose 2 : ℕ) : ℤ) * qFact q n * (q ^ (n : ℤ) * qIntNat q (n + 1))
            = (q ^ ((n.choose 2 : ℕ) : ℤ) * q ^ (n : ℤ)) * (qFact q n * qIntNat q (n + 1)) := by ring
        _ = q ^ (((n.choose 2 + n : ℕ) : ℤ)) * (qFact q n * qIntNat q (n + 1)) := by
            rw [← zpow_add₀ hqne, ← Nat.cast_add]
    exact hmul.congr' (heq.mono (fun q h => by dsimp only; rw [h])) (Filter.EventuallyEq.refl _ _)

private theorem choose_two_sub_identity {n k : ℕ} (hk : k ≤ n) :
    n.choose 2 = k.choose 2 + (n - k).choose 2 + k * (n - k) := by
  have h2 : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m => by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have hmul2 : 2 * n.choose 2 = 2 * (k.choose 2 + (n - k).choose 2 + k * (n - k)) := by
    rw [mul_add, mul_add, h2 n, h2 k, h2 (n - k)]
    have hnk : n = k + (n - k) := (Nat.add_sub_cancel' hk).symm
    set d := n - k
    rw [hnk]
    cases k with
    | zero => simp
    | succ k' =>
      cases d with
      | zero => simp
      | succ d' =>
        simp only [Nat.add_sub_cancel]
        have h1 : k' + 1 + (d' + 1) - 1 = k' + d' + 1 := by omega
        rw [h1]; ring
  omega

private theorem isOnePlusO2_qBinom (n k : ℕ) (hk : k ≤ n) :
    IsOnePlusO2 (fun q : ℝ => q ^ ((k * (n - k) : ℕ) : ℤ) * qBinom q n k) := by
  have hdiv := isOnePlusO2_div (isOnePlusO2_qFact n)
    (isOnePlusO2_mul (isOnePlusO2_qFact k) (isOnePlusO2_qFact (n - k)))
  have heq : ∀ᶠ q : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (q ^ ((n.choose 2 : ℕ) : ℤ) * qFact q n) /
        ((q ^ ((k.choose 2 : ℕ) : ℤ) * qFact q k) *
          (q ^ (((n - k).choose 2 : ℕ) : ℤ) * qFact q (n - k))) =
      q ^ ((k * (n - k) : ℕ) : ℤ) * qBinom q n k := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
    intro q hq
    have hqne : q ≠ 0 := ne_of_gt hq
    unfold qBinom
    rw [ite_eq_left hk]
    have hfk : qFact q k ≠ 0 := qFact_ne_zero hq k
    have hfnk : qFact q (n - k) ≠ 0 := qFact_ne_zero hq (n - k)
    have hpow :
        q ^ ((n.choose 2 : ℕ) : ℤ) =
          q ^ ((k.choose 2 : ℕ) : ℤ) * q ^ (((n - k).choose 2 : ℕ) : ℤ) *
            q ^ ((k * (n - k) : ℕ) : ℤ) := by
      rw [← zpow_add₀ hqne, ← zpow_add₀ hqne, choose_two_sub_identity hk, Nat.cast_add, Nat.cast_add]
    rw [hpow]
    have hp1 : q ^ ((k.choose 2 : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ hqne
    have hp2 : q ^ (((n - k).choose 2 : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ hqne
    field_simp
  exact hdiv.congr' (heq.mono (fun q h => by dsimp only; rw [h])) (Filter.EventuallyEq.refl _ _)

private theorem isBigO_sq_of_pos_exp {f : ℝ → ℝ} (c : ℝ) {V : ℕ} (hV : 2 ≤ V)
    (hf : IsOnePlusO2 f) :
    (fun q : ℝ => c * q ^ V * f q) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun q : ℝ => q ^ 2) := by
  obtain ⟨Cf, δf, hCf, hδf, hbf⟩ := isOnePlusO2_iff_bound.mp hf
  let δ := min δf 1
  have hδ : 0 < δ := lt_min hδf zero_lt_one
  refine isBigO_sq_of_bound (|c| * (1 + Cf)) δ hδ ?_
  intro q hq0 hqδ
  have hqf : q < δf := lt_of_lt_of_le hqδ (min_le_left _ _)
  have hq1 : q < 1 := lt_of_lt_of_le hqδ (min_le_right _ _)
  have hf1 := hbf q hq0 hqf
  have hq2_le : q ^ 2 ≤ 1 := by nlinarith
  have hqV_le : q ^ V ≤ q ^ 2 := pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hV
  have hf_abs : |f q| ≤ 1 + Cf := by
    have htri : |f q| - |1| ≤ |f q - 1| := abs_sub_abs_le_abs_sub (f q) 1
    simp only [abs_one] at htri
    nlinarith
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hq0) V)]
  calc
    |c| * q ^ V * |f q| ≤ |c| * q ^ 2 * (1 + Cf) := by
      have h1 : |c| * q ^ V ≤ |c| * q ^ 2 := mul_le_mul_of_nonneg_left hqV_le (abs_nonneg c)
      exact mul_le_mul h1 hf_abs (abs_nonneg _) (mul_nonneg (abs_nonneg c) (sq_nonneg q))
    _ = |c| * (1 + Cf) * q ^ 2 := by ring

private theorem isBigO_sq_sub_const {f : ℝ → ℝ} (c : ℝ) (hf : IsOnePlusO2 f) :
    (fun q : ℝ => c * f q - c) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun q : ℝ => q ^ 2) := by
  have h := hf.const_mul_left c
  exact h.congr (fun q => by ring) (fun _ => rfl)

private theorem isBigO_sq_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ S, g i =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun q : ℝ => q ^ 2)) :
    (fun q : ℝ => ∑ i ∈ S, g i q) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun q : ℝ => q ^ 2) := by
  classical
  induction S using Finset.induction with
  | empty => exact isBigO_sq_of_bound 0 1 zero_lt_one (fun _ _ _ => by simp)
  | insert a S ha ih =>
    have h1 := hg a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (fun q => by rw [Finset.sum_insert ha]) (fun _ => rfl)

/-! ### Lemma 6.1: Exact `q → 0⁺` valuation identity -/

/-- Exact valuation exponent `V(r, a)` from Lemma 6.1 (Eq. 6.2). -/
def valuationExp (l r a rL rR sR : ℕ) : ℤ :=
  let uL : ℤ := (rL : ℤ) - a
  let uR : ℤ := (rR : ℤ) - a
  let b : ℤ := (rR : ℤ) + sR - r - a
  uR * (2 * ((l : ℤ) - rR) + uR + 2 * b + 1) + ((r : ℤ) - uL) * ((r : ℤ) - uL - 1)

/-- Lemma 6.1 (Valuation parity, nonnegativity, and exact zero locus, Eq. 6.2-6.3). -/
theorem lemma6_1_valuation (l r a rL rR sR : ℕ)
    (hrL : a ≤ rL) (hrR : a ≤ rR) (hrR_l : rR ≤ l)
    (huL_r : rL - a ≤ r) (hb : r + a ≤ rR + sR) :
    let V := valuationExp l r a rL rR sR
    Even V ∧ 0 ≤ V ∧
    (V = 0 ↔ rR = a ∧ (r - (rL - a) = 0 ∨ r - (rL - a) = 1)) := by
  dsimp only [valuationExp]
  set uL : ℤ := (rL : ℤ) - a
  set uR : ℤ := (rR : ℤ) - a
  set b : ℤ := (rR : ℤ) + sR - r - a
  have huR0 : 0 ≤ uR := by omega
  have hb0 : 0 ≤ b := by omega
  have hlr0 : 0 ≤ (l : ℤ) - rR := by omega
  have hru0 : 0 ≤ (r : ℤ) - uL := by omega
  have heven_pair : ∀ m : ℤ, Even (m * (m - 1)) := fun m => by
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (2 * k - 1), by rw [hk]; ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [hk]; ring⟩
  have heven1 : Even (uR * (2 * ((l : ℤ) - rR) + uR + 2 * b + 1)) := by
    have hsplit : uR * (2 * ((l : ℤ) - rR) + uR + 2 * b + 1) =
        2 * (uR * ((l : ℤ) - rR + b + 1)) + uR * (uR - 1) := by ring
    rw [hsplit]
    exact (even_two_mul _).add (heven_pair uR)
  have heven2 : Even (((r : ℤ) - uL) * ((r : ℤ) - uL - 1)) := heven_pair ((r : ℤ) - uL)
  have hnn1 : 0 ≤ uR * (2 * ((l : ℤ) - rR) + uR + 2 * b + 1) := by nlinarith
  have hnn2 : 0 ≤ ((r : ℤ) - uL) * ((r : ℤ) - uL - 1) := by
    by_cases h0 : (r : ℤ) - uL = 0
    · rw [h0]; norm_num
    · have h1 : 1 ≤ (r : ℤ) - uL := by omega
      nlinarith
  refine ⟨heven1.add heven2, add_nonneg hnn1 hnn2, ?_⟩
  constructor
  · intro h0
    have ht1 : uR * (2 * ((l : ℤ) - rR) + uR + 2 * b + 1) = 0 := by linarith
    have ht2 : ((r : ℤ) - uL) * ((r : ℤ) - uL - 1) = 0 := by linarith
    have hpos_fac : 0 < 2 * ((l : ℤ) - rR) + uR + 2 * b + 1 := by linarith
    have huR_eq : uR = 0 := (mul_eq_zero.mp ht1).resolve_right (ne_of_gt hpos_fac)
    have hru_eq : (r : ℤ) - uL = 0 ∨ (r : ℤ) - uL - 1 = 0 := mul_eq_zero.mp ht2
    exact ⟨by omega, by omega⟩
  · rintro ⟨haR, hru⟩
    have huR_eq : uR = 0 := by omega
    have hru_eq : ((r : ℤ) - uL) * ((r : ℤ) - uL - 1) = 0 := by
      rcases hru with h0 | h1
      · have : (r : ℤ) - uL = 0 := by omega
        rw [this, zero_mul]
      · have : (r : ℤ) - uL - 1 = 0 := by omega
        rw [this, mul_zero]
    rw [huR_eq, zero_mul, zero_add, hru_eq]

/-- Raw algebraic summand `T_{r, a}(q)` of `q^{rl} [l; r]_q M^{(l; r)}((rL, sL), (rR, sR))`. -/
private noncomputable def summandT (l r a : ℕ) (row col : TwoSite l) (q : ℝ) : ℝ :=
  -((-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ))) *
    (q ^ ((r * l : ℕ) : ℤ) * qBinom q l r) *
    q ^ ((l : ℤ) * ((row.2.val : ℤ) - (col.2.val : ℤ))) *
    (qBinom q l col.1.val * qBinom q l col.2.val)⁻¹ *
    (q ^ (((row.1.val + col.1.val : ℤ) - r - 2 * a) * (l + 1) +
        (r : ℤ) * ((col.2.val : ℤ) - row.1.val)) *
      qBinom q (l - r) a *
      qBinomInt q r ((row.1.val : ℤ) - a) *
      qBinomInt q r ((col.1.val : ℤ) - a) *
      qBinomInt q (l - r) ((col.1.val : ℤ) + col.2.val - r - a))

/-- Lemma 6.1 (Asymptotic evaluation of every summand `T_{r, a}(q)` as `q → 0⁺`). -/
private theorem summandT_asym (l r a : ℕ) (hl : 1 ≤ l) (hr1 : 1 ≤ r) (hrl : r ≤ l)
    (row col : TwoSite l) (hcons : row.1.val + row.2.val = col.1.val + col.2.val) :
    let V := valuationExp l r a row.1.val col.1.val col.2.val
    let adm := a ≤ l - r ∧ a ≤ row.1.val ∧ row.1.val - a ≤ r ∧
      a ≤ col.1.val ∧ col.1.val - a ≤ r ∧
      r + a ≤ col.1.val + col.2.val ∧ col.1.val + col.2.val - r - a ≤ l - r
    (adm ∧ V = 0 →
      (fun q : ℝ => summandT l r a row col q - (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1)) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun q : ℝ => q ^ 2)) ∧
    ((¬ adm ∨ V ≠ 0) →
      (fun q : ℝ => summandT l r a row col q) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun q : ℝ => q ^ 2)) := by
  have _ := hl; have _ := hr1
  intro V adm
  have hcol1 : col.1.val ≤ l := Nat.lt_succ_iff.mp col.1.isLt
  have hcol2 : col.2.val ≤ l := Nat.lt_succ_iff.mp col.2.isLt
  by_cases hadm : adm
  · rcases hadm with ⟨halr, harL, huLr, harR, huRr, hb0, hblr⟩
    set uL := row.1.val - a
    set uR := col.1.val - a
    set b := col.1.val + col.2.val - r - a
    have hval := lemma6_1_valuation l r a row.1.val col.1.val col.2.val harL harR hcol1 huLr hb0
    have hV_nonneg : 0 ≤ V := hval.2.1
    set Vnat : ℕ := V.toNat
    have hV_eq : (Vnat : ℤ) = V := Int.toNat_of_nonneg hV_nonneg
    -- Build the 1 + O(q²) normalized product f(q)
    let f : ℝ → ℝ := fun q =>
      (q ^ ((r * (l - r) : ℕ) : ℤ) * qBinom q l r) *
      (q ^ ((a * (l - r - a) : ℕ) : ℤ) * qBinom q (l - r) a) *
      (q ^ ((uL * (r - uL) : ℕ) : ℤ) * qBinom q r uL) *
      (q ^ ((uR * (r - uR) : ℕ) : ℤ) * qBinom q r uR) *
      (q ^ ((b * (l - r - b) : ℕ) : ℤ) * qBinom q (l - r) b) /
      ((q ^ ((col.1.val * (l - col.1.val) : ℕ) : ℤ) * qBinom q l col.1.val) *
       (q ^ ((col.2.val * (l - col.2.val) : ℕ) : ℤ) * qBinom q l col.2.val))
    have hf : IsOnePlusO2 f :=
      isOnePlusO2_div
        (isOnePlusO2_mul
          (isOnePlusO2_mul
            (isOnePlusO2_mul
              (isOnePlusO2_mul (isOnePlusO2_qBinom l r hrl) (isOnePlusO2_qBinom (l - r) a halr))
              (isOnePlusO2_qBinom r uL huLr))
            (isOnePlusO2_qBinom r uR huRr))
          (isOnePlusO2_qBinom (l - r) b hblr))
        (isOnePlusO2_mul (isOnePlusO2_qBinom l col.1.val hcol1) (isOnePlusO2_qBinom l col.2.val hcol2))
    -- Exact algebraic identity on q > 0: summandT = (-1)^(sL - sR - 1) * q^Vnat * f(q)
    have hfac : ∀ᶠ q : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        summandT l r a row col q =
          (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1) * q ^ Vnat * f q := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
      intro q hq
      have hqne : q ≠ 0 := ne_of_gt hq
      unfold summandT
      have hcast_uL : (row.1.val : ℤ) - a = (uL : ℤ) := by dsimp [uL]; zify [harL]
      have hcast_uR : (col.1.val : ℤ) - a = (uR : ℤ) := by dsimp [uR]; zify [harR]
      have hcast_b : (col.1.val : ℤ) + col.2.val - r - a = (b : ℤ) := by
        dsimp [b]; have : r + a ≤ col.1.val + col.2.val := hb0; omega
      rw [hcast_uL, hcast_uR, hcast_b, qBinomInt_ofNat, qBinomInt_ofNat, qBinomInt_ofNat]
      have hsign : -((-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ))) =
          (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1) := by
        conv_rhs => rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg_one, inv_neg, inv_one]
        ring
      have hV_sum :
          ((r * l : ℕ) : ℤ) + (l : ℤ) * ((row.2.val : ℤ) - (col.2.val : ℤ)) +
            (((row.1.val + col.1.val : ℤ) - r - 2 * a) * (l + 1) +
              (r : ℤ) * ((col.2.val : ℤ) - row.1.val)) +
            ((col.1.val * (l - col.1.val) : ℕ) : ℤ) + ((col.2.val * (l - col.2.val) : ℕ) : ℤ) -
            ((r * (l - r) : ℕ) : ℤ) - ((a * (l - r - a) : ℕ) : ℤ) -
            ((uL * (r - uL) : ℕ) : ℤ) - ((uR * (r - uR) : ℕ) : ℤ) -
            ((b * (l - r - b) : ℕ) : ℤ) = (Vnat : ℤ) := by
        rw [hV_eq]
        dsimp only [V, valuationExp]
        have hrow2 : (row.2.val : ℤ) - (col.2.val : ℤ) = (col.1.val : ℤ) - (row.1.val : ℤ) := by omega
        rw [hrow2]
        have huL_eq : (uL : ℤ) = (row.1.val : ℤ) - a := by omega
        have huR_eq : (uR : ℤ) = (col.1.val : ℤ) - a := by omega
        have hb_eq : (b : ℤ) = (col.1.val : ℤ) + col.2.val - r - a := by omega
        push_cast
        zify [hcol1, hcol2, hrl, halr, huLr, huRr, hblr]
        rw [huL_eq, huR_eq, hb_eq]
        ring
      have hqpow :
          q ^ ((r * l : ℕ) : ℤ) * q ^ ((l : ℤ) * ((row.2.val : ℤ) - (col.2.val : ℤ))) *
            q ^ (((row.1.val + col.1.val : ℤ) - r - 2 * a) * (l + 1) +
              (r : ℤ) * ((col.2.val : ℤ) - row.1.val)) *
            (q ^ ((col.1.val * (l - col.1.val) : ℕ) : ℤ) *
              q ^ ((col.2.val * (l - col.2.val) : ℕ) : ℤ)) =
          q ^ Vnat *
            (q ^ ((r * (l - r) : ℕ) : ℤ) * q ^ ((a * (l - r - a) : ℕ) : ℤ) *
              q ^ ((uL * (r - uL) : ℕ) : ℤ) * q ^ ((uR * (r - uR) : ℕ) : ℤ) *
              q ^ ((b * (l - r - b) : ℕ) : ℤ)) := by
        rw [← zpow_natCast q Vnat]
        simp only [← zpow_add₀ hqne]
        congr 1; linarith
      dsimp only [f]
      rw [hsign]
      have hqb1 : qBinom q l col.1.val ≠ 0 := qBinom_ne_zero hq hcol1
      have hqb2 : qBinom q l col.2.val ≠ 0 := qBinom_ne_zero hq hcol2
      have hp1 : q ^ ((col.1.val * (l - col.1.val) : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ hqne
      have hp2 : q ^ ((col.2.val * (l - col.2.val) : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ hqne
      have hden2 :
          (q ^ ((col.1.val * (l - col.1.val) : ℕ) : ℤ) * qBinom q l col.1.val) *
            (q ^ ((col.2.val * (l - col.2.val) : ℕ) : ℤ) * qBinom q l col.2.val) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hp1 hqb1) (mul_ne_zero hp2 hqb2)
      rw [← mul_div_assoc, eq_div_iff hden2]
      have hcancel : (qBinom q l col.1.val * qBinom q l col.2.val)⁻¹ *
          (qBinom q l col.1.val * qBinom q l col.2.val) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero hqb1 hqb2)
      calc
        (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1) *
            (q ^ ((r * l : ℕ) : ℤ) * qBinom q l r) *
            q ^ ((l : ℤ) * ((row.2.val : ℤ) - (col.2.val : ℤ))) *
            (qBinom q l col.1.val * qBinom q l col.2.val)⁻¹ *
            (q ^ (((row.1.val + col.1.val : ℤ) - r - 2 * a) * (l + 1) +
                (r : ℤ) * ((col.2.val : ℤ) - row.1.val)) *
              qBinom q (l - r) a * qBinom q r uL * qBinom q r uR * qBinom q (l - r) b) *
            ((q ^ ((col.1.val * (l - col.1.val) : ℕ) : ℤ) * qBinom q l col.1.val) *
              (q ^ ((col.2.val * (l - col.2.val) : ℕ) : ℤ) * qBinom q l col.2.val))
            = (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1) *
              ((qBinom q l col.1.val * qBinom q l col.2.val)⁻¹ *
                (qBinom q l col.1.val * qBinom q l col.2.val)) *
              (q ^ ((r * l : ℕ) : ℤ) * q ^ ((l : ℤ) * ((row.2.val : ℤ) - (col.2.val : ℤ))) *
                q ^ (((row.1.val + col.1.val : ℤ) - r - 2 * a) * (l + 1) +
                  (r : ℤ) * ((col.2.val : ℤ) - row.1.val)) *
                (q ^ ((col.1.val * (l - col.1.val) : ℕ) : ℤ) *
                  q ^ ((col.2.val * (l - col.2.val) : ℕ) : ℤ))) *
              (qBinom q l r * qBinom q (l - r) a * qBinom q r uL * qBinom q r uR * qBinom q (l - r) b) := by
              ring
        _ = (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1) * 1 *
              (q ^ Vnat *
                (q ^ ((r * (l - r) : ℕ) : ℤ) * q ^ ((a * (l - r - a) : ℕ) : ℤ) *
                  q ^ ((uL * (r - uL) : ℕ) : ℤ) * q ^ ((uR * (r - uR) : ℕ) : ℤ) *
                  q ^ ((b * (l - r - b) : ℕ) : ℤ))) *
              (qBinom q l r * qBinom q (l - r) a * qBinom q r uL * qBinom q r uR * qBinom q (l - r) b) := by
              rw [hcancel, hqpow]
        _ = _ := by ring
    constructor
    · rintro ⟨_, hV0⟩
      have hVn0 : Vnat = 0 := by omega
      have hO := isBigO_sq_sub_const ((-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1)) hf
      exact hO.congr' (hfac.mono (fun q hq => by dsimp only; rw [hq, hVn0, pow_zero, mul_one]))
        (Filter.EventuallyEq.refl _ _)
    · intro hor
      have hVne : V ≠ 0 := hor.resolve_left (not_not.mpr ⟨halr, harL, huLr, harR, huRr, hb0, hblr⟩)
      have hV2 : 2 ≤ Vnat := by
        rcases hval.1 with ⟨k, hk⟩
        omega
      have hO := isBigO_sq_of_pos_exp ((-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1)) hV2 hf
      exact hO.congr' (hfac.mono (fun q hq => by dsimp only; rw [hq])) (Filter.EventuallyEq.refl _ _)
  · -- Inadmissible (r, a): summandT vanishes identically for all q!
    have hzero : ∀ q : ℝ, summandT l r a row col q = 0 := by
      intro q
      unfold summandT
      by_cases h1 : a ≤ l - r
      · by_cases h2 : a ≤ row.1.val
        · by_cases h3 : row.1.val - a ≤ r
          · by_cases h4 : a ≤ col.1.val
            · by_cases h5 : col.1.val - a ≤ r
              · by_cases h6 : r + a ≤ col.1.val + col.2.val
                · have h7 : l - r < col.1.val + col.2.val - r - a := by
                    by_contra hle; exact hadm ⟨h1, h2, h3, h4, h5, h6, by omega⟩
                  have h0 : qBinomInt q (l - r) ((col.1.val : ℤ) + col.2.val - r - a) = 0 :=
                    qBinomInt_eq_zero_of_gt q (l - r) (by omega)
                  rw [h0]; ring
                · have h0 : qBinomInt q (l - r) ((col.1.val : ℤ) + col.2.val - r - a) = 0 :=
                    qBinomInt_eq_zero_of_neg q (l - r) (by omega)
                  rw [h0]; ring
              · have h0 : qBinomInt q r ((col.1.val : ℤ) - a) = 0 :=
                  qBinomInt_eq_zero_of_gt q r (by omega)
                rw [h0]; ring
            · have h0 : qBinomInt q r ((col.1.val : ℤ) - a) = 0 :=
                qBinomInt_eq_zero_of_neg q r (by omega)
              rw [h0]; ring
          · have h0 : qBinomInt q r ((row.1.val : ℤ) - a) = 0 :=
              qBinomInt_eq_zero_of_gt q r (by omega)
            rw [h0]; ring
        · have h0 : qBinomInt q r ((row.1.val : ℤ) - a) = 0 :=
            qBinomInt_eq_zero_of_neg q r (by omega)
          rw [h0]; ring
      · have h0 : qBinom q (l - r) a = 0 := qBinom_eq_zero_of_lt q (by omega)
        rw [h0]; ring
    constructor
    · rintro ⟨ha', _⟩; exact False.elim (hadm ha')
    · intro _; exact (isBigO_sq_of_bound 0 1 zero_lt_one (fun _ _ _ => by simp)).congr
        (fun q => (hzero q).symm) (fun _ => rfl)

/-! ### Theorem 4(a): Exact `O(q²)` convergence to the capacity-truncated TASEP -/

/-- Theorem 4(a) (Eqs. 1.17-1.19): Every matrix element of `combM l q (fun r => q^{(r+1)l} a r)`
converges as `q → 0⁺` at exact rate `O(q²)` to `tasepLimitM l a`. -/
theorem theorem4a_tasep_convergence (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) (row col : TwoSite l) :
    (fun q : ℝ => combM l q (fun r => q ^ ((r.val + 1) * l) * a r) row col -
      tasepLimitM l a row col) =O[nhdsWithin 0 (Set.Ioi 0)] (fun q : ℝ => q ^ 2) := by
  by_cases hcons : row.1.val + row.2.val = col.1.val + col.2.val
  · -- Express combM on q > 0 as double sum over r : Fin l and k ∈ Finset.range (l - (r+1) + 1)
    let limCoeff : Fin l → ℕ → ℝ := fun r k =>
      let r' := r.val + 1
      if k ≤ l - r' ∧ k ≤ row.1.val ∧ row.1.val - k ≤ r' ∧
         k ≤ col.1.val ∧ col.1.val - k ≤ r' ∧
         r' + k ≤ col.1.val + col.2.val ∧ col.1.val + col.2.val - r' - k ≤ l - r' ∧
         valuationExp l r' k row.1.val col.1.val col.2.val = 0
      then (-1 : ℝ) ^ r.val * a r * (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1)
      else 0
    have hcomb_eq : ∀ᶠ q : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        combM l q (fun r => q ^ ((r.val + 1) * l) * a r) row col =
          ∑ r : Fin l, ∑ k ∈ Finset.range (l - (r.val + 1) + 1),
            (-1 : ℝ) ^ r.val * a r * summandT l (r.val + 1) k row col q := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
      intro q hq
      unfold combM
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro r _
      unfold fusedM simConj
      simp only [Matrix.neg_apply, Matrix.of_apply]
      rw [prop2_3_closed_form l (r.val + 1) hl (Nat.succ_pos r.val) r.isLt q hq]
      rw [ite_eq_left hcons]
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _
      unfold summandT
      rw [zpow_natCast]
      ring
    -- Every pair (r, k) satisfies ((-1)^r * a r * summandT - limCoeff r k) =O q^2
    have hpair_O : ∀ r : Fin l, ∀ k ∈ Finset.range (l - (r.val + 1) + 1),
        (fun q : ℝ => (-1 : ℝ) ^ r.val * a r * summandT l (r.val + 1) k row col q - limCoeff r k) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
          (fun q : ℝ => q ^ 2) := by
      intro r k _
      have ha := summandT_asym l (r.val + 1) k hl (Nat.succ_pos r.val) r.isLt row col hcons
      dsimp only [limCoeff]
      split_ifs with hc
      · have hO := (ha.1 ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.1⟩, hc.2.2.2.2.2.2.2⟩).const_mul_left ((-1 : ℝ) ^ r.val * a r)
        exact hO.congr (fun q => by ring) (fun _ => rfl)
      · have hnot : ¬ (k ≤ l - (r.val + 1) ∧ k ≤ row.1.val ∧ row.1.val - k ≤ r.val + 1 ∧
            k ≤ col.1.val ∧ col.1.val - k ≤ r.val + 1 ∧
            r.val + 1 + k ≤ col.1.val + col.2.val ∧
            col.1.val + col.2.val - (r.val + 1) - k ≤ l - (r.val + 1)) ∨
            valuationExp l (r.val + 1) k row.1.val col.1.val col.2.val ≠ 0 := by
          by_cases hA : k ≤ l - (r.val + 1) ∧ k ≤ row.1.val ∧ row.1.val - k ≤ r.val + 1 ∧
              k ≤ col.1.val ∧ col.1.val - k ≤ r.val + 1 ∧
              r.val + 1 + k ≤ col.1.val + col.2.val ∧
              col.1.val + col.2.val - (r.val + 1) - k ≤ l - (r.val + 1)
          · right; intro hV0; exact hc ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1,
              hA.2.2.2.2.2.1, hA.2.2.2.2.2.2, hV0⟩
          · left; exact hA
        have hO := (ha.2 hnot).const_mul_left ((-1 : ℝ) ^ r.val * a r)
        exact hO.congr (fun q => by ring) (fun _ => rfl)
    -- Sum of limCoeff equals tasepLimitM l a row col!
    have hsum_lim :
        ∑ r : Fin l, ∑ k ∈ Finset.range (l - (r.val + 1) + 1), limCoeff r k =
          tasepLimitM l a row col := by
      -- First classify when limCoeff r k is nonzero using Lemma 6.1
      have hcond_iff : ∀ (r : Fin l) (k : ℕ),
          (k ≤ l - (r.val + 1) ∧ k ≤ row.1.val ∧ row.1.val - k ≤ r.val + 1 ∧
           k ≤ col.1.val ∧ col.1.val - k ≤ r.val + 1 ∧
           r.val + 1 + k ≤ col.1.val + col.2.val ∧
           col.1.val + col.2.val - (r.val + 1) - k ≤ l - (r.val + 1) ∧
           valuationExp l (r.val + 1) k row.1.val col.1.val col.2.val = 0) ↔
          (k = col.1.val ∧ col.1.val ≤ row.1.val ∧
           r.val + 1 ≤ localCap l col.1 col.2 ∧
           (r.val + 1 = row.1.val - col.1.val ∨ r.val + 1 = row.1.val - col.1.val + 1)) := by
        intro r k
        constructor
        · rintro ⟨h1, h2, h3, h4, h5, h6, h7, hV0⟩
          have hv := (lemma6_1_valuation l (r.val + 1) k row.1.val col.1.val col.2.val
            h2 h4 (Nat.lt_succ_iff.mp col.1.isLt) h3 h6).2.2.mp hV0
          rcases hv with ⟨hk, hru⟩
          subst hk
          refine ⟨rfl, h2, ?_, ?_⟩
          · unfold localCap; omega
          · omega
        · rintro ⟨rfl, hle, hcap, hrchoice⟩
          unfold localCap at hcap
          have h1 : col.1.val ≤ l - (r.val + 1) := by omega
          have h2 : col.1.val ≤ row.1.val := hle
          have h3 : row.1.val - col.1.val ≤ r.val + 1 := by omega
          have h4 : col.1.val ≤ col.1.val := le_rfl
          have h5 : col.1.val - col.1.val ≤ r.val + 1 := by omega
          have h6 : r.val + 1 + col.1.val ≤ col.1.val + col.2.val := by omega
          have h7 : col.1.val + col.2.val - (r.val + 1) - col.1.val ≤ l - (r.val + 1) := by
            have := col.2.isLt; omega
          have hV0 := (lemma6_1_valuation l (r.val + 1) col.1.val row.1.val col.1.val col.2.val
            h2 h4 (Nat.lt_succ_iff.mp col.1.isLt) h3 h6).2.2.mpr ⟨rfl, by omega⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, hV0⟩
      -- Collapse the inner k-sum to k = col.1.val
      have hinner_k : ∀ r : Fin l,
          ∑ k ∈ Finset.range (l - (r.val + 1) + 1), limCoeff r k =
            if col.1.val ≤ row.1.val ∧ r.val + 1 ≤ localCap l col.1 col.2 ∧
               (r.val + 1 = row.1.val - col.1.val ∨ r.val + 1 = row.1.val - col.1.val + 1)
            then (-1 : ℝ) ^ r.val * a r * (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1)
            else 0 := by
        intro r
        have hrew : ∀ k, limCoeff r k =
            if k = col.1.val ∧ col.1.val ≤ row.1.val ∧
               r.val + 1 ≤ localCap l col.1 col.2 ∧
               (r.val + 1 = row.1.val - col.1.val ∨ r.val + 1 = row.1.val - col.1.val + 1)
            then (-1 : ℝ) ^ r.val * a r * (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1)
            else 0 := fun k => by
          dsimp only [limCoeff]; exact if_congr (hcond_iff r k) rfl rfl
        simp_rw [hrew]
        by_cases hc : col.1.val ≤ row.1.val ∧ r.val + 1 ≤ localCap l col.1 col.2 ∧
            (r.val + 1 = row.1.val - col.1.val ∨ r.val + 1 = row.1.val - col.1.val + 1)
        · rw [ite_eq_left hc]
          have hmem : col.1.val ∈ Finset.range (l - (r.val + 1) + 1) := by
            rw [Finset.mem_range]; unfold localCap at hc; omega
          rw [Finset.sum_eq_single col.1.val]
          · rw [ite_eq_left ⟨rfl, hc⟩]
          · intro k _ hne; rw [ite_eq_right (fun h => hne h.1)]
          · intro h; exact False.elim (h hmem)
        · rw [ite_eq_right hc]
          apply Finset.sum_eq_zero; intro k _
          rw [ite_eq_right (fun h => hc h.2)]
      simp_rw [hinner_k]
      unfold tasepLimitM
      simp only [Matrix.of_apply, ite_eq_left hcons]
      by_cases heq : row = col
      · rw [ite_eq_left heq]
        subst heq
        simp only [le_refl, Nat.sub_self, zero_add, sub_self, zero_sub, zpow_neg_one, inv_neg,
          inv_one, true_and]
        by_cases hC : 1 ≤ localCap l row.1 row.2
        · rw [ite_eq_left hC, dite_eq_left (by omega : 0 < l)]
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin l)]
          · rw [ite_eq_left ⟨hC, Or.inr rfl⟩]; simp
          · intro r _ hne
            have hr0 : r.val ≠ 0 := fun h => hne (Fin.ext h)
            rw [ite_eq_right (by omega)]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [ite_eq_right hC]
          apply Finset.sum_eq_zero; intro r _
          rw [ite_eq_right (by omega)]
      · rw [ite_eq_right heq]
        by_cases hlt : col.1.val < row.1.val
        · rw [ite_eq_left hlt]
          set x := row.1.val - col.1.val
          set C := localCap l col.1 col.2
          have hCl : C ≤ l := by dsimp [C]; unfold localCap; omega
          have hx1 : 1 ≤ x := by dsimp [x]; omega
          have hxC : x ≤ C := by
            dsimp [x, C]; unfold localCap; have := row.1.isLt; omega
          have hxl : x ≤ l := by have := row.1.isLt; dsimp [x]; omega
          have hsign_exp : (row.2.val : ℤ) - (col.2.val : ℤ) - 1 = -((x + 1 : ℕ) : ℤ) := by
            dsimp [x]; omega
          have hsign_eval : ∀ n : ℕ, (-1 : ℝ) ^ n * (-1 : ℝ) ^ (-((x + 1 : ℕ) : ℤ)) =
              if n = x - 1 then 1 else if n = x then -1 else (-1 : ℝ) ^ n * (-1 : ℝ) ^ (-((x + 1 : ℕ) : ℤ)) := by
            intro n
            have hinv : (-1 : ℝ) ^ (-((x + 1 : ℕ) : ℤ)) = (-1 : ℝ) ^ (x + 1) := by
              rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
            by_cases h1 : n = x - 1
            · rw [ite_eq_left h1, hinv, h1, ← pow_add]
              have hev : x - 1 + (x + 1) = 2 * x := by omega
              rw [hev, pow_mul]; norm_num
            · rw [ite_eq_right h1]
              by_cases h2 : n = x
              · rw [ite_eq_left h2, hinv, h2, ← pow_add]
                have hodd : x + (x + 1) = 2 * x + 1 := by omega
                rw [hodd, pow_succ, pow_mul]; norm_num
              · rw [ite_eq_right h2]
          by_cases hxlt : x < C
          · rw [ite_eq_left hxlt, dite_eq_left (by omega : x - 1 < l), dite_eq_left (by omega : x < l)]
            let r1 : Fin l := ⟨x - 1, by omega⟩
            let r2 : Fin l := ⟨x, by omega⟩
            have hr1v : r1.val = x - 1 := rfl
            have hr2v : r2.val = x := rfl
            have hr12 : r1 ≠ r2 := by simp [r1, r2, Fin.ext_iff]; omega
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r2⟩)]
            have hrest :
                ∑ r ∈ (Finset.univ.erase r1).erase r2,
                  (if col.1.val ≤ row.1.val ∧ r.val + 1 ≤ C ∧ (r.val + 1 = x ∨ r.val + 1 = x + 1)
                   then (-1 : ℝ) ^ r.val * a r * (-1 : ℝ) ^ ((row.2.val : ℤ) - (col.2.val : ℤ) - 1)
                   else 0) = 0 := by
              apply Finset.sum_eq_zero; intro r hr
              have hne2 : r ≠ r2 := (Finset.mem_erase.mp hr).1
              have hne1 : r ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              have hv1 : r.val ≠ x - 1 := fun h => hne1 (Fin.ext h)
              have hv2 : r.val ≠ x := fun h => hne2 (Fin.ext h)
              rw [ite_eq_right (by omega)]
            rw [hrest, add_zero]
            have hc1 : col.1.val ≤ row.1.val ∧ r1.val + 1 ≤ C ∧ (r1.val + 1 = x ∨ r1.val + 1 = x + 1) :=
              ⟨le_of_lt hlt, by rw [hr1v]; omega, Or.inl (by rw [hr1v]; omega)⟩
            have hc2 : col.1.val ≤ row.1.val ∧ r2.val + 1 ≤ C ∧ (r2.val + 1 = x ∨ r2.val + 1 = x + 1) :=
              ⟨le_of_lt hlt, by rw [hr2v]; omega, Or.inr (by rw [hr2v])⟩
            rw [ite_eq_left hc1, ite_eq_left hc2, hsign_exp]
            have hs1 := hsign_eval r1.val
            rw [ite_eq_left hr1v] at hs1
            have hs2 := hsign_eval r2.val
            rw [ite_eq_right (by rw [hr2v]; omega), ite_eq_left hr2v] at hs2
            calc
              (-1 : ℝ) ^ r1.val * a r1 * (-1 : ℝ) ^ (-((x + 1 : ℕ) : ℤ)) +
                  (-1 : ℝ) ^ r2.val * a r2 * (-1 : ℝ) ^ (-((x + 1 : ℕ) : ℤ))
                  = ((-1 : ℝ) ^ r1.val * (-1 : ℝ) ^ (-((x + 1 : ℕ) : ℤ))) * a r1 +
                    ((-1 : ℝ) ^ r2.val * (-1 : ℝ) ^ (-((x + 1 : ℕ) : ℤ))) * a r2 := by ring
              _ = 1 * a r1 + (-1) * a r2 := by rw [hs1, hs2]
              _ = a r1 - a r2 := by ring
          · rw [ite_eq_right hxlt, dite_eq_left (by omega : x - 1 < l)]
            let r1 : Fin l := ⟨x - 1, by omega⟩
            have hr1v : r1.val = x - 1 := rfl
            rw [Finset.sum_eq_single r1]
            · have hc1 : col.1.val ≤ row.1.val ∧ r1.val + 1 ≤ C ∧ (r1.val + 1 = x ∨ r1.val + 1 = x + 1) :=
                ⟨le_of_lt hlt, by rw [hr1v]; omega, Or.inl (by rw [hr1v]; omega)⟩
              rw [ite_eq_left hc1, hsign_exp]
              have hs1 := hsign_eval r1.val
              rw [ite_eq_left hr1v] at hs1
              calc
                (-1 : ℝ) ^ r1.val * a r1 * (-1 : ℝ) ^ (-((x + 1 : ℕ) : ℤ))
                    = ((-1 : ℝ) ^ r1.val * (-1 : ℝ) ^ (-((x + 1 : ℕ) : ℤ))) * a r1 := by ring
                _ = a r1 := by rw [hs1, one_mul]
            · intro r _ hne
              have hv1 : r.val ≠ x - 1 := fun h => hne (Fin.ext h)
              rw [ite_eq_right (by omega)]
            · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [ite_eq_right hlt]
          have hgt : row.1.val < col.1.val := by
            by_contra hle
            have heq1 : row.1.val = col.1.val := by omega
            exact heq (Prod.ext (Fin.ext heq1) (Fin.ext (by omega)))
          apply Finset.sum_eq_zero; intro r _
          rw [ite_eq_right (by omega)]
    -- Combine hcomb_eq, hpair_O, hsum_lim via isBigO_sq_finset_sum
    have hO_tot :
        (fun q : ℝ =>
          (∑ r : Fin l, ∑ k ∈ Finset.range (l - (r.val + 1) + 1),
            ((-1 : ℝ) ^ r.val * a r * summandT l (r.val + 1) k row col q - limCoeff r k))) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
          (fun q : ℝ => q ^ 2) :=
      isBigO_sq_finset_sum Finset.univ _ (fun r _ =>
        isBigO_sq_finset_sum _ _ (fun k hk => hpair_O r k hk))
    refine hO_tot.congr' ?_ (Filter.EventuallyEq.refl _ _)
    refine hcomb_eq.mono (fun q hq => ?_)
    dsimp only
    rw [hq, ← hsum_lim]
    simp only [Finset.sum_sub_distrib]
  · -- Non-particle-conserving entry: both combM and tasepLimitM vanish identically for q > 0!
    have hzero : ∀ᶠ q : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        combM l q (fun r => q ^ ((r.val + 1) * l) * a r) row col - tasepLimitM l a row col = 0 := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
      intro q hq
      have ht0 : tasepLimitM l a row col = 0 := by simp [tasepLimitM, hcons]
      have hc0 : combM l q (fun r => q ^ ((r.val + 1) * l) * a r) row col = 0 := by
        unfold combM
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero; intro r _
        unfold fusedM simConj
        simp only [Matrix.neg_apply, Matrix.of_apply]
        rw [prop2_3_closed_form l (r.val + 1) hl (Nat.succ_pos r.val) r.isLt q hq, ite_eq_right hcons]
        ring
      rw [hc0, ht0, sub_self]
    exact (isBigO_sq_of_bound 0 1 zero_lt_one (fun _ _ _ => by simp)).congr'
      (hzero.mono (fun q h => h.symm)) (Filter.EventuallyEq.refl _ _)

/-! ### Theorem 4(b): Sharp monotone positivity simplex and refutation of Conjecture 2 -/

private theorem tasepLimitM_zero_col_sum (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) (col : TwoSite l) :
    ∑ row : TwoSite l, tasepLimitM l a row col = 0 := by
  let C := localCap l col.1 col.2
  have hCl : C ≤ l := by dsimp [C]; unfold localCap; omega
  have hsub :
      ∑ row : TwoSite l, tasepLimitM l a row col =
        ∑ x : Fin (C + 1),
          tasepLimitM l a
            (⟨col.1.val + x.val, by have := x.isLt; dsimp [C] at this; unfold localCap at this; omega⟩,
             ⟨col.2.val - x.val, by have := col.2.isLt; omega⟩) col := by
    symm
    have hfil :
        ∑ row : TwoSite l, tasepLimitM l a row col =
          ∑ row ∈ Finset.univ.filter (fun row : TwoSite l =>
            row.1.val + row.2.val = col.1.val + col.2.val ∧ col.1.val ≤ row.1.val),
            tasepLimitM l a row col := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro row _ hnot
      rw [Finset.mem_filter] at hnot
      unfold tasepLimitM; simp only [Matrix.of_apply]
      by_cases hcons : row.1.val + row.2.val = col.1.val + col.2.val
      · rw [ite_eq_left hcons]
        have hlt : row.1.val < col.1.val := by
          by_contra hge; exact hnot ⟨Finset.mem_univ row, hcons, by omega⟩
        have hne : row ≠ col := fun h => by subst h; omega
        rw [ite_eq_right hne, ite_eq_right (by omega)]
      · rw [ite_eq_right hcons]
    rw [hfil]
    refine Finset.sum_bij
      (fun (x : Fin (C + 1)) _ =>
        (⟨col.1.val + x.val, by have := x.isLt; dsimp [C] at this; unfold localCap at this; omega⟩,
         ⟨col.2.val - x.val, by have := col.2.isLt; omega⟩))
      ?_ ?_ ?_ ?_
    · intro x _
      have hxC : x.val ≤ C := Nat.lt_succ_iff.mp x.isLt
      dsimp [C] at hxC; unfold localCap at hxC
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro x1 _ x2 _ heq
      have h := congrArg (fun p : TwoSite l => p.1.val) heq; dsimp at h
      exact Fin.ext (by omega)
    · intro row hrow
      rcases (Finset.mem_filter.mp hrow).2 with ⟨hcons, hle⟩
      have hxC : row.1.val - col.1.val ≤ C := by
        dsimp [C]; unfold localCap; have := row.1.isLt; omega
      refine ⟨⟨row.1.val - col.1.val, by omega⟩, Finset.mem_univ _, ?_⟩
      ext <;> dsimp <;> omega
    · intro _ _; rfl
  rw [hsub]
  by_cases hC0 : C = 0
  · have hzero_eq :
        ∑ x : Fin (C + 1),
            tasepLimitM l a
              (⟨col.1.val + x.val, by have := x.isLt; dsimp [C] at this; unfold localCap at this; omega⟩,
               ⟨col.2.val - x.val, by have := col.2.isLt; omega⟩) col =
          tasepLimitM l a col col := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (C + 1))]
      · have hpt :
            ((⟨col.1.val + (⟨0, by omega⟩ : Fin (C + 1)).val, by have := col.1.isLt; simp; omega⟩,
              ⟨col.2.val - (⟨0, by omega⟩ : Fin (C + 1)).val, by have := col.2.isLt; simp; omega⟩) : TwoSite l) = col := by
          ext <;> simp
        exact congrArg (fun p => tasepLimitM l a p col) hpt
      · intro x _ hne; exfalso; apply hne; ext; dsimp; omega
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hzero_eq]
    unfold tasepLimitM; simp [hC0, C]
  · have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
    rw [Fin.sum_univ_succ]
    have hdiag :
        tasepLimitM l a
          (⟨col.1.val + (0 : Fin (C + 1)).val, by simp only [Fin.val_zero]; have := col.1.isLt; omega⟩,
           ⟨col.2.val - (0 : Fin (C + 1)).val, by have := col.2.isLt; omega⟩) col =
          -a ⟨0, by omega⟩ := by
      have hpt :
          ((⟨col.1.val + (0 : Fin (C + 1)).val, by simp only [Fin.val_zero]; have := col.1.isLt; omega⟩,
            ⟨col.2.val - (0 : Fin (C + 1)).val, by have := col.2.isLt; omega⟩) : TwoSite l) = col := by
        ext <;> simp
      rw [hpt]
      unfold tasepLimitM
      simp only [Matrix.of_apply, ↓reduceIte, hC1, C]
      rw [dite_eq_left (by omega : 0 < l)]
    rw [hdiag]
    have htele : ∀ n : ℕ, (hn1 : 1 ≤ n) → (hnl : n ≤ l) →
        ∑ y : Fin n,
          (if h : y.val + 1 < n then a ⟨y.val, by omega⟩ - a ⟨y.val + 1, by omega⟩
           else a ⟨y.val, by omega⟩) =
        a ⟨0, by omega⟩ := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ k ih =>
        intro _ hkl
        cases k with
        | zero =>
          rw [Fin.sum_univ_one]
          simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte]
        | succ m =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, Fin.val_castSucc, lt_irrefl, ↓reduceDIte]
          have hprev :
              ∑ y : Fin (m + 1),
                  (if h : y.val + 1 < m + 2 then a ⟨y.val, by omega⟩ - a ⟨y.val + 1, by omega⟩
                   else a ⟨y.val, by omega⟩) =
                (∑ y : Fin (m + 1),
                  (if h : y.val + 1 < m + 1 then a ⟨y.val, by omega⟩ - a ⟨y.val + 1, by omega⟩
                   else a ⟨y.val, by omega⟩)) -
                a ⟨m + 1, by omega⟩ := by
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            simp only [Fin.val_last, Fin.val_castSucc, lt_irrefl, ↓reduceDIte]
            rw [dite_eq_left (by omega : m + 1 < m + 2)]
            have heq :
                ∑ y : Fin m,
                    (if h : y.val + 1 < m + 2 then a ⟨y.val, by omega⟩ - a ⟨y.val + 1, by omega⟩
                     else a ⟨y.val, by omega⟩) =
                  ∑ y : Fin m,
                    (if h : y.val + 1 < m + 1 then a ⟨y.val, by omega⟩ - a ⟨y.val + 1, by omega⟩
                     else a ⟨y.val, by omega⟩) := by
              apply Finset.sum_congr rfl; intro y _
              rw [dite_eq_left (by omega), dite_eq_left (by omega)]
            rw [heq]; ring
          rw [hprev, ih (Nat.succ_pos m) (by omega)]
          ring
    have hsum_eq :
        ∑ y : Fin C,
            tasepLimitM l a
              (⟨col.1.val + y.succ.val, by have := y.succ.isLt; have := col.1.isLt; dsimp [C] at *; unfold localCap at *; omega⟩,
               ⟨col.2.val - y.succ.val, by have := col.2.isLt; omega⟩) col =
          ∑ y : Fin C,
            if h : y.val + 1 < C then a ⟨y.val, by omega⟩ - a ⟨y.val + 1, by omega⟩
            else a ⟨y.val, by omega⟩ := by
      apply Finset.sum_congr rfl; intro y _
      have hyC : y.val < C := y.isLt
      have hcol2 : y.val + 1 ≤ col.2.val := by dsimp [C] at hyC; unfold localCap at hyC; omega
      unfold tasepLimitM; simp only [Matrix.of_apply, Fin.val_succ]
      rw [ite_eq_left (by omega)]
      have hne : ((⟨col.1.val + (y.val + 1), by have := col.1.isLt; dsimp [C] at hyC; unfold localCap at hyC; omega⟩,
          ⟨col.2.val - (y.val + 1), by have := col.2.isLt; omega⟩) : TwoSite l) ≠ col := by
        intro h; have := congrArg (fun p : TwoSite l => p.1.val) h; dsimp at this; omega
      rw [ite_eq_right hne, ite_eq_left (by omega)]
      have hsub_eq : col.1.val + (y.val + 1) - col.1.val = y.val + 1 := by omega
      simp only [hsub_eq, Nat.add_sub_cancel]
      by_cases hltC : y.val + 1 < C
      · rw [ite_eq_left hltC, dite_eq_left hltC, dite_eq_left (by omega : y.val < l), dite_eq_left (by omega : y.val + 1 < l)]
      · rw [ite_eq_right hltC, dite_eq_right hltC, dite_eq_left (by omega : y.val < l)]
    rw [hsum_eq, htele C hC1 hCl, neg_add_cancel]

/-- Theorem 4(b): Sharp monotone positivity simplex characterization for `tasepLimitM l a`. -/
theorem theorem4b_tasep_monotone_simplex (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) :
    (IsMarkovGen (tasepLimitM l a) ↔
      (∀ i : Fin l, 0 ≤ a i) ∧ ∀ i j : Fin l, i ≤ j → a j ≤ a i) ∧
    (IsStrictLeftTASEP (tasepLimitM l a) ↔
      (∀ i : Fin l, 0 < a i) ∧ ∀ i j : Fin l, i < j → a j < a i) := by
  have heval_0l : ∀ (x : ℕ) (hx1 : 1 ≤ x) (hxl : x ≤ l),
      tasepLimitM l a (⟨x, by omega⟩, ⟨l - x, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) =
        if hx : x < l then a ⟨x - 1, by omega⟩ - a ⟨x, hx⟩ else a ⟨x - 1, by omega⟩ := by
    intro x hx1 hxl
    unfold tasepLimitM; simp only [Matrix.of_apply]
    rw [ite_eq_left (by omega)]
    have hne : ((⟨x, by omega⟩, ⟨l - x, by omega⟩) : TwoSite l) ≠ (⟨0, by omega⟩, ⟨l, by omega⟩) := by
      intro h; have := congrArg (fun p : TwoSite l => p.1.val) h; dsimp at this; omega
    rw [ite_eq_right hne, ite_eq_left (by omega)]
    have hcap : localCap l ⟨0, by omega⟩ ⟨l, by omega⟩ = l := by simp [localCap]
    simp only [Nat.sub_zero, hcap]
    by_cases hlt : x < l
    · rw [ite_eq_left hlt, dite_eq_left hlt, dite_eq_left (by omega : x - 1 < l), dite_eq_left hlt]
    · rw [ite_eq_right hlt, dite_eq_right hlt, dite_eq_left (by omega : x - 1 < l)]
  have hmarkov : IsMarkovGen (tasepLimitM l a) ↔
      (∀ i : Fin l, 0 ≤ a i) ∧ ∀ i j : Fin l, i ≤ j → a j ≤ a i := by
    constructor
    · intro hM
      have hadj : ∀ k : ℕ, (hk : k + 1 < l) → a ⟨k + 1, hk⟩ ≤ a ⟨k, by omega⟩ := by
        intro k hk
        have hne : ((⟨k + 1, by omega⟩, ⟨l - (k + 1), by omega⟩) : TwoSite l) ≠
            (⟨0, by omega⟩, ⟨l, by omega⟩) := by
          intro h; have := congrArg (fun p : TwoSite l => p.1.val) h; dsimp at this; omega
        have hge := hM.2.1 _ _ hne
        rw [heval_0l (k + 1) (Nat.succ_pos k) (le_of_lt hk), dite_eq_left hk] at hge
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        simp only [hsub] at hge
        linarith
      have hmono : ∀ i j : Fin l, i ≤ j → a j ≤ a i := by
        intro i j hij
        have hdiff : ∀ d : ℕ, ∀ (hi : i.val + d < l), a ⟨i.val + d, hi⟩ ≤ a i := by
          intro d; induction d with
          | zero => intro hi; simp
          | succ d ih =>
            intro hi
            exact le_trans (hadj (i.val + d) hi) (ih (by omega))
        have h := hdiff (j.val - i.val) (by have := j.isLt; omega)
        have hjeq : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin l) = j := by
          ext; dsimp; exact Nat.add_sub_cancel' hij
        rwa [hjeq] at h
      have hlast : 0 ≤ a ⟨l - 1, by omega⟩ := by
        have hne : ((⟨l, by omega⟩, ⟨l - l, by omega⟩) : TwoSite l) ≠
            (⟨0, by omega⟩, ⟨l, by omega⟩) := by
          intro h; have := congrArg (fun p : TwoSite l => p.1.val) h; dsimp at this; omega
        have hge := hM.2.1 _ _ hne
        rw [heval_0l l hl le_rfl, dite_eq_right (lt_irrefl l)] at hge
        exact hge
      exact ⟨fun i => le_trans hlast (hmono i ⟨l - 1, by omega⟩ (by show i.val ≤ l - 1; omega)), hmono⟩
    · rintro ⟨hnn, hmono⟩
      refine ⟨tasepLimitM_zero_col_sum l hl a, ?_, ?_⟩
      · intro row col hne
        unfold tasepLimitM; simp only [Matrix.of_apply]
        by_cases hcons : row.1.val + row.2.val = col.1.val + col.2.val
        · rw [ite_eq_left hcons, ite_eq_right hne]
          by_cases hlt : col.1.val < row.1.val
          · rw [ite_eq_left hlt]
            set x := row.1.val - col.1.val
            have hx1 : 1 ≤ x := by dsimp [x]; omega
            have hxl : x ≤ l := by have := row.1.isLt; dsimp [x]; omega
            by_cases hxC : x < localCap l col.1 col.2
            · have hxlt : x < l := by unfold localCap at hxC; omega
              rw [ite_eq_left hxC, dite_eq_left (by omega : x - 1 < l), dite_eq_left hxlt]
              have := hmono ⟨x - 1, by omega⟩ ⟨x, hxlt⟩ (by show x - 1 ≤ x; omega)
              linarith
            · rw [ite_eq_right hxC, dite_eq_left (by omega : x - 1 < l)]
              exact hnn _
          · rw [ite_eq_right hlt]
        · rw [ite_eq_right hcons]
      · intro col
        unfold tasepLimitM; simp only [Matrix.of_apply, ↓reduceIte]
        by_cases hC : 1 ≤ localCap l col.1 col.2
        · rw [ite_eq_left hC, dite_eq_left (by omega : 0 < l)]
          linarith [hnn ⟨0, by omega⟩]
        · rw [ite_eq_right hC]
  have hstrict : IsStrictLeftTASEP (tasepLimitM l a) ↔
      (∀ i : Fin l, 0 < a i) ∧ ∀ i j : Fin l, i < j → a j < a i := by
    constructor
    · rintro ⟨_, _, hleft, _⟩
      have hadj : ∀ k : ℕ, (hk : k + 1 < l) → a ⟨k + 1, hk⟩ < a ⟨k, by omega⟩ := by
        intro k hk
        have hpos := hleft (⟨k + 1, by omega⟩, ⟨l - (k + 1), by omega⟩)
          (⟨0, by omega⟩, ⟨l, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        rw [heval_0l (k + 1) (Nat.succ_pos k) (le_of_lt hk), dite_eq_left hk] at hpos
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        simp only [hsub] at hpos
        linarith
      have hmono : ∀ i j : Fin l, i < j → a j < a i := by
        intro i j hij
        have hdiff : ∀ d : ℕ, (hd : 1 ≤ d) → ∀ (hi : i.val + d < l), a ⟨i.val + d, hi⟩ < a i := by
          intro d; induction d with
          | zero => intro h; omega
          | succ d ih =>
            intro _ hi
            cases d with
            | zero => simpa using hadj i.val hi
            | succ d' => exact lt_trans (hadj (i.val + (d' + 1)) hi) (ih (Nat.succ_pos _) (by omega))
        have h := hdiff (j.val - i.val) (by show 1 ≤ j.val - i.val; omega) (by have := j.isLt; omega)
        have hjeq : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin l) = j := by
          ext; dsimp; exact Nat.add_sub_cancel' (le_of_lt hij)
        rwa [hjeq] at h
      have hlast : 0 < a ⟨l - 1, by omega⟩ := by
        have hpos := hleft (⟨l, by omega⟩, ⟨l - l, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)
        rw [heval_0l l hl le_rfl, dite_eq_right (lt_irrefl l)] at hpos
        exact hpos
      refine ⟨fun i => ?_, hmono⟩
      by_cases hi : i.val = l - 1
      · have heq : i = ⟨l - 1, by omega⟩ := Fin.ext hi
        rwa [heq]
      · exact lt_trans hlast (hmono i ⟨l - 1, by omega⟩ (by show i.val < l - 1; omega))
    · rintro ⟨hpos, hmono⟩
      have hM : IsMarkovGen (tasepLimitM l a) :=
        hmarkov.mpr ⟨fun i => le_of_lt (hpos i), fun i j hij =>
          (eq_or_lt_of_le hij).elim (fun h => by rw [h]) (fun h => le_of_lt (hmono i j h))⟩
      refine ⟨hM, ?_, ?_, ?_⟩
      · intro row col hlt
        unfold tasepLimitM; simp only [Matrix.of_apply]
        by_cases hcons : row.1.val + row.2.val = col.1.val + col.2.val
        · have hne : row ≠ col := fun h => by subst h; omega
          rw [ite_eq_left hcons, ite_eq_right hne, ite_eq_right (by omega)]
        · rw [ite_eq_right hcons]
      · intro row col hcons hlt
        unfold tasepLimitM; simp only [Matrix.of_apply]
        have hne : row ≠ col := fun h => by subst h; omega
        rw [ite_eq_left hcons, ite_eq_right hne, ite_eq_left hlt]
        set x := row.1.val - col.1.val
        have hx1 : 1 ≤ x := by dsimp [x]; omega
        have hxl : x ≤ l := by have := row.1.isLt; dsimp [x]; omega
        by_cases hxC : x < localCap l col.1 col.2
        · have hxlt : x < l := by unfold localCap at hxC; omega
          rw [ite_eq_left hxC, dite_eq_left (by omega : x - 1 < l), dite_eq_left hxlt]
          have := hmono ⟨x - 1, by omega⟩ ⟨x, hxlt⟩ (by show x - 1 < x; omega)
          linarith
        · rw [ite_eq_right hxC, dite_eq_left (by omega : x - 1 < l)]
          exact hpos _
      · intro col hC
        unfold tasepLimitM; simp only [Matrix.of_apply, ↓reduceIte, hC, dite_eq_left (by omega : 0 < l)]
        linarith [hpos ⟨0, by omega⟩]
  exact ⟨hmarkov, hstrict⟩

/-- Theorem 4(b) (Refutation of Matsui Conjecture 2 independent controllability for every `l ≥ 3`,
even after fixing normalization `a_1 = 1` with all remaining parameters in `(0, 1)`). -/
theorem theorem4b_disproof_conj2_controllability (l : ℕ) (hl : 3 ≤ l) :
    ∃ a : Fin l → ℝ, a ⟨0, by omega⟩ = 1 ∧ (∀ i : Fin l, 0 < i.val → 0 < a i ∧ a i < 1) ∧
      ¬ IsMarkovGen (tasepLimitM l a) := by
  let a : Fin l → ℝ := fun i =>
    if i.val = 0 then 1 else if i.val = 1 then (1 : ℝ) / 3 else (1 : ℝ) / 2
  refine ⟨a, by simp [a], ?_, ?_⟩
  · intro i hi
    dsimp only [a]
    rw [ite_eq_right (by omega)]
    split_ifs <;> norm_num
  · intro hM
    have hmono := ((theorem4b_tasep_monotone_simplex l (by omega) a).1.mp hM).2
    have hle := hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (by show (1 : ℕ) ≤ 2; omega)
    simp only [a] at hle
    norm_num at hle

/-- Theorem 4(b) (Unnormalized refutation of Conjecture 2 controllability for every `l ≥ 2`). -/
theorem theorem4b_disproof_conj2_unnormalized (l : ℕ) (hl : 2 ≤ l) :
    ∃ a : Fin l → ℝ, (∀ i : Fin l, 0 < a i ∧ a i < 1) ∧ ¬ IsMarkovGen (tasepLimitM l a) := by
  let a : Fin l → ℝ := fun i => if i.val = 0 then (1 : ℝ) / 3 else (1 : ℝ) / 2
  refine ⟨a, ?_, ?_⟩
  · intro i; dsimp only [a]; split_ifs <;> norm_num
  · intro hM
    have hmono := ((theorem4b_tasep_monotone_simplex l (by omega) a).1.mp hM).2
    have hle := hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (by show (0 : ℕ) ≤ 1; omega)
    simp only [a] at hle
    norm_num at hle

/-! ### Theorem 4(c): Facet convergence, batch-hopping extreme rays, and conical decomposition -/

/-- Theorem 4(c) (Facet convergence, Eq. 1.21): `q^{-(i+1)l} L_top(c; q) = a_i - 1_{i+1<l} a_{i+1} + O(q²)`. -/
theorem theorem4c_facet_convergence (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) (i : Fin l) :
    (fun q : ℝ =>
      q ^ (-(((i.val + 1) * l : ℕ) : ℤ)) *
        L_top l i (fun r => q ^ ((r.val + 1) * l) * a r) q -
      (a i - if h : i.val + 1 < l then a ⟨i.val + 1, h⟩ else 0)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun q : ℝ => q ^ 2) := by
  have _ := hl
  set s := l - 1 - i.val
  let term : ℕ → ℝ → ℝ := fun k q =>
    if h : i.val + k < l then
      (-1 : ℝ) ^ k * a ⟨i.val + k, h⟩ * q ^ (k * (k - 1)) *
        (q ^ ((k * (s - k) : ℕ) : ℤ) * qBinom q s k)
    else 0
  have heq : ∀ᶠ q : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      q ^ (-(((i.val + 1) * l : ℕ) : ℤ)) *
        L_top l i (fun r => q ^ ((r.val + 1) * l) * a r) q =
      ∑ k ∈ Finset.range (s + 1), term k q := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
    intro q hq
    have hqne : q ≠ 0 := ne_of_gt hq
    unfold L_top L_si
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hik : i.val + k < l := by dsimp [s] at hks; omega
    dsimp only [term]
    rw [dite_eq_left hik, dite_eq_left hik]
    have hpow :
        q ^ (-(((i.val + 1) * l : ℕ) : ℤ)) *
            q ^ (-(((l - s + 1) * k : ℕ) : ℤ)) *
            q ^ ((i.val + k + 1) * l) =
          q ^ (k * (k - 1)) * q ^ ((k * (s - k) : ℕ) : ℤ) := by
      rw [← zpow_natCast q ((i.val + k + 1) * l), ← zpow_natCast q (k * (k - 1)),
        ← zpow_add₀ hqne, ← zpow_add₀ hqne, ← zpow_add₀ hqne]
      congr 1
      have hsl : s ≤ l := by dsimp [s]; omega
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        push_cast
        zify [hsl, hks]
        have hs_z : (s : ℤ) = (l : ℤ) - 1 - i.val := by dsimp [s]; omega
        rw [hs_z]; ring
    calc
      q ^ (-(((i.val + 1) * l : ℕ) : ℤ)) *
          ((-1 : ℝ) ^ k * q ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * qBinom q s k *
            (q ^ ((i.val + k + 1) * l) * a ⟨i.val + k, hik⟩))
          = (-1 : ℝ) ^ k * a ⟨i.val + k, hik⟩ *
              (q ^ (-(((i.val + 1) * l : ℕ) : ℤ)) * q ^ (-(((l - s + 1) * k : ℕ) : ℤ)) *
                q ^ ((i.val + k + 1) * l)) * qBinom q s k := by ring
      _ = (-1 : ℝ) ^ k * a ⟨i.val + k, hik⟩ *
            (q ^ (k * (k - 1)) * q ^ ((k * (s - k) : ℕ) : ℤ)) * qBinom q s k := by rw [hpow]
      _ = _ := by ring
  let limT : ℕ → ℝ := fun k =>
    if k = 0 then a i
    else if k = 1 then -(if h : i.val + 1 < l then a ⟨i.val + 1, h⟩ else 0)
    else 0
  have hlim_sum : ∑ k ∈ Finset.range (s + 1), limT k =
      a i - if h : i.val + 1 < l then a ⟨i.val + 1, h⟩ else 0 := by
    by_cases hs0 : s = 0
    · have hnot : ¬ (i.val + 1 < l) := by dsimp [s] at hs0; omega
      rw [hs0, Finset.sum_range_one, dite_eq_right hnot]; simp [limT]
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hlt : i.val + 1 < l := by dsimp [s] at hs1; omega
      rw [dite_eq_left hlt]
      have h0 : 0 ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.succ_pos s)
      have h1 : 1 ∈ (Finset.range (s + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have hrest : ∑ k ∈ ((Finset.range (s + 1)).erase 0).erase 1, limT k = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hne1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
        have hne0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [limT, hne0, hne1]
      rw [hrest, add_zero]
      simp [limT, hlt, sub_eq_add_neg]
  have hterm_O : ∀ k ∈ Finset.range (s + 1),
      (fun q : ℝ => term k q - limT k) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun q : ℝ => q ^ 2) := by
    intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hik : i.val + k < l := by dsimp [s] at hks; omega
    have hqb := isOnePlusO2_qBinom s k hks
    cases k with
    | zero =>
      have hO := isBigO_sq_sub_const (a i) hqb
      refine hO.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun q _ => ?_))
        (Filter.EventuallyEq.refl _ _)
      dsimp only [term, limT]
      rw [dite_eq_left hik, ite_eq_left rfl]
      have hi_eq : (⟨i.val + 0, hik⟩ : Fin l) = i := by ext; simp
      rw [hi_eq]; simp
    | succ k' =>
      cases k' with
      | zero =>
        have hO := isBigO_sq_sub_const (-a ⟨i.val + 1, hik⟩) hqb
        refine hO.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun q _ => ?_))
          (Filter.EventuallyEq.refl _ _)
        dsimp only [term, limT]
        rw [dite_eq_left hik, ite_eq_right (by norm_num), ite_eq_left rfl, dite_eq_left hik]
        simp
      | succ k'' =>
        have hV2 : 2 ≤ (k'' + 2) * (k'' + 2 - 1) := by
          rw [show k'' + 2 - 1 = k'' + 1 by omega]; nlinarith
        have hO := isBigO_sq_of_pos_exp ((-1 : ℝ) ^ (k'' + 2) * a ⟨i.val + (k'' + 2), hik⟩) hV2 hqb
        refine hO.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun q _ => ?_))
          (Filter.EventuallyEq.refl _ _)
        dsimp only [term, limT]
        rw [dite_eq_left hik, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  have hO_tot := isBigO_sq_finset_sum (Finset.range (s + 1)) (fun k q => term k q - limT k) hterm_O
  refine hO_tot.congr' (heq.mono (fun q hq => ?_)) (Filter.EventuallyEq.refl _ _)
  dsimp only
  rw [hq, ← hlim_sum, Finset.sum_sub_distrib]

/-- Theorem 4(c) (Batch-hopping extreme rays and unique conical mixture):
1. `q^{(m+1)l} combM l q (extremeRay l q m)` converges at rate `O(q²)` to `batchTASEPM l m`.
2. `tasepLimitM l a` decomposes uniquely as `∑ m, μ_m • batchTASEPM l m` with `μ_m = a_m - a_{m+1}`. -/
theorem theorem4c_batch_rays_and_decomp (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) (m : Fin l)
    (row col : TwoSite l) :
    ((fun q : ℝ => q ^ ((m.val + 1) * l) * combM l q (extremeRay l q m) row col -
        batchTASEPM l m row col) =O[nhdsWithin 0 (Set.Ioi 0)] (fun q : ℝ => q ^ 2)) ∧
    (tasepLimitM l a =
      ∑ k : Fin l, (a k - if h : k.val + 1 < l then a ⟨k.val + 1, h⟩ else 0) • batchTASEPM l k) := by
  constructor
  · -- Compare q^{(m+1)l} extremeRay l q m with q^{(r+1)l} * 1_{r ≤ m} using IsOnePlusO2
    let stepA : Fin l → ℝ := fun i => if i.val ≤ m.val then 1 else 0
    have hstep := theorem4a_tasep_convergence l hl stepA row col
    -- Bound the difference combM l q (q^{(m+1)l} • extremeRay - q^{(r+1)l} stepA) =O q^2
    have hdiff_O :
        (fun q : ℝ =>
          q ^ ((m.val + 1) * l) * combM l q (extremeRay l q m) row col -
            combM l q (fun r => q ^ ((r.val + 1) * l) * stepA r) row col) =O[nhdsWithin 0 (Set.Ioi 0)]
          (fun q : ℝ => q ^ 2) := by
      -- For each r : Fin l, q^{(m+1)l} * extremeRay m r - q^{(r+1)l} * stepA r = q^{(r+1)l} * (f_r(q) - 1)
      have hterm_r : ∀ r : Fin l,
          (fun q : ℝ =>
            (q ^ ((m.val + 1) * l) * extremeRay l q m r - q ^ ((r.val + 1) * l) * stepA r) *
              (qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val * fusedM l (r.val + 1) q row col)) =O[nhdsWithin 0 (Set.Ioi 0)]
            (fun q : ℝ => q ^ 2) := by
        intro r
        by_cases hrm : r.val ≤ m.val
        · -- f_r(q) = q^{(m - r) * (l - 1 - m)} * qBinom q (l - 1 - r) (m - r) = 1 + O(q²)
          have hsub_le : m.val - r.val ≤ l - 1 - r.val := by omega
          have hfr := isOnePlusO2_qBinom (l - 1 - r.val) (m.val - r.val) hsub_le
          -- And q^{(r+1)l} * qBinom q l (r+1) * (-1)^r * fusedM l (r+1) q row col = O(1)!
          have hunit := theorem4a_tasep_convergence l hl (Pi.single r (1 : ℝ)) row col
          have hcomb_single : ∀ q : ℝ,
              combM l q (fun j => q ^ ((j.val + 1) * l) * (Pi.single r (1 : ℝ) : Fin l → ℝ) j) row col =
                q ^ ((r.val + 1) * l) * qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val *
                  fusedM l (r.val + 1) q row col := by
            intro q
            unfold combM; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single r]
            · simp only [Pi.single_eq_same, mul_one]; ring
            · intro j _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          -- Bound |q^{(r+1)l} * ...| ≤ C on (0, δ)
          have hM_bdd : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
              |q ^ ((r.val + 1) * l) * qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val *
                fusedM l (r.val + 1) q row col| ≤ C := by
            rw [Asymptotics.isBigO_iff] at hunit
            obtain ⟨C0, hEv⟩ := hunit
            obtain ⟨δ0, hδ0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
            let L := tasepLimitM l (Pi.single r (1 : ℝ)) row col
            let δ := min δ0 1
            refine ⟨|L| + max C0 0, δ, by positivity, lt_min hδ0 zero_lt_one, ?_⟩
            intro q hq0 hqδ
            have hb :
                ‖combM l q (fun j => q ^ ((j.val + 1) * l) * (Pi.single r (1 : ℝ) : Fin l → ℝ) j) row col - L‖ ≤
                  C0 * ‖q ^ 2‖ :=
              hsub ⟨hq0, lt_of_lt_of_le hqδ (min_le_left _ _)⟩
            rw [hcomb_single q] at hb
            simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg q)] at hb
            have hq1 : q < 1 := lt_of_lt_of_le hqδ (min_le_right _ _)
            have hq2 : q ^ 2 ≤ 1 := by nlinarith
            have htri := abs_sub_abs_le_abs_sub
              (q ^ ((r.val + 1) * l) * qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val *
                fusedM l (r.val + 1) q row col) L
            have hle : C0 * q ^ 2 ≤ max C0 0 := by nlinarith [le_max_left C0 0, le_max_right C0 0]
            linarith
          obtain ⟨CM, δM, hCM, hδM, hbM⟩ := hM_bdd
          obtain ⟨Cf, δf, hCf, hδf, hbf⟩ := isOnePlusO2_iff_bound.mp hfr
          let δ := min δM δf
          refine isBigO_sq_of_bound (Cf * CM) δ (lt_min hδM hδf) ?_
          intro q hq0 hqδ
          have hqne : q ≠ 0 := ne_of_gt hq0
          have hrel :
              q ^ ((m.val + 1) * l) * extremeRay l q m r - q ^ ((r.val + 1) * l) * stepA r =
                q ^ ((r.val + 1) * l) *
                  (q ^ (((m.val - r.val) * (l - 1 - r.val - (m.val - r.val)) : ℕ) : ℤ) *
                    qBinom q (l - 1 - r.val) (m.val - r.val) - 1) := by
            unfold extremeRay; dsimp only [stepA]; rw [ite_eq_left hrm, ite_eq_left hrm, mul_one]
            have hpow :
                q ^ ((m.val + 1) * l) * q ^ (-(((m.val + 1) * (m.val - r.val) : ℕ) : ℤ)) =
                  q ^ ((r.val + 1) * l) *
                    q ^ (((m.val - r.val) * (l - 1 - r.val - (m.val - r.val)) : ℕ) : ℤ) := by
              rw [← zpow_natCast q ((m.val + 1) * l), ← zpow_natCast q ((r.val + 1) * l),
                ← zpow_add₀ hqne, ← zpow_add₀ hqne]
              congr 1
              have hle1 : m.val ≤ l - 1 := by omega
              have hsub_eq : l - 1 - r.val - (m.val - r.val) = l - 1 - m.val := by omega
              rw [hsub_eq]
              push_cast; zify [hrm, hle1, hl]; ring
            calc
              q ^ ((m.val + 1) * l) *
                  (q ^ (-(((m.val + 1) * (m.val - r.val) : ℕ) : ℤ)) *
                    qBinom q (l - 1 - r.val) (m.val - r.val)) - q ^ ((r.val + 1) * l)
                  = (q ^ ((m.val + 1) * l) * q ^ (-(((m.val + 1) * (m.val - r.val) : ℕ) : ℤ))) *
                      qBinom q (l - 1 - r.val) (m.val - r.val) - q ^ ((r.val + 1) * l) := by ring
              _ = (q ^ ((r.val + 1) * l) *
                    q ^ (((m.val - r.val) * (l - 1 - r.val - (m.val - r.val)) : ℕ) : ℤ)) *
                    qBinom q (l - 1 - r.val) (m.val - r.val) - q ^ ((r.val + 1) * l) := by rw [hpow]
              _ = _ := by ring
          rw [hrel]
          have hrearr :
              q ^ ((r.val + 1) * l) *
                  (q ^ (((m.val - r.val) * (l - 1 - r.val - (m.val - r.val)) : ℕ) : ℤ) *
                    qBinom q (l - 1 - r.val) (m.val - r.val) - 1) *
                  (qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val * fusedM l (r.val + 1) q row col) =
                (q ^ (((m.val - r.val) * (l - 1 - r.val - (m.val - r.val)) : ℕ) : ℤ) *
                    qBinom q (l - 1 - r.val) (m.val - r.val) - 1) *
                  (q ^ ((r.val + 1) * l) * qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val *
                    fusedM l (r.val + 1) q row col) := by ring
          rw [hrearr, abs_mul]
          calc
            |q ^ (((m.val - r.val) * (l - 1 - r.val - (m.val - r.val)) : ℕ) : ℤ) *
                  qBinom q (l - 1 - r.val) (m.val - r.val) - 1| *
                |q ^ ((r.val + 1) * l) * qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val *
                  fusedM l (r.val + 1) q row col|
                ≤ (Cf * q ^ 2) * CM :=
                  mul_le_mul (hbf q hq0 (lt_of_lt_of_le hqδ (min_le_right _ _)))
                    (hbM q hq0 (lt_of_lt_of_le hqδ (min_le_left _ _)))
                    (abs_nonneg _) (mul_nonneg hCf (sq_nonneg q))
            _ = Cf * CM * q ^ 2 := by ring
        · -- r > m: both extremeRay m r and stepA r vanish!
          exact (isBigO_sq_of_bound (f := fun _ => 0) 0 1 zero_lt_one (fun _ _ _ => by simp)).congr
            (fun q => by unfold extremeRay; dsimp only [stepA]; rw [ite_eq_right hrm, ite_eq_right hrm]; ring)
            (fun _ => rfl)
      have hO_sum := isBigO_sq_finset_sum Finset.univ _ (fun r _ => hterm_r r)
      refine hO_sum.congr (fun q => ?_) (fun _ => rfl)
      unfold combM
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    exact (hdiff_O.add hstep).congr (fun q => by unfold batchTASEPM; ring) (fun _ => rfl)
  · -- Conical batch-channel decomposition of tasepLimitM l a
    have hlin : ∀ (f g : Fin l → ℝ), tasepLimitM l (f + g) = tasepLimitM l f + tasepLimitM l g := by
      intro f g; ext row col; unfold tasepLimitM
      simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
      split_ifs <;> ring
    have hsmul : ∀ (c : ℝ) (f : Fin l → ℝ), tasepLimitM l (c • f) = c • tasepLimitM l f := by
      intro c f; ext row col; unfold tasepLimitM
      simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hsum : ∀ (S : Finset (Fin l)) (F : Fin l → Fin l → ℝ),
        tasepLimitM l (∑ k ∈ S, F k) = ∑ k ∈ S, tasepLimitM l (F k) := by
      intro S F; classical
      induction S using Finset.induction with
      | empty =>
        ext row col; unfold tasepLimitM; simp only [Matrix.of_apply, Finset.sum_empty,
          Matrix.zero_apply]; split_ifs <;> simp
      | insert k S hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, hlin, ih]
    have ha_exp : a = ∑ k : Fin l,
        (a k - if h : k.val + 1 < l then a ⟨k.val + 1, h⟩ else 0) •
          (fun i : Fin l => if i.val ≤ k.val then (1 : ℝ) else 0) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      -- Telescoping sum over k ≥ i.val
      have hfil :
          ∑ k : Fin l, (if i.val ≤ k.val then a k - if h : k.val + 1 < l then a ⟨k.val + 1, h⟩ else 0 else 0) =
            ∑ d : Fin (l - i.val),
              (a ⟨i.val + d.val, by have := d.isLt; omega⟩ -
                if h : i.val + d.val + 1 < l then a ⟨i.val + d.val + 1, h⟩ else 0) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij
          (fun k hk =>
            (⟨k.val - i.val, by have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩ : Fin (l - i.val)))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k1 hk1 k2 hk2 h
          have h1 := (Finset.mem_filter.mp hk1).2; have h2 := (Finset.mem_filter.mp hk2).2
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega)
        · intro d _
          have hd := d.isLt
          refine ⟨⟨i.val + d.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          ext; dsimp; omega
        · intro k hk
          have hik : i.val ≤ k.val := (Finset.mem_filter.mp hk).2
          have hkeq : (⟨i.val + (k.val - i.val), by have := k.isLt; omega⟩ : Fin l) = k := by
            ext; dsimp; exact Nat.add_sub_cancel' hik
          have h1eq : i.val + (k.val - i.val) + 1 = k.val + 1 := by omega
          simp only [hkeq, h1eq]
      rw [hfil]
      have htele : ∀ n : ℕ, ∀ (j : ℕ) (hjn : j + n = l) (hn : 1 ≤ n),
          ∑ d : Fin n,
            (a ⟨j + d.val, by have := d.isLt; omega⟩ -
              if h : j + d.val + 1 < l then a ⟨j + d.val + 1, h⟩ else 0) =
          a ⟨j, by omega⟩ := by
        intro n; induction n with
        | zero => intro _ _ h; omega
        | succ m ih =>
          intro j hjn _
          cases m with
          | zero =>
            rw [Fin.sum_univ_one]
            simp only [Fin.val_zero, add_zero]
            rw [dite_eq_right (by omega), sub_zero]
          | succ m' =>
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, add_zero, Fin.val_succ]
            rw [dite_eq_left (by omega)]
            have hshift :
                ∑ d : Fin (m' + 1),
                    (a ⟨j + (d.val + 1), by have := d.isLt; omega⟩ -
                      if h : j + (d.val + 1) + 1 < l then a ⟨j + (d.val + 1) + 1, h⟩ else 0) =
                  ∑ d : Fin (m' + 1),
                    (a ⟨(j + 1) + d.val, by have := d.isLt; omega⟩ -
                      if h : (j + 1) + d.val + 1 < l then a ⟨(j + 1) + d.val + 1, h⟩ else 0) := by
              apply Finset.sum_congr rfl; intro d _
              have h1 : j + (d.val + 1) = (j + 1) + d.val := by omega
              simp only [h1]
            rw [hshift, ih (j + 1) (by omega) (Nat.succ_pos m')]
            ring
      exact (htele (l - i.val) i.val (Nat.add_sub_cancel' (le_of_lt i.isLt)) (by omega)).symm
    conv_lhs => rw [ha_exp]
    rw [hsum]
    apply Finset.sum_congr rfl; intro k _
    rw [hsmul]; rfl

/-! ### Corollary 6.2: Mirror `q → +∞` rightward-hopping TASEP limit -/

/-- Corollary 6.2: Exact `q → +∞` convergence to the mirror rightward-hopping TASEP via
Corollary 2.4 (`q ↔ q⁻¹` site-swap) and Theorem 4(a). -/
theorem cor6_2_mirror_tasep (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) (row col : TwoSite l) :
    Filter.Tendsto
      (fun q : ℝ => combM l q (fun r => q ^ (-(((r.val + 1) * l : ℕ) : ℤ)) * a r) row col)
      Filter.atTop (nhds (tasepLimitM l a (row.2, row.1) (col.2, col.1))) := by
  have hO := theorem4a_tasep_convergence l hl a (row.2, row.1) (col.2, col.1)
  have hsq0 : Filter.Tendsto (fun u : ℝ => u ^ 2) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun u : ℝ => u ^ 2) := continuous_pow 2
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hdiff0 : Filter.Tendsto
      (fun u : ℝ => combM l u (fun r => u ^ ((r.val + 1) * l) * a r) (row.2, row.1) (col.2, col.1) -
        tasepLimitM l a (row.2, row.1) (col.2, col.1))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
    hO.trans_tendsto hsq0
  have hlim0 : Filter.Tendsto
      (fun u : ℝ => combM l u (fun r => u ^ ((r.val + 1) * l) * a r) (row.2, row.1) (col.2, col.1))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (tasepLimitM l a (row.2, row.1) (col.2, col.1))) := by
    have hadd := hdiff0.add tendsto_const_nhds (b := tasepLimitM l a (row.2, row.1) (col.2, col.1))
    simpa using hadd
  have hcomp := hlim0.comp tendsto_inv_atTop_nhdsGT_zero
  refine hcomp.congr' ?_
  refine Filter.eventually_of_mem (Filter.Ioi_mem_atTop (0 : ℝ)) ?_
  intro q hq
  dsimp only [Function.comp_apply]
  have hinv_inv : (q⁻¹)⁻¹ = q := inv_inv q
  have hqinv : (fun r : Fin l => (q⁻¹) ^ ((r.val + 1) * l) * a r) =
      (fun r : Fin l => q ^ (-(((r.val + 1) * l : ℕ) : ℤ)) * a r) := by
    ext r; rw [zpow_neg, zpow_natCast, inv_pow]
  have hswap2 := congrFun (congrFun (cor2_4_q_inv_swap l hl q⁻¹ (inv_pos.mpr hq)
    (fun r => (q⁻¹) ^ ((r.val + 1) * l) * a r)) row) col
  rw [hinv_inv, swapMatrix_conj_apply] at hswap2
  conv_lhs at hswap2 => rw [hqinv]
  exact hswap2.symm

end MatsuiMultistateASEP
