module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

@[expose] public section

/-!
# Water-filling splitting signature and Hall capacity inequalities

This module formalizes the leftmost-maximum water-filling algorithm producing an
ordered irreducible splitting signature `D` from an ordered irreducible signature `I`
of `Q_{m+1}` (`m ≥ 3`), together with:
- `leftmost_water_fill` and `irreducible_prefixes`,
- `vacancy_gap` (`h > r_i` for `m ≥ 3`, `h ≥ r_i + 5` for `m ≥ 5`),
- `vacancy_gap_ge_three` (`h ≥ r_i + 3` for all `m ≥ 4`, covering `Q_5` uniformly!),
- `top_hall_inequality` and `active_lower_capacity` (`m ≥ 4`),
- `superRich_of_max` and `superRich_of_near_max` (`m ≥ 4`) for Half 2 descent.
-/

namespace AlFranSimpsonTuffley

open Finset

abbrev prefixSum (x : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, x i

@[simp] theorem prefix_zero (x : ℕ → ℕ) : prefixSum x 0 = 0 := by simp [prefixSum]

def OrderedOn (m : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ j → j < m → x i ≤ x j

def WaterStep (m : ℕ) (x y : ℕ → ℕ) : Prop :=
  ∃ i < m, 0 < x i ∧ (∀ j < m, x j ≤ x i) ∧
    (∀ j < i, x j < x i) ∧ y = Function.update x i (x i - 1)

def Water (m : ℕ) := Relation.ReflTransGen (WaterStep m)

def Basin (m : ℕ) (a x : ℕ → ℕ) : Prop :=
  OrderedOn m x ∧ (∀ i < m, x i ≤ a i) ∧
    ∀ i < m, x i < a i → ∀ j < m, x j ≤ x i + 1

private theorem leftmost {m : ℕ} {x : ℕ → ℕ} (hm : 0 < m) :
    ∃ i < m, (∀ j < m, x j ≤ x i) ∧ (∀ j < i, x j < x i) := by
  let values := (range m).image x
  have hn : values.Nonempty := ⟨x 0, mem_image.mpr ⟨0, mem_range.mpr hm, rfl⟩⟩
  let t := values.max' hn
  obtain ⟨j, hj, hjt⟩ := mem_image.mp (max'_mem values hn)
  let indices := (range m).filter (fun j => x j = t)
  have he : indices.Nonempty := ⟨j, mem_filter.mpr ⟨hj, hjt⟩⟩
  let i := indices.min' he
  obtain ⟨hi, hix⟩ := mem_filter.mp (min'_mem indices he)
  have hmax : ∀ j < m, x j ≤ t := fun j hj =>
    le_max' values (x j) (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)
  refine ⟨i, mem_range.mp hi, fun j hj => hix ▸ hmax j hj, ?_⟩
  intro u hui
  have hle := hmax u (lt_trans hui (mem_range.mp hi))
  have hne : x u ≠ t := fun h =>
    (not_le_of_gt hui) (min'_le indices u (mem_filter.mpr
      ⟨mem_range.mpr (lt_trans hui (mem_range.mp hi)), h⟩))
  exact hix ▸ lt_of_le_of_ne hle hne

private theorem step_exists {m : ℕ} {x : ℕ → ℕ} (hm : 0 < m)
    (hx : 0 < prefixSum x m) : ∃ y, WaterStep m x y := by
  obtain ⟨i, hi, hmax, hbefore⟩ := leftmost (x := x) hm
  have hpos : 0 < x i := by
    by_contra! hz
    have hz' : prefixSum x m = 0 := Finset.sum_eq_zero fun j hj => by
      have := hmax j (mem_range.mp hj)
      omega
    omega
  exact ⟨_, i, hi, hpos, hmax, hbefore, rfl⟩

private theorem step_total {m : ℕ} {x y : ℕ → ℕ} (h : WaterStep m x y) :
    prefixSum y m + 1 = prefixSum x m := by
  obtain ⟨i, hi, hp, _, _, rfl⟩ := h
  change (∑ j ∈ range m, Function.update x i (x i - 1) j) + 1 =
    ∑ j ∈ range m, x j
  rw [sum_update_of_mem (mem_range.mpr hi), sum_eq_add_sum_sdiff_singleton_of_mem
    (mem_range.mpr hi) x]
  omega

private theorem step_basin {m : ℕ} {a x y : ℕ → ℕ} (hx : Basin m a x)
    (hs : WaterStep m x y) : Basin m a y := by
  obtain ⟨p, hp, _, hmax, hleft, rfl⟩ := hs
  obtain ⟨hmono, hle, hcap⟩ := hx
  have hdec : ∀ i, Function.update x p (x p - 1) i ≤ x i := by
    intro i
    by_cases h : i = p
    · subst i; simp
    · simp [Function.update_of_ne h]
  refine ⟨?_, fun j hj => (hdec j).trans (hle j hj), ?_⟩
  · intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    by_cases hjp : j = p
    · subst j
      simpa [Function.update_of_ne (ne_of_lt hij)] using Nat.le_pred_of_lt (hleft i hij)
    · rw [Function.update_of_ne hjp]
      exact (hdec i).trans (hmono i j hij.le hj)
  · intro i hi hia j hj
    by_cases hip : i = p
    · subst i
      rw [Function.update_self]
      have := (hdec j).trans (hmax j hj)
      omega
    · rw [Function.update_of_ne hip] at hia ⊢
      exact (hdec j).trans (hcap i hi hia j hj)

theorem leftmost_water_fill {m : ℕ} {a : ℕ → ℕ} {target : ℕ} (hm : 0 < m)
    (ha : OrderedOn m a) (htarget : target ≤ prefixSum a m) :
    ∃ d, Water m a d ∧ prefixSum d m = target ∧ Basin m a d := by
  have finish : ∀ x, Basin m a x → ∀ fuel, prefixSum x m = target + fuel →
      ∃ d, Water m x d ∧ prefixSum d m = target ∧ Basin m a d := by
    intro x hbasin fuel
    induction fuel generalizing x with
    | zero =>
      intro hsum
      exact ⟨x, Relation.ReflTransGen.refl, by simpa using hsum, hbasin⟩
    | succ fuel ih =>
      intro hsum
      obtain ⟨y, hs⟩ := step_exists hm (x := x) (by omega)
      have hd := step_total hs
      obtain ⟨d, hreach, htotal, hbd⟩ := ih y (step_basin hbasin hs) (by omega)
      exact ⟨d, (Relation.ReflTransGen.single hs).trans hreach, htotal, hbd⟩
  exact finish a ⟨ha, fun _ _ => le_rfl, fun i _ h => (lt_irrefl (a i) h).elim⟩
    (prefixSum a m - target) (by omega)

theorem sum_bound {x : ℕ → ℕ} {m k t : ℕ} (hkm : k ≤ m)
    (h : ∀ i < m, x i ≤ t) : prefixSum x m ≤ prefixSum x k + (m - k) * t := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc]
    have hstep : prefixSum x (k + q + 1) = prefixSum x (k + q) + x (k + q) :=
      sum_range_succ x (k + q)
    rw [hstep]
    have hsmall : ∀ i < k + q, x i ≤ t := fun i hi => h i (by omega)
    have hprior := ih (by omega) hsmall
    have hlast := h (k + q) (by omega)
    have hdiff : k + q + 1 - k = q + 1 := by omega
    have hdiff' : k + q - k = q := by omega
    rw [hdiff, Nat.add_mul, one_mul]
    rw [hdiff'] at hprior
    omega

theorem exponent_bound (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.pow_succ]; omega

theorem two_mul_bound {m : ℕ} (hm : 3 ≤ m) : 2 * m + 1 < 2 ^ m := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction q with
  | zero => decide
  | succ q ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

theorem three_mul_bound {m : ℕ} (hm : 4 ≤ m) : 3 * m + 1 < 2 ^ m := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction q with
  | zero => decide
  | succ q ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

theorem six_mul_bound {m : ℕ} (hm : 5 ≤ m) : 6 * m + 1 < 2 ^ m := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction q with
  | zero => decide
  | succ q ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

theorem square_bound {m : ℕ} (hm : 3 ≤ m) : (m + 1) * m + 1 < 2 ^ (m + 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction q with
  | zero => decide
  | succ q ih =>
    have h : (3 + q + 2) * (3 + q + 1) ≤ 2 * ((3 + q + 1) * (3 + q)) := by
      have := Nat.mul_le_mul_right (3 + q + 1) (show 3 + q + 2 ≤ 2 * (3 + q) by omega)
      simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using this
    rw [← Nat.add_assoc 3 q 1, Nat.pow_succ]
    have heq : 3 + q + 1 + 1 = 3 + q + 2 := by omega
    rw [heq]
    omega

theorem irreducible_prefixes {m : ℕ} {a d : ℕ → ℕ} (hm : 3 ≤ m)
    (hbasin : Basin m a d) (htotal : prefixSum d m = 2 ^ m - 1)
    (ha : ∀ k, 0 < k → k < m → 2 ^ k ≤ prefixSum a k) :
    ∀ k, 0 < k → k < m → 2 ^ k ≤ prefixSum d k := by
  intro k hk hkmax
  by_contra! bad
  let p := Nat.find (show ∃ p, 0 < p ∧ p < m ∧ prefixSum d p < 2 ^ p from ⟨k, hk, hkmax, bad⟩)
  have hp : 0 < p ∧ p < m ∧ prefixSum d p < 2 ^ p := Nat.find_spec
    (show ∃ p, 0 < p ∧ p < m ∧ prefixSum d p < 2 ^ p from ⟨k, hk, hkmax, bad⟩)
  obtain ⟨hmono, hle, hcap⟩ := hbasin
  have hdamaged : ∃ i < p, d i < a i := by
    by_contra! hall
    have eq : prefixSum d p = prefixSum a p := sum_congr rfl fun i hi =>
      le_antisymm (hle i (lt_trans (mem_range.mp hi) hp.2.1)) (hall i (mem_range.mp hi))
    have := ha p hp.1 hp.2.1
    omega
  obtain ⟨i, hi, hia⟩ := hdamaged
  let w := p - 1
  have hpw : w + 1 = p := by dsimp [w]; omega
  have hcap' : ∀ j < m, d j ≤ d w + 1 := by
    intro j hj
    exact (hcap i (lt_trans hi hp.2.1) hia j hj).trans
      (Nat.add_le_add_right (hmono i w (by omega) (by omega)) 1)
  have hsplit : prefixSum d p = prefixSum d w + d w := by
    rw [← hpw]; exact sum_range_succ d w
  by_cases hw : w = 0
  · have hsmall : d w ≤ 1 := by
      have hpp : p = 1 := by omega
      have hpow : 2 ^ p = 2 := by rw [hpp]; decide
      have hzero : prefixSum d w = 0 := by simp [hw]
      omega
    have bound := sum_bound (x := d) (k := 0) (t := 2) (Nat.zero_le m)
      (fun j hj => (hcap' j hj).trans (by omega))
    simp at bound
    have := two_mul_bound hm
    omega
  · have hprev : 2 ^ w ≤ prefixSum d w := by
      by_contra! hbad
      have hex : ∃ p, 0 < p ∧ p < m ∧ prefixSum d p < 2 ^ p := ⟨k, hk, hkmax, bad⟩
      have hlt : w < Nat.find hex := by change w < p; omega
      exact Nat.find_min hex hlt ⟨by omega, by omega, hbad⟩
    have hp2 : 2 ^ p = 2 ^ w * 2 := by rw [← hpw, Nat.pow_succ]
    have hsmall : d w + 1 ≤ 2 ^ w := by omega
    have bound := sum_bound (x := d) (k := p) (t := 2 ^ w) hp.2.1.le
      (fun j hj => (hcap' j hj).trans hsmall)
    let q := m - p
    have hq : 0 < q := by dsimp [q]; omega
    have hm' : m = p + q := by dsimp [q]; omega
    have hpow : 2 ^ m = 2 ^ p * 2 ^ q := by rw [hm', pow_add]
    have hmult : q * 2 ^ w + 2 ^ w ≤ 2 ^ w * 2 ^ q := by
      calc
        q * 2 ^ w + 2 ^ w = 2 ^ w * (q + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (exponent_bound q)
    have hpos : 0 < 2 ^ w := by positivity
    have htail : 2 ^ p + q * 2 ^ w < 2 ^ p * 2 ^ q := by
      have he : 2 ^ p * 2 ^ q = (2 ^ w * 2 ^ q) * 2 := by rw [hp2]; ring
      rw [he, hp2]
      have h2 : 1 < 2 ^ q := by have := exponent_bound q; omega
      have hx := Nat.mul_lt_mul_of_pos_left h2 hpos
      rw [Nat.mul_one] at hx
      omega
    change prefixSum d m ≤ prefixSum d p + q * 2 ^ w at bound
    omega

theorem vacancy_gap {m : ℕ} {a d : ℕ → ℕ} (hm : 3 ≤ m)
    (hbasin : Basin m a d) (htotal : prefixSum d m = 2 ^ m - 1)
    (ha : OrderedOn (m + 1) a) (hin : prefixSum a (m + 1) = 2 ^ (m + 1) - 1) :
    m ≤ a m - 1 ∧ ∀ i < m, a i - d i < a m - 1 ∧
      (5 ≤ m → a i - d i + 5 ≤ a m - 1) := by
  obtain ⟨_, hle, hcap⟩ := hbasin
  have hM : m < a m := by
    by_contra! hs
    have hb := sum_bound (x := a) (k := 0) (m := m + 1) (t := m)
      (Nat.zero_le _) (fun i hi => (ha i m (by omega) (by omega)).trans hs)
    have hh := square_bound hm
    simp at hb
    omega
  refine ⟨by omega, ?_⟩
  intro i hi
  by_cases hlt : d i < a i
  · have bound := sum_bound (x := d) (k := 0) (m := m) (t := d i + 1)
      (Nat.zero_le _) (hcap i hi hlt)
    simp at bound
    have hd : 2 ≤ d i := by
      by_contra! hl
      have hmul := Nat.mul_le_mul_left m (show d i + 1 ≤ 2 by omega)
      have hpow := two_mul_bound hm
      rw [Nat.mul_comm m 2] at hmul
      omega
    have hlarge (hn : 5 ≤ m) : 6 ≤ d i := by
      by_contra! hl
      have hmul := Nat.mul_le_mul_left m (show d i + 1 ≤ 6 by omega)
      have hpow := six_mul_bound hn
      rw [Nat.mul_comm m 6] at hmul
      omega
    have hlast := ha i m hi.le (by omega)
    constructor
    · omega
    · intro hn
      have := hlarge hn
      omega
  · omega

/-- Uniform vacancy gap `h ≥ r_i + 3` for ALL `m ≥ 4` (including `Q_5`, where `m = 4`),
eliminating the need for any finite exhaustive search in dimension 5. -/
theorem vacancy_gap_ge_three {m : ℕ} {a d : ℕ → ℕ} (hm : 4 ≤ m)
    (hbasin : Basin m a d) (htotal : prefixSum d m = 2 ^ m - 1)
    (ha : OrderedOn (m + 1) a) (hin : prefixSum a (m + 1) = 2 ^ (m + 1) - 1) :
    ∀ i < m, a i - d i + 3 ≤ a m - 1 := by
  by_cases hm5 : 5 ≤ m
  · intro i hi
    have h := (vacancy_gap (by omega) hbasin htotal ha hin).2 i hi
    have := h.2 hm5
    omega
  · have hm4 : m = 4 := by omega
    subst hm4
    obtain ⟨hmono, hle, hcap⟩ := hbasin
    have hsum_a : a 0 + a 1 + a 2 + a 3 + a 4 = 31 := by
      have h1 : prefixSum a 5 = a 0 + a 1 + a 2 + a 3 + a 4 := by
        simp [prefixSum, Finset.sum_range_succ]
      norm_num at hin
      omega
    have hsum_d : d 0 + d 1 + d 2 + d 3 = 15 := by
      have h1 : prefixSum d 4 = d 0 + d 1 + d 2 + d 3 := by
        simp [prefixSum, Finset.sum_range_succ]
      norm_num at htotal
      omega
    have ha01 : a 0 ≤ a 1 := ha 0 1 (by omega) (by omega)
    have ha12 : a 1 ≤ a 2 := ha 1 2 (by omega) (by omega)
    have ha23 : a 2 ≤ a 3 := ha 2 3 (by omega) (by omega)
    have ha34 : a 3 ≤ a 4 := ha 3 4 (by omega) (by omega)
    have hd01 : d 0 ≤ d 1 := hmono 0 1 (by omega) (by omega)
    have hd12 : d 1 ≤ d 2 := hmono 1 2 (by omega) (by omega)
    have hd23 : d 2 ≤ d 3 := hmono 2 3 (by omega) (by omega)
    intro i hi
    by_cases hlt : d i < a i
    · have hc0 := hcap i hi hlt 0 (by omega)
      have hc1 := hcap i hi hlt 1 (by omega)
      have hc2 := hcap i hi hlt 2 (by omega)
      have hc3 := hcap i hi hlt 3 (by omega)
      have hai : a i ≤ a 4 := ha i 4 (by omega) (by omega)
      have hdi3 : 3 ≤ d i := by omega
      by_cases hdi4 : 4 ≤ d i
      · omega
      · have hdi_eq : d i = 3 := by omega
        have hi0 : i = 0 := by
          by_contra hne
          have h1 : 1 ≤ i := by omega
          have hle1 : d 1 ≤ d i := hmono 1 i h1 hi
          omega
        subst hi0
        -- `a 0 < a 4` because `5 * a 0 ≠ 31`
        have ha0lt : a 0 < a 4 := by omega
        omega
    · omega

theorem top_hall_inequality {b c h inside : ℕ} (hc : 0 < c)
    (r : Fin c → ℕ) (hr : ∀ i, r i < h)
    (htotal : h + inside + (∑ i, r i) = 2 ^ (b + c) - 1) :
    2 ^ b ≤ h + inside := by
  by_contra! hsmall
  have hsum : (∑ i, r i) ≤ c * (2 ^ b - 1) := by
    calc
      (∑ i, r i) ≤ ∑ _ : Fin c, (2 ^ b - 1) :=
        sum_le_sum fun i _ => by have := hr i; omega
      _ = _ := by simp
  have hc' : c ≤ 2 ^ c - 1 := by have := exponent_bound c; omega
  have hbound := Nat.mul_le_mul_right (2 ^ b) hc'
  have hb : 0 < 2 ^ b := by positivity
  have hcpos : (2 ^ c - 1) + 1 = 2 ^ c := by
    have hc'' : 0 < 2 ^ c := by positivity
    omega
  have hpow : 2 ^ (b + c) = (2 ^ c - 1) * 2 ^ b + 2 ^ b := by
    calc
      2 ^ (b + c) = 2 ^ b * 2 ^ c := pow_add _ _ _
      _ = 2 ^ b * (2 ^ c - 1 + 1) := congrArg (fun x => 2 ^ b * x) hcpos.symm
      _ = _ := by ring
  have hbpos : (2 ^ b - 1) + 1 = 2 ^ b := by omega
  have hmul : c * (2 ^ b - 1) + c = c * 2 ^ b := by
    calc
      c * (2 ^ b - 1) + c = c * (2 ^ b - 1 + 1) := by ring
      _ = _ := congrArg (fun x => c * x) hbpos
  omega

theorem prefix_le_subset {m : ℕ} {d : ℕ → ℕ} (hmono : OrderedOn m d)
    (S : Finset ℕ) (hin : S ⊆ range m) : prefixSum d S.card ≤ ∑ j ∈ S, d j := by
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  have he : ∀ i (hi : i < S.card), i ≤ e ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro hi; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hilt : i < S.card := by omega
      exact Nat.succ_le_of_lt ((ih hilt).trans_lt
        (e.strictMono (show (⟨i, hilt⟩ : Fin S.card) < ⟨i + 1, hi⟩ from
          Nat.lt_succ_self i)))
  have he_mem (i : Fin S.card) : e i ∈ S := S.orderEmbOfFin_mem rfl i
  have hmap : Finset.univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ rfl
  calc
    prefixSum d S.card = ∑ i : Fin S.card, d i := (Fin.sum_univ_eq_sum_range d S.card).symm
    _ ≤ ∑ i : Fin S.card, d (e i) := by
      exact sum_le_sum fun i _ =>
        hmono i (e i) (he i i.isLt) (mem_range.mp (hin (he_mem i)))
    _ = ∑ j ∈ S, d j := by
      have hsum : (∑ j ∈ Finset.univ.map e.toEmbedding, d j) =
          ∑ i : Fin S.card, d (e i) := by rw [sum_map]; rfl
      exact hsum.symm.trans (congrArg (fun T => ∑ j ∈ T, d j) hmap)

/-- Key exponential inequality used for super-rich lower-face capacities in dimension `m ≥ 4`. -/
theorem capacity_strict_ineq {m z : ℕ} (hm : 4 ≤ m) (hz2 : 2 ≤ z) (hzm : z < m) :
    2 ^ z + (m - z) * (2 ^ (z - 1) + 1) < 2 ^ m - 1 := by
  let w := z - 1
  have hw : w + 1 = z := by omega
  have hwpos : 0 < w := by omega
  have hpw : 2 ^ z = 2 ^ w * 2 := by rw [← hw, Nat.pow_succ]
  let q := m - z
  have hq : 0 < q := by omega
  have hm' : m = z + q := by omega
  have hpow : 2 ^ m = 2 ^ z * 2 ^ q := by rw [hm', pow_add]
  by_cases hq1 : q = 1
  · have hsize : 2 ≤ w := by omega
    have hp4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hsize
    change 2 ^ z + q * (2 ^ w + 1) < 2 ^ m - 1
    rw [hq1, one_mul]
    rw [hq1, pow_one, hpw, Nat.mul_two, Nat.mul_two] at hpow
    omega
  · have hq2 : 2 ≤ q := by omega
    have he : 2 ^ w + 1 ≤ 2 ^ z - 1 := by
      have hp2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hwpos
      omega
    have hqt := Nat.mul_le_mul_left q he
    have hqmul : q * (2 ^ z - 1) + q = q * 2 ^ z := by
      calc
        _ = q * (2 ^ z - 1 + 1) := by ring
        _ = _ := congrArg (fun x => q * x) (by have := pow_pos (by decide : 0 < 2) z; omega)
    have hbound := Nat.mul_le_mul_left (2 ^ z) (exponent_bound q)
    have heq : 2 ^ z * (q + 1) = q * 2 ^ z + 2 ^ z := by ring
    rw [heq] at hbound
    change 2 ^ z + q * (2 ^ w + 1) < 2 ^ m - 1
    omega

theorem active_lower_capacity {m : ℕ} {a d : ℕ → ℕ} (hm : 4 ≤ m)
    (hbasin : Basin m a d) (htotal : prefixSum d m = 2 ^ m - 1)
    (hprefix : ∀ k, 0 < k → k < m → 2 ^ k ≤ prefixSum d k)
    (S : Finset ℕ) (hs : S ⊆ range m) (hproper : S.card < m)
    (j : ℕ) (hj : j ∈ S) (hactive : d j < a j) :
    2 ^ S.card + 1 ≤ ∑ i ∈ S, d i := by
  let z := S.card
  have hz : 0 < z := card_pos.mpr ⟨j, hj⟩
  have hlower : 2 ^ z ≤ prefixSum d z := hprefix z hz hproper
  obtain ⟨hmono, _, hcap⟩ := hbasin
  have hsum : prefixSum d z ≤ ∑ i ∈ S, d i := prefix_le_subset hmono S hs
  have hjm : j < m := mem_range.mp (hs hj)
  by_contra! hbad
  have hex : (∑ i ∈ S, d i) = 2 ^ z := by change _ < 2 ^ z + 1 at hbad; omega
  by_cases hsingle : z = 1
  · have hs' : S = {j} := by
      have hc : S.card ≤ ({j} : Finset ℕ).card := by simpa [z] using hsingle.le
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) hc).symm
    have hdj : d j = 2 := by rw [hs', hsingle] at hex; simpa using hex
    have hcapped : ∀ i < m, d i ≤ 3 := fun i hi => by
      have := hcap j hjm hactive i hi
      omega
    have hbound := sum_bound (x := d) (k := 0) (t := 3) (Nat.zero_le m) hcapped
    simp at hbound
    have := three_mul_bound hm
    omega
  · let w := z - 1
    have hw : w + 1 = z := by dsimp [w]; omega
    have hwpos : 0 < w := by dsimp [w]; omega
    have hErased : (S.erase j).card = w := by rw [card_erase_of_mem hj]
    have hsmall := prefix_le_subset hmono (S.erase j) ((erase_subset j S).trans hs)
    rw [hErased] at hsmall
    have hsumErase : d j + (∑ i ∈ S.erase j, d i) = 2 ^ z := by
      calc
        _ = (∑ i ∈ S.erase j, d i) + d j := Nat.add_comm _ _
        _ = ∑ i ∈ S, d i := sum_erase_add _ _ hj
        _ = _ := hex
    have hpw : 2 ^ z = 2 ^ w * 2 := by rw [← hw, Nat.pow_succ]
    have hprev := hprefix w hwpos (by omega)
    have hdj : d j ≤ 2 ^ w := by omega
    have hb := sum_bound (x := d) (k := z) (t := 2 ^ w + 1) hproper.le
      (fun i hi => (hcap j hjm hactive i hi).trans (Nat.add_le_add_right hdj 1))
    have hstrict := capacity_strict_ineq hm (by omega : 2 ≤ z) hproper
    change prefixSum d m ≤ prefixSum d z + (m - z) * (2 ^ (z - 1) + 1) at hb
    omega

/-- In any signature `L` of `Q_m` (`m ≥ 4`), any coordinate achieving `max L` is super-rich:
every proper subset `Z` containing it has sum at least `2^|Z| + 1`. -/
theorem superRich_of_max {m : ℕ} (hm : 4 ≤ m) {L : Fin m → ℕ}
    (htot : ∑ x : Fin m, L x = 2 ^ m - 1)
    (hsig : ∀ Z : Finset (Fin m), 2 ^ Z.card - 1 ≤ ∑ x ∈ Z, L x)
    {i : Fin m} (hmax : ∀ x : Fin m, L x ≤ L i)
    {Z : Finset (Fin m)} (hi : i ∈ Z) (hproper : Z ≠ Finset.univ) :
    2 ^ Z.card + 1 ≤ ∑ x ∈ Z, L x := by
  have hzlt : Z.card < m := by
    have h := Finset.card_lt_card (ssubset_univ_iff.mpr hproper)
    simpa using h
  have hM4 : 4 ≤ L i := by
    by_contra! hlt
    have hsum : ∑ x : Fin m, L x ≤ m * 3 := by
      calc
        ∑ x : Fin m, L x ≤ ∑ _ : Fin m, 3 := sum_le_sum fun x _ => by have := hmax x; omega
        _ = m * 3 := by simp
    have := three_mul_bound hm
    omega
  by_cases hz1 : Z.card = 1
  · have hZ : Z = {i} := by
      have hc : Z.card ≤ ({i} : Finset (Fin m)).card := by simpa using hz1.le
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) hc).symm
    rw [hZ, sum_singleton, card_singleton]
    omega
  · have hz2 : 2 ≤ Z.card := by
      have : 0 < Z.card := card_pos.mpr ⟨i, hi⟩
      omega
    by_contra! hbad
    have hprev := hsig (Z.erase i)
    rw [card_erase_of_mem hi] at hprev
    have hsplit : L i + ∑ x ∈ Z.erase i, L x = ∑ x ∈ Z, L x := by
      rw [Nat.add_comm]; exact sum_erase_add _ _ hi
    have hLi : L i ≤ 2 ^ (Z.card - 1) + 1 := by
      have hpw : 2 ^ Z.card = 2 ^ (Z.card - 1) * 2 := by
        rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have hpos : 0 < 2 ^ (Z.card - 1) := by positivity
      omega
    have hcompl : ∑ x ∈ Zᶜ, L x ≤ (m - Z.card) * (2 ^ (Z.card - 1) + 1) := by
      calc
        ∑ x ∈ Zᶜ, L x ≤ ∑ _ ∈ Zᶜ, (2 ^ (Z.card - 1) + 1) :=
          sum_le_sum fun x _ => (hmax x).trans hLi
        _ = Zᶜ.card * (2 ^ (Z.card - 1) + 1) := by simp
        _ = (m - Z.card) * (2 ^ (Z.card - 1) + 1) := by rw [card_compl, Fintype.card_fin]
    have htotal : (∑ x ∈ Z, L x) + ∑ x ∈ Zᶜ, L x = 2 ^ m - 1 := by
      rw [sum_add_sum_compl, htot]
    have hstrict := capacity_strict_ineq hm hz2 hzlt
    omega

/-- In any irreducible signature `L` of `Q_m` (`m ≥ 4`), any coordinate within 1 of `max L`
is super-rich: every proper subset `Z` containing it has sum at least `2^|Z| + 1`. -/
theorem superRich_of_near_max {m : ℕ} (hm : 4 ≤ m) {L : Fin m → ℕ}
    (htot : ∑ x : Fin m, L x = 2 ^ m - 1)
    (hirr : ∀ Z : Finset (Fin m), Z.Nonempty → Z ≠ Finset.univ → 2 ^ Z.card ≤ ∑ x ∈ Z, L x)
    {M : ℕ} (hM : ∀ x : Fin m, L x ≤ M)
    (hM_ach : ∃ x : Fin m, L x = M)
    {c : Fin m} (hc : M - 1 ≤ L c)
    {Z : Finset (Fin m)} (hcZ : c ∈ Z) (hproper : Z ≠ Finset.univ) :
    2 ^ Z.card + 1 ≤ ∑ x ∈ Z, L x := by
  have hzlt : Z.card < m := by
    have h := Finset.card_lt_card (ssubset_univ_iff.mpr hproper)
    simpa using h
  have hM4 : 4 ≤ M := by
    by_contra! hlt
    have hsum : ∑ x : Fin m, L x ≤ m * 3 := by
      calc
        ∑ x : Fin m, L x ≤ ∑ _ : Fin m, 3 := sum_le_sum fun x _ => by have := hM x; omega
        _ = m * 3 := by simp
    have := three_mul_bound hm
    omega
  by_cases hz1 : Z.card = 1
  · have hZ : Z = {c} := by
      have hcard : Z.card ≤ ({c} : Finset (Fin m)).card := by simpa using hz1.le
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcZ) hcard).symm
    rw [hZ, sum_singleton, card_singleton]
    omega
  · have hz2 : 2 ≤ Z.card := by
      have : 0 < Z.card := card_pos.mpr ⟨c, hcZ⟩
      omega
    by_contra! hbad
    have herase_ne : (Z.erase c).Nonempty := by
      rw [← card_pos, card_erase_of_mem hcZ]; omega
    have herase_prop : Z.erase c ≠ Finset.univ := fun h =>
      hproper (Finset.eq_univ_of_forall fun x => erase_subset c Z (h.symm ▸ Finset.mem_univ x))
    have hprev := hirr (Z.erase c) herase_ne herase_prop
    rw [card_erase_of_mem hcZ] at hprev
    have hsplit : L c + ∑ x ∈ Z.erase c, L x = ∑ x ∈ Z, L x := by
      rw [Nat.add_comm]; exact sum_erase_add _ _ hcZ
    have hLc : L c ≤ 2 ^ (Z.card - 1) := by
      have hpw : 2 ^ Z.card = 2 ^ (Z.card - 1) * 2 := by
        rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hMle : M ≤ 2 ^ (Z.card - 1) + 1 := by omega
    have hcompl : ∑ x ∈ Zᶜ, L x ≤ (m - Z.card) * (2 ^ (Z.card - 1) + 1) := by
      calc
        ∑ x ∈ Zᶜ, L x ≤ ∑ _ ∈ Zᶜ, (2 ^ (Z.card - 1) + 1) :=
          sum_le_sum fun x _ => (hM x).trans hMle
        _ = Zᶜ.card * (2 ^ (Z.card - 1) + 1) := by simp
        _ = (m - Z.card) * (2 ^ (Z.card - 1) + 1) := by rw [card_compl, Fintype.card_fin]
    have htotal : (∑ x ∈ Z, L x) + ∑ x ∈ Zᶜ, L x = 2 ^ m - 1 := by
      rw [sum_add_sum_compl, htot]
    have hstrict := capacity_strict_ineq hm hz2 hzlt
    omega

end AlFranSimpsonTuffley
