module

public import Mathlib

/-!
# Vertices of two evenly spaced fans

The vertex counts of the two straight-ray fans satisfy the stated parity-dependent formula, recurrence, and ordinary generating series. The Lean theorem records all three descriptions of the same sequence.

Mathematical source: https://oeis.org/A338042
-/

@[expose] public section

namespace OMA.S_oeis_a338042
open Finset

abbrev Point := ℝ × ℝ

def indices (n : ℕ) := Icc 1 ((n-1)/2)

noncomputable def angle (n s : ℕ) : ℝ := 2*Real.pi*s/n

def OnRay (x₀ α : ℝ) (p : Point) : Prop :=
  ∃ r : ℝ,0 ≤ r ∧ p.1=x₀+r*Real.cos α ∧ p.2=r*Real.sin α

def UpperCrossing (n : ℕ) (p : Point) : Prop :=
  0 < p.2 ∧ (∃ s∈indices n,OnRay (-1) (Real.pi-angle n s) p) ∧
    ∃ t∈indices n,OnRay 1 (angle n t) p

def reflect (p : Point) : Point := (p.1,-p.2)

open PowerSeries

abbrev S := PowerSeries ℤ

noncomputable def series (a : ℕ → ℕ) : S := PowerSeries.mk fun n => (a n:ℤ)

noncomputable def commonDen : S := (1-X)^3*(1+X)^2

def geometricVertices (n : ℕ) : Set Point := {p | p=(-1,0) ∨ p=(1,0) ∨
  UpperCrossing n p ∨ UpperCrossing n (reflect p)}

noncomputable def graphV (n : ℕ) := if n=0 then 0 else (geometricVertices n).ncard

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    (∀ (n : ℕ) (hn : 0 < n), 4*(graphV n:ℤ)=if n%2=1 then (n:ℤ)^2+7 else (n:ℤ)^2-6*n+16) ∧
    (∀ (n : ℕ) (hn : 5 < n), (graphV n:ℤ)=graphV (n-1)+2*(graphV (n-2):ℤ)-2*(graphV (n-3):ℤ)-graphV (n-4)+graphV (n-5)) ∧
    (series graphV*commonDen=2*X*(1-X^2-X^3+2*X^4))

end OMA.S_oeis_a338042

namespace OMA.S_oeis_a338042
open Finset PowerSeries

private def fanPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((indices n).product (indices n)).filter fun i => n < 2 * (i.1 + i.2)

private theorem fan_mem_pairs {n : ℕ} {i : ℕ × ℕ} :
    i ∈ fanPairs n ↔ i.1 ∈ indices n ∧ i.2 ∈ indices n ∧ n < 2 * (i.1 + i.2) := by
  rcases i with ⟨s, t⟩
  have hp : (s, t) ∈ (indices n).product (indices n) ↔ s ∈ indices n ∧ t ∈ indices n :=
    Finset.mem_product
  simp only [fanPairs, mem_filter, hp, and_assoc]

private theorem fan_angle_bounds {n s : ℕ} (hs : s ∈ indices n) :
    0 < angle n s ∧ angle n s < Real.pi := by
  simp only [indices, mem_Icc] at hs
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hsn : 2 * (s : ℝ) < n := by exact_mod_cast (show 2 * s < n by omega)
  unfold angle
  constructor
  · positivity
  · apply (div_lt_iff₀ hn).2
    calc
      2 * Real.pi * (s : ℝ) = Real.pi * (2 * s) := by ring
      _ < Real.pi * n := mul_lt_mul_of_pos_left hsn Real.pi_pos

private theorem fan_angle_lt {n s t : ℕ} (hn : 0 < n) (hst : s < t) :
    angle n s < angle n t := by
  unfold angle
  apply div_lt_div_of_pos_right _ (by exact_mod_cast hn)
  apply mul_lt_mul_of_pos_left (by exact_mod_cast hst)
  positivity

private noncomputable def fanRatio (a : ℝ) : ℝ := Real.cos a / Real.sin a

private theorem fan_ratio_lt {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) (hab : a < b) :
    fanRatio b < fanRatio a := by
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans hb)
  have hsb := Real.sin_pos_of_pos_of_lt_pi (ha.trans hab) hb
  have hd := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (show b - a < Real.pi by linarith)
  have hdet : (fanRatio a - fanRatio b) * (Real.sin a * Real.sin b) =
      Real.sin (b - a) := by
    rw [fanRatio, fanRatio, Real.sin_sub]
    field_simp [hsa.ne', hsb.ne']
  by_contra! h
  have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (mul_pos hsa hsb).le
  rw [hdet] at hle
  exact (not_lt_of_ge hle) hd

private theorem fan_ratio_inj {n s t : ℕ} (hs : s ∈ indices n) (ht : t ∈ indices n)
    (h : fanRatio (angle n s) = fanRatio (angle n t)) : s = t := by
  have hn : 0 < n := by
    simp only [indices, mem_Icc] at hs
    omega
  have hs' := fan_angle_bounds hs
  have ht' := fan_angle_bounds ht
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have := fan_ratio_lt hs'.1 ht'.2 (fan_angle_lt hn hlt)
    linarith
  · exact heq
  · have := fan_ratio_lt ht'.1 hs'.2 (fan_angle_lt hn hgt)
    linarith

-- The sum of the horizontal displacements per unit height has the sign of the sine of the angle sum.
private theorem fan_ratio_sum_neg {n s t : ℕ} (hs : s ∈ indices n) (ht : t ∈ indices n) :
    fanRatio (angle n s) + fanRatio (angle n t) < 0 ↔ n < 2 * (s + t) := by
  have hs' := fan_angle_bounds hs
  have ht' := fan_angle_bounds ht
  have hsa := Real.sin_pos_of_pos_of_lt_pi hs'.1 hs'.2
  have hsb := Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2
  have hn : 0 < (n : ℝ) := by
    simp only [indices, mem_Icc] at hs
    exact_mod_cast (show 0 < n by omega)
  have hsum : (fanRatio (angle n s) + fanRatio (angle n t)) *
      (Real.sin (angle n s) * Real.sin (angle n t)) =
      Real.sin (angle n s + angle n t) := by
    rw [fanRatio, fanRatio, Real.sin_add]
    field_simp [hsa.ne', hsb.ne']
    exact add_comm _ _
  have hpos := mul_pos hsa hsb
  have htest : Real.sin (angle n s + angle n t) < 0 ↔
      Real.pi < angle n s + angle n t := by
    constructor
    · intro h
      by_contra! hle
      exact (not_lt_of_ge (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs'.1, ht'.1]) hle)) h
    · intro h
      have hh := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
        (show angle n s + angle n t - Real.pi < Real.pi by linarith [hs'.2, ht'.2])
      rw [Real.sin_sub, Real.cos_pi, Real.sin_pi] at hh
      linarith
  have hsign : fanRatio (angle n s) + fanRatio (angle n t) < 0 ↔
      Real.sin (angle n s + angle n t) < 0 := by
    constructor
    · intro h
      rw [← hsum]
      exact mul_neg_of_neg_of_pos h hpos
    · intro h
      by_contra! h'
      have hh := mul_nonneg h' hpos.le
      rw [hsum] at hh
      exact (not_lt_of_ge hh) h
  rw [hsign, htest]
  unfold angle
  rw [← add_div, lt_div_iff₀ hn]
  have heq : 2 * Real.pi * (s : ℝ) + 2 * Real.pi * (t : ℝ) =
      Real.pi * (2 * ((s : ℝ) + (t : ℝ))) := by ring
  rw [heq, mul_lt_mul_iff_of_pos_left Real.pi_pos]
  norm_cast

private theorem fan_onRay_iff {x a : ℝ} {p : Point} (hs : 0 < Real.sin a) (hy : 0 < p.2) :
    OnRay x a p ↔ p.1 = x + p.2 * fanRatio a := by
  constructor
  · rintro ⟨r, _, hx, hy'⟩
    rw [hx, hy', fanRatio]
    field_simp [hs.ne']
  · intro hx
    refine ⟨p.2 / Real.sin a, (div_pos hy hs).le, ?_, ?_⟩
    · rw [hx, fanRatio]
      ring
    · field_simp [hs.ne']

private theorem fan_left_ray {n s : ℕ} {p : Point} (hs : s ∈ indices n) (hy : 0 < p.2) :
    OnRay (-1) (Real.pi - angle n s) p ↔ p.1 = -1 - p.2 * fanRatio (angle n s) := by
  have hb := fan_angle_bounds hs
  have hsin := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  rw [fan_onRay_iff (by rwa [Real.sin_pi_sub]) hy]
  simp only [fanRatio, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, mul_neg]
  rw [sub_eq_add_neg]

private theorem fan_right_ray {n t : ℕ} {p : Point} (ht : t ∈ indices n) (hy : 0 < p.2) :
    OnRay 1 (angle n t) p ↔ p.1 = 1 + p.2 * fanRatio (angle n t) :=
  fan_onRay_iff (Real.sin_pos_of_pos_of_lt_pi (fan_angle_bounds ht).1 (fan_angle_bounds ht).2) hy

private noncomputable def fanHeight (n : ℕ) (i : ℕ × ℕ) : ℝ :=
  -2 / (fanRatio (angle n i.1) + fanRatio (angle n i.2))

private noncomputable def fanPoint (n : ℕ) (i : ℕ × ℕ) : Point :=
  (1 + fanHeight n i * fanRatio (angle n i.2), fanHeight n i)

private theorem fan_point_properties {n : ℕ} {i : ℕ × ℕ} (hi : i ∈ fanPairs n) :
    0 < (fanPoint n i).2 ∧
      (fanPoint n i).1 = -1 - (fanPoint n i).2 * fanRatio (angle n i.1) ∧
      (fanPoint n i).1 = 1 + (fanPoint n i).2 * fanRatio (angle n i.2) := by
  obtain ⟨hs, ht, hst⟩ := fan_mem_pairs.mp hi
  have hd := (fan_ratio_sum_neg hs ht).2 hst
  change 0 < fanHeight n i ∧
    1 + fanHeight n i * fanRatio (angle n i.2) = -1 - fanHeight n i * fanRatio (angle n i.1) ∧ _
  have hh : fanHeight n i * (fanRatio (angle n i.1) + fanRatio (angle n i.2)) = -2 := by
    unfold fanHeight
    field_simp [hd.ne]
  refine ⟨div_pos_of_neg_of_neg (by norm_num) hd, ?_, rfl⟩
  rw [mul_add] at hh
  linarith

private theorem fan_upper_image (n : ℕ) :
    {p | UpperCrossing n p} = fanPoint n '' (↑(fanPairs n) : Set (ℕ × ℕ)) := by
  ext p
  constructor
  · rintro ⟨hy, ⟨s, hs, hleft⟩, ⟨t, ht, hright⟩⟩
    have hl := (fan_left_ray hs hy).1 hleft
    have hr := (fan_right_ray ht hy).1 hright
    have hh : p.2 * (fanRatio (angle n s) + fanRatio (angle n t)) = -2 := by
      rw [mul_add]
      linarith
    have hd : fanRatio (angle n s) + fanRatio (angle n t) < 0 := by
      by_contra! h
      have := mul_nonneg hy.le h
      linarith
    refine ⟨(s, t), fan_mem_pairs.mpr ⟨hs, ht, (fan_ratio_sum_neg hs ht).1 hd⟩, ?_⟩
    have hheight : fanHeight n (s, t) = p.2 := by
      unfold fanHeight
      exact (div_eq_iff hd.ne).2 hh.symm
    apply Prod.ext
    · change 1 + fanHeight n (s, t) * fanRatio (angle n t) = p.1
      rwa [hheight, eq_comm]
    · exact hheight
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hs, ht, _⟩ := fan_mem_pairs.mp hi
    obtain ⟨hy, hl, hr⟩ := fan_point_properties hi
    exact ⟨hy, ⟨i.1, hs, (fan_left_ray hs hy).2 hl⟩, ⟨i.2, ht, (fan_right_ray ht hy).2 hr⟩⟩

private theorem fan_point_inj (n : ℕ) :
    Set.InjOn (fanPoint n) (↑(fanPairs n) : Set (ℕ × ℕ)) := by
  intro i hi j hj h
  obtain ⟨hs, ht, _⟩ := fan_mem_pairs.mp hi
  obtain ⟨hs', ht', _⟩ := fan_mem_pairs.mp hj
  obtain ⟨hy, hl, hr⟩ := fan_point_properties hi
  obtain ⟨_, hl', hr'⟩ := fan_point_properties hj
  rw [← h] at hl' hr'
  apply Prod.ext
  · apply fan_ratio_inj hs hs'
    apply mul_left_cancel₀ hy.ne'
    linarith
  · apply fan_ratio_inj ht ht'
    apply mul_left_cancel₀ hy.ne'
    linarith

private theorem fan_vertices {n : ℕ} (hn : 0 < n) :
    graphV n = 2 + 2 * (fanPairs n).card := by
  let upper : Set Point := {p | UpperCrossing n p}
  let lower : Set Point := reflect '' upper
  let centers : Set Point := {(-1, 0), (1, 0)}
  have href (p : Point) : reflect (reflect p) = p := by
    rcases p with ⟨x, y⟩
    simp [reflect]
  have hrinj : Function.Injective reflect := by
    intro p q h
    simpa only [href] using congrArg reflect h
  have hup (p : Point) (hp : p ∈ upper) : 0 < p.2 := hp.1
  have hlow (p : Point) (hp : p ∈ lower) : p.2 < 0 := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact neg_lt_zero.mpr (hup q hq)
  have hcenter (p : Point) (hp : p ∈ centers) : p.2 = 0 := by
    simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> rfl
  have hset : geometricVertices n = centers ∪ (upper ∪ lower) := by
    ext p
    change (p = (-1, 0) ∨ p = (1, 0) ∨ UpperCrossing n p ∨ UpperCrossing n (reflect p)) ↔ _
    have hl : p ∈ lower ↔ UpperCrossing n (reflect p) := by
      constructor
      · rintro ⟨q, hq, rfl⟩
        simpa only [href] using (show UpperCrossing n q from hq)
      · intro hp
        exact ⟨reflect p, hp, href p⟩
    simp only [Set.mem_union, centers, Set.mem_insert_iff, Set.mem_singleton_iff, hl]
    change _ ↔ (p = (-1, 0) ∨ p = (1, 0)) ∨ (UpperCrossing n p ∨ UpperCrossing n (reflect p))
    tauto
  have hdis : Disjoint upper lower := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge (hup p hp).le) (hlow p hq)
  have hdis' : Disjoint centers (upper ∪ lower) := by
    rw [Set.disjoint_left]
    intro p hp hq
    rcases hq with hq | hq
    · linarith [hcenter p hp, hup p hq]
    · linarith [hcenter p hp, hlow p hq]
  have hfin : upper.Finite := by
    change {p | UpperCrossing n p}.Finite
    rw [fan_upper_image]
    exact (fanPairs n).finite_toSet.image _
  have hcard : upper.ncard = (fanPairs n).card := by
    change {p | UpperCrossing n p}.ncard = _
    rw [fan_upper_image, (fan_point_inj n).ncard_image, Set.ncard_coe_finset]
  have hlcard : lower.ncard = upper.ncard := Set.ncard_image_of_injective _ hrinj
  have hccard : centers.ncard = 2 := Set.ncard_pair (by
    intro h
    have hh := congrArg Prod.fst h
    norm_num at hh)
  unfold graphV
  rw [if_neg hn.ne', hset, Set.ncard_union_eq hdis' (by dsimp [centers]; toFinite_tac)
    (hfin.union (hfin.image reflect)), Set.ncard_union_eq hdis hfin (hfin.image reflect),
    hlcard, hcard, hccard]
  omega


private def fanTriangle (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range k).sigma fun a => range (k - a)

-- Reverse the two indices to identify the qualifying pairs with a triangular array.
private theorem fan_pairs_triangle (n : ℕ) :
    (fanPairs n).card = (fanTriangle (2 * ((n - 1) / 2) - n / 2)).card := by
  let m := (n - 1) / 2
  have hm : m ≤ n / 2 := by dsimp [m]; omega
  change (fanPairs n).card = (fanTriangle (2 * m - n / 2)).card
  apply card_bij (fun (i : ℕ × ℕ) _ => (⟨m - i.1, m - i.2⟩ : Σ _ : ℕ, ℕ))
  · intro i hi
    have hi' := fan_mem_pairs.mp hi
    change i.1 ∈ Icc 1 m ∧ i.2 ∈ Icc 1 m ∧ n < 2 * (i.1 + i.2) at hi'
    simp only [mem_Icc] at hi'
    simp only [fanTriangle, mem_sigma, mem_range]
    omega
  · intro i hi j hj h
    have hi' := fan_mem_pairs.mp hi
    have hj' := fan_mem_pairs.mp hj
    change i.1 ∈ Icc 1 m ∧ i.2 ∈ Icc 1 m ∧ _ at hi'
    change j.1 ∈ Icc 1 m ∧ j.2 ∈ Icc 1 m ∧ _ at hj'
    simp only [mem_Icc] at hi' hj'
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    dsimp at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨a, b⟩ hab
    simp only [fanTriangle, mem_sigma, mem_range] at hab
    refine ⟨(m - a, m - b), ?_, ?_⟩
    · apply fan_mem_pairs.mpr
      change (m - a) ∈ Icc 1 m ∧ (m - b) ∈ Icc 1 m ∧ n < 2 * ((m - a) + (m - b))
      simp only [mem_Icc]
      omega
    · change (⟨m - (m - a), m - (m - b)⟩ : Σ _ : ℕ, ℕ) = ⟨a, b⟩
      rw [show m - (m - a) = a by omega, show m - (m - b) = b by omega]

private theorem fan_triangle_card (k : ℕ) : 2 * (fanTriangle k).card = k * (k + 1) := by
  suffices ∀ j : ℕ, 2 * (∑ a ∈ range j, (j - a)) = j * (j + 1) by
    simpa only [fanTriangle, card_sigma, card_range] using this k
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [Nat.mul_add, ih]
    ring

private theorem fan_formula (n : ℕ) (hn : 0 < n) :
    4 * (graphV n : ℤ) = if n % 2 = 1 then (n : ℤ)^2 + 7 else (n : ℤ)^2 - 6 * n + 16 := by
  let k := 2 * ((n - 1) / 2) - n / 2
  have hv := fan_vertices hn
  have hc : 2 * (fanPairs n).card = k * (k + 1) := by
    rw [fan_pairs_triangle]
    exact fan_triangle_card k
  have hv' : graphV n = 2 + k * (k + 1) := by omega
  have hcast : (graphV n : ℤ) = 2 + (k : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast hv'
  rw [hcast]
  split
  · rename_i hodd
    have h : n = 2*k + 1 := by dsimp [k]; omega
    have hz : (n : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast h
    rw [hz]
    ring
  · rename_i heven
    by_cases hsmall : n = 2
    · subst n
      norm_num [k]
    · have h : n = 2 * k + 4 := by dsimp [k]; omega
      have hz : (n : ℤ) = 2 * (k : ℤ) + 4 := by exact_mod_cast h
      rw [hz]
      ring


private theorem fan_recurrence (n : ℕ) (hn : 5 < n) :
    (graphV n : ℤ) = graphV (n - 1) + 2 * (graphV (n - 2) : ℤ) -
      2 * (graphV (n - 3) : ℤ) - graphV (n - 4) + graphV (n - 5) := by
  have h₀ := fan_formula n (by omega)
  have h₁ := fan_formula (n - 1) (by omega)
  have h₂ := fan_formula (n - 2) (by omega)
  have h₃ := fan_formula (n - 3) (by omega)
  have h₄ := fan_formula (n - 4) (by omega)
  have h₅ := fan_formula (n - 5) (by omega)
  have p₁ : (n - 1) % 2 = 1 ↔ ¬ (n % 2 = 1) := by omega
  have p₂ : (n - 2) % 2 = 1 ↔ n % 2 = 1 := by omega
  have p₃ : (n - 3) % 2 = 1 ↔ ¬ (n % 2 = 1) := by omega
  have p₄ : (n - 4) % 2 = 1 ↔ n % 2 = 1 := by omega
  have p₅ : (n - 5) % 2 = 1 ↔ ¬ (n % 2 = 1) := by omega
  simp only [p₁, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h₁
  simp only [p₂, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h₂
  simp only [p₃, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at h₃
  simp only [p₄, Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat] at h₄
  simp only [p₅, Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_ofNat] at h₅
  by_cases h : n % 2 = 1 <;>
    simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] at h₀ h₁ h₂ h₃ h₄ h₅ <;>
    nlinarith only [h₀, h₁, h₂, h₃, h₄, h₅]

private theorem fan_zero : graphV 0 = 0 := by simp [graphV]

private theorem fan_one : (graphV 1 : ℤ) = 2 := by
  have h := fan_formula 1 (by decide)
  norm_num at h
  omega

private theorem fan_two : (graphV 2 : ℤ) = 2 := by
  have h := fan_formula 2 (by decide)
  norm_num at h
  omega

private theorem fan_three : (graphV 3 : ℤ) = 4 := by
  have h := fan_formula 3 (by decide)
  norm_num at h
  omega

private theorem fan_four : (graphV 4 : ℤ) = 2 := by
  have h := fan_formula 4 (by decide)
  norm_num at h
  omega

private theorem fan_five : (graphV 5 : ℤ) = 8 := by
  have h := fan_formula 5 (by decide)
  norm_num at h
  omega

-- The recurrence gives the coefficients above degree five after multiplication by the denominator.
private theorem fan_series :
    series graphV * commonDen = 2 * X * (1 - X^2 - X^3 + 2 * X^4) := by
  let f := series graphV
  change f * commonDen = _
  have hden : f * commonDen =
      f - f * X^1 - (2 : ℕ) • (f * X^2) + (2 : ℕ) • (f * X^3) + f * X^4 - f * X^5 := by
    unfold commonDen
    simp only [nsmul_eq_mul]
    ring
  have hnum : (2 * X * (1 - X^2 - X^3 + 2 * X^4) : S) =
      (2 : ℕ) • (X^1 : S) - (2 : ℕ) • (X^3 : S) - (2 : ℕ) • (X^4 : S) + (4 : ℕ) • (X^5 : S) := by
    simp only [nsmul_eq_mul]
    ring
  rw [hden, hnum]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow,
    f, series, coeff_mk]
  simp only [nsmul_eq_mul]
  by_cases hn : 5 < n
  · have hrec := fan_recurrence n hn
    simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos hn.le,
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega)]
    norm_num only [Nat.cast_ofNat, mul_zero, sub_zero, add_zero]
    linear_combination hrec
  · interval_cases n <;> norm_num [fan_zero, fan_one, fan_two, fan_three, fan_four, fan_five]

end OMA.S_oeis_a338042

open OMA.S_oeis_a338042

theorem OMA.solution : @OMA.S_oeis_a338042.claim := by
  exact ⟨fan_formula, fan_recurrence, fan_series⟩
