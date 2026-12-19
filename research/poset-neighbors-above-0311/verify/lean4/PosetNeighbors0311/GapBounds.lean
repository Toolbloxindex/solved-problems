module

public import PosetNeighbors0311.Defs
public import PosetNeighbors0311.ExpSpacing
public import PosetNeighbors0311.KahnSaks
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace PosetNeighbors0311

open scoped BigOperators

/-!
# Section 3: Two Simultaneous Bounds on a Neighboring Gap

This module formalizes Section 3 of the paper:
- Elementary concavity of `L_0`, `L_k`, and `I_{j, t}` on `(0, ∞)`.
- Kahn-Saks geometric tail bounds `b_j ≤ b * r^(j-1)`, `Pr(D ≤ i) ≤ p * r^i`,
  `E[(j - D)_+] ≤ p * ℓ * r^j`, and `d ≥ L_j(ℓ)`.
- Double-swap injection `b_2 ≤ b_1 + b_3` yielding `b_2 ≤ (1 - p) / 2` and `d ≥ L_0(ℓ)`.
- Lemma 3.1 (`lem_wait_ineq`): the two-sided waiting-time gap inequality `d ≥ t * w + I_{j, t}(ℓ)`
  for both `w = w_x` and `w = w_y`, proved via a purely discrete quadratic identity.
- Analytic tail bounds for `ℓ ≥ 10` (`d > 0.16 * ℓ`, `d ≥ 0.430 + 0.150 * w`) and strict gap
  positivity for `p ≤ 1/3`.
- Pure-kernel certified bounds on `[1, 10]` for `d ≥ 789/1000`, `d ≥ 430/1000 + (150/1000) * w`,
  and the monotone upper-bound table `hTable` for `1000 * ℓ`.
- Proposition 3.2 (`prop_gap_spacing`, `prop_gap_wait`, `prop_gap_end_left`, `prop_gap_end_right`).
-/

section Concavity

/-- Threshold parameter `q = 311 / 1000`. -/
noncomputable def qCut : ℝ := 311 / 1000

/-- Complementary parameter `s = 1 - q = 689 / 1000`. -/
noncomputable def sCut : ℝ := 689 / 1000

/-- Spacing lower-bound function `L_0(u) = 5/2 - q * (u + 5/2 + 2 / u)`. -/
noncomputable def L0_fn (u : ℝ) : ℝ :=
  5 / 2 - qCut * (u + 5 / 2 + 2 / u)

/-- Spacing lower-bound function `L_k(u) = k - q * u * (1 + 1 / u) ^ k` (`k ≥ 1`),
    and `L_0(u)` when `k = 0`. -/
noncomputable def Lk_fn (k : ℕ) (u : ℝ) : ℝ :=
  if k = 0 then L0_fn u else (k : ℝ) - qCut * u * (1 + 1 / u) ^ k

/-- Waiting-time gap function `I_{j, t}(u)`. -/
noncomputable def Ijt_fn (j : ℕ) (t u : ℝ) : ℝ :=
  (j : ℝ) + (1 - t) / 2 - (qCut / (1 - t)) * ((u + 1 / 2) * (1 + 1 / u) ^ j - t)

/-- A concave function on `(0, ∞)` attains its minimum on `[a, b]` at the endpoints. -/
lemma concaveOn_Ioi_min_endpoints {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) f)
    {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    min (f a) (f b) ≤ f x := by
  have hb : 0 < b := lt_of_lt_of_le ha (le_trans hax hxb)
  by_cases hab : a = b
  · have hx : x = a := le_antisymm (hab ▸ hxb) hax
    subst hx; exact min_le_left _ _
  · have hlt : a < b := lt_of_le_of_ne (le_trans hax hxb) hab
    have hba : 0 < b - a := sub_pos.mpr hlt
    let θ₁ : ℝ := (b - x) / (b - a)
    let θ₂ : ℝ := (x - a) / (b - a)
    have hθ1 : 0 ≤ θ₁ := div_nonneg (sub_nonneg.mpr hxb) hba.le
    have hθ2 : 0 ≤ θ₂ := div_nonneg (sub_nonneg.mpr hax) hba.le
    have hsum : θ₁ + θ₂ = 1 := by
      dsimp only [θ₁, θ₂]; field_simp [hba.ne']; ring
    have hcomb : θ₁ • a + θ₂ • b = x := by
      simp only [smul_eq_mul, θ₁, θ₂]; field_simp [hba.ne']; ring
    have hconc := hf.2 ha hb hθ1 hθ2 hsum
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    have hmin1 : min (f a) (f b) ≤ f a := min_le_left _ _
    have hmin2 : min (f a) (f b) ≤ f b := min_le_right _ _
    calc min (f a) (f b)
        = θ₁ * min (f a) (f b) + θ₂ * min (f a) (f b) := by
            rw [← add_mul, hsum, one_mul]
      _ ≤ θ₁ * f a + θ₂ * f b :=
            add_le_add (mul_le_mul_of_nonneg_left hmin1 hθ1)
              (mul_le_mul_of_nonneg_left hmin2 hθ2)
      _ ≤ f x := hconc

/-- Purely algebraic convexity of `x ↦ x ^ m` on `[0, ∞)`. -/
lemma convexOn_pow_Ici (m : ℕ) : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ m) := by
  refine ⟨convex_Ici 0, ?_⟩
  induction m with
  | zero =>
    intro x _ y _ a b _ _ hab
    simp [smul_eq_mul, hab]
  | succ m ih =>
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul] at ih ⊢
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hxy0 : 0 ≤ a * x + b * y := by positivity
    have hstep := ih hx hy ha hb hab
    have hprod : (a * x + b * y) ^ (m + 1) ≤ (a * x + b * y) * (a * x ^ m + b * y ^ m) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hstep hxy0
    have hmono : 0 ≤ (x - y) * (x ^ m - y ^ m) := by
      rcases le_total x y with hle | hle
      · have hpm : x ^ m ≤ y ^ m := pow_le_pow_left₀ hx0 hle m
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hpm)
      · have hpm : y ^ m ≤ x ^ m := pow_le_pow_left₀ hy0 hle m
        exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hpm)
    have hid : a * x ^ (m + 1) + b * y ^ (m + 1) - (a * x + b * y) * (a * x ^ m + b * y ^ m) =
        a * b * ((x - y) * (x ^ m - y ^ m)) := by
      have ha' : a * (1 - a) = a * b := by rw [show 1 - a = b by linarith]
      have hb' : b * (1 - b) = a * b := by rw [show 1 - b = a by linarith]; ring
      calc a * x ^ (m + 1) + b * y ^ (m + 1) - (a * x + b * y) * (a * x ^ m + b * y ^ m)
          = a * (1 - a) * x ^ (m + 1) + b * (1 - b) * y ^ (m + 1) -
              a * b * (x * y ^ m + y * x ^ m) := by rw [pow_succ', pow_succ']; ring
        _ = a * b * (x * x ^ m + y * y ^ m - (x * y ^ m + y * x ^ m)) := by
              rw [ha', hb', pow_succ', pow_succ']; ring
        _ = a * b * ((x - y) * (x ^ m - y ^ m)) := by ring
    have hdiff : 0 ≤ a * b * ((x - y) * (x ^ m - y ^ m)) :=
      mul_nonneg (mul_nonneg ha hb) hmono
    linarith

/-- Helper: finite sum of convex functions is convex. -/
private lemma convexOn_finset_sum {ι : Type*} (s : Finset ι) {S : Set ℝ} (hS : Convex ℝ S)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) hS
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (h1.add h2).congr ?_
    intro u _
    simp [Pi.add_apply, Finset.sum_insert ha]

/-- Convexity of `u ↦ u⁻¹` on `(0, ∞)`. -/
lemma convexOn_inv_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => u⁻¹) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul]
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  have hcomb : 0 < a * u + b * v := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0, hb1, hv0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  rw [inv_le_iff_one_le_mul₀' hcomb]
  have hid : (a * u + b * v) * (a * u⁻¹ + b * v⁻¹) - 1 =
      a * b * (u - v) ^ 2 / (u * v) := by
    have h1 : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
    field_simp [hu0.ne', hv0.ne']
    calc (a * u + b * v) * (a * v + u * b) - u * v
        = (a * u + b * v) * (a * v + u * b) - (a + b) ^ 2 * u * v := by rw [h1]; ring
      _ = a * b * (u - v) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (u - v) ^ 2 / (u * v) := by positivity
  linarith

/-- Convexity of `u ↦ (u⁻¹) ^ m` on `(0, ∞)` for every `m : ℕ`. -/
lemma convexOn_inv_pow_Ioi (m : ℕ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => (u⁻¹) ^ m) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul]
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  have hcomb : 0 < a * u + b * v := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0, hb1, hv0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hinv : (a * u + b * v)⁻¹ ≤ a * u⁻¹ + b * v⁻¹ := by
    simpa [smul_eq_mul] using convexOn_inv_Ioi.2 hu hv ha hb hab
  have hpow1 : ((a * u + b * v)⁻¹) ^ m ≤ (a * u⁻¹ + b * v⁻¹) ^ m :=
    pow_le_pow_left₀ (inv_nonneg.mpr hcomb.le) hinv m
  have hpow2 : (a * u⁻¹ + b * v⁻¹) ^ m ≤ a * (u⁻¹) ^ m + b * (v⁻¹) ^ m := by
    simpa [smul_eq_mul] using
      (convexOn_pow_Ici m).2 (inv_nonneg.mpr hu0.le) (inv_nonneg.mpr hv0.le) ha hb hab
  exact le_trans hpow1 hpow2

/-- Convexity of `u ↦ (1 + 1 / u) ^ k` on `(0, ∞)`. -/
lemma convexOn_one_add_inv_pow (k : ℕ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => (1 + 1 / u) ^ k) := by
  have heq : (fun u : ℝ => (1 + 1 / u) ^ k) =
      fun u : ℝ => ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * (u⁻¹) ^ i) := by
    ext u
    rw [one_div, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [heq]
  exact convexOn_finset_sum (Finset.range (k + 1)) (convex_Ioi 0) fun i _ =>
    (convexOn_inv_pow_Ioi i).smul (Nat.cast_nonneg _)

/-- Convexity of `u ↦ u * (1 + 1 / u) ^ k` on `(0, ∞)`. -/
lemma convexOn_mul_one_add_inv_pow (k : ℕ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => u * (1 + 1 / u) ^ k) := by
  have hfn : Set.EqOn (fun u : ℝ => u * (1 + 1 / u) ^ k)
      (fun u : ℝ => u + ∑ i ∈ Finset.range k, (((k.choose (i + 1) : ℝ)) * (u⁻¹) ^ i))
      (Set.Ioi (0 : ℝ)) := by
    intro u hu
    dsimp only
    have hu0 : u ≠ 0 := ne_of_gt hu
    rw [one_div, add_comm, add_pow, Finset.mul_sum, Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcancel : u * (u⁻¹ * (u⁻¹) ^ i) = (u⁻¹) ^ i := by
      rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    calc u * ((u⁻¹) ^ (i + 1) * (k.choose (i + 1) : ℝ))
        = (k.choose (i + 1) : ℝ) * (u * (u⁻¹ * (u⁻¹) ^ i)) := by
            rw [pow_succ']; ring
      _ = (k.choose (i + 1) : ℝ) * (u⁻¹) ^ i := by rw [hcancel]
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun u : ℝ => u + ∑ i ∈ Finset.range k, (((k.choose (i + 1) : ℝ)) * (u⁻¹) ^ i)) := by
    have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) id := convexOn_id (convex_Ioi (0 : ℝ))
    have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ))
        (fun u : ℝ => ∑ i ∈ Finset.range k, (((k.choose (i + 1) : ℝ)) * (u⁻¹) ^ i)) :=
      convexOn_finset_sum (Finset.range k) (convex_Ioi 0) fun i _ =>
        (convexOn_inv_pow_Ioi i).smul (Nat.cast_nonneg (α := ℝ) (k.choose (i + 1)))
    exact (h1.add h2).congr (fun _ _ => rfl)
  exact hconv.congr hfn.symm

/-- Concavity of `L0_fn` on `(0, ∞)`. -/
lemma concaveOn_L0_fn : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) L0_fn := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => u + 5 / 2 + 2 / u) := by
    have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => u + (5 / 2 : ℝ)) :=
      ((convexOn_id (convex_Ioi 0)).add (convexOn_const _ (convex_Ioi 0))).congr (fun _ _ => rfl)
    have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => (2 : ℝ) * u⁻¹) :=
      convexOn_inv_Ioi.smul (by norm_num)
    exact (h1.add h2).congr (fun u _ => by simp [Pi.add_apply, div_eq_mul_inv])
  have hq : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => qCut * (u + 5 / 2 + 2 / u)) :=
    hconv.smul (by unfold qCut; norm_num)
  have hneg : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => -(qCut * (u + 5 / 2 + 2 / u))) :=
    hq.neg
  exact ((concaveOn_const (5 / 2 : ℝ) (convex_Ioi 0)).add hneg).congr
    (fun u _ => by simp [L0_fn, Pi.add_apply, sub_eq_add_neg])

/-- Concavity of `Lk_fn k` on `(0, ∞)` for every `k : ℕ`. -/
lemma concaveOn_Lk_fn (k : ℕ) : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Lk_fn k) := by
  by_cases hk : k = 0
  · subst hk
    exact concaveOn_L0_fn.congr (fun u _ => by simp [Lk_fn])
  · have hq : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => qCut * (u * (1 + 1 / u) ^ k)) :=
      (convexOn_mul_one_add_inv_pow k).smul (by unfold qCut; norm_num)
    have hneg : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => -(qCut * (u * (1 + 1 / u) ^ k))) :=
      hq.neg
    exact ((concaveOn_const (k : ℝ) (convex_Ioi 0)).add hneg).congr
      (fun u _ => by simp [Lk_fn, hk, Pi.add_apply, sub_eq_add_neg, mul_assoc])

/-- Concavity of `Ijt_fn j t` on `(0, ∞)` for every `j : ℕ` and `t < 1`. -/
lemma concaveOn_Ijt_fn (j : ℕ) {t : ℝ} (ht : t < 1) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Ijt_fn j t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hcoef : 0 ≤ qCut / (1 - t) := div_nonneg (by unfold qCut; norm_num) h1t.le
  have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => u * (1 + 1 / u) ^ j) :=
    convexOn_mul_one_add_inv_pow j
  have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => (1 / 2 : ℝ) * (1 + 1 / u) ^ j) :=
    (convexOn_one_add_inv_pow j).smul (by norm_num)
  have h3 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun _ : ℝ => (-t : ℝ)) :=
    convexOn_const _ (convex_Ioi 0)
  have hsum : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun u : ℝ => (u + 1 / 2) * (1 + 1 / u) ^ j - t) := by
    refine ((h1.add h2).add h3).congr ?_
    intro u _
    simp only [Pi.add_apply]
    ring
  have hneg : ConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun u : ℝ => -((qCut / (1 - t)) * ((u + 1 / 2) * (1 + 1 / u) ^ j - t))) :=
    (hsum.smul hcoef).neg
  exact ((concaveOn_const ((j : ℝ) + (1 - t) / 2) (convex_Ioi 0)).add hneg).congr
    (fun u _ => by simp [Ijt_fn, Pi.add_apply, sub_eq_add_neg])

end Concavity

section GeometricTail

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- For incomparable `x, y`, `b ≤ p`, hence `1 ≤ p / b`. -/
lemma one_le_ell_of_incomp {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    1 ≤ probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1) := by
  have hb_pos : 0 < prob P (fun f : LinExt P => rank f y = rank f x + 1) := prob_adj_pos h1 h2
  rw [one_le_div hb_pos, prob_adj_symm h1 h2]
  unfold probLt
  refine prob_mono fun f hf => ?_
  rw [← rank_lt_rank_iff]
  omega

/-- Adjacent ratio bound from Kahn-Saks log-concavity, no internal zeros, and `prob_diff_two_le`:
    for all `k : ℕ`, `b_{k+2} ≤ b_{k+1} * (1 + 1 / ℓ)`. -/
lemma prob_diff_succ_le_mul_r {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    ∀ k : ℕ,
      prob P (fun f : LinExt P => rank f y = rank f x + (k + 2)) ≤
        prob P (fun f : LinExt P => rank f y = rank f x + (k + 1)) *
          (1 + 1 / (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1))) := by
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  set r := 1 + 1 / ℓ
  have hb_pos : 0 < b := prob_adj_pos h1 h2
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le zero_lt_one (one_le_ell_of_incomp h1 h2)
  have hr_nonneg : 0 ≤ r := by positivity
  intro k
  induction k with
  | zero =>
    simpa [p, b, ℓ, r] using prob_diff_two_le h1 h2
  | succ k ih =>
    set bk := prob P (fun f : LinExt P => rank f y = rank f x + (k + 1))
    set bk1 := prob P (fun f : LinExt P => rank f y = rank f x + (k + 2))
    set bk2 := prob P (fun f : LinExt P => rank f y = rank f x + (k + 3))
    have hbk_nn : 0 ≤ bk := prob_nonneg _
    have hbk1_nn : 0 ≤ bk1 := prob_nonneg _
    have hbk2_nn : 0 ≤ bk2 := prob_nonneg _
    rcases eq_or_lt_of_le hbk1_nn with hzero | hpos1
    · -- If `b_{k+2} = 0`, no internal zeros forces `b_{k+3} = 0`.
      have hzero2 : bk2 = 0 := by
        rcases eq_or_lt_of_le hbk2_nn with h2z | h2p
        · exact h2z.symm
        · exfalso
          have hpos := KahnSaks.lem_kahn_saks_no_internal_zeros (x := x) (y := y)
            (j₁ := 1) (j₂ := k + 2) (j₃ := k + 3) (by omega) (by omega) (by omega) hb_pos h2p
          linarith
      rw [hzero2, ← hzero, zero_mul]
    · -- Since `b_{k+2} > 0` and `b_1 > 0`, `b_{k+1} > 0`.
      have hpos0 : 0 < bk := by
        by_cases hk0 : k = 0
        · subst hk0; exact hb_pos
        · exact KahnSaks.lem_kahn_saks_no_internal_zeros (x := x) (y := y)
            (j₁ := 1) (j₂ := k + 1) (j₃ := k + 2) (by omega) (by omega) (by omega) hb_pos hpos1
      have hlc : bk * bk2 ≤ bk1 ^ 2 := by
        have h := KahnSaks.lem_kahn_saks_logconcave hxy (j := k + 2) (by omega)
        simpa [bk, bk1, bk2, Nat.add_sub_cancel] using h
      have hmul : bk * bk2 ≤ bk * (bk1 * r) := by
        calc bk * bk2
            ≤ bk1 * bk1 := by simpa [sq] using hlc
          _ ≤ bk1 * (bk * r) := mul_le_mul_of_nonneg_left ih hbk1_nn
          _ = bk * (bk1 * r) := by ring
      exact le_of_mul_le_mul_left hmul hpos0

/-- Kahn-Saks geometric point bound: for all `k : ℕ`, `b_{k+1} ≤ b * r ^ k`. -/
lemma prob_diff_le_geom {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    ∀ k : ℕ,
      prob P (fun f : LinExt P => rank f y = rank f x + (k + 1)) ≤
        prob P (fun f : LinExt P => rank f y = rank f x + 1) *
          (1 + 1 / (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1))) ^ k := by
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set r := 1 + 1 / (p / b)
  have hℓ_pos : 0 < p / b := lt_of_lt_of_le zero_lt_one (one_le_ell_of_incomp h1 h2)
  have hr_nn : 0 ≤ r := by positivity
  intro k
  induction k with
  | zero => simp [b]
  | succ k ih =>
    calc prob P (fun f : LinExt P => rank f y = rank f x + (k + 1 + 1))
        ≤ prob P (fun f : LinExt P => rank f y = rank f x + (k + 1)) * r :=
            prob_diff_succ_le_mul_r h1 h2 k
      _ ≤ (b * r ^ k) * r := mul_le_mul_of_nonneg_right ih hr_nn
      _ = b * r ^ (k + 1) := by rw [pow_succ]; ring

/-- Cumulative tail bound: `Pr(rank y - rank x ≤ i) ≤ p * r ^ i` for all `i : ℕ`. -/
lemma prob_diff_le_tail {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    ∀ i : ℕ,
      prob P (fun f : LinExt P => (rank f y : ℤ) - (rank f x : ℤ) ≤ i) ≤
        probLt P y x *
          (1 + 1 / (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1))) ^ i := by
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  set r := 1 + 1 / ℓ
  have hp_pos : 0 < p := probLt_pos_of_incomp h2 h1
  have hb_pos : 0 < b := prob_adj_pos h1 h2
  have hp_add_b : p + b = p * r := by
    dsimp only [r, ℓ]; field_simp [hp_pos.ne', hb_pos.ne']
  intro i
  induction i with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, mul_one]
    have heq : (fun f : LinExt P => (rank f y : ℤ) - (rank f x : ℤ) ≤ 0) =
        (fun f : LinExt P => f.1 y < f.1 x) := by
      ext f
      have hne : rank f y ≠ rank f x := fun h => hxy ((rank_eq_rank_iff f y x).mp h).symm
      rw [← rank_lt_rank_iff]
      omega
    rw [heq]
    exact le_rfl
  | succ i ih =>
    have hunion : (fun f : LinExt P => (rank f y : ℤ) - (rank f x : ℤ) ≤ ((i + 1 : ℕ) : ℤ)) =
        (fun f : LinExt P => ((rank f y : ℤ) - (rank f x : ℤ) ≤ (i : ℤ)) ∨
          rank f y = rank f x + (i + 1)) := by
      ext f; omega
    have hdisj : ∀ f : LinExt P,
        ¬ (((rank f y : ℤ) - (rank f x : ℤ) ≤ (i : ℤ)) ∧ rank f y = rank f x + (i + 1)) := by
      intro f ⟨hA, hB⟩; omega
    rw [hunion, prob_disjoint_union hdisj]
    have hpt := prob_diff_le_geom h1 h2 i
    calc prob P (fun f : LinExt P => (rank f y : ℤ) - (rank f x : ℤ) ≤ (i : ℤ)) +
          prob P (fun f : LinExt P => rank f y = rank f x + (i + 1))
        ≤ p * r ^ i + b * r ^ i := add_le_add ih hpt
      _ = (p + b) * r ^ i := by ring
      _ = (p * r) * r ^ i := by rw [hp_add_b]
      _ = p * r ^ (i + 1) := by rw [pow_succ]; ring

/-- Positive-part upper bound (Eq. 3.2): `E[(j - D)_+] ≤ p * ℓ * r ^ j` for all `j : ℕ`. -/
lemma expect_sub_diff_pos_le {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    ∀ j : ℕ,
      expect P (fun f : LinExt P => max ((j : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0) ≤
        probLt P y x *
          (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) *
          (1 + 1 / (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1))) ^ j := by
  classical
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  set r := 1 + 1 / ℓ
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le zero_lt_one (one_le_ell_of_incomp h1 h2)
  have hℓr : ℓ + 1 = ℓ * r := by
    dsimp only [r]; field_simp [hℓ_pos.ne']
  intro j
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, pow_zero, mul_one]
    have heq : (fun f : LinExt P => max (-((rank f y : ℝ) - (rank f x : ℝ))) 0) =
        (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) := by
      ext f
      by_cases hle : rank f y ≤ rank f x
      · have hle_r : (rank f y : ℝ) ≤ (rank f x : ℝ) := by exact_mod_cast hle
        rw [Nat.cast_sub hle, max_eq_left (by linarith)]; ring
      · push Not at hle
        rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero, max_eq_right]
        have : (rank f x : ℝ) < (rank f y : ℝ) := by exact_mod_cast hle
        linarith
    rw [heq]
    exact expect_neg_diff_pos_le h1 h2
  | succ j ih =>
    have hpt : (fun f : LinExt P => max (((j + 1 : ℕ) : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0) =
        (fun f : LinExt P =>
          max ((j : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0 +
            if (rank f y : ℤ) - (rank f x : ℤ) ≤ (j : ℤ) then (1 : ℝ) else 0) := by
      ext f
      by_cases hle : (rank f y : ℤ) - (rank f x : ℤ) ≤ (j : ℤ)
      · have hr : (rank f y : ℝ) - (rank f x : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
        simp only [hle, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · have hgt : (j : ℤ) + 1 ≤ (rank f y : ℤ) - (rank f x : ℤ) := by omega
        have hr : (j : ℝ) + 1 ≤ (rank f y : ℝ) - (rank f x : ℝ) := by exact_mod_cast hgt
        simp only [hle, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_one]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hpt, expect_add, ← prob_eq_expect]
    have htail := prob_diff_le_tail h1 h2 j
    calc expect P (fun f : LinExt P => max ((j : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0) +
          prob P (fun f : LinExt P => (rank f y : ℤ) - (rank f x : ℤ) ≤ (j : ℤ))
        ≤ p * ℓ * r ^ j + p * r ^ j := add_le_add ih htail
      _ = p * (ℓ + 1) * r ^ j := by ring
      _ = p * (ℓ * r) * r ^ j := by rw [hℓr]
      _ = p * ℓ * r ^ (j + 1) := by rw [pow_succ]; ring

/-- Spacing lower bound `d ≥ j - p * ℓ * r ^ j` (Eq. 3.2). -/
lemma expRank_sub_ge_Lj_raw {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (j : ℕ) :
    (j : ℝ) - probLt P y x *
        (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) *
        (1 + 1 / (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1))) ^ j ≤
      expRank P y - expRank P x := by
  have h1' : (j : ℝ) - (expRank P y - expRank P x) ≤
      expect P (fun f : LinExt P => max ((j : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0) := by
    have hlhs : (j : ℝ) - (expRank P y - expRank P x) =
        expect P (fun f : LinExt P => (j : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) := by
      unfold expRank
      rw [expect_sub, expect_sub, expect_const]
    rw [hlhs]
    exact expect_mono fun f => le_max_left ((j : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0
  have h2' := expect_sub_diff_pos_le h1 h2 j
  linarith

/-- Under `p ≤ qCut`, `L_j(ℓ) ≤ h_y - h_x` for all `j ≥ 1`. -/
lemma expRank_sub_ge_Lj {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hp : probLt P y x ≤ qCut) {j : ℕ} (hj : 1 ≤ j) :
    Lk_fn j (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) ≤
      expRank P y - expRank P x := by
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  have hℓ : 0 < ℓ := lt_of_lt_of_le zero_lt_one (one_le_ell_of_incomp h1 h2)
  have hraw : (j : ℝ) - p * ℓ * (1 + 1 / ℓ) ^ j ≤ expRank P y - expRank P x :=
    expRank_sub_ge_Lj_raw h1 h2 j
  have hnn : 0 ≤ ℓ * (1 + 1 / ℓ) ^ j := by positivity
  have hmon : p * ℓ * (1 + 1 / ℓ) ^ j ≤ qCut * ℓ * (1 + 1 / ℓ) ^ j := by
    rw [mul_assoc p, mul_assoc qCut]
    exact mul_le_mul_of_nonneg_right hp hnn
  have hj0 : j ≠ 0 := by omega
  simp only [Lk_fn, hj0, ↓reduceIte]
  linarith

/-- Double-swap injection proving `b_2 ≤ b_1 + b_3` for any incomparable pair `x, y`. -/
lemma prob_diff_two_le_sum {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    prob P (fun f : LinExt P => rank f y = rank f x + 2) ≤
      prob P (fun f : LinExt P => rank f y = rank f x + 1) +
        prob P (fun f : LinExt P => rank f y = rank f x + 3) := by
  classical
  let E₁ : Finset (LinExt P) := Finset.univ.filter fun f => rank f y = rank f x + 1
  let E₂ : Finset (LinExt P) := Finset.univ.filter fun f => rank f y = rank f x + 2
  let E₃ : Finset (LinExt P) := Finset.univ.filter fun f => rank f y = rank f x + 3
  let S₁ : Finset (LinExt P) := Finset.univ.filter fun f =>
    rank f y = rank f x + 2 ∧ ∃ z : P, rank f z = rank f x + 1 ∧ ¬ x ≤ z
  let S₂ : Finset (LinExt P) := Finset.univ.filter fun f =>
    rank f y = rank f x + 2 ∧ ∃ z : P, rank f z = rank f x + 1 ∧ x ≤ z
  -- Helper: unique element at rank `rank f x + 1` whenever `rank f y = rank f x + 2`.
  have hex_mid : ∀ f : LinExt P, rank f y = rank f x + 2 →
      ∃ z : P, rank f z = rank f x + 1 := fun f hf => by
    have hlt : (f.1 x).val + 1 < Fintype.card P := by
      have := rank_le_card f y; unfold rank at *; omega
    refine ⟨f.1.symm ⟨(f.1 x).val + 1, hlt⟩, ?_⟩
    simp [rank]
  -- Helper: any element strictly between `x` and `y` in `f` is incomparable with `x` (if `¬ x ≤ z`)
  -- or incomparable with `y` (if `x ≤ z`).
  have hnot_le_of_rank_lt : ∀ (f : LinExt P) {u v : P}, rank f u < rank f v → ¬ v ≤ u := by
    intro f u v hlt hvu
    rcases lt_or_eq_of_le hvu with hlt' | rfl
    · have := rank_strictMono f hlt'; omega
    · omega
  -- `E₂ = S₁ ∪ S₂` and `Disjoint S₁ S₂`.
  have hE2_eq : E₂ = S₁ ∪ S₂ := by
    ext f
    simp only [E₂, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hf
      obtain ⟨z, hz⟩ := hex_mid f hf
      by_cases hxz : x ≤ z
      · exact Or.inr ⟨hf, z, hz, hxz⟩
      · exact Or.inl ⟨hf, z, hz, hxz⟩
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
    obtain ⟨_, z₁, hz₁, hnot⟩ := hf1
    obtain ⟨_, z₂, hz₂, hle⟩ := hf2
    have hzeq : z₁ = z₂ := (rank_eq_rank_iff f z₁ z₂).mp (by omega)
    exact hnot (hzeq ▸ hle)
  -- Map `φ₁ : S₁ → E₁` swaps `x` with its immediate successor `z`.
  let φ₁ : LinExt P → LinExt P := fun f =>
    if h : ∃ z : P, rank f z = rank f x + 1 ∧ ¬ x ≤ z ∧ ¬ z ≤ x then
      swapAdjacent f (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2
        (Classical.choose_spec h).1
    else f
  -- Map `φ₂ : S₂ → E₁` swaps `y` with its immediate predecessor `z`.
  let φ₂ : LinExt P → LinExt P := fun f =>
    if h : ∃ z : P, rank f y = rank f z + 1 ∧ ¬ z ≤ y ∧ ¬ y ≤ z then
      swapAdjacent f (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2
        (Classical.choose_spec h).1
    else f
  have hφ1_spec : ∀ f ∈ S₁, ∃ z : P, rank f z = rank f x + 1 ∧ ¬ x ≤ z ∧ ¬ z ≤ x ∧
      (∀ w, (φ₁ f).1 w = f.1 (Equiv.swap x z w)) := by
    intro f hf
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨_, z, hz, hnxz⟩ := hf
    have hnzx : ¬ z ≤ x := hnot_le_of_rank_lt f (by omega)
    have hex : ∃ z' : P, rank f z' = rank f x + 1 ∧ ¬ x ≤ z' ∧ ¬ z' ≤ x := ⟨z, hz, hnxz, hnzx⟩
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1,
      (Classical.choose_spec hex).2.2, fun w => ?_⟩
    dsimp only [φ₁]
    simp only [hex, ↓reduceDIte]
    exact swapAdjacent_apply f _ _ _ w
  have hφ2_spec : ∀ f ∈ S₂, ∃ z : P, rank f y = rank f z + 1 ∧ ¬ z ≤ y ∧ ¬ y ≤ z ∧
      (∀ w, (φ₂ f).1 w = f.1 (Equiv.swap z y w)) := by
    intro f hf
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨hf2, z, hz, hxz⟩ := hf
    have hnzy : ¬ z ≤ y := fun hzy => h1 (le_trans hxz hzy)
    have hnyz : ¬ y ≤ z := hnot_le_of_rank_lt f (by omega)
    have hex : ∃ z' : P, rank f y = rank f z' + 1 ∧ ¬ z' ≤ y ∧ ¬ y ≤ z' :=
      ⟨z, by omega, hnzy, hnyz⟩
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1,
      (Classical.choose_spec hex).2.2, fun w => ?_⟩
    dsimp only [φ₂]
    simp only [hex, ↓reduceDIte]
    exact swapAdjacent_apply f _ _ _ w
  -- `φ₁` maps `S₁` into `E₁` and is injective on `S₁`.
  have hφ1_mem : ∀ f ∈ S₁, φ₁ f ∈ E₁ := by
    intro f hf
    obtain ⟨z, hz, hnxz, _, happ⟩ := hφ1_spec f hf
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hzy : z ≠ y := fun h => by subst h; omega
    have hxy : x ≠ y := fun h => h1 (le_of_eq h)
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold rank
    rw [happ y, happ x, Equiv.swap_apply_of_ne_of_ne hxy.symm hzy.symm, Equiv.swap_apply_left]
    unfold rank at hz hf
    omega
  have hφ1_inj : Set.InjOn φ₁ (S₁ : Set (LinExt P)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨z₁, hz₁, _, _, happ₁⟩ := hφ1_spec f₁ hf₁
    obtain ⟨z₂, hz₂, _, _, happ₂⟩ := hφ1_spec f₂ hf₂
    have hrx : rank (φ₁ f₁) x = rank (φ₁ f₂) x := by rw [heq]
    have hz1_rank : rank (φ₁ f₁) z₁ + 1 = rank (φ₁ f₁) x := by
      unfold rank at hz₁ ⊢
      rw [happ₁ z₁, happ₁ x, Equiv.swap_apply_right, Equiv.swap_apply_left]; omega
    have hz2_rank : rank (φ₁ f₂) z₂ + 1 = rank (φ₁ f₂) x := by
      unfold rank at hz₂ ⊢
      rw [happ₂ z₂, happ₂ x, Equiv.swap_apply_right, Equiv.swap_apply_left]; omega
    have hzeq : z₁ = z₂ := by
      apply (rank_eq_rank_iff (φ₁ f₁) z₁ z₂).mp
      rw [heq] at hz1_rank ⊢
      omega
    subst hzeq
    apply Subtype.ext; apply Equiv.ext; intro w
    have hsw := congrArg (fun g : LinExt P => g.1 (Equiv.swap x z₁ w)) heq
    rw [happ₁, happ₂, Equiv.swap_apply_self] at hsw
    exact hsw
  -- `φ₂` maps `S₂` into `E₁` and is injective on `S₂`.
  have hφ2_mem : ∀ f ∈ S₂, φ₂ f ∈ E₁ := by
    intro f hf
    obtain ⟨z, hz, _, _, happ⟩ := hφ2_spec f hf
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hzx : z ≠ x := fun h => by subst h; omega
    have hxy : x ≠ y := fun h => h1 (le_of_eq h)
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold rank
    rw [happ y, happ x, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hzx.symm hxy]
    unfold rank at hz hf
    omega
  have hφ2_inj : Set.InjOn φ₂ (S₂ : Set (LinExt P)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨z₁, hz₁, _, _, happ₁⟩ := hφ2_spec f₁ hf₁
    obtain ⟨z₂, hz₂, _, _, happ₂⟩ := hφ2_spec f₂ hf₂
    have hz1_rank : rank (φ₂ f₁) z₁ = rank (φ₂ f₁) y + 1 := by
      unfold rank at hz₁ ⊢
      rw [happ₁ z₁, happ₁ y, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    have hz2_rank : rank (φ₂ f₂) z₂ = rank (φ₂ f₂) y + 1 := by
      unfold rank at hz₂ ⊢
      rw [happ₂ z₂, happ₂ y, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    have hzeq : z₁ = z₂ := by
      apply (rank_eq_rank_iff (φ₂ f₁) z₁ z₂).mp
      rw [heq] at hz1_rank ⊢
      omega
    subst hzeq
    apply Subtype.ext; apply Equiv.ext; intro w
    have hsw := congrArg (fun g : LinExt P => g.1 (Equiv.swap z₁ y w)) heq
    rw [happ₁, happ₂, Equiv.swap_apply_self] at hsw
    exact hsw
  -- Intersection `I = φ₁(S₁) ∩ φ₂(S₂)` injects into `E₃` by simultaneous swap `(u, x)` and `(y, v)`.
  let I : Finset (LinExt P) := S₁.image φ₁ ∩ S₂.image φ₂
  have hI_prop : ∀ g ∈ I, rank g y = rank g x + 1 ∧
      (∃ u : P, rank g x = rank g u + 1 ∧ ¬ u ≤ x ∧ ¬ x ≤ u) ∧
      (∃ v : P, rank g v = rank g y + 1 ∧ ¬ y ≤ v ∧ ¬ v ≤ y) := by
    intro g hg
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hg
    obtain ⟨⟨f₁, hf₁, rfl⟩, ⟨f₂, hf₂, heq⟩⟩ := hg
    have hgE1 : φ₁ f₁ ∈ E₁ := hφ1_mem f₁ hf₁
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at hgE1
    obtain ⟨u, hu, hnxu, hnux, happ₁⟩ := hφ1_spec f₁ hf₁
    obtain ⟨v, hv, hnvy, hnyv, happ₂⟩ := hφ2_spec f₂ hf₂
    refine ⟨hgE1, ⟨u, ?_, hnux, hnxu⟩, ⟨v, ?_, hnyv, hnvy⟩⟩
    · unfold rank at hu ⊢
      rw [happ₁ x, happ₁ u, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    · rw [← heq]
      unfold rank at hv ⊢
      rw [happ₂ v, happ₂ y, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  let ψ : LinExt P → LinExt P := fun g =>
    if h : rank g y = rank g x + 1 ∧
        (∃ u : P, rank g x = rank g u + 1 ∧ ¬ u ≤ x ∧ ¬ x ≤ u) ∧
        (∃ v : P, rank g v = rank g y + 1 ∧ ¬ y ≤ v ∧ ¬ v ≤ y) then
      let u := Classical.choose h.2.1
      let hu := Classical.choose_spec h.2.1
      let v := Classical.choose h.2.2
      let hv := Classical.choose_spec h.2.2
      let g' := swapAdjacent g hu.2.1 hu.2.2 hu.1
      have hvy' : rank g' v = rank g' y + 1 := by
        have hxy1 : rank g y = rank g x + 1 := h.1
        have hu1 : rank g x = rank g u + 1 := hu.1
        have hv1 : rank g v = rank g y + 1 := hv.1
        have hvu : v ≠ u := fun h' => by have := congrArg (rank g) h'; omega
        have hvx : v ≠ x := fun h' => by have := congrArg (rank g) h'; omega
        have hyu : y ≠ u := fun h' => by have := congrArg (rank g) h'; omega
        have hyx : y ≠ x := fun h' => by have := congrArg (rank g) h'; omega
        have h1' : (g'.1 v) = g.1 v := by
          dsimp only [g']; rw [swapAdjacent_apply, Equiv.swap_apply_of_ne_of_ne hvu hvx]
        have h2' : (g'.1 y) = g.1 y := by
          dsimp only [g']; rw [swapAdjacent_apply, Equiv.swap_apply_of_ne_of_ne hyu hyx]
        unfold rank; rw [h1', h2']; exact hv.1
      swapAdjacent g' hv.2.1 hv.2.2 hvy'
    else g
  have hψ_spec : ∀ g ∈ I, ∃ u v : P,
      rank g x = rank g u + 1 ∧ rank g v = rank g y + 1 ∧
      rank (ψ g) y = rank (ψ g) x + 3 ∧
      rank (ψ g) u = rank (ψ g) x + 1 ∧
      rank (ψ g) v + 1 = rank (ψ g) y ∧
      (∀ w, (ψ g).1 w = g.1 (Equiv.swap u x (Equiv.swap y v w))) := by
    intro g hg
    have h := hI_prop g hg
    let u := Classical.choose h.2.1
    let hu := Classical.choose_spec h.2.1
    let v := Classical.choose h.2.2
    let hv := Classical.choose_spec h.2.2
    have hxy1 : rank g y = rank g x + 1 := h.1
    have hu1 : rank g x = rank g u + 1 := hu.1
    have hv1 : rank g v = rank g y + 1 := hv.1
    have hux : u ≠ x := fun h' => by have := congrArg (rank g) h'; omega
    have huy : u ≠ y := fun h' => by have := congrArg (rank g) h'; omega
    have huv : u ≠ v := fun h' => by have := congrArg (rank g) h'; omega
    have hxy : x ≠ y := fun h' => by have := congrArg (rank g) h'; omega
    have hxv : x ≠ v := fun h' => by have := congrArg (rank g) h'; omega
    have hyv : y ≠ v := fun h' => by have := congrArg (rank g) h'; omega
    have happ : ∀ w, (ψ g).1 w = g.1 (Equiv.swap u x (Equiv.swap y v w)) := by
      intro w
      dsimp only [ψ]
      rw [dite_eq_left_of_eq_true (eq_true h)]
      rw [swapAdjacent_apply, swapAdjacent_apply]
    have hgy : (ψ g).1 y = g.1 v := by
      rw [happ y, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv.symm hxv.symm]
    have hgx : (ψ g).1 x = g.1 u := by
      rw [happ x, Equiv.swap_apply_of_ne_of_ne hxy hxv, Equiv.swap_apply_right]
    have hgu : (ψ g).1 u = g.1 x := by
      rw [happ u, Equiv.swap_apply_of_ne_of_ne huy huv, Equiv.swap_apply_left]
    have hgv : (ψ g).1 v = g.1 y := by
      rw [happ v, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne huy.symm hxy.symm]
    refine ⟨u, v, hu1, hv1, ?_, ?_, ?_, happ⟩
    · have : rank (ψ g) y = rank g v := by unfold rank; rw [hgy]
      have : rank (ψ g) x = rank g u := by unfold rank; rw [hgx]
      omega
    · have : rank (ψ g) u = rank g x := by unfold rank; rw [hgu]
      have : rank (ψ g) x = rank g u := by unfold rank; rw [hgx]
      omega
    · have : rank (ψ g) v = rank g y := by unfold rank; rw [hgv]
      have : rank (ψ g) y = rank g v := by unfold rank; rw [hgy]
      omega
  have hψ_mem : ∀ g ∈ I, ψ g ∈ E₃ := by
    intro g hg
    obtain ⟨_, _, _, _, h3, _, _, _⟩ := hψ_spec g hg
    simp [E₃, h3]
  have hψ_inj : Set.InjOn ψ (I : Set (LinExt P)) := by
    intro g₁ hg₁ g₂ hg₂ heq
    obtain ⟨u₁, v₁, _, _, _, hu₁, hv₁, happ₁⟩ := hψ_spec g₁ hg₁
    obtain ⟨u₂, v₂, _, _, _, hu₂, hv₂, happ₂⟩ := hψ_spec g₂ hg₂
    have hueq : u₁ = u₂ := by
      apply (rank_eq_rank_iff (ψ g₁) u₁ u₂).mp
      rw [heq] at hu₁ ⊢; omega
    have hveq : v₁ = v₂ := by
      apply (rank_eq_rank_iff (ψ g₁) v₁ v₂).mp
      rw [heq] at hv₁ ⊢; omega
    subst hueq; subst hveq
    apply Subtype.ext; apply Equiv.ext; intro w
    have hsw := congrArg (fun g : LinExt P => g.1 (Equiv.swap y v₁ (Equiv.swap u₁ x w))) heq
    rw [happ₁, happ₂] at hsw
    have hdisj_comm : Equiv.swap u₁ x (Equiv.swap y v₁ (Equiv.swap y v₁ (Equiv.swap u₁ x w))) = w := by
      rw [Equiv.swap_apply_self, Equiv.swap_apply_self]
    rw [hdisj_comm] at hsw
    exact hsw
  -- Combine cardinalities via inclusion-exclusion.
  have hcard : E₂.card ≤ E₁.card + E₃.card := by
    have h1c : E₂.card = S₁.card + S₂.card := by
      rw [hE2_eq, Finset.card_union_of_disjoint hS_disj]
    have h2c : S₁.card = (S₁.image φ₁).card := (Finset.card_image_of_injOn hφ1_inj).symm
    have h3c : S₂.card = (S₂.image φ₂).card := (Finset.card_image_of_injOn hφ2_inj).symm
    have h4c : (S₁.image φ₁ ∪ S₂.image φ₂).card ≤ E₁.card := by
      refine Finset.card_le_card ?_
      intro g hg
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hg
      rcases hg with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
      · exact hφ1_mem f hf
      · exact hφ2_mem f hf
    have h5c : I.card ≤ E₃.card := by
      rw [← Finset.card_image_of_injOn hψ_inj]
      refine Finset.card_le_card ?_
      intro g hg
      rw [Finset.mem_image] at hg
      obtain ⟨f, hf, rfl⟩ := hg
      exact hψ_mem f hf
    have hie := Finset.card_union_add_card_inter (S₁.image φ₁) (S₂.image φ₂)
    change (S₁.image φ₁ ∪ S₂.image φ₂).card + I.card = (S₁.image φ₁).card + (S₂.image φ₂).card at hie
    omega
  rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (linExtCard_pos_real P))
  exact_mod_cast hcard

/-- Spacing lower bound `d ≥ 5/2 - p * (ℓ + 5/2 + 2 / ℓ)` (Eq. 3.3). -/
lemma expRank_sub_ge_L0_raw {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    5 / 2 - probLt P y x *
        (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1) + 5 / 2 +
          2 / (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1))) ≤
      expRank P y - expRank P x := by
  classical
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set b₂ := prob P (fun f : LinExt P => rank f y = rank f x + 2)
  set b₃ := prob P (fun f : LinExt P => rank f y = rank f x + 3)
  set ℓ := p / b
  have hp_pos : 0 < p := probLt_pos_of_incomp h2 h1
  have hb_pos : 0 < b := prob_adj_pos h1 h2
  -- First show `b + b₂ + b₃ ≤ 1 - p`.
  have hsum123 : b + b₂ + b₃ ≤ 1 - p := by
    have hpxy : probLt P x y = 1 - p := by
      have := probLt_add_probLt_symm (P := P) hxy; linarith
    rw [← hpxy]
    have hd12 : ∀ f : LinExt P, ¬ (rank f y = rank f x + 1 ∧ rank f y = rank f x + 2) := by
      intro f ⟨a, c⟩; omega
    have hd123 : ∀ f : LinExt P,
        ¬ ((rank f y = rank f x + 1 ∨ rank f y = rank f x + 2) ∧ rank f y = rank f x + 3) := by
      intro f ⟨a, c⟩; rcases a with a | a <;> omega
    rw [← prob_disjoint_union hd12, ← prob_disjoint_union hd123]
    unfold probLt
    refine prob_mono fun f hf => ?_
    rw [← rank_lt_rank_iff]
    rcases hf with (h' | h') | h' <;> omega
  have hb2_le : b₂ ≤ (1 - p) / 2 := by
    have hsw := prob_diff_two_le_sum h1 h2
    linarith
  -- Lower bound `E[(D)_+] ≥ 3 * (1 - p) - 2 * b - b₂`.
  have hpos_ge : 3 * (1 - p) - 2 * b - b₂ ≤
      expect P (fun f : LinExt P => ((rank f y - rank f x : ℕ) : ℝ)) := by
    have hpxy : probLt P x y = 1 - p := by
      have := probLt_add_probLt_symm (P := P) hxy; linarith
    have hlhs : 3 * (1 - p) - 2 * b - b₂ =
        expect P (fun f : LinExt P =>
          3 * (if f.1 x < f.1 y then (1 : ℝ) else 0) -
          2 * (if rank f y = rank f x + 1 then (1 : ℝ) else 0) -
          (if rank f y = rank f x + 2 then (1 : ℝ) else 0)) := by
      rw [← hpxy]
      unfold probLt b b₂
      rw [prob_eq_expect, prob_eq_expect, prob_eq_expect]
      rw [expect_sub, expect_sub, expect_mul_left, expect_mul_left]
    rw [hlhs]
    refine expect_mono fun f => ?_
    by_cases hlt : f.1 x < f.1 y
    · have hrlt : rank f x < rank f y := (rank_lt_rank_iff f x y).mpr hlt
      by_cases h1' : rank f y = rank f x + 1
      · have hsub : rank f y - rank f x = 1 := by omega
        rw [hsub]
        simp only [hlt, h1', ↓reduceIte]
        norm_num
      · by_cases h2' : rank f y = rank f x + 2
        · have hsub : rank f y - rank f x = 2 := by omega
          rw [hsub]
          simp only [hlt, h2', ↓reduceIte]
          norm_num
        · simp only [hlt, h1', h2', ↓reduceIte, mul_one, mul_zero, sub_zero]
          have hge3 : 3 ≤ rank f y - rank f x := by omega
          have : (3 : ℝ) ≤ ((rank f y - rank f x : ℕ) : ℝ) := by exact_mod_cast hge3
          linarith
    · have hrge : rank f y ≤ rank f x := by
        rw [← not_lt, rank_lt_rank_iff]; exact hlt
      have h1' : ¬ rank f y = rank f x + 1 := by omega
      have h2' : ¬ rank f y = rank f x + 2 := by omega
      simp only [hlt, h1', h2', ↓reduceIte, mul_zero, sub_zero]
      exact Nat.cast_nonneg _
  -- Split `d = E[(D)_+] - E[(-D)_+]`.
  have hsplit : expRank P y - expRank P x =
      expect P (fun f : LinExt P => ((rank f y - rank f x : ℕ) : ℝ)) -
      expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) := by
    unfold expRank
    rw [← expect_sub, ← expect_sub]
    congr 1; ext f
    by_cases hle : rank f x ≤ rank f y
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, sub_zero, Nat.cast_sub hle]
    · push Not at hle
      rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero, zero_sub, Nat.cast_sub hle.le]
      ring
  have hneg_le : expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) ≤ p * ℓ :=
    expect_neg_diff_pos_le h1 h2
  have hb_eq : b = p / ℓ := by dsimp only [ℓ]; field_simp [hp_pos.ne', hb_pos.ne']
  have halg : 5 / 2 - p * (ℓ + 5 / 2 + 2 / ℓ) = (5 / 2) * (1 - p) - 2 * b - p * ℓ := by
    rw [hb_eq]; ring
  linarith

/-- Under `p ≤ qCut`, `L_0(ℓ) ≤ h_y - h_x`. -/
lemma expRank_sub_ge_L0 {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ qCut) :
    L0_fn (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) ≤
      expRank P y - expRank P x := by
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  have hℓ : 0 < ℓ := lt_of_lt_of_le zero_lt_one (one_le_ell_of_incomp h1 h2)
  have hraw : 5 / 2 - p * (ℓ + 5 / 2 + 2 / ℓ) ≤ expRank P y - expRank P x :=
    expRank_sub_ge_L0_raw h1 h2
  have hnn : 0 ≤ ℓ + 5 / 2 + 2 / ℓ := by positivity
  have hmon : p * (ℓ + 5 / 2 + 2 / ℓ) ≤ qCut * (ℓ + 5 / 2 + 2 / ℓ) :=
    mul_le_mul_of_nonneg_right hp hnn
  unfold L0_fn
  linarith

/-- Unified `Lk_fn k` lower bound for all `k : ℕ` (both `k = 0` and `k ≥ 1`). -/
lemma expRank_sub_ge_Lk {x y : P} (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (hp : probLt P y x ≤ qCut) (k : ℕ) :
    Lk_fn k (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) ≤
      expRank P y - expRank P x := by
  by_cases hk : k = 0
  · subst hk; simpa [Lk_fn] using expRank_sub_ge_L0 h1 h2 hp
  · exact expRank_sub_ge_Lj h1 h2 hp (by omega)

end GeometricTail

section WaitingTimeInequality

/-- Loss function `Φ_t(z) = (1 - t) * z + max (-z) 0`. -/
private def phiLoss (t z : ℝ) : ℝ :=
  (1 - t) * z + max (-z) 0

private lemma phiLoss_of_nonneg {t z : ℝ} (hz : 0 ≤ z) : phiLoss t z = (1 - t) * z := by
  unfold phiLoss
  rw [max_eq_right (by linarith), add_zero]

private lemma phiLoss_of_nonpos {t z : ℝ} (hz : z ≤ 0) : phiLoss t z = t * (-z) := by
  unfold phiLoss
  rw [max_eq_left (by linarith)]
  ring

private lemma sum_half_range (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1 / 2) = (K : ℝ) ^ 2 / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Purely discrete quadratic lower bound on consecutive half-integers:
    `∑_{k=0}^{J-1} Φ_t(m + k + 1/2) ≥ (1 - t) * t * J^2 / 2` for every `t ∈ [0, 1]` and `m : ℤ`. -/
private lemma sum_phiLoss_consecutive {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℤ) (J : ℕ) :
    (1 - t) * t * (J : ℝ) ^ 2 / 2 ≤
      ∑ k : Fin J, phiLoss t (((m + (k.val : ℤ) : ℤ) : ℝ) + 1 / 2) := by
  have hθ0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hθ1 : 1 - t ≤ 1 := by linarith
  by_cases hm0 : 0 ≤ m
  · -- All terms are positive: `m + k + 1/2 ≥ k + 1/2`.
    have hge : ∑ k : Fin J, (1 - t) * ((k.val : ℝ) + 1 / 2) ≤
        ∑ k : Fin J, phiLoss t (((m + (k.val : ℤ) : ℤ) : ℝ) + 1 / 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hm_r : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      have hz : 0 ≤ ((m + (k.val : ℤ) : ℤ) : ℝ) + 1 / 2 := by push_cast; positivity
      rw [phiLoss_of_nonneg hz]
      push_cast
      nlinarith
    have hsum : ∑ k : Fin J, (1 - t) * ((k.val : ℝ) + 1 / 2) = (1 - t) * (J : ℝ) ^ 2 / 2 := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ) + 1 / 2) J,
        sum_half_range]
      ring
    have hstep : (1 - t) * t * (J : ℝ) ^ 2 / 2 ≤ (1 - t) * (J : ℝ) ^ 2 / 2 := by
      have : 0 ≤ (1 - t) * (1 - t) := mul_nonneg hθ0 hθ0
      nlinarith [sq_nonneg (J : ℝ)]
    linarith
  · push Not at hm0
    by_cases hmJ : m + (J : ℤ) ≤ 0
    · -- All terms are negative: `-(m + k + 1/2) ≥ (J - 1 - k) + 1/2`.
      have hge : ∑ k : Fin J, t * (((J - 1 - k.val : ℕ) : ℝ) + 1 / 2) ≤
          ∑ k : Fin J, phiLoss t (((m + (k.val : ℤ) : ℤ) : ℝ) + 1 / 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hle1 : m + (k.val : ℤ) ≤ -((J - 1 - k.val : ℕ) : ℤ) - 1 := by omega
        have hle1_r : ((m + (k.val : ℤ) : ℤ) : ℝ) ≤ -(((J - 1 - k.val : ℕ) : ℝ)) - 1 := by
          exact_mod_cast hle1
        have hz : ((m + (k.val : ℤ) : ℤ) : ℝ) + 1 / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (J - 1 - k.val)]
        rw [phiLoss_of_nonpos hz]
        nlinarith
      have hsum : ∑ k : Fin J, t * (((J - 1 - k.val : ℕ) : ℝ) + 1 / 2) = t * (J : ℝ) ^ 2 / 2 := by
        rw [← Finset.mul_sum]
        have hrev : ∑ k : Fin J, (((J - 1 - k.val : ℕ) : ℝ) + 1 / 2) =
            ∑ k : Fin J, ((k.val : ℝ) + 1 / 2) := by
          refine Fintype.sum_equiv (finRev J) _ _ fun k => ?_
          simp [finRev]
        rw [hrev, Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ) + 1 / 2) J, sum_half_range]
        ring
      have hstep : (1 - t) * t * (J : ℝ) ^ 2 / 2 ≤ t * (J : ℝ) ^ 2 / 2 := by
        have h1' : (1 - t) * t ≤ t := by nlinarith
        nlinarith [sq_nonneg (J : ℝ)]
      linarith
    · -- Crossing zero: `m = -K` with `0 < K < J`.
      push Not at hmJ
      let K : ℕ := (-m).toNat
      have hK_eq : (K : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hK_lt : K < J := by omega
      have hm_eq : m = -(K : ℤ) := by omega
      -- Split `∑_{k ∈ range J}` into `range K` and `range (J - K)`.
      have hsplit : ∑ k : Fin J, phiLoss t (((m + (k.val : ℤ) : ℤ) : ℝ) + 1 / 2) =
          (∑ k ∈ Finset.range K, phiLoss t (((m + (k : ℤ) : ℤ) : ℝ) + 1 / 2)) +
          (∑ r ∈ Finset.range (J - K), phiLoss t (((m + ((K + r : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2)) := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => phiLoss t (((m + (k : ℤ) : ℤ) : ℝ) + 1 / 2)) J]
        have hJ : J = K + (J - K) := by omega
        conv_lhs => rw [hJ]
        exact Finset.sum_range_add _ K (J - K)
      have hleft : ∑ k ∈ Finset.range K, phiLoss t (((m + (k : ℤ) : ℤ) : ℝ) + 1 / 2) =
          t * (K : ℝ) ^ 2 / 2 := by
        have hpt : ∀ k ∈ Finset.range K,
            phiLoss t (((m + (k : ℤ) : ℤ) : ℝ) + 1 / 2) =
              t * (((K - 1 - k : ℕ) : ℝ) + 1 / 2) := by
          intro k hk
          rw [Finset.mem_range] at hk
          have hsub : m + (k : ℤ) = -(((K - 1 - k : ℕ) : ℤ)) - 1 := by omega
          have hsub_r : ((m + (k : ℤ) : ℤ) : ℝ) = -(((K - 1 - k : ℕ) : ℝ)) - 1 := by
            exact_mod_cast hsub
          rw [hsub_r, phiLoss_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) (K - 1 - k)])]
          ring
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
        have hrev : ∑ k ∈ Finset.range K, (((K - 1 - k : ℕ) : ℝ) + 1 / 2) =
            ∑ k ∈ Finset.range K, ((k : ℝ) + 1 / 2) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (((K - 1 - k : ℕ) : ℝ) + 1 / 2)) K,
            ← Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1 / 2)) K]
          refine Fintype.sum_equiv (finRev K) _ _ fun k => ?_
          simp [finRev]
        rw [hrev, sum_half_range]; ring
      have hright : ∑ r ∈ Finset.range (J - K),
            phiLoss t (((m + ((K + r : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2) =
          (1 - t) * ((J - K : ℕ) : ℝ) ^ 2 / 2 := by
        have hpt : ∀ r ∈ Finset.range (J - K),
            phiLoss t (((m + ((K + r : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2) =
              (1 - t) * ((r : ℝ) + 1 / 2) := by
          intro r _
          have hadd : m + ((K + r : ℕ) : ℤ) = (r : ℤ) := by omega
          rw [hadd]
          push_cast
          exact phiLoss_of_nonneg (by positivity)
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, sum_half_range]; ring
      rw [hsplit, hleft, hright, Nat.cast_sub hK_lt.le]
      have hsq : 0 ≤ ((K : ℝ) - (1 - t) * (J : ℝ)) ^ 2 := sq_nonneg _
      nlinarith

/-- **Lemma 3.1 (Two-sided waiting-time gap inequality)** (Eq. 3.4):
    for any incomparable `x, y`, `t ∈ (0, 1/2]`, `j ≥ 1`, and `p ≤ qCut`,
    `t * max(w_x, w_y) + I_{j, t}(ℓ) ≤ h_y - h_x`. -/
theorem lem_wait_ineq {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ qCut)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) {j : ℕ} (hj : 1 ≤ j) :
    t * max (waitTime P x) (waitTime P y) +
      Ijt_fn j t (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) ≤
      expRank P y - expRank P x := by
  classical
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  set r := 1 + 1 / ℓ
  set θ := 1 - t
  set h := (j : ℝ) + 1 / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have ht_le1 : t ≤ 1 := by linarith
  have hℓ_ge1 : 1 ≤ ℓ := one_le_ell_of_incomp h1 h2
  have hr_ge1 : 1 ≤ r := by
    have : 0 < 1 / ℓ := by positivity
    linarith
  -- Step 1: Upper bound on `E[Φ_t(D - h)]`.
  have hupper : expect P (fun f : LinExt P => phiLoss t (((rank f y : ℝ) - (rank f x : ℝ)) - h)) ≤
      θ * ((expRank P y - expRank P x) - h) + p * (ℓ + 1 / 2) * r ^ j := by
    have hdecomp : (fun f : LinExt P => phiLoss t (((rank f y : ℝ) - (rank f x : ℝ)) - h)) =
        (fun f : LinExt P =>
          θ * (((rank f y : ℝ) - (rank f x : ℝ)) - h) +
          (max ((j : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0 +
            (1 / 2 : ℝ) * (if (rank f y : ℤ) - (rank f x : ℤ) ≤ (j : ℤ) then (1 : ℝ) else 0))) := by
      ext f
      unfold phiLoss
      congr 1
      by_cases hle : (rank f y : ℤ) - (rank f x : ℤ) ≤ (j : ℤ)
      · have hr' : (rank f y : ℝ) - (rank f x : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
        simp only [hle, ↓reduceIte, mul_one, h]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · have hgt : (j : ℤ) + 1 ≤ (rank f y : ℤ) - (rank f x : ℤ) := by omega
        have hr' : (j : ℝ) + 1 ≤ (rank f y : ℝ) - (rank f x : ℝ) := by exact_mod_cast hgt
        simp only [hle, ↓reduceIte, mul_zero, add_zero, h]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hdecomp, expect_add, expect_add, expect_mul_left, expect_mul_left, ← prob_eq_expect]
    have hmean : expect P (fun f : LinExt P => ((rank f y : ℝ) - (rank f x : ℝ)) - h) =
        (expRank P y - expRank P x) - h := by
      unfold expRank
      rw [expect_sub, expect_sub, expect_const]
    rw [hmean]
    have hE1 : expect P (fun f : LinExt P => max ((j : ℝ) - ((rank f y : ℝ) - (rank f x : ℝ))) 0) ≤
        p * ℓ * r ^ j := expect_sub_diff_pos_le h1 h2 j
    have hE2 : prob P (fun f : LinExt P => (rank f y : ℤ) - (rank f x : ℤ) ≤ (j : ℤ)) ≤
        p * r ^ j := prob_diff_le_tail h1 h2 j
    have : p * ℓ * r ^ j + (1 / 2 : ℝ) * (p * r ^ j) = p * (ℓ + 1 / 2) * r ^ j := by ring
    linarith
  -- Step 2: Pointwise identity `Φ_t(D - h) = Φ_t(V - (j - 1/2)) + t * 1_{D < 0}`.
  let Dof : LinExt P → ℤ := fun f => (rank f y : ℤ) - (rank f x : ℤ)
  let Vof : LinExt P → ℤ := fun f => if 0 < Dof f then Dof f - 1 else Dof f
  have hphi_V : ∀ f : LinExt P,
      phiLoss t (((rank f y : ℝ) - (rank f x : ℝ)) - h) =
        phiLoss t (((Vof f - (j : ℤ) : ℤ) : ℝ) + 1 / 2) +
          t * (if f.1 y < f.1 x then (1 : ℝ) else 0) := by
    intro f
    have hne : Dof f ≠ 0 := by
      intro hz
      have : rank f y = rank f x := by dsimp only [Dof] at hz; omega
      exact hxy ((rank_eq_rank_iff f y x).mp this).symm
    by_cases hpos : 0 < Dof f
    · have hnotlt : ¬ f.1 y < f.1 x := by
        rw [← rank_lt_rank_iff]; dsimp only [Dof] at hpos; omega
      simp only [hnotlt, ↓reduceIte, mul_zero, add_zero]
      have hV : Vof f = Dof f - 1 := by simp only [Vof, hpos, ↓reduceIte]
      rw [hV]
      congr 1
      dsimp only [Dof, h]; push_cast; ring
    · have hneg : Dof f ≤ -1 := by omega
      have hlt : f.1 y < f.1 x := by
        rw [← rank_lt_rank_iff]; dsimp only [Dof] at hneg; omega
      simp only [hlt, ↓reduceIte, mul_one]
      have hV : Vof f = Dof f := by simp only [Vof, hpos, ↓reduceIte]
      rw [hV]
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hD_r : ((rank f y : ℝ) - (rank f x : ℝ)) ≤ -1 := by
        have : (Dof f : ℝ) ≤ -1 := by exact_mod_cast hneg
        dsimp only [Dof] at this; push_cast at this; linarith
      have hz1 : ((rank f y : ℝ) - (rank f x : ℝ)) - h ≤ 0 := by dsimp only [h]; linarith
      have hz2 : (((Dof f - (j : ℤ) : ℤ) : ℝ) + 1 / 2) ≤ 0 := by
        dsimp only [Dof]; push_cast; linarith
      rw [phiLoss_of_nonpos hz1, phiLoss_of_nonpos hz2]
      dsimp only [Dof, h]; push_cast; ring
  -- Step 3: Common lower bound helper: for `w ∈ {w_x, w_y}`,
  -- `θ * t * (w - 1 / 2) ≤ E[Φ_t(V - j + 1/2)]`.
  have hlower_from_V : ∀ w : ℝ,
      θ * t * (w - 1 / 2) ≤ expect P (fun f : LinExt P => phiLoss t (((Vof f - (j : ℤ) : ℤ) : ℝ) + 1 / 2)) →
      t * w + Ijt_fn j t ℓ ≤ expRank P y - expRank P x := by
    intro w hw
    have hE_phi : expect P (fun f : LinExt P => phiLoss t (((rank f y : ℝ) - (rank f x : ℝ)) - h)) =
        expect P (fun f : LinExt P => phiLoss t (((Vof f - (j : ℤ) : ℤ) : ℝ) + 1 / 2)) + t * p := by
      simp_rw [hphi_V]
      rw [expect_add, expect_mul_left, ← prob_eq_expect]
      rfl
    have hcomb : θ * t * (w - 1 / 2) + t * p ≤
        θ * ((expRank P y - expRank P x) - h) + p * (ℓ + 1 / 2) * r ^ j := by
      linarith
    have hcoef_nn : 0 ≤ (ℓ + 1 / 2) * r ^ j - t := by
      have hpow : (1 : ℝ) ≤ r ^ j := one_le_pow₀ hr_ge1
      nlinarith
    have hmon_p : p * ((ℓ + 1 / 2) * r ^ j - t) ≤ qCut * ((ℓ + 1 / 2) * r ^ j - t) :=
      mul_le_mul_of_nonneg_right hp hcoef_nn
    have hθ_ineq : θ * (t * w + ((j : ℝ) + θ / 2)) - qCut * ((ℓ + 1 / 2) * r ^ j - t) ≤
        θ * (expRank P y - expRank P x) := by
      dsimp only [h] at hcomb
      have halg1 : p * (ℓ + 1 / 2) * r ^ j - t * p = p * ((ℓ + 1 / 2) * r ^ j - t) := by ring
      have halg2 : θ * (t * w + ((j : ℝ) + θ / 2)) = θ * t * (w - 1 / 2) + θ * ((j : ℝ) + 1 / 2) := by
        dsimp only [θ]; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hθ_ineq hθ_pos.le
    have hlhs_eq : (θ * (t * w + ((j : ℝ) + θ / 2)) - qCut * ((ℓ + 1 / 2) * r ^ j - t)) / θ =
        t * w + Ijt_fn j t ℓ := by
      unfold Ijt_fn
      change (θ * (t * w + ((j : ℝ) + θ / 2)) - qCut * ((ℓ + 1 / 2) * r ^ j - t)) / θ =
        t * w + ((j : ℝ) + θ / 2 - qCut / θ * ((ℓ + 1 / 2) * r ^ j - t))
      field_simp [hθ_pos.ne']
      ring
    have hrhs_eq : θ * (expRank P y - expRank P x) / θ = expRank P y - expRank P x :=
      mul_div_cancel_left₀ _ hθ_pos.ne'
    linarith
  -- Step 4: Establish `θ * t * (w - 1/2) ≤ E[Φ_t(V - j + 1/2)]` for `w = w_y` and `w = w_x`.
  have hslots_ident : ∀ z : P,
      θ * t * (waitTime P z - 1 / 2) =
        (∑ g : LinExt { u : P // u ≠ z }, θ * t * (legalSlots z g : ℝ) ^ 2 / 2) /
          (linExtCard P : ℝ) := fun z => by
    have hw := waitTime_eq_expect_slots z
    have hexp_J : expect P (fun f : LinExt P => (legalSlots z (eraseExt z f) : ℝ)) =
        2 * waitTime P z - 1 := by
      have h1' : expect P (fun f : LinExt P => ((legalSlots z (eraseExt z f) : ℝ) + 1) / 2) =
          (expect P (fun f : LinExt P => (legalSlots z (eraseExt z f) : ℝ)) + 1) / 2 := by
        simp only [div_eq_mul_inv]
        rw [show (fun f : LinExt P => ((legalSlots z (eraseExt z f) : ℝ) + 1) * (2 : ℝ)⁻¹) =
            (fun f => (2 : ℝ)⁻¹ * ((legalSlots z (eraseExt z f) : ℝ) + 1)) from by ext f; ring]
        rw [expect_mul_left, expect_add, expect_const]; ring
      linarith
    have hsum_J : ∑ f : LinExt P, (legalSlots z (eraseExt z f) : ℝ) =
        ∑ g : LinExt { u : P // u ≠ z }, (legalSlots z g : ℝ) ^ 2 := by
      have heq := Fintype.sum_equiv (eraseInsertEquiv z)
        (fun f : LinExt P => (legalSlots z (eraseExt z f) : ℝ))
        (fun p : (Σ g : LinExt { u : P // u ≠ z }, Fin (legalSlots z g)) => (legalSlots z p.1 : ℝ))
        (fun f => rfl)
      rw [heq, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [Finset.sum_const, nsmul_eq_mul, sq]
    have hmul : θ * t * (waitTime P z - 1 / 2) =
        (θ * t / 2) * expect P (fun f : LinExt P => (legalSlots z (eraseExt z f) : ℝ)) := by
      rw [hexp_J]; ring
    rw [hmul, expect, hsum_J]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => by ring
  -- Subcase `w = w_y`:
  have hVy : θ * t * (waitTime P y - 1 / 2) ≤
      expect P (fun f : LinExt P => phiLoss t (((Vof f - (j : ℤ) : ℤ) : ℝ) + 1 / 2)) := by
    rw [hslots_ident y, expect]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (linExtCard_pos_real P))
    rw [Fintype.sum_equiv (eraseInsertEquiv y)
      (fun f : LinExt P => phiLoss t (((Vof f - (j : ℤ) : ℤ) : ℝ) + 1 / 2))
      (fun p : (Σ g : LinExt { u : P // u ≠ y }, Fin (legalSlots y g)) =>
        phiLoss t (((Vof (insertExt y p.1 p.2) - (j : ℤ) : ℤ) : ℝ) + 1 / 2))
      (fun f => by
        have hinv : insertExt y (eraseInsertEquiv y f).1 (eraseInsertEquiv y f).2 = f :=
          (eraseInsertEquiv y).left_inv f
        rw [hinv])]
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun g _ => ?_
    let m₀ : ℤ := (erasedPredRank y g : ℤ) - ((g.1 ⟨x, hxy⟩).val : ℤ) - 1 - (j : ℤ)
    have hV_eq : ∀ k : Fin (legalSlots y g),
        Vof (insertExt y g k) - (j : ℤ) = m₀ + (k.val : ℤ) := fun k => by
      have hy_val := insertExt_val_self y g k
      have hx_val := insertExt_val_ne y g k hxy
      have hD : Dof (insertExt y g k) =
          if (g.1 ⟨x, hxy⟩).val < erasedPredRank y g + k.val then
            ((erasedPredRank y g + k.val : ℕ) : ℤ) - ((g.1 ⟨x, hxy⟩).val : ℤ)
          else
            ((erasedPredRank y g + k.val : ℕ) : ℤ) - ((g.1 ⟨x, hxy⟩).val + 1 : ℕ) := by
        dsimp only [Dof, rank]
        rw [hy_val, hx_val]
        split_ifs <;> omega
      dsimp only [Vof, m₀]
      rw [hD]
      split_ifs <;> omega
    simp_rw [hV_eq]
    exact sum_phiLoss_consecutive ht0.le ht_le1 m₀ (legalSlots y g)
  -- Subcase `w = w_x`:
  have hVx : θ * t * (waitTime P x - 1 / 2) ≤
      expect P (fun f : LinExt P => phiLoss t (((Vof f - (j : ℤ) : ℤ) : ℝ) + 1 / 2)) := by
    rw [hslots_ident x, expect]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (linExtCard_pos_real P))
    rw [Fintype.sum_equiv (eraseInsertEquiv x)
      (fun f : LinExt P => phiLoss t (((Vof f - (j : ℤ) : ℤ) : ℝ) + 1 / 2))
      (fun p : (Σ g : LinExt { u : P // u ≠ x }, Fin (legalSlots x g)) =>
        phiLoss t (((Vof (insertExt x p.1 p.2) - (j : ℤ) : ℤ) : ℝ) + 1 / 2))
      (fun f => by
        have hinv : insertExt x (eraseInsertEquiv x f).1 (eraseInsertEquiv x f).2 = f :=
          (eraseInsertEquiv x).left_inv f
        rw [hinv])]
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun g _ => ?_
    let J := legalSlots x g
    let m₀ : ℤ := ((g.1 ⟨y, hxy.symm⟩).val : ℤ) - (erasedPredRank x g : ℤ) - ((J - 1 : ℕ) : ℤ) - (j : ℤ)
    have hV_eq : ∀ k : Fin J,
        Vof (insertExt x g k) - (j : ℤ) = m₀ + ((J - 1 - k.val : ℕ) : ℤ) := fun k => by
      have hx_val := insertExt_val_self x g k
      have hy_val := insertExt_val_ne x g k hxy.symm
      have hk_lt : k.val < J := k.isLt
      have hD : Dof (insertExt x g k) =
          if (g.1 ⟨y, hxy.symm⟩).val < erasedPredRank x g + k.val then
            ((g.1 ⟨y, hxy.symm⟩).val : ℤ) - ((erasedPredRank x g + k.val : ℕ) : ℤ)
          else
            (((g.1 ⟨y, hxy.symm⟩).val + 1 : ℕ) : ℤ) - ((erasedPredRank x g + k.val : ℕ) : ℤ) := by
        dsimp only [Dof, rank]
        rw [hx_val, hy_val]
        split_ifs <;> omega
      dsimp only [Vof, m₀]
      rw [hD]
      split_ifs <;> omega
    have hrev : ∑ k : Fin J, phiLoss t (((Vof (insertExt x g k) - (j : ℤ) : ℤ) : ℝ) + 1 / 2) =
        ∑ k : Fin J, phiLoss t (((m₀ + (k.val : ℤ) : ℤ) : ℝ) + 1 / 2) := by
      simp_rw [hV_eq]
      refine Fintype.sum_equiv (finRev J) _ _ fun k => ?_
      simp [finRev]
    rw [hrev]
    exact sum_phiLoss_consecutive ht0.le ht_le1 m₀ J
  -- Combine `w_x` and `w_y` into `max w_x w_y`.
  rcases le_total (waitTime P x) (waitTime P y) with hle | hle
  · rw [max_eq_right hle]
    exact hlower_from_V (waitTime P y) hVy
  · rw [max_eq_left hle]
    exact hlower_from_V (waitTime P x) hVx

end WaitingTimeInequality

section AnalyticTail

/-- For `p ≤ 1/3` and incomparable `x, y`, `h_y - h_x > 0`. -/
theorem expRank_sub_pos_of_le_third {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ 1 / 3) :
    0 < expRank P y - expRank P x := by
  have hp_pos : 0 < probLt P y x := probLt_pos_of_incomp h2 h1
  have hℓ_pos : 0 < probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_ell_of_incomp h1 h2)
  have h3 : Real.exp 1 < 1 / probLt P y x := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hge3 : (3 : ℝ) ≤ 1 / probLt P y x := by
      rw [le_div_iff₀ hp_pos]; linarith
    linarith
  have hlog : 1 < Real.log (1 / probLt P y x) := by
    have := Real.log_lt_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hgap := expRank_sub_ge_ell_log h1 h2
  have hprod : 0 < (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) *
      (Real.log (1 / probLt P y x) - 1) :=
    mul_pos hℓ_pos (sub_pos.mpr hlog)
  linarith

/-- For `p ≤ 311/1000` and incomparable `x, y`, `h_y - h_x > (16 / 100) * ℓ`. -/
theorem expRank_sub_gt_016_ell {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ qCut) :
    (16 / 100 : ℝ) * (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) <
      expRank P y - expRank P x := by
  have hp_pos : 0 < probLt P y x := probLt_pos_of_incomp h2 h1
  have hℓ_pos : 0 < probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_ell_of_incomp h1 h2)
  have hexp16 : Real.exp (16 / 100 : ℝ) ≤ 1173711 / 1000000 := by
    have h := Real.exp_bound' (x := (16 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp_sum : Real.exp (1 + 16 / 100 : ℝ) < 1 / probLt P y x := by
    rw [Real.exp_add]
    have he1 := Real.exp_one_lt_d9
    have hge : 1000 / 311 ≤ 1 / probLt P y x := by
      rw [le_div_iff₀ hp_pos]; unfold qCut at hp; linarith
    have hprod : Real.exp 1 * Real.exp (16 / 100 : ℝ) < 1000 / 311 := by
      have : Real.exp 1 * Real.exp (16 / 100 : ℝ) < 2.7182818286 * (1173711 / 1000000) := by
        nlinarith [Real.exp_pos (16 / 100 : ℝ)]
      linarith
    linarith
  have hlog : 1 + 16 / 100 < Real.log (1 / probLt P y x) := by
    have := Real.log_lt_log (Real.exp_pos _) hexp_sum
    rwa [Real.log_exp] at this
  have hgap := expRank_sub_ge_ell_log h1 h2
  have hmul : (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) * (16 / 100) <
      (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) *
        (Real.log (1 / probLt P y x) - 1) :=
    mul_lt_mul_of_pos_left (by linarith) hℓ_pos
  linarith

/-- Elementary cubic upper bound `log(1 + x) ≤ x - x^2 / 2 + x^3 / 3` for all `x ≥ 0`. -/
private lemma log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := fun t ht => by
    have ht0 : (0 : ℝ) ≤ t := ht
    have h1t : 1 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have hd2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * t ^ 1 / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have hd3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (3 * t ^ 2 / 3) t :=
      (hasDerivAt_pow 3 t).div_const 3
    have hd4 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      simpa using hlin.log h1t
    have hd := ((hd1.sub hd2).add hd3).sub hd4
    convert hd using 1
    field_simp [h1t]
    ring
  have hcont : ContinuousOn g (Set.Ici 0) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro t ht
    exact (hg_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  have hnn : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g t := by
    rw [interior_Ici]
    intro t ht
    have ht0 : 0 < t := ht
    rw [(hg_deriv t ht0.le).deriv]
    positivity
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hnn
  have h0x := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  dsimp only [g] at h0x
  norm_num at h0x
  linarith

/-- Analytic waiting-time gap bound on the tail `ℓ ≥ 10`:
    with `j = ⌊ℓ⌋ + 1` and `t = 150 / 1000`, `I_{j, 150/1000}(ℓ) ≥ 430 / 1000`. -/
lemma wait_gap_tail_ge_10 {u : ℝ} (hu : 10 ≤ u) :
    ∃ j : ℕ, 1 ≤ j ∧ (430 / 1000 : ℝ) ≤ Ijt_fn j (150 / 1000) u := by
  let j : ℕ := Nat.floor u + 1
  refine ⟨j, by omega, ?_⟩
  have hu_pos : 0 < u := by linarith
  have hj_gt : u < (j : ℝ) := by
    dsimp only [j]; push_cast; exact Nat.lt_floor_add_one u
  have hj_le : (j : ℝ) ≤ u + 1 := by
    dsimp only [j]; push_cast
    linarith [Nat.floor_le hu_pos.le]
  have hj_ge10 : (10 : ℝ) ≤ (j : ℝ) := by linarith
  let δ : ℝ := (j : ℝ) - u
  have hδ0 : 0 < δ := sub_pos.mpr hj_gt
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
  let v : ℝ := (j : ℝ) * (1 / u - 1 / (2 * u ^ 2) + 1 / (3 * u ^ 3)) - 1
  have hv_alg : v * u = (δ - 1 / 2) + (1 / 3 - δ / 2) / u + δ / (3 * u ^ 2) := by
    dsimp only [v, δ]; field_simp [hu_pos.ne']; ring
  -- Bound `|v| ≤ 1 / (2 * u) ≤ 1 / 20 ≤ 1`.
  have hv_upper_u : v * u ≤ (δ - 1 / 2) + 1 / (3 * u) := by
    rw [hv_alg]
    have hrem : (1 / 3 - δ / 2) / u + δ / (3 * u ^ 2) - 1 / (3 * u) =
        δ * (2 - 3 * u) / (6 * u ^ 2) := by field_simp [hu_pos.ne']; ring
    have hle0 : δ * (2 - 3 * u) / (6 * u ^ 2) ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      nlinarith
    linarith
  have hquad_pos : 0 < 6 * u ^ 2 - 3 * u + 2 := by nlinarith
  have hv_le_half : v * u ≤ 1 / 2 := by
    rw [hv_alg]
    have hrem : (δ - 1 / 2) + (1 / 3 - δ / 2) / u + δ / (3 * u ^ 2) - 1 / 2 =
        (δ - 1) * (6 * u ^ 2 - 3 * u + 2) / (6 * u ^ 2) - (u - 2) / (6 * u ^ 2) := by
      field_simp [hu_pos.ne']; ring
    have h1' : (δ - 1) * (6 * u ^ 2 - 3 * u + 2) / (6 * u ^ 2) ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      nlinarith
    have h2' : 0 ≤ (u - 2) / (6 * u ^ 2) := by
      refine div_nonneg ?_ (by positivity); linarith
    linarith
  have hv_ge_neg_half : -(1 / 2 : ℝ) ≤ v * u := by
    rw [hv_alg]
    have hrem : (δ - 1 / 2) + (1 / 3 - δ / 2) / u + δ / (3 * u ^ 2) + 1 / 2 =
        δ * (6 * u ^ 2 - 3 * u + 2) / (6 * u ^ 2) + 1 / (3 * u) := by
      field_simp [hu_pos.ne']; ring
    have h1' : 0 ≤ δ * (6 * u ^ 2 - 3 * u + 2) / (6 * u ^ 2) := by
      refine div_nonneg ?_ (by positivity); nlinarith
    have h2' : 0 ≤ 1 / (3 * u) := by positivity
    linarith
  have hv_abs : |v| ≤ 1 / (2 * u) := by
    rw [abs_le]
    constructor
    · rw [show -(1 / (2 * u)) = (-1) / (2 * u) by ring, div_le_iff₀ (by positivity)]; linarith
    · rw [le_div_iff₀ (by positivity)]; linarith
  have hv_abs1 : |v| ≤ 1 := le_trans hv_abs (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hv_sq : v ^ 2 ≤ 1 / (4 * u ^ 2) := by
    have h1' : |v| ≤ |1 / (2 * u)| := by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * u))]; exact hv_abs
    have h2' : v ^ 2 ≤ (1 / (2 * u)) ^ 2 := sq_le_sq.mpr h1'
    calc v ^ 2 ≤ (1 / (2 * u)) ^ 2 := h2'
      _ = 1 / (4 * u ^ 2) := by ring
  have hv_le : v ≤ (δ - 1 / 2) / u + 1 / (3 * u ^ 2) := by
    have := div_le_div_of_nonneg_right hv_upper_u hu_pos.le
    calc v = (v * u) / u := (mul_div_cancel_right₀ v hu_pos.ne').symm
      _ ≤ ((δ - 1 / 2) + 1 / (3 * u)) / u := this
      _ = (δ - 1 / 2) / u + 1 / (3 * u ^ 2) := by field_simp [hu_pos.ne']
  -- Bound `(1 + 1 / u) ^ j ≤ exp 1 * (1 + v + v^2)`.
  have hrpow : (1 + 1 / u) ^ j ≤ Real.exp 1 * (1 + v + v ^ 2) := by
    have h1u_pos : 0 < 1 + 1 / u := by positivity
    have hlog := log_one_add_le_cubic (x := 1 / u) (by positivity)
    have hlog_eq : 1 / u - (1 / u) ^ 2 / 2 + (1 / u) ^ 3 / 3 =
        1 / u - 1 / (2 * u ^ 2) + 1 / (3 * u ^ 3) := by ring
    rw [hlog_eq] at hlog
    have hjlog : (j : ℝ) * Real.log (1 + 1 / u) ≤ 1 + v := by
      have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
      dsimp only [v]; linarith
    have hexp_le : (1 + 1 / u) ^ j ≤ Real.exp (1 + v) := by
      rw [← Real.exp_log (pow_pos h1u_pos j), Real.log_pow]
      exact Real.exp_le_exp.mpr hjlog
    have hexp_v : Real.exp v ≤ 1 + v + v ^ 2 := by
      have habs := Real.abs_exp_sub_one_sub_id_le hv_abs1
      linarith [(abs_le.mp habs).2]
    calc (1 + 1 / u) ^ j
        ≤ Real.exp (1 + v) := hexp_le
      _ = Real.exp 1 * Real.exp v := Real.exp_add 1 v
      _ ≤ Real.exp 1 * (1 + v + v ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_v (Real.exp_pos 1).le
  -- Bound `(u + 1/2) * (1 + v + v^2) ≤ j + 9/100`.
  have hprod_le : (u + 1 / 2) * (1 + v + v ^ 2) ≤ (j : ℝ) + 9 / 100 := by
    have h1vv : 1 + v + v ^ 2 ≤ 1 + (δ - 1 / 2) / u + 7 / (12 * u ^ 2) := by
      have : 1 / (3 * u ^ 2) + 1 / (4 * u ^ 2) = 7 / (12 * u ^ 2) := by field_simp [hu_pos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1vv (by linarith : (0 : ℝ) ≤ u + 1 / 2)
    have hexp : (u + 1 / 2) * (1 + (δ - 1 / 2) / u + 7 / (12 * u ^ 2)) =
        (j : ℝ) + (12 * δ + 8) / (24 * u) + 7 / (24 * u ^ 2) := by
      dsimp only [δ]; field_simp [hu_pos.ne']; ring
    have hrem : (12 * δ + 8) / (24 * u) + 7 / (24 * u ^ 2) ≤ 9 / 100 := by
      have h1' : (12 * δ + 8) / (24 * u) ≤ 20 / (24 * 10) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h2' : 7 / (24 * u ^ 2) ≤ 7 / (24 * 100) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    linarith
  -- Combine with `Real.exp_one_lt_d9` in `Ijt_fn j (150/1000) u`.
  have he_lt : Real.exp 1 < 27182818286 / 10000000000 := by
    linarith [Real.exp_one_lt_d9]
  have hterm : (u + 1 / 2) * (1 + 1 / u) ^ j ≤ (27182818286 / 10000000000 : ℝ) * ((j : ℝ) + 9 / 100) := by
    have h1' : (u + 1 / 2) * (1 + 1 / u) ^ j ≤ Real.exp 1 * ((u + 1 / 2) * (1 + v + v ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hrpow (by linarith : (0 : ℝ) ≤ u + 1 / 2)
      linarith
    have h2' : Real.exp 1 * ((u + 1 / 2) * (1 + v + v ^ 2)) ≤
        Real.exp 1 * ((j : ℝ) + 9 / 100) :=
      mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos 1).le
    have h3' : Real.exp 1 * ((j : ℝ) + 9 / 100) ≤
        (27182818286 / 10000000000 : ℝ) * ((j : ℝ) + 9 / 100) :=
      mul_le_mul_of_nonneg_right he_lt.le (by linarith)
    linarith
  unfold Ijt_fn qCut
  nlinarith

end AnalyticTail

section PureKernelCerts

/-- Pure-`Nat` certificate predicate checking `L_k(x / 1000) ≥ m / 1000` for `x ≥ 1`. -/
def checkLk (x m k : ℕ) : Bool :=
  if k = 0 then
    decide (2000 * m * x + 622 * (x * x + 2500 * x + 2000000) ≤ 5000000 * x)
  else
    decide (1000 * m * x ^ (k - 1) + 311 * (x + 1000) ^ k ≤ 1000000 * k * x ^ (k - 1))

/-- Soundness of `checkLk`: if `1 ≤ x` and `checkLk x m k = true`, then
    `(m : ℝ) / 1000 ≤ Lk_fn k ((x : ℝ) / 1000)`. -/
lemma checkLk_sound {x m k : ℕ} (hx : 1 ≤ x) (h : checkLk x m k = true) :
    (m : ℝ) / 1000 ≤ Lk_fn k ((x : ℝ) / 1000) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  unfold checkLk at h
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, decide_eq_true_eq] at h
    have hr : (2000 * (m : ℝ) * (x : ℝ) + 622 * ((x : ℝ) * (x : ℝ) + 2500 * (x : ℝ) + 2000000)) ≤
        5000000 * (x : ℝ) := by exact_mod_cast h
    have hden : (0 : ℝ) < 2000000 * (x : ℝ) := by positivity
    unfold Lk_fn L0_fn qCut
    simp only [↓reduceIte]
    have hdiff : (5 / 2 - 311 / 1000 * ((x : ℝ) / 1000 + 5 / 2 + 2 / ((x : ℝ) / 1000))) -
        (m : ℝ) / 1000 =
        (5000000 * (x : ℝ) - (2000 * (m : ℝ) * (x : ℝ) +
          622 * ((x : ℝ) * (x : ℝ) + 2500 * (x : ℝ) + 2000000))) / (2000000 * (x : ℝ)) := by
      field_simp [hx_pos.ne']
      ring
    have hnn : 0 ≤ (5000000 * (x : ℝ) - (2000 * (m : ℝ) * (x : ℝ) +
        622 * ((x : ℝ) * (x : ℝ) + 2500 * (x : ℝ) + 2000000))) / (2000000 * (x : ℝ)) :=
      div_nonneg (by linarith) hden.le
    linarith
  · simp only [hk, ↓reduceIte, decide_eq_true_eq] at h
    have hr : 1000 * (m : ℝ) * (x : ℝ) ^ (k - 1) + 311 * ((x : ℝ) + 1000) ^ k ≤
        1000000 * (k : ℝ) * (x : ℝ) ^ (k - 1) := by exact_mod_cast h
    have hden : (0 : ℝ) < 1000000 * (x : ℝ) ^ (k - 1) := by positivity
    have hpow_k : (x : ℝ) ^ k = (x : ℝ) * (x : ℝ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    have h1u : (1 + 1 / ((x : ℝ) / 1000)) ^ k = ((x : ℝ) + 1000) ^ k / ((x : ℝ) * (x : ℝ) ^ (k - 1)) := by
      rw [← hpow_k, ← div_pow]
      congr 1
      field_simp [hx_pos.ne']
    unfold Lk_fn qCut
    simp only [hk, ↓reduceIte]
    rw [h1u]
    have hdiff : ((k : ℝ) - 311 / 1000 * ((x : ℝ) / 1000) *
        (((x : ℝ) + 1000) ^ k / ((x : ℝ) * (x : ℝ) ^ (k - 1)))) - (m : ℝ) / 1000 =
        (1000000 * (k : ℝ) * (x : ℝ) ^ (k - 1) -
          (1000 * (m : ℝ) * (x : ℝ) ^ (k - 1) + 311 * ((x : ℝ) + 1000) ^ k)) /
          (1000000 * (x : ℝ) ^ (k - 1)) := by
      have hxpow : (x : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hx_pos.ne'
      field_simp [hx_pos.ne', hxpow]
      ring
    have hnn : 0 ≤ (1000000 * (k : ℝ) * (x : ℝ) ^ (k - 1) -
        (1000 * (m : ℝ) * (x : ℝ) ^ (k - 1) + 311 * ((x : ℝ) + 1000) ^ k)) /
        (1000000 * (x : ℝ) ^ (k - 1)) := div_nonneg (by linarith) hden.le
    linarith

/-- Block checker for up to 20 contiguous concave spacing segments (bounded recursion depth). -/
def checkSegBlock (cur prevM : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => some (cur, prevM)
  | (a, b, m, k) :: rest =>
      if a = cur ∧ a < b ∧ prevM ≤ m ∧ checkLk a m k = true ∧ checkLk b m k = true then
        checkSegBlock b m rest
      else none

/-- Two-level block chain checker covering `[cur, 10000]` with recursion depth ≤ 20. -/
def checkSegBlocks (cur prevM : ℕ) : List (List (ℕ × ℕ × ℕ × ℕ)) → Bool
  | [] => decide (cur = 10000)
  | blk :: rest =>
      match checkSegBlock cur prevM blk with
      | some (cur', prevM') => checkSegBlocks cur' prevM' rest
      | none => false

/-- Block alignment checker linking a 20-entry `hTable` block to its matching segment block. -/
def checkAlignBlock (idx : ℕ) : List ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [], _ => true
  | c :: cs, (a, _, m, _) :: rest =>
      decide (c = a ∧ 789 + 3 * idx + 3 ≤ m) && checkAlignBlock (idx + 1) cs rest
  | _ :: _, [] => false

/-- Two-level alignment checker across the 14 blocks of `hTableBlocks` and `hSegsTailBlocks`. -/
def checkAlignBlocks (blockIdx : ℕ) : List (List ℕ) → List (List (ℕ × ℕ × ℕ × ℕ)) → Bool
  | [], [] => decide (blockIdx = 14)
  | cs :: css, segs :: segss =>
      decide ((blockIdx < 13 → cs.length = 20) ∧ (blockIdx = 13 → cs.length = 10)) &&
      checkAlignBlock (20 * blockIdx) cs segs &&
      checkAlignBlocks (blockIdx + 1) css segss
  | _, _ => false

/-- Soundness of a single segment block. -/
lemma segBlock_sound :
    ∀ (blk : List (ℕ × ℕ × ℕ × ℕ)) (cur prevM cur' prevM' : ℕ),
      checkSegBlock cur prevM blk = some (cur', prevM') → 1 ≤ cur →
      cur ≤ cur' ∧ prevM ≤ prevM' ∧
      (cur < cur' → ∀ u : ℝ, (cur : ℝ) / 1000 ≤ u → u ≤ (cur' : ℝ) / 1000 →
        ∃ k : ℕ, (prevM : ℝ) / 1000 ≤ Lk_fn k u)
  | [], cur, prevM, cur', prevM', hchk, _ => by
    simp only [checkSegBlock, Option.some.injEq, Prod.mk.injEq] at hchk
    obtain ⟨rfl, rfl⟩ := hchk
    exact ⟨le_rfl, le_rfl, fun hlt => (lt_irrefl _ hlt).elim⟩
  | (a, b, m, k) :: rest, cur, prevM, cur', prevM', hchk, hcur => by
    simp only [checkSegBlock] at hchk
    split_ifs at hchk with hcond
    obtain ⟨rfl, hab, hpm, ha, hb⟩ := hcond
    obtain ⟨hbc, hm', hrec⟩ := segBlock_sound rest b m cur' prevM' hchk (by omega)
    refine ⟨by omega, by omega, fun _ u hlo hhi => ?_⟩
    have hpm_r : (prevM : ℝ) / 1000 ≤ (m : ℝ) / 1000 := by
      have : (prevM : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpm
      linarith
    by_cases hub : u ≤ (b : ℝ) / 1000
    · have ha_pos : (0 : ℝ) < (a : ℝ) / 1000 := by
        have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        linarith
      have hmin := concaveOn_Ioi_min_endpoints (concaveOn_Lk_fn k) ha_pos hlo hub
      have h1' := checkLk_sound (by omega : 1 ≤ a) ha
      have h2' := checkLk_sound (by omega : 1 ≤ b) hb
      exact ⟨k, le_trans hpm_r (le_trans (le_min h1' h2') hmin)⟩
    · push Not at hub
      have hblt : b < cur' := by
        by_contra hnot
        have hle' : (cur' : ℝ) ≤ (b : ℝ) := by exact_mod_cast (not_lt.mp hnot)
        linarith
      obtain ⟨k₀, hk₀⟩ := hrec hblt u hub.le hhi
      exact ⟨k₀, le_trans hpm_r hk₀⟩

/-- Soundness of `checkSegBlocks` on `[cur / 1000, 10]` when `cur < 10000`. -/
lemma segBlocks_sound :
    ∀ (blks : List (List (ℕ × ℕ × ℕ × ℕ))) (cur prevM : ℕ),
      checkSegBlocks cur prevM blks = true → 1 ≤ cur → cur < 10000 →
      ∀ u : ℝ, (cur : ℝ) / 1000 ≤ u → u ≤ 10 →
      ∃ k : ℕ, (prevM : ℝ) / 1000 ≤ Lk_fn k u
  | [], cur, _, hchk, _, hlt, _, _, _ => by
    simp only [checkSegBlocks, decide_eq_true_eq] at hchk
    omega
  | blk :: rest, cur, prevM, hchk, hcur, hlt, u, hlo, hhi => by
    simp only [checkSegBlocks] at hchk
    cases hblk : checkSegBlock cur prevM blk with
    | none => rw [hblk] at hchk; simp at hchk
    | some p =>
      rcases p with ⟨cur', prevM'⟩
      rw [hblk] at hchk
      obtain ⟨hcc', hpp', hcov⟩ := segBlock_sound blk cur prevM cur' prevM' hblk hcur
      have hpp'_r : (prevM : ℝ) / 1000 ≤ (prevM' : ℝ) / 1000 := by
        have : (prevM : ℝ) ≤ (prevM' : ℝ) := by exact_mod_cast hpp'
        linarith
      by_cases hub : u ≤ (cur' : ℝ) / 1000
      · rcases eq_or_lt_of_le hcc' with rfl | hclt
        · obtain ⟨k₀, hk₀⟩ := segBlocks_sound rest cur prevM' hchk hcur hlt u hlo hhi
          exact ⟨k₀, le_trans hpp'_r hk₀⟩
        · exact hcov hclt u hlo hub
      · push Not at hub
        have hc'lt : cur' < 10000 := by
          by_contra hnot
          have : (10000 : ℝ) ≤ (cur' : ℝ) := by exact_mod_cast (not_lt.mp hnot)
          linarith
        obtain ⟨k₀, hk₀⟩ := segBlocks_sound rest cur' prevM' hchk (by omega) hc'lt u hub.le hhi
        exact ⟨k₀, le_trans hpp'_r hk₀⟩

/-- Soundness of a single aligned block of `hTable` entries. -/
lemma alignBlock_sound :
    ∀ (cs : List ℕ) (blk : List (ℕ × ℕ × ℕ × ℕ)) (restBlks : List (List (ℕ × ℕ × ℕ × ℕ)))
      (baseIdx cur prevM cur' prevM' : ℕ),
      checkSegBlock cur prevM blk = some (cur', prevM') →
      checkSegBlocks cur' prevM' restBlks = true → 1 ≤ cur →
      checkAlignBlock baseIdx cs blk = true →
      ∀ (j : ℕ), j < cs.length → ∀ u : ℝ,
        ((cs.getD j 0 : ℕ) : ℝ) / 1000 ≤ u → u ≤ 10 →
        ∃ k : ℕ, ((789 + 3 * (baseIdx + j) + 3 : ℕ) : ℝ) / 1000 ≤ Lk_fn k u
  | [], _, _, _, _, _, _, _, _, _, _, _, j, hj, _, _, _ => by simp at hj
  | c :: cs, [], _, _, _, _, _, _, _, _, _, halign, _, _, _, _, _ => by
    simp [checkAlignBlock] at halign
  | c :: cs, (a, b, m, k) :: restSegs, restBlks, baseIdx, cur, prevM, cur', prevM',
      hblk, hrestBlks, hcur, halign, j, hj, u, hlo, hhi => by
    simp only [checkSegBlock] at hblk
    split_ifs at hblk with hcond
    obtain ⟨rfl, hab, hpm, ha, hb⟩ := hcond
    simp only [checkAlignBlock, Bool.and_eq_true, decide_eq_true_eq] at halign
    obtain ⟨⟨rfl, hm_ge⟩, halign_rest⟩ := halign
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero] at hlo ⊢
      have hm_r : ((789 + 3 * baseIdx + 3 : ℕ) : ℝ) / 1000 ≤ (m : ℝ) / 1000 := by
        have : ((789 + 3 * baseIdx + 3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        linarith
      by_cases hub : u ≤ (b : ℝ) / 1000
      · have ha_pos : (0 : ℝ) < (c : ℝ) / 1000 := by
          have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
          linarith
        have hmin := concaveOn_Ioi_min_endpoints (concaveOn_Lk_fn k) ha_pos hlo hub
        have h1' := checkLk_sound (by omega : 1 ≤ c) ha
        have h2' := checkLk_sound (by omega : 1 ≤ b) hb
        exact ⟨k, le_trans hm_r (le_trans (le_min h1' h2') hmin)⟩
      · push Not at hub
        have hblt : b < 10000 := by
          by_contra hnot
          have : (10000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (not_lt.mp hnot)
          linarith
        have hblks : checkSegBlocks b m (restSegs :: restBlks) = true := by
          simp [checkSegBlocks, hblk, hrestBlks]
        obtain ⟨k₀, hk₀⟩ := segBlocks_sound (restSegs :: restBlks) b m hblks (by omega) hblt u hub.le hhi
        exact ⟨k₀, le_trans hm_r hk₀⟩
    | succ j' =>
      simp only [List.getD_cons_succ] at hlo
      have hj' : j' < cs.length := by simp at hj; omega
      have hrec := alignBlock_sound cs restSegs restBlks (baseIdx + 1) b m cur' prevM'
        hblk hrestBlks (by omega) halign_rest j' hj' u hlo hhi
      have hidx_eq : baseIdx + 1 + j' = baseIdx + (j' + 1) := by omega
      rwa [hidx_eq] at hrec

/-- Soundness of the 14 aligned blocks. -/
lemma alignBlocks_sound :
    ∀ (css : List (List ℕ)) (segss : List (List (ℕ × ℕ × ℕ × ℕ))) (blockIdx cur prevM : ℕ),
      checkSegBlocks cur prevM segss = true → 1 ≤ cur →
      checkAlignBlocks blockIdx css segss = true →
      ∀ (bi j : ℕ), bi < css.length → j < (css.getD bi []).length →
      ∀ u : ℝ, (((css.getD bi []).getD j 0 : ℕ) : ℝ) / 1000 ≤ u → u ≤ 10 →
      ∃ k : ℕ, ((789 + 3 * (20 * (blockIdx + bi) + j) + 3 : ℕ) : ℝ) / 1000 ≤ Lk_fn k u
  | [], _, _, _, _, _, _, _, bi, _, hbi, _, _, _, _ => by simp at hbi
  | _ :: _, [], _, _, _, _, _, halign, _, _, _, _, _, _, _ => by
    simp [checkAlignBlocks] at halign
  | cs :: css, blk :: segss, blockIdx, cur, prevM, hsegs, hcur, halign, bi, j, hbi, hj, u, hlo, hhi => by
    simp only [checkSegBlocks] at hsegs
    cases hblk : checkSegBlock cur prevM blk with
    | none => rw [hblk] at hsegs; simp at hsegs
    | some p =>
      rcases p with ⟨cur', prevM'⟩
      rw [hblk] at hsegs
      simp only [checkAlignBlocks, Bool.and_eq_true, decide_eq_true_eq] at halign
      obtain ⟨⟨_, hablk⟩, halign_rest⟩ := halign
      obtain ⟨hcc', _, _⟩ := segBlock_sound blk cur prevM cur' prevM' hblk hcur
      cases bi with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero] at hj hlo ⊢
        exact alignBlock_sound cs blk segss (20 * blockIdx) cur prevM cur' prevM'
          hblk hsegs hcur hablk j hj u hlo hhi
      | succ bi' =>
        simp only [List.getD_cons_succ] at hj hlo
        have hbi' : bi' < css.length := by simp at hbi; omega
        have hrec := alignBlocks_sound css segss (blockIdx + 1) cur' prevM' hsegs
          (by omega) halign_rest bi' j hbi' hj u hlo hhi
        have hidx_eq : blockIdx + 1 + bi' = blockIdx + (bi' + 1) := by omega
        rwa [hidx_eq] at hrec

/-- First segment `(1000, 1009, 789, 0)` plus the 14 blocks of the remaining 271 segments. -/
def hSegsTailBlocks : List (List (ℕ × ℕ × ℕ × ℕ)) := [
  [
    (1009, 1019, 792, 0), (1019, 1029, 795, 0), (1029, 1041, 798, 0), (1041, 1052, 801, 0),
    (1052, 1064, 804, 0), (1064, 1077, 807, 0), (1077, 1091, 810, 0), (1091, 1106, 813, 0),
    (1106, 1121, 816, 0), (1121, 1138, 819, 0), (1138, 1157, 822, 0), (1157, 1178, 825, 0),
    (1178, 1201, 828, 0), (1201, 1228, 831, 0), (1228, 1261, 834, 0), (1261, 1305, 837, 0),
    (1305, 1510, 840, 0), (1510, 1521, 843, 3), (1521, 1532, 846, 3), (1532, 1544, 849, 3)
  ],
  [
    (1544, 1556, 852, 3), (1556, 1569, 855, 3), (1569, 1583, 858, 3), (1583, 1597, 861, 3),
    (1597, 1611, 864, 3), (1611, 1627, 867, 3), (1627, 1644, 870, 3), (1644, 1662, 873, 3),
    (1662, 1681, 876, 3), (1681, 1701, 879, 3), (1701, 1724, 882, 3), (1724, 1750, 885, 3),
    (1750, 1779, 888, 3), (1779, 1814, 891, 3), (1814, 1860, 894, 3), (1860, 2104, 897, 3),
    (2104, 2111, 900, 4), (2111, 2118, 903, 4), (2118, 2125, 906, 4), (2125, 2133, 909, 4)
  ],
  [
    (2133, 2140, 912, 4), (2140, 2148, 915, 4), (2148, 2156, 918, 4), (2156, 2164, 921, 4),
    (2164, 2172, 924, 4), (2172, 2180, 927, 4), (2180, 2188, 930, 4), (2188, 2197, 933, 4),
    (2197, 2205, 936, 4), (2205, 2214, 939, 4), (2214, 2223, 942, 4), (2223, 2232, 945, 4),
    (2232, 2241, 948, 4), (2241, 2251, 951, 4), (2251, 2261, 954, 4), (2261, 2271, 957, 4),
    (2271, 2281, 960, 4), (2281, 2291, 963, 4), (2291, 2302, 966, 4), (2302, 2313, 969, 4)
  ],
  [
    (2313, 2324, 972, 4), (2324, 2335, 975, 4), (2335, 2347, 978, 4), (2347, 2359, 981, 4),
    (2359, 2372, 984, 4), (2372, 2384, 987, 4), (2384, 2398, 990, 4), (2398, 2411, 993, 4),
    (2411, 2426, 996, 4), (2426, 2440, 999, 4), (2440, 2456, 1002, 4), (2456, 2471, 1005, 4),
    (2471, 2488, 1008, 4), (2488, 2505, 1011, 4), (2505, 2524, 1014, 4), (2524, 2543, 1017, 4),
    (2543, 2563, 1020, 4), (2563, 2585, 1023, 4), (2585, 2609, 1026, 4), (2609, 2634, 1029, 4)
  ],
  [
    (2634, 2661, 1032, 4), (2661, 2692, 1035, 4), (2692, 2727, 1038, 4), (2727, 2769, 1041, 4),
    (2769, 2821, 1044, 4), (2821, 2901, 1047, 4), (2901, 2955, 1050, 4), (2955, 2964, 1053, 5),
    (2964, 2973, 1056, 5), (2973, 2981, 1059, 5), (2981, 2990, 1062, 5), (2990, 2999, 1065, 5),
    (2999, 3009, 1068, 5), (3009, 3018, 1071, 5), (3018, 3028, 1074, 5), (3028, 3037, 1077, 5),
    (3037, 3047, 1080, 5), (3047, 3057, 1083, 5), (3057, 3067, 1086, 5), (3067, 3077, 1089, 5)
  ],
  [
    (3077, 3088, 1092, 5), (3088, 3099, 1095, 5), (3099, 3110, 1098, 5), (3110, 3121, 1101, 5),
    (3121, 3132, 1104, 5), (3132, 3144, 1107, 5), (3144, 3156, 1110, 5), (3156, 3168, 1113, 5),
    (3168, 3180, 1116, 5), (3180, 3193, 1119, 5), (3193, 3206, 1122, 5), (3206, 3219, 1125, 5),
    (3219, 3233, 1128, 5), (3233, 3247, 1131, 5), (3247, 3261, 1134, 5), (3261, 3276, 1137, 5),
    (3276, 3291, 1140, 5), (3291, 3307, 1143, 5), (3307, 3323, 1146, 5), (3323, 3340, 1149, 5)
  ],
  [
    (3340, 3357, 1152, 5), (3357, 3375, 1155, 5), (3375, 3394, 1158, 5), (3394, 3414, 1161, 5),
    (3414, 3434, 1164, 5), (3434, 3456, 1167, 5), (3456, 3479, 1170, 5), (3479, 3503, 1173, 5),
    (3503, 3529, 1176, 5), (3529, 3556, 1179, 5), (3556, 3586, 1182, 5), (3586, 3619, 1185, 5),
    (3619, 3655, 1188, 5), (3655, 3697, 1191, 5), (3697, 3747, 1194, 5), (3747, 3802, 1197, 5),
    (3802, 3812, 1200, 6), (3812, 3821, 1203, 6), (3821, 3831, 1206, 6), (3831, 3841, 1209, 6)
  ],
  [
    (3841, 3851, 1212, 6), (3851, 3862, 1215, 6), (3862, 3872, 1218, 6), (3872, 3883, 1221, 6),
    (3883, 3893, 1224, 6), (3893, 3904, 1227, 6), (3904, 3915, 1230, 6), (3915, 3927, 1233, 6),
    (3927, 3938, 1236, 6), (3938, 3950, 1239, 6), (3950, 3962, 1242, 6), (3962, 3974, 1245, 6),
    (3974, 3986, 1248, 6), (3986, 3998, 1251, 6), (3998, 4011, 1254, 6), (4011, 4024, 1257, 6),
    (4024, 4037, 1260, 6), (4037, 4051, 1263, 6), (4051, 4065, 1266, 6), (4065, 4079, 1269, 6)
  ],
  [
    (4079, 4093, 1272, 6), (4093, 4108, 1275, 6), (4108, 4123, 1278, 6), (4123, 4138, 1281, 6),
    (4138, 4154, 1284, 6), (4154, 4171, 1287, 6), (4171, 4187, 1290, 6), (4187, 4205, 1293, 6),
    (4205, 4223, 1296, 6), (4223, 4241, 1299, 6), (4241, 4260, 1302, 6), (4260, 4280, 1305, 6),
    (4280, 4300, 1308, 6), (4300, 4321, 1311, 6), (4321, 4343, 1314, 6), (4343, 4366, 1317, 6),
    (4366, 4391, 1320, 6), (4391, 4416, 1323, 6), (4416, 4443, 1326, 6), (4443, 4472, 1329, 6)
  ],
  [
    (4472, 4503, 1332, 6), (4503, 4536, 1335, 6), (4536, 4573, 1338, 6), (4573, 4614, 1341, 6),
    (4614, 4655, 1344, 6), (4655, 4666, 1347, 7), (4666, 4676, 1350, 7), (4676, 4687, 1353, 7),
    (4687, 4698, 1356, 7), (4698, 4709, 1359, 7), (4709, 4720, 1362, 7), (4720, 4731, 1365, 7),
    (4731, 4743, 1368, 7), (4743, 4754, 1371, 7), (4754, 4766, 1374, 7), (4766, 4778, 1377, 7),
    (4778, 4790, 1380, 7), (4790, 4802, 1383, 7), (4802, 4815, 1386, 7), (4815, 4828, 1389, 7)
  ],
  [
    (4828, 4841, 1392, 7), (4841, 4854, 1395, 7), (4854, 4867, 1398, 7), (4867, 4881, 1401, 7),
    (4881, 4895, 1404, 7), (4895, 4909, 1407, 7), (4909, 4923, 1410, 7), (4923, 4938, 1413, 7),
    (4938, 4953, 1416, 7), (4953, 4968, 1419, 7), (4968, 4984, 1422, 7), (4984, 5000, 1425, 7),
    (5000, 5016, 1428, 7), (5016, 5033, 1431, 7), (5033, 5050, 1434, 7), (5050, 5067, 1437, 7),
    (5067, 5085, 1440, 7), (5085, 5104, 1443, 7), (5104, 5123, 1446, 7), (5123, 5143, 1449, 7)
  ],
  [
    (5143, 5163, 1452, 7), (5163, 5184, 1455, 7), (5184, 5205, 1458, 7), (5205, 5228, 1461, 7),
    (5228, 5251, 1464, 7), (5251, 5275, 1467, 7), (5275, 5300, 1470, 7), (5300, 5327, 1473, 7),
    (5327, 5355, 1476, 7), (5355, 5384, 1479, 7), (5384, 5416, 1482, 7), (5416, 5449, 1485, 7),
    (5449, 5485, 1488, 7), (5485, 5512, 1491, 7), (5512, 5524, 1494, 8), (5524, 5535, 1497, 8),
    (5535, 5546, 1500, 8), (5546, 5558, 1503, 8), (5558, 5570, 1506, 8), (5570, 5582, 1509, 8)
  ],
  [
    (5582, 5594, 1512, 8), (5594, 5606, 1515, 8), (5606, 5618, 1518, 8), (5618, 5631, 1521, 8),
    (5631, 5643, 1524, 8), (5643, 5656, 1527, 8), (5656, 5669, 1530, 8), (5669, 5683, 1533, 8),
    (5683, 5696, 1536, 8), (5696, 5710, 1539, 8), (5710, 5724, 1542, 8), (5724, 5738, 1545, 8),
    (5738, 5752, 1548, 8), (5752, 5767, 1551, 8), (5767, 5782, 1554, 8), (5782, 5797, 1557, 8),
    (5797, 5812, 1560, 8), (5812, 5828, 1563, 8), (5828, 5844, 1566, 8), (5844, 5860, 1569, 8)
  ],
  [
    (5860, 5877, 1572, 8), (5877, 5894, 1575, 8), (5894, 5911, 1578, 8), (5911, 5929, 1581, 8),
    (5929, 5947, 1584, 8), (5947, 5965, 1587, 8), (5965, 5984, 1590, 8), (5984, 6004, 1593, 8),
    (6004, 6024, 1596, 8), (6024, 8012, 1599, 8), (8012, 10000, 1599, 9)
  ]
]

/-- 270-entry upper-bound lookup table `H[789 + 3*idx + 2]` stored as 14 blocks of ≤ 20 entries. -/
def hTableBlocks : List (List ℕ) := [
  [1009, 1019, 1029, 1041, 1052, 1064, 1077, 1091, 1106, 1121, 1138, 1157, 1178, 1201, 1228, 1261, 1305, 1510, 1521, 1532],
  [1544, 1556, 1569, 1583, 1597, 1611, 1627, 1644, 1662, 1681, 1701, 1724, 1750, 1779, 1814, 1860, 2104, 2111, 2118, 2125],
  [2133, 2140, 2148, 2156, 2164, 2172, 2180, 2188, 2197, 2205, 2214, 2223, 2232, 2241, 2251, 2261, 2271, 2281, 2291, 2302],
  [2313, 2324, 2335, 2347, 2359, 2372, 2384, 2398, 2411, 2426, 2440, 2456, 2471, 2488, 2505, 2524, 2543, 2563, 2585, 2609],
  [2634, 2661, 2692, 2727, 2769, 2821, 2901, 2955, 2964, 2973, 2981, 2990, 2999, 3009, 3018, 3028, 3037, 3047, 3057, 3067],
  [3077, 3088, 3099, 3110, 3121, 3132, 3144, 3156, 3168, 3180, 3193, 3206, 3219, 3233, 3247, 3261, 3276, 3291, 3307, 3323],
  [3340, 3357, 3375, 3394, 3414, 3434, 3456, 3479, 3503, 3529, 3556, 3586, 3619, 3655, 3697, 3747, 3802, 3812, 3821, 3831],
  [3841, 3851, 3862, 3872, 3883, 3893, 3904, 3915, 3927, 3938, 3950, 3962, 3974, 3986, 3998, 4011, 4024, 4037, 4051, 4065],
  [4079, 4093, 4108, 4123, 4138, 4154, 4171, 4187, 4205, 4223, 4241, 4260, 4280, 4300, 4321, 4343, 4366, 4391, 4416, 4443],
  [4472, 4503, 4536, 4573, 4614, 4655, 4666, 4676, 4687, 4698, 4709, 4720, 4731, 4743, 4754, 4766, 4778, 4790, 4802, 4815],
  [4828, 4841, 4854, 4867, 4881, 4895, 4909, 4923, 4938, 4953, 4968, 4984, 5000, 5016, 5033, 5050, 5067, 5085, 5104, 5123],
  [5143, 5163, 5184, 5205, 5228, 5251, 5275, 5300, 5327, 5355, 5384, 5416, 5449, 5485, 5512, 5524, 5535, 5546, 5558, 5570],
  [5582, 5594, 5606, 5618, 5631, 5643, 5656, 5669, 5683, 5696, 5710, 5724, 5738, 5752, 5767, 5782, 5797, 5812, 5828, 5844],
  [5860, 5877, 5894, 5911, 5929, 5947, 5965, 5984, 6004, 6024]
]

/-- Fast bounded-depth lookup into `hTableBlocks` for `idx < 270`. -/
def hTableLookup (idx : ℕ) : ℕ :=
  (hTableBlocks.getD (idx / 20) []).getD (idx % 20) 0

private theorem hSeg0_ok :
    checkLk 1000 789 0 = true ∧ checkLk 1009 789 0 = true := by decide

private theorem hSegsTail_blocks_ok :
    checkSegBlocks 1009 792 hSegsTailBlocks = true := by rfl

private theorem hTable_align_blocks_ok :
    checkAlignBlocks 0 hTableBlocks hSegsTailBlocks = true := by rfl

private theorem hTableBlocks_len : hTableBlocks.length = 14 := by rfl

private theorem hTableBlocks_block_len {bi : ℕ} (hbi : bi < 14) :
    (hTableBlocks.getD bi []).length = if bi < 13 then 20 else 10 := by
  have : ∀ k : Fin 14, (hTableBlocks.getD k.val []).length = if k.val < 13 then 20 else 10 := by
    decide
  exact this ⟨bi, hbi⟩

/-- Certified `d ≥ 789 / 1000` for every incomparable pair with `p ≤ 311 / 1000`. -/
theorem incomp_gap_ge_789 {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ qCut) :
    (789 / 1000 : ℝ) ≤ expRank P y - expRank P x := by
  set ℓ := probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)
  have hℓ1 : 1 ≤ ℓ := one_le_ell_of_incomp h1 h2
  by_cases h10 : ℓ ≤ 10
  · by_cases hseg0 : ℓ ≤ 1009 / 1000
    · have hmin := concaveOn_Ioi_min_endpoints (concaveOn_Lk_fn 0) (by norm_num : (0 : ℝ) < 1000 / 1000)
        (by norm_num; exact hℓ1) hseg0
      have h1' := checkLk_sound (by omega : 1 ≤ 1000) hSeg0_ok.1
      have h2' := checkLk_sound (by omega : 1 ≤ 1009) hSeg0_ok.2
      have hgap : Lk_fn 0 ℓ ≤ expRank P y - expRank P x := expRank_sub_ge_Lk h1 h2 hp 0
      norm_num at h1' h2' hmin
      rcases hmin with hmin | hmin <;> linarith
    · push Not at hseg0
      obtain ⟨k, hk⟩ := segBlocks_sound hSegsTailBlocks 1009 792 hSegsTail_blocks_ok
        (by omega) (by omega) ℓ hseg0.le h10
      have hgap := expRank_sub_ge_Lk h1 h2 hp k
      norm_num at hk
      linarith
  · push Not at h10
    have htail := expRank_sub_gt_016_ell h1 h2 hp
    linarith

/-- Certified upper-bound lookup `hTableLookup`: if `d < (789 + 3 * idx + 3) / 1000` (`idx < 270`),
    then `ℓ < hTableLookup idx / 1000`. -/
theorem ell_lt_hTable {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ qCut)
    {idx : ℕ} (hidx : idx < 270)
    (hd : expRank P y - expRank P x < ((789 + 3 * idx + 3 : ℕ) : ℝ) / 1000) :
    probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1) <
      ((hTableLookup idx : ℕ) : ℝ) / 1000 := by
  set ℓ := probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)
  have h10 : ℓ ≤ 10 := by
    by_contra hgt
    push Not at hgt
    have htail := expRank_sub_gt_016_ell h1 h2 hp
    have hbound : ((789 + 3 * idx + 3 : ℕ) : ℝ) / 1000 ≤ 16 / 10 := by
      have : (789 + 3 * idx + 3 : ℕ) ≤ 1600 := by omega
      have hr : ((789 + 3 * idx + 3 : ℕ) : ℝ) ≤ 1600 := by exact_mod_cast this
      linarith
    linarith
  by_contra hge
  push Not at hge
  have hbi : idx / 20 < 14 := by omega
  have hbi_len : idx / 20 < hTableBlocks.length := by rw [hTableBlocks_len]; exact hbi
  have hj_len : idx % 20 < (hTableBlocks.getD (idx / 20) []).length := by
    rw [hTableBlocks_block_len hbi]
    split_ifs <;> omega
  obtain ⟨k, hk⟩ := alignBlocks_sound hTableBlocks hSegsTailBlocks 0 1009 792
    hSegsTail_blocks_ok (by omega) hTable_align_blocks_ok (idx / 20) (idx % 20) hbi_len hj_len
    ℓ (by simpa [hTableLookup] using hge) h10
  have hidx_eq : 20 * (0 + idx / 20) + idx % 20 = idx := by omega
  rw [hidx_eq] at hk
  have hgap := expRank_sub_ge_Lk h1 h2 hp k
  linarith

/-- Concave-combination helper for a single waiting-time interval `[a, b]`. -/
private lemma wait_combo_on_interval {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ qCut)
    {a b : ℝ} (ha : 0 < a)
    (hlo : a ≤ probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1))
    (hhi : probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1) ≤ b)
    {s : ℝ} (hs1 : 150 ≤ s) (hs2 : s ≤ 500) {j : ℕ} (hj : 1 ≤ j) (k : ℕ)
    (hfa : s * (430 / 1000) ≤ 150 * Ijt_fn j (s / 1000) a + (s - 150) * Lk_fn k a)
    (hfb : s * (430 / 1000) ≤ 150 * Ijt_fn j (s / 1000) b + (s - 150) * Lk_fn k b) :
    (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * max (waitTime P x) (waitTime P y) ≤
      expRank P y - expRank P x := by
  set ℓ := probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)
  have hs_pos : 0 < s := by linarith
  have ht0 : 0 < s / 1000 := by linarith
  have ht1 : s / 1000 ≤ 1 / 2 := by linarith
  have ht_lt1 : s / 1000 < 1 := by linarith
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun u : ℝ => 150 * Ijt_fn j (s / 1000) u + (s - 150) * Lk_fn k u) :=
    ((concaveOn_Ijt_fn j ht_lt1).smul (by norm_num)).add
      ((concaveOn_Lk_fn k).smul (by linarith))
  have hval : s * (430 / 1000) ≤ 150 * Ijt_fn j (s / 1000) ℓ + (s - 150) * Lk_fn k ℓ :=
    le_trans (le_min hfa hfb) (concaveOn_Ioi_min_endpoints hconc ha hlo hhi)
  have hI := lem_wait_ineq h1 h2 hp ht0 ht1 hj
  have hL := expRank_sub_ge_Lk h1 h2 hp k
  have hcomb : 150 * ((s / 1000) * max (waitTime P x) (waitTime P y) + Ijt_fn j (s / 1000) ℓ) +
      (s - 150) * Lk_fn k ℓ ≤ s * (expRank P y - expRank P x) := by
    nlinarith
  have hfinal : s * ((430 / 1000 : ℝ) + (150 / 1000 : ℝ) * max (waitTime P x) (waitTime P y)) ≤
      s * (expRank P y - expRank P x) := by
    linarith
  exact le_of_mul_le_mul_left hfinal hs_pos

/-- Certified waiting-time gap bound `d ≥ 430/1000 + (150/1000) * max(w_x, w_y)`
    for every incomparable pair with `p ≤ 311/1000`. -/
theorem incomp_gap_ge_wait {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ qCut) :
    (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * max (waitTime P x) (waitTime P y) ≤
      expRank P y - expRank P x := by
  set ℓ := probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)
  have hℓ1 : 1 ≤ ℓ := one_le_ell_of_incomp h1 h2
  by_cases h10 : ℓ ≤ 10
  · -- 7 concave segments covering `[1, 10]`.
    by_cases c1 : ℓ ≤ 157 / 100
    · exact wait_combo_on_interval h1 h2 hp (by norm_num) hℓ1 c1 (s := 400) (by norm_num)
        (by norm_num) (j := 1) (by omega) 0
        (by unfold Ijt_fn Lk_fn L0_fn qCut; norm_num)
        (by unfold Ijt_fn Lk_fn L0_fn qCut; norm_num)
    · by_cases c2 : ℓ ≤ 43 / 20
      · exact wait_combo_on_interval h1 h2 hp (by norm_num) (le_of_not_ge c1) c2 (s := 250)
          (by norm_num) (by norm_num) (j := 2) (by omega) 3
          (by unfold Ijt_fn Lk_fn qCut; norm_num)
          (by unfold Ijt_fn Lk_fn qCut; norm_num)
      · by_cases c3 : ℓ ≤ 78 / 25
        · exact wait_combo_on_interval h1 h2 hp (by norm_num) (le_of_not_ge c2) c3 (s := 150)
            (by norm_num) (by norm_num) (j := 3) (by omega) 0
            (by unfold Ijt_fn Lk_fn L0_fn qCut; norm_num)
            (by unfold Ijt_fn Lk_fn L0_fn qCut; norm_num)
        · by_cases c4 : ℓ ≤ 217 / 50
          · exact wait_combo_on_interval h1 h2 hp (by norm_num) (le_of_not_ge c3) c4 (s := 160)
              (by norm_num) (by norm_num) (j := 4) (by omega) 6
              (by unfold Ijt_fn Lk_fn qCut; norm_num)
              (by unfold Ijt_fn Lk_fn qCut; norm_num)
          · by_cases c5 : ℓ ≤ 142 / 25
            · exact wait_combo_on_interval h1 h2 hp (by norm_num) (le_of_not_ge c4) c5 (s := 200)
                (by norm_num) (by norm_num) (j := 5) (by omega) 7
                (by unfold Ijt_fn Lk_fn qCut; norm_num)
                (by unfold Ijt_fn Lk_fn qCut; norm_num)
            · by_cases c6 : ℓ ≤ 767 / 100
              · exact wait_combo_on_interval h1 h2 hp (by norm_num) (le_of_not_ge c5) c6 (s := 150)
                  (by norm_num) (by norm_num) (j := 7) (by omega) 0
                  (by unfold Ijt_fn Lk_fn L0_fn qCut; norm_num)
                  (by unfold Ijt_fn Lk_fn L0_fn qCut; norm_num)
              · exact wait_combo_on_interval h1 h2 hp (by norm_num) (le_of_not_ge c6) h10 (s := 160)
                  (by norm_num) (by norm_num) (j := 9) (by omega) 12
                  (by unfold Ijt_fn Lk_fn qCut; norm_num)
                  (by unfold Ijt_fn Lk_fn qCut; norm_num)
  · push Not at h10
    obtain ⟨j, hj, hI⟩ := wait_gap_tail_ge_10 h10.le
    have hwait := lem_wait_ineq h1 h2 hp (t := 150 / 1000) (by norm_num) (by norm_num) hj
    linarith

end PureKernelCerts

section PropositionGap

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- Under `N(P, σ) ≤ 1/3`, consecutive pairs satisfy `Pr(σ(i+1) ◁ σ(i)) ≤ N(P, σ)` and
    have strictly increasing expected ranks. -/
theorem consec_probLt_and_strict_of_le_third {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ 1 / 3)
    {i : ℕ} (hi : i + 1 < Fintype.card P) :
    probLt P (σ ⟨i + 1, hi⟩) (σ ⟨i, by omega⟩) ≤ neighborBalance P σ ∧
      expRank P (σ ⟨i, by omega⟩) < expRank P (σ ⟨i + 1, hi⟩) := by
  let x := σ ⟨i, by omega⟩
  let y := σ ⟨i + 1, hi⟩
  have hxy : x ≠ y := by
    intro h
    have := σ.injective h
    simp only [Fin.mk.injEq] at this
    omega
  have hle_exp : expRank P x ≤ expRank P y :=
    hord (show (⟨i, by omega⟩ : Fin (Fintype.card P)) ≤ ⟨i + 1, hi⟩ by simp [Fin.le_def])
  have hpb : pairBalance P x y ≤ neighborBalance P σ :=
    pairBalance_le_neighborBalance σ ⟨i, by omega⟩ (by omega)
  by_cases hlt : x ≤ y
  · have hlt' : x < y := lt_of_le_of_ne hlt hxy
    have hgap := expRank_sub_ge_max_wait hlt'
    have hw := waitTime_ge_one x
    have hp0 : probLt P y x = 0 := probLt_eq_zero_of_gt hlt'
    have hnb_nn : 0 ≤ neighborBalance P σ := le_trans (by
      unfold pairBalance; exact le_min (prob_nonneg _) (prob_nonneg _)) hpb
    exact ⟨by rw [hp0]; exact hnb_nn, by linarith [le_max_left (waitTime P x) (waitTime P y)]⟩
  · by_cases hgt : y ≤ x
    · have hgt' : y < x := lt_of_le_of_ne hgt hxy.symm
      have hgap := expRank_sub_ge_max_wait hgt'
      have hw := waitTime_ge_one y
      linarith [le_max_left (waitTime P y) (waitTime P x)]
    · -- Incomparable case.
      have hnot_pxy : ¬ probLt P x y ≤ 1 / 3 := by
        intro hpxy
        have hpos := expRank_sub_pos_of_le_third hgt hlt hpxy
        linarith
      have hpyx_le_pb : probLt P y x ≤ pairBalance P x y := by
        unfold pairBalance
        have hmin_le : min (probLt P x y) (probLt P y x) ≤ 1 / 3 := le_trans hpb hnb
        rcases le_total (probLt P x y) (probLt P y x) with h' | h'
        · exfalso; rw [min_eq_left h'] at hmin_le; exact hnot_pxy hmin_le
        · rw [min_eq_right h']
      have hpyx_le : probLt P y x ≤ neighborBalance P σ := le_trans hpyx_le_pb hpb
      have hpos := expRank_sub_pos_of_le_third hlt hgt (le_trans hpyx_le hnb)
      exact ⟨hpyx_le, by linarith⟩

/-- Under `N(P, σ) ≤ 1/3`, `expRank P ∘ σ` is strictly increasing. -/
theorem expRank_strictMono_of_le_third {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ 1 / 3) :
    StrictMono (fun i : Fin (Fintype.card P) => expRank P (σ i)) := by
  intro a b hab
  have hstep : ∀ k : ℕ, ∀ (ha : a.val + k < Fintype.card P),
      0 < k → expRank P (σ a) < expRank P (σ ⟨a.val + k, ha⟩) := by
    intro k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro ha _
      by_cases hk0 : k = 0
      · subst hk0
        have := (consec_probLt_and_strict_of_le_third hord hnb ha).2
        simpa using this
      · have hprev := ih (by omega) (by omega)
        have hnext := (consec_probLt_and_strict_of_le_third hord hnb (i := a.val + k) ha).2
        exact lt_trans hprev hnext
  have hb_eq : b = ⟨a.val + (b.val - a.val), by omega⟩ := by ext; simp; omega
  rw [hb_eq]
  exact hstep (b.val - a.val) (by omega) (by omega)

/-- Under `N(P, σ) ≤ 1/3`, `σ.symm` is a linear extension of `P`. -/
theorem isLinExt_symm_of_le_third {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ 1 / 3) :
    IsLinExt σ.symm := by
  intro u v huv
  have hlt : expRank P u < expRank P v := by
    have hgap := expRank_sub_ge_max_wait huv
    have hw := waitTime_ge_one u
    linarith [le_max_left (waitTime P u) (waitTime P v)]
  have hsm := expRank_strictMono_of_le_third hord hnb
  by_contra hnot
  push Not at hnot
  have hge := hsm.monotone hnot
  simp only [Equiv.apply_symm_apply] at hge
  linarith

/-- **Proposition 3.2 (Spacing bound)**:
    under `N(P, σ) ≤ 311/1000`, every consecutive pair satisfies `h_{i+1} - h_i ≥ 789/1000`. -/
theorem prop_gap_spacing {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {i : ℕ} (hi : i + 1 < Fintype.card P) :
    (789 / 1000 : ℝ) ≤ expRank P (σ ⟨i + 1, hi⟩) - expRank P (σ ⟨i, by omega⟩) := by
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hconsec := consec_probLt_and_strict_of_le_third hord hnb3 hi
  let x := σ ⟨i, by omega⟩
  let y := σ ⟨i + 1, hi⟩
  have hxy : x ≠ y := by
    intro h; have := σ.injective h; simp only [Fin.mk.injEq] at this; omega
  by_cases hlt : x ≤ y
  · have hgap := expRank_sub_ge_max_wait (lt_of_le_of_ne hlt hxy)
    have hw := waitTime_ge_one x
    linarith [le_max_left (waitTime P x) (waitTime P y)]
  · by_cases hgt : y ≤ x
    · have hgap := expRank_sub_ge_max_wait (lt_of_le_of_ne hgt hxy.symm)
      have hw := waitTime_ge_one y
      linarith [hconsec.2, le_max_left (waitTime P y) (waitTime P x)]
    · exact incomp_gap_ge_789 hlt hgt (le_trans hconsec.1 hnb)

/-- **Proposition 3.2 (Waiting-time bound)**:
    under `N(P, σ) ≤ 311/1000`, every consecutive pair satisfies
    `h_{i+1} - h_i ≥ 430/1000 + (150/1000) * max(w_i, w_{i+1})`. -/
theorem prop_gap_wait {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {i : ℕ} (hi : i + 1 < Fintype.card P) :
    (430 / 1000 : ℝ) + (150 / 1000 : ℝ) *
        max (waitTime P (σ ⟨i, by omega⟩)) (waitTime P (σ ⟨i + 1, hi⟩)) ≤
      expRank P (σ ⟨i + 1, hi⟩) - expRank P (σ ⟨i, by omega⟩) := by
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hconsec := consec_probLt_and_strict_of_le_third hord hnb3 hi
  let x := σ ⟨i, by omega⟩
  let y := σ ⟨i + 1, hi⟩
  have hxy : x ≠ y := by
    intro h; have := σ.injective h; simp only [Fin.mk.injEq] at this; omega
  by_cases hlt : x ≤ y
  · have hgap := expRank_sub_ge_max_wait (lt_of_le_of_ne hlt hxy)
    have hwm : 1 ≤ max (waitTime P x) (waitTime P y) :=
      le_trans (waitTime_ge_one x) (le_max_left _ _)
    linarith
  · by_cases hgt : y ≤ x
    · have hgap := expRank_sub_ge_max_wait (lt_of_le_of_ne hgt hxy.symm)
      have hw := waitTime_ge_one y
      linarith [hconsec.2, le_max_left (waitTime P y) (waitTime P x)]
    · exact incomp_gap_ge_wait hlt hgt (le_trans hconsec.1 hnb)

/-- **Proposition 3.2 (Left end gap)**:
    under `N(P, σ) ≤ 311/1000`, the first element `x₁ = σ 0` is minimal and satisfies
    `h_1 = w_1 ≥ 1`, hence `h_1 ≥ 789/1000` and `h_1 ≥ 430/1000 + (150/1000) * w_1`. -/
theorem prop_gap_end_left {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    (hn : 0 < Fintype.card P) :
    expRank P (σ ⟨0, hn⟩) = waitTime P (σ ⟨0, hn⟩) ∧
      (789 / 1000 : ℝ) ≤ expRank P (σ ⟨0, hn⟩) ∧
      (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * waitTime P (σ ⟨0, hn⟩) ≤ expRank P (σ ⟨0, hn⟩) := by
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin := isLinExt_symm_of_le_third hord hnb3
  have hmin : ∀ u : P, ¬ (u < σ ⟨0, hn⟩) := by
    intro u hu
    have hlt := hlin hu
    rw [Equiv.symm_apply_apply] at hlt
    exact Nat.not_lt_zero _ (Fin.lt_def.mp hlt)
  have heq : expRank P (σ ⟨0, hn⟩) = waitTime P (σ ⟨0, hn⟩) := (waitTime_minimal hmin).symm
  have hw1 : 1 ≤ waitTime P (σ ⟨0, hn⟩) := waitTime_ge_one _
  exact ⟨heq, by linarith, by linarith⟩

/-- **Proposition 3.2 (Right end gap)**:
    under `N(P, σ) ≤ 311/1000`, the last element `x_n = σ (n - 1)` is maximal and satisfies
    `n + 1 - h_n = w_n ≥ 1`, hence `n + 1 - h_n ≥ 789/1000` and
    `n + 1 - h_n ≥ 430/1000 + (150/1000) * w_n`. -/
theorem prop_gap_end_right {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    (hn : 0 < Fintype.card P) :
    ((Fintype.card P : ℝ) + 1) - expRank P (σ ⟨Fintype.card P - 1, by omega⟩) =
        waitTime P (σ ⟨Fintype.card P - 1, by omega⟩) ∧
      (789 / 1000 : ℝ) ≤
        ((Fintype.card P : ℝ) + 1) - expRank P (σ ⟨Fintype.card P - 1, by omega⟩) ∧
      (430 / 1000 : ℝ) + (150 / 1000 : ℝ) * waitTime P (σ ⟨Fintype.card P - 1, by omega⟩) ≤
        ((Fintype.card P : ℝ) + 1) - expRank P (σ ⟨Fintype.card P - 1, by omega⟩) := by
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin := isLinExt_symm_of_le_third hord hnb3
  let x := σ ⟨Fintype.card P - 1, by omega⟩
  have hmax : ∀ u : P, ¬ (x < u) := by
    intro u hu
    have hlt := hlin hu
    dsimp only [x] at hlt
    rw [Equiv.symm_apply_apply] at hlt
    have hlt_val : Fintype.card P - 1 < (σ.symm u).val := Fin.lt_def.mp hlt
    have hbound := (σ.symm u).isLt
    omega
  have hsucc : ∀ f : LinExt P, succRank f x = Fintype.card P + 1 := fun f => by
    classical
    unfold succRank succSet
    have hemp : ¬ (Finset.univ.filter (fun u : P => x < u)).Nonempty := by
      rintro ⟨u, hu⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hmax u hu
    simp only [hemp, ↓reduceDIte]
  have heq : ((Fintype.card P : ℝ) + 1) - expRank P x = waitTime P x := by
    rw [waitTime_eq_expect_succ_sub]
    have hpt : (fun f : LinExt P => (succRank f x : ℝ) - (rank f x : ℝ)) =
        (fun f : LinExt P => ((Fintype.card P : ℝ) + 1) - (rank f x : ℝ)) := by
      ext f; rw [hsucc f]; push_cast; ring
    rw [hpt, expect_sub, expect_const]
    rfl
  have hw1 : 1 ≤ waitTime P x := waitTime_ge_one x
  exact ⟨heq, by linarith, by linarith⟩

end PropositionGap

end PosetNeighbors0311
