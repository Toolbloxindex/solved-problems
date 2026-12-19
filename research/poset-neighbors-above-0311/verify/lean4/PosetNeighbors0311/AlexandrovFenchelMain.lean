module

public import PosetNeighbors0311.AlexandrovFenchel
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Alexandrov-Fenchel Induction for Simple Polytopes

Completes the proof of the Alexandrov-Fenchel mixed-volume log-concavity inequality for
simple polytope families `SimpleSpec m N`:

1. Continuous partial derivatives imply directional derivative along rays (Euler homogeneity).
2. Recursive construction of `SimpleSpec.mixedVol : SymMultilinear (m + 1) N`.
3. Fubini + FTC first-derivative formula `∂_i vol(P(h)) = vol(P^i(h^i))`, Euler volume
   identity `vol(P(h)) = V(h, ..., h)`, and Eq. (15) `V(x, h_2, ..., h_m) = (1/m) ∑ x_i V_i(...)`.
4. Translation invariance and strict positivity of `mixedVol` on the open cone `Ω`.
5. Simplex-walk connectedness of the facet-ridge adjacency graph.
6. 2D Brunn-Minkowski base case + hyperbolic-matrix induction step -> `mixedVol_logConcave`,
   `vol_convexComb_eq_sum`, and `mixedVol_tendsto`.
-/

open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter

namespace PosetNeighbors0311
namespace AlexandrovFenchel

open Classical

/-! ## Section 1: Continuous Partial Derivatives -> Ray Derivative -/

/-- Non-dependent `Fin.cons` for homogeneous tuples `Fin k → α`. -/
def fcons {k : ℕ} {α : Type*} (x : α) (xs : Fin k → α) : Fin (k + 1) → α :=
  Fin.cons (α := fun _ => α) x xs

@[simp] lemma fcons_zero {k : ℕ} {α : Type*} (x : α) (xs : Fin k → α) :
    fcons x xs 0 = x := rfl

@[simp] lemma fcons_succ {k : ℕ} {α : Type*} (x : α) (xs : Fin k → α) (r : Fin k) :
    fcons x xs r.succ = xs r := rfl

/-- Explicit inverse of `r.succAbove` at any `j ≠ r`. -/
def predOfNe {n : ℕ} {r j : Fin (n + 2)} (_ : j ≠ r) : Fin (n + 1) :=
  if h : j.val < r.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

lemma succAbove_predOfNe {n : ℕ} {r j : Fin (n + 2)} (hne : j ≠ r) :
    r.succAbove (predOfNe hne) = j := by
  ext
  have hval_ne : j.val ≠ r.val := fun h => hne (Fin.ext h)
  dsimp only [predOfNe]
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact Fin.lt_def.mpr hlt
  · rw [Fin.succAbove_of_le_castSucc]
    · dsimp only [Fin.val_succ]; omega
    · exact Fin.le_def.mpr (by dsimp only [Fin.val_castSucc]; omega)

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    have hrew : (fun x => ∑ i ∈ insert b s, f i x) = fun x => f b x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert hb
    rw [hrew, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- If `f : (Fin N → ℝ) → ℝ` has continuous partial derivatives `g i` on an open set `Ω`,
then along the ray `c ↦ c • h` through any `h ∈ Ω`, `f` has derivative `∑ i, h i * g i h`
at `c = 1`. -/
lemma hasDerivAt_smul_of_continuous_partials {N : ℕ}
    {Ω : Set (Fin N → ℝ)} (hΩ : IsOpen Ω)
    {f : (Fin N → ℝ) → ℝ} {g : Fin N → (Fin N → ℝ) → ℝ}
    (hg_cont : ∀ i : Fin N, ContinuousOn (g i) Ω)
    (hderiv : ∀ h' ∈ Ω, ∀ i : Fin N,
      HasDerivAt (fun t : ℝ => f (h' + t • Pi.single i 1)) (g i h') 0)
    {h : Fin N → ℝ} (hh : h ∈ Ω) :
    HasDerivAt (fun c : ℝ => f (c • h)) (∑ i : Fin N, h i * g i h) 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  -- Pick `δ > 0` such that the sup-norm ball `{y | ∀ r, |y r - h r| < δ}` is contained in `Ω`.
  have hball : ∃ δ : ℝ, 0 < δ ∧ ∀ y : Fin N → ℝ, (∀ r : Fin N, |y r - h r| < δ) → y ∈ Ω := by
    rw [Metric.isOpen_iff] at hΩ
    obtain ⟨δ, hδ_pos, hsub⟩ := hΩ h hh
    refine ⟨δ, hδ_pos, fun y hy => hsub ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro r
    simpa [Real.dist_eq] using hy r
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hball
  -- Pick `η > 0` so that `|t| < η` keeps `|t * h r| < δ` for all `r : Fin N`.
  let M : ℝ := 1 + ∑ r : Fin N, |h r|
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ r : Fin N, |h r| := Finset.sum_nonneg fun r _ => abs_nonneg _
    linarith
  have hhr_le_M : ∀ r : Fin N, |h r| ≤ M := fun r => by
    have hle : |h r| ≤ ∑ j : Fin N, |h j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ r)
    linarith
  set η : ℝ := δ / M
  have hη_pos : 0 < η := div_pos hδ_pos hM_pos
  -- Prefix path from `h` to `(1 + t) • h` changing one coordinate at a time.
  let pref (t : ℝ) (k : ℕ) : Fin N → ℝ := fun r => if r.val < k then (1 + t) * h r else h r
  have hpref0 : ∀ t, pref t 0 = h := fun t => by ext r; simp [pref]
  have hprefN : ∀ t, pref t N = (1 + t) • h := fun t => by
    ext r; simp [pref, r.isLt]
  have hpref_step : ∀ t (i : Fin N),
      pref t (i.val + 1) = pref t i.val + (t * h i) • Pi.single i 1 := by
    intro t i
    ext r
    simp only [pref, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hri : r = i
    · subst hri
      have h1 : r.val < r.val + 1 := Nat.lt_succ_self _
      have h2 : ¬ (r.val < r.val) := Nat.lt_irrefl _
      simp only [h1, ↓reduceIte, h2]
      ring
    · have hne : r.val ≠ i.val := fun heq => hri (Fin.ext heq)
      have hiff : r.val < i.val + 1 ↔ r.val < i.val := by omega
      simp only [hri, ↓reduceIte, mul_zero, add_zero, hiff]
  -- Any intermediate point on the `i`-th segment stays within `|t| * |h r|` of `h r`, hence in `Ω`.
  have hseg_dist : ∀ (t : ℝ) (i : Fin N) (s : ℝ),
      |s| ≤ |t * h i| → ∀ r : Fin N,
        |(pref t i.val + s • (Pi.single i (1 : ℝ) : Fin N → ℝ)) r - h r| ≤ |t| * |h r| := by
    intro t i s hs r
    simp only [pref, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hri : r = i
    · subst hri
      have h2 : ¬ (r.val < r.val) := Nat.lt_irrefl _
      simp only [h2, ↓reduceIte, mul_one, add_sub_cancel_left]
      simpa [abs_mul] using hs
    · simp only [hri, ↓reduceIte, mul_zero, add_zero]
      split_ifs
      · have : (1 + t) * h r - h r = t * h r := by ring
        rw [this, abs_mul]
      · rw [sub_self, abs_zero]
        exact mul_nonneg (abs_nonneg t) (abs_nonneg (h r))
  have hseg_mem : ∀ (t : ℝ) (_ : |t| < η) (i : Fin N) (s : ℝ),
      |s| ≤ |t * h i| → pref t i.val + s • (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈ Ω := by
    intro t ht i s hs
    refine hδ_sub _ fun r => lt_of_le_of_lt (hseg_dist t i s hs r) ?_
    calc |t| * |h r| ≤ |t| * M := mul_le_mul_of_nonneg_left (hhr_le_M r) (abs_nonneg t)
      _ < η * M := mul_lt_mul_of_pos_right ht hM_pos
      _ = δ := div_mul_cancel₀ δ hM_pos.ne'
  -- Mean Value Theorem on each coordinate step gives `p i t` near `h`.
  have hmvt_step : ∀ (t : ℝ), t ≠ 0 → |t| < η → ∀ i : Fin N,
      ∃ p : Fin N → ℝ, (∀ r : Fin N, |p r - h r| ≤ |t| * |h r|) ∧
        t⁻¹ * (f (pref t (i.val + 1)) - f (pref t i.val)) = h i * g i p := by
    intro t htne htη i
    have hshift_deriv : ∀ s : ℝ, |s| ≤ |t * h i| →
        HasDerivAt (fun u : ℝ => f (pref t i.val + u • (Pi.single i (1 : ℝ) : Fin N → ℝ)))
          (g i (pref t i.val + s • (Pi.single i (1 : ℝ) : Fin N → ℝ))) s := by
      intro s hs
      have hmem := hseg_mem t htη i s hs
      have hd0 := hderiv (pref t i.val + s • (Pi.single i (1 : ℝ) : Fin N → ℝ)) hmem i
      have hsub : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id s).sub_const s
      have hd0' : HasDerivAt
          (fun t_1 : ℝ => f (pref t i.val + s • (Pi.single i (1 : ℝ) : Fin N → ℝ) +
            t_1 • (Pi.single i (1 : ℝ) : Fin N → ℝ)))
          (g i (pref t i.val + s • (Pi.single i (1 : ℝ) : Fin N → ℝ))) ((fun u : ℝ => u - s) s) := by
        simpa [sub_self] using hd0
      have hcomp := HasDerivAt.comp (h := fun u : ℝ => u - s) s hd0' hsub
      simp only [mul_one] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      change f (pref t i.val + u • (Pi.single i (1 : ℝ) : Fin N → ℝ)) =
        f (pref t i.val + s • (Pi.single i (1 : ℝ) : Fin N → ℝ) +
          (u - s) • (Pi.single i (1 : ℝ) : Fin N → ℝ))
      congr 1; ext r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rcases lt_trichotomy (t * h i) 0 with hneg | hzero | hpos
    · -- `t * h i < 0`: apply MVT on `[t * h i, 0]`.
      have hab : t * h i < 0 := hneg
      have hcont : ContinuousOn (fun u : ℝ => f (pref t i.val + u • Pi.single i 1))
          (Set.Icc (t * h i) 0) := fun u hu =>
        (hshift_deriv u (by
          rw [abs_le]; constructor
          · linarith [abs_of_neg hneg, hu.1]
          · linarith [abs_of_neg hneg, hu.2])).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo (t * h i) 0,
          HasDerivAt (fun u : ℝ => f (pref t i.val + u • Pi.single i 1))
            (g i (pref t i.val + u • Pi.single i 1)) u := fun u hu =>
        hshift_deriv u (by
          rw [abs_le]; constructor
          · linarith [abs_of_neg hneg, hu.1]
          · linarith [abs_of_neg hneg, hu.2])
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope _ _ hab hcont hdiff
      have hcs : |c| ≤ |t * h i| := by
        rw [abs_le]; constructor
        · linarith [abs_of_neg hneg, hc.1]
        · linarith [abs_of_neg hneg, hc.2]
      refine ⟨pref t i.val + c • Pi.single i 1, hseg_dist t i c hcs, ?_⟩
      rw [hpref_step t i]
      have h0eq : pref t i.val + (0 : ℝ) • Pi.single i 1 = pref t i.val := by simp
      rw [h0eq] at hceq
      have hne_th : t * h i ≠ 0 := ne_of_lt hneg
      have hstep_eq : f (pref t i.val + (t * h i) • Pi.single i 1) - f (pref t i.val) =
          (t * h i) * g i (pref t i.val + c • Pi.single i 1) := by
        rw [hceq, zero_sub, div_neg, mul_neg, mul_div_cancel₀ _ hne_th]; ring
      rw [hstep_eq]
      field_simp [htne]
    · -- `t * h i = 0`, so `h i = 0` and both sides are `0`.
      have hhi0 : h i = 0 := (mul_eq_zero.mp hzero).resolve_left htne
      refine ⟨h, fun r => by simp [mul_nonneg (abs_nonneg t) (abs_nonneg (h r))], ?_⟩
      rw [hpref_step t i, hzero, zero_smul, add_zero, sub_self, mul_zero, hhi0, zero_mul]
    · -- `0 < t * h i`: apply MVT on `[0, t * h i]`.
      have hab : 0 < t * h i := hpos
      have hcont : ContinuousOn (fun u : ℝ => f (pref t i.val + u • Pi.single i 1))
          (Set.Icc 0 (t * h i)) := fun u hu =>
        (hshift_deriv u (by
          rw [abs_le]; constructor
          · linarith [abs_of_pos hpos, hu.1]
          · linarith [abs_of_pos hpos, hu.2])).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo 0 (t * h i),
          HasDerivAt (fun u : ℝ => f (pref t i.val + u • Pi.single i 1))
            (g i (pref t i.val + u • Pi.single i 1)) u := fun u hu =>
        hshift_deriv u (by
          rw [abs_le]; constructor
          · linarith [abs_of_pos hpos, hu.1]
          · linarith [abs_of_pos hpos, hu.2])
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope _ _ hab hcont hdiff
      have hcs : |c| ≤ |t * h i| := by
        rw [abs_le]; constructor
        · linarith [abs_of_pos hpos, hc.1]
        · linarith [abs_of_pos hpos, hc.2]
      refine ⟨pref t i.val + c • Pi.single i 1, hseg_dist t i c hcs, ?_⟩
      rw [hpref_step t i]
      have h0eq : pref t i.val + (0 : ℝ) • Pi.single i 1 = pref t i.val := by simp
      rw [h0eq] at hceq
      have hne_th : t * h i ≠ 0 := ne_of_gt hpos
      have hstep_eq : f (pref t i.val + (t * h i) • Pi.single i 1) - f (pref t i.val) =
          (t * h i) * g i (pref t i.val + c • Pi.single i 1) := by
        rw [hceq, sub_zero, mul_div_cancel₀ _ hne_th]
      rw [hstep_eq]
      field_simp [htne]
  -- Choose `p i t` for each `i` and `t`, then pass to the limit `t → 0`.
  let p (i : Fin N) (t : ℝ) : Fin N → ℝ :=
    if ht : t ≠ 0 ∧ |t| < η then Classical.choose (hmvt_step t ht.1 ht.2 i) else h
  have hp_tend : ∀ i : Fin N, Tendsto (p i) (𝓝[≠] 0) (𝓝 h) := by
    intro i
    rw [tendsto_pi_nhds]
    intro r
    rw [Metric.tendsto_nhds]
    intro ε hε_pos
    have hnhds : Set.Ioo (-min η (ε / M)) (min η (ε / M)) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr (lt_min hη_pos (div_pos hε_pos hM_pos)))
        (lt_min hη_pos (div_pos hε_pos hM_pos))
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht htne
    have ht_abs : |t| < min η (ε / M) := abs_lt.mpr ht
    have ht_η : |t| < η := lt_of_lt_of_le ht_abs (min_le_left _ _)
    have ht_eps : |t| < ε / M := lt_of_lt_of_le ht_abs (min_le_right _ _)
    have hcond : t ≠ 0 ∧ |t| < η := ⟨htne, ht_η⟩
    have hspec := (Classical.choose_spec (hmvt_step t hcond.1 hcond.2 i)).1 r
    have hpi : p i t r = (Classical.choose (hmvt_step t hcond.1 hcond.2 i)) r := by
      simp [p, hcond]
    rw [Real.dist_eq, hpi]
    calc |(Classical.choose (hmvt_step t hcond.1 hcond.2 i)) r - h r|
        ≤ |t| * |h r| := hspec
      _ ≤ |t| * M := mul_le_mul_of_nonneg_left (hhr_le_M r) (abs_nonneg t)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right ht_eps hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have hsum_tend : Tendsto (fun t : ℝ => ∑ i : Fin N, h i * g i (p i t))
      (𝓝[≠] 0) (𝓝 (∑ i : Fin N, h i * g i h)) := by
    refine tendsto_finset_sum' Finset.univ _ _ fun i _ => ?_
    have hgi_cont : ContinuousAt (g i) h := (hg_cont i).continuousAt (hΩ.mem_nhds hh)
    exact (hgi_cont.tendsto.comp (hp_tend i)).const_mul (h i)
  refine hsum_tend.congr' ?_
  have hnhds : Set.Ioo (-η) η ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hη_pos) hη_pos
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht htne
  have hcond : t ≠ 0 ∧ |t| < η := ⟨htne, abs_lt.mpr ht⟩
  -- Telescope `∑ i : Fin N, (f (pref t (i+1)) - f (pref t i)) = f (pref t N) - f (pref t 0)`.
  have htel : ∑ i : Fin N, (f (pref t (i.val + 1)) - f (pref t i.val)) =
      f (pref t N) - f (pref t 0) := by
    have hrange : ∑ i : Fin N, (f (pref t (i.val + 1)) - f (pref t i.val)) =
        ∑ k ∈ Finset.range N, (f (pref t (k + 1)) - f (pref t k)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f (pref t (k + 1)) - f (pref t k))]
    rw [hrange, Finset.sum_range_sub (fun k => f (pref t k))]
  have hterms : ∀ i : Fin N,
      h i * g i (p i t) = t⁻¹ * (f (pref t (i.val + 1)) - f (pref t i.val)) := fun i => by
    have hspec : t⁻¹ * (f (pref t (i.val + 1)) - f (pref t i.val)) =
        h i * g i (Classical.choose (hmvt_step t hcond.1 hcond.2 i)) :=
      (Classical.choose_spec (hmvt_step t hcond.1 hcond.2 i)).2
    have hpi : p i t = Classical.choose (hmvt_step t hcond.1 hcond.2 i) := by
      simp [p, hcond]
    rw [hpi, ← hspec]
  simp_rw [hterms, ← Finset.mul_sum, htel, hprefN, hpref0, one_smul]
  simp [smul_eq_mul]

/-! ## Section 2: Recursive Mixed Volume Form `SimpleSpec.mixedVol` -/

namespace SimpleSpec

/-- Helper: given `σ : Equiv.Perm (Fin (m + 2))` and `r : Fin (m + 2)`, build the induced
bijection `τ : Equiv.Perm (Fin (m + 1))` satisfying `σ (r.succAbove k) = (σ r).succAbove (τ k)`. -/
noncomputable def succAbovePerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) (r : Fin (m + 2)) :
    Equiv.Perm (Fin (m + 1)) := by
  have hne : ∀ k : Fin (m + 1), σ (r.succAbove k) ≠ σ r := fun k h =>
    Fin.succAbove_ne r k (σ.injective h)
  let fwd : Fin (m + 1) → Fin (m + 1) := fun k => predOfNe (hne k)
  have hfwd_eq : ∀ k : Fin (m + 1), (σ r).succAbove (fwd k) = σ (r.succAbove k) := fun k =>
    succAbove_predOfNe (hne k)
  have hfinj : Function.Injective fwd := fun k₁ k₂ h => by
    have h1 := congr_arg (σ r).succAbove h
    rw [hfwd_eq k₁, hfwd_eq k₂] at h1
    exact Fin.succAbove_right_injective (σ.injective h1)
  exact Equiv.ofBijective fwd ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩

lemma succAbovePerm_spec {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) (r : Fin (m + 2))
    (k : Fin (m + 1)) :
    (σ r).succAbove (succAbovePerm σ r k) = σ (r.succAbove k) := by
  dsimp only [succAbovePerm, Equiv.ofBijective_apply]
  exact succAbove_predOfNe (fun h => Fin.succAbove_ne r k (σ.injective h))

/-- Recursive construction of the symmetric `(m + 1)`-linear mixed volume form on `SimpleSpec m N`. -/
noncomputable def mixedVol : ∀ {m N : ℕ}, SimpleSpec m N → SymMultilinear (m + 1) N
  | 0, N, _ =>
    { toFun := fun xs => ∑ i : Fin N, xs 0 i
      map_add := fun j xs x y => by
        have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
        subst hj
        simp [Function.update_self, Finset.sum_add_distrib]
      map_smul := fun j xs c x => by
        have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
        subst hj
        simp [Function.update_self, Finset.mul_sum]
      symm := fun σ xs => by
        have h0 : σ 0 = 0 := Fin.ext (by have := (σ 0).isLt; omega)
        simp [Function.comp, h0] }
  | m + 1, N, S =>
    { toFun := fun xs =>
        ((m + 2 : ℝ) ^ 2)⁻¹ * ∑ r : Fin (m + 2), ∑ i : Fin N,
          xs r i * (mixedVol (S.facetSpec i)).toFun (fun k => S.projSupport i (xs (r.succAbove k)))
      map_add := fun j xs x y => by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hrj : r = j
        · subst hrj
          have hne : ∀ k : Fin (m + 1), r.succAbove k ≠ r := fun k => Fin.succAbove_ne r k
          simp only [Function.update_self, Pi.add_apply, Function.update_of_ne (hne _)]
          ring
        · set k₀ : Fin (m + 1) := predOfNe (Ne.symm hrj)
          have hk₀ : r.succAbove k₀ = j := succAbove_predOfNe (Ne.symm hrj)
          have hupd_r : Function.update xs j (x + y) r = xs r := Function.update_of_ne hrj _ _
          have hupd_rx : Function.update xs j x r = xs r := Function.update_of_ne hrj _ _
          have hupd_ry : Function.update xs j y r = xs r := Function.update_of_ne hrj _ _
          rw [hupd_r, hupd_rx, hupd_ry, ← mul_add]
          congr 1
          let base : Fin (m + 1) → (Fin (S.adjFacets i).card → ℝ) :=
            fun k => S.projSupport i (xs (r.succAbove k))
          have harg : ∀ z : Fin N → ℝ,
              (fun k => S.projSupport i (Function.update xs j z (r.succAbove k))) =
                Function.update base k₀ (S.projSupport i z) := fun z => by
            ext k a
            by_cases hk : k = k₀
            · subst hk; simp [hk₀]
            · have hne : r.succAbove k ≠ j := by
                intro heq; rw [← hk₀] at heq
                exact hk (Fin.succAbove_right_injective heq)
              simp [base, Function.update_of_ne hne, Function.update_of_ne hk]
          rw [harg (x + y), harg x, harg y, S.projSupport_add i x y,
            (mixedVol (S.facetSpec i)).map_add k₀ base]
      map_smul := fun j xs c x => by
        rw [mul_left_comm c (((m + 2 : ℝ) ^ 2)⁻¹)]
        refine congrArg (((m + 2 : ℝ) ^ 2)⁻¹ * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hrj : r = j
        · subst hrj
          have hne : ∀ k : Fin (m + 1), r.succAbove k ≠ r := fun k => Fin.succAbove_ne r k
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul,
            Function.update_of_ne (hne _)]
          ring
        · set k₀ : Fin (m + 1) := predOfNe (Ne.symm hrj)
          have hk₀ : r.succAbove k₀ = j := succAbove_predOfNe (Ne.symm hrj)
          have hupd_r : Function.update xs j (c • x) r = xs r := Function.update_of_ne hrj _ _
          have hupd_rx : Function.update xs j x r = xs r := Function.update_of_ne hrj _ _
          rw [hupd_r, hupd_rx]
          let base : Fin (m + 1) → (Fin (S.adjFacets i).card → ℝ) :=
            fun k => S.projSupport i (xs (r.succAbove k))
          have harg : ∀ z : Fin N → ℝ,
              (fun k => S.projSupport i (Function.update xs j z (r.succAbove k))) =
                Function.update base k₀ (S.projSupport i z) := fun z => by
            ext k a
            by_cases hk : k = k₀
            · subst hk; simp [hk₀]
            · have hne : r.succAbove k ≠ j := by
                intro heq; rw [← hk₀] at heq
                exact hk (Fin.succAbove_right_injective heq)
              simp [base, Function.update_of_ne hne, Function.update_of_ne hk]
          rw [harg (c • x), harg x, S.projSupport_smul i c x,
            (mixedVol (S.facetSpec i)).map_smul k₀ base]
          ring
      symm := fun σ xs => by
        congr 1
        refine Fintype.sum_equiv σ _ _ fun r => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have hcomp : (fun k => S.projSupport i ((xs ∘ σ) (r.succAbove k))) =
            (fun k => S.projSupport i (xs ((σ r).succAbove k))) ∘ succAbovePerm σ r := by
          ext k a
          simp only [Function.comp, succAbovePerm_spec]
        rw [hcomp, (mixedVol (S.facetSpec i)).symm] }

lemma mixedVol_diag_formula {m N : ℕ} (S : SimpleSpec (m + 1) N) (h : Fin N → ℝ) :
    (S.mixedVol).toFun (fun _ => h) =
      ((m + 2 : ℝ))⁻¹ * ∑ i : Fin N,
        h i * ((S.facetSpec i).mixedVol).toFun (fun _ => S.projSupport i h) := by
  change ((m + 2 : ℝ) ^ 2)⁻¹ * ∑ _r : Fin (m + 2), ∑ i : Fin N,
      h i * ((S.facetSpec i).mixedVol).toFun (fun _ => S.projSupport i h) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : (m + 2 : ℝ) ≠ 0 := by positivity
  have hcast : ((m + 2 : ℕ) : ℝ) = (m + 2 : ℝ) := by push_cast; ring
  rw [hcast]
  field_simp [hne]

/-- Base case `m = 0`: volume of a 1D simple polytope `P(h)` equals `∑ i, h i`. -/
lemma volume_polytope_dim1 {N : ℕ} (S : SimpleSpec 0 N) {h : Fin N → ℝ} (hh : S.InCone h) :
    (volume (S.polytope h)).toReal = (S.mixedVol).toFun (fun _ => h) := by
  have hvdot1 : ∀ x y : Fin 1 → ℝ, vdot x y = x 0 * y 0 := fun x y => by
    unfold vdot; exact Fin.sum_univ_one _
  have hu_pm : ∀ i : Fin N, S.u i 0 = 1 ∨ S.u i 0 = -1 := fun i => by
    have h1 := S.u_unit i
    rw [hvdot1] at h1
    exact sq_eq_one_iff.mp (by nlinarith)
  -- `V_cover` on `+1` and `-1` yields `i_pos` with `u i_pos 0 = 1` and `i_neg` with `u i_neg 0 = -1`.
  have hex_pos : ∃ i : Fin N, S.u i 0 = 1 := by
    obtain ⟨v, hv, α, hα_nn, _, hc⟩ := S.V_cover (fun _ => 1)
    by_contra hno
    push Not at hno
    have hall_neg : ∀ i : Fin N, S.u i 0 = -1 := fun i => (hu_pm i).resolve_left (hno i)
    have h0 := congr_fun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hall_neg] at h0
    have hle : ∑ i ∈ v, α i * (-1) ≤ 0 := Finset.sum_nonpos fun i _ => by linarith [hα_nn i]
    linarith
  have hex_neg : ∃ i : Fin N, S.u i 0 = -1 := by
    obtain ⟨v, hv, α, hα_nn, _, hc⟩ := S.V_cover (fun _ => -1)
    by_contra hno
    push Not at hno
    have hall_pos : ∀ i : Fin N, S.u i 0 = 1 := fun i => (hu_pm i).resolve_right (hno i)
    have h0 := congr_fun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hall_pos] at h0
    have hge : 0 ≤ ∑ i ∈ v, α i * 1 := Finset.sum_nonneg fun i _ => by linarith [hα_nn i]
    linarith
  obtain ⟨ip, hip⟩ := hex_pos
  obtain ⟨im, him⟩ := hex_neg
  have hne : ip ≠ im := fun h => by rw [h, him] at hip; norm_num at hip
  have huniv : (Finset.univ : Finset (Fin N)) = {ip, im} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hu_pm i with h1 | h2
    · exact Or.inl (S.u_injective (by ext r; fin_cases r; exact h1.trans hip.symm))
    · exact Or.inr (S.u_injective (by ext r; fin_cases r; exact h2.trans him.symm))
  have hpoly : S.polytope h = Set.univ.pi (fun _ : Fin 1 => Set.Icc (-h im) (h ip)) := by
    ext z
    simp only [polytope, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    constructor
    · intro hz r
      fin_cases r
      have hp := hz ip
      have hm := hz im
      rw [hvdot1, hip] at hp
      rw [hvdot1, him] at hm
      change -h im ≤ z 0 ∧ z 0 ≤ h ip
      exact ⟨by linarith, by linarith⟩
    · intro hz i
      have h0 := hz 0
      rw [hvdot1]
      rcases hu_pm i with h1 | h2
      · have heq : i = ip := S.u_injective (by ext r; fin_cases r; exact h1.trans hip.symm)
        subst heq; rw [hip]; linarith [h0.2]
      · have heq : i = im := S.u_injective (by ext r; fin_cases r; exact h2.trans him.symm)
        subst heq; rw [him]; linarith [h0.1]
  have hpos_len : 0 < h ip + h im := by
    obtain ⟨z₀, hz₀⟩ := S.exists_interior_point hh
    have hp := hz₀ ip
    have hm := hz₀ im
    rw [hvdot1, hip] at hp
    rw [hvdot1, him] at hm
    linarith
  rw [hpoly, volume_pi, Measure.pi_pi, Fin.prod_univ_one, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  change h ip - -h im = ∑ i : Fin N, h i
  rw [huniv, Finset.sum_pair hne]
  ring

/-- Fubini + FTC partial derivative formula for `SimpleSpec (m + 1) N`, assuming the volume
identity holds for all facets `S.facetSpec i`. -/
lemma hasDerivAt_vol_coord {m N : ℕ} (S : SimpleSpec (m + 1) N)
    (hIH : ∀ i : Fin N, ∀ k : Fin (S.adjFacets i).card → ℝ,
      (S.facetSpec i).InCone k →
      (volume ((S.facetSpec i).polytope k)).toReal = ((S.facetSpec i).mixedVol).toFun (fun _ => k))
    {h : Fin N → ℝ} (hh : S.InCone h) (i : Fin N) :
    HasDerivAt (fun t : ℝ => (volume (S.polytope (h + t • Pi.single i 1))).toReal)
      (((S.facetSpec i).mixedVol).toFun (fun _ => S.projSupport i h)) 0 := by
  -- Pick `δ > 0` so `h + t • e_i ∈ Ω` for all `t ∈ [-δ, δ]`.
  have hopen_t : IsOpen {t : ℝ | S.InCone (h + t • Pi.single i 1)} :=
    S.isOpen_inCone.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | S.InCone (h + t • Pi.single i 1)} := by simpa using hh
  rw [Metric.isOpen_iff] at hopen_t
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hopen_t 0 h0_mem
  set δ : ℝ := r₀ / 2
  have hδ_pos : 0 < δ := half_pos hr₀_pos
  have hδ_cone : ∀ t : ℝ, |t| ≤ δ → S.InCone (h + t • Pi.single i 1) := fun t ht =>
    hr₀_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      dsimp only [δ] at ht; linarith)
  -- Define the continuous polynomial `g(s)` giving facet volume at slice height `s`.
  let g : ℝ → ℝ := fun s =>
    ((S.facetSpec i).mixedVol).toFun (fun _ => S.projSupport i (h + (s - h i) • Pi.single i 1))
  have hg_cont : Continuous g := by
    have heq : g = fun s => ((S.facetSpec i).mixedVol).toFun
        (fun _ => (S.projSupport i h - (h i) • S.projSupport i (Pi.single i 1)) +
          s • S.projSupport i (Pi.single i 1)) := by
      ext s
      dsimp only [g]
      congr 1; funext _
      rw [S.projSupport_add, S.projSupport_smul]
      ext k; simp; ring
    rw [heq]
    exact ((S.facetSpec i).mixedVol).continuous_affine _ _
  have hg_nonneg : ∀ s ∈ Set.Icc (h i - δ) (h i + δ), 0 ≤ g s := fun s hs => by
    have hcone : S.InCone (h + (s - h i) • Pi.single i 1) :=
      hδ_cone (s - h i) (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    dsimp only [g]
    rw [← hIH i _ (S.inCone_facetSpec i hcone)]
    exact ENNReal.toReal_nonneg
  -- Relate `vol(P(h + t e_i))` to `vol(P(h - δ e_i)) + ∫_{h i - δ}^{h i + t} g(s) ds` for `|t| < δ`.
  set Q := orthoFrame (S.u i) (S.u_unit i)
  let Φ : (Fin (m + 2) → ℝ) ≃ᵐ ℝ × (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0
  have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) := by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) (0 : Fin (m + 2))
    rwa [Measure.volume_eq_prod] at hmp
  have hvol_eq : ∀ t : ℝ, |t| < δ →
      (volume (S.polytope (h + t • Pi.single i 1))).toReal =
        (volume (S.polytope (h + (-δ) • Pi.single i 1))).toReal +
          ∫ s in (h i - δ)..(h i + t), g s := by
    intro t ht
    have ht_gt : -δ < t := (abs_lt.mp ht).1
    have ht_lt : t < δ := (abs_lt.mp ht).2
    -- Preimage in `(s, w)` coordinates via `Q` and `Φ`.
    let E (u : ℝ) : Set (ℝ × (Fin (m + 1) → ℝ)) :=
      {p | Q *ᵥ Fin.cons p.1 p.2 ∈ S.polytope (h + u • Pi.single i 1)}
    have hE_meas : ∀ u : ℝ, MeasurableSet (E u) := fun u => by
      have hcont : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) => Q *ᵥ Fin.cons p.1 p.2) :=
        (Q.mulVecLin.continuous_of_finiteDimensional).comp
          (continuous_pi fun r => Fin.cases continuous_fst
            (fun k => (continuous_apply k).comp continuous_snd) r)
      exact (S.polytope_isClosed _).preimage hcont |>.measurableSet
    have hE_vol : ∀ u : ℝ, volume (S.polytope (h + u • Pi.single i 1)) = (volume.prod volume) (E u) := by
      intro u
      have himg : S.polytope (h + u • Pi.single i 1) =
          Q.mulVecLin '' (Q.mulVecLin ⁻¹' S.polytope (h + u • Pi.single i 1)) := by
        ext z; constructor
        · intro hz
          refine ⟨Qᵀ *ᵥ z, ?_, ?_⟩
          · rw [Set.mem_preimage, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
              orthoFrame_mul_transpose, Matrix.one_mulVec]
            exact hz
          · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, orthoFrame_mul_transpose,
              Matrix.one_mulVec]
        · rintro ⟨w, hw, rfl⟩; exact hw
      conv_lhs => rw [himg]
      rw [orthoFrame_volume_image]
      have hpre : Q.mulVecLin ⁻¹' S.polytope (h + u • Pi.single i 1) = Φ ⁻¹' (E u) := by
        ext x
        have hcons : Fin.cons (Φ x).1 (Φ x).2 = x := by
          ext r
          refine Fin.cases ?_ ?_ r
          · simp [Φ, MeasurableEquiv.piFinSuccAbove]
          · intro k
            change x ((0 : Fin (m + 2)).succAbove k) = x k.succ
            simp
        simp only [Set.mem_preimage, Matrix.mulVecLin_apply, E, Set.mem_ofPred_eq, hcons]
      rw [hpre, hΦ_mp.measure_preimage (hE_meas u).nullMeasurableSet]
    -- Partition `E t` into `E (-δ)` and `E_band := E t ∩ {p | h i - δ < p.1}`.
    let E_band : Set (ℝ × (Fin (m + 1) → ℝ)) :=
      {p | p.1 ∈ Set.Ioc (h i - δ) (h i + t) ∧
        ∀ j : Fin N, j ≠ i → vdot (S.u j) (Q *ᵥ Fin.cons p.1 p.2) ≤ h j}
    have hE_band_meas : MeasurableSet E_band := by
      have h1 : MeasurableSet {p : ℝ × (Fin (m + 1) → ℝ) | p.1 ∈ Set.Ioc (h i - δ) (h i + t)} :=
        measurableSet_Ioc.preimage measurable_fst
      have h2 : MeasurableSet {p : ℝ × (Fin (m + 1) → ℝ) |
          ∀ j : Fin N, j ≠ i → vdot (S.u j) (Q *ᵥ Fin.cons p.1 p.2) ≤ h j} := by
        have heq : {p : ℝ × (Fin (m + 1) → ℝ) |
            ∀ j : Fin N, j ≠ i → vdot (S.u j) (Q *ᵥ Fin.cons p.1 p.2) ≤ h j} =
            ⋂ j ∈ Finset.univ.erase i, {p | vdot (S.u j) (Q *ᵥ Fin.cons p.1 p.2) ≤ h j} := by
          ext p; simp [Finset.mem_erase]
        rw [heq]
        refine Finset.measurableSet_biInter _ fun j _ => ?_
        have hcont : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) =>
            vdot (S.u j) (Q *ᵥ Fin.cons p.1 p.2)) :=
          (continuous_vdot_right (S.u j)).comp
            ((Q.mulVecLin.continuous_of_finiteDimensional).comp
              (continuous_pi fun r => Fin.cases continuous_fst
                (fun k => (continuous_apply k).comp continuous_snd) r))
        exact (isClosed_le hcont continuous_const).measurableSet
      exact h1.inter h2
    have hE_iff : ∀ (u : ℝ) (p : ℝ × (Fin (m + 1) → ℝ)),
        p ∈ E u ↔ p.1 ≤ h i + u ∧
          ∀ j : Fin N, j ≠ i → vdot (S.u j) (Q *ᵥ Fin.cons p.1 p.2) ≤ h j := fun u p => by
      constructor
      · intro hp
        refine ⟨?_, fun j hji => ?_⟩
        · have hi_le := hp i
          rw [orthoFrame_mulVec_cons_vdot_u] at hi_le
          simpa using hi_le
        · have hj_le := hp j
          simpa [Pi.single_eq_of_ne hji] using hj_le
      · rintro ⟨hs_le, hrest⟩ j
        by_cases hji : j = i
        · subst hji; rw [orthoFrame_mulVec_cons_vdot_u]; simpa using hs_le
        · simpa [Pi.single_eq_of_ne hji] using hrest j hji
    have hpart : E t = E (-δ) ∪ E_band := by
      ext p
      simp only [Set.mem_union, hE_iff, E_band, Set.mem_ofPred_eq, Set.mem_Ioc]
      constructor
      · rintro ⟨hle, hrest⟩
        by_cases hcmp : p.1 ≤ h i - δ
        · exact Or.inl ⟨by linarith, hrest⟩
        · exact Or.inr ⟨⟨by linarith, hle⟩, hrest⟩
      · rintro (⟨hle, hrest⟩ | ⟨⟨_, hle⟩, hrest⟩)
        · exact ⟨by linarith, hrest⟩
        · exact ⟨hle, hrest⟩
    have hdisj : Disjoint (E (-δ)) E_band := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      rw [hE_iff] at hp1
      linarith [hp1.1, hp2.1.1]
    have hband_vol : (volume.prod volume) E_band =
        ENNReal.ofReal (∫ s in (h i - δ)..(h i + t), g s) := by
      rw [Measure.prod_apply hE_band_meas]
      have hslice : ∀ s : ℝ, volume (Prod.mk s ⁻¹' E_band) =
          (Set.Ioc (h i - δ) (h i + t)).indicator (fun s => ENNReal.ofReal (g s)) s := by
        intro s
        by_cases hs : s ∈ Set.Ioc (h i - δ) (h i + t)
        · rw [Set.indicator_of_mem hs]
          have hs_cone : S.InCone (h + (s - h i) • Pi.single i 1) :=
            hδ_cone (s - h i) (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          have hpre_eq : Prod.mk s ⁻¹' E_band =
              (S.facetSpec i).polytope (S.projSupport i (h + (s - h i) • Pi.single i 1)) := by
            rw [← S.slice_eq_facetPolytope i hs_cone]
            ext w
            have hhi_s : (h + (s - h i) • (Pi.single i (1 : ℝ) : Fin N → ℝ)) i = s := by simp
            rw [hhi_s]
            simp only [Set.mem_preimage, E_band, Set.mem_ofPred_eq, hs, true_and]
            constructor
            · intro hrest j
              by_cases hji : j = i
              · subst hji; rw [orthoFrame_mulVec_cons_vdot_u]; simp
              · simpa [Pi.single_eq_of_ne hji] using hrest j hji
            · intro hpoly j hji
              simpa [Pi.single_eq_of_ne hji] using hpoly j
          rw [hpre_eq]
          have hvol_real := hIH i _ (S.inCone_facetSpec i hs_cone)
          have hlt := (S.facetSpec i).polytope_volume_lt_top
            (S.projSupport i (h + (s - h i) • Pi.single i 1))
          dsimp only [g]
          rw [← hvol_real, ENNReal.ofReal_toReal hlt.ne]
        · rw [Set.indicator_of_notMem hs]
          have hempty : Prod.mk s ⁻¹' E_band = ∅ := by
            ext w
            simp only [Set.mem_preimage, E_band, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]
            intro h'; exact hs h'.1
          rw [hempty, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator measurableSet_Ioc]
      rw [intervalIntegral.integral_of_le (by linarith)]
      rw [ofReal_integral_eq_lintegral_ofReal
        (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
          hg_nonneg s ⟨le_of_lt hs.1, le_trans hs.2 (by linarith)⟩)]
    have hadd_meas : volume (S.polytope (h + t • Pi.single i 1)) =
        volume (S.polytope (h + (-δ) • Pi.single i 1)) +
          ENNReal.ofReal (∫ s in (h i - δ)..(h i + t), g s) := by
      rw [hE_vol t, hE_vol (-δ), hpart, measure_union hdisj hE_band_meas, hband_vol]
    have hfin1 : volume (S.polytope (h + (-δ) • Pi.single i 1)) ≠ ⊤ :=
      (S.polytope_volume_lt_top _).ne
    have hfin2 : ENNReal.ofReal (∫ s in (h i - δ)..(h i + t), g s) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hint_nn : 0 ≤ ∫ s in (h i - δ)..(h i + t), g s :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs =>
        hg_nonneg s ⟨hs.1, le_trans hs.2 (by linarith)⟩
    rw [hadd_meas, ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_ofReal hint_nn]
  -- Apply FTC `integral_hasDerivAt_right` to `t ↦ const + ∫_{h i - δ}^{h i + t} g(s) ds` at `t = 0`.
  have hftc : HasDerivAt (fun u : ℝ => ∫ s in (h i - δ)..u, g s) (g (h i)) (h i) :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hg_cont.continuousAt
  have hshift : HasDerivAt (fun t : ℝ => h i + t) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (h i)
  have hcomp : HasDerivAt
      (fun t : ℝ => (volume (S.polytope (h + (-δ) • Pi.single i 1))).toReal +
        ∫ s in (h i - δ)..(h i + t), g s) (g (h i)) (0 : ℝ) := by
    have hftc' : HasDerivAt (fun u : ℝ => ∫ s in (h i - δ)..u, g s) (g (h i)) (h i + 0) := by
      simpa using hftc
    have h1 := (hftc'.comp (0 : ℝ) hshift).const_add
      (volume (S.polytope (h + (-δ) • Pi.single i 1))).toReal
    simpa using h1
  have hghi : g (h i) = ((S.facetSpec i).mixedVol).toFun (fun _ => S.projSupport i h) := by
    simp [g]
  rw [hghi] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with t ht
  exact hvol_eq t (abs_lt.mpr ht)

/-- Volume identity: for every `S : SimpleSpec m N` and `h ∈ Ω`,
`vol_{m+1}(P(h)) = (S.mixedVol).toFun (fun _ => h)`. -/
theorem mixedVol_diag_eq_vol : ∀ {m N : ℕ} (S : SimpleSpec m N) {h : Fin N → ℝ},
    S.InCone h → (volume (S.polytope h)).toReal = (S.mixedVol).toFun (fun _ => h)
  | 0, _, S, _, hh => S.volume_polytope_dim1 hh
  | m + 1, N, S, h, hh => by
    have hIH : ∀ i : Fin N, ∀ k : Fin (S.adjFacets i).card → ℝ,
        (S.facetSpec i).InCone k →
        (volume ((S.facetSpec i).polytope k)).toReal =
          ((S.facetSpec i).mixedVol).toFun (fun _ => k) := fun i k hk =>
      mixedVol_diag_eq_vol (S.facetSpec i) hk
    -- Continuity of partial derivatives `g i h' = V_i(projSupport i h')`.
    let g : Fin N → (Fin N → ℝ) → ℝ := fun i h' =>
      ((S.facetSpec i).mixedVol).toFun (fun _ => S.projSupport i h')
    have hg_cont : ∀ i : Fin N, Continuous (g i) := fun i => by
      -- Express `g i h'` as polynomial in coordinates of `h'`.
      have hrew : g i = fun h' =>
          ((S.facetSpec i).mixedVol).toFun
            (fun _ => ∑ j : Fin N, h' j • S.projSupport i (Pi.single j 1)) := by
        ext h'
        dsimp only [g]
        congr 1; funext _
        have hh' : h' = ∑ j : Fin N, h' j • Pi.single j (1 : ℝ) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hh']
        -- Linearity of `projSupport i`.
        have hlin : ∀ T : Finset (Fin N),
            S.projSupport i (∑ j ∈ T, h' j • Pi.single j 1) =
              ∑ j ∈ T, h' j • S.projSupport i (Pi.single j 1) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            ext k; simp [projSupport]
          | @insert a T ha ih =>
            rw [Finset.sum_insert ha, S.projSupport_add, S.projSupport_smul, ih,
              Finset.sum_insert ha]
        exact hlin Finset.univ
      rw [hrew]
      have hexp : ∀ h' : Fin N → ℝ,
          ((S.facetSpec i).mixedVol).toFun
            (fun _ => ∑ j : Fin N, h' j • S.projSupport i (Pi.single j 1)) =
            ∑ φ : Fin (m + 1) → Fin N,
              (∏ r : Fin (m + 1), h' (φ r)) *
                ((S.facetSpec i).mixedVol).toFun (fun r => S.projSupport i (Pi.single (φ r) 1)) := by
        intro h'
        rw [((S.facetSpec i).mixedVol).expand_all_sum]
        have hpi : Fintype.piFinset (fun _ : Fin (m + 1) => (Finset.univ : Finset (Fin N))) =
            Finset.univ := by ext φ; simp
        rw [hpi]
        refine Finset.sum_congr rfl fun φ _ => ?_
        -- Pull out scalar factors `h' (φ r)` from each slot `r`.
        suffices hsc : ∀ (T : Finset (Fin (m + 1))) (xs : Fin (m + 1) → (Fin (S.adjFacets i).card → ℝ)),
            ((S.facetSpec i).mixedVol).toFun (fun r => if r ∈ T then h' (φ r) • xs r else xs r) =
              (∏ r ∈ T, h' (φ r)) * ((S.facetSpec i).mixedVol).toFun xs by
          simpa using hsc Finset.univ (fun r => S.projSupport i (Pi.single (φ r) 1))
        intro T
        induction T using Finset.induction_on with
        | empty => intro xs; simp
        | @insert a T ha ih =>
          intro xs
          have hupd : (fun r => if r ∈ insert a T then h' (φ r) • xs r else xs r) =
              Function.update (fun r => if r ∈ T then h' (φ r) • xs r else xs r) a
                (h' (φ a) • xs a) := by
            ext r
            by_cases hra : r = a
            · subst hra; simp
            · simp [Finset.mem_insert, hra]
          rw [hupd, ((S.facetSpec i).mixedVol).map_smul, Finset.prod_insert ha]
          have hrest : Function.update (fun r => if r ∈ T then h' (φ r) • xs r else xs r) a (xs a) =
              (fun r => if r ∈ T then h' (φ r) • xs r else xs r) := by
            ext r
            by_cases hra : r = a
            · subst hra; simp [ha]
            · simp [hra]
          rw [hrest, ih, mul_assoc]
      have hfun : (fun h' : Fin N → ℝ =>
          ((S.facetSpec i).mixedVol).toFun
            (fun _ => ∑ j : Fin N, h' j • S.projSupport i (Pi.single j 1))) =
          fun h' => ∑ φ : Fin (m + 1) → Fin N,
            (∏ r : Fin (m + 1), h' (φ r)) *
              ((S.facetSpec i).mixedVol).toFun (fun r => S.projSupport i (Pi.single (φ r) 1)) :=
        funext hexp
      rw [hfun]
      have hsum_c : ∀ U : Finset (Fin (m + 1) → Fin N),
          Continuous (fun h' : Fin N → ℝ => ∑ φ ∈ U,
            (∏ r : Fin (m + 1), h' (φ r)) *
              ((S.facetSpec i).mixedVol).toFun (fun r => S.projSupport i (Pi.single (φ r) 1))) := by
        intro U
        induction U using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a U ha ih =>
          have hrew2 : (fun h' : Fin N → ℝ => ∑ φ ∈ insert a U,
              (∏ r : Fin (m + 1), h' (φ r)) *
                ((S.facetSpec i).mixedVol).toFun (fun r => S.projSupport i (Pi.single (φ r) 1))) =
              fun h' => (∏ r : Fin (m + 1), h' (a r)) *
                  ((S.facetSpec i).mixedVol).toFun (fun r => S.projSupport i (Pi.single (a r) 1)) +
                ∑ φ ∈ U, (∏ r : Fin (m + 1), h' (φ r)) *
                  ((S.facetSpec i).mixedVol).toFun (fun r => S.projSupport i (Pi.single (φ r) 1)) :=
            funext fun h' => Finset.sum_insert ha
          rw [hrew2]
          have hprod_c : Continuous (fun h' : Fin N → ℝ => ∏ r : Fin (m + 1), h' (a r)) := by
            have hp : ∀ T : Finset (Fin (m + 1)), Continuous (fun h' : Fin N → ℝ => ∏ r ∈ T, h' (a r)) := by
              intro T
              induction T using Finset.induction_on with
              | empty => simpa using continuous_const
              | @insert b T hb ihT =>
                have hr : (fun h' : Fin N → ℝ => ∏ r ∈ insert b T, h' (a r)) =
                    fun h' => h' (a b) * ∏ r ∈ T, h' (a r) :=
                  funext fun h' => Finset.prod_insert hb
                rw [hr]
                exact (continuous_apply (a b)).mul ihT
            exact hp Finset.univ
          exact (hprod_c.mul continuous_const).add ih
      exact hsum_c Finset.univ
    -- Apply Euler's ray-derivative theorem at `c = 1`.
    have hd_lhs : HasDerivAt (fun c : ℝ => (volume (S.polytope (c • h))).toReal)
        (∑ i : Fin N, h i * g i h) 1 :=
      hasDerivAt_smul_of_continuous_partials
        (f := fun h' => (volume (S.polytope h')).toReal)
        S.isOpen_inCone
        (fun i => (hg_cont i).continuousOn)
        (fun h' hh' i => S.hasDerivAt_vol_coord hIH hh' i)
        hh
    have hd_rhs : HasDerivAt (fun c : ℝ => (volume (S.polytope (c • h))).toReal)
        (((m + 2 : ℕ) : ℝ) * (volume (S.polytope h)).toReal) 1 := by
      have hpow : HasDerivAt (fun c : ℝ => c ^ (m + 2) * (volume (S.polytope h)).toReal)
          (((m + 2 : ℕ) : ℝ) * (1 : ℝ) ^ (m + 2 - 1) * (volume (S.polytope h)).toReal) 1 :=
        (hasDerivAt_pow (m + 2) (1 : ℝ)).mul_const _
      simp only [one_pow, mul_one] at hpow
      refine hpow.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with c hc
      exact S.volume_polytope_smul hc h
    have heuler := hd_rhs.unique hd_lhs
    rw [S.mixedVol_diag_formula h]
    have hm2_ne : (m + 2 : ℝ) ≠ 0 := by positivity
    have hcast : ((m + 2 : ℕ) : ℝ) = (m + 2 : ℝ) := by push_cast; ring
    rw [hcast] at heuler
    field_simp [hm2_ne]
    linarith

/-- **Eq. (15):** Mixed-volume facet expansion for arbitrary real support vectors:
`V(x, h_2, ..., h_{m+2}) = (m + 2)⁻¹ * ∑ i, x i * V_i(h_2^i, ..., h_{m+2}^i)`. -/
theorem mixedVol_facet_eq {m N : ℕ} (S : SimpleSpec (m + 1) N)
    (xs : Fin (m + 2) → (Fin N → ℝ)) :
    (S.mixedVol).toFun xs =
      ((m + 2 : ℝ))⁻¹ * ∑ i : Fin N,
        xs 0 i * ((S.facetSpec i).mixedVol).toFun (fun k => S.projSupport i (xs k.succ)) := by
  -- First prove for `xs 0 = Pi.single i 1`: compare two `SymMultilinear (m + 1) N` forms on `Ω`.
  have hbasis : ∀ (i : Fin N) (ys : Fin (m + 1) → (Fin N → ℝ)),
      ((m + 2 : ℝ)) * (S.mixedVol).toFun (fcons (Pi.single i 1) ys) =
        ((S.facetSpec i).mixedVol).toFun (fun k => S.projSupport i (ys k)) := by
    intro i ys
    let F : SymMultilinear (m + 1) N :=
      { toFun := fun zs => ((m + 2 : ℝ)) * (S.mixedVol).toFun (fcons (Pi.single i 1) zs)
        map_add := fun j zs x y => by
          rw [← mul_add]; congr 1
          have hcons : ∀ z, fcons (Pi.single i 1) (Function.update zs j z) =
              Function.update (fcons (Pi.single i 1) zs) j.succ z := fun z => by
            ext r
            refine Fin.cases ?_ ?_ r
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            · intro k
              by_cases hkj : k = j
              · subst hkj; simp
              · simp [Function.update_of_ne hkj, Function.update_of_ne ((Fin.succ_injective _).ne hkj)]
          rw [hcons, hcons, hcons, (S.mixedVol).map_add]
        map_smul := fun j zs c x => by
          have hcons : ∀ z, fcons (Pi.single i 1) (Function.update zs j z) =
              Function.update (fcons (Pi.single i 1) zs) j.succ z := fun z => by
            ext r
            refine Fin.cases ?_ ?_ r
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            · intro k
              by_cases hkj : k = j
              · subst hkj; simp
              · simp [Function.update_of_ne hkj, Function.update_of_ne ((Fin.succ_injective _).ne hkj)]
          rw [hcons, hcons, (S.mixedVol).map_smul]; ring
        symm := fun σ zs => by
          congr 1
          let σ' : Equiv.Perm (Fin (m + 2)) :=
            { toFun := Fin.cases 0 (fun k => (σ k).succ)
              invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
              left_inv := fun r => Fin.cases rfl (fun k => by simp) r
              right_inv := fun r => Fin.cases rfl (fun k => by simp) r }
          have hcomp : fcons (Pi.single i 1) (zs ∘ σ) =
              (fcons (Pi.single i 1) zs) ∘ σ' := by
            ext r
            refine Fin.cases ?_ ?_ r
            · simp [σ']
            · intro k; simp [σ']
          rw [hcomp, (S.mixedVol).symm] }
    let G : SymMultilinear (m + 1) N :=
      { toFun := fun zs => ((S.facetSpec i).mixedVol).toFun (fun k => S.projSupport i (zs k))
        map_add := fun j zs x y => by
          have harg : ∀ z, (fun k => S.projSupport i (Function.update zs j z k)) =
              Function.update (fun k => S.projSupport i (zs k)) j (S.projSupport i z) := fun z => by
            ext k a
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [Function.update_of_ne hkj]
          rw [harg, harg, harg, S.projSupport_add, ((S.facetSpec i).mixedVol).map_add]
        map_smul := fun j zs c x => by
          have harg : ∀ z, (fun k => S.projSupport i (Function.update zs j z k)) =
              Function.update (fun k => S.projSupport i (zs k)) j (S.projSupport i z) := fun z => by
            ext k a
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [Function.update_of_ne hkj]
          rw [harg, harg, S.projSupport_smul, ((S.facetSpec i).mixedVol).map_smul]
        symm := fun σ zs => by
          exact ((S.facetSpec i).mixedVol).symm σ (fun k => S.projSupport i (zs k)) }
    refine SymMultilinear.eq_of_diag_eq_on_open F G S.isOpen_inCone ⟨S.h₀, S.inCone_h₀⟩ ?_ ys
    intro h hh
    -- On `Ω`, both sides equal the derivative at `t = 0` of `t ↦ vol(P(h + t e_i))`.
    have hd1 : HasDerivAt (fun t : ℝ => (volume (S.polytope (h + t • Pi.single i 1))).toReal)
        (F.toFun (fun _ => h)) 0 := by
      have hpoly := (S.mixedVol).hasDerivAt_diag_add_smul h (Pi.single i 1)
      have hopen_t : IsOpen {t : ℝ | S.InCone (h + t • Pi.single i 1)} :=
        S.isOpen_inCone.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have h0_mem : (0 : ℝ) ∈ {t : ℝ | S.InCone (h + t • Pi.single i 1)} := by simpa using hh
      have hev : (fun t : ℝ => (volume (S.polytope (h + t • Pi.single i 1))).toReal) =ᶠ[𝓝 0]
          (fun t : ℝ => (S.mixedVol).toFun (fun _ => h + t • Pi.single i 1)) := by
        filter_upwards [hopen_t.mem_nhds h0_mem] with t ht
        exact S.mixedVol_diag_eq_vol ht
      have hval : (((m + 1 + 1 : ℕ) : ℝ) *
          (S.mixedVol).toFun (fun r => if r.val = 0 then Pi.single i 1 else h)) =
          F.toFun (fun _ => h) := by
        dsimp only [F]
        have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m + 2 : ℝ) := by push_cast; ring
        rw [hcast]
        congr 2; ext r
        refine Fin.cases ?_ ?_ r
        · simp
        · intro k; simp
      rw [← hval]
      exact hpoly.congr_of_eventuallyEq hev
    have hd2 : HasDerivAt (fun t : ℝ => (volume (S.polytope (h + t • Pi.single i 1))).toReal)
        (G.toFun (fun _ => h)) 0 :=
      S.hasDerivAt_vol_coord (fun j k hk => (S.facetSpec j).mixedVol_diag_eq_vol hk) hh i
    exact hd1.unique hd2
  -- Expand `xs 0 = ∑ i, xs 0 i • Pi.single i 1` by linearity in slot 0.
  have hx0 : xs = Function.update xs 0 (∑ i : Fin N, xs 0 i • Pi.single i (1 : ℝ)) := by
    ext r a
    refine Fin.cases ?_ ?_ r
    · simp [Finset.sum_apply, Pi.single_apply]
    · intro k; simp [Fin.succ_ne_zero]
  conv_lhs => rw [hx0, (S.mixedVol).map_sum]
  have hm2_ne : (m + 2 : ℝ) ≠ 0 := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(S.mixedVol).map_smul]
  have hcons : Function.update xs 0 (Pi.single i 1) =
      fcons (Pi.single i 1) (fun k => xs k.succ) := by
    ext r
    refine Fin.cases ?_ ?_ r
    · simp
    · intro k; simp [Fin.succ_ne_zero]
  rw [hcons]
  have hb := hbasis i (fun k => xs k.succ)
  rw [← hb]
  field_simp [hm2_ne]

/-! ## Section 3: Translation Invariance and Strict Positivity of `mixedVol` -/

/-- Translating any argument of `mixedVol` by `S.transVec a` leaves `mixedVol` unchanged
(equivalently, `mixedVol` vanishes whenever one argument is `S.transVec a`). -/
theorem mixedVol_transVec_zero {m N : ℕ} (S : SimpleSpec m N) (a : Fin (m + 1) → ℝ)
    (ys : Fin m → (Fin N → ℝ)) :
    (S.mixedVol).toFun (fcons (S.transVec a) ys) = 0 := by
  cases m with
  | zero =>
    have hconst : ∀ t : ℝ, (S.mixedVol).toFun (fun _ => S.h₀ + t • S.transVec a) =
        (S.mixedVol).toFun (fun _ => S.h₀) := fun t => by
      have htr : t • S.transVec a = S.transVec (t • a) := by
        ext i; simp [transVec, vdot_smul_right]
      rw [htr, ← S.mixedVol_diag_eq_vol (S.inCone_add_transVec S.inCone_h₀ (t • a)),
        S.volume_polytope_add_transVec, S.mixedVol_diag_eq_vol S.inCone_h₀]
    have h1 := hconst 1
    rw [one_smul] at h1
    have hadd : (S.mixedVol).toFun (fun _ => S.h₀ + S.transVec a) =
        (S.mixedVol).toFun (fun _ => S.h₀) + (S.mixedVol).toFun (fun _ => S.transVec a) := by
      have hupd : ∀ z, (fun _ : Fin 1 => z) = Function.update (fun _ : Fin 1 => S.h₀) 0 z := fun z => by
        ext r i; fin_cases r; simp
      rw [hupd (S.h₀ + S.transVec a), (S.mixedVol).map_add, ← hupd S.h₀, ← hupd (S.transVec a)]
    have hzero : (S.mixedVol).toFun (fun _ => S.transVec a) = 0 := by linarith
    convert hzero using 2
    ext r; fin_cases r; rfl
  | succ m =>
    let F : SymMultilinear (m + 1) N :=
      { toFun := fun zs => (S.mixedVol).toFun (fcons (S.transVec a) zs)
        map_add := fun j zs x y => by
          have hcons : ∀ z, fcons (S.transVec a) (Function.update zs j z) =
              Function.update (fcons (S.transVec a) zs) j.succ z := fun z => by
            ext r
            refine Fin.cases ?_ ?_ r
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            · intro k
              by_cases hkj : k = j
              · subst hkj; simp
              · simp [Function.update_of_ne hkj, Function.update_of_ne ((Fin.succ_injective _).ne hkj)]
          rw [hcons, hcons, hcons, (S.mixedVol).map_add]
        map_smul := fun j zs c x => by
          have hcons : ∀ z, fcons (S.transVec a) (Function.update zs j z) =
              Function.update (fcons (S.transVec a) zs) j.succ z := fun z => by
            ext r
            refine Fin.cases ?_ ?_ r
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            · intro k
              by_cases hkj : k = j
              · subst hkj; simp
              · simp [Function.update_of_ne hkj, Function.update_of_ne ((Fin.succ_injective _).ne hkj)]
          rw [hcons, hcons, (S.mixedVol).map_smul]
        symm := fun σ zs => by
          let σ' : Equiv.Perm (Fin (m + 2)) :=
            { toFun := Fin.cases 0 (fun k => (σ k).succ)
              invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
              left_inv := fun r => Fin.cases rfl (fun k => by simp) r
              right_inv := fun r => Fin.cases rfl (fun k => by simp) r }
          have hcomp : fcons (S.transVec a) (zs ∘ σ) =
              (fcons (S.transVec a) zs) ∘ σ' := by
            ext r; refine Fin.cases (by simp [σ']) (fun k => by simp [σ']) r
          rw [hcomp, (S.mixedVol).symm] }
    let G : SymMultilinear (m + 1) N :=
      { toFun := fun _ => 0
        map_add := fun _ _ _ _ => by ring
        map_smul := fun _ _ _ _ => by ring
        symm := fun _ _ => rfl }
    exact SymMultilinear.eq_of_diag_eq_on_open F G S.isOpen_inCone ⟨S.h₀, S.inCone_h₀⟩
      (fun h hh => by
        have hconst : (fun t : ℝ => (S.mixedVol).toFun (fun _ => h + t • S.transVec a)) =
            fun _ => (volume (S.polytope h)).toReal := by
          ext t
          have htr : t • S.transVec a = S.transVec (t • a) := by
            ext i; simp [transVec, vdot_smul_right]
          rw [htr, ← S.mixedVol_diag_eq_vol (S.inCone_add_transVec hh (t • a)),
            S.volume_polytope_add_transVec]
        have hd1 := (S.mixedVol).hasDerivAt_diag_add_smul h (S.transVec a)
        have hd2 : HasDerivAt (fun t : ℝ => (S.mixedVol).toFun (fun _ => h + t • S.transVec a)) 0 0 := by
          rw [hconst]; exact hasDerivAt_const 0 _
        have h0 := hd1.unique hd2
        have hne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmul0 := (mul_eq_zero.mp h0).resolve_left hne
        change (S.mixedVol).toFun (fcons (S.transVec a) (fun _ => h)) = 0
        convert hmul0 using 2
        ext r; refine Fin.cases (by simp) (fun k => by simp) r) ys

/-- Strict positivity of `mixedVol` when all arguments lie in the open cone `Ω`. -/
theorem mixedVol_pos : ∀ {m N : ℕ} (S : SimpleSpec m N)
    (hs : Fin (m + 1) → (Fin N → ℝ)),
    (∀ r : Fin (m + 1), S.InCone (hs r)) → 0 < (S.mixedVol).toFun hs
  | 0, _, S, hs, hhs => by
    have hdiag : hs = fun _ => hs 0 := by ext r i; fin_cases r; rfl
    rw [hdiag, ← S.mixedVol_diag_eq_vol (hhs 0)]
    exact S.volume_polytope_pos (hhs 0)
  | m + 1, N, S, hs, hhs => by
    -- Translate `hs 0` by an interior point `z₀` so `h' = hs 0 + transVec (-z₀)` is strictly positive.
    obtain ⟨z₀, hz₀⟩ := S.exists_interior_point (hhs 0)
    let h' : Fin N → ℝ := hs 0 + S.transVec (-z₀)
    have hh'_pos : ∀ i : Fin N, 0 < h' i := fun i => by
      dsimp only [h', transVec, Pi.add_apply]
      rw [show (-z₀) = (-1 : ℝ) • z₀ by ext r; simp, vdot_smul_right]
      linarith [hz₀ i]
    have hsame : (S.mixedVol).toFun hs =
        (S.mixedVol).toFun (fcons h' (fun k => hs k.succ)) := by
      have hcons1 : hs = fcons (hs 0) (fun k => hs k.succ) := by
        funext r; exact Fin.cases rfl (fun _ => rfl) r
      have hupd : ∀ z, fcons z (fun k => hs k.succ) =
          Function.update (fcons (hs 0) (fun k => hs k.succ)) 0 z := fun z => by
        funext r; refine Fin.cases (by simp) (fun k => by simp [Fin.succ_ne_zero]) r
      conv_rhs => rw [hupd h']
      rw [(S.mixedVol).map_add, ← hupd (hs 0), ← hupd (S.transVec (-z₀)),
        S.mixedVol_transVec_zero (-z₀), add_zero, ← hcons1]
    rw [hsame, S.mixedVol_facet_eq]
    have hpos_m : (0 : ℝ) < ((m + 2 : ℝ))⁻¹ := by positivity
    refine mul_pos hpos_m ?_
    -- `Fin N` is nonempty because `S.V` is nonempty and every `v ∈ S.V` has `v.card = m + 2 > 0`.
    obtain ⟨v₀, hv₀⟩ := S.V_nonempty
    have hv₀_ne : v₀.Nonempty := Finset.card_pos.mp (by rw [S.V_card v₀ hv₀]; omega)
    obtain ⟨i₀, _⟩ := hv₀_ne
    refine Finset.sum_pos (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀⟩
    have hterm_pos : 0 < ((S.facetSpec i).mixedVol).toFun
        (fun k => S.projSupport i (hs k.succ)) :=
      mixedVol_pos (S.facetSpec i) (fun k => S.projSupport i (hs k.succ))
        (fun k => S.inCone_facetSpec i (hhs k.succ))
    exact mul_pos (hh'_pos i) hterm_pos

/-! ## Section 4: Simplex-Walk Connectedness of the Facet-Ridge Graph -/

/-- For `m + 2 ≥ 2`, the facet-ridge adjacency graph `S.adjFacets` of `SimpleSpec (m + 1) N`
is connected. Proved by a pure linear-algebra simplex walk on the 1-skeleton toward a
target vertex `v_target`. -/
theorem facetAdj_connected {m N : ℕ} (S : SimpleSpec (m + 1) N) :
    ∀ i j : Fin N, Relation.ReflTransGen (fun a b => b ∈ S.adjFacets a) i j := by
  let h := S.h₀
  have hh : S.InCone h := S.inCone_h₀
  -- Any two facets sharing a vertex are connected in 0 or 1 step.
  have hsame_v : ∀ {v : Finset (Fin N)}, v ∈ S.V → ∀ {a b : Fin N}, a ∈ v → b ∈ v →
      Relation.ReflTransGen (fun x y => y ∈ S.adjFacets x) a b := by
    intro v hv a b ha hb
    by_cases hab : a = b
    · subst hab; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hab, v, hv, ha, hb⟩)
  -- Vertex connectedness: every vertex `v ∈ S.V` has a vertex-edge path (sharing a facet!) to `v_t`.
  obtain ⟨vt, hvt⟩ := S.V_nonempty
  let c : Fin (m + 2) → ℝ := ∑ a ∈ vt, S.u a
  let score (v : Finset (Fin N)) : ℝ :=
    if hv : v ∈ S.V then vdot c (vertOf S.u v (S.V_card v hv) h) else 0
  have hscore_lt_vt : ∀ v (hv : v ∈ S.V), v ≠ vt → score v < score vt := by
    intro v hv hne
    have hnot_sub : ¬ (vt ⊆ v) := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [S.V_card v hv, S.V_card vt hvt])).symm
    obtain ⟨a₀, ha₀_vt, ha₀_not_v⟩ := Finset.not_subset.mp hnot_sub
    simp only [score, hv, hvt, ↓reduceDIte, c, vdot_sum_left]
    refine Finset.sum_lt_sum (fun a ha => ?_) ⟨a₀, ha₀_vt, ?_⟩
    · rw [vertOf_vdot_mem S.u vt (S.V_card vt hvt) (S.V_indep vt hvt) h ha]
      exact S.vert_mem_polytope hh hv a
    · rw [vertOf_vdot_mem S.u vt (S.V_card vt hvt) (S.V_indep vt hvt) h ha₀_vt]
      exact hh v hv a₀ ha₀_not_v
  -- Simplex pivot step: from any `v ∈ S.V` with `v ≠ vt`, there is `v' ∈ S.V` sharing `m + 1 ≥ 1`
  -- facets with `v` and having `score v < score v'`.
  have hpivot : ∀ v (hv : v ∈ S.V), v ≠ vt →
      ∃ v' ∈ S.V, (v ∩ v').Nonempty ∧ score v < score v' := by
    intro v hv hne
    have hv_ne : v.Nonempty := Finset.card_pos.mp (by rw [S.V_card v hv]; omega)
    have : Nonempty v := hv_ne.coe_sort
    -- Express `c = ∑ a ∈ v, α a • S.u a` using the basis `{S.u a | a ∈ v}` of `ℝ^{m+2}`.
    have hspan : Submodule.span ℝ (Set.range (fun a : v => S.u a.1)) = ⊤ :=
      LinearIndependent.span_eq_top_of_card_eq_finrank (S.V_indep v hv)
        (by rw [Fintype.card_coe, S.V_card v hv]; simp)
    let bV : Module.Basis v ℝ (Fin (m + 2) → ℝ) := Module.Basis.mk (S.V_indep v hv) (le_of_eq hspan.symm)
    let α : v → ℝ := fun a => bV.repr c a
    have hc_eq : c = ∑ a : v, α a • S.u a.1 := by
      have hr := (bV.sum_repr c).symm
      simpa [bV, α] using hr
    -- Cannot have `∀ a : v, 0 ≤ α a`, else `vert v h` maximizes `vdot c ·` over `P(h)`, contradicting `score v < score vt`.
    have hex_neg : ∃ a₀ : v, α a₀ < 0 := by
      by_contra hall
      push Not at hall
      let α_ext : Fin N → ℝ := fun i => if hi : i ∈ v then α ⟨i, hi⟩ else 0
      have hc_sum : c = ∑ i ∈ v, α_ext i • S.u i := by
        rw [hc_eq, ← Finset.sum_coe_sort v (fun i => α_ext i • S.u i)]
        refine Finset.sum_congr rfl fun a _ => by simp [α_ext]
      have hmax := S.normal_cone_max hv (fun i => by dsimp only [α_ext]; split_ifs; exact hall _; exact le_rfl)
        hc_sum (S.vert_mem_polytope hh hvt)
      have hlt := hscore_lt_vt v hv hne
      simp only [score, hv, hvt, ↓reduceDIte] at hlt
      linarith
    obtain ⟨a₀, ha₀_neg⟩ := hex_neg
    -- Edge direction `d` solving `vdot (S.u a₀) d = -1` and `vdot (S.u a) d = 0` for `a ∈ v \ {a₀}`.
    let d : Fin (m + 2) → ℝ := vertOf S.u v (S.V_card v hv) (fun i => if i = a₀.1 then -1 else 0)
    have hd_a₀ : vdot (S.u a₀.1) d = -1 := by
      simpa using vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv)
        (fun i => if i = a₀.1 then -1 else 0) a₀.2
    have hd_rest : ∀ a ∈ v, a ≠ a₀.1 → vdot (S.u a) d = 0 := fun a ha hane => by
      simpa [hane] using vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv)
        (fun i => if i = a₀.1 then -1 else 0) ha
    have hcd_pos : 0 < vdot c d := by
      rw [hc_eq, vdot_sum_left, Finset.sum_eq_single a₀]
      · rw [vdot_smul_left, hd_a₀]; linarith
      · intro a _ ha; rw [vdot_smul_left, hd_rest a.1 a.2 (fun h => ha (Subtype.ext h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hd_ne : d ≠ 0 := fun h0 => by rw [h0, vdot_zero_right] at hcd_pos; linarith
    have hdd_pos : 0 < vdot d d :=
      lt_of_le_of_ne (vdot_self_nonneg d) (fun h => hd_ne (vdot_self_eq_zero.mp h.symm))
    -- Ray `p + t • d` must exit the compact polytope `S.polytope h`.
    set p := vertOf S.u v (S.V_card v hv) h
    let exitFacets : Finset (Fin N) := Finset.univ.filter (fun b => b ∉ v ∧ 0 < vdot (S.u b) d)
    have hexit_ne : exitFacets.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall_stay : ∀ t : ℝ, 0 ≤ t → p + t • d ∈ S.polytope h := by
        intro t ht b
        rw [vdot_add_right, vdot_smul_right]
        by_cases hbv : b ∈ v
        · by_cases hba : b = a₀.1
          · subst hba
            rw [vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h a₀.2, hd_a₀]
            linarith
          · rw [vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hbv,
              hd_rest b hbv hba, mul_zero, add_zero]
        · have hnot : b ∉ exitFacets := by rw [hempty]; exact Finset.notMem_empty b
          have hle0 : vdot (S.u b) d ≤ 0 := by
            by_contra hpos; push Not at hpos
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbv, hpos⟩)
          have hlt := hh v hv b hbv
          nlinarith
      -- Contradicts compactness (boundedness) of `S.polytope h` along `vdot d ·`.
      have hbd : BddAbove ((vdot d) '' S.polytope h) :=
        ((S.polytope_isCompact h).image (continuous_vdot_right d)).bddAbove
      obtain ⟨B, hB⟩ := hbd
      set T := max 0 ((B - vdot d p + 1) / vdot d d)
      have hmem := hall_stay T (le_max_left _ _)
      have hle := hB ⟨p + T • d, hmem, rfl⟩
      rw [vdot_add_right, vdot_smul_right] at hle
      have hT_ge : (B - vdot d p + 1) / vdot d d ≤ T := le_max_right _ _
      have hmul := (div_le_iff₀ hdd_pos).mp hT_ge
      linarith
    -- Minimum exit time `t_* > 0`.
    let exitTime (b : Fin N) : ℝ := (h b - vdot (S.u b) p) / vdot (S.u b) d
    obtain ⟨b_star, hb_star_mem, hb_star_min⟩ := Finset.exists_min_image exitFacets exitTime hexit_ne
    set t_star : ℝ := exitTime b_star
    have hb_star_props : b_star ∉ v ∧ 0 < vdot (S.u b_star) d := (Finset.mem_filter.mp hb_star_mem).2
    have ht_star_pos : 0 < t_star :=
      div_pos (sub_pos.mpr (hh v hv b_star hb_star_props.1)) hb_star_props.2
    -- `z_star := p + t_star • d ∈ S.polytope h`.
    set z_star : Fin (m + 2) → ℝ := p + t_star • d
    have hz_star_mem : z_star ∈ S.polytope h := by
      intro b
      dsimp only [z_star]
      rw [vdot_add_right, vdot_smul_right]
      by_cases hbv : b ∈ v
      · by_cases hba : b = a₀.1
        · subst hba
          rw [vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h a₀.2, hd_a₀]
          linarith
        · rw [vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hbv,
            hd_rest b hbv hba, mul_zero, add_zero]
      · by_cases hpos : 0 < vdot (S.u b) d
        · have hbmem : b ∈ exitFacets := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbv, hpos⟩
          have hle := hb_star_min b hbmem
          have hmul := (le_div_iff₀ hpos).mp hle
          linarith
        · push Not at hpos
          have hlt := hh v hv b hbv
          nlinarith
    -- Locate the adjacent vertex `v' ∈ S.V` containing `v.erase a₀.1` with `vert v' h = z_star`
    -- by covering `w_ε := (∑ a ∈ v.erase a₀.1, S.u a) + ε • d` for small `ε > 0`.
    let edgeFacets : Finset (Fin N) := v.erase a₀.1
    let w₀ : Fin (m + 2) → ℝ := ∑ a ∈ edgeFacets, S.u a
    have hw₀_z : vdot w₀ z_star = ∑ a ∈ edgeFacets, h a := by
      rw [vdot_sum_left]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_erase] at ha
      dsimp only [z_star]
      rw [vdot_add_right, vdot_smul_right,
        vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h ha.2,
        hd_rest a ha.2 ha.1, mul_zero, add_zero]
    have hw₀_lt : ∀ v' (hv' : v' ∈ S.V), ¬ (edgeFacets ⊆ v') →
        vdot w₀ (vertOf S.u v' (S.V_card v' hv') h) < ∑ a ∈ edgeFacets, h a := by
      intro v' hv' hns
      obtain ⟨a₁, ha₁_e, ha₁_nv'⟩ := Finset.not_subset.mp hns
      rw [vdot_sum_left]
      refine Finset.sum_lt_sum (fun a _ => S.vert_mem_polytope hh hv' a)
        ⟨a₁, ha₁_e, hh v' hv' a₁ ha₁_nv'⟩
    -- Choose `ε > 0` small enough that no `v'` missing `edgeFacets` can beat `z_star` on `w₀ + ε • d`.
    let badV := S.V.filter (fun v' => ¬ (edgeFacets ⊆ v'))
    let epsBounds : Finset ℝ := badV.image (fun v' =>
      if hv' : v' ∈ S.V then
        (|vdot d (vertOf S.u v' (S.V_card v' hv') h) - vdot d z_star| + 1) /
          ((∑ a ∈ edgeFacets, h a) - vdot w₀ (vertOf S.u v' (S.V_card v' hv') h))
      else 1)
    set M_eps : ℝ := max 1 (epsBounds.fold max 0 id + 1)
    have hM_eps_pos : 0 < M_eps := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set ε : ℝ := M_eps⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr hM_eps_pos
    obtain ⟨v', hv', β, hβ_nn, _, hw_cov⟩ := S.V_cover (w₀ + ε • d)
    have hedge_sub : edgeFacets ⊆ v' := by
      by_contra hns
      have hmax := S.normal_cone_max hv' hβ_nn hw_cov hz_star_mem
      have hden_pos : 0 < (∑ a ∈ edgeFacets, h a) - vdot w₀ (vertOf S.u v' (S.V_card v' hv') h) :=
        sub_pos.mpr (hw₀_lt v' hv' hns)
      have hmem_eb : ((|vdot d (vertOf S.u v' (S.V_card v' hv') h) - vdot d z_star| + 1) /
          ((∑ a ∈ edgeFacets, h a) - vdot w₀ (vertOf S.u v' (S.V_card v' hv') h))) ∈ epsBounds := by
        refine Finset.mem_image.mpr ⟨v', Finset.mem_filter.mpr ⟨hv', hns⟩, ?_⟩
        simp only [hv', ↓reduceDIte]
      have hle_M : (|vdot d (vertOf S.u v' (S.V_card v' hv') h) - vdot d z_star| + 1) /
          ((∑ a ∈ edgeFacets, h a) - vdot w₀ (vertOf S.u v' (S.V_card v' hv') h)) < M_eps := by
        have h1 : (|vdot d (vertOf S.u v' (S.V_card v' hv') h) - vdot d z_star| + 1) /
            ((∑ a ∈ edgeFacets, h a) - vdot w₀ (vertOf S.u v' (S.V_card v' hv') h)) ≤
            epsBounds.fold max 0 id := (Finset.le_fold_max _).mpr (Or.inr ⟨_, hmem_eb, le_rfl⟩)
        have h2 : epsBounds.fold max 0 id + 1 ≤ M_eps := le_max_right _ _
        linarith
      have hmul := (div_lt_iff₀ hden_pos).mp hle_M
      -- Multiply by `ε = M_eps⁻¹ > 0`:
      have hdiff_lt : ε * (vdot d (vertOf S.u v' (S.V_card v' hv') h) - vdot d z_star) <
          (∑ a ∈ edgeFacets, h a) - vdot w₀ (vertOf S.u v' (S.V_card v' hv') h) := by
        have habs : vdot d (vertOf S.u v' (S.V_card v' hv') h) - vdot d z_star ≤
            |vdot d (vertOf S.u v' (S.V_card v' hv') h) - vdot d z_star| := le_abs_self _
        have hstep : ε * (|vdot d (vertOf S.u v' (S.V_card v' hv') h) - vdot d z_star| + 1) <
            (∑ a ∈ edgeFacets, h a) - vdot w₀ (vertOf S.u v' (S.V_card v' hv') h) := by
          have := mul_lt_mul_of_pos_left hmul hε_pos
          rw [← mul_assoc, inv_mul_cancel₀ hM_eps_pos.ne', one_mul] at this
          linarith
        nlinarith
      rw [vdot_add_left, vdot_smul_left, vdot_add_left, vdot_smul_left, hw₀_z] at hmax
      linarith
    -- Now `p' := vert v' h` satisfies `∀ a ∈ edgeFacets, vdot (S.u a) p' = h a`,
    -- so `p' - p` is orthogonal to `edgeFacets`, hence `p' = p + t' • d` for some `t'`.
    set p' := vertOf S.u v' (S.V_card v' hv') h
    set t' : ℝ := -(vdot (S.u a₀.1) (p' - p))
    have hp'_eq : p' = p + t' • d := by
      have hdiff : p' - p = t' • d := by
        -- Show `vdot (S.u a) (p' - p) = vdot (S.u a) (t' • d)` for all `a ∈ v`, then use `vertOf_unique`.
        have h1 : p' - p = vertOf S.u v (S.V_card v hv) (fun i => vdot (S.u i) (p' - p)) :=
          vertOf_unique S.u v (S.V_card v hv) (S.V_indep v hv) _ _ (fun _ _ => rfl)
        have h2 : t' • d = vertOf S.u v (S.V_card v hv) (fun i => vdot (S.u i) (p' - p)) := by
          refine vertOf_unique S.u v (S.V_card v hv) (S.V_indep v hv) _ _ fun a ha => ?_
          rw [vdot_smul_right]
          by_cases hba : a = a₀.1
          · subst hba; rw [hd_a₀]; dsimp only [t']; ring
          · rw [hd_rest a ha hba, mul_zero, vdot_sub_right,
              vertOf_vdot_mem S.u v' (S.V_card v' hv') (S.V_indep v' hv') h
                (hedge_sub (Finset.mem_erase.mpr ⟨hba, ha⟩)),
              vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h ha, sub_self]
        rw [h1, h2]
      ext r
      have := congr_fun hdiff r
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    -- Since `p'` maximizes `vdot (w₀ + ε • d) ·` over `P(h)` and `z_star = p + t_star • d ∈ P(h)`,
    -- we have `vdot d p' ≥ vdot d z_star`, hence `t' ≥ t_star > 0`!
    have ht'_ge : t_star ≤ t' := by
      have hmax := S.normal_cone_max hv' hβ_nn hw_cov hz_star_mem
      have hw₀_p' : vdot w₀ p' = ∑ a ∈ edgeFacets, h a := by
        rw [vdot_sum_left]
        refine Finset.sum_congr rfl fun a ha =>
          vertOf_vdot_mem S.u v' (S.V_card v' hv') (S.V_indep v' hv') h (hedge_sub ha)
      rw [vdot_add_left, vdot_smul_left, vdot_add_left, vdot_smul_left, hw₀_z, hw₀_p'] at hmax
      have hdp : vdot d z_star ≤ vdot d p' := by nlinarith
      dsimp only [z_star] at hdp
      rw [hp'_eq, vdot_add_right, vdot_smul_right, vdot_add_right, vdot_smul_right] at hdp
      nlinarith
    have hscore_inc : score v < score v' := by
      simp only [score, hv, hv', ↓reduceDIte]
      change vdot c p < vdot c p'
      rw [hp'_eq, vdot_add_right, vdot_smul_right]
      nlinarith
    -- `edgeFacets ⊆ v ∩ v'` has cardinality `m + 1 ≥ 1`, so `(v ∩ v').Nonempty`!
    have hedge_ne : edgeFacets.Nonempty := Finset.card_pos.mp (by
      have := Finset.card_erase_add_one a₀.2
      have hcard := S.V_card v hv
      dsimp only [edgeFacets]
      omega)
    obtain ⟨a₁, ha₁⟩ := hedge_ne
    refine ⟨v', hv', ⟨a₁, Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp ha₁).2, hedge_sub ha₁⟩⟩,
      hscore_inc⟩
  -- Strong induction on the number of vertices with strictly higher score connects every vertex to `vt`.
  have hwalk : ∀ (k : ℕ) (v : Finset (Fin N)), (hv : v ∈ S.V) →
      (S.V.filter (fun w => score v < score w)).card ≤ k →
      ∀ a ∈ v, ∀ b ∈ vt, Relation.ReflTransGen (fun x y => y ∈ S.adjFacets x) a b := by
    intro k
    induction k with
    | zero =>
      intro v hv hcard a ha b hb
      by_cases hveq : v = vt
      · subst hveq; exact hsame_v hv ha hb
      · exfalso
        have hmem : vt ∈ S.V.filter (fun w => score v < score w) :=
          Finset.mem_filter.mpr ⟨hvt, hscore_lt_vt v hv hveq⟩
        have hpos := Finset.card_pos.mpr ⟨vt, hmem⟩
        omega
    | succ k ih =>
      intro v hv hcard a ha b hb
      by_cases hveq : v = vt
      · subst hveq; exact hsame_v hv ha hb
      · obtain ⟨v', hv', ⟨a₁, ha₁_inter⟩, hsc_lt⟩ := hpivot v hv hveq
        have hsub : S.V.filter (fun w => score v' < score w) ⊂
            S.V.filter (fun w => score v < score w) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨v', Finset.mem_filter.mpr ⟨hv', hsc_lt⟩,
              by simp⟩
          · intro w hw
            rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, lt_trans hsc_lt hw.2⟩
        have hcard' : (S.V.filter (fun w => score v' < score w)).card ≤ k := by
          have hlt := Finset.card_lt_card hsub
          omega
        rw [Finset.mem_inter] at ha₁_inter
        exact (hsame_v hv ha ha₁_inter.1).trans (ih v' hv' hcard' a₁ ha₁_inter.2 b hb)
  -- Connect arbitrary `i, j : Fin N` via `vt`.
  intro i j
  obtain ⟨vi, hvi, hivi⟩ := S.facet_used i
  obtain ⟨vj, hvj, hjvj⟩ := S.facet_used j
  have hvt_ne : vt.Nonempty := Finset.card_pos.mp (by rw [S.V_card vt hvt]; omega)
  obtain ⟨a_t, ha_t⟩ := hvt_ne
  have hi_to_t := hwalk S.V.card vi hvi (Finset.card_le_card (Finset.filter_subset _ _)) i hivi a_t ha_t
  have hj_to_t := hwalk S.V.card vj hvj (Finset.card_le_card (Finset.filter_subset _ _)) j hjvj a_t ha_t
  -- Symmetry of `ReflTransGen` since `adjFacets` is symmetric.
  have hsymm : ∀ {x y : Fin N},
      Relation.ReflTransGen (fun a b => b ∈ S.adjFacets a) x y →
      Relation.ReflTransGen (fun a b => b ∈ S.adjFacets a) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact (Relation.ReflTransGen.single (S.adjFacets_symm hbc)).trans ih
  exact hi_to_t.trans (hsymm hj_to_t)

/-! ## Section 5: Alexandrov-Fenchel Induction (`mixedVol_hyperbolic`) -/

/-- Helper: `projSupport i (Pi.single j 1)` vanishes when `j ≠ i` and `j ∉ S.adjFacets i`,
and equals `(S.adjSin i j)⁻¹ • Pi.single ((S.adjEquiv i).symm ⟨j, hj⟩) 1` when `j ∈ S.adjFacets i`. -/
lemma projSupport_single_of_not_adj {m N : ℕ} (S : SimpleSpec (m + 1) N) {i j : Fin N}
    (hji : j ≠ i) (hnot : j ∉ S.adjFacets i) :
    S.projSupport i (Pi.single j 1) = 0 := by
  ext k
  have hne : (S.adjEquiv i k).1 ≠ j := fun h => hnot (h ▸ (S.adjEquiv i k).2)
  simp only [projSupport, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hji.symm, zero_mul, sub_self,
    zero_div, Pi.zero_apply]

lemma projSupport_single_of_adj {m N : ℕ} (S : SimpleSpec (m + 1) N) {i j : Fin N}
    (hij : j ∈ S.adjFacets i) :
    S.projSupport i (Pi.single j 1) =
      (S.adjSin i j)⁻¹ • Pi.single ((S.adjEquiv i).symm ⟨j, hij⟩) 1 := by
  have hji : j ≠ i := (Finset.mem_filter.mp hij).2.1
  ext k
  simp only [projSupport, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hji.symm,
    zero_mul, sub_zero]
  by_cases hk : k = (S.adjEquiv i).symm ⟨j, hij⟩
  · subst hk
    simp [div_eq_mul_inv]
  · have hne : (S.adjEquiv i k).1 ≠ j := by
      intro heq
      apply hk
      have hsub : S.adjEquiv i k = ⟨j, hij⟩ := Subtype.ext heq
      simpa [hsub] using ((S.adjEquiv i).symm_apply_apply k).symm
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk]

/-- 2D base case (`SimpleSpec 1 N`): for all `x ∈ ℝ^N` and `k ∈ Ω`,
`V(x, x) * V(k, k) ≤ V(x, k)^2`. -/
lemma mixedVol_hyperbolic_dim2 {N : ℕ} (S : SimpleSpec 1 N)
    (x : Fin N → ℝ) {k : Fin N → ℝ} (hk : S.InCone k) :
    (S.mixedVol).toFun (fun _ => x) * (S.mixedVol).toFun (fun _ => k) ≤
      ((S.mixedVol).toFun (fcons x (fun _ => k))) ^ 2 := by
  -- First prove for `h ∈ Ω`: `V(h, h) * V(k, k) ≤ V(h, k)^2` using 2D Brunn-Minkowski.
  have hcone_ineq : ∀ h : Fin N → ℝ, S.InCone h →
      (S.mixedVol).toFun (fun _ => h) * (S.mixedVol).toFun (fun _ => k) ≤
        ((S.mixedVol).toFun (fcons h (fun _ => k))) ^ 2 := by
    intro h hh
    set a := (S.mixedVol).toFun (fun _ => h)
    set b := (S.mixedVol).toFun (fcons h (fun _ => k))
    set c := (S.mixedVol).toFun (fun _ => k)
    have ha_pos : 0 < a := S.mixedVol_pos (fun _ => h) (fun _ => hh)
    have hc_pos : 0 < c := S.mixedVol_pos (fun _ => k) (fun _ => hk)
    set t := Real.sqrt (c / a)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hc_pos ha_pos)
    have ht_sq : t ^ 2 = c / a := Real.sq_sqrt (le_of_lt (div_pos hc_pos ha_pos))
    let h' := t • h
    have hh' : S.InCone h' := S.inCone_smul ht_pos hh
    let mid := ((1 / 2 : ℝ)) • h' + ((1 / 2 : ℝ)) • k
    have hmid : S.InCone mid :=
      S.inCone_add (S.inCone_smul (by norm_num) hh') (S.inCone_smul (by norm_num) hk)
    -- Brunn-Minkowski at `θ = 1/2` on `P(h')` and `P(k)`.
    have hbm := brunn_minkowski_pi (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (S.polytope_measurableSet h') (S.polytope_measurableSet k) (S.polytope_measurableSet mid)
      (fun u hu v hv i => by
        rw [vdot_add_right, vdot_smul_right, vdot_smul_right]
        dsimp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : (1 - (1 / 2 : ℝ)) * vdot (S.u i) u ≤ (1 / 2 : ℝ) * h' i := by
          linarith [mul_le_mul_of_nonneg_left (hu i) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h2 : (1 / 2 : ℝ) * vdot (S.u i) v ≤ (1 / 2 : ℝ) * k i :=
          mul_le_mul_of_nonneg_left (hv i) (by norm_num)
        linarith)
    have hbm_real : ((volume (S.polytope h')).toReal) ^ (1 / 2 : ℝ) *
        ((volume (S.polytope k)).toReal) ^ (1 / 2 : ℝ) ≤ (volume (S.polytope mid)).toReal := by
      have h1sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
      rw [h1sub] at hbm
      have hto := ENNReal.toReal_mono (S.polytope_volume_lt_top mid).ne hbm
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto
      exact hto
    -- Compute `vol(P(h')) = t^2 a = c`, `vol(P(k)) = c`, `vol(P(mid)) = (c + 2 t b + c) / 4`.
    have hvol_h' : (volume (S.polytope h')).toReal = c := by
      rw [S.volume_polytope_smul ht_pos h, S.mixedVol_diag_eq_vol hh]
      change t ^ 2 * a = c
      rw [ht_sq]; field_simp [ha_pos.ne']
    have hvol_k : (volume (S.polytope k)).toReal = c := S.mixedVol_diag_eq_vol hk
    have hvol_mid : (volume (S.polytope mid)).toReal = (c + 2 * t * b + c) / 4 := by
      rw [S.mixedVol_diag_eq_vol hmid]
      -- Expand `V(mid, mid)` using bilinearity and symmetry.
      have hexp : ∀ u v : Fin N → ℝ,
          (S.mixedVol).toFun (fun _ => u + v) =
            (S.mixedVol).toFun (fun _ => u) + 2 * (S.mixedVol).toFun (fcons u (fun _ => v)) +
              (S.mixedVol).toFun (fun _ => v) := by
        intro u v
        have h := (S.mixedVol).diag_add_smul u v 1
        rw [one_smul, Fin.sum_univ_three] at h
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h
        have h0 : (fun r : Fin 2 => if r.val < 0 then v else u) = fun _ => u := by
          ext r i; simp
        have h1 : (fun r : Fin 2 => if r.val < 1 then v else u) = fcons v (fun _ => u) := by
          funext r; fin_cases r <;> rfl
        have h2 : (fun r : Fin 2 => if r.val < 2 then v else u) = fun _ => v := by
          funext r; fin_cases r <;> rfl
        have hsym : (S.mixedVol).toFun (fcons v (fun _ => u)) =
            (S.mixedVol).toFun (fcons u (fun _ => v)) := by
          have hcomp : fcons v (fun _ : Fin 1 => u) =
              (fcons u (fun _ : Fin 1 => v)) ∘ Equiv.swap (0 : Fin 2) 1 := by
            funext r; fin_cases r <;> rfl
          rw [hcomp, (S.mixedVol).symm]
        rw [h0, h1, h2, hsym] at h
        norm_num at h
        linarith
      have hsc2 : ∀ (r : ℝ) (u : Fin N → ℝ),
          (S.mixedVol).toFun (fun _ => r • u) = r ^ 2 * (S.mixedVol).toFun (fun _ => u) := by
        intro r u
        have h0 : (fun _ : Fin 2 => r • u) = Function.update (fun _ : Fin 2 => r • u) 0 (r • u) := by
          funext j; fin_cases j <;> simp
        have h1 : Function.update (fun _ : Fin 2 => r • u) 0 u =
            Function.update (fun _ : Fin 2 => u) 1 (r • u) := by
          funext j; fin_cases j <;> simp
        have h2 : Function.update (fun _ : Fin 2 => u) 1 u = fun _ => u := by
          funext j; fin_cases j <;> simp
        conv_lhs => rw [h0]
        rw [(S.mixedVol).map_smul, h1, (S.mixedVol).map_smul, h2]
        ring
      have hsc_mix : ∀ (r₁ r₂ : ℝ) (u v : Fin N → ℝ),
          (S.mixedVol).toFun (fcons (r₁ • u) (fun _ => r₂ • v)) =
            r₁ * r₂ * (S.mixedVol).toFun (fcons u (fun _ => v)) := by
        intro r₁ r₂ u v
        have h0 : fcons (r₁ • u) (fun _ : Fin 1 => r₂ • v) =
            Function.update (fcons (r₁ • u) (fun _ : Fin 1 => r₂ • v)) 0 (r₁ • u) := by
          funext j; fin_cases j <;> rfl
        have h1 : Function.update (fcons (r₁ • u) (fun _ : Fin 1 => r₂ • v)) 0 u =
            Function.update (fcons u (fun _ : Fin 1 => v)) 1 (r₂ • v) := by
          funext j; fin_cases j <;> rfl
        have h2 : Function.update (fcons u (fun _ : Fin 1 => v)) 1 v =
            fcons u (fun _ : Fin 1 => v) := by
          funext j; fin_cases j <;> rfl
        conv_lhs => rw [h0]
        rw [(S.mixedVol).map_smul, h1, (S.mixedVol).map_smul, h2]
        ring
      have hsc_left : ∀ (r₁ : ℝ) (u v : Fin N → ℝ),
          (S.mixedVol).toFun (fcons (r₁ • u) (fun _ => v)) =
            r₁ * (S.mixedVol).toFun (fcons u (fun _ => v)) := by
        intro r₁ u v
        have h1 := hsc_mix r₁ 1 u v
        simpa using h1
      dsimp only [mid, h']
      rw [hexp, hsc2, hsc2, hsc2, hsc_mix (1 / 2) (1 / 2), hsc_left t]
      change (1 / 2) ^ 2 * (t ^ 2 * a) + 2 * (1 / 2 * (1 / 2) * (t * b)) + (1 / 2) ^ 2 * c =
        (c + 2 * t * b + c) / 4
      rw [ht_sq]; field_simp [ha_pos.ne']; ring
    rw [hvol_h', hvol_k, hvol_mid] at hbm_real
    have hpow_c : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by
      rw [← Real.rpow_add hc_pos]
      norm_num
    rw [hpow_c] at hbm_real
    have hctb : c ≤ t * b := by linarith
    have hsq : c ^ 2 ≤ (t * b) ^ 2 := by
      nlinarith [hc_pos]
    have htb_sq : (t * b) ^ 2 = (c / a) * b ^ 2 := by
      rw [mul_pow, ht_sq]
    rw [htb_sq] at hsq
    have hfinal : c ^ 2 * a ≤ c * b ^ 2 := by
      have := (le_div_iff₀ ha_pos).mp (by
        calc c ^ 2 ≤ (c / a) * b ^ 2 := hsq
          _ = c * b ^ 2 / a := by ring)
      linarith
    nlinarith [hc_pos]
  -- Extend from `h ∈ Ω` to arbitrary `x : Fin N → ℝ` via `k + ε • x ∈ Ω` for small `ε > 0`.
  have hopen_eps : IsOpen {ε : ℝ | S.InCone (k + ε • x)} :=
    S.isOpen_inCone.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ {ε : ℝ | S.InCone (k + ε • x)} := by simpa using hk
  rw [Metric.isOpen_iff] at hopen_eps
  obtain ⟨δ, hδ_pos, hball⟩ := hopen_eps 0 h0_mem
  set ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_cone : S.InCone (k + ε • x) :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp only [ε]; linarith)
  have hineq := hcone_ineq (k + ε • x) hε_cone
  -- Expand both sides in `ε`:
  have hmix : (S.mixedVol).toFun (fcons (k + ε • x) (fun _ => k)) =
      (S.mixedVol).toFun (fun _ => k) + ε * (S.mixedVol).toFun (fcons x (fun _ => k)) := by
    have h0 : ∀ z, fcons z (fun _ : Fin 1 => k) =
        Function.update (fun _ : Fin 2 => k) 0 z := fun z => by
      funext r; fin_cases r <;> rfl
    rw [h0 (k + ε • x), (S.mixedVol).map_add, (S.mixedVol).map_smul, ← h0 k, ← h0 x]
    have hk_eq : fcons k (fun _ : Fin 1 => k) = fun _ => k := by
      funext r; fin_cases r <;> rfl
    rw [hk_eq]
  have hdiag : (S.mixedVol).toFun (fun _ => k + ε • x) =
      (S.mixedVol).toFun (fun _ => k) + 2 * ε * (S.mixedVol).toFun (fcons x (fun _ => k)) +
        ε ^ 2 * (S.mixedVol).toFun (fun _ => x) := by
    have h := (S.mixedVol).diag_add_smul k x ε
    rw [Fin.sum_univ_three] at h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h
    have h0 : (fun r : Fin 2 => if r.val < 0 then x else k) = fun _ => k := by funext r; simp
    have h1 : (fun r : Fin 2 => if r.val < 1 then x else k) = fcons x (fun _ => k) := by
      funext r; fin_cases r <;> rfl
    have h2 : (fun r : Fin 2 => if r.val < 2 then x else k) = fun _ => x := by
      funext r; fin_cases r <;> rfl
    rw [h0, h1, h2] at h
    norm_num at h
    linarith
  rw [hdiag, hmix] at hineq
  have hεsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  nlinarith

/-- **Alexandrov-Fenchel Hyperbolicity Theorem:** For every `S : SimpleSpec (m + 1) N`,
any fixed `hs : Fin m → (Fin N → ℝ)` in the open cone `Ω`, any `x : Fin N → ℝ`, and any `y ∈ Ω`:
`V(x, x, hs) * V(y, y, hs) ≤ V(x, y, hs)^2`. -/
theorem mixedVol_hyperbolic : ∀ {m N : ℕ} (S : SimpleSpec (m + 1) N)
    (hs : Fin m → (Fin N → ℝ)) (_ : ∀ r : Fin m, S.InCone (hs r))
    (x : Fin N → ℝ) {y : Fin N → ℝ} (_ : S.InCone y),
    (S.mixedVol).toFun (fcons x (fcons x hs)) *
        (S.mixedVol).toFun (fcons y (fcons y hs)) ≤
      ((S.mixedVol).toFun (fcons x (fcons y hs))) ^ 2
  | 0, _, S, hs, _, x, y, hy => by
    have hxx : fcons x (fcons x hs) = fun _ => x := by
      ext r; fin_cases r <;> rfl
    have hyy : fcons y (fcons y hs) = fun _ => y := by
      ext r; fin_cases r <;> rfl
    have hxy : fcons x (fcons y hs) = fcons x (fun _ => y) := by
      ext r; fin_cases r <;> rfl
    rw [hxx, hyy, hxy]
    exact S.mixedVol_hyperbolic_dim2 x hy
  | m + 1, N, S, hs, hhs, x, y, hy => by
    obtain ⟨z₀, hz₀⟩ := S.exists_interior_point (hhs 0)
    let k : Fin N → ℝ := hs 0 + S.transVec (-z₀)
    have hk_cone : S.InCone k := S.inCone_add_transVec (hhs 0) (-z₀)
    have hk_pos : ∀ i : Fin N, 0 < k i := fun i => by
      dsimp only [k, transVec, Pi.add_apply]
      rw [show (-z₀) = (-1 : ℝ) • z₀ by ext r; simp, vdot_smul_right]
      linarith [hz₀ i]
    let rest : Fin m → (Fin N → ℝ) := fun r => hs r.succ
    have hrest_cone : ∀ r : Fin m, S.InCone (rest r) := fun r => hhs r.succ
    let idx0 : Fin (m + 3) := 0
    let idx1 : Fin (m + 3) := (0 : Fin (m + 2)).succ
    let idx2 : Fin (m + 3) := (0 : Fin (m + 1)).succ.succ
    have h01 : idx0 ≠ idx1 := (Fin.succ_ne_zero _).symm
    have h02 : idx0 ≠ idx2 := (Fin.succ_ne_zero _).symm
    have h12 : idx1 ≠ idx2 := fun h => Fin.succ_ne_zero (0 : Fin (m + 1)) (Fin.succ_injective _ h).symm
    have hswap02 : ∀ u v w : Fin N → ℝ,
        (S.mixedVol).toFun (fcons u (fcons v (fcons w rest))) =
          (S.mixedVol).toFun (fcons w (fcons v (fcons u rest))) := fun u v w => by
      rw [← (S.mixedVol).symm (Equiv.swap idx0 idx2)]
      congr 1; funext r
      refine Fin.cases ?_ ?_ r
      · change fcons u (fcons v (fcons w rest)) (Equiv.swap idx0 idx2 idx0) = w
        rw [Equiv.swap_apply_left]; rfl
      · intro r1
        refine Fin.cases ?_ ?_ r1
        · change fcons u (fcons v (fcons w rest)) (Equiv.swap idx0 idx2 idx1) = v
          rw [Equiv.swap_apply_of_ne_of_ne h01.symm h12]; rfl
        · intro r2
          refine Fin.cases ?_ ?_ r2
          · change fcons u (fcons v (fcons w rest)) (Equiv.swap idx0 idx2 idx2) = u
            rw [Equiv.swap_apply_right]; rfl
          · intro r3
            have hne0 : r3.succ.succ.succ ≠ idx0 := Fin.succ_ne_zero _
            have hne2 : r3.succ.succ.succ ≠ idx2 := fun heq =>
              Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ heq))
            change fcons u (fcons v (fcons w rest)) (Equiv.swap idx0 idx2 r3.succ.succ.succ) = rest r3
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2]; rfl
    have hhs_eq : ∀ u v : Fin N → ℝ,
        (S.mixedVol).toFun (fcons u (fcons v hs)) =
          (S.mixedVol).toFun (fcons u (fcons v (fcons k rest))) := by
      intro u v
      have hhs_split : hs = fcons (hs 0) rest := by
        funext r; exact Fin.cases rfl (fun _ => rfl) r
      rw [hhs_split, hswap02 u v (hs 0), hswap02 u v k]
      have hupd : ∀ w, fcons w (fcons v (fcons u rest)) =
          Function.update (fcons (hs 0) (fcons v (fcons u rest))) 0 w := fun w => by
        funext r; refine Fin.cases (by simp) (fun r1 => by simp [Fin.succ_ne_zero]) r
      rw [hupd k, (S.mixedVol).map_add, ← hupd (hs 0), ← hupd (S.transVec (-z₀)),
        S.mixedVol_transVec_zero (-z₀), add_zero]
    rw [hhs_eq x x, hhs_eq y y, hhs_eq x y]
    -- Define the symmetric matrix `H i j := V(e_i, e_j, k, rest)`.
    let H : Matrix (Fin N) (Fin N) ℝ := fun i j =>
      (S.mixedVol).toFun (fcons (Pi.single i 1) (fcons (Pi.single j 1) (fcons k rest)))
    have hH_mulVec : ∀ (v : Fin N → ℝ) (i : Fin N),
        (H *ᵥ v) i = (S.mixedVol).toFun (fcons (Pi.single i 1) (fcons v (fcons k rest))) := by
      intro v i
      have hv_sum : v = ∑ j : Fin N, v j • Pi.single j (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hupd : ∀ z, fcons (Pi.single i 1) (fcons z (fcons k rest)) =
          Function.update (fcons (Pi.single i 1) (fcons v (fcons k rest))) idx1 z := fun z => by
        funext r
        refine Fin.cases ?_ ?_ r
        · change Pi.single i 1 =
            Function.update (fcons (Pi.single i 1) (fcons v (fcons k rest))) idx1 z idx0
          rw [Function.update_of_ne h01]; rfl
        · intro r1
          refine Fin.cases ?_ ?_ r1
          · change z =
              Function.update (fcons (Pi.single i 1) (fcons v (fcons k rest))) idx1 z idx1
            rw [Function.update_self]
          · intro r2
            have hne : r2.succ.succ ≠ idx1 := fun h =>
              Fin.succ_ne_zero _ (Fin.succ_injective _ h)
            change fcons k rest r2 =
              Function.update (fcons (Pi.single i 1) (fcons v (fcons k rest))) idx1 z r2.succ.succ
            rw [Function.update_of_ne hne]; rfl
      conv_rhs => rw [hv_sum, hupd, (S.mixedVol).map_sum]
      simp only [Matrix.mulVec, dotProduct, H]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(S.mixedVol).map_smul, ← hupd (Pi.single j 1), mul_comm]
    have hH_bilin : ∀ u v : Fin N → ℝ,
        dotProduct u (H *ᵥ v) =
          (S.mixedVol).toFun (fcons u (fcons v (fcons k rest))) := by
      intro u v
      have hu_sum : u = ∑ i : Fin N, u i • Pi.single i (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hupd : ∀ z, fcons z (fcons v (fcons k rest)) =
          Function.update (fcons u (fcons v (fcons k rest))) 0 z := fun z => by
        funext r; refine Fin.cases (by simp) (fun r1 => by simp [Fin.succ_ne_zero]) r
      conv_rhs => rw [hu_sum, hupd, (S.mixedVol).map_sum]
      simp only [dotProduct, hH_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(S.mixedVol).map_smul, ← hupd (Pi.single i 1)]
    have hH_symm : ∀ i j : Fin N, H i j = H j i := fun i j => by
      dsimp only [H]
      rw [← (S.mixedVol).symm (Equiv.swap idx0 idx1)]
      congr 1; funext r
      refine Fin.cases ?_ ?_ r
      · change fcons (Pi.single i 1) (fcons (Pi.single j 1) (fcons k rest))
          (Equiv.swap idx0 idx1 idx0) = Pi.single j 1
        rw [Equiv.swap_apply_left]; rfl
      · intro r1
        refine Fin.cases ?_ ?_ r1
        · change fcons (Pi.single i 1) (fcons (Pi.single j 1) (fcons k rest))
            (Equiv.swap idx0 idx1 idx1) = Pi.single i 1
          rw [Equiv.swap_apply_right]; rfl
        · intro r2
          have hne0 : r2.succ.succ ≠ idx0 := Fin.succ_ne_zero _
          have hne1 : r2.succ.succ ≠ idx1 := fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
          change fcons (Pi.single i 1) (fcons (Pi.single j 1) (fcons k rest))
            (Equiv.swap idx0 idx1 r2.succ.succ) = fcons k rest r2
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl
    -- Facet evaluation via Eq. (15):
    have hH_mulVec_facet : ∀ (v : Fin N → ℝ) (i : Fin N),
        (H *ᵥ v) i = ((m + 3 : ℝ))⁻¹ *
          ((S.facetSpec i).mixedVol).toFun
            (fcons (S.projSupport i v)
              (fcons (S.projSupport i k) (fun r => S.projSupport i (rest r)))) := by
      intro v i
      rw [hH_mulVec, S.mixedVol_facet_eq]
      have hcast : ((m + 1 : ℕ) : ℝ) + 2 = (m + 3 : ℝ) := by push_cast; ring
      rw [hcast]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp only [fcons_zero, Pi.single_eq_same, one_mul]
        congr 1; funext r
        refine Fin.cases rfl (fun r1 => Fin.cases rfl (fun _ => rfl) r1) r
      · intro j _ hji; simp [fcons_zero, Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hHk_pos : ∀ i : Fin N, 0 < (H *ᵥ k) i := fun i => by
      rw [hH_mulVec_facet]
      refine mul_pos (by positivity) ((S.facetSpec i).mixedVol_pos _ fun r => ?_)
      refine Fin.cases (S.inCone_facetSpec i hk_cone)
        (fun r1 => Fin.cases (S.inCone_facetSpec i hk_cone)
          (fun r2 => S.inCone_facetSpec i (hrest_cone r2)) r1) r
    -- Off-diagonal entries: `H i j > 0` iff `j ∈ S.adjFacets i`, and `H i j = 0` otherwise (`j ≠ i`).
    have hH_off_zero : ∀ i j : Fin N, i ≠ j → j ∉ S.adjFacets i → H i j = 0 := by
      intro i j hij hnot
      have h1 : H i j = (H *ᵥ Pi.single j 1) i := by simp
      rw [h1, hH_mulVec_facet, S.projSupport_single_of_not_adj hij.symm hnot]
      have hupd : fcons (0 : Fin (S.adjFacets i).card → ℝ)
          (fcons (S.projSupport i k) (fun r => S.projSupport i (rest r))) =
          Function.update (fcons (0 : Fin (S.adjFacets i).card → ℝ)
            (fcons (S.projSupport i k) (fun r => S.projSupport i (rest r)))) 0 0 := by
        funext r; refine Fin.cases (by simp) (fun _ => by simp [Fin.succ_ne_zero]) r
      rw [hupd, ((S.facetSpec i).mixedVol).map_zero, mul_zero]
    have hH_off_pos : ∀ i j : Fin N, j ∈ S.adjFacets i → 0 < H i j := by
      intro i j hij
      have h1 : H i j = (H *ᵥ Pi.single j 1) i := by simp
      rw [h1, hH_mulVec_facet, S.projSupport_single_of_adj hij]
      set k₀ := (S.adjEquiv i).symm ⟨j, hij⟩
      rw [(S.facetSpec i).mixedVol_facet_eq]
      have hm3 : (0 : ℝ) < ((m + 3 : ℝ))⁻¹ := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℝ))⁻¹ := by positivity
      refine mul_pos hm3 (mul_pos hm2 ?_)
      rw [Finset.sum_eq_single k₀]
      · simp only [fcons_zero, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        refine mul_pos (inv_pos.mpr (S.adjSin_pos hij)) ?_
        refine (((S.facetSpec i).facetSpec k₀).mixedVol_pos _ fun r => ?_)
        refine (S.facetSpec i).inCone_facetSpec k₀ ?_
        refine Fin.cases (S.inCone_facetSpec i hk_cone)
          (fun r1 => S.inCone_facetSpec i (hrest_cone r1)) r
      · intro r _ hr; simp [fcons_zero, Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    -- Quadratic bound from IH on each facet: `v^T H v ≤ ∑ i, k i / (H *ᵥ k) i * ((H *ᵥ v) i)^2`.
    have hquad_H : ∀ v : Fin N → ℝ,
        dotProduct v (H *ᵥ v) ≤ ∑ i : Fin N, (k i / (H *ᵥ k) i) * ((H *ᵥ v) i) ^ 2 := by
      intro v
      rw [hH_bilin v v, hswap02 v v k, S.mixedVol_facet_eq]
      have hcast : ((m + 1 : ℕ) : ℝ) + 2 = (m + 3 : ℝ) := by push_cast; ring
      rw [hcast, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hIH_i := mixedVol_hyperbolic (S.facetSpec i) (fun r => S.projSupport i (rest r))
        (fun r => S.inCone_facetSpec i (hrest_cone r))
        (S.projSupport i v) (S.inCone_facetSpec i hk_cone)
      -- Identify the three facet-mixed-volume terms with `(H *ᵥ v) i` and `(H *ᵥ k) i`.
      have hB_kk_eq : ((S.facetSpec i).mixedVol).toFun
          (fcons (S.projSupport i k) (fcons (S.projSupport i k) (fun r => S.projSupport i (rest r)))) =
          (m + 3 : ℝ) * (H *ᵥ k) i := by
        rw [hH_mulVec_facet k i]; field_simp [(by positivity : (m + 3 : ℝ) ≠ 0)]
      have hB_vk_eq : ((S.facetSpec i).mixedVol).toFun
          (fcons (S.projSupport i v) (fcons (S.projSupport i k) (fun r => S.projSupport i (rest r)))) =
          (m + 3 : ℝ) * (H *ᵥ v) i := by
        rw [hH_mulVec_facet v i]; field_simp [(by positivity : (m + 3 : ℝ) ≠ 0)]
      have hB_vv_eq : ((S.facetSpec i).mixedVol).toFun
          (fun r => S.projSupport i ((fcons k (fcons v (fcons v rest))) r.succ)) =
          ((S.facetSpec i).mixedVol).toFun
            (fcons (S.projSupport i v) (fcons (S.projSupport i v) (fun r => S.projSupport i (rest r)))) := by
        congr 1; funext r
        refine Fin.cases rfl (fun r1 => Fin.cases rfl (fun _ => rfl) r1) r
      rw [hB_kk_eq, hB_vk_eq] at hIH_i
      rw [fcons_zero, hB_vv_eq]
      have hm3_pos : (0 : ℝ) < m + 3 := by positivity
      have hden_pos : 0 < (m + 3 : ℝ) * (H *ᵥ k) i := mul_pos hm3_pos (hHk_pos i)
      have hB_vv_le : ((S.facetSpec i).mixedVol).toFun
          (fcons (S.projSupport i v) (fcons (S.projSupport i v) (fun r => S.projSupport i (rest r)))) ≤
          (m + 3 : ℝ) * ((H *ᵥ v) i) ^ 2 / (H *ᵥ k) i := by
        have h1 := (le_div_iff₀ hden_pos).mpr hIH_i
        calc _ ≤ ((m + 3 : ℝ) * (H *ᵥ v) i) ^ 2 / ((m + 3 : ℝ) * (H *ᵥ k) i) := h1
          _ = (m + 3 : ℝ) * ((H *ᵥ v) i) ^ 2 / (H *ᵥ k) i := by
              field_simp [hm3_pos.ne', (hHk_pos i).ne']
      calc ((m + 3 : ℝ))⁻¹ * (k i * _)
          ≤ ((m + 3 : ℝ))⁻¹ * (k i * ((m + 3 : ℝ) * ((H *ᵥ v) i) ^ 2 / (H *ᵥ k) i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_vv_le (le_of_lt (hk_pos i)))
              (inv_nonneg.mpr (le_of_lt hm3_pos))
        _ = (k i / (H *ᵥ k) i) * ((H *ᵥ v) i) ^ 2 := by
            field_simp [hm3_pos.ne', (hHk_pos i).ne']
    -- Symmetrically rescale `A i j := H i j / (d i * d j)` with `d i = √((H *ᵥ k) i / k i) > 0`.
    let d : Fin N → ℝ := fun i => Real.sqrt ((H *ᵥ k) i / k i)
    have hd_pos : ∀ i : Fin N, 0 < d i := fun i => Real.sqrt_pos.mpr (div_pos (hHk_pos i) (hk_pos i))
    have hd_sq : ∀ i : Fin N, (d i) ^ 2 = (H *ᵥ k) i / k i := fun i =>
      Real.sq_sqrt (le_of_lt (div_pos (hHk_pos i) (hk_pos i)))
    let A : Matrix (Fin N) (Fin N) ℝ := fun i j => H i j / (d i * d j)
    let w : Fin N → ℝ := fun i => d i * k i
    have hA_herm : A.IsHermitian := by
      ext i j
      rw [Matrix.conjTranspose_apply, star_trivial]
      dsimp only [A]
      rw [hH_symm j i, mul_comm (d j) (d i)]
    have hA_off : ∀ i j : Fin N, i ≠ j → 0 ≤ A i j := fun i j hij => by
      dsimp only [A]
      by_cases hadj : j ∈ S.adjFacets i
      · exact le_of_lt (div_pos (hH_off_pos i j hadj) (mul_pos (hd_pos i) (hd_pos j)))
      · rw [hH_off_zero i j hij hadj, zero_div]
    have hA_conn : ∀ i j : Fin N, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) i j := by
      intro i j
      induction S.facetAdj_connected i j with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        refine ih.tail ⟨(Finset.mem_filter.mp hab).2.1.symm, ?_⟩
        exact div_pos (hH_off_pos a b hab) (mul_pos (hd_pos a) (hd_pos b))
    have hw_pos : ∀ i : Fin N, 0 < w i := fun i => mul_pos (hd_pos i) (hk_pos i)
    have hA_mulVec_scale : ∀ (z : Fin N → ℝ) (i : Fin N),
        (A *ᵥ (fun j => d j * z j)) i = (H *ᵥ z) i / d i := by
      intro z i
      simp only [Matrix.mulVec, dotProduct, A]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [(hd_pos i).ne', (hd_pos j).ne']
    have hAw : A *ᵥ w = w := by
      ext i
      rw [show w = fun j => d j * k j from rfl, hA_mulVec_scale k i]
      have hsq := hd_sq i
      have hdi := (hd_pos i).ne'
      have hki := (hk_pos i).ne'
      rw [div_eq_iff hdi]
      have hmul : (d i) ^ 2 * k i = (H *ᵥ k) i := by rw [hsq]; field_simp [hki]
      linarith [sq (d i)]
    have hA_quad : ∀ z : Fin N → ℝ, dotProduct z (A *ᵥ z) ≤ dotProduct (A *ᵥ z) (A *ᵥ z) := by
      intro z
      let v : Fin N → ℝ := fun j => z j / d j
      have hz_eq : z = fun j => d j * v j := by
        ext j; dsimp only [v]; field_simp [(hd_pos j).ne']
      have hAz : ∀ i : Fin N, (A *ᵥ z) i = (H *ᵥ v) i / d i := fun i => by
        conv_lhs => rw [hz_eq]
        exact hA_mulVec_scale v i
      have hlhs : dotProduct z (A *ᵥ z) = dotProduct v (H *ᵥ v) := by
        simp only [dotProduct, hAz]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [v]; field_simp [(hd_pos i).ne']
      have hrhs : dotProduct (A *ᵥ z) (A *ᵥ z) =
          ∑ i : Fin N, (k i / (H *ᵥ k) i) * ((H *ᵥ v) i) ^ 2 := by
        simp only [dotProduct, hAz]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsq := hd_sq i
        have hdi := (hd_pos i).ne'
        have hki := (hk_pos i).ne'
        have hHki := (hHk_pos i).ne'
        calc ((H *ᵥ v) i / d i) * ((H *ᵥ v) i / d i)
            = ((H *ᵥ v) i) ^ 2 / (d i) ^ 2 := by ring
          _ = ((H *ᵥ v) i) ^ 2 / ((H *ᵥ k) i / k i) := by rw [hsq]
          _ = (k i / (H *ᵥ k) i) * ((H *ᵥ v) i) ^ 2 := by field_simp [hki, hHki]
      rw [hlhs, hrhs]
      exact hquad_H v
    -- Apply `hyperbolic_symmetric_matrix` to `x' = d * x` and `y' = d * y`!
    let x' : Fin N → ℝ := fun i => d i * x i
    let y' : Fin N → ℝ := fun i => d i * y i
    have hscale_bilin : ∀ u v : Fin N → ℝ,
        dotProduct (fun i => d i * u i) (A *ᵥ (fun i => d i * v i)) = dotProduct u (H *ᵥ v) := by
      intro u v
      simp only [dotProduct, hA_mulVec_scale]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [(hd_pos i).ne']
    have hy'pos : 0 < dotProduct y' (A *ᵥ y') := by
      rw [hscale_bilin y y, hH_bilin y y]
      exact S.mixedVol_pos _ fun r =>
        Fin.cases hy (fun r1 => Fin.cases hy (fun r2 => Fin.cases hk_cone hrest_cone r2) r1) r
    have hhyp := hyperbolic_symmetric_matrix A hA_herm hA_off hA_conn w hw_pos hAw hA_quad x' y' hy'pos
    rw [hscale_bilin x x, hscale_bilin y y, hscale_bilin x y,
      hH_bilin x x, hH_bilin y y, hH_bilin x y] at hhyp
    exact hhyp

/-! ## Section 6: Public Interface for Kahn-Saks (`mixVec`, Log-Concavity, Binomial Expansion) -/

/-- Tuple of `m + 1` support vectors with the first `j` entries equal to `k` and the rest `h`. -/
def mixVec {m N : ℕ} (j : ℕ) (h k : Fin N → ℝ) : Fin (m + 1) → (Fin N → ℝ) :=
  fun r => if r.val < j then k else h

/-- **Alexandrov-Fenchel Log-Concavity for Simple Polytopes:**
For `h, k ∈ Ω` and `1 ≤ i ≤ m`, `V(mixVec (i-1) h k) * V(mixVec (i+1) h k) ≤ V(mixVec i h k)^2`. -/
theorem mixedVol_logConcave {m N : ℕ} (S : SimpleSpec m N)
    {h k : Fin N → ℝ} (hh : S.InCone h) (hk : S.InCone k)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    (S.mixedVol).toFun (mixVec (i - 1) h k) * (S.mixedVol).toFun (mixVec (i + 1) h k) ≤
      ((S.mixedVol).toFun (mixVec i h k)) ^ 2 := by
  cases m with
  | zero => omega
  | succ m =>
    let rest : Fin m → (Fin N → ℝ) := fun r => if r.val < i - 1 then k else h
    have hrest : ∀ r : Fin m, S.InCone (rest r) := fun r => by
      dsimp only [rest]; split_ifs <;> assumption
    -- Show `mixVec (i - 1) h k`, `mixVec (i + 1) h k`, `mixVec i h k` are permutations of
    -- `(h, h, rest)`, `(k, k, rest)`, `(h, k, rest)`!
    have hperm_eq : ∀ (a b : Fin N → ℝ) (j : ℕ),
        ∀ (σ : Equiv.Perm (Fin (m + 2))),
          (fcons a (fcons b rest)) ∘ σ = mixVec j h k →
          (S.mixedVol).toFun (mixVec j h k) =
            (S.mixedVol).toFun (fcons a (fcons b rest)) := fun a b j σ hσ => by
      rw [← hσ, (S.mixedVol).symm]
    -- Build the explicit permutation `σ` rotating indices `0, 1` to positions `i - 1, i`.
    have hrot : ∀ (a b : Fin N → ℝ),
        ∃ σ : Equiv.Perm (Fin (m + 2)),
          (fcons a (fcons b rest)) ∘ σ =
            fun r : Fin (m + 2) =>
              if r.val < i - 1 then k
              else if r.val = i - 1 then a
              else if r.val = i then b
              else h := by
      intro a b
      let fwd : Fin (m + 2) → Fin (m + 2) := fun r =>
        if h1 : r.val < i - 1 then ⟨r.val + 2, by omega⟩
        else if h2 : r.val = i - 1 then ⟨0, by omega⟩
        else if h3 : r.val = i then ⟨1, by omega⟩
        else r
      let inv : Fin (m + 2) → Fin (m + 2) := fun r =>
        if h0 : r.val = 0 then ⟨i - 1, by omega⟩
        else if h1 : r.val = 1 then ⟨i, by omega⟩
        else if h2 : r.val < i + 1 then ⟨r.val - 2, by omega⟩
        else r
      let σ : Equiv.Perm (Fin (m + 2)) :=
        { toFun := fwd
          invFun := inv
          left_inv := fun r => by
            ext; dsimp only [fwd, inv]
            have hr := r.isLt
            by_cases h1 : r.val < i - 1
            · simp only [h1, ↓reduceDIte]
              have ha : r.val + 2 ≠ 0 := by omega
              have hb : r.val + 2 ≠ 1 := by omega
              have hc : r.val + 2 < i + 1 := by omega
              simp only [ha, hb, hc, ↓reduceDIte]; omega
            · simp only [h1, ↓reduceDIte]
              by_cases h2 : r.val = i - 1
              · simp only [h2, ↓reduceDIte]
              · simp only [h2, ↓reduceDIte]
                by_cases h3 : r.val = i
                · simp only [h3, ↓reduceDIte, one_ne_zero]
                · simp only [h3, ↓reduceDIte]
                  have ha : r.val ≠ 0 := by omega
                  have hb : r.val ≠ 1 := by omega
                  have hc : ¬ (r.val < i + 1) := by omega
                  simp only [ha, hb, hc, ↓reduceDIte]
          right_inv := fun r => by
            ext; dsimp only [fwd, inv]
            have hr := r.isLt
            by_cases h0 : r.val = 0
            · simp only [h0, ↓reduceDIte]
              have ha : ¬ (i - 1 < i - 1) := Nat.lt_irrefl _
              simp only [ha, ↓reduceDIte]
            · simp only [h0, ↓reduceDIte]
              by_cases h1 : r.val = 1
              · simp only [h1, ↓reduceDIte]
                have ha : ¬ (i < i - 1) := by omega
                have hb : i ≠ i - 1 := by omega
                simp only [ha, hb, ↓reduceDIte]
              · simp only [h1, ↓reduceDIte]
                by_cases h2 : r.val < i + 1
                · simp only [h2, ↓reduceDIte]
                  have ha : r.val - 2 < i - 1 := by omega
                  simp only [ha, ↓reduceDIte]; omega
                · simp only [h2, ↓reduceDIte]
                  have ha : ¬ (r.val < i - 1) := by omega
                  have hb : r.val ≠ i - 1 := by omega
                  have hc : r.val ≠ i := by omega
                  simp only [ha, hb, hc, ↓reduceDIte] }
      refine ⟨σ, ?_⟩
      funext r
      dsimp only [Function.comp, σ, Equiv.coe_fn_mk, fwd]
      by_cases h1 : r.val < i - 1
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
        have hlt2 : (⟨r.val + 2, by omega⟩ : Fin (m + 2)) =
            (⟨r.val, by omega⟩ : Fin m).succ.succ := by ext; simp
        rw [hlt2]
        simp only [fcons_succ, rest, h1, ↓reduceIte]
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
        by_cases h2 : r.val = i - 1
        · simp only [h2, ↓reduceDIte, ↓reduceIte]
          rfl
        · simp only [h2, ↓reduceDIte, ↓reduceIte]
          by_cases h3 : r.val = i
          · simp only [h3, ↓reduceDIte, ↓reduceIte]
            have h1' : (⟨1, by omega⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
            rw [h1']; rfl
          · simp only [h3, ↓reduceDIte, ↓reduceIte]
            have hss : r = (⟨r.val - 2, by omega⟩ : Fin m).succ.succ := by
              ext; dsimp only [Fin.val_succ]; omega
            rw [hss]
            have hnot : ¬ (r.val - 2 < i - 1) := by omega
            simp only [fcons_succ, rest, hnot, ↓reduceIte]
    have hhh_eq : (S.mixedVol).toFun (mixVec (i - 1) h k) =
        (S.mixedVol).toFun (fcons h (fcons h rest)) := by
      obtain ⟨σ, hσ⟩ := hrot h h
      refine hperm_eq h h (i - 1) σ (hσ.trans ?_)
      funext r; dsimp only [mixVec]; split_ifs <;> rfl
    have hkk_eq : (S.mixedVol).toFun (mixVec (i + 1) h k) =
        (S.mixedVol).toFun (fcons k (fcons k rest)) := by
      obtain ⟨σ, hσ⟩ := hrot k k
      refine hperm_eq k k (i + 1) σ (hσ.trans ?_)
      funext r; dsimp only [mixVec]; split_ifs <;> (try rfl) <;> omega
    have hhk_eq : (S.mixedVol).toFun (mixVec i h k) =
        (S.mixedVol).toFun (fcons h (fcons k rest)) := by
      obtain ⟨σ, hσ⟩ := hrot k h
      let j0 : Fin (m + 2) := 0
      let j1 : Fin (m + 2) := (0 : Fin (m + 1)).succ
      have hswap : (S.mixedVol).toFun (fcons k (fcons h rest)) =
          (S.mixedVol).toFun (fcons h (fcons k rest)) := by
        rw [← (S.mixedVol).symm (Equiv.swap j0 j1)]
        congr 1; funext r
        refine Fin.cases ?_ ?_ r
        · change fcons k (fcons h rest) (Equiv.swap j0 j1 j0) = h
          rw [Equiv.swap_apply_left]; rfl
        · intro r1
          refine Fin.cases ?_ ?_ r1
          · change fcons k (fcons h rest) (Equiv.swap j0 j1 j1) = k
            rw [Equiv.swap_apply_right]; rfl
          · intro r2
            have hne0 : r2.succ.succ ≠ j0 := Fin.succ_ne_zero _
            have hne1 : r2.succ.succ ≠ j1 := fun heq =>
              Fin.succ_ne_zero _ (Fin.succ_injective _ heq)
            change fcons k (fcons h rest) (Equiv.swap j0 j1 r2.succ.succ) = rest r2
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl
      rw [← hswap]
      refine hperm_eq k h i σ (hσ.trans ?_)
      funext r; dsimp only [mixVec]; split_ifs <;> (try rfl) <;> omega
    rw [hhh_eq, hkk_eq, hhk_eq]
    exact S.mixedVol_hyperbolic rest hrest h hk

/-- Binomial expansion of the volume of the convex combination `(1 - t) • h + t • k`. -/
theorem vol_convexComb_eq_sum {m N : ℕ} (S : SimpleSpec m N)
    {h k : Fin N → ℝ} (hh : S.InCone h) (hk : S.InCone k)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (volume (S.polytope ((1 - t) • h + t • k))).toReal =
      ∑ i : Fin (m + 2),
        (((m + 1).choose i.val : ℝ) * (S.mixedVol).toFun (mixVec i.val h k)) *
          t ^ i.val * (1 - t) ^ (m + 1 - i.val) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hcomb_cone : S.InCone ((1 - t) • h + t • k) :=
    S.inCone_add (S.inCone_smul h1t hh) (S.inCone_smul ht0 hk)
  rw [S.mixedVol_diag_eq_vol hcomb_cone]
  have hrew : (1 - t) • h + t • k = (1 - t) • (h + (t / (1 - t)) • k) := by
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h1t.ne']
  rw [hrew]
  -- Pull `(1 - t)^{m+1}` out of `mixedVol`.
  have hscale : (S.mixedVol).toFun (fun _ => (1 - t) • (h + (t / (1 - t)) • k)) =
      (1 - t) ^ (m + 1) * (S.mixedVol).toFun (fun _ => h + (t / (1 - t)) • k) := by
    have h1 := S.mixedVol_diag_eq_vol (S.inCone_smul h1t
      (S.inCone_add hh (S.inCone_smul (div_pos ht0 h1t) hk)))
    have h2 := S.mixedVol_diag_eq_vol (S.inCone_add hh (S.inCone_smul (div_pos ht0 h1t) hk))
    rw [← h1, ← h2, S.volume_polytope_smul h1t]
  rw [hscale, (S.mixedVol).diag_add_smul h k (t / (1 - t)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (1 - t) ^ (m + 1) *
      (((m + 1).choose i.val : ℝ) * (t / (1 - t)) ^ i.val * (S.mixedVol).toFun (mixVec i.val h k)) =
    (((m + 1).choose i.val : ℝ) * (S.mixedVol).toFun (mixVec i.val h k)) *
      t ^ i.val * (1 - t) ^ (m + 1 - i.val)
  have hle : i.val ≤ m + 1 := Nat.lt_succ_iff.mp i.isLt
  have hpow : (1 - t) ^ (m + 1) = (1 - t) ^ i.val * (1 - t) ^ (m + 1 - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [div_pow, hpow]
  field_simp [h1t.ne']

/-- Continuous limit as `ε → 0` of `mixedVol (mixVec j (h₀ + ε • s) (k₀ + ε • s))`. -/
theorem mixedVol_tendsto {m N : ℕ} (S : SimpleSpec m N)
    (h₀ k₀ s : Fin N → ℝ) (j : ℕ) :
    Tendsto (fun ε : ℝ => (S.mixedVol).toFun (mixVec j (h₀ + ε • s) (k₀ + ε • s)))
      (𝓝 0) (𝓝 ((S.mixedVol).toFun (mixVec j h₀ k₀))) := by
  have hcont : Continuous
      (fun ε : ℝ => (S.mixedVol).toFun (fun r => mixVec j h₀ k₀ r + ε • s)) :=
    (S.mixedVol).continuous_affine (mixVec j h₀ k₀) (fun _ => s)
  have heq : (fun ε : ℝ => (S.mixedVol).toFun (mixVec j (h₀ + ε • s) (k₀ + ε • s))) =
      fun ε => (S.mixedVol).toFun (fun r => mixVec j h₀ k₀ r + ε • s) := by
    ext ε; congr 1; funext r
    dsimp only [mixVec]; split_ifs <;> rfl
  rw [heq]
  simpa using hcont.tendsto 0

end SimpleSpec

end AlexandrovFenchel
end PosetNeighbors0311
