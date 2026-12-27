module

public import RefinedBMV.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UniformSpace.Compact

@[expose] public section

/-!
# Repeated Kernel Integration Rule (Section 4, Lemma 4.1)

This file formalizes Lemma 4.1 of the paper:
- Left and right integration representations (4.1) and (4.2) for symmetric kernels `Q`
  specified on the ordered half `s <= t` with smooth one-sided derivatives and continuous
  mixed partial `T_Q`.
- Preservation of PSDness under double integration (`int_a^s int_a^t T(u, v) dv du` and
  `int_s^b int_t^b T(u, v) dv du`), proved via uniform-grid Riemann sums on `[a, b]^2`.
- Preservation of PSDness for diagonal jump integrals `int_a^{min s t} j(u) du` and
  `int_{max s t}^b j(u) du`.
- The truncated positive-part Gram integral identity needed in Section 9 (Lemma 9.1).
-/

namespace RefinedBMV

noncomputable section

open scoped BigOperators
open Set Filter Topology

/-- Helper: interval integral of a function that vanishes everywhere on `uIcc a b` is zero. -/
lemma intervalIntegral_eq_zero_of_forall_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc a b, f x = 0) :
    ∫ x in a..b, f x = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) hf, intervalIntegral.integral_zero]

/-- Helper: interval integral of a finite sum of integrable functions. -/
lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      clear ih hfi hi hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert k t hkt iht =>
        have hk : IntervalIntegrable (f k) MeasureTheory.volume a b := hfs k (Finset.mem_insert_self k t)
        have ht : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) MeasureTheory.volume a b :=
          iht (fun j hj => hfs j (Finset.mem_insert_of_mem hj))
        simpa [Finset.sum_insert hkt] using hk.add ht
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hsum_int, ih hfs]

/-! ### Uniform-grid Riemann sums for 2D iterated integrals -/

/-- Left endpoint of cell `k` in a uniform `N`-subdivision of `[a, b]`. -/
def gridPt (a b : ℝ) (N : ℕ) (k : ℕ) : ℝ :=
  a + (k : ℝ) * ((b - a) / (N : ℝ))

lemma gridPt_zero (a b : ℝ) (N : ℕ) : gridPt a b N 0 = a := by
  simp [gridPt]

lemma gridPt_top (a b : ℝ) {N : ℕ} (hN : N ≠ 0) : gridPt a b N N = b := by
  simp only [gridPt]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp [hN']
  ring

lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (N : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    gridPt a b N k ≤ gridPt a b N l := by
  simp only [gridPt]
  have hstep : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hkl' : (k : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hkl
  nlinarith

lemma gridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) :
    gridPt a b N k ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · calc
      a = gridPt a b N 0 := (gridPt_zero a b N).symm
      _ ≤ gridPt a b N k := gridPt_mono hab N (Nat.zero_le k)
  · calc
      gridPt a b N k ≤ gridPt a b N N := gridPt_mono hab N hk
      _ = b := gridPt_top a b hN.ne'

lemma gridPt_succ_sub (a b : ℝ) (N : ℕ) (k : ℕ) :
    gridPt a b N (k + 1) - gridPt a b N k = (b - a) / (N : ℝ) := by
  simp only [gridPt, Nat.cast_add, Nat.cast_one]
  ring

/-- Cell weight `w_k(s) = min(u_{k+1}, s) - min(u_k, s)` for the integral from `a` to `s`. -/
def cellWeightLeft (a b : ℝ) (N : ℕ) (k : ℕ) (s : ℝ) : ℝ :=
  min (gridPt a b N (k + 1)) s - min (gridPt a b N k) s

lemma cellWeightLeft_nonneg {a b : ℝ} (hab : a ≤ b) (N k : ℕ) (s : ℝ) :
    0 ≤ cellWeightLeft a b N k s := by
  simp only [cellWeightLeft, sub_nonneg]
  exact min_le_min_right s (gridPt_mono hab N (Nat.le_succ k))

lemma sum_cellWeightLeft {a b : ℝ} {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ∑ k ∈ Finset.range N, cellWeightLeft a b N k s = s - a := by
  have htele := Finset.sum_range_sub (fun k => min (gridPt a b N k) s) N
  simpa [cellWeightLeft, gridPt_zero, gridPt_top a b hN.ne',
    min_eq_right hs.2, min_eq_left hs.1] using htele

/-- Uniform-grid Riemann sum approximating `∫ u in a..s, ∫ v in a..t, T u v`. -/
def riemannSum2D (a b : ℝ) (T : ℝ → ℝ → ℝ) (N : ℕ) (s t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
    cellWeightLeft a b N k s * cellWeightLeft a b N l t *
      T (gridPt a b N k) (gridPt a b N l)

lemma riemannSum2D_symm (a b : ℝ) {T : ℝ → ℝ → ℝ} (hTsymm : ∀ u v, T u v = T v u)
    (N : ℕ) (s t : ℝ) :
    riemannSum2D a b T N s t = riemannSum2D a b T N t s := by
  simp only [riemannSum2D]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hTsymm]
  ring

lemma riemannSum2D_isPSDKernel {a b : ℝ} (hab : a ≤ b) {T : ℝ → ℝ → ℝ}
    (hT : IsPSDKernel (Icc a b) T) {N : ℕ} (hN : 0 < N) :
    IsPSDKernel (Icc a b) (riemannSum2D a b T N) := by
  have hT' := isPSDKernel_iff_quadratic.mp hT
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun s _ t _ => ?_, fun r x c hx => ?_⟩
  · simp only [riemannSum2D]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
    have hkN : k ≤ N := (Finset.mem_range.mp hk).le
    have hlN : l ≤ N := (Finset.mem_range.mp hl).le
    rw [hT'.1 _ (gridPt_mem_Icc hab hN hlN) _ (gridPt_mem_Icc hab hN hkN)]
    ring
  · have hrew2 :
        ∑ i : Fin r, ∑ j : Fin r, c i * riemannSum2D a b T N (x i) (x j) * c j =
          ∑ k : Fin N, ∑ l : Fin N,
            (∑ i : Fin r, c i * cellWeightLeft a b N k.val (x i)) *
              T (gridPt a b N k.val) (gridPt a b N l.val) *
                (∑ j : Fin r, c j * cellWeightLeft a b N l.val (x j)) := by
      have step1 :
          ∑ i : Fin r, ∑ j : Fin r, c i * riemannSum2D a b T N (x i) (x j) * c j =
            ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin N, ∑ l : Fin N,
              (c i * cellWeightLeft a b N k.val (x i)) *
                T (gridPt a b N k.val) (gridPt a b N l.val) *
                  (c j * cellWeightLeft a b N l.val (x j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [riemannSum2D, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have step2 :
          ∑ k : Fin N, ∑ l : Fin N,
            (∑ i : Fin r, c i * cellWeightLeft a b N k.val (x i)) *
              T (gridPt a b N k.val) (gridPt a b N l.val) *
                (∑ j : Fin r, c j * cellWeightLeft a b N l.val (x j)) =
          ∑ k : Fin N, ∑ l : Fin N, ∑ i : Fin r, ∑ j : Fin r,
            (c i * cellWeightLeft a b N k.val (x i)) *
              T (gridPt a b N k.val) (gridPt a b N l.val) *
                (c j * cellWeightLeft a b N l.val (x j)) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [step1, step2]
      calc
        ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin N, ∑ l : Fin N,
            (c i * cellWeightLeft a b N k.val (x i)) *
              T (gridPt a b N k.val) (gridPt a b N l.val) *
                (c j * cellWeightLeft a b N l.val (x j))
          = ∑ i : Fin r, ∑ k : Fin N, ∑ j : Fin r, ∑ l : Fin N,
              (c i * cellWeightLeft a b N k.val (x i)) *
                T (gridPt a b N k.val) (gridPt a b N l.val) *
                  (c j * cellWeightLeft a b N l.val (x j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin N, ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin N,
              (c i * cellWeightLeft a b N k.val (x i)) *
                T (gridPt a b N k.val) (gridPt a b N l.val) *
                  (c j * cellWeightLeft a b N l.val (x j)) := Finset.sum_comm
        _ = ∑ k : Fin N, ∑ i : Fin r, ∑ l : Fin N, ∑ j : Fin r,
              (c i * cellWeightLeft a b N k.val (x i)) *
                T (gridPt a b N k.val) (gridPt a b N l.val) *
                  (c j * cellWeightLeft a b N l.val (x j)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin N, ∑ l : Fin N, ∑ i : Fin r, ∑ j : Fin r,
              (c i * cellWeightLeft a b N k.val (x i)) *
                T (gridPt a b N k.val) (gridPt a b N l.val) *
                  (c j * cellWeightLeft a b N l.val (x j)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hrew2]
    exact hT'.2 N
      (fun k => gridPt a b N k.val)
      (fun k => ∑ i : Fin r, c i * cellWeightLeft a b N k.val (x i))
      (fun k => gridPt_mem_Icc hab hN k.isLt.le)

/-- Continuity of `u ↦ ∫ v in a..t, T u v` when `T` is continuous on `[a, b]^2`. -/
lemma continuousOn_intervalIntegral_right {a b : ℝ} {T : ℝ → ℝ → ℝ}
    (hT : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousOn (fun u => ∫ v in a..t, T u v) (Icc a b) := by
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hT
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  have hlen : 0 ≤ t - a := sub_nonneg.mpr ht.1
  set ε' := ε / (t - a + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hdist⟩ := hunif ε' hε'
  refine ⟨δ, hδ, fun u' hu' huu' => ?_⟩
  rw [Real.dist_eq]
  have hint1 : IntervalIntegrable (fun v => T u' v) MeasureTheory.volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact hT.comp (continuousOn_const.prodMk continuousOn_id)
      (fun v hv => ⟨hu', ⟨hv.1, hv.2.trans ht.2⟩⟩)
  have hint2 : IntervalIntegrable (fun v => T u v) MeasureTheory.volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact hT.comp (continuousOn_const.prodMk continuousOn_id)
      (fun v hv => ⟨hu, ⟨hv.1, hv.2.trans ht.2⟩⟩)
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hbound : |∫ v in a..t, (T u' v - T u v)| ≤ ε' * |t - a| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t)
      (f := fun v => T u' v - T u v) (C := ε') fun v hv => by
        rw [Set.uIoc_of_le ht.1] at hv
        have hvIcc : v ∈ Icc a b := ⟨hv.1.le, hv.2.trans ht.2⟩
        have hpd : dist (u', v) (u, v) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact huu'
        have hlt := hdist (u', v) ⟨hu', hvIcc⟩ (u, v) ⟨hu, hvIcc⟩ hpd
        rw [Real.dist_eq] at hlt
        exact hlt.le
    simpa [Real.norm_eq_abs] using this
  rw [abs_of_nonneg hlen] at hbound
  have hlt : ε' * (t - a) < ε := by
    simp only [ε']
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < t - a + 1)]
    nlinarith
  exact lt_of_le_of_lt hbound hlt

/-- Uniform-grid Riemann sums converge to the iterated integral `∫ u in a..s, ∫ v in a..t, T u v`. -/
lemma tendsto_riemannSum2D {a b : ℝ} (hab : a ≤ b) {T : ℝ → ℝ → ℝ}
    (hT : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Tendsto (fun N : ℕ => riemannSum2D a b T (N + 1) s t) atTop
      (𝓝 (∫ u in a..s, ∫ v in a..t, T u v)) := by
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hT
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M := (b - a + 1) ^ 2
  have hM : 0 < M := by positivity
  set ε' := ε / M
  have hε' : 0 < ε' := div_pos hε hM
  obtain ⟨δ, hδ, hdist⟩ := hunif ε' hε'
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N0, fun n hn => ?_⟩
  set N := n + 1
  have hNpos : 0 < N := Nat.succ_pos n
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hstep : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNreal]
    have h1 : (b - a) / δ < (N : ℝ) := by
      have hn' : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have : (n : ℝ) < (N : ℝ) := by simp [N]
      linarith
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  -- Express the iterated integral as a double sum over grid cells `[a_k(s), b_k(s)] x [a_l(t), b_l(t)]`
  let f : ℕ → ℝ := fun k => min (gridPt a b N k) s
  let g : ℕ → ℝ := fun l => min (gridPt a b N l) t
  have hf_mono : ∀ k, f k ≤ f (k + 1) := fun k =>
    min_le_min_right s (gridPt_mono hab N (Nat.le_succ k))
  have hg_mono : ∀ l, g l ≤ g (l + 1) := fun l =>
    min_le_min_right t (gridPt_mono hab N (Nat.le_succ l))
  have hf_mem : ∀ k ≤ N, f k ∈ Icc a s := fun k hk => by
    have hgk := gridPt_mem_Icc hab hNpos hk
    exact ⟨le_min hgk.1 hs.1, min_le_right _ _⟩
  have hg_mem : ∀ l ≤ N, g l ∈ Icc a t := fun l hl => by
    have hgl := gridPt_mem_Icc hab hNpos hl
    exact ⟨le_min hgl.1 ht.1, min_le_right _ _⟩
  have hint_outer : ∀ k < N,
      IntervalIntegrable (fun u => ∫ v in a..t, T u v) MeasureTheory.volume (f k) (f (k + 1)) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (hf_mono k)]
    exact (continuousOn_intervalIntegral_right hT ht).mono fun u hu =>
      ⟨(hf_mem k hk.le).1.trans hu.1, hu.2.trans ((hf_mem (k + 1) hk).2.trans hs.2)⟩
  have hsplit_u : ∫ u in a..s, (∫ v in a..t, T u v) =
      ∑ k ∈ Finset.range N, ∫ u in f k..f (k + 1), ∫ v in a..t, T u v := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_outer
    have hf0 : f 0 = a := by simp [f, gridPt_zero, min_eq_left hs.1]
    have hfN : f N = s := by simp [f, gridPt_top a b hNpos.ne', min_eq_right hs.2]
    rw [hf0, hfN] at hsum
    exact hsum.symm
  have hsplit_uv : ∫ u in a..s, (∫ v in a..t, T u v) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        ∫ u in f k..f (k + 1), ∫ v in g l..g (l + 1), T u v := by
    rw [hsplit_u]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hinner : ∀ u ∈ uIcc (f k) (f (k + 1)),
        ∫ v in a..t, T u v = ∑ l ∈ Finset.range N, ∫ v in g l..g (l + 1), T u v := by
      intro u hu
      rw [Set.uIcc_of_le (hf_mono k)] at hu
      have huIcc : u ∈ Icc a b :=
        ⟨(hf_mem k hkN.le).1.trans hu.1, hu.2.trans ((hf_mem (k + 1) hkN).2.trans hs.2)⟩
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := g) (n := N)
        (μ := MeasureTheory.volume) (f := fun v => T u v) fun l hl => by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (hg_mono l)]
          exact hT.comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
            ⟨huIcc, ⟨(hg_mem l hl.le).1.trans hv.1,
              hv.2.trans ((hg_mem (l + 1) hl).2.trans ht.2)⟩⟩
      have hg0 : g 0 = a := by simp [g, gridPt_zero, min_eq_left ht.1]
      have hgN : g N = t := by simp [g, gridPt_top a b hNpos.ne', min_eq_right ht.2]
      rw [hg0, hgN] at hsum
      exact hsum.symm
    rw [intervalIntegral.integral_congr hinner]
    rw [intervalIntegral_finset_sum]
    intro l hl
    have hlN : l < N := Finset.mem_range.mp hl
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (hf_mono k)]
    have hcont_cell : ContinuousOn (fun u => ∫ v in g l..g (l + 1), T u v) (Icc a b) := by
      -- Express as difference of `∫ v in a..g (l+1)` and `∫ v in a..g l`
      have hsub : ∀ u ∈ Icc a b,
          ∫ v in g l..g (l + 1), T u v =
            (∫ v in a..g (l + 1), T u v) - (∫ v in a..g l, T u v) := by
        intro u hu
        have hi1 : IntervalIntegrable (fun v => T u v) MeasureTheory.volume a (g l) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (hg_mem l hlN.le).1]
          exact hT.comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
            ⟨hu, ⟨hv.1, hv.2.trans ((hg_mem l hlN.le).2.trans ht.2)⟩⟩
        have hi2 : IntervalIntegrable (fun v => T u v) MeasureTheory.volume (g l) (g (l + 1)) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (hg_mono l)]
          exact hT.comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
            ⟨hu, ⟨(hg_mem l hlN.le).1.trans hv.1,
              hv.2.trans ((hg_mem (l + 1) hlN).2.trans ht.2)⟩⟩
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      refine ((continuousOn_intervalIntegral_right hT
        ⟨(hg_mem (l + 1) hlN).1, (hg_mem (l + 1) hlN).2.trans ht.2⟩).sub
        (continuousOn_intervalIntegral_right hT
          ⟨(hg_mem l hlN.le).1, (hg_mem l hlN.le).2.trans ht.2⟩)).congr hsub
    exact hcont_cell.mono fun u hu =>
      ⟨(hf_mem k hkN.le).1.trans hu.1, hu.2.trans ((hf_mem (k + 1) hkN).2.trans hs.2)⟩
  -- Bound the cellwise difference between the Riemann sum and the double integral
  rw [Real.dist_eq, hsplit_uv]
  simp only [riemannSum2D]
  rw [← Finset.sum_sub_distrib]
  have hcell_bound : ∀ k ∈ Finset.range N, ∀ l ∈ Finset.range N,
      |(cellWeightLeft a b N k s * cellWeightLeft a b N l t *
          T (gridPt a b N k) (gridPt a b N l)) -
        (∫ u in f k..f (k + 1), ∫ v in g l..g (l + 1), T u v)| ≤
      cellWeightLeft a b N k s * cellWeightLeft a b N l t * ε' := by
    intro k hk l hl
    have hkN : k < N := Finset.mem_range.mp hk
    have hlN : l < N := Finset.mem_range.mp hl
    by_cases hfk : f k = f (k + 1)
    · have hwk : cellWeightLeft a b N k s = 0 := by simp [cellWeightLeft, f] at hfk ⊢; linarith
      rw [hfk, intervalIntegral.integral_same, hwk]; simp
    · by_cases hgl : g l = g (l + 1)
      · have hwl : cellWeightLeft a b N l t = 0 := by simp [cellWeightLeft, g] at hgl ⊢; linarith
        simp [hgl, hwl]
      · -- Both cells have positive width, so `f k = gridPt a b N k` and `g l = gridPt a b N l`!
        have hfk_lt : f k < f (k + 1) := lt_of_le_of_ne (hf_mono k) hfk
        have hgl_lt : g l < g (l + 1) := lt_of_le_of_ne (hg_mono l) hgl
        have hfk_eq : f k = gridPt a b N k := by
          simp only [f] at hfk_lt ⊢
          rcases le_total (gridPt a b N k) s with h | h
          · exact min_eq_left h
          · exfalso
            have h1 : min (gridPt a b N k) s = s := min_eq_right h
            have h2 : min (gridPt a b N (k + 1)) s ≤ s := min_le_right _ _
            linarith
        have hgl_eq : g l = gridPt a b N l := by
          simp only [g] at hgl_lt ⊢
          rcases le_total (gridPt a b N l) t with h | h
          · exact min_eq_left h
          · exfalso
            have h1 : min (gridPt a b N l) t = t := min_eq_right h
            have h2 : min (gridPt a b N (l + 1)) t ≤ t := min_le_right _ _
            linarith
        -- Rewrite the constant term as an iterated integral over the same cell
        have hconst_int :
            cellWeightLeft a b N k s * cellWeightLeft a b N l t *
                T (gridPt a b N k) (gridPt a b N l) =
              ∫ _u in f k..f (k + 1), ∫ _v in g l..g (l + 1),
                T (gridPt a b N k) (gridPt a b N l) := by
          simp [intervalIntegral.integral_const, cellWeightLeft, f, g, smul_eq_mul]
          ring
        rw [hconst_int]
        have hint_c : IntervalIntegrable (fun _u => ∫ _v in g l..g (l + 1),
            T (gridPt a b N k) (gridPt a b N l)) MeasureTheory.volume (f k) (f (k + 1)) :=
          intervalIntegrable_const
        have hint_T : IntervalIntegrable (fun u => ∫ v in g l..g (l + 1), T u v)
            MeasureTheory.volume (f k) (f (k + 1)) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (hf_mono k)]
          have hsub : ∀ u ∈ Icc a b,
              ∫ v in g l..g (l + 1), T u v =
                (∫ v in a..g (l + 1), T u v) - (∫ v in a..g l, T u v) := by
            intro u hu
            have hi1 : IntervalIntegrable (fun v => T u v) MeasureTheory.volume a (g l) := by
              apply ContinuousOn.intervalIntegrable
              rw [Set.uIcc_of_le (hg_mem l hlN.le).1]
              exact hT.comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
                ⟨hu, ⟨hv.1, hv.2.trans ((hg_mem l hlN.le).2.trans ht.2)⟩⟩
            have hi2 : IntervalIntegrable (fun v => T u v) MeasureTheory.volume (g l) (g (l + 1)) := by
              apply ContinuousOn.intervalIntegrable
              rw [Set.uIcc_of_le (hg_mono l)]
              exact hT.comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
                ⟨hu, ⟨(hg_mem l hlN.le).1.trans hv.1,
                  hv.2.trans ((hg_mem (l + 1) hlN).2.trans ht.2)⟩⟩
            linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          exact (((continuousOn_intervalIntegral_right hT
            ⟨(hg_mem (l + 1) hlN).1, (hg_mem (l + 1) hlN).2.trans ht.2⟩).sub
            (continuousOn_intervalIntegral_right hT
              ⟨(hg_mem l hlN.le).1, (hg_mem l hlN.le).2.trans ht.2⟩)).congr hsub).mono
            fun u hu =>
              ⟨(hf_mem k hkN.le).1.trans hu.1, hu.2.trans ((hf_mem (k + 1) hkN).2.trans hs.2)⟩
        rw [← intervalIntegral.integral_sub hint_c hint_T]
        have houter := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := f k) (b := f (k + 1))
          (f := fun u => (∫ _v in g l..g (l + 1), T (gridPt a b N k) (gridPt a b N l)) -
            ∫ v in g l..g (l + 1), T u v)
          (C := cellWeightLeft a b N l t * ε') fun u hu => by
            rw [Set.uIoc_of_le (hf_mono k)] at hu
            have huIcc : u ∈ Icc a b :=
              ⟨(hf_mem k hkN.le).1.trans hu.1.le, hu.2.trans ((hf_mem (k + 1) hkN).2.trans hs.2)⟩
            have hint_v : IntervalIntegrable (fun v => T u v) MeasureTheory.volume (g l) (g (l + 1)) := by
              apply ContinuousOn.intervalIntegrable
              rw [Set.uIcc_of_le (hg_mono l)]
              exact hT.comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
                ⟨huIcc, ⟨(hg_mem l hlN.le).1.trans hv.1,
                  hv.2.trans ((hg_mem (l + 1) hlN).2.trans ht.2)⟩⟩
            rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_v]
            have hinner := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := g l) (b := g (l + 1))
              (f := fun v => T (gridPt a b N k) (gridPt a b N l) - T u v)
              (C := ε') fun v hv => by
                rw [Set.uIoc_of_le (hg_mono l)] at hv
                have hvIcc : v ∈ Icc a b :=
                  ⟨(hg_mem l hlN.le).1.trans hv.1.le, hv.2.trans ((hg_mem (l + 1) hlN).2.trans ht.2)⟩
                have hdu : dist (gridPt a b N k) u < δ := by
                  rw [Real.dist_eq, abs_of_nonpos (by linarith [hfk_eq, hu.1])]
                  have hu_le : u ≤ gridPt a b N (k + 1) := hu.2.trans (min_le_left _ _)
                  linarith [gridPt_succ_sub a b N k]
                have hdv : dist (gridPt a b N l) v < δ := by
                  rw [Real.dist_eq, abs_of_nonpos (by linarith [hgl_eq, hv.1])]
                  have hv_le : v ≤ gridPt a b N (l + 1) := hv.2.trans (min_le_left _ _)
                  linarith [gridPt_succ_sub a b N l]
                have hpd : dist (gridPt a b N k, gridPt a b N l) (u, v) < δ := by
                  rw [Prod.dist_eq]
                  exact max_lt hdu hdv
                have hlt := hdist _ ⟨gridPt_mem_Icc hab hNpos hkN.le,
                  gridPt_mem_Icc hab hNpos hlN.le⟩ (u, v) ⟨huIcc, hvIcc⟩ hpd
                rw [Real.dist_eq] at hlt
                simpa [Real.norm_eq_abs] using hlt.le
            have hgl_nn : 0 ≤ g (l + 1) - g l := sub_nonneg.mpr (hg_mono l)
            rw [abs_of_nonneg hgl_nn] at hinner
            simpa [cellWeightLeft, g, mul_comm] using hinner
        have hfk_nn : 0 ≤ f (k + 1) - f k := sub_nonneg.mpr (hf_mono k)
        rw [abs_of_nonneg hfk_nn] at houter
        simpa [Real.norm_eq_abs, cellWeightLeft, f, mul_assoc, mul_left_comm, mul_comm] using houter
  have htot :
      |∑ k ∈ Finset.range N, ((∑ l ∈ Finset.range N,
          cellWeightLeft a b N k s * cellWeightLeft a b N l t *
            T (gridPt a b N k) (gridPt a b N l)) -
        (∑ l ∈ Finset.range N, ∫ u in f k..f (k + 1), ∫ v in g l..g (l + 1), T u v))| ≤
      (s - a) * (t - a) * ε' := by
    calc
      |∑ k ∈ Finset.range N, ((∑ l ∈ Finset.range N,
            cellWeightLeft a b N k s * cellWeightLeft a b N l t *
              T (gridPt a b N k) (gridPt a b N l)) -
          (∑ l ∈ Finset.range N, ∫ u in f k..f (k + 1), ∫ v in g l..g (l + 1), T u v))|
        ≤ ∑ k ∈ Finset.range N, |(∑ l ∈ Finset.range N,
            cellWeightLeft a b N k s * cellWeightLeft a b N l t *
              T (gridPt a b N k) (gridPt a b N l)) -
          (∑ l ∈ Finset.range N, ∫ u in f k..f (k + 1), ∫ v in g l..g (l + 1), T u v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
            cellWeightLeft a b N k s * cellWeightLeft a b N l t * ε' := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l hl => hcell_bound k hk l hl)
      _ = (∑ k ∈ Finset.range N, cellWeightLeft a b N k s) *
          (∑ l ∈ Finset.range N, cellWeightLeft a b N l t) * ε' := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = (s - a) * (t - a) * ε' := by
          rw [sum_cellWeightLeft hNpos hs, sum_cellWeightLeft hNpos ht]
  have hlt : (s - a) * (t - a) * ε' < ε := by
    have hs1 : 0 ≤ s - a := sub_nonneg.mpr hs.1
    have ht1 : 0 ≤ t - a := sub_nonneg.mpr ht.1
    have hs2 : s - a ≤ b - a := sub_le_sub_right hs.2 a
    have ht2 : t - a ≤ b - a := sub_le_sub_right ht.2 a
    have hprod : (s - a) * (t - a) < M := by
      have h1 : (s - a) * (t - a) ≤ (b - a) * (b - a) := mul_le_mul hs2 ht2 ht1 (by linarith)
      have h2 : (b - a) * (b - a) < (b - a + 1) ^ 2 := by nlinarith
      exact lt_of_le_of_lt h1 h2
    simp only [ε']
    rw [mul_div_assoc', div_lt_iff₀ hM]
    nlinarith
  exact lt_of_le_of_lt htot hlt

/-- Symmetry of the double integral `∫ u in a..s, ∫ v in a..t, T u v` for continuous symmetric `T`. -/
lemma double_integral_left_symm {a b : ℝ} (hab : a ≤ b) {T : ℝ → ℝ → ℝ}
    (hTsymm : ∀ u v, T u v = T v u)
    (hT : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ u in a..s, ∫ v in a..t, T u v) = ∫ u in a..t, ∫ v in a..s, T u v := by
  have h1 := tendsto_riemannSum2D hab hT hs ht
  have h2 := tendsto_riemannSum2D hab hT ht hs
  have heq : (fun N : ℕ => riemannSum2D a b T (N + 1) s t) =
      (fun N : ℕ => riemannSum2D a b T (N + 1) t s) :=
    funext fun N => riemannSum2D_symm a b hTsymm (N + 1) s t
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- PSDness of the left double-integral kernel `(s, t) ↦ ∫ u in a..s, ∫ v in a..t, T u v`. -/
theorem isPSDKernel_double_integral_left {a b : ℝ} (hab : a ≤ b) {T : ℝ → ℝ → ℝ}
    (hTcont : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    (hTpsd : IsPSDKernel (Icc a b) T) :
    IsPSDKernel (Icc a b) (fun s t => ∫ u in a..s, ∫ v in a..t, T u v) :=
  isPSDKernel_of_tendsto (Kseq := fun N s t => riemannSum2D a b T (N + 1) s t)
    (fun N => riemannSum2D_isPSDKernel hab hTpsd (Nat.succ_pos N))
    (fun _ hs _ ht => tendsto_riemannSum2D hab hTcont hs ht)

/-- Reflection helper: `∫ u in s..b, ∫ v in t..b, T u v` equals a left double integral
for the reflected kernel `T̃(u, v) = T (a + b - u) (a + b - v)`. -/
lemma double_integral_right_eq_reflect {a b : ℝ} {T : ℝ → ℝ → ℝ} (s t : ℝ) :
    (∫ u in s..b, ∫ v in t..b, T u v) =
      ∫ u in a..(a + b - s), ∫ v in a..(a + b - t), T (a + b - u) (a + b - v) := by
  have hinner : ∀ u, (∫ v in t..b, T u v) =
      ∫ v in a..(a + b - t), T u (a + b - v) := by
    intro u
    have h1 := intervalIntegral.integral_comp_sub_left (fun v => T u v) (a + b)
      (a := a) (b := a + b - t)
    rw [sub_sub_cancel, add_sub_cancel_left] at h1
    exact h1.symm
  simp_rw [hinner]
  have h2 := intervalIntegral.integral_comp_sub_left
    (fun u => ∫ v in a..(a + b - t), T u (a + b - v)) (a + b) (a := a) (b := a + b - s)
  rw [sub_sub_cancel, add_sub_cancel_left] at h2
  exact h2.symm

/-- Symmetry of the right double integral `∫ u in s..b, ∫ v in t..b, T u v`. -/
lemma double_integral_right_symm {a b : ℝ} (hab : a ≤ b) {T : ℝ → ℝ → ℝ}
    (hTsymm : ∀ u v, T u v = T v u)
    (hT : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ u in s..b, ∫ v in t..b, T u v) = ∫ u in t..b, ∫ v in s..b, T u v := by
  rw [double_integral_right_eq_reflect (a := a) s t,
    double_integral_right_eq_reflect (a := a) t s]
  refine double_integral_left_symm hab (fun u v => hTsymm _ _) ?_
    ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact hT.comp ((continuousOn_const.sub continuousOn_fst).prodMk
      (continuousOn_const.sub continuousOn_snd))
    fun p hp => by
      simp only [Pi.sub_apply]
      exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
        ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩

/-- PSDness of the right double-integral kernel `(s, t) ↦ ∫ u in s..b, ∫ v in t..b, T u v`. -/
theorem isPSDKernel_double_integral_right {a b : ℝ} (hab : a ≤ b) {T : ℝ → ℝ → ℝ}
    (hTcont : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    (hTpsd : IsPSDKernel (Icc a b) T) :
    IsPSDKernel (Icc a b) (fun s t => ∫ u in s..b, ∫ v in t..b, T u v) := by
  have hTref_cont : ContinuousOn (fun p : ℝ × ℝ => T (a + b - p.1) (a + b - p.2))
      (Icc a b ×ˢ Icc a b) :=
    hTcont.comp ((continuousOn_const.sub continuousOn_fst).prodMk
        (continuousOn_const.sub continuousOn_snd))
      fun p hp => by
        simp only [Pi.sub_apply]
        exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
          ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hTref_psd : IsPSDKernel (Icc a b) (fun u v => T (a + b - u) (a + b - v)) :=
    isPSDKernel_comp (S := Icc a b) (T := Icc a b) (fun u => a + b - u)
      (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩) hTpsd
  have hleft := isPSDKernel_double_integral_left hab hTref_cont hTref_psd
  have hcomp : IsPSDKernel (Icc a b)
      (fun s t => ∫ u in a..(a + b - s), ∫ v in a..(a + b - t), T (a + b - u) (a + b - v)) :=
    isPSDKernel_comp (S := Icc a b) (T := Icc a b) (fun s => a + b - s)
      (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) hleft
  have hcomp' := isPSDKernel_iff_quadratic.mp hcomp
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun s hs t ht => ?_, fun r x c hx => ?_⟩
  · rw [double_integral_right_eq_reflect (a := a) s t, double_integral_right_eq_reflect (a := a) t s]
    exact hcomp'.1 s hs t ht
  · have heq : ∀ i j : Fin r,
        (∫ u in x i..b, ∫ v in x j..b, T u v) =
          ∫ u in a..(a + b - x i), ∫ v in a..(a + b - x j), T (a + b - u) (a + b - v) :=
      fun i j => double_integral_right_eq_reflect (x i) (x j)
    simp_rw [heq]
    exact hcomp'.2 r x c hx

/-- PSDness of the left diagonal-jump integral `(s, t) ↦ ∫ u in a..min s t, j u`. -/
theorem isPSDKernel_min_integral {a b : ℝ} {j : ℝ → ℝ}
    (hj_cont : ContinuousOn j (Icc a b)) (hj_nn : ∀ u ∈ Icc a b, 0 ≤ j u) :
    IsPSDKernel (Icc a b) (fun s t => ∫ u in a..min s t, j u) := by
  refine isPSDKernel_min_of_mono (r := fun s => ∫ u in a..s, j u) ?_ ?_
  · intro s hs
    exact intervalIntegral.integral_nonneg hs.1 fun u hu => hj_nn u ⟨hu.1, hu.2.trans hs.2⟩
  · intro s hs t ht hst
    have hi1 : IntervalIntegrable j MeasureTheory.volume a s := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hs.1]
      exact hj_cont.mono fun u hu => ⟨hu.1, hu.2.trans hs.2⟩
    have hi2 : IntervalIntegrable j MeasureTheory.volume s t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hst]
      exact hj_cont.mono fun u hu => ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hnn : 0 ≤ ∫ u in s..t, j u :=
      intervalIntegral.integral_nonneg hst fun u hu => hj_nn u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    linarith

/-- PSDness of the right diagonal-jump integral `(s, t) ↦ ∫ u in max s t..b, j u`. -/
theorem isPSDKernel_max_integral {a b : ℝ} {j : ℝ → ℝ}
    (hj_cont : ContinuousOn j (Icc a b)) (hj_nn : ∀ u ∈ Icc a b, 0 ≤ j u) :
    IsPSDKernel (Icc a b) (fun s t => ∫ u in max s t..b, j u) := by
  refine isPSDKernel_max_of_antitone (r := fun s => ∫ u in s..b, j u) ?_ ?_
  · intro s hs
    exact intervalIntegral.integral_nonneg hs.2 fun u hu => hj_nn u ⟨hs.1.trans hu.1, hu.2⟩
  · intro s hs t ht hst
    have hi1 : IntervalIntegrable j MeasureTheory.volume s t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hst]
      exact hj_cont.mono fun u hu => ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    have hi2 : IntervalIntegrable j MeasureTheory.volume t b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht.2]
      exact hj_cont.mono fun u hu => ⟨ht.1.trans hu.1, hu.2⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hnn : 0 ≤ ∫ u in s..t, j u :=
      intervalIntegral.integral_nonneg hst fun u hu => hj_nn u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    linarith

/-! ### Lemma 4.1(i): Left integration identity and PSD criterion -/

/-- **Lemma 4.1(i) (Identity (4.1))**: Left integration representation of a symmetric kernel `Q`
specified by `Q_up` on `s <= t` with `Q_up a t = 0`. -/
theorem kernel_left_identity {a b : ℝ} (hab : a ≤ b)
    {Q_up d1Q d2Q T : ℝ → ℝ → ℝ}
    (hQ_left : ∀ t ∈ Icc a b, Q_up a t = 0)
    (hd2_left : ∀ u ∈ Icc a b, d2Q a u = 0)
    (hderiv_Q : ∀ t ∈ Icc a b, ∀ u ∈ Icc a t, HasDerivAt (fun x => Q_up x t) (d1Q u t) u)
    (hderiv_d1 : ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, HasDerivAt (fun y => d1Q u y) (T u v) v)
    (hderiv_d2 : ∀ u ∈ Icc a b, ∀ v ∈ Icc a u, HasDerivAt (fun x => d2Q x u) (T v u) v)
    (hT_symm : ∀ u v, T u v = T v u)
    (hT_cont : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    (hj_cont : ContinuousOn (fun u => d1Q u u - d2Q u u) (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (if s ≤ t then Q_up s t else Q_up t s) =
      (∫ u in a..s, ∫ v in a..t, T u v) + ∫ u in a..min s t, (d1Q u u - d2Q u u) := by
  -- First prove the identity for ordered pairs `a <= s' <= t' <= b`.
  have hord : ∀ s' ∈ Icc a b, ∀ t' ∈ Icc a b, s' ≤ t' →
      Q_up s' t' =
        (∫ u in a..s', ∫ v in a..t', T u v) + ∫ u in a..s', (d1Q u u - d2Q u u) := by
    intro s' hs' t' ht' hst'
    -- For every `u in [a, t']`, express `d1Q u t'` using FTC on `[a, u]` and `[u, t']`.
    have hd1_eq : ∀ u ∈ Icc a t',
        d1Q u t' = (∫ v in a..t', T u v) + (d1Q u u - d2Q u u) := by
      intro u hu
      have huIcc : u ∈ Icc a b := ⟨hu.1, hu.2.trans ht'.2⟩
      have hT_int1 : IntervalIntegrable (fun v => T u v) MeasureTheory.volume a u := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hu.1]
        exact hT_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun v hv => ⟨huIcc, ⟨hv.1, hv.2.trans huIcc.2⟩⟩
      have hT_int2 : IntervalIntegrable (fun v => T u v) MeasureTheory.volume u t' := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hu.2]
        exact hT_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun v hv => ⟨huIcc, ⟨hu.1.trans hv.1, hv.2.trans ht'.2⟩⟩
      -- Step 1: `d2Q u u = ∫ v in a..u, T u v`
      have hstep1 : ∫ v in a..u, T u v = d2Q u u := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => d2Q x u) (f' := fun v => T v u)
          (fun v hv => by
            rw [Set.uIcc_of_le hu.1] at hv
            exact hderiv_d2 u huIcc v hv)
          (by
            have hsym : (fun v => T v u) = (fun v => T u v) := funext fun v => hT_symm v u
            rw [hsym]; exact hT_int1)
        have hsym : (fun v => T v u) = (fun v => T u v) := funext fun v => hT_symm v u
        rw [hsym, hd2_left u huIcc, sub_zero] at hftc
        exact hftc
      -- Step 2: `d1Q u t' - d1Q u u = ∫ v in u..t', T u v`
      have hstep2 : ∫ v in u..t', T u v = d1Q u t' - d1Q u u :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y => d1Q u y) (f' := fun v => T u v)
          (fun v hv => by
            rw [Set.uIcc_of_le hu.2] at hv
            exact hderiv_d1 u huIcc v ⟨hv.1, hv.2.trans ht'.2⟩)
          hT_int2
      have hadd := intervalIntegral.integral_add_adjacent_intervals hT_int1 hT_int2
      linarith
    -- Integrate `u` from `a` to `s'` using `Q_up a t' = 0`.
    have hint_T_u : IntervalIntegrable (fun u => ∫ v in a..t', T u v)
        MeasureTheory.volume a s' := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hs'.1]
      exact (continuousOn_intervalIntegral_right hT_cont ht').mono
        fun u hu => ⟨hu.1, hu.2.trans hs'.2⟩
    have hint_j_u : IntervalIntegrable (fun u => d1Q u u - d2Q u u)
        MeasureTheory.volume a s' := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hs'.1]
      exact hj_cont.mono fun u hu => ⟨hu.1, hu.2.trans hs'.2⟩
    have hint_d1 : IntervalIntegrable (fun u => d1Q u t') MeasureTheory.volume a s' := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hs'.1]
      have hcont_sum : ContinuousOn (fun u => (∫ v in a..t', T u v) + (d1Q u u - d2Q u u)) (Icc a s') :=
        ((continuousOn_intervalIntegral_right hT_cont ht').add hj_cont).mono
          fun u hu => ⟨hu.1, hu.2.trans hs'.2⟩
      exact hcont_sum.congr fun u hu => hd1_eq u ⟨hu.1, hu.2.trans hst'⟩
    have hftcQ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Q_up x t') (f' := fun u => d1Q u t')
      (fun u hu => by
        rw [Set.uIcc_of_le hs'.1] at hu
        exact hderiv_Q t' ht' u ⟨hu.1, hu.2.trans hst'⟩)
      hint_d1
    rw [hQ_left t' ht', sub_zero] at hftcQ
    rw [← hftcQ]
    have hcongr : ∫ u in a..s', d1Q u t' =
        ∫ u in a..s', ((∫ v in a..t', T u v) + (d1Q u u - d2Q u u)) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le hs'.1] at hu
        exact hd1_eq u ⟨hu.1, hu.2.trans hst'⟩
    rw [hcongr, intervalIntegral.integral_add hint_T_u hint_j_u]
  by_cases hst : s ≤ t
  · simp only [hst, ↓reduceIte, min_eq_left hst]
    exact hord s hs t ht hst
  · simp only [hst, ↓reduceIte]
    have hts : t ≤ s := le_of_not_ge hst
    rw [min_eq_right hts, hord t ht s hs hts, double_integral_left_symm hab hT_symm hT_cont hs ht]

/-- **Lemma 4.1(i) (PSD criterion)**: If `T` is PSD on `[a, b]` and `j_Q >= 0` on `[a, b]`,
then the symmetric kernel `Q` is PSD on `[a, b]`. -/
theorem isPSDKernel_of_left_int_rule {a b : ℝ} (hab : a ≤ b)
    {Q_up d1Q d2Q T : ℝ → ℝ → ℝ}
    (hQ_left : ∀ t ∈ Icc a b, Q_up a t = 0)
    (hd2_left : ∀ u ∈ Icc a b, d2Q a u = 0)
    (hderiv_Q : ∀ t ∈ Icc a b, ∀ u ∈ Icc a t, HasDerivAt (fun x => Q_up x t) (d1Q u t) u)
    (hderiv_d1 : ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, HasDerivAt (fun y => d1Q u y) (T u v) v)
    (hderiv_d2 : ∀ u ∈ Icc a b, ∀ v ∈ Icc a u, HasDerivAt (fun x => d2Q x u) (T v u) v)
    (hT_symm : ∀ u v, T u v = T v u)
    (hT_cont : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    (hj_cont : ContinuousOn (fun u => d1Q u u - d2Q u u) (Icc a b))
    (hT_psd : IsPSDKernel (Icc a b) T)
    (hj_nn : ∀ u ∈ Icc a b, 0 ≤ d1Q u u - d2Q u u) :
    IsPSDKernel (Icc a b) (fun s t => if s ≤ t then Q_up s t else Q_up t s) := by
  have hsum : IsPSDKernel (Icc a b)
      (fun s t => (∫ u in a..s, ∫ v in a..t, T u v) + ∫ u in a..min s t, (d1Q u u - d2Q u u)) :=
    isPSDKernel_add (isPSDKernel_double_integral_left hab hT_cont hT_psd)
      (isPSDKernel_min_integral hj_cont hj_nn)
  have hsum' := isPSDKernel_iff_quadratic.mp hsum
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun s hs t ht => ?_, fun r x c hx => ?_⟩
  · rw [kernel_left_identity hab hQ_left hd2_left hderiv_Q hderiv_d1 hderiv_d2 hT_symm hT_cont hj_cont hs ht,
      kernel_left_identity hab hQ_left hd2_left hderiv_Q hderiv_d1 hderiv_d2 hT_symm hT_cont hj_cont ht hs]
    exact hsum'.1 s hs t ht
  · have heq : ∀ i j : Fin r,
        (if x i ≤ x j then Q_up (x i) (x j) else Q_up (x j) (x i)) =
          (∫ u in a..x i, ∫ v in a..x j, T u v) + ∫ u in a..min (x i) (x j), (d1Q u u - d2Q u u) :=
      fun i j => kernel_left_identity hab hQ_left hd2_left hderiv_Q hderiv_d1 hderiv_d2
        hT_symm hT_cont hj_cont (hx i) (hx j)
    simp_rw [heq]
    exact hsum'.2 r x c hx

/-! ### Lemma 4.1(ii): Right integration identity and PSD criterion -/

/-- **Lemma 4.1(ii) (Identity (4.2))**: Right integration representation of a symmetric kernel `Q`
specified by `Q_up` on `s <= t` with `Q_up s b = 0`. -/
theorem kernel_right_identity {a b : ℝ} (hab : a ≤ b)
    {Q_up d1Q d2Q T : ℝ → ℝ → ℝ}
    (hQ_right : ∀ s ∈ Icc a b, Q_up s b = 0)
    (hd1_right : ∀ u ∈ Icc a b, d1Q u b = 0)
    (hderiv_Q : ∀ s ∈ Icc a b, ∀ v ∈ Icc s b, HasDerivAt (fun y => Q_up s y) (d2Q s v) v)
    (hderiv_d1 : ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, HasDerivAt (fun y => d1Q u y) (T u v) v)
    (hderiv_d2 : ∀ u ∈ Icc a b, ∀ v ∈ Icc a u, HasDerivAt (fun x => d2Q x u) (T v u) v)
    (hT_symm : ∀ u v, T u v = T v u)
    (hT_cont : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    (hj_cont : ContinuousOn (fun u => d1Q u u - d2Q u u) (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (if s ≤ t then Q_up s t else Q_up t s) =
      (∫ u in s..b, ∫ v in t..b, T u v) + ∫ u in max s t..b, (d1Q u u - d2Q u u) := by
  -- Reflect via `u ↦ a + b - u` and apply `kernel_left_identity`!
  let R : ℝ → ℝ := fun u => a + b - u
  have hR_invol : ∀ u, R (R u) = u := fun u => by simp [R]
  have hR_mem : ∀ {u}, u ∈ Icc a b → R u ∈ Icc a b := fun {u} hu =>
    ⟨by simp only [R]; linarith [hu.2], by simp only [R]; linarith [hu.1]⟩
  have hR_deriv : ∀ u, HasDerivAt R (-1) u := fun u => by
    have h := (hasDerivAt_id u).const_sub (a + b)
    simpa [R] using h
  let Q_up' : ℝ → ℝ → ℝ := fun s' t' => Q_up (R t') (R s')
  let d1Q' : ℝ → ℝ → ℝ := fun s' t' => -d2Q (R t') (R s')
  let d2Q' : ℝ → ℝ → ℝ := fun s' t' => -d1Q (R t') (R s')
  let T' : ℝ → ℝ → ℝ := fun u v => T (R u) (R v)
  have hleft := kernel_left_identity hab
    (Q_up := Q_up') (d1Q := d1Q') (d2Q := d2Q') (T := T')
    (hQ_left := fun t' ht' => by
      simp only [Q_up', R, add_sub_cancel_left]
      exact hQ_right (R t') (hR_mem ht'))
    (hd2_left := fun u hu => by
      simp only [d2Q', R, add_sub_cancel_left]
      rw [hd1_right (R u) (hR_mem hu), neg_zero])
    (hderiv_Q := fun t' ht' u hu => by
      have hu' : R u ∈ Icc (R t') b :=
        ⟨by simp only [R]; linarith [hu.2], by simp only [R]; linarith [hu.1]⟩
      have hcomp : HasDerivAt (fun x => Q_up (R t') (R x)) (d2Q (R t') (R u) * (-1)) u :=
        HasDerivAt.comp u (hderiv_Q (R t') (hR_mem ht') (R u) hu') (hR_deriv u)
      rw [mul_neg_one] at hcomp
      exact hcomp)
    (hderiv_d1 := fun u hu v hv => by
      have hv' : R v ∈ Icc a (R u) :=
        ⟨by simp only [R]; linarith [hv.2], by simp only [R]; linarith [hv.1]⟩
      have hcomp : HasDerivAt (fun y => -d2Q (R y) (R u)) (-(T (R v) (R u) * (-1))) v :=
        (HasDerivAt.comp v (hderiv_d2 (R u) (hR_mem hu) (R v) hv') (hR_deriv v)).neg
      have hval : -(T (R v) (R u) * (-1)) = T' u v := by simp only [T', hT_symm]; ring
      rw [hval] at hcomp
      exact hcomp)
    (hderiv_d2 := fun u hu v hv => by
      have hv' : R v ∈ Icc (R u) b :=
        ⟨by simp only [R]; linarith [hv.2], by simp only [R]; linarith [hv.1]⟩
      have hcomp : HasDerivAt (fun x => -d1Q (R u) (R x)) (-(T (R u) (R v) * (-1))) v :=
        (HasDerivAt.comp v (hderiv_d1 (R u) (hR_mem hu) (R v) hv') (hR_deriv v)).neg
      have hval : -(T (R u) (R v) * (-1)) = T' v u := by simp only [T', hT_symm]; ring
      rw [hval] at hcomp
      exact hcomp)
    (hT_symm := fun u v => hT_symm (R u) (R v))
    (hT_cont := hT_cont.comp ((continuousOn_const.sub continuousOn_fst).prodMk
        (continuousOn_const.sub continuousOn_snd))
      fun p hp => ⟨hR_mem hp.1, hR_mem hp.2⟩)
    (hj_cont := by
      have hjeq : (fun u => d1Q' u u - d2Q' u u) = (fun u => d1Q (R u) (R u) - d2Q (R u) (R u)) :=
        funext fun u => by simp [d1Q', d2Q']; ring
      rw [hjeq]
      exact hj_cont.comp (continuousOn_const.sub continuousOn_id) fun u hu => hR_mem hu)
    (s := R s) (t := R t) (hR_mem hs) (hR_mem ht)
  -- Convert the reflected LHS and RHS back to `(s, t)`
  have hLHS : (if R s ≤ R t then Q_up' (R s) (R t) else Q_up' (R t) (R s)) =
      (if s ≤ t then Q_up s t else Q_up t s) := by
    by_cases hst : s ≤ t
    · have hts' : R t ≤ R s := by simp only [R]; linarith
      by_cases heq : s = t
      · subst heq; simp [Q_up', hR_invol]
      · have hlt : R t < R s := by simp only [R]; exact sub_lt_sub_left (lt_of_le_of_ne hst heq) _
        simp [hst, not_le.mpr hlt, Q_up', hR_invol]
    · have hlt' : R s ≤ R t := by simp only [R]; linarith
      simp [hst, hlt', Q_up', hR_invol]
  have hRHS1 : (∫ u in a..R s, ∫ v in a..R t, T' u v) = ∫ u in s..b, ∫ v in t..b, T u v :=
    (double_integral_right_eq_reflect (a := a) (b := b) (T := T) s t).symm
  have hRHS2 : (∫ u in a..min (R s) (R t), (d1Q' u u - d2Q' u u)) =
      ∫ u in max s t..b, (d1Q u u - d2Q u u) := by
    have hjeq : (fun u => d1Q' u u - d2Q' u u) = (fun u => d1Q (R u) (R u) - d2Q (R u) (R u)) :=
      funext fun u => by simp [d1Q', d2Q']; ring
    rw [hjeq]
    have hmin : min (R s) (R t) = a + b - max s t := by
      simp only [R]
      rcases le_total s t with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]
      · rw [max_eq_left h, min_eq_left (by linarith)]
    rw [hmin]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u => d1Q u u - d2Q u u) (a + b) (a := a) (b := a + b - max s t)
    simpa [R, sub_sub_cancel] using hsub
  rw [← hLHS, hleft, hRHS1, hRHS2]

/-- **Lemma 4.1(ii) (PSD criterion)**: If `T` is PSD on `[a, b]` and `j_Q >= 0` on `[a, b]`,
then the symmetric kernel `Q` is PSD on `[a, b]`. -/
theorem isPSDKernel_of_right_int_rule {a b : ℝ} (hab : a ≤ b)
    {Q_up d1Q d2Q T : ℝ → ℝ → ℝ}
    (hQ_right : ∀ s ∈ Icc a b, Q_up s b = 0)
    (hd1_right : ∀ u ∈ Icc a b, d1Q u b = 0)
    (hderiv_Q : ∀ s ∈ Icc a b, ∀ v ∈ Icc s b, HasDerivAt (fun y => Q_up s y) (d2Q s v) v)
    (hderiv_d1 : ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, HasDerivAt (fun y => d1Q u y) (T u v) v)
    (hderiv_d2 : ∀ u ∈ Icc a b, ∀ v ∈ Icc a u, HasDerivAt (fun x => d2Q x u) (T v u) v)
    (hT_symm : ∀ u v, T u v = T v u)
    (hT_cont : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc a b ×ˢ Icc a b))
    (hj_cont : ContinuousOn (fun u => d1Q u u - d2Q u u) (Icc a b))
    (hT_psd : IsPSDKernel (Icc a b) T)
    (hj_nn : ∀ u ∈ Icc a b, 0 ≤ d1Q u u - d2Q u u) :
    IsPSDKernel (Icc a b) (fun s t => if s ≤ t then Q_up s t else Q_up t s) := by
  have hsum : IsPSDKernel (Icc a b)
      (fun s t => (∫ u in s..b, ∫ v in t..b, T u v) + ∫ u in max s t..b, (d1Q u u - d2Q u u)) :=
    isPSDKernel_add (isPSDKernel_double_integral_right hab hT_cont hT_psd)
      (isPSDKernel_max_integral hj_cont hj_nn)
  have hsum' := isPSDKernel_iff_quadratic.mp hsum
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun s hs t ht => ?_, fun r x c hx => ?_⟩
  · rw [kernel_right_identity hab hQ_right hd1_right hderiv_Q hderiv_d1 hderiv_d2 hT_symm hT_cont hj_cont hs ht,
      kernel_right_identity hab hQ_right hd1_right hderiv_Q hderiv_d1 hderiv_d2 hT_symm hT_cont hj_cont ht hs]
    exact hsum'.1 s hs t ht
  · have heq : ∀ i j : Fin r,
        (if x i ≤ x j then Q_up (x i) (x j) else Q_up (x j) (x i)) =
          (∫ u in x i..b, ∫ v in x j..b, T u v) + ∫ u in max (x i) (x j)..b, (d1Q u u - d2Q u u) :=
      fun i j => kernel_right_identity hab hQ_right hd1_right hderiv_Q hderiv_d1 hderiv_d2
        hT_symm hT_cont hj_cont (hx i) (hx j)
    simp_rw [heq]
    exact hsum'.2 r x c hx

/-! ### Truncated positive-part Gram integral identity (for Section 9, Lemma 9.1) -/

/-- For `x <= 1` and `ε <= 1`, the positive-part integral `∫ r in ε..1, max (r - x) 0 * f r`
equals `∫ r in max x ε..1, (r - x) * f r`. -/
lemma integral_max_sub_eq {ε : ℝ} (hε1 : ε ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc ε 1)) {x : ℝ} (hx1 : x ≤ 1) :
    (∫ r in ε..1, max (r - x) 0 * f r) = ∫ r in max x ε..1, (r - x) * f r := by
  have hεm : ε ≤ max x ε := le_max_right x ε
  have hm1 : max x ε ≤ 1 := max_le hx1 hε1
  have hmax_cont : Continuous (fun r : ℝ => max (r - x) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hi1 : IntervalIntegrable (fun r => max (r - x) 0 * f r)
      MeasureTheory.volume ε (max x ε) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hεm]
    exact hmax_cont.continuousOn.mul (hf.mono fun r hr => ⟨hr.1, hr.2.trans hm1⟩)
  have hi2 : IntervalIntegrable (fun r => max (r - x) 0 * f r)
      MeasureTheory.volume (max x ε) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hm1]
    exact hmax_cont.continuousOn.mul (hf.mono fun r hr => ⟨hεm.trans hr.1, hr.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  rcases le_total x ε with hxε | hεx
  · rw [max_eq_right hxε, intervalIntegral.integral_same, zero_add]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hε1] at hr
    rw [max_eq_left (by linarith [hr.1])]
  · rw [max_eq_left hεx]
    have hz : ∫ r in ε..x, max (r - x) 0 * f r = 0 :=
      intervalIntegral_eq_zero_of_forall_eq_zero fun r hr => by
        rw [Set.uIcc_of_le hεx] at hr
        rw [max_eq_right (sub_nonpos.mpr hr.2), zero_mul]
    rw [hz, zero_add]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hx1] at hr
    rw [max_eq_left (sub_nonneg.mpr hr.1)]

/-- Derivative of `x ↦ ∫ r in ε..1, max (r - x) 0 * f r` at any `t <= 1` equals
`- ∫ r in max t ε..1, f r`. -/
lemma hasDerivAt_max_sub_integral {ε : ℝ} (hε1 : ε ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc ε 1)) {t : ℝ} (ht1 : t ≤ 1) :
    HasDerivAt (fun x => ∫ r in ε..1, max (r - x) 0 * f r)
      (-(∫ r in max t ε..1, f r)) t := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc ε 1, |f r| ≤ M := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hf with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, fun r hr => ?_⟩
    have hCr : |f r| ≤ C := by simpa [Real.norm_eq_abs] using hC r hr
    exact hCr.trans (le_max_left _ _)
  have hclamp_lip : ∀ x y : ℝ, x ≤ y →
      min (max y ε) 1 - min (max x ε) 1 ≤ y - x := by
    intro x y hxy
    have h1 : max y ε - max x ε ≤ y - x := by
      rcases le_total y ε with hy | hy <;> rcases le_total x ε with hx | hx
      · rw [max_eq_right hy, max_eq_right hx]; linarith
      · rw [max_eq_right hy, max_eq_left hx]; linarith
      · rw [max_eq_left hy, max_eq_right hx]; linarith
      · rw [max_eq_left hy, max_eq_left hx]
    rcases le_total (max y ε) 1 with hy1 | hy1 <;> rcases le_total (max x ε) 1 with hx1 | hx1
    · rw [min_eq_left hy1, min_eq_left hx1]; exact h1
    · rw [min_eq_left hy1, min_eq_right hx1]; linarith
    · rw [min_eq_right hy1, min_eq_left hx1]; linarith
    · rw [min_eq_right hy1, min_eq_right hx1]; linarith
  have hdiff_bound : ∀ h : ℝ,
      |(∫ r in ε..1, max (r - (t + h)) 0 * f r) - (∫ r in ε..1, max (r - t) 0 * f r) -
        h * (-(∫ r in max t ε..1, f r))| ≤ 2 * M * |h| ^ 2 := by
    intro h
    set p : ℝ := max t ε
    set a0 : ℝ := min (max (min t (t + h)) ε) 1
    set a1 : ℝ := min (max (max t (t + h)) ε) 1
    have hp_lo : ε ≤ p := le_max_right t ε
    have hp_hi : p ≤ 1 := max_le ht1 hε1
    have ha0_lo : ε ≤ a0 := le_min (le_max_right _ _) hε1
    have ha0_p : a0 ≤ p := (min_le_left _ _).trans (max_le_max_right ε (min_le_left _ _))
    have hp_a1 : p ≤ a1 := le_min (max_le_max_right ε (le_max_left _ _)) hp_hi
    have ha1_hi : a1 ≤ 1 := min_le_right _ _
    have ha0_a1 : a0 ≤ a1 := ha0_p.trans hp_a1
    have hwidth : a1 - a0 ≤ |h| := by
      have h1 := hclamp_lip (min t (t + h)) (max t (t + h)) (min_le_max)
      have h2 : max t (t + h) - min t (t + h) = |h| := by
        rcases le_total 0 h with hh | hh
        · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg hh]; ring
        · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos hh]; ring
      linarith
    have hmc1 : Continuous (fun r : ℝ => max (r - (t + h)) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    have hmc2 : Continuous (fun r : ℝ => max (r - t) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    have hint_diff : ∀ u v, ε ≤ u → u ≤ v → v ≤ 1 →
        IntervalIntegrable (fun r => (max (r - (t + h)) 0 - max (r - t) 0) * f r)
          MeasureTheory.volume u v := by
      intro u v hu huv hv
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le huv]
      exact (hmc1.sub hmc2).continuousOn.mul (hf.mono fun r hr => ⟨hu.trans hr.1, hr.2.trans hv⟩)
    have hint1 : IntervalIntegrable (fun r => max (r - (t + h)) 0 * f r) MeasureTheory.volume ε 1 := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hε1]
      exact hmc1.continuousOn.mul hf
    have hint2 : IntervalIntegrable (fun r => max (r - t) 0 * f r) MeasureTheory.volume ε 1 := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hε1]
      exact hmc2.continuousOn.mul hf
    have hsub_eq : (∫ r in ε..1, max (r - (t + h)) 0 * f r) - (∫ r in ε..1, max (r - t) 0 * f r) =
        ∫ r in ε..1, (max (r - (t + h)) 0 - max (r - t) 0) * f r := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hsub_eq]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_diff ε a0 le_rfl ha0_lo (ha0_a1.trans ha1_hi))
      (hint_diff a0 a1 ha0_lo ha0_a1 ha1_hi)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_diff ε a1 le_rfl (ha0_lo.trans ha0_a1) ha1_hi)
      (hint_diff a1 1 (ha0_lo.trans ha0_a1) ha1_hi le_rfl)
    have hpart1 : ∫ r in ε..a0, (max (r - (t + h)) 0 - max (r - t) 0) * f r = 0 := by
      by_cases hεa0 : ε = a0
      · rw [hεa0, intervalIntegral.integral_same]
      · have hlt : ε < a0 := lt_of_le_of_ne ha0_lo hεa0
        have hle_min : a0 ≤ min t (t + h) := by
          have ha0_le : a0 ≤ max (min t (t + h)) ε := min_le_left _ _
          rcases le_total (min t (t + h)) ε with hm | hm
          · rw [max_eq_right hm] at ha0_le; linarith
          · rwa [max_eq_left hm] at ha0_le
        refine intervalIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
        rw [Set.uIcc_of_le ha0_lo] at hr
        have hrt : r ≤ t := (hr.2.trans hle_min).trans (min_le_left _ _)
        have hrth : r ≤ t + h := (hr.2.trans hle_min).trans (min_le_right _ _)
        rw [max_eq_right (sub_nonpos.mpr hrth), max_eq_right (sub_nonpos.mpr hrt), sub_self, zero_mul]
    have hpart3 : ∫ r in a1..1, (max (r - (t + h)) 0 - max (r - t) 0) * f r =
        (-h) * ∫ r in a1..1, f r := by
      by_cases ha11 : a1 = 1
      · rw [ha11, intervalIntegral.integral_same, intervalIntegral.integral_same, mul_zero]
      · have hlt : a1 < 1 := lt_of_le_of_ne ha1_hi ha11
        have hge_max : max t (t + h) ≤ a1 := by
          have ha1_eq : a1 = max (max t (t + h)) ε := by
            simp only [a1] at hlt ⊢
            rcases le_total (max (max t (t + h)) ε) 1 with hm | hm
            · exact min_eq_left hm
            · rw [min_eq_right hm] at hlt; exact absurd hlt (lt_irrefl 1)
          rw [ha1_eq]; exact le_max_left _ _
        have hcongr : ∫ r in a1..1, (max (r - (t + h)) 0 - max (r - t) 0) * f r =
            ∫ r in a1..1, (-h) * f r := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [Set.uIcc_of_le ha1_hi] at hr
          have hrt : t ≤ r := (le_max_left _ _).trans (hge_max.trans hr.1)
          have hrth : t + h ≤ r := (le_max_right _ _).trans (hge_max.trans hr.1)
          rw [max_eq_left (sub_nonneg.mpr hrth), max_eq_left (sub_nonneg.mpr hrt)]
          ring
        rw [hcongr, intervalIntegral.integral_const_mul]
    have hf_split := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := p) (b := a1) (c := 1) (f := f)
      (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hp_a1]
          exact hf.mono fun r hr => ⟨hp_lo.trans hr.1, hr.2.trans ha1_hi⟩)
      (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le ha1_hi]
          exact hf.mono fun r hr => ⟨(hp_lo.trans hp_a1).trans hr.1, hr.2⟩)
    have hrem_eq : (∫ r in ε..1, (max (r - (t + h)) 0 - max (r - t) 0) * f r) -
        h * (-(∫ r in p..1, f r)) =
        (∫ r in a0..a1, (max (r - (t + h)) 0 - max (r - t) 0) * f r) +
          h * ∫ r in p..a1, f r := by
      rw [← hsplit2, ← hsplit1, hpart1, hpart3, ← hf_split]
      ring
    rw [hrem_eq]
    have hb1 : |∫ r in a0..a1, (max (r - (t + h)) 0 - max (r - t) 0) * f r| ≤
        M * |h| ^ 2 := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a0) (b := a1) (C := |h| * M) fun r hr => by
          rw [Set.uIoc_of_le ha0_a1] at hr
          have hrIcc : r ∈ Icc ε 1 := ⟨ha0_lo.trans hr.1.le, hr.2.trans ha1_hi⟩
          have hmax_lip : |max (r - (t + h)) 0 - max (r - t) 0| ≤ |h| := by
            have := abs_max_sub_max_le_abs (r - (t + h)) (r - t) 0
            simpa [sub_sub_sub_cancel_left, abs_neg] using this
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul hmax_lip (hM r hrIcc) (abs_nonneg _) (abs_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha0_a1)] at h1
      calc
        |∫ r in a0..a1, (max (r - (t + h)) 0 - max (r - t) 0) * f r|
          ≤ |h| * M * (a1 - a0) := h1
        _ ≤ |h| * M * |h| := mul_le_mul_of_nonneg_left hwidth (mul_nonneg (abs_nonneg _) hM0)
        _ = M * |h| ^ 2 := by ring
    have hb2 : |h * ∫ r in p..a1, f r| ≤ M * |h| ^ 2 := by
      rw [abs_mul]
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := p) (b := a1) (f := f) (C := M) fun r hr => by
          rw [Set.uIoc_of_le hp_a1] at hr
          simpa [Real.norm_eq_abs] using hM r ⟨hp_lo.trans hr.1.le, hr.2.trans ha1_hi⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp_a1)] at h2
      have hpa1 : a1 - p ≤ |h| := by linarith
      calc
        |h| * |∫ r in p..a1, f r|
          ≤ |h| * (M * (a1 - p)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ |h| * (M * |h|) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpa1 hM0) (abs_nonneg _)
        _ = M * |h| ^ 2 := by ring
    exact (abs_add_le _ _).trans (by linarith)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨δ / (2 * M + 1), div_pos hδ (by linarith), fun h hne hh => ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
  rw [Real.dist_eq, sub_zero] at hh
  rw [Real.dist_eq, smul_eq_mul]
  have hrew : h⁻¹ * ((∫ r in ε..1, max (r - (t + h)) 0 * f r) -
      (∫ r in ε..1, max (r - t) 0 * f r)) - -(∫ r in max t ε..1, f r) =
      h⁻¹ * ((∫ r in ε..1, max (r - (t + h)) 0 * f r) - (∫ r in ε..1, max (r - t) 0 * f r) -
        h * -(∫ r in max t ε..1, f r)) := by
    field_simp [hne]
  rw [hrew, abs_mul, abs_inv]
  have h1 : |h|⁻¹ * |(∫ r in ε..1, max (r - (t + h)) 0 * f r) -
      (∫ r in ε..1, max (r - t) 0 * f r) - h * -(∫ r in max t ε..1, f r)| ≤
      2 * M * |h| := by
    have hb := hdiff_bound h
    have hpos : 0 < |h| := abs_pos.mpr hne
    calc
      |h|⁻¹ * _ ≤ |h|⁻¹ * (2 * M * |h| ^ 2) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
      _ = 2 * M * |h| := by field_simp [hpos.ne']
  have h2 : 2 * M * |h| < δ := by
    have h3 : (2 * M + 1) * |h| < δ := (lt_div_iff₀' (by linarith : 0 < 2 * M + 1)).mp hh
    have : 0 < |h| := abs_pos.mpr hne
    nlinarith
  exact lt_of_le_of_lt h1 h2

/-- Iterated integral identity for the truncated positive-part Gram kernel:
for `0 < ε' <= ε <= 1`, continuous `j` on `[ε', 1]`, and `s, t in [ε', 1]`,
`∫ r in ε..1, max (r - s) 0 * max (r - t) 0 * j r = ∫ u in s..1, ∫ v in t..1, ∫ r in max (max u v) ε..1, j r`. -/
theorem trunc_posPart_gram_eq_double_integral {ε' ε : ℝ} (hε'ε : ε' ≤ ε) (hε1 : ε ≤ 1)
    {j : ℝ → ℝ} (hj : ContinuousOn j (Icc ε' 1))
    {s t : ℝ} (hs : s ∈ Icc ε' 1) (ht : t ∈ Icc ε' 1) :
    (∫ r in ε..1, max (r - s) 0 * max (r - t) 0 * j r) =
      ∫ u in s..1, ∫ v in t..1, ∫ r in max (max u v) ε..1, j r := by
  have hjε : ContinuousOn j (Icc ε 1) := hj.mono fun r hr => ⟨hε'ε.trans hr.1, hr.2⟩
  let H : ℝ → ℝ → ℝ := fun x y => ∫ r in ε..1, max (r - x) 0 * max (r - y) 0 * j r
  let d1H : ℝ → ℝ → ℝ := fun _x y => -(∫ r in ε..1, max (r - y) 0 * j r)
  let d2H : ℝ → ℝ → ℝ := fun x y => -(∫ r in max y ε..1, (r - x) * j r)
  let K : ℝ → ℝ → ℝ := fun u v => ∫ r in max (max u v) ε..1, j r
  have hK_symm : ∀ u v, K u v = K v u := fun u v => by simp only [K, max_comm u v]
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc ε' 1 ×ˢ Icc ε' 1) := by
    have hI : ContinuousOn (fun w : ℝ => ∫ r in w..1, j r) (Icc ε 1) := by
      have hrew : ∀ w ∈ Icc ε 1, (∫ r in w..1, j r) = (∫ r in ε..1, j r) - ∫ r in ε..w, j r := by
        intro w hw
        have hi1 : IntervalIntegrable j MeasureTheory.volume ε w := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hw.1]
          exact hjε.mono fun r hr => ⟨hr.1, hr.2.trans hw.2⟩
        have hi2 : IntervalIntegrable j MeasureTheory.volume w 1 := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hw.2]
          exact hjε.mono fun r hr => ⟨hw.1.trans hr.1, hr.2⟩
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      refine (continuousOn_const.sub ?_).congr hrew
      exact (intervalIntegral.continuousOn_primitive_interval' (by
        apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hε1]; exact hjε)
        (left_mem_uIcc)).mono (by rw [Set.uIcc_of_le hε1])
    have hmap_cont : Continuous (fun p : ℝ × ℝ => max (max p.1 p.2) ε) :=
      (continuous_fst.max continuous_snd).max continuous_const
    exact hI.comp hmap_cont.continuousOn fun p hp =>
      ⟨le_max_right _ _, max_le (max_le hp.1.2 hp.2.2) hε1⟩
  have hH_symm : ∀ x y, H x y = H y x := fun x y => by
    simp only [H]; refine intervalIntegral.integral_congr fun r _ => by ring
  have hright := kernel_right_identity (hε'ε.trans hε1)
    (Q_up := H) (d1Q := d1H) (d2Q := d2H) (T := K)
    (hQ_right := fun x _ =>
      intervalIntegral_eq_zero_of_forall_eq_zero fun r hr => by
        rw [Set.uIcc_of_le hε1] at hr
        rw [max_eq_right (sub_nonpos.mpr hr.2), mul_zero, zero_mul])
    (hd1_right := fun _ _ => by
      simp only [d1H, neg_eq_zero]
      exact intervalIntegral_eq_zero_of_forall_eq_zero fun r hr => by
        rw [Set.uIcc_of_le hε1] at hr
        rw [max_eq_right (sub_nonpos.mpr hr.2), zero_mul])
    (hderiv_Q := fun x _ v hv => by
      have hf_cont : ContinuousOn (fun r => max (r - x) 0 * j r) (Icc ε 1) :=
        ((continuous_id.sub continuous_const).max continuous_const).continuousOn.mul hjε
      have hd := hasDerivAt_max_sub_integral hε1 hf_cont hv.2
      have hfun : (fun y => H x y) = (fun y => ∫ r in ε..1, max (r - y) 0 * (max (r - x) 0 * j r)) :=
        funext fun y => intervalIntegral.integral_congr fun r _ => by ring
      have hval : -(∫ r in max v ε..1, max (r - x) 0 * j r) = d2H x v := by
        simp only [d2H, neg_inj]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le (max_le hv.2 hε1)] at hr
        have hxr : x ≤ r := hv.1.trans ((le_max_left v ε).trans hr.1)
        rw [max_eq_left (sub_nonneg.mpr hxr)]
      rw [hfun, ← hval]
      exact hd)
    (hderiv_d1 := fun u _ v hv => by
      have hd := (hasDerivAt_max_sub_integral hε1 hjε hv.2).neg
      have hval : -(-(∫ r in max v ε..1, j r)) = K u v := by
        simp only [neg_neg, K, max_eq_right hv.1]
      rw [← hval]
      exact hd)
    (hderiv_d2 := fun u hu v hv => by
      have hlin : ∀ x, d2H x u = x * (∫ r in max u ε..1, j r) - ∫ r in max u ε..1, r * j r := by
        intro x
        have hm1 : max u ε ≤ 1 := max_le hu.2 hε1
        have hεm : ε ≤ max u ε := le_max_right u ε
        have hi1 : IntervalIntegrable (fun r => r * j r) MeasureTheory.volume (max u ε) 1 := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hm1]
          exact continuousOn_id.mul (hjε.mono fun r hr => ⟨hεm.trans hr.1, hr.2⟩)
        have hi2 : IntervalIntegrable (fun r => x * j r) MeasureTheory.volume (max u ε) 1 := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hm1]
          exact continuousOn_const.mul (hjε.mono fun r hr => ⟨hεm.trans hr.1, hr.2⟩)
        simp only [d2H]
        have hsub : (∫ r in max u ε..1, (r - x) * j r) =
            (∫ r in max u ε..1, r * j r) - x * (∫ r in max u ε..1, j r) := by
          have : (fun r => (r - x) * j r) = (fun r => r * j r - x * j r) := funext fun r => by ring
          rw [this, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
        linarith
      have hfun : (fun x => d2H x u) =
          (fun x => x * (∫ r in max u ε..1, j r) - ∫ r in max u ε..1, r * j r) := funext hlin
      rw [hfun]
      have hd := ((hasDerivAt_id v).mul_const (∫ r in max u ε..1, j r)).sub_const
        (∫ r in max u ε..1, r * j r)
      have hval : 1 * (∫ r in max u ε..1, j r) = K v u := by
        rw [one_mul]; simp only [K, max_eq_right hv.2]
      rw [← hval]
      exact hd)
    (hT_symm := hK_symm)
    (hT_cont := hK_cont)
    (hj_cont := by
      have hj0 : ∀ u ∈ Icc ε' 1, d1H u u - d2H u u = 0 := fun u hu => by
        simp only [d1H, d2H, integral_max_sub_eq hε1 hjε hu.2, sub_self]
      exact continuousOn_const.congr hj0)
    hs ht
  have hLHS : (if s ≤ t then H s t else H t s) = H s t := by
    by_cases hst : s ≤ t
    · simp [hst]
    · simp [hst, hH_symm]
  have hjump : ∫ u in max s t..1, (d1H u u - d2H u u) = 0 :=
    intervalIntegral_eq_zero_of_forall_eq_zero fun u hu => by
      rw [Set.uIcc_of_le (max_le hs.2 ht.2)] at hu
      simp only [d1H, d2H, integral_max_sub_eq hε1 hjε hu.2, sub_self]
  rw [hLHS, hjump, add_zero] at hright
  exact hright

end
end RefinedBMV

