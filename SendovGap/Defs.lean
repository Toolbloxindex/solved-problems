module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sendov Critical-Gap Definitions, Well-Posedness, and Polynomial Rouche Theorem

This module defines the Sendov polynomial class `S_n(a)`, the 3-critical-point subclass,
the nearest critical distance `d(p, a)`, the extremal radius `r_n(a)`, and Miller's Sendov
critical-gap constant `c_n` (and `c_n^(3-crit)`), verbatim matching Section 1 of the manuscript.

It also establishes:
1. Exact equivalence between the root-predicate definition of `IsSendovPoly` and the monic
   factored form `(z - a) * ∏_{k=1}^{n-1} (z - z_k)` with `‖z_k‖ ≤ 1`.
2. Well-posedness and non-vacuity of `sendovRadius`, `sendovGapConst`, `sendovRadius3Crit`,
   and `sendovGapConst3Crit` for every `n ≥ 2` (including the universal quadratic bound
   `-32 * n^2 ≤ (1 - d(p, a)) / (a * (1 - a))`, boundary Sendov bounds `d(p, 0) ≤ 1` and
   `d(p, 1) ≤ 1`, and exact equivalence with the supremum characterization of `c_n`).
3. The polynomial Rouche unit-disk confinement theorem (`rouche_unitDisc_of_degree_le`),
   proved directly from the Maximum Modulus Principle (`Complex.exists_mem_frontier_isMaxOn_norm`)
   on reciprocal polynomials.
-/

@[expose] public section

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open scoped Polynomial BigOperators
open Polynomial Complex Metric Set Filter

namespace SendovGap

/-! ## Section 1: Core Sendov Definitions -/

/-- The Sendov class `S_n(a)` of monic degree-`n` complex polynomials with a zero at `a`
and all zeros in the closed unit disk `{z : ℂ | ‖z‖ ≤ 1}`. -/
def IsSendovPoly (n : ℕ) (a : ℝ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ p.eval (a : ℂ) = 0 ∧ ∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ 1

/-- Strict interior Sendov property: monic of degree `n`, `p(a) = 0`, and every root lies
strictly inside the open unit disk `‖z‖ < 1`. -/
def IsStrictSendovPoly (n : ℕ) (a : ℝ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ p.eval (a : ℂ) = 0 ∧ ∀ z : ℂ, p.eval z = 0 → ‖z‖ < 1

/-- A complex polynomial has at most 3 distinct critical points. -/
def HasAtMostThreeCritPts (p : ℂ[X]) : Prop :=
  (Polynomial.derivative p).roots.toFinset.card ≤ 3

/-- Distance from a zero `a ∈ ℝ` to the nearest complex critical point of `p`. -/
noncomputable def critDist (p : ℂ[X]) (a : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ w : ℂ, (Polynomial.derivative p).eval w = 0 ∧ r = ‖w - (a : ℂ)‖}

/-- Extremal Sendov radius `r_n(a) := sup_{p ∈ S_n(a)} d(p, a)`. -/
noncomputable def sendovRadius (n : ℕ) (a : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p : ℂ[X], IsSendovPoly n a p ∧ r = critDist p a}

/-- Extremal 3-critical-point Sendov radius `r_n^(3-crit)(a)`. -/
noncomputable def sendovRadius3Crit (n : ℕ) (a : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p : ℂ[X], IsSendovPoly n a p ∧ HasAtMostThreeCritPts p ∧ r = critDist p a}

/-- Miller's Sendov critical-gap constant `c_n := inf_{0 < a < 1} (1 - r_n(a)) / (a (1 - a))`. -/
noncomputable def sendovGapConst (n : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius n a) / (a * (1 - a))}

/-- 3-critical-point Sendov critical-gap constant `c_n^(3-crit)`. -/
noncomputable def sendovGapConst3Crit (n : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius3Crit n a) / (a * (1 - a))}

section
open scoped ENNReal
open MeasureTheory

/-- Squared unit-circle modulus `|e^{2iθ} - 2u e^{iθ} + 2u|^2` at `x = cos θ` along the Sendov
boundary arc `Γ = {w ∈ D̄ : |1 - w| = 1, Im w ≥ 0}` (`r = 2u`). -/
def gDual (x u : ℝ) : ℝ :=
  8 * (1 - x) * u ^ 2 - 4 * (1 - x) * (1 + 2 * x) * u + 1

/-- Nonnegative shifted logarithmic kernel `max(0, (log 9 - log g_{cos θ}(u)) / 2)` in `ℝ≥0∞`,
taking value `⊤` whenever `g_{cos θ}(u) ≤ 0`. -/
noncomputable def dualKernelPos (θ u : ℝ) : ℝ≥0∞ :=
  if gDual (Real.cos θ) u ≤ 0 then ⊤
  else ENNReal.ofReal ((Real.log 9 - Real.log (gDual (Real.cos θ) u)) / 2)

/-- Scale-normalized Rouche potential functional `Φ_μ(θ) ∈ (-∞, +∞]` for any finite nonnegative
Borel measure `μ` on `(0, 1/2]`, matching eq. (1.6) of the manuscript verbatim. -/
noncomputable def Phi_mu (μ : Measure ℝ) (θ : ℝ) : EReal :=
  ((-Real.cos θ - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal : ℝ) : EReal) +
    ((∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ∂μ : ℝ≥0∞) : EReal)

/-- Extremal potential `t(μ) := sup_{θ ∈ [0, π]} Φ_μ(θ) ∈ (-∞, +∞]`. -/
noncomputable def t_mu (μ : Measure ℝ) : EReal :=
  ⨆ (θ : ℝ) (_h : θ ∈ Icc (0 : ℝ) Real.pi), Phi_mu μ θ

/-- Extended map `t ↦ t / (t + 1)` with `⊤ ↦ 1`. -/
noncomputable def cOfT (t : EReal) : ℝ :=
  if t = ⊤ then 1
  else if t = ⊥ then 0
  else t.toReal / (t.toReal + 1)

/-- Single-arc Rouche-balayage constant `c(μ) := t(μ) / (t(μ) + 1)` for a finite Borel measure `μ`. -/
noncomputable def c_mu (μ : Measure ℝ) : ℝ :=
  cOfT (t_mu μ)

/-- Class infimum `c_bal := inf_{μ ≥ 0} c(μ)` over all finite nonnegative Borel measures `μ`. -/
noncomputable def c_bal : ℝ :=
  sInf {c : ℝ | ∃ (μ : Measure ℝ), IsFiniteMeasure μ ∧ c = c_mu μ}

end

theorem IsStrictSendovPoly.isSendovPoly {n : ℕ} {a : ℝ} {p : ℂ[X]}
    (hp : IsStrictSendovPoly n a p) : IsSendovPoly n a p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, fun z hz => (hp.2.2.2 z hz).le⟩

/-! ## Section 2: Factored Characterization and Basic Properties -/

theorem monic_derivative_natDegree {p : ℂ[X]} (hm : p.Monic) (hd : 2 ≤ p.natDegree) :
    (Polynomial.derivative p).natDegree = p.natDegree - 1 := by
  have hne : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : p.natDegree - 1 + 1 = p.natDegree := by omega
  have hlead : (Polynomial.derivative p).coeff (p.natDegree - 1) = (p.natDegree : ℂ) := by
    rw [Polynomial.coeff_derivative, hsub, hm.coeff_natDegree, one_mul]
    exact_mod_cast hsub
  apply le_antisymm (Polynomial.natDegree_derivative_le p)
  exact Polynomial.le_natDegree_of_ne_zero (hlead ▸ hne)

theorem monic_derivative_ne_zero {p : ℂ[X]} (hm : p.Monic) (hd : 2 ≤ p.natDegree) :
    Polynomial.derivative p ≠ 0 := by
  intro h
  have hdeg := monic_derivative_natDegree hm hd
  rw [h, Polynomial.natDegree_zero] at hdeg
  omega

theorem monic_derivative_leadingCoeff {p : ℂ[X]} (hm : p.Monic) (hd : 2 ≤ p.natDegree) :
    (Polynomial.derivative p).leadingCoeff = (p.natDegree : ℂ) := by
  have hsub : p.natDegree - 1 + 1 = p.natDegree := by omega
  rw [Polynomial.leadingCoeff, monic_derivative_natDegree hm hd, Polynomial.coeff_derivative,
    hsub, hm.coeff_natDegree, one_mul]
  exact_mod_cast hsub

theorem hasAtMostThreeCritPts_iff_exists_finset {p : ℂ[X]}
    (hdp : Polynomial.derivative p ≠ 0) :
    HasAtMostThreeCritPts p ↔
      ∃ s : Finset ℂ, s.card ≤ 3 ∧ ∀ w : ℂ, (Polynomial.derivative p).eval w = 0 → w ∈ s := by
  constructor
  · intro h
    refine ⟨(Polynomial.derivative p).roots.toFinset, h, fun w hw => ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdp]
    exact hw
  · rintro ⟨s, hscard, hs⟩
    have hsub : (Polynomial.derivative p).roots.toFinset ⊆ s := by
      intro w hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hdp] at hw
      exact hs w hw
    exact (Finset.card_le_card hsub).trans hscard

theorem isSendovPoly_iff_prod {n : ℕ} {a : ℝ} {p : ℂ[X]} (hn : 1 ≤ n)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsSendovPoly n a p ↔
      ∃ z : Fin (n - 1) → ℂ, (∀ k, ‖z k‖ ≤ 1) ∧
        p = (X - C (a : ℂ)) * ∏ k : Fin (n - 1), (X - C (z k)) := by
  constructor
  · rintro ⟨hmonic, hdeg, ha0, hroots⟩
    have hp0 : p ≠ 0 := hmonic.ne_zero
    have hsplit : p.Splits := IsAlgClosed.splits p
    have hcard : p.roots.card = n := by
      rw [Polynomial.Splits.natDegree_eq_card_roots hsplit] at hdeg
      exact hdeg
    have hamem : (a : ℂ) ∈ p.roots := (Polynomial.mem_roots hp0).mpr ha0
    set s : Multiset ℂ := p.roots.erase (a : ℂ)
    have hcons : (a : ℂ) ::ₘ s = p.roots := Multiset.cons_erase hamem
    have hscard : s.card = n - 1 := by
      have := congrArg Multiset.card hcons
      simp only [Multiset.card_cons, hcard] at this
      omega
    obtain ⟨l, hl⟩ := Quotient.exists_rep s
    have hs_eq : s = (l : Multiset ℂ) := hl.symm
    have hllen : l.length = n - 1 := by simpa [hs_eq] using hscard
    refine ⟨fun k => l.get (k.cast hllen.symm), fun k => ?_, ?_⟩
    · apply hroots
      have hzmem : l.get (k.cast hllen.symm) ∈ p.roots := by
        rw [← hcons, hs_eq]
        exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (List.get_mem l _))
      exact (Polynomial.mem_roots hp0).mp hzmem
    · have hprod := hsplit.eq_prod_roots_of_monic hmonic
      rw [← hcons, hs_eq, Multiset.map_cons, Multiset.prod_cons] at hprod
      rw [hprod]
      congr 1
      have hlist : (List.map (fun x => X - C x) l).prod =
          ∏ k : Fin l.length, (X - C (l.get k)) := by
        rw [← List.prod_ofFn]
        congr 1
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp
      change (List.map (fun x => X - C x) l).prod = _
      rw [hlist]
      exact (Fin.prod_congr' (fun k => X - C (l.get k)) hllen.symm).symm
  · rintro ⟨z, hz, rfl⟩
    have hmonic_prod : (∏ k : Fin (n - 1), (X - C (z k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (z k))
    have hmonic : ((X - C (a : ℂ)) * ∏ k : Fin (n - 1), (X - C (z k))).Monic :=
      (Polynomial.monic_X_sub_C _).mul hmonic_prod
    have hdeg_prod : (∏ k : Fin (n - 1), (X - C (z k))).natDegree = n - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (z k))]
      simp
    have hdeg : ((X - C (a : ℂ)) * ∏ k : Fin (n - 1), (X - C (z k))).natDegree = n := by
      rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmonic_prod.ne_zero,
        Polynomial.natDegree_X_sub_C, hdeg_prod]
      omega
    refine ⟨hmonic, hdeg, by simp, fun w hw => ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hw
    rcases hw with hwa | ⟨k, _, hwk⟩
    · have : w = (a : ℂ) := sub_eq_zero.mp hwa
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
      exact ha.2
    · have : w = z k := sub_eq_zero.mp hwk
      rw [this]
      exact hz k

/-! ## Section 3: Helper Multiset Lemmas & Properties of `critDist` -/

private theorem complex_re_multiset_sum (s : Multiset ℂ) :
    s.sum.re = (s.map Complex.re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih => simp [ih]

private theorem complex_norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih => simp [ih]

private theorem multiset_prod_le_one {s : Multiset ℝ}
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) : s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have hx := hs x (Multiset.mem_cons_self x t)
    have ht : ∀ y ∈ t, 0 ≤ y ∧ y ≤ 1 := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    have ht_nonneg : 0 ≤ t.prod := Multiset.prod_nonneg (fun y hy => (ht y hy).1)
    rw [Multiset.prod_cons]
    nlinarith [ih ht]

private theorem multiset_prod_map_le_prod_map {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have hfx := hf x (Multiset.mem_cons_self x t)
    have hfgx := hfg x (Multiset.mem_cons_self x t)
    have hft : ∀ y ∈ t, 0 ≤ f y := fun y hy => hf y (Multiset.mem_cons_of_mem hy)
    have hfgt : ∀ y ∈ t, f y ≤ g y := fun y hy => hfg y (Multiset.mem_cons_of_mem hy)
    have hprod_nonneg : 0 ≤ (t.map f).prod :=
      Multiset.prod_nonneg (by intro r hr; rw [Multiset.mem_map] at hr; rcases hr with ⟨y, hy, rfl⟩; exact hft y hy)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul hfgx (ih hft hfgt) hprod_nonneg (hfx.trans hfgx)

theorem critDist_set_nonempty {p : ℂ[X]} (hm : p.Monic) (hd : 2 ≤ p.natDegree) (a : ℝ) :
    {r : ℝ | ∃ w : ℂ, (Polynomial.derivative p).eval w = 0 ∧ r = ‖w - (a : ℂ)‖}.Nonempty := by
  have hdp0 : Polynomial.derivative p ≠ 0 := monic_derivative_ne_zero hm hd
  have hdeg : 0 < (Polynomial.derivative p).degree := by
    rw [Polynomial.degree_eq_natDegree hdp0, monic_derivative_natDegree hm hd]
    exact_mod_cast (show 0 < p.natDegree - 1 by omega)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (Polynomial.derivative p) (ne_of_gt hdeg)
  exact ⟨‖w - (a : ℂ)‖, w, hw, rfl⟩

theorem critDist_set_bddBelow (p : ℂ[X]) (a : ℝ) :
    BddBelow {r : ℝ | ∃ w : ℂ, (Polynomial.derivative p).eval w = 0 ∧ r = ‖w - (a : ℂ)‖} :=
  ⟨0, by rintro r ⟨w, _, rfl⟩; exact norm_nonneg _⟩

theorem critDist_nonneg (p : ℂ[X]) (a : ℝ) : 0 ≤ critDist p a := by
  apply Real.sInf_nonneg
  rintro r ⟨w, _, rfl⟩
  exact norm_nonneg _

theorem critDist_le_of_isRoot {p : ℂ[X]} {a : ℝ} {w : ℂ}
    (hw : (Polynomial.derivative p).eval w = 0) :
    critDist p a ≤ ‖w - (a : ℂ)‖ :=
  csInf_le (critDist_set_bddBelow p a) ⟨w, hw, rfl⟩

theorem le_critDist_of_forall {p : ℂ[X]} {a R : ℝ} (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (hR : ∀ w : ℂ, (Polynomial.derivative p).eval w = 0 → R ≤ ‖w - (a : ℂ)‖) :
    R ≤ critDist p a := by
  apply le_csInf (critDist_set_nonempty hm hd a)
  rintro r ⟨w, hw, rfl⟩
  exact hR w hw

theorem critDist_eq_of_min {p : ℂ[X]} {a : ℝ} {w₀ : ℂ} (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (hw₀ : (Polynomial.derivative p).eval w₀ = 0)
    (hmin : ∀ w : ℂ, (Polynomial.derivative p).eval w = 0 → ‖w₀ - (a : ℂ)‖ ≤ ‖w - (a : ℂ)‖) :
    critDist p a = ‖w₀ - (a : ℂ)‖ :=
  le_antisymm (critDist_le_of_isRoot hw₀) (le_critDist_of_forall hm hd hmin)

theorem critDist_pos_of_eval_ne_zero {p : ℂ[X]} {a : ℝ} (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (hne : (Polynomial.derivative p).eval (a : ℂ) ≠ 0) :
    0 < critDist p a := by
  have hdp0 : Polynomial.derivative p ≠ 0 := monic_derivative_ne_zero hm hd
  have hne_fin : (Polynomial.derivative p).roots.toFinset.Nonempty := by
    obtain ⟨_, w, hw, _⟩ := critDist_set_nonempty hm hd a
    exact ⟨w, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdp0).mpr hw)⟩
  obtain ⟨w₀, hw₀mem, hw₀min⟩ :=
    Finset.exists_min_image _ (fun w : ℂ => ‖w - (a : ℂ)‖) hne_fin
  have hw₀ : (Polynomial.derivative p).eval w₀ = 0 :=
    (Polynomial.mem_roots hdp0).mp (Multiset.mem_toFinset.mp hw₀mem)
  have hpos : 0 < ‖w₀ - (a : ℂ)‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    exact hne (heq ▸ hw₀)
  refine lt_of_lt_of_le hpos (le_critDist_of_forall hm hd fun w hw => ?_)
  exact hw₀min w (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdp0).mpr hw))

/-- By Gauss-Lucas, every critical point of `p ∈ S_n(a)` lies in the closed unit disk. -/
theorem norm_le_one_of_critPt {n : ℕ} {a : ℝ} {p : ℂ[X]} (hn : 2 ≤ n)
    (hp : IsSendovPoly n a p) {w : ℂ} (hw : (Polynomial.derivative p).eval w = 0) :
    ‖w‖ ≤ 1 := by
  have hp0 : p ≠ 0 := hp.1.ne_zero
  have hdeg : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp0, hp.2.1]
    exact_mod_cast (show 0 < n by omega)
  have hdp0 : Polynomial.derivative p ≠ 0 := monic_derivative_ne_zero hp.1 (hp.2.1 ▸ hn)
  have hmem : w ∈ (Polynomial.derivative p).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨hdp0, by simpa using hw⟩
  have hconv : w ∈ convexHull ℝ (p.rootSet ℂ) :=
    Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg hmem
  have hsub : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Polynomial.mem_rootSet] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hp.2.2.2 z (by simpa using hz.2)
  have hwball : w ∈ Metric.closedBall (0 : ℂ) 1 :=
    convexHull_min hsub (convex_closedBall (0 : ℂ) 1) hconv
  simpa [Metric.mem_closedBall, dist_zero_right] using hwball

theorem critDist_le_one_add_abs {n : ℕ} {a : ℝ} {p : ℂ[X]} (hn : 2 ≤ n)
    (hp : IsSendovPoly n a p) :
    critDist p a ≤ 1 + |a| := by
  obtain ⟨_, w, hw, _⟩ := critDist_set_nonempty hp.1 (hp.2.1 ▸ hn) a
  have hwn : ‖w‖ ≤ 1 := norm_le_one_of_critPt hn hp hw
  calc critDist p a ≤ ‖w - (a : ℂ)‖ := critDist_le_of_isRoot hw
    _ ≤ ‖w‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + |a| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith

/-- Elementary telescoping product perturbation bound: if `‖u‖ ≤ ε` for every `u ∈ s`, then
`‖∏ (1 + u) - 1‖ ≤ (1 + ε)^s.card - 1`. -/
private theorem norm_prod_one_add_sub_one_le (s : Multiset ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ u ∈ s, ‖u‖ ≤ ε) :
    ‖(s.map (fun u => (1 : ℂ) + u)).prod - 1‖ ≤ (1 + ε) ^ s.card - 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons u t ih =>
    have hu : ‖u‖ ≤ ε := hs u (Multiset.mem_cons_self u t)
    have ht : ∀ v ∈ t, ‖v‖ ≤ ε := fun v hv => hs v (Multiset.mem_cons_of_mem hv)
    have ih' := ih ht
    set P : ℂ := (t.map (fun v => (1 : ℂ) + v)).prod
    have hEq : ((u ::ₘ t).map (fun v => (1 : ℂ) + v)).prod - 1 = (1 + u) * (P - 1) + u := by
      simp only [Multiset.map_cons, Multiset.prod_cons, P]
      ring
    rw [hEq, Multiset.card_cons, pow_succ']
    have h1u : ‖(1 : ℂ) + u‖ ≤ 1 + ε := by
      calc ‖(1 : ℂ) + u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_add_le _ _
        _ = 1 + ‖u‖ := by simp
        _ ≤ 1 + ε := by linarith
    have hP0 : 0 ≤ ‖P - 1‖ := norm_nonneg _
    have h1ε : 0 ≤ 1 + ε := by linarith
    calc ‖(1 + u) * (P - 1) + u‖
        ≤ ‖(1 + u) * (P - 1)‖ + ‖u‖ := norm_add_le _ _
      _ = ‖(1 : ℂ) + u‖ * ‖P - 1‖ + ‖u‖ := by rw [norm_mul]
      _ ≤ (1 + ε) * ((1 + ε) ^ t.card - 1) + ε := by
        have hmul : ‖(1 : ℂ) + u‖ * ‖P - 1‖ ≤ (1 + ε) * ((1 + ε) ^ t.card - 1) :=
          mul_le_mul h1u ih' hP0 h1ε
        linarith
      _ = (1 + ε) * (1 + ε) ^ t.card - 1 := by ring

/-- Exact real-part identity for `1 / (a - z)` when `a ∈ ℝ`, `a ≠ 0`, `z ≠ a`. -/
private theorem re_one_div_sub_eq {a : ℝ} (ha : a ≠ 0) {z : ℂ} (hz : (a : ℂ) - z ≠ 0) :
    (1 / ((a : ℂ) - z)).re = (1 + (a ^ 2 - ‖z‖ ^ 2) / ‖(a : ℂ) - z‖ ^ 2) / (2 * a) := by
  have hnorm_pos : 0 < ‖(a : ℂ) - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hns : Complex.normSq ((a : ℂ) - z) = ‖(a : ℂ) - z‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
  have hns_expand : ‖(a : ℂ) - z‖ ^ 2 = (a - z.re) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hz_expand : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [one_div, Complex.inv_re, hns]
  simp only [Complex.sub_re, Complex.ofReal_re]
  have hne : ‖(a : ℂ) - z‖ ^ 2 ≠ 0 := hnorm_pos.ne'
  field_simp [ha, hne]
  nlinarith [hns_expand, hz_expand]

/-- Factorization `p = (X - C a) * g` for `p ∈ S_n(a)` with `g` monic of degree `n - 1`. -/
private theorem factor_sendov_poly {n : ℕ} {a : ℝ} {p : ℂ[X]} (hn : 2 ≤ n)
    (hp : IsSendovPoly n a p) :
    ∃ g : ℂ[X], g.Monic ∧ g.natDegree = n - 1 ∧ p = (X - C (a : ℂ)) * g ∧
      ∀ z ∈ g.roots, ‖z‖ ≤ 1 := by
  have hp0 : p ≠ 0 := hp.1.ne_zero
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hp.2.1]
  have hamem : (a : ℂ) ∈ p.roots := (Polynomial.mem_roots hp0).mpr hp.2.2.1
  set s : Multiset ℂ := p.roots.erase (a : ℂ)
  have hcons : (a : ℂ) ::ₘ s = p.roots := Multiset.cons_erase hamem
  have hscard : s.card = n - 1 := by
    have := congrArg Multiset.card hcons
    simp only [Multiset.card_cons, hcard] at this
    omega
  set g : ℂ[X] := (s.map (fun z => X - C z)).prod
  have hg_monic : g.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)
  have hg_roots : g.roots = s := by
    simp only [g]
    exact Polynomial.roots_multiset_prod_X_sub_C s
  have hg_deg : g.natDegree = n - 1 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits g), hg_roots, hscard]
  have hp_eq : p = (X - C (a : ℂ)) * g := by
    have hprod := hsplit.eq_prod_roots_of_monic hp.1
    rw [← hcons, Multiset.map_cons, Multiset.prod_cons] at hprod
    exact hprod
  refine ⟨g, hg_monic, hg_deg, hp_eq, fun z hz => ?_⟩
  rw [hg_roots] at hz
  apply hp.2.2.2
  have hzmem : z ∈ p.roots := hcons ▸ Multiset.mem_cons_of_mem hz
  exact (Polynomial.mem_roots hp0).mp hzmem

/-- Exact logarithmic-derivative identity at a simple root `a`:
`∑_{w ∈ roots(p')} 1/(a - w) = 2 * ∑_{z ∈ roots(g)} 1/(a - z)`. -/
private theorem sum_inv_crit_eq_two_mul_sum_inv_root {p g : ℂ[X]} {a : ℝ}
    (hp : p = (X - C (a : ℂ)) * g)
    (hdp_ne : (Polynomial.derivative p).eval (a : ℂ) ≠ 0) :
    ((Polynomial.derivative p).roots.map (fun w => 1 / ((a : ℂ) - w))).sum =
      2 * (g.roots.map (fun z => 1 / ((a : ℂ) - z))).sum := by
  have hdp : Polynomial.derivative p = g + (X - C (a : ℂ)) * Polynomial.derivative g := by
    rw [hp, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hddp : Polynomial.derivative (Polynomial.derivative p) =
      2 * Polynomial.derivative g + (X - C (a : ℂ)) * Polynomial.derivative (Polynomial.derivative g) := by
    rw [hdp, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    ring
  have hga_eq : (Polynomial.derivative p).eval (a : ℂ) = g.eval (a : ℂ) := by
    rw [hdp]
    simp
  have hga_ne : g.eval (a : ℂ) ≠ 0 := hga_eq ▸ hdp_ne
  have hddpa_eq : (Polynomial.derivative (Polynomial.derivative p)).eval (a : ℂ) =
      2 * (Polynomial.derivative g).eval (a : ℂ) := by
    rw [hddp]
    simp
  have h1 := (IsAlgClosed.splits (Polynomial.derivative p)).eval_derivative_div_eval_of_ne_zero hdp_ne
  have h2 := (IsAlgClosed.splits g).eval_derivative_div_eval_of_ne_zero hga_ne
  rw [← h1, ← h2, hddpa_eq, hga_eq]
  ring

/-- Boundary Sendov theorem at `a = 0` (Bojanov-Rahman-Szynal): `d(p, 0) ≤ 1` for all `p ∈ S_n(0)`. -/
theorem critDist_le_one_at_zero {n : ℕ} {p : ℂ[X]} (hn : 2 ≤ n) (hp : IsSendovPoly n 0 p) :
    critDist p 0 ≤ 1 := by
  obtain ⟨g, hg_monic, hg_deg, hp_eq, hg_roots⟩ := factor_sendov_poly hn hp
  have hdp : Polynomial.derivative p = g + X * Polynomial.derivative g := by
    rw [hp_eq, Complex.ofReal_zero, map_zero, sub_zero, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul]
  have hdp0_val : (Polynomial.derivative p).eval 0 = g.eval 0 := by
    rw [hdp]; simp
  have hdp_ne : Polynomial.derivative p ≠ 0 := monic_derivative_ne_zero hp.1 (hp.2.1 ▸ hn)
  have hsplit_dp := IsAlgClosed.splits (Polynomial.derivative p)
  have hdp_lead : (Polynomial.derivative p).leadingCoeff = (n : ℂ) := by
    rw [monic_derivative_leadingCoeff hp.1 (hp.2.1 ▸ hn), hp.2.1]
  have hdp_prod := hsplit_dp.eq_prod_roots
  have hg_prod := (IsAlgClosed.splits g).eq_prod_roots_of_monic hg_monic
  have heval_dp : (Polynomial.derivative p).eval 0 =
      (n : ℂ) * ((Polynomial.derivative p).roots.map (fun w => -w)).prod := by
    have := congrArg (Polynomial.eval (0 : ℂ)) hdp_prod
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hdp_lead, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      zero_sub] at this
    exact this
  have heval_g : g.eval 0 = (g.roots.map (fun z => -z)).prod := by
    have := congrArg (Polynomial.eval (0 : ℂ)) hg_prod
    simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at this
    exact this
  have hnorm_eq : (n : ℝ) * ((Polynomial.derivative p).roots.map (fun w => ‖w‖)).prod =
      (g.roots.map (fun z => ‖z‖)).prod := by
    have h1 := congrArg norm (heval_dp.symm.trans (hdp0_val.trans heval_g))
    rw [norm_mul, Complex.norm_natCast, complex_norm_multiset_prod, complex_norm_multiset_prod] at h1
    simpa [Multiset.map_map, Function.comp_def] using h1
  have hg_norm_le : (g.roots.map (fun z => ‖z‖)).prod ≤ 1 := by
    apply multiset_prod_le_one
    intro r hr
    rw [Multiset.mem_map] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    exact ⟨norm_nonneg z, hg_roots z hz⟩
  have hdp_card : (Polynomial.derivative p).roots.card = n - 1 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit_dp,
      monic_derivative_natDegree hp.1 (hp.2.1 ▸ hn), hp.2.1]
  have hpow_le : critDist p 0 ^ (n - 1) ≤ ((Polynomial.derivative p).roots.map (fun w => ‖w‖)).prod := by
    have hconst : critDist p 0 ^ (n - 1) =
        ((Polynomial.derivative p).roots.map (fun _ => critDist p 0)).prod := by
      simp [hdp_card]
    rw [hconst]
    apply multiset_prod_map_le_prod_map
    · intro w _; exact critDist_nonneg p 0
    · intro w hw
      have hroot : (Polynomial.derivative p).eval w = 0 := (Polynomial.mem_roots hdp_ne).mp hw
      have hle := critDist_le_of_isRoot (a := 0) hroot
      simpa using hle
  have hprod_le : ((Polynomial.derivative p).roots.map (fun w => ‖w‖)).prod ≤ 1 := by
    have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnonneg : 0 ≤ ((Polynomial.derivative p).roots.map (fun w => ‖w‖)).prod :=
      Multiset.prod_nonneg (by intro r hr; rw [Multiset.mem_map] at hr; rcases hr with ⟨w, _, rfl⟩; exact norm_nonneg w)
    nlinarith
  have hpow1 : critDist p 0 ^ (n - 1) ≤ 1 := hpow_le.trans hprod_le
  by_contra hgt
  push Not at hgt
  have : 1 < critDist p 0 ^ (n - 1) := one_lt_pow₀ hgt (by omega)
  linarith

/-- Boundary Sendov theorem at `a = 1` (Rubinstein 1968): `d(p, 1) ≤ 1` for all `p ∈ S_n(1)`. -/
theorem critDist_le_one_at_one {n : ℕ} {p : ℂ[X]} (hn : 2 ≤ n) (hp : IsSendovPoly n 1 p) :
    critDist p 1 ≤ 1 := by
  by_cases hdp1 : (Polynomial.derivative p).eval (1 : ℂ) = 0
  · have hle : critDist p 1 ≤ ‖(1 : ℂ) - (1 : ℂ)‖ := critDist_le_of_isRoot (a := 1) hdp1
    simp only [sub_self, norm_zero] at hle
    linarith
  · obtain ⟨g, hg_monic, hg_deg, hp_eq, hg_roots⟩ := factor_sendov_poly hn hp
    have hdp_ne : Polynomial.derivative p ≠ 0 := monic_derivative_ne_zero hp.1 (hp.2.1 ▸ hn)
    have hga_ne : g.eval (1 : ℂ) ≠ 0 := by
      have hdp : Polynomial.derivative p = g + (X - C (1 : ℂ)) * Polynomial.derivative g := by
        rw [hp_eq, Complex.ofReal_one, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
      have : (Polynomial.derivative p).eval 1 = g.eval 1 := by rw [hdp]; simp
      exact this ▸ hdp1
    have hid := sum_inv_crit_eq_two_mul_sum_inv_root (a := 1) hp_eq (by simpa using hdp1)
    have hid_re := congrArg Complex.re hid
    rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      complex_re_multiset_sum, complex_re_multiset_sum] at hid_re
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_one] at hid_re
    have hcd_pos : 0 < critDist p 1 := critDist_pos_of_eval_ne_zero hp.1 (hp.2.1 ▸ hn) (by simpa using hdp1)
    have hdp_card : (Polynomial.derivative p).roots.card = n - 1 := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
        monic_derivative_natDegree hp.1 (hp.2.1 ▸ hn), hp.2.1]
    have hg_card : g.roots.card = n - 1 := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits g), hg_deg]
    have hlhs : ((Polynomial.derivative p).roots.map (fun w => (1 / ((1 : ℂ) - w)).re)).sum ≤
        ((n - 1 : ℕ) : ℝ) / critDist p 1 := by
      have hconst : ((n - 1 : ℕ) : ℝ) / critDist p 1 =
          ((Polynomial.derivative p).roots.map (fun _ => 1 / critDist p 1)).sum := by
        simp [hdp_card, div_eq_mul_inv]
      rw [hconst]
      apply Multiset.sum_map_le_sum_map
      intro w hw
      have hroot : (Polynomial.derivative p).eval w = 0 := (Polynomial.mem_roots hdp_ne).mp hw
      have hcd_le : critDist p 1 ≤ ‖(1 : ℂ) - w‖ := by
        rw [norm_sub_rev]
        simpa using critDist_le_of_isRoot (a := 1) hroot
      calc (1 / ((1 : ℂ) - w)).re ≤ ‖1 / ((1 : ℂ) - w)‖ := Complex.re_le_norm _
        _ = 1 / ‖(1 : ℂ) - w‖ := by simp
        _ ≤ 1 / critDist p 1 := one_div_le_one_div_of_le hcd_pos hcd_le
    have hrhs : ((n - 1 : ℕ) : ℝ) ≤ 2 * (g.roots.map (fun z => (1 / ((1 : ℂ) - z)).re)).sum := by
      have hconst : ((n - 1 : ℕ) : ℝ) = 2 * (g.roots.map (fun _ => (1 / 2 : ℝ))).sum := by
        simp [hg_card]
        ring
      rw [hconst]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Multiset.sum_map_le_sum_map
      intro z hz
      have hz_ne : (1 : ℂ) - z ≠ 0 := by
        intro h0
        have heq : z = 1 := (sub_eq_zero.mp h0).symm
        have hzroot : g.eval z = 0 := (Polynomial.mem_roots hg_monic.ne_zero).mp hz
        exact hga_ne (heq ▸ hzroot)
      have hre := re_one_div_sub_eq (a := 1) one_ne_zero (by simpa using hz_ne)
      simp only [Complex.ofReal_one, one_pow, mul_one] at hre
      rw [hre]
      have hzn : ‖z‖ ^ 2 ≤ 1 := by
        have := hg_roots z hz
        nlinarith [norm_nonneg z]
      have hnonneg : 0 ≤ (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - z‖ ^ 2 :=
        div_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hdiv : ((n - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / critDist p 1 := by linarith
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    rw [le_div_iff₀ hcd_pos] at hdiv
    nlinarith

/-- If `p ∈ S_n(a)` has another zero within distance `1 / (2n)` of `a`, then `d(p, a) < 1`. -/
private theorem critDist_lt_one_of_close_root {n : ℕ} {a : ℝ} {p : ℂ[X]} (hn : 2 ≤ n)
    (hp : IsSendovPoly n a p) {z : ℂ} (hz_eval : p.eval z = 0) (hz_ne : z ≠ (a : ℂ))
    (hclose : ‖z - (a : ℂ)‖ ≤ 1 / (2 * (n : ℝ))) :
    critDist p a < 1 := by
  by_cases hdp_a : (Polynomial.derivative p).eval (a : ℂ) = 0
  · have hle : critDist p a ≤ ‖(a : ℂ) - (a : ℂ)‖ := critDist_le_of_isRoot hdp_a
    simp only [sub_self, norm_zero] at hle
    linarith
  · by_contra hge
    push Not at hge
    have hdp_ne : Polynomial.derivative p ≠ 0 := monic_derivative_ne_zero hp.1 (hp.2.1 ▸ hn)
    have hdp_card : (Polynomial.derivative p).roots.card = n - 1 := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
        monic_derivative_natDegree hp.1 (hp.2.1 ▸ hn), hp.2.1]
    -- Fundamental Theorem of Calculus along the segment γ(t) = a + t(z - a)
    let γ : ℝ → ℂ := fun t => (a : ℂ) + (t : ℂ) * (z - (a : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => p.eval (γ s))
          ((Polynomial.derivative p).eval (γ t) * (z - (a : ℂ))) t := by
      intro t _
      have hγ : HasDerivAt γ (z - (a : ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        have h2 := h1.mul_const (z - (a : ℂ))
        simpa [γ] using h2.const_add (a : ℂ)
      exact (p.hasDerivAt (γ t)).comp t hγ
    have hcont : Continuous (fun s : ℝ => (Polynomial.derivative p).eval (γ s) * (z - (a : ℂ))) := by
      fun_prop
    have hint0 : ∫ t in (0 : ℝ)..1, (Polynomial.derivative p).eval (γ t) * (z - (a : ℂ)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      simp [γ, hz_eval, hp.2.2.1]
    have hza_ne : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hz_ne
    have hint_ratio : ∫ t in (0 : ℝ)..1,
        (Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ) = 0 := by
      have h1 : (∫ t in (0 : ℝ)..1, (Polynomial.derivative p).eval (γ t)) * (z - (a : ℂ)) = 0 := by
        rw [← intervalIntegral.integral_mul_const]
        exact hint0
      have h2 : ∫ t in (0 : ℝ)..1, (Polynomial.derivative p).eval (γ t) = 0 :=
        (mul_eq_zero.mp h1).resolve_right hza_ne
      rw [intervalIntegral.integral_div, h2, zero_div]
    -- Show Re(p'(γ(t)) / p'(a)) > 0 for every t ∈ [0, 1]
    have hpos_re : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < ((Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ)).re := by
      intro t ht
      have hsplit_dp := IsAlgClosed.splits (Polynomial.derivative p)
      have hprod_dp := hsplit_dp.eq_prod_roots
      have heval_ratio :
          (Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ) =
            ((Polynomial.derivative p).roots.map
              (fun w => (1 : ℂ) + (t : ℂ) * (z - (a : ℂ)) / ((a : ℂ) - w))).prod := by
        have hlc_ne : (Polynomial.derivative p).leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hdp_ne
        have hnum : (Polynomial.derivative p).eval (γ t) =
            (Polynomial.derivative p).leadingCoeff *
              ((Polynomial.derivative p).roots.map (fun w => γ t - w)).prod := by
          have := congrArg (Polynomial.eval (γ t)) hprod_dp
          simpa [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def] using this
        have hden : (Polynomial.derivative p).eval (a : ℂ) =
            (Polynomial.derivative p).leadingCoeff *
              ((Polynomial.derivative p).roots.map (fun w => (a : ℂ) - w)).prod := by
          have := congrArg (Polynomial.eval (a : ℂ)) hprod_dp
          simpa [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def] using this
        rw [hnum, hden, mul_div_mul_left _ _ hlc_ne]
        have hden_prod_ne : ((Polynomial.derivative p).roots.map (fun w => (a : ℂ) - w)).prod ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hden
          exact hdp_a hden
        rw [div_eq_iff hden_prod_ne]
        rw [← Multiset.prod_map_mul]
        congr 1
        refine Multiset.map_congr rfl fun w hw => ?_
        have haw_ne : (a : ℂ) - w ≠ 0 := by
          intro h0
          have heq : w = (a : ℂ) := (sub_eq_zero.mp h0).symm
          exact hdp_a (heq ▸ (Polynomial.mem_roots hdp_ne).mp hw)
        simp only [γ]
        field_simp [haw_ne]
        ring
      have hε_nonneg : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
      have hsub_lt : ‖(Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ) - 1‖ < 1 := by
        rw [heval_ratio]
        have hmap_eq : ((Polynomial.derivative p).roots.map
            (fun w => (1 : ℂ) + (t : ℂ) * (z - (a : ℂ)) / ((a : ℂ) - w))) =
            (((Polynomial.derivative p).roots.map
              (fun w => (t : ℂ) * (z - (a : ℂ)) / ((a : ℂ) - w))).map (fun u => (1 : ℂ) + u)) := by
          rw [Multiset.map_map]
          rfl
        rw [hmap_eq]
        have hbound := norm_prod_one_add_sub_one_le
          ((Polynomial.derivative p).roots.map (fun w => (t : ℂ) * (z - (a : ℂ)) / ((a : ℂ) - w)))
          hε_nonneg (by
            intro u hu
            rw [Multiset.mem_map] at hu
            obtain ⟨w, hw, rfl⟩ := hu
            have hroot : (Polynomial.derivative p).eval w = 0 := (Polynomial.mem_roots hdp_ne).mp hw
            have haw_ge : 1 ≤ ‖(a : ℂ) - w‖ := by
              rw [norm_sub_rev]
              exact hge.trans (critDist_le_of_isRoot hroot)
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
            have h1 : t * ‖z - (a : ℂ)‖ ≤ 1 * (1 / (2 * (n : ℝ))) :=
              mul_le_mul ht.2 hclose (norm_nonneg _) zero_le_one
            rw [one_mul] at h1
            exact (div_le_iff₀ (by linarith)).mpr (by nlinarith))
        simp only [Multiset.card_map, hdp_card] at hbound
        have hexp_le : (1 + 1 / (2 * (n : ℝ))) ^ (n - 1) ≤ Real.exp (1 / 2) := by
          have h1 : 1 + 1 / (2 * (n : ℝ)) ≤ Real.exp (1 / (2 * (n : ℝ))) := by
            linarith [Real.add_one_le_exp (1 / (2 * (n : ℝ)))]
          calc (1 + 1 / (2 * (n : ℝ))) ^ (n - 1)
              ≤ (Real.exp (1 / (2 * (n : ℝ)))) ^ (n - 1) :=
                pow_le_pow_left₀ (by positivity) h1 _
            _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / (2 * (n : ℝ)))) := by
                rw [← Real.exp_natCast_mul]
            _ ≤ Real.exp (1 / 2) := by
                apply Real.exp_le_exp.mpr
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
                have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast Nat.sub_le n 1
                rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
        have hexp_lt2 : Real.exp (1 / 2) < 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
            rw [← Real.exp_natCast_mul]
            have h21 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
            rw [h21]
            exact lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2)]
        linarith
      have hre_sub : 1 - ((Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ)).re ≤
          ‖(Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ) - 1‖ := by
        have h1 : (1 - (Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ)).re ≤
            ‖1 - (Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ)‖ :=
          Complex.re_le_norm _
        rw [norm_sub_rev] at h1
        simpa using h1
      linarith
    have hcont_ratio : Continuous (fun t : ℝ =>
        (Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ)) := by
      fun_prop
    have hint_re_zero : ∫ t in (0 : ℝ)..1,
        ((Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ)).re = 0 := by
      have hre_int := Complex.reCLM.intervalIntegral_comp_comm
        (hcont_ratio.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      have h0 : (∫ t in (0 : ℝ)..1,
          (Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ)).re = 0 := by
        rw [hint_ratio]; simp
      simpa using hre_int.trans h0
    have hint_re_pos : 0 < ∫ t in (0 : ℝ)..1,
        ((Polynomial.derivative p).eval (γ t) / (Polynomial.derivative p).eval (a : ℂ)).re := by
      apply intervalIntegral.integral_pos zero_lt_one
      · exact (Complex.continuous_re.comp hcont_ratio).continuousOn
      · intro t ht
        exact le_of_lt (hpos_re t ⟨ht.1.le, ht.2⟩)
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos_re (1 / 2) ⟨by norm_num, by norm_num⟩⟩
    linarith

/-- Universal elementary lower bound on the Sendov gap quotient for every fixed degree `n ≥ 2`:
`-32 * n^2 ≤ (1 - d(p, a)) / (a * (1 - a))` for all `a ∈ (0, 1)` and all `p ∈ S_n(a)`. -/
theorem sendov_quotient_lower_bound {n : ℕ} {a : ℝ} {p : ℂ[X]} (hn : 2 ≤ n)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hp : IsSendovPoly n a p) :
    -(32 * (n : ℝ) ^ 2) ≤ (1 - critDist p a) / (a * (1 - a)) := by
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have haden : 0 < a * (1 - a) := mul_pos ha0 ha1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h16n2_pos : (0 : ℝ) < 16 * (n : ℝ) ^ 2 := by positivity
  by_cases hfar : 1 / (16 * (n : ℝ) ^ 2) ≤ 1 - a
  · have hle := critDist_le_one_add_abs hn hp
    rw [abs_of_pos ha0] at hle
    rw [le_div_iff₀ haden]
    have h1 : 1 ≤ (1 - a) * (16 * (n : ℝ) ^ 2) := (div_le_iff₀ h16n2_pos).mp hfar
    nlinarith
  · push Not at hfar
    have hfar_mul : (1 - a) * (16 * (n : ℝ) ^ 2) < 1 := (lt_div_iff₀ h16n2_pos).mp hfar
    have ha_gt_half : (1 / 2 : ℝ) < a := by nlinarith
    by_cases hdp_a : (Polynomial.derivative p).eval (a : ℂ) = 0
    · have hcd0 : critDist p a ≤ 0 := by
        have h := critDist_le_of_isRoot (a := a) hdp_a
        simpa using h
      have hpos : 0 ≤ (1 - critDist p a) / (a * (1 - a)) :=
        div_nonneg (by linarith) haden.le
      nlinarith
    · obtain ⟨g, hg_monic, hg_deg, hp_eq, hg_roots⟩ := factor_sendov_poly hn hp
      by_cases hclose : ∃ z ∈ g.roots, ‖z - (a : ℂ)‖ ≤ 1 / (2 * (n : ℝ))
      · obtain ⟨z, hz, hzd⟩ := hclose
        have hz_eval : p.eval z = 0 := by
          rw [hp_eq, Polynomial.eval_mul, (Polynomial.mem_roots hg_monic.ne_zero).mp hz, mul_zero]
        have hz_ne : z ≠ (a : ℂ) := by
          intro heq
          have hdp : Polynomial.derivative p = g + (X - C (a : ℂ)) * Polynomial.derivative g := by
            rw [hp_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
              Polynomial.derivative_C, sub_zero, one_mul]
          have hga : (Polynomial.derivative p).eval (a : ℂ) = g.eval (a : ℂ) := by rw [hdp]; simp
          have hgz : g.eval z = 0 := (Polynomial.mem_roots hg_monic.ne_zero).mp hz
          rw [heq] at hgz
          exact hdp_a (hga.trans hgz)
        have hlt1 := critDist_lt_one_of_close_root hn hp hz_eval hz_ne hzd
        have hpos : 0 ≤ (1 - critDist p a) / (a * (1 - a)) :=
          div_nonneg (by linarith) haden.le
        nlinarith
      · push Not at hclose
        have hdp_ne : Polynomial.derivative p ≠ 0 := monic_derivative_ne_zero hp.1 (hp.2.1 ▸ hn)
        have hcd_pos : 0 < critDist p a := critDist_pos_of_eval_ne_zero hp.1 (hp.2.1 ▸ hn) hdp_a
        have hdp_card : (Polynomial.derivative p).roots.card = n - 1 := by
          rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
            monic_derivative_natDegree hp.1 (hp.2.1 ▸ hn), hp.2.1]
        have hg_card : g.roots.card = n - 1 := by
          rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits g), hg_deg]
        have hid := sum_inv_crit_eq_two_mul_sum_inv_root hp_eq hdp_a
        have hid_re := congrArg Complex.re hid
        rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
          complex_re_multiset_sum, complex_re_multiset_sum] at hid_re
        simp only [Multiset.map_map, Function.comp_def] at hid_re
        have hlhs : ((Polynomial.derivative p).roots.map (fun w => (1 / ((a : ℂ) - w)).re)).sum ≤
            ((n - 1 : ℕ) : ℝ) / critDist p a := by
          have hconst : ((n - 1 : ℕ) : ℝ) / critDist p a =
              ((Polynomial.derivative p).roots.map (fun _ => 1 / critDist p a)).sum := by
            simp [hdp_card, div_eq_mul_inv]
          rw [hconst]
          apply Multiset.sum_map_le_sum_map
          intro w hw
          have hroot : (Polynomial.derivative p).eval w = 0 := (Polynomial.mem_roots hdp_ne).mp hw
          have hcd_le : critDist p a ≤ ‖(a : ℂ) - w‖ := by
            rw [norm_sub_rev]
            exact critDist_le_of_isRoot hroot
          calc (1 / ((a : ℂ) - w)).re ≤ ‖1 / ((a : ℂ) - w)‖ := Complex.re_le_norm _
            _ = 1 / ‖(a : ℂ) - w‖ := by simp
            _ ≤ 1 / critDist p a := one_div_le_one_div_of_le hcd_pos hcd_le
        have hrhs : ((n - 1 : ℕ) : ℝ) * ((1 - 8 * (n : ℝ) ^ 2 * (1 - a)) / a) ≤
            2 * (g.roots.map (fun z => (1 / ((a : ℂ) - z)).re)).sum := by
          have hconst : ((n - 1 : ℕ) : ℝ) * ((1 - 8 * (n : ℝ) ^ 2 * (1 - a)) / a) =
              2 * (g.roots.map (fun _ => (1 - 8 * (n : ℝ) ^ 2 * (1 - a)) / (2 * a))).sum := by
            simp [hg_card]
            ring
          rw [hconst]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Multiset.sum_map_le_sum_map
          intro z hz
          have hzd : 1 / (2 * (n : ℝ)) < ‖(a : ℂ) - z‖ := by
            rw [norm_sub_rev]
            exact hclose z hz
          have haz_ne : (a : ℂ) - z ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at hzd
            have : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
            linarith
          rw [re_one_div_sub_eq ha0.ne' haz_ne]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hzn : ‖z‖ ^ 2 ≤ 1 := by
            have := hg_roots z hz
            nlinarith [norm_nonneg z]
          have hrho_sq : (1 / (2 * (n : ℝ))) ^ 2 < ‖(a : ℂ) - z‖ ^ 2 := by
            nlinarith [show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]
          have hnum_ge : -(2 * (1 - a)) ≤ a ^ 2 - ‖z‖ ^ 2 := by nlinarith
          have hdiv_ge : -(8 * (n : ℝ) ^ 2 * (1 - a)) ≤ (a ^ 2 - ‖z‖ ^ 2) / ‖(a : ℂ) - z‖ ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr haz_ne))]
            have h1 : 1 ≤ ‖(a : ℂ) - z‖ ^ 2 * (4 * (n : ℝ) ^ 2) := by
              have : 1 / (4 * (n : ℝ) ^ 2) < ‖(a : ℂ) - z‖ ^ 2 := by
                convert hrho_sq using 1; ring
              have h4 : 0 < 4 * (n : ℝ) ^ 2 := by positivity
              exact le_of_lt ((div_lt_iff₀ h4).mp this)
            nlinarith
          linarith
        have hcomb : ((n - 1 : ℕ) : ℝ) * ((1 - 8 * (n : ℝ) ^ 2 * (1 - a)) / a) ≤
            ((n - 1 : ℕ) : ℝ) / critDist p a := by linarith
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hinv : (1 - 8 * (n : ℝ) ^ 2 * (1 - a)) / a ≤ 1 / critDist p a := by
          have h1 : ((n - 1 : ℕ) : ℝ) * ((1 - 8 * (n : ℝ) ^ 2 * (1 - a)) / a) ≤
              ((n - 1 : ℕ) : ℝ) * (1 / critDist p a) := by
            simpa [div_eq_mul_inv] using hcomb
          exact le_of_mul_le_mul_left h1 hn1_pos
        have hden_pos : (1 / 2 : ℝ) < 1 - 8 * (n : ℝ) ^ 2 * (1 - a) := by nlinarith
        have hcd_le : critDist p a ≤ a / (1 - 8 * (n : ℝ) ^ 2 * (1 - a)) := by
          rw [div_le_div_iff₀ ha0 hcd_pos] at hinv
          rw [le_div_iff₀ (by linarith)]
          linarith
        rw [le_div_iff₀ haden]
        have hcd_mul : critDist p a * (1 - 8 * (n : ℝ) ^ 2 * (1 - a)) ≤ a :=
          (le_div_iff₀ (by linarith)).mp hcd_le
        have h1 : (1 - a) * (1 - 8 * (n : ℝ) ^ 2) ≤
            (1 - critDist p a) * (1 - 8 * (n : ℝ) ^ 2 * (1 - a)) := by nlinarith
        have hpos_term : 0 < 16 * (n : ℝ) ^ 2 * (1 - a) := by positivity
        have h2a : -(16 * (n : ℝ) ^ 2 * (1 - a)) * (1 - 8 * (n : ℝ) ^ 2 * (1 - a)) ≤
            -(8 * (n : ℝ) ^ 2 * (1 - a)) := by nlinarith
        have h2 : -(16 * (n : ℝ) ^ 2 * (1 - a)) * (1 - 8 * (n : ℝ) ^ 2 * (1 - a)) ≤
            (1 - critDist p a) * (1 - 8 * (n : ℝ) ^ 2 * (1 - a)) := by linarith
        have h3 : -(16 * (n : ℝ) ^ 2 * (1 - a)) ≤ 1 - critDist p a :=
          le_of_mul_le_mul_right h2 (by linarith)
        have h4 : 16 * (n : ℝ) ^ 2 * (1 - a) ≤ 32 * (n : ℝ) ^ 2 * (a * (1 - a)) := by nlinarith
        linarith

/-! ## Section 4: Non-Vacuity and Exact Characterization of `c_n` and `c_n^(3-crit)` -/

/-- Simple witness `z^n - a^n` lies in both `S_n(a)` and the 3-critical-point subclass. -/
theorem witness_pow_sub_isSendovPoly {n : ℕ} {a : ℝ} (hn : 2 ≤ n) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsSendovPoly n a (X ^ n - C ((a : ℂ) ^ n)) ∧
      HasAtMostThreeCritPts (X ^ n - C ((a : ℂ) ^ n)) := by
  have hmonic : (X ^ n - C ((a : ℂ) ^ n)).Monic := by
    have hdeg_c : (C ((a : ℂ) ^ n)).degree < (X ^ n : ℂ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < n by omega))
    exact (Polynomial.monic_X_pow n).sub_of_left hdeg_c
  have hdeg : (X ^ n - C ((a : ℂ) ^ n)).natDegree = n := by
    have hdeg_c : (C ((a : ℂ) ^ n)).natDegree < (X ^ n : ℂ[X]).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_c, Polynomial.natDegree_X_pow]
  have hroots : ∀ z : ℂ, (X ^ n - C ((a : ℂ) ^ n)).eval z = 0 → ‖z‖ ≤ 1 := by
    intro z hz
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hz
    have hnorm : ‖z‖ ^ n = ‖(a : ℂ)‖ ^ n := by
      simpa [norm_pow] using congrArg norm hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1] at hnorm
    have h1 : ‖z‖ ^ n ≤ 1 ^ n := by
      rw [hnorm, one_pow]
      exact pow_le_one₀ ha.1 ha.2
    by_contra hgt
    push Not at hgt
    have : 1 ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one (by omega)
    linarith
  have hdp : Polynomial.derivative (X ^ n - C ((a : ℂ) ^ n)) = C (n : ℂ) * X ^ (n - 1) := by
    simp [Polynomial.derivative_pow]
  have hdeg2 : 2 ≤ (X ^ n - C ((a : ℂ) ^ n)).natDegree := hdeg.symm ▸ hn
  have hdp_ne : Polynomial.derivative (X ^ n - C ((a : ℂ) ^ n)) ≠ 0 :=
    monic_derivative_ne_zero hmonic hdeg2
  have h3 : HasAtMostThreeCritPts (X ^ n - C ((a : ℂ) ^ n)) := by
    rw [hasAtMostThreeCritPts_iff_exists_finset hdp_ne]
    refine ⟨{0}, by simp, fun w hw => ?_⟩
    rw [hdp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hw
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow0 : w ^ (n - 1) = 0 := (mul_eq_zero.mp hw).resolve_left hn0
    simp [eq_zero_of_pow_eq_zero hpow0]
  exact ⟨⟨hmonic, hdeg, by simp, hroots⟩, h3⟩

theorem sendovRadius_nonempty {n : ℕ} {a : ℝ} (hn : 2 ≤ n) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    {r : ℝ | ∃ p : ℂ[X], IsSendovPoly n a p ∧ r = critDist p a}.Nonempty :=
  ⟨_, _, (witness_pow_sub_isSendovPoly hn ha).1, rfl⟩

theorem sendovRadius3Crit_nonempty {n : ℕ} {a : ℝ} (hn : 2 ≤ n) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    {r : ℝ | ∃ p : ℂ[X], IsSendovPoly n a p ∧ HasAtMostThreeCritPts p ∧ r = critDist p a}.Nonempty :=
  let hw := witness_pow_sub_isSendovPoly hn ha
  ⟨_, _, hw.1, hw.2, rfl⟩

theorem sendovRadius_bddAbove {n : ℕ} {a : ℝ} (hn : 2 ≤ n) :
    BddAbove {r : ℝ | ∃ p : ℂ[X], IsSendovPoly n a p ∧ r = critDist p a} :=
  ⟨1 + |a|, by rintro r ⟨p, hp, rfl⟩; exact critDist_le_one_add_abs hn hp⟩

theorem sendovRadius3Crit_bddAbove {n : ℕ} {a : ℝ} (hn : 2 ≤ n) :
    BddAbove {r : ℝ | ∃ p : ℂ[X], IsSendovPoly n a p ∧ HasAtMostThreeCritPts p ∧ r = critDist p a} :=
  ⟨1 + |a|, by rintro r ⟨p, hp, _, rfl⟩; exact critDist_le_one_add_abs hn hp⟩

theorem critDist_le_sendovRadius {n : ℕ} {a : ℝ} {p : ℂ[X]} (hn : 2 ≤ n)
    (hp : IsSendovPoly n a p) :
    critDist p a ≤ sendovRadius n a :=
  le_csSup (sendovRadius_bddAbove hn) ⟨p, hp, rfl⟩

theorem critDist_le_sendovRadius3Crit {n : ℕ} {a : ℝ} {p : ℂ[X]} (hn : 2 ≤ n)
    (hp : IsSendovPoly n a p) (h3 : HasAtMostThreeCritPts p) :
    critDist p a ≤ sendovRadius3Crit n a :=
  le_csSup (sendovRadius3Crit_bddAbove hn) ⟨p, hp, h3, rfl⟩

theorem sendovRadius3Crit_le_sendovRadius {n : ℕ} {a : ℝ} (hn : 2 ≤ n)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    sendovRadius3Crit n a ≤ sendovRadius n a := by
  apply csSup_le (sendovRadius3Crit_nonempty hn ha)
  rintro r ⟨p, hp, _, rfl⟩
  exact critDist_le_sendovRadius hn hp

theorem sendovGapConst_bddBelow {n : ℕ} (hn : 2 ≤ n) :
    BddBelow {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius n a) / (a * (1 - a))} := by
  refine ⟨-(32 * (n : ℝ) ^ 2), ?_⟩
  rintro c ⟨a, ha, rfl⟩
  have haden : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
  rw [le_div_iff₀ haden]
  have hr_le : sendovRadius n a ≤ 1 + 32 * (n : ℝ) ^ 2 * (a * (1 - a)) := by
    apply csSup_le (sendovRadius_nonempty hn ⟨ha.1.le, ha.2.le⟩)
    rintro r ⟨p, hp, rfl⟩
    have hq := sendov_quotient_lower_bound hn ha hp
    rw [le_div_iff₀ haden] at hq
    linarith
  linarith

theorem sendovGapConst3Crit_bddBelow {n : ℕ} (hn : 2 ≤ n) :
    BddBelow {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius3Crit n a) / (a * (1 - a))} := by
  refine ⟨-(32 * (n : ℝ) ^ 2), ?_⟩
  rintro c ⟨a, ha, rfl⟩
  have haden : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
  have hle : sendovRadius3Crit n a ≤ sendovRadius n a :=
    sendovRadius3Crit_le_sendovRadius hn ⟨ha.1.le, ha.2.le⟩
  have hbase : -(32 * (n : ℝ) ^ 2) ≤ (1 - sendovRadius n a) / (a * (1 - a)) := by
    have hr_le : sendovRadius n a ≤ 1 + 32 * (n : ℝ) ^ 2 * (a * (1 - a)) := by
      apply csSup_le (sendovRadius_nonempty hn ⟨ha.1.le, ha.2.le⟩)
      rintro r ⟨p, hp, rfl⟩
      have hq := sendov_quotient_lower_bound hn ha hp
      rw [le_div_iff₀ haden] at hq
      linarith
    rw [le_div_iff₀ haden]
    linarith
  exact hbase.trans (div_le_div_of_nonneg_right (by linarith) haden.le)

/-- Non-vacuity lower bound: `sendovGapConst n ≥ -32 * n^2` for every `n ≥ 2`. -/
theorem neg_32_sq_le_sendovGapConst {n : ℕ} (hn : 2 ≤ n) :
    -(32 * (n : ℝ) ^ 2) ≤ sendovGapConst n := by
  have hne : {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius n a) / (a * (1 - a))}.Nonempty :=
    ⟨(1 - sendovRadius n (1 / 2)) / ((1 / 2) * (1 - 1 / 2)), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  apply le_csInf hne
  rintro c ⟨a, ha, rfl⟩
  have haden : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
  rw [le_div_iff₀ haden]
  have hr_le : sendovRadius n a ≤ 1 + 32 * (n : ℝ) ^ 2 * (a * (1 - a)) := by
    apply csSup_le (sendovRadius_nonempty hn ⟨ha.1.le, ha.2.le⟩)
    rintro r ⟨p, hp, rfl⟩
    have hq := sendov_quotient_lower_bound hn ha hp
    rw [le_div_iff₀ haden] at hq
    linarith
  linarith

/-- Witness upper-bound criterion for `c_n`: any `p ∈ S_n(a)` with `a ∈ (0, 1)` and
`R ≤ d(p, a)` certifies `c_n ≤ (1 - R) / (a (1 - a))`. -/
theorem sendovGapConst_le_of_witness {n : ℕ} {a R : ℝ} {p : ℂ[X]} (hn : 2 ≤ n)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hp : IsSendovPoly n a p) (hR : R ≤ critDist p a) :
    sendovGapConst n ≤ (1 - R) / (a * (1 - a)) := by
  have haden : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
  have h1 : sendovGapConst n ≤ (1 - sendovRadius n a) / (a * (1 - a)) :=
    csInf_le (sendovGapConst_bddBelow hn) ⟨a, ha, rfl⟩
  have h2 : R ≤ sendovRadius n a := hR.trans (critDist_le_sendovRadius hn hp)
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) haden.le)

/-- Witness upper-bound criterion for `c_n^(3-crit)`. -/
theorem sendovGapConst3Crit_le_of_witness {n : ℕ} {a R : ℝ} {p : ℂ[X]} (hn : 2 ≤ n)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hp : IsSendovPoly n a p) (h3 : HasAtMostThreeCritPts p)
    (hR : R ≤ critDist p a) :
    sendovGapConst3Crit n ≤ (1 - R) / (a * (1 - a)) := by
  have haden : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
  have h1 : sendovGapConst3Crit n ≤ (1 - sendovRadius3Crit n a) / (a * (1 - a)) :=
    csInf_le (sendovGapConst3Crit_bddBelow hn) ⟨a, ha, rfl⟩
  have h2 : R ≤ sendovRadius3Crit n a := hR.trans (critDist_le_sendovRadius3Crit hn hp h3)
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) haden.le)

theorem sendovGapConst_le_sendovGapConst3Crit {n : ℕ} (hn : 2 ≤ n) :
    sendovGapConst n ≤ sendovGapConst3Crit n := by
  have hne : {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius3Crit n a) / (a * (1 - a))}.Nonempty :=
    ⟨(1 - sendovRadius3Crit n (1 / 2)) / ((1 / 2) * (1 - 1 / 2)), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  apply le_csInf hne
  rintro c ⟨a, ha, rfl⟩
  have haden : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
  have h1 : sendovGapConst n ≤ (1 - sendovRadius n a) / (a * (1 - a)) :=
    csInf_le (sendovGapConst_bddBelow hn) ⟨a, ha, rfl⟩
  have h2 : sendovRadius3Crit n a ≤ sendovRadius n a :=
    sendovRadius3Crit_le_sendovRadius hn ⟨ha.1.le, ha.2.le⟩
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) haden.le)

/-- Exact equivalence with the supremum characterization in Section 1 of the manuscript:
`c_n = sup {c ∈ ℝ | ∀ a ∈ [0, 1], ∀ p ∈ S_n(a), d(p, a) ≤ 1 - c a (1 - a)}`. -/
theorem sendovGapConst_eq_sSup_valid {n : ℕ} (hn : 2 ≤ n) :
    sendovGapConst n =
      sSup {c : ℝ | ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℂ[X], IsSendovPoly n a p →
        critDist p a ≤ 1 - c * a * (1 - a)} := by
  set S : Set ℝ := {c : ℝ | ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℂ[X], IsSendovPoly n a p →
    critDist p a ≤ 1 - c * a * (1 - a)}
  have hmem_S : ∀ c : ℝ, c ∈ S ↔ c ≤ sendovGapConst n := by
    intro c
    constructor
    · intro hc
      have hne : {x : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, x = (1 - sendovRadius n a) / (a * (1 - a))}.Nonempty :=
        ⟨(1 - sendovRadius n (1 / 2)) / ((1 / 2) * (1 - 1 / 2)), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      apply le_csInf hne
      rintro y ⟨a, ha, rfl⟩
      have haden : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
      rw [le_div_iff₀ haden]
      have hr : sendovRadius n a ≤ 1 - c * a * (1 - a) := by
        apply csSup_le (sendovRadius_nonempty hn ⟨ha.1.le, ha.2.le⟩)
        rintro r ⟨p, hp, rfl⟩
        exact hc a ⟨ha.1.le, ha.2.le⟩ p hp
      linarith
    · intro hc a ha p hp
      rcases eq_or_lt_of_le ha.1 with rfl | ha0
      · simp only [mul_zero, zero_mul, sub_zero]
        exact critDist_le_one_at_zero hn hp
      · rcases eq_or_lt_of_le ha.2 with rfl | ha1
        · simp only [sub_self, mul_zero, sub_zero]
          exact critDist_le_one_at_one hn hp
        · have haden : 0 < a * (1 - a) := mul_pos ha0 (sub_pos.mpr ha1)
          have hle : c ≤ (1 - critDist p a) / (a * (1 - a)) :=
            hc.trans (sendovGapConst_le_of_witness hn ⟨ha0, ha1⟩ hp le_rfl)
          rw [le_div_iff₀ haden] at hle
          linarith
  have hS_ne : S.Nonempty := ⟨sendovGapConst n, (hmem_S _).mpr le_rfl⟩
  have hS_bdd : BddAbove S := ⟨sendovGapConst n, fun c hc => (hmem_S c).mp hc⟩
  exact le_antisymm (le_csSup hS_bdd ((hmem_S _).mpr le_rfl))
    (csSup_le hS_ne (fun c hc => (hmem_S c).mp hc))

/-! ## Section 5: Master Polynomial Rouche Theorem on the Unit Disk -/

/-- Reverse polynomial of degree `d`: `revPoly d p (w) = ∑_{k=0}^d p.coeff (d - k) * w^k`. -/
noncomputable def revPoly (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * X ^ k

theorem revPoly_eval_zero (d : ℕ) (p : ℂ[X]) : (revPoly d p).eval 0 = p.coeff d := by
  simp only [revPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0

theorem revPoly_eval_of_ne_zero {d : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ d)
    {w : ℂ} (hw : w ≠ 0) :
    (revPoly d p).eval w = w ^ d * p.eval w⁻¹ := by
  have hp_eq : p.eval w⁻¹ = ∑ j ∈ Finset.range (d + 1), p.coeff j * (w⁻¹) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [hp_eq, Finset.mul_sum]
  simp only [revPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_range_reflect (fun j => w ^ d * (p.coeff j * (w⁻¹) ^ j)) (d + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hidx : d + 1 - 1 - k = d - k := by omega
  rw [hidx]
  have hpow : w ^ d * (w⁻¹) ^ (d - k) = w ^ k := by
    calc w ^ d * (w⁻¹) ^ (d - k)
        = (w ^ k * w ^ (d - k)) * (w⁻¹) ^ (d - k) := by
          rw [← pow_add, show k + (d - k) = d by omega]
      _ = w ^ k * (w * w⁻¹) ^ (d - k) := by rw [mul_assoc, ← mul_pow]
      _ = w ^ k := by simp [hw]
  calc p.coeff (d - k) * w ^ k = p.coeff (d - k) * (w ^ d * (w⁻¹) ^ (d - k)) := by rw [hpow]
    _ = w ^ d * (p.coeff (d - k) * (w⁻¹) ^ (d - k)) := by ring

/-- **Polynomial Rouche Theorem on the open unit disk**:
If `f ≠ 0`, `h.natDegree ≤ f.natDegree`, every root of `f` lies strictly inside `‖z‖ < 1`,
and `‖h(z) - f(z)‖ < ‖f(z)‖` for every `z` on the unit circle `‖z‖ = 1`, then every root
of `h` lies strictly inside `‖z‖ < 1`. -/
theorem rouche_unitDisc_of_degree_le {f h : ℂ[X]} (hf0 : f ≠ 0)
    (hdeg : h.natDegree ≤ f.natDegree)
    (hf_roots : ∀ z : ℂ, 1 ≤ ‖z‖ → f.eval z ≠ 0)
    (h_circle : ∀ z : ℂ, ‖z‖ = 1 → ‖h.eval z - f.eval z‖ < ‖f.eval z‖) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → h.eval z ≠ 0 := by
  set d := f.natDegree
  set F : ℂ[X] := revPoly d f
  set G : ℂ[X] := revPoly d (h - f)
  have hsub_deg : (h - f).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le h f) (max_le hdeg le_rfl)
  have hF_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, F.eval w ≠ 0 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · rw [hw0, revPoly_eval_zero]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf0
    · rw [revPoly_eval_of_ne_zero le_rfl hw0]
      have hwinv : 1 ≤ ‖w⁻¹‖ := by
        rw [norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
      exact mul_ne_zero (pow_ne_zero d hw0) (hf_roots w⁻¹ hwinv)
  let ψ : ℂ → ℂ := fun w => G.eval w / F.eval w
  have hdiff_cb : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ ψ w := by
    intro w hw
    exact (Polynomial.differentiableAt G).div (Polynomial.differentiableAt F) (hF_ne w hw)
  have hd : DiffContOnCl ℂ ψ (Metric.ball (0 : ℂ) 1) := by
    constructor
    · intro w hw
      exact (hdiff_cb w (Metric.ball_subset_closedBall hw)).differentiableWithinAt
    · intro w hw
      rw [closure_ball (0 : ℂ) one_ne_zero] at hw
      exact (hdiff_cb w hw).continuousAt.continuousWithinAt
  obtain ⟨ζ, hζ_front, hζ_max⟩ :=
    Complex.exists_mem_frontier_isMaxOn_norm (Metric.isBounded_ball) ⟨0, by simp⟩ hd
  rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hζ_front
  have hζ0 : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ_front; norm_num at hζ_front
  have hψ_ζ_lt : ‖ψ ζ‖ < 1 := by
    have hζinv : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, hζ_front, inv_one]
    have hGζ : G.eval ζ = ζ ^ d * (h - f).eval ζ⁻¹ := revPoly_eval_of_ne_zero hsub_deg hζ0
    have hFζ : F.eval ζ = ζ ^ d * f.eval ζ⁻¹ := revPoly_eval_of_ne_zero le_rfl hζ0
    change ‖G.eval ζ / F.eval ζ‖ < 1
    rw [hGζ, hFζ, mul_div_mul_left _ _ (pow_ne_zero d hζ0), Polynomial.eval_sub, norm_div]
    have hfζ_pos : 0 < ‖f.eval ζ⁻¹‖ := norm_pos_iff.mpr (hf_roots ζ⁻¹ (le_of_eq hζinv.symm))
    exact (div_lt_one hfζ_pos).mpr (h_circle ζ⁻¹ hζinv)
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; linarith
  have hw_mem : z⁻¹ ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have hψ_lt : ‖ψ z⁻¹‖ < 1 := lt_of_le_of_lt (hζ_max hw_mem) hψ_ζ_lt
  have hwinv0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
  have hGz : G.eval z⁻¹ = (z⁻¹) ^ d * (h - f).eval z := by
    simpa [inv_inv] using revPoly_eval_of_ne_zero hsub_deg hwinv0
  have hFz : F.eval z⁻¹ = (z⁻¹) ^ d * f.eval z := by
    simpa [inv_inv] using revPoly_eval_of_ne_zero le_rfl hwinv0
  change ‖G.eval z⁻¹ / F.eval z⁻¹‖ < 1 at hψ_lt
  rw [hGz, hFz, mul_div_mul_left _ _ (pow_ne_zero d hwinv0), Polynomial.eval_sub, norm_div] at hψ_lt
  have hfz_pos : 0 < ‖f.eval z‖ := norm_pos_iff.mpr (hf_roots z hz)
  have hlt : ‖h.eval z - f.eval z‖ < ‖f.eval z‖ := (div_lt_one hfz_pos).mp hψ_lt
  intro hhz
  rw [hhz, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ hlt

end SendovGap
