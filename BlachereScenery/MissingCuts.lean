module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecificLimits.Basic
public import BlachereScenery.CutInsertion

/-!
# Theorem 4: Exponential Bound for Missing Cut Times

This file formalizes Theorem 4 of `RESULT.md` verbatim:
- Strictly decreasing lists of positive integers are uniquely determined by their `Finset` of parts,
  with `l.sum = ∑ a ∈ l.toFinset, a`.
- Convergence of the Euler distinct-parts product `∏' j : ℕ, (1 + r^(j+1))^2 < ∞` for `0 < r < 1`
  via `log(1 + r^j) ≤ r^j` (`Real.multipliable_of_summable_log` and `Real.rexp_tsum_eq_tprod`).
- Explicit parameters `θ = (-log ρ) / 6 > 0`, `r = ρ * exp(3θ) < 1`,
  `K = 3 * M * exp(3θ) * ∏' j, (1 + r^(j+1))^2 > 0`, and `κ = θ / K > 0`.
- Moment generating function `F(u) = E[exp(-u * N_A) | Y_{1:n} = w]`, exact derivative `F'(u)`,
  double-counting differential inequality `|A| * F(u) ≤ -K * F'(u)` on `[0, θ]`,
  and Grönwall integration via monotonicity of `G(u) = F(u) * exp((|A| / K) * u)`.
- **Theorem 4 (`theorem4_missing_cuts`):**
  For `4/5 < p < 1`, `0 ≤ ε < 1`, every `n ≥ 1`, word `w : Fin n → Bool`, and `A : Finset (Fin n)`:
  `P(C_n(S) ∩ A = ∅ | Y_{1:n} = w) ≤ exp(-κ * |A|)`.
-/

@[expose] public section

namespace BlachereScenery

open scoped BigOperators

/-! ## 1. Strictly Decreasing Lists and Distinct-Parts Finset Bijection -/

lemma pairwise_gt_of_isChain_gt {l : List ℕ} (hl : l.IsChain (· > ·)) : l.Pairwise (· > ·) :=
  List.IsChain.pairwise hl

lemma nodup_of_isChain_gt {l : List ℕ} (hl : l.IsChain (· > ·)) : l.Nodup :=
  (pairwise_gt_of_isChain_gt hl).imp (fun h => ne_of_gt h)

lemma sum_toFinset_eq_sum_of_nodup {l : List ℕ} (hn : l.Nodup) :
    (∑ a ∈ l.toFinset, a) = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    have hnot : x ∉ xs.toFinset := by simpa using hn.1
    simp only [List.toFinset_cons, Finset.sum_insert hnot, List.sum_cons, ih hn.2]

lemma eq_of_isChain_gt_of_toFinset_eq {l₁ l₂ : List ℕ}
    (h₁ : l₁.IsChain (· > ·)) (h₂ : l₂.IsChain (· > ·))
    (heq : l₁.toFinset = l₂.toFinset) : l₁ = l₂ := by
  have hp₁ := pairwise_gt_of_isChain_gt h₁
  have hp₂ := pairwise_gt_of_isChain_gt h₂
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hy : y ∈ (y :: ys).toFinset := by simp
      rw [← heq] at hy
      simp at hy
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      exfalso
      have hx : x ∈ (x :: xs).toFinset := by simp
      rw [heq] at hx
      simp at hx
    | cons y ys =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hx_mem : x ∈ y :: ys := by
        have : x ∈ (x :: xs).toFinset := by simp
        rw [heq] at this
        exact List.mem_toFinset.mp this
      have hy_mem : y ∈ x :: xs := by
        have : y ∈ (y :: ys).toFinset := by simp
        rw [← heq] at this
        exact List.mem_toFinset.mp this
      have hxy : x = y := by
        have hle1 : x ≤ y := by
          rcases List.mem_cons.mp hx_mem with rfl | hx_ys
          · exact le_rfl
          · exact le_of_lt (hp₂.1 x hx_ys)
        have hle2 : y ≤ x := by
          rcases List.mem_cons.mp hy_mem with rfl | hy_xs
          · exact le_rfl
          · exact le_of_lt (hp₁.1 y hy_xs)
        omega
      subst hxy
      congr 1
      have htail_eq : xs.toFinset = ys.toFinset := by
        ext z
        simp only [List.mem_toFinset]
        have hnot_xs : x ∉ xs := fun h => lt_irrefl x (hp₁.1 x h)
        have hnot_ys : x ∉ ys := fun h => lt_irrefl x (hp₂.1 x h)
        have hmem_iff : z ∈ x :: xs ↔ z ∈ x :: ys := by
          have := Finset.ext_iff.mp heq z
          simpa only [List.mem_toFinset] using this
        by_cases hzx : z = x
        · subst hzx; exact ⟨fun h => absurd h hnot_xs, fun h => absurd h hnot_ys⟩
        · simpa [List.mem_cons, hzx] using hmem_iff
      have hc₁ : xs.IsChain (· > ·) := by
        cases xs with
        | nil => exact List.isChain_nil
        | cons _ _ => exact (List.isChain_cons_cons.mp h₁).2
      have hc₂ : ys.IsChain (· > ·) := by
        cases ys with
        | nil => exact List.isChain_nil
        | cons _ _ => exact (List.isChain_cons_cons.mp h₂).2
      exact ih hc₁ hc₂ htail_eq (pairwise_gt_of_isChain_gt hc₁) (pairwise_gt_of_isChain_gt hc₂)

/-! ## 2. Convergence of the Euler Distinct-Parts Product -/

noncomputable section

/-- The Euler distinct-parts squared infinite product `∏_{j ≥ 1} (1 + r^j)^2`. -/
def eulerProd (r : ℝ) : ℝ :=
  ∏' j : ℕ, (1 + r ^ (j + 1)) ^ 2

lemma summable_log_eulerProd {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun j : ℕ => Real.log ((1 + r ^ (j + 1)) ^ 2)) := by
  have hgeom : Summable (fun j : ℕ => 2 * (r * r ^ j)) :=
    ((summable_geometric_of_lt_one (le_of_lt hr0) hr1).mul_left r).mul_left 2
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hgeom
  · have hge1 : (1 : ℝ) ≤ (1 + r ^ (j + 1)) ^ 2 := by
      have hp : 0 ≤ r ^ (j + 1) := pow_nonneg (le_of_lt hr0) (j + 1)
      nlinarith
    exact Real.log_nonneg hge1
  · have hpos : 0 < 1 + r ^ (j + 1) := by positivity
    rw [Real.log_pow, Nat.cast_ofNat]
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hrpow : r ^ (j + 1) = r * r ^ j := by rw [pow_succ, mul_comm]
    linarith

/-- Convergence (`Multipliable`) of the Euler distinct-parts product via `log(1 + r^j) ≤ r^j`. -/
lemma multipliable_eulerProd {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Multipliable (fun j : ℕ => (1 + r ^ (j + 1)) ^ 2) :=
  Real.multipliable_of_summable_log
    (fun j => by positivity)
    (summable_log_eulerProd hr0 hr1)

lemma eulerProd_eq_exp_tsum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    eulerProd r = Real.exp (∑' j : ℕ, Real.log ((1 + r ^ (j + 1)) ^ 2)) :=
  (Real.rexp_tsum_eq_tprod (fun j => by positivity) (summable_log_eulerProd hr0 hr1)).symm

lemma eulerProd_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < eulerProd r := by
  rw [eulerProd_eq_exp_tsum hr0 hr1]
  exact Real.exp_pos _

/-- Every finite prefix product `∏_{j=1}^n (1 + r^j)^2` is bounded by the convergent infinite product. -/
lemma finset_prod_Icc_le_eulerProd {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (1 + r ^ j) ^ 2) ≤ eulerProd r := by
  have hreindex :
      (∏ j ∈ Finset.Icc 1 n, (1 + r ^ j) ^ 2) =
        ∏ j ∈ Finset.range n, (1 + r ^ (j + 1)) ^ 2 := by
    refine Finset.prod_bij (fun j _ => j - 1)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb hab => by
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        omega)
      (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        by omega⟩)
      (fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        have : j - 1 + 1 = j := by omega
        rw [this])
  rw [hreindex, eulerProd_eq_exp_tsum hr0 hr1]
  have hexp_fin :
      (∏ j ∈ Finset.range n, (1 + r ^ (j + 1)) ^ 2) =
        Real.exp (∑ j ∈ Finset.range n, Real.log ((1 + r ^ (j + 1)) ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.exp_log (by positivity)]
  rw [hexp_fin]
  refine Real.exp_le_exp.mpr ?_
  refine (summable_log_eulerProd hr0 hr1).sum_le_tsum (Finset.range n) fun j _ => ?_
  have hge1 : (1 : ℝ) ≤ (1 + r ^ (j + 1)) ^ 2 := by
    have hp : 0 ≤ r ^ (j + 1) := pow_nonneg (le_of_lt hr0) (j + 1)
    nlinarith
  exact Real.log_nonneg hge1

/-- Finite distinct-parts generating identity:
`∑_{S ⊆ {1,...,n}} r^{∑ S} = ∏_{j=1}^n (1 + r^j)`. -/
lemma sum_powerset_Icc_r_pow_sum (r : ℝ) (n : ℕ) :
    (∑ S ∈ (Finset.Icc 1 n).powerset, r ^ (∑ a ∈ S, a)) =
      ∏ j ∈ Finset.Icc 1 n, (1 + r ^ j) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-! ## 3. Explicit Parameters `θ, r, K, κ` for Theorem 4 -/

/-- Choice of `θ > 0` with `r = ρ * exp(3θ) < 1`: explicitly `θ = (-log ρ) / 6`. -/
def theta_param (p : ℝ) : ℝ :=
  (-Real.log (rho p)) / 6

/-- `r = ρ * exp(3θ) ∈ (0, 1)`. -/
def r_param (p : ℝ) : ℝ :=
  rho p * Real.exp (3 * theta_param p)

/-- Constant `K = 3 * M * exp(3θ) * ∏_{j ≥ 1} (1 + r^j)^2` from Theorem 4 (`RESULT.md`). -/
def K_const (p eps : ℝ) : ℝ :=
  3 * M_const p eps * Real.exp (3 * theta_param p) * eulerProd (r_param p)

/-- Exponential decay rate `κ = θ / K > 0` from Theorem 4 (`RESULT.md`). -/
def kappa_const (p eps : ℝ) : ℝ :=
  theta_param p / K_const p eps

lemma theta_param_pos {p : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1) : 0 < theta_param p := by
  have hp0 : 0 < p := by linarith
  have hlog : Real.log (rho p) < 0 :=
    Real.log_neg (rho_pos hp0 hp1) (rho_lt_one hp (le_of_lt hp1))
  unfold theta_param
  linarith

lemma r_param_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < r_param p := by
  unfold r_param
  exact mul_pos (rho_pos hp0 hp1) (Real.exp_pos _)

lemma r_param_lt_one {p : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1) : r_param p < 1 := by
  have hp0 : 0 < p := by linarith
  have hrho_pos := rho_pos hp0 hp1
  have hlog : Real.log (rho p) < 0 := Real.log_neg hrho_pos (rho_lt_one hp (le_of_lt hp1))
  unfold r_param theta_param
  have heq : rho p * Real.exp (3 * (-Real.log (rho p) / 6)) =
      Real.exp (Real.log (rho p) / 2) := by
    calc rho p * Real.exp (3 * (-Real.log (rho p) / 6))
        = Real.exp (Real.log (rho p)) * Real.exp (3 * (-Real.log (rho p) / 6)) := by
          rw [Real.exp_log hrho_pos]
      _ = Real.exp (Real.log (rho p) + 3 * (-Real.log (rho p) / 6)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log (rho p) / 2) := by congr 1; ring
  rw [heq, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

lemma K_const_pos {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1) (he1 : eps < 1) :
    0 < K_const p eps := by
  have hp0 : 0 < p := by linarith
  unfold K_const
  have hM := M_const_pos hp0 he1
  have hexp := Real.exp_pos (3 * theta_param p)
  have heul := eulerProd_pos (r_param_pos hp0 hp1) (r_param_lt_one hp hp1)
  positivity

lemma kappa_const_pos {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1) (he1 : eps < 1) :
    0 < kappa_const p eps :=
  div_pos (theta_param_pos hp hp1) (K_const_pos hp hp1 he1)

/-! ## 4. Moment Generating Function, Differential Inequality, and Grönwall Integration -/

/-- Number of cuts of path `s` falling inside `A`: `N_A(s) = |C_n(s) ∩ A|`. -/
def cutCount {n : ℕ} (A : Finset (Fin n)) (s : Path n) : ℕ :=
  (cuts s ∩ A).card

/-- Conditional probability `P(C_n(S) ∩ A = ∅ | Y_{1:n} = w)` of missing all cut times in `A`. -/
def missingCutsProb (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) : ℝ :=
  (∑ s : Path n with cuts s ∩ A = ∅, W p eps w s) / cylinderProb p eps w

/-- Conditional moment generating function `F(u) = E[exp(-u * N_A) | Y_{1:n} = w]`. -/
def mgfF (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) (u : ℝ) : ℝ :=
  (∑ s : Path n, W p eps w s * Real.exp (-u * (cutCount A s : ℝ))) / cylinderProb p eps w

/-- Derivative of `mgfF`: `-E[N_A * exp(-u * N_A) | Y_{1:n} = w]`. -/
def mgfFDeriv (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) (u : ℝ) : ℝ :=
  -(∑ s : Path n, W p eps w s * (cutCount A s : ℝ) * Real.exp (-u * (cutCount A s : ℝ))) /
    cylinderProb p eps w

lemma mgfF_zero {p eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) :
    mgfF p eps w A 0 = 1 := by
  unfold mgfF
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, ← cylinderProb_eq_sum_W]
  exact div_self (ne_of_gt (cylinderProb_pos hp0 hp1 he0 he1 w))

lemma hasDerivAt_mgfF (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) (u : ℝ) :
    HasDerivAt (mgfF p eps w A) (mgfFDeriv p eps w A u) u := by
  unfold mgfF mgfFDeriv
  have hterm : ∀ s : Path n,
      HasDerivAt (fun x : ℝ => W p eps w s * Real.exp (-x * (cutCount A s : ℝ)))
        (-(W p eps w s * (cutCount A s : ℝ) * Real.exp (-u * (cutCount A s : ℝ)))) u := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => -x * (cutCount A s : ℝ)) (-(cutCount A s : ℝ)) u := by
      have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
      simpa using h1.mul_const (cutCount A s : ℝ)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x * (cutCount A s : ℝ)))
        (Real.exp (-u * (cutCount A s : ℝ)) * -(cutCount A s : ℝ)) u :=
      hlin.exp
    have hmul := hexp.const_mul (W p eps w s)
    rw [show W p eps w s * (Real.exp (-u * (cutCount A s : ℝ)) * -(cutCount A s : ℝ)) =
        -(W p eps w s * (cutCount A s : ℝ) * Real.exp (-u * (cutCount A s : ℝ))) by ring] at hmul
    exact hmul
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ s : Path n, W p eps w s * Real.exp (-x * (cutCount A s : ℝ)))
      (∑ s : Path n, -(W p eps w s * (cutCount A s : ℝ) * Real.exp (-u * (cutCount A s : ℝ)))) u :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun s _ => hterm s)
  rw [Finset.sum_neg_distrib] at hsum
  exact hsum.div_const (cylinderProb p eps w)

/-- Core double-counting differential inequality from Theorem 4 (`RESULT.md` line 146):
`|A| * F(u) ≤ -K * F'(u)` for all `0 ≤ u ≤ θ`. -/
lemma mgfF_diff_ineq {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) {u : ℝ}
    (hu0 : 0 ≤ u) (huθ : u ≤ theta_param p) :
    (A.card : ℝ) * mgfF p eps w A u ≤ -K_const p eps * mgfFDeriv p eps w A u := by
  have hp0 : 0 < p := by linarith
  have hZpos : 0 < cylinderProb p eps w := cylinderProb_pos hp0 (le_of_lt hp1) he0 he1 w
  have hr0 : 0 < r_param p := r_param_pos hp0 hp1
  have hr1 : r_param p < 1 := r_param_lt_one hp hp1
  have hM0 : 0 ≤ M_const p eps := le_of_lt (M_const_pos hp0 he1)
  -- Per-pair bound: for each `k ∈ A` and `s : Path n`,
  -- `W_w(s) * exp(-u * N_A(s)) ≤ M * exp(3θ) * r^L * W_w(s') * exp(-u * N_A(s'))`
  have hpointwise : ∀ (k : Fin n) (s : Path n),
      let s' := insertCutPath s k
      let L := (unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum
      W p eps w s * Real.exp (-u * (cutCount A s : ℝ)) ≤
        M_const p eps * Real.exp (3 * theta_param p) * (r_param p) ^ L *
          (W p eps w s' * Real.exp (-u * (cutCount A s' : ℝ))) := by
    intro k s
    dsimp only
    set s' := insertCutPath s k
    set L := (unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum
    have hW := insertCut_weight_bound hp hp1 he0 he1 w s k
    have hcuts := insertCut_new_cuts_bound s k
    have hNA : cutCount A s' ≤ cutCount A s + 3 * (L + 1) := by
      unfold cutCount
      have hsub : cuts s' ∩ A ⊆ (cuts s ∩ A) ∪ (cuts s' \ cuts s) := by
        intro t ht
        rcases Finset.mem_inter.mp ht with ⟨ht', htA⟩
        by_cases hts : t ∈ cuts s
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hts, htA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht', hts⟩)
      calc (cuts s' ∩ A).card
          ≤ ((cuts s ∩ A) ∪ (cuts s' \ cuts s)).card := Finset.card_le_card hsub
        _ ≤ (cuts s ∩ A).card + (cuts s' \ cuts s).card := Finset.card_union_le _ _
        _ ≤ (cuts s ∩ A).card + 3 * (L + 1) := Nat.add_le_add_left hcuts _
    have hexp_diff : Real.exp (-u * (cutCount A s : ℝ)) ≤
        Real.exp (3 * u) * (Real.exp (3 * u)) ^ L * Real.exp (-u * (cutCount A s' : ℝ)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hNA_R : (cutCount A s' : ℝ) ≤ (cutCount A s : ℝ) + 3 * ((L : ℝ) + 1) := by
        exact_mod_cast hNA
      nlinarith
    have hW'_nn : 0 ≤ W p eps w s' := W_nonneg (le_of_lt hp0) (le_of_lt hp1) he0 (le_of_lt he1) w s'
    have hrho0 : 0 ≤ rho p := le_of_lt (rho_pos hp0 hp1)
    have hexp_u_le : Real.exp (3 * u) ≤ Real.exp (3 * theta_param p) :=
      Real.exp_le_exp.mpr (by linarith)
    have hbase_le : rho p * Real.exp (3 * u) ≤ r_param p := by
      unfold r_param
      exact mul_le_mul_of_nonneg_left hexp_u_le hrho0
    have hpow_le : (rho p * Real.exp (3 * u)) ^ L ≤ (r_param p) ^ L :=
      pow_le_pow_left₀ (by positivity) hbase_le L
    calc W p eps w s * Real.exp (-u * (cutCount A s : ℝ))
        ≤ (M_const p eps * (rho p) ^ L * W p eps w s') *
            (Real.exp (3 * u) * (Real.exp (3 * u)) ^ L * Real.exp (-u * (cutCount A s' : ℝ))) :=
          mul_le_mul hW hexp_diff (by positivity) (by positivity)
      _ = M_const p eps * Real.exp (3 * u) * (rho p * Real.exp (3 * u)) ^ L *
            (W p eps w s' * Real.exp (-u * (cutCount A s' : ℝ))) := by
          rw [mul_pow]; ring
      _ ≤ M_const p eps * Real.exp (3 * theta_param p) * (r_param p) ^ L *
            (W p eps w s' * Real.exp (-u * (cutCount A s' : ℝ))) := by
          gcongr
  -- Fiber bound: for fixed `k ∈ A` and `s' : Path n`, sum over all inputs `s` mapping to `s'`
  have hfiber : ∀ (k : Fin n) (s' : Path n),
      (∑ s ∈ Finset.univ.filter (fun s : Path n => insertCutPath s k = s'),
          W p eps w s * Real.exp (-u * (cutCount A s : ℝ))) ≤
        (if k ∈ cuts s' then K_const p eps * (W p eps w s' * Real.exp (-u * (cutCount A s' : ℝ)))
         else 0) := by
    intro k s'
    by_cases hk : k ∈ cuts s'
    · rw [ite_eq_left hk]
      set Fib := Finset.univ.filter (fun s : Path n => insertCutPath s k = s')
      let C : ℝ := M_const p eps * Real.exp (3 * theta_param p) *
        (W p eps w s' * Real.exp (-u * (cutCount A s' : ℝ)))
      have hC_nn : 0 ≤ C := by
        have hW'_nn := W_nonneg (le_of_lt hp0) (le_of_lt hp1) he0 (le_of_lt he1) w s'
        positivity
      -- Step 1: apply pointwise bound on the fiber
      have h1 : (∑ s ∈ Fib, W p eps w s * Real.exp (-u * (cutCount A s : ℝ))) ≤
          C * ∑ s ∈ Fib, (r_param p) ^
            ((unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs => ?_
        have hs_eq : insertCutPath s k = s' := (Finset.mem_filter.mp hs).2
        have hp_bd := hpointwise k s
        dsimp only at hp_bd
        rw [hs_eq] at hp_bd
        calc W p eps w s * Real.exp (-u * (cutCount A s : ℝ))
            ≤ M_const p eps * Real.exp (3 * theta_param p) *
                (r_param p) ^ ((unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum) *
                (W p eps w s' * Real.exp (-u * (cutCount A s' : ℝ))) := hp_bd
          _ = C * (r_param p) ^
                ((unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum) := by
              dsimp only [C]; ring
      -- Step 2: inject fiber into `(Icc 1 n).powerset × (Icc 1 n).powerset × Step`
      let target : Finset (Finset ℕ × Finset ℕ × Step) :=
        (Finset.Icc 1 n).powerset ×ˢ ((Finset.Icc 1 n).powerset ×ˢ (Finset.univ : Finset Step))
      let enc : Path n → Finset ℕ × Finset ℕ × Step := fun s =>
        ((unfoldSpans (revHalf s k)).toFinset, (unfoldSpans (fwdHalf s k)).toFinset, s.step k)
      have henc_maps : ∀ s ∈ Fib, enc s ∈ target := by
        intro s _
        simp only [target, enc, Finset.mem_product, Finset.mem_powerset, Finset.mem_univ, and_true]
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · exact Finset.mem_Icc.mpr (insertCut_spans_x_le s k a (List.mem_toFinset.mp ha))
        · exact Finset.mem_Icc.mpr (insertCut_spans_y_le s k a (List.mem_toFinset.mp ha))
      have henc_inj : Set.InjOn enc (Fib : Set (Path n)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have hs₁' : insertCutPath s₁ k = s' := (Finset.mem_filter.mp hs₁).2
        have hs₂' : insertCutPath s₂ k = s' := (Finset.mem_filter.mp hs₂).2
        have hx_set : (unfoldSpans (revHalf s₁ k)).toFinset = (unfoldSpans (revHalf s₂ k)).toFinset :=
          congrArg Prod.fst heq
        have hy_set : (unfoldSpans (fwdHalf s₁ k)).toFinset = (unfoldSpans (fwdHalf s₂ k)).toFinset :=
          congrArg (fun p => p.2.1) heq
        have hst : s₁.step k = s₂.step k := congrArg (fun p => p.2.2) heq
        have hx_list := eq_of_isChain_gt_of_toFinset_eq
          (unfoldSpans_strictly_decreasing (revHalf s₁ k))
          (unfoldSpans_strictly_decreasing (revHalf s₂ k)) hx_set
        have hy_list := eq_of_isChain_gt_of_toFinset_eq
          (unfoldSpans_strictly_decreasing (fwdHalf s₁ k))
          (unfoldSpans_strictly_decreasing (fwdHalf s₂ k)) hy_set
        exact insertCut_injective k (by
          change (insertCutPath s₁ k, unfoldSpans (revHalf s₁ k), unfoldSpans (fwdHalf s₁ k), s₁.step k) =
            (insertCutPath s₂ k, unfoldSpans (revHalf s₂ k), unfoldSpans (fwdHalf s₂ k), s₂.step k)
          rw [hs₁', hs₂', hx_list, hy_list, hst])
      have hsum_le :
          (∑ s ∈ Fib, (r_param p) ^
              ((unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum)) ≤
            ∑ t ∈ target, (r_param p) ^ ((∑ a ∈ t.1, a) + (∑ b ∈ t.2.1, b)) := by
        have hrew :
            (∑ s ∈ Fib, (r_param p) ^
                ((unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum)) =
              ∑ s ∈ Fib, (r_param p) ^ ((∑ a ∈ (enc s).1, a) + (∑ b ∈ (enc s).2.1, b)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [enc]
          rw [sum_toFinset_eq_sum_of_nodup (nodup_of_isChain_gt (unfoldSpans_strictly_decreasing _)),
              sum_toFinset_eq_sum_of_nodup (nodup_of_isChain_gt (unfoldSpans_strictly_decreasing _))]
        rw [hrew, ← Finset.sum_image (f := fun t : Finset ℕ × Finset ℕ × Step =>
          (r_param p) ^ ((∑ a ∈ t.1, a) + (∑ b ∈ t.2.1, b))) henc_inj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
        exact henc_maps s hs
      -- Step 3: evaluate the sum over `target` as `3 * ∏_{j=1}^n (1 + r^j)^2 ≤ 3 * eulerProd r`
      have htarget_eval :
          (∑ t ∈ target, (r_param p) ^ ((∑ a ∈ t.1, a) + (∑ b ∈ t.2.1, b))) =
            3 * ∏ j ∈ Finset.Icc 1 n, (1 + (r_param p) ^ j) ^ 2 := by
        simp only [target, Finset.sum_product, pow_add]
        have hinner : ∀ (S₁ S₂ : Finset ℕ),
            (∑ _st : Step, (r_param p) ^ (∑ a ∈ S₁, a) * (r_param p) ^ (∑ b ∈ S₂, b)) =
              3 * ((r_param p) ^ (∑ a ∈ S₁, a) * (r_param p) ^ (∑ b ∈ S₂, b)) := by
          intro S₁ S₂
          rw [Finset.sum_const, Finset.card_univ, Step.card_eq_three, nsmul_eq_mul]
          norm_num
        simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sum_powerset_Icc_r_pow_sum]
        rw [← sq, Finset.prod_pow]
      have htarget_le :
          (∑ t ∈ target, (r_param p) ^ ((∑ a ∈ t.1, a) + (∑ b ∈ t.2.1, b))) ≤
            3 * eulerProd (r_param p) := by
        rw [htarget_eval]
        exact mul_le_mul_of_nonneg_left (finset_prod_Icc_le_eulerProd hr0 hr1 n) (by norm_num)
      calc (∑ s ∈ Fib, W p eps w s * Real.exp (-u * (cutCount A s : ℝ)))
          ≤ C * (∑ s ∈ Fib, (r_param p) ^
              ((unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum)) := h1
        _ ≤ C * (3 * eulerProd (r_param p)) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans htarget_le) hC_nn
        _ = K_const p eps * (W p eps w s' * Real.exp (-u * (cutCount A s' : ℝ))) := by
            dsimp only [C, K_const]; ring
    · rw [ite_eq_right hk]
      have hempty : Finset.univ.filter (fun s : Path n => insertCutPath s k = s') = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hs_eq
        apply hk
        rw [← hs_eq]
        exact mem_cuts_insertCutPath s k
      rw [hempty, Finset.sum_empty]
  -- Sum over `k ∈ A` and all `s : Path n`
  have hdouble :
      (A.card : ℝ) * (∑ s : Path n, W p eps w s * Real.exp (-u * (cutCount A s : ℝ))) ≤
        K_const p eps *
          (∑ s' : Path n, W p eps w s' * (cutCount A s' : ℝ) * Real.exp (-u * (cutCount A s' : ℝ))) := by
    have hlhs :
        (A.card : ℝ) * (∑ s : Path n, W p eps w s * Real.exp (-u * (cutCount A s : ℝ))) =
          ∑ k ∈ A, ∑ s : Path n, W p eps w s * Real.exp (-u * (cutCount A s : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs]
    calc (∑ k ∈ A, ∑ s : Path n, W p eps w s * Real.exp (-u * (cutCount A s : ℝ)))
        = ∑ k ∈ A, ∑ s' : Path n,
            ∑ s ∈ Finset.univ.filter (fun s : Path n => insertCutPath s k = s'),
              W p eps w s * Real.exp (-u * (cutCount A s : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact (Finset.sum_fiberwise_of_maps_to (g := fun s => insertCutPath s k)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _).symm
      _ ≤ ∑ k ∈ A, ∑ s' : Path n,
            (if k ∈ cuts s' then
              K_const p eps * (W p eps w s' * Real.exp (-u * (cutCount A s' : ℝ)))
             else 0) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s' _ => hfiber k s'
      _ = ∑ s' : Path n, ∑ k ∈ A,
            (if k ∈ cuts s' then
              K_const p eps * (W p eps w s' * Real.exp (-u * (cutCount A s' : ℝ)))
             else 0) := Finset.sum_comm
      _ = K_const p eps *
            ∑ s' : Path n, W p eps w s' * (cutCount A s' : ℝ) * Real.exp (-u * (cutCount A s' : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (A.filter (fun k => k ∈ cuts s')).card = cutCount A s' := by
            unfold cutCount
            congr 1
            ext k
            simp [and_comm]
          rw [hcard]
          ring
  -- Divide by `Z = cylinderProb p eps w > 0`
  unfold mgfF mgfFDeriv
  have hdiv := div_le_div_of_nonneg_right hdouble (le_of_lt hZpos)
  calc (A.card : ℝ) *
        ((∑ s : Path n, W p eps w s * Real.exp (-u * (cutCount A s : ℝ))) / cylinderProb p eps w)
      = ((A.card : ℝ) * ∑ s : Path n, W p eps w s * Real.exp (-u * (cutCount A s : ℝ))) /
          cylinderProb p eps w := by ring
    _ ≤ (K_const p eps *
          ∑ s' : Path n, W p eps w s' * (cutCount A s' : ℝ) * Real.exp (-u * (cutCount A s' : ℝ))) /
          cylinderProb p eps w := hdiv
    _ = -K_const p eps *
          (-(∑ s : Path n, W p eps w s * (cutCount A s : ℝ) * Real.exp (-u * (cutCount A s : ℝ))) /
            cylinderProb p eps w) := by ring

/-- Grönwall integration on `[0, θ]`: `F(θ) ≤ exp(-κ * |A|)`. -/
lemma mgfF_theta_le {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) :
    mgfF p eps w A (theta_param p) ≤ Real.exp (-kappa_const p eps * (A.card : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hθpos : 0 < theta_param p := theta_param_pos hp hp1
  have hKpos : 0 < K_const p eps := K_const_pos hp hp1 he1
  let c : ℝ := (A.card : ℝ) / K_const p eps
  let G : ℝ → ℝ := fun u => mgfF p eps w A u * Real.exp (c * u)
  have hderivG : ∀ u : ℝ,
      HasDerivAt G ((mgfFDeriv p eps w A u + c * mgfF p eps w A u) * Real.exp (c * u)) u := by
    intro u
    have hF := hasDerivAt_mgfF p eps w A u
    have hE : HasDerivAt (fun x : ℝ => Real.exp (c * x)) (Real.exp (c * u) * c) u := by
      have hlin : HasDerivAt (fun x : ℝ => c * x) c u := by
        simpa using (hasDerivAt_id u).const_mul c
      exact hlin.exp
    have hmul := hF.mul hE
    rw [show mgfFDeriv p eps w A u * Real.exp (c * u) +
        mgfF p eps w A u * (Real.exp (c * u) * c) =
        (mgfFDeriv p eps w A u + c * mgfF p eps w A u) * Real.exp (c * u) by ring] at hmul
    exact hmul
  have hanti : AntitoneOn G (Set.Icc 0 (theta_param p)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (theta_param p))
      (fun u _ => (hderivG u).continuousAt.continuousWithinAt)
      (fun u _ => (hderivG u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hderivG u).deriv]
    have hineq := mgfF_diff_ineq hp hp1 he0 he1 w A (le_of_lt hu.1) (le_of_lt hu.2)
    have hsum_nonpos : mgfFDeriv p eps w A u + c * mgfF p eps w A u ≤ 0 := by
      have hmul : K_const p eps * (mgfFDeriv p eps w A u + c * mgfF p eps w A u) ≤ 0 := by
        have heq : K_const p eps * (mgfFDeriv p eps w A u + c * mgfF p eps w A u) =
            K_const p eps * mgfFDeriv p eps w A u + (A.card : ℝ) * mgfF p eps w A u := by
          dsimp only [c]
          field_simp [ne_of_gt hKpos]
        rw [heq]
        linarith
      exact nonpos_of_mul_nonpos_right hmul hKpos
    exact mul_nonpos_of_nonpos_of_nonneg hsum_nonpos (le_of_lt (Real.exp_pos _))
  have hG_le : G (theta_param p) ≤ G 0 :=
    hanti ⟨le_rfl, le_of_lt hθpos⟩ ⟨le_of_lt hθpos, le_rfl⟩ (le_of_lt hθpos)
  have hG0 : G 0 = 1 := by
    dsimp only [G]
    rw [mgfF_zero hp0 (le_of_lt hp1) he0 he1 w A, mul_zero, Real.exp_zero, mul_one]
  rw [hG0] at hG_le
  dsimp only [G] at hG_le
  have hmul_exp := mul_le_mul_of_nonneg_right hG_le (le_of_lt (Real.exp_pos (-(c * theta_param p))))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul_exp
  have hexp_eq : -(c * theta_param p) = -kappa_const p eps * (A.card : ℝ) := by
    dsimp only [c, kappa_const]
    ring
  rwa [hexp_eq] at hmul_exp

/-- **Theorem 4 (`RESULT.md`, Section "A bound for missing cut times")**:
For `4/5 < p < 1` and `0 ≤ ε < 1`, with explicit `κ = kappa_const p eps > 0`, for every `n ≥ 1`,
every word `w : Fin n → Bool`, and every `A ⊆ {0, ..., n - 1}`,
`P(C_n(S) ∩ A = ∅ | Y_{1:n} = w) ≤ exp(-κ * |A|)`. -/
theorem theorem4_missing_cuts_explicit {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) :
    missingCutsProb p eps w A ≤ Real.exp (-kappa_const p eps * (A.card : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hZpos : 0 < cylinderProb p eps w := cylinderProb_pos hp0 (le_of_lt hp1) he0 he1 w
  have hle_mgf : missingCutsProb p eps w A ≤ mgfF p eps w A (theta_param p) := by
    unfold missingCutsProb mgfF
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZpos)
    calc (∑ s ∈ Finset.univ.filter (fun s : Path n => cuts s ∩ A = ∅), W p eps w s)
        = ∑ s ∈ Finset.univ.filter (fun s : Path n => cuts s ∩ A = ∅),
            W p eps w s * Real.exp (-theta_param p * (cutCount A s : ℝ)) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hempty : cuts s ∩ A = ∅ := (Finset.mem_filter.mp hs).2
          have h0 : cutCount A s = 0 := by unfold cutCount; rw [hempty]; rfl
          rw [h0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      _ ≤ ∑ s : Path n, W p eps w s * Real.exp (-theta_param p * (cutCount A s : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => ?_
          exact mul_nonneg (W_nonneg (le_of_lt hp0) (le_of_lt hp1) he0 (le_of_lt he1) w s)
            (le_of_lt (Real.exp_pos _))
  exact hle_mgf.trans (mgfF_theta_le hp hp1 he0 he1 w A)

/-- Existential form of **Theorem 4 (`RESULT.md`)**. -/
theorem theorem4_missing_cuts {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) :
    ∃ κ > 0, ∀ (n : ℕ) (_hn : 1 ≤ n) (w : Fin n → Bool) (A : Finset (Fin n)),
      missingCutsProb p eps w A ≤ Real.exp (-κ * (A.card : ℝ)) :=
  ⟨kappa_const p eps, kappa_const_pos hp hp1 he1, fun _ _ w A =>
    theorem4_missing_cuts_explicit hp hp1 he0 he1 w A⟩

end

end BlachereScenery
