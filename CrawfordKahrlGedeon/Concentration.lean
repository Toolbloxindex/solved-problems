module

public import CrawfordKahrlGedeon.DisjointnessAndAlteration
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite-Sum Hoeffding Concentration, Uniform Perturbation, and Sharp Threshold

Formalizes Section 2.2 (Lemma 1) and Section 5 (Lemmas 4, 5, 6) of the paper:
- Self-contained finite-sum Bernoulli-MGF Hoeffding tail bounds for `Bin(N, θ)`
  (`bernoulli_mgf_le`, `hoeffding_bin_upper`, `hoeffding_bin_lower`, `hoeffding_bin_two_sided`)
- Exact binomial counting bridge on product spaces (`card_filter_count_eq_binom`)
- Lemma 1 (`lemma1_edge_increment`): uniform edge-increment bound `Δ_d(G) / M ≤ 2 / (n - 1)`
- Lemma 4 (`lemma4_hoeffding_concentration`): Hoeffding concentration on `E_1, E_2, E_3`
  yielding the explicit tail bound `B_lab(n, q)`
- Lemma 5 (`lemma5_uniform_collision_bound`): `γ(D_d(G)) ≤ 29/49 < 3/5` for `n ≥ 49, q ≥ 2`
- Lemma 6 (`lemma6_sharp_threshold`): `C(n + 1, 2) * (3/5)^{c_0(n, q)} < 1` for `n ≥ 74, q ≥ 2`
-/

namespace CrawfordKahrlGedeon

open Finset

/-! ### Self-Contained Bernoulli-MGF Hoeffding Tail Inequalities -/

/-- Hoeffding's Lemma for a Bernoulli(`θ`) random variable:
`1 - θ + θ * exp s ≤ exp (θ * s + s^2 / 8)` for all `θ ∈ [0, 1]` and `s ∈ ℝ`. -/
theorem bernoulli_mgf_le (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (s : ℝ) :
    1 - θ + θ * Real.exp s ≤ Real.exp (θ * s + s ^ 2 / 8) := by
  by_cases hθ0 : θ = 0
  · subst hθ0
    simp only [sub_zero, zero_mul, add_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  by_cases hθ1 : θ = 1
  · subst hθ1
    simp only [sub_self, one_mul, zero_add]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg s])
  have hθ_pos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne h1 hθ1)
  have hden_pos : ∀ x : ℝ, 0 < 1 - θ + θ * Real.exp x := fun x =>
    add_pos h1θ_pos (mul_pos hθ_pos (Real.exp_pos x))
  let g : ℝ → ℝ := fun x => Real.log (1 - θ + θ * Real.exp x) - θ * x - x ^ 2 / 8
  let g' : ℝ → ℝ := fun x => (θ * Real.exp x) / (1 - θ + θ * Real.exp x) - θ - x / 4
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hnum : HasDerivAt (fun t => 1 - θ + θ * Real.exp t) (θ * Real.exp x) x := by
      have h := (Real.hasDerivAt_exp x).const_mul θ
      simpa using h.const_add (1 - θ)
    have hlog : HasDerivAt (fun t => Real.log (1 - θ + θ * Real.exp t))
        ((θ * Real.exp x) / (1 - θ + θ * Real.exp x)) x :=
      hnum.log (ne_of_gt (hden_pos x))
    have hlin : HasDerivAt (fun t => θ * t) θ x := by
      simpa using (hasDerivAt_id x).const_mul θ
    have hquad : HasDerivAt (fun t => t ^ 2 / 8) (x / 4) x := by
      have hsq : HasDerivAt (fun t => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have heq : x / 4 = 2 * x / 8 := by ring
      rw [heq]
      exact hsq.div_const 8
    exact (hlog.sub hlin).sub hquad
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g'
      (((1 - θ) * (θ * Real.exp x)) / (1 - θ + θ * Real.exp x) ^ 2 - 1 / 4) x := by
    intro x
    have hnum : HasDerivAt (fun t => θ * Real.exp t) (θ * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul θ
    have hden : HasDerivAt (fun t => 1 - θ + θ * Real.exp t) (θ * Real.exp x) x := by
      simpa using hnum.const_add (1 - θ)
    have hq : HasDerivAt (fun t => (θ * Real.exp t) / (1 - θ + θ * Real.exp t))
        (((1 - θ) * (θ * Real.exp x)) / (1 - θ + θ * Real.exp x) ^ 2) x := by
      have heq : ((1 - θ) * (θ * Real.exp x)) / (1 - θ + θ * Real.exp x) ^ 2 =
          ((θ * Real.exp x) * (1 - θ + θ * Real.exp x) - (θ * Real.exp x) * (θ * Real.exp x)) /
            (1 - θ + θ * Real.exp x) ^ 2 := by ring
      rw [heq]
      exact hnum.div hden (ne_of_gt (hden_pos x))
    have hsub1 : HasDerivAt (fun t => (θ * Real.exp t) / (1 - θ + θ * Real.exp t) - θ)
        (((1 - θ) * (θ * Real.exp x)) / (1 - θ + θ * Real.exp x) ^ 2) x :=
      hq.sub_const θ
    have hlin : HasDerivAt (fun t => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact hsub1.sub hlin
  have hg'_anti : Antitone g' := by
    refine antitone_of_deriv_nonpos (fun x => (hg'_deriv x).differentiableAt) (fun x => ?_)
    rw [(hg'_deriv x).deriv]
    have hd : 0 < (1 - θ + θ * Real.exp x) ^ 2 := sq_pos_of_pos (hden_pos x)
    rw [sub_nonpos, div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (1 - θ - θ * Real.exp x)]
  have hg'0 : g' 0 = 0 := by
    dsimp [g']
    simp
  have hg0 : g 0 = 0 := by
    dsimp [g]
    simp
  have hgs : g s ≤ 0 := by
    rcases le_total 0 s with hs | hs
    · have hanti : AntitoneOn g (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        exact (hg'_anti hx0).trans_eq hg'0
      have := hanti (le_rfl : (0 : ℝ) ≤ 0) hs hs
      rwa [hg0] at this
    · have hmono : MonotoneOn g (Set.Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [(hg_deriv x).deriv]
        have hx0 : x ≤ 0 := le_of_lt (by simpa [interior_Iic] using hx)
        exact hg'0.symm.trans_le (hg'_anti hx0)
      have := hmono hs (le_rfl : (0 : ℝ) ≤ 0) hs
      rwa [hg0] at this
  have hlog_le : Real.log (1 - θ + θ * Real.exp s) ≤ θ * s + s ^ 2 / 8 := by
    dsimp [g] at hgs
    linarith
  calc 1 - θ + θ * Real.exp s
      = Real.exp (Real.log (1 - θ + θ * Real.exp s)) := (Real.exp_log (hden_pos s)).symm
    _ ≤ Real.exp (θ * s + s ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

/-- Upper-tail Hoeffding inequality for `Bin(N, θ)` as an exact finite sum. -/
theorem hoeffding_bin_upper (N : ℕ) (hN : 0 < N) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (N : ℝ) * θ + t ≤ (k : ℝ)),
      (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k)) ≤
    Real.exp (-2 * t ^ 2 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let s : ℝ := 4 * t / (N : ℝ)
  have hs : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hN_pos)
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  have hterm_nonneg : ∀ k : ℕ,
      0 ≤ (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k) * Real.exp (s * ((k : ℝ) - (N : ℝ) * θ - t)) := by
    intro k
    positivity
  calc (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (N : ℝ) * θ + t ≤ (k : ℝ)),
          (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k))
      ≤ ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (N : ℝ) * θ + t ≤ (k : ℝ)),
          (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k) *
            Real.exp (s * ((k : ℝ) - (N : ℝ) * θ - t)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hcond : (N : ℝ) * θ + t ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
        have hexp : 1 ≤ Real.exp (s * ((k : ℝ) - (N : ℝ) * θ - t)) :=
          Real.one_le_exp (mul_nonneg hs (by linarith))
        have hnn : 0 ≤ (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k) := by positivity
        nlinarith
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k) *
            Real.exp (s * ((k : ℝ) - (N : ℝ) * θ - t)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hterm_nonneg k
    _ = Real.exp (-s * ((N : ℝ) * θ + t)) *
          ∑ k ∈ Finset.range (N + 1),
            (θ * Real.exp s) ^ k * (1 - θ) ^ (N - k) * (N.choose k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hexp : Real.exp (s * ((k : ℝ) - (N : ℝ) * θ - t)) =
            Real.exp (-s * ((N : ℝ) * θ + t)) * (Real.exp s) ^ k := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          congr 1
          ring
        rw [hexp, mul_pow]
        ring
    _ = Real.exp (-s * ((N : ℝ) * θ + t)) * (θ * Real.exp s + (1 - θ)) ^ N := by
        rw [← add_pow (θ * Real.exp s) (1 - θ) N]
    _ ≤ Real.exp (-s * ((N : ℝ) * θ + t)) * (Real.exp (θ * s + s ^ 2 / 8)) ^ N := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        have hmgf : θ * Real.exp s + (1 - θ) ≤ Real.exp (θ * s + s ^ 2 / 8) := by
          linarith [bernoulli_mgf_le θ h0 h1 s]
        have hnn : 0 ≤ θ * Real.exp s + (1 - θ) := by positivity
        exact pow_le_pow_left₀ hnn hmgf N
    _ = Real.exp (-2 * t ^ 2 / (N : ℝ)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        dsimp [s]
        field_simp [ne_of_gt hN_pos]
        ring

/-- Lower-tail Hoeffding inequality for `Bin(N, θ)` obtained by symmetry `k ↦ N - k`. -/
theorem hoeffding_bin_lower (N : ℕ) (hN : 0 < N) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (N : ℝ) * θ - t),
      (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k)) ≤
    Real.exp (-2 * t ^ 2 / (N : ℝ)) := by
  have hrew :
      (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (N : ℝ) * θ - t),
        (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k)) =
      (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (N : ℝ) * (1 - θ) + t ≤ (k : ℝ)),
        (N.choose k : ℝ) * (1 - θ) ^ k * (1 - (1 - θ)) ^ (N - k)) := by
    refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hkN : k ≤ N := Nat.lt_succ_iff.mp hk.1
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub hkN]
      linarith
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp hj.1
      refine ⟨N - j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub hjN]
      linarith
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp hk.1
      rw [Nat.choose_symm hkN, Nat.sub_sub_self hkN, sub_sub_cancel]
      ring
  rw [hrew]
  exact hoeffding_bin_upper N hN (1 - θ) (by linarith) (by linarith) t ht

/-- Two-sided Hoeffding inequality for `Bin(N, θ)`. -/
theorem hoeffding_bin_two_sided (N : ℕ) (hN : 0 < N) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => t < |(k : ℝ) - (N : ℝ) * θ|),
      (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k)) ≤
    2 * Real.exp (-2 * t ^ 2 / (N : ℝ)) := by
  let S_hi := (Finset.range (N + 1)).filter (fun k : ℕ => (N : ℝ) * θ + t ≤ (k : ℝ))
  let S_lo := (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (N : ℝ) * θ - t)
  have hsub : (Finset.range (N + 1)).filter (fun k : ℕ => t < |(k : ℝ) - (N : ℝ) * θ|) ⊆ S_hi ∪ S_lo := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_union, S_hi, S_lo] at hk ⊢
    rcases lt_abs.mp hk.2 with h | h
    · exact Or.inl ⟨hk.1, by linarith⟩
    · exact Or.inr ⟨hk.1, by linarith⟩
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  let f : ℕ → ℝ := fun k => (N.choose k : ℝ) * θ ^ k * (1 - θ) ^ (N - k)
  have hnn : ∀ k : ℕ, 0 ≤ f k := fun k => by dsimp [f]; positivity
  have hunion : ∑ k ∈ S_hi ∪ S_lo, f k ≤ (∑ k ∈ S_hi, f k) + (∑ k ∈ S_lo, f k) := by
    have h := Finset.sum_union_inter (s₁ := S_hi) (s₂ := S_lo) (f := f)
    have hinter : 0 ≤ ∑ k ∈ S_hi ∩ S_lo, f k := Finset.sum_nonneg fun k _ => hnn k
    linarith
  calc (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => t < |(k : ℝ) - (N : ℝ) * θ|), f k)
      ≤ ∑ k ∈ S_hi ∪ S_lo, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn k
    _ ≤ (∑ k ∈ S_hi, f k) + (∑ k ∈ S_lo, f k) := hunion
    _ ≤ Real.exp (-2 * t ^ 2 / (N : ℝ)) + Real.exp (-2 * t ^ 2 / (N : ℝ)) :=
        add_le_add (hoeffding_bin_upper N hN θ h0 h1 t ht) (hoeffding_bin_lower N hN θ h0 h1 t ht)
    _ = 2 * Real.exp (-2 * t ^ 2 / (N : ℝ)) := by ring

/-! ### Exact Finite-Space Binomial Counting Bridge -/

/-- Exact uniform fraction of functions `f : ι → α` whose success count `#{i | P (f i)}`
satisfies `Q` equals the exact binomial sum over `Bin(|ι|, |{a | P a}| / |α|)`. -/
theorem card_filter_count_eq_binom {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : α → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q]
    (hT : 0 < Fintype.card α) :
    ((Finset.univ.filter fun f : ι → α => Q (Finset.univ.filter fun i => P (f i)).card).card : ℝ) /
      (Fintype.card (ι → α) : ℝ) =
    ∑ k ∈ (Finset.range (Fintype.card ι + 1)).filter Q,
      ((Fintype.card ι).choose k : ℝ) *
        (((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)) ^ k *
        (1 - ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)) ^ (Fintype.card ι - k) := by
  classical
  let N := Fintype.card ι
  let T := Fintype.card α
  let A := (Finset.univ.filter P).card
  have hAT : A ≤ T := by
    simpa [A, T] using Finset.card_le_univ (Finset.univ.filter P)
  have hcompl : (Finset.univ.filter fun a : α => ¬ P a).card = T - A := by
    have hsum : (Finset.univ.filter P).card + (Finset.univ.filter fun a : α => ¬ P a).card = T := by
      simpa [T] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) P
    omega
  -- For a fixed subset S ⊆ univ, count functions f : ι → α with {i | P (f i)} = S
  have hfiber : ∀ S : Finset ι,
      (Finset.univ.filter fun f : ι → α => (Finset.univ.filter fun i => P (f i)) = S).card =
        A ^ S.card * (T - A) ^ (N - S.card) := by
    intro S
    let e : {f : ι → α // (Finset.univ.filter fun i => P (f i)) = S} ≃
        ({i : ι // i ∈ S} → {a : α // P a}) × ({i : ι // i ∉ S} → {a : α // ¬ P a}) :=
      { toFun := fun f =>
          (fun i => ⟨f.1 i.1, by
              have hmem : i.1 ∈ Finset.univ.filter (fun j => P (f.1 j)) := by
                rw [f.2]; exact i.2
              exact (Finset.mem_filter.mp hmem).2⟩,
           fun i => ⟨f.1 i.1, by
              intro hp
              have hmem : i.1 ∈ Finset.univ.filter (fun j => P (f.1 j)) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
              rw [f.2] at hmem
              exact i.2 hmem⟩)
        invFun := fun pq =>
          ⟨fun i => if hi : i ∈ S then (pq.1 ⟨i, hi⟩).1 else (pq.2 ⟨i, hi⟩).1, by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S
            · simp [hi, (pq.1 ⟨i, hi⟩).2]
            · simp [hi, (pq.2 ⟨i, hi⟩).2]⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext i
          by_cases hi : i ∈ S <;> simp [hi]
        right_inv := fun ⟨p, q⟩ => by
          ext i <;> simp [i.2] }
    have hcard_eq : (Finset.univ.filter fun f : ι → α =>
        (Finset.univ.filter fun i => P (f i)) = S).card =
        Fintype.card {f : ι → α // (Finset.univ.filter fun i => P (f i)) = S} := by
      rw [Fintype.card_subtype]
    rw [hcard_eq, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
    have hcardS : Fintype.card {i : ι // i ∈ S} = S.card := Fintype.card_coe S
    have hcardSc : Fintype.card {i : ι // i ∉ S} = N - S.card := by
      rw [Fintype.card_subtype_compl, hcardS]
    have hcardP : Fintype.card {a : α // P a} = A := by
      rw [Fintype.card_subtype]
    have hcardnP : Fintype.card {a : α // ¬ P a} = T - A := by
      rw [Fintype.card_subtype, hcompl]
    rw [hcardS, hcardSc, hcardP, hcardnP]
  -- Partition by the exact support subset S
  have hcount :
      (Finset.univ.filter fun f : ι → α => Q (Finset.univ.filter fun i => P (f i)).card).card =
      ∑ k ∈ (Finset.range (N + 1)).filter Q, N.choose k * A ^ k * (T - A) ^ (N - k) := by
    have hpart :
        (Finset.univ.filter fun f : ι → α => Q (Finset.univ.filter fun i => P (f i)).card).card =
        ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => Q S.card),
          (Finset.univ.filter fun f : ι → α => (Finset.univ.filter fun i => P (f i)) = S).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨Finset.univ.filter (fun i => P (f i)), h, rfl⟩,
               fun ⟨S, hS, hEq⟩ => hEq ▸ hS⟩
      · intro S₁ _ S₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
        exact hne (hf1.symm.trans hf2)
    rw [hpart]
    simp_rw [hfiber]
    have hgroup :
        ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => Q S.card),
          A ^ S.card * (T - A) ^ (N - S.card) =
        ∑ k ∈ (Finset.range (N + 1)).filter Q,
          ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset ι),
            A ^ k * (T - A) ^ (N - k) := by
      have hbi : ((Finset.univ : Finset (Finset ι)).filter fun S => Q S.card) =
          ((Finset.range (N + 1)).filter Q).biUnion
            (fun k => Finset.powersetCard k (Finset.univ : Finset ι)) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro hQ
          exact ⟨S.card, ⟨Nat.lt_succ_of_le (Finset.card_le_univ S), hQ⟩, rfl⟩
        · rintro ⟨k, ⟨_, hQ⟩, hcard⟩
          rwa [hcard]
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S hS => ?_
        rw [(Finset.mem_powersetCard.mp hS).2]
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S h1 h2
        rw [Finset.mem_powersetCard] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hgroup]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    ring
  rw [hcount, Fintype.card_fun]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  push_cast [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have h1sub : (1 : ℝ) - (A : ℝ) / (T : ℝ) = ((T - A : ℕ) : ℝ) / (T : ℝ) := by
    rw [Nat.cast_sub hAT]
    field_simp [hT_ne]
  rw [h1sub, div_pow, div_pow]
  have hpow : ((T : ℝ) ^ k) * ((T : ℝ) ^ (N - k)) = (T : ℝ) ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hkN]
  field_simp [hT_ne]
  rw [← hpow]
  ring

/-! ### Lemma 1: Uniform Edge-Increment Bound -/

/-- Canonical embedding of edge slots from `Fin n` into `Fin (n + 1)` via `Fin.castSucc`. -/
def castSlot {m : GraphModel} {n : ℕ} (e : Slot m n) : Slot m (n + 1) :=
  match m with
  | .undirLoopless =>
      ⟨e.1.map Fin.castSucc, fun h => e.2 ((sym2_map_isDiag_iff (Fin.castSucc_injective n) e.1).mp h)⟩
  | .undirLooped => e.map Fin.castSucc
  | .dirLoopless => ⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.castSucc_inj.ne.mpr e.2⟩
  | .dirLooped => (e.1.castSucc, e.2.castSucc)

theorem castSlot_injective {m : GraphModel} {n : ℕ} :
    Function.Injective (castSlot (m := m) (n := n)) := by
  intro e₁ e₂ h
  cases m with
  | undirLoopless =>
    apply Subtype.ext
    exact Sym2.map.injective (Fin.castSucc_injective n) (congrArg Subtype.val h)
  | undirLooped =>
    exact Sym2.map.injective (Fin.castSucc_injective n) h
  | dirLoopless =>
    apply Subtype.ext
    have h1 := congrArg Subtype.val h
    exact Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst h1))
      (Fin.castSucc_injective n (congrArg Prod.snd h1))
  | dirLooped =>
    exact Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst h))
      (Fin.castSucc_injective n (congrArg Prod.snd h))

theorem dupVertex_castSlot {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n)
    (e : Slot m n) :
    dupVertex G d (castSlot e) = G e := by
  cases m with
  | undirLoopless =>
    change (if h : ((e.1.map Fin.castSucc).map (collapseVert d)).IsDiag then none
      else G ⟨(e.1.map Fin.castSucc).map (collapseVert d), h⟩) = G e
    have hmap : (e.1.map Fin.castSucc).map (collapseVert d) = e.1 := by
      rw [Sym2.map_map]
      have hcomp : collapseVert d ∘ Fin.castSucc = id := by
        funext i; simp
      rw [hcomp, Sym2.map_id]
      rfl
    have hnd : ¬ ((e.1.map Fin.castSucc).map (collapseVert d)).IsDiag := by
      rw [hmap]; exact e.2
    rw [dite_eq_right hnd]
    congr 1
    exact Subtype.ext hmap
  | undirLooped =>
    change G ((e.map Fin.castSucc).map (collapseVert d)) = G e
    rw [Sym2.map_map]
    have hcomp : collapseVert d ∘ Fin.castSucc = id := by
      funext i; simp
    rw [hcomp, Sym2.map_id]
    rfl
  | dirLoopless =>
    change (if h : collapseVert d e.1.1.castSucc = collapseVert d e.1.2.castSucc then none
      else G ⟨(collapseVert d e.1.1.castSucc, collapseVert d e.1.2.castSucc), h⟩) = G e
    have hnd : collapseVert d e.1.1.castSucc ≠ collapseVert d e.1.2.castSucc := by
      simpa using e.2
    rw [dite_eq_right hnd]
    congr 1
    apply Subtype.ext
    ext <;> simp
  | dirLooped =>
    change G (collapseVert d e.1.castSucc, collapseVert d e.2.castSucc) = G e
    simp

theorem card_edgeSet_le_dupVertex {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    (edgeSet G).card ≤ (edgeSet (dupVertex G d)).card := by
  have hsub : (edgeSet G).image castSlot ⊆ edgeSet (dupVertex G d) := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rw [mem_edgeSet, dupVertex_castSlot]
    exact mem_edgeSet.mp he
  calc (edgeSet G).card
      = ((edgeSet G).image castSlot).card := (Finset.card_image_of_injective _ castSlot_injective).symm
    _ ≤ (edgeSet (dupVertex G d)).card := Finset.card_le_card hsub

theorem edge_increment_le_slot_diff {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    (edgeSet (dupVertex G d)).card - (edgeSet G).card ≤
      Fintype.card (Slot m (n + 1)) - Fintype.card (Slot m n) := by
  have hsub_e : (edgeSet G).image castSlot ⊆ edgeSet (dupVertex G d) := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rw [mem_edgeSet, dupVertex_castSlot]
    exact mem_edgeSet.mp he
  have hsub_sdiff : edgeSet (dupVertex G d) \ (edgeSet G).image castSlot ⊆
      Finset.univ \ (Finset.univ : Finset (Slot m n)).image castSlot := by
    intro e' he'
    rw [Finset.mem_sdiff] at he' ⊢
    refine ⟨Finset.mem_univ _, fun himg => ?_⟩
    rcases Finset.mem_image.mp himg with ⟨e, _, rfl⟩
    apply he'.2
    refine Finset.mem_image.mpr ⟨e, ?_, rfl⟩
    rw [mem_edgeSet, ← dupVertex_castSlot G d e]
    exact mem_edgeSet.mp he'.1
  have hcard1 : (edgeSet (dupVertex G d) \ (edgeSet G).image castSlot).card =
      (edgeSet (dupVertex G d)).card - (edgeSet G).card := by
    rw [Finset.card_sdiff_of_subset hsub_e, Finset.card_image_of_injective _ castSlot_injective]
  have hcard2 : (Finset.univ \ (Finset.univ : Finset (Slot m n)).image castSlot).card =
      Fintype.card (Slot m (n + 1)) - Fintype.card (Slot m n) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ castSlot_injective, Finset.card_univ]
  rw [← hcard1, ← hcard2]
  exact Finset.card_le_card hsub_sdiff

theorem labelCount_dupVertex_le {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n)
    (a : Fin q) :
    labelCount (dupVertex G d) a ≤
      labelCount G a + ((edgeSet (dupVertex G d)).card - (edgeSet G).card) := by
  have hsub : (Finset.univ.filter fun e : Slot m (n + 1) => dupVertex G d e = some a) ⊆
      ((Finset.univ.filter fun e : Slot m n => G e = some a).image castSlot) ∪
      (edgeSet (dupVertex G d) \ (edgeSet G).image castSlot) := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    rw [Finset.mem_union]
    by_cases himg : e' ∈ (edgeSet G).image castSlot
    · left
      rcases Finset.mem_image.mp himg with ⟨e, _, rfl⟩
      rw [dupVertex_castSlot] at he'
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩
    · right
      exact Finset.mem_sdiff.mpr ⟨mem_edgeSet.mpr (by simp [he']), himg⟩
  have hsub_e : (edgeSet G).image castSlot ⊆ edgeSet (dupVertex G d) := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rw [mem_edgeSet, dupVertex_castSlot]
    exact mem_edgeSet.mp he
  calc labelCount (dupVertex G d) a
      ≤ (((Finset.univ.filter fun e : Slot m n => G e = some a).image castSlot) ∪
          (edgeSet (dupVertex G d) \ (edgeSet G).image castSlot)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ.filter fun e : Slot m n => G e = some a).image castSlot).card +
          (edgeSet (dupVertex G d) \ (edgeSet G).image castSlot).card :=
        Finset.card_union_le _ _
    _ = labelCount G a + ((edgeSet (dupVertex G d)).card - (edgeSet G).card) := by
        rw [Finset.card_image_of_injective _ castSlot_injective,
          Finset.card_sdiff_of_subset hsub_e,
          Finset.card_image_of_injective _ castSlot_injective]
        rfl

/-- **Lemma 1 (Uniform Edge-Increment Bound):**
Across all four graph models and all `n ≥ 2`, `0 ≤ Δ_d(G) / M ≤ 2 / (n - 1)`. -/
theorem lemma1_edge_increment {m : GraphModel} {n q : ℕ} (hn : 2 ≤ n)
    (G : LGraph m n q) (d : Fin n) :
    let Δ : ℝ := ((edgeSet (dupVertex G d)).card : ℝ) - ((edgeSet G).card : ℝ)
    0 ≤ Δ / (Fintype.card (Slot m n) : ℝ) ∧ Δ / (Fintype.card (Slot m n) : ℝ) ≤ 2 / ((n - 1 : ℕ) : ℝ) := by
  have hle : (edgeSet G).card ≤ (edgeSet (dupVertex G d)).card := card_edgeSet_le_dupVertex G d
  have hM_pos : (0 : ℝ) < (Fintype.card (Slot m n) : ℝ) := by
    exact_mod_cast card_slot_pos m hn
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - 1)
  have hΔ_eq : ((edgeSet (dupVertex G d)).card : ℝ) - ((edgeSet G).card : ℝ) =
      (((edgeSet (dupVertex G d)).card - (edgeSet G).card : ℕ) : ℝ) :=
    (Nat.cast_sub hle).symm
  constructor
  · rw [hΔ_eq]
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
  · rw [hΔ_eq, div_le_div_iff₀ hM_pos hn1_pos]
    have hdiff_nat : (edgeSet (dupVertex G d)).card - (edgeSet G).card ≤
        Fintype.card (Slot m (n + 1)) - Fintype.card (Slot m n) :=
      edge_increment_le_slot_diff G d
    have hdiff_real : (((edgeSet (dupVertex G d)).card - (edgeSet G).card : ℕ) : ℝ) ≤
        ((Fintype.card (Slot m (n + 1)) - Fintype.card (Slot m n) : ℕ) : ℝ) := by
      exact_mod_cast hdiff_nat
    have hgoal_nat :
        (Fintype.card (Slot m (n + 1)) - Fintype.card (Slot m n)) * (n - 1) ≤
          2 * Fintype.card (Slot m n) := by
      cases m with
      | undirLoopless =>
        rw [card_slot_undirLoopless, card_slot_undirLoopless, Nat.choose_succ_succ, Nat.choose_one_right]
        have hsub : n + n.choose 2 - n.choose 2 = n := Nat.add_sub_cancel _ _
        rw [hsub, Nat.choose_two_right]
        have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
        have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
        omega
      | undirLooped =>
        rw [card_slot_undirLooped, card_slot_undirLooped, Nat.choose_succ_succ, Nat.choose_one_right]
        have hsub : (n + 1) + (n + 1).choose 2 - (n + 1).choose 2 = n + 1 := Nat.add_sub_cancel _ _
        rw [hsub, Nat.choose_two_right, Nat.add_sub_cancel]
        have heven : 2 ∣ (n + 1) * n := by
          simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (n + 1)).two_dvd
        have h2 : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' heven
        rw [h2]
        exact Nat.mul_le_mul_left (n + 1) (Nat.sub_le n 1)
      | dirLoopless =>
        rw [card_slot_dirLoopless, card_slot_dirLoopless, Nat.add_sub_cancel]
        have hsub : (n + 1) * n - n * (n - 1) = 2 * n := by
          cases n with
          | zero => omega
          | succ k =>
            simp only [Nat.add_sub_cancel]
            have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
            omega
        rw [hsub]
        ring_nf
        exact le_rfl
      | dirLooped =>
        rw [card_slot_dirLooped, card_slot_dirLooped]
        have hsub : (n + 1) * (n + 1) - n * n = 2 * n + 1 := by
          have : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by ring
          omega
        rw [hsub]
        cases n with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          nlinarith
    have hgoal_real :
        ((Fintype.card (Slot m (n + 1)) - Fintype.card (Slot m n) : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ≤
          2 * (Fintype.card (Slot m n) : ℝ) := by
      exact_mod_cast hgoal_nat
    exact le_trans (mul_le_mul_of_nonneg_right hdiff_real (le_of_lt hn1_pos)) hgoal_real

/-! ### Concentration Parameters, Events `E_1, E_2, E_3`, and Lemma 4 -/

/-- Edge presence probability `p := q / (q + 1)` under uniform sampling on `LGraph m n q`. -/
noncomputable def p_val (q : ℕ) : ℝ :=
  (q : ℝ) / ((q + 1 : ℕ) : ℝ)

/-- Typical-graph common-neighbor threshold `c_0(n, q) := ⌊ (1/2) p^2 (n - 2) ⌋`. -/
noncomputable def c0_val (n q : ℕ) : ℕ :=
  Nat.floor ((1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 2 : ℕ) : ℝ))

/-- Event `E_1`: every distinct vertex pair has at least `c_0(n, q)` external common out-neighbors. -/
def InEventE1 {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Prop :=
  ∀ u v : Fin n, u ≠ v → c0_val n q ≤ (extCommonOutNb G u v).card

/-- Event `E_2`: every vertex has at least `c_0(n, q)` non-loop out-neighbors. -/
def InEventE2 {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Prop :=
  ∀ d : Fin n, c0_val n q ≤ (nonLoopOutNb G d).card

/-- Event `E_3`: every edge label count `N_a(G)` lies within relative tolerance `1/8` of `M/(q+1)`. -/
def InEventE3 {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Prop :=
  ∀ a : Fin q,
    |(labelCount G a : ℝ) - (Fintype.card (Slot m n) : ℝ) / ((q + 1 : ℕ) : ℝ)| ≤
      (Fintype.card (Slot m n) : ℝ) / (8 * ((q + 1 : ℕ) : ℝ))

/-- Number of labeled graphs failing `E_1 ∩ E_2 ∩ E_3`. -/
noncomputable def badEventCard (m : GraphModel) (n q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : LGraph m n q =>
    ¬ (InEventE1 G ∧ InEventE2 G ∧ InEventE3 G)).card

/-- Explicit labeled exponential tail bound `B_lab(n, q)` (Eq. (4) of the paper). -/
noncomputable def B_lab (n q : ℕ) : ℝ :=
  (n.choose 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 4 * ((n - 2 : ℕ) : ℝ)) +
  (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 1 : ℕ) : ℝ)) +
  2 * (q : ℝ) * Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2))

/-- **Lemma 4 (Hoeffding Concentration for `E_1, E_2, E_3`):**
For every `n ≥ 3`, `q ≥ 2`, and all four labeled models, `P((E_1 ∩ E_2 ∩ E_3)^c) ≤ B_lab(n, q)`. -/
theorem lemma4_hoeffding_concentration (m : GraphModel) (n q : ℕ) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    (badEventCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q := by
  classical
  have hG_pos : (0 : ℝ) < (Fintype.card (LGraph m n q) : ℝ) := by
    rw [card_LGraph]
    positivity
  have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hp_nonneg : 0 ≤ p_val q := by unfold p_val; positivity
  have hp_le_one : p_val q ≤ 1 := by
    unfold p_val
    rw [div_le_one hq1_pos]
    exact_mod_cast Nat.le_succ q
  have hp_lt_one : p_val q < 1 := by
    unfold p_val
    rw [div_lt_one hq1_pos]
    exact_mod_cast Nat.lt_succ_self q
  -- Decompose badEventCard via union bound over E_1^c, E_2^c, E_3^c
  let B1 := Finset.univ.filter fun G : LGraph m n q => ¬ InEventE1 G
  let B2 := Finset.univ.filter fun G : LGraph m n q => ¬ InEventE2 G
  let B3 := Finset.univ.filter fun G : LGraph m n q => ¬ InEventE3 G
  have hbad_le : badEventCard m n q ≤ B1.card + B2.card + B3.card := by
    have hsub : (Finset.univ.filter fun G : LGraph m n q =>
        ¬ (InEventE1 G ∧ InEventE2 G ∧ InEventE3 G)) ⊆ B1 ∪ B2 ∪ B3 := by
      intro G hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, B3] at hG ⊢
      tauto
    unfold badEventCard
    calc (Finset.univ.filter fun G : LGraph m n q =>
            ¬ (InEventE1 G ∧ InEventE2 G ∧ InEventE3 G)).card
        ≤ (B1 ∪ B2 ∪ B3).card := Finset.card_le_card hsub
      _ ≤ (B1 ∪ B2).card + B3.card := Finset.card_union_le _ _
      _ ≤ B1.card + B2.card + B3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  -- Bound 1: P(E_1^c) ≤ C(n, 2) * exp(-(1/2) p^4 (n - 2))
  have hB1 : (B1.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤
      (n.choose 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 4 * ((n - 2 : ℕ) : ℝ)) := by
    let Pairs := {e : Sym2 (Fin n) // ¬ e.IsDiag}
    let badPairPred : LGraph m n q → Pairs → Prop := fun G e =>
      Sym2.lift ⟨fun u v => (extCommonOutNb G u v).card < c0_val n q,
        fun u v => propext (by
          dsimp only
          have hsym : extCommonOutNb G u v = extCommonOutNb G v u := by
            ext k; simp only [mem_extCommonOutNb]; tauto
          rw [hsym])⟩ e.1
    have hB1_union : B1 ⊆ (Finset.univ : Finset Pairs).biUnion (fun e =>
        Finset.univ.filter fun G : LGraph m n q => badPairPred G e) := by
      intro G hG
      simp only [B1, InEventE1, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_le] at hG
      rcases hG with ⟨u, v, huv, hlt⟩
      refine Finset.mem_biUnion.mpr ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, Finset.mem_univ _, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [badPairPred] using hlt⟩
    have hper_pair : ∀ u v : Fin n, u ≠ v →
        ((Finset.univ.filter fun G : LGraph m n q => (extCommonOutNb G u v).card < c0_val n q).card : ℝ) /
          (Fintype.card (LGraph m n q) : ℝ) ≤
        Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 4 * ((n - 2 : ℕ) : ℝ)) := by
      intro u v huv
      let K := {k : Fin n // k ≠ u ∧ k ≠ v}
      let f := extPairSlot m u v
      have hf_inj : Function.Injective f := extPairSlot_injective m huv
      let Rest := {s : Slot m n // s ∉ Set.range f}
      let eDom : (K × Bool) ⊕ Rest ≃ Slot m n :=
        ((Equiv.ofInjective f hf_inj).sumCongr (Equiv.refl Rest)).trans
          (Equiv.sumCompl (· ∈ Set.range f))
      let α := Option (Fin q) × Option (Fin q)
      let eKB : (K × Bool → Option (Fin q)) ≃ (K → α) :=
        { toFun := fun g k => (g (k, false), g (k, true))
          invFun := fun p kb => if kb.2 then (p kb.1).2 else (p kb.1).1
          left_inv := fun g => by funext ⟨k, b⟩; cases b <;> rfl
          right_inv := fun p => by funext k; rfl }
      let eG : LGraph m n q ≃ (K → α) × (Rest → Option (Fin q)) :=
        (Equiv.arrowCongr eDom (Equiv.refl (Option (Fin q)))).symm.trans
          ((Equiv.sumArrowEquivProdArrow (K × Bool) Rest (Option (Fin q))).trans
            (Equiv.prodCongr eKB (Equiv.refl (Rest → Option (Fin q)))))
      let P : α → Prop := fun xy => xy.1.isSome ∧ xy.2.isSome
      have heG_eval : ∀ (G : LGraph m n q) (k : K),
          (eG G).1 k = (G (outSlot m u k.1 k.2.1.symm), G (outSlot m v k.1 k.2.2.symm)) := by
        intro G ⟨k, hku, hkv⟩
        rfl
      have hcard_eq : ∀ G : LGraph m n q,
          (extCommonOutNb G u v).card = (Finset.univ.filter fun k : K => P ((eG G).1 k)).card := by
        intro G
        refine Finset.card_bij (fun k hk => ⟨k, (mem_extCommonOutNb.mp hk).2.2⟩) ?_ ?_ ?_
        · intro k hk
          rcases mem_extCommonOutNb.mp hk with ⟨hku, hkv, hne_u, hne_v⟩
          rcases mem_nonLoopOutNb.mp hku with ⟨_, hsu⟩
          rcases mem_nonLoopOutNb.mp hkv with ⟨_, hsv⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [heG_eval G ⟨k, ⟨hne_u, hne_v⟩⟩]
          exact ⟨hsu, hsv⟩
        · intro k₁ _ k₂ _ heq; exact congrArg Subtype.val heq
        · intro k hk
          have hPk := (Finset.mem_filter.mp hk).2
          rw [heG_eval G k] at hPk
          rcases hPk with ⟨hsu, hsv⟩
          refine ⟨k.1, mem_extCommonOutNb.mpr ⟨?_, ?_, k.2.1, k.2.2⟩, rfl⟩
          · exact mem_nonLoopOutNb.mpr ⟨k.2.1.symm, hsu⟩
          · exact mem_nonLoopOutNb.mpr ⟨k.2.2.symm, hsv⟩
      have hcard_filter :
          (Finset.univ.filter fun G : LGraph m n q => (extCommonOutNb G u v).card < c0_val n q).card =
          (Finset.univ.filter fun h : K → α =>
            (Finset.univ.filter fun k : K => P (h k)).card < c0_val n q).card *
          Fintype.card (Rest → Option (Fin q)) := by
        let eF : {G : LGraph m n q // (extCommonOutNb G u v).card < c0_val n q} ≃
            {h : K → α // (Finset.univ.filter fun k : K => P (h k)).card < c0_val n q} ×
            (Rest → Option (Fin q)) :=
          { toFun := fun G => (⟨(eG G.1).1, by rw [← hcard_eq G.1]; exact G.2⟩, (eG G.1).2)
            invFun := fun hr => ⟨eG.symm (hr.1.1, hr.2), by
              rw [hcard_eq]
              simpa using hr.1.2⟩
            left_inv := fun G => Subtype.ext (eG.symm_apply_apply G.1)
            right_inv := fun ⟨⟨h, hh⟩, r⟩ => by
              ext <;> simp }
        rw [← Fintype.card_subtype, Fintype.card_congr eF, Fintype.card_prod, Fintype.card_subtype]
      have hcard_tot : Fintype.card (LGraph m n q) =
          Fintype.card (K → α) * Fintype.card (Rest → Option (Fin q)) := by
        rw [Fintype.card_congr eG, Fintype.card_prod]
      have hrest_pos : (0 : ℝ) < (Fintype.card (Rest → Option (Fin q)) : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
        positivity
      have hratio :
          ((Finset.univ.filter fun G : LGraph m n q =>
            (extCommonOutNb G u v).card < c0_val n q).card : ℝ) /
            (Fintype.card (LGraph m n q) : ℝ) =
          ((Finset.univ.filter fun h : K → α =>
            (Finset.univ.filter fun k : K => P (h k)).card < c0_val n q).card : ℝ) /
            (Fintype.card (K → α) : ℝ) := by
        rw [hcard_filter, hcard_tot]
        push_cast
        exact mul_div_mul_right _ _ (ne_of_gt hrest_pos)
      rw [hratio]
      have hα_pos : 0 < Fintype.card α := by
        dsimp [α]
        rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
        positivity
      rw [card_filter_count_eq_binom P (fun k => k < c0_val n q) hα_pos]
      -- Compute |K| = n - 2 and |{P}| / |α| = (p_val q)^2
      have hK_card : Fintype.card K = n - 2 := by
        have hK_eq : (Finset.univ.filter fun k : Fin n => k ≠ u ∧ k ≠ v) =
            (Finset.univ : Finset (Fin n)) \ {u, v} := by
          ext k; simp
        rw [Fintype.card_subtype, hK_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]
      have hP_ratio : ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) = (p_val q) ^ 2 := by
        have hP_card : (Finset.univ.filter P).card = q * q := by
          let e : Fin q × Fin q ≃ {xy : α // P xy} :=
            { toFun := fun ab => ⟨(some ab.1, some ab.2), ⟨rfl, rfl⟩⟩
              invFun := fun xy => (Option.get xy.1.1 xy.2.1, Option.get xy.1.2 xy.2.2)
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨⟨x, y⟩, hx, hy⟩ => by
                cases x with
                | none => cases hx
                | some a =>
                  cases y with
                  | none => cases hy
                  | some b => rfl }
          rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
        have hα_card : Fintype.card α = (q + 1) * (q + 1) := by
          dsimp [α]; rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
        rw [hP_card, hα_card]
        unfold p_val
        push_cast
        rw [div_pow]
        ring
      rw [hK_card, hP_ratio]
      -- Subset into the Hoeffding lower tail k ≤ (n - 2) * p^2 - (1/2) * p^2 * (n - 2)
      let θ := (p_val q) ^ 2
      let t := (1 / 2 : ℝ) * θ * ((n - 2 : ℕ) : ℝ)
      have hsub_k : (Finset.range (n - 2 + 1)).filter (fun k : ℕ => k < c0_val n q) ⊆
          (Finset.range (n - 2 + 1)).filter (fun k : ℕ => (k : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * θ - t) := by
        intro k hk
        simp only [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, ?_⟩
        have hkc0 : (k : ℝ) ≤ (c0_val n q : ℝ) := by exact_mod_cast le_of_lt hk.2
        have hc0_le : (c0_val n q : ℝ) ≤ (1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 2 : ℕ) : ℝ) :=
          Nat.floor_le (by positivity)
        dsimp [θ, t]
        linarith
      have hθ0 : 0 ≤ θ := sq_nonneg _
      have hθ1 : θ ≤ 1 := by nlinarith
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      calc (∑ k ∈ (Finset.range (n - 2 + 1)).filter (fun k : ℕ => k < c0_val n q),
              ((n - 2).choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - 2 - k))
          ≤ ∑ k ∈ (Finset.range (n - 2 + 1)).filter (fun k : ℕ => (k : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * θ - t),
              ((n - 2).choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - 2 - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun k _ _ => by
              have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
              positivity
        _ ≤ Real.exp (-2 * t ^ 2 / ((n - 2 : ℕ) : ℝ)) :=
            hoeffding_bin_lower (n - 2) (by omega) θ hθ0 hθ1 t ht0
        _ = Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 4 * ((n - 2 : ℕ) : ℝ)) := by
            congr 1
            have hn2_ne : (((n - 2 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (by omega : n - 2 ≠ 0)
            dsimp [t, θ]
            field_simp [hn2_ne]
    have hcard_B1 : (B1.card : ℝ) ≤
        ∑ e : Pairs, ((Finset.univ.filter fun G : LGraph m n q => badPairPred G e).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hB1_union) Finset.card_biUnion_le
    calc (B1.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ)
        ≤ (∑ e : Pairs, ((Finset.univ.filter fun G : LGraph m n q => badPairPred G e).card : ℝ)) /
            (Fintype.card (LGraph m n q) : ℝ) :=
          div_le_div_of_nonneg_right hcard_B1 (le_of_lt hG_pos)
      _ = ∑ e : Pairs, ((Finset.univ.filter fun G : LGraph m n q => badPairPred G e).card : ℝ) /
            (Fintype.card (LGraph m n q) : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _e : Pairs, Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 4 * ((n - 2 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
            have hfilt : (Finset.univ.filter fun G : LGraph m n q =>
                badPairPred G ⟨s(u, v), hs⟩) =
                (Finset.univ.filter fun G : LGraph m n q =>
                  (extCommonOutNb G u v).card < c0_val n q) := by
              ext G
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, badPairPred]
              rfl
            rw [hfilt]
            exact hper_pair u v huv
      _ = (n.choose 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 4 * ((n - 2 : ℕ) : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pairs,
            Sym2.card_subtype_not_diag, Fintype.card_fin]
  -- Bound 2: P(E_2^c) ≤ n * exp(-(1/2) p^2 (n - 1))
  have hB2 : (B2.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤
      (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by
    have hB2_union : B2 ⊆ (Finset.univ : Finset (Fin n)).biUnion (fun d =>
        Finset.univ.filter fun G : LGraph m n q => (nonLoopOutNb G d).card < c0_val n q) := by
      intro G hG
      simp only [B2, InEventE2, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_le] at hG
      rcases hG with ⟨d, hlt⟩
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    have hper_vtx : ∀ d : Fin n,
        ((Finset.univ.filter fun G : LGraph m n q => (nonLoopOutNb G d).card < c0_val n q).card : ℝ) /
          (Fintype.card (LGraph m n q) : ℝ) ≤
        Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by
      intro d
      let K := {k : Fin n // d ≠ k}
      let f : K → Slot m n := fun k => outSlot m d k.1 k.2
      have hf_inj : Function.Injective f := by
        rintro ⟨k₁, h1⟩ ⟨k₂, h2⟩ heq
        cases m with
        | undirLoopless =>
          simp only [f, outSlot, Subtype.mk.injEq, Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨hdk2, _⟩
          · rfl
          · exact absurd hdk2 h2
        | undirLooped =>
          simp only [f, outSlot, Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨hdk2, _⟩
          · rfl
          · exact absurd hdk2 h2
        | dirLoopless =>
          simp only [f, outSlot, Subtype.mk.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl⟩; rfl
        | dirLooped =>
          simp only [f, outSlot, Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl⟩; rfl
      let Rest := {s : Slot m n // s ∉ Set.range f}
      let eDom : K ⊕ Rest ≃ Slot m n :=
        ((Equiv.ofInjective f hf_inj).sumCongr (Equiv.refl Rest)).trans
          (Equiv.sumCompl (· ∈ Set.range f))
      let eG : LGraph m n q ≃ (K → Option (Fin q)) × (Rest → Option (Fin q)) :=
        (Equiv.arrowCongr eDom (Equiv.refl (Option (Fin q)))).symm.trans
          (Equiv.sumArrowEquivProdArrow K Rest (Option (Fin q)))
      let P : Option (Fin q) → Prop := fun x => x.isSome
      have hcard_eq : ∀ G : LGraph m n q,
          (nonLoopOutNb G d).card = (Finset.univ.filter fun k : K => P ((eG G).1 k)).card := by
        intro G
        refine Finset.card_bij (fun k hk => ⟨k, ne_of_mem_nonLoopOutNb hk⟩) ?_ ?_ ?_
        · intro k hk
          rcases mem_nonLoopOutNb.mp hk with ⟨_, hs⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        · intro k₁ _ k₂ _ heq; exact congrArg Subtype.val heq
        · intro k hk
          have hs : (G (outSlot m d k.1 k.2)).isSome := (Finset.mem_filter.mp hk).2
          exact ⟨k.1, mem_nonLoopOutNb.mpr ⟨k.2, hs⟩, rfl⟩
      have hcard_filter :
          (Finset.univ.filter fun G : LGraph m n q => (nonLoopOutNb G d).card < c0_val n q).card =
          (Finset.univ.filter fun h : K → Option (Fin q) =>
            (Finset.univ.filter fun k : K => P (h k)).card < c0_val n q).card *
          Fintype.card (Rest → Option (Fin q)) := by
        let eF : {G : LGraph m n q // (nonLoopOutNb G d).card < c0_val n q} ≃
            {h : K → Option (Fin q) // (Finset.univ.filter fun k : K => P (h k)).card < c0_val n q} ×
            (Rest → Option (Fin q)) :=
          { toFun := fun G => (⟨(eG G.1).1, by rw [← hcard_eq G.1]; exact G.2⟩, (eG G.1).2)
            invFun := fun hr => ⟨eG.symm (hr.1.1, hr.2), by rw [hcard_eq]; simpa using hr.1.2⟩
            left_inv := fun G => Subtype.ext (eG.symm_apply_apply G.1)
            right_inv := fun ⟨⟨h, hh⟩, r⟩ => by ext <;> simp }
        rw [← Fintype.card_subtype, Fintype.card_congr eF, Fintype.card_prod, Fintype.card_subtype]
      have hcard_tot : Fintype.card (LGraph m n q) =
          Fintype.card (K → Option (Fin q)) * Fintype.card (Rest → Option (Fin q)) := by
        rw [Fintype.card_congr eG, Fintype.card_prod]
      have hrest_pos : (0 : ℝ) < (Fintype.card (Rest → Option (Fin q)) : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
        positivity
      have hratio :
          ((Finset.univ.filter fun G : LGraph m n q =>
            (nonLoopOutNb G d).card < c0_val n q).card : ℝ) /
            (Fintype.card (LGraph m n q) : ℝ) =
          ((Finset.univ.filter fun h : K → Option (Fin q) =>
            (Finset.univ.filter fun k : K => P (h k)).card < c0_val n q).card : ℝ) /
            (Fintype.card (K → Option (Fin q)) : ℝ) := by
        rw [hcard_filter, hcard_tot]
        push_cast
        exact mul_div_mul_right _ _ (ne_of_gt hrest_pos)
      rw [hratio]
      have hα_pos : 0 < Fintype.card (Option (Fin q)) := by
        rw [Fintype.card_option, Fintype.card_fin]; positivity
      rw [card_filter_count_eq_binom P (fun k => k < c0_val n q) hα_pos]
      have hK_card : Fintype.card K = n - 1 := by
        have hK_eq : (Finset.univ.filter fun k : Fin n => d ≠ k) =
            (Finset.univ : Finset (Fin n)) \ {d} := by
          ext k; simp [ne_comm]
        rw [Fintype.card_subtype, hK_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
      have hP_ratio : ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Option (Fin q)) : ℝ) =
          p_val q := by
        have his : (Finset.univ.filter P).card = q := by
          let e : Fin q ≃ {x : Option (Fin q) // x.isSome} :=
            { toFun := fun a => ⟨some a, rfl⟩
              invFun := fun x => Option.get x.1 x.2
              left_inv := fun _ => rfl
              right_inv := fun ⟨x, hx⟩ => by cases x with | none => cases hx | some a => rfl }
          rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
        rw [his, Fintype.card_option, Fintype.card_fin]
        rfl
      rw [hK_card, hP_ratio]
      let t := (1 / 2 : ℝ) * p_val q * ((n - 1 : ℕ) : ℝ)
      have hsub_k : (Finset.range (n - 1 + 1)).filter (fun k : ℕ => k < c0_val n q) ⊆
          (Finset.range (n - 1 + 1)).filter (fun k : ℕ => (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p_val q - t) := by
        intro k hk
        simp only [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, ?_⟩
        have hkc0 : (k : ℝ) ≤ (c0_val n q : ℝ) := by exact_mod_cast le_of_lt hk.2
        have hc0_le : (c0_val n q : ℝ) ≤ (1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 2 : ℕ) : ℝ) :=
          Nat.floor_le (by positivity)
        have hn21 : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n - 1)
        have hp2 : (p_val q) ^ 2 ≤ p_val q := by nlinarith
        dsimp [t]
        nlinarith
      calc (∑ k ∈ (Finset.range (n - 1 + 1)).filter (fun k : ℕ => k < c0_val n q),
              ((n - 1).choose k : ℝ) * (p_val q) ^ k * (1 - p_val q) ^ (n - 1 - k))
          ≤ ∑ k ∈ (Finset.range (n - 1 + 1)).filter
                (fun k : ℕ => (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p_val q - t),
              ((n - 1).choose k : ℝ) * (p_val q) ^ k * (1 - p_val q) ^ (n - 1 - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun k _ _ => by
              have : 0 ≤ 1 - p_val q := sub_nonneg.mpr hp_le_one
              positivity
        _ ≤ Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)) :=
            hoeffding_bin_lower (n - 1) (by omega) (p_val q) hp_nonneg hp_le_one t
              (by dsimp [t]; positivity)
        _ = Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by
            congr 1
            have hn1_ne : (((n - 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
            dsimp [t]
            field_simp [hn1_ne]
    have hcard_B2 : (B2.card : ℝ) ≤
        ∑ d : Fin n, ((Finset.univ.filter fun G : LGraph m n q =>
          (nonLoopOutNb G d).card < c0_val n q).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hB2_union) Finset.card_biUnion_le
    calc (B2.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ)
        ≤ (∑ d : Fin n, ((Finset.univ.filter fun G : LGraph m n q =>
            (nonLoopOutNb G d).card < c0_val n q).card : ℝ)) / (Fintype.card (LGraph m n q) : ℝ) :=
          div_le_div_of_nonneg_right hcard_B2 (le_of_lt hG_pos)
      _ = ∑ d : Fin n, ((Finset.univ.filter fun G : LGraph m n q =>
            (nonLoopOutNb G d).card < c0_val n q).card : ℝ) / (Fintype.card (LGraph m n q) : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _d : Fin n, Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun d _ => hper_vtx d
      _ = (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p_val q) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by
          simp
  -- Bound 3: P(E_3^c) ≤ 2 * q * exp(-n(n - 1) / (64 (q + 1)^2))
  have hB3 : (B3.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤
      2 * (q : ℝ) * Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by
    let M := Fintype.card (Slot m n)
    have hM_pos : 0 < M := card_slot_pos m (by omega)
    have hB3_union : B3 ⊆ (Finset.univ : Finset (Fin q)).biUnion (fun a =>
        Finset.univ.filter fun G : LGraph m n q =>
          (M : ℝ) / (8 * ((q + 1 : ℕ) : ℝ)) <
            |(labelCount G a : ℝ) - (M : ℝ) / ((q + 1 : ℕ) : ℝ)|) := by
      intro G hG
      simp only [B3, InEventE3, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_le] at hG
      rcases hG with ⟨a, hlt⟩
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    have hper_lbl : ∀ a : Fin q,
        ((Finset.univ.filter fun G : LGraph m n q =>
          (M : ℝ) / (8 * ((q + 1 : ℕ) : ℝ)) <
            |(labelCount G a : ℝ) - (M : ℝ) / ((q + 1 : ℕ) : ℝ)|).card : ℝ) /
          (Fintype.card (LGraph m n q) : ℝ) ≤
        2 * Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by
      intro a
      let P : Option (Fin q) → Prop := fun x => x = some a
      let θ : ℝ := 1 / ((q + 1 : ℕ) : ℝ)
      let t : ℝ := (M : ℝ) / (8 * ((q + 1 : ℕ) : ℝ))
      have hα_pos : 0 < Fintype.card (Option (Fin q)) := by
        rw [Fintype.card_option, Fintype.card_fin]; positivity
      have hP_ratio : ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Option (Fin q)) : ℝ) = θ := by
        have hP_card : (Finset.univ.filter P).card = 1 := by
          have : Finset.univ.filter P = {some a} := by
            ext x; simp [P]
          rw [this, Finset.card_singleton]
        rw [hP_card, Fintype.card_option, Fintype.card_fin]
        simp [θ]
      have hrew := card_filter_count_eq_binom (ι := Slot m n) (α := Option (Fin q)) P
        (fun k => t < |(k : ℝ) - (M : ℝ) * θ|) hα_pos
      have heq_filter :
          (Finset.univ.filter fun G : LGraph m n q =>
            t < |(labelCount G a : ℝ) - (M : ℝ) / ((q + 1 : ℕ) : ℝ)|) =
          (Finset.univ.filter fun G : LGraph m n q =>
            t < |((Finset.univ.filter fun e : Slot m n => P (G e)).card : ℝ) - (M : ℝ) * θ|) := by
        ext G
        simp [labelCount, P, θ, div_eq_mul_inv]
      rw [heq_filter, hrew, hP_ratio]
      have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
      have hθ1 : θ ≤ 1 := by
        dsimp [θ]
        rw [div_le_one hq1_pos]
        exact_mod_cast (by omega : 1 ≤ q + 1)
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      calc (∑ k ∈ (Finset.range (M + 1)).filter (fun k : ℕ => t < |(k : ℝ) - (M : ℝ) * θ|),
              (M.choose k : ℝ) * θ ^ k * (1 - θ) ^ (M - k))
          ≤ 2 * Real.exp (-2 * t ^ 2 / (M : ℝ)) :=
            hoeffding_bin_two_sided M hM_pos θ hθ0 hθ1 t ht0
        _ ≤ 2 * Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hM_ge : ((n * (n - 1) : ℕ) : ℝ) / 2 ≤ (M : ℝ) := by
              have h1 : n.choose 2 ≤ M := card_slot_ge_choose_two m n
              rw [Nat.choose_two_right] at h1
              have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
              have h2 : n * (n - 1) = 2 * (n * (n - 1) / 2) := (Nat.mul_div_cancel' heven).symm
              have h3 : n * (n - 1) ≤ 2 * M := by omega
              have h3r : ((n * (n - 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h3
              linarith
            have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM_pos)
            have hsimp : -2 * t ^ 2 / (M : ℝ) = -(M : ℝ) / (32 * ((q + 1 : ℕ) : ℝ) ^ 2) := by
              dsimp [t]
              field_simp [hM_ne, ne_of_gt hq1_pos]
              ring
            rw [hsimp]
            have hden : (0 : ℝ) < 64 * ((q + 1 : ℕ) : ℝ) ^ 2 := by positivity
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 32 * ((q + 1 : ℕ) : ℝ) ^ 2) hden]
            nlinarith [sq_pos_of_pos hq1_pos]
    have hcard_B3 : (B3.card : ℝ) ≤
        ∑ a : Fin q, ((Finset.univ.filter fun G : LGraph m n q =>
          (M : ℝ) / (8 * ((q + 1 : ℕ) : ℝ)) <
            |(labelCount G a : ℝ) - (M : ℝ) / ((q + 1 : ℕ) : ℝ)|).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hB3_union) Finset.card_biUnion_le
    calc (B3.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ)
        ≤ (∑ a : Fin q, ((Finset.univ.filter fun G : LGraph m n q =>
            (M : ℝ) / (8 * ((q + 1 : ℕ) : ℝ)) <
              |(labelCount G a : ℝ) - (M : ℝ) / ((q + 1 : ℕ) : ℝ)|).card : ℝ)) /
            (Fintype.card (LGraph m n q) : ℝ) :=
          div_le_div_of_nonneg_right hcard_B3 (le_of_lt hG_pos)
      _ = ∑ a : Fin q, ((Finset.univ.filter fun G : LGraph m n q =>
            (M : ℝ) / (8 * ((q + 1 : ℕ) : ℝ)) <
              |(labelCount G a : ℝ) - (M : ℝ) / ((q + 1 : ℕ) : ℝ)|).card : ℝ) /
            (Fintype.card (LGraph m n q) : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _a : Fin q, 2 * Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun a _ => hper_lbl a
      _ = 2 * (q : ℝ) * Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (64 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- Combine all three bounds
  have hbad_real : (badEventCard m n q : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
    exact_mod_cast hbad_le
  unfold B_lab
  calc (badEventCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ)
      ≤ ((B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ)) / (Fintype.card (LGraph m n q) : ℝ) :=
        div_le_div_of_nonneg_right hbad_real (le_of_lt hG_pos)
    _ = (B1.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ) +
        (B2.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ) +
        (B3.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ) := by
        ring
    _ ≤ _ := by linarith

/-! ### Lemma 5: Uniform Collision Bound under Vertex Duplication -/

/-- **Lemma 5 (Uniform Collision Bound under Vertex Duplication):**
For `q ≥ 2`, `n ≥ 49`, any graph `G ∈ E_3`, and any vertex `d`, `γ(D_d(G)) ≤ 29 / 49 < 3 / 5`. -/
theorem lemma5_uniform_collision_bound {m : GraphModel} {n q : ℕ} (hn : 49 ≤ n) (hq : 2 ≤ q)
    (G : LGraph m n q) (hE3 : InEventE3 G) (d : Fin n) :
    collisionProb (dupVertex G d) ≤ 29 / 49 := by
  let M : ℝ := (Fintype.card (Slot m n) : ℝ)
  have hM_pos : 0 < M := by
    dsimp [M]; exact_mod_cast card_slot_pos m (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hNa_bounds : ∀ a : Fin q,
      (7 / 8 : ℝ) * (M / ((q + 1 : ℕ) : ℝ)) ≤ (labelCount G a : ℝ) ∧
      (labelCount G a : ℝ) ≤ (9 / 8 : ℝ) * (M / ((q + 1 : ℕ) : ℝ)) := by
    intro a
    have ha := abs_le.mp (hE3 a)
    have hdiv8 : M / (8 * ((q + 1 : ℕ) : ℝ)) = (1 / 8 : ℝ) * (M / ((q + 1 : ℕ) : ℝ)) := by ring
    dsimp [M] at hdiv8 ⊢
    constructor <;> linarith
  have hE_lb : (7 / 8 : ℝ) * ((q : ℝ) * M / ((q + 1 : ℕ) : ℝ)) ≤ ((edgeSet G).card : ℝ) := by
    have hsum : ∑ a : Fin q, (7 / 8 : ℝ) * (M / ((q + 1 : ℕ) : ℝ)) ≤
        ∑ a : Fin q, (labelCount G a : ℝ) :=
      Finset.sum_le_sum fun a _ => (hNa_bounds a).1
    rw [← Nat.cast_sum, sum_labelCount] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have heq : (q : ℝ) * (7 / 8 * (M / ((q + 1 : ℕ) : ℝ))) =
        (7 / 8 : ℝ) * ((q : ℝ) * M / ((q + 1 : ℕ) : ℝ)) := by ring
    linarith
  have hE_pos : (0 : ℝ) < ((edgeSet G).card : ℝ) := by
    have : 0 < (7 / 8 : ℝ) * ((q : ℝ) * M / ((q + 1 : ℕ) : ℝ)) := by positivity
    linarith
  let G' := dupVertex G d
  have hE'_ge : ((edgeSet G).card : ℝ) ≤ ((edgeSet G').card : ℝ) := by
    exact_mod_cast card_edgeSet_le_dupVertex G d
  have hE'_pos : (0 : ℝ) < ((edgeSet G').card : ℝ) := lt_of_lt_of_le hE_pos hE'_ge
  have hE'_ne : (edgeSet G').Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hE'_pos
  have hΔ_le : ((edgeSet G').card : ℝ) - ((edgeSet G).card : ℝ) ≤ 2 * M / ((n - 1 : ℕ) : ℝ) := by
    have h1 := (lemma1_edge_increment (by omega : 2 ≤ n) G d).2
    rw [div_le_iff₀ hM_pos] at h1
    have heq : (2 / ((n - 1 : ℕ) : ℝ)) * M = 2 * M / ((n - 1 : ℕ) : ℝ) := by ring
    dsimp [M, G'] at heq ⊢
    linarith
  -- Uniform upper bound on p_{G'}(a)
  have hp_ub : ∀ a : Fin q,
      empDist G' a ≤ 9 / (7 * (q : ℝ)) + 16 * ((q + 1 : ℕ) : ℝ) / (7 * (q : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    intro a
    unfold empDist
    have hNa' : (labelCount G' a : ℝ) ≤
        (labelCount G a : ℝ) + (((edgeSet G').card : ℝ) - ((edgeSet G).card : ℝ)) := by
      have h1 : labelCount G' a ≤ labelCount G a + ((edgeSet G').card - (edgeSet G).card) :=
        labelCount_dupVertex_le G d a
      have h1r : (labelCount G' a : ℝ) ≤
          (labelCount G a : ℝ) + (((edgeSet G').card - (edgeSet G).card : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [Nat.cast_sub (card_edgeSet_le_dupVertex G d)] at h1r
      exact h1r
    have hnum_le : (labelCount G' a : ℝ) ≤
        (9 / 8 : ℝ) * (M / ((q + 1 : ℕ) : ℝ)) + 2 * M / ((n - 1 : ℕ) : ℝ) := by
      linarith [(hNa_bounds a).2, hΔ_le]
    have hden_pos : 0 < (7 / 8 : ℝ) * ((q : ℝ) * M / ((q + 1 : ℕ) : ℝ)) := by positivity
    calc (labelCount G' a : ℝ) / ((edgeSet G').card : ℝ)
        ≤ ((9 / 8 : ℝ) * (M / ((q + 1 : ℕ) : ℝ)) + 2 * M / ((n - 1 : ℕ) : ℝ)) /
            ((edgeSet G').card : ℝ) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hE'_pos)
      _ ≤ ((9 / 8 : ℝ) * (M / ((q + 1 : ℕ) : ℝ)) + 2 * M / ((n - 1 : ℕ) : ℝ)) /
            ((7 / 8 : ℝ) * ((q : ℝ) * M / ((q + 1 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos (le_trans hE_lb hE'_ge)
      _ = 9 / (7 * (q : ℝ)) + 16 * ((q + 1 : ℕ) : ℝ) / (7 * (q : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hM_pos, ne_of_gt hq_pos, ne_of_gt hq1_pos, ne_of_gt hn1_pos]
          ring
  have hn48 : (48 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 48 ≤ n - 1)
  by_cases hq2 : q = 2
  · subst hq2
    have hp0 : empDist G' 0 ≤ 5 / 7 := by
      have h := hp_ub 0
      have h2 : 16 * ((2 + 1 : ℕ) : ℝ) / (7 * (2 : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 / 14 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 14)]
        push_cast
        linarith
      norm_num at h h2 ⊢
      linarith
    have hp1 : empDist G' 1 ≤ 5 / 7 := by
      have h := hp_ub 1
      have h2 : 16 * ((2 + 1 : ℕ) : ℝ) / (7 * (2 : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 / 14 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 14)]
        push_cast
        linarith
      norm_num at h h2 ⊢
      linarith
    have hsum1 : empDist G' 0 + empDist G' 1 = 1 := by
      have h := sum_empDist G' hE'_ne
      rw [Fin.sum_univ_two] at h
      exact h
    unfold collisionProb
    rw [Fin.sum_univ_two]
    nlinarith
  · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
    have hq_rat : ((q + 1 : ℕ) : ℝ) / (q : ℝ) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 3)]
      push_cast
      linarith
    have hp_all : ∀ a : Fin q, empDist G' a ≤ 31 / 63 := by
      intro a
      have h := hp_ub a
      have hterm1 : 9 / (7 * (q : ℝ)) ≤ 3 / 7 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 7)]
        linarith
      have hterm2 : 16 * ((q + 1 : ℕ) : ℝ) / (7 * (q : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 4 / 63 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 63)]
        have hq4 : 3 * ((q + 1 : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by push_cast; linarith
        nlinarith
      linarith
    unfold collisionProb
    calc ∑ a : Fin q, (empDist G' a) ^ 2
        ≤ ∑ a : Fin q, (31 / 63 : ℝ) * empDist G' a := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hp_all a) (empDist_nonneg G' a)
      _ = (31 / 63 : ℝ) * ∑ a : Fin q, empDist G' a := (Finset.mul_sum _ _ _).symm
      _ = 31 / 63 := by rw [sum_empDist G' hE'_ne, mul_one]
      _ ≤ 29 / 49 := by norm_num

/-! ### Lemma 6: Exact Finite-`n` Threshold (`n ≥ 74`) -/

/-- Auxiliary lower-envelope exponent `c_*(n) := ⌊ (2/9)(n - 2) ⌋ = 2 * (n - 2) / 9`. -/
def c_star (n : ℕ) : ℕ :=
  2 * (n - 2) / 9

theorem c_star_le_c0_val (n q : ℕ) (hq : 2 ≤ q) :
    c_star n ≤ c0_val n q := by
  unfold c_star c0_val
  rw [Nat.le_floor_iff (by positivity)]
  have hdiv : ((2 * (n - 2) / 9 : ℕ) : ℝ) ≤ (2 / 9 : ℝ) * ((n - 2 : ℕ) : ℝ) := by
    have hmul : (2 * (n - 2) / 9) * 9 ≤ 2 * (n - 2) := Nat.div_mul_le_self _ 9
    have hmulr : ((2 * (n - 2) / 9 : ℕ) : ℝ) * 9 ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    linarith
  have hp_ge : (2 / 3 : ℝ) ≤ p_val q := by
    unfold p_val
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity)]
    push_cast
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hp2 : (4 / 9 : ℝ) ≤ (p_val q) ^ 2 := by nlinarith
  have hn2 : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem threshold_c_star (n : ℕ) (hn : 74 ≤ n) :
    ((n + 1).choose 2 : ℝ) * ((3 : ℝ) / 5) ^ (c_star n) < 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hbase : n ≤ 82
    · interval_cases n <;> norm_num [c_star, Nat.choose_two_right]
    · have hm74 : 74 ≤ n - 9 := by omega
      have hmlt : n - 9 < n := by omega
      have ihm := ih (n - 9) hmlt hm74
      let m := n - 9
      have hnm : n = m + 9 := by omega
      rw [hnm]
      have hcstar : c_star (m + 9) = c_star m + 2 := by
        unfold c_star
        have h1 : 2 * (m + 9 - 2) = 2 * (m - 2) + 9 * 2 := by omega
        rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 9)]
      rw [hcstar, pow_add]
      have hchoose_m : ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        have heven : 2 ∣ (m + 1) * m := by
          simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (m + 1)).two_dvd
        have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' heven
        have h2r : 2 * (((m + 1) * m / 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
          exact_mod_cast h2
        linarith
      have hchoose_n : ((m + 9 + 1).choose 2 : ℝ) = ((m + 10 : ℕ) : ℝ) * ((m + 9 : ℕ) : ℝ) / 2 := by
        rw [Nat.choose_two_right]
        have hsub : m + 9 + 1 - 1 = m + 9 := by omega
        rw [hsub]
        have heven : 2 ∣ (m + 9 + 1) * (m + 9) := by
          simpa [hsub] using (Nat.even_mul_pred_self (m + 9 + 1)).two_dvd
        have h2 : 2 * ((m + 9 + 1) * (m + 9) / 2) = (m + 9 + 1) * (m + 9) := Nat.mul_div_cancel' heven
        have h2r : 2 * (((m + 9 + 1) * (m + 9) / 2 : ℕ) : ℝ) =
            ((m + 10 : ℕ) : ℝ) * ((m + 9 : ℕ) : ℝ) := by
          exact_mod_cast h2
        linarith
      have hstep : ((m + 9 + 1).choose 2 : ℝ) * ((3 : ℝ) / 5) ^ 2 < ((m + 1).choose 2 : ℝ) := by
        rw [hchoose_m, hchoose_n]
        have hm_r : (74 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm74
        push_cast
        nlinarith
      have hpow_pos : 0 < ((3 : ℝ) / 5) ^ (c_star m) := by positivity
      calc ((m + 9 + 1).choose 2 : ℝ) * (((3 : ℝ) / 5) ^ (c_star m) * ((3 : ℝ) / 5) ^ 2)
          = (((m + 9 + 1).choose 2 : ℝ) * ((3 : ℝ) / 5) ^ 2) * ((3 : ℝ) / 5) ^ (c_star m) := by
              ring
        _ < ((m + 1).choose 2 : ℝ) * ((3 : ℝ) / 5) ^ (c_star m) :=
              mul_lt_mul_of_pos_right hstep hpow_pos
        _ < 1 := ihm

/-- **Lemma 6 (Explicit Finite-`n` Threshold):**
For every `q ≥ 2` and every `n ≥ 74`, `C(n + 1, 2) * (3/5)^{c_0(n, q)} < 1`. -/
theorem lemma6_sharp_threshold (n q : ℕ) (hn : 74 ≤ n) (hq : 2 ≤ q) :
    ((n + 1).choose 2 : ℝ) * ((3 : ℝ) / 5) ^ (c0_val n q) < 1 := by
  have hle : ((3 : ℝ) / 5) ^ (c0_val n q) ≤ ((3 : ℝ) / 5) ^ (c_star n) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (c_star_le_c0_val n q hq)
  calc ((n + 1).choose 2 : ℝ) * ((3 : ℝ) / 5) ^ (c0_val n q)
      ≤ ((n + 1).choose 2 : ℝ) * ((3 : ℝ) / 5) ^ (c_star n) :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    _ < 1 := threshold_c_star n hn

/-- Putting Lemmas 4, 5, 6 and Proposition 1 together: for `n ≥ 74, q ≥ 2`, every graph in
`E_1 ∩ E_2 ∩ E_3` belongs to `U_n^pt`. -/
theorem inUnPt_of_events {m : GraphModel} {n q : ℕ} (hn : 74 ≤ n) (hq : 2 ≤ q)
    {G : LGraph m n q} (hE1 : InEventE1 G) (hE2 : InEventE2 G) (hE3 : InEventE3 G) :
    inUnPt G := by
  have hc0 : 1 ≤ c0_val n q := by
    have hcs : 1 ≤ c_star n := by unfold c_star; omega
    exact le_trans hcs (c_star_le_c0_val n q hq)
  have hT3 : ∀ d : Fin n, collisionProb (dupVertex G d) ≤ 3 / 5 := by
    intro d
    calc collisionProb (dupVertex G d) ≤ 29 / 49 :=
            lemma5_uniform_collision_bound (by omega) hq G hE3 d
      _ ≤ 3 / 5 := by norm_num
  exact prop1_inUnPt (by omega) G (c0_val n q) hc0 (3 / 5) (by norm_num) (by norm_num)
    hE1 hE2 hT3 (lemma6_sharp_threshold n q hn hq)

/-- Labeled part of Theorem 2: for `n ≥ 74, q ≥ 2`,
`1 - |U_n| / |G_n| ≤ 1 - |U_n^pt| / |G_n| ≤ B_lab(n, q)`. -/
theorem labeled_quantitative_bound (m : GraphModel) (n q : ℕ) (hn : 74 ≤ n) (hq : 2 ≤ q) :
    1 - (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤
      1 - (labeledUnPtCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ∧
    1 - (labeledUnPtCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q := by
  classical
  have hG_pos : (0 : ℝ) < (Fintype.card (LGraph m n q) : ℝ) := by
    rw [card_LGraph]; positivity
  have hpt_le_un : labeledUnPtCard m n q ≤ labeledUnCard m n q := by
    unfold labeledUnPtCard labeledUnCard
    refine Finset.card_le_card fun G hG => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
    exact inUn_of_inUnPt (by omega) hG
  have hcompl_le : Fintype.card (LGraph m n q) - labeledUnPtCard m n q ≤ badEventCard m n q := by
    have hsum : labeledUnPtCard m n q +
        (Finset.univ.filter fun G : LGraph m n q => ¬ inUnPt G).card =
        Fintype.card (LGraph m n q) := by
      unfold labeledUnPtCard
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (LGraph m n q))) (fun G => inUnPt G)
    have hsub : (Finset.univ.filter fun G : LGraph m n q => ¬ inUnPt G) ⊆
        (Finset.univ.filter fun G : LGraph m n q => ¬ (InEventE1 G ∧ InEventE2 G ∧ InEventE3 G)) := by
      intro G hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
      rintro ⟨h1, h2, h3⟩
      exact hG (inUnPt_of_events hn hq h1 h2 h3)
    have hcard := Finset.card_le_card hsub
    unfold badEventCard
    omega
  constructor
  · have h : (labeledUnPtCard m n q : ℝ) ≤ (labeledUnCard m n q : ℝ) := by exact_mod_cast hpt_le_un
    have hdiv := div_le_div_of_nonneg_right h (le_of_lt hG_pos)
    linarith
  · have hle_G : labeledUnPtCard m n q ≤ Fintype.card (LGraph m n q) := by
      unfold labeledUnPtCard
      simpa using Finset.card_le_univ (Finset.univ.filter fun G : LGraph m n q => inUnPt G)
    have h1sub : 1 - (labeledUnPtCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) =
        ((Fintype.card (LGraph m n q) - labeledUnPtCard m n q : ℕ) : ℝ) /
          (Fintype.card (LGraph m n q) : ℝ) := by
      rw [Nat.cast_sub hle_G]
      field_simp [ne_of_gt hG_pos]
    rw [h1sub]
    calc ((Fintype.card (LGraph m n q) - labeledUnPtCard m n q : ℕ) : ℝ) /
            (Fintype.card (LGraph m n q) : ℝ)
        ≤ (badEventCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcompl_le) (le_of_lt hG_pos)
      _ ≤ B_lab n q := lemma4_hoeffding_concentration m n q (by omega) hq

end CrawfordKahrlGedeon
