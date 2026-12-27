module

public import RandomizedMakespan1913.Defs

@[expose] public section

namespace RandomizedMakespan1913

open scoped Classical

/-!
# Lemma 2.1: Reduction to Two Prefix Assertions

Reduces `IsCompetitive (alg1913 m hm) (1913 / 1000)` to proving two prefix
assertions on normalized job prefixes (average load `≤ 1`, strictly fewer
than `m` large jobs `p > 1/2`):
1. `min(A) < X`
2. For all `x ∈ [x_*, X]` and `y = (T - w x)/(1 - w)`, we cannot have both
   `min(A) ≥ x` and `min(B) ≥ y`.
-/

/-- Count of large jobs (`p > 1/2`) in a list `τ`. -/
noncomputable def largeCount (τ : List ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin τ.length => (1 : ℝ) / 2 < τ.get i)).card

/-- A normalized common prefix has positive jobs, average load at most `1`,
and strictly fewer than `m` large jobs (`p > 1/2`). -/
def ValidNormPrefix (m : ℕ) (τ : List ℝ) : Prop :=
  ValidJobs τ ∧ τ.sum / (m : ℝ) ≤ 1 ∧ largeCount τ < m

lemma largeCount_take_lt_of_large {σ : List ℝ} (idx : Fin σ.length)
    (hlarge : (1 : ℝ) / 2 < σ.get idx) :
    largeCount (σ.take idx.1) < largeCount σ := by
  unfold largeCount
  let f : Fin (σ.take idx.1).length ↪ Fin σ.length :=
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 (by simp [List.length_take])⟩,
     fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let S₁ := (Finset.univ.filter (fun i : Fin (σ.take idx.1).length => (1 : ℝ) / 2 < (σ.take idx.1).get i)).map f
  let S₂ := Finset.univ.filter (fun i : Fin σ.length => (1 : ℝ) / 2 < σ.get i)
  have hsub : S₁ ⊆ S₂ := by
    intro k hk
    simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨i, hi, rfl⟩
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    change (1 : ℝ) / 2 < σ[i.1]'(lt_of_lt_of_le i.2 (by simp [List.length_take]))
    simpa [List.get_eq_getElem, List.getElem_take] using hi
  have hmem : idx ∈ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlarge
  have hnmem : idx ∉ S₁ := by
    intro h
    simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with ⟨i, _, hi⟩
    have hv : i.1 = idx.1 := congrArg Fin.val hi
    have hlt : i.1 < idx.1 := lt_of_lt_of_le i.2 (by simp [List.length_take])
    omega
  have hssub : S₁ ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnmem (heq ▸ hmem)⟩
  calc (Finset.univ.filter (fun i : Fin (σ.take idx.1).length => (1 : ℝ) / 2 < (σ.take idx.1).get i)).card
      = S₁.card := (Finset.card_map f).symm
    _ < S₂.card := Finset.card_lt_card hssub

/-- If a machine has positive final load, some arrival step raised that machine to its final load. -/
lemma exists_last_step_on_machine {m : ℕ} (D : DetAlg m) (σ : List ℝ) (j : Fin m)
    (hpos : 0 < loadsOf D σ j) :
    ∃ idx : Fin σ.length,
      D.assign (σ.take idx.1) (σ.get idx) = j ∧
      loadsOf D (σ.take idx.1) j + σ.get idx = loadsOf D σ j := by
  induction σ using List.reverseRecOn with
  | nil =>
    rw [loadsOf_nil] at hpos; linarith
  | append_singleton τ p ih =>
    rw [loadsOf_append_singleton] at hpos ⊢
    by_cases h : D.assign τ p = j
    · refine ⟨⟨τ.length, by simp⟩, ?_, ?_⟩
      · simp [h]
      · simp [h]
    · rw [Function.update_of_ne (Ne.symm h)] at hpos ⊢
      obtain ⟨idx, h1, h2⟩ := ih hpos
      refine ⟨⟨idx.1, by simp [Nat.lt_succ_of_lt idx.2]⟩, ?_, ?_⟩
      · have htake : (τ ++ [p]).take idx.1 = τ.take idx.1 := List.take_append_of_le_length (le_of_lt idx.2)
        have hget : (τ ++ [p]).get ⟨idx.1, by simp [Nat.lt_succ_of_lt idx.2]⟩ = τ.get idx := by
          simp [List.get_eq_getElem, List.getElem_append_left idx.2]
        rw [htake, hget]; exact h1
      · have htake : (τ ++ [p]).take idx.1 = τ.take idx.1 := List.take_append_of_le_length (le_of_lt idx.2)
        have hget : (τ ++ [p]).get ⟨idx.1, by simp [Nat.lt_succ_of_lt idx.2]⟩ = τ.get idx := by
          simp [List.get_eq_getElem, List.getElem_append_left idx.2]
        rw [htake, hget]; exact h2

lemma exists_attaining_step {m : ℕ} (hm : 0 < m) (D : DetAlg m) {σ : List ℝ}
    (hpos : 0 < makespan hm D σ) :
    ∃ idx : Fin σ.length,
      loadsOf D (σ.take idx.1) (D.assign (σ.take idx.1) (σ.get idx)) + σ.get idx =
        makespan hm D σ := by
  obtain ⟨j, hj⟩ := exists_eq_vecMakespan hm (loadsOf D σ)
  have hj_pos : 0 < loadsOf D σ j := by rw [hj]; exact hpos
  obtain ⟨idx, h1, h2⟩ := exists_last_step_on_machine D σ j hj_pos
  refine ⟨idx, ?_⟩
  rw [h1, h2, hj]
  rfl

lemma vecMinLoad_mono_prefix {m : ℕ} (hm : 0 < m) (D : DetAlg m) {τ σ : List ℝ}
    (hpre : τ <+: σ) (hσ : ∀ p ∈ σ, (0 : ℝ) ≤ p) :
    vecMinLoad hm (loadsOf D τ) ≤ vecMinLoad hm (loadsOf D σ) := by
  refine le_vecMinLoad hm _ (fun j => ?_)
  exact (vecMinLoad_le hm _ j).trans (loadsOf_mono_prefix D hpre hσ j)

lemma vecMinLoad_le_avg {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) :
    vecMinLoad hm loads ≤ (∑ j : Fin m, loads j) / (m : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]
  calc vecMinLoad hm loads * (m : ℝ)
      = ∑ _j : Fin m, vecMinLoad hm loads := by simp [mul_comm]
    _ ≤ ∑ j : Fin m, loads j := Finset.sum_le_sum (fun j _ => vecMinLoad_le hm loads j)

/-- Sum of the largest `m - bm` loads is nondecreasing under pointwise load increase. -/
lemma topLambda_mono_of_le {m : ℕ} (bm : ℕ) (hbm : bm ≤ m) {a b : Fin m → ℝ}
    (hab : ∀ j, a j ≤ b j) :
    topLambda bm hbm a ≤ topLambda bm hbm b := by
  unfold topLambda
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  exact Finset.sum_le_sum (fun i _ => sortedLoads_mono_of_le hab _)

lemma bottom_plus_top_eq_sum {m : ℕ} (bm : ℕ) (hbm : bm ≤ m) (loads : Fin m → ℝ) :
    (∑ i : Fin bm, sortedLoads loads ⟨i.1, lt_of_lt_of_le i.2 hbm⟩) +
      (∑ i : Fin (m - bm), sortedLoads loads ⟨bm + i.1, by omega⟩) =
      ∑ j : Fin m, loads j := by
  rw [← sortedLoads_sum loads]
  have h1 : ∑ i : Fin m, sortedLoads loads i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < bm), sortedLoads loads i +
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < bm), sortedLoads loads i :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [h1]
  congr 1
  · refine Finset.sum_nbij (fun i : Fin bm => (⟨i.1, lt_of_lt_of_le i.2 hbm⟩ : Fin m))
      (fun i _ => by simp [i.2])
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · refine Finset.sum_nbij (fun i : Fin (m - bm) => (⟨bm + i.1, by omega⟩ : Fin m))
      (fun i _ => by simp)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun k hk => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    exact ⟨⟨k.1 - bm, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩

/-- Every placement in schedule `B` on a normalized input (`OPT = 1`) produces load `≤ C = 2.045`. -/
lemma schedB_makespan_le_C {m : ℕ} (hm : 10000 ≤ m) {σ : List ℝ}
    (hσ : ValidJobs σ) (hopt : OPT (m := m) (by omega) σ = 1) :
    makespan (by omega) (schedB m hm) σ ≤ C_val := by
  have hm0 : 0 < m := by omega
  have hnonneg : ∀ p ∈ σ, (0 : ℝ) ≤ p := fun p hp => le_of_lt (hσ p hp)
  have hbound : ∀ (pre : List ℝ), pre <+: σ →
      ∀ j : Fin m, loadsOf (schedB m hm) pre j ≤ C_val := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro _ j; rw [loadsOf_nil]; unfold C_val; norm_num
    | append_singleton τ p ih =>
      intro hpre j
      have hτ : τ <+: σ := List.IsPrefix.trans (List.prefix_append τ [p]) hpre
      rw [loadsOf_append_singleton]
      by_cases hj : j = (schedB m hm).assign τ p
      · subst hj
        simp only [Function.update_self]
        have hp_mem : p ∈ σ := by
          rcases hpre with ⟨suf, hsuf⟩
          rw [← hsuf]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
        have hp_le : p ≤ 1 := by rw [← hopt]; exact mem_le_OPT hm0 hnonneg hp_mem
        have hv_le : (τ.sum + p) / (m : ℝ) ≤ 1 := by
          have hsum_le : τ.sum + p ≤ σ.sum := by
            rcases hpre with ⟨suf, hsuf⟩
            rw [← hsuf, List.sum_append, List.sum_append, List.sum_singleton]
            have hsuf_nn : 0 ≤ suf.sum := List.sum_nonneg (fun x hx =>
              hnonneg x (by rw [← hsuf]; exact List.mem_append_right _ hx))
            linarith
          have havg := sum_div_le_OPT hm0 σ
          rw [hopt] at havg
          exact (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg m)).trans havg
        have hB_def : (schedB m hm).assign τ p =
            schedChoice (lm m) (two_lm_lt hm) beta_val (loadsOf (schedB m hm) τ) p
              (coupledCapB m hm
                (Function.update (loadsOf (schedA m hm) τ) ((schedA m hm).assign τ p)
                  (loadsOf (schedA m hm) τ ((schedA m hm).assign τ p) + p))
                ((τ.sum + p) / (m : ℝ))) := by
          show (coupledStep m hm (coupledState m hm τ) p).2.2 = _
          rw [coupledState_eq]
          have hA_def : (schedA m hm).assign τ p =
              schedChoice (km m) (two_km_lt hm) alpha_val (loadsOf (schedA m hm) τ) p
                (c_val * ((τ.sum + p) / (m : ℝ))) := by
            show (coupledStep m hm (coupledState m hm τ) p).2.1 = _
            rw [coupledState_eq]; rfl
          change schedChoice (lm m) (two_lm_lt hm) beta_val (loadsOf (schedB m hm) τ) p
            (coupledCapB m hm (Function.update (loadsOf (schedA m hm) τ) _ _) _) = _
          rw [← hA_def]
        rw [hB_def]
        unfold schedChoice
        split_ifs with hcond
        · have hcap_le : coupledCapB m hm
              (Function.update (loadsOf (schedA m hm) τ) ((schedA m hm).assign τ p)
                (loadsOf (schedA m hm) τ ((schedA m hm).assign τ p) + p))
              ((τ.sum + p) / (m : ℝ)) ≤ C_val * ((τ.sum + p) / (m : ℝ)) :=
            min_le_left _ _
          have hCpos : (0 : ℝ) ≤ C_val := by unfold C_val; norm_num
          have h1 : sortedLoads (loadsOf (schedB m hm) τ) ⟨lm m, by have := two_lm_lt hm; omega⟩ + p ≤ C_val :=
            hcond.2.trans (hcap_le.trans (by nlinarith))
          exact h1
        · change sortedLoads (loadsOf (schedB m hm) τ) ⟨0, by omega⟩ + p ≤ C_val
          rw [sortedLoads_zero_eq_vecMinLoad (by omega)]
          have hmin_le : vecMinLoad (by omega) (loadsOf (schedB m hm) τ) ≤ τ.sum / (m : ℝ) := by
            rw [← loadsOf_sum (schedB m hm) τ]
            exact vecMinLoad_le_avg (by omega) _
          have hτ_le : τ.sum / (m : ℝ) ≤ 1 := by
            have hp_nn : 0 ≤ p := hnonneg p hp_mem
            have : τ.sum / (m : ℝ) ≤ (τ.sum + p) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
            exact this.trans hv_le
          unfold C_val
          linarith
      · simp only [Function.update_of_ne hj]
        exact ih hτ j
  exact vecMakespan_le (by omega) _ (hbound σ (List.prefix_refl _))

/-- Lemma 2.1 (`lem:reduce`): Reduction of `1913/1000`-competitiveness of `alg1913`
to the two prefix assertions on normalized prefixes. -/
theorem lem_reduce (m : ℕ) (hm : 10000 ≤ m)
    (h1 : ∀ τ : List ℝ, ValidNormPrefix m τ →
      vecMinLoad (by omega) (loadsOf (schedA m hm) τ) < X_val)
    (h2 : ∀ τ : List ℝ, ValidNormPrefix m τ →
      ∀ x : ℝ, xMin_val ≤ x → x ≤ X_val →
        ¬ (x ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τ) ∧
           (T_val - w_val * x) / (1 - w_val) ≤ vecMinLoad (by omega) (loadsOf (schedB m hm) τ))) :
    IsCompetitive (by omega) (alg1913 m hm) (1913 / 1000) := by
  have hm0 : 0 < m := by omega
  intro σ hσ
  by_cases hnil : σ = []
  · subst hnil
    rw [expectedMakespan_alg1913, makespan_nil, makespan_nil, OPT_nil]
    ring_nf; exact le_rfl
  have hopt_pos : 0 < OPT hm0 σ := OPT_pos hm0 hσ hnil
  let s : ℝ := (OPT hm0 σ)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hopt_pos
  let σ' : List ℝ := σ.map (s * ·)
  have hσ'_valid : ValidJobs σ' := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    exact mul_pos hs_pos (hσ p hp)
  have hopt' : OPT hm0 σ' = 1 := by
    dsimp only [σ', s]
    rw [OPT_scale hm0 σ hs_pos, inv_mul_cancel₀ (ne_of_gt hopt_pos)]
  -- Suffices to prove bound on normalized sequence σ'
  suffices hnorm : expectedMakespan hm0 (alg1913 m hm) σ' ≤ 1 + T_val by
    have hscale := expectedMakespan_alg1913_scale m hm σ hs_pos
    change expectedMakespan hm0 (alg1913 m hm) σ' =
      s * expectedMakespan hm0 (alg1913 m hm) σ at hscale
    rw [hscale] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm (le_of_lt hopt_pos)
    have hcancel : OPT hm0 σ * (s * expectedMakespan hm0 (alg1913 m hm) σ) =
        expectedMakespan hm0 (alg1913 m hm) σ := by
      dsimp only [s]
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hopt_pos), one_mul]
    rw [hcancel] at hmul
    have h1913 : 1 + T_val = 1913 / 1000 := by unfold T_val; norm_num
    rw [h1913] at hmul
    linarith
  -- Now work on normalized σ' with OPT σ' = 1
  rw [expectedMakespan_alg1913]
  set MA := makespan hm0 (schedA m hm) σ'
  set MB := makespan hm0 (schedB m hm) σ'
  have hnonneg' : ∀ q ∈ σ', (0 : ℝ) ≤ q := fun q hq => le_of_lt (hσ'_valid q hq)
  have hMB_le_C : MB ≤ C_val := schedB_makespan_le_C hm hσ'_valid hopt'
  -- Case 1: MA ≤ c_val
  by_cases hMA_le : MA ≤ c_val
  · have hw_pos : (0 : ℝ) ≤ w_val := by unfold w_val; norm_num
    have h1w_pos : (0 : ℝ) ≤ 1 - w_val := by unfold w_val; norm_num
    calc w_val * MA + (1 - w_val) * MB
        ≤ w_val * c_val + (1 - w_val) * C_val := by nlinarith
      _ = 1 + T_val := by unfold w_val c_val C_val T_val; norm_num
  -- Case 2: MA > c_val
  push Not at hMA_le
  have hMA_pos : 0 < MA := lt_trans (by unfold c_val; norm_num) hMA_le
  obtain ⟨idxA, hidxA⟩ := exists_attaining_step hm0 (schedA m hm) hMA_pos
  change loadsOf (schedA m hm) (σ'.take idxA.1) ((schedA m hm).assign (σ'.take idxA.1) (σ'.get idxA)) + σ'.get idxA = MA at hidxA
  set τA := σ'.take idxA.1
  set pA := σ'.get idxA
  have hτA_pre : τA <+: σ' := List.take_prefix idxA.1 σ'
  have hpA_le_1 : pA ≤ 1 := by
    rw [← hopt']; exact mem_le_OPT hm0 hnonneg' (List.get_mem _ _)
  have hpA_pos : 0 < pA := hσ'_valid pA (List.get_mem _ _)
  -- Helper: prefix sums ≤ σ'.sum ≤ m
  have hprefix_avg : ∀ pre : List ℝ, pre <+: σ' → pre.sum / (m : ℝ) ≤ 1 := by
    intro pre hpre
    rcases hpre with ⟨suf, hsuf⟩
    have hsum_le : pre.sum ≤ σ'.sum := by
      rw [← hsuf, List.sum_append]
      have : 0 ≤ suf.sum := List.sum_nonneg (fun q hq =>
        hnonneg' q (by rw [← hsuf]; exact List.mem_append_right _ hq))
      linarith
    have havg := sum_div_le_OPT hm0 σ'
    rw [hopt'] at havg
    exact (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg m)).trans havg
  -- Show pA was placed at rank 1 (minimum load) in A
  have hA_assign_eq : (schedA m hm).assign τA pA =
      schedChoice (km m) (two_km_lt hm) alpha_val (loadsOf (schedA m hm) τA) pA
        (c_val * ((τA.sum + pA) / (m : ℝ))) := by
    show (coupledStep m hm (coupledState m hm τA) pA).2.1 = _
    rw [coupledState_eq]; rfl
  have hτApA_pre : τA ++ [pA] <+: σ' := by
    have htake : σ'.take (idxA.1 + 1) = τA ++ [pA] := by
      rw [List.take_add_one, List.getElem?_eq_getElem idxA.2]
      simp [τA, pA, List.get_eq_getElem]
    rw [← htake]; exact List.take_prefix _ _
  have hvA_le_1 : (τA.sum + pA) / (m : ℝ) ≤ 1 := by
    have := hprefix_avg (τA ++ [pA]) hτApA_pre
    simpa [List.sum_append] using this
  set x := vecMinLoad hm0 (loadsOf (schedA m hm) τA)
  have hMA_eq_xpA : x + pA = MA := by
    rw [← hidxA, hA_assign_eq]
    unfold schedChoice
    split_ifs with hcond
    · exfalso
      have hc_pos : (0 : ℝ) ≤ c_val := by unfold c_val; norm_num
      have hle : sortedLoads (loadsOf (schedA m hm) τA) ⟨km m, by have := two_km_lt hm; omega⟩ + pA ≤ c_val :=
        hcond.2.trans (by nlinarith)
      have heq : loadsOf (schedA m hm) τA
          (Tuple.sort (loadsOf (schedA m hm) τA) ⟨km m, by have := two_km_lt hm; omega⟩) + pA = MA := by
        rw [← hidxA, hA_assign_eq]; unfold schedChoice; simp only [hcond, and_self, ↓reduceIte]
      change sortedLoads (loadsOf (schedA m hm) τA) ⟨km m, by have := two_km_lt hm; omega⟩ + pA = MA at heq
      linarith
    · change x + pA = sortedLoads (loadsOf (schedA m hm) τA) ⟨0, hm0⟩ + pA
      rw [sortedLoads_zero_eq_vecMinLoad hm0]
  have hx_le_1 : x ≤ 1 := by
    have h1' : x ≤ τA.sum / (m : ℝ) := by
      rw [← loadsOf_sum (schedA m hm) τA]; exact vecMinLoad_le_avg hm0 _
    exact h1'.trans (hprefix_avg τA hτA_pre)
  have hpA_large : (1 : ℝ) / 2 < pA := by
    unfold c_val at hMA_le; linarith
  have hσ'_large_le : largeCount σ' ≤ m := by
    unfold largeCount
    have := large_jobs_card_le hm0 hσ'_valid
    simpa [hopt'] using this
  have hτA_valid : ValidNormPrefix m τA := by
    refine ⟨fun q hq => hσ'_valid q (hτA_pre.subset hq), hprefix_avg τA hτA_pre, ?_⟩
    exact lt_of_lt_of_le (largeCount_take_lt_of_large idxA hpA_large) hσ'_large_le
  have hx_lt_X : x < X_val := h1 τA hτA_valid
  have hMA_le_1x : MA ≤ 1 + x := by linarith
  -- Now split on MB
  by_cases hMB_le_D : MB ≤ D_val
  · have hw_pos : (0 : ℝ) < w_val := by unfold w_val; norm_num
    have h1w_pos : (0 : ℝ) < 1 - w_val := by unfold w_val; norm_num
    calc w_val * MA + (1 - w_val) * MB
        ≤ w_val * (1 + x) + (1 - w_val) * D_val := by nlinarith
      _ ≤ w_val * (1 + X_val) + (1 - w_val) * D_val := by nlinarith
      _ = 1 + T_val := by unfold w_val X_val D_val T_val; norm_num
  push Not at hMB_le_D
  have hMB_pos : 0 < MB := lt_trans (by unfold D_val; norm_num) hMB_le_D
  obtain ⟨idxB, hidxB⟩ := exists_attaining_step hm0 (schedB m hm) hMB_pos
  change loadsOf (schedB m hm) (σ'.take idxB.1) ((schedB m hm).assign (σ'.take idxB.1) (σ'.get idxB)) + σ'.get idxB = MB at hidxB
  set τB := σ'.take idxB.1
  set pB := σ'.get idxB
  have hτB_pre : τB <+: σ' := List.take_prefix idxB.1 σ'
  have hτBpB_pre : τB ++ [pB] <+: σ' := by
    have htake : σ'.take (idxB.1 + 1) = τB ++ [pB] := by
      rw [List.take_add_one, List.getElem?_eq_getElem idxB.2]
      simp [τB, pB, List.get_eq_getElem]
    rw [← htake]; exact List.take_prefix _ _
  have hpB_le_1 : pB ≤ 1 := by
    rw [← hopt']; exact mem_le_OPT hm0 hnonneg' (List.get_mem _ _)
  have hvB_le_1 : (τB.sum + pB) / (m : ℝ) ≤ 1 := by
    have := hprefix_avg (τB ++ [pB]) hτBpB_pre
    simpa [List.sum_append] using this
  have hB_assign_eq : (schedB m hm).assign τB pB =
      schedChoice (lm m) (two_lm_lt hm) beta_val (loadsOf (schedB m hm) τB) pB
        (coupledCapB m hm (loadsOf (schedA m hm) (τB ++ [pB])) ((τB.sum + pB) / (m : ℝ))) := by
    show (coupledStep m hm (coupledState m hm τB) pB).2.2 = _
    rw [coupledState_eq, loadsOf_append_singleton]
    have hA_def : (schedA m hm).assign τB pB =
        schedChoice (km m) (two_km_lt hm) alpha_val (loadsOf (schedA m hm) τB) pB
          (c_val * ((τB.sum + pB) / (m : ℝ))) := by
      show (coupledStep m hm (coupledState m hm τB) pB).2.1 = _
      rw [coupledState_eq]; rfl
    change schedChoice (lm m) (two_lm_lt hm) beta_val (loadsOf (schedB m hm) τB) pB
      (coupledCapB m hm (Function.update (loadsOf (schedA m hm) τB) _ _) _) = _
    rw [← hA_def]
  -- Split according to whether pB was placed at rank lm+1 or rank 1 in B
  by_cases hcondB : isCritical (lm m) (two_lm_lt hm) beta_val (loadsOf (schedB m hm) τB) ∧
      sortedLoads (loadsOf (schedB m hm) τB) ⟨lm m, by have := two_lm_lt hm; omega⟩ + pB ≤
        coupledCapB m hm (loadsOf (schedA m hm) (τB ++ [pB])) ((τB.sum + pB) / (m : ℝ))
  · -- Subcase 3b: rank lm+1 placement in B -> MB ≤ capB ≤ D * λ / (1 - k * X)
    have hMB_le_capB : MB ≤
        coupledCapB m hm (loadsOf (schedA m hm) (τB ++ [pB])) ((τB.sum + pB) / (m : ℝ)) := by
      rw [← hidxB, hB_assign_eq]
      unfold schedChoice
      simp only [hcondB, and_self, ↓reduceIte]
      exact hcondB.2
    have hMB_le_max : MB ≤ max (D_val * ((τB.sum + pB) / (m : ℝ)))
        (D_val * topLambda (km m) (by have := two_km_lt hm; omega) (loadsOf (schedA m hm) (τB ++ [pB])) /
          (1 - ((km m : ℝ) / (m : ℝ)) * X_val)) :=
      hMB_le_capB.trans (min_le_right _ _)
    have hDv_lt_MB : D_val * ((τB.sum + pB) / (m : ℝ)) < MB := by
      have hD_pos : (0 : ℝ) < D_val := by unfold D_val; norm_num
      nlinarith
    have hMB_le_lam : MB ≤
        D_val * topLambda (km m) (by have := two_km_lt hm; omega) (loadsOf (schedA m hm) (τB ++ [pB])) /
          (1 - ((km m : ℝ) / (m : ℝ)) * X_val) := by
      rcases le_max_iff.mp hMB_le_max with h1' | h2'
      · linarith
      · exact h2'
    -- Bound λ(τB ++ [pB]) ≤ λ(σ') ≤ 1 - k * x
    have hlam_mono : topLambda (km m) (by have := two_km_lt hm; omega) (loadsOf (schedA m hm) (τB ++ [pB])) ≤
        topLambda (km m) (by have := two_km_lt hm; omega) (loadsOf (schedA m hm) σ') :=
      topLambda_mono_of_le (km m) _ (fun j => loadsOf_mono_prefix (schedA m hm) hτBpB_pre hnonneg' j)
    have hlam_end_le : topLambda (km m) (by have := two_km_lt hm; omega) (loadsOf (schedA m hm) σ') ≤
        1 - ((km m : ℝ) / (m : ℝ)) * x := by
      have hm_pos : (0 : ℝ) < m := by positivity
      have hsum_eq := bottom_plus_top_eq_sum (km m) (by have := two_km_lt hm; omega) (loadsOf (schedA m hm) σ')
      rw [loadsOf_sum] at hsum_eq
      have hbot_ge : (km m : ℝ) * x ≤
          ∑ i : Fin (km m), sortedLoads (loadsOf (schedA m hm) σ') ⟨i.1, by have := two_km_lt hm; omega⟩ := by
        calc (km m : ℝ) * x = ∑ _i : Fin (km m), x := by simp
          _ ≤ ∑ i : Fin (km m), sortedLoads (loadsOf (schedA m hm) σ') ⟨i.1, by have := two_km_lt hm; omega⟩ := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hx_le_min : x ≤ vecMinLoad hm0 (loadsOf (schedA m hm) σ') :=
                vecMinLoad_mono_prefix hm0 (schedA m hm) hτA_pre hnonneg'
              exact hx_le_min.trans (vecMinLoad_le hm0 _ _)
      have hσ'_sum : σ'.sum ≤ (m : ℝ) := by
        have havg := hprefix_avg σ' (List.prefix_refl _)
        exact (div_le_iff₀ hm_pos).mp havg |> fun h => by linarith
      unfold topLambda
      rw [div_le_iff₀ hm_pos]
      have hsub : (1 - (km m : ℝ) / (m : ℝ) * x) * (m : ℝ) = (m : ℝ) - (km m : ℝ) * x := by
        field_simp [ne_of_gt hm_pos]
      rw [hsub]
      linarith
    set k : ℝ := (km m : ℝ) / (m : ℝ)
    have hk_bounds := k_bounds hm
    have hden_pos : 0 < 1 - k * X_val := by
      have hk_le : k ≤ K_val := hk_bounds.2
      have hk_nn : 0 ≤ k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      unfold K_val at hk_le
      unfold X_val
      nlinarith
    have hD_pos : (0 : ℝ) < D_val := by unfold D_val; norm_num
    have hMB_le_x : MB ≤ D_val * (1 - k * x) / (1 - k * X_val) := by
      refine hMB_le_lam.trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlam_mono.trans hlam_end_le) (le_of_lt hD_pos))
        (le_of_lt hden_pos)
    -- Show w * (1 + x) + (1 - w) * D * (1 - k * x) / (1 - k * X) ≤ 1 + T_val
    have hw_pos : (0 : ℝ) < w_val := by unfold w_val; norm_num
    have h1w_pos : (0 : ℝ) < 1 - w_val := by unfold w_val; norm_num
    have hcomb : w_val * MA + (1 - w_val) * MB ≤
        w_val * (1 + x) + (1 - w_val) * (D_val * (1 - k * x) / (1 - k * X_val)) := by
      nlinarith
    refine hcomb.trans ?_
    have hdiff : (1 + T_val) - (w_val * (1 + x) + (1 - w_val) * (D_val * (1 - k * x) / (1 - k * X_val))) =
        (X_val - x) * (w_val - k * (1 + T_val - w_val)) / (1 - k * X_val) := by
      have h1wD : (1 - w_val) * D_val = 1 + T_val - w_val * (1 + X_val) := by
        unfold w_val D_val T_val X_val; norm_num
      field_simp [ne_of_gt hden_pos]
      linear_combination -(1 - k * x) * h1wD
    have hcoef_pos : 0 < w_val - k * (1 + T_val - w_val) := by
      have hk_le : k ≤ K_val := hk_bounds.2
      unfold K_val at hk_le
      unfold w_val T_val
      nlinarith
    have hnum_pos : 0 < (X_val - x) * (w_val - k * (1 + T_val - w_val)) :=
      mul_pos (by linarith) hcoef_pos
    have hquot_pos : 0 < (X_val - x) * (w_val - k * (1 + T_val - w_val)) / (1 - k * X_val) :=
      div_pos hnum_pos hden_pos
    linarith
  · -- Subcase 3c: rank 1 placement in B
    set yPrec := vecMinLoad (by omega) (loadsOf (schedB m hm) τB)
    have hMB_eq_ypB : yPrec + pB = MB := by
      rw [← hidxB, hB_assign_eq]
      unfold schedChoice
      simp only [hcondB, ↓reduceIte]
      change yPrec + pB = sortedLoads (loadsOf (schedB m hm) τB) ⟨0, by omega⟩ + pB
      rw [sortedLoads_zero_eq_vecMinLoad (by omega)]
    have hyPrec_le_1 : yPrec ≤ 1 := by
      have h1' : yPrec ≤ τB.sum / (m : ℝ) := by
        rw [← loadsOf_sum (schedB m hm) τB]; exact vecMinLoad_le_avg (by omega) _
      exact h1'.trans (hprefix_avg τB hτB_pre)
    have hpB_large : (1 : ℝ) / 2 < pB := by
      unfold D_val at hMB_le_D; linarith
    have hMB_le_2 : MB ≤ 2 := by linarith
    have hMB_le_1y : MB ≤ 1 + yPrec := by linarith
    by_cases hx_small : x < xMin_val
    · have hw_pos : (0 : ℝ) < w_val := by unfold w_val; norm_num
      have h1w_pos : (0 : ℝ) < 1 - w_val := by unfold w_val; norm_num
      calc w_val * MA + (1 - w_val) * MB
          ≤ w_val * (1 + x) + (1 - w_val) * 2 := by nlinarith
        _ ≤ w_val * (1 + xMin_val) + (1 - w_val) * 2 := by nlinarith
        _ = 1 + T_val := by unfold w_val xMin_val T_val; norm_num
    · push Not at hx_small
      by_contra hgt
      push Not at hgt
      have hy_gt : (T_val - w_val * x) / (1 - w_val) < yPrec := by
        have h1w_pos : (0 : ℝ) < 1 - w_val := by unfold w_val; norm_num
        rw [div_lt_iff₀ h1w_pos]
        have h1' : w_val * (1 + x) + (1 - w_val) * (1 + yPrec) > 1 + T_val := by
          have hw_pos : (0 : ℝ) < w_val := by unfold w_val; norm_num
          nlinarith
        linarith
      -- Take the later of idxA and idxB so prefix has both min(A) ≥ x and min(B) ≥ yPrec
      let idxMax : Fin σ'.length := if idxA.1 ≤ idxB.1 then idxB else idxA
      let τMax := σ'.take idxMax.1
      have hτMax_pre : τMax <+: σ' := List.take_prefix idxMax.1 σ'
      have hidxMax_large : (1 : ℝ) / 2 < σ'.get idxMax := by
        dsimp only [idxMax]; split_ifs <;> assumption
      have hτMax_valid : ValidNormPrefix m τMax := by
        refine ⟨fun q hq => hσ'_valid q (hτMax_pre.subset hq), hprefix_avg τMax hτMax_pre, ?_⟩
        exact lt_of_lt_of_le (largeCount_take_lt_of_large idxMax hidxMax_large) hσ'_large_le
      have hτA_le_Max : τA <+: τMax := by
        have hle : idxA.1 ≤ idxMax.1 := by dsimp only [idxMax]; split_ifs <;> omega
        have : τA = τMax.take idxA.1 := by simp [τA, τMax, List.take_take, Nat.min_eq_left hle]
        rw [this]; exact List.take_prefix _ _
      have hτB_le_Max : τB <+: τMax := by
        have hle : idxB.1 ≤ idxMax.1 := by dsimp only [idxMax]; split_ifs <;> omega
        have : τB = τMax.take idxB.1 := by simp [τB, τMax, List.take_take, Nat.min_eq_left hle]
        rw [this]; exact List.take_prefix _ _
      have hminA : x ≤ vecMinLoad (by omega) (loadsOf (schedA m hm) τMax) :=
        vecMinLoad_mono_prefix (by omega) (schedA m hm) hτA_le_Max (fun q hq => hnonneg' q (hτMax_pre.subset hq))
      have hminB : (T_val - w_val * x) / (1 - w_val) ≤ vecMinLoad (by omega) (loadsOf (schedB m hm) τMax) :=
        (le_of_lt hy_gt).trans
          (vecMinLoad_mono_prefix (by omega) (schedB m hm) hτB_le_Max (fun q hq => hnonneg' q (hτMax_pre.subset hq)))
      exact h2 τMax hτMax_valid x hx_small (le_of_lt hx_lt_X) ⟨hminA, hminB⟩

end RandomizedMakespan1913
