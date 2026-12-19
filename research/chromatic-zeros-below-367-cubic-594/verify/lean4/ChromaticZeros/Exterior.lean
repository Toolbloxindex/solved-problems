module

public import ChromaticZeros.GraphPotts
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

open Finset BigOperators
open scoped Classical

section Exterior

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma edgeWeight_smul (p : V → V → ℝ) (s : ℝ) (e : Sym2 V) :
    edgeWeight (fun u v => s * p u v) e = s * edgeWeight p e := by
  induction e using Sym2.ind with
  | _ u v => simp [edgeWeight]; ring

private lemma continuous_sum_local {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s' hi ih =>
    have h1 : (fun a => ∑ j ∈ insert i s', f j a) = fun a => f i a + ∑ j ∈ s', f j a := by
      funext a; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s')).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma continuous_prod_local {α β : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] {ι : Type*} (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∏ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s' hi ih =>
    have h1 : (fun a => ∏ j ∈ insert i s', f j a) = fun a => f i a * ∏ j ∈ s', f j a := by
      funext a; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s')).mul (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

omit [DecidableEq V] in
private lemma continuous_pottsZ_scaled (G : SimpleGraph V) (p : V → V → ℝ) :
    Continuous (fun sq : ℝ × ℂ => pottsZ G (fun u v => sq.1 * p u v) sq.2) := by
  unfold pottsZ
  apply continuous_sum_local
  intro A _
  apply Continuous.mul
  · exact continuous_snd.pow _
  · apply continuous_prod_local
    intro e _
    simp_rw [edgeWeight_smul]
    exact (Complex.continuous_ofReal.comp ((continuous_fst (Y := ℂ)).mul continuous_const)).neg

private lemma pottsZ_scaled_sub_pow (G : SimpleGraph V) (p : V → V → ℝ) (s : ℝ) (q : ℂ) :
    pottsZ G (fun u v => s * p u v) q - q ^ Fintype.card V =
      ∑ A ∈ (allEdges G).powerset.erase ∅,
        q ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
          ∏ e ∈ A, (-((s * edgeWeight p e : ℝ) : ℂ)) := by
  unfold pottsZ
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  have h0 : q ^ (Nat.card (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).ConnectedComponent) *
      ∏ e ∈ (∅ : Finset (Sym2 V)), (-(edgeWeight (fun u v => s * p u v) e : ℝ) : ℂ) =
      q ^ Fintype.card V := by
    have hz := pottsZ_zero_weights G q
    have hbot : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = ⊥ := by
      ext u v; simp
    simp only [Finset.prod_empty, mul_one, hbot]
    congr 1
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun C => C.lift id (fun u v w _ => by
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj),
      fun v => (⊥ : SimpleGraph V).connectedComponentMk v,
      fun C => C.ind (fun _ => rfl),
      fun _ => rfl⟩
  rw [h0, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [edgeWeight_smul]

private lemma card_cc_lt_of_nonempty_edges (G : SimpleGraph V) {A : Finset (Sym2 V)}
    (hA : A ∈ (allEdges G).powerset.erase ∅) :
    Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent < Fintype.card V := by
  rw [Finset.mem_erase, Finset.mem_powerset] at hA
  obtain ⟨hAne, hAsub⟩ := hA
  obtain ⟨e, heA⟩ := Finset.ne_empty_iff_nonempty.mp hAne
  have heG : e ∈ allEdges G := hAsub heA
  induction e using Sym2.ind with
  | _ u v =>
    have hadjG : G.Adj u v := by
      unfold allEdges at heG; exact SimpleGraph.mem_edgeFinset.mp heG
    have huv : u ≠ v := G.ne_of_adj hadjG
    let H := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
    let f : V → H.ConnectedComponent := fun x => H.connectedComponentMk x
    have hsurj : Function.Surjective f := fun C => C.ind (fun x => ⟨x, rfl⟩)
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hadjH : H.Adj u v := ⟨heA, huv⟩
      exact huv (hinj (SimpleGraph.ConnectedComponent.sound hadjH.reachable))
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hle : Fintype.card H.ConnectedComponent ≤ Fintype.card V :=
      Fintype.card_le_of_surjective f hsurj
    by_contra hge
    have heq : Fintype.card V = Fintype.card H.ConnectedComponent :=
      le_antisymm (not_lt.mp hge) hle
    exact hnotinj ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, heq⟩).1

private lemma exists_uniform_root_bound (G : SimpleGraph V) (p : V → V → ℝ) (ρ : ℝ) :
    ∃ M : ℝ, ρ ≤ M ∧ 1 ≤ M ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q : ℂ, M < ‖q‖ →
        pottsZ G (fun u v => s * p u v) q ≠ 0 := by
  set C : ℝ := ∑ A ∈ (allEdges G).powerset.erase ∅, ∏ e ∈ A, |edgeWeight p e|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun A _ => Finset.prod_nonneg fun e _ => abs_nonneg _
  refine ⟨max (max ρ 1) (C + 1), le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), fun s hs q hq => ?_⟩
  have hq1 : 1 ≤ ‖q‖ := le_trans (le_trans (le_max_right ρ 1) (le_max_left _ _)) hq.le
  have hqC : C + 1 < ‖q‖ := lt_of_le_of_lt (le_max_right _ _) hq
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have hE : allEdges G = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
    have h1 := pottsZ_scaled_sub_pow G p s q
    rw [hE, Finset.powerset_empty, Finset.erase_singleton, Finset.sum_empty, hV, pow_zero] at h1
    intro h0; rw [h0, zero_sub] at h1; norm_num at h1
  · have hVpos : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV
    have hdiff_le : ‖pottsZ G (fun u v => s * p u v) q - q ^ Fintype.card V‖ ≤
        C * ‖q‖ ^ (Fintype.card V - 1) := by
      rw [pottsZ_scaled_sub_pow]
      calc ‖∑ A ∈ (allEdges G).powerset.erase ∅,
              q ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
                ∏ e ∈ A, (-((s * edgeWeight p e : ℝ) : ℂ))‖
          ≤ ∑ A ∈ (allEdges G).powerset.erase ∅,
              ‖q ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
                ∏ e ∈ A, (-((s * edgeWeight p e : ℝ) : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ A ∈ (allEdges G).powerset.erase ∅,
              ‖q‖ ^ (Fintype.card V - 1) * ∏ e ∈ A, |edgeWeight p e| := by
            apply Finset.sum_le_sum
            intro A hA
            rw [norm_mul, norm_pow, norm_prod]
            apply mul_le_mul
            · exact pow_le_pow_right₀ hq1 (Nat.le_sub_one_of_lt (card_cc_lt_of_nonempty_edges G hA))
            · have hprod_le : ∀ B : Finset (Sym2 V),
                  ∏ e ∈ B, ‖(-((s * edgeWeight p e : ℝ) : ℂ))‖ ≤ ∏ e ∈ B, |edgeWeight p e| := by
                intro B
                induction B using Finset.induction_on with
                | empty => simp
                | insert e B' he ih =>
                  rw [Finset.prod_insert he, Finset.prod_insert he]
                  have he_le : ‖(-((s * edgeWeight p e : ℝ) : ℂ))‖ ≤ |edgeWeight p e| := by
                    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
                    exact mul_le_of_le_one_left (abs_nonneg _) hs.2
                  exact mul_le_mul he_le ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (abs_nonneg _)
              exact hprod_le A
            · exact Finset.prod_nonneg fun _ _ => norm_nonneg _
            · positivity
        _ = C * ‖q‖ ^ (Fintype.card V - 1) := by
            rw [← Finset.mul_sum, mul_comm]
    have hlt : ‖pottsZ G (fun u v => s * p u v) q - q ^ Fintype.card V‖ < ‖q ^ Fintype.card V‖ := by
      rw [norm_pow]
      have hpow : ‖q‖ ^ Fintype.card V = ‖q‖ * ‖q‖ ^ (Fintype.card V - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hVpos]
      rw [hpow]
      have hpos : 0 < ‖q‖ ^ (Fintype.card V - 1) := by positivity
      calc ‖pottsZ G (fun u v => s * p u v) q - q ^ Fintype.card V‖
          ≤ C * ‖q‖ ^ (Fintype.card V - 1) := hdiff_le
        _ < ‖q‖ * ‖q‖ ^ (Fintype.card V - 1) := by
            exact mul_lt_mul_of_pos_right (by linarith) hpos
    intro h0
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt

/-- Elementary exterior extension for Theorem 2 (Section 6): if `Z_G(q; s * p) ≠ 0` on the
    circle `‖q‖ = ρ` for every scaling factor `s ∈ [0, 1]`, then `Z_G(q; p) ≠ 0` throughout
    the entire closed exterior `‖q‖ ≥ ρ`. Uses connectedness of `[0, 1]`, compactness, and
    the Maximum Modulus Principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`). -/
theorem exterior_zero_free (G : SimpleGraph V) (p : V → V → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hcircle : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ = ρ →
      pottsZ G (fun u v => s * p u v) q ≠ 0) :
    ∀ q : ℂ, ρ ≤ ‖q‖ → pottsZ G p q ≠ 0 := by
  let Z : ℝ → ℂ → ℂ := fun s q => pottsZ G (fun u v => s * p u v) q
  have hZ_cont : Continuous (fun sq : ℝ × ℂ => Z sq.1 sq.2) := continuous_pottsZ_scaled G p
  obtain ⟨M, hρM, _, hM⟩ := exists_uniform_root_bound G p ρ
  let S : Set (Set.Icc (0 : ℝ) 1) := { s | ∀ q : ℂ, ρ ≤ ‖q‖ → Z s.1 q ≠ 0 }
  have h0_mem : (⟨0, ⟨le_refl 0, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by
    intro q hq
    change pottsZ G (fun u v => (0 : ℝ) * p u v) q ≠ 0
    have hz : (fun u v => (0 : ℝ) * p u v) = (fun _ _ => (0 : ℝ)) := by funext u v; simp
    rw [hz, pottsZ_zero_weights]
    exact pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le hρ hq))
  -- S is open in Icc 0 1 (its complement is the continuous projection of a compact zero set)
  have hS_open : IsOpen S := by
    rw [← isClosed_compl_iff]
    let K : Set ℂ := { q : ℂ | ρ ≤ ‖q‖ ∧ ‖q‖ ≤ M }
    have hK_compact : IsCompact K := by
      refine (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset ?_ (fun q hq => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hq.2)
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    let ZeroSet : Set (Set.Icc (0 : ℝ) 1 × ℂ) :=
      { sq | sq.2 ∈ K ∧ Z sq.1.1 sq.2 = 0 }
    have hZero_compact : IsCompact ZeroSet := by
      have hprod : IsCompact (Set.univ ×ˢ K : Set (Set.Icc (0 : ℝ) 1 × ℂ)) :=
        isCompact_univ.prod hK_compact
      refine hprod.of_isClosed_subset ?_ (fun sq hsq => ⟨Set.mem_univ _, hsq.1⟩)
      have hZ_sub : Continuous (fun sq : Set.Icc (0 : ℝ) 1 × ℂ => Z sq.1.1 sq.2) :=
        hZ_cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      exact (hK_compact.isClosed.preimage continuous_snd).inter
        (isClosed_eq hZ_sub continuous_const)
    have hcompl_eq : Sᶜ = Prod.fst '' ZeroSet := by
      ext s
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, Set.mem_image, ZeroSet, K, Prod.exists]
      push Not
      constructor
      · rintro ⟨q, hqρ, hq0⟩
        have hqM : ‖q‖ ≤ M := by
          by_contra hgt
          push Not at hgt
          exact hM s.1 s.2 q hgt hq0
        exact ⟨s, q, ⟨⟨hqρ, hqM⟩, hq0⟩, rfl⟩
      · rintro ⟨s', q, ⟨⟨hqρ, _⟩, hq0⟩, rfl⟩
        exact ⟨q, hqρ, hq0⟩
    rw [hcompl_eq]
    exact (hZero_compact.image continuous_fst).isClosed
  -- S is closed in Icc 0 1 (Maximum Modulus Principle applied to `1 / Z(t, ·)` near a root of `Z(s, ·)`)
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro s hs
    by_contra hns
    simp only [S, Set.mem_ofPred_eq] at hns
    push Not at hns
    obtain ⟨q₀, hq₀ρ, hq₀_zero⟩ := hns
    have hq₀_gt : ρ < ‖q₀‖ := lt_of_le_of_ne hq₀ρ (fun h => hcircle s.1 s.2 q₀ h.symm hq₀_zero)
    -- `Z s` has only finitely many roots (monic polynomial)
    let Ps : Polynomial ℂ := fieldZPoly G (fun u v => s.1 * p u v) Finset.univ 0
    have hPs_eval : ∀ q : ℂ, Ps.eval q = Z s.1 q := fun q => by
      dsimp [Ps, Z]; rw [fieldZPoly_eval, fieldZ_univ_zero]
    have hPs_ne : Ps ≠ 0 := (fieldZPoly_univ_zero_monic G _).1.ne_zero
    have hfin_radii : Set.Finite ((fun w : ℂ => ‖w - q₀‖) '' { w : ℂ | Z s.1 w = 0 }) := by
      refine Set.Finite.image _ ?_
      refine Ps.roots.toFinset.finite_toSet.subset ?_
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPs_ne, Polynomial.IsRoot, hPs_eval]
      exact hw
    have hinf_Ioo : (Set.Ioo (0 : ℝ) (‖q₀‖ - ρ)).Infinite :=
      Set.Ioo_infinite (sub_pos.mpr hq₀_gt)
    obtain ⟨r, ⟨hr0, hrrho⟩, hr_avoid⟩ := (hinf_Ioo.sdiff hfin_radii).nonempty
    have hsphere_nz : ∀ w ∈ Metric.sphere q₀ r, Z s.1 w ≠ 0 := by
      intro w hw h0
      apply hr_avoid
      refine ⟨w, h0, ?_⟩
      simpa [Metric.mem_sphere, dist_eq_norm] using hw
    -- Minimum modulus `m > 0` of `Z s` on the compact sphere `Metric.sphere q₀ r`
    have hsphere_ne : (Metric.sphere q₀ r).Nonempty :=
      ⟨q₀ + (r : ℂ), by simp [abs_of_pos hr0]⟩
    have hcont_norm : ContinuousOn (fun w : ℂ => ‖Z s.1 w‖) (Metric.sphere q₀ r) :=
      ((hZ_cont.comp (continuous_const.prodMk continuous_id)).norm).continuousOn
    obtain ⟨w_min, hw_min_mem, hw_min_le⟩ :=
      (isCompact_sphere q₀ r).exists_isMinOn hsphere_ne hcont_norm
    set m : ℝ := ‖Z s.1 w_min‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hsphere_nz w_min hw_min_mem)
    -- Uniform approximation of `Z t` to `Z s` on `Metric.closedBall q₀ r`
    have hball_unif : ∃ δ > 0, ∀ t : ℝ, |t - s.1| < δ → ∀ w ∈ Metric.closedBall q₀ r,
        ‖Z t w - Z s.1 w‖ < m / 2 := by
      let R : ℝ := ‖q₀‖ + r + 1
      have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg q₀]
      let g : ℝ → ℝ := fun t =>
        ∑ A ∈ (allEdges G).powerset,
          R ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
          ‖(∏ e ∈ A, (-((t * edgeWeight p e : ℝ) : ℂ))) -
            (∏ e ∈ A, (-((s.1 * edgeWeight p e : ℝ) : ℂ)))‖
      have hg_cont : Continuous g := by
        apply continuous_sum_local
        intro A _
        refine continuous_const.mul (Continuous.norm ((continuous_prod_local _ _ fun e _ => ?_).sub continuous_const))
        exact (Complex.continuous_ofReal.comp (continuous_id.mul (continuous_const (y := edgeWeight p e)))).neg
      have hg_zero : g s.1 = 0 := by
        dsimp [g]; exact Finset.sum_eq_zero fun A _ => by simp
      have hnhds : g ⁻¹' Set.Iio (m / 2) ∈ nhds s.1 :=
        (isOpen_Iio.preimage hg_cont).mem_nhds (by rw [Set.mem_preimage, Set.mem_Iio, hg_zero]; linarith)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨δ, hδ0, fun t ht w hw => ?_⟩
      have hwR : ‖w‖ ≤ R := by
        have h1 : ‖w - q₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have h2 : ‖w‖ ≤ ‖q₀‖ + ‖w - q₀‖ := by
          calc ‖w‖ = ‖q₀ + (w - q₀)‖ := by ring_nf
            _ ≤ ‖q₀‖ + ‖w - q₀‖ := norm_add_le _ _
        dsimp [R]; linarith
      have hbound : ‖Z t w - Z s.1 w‖ ≤ g t := by
        dsimp [Z, pottsZ, g]
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ A ∈ (allEdges G).powerset,
                (w ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
                  ∏ e ∈ A, (-(edgeWeight (fun u v => t * p u v) e : ℝ) : ℂ) -
                 w ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
                  ∏ e ∈ A, (-(edgeWeight (fun u v => s.1 * p u v) e : ℝ) : ℂ))‖
            ≤ ∑ A ∈ (allEdges G).powerset,
                ‖w ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
                  ((∏ e ∈ A, (-((t * edgeWeight p e : ℝ) : ℂ))) -
                   (∏ e ∈ A, (-((s.1 * edgeWeight p e : ℝ) : ℂ))))‖ := by
                refine (norm_sum_le _ _).trans (le_of_eq ?_)
                refine Finset.sum_congr rfl fun A _ => ?_
                simp_rw [edgeWeight_smul, ← mul_sub]
          _ ≤ ∑ A ∈ (allEdges G).powerset,
                R ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
                ‖(∏ e ∈ A, (-((t * edgeWeight p e : ℝ) : ℂ))) -
                  (∏ e ∈ A, (-((s.1 * edgeWeight p e : ℝ) : ℂ)))‖ := by
                apply Finset.sum_le_sum
                intro A _
                rw [norm_mul, norm_pow]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg w) hwR _) (norm_nonneg _)
      have hgt : g t < m / 2 := hδ (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
      exact lt_of_le_of_lt hbound hgt
    obtain ⟨δ, hδ0, hδ⟩ := hball_unif
    obtain ⟨t, htS, hts⟩ := Metric.mem_closure_iff.mp hs δ hδ0
    have hts_abs : |t.1 - s.1| < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hts; exact hts
    -- On `Metric.closedBall q₀ r`, `Z t` is nowhere zero, so `(Z t)⁻¹` is analytic on the ball
    have hZt_nz : ∀ w ∈ Metric.closedBall q₀ r, Z t.1 w ≠ 0 := by
      intro w hw
      have h1 : ‖w - q₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have h2 : ρ ≤ ‖w‖ := by
        have htri : ‖q₀‖ ≤ ‖w‖ + ‖w - q₀‖ := by
          calc ‖q₀‖ = ‖w + (q₀ - w)‖ := by ring_nf
            _ ≤ ‖w‖ + ‖q₀ - w‖ := norm_add_le _ _
            _ = ‖w‖ + ‖w - q₀‖ := by rw [norm_sub_rev]
        linarith
      exact htS w h2
    have hZt_diff : Differentiable ℂ (Z t.1) := by
      intro w
      dsimp [Z, pottsZ]
      refine DifferentiableAt.fun_sum fun A _ => ?_
      exact (differentiableAt_id.pow _).mul (differentiableAt_const _)
    have hf_dcon : DiffContOnCl ℂ (fun w => (Z t.1 w)⁻¹) (Metric.ball q₀ r) := by
      have hdiff_cl : DifferentiableOn ℂ (fun w => (Z t.1 w)⁻¹) (Metric.closedBall q₀ r) :=
        fun w hw => ((hZt_diff w).inv (hZt_nz w hw)).differentiableWithinAt
      exact ⟨hdiff_cl.mono Metric.ball_subset_closedBall,
        (hdiff_cl.continuousOn).mono Metric.closure_ball_subset_closedBall⟩
    have hfront_le : ∀ w ∈ frontier (Metric.ball q₀ r), ‖(Z t.1 w)⁻¹‖ ≤ (m / 2)⁻¹ := by
      intro w hw
      have hws : w ∈ Metric.sphere q₀ r := Metric.frontier_ball_subset_sphere hw
      have hwb : w ∈ Metric.closedBall q₀ r := Metric.sphere_subset_closedBall hws
      have hZsw : m ≤ ‖Z s.1 w‖ := hw_min_le hws
      have hdiffw : ‖Z t.1 w - Z s.1 w‖ < m / 2 := hδ t.1 hts_abs w hwb
      have hZtw : m / 2 < ‖Z t.1 w‖ := by
        have htri : ‖Z s.1 w‖ ≤ ‖Z t.1 w‖ + ‖Z t.1 w - Z s.1 w‖ := by
          calc ‖Z s.1 w‖ = ‖Z t.1 w + (Z s.1 w - Z t.1 w)‖ := by ring_nf
            _ ≤ ‖Z t.1 w‖ + ‖Z s.1 w - Z t.1 w‖ := norm_add_le _ _
            _ = ‖Z t.1 w‖ + ‖Z t.1 w - Z s.1 w‖ := by rw [norm_sub_rev]
        linarith
      rw [norm_inv]
      exact inv_anti₀ (by linarith) hZtw.le
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hf_dcon hfront_le (subset_closure (Metric.mem_ball_self hr0))
    have hq₀_ge : m / 2 ≤ ‖Z t.1 q₀‖ := by
      rw [norm_inv] at hmax
      have hpos : 0 < ‖Z t.1 q₀‖ := norm_pos_iff.mpr (hZt_nz q₀ (Metric.mem_closedBall_self hr0.le))
      exact (inv_le_inv₀ hpos (by linarith)).mp hmax
    have hq₀_lt : ‖Z t.1 q₀‖ < m / 2 := by
      have h1 := hδ t.1 hts_abs q₀ (Metric.mem_closedBall_self hr0.le)
      rwa [hq₀_zero, sub_zero] at h1
    linarith
  -- Connectedness of `[0, 1]` yields `S = univ`, so `1 ∈ S`
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, ⟨le_refl 0, zero_le_one⟩⟩, h0_mem⟩
  have h1_mem : (⟨1, ⟨zero_le_one, le_refl 1⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by
    rw [hS_univ]; exact Set.mem_univ _
  intro q hq
  have h := h1_mem q hq
  simpa [Z] using h

end Exterior

end ChromaticZeros
