module

public import SantaClaus134.Defs
public import SantaClaus134.Topology
public import SantaClaus134.Phases
public import SantaClaus134.ProductLemma

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace SantaClaus134

open Classical

section MainProof

variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]

/-- Core normalized connectivity bound: under CLP feasibility at threshold `13/4`,
every subset `Q ⊆ P` satisfies `η(G[Q]) ≥ |Q|`. -/
theorem eta_ge_card_normalized (R_p : P → Finset R) (v : R → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hCLP : CLPFeasible R_p v (13 / 4)) (Q : Finset P) :
    (Q.card : ℕ∞) ≤
      graphEta ((conflictGraph R_p v).induce { u : BundleVert R_p v | u.1.1 ∈ Q }) := by
  by_cases htop :
      graphEta ((conflictGraph R_p v).induce { u : BundleVert R_p v | u.1.1 ∈ Q }) = ⊤
  · rw [htop]; exact le_top
  lift graphEta ((conflictGraph R_p v).induce { u : BundleVert R_p v | u.1.1 ∈ Q })
    to ℕ using htop with etaQ hetaQ
  have hfinQ :
      graphEta ((conflictGraph R_p v).induce { u : BundleVert R_p v | u.1.1 ∈ Q }) < ⊤ := by
    rw [← hetaQ]; exact ENat.natCast_lt_top etaQ
  -- Step 1: Fat-clique reduction.
  let FQ : Finset R := fatItemsIn R_p v Q
  have hfat_red := fat_clique_reduction R_p v Q hfinQ
  rw [← stateEta_initial, ← hetaQ] at hfat_red
  -- Step 2: Run Phases A, B, and C sequentially.
  have hcov0 : CoversRemoved (initialThinState R_p v Q) ∅ := fun u hu =>
    (hu (Finset.mem_univ u)).elim
  have hthin0 : ∀ i ∈ (∅ : Finset R), IsThin v i := fun _ hi => (Finset.notMem_empty _ hi).elim
  rcases run_phase P_A (fun _ hx => P_A_nonneg hx) hv (initialThinState R_p v Q) ∅ hcov0 hthin0 with
    ⟨stA, WA, mA, hseqA, _, hWA_thin, hcovA, hcostA, hstopA⟩
  rcases run_phase P_B (fun _ hx => P_B_nonneg hx) hv stA WA hcovA hWA_thin with
    ⟨stB, WAB, mB, hseqB, hWA_sub_WAB, hWAB_thin, hcovB, hcostB, hstopB⟩
  rcases run_phase P_C (fun _ hx => P_C_nonneg hx) hv stB WAB hcovB hWAB_thin with
    ⟨stC, W, mC, hseqC, hWAB_sub_W, hW_thin, hcovC, hcostC, hstopC⟩
  let WB : Finset R := WAB \ WA
  let WC : Finset R := W \ WAB
  have hWA_sdiff : WA \ ∅ = WA := Finset.sdiff_empty
  rw [hWA_sdiff] at hcostA
  -- Collect total explosion count + final connectivity bound.
  have hseq_tot : AllowedSeq (initialThinState R_p v Q) stC (mA + mB + mC) := by
    have := (hseqA.trans hseqB).trans hseqC
    simpa [Nat.add_assoc] using this
  have htot_eta : ((FQ.card + mA + mB + mC : ℕ) : ℕ∞) + stateEta stC ≤ (etaQ : ℕ∞) := by
    have h1 := hseq_tot.eta_le
    push_cast
    calc
      ((FQ.card : ℕ∞) + (mA : ℕ∞) + (mB : ℕ∞) + (mC : ℕ∞)) + stateEta stC
          = (FQ.card : ℕ∞) + (((mA + mB + mC : ℕ) : ℕ∞) + stateEta stC) := by push_cast; ring
      _ ≤ (FQ.card : ℕ∞) + stateEta (initialThinState R_p v Q) := add_le_add_right h1 _
      _ ≤ (etaQ : ℕ∞) := hfat_red
  have hfinC : stateEta stC < ⊤ := by
    by_contra htopC
    rw [not_lt, top_le_iff] at htopC
    rw [htopC] at htot_eta
    simp at htot_eta
  have hfinB : stateEta stB < ⊤ := by
    have h1 := (hseqA.trans hseqB).eta_le
    have h2 : ((FQ.card : ℕ∞) + ((mA + mB : ℕ) : ℕ∞)) + stateEta stB ≤ (etaQ : ℕ∞) := by
      calc
        ((FQ.card : ℕ∞) + ((mA + mB : ℕ) : ℕ∞)) + stateEta stB
            = (FQ.card : ℕ∞) + (((mA + mB : ℕ) : ℕ∞) + stateEta stB) := by ring
        _ ≤ (FQ.card : ℕ∞) + stateEta (initialThinState R_p v Q) := add_le_add_right h1 _
        _ ≤ (etaQ : ℕ∞) := hfat_red
    by_contra htopB
    rw [not_lt, top_le_iff] at htopB
    rw [htopB] at h2
    simp at h2
  have hfinA : stateEta stA < ⊤ := by
    have h1 := hseqA.eta_le
    have h2 : ((FQ.card : ℕ∞) + (mA : ℕ∞)) + stateEta stA ≤ (etaQ : ℕ∞) := by
      calc
        ((FQ.card : ℕ∞) + (mA : ℕ∞)) + stateEta stA
            = (FQ.card : ℕ∞) + ((mA : ℕ∞) + stateEta stA) := by ring
        _ ≤ (FQ.card : ℕ∞) + stateEta (initialThinState R_p v Q) := add_le_add_right h1 _
        _ ≤ (etaQ : ℕ∞) := hfat_red
    by_contra htopA
    rw [not_lt, top_le_iff] at htopA
    rw [htopA] at h2
    simp at h2
  lift stateEta stC to ℕ using (ne_of_lt hfinC) with k hk
  have hfinC_state : stateEta stC < ⊤ := by rw [← hk]; exact ENat.natCast_lt_top k
  have hcount_le : FQ.card + mA + mB + mC + k ≤ etaQ := by
    exact Nat.cast_le.mp (by simpa [Nat.cast_add] using htot_eta)
  -- Step 3: Apply Lemma 2.3 (weighted incidence bound) to `G_* = stateGraph stC`.
  have hS_adj : ∀ u w : { x : ThinVert R_p v Q // x ∈ stC.verts },
      (stateGraph stC).Adj u w → (u.1.1.2 ∩ w.1.1.2).Nonempty := by
    intro u w hadj
    rcases Finset.not_disjoint_iff.mp (stC.sub_orig hadj).2 with ⟨i, hi1, hi2⟩
    exact ⟨i, Finset.mem_inter.mpr ⟨hi1, hi2⟩⟩
  rcases weighted_incidence_bound (stateGraph stC) (fun u => u.1.1.2) hS_adj hk.symm with
    ⟨β, hβ_nn, hβ_sum, hβ_dom⟩
  let r : R → ℝ := fun i =>
    ∑ u : { x : ThinVert R_p v Q // x ∈ stC.verts }, if i ∈ u.1.1.2 then β u else 0
  have hr_nn : ∀ i : R, 0 ≤ r i := fun i =>
    Finset.sum_nonneg (fun u _ => by split_ifs <;> [exact hβ_nn u; exact le_rfl])
  have hr_bundle : ∀ w : { x : ThinVert R_p v Q // x ∈ stC.verts },
      (1 : ℝ) ≤ ∑ i ∈ w.1.1.2, r i := by
    intro w
    have hEq : ∑ i ∈ w.1.1.2, r i =
        ∑ u : { x : ThinVert R_p v Q // x ∈ stC.verts },
          ((u.1.1.2 ∩ w.1.1.2).card : ℝ) * β u := by
      simp only [r]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_ite_mem, Finset.inter_comm w.1.1.2 u.1.1.2, Finset.sum_const, nsmul_eq_mul]
    rw [hEq]
    exact hβ_dom w
  have hr_total :
      ∑ i ∈ Finset.univ.filter (fun i : R => IsThin v i ∧ i ∉ W), v i * r i ≤ 2 * (k : ℝ) := by
    have hrew :
        ∑ i ∈ Finset.univ.filter (fun i : R => IsThin v i ∧ i ∉ W), v i * r i =
        ∑ u : { x : ThinVert R_p v Q // x ∈ stC.verts }, β u * setVal v u.1.1.2 := by
      simp only [r, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hu_disj : Disjoint u.1.1.2 W :=
        (surviving_iff_disjoint_W hv hfinC_state hcovC hstopC u.1).mp u.2
      have hu_sub : u.1.1.2 ⊆ Finset.univ.filter (fun i : R => IsThin v i ∧ i ∉ W) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1.2.2.2 i hi,
          Finset.disjoint_left.mp hu_disj hi⟩
      have hterm : ∀ i : R, v i * (if i ∈ u.1.1.2 then β u else 0) =
          if i ∈ u.1.1.2 then β u * v i else 0 := by
        intro i; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hu_sub, ← Finset.mul_sum]
      rfl
    rw [hrew]
    calc
      ∑ u : { x : ThinVert R_p v Q // x ∈ stC.verts }, β u * setVal v u.1.1.2
          ≤ ∑ u : { x : ThinVert R_p v Q // x ∈ stC.verts }, β u * 2 := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        exact mul_le_mul_of_nonneg_left (le_of_lt (thinBundle_val_lt_two u.1.2.2)) (hβ_nn u)
      _ = 2 * ∑ u : { x : ThinVert R_p v Q // x ∈ stC.verts }, β u := by
        rw [← Finset.sum_mul, mul_comm]
      _ ≤ 2 * (k : ℝ) := by linarith
  -- Step 4: Define global item prices `z : R → ℝ` and verify `z(R) ≤ M * etaQ`.
  let z : R → ℝ := fun i =>
    if i ∈ FQ then M_const
    else if i ∈ WA then P_A (v i)
    else if i ∈ WB then P_B (v i)
    else if i ∈ WC then P_C (v i)
    else if IsThin v i then q_const * v i * r i
    else 0
  have hz_nn : ∀ i : R, 0 ≤ z i := by
    intro i
    dsimp only [z]
    split_ifs
    · unfold M_const; norm_num
    · exact P_A_nonneg (hv i)
    · exact P_B_nonneg (hv i)
    · exact P_C_nonneg (hv i)
    · unfold q_const; have := hv i; have := hr_nn i; positivity
    · exact le_rfl
  -- Pairwise disjointness among `FQ, WA, WB, WC`, and `uncoveredThinAll`.
  have hFQ_not_thin : ∀ i ∈ FQ, ¬ IsThin v i := fun i hi => by
    have hfat := (mem_fatItemsIn.mp hi).1
    unfold IsFat at hfat; unfold IsThin; linarith
  have hW_disj_FQ : ∀ i ∈ W, i ∉ FQ := fun i hiW hiFQ => hFQ_not_thin i hiFQ (hW_thin i hiW)
  have hW_eq : W = WA ∪ WB ∪ WC := by
    ext i
    simp only [WB, WC, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hiW
      by_cases hiA : i ∈ WA
      · exact Or.inl (Or.inl hiA)
      · by_cases hiAB : i ∈ WAB
        · exact Or.inl (Or.inr ⟨hiAB, hiA⟩)
        · exact Or.inr ⟨hiW, hiAB⟩
    · rintro ((hiA | ⟨hiAB, _⟩) | ⟨hiW, _⟩)
      · exact hWAB_sub_W (hWA_sub_WAB hiA)
      · exact hWAB_sub_W hiAB
      · exact hiW
  have hz_FQ : ∀ i ∈ FQ, z i = M_const := fun i hi => by simp [z, hi]
  have hz_WA : ∀ i ∈ WA, z i = P_A (v i) := fun i hi => by
    have hnf : i ∉ FQ := hW_disj_FQ i (hWAB_sub_W (hWA_sub_WAB hi))
    simp [z, hnf, hi]
  have hz_WB : ∀ i ∈ WB, z i = P_B (v i) := fun i hi => by
    have hnf : i ∉ FQ := hW_disj_FQ i (hWAB_sub_W (Finset.mem_sdiff.mp hi).1)
    have hna : i ∉ WA := (Finset.mem_sdiff.mp hi).2
    simp [z, hnf, hna, hi]
  have hz_WC : ∀ i ∈ WC, z i = P_C (v i) := fun i hi => by
    have hnf : i ∉ FQ := hW_disj_FQ i (Finset.mem_sdiff.mp hi).1
    have hnab : i ∉ WAB := (Finset.mem_sdiff.mp hi).2
    have hna : i ∉ WA := fun h => hnab (hWA_sub_WAB h)
    have hnb : i ∉ WB := fun h => hnab (Finset.mem_sdiff.mp h).1
    simp [z, hnf, hna, hnb, hi]
  have hz_uncThin : ∀ i : R, IsThin v i → i ∉ W → z i = q_const * v i * r i := by
    intro i hthin hnW
    have hnf : i ∉ FQ := fun h => hFQ_not_thin i h hthin
    have hna : i ∉ WA := fun h => hnW (hWAB_sub_W (hWA_sub_WAB h))
    have hnb : i ∉ WB := fun h => hnW (hWAB_sub_W (Finset.mem_sdiff.mp h).1)
    have hnc : i ∉ WC := fun h => hnW (Finset.mem_sdiff.mp h).1
    simp [z, hnf, hna, hnb, hnc, hthin]
  have hz_total : ∑ i : R, z i ≤ M_const * (etaQ : ℝ) := by
    let Uthin : Finset R := Finset.univ.filter (fun i : R => IsThin v i ∧ i ∉ W)
    have hpiece : ∀ i : R, z i =
        (if i ∈ FQ then M_const else 0) +
        (if i ∈ WA then P_A (v i) else 0) +
        (if i ∈ WB then P_B (v i) else 0) +
        (if i ∈ WC then P_C (v i) else 0) +
        (if i ∈ Uthin then q_const * v i * r i else 0) := by
      intro i
      by_cases hf : i ∈ FQ
      · have hnt := hFQ_not_thin i hf
        have hna : i ∉ WA := fun h => hnt (hWA_thin i h)
        have hnb : i ∉ WB := fun h => hnt (hWAB_thin i (Finset.mem_sdiff.mp h).1)
        have hnc : i ∉ WC := fun h => hnt (hW_thin i (Finset.mem_sdiff.mp h).1)
        have hnu : i ∉ Uthin := fun h => hnt (Finset.mem_filter.mp h).2.1
        simp [hz_FQ i hf, hf, hna, hnb, hnc, hnu]
      · by_cases ha : i ∈ WA
        · have hnb : i ∉ WB := fun h => (Finset.mem_sdiff.mp h).2 ha
          have hnc : i ∉ WC := fun h => (Finset.mem_sdiff.mp h).2 (hWA_sub_WAB ha)
          have hnu : i ∉ Uthin := fun h => (Finset.mem_filter.mp h).2.2 (hWAB_sub_W (hWA_sub_WAB ha))
          simp [hz_WA i ha, hf, ha, hnb, hnc, hnu]
        · by_cases hb : i ∈ WB
          · have hnc : i ∉ WC := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hb).1
            have hnu : i ∉ Uthin := fun h => (Finset.mem_filter.mp h).2.2 (hWAB_sub_W (Finset.mem_sdiff.mp hb).1)
            simp [hz_WB i hb, hf, ha, hb, hnc, hnu]
          · by_cases hc : i ∈ WC
            · have hnu : i ∉ Uthin := fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_sdiff.mp hc).1
              simp [hz_WC i hc, hf, ha, hb, hc, hnu]
            · have hnW : i ∉ W := by
                rw [hW_eq]; simp [ha, hb, hc]
              by_cases ht : IsThin v i
              · have hu : i ∈ Uthin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hnW⟩
                simp [hz_uncThin i ht hnW, hf, ha, hb, hc, hu]
              · have hnu : i ∉ Uthin := fun h => ht (Finset.mem_filter.mp h).2.1
                simp [z, hf, ha, hb, hc, ht, hnu]
    simp_rw [hpiece]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have hFQ_sum : ∑ _i ∈ FQ, M_const = M_const * (FQ.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hU_sum : ∑ i ∈ Uthin, q_const * v i * r i = q_const * ∑ i ∈ Uthin, v i * r i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hFQ_sum, hU_sum]
    have hcount_real : (FQ.card : ℝ) + (mA : ℝ) + (mB : ℝ) + (mC : ℝ) + (k : ℝ) ≤ (etaQ : ℝ) := by
      exact_mod_cast hcount_le
    unfold M_const at hcostA hcostB hcostC ⊢
    unfold q_const
    linarith
  -- Step 5: Prove `M_const ≤ ∑ i ∈ K, z i` for every `p ∈ Q` and `K ∈ validConfigs R_p v (13/4) p`.
  have hconfig_ge : ∀ p ∈ Q, ∀ K ∈ validConfigs R_p v (13 / 4) p, M_const ≤ ∑ i ∈ K, z i := by
    intro p hpQ K hK
    rcases mem_validConfigs.mp hK with ⟨hKR, hKval⟩
    by_cases hfatK : ∃ i ∈ K, IsFat v i
    · rcases hfatK with ⟨i, hiK, hfat_i⟩
      have hiFQ : i ∈ FQ := mem_fatItemsIn.mpr ⟨hfat_i, p, hpQ, hKR hiK⟩
      have h1 : z i ≤ ∑ j ∈ K, z j := Finset.single_le_sum (fun j _ => hz_nn j) hiK
      rwa [hz_FQ i hiFQ] at h1
    · push Not at hfatK
      have hK_thin : ∀ i ∈ K, IsThin v i := fun i hi => lt_of_not_ge (hfatK i hi)
      let Y : Finset R := K \ W
      have hY_sub : Y ⊆ uncoveredThin R_p v W p := by
        intro i hi
        rcases Finset.mem_sdiff.mp hi with ⟨hiK, hiW⟩
        exact mem_uncoveredThin.mpr ⟨hKR hiK, hK_thin i hiK, hiW⟩
      have hY_le2 : setVal v Y ≤ 2 :=
        le_trans (setVal_mono hv hY_sub) (residual_value_bound hv hfinC_state hcovC hstopC hpQ)
      -- Extract free subset `Y0 ⊆ Y` with `setVal v Y0 < 1` and `q_const * setVal v (Y \ Y0) ≤ ∑ i ∈ Y, z i`.
      have hfree : ∃ Y0 ⊆ Y, setVal v Y0 < 1 ∧ q_const * setVal v (Y \ Y0) ≤ ∑ i ∈ Y, z i := by
        by_cases hYlt1 : setVal v Y < 1
        · refine ⟨Y, Finset.Subset.rfl, hYlt1, ?_⟩
          rw [Finset.sdiff_self, setVal_empty, mul_zero]
          exact Finset.sum_nonneg (fun i _ => hz_nn i)
        · push Not at hYlt1
          rcases product_lemma hv hfinC_state hcovC hstopC hpQ hY_sub hYlt1 hY_le2 with
            ⟨e, H, _, _, he_ne, hH_prop, hH_disj, hH_fwd, _, hH_free⟩
          -- For each `x ∈ e`, pick `φ x ∈ H x` minimizing `r` on `H x`.
          let φ : R → R := fun x =>
            if hx : x ∈ e then (Finset.exists_min_image (H x) r (hH_prop x hx).1).choose else x
          have hφ_mem : ∀ x ∈ e, φ x ∈ H x := fun x hx => by
            simp only [φ, hx, ↓reduceDIte]
            exact (Finset.exists_min_image (H x) r (hH_prop x hx).1).choose_spec.1
          have hφ_min : ∀ x ∈ e, ∀ j ∈ H x, r (φ x) ≤ r j := fun x hx j hj => by
            simp only [φ, hx, ↓reduceDIte]
            exact (Finset.exists_min_image (H x) r (hH_prop x hx).1).choose_spec.2 j hj
          have hφ_inj : Set.InjOn φ e := by
            intro x1 hx1 x2 hx2 hEq
            by_contra hne
            exact Finset.disjoint_left.mp (hH_disj x1 hx1 x2 hx2 hne) (hφ_mem x1 hx1) (hEq ▸ hφ_mem x2 hx2)
          rcases hH_fwd φ hφ_mem with ⟨himg_thin, himg_Y⟩
          let bV : ThinVert R_p v Q := ⟨(p, e.image φ), hpQ, himg_thin⟩
          have hbV_in : bV ∈ stC.verts := survives_of_disjoint hcovC (by
            rw [Finset.disjoint_left]
            intro i hi
            exact (Finset.mem_sdiff.mp (himg_Y hi)).2)
          have hsum_m_ge1 : (1 : ℝ) ≤ ∑ x ∈ e, r (φ x) := by
            have h1 := hr_bundle ⟨bV, hbV_in⟩
            change (1 : ℝ) ≤ ∑ i ∈ e.image φ, r i at h1
            rwa [Finset.sum_image hφ_inj] at h1
          -- Pick `xstar ∈ e` minimizing `setVal v (H x)`!
          obtain ⟨xstar, hxstar_e, hxstar_min⟩ :=
            Finset.exists_min_image e (fun x => setVal v (H x)) he_ne
          have hHxstar_sub : H xstar ⊆ Y := (hH_prop xstar hxstar_e).2.1
          refine ⟨Y \ H xstar, Finset.sdiff_subset, hH_free xstar hxstar_e, ?_⟩
          have hsdiff_eq : Y \ (Y \ H xstar) = H xstar := by
            ext i; simp only [Finset.mem_sdiff]
            exact ⟨fun ⟨_, h⟩ => by by_contra hn; exact h ⟨by assumption, hn⟩,
              fun hi => ⟨hHxstar_sub hi, fun h => h.2 hi⟩⟩
          rw [hsdiff_eq]
          -- Bound `∑ j ∈ Y, z j ≥ q * ∑ x ∈ e, setVal v (H x) * r (φ x) ≥ q * setVal v (H xstar)`!
          have hz_Y_eq : ∑ j ∈ Y, z j = q_const * ∑ j ∈ Y, v j * r j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [hz_uncThin j (hK_thin j (Finset.mem_sdiff.mp hj).1) (Finset.mem_sdiff.mp hj).2]
            ring
          rw [hz_Y_eq]
          have hbi_sub : e.biUnion H ⊆ Y := by
            intro j hj
            rcases Finset.mem_biUnion.mp hj with ⟨x, hx, hjH⟩
            exact (hH_prop x hx).2.1 hjH
          have hbi_sum : ∑ j ∈ e.biUnion H, v j * r j = ∑ x ∈ e, ∑ j ∈ H x, v j * r j :=
            Finset.sum_biUnion (fun x1 hx1 x2 hx2 hne => hH_disj x1 hx1 x2 hx2 hne)
          have hstep1 : ∑ x ∈ e, ∑ j ∈ H x, v j * r j ≤ ∑ j ∈ Y, v j * r j := by
            rw [← hbi_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub
              (fun j _ _ => mul_nonneg (hv j) (hr_nn j))
          have hstep2 : ∑ x ∈ e, setVal v (H x) * r (φ x) ≤ ∑ x ∈ e, ∑ j ∈ H x, v j * r j := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            unfold setVal
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hφ_min x hx j hj) (hv j))
          have hstep3 : setVal v (H xstar) ≤ ∑ x ∈ e, setVal v (H x) * r (φ x) := by
            calc
              setVal v (H xstar) = setVal v (H xstar) * 1 := (mul_one _).symm
              _ ≤ setVal v (H xstar) * ∑ x ∈ e, r (φ x) :=
                mul_le_mul_of_nonneg_left hsum_m_ge1 (setVal_nonneg hv _)
              _ = ∑ x ∈ e, setVal v (H xstar) * r (φ x) := Finset.mul_sum _ _ _
              _ ≤ ∑ x ∈ e, setVal v (H x) * r (φ x) :=
                Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right (hxstar_min x hx) (hr_nn (φ x)))
          have hq_nn : (0 : ℝ) ≤ q_const := by unfold q_const; norm_num
          exact mul_le_mul_of_nonneg_left (le_trans hstep3 (le_trans hstep2 hstep1)) hq_nn
      rcases hfree with ⟨Y0, hY0_sub, hY0_lt1, hY1_le⟩
      let Y1 : Finset R := Y \ Y0
      let K' : Finset R := (K ∩ W) ∪ Y1
      let zhat : R → ℝ := fun i => if i ∈ W then z i else q_const * v i
      have hdisj_KW_Y1 : Disjoint (K ∩ W) Y1 := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi2).1).2 (Finset.mem_inter.mp hi1).2
      have hK'_sub_K : K' ⊆ K := by
        intro i hi
        rcases Finset.mem_union.mp hi with h1 | h2
        · exact (Finset.mem_inter.mp h1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
      have hK_part : K = K' ∪ Y0 := by
        ext i
        simp only [K', Y1, Y, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro hiK
          by_cases hiW : i ∈ W
          · exact Or.inl (Or.inl ⟨hiK, hiW⟩)
          · by_cases hiY0 : i ∈ Y0
            · exact Or.inr hiY0
            · exact Or.inl (Or.inr ⟨⟨hiK, hiW⟩, hiY0⟩)
        · rintro ((⟨hiK, _⟩ | ⟨⟨hiK, _⟩, _⟩) | hiY0)
          · exact hiK
          · exact hiK
          · exact (Finset.mem_sdiff.mp (hY0_sub hiY0)).1
      have hdisj_K'_Y0 : Disjoint K' Y0 := by
        rw [Finset.disjoint_left]
        intro i hiK' hiY0
        have hiY := hY0_sub hiY0
        rcases Finset.mem_union.mp hiK' with h1 | h2
        · exact (Finset.mem_sdiff.mp hiY).2 (Finset.mem_inter.mp h1).2
        · exact (Finset.mem_sdiff.mp h2).2 hiY0
      have hK'_val_gt : 9 / 4 < setVal v K' := by
        have hsum : setVal v K = setVal v K' + setVal v Y0 := by
          rw [hK_part, setVal_union_disjoint v hdisj_K'_Y0]
        linarith
      have hzhat_le_z : ∑ i ∈ K', zhat i ≤ ∑ i ∈ K, z i := by
        have hK_split : ∑ i ∈ K, z i = (∑ i ∈ K ∩ W, z i) + ∑ i ∈ Y, z i := by
          have hdisj : Disjoint (K ∩ W) Y := by
            rw [Finset.disjoint_left]; intro i h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hun : (K ∩ W) ∪ Y = K := by
            ext i; simp only [Y, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases hiW : i ∈ W <;> simp [hiW]
          conv_lhs => rw [← hun]
          rw [Finset.sum_union hdisj]
        have hK'_split : ∑ i ∈ K', zhat i = (∑ i ∈ K ∩ W, z i) + q_const * setVal v Y1 := by
          rw [Finset.sum_union hdisj_KW_Y1]
          congr 1
          · refine Finset.sum_congr rfl (fun i hi => by simp [zhat, (Finset.mem_inter.mp hi).2])
          · unfold setVal; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i hi => by
              have hnW : i ∉ W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
              simp [zhat, hnW])
        linarith
      have hzhat_nn : ∀ i : R, 0 ≤ zhat i := by
        intro i; dsimp only [zhat]; split_ifs
        · exact hz_nn i
        · unfold q_const; have := hv i; positivity
      -- Suppose for contradiction that `∑ i ∈ K', zhat i < M_const`!
      by_contra hltM
      push Not at hltM
      have hK'_ltM : ∑ i ∈ K', zhat i < M_const := lt_of_le_of_lt hzhat_le_z hltM
      -- Classify capped items in `K'`.
      let IsCapped : R → Prop := fun i =>
        (i ∈ WA ∧ P_A (v i) = A_cap (v i)) ∨
        (i ∈ WB ∧ P_B (v i) = B_const) ∨
        (i ∈ WC ∧ P_C (v i) = C_const)
      have hcap_ge1 : ∀ i : R, IsCapped i → (1 : ℝ) ≤ zhat i := by
        intro i hc
        rcases hc with ⟨hiA, hEq⟩ | ⟨hiB, hEq⟩ | ⟨hiC, hEq⟩
        · have hiW : i ∈ W := hWAB_sub_W (hWA_sub_WAB hiA)
          simp only [zhat, hiW, ↓reduceIte, hz_WA i hiA, hEq]
          exact one_le_A_cap (v i)
        · have hiW : i ∈ W := hWAB_sub_W (Finset.mem_sdiff.mp hiB).1
          simp only [zhat, hiW, ↓reduceIte, hz_WB i hiB, hEq]
          unfold B_const; norm_num
        · have hiW : i ∈ W := (Finset.mem_sdiff.mp hiC).1
          simp only [zhat, hiW, ↓reduceIte, hz_WC i hiC, hEq]
          unfold C_const; norm_num
      have huncap_geq : ∀ i : R, ¬ IsCapped i → q_const * v i ≤ zhat i := by
        intro i hnc
        by_cases hiW : i ∈ W
        · simp only [zhat, hiW, ↓reduceIte]
          rw [hW_eq] at hiW
          rcases Finset.mem_union.mp hiW with hAB | hiC
          · rcases Finset.mem_union.mp hAB with hiA | hiB
            · rw [hz_WA i hiA]
              exact P_A_ge_q_of_uncapped (hv i) (fun h => hnc (Or.inl ⟨hiA, h⟩))
            · rw [hz_WB i hiB]
              exact P_B_ge_q_of_uncapped (hv i) (fun h => hnc (Or.inr (Or.inl ⟨hiB, h⟩)))
          · rw [hz_WC i hiC]
            exact P_C_ge_q_of_uncapped (fun h => hnc (Or.inr (Or.inr ⟨hiC, h⟩)))
        · simp [zhat, hiW]
      let Caps : Finset R := K'.filter IsCapped
      let R' : Finset R := K' \ Caps
      have hdisj_CR : Disjoint Caps R' := Finset.disjoint_sdiff
      have hun_CR : Caps ∪ R' = K' := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hR'_uncap : ∀ i ∈ R', ¬ IsCapped i := fun i hi => by
        intro hc
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hc⟩)
      have hR'_geq : q_const * setVal v R' ≤ ∑ i ∈ R', zhat i := by
        unfold setVal; rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i hi => huncap_geq i (hR'_uncap i hi))
      have hsum_CR : ∑ i ∈ K', zhat i = (∑ i ∈ Caps, zhat i) + ∑ i ∈ R', zhat i := by
        rw [← hun_CR, Finset.sum_union hdisj_CR]
      have hval_CR : setVal v K' = setVal v Caps + setVal v R' := by
        rw [← hun_CR, setVal_union_disjoint v hdisj_CR]
      -- Case (i): `Caps.card = 2`.
      have hCaps_card2 : Caps.card = 2 := by
        by_contra hne2
        rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : Caps.card ≤ 1) with hc0 | hc1
          · have hCe : Caps = ∅ := Finset.card_eq_zero.mp hc0
            rw [hCe, setVal_empty, zero_add] at hval_CR
            rw [hCe, Finset.sum_empty, zero_add] at hsum_CR
            unfold q_const at hR'_geq
            unfold M_const at hK'_ltM
            linarith
          · rcases Finset.card_eq_one.mp hc1 with ⟨a, ha_eq⟩
            have haK' : a ∈ K' := (Finset.filter_subset _ _) (ha_eq.symm ▸ Finset.mem_singleton_self a)
            have ha_lt1 : v a < 1 := hK_thin a (hK'_sub_K haK')
            have ha_cap : IsCapped a := (Finset.mem_filter.mp (ha_eq.symm ▸ Finset.mem_singleton_self a)).2
            have ha_ge1 : (1 : ℝ) ≤ zhat a := hcap_ge1 a ha_cap
            rw [ha_eq, setVal_singleton] at hval_CR
            rw [ha_eq, Finset.sum_singleton] at hsum_CR
            unfold q_const at hR'_geq
            unfold M_const at hK'_ltM
            linarith
        · have hge3 : 3 ≤ Caps.card := by omega
          have hsum_caps : (Caps.card : ℝ) ≤ ∑ i ∈ Caps, zhat i := by
            calc
              (Caps.card : ℝ) = ∑ _i ∈ Caps, (1 : ℝ) := by simp
              _ ≤ ∑ i ∈ Caps, zhat i := Finset.sum_le_sum (fun i hi => hcap_ge1 i (Finset.mem_filter.mp hi).2)
          have hR'_nn : 0 ≤ ∑ i ∈ R', zhat i := Finset.sum_nonneg (fun i _ => hzhat_nn i)
          have hc3 : (3 : ℝ) ≤ Caps.card := by exact_mod_cast hge3
          unfold M_const at hK'_ltM
          linarith
      -- Extract the two capped items `c1, c2` with `v c2 ≤ v c1`.
      rcases Finset.card_eq_two.mp hCaps_card2 with ⟨x1, x2, hx12, hCaps_eq⟩
      have hpair_ord : ∃ a b : R, a ≠ b ∧ v b ≤ v a ∧ Caps = {a, b} := by
        rcases le_total (v x2) (v x1) with hle | hle
        · exact ⟨x1, x2, hx12, hle, hCaps_eq⟩
        · exact ⟨x2, x1, hx12.symm, hle, by rw [hCaps_eq, Finset.pair_comm]⟩
      rcases hpair_ord with ⟨a, b, hab_ne, hba_le, hCaps_ab⟩
      have ha_in_Caps : a ∈ Caps := hCaps_ab.symm ▸ Finset.mem_insert_self a _
      have hb_in_Caps : b ∈ Caps := hCaps_ab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have haK' : a ∈ K' := (Finset.filter_subset _ _) ha_in_Caps
      have hbK' : b ∈ K' := (Finset.filter_subset _ _) hb_in_Caps
      have ha_cap : IsCapped a := (Finset.mem_filter.mp ha_in_Caps).2
      have hb_cap : IsCapped b := (Finset.mem_filter.mp hb_in_Caps).2
      have ha_lt1 : v a < 1 := hK_thin a (hK'_sub_K haK')
      have hb_lt1 : v b < 1 := hK_thin b (hK'_sub_K hbK')
      have hsum_ab : ∑ i ∈ K', zhat i = zhat a + zhat b + ∑ i ∈ R', zhat i := by
        rw [hsum_CR, hCaps_ab, Finset.sum_pair hab_ne]
      have hval_ab : setVal v K' = v a + v b + setVal v R' := by
        rw [hval_CR, hCaps_ab, setVal_insert v (Finset.notMem_singleton.mpr hab_ne), setVal_singleton]
      -- Case (ii): `∑ R', zhat < 1/2`, `v(R') < 2/5`, `37/20 < v a + v b`.
      have hR'_z_lt : ∑ i ∈ R', zhat i < U_const := by
        have h1 := hcap_ge1 a ha_cap
        have h2 := hcap_ge1 b hb_cap
        unfold M_const at hK'_ltM
        unfold U_const
        linarith
      have hR'_v_lt : setVal v R' < 2 / 5 := by
        unfold q_const at hR'_geq
        unfold U_const at hR'_z_lt
        linarith
      have hab_gt : 37 / 20 < v a + v b := by linarith
      -- Case (iii): if neither `a` nor `b` is in `WA`, contradict Lemma 4.1 (`first_stopping_lemma`)!
      have hsome_WA : a ∈ WA ∨ b ∈ WA := by
        by_contra hneither
        push Not at hneither
        have hKW_sub_R' : K' ∩ WA ⊆ R' := by
          intro i hi
          rcases Finset.mem_inter.mp hi with ⟨hiK', hiA⟩
          refine Finset.mem_sdiff.mpr ⟨hiK', ?_⟩
          rw [hCaps_ab]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl) <;> [exact hneither.1 hiA; exact hneither.2 hiA]
        have hWA_slope : LA_const * setVal v (K' ∩ WA) ≤ ∑ i ∈ R', zhat i := by
          have h1 : ∑ i ∈ K' ∩ WA, zhat i ≤ ∑ i ∈ R', zhat i :=
            Finset.sum_le_sum_of_subset_of_nonneg hKW_sub_R' (fun i _ _ => hzhat_nn i)
          have h2 : ∑ i ∈ K' ∩ WA, zhat i = LA_const * setVal v (K' ∩ WA) := by
            unfold setVal; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hiA : i ∈ WA := (Finset.mem_inter.mp hi).2
            have hiW : i ∈ W := hWAB_sub_W (hWA_sub_WAB hiA)
            have hzi_lt : P_A (v i) < U_const := by
              have hle := Finset.single_le_sum (fun j _ => hzhat_nn j) (hKW_sub_R' hi)
              have hEq : zhat i = P_A (v i) := by simp [zhat, hiW, hz_WA i hiA]
              linarith
            simp only [zhat, hiW, ↓reduceIte, hz_WA i hiA]
            exact P_A_eq_LA_of_lt_U hzi_lt
          linarith
        have hKW_lt : setVal v (K' ∩ WA) < 1 / 4 := by
          unfold LA_const at hWA_slope
          unfold U_const at hR'_z_lt
          linarith
        let T : Finset R := R' \ WA
        have hT_val : 1 - v b ≤ setVal v T := by
          have hK'_splitA : setVal v (K' \ WA) + setVal v (K' ∩ WA) = setVal v K' := by
            have h1 := setVal_sdiff_add v (Finset.inter_subset_left (s₁ := K') (s₂ := WA))
            have hEq : K' \ (K' ∩ WA) = K' \ WA := by ext x; simp
            rwa [hEq] at h1
          have hK'_sdiff : K' \ WA = {a, b} ∪ T := by
            ext i
            simp only [T, R', hCaps_ab, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hiK', hiA⟩
              by_cases hia : i = a
              · exact Or.inl (Or.inl hia)
              · by_cases hib : i = b
                · exact Or.inl (Or.inr hib)
                · exact Or.inr ⟨⟨hiK', by simp [hia, hib]⟩, hiA⟩
            · rintro ((rfl | rfl) | ⟨⟨hiK', _⟩, hiA⟩)
              · exact ⟨haK', hneither.1⟩
              · exact ⟨hbK', hneither.2⟩
              · exact ⟨hiK', hiA⟩
          have hdisj_abT : Disjoint ({a, b} : Finset R) T := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi2).1).2 (hCaps_ab.symm ▸ hi1)
          have hval_T : setVal v (K' \ WA) = v a + v b + setVal v T := by
            rw [hK'_sdiff, setVal_union_disjoint v hdisj_abT,
              setVal_insert v (Finset.notMem_singleton.mpr hab_ne), setVal_singleton]
          linarith
        have hT_le : setVal v T ≤ 2 / 5 :=
          le_trans (setVal_mono hv Finset.sdiff_subset) (le_of_lt hR'_v_lt)
        exact first_stopping_lemma hv hfinA hcovA hstopA hpQ hab_ne
          (hKR (hK'_sub_K haK')) (hKR (hK'_sub_K hbK'))
          ha_lt1 hb_lt1 hneither.1 hneither.2 hba_le hab_gt
          (fun i hi => hKR (hK'_sub_K (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1))
          (fun i hi => hK_thin i (hK'_sub_K (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1))
          Finset.sdiff_disjoint
          (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 ha_in_Caps)
          (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hb_in_Caps)
          hT_val hT_le
      -- Order the pair as `(c1, c2)` with `c1 ∈ WA` (and `c2` the other capped item).
      have hpair_WA : ∃ c1 c2 : R, c1 ≠ c2 ∧ c1 ∈ WA ∧ IsCapped c1 ∧ IsCapped c2 ∧
          c1 ∈ K' ∧ c2 ∈ K' ∧ Caps = {c1, c2} := by
        rcases hsome_WA with haA | hbA
        · exact ⟨a, b, hab_ne, haA, ha_cap, hb_cap, haK', hbK', hCaps_ab⟩
        · exact ⟨b, a, hab_ne.symm, hbA, hb_cap, ha_cap, hbK', haK', by rw [hCaps_ab, Finset.pair_comm]⟩
      rcases hpair_WA with ⟨c1, c2, hc12, hc1_WA, hc1_cap, hc2_cap, hc1_K', hc2_K', hCaps_c12⟩
      have hc1_lt1 : v c1 < 1 := hK_thin c1 (hK'_sub_K hc1_K')
      have hc2_lt1 : v c2 < 1 := hK_thin c2 (hK'_sub_K hc2_K')
      have hsum_c12 : ∑ i ∈ K', zhat i = zhat c1 + zhat c2 + ∑ i ∈ R', zhat i := by
        rw [hsum_CR, hCaps_c12, Finset.sum_pair hc12]
      have hval_c12 : setVal v K' = v c1 + v c2 + setVal v R' := by
        rw [hval_CR, hCaps_c12, setVal_insert v (Finset.notMem_singleton.mpr hc12), setVal_singleton]
      -- Helper: any capped item in `WA` must have value `> 7/8` (Case (iv))!
      have hWA_gt78 : ∀ c d : R, c ∈ WA → IsCapped c → IsCapped d →
          v d < 1 → ∑ i ∈ K', zhat i = zhat c + zhat d + ∑ i ∈ R', zhat i →
          setVal v K' = v c + v d + setVal v R' → 7 / 8 < v c := by
        intro c d hcA hcc hcd hdlt1 hs hvEq
        by_contra hle78
        push Not at hle78
        have hcW : c ∈ W := hWAB_sub_W (hWA_sub_WAB hcA)
        have hzc_eq : zhat c = A_cap (v c) := by
          simp only [zhat, hcW, ↓reduceIte, hz_WA c hcA]
          rcases hcc with ⟨_, hEq⟩ | ⟨hcB, _⟩ | ⟨hcC, _⟩
          · exact hEq
          · exact ((Finset.mem_sdiff.mp hcB).2 hcA).elim
          · exact ((Finset.mem_sdiff.mp hcC).2 (hWA_sub_WAB hcA)).elim
        have hzc_ge : q_const * v c - 1 / 16 ≤ zhat c := by
          rw [hzc_eq]; exact A_cap_ge_affine hle78
        have hzd_ge : (1 : ℝ) ≤ zhat d := hcap_ge1 d hcd
        unfold q_const at hzc_ge hR'_geq
        unfold M_const at hK'_ltM
        linarith
      have hc1_gt78 : 7 / 8 < v c1 := hWA_gt78 c1 c2 hc1_WA hc1_cap hc2_cap hc2_lt1 hsum_c12 hval_c12
      have hzc1_eq : zhat c1 = A_const := by
        have hc1W : c1 ∈ W := hWAB_sub_W (hWA_sub_WAB hc1_WA)
        simp only [zhat, hc1W, ↓reduceIte, hz_WA c1 hc1_WA]
        rcases hc1_cap with ⟨_, hEq⟩ | ⟨hcB, _⟩ | ⟨hcC, _⟩
        · rw [hEq, A_cap_of_gt hc1_gt78]
        · exact ((Finset.mem_sdiff.mp hcB).2 hc1_WA).elim
        · exact ((Finset.mem_sdiff.mp hcC).2 (hWA_sub_WAB hc1_WA)).elim
      -- Case (v): if `c2 ∈ WA ∪ WB`, then `zhat c2 ≥ B_const` and `v(R') > 1/4`, contradiction!
      rcases hc2_cap with ⟨hc2_WA, hEq2⟩ | ⟨hc2_WB, hEq2⟩ | ⟨hc2_WC, hEq2⟩
      · have hc2_gt78 : 7 / 8 < v c2 :=
          hWA_gt78 c2 c1 hc2_WA (Or.inl ⟨hc2_WA, hEq2⟩) hc1_cap hc1_lt1
            (by linarith) (by linarith)
        have hzc2_eq : zhat c2 = A_const := by
          have hc2W : c2 ∈ W := hWAB_sub_W (hWA_sub_WAB hc2_WA)
          simp only [zhat, hc2W, ↓reduceIte, hz_WA c2 hc2_WA, hEq2, A_cap_of_gt hc2_gt78]
        unfold A_const at hzc1_eq hzc2_eq
        unfold q_const at hR'_geq
        unfold M_const at hK'_ltM
        linarith
      · have hzc2_eq : zhat c2 = B_const := by
          have hc2W : c2 ∈ W := hWAB_sub_W (Finset.mem_sdiff.mp hc2_WB).1
          simp only [zhat, hc2W, ↓reduceIte, hz_WB c2 hc2_WB, hEq2]
        unfold A_const at hzc1_eq
        unfold B_const at hzc2_eq
        unfold q_const at hR'_geq
        unfold M_const at hK'_ltM
        linarith
      · -- Case (vi): `c1 ∈ WA` (`A_const`) and `c2 ∈ WC` (`C_const = 1`)! Contradict Lemma 4.2!
        have hzc2_eq : zhat c2 = C_const := by
          have hc2W : c2 ∈ W := (Finset.mem_sdiff.mp hc2_WC).1
          simp only [zhat, hc2W, ↓reduceIte, hz_WC c2 hc2_WC, hEq2]
        have hR'_z_ltD : ∑ i ∈ R', zhat i < D_const := by
          unfold A_const at hzc1_eq
          unfold C_const at hzc2_eq
          unfold M_const at hK'_ltM
          unfold D_const
          linarith
        have hR'_v_lt310 : setVal v R' < 3 / 10 := by
          unfold q_const at hR'_geq
          unfold D_const at hR'_z_ltD
          linarith
        have hc2_gt1920 : 19 / 20 < v c2 := by linarith
        have hRAB_slope : LB_const * setVal v (R' ∩ WAB) ≤ ∑ i ∈ R', zhat i := by
          have h1 : ∑ i ∈ R' ∩ WAB, zhat i ≤ ∑ i ∈ R', zhat i :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun i _ _ => hzhat_nn i)
          have h2 : LB_const * setVal v (R' ∩ WAB) ≤ ∑ i ∈ R' ∩ WAB, zhat i := by
            unfold setVal; rw [Finset.mul_sum]
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hiR' : i ∈ R' := (Finset.mem_inter.mp hi).1
            have hiAB : i ∈ WAB := (Finset.mem_inter.mp hi).2
            have hiW : i ∈ W := hWAB_sub_W hiAB
            have hzi_ltD : zhat i < D_const :=
              lt_of_le_of_lt (Finset.single_le_sum (fun j _ => hzhat_nn j) hiR') hR'_z_ltD
            by_cases hiA : i ∈ WA
            · have hEq : zhat i = P_A (v i) := by simp [zhat, hiW, hz_WA i hiA]
              have hltU : P_A (v i) < U_const := by
                rw [← hEq]; unfold D_const at hzi_ltD; unfold U_const; linarith
              rw [hEq, P_A_eq_LA_of_lt_U hltU]
              unfold LA_const LB_const; linarith [hv i]
            · have hiB : i ∈ WB := Finset.mem_sdiff.mpr ⟨hiAB, hiA⟩
              have hEq : zhat i = P_B (v i) := by simp [zhat, hiW, hz_WB i hiB]
              have hltD : P_B (v i) < D_const := by rwa [← hEq]
              rw [hEq, P_B_eq_LB_of_lt_D hltD]
          linarith
        have hRAB_lt : setVal v (R' ∩ WAB) < 1 / 4 := by
          unfold LB_const at hRAB_slope
          unfold D_const at hR'_z_ltD
          linarith
        let T : Finset R := R' \ WAB
        have hT_ge : 1 - v c2 ≤ setVal v T := by
          have hsplit := setVal_sdiff_add v (Finset.inter_subset_left (s₁ := R') (s₂ := WAB))
          have hEq : R' \ (R' ∩ WAB) = T := by ext x; simp [T]
          rw [hEq] at hsplit
          linarith
        have hT_le : setVal v T ≤ 3 / 10 :=
          le_trans (setVal_mono hv Finset.sdiff_subset) (le_of_lt hR'_v_lt310)
        exact second_stopping_lemma hv hfinB hcovB hstopB hpQ
          (hKR (hK'_sub_K hc2_K')) hc2_lt1 (Finset.mem_sdiff.mp hc2_WC).2 hc2_gt1920
          (fun i hi => hKR (hK'_sub_K (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1))
          (fun i hi => hK_thin i (hK'_sub_K (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1))
          Finset.sdiff_disjoint
          (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
            (hCaps_c12.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c2)))
          hT_ge hT_le
  -- Step 6: Double-count CLP feasibility against `z` to conclude `Q.card ≤ etaQ`.
  rcases hCLP with ⟨x, hx_nn, hx_cov, hx_cap⟩
  have hdouble : M_const * (Q.card : ℝ) ≤ M_const * (etaQ : ℝ) := by
    calc
      M_const * (Q.card : ℝ)
          = ∑ _p ∈ Q, M_const := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Q, M_const * ∑ K ∈ validConfigs R_p v (13 / 4) p, x p K := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        have hM_nn : (0 : ℝ) ≤ M_const := by unfold M_const; norm_num
        nlinarith [hx_cov p]
      _ = ∑ p ∈ Q, ∑ K ∈ validConfigs R_p v (13 / 4) p, x p K * M_const := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun K _ => mul_comm _ _)
      _ ≤ ∑ p ∈ Q, ∑ K ∈ validConfigs R_p v (13 / 4) p, x p K * ∑ i ∈ K, z i := by
        refine Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun K hK => ?_))
        exact mul_le_mul_of_nonneg_left (hconfig_ge p hp K hK) (hx_nn p K)
      _ = ∑ i : R, z i * ∑ p ∈ Q, ∑ K ∈ (validConfigs R_p v (13 / 4) p).filter (i ∈ ·), x p K := by
        have hinner : ∀ p : P,
            ∑ K ∈ validConfigs R_p v (13 / 4) p, x p K * ∑ i ∈ K, z i =
            ∑ i : R, z i * ∑ K ∈ (validConfigs R_p v (13 / 4) p).filter (i ∈ ·), x p K := by
          intro p
          have h1 : ∀ K ∈ validConfigs R_p v (13 / 4) p,
              x p K * ∑ i ∈ K, z i = ∑ i : R, if i ∈ K then z i * x p K else 0 := by
            intro K _
            rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
            refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, Finset.sum_filter]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ i : R, z i * ∑ p : P, ∑ K ∈ (validConfigs R_p v (13 / 4) p).filter (i ∈ ·), x p K := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (hz_nn i)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q)
          (fun p _ _ => Finset.sum_nonneg (fun K _ => hx_nn p K))
      _ ≤ ∑ i : R, z i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        nlinarith [hz_nn i, hx_cap i]
      _ ≤ M_const * (etaQ : ℝ) := hz_total
  have hQ_le_eta : Q.card ≤ etaQ := by
    have hM_pos : (0 : ℝ) < M_const := by unfold M_const; norm_num
    have hreal : (Q.card : ℝ) ≤ (etaQ : ℝ) := le_of_mul_le_mul_left hdouble hM_pos
    exact_mod_cast hreal
  exact Nat.cast_le.mpr hQ_le_eta

/-- Normalized main theorem: CLP feasibility at `13/4` implies a disjoint integral allocation
giving every player value at least `1`. -/
theorem hasIntegralAllocation_normalized (R_p : P → Finset R) (v : R → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hCLP : CLPFeasible R_p v (13 / 4)) :
    HasIntegralAllocation R_p v 1 := by
  have htrans := topological_transversal (conflictGraph R_p v) (fun u => u.1.1)
    (fun Q => eta_ge_card_normalized R_p v hv hCLP Q)
  rcases htrans with ⟨I, hI_ind, hI_cov⟩
  let pick : P → BundleVert R_p v := fun p => (hI_cov p).choose
  have hpick_mem : ∀ p, pick p ∈ I := fun p => (hI_cov p).choose_spec.1
  have hpick_cls : ∀ p, (pick p).1.1 = p := fun p => (hI_cov p).choose_spec.2
  refine ⟨fun p => (pick p).1.2, ?_, ?_, ?_⟩
  · intro p
    have hbdl := (pick p).2
    rw [hpick_cls p] at hbdl
    exact hbdl.1
  · intro p q hpq
    have hnadj := hI_ind (pick p) (hpick_mem p) (pick q) (hpick_mem q)
    by_contra hnd
    exact hnadj ⟨by rw [hpick_cls p, hpick_cls q]; exact hpq, hnd⟩
  · intro p
    exact (pick p).2.2.1

/-- Theorem 1 (`thm:main`): Configuration LP integrality gap is at most `13/4 = 3.25`
for the Santa Claus problem (restricted max-min fair allocation). -/
theorem santa_claus_clp_gap_13_4 (R_p : P → Finset R) (v : R → ℝ) (hv : ∀ i, 0 ≤ v i)
    {T : ℝ} (hT : 0 < T) (hCLP : CLPFeasible R_p v T) :
    HasIntegralAllocation R_p v ((4 / 13 : ℝ) * T) := by
  have hv' : ∀ i : R, 0 ≤ (13 / (4 * T)) * v i := fun i => by
    have : 0 ≤ 13 / (4 * T) := by positivity
    exact mul_nonneg this (hv i)
  have hCLP' := clpFeasible_rescale hT hCLP
  have halloc' := hasIntegralAllocation_normalized R_p _ hv' hCLP'
  exact hasIntegralAllocation_of_rescaled hT halloc'

end MainProof

end SantaClaus134

end
end
