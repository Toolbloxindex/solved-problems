module

public import PosetNeighbors0311.ExpSpacing

@[expose] public section

namespace PosetNeighbors0311

open MeasureTheory Set Filter Finset Classical
open scoped ENNReal NNReal Topology BigOperators

private lemma rank_linExtDual {P : Type*} [Fintype P] [PartialOrder P] (f : LinExt P) (x : P) :
    rank (linExtDual P f) (OrderDual.toDual x) = Fintype.card P + 1 - rank f x := by
  have hx := (f.1 x).isLt
  show (Fintype.card P - 1 - (f.1 x).val) + 1 = Fintype.card P + 1 - ((f.1 x).val + 1)
  omega

private lemma rank_linExtEquivOfOrderIso {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : P ≃o Q) (f : LinExt P) (x : P) :
    rank (linExtEquivOfOrderIso e f) (e x) = rank f x := by
  simp [linExtEquivOfOrderIso, rank]

private lemma exists_pred_eq_predRank {P : Type*} [Fintype P] [PartialOrder P]
    (f : LinExt P) {x : P} (h : (predSet x).Nonempty) :
    ∃ u ∈ predSet x, rank f u = predRank f x := by
  unfold predRank
  simp only [h, ↓reduceDIte]
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup' h (fun u => rank f u)
  exact ⟨u, hu, heq.symm⟩

private lemma predRank_eq_zero_of_empty {P : Type*} [Fintype P] [PartialOrder P]
    (f : LinExt P) {x : P} (h : ¬ (predSet x).Nonempty) :
    predRank f x = 0 := by
  unfold predRank
  simp [h]

private lemma eraseExt_insertExt {P : Type*} [Fintype P] [PartialOrder P]
    (x : P) (g : LinExt {u : P // u ≠ x}) (k : Fin (legalSlots x g)) :
    eraseExt x (insertExt x g k) = g :=
  congrArg Sigma.fst ((eraseInsertEquiv x).right_inv ⟨g, k⟩)

private lemma rank_eraseExt_of_gt {P : Type*} [Fintype P] [PartialOrder P]
    (x : P) (f : LinExt P) (u : {u : P // u ≠ x}) (h : rank f x < rank f u.1) :
    rank (eraseExt x f) u + 1 = rank f u.1 := by
  have hnot : ¬ (f.1 u.1).val < (f.1 x).val := by simp only [rank] at h; omega
  simp only [rank, eraseExt_val, hnot, ↓reduceIte]
  simp only [rank] at h; omega

/-!
## Part 1: Deletion Monotonicity (Lemma 2.1(iii))
-/

/-- Upper ceiling for reinserting a minimal element `u` into an unpinned configuration on `P \ {u}`. -/
noncomputable def upperBoundMin {P : Type*} [Fintype P] [PartialOrder P]
    (u : P) (w : Option {z : P // z ≠ u} → ℝ) : ℝ :=
  Finset.fold min (w none)
    (fun z : {z : P // z ≠ u} => if u < z.1 then w (some z) else w none) Finset.univ

private lemma upperBoundMin_le_none {P : Type*} [Fintype P] [PartialOrder P]
    (u : P) (w : Option {z : P // z ≠ u} → ℝ) :
    upperBoundMin u w ≤ w none := by
  unfold upperBoundMin
  have h : ∀ (s : Finset {z : P // z ≠ u}),
      Finset.fold min (w none) (fun z => if u < z.1 then w (some z) else w none) s ≤ w none := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact (min_le_right _ _).trans ih
  exact h Finset.univ

private lemma upperBoundMin_le_of_lt {P : Type*} [Fintype P] [PartialOrder P]
    (u : P) (w : Option {z : P // z ≠ u} → ℝ)
    {z : {z : P // z ≠ u}} (hz : u < z.1) :
    upperBoundMin u w ≤ w (some z) := by
  unfold upperBoundMin
  have h : ∀ (s : Finset {z : P // z ≠ u}), z ∈ s →
      Finset.fold min (w none) (fun z' => if u < z'.1 then w (some z') else w none) s ≤
        w (some z) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => cases hs
    | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp only [hz, ↓reduceIte]
          exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hs')
  exact h Finset.univ (Finset.mem_univ z)

private lemma le_upperBoundMin_iff {P : Type*} [Fintype P] [PartialOrder P]
    (u : P) (w : Option {z : P // z ≠ u} → ℝ) (t : ℝ) :
    t ≤ upperBoundMin u w ↔
      t ≤ w none ∧ ∀ z : {z : P // z ≠ u}, u < z.1 → t ≤ w (some z) := by
  constructor
  · intro h
    exact ⟨h.trans (upperBoundMin_le_none u w), fun z hz => h.trans (upperBoundMin_le_of_lt u w hz)⟩
  · rintro ⟨hnone, hlt⟩
    unfold upperBoundMin
    have h : ∀ (s : Finset {z : P // z ≠ u}),
        t ≤ Finset.fold min (w none) (fun z => if u < z.1 then w (some z) else w none) s := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hnone
      | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          refine le_min ?_ ih
          split_ifs with hlt'
          · exact hlt a hlt'
          · exact hnone
    exact h Finset.univ

private lemma measurable_upperBoundMin {P : Type*} [Fintype P] [PartialOrder P]
    (u : P) :
    Measurable (upperBoundMin u) := by
  unfold upperBoundMin
  have h : ∀ (s : Finset {z : P // z ≠ u}),
      Measurable fun w : Option {z : P // z ≠ u} → ℝ =>
        Finset.fold min (w none) (fun z => if u < z.1 then w (some z) else w none) s := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using measurable_pi_apply (none : Option {z : P // z ≠ u})
    | insert a s ha ih =>
        have heq : (fun w : Option {z : P // z ≠ u} → ℝ =>
            Finset.fold min (w none) (fun z => if u < z.1 then w (some z) else w none)
              (insert a s)) =
            fun w => min (if u < a.1 then w (some a) else w none)
              (Finset.fold min (w none) (fun z => if u < z.1 then w (some z) else w none) s) := by
          ext w; rw [Finset.fold_insert ha]
        rw [heq]
        refine Measurable.min ?_ ih
        by_cases hlt : u < a.1
        · simp only [hlt, ↓reduceIte]; exact measurable_pi_apply _
        · simp only [hlt, ↓reduceIte]; exact measurable_pi_apply _
  exact h Finset.univ

private lemma monotone_upperBoundMin {P : Type*} [Fintype P] [PartialOrder P]
    (u : P) :
    Monotone (upperBoundMin u) := by
  intro w₁ w₂ hw
  rw [le_upperBoundMin_iff]
  exact ⟨(upperBoundMin_le_none u w₁).trans (hw none),
    fun z hz => (upperBoundMin_le_of_lt u w₁ hz).trans (hw (some z))⟩

/-- Probability of `Z_v ≤ t` in the unpinned model equals `E[erlangCDF (rank f v) t]`. -/
lemma unpinned_prob_le_eq {P : Type*} [Fintype P] [PartialOrder P] [Nonempty P]
    (v : P) (t : ℝ) :
    (∫⁻ w : Option P → ℝ,
      {w | w (some v) ≤ t}.indicator (unpinnedDensity P) w ∂volume).toReal / (linExtCard P : ℝ) =
      expect P (fun f : LinExt P => erlangCDF (rank f v) t) := by
  have hcell := lintegral_unpinned (P := P)
    ({w : Option P → ℝ | w (some v) ≤ t}.indicator (fun _ => 1))
    (measurable_const.indicator (measurableSet_le (measurable_pi_apply _) measurable_const))
  have hlhs : (fun w : Option P → ℝ =>
      {w | w (some v) ≤ t}.indicator (fun _ => 1) w * unpinnedDensity P w) =
      {w | w (some v) ≤ t}.indicator (unpinnedDensity P) := by
    ext w; by_cases h : w (some v) ≤ t <;> simp [h]
  rw [hlhs] at hcell
  have hterm : ∀ f : LinExt P,
      ∫⁻ g : Fin (Fintype.card P + 1) → ℝ,
        {w | w (some v) ≤ t}.indicator (fun _ => 1) (unpinnedMap f g) *
          expWeight (Fintype.card P + 1) g ∂volume =
      ENNReal.ofReal (erlangCDF (rank f v) t) := by
    intro f
    let S : Finset (Fin (Fintype.card P + 1)) :=
      Finset.univ.filter fun i => i.val ≤ (f.1 v).val
    have hS_card : S.card = rank f v := by
      have hcard : S.card = (Finset.range ((f.1 v).val + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
          (fun i₁ _ i₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; have := (f.1 v).isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := Finset.mem_range.mp hk; dsimp only; omega⟩, rfl⟩)
      rw [hcard, Finset.card_range]
      rfl
    have hS_ne : S.Nonempty := ⟨(f.1 v).castSucc, by simp [S]⟩
    have hrew : (fun g : Fin (Fintype.card P + 1) → ℝ =>
        {w | w (some v) ≤ t}.indicator (fun _ => 1) (unpinnedMap f g) *
          expWeight (Fintype.card P + 1) g) =
        {g | ∑ i ∈ S, g i ≤ t}.indicator (expWeight (Fintype.card P + 1)) := by
      ext g
      by_cases h : ∑ i ∈ S, g i ≤ t
      · have hg : g ∈ {g : Fin (Fintype.card P + 1) → ℝ | ∑ i ∈ S, g i ≤ t} := h
        have h' : unpinnedMap f g ∈ {w | w (some v) ≤ t} := by
          change unpinnedMap f g (some v) ≤ t
          rwa [unpinnedMap_some]
        simp [Set.indicator_of_mem hg, Set.indicator_of_mem h']
      · have hg : g ∉ {g : Fin (Fintype.card P + 1) → ℝ | ∑ i ∈ S, g i ≤ t} := h
        have h' : unpinnedMap f g ∉ {w | w (some v) ≤ t} := by
          change ¬ unpinnedMap f g (some v) ≤ t
          rwa [unpinnedMap_some]
        simp [Set.indicator_of_notMem hg, Set.indicator_of_notMem h']
    rw [hrew, lintegral_expWeight_subset_sum_le hS_ne t, hS_card]
  simp_rw [hterm] at hcell
  rw [← ENNReal.ofReal_sum_of_nonneg fun f _ => erlangCDF_nonneg _ _] at hcell
  rw [hcell, ENNReal.toReal_ofReal (Finset.sum_nonneg fun f _ => erlangCDF_nonneg _ _)]
  rfl

/-- Limit of `E[erlangCDF (rank f v) t] / t` as `t → 0+` equals `Pr(rank f v = 1)`. -/
lemma tendsto_unpinned_prob_le_div_t {P : Type*} [Fintype P] [PartialOrder P] [Nonempty P]
    (v : P) :
    Tendsto (fun t : ℝ => expect P (fun f : LinExt P => erlangCDF (rank f v) t) / t)
      (𝓝[>] 0) (𝓝 (prob P (fun f : LinExt P => rank f v = 1))) := by
  classical
  have hterm : ∀ f : LinExt P,
      Tendsto (fun t : ℝ => erlangCDF (rank f v) t / t) (𝓝[>] 0)
        (𝓝 (if rank f v = 1 then (1 : ℝ) else 0)) := by
    intro f
    by_cases h1 : rank f v = 1
    · simpa [h1] using tendsto_erlangCDF_div_t_one
    · have hge2 : 2 ≤ rank f v := by
        have := rank_pos f v; omega
      simpa [h1] using tendsto_erlangCDF_div_t_ge_two hge2
  have hsum := (tendsto_finset_sum_aux Finset.univ fun f _ => hterm f).div_const (linExtCard P : ℝ)
  have htarget : (∑ f : LinExt P, if rank f v = 1 then (1 : ℝ) else 0) / (linExtCard P : ℝ) =
      prob P (fun f : LinExt P => rank f v = 1) := by
    rw [prob_eq_expect]; rfl
  rw [htarget] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  unfold expect
  rw [Finset.sum_div, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => by ring

/-- **Lemma 2.1(iii) (minimal deletion):** Deleting a minimal element `u` weakly increases
`Pr(rank v = 1)` for every remaining element `v ≠ u`. -/
theorem lem_deletion_min {P : Type*} [Fintype P] [PartialOrder P]
    {u v : P} (hu : ∀ z : P, ¬ z < u) (hv : v ≠ u) :
    prob P (fun f : LinExt P => rank f v = 1) ≤
      prob {z : P // z ≠ u} (fun f : LinExt {z : P // z ≠ u} => rank f ⟨v, hv⟩ = 1) := by
  classical
  let P' := {z : P // z ≠ u}
  have : Nonempty P := ⟨u⟩
  have : Nonempty P' := ⟨⟨v, hv⟩⟩
  let eOpt : Option P' ≃ {o : Option P // o ≠ some u} :=
    { toFun := fun
        | none => ⟨none, by simp⟩
        | some z => ⟨some z.1, fun h => z.2 (Option.some.inj h)⟩
      invFun := fun
        | ⟨none, _⟩ => none
        | ⟨some z, hz⟩ => some ⟨z, fun h => hz (by rw [h])⟩
      left_inv := fun
        | none => rfl
        | some z => rfl
      right_inv := fun
        | ⟨none, _⟩ => rfl
        | ⟨some z, hz⟩ => rfl }
  let m := Fintype.card (Option P')
  let eFin : Option P' ≃ Fin m := Fintype.equivFin (Option P')
  let eAll : Fin (m + 1) ≃ Option P :=
    { toFun := Fin.cases (some u) (fun j => (eOpt (eFin.symm j)).1)
      invFun := fun o => if h : o = some u then 0 else (eFin (eOpt.symm ⟨o, h⟩)).succ
      left_inv := fun k => by
        refine Fin.cases ?_ ?_ k
        · simp
        · intro j
          have hne : (eOpt (eFin.symm j)).1 ≠ some u := (eOpt (eFin.symm j)).2
          simp [hne]
      right_inv := fun o => by
        by_cases h : o = some u
        · simp [h]
        · simp [h] }
  let e1 : (Option P → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) eAll.symm
  have hmp1 := volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) eAll.symm
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmpSplit := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmpSplit' : MeasurePreserving eSplit volume (volume.prod volume) := by
    rwa [Measure.volume_eq_prod] at hmpSplit
  let eRest : (Fin m → ℝ) ≃ᵐ (Option P' → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Option P' => ℝ) eFin.symm
  have hmpRest := volume_measurePreserving_piCongrLeft (fun _ : Option P' => ℝ) eFin.symm
  let e : (Option P → ℝ) ≃ᵐ ℝ × (Option P' → ℝ) :=
    (e1.trans eSplit).trans ((MeasurableEquiv.refl ℝ).prodCongr eRest)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    ((MeasurePreserving.id volume).prod hmpRest).comp (hmpSplit'.comp hmp1)
  -- Disintegrate `unpinnedDensity P` along coordinate `some u`.
  have hdisint : ∀ (Ψ : (Option P' → ℝ) → ℝ≥0∞), Measurable Ψ →
      ∫⁻ z : Option P → ℝ, Ψ (fun o => z (eOpt o).1) * unpinnedDensity P z ∂volume =
        ∫⁻ w : Option P' → ℝ,
          Ψ w * ENNReal.ofReal (upperBoundMin u w) * unpinnedDensity P' w ∂volume := by
    intro Ψ hΨ
    have hm_arg : Measurable (fun z : Option P → ℝ => fun o : Option P' => z (eOpt o).1) :=
      measurable_pi_iff.mpr fun o => measurable_pi_apply _
    have hm_lhs : Measurable (fun z : Option P → ℝ =>
        Ψ (fun o => z (eOpt o).1) * unpinnedDensity P z) :=
      (hΨ.comp hm_arg).mul (measurable_unpinnedDensity P)
    rw [← hmp.symm.lintegral_comp hm_lhs]
    have hm_comp : Measurable fun p : ℝ × (Option P' → ℝ) =>
        Ψ (fun o => e.symm p (eOpt o).1) * unpinnedDensity P (e.symm p) :=
      hm_lhs.comp e.symm.measurable
    rw [lintegral_prod_symm _ hm_comp.aemeasurable]
    refine lintegral_congr fun w => ?_
    have hrest_eq : ∀ s : ℝ, (fun o : Option P' => e.symm (s, w) (eOpt o).1) = w := by
      intro s; ext o
      have hne : (eOpt o).1 ≠ some u := (eOpt o).2
      have hinv : eAll.symm (eOpt o).1 = (eFin o).succ := by simp [eAll, hne]
      simp [e, e1, eSplit, eRest, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piFinSuccAbove,
        MeasurableEquiv.prodCongr, Equiv.prodCongr, hinv]
    have hsu_eq : ∀ s : ℝ, e.symm (s, w) (some u) = s := by
      intro s
      have hinv : eAll.symm (some u) = 0 := by simp [eAll]
      simp [e, e1, eSplit, eRest, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piFinSuccAbove,
        MeasurableEquiv.prodCongr, Equiv.prodCongr, hinv]
    have hcone_iff : ∀ s : ℝ, e.symm (s, w) ∈ UnpinnedCone P ↔
        w ∈ UnpinnedCone P' ∧ 0 ≤ s ∧ s ≤ upperBoundMin u w := by
      intro s
      have hnone : e.symm (s, w) none = w none := by
        simpa [eOpt] using congrFun (hrest_eq s) none
      have hsome : ∀ z : P', e.symm (s, w) (some z.1) = w (some z) := fun z => by
        simpa [eOpt] using congrFun (hrest_eq s) (some z)
      constructor
      · intro h
        refine ⟨⟨fun z => ?_, fun z₁ z₂ hz => ?_⟩, ?_, ?_⟩
        · rw [← hsome z, ← hnone]; exact h.1 z.1
        · rw [← hsome z₁, ← hsome z₂]; exact h.2 z₁.1 z₂.1 hz
        · rw [← hsu_eq s]; exact (h.1 u).1
        · rw [le_upperBoundMin_iff]
          refine ⟨?_, fun z hz => ?_⟩
          · rw [← hsu_eq s, ← hnone]; exact (h.1 u).2
          · rw [← hsu_eq s, ← hsome z]; exact h.2 u z.1 (le_of_lt hz)
      · rintro ⟨hw, hs0, hsup⟩
        rw [le_upperBoundMin_iff] at hsup
        refine ⟨fun x => ?_, fun x y hxy => ?_⟩
        · by_cases hx : x = u
          · subst hx; rw [hsu_eq s, hnone]; exact ⟨hs0, hsup.1⟩
          · rw [hsome ⟨x, hx⟩, hnone]; exact hw.1 ⟨x, hx⟩
        · by_cases hx : x = u <;> by_cases hy : y = u
          · subst hx; subst hy; exact le_rfl
          · subst hx
            have hlt : x < y := lt_of_le_of_ne hxy (Ne.symm hy)
            rw [hsu_eq s, hsome ⟨y, hy⟩]; exact hsup.2 ⟨y, hy⟩ hlt
          · subst hy
            have hlt : x < y := lt_of_le_of_ne hxy hx
            exact (hu x hlt).elim
          · rw [hsome ⟨x, hx⟩, hsome ⟨y, hy⟩]; exact hw.2 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    by_cases hw : w ∈ UnpinnedCone P'
    · have hnn : 0 ≤ upperBoundMin u w := by
        rw [le_upperBoundMin_iff]
        have hnone_nn : 0 ≤ w none := le_trans (hw.1 ⟨v, hv⟩).1 (hw.1 ⟨v, hv⟩).2
        exact ⟨hnone_nn, fun z _ => (hw.1 z).1⟩
      have hpt : ∀ s : ℝ,
          Ψ (fun o => e.symm (s, w) (eOpt o).1) * unpinnedDensity P (e.symm (s, w)) =
          (Set.Icc (0 : ℝ) (upperBoundMin u w)).indicator
            (fun _ => Ψ w * ENNReal.ofReal (Real.exp (-w none))) s := by
        intro s
        rw [hrest_eq s]
        have hnone : e.symm (s, w) none = w none := by
          simpa [eOpt] using congrFun (hrest_eq s) none
        by_cases hs : s ∈ Set.Icc (0 : ℝ) (upperBoundMin u w)
        · have hmem : e.symm (s, w) ∈ UnpinnedCone P := (hcone_iff s).mpr ⟨hw, hs.1, hs.2⟩
          simp [unpinnedDensity, Set.indicator_of_mem hmem, Set.indicator_of_mem hs, hnone]
        · have hnot : e.symm (s, w) ∉ UnpinnedCone P := fun h => by
            have := (hcone_iff s).mp h
            exact hs ⟨this.2.1, this.2.2⟩
          simp [unpinnedDensity, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
      simp_rw [hpt]
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero]
      simp only [unpinnedDensity, Set.indicator_of_mem hw]
      ring
    · have hpt : ∀ s : ℝ,
          Ψ (fun o => e.symm (s, w) (eOpt o).1) * unpinnedDensity P (e.symm (s, w)) = 0 := by
        intro s
        have hnot : e.symm (s, w) ∉ UnpinnedCone P := fun h => hw ((hcone_iff s).mp h).1
        simp [unpinnedDensity, Set.indicator_of_notMem hnot]
      simp_rw [hpt]
      rw [lintegral_zero]
      simp [unpinnedDensity, Set.indicator_of_notMem hw]
  -- Apply continuous FKG on `Option P' → ℝ` for every `t > 0`.
  have hpoint : ∀ t : ℝ, 0 < t →
      expect P (fun f : LinExt P => erlangCDF (rank f v) t) ≤
        expect P' (fun f : LinExt P' => erlangCDF (rank f ⟨v, hv⟩) t) := by
    intro t _
    let gt : (Option P' → ℝ) → ℝ≥0∞ :=
      {w : Option P' → ℝ | w (some ⟨v, hv⟩) ≤ t}.indicator (fun _ => 1)
    have hgt_m : Measurable gt :=
      measurable_const.indicator (measurableSet_le (measurable_pi_apply _) measurable_const)
    have hgt_anti : Antitone gt := by
      intro w₁ w₂ hw
      by_cases h₂ : w₂ (some ⟨v, hv⟩) ≤ t
      · have h₁ : w₁ (some ⟨v, hv⟩) ≤ t := (hw (some ⟨v, hv⟩)).trans h₂
        simp [gt, h₁, h₂]
      · simp [gt, h₂]
    let f_up : (Option P' → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (upperBoundMin u w)
    have hf_m : Measurable f_up := ENNReal.measurable_ofReal.comp (measurable_upperBoundMin u)
    have hf_mono : Monotone f_up := fun _ _ hw => ENNReal.ofReal_le_ofReal (monotone_upperBoundMin u hw)
    have hfkg := fkg_ennreal_anti_fintype (measurable_unpinnedDensity P') hf_m hgt_m
      unpinnedDensity_logSupermodular hf_mono hgt_anti
    have h1 := hdisint gt hgt_m
    have h2 := hdisint (fun _ => 1) measurable_const
    have h1' : ∫⁻ w : Option P' → ℝ, f_up w * gt w * unpinnedDensity P' w ∂volume =
        ∫⁻ z : Option P → ℝ, {z | z (some v) ≤ t}.indicator (unpinnedDensity P) z ∂volume := by
      have hcomm : (fun w : Option P' → ℝ => f_up w * gt w * unpinnedDensity P' w) =
          fun w => gt w * f_up w * unpinnedDensity P' w := by ext w; ring
      rw [hcomm, ← h1]
      congr 1; ext z
      by_cases h : z (some v) ≤ t
      · simp [gt, eOpt, h]
      · simp [gt, eOpt, h]
    have h2' : ∫⁻ w : Option P' → ℝ, f_up w * unpinnedDensity P' w ∂volume =
        (linExtCard P : ℝ≥0∞) := by
      have heq : (fun w : Option P' → ℝ => f_up w * unpinnedDensity P' w) =
          fun w => 1 * f_up w * unpinnedDensity P' w := by ext w; ring
      rw [heq, ← h2]
      simpa using lintegral_unpinnedDensity (P := P)
    have h3' : ∫⁻ w : Option P' → ℝ, gt w * unpinnedDensity P' w ∂volume =
        ∫⁻ w : Option P' → ℝ, {w | w (some ⟨v, hv⟩) ≤ t}.indicator (unpinnedDensity P') w ∂volume := by
      congr 1; ext w; by_cases h : w (some ⟨v, hv⟩) ≤ t <;> simp [gt, h]
    rw [h1', h2', h3', lintegral_unpinnedDensity (P := P')] at hfkg
    have htop1 : ∫⁻ w : Option P' → ℝ,
        {w | w (some ⟨v, hv⟩) ≤ t}.indicator (unpinnedDensity P') w ∂volume ≠ ⊤ := by
      have hle : ∫⁻ w : Option P' → ℝ,
          {w | w (some ⟨v, hv⟩) ≤ t}.indicator (unpinnedDensity P') w ∂volume ≤
          ∫⁻ w, unpinnedDensity P' w ∂volume :=
        lintegral_mono fun w => Set.indicator_le_self _ _ w
      rw [lintegral_unpinnedDensity] at hle
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top htop1 (ENNReal.natCast_ne_top _)) hfkg
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
    rw [← unpinned_prob_le_eq (P := P) v t, ← unpinned_prob_le_eq (P := P') ⟨v, hv⟩ t]
    have hEP : (0 : ℝ) < (linExtCard P : ℝ) := Nat.cast_pos.mpr (linExtCard_pos (P := P))
    have hEP' : (0 : ℝ) < (linExtCard P' : ℝ) := Nat.cast_pos.mpr (linExtCard_pos (P := P'))
    rw [div_le_div_iff₀ hEP hEP']
    exact hreal
  refine le_of_tendsto_of_tendsto
    (tendsto_unpinned_prob_le_div_t (P := P) v)
    (tendsto_unpinned_prob_le_div_t (P := P') ⟨v, hv⟩) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_le_div_of_nonneg_right (hpoint t ht) (le_of_lt ht)

/-- **Lemma 2.1(iii) (maximal deletion, dual):** Deleting a maximal element `u` weakly increases
`Pr(rank v = |P|)` for every remaining element `v ≠ u`. -/
theorem lem_deletion_max {P : Type*} [Fintype P] [PartialOrder P]
    {u v : P} (hu : ∀ z : P, ¬ u < z) (hv : v ≠ u) :
    prob P (fun f : LinExt P => rank f v = Fintype.card P) ≤
      prob {z : P // z ≠ u} (fun f : LinExt {z : P // z ≠ u} => rank f ⟨v, hv⟩ = Fintype.card {z : P // z ≠ u}) := by
  let uD : Pᵒᵈ := OrderDual.toDual u
  let vD : Pᵒᵈ := OrderDual.toDual v
  have huD : ∀ z : Pᵒᵈ, ¬ z < uD := fun z hz => hu (OrderDual.ofDual z) hz
  have hvD : vD ≠ uD := fun h => hv (congrArg OrderDual.ofDual h)
  have hdel := lem_deletion_min (P := Pᵒᵈ) huD hvD
  have h1 : prob P (fun f : LinExt P => rank f v = Fintype.card P) =
      prob Pᵒᵈ (fun f : LinExt Pᵒᵈ => rank f vD = 1) := by
    rw [prob_eq_expect, prob_eq_expect]
    unfold expect
    have hcard : linExtCard P = linExtCard Pᵒᵈ := Fintype.card_congr (linExtDual (P := P))
    rw [hcard]
    congr 1
    refine Fintype.sum_equiv (linExtDual P) _ _ fun f => ?_
    have hrk : rank (linExtDual P f) vD = Fintype.card P + 1 - rank f v := rank_linExtDual f v
    have hle : rank f v ≤ Fintype.card P := rank_le_card f v
    have hpos : 1 ≤ rank f v := rank_pos f v
    have hiff : rank f v = Fintype.card P ↔ rank (linExtDual P f) vD = 1 := by omega
    simp [hiff]
  let eSub : {z : P // z ≠ u}ᵒᵈ ≃o {z : Pᵒᵈ // z ≠ uD} :=
    { toFun := fun z => ⟨OrderDual.toDual (OrderDual.ofDual z).1, fun h =>
        (OrderDual.ofDual z).2 (congrArg OrderDual.ofDual h)⟩
      invFun := fun z => OrderDual.toDual ⟨OrderDual.ofDual z.1, fun h =>
        z.2 (OrderDual.ofDual.injective h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have h2 : prob {z : P // z ≠ u} (fun f : LinExt {z : P // z ≠ u} =>
        rank f ⟨v, hv⟩ = Fintype.card {z : P // z ≠ u}) =
      prob {z : Pᵒᵈ // z ≠ uD} (fun f : LinExt {z : Pᵒᵈ // z ≠ uD} => rank f ⟨vD, hvD⟩ = 1) := by
    let eLin := (linExtDual {z : P // z ≠ u}).trans (linExtEquivOfOrderIso eSub)
    rw [prob_eq_expect, prob_eq_expect]
    unfold expect
    have hcard : linExtCard {z : P // z ≠ u} = linExtCard {z : Pᵒᵈ // z ≠ uD} :=
      Fintype.card_congr eLin
    rw [hcard]
    congr 1
    refine Fintype.sum_equiv eLin _ _ fun f => ?_
    have hrk : rank (eLin f) ⟨vD, hvD⟩ = Fintype.card {z : P // z ≠ u} + 1 - rank f ⟨v, hv⟩ := by
      have hsub_val : eSub (OrderDual.toDual ⟨v, hv⟩) = ⟨vD, hvD⟩ := rfl
      have h1' : rank (linExtEquivOfOrderIso eSub (linExtDual {z : P // z ≠ u} f))
            (eSub (OrderDual.toDual ⟨v, hv⟩)) =
          rank (linExtDual {z : P // z ≠ u} f) (OrderDual.toDual ⟨v, hv⟩) :=
        rank_linExtEquivOfOrderIso eSub (linExtDual {z : P // z ≠ u} f) (OrderDual.toDual ⟨v, hv⟩)
      rw [hsub_val] at h1'
      exact h1'.trans (rank_linExtDual f ⟨v, hv⟩)
    have hle : rank f ⟨v, hv⟩ ≤ Fintype.card {z : P // z ≠ u} := rank_le_card f ⟨v, hv⟩
    have hpos : 1 ≤ rank f ⟨v, hv⟩ := rank_pos f ⟨v, hv⟩
    have hiff : rank f ⟨v, hv⟩ = Fintype.card {z : P // z ≠ u} ↔ rank (eLin f) ⟨vD, hvD⟩ = 1 := by
      omega
    by_cases h : rank f ⟨v, hv⟩ = Fintype.card {z : P // z ≠ u}
    · have h' := hiff.mp h; simp only [h, h', ↓reduceIte]
    · have h' : ¬ rank (eLin f) ⟨vD, hvD⟩ = 1 := fun hc => h (hiff.mpr hc)
      simp only [h, h', ↓reduceIte]
  rw [h1, h2]
  exact hdel

/-!
## Part 2: General Pinned Negative Correlation & Marked Insertion (Lemma 2.1(iv))
-/

/-- Predecessor-ceiling time `T_m(z) = max({l} ∪ {Z_u : u < m})` in the spacing model pinned at `m`. -/
noncomputable def predTimePin {Q : Type*} [Fintype Q] [PartialOrder Q]
    (m : Q) (z : PinCoord Q m → ℝ) : ℝ :=
  Finset.fold max (z (some none))
    (fun u : {u : Q // u ≠ m} => if u.1 < m then z (some (some u)) else z (some none)) Finset.univ

private lemma measurable_predTimePin {Q : Type*} [Fintype Q] [PartialOrder Q]
    (m : Q) : Measurable (predTimePin m) := by
  unfold predTimePin
  have h : ∀ s : Finset {u : Q // u ≠ m},
      Measurable fun z : PinCoord Q m → ℝ =>
        Finset.fold max (z (some none))
          (fun u => if u.1 < m then z (some (some u)) else z (some none)) s := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using measurable_pi_apply (some none : PinCoord Q m)
    | insert a s ha ih =>
        have heq : (fun z : PinCoord Q m → ℝ =>
            Finset.fold max (z (some none))
              (fun u => if u.1 < m then z (some (some u)) else z (some none)) (insert a s)) =
            fun z => max (if a.1 < m then z (some (some a)) else z (some none))
              (Finset.fold max (z (some none))
                (fun u => if u.1 < m then z (some (some u)) else z (some none)) s) := by
          ext z; rw [Finset.fold_insert ha]
        rw [heq]
        refine Measurable.max ?_ ih
        by_cases hlt : a.1 < m
        · simp only [hlt, ↓reduceIte]; exact measurable_pi_apply _
        · simp only [hlt, ↓reduceIte]; exact measurable_pi_apply _
  exact h Finset.univ

private lemma monotone_predTimePin {Q : Type*} [Fintype Q] [PartialOrder Q]
    (m : Q) : Monotone (predTimePin m) := by
  intro z₁ z₂ hz
  unfold predTimePin
  have h : ∀ s : Finset {u : Q // u ≠ m},
      Finset.fold max (z₁ (some none))
        (fun u => if u.1 < m then z₁ (some (some u)) else z₁ (some none)) s ≤
      Finset.fold max (z₂ (some none))
        (fun u => if u.1 < m then z₂ (some (some u)) else z₂ (some none)) s := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hz (some none)
    | insert a s ha ih =>
        rw [Finset.fold_insert ha, Finset.fold_insert ha]
        refine max_le_max ?_ ih
        split_ifs
        · exact hz (some (some a))
        · exact hz (some none)
  exact h Finset.univ

private lemma predTimePin_le_iff {Q : Type*} [Fintype Q] [PartialOrder Q]
    (m : Q) (z : PinCoord Q m → ℝ) (c : ℝ) :
    predTimePin m z ≤ c ↔
      z (some none) ≤ c ∧ ∀ u : {u : Q // u ≠ m}, u.1 < m → z (some (some u)) ≤ c := by
  unfold predTimePin
  constructor
  · intro h
    have hnone : ∀ s : Finset {u : Q // u ≠ m},
        z (some none) ≤ Finset.fold max (z (some none))
          (fun u => if u.1 < m then z (some (some u)) else z (some none)) s := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
    have hmem : ∀ (s : Finset {u : Q // u ≠ m}) (u : {u : Q // u ≠ m}),
        u ∈ s → u.1 < m → z (some (some u)) ≤ Finset.fold max (z (some none))
          (fun u' => if u'.1 < m then z (some (some u')) else z (some none)) s := by
      intro s u hu hlt
      induction s using Finset.induction_on with
      | empty => cases hu
      | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · simp only [hlt, ↓reduceIte]; exact le_max_left _ _
          · exact (ih hu').trans (le_max_right _ _)
    exact ⟨(hnone Finset.univ).trans h, fun u hu => (hmem Finset.univ u (Finset.mem_univ u) hu).trans h⟩
  · rintro ⟨hnone, hlt⟩
    have h : ∀ s : Finset {u : Q // u ≠ m},
        Finset.fold max (z (some none))
          (fun u => if u.1 < m then z (some (some u)) else z (some none)) s ≤ c := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hnone
      | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          refine max_le ?_ ih
          split_ifs with h'
          · exact hlt a h'
          · exact hnone
    exact h Finset.univ

/-- On any positive gap vector `g`, `predTimePin m (pinnedMap m f g)` equals minus the sum of
the `rank f m - predRank f m` gaps immediately preceding `m`. -/
private lemma predTimePin_pinnedMap {Q : Type*} [Fintype Q] [PartialOrder Q]
    (m : Q) (f : LinExt Q)
    {g : Fin (Fintype.card Q + 1) → ℝ} (hg : ∀ i, 0 < g i) :
    predTimePin m (pinnedMap m f g) =
      - ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) =>
          predRank f m ≤ i.val ∧ i.val ≤ (f.1 m).val), g i := by
  let S₁ : Finset (Fin (Fintype.card Q + 1)) :=
    Finset.univ.filter fun i => predRank f m ≤ i.val ∧ i.val ≤ (f.1 m).val
  have hnone_val : pinnedMap m f g (some none) =
      - ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 m).val), g i := by
    simp [pinnedMap, unpinToPin, unpinnedMap_some]
  have hsome_val : ∀ u : {u : Q // u ≠ m}, u.1 < m →
      pinnedMap m f g (some (some u)) =
        - ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) =>
            rank f u.1 ≤ i.val ∧ i.val ≤ (f.1 m).val), g i := by
    intro u hu
    have hlt : f.1 u.1 < f.1 m := f.2 hu
    have hval : pinnedMap m f g (some (some u)) = pinVal m (pinnedMap m f g) u.1 := by
      simp [pinVal, u.2]
    rw [hval, pinVal_pinnedMap]
    have hsub : Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 u.1).val) ⊆
        Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 m).val) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have : (f.1 u.1).val < (f.1 m).val := hlt
      omega
    have hsdiff : Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 m).val) \
        Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 u.1).val) =
        Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) =>
          rank f u.1 ≤ i.val ∧ i.val ≤ (f.1 m).val) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, rank]
      by_cases h1 : i.val ≤ (f.1 m).val <;> by_cases h2 : i.val ≤ (f.1 u.1).val <;>
        simp [h1, h2]; omega
    rw [← Finset.sum_sdiff hsub, hsdiff]
    ring
  apply le_antisymm
  · rw [predTimePin_le_iff]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hnone_val, neg_le_neg_iff]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => le_of_lt (hg i))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    · rw [hsome_val u hu, neg_le_neg_iff]
      have hle_pred : rank f u.1 ≤ predRank f m := rank_le_predRank_of_lt f hu
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => le_of_lt (hg i))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨le_trans hle_pred hi.1, hi.2⟩
  · -- Witness achieving equality.
    by_cases hpred : (predSet m).Nonempty
    · obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := exists_pred_eq_predRank f hpred
      have hu₀_lt : u₀ < m := (Finset.mem_filter.mp hu₀_mem).2
      have hu₀_ne : u₀ ≠ m := ne_of_lt hu₀_lt
      have hle_fold : pinnedMap m f g (some (some ⟨u₀, hu₀_ne⟩)) ≤ predTimePin m (pinnedMap m f g) := by
        have h := (predTimePin_le_iff m (pinnedMap m f g) (predTimePin m (pinnedMap m f g))).mp le_rfl
        exact h.2 ⟨u₀, hu₀_ne⟩ hu₀_lt
      rw [hsome_val ⟨u₀, hu₀_ne⟩ hu₀_lt, hu₀_eq] at hle_fold
      exact hle_fold
    · have hzero : predRank f m = 0 := predRank_eq_zero_of_empty f hpred
      have hle_fold : pinnedMap m f g (some none) ≤ predTimePin m (pinnedMap m f g) :=
        ((predTimePin_le_iff m (pinnedMap m f g) (predTimePin m (pinnedMap m f g))).mp le_rfl).1
      rw [hnone_val] at hle_fold
      have hS₁_eq : S₁ = Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 m).val) := by
        ext i; simp [S₁, hzero]
      change - ∑ i ∈ S₁, g i ≤ predTimePin m (pinnedMap m f g)
      rwa [hS₁_eq]

/-- General negative-correlation inequality in any finite poset `Q` with `m < y`:
the events `{rank m = predRank m + 1}` and `{rank y = rank m + 1}` are negatively correlated. -/
theorem lem_marked_corr {Q : Type*} [Fintype Q] [PartialOrder Q] {m y : Q} (hmy : m < y) :
    prob Q (fun f : LinExt Q => rank f m = predRank f m + 1 ∧ rank f y = rank f m + 1) ≤
      prob Q (fun f : LinExt Q => rank f m = predRank f m + 1) *
        prob Q (fun f : LinExt Q => rank f y = rank f m + 1) := by
  classical
  -- For any `t > 0`, apply pinned-at-`m` FKG to increasing `{-t ≤ predTimePin m z}` and
  -- decreasing `{pinVal m z y ≤ t}`.
  have hpoint : ∀ t : ℝ, 0 < t →
      expect Q (fun f : LinExt Q =>
        erlangCDF (rank f m - predRank f m) t * erlangCDF (rank f y - rank f m) t) ≤
      expect Q (fun f : LinExt Q => erlangCDF (rank f m - predRank f m) t) *
        expect Q (fun f : LinExt Q => erlangCDF (rank f y - rank f m) t) := by
    intro t _
    let E : Set (PinCoord Q m → ℝ) := {z | -t ≤ predTimePin m z}
    let F : Set (PinCoord Q m → ℝ) := {z | pinVal m z y ≤ t}
    let fE : (PinCoord Q m → ℝ) → ℝ≥0∞ := E.indicator (fun _ => 1)
    let gF : (PinCoord Q m → ℝ) → ℝ≥0∞ := F.indicator (fun _ => 1)
    have hfE_m : Measurable fE :=
      measurable_const.indicator (measurableSet_le measurable_const (measurable_predTimePin m))
    have hgF_m : Measurable gF :=
      measurable_const.indicator (measurableSet_le (measurable_pinVal m y) measurable_const)
    have hfE_mono : Monotone fE := by
      intro z₁ z₂ hz
      by_cases h₁ : -t ≤ predTimePin m z₁
      · have h₂ : -t ≤ predTimePin m z₂ := h₁.trans (monotone_predTimePin m hz)
        simp [fE, E, h₁, h₂]
      · simp [fE, E, h₁]
    have hgF_anti : Antitone gF := by
      intro z₁ z₂ hz
      have hpin_le : pinVal m z₁ y ≤ pinVal m z₂ y := by
        have hne : y ≠ m := ne_of_gt hmy
        simp [pinVal, hne, hz (some (some ⟨y, hne⟩))]
      by_cases h₂ : pinVal m z₂ y ≤ t
      · have h₁ : pinVal m z₁ y ≤ t := hpin_le.trans h₂
        simp [gF, F, h₁, h₂]
      · simp [gF, F, h₂]
    have hfkg := fkg_ennreal_anti_fintype (measurable_pinnedDensity Q m) hfE_m hgF_m
      (pinnedDensity_logSupermodular m) hfE_mono hgF_anti
    -- Helper index sets `S₁ f` (size `rank f m - predRank f m`) and `S₂ f` (size `rank f y - rank f m`).
    let S₁ : LinExt Q → Finset (Fin (Fintype.card Q + 1)) := fun f =>
      Finset.univ.filter fun i => predRank f m ≤ i.val ∧ i.val ≤ (f.1 m).val
    let S₂ : LinExt Q → Finset (Fin (Fintype.card Q + 1)) := fun f =>
      Finset.univ.filter fun i => (f.1 m).val < i.val ∧ i.val ≤ (f.1 y).val
    have hS₁_card : ∀ f : LinExt Q, (S₁ f).card = rank f m - predRank f m := by
      intro f
      have hpr_lt : predRank f m < rank f m := predRank_lt_rank f m
      have hcard : (S₁ f).card = (Finset.Icc (predRank f m) (f.1 m).val).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2)
          (fun i₁ _ i₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (by have := (f.1 m).isLt; omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩)
      rw [hcard, Nat.card_Icc]
      simp only [rank]
    have hS₂_card : ∀ f : LinExt Q, (S₂ f).card = rank f y - rank f m := by
      intro f
      have hlt : (f.1 m).val < (f.1 y).val := f.2 hmy
      have hcard : (S₂ f).card = (Finset.Ioc (f.1 m).val (f.1 y).val).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_Ioc.mpr (Finset.mem_filter.mp hi).2)
          (fun i₁ _ i₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_le_of_lt (Finset.mem_Ioc.mp hk).2 (by have := (f.1 y).isLt; omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioc.mp hk⟩, rfl⟩)
      rw [hcard, Nat.card_Ioc]
      simp only [rank]; omega
    have hS₁_ne : ∀ f : LinExt Q, (S₁ f).Nonempty := fun f => by
      have := predRank_lt_rank f m
      exact Finset.card_pos.mp (by rw [hS₁_card f]; omega)
    have hS₂_ne : ∀ f : LinExt Q, (S₂ f).Nonempty := fun f => by
      have : rank f m < rank f y := by
        have := f.2 hmy; simp only [rank, Fin.lt_def] at *; omega
      exact Finset.card_pos.mp (by rw [hS₂_card f]; omega)
    have hS_disj : ∀ f : LinExt Q, Disjoint (S₁ f) (S₂ f) := by
      intro f
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      have h1 := (Finset.mem_filter.mp hi1).2.2
      have h2 := (Finset.mem_filter.mp hi2).2.1
      omega
    have hpinY : ∀ (f : LinExt Q) (g : Fin (Fintype.card Q + 1) → ℝ),
        pinVal m (pinnedMap m f g) y = ∑ i ∈ S₂ f, g i := by
      intro f g
      have hlt : (f.1 m).val < (f.1 y).val := f.2 hmy
      rw [pinVal_pinnedMap]
      have hsub : Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 m).val) ⊆
          Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 y).val) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      have hsdiff : Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 y).val) \
          Finset.univ.filter (fun i : Fin (Fintype.card Q + 1) => i.val ≤ (f.1 m).val) = S₂ f := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S₂]; omega
      rw [← Finset.sum_sdiff hsub, hsdiff]; ring
    -- Evaluate all three pinned integrals via `lintegral_pinned`.
    have hIE : ∫⁻ z, fE z * pinnedDensity Q m z ∂volume =
        ENNReal.ofReal (∑ f : LinExt Q, erlangCDF (rank f m - predRank f m) t) := by
      rw [lintegral_pinned m fE hfE_m,
        ENNReal.ofReal_sum_of_nonneg fun f _ => erlangCDF_nonneg _ _]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hrew : (fun g : Fin (Fintype.card Q + 1) → ℝ =>
          fE (pinnedMap m f g) * expWeight (Fintype.card Q + 1) g) =
          {g | ∑ i ∈ S₁ f, g i ≤ t}.indicator (expWeight (Fintype.card Q + 1)) := by
        ext g
        by_cases hpos : g ∈ Set.pi Set.univ fun _ : Fin (Fintype.card Q + 1) => Set.Ioi (0 : ℝ)
        · have hpt := predTimePin_pinnedMap m f (fun i => hpos i (Set.mem_univ _))
          by_cases hle : ∑ i ∈ S₁ f, g i ≤ t
          · have hg : g ∈ {g : Fin (Fintype.card Q + 1) → ℝ | ∑ i ∈ S₁ f, g i ≤ t} := hle
            have hm' : pinnedMap m f g ∈ E := by change -t ≤ predTimePin m _; rw [hpt]; linarith
            simp [fE, Set.indicator_of_mem hm', Set.indicator_of_mem hg]
          · have hg : g ∉ {g : Fin (Fintype.card Q + 1) → ℝ | ∑ i ∈ S₁ f, g i ≤ t} := hle
            have hm' : pinnedMap m f g ∉ E := by change ¬ -t ≤ predTimePin m _; rw [hpt]; linarith
            simp [fE, Set.indicator_of_notMem hm', Set.indicator_of_notMem hg]
        · have hnot : ¬ ∀ i : Fin (Fintype.card Q + 1), 0 < g i := fun h => hpos fun i _ => h i
          simp [Set.indicator_apply, expWeight, hnot]
      rw [hrew, lintegral_expWeight_subset_sum_le (hS₁_ne f) t, hS₁_card f]
    have hIF : ∫⁻ z, gF z * pinnedDensity Q m z ∂volume =
        ENNReal.ofReal (∑ f : LinExt Q, erlangCDF (rank f y - rank f m) t) := by
      rw [lintegral_pinned m gF hgF_m,
        ENNReal.ofReal_sum_of_nonneg fun f _ => erlangCDF_nonneg _ _]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hrew : (fun g : Fin (Fintype.card Q + 1) → ℝ =>
          gF (pinnedMap m f g) * expWeight (Fintype.card Q + 1) g) =
          {g | ∑ i ∈ S₂ f, g i ≤ t}.indicator (expWeight (Fintype.card Q + 1)) := by
        ext g
        by_cases hle : ∑ i ∈ S₂ f, g i ≤ t
        · have hg : g ∈ {g : Fin (Fintype.card Q + 1) → ℝ | ∑ i ∈ S₂ f, g i ≤ t} := hle
          have hm' : pinnedMap m f g ∈ F := by change pinVal m _ y ≤ t; rwa [hpinY]
          simp [gF, Set.indicator_of_mem hm', Set.indicator_of_mem hg]
        · have hg : g ∉ {g : Fin (Fintype.card Q + 1) → ℝ | ∑ i ∈ S₂ f, g i ≤ t} := hle
          have hm' : pinnedMap m f g ∉ F := by change ¬ pinVal m _ y ≤ t; rwa [hpinY]
          simp [gF, Set.indicator_of_notMem hm', Set.indicator_of_notMem hg]
      rw [hrew, lintegral_expWeight_subset_sum_le (hS₂_ne f) t, hS₂_card f]
    have hIEF : ∫⁻ z, fE z * gF z * pinnedDensity Q m z ∂volume =
        ENNReal.ofReal (∑ f : LinExt Q,
          erlangCDF (rank f m - predRank f m) t * erlangCDF (rank f y - rank f m) t) := by
      rw [lintegral_pinned m (fun z => fE z * gF z) (hfE_m.mul hgF_m),
        ENNReal.ofReal_sum_of_nonneg fun f _ =>
          mul_nonneg (erlangCDF_nonneg _ _) (erlangCDF_nonneg _ _)]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hrew : (fun g : Fin (Fintype.card Q + 1) → ℝ =>
          fE (pinnedMap m f g) * gF (pinnedMap m f g) * expWeight (Fintype.card Q + 1) g) =
          ({g | ∑ i ∈ S₁ f, g i ≤ t} ∩ {g | ∑ i ∈ S₂ f, g i ≤ t}).indicator
            (expWeight (Fintype.card Q + 1)) := by
        ext g
        by_cases hpos : g ∈ Set.pi Set.univ fun _ : Fin (Fintype.card Q + 1) => Set.Ioi (0 : ℝ)
        · have hpt := predTimePin_pinnedMap m f (fun i => hpos i (Set.mem_univ _))
          by_cases h1 : ∑ i ∈ S₁ f, g i ≤ t <;> by_cases h2 : ∑ i ∈ S₂ f, g i ≤ t
          · have hm1 : pinnedMap m f g ∈ E := by change -t ≤ predTimePin m _; rw [hpt]; linarith
            have hm2 : pinnedMap m f g ∈ F := by change pinVal m _ y ≤ t; rwa [hpinY]
            have hm12 : g ∈ {g | ∑ i ∈ S₁ f, g i ≤ t} ∩ {g | ∑ i ∈ S₂ f, g i ≤ t} := ⟨h1, h2⟩
            simp [fE, gF, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hm12]
          · have hm2 : pinnedMap m f g ∉ F := by change ¬ pinVal m _ y ≤ t; rwa [hpinY]
            have hm12 : g ∉ {g | ∑ i ∈ S₁ f, g i ≤ t} ∩ {g | ∑ i ∈ S₂ f, g i ≤ t} := fun h => h2 h.2
            simp [fE, gF, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm12]
          · have hm1 : pinnedMap m f g ∉ E := by change ¬ -t ≤ predTimePin m _; rw [hpt]; linarith
            have hm12 : g ∉ {g | ∑ i ∈ S₁ f, g i ≤ t} ∩ {g | ∑ i ∈ S₂ f, g i ≤ t} := fun h => h1 h.1
            simp [fE, gF, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm12]
          · have hm1 : pinnedMap m f g ∉ E := by change ¬ -t ≤ predTimePin m _; rw [hpt]; linarith
            have hm12 : g ∉ {g | ∑ i ∈ S₁ f, g i ≤ t} ∩ {g | ∑ i ∈ S₂ f, g i ≤ t} := fun h => h1 h.1
            simp [fE, gF, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm12]
        · have hnot : ¬ ∀ i : Fin (Fintype.card Q + 1), 0 < g i := fun h => hpos fun i _ => h i
          simp [Set.indicator_apply, expWeight, hnot]
      rw [hrew, lintegral_expWeight_disjoint_subsets_le (hS_disj f) (hS₁_ne f) (hS₂_ne f) t t,
        hS₁_card f, hS₂_card f]
    rw [hIEF, lintegral_pinnedDensity, hIF, hIE] at hfkg
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hfkg
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun f _ =>
        mul_nonneg (erlangCDF_nonneg _ _) (erlangCDF_nonneg _ _)),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun f _ => erlangCDF_nonneg _ _),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun f _ => erlangCDF_nonneg _ _)] at hreal
    have hE : (0 : ℝ) < (linExtCard Q : ℝ) := Nat.cast_pos.mpr (linExtCard_pos (P := Q))
    unfold expect
    rw [div_mul_div_comm, div_le_div_iff₀ hE (mul_pos hE hE)]
    nlinarith
  -- Divide by `t^2` and take `t → 0+`.
  have hlim_lhs :
      Tendsto (fun t : ℝ =>
        expect Q (fun f : LinExt Q =>
          erlangCDF (rank f m - predRank f m) t * erlangCDF (rank f y - rank f m) t) / t ^ 2)
        (𝓝[>] 0)
        (𝓝 (prob Q (fun f : LinExt Q => rank f m = predRank f m + 1 ∧ rank f y = rank f m + 1))) := by
    have hterm : ∀ f : LinExt Q,
        Tendsto (fun t : ℝ =>
          (erlangCDF (rank f m - predRank f m) t / t) * (erlangCDF (rank f y - rank f m) t / t))
          (𝓝[>] 0)
          (𝓝 (if rank f m = predRank f m + 1 ∧ rank f y = rank f m + 1 then (1 : ℝ) else 0)) := by
      intro f
      have h1 : Tendsto (fun t : ℝ => erlangCDF (rank f m - predRank f m) t / t) (𝓝[>] 0)
          (𝓝 (if rank f m = predRank f m + 1 then (1 : ℝ) else 0)) := by
        have hlt := predRank_lt_rank f m
        by_cases heq : rank f m = predRank f m + 1
        · have hsub : rank f m - predRank f m = 1 := by omega
          simpa [heq, hsub] using tendsto_erlangCDF_div_t_one
        · have hge2 : 2 ≤ rank f m - predRank f m := by omega
          simpa [heq] using tendsto_erlangCDF_div_t_ge_two hge2
      have h2 : Tendsto (fun t : ℝ => erlangCDF (rank f y - rank f m) t / t) (𝓝[>] 0)
          (𝓝 (if rank f y = rank f m + 1 then (1 : ℝ) else 0)) := by
        have hlt : rank f m < rank f y := by
          have := f.2 hmy; simp only [rank, Fin.lt_def] at *; omega
        by_cases heq : rank f y = rank f m + 1
        · have hsub : rank f y - rank f m = 1 := by omega
          simpa [heq, hsub] using tendsto_erlangCDF_div_t_one
        · have hge2 : 2 ≤ rank f y - rank f m := by omega
          simpa [heq] using tendsto_erlangCDF_div_t_ge_two hge2
      have hprod := h1.mul h2
      have hite :
          (if rank f m = predRank f m + 1 then (1 : ℝ) else 0) *
          (if rank f y = rank f m + 1 then (1 : ℝ) else 0) =
          if rank f m = predRank f m + 1 ∧ rank f y = rank f m + 1 then (1 : ℝ) else 0 := by
        by_cases a : rank f m = predRank f m + 1 <;> by_cases b : rank f y = rank f m + 1 <;>
          simp [a, b]
      rwa [hite] at hprod
    have hsum := (tendsto_finset_sum_aux Finset.univ fun f _ => hterm f).div_const (linExtCard Q : ℝ)
    have htarget :
        (∑ f : LinExt Q, if rank f m = predRank f m + 1 ∧ rank f y = rank f m + 1 then (1 : ℝ) else 0) /
          (linExtCard Q : ℝ) =
        prob Q (fun f : LinExt Q => rank f m = predRank f m + 1 ∧ rank f y = rank f m + 1) := by
      rw [prob_eq_expect]; rfl
    rw [htarget] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    unfold expect
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => by ring
  have hlim_E :
      Tendsto (fun t : ℝ => expect Q (fun f : LinExt Q => erlangCDF (rank f m - predRank f m) t) / t)
        (𝓝[>] 0) (𝓝 (prob Q (fun f : LinExt Q => rank f m = predRank f m + 1))) := by
    have hterm : ∀ f : LinExt Q,
        Tendsto (fun t : ℝ => erlangCDF (rank f m - predRank f m) t / t) (𝓝[>] 0)
          (𝓝 (if rank f m = predRank f m + 1 then (1 : ℝ) else 0)) := by
      intro f
      have hlt := predRank_lt_rank f m
      by_cases heq : rank f m = predRank f m + 1
      · have hsub : rank f m - predRank f m = 1 := by omega
        simpa [heq, hsub] using tendsto_erlangCDF_div_t_one
      · have hge2 : 2 ≤ rank f m - predRank f m := by omega
        simpa [heq] using tendsto_erlangCDF_div_t_ge_two hge2
    have hsum := (tendsto_finset_sum_aux Finset.univ fun f _ => hterm f).div_const (linExtCard Q : ℝ)
    have htarget :
        (∑ f : LinExt Q, if rank f m = predRank f m + 1 then (1 : ℝ) else 0) / (linExtCard Q : ℝ) =
        prob Q (fun f : LinExt Q => rank f m = predRank f m + 1) := by
      rw [prob_eq_expect]; rfl
    rw [htarget] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    unfold expect
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => by ring
  have hlim_F :
      Tendsto (fun t : ℝ => expect Q (fun f : LinExt Q => erlangCDF (rank f y - rank f m) t) / t)
        (𝓝[>] 0) (𝓝 (prob Q (fun f : LinExt Q => rank f y = rank f m + 1))) := by
    have hterm : ∀ f : LinExt Q,
        Tendsto (fun t : ℝ => erlangCDF (rank f y - rank f m) t / t) (𝓝[>] 0)
          (𝓝 (if rank f y = rank f m + 1 then (1 : ℝ) else 0)) := by
      intro f
      have hlt : rank f m < rank f y := by
        have := f.2 hmy; simp only [rank, Fin.lt_def] at *; omega
      by_cases heq : rank f y = rank f m + 1
      · have hsub : rank f y - rank f m = 1 := by omega
        simpa [heq, hsub] using tendsto_erlangCDF_div_t_one
      · have hge2 : 2 ≤ rank f y - rank f m := by omega
        simpa [heq] using tendsto_erlangCDF_div_t_ge_two hge2
    have hsum := (tendsto_finset_sum_aux Finset.univ fun f _ => hterm f).div_const (linExtCard Q : ℝ)
    have htarget :
        (∑ f : LinExt Q, if rank f y = rank f m + 1 then (1 : ℝ) else 0) / (linExtCard Q : ℝ) =
        prob Q (fun f : LinExt Q => rank f y = rank f m + 1) := by
      rw [prob_eq_expect]; rfl
    rw [htarget] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    unfold expect
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => by ring
  refine le_of_tendsto_of_tendsto hlim_lhs (hlim_E.mul hlim_F) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h1 := div_le_div_of_nonneg_right (hpoint t ht) (sq_nonneg t)
  refine h1.trans_eq ?_
  ring

/-!
### Marked Poset 1: `a_y * w_y ≤ 1`
-/

/-- Adjoin a marked element `none` to `P` with `D_y < none < y`. -/
structure MarkedSingle (P : Type*) (y : P) where
  val : Option P

instance {P : Type*} [Fintype P] (y : P) : Fintype (MarkedSingle P y) :=
  Fintype.ofEquiv (Option P) ⟨MarkedSingle.mk, MarkedSingle.val, fun _ => rfl, fun _ => rfl⟩

instance {P : Type*} [PartialOrder P] (y : P) : PartialOrder (MarkedSingle P y) where
  le a b := match a.val, b.val with
    | some u, some v => u ≤ v
    | some u, none => u < y
    | none, some v => y ≤ v
    | none, none => True
  le_refl a := by cases a with | mk o => cases o <;> simp
  le_trans a b c hab hbc := by
    cases a with | mk oa => cases b with | mk ob => cases c with | mk oc =>
    cases oa <;> cases ob <;> cases oc
    · trivial
    · exact hbc
    · trivial
    · exact le_trans hab hbc
    · exact hab
    · exact le_trans (le_of_lt hab) hbc
    · exact lt_of_le_of_lt hab hbc
    · exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a with | mk oa => cases b with | mk ob =>
    cases oa <;> cases ob
    · rfl
    · exact (not_lt_of_ge hab hba).elim
    · exact (not_lt_of_ge hba hab).elim
    · exact congrArg MarkedSingle.mk (congrArg some (le_antisymm hab hba))

/-- **Lemma 2.1(iv), second inequality:** For every `y : P`, `a_y * w_y ≤ 1`. -/
theorem lem_ay_wy_le_one {P : Type*} [Fintype P] [PartialOrder P] (y : P) :
    firstSlotProb P y * waitTime P y ≤ 1 := by
  let Q := MarkedSingle P y
  let m : Q := ⟨none⟩
  let yQ : Q := ⟨some y⟩
  have hmy : m < yQ := lt_of_le_of_ne (le_refl y)
    (fun h => by have hv := congrArg MarkedSingle.val h; simp [m, yQ] at hv)
  have hcorr := lem_marked_corr (Q := Q) hmy
  -- Identify `{z : Q // z ≠ m}` with `P` as posets.
  let eP : {z : Q // z ≠ m} ≃o P :=
    { toFun := fun z => match h : z.1.val with
        | some u => u
        | none => (z.2 (by cases z with | mk zv hz => cases zv; exact congrArg MarkedSingle.mk h)).elim
      invFun := fun u => ⟨⟨some u⟩, fun h => by have hv := congrArg MarkedSingle.val h; simp [m] at hv⟩
      left_inv := fun z => by
        rcases z with ⟨⟨o⟩, hz⟩
        cases o with
        | none => exact (hz rfl).elim
        | some u => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => by
        rcases a with ⟨⟨oa⟩, ha⟩; rcases b with ⟨⟨ob⟩, hb⟩
        cases oa with
        | none => exact (ha rfl).elim
        | some ua =>
            cases ob with
            | none => exact (hb rfl).elim
            | some ub => exact Iff.rfl }
  -- Bijection `LinExt Q ≃ Σ f : LinExt P, Fin (rank f y - predRank f y)` via `eraseInsertEquiv m`.
  let eLin : LinExt {z : Q // z ≠ m} ≃ LinExt P := linExtEquivOfOrderIso eP
  have hepy : (eP.symm y).1 = yQ := rfl
  have hpred_eq : ∀ g : LinExt {z : Q // z ≠ m},
      erasedPredRank m g = predRank (eLin g) y := by
    intro g
    dsimp only [erasedPredRank, predRank]
    by_cases h1 : (Finset.univ.filter fun u : {z : Q // z ≠ m} => u.1 < m).Nonempty
    · have h2 : (predSet y).Nonempty := by
        obtain ⟨⟨⟨o⟩, ho⟩, hmem⟩ := h1
        cases o with
        | none => exact (ho rfl).elim
        | some u =>
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hmem).2⟩⟩
      simp only [h1, h2, ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le h1 _ fun u hu => ?_
        rcases u with ⟨⟨o⟩, ho⟩
        cases o with
        | none => exact (ho rfl).elim
        | some u =>
            have hlt : u < y := le_of_lt (Finset.mem_filter.mp hu).2
            have hrk : rank g ⟨⟨some u⟩, ho⟩ = rank (eLin g) u := by
              simpa [eP] using (rank_linExtEquivOfOrderIso eP g ⟨⟨some u⟩, ho⟩).symm
            rw [hrk]
            exact Finset.le_sup' (fun v => rank (eLin g) v)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩ : u ∈ predSet y)
      · refine Finset.sup'_le h2 _ fun u hu => ?_
        have hlt : u < y := (Finset.mem_filter.mp hu).2
        have hmem : eP.symm u ∈ Finset.univ.filter (fun z : {z : Q // z ≠ m} => z.1 < m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne hlt (fun h => by have hv := congrArg MarkedSingle.val h; simp [eP, m] at hv)⟩
        have hrk : rank (eLin g) u = rank g (eP.symm u) := by
          simpa using rank_linExtEquivOfOrderIso eP g (eP.symm u)
        rw [hrk]
        exact Finset.le_sup' (fun z => rank g z) hmem
    · have h2 : ¬ (predSet y).Nonempty := by
        intro ⟨u, hu⟩
        exact h1 ⟨eP.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne (Finset.mem_filter.mp hu).2
            (fun h => by have hv := congrArg MarkedSingle.val h; simp [eP, m] at hv)⟩⟩
      simp only [h1, h2, ↓reduceDIte]
  have hsucc_eq : ∀ g : LinExt {z : Q // z ≠ m},
      erasedSuccRank m g = rank (eLin g) y := by
    intro g
    dsimp only [erasedSuccRank]
    have hmem_y : eP.symm y ∈ Finset.univ.filter (fun u : {z : Q // z ≠ m} => m < u.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmy⟩
    have hne : (Finset.univ.filter fun u : {z : Q // z ≠ m} => m < u.1).Nonempty := ⟨_, hmem_y⟩
    simp only [hne, ↓reduceDIte]
    have hy_rk : rank g (eP.symm y) = rank (eLin g) y := by
      simpa using (rank_linExtEquivOfOrderIso eP g (eP.symm y)).symm
    refine le_antisymm ?_ ?_
    · rw [← hy_rk]
      exact Finset.inf'_le (fun u => rank g u) hmem_y
    · refine Finset.le_inf' hne _ fun z hz => ?_
      rcases z with ⟨⟨o⟩, ho⟩
      cases o with
      | none => exact (ho rfl).elim
      | some u =>
          have hleQ : m ≤ ⟨some u⟩ := le_of_lt (Finset.mem_filter.mp hz).2
          have hyu : y ≤ u := hleQ
          have hru : rank g ⟨⟨some u⟩, ho⟩ = rank (eLin g) u := by
            simpa [eP] using (rank_linExtEquivOfOrderIso eP g ⟨⟨some u⟩, ho⟩).symm
          rw [hru]
          rcases eq_or_lt_of_le hyu with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (by have := (eLin g).2 hlt; simp only [rank, Fin.lt_def] at *; omega)
  have hslots_eq : ∀ g : LinExt {z : Q // z ≠ m},
      legalSlots m g = rank (eLin g) y - predRank (eLin g) y := by
    intro g
    unfold legalSlots
    rw [hsucc_eq g, hpred_eq g]
  -- Count `linExtCard Q`, `|A|`, `|C|`, `|A ∩ C|` via `eraseInsertEquiv m`.
  have hcardQ : (linExtCard Q : ℝ) = (linExtCard P : ℝ) * waitTime P y := by
    have h1 : linExtCard Q = ∑ g : LinExt {z : Q // z ≠ m}, legalSlots m g := by
      unfold linExtCard
      rw [Fintype.card_congr (eraseInsertEquiv m), Fintype.card_sigma]
      simp
    have h2 : ∑ g : LinExt {z : Q // z ≠ m}, legalSlots m g =
        ∑ f : LinExt P, (rank f y - predRank f y) := by
      refine Fintype.sum_equiv eLin _ _ fun g => hslots_eq g
    have h3 : ((∑ f : LinExt P, (rank f y - predRank f y) : ℕ) : ℝ) =
        (linExtCard P : ℝ) * waitTime P y := by
      unfold waitTime expRank expect
      have hEP : (linExtCard P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (linExtCard_pos (P := P)).ne'
      field_simp [hEP]
      rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Nat.cast_sub (le_of_lt (predRank_lt_rank f y))]
    rw [h1, h2, h3]
  -- Evaluate `prob A = 1 / waitTime P y`, `prob C = 1 / waitTime P y`, `prob (A ∩ C) = firstSlotProb P y / waitTime P y`.
  have hprobA : prob Q (fun f : LinExt Q => rank f m = predRank f m + 1) = 1 / waitTime P y := by
    have hsumA : (∑ f : LinExt Q, if rank f m = predRank f m + 1 then (1 : ℝ) else 0) =
        (linExtCard P : ℝ) := by
      have hcardA : (Finset.univ.filter fun f : LinExt Q => rank f m = predRank f m + 1).card =
          linExtCard P := by
        have hbij : (Finset.univ.filter fun f : LinExt Q => rank f m = predRank f m + 1).card =
            Fintype.card (LinExt {z : Q // z ≠ m}) := by
          refine Finset.card_bij (fun f _ => eraseExt m f)
            (fun _ _ => Finset.mem_univ _)
            (fun f₁ hf₁ f₂ hf₂ heq => ?_)
            (fun g _ => ?_)
          · have h1 := (Finset.mem_filter.mp hf₁).2
            have h2 := (Finset.mem_filter.mp hf₂).2
            have hinv1 := (eraseInsertEquiv m).symm_apply_apply f₁
            have hinv2 := (eraseInsertEquiv m).symm_apply_apply f₂
            rw [← hinv1, ← hinv2]
            congr 1
            refine Sigma.ext heq ?_
            have hval1 : ((eraseInsertEquiv m f₁).2).val = 0 := by
              change rank f₁ m - predRank f₁ m - 1 = 0
              omega
            have hval2 : ((eraseInsertEquiv m f₂).2).val = 0 := by
              change rank f₂ m - predRank f₂ m - 1 = 0
              omega
            exact (Fin.heq_ext_iff (by
              change legalSlots m (eraseExt m f₁) = legalSlots m (eraseExt m f₂)
              rw [heq])).mpr (by omega)
          · have hpos : 0 < legalSlots m g := by
              rw [hslots_eq g]; have := predRank_lt_rank (eLin g) y; omega
            refine ⟨insertExt m g ⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              eraseExt_insertExt m g ⟨0, hpos⟩⟩
            have hrk := rank_insertExt_self m g ⟨0, hpos⟩
            have hpr : predRank (insertExt m g ⟨0, hpos⟩) m = erasedPredRank m g := by
              rw [← erasedPredRank_eraseExt m (insertExt m g ⟨0, hpos⟩), eraseExt_insertExt]
            dsimp only at hrk; omega
        rw [hbij]
        exact Fintype.card_congr eLin
      rw [Finset.sum_boole, hcardA]
    rw [prob_eq_expect]
    unfold expect
    rw [hsumA, hcardQ]
    have hEP : (linExtCard P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (linExtCard_pos (P := P)).ne'
    have hw : waitTime P y ≠ 0 := by linarith [waitTime_ge_one (P := P) y]
    field_simp [hEP, hw]
  have hprobC : prob Q (fun f : LinExt Q => rank f yQ = rank f m + 1) = 1 / waitTime P y := by
    have hsumC : (∑ f : LinExt Q, if rank f yQ = rank f m + 1 then (1 : ℝ) else 0) =
        (linExtCard P : ℝ) := by
      have hcardC : (Finset.univ.filter fun f : LinExt Q => rank f yQ = rank f m + 1).card =
          linExtCard P := by
        have hbij : (Finset.univ.filter fun f : LinExt Q => rank f yQ = rank f m + 1).card =
            Fintype.card (LinExt {z : Q // z ≠ m}) := by
          refine Finset.card_bij (fun f _ => eraseExt m f)
            (fun _ _ => Finset.mem_univ _)
            (fun f₁ hf₁ f₂ hf₂ heq => ?_)
            (fun g _ => ?_)
          · have h1 := (Finset.mem_filter.mp hf₁).2
            have h2 := (Finset.mem_filter.mp hf₂).2
            have hy1 : rank f₁ yQ = rank (eraseExt m f₁) (eP.symm y) + 1 := by
              have hgt : rank f₁ m < rank f₁ yQ := by
                have := f₁.2 hmy; simp only [rank, Fin.lt_def] at *; omega
              have := rank_eraseExt_of_gt m f₁ (eP.symm y) hgt
              rw [hepy] at this; omega
            have hy2 : rank f₂ yQ = rank (eraseExt m f₂) (eP.symm y) + 1 := by
              have hgt : rank f₂ m < rank f₂ yQ := by
                have := f₂.2 hmy; simp only [rank, Fin.lt_def] at *; omega
              have := rank_eraseExt_of_gt m f₂ (eP.symm y) hgt
              rw [hepy] at this; omega
            have hinv1 := (eraseInsertEquiv m).symm_apply_apply f₁
            have hinv2 := (eraseInsertEquiv m).symm_apply_apply f₂
            rw [← hinv1, ← hinv2]
            congr 1
            refine Sigma.ext heq ?_
            have hval1 : ((eraseInsertEquiv m f₁).2).val =
                rank (eraseExt m f₁) (eP.symm y) - erasedPredRank m (eraseExt m f₁) - 1 := by
              change rank f₁ m - predRank f₁ m - 1 = _
              rw [erasedPredRank_eraseExt]; omega
            have hval2 : ((eraseInsertEquiv m f₂).2).val =
                rank (eraseExt m f₂) (eP.symm y) - erasedPredRank m (eraseExt m f₂) - 1 := by
              change rank f₂ m - predRank f₂ m - 1 = _
              rw [erasedPredRank_eraseExt]; omega
            exact (Fin.heq_ext_iff (by
              change legalSlots m (eraseExt m f₁) = legalSlots m (eraseExt m f₂)
              rw [heq])).mpr (by rw [hval1, hval2, heq])
          · have hpos : 0 < legalSlots m g := by
              rw [hslots_eq g]; have := predRank_lt_rank (eLin g) y; omega
            let k : Fin (legalSlots m g) := ⟨legalSlots m g - 1, by omega⟩
            refine ⟨insertExt m g k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              eraseExt_insertExt m g k⟩
            have hrk_m : rank (insertExt m g k) m = rank (eLin g) y := by
              have h1 := rank_insertExt_self m g k
              have hk_val : k.val = legalSlots m g - 1 := rfl
              have hlt := predRank_lt_rank (eLin g) y
              rw [hk_val, hslots_eq g, hpred_eq g] at h1
              omega
            have hgt : rank (insertExt m g k) m < rank (insertExt m g k) yQ := by
              have := (insertExt m g k).2 hmy; simp only [rank, Fin.lt_def] at *; omega
            have hy_er := rank_eraseExt_of_gt m (insertExt m g k) (eP.symm y) hgt
            rw [eraseExt_insertExt, hepy] at hy_er
            have hy_rk : rank g (eP.symm y) = rank (eLin g) y := by
              have := rank_linExtEquivOfOrderIso eP g (eP.symm y)
              simpa using this.symm
            omega
        rw [hbij]
        exact Fintype.card_congr eLin
      rw [Finset.sum_boole, hcardC]
    rw [prob_eq_expect]
    unfold expect
    rw [hsumC, hcardQ]
    have hEP : (linExtCard P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (linExtCard_pos (P := P)).ne'
    have hw : waitTime P y ≠ 0 := by linarith [waitTime_ge_one (P := P) y]
    field_simp [hEP, hw]
  have hprobAC :
      prob Q (fun f : LinExt Q => rank f m = predRank f m + 1 ∧ rank f yQ = rank f m + 1) =
        firstSlotProb P y / waitTime P y := by
    have hcardAC :
        (Finset.univ.filter fun f : LinExt Q =>
          rank f m = predRank f m + 1 ∧ rank f yQ = rank f m + 1).card =
        (Finset.univ.filter fun f : LinExt P => rank f y = predRank f y + 1).card := by
      refine Finset.card_bij (fun f _ => eLin (eraseExt m f))
        (fun f hf => by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hgt : rank f m < rank f yQ := by
            have := f.2 hmy; simp only [rank, Fin.lt_def] at *; omega
          have hy_er := rank_eraseExt_of_gt m f (eP.symm y) hgt
          rw [hepy] at hy_er
          have hy_rk : rank (eraseExt m f) (eP.symm y) = rank (eLin (eraseExt m f)) y := by
            have := rank_linExtEquivOfOrderIso eP (eraseExt m f) (eP.symm y)
            simpa using this.symm
          have hpr : predRank f m = predRank (eLin (eraseExt m f)) y := by
            rw [← erasedPredRank_eraseExt m f, hpred_eq (eraseExt m f)]
          omega)
        (fun f₁ hf₁ f₂ hf₂ heq => by
          have he : eraseExt m f₁ = eraseExt m f₂ := eLin.injective heq
          have h1 := (Finset.mem_filter.mp hf₁).2.1
          have h2 := (Finset.mem_filter.mp hf₂).2.1
          have hinv1 := (eraseInsertEquiv m).symm_apply_apply f₁
          have hinv2 := (eraseInsertEquiv m).symm_apply_apply f₂
          rw [← hinv1, ← hinv2]
          congr 1
          refine Sigma.ext he ?_
          have hval1 : ((eraseInsertEquiv m f₁).2).val = 0 := by
            change rank f₁ m - predRank f₁ m - 1 = 0
            omega
          have hval2 : ((eraseInsertEquiv m f₂).2).val = 0 := by
            change rank f₂ m - predRank f₂ m - 1 = 0
            omega
          exact (Fin.heq_ext_iff (by
            change legalSlots m (eraseExt m f₁) = legalSlots m (eraseExt m f₂)
            rw [he])).mpr (by omega))
        (fun f hf => by
          have hfy := (Finset.mem_filter.mp hf).2
          let g := eLin.symm f
          have hslots : legalSlots m g = 1 := by
            rw [hslots_eq g, Equiv.apply_symm_apply]; omega
          refine ⟨insertExt m g ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
            by rw [eraseExt_insertExt]; exact Equiv.apply_symm_apply eLin f⟩
          · have hrk := rank_insertExt_self m g ⟨0, by omega⟩
            have hpr : predRank (insertExt m g ⟨0, by omega⟩) m = erasedPredRank m g := by
              rw [← erasedPredRank_eraseExt m (insertExt m g ⟨0, by omega⟩), eraseExt_insertExt]
            dsimp only at hrk; omega
          · have hrk := rank_insertExt_self m g ⟨0, by omega⟩
            have hpr : erasedPredRank m g = predRank f y := by
              rw [hpred_eq g, Equiv.apply_symm_apply]
            have hgt : rank (insertExt m g ⟨0, by omega⟩) m < rank (insertExt m g ⟨0, by omega⟩) yQ := by
              have := (insertExt m g ⟨0, by omega⟩).2 hmy; simp only [rank, Fin.lt_def] at *; omega
            have hy_er := rank_eraseExt_of_gt m (insertExt m g ⟨0, by omega⟩) (eP.symm y) hgt
            rw [eraseExt_insertExt, hepy] at hy_er
            have hy_rk : rank g (eP.symm y) = rank f y := by
              have := rank_linExtEquivOfOrderIso eP g (eP.symm y)
              dsimp only [g] at this
              rw [Equiv.apply_symm_apply, eP.apply_symm_apply] at this
              exact this.symm
            dsimp only at hrk; omega)
    unfold firstSlotProb
    rw [prob_eq_expect, prob_eq_expect]
    unfold expect
    rw [Finset.sum_boole, Finset.sum_boole, hcardAC, hcardQ]
    have hEP : (linExtCard P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (linExtCard_pos (P := P)).ne'
    have hw : waitTime P y ≠ 0 := by linarith [waitTime_ge_one (P := P) y]
    field_simp [hEP, hw]
  rw [hprobAC, hprobA, hprobC] at hcorr
  have hw_pos : 0 < waitTime P y := by linarith [waitTime_ge_one (P := P) y]
  have hmul := mul_le_mul_of_nonneg_right hcorr (le_of_lt (sq_pos_of_pos hw_pos))
  have hlhs : firstSlotProb P y / waitTime P y * waitTime P y ^ 2 = firstSlotProb P y * waitTime P y := by
    field_simp [hw_pos.ne']
  have hrhs : 1 / waitTime P y * (1 / waitTime P y) * waitTime P y ^ 2 = 1 := by
    field_simp [hw_pos.ne']
  linarith

/-!
### Marked Poset 2: `E(min(f(x), f(y)) - T_y)_+ ≤ (1 - B) * Pr(y ◁ x) / b`
-/

/-- Adjoin a marked element `none` to `P` with `D_y < none < {x, y}` (plus transitive closure
`D_y < x`), well-defined whenever `x, y` are incomparable. -/
structure MarkedPair (P : Type*) (x y : P) where
  val : Option P

instance {P : Type*} [Fintype P] (x y : P) : Fintype (MarkedPair P x y) :=
  Fintype.ofEquiv (Option P) ⟨MarkedPair.mk, MarkedPair.val, fun _ => rfl, fun _ => rfl⟩

/-- Partial order on `MarkedPair P x y` when `x` and `y` are incomparable. -/
@[instance_reducible]
def markedPairPartialOrder {P : Type*} [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (_h2 : ¬ y ≤ x) : PartialOrder (MarkedPair P x y) where
  le a b := match a.val, b.val with
    | some u, some v => u ≤ v ∨ (u < y ∧ x ≤ v)
    | some u, none => u < y
    | none, some v => x ≤ v ∨ y ≤ v
    | none, none => True
  le_refl a := by cases a with | mk o => cases o <;> simp
  le_trans a b c hab hbc := by
    cases a with | mk oa => cases b with | mk ob => cases c with | mk oc =>
    cases oa <;> cases ob <;> cases oc
    · trivial
    · exact hbc
    · trivial
    · rcases hab with hxb | hyb
      · rcases hbc with hbc | ⟨_, hxc⟩
        · exact Or.inl (le_trans hxb hbc)
        · exact Or.inl hxc
      · rcases hbc with hbc | ⟨_, hxc⟩
        · exact Or.inr (le_trans hyb hbc)
        · exact Or.inl hxc
    · exact hab
    · rcases hbc with hxc | hyc
      · exact Or.inr ⟨hab, hxc⟩
      · exact Or.inl (le_trans (le_of_lt hab) hyc)
    · rcases hab with hab | ⟨hay, _⟩
      · exact lt_of_le_of_lt hab hbc
      · exact hay
    · rcases hab with hab | ⟨hay, hxb⟩
      · rcases hbc with hbc | ⟨hby, hxc⟩
        · exact Or.inl (le_trans hab hbc)
        · exact Or.inr ⟨lt_of_le_of_lt hab hby, hxc⟩
      · rcases hbc with hbc | ⟨_, hxc⟩
        · exact Or.inr ⟨hay, le_trans hxb hbc⟩
        · exact Or.inr ⟨hay, hxc⟩
  le_antisymm a b hab hba := by
    cases a with | mk oa => cases b with | mk ob =>
    cases oa <;> cases ob
    · rfl
    · rcases hab with hxb | hyb
      · exact (h1 (le_trans hxb (le_of_lt hba))).elim
      · exact (not_lt_of_ge hyb hba).elim
    · rcases hba with hxa | hya
      · exact (h1 (le_trans hxa (le_of_lt hab))).elim
      · exact (not_lt_of_ge hya hab).elim
    · rcases hab with hab | ⟨hay, hxb⟩
      · rcases hba with hba | ⟨hby, hxa⟩
        · exact congrArg MarkedPair.mk (congrArg some (le_antisymm hab hba))
        · exact (h1 (le_trans hxa (le_trans hab (le_of_lt hby)))).elim
      · rcases hba with hba | ⟨hby, hxa⟩
        · exact (h1 (le_trans hxb (le_trans hba (le_of_lt hay)))).elim
        · exact (h1 (le_trans hxa (le_of_lt hay))).elim

/-- Move element `y` from `rank f x + 1` down to `predRank f y + 1` in a linear extension `f`,
yielding a valid linear extension `f'` with `rank f' y = predRank f' y + 1` and
`predRank f' y < rank f' x`. -/
private noncomputable def moveYToFirstSlot {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (_h2 : ¬ y ≤ x) (f : LinExt P) (hfy : rank f y = rank f x + 1) :
    LinExt P := by
  let k := predRank f y
  let m := (f.1 y).val
  have hm_lt : m < Fintype.card P := (f.1 y).isLt
  have hkm : k < m := by
    have hpr := predRank_lt_rank f y
    have hneq : x ∉ predSet y := by
      intro hx; exact h1 (le_of_lt (Finset.mem_filter.mp hx).2)
    have hfx_ne : rank f x ≠ k := by
      by_cases hne : (predSet y).Nonempty
      · obtain ⟨u, hu, hu_eq⟩ := exists_pred_eq_predRank f hne
        intro heq
        have hux : u = x := f.1.injective (Fin.ext (by simp only [rank] at heq hu_eq; omega))
        exact hneq (hux ▸ hu)
      · have hk0 : k = 0 := predRank_eq_zero_of_empty f hne
        have := rank_pos f x; omega
    simp only [rank] at hpr hfy hfx_ne
    omega
  -- Permutation `π` of `Fin n`: `m ↦ k`, `j ∈ [k, m-1] ↦ j+1`, others unchanged.
  let πFun : Fin (Fintype.card P) → Fin (Fintype.card P) := fun j =>
    if j.val = m then ⟨k, lt_trans hkm hm_lt⟩
    else if h : k ≤ j.val ∧ j.val < m then ⟨j.val + 1, by omega⟩
    else j
  let πInv : Fin (Fintype.card P) → Fin (Fintype.card P) := fun j =>
    if j.val = k then ⟨m, hm_lt⟩
    else if k < j.val ∧ j.val ≤ m then ⟨j.val - 1, by have := j.isLt; omega⟩
    else j
  let π : Equiv.Perm (Fin (Fintype.card P)) :=
    { toFun := πFun
      invFun := πInv
      left_inv := fun j => by
        dsimp only [πFun, πInv]
        by_cases hjm : j.val = m
        · simp [hjm]; exact Fin.ext hjm.symm
        · by_cases hmid : k ≤ j.val ∧ j.val < m
          · have h1' : ¬ j.val + 1 = k := by omega
            have h2' : k < j.val + 1 ∧ j.val + 1 ≤ m := by omega
            simp only [hjm, ↓reduceIte, hmid, ↓reduceDIte, and_self]
            ext; simp [h1', h2']
          · have h1' : ¬ j.val = k := by omega
            have h2' : ¬ (k < j.val ∧ j.val ≤ m) := by omega
            simp [hjm, hmid, h1', h2']
      right_inv := fun j => by
        dsimp only [πFun, πInv]
        by_cases hjk : j.val = k
        · simp [hjk]; exact Fin.ext hjk.symm
        · by_cases hmid : k < j.val ∧ j.val ≤ m
          · have h1' : ¬ j.val - 1 = m := by omega
            have h2' : k ≤ j.val - 1 ∧ j.val - 1 < m := by omega
            simp only [hjk, ↓reduceIte, hmid]
            ext; simp [h1', h2']; omega
          · have h1' : ¬ j.val = m := by omega
            have h2' : ¬ (k ≤ j.val ∧ j.val < m) := by omega
            simp [hjk, hmid, h1', h2'] }
  refine ⟨f.1.trans π, fun {a b} hab => ?_⟩
  have hfab : (f.1 a).val < (f.1 b).val := f.2 hab
  show (πFun (f.1 a)).val < (πFun (f.1 b)).val
  dsimp only [πFun]
  by_cases ha : (f.1 a).val = m
  · have hbm : m < (f.1 b).val := by omega
    have hb1 : ¬ (f.1 b).val = m := by omega
    have hb2 : ¬ (k ≤ (f.1 b).val ∧ (f.1 b).val < m) := by omega
    simp only [ha, ↓reduceIte, hb1, hb2, ↓reduceDIte]
    omega
  · by_cases hb : (f.1 b).val = m
    · have hby : b = y := f.1.injective (Fin.ext hb)
      subst hby
      have ha_lt_k : (f.1 a).val < k := by
        have hle := rank_le_predRank_of_lt f hab
        simp only [rank] at hle; omega
      have ha2 : ¬ (k ≤ (f.1 a).val ∧ (f.1 a).val < m) := by omega
      simp only [ha, ↓reduceIte, ha2, ↓reduceDIte, hb]
      omega
    · split_ifs <;> (try dsimp only) <;> omega

private lemma moveYToFirstSlot_val {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (f : LinExt P) (hfy : rank f y = rank f x + 1) (u : P) :
    ((moveYToFirstSlot h1 h2 f hfy).1 u).val =
      if (f.1 u).val = (f.1 y).val then predRank f y
      else if predRank f y ≤ (f.1 u).val ∧ (f.1 u).val < (f.1 y).val then (f.1 u).val + 1
      else (f.1 u).val := by
  dsimp only [moveYToFirstSlot, Equiv.trans_apply, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- **Lemma 2.1(iv), first inequality (marked insertion):** For incomparable `x, y : P`,
`E(min(f(x), f(y)) - T_y)_+ ≤ (1 - B) * Pr(y ◁ x) / b`, where `B = Pr(rank x < predRank y)`
and `b = Pr(rank y = rank x + 1)`. -/
theorem lem_marked_insertion {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)) ≤
      (1 - prob P (fun f : LinExt P => rank f x < predRank f y)) * probLt P y x /
        prob P (fun f : LinExt P => rank f y = rank f x + 1) := by
  let _instMP : PartialOrder (MarkedPair P x y) := markedPairPartialOrder h1 h2
  let Q := MarkedPair P x y
  let m : Q := ⟨none⟩
  let xQ : Q := ⟨some x⟩
  let yQ : Q := ⟨some y⟩
  have hmy : m < yQ := lt_of_le_of_ne (Or.inr le_rfl)
    (fun h => by have hv := congrArg MarkedPair.val h; simp [m, yQ] at hv)
  have hmx : m < xQ := lt_of_le_of_ne (Or.inl le_rfl)
    (fun h => by have hv := congrArg MarkedPair.val h; simp [m, xQ] at hv)
  have hcorr := lem_marked_corr (Q := Q) hmy
  -- Map `LinExt Q → LinExt P` by erasing `m = none`.
  -- Any `g : LinExt Q` induces a linear extension of `P` via forgetting `m` (`eraseP g`).
  let toSub : P ≃ {z : Q // z ≠ m} :=
    { toFun := fun u => ⟨⟨some u⟩, fun h => by have hv := congrArg MarkedPair.val h; simp [m] at hv⟩
      invFun := fun z => match h : z.1.val with
        | some u => u
        | none => (z.2 (by rcases z with ⟨⟨_⟩, _⟩; exact congrArg MarkedPair.mk h)).elim
      left_inv := fun _ => rfl
      right_inv := fun z => by
        rcases z with ⟨⟨o⟩, hz⟩
        cases o with
        | none => exact (hz rfl).elim
        | some u => rfl }
  have hcardSub : Fintype.card {z : Q // z ≠ m} = Fintype.card P := Fintype.card_congr toSub.symm
  have hsubx : (toSub x).1 = xQ := rfl
  have hsuby : (toSub y).1 = yQ := rfl
  let eraseP : LinExt Q → LinExt P := fun g =>
    ⟨(toSub.trans (eraseExt m g).1).trans (finCongr hcardSub), fun {a b} hab =>
      (eraseExt m g).2 (show toSub a < toSub b from lt_of_le_of_ne (Or.inl (le_of_lt hab))
        (fun h => ne_of_lt hab (Option.some.inj (congrArg MarkedPair.val (congrArg Subtype.val h)))))⟩
  -- For any `g : LinExt Q`, `eraseP g` satisfies `predRank (eraseP g) y < rank (eraseP g) x`,
  -- and `rank g m ∈ [predRank (eraseP g) y + 1, min (rank (eraseP g) x) (rank (eraseP g) y)]`.
  have hrank_eraseP : ∀ (g : LinExt Q) (u : P),
      rank (eraseP g) u = rank (eraseExt m g) (toSub u) := fun _ _ => rfl
  have hpred_eq : ∀ g : LinExt Q, predRank g m = predRank (eraseP g) y := by
    intro g
    rw [← erasedPredRank_eraseExt m g]
    dsimp only [erasedPredRank, predRank]
    by_cases h1' : (Finset.univ.filter fun u : {z : Q // z ≠ m} => u.1 < m).Nonempty
    · have h2' : (predSet y).Nonempty := by
        obtain ⟨⟨⟨o⟩, ho⟩, hz⟩ := h1'
        cases o with
        | none => exact (ho rfl).elim
        | some u =>
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hz).2⟩⟩
      simp only [h1', h2', ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le h1' _ fun z hz => ?_
        rcases z with ⟨⟨o⟩, ho⟩
        cases o with
        | none => exact (ho rfl).elim
        | some u =>
            have hlt : u < y := le_of_lt (Finset.mem_filter.mp hz).2
            have hrk : rank (eraseExt m g) ⟨⟨some u⟩, ho⟩ = rank (eraseP g) u := rfl
            rw [hrk]
            exact Finset.le_sup' (fun v => rank (eraseP g) v)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩ : u ∈ predSet y)
      · refine Finset.sup'_le h2' _ fun u hu => ?_
        have hlt : u < y := (Finset.mem_filter.mp hu).2
        have hmem : toSub u ∈ Finset.univ.filter (fun z : {z : Q // z ≠ m} => z.1 < m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne hlt (fun h => by have hv := congrArg MarkedPair.val h; simp [toSub, m] at hv)⟩
        exact Finset.le_sup' (fun z => rank (eraseExt m g) z) hmem
    · have h2' : ¬ (predSet y).Nonempty := by
        intro ⟨u, hu⟩
        exact h1' ⟨toSub u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne (Finset.mem_filter.mp hu).2
            (fun h => by have hv := congrArg MarkedPair.val h; simp [toSub, m] at hv)⟩⟩
      simp only [h1', h2', ↓reduceDIte]
  -- Conversely, for `f : LinExt P` and `slot : Fin (min (rank f x) (rank f y) - predRank f y)`,
  -- build `g : LinExt Q` with `eraseP g = f` and `rank g m = predRank f y + slot.val + 1`.
  have hcard_Q_eq :
      linExtCard Q = ∑ f : LinExt P, (min (rank f x) (rank f y) - predRank f y) := by
    let eSubQ : LinExt {z : Q // z ≠ m} ≃ {f : LinExt P // ∀ u : P, u < y → f.1 u < f.1 x} :=
      { toFun := fun g =>
          ⟨⟨(toSub.trans g.1).trans (finCongr hcardSub), fun {a b} hab =>
            g.2 (show toSub a < toSub b from lt_of_le_of_ne (Or.inl (le_of_lt hab))
              (fun h => ne_of_lt hab (Option.some.inj (congrArg MarkedPair.val (congrArg Subtype.val h)))))⟩,
           fun u hu => g.2 (show toSub u < toSub x from lt_of_le_of_ne (Or.inr ⟨hu, le_rfl⟩)
             (fun h => h1 (le_of_lt (by
               have hux : u = x := Option.some.inj (congrArg MarkedPair.val (congrArg Subtype.val h))
               rwa [hux] at hu))))⟩
        invFun := fun ⟨f, hf⟩ =>
          ⟨(toSub.symm.trans f.1).trans (finCongr hcardSub.symm), fun {a b} hab => by
            rcases a with ⟨⟨oa⟩, ha⟩; rcases b with ⟨⟨ob⟩, hb⟩
            cases oa with
            | none => exact (ha rfl).elim
            | some ua =>
                cases ob with
                | none => exact (hb rfl).elim
                | some ub =>
                    have hne : ua ≠ ub := fun h => ne_of_lt hab (by subst h; rfl)
                    show (f.1 ua).val < (f.1 ub).val
                    rcases le_of_lt hab with hle | ⟨hay, hxb⟩
                    · exact f.2 (lt_of_le_of_ne hle hne)
                    · rcases eq_or_lt_of_le hxb with rfl | hlt
                      · exact hf ua hay
                      · exact lt_trans (hf ua hay) (f.2 hlt)⟩
        left_inv := fun g => by ext z; simp
        right_inv := fun ⟨f, hf⟩ => by ext u; simp }
    have hslots_sub : ∀ g : LinExt {z : Q // z ≠ m},
        legalSlots m g =
          min (rank (eSubQ g).1 x) (rank (eSubQ g).1 y) - predRank (eSubQ g).1 y := by
      intro g
      unfold legalSlots
      have hpr : erasedPredRank m g = predRank (eSubQ g).1 y := by
        dsimp only [erasedPredRank, predRank]
        by_cases h1' : (Finset.univ.filter fun u : {z : Q // z ≠ m} => u.1 < m).Nonempty
        · have h2' : (predSet y).Nonempty := by
            obtain ⟨⟨⟨o⟩, ho⟩, hz⟩ := h1'
            cases o with
            | none => exact (ho rfl).elim
            | some u =>
                exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hz).2⟩⟩
          simp only [h1', h2', ↓reduceDIte]
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le h1' _ fun z hz => ?_
            rcases z with ⟨⟨o⟩, ho⟩
            cases o with
            | none => exact (ho rfl).elim
            | some u =>
                have hlt : u < y := le_of_lt (Finset.mem_filter.mp hz).2
                have hrk : rank g ⟨⟨some u⟩, ho⟩ = rank (eSubQ g).1 u := rfl
                rw [hrk]
                exact Finset.le_sup' (fun v => rank (eSubQ g).1 v)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩ : u ∈ predSet y)
          · refine Finset.sup'_le h2' _ fun u hu => ?_
            have hlt : u < y := (Finset.mem_filter.mp hu).2
            have hmem : toSub u ∈ Finset.univ.filter (fun z : {z : Q // z ≠ m} => z.1 < m) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_le_of_ne hlt (fun h => by have hv := congrArg MarkedPair.val h; simp [toSub, m] at hv)⟩
            exact Finset.le_sup' (fun z => rank g z) hmem
        · have h2' : ¬ (predSet y).Nonempty := by
            intro ⟨u, hu⟩
            exact h1' ⟨toSub u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_ne (Finset.mem_filter.mp hu).2
                (fun h => by have hv := congrArg MarkedPair.val h; simp [toSub, m] at hv)⟩⟩
          simp only [h1', h2', ↓reduceDIte]
      have hsc : erasedSuccRank m g = min (rank (eSubQ g).1 x) (rank (eSubQ g).1 y) := by
        dsimp only [erasedSuccRank]
        have hmem_x : toSub x ∈ Finset.univ.filter (fun u : {z : Q // z ≠ m} => m < u.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmx⟩
        have hmem_y : toSub y ∈ Finset.univ.filter (fun u : {z : Q // z ≠ m} => m < u.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmy⟩
        have hne : (Finset.univ.filter fun u : {z : Q // z ≠ m} => m < u.1).Nonempty := ⟨_, hmem_y⟩
        simp only [hne, ↓reduceDIte]
        refine le_antisymm ?_ ?_
        · refine le_min ?_ ?_
          · exact Finset.inf'_le (fun u => rank g u) hmem_x
          · exact Finset.inf'_le (fun u => rank g u) hmem_y
        · refine Finset.le_inf' hne _ fun z hz => ?_
          rcases z with ⟨⟨o⟩, ho⟩
          cases o with
          | none => exact (ho rfl).elim
          | some u =>
              have hru : rank g ⟨⟨some u⟩, ho⟩ = rank (eSubQ g).1 u := rfl
              rw [hru]
              rcases le_of_lt (show m < ⟨some u⟩ from (Finset.mem_filter.mp hz).2) with hxu | hyu
              · refine le_trans (min_le_left _ _) ?_
                rcases eq_or_lt_of_le hxu with rfl | hlt
                · exact le_rfl
                · exact le_of_lt (by have := (eSubQ g).1.2 hlt; simp only [rank, Fin.lt_def] at *; omega)
              · refine le_trans (min_le_right _ _) ?_
                rcases eq_or_lt_of_le hyu with rfl | hlt
                · exact le_rfl
                · exact le_of_lt (by have := (eSubQ g).1.2 hlt; simp only [rank, Fin.lt_def] at *; omega)
      rw [hpr, hsc]
    have hcond_iff : ∀ f : LinExt P,
        (∀ u : P, u < y → f.1 u < f.1 x) ↔ predRank f y < rank f x := by
      intro f
      constructor
      · intro hall
        by_cases hne : (predSet y).Nonempty
        · obtain ⟨u, hu, hu_eq⟩ := exists_pred_eq_predRank f hne
          rw [← hu_eq]
          have := hall u (Finset.mem_filter.mp hu).2
          simp only [rank, Fin.lt_def] at *; omega
        · rw [predRank_eq_zero_of_empty f hne]; exact rank_pos f x
      · intro hlt u hu
        have hle := rank_le_predRank_of_lt f hu
        simp only [rank, Fin.lt_def] at *; omega
    have h1' : linExtCard Q = ∑ g : LinExt {z : Q // z ≠ m}, legalSlots m g := by
      unfold linExtCard
      rw [Fintype.card_congr (eraseInsertEquiv m), Fintype.card_sigma]
      simp
    rw [h1']
    have h2' : ∑ g : LinExt {z : Q // z ≠ m}, legalSlots m g =
        ∑ f : {f : LinExt P // ∀ u : P, u < y → f.1 u < f.1 x},
          (min (rank f.1 x) (rank f.1 y) - predRank f.1 y) :=
      Fintype.sum_equiv eSubQ _ _ fun g => hslots_sub g
    rw [h2']
    have hsum_sub :
        (∑ f : {f : LinExt P // ∀ u : P, u < y → f.1 u < f.1 x},
          (min (rank f.1 x) (rank f.1 y) - predRank f.1 y)) =
        ∑ f ∈ Finset.univ.filter (fun f : LinExt P => ∀ u : P, u < y → f.1 u < f.1 x),
          (min (rank f x) (rank f y) - predRank f y) := by
      refine (Finset.sum_subtype (Finset.univ.filter fun f : LinExt P => ∀ u : P, u < y → f.1 u < f.1 x)
        (fun _ => by simp) (fun f => min (rank f x) (rank f y) - predRank f y)).symm
    rw [hsum_sub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hfnot => ?_
    have hnot : ¬ predRank f y < rank f x := by
      rw [← hcond_iff f]; simpa using hfnot
    omega
  -- Wait: establish `linExtCard Q > 0`, `|A|`, `|C|`, and `|A ∩ C| ≥ |{rank y = rank x + 1}|`!
  -- Actually we already know `linExtCard Q > 0` by `linExtCard_pos`, and we can compute
  -- `|A|`, `|C|`, `|A ∩ C|` directly using the same `eSubQ` equivalence!
  -- Let's factor `eSubQ` outside `hcard_Q_eq` by computing `|A|`, `|C|`, `|A ∩ C|` right here:
  let goodF : LinExt P → Prop := fun f => predRank f y < rank f x
  let hmk_g : ∀ (f : LinExt P), goodF f → LinExt {z : Q // z ≠ m} := fun f hf =>
    ⟨(toSub.symm.trans f.1).trans (finCongr hcardSub.symm), fun {a b} hab => by
      rcases a with ⟨⟨oa⟩, ha⟩; rcases b with ⟨⟨ob⟩, hb⟩
      cases oa with
      | none => exact (ha rfl).elim
      | some ua =>
          cases ob with
          | none => exact (hb rfl).elim
          | some ub =>
              have hne : ua ≠ ub := fun h => ne_of_lt hab (by subst h; rfl)
              show (f.1 ua).val < (f.1 ub).val
              rcases le_of_lt hab with hle | ⟨hay, hxb⟩
              · exact f.2 (lt_of_le_of_ne hle hne)
              · have hax : f.1 ua < f.1 x := by
                  have hle' := rank_le_predRank_of_lt f hay
                  dsimp only [goodF] at hf
                  simp only [rank, Fin.lt_def] at hle' hf ⊢; omega
                rcases eq_or_lt_of_le hxb with rfl | hlt
                · exact hax
                · exact lt_trans hax (f.2 hlt)⟩
  have hrank_mk : ∀ (f : LinExt P) (hf : goodF f) (u : P) (ho : (⟨some u⟩ : Q) ≠ m),
      rank (hmk_g f hf) ⟨⟨some u⟩, ho⟩ = rank f u := fun _ _ _ _ => by
    simp [hmk_g, rank]
    rfl
  have herase_good : ∀ g : LinExt Q, goodF (eraseP g) := by
    intro g
    have h1' : predRank (eraseP g) y = predRank g m := (hpred_eq g).symm
    have hlt_m : predRank g m < rank g m := predRank_lt_rank g m
    have hmx_rk : rank g m < rank g xQ := by
      have := g.2 hmx; simp only [rank, Fin.lt_def] at *; omega
    have hx_er := rank_eraseExt_of_gt m g (toSub x) hmx_rk
    rw [hsubx] at hx_er
    change predRank (eraseP g) y < rank (eraseExt m g) (toSub x)
    omega
  have hpred_mk : ∀ (f : LinExt P) (hf : goodF f), erasedPredRank m (hmk_g f hf) = predRank f y := by
    intro f hf
    dsimp only [erasedPredRank, predRank]
    by_cases h1' : (Finset.univ.filter fun u : {z : Q // z ≠ m} => u.1 < m).Nonempty
    · have h2' : (predSet y).Nonempty := by
        obtain ⟨⟨⟨o⟩, ho⟩, hz⟩ := h1'
        cases o with
        | none => exact (ho rfl).elim
        | some u =>
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hz).2⟩⟩
      simp only [h1', h2', ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le h1' _ fun z hz => ?_
        rcases z with ⟨⟨o⟩, ho⟩
        cases o with
        | none => exact (ho rfl).elim
        | some u =>
            have hlt : u < y := le_of_lt (Finset.mem_filter.mp hz).2
            rw [hrank_mk f hf u ho]
            exact Finset.le_sup' (fun v => rank f v)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩ : u ∈ predSet y)
      · refine Finset.sup'_le h2' _ fun u hu => ?_
        have hlt : u < y := (Finset.mem_filter.mp hu).2
        have hmem : toSub u ∈ Finset.univ.filter (fun z : {z : Q // z ≠ m} => z.1 < m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne hlt (fun h => by have hv := congrArg MarkedPair.val h; simp [toSub, m] at hv)⟩
        rw [← hrank_mk f hf u (toSub u).2]
        exact Finset.le_sup' (fun z => rank (hmk_g f hf) z) hmem
    · have h2' : ¬ (predSet y).Nonempty := by
        intro ⟨u, hu⟩
        exact h1' ⟨toSub u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne (Finset.mem_filter.mp hu).2
            (fun h => by have hv := congrArg MarkedPair.val h; simp [toSub, m] at hv)⟩⟩
      simp only [h1', h2', ↓reduceDIte]
  have hsucc_mk : ∀ (f : LinExt P) (hf : goodF f),
      erasedSuccRank m (hmk_g f hf) = min (rank f x) (rank f y) := by
    intro f hf
    dsimp only [erasedSuccRank]
    have hmem_x : toSub x ∈ Finset.univ.filter (fun u : {z : Q // z ≠ m} => m < u.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmx⟩
    have hmem_y : toSub y ∈ Finset.univ.filter (fun u : {z : Q // z ≠ m} => m < u.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmy⟩
    have hne : (Finset.univ.filter fun u : {z : Q // z ≠ m} => m < u.1).Nonempty := ⟨_, hmem_y⟩
    simp only [hne, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · rw [← hrank_mk f hf x (toSub x).2]; exact Finset.inf'_le (fun u => rank (hmk_g f hf) u) hmem_x
      · rw [← hrank_mk f hf y (toSub y).2]; exact Finset.inf'_le (fun u => rank (hmk_g f hf) u) hmem_y
    · refine Finset.le_inf' hne _ fun z hz => ?_
      rcases z with ⟨⟨o⟩, ho⟩
      cases o with
      | none => exact (ho rfl).elim
      | some u =>
          rw [hrank_mk f hf u ho]
          rcases le_of_lt (show m < ⟨some u⟩ from (Finset.mem_filter.mp hz).2) with hxu | hyu
          · refine le_trans (min_le_left _ _) ?_
            rcases eq_or_lt_of_le hxu with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (by have := f.2 hlt; simp only [rank, Fin.lt_def] at *; omega)
          · refine le_trans (min_le_right _ _) ?_
            rcases eq_or_lt_of_le hyu with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (by have := f.2 hlt; simp only [rank, Fin.lt_def] at *; omega)
  have hslots_mk : ∀ (f : LinExt P) (hf : goodF f),
      legalSlots m (hmk_g f hf) = min (rank f x) (rank f y) - predRank f y := fun f hf => by
    unfold legalSlots; rw [hsucc_mk f hf, hpred_mk f hf]
  have herase_insert_mk : ∀ (f : LinExt P) (hf : goodF f) (k : Fin (legalSlots m (hmk_g f hf))),
      eraseP (insertExt m (hmk_g f hf) k) = f := by
    intro f hf k
    ext u
    show ((eraseExt m (insertExt m (hmk_g f hf) k)).1 (toSub u)).val = (f.1 u).val
    rw [eraseExt_insertExt]
    simp [hmk_g, toSub]
  -- Count `|A| = |{f : LinExt P | predRank f y < rank f x}| = e(P) * (1 - B)`.
  have hcardA : (Finset.univ.filter fun g : LinExt Q => rank g m = predRank g m + 1).card =
      (Finset.univ.filter fun f : LinExt P => ¬ rank f x < predRank f y).card := by
    have hne_pred : ∀ f : LinExt P, rank f x ≠ predRank f y := by
      intro f
      by_cases hne : (predSet y).Nonempty
      · obtain ⟨u, hu, hu_eq⟩ := exists_pred_eq_predRank f hne
        intro heq
        have hux : u = x := f.1.injective (Fin.ext (by simp only [rank] at heq hu_eq; omega))
        exact h1 (le_of_lt (by rw [← hux]; exact (Finset.mem_filter.mp hu).2))
      · rw [predRank_eq_zero_of_empty f hne]; have := rank_pos f x; omega
    refine Finset.card_bij (fun g _ => eraseP g)
      (fun g _ => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have := herase_good g; omega)
      (fun g₁ hg₁ g₂ hg₂ heq => by
        have he : eraseExt m g₁ = eraseExt m g₂ := by
          ext z; rcases z with ⟨⟨o⟩, hz⟩
          cases o with
          | none => exact (hz rfl).elim
          | some u =>
              have := congrArg (fun f : LinExt P => (f.1 u).val) heq
              exact this
        have h1' := (Finset.mem_filter.mp hg₁).2
        have h2' := (Finset.mem_filter.mp hg₂).2
        have hinv1 := (eraseInsertEquiv m).symm_apply_apply g₁
        have hinv2 := (eraseInsertEquiv m).symm_apply_apply g₂
        rw [← hinv1, ← hinv2]
        congr 1
        refine Sigma.ext he ?_
        have hval1 : ((eraseInsertEquiv m g₁).2).val = 0 := by
          change rank g₁ m - predRank g₁ m - 1 = 0
          omega
        have hval2 : ((eraseInsertEquiv m g₂).2).val = 0 := by
          change rank g₂ m - predRank g₂ m - 1 = 0
          omega
        exact (Fin.heq_ext_iff (by
          change legalSlots m (eraseExt m g₁) = legalSlots m (eraseExt m g₂)
          rw [he])).mpr (by omega))
      (fun f hf => by
        have hnotlt := (Finset.mem_filter.mp hf).2
        have hne := hne_pred f
        have hgood : goodF f := by dsimp only [goodF]; omega
        have hpos : 0 < legalSlots m (hmk_g f hgood) := by
          rw [hslots_mk f hgood]
          have := predRank_lt_rank f y; dsimp only [goodF] at hgood; omega
        refine ⟨insertExt m (hmk_g f hgood) ⟨0, hpos⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          herase_insert_mk f hgood ⟨0, hpos⟩⟩
        have hrk := rank_insertExt_self m (hmk_g f hgood) ⟨0, hpos⟩
        have hpr : predRank (insertExt m (hmk_g f hgood) ⟨0, hpos⟩) m =
            erasedPredRank m (hmk_g f hgood) := by
          rw [← erasedPredRank_eraseExt m (insertExt m (hmk_g f hgood) ⟨0, hpos⟩), eraseExt_insertExt]
        dsimp only at hrk; omega)
  -- Count `|C| = |{f : LinExt P | f y < f x}|`.
  have hcardC : (Finset.univ.filter fun g : LinExt Q => rank g yQ = rank g m + 1).card =
      (Finset.univ.filter fun f : LinExt P => f.1 y < f.1 x).card := by
    refine Finset.card_bij (fun g _ => eraseP g)
      (fun g hg => by
        have hC := (Finset.mem_filter.mp hg).2
        have hmx_rk : rank g m < rank g xQ := by
          have := g.2 hmx; simp only [rank, Fin.lt_def] at *; omega
        have hmy_rk : rank g m < rank g yQ := by
          have := g.2 hmy; simp only [rank, Fin.lt_def] at *; omega
        have hy_er := rank_eraseExt_of_gt m g (toSub y) hmy_rk
        have hx_er := rank_eraseExt_of_gt m g (toSub x) hmx_rk
        rw [hsuby] at hy_er; rw [hsubx] at hx_er
        have hxy_ne : rank g yQ ≠ rank g xQ := fun h => by
          have := g.1.injective (Fin.ext (show (g.1 yQ).val = (g.1 xQ).val by simp only [rank] at h; omega))
          exact h1 (le_of_eq (Option.some.inj (congrArg MarkedPair.val this)).symm)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        show ((eraseExt m g).1 (toSub y)).val < ((eraseExt m g).1 (toSub x)).val
        simp only [rank] at hy_er hx_er hC hmx_rk hxy_ne
        omega)
      (fun g₁ hg₁ g₂ hg₂ heq => by
        have he : eraseExt m g₁ = eraseExt m g₂ := by
          ext z; rcases z with ⟨⟨o⟩, hz⟩
          cases o with
          | none => exact (hz rfl).elim
          | some u => exact congrArg (fun f : LinExt P => (f.1 u).val) heq
        have h1' := (Finset.mem_filter.mp hg₁).2
        have h2' := (Finset.mem_filter.mp hg₂).2
        have hmy1 : rank g₁ m < rank g₁ yQ := by
          have := g₁.2 hmy; simp only [rank, Fin.lt_def] at *; omega
        have hmy2 : rank g₂ m < rank g₂ yQ := by
          have := g₂.2 hmy; simp only [rank, Fin.lt_def] at *; omega
        have hy1 := rank_eraseExt_of_gt m g₁ (toSub y) hmy1
        have hy2 := rank_eraseExt_of_gt m g₂ (toSub y) hmy2
        rw [hsuby] at hy1 hy2
        have hinv1 := (eraseInsertEquiv m).symm_apply_apply g₁
        have hinv2 := (eraseInsertEquiv m).symm_apply_apply g₂
        rw [← hinv1, ← hinv2]
        congr 1
        refine Sigma.ext he ?_
        have hval1 : ((eraseInsertEquiv m g₁).2).val =
            rank (eraseExt m g₁) (toSub y) - erasedPredRank m (eraseExt m g₁) - 1 := by
          change rank g₁ m - predRank g₁ m - 1 = _
          rw [erasedPredRank_eraseExt]; omega
        have hval2 : ((eraseInsertEquiv m g₂).2).val =
            rank (eraseExt m g₂) (toSub y) - erasedPredRank m (eraseExt m g₂) - 1 := by
          change rank g₂ m - predRank g₂ m - 1 = _
          rw [erasedPredRank_eraseExt]; omega
        exact (Fin.heq_ext_iff (by
          change legalSlots m (eraseExt m g₁) = legalSlots m (eraseExt m g₂)
          rw [he])).mpr (by rw [hval1, hval2, he]))
      (fun f hf => by
        have hfyx : rank f y < rank f x := by
          have := (Finset.mem_filter.mp hf).2; simp only [rank, Fin.lt_def] at *; omega
        have hgood : goodF f := lt_trans (predRank_lt_rank f y) hfyx
        have hpos : 0 < legalSlots m (hmk_g f hgood) := by
          rw [hslots_mk f hgood, min_eq_right (le_of_lt hfyx)]
          have := predRank_lt_rank f y; omega
        let k : Fin (legalSlots m (hmk_g f hgood)) := ⟨legalSlots m (hmk_g f hgood) - 1, by omega⟩
        refine ⟨insertExt m (hmk_g f hgood) k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          herase_insert_mk f hgood k⟩
        have hrk_m : rank (insertExt m (hmk_g f hgood) k) m = rank f y := by
          have h1' := rank_insertExt_self m (hmk_g f hgood) k
          have hk_val : k.val = legalSlots m (hmk_g f hgood) - 1 := rfl
          have h2' := hslots_mk f hgood
          rw [min_eq_right (le_of_lt hfyx)] at h2'
          have := predRank_lt_rank f y
          rw [hk_val, h2', hpred_mk f hgood] at h1'
          omega
        have hgt : rank (insertExt m (hmk_g f hgood) k) m <
            rank (insertExt m (hmk_g f hgood) k) yQ := by
          have := (insertExt m (hmk_g f hgood) k).2 hmy; simp only [rank, Fin.lt_def] at *; omega
        have hy_er := rank_eraseExt_of_gt m (insertExt m (hmk_g f hgood) k) (toSub y) hgt
        rw [eraseExt_insertExt, hsuby] at hy_er
        have hy_val : rank (hmk_g f hgood) (toSub y) = rank f y := hrank_mk f hgood y (toSub y).2
        omega)
  -- Lower bound `|A ∩ C| ≥ |{f : LinExt P | rank f y = rank f x + 1}|` via `moveYToFirstSlot`.
  have hcardAC_ge :
      (Finset.univ.filter fun f : LinExt P => rank f y = rank f x + 1).card ≤
      (Finset.univ.filter fun g : LinExt Q =>
        rank g m = predRank g m + 1 ∧ rank g yQ = rank g m + 1).card := by
    let S_src := Finset.univ.filter fun f : LinExt P => rank f y = rank f x + 1
    let S_dst := Finset.univ.filter fun g : LinExt Q =>
      rank g m = predRank g m + 1 ∧ rank g yQ = rank g m + 1
    -- For each `f ∈ S_src`, map `f ↦ insertExt m (hmk_g f' ...) ⟨0, ...⟩` where `f' = moveYToFirstSlot h1 h2 f hf`.
    have hmap_props : ∀ (f : LinExt P) (hf : rank f y = rank f x + 1),
        let f' := moveYToFirstSlot h1 h2 f hf
        rank f' y = predRank f' y + 1 ∧ predRank f' y < rank f' x := by
      intro f hf
      dsimp only
      set f' := moveYToFirstSlot h1 h2 f hf
      have hkm : predRank f y < (f.1 y).val := by
        have hpr := predRank_lt_rank f y
        have hfx_ne : rank f x ≠ predRank f y := by
          by_cases hne : (predSet y).Nonempty
          · obtain ⟨u, hu, hu_eq⟩ := exists_pred_eq_predRank f hne
            intro heq
            have hux : u = x := f.1.injective (Fin.ext (by simp only [rank] at heq hu_eq; omega))
            exact h1 (le_of_lt (by rw [← hux]; exact (Finset.mem_filter.mp hu).2))
          · rw [predRank_eq_zero_of_empty f hne]; have := rank_pos f x; omega
        simp only [rank] at hpr hf hfx_ne; omega
      have hfy' : rank f' y = predRank f y + 1 := by
        simp [f', rank, moveYToFirstSlot_val]
      have hfx' : rank f' x = rank f x + 1 := by
        have hxm : (f.1 x).val ≠ (f.1 y).val := by simp only [rank] at hf; omega
        have hmid : predRank f y ≤ (f.1 x).val ∧ (f.1 x).val < (f.1 y).val := by
          simp only [rank] at hf; omega
        simp [f', rank, moveYToFirstSlot_val, hxm, hmid]
      have hpred' : predRank f' y = predRank f y := by
        unfold predRank
        have hcongr : ∀ u ∈ predSet y, rank f' u = rank f u := by
          intro u hu
          have hle := rank_le_predRank_of_lt f (Finset.mem_filter.mp hu).2
          have hu1 : (f.1 u).val ≠ (f.1 y).val := by simp only [rank] at hle; omega
          have hu2 : ¬ (predRank f y ≤ (f.1 u).val ∧ (f.1 u).val < (f.1 y).val) := by
            simp only [rank] at hle; omega
          simp only [f', rank, moveYToFirstSlot_val, hu1, hu2, ↓reduceIte]
        by_cases hne : (predSet y).Nonempty
        · simp only [hne, ↓reduceDIte]
          exact Finset.sup'_congr hne rfl fun u hu => hcongr u hu
        · simp only [hne, ↓reduceDIte]
      rw [hpred', hfy', hfx']
      have : predRank f y < rank f x := by simp only [rank] at hf hkm ⊢; omega
      omega
    -- Moreover `f ↦ moveYToFirstSlot h1 h2 f hf` is injective on `S_src`!
    have hmove_inj : ∀ (f₁ f₂ : LinExt P) (h₁ : rank f₁ y = rank f₁ x + 1)
        (h₂ : rank f₂ y = rank f₂ x + 1),
        moveYToFirstSlot h1 h2 f₁ h₁ = moveYToFirstSlot h1 h2 f₂ h₂ → f₁ = f₂ := by
      intro f₁ f₂ h₁ h₂ heq
      -- Both `f₁` and `f₂` agree on `eraseExt y`! Wait: check the relative order of all `u ≠ y`!
      have hord_eq : ∀ u v : P, u ≠ y → v ≠ y → (f₁.1 u < f₁.1 v ↔ f₂.1 u < f₂.1 v) := by
        intro u v hu hv
        have hstep : ∀ (f : LinExt P) (hf : rank f y = rank f x + 1) (a b : P),
            a ≠ y → b ≠ y →
            ((moveYToFirstSlot h1 h2 f hf).1 a < (moveYToFirstSlot h1 h2 f hf).1 b ↔ f.1 a < f.1 b) := by
          intro f hf a b ha hb
          have ham : (f.1 a).val ≠ (f.1 y).val := fun h => ha (f.1.injective (Fin.ext h))
          have hbm : (f.1 b).val ≠ (f.1 y).val := fun h => hb (f.1.injective (Fin.ext h))
          rw [Fin.lt_def, Fin.lt_def, moveYToFirstSlot_val, moveYToFirstSlot_val]
          simp only [ham, hbm, ↓reduceIte]
          split_ifs <;> omega
        rw [← hstep f₁ h₁ u v hu hv, heq, hstep f₂ h₂ u v hu hv]
      -- Since `f₁` and `f₂` induce the same total order on `P \ {y}`, and in both `y` sits
      -- immediately after `x` (`rank f y = rank f x + 1`), they induce the SAME total order on `P`!
      have htot_eq : ∀ u v : P, f₁.1 u < f₁.1 v ↔ f₂.1 u < f₂.1 v := by
        intro u v
        by_cases hu : u = y <;> by_cases hv : v = y
        · rw [hu, hv]; simp
        · rw [hu]
          have h1_iff : f₁.1 y < f₁.1 v ↔ f₁.1 x < f₁.1 v := by
            have hvx : v ≠ x → (f₁.1 v).val ≠ (f₁.1 x).val := fun h h' => h (f₁.1.injective (Fin.ext h'))
            have hvy : (f₁.1 v).val ≠ (f₁.1 y).val := fun h' => hv (f₁.1.injective (Fin.ext h'))
            simp only [rank, Fin.lt_def] at h₁ ⊢; omega
          have h2_iff : f₂.1 y < f₂.1 v ↔ f₂.1 x < f₂.1 v := by
            have hvy : (f₂.1 v).val ≠ (f₂.1 y).val := fun h' => hv (f₂.1.injective (Fin.ext h'))
            simp only [rank, Fin.lt_def] at h₂ ⊢; omega
          rw [h1_iff, h2_iff]
          exact hord_eq x v (fun h => h1 (le_of_eq h)) hv
        · rw [hv]
          have h1_iff : f₁.1 u < f₁.1 y ↔ f₁.1 u ≤ f₁.1 x := by
            simp only [rank, Fin.lt_def, Fin.le_def] at h₁ ⊢; omega
          have h2_iff : f₂.1 u < f₂.1 y ↔ f₂.1 u ≤ f₂.1 x := by
            simp only [rank, Fin.lt_def, Fin.le_def] at h₂ ⊢; omega
          rw [h1_iff, h2_iff, ← not_lt, ← not_lt]
          exact not_congr (hord_eq x u (fun h => h1 (le_of_eq h)) hu)
        · exact hord_eq u v hu hv
      ext u
      have hcard : ∀ (f : LinExt P), (Finset.univ.filter fun v : P => f.1 v < f.1 u).card = (f.1 u).val := by
        intro f
        refine (Finset.card_bij (fun v _ => (f.1 v).val)
          (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
          (fun v₁ _ v₂ _ h => f.1.injective (Fin.ext h))
          (fun k hk => ⟨f.1.symm ⟨k, lt_trans (Finset.mem_range.mp hk) (f.1 u).isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.lt_def] using Finset.mem_range.mp hk⟩,
            by simp⟩)).trans (Finset.card_range _)
      rw [← hcard f₁, ← hcard f₂]
      congr 1; ext v; simp [htot_eq v u]
    have hneQ : Nonempty (LinExt Q) := Fintype.card_pos_iff.mp (linExtCard_pos (P := Q))
    let φ : (f : LinExt P) → (hf : rank f y = rank f x + 1) → LinExt Q := fun f hf =>
      let f' := moveYToFirstSlot h1 h2 f hf
      let hp := hmap_props f hf
      have hpos : 0 < legalSlots m (hmk_g f' hp.2) := by
        have hp1 : rank f' y = predRank f' y + 1 := hp.1
        have hp2 : predRank f' y < rank f' x := hp.2
        rw [hslots_mk f' hp.2]; omega
      insertExt m (hmk_g f' hp.2) ⟨0, hpos⟩
    have hφ_mem : ∀ (f : LinExt P) (hf : rank f y = rank f x + 1),
        rank (φ f hf) m = predRank (φ f hf) m + 1 ∧ rank (φ f hf) yQ = rank (φ f hf) m + 1 := by
      intro f hf
      let f' := moveYToFirstSlot h1 h2 f hf
      have hp := hmap_props f hf
      have hp1 : rank f' y = predRank f' y + 1 := hp.1
      have hp2 : predRank f' y < rank f' x := hp.2
      have hpos : 0 < legalSlots m (hmk_g f' hp.2) := by
        rw [hslots_mk f' hp.2]; omega
      have hφ_eq : φ f hf = insertExt m (hmk_g f' hp.2) ⟨0, hpos⟩ := rfl
      rw [hφ_eq]
      constructor
      · have hrk := rank_insertExt_self m (hmk_g f' hp.2) ⟨0, hpos⟩
        have hpr : predRank (insertExt m (hmk_g f' hp.2) ⟨0, hpos⟩) m =
            erasedPredRank m (hmk_g f' hp.2) := by
          rw [← erasedPredRank_eraseExt m _, eraseExt_insertExt]
        dsimp only at hrk; omega
      · have hrk := rank_insertExt_self m (hmk_g f' hp.2) ⟨0, hpos⟩
        have hpr : erasedPredRank m (hmk_g f' hp.2) = predRank f' y := hpred_mk f' hp.2
        have hgt : rank (insertExt m (hmk_g f' hp.2) ⟨0, hpos⟩) m <
            rank (insertExt m (hmk_g f' hp.2) ⟨0, hpos⟩) yQ := by
          have := (insertExt m (hmk_g f' hp.2) ⟨0, hpos⟩).2 hmy
          simp only [rank, Fin.lt_def] at *; omega
        have hy_er := rank_eraseExt_of_gt m
          (insertExt m (hmk_g f' hp.2) ⟨0, hpos⟩) (toSub y) hgt
        rw [eraseExt_insertExt, hsuby] at hy_er
        have hy_val : rank (hmk_g f' hp.2) (toSub y) = rank f' y := hrank_mk f' hp.2 y (toSub y).2
        dsimp only at hrk; omega
    refine Finset.card_le_card_of_injOn
      (fun f => if hf : rank f y = rank f x + 1 then φ f hf else Classical.choice hneQ)
      (fun f hf => by
        have hfy : rank f y = rank f x + 1 := (Finset.mem_filter.mp hf).2
        simp only [hfy, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_mem f hfy⟩)
      (fun f₁ hf₁ f₂ hf₂ heq => by
        have h1' : rank f₁ y = rank f₁ x + 1 := (Finset.mem_filter.mp hf₁).2
        have h2' : rank f₂ y = rank f₂ x + 1 := (Finset.mem_filter.mp hf₂).2
        simp only [h1', h2', ↓reduceDIte] at heq
        have her := congrArg eraseP heq
        dsimp only [φ] at her
        rw [herase_insert_mk _ (hmap_props f₁ h1').2, herase_insert_mk _ (hmap_props f₂ h2').2] at her
        exact hmove_inj f₁ f₂ h1' h2' her)
  -- Assemble the inequality from `hcorr`.
  have hEQ_real : (linExtCard Q : ℝ) =
      (linExtCard P : ℝ) * expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)) := by
    rw [hcard_Q_eq, Nat.cast_sum]
    unfold expect
    have hEP : (linExtCard P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (linExtCard_pos (P := P)).ne'
    field_simp [hEP]
  have hEQ_pos : (0 : ℝ) < (linExtCard Q : ℝ) := Nat.cast_pos.mpr (linExtCard_pos (P := Q))
  have hEP_pos : (0 : ℝ) < (linExtCard P : ℝ) := Nat.cast_pos.mpr (linExtCard_pos (P := P))
  have hprobA_val : prob Q (fun g : LinExt Q => rank g m = predRank g m + 1) =
      (linExtCard P : ℝ) * (1 - prob P (fun f : LinExt P => rank f x < predRank f y)) / (linExtCard Q : ℝ) := by
    have hcompl :
        ((Finset.univ.filter fun f : LinExt P => ¬ rank f x < predRank f y).card : ℝ) =
        (linExtCard P : ℝ) * (1 - prob P (fun f : LinExt P => rank f x < predRank f y)) := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (LinExt P))) (p := fun f : LinExt P => rank f x < predRank f y)
      have hP : (Finset.univ : Finset (LinExt P)).card = linExtCard P := rfl
      rw [hP] at hadd
      rw [prob_eq_expect]
      unfold expect
      rw [Finset.sum_boole]
      have hcast : ((Finset.univ.filter fun f : LinExt P => rank f x < predRank f y).card : ℝ) +
          ((Finset.univ.filter fun f : LinExt P => ¬ rank f x < predRank f y).card : ℝ) =
          (linExtCard P : ℝ) := by exact_mod_cast hadd
      field_simp [hEP_pos.ne']
      linarith
    rw [prob_eq_expect]
    unfold expect
    rw [Finset.sum_boole, hcardA, hcompl]
  have hprobC_val : prob Q (fun g : LinExt Q => rank g yQ = rank g m + 1) =
      (linExtCard P : ℝ) * probLt P y x / (linExtCard Q : ℝ) := by
    unfold probLt
    rw [prob_eq_expect, prob_eq_expect]
    unfold expect
    rw [Finset.sum_boole, Finset.sum_boole, hcardC]
    field_simp [hEP_pos.ne']
  have hprobAC_ge :
      (linExtCard P : ℝ) * prob P (fun f : LinExt P => rank f y = rank f x + 1) / (linExtCard Q : ℝ) ≤
      prob Q (fun g : LinExt Q => rank g m = predRank g m + 1 ∧ rank g yQ = rank g m + 1) := by
    rw [prob_eq_expect, prob_eq_expect]
    unfold expect
    rw [Finset.sum_boole, Finset.sum_boole]
    have hcast : ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + 1).card : ℝ) ≤
        ((Finset.univ.filter fun g : LinExt Q =>
          rank g m = predRank g m + 1 ∧ rank g yQ = rank g m + 1).card : ℝ) := by
      exact_mod_cast hcardAC_ge
    have hsimp : (linExtCard P : ℝ) *
        (((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + 1).card : ℝ) /
          (linExtCard P : ℝ)) =
        ((Finset.univ.filter fun f : LinExt P => rank f y = rank f x + 1).card : ℝ) := by
      field_simp [hEP_pos.ne']
    rw [hsimp]
    exact div_le_div_of_nonneg_right hcast (le_of_lt hEQ_pos)
  have hineq := hprobAC_ge.trans hcorr
  rw [hprobA_val, hprobC_val] at hineq
  have hb_pos : 0 < prob P (fun f : LinExt P => rank f y = rank f x + 1) := prob_adj_pos h1 h2
  have hEN_pos : 0 < expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)) := by
    nlinarith [hEQ_real, hEQ_pos, hEP_pos]
  rw [hEQ_real] at hineq
  have hmul := mul_le_mul_of_nonneg_right hineq
    (le_of_lt (mul_pos (sq_pos_of_pos hEP_pos) (sq_pos_of_pos hEN_pos)))
  have hstep :
      expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)) *
        prob P (fun f : LinExt P => rank f y = rank f x + 1) ≤
      (1 - prob P (fun f : LinExt P => rank f x < predRank f y)) * probLt P y x := by
    have hEne : (linExtCard P : ℝ) ≠ 0 := hEP_pos.ne'
    have hNne : expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)) ≠ 0 :=
      hEN_pos.ne'
    have h1_eq :
        (linExtCard P : ℝ) * prob P (fun f : LinExt P => rank f y = rank f x + 1) /
          ((linExtCard P : ℝ) *
            expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ))) *
          ((linExtCard P : ℝ) ^ 2 *
            expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)) ^ 2) =
        (linExtCard P : ℝ) ^ 2 *
          (expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)) *
            prob P (fun f : LinExt P => rank f y = rank f x + 1)) := by
      field_simp [hEne, hNne]
    have h2_eq :
        (linExtCard P : ℝ) * (1 - prob P (fun f : LinExt P => rank f x < predRank f y)) /
          ((linExtCard P : ℝ) *
            expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ))) *
          ((linExtCard P : ℝ) * probLt P y x /
            ((linExtCard P : ℝ) *
              expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)))) *
          ((linExtCard P : ℝ) ^ 2 *
            expect P (fun f : LinExt P => ((min (rank f x) (rank f y) - predRank f y : ℕ) : ℝ)) ^ 2) =
        (linExtCard P : ℝ) ^ 2 *
          ((1 - prob P (fun f : LinExt P => rank f x < predRank f y)) * probLt P y x) := by
      field_simp [hEne, hNne]
    rw [h1_eq, h2_eq] at hmul
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hEP_pos)
  exact (le_div_iff₀ hb_pos).mpr hstep

end PosetNeighbors0311
