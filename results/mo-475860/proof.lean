import OMAStatements.S_mo_475860

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
open OMA.S_mo_475860
open WindowBlocks WindowTransfer WindowExamples WindowWitness

namespace MovingWindowProof

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem measurable_slice {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (N k : ℕ) : Measurable (slice X N k) :=
  measurable_pi_lambda _ (fun i => hX (k+i))

theorem measurable_allowed (N : ℕ) (a b : ℝ) : MeasurableSet (allowed N a b) :=
  measurableSet_Ioo.preimage (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)

theorem measurable_good {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (N : ℕ) (a b : ℝ) (k : ℕ) : MeasurableSet (good X N a b k) :=
  (measurable_allowed N a b).preimage (measurable_slice hX N k)

theorem measurable_survive {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (N : ℕ) (a b : ℝ) (t : ℕ) : MeasurableSet (survive X N a b t) := by
  have he : survive X N a b t = ⋂ i : Fin t, good X N a b i := by
    ext w
    simp only [survive, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i => h i i.isLt, fun h k hk => h ⟨k, hk⟩⟩
  rw [he]
  exact MeasurableSet.iInter (fun i => measurable_good hX N a b i)

theorem measurable_exit {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (N : ℕ) (a b : ℝ) : Measurable (exitTime X N a b) :=
  Measurable.tsum fun i => measurable_const.indicator (measurable_survive hX N a b (i+1))

theorem map_slice {P : Measure Ω} {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = ν)
    (N k : ℕ) : P.map (slice X N k) = Measure.pi (fun _ : Fin N => ν) := by
  have hinj : Function.Injective (fun i : Fin N => k + (i : ℕ)) := by
    intro i j hij
    apply Fin.ext
    exact Nat.add_left_cancel hij
  have he := (hi.precomp hinj).map_fun_eq_pi_map (fun i : Fin N => (hX (k+i)).aemeasurable)
  change Measure.map (fun (w : Ω) (i : Fin N) => X (k+i) w) P = _
  simpa only [hl] using he

theorem measure_good {P : Measure Ω} {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = ν)
    (N : ℕ) (a b : ℝ) (k : ℕ) : P (good X N a b k) = single ν N a b := by
  rw [good, ← Measure.map_apply (measurable_slice hX N k) (measurable_allowed N a b),
    map_slice hX hi hl, single]

def extend (S : Finset ℕ) (u : S → ℝ) (i : ℕ) : ℝ :=
  if hi : i ∈ S then u ⟨i, hi⟩ else 0

def cut (S : Finset ℕ) (X : ℕ → Ω → ℝ) (w : Ω) : Paths :=
  extend S (fun i => X i w)

theorem cut_apply_of_mem {S : Finset ℕ} {i : ℕ} (hi : i ∈ S)
    (X : ℕ → Ω → ℝ) (w : Ω) : cut S X w i = X i w := by
  simp [cut, extend, hi]

theorem measurable_extend (S : Finset ℕ) : Measurable (extend S) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ S
  · simpa only [extend, dif_pos hi] using (measurable_pi_apply (⟨i, hi⟩ : S) :
      Measurable (fun u : S → ℝ => u ⟨i, hi⟩))
  · simpa only [extend, dif_neg hi] using (measurable_const :
      Measurable (fun _ : S → ℝ => (0 : ℝ)))

theorem indep_cut {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    {S T : Finset ℕ} (hd : Disjoint S T) : IndepFun (cut S X) (cut T X) P :=
  (hi.indepFun_finset S T hd hX).comp (measurable_extend S) (measurable_extend T)

theorem slice_cut {S : Finset ℕ} {X : ℕ → Ω → ℝ} {N k : ℕ}
    (hc : ∀ i : Fin N, k + (i : ℕ) ∈ S) (w : Ω) :
    slice coordinate N k (cut S X w) = slice X N k w := by
  funext i
  exact cut_apply_of_mem (hc i) X w

theorem survive_cut {S : Finset ℕ} {X : ℕ → Ω → ℝ} {N : ℕ} {a b : ℝ} {t : ℕ}
    (hc : ∀ k < t, ∀ i : Fin N, k + (i : ℕ) ∈ S) (w : Ω) :
    cut S X w ∈ survive coordinate N a b t ↔ w ∈ survive X N a b t := by
  change (∀ k < t, slice coordinate N k (cut S X w) ∈ allowed N a b) ↔
    (∀ k < t, slice X N k w ∈ allowed N a b)
  exact forall_congr' fun k => forall_congr' fun hk => by rw [slice_cut (hc k hk)]

theorem measurable_advance (n : ℕ) : Measurable (fun p : History n × ℝ => advance p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i.val + 1 < n
  · simpa only [advance, dif_pos hi, Function.comp_def] using
      (measurable_pi_apply (⟨i.val + 1, hi⟩ : Fin n)).comp
        (measurable_fst : Measurable (Prod.fst : History n × ℝ → History n))
  · simpa only [advance, dif_neg hi] using
      (measurable_snd : Measurable (Prod.snd : History n × ℝ → ℝ))

theorem measurable_pass (n : ℕ) (a b : ℝ) :
    MeasurableSet {p : History n × ℝ | pass a b p.1 p.2} := by
  apply measurableSet_Ioo.preimage
  exact (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_fst).add
    measurable_snd

theorem measurable_step {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℝ}
    {g : History n → ℝ≥0∞} (hg : Measurable g) : Measurable (step ν a b g) :=
  Measurable.lintegral_prod_right
    ((hg.comp (measurable_advance n)).ite (measurable_pass n a b) measurable_const)

theorem pass_slice (X : ℕ → Ω → ℝ) (n k : ℕ) (a b : ℝ) (w : Ω) :
    pass a b (slice X n k w) (X (k+n) w) ↔ w ∈ good X (n+1) a b k := by
  change _ ↔ (∑ i : Fin (n+1), X (k+i) w) ∈ Ioo a b
  rw [Fin.sum_univ_castSucc]
  rfl

theorem advance_slice (X : ℕ → Ω → ℝ) (n k : ℕ) (w : Ω) :
    advance (slice X n k w) (X (k+n) w) = slice X n (k+1) w := by
  funext i
  dsimp only [advance, slice]
  split
  · exact congrArg (fun j => X j w) (show k + (i.val+1) = k+1+i.val by omega)
  · exact congrArg (fun j => X j w) (show k+n = k+1+i.val by have := i.isLt; omega)

theorem survive_succ (X : ℕ → Ω → ℝ) (N : ℕ) (a b : ℝ) (t : ℕ) :
    survive X N a b (t+1) = survive X N a b t ∩ good X N a b t := by
  ext w
  simp only [survive, mem_ofPred_eq, mem_inter_iff]
  constructor
  · exact fun h => ⟨fun k hk => h k (by omega), h t (by omega)⟩
  · rintro ⟨h, ht⟩ k hk
    by_cases hkt : k < t
    · exact h k hkt
    · rwa [show k = t by omega]

noncomputable def propagate {n : ℕ} (a b : ℝ) (t : ℕ) (g : History n → ℝ≥0∞)
    (p : Paths × ℝ) : ℝ≥0∞ :=
  if p.1 ∈ survive coordinate (n+1) a b t then
    if pass a b (slice coordinate n t p.1) p.2 then
      g (advance (slice coordinate n t p.1) p.2)
    else 0
  else 0

theorem measurable_propagate {n t : ℕ} {a b : ℝ} {g : History n → ℝ≥0∞}
    (hg : Measurable g) : Measurable (propagate a b t g) := by
  have hc : ∀ i, Measurable (coordinate i) := measurable_pi_apply
  unfold propagate
  apply Measurable.ite ((measurable_survive hc (n+1) a b t).preimage measurable_fst)
  · have hm : Measurable (fun p : Paths × ℝ => (slice coordinate n t p.1, p.2)) :=
      ((measurable_slice hc n t).comp measurable_fst).prodMk measurable_snd
    have hg' : Measurable (fun p : History n × ℝ =>
        if pass a b p.1 p.2 then g (advance p.1 p.2) else 0) :=
      (hg.comp (measurable_advance n)).ite (measurable_pass n a b) measurable_const
    exact hg'.comp hm
  · exact measurable_const

theorem integral_propagate {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = ν)
    {n t : ℕ} {a b : ℝ} {g : History n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w, (survive X (n+1) a b (t+1)).indicator (fun w => g (slice X n (t+1) w)) w ∂P) =
    ∫⁻ w, (survive X (n+1) a b t).indicator
      (fun w => step ν a b g (slice X n t w)) w ∂P := by
  classical
  let A := cut (Finset.range (t+n)) X
  have hA : Measurable A := (measurable_extend _).comp
    (measurable_pi_lambda _ fun i => hX i)
  have hc : ∀ i, Measurable (coordinate i) := measurable_pi_apply
  have hs (w : Ω) : slice coordinate n t (A w) = slice X n t w := by
    apply slice_cut
    intro i
    have := i.isLt
    simp only [Finset.mem_range]
    omega
  have hu (w : Ω) : A w ∈ survive coordinate (n+1) a b t ↔ w ∈ survive X (n+1) a b t := by
    apply survive_cut
    intro k hk i
    have := i.isLt
    simp only [Finset.mem_range]
    omega
  have hd : Disjoint (Finset.range (t+n)) {t+n} := by simp
  have hI : IndepFun A (X (t+n)) P := by
    have h := (indep_cut hX hi hd).comp measurable_id (hc (t+n))
    simpa only [Function.id_comp, Function.comp_def, id_eq, coordinate,
      cut_apply_of_mem (Finset.mem_singleton_self (t+n))] using h
  have hm := measurable_propagate (t:=t) (a:=a) (b:=b) hg
  calc
    _ = ∫⁻ w, propagate a b t g (A w, X (t+n) w) ∂P := by
      apply lintegral_congr
      intro w
      dsimp only [propagate]
      rw [hs, survive_succ, hu, pass_slice, advance_slice]
      by_cases hw : w ∈ survive X (n+1) a b t <;>
        by_cases hv : w ∈ good X (n+1) a b t <;>
        simp [Set.indicator, hw, hv]
    _ = ∫⁻ p, propagate a b t g p ∂(P.map A).prod ν := by
      rw [← hl (t+n), ← hI.map_prod_eq_prod_map_map hA.aemeasurable (hX _).aemeasurable,
        lintegral_map hm (hA.prodMk (hX _))]
    _ = ∫⁻ w, ∫⁻ x, propagate a b t g (A w, x) ∂ν ∂P := by
      rw [lintegral_prod _ hm.aemeasurable]
      exact lintegral_map (Measurable.lintegral_prod_right (by simpa only [Function.uncurry_def] using hm)) hA
    _ = _ := by
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ survive X (n+1) a b t
      · simp only [propagate, hu, hw, if_true, hs, indicator_of_mem, step]
      · simp [propagate, hu, hw, Set.indicator]

theorem transfer_aux {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = ν)
    (n : ℕ) (a b : ℝ) (t : ℕ) (g : History n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w, (survive X (n+1) a b t).indicator (fun w => g (slice X n t w)) w ∂P) =
      ∫⁻ h, (step ν a b)^[t] g h ∂(Measure.pi fun _ : Fin n => ν) := by
  induction t generalizing g with
  | zero =>
    have hzero : survive X (n+1) a b 0 = univ := by ext w; simp [survive]
    rw [hzero, indicator_univ, Function.iterate_zero, id,
      ← map_slice hX hi hl n 0, lintegral_map hg (measurable_slice hX n 0)]
  | succ t ih =>
    rw [integral_propagate hX hi hl hg, ih _ (measurable_step hg), Function.iterate_succ_apply]

theorem transfer {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = ν)
    (n : ℕ) (a b : ℝ) (t : ℕ) :
    P (survive X (n+1) a b t) =
      ∫⁻ h, (step (n:=n) ν a b)^[t] (fun _ => 1) h ∂(Measure.pi fun _ : Fin n => ν) := by
  rw [← lintegral_indicator_one (measurable_survive hX (n+1) a b t)]
  exact transfer_aux hX hi hl n a b t _ measurable_const

theorem tail_identity {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (N : ℕ) (a b : ℝ) :
    (∫⁻ w, exitTime X N a b w ∂P) = ∑' t : ℕ, P (survive X N a b (t+1)) := by
  change (∫⁻ w, ∑' t : ℕ, (survive X N a b (t+1)).indicator 1 w ∂P) = _
  rw [lintegral_tsum]
  · congr 1
    funext t
    exact lintegral_indicator_one (measurable_survive hX N a b (t+1))
  · exact fun t => (measurable_const.indicator (measurable_survive hX N a b (t+1))).aemeasurable

def blockEvent (X : ℕ → Ω → ℝ) (N : ℕ) (a b : ℝ) (m : ℕ) : Set Ω :=
  {w | ∀ j < m, w ∈ good X N a b (j*N)}

theorem measurable_blockEvent {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (N : ℕ) (a b : ℝ) (m : ℕ) : MeasurableSet (blockEvent X N a b m) := by
  have he : blockEvent X N a b m = ⋂ i : Fin m, good X N a b (i*N) := by
    ext w
    simp only [blockEvent, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i => h i i.isLt, fun h j hj => h ⟨j, hj⟩⟩
  rw [he]
  exact MeasurableSet.iInter (fun i => measurable_good hX N a b (i*N))

theorem measure_blockEvent {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = ν)
    (N : ℕ) (a b : ℝ) (m : ℕ) :
    P (blockEvent X N a b m) = (single ν N a b)^m := by
  induction m with
  | zero =>
    have h : blockEvent X N a b 0 = univ := by ext w; simp [blockEvent]
    rw [h, measure_univ, pow_zero]
  | succ m ih =>
    let S := Finset.range (m*N)
    let T := Finset.Ico (m*N) (m*N+N)
    have hd : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro i hiS hiT
      exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hiT).1) (Finset.mem_range.mp hiS)
    have hc : ∀ i, Measurable (coordinate i) := measurable_pi_apply
    have hS : cut S X ⁻¹' blockEvent coordinate N a b m = blockEvent X N a b m := by
      ext w
      change (∀ j < m, slice coordinate N (j*N) (cut S X w) ∈ allowed N a b) ↔ _
      unfold blockEvent
      simp only [mem_ofPred_eq]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have hmem (i : Fin N) : j*N+(i:ℕ) ∈ S := by
        apply Finset.mem_range.mpr
        calc
          j*N+(i:ℕ) < j*N+N := Nat.add_lt_add_left i.isLt _
          _ = (j+1)*N := (Nat.succ_mul ..).symm
          _ ≤ m*N := Nat.mul_le_mul_right _ (by omega)
      rw [slice_cut hmem]
      rfl
    have hT : cut T X ⁻¹' good coordinate N a b (m*N) = good X N a b (m*N) := by
      ext w
      change slice coordinate N (m*N) (cut T X w) ∈ allowed N a b ↔
        slice X N (m*N) w ∈ allowed N a b
      rw [slice_cut]
      exact fun i => Finset.mem_Ico.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩
    have hsucc : blockEvent X N a b (m+1) = blockEvent X N a b m ∩ good X N a b (m*N) := by
      ext w
      simp only [blockEvent, mem_ofPred_eq, mem_inter_iff]
      constructor
      · exact fun h => ⟨fun j hj => h j (by omega), h m (by omega)⟩
      · rintro ⟨h, hm⟩ j hj
        by_cases hjm : j < m
        · exact h j hjm
        · rwa [show j = m by omega]
    have hf := indepFun_iff_measure_inter_preimage_eq_mul.mp (indep_cut hX hi hd)
      _ _ (measurable_blockEvent hc N a b m) (measurable_good hc N a b (m*N))
    rw [hS, hT] at hf
    rw [hsucc, hf, ih, measure_good hX hi hl, pow_succ]

theorem block_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = ν)
    {N : ℕ} (hN : 0 < N) (a b : ℝ) (t : ℕ) :
    P (survive X N a b t) ≤ (single ν N a b)^(t ⌈/⌉ N) := by
  rw [← measure_blockEvent hX hi hl]
  apply measure_mono
  intro w hw j hj
  apply hw (j*N)
  by_contra! h
  exact (not_le_of_gt hj) ((ceilDiv_le_iff_le_mul hN).mpr (by rwa [Nat.mul_comm]))

theorem geometric_tail {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : q ≤ 1) (L : ℕ)
    (f : ℕ → ℝ≥0∞) (hf : ∀ t, f t ≤ q^((t+1) ⌈/⌉ N)) :
    ∑' t, f (t+L*N) ≤ (N : ℝ≥0∞) * q^(L+1) / (1-q) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let e := (Nat.divModEquiv N).symm
  rw [← e.tsum_eq (fun t => f (t+L*N))]
  calc
    _ ≤ ∑' p : ℕ × Fin N, q^(L+1+p.1) := by
      refine ENNReal.tsum_le_tsum (fun p => ?_)
      refine (hf _).trans (pow_le_pow_of_le_one (by simp) hq ?_)
      have he : e p = N * p.1 + (p.2 : ℕ) := by
        simp [e, Nat.divModEquiv_symm_apply, Nat.mul_comm]
      rw [he]
      by_contra! hc
      have hh := (ceilDiv_le_iff_le_mul hN).mp (show
        (N*p.1+(p.2:ℕ)+L*N+1) ⌈/⌉ N ≤ L+p.1 by omega)
      rw [Nat.mul_add, Nat.mul_comm N L] at hh
      omega
    _ = _ := by
      rw [@ENNReal.tsum_prod ℕ (Fin N) (fun j _ => q^(L+1+j))]
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, pow_add, ← mul_assoc, ENNReal.tsum_mul_left,
        ENNReal.tsum_geometric, div_eq_mul_inv]

theorem survive_full {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = ν)
    {N : ℕ} {a b : ℝ} (hq : single ν N a b = 1) :
    ∀ᵐ w ∂P, exitTime X N a b w = ∞ := by
  have he (k : ℕ) : ∀ᵐ w ∂P, w ∈ good X N a b k := by
    have hg := measure_good hX hi hl N a b k
    rw [hq] at hg
    rw [ae_iff]
    change P (good X N a b k)ᶜ = 0
    rw [measure_compl (measurable_good hX N a b k) (by simp [hg]), hg, measure_univ, tsub_self]
  filter_upwards [ae_all_iff.mpr he] with w hw
  unfold exitTime
  have hs (k : ℕ) : w ∈ survive X N a b (k+1) := fun j _ => hw j
  simp [indicator_of_mem (hs _), ENNReal.tsum_const]

theorem tsum_split (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' t, f t) = (∑ t ∈ Finset.range k, f t) + ∑' t, f (t+k) := by
  rw [← (finSumNatEquiv k).tsum_eq f, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [finSumNatEquiv_apply_left, finSumNatEquiv_apply_right, tsum_fintype,
    Fin.sum_univ_eq_sum_range, Nat.add_comm k]

theorem mean_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = ν)
    {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    let q := single ν N a b
    let total := ∫⁻ w, exitTime X N a b w ∂P
    (q = 1 → total = ∞) ∧ (q < 1 → total < ∞) ∧
    (∀ L : ℕ, let partialSum := ∑ t ∈ Finset.range (L*N), P (survive X N a b (t+1))
      partialSum ≤ total ∧ total ≤ partialSum + N*q^(L+1)/(1-q)) := by
  dsimp only
  let q := single ν N a b
  let f := fun t => P (survive X N a b (t+1))
  have hq : q ≤ 1 := prob_le_one
  have hf (t : ℕ) : f t ≤ q^((t+1) ⌈/⌉ N) := block_bound hX hi hl hN a b (t+1)
  have ht (L : ℕ) : (∫⁻ w, exitTime X N a b w ∂P) ≤
      (∑ t ∈ Finset.range (L*N), f t) + N*q^(L+1)/(1-q) := by
    rw [tail_identity hX]
    change (∑' t, f t) ≤ _
    rw [tsum_split f (L*N)]
    exact add_le_add le_rfl (geometric_tail hN hq L f hf)
  refine ⟨?_, ?_, fun L => ⟨?_, ht L⟩⟩
  · intro h
    rw [lintegral_congr_ae (survive_full hX hi hl h)]
    simp
  · intro h
    refine (ht 0).trans_lt ?_
    simp only [zero_mul, Finset.range_zero, Finset.sum_empty, zero_add]
    have hqtop : q ≠ ∞ := ne_of_lt (h.trans ENNReal.one_lt_top)
    exact ENNReal.div_lt_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hqtop))
      (ne_of_gt (tsub_pos_of_lt h))
  · rw [tail_identity hX]
    exact Summable.sum_le_tsum _ (fun _ _ => by simp) ENNReal.summable

theorem three_prob {p h : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) :
    IsProbabilityMeasure (threeAtom p h) := by
  constructor
  simp only [threeAtom, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply',
    MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_add (add_nonneg hp hp) hr]
  have he : p+p+(1-2*p) = 1 := by ring
  simp [he]

theorem three_integral {p h : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) (f : ℝ → ℝ) :
    (∫ x, f x ∂threeAtom p h) = p * f h + p * f (-h) + (1-2*p) * f 0 := by
  have hd (x : ℝ) (c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by simp : ‖f x‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top
  unfold threeAtom
  rw [integral_add_measure (integrable_add_measure.mpr ⟨hd h p, hd (-h) p⟩) (hd 0 _),
    integral_add_measure (hd h p) (hd (-h) p)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal, hp, hr]

theorem three_mean {p h : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) :
    (∫ x, x ∂threeAtom p h) = 0 := by
  rw [three_integral hp hr (fun x => x)]
  ring

theorem three_variance {p h : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) :
    variance (fun x : ℝ => x) (threeAtom p h) = 2*p*h^2 := by
  rw [variance_eq_integral (X:=fun x : ℝ => x) measurable_id.aemeasurable, three_mean hp hr]
  rw [three_integral hp hr (fun x => (x-0)^2)]
  ring

theorem small_prob : IsProbabilityMeasure small := three_prob (by norm_num) (by norm_num)

theorem large_prob : IsProbabilityMeasure large := three_prob (by norm_num) (by norm_num)

theorem small_single {N : ℕ} : single small N (lower N) (upper N) = 1 := by
  letI := small_prob
  let s : Set ℝ := Icc (-1) 1
  have hs : small s = 1 := by
    have hu : small univ = 1 := measure_univ
    convert hu using 1
    simp [small, threeAtom, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
      s, Set.indicator]
  have hsub : univ.pi (fun _ : Fin N => s) ⊆ allowed N (lower N) (upper N) := by
    intro x hx
    have h (i : Fin N) : x i ∈ s := hx i (mem_univ i)
    have hlow : -(N:ℝ) ≤ ∑ i, x i := by
      simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (h i).1) :
        (∑ _ : Fin N, (-1 : ℝ)) ≤ ∑ i, x i)
    have hupp : (∑ i, x i) ≤ (N:ℝ) := by
      simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (h i).2) :
        (∑ i, x i) ≤ ∑ _ : Fin N, (1 : ℝ))
    change lower N < (∑ i, x i) ∧ (∑ i, x i) < upper N
    unfold lower upper
    constructor <;> linarith
  apply le_antisymm
  · exact (measure_mono (subset_univ _)).trans_eq measure_univ
  · have hm := measure_mono (μ := Measure.pi (fun _ : Fin N => small)) hsub
    rw [Measure.pi_pi] at hm
    simpa [hs, single] using hm

theorem large_exit_lower {N : ℕ} (hN : 0 < N) [IsProbabilityMeasure large] :
    (ENNReal.ofReal (1/16))^N ≤ iid large (good coordinate N (lower N) (upper N) 0)ᶜ := by
  have hc : ∀ i, Measurable (coordinate i) := measurable_pi_apply
  have hi : iIndepFun coordinate (iid large) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hl (i : ℕ) : (iid large).map (coordinate i) = large := Measure.infinitePi_map_eval _ i
  let B : Set (Fin N → ℝ) := univ.pi (fun _ => {2})
  have hB : MeasurableSet B := MeasurableSet.pi countable_univ (fun _ _ => measurableSet_singleton _)
  have hs : large {2} = ENNReal.ofReal (1/16) := by
    norm_num [large, threeAtom, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
      Set.indicator]
  have hm : iid large (slice coordinate N 0 ⁻¹' B) = (ENNReal.ofReal (1/16))^N := by
    rw [← Measure.map_apply (measurable_slice hc N 0) hB, map_slice hc hi hl, Measure.pi_pi]
    simp [hs]
  rw [← hm]
  apply measure_mono
  intro w hw
  change slice coordinate N 0 w ∈ B at hw
  have h2 (i : Fin N) : slice coordinate N 0 w i = 2 := hw i (mem_univ i)
  change ¬ (∑ i, slice coordinate N 0 w i) ∈ Ioo (lower N) (upper N)
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN
  simp only [mem_Ioo, upper]
  intro hw'
  linarith [hw'.2]

theorem witnesses :
    ∃ ν₁ ν₂ : ProbabilityMeasure ℝ, (ν₁ : Measure ℝ) = small ∧ (ν₂ : Measure ℝ) = large ∧
      ∀ N : ℕ, 0 < N →
      (∫ x, x ∂(ν₁ : Measure ℝ)) = (∫ x, x ∂(ν₂ : Measure ℝ)) ∧
      variance (fun x : ℝ => x) (ν₁ : Measure ℝ) = variance (fun x : ℝ => x) (ν₂ : Measure ℝ) ∧
      (∀ᵐ w ∂iid (ν₁ : Measure ℝ), tau N w = ∞) ∧ (∀ᵐ w ∂iid (ν₂ : Measure ℝ), tau N w < ∞) ∧
      (∫⁻ w, tau N w ∂iid (ν₁ : Measure ℝ)) = ∞ ∧ (∫⁻ w, tau N w ∂iid (ν₂ : Measure ℝ)) < ∞ ∧
      (ENNReal.ofReal (1/16))^N ≤ iid (ν₂ : Measure ℝ) (good coordinate N (lower N) (upper N) 0)ᶜ := by
  letI := small_prob
  letI := large_prob
  letI : IsProbabilityMeasure (iid small) := by unfold iid; infer_instance
  letI : IsProbabilityMeasure (iid large) := by unfold iid; infer_instance
  refine ⟨⟨small, inferInstance⟩, ⟨large, inferInstance⟩, rfl, rfl, ?_⟩
  intro N hN
  change (∫ x, x ∂small) = (∫ x, x ∂large) ∧ _ ∧
    (∀ᵐ w ∂iid small, tau N w = ∞) ∧ (∀ᵐ w ∂iid large, tau N w < ∞) ∧
    (∫⁻ w, tau N w ∂iid small) = ∞ ∧ (∫⁻ w, tau N w ∂iid large) < ∞ ∧ _
  have hc : ∀ i, Measurable (coordinate i) := measurable_pi_apply
  have hi (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      iIndepFun coordinate (iid ν) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hl (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : ℕ) :
      (iid ν).map (coordinate i) = ν := Measure.infinitePi_map_eval _ i
  have hlow := large_exit_lower hN
  have hq : single large N (lower N) (upper N) < 1 := by
    rw [measure_compl (measurable_good hc N (lower N) (upper N) 0)
      (by exact measure_ne_top _ _), measure_univ, measure_good hc (hi large) (hl large)] at hlow
    have hp : 0 < (ENNReal.ofReal (1/16))^N :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (by positivity)))
    exact lt_of_not_ge (fun he => (not_le_of_gt hp) (by simpa [tsub_eq_zero_of_le he] using hlow))
  have hs : ∀ᵐ w ∂iid small, tau N w = ∞ := survive_full hc (hi small) (hl small) small_single
  have ht : (∫⁻ w, tau N w ∂iid large) < ∞ :=
    (mean_bounds hc (hi large) (hl large) hN (lower N) (upper N)).2.1 hq
  refine ⟨?_, ?_, hs, ae_lt_top (measurable_exit hc N (lower N) (upper N)) ht.ne,
    ?_, ht, large_exit_lower hN⟩
  · exact (three_mean (p:=1/4) (h:=1) (by norm_num) (by norm_num)).trans
      (three_mean (p:=1/16) (h:=2) (by norm_num) (by norm_num)).symm
  · change variance (fun x : ℝ => x) small = variance (fun x : ℝ => x) large
    rw [show small = threeAtom (1/4) 1 by rfl, show large = threeAtom (1/16) 2 by rfl,
      three_variance (by norm_num) (by norm_num), three_variance (by norm_num) (by norm_num)]
    norm_num
  · rw [lintegral_congr_ae hs, lintegral_const]
    have hp : (iid small) univ = 1 := measure_univ
    simp [hp]

theorem win_eq_slice (X : ℕ → Ω → ℝ) (N k : ℕ) (w : Ω) :
    win X N k w = ∑ i : Fin N, slice X N k w i := by
  rw [win, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact (Fin.sum_univ_eq_sum_range (fun i => X (k+i) w) N).symm

theorem win_cut {S : Finset ℕ} {X : ℕ → Ω → ℝ} {N k : ℕ}
    (hc : ∀ i : Fin N, k + (i : ℕ) ∈ S) (w : Ω) :
    win coordinate N k (cut S X w) = win X N k w := by
  simp only [win_eq_slice, slice_cut hc]

theorem indep_win {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (N : ℕ) :
    IndepFun (win X N N) (win X N 0) P := by
  let S := Finset.Ico N (N+N)
  let T := Finset.range N
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun i hiS hiT => ?_
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hiS).1) (Finset.mem_range.mp hiT)
  have hc : ∀ k, Measurable (win coordinate N k) := fun k =>
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have h := (indep_cut hX hi hd).comp (hc N) (hc 0)
  have hS (i : Fin N) : N + (i:ℕ) ∈ S :=
    Finset.mem_Ico.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩
  have hT (i : Fin N) : 0 + (i:ℕ) ∈ T := Finset.mem_range.mpr (by simpa using i.isLt)
  simpa only [Function.comp_def, win_cut hS, win_cut hT] using h

theorem win_variance_pos {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hLp : ∀ i, MemLp (X i) 2 P)
    (hpos : 0 < variance (X 0) P) {N : ℕ} (hN : 0 < N) : 0 < variance (win X N 0) P := by
  have hw : win X N 0 = fun w => ∑ i : Fin N, X i w := by
    funext w
    simp [win_eq_slice, slice]
  rw [hw, variance_fun_sum (fun i : Fin N => hLp i)]
  have he (i : Fin N) :
      ∑ j : Fin N, covariance (X i) (X j) P = variance (X i) P := by
    rw [Finset.sum_eq_single i]
    · exact covariance_self (hX i).aemeasurable
    · intro j _ hj
      have hne : (i : ℕ) ≠ j := fun hh => hj (Fin.ext hh.symm)
      exact (hi.indepFun hne).covariance_eq_zero (hLp i) (hLp j)
    · simp
  simp only [he]
  let i : Fin N := ⟨0,hN⟩
  have hb : variance (X (i : ℕ)) P ≤ ∑ j : Fin N, variance (X j) P :=
    Finset.single_le_sum (f:=fun j : Fin N => variance (X j) P)
      (fun j _ => variance_nonneg (X j) P) (Finset.mem_univ i)
  exact hpos.trans_le hb

theorem not_martingale {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hLp : ∀ i, MemLp (X i) 2 P)
    (hpos : 0 < variance (X 0) P) (N : ℕ) (hN : 1 < N)
    (mean : ℝ) (h : ∀ k, StronglyMeasurable (win X N k)) :
    ¬ Martingale (scaled X N mean) (Filtration.natural (win X N) h) P := by
  intro hm
  let c : ℝ := (N:ℝ)/(N-1)
  let d : ℝ := mean * ∑ j ∈ Finset.range N, c^(j+1)
  have hAff : Measurable (fun x : ℝ => x*c^N-d) :=
    (measurable_id.mul measurable_const).sub measurable_const
  have hI : IndepFun (scaled X N mean N) (win X N 0) P :=
    (indep_win hX hi N).comp hAff measurable_id
  have hm₀ : (Filtration.natural (win X N) h) 0 = MeasurableSpace.comap (win X N 0) inferInstance := by
    change (⨆ j : ℕ, ⨆ (_ : j ≤ 0), MeasurableSpace.comap (win X N j) inferInstance) = _
    simp
  have hwin : 0 < variance (win X N 0) P := win_variance_pos hX hi hLp hpos (by omega)
  have hmeas : Measurable (scaled X N mean N) := hAff.comp (h N).measurable
  let m₁ := MeasurableSpace.comap (scaled X N mean N) inferInstance
  have hm₁ : m₁ ≤ mΩ := hmeas.comap_le
  have hm₂ := (Filtration.natural (win X N) h).le 0
  have hInd : Indep m₁ ((Filtration.natural (win X N) h) 0) P := by
    rw [hm₀]
    exact hI
  have hsm : @StronglyMeasurable Ω ℝ _ m₁ (scaled X N mean N) :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have he := (hm.condExp_ae_eq (Nat.zero_le N)).symm.trans (condExp_indep_eq hm₁ hm₂ hsm hInd)
  have hzero : scaled X N mean 0 = win X N 0 := by
    funext w
    simp [scaled]
  rw [hzero] at he
  have hv := variance_congr he
  rw [variance_eq_integral measurable_const.aemeasurable] at hv
  simp at hv
  exact (ne_of_gt hwin) hv

end MovingWindowProof

open MovingWindowProof in
theorem OMA.solution : type_of% @OMA.S_mo_475860.main := by
  refine ⟨?_, witnesses, ?_⟩
  · intro Ω _ P _ ν _ X hX hi hl n a b
    dsimp only
    exact ⟨transfer hX hi hl n a b, block_bound hX hi hl (Nat.succ_pos n) a b,
      tail_identity hX (n+1) a b, mean_bounds hX hi hl (Nat.succ_pos n) a b⟩
  · intro Ω _ P _ X hX hi hLp hpos N hN m h
    exact not_martingale hX hi hLp hpos N hN m h
