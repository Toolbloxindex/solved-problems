import OMAStatements.S_mo_239660

open FirstOrder FirstOrder.Language

namespace OMA.Mo239660

def tripleFormula : Language.graph.Formula (Empty ⊕ Fin 3) :=
  let v : Fin 3 → Language.graph.Term ((Empty ⊕ Fin 3) ⊕ Fin 0) :=
    fun i => .var (Sum.inl (Sum.inr i))
  let w : Fin 3 → Language.graph.Term ((Empty ⊕ Fin 3) ⊕ Fin 1) :=
    fun i => .var (Sum.inl (Sum.inr i))
  let z : Language.graph.Term ((Empty ⊕ Fin 3) ⊕ Fin 1) := .var (Sum.inr 0)
  let adj := fun i : Fin 3 => Relations.boundedFormula (Language.graphRel.adj : Language.graph.Relations 2) ![z, w i]
  let outside := (z.bdEqual (w 0)).not ⊓ (z.bdEqual (w 1)).not ⊓ (z.bdEqual (w 2)).not
  let condition := (adj 0 ⊓ adj 1).not ⊓ (adj 0 ⊓ adj 2).not ⊓ (adj 1 ⊓ adj 2).not
  ((v 0).bdEqual (v 1)).not ⊓ ((v 0).bdEqual (v 2)).not ⊓ ((v 1).bdEqual (v 2)).not ⊓
    (outside.imp condition).all

noncomputable def tripleSentence : Language.graph.Sentence := tripleFormula.iExs (Fin 3)

def goodTriple {V : Type} (s : Finset V) : Set (SimpleGraph V) :=
  {G | ∀ w, w ∉ s → ∀ a ∈ s, ∀ b ∈ s, G.Adj w a → G.Adj w b → a = b}

theorem tripleFormula_realize {V : Type} (G : SimpleGraph V) (x : Fin 3 → V) :
    letI := G.structure
    tripleFormula.Realize (Sum.elim (fun e : Empty => e.elim) x) ↔
      x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2 ∧
        ∀ z, z ≠ x 0 → z ≠ x 1 → z ≠ x 2 →
          (¬ (G.Adj z (x 0) ∧ G.Adj z (x 1))) ∧
          (¬ (G.Adj z (x 0) ∧ G.Adj z (x 2))) ∧
          (¬ (G.Adj z (x 1) ∧ G.Adj z (x 2))) := by
  letI := G.structure
  have hsnoc (z : V) : (@Fin.snoc 0 (fun _ => V) default z 0) = z :=
    @Fin.snoc_last 0 (fun _ => V) z default
  have hadj (i : Fin 3) (z : V) :
      (@Relations.boundedFormula Language.graph (Empty ⊕ Fin 3) 2 1 Language.graphRel.adj
        ![Term.var (Sum.inr 0), Term.var (Sum.inl (Sum.inr i))]).Realize
        (Sum.elim (fun e : Empty => e.elim) x) (@Fin.snoc 0 (fun _ => V) default z) ↔
      G.Adj z (x i) := by
    first | rfl | simp [BoundedFormula.realize_rel, SimpleGraph.structure, hsnoc]
  simp [tripleFormula, Formula.Realize, BoundedFormula.realize_all, hadj,
    and_assoc, and_imp, hsnoc]

def triples {V : Type} [Fintype V] : Finset (Finset V) := Finset.univ.powersetCard 3

theorem tripleSentence_realize {V : Type} [Fintype V] (G : SimpleGraph V) :
    @Sentence.Realize _ _ G.structure tripleSentence ↔ G ∈ ⋃ s ∈ triples, goodTriple s := by
  classical
  letI := G.structure
  change tripleSentence.Realize V ↔ _
  rw [tripleSentence, Sentence.Realize, Formula.realize_iExs]
  simp only [Set.mem_iUnion, triples, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, goodTriple, Set.mem_setOf_eq]
  have h (x : Fin 3 → V) :
      Sum.elim (default : Empty → V) x = Sum.elim (fun e : Empty => e.elim) x := by
    funext a
    cases a with
    | inl e => exact e.elim
    | inr i => rfl
  simp only [h, tripleFormula_realize]
  constructor
  · rintro ⟨x, h01, h02, h12, good⟩
    refine ⟨{x 0, x 1, x 2}, Finset.card_eq_three.mpr ⟨_, _, _, h01, h02, h12, rfl⟩, ?_⟩
    intro w hw a ha b hb ha' hb'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw ha hb
    obtain ⟨g01, g02, g12⟩ := good w hw.1 hw.2.1 hw.2.2
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | rfl | exfalso; tauto
  · rintro ⟨s, hs, good⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
    refine ⟨![a, b, c], hab, hac, hbc, ?_⟩
    intro w ha hb hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at ha hb hc
    change w ≠ c at hc
    have hw : w ∉ ({a,b,c} : Finset V) := by simp [ha, hb, hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact ⟨fun h => hab (good w hw a (by simp) b (by simp) h.1 h.2),
      fun h => hac (good w hw a (by simp) c (by simp) h.1 h.2),
      fun h => hbc (good w hw b (by simp) c (by simp) h.1 h.2)⟩

end OMA.Mo239660


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.Mo239660

noncomputable def propLaw (p : ↑unitInterval) (b : Prop) : Measure Prop :=
  unitInterval.toNNReal p • Measure.dirac b +
    unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False

theorem propLaw_apply (p : ↑unitInterval) (b : Prop) (s : Set Prop) :
    propLaw p b s =
      (unitInterval.toNNReal p : ℝ≥0∞) * Measure.dirac b s +
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) * Measure.dirac False s := by
  rw [propLaw, Measure.add_apply]
  change ((↑(unitInterval.toNNReal p) : ℝ≥0∞) • Measure.dirac b) s +
      ((↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞) • Measure.dirac False) s = _
  simp only [Measure.smul_apply, smul_eq_mul]

theorem propLaw_total (p : ↑unitInterval) (b : Prop) :
    IsProbabilityMeasure (propLaw p b) := by
  constructor
  have hb : (Measure.dirac b) Set.univ = 1 := by simp
  have hf : (Measure.dirac False) Set.univ = 1 := by simp
  rw [propLaw_apply, hb, hf, mul_one, mul_one, ← ENNReal.coe_add]
  have h : unitInterval.toNNReal p + unitInterval.toNNReal (unitInterval.symm p) = 1 := by
    apply NNReal.eq
    change (p : ℝ) + (1 - (p : ℝ)) = 1
    ring
  rw [h, ENNReal.coe_one]

theorem graph_event_measurable {V : Type} [Fintype V] (S : Set (SimpleGraph V)) :
    MeasurableSet S := by
  classical
  haveI : MeasurableSingletonClass (SimpleGraph V) := ⟨fun G => by
    have h : (SimpleGraph.edgeSet ⁻¹' {G.edgeSet}) = ({G} : Set (SimpleGraph V)) := by
      ext H
      exact ⟨fun h => (SimpleGraph.measurableEmbedding_edgeSet (V := V)).injective h,
        fun h => by rw [Set.mem_singleton_iff.mp h]; rfl⟩
    rw [← h]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)⟩
  exact S.to_countable.measurableSet

theorem incidence_chart {V I J : Type} [Fintype V] [Fintype I] [Fintype J]
    (p : ↑unitInterval) (e : I × J → Sym2 V) (he : Function.Injective e)
    (hd : ∀ i, ¬ (e i).IsDiag) (H : Set (J → Prop)) :
    (SimpleGraph.binomialRandom V p).real
      {G | ∀ i, (fun j => e (i,j) ∈ G.edgeSet) ∈ H} =
      (Measure.pi (fun _ : J => propLaw p True)).real H ^ Fintype.card I := by
  classical
  let L : Sym2 V → Measure Prop := fun a => propLaw p (¬a.IsDiag)
  letI (a : Sym2 V) : IsProbabilityMeasure (L a) := propLaw_total p _
  letI : IsProbabilityMeasure (propLaw p True) := propLaw_total p _
  let f : SimpleGraph V → I → J → Prop := fun G i j => e (i,j) ∈ G.edgeSet
  have hf : Measurable f := fun S _ => graph_event_measurable _
  have law : Measure.map f (SimpleGraph.binomialRandom V p) =
      Measure.pi (fun _ : I => Measure.pi (fun _ : J => propLaw p True)) := by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply hf (measurableSet_singleton _), Measure.pi_singleton]
    simp_rw [Measure.pi_singleton]
    rw [← Fintype.prod_prod_type (fun i : I × J => propLaw p True {b i.1 i.2})]
    rw [SimpleGraph.binomialRandom_apply]
    change (Measure.infinitePi L) ((fun G a => a ∈ G.edgeSet) '' (f ⁻¹' {b})) = _
    let C : Set (Sym2 V → Prop) := {x | ∀ i : I × J, x (e i) = b i.1 i.2}
    let D : Set (Sym2 V → Prop) := {x | ∀ a, a.IsDiag → ¬ x a}
    have hCD : (fun G a => a ∈ G.edgeSet) '' (f ⁻¹' {b}) = C ∩ D := by
      ext x
      constructor
      · rintro ⟨G, hG, rfl⟩
        have hGb : f G = b := hG
        exact ⟨fun i => congrFun (congrFun hGb i.1) i.2,
          fun a ha hx => SimpleGraph.not_isDiag_of_mem_edgeSet _ hx ha⟩
      · rintro ⟨hx, hD⟩
        let G := SimpleGraph.fromEdgeSet {a | x a}
        have hG : (fun a => a ∈ G.edgeSet) = x := by
          funext a
          apply propext
          change a ∈ (SimpleGraph.fromEdgeSet {a | x a}).edgeSet ↔ x a
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          exact ⟨fun h => h.1, fun h => ⟨h, fun ha => hD a ha h⟩⟩
        refine ⟨G, ?_, hG⟩
        change f G = b
        funext i j
        exact (congrFun hG (e (i,j))).trans (hx (i,j))
    have hnull : (Measure.infinitePi L) Dᶜ = 0 := by
      let S : {a : Sym2 V // a.IsDiag} → Set (Sym2 V → Prop) :=
        fun a => (↑({a.val} : Finset (Sym2 V)) : Set (Sym2 V)).pi (fun _ => {True})
      apply measure_mono_null (t := ⋃ a, S a)
      · intro x hx
        have hh : ∃ a : Sym2 V, a.IsDiag ∧ x a := by
          simpa [D] using hx
        obtain ⟨a, ha, hxa⟩ := hh
        exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, by simpa [S] using hxa⟩
      · apply measure_iUnion_null
        intro a
        rw [Measure.infinitePi_pi L (fun _ _ => MeasurableSet.of_discrete)]
        simp [S, L, propLaw_apply, a.property, Measure.dirac_apply]
    rw [hCD, measure_eq_measure_of_null_diff Set.inter_subset_left
      (measure_mono_null (fun _ hx => fun hD => hx.2 ⟨hx.1, hD⟩) hnull)]
    let c : Sym2 V → Set Prop := fun a => {x | ∀ i : I × J, a = e i → x = b i.1 i.2}
    have hc (i : I × J) : c (e i) = {b i.1 i.2} := by
      ext x
      exact ⟨fun h => h i rfl, fun h k hk => by cases he hk; exact h⟩
    have hcyl : C = (↑(Finset.univ.image e) : Set (Sym2 V)).pi c := by
      ext x
      constructor
      · intro hx a ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        rw [hc]
        exact hx i
      · intro hx i
        have h := hx (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
        rwa [hc] at h
    rw [hcyl, Measure.infinitePi_pi L (fun _ _ => MeasurableSet.of_discrete),
      Finset.prod_image he.injOn]
    exact Finset.prod_congr rfl fun i _ => by simp [hc, L, hd]
  have hpre : f ⁻¹' Set.univ.pi (fun _ => H) =
      {G | ∀ i, (fun j => e (i,j) ∈ G.edgeSet) ∈ H} := by
    ext G
    simp [f]
  have hm : MeasurableSet (Set.univ.pi (fun _ : I => H)) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => MeasurableSet.of_discrete)
  have heq := congrArg (fun μ : Measure (I → J → Prop) => μ (Set.univ.pi fun _ => H)) law
  rw [Measure.map_apply hf hm, hpre, Measure.pi_pi] at heq
  simpa [Measure.real, Finset.prod_const, ENNReal.toReal_pow] using congrArg ENNReal.toReal heq

end OMA.Mo239660


open Filter OMA.S_mo_239660

namespace OMA.Mo239660

theorem edge_square (n : ℕ) :
    (↑(n + 2 : ℕ) : ℝ) * (edgeProbability n : ℝ)^2 = Real.log (↑(n+2 : ℕ)) := by
  let N := (↑(n+2 : ℕ) : ℝ)
  have hN : 1 < N := by dsimp [N]; exact_mod_cast (show 1 < n+2 by omega)
  have hN0 : 0 < N := by linarith
  have hlog := Real.log_pos hN
  have h0 : 0 ≤ N⁻¹ * Real.log N := by positivity
  have h1 : N⁻¹ * Real.log N ≤ 1 := by
    rw [← div_eq_inv_mul]
    exact (div_le_one hN0).mpr (by linarith [Real.log_le_sub_one_of_pos hN0])
  have hs : Real.sqrt (N⁻¹ * Real.log N) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).2 h1⟩
  change N * ((Set.projIcc 0 1 zero_le_one (Real.sqrt (N⁻¹ * Real.log N)) : ↑unitInterval) : ℝ)^2 = _
  rw [Set.projIcc_of_mem _ hs]
  change N * (Real.sqrt (N⁻¹ * Real.log N))^2 = _
  rw [Real.sq_sqrt h0, ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]

theorem edge_small : ∀ᶠ n in atTop,
    (edgeProbability n : ℝ)^2 ≤ 1/1000 ∧
    (↑(n+2 : ℕ) : ℝ) * (edgeProbability n : ℝ)^3 ≤ 1/1000 := by
  filter_upwards [eventually_ge_atTop (100000^8 : ℕ)] with n hn
  let N := (↑(n+2 : ℕ) : ℝ)
  let p := (edgeProbability n : ℝ)
  let r := N ^ (1/8 : ℝ)
  have hNN : (100000 : ℝ)^8 ≤ N := by dsimp [N]; exact_mod_cast hn.trans (Nat.le_add_right n 2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hp : 0 ≤ p := (edgeProbability n).property.1
  have hr0 : 0 ≤ r := Real.rpow_nonneg hN.le _
  have hr8 : r^8 = N := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hr : 100000 ≤ r := by
    by_contra! h
    exact (not_lt_of_ge hNN) (hr8 ▸ pow_lt_pow_left₀ h hr0 (by decide : 8 ≠ 0))
  have hr1 : 1 ≤ r := by linarith
  have hlog : Real.log N ≤ 8 * r := by
    have := Real.log_le_rpow_div hN.le (show 0 < (1/8 : ℝ) by norm_num)
    dsimp [r]
    linarith
  have hbase : N * p^2 = Real.log N := edge_square n
  have hlog0 : 0 ≤ Real.log N := hbase ▸ by positivity
  have hN2 : r^2 ≤ N := hr8 ▸ pow_le_pow_right₀ hr1 (by decide : 2 ≤ 8)
  have hN5 : r^5 ≤ N := hr8 ▸ pow_le_pow_right₀ hr1 (by decide : 5 ≤ 8)
  have hsq : (N*p^3)^2 * N = (Real.log N)^3 := by rw [← hbase]; ring
  constructor
  · have haux : 8*r ≤ (1/1000 : ℝ) * N := calc
      8*r ≤ (1/1000 : ℝ) * r ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ r - 100000 by linarith) hr0]
      _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_left (by rw [hbase]; linarith) hN
  · have haux : (8*r)^3 ≤ ((1/1000 : ℝ)^2) * N := calc
      (8*r)^3 ≤ ((1/1000 : ℝ)^2) * r^5 := by
        have hrr : (100000 : ℝ)^2 ≤ r^2 := by gcongr
        have hcoeff : (512 : ℝ) ≤ ((1/1000 : ℝ)^2) * r^2 := by nlinarith
        calc
          (8*r)^3 = 512 * r^3 := by ring
          _ ≤ (((1/1000 : ℝ)^2) * r^2) * r^3 := by gcongr
          _ = _ := by ring
      _ ≤ _ := by gcongr
    have hlog3 : Real.log N ^ 3 ≤ (8*r)^3 := by gcongr
    have hsqle : (N*p^3)^2 ≤ (1/1000 : ℝ)^2 :=
      le_of_mul_le_mul_right (hsq ▸ hlog3.trans haux) hN
    nlinarith

theorem power_estimate (n : ℕ)
    (hp2 : (edgeProbability n : ℝ)^2 ≤ 1/1000)
    (hp3 : (↑(n+2 : ℕ) : ℝ) * (edgeProbability n : ℝ)^3 ≤ 1/1000) :
    let N := (↑(n+2 : ℕ) : ℝ)
    let p := (edgeProbability n : ℝ)
    (∀ r m : ℕ, r ≤ 6 → m ≤ 6 → r ≤ n+2 → ∀ q : ℝ, 0 ≤ q →
      q ≤ 1 - m*p^2 + 24*p^3 → q^(n+2-r) ≤ 2 / N^m) ∧
    (∀ q : ℝ, 1 - 3*p^2 ≤ q → 1 / (2 * N^3) ≤ q^(n+2-3)) := by
  dsimp only
  let N := (↑(n+2 : ℕ) : ℝ)
  let p := (edgeProbability n : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hp : 0 ≤ p := (edgeProbability n).property.1
  have hp1 : p ≤ 1 := (edgeProbability n).property.2
  have hbase : N * p^2 = Real.log N := edge_square n
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hexp (m : ℕ) : Real.exp (Real.log 2 - m * Real.log N) = 2 / N^m := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2), Real.exp_nat_mul, Real.exp_log hN]
  constructor
  · intro r m hr hm hrN q hq hq'
    change q ^ (n + 2 - r) ≤ 2 / N^m
    have hqexp : q ≤ Real.exp (-(m : ℝ)*p^2 + 24*p^3) :=
      hq'.trans (by have h := Real.add_one_le_exp (-(m : ℝ)*p^2 + 24*p^3); linarith)
    have hm' : (m : ℝ) ≤ 6 := by exact_mod_cast hm
    have hr' : (r : ℝ) ≤ 6 := by exact_mod_cast hr
    have hprod : (r : ℝ) * m ≤ 36 := by
      have hh : (r : ℝ) * m ≤ 6*6 := by gcongr
      norm_num at hh ⊢
      exact hh
    have hprod' := mul_le_mul_of_nonneg_right hprod (sq_nonneg p)
    have hcast : ((n+2-r : ℕ) : ℝ) = N-r := Nat.cast_sub hrN
    change p^2 ≤ 1/1000 at hp2
    change N*p^3 ≤ 1/1000 at hp3
    calc
      q ^ (n+2-r) ≤ (Real.exp (-(m : ℝ)*p^2+24*p^3))^(n+2-r) :=
        pow_le_pow_left₀ hq hqexp _
      _ = Real.exp (((n+2-r : ℕ) : ℝ) * (-(m : ℝ)*p^2+24*p^3)) :=
        (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log 2 - m*Real.log N) := Real.exp_le_exp.mpr (by
        rw [hcast, ← hbase]
        nlinarith [mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (pow_nonneg hp 3)])
      _ = 2 / N^m := hexp m
  · intro q hq
    change 1 / (2 * N^3) ≤ q^(n+2-3)
    let x := 3 * p^2
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hx2 : x ≤ 1/2 := by dsimp [x]; linarith
    have hx1 : 0 < 1-x := by linarith
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx1)
    rw [Real.log_inv] at hl
    have hinv : (1-x)⁻¹ - 1 ≤ x + 2*x^2 := by
      rw [← one_div, div_sub_one (ne_of_gt hx1), div_le_iff₀ hx1]
      nlinarith [mul_nonneg (show 0 ≤ 1-2*x by linarith) (sq_nonneg x)]
    have hsmall : N*(x+2*x^2) ≤ 3*Real.log N + Real.log 2 := by
      have hh : N*p^4 ≤ N*p^3 := by
        calc
          N*p^4 = (N*p^3)*p := by ring
          _ ≤ (N*p^3)*1 := by gcongr
          _ = _ := by ring
      change N*p^3 ≤ 1/1000 at hp3
      calc
        N*(x+2*x^2) = 3*(N*p^2) + 18*(N*p^4) := by dsimp [x]; ring
        _ ≤ _ := by rw [hbase]; linarith
    calc
      1 / (2 * N^3) = Real.exp (-(3*Real.log N + Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_add, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
          Real.exp_log hN, Real.exp_log (by norm_num : (0:ℝ) < 2)]
        ring
      _ ≤ Real.exp (N * Real.log (1-x)) := Real.exp_le_exp.mpr (by
        have hb := mul_le_mul_of_nonneg_left (hl.trans hinv) hN.le
        linarith)
      _ = (1-x)^(n+2) := by rw [Real.exp_nat_mul, Real.exp_log hx1]
      _ ≤ (1-x)^(n+2-3) := by
        have hle (k : ℕ) : (1-x)^k ≤ 1 := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ]
            exact (mul_le_mul_of_nonneg_right ih hx1.le).trans (by linarith)
        rw [show (1-x)^(n+2) = (1-x)^(n+2-3)*(1-x)^(n+2-(n+2-3)) by
          rw [← pow_add]; congr 1; omega]
        exact mul_le_of_le_one_right (pow_nonneg hx1.le _) (hle _)
      _ ≤ q^(n+2-3) := pow_le_pow_left₀ hx1.le hq _

end OMA.Mo239660


open MeasureTheory ProbabilityTheory

namespace OMA.Mo239660

noncomputable def bitsLaw (R : Type) [Fintype R] (p : ↑unitInterval) : Measure (R → Prop) :=
  Measure.pi (fun _ : R => propLaw p True)

theorem propLaw_bit (p : ↑unitInterval) (b : Prop) [Decidable b] :
    (propLaw p True).real {b} = if b then (p : ℝ) else 1 - (p : ℝ) := by
  classical
  by_cases hb : b
  · have he : b = True := propext (iff_true_intro hb)
    subst b
    simp [Measure.real, propLaw_apply, Measure.dirac_apply, unitInterval.toNNReal] <;> rfl
  · have he : b = False := propext (iff_false_intro hb)
    subst b
    simp [Measure.real, propLaw_apply, Measure.dirac_apply, unitInterval.toNNReal, unitInterval.symm] <;> rfl

def badAt {R : Type} (f : Finset R) : Set (R → Prop) := {b | ∀ a ∈ f, b a}

theorem bit_badAt {R : Type} [Fintype R] (p : ↑unitInterval) (f : Finset R) :
    (bitsLaw R p).real (badAt f) = (p : ℝ)^f.card := by
  classical
  letI : IsProbabilityMeasure (propLaw p True) := propLaw_total p _
  let t : R → Set Prop := fun a => if a ∈ f then {True} else Set.univ
  have ht : badAt f = Set.univ.pi t := by
    ext b
    simp only [badAt, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, t]
    constructor
    · intro h a
      by_cases ha : a ∈ f
      · simpa [ha] using h a ha
      · simp [ha]
    · intro h a ha
      simpa [ha] using h a
  rw [ht, bitsLaw, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ i, (propLaw p True).real (t i)) = _
  have hh (i : R) : (propLaw p True).real (t i) = if i ∈ f then (p : ℝ) else 1 := by
    by_cases hi : i ∈ f
    · simp [t, hi, propLaw_bit]
    · simp [t, hi, Measure.real, measure_univ]
  simp_rw [hh]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter]
  simp

theorem bit_atom {R : Type} [Fintype R] (p : ↑unitInterval) (f : Finset R) :
    (bitsLaw R p).real {fun a => a ∈ f} =
      (p : ℝ)^f.card * (1-(p : ℝ))^(Fintype.card R-f.card) := by
  classical
  letI : IsProbabilityMeasure (propLaw p True) := propLaw_total p _
  rw [bitsLaw, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ i, (propLaw p True).real {i ∈ f}) = _
  simp_rw [propLaw_bit]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter]
  have hc : (Finset.univ.filter fun a : R => a ∉ f).card = Fintype.card R-f.card := by
    rw [show (Finset.univ.filter fun a : R => a ∉ f) = Finset.univ \ f by ext a; simp,
      Finset.card_sdiff]
    simp
  simp [hc]

theorem one_sub_pow_ge (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - k*x ≤ (1-x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      1 - ((k : ℝ)+1)*x ≤ (1-k*x)*(1-x) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg x)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)

theorem bit_bounds {R : Type} [Fintype R] (p : ↑unitInterval)
    (F : Finset (Finset R)) (hF : ∀ f ∈ F, f.card = 2)
    (hr : Fintype.card R ≤ 6) (hm : F.card ≤ 6) :
    let q := (bitsLaw R p).real (⋃ f ∈ F, badAt f)ᶜ
    0 ≤ q ∧ 1 - F.card * (p : ℝ)^2 ≤ q ∧
      q ≤ 1 - F.card * (p : ℝ)^2 + 24 * (p : ℝ)^3 := by
  classical
  dsimp only
  letI : IsProbabilityMeasure (propLaw p True) := propLaw_total p _
  let μ := bitsLaw R p
  letI : IsProbabilityMeasure μ := by dsimp [μ, bitsLaw]; infer_instance
  let B := ⋃ f ∈ F, badAt f
  change 0 ≤ μ.real Bᶜ ∧ _ ≤ μ.real Bᶜ ∧ μ.real Bᶜ ≤ _
  have hcomp : μ.real Bᶜ = 1 - μ.real B := by
    rw [measureReal_compl MeasurableSet.of_discrete]
    simp [Measure.real, measure_univ]
  refine ⟨measureReal_nonneg, ?_, ?_⟩
  · rw [hcomp]
    apply sub_le_sub_left
    calc
      μ.real B ≤ ∑ f ∈ F, μ.real (badAt f) := measureReal_biUnion_finset_le _ _
      _ = F.card * (p : ℝ)^2 := by
        calc
          _ = ∑ _f ∈ F, (p : ℝ)^2 := Finset.sum_congr rfl fun f hf => by
            rw [show μ = bitsLaw R p by rfl, bit_badAt, hF f hf]
          _ = _ := by simp
  · rw [hcomp]
    let atom := fun f : Finset R => ({fun a => a ∈ f} : Set (R → Prop))
    have hsub : (⋃ f ∈ F, atom f) ⊆ B := by
      intro b hb
      change b ∈ ⋃ f ∈ F, badAt f
      simp only [Set.mem_iUnion] at hb ⊢
      obtain ⟨f, hf, he⟩ := hb
      obtain rfl : b = fun a => a ∈ f := he
      exact ⟨f, hf, fun a ha => ha⟩
    have hdis : (↑F : Set (Finset R)).PairwiseDisjoint atom := by
      intro f hf g hg hfg
      apply Set.disjoint_left.mpr
      intro b hb hc
      apply hfg
      have h : (fun a => a ∈ f) = (fun a => a ∈ g) := (Set.mem_singleton_iff.mp hb).symm.trans
        (Set.mem_singleton_iff.mp hc)
      ext a
      exact Iff.of_eq (congrFun h a)
    let x := (p : ℝ)
    have hcount : μ.real (⋃ f ∈ F, atom f) =
        F.card * (x^2 * (1-x)^(Fintype.card R-2)) := by
      rw [measureReal_biUnion_finset hdis (fun _ _ => MeasurableSet.of_discrete)]
      calc
        _ = ∑ _f ∈ F, x^2 * (1-x)^(Fintype.card R-2) :=
          Finset.sum_congr rfl fun f hf => by
            change (bitsLaw R p).real {fun a => a ∈ f} = _
            rw [bit_atom, hF f hf]
        _ = _ := by simp
    have hle : F.card * (x^2 * (1-x)^(Fintype.card R-2)) ≤ μ.real B := by
      rw [← hcount]
      exact measureReal_mono hsub (measure_ne_top _ _)
    have hx : 0 ≤ x := p.property.1
    have hx1 : x ≤ 1 := p.property.2
    have hc : (F.card : ℝ) ≤ 6 := by exact_mod_cast hm
    have hr' : ((Fintype.card R - 2 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show Fintype.card R - 2 ≤ 4 by omega)
    have hb := one_sub_pow_ge x hx hx1 (Fintype.card R - 2)
    have hb' : 1 - 4*x ≤ (1-x)^(Fintype.card R-2) := by
      have := mul_le_mul_of_nonneg_right hr' hx
      linarith
    have hprod := mul_le_mul_of_nonneg_left hb' (show 0 ≤ (F.card : ℝ)*x^2 by positivity)
    have hcoeff := mul_le_mul_of_nonneg_right hc (show 0 ≤ x^3 by positivity)
    change 1 - μ.real B ≤ 1 - F.card*x^2 + 24*x^3
    nlinarith [hle]

end OMA.Mo239660


open MeasureTheory ProbabilityTheory OMA.S_mo_239660

namespace OMA.Mo239660

theorem outside_law {V : Type} [Fintype V] (p : ↑unitInterval) (r : Finset V)
    (H : Set (r → Prop)) :
    (SimpleGraph.binomialRandom V p).real
      {G | ∀ w : {v // v ∉ r}, (fun a : r => G.Adj w.val a.val) ∈ H} =
      (bitsLaw r p).real H ^ (Fintype.card V - r.card) := by
  classical
  let e : {v // v ∉ r} × r → Sym2 V := fun x => s(x.1.val, x.2.val)
  have he : Function.Injective e := by
    intro x y heq
    rcases Sym2.eq_iff.mp heq with h | h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · exact False.elim (x.1.property (h.1.symm ▸ y.2.property))
  have hd (x) : ¬ (e x).IsDiag := by
    rw [Sym2.mk_isDiag_iff]
    intro h
    exact x.1.property (h.symm ▸ x.2.property)
  simpa only [e, SimpleGraph.mem_edgeSet, bitsLaw, Fintype.card_subtype_compl,
    Fintype.card_coe] using incidence_chart p e he hd H

def avoids {R : Type} (F : Finset (Finset R)) : Set (R → Prop) := (⋃ f ∈ F, badAt f)ᶜ

theorem avoids_pairs {R : Type} (s : Finset R) (b : R → Prop) :
    b ∈ avoids (s.powersetCard 2) ↔
      ∀ a ∈ s, ∀ c ∈ s, b a → b c → a = c := by
  classical
  simp only [avoids, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_powersetCard,
    badAt, Set.mem_setOf_eq]
  constructor
  · intro h a ha c hc hba hbc
    by_contra hn
    apply h
    have hh : ({a,c} : Finset R) ⊆ s := by simpa [Finset.insert_subset_iff, ha, hc]
    refine ⟨{a,c}, ⟨hh, Finset.card_eq_two.mpr ⟨a,c,hn,rfl⟩⟩, ?_⟩
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  · rintro h ⟨f, ⟨hf, hcard⟩, hb⟩
    obtain ⟨a,c,hac,rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ ({a,c} : Finset R) := by simp
    have hc : c ∈ ({a,c} : Finset R) := by simp
    exact hac (h a (hf ha) c (hf hc) (hb a ha) (hb c hc))

theorem avoids_union {R : Type} [DecidableEq R] (F K : Finset (Finset R)) (b : R → Prop) :
    b ∈ avoids (F ∪ K) ↔ b ∈ avoids F ∧ b ∈ avoids K := by
  simp only [avoids, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun ⟨f, hf, hb⟩ => h ⟨f, Or.inl hf, hb⟩,
      fun ⟨f, hf, hb⟩ => h ⟨f, Or.inr hf, hb⟩⟩
  · rintro ⟨hF, hK⟩ ⟨f, hf | hf, hb⟩
    · exact hF ⟨f, hf, hb⟩
    · exact hK ⟨f, hf, hb⟩

theorem fixedTriple_bounds (n : ℕ) (s : Finset (Fin (n+2))) (hs : s.card = 3)
    (hp2 : (edgeProbability n : ℝ)^2 ≤ 1/1000)
    (hp3 : (↑(n+2 : ℕ) : ℝ) * (edgeProbability n : ℝ)^3 ≤ 1/1000) :
    let N := (↑(n+2 : ℕ) : ℝ)
    let μ := SimpleGraph.binomialRandom (Fin (n+2)) (edgeProbability n)
    1 / (2 * N^3) ≤ μ.real (goodTriple s) ∧ μ.real (goodTriple s) ≤ 2 / N^3 := by
  classical
  dsimp only
  let F : Finset (Finset s) := Finset.univ.powersetCard 2
  have hf : F.card = 3 := by
    simp [F, Finset.card_powersetCard, Fintype.card_coe, hs]
  have hcard : s.card ≤ n+2 := by
    simpa using s.card_le_univ
  have hset : goodTriple s =
      {G : SimpleGraph (Fin (n+2)) | ∀ w : {v // v ∉ s},
        (fun a : s => G.Adj w.val a.val) ∈ avoids F} := by
    ext G
    simp only [goodTriple, Set.mem_setOf_eq, F, avoids_pairs, Finset.mem_univ, true_implies]
    constructor
    · intro h w a b ha hb
      exact Subtype.ext (h w w.property a a.property b b.property ha hb)
    · intro h w hw a ha b hb ha' hb'
      exact congrArg Subtype.val (h ⟨w, hw⟩ ⟨a, ha⟩ ⟨b, hb⟩ ha' hb')
  rw [hset, outside_law, Fintype.card_fin, hs]
  have hF : ∀ f ∈ F, f.card = 2 := fun _ h => (Finset.mem_powersetCard.mp h).2
  have hr : Fintype.card s ≤ 6 := by simp [Fintype.card_coe, hs]
  obtain ⟨hq0, hq1, hq2⟩ := bit_bounds (edgeProbability n) F hF hr (by omega)
  rw [hf] at hq1 hq2
  norm_num only [Nat.cast_ofNat] at hq1 hq2
  obtain ⟨hu, hl⟩ := power_estimate n hp2 hp3
  exact ⟨hl _ hq1, hu 3 3 (by decide) (by decide) (hs ▸ hcard) _ hq0 hq2⟩

theorem jointTriple_bound (n : ℕ) (s t : Finset (Fin (n+2))) (hs : s.card = 3)
    (ht : t.card = 3)
    (hp2 : (edgeProbability n : ℝ)^2 ≤ 1/1000)
    (hp3 : (↑(n+2 : ℕ) : ℝ) * (edgeProbability n : ℝ)^3 ≤ 1/1000) :
    (SimpleGraph.binomialRandom (Fin (n+2)) (edgeProbability n)).real
      (goodTriple s ∩ goodTriple t) ≤ 2 / (↑(n+2 : ℕ) : ℝ)^((s ∪ t).card) := by
  classical
  let V := Fin (n+2)
  let r := s ∪ t
  let A : Finset r := s.subtype (· ∈ r)
  let B : Finset r := t.subtype (· ∈ r)
  let F := A.powersetCard 2 ∪ B.powersetCard 2
  have hs' : s ⊆ r := Finset.subset_union_left
  have ht' : t ⊆ r := Finset.subset_union_right
  have hsub {u : Finset V} (hu : u ⊆ r) :
      u.filter (· ∈ r) = u := Finset.filter_eq_self.mpr fun _ h => hu h
  have hA : A.card = 3 := by
    change (s.subtype (· ∈ r)).card = 3
    rw [Finset.card_subtype, hsub hs', hs]
  have hB : B.card = 3 := by
    change (t.subtype (· ∈ r)).card = 3
    rw [Finset.card_subtype, hsub ht', ht]
  have hab : A ∪ B = Finset.univ := by
    ext a
    simp only [A, B, Finset.mem_union, Finset.mem_subtype, Finset.mem_univ, iff_true]
    exact Finset.mem_union.mp a.property
  have hi : (A.powersetCard 2) ∩ (B.powersetCard 2) = (A ∩ B).powersetCard 2 := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A.powersetCard 2) (B.powersetCard 2)
  rw [hab, Finset.card_univ, Fintype.card_coe, hA, hB] at h1
  change F.card + _ = _ at h2
  rw [hi, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    hA, hB] at h2
  norm_num at h2
  have hr : r.card ≤ 6 := by omega
  have hm : F.card ≤ 6 := by omega
  have hrm : r.card ≤ F.card := by
    have hd : (A ∩ B).card ≤ 3 := hA ▸ Finset.card_le_card Finset.inter_subset_left
    interval_cases h : (A ∩ B).card <;> norm_num at h1 h2 <;> omega
  have hrN : r.card ≤ n+2 := by simpa using r.card_le_univ
  have hF : ∀ f ∈ F, f.card = 2 := by
    intro f hf
    rcases Finset.mem_union.mp hf with h | h <;> exact (Finset.mem_powersetCard.mp h).2
  have hset : goodTriple s ∩ goodTriple t ⊆
      {G : SimpleGraph V | ∀ w : {v // v ∉ r}, (fun a : r => G.Adj w.val a.val) ∈ avoids F} := by
    intro G h w
    change (fun a : r => G.Adj w.val a.val) ∈ avoids (A.powersetCard 2 ∪ B.powersetCard 2)
    rw [avoids_union, avoids_pairs, avoids_pairs]
    constructor
    · intro a ha b hb ha' hb'
      exact Subtype.ext (h.1 w.val (fun hw => w.property (hs' hw)) a.val
        (Finset.mem_subtype.mp ha) b.val (Finset.mem_subtype.mp hb) ha' hb')
    · intro a ha b hb ha' hb'
      exact Subtype.ext (h.2 w.val (fun hw => w.property (ht' hw)) a.val
        (Finset.mem_subtype.mp ha) b.val (Finset.mem_subtype.mp hb) ha' hb')
  have hr' : Fintype.card r ≤ 6 := by simpa using hr
  obtain ⟨hq0, _, hq2⟩ := bit_bounds (edgeProbability n) F hF hr' hm
  obtain ⟨hu, _⟩ := power_estimate n hp2 hp3
  calc
    _ ≤ _ := measureReal_mono hset
    _ = (bitsLaw r (edgeProbability n)).real (avoids F)^(n+2-r.card) := by
      rw [outside_law, Fintype.card_fin]
    _ ≤ 2 / (↑(n+2 : ℕ) : ℝ)^F.card := hu _ _ hr hm hrN _ hq0 hq2
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      apply pow_le_pow_right₀ _ hrm
      exact_mod_cast (show 1 ≤ n+2 by omega)

end OMA.Mo239660


open MeasureTheory ProbabilityTheory OMA.S_mo_239660

namespace OMA.Mo239660

theorem triple_count_bounds (n : ℕ) (hn : 4 ≤ n+2) :
    let N := (↑(n+2 : ℕ) : ℝ)
    let T := triples (V := Fin (n+2))
    N^3 / 24 ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ N^3 / 6 := by
  dsimp only
  let k := n+2
  let N := (k : ℝ)
  have hc : (triples (V := Fin k)).card = k.choose 3 := by
    classical
    simp [triples, Finset.card_powersetCard]
  rw [hc]
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  norm_num [Nat.descFactorial_succ] at h
  have he : N * (N-1) * (N-2) = 6 * (k.choose 3 : ℝ) := by
    have hh : ((k-2 : ℕ) : ℝ) * ((k-1 : ℕ) : ℝ) * (k : ℝ) = 6*(k.choose 3 : ℝ) := by
      exact_mod_cast (show (k-2)*(k-1)*k = 6*k.choose 3 by rw [← h]; ring)
    rw [Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_sub (show 1 ≤ k by omega)] at hh
    push_cast at hh
    dsimp [N]
    linarith only [hh]
  have hN : 4 ≤ N := by
    change (4 : ℝ) ≤ ((n+2 : ℕ) : ℝ)
    exact_mod_cast hn
  change N^3 / 24 ≤ (k.choose 3 : ℝ) ∧ (k.choose 3 : ℝ) ≤ N^3 / 6
  have h₀ : 0 ≤ N := by linarith
  have h₁ : 0 ≤ N-1 := by linarith
  have h₂ : 0 ≤ N-2 := by linarith
  have hlo : N*(N/2)*(N/2) ≤ N*(N-1)*(N-2) := by
    gcongr <;> linarith
  have hhi : N*(N-1)*(N-2) ≤ N*N*N := by
    gcongr <;> linarith
  constructor <;> nlinarith only [he, hlo, hhi]

theorem triple_pair_sum (n : ℕ)
    (hp2 : (edgeProbability n : ℝ)^2 ≤ 1/1000)
    (hp3 : (↑(n+2 : ℕ) : ℝ) * (edgeProbability n : ℝ)^3 ≤ 1/1000) :
    let T := triples (V := Fin (n+2))
    let μ := SimpleGraph.binomialRandom (Fin (n+2)) (edgeProbability n)
    ∑ i ∈ T ×ˢ T, μ.real (goodTriple i.1 ∩ goodTriple i.2) ≤ 57344 := by
  classical
  dsimp only
  let V := Fin (n+2)
  let N := (↑(n+2 : ℕ) : ℝ)
  let T := triples (V := V)
  let U := (Finset.univ : Finset V).powerset.filter (fun r => r.card ≤ 6)
  let g : Finset V × Finset V → Finset V := fun x => x.1 ∪ x.2
  let μ := SimpleGraph.binomialRandom V (edgeProbability n)
  have hN : 0 < N := by dsimp [N]; positivity
  have hT (s : Finset V) (hs : s ∈ T) : s.card = 3 :=
    (Finset.mem_powersetCard.mp hs).2
  have hmem (i : Finset V × Finset V) (hi : i ∈ T ×ˢ T) : g i ∈ U := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hi
    have := Finset.card_union_add_card_inter i.1 i.2
    have := hT _ ha
    have := hT _ hb
    simp only [U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, g]
    omega
  have hU (r : Finset V) (hr : r ∈ U) :
      ((T ×ˢ T).filter (fun i => g i = r)).card ≤ 4096 := by
    have hsub : ((T ×ˢ T).filter (fun i => g i = r)) ⊆ r.powerset ×ˢ r.powerset := by
      intro i hi
      obtain ⟨_, he⟩ := Finset.mem_filter.mp hi
      change i.1 ∪ i.2 = r at he
      rw [← he, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
    refine (Finset.card_le_card hsub).trans ?_
    have hr' : r.card ≤ 6 := (Finset.mem_filter.mp hr).2
    have hh : 2^r.card ≤ (64 : ℕ) := by
      calc
        2^r.card ≤ 2^6 := Nat.pow_le_pow_right (by decide) hr'
        _ = _ := by decide
    rw [Finset.card_product, Finset.card_powerset]
    exact Nat.mul_le_mul hh hh
  have hK (k : ℕ) :
      ((U.filter (fun r => r.card = k)).card : ℝ) ≤ N^k := by
    have hsub : (U.filter (fun r => r.card = k)) ⊆ (Finset.univ : Finset V).powersetCard k := by
      intro r hr
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hr).2⟩
    have hh := (Finset.card_le_card hsub)
    have hV : Fintype.card V = n+2 := Fintype.card_fin _
    simp only [Finset.card_powersetCard, Finset.card_univ, hV] at hh
    change _ ≤ (((n+2 : ℕ) : ℝ))^k
    exact_mod_cast hh.trans (Nat.choose_le_pow (n+2) k)
  change ∑ i ∈ T ×ˢ T, μ.real (goodTriple i.1 ∩ goodTriple i.2) ≤ _
  calc
    _ ≤ ∑ i ∈ T ×ˢ T, 2 / N^(g i).card := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hi
      exact jointTriple_bound n i.1 i.2 (hT _ ha) (hT _ hb) hp2 hp3
    _ = ∑ r ∈ U, ∑ i ∈ T ×ˢ T with g i = r, 2 / N^(g i).card :=
      (Finset.sum_fiberwise_of_maps_to hmem _).symm
    _ ≤ ∑ r ∈ U, 8192 / N^r.card := by
      apply Finset.sum_le_sum
      intro r hr
      calc
        _ = ∑ _i ∈ (T ×ˢ T).filter (fun i => g i = r), 2 / N^r.card :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hc : (((T ×ˢ T).filter (fun i => g i = r)).card : ℝ) ≤ 4096 := by
            exact_mod_cast hU r hr
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = ∑ k ∈ Finset.range 7, ∑ r ∈ U with r.card = k, 8192 / N^r.card := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro r hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2)
    _ ≤ ∑ _k ∈ Finset.range 7, (8192 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ = ∑ _r ∈ U.filter (fun r => r.card = k), 8192 / N^k :=
          Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          calc
            _ ≤ N^k * (8192 / N^k) :=
              mul_le_mul_of_nonneg_right (hK k) (by positivity)
            _ = _ := by field_simp
    _ = _ := by norm_num

noncomputable def eventIndicator {X : Type} (A : Set X) (x : X) : ℝ :=
  A.indicator (fun _ => 1) x

theorem eventIndicator_mul {X : Type} (A B : Set X) (x : X) :
    eventIndicator A x * eventIndicator B x = eventIndicator (A ∩ B) x := by
  classical
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [eventIndicator, Set.indicator, ha, hb]

theorem event_lower_bound {X I : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (T : Finset I) (A : I → Set X) (hA : ∀ S : Set X, MeasurableSet S)
    (h1 : 1/48 ≤ ∑ i ∈ T, μ.real (A i))
    (h2 : ∑ i ∈ T ×ˢ T, μ.real (A i.1 ∩ A i.2) ≤ 57344) :
    1/1000000000 ≤ μ.real (⋃ i ∈ T, A i) := by
  classical
  let U := ⋃ i ∈ T, A i
  let X₁ := fun x => ∑ i ∈ T, eventIndicator (A i) x
  let X₂ := fun x => ∑ i ∈ T ×ˢ T, eventIndicator (A i.1 ∩ A i.2) x
  have h_sq (x) : (X₁ x)^2 = X₂ x := by
    dsimp [X₁, X₂]
    rw [pow_two, Finset.sum_mul, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => eventIndicator_mul _ _ _
  have hind (S : Set X) : Integrable (eventIndicator S) μ :=
    (integrable_const 1).indicator (hA S)
  have h_int (S : Set X) : ∫ x, eventIndicator S x ∂μ = μ.real S := by
    simpa [eventIndicator] using integral_indicator_const (μ := μ) (1 : ℝ) (hA S)
  have hx1 : Integrable X₁ μ := integrable_finsetSum _ (fun i _ => hind (A i))
  have hx2 : Integrable X₂ μ := integrable_finsetSum _ (fun i _ => hind (A i.1 ∩ A i.2))
  have hpt : X₁ ≤ fun x => (10000000 : ℝ) * eventIndicator U x + (1/10000000) * X₂ x := by
    intro x
    change X₁ x ≤ (10000000 : ℝ) * eventIndicator U x + (1/10000000) * X₂ x
    by_cases hx : x ∈ U
    · have hU : eventIndicator U x = 1 := Set.indicator_of_mem hx _
      have h := sq_nonneg (X₁ x - 5000000)
      rw [← h_sq, hU]
      nlinarith
    · have h0 : X₁ x = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hn : x ∉ A i := fun h => hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi,h⟩⟩)
        exact Set.indicator_of_notMem hn _
      have hU : eventIndicator U x = 0 := Set.indicator_of_notMem hx _
      rw [← h_sq, h0, hU]
      norm_num
  have h := integral_mono hx1 (((hind U).const_mul _).add (hx2.const_mul _)) hpt
  change (∫ x, X₁ x ∂μ) ≤
    ∫ x, (10000000 : ℝ) * eventIndicator U x + (1 / 10000000) * X₂ x ∂μ at h
  rw [integral_add ((hind U).const_mul _) (hx2.const_mul _), integral_const_mul, integral_const_mul,
    h_int] at h
  change (∫ x, ∑ i ∈ T, eventIndicator (A i) x ∂μ) ≤
    10000000 * μ.real U + (1/10000000) *
      (∫ x, ∑ i ∈ T ×ˢ T, eventIndicator (A i.1 ∩ A i.2) x ∂μ) at h
  rw [integral_finsetSum _ (fun i _ => hind (A i)),
    integral_finsetSum _ (fun i _ => hind (A i.1 ∩ A i.2))] at h
  simp_rw [h_int] at h
  change (1/1000000000 : ℝ) ≤ μ.real U
  linarith

end OMA.Mo239660

namespace OMA.Mo239660

theorem sentence_bounds : ∀ᶠ n in Filter.atTop,
    1 / 1000000000 ≤ sentenceProbability tripleSentence n ∧
      sentenceProbability tripleSentence n ≤ 1 / 3 := by
  classical
  filter_upwards [edge_small, Filter.eventually_ge_atTop (2 : ℕ)] with n h hn
  let V := Fin (n+2)
  let N := (↑(n+2 : ℕ) : ℝ)
  let μ := SimpleGraph.binomialRandom V (edgeProbability n)
  let T := triples (V := V)
  have hN : 0 < N := by dsimp [N]; positivity
  have he : sentenceProbability tripleSentence n = μ.real (⋃ s ∈ T, goodTriple s) := by
    unfold sentenceProbability
    congr 1
    ext G
    exact tripleSentence_realize G
  have ht (s : Finset V) (hs : s ∈ T) :
      1 / (2 * N^3) ≤ μ.real (goodTriple s) ∧ μ.real (goodTriple s) ≤ 2 / N^3 :=
    fixedTriple_bounds n s (Finset.mem_powersetCard.mp hs).2 h.1 h.2
  obtain ⟨hlo, hhi⟩ := triple_count_bounds n (by omega)
  rw [he]
  constructor
  · refine event_lower_bound μ T goodTriple graph_event_measurable ?_ (triple_pair_sum n h.1 h.2)
    calc
      (1/48 : ℝ) = N^3 / 24 * (1 / (2 * N^3)) := by field_simp; ring
      _ ≤ (T.card : ℝ) * (1 / (2 * N^3)) :=
        mul_le_mul_of_nonneg_right hlo (by positivity)
      _ = ∑ _s ∈ T, 1 / (2 * N^3) := by simp
      _ ≤ _ := Finset.sum_le_sum fun s hs => (ht s hs).1
  · calc
      _ ≤ ∑ s ∈ T, μ.real (goodTriple s) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ T, 2 / N^3 := Finset.sum_le_sum fun s hs => (ht s hs).2
      _ = (T.card : ℝ) * (2 / N^3) := by simp
      _ ≤ (N^3 / 6) * (2 / N^3) := mul_le_mul_of_nonneg_right hhi (by positivity)
      _ = _ := by field_simp; ring

end OMA.Mo239660

theorem OMA.solution : type_of% @OMA.S_mo_239660.main := by
  intro h
  obtain ⟨l, hl, hlim⟩ := h OMA.Mo239660.tripleSentence
  rcases hl with rfl | rfl
  · have := ge_of_tendsto hlim (OMA.Mo239660.sentence_bounds.mono fun _ h => h.1)
    norm_num at this
  · have := le_of_tendsto hlim (OMA.Mo239660.sentence_bounds.mono fun _ h => h.2)
    norm_num at this
