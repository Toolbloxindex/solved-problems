import OMAStatements.S_mo_272806

open MeasureTheory ProbabilityTheory unitInterval

private lemma recover_sample {V : Type*} (H : SimpleGraph V) (s : Set (Sym2 V))
    (hs : s ⊆ Sym2.diagSetᶜ \ H.edgeSet) :
    (H ⊔ SimpleGraph.fromEdgeSet s).edgeSet \ H.edgeSet = s := by
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  have he := @hs e
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff] at he ⊢
  tauto

theorem OMA.solution : type_of% @OMA.S_mo_272806.main := by
  intro V _ H p
  let u : Set (Sym2 V) := Sym2.diagSetᶜ \ H.edgeSet
  let μ := setBernoulli u p
  let addEdges : Set (Sym2 V) → SimpleGraph V := fun s => H ⊔ SimpleGraph.fromEdgeSet s
  have hadd : Measurable addEdges := measurable_of_finite _
  have hdiff : Measurable (fun G : SimpleGraph V => G.edgeSet \ H.edgeSet) :=
    (measurable_of_finite (fun s : Set (Sym2 V) => s \ H.edgeSet)).comp
      SimpleGraph.measurable_edgeSet
  have hcontains : MeasurableSet {G : SimpleGraph V | H ≤ G} := by
    have hm : MeasurableSet {s : Set (Sym2 V) | H.edgeSet ⊆ s} :=
      (Set.toFinite _).measurableSet
    simpa only [Set.preimage_ofPred_eq, SimpleGraph.edgeSet_subset_edgeSet] using
      SimpleGraph.measurable_edgeSet hm
  refine ⟨μ.map addEdges,
    Measure.isProbabilityMeasure_map (μ := setBernoulli u p) hadd.aemeasurable, ?_, ?_⟩
  · rw [ae_map_iff hadd.aemeasurable hcontains]
    exact ae_of_all μ fun _ => le_sup_left
  · rw [Measure.map_map hdiff hadd]
    have hsample : ∀ᵐ s ∂μ, s ⊆ u := setBernoulli_ae_subset
    calc
      _ = μ.map id := by
        apply Measure.map_congr
        filter_upwards [hsample] with s hs
        exact recover_sample H s hs
      _ = μ := Measure.map_id
