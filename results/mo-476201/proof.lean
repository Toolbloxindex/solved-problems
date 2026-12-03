import OMAStatements.S_mo_476201

open OMA.S_mo_476201 Filter Set TopologicalSpace

universe u

namespace OMA

private theorem join476201_strong (G : Type*) [TopologicalSpace G] [Subsingleton G] :
    strongTopology G =
      TopologicalSpace.induced (fun p : JoinPoint G => p.val.1) inferInstance := by
  unfold strongTopology
  refine inf_eq_left.mpr (le_generateFrom ?_)
  rintro U ⟨i, V, _, rfl⟩
  by_cases hV : V.Nonempty
  · obtain ⟨g, hg⟩ := hV
    have hmem : ∀ a : G, a ∈ V := fun a => (Subsingleton.elim g a) ▸ hg
    apply isOpen_induced_iff.mpr
    refine ⟨{w : ℕ → ℝ | w i ≠ 0}, ?_, ?_⟩
    · exact isClosed_eq (continuous_apply i) continuous_const |>.isOpen_compl
    ext p
    obtain ⟨⟨s, x⟩, hx⟩ := p.property
    change chartPoint s x = p.val at hx
    change p.val.1 i ≠ 0 ↔ p.val.2 i ∈ Option.some '' V
    rw [← hx]
    by_cases hi : i ∈ s
    · by_cases hw : x.1.val ⟨i, hi⟩ = 0
      · simp [chartPoint, hi, hw]
      · simp [chartPoint, hi, hw, hmem]
    · simp [chartPoint, hi]
  · have hEmpty : V = ∅ := Set.not_nonempty_iff_eq_empty.mp hV
    simp [hEmpty]

private noncomputable def join476201_bound (i : ℕ) : ℝ :=
  1 / ((i : ℝ) + 1)

private theorem join476201_bound_pos (i : ℕ) : 0 < join476201_bound i := by
  unfold join476201_bound
  positivity

private theorem join476201_bound_le (i : ℕ) : join476201_bound i ≤ 1 := by
  unfold join476201_bound
  rw [div_le_iff₀ (by positivity)]
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  linarith

private def join476201_neighborhood (G : Type*) : Set (JoinPoint G) :=
  {p | ∀ i : ℕ, i ≠ 0 → p.val.1 i < join476201_bound i}

private theorem join476201_open (G : Type*) [TopologicalSpace G] :
    @IsOpen _ (realizationTopology G) (join476201_neighborhood G) := by
  unfold realizationTopology
  apply isOpen_iSup_iff.mpr
  intro s
  apply isOpen_coinduced.mpr
  let V (i : ↥s) : Set (JoinChart G s) :=
    {p | (i : ℕ) = 0 ∨ p.1.val i < join476201_bound i}
  have heq : chartMap s ⁻¹' join476201_neighborhood G = ⋂ i, V i := by
    ext p
    rw [Set.mem_iInter]
    change (∀ i : ℕ, i ≠ 0 → (chartPoint s p).1 i < join476201_bound i) ↔
      ∀ i : ↥s, (i : ℕ) = 0 ∨ p.1.val i < join476201_bound i
    constructor
    · intro h i
      by_cases hi : (i : ℕ) = 0
      · exact Or.inl hi
      · exact Or.inr (by simpa [chartPoint, i.property] using h i hi)
    · intro h i hi
      by_cases hs : i ∈ s
      · simpa [chartPoint, hs] using (h ⟨i, hs⟩).resolve_left hi
      · simpa [chartPoint, hs] using join476201_bound_pos i
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  by_cases hi : (i : ℕ) = 0
  · simp [V, hi]
  · have hc : Continuous (fun p : JoinChart G s => p.1.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    simpa only [V, hi, false_or] using isOpen_lt hc
      (continuous_const (y := join476201_bound i))

private noncomputable def join476201_edge (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    JoinPoint PUnit.{u+1} := by
  let s : Finset ℕ := {0, n + 1}
  let w (i : ℕ) : ℝ := if i = 0 then 1 - t else t
  refine chartMap s (⟨fun i => w i, ?_⟩, fun _ => PUnit.unit)
  refine ⟨fun i => ?_, ?_⟩
  · dsimp [w]
    split
    · exact sub_nonneg.mpr ht'
    · exact ht
  · rw [← Finset.sum_subtype s (fun _ => Iff.rfl) w]
    simp [s, w]

private theorem join476201_weight (n i : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (join476201_edge n t ht ht').val.1 i =
      if i = 0 then 1 - t else if i = n + 1 then t else 0 := by
  by_cases hi : i = 0
  · subst i
    simp [join476201_edge, chartMap, chartPoint]
  · by_cases hn : i = n + 1
    · simp [join476201_edge, chartMap, chartPoint, hn]
    · simp [join476201_edge, chartMap, chartPoint, hi, hn, Finset.mem_insert]

private noncomputable def join476201_vertex : JoinPoint PUnit.{u+1} :=
  join476201_edge 0 0 le_rfl zero_le_one

private noncomputable def join476201_seq (n : ℕ) : JoinPoint PUnit.{u+1} :=
  join476201_edge n (join476201_bound (n + 1)) (join476201_bound_pos _).le
    (join476201_bound_le _)

private theorem join476201_converges :
    Tendsto join476201_seq.{u} atTop
      (@nhds _ (strongTopology PUnit.{u+1}) join476201_vertex) := by
  rw [join476201_strong, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro i
  change Tendsto (fun n => (join476201_seq.{u} n).val.1 i) atTop
    (nhds (join476201_vertex.{u}.val.1 i))
  simp only [join476201_seq, join476201_vertex, join476201_weight]
  by_cases hi : i = 0
  · have h : Tendsto (fun n : ℕ => join476201_bound (n + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [hi] using h.const_sub (1 : ℝ)
  · simp only [if_neg hi, ite_self]
    apply (tendsto_congr' ?_).mpr tendsto_const_nhds
    filter_upwards [eventually_ge_atTop i] with n hn
    have hne : i ≠ n + 1 := by omega
    simp [hne]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476201.main) := by
  intro h
  have heq := h PUnit
  have hopen := join476201_open PUnit
  rw [heq] at hopen
  have hvertex : join476201_vertex ∈ join476201_neighborhood PUnit := by
    intro i hi
    simpa [join476201_vertex, join476201_weight, hi] using join476201_bound_pos i
  have hmem := join476201_converges.eventually_mem
    (@IsOpen.mem_nhds _ (strongTopology PUnit) _ _ hopen hvertex)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hmem
  have hlt := hn n le_rfl (n + 1) (Nat.succ_ne_zero n)
  simp [join476201_seq, join476201_weight] at hlt
