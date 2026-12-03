import OMAStatements.S_mo_446786

section

open Set MeasureTheory Topology
open OMA.S_mo_446786

universe u

private abbrev Digit := Multiplicative (Fin 2)
private abbrev Cantor := ℕ → Digit

private abbrev IsBorel {T : Type*} [TopologicalSpace T] (A : Set T) :=
  @MeasurableSet T (borel T) A

/-- All sections of a fixed Borel set can be parametrized by one Borel relation. -/
private theorem sections_parametrized {I : Type*} [TopologicalSpace I] {E : Set (I × Cantor)}
    (hE : IsBorel E) :
    ∃ U : Set (Cantor × Cantor), IsBorel U ∧
      ∃ f : I → Cantor, ∀ i x, (i, x) ∈ E ↔ (f i, x) ∈ U := by
  classical
  letI : MeasurableSpace (Cantor × Cantor) := borel _
  letI : BorelSpace (Cantor × Cantor) := ⟨rfl⟩
  change MeasurableSpace.GenerateMeasurable {s | IsOpen s} E at hE
  induction hE with
  | basic E hE =>
    have hE : IsOpen E := hE
    obtain ⟨B, hcount, _, hbasis⟩ := TopologicalSpace.exists_countable_basis Cantor
    let x₀ : Cantor := fun _ => 1
    obtain ⟨V, hVB, _, _⟩ := hbasis.exists_subset_of_mem_open (mem_univ x₀) isOpen_univ
    obtain ⟨W, hW⟩ := hcount.exists_eq_range ⟨V, hVB⟩
    obtain ⟨d, hd⟩ := exists_ne (1 : Digit)
    let S (i : I) := (fun x : Cantor => (i, x)) ⁻¹' E
    let f (i : I) (n : ℕ) : Digit := if W n ⊆ S i then d else 1
    let U : Set (Cantor × Cantor) :=
      ⋃ n : ℕ, {a : Cantor | a n ≠ 1} ×ˢ W n
    have hU : IsOpen U := by
      refine isOpen_iUnion fun n => IsOpen.prod ?_ (hbasis.isOpen ?_)
      · have ho : IsOpen ({1} : Set Digit)ᶜ := isOpen_discrete _
        have hc : Continuous (fun a : Cantor => a n) := continuous_apply n
        exact ho.preimage hc
      · rw [hW]
        exact mem_range_self n
    refine ⟨U, hU.measurableSet, f, fun i x => ?_⟩
    change x ∈ S i ↔ (f i, x) ∈ U
    constructor
    · intro hx
      have hS : IsOpen (S i) := hE.preimage (continuous_const.prodMk continuous_id)
      obtain ⟨V', hV', hxV, hVS⟩ := hbasis.exists_subset_of_mem_open hx hS
      rw [hW] at hV'
      obtain ⟨n, rfl⟩ := hV'
      exact mem_iUnion.2 ⟨n, by simpa [f, hVS, hd] using hxV⟩
    · intro hx
      obtain ⟨n, hn, hxW⟩ := mem_iUnion.1 hx
      have hsub : W n ⊆ S i := by
        by_contra h
        exact hn (if_neg h)
      exact hsub hxW
  | empty =>
    exact ⟨∅, MeasurableSet.empty, fun _ _ => 1, fun _ _ => Iff.rfl⟩
  | compl E _ ih =>
    obtain ⟨U, hU, f, hf⟩ := ih
    exact ⟨Uᶜ, hU.compl, f, fun i x => not_congr (hf i x)⟩
  | iUnion E _ ih =>
    choose U hU f hf using ih
    let read (n : ℕ) (p : Cantor) : Cantor := fun k => p (Nat.pair n k)
    let put (i : I) : Cantor := fun j => f j.unpair.1 i j.unpair.2
    have hread (n : ℕ) : Continuous (read n) :=
      continuous_pi fun k => continuous_apply (Nat.pair n k)
    have hput (n : ℕ) (i : I) : read n (put i) = f n i := by
      funext k
      simp only [read, put, Nat.unpair_pair]
    let V : Set (Cantor × Cantor) :=
      ⋃ n, (fun p : Cantor × Cantor => (read n p.1, p.2)) ⁻¹' U n
    have hV : IsBorel V := by
      apply MeasurableSet.iUnion
      intro n
      exact (hU n).preimage (((hread n).comp continuous_fst).prodMk continuous_snd).measurable
    refine ⟨V, hV, put, fun i x => ?_⟩
    simp only [V, mem_iUnion, mem_preimage, hput, hf]

private abbrev BorelRelations := {U : Set (Cantor × Cantor) // IsBorel U}

private def diagonalSet {I : Type*} (e : BorelRelations → I) : Set (I × Cantor) :=
  {p | ∃ U : BorelRelations, e U = p.1 ∧ (p.2, p.2) ∉ U.val}

private theorem diagonal_section {I : Type*} {e : BorelRelations → I}
    (he : Function.Injective e) (U : BorelRelations) (x : Cantor) :
    (e U, x) ∈ diagonalSet e ↔ (x, x) ∉ U.val := by
  constructor
  · rintro ⟨V, hV, hx⟩
    obtain rfl := he hV
    exact hx
  · exact fun hx => ⟨U, rfl, hx⟩

private theorem diagonal_sections_borel {I : Type*} {e : BorelRelations → I}
    (he : Function.Injective e) (i : I) :
    IsBorel ((fun x : Cantor => (i, x)) ⁻¹' diagonalSet e) := by
  classical
  by_cases hi : ∃ U, e U = i
  · obtain ⟨U, rfl⟩ := hi
    have hEq : (fun x : Cantor => (e U, x)) ⁻¹' diagonalSet e =
        (fun x : Cantor => (x, x)) ⁻¹' U.valᶜ :=
      Set.ext (diagonal_section he U)
    rw [hEq]
    exact U.property.compl.preimage (continuous_id.prodMk continuous_id).borel_measurable
  · have hEq : (fun x : Cantor => (i, x)) ⁻¹' diagonalSet e = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro x ⟨U, hU, _⟩
      exact hi ⟨U, hU⟩
    rw [hEq]
    exact @MeasurableSet.empty Cantor (borel Cantor)

private theorem diagonal_not_borel {I : Type*} [TopologicalSpace I] {e : BorelRelations → I}
    (he : Function.Injective e) : ¬ IsBorel (diagonalSet e) := by
  intro h
  obtain ⟨U, hU, f, hf⟩ := sections_parametrized h
  let V : BorelRelations := ⟨U, hU⟩
  let x := f (e V)
  have hc : (x, x) ∉ U ↔ (x, x) ∈ U :=
    (diagonal_section he V x).symm.trans (hf (e V) x)
  exact iff_not_self hc.symm

/-- A finite-measure open set meets only countably many of the open fibers. -/
private theorem locallyBorel_of_sections {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    (μ : @Measure (I × Cantor) (borel (I × Cantor)))
    [@Measure.OuterRegular _ (borel (I × Cantor)) _ μ]
    [@Measure.IsOpenPosMeasure _ _ (borel (I × Cantor)) μ]
    (E : Set (I × Cantor))
    (hE : ∀ i : I, IsBorel ((fun x : Cantor => (i, x)) ⁻¹' E)) :
    LocallyBorel μ E := by
  classical
  letI : MeasurableSpace (I × Cantor) := borel _
  letI : BorelSpace (I × Cantor) := ⟨rfl⟩
  change ∀ A : Set (I × Cantor), MeasurableSet A → μ A < ⊤ → MeasurableSet (E ∩ A)
  intro A hA hAf
  obtain ⟨O, hAO, hO, hOf⟩ := A.exists_isOpen_lt_of_lt ⊤ hAf
  let fiber (i : I) : Set (I × Cantor) := Prod.fst ⁻¹' {i}
  have hfo (i : I) : IsOpen (fiber i) := (isOpen_discrete _).preimage continuous_fst
  let P (i : I) := O ∩ fiber i
  have hPo (i : I) : IsOpen (P i) := hO.inter (hfo i)
  have hd : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro p ⟨_, hi⟩ ⟨_, hj⟩
    exact hij (hi.symm.trans hj)
  have hPf : μ (⋃ i, P i) ≠ ⊤ :=
    ((measure_mono (iUnion_subset fun _ => inter_subset_left)).trans_lt hOf).ne
  have hcount := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
    (fun i => (hPo i).measurableSet) hd hPf
  have hproj : (Prod.fst '' O).Countable := by
    refine hcount.mono ?_
    rintro i ⟨p, hp, rfl⟩
    exact (hPo p.1).measure_pos μ ⟨p, hp, rfl⟩
  let piece (i : I) : Set (I × Cantor) :=
    (Prod.snd ⁻¹' ((fun x : Cantor => (i, x)) ⁻¹' E)) ∩ (A ∩ fiber i)
  have hp (i : I) : MeasurableSet (piece i) :=
    ((hE i).preimage continuous_snd.borel_measurable).inter (hA.inter (hfo i).measurableSet)
  have hEq : E ∩ A = ⋃ i ∈ Prod.fst '' O, piece i := by
    ext p
    constructor
    · rintro ⟨hpE, hpA⟩
      exact mem_biUnion ⟨p, hAO hpA, rfl⟩ ⟨hpE, hpA, rfl⟩
    · intro hp'
      simp only [mem_iUnion] at hp'
      obtain ⟨i, _, hiE, hiA, hif⟩ := hp'
      have hi : p.1 = i := hif
      subst i
      exact ⟨hiE, hiA⟩
  rw [hEq]
  exact MeasurableSet.biUnion hproj fun i _ => hp i

-- The discrete free group contains an index for each Borel relation.
private abbrev Index := ULift.{u} (FreeGroup BorelRelations)

local instance : TopologicalSpace Index.{u} := ⊥
local instance : DiscreteTopology Index.{u} := ⟨rfl⟩

private def embed : BorelRelations → Index.{u} := fun U => ULift.up (FreeGroup.of U)

private theorem embed_injective : Function.Injective embed.{u} :=
  fun _ _ h => FreeGroup.of_injective (congrArg ULift.down h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446786.main) := by
  intro claim
  let X := Index × Cantor
  let Y := PUnit
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : MeasurableSpace Y := borel Y
  letI : MeasurableSpace (X × Y) := borel (X × Y)
  let μ : Measure X := Measure.haar
  have hμ : μ.Regular := by dsimp [μ]; infer_instance
  letI : μ.OuterRegular := hμ.toOuterRegular
  letI : μ.IsOpenPosMeasure := by dsimp [μ]; infer_instance
  let E : Set X := diagonalSet embed
  have hE : LocallyBorel μ E :=
    locallyBorel_of_sections μ E (diagonal_sections_borel embed_injective)
  -- The zero product measure makes the whole product a finite-measure test.
  have hF : LocallyBorel (0 : Measure Y) univ := by
    intro A hA _
    simpa only [univ_inter] using hA
  have hprod := claim X Y μ 0 0 hμ Measure.Regular.zero Measure.Regular.zero
    (fun K L _ _ => by simp) E univ hE hF
  have hB : IsBorel (E ×ˢ (univ : Set Y)) := by
    have h := hprod univ MeasurableSet.univ (by simp)
    simpa only [inter_univ] using h
  have hEB : IsBorel E := by
    have hsec : Continuous (fun x : X => (x, (PUnit.unit : Y))) :=
      continuous_id.prodMk continuous_const
    have h := hB.preimage hsec.borel_measurable
    simpa using h
  exact diagonal_not_borel embed_injective hEB

end
