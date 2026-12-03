module

public import Mathlib

/-!
# A mapping path space without a CW structure

The mapping path space of a cellular map between finite Hausdorff CW complexes need not admit a CW structure.

Mathematical source: https://mathoverflow.net/questions/137614
-/

@[expose] public section

namespace OMA.S_mo_137614

open Topology

universe u v

/-- A continuous map is cellular if it sends each skeleton into the corresponding skeleton. -/
def IsCellular {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)]
    (g : C(X, Y)) : Prop :=
  ∀ n : ℕ, Set.MapsTo g
    (RelCWComplex.skeleton (Set.univ : Set X) n).carrier
    (RelCWComplex.skeleton (Set.univ : Set Y) n).carrier

/-- The mapping path space with the subspace topology from the product with the path space. -/
abbrev MappingPathSpace {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) :=
  {p : X × C(↑unitInterval, Y) // p.2 0 = g p.1}

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [T2Space Y] [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)]
      [RelCWComplex.Finite (Set.univ : Set X)] [RelCWComplex.Finite (Set.univ : Set Y)]
      (g : C(X, Y)),
      (IsCellular g → Nonempty (CWComplex (Set.univ : Set (MappingPathSpace g))))

end OMA.S_mo_137614

open Set Topology Filter

universe u v

-- A continuous map from a metric space into a CW complex takes a neighborhood
-- of each point into a finite union of closed cells.
theorem mo137614_compact_near_image {A : Type u} [PseudoMetricSpace A]
    {B : Type v} [TopologicalSpace B] [T2Space B] [CWComplex (univ : Set B)]
    (f : A → B) (hf : Continuous f) (a : A) :
    ∃ K : Set B, IsCompact K ∧ f ⁻¹' K ∈ 𝓝 a := by
  classical
  let Cell := (n : ℕ) × RelCWComplex.cell (univ : Set B) n
  let O : Cell → Set B := fun i => RelCWComplex.openCell i.1 i.2
  let C : Cell → Set B := fun i => RelCWComplex.closedCell i.1 i.2
  have hc : ∀ b : B, ∃ i : Cell, b ∈ O i := by
    intro b
    have hu : b ∈ ⋃ n, ⋃ j, RelCWComplex.openCell (C := (univ : Set B)) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      trivial
    obtain ⟨n, j, hj⟩ := mem_iUnion.mp hu |>.imp fun _ => mem_iUnion.mp
    exact ⟨⟨n, j⟩, hj⟩
  choose label hl using hc
  have hlabel {b : B} {i : Cell} (hb : b ∈ O i) : label b = i := by
    by_contra hn
    exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hn) (hl b) hb
  by_contra! h
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  have hex (n : ℕ) (s : Finset Cell) :
      ∃ x : A, dist x a < r n ∧ label (f x) ∉ s := by
    let K := ⋃ i ∈ (s : Set Cell), C i
    have hK : IsCompact K :=
      s.finite_toSet.isCompact_biUnion (fun i _ => CWComplex.isCompact_closedCell)
    by_contra! hnone
    apply h K hK
    refine Filter.mem_of_superset (Metric.ball_mem_nhds a (hr n)) ?_
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨label (f x), mem_iUnion.mpr ⟨hnone x hx, ?_⟩⟩
    exact CWComplex.openCell_subset_closedCell _ _ (hl _)
  choose next hnext using hex
  let s : ℕ → Finset Cell :=
    Nat.rec {label (f a)} (fun n t => insert (label (f (next n t))) t)
  let x (n : ℕ) := next n (s n)
  have hs : ∀ n, s (n + 1) = insert (label (f (x n))) (s n) := fun _ => rfl
  have hmono : Monotone s := monotone_nat_of_le_succ (fun n => by
    rw [hs]
    exact Finset.subset_insert _ _)
  have hmem (n : ℕ) : label (f a) ∈ s n :=
    hmono (Nat.zero_le n) (by change label (f a) ∈ ({label (f a)} : Finset Cell); simp)
  have hnew (n : ℕ) : label (f (x n)) ∉ s n := (hnext n (s n)).2
  have hinj : Function.Injective (fun n => label (f (x n))) := by
    apply Function.Injective.of_lt_imp_ne
    intro n m hnm heq
    apply hnew m
    rw [← heq]
    apply hmono (Nat.succ_le_of_lt hnm)
    rw [hs]
    exact Finset.mem_insert_self _ _
  let S : Set B := range (f ∘ x)
  have hS : IsClosed S := by
    apply RelCWComplex.isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell
      (C := (univ : Set B)) (D := ∅) (subset_univ S)
    · simp
    · intro n _ j
      left
      apply Set.Subsingleton.isClosed
      rintro b ⟨⟨k, rfl⟩, hk⟩ d ⟨⟨l, rfl⟩, hl'⟩
      have hkl : k = l := hinj ((hlabel (i := ⟨n, j⟩) hk).trans
        (hlabel (i := ⟨n, j⟩) hl').symm)
      rw [hkl]
  have hx : Tendsto x atTop (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto r atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht (gt_mem_nhds hε)] with n hn
    exact (hnext n (s n)).1.trans hn
  obtain ⟨n, hn⟩ := hS.mem_of_tendsto (hf.continuousAt.tendsto.comp hx)
    (Eventually.of_forall (fun n => mem_range_self n))
  exact hnew n (by rw [show label (f (x n)) = label (f a) from congrArg label hn]; exact hmem n)

abbrev mo137614_Based := {p : C(↑unitInterval, ↑unitInterval) // p 0 = 0}

def mo137614_zero : mo137614_Based := ⟨ContinuousMap.const _ 0, rfl⟩

def mo137614_ramp (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) (n : ℕ) :
    mo137614_Based := by
  let f (t : ↑unitInterval) : ℝ := min d (d * ((n : ℝ) + 1) * (t : ℝ))
  have hf : Continuous f :=
    continuous_const.min (continuous_const.mul continuous_subtype_val)
  have hI (t : ↑unitInterval) : f t ∈ unitInterval := by
    refine ⟨le_min hd ?_, (min_le_left _ _).trans hd'⟩
    exact mul_nonneg (mul_nonneg hd (by positivity)) t.2.1
  refine ⟨⟨fun t => ⟨f t, hI t⟩, hf.subtype_mk hI⟩, ?_⟩
  apply Subtype.ext
  change min d (d * ((n : ℝ) + 1) * 0) = 0
  simp [min_eq_right hd]

noncomputable def mo137614_time (n : ℕ) : ↑unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩⟩

-- The ramps rise by a fixed positive height at times tending to zero.
theorem mo137614_no_compact_paths (K : Set C(↑unitInterval, ↑unitInterval))
    (hK : IsCompact K) : ¬ (Subtype.val : mo137614_Based → _) ⁻¹' K ∈ 𝓝 mo137614_zero := by
  intro hn
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hn
  let d := min (ε / 2) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  have hd' : d ≤ 1 := min_le_right _ _
  let f := mo137614_ramp d hd.le hd'
  have hfball (n : ℕ) : f n ∈ Metric.ball mo137614_zero ε := by
    apply Metric.mem_ball.mpr
    change dist (f n).1 mo137614_zero.1 < ε
    refine ((ContinuousMap.dist_le hd.le).2 (fun t => ?_)).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))
    change |((f n).1 t : ℝ) - 0| ≤ d
    rw [sub_zero, abs_of_nonneg ((f n).1 t).2.1]
    exact min_le_left _ _
  have hfK (n : ℕ) : (f n).1 ∈ K := hball (hfball n)
  obtain ⟨p, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hfK
  have ht : Tendsto (mo137614_time ∘ φ) atTop (𝓝 (0 : ↑unitInterval)) := by
    refine (tendsto_subtype_rng.mpr ?_).comp hφ.tendsto_atTop
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hco : Continuous (fun z : C(↑unitInterval, ↑unitInterval) × ↑unitInterval =>
      (z.1 z.2 : ℝ)) := continuous_subtype_val.comp continuous_eval
  have hvar : Tendsto (fun n => ((f (φ n)).1 (mo137614_time (φ n)) : ℝ))
      atTop (𝓝 (p 0 : ℝ)) :=
    hco.continuousAt.tendsto.comp (hlim.prodMk_nhds ht)
  have hconst : Tendsto (fun n => ((f (φ n)).1 0 : ℝ)) atTop (𝓝 (p 0 : ℝ)) :=
    hco.continuousAt.tendsto.comp (hlim.prodMk_nhds tendsto_const_nhds)
  have hp0 : (p 0 : ℝ) = 0 := by
    have heq (n : ℕ) : ((f (φ n)).1 0 : ℝ) = 0 := congrArg Subtype.val (f (φ n)).2
    simp only [heq] at hconst
    exact tendsto_nhds_unique hconst tendsto_const_nhds
  have heq (n : ℕ) : ((f n).1 (mo137614_time n) : ℝ) = d := by
    change min d (d * ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))) = d
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_assoc, mul_one_div_cancel hne, mul_one, min_self]
  have hpd : (p 0 : ℝ) = d := by
    simp only [heq] at hvar
    exact tendsto_nhds_unique hvar tendsto_const_nhds
  exact hd.ne' (hpd.symm.trans hp0)

-- Use a lifted interval so the counterexample works at both target universes.
abbrev mo137614_Interval := ULift.{v} ↑unitInterval

def mo137614_cells : ℕ → Type v
  | 0 => ULift Bool
  | 1 => PUnit
  | _ + 2 => PEmpty

def mo137614_vertex (b : ULift.{v} Bool) : mo137614_Interval.{v} :=
  ULift.up (if b.down then 1 else 0)

noncomputable def mo137614_vertexMap (b : ULift.{v} Bool) :
    PartialEquiv (Fin 0 → ℝ) mo137614_Interval.{v} where
  toFun := fun _ => mo137614_vertex b
  invFun := fun _ => 0
  source := Metric.ball 0 1
  target := {mo137614_vertex b}
  map_source' := fun _ _ => rfl
  map_target' := fun _ _ => Metric.mem_ball_self zero_lt_one
  left_inv' := fun _ _ => Subsingleton.elim _ _
  right_inv' := fun _ h => h.symm

theorem mo137614_norm_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
      (Fin.forall_fin_one.2 (by rw [Real.norm_eq_abs]))
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x 0

noncomputable def mo137614_edge (x : Fin 1 → ℝ) : mo137614_Interval.{v} :=
  ULift.up ⟨max 0 (min 1 ((x 0 + 1) / 2)), ⟨le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩⟩

noncomputable def mo137614_edgeInv (x : mo137614_Interval.{v}) : Fin 1 → ℝ :=
  fun _ => 2 * (x.down : ℝ) - 1

theorem mo137614_edge_closed {x : Fin 1 → ℝ} (hx : x ∈ Metric.closedBall 0 1) :
    ((mo137614_edge.{v} x).down : ℝ) = (x 0 + 1) / 2 := by
  have h : |x 0| ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, mo137614_norm_one] using hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  change max 0 (min 1 ((x 0 + 1) / 2)) = (x 0 + 1) / 2
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem mo137614_edgeInv_closed (x : mo137614_Interval.{v}) :
    mo137614_edgeInv x ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, mo137614_norm_one, abs_le]
  change -(1 : ℝ) ≤ 2 * (x.down : ℝ) - 1 ∧ 2 * (x.down : ℝ) - 1 ≤ 1
  have h₁ := x.down.property.1
  have h₂ := x.down.property.2
  constructor <;> linarith

theorem mo137614_edge_rightInv (x : mo137614_Interval.{v}) :
    mo137614_edge (mo137614_edgeInv x) = x := by
  apply ULift.ext
  apply Subtype.ext
  rw [mo137614_edge_closed (mo137614_edgeInv_closed x)]
  dsimp [mo137614_edgeInv]
  ring

noncomputable def mo137614_edgeMap :
    PartialEquiv (Fin 1 → ℝ) mo137614_Interval.{v} where
  toFun := mo137614_edge
  invFun := mo137614_edgeInv
  source := Metric.ball 0 1
  target := {x | 0 < (x.down : ℝ) ∧ (x.down : ℝ) < 1}
  map_source' := by
    intro x hx
    change 0 < ((mo137614_edge.{v} x).down : ℝ) ∧ ((mo137614_edge.{v} x).down : ℝ) < 1
    rw [mo137614_edge_closed (Metric.ball_subset_closedBall hx)]
    have h : |x 0| < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, mo137614_norm_one] using hx
    obtain ⟨h₁, h₂⟩ := abs_lt.mp h
    constructor <;> linarith
  map_target' := by
    intro x hx
    change 0 < (x.down : ℝ) ∧ (x.down : ℝ) < 1 at hx
    rw [Metric.mem_ball, dist_zero_right, mo137614_norm_one, abs_lt]
    change -(1 : ℝ) < 2 * (x.down : ℝ) - 1 ∧ 2 * (x.down : ℝ) - 1 < 1
    constructor <;> linarith [hx.1, hx.2]
  left_inv' := by
    intro x hx
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    change 2 * ((mo137614_edge.{v} x).down : ℝ) - 1 = x 0
    rw [mo137614_edge_closed (Metric.ball_subset_closedBall hx)]
    ring
  right_inv' := fun x _ => mo137614_edge_rightInv x

noncomputable def mo137614_map : (n : ℕ) → mo137614_cells.{v} n →
    PartialEquiv (Fin n → ℝ) mo137614_Interval.{v}
  | 0, b => mo137614_vertexMap b
  | 1, _ => mo137614_edgeMap
  | _ + 2, i => i.elim

theorem mo137614_empty_cells : ∀ᶠ n in atTop, IsEmpty (mo137614_cells.{v} n) :=
  (eventually_ge_atTop (2 : ℕ)).mono (fun n hn => by
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n => exact inferInstanceAs (IsEmpty PEmpty))

theorem mo137614_finite_cells (n : ℕ) : Finite (mo137614_cells.{v} n) := by
  rcases n with _ | _ | n
  · exact inferInstanceAs (Finite (ULift Bool))
  · exact inferInstanceAs (Finite PUnit)
  · exact inferInstanceAs (Finite PEmpty)

theorem mo137614_source (n : ℕ) (i : mo137614_cells.{v} n) :
    (mo137614_map n i).source = Metric.ball 0 1 := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · exact i.elim

theorem mo137614_continuous_map (n : ℕ) (i : mo137614_cells.{v} n) :
    ContinuousOn (mo137614_map n i) (Metric.closedBall 0 1) := by
  rcases n with _ | _ | n
  · exact continuous_const.continuousOn
  · apply Continuous.continuousOn
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    exact continuous_const.max
      (continuous_const.min (((continuous_apply (0 : Fin 1)).add continuous_const).div_const 2))
  · exact i.elim

theorem mo137614_continuous_inverse (n : ℕ) (i : mo137614_cells.{v} n) :
    ContinuousOn (mo137614_map n i).symm (mo137614_map n i).target := by
  rcases n with _ | _ | n
  · exact continuous_const.continuousOn
  · apply Continuous.continuousOn
    apply continuous_pi
    intro j
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_uliftDown)).sub
      continuous_const
  · exact i.elim

theorem mo137614_vertex_image (b : mo137614_cells.{v} 0) :
    (mo137614_map 0 b) '' Metric.ball 0 1 = {mo137614_vertex b} := by
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩
    rfl
  · intro hx
    refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
    exact hx.symm

theorem mo137614_disjoint_cells :
    (univ : Set ((n : ℕ) × mo137614_cells.{v} n)).PairwiseDisjoint
      (fun ni => (mo137614_map ni.1 ni.2) '' Metric.ball 0 1) := by
  rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hEdge (b : mo137614_cells.{v} 1)
      (h : x ∈ (mo137614_map 1 b) '' Metric.ball 0 1) :
      0 < (x.down : ℝ) ∧ (x.down : ℝ) < 1 := by
    obtain ⟨a, ha, rfl⟩ := h
    exact mo137614_edgeMap.map_source' ha
  have hVert (b : mo137614_cells.{v} 0)
      (h : x ∈ (mo137614_map 0 b) '' Metric.ball 0 1) : x = mo137614_vertex b := by
    rwa [mo137614_vertex_image] at h
  have hmix (b : mo137614_cells.{v} 0) (e : mo137614_cells.{v} 1)
      (h : x ∈ (mo137614_map 0 b) '' Metric.ball 0 1)
      (h' : x ∈ (mo137614_map 1 e) '' Metric.ball 0 1) : False := by
    have H := hEdge e h'
    rw [hVert b h] at H
    rcases b with ⟨_ | _⟩ <;> norm_num [mo137614_vertex] at H
  rcases n with _ | _ | n <;> rcases m with _ | _ | m
  · apply hne
    have h := (hVert i hx).symm.trans (hVert j hy)
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    · rfl
    · have h' := congrArg (fun y : mo137614_Interval.{v} => (y.down : ℝ)) h
      norm_num [mo137614_vertex] at h'
    · have h' := congrArg (fun y : mo137614_Interval.{v} => (y.down : ℝ)) h
      norm_num [mo137614_vertex] at h'
    · rfl
  · exact hmix i j hx hy
  · exact j.elim
  · exact hmix j i hy hx
  · exact hne (congrArg (fun b => Sigma.mk 1 b) (show i = j from Subsingleton.elim (α := PUnit) i j))
  · exact j.elim
  all_goals exact i.elim

theorem mo137614_attaching (n : ℕ) (i : mo137614_cells.{v} n) :
    MapsTo (mo137614_map n i) (Metric.sphere 0 1)
      (⋃ m, ⋃ (_ : m < n), ⋃ j, (mo137614_map m j) '' Metric.closedBall 0 1) := by
  rcases n with _ | _ | n
  · intro x hx
    have h := Metric.mem_sphere.mp hx
    rw [show x = 0 from Subsingleton.elim _ _, dist_self] at h
    norm_num at h
  · intro x hx
    have h : |x 0| = 1 := by
      rw [← mo137614_norm_one]
      simpa only [dist_zero_right] using Metric.mem_sphere.mp hx
    have hval := mo137614_edge_closed.{v}
      (Metric.sphere_subset_closedBall hx)
    have hcases : x 0 = -1 ∨ x 0 = 1 := by
      by_cases hh : 0 ≤ x 0
      · right
        rwa [abs_of_nonneg hh] at h
      · left
        rw [abs_of_neg (lt_of_not_ge hh)] at h
        linarith
    have H (b : mo137614_cells.{v} 0)
        (hb : mo137614_edge.{v} x = mo137614_vertex b) :
        mo137614_edge.{v} x ∈ ⋃ m, ⋃ (_ : m < 1), ⋃ j, (mo137614_map m j) '' Metric.closedBall 0 1 := by
      exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨Nat.zero_lt_one,
        mem_iUnion.mpr ⟨b, 0, Metric.mem_closedBall_self zero_le_one, hb.symm⟩⟩⟩
    change mo137614_edge x ∈ _
    rcases hcases with hneg | hpos
    · apply H ⟨false⟩
      apply ULift.ext
      apply Subtype.ext
      change ((mo137614_edge.{v} x).down : ℝ) = 0
      rw [hval, hneg]
      norm_num
    · apply H ⟨true⟩
      apply ULift.ext
      apply Subtype.ext
      change ((mo137614_edge.{v} x).down : ℝ) = 1
      rw [hval, hpos]
      norm_num
  · exact i.elim

theorem mo137614_cover :
    ⋃ n, ⋃ j, (mo137614_map.{v} n j) '' Metric.closedBall 0 1 = univ := by
  apply Subset.antisymm (subset_univ _)
  intro x _
  exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨PUnit.unit, mo137614_edgeInv x,
    mo137614_edgeInv_closed x, mo137614_edge_rightInv x⟩⟩

noncomputable abbrev mo137614_intervalCW : CWComplex (univ : Set mo137614_Interval.{v}) :=
  CWComplex.mkFinite _ mo137614_cells mo137614_map mo137614_empty_cells mo137614_finite_cells
    mo137614_source mo137614_continuous_map mo137614_continuous_inverse
    mo137614_disjoint_cells mo137614_attaching mo137614_cover

theorem mo137614_intervalFinite :
    letI : CWComplex (univ : Set mo137614_Interval.{v}) := mo137614_intervalCW
    RelCWComplex.Finite (univ : Set mo137614_Interval.{v}) :=
  CWComplex.finite_mkFinite _ mo137614_cells mo137614_map mo137614_empty_cells mo137614_finite_cells
    mo137614_source mo137614_continuous_map mo137614_continuous_inverse
    mo137614_disjoint_cells mo137614_attaching mo137614_cover

theorem mo137614_counterexample
    (claim : @OMA.S_mo_137614.claim.{u, v}) : False := by
  let X := PUnit.{u + 1}
  let Y := mo137614_Interval.{v}
  letI xc : CWComplex (univ : Set X) :=
    CWComplex.OfDiscreteClosed (Set.Subsingleton.isDiscrete (fun _ _ _ _ => Subsingleton.elim _ _))
      isClosed_univ
  letI : RelCWComplex.FiniteDimensional (univ : Set X) :=
    ⟨ (eventually_ge_atTop (1 : ℕ)).mono (fun n hn => by
        cases n with
        | zero => omega
        | succ n => exact inferInstanceAs (IsEmpty PEmpty))⟩
  letI : RelCWComplex.FiniteType (univ : Set X) :=
    ⟨fun n => by
      cases n with
      | zero => exact inferInstanceAs (Finite {x : X // x ∈ (univ : Set X)})
      | succ n => exact inferInstanceAs (Finite PEmpty)⟩
  have xf : RelCWComplex.Finite (univ : Set X) :=
    RelCWComplex.finite_of_finiteDimensional_finiteType _
  letI yc : CWComplex (univ : Set Y) := mo137614_intervalCW
  letI yf : RelCWComplex.Finite (univ : Set Y) := mo137614_intervalFinite
  let g : C(X, Y) := ContinuousMap.const _ (ULift.up 0)
  have hg : OMA.S_mo_137614.IsCellular g := by
    intro n x _
    change ULift.up (0 : ↑unitInterval) ∈ (RelCWComplex.skeleton (univ : Set Y) n).carrier
    let b : RelCWComplex.cell (univ : Set Y) 0 := (⟨false⟩ : ULift.{v} Bool)
    have hz : ULift.up (0 : ↑unitInterval) ∈ RelCWComplex.openCell 0 b :=
      RelCWComplex.map_zero_mem_openCell 0 b
    exact RelCWComplex.skeleton_mono (show (0 : ℕ∞) ≤ n from bot_le)
      (RelCWComplex.openCell_subset_skeleton 0 b hz)
  obtain ⟨cw⟩ := @claim X Y inferInstance inferInstance inferInstance inferInstance xc yc xf yf g hg
  let B := OMA.S_mo_137614.MappingPathSpace g
  letI : CWComplex (univ : Set B) := cw
  let up : C(↑unitInterval, Y) := ⟨ULift.up, continuous_uliftUp⟩
  let down : C(Y, ↑unitInterval) := ⟨ULift.down, continuous_uliftDown⟩
  let f (p : mo137614_Based) : B :=
    ⟨(PUnit.unit, up.comp p.1), congrArg ULift.up p.2⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk ((ContinuousMap.continuous_postcomp up).comp continuous_subtype_val)
  let proj (p : B) : C(↑unitInterval, ↑unitInterval) := down.comp p.1.2
  have hproj : Continuous proj := (ContinuousMap.continuous_postcomp down).comp
    (continuous_snd.comp continuous_subtype_val)
  have hleft (p : mo137614_Based) : proj (f p) = p.1 := by
    ext t
    rfl
  obtain ⟨K, hK, hn⟩ := mo137614_compact_near_image f hf mo137614_zero
  apply mo137614_no_compact_paths (proj '' K) (hK.image hproj)
  apply Filter.mem_of_superset hn
  intro p hp
  exact ⟨f p, hp, hleft p⟩

theorem OMA.disproof : ¬ (@OMA.S_mo_137614.claim) := by
  exact mo137614_counterexample
