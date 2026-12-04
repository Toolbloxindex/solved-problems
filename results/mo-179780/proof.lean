import OMAStatements.S_mo_179780

namespace OMA.Mo179780

open Set Filter Topology
open scoped OnePoint

lemma compact_indices {slice : ℕ → Type} [∀ n, TopologicalSpace (slice n)]
    {K : Set (Σ n, StoneCech (slice n))} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ z ∈ K, z.1 < N := by
  have hc : Continuous (Sigma.fst : (Σ n, StoneCech (slice n)) → ℕ) :=
    continuous_sigma fun _ => continuous_const
  obtain ⟨N, hN⟩ := (hK.image hc).bddAbove
  exact ⟨N + 1, fun z hz => Nat.lt_succ_of_le (hN ⟨z, hz, rfl⟩)⟩

lemma extend_slice {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    (f : α → ℂ) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    ∃ g : C(StoneCech α, ℂ), ∀ x : α, g (stoneCechUnit x) = f x := by
  let D := Metric.closedBall (0 : ℂ) C
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g : α → D := fun x =>
    ⟨f x, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hb x)⟩
  have hg : Continuous g := continuous_of_discreteTopology
  refine ⟨⟨fun z => (stoneCechExtend hg z).val,
    (continuous_stoneCechExtend hg).subtype_val⟩, ?_⟩
  intro x
  change (stoneCechExtend hg (stoneCechUnit x)).val = f x
  rw [stoneCechExtend_stoneCechUnit]

lemma norm_le_on_slice {α : Type} [TopologicalSpace α] (g : C(StoneCech α, ℂ))
    {r : ℝ} (hr : ∀ x : α, ‖g (stoneCechUnit x)‖ ≤ r) (z : StoneCech α) :
    ‖g z‖ ≤ r := by
  have hd : Dense (range (stoneCechUnit : α → StoneCech α)) := denseRange_stoneCechUnit
  have hs : range (stoneCechUnit : α → StoneCech α) ⊆ {y | ‖g y‖ ≤ r} := by
    rintro _ ⟨x, rfl⟩
    exact hr x
  exact closure_minimal hs (isClosed_le g.continuous.norm continuous_const) (hd z)

end OMA.Mo179780

open scoped OnePoint
open Set Filter Topology OMA.Mo179780

theorem OMA.solution : type_of% @OMA.S_mo_179780.main := by
  intro slice _ _ f
  let X := Σ n, StoneCech (slice n)
  constructor
  · rintro ⟨⟨C, _, hC⟩, htail⟩
    choose g hg using fun n => extend_slice (fun x : slice n => f ⟨n, x⟩)
      (fun x => hC ⟨n, x⟩)
    let F : OnePoint X → ℂ := fun z => OnePoint.elim z 0 (fun x => g x.1 x.2)
    have hcoe : Continuous (F ∘ OnePoint.some) :=
      continuous_sigma fun n => (g n).continuous
    have hF : Continuous F := by
      refine continuous_iff_continuousAt.mpr (fun z => OnePoint.rec ?_ (fun x => ?_) z)
      · apply OnePoint.continuousAt_infty.mpr
        intro s hs
        change s ∈ 𝓝 (0 : ℂ) at hs
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
        obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
        let K : Set X := ⋃ i : Fin N, range (Sigma.mk (i : ℕ))
        have hK : IsCompact K := isCompact_iUnion fun _ => isCompact_range continuous_sigmaMk
        refine ⟨K, hK.isClosed, hK, ?_⟩
        intro x hx
        have hn : N ≤ x.1 := by
          by_contra! h
          exact hx (mem_iUnion_of_mem (⟨x.1, h⟩ : Fin N) ⟨x.2, by cases x; rfl⟩)
        apply hball
        rw [Metric.mem_ball, dist_zero_right]
        change ‖g x.1 x.2‖ < ε
        have hb : ∀ y : slice x.1, ‖g x.1 (stoneCechUnit y)‖ ≤ ε / 2 := by
          intro y
          rw [hg x.1 y]
          exact (hN x.1 hn y).le
        exact (norm_le_on_slice (g x.1) hb x.2).trans_lt (half_lt_self hε)
      · exact OnePoint.continuousAt_coe.mpr hcoe.continuousAt
    refine ⟨⟨F, hF⟩, ⟨rfl, hg⟩, ?_⟩
    intro G hG
    apply ContinuousMap.ext
    intro z
    refine OnePoint.rec ?_ (fun x => ?_) z
    · exact hG.1
    · have hcont : Continuous (fun w : StoneCech (slice x.1) => G ↑(⟨x.1, w⟩ : X)) :=
        G.continuous.comp (OnePoint.continuous_coe.comp continuous_sigmaMk)
      have heq := denseRange_stoneCechUnit.equalizer hcont (g x.1).continuous
        (funext fun y => (hG.2 x.1 y).trans (hg x.1 y).symm)
      exact congrFun heq x.2
  · rintro ⟨F, ⟨h0, hF⟩, _⟩
    obtain ⟨C, hC⟩ := (isCompact_range F.continuous.norm).bddAbove
    refine ⟨⟨max C 0, le_max_right _ _, ?_⟩, ?_⟩
    · rintro ⟨n, x⟩
      rw [← hF n x]
      exact (hC ⟨_, rfl⟩).trans (le_max_left _ _)
    · intro ε hε
      have hb : Metric.ball (0 : ℂ) ε ∈ 𝓝 (F ∞) := by
        rw [h0]
        exact Metric.ball_mem_nhds _ hε
      obtain ⟨K, _, hK, hmap⟩ :=
        OnePoint.continuousAt_infty.mp F.continuous.continuousAt _ hb
      obtain ⟨N, hN⟩ := compact_indices hK
      refine ⟨N, fun n hn x => ?_⟩
      have hx : (⟨n, stoneCechUnit x⟩ : X) ∈ Kᶜ :=
        fun hx => (not_lt_of_ge hn) (hN _ hx)
      have he := hmap hx
      change F ↑(⟨n, stoneCechUnit x⟩ : X) ∈ Metric.ball 0 ε at he
      rwa [Metric.mem_ball, dist_zero_right, hF n x] at he
