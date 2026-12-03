import OMAStatements.S_mo_310647

open Set Filter Topology
open scoped ContinuousMap

namespace OMA.BlockDensity

universe u

-- The distinguished point has neighborhoods whose complements have vanishing block density.
def X : Type u := Option (Σ n : ℕ, ULift.{u} (Fin (n + 1)))

def star : X := none

def pt (n : ℕ) (i : Fin (n + 1)) : X := some ⟨n, ULift.up i⟩

noncomputable def avg (n : ℕ) (f : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, f i) / (n + 1 : ℝ)

theorem denom_pos (n : ℕ) : 0 < (n + 1 : ℝ) := by positivity

theorem avg_mono (n : ℕ) {f g : Fin (n + 1) → ℝ} (h : ∀ i, f i ≤ g i) :
    avg n f ≤ avg n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (denom_pos n).le

theorem avg_const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  rw [mul_comm, mul_div_cancel_right₀ _ (denom_pos n).ne']

theorem avg_add (n : ℕ) (f g : Fin (n + 1) → ℝ) :
    avg n (fun i => f i + g i) = avg n f + avg n g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_mul (n : ℕ) (c : ℝ) (f : Fin (n + 1) → ℝ) :
    avg n (fun i => c * f i) = c * avg n f := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc, avg]

theorem avg_nonneg (n : ℕ) {f : Fin (n + 1) → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ avg n f := by
  rw [← avg_const n 0]
  exact avg_mono n h

noncomputable def indicator (s : Set X) (x : X) : ℝ := by
  classical
  exact if x ∈ s then 1 else 0

@[simp] theorem indicator_of_mem {s : Set X} {x : X} (h : x ∈ s) :
    indicator s x = 1 := by classical simp [indicator, h]

@[simp] theorem indicator_of_notMem {s : Set X} {x : X} (h : x ∉ s) :
    indicator s x = 0 := by classical simp [indicator, h]

theorem indicator_nonneg (s : Set X) (x : X) : 0 ≤ indicator s x := by
  by_cases h : x ∈ s <;> simp [h]

noncomputable def mass (s : Set X) (n : ℕ) : ℝ :=
  avg n (fun i => indicator s (pt n i))

def Small (s : Set X) : Prop := Tendsto (mass s) atTop (𝓝 0)

theorem mass_nonneg (s : Set X) (n : ℕ) : 0 ≤ mass s n :=
  avg_nonneg n fun i => indicator_nonneg s (pt n i)

theorem tendsto_zero_iff {a : ℕ → ℝ} (h : ∀ n, 0 ≤ a n) :
    Tendsto a atTop (𝓝 0) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, a n < ε := by
  simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero, abs_of_nonneg (h _)]

theorem small_empty : Small ∅ := by
  have h : mass ∅ = fun _ => 0 := by
    funext n
    simp [mass, avg_const]
  unfold Small
  rw [h]
  exact tendsto_const_nhds

theorem small_subset {s t : Set X} (hst : s ⊆ t) (ht : Small t) : Small s := by
  rw [Small, tendsto_zero_iff (mass_nonneg s)]
  rw [Small, tendsto_zero_iff (mass_nonneg t)] at ht
  intro ε hε
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun n hn => lt_of_le_of_lt (avg_mono n ?_) (hN n hn)⟩
  intro i
  by_cases h : pt n i ∈ s
  · simp [h, hst h]
  · simpa [h] using indicator_nonneg t (pt n i)

theorem small_union {s t : Set X} (hs : Small s) (ht : Small t) : Small (s ∪ t) := by
  rw [Small, tendsto_zero_iff (mass_nonneg (s ∪ t))]
  rw [Small, tendsto_zero_iff (mass_nonneg s)] at hs
  rw [Small, tendsto_zero_iff (mass_nonneg t)] at ht
  intro ε hε
  obtain ⟨N, hN⟩ := hs (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := ht (ε / 2) (by positivity)
  refine ⟨max N M, fun n hn => ?_⟩
  have hle : mass (s ∪ t) n ≤ mass s n + mass t n := by
    rw [mass, mass, mass, ← avg_add]
    apply avg_mono
    intro i
    by_cases h₁ : pt n i ∈ s <;> by_cases h₂ : pt n i ∈ t <;> norm_num [h₁, h₂]
  linarith [hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn)]

instance : TopologicalSpace X where
  IsOpen s := star ∈ s → Small sᶜ
  isOpen_univ := by simpa using small_empty
  isOpen_inter s t hs ht h := by
    rw [compl_inter]
    exact small_union (hs h.1) (ht h.2)
  isOpen_sUnion s hs h := by
    obtain ⟨t, hts, ht⟩ := mem_sUnion.mp h
    exact small_subset (compl_subset_compl.mpr (subset_sUnion_of_mem hts)) (hs t hts ht)

theorem isOpen_of_not_star {s : Set X} (h : star ∉ s) : IsOpen s :=
  fun hs => (h hs).elim

theorem isClosed_of_star {s : Set X} (h : star ∈ s) : IsClosed s := by
  have ho : IsOpen sᶜ := isOpen_of_not_star (by simpa using h)
  simpa using ho.isClosed_compl

theorem pt_ne_star (n : ℕ) (i : Fin (n + 1)) : pt n i ≠ star := by
  intro h
  cases h

theorem isOpen_pt (n : ℕ) (i : Fin (n + 1)) : IsOpen ({pt n i} : Set X) :=
  isOpen_of_not_star (by simpa using (pt_ne_star n i).symm)

theorem small_of_eventually_empty {s : Set X} (h : ∃ N, ∀ n ≥ N, ∀ i, pt n i ∉ s) :
    Small s := by
  rw [Small, tendsto_zero_iff (mass_nonneg s)]
  obtain ⟨N, hN⟩ := h
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  simpa [mass, fun i => indicator_of_notMem (hN n hn i), avg_const] using hε

theorem isClosed_pt (n : ℕ) (i : Fin (n + 1)) : IsClosed ({pt n i} : Set X) := by
  rw [← isOpen_compl_iff]
  intro _
  rw [compl_compl]
  apply small_of_eventually_empty
  refine ⟨n + 1, fun m hm j hj => ?_⟩
  have h : pt m j = pt n i := hj
  have he : m = n := Option.some.inj (congrArg (fun x : X => Option.map Sigma.fst x) h)
  omega

theorem cases_X (x : X) : x = star ∨ ∃ n i, x = pt n i := by
  change Option (Σ n : ℕ, ULift (Fin (n + 1))) at x
  cases x with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a.1, a.2.down, rfl⟩

instance : T1Space X where
  t1 x := by
    rcases cases_X x with rfl | ⟨n, i, rfl⟩
    · exact isClosed_of_star (mem_singleton _)
    · exact isClosed_pt n i

instance : CompletelyRegularSpace X where
  completely_regular x K hK hx := by
    have H : ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ K ⊆ Uᶜ := by
      rcases cases_X x with rfl | ⟨n, i, rfl⟩
      · exact ⟨Kᶜ, ⟨isClosed_of_star hx, hK.isOpen_compl⟩, hx,
          by simp⟩
      · refine ⟨{pt n i}, ⟨isClosed_pt n i, isOpen_pt n i⟩, mem_singleton _, ?_⟩
        intro y hy hy'
        exact hx ((mem_singleton_iff.mp hy') ▸ hy)
    obtain ⟨U, hU, hxu, hKU⟩ := H
    exact ⟨Uᶜ.indicator 1, hU.compl.continuous_indicator continuous_const,
      Set.indicator_of_notMem (show x ∉ Uᶜ by simpa using hxu) _,
      fun y hy => Set.indicator_of_mem (hKU hy) _⟩

instance : T35Space X := ⟨⟩

end OMA.BlockDensity

namespace OMA.BlockDensity

def level (x : X) : ℕ := (Option.map Sigma.fst x).getD 0

@[simp] theorem level_pt (n : ℕ) (i : Fin (n + 1)) : level (pt n i) = n := rfl

theorem pt_inj (n : ℕ) : Function.Injective (pt n) := by
  intro i j h
  apply Fin.ext
  have he := congrArg (fun x : X =>
    Option.map (fun p : Σ n : ℕ, ULift (Fin (n + 1)) => p.2.down.val) x) h
  exact Option.some.inj he

-- A choice of one point per occupied block gives a closed discrete subset.
noncomputable def pick (K : Set X) (n : ℕ) : Fin (n + 1) := by
  classical
  exact if h : ∃ i, pt n i ∈ K then Classical.choose h else 0

theorem pick_mem {K : Set X} {n : ℕ} (h : ∃ i, pt n i ∈ K) : pt n (pick K n) ∈ K := by
  classical
  simpa only [pick, dif_pos h] using Classical.choose_spec h

def sparse (K : Set X) : Set X :=
  {x | ∃ n, (∃ i, pt n i ∈ K) ∧ x = pt n (pick K n)}

theorem small_sparse (K : Set X) : Small (sparse K) := by
  classical
  have hb (n : ℕ) : mass (sparse K) n ≤ 1 / (n + 1 : ℝ) := by
    unfold mass avg
    apply div_le_div_of_nonneg_right _ (denom_pos n).le
    rw [Finset.sum_eq_single (pick K n)]
    · change indicator (sparse K) (pt n (pick K n)) ≤ 1
      by_cases h : pt n (pick K n) ∈ sparse K
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact zero_le_one
    · intro i _ hi
      apply indicator_of_notMem
      rintro ⟨m, _, he⟩
      have hmn : n = m := by simpa only [level_pt] using congrArg level he
      subst m
      exact hi (pt_inj n he)
    · simp
  rw [Small, tendsto_zero_iff (mass_nonneg (sparse K))]
  intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_zero_iff (fun n => by positivity) |>.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε
  exact ⟨N, fun n hn => (hb n).trans_lt (hN n hn)⟩

theorem compact_finite {K : Set X} (hK : IsCompact K) : K.Finite := by
  have hclosed : IsClosed (sparse K) := by
    rw [← isOpen_compl_iff]
    intro _
    simpa only [compl_compl] using small_sparse K
  have hsubset : sparse K ⊆ K := by
    rintro x ⟨n, hn, rfl⟩
    exact pick_mem hn
  have hdiscrete : IsDiscrete (sparse K) := by
    refine ⟨discreteTopology_iff_isOpen_singleton.mpr fun x => ?_⟩
    obtain ⟨n, _, hn⟩ := x.property
    have he : ({x} : Set (sparse K)) = Subtype.val ⁻¹' {pt n (pick K n)} := by
      ext y
      simp only [mem_singleton_iff, mem_preimage, ← hn, Subtype.ext_iff]
    rw [he]
    exact (isOpen_pt n _).preimage continuous_subtype_val
  have hfin : (level '' sparse K).Finite :=
    ((hK.of_isClosed_subset hclosed hsubset).finite hdiscrete).image level
  refine ((finite_singleton star).union (hfin.biUnion (fun n _ => finite_range (pt n)))).subset ?_
  intro x hx
  rcases cases_X x with rfl | ⟨n, i, rfl⟩
  · exact Or.inl (mem_singleton _)
  · right
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨?_, ⟨i, rfl⟩⟩⟩
    exact ⟨pt n (pick K n), ⟨n, ⟨i, hx⟩, rfl⟩, rfl⟩

end OMA.BlockDensity

namespace OMA.BlockDensity

universe u

noncomputable def clip (a b : ℝ) : ℝ := min (dist a b) 1

theorem clip_nonneg (a b : ℝ) : 0 ≤ clip a b :=
  le_min dist_nonneg zero_le_one

theorem clip_le_dist (a b : ℝ) : clip a b ≤ dist a b := min_le_left _ _

theorem clip_le_one (a b : ℝ) : clip a b ≤ 1 := min_le_right _ _

theorem clip_self (a : ℝ) : clip a a = 0 := by simp [clip]

theorem clip_comm (a b : ℝ) : clip a b = clip b a := by rw [clip, clip, dist_comm]

theorem clip_continuous {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => clip (f x) (g x)) :=
  (hf.dist hg).min continuous_const

theorem min_one_subadditive {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b + c) :
    min a 1 ≤ min b 1 + min c 1 := by
  by_cases h₁ : b ≤ 1
  · rw [min_eq_left h₁]
    by_cases h₂ : c ≤ 1
    · exact (min_le_left _ _).trans (by simpa only [min_eq_left h₂] using h)
    · rw [min_eq_right (le_of_not_ge h₂)]
      linarith [min_le_right a (1 : ℝ)]
  · rw [min_eq_right (le_of_not_ge h₁)]
    linarith [min_le_right a (1 : ℝ), le_min hc (zero_le_one : (0 : ℝ) ≤ 1)]

theorem clip_triangle (a b c : ℝ) : clip a c ≤ clip a b + clip b c :=
  min_one_subadditive dist_nonneg dist_nonneg (dist_triangle a b c)

noncomputable def blockDist (n : ℕ) (f g : X → ℝ) : ℝ :=
  avg n (fun i => clip (f (pt n i)) (g (pt n i)))

theorem block_nonneg (n : ℕ) (f g : X → ℝ) : 0 ≤ blockDist n f g :=
  avg_nonneg n fun _ => clip_nonneg _ _

theorem block_le_one (n : ℕ) (f g : X → ℝ) : blockDist n f g ≤ 1 := by
  rw [← avg_const n 1]
  exact avg_mono n fun _ => clip_le_one _ _

theorem block_self (n : ℕ) (f : X → ℝ) : blockDist n f f = 0 := by
  simp only [blockDist, clip_self, avg_const]

theorem block_comm (n : ℕ) (f g : X → ℝ) : blockDist n f g = blockDist n g f := by
  unfold blockDist
  congr 1
  funext i
  exact clip_comm _ _

theorem block_triangle (n : ℕ) (f g h : X → ℝ) :
    blockDist n f h ≤ blockDist n f g + blockDist n g h := by
  simp only [blockDist, ← avg_add]
  exact avg_mono n fun _ => clip_triangle _ _ _

-- Continuity at the distinguished point is equivalent to vanishing average deviation.
noncomputable def dev (f : X.{u} → ℝ) (n : ℕ) : ℝ :=
  blockDist n f (fun _ : X.{u} => f star)

theorem continuous_iff_dev {f : X → ℝ} :
    Continuous f ↔ Tendsto (dev f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff (a := dev f) (fun n => block_nonneg n _ _)]
  constructor
  · intro hf ε hε
    let B := Metric.ball (f star) (ε / 2)
    have hε₂ : 0 < ε / 2 := by positivity
    have hs : Small (f ⁻¹' B)ᶜ := (Metric.isOpen_ball.preimage hf) (Metric.mem_ball_self hε₂)
    obtain ⟨N, hN⟩ := (tendsto_zero_iff (mass_nonneg _)).mp hs (ε / 2) hε₂
    refine ⟨N, fun n hn => ?_⟩
    have hle : dev f n ≤ ε / 2 + mass (f ⁻¹' B)ᶜ n := by
      calc
        dev f n ≤ avg n (fun i => ε / 2 + indicator (f ⁻¹' B)ᶜ (pt n i)) := by
          apply avg_mono
          intro i
          by_cases hi : f (pt n i) ∈ B
          · have hb : dist (f (pt n i)) (f star) < ε / 2 := hi
            have hni : pt n i ∉ (f ⁻¹' B)ᶜ := fun h => h hi
            simpa only [indicator_of_notMem hni, add_zero] using
              (clip_le_dist (f (pt n i)) (f star)).trans hb.le
          · have hmi : pt n i ∈ (f ⁻¹' B)ᶜ := hi
            rw [indicator_of_mem hmi]
            linarith [clip_le_one (f (pt n i)) (f star)]
        _ = ε / 2 + mass (f ⁻¹' B)ᶜ n := by rw [avg_add, avg_const, mass]
    linarith [hN n hn]
  · intro hf
    rw [continuous_def]
    intro s hs hstar
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hs (f star) hstar
    let δ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    rw [Small, tendsto_zero_iff (mass_nonneg _)]
    intro e he
    obtain ⟨N, hN⟩ := hf (δ * e) (mul_pos hδ he)
    refine ⟨N, fun n hn => ?_⟩
    have hle : δ * mass (f ⁻¹' s)ᶜ n ≤ dev f n := by
      simp only [mass, ← avg_mul, dev, blockDist]
      apply avg_mono
      intro i
      by_cases hi : pt n i ∈ (f ⁻¹' s)ᶜ
      · rw [indicator_of_mem hi, mul_one]
        exact min_le_min (le_of_not_gt (fun h => hi (hb h))) le_rfl
      · simpa only [indicator_of_notMem hi, mul_zero] using clip_nonneg (f (pt n i)) (f star)
    by_contra! hge
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hge hδ.le).trans hle)) (hN n hn)

end OMA.BlockDensity

namespace OMA.BlockDensity

-- The finer metric controls the distinguished coordinate and all block averages.
noncomputable def rawDist (f g : X → ℝ) : ℝ :=
  max (dist (f star) (g star)) (sSup (range fun n => blockDist n f g))

theorem star_le_rawDist (f g : X → ℝ) : dist (f star) (g star) ≤ rawDist f g :=
  le_max_left _ _

theorem block_le_rawDist (n : ℕ) (f g : X → ℝ) : blockDist n f g ≤ rawDist f g := by
  have hb : BddAbove (range fun m => blockDist m f g) :=
    ⟨1, fun _ ⟨m, hm⟩ => hm ▸ block_le_one m f g⟩
  exact (le_csSup hb (mem_range_self n)).trans (le_max_right _ _)

theorem rawDist_le {f g : X → ℝ} {a : ℝ}
    (hs : dist (f star) (g star) ≤ a) (hb : ∀ n, blockDist n f g ≤ a) :
    rawDist f g ≤ a :=
  max_le hs (csSup_le (range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hb n))

theorem rawDist_self (f : X → ℝ) : rawDist f f = 0 := by
  apply le_antisymm (rawDist_le (le_of_eq (dist_self _)) fun n => (block_self n f).le)
  exact dist_nonneg.trans (star_le_rawDist f f)

theorem rawDist_comm (f g : X → ℝ) : rawDist f g = rawDist g f := by
  unfold rawDist
  rw [dist_comm (f star) (g star)]
  have he : (fun n => blockDist n f g) = (fun n => blockDist n g f) := funext fun n => block_comm n f g
  rw [he]

theorem rawDist_triangle (f g h : X → ℝ) : rawDist f h ≤ rawDist f g + rawDist g h := by
  apply rawDist_le
  · exact (dist_triangle _ _ _).trans (add_le_add (star_le_rawDist f g) (star_le_rawDist g h))
  · intro n
    exact (block_triangle n f g h).trans (add_le_add (block_le_rawDist n f g) (block_le_rawDist n g h))

theorem coordinate_clip_le (n : ℕ) (i : Fin (n + 1)) (f g : X → ℝ) :
    clip (f (pt n i)) (g (pt n i)) ≤ rawDist f g * (n + 1 : ℝ) := by
  have hs : clip (f (pt n i)) (g (pt n i)) ≤ ∑ j : Fin (n + 1), clip (f (pt n j)) (g (pt n j)) :=
    Finset.single_le_sum (fun j _ => clip_nonneg (f (pt n j)) (g (pt n j))) (Finset.mem_univ i)
  exact hs.trans ((div_le_iff₀ (denom_pos n)).mp (block_le_rawDist n f g))

theorem coordinate_control (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : X → ℝ, rawDist f g < δ → dist (f x) (g x) < ε := by
  rcases cases_X x with rfl | ⟨n, i, rfl⟩
  · exact ⟨ε, hε, fun f g h => (star_le_rawDist f g).trans_lt h⟩
  · refine ⟨min ε 1 / (n + 1 : ℝ), div_pos (lt_min hε zero_lt_one) (denom_pos n), ?_⟩
    intro f g h
    have hc := (coordinate_clip_le n i f g).trans_lt ((lt_div_iff₀ (denom_pos n)).mp h)
    unfold clip at hc
    by_contra! hge
    exact (not_lt_of_ge (min_le_min hge le_rfl)) hc

def FineMap := C(X, ℝ)

instance : FunLike FineMap X ℝ := inferInstanceAs (FunLike C(X, ℝ) X ℝ)

instance : AddCommGroup FineMap := inferInstanceAs (AddCommGroup C(X, ℝ))

noncomputable instance finerMetric : MetricSpace FineMap where
  dist f g := rawDist f g
  dist_self f := rawDist_self f
  dist_comm f g := rawDist_comm f g
  dist_triangle f g h := rawDist_triangle f g h
  eq_of_dist_eq_zero := by
    intro f g h
    apply DFunLike.ext
    intro x
    apply dist_eq_zero.mp
    by_contra! hn
    have hd : 0 < dist (f x) (g x) := lt_of_le_of_ne dist_nonneg (Ne.symm hn)
    obtain ⟨δ, hδ, hc⟩ := coordinate_control x _ hd
    exact (lt_irrefl _) (hc f g (h.trans_lt hδ))

noncomputable abbrev finer : TopologicalSpace C(X, ℝ) :=
  finerMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem finer_eval (x : X) : Continuous (fun f : FineMap => f x) := by
  refine Metric.continuous_iff.mpr fun b ε hε => ?_
  obtain ⟨δ, hδ, hc⟩ := coordinate_control x ε hε
  exact ⟨δ, hδ, fun a h => hc a b h⟩

theorem finer_le : finer ≤ (ContinuousMap.compactOpen : TopologicalSpace C(X, ℝ)) := by
  rw [ContinuousMap.compactOpen_eq]
  apply le_generateFrom
  rintro s ⟨K, hK, U, hU, rfl⟩
  change IsOpen (X := FineMap) {f | MapsTo f K U}
  have he : {f : FineMap | MapsTo f K U} = ⋂ x ∈ K, (fun f : FineMap => f x) ⁻¹' U := by
    ext f
    simp [MapsTo]
  rw [he]
  exact (compact_finite hK).isOpen_biInter fun x _ => hU.preimage (finer_eval x)

theorem rawDist_add (f g h k : X → ℝ) : rawDist (f + g) (h + k) ≤ rawDist f h + rawDist g k := by
  apply rawDist_le
  · exact (dist_add_add_le _ _ _ _).trans (add_le_add (star_le_rawDist f h) (star_le_rawDist g k))
  · intro n
    refine le_trans ?_ (add_le_add (block_le_rawDist n f h) (block_le_rawDist n g k))
    simp only [blockDist, ← avg_add, Pi.add_apply]
    exact avg_mono n fun _ => min_one_subadditive dist_nonneg dist_nonneg (dist_add_add_le _ _ _ _)

theorem rawDist_neg (f g : X → ℝ) : rawDist (-f) (-g) = rawDist f g := by
  simp only [rawDist, blockDist, clip, Pi.neg_apply, dist_neg_neg]

theorem finer_group : IsTopologicalAddGroup FineMap := by
  have ha : Continuous (fun p : FineMap × FineMap => p.1 + p.2) := by
    refine (Metric.uniformContinuous_iff.mpr ?_).continuous
    intro ε hε
    refine ⟨ε / 2, by positivity, ?_⟩
    intro a b hab
    rw [Prod.dist_eq, max_lt_iff] at hab
    change rawDist ((a.1 : X → ℝ) + (a.2 : X → ℝ)) ((b.1 : X → ℝ) + (b.2 : X → ℝ)) < ε
    have h₁ : rawDist a.1 b.1 < ε / 2 := hab.1
    have h₂ : rawDist a.2 b.2 < ε / 2 := hab.2
    exact (rawDist_add ..).trans_lt (by linarith)
  have hn : Continuous (fun f : FineMap => -f) := by
    refine (Metric.uniformContinuous_iff.mpr ?_).continuous
    intro ε hε
    refine ⟨ε, hε, fun {a b} h => ?_⟩
    change rawDist (-(a : X → ℝ)) (-(b : X → ℝ)) < ε
    rwa [rawDist_neg]
  exact { toContinuousAdd := ⟨ha⟩, toContinuousNeg := ⟨hn⟩ }

theorem continuous_avg {Z : Type*} [TopologicalSpace Z] (n : ℕ)
    {f : Fin (n + 1) → Z → ℝ} (h : ∀ i, Continuous (f i)) :
    Continuous (fun z => avg n (fun i => f i z)) :=
  (continuous_finsetSum _ (fun i _ => h i)).div_const _

theorem continuous_block_right (n : ℕ) (f : X → ℝ) : Continuous (blockDist n f) :=
  continuous_avg n (fun _ => clip_continuous continuous_const (continuous_apply _))

theorem dev_le (n : ℕ) (f g : X → ℝ) : dev f n ≤ dev g n + 2 * rawDist f g := by
  have ha := block_triangle n f g (fun _ => f star)
  have hb := block_triangle n g (fun _ => g star) (fun _ => f star)
  have hc : blockDist n (fun _ => g star) (fun _ => f star) ≤ rawDist f g := by
    rw [blockDist, avg_const, clip_comm (g star) (f star)]
    exact (min_le_left _ _).trans (star_le_rawDist f g)
  unfold dev
  linarith [block_le_rawDist n f g]

end OMA.BlockDensity

namespace OMA.BlockDensity

-- Pass the common Cauchy bound to each block of the coordinatewise limit.
theorem finer_complete : CompleteSpace FineMap := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc := Metric.cauchySeq_iff.mp hu
  have hx (x : X) : ∃ a : ℝ, Tendsto (fun m => u m x) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hcontrol⟩ := coordinate_control x ε hε
    obtain ⟨N, hN⟩ := hc δ hδ
    exact ⟨N, fun m hm k hk => hcontrol (u m) (u k) (hN m hm k hk)⟩
  choose f hf using hx
  have hfraw (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, rawDist (u m) f ≤ ε := by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm => rawDist_le ?_ (fun n => ?_)⟩
    · refine le_of_tendsto ((continuous_const.dist continuous_id).tendsto (f star) |>.comp (hf star)) ?_
      exact eventually_atTop.2 ⟨N, fun k hk =>
        (star_le_rawDist (u m) (u k)).trans (hN m hm k hk).le⟩
    · have hlim := ((continuous_block_right n (u m)).tendsto f).comp (tendsto_pi_nhds.mpr hf)
      refine le_of_tendsto hlim ?_
      exact eventually_atTop.2 ⟨N, fun k hk =>
        (block_le_rawDist n (u m) (u k)).trans (hN m hm k hk).le⟩
  have hfc : Continuous f := by
    apply continuous_iff_dev.mpr
    rw [tendsto_zero_iff (a := dev f) (fun n => block_nonneg n _ _)]
    intro ε hε
    obtain ⟨M, hM⟩ := hfraw (ε / 4) (by positivity)
    have hcontu := continuous_iff_dev.mp (show C(X, ℝ) from u M).continuous
    obtain ⟨N, hN⟩ := (tendsto_zero_iff (a := dev (u M))
      (fun n => block_nonneg n _ _)).mp hcontu (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hh := dev_le n f (u M)
    rw [rawDist_comm f (u M)] at hh
    linarith [hM M le_rfl, hN n hn]
  refine ⟨(show C(X, ℝ) from ⟨f, hfc⟩), Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hfraw (ε / 2) (by positivity)
  exact ⟨N, fun m hm => (hN m hm).trans_lt (by linarith)⟩

abbrev Approx := Σ N : ℕ, ℚ × ((n : Fin N) → Fin (n.val + 1) → ℚ)

noncomputable def approxFun (a : Approx) : X → ℝ
  | none => a.2.1
  | some ⟨n, i⟩ => if h : n < a.1 then (a.2.2 ⟨n, h⟩ i.down : ℝ) else a.2.1

theorem approx_star (a : Approx) : approxFun a star = (a.2.1 : ℝ) := rfl

theorem approx_pt (a : Approx) (n : ℕ) (i : Fin (n + 1)) :
    approxFun a (pt n i) = if h : n < a.1 then (a.2.2 ⟨n, h⟩ i : ℝ) else a.2.1 := rfl

noncomputable def approx (a : Approx) : FineMap := show C(X, ℝ) from ⟨approxFun a, by
  apply continuous_iff_dev.mpr
  rw [tendsto_zero_iff (a := dev (approxFun a)) (fun n => block_nonneg n _ _)]
  intro ε hε
  refine ⟨a.1, fun n hn => ?_⟩
  simpa only [dev, blockDist, approx_star, approx_pt, dif_neg (not_lt_of_ge hn), clip_self, avg_const]
    using hε⟩

theorem finer_separable : TopologicalSpace.SeparableSpace FineMap := by
  refine ⟨⟨range approx, countable_range approx, Metric.dense_iff.mpr ?_⟩⟩
  intro f ε hε
  have hε₄ : 0 < ε / 4 := by positivity
  have hq (x : X) : ∃ q : ℚ, dist (q : ℝ) (f x) < ε / 4 := by
    obtain ⟨y, hy, q, rfl⟩ := Metric.dense_iff.mp (Rat.denseRange_cast (𝕜 := ℝ)) (f x) _ hε₄
    exact ⟨q, hy⟩
  choose q hq using hq
  obtain ⟨N, hN⟩ := (tendsto_zero_iff (a := dev f) (fun n => block_nonneg n _ _)).mp
    (continuous_iff_dev.mp (show C(X, ℝ) from f).continuous) _ hε₄
  let a : Approx := ⟨N, q star, fun n i => q (pt n i)⟩
  refine ⟨approx a, ?_, mem_range_self a⟩
  change rawDist (approxFun a) f < ε
  refine (rawDist_le (a := ε / 2) ?_ (fun n => ?_)).trans_lt (by linarith)
  · change dist (q star : ℝ) (f star) ≤ ε / 2
    linarith [hq star]
  · have hb (i : Fin (n + 1)) : clip (q (pt n i)) (f (pt n i)) ≤ ε / 4 :=
      (min_le_left _ _).trans (hq _).le
    by_cases hn : n < N
    · refine (show blockDist n (approxFun a) f ≤ ε / 4 from ?_).trans (by linarith)
      rw [← avg_const n (ε / 4)]
      apply avg_mono
      intro i
      simpa only [approx_pt, a, dif_pos hn] using hb i
    · have hconst : blockDist n (approxFun a) (fun _ => f star) ≤ ε / 4 := by
        rw [← avg_const n (ε / 4)]
        apply avg_mono
        intro i
        simpa only [approx_pt, a, dif_neg hn] using (clip_le_dist _ _).trans (hq star).le
      have hd : blockDist n (fun _ => f star) f < ε / 4 := by
        rw [block_comm]
        exact hN n (le_of_not_gt hn)
      linarith [block_triangle n (approxFun a) (fun _ => f star) f]

theorem finer_polish : PolishSpace FineMap := by
  have hcomplete : CompleteSpace FineMap := finer_complete
  have hsep : TopologicalSpace.SeparableSpace FineMap := finer_separable
  exact inferInstance

end OMA.BlockDensity

namespace OMA.BlockDensity

-- A spike in one block converges away in the compact-open topology as its block moves out.
noncomputable def spikeFun (f : C(X, ℝ)) (m : ℕ) : X → ℝ
  | none => f star
  | some ⟨n, i⟩ => if n = m then f star + 1 else f (pt n i.down)

theorem spike_star (f : C(X, ℝ)) (m : ℕ) : spikeFun f m star = f star := rfl

theorem spike_pt (f : C(X, ℝ)) (m n : ℕ) (i : Fin (n + 1)) :
    spikeFun f m (pt n i) = if n = m then f star + 1 else f (pt n i) := rfl

noncomputable def spike (f : C(X, ℝ)) (m : ℕ) : C(X, ℝ) := ⟨spikeFun f m, by
  apply continuous_iff_dev.mpr
  have hf := continuous_iff_dev.mp f.continuous
  rw [tendsto_zero_iff (a := dev (spikeFun f m)) (fun n => block_nonneg n _ _)]
  intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_zero_iff (a := dev f) (fun n => block_nonneg n _ _)).mp hf ε hε
  refine ⟨max N (m + 1), fun n hn => ?_⟩
  have hnm : n ≠ m := by have := le_trans (le_max_right N (m + 1)) hn; omega
  simpa only [dev, blockDist, spike_star, spike_pt, if_neg hnm] using
    hN n (le_trans (le_max_left _ _) hn)⟩

theorem dev_spike (f : C(X, ℝ)) (m : ℕ) : dev (spike f m) m = 1 := by
  have hd : dist (f star + 1) (f star) = 1 := by
    rw [Real.dist_eq, show f star + 1 - f star = 1 by ring, abs_one]
  change dev (spikeFun f m) m = 1
  have hh (i : Fin (m + 1)) : spikeFun f m (pt m i) = f star + 1 := by
    rw [spike_pt, if_pos rfl]
  calc
    dev (spikeFun f m) m = avg m (fun _ => (1 : ℝ)) := by
      unfold dev blockDist
      congr 1
      funext i
      rw [hh i, spike_star, clip, hd, min_self]
    _ = 1 := avg_const m 1

theorem tendsto_spike (f : C(X, ℝ)) : Tendsto (spike f) atTop (𝓝 f) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  obtain ⟨M, hM⟩ := ((compact_finite hK).image level).bddAbove
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine eventually_atTop.2 ⟨M + 1, fun m hm x hx => ?_⟩
  have hl : level x ≤ M := hM (mem_image_of_mem level hx)
  change dist (f x) (spikeFun f m x) < ε
  rcases cases_X x with rfl | ⟨n, i, rfl⟩
  · simpa only [spike_star, dist_self] using hε
  · rw [level_pt] at hl
    have hnm : n ≠ m := by omega
    simpa only [spike_pt, if_neg hnm, dist_self] using hε

def closedCut (M : ℕ) : Set C(X, ℝ) :=
  {f | ∀ n ≥ M, dev f n ≤ 1 / 2}

theorem continuous_dev (n : ℕ) : Continuous (fun f : C(X, ℝ) => dev f n) :=
  continuous_avg n fun i => clip_continuous (continuous_eval_const (pt n i)) (continuous_eval_const star)

theorem isClosed_cut (M : ℕ) : IsClosed (closedCut M) := by
  have he : closedCut M = ⋂ n ∈ {n : ℕ | M ≤ n}, {f : C(X, ℝ) | dev f n ≤ 1 / 2} := by
    ext f
    simp [closedCut]
  rw [he]
  exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le (continuous_dev n) continuous_const

theorem interior_cut_empty (M : ℕ) : ¬ (interior (closedCut M)).Nonempty := by
  rintro ⟨f, hf⟩
  have hmem : ∀ᶠ m in atTop, spike f m ∈ closedCut M :=
    (tendsto_spike f).eventually (mem_interior_iff_mem_nhds.mp hf)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
  have h := hN (max M N) (le_max_right _ _) (max M N) (le_max_left _ _)
  rw [dev_spike] at h
  norm_num at h

theorem not_polish : ¬ PolishSpace C(X, ℝ) := by
  intro hp
  have hpolish : PolishSpace C(X, ℝ) := hp
  have hcover : ⋃ M, closedCut M = univ := by
    refine eq_univ_of_forall fun f => ?_
    have hf := continuous_iff_dev.mp f.continuous
    obtain ⟨M, hM⟩ := (tendsto_zero_iff (a := dev f) (fun n => block_nonneg n _ _)).mp hf (1 / 2) (by norm_num)
    exact mem_iUnion.mpr ⟨M, fun n hn => (hM n hn).le⟩
  obtain ⟨M, hM⟩ := nonempty_interior_of_iUnion_of_closed isClosed_cut hcover
  exact interior_cut_empty M hM

end OMA.BlockDensity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310647.main) := by
  intro h
  open OMA.BlockDensity in
  exact not_polish (h X ⟨finer, finer_le, finer_group, finer_polish⟩)
