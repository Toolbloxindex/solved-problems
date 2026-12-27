module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace PosetNeighbors0311

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Pointwise

/-!
## Part 1: 1D Brunn-Minkowski and Multivariate Prekopa-Leindler
-/

/-- 1D compact Brunn-Minkowski inequality for nonempty compact sets in `ℝ`. -/
theorem brunn_minkowski_1d_compact {K L C : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hL : IsCompact L) (hLne : L.Nonempty)
    (hsub : ∀ x ∈ K, ∀ y ∈ L, x + y ∈ C) :
    volume K + volume L ≤ volume C := by
  obtain ⟨a, haK, haMax⟩ := hK.exists_isMaxOn hKne continuous_id.continuousOn
  obtain ⟨b, hbL, hbMin⟩ := hL.exists_isMinOn hLne continuous_id.continuousOn
  let K' : Set ℝ := (fun x => x + b) '' K
  let L' : Set ℝ := (fun y => a + y) '' L
  have hK'meas : MeasurableSet K' := (hK.image (continuous_id.add continuous_const)).measurableSet
  have hL'meas : MeasurableSet L' := (hL.image (continuous_const.add continuous_id)).measurableSet
  have hK'sub : K' ⊆ C := by
    rintro z ⟨x, hx, rfl⟩
    exact hsub x hx b hbL
  have hL'sub : L' ⊆ C := by
    rintro z ⟨y, hy, rfl⟩
    exact hsub a haK y hy
  have hinter : K' ∩ L' ⊆ {a + b} := by
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyz⟩⟩
    have hxa : x ≤ a := haMax hx
    have hby : b ≤ y := hbMin hy
    have hEq : x + b = a + b := by linarith
    exact mem_singleton_iff.mpr hEq
  have hvolK' : volume K' = volume K := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) b
    have hpre : (fun x => x + b) ⁻¹' K' = K := by
      ext x
      simp [K']
    rw [← hmp.measure_preimage hK'meas.nullMeasurableSet, hpre]
  have hvolL' : volume L' = volume L := by
    have hmp := measurePreserving_add_left (volume : Measure ℝ) a
    have hpre : (fun y => a + y) ⁻¹' L' = L := by
      ext y
      simp [L']
    rw [← hmp.measure_preimage hL'meas.nullMeasurableSet, hpre]
  have hvolInter : volume (K' ∩ L') = 0 :=
    le_antisymm ((measure_mono hinter).trans (by simp)) zero_le
  calc
    volume K + volume L = volume K' + volume L' := by rw [hvolK', hvolL']
    _ = volume (K' ∪ L') + volume (K' ∩ L') := (measure_union_add_inter K' hL'meas).symm
    _ = volume (K' ∪ L') := by rw [hvolInter, add_zero]
    _ ≤ volume C := measure_mono (union_subset hK'sub hL'sub)

/-- 1D measurable Brunn-Minkowski inequality for nonempty measurable sets in `ℝ`. -/
theorem brunn_minkowski_1d {A B C : Set ℝ}
    (hA : MeasurableSet A) (hAne : A.Nonempty)
    (hB : MeasurableSet B) (hBne : B.Nonempty)
    (hsub : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) :
    volume A + volume B ≤ volume C := by
  by_cases hAtop : volume A = ⊤
  · obtain ⟨b, hbB⟩ := hBne
    have hmp := measurePreserving_add_right (volume : Measure ℝ) b
    let A' : Set ℝ := (fun x => x + b) '' A
    have hA'meas : MeasurableSet A' := by
      have heq : A' = (fun z => z - b) ⁻¹' A := by
        ext z
        simp only [A', mem_image, mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
        · intro hz
          exact ⟨z - b, hz, sub_add_cancel z b⟩
      rw [heq]
      exact hA.preimage (measurable_id.sub measurable_const)
    have hA'sub : A' ⊆ C := by
      rintro z ⟨x, hx, rfl⟩
      exact hsub x hx b hbB
    have hvolA' : volume A' = volume A := by
      have hpre : (fun x => x + b) ⁻¹' A' = A := by
        ext x
        simp [A']
      rw [← hmp.measure_preimage hA'meas.nullMeasurableSet, hpre]
    have hCtop : volume C = ⊤ :=
      top_unique (by rw [← hAtop, ← hvolA']; exact measure_mono hA'sub)
    rw [hCtop]
    exact le_top
  by_cases hBtop : volume B = ⊤
  · obtain ⟨a, haA⟩ := hAne
    have hmp := measurePreserving_add_left (volume : Measure ℝ) a
    let B' : Set ℝ := (fun y => a + y) '' B
    have hB'meas : MeasurableSet B' := by
      have heq : B' = (fun z => z - a) ⁻¹' B := by
        ext z
        simp only [B', mem_image, mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hz
          exact ⟨z - a, hz, add_sub_cancel a z⟩
      rw [heq]
      exact hB.preimage (measurable_id.sub measurable_const)
    have hB'sub : B' ⊆ C := by
      rintro z ⟨y, hy, rfl⟩
      exact hsub a haA y hy
    have hvolB' : volume B' = volume B := by
      have hpre : (fun y => a + y) ⁻¹' B' = B := by
        ext y
        simp [B']
      rw [← hmp.measure_preimage hB'meas.nullMeasurableSet, hpre]
    have hCtop : volume C = ⊤ :=
      top_unique (by rw [← hBtop, ← hvolB']; exact measure_mono hB'sub)
    rw [hCtop]
    exact le_top
  -- Both `volume A` and `volume B` are finite: use inner regularity on compacts.
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by
    have : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
    exact ENNReal.div_ne_zero.mpr ⟨this, by norm_num⟩
  obtain ⟨K₀, hK₀sub, hK₀comp, hK₀lt⟩ := hA.exists_isCompact_lt_add hAtop hε2
  obtain ⟨L₀, hL₀sub, hL₀comp, hL₀lt⟩ := hB.exists_isCompact_lt_add hBtop hε2
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  let K : Set ℝ := K₀ ∪ {a₀}
  let L : Set ℝ := L₀ ∪ {b₀}
  have hKcomp : IsCompact K := hK₀comp.union isCompact_singleton
  have hLcomp : IsCompact L := hL₀comp.union isCompact_singleton
  have hKne : K.Nonempty := ⟨a₀, Or.inr rfl⟩
  have hLne : L.Nonempty := ⟨b₀, Or.inr rfl⟩
  have hKsub : K ⊆ A := union_subset hK₀sub (singleton_subset_iff.mpr ha₀)
  have hLsub : L ⊆ B := union_subset hL₀sub (singleton_subset_iff.mpr hb₀)
  have hBM : volume K + volume L ≤ volume C :=
    brunn_minkowski_1d_compact hKcomp hKne hLcomp hLne fun x hx y hy =>
      hsub x (hKsub hx) y (hLsub hy)
  have hA_le : volume A ≤ volume K + (ε : ℝ≥0∞) / 2 :=
    (le_of_lt hK₀lt).trans (add_le_add (measure_mono subset_union_left) le_rfl)
  have hB_le : volume B ≤ volume L + (ε : ℝ≥0∞) / 2 :=
    (le_of_lt hL₀lt).trans (add_le_add (measure_mono subset_union_left) le_rfl)
  calc
    volume A + volume B
        ≤ (volume K + (ε : ℝ≥0∞) / 2) + (volume L + (ε : ℝ≥0∞) / 2) :=
          add_le_add hA_le hB_le
    _ = (volume K + volume L) + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = (volume K + volume L) + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
    _ ≤ volume C + (ε : ℝ≥0∞) := add_le_add hBM le_rfl

/-- Layer-cake identity on `(0, 1)` for a measurable function bounded by `1`. -/
private lemma lintegral_eq_lintegral_Ioo_one {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∫⁻ x, φ x ∂volume = ∫⁻ t in Ioo (0 : ℝ) 1, volume {x : ℝ | ENNReal.ofReal t < φ x} := by
  have hφ_eq : ∀ x, φ x = ENNReal.ofReal (φ x).toReal := fun x =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ1 x))).symm
  have hlc := lintegral_eq_lintegral_meas_lt (volume : Measure ℝ)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hφ.ennreal_toReal.aemeasurable
  have h1 : ∫⁻ x, φ x ∂volume = ∫⁻ t in Ioi (0 : ℝ), volume {x : ℝ | t < (φ x).toReal} := by
    conv_lhs =>
      arg 2
      ext x
      rw [hφ_eq x]
    exact hlc
  rw [h1]
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), volume {x : ℝ | t < (φ x).toReal} =
      ∫⁻ t in Ioo (0 : ℝ) 1, volume {x : ℝ | t < (φ x).toReal} := by
    have hIoi : Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) := by
      ext t
      simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · intro ht
        by_cases ht1 : t < 1
        · exact Or.inl ⟨ht, ht1⟩
        · exact Or.inr (le_of_not_gt ht1)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · linarith
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici (1 : ℝ)) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht2 ht1.2
    rw [hIoi, lintegral_union measurableSet_Ici hdisj]
    have hzero : ∫⁻ t in Ici (1 : ℝ), volume {x : ℝ | t < (φ x).toReal} = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ici fun t ht => ?_
      have hempty : {x : ℝ | t < (φ x).toReal} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have hle1 : (φ x).toReal ≤ 1 := by
          have := ENNReal.toReal_mono ENNReal.one_ne_top (hφ1 x)
          simpa using this
        exact hle1.trans ht
      rw [hempty, measure_empty]
      rfl
    rw [hzero, add_zero]
  rw [hsplit]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  have hne : φ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hφ1 x)
  rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht.1) hne]

/-- 1D Prekopa-Leindler for bounded measurable functions `f, g : ℝ → ℝ≥0∞`. -/
private lemma prekopa_leindler_1d_bounded {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f g h : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfM : ∀ x, f x ≤ M) (hgM : ∀ y, g y ≤ M)
    (hfg : ∀ x y : ℝ, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    (∫⁻ x, f x ∂volume) ^ (1 - θ) * (∫⁻ y, g y ∂volume) ^ θ ≤ ∫⁻ z, h z ∂volume := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let A : ℝ≥0∞ := ⨆ x, f x
  let B : ℝ≥0∞ := ⨆ y, g y
  have hAtop : A ≠ ⊤ := ne_top_of_le_ne_top hM (iSup_le hfM)
  have hBtop : B ≠ ⊤ := ne_top_of_le_ne_top hM (iSup_le hgM)
  by_cases hA0 : A = 0
  · have hf0 : ∀ x, f x = 0 := fun x => le_antisymm ((le_iSup f x).trans hA0.le) zero_le
    have hint : ∫⁻ x, f x ∂volume = 0 := by simp [hf0]
    rw [hint, ENNReal.zero_rpow_of_pos h1θ, zero_mul]
    exact zero_le
  by_cases hB0 : B = 0
  · have hg0 : ∀ y, g y = 0 := fun y => le_antisymm ((le_iSup g y).trans hB0.le) zero_le
    have hint : ∫⁻ y, g y ∂volume = 0 := by simp [hg0]
    rw [hint, ENNReal.zero_rpow_of_pos hθ0, mul_zero]
    exact zero_le
  let Cconst : ℝ≥0∞ := A ^ (1 - θ) * B ^ θ
  have hC0 : Cconst ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAtop).ne'
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBtop).ne'
  have hCtop : Cconst ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (le_of_lt h1θ) hAtop
    · exact ENNReal.rpow_ne_top_of_nonneg (le_of_lt hθ0) hBtop
  let f₁ : ℝ → ℝ≥0∞ := fun x => f x / A
  let g₁ : ℝ → ℝ≥0∞ := fun y => g y / B
  let h₁ : ℝ → ℝ≥0∞ := fun z => h z / Cconst
  have hf₁m : Measurable f₁ := hf.div_const A
  have hg₁m : Measurable g₁ := hg.div_const B
  have hh₁m : Measurable h₁ := hh.div_const Cconst
  have hf₁le : ∀ x, f₁ x ≤ 1 := fun x => ENNReal.div_le_of_le_mul (by simpa using le_iSup f x)
  have hg₁le : ∀ y, g₁ y ≤ 1 := fun y => ENNReal.div_le_of_le_mul (by simpa using le_iSup g y)
  have hfg₁ : ∀ x y : ℝ, f₁ x ^ (1 - θ) * g₁ y ^ θ ≤ h₁ ((1 - θ) * x + θ * y) := by
    intro x y
    dsimp only [f₁, g₁, h₁, Cconst]
    rw [ENNReal.div_rpow_of_nonneg _ _ (le_of_lt h1θ),
      ENNReal.div_rpow_of_nonneg _ _ (le_of_lt hθ0)]
    have hmul_div :
        (f x ^ (1 - θ) / A ^ (1 - θ)) * (g y ^ θ / B ^ θ) =
        (f x ^ (1 - θ) * g y ^ θ) / (A ^ (1 - θ) * B ^ θ) := by
      simp only [div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAtop).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg (le_of_lt h1θ) hAtop))]
      ring
    rw [hmul_div]
    exact ENNReal.div_le_div_right (hfg x y) _
  -- Pointwise Brunn-Minkowski for every level `t ∈ (0, 1)`.
  have hlevel : ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - θ) * volume {x : ℝ | ENNReal.ofReal t < f₁ x} +
      ENNReal.ofReal θ * volume {y : ℝ | ENNReal.ofReal t < g₁ y} ≤
      volume {z : ℝ | ENNReal.ofReal t < h₁ z} := by
    intro t ht
    let Et : Set ℝ := {x : ℝ | ENNReal.ofReal t < f₁ x}
    let Ft : Set ℝ := {y : ℝ | ENNReal.ofReal t < g₁ y}
    let Ht : Set ℝ := {z : ℝ | ENNReal.ofReal t < h₁ z}
    have hEt_meas : MeasurableSet Et := measurableSet_lt measurable_const hf₁m
    have hFt_meas : MeasurableSet Ft := measurableSet_lt measurable_const hg₁m
    have hEt_ne : Et.Nonempty := by
      have hlt : ENNReal.ofReal t * A < A := by
        have ht1 : ENNReal.ofReal t < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht.2
        simpa [mul_comm] using ENNReal.mul_lt_mul_right hA0 hAtop ht1
      obtain ⟨x, hx⟩ := lt_iSup_iff.mp hlt
      refine ⟨x, ?_⟩
      change ENNReal.ofReal t < f x / A
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hA0) (Or.inl hAtop)]
    have hFt_ne : Ft.Nonempty := by
      have hlt : ENNReal.ofReal t * B < B := by
        have ht1 : ENNReal.ofReal t < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht.2
        simpa [mul_comm] using ENNReal.mul_lt_mul_right hB0 hBtop ht1
      obtain ⟨y, hy⟩ := lt_iSup_iff.mp hlt
      refine ⟨y, ?_⟩
      change ENNReal.ofReal t < g y / B
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hB0) (Or.inl hBtop)]
    let Et' : Set ℝ := (1 - θ) • Et
    let Ft' : Set ℝ := θ • Ft
    have hEt'_eq : Et' = (fun x => x / (1 - θ)) ⁻¹' Et := by
      ext z
      simp only [Et', mem_smul_set, smul_eq_mul, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [mul_div_cancel_left₀ _ h1θ.ne']
      · intro hz
        exact ⟨z / (1 - θ), hz, mul_div_cancel₀ z h1θ.ne'⟩
    have hFt'_eq : Ft' = (fun y => y / θ) ⁻¹' Ft := by
      ext z
      simp only [Ft', mem_smul_set, smul_eq_mul, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [mul_div_cancel_left₀ _ hθ0.ne']
      · intro hz
        exact ⟨z / θ, hz, mul_div_cancel₀ z hθ0.ne'⟩
    have hEt'_meas : MeasurableSet Et' := by
      rw [hEt'_eq]
      exact hEt_meas.preimage (measurable_id.div_const _)
    have hFt'_meas : MeasurableSet Ft' := by
      rw [hFt'_eq]
      exact hFt_meas.preimage (measurable_id.div_const _)
    have hEt'_ne : Et'.Nonempty := hEt_ne.smul_set
    have hFt'_ne : Ft'.Nonempty := hFt_ne.smul_set
    have hsub : ∀ u ∈ Et', ∀ v ∈ Ft', u + v ∈ Ht := by
      rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩
      simp only [smul_eq_mul, Ht, mem_ofPred_eq]
      have htpos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht.1
      have httop : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
      have h1 : ENNReal.ofReal t ^ (1 - θ) < f₁ x ^ (1 - θ) :=
        ENNReal.rpow_lt_rpow hx h1θ
      have h2 : ENNReal.ofReal t ^ θ < g₁ y ^ θ :=
        ENNReal.rpow_lt_rpow hy hθ0
      have hprod : ENNReal.ofReal t < f₁ x ^ (1 - θ) * g₁ y ^ θ := by
        calc
          ENNReal.ofReal t = ENNReal.ofReal t ^ ((1 - θ) + θ) := by
            rw [sub_add_cancel, ENNReal.rpow_one]
          _ = ENNReal.ofReal t ^ (1 - θ) * ENNReal.ofReal t ^ θ :=
            ENNReal.rpow_add _ _ htpos.ne' httop
          _ < f₁ x ^ (1 - θ) * g₁ y ^ θ := by
            have h1pos : 0 < ENNReal.ofReal t ^ (1 - θ) := ENNReal.rpow_pos htpos httop
            have h2pos : 0 < g₁ y ^ θ := (ENNReal.rpow_pos htpos httop).trans h2
            have h1top : ENNReal.ofReal t ^ (1 - θ) ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg (le_of_lt h1θ) httop
            have h2top : g₁ y ^ θ ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg (le_of_lt hθ0)
                (ne_top_of_le_ne_top ENNReal.one_ne_top (hg₁le y))
            calc
              ENNReal.ofReal t ^ (1 - θ) * ENNReal.ofReal t ^ θ
                  < ENNReal.ofReal t ^ (1 - θ) * g₁ y ^ θ :=
                    ENNReal.mul_lt_mul_right h1pos.ne' h1top h2
              _ < f₁ x ^ (1 - θ) * g₁ y ^ θ :=
                    ENNReal.mul_lt_mul_left h2pos.ne' h2top h1
      exact hprod.trans_le (hfg₁ x y)
    have hBM := brunn_minkowski_1d hEt'_meas hEt'_ne hFt'_meas hFt'_ne hsub
    have hvolEt' : volume Et' = ENNReal.ofReal (1 - θ) * volume Et := by
      have := Measure.addHaar_smul_of_nonneg (volume : Measure ℝ) (le_of_lt h1θ) Et
      simpa [Et'] using this
    have hvolFt' : volume Ft' = ENNReal.ofReal θ * volume Ft := by
      have := Measure.addHaar_smul_of_nonneg (volume : Measure ℝ) (le_of_lt hθ0) Ft
      simpa [Ft'] using this
    rwa [hvolEt', hvolFt'] at hBM
  -- Integrate the level inequality over `t ∈ (0, 1)`.
  have hint_ineq :
      ENNReal.ofReal (1 - θ) * (∫⁻ x, f₁ x ∂volume) +
      ENNReal.ofReal θ * (∫⁻ y, g₁ y ∂volume) ≤
      ∫⁻ z, h₁ z ∂volume := by
    rw [lintegral_eq_lintegral_Ioo_one hf₁m hf₁le, lintegral_eq_lintegral_Ioo_one hg₁m hg₁le]
    have hm1 : Measurable fun t : ℝ => volume {x : ℝ | ENNReal.ofReal t < f₁ x} := by
      refine Antitone.measurable fun t₁ t₂ ht => measure_mono fun x hx => ?_
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht) hx
    have hm2 : Measurable fun t : ℝ => volume {y : ℝ | ENNReal.ofReal t < g₁ y} := by
      refine Antitone.measurable fun t₁ t₂ ht => measure_mono fun y hy => ?_
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht) hy
    rw [← lintegral_const_mul _ hm1, ← lintegral_const_mul _ hm2,
      ← lintegral_add_left (hm1.const_mul _)]
    have hstep1 :
        ∫⁻ t in Ioo (0 : ℝ) 1,
          (ENNReal.ofReal (1 - θ) * volume {x : ℝ | ENNReal.ofReal t < f₁ x} +
           ENNReal.ofReal θ * volume {y : ℝ | ENNReal.ofReal t < g₁ y}) ≤
        ∫⁻ t in Ioo (0 : ℝ) 1, volume {z : ℝ | ENNReal.ofReal t < h₁ z} :=
      setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hlevel)
    have hstep2 :
        ∫⁻ t in Ioo (0 : ℝ) 1, volume {z : ℝ | ENNReal.ofReal t < h₁ z} ≤
        ∫⁻ z, h₁ z ∂volume := by
      let h₂ : ℝ → ℝ≥0∞ := fun z => min (h₁ z) 1
      have hh₂m : Measurable h₂ := hh₁m.min measurable_const
      have hh₂le : ∀ z, h₂ z ≤ 1 := fun z => min_le_right _ _
      have hcongr :
          ∫⁻ t in Ioo (0 : ℝ) 1, volume {z : ℝ | ENNReal.ofReal t < h₁ z} =
          ∫⁻ t in Ioo (0 : ℝ) 1, volume {z : ℝ | ENNReal.ofReal t < h₂ z} := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have ht1 : ENNReal.ofReal t < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht.2
        congr 1
        ext z
        simp only [mem_ofPred_eq, h₂, lt_min_iff, ht1, and_true]
      rw [hcongr, ← lintegral_eq_lintegral_Ioo_one hh₂m hh₂le]
      exact lintegral_mono fun z => min_le_left _ _
    exact hstep1.trans hstep2
  -- Apply weighted AM-GM in `ℝ≥0∞` and rescale back.
  let w₁ : ℝ≥0 := ⟨1 - θ, le_of_lt h1θ⟩
  let w₂ : ℝ≥0 := ⟨θ, le_of_lt hθ0⟩
  have hw : w₁ + w₂ = 1 := by
    apply NNReal.eq
    change (1 - θ) + θ = 1
    ring
  have hamgm :
      (∫⁻ x, f₁ x ∂volume) ^ (1 - θ) * (∫⁻ y, g₁ y ∂volume) ^ θ ≤
      ENNReal.ofReal (1 - θ) * (∫⁻ x, f₁ x ∂volume) +
      ENNReal.ofReal θ * (∫⁻ y, g₁ y ∂volume) := by
    have h := ENNReal.geom_mean_le_arith_mean2_weighted w₁ w₂
      (∫⁻ x, f₁ x ∂volume) (∫⁻ y, g₁ y ∂volume) hw
    have hw1 : (w₁ : ℝ≥0∞) = ENNReal.ofReal (1 - θ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt h1θ)]
      rfl
    have hw2 : (w₂ : ℝ≥0∞) = ENNReal.ofReal θ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt hθ0)]
      rfl
    have hw1r : (w₁ : ℝ) = 1 - θ := rfl
    have hw2r : (w₂ : ℝ) = θ := rfl
    rwa [hw1, hw2, hw1r, hw2r] at h
  have hnorm :
      (∫⁻ x, f₁ x ∂volume) ^ (1 - θ) * (∫⁻ y, g₁ y ∂volume) ^ θ ≤ ∫⁻ z, h₁ z ∂volume :=
    hamgm.trans hint_ineq
  have hf₁_int : ∫⁻ x, f₁ x ∂volume = (∫⁻ x, f x ∂volume) / A := by
    simp only [f₁, div_eq_mul_inv]
    rw [lintegral_mul_const _ hf]
  have hg₁_int : ∫⁻ y, g₁ y ∂volume = (∫⁻ y, g y ∂volume) / B := by
    simp only [g₁, div_eq_mul_inv]
    rw [lintegral_mul_const _ hg]
  have hh₁_int : ∫⁻ z, h₁ z ∂volume = (∫⁻ z, h z ∂volume) / Cconst := by
    simp only [h₁, div_eq_mul_inv]
    rw [lintegral_mul_const _ hh]
  rw [hf₁_int, hg₁_int, hh₁_int,
    ENNReal.div_rpow_of_nonneg _ _ (le_of_lt h1θ),
    ENNReal.div_rpow_of_nonneg _ _ (le_of_lt hθ0)] at hnorm
  have hlhs_div :
      ((∫⁻ x, f x ∂volume) ^ (1 - θ) / A ^ (1 - θ)) *
      ((∫⁻ y, g y ∂volume) ^ θ / B ^ θ) =
      ((∫⁻ x, f x ∂volume) ^ (1 - θ) * (∫⁻ y, g y ∂volume) ^ θ) / Cconst := by
    dsimp only [Cconst]
    simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAtop).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg (le_of_lt h1θ) hAtop))]
    ring
  rw [hlhs_div] at hnorm
  have hmul := mul_le_mul_left hnorm Cconst
  rwa [ENNReal.div_mul_cancel hC0 hCtop, ENNReal.div_mul_cancel hC0 hCtop] at hmul

/-- 1D Prekopa-Leindler inequality for arbitrary measurable functions `f, g, h : ℝ → ℝ≥0∞`. -/
theorem prekopa_leindler_1d {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfg : ∀ x y : ℝ, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    (∫⁻ x, f x ∂volume) ^ (1 - θ) * (∫⁻ y, g y ∂volume) ^ θ ≤ ∫⁻ z, h z ∂volume := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n x => min (f x) n
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n y => min (g y) n
  have hfn_m : ∀ n, Measurable (fn n) := fun n => hf.min measurable_const
  have hgn_m : ∀ n, Measurable (gn n) := fun n => hg.min measurable_const
  have hfn_mono : Monotone fn := fun m n hmn x => min_le_min_left _ (Nat.cast_le.mpr hmn)
  have hgn_mono : Monotone gn := fun m n hmn y => min_le_min_left _ (Nat.cast_le.mpr hmn)
  have hfn_sup : ∀ x, (⨆ n, fn n x) = f x := by
    intro x
    apply le_antisymm
    · exact iSup_le fun n => min_le_left _ _
    · by_cases htop : f x = ⊤
      · rw [htop]
        have hfn_eq : (fun n : ℕ => fn n x) = fun n : ℕ => (n : ℝ≥0∞) := by
          ext n; simp [fn, htop]
        rw [hfn_eq, ENNReal.iSup_natCast]
      · obtain ⟨n, hn⟩ := exists_nat_ge (f x).toReal
        have hfx_le : f x ≤ (n : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_le_ofReal hn).trans (by simp)
        exact le_iSup_of_le n (by simp [fn, min_eq_left hfx_le])
  have hgn_sup : ∀ y, (⨆ n, gn n y) = g y := by
    intro y
    apply le_antisymm
    · exact iSup_le fun n => min_le_left _ _
    · by_cases htop : g y = ⊤
      · rw [htop]
        have hgn_eq : (fun n : ℕ => gn n y) = fun n : ℕ => (n : ℝ≥0∞) := by
          ext n; simp [gn, htop]
        rw [hgn_eq, ENNReal.iSup_natCast]
      · obtain ⟨n, hn⟩ := exists_nat_ge (g y).toReal
        have hgy_le : g y ≤ (n : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_le_ofReal hn).trans (by simp)
        exact le_iSup_of_le n (by simp [gn, min_eq_left hgy_le])
  have hIf : ∫⁻ x, f x ∂volume = ⨆ n, ∫⁻ x, fn n x ∂volume := by
    rw [← lintegral_iSup hfn_m hfn_mono]
    congr 1
    ext x
    exact (hfn_sup x).symm
  have hIg : ∫⁻ y, g y ∂volume = ⨆ n, ∫⁻ y, gn n y ∂volume := by
    rw [← lintegral_iSup hgn_m hgn_mono]
    congr 1
    ext y
    exact (hgn_sup y).symm
  have hbound : ∀ m n : ℕ,
      (∫⁻ x, fn m x ∂volume) ^ (1 - θ) * (∫⁻ y, gn n y ∂volume) ^ θ ≤ ∫⁻ z, h z ∂volume := by
    intro m n
    let k := max m n
    have hmk : fn m ≤ fn k := hfn_mono (le_max_left m n)
    have hnk : gn n ≤ gn k := hgn_mono (le_max_right m n)
    have h1 := prekopa_leindler_1d_bounded hθ0 hθ1 (M := (k : ℝ≥0∞)) (ENNReal.natCast_ne_top k)
      (hfn_m k) (hgn_m k) hh (fun x => min_le_right _ _) (fun y => min_le_right _ _)
      (fun x y => (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) (le_of_lt h1θ))
        (ENNReal.rpow_le_rpow (min_le_left _ _) (le_of_lt hθ0))).trans (hfg x y))
    exact (mul_le_mul'
      (ENNReal.rpow_le_rpow (lintegral_mono hmk) (le_of_lt h1θ))
      (ENNReal.rpow_le_rpow (lintegral_mono hnk) (le_of_lt hθ0))).trans h1
  rw [hIf, hIg]
  have hcont1 : Continuous fun a : ℝ≥0∞ => a ^ (1 - θ) := ENNReal.continuous_rpow_const
  have hcont2 : Continuous fun b : ℝ≥0∞ => b ^ θ := ENNReal.continuous_rpow_const
  have hmono1 : Monotone fun a : ℝ≥0∞ => a ^ (1 - θ) := fun _ _ hab =>
    ENNReal.rpow_le_rpow hab (le_of_lt h1θ)
  have hmono2 : Monotone fun b : ℝ≥0∞ => b ^ θ := fun _ _ hab =>
    ENNReal.rpow_le_rpow hab (le_of_lt hθ0)
  rw [hmono1.map_iSup_of_continuousAt hcont1.continuousAt (by simp [ENNReal.zero_rpow_of_pos h1θ]),
    hmono2.map_iSup_of_continuousAt hcont2.continuousAt (by simp [ENNReal.zero_rpow_of_pos hθ0])]
  rw [ENNReal.iSup_mul]
  refine iSup_le fun m => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun n => hbound m n

/-- Multivariate Prekopa-Leindler inequality on `Fin m → ℝ`. -/
theorem prekopa_leindler_pi : ∀ {m : ℕ} {θ : ℝ}, 0 < θ → θ < 1 →
    ∀ {f g h : (Fin m → ℝ) → ℝ≥0∞},
      Measurable f → Measurable g → Measurable h →
      (∀ x y : Fin m → ℝ,
        f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) • x + θ • y)) →
      (∫⁻ x, f x ∂volume) ^ (1 - θ) * (∫⁻ y, g y ∂volume) ^ θ ≤ ∫⁻ z, h z ∂volume
  | 0, θ, _, _, f, g, h, _, _, _, hfg => by
      have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 :=
        Measure.volume_pi_eq_dirac 0
      rw [hvol, lintegral_dirac, lintegral_dirac, lintegral_dirac]
      simpa using hfg 0 0
  | m + 1, θ, hθ0, hθ1, f, g, h, hf, hg, hh, hfg => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      let F : ℝ → ℝ≥0∞ := fun s => ∫⁻ u : Fin m → ℝ, f (e.symm (s, u)) ∂volume
      let G : ℝ → ℝ≥0∞ := fun t => ∫⁻ v : Fin m → ℝ, g (e.symm (t, v)) ∂volume
      let H : ℝ → ℝ≥0∞ := fun r => ∫⁻ w : Fin m → ℝ, h (e.symm (r, w)) ∂volume
      have hfe : Measurable fun p : ℝ × (Fin m → ℝ) => f (e.symm p) := hf.comp e.symm.measurable
      have hge : Measurable fun p : ℝ × (Fin m → ℝ) => g (e.symm p) := hg.comp e.symm.measurable
      have hhe : Measurable fun p : ℝ × (Fin m → ℝ) => h (e.symm p) := hh.comp e.symm.measurable
      have hFm : Measurable F := hfe.lintegral_prod_right'
      have hGm : Measurable G := hge.lintegral_prod_right'
      have hHm : Measurable H := hhe.lintegral_prod_right'
      have hFint : ∫⁻ x, f x ∂volume = ∫⁻ s, F s ∂volume := by
        rw [← hmp.symm.lintegral_comp hf]
        exact lintegral_prod _ hfe.aemeasurable
      have hGint : ∫⁻ y, g y ∂volume = ∫⁻ t, G t ∂volume := by
        rw [← hmp.symm.lintegral_comp hg]
        exact lintegral_prod _ hge.aemeasurable
      have hHint : ∫⁻ z, h z ∂volume = ∫⁻ r, H r ∂volume := by
        rw [← hmp.symm.lintegral_comp hh]
        exact lintegral_prod _ hhe.aemeasurable
      have hFG : ∀ s t : ℝ, F s ^ (1 - θ) * G t ^ θ ≤ H ((1 - θ) * s + θ * t) := by
        intro s t
        refine prekopa_leindler_pi hθ0 hθ1
          (hfe.comp (measurable_const.prodMk measurable_id))
          (hge.comp (measurable_const.prodMk measurable_id))
          (hhe.comp (measurable_const.prodMk measurable_id)) ?_
        intro u v
        have hlin : (1 - θ) • e.symm (s, u) + θ • e.symm (t, v) =
            e.symm ((1 - θ) * s + θ * t, (1 - θ) • u + θ • v) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [e, MeasurableEquiv.piFinSuccAbove]
          · intro j
            simp [e, MeasurableEquiv.piFinSuccAbove]
        rw [← hlin]
        exact hfg (e.symm (s, u)) (e.symm (t, v))
      rw [hFint, hGint, hHint]
      exact prekopa_leindler_1d hθ0 hθ1 hFm hGm hHm hFG

/-- Multivariate Prekopa-Leindler inequality on `ι → ℝ` for any finite index type `ι`. -/
theorem prekopa_leindler_fintype {ι : Type*} [Fintype ι] {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f g h : (ι → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfg : ∀ x y : ι → ℝ,
      f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) • x + θ • y)) :
    (∫⁻ x, f x ∂volume) ^ (1 - θ) * (∫⁻ y, g y ∂volume) ^ θ ≤ ∫⁻ z, h z ∂volume := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ.symm
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) σ.symm
  have hf' : Measurable (f ∘ e) := hf.comp e.measurable
  have hg' : Measurable (g ∘ e) := hg.comp e.measurable
  have hh' : Measurable (h ∘ e) := hh.comp e.measurable
  have hInt_f : ∫⁻ x, f x ∂volume = ∫⁻ x, f (e x) ∂volume :=
    (hmp.lintegral_comp hf).symm
  have hInt_g : ∫⁻ y, g y ∂volume = ∫⁻ y, g (e y) ∂volume :=
    (hmp.lintegral_comp hg).symm
  have hInt_h : ∫⁻ z, h z ∂volume = ∫⁻ z, h (e z) ∂volume :=
    (hmp.lintegral_comp hh).symm
  rw [hInt_f, hInt_g, hInt_h]
  refine prekopa_leindler_pi hθ0 hθ1 hf' hg' hh' fun x y => ?_
  have hlin : (1 - θ) • e x + θ • e y = e ((1 - θ) • x + θ • y) := by
    ext i
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  simpa [Function.comp, hlin] using hfg (e x) (e y)

/-- Multiplicative Brunn-Minkowski inequality on `Fin m → ℝ` as a direct corollary of
Prekopa-Leindler. -/
theorem brunn_minkowski_pi {m : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {A B C : Set (Fin m → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hsub : ∀ x ∈ A, ∀ y ∈ B, (1 - θ) • x + θ • y ∈ C) :
    volume A ^ (1 - θ) * volume B ^ θ ≤ volume C := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h := prekopa_leindler_pi hθ0 hθ1
    (f := A.indicator (fun _ => (1 : ℝ≥0∞)))
    (g := B.indicator (fun _ => (1 : ℝ≥0∞)))
    (h := C.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hA)
    (measurable_const.indicator hB)
    (measurable_const.indicator hC) (by
      intro x y
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
      · have hxy := hsub x hx y hy
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
      · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hθ0]
      · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos h1θ]
      · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos h1θ])
  simpa [lintegral_indicator_const hA, lintegral_indicator_const hB,
    lintegral_indicator_const hC] using h

/-!
## Part 2: Continuous Four Functions Theorem and FKG Association
-/

/-- Elementary 4-number inequality in `ℝ≥0∞` powering the Ahlswede-Daykin theorem. -/
private lemma four_num_ennreal {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ≥0∞}
    (h00 : a₀ * b₀ ≤ c₀ * d₀) (h11 : a₁ * b₁ ≤ c₁ * d₁)
    (h01 : a₀ * b₁ ≤ c₀ * d₁) (h10 : a₁ * b₀ ≤ c₀ * d₁) :
    a₀ * b₁ + a₁ * b₀ ≤ c₀ * d₁ + c₁ * d₀ := by
  by_cases hw_top : c₀ * d₁ = ⊤
  · rw [hw_top, top_add]
    exact le_top
  by_cases hw_zero : c₀ * d₁ = 0
  · have hu0 : a₀ * b₁ = 0 := le_antisymm (h01.trans hw_zero.le) zero_le
    have hv0 : a₁ * b₀ = 0 := le_antisymm (h10.trans hw_zero.le) zero_le
    rw [hu0, hv0, zero_add]
    exact zero_le
  by_cases hz_top : c₁ * d₀ = ⊤
  · rw [hz_top, add_top]
    exact le_top
  have hu_top : a₀ * b₁ ≠ ⊤ := ne_top_of_le_ne_top hw_top h01
  have hv_top : a₁ * b₀ ≠ ⊤ := ne_top_of_le_ne_top hw_top h10
  set u := (a₀ * b₁).toReal
  set v := (a₁ * b₀).toReal
  set w := (c₀ * d₁).toReal
  set z := (c₁ * d₀).toReal
  have hw_pos : 0 < w := ENNReal.toReal_pos hw_zero hw_top
  have hu_le : u ≤ w := ENNReal.toReal_mono hw_top h01
  have hv_le : v ≤ w := ENNReal.toReal_mono hw_top h10
  have huv_le : u * v ≤ w * z := by
    have hprod : (a₀ * b₁) * (a₁ * b₀) ≤ (c₀ * d₁) * (c₁ * d₀) := by
      calc
        (a₀ * b₁) * (a₁ * b₀) = (a₀ * b₀) * (a₁ * b₁) := by ring
        _ ≤ (c₀ * d₀) * (c₁ * d₁) := mul_le_mul' h00 h11
        _ = (c₀ * d₁) * (c₁ * d₀) := by ring
    have htop_wz : (c₀ * d₁) * (c₁ * d₀) ≠ ⊤ := ENNReal.mul_ne_top hw_top hz_top
    calc
      u * v = ((a₀ * b₁) * (a₁ * b₀)).toReal := ENNReal.toReal_mul.symm
      _ ≤ ((c₀ * d₁) * (c₁ * d₀)).toReal := ENNReal.toReal_mono htop_wz hprod
      _ = w * z := ENNReal.toReal_mul
  have hreal : u + v ≤ w + z := by
    have hnonneg : 0 ≤ (w - u) * (w - v) + (w * z - u * v) := by
      nlinarith
    nlinarith
  have hsum_top1 : a₀ * b₁ + a₁ * b₀ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hu_top, hv_top⟩
  have hsum_top2 : c₀ * d₁ + c₁ * d₀ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hw_top, hz_top⟩
  rw [← ENNReal.toReal_le_toReal hsum_top1 hsum_top2,
    ENNReal.toReal_add hu_top hv_top, ENNReal.toReal_add hw_top hz_top]
  exact hreal

/-- 1D continuous Four Functions Theorem on `ℝ`. -/
theorem four_functions_1d {a b c d : ℝ → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (h : ∀ x y : ℝ, a x * b y ≤ c (min x y) * d (max x y)) :
    (∫⁻ x, a x ∂volume) * (∫⁻ y, b y ∂volume) ≤
      (∫⁻ x, c x ∂volume) * (∫⁻ y, d y ∂volume) := by
  have hpt : ∀ p : ℝ × ℝ,
      a p.1 * b p.2 + a p.2 * b p.1 ≤ c p.1 * d p.2 + c p.2 * d p.1 := by
    rintro ⟨x, y⟩
    rcases le_total x y with hxy | hyx
    · have h00 : a x * b x ≤ c x * d x := by simpa using h x x
      have h11 : a y * b y ≤ c y * d y := by simpa using h y y
      have h01 : a x * b y ≤ c x * d y := by simpa [min_eq_left hxy, max_eq_right hxy] using h x y
      have h10 : a y * b x ≤ c x * d y := by simpa [min_eq_right hxy, max_eq_left hxy] using h y x
      exact four_num_ennreal h00 h11 h01 h10
    · have h00 : a y * b y ≤ c y * d y := by simpa using h y y
      have h11 : a x * b x ≤ c x * d x := by simpa using h x x
      have h01 : a y * b x ≤ c y * d x := by simpa [min_eq_left hyx, max_eq_right hyx] using h y x
      have h10 : a x * b y ≤ c y * d x := by simpa [min_eq_right hyx, max_eq_left hyx] using h x y
      have := four_num_ennreal h00 h11 h01 h10
      simpa [add_comm] using this
  have hm_ab1 : Measurable fun p : ℝ × ℝ => a p.1 * b p.2 :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  have hm_ab2 : Measurable fun p : ℝ × ℝ => a p.2 * b p.1 :=
    (ha.comp measurable_snd).mul (hb.comp measurable_fst)
  have hm_cd1 : Measurable fun p : ℝ × ℝ => c p.1 * d p.2 :=
    (hc.comp measurable_fst).mul (hd.comp measurable_snd)
  have hm_cd2 : Measurable fun p : ℝ × ℝ => c p.2 * d p.1 :=
    (hc.comp measurable_snd).mul (hd.comp measurable_fst)
  have hprod_ab1 : ∫⁻ p : ℝ × ℝ, a p.1 * b p.2 ∂(volume.prod volume) =
      (∫⁻ x, a x ∂volume) * (∫⁻ y, b y ∂volume) := by
    rw [lintegral_prod _ hm_ab1.aemeasurable]
    simp_rw [lintegral_const_mul _ hb]
    exact lintegral_mul_const _ ha
  have hprod_ab2 : ∫⁻ p : ℝ × ℝ, a p.2 * b p.1 ∂(volume.prod volume) =
      (∫⁻ x, a x ∂volume) * (∫⁻ y, b y ∂volume) := by
    rw [lintegral_prod _ hm_ab2.aemeasurable]
    simp_rw [lintegral_mul_const _ ha]
    rw [lintegral_const_mul _ hb, mul_comm]
  have hprod_cd1 : ∫⁻ p : ℝ × ℝ, c p.1 * d p.2 ∂(volume.prod volume) =
      (∫⁻ x, c x ∂volume) * (∫⁻ y, d y ∂volume) := by
    rw [lintegral_prod _ hm_cd1.aemeasurable]
    simp_rw [lintegral_const_mul _ hd]
    exact lintegral_mul_const _ hc
  have hprod_cd2 : ∫⁻ p : ℝ × ℝ, c p.2 * d p.1 ∂(volume.prod volume) =
      (∫⁻ x, c x ∂volume) * (∫⁻ y, d y ∂volume) := by
    rw [lintegral_prod _ hm_cd2.aemeasurable]
    simp_rw [lintegral_mul_const _ hc]
    rw [lintegral_const_mul _ hd, mul_comm]
  have hint := lintegral_mono (μ := (volume : Measure ℝ).prod volume) hpt
  rw [lintegral_add_left hm_ab1, lintegral_add_left hm_cd1,
    hprod_ab1, hprod_ab2, hprod_cd1, hprod_cd2, ← two_mul, ← two_mul] at hint
  have h2 := mul_le_mul_right hint (2 : ℝ≥0∞)⁻¹
  have hinv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simpa only [← mul_assoc, hinv, one_mul] using h2

/-- Multivariate continuous Four Functions Theorem on `Fin m → ℝ`. -/
theorem four_functions_pi : ∀ {m : ℕ} {a b c d : (Fin m → ℝ) → ℝ≥0∞},
    Measurable a → Measurable b → Measurable c → Measurable d →
    (∀ x y : Fin m → ℝ, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) →
    (∫⁻ x, a x ∂volume) * (∫⁻ y, b y ∂volume) ≤
      (∫⁻ x, c x ∂volume) * (∫⁻ y, d y ∂volume)
  | 0, a, b, c, d, _, _, _, _, h => by
      have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 :=
        Measure.volume_pi_eq_dirac 0
      rw [hvol, lintegral_dirac, lintegral_dirac, lintegral_dirac, lintegral_dirac]
      simpa using h 0 0
  | m + 1, a, b, c, d, ha, hb, hc, hd, h => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      let A : ℝ → ℝ≥0∞ := fun s => ∫⁻ u : Fin m → ℝ, a (e.symm (s, u)) ∂volume
      let B : ℝ → ℝ≥0∞ := fun t => ∫⁻ v : Fin m → ℝ, b (e.symm (t, v)) ∂volume
      let C : ℝ → ℝ≥0∞ := fun s => ∫⁻ u : Fin m → ℝ, c (e.symm (s, u)) ∂volume
      let D : ℝ → ℝ≥0∞ := fun t => ∫⁻ v : Fin m → ℝ, d (e.symm (t, v)) ∂volume
      have hae : Measurable fun p : ℝ × (Fin m → ℝ) => a (e.symm p) := ha.comp e.symm.measurable
      have hbe : Measurable fun p : ℝ × (Fin m → ℝ) => b (e.symm p) := hb.comp e.symm.measurable
      have hce : Measurable fun p : ℝ × (Fin m → ℝ) => c (e.symm p) := hc.comp e.symm.measurable
      have hde : Measurable fun p : ℝ × (Fin m → ℝ) => d (e.symm p) := hd.comp e.symm.measurable
      have hAint : ∫⁻ x, a x ∂volume = ∫⁻ s, A s ∂volume := by
        rw [← hmp.symm.lintegral_comp ha]
        exact lintegral_prod _ hae.aemeasurable
      have hBint : ∫⁻ y, b y ∂volume = ∫⁻ t, B t ∂volume := by
        rw [← hmp.symm.lintegral_comp hb]
        exact lintegral_prod _ hbe.aemeasurable
      have hCint : ∫⁻ x, c x ∂volume = ∫⁻ s, C s ∂volume := by
        rw [← hmp.symm.lintegral_comp hc]
        exact lintegral_prod _ hce.aemeasurable
      have hDint : ∫⁻ y, d y ∂volume = ∫⁻ t, D t ∂volume := by
        rw [← hmp.symm.lintegral_comp hd]
        exact lintegral_prod _ hde.aemeasurable
      have hAB : ∀ s t : ℝ, A s * B t ≤ C (min s t) * D (max s t) := by
        intro s t
        refine four_functions_pi
          (hae.comp (measurable_const.prodMk measurable_id))
          (hbe.comp (measurable_const.prodMk measurable_id))
          (hce.comp (measurable_const.prodMk measurable_id))
          (hde.comp (measurable_const.prodMk measurable_id)) ?_
        intro u v
        have hinf : e.symm (s, u) ⊓ e.symm (t, v) = e.symm (min s t, u ⊓ v) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [e, MeasurableEquiv.piFinSuccAbove]
          · intro j
            simp [e, MeasurableEquiv.piFinSuccAbove]
        have hsup : e.symm (s, u) ⊔ e.symm (t, v) = e.symm (max s t, u ⊔ v) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [e, MeasurableEquiv.piFinSuccAbove]
          · intro j
            simp [e, MeasurableEquiv.piFinSuccAbove]
        rw [← hinf, ← hsup]
        exact h (e.symm (s, u)) (e.symm (t, v))
      rw [hAint, hBint, hCint, hDint]
      exact four_functions_1d hae.lintegral_prod_right' hbe.lintegral_prod_right'
        hce.lintegral_prod_right' hde.lintegral_prod_right' hAB

/-- Multivariate continuous Four Functions Theorem on `ι → ℝ` for any finite index type `ι`. -/
theorem four_functions_fintype {ι : Type*} [Fintype ι]
    {a b c d : (ι → ℝ) → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (h : ∀ x y : ι → ℝ, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) :
    (∫⁻ x, a x ∂volume) * (∫⁻ y, b y ∂volume) ≤
      (∫⁻ x, c x ∂volume) * (∫⁻ y, d y ∂volume) := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ.symm
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) σ.symm
  rw [← hmp.lintegral_comp ha, ← hmp.lintegral_comp hb,
    ← hmp.lintegral_comp hc, ← hmp.lintegral_comp hd]
  refine four_functions_pi (ha.comp e.measurable) (hb.comp e.measurable)
    (hc.comp e.measurable) (hd.comp e.measurable) fun x y => ?_
  have hinf : e x ⊓ e y = e (x ⊓ y) := by
    ext i
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hsup : e x ⊔ e y = e (x ⊔ y) := by
    ext i
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  simpa [hinf, hsup] using h (e x) (e y)

/-- Continuous FKG inequality in `ℝ≥0∞` for a log-supermodular density `μ` and
monotone measurable functions `f, g : (ι → ℝ) → ℝ≥0∞`. -/
theorem fkg_ennreal_fintype {ι : Type*} [Fintype ι]
    {μ f g : (ι → ℝ) → ℝ≥0∞}
    (hμ : Measurable μ) (hf : Measurable f) (hg : Measurable g)
    (hlog : ∀ x y : ι → ℝ, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y))
    (hf_mono : Monotone f) (hg_mono : Monotone g) :
    (∫⁻ x, f x * μ x ∂volume) * (∫⁻ y, g y * μ y ∂volume) ≤
      (∫⁻ x, μ x ∂volume) * (∫⁻ y, f y * g y * μ y ∂volume) := by
  refine four_functions_fintype (hf.mul hμ) (hg.mul hμ) hμ ((hf.mul hg).mul hμ) fun x y => ?_
  calc
    (f x * μ x) * (g y * μ y) = (f x * g y) * (μ x * μ y) := by ring
    _ ≤ (f (x ⊔ y) * g (x ⊔ y)) * (μ (x ⊓ y) * μ (x ⊔ y)) :=
        mul_le_mul' (mul_le_mul' (hf_mono le_sup_left) (hg_mono le_sup_right)) (hlog x y)
    _ = μ (x ⊓ y) * (f (x ⊔ y) * g (x ⊔ y) * μ (x ⊔ y)) := by ring

/-- Continuous FKG inequality in `ℝ≥0∞` for monotone `f` and antitone `g`. -/
theorem fkg_ennreal_anti_fintype {ι : Type*} [Fintype ι]
    {μ f g : (ι → ℝ) → ℝ≥0∞}
    (hμ : Measurable μ) (hf : Measurable f) (hg : Measurable g)
    (hlog : ∀ x y : ι → ℝ, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y))
    (hf_mono : Monotone f) (hg_anti : Antitone g) :
    (∫⁻ x, f x * g x * μ x ∂volume) * (∫⁻ y, μ y ∂volume) ≤
      (∫⁻ x, g x * μ x ∂volume) * (∫⁻ y, f y * μ y ∂volume) := by
  refine four_functions_fintype ((hf.mul hg).mul hμ) hμ (hg.mul hμ) (hf.mul hμ) fun x y => ?_
  calc
    (f x * g x * μ x) * μ y = (g x * f x) * (μ x * μ y) := by ring
    _ ≤ (g (x ⊓ y) * f (x ⊔ y)) * (μ (x ⊓ y) * μ (x ⊔ y)) :=
        mul_le_mul' (mul_le_mul' (hg_anti inf_le_left) (hf_mono le_sup_left)) (hlog x y)
    _ = (g (x ⊓ y) * μ (x ⊓ y)) * (f (x ⊔ y) * μ (x ⊔ y)) := by ring

/-- Bochner integral FKG inequality for nonnegative monotone measurable functions against
`ν = volume.withDensity μ` when `μ` is log-supermodular and has finite total mass. -/
theorem fkg_real_nonneg_fintype {ι : Type*} [Fintype ι]
    {μ : (ι → ℝ) → ℝ≥0∞} {f g : (ι → ℝ) → ℝ}
    (hμ : Measurable μ)
    (hlog : ∀ x y : ι → ℝ, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y))
    (hZ : ∫⁻ x, μ x ∂volume ≠ ⊤)
    (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_mono : Monotone f) (hg_mono : Monotone g)
    (hf_int : Integrable f (volume.withDensity μ))
    (hg_int : Integrable g (volume.withDensity μ))
    (hfg_int : Integrable (fun x => f x * g x) (volume.withDensity μ)) :
    (∫ x, f x ∂(volume.withDensity μ)) * (∫ y, g y ∂(volume.withDensity μ)) ≤
      (∫⁻ x, μ x ∂volume).toReal * (∫ x, f x * g x ∂(volume.withDensity μ)) := by
  let ν := (volume : Measure (ι → ℝ)).withDensity μ
  have hf_of : Measurable fun x => ENNReal.ofReal (f x) := hf_m.ennreal_ofReal
  have hg_of : Measurable fun x => ENNReal.ofReal (g x) := hg_m.ennreal_ofReal
  have hf_omono : Monotone fun x => ENNReal.ofReal (f x) := fun _ _ hxy =>
    ENNReal.ofReal_le_ofReal (hf_mono hxy)
  have hg_omono : Monotone fun x => ENNReal.ofReal (g x) := fun _ _ hxy =>
    ENNReal.ofReal_le_ofReal (hg_mono hxy)
  have hfkg := fkg_ennreal_fintype hμ hf_of hg_of hlog hf_omono hg_omono
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) * μ x ∂volume = ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hμ hf_of]
    congr 1; ext x; exact mul_comm _ _
  have h2 : ∫⁻ y, ENNReal.ofReal (g y) * μ y ∂volume = ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hμ hg_of]
    congr 1; ext y; exact mul_comm _ _
  have hfg_of : Measurable fun y => ENNReal.ofReal (f y * g y) := (hf_m.mul hg_m).ennreal_ofReal
  have h3 : ∫⁻ y, ENNReal.ofReal (f y) * ENNReal.ofReal (g y) * μ y ∂volume =
      ∫⁻ y, ENNReal.ofReal (f y * g y) ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hμ hfg_of]
    congr 1; ext y
    change ENNReal.ofReal (f y) * ENNReal.ofReal (g y) * μ y = μ y * ENNReal.ofReal (f y * g y)
    rw [← ENNReal.ofReal_mul (hf_nn y), mul_comm]
  rw [h1, h2, h3] at hfkg
  have hfg_top : ∫⁻ y, ENNReal.ofReal (f y * g y) ∂ν ≠ ⊤ := hfg_int.lintegral_lt_top.ne
  have hmono := ENNReal.toReal_mono (ENNReal.mul_ne_top hZ hfg_top) hfkg
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hmono
  have hIf : ∫ x, f x ∂ν = (∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_int.aestronglyMeasurable
  have hIg : ∫ y, g y ∂ν = (∫⁻ y, ENNReal.ofReal (g y) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_int.aestronglyMeasurable
  have hIfg : ∫ y, f y * g y ∂ν = (∫⁻ y, ENNReal.ofReal (f y * g y) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => mul_nonneg (hf_nn y) (hg_nn y)) hfg_int.aestronglyMeasurable
  rw [hIf, hIg, hIfg]
  exact hmono

/-- Bochner integral FKG inequality for general (possibly signed) integrable monotone measurable
functions against a finite log-supermodular density `μ`. -/
theorem fkg_real_fintype {ι : Type*} [Fintype ι]
    {μ : (ι → ℝ) → ℝ≥0∞} {f g : (ι → ℝ) → ℝ}
    (hμ : Measurable μ)
    (hlog : ∀ x y : ι → ℝ, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y))
    (hZ : ∫⁻ x, μ x ∂volume ≠ ⊤)
    (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_mono : Monotone f) (hg_mono : Monotone g)
    (hf_int : Integrable f (volume.withDensity μ))
    (hg_int : Integrable g (volume.withDensity μ))
    (hfg_int : Integrable (fun x => f x * g x) (volume.withDensity μ)) :
    (∫ x, f x ∂(volume.withDensity μ)) * (∫ y, g y ∂(volume.withDensity μ)) ≤
      (∫⁻ x, μ x ∂volume).toReal * (∫ x, f x * g x ∂(volume.withDensity μ)) := by
  let ν := (volume : Measure (ι → ℝ)).withDensity μ
  have hν_univ : ν Set.univ = ∫⁻ x, μ x ∂volume := by
    simp [ν, withDensity_apply _ MeasurableSet.univ]
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact hZ.lt_top⟩
  let Z : ℝ := (∫⁻ x, μ x ∂volume).toReal
  have hν_real : ν.real Set.univ = Z := by
    simp [Measure.real, hν_univ, Z]
  let fn : ℕ → (ι → ℝ) → ℝ := fun n x => max (f x) (-(n : ℝ))
  let gn : ℕ → (ι → ℝ) → ℝ := fun n x => max (g x) (-(n : ℝ))
  have habs_max : ∀ (a : ℝ) (n : ℕ), |max a (-(n : ℝ))| ≤ |a| := by
    intro a n
    by_cases h : -(n : ℝ) ≤ a
    · simp [max_eq_left h]
    · push Not at h
      rw [max_eq_right (le_of_lt h)]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [abs_neg, abs_of_nonneg hn, abs_of_neg (by linarith)]
      linarith
  have hstep : ∀ n : ℕ,
      (∫ x, fn n x ∂ν) * (∫ y, gn n y ∂ν) ≤ Z * (∫ x, fn n x * gn n x ∂ν) := by
    intro n
    let f' : (ι → ℝ) → ℝ := fun x => fn n x + (n : ℝ)
    let g' : (ι → ℝ) → ℝ := fun x => gn n x + (n : ℝ)
    have hfn_m : Measurable (fn n) := hf_m.max measurable_const
    have hgn_m : Measurable (gn n) := hg_m.max measurable_const
    have hfn_int : Integrable (fn n) ν :=
      hf_int.norm.mono' hfn_m.aestronglyMeasurable (ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs] using habs_max (f x) n)
    have hgn_int : Integrable (gn n) ν :=
      hg_int.norm.mono' hgn_m.aestronglyMeasurable (ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs] using habs_max (g x) n)
    have hfngn_int : Integrable (fun x => fn n x * gn n x) ν :=
      hfg_int.norm.mono' (hfn_m.mul hgn_m).aestronglyMeasurable (ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (habs_max (f x) n) (habs_max (g x) n) (abs_nonneg _) (abs_nonneg _))
    have hf'_int : Integrable f' ν := hfn_int.add (integrable_const _)
    have hg'_int : Integrable g' ν := hgn_int.add (integrable_const _)
    have hfg'_int : Integrable (fun x => f' x * g' x) ν := by
      have heq : (fun x => f' x * g' x) =
          fun x => (fn n x * gn n x + (n : ℝ) * fn n x) + ((n : ℝ) * gn n x + (n : ℝ) * (n : ℝ)) := by
        ext x; dsimp only [f', g']; ring
      rw [heq]
      exact (hfngn_int.add (hfn_int.const_mul _)).add
        ((hgn_int.const_mul _).add (integrable_const _))
    have hf'_m : Measurable f' := hfn_m.add measurable_const
    have hg'_m : Measurable g' := hgn_m.add measurable_const
    have hnn := fkg_real_nonneg_fintype hμ hlog hZ hf'_m hg'_m
      (fun x => by dsimp only [f', fn]; linarith [le_max_right (f x) (-(n : ℝ))])
      (fun x => by dsimp only [g', gn]; linarith [le_max_right (g x) (-(n : ℝ))])
      (fun _ _ hxy => add_le_add (max_le_max_right _ (hf_mono hxy)) le_rfl)
      (fun _ _ hxy => add_le_add (max_le_max_right _ (hg_mono hxy)) le_rfl)
      hf'_int hg'_int hfg'_int
    have hIf' : ∫ x, f' x ∂ν = (∫ x, fn n x ∂ν) + (n : ℝ) * Z := by
      dsimp only [f']
      rw [integral_add hfn_int (integrable_const _), integral_const, smul_eq_mul, hν_real, mul_comm]
    have hIg' : ∫ y, g' y ∂ν = (∫ y, gn n y ∂ν) + (n : ℝ) * Z := by
      dsimp only [g']
      rw [integral_add hgn_int (integrable_const _), integral_const, smul_eq_mul, hν_real, mul_comm]
    have hIfg' : ∫ x, f' x * g' x ∂ν =
        (∫ x, fn n x * gn n x ∂ν) + (n : ℝ) * (∫ x, fn n x ∂ν) +
        (n : ℝ) * (∫ x, gn n x ∂ν) + (n : ℝ) * (n : ℝ) * Z := by
      have heq : (fun x => f' x * g' x) =
          fun x => (fn n x * gn n x + (n : ℝ) * fn n x) + ((n : ℝ) * gn n x + (n : ℝ) * (n : ℝ)) := by
        ext x; dsimp only [f', g']; ring
      have hA : Integrable (fun x => fn n x * gn n x + (n : ℝ) * fn n x) ν :=
        hfngn_int.add (hfn_int.const_mul _)
      have hB : Integrable (fun x => (n : ℝ) * gn n x + (n : ℝ) * (n : ℝ)) ν :=
        (hgn_int.const_mul _).add (integrable_const _)
      rw [heq, integral_add hA hB,
        integral_add hfngn_int (hfn_int.const_mul _),
        integral_add (hgn_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, hν_real]
      ring
    change (∫ x, f' x ∂ν) * (∫ y, g' y ∂ν) ≤ Z * (∫ x, f' x * g' x ∂ν) at hnn
    rw [hIf', hIg', hIfg'] at hnn
    linarith
  have htend_f : Tendsto (fun n => ∫ x, fn n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun n => (hf_m.max measurable_const).aestronglyMeasurable)
      hf_int.norm
      (fun n => ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using habs_max (f x) n)
      (ae_of_all _ fun x => ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |f x|) fun n hn => ?_
    have hle : -(n : ℝ) ≤ f x := by
      have h1 : |f x| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      linarith [neg_abs_le (f x)]
    exact max_eq_left hle
  have htend_g : Tendsto (fun n => ∫ y, gn n y ∂ν) atTop (𝓝 (∫ y, g y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |g y|)
      (fun n => (hg_m.max measurable_const).aestronglyMeasurable)
      hg_int.norm
      (fun n => ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using habs_max (g y) n)
      (ae_of_all _ fun y => ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |g y|) fun n hn => ?_
    have hle : -(n : ℝ) ≤ g y := by
      have h1 : |g y| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      linarith [neg_abs_le (g y)]
    exact max_eq_left hle
  have htend_fg : Tendsto (fun n => ∫ x, fn n x * gn n x ∂ν) atTop (𝓝 (∫ x, f x * g x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x * g x|)
      (fun n => ((hf_m.max measurable_const).mul (hg_m.max measurable_const)).aestronglyMeasurable)
      hfg_int.norm
      (fun n => ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (habs_max (f x) n) (habs_max (g x) n) (abs_nonneg _) (abs_nonneg _))
      (ae_of_all _ fun x => ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := max (Nat.ceil |f x|) (Nat.ceil |g x|)) fun n hn => ?_
    have hle_f : -(n : ℝ) ≤ f x := by
      have h1 : |f x| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
      linarith [neg_abs_le (f x)]
    have hle_g : -(n : ℝ) ≤ g x := by
      have h1 : |g x| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
      linarith [neg_abs_le (g x)]
    simp [fn, gn, max_eq_left hle_f, max_eq_left hle_g]
  exact le_of_tendsto_of_tendsto (htend_f.mul htend_g) (tendsto_const_nhds.mul htend_fg)
    (Eventually.of_forall hstep)

/-- Bochner integral FKG inequality for monotone `f` and antitone `g` against a finite
log-supermodular density `μ`. -/
theorem fkg_real_anti_fintype {ι : Type*} [Fintype ι]
    {μ : (ι → ℝ) → ℝ≥0∞} {f g : (ι → ℝ) → ℝ}
    (hμ : Measurable μ)
    (hlog : ∀ x y : ι → ℝ, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y))
    (hZ : ∫⁻ x, μ x ∂volume ≠ ⊤)
    (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_mono : Monotone f) (hg_anti : Antitone g)
    (hf_int : Integrable f (volume.withDensity μ))
    (hg_int : Integrable g (volume.withDensity μ))
    (hfg_int : Integrable (fun x => f x * g x) (volume.withDensity μ)) :
    (∫⁻ x, μ x ∂volume).toReal * (∫ x, f x * g x ∂(volume.withDensity μ)) ≤
      (∫ x, f x ∂(volume.withDensity μ)) * (∫ y, g y ∂(volume.withDensity μ)) := by
  have h := fkg_real_fintype hμ hlog hZ hf_m hg_m.neg hf_mono
    (fun _ _ hxy => neg_le_neg (hg_anti hxy)) hf_int hg_int.neg
    (by simpa [mul_neg] using hfg_int.neg)
  have h1 : ∫ y, -g y ∂(volume.withDensity μ) = -(∫ y, g y ∂(volume.withDensity μ)) :=
    integral_neg g
  have h2 : ∫ x, f x * -g x ∂(volume.withDensity μ) =
      -(∫ x, f x * g x ∂(volume.withDensity μ)) := by
    simpa [mul_neg] using integral_neg (fun x => f x * g x)
  simp only [Pi.neg_apply] at h
  rw [h1, h2] at h
  linarith

end PosetNeighbors0311
