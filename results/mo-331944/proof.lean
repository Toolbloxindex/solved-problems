import OMAStatements.S_mo_331944

open OMA.S_mo_331944 MeasureTheory
open scoped BigOperators

section

open Classical

private lemma treeDegreeSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) :
    (∑ v, G.degree v) = 2 * (Fintype.card V - 1) := by
  rw [G.sum_degrees_eq_twice_card_edges]
  have h := hG.card_edgeFinset
  omega

private lemma classCard_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (hn : 2 < Fintype.card V) (k : ℕ) :
    (degreeClass G k).card < Fintype.card V := by
  by_contra! h
  have he : degreeClass G k = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h)
  have hk (v : V) : G.degree v = k := by
    have hv : v ∈ degreeClass G k := by simp [he]
    simpa [degreeClass] using hv
  have hs := treeDegreeSum G hG
  simp only [hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  change Fintype.card V * k = 2 * (Fintype.card V - 1) at hs
  by_cases hk' : k ≤ 1
  · have hb := Nat.mul_le_mul_left (Fintype.card V) hk'
    simp only [Nat.mul_one] at hb
    omega
  · have hb := Nat.mul_le_mul_left (Fintype.card V) (show 2 ≤ k by omega)
    rw [Nat.mul_comm _ 2] at hb
    omega

private lemma smallTree_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (hm : Fintype.card V ≤ 2) (v : V) :
    G.degree v = Fintype.card V - 1 := by
  have hv := SimpleGraph.degree_lt_card_verts (G := G) v
  by_cases h : Fintype.card V ≤ 1
  · omega
  have hc : Fintype.card V = 2 := by omega
  have hs := treeDegreeSum G hG
  have hvu : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
  have hs' := Finset.sum_erase_add Finset.univ (fun u => G.degree u) hvu
  have hb : (∑ u ∈ (Finset.univ : Finset V).erase v, G.degree u) ≤ 1 := calc
    _ ≤ ∑ _u ∈ (Finset.univ : Finset V).erase v, 1 := by
      apply Finset.sum_le_sum
      intro u _
      have hu := SimpleGraph.degree_lt_card_verts (G := G) u
      omega
    _ = 1 := by simp [Finset.card_erase_of_mem hvu, hc]
  omega

private lemma smallTree_mass {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (hm : Fintype.card V ≤ 2) (j : ℕ) :
    degreeMass G j = if Fintype.card V - 1 = j then 1 else 0 := by
  have hp : 0 < Fintype.card V := by
    have := hG.card_edgeFinset
    omega
  have hr : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  by_cases hj : Fintype.card V - 1 = j <;>
    simp [degreeMass, degreeClass, smallTree_degree G hG hm, hj, hr]

private lemma treeDegreeMoment {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (N : ℕ) (hN : Fintype.card V ≤ N) :
    ∑ j ∈ Finset.range N, (j : ℝ) * degreeMass G j = 2 - 2 / (Fintype.card V : ℝ) := by
  have hp : 1 ≤ Fintype.card V := by
    have := hG.card_edgeFinset
    omega
  have hr : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card V ≠ 0 by omega)
  have hsum : (∑ v, (G.degree v : ℝ)) = 2 * ((Fintype.card V : ℝ) - 1) := by
    exact_mod_cast (treeDegreeSum G hG)
  calc
    _ = (∑ j ∈ Finset.range N, ∑ v : V, if G.degree v = j then (j : ℝ) else 0) /
        (Fintype.card V : ℝ) := by
      simp only [degreeMass, ← mul_div_assoc, ← Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp [degreeClass, mul_comm]
    _ = (∑ v, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      have hv := SimpleGraph.degree_lt_card_verts (G := G) v
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (hv.trans_le hN))]
    _ = _ := by
      rw [hsum]
      field_simp

private lemma degreeMass_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {V : Ω → Type*} [∀ ω, Fintype (V ω)]
    (G : ∀ ω, SimpleGraph (V ω)) (j : ℕ)
    (h : AEStronglyMeasurable (fun ω => degreeMass (G ω) j) μ) :
    Integrable (fun ω => degreeMass (G ω) j) μ := by
  refine (integrable_const (1 : ℝ)).mono' h (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold degreeMass; positivity)]
  have hc : (degreeClass (G ω) j).card ≤ Fintype.card (V ω) := by
    simpa using Finset.card_le_card (Finset.subset_univ (degreeClass (G ω) j))
  exact div_le_one_of_le₀ (by exact_mod_cast hc) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_331944.main := by
  intro Ω _ μ ν _ _ n k w hw T hT S hS hμ hν
  constructor
  · intro hEq
    by_contra! hn
    let primary : Ω → ℝ := fun ω => ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (T ω) j
    let secondary : Ω → ℝ := fun ω => ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (S ω) j
    have hIP (j : ℕ) := (degreeMass_integrable μ T j (hμ j)).const_mul (j : ℝ)
    have hIS (j : ℕ) := (degreeMass_integrable ν S j (hν j)).const_mul (j : ℝ)
    have hMoment : (∫ ω, primary ω ∂μ) = ∫ ω, secondary ω ∂ν := by
      dsimp only [primary, secondary]
      rw [integral_finsetSum _ (fun j _ => hIP j), integral_finsetSum _ (fun j _ => hIS j)]
      simp_rw [integral_const_mul, hEq]
    have hPrimary : (∫ ω, primary ω ∂μ) = 2 - 2 / (n : ℝ) := calc
      _ = ∫ _ω, (2 - 2 / (n : ℝ)) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          simpa only [primary, Fintype.card_fin] using
            treeDegreeMoment (T ω) (hT ω).1.1 n (by simp)
      _ = _ := by simp
    have hSecondary : (∫ ω, secondary ω ∂ν) ≤ 2 - 2 / ((n - 1 : ℕ) : ℝ) := calc
      _ ≤ ∫ _ω, (2 - 2 / ((n - 1 : ℕ) : ℝ)) ∂ν := by
        refine integral_mono_ae (integrable_finsetSum _ (fun j _ => hIS j))
          (integrable_const _) ?_
        filter_upwards [hS] with ω hω
        have hSize : Fintype.card ↥(degreeClass (T ω) k) ≤ n - 1 := by
          rw [Fintype.card_coe]
          have hlt := classCard_lt (T ω) (hT ω).1.1 (by simpa using hn) k
          rw [Fintype.card_fin] at hlt
          omega
        have hPos : 0 < (Fintype.card ↥(degreeClass (T ω) k) : ℝ) := by
          rw [Fintype.card_coe]
          exact_mod_cast Finset.card_pos.mpr hω.1
        dsimp only [secondary]
        rw [treeDegreeMoment (S ω) hω.2.1 n (by omega)]
        apply sub_le_sub_left
        exact div_le_div_of_nonneg_left (by norm_num) hPos (by exact_mod_cast hSize)
      _ = _ := by simp
    have hGap : (2 : ℝ) / n < 2 / ((n - 1 : ℕ) : ℝ) := by
      apply div_lt_div_of_pos_left (by norm_num)
      · exact_mod_cast (show 0 < n - 1 by omega)
      · exact_mod_cast (show n - 1 < n by omega)
    rw [← hMoment, hPrimary] at hSecondary
    linarith
  · intro hn j
    let a : ℝ := if n - 1 = j then 1 else 0
    have hPrimary : ∀ ω, degreeMass (T ω) j = a := fun ω => by
      simpa only [a, Fintype.card_fin] using
        smallTree_mass (T ω) (hT ω).1.1 (by simpa using hn) j
    have hSecondary : ∀ᵐ ω ∂ν, degreeMass (S ω) j = a := by
      filter_upwards [hS] with ω hω
      obtain ⟨v, hv⟩ := hω.1
      have hk : n - 1 = k := by
        have hd : (T ω).degree v = k := by simpa [degreeClass] using hv
        simpa only [Fintype.card_fin] using
          (smallTree_degree (T ω) (hT ω).1.1 (by simpa using hn) v).symm.trans hd
      have hFull : degreeClass (T ω) k = Finset.univ := by
        ext u
        simp [degreeClass, smallTree_degree (T ω) (hT ω).1.1 (by simpa using hn), hk]
      have hSize : Fintype.card ↥(degreeClass (T ω) k) = n := by
        rw [Fintype.card_coe, hFull, Finset.card_univ, Fintype.card_fin]
      simpa only [a, hSize] using smallTree_mass (S ω) hω.2.1 (by simpa only [hSize] using hn) j
    rw [integral_congr_ae (Filter.Eventually.of_forall hPrimary), integral_congr_ae hSecondary]
    simp

end
