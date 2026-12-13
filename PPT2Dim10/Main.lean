module

public import PPT2Dim10.Operational
public import PPT2Dim10.RankOne
public import PPT2Dim10.Trace
public import PPT2Dim10.ProductChecks

@[expose] public section

/-! The two scalar fields use the same integer data, including the cube certificate. -/
namespace QCh
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section

theorem WQ_symmetric : WQᵀ = WQ := by
  ext i j
  have e := congrArg (fun M : Big ℝ => M i j) W_symm
  rw [← rational_witness] at e
  exact Rat.cast_injective (α := ℝ) e

private lemma cx_hermitian_of_symm {M : Big ℝ} (h : Mᵀ = M) : (cx M).IsHermitian := by
  change (cx M)ᴴ = cx M
  ext i j
  have e : M j i = M i j := congrArg (fun A : Big ℝ => A i j) h
  simp [e]

theorem WC_hermitian : WC.IsHermitian := cx_hermitian_of_symm W_symm

theorem score_negative : score < 0 := verified.score_neg
theorem W_block : Block W := W_block_of_score score_negative

theorem block_real (u v : D → ℝ) :
    0 ≤ prodVec u v ⬝ᵥ W *ᵥ prodVec u v :=
  block_quadratic W_block u v

theorem block_cplx (u v : D → ℂ) :
    0 ≤ (star (prodVec u v) ⬝ᵥ WC *ᵥ prodVec u v).re :=
  complex_quadratic W_block u v

theorem witness_real {M : Big ℝ} (h : Sep M) : 0 ≤ trace (W * M) := nonneg_real W_block h

theorem witness_complex {M : Big ℂ} (h : Sep M) : 0 ≤ trace (WC * M) := complex_trace W_block h

theorem pairing_real : trace (W * choi (twice Phi)) = -1 := pairing_of_score score_negative

theorem pairing_rational : trace (WQ * rationalChoi (PhiQ.comp PhiQ)) = -1 := by
  apply Rat.cast_injective (α := ℝ)
  have ht (X : Big ℚ) : (↑X.trace : ℝ) = trace (qr X) := by simp [trace]
  rw [ht, map_mul, rational_witness, qr_square, pairing_real, Rat.cast_neg, Rat.cast_one]

theorem pairing_complex : trace (WC * choi (twice PhiC)) = -1 := pair_lift pairing_real

theorem entangled_real : ¬ Sep (choi (twice Phi)) :=
  negative_real_excludes W_block pairing_real

theorem entangled_complex : ¬ Sep (choi (twice PhiC)) :=
  negative_complex_excludes W_block pairing_complex

theorem square_real :
    (choi (twice Phi)).PosSemidef ∧ IPT (choi (twice Phi)) ∧ ¬ Sep (choi (twice Phi)) :=
  ⟨square_psd channel_real, square_ipt phi_ipt, entangled_real⟩

theorem square_complex :
    (choi (twice PhiC)).PosSemidef ∧ IPT (choi (twice PhiC)) ∧ ¬ Sep (choi (twice PhiC)) :=
  ⟨square_psd channel_complex, square_ipt phiC_ipt, entangled_complex⟩

theorem cube_real : Sep (choi (thrice Phi)) := verified.thrice_sep
theorem cube_complex : Sep (choi (thrice PhiC)) := cube_lift cube_real

/-- One finite ensemble of real product vectors represents both cubes. -/
theorem cube_decomposition :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (u v : ι → D → ℝ),
      (∀ i, 0 ≤ c i) ∧
      choi (thrice Phi) = ∑ i, c i • (proj (u i) ⊗ₖ proj (v i)) ∧
      choi (thrice PhiC) = ∑ i, c i • cx (proj (u i) ⊗ₖ proj (v i)) :=
  shared_decomposition cube_real

theorem cube_rank_one :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (u v : ι → D → ℝ),
      (∀ i, 0 < c i ∧ (proj (u i)).rank = 1 ∧ (proj (v i)).rank = 1 ∧
        (proj (u i) ⊗ₖ proj (v i)).rank = 1) ∧
      choi (thrice Phi) = ∑ i, c i • (proj (u i) ⊗ₖ proj (v i)) ∧
      choi (thrice PhiC) = ∑ i, c i • cx (proj (u i) ⊗ₖ proj (v i)) := by
  obtain ⟨ι, ft, c, u, v, hc, h⟩ := cube_real.rank_one
  refine ⟨ι, ft, c, u, v, hc, h, ?_⟩
  rw [choi_threeC, h, map_sum]
  exact Finset.sum_congr rfl fun _ _ => cx_smul _ _

theorem index_real : IndexThree Phi :=
  index_three cptp_real.1 entangled_real cube_real
theorem index_complex : IndexThree PhiC :=
  index_three cptp_complex.1 entangled_complex cube_complex

theorem eb_index_real : IsLeast {n : ℕ | 0 < n ∧ Sep (powerChoi Phi n)} 3 :=
  index_real.least

theorem eb_index_complex : IsLeast {n : ℕ | 0 < n ∧ Sep (powerChoi PhiC n)} 3 :=
  index_complex.least

theorem operational_index_real :
    IsLeast {n : ℕ | 0 < n ∧ BreaksEntanglement (iterateChannel Phi n)} 3 :=
  index_real.operational

theorem operational_index_complex :
    IsLeast {n : ℕ | 0 < n ∧ BreaksEntanglement (iterateChannel PhiC n)} 3 :=
  index_complex.operational

theorem dimension_ten :
    ChannelProperties Phi ∧ ChannelProperties PhiC ∧
    trace (W * choi (twice Phi)) = -1 ∧ trace (WC * choi (twice PhiC)) = -1 ∧
    IndexThree Phi ∧ IndexThree PhiC :=
  ⟨channel_real, channel_complex, pairing_real, pairing_complex, index_real, index_complex⟩

end
end QCh
