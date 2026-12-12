module

public import PPT2Dim10.Statements

@[expose] public section

namespace QCh
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
variable {K : Type} [instK : RCLike K]

theorem sep_iff_finite {M : Big K} :
    Sep M ↔ ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (u v : ι → D → K),
      (∀ i, 0 ≤ c i) ∧ M = ∑ i, c i • (proj (u i) ⊗ₖ proj (v i)) := by
  refine ⟨Sep.finite, ?_⟩
  rintro ⟨ι, _, c, u, v, hc, rfl⟩
  exact Sep.sum _ _ (fun i _ => (Sep.pure (u i) (v i)).scale (hc i))

theorem sep_iff_psd {M : Big K} :
    Sep M ↔ ∃ (ι : Type) (_ : Fintype ι) (X Y : ι → Mat K),
      (∀ i, (X i).PosSemidef) ∧ (∀ i, (Y i).PosSemidef) ∧
        M = ∑ i, X i ⊗ₖ Y i := by
  constructor
  · intro h
    obtain ⟨ι, _, c, u, v, hc, e⟩ := h.finite
    refine ⟨ι, inferInstance, fun i => c i • proj (u i), fun i => proj (v i), ?_, ?_, ?_⟩
    · exact fun i => (posSemidef_vecMulVec_self_star (u i)).smul (hc i)
    · exact fun i => posSemidef_vecMulVec_self_star (v i)
    · rw [e]
      exact Finset.sum_congr rfl fun i _ => (smul_kronecker _ _ _).symm
  · rintro ⟨ι, _, X, Y, hx, hy, rfl⟩
    exact Sep.sum _ _ (fun i _ => sep_kron (hx i) (hy i))

/-- The input-first Choi matrix of an iterated channel. -/
def powerChoi (P : Chan K) (n : ℕ) : Big K :=
  Matrix.of fun u v => (P : Mat K → Mat K)^[n] (Matrix.single u.1 v.1 1) u.2 v.2

theorem IndexThree.least {P : Chan K} (h : IndexThree P) :
    IsLeast {n : ℕ | 0 < n ∧ Sep (powerChoi P n)} 3 := by
  refine ⟨⟨by decide, h.2.2⟩, ?_⟩
  intro n hn
  obtain ⟨hp, hs⟩ := hn
  by_contra ht
  have he : n = 1 ∨ n = 2 := by omega
  rcases he with rfl | rfl
  · exact h.1 hs
  · exact h.2.1 hs

lemma shared_decomposition (s : Sep (choi (thrice Phi))) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (u v : ι → D → ℝ),
      (∀ i, 0 ≤ c i) ∧
      choi (thrice Phi) = ∑ i, c i • (proj (u i) ⊗ₖ proj (v i)) ∧
      choi (thrice PhiC) = ∑ i, c i • cx (proj (u i) ⊗ₖ proj (v i)) := by
  obtain ⟨ι, ft, c, u, v, hc, h⟩ := s.finite
  refine ⟨ι, ft, c, u, v, hc, h, ?_⟩
  rw [choi_threeC, h, map_sum]
  exact Finset.sum_congr rfl fun _ _ => cx_smul _ _

end
end QCh
