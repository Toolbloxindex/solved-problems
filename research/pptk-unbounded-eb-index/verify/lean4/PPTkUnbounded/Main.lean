module
public import PPTkUnbounded.Certificate

/-! Joint existence, the two exact-index theorems, the cubic counterexamples,
the absence of a uniform bound, and the unital positive definite variant. -/

@[expose] public section
open PPT Matrix
open scoped ComplexOrder
noncomputable section

/-- A common rational channel for both scalar fields, including the zero power. -/
theorem simultaneous_index (k : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ,
      Certified P k ∧ Certified (complexify P) k ∧
      ∀ X, complexify P (cx X) = cx (P X) := by
  obtain ⟨d,hd,P,b,h⟩ := PPT.core k
  obtain ⟨u,v⟩ := certify b h
  exact ⟨d,hd,P,u,v,extends_real _⟩

/-- The two channels have positive definite Choi matrices and preserve the identity. -/
theorem unital_posdef_unbounded_index (k : ℕ) (_hk : 3 ≤ k) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ,
      Certified P k ∧ Certified (complexify P) k ∧
      P 1 = 1 ∧ complexify P 1 = 1 ∧
      (choi P).PosDef ∧ (choi (complexify P)).PosDef := by
  obtain ⟨d,hd,P,h,g,_⟩ := simultaneous_index k
  exact ⟨d,hd,P,h,g,h.unital,g.unital,h.definite,g.definite⟩

theorem pptk_unbounded_index_real (k : ℕ) (hk : 3 ≤ k) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ, Certified P k ∧
      ¬ Sep (powerChoi P k) ∧ Sep (powerChoi P (k+1)) ∧
      IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} (k+1) := by
  obtain ⟨d,hd,P,h,_⟩ := unital_posdef_unbounded_index k hk
  exact ⟨d,hd,P,h,h.index.fails,h.index.succeeds,h.index.least⟩

theorem pptk_unbounded_index_complex (k : ℕ) (hk : 3 ≤ k) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℂ, Certified P k ∧
      (∃ R : Channel d ℝ, Certified R k ∧ P = complexify R) ∧
      ¬ Sep (powerChoi P k) ∧ Sep (powerChoi P (k+1)) ∧
      IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} (k+1) := by
  obtain ⟨d,hd,R,h,g,_⟩ := unital_posdef_unbounded_index k hk
  exact ⟨d,hd,_,g,⟨R,h,rfl⟩,g.index.fails,g.index.succeeds,g.index.least⟩

theorem ppt3_disproved_real :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ, Certified P 3 ∧
      ¬ Sep (powerChoi P 3) ∧ ¬ BreaksEntanglement (P ^ 3) ∧
      Sep (powerChoi P 4) ∧ IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} 4 := by
  obtain ⟨d,hd,P,h,a,b,c⟩ := pptk_unbounded_index_real 3 le_rfl
  exact ⟨d,hd,P,h,a,not_breaking h,b,c⟩

theorem ppt3_disproved_complex :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℂ, Certified P 3 ∧
      ¬ Sep (powerChoi P 3) ∧ ¬ BreaksEntanglement (P ^ 3) ∧
      Sep (powerChoi P 4) ∧ IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} 4 := by
  obtain ⟨d,hd,P,h,_,a,b,c⟩ := pptk_unbounded_index_complex 3 le_rfl
  exact ⟨d,hd,P,h,a,not_breaking h,b,c⟩

theorem no_uniform_eb_bound (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ,
      Certified P N ∧ Certified (complexify P) N ∧
      ¬ BreaksEntanglement (P ^ N) ∧ ¬ BreaksEntanglement (complexify P ^ N) ∧
      ¬ Sep (powerChoi P N) ∧ ¬ Sep (powerChoi (complexify P) N) := by
  obtain ⟨d,hd,P,h,g,_⟩ := simultaneous_index N
  exact ⟨d,hd,P,h,g,not_breaking h,not_breaking g,h.index.fails,g.index.fails⟩
