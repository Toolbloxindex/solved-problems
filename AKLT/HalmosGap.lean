module

public import AKLT.SpectrumTheorem

/-!
# Halmos Two-Bond AKLT Hamiltonian: Exact Full Spectrum, Ground-State Degeneracy, and Spectral Gap

This module defines the two-bond AKLT Hamiltonian `twoBondHamiltonian a b c := P12 a b c + P23 a b c`
and constructs a complete `OrthonormalBasis` of `ThreeSpinSpace a b c` diagonalizing it via the
explicit Halmos `2 × 2` invariant blocks `ePlus` and `eMinus`, proving:
* Exact ground-state degeneracy `finrank ℂ (ker H) = a * c * (b - 1)` and frustration-free
  threshold `H.HasEigenvalue 0 ↔ 2 ≤ b`
* Exact eigenvalue-`2` multiplicity `a + b + c + 1`, exact eigenvalue-`1` multiplicity
  `b * (max a c - min a c)`, and exact paired eigenvalues `1 ± √(lambda k a b c)` with
  multiplicity `a + b + c - 2k + 1` for every `1 ≤ k ≤ min a c`
* Exact two-bond AKLT spectral gap `IsLeast (realEigenvalues H ∩ Set.Ioi 0) (1 - √(lambda 1 a b c))`
  (`halmos_two_bond_aklt_gap`).
-/

@[expose] public section

namespace AKLT

open scoped InnerProductSpace

/-- Two-bond AKLT Hamiltonian `H_{123} = P_{12} + P_{23}`. -/
noncomputable def twoBondHamiltonian (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  P12 a b c + P23 a b c

/-! ### Explicit Halmos Eigenbasis of `im P12 ⊔ im P23` -/

/-- Index type for the generic `1 ≤ k ≤ min a c` sectors (`k' = k.1 + 1`). -/
abbrev GenIdx (a b c : ℕ) :=
  Σ k : Fin (min a c), Fin (a + b + c - 2 * (k.1 + 1) + 1)

/-- Index type for the explicit Halmos orthonormal basis of `im P12 ⊔ im P23`. -/
abbrev ActiveIdx (a b c : ℕ) :=
  Fin (a + b + c + 1) ⊕
  (GenIdx a b c ⊕ GenIdx a b c) ⊕
  ({idx : CGIdx (a + b) c // min a c < idx.1.1} ⊕
   {idx : CGIdx a (b + c) // min a c < idx.1.1})

/-- Complete index type for the Halmos orthonormal eigenbasis of `ThreeSpinSpace a b c`. -/
abbrev HalmosIdx (a b c : ℕ) :=
  ActiveIdx a b c ⊕
  Fin (Module.finrank ℂ (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ)

/-- Symmetric Halmos block eigenvector `ePlus` (eigenvalue `1 + √λ_k`). -/
noncomputable def ePlus (a b c : ℕ) (g : GenIdx a b c) : ThreeSpinSpace a b c :=
  let k := g.1.1 + 1
  let μ := Real.sqrt (lambda k a b c : ℝ)
  let v1 := u12 a b c ⟨⟨k, by have := g.1.2; omega⟩, ⟨g.2.1, by have := g.2.2; dsimp; omega⟩⟩
  let v2 := u23 a b c ⟨⟨k, by have := g.1.2; omega⟩, ⟨g.2.1, by have := g.2.2; dsimp; omega⟩⟩
  (((Real.sqrt (2 * (1 + μ)))⁻¹ : ℝ) : ℂ) • (v1 + v2)

/-- Antisymmetric Halmos block eigenvector `eMinus` (eigenvalue `1 - √λ_k`). -/
noncomputable def eMinus (a b c : ℕ) (g : GenIdx a b c) : ThreeSpinSpace a b c :=
  let k := g.1.1 + 1
  let μ := Real.sqrt (lambda k a b c : ℝ)
  let v1 := u12 a b c ⟨⟨k, by have := g.1.2; omega⟩, ⟨g.2.1, by have := g.2.2; dsimp; omega⟩⟩
  let v2 := u23 a b c ⟨⟨k, by have := g.1.2; omega⟩, ⟨g.2.1, by have := g.2.2; dsimp; omega⟩⟩
  (((Real.sqrt (2 * (1 - μ)))⁻¹ : ℝ) : ℂ) • (v1 - v2)

/-- Active Halmos orthonormal family spanning `im P12 ⊔ im P23`. -/
noncomputable def activeVec (a b c : ℕ) : ActiveIdx a b c → ThreeSpinSpace a b c
  | Sum.inl t => u12 a b c ⟨⟨0, Nat.succ_pos _⟩, t⟩
  | Sum.inr (Sum.inl (Sum.inl g)) => ePlus a b c g
  | Sum.inr (Sum.inl (Sum.inr g)) => eMinus a b c g
  | Sum.inr (Sum.inr (Sum.inl i12)) => u12 a b c i12.1
  | Sum.inr (Sum.inr (Sum.inr i23)) => u23 a b c i23.1

/-- Complete Halmos orthonormal eigenfamily on `ThreeSpinSpace a b c`. -/
noncomputable def halmosVec (a b c : ℕ) : HalmosIdx a b c → ThreeSpinSpace a b c
  | Sum.inl i => activeVec a b c i
  | Sum.inr j =>
      (stdOrthonormalBasis ℂ
        (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ j : ThreeSpinSpace a b c)

/-- Real eigenvalue of `twoBondHamiltonian a b c` on each Halmos basis vector. -/
noncomputable def halmosEigvalR (a b c : ℕ) : HalmosIdx a b c → ℝ
  | Sum.inl (Sum.inl _) => 2
  | Sum.inl (Sum.inr (Sum.inl (Sum.inl g))) => 1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ)
  | Sum.inl (Sum.inr (Sum.inl (Sum.inr g))) => 1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ)
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr _))) => 1
  | Sum.inr _ => 0

/-- Complex eigenvalue of `twoBondHamiltonian a b c` on each Halmos basis vector. -/
noncomputable def halmosEigval (a b c : ℕ) (i : HalmosIdx a b c) : ℂ :=
  (halmosEigvalR a b c i : ℂ)

private lemma sqrt_lambda_bounds (a b c k : ℕ) (hb : 0 < b) (hk0 : 0 < k) (hk : k ≤ min a c) :
    0 < Real.sqrt (lambda k a b c : ℝ) ∧ Real.sqrt (lambda k a b c : ℝ) < 1 := by
  have hpos : (0 : ℝ) < (lambda k a b c : ℝ) := by exact_mod_cast lambda_pos hk
  have hlt1 : (lambda k a b c : ℝ) < 1 := by exact_mod_cast lambda_lt_one hb hk0 hk
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (le_of_lt hpos) hlt1

private lemma P23_eq_zero_of_mem_range_orthogonal {a b c : ℕ} {y : ThreeSpinSpace a b c}
    (hy : y ∈ (LinearMap.range (P23 a b c))ᗮ) :
    P23 a b c y = 0 := by
  apply ext_inner_left ℂ
  intro x
  rw [inner_zero_right, ← P23_isSymmetric a b c x y]
  exact hy (P23 a b c x) ⟨x, rfl⟩

lemma twoBondHamiltonian_apply_ePlus (a b c : ℕ) (g : GenIdx a b c) :
    twoBondHamiltonian a b c (ePlus a b c g) =
      ((1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) : ℝ) : ℂ) • ePlus a b c g := by
  unfold twoBondHamiltonian ePlus
  have hk_le : g.1.1 + 1 ≤ min a c := by have := g.1.2; omega
  rw [map_smul, LinearMap.add_apply, map_add, map_add, P12_apply_u12, P23_apply_u23,
    P12_apply_u23, P23_apply_u12, dite_eq_left hk_le, dite_eq_left hk_le]
  rw [smul_comm]
  congr 1
  have h1 : (⟨⟨g.1.1 + 1, by have := g.1.2; omega⟩,
      ⟨g.2.1, by have := g.2.2; dsimp; omega⟩⟩ : CGIdx (a + b) c) =
      ⟨⟨g.1.1 + 1, by have := g.1.2; omega⟩, ⟨g.2.1, by have := g.2.2; dsimp; omega⟩⟩ := rfl
  push_cast
  module

lemma twoBondHamiltonian_apply_eMinus (a b c : ℕ) (g : GenIdx a b c) :
    twoBondHamiltonian a b c (eMinus a b c g) =
      ((1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) : ℝ) : ℂ) • eMinus a b c g := by
  unfold twoBondHamiltonian eMinus
  have hk_le : g.1.1 + 1 ≤ min a c := by have := g.1.2; omega
  rw [map_smul, LinearMap.add_apply, map_sub, map_sub, P12_apply_u12, P23_apply_u23,
    P12_apply_u23, P23_apply_u12, dite_eq_left hk_le, dite_eq_left hk_le]
  rw [smul_comm]
  congr 1
  push_cast
  module

private lemma inner_u12_u12_of_ne_val {a b c : ℕ} {i j : CGIdx (a + b) c}
    (hne : i.1.1 ≠ j.1.1 ∨ i.2.1 ≠ j.2.1) : ⟪u12 a b c i, u12 a b c j⟫_ℂ = 0 := by
  have hij : i ≠ j := by
    intro h; subst h; rcases hne with h | h <;> exact h rfl
  have h := (orthonormal_iff_ite.mp (u12_orthonormal a b c)) i j
  rwa [ite_eq_right hij] at h

private lemma inner_u23_u23_of_ne_val {a b c : ℕ} {i j : CGIdx a (b + c)}
    (hne : i.1.1 ≠ j.1.1 ∨ i.2.1 ≠ j.2.1) : ⟪u23 a b c i, u23 a b c j⟫_ℂ = 0 := by
  have hij : i ≠ j := by
    intro h; subst h; rcases hne with h | h <;> exact h rfl
  have h := (orthonormal_iff_ite.mp (u23_orthonormal a b c)) i j
  rwa [ite_eq_right hij] at h

private lemma inner_u12_u23_of_ne_val {a b c : ℕ} {i : CGIdx (a + b) c} {j : CGIdx a (b + c)}
    (hne : i.1.1 ≠ j.1.1 ∨ i.2.1 ≠ j.2.1) : ⟪u12 a b c i, u23 a b c j⟫_ℂ = 0 := by
  rw [inner_u12_u23, ite_eq_right]
  rintro ⟨h1, h2⟩
  rcases hne with h | h <;> exact h (by assumption)

private lemma inner_u23_u12_of_ne_val {a b c : ℕ} {i : CGIdx a (b + c)} {j : CGIdx (a + b) c}
    (hne : i.1.1 ≠ j.1.1 ∨ i.2.1 ≠ j.2.1) : ⟪u23 a b c i, u12 a b c j⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_u12_u23_of_ne_val (hne.imp Ne.symm Ne.symm), map_zero]

private lemma inner_ePlus_ePlus {a b c : ℕ} (hb : 0 < b) (g1 g2 : GenIdx a b c) :
    ⟪ePlus a b c g1, ePlus a b c g2⟫_ℂ = if g1 = g2 then 1 else 0 := by
  by_cases heq : g1 = g2
  · subst heq
    rw [ite_eq_left rfl]
    unfold ePlus
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_add_left, inner_add_right, inner_add_right]
    have h11 : ⟪u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (u12_orthonormal a b c).1 _]; simp
    have h22 : ⟪u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (u23_orthonormal a b c).1 _]; simp
    have h12 : ⟪u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ =
        (Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ) := by
      rw [inner_u12_u23, ite_eq_left ⟨rfl, rfl⟩]
    have h21 : ⟪u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ =
        (Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ) := by
      rw [← inner_conj_symm, h12, Complex.conj_ofReal]
    rw [h11, h22, h12, h21]
    have hpos : 0 < 2 * (1 + Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ)) := by
      have := (sqrt_lambda_bounds a b c (g1.1.1 + 1) hb (Nat.succ_pos _) (by have := g1.1.2; omega)).1
      linarith
    have hsum : (1 + (Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ)) +
        ((Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ) + 1) =
        ((2 * (1 + Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hR : (Real.sqrt (2 * (1 + Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ))))⁻¹ *
        ((Real.sqrt (2 * (1 + Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ))))⁻¹ *
          (2 * (1 + Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ)))) = 1 := by
      have hsq := Real.mul_self_sqrt (le_of_lt hpos)
      have hne := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp
      linarith [hsq]
    rw [hR, Complex.ofReal_one]
  · rw [ite_eq_right heq]
    have hne : g1.1.1 + 1 ≠ g2.1.1 + 1 ∨ g1.2.1 ≠ g2.2.1 := by
      by_contra h
      push Not at h
      apply heq
      rcases g1 with ⟨⟨k1, hk1⟩, ⟨t1, ht1⟩⟩
      rcases g2 with ⟨⟨k2, hk2⟩, ⟨t2, ht2⟩⟩
      dsimp only at h
      have hk : k1 = k2 := by omega
      subst hk
      congr 1
      exact Fin.ext h.2
    unfold ePlus
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_u12_u12_of_ne_val hne, inner_u12_u23_of_ne_val hne,
      inner_u23_u12_of_ne_val hne, inner_u23_u23_of_ne_val hne]
    simp

private lemma inner_eMinus_eMinus {a b c : ℕ} (hb : 0 < b) (g1 g2 : GenIdx a b c) :
    ⟪eMinus a b c g1, eMinus a b c g2⟫_ℂ = if g1 = g2 then 1 else 0 := by
  by_cases heq : g1 = g2
  · subst heq
    rw [ite_eq_left rfl]
    unfold eMinus
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_sub_left, inner_sub_right, inner_sub_right]
    have h11 : ⟪u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (u12_orthonormal a b c).1 _]; simp
    have h22 : ⟪u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (u23_orthonormal a b c).1 _]; simp
    have h12 : ⟪u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ =
        (Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ) := by
      rw [inner_u12_u23, ite_eq_left ⟨rfl, rfl⟩]
    have h21 : ⟪u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ =
        (Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ) := by
      rw [← inner_conj_symm, h12, Complex.conj_ofReal]
    rw [h11, h22, h12, h21]
    have hpos : 0 < 2 * (1 - Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ)) := by
      have := (sqrt_lambda_bounds a b c (g1.1.1 + 1) hb (Nat.succ_pos _) (by have := g1.1.2; omega)).2
      linarith
    have hsum : (1 - (Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ)) -
        ((Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ) - 1) =
        ((2 * (1 - Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hR : (Real.sqrt (2 * (1 - Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ))))⁻¹ *
        ((Real.sqrt (2 * (1 - Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ))))⁻¹ *
          (2 * (1 - Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ)))) = 1 := by
      have hsq := Real.mul_self_sqrt (le_of_lt hpos)
      have hne := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp
      linarith [hsq]
    rw [hR, Complex.ofReal_one]
  · rw [ite_eq_right heq]
    have hne : g1.1.1 + 1 ≠ g2.1.1 + 1 ∨ g1.2.1 ≠ g2.2.1 := by
      by_contra h
      push Not at h
      apply heq
      rcases g1 with ⟨⟨k1, hk1⟩, ⟨t1, ht1⟩⟩
      rcases g2 with ⟨⟨k2, hk2⟩, ⟨t2, ht2⟩⟩
      dsimp only at h
      have hk : k1 = k2 := by omega
      subst hk
      congr 1
      exact Fin.ext h.2
    unfold eMinus
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_u12_u12_of_ne_val hne, inner_u12_u23_of_ne_val hne,
      inner_u23_u12_of_ne_val hne, inner_u23_u23_of_ne_val hne]
    simp

private lemma inner_ePlus_eMinus {a b c : ℕ} (g1 g2 : GenIdx a b c) :
    ⟪ePlus a b c g1, eMinus a b c g2⟫_ℂ = 0 := by
  by_cases heq : g1 = g2
  · subst heq
    unfold ePlus eMinus
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right]
    have h11 : ⟪u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (u12_orthonormal a b c).1 _]; simp
    have h22 : ⟪u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (u23_orthonormal a b c).1 _]; simp
    have h12 : ⟪u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ =
        (Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ) := by
      rw [inner_u12_u23, ite_eq_left ⟨rfl, rfl⟩]
    have h21 : ⟪u23 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩,
        u12 a b c ⟨⟨g1.1.1 + 1, by have := g1.1.2; omega⟩,
        ⟨g1.2.1, by have := g1.2.2; dsimp; omega⟩⟩⟫_ℂ =
        (Real.sqrt (lambda (g1.1.1 + 1) a b c : ℝ) : ℂ) := by
      rw [← inner_conj_symm, h12, Complex.conj_ofReal]
    rw [h11, h22, h12, h21]
    ring
  · have hne : g1.1.1 + 1 ≠ g2.1.1 + 1 ∨ g1.2.1 ≠ g2.2.1 := by
      by_contra h
      push Not at h
      apply heq
      rcases g1 with ⟨⟨k1, hk1⟩, ⟨t1, ht1⟩⟩
      rcases g2 with ⟨⟨k2, hk2⟩, ⟨t2, ht2⟩⟩
      dsimp only at h
      have hk : k1 = k2 := by omega
      subst hk
      congr 1
      exact Fin.ext h.2
    unfold ePlus eMinus
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      inner_u12_u12_of_ne_val hne, inner_u12_u23_of_ne_val hne,
      inner_u23_u12_of_ne_val hne, inner_u23_u23_of_ne_val hne]
    simp

lemma activeVec_orthonormal {a b c : ℕ} (hb : 0 < b) : Orthonormal ℂ (activeVec a b c) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  -- Helper: orthogonality from distinct k values
  have h0_eP : ∀ (t : Fin (a + b + c + 1)) (g : GenIdx a b c),
      ⟪u12 a b c ⟨⟨0, Nat.succ_pos _⟩, t⟩, ePlus a b c g⟫_ℂ = 0 := fun t g => by
    unfold ePlus
    rw [inner_smul_right, inner_add_right,
      inner_u12_u12_of_ne_val (Or.inl (by dsimp; omega)),
      inner_u12_u23_of_ne_val (Or.inl (by dsimp; omega))]
    simp
  have h0_eM : ∀ (t : Fin (a + b + c + 1)) (g : GenIdx a b c),
      ⟪u12 a b c ⟨⟨0, Nat.succ_pos _⟩, t⟩, eMinus a b c g⟫_ℂ = 0 := fun t g => by
    unfold eMinus
    rw [inner_smul_right, inner_sub_right,
      inner_u12_u12_of_ne_val (Or.inl (by dsimp; omega)),
      inner_u12_u23_of_ne_val (Or.inl (by dsimp; omega))]
    simp
  have heP_u12 : ∀ (g : GenIdx a b c) (i12 : {idx : CGIdx (a + b) c // min a c < idx.1.1}),
      ⟪ePlus a b c g, u12 a b c i12.1⟫_ℂ = 0 := fun g i12 => by
    unfold ePlus
    have hne : g.1.1 + 1 ≠ i12.1.1.1 := by have := g.1.2; have := i12.2; omega
    rw [inner_smul_left, inner_add_left,
      inner_u12_u12_of_ne_val (Or.inl hne), inner_u23_u12_of_ne_val (Or.inl hne)]
    simp
  have heM_u12 : ∀ (g : GenIdx a b c) (i12 : {idx : CGIdx (a + b) c // min a c < idx.1.1}),
      ⟪eMinus a b c g, u12 a b c i12.1⟫_ℂ = 0 := fun g i12 => by
    unfold eMinus
    have hne : g.1.1 + 1 ≠ i12.1.1.1 := by have := g.1.2; have := i12.2; omega
    rw [inner_smul_left, inner_sub_left,
      inner_u12_u12_of_ne_val (Or.inl hne), inner_u23_u12_of_ne_val (Or.inl hne)]
    simp
  have heP_u23 : ∀ (g : GenIdx a b c) (i23 : {idx : CGIdx a (b + c) // min a c < idx.1.1}),
      ⟪ePlus a b c g, u23 a b c i23.1⟫_ℂ = 0 := fun g i23 => by
    unfold ePlus
    have hne : g.1.1 + 1 ≠ i23.1.1.1 := by have := g.1.2; have := i23.2; omega
    rw [inner_smul_left, inner_add_left,
      inner_u12_u23_of_ne_val (Or.inl hne), inner_u23_u23_of_ne_val (Or.inl hne)]
    simp
  have heM_u23 : ∀ (g : GenIdx a b c) (i23 : {idx : CGIdx a (b + c) // min a c < idx.1.1}),
      ⟪eMinus a b c g, u23 a b c i23.1⟫_ℂ = 0 := fun g i23 => by
    unfold eMinus
    have hne : g.1.1 + 1 ≠ i23.1.1.1 := by have := g.1.2; have := i23.2; omega
    rw [inner_smul_left, inner_sub_left,
      inner_u12_u23_of_ne_val (Or.inl hne), inner_u23_u23_of_ne_val (Or.inl hne)]
    simp
  have hu12_u23_res : ∀ (i12 : {idx : CGIdx (a + b) c // min a c < idx.1.1})
      (i23 : {idx : CGIdx a (b + c) // min a c < idx.1.1}),
      ⟪u12 a b c i12.1, u23 a b c i23.1⟫_ℂ = 0 := fun i12 i23 => by
    rw [inner_u12_u23, ite_eq_right]
    rintro ⟨h1, _⟩
    have h1' : i12.1.1.1 ≤ min (a + b) c := Nat.lt_succ_iff.mp i12.1.1.2
    have h2' : i23.1.1.1 ≤ min a (b + c) := Nat.lt_succ_iff.mp i23.1.1.2
    have hlt := i12.2
    omega
  rcases i with t1 | ((g1 | g1) | (i12 | i23)) <;>
    rcases j with t2 | ((g2 | g2) | (j12 | j23)) <;>
    simp only [activeVec]
  · have h := (orthonormal_iff_ite.mp (u12_orthonormal a b c))
      ⟨⟨0, Nat.succ_pos _⟩, t1⟩ ⟨⟨0, Nat.succ_pos _⟩, t2⟩
    by_cases ht : t1 = t2
    · subst ht; simpa using h
    · rw [ite_eq_right (by intro heq; exact ht (Sum.inl.inj heq))]
      have hne : (⟨⟨0, Nat.succ_pos _⟩, t1⟩ : CGIdx (a + b) c) ≠ ⟨⟨0, Nat.succ_pos _⟩, t2⟩ := by
        intro heq; cases heq; exact ht rfl
      rwa [ite_eq_right hne] at h
  · rw [ite_eq_right (by simp)]; exact h0_eP t1 g2
  · rw [ite_eq_right (by simp)]; exact h0_eM t1 g2
  · rw [ite_eq_right (by simp)]; exact inner_u12_u12_of_ne_val (Or.inl (by have := j12.2; dsimp; omega))
  · rw [ite_eq_right (by simp)]; exact inner_u12_u23_of_ne_val (Or.inl (by have := j23.2; dsimp; omega))
  · rw [ite_eq_right (by simp), ← inner_conj_symm, h0_eP t2 g1, map_zero]
  · rw [inner_ePlus_ePlus hb g1 g2]; split_ifs with h1 h2 h2 <;> simp_all
  · rw [ite_eq_right (by simp)]; exact inner_ePlus_eMinus g1 g2
  · rw [ite_eq_right (by simp)]; exact heP_u12 g1 j12
  · rw [ite_eq_right (by simp)]; exact heP_u23 g1 j23
  · rw [ite_eq_right (by simp), ← inner_conj_symm, h0_eM t2 g1, map_zero]
  · rw [ite_eq_right (by simp), ← inner_conj_symm, inner_ePlus_eMinus g2 g1, map_zero]
  · rw [inner_eMinus_eMinus hb g1 g2]; split_ifs with h1 h2 h2 <;> simp_all
  · rw [ite_eq_right (by simp)]; exact heM_u12 g1 j12
  · rw [ite_eq_right (by simp)]; exact heM_u23 g1 j23
  · rw [ite_eq_right (by simp)]; exact inner_u12_u12_of_ne_val (Or.inl (by have := i12.2; dsimp; omega))
  · rw [ite_eq_right (by simp), ← inner_conj_symm, heP_u12 g2 i12, map_zero]
  · rw [ite_eq_right (by simp), ← inner_conj_symm, heM_u12 g2 i12, map_zero]
  · have h := (orthonormal_iff_ite.mp (u12_orthonormal a b c)) i12.1 j12.1
    rw [h]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by congr 3; exact Subtype.ext h1) h2
    · exact absurd (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h2)))) h1
    · rfl
  · rw [ite_eq_right (by simp)]; exact hu12_u23_res i12 j23
  · rw [ite_eq_right (by simp)]; exact inner_u23_u12_of_ne_val (Or.inl (by have := i23.2; dsimp; omega))
  · rw [ite_eq_right (by simp), ← inner_conj_symm, heP_u23 g2 i23, map_zero]
  · rw [ite_eq_right (by simp), ← inner_conj_symm, heM_u23 g2 i23, map_zero]
  · rw [ite_eq_right (by simp), ← inner_conj_symm, hu12_u23_res j12 i23, map_zero]
  · have h := (orthonormal_iff_ite.mp (u23_orthonormal a b c)) i23.1 j23.1
    rw [h]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by congr 3; exact Subtype.ext h1) h2
    · exact absurd (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h2)))) h1
    · rfl

lemma activeVec_mem_sup (a b c : ℕ) (i : ActiveIdx a b c) :
    activeVec a b c i ∈ LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c) := by
  have h12 : ∀ idx, u12 a b c idx ∈ LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c) :=
    fun idx => Submodule.mem_sup_left ⟨u12 a b c idx, P12_apply_u12 a b c idx⟩
  have h23 : ∀ idx, u23 a b c idx ∈ LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c) :=
    fun idx => Submodule.mem_sup_right ⟨u23 a b c idx, P23_apply_u23 a b c idx⟩
  rcases i with t | ((g | g) | (i12 | i23))
  · exact h12 _
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h12 _) (h23 _))
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h12 _) (h23 _))
  · exact h12 _
  · exact h23 _

lemma span_activeVec_eq_sup {a b c : ℕ} (hb : 0 < b) :
    Submodule.span ℂ (Set.range (activeVec a b c)) =
      LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact activeVec_mem_sup a b c i
  · rw [sup_le_iff, range_P12_eq_span_u12, range_P23_eq_span_u23, Submodule.span_le, Submodule.span_le]
    constructor
    · rintro _ ⟨idx, rfl⟩
      by_cases hk0 : idx.1.1 = 0
      · rcases idx with ⟨⟨k, hk⟩, t⟩
        dsimp only at hk0
        subst hk0
        exact Submodule.subset_span ⟨Sum.inl t, rfl⟩
      · by_cases hkle : idx.1.1 ≤ min a c
        · let g : GenIdx a b c :=
            ⟨⟨idx.1.1 - 1, by omega⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩
          let μ := Real.sqrt (lambda idx.1.1 a b c : ℝ)
          have hposP : 0 < 2 * (1 + μ) := by
            have := (sqrt_lambda_bounds a b c idx.1.1 hb (by omega) hkle).1
            linarith
          have hposM : 0 < 2 * (1 - μ) := by
            have := (sqrt_lambda_bounds a b c idx.1.1 hb (by omega) hkle).2
            linarith
          have hcomb : u12 a b c idx =
              ((2 : ℂ)⁻¹ * (Real.sqrt (2 * (1 + μ)) : ℂ)) • ePlus a b c g +
              ((2 : ℂ)⁻¹ * (Real.sqrt (2 * (1 - μ)) : ℂ)) • eMinus a b c g := by
            unfold ePlus eMinus
            have hk_eq : g.1.1 + 1 = idx.1.1 := by dsimp [g]; omega
            have hidx_eq :
                (⟨⟨g.1.1 + 1, by have := g.1.2; omega⟩,
                  ⟨g.2.1, by have := g.2.2; dsimp; omega⟩⟩ : CGIdx (a + b) c) = idx := by
              rcases idx with ⟨⟨k, hk⟩, ⟨t, ht⟩⟩
              dsimp only [g] at hk_eq ⊢
              congr 1
              · exact Fin.ext hk_eq
              · exact Fin.heq_ext_iff (by omega) |>.mpr rfl
            rw [smul_smul, smul_smul, hidx_eq]
            have hcP : (2 : ℂ)⁻¹ * (Real.sqrt (2 * (1 + μ)) : ℂ) *
                (((Real.sqrt (2 * (1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ))))⁻¹ : ℝ) : ℂ) =
                (2 : ℂ)⁻¹ := by
              rw [hk_eq]
              have hne : (Real.sqrt (2 * (1 + μ)) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hposP))
              rw [mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hne, mul_one]
            have hcM : (2 : ℂ)⁻¹ * (Real.sqrt (2 * (1 - μ)) : ℂ) *
                (((Real.sqrt (2 * (1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ))))⁻¹ : ℝ) : ℂ) =
                (2 : ℂ)⁻¹ := by
              rw [hk_eq]
              have hne : (Real.sqrt (2 * (1 - μ)) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hposM))
              rw [mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hne, mul_one]
            rw [hcP, hcM]
            module
          rw [hcomb]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl (Sum.inl g)), rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl (Sum.inr g)), rfl⟩))
        · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl ⟨idx, by omega⟩)), rfl⟩
    · rintro _ ⟨idx, rfl⟩
      by_cases hk0 : idx.1.1 = 0
      · rcases idx with ⟨⟨k, hk⟩, ⟨t, ht⟩⟩
        dsimp only at hk0 ht
        subst hk0
        have heq := u12_zero_eq_u23_zero a b c ⟨t, by omega⟩
        rw [← heq]
        exact Submodule.subset_span ⟨Sum.inl ⟨t, by omega⟩, rfl⟩
      · by_cases hkle : idx.1.1 ≤ min a c
        · let g : GenIdx a b c :=
            ⟨⟨idx.1.1 - 1, by omega⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩
          let μ := Real.sqrt (lambda idx.1.1 a b c : ℝ)
          have hposP : 0 < 2 * (1 + μ) := by
            have := (sqrt_lambda_bounds a b c idx.1.1 hb (by omega) hkle).1
            linarith
          have hposM : 0 < 2 * (1 - μ) := by
            have := (sqrt_lambda_bounds a b c idx.1.1 hb (by omega) hkle).2
            linarith
          have hcomb : u23 a b c idx =
              ((2 : ℂ)⁻¹ * (Real.sqrt (2 * (1 + μ)) : ℂ)) • ePlus a b c g -
              ((2 : ℂ)⁻¹ * (Real.sqrt (2 * (1 - μ)) : ℂ)) • eMinus a b c g := by
            unfold ePlus eMinus
            have hk_eq : g.1.1 + 1 = idx.1.1 := by dsimp [g]; omega
            have hidx_eq :
                (⟨⟨g.1.1 + 1, by have := g.1.2; omega⟩,
                  ⟨g.2.1, by have := g.2.2; dsimp; omega⟩⟩ : CGIdx a (b + c)) = idx := by
              rcases idx with ⟨⟨k, hk⟩, ⟨t, ht⟩⟩
              dsimp only [g] at hk_eq ⊢
              congr 1
              · exact Fin.ext hk_eq
              · exact Fin.heq_ext_iff (by omega) |>.mpr rfl
            rw [smul_smul, smul_smul, hidx_eq]
            have hcP : (2 : ℂ)⁻¹ * (Real.sqrt (2 * (1 + μ)) : ℂ) *
                (((Real.sqrt (2 * (1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ))))⁻¹ : ℝ) : ℂ) =
                (2 : ℂ)⁻¹ := by
              rw [hk_eq]
              have hne : (Real.sqrt (2 * (1 + μ)) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hposP))
              rw [mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hne, mul_one]
            have hcM : (2 : ℂ)⁻¹ * (Real.sqrt (2 * (1 - μ)) : ℂ) *
                (((Real.sqrt (2 * (1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ))))⁻¹ : ℝ) : ℂ) =
                (2 : ℂ)⁻¹ := by
              rw [hk_eq]
              have hne : (Real.sqrt (2 * (1 - μ)) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hposM))
              rw [mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hne, mul_one]
            rw [hcP, hcM]
            module
          rw [hcomb]
          exact Submodule.sub_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl (Sum.inl g)), rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl (Sum.inr g)), rfl⟩))
        · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr ⟨idx, by omega⟩)), rfl⟩

/-! ### Exact Dimension Counts and Complete Halmos `OrthonormalBasis` -/

lemma card_GenIdx (a b c : ℕ) :
    Fintype.card (GenIdx a b c) =
      min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) - (a + b + c + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => a + b + c - 2 * (k + 1) + 1) (min a c)]
  have hsum := sum_shared_dims a b c
  rw [Finset.sum_range_succ'] at hsum
  simp only [Nat.mul_zero, Nat.sub_zero] at hsum
  omega

private lemma card_unmatched_u12 (a b c : ℕ) :
    Fintype.card {idx : CGIdx (a + b) c // min a c < idx.1.1} =
      (a + b + 1) * (c + 1) - min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) := by
  have hcomp := Fintype.card_subtype_compl (fun idx : CGIdx (a + b) c => idx.1.1 ≤ min a c)
  have hle_eq : Fintype.card {idx : CGIdx (a + b) c // idx.1.1 ≤ min a c} =
      min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) := by
    have heq : {idx : CGIdx (a + b) c // idx.1.1 ≤ min a c} ≃
        (Σ k : Fin (min a c + 1), Fin (a + b + c - 2 * k.1 + 1)) :=
      { toFun := fun ⟨idx, hi⟩ =>
          ⟨⟨idx.1.1, Nat.lt_succ_of_le hi⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩
        invFun := fun ⟨k, t⟩ =>
          ⟨⟨⟨k.1, by have := k.2; omega⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩,
            Nat.lt_succ_iff.mp k.2⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => a + b + c - 2 * k + 1) (min a c + 1)]
    exact sum_shared_dims a b c
  have hnot_eq : Fintype.card {idx : CGIdx (a + b) c // min a c < idx.1.1} =
      Fintype.card {idx : CGIdx (a + b) c // ¬ idx.1.1 ≤ min a c} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun idx => by omega)
  have htot : Fintype.card (CGIdx (a + b) c) = (a + b + 1) * (c + 1) := by
    rw [card_CGIdx, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hnot_eq, hcomp, htot, hle_eq]

private lemma card_unmatched_u23 (a b c : ℕ) :
    Fintype.card {idx : CGIdx a (b + c) // min a c < idx.1.1} =
      (a + 1) * (b + c + 1) - min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) := by
  have hcomp := Fintype.card_subtype_compl (fun idx : CGIdx a (b + c) => idx.1.1 ≤ min a c)
  have hle_eq : Fintype.card {idx : CGIdx a (b + c) // idx.1.1 ≤ min a c} =
      min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) := by
    have heq : {idx : CGIdx a (b + c) // idx.1.1 ≤ min a c} ≃
        (Σ k : Fin (min a c + 1), Fin (a + b + c - 2 * k.1 + 1)) :=
      { toFun := fun ⟨idx, hi⟩ =>
          ⟨⟨idx.1.1, Nat.lt_succ_of_le hi⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩
        invFun := fun ⟨k, t⟩ =>
          ⟨⟨⟨k.1, by have := k.2; omega⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩,
            Nat.lt_succ_iff.mp k.2⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => a + b + c - 2 * k + 1) (min a c + 1)]
    exact sum_shared_dims a b c
  have hnot_eq : Fintype.card {idx : CGIdx a (b + c) // min a c < idx.1.1} =
      Fintype.card {idx : CGIdx a (b + c) // ¬ idx.1.1 ≤ min a c} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun idx => by omega)
  have htot : Fintype.card (CGIdx a (b + c)) = (a + 1) * (b + c + 1) := by
    rw [card_CGIdx, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hnot_eq, hcomp, htot, hle_eq]

lemma card_ActiveIdx (a b c : ℕ) :
    Fintype.card (ActiveIdx a b c) =
      (a + b + 1) * (c + 1) + (a + 1) * (b + c + 1) - (a + b + c + 1) := by
  simp only [Fintype.card_sum, Fintype.card_fin, card_GenIdx, card_unmatched_u12,
    card_unmatched_u23]
  have h1 : a + b + c + 1 ≤ min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) := by
    rw [le_min_iff]
    constructor <;> nlinarith
  have h2 : min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ≤ (a + b + 1) * (c + 1) :=
    min_le_left _ _
  have h3 : min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ≤ (a + 1) * (b + c + 1) :=
    min_le_right _ _
  omega

lemma finrank_sup_orthogonal_eq {a b c : ℕ} (hb : 0 < b) :
    Module.finrank ℂ (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ =
      a * c * (b - 1) := by
  have hsup : Module.finrank ℂ ↥(LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c)) =
      Fintype.card (ActiveIdx a b c) := by
    rw [← span_activeVec_eq_sup hb,
      finrank_span_eq_card (activeVec_orthonormal hb).linearIndependent]
  have hadd := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))
  have htot : Module.finrank ℂ (ThreeSpinSpace a b c) = (a + 1) * (b + 1) * (c + 1) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc]
  rw [hsup, card_ActiveIdx, htot] at hadd
  have hle : a + b + c + 1 ≤ (a + b + 1) * (c + 1) + (a + 1) * (b + c + 1) := by nlinarith
  have hbig : (a + b + 1) * (c + 1) + (a + 1) * (b + c + 1) - (a + b + c + 1) + a * c * (b - 1) =
      (a + 1) * (b + 1) * (c + 1) := by
    zify [hle, hb]
    ring
  omega

lemma halmosVec_orthonormal {a b c : ℕ} (hb : 0 < b) : Orthonormal ℂ (halmosVec a b c) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  cases i with
  | inl i1 =>
    cases j with
    | inl j1 =>
      have h := (orthonormal_iff_ite.mp (activeVec_orthonormal hb)) i1 j1
      by_cases hij : i1 = j1
      · subst hij; simpa [halmosVec] using h
      · rw [ite_eq_right (by intro heq; exact hij (Sum.inl.inj heq))]
        rw [ite_eq_right hij] at h
        exact h
    | inr k2 =>
      rw [ite_eq_right Sum.inl_ne_inr]
      have hmem1 := activeVec_mem_sup a b c i1
      have hmem2 := (stdOrthonormalBasis ℂ
        (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ k2).2
      exact hmem2 (activeVec a b c i1) hmem1
  | inr k1 =>
    cases j with
    | inl j1 =>
      rw [ite_eq_right Sum.inr_ne_inl, ← inner_conj_symm]
      have hmem2 := activeVec_mem_sup a b c j1
      have hmem1 := (stdOrthonormalBasis ℂ
        (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ k1).2
      simp only [halmosVec]
      rw [hmem1 (activeVec a b c j1) hmem2, map_zero]
    | inr k2 =>
      have h := (orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ
        (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ).orthonormal) k1 k2
      simpa [halmosVec] using h

lemma card_HalmosIdx {a b c : ℕ} (hb : 0 < b) :
    Fintype.card (HalmosIdx a b c) = Module.finrank ℂ (ThreeSpinSpace a b c) := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have hsup : Fintype.card (ActiveIdx a b c) =
      Module.finrank ℂ ↥(LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c)) := by
    rw [← span_activeVec_eq_sup hb,
      finrank_span_eq_card (activeVec_orthonormal hb).linearIndependent]
  rw [hsup]
  exact Submodule.finrank_add_finrank_orthogonal _

/-- Complete Halmos orthonormal eigenbasis of `ThreeSpinSpace a b c` for `P12 + P23`. -/
noncomputable def halmosBasis {a b c : ℕ} (hb : 0 < b) :
    OrthonormalBasis (HalmosIdx a b c) ℂ (ThreeSpinSpace a b c) :=
  mkOrthonormalBasisOfCard (halmosVec a b c) (halmosVec_orthonormal hb) (card_HalmosIdx hb)

lemma twoBondHamiltonian_apply_halmosBasis {a b c : ℕ} (hb : 0 < b) (i : HalmosIdx a b c) :
    twoBondHamiltonian a b c (halmosBasis hb i) =
      halmosEigval a b c i • halmosBasis hb i := by
  simp only [halmosBasis, mkOrthonormalBasisOfCard_apply]
  rcases i with (t | ((g | g) | (i12 | i23))) | k0
  · simp only [halmosVec, activeVec, halmosEigval, halmosEigvalR, twoBondHamiltonian,
      LinearMap.add_apply, P12_apply_u12]
    have heq := u12_zero_eq_u23_zero a b c t
    rw [heq, P23_apply_u23, ← heq]
    push_cast
    module
  · exact twoBondHamiltonian_apply_ePlus a b c g
  · exact twoBondHamiltonian_apply_eMinus a b c g
  · simp only [halmosVec, activeVec, halmosEigval, halmosEigvalR, twoBondHamiltonian,
      LinearMap.add_apply, P12_apply_u12, P23_apply_u12,
      dite_eq_right (show ¬ i12.1.1.1 ≤ min a c by have := i12.2; omega), add_zero]
    simp
  · simp only [halmosVec, activeVec, halmosEigval, halmosEigvalR, twoBondHamiltonian,
      LinearMap.add_apply, P12_apply_u23, P23_apply_u23,
      dite_eq_right (show ¬ i23.1.1.1 ≤ min a c by have := i23.2; omega), zero_add]
    simp
  · simp only [halmosVec, halmosEigval, halmosEigvalR, Complex.ofReal_zero, zero_smul,
      twoBondHamiltonian, LinearMap.add_apply]
    have hmem := (stdOrthonormalBasis ℂ
      (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ k0).2
    have h12 : P12 a b c (stdOrthonormalBasis ℂ
        (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ k0 : ThreeSpinSpace a b c) = 0 :=
      P12_eq_zero_of_mem_range_orthogonal fun x hx => hmem x (Submodule.mem_sup_left hx)
    have h23 : P23 a b c (stdOrthonormalBasis ℂ
        (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ k0 : ThreeSpinSpace a b c) = 0 :=
      P23_eq_zero_of_mem_range_orthogonal fun x hx => hmem x (Submodule.mem_sup_right hx)
    rw [h12, h23, add_zero]

/-! ### Eigenvalue Separation Helpers on `HalmosIdx a b c` -/

private lemma halmosEigvalR_pos_of_active {a b c : ℕ} (hb : 0 < b) (i : ActiveIdx a b c) :
    0 < halmosEigvalR a b c (Sum.inl i) := by
  rcases i with t | ((g | g) | (i12 | i23))
  · simp [halmosEigvalR]
  · simp only [halmosEigvalR]
    have := (sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1
    linarith
  · simp only [halmosEigvalR]
    have := (sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).2
    linarith
  · simp [halmosEigvalR]
  · simp [halmosEigvalR]

private lemma halmosEigvalR_ge_gap {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (i : ActiveIdx a b c) :
    1 - Real.sqrt (lambda 1 a b c : ℝ) ≤ halmosEigvalR a b c (Sum.inl i) := by
  have h1m : 1 ≤ min a c := by omega
  have hsqrt1 : 0 < Real.sqrt (lambda 1 a b c : ℝ) :=
    (sqrt_lambda_bounds a b c 1 hb Nat.zero_lt_one h1m).1
  rcases i with t | ((g | g) | (i12 | i23))
  · simp only [halmosEigvalR]; linarith
  · simp only [halmosEigvalR]
    have := (sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1
    linarith
  · simp only [halmosEigvalR]
    have hk_le : g.1.1 + 1 ≤ min a c := by have := g.1.2; omega
    have hlam_le : (lambda (g.1.1 + 1) a b c : ℝ) ≤ (lambda 1 a b c : ℝ) := by
      rcases Nat.eq_or_lt_of_le (show 1 ≤ g.1.1 + 1 by omega) with h1 | hlt
      · rw [← h1]
      · exact_mod_cast le_of_lt (lambda_strictAnti hb hlt hk_le)
    have hsqrt_le : Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) ≤ Real.sqrt (lambda 1 a b c : ℝ) :=
      Real.sqrt_le_sqrt hlam_le
    linarith
  · simp only [halmosEigvalR]; linarith
  · simp only [halmosEigvalR]; linarith

/-! ### Exact Multiplicities and Headline Halmos Two-Bond AKLT Gap Theorem -/

/-- Exact eigenvalue-`1` multiplicity of `twoBondHamiltonian a b c`: `b * (max a c - min a c)`. -/
theorem finrank_eigenspace_one_twoBondHamiltonian (a b c : ℕ) (hb : 0 < b) :
    Module.finrank ℂ ((twoBondHamiltonian a b c).eigenspace 1) = b * (max a c - min a c) := by
  classical
  rw [finrank_eigenspace_of_eigenbasis (halmosBasis hb) _ (halmosEigval a b c)
    (twoBondHamiltonian_apply_halmosBasis hb)]
  have heq : {i : HalmosIdx a b c // halmosEigval a b c i = 1} ≃
      ({idx : CGIdx (a + b) c // min a c < idx.1.1} ⊕
       {idx : CGIdx a (b + c) // min a c < idx.1.1}) :=
    { toFun := fun ⟨i, hi⟩ =>
        match i, hi with
        | Sum.inl (Sum.inr (Sum.inr x)), _ => x
        | Sum.inl (Sum.inl _), hi => by
          exfalso
          simp [halmosEigval, halmosEigvalR] at hi
        | Sum.inl (Sum.inr (Sum.inl (Sum.inl g))), hi => by
          exfalso
          have h1 : 1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 1 :=
            Complex.ofReal_injective (by simpa [halmosEigval, halmosEigvalR] using hi)
          have := (sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1
          linarith
        | Sum.inl (Sum.inr (Sum.inl (Sum.inr g))), hi => by
          exfalso
          have h1 : 1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 1 :=
            Complex.ofReal_injective (by simpa [halmosEigval, halmosEigvalR] using hi)
          have := (sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1
          linarith
        | Sum.inr _, hi => by
          exfalso
          simp [halmosEigval, halmosEigvalR] at hi
      invFun := fun x => ⟨Sum.inl (Sum.inr (Sum.inr x)), by
        cases x <;> simp [halmosEigval, halmosEigvalR]⟩
      left_inv := by
        rintro ⟨i, hi⟩
        rcases i with (t | ((g | g) | x)) | k0
        · exfalso
          simp [halmosEigval, halmosEigvalR] at hi
        · exfalso
          have h1 : 1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 1 :=
            Complex.ofReal_injective (by simpa [halmosEigval, halmosEigvalR] using hi)
          have := (sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1
          linarith
        · exfalso
          have h1 : 1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 1 :=
            Complex.ofReal_injective (by simpa [halmosEigval, halmosEigvalR] using hi)
          have := (sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1
          linarith
        · rfl
        · exfalso
          simp [halmosEigval, halmosEigvalR] at hi
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_sum, card_unmatched_u12, card_unmatched_u23]
  rcases le_total a c with hac | hca
  · have hmin : (a + 1) * (b + c + 1) ≤ (a + b + 1) * (c + 1) := by nlinarith
    rw [min_eq_right hmin, min_eq_left hac, max_eq_right hac, Nat.sub_self, add_zero]
    zify [hmin, hac]
    ring
  · have hmin : (a + b + 1) * (c + 1) ≤ (a + 1) * (b + c + 1) := by nlinarith
    rw [min_eq_left hmin, min_eq_right hca, max_eq_left hca, Nat.sub_self, zero_add]
    zify [hmin, hca]
    ring

/-- Halmos two-bond AKLT spectral gap and exact full spectrum of `H_{123} = P_{12} + P_{23}`. -/
theorem halmos_two_bond_aklt_gap (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let H := twoBondHamiltonian a b c
    let m := min a c
    let gap : ℝ := 1 - Real.sqrt (lambda 1 a b c : ℝ)
    Module.finrank ℂ (LinearMap.ker H) = a * c * (b - 1) ∧
    (H.HasEigenvalue 0 ↔ 2 ≤ b) ∧
    Module.finrank ℂ (H.eigenspace 2) = a + b + c + 1 ∧
    (∀ k ∈ Finset.Icc 1 m,
      Module.finrank ℂ (H.eigenspace ((1 + Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)) =
        a + b + c - 2 * k + 1 ∧
      Module.finrank ℂ (H.eigenspace ((1 - Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)) =
        a + b + c - 2 * k + 1) ∧
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) gap ∧
    (2 ≤ b → IsLeast {μ : ℝ | μ ∈ realEigenvalues H ∧ 0 < μ} gap ∧ (0 : ℝ) ∈ realEigenvalues H) := by
  classical
  dsimp only
  have hker_eq : LinearMap.ker (twoBondHamiltonian a b c) = (twoBondHamiltonian a b c).eigenspace 0 := by
    ext x
    simp
  have hker_dim : Module.finrank ℂ (LinearMap.ker (twoBondHamiltonian a b c)) = a * c * (b - 1) := by
    rw [hker_eq, finrank_eigenspace_of_eigenbasis (halmosBasis hb) _ (halmosEigval a b c)
      (twoBondHamiltonian_apply_halmosBasis hb)]
    have heq : {i : HalmosIdx a b c // halmosEigval a b c i = 0} ≃
        Fin (Module.finrank ℂ (LinearMap.range (P12 a b c) ⊔ LinearMap.range (P23 a b c))ᗮ) :=
      { toFun := fun ⟨i, hi⟩ =>
          match i, hi with
          | Sum.inr k0, _ => k0
          | Sum.inl i1, hi => by
            exfalso
            have h0 : halmosEigvalR a b c (Sum.inl i1) = 0 :=
              Complex.ofReal_injective (by simpa [halmosEigval] using hi)
            linarith [halmosEigvalR_pos_of_active hb i1]
        invFun := fun k0 => ⟨Sum.inr k0, by simp [halmosEigval, halmosEigvalR]⟩
        left_inv := by
          rintro ⟨i, hi⟩
          cases i with
          | inl i1 =>
            exfalso
            have h0 : halmosEigvalR a b c (Sum.inl i1) = 0 :=
              Complex.ofReal_injective (by simpa [halmosEigval] using hi)
            linarith [halmosEigvalR_pos_of_active hb i1]
          | inr k0 => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin, finrank_sup_orthogonal_eq hb]
  have hzero_iff : (twoBondHamiltonian a b c).HasEigenvalue 0 ↔ 2 ≤ b := by
    have heq : (twoBondHamiltonian a b c).HasEigenvalue 0 ↔
        (twoBondHamiltonian a b c).eigenspace 0 ≠ ⊥ := Iff.rfl
    rw [heq, ne_eq, ← Submodule.finrank_eq_zero (R := ℂ), ← hker_eq, hker_dim]
    constructor
    · intro hne
      by_contra hlt
      have hb1 : b = 1 := by omega
      exact hne (by simp [hb1])
    · intro hb2
      have : 0 < a * c * (b - 1) := by
        have : 0 < b - 1 := by omega
        positivity
      exact Nat.ne_of_gt this
  have hgap_least : IsLeast
      (realEigenvalues (twoBondHamiltonian a b c) ∩ Set.Ioi 0)
      (1 - Real.sqrt (lambda 1 a b c : ℝ)) := by
    have h1m : 1 ≤ min a c := by omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (twoBondHamiltonian a b c).HasEigenvalue ((1 - Real.sqrt (lambda 1 a b c : ℝ) : ℝ) : ℂ)
      rw [hasEigenvalue_iff_of_eigenbasis (halmosBasis hb) _ (halmosEigval a b c)
        (twoBondHamiltonian_apply_halmosBasis hb)]
      refine ⟨Sum.inl (Sum.inr (Sum.inl (Sum.inr ⟨⟨0, by omega⟩, ⟨0, by dsimp; omega⟩⟩))), ?_⟩
      simp [halmosEigval, halmosEigvalR]
    · rw [Set.mem_Ioi]
      have := (sqrt_lambda_bounds a b c 1 hb Nat.zero_lt_one h1m).2
      linarith
    · rintro μ ⟨hμ_eig, hμ_pos⟩
      rw [Set.mem_Ioi] at hμ_pos
      change (twoBondHamiltonian a b c).HasEigenvalue (μ : ℂ) at hμ_eig
      rw [hasEigenvalue_iff_of_eigenbasis (halmosBasis hb) _ (halmosEigval a b c)
        (twoBondHamiltonian_apply_halmosBasis hb)] at hμ_eig
      obtain ⟨i, hi⟩ := hμ_eig
      have hμ_eq : halmosEigvalR a b c i = μ := Complex.ofReal_injective hi
      cases i with
      | inl i1 =>
        rw [← hμ_eq]
        exact halmosEigvalR_ge_gap ha hb hc i1
      | inr _ =>
        simp only [halmosEigvalR] at hμ_eq
        linarith
  refine ⟨hker_dim, hzero_iff, ?_, ?_, hgap_least, ?_⟩
  · -- Eigenvalue 2 multiplicity = a + b + c + 1
    rw [finrank_eigenspace_of_eigenbasis (halmosBasis hb) _ (halmosEigval a b c)
      (twoBondHamiltonian_apply_halmosBasis hb)]
    have heq : {i : HalmosIdx a b c // halmosEigval a b c i = 2} ≃ Fin (a + b + c + 1) :=
      { toFun := fun ⟨i, hi⟩ =>
          match i, hi with
          | Sum.inl (Sum.inl t), _ => t
          | Sum.inl (Sum.inr (Sum.inl (Sum.inl g))), hi => by
            exfalso
            have h1 : 1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 2 :=
              Complex.ofReal_injective (by simpa [halmosEigval, halmosEigvalR] using hi)
            have := (sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).2
            linarith
          | Sum.inl (Sum.inr (Sum.inl (Sum.inr g))), hi => by
            exfalso
            have h1 : 1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 2 :=
              Complex.ofReal_injective (by simpa [halmosEigval, halmosEigvalR] using hi)
            have := (sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1
            linarith
          | Sum.inl (Sum.inr (Sum.inr (Sum.inl _))), hi => by
            exfalso
            simp [halmosEigval, halmosEigvalR] at hi
          | Sum.inl (Sum.inr (Sum.inr (Sum.inr _))), hi => by
            exfalso
            simp [halmosEigval, halmosEigvalR] at hi
          | Sum.inr _, hi => by
            exfalso
            simp [halmosEigval, halmosEigvalR] at hi
        invFun := fun t => ⟨Sum.inl (Sum.inl t), by simp [halmosEigval, halmosEigvalR]⟩
        left_inv := by
          rintro ⟨i, hi⟩
          rcases i with (t | ((g | g) | (i12 | i23))) | k0
          · rfl
          · exfalso
            have h1 : 1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 2 :=
              Complex.ofReal_injective (by simpa [halmosEigval, halmosEigvalR] using hi)
            linarith [(sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).2]
          · exfalso
            have h1 : 1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 2 :=
              Complex.ofReal_injective (by simpa [halmosEigval, halmosEigvalR] using hi)
            linarith [(sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1]
          · exfalso
            simp [halmosEigval, halmosEigvalR] at hi
          · exfalso
            simp [halmosEigval, halmosEigvalR] at hi
          · exfalso
            simp [halmosEigval, halmosEigvalR] at hi
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  · -- Paired eigenvalues 1 ± √(lambda k) for 1 ≤ k ≤ min a c
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hkm⟩ := hk
    have hsqrt_k := sqrt_lambda_bounds a b c k hb (by omega) hkm
    constructor
    · rw [finrank_eigenspace_of_eigenbasis (halmosBasis hb) _ (halmosEigval a b c)
        (twoBondHamiltonian_apply_halmosBasis hb)]
      have heq : {i : HalmosIdx a b c // halmosEigval a b c i =
            ((1 + Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)} ≃ Fin (a + b + c - 2 * k + 1) :=
        { toFun := fun ⟨i, hi⟩ =>
            match i, hi with
            | Sum.inl (Sum.inr (Sum.inl (Sum.inl g))), hi =>
              have hR : 1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) =
                  1 + Real.sqrt (lambda k a b c : ℝ) :=
                Complex.ofReal_injective hi
              have hsq : (lambda (g.1.1 + 1) a b c : ℝ) = (lambda k a b c : ℝ) := by
                have h1 : Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = Real.sqrt (lambda k a b c : ℝ) := by
                  linarith
                have h2 := congrArg (fun x => x ^ 2) h1
                rw [Real.sq_sqrt (by exact_mod_cast le_of_lt (lambda_pos (by have := g.1.2; omega))),
                  Real.sq_sqrt (by exact_mod_cast le_of_lt (lambda_pos hkm))] at h2
                exact h2
              have hk_eq : g.1.1 + 1 = k :=
                lambda_inj hb (by have := g.1.2; omega) hkm (Rat.cast_injective hsq)
              ⟨g.2.1, by have := g.2.2; omega⟩
            | Sum.inl (Sum.inl _), hi => by
              exfalso
              have : (2 : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.2]
            | Sum.inl (Sum.inr (Sum.inl (Sum.inr g))), hi => by
              exfalso
              have : 1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) :=
                Complex.ofReal_injective hi
              linarith [(sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1, hsqrt_k.1]
            | Sum.inl (Sum.inr (Sum.inr (Sum.inl _))), hi => by
              exfalso
              have : (1 : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            | Sum.inl (Sum.inr (Sum.inr (Sum.inr _))), hi => by
              exfalso
              have : (1 : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            | Sum.inr _, hi => by
              exfalso
              have : (0 : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
          invFun := fun t =>
            ⟨Sum.inl (Sum.inr (Sum.inl (Sum.inl ⟨⟨k - 1, by omega⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩))),
              by
                simp only [halmosEigval, halmosEigvalR]
                have hk' : k - 1 + 1 = k := by omega
                rw [hk']⟩
          left_inv := by
            rintro ⟨i, hi⟩
            rcases i with (t | ((g | g) | (i12 | i23))) | k0
            · exfalso
              have : (2 : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.2]
            · have hR : 1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) =
                  1 + Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              have hsq : (lambda (g.1.1 + 1) a b c : ℝ) = (lambda k a b c : ℝ) := by
                have h1 : Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = Real.sqrt (lambda k a b c : ℝ) := by
                  linarith
                have h2 := congrArg (fun x => x ^ 2) h1
                rw [Real.sq_sqrt (by exact_mod_cast le_of_lt (lambda_pos (by have := g.1.2; omega))),
                  Real.sq_sqrt (by exact_mod_cast le_of_lt (lambda_pos hkm))] at h2
                exact h2
              have hk_eq : g.1.1 + 1 = k :=
                lambda_inj hb (by have := g.1.2; omega) hkm (Rat.cast_injective hsq)
              apply Subtype.ext
              dsimp only
              congr 4
              rcases g with ⟨⟨k1, hk1'⟩, ⟨t1, ht1'⟩⟩
              dsimp only at hk_eq ⊢
              have hk_sub : k - 1 = k1 := by omega
              subst hk_sub
              rfl
            · exfalso
              have : 1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) :=
                Complex.ofReal_injective hi
              linarith [(sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1, hsqrt_k.1]
            · exfalso
              have : (1 : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            · exfalso
              have : (1 : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            · exfalso
              have : (0 : ℝ) = 1 + Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_fin]
    · rw [finrank_eigenspace_of_eigenbasis (halmosBasis hb) _ (halmosEigval a b c)
        (twoBondHamiltonian_apply_halmosBasis hb)]
      have heq : {i : HalmosIdx a b c // halmosEigval a b c i =
            ((1 - Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)} ≃ Fin (a + b + c - 2 * k + 1) :=
        { toFun := fun ⟨i, hi⟩ =>
            match i, hi with
            | Sum.inl (Sum.inr (Sum.inl (Sum.inr g))), hi =>
              have hR : 1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) =
                  1 - Real.sqrt (lambda k a b c : ℝ) :=
                Complex.ofReal_injective hi
              have hsq : (lambda (g.1.1 + 1) a b c : ℝ) = (lambda k a b c : ℝ) := by
                have h1 : Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = Real.sqrt (lambda k a b c : ℝ) := by
                  linarith
                have h2 := congrArg (fun x => x ^ 2) h1
                rw [Real.sq_sqrt (by exact_mod_cast le_of_lt (lambda_pos (by have := g.1.2; omega))),
                  Real.sq_sqrt (by exact_mod_cast le_of_lt (lambda_pos hkm))] at h2
                exact h2
              have hk_eq : g.1.1 + 1 = k :=
                lambda_inj hb (by have := g.1.2; omega) hkm (Rat.cast_injective hsq)
              ⟨g.2.1, by have := g.2.2; omega⟩
            | Sum.inl (Sum.inl _), hi => by
              exfalso
              have : (2 : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            | Sum.inl (Sum.inr (Sum.inl (Sum.inl g))), hi => by
              exfalso
              have : 1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) :=
                Complex.ofReal_injective hi
              linarith [(sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1, hsqrt_k.1]
            | Sum.inl (Sum.inr (Sum.inr (Sum.inl _))), hi => by
              exfalso
              have : (1 : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            | Sum.inl (Sum.inr (Sum.inr (Sum.inr _))), hi => by
              exfalso
              have : (1 : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            | Sum.inr _, hi => by
              exfalso
              have : (0 : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.2]
          invFun := fun t =>
            ⟨Sum.inl (Sum.inr (Sum.inl (Sum.inr ⟨⟨k - 1, by omega⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩))),
              by
                simp only [halmosEigval, halmosEigvalR]
                have hk' : k - 1 + 1 = k := by omega
                rw [hk']⟩
          left_inv := by
            rintro ⟨i, hi⟩
            rcases i with (t | ((g | g) | (i12 | i23))) | k0
            · exfalso
              have : (2 : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            · exfalso
              have : 1 + Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) :=
                Complex.ofReal_injective hi
              linarith [(sqrt_lambda_bounds a b c (g.1.1 + 1) hb (Nat.succ_pos _) (by have := g.1.2; omega)).1, hsqrt_k.1]
            · have hR : 1 - Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) =
                  1 - Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              have hsq : (lambda (g.1.1 + 1) a b c : ℝ) = (lambda k a b c : ℝ) := by
                have h1 : Real.sqrt (lambda (g.1.1 + 1) a b c : ℝ) = Real.sqrt (lambda k a b c : ℝ) := by
                  linarith
                have h2 := congrArg (fun x => x ^ 2) h1
                rw [Real.sq_sqrt (by exact_mod_cast le_of_lt (lambda_pos (by have := g.1.2; omega))),
                  Real.sq_sqrt (by exact_mod_cast le_of_lt (lambda_pos hkm))] at h2
                exact h2
              have hk_eq : g.1.1 + 1 = k :=
                lambda_inj hb (by have := g.1.2; omega) hkm (Rat.cast_injective hsq)
              apply Subtype.ext
              dsimp only
              congr 4
              rcases g with ⟨⟨k1, hk1'⟩, ⟨t1, ht1'⟩⟩
              dsimp only at hk_eq ⊢
              have hk_sub : k - 1 = k1 := by omega
              subst hk_sub
              rfl
            · exfalso
              have : (1 : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            · exfalso
              have : (1 : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.1]
            · exfalso
              have : (0 : ℝ) = 1 - Real.sqrt (lambda k a b c : ℝ) := Complex.ofReal_injective hi
              linarith [hsqrt_k.2]
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_fin]
  · intro hb2
    refine ⟨?_, ?_⟩
    · exact hgap_least
    · change (twoBondHamiltonian a b c).HasEigenvalue ((0 : ℝ) : ℂ)
      rw [Complex.ofReal_zero]
      exact hzero_iff.mpr hb2

end AKLT
