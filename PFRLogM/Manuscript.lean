module

public import PFRLogM.Order
public import PFRLogM.Inverse.Polynomial

@[expose] public section

namespace PFRLogM
open scoped Pointwise

/-- The two constants and the covering conclusion of the logarithmic theorem. -/
theorem paper_logm {m : ℕ} (hm : 2 ≤ m) :
    (Real.logb 2 (Nat.sqrt m) ≤ B m ∧ B m ≤ 188*(Nat.clog 2 m:ℝ)-73) ∧
    (Real.logb 2 (Nat.sqrt m) ≤ Bplus m ∧ Bplus m ≤ 188*(Nat.clog 2 m:ℝ)-73) ∧
    ∀ {G : Type} [AddCommGroup G] [DecidableEq G], HasTorsion m G →
      ∀ {A : Finset G}, A.Nonempty → ∀ {K : ℝ},
        ((A+A).card:ℝ) ≤ K*A.card ∨ ((A-A).card:ℝ) ≤ K*A.card →
        ∃ (H : AddSubgroup G) (X : Finset G), Finite H ∧ Nat.card H ≤ A.card ∧
          (X.card:ℝ) ≤ maxPrimeFactor m * K^(188*(Nat.clog 2 m:ℝ)-72) ∧
          (maxPrimeFactor m:ℝ) * K^(188*(Nat.clog 2 m:ℝ)-72) ≤ m * K^(188*(Nat.clog 2 m:ℝ)-72) ∧
          ∀ a ∈ A, ∃ x ∈ X, a-x ∈ H := by
  refine ⟨(log_constants hm).1,(log_constants hm).2,?_⟩
  intro G _ _ ht A ha K hd
  obtain ⟨H,X,hf,hs,hx,h⟩ := log_cover_ambient hm ht ha hd
  have hp : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hk : 0 ≤ K := by
    apply nonneg_of_mul_nonneg_left _ hp
    exact hd.elim (fun h => (Nat.cast_nonneg _).trans h) (fun h => (Nat.cast_nonneg _).trans h)
  exact ⟨H,X,hf,hs,hx,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr maxPrimeFactor_le)
    (Real.rpow_nonneg hk _),h⟩

/-- The three constants and the subspace covering conclusion in characteristic three. -/
theorem paper_ternary :
    (B 3 ≤ 747/50 ∧ Bplus 3 ≤ 747/50 ∧ cKL 3 ≤ 747/50) ∧
    ∀ {n : ℕ} {A : Finset (Fin n → ZMod 3)}, A.Nonempty → ∀ {K : ℝ},
      ((A+A).card:ℝ) ≤ K*A.card ∨ ((A-A).card:ℝ) ≤ K*A.card →
      ∃ (H : Submodule (ZMod 3) (Fin n → ZMod 3)) (X : Finset (Fin n → ZMod 3)),
        Nat.card H ≤ A.card ∧ (X.card:ℝ) ≤ 3*K^(797/50:ℝ) ∧
        ∀ a ∈ A, ∃ x ∈ X, a-x ∈ H := by
  refine ⟨ternary_constants,?_⟩
  intro n A ha K hd
  obtain ⟨H,X,_,hs,hx,h⟩ := ternary_cover_ambient Inverse.vector_torsion ha hd
  exact ⟨AddSubgroup.toZModSubmodule 3 H,X,hs,hx,h⟩

namespace Inverse

/-- The inverse theorem's input inequality is attained by the constant function. -/
theorem cube_one (p n : ℕ) [Fact p.Prime] : cube (fun _ : V p n => (1:ℂ)) = 1 := by
  simp [cube,deriv]

/-- Relation to the complex exponential for integer representatives. -/
theorem expc_int {p : ℕ} [Fact p.Prime] (j : ℤ) :
    expc (j : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * (-j) / p) := by
  simpa only [expc,Int.cast_neg] using ZMod.stdAddChar_coe (N := p) (-j)

/-- Evaluate the negative Fourier character on the natural representative. -/
theorem expc_val {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    expc a = Complex.exp (2 * Real.pi * Complex.I * (-a.val : ℂ) / p) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using expc_int (p := p) (a.val : ℤ)

end Inverse
end PFRLogM
