module

public import PFRLogM.Logarithmic
public import PFRLogM.KL

@[expose] public section

/-!
The constants are infima over universal bounds. For each fixed finite input
there are finitely many candidate subgroups. Minimizing over them before passing
to the infimum proves that each coefficient is itself valid.
-/

namespace PFRLogM
noncomputable section

def B (m : ℕ) := sInf {b : ℝ | ValidDiagBound.{0} m b}
def Bplus (m : ℕ) := sInf {b : ℝ | ValidSumBound.{0} m b}

def ValidKLBound (m : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G], HasTorsion m G → ∀ P : Dist G,
    ∃ S : AddSubgroup G, 2 * klPenalty P (Dist.uniformSubgroup S) ≤
      b * min (ruzsaDist P P) (ruzsaDist P P.neg)

def cKL (m : ℕ) := sInf {b : ℝ | ValidKLBound m b}

theorem inf_subgroup {G : Type} [AddCommGroup G] [Fintype G]
    (F : AddSubgroup G → ℝ) {s : Set ℝ} (hs : s.Nonempty)
    {p d : ℝ} (hd : 0 ≤ d) (h : ∀ b ∈ s, ∃ S, F S ≤ p + b*d) :
    ∃ S, F S ≤ p + sInf s*d := by
  classical
  have : Finite (AddSubgroup G) :=
    Finite.of_injective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  let _ := Fintype.ofFinite (AddSubgroup G)
  obtain ⟨S,_,hS⟩ := Finset.exists_min_image Finset.univ F ⟨⊥,Finset.mem_univ _⟩
  have hh (b : ℝ) (hb : b ∈ s) : F S ≤ p + b*d := by
    obtain ⟨T,hT⟩ := h b hb
    exact (hS T (Finset.mem_univ _)).trans hT
  refine ⟨S,?_⟩
  rcases hd.eq_or_lt with he|he
  · obtain ⟨b,hb⟩ := hs
    simpa [← he] using hh b hb
  · rw [← sub_le_iff_le_add',← div_le_iff₀ he]
    exact le_csInf hs (fun b hb => (div_le_iff₀ he).mpr (sub_le_iff_le_add'.mpr (hh b hb)))

variable {m : ℕ}

theorem least_B (hm : 2 ≤ m) : IsLeast {b | ValidDiagBound.{0} m b} (B m) := by
  have h : {b | ValidDiagBound.{0} m b}.Nonempty := ⟨_,(log_upper hm).1⟩
  have hl : ∀ b ∈ {b | ValidDiagBound.{0} m b}, 0 ≤ b := fun _ h => h.1
  refine ⟨⟨le_csInf h hl,?_⟩,fun b hb => csInf_le ⟨0,fun _ => hl _⟩ hb⟩
  intro G _ _ ht τ hτ X
  exact inf_subgroup (fun S => 2 * τ (Dist.uniformSubgroup S)) h (ruzsaDist_nonneg _ _)
    (fun _ hb => hb.2 G ht τ hτ X)

theorem least_Bplus (hm : 2 ≤ m) : IsLeast {b | ValidSumBound.{0} m b} (Bplus m) := by
  have h : {b | ValidSumBound.{0} m b}.Nonempty := ⟨_,(log_upper hm).2⟩
  have hl : ∀ b ∈ {b | ValidSumBound.{0} m b}, 0 ≤ b := fun _ h => h.1
  refine ⟨⟨le_csInf h hl,?_⟩,fun b hb => csInf_le ⟨0,fun _ => hl _⟩ hb⟩
  intro G _ _ ht τ hτ X
  exact inf_subgroup (fun S => 2 * τ (Dist.uniformSubgroup S)) h (ruzsaDist_nonneg _ _)
    (fun _ hb => hb.2 G ht τ hτ X)

theorem validKL_of_both {b : ℝ} (h : ValidDiagBound.{0} m b ∧ ValidSumBound.{0} m b) :
    ValidKLBound m b := by
  refine ⟨h.1.1,?_⟩
  intro G _ _ ht P
  rcases le_total (ruzsaDist P P) (ruzsaDist P P.neg) with hd|hd
  · rw [min_eq_left hd]
    simpa only [klPenalty_self,mul_zero,zero_add] using
      h.1.2 G ht (klPenalty P) (klPenalty_twoSidedAdmissible P) P
  · rw [min_eq_right hd]
    simpa only [klPenalty_self,mul_zero,zero_add] using
      h.2.2 G ht (klPenalty P) (klPenalty_twoSidedAdmissible P) P

theorem least_cKL (hm : 2 ≤ m) : IsLeast {b | ValidKLBound m b} (cKL m) := by
  have h : {b | ValidKLBound m b}.Nonempty := ⟨_,validKL_of_both (log_upper hm)⟩
  have hl : ∀ b ∈ {b | ValidKLBound m b}, 0 ≤ b := fun _ h => h.1
  refine ⟨⟨le_csInf h hl,?_⟩,fun b hb => csInf_le ⟨0,fun _ => hl _⟩ hb⟩
  intro G _ _ ht P
  have hd := le_min (ruzsaDist_nonneg P P) (ruzsaDist_nonneg P P.neg)
  simpa only [zero_add,cKL] using inf_subgroup (fun S => 2 * klPenalty P (Dist.uniformSubgroup S))
    h (p := 0) hd (fun b hb => by rw [zero_add]; exact hb.2 G ht P)

theorem log_constants (hm : 2 ≤ m) :
    (Real.logb 2 (Nat.sqrt m) ≤ B m ∧ B m ≤ 188 * (Nat.clog 2 m : ℝ) - 73) ∧
    (Real.logb 2 (Nat.sqrt m) ≤ Bplus m ∧ Bplus m ≤ 188 * (Nat.clog 2 m : ℝ) - 73) :=
  ⟨⟨universal_lower_bound m hm _ (Or.inl (least_B hm).1), (least_B hm).2 (log_upper hm).1⟩,
   ⟨universal_lower_bound m hm _ (Or.inr (least_Bplus hm).1), (least_Bplus hm).2 (log_upper hm).2⟩⟩

theorem ternary_constants : B 3 ≤ 747/50 ∧ Bplus 3 ≤ 747/50 ∧ cKL 3 ≤ 747/50 :=
  ⟨(least_B (by decide : 2 ≤ 3)).2 ternary_upper.1,
    (least_Bplus (by decide : 2 ≤ 3)).2 ternary_upper.2,
    (least_cKL (by decide : 2 ≤ 3)).2 (validKL_of_both ternary_upper)⟩

end
end PFRLogM
