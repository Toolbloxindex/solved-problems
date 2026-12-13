module

public import PPT2Dim10

/-!
# A rational IPT channel of index three in dimension ten

The construction in `QCh.dimension_ten` supplies both channels and witness
pairings. We identify the operational iterates with powers of a linear map
and read the rational coefficients from the rational Choi and witness matrices.
-/

@[expose] public section

namespace QCh
open Matrix
open scoped ComplexOrder
noncomputable section

variable {K : Type} [instK : RCLike K]

/-- Embed the real Choi coefficients in ℂ and extend complex linearly. -/
def complexify (P : Chan ℝ) : Chan ℂ := act (cx (choi P))

/-- The image of each matrix unit has rational entries. -/
def RationalEntries (P : Chan K) : Prop :=
  ∀ i j a b, ∃ q : ℚ, P (Matrix.single i j 1) a b = (q : K)

/-- A Hermitian witness with nonnegative trace pairing on every product projector.
Over ℂ, the inequality requires a real value with nonnegative real part. -/
def BlockPositive (W : Big K) : Prop :=
  W.IsHermitian ∧ ∀ u v : D → K, 0 ≤ trace (W * atom u v)

/-- The square has entangled Choi matrix, the cube has separable Choi matrix,
and three is the least positive entanglement-breaking exponent. -/
structure ExactIndexThree (P : Chan K) : Prop where
  square : ¬ Sep (powerChoi P 2)
  cube : Sep (powerChoi P 3)
  least : IsLeast {n : ℕ | 0 < n ∧ BreaksEntanglement (P ^ n)} 3

end
end QCh

open QCh Matrix
open scoped ComplexOrder
noncomputable section

private theorem exactIndex {K : Type} [RCLike K] {P : Chan K}
    (h : IndexThree P) : ExactIndexThree P := by
  have iter (n : ℕ) : iterateChannel P n = P ^ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterateChannel, ih, pow_succ]; rfl
  exact ⟨h.2.1, h.2.2, by simpa only [iter] using h.operational⟩

private theorem failsAtTwo {K : Type} [RCLike K] {P : Chan K}
    (h : ExactIndexThree P) : ¬ BreaksEntanglement (P ^ 2) :=
  fun hb => Nat.not_succ_le_self 2 (h.least.2 ⟨by decide, hb⟩)

private theorem hermitian_of_symm {M : Big ℝ} (h : Mᵀ = M) : M.IsHermitian := by
  simpa [IsHermitian] using h

private theorem choi_entry {K : Type} [RCLike K] (P : Chan K) (i j a b : D) :
    P (Matrix.single i j 1) a b = choi P (i, a) (j, b) := rfl

private theorem powerChoi_two {K : Type} [RCLike K] (P : Chan K) :
    powerChoi P 2 = choi (twice P) := rfl

private theorem pack_main
    {P : Chan ℝ} {PC : Chan ℂ} {W : Big ℝ} {WC : Big ℂ}
    (hPC : PC = complexify P) (hWC : WC = cx W)
    (hratP : RationalEntries P) (hr : ChannelProperties P)
    (hratPC : RationalEntries PC) (hc : ChannelProperties PC)
    (hext : ∀ X, PC (cx X) = cx (P X))
    (hratW : ∀ i j, ∃ q : ℚ, W i j = (q : ℝ) ∧ cx W i j = (q : ℂ))
    (hbpW : BlockPositive W) (hbpWC : BlockPositive WC)
    (pr : trace (W * choi (twice P)) = -1)
    (pc : trace (WC * choi (twice PC)) = -1)
    (ir : IndexThree P) (ic : IndexThree PC) :
    ∃ (P : Chan ℝ) (W : Big ℝ),
      RationalEntries P ∧ ChannelProperties P ∧
      RationalEntries (complexify P) ∧ ChannelProperties (complexify P) ∧
      (∀ X, complexify P (cx X) = cx (P X)) ∧
      (∀ i j, ∃ q : ℚ, W i j = (q : ℝ) ∧ cx W i j = (q : ℂ)) ∧
      BlockPositive W ∧ BlockPositive (cx W) ∧
      trace (W * powerChoi P 2) = -1 ∧
      trace (cx W * powerChoi (complexify P) 2) = -1 ∧
      ExactIndexThree P ∧ ExactIndexThree (complexify P) := by
  subst hPC hWC
  refine ⟨P, W, hratP, hr, hratPC, hc, hext, hratW, hbpW, hbpWC,
    ?_, ?_, exactIndex ir, exactIndex ic⟩
  · rw [powerChoi_two]; exact pr
  · rw [powerChoi_two]; exact pc

/-- One rational channel and one rational witness certify index three over both fields. -/
theorem dim10_ipt2_real_and_complex :
    ∃ (P : Chan ℝ) (W : Big ℝ),
      RationalEntries P ∧ ChannelProperties P ∧
      RationalEntries (complexify P) ∧ ChannelProperties (complexify P) ∧
      (∀ X, complexify P (cx X) = cx (P X)) ∧
      (∀ i j, ∃ q : ℚ, W i j = (q : ℝ) ∧ cx W i j = (q : ℂ)) ∧
      BlockPositive W ∧ BlockPositive (cx W) ∧
      trace (W * powerChoi P 2) = -1 ∧
      trace (cx W * powerChoi (complexify P) 2) = -1 ∧
      ExactIndexThree P ∧ ExactIndexThree (complexify P) := by
  obtain ⟨hr, hc, pr, pc, ir, ic⟩ := dimension_ten
  refine pack_main (P := Phi) (PC := PhiC) (W := W) (WC := WC) rfl rfl
    ?_ hr ?_ hc phiC_extends ?_ ?_ ?_ pr pc ir ic
  · intro i j a b
    refine ⟨choiQ (i,a) (j,b), ?_⟩
    rw [choi_entry, ← rational_choi, qr_apply]
  · intro i j a b
    refine ⟨choiQ (i,a) (j,b), ?_⟩
    rw [choi_entry, choi_phiC, ← rational_choi, cx_apply, qr_apply, Complex.ofReal_ratCast]
  · intro i j
    refine ⟨WQ i j, ?_, ?_⟩
    · rw [← rational_witness, qr_apply]
    · rw [← rational_witness, cx_apply, qr_apply, Complex.ofReal_ratCast]
  · exact ⟨hermitian_of_symm W_symm, W_block⟩
  · exact ⟨WC_hermitian, fun u v => witness_complex (.pure u v)⟩

/-- A real PPT channel whose square fails to break entanglement. -/
theorem dim10_ppt2_disproved_real :
    ∃ P : Chan ℝ, RationalEntries P ∧ ChannelProperties P ∧
      ¬ BreaksEntanglement (P ^ 2) ∧ ExactIndexThree P := by
  obtain ⟨P, _, hq, hp, _, _, _, _, _, _, _, _, hi, _⟩ := dim10_ipt2_real_and_complex
  exact ⟨P, hq, hp, failsAtTwo hi, hi⟩

/-- A complex PPT channel whose square fails to break entanglement. -/
theorem dim10_ppt2_disproved_complex :
    ∃ P : Chan ℂ, RationalEntries P ∧ ChannelProperties P ∧
      ¬ BreaksEntanglement (P ^ 2) ∧ ExactIndexThree P := by
  obtain ⟨P, _, _, _, hq, hp, _, _, _, _, _, _, _, hi⟩ := dim10_ipt2_real_and_complex
  exact ⟨complexify P, hq, hp, failsAtTwo hi, hi⟩

end

#print axioms dim10_ipt2_real_and_complex
#print axioms dim10_ppt2_disproved_real
#print axioms dim10_ppt2_disproved_complex
