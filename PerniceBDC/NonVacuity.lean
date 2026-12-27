module

public import PerniceBDC.MainTheorem
public import Mathlib.Tactic

/-!
# Concrete Non-Vacuity and Sharpness Controls

This file proves five concrete controls ruling out vacuous definitions and proving sharpness of
every hypothesis in Theorems 1-5:
1. `control1_dcProb_concrete`: Exact values of `dcProb (1/2)` on explicit binary words.
2. `control2_boundary_d_zero_and_one`: Sharpness of `d ∈ (0, 1)` via an explicit non-`V_4`
   length-preserving involution belonging to `ChannelGroup 0` and `ChannelGroup 1` but not to
   `ChannelGroup d` for any `d ∈ (0, 1)`.
3. `control3_del1Set_n2_collision`: Sharpness of `n ≥ 3` in Theorem 1 (`del1Set_injective`).
4. `control4_qary_n2_strict_enlargement`: Strict enlargement at `(q = 3, n = 2)` where
   `FixedLengthChannelGroup d 2` has order `48 > 12 = |ChannelGroup d| = |FixedLengthChannelGroup d 3|`,
   with an explicit witness permutation swapping `[0, 1] ↔ [1, 0]` on `(Fin 3)^2`.
5. `control5_concrete_orbits_and_burnside`: Explicit size-4 and size-2 binary orbits and
   concrete Burnside orbit counts `1, 2, 3, 6` for `n = 1, 2, 3, 4`.
-/

@[expose] public section

namespace PerniceBDC

/-! ### Control 1: Concrete `dcProb` Transition Probabilities -/

theorem control1_dcProb_concrete :
    dcProb (1 / 2 : ℝ) [false, true] [false] = 1 / 4 ∧
    dcProb (1 / 2 : ℝ) [false, false] [false] = 1 / 2 ∧
    dcProb (1 / 2 : ℝ) [false, true] [false, true] = 1 / 4 ∧
    dcProb (1 / 2 : ℝ) [false, true] [true, false] = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dcProb_eq_subseqCount_mul]
    have hsc : subseqCount [false, true] [false] = 1 := rfl
    rw [hsc]; norm_num
  · rw [dcProb_eq_subseqCount_mul]
    have hsc : subseqCount [false, false] [false] = 2 := rfl
    rw [hsc]; norm_num
  · rw [dcProb_eq_subseqCount_mul]
    have hsc : subseqCount [false, true] [false, true] = 1 := rfl
    rw [hsc]; norm_num
  · rw [dcProb_eq_subseqCount_mul]
    have hsc : subseqCount [false, true] [true, false] = 0 := rfl
    rw [hsc]; norm_num

/-! ### Control 2: Sharpness of `0 < d < 1` at Boundary Parameters `d = 0` and `d = 1` -/

/-- Explicit length-preserving involution swapping `000 ↔ 001` and fixing all other binary strings. -/
def swap000_001 : Equiv.Perm (List Bool) :=
  Equiv.swap [false, false, false] [false, false, true]

lemma swap000_001_length (x : List Bool) : (swap000_001 x).length = x.length := by
  unfold swap000_001
  by_cases h1 : x = [false, false, false]
  · subst h1; simp
  · by_cases h2 : x = [false, false, true]
    · subst h2; simp
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma dcProb_zero_eq {α : Type*} [DecidableEq α] (x y : List α) :
    dcProb 0 x y = if x = y then 1 else 0 := by
  rw [dcProb_eq_subseqCount_mul]
  by_cases hxy : x = y
  · subst hxy
    have hsc : subseqCount x x = 1 := by
      rw [← card_deleteBy_eq_subseqCount]
      have hfilt : Finset.univ.filter (fun ω : Fin x.length → Bool => deleteBy x ω = x) =
          {fun _ => false} := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          funext i
          have hlen := deleteBy_length x ω
          rw [h] at hlen
          have hsum := maskWeight_add_maskRetained ω
          have hw0 : maskWeight ω = 0 := by omega
          unfold maskWeight at hw0
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hw0
          cases hi : ω i
          · rfl
          · exact absurd hi (hw0 (Finset.mem_univ i))
        · rintro rfl
          apply (deleteBy_sublist x (fun _ => false)).eq_of_length
          rw [deleteBy_length]
          simp [maskRetained]
      rw [hfilt, Finset.card_singleton]
    simp [hsc]
  · rw [ite_eq_right hxy]
    by_cases hsub : List.Sublist y x
    · have hlt : y.length < x.length := by
        have hle := hsub.length_le
        have hne : y.length ≠ x.length := fun heq => hxy (hsub.eq_of_length heq).symm
        omega
      have hpos : x.length - y.length ≠ 0 := by omega
      simp [zero_pow hpos]
    · have h0 : subseqCount x y = 0 := by
        by_contra hne
        exact hsub ((subseqCount_pos_iff_sublist x y).mp (Nat.pos_of_ne_zero hne))
      simp [h0]

lemma dcProb_one_eq {α : Type*} [DecidableEq α] (x y : List α) :
    dcProb 1 x y = if y = [] then 1 else 0 := by
  rw [dcProb_eq_subseqCount_mul]
  cases y with
  | nil =>
    simp [subseqCount_nil_right]
  | cons a ys =>
    simp [zero_pow (Nat.succ_ne_zero ys.length)]

theorem control2_boundary_d_zero_and_one :
    swap000_001 ∈ ChannelGroup (α := Bool) 0 ∧
    swap000_001 ∈ ChannelGroup (α := Bool) 1 ∧
    ∀ d : ℝ, 0 < d → d < 1 → swap000_001 ∉ ChannelGroup (α := Bool) d := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨swap000_001_length, ⟨swap000_001, fun x y => ?_⟩⟩
    rw [dcProb_zero_eq, dcProb_zero_eq]
    have hiff : swap000_001 x = swap000_001.symm y ↔ x = y := by
      unfold swap000_001
      simp only [Equiv.symm_swap]
      exact (Equiv.swap [false, false, false] [false, false, true]).injective.eq_iff
    simp [hiff]
  · refine ⟨swap000_001_length, ⟨1, fun x y => ?_⟩⟩
    rw [dcProb_one_eq, dcProb_one_eq]
    rfl
  · intro d hd0 hd1 hmem
    rcases (bdc_channelGroup_eq_V4 hd0 hd1 swap000_001).mp hmem with ⟨f, r, heq⟩
    have h000 := congrArg (fun g : Equiv.Perm (List Bool) => g [false, false, false]) heq
    cases f <;> cases r <;>
      simp [swap000_001, bdcCanonical, qaryCanonical_apply, boolFlip] at h000

/-! ### Control 3: Sharpness of `n ≥ 3` in Theorem 1 (`del1Set_injective`) -/

theorem control3_del1Set_n2_collision :
    [false, true] ≠ [true, false] ∧ del1Set [false, true] = del1Set [true, false] := by
  refine ⟨by decide, ?_⟩
  simp only [del1Set_cons, del1Set_nil]
  ext u
  simp [or_comm]

/-! ### Control 4: Strict Enlargement at `(q = 3, n = 2)` (`48 > 12`) -/

/-- Swap `[0, 1] ↔ [1, 0]` on `(Fin 3)^2`, fixing all other pairs. -/
def swap01Fin3 : Equiv.Perm (Word (Fin 3) 2) :=
  qaryLen2Perm (1 : Equiv.Perm (Fin 3)) (fun p => decide (p.1 = s((0 : Fin 3), (1 : Fin 3))))

theorem control4_qary_n2_strict_enlargement :
    (∀ d : ℝ, swap01Fin3 ∈ FixedLengthChannelGroup d 2) ∧
    (¬ ∃ (σ : Equiv.Perm (Fin 3)) (r : Bool), swap01Fin3 = qaryCanonicalRestrict 2 σ r) ∧
    (∀ d : ℝ, 0 < d → d < 1 →
      ∀ [Fintype (FixedLengthChannelGroup (α := Fin 3) d 2)]
        [Fintype (ChannelGroup (α := Fin 3) d)]
        [Fintype (FixedLengthChannelGroup (α := Fin 3) d 3)],
      Fintype.card (FixedLengthChannelGroup (α := Fin 3) d 2) = 48 ∧
      Fintype.card (ChannelGroup (α := Fin 3) d) = 12 ∧
      Fintype.card (FixedLengthChannelGroup (α := Fin 3) d 3) = 12) := by
  refine ⟨fun d => qaryLen2Perm_mem_fixedLengthChannelGroup d _ _, ?_, ?_⟩
  · rintro ⟨σ, r, heq⟩
    have h00 := congrArg (fun f : Equiv.Perm (Word (Fin 3) 2) => (f ⟨[0, 0], rfl⟩).1) heq
    have h11 := congrArg (fun f : Equiv.Perm (Word (Fin 3) 2) => (f ⟨[1, 1], rfl⟩).1) heq
    have h22 := congrArg (fun f : Equiv.Perm (Word (Fin 3) 2) => (f ⟨[2, 2], rfl⟩).1) heq
    have hσ0 : σ 0 = 0 := by
      cases r <;>
        simp [swap01Fin3, qaryLen2Perm, qaryLen2LePerm, qaryLen2LeFun, Word.toLe,
          qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply] at h00 <;>
        exact h00.symm
    have hσ1 : σ 1 = 1 := by
      cases r <;>
        simp [swap01Fin3, qaryLen2Perm, qaryLen2LePerm, qaryLen2LeFun, Word.toLe,
          qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply] at h11 <;>
        exact h11.symm
    have hσ2 : σ 2 = 2 := by
      cases r <;>
        simp [swap01Fin3, qaryLen2Perm, qaryLen2LePerm, qaryLen2LeFun, Word.toLe,
          qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply] at h22 <;>
        exact h22.symm
    have h01 := congrArg (fun f : Equiv.Perm (Word (Fin 3) 2) => (f ⟨[0, 1], rfl⟩).1) heq
    have h02 := congrArg (fun f : Equiv.Perm (Word (Fin 3) 2) => (f ⟨[0, 2], rfl⟩).1) heq
    cases r
    · simp [swap01Fin3, qaryLen2Perm, qaryLen2LePerm, qaryLen2LeFun, Word.toLe,
        qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply, hσ0, hσ1] at h01
    · simp [swap01Fin3, qaryLen2Perm, qaryLen2LePerm, qaryLen2LeFun, Word.toLe,
        qaryCanonicalRestrict, restrictPerm, qaryCanonical_apply, hσ0, hσ2] at h02
  · intro d hd0 hd1 _ _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [qary_fixedLengthChannelGroup_card_two hd0 hd1]; decide
    · rw [qary_channelGroup_card hd0 hd1]; decide
    · rw [qary_fixedLengthChannelGroup_card_ge_three hd0 hd1 (le_refl 3)]; decide

/-! ### Control 5: Explicit Binary Orbits and Concrete Burnside Orbit Counts (`n = 1..4`) -/

theorem control5_concrete_orbits_and_burnside :
    (v4OrbitFinset 3 ⟨[false, false, true], rfl⟩).card = 4 ∧
    (v4OrbitFinset 3 ⟨[false, true, false], rfl⟩).card = 2 ∧
    (v4OrbitFinset 4 ⟨[false, false, true, true], rfl⟩).card = 2 ∧
    (∀ [DecidableRel (v4Setoid 1).r], Fintype.card (Quotient (v4Setoid 1)) = 1) ∧
    (∀ [DecidableRel (v4Setoid 2).r], Fintype.card (Quotient (v4Setoid 2)) = 2) ∧
    (∀ [DecidableRel (v4Setoid 3).r], Fintype.card (Quotient (v4Setoid 3)) = 3) ∧
    (∀ [DecidableRel (v4Setoid 4).r], Fintype.card (Quotient (v4Setoid 4)) = 6) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro _; have h := bdc_orbit_count_burnside (n := 1) (by omega); norm_num at h; omega
  · intro _; have h := bdc_orbit_count_burnside (n := 2) (by omega); norm_num at h; omega
  · intro _; have h := bdc_orbit_count_burnside (n := 3) (by omega); norm_num at h; omega
  · intro _; have h := bdc_orbit_count_burnside (n := 4) (by omega); norm_num at h; omega

end PerniceBDC
