import PerniceBDC

/-!
# Independent Axiom and Signature Audit: Resolution of Pernice (2022) Conjecture IV.3

Checks exact theorem signatures, concrete non-vacuity controls, and Lean 4 kernel axiom
dependencies across every headline theorem, non-vacuity control, and core lemma in all 5
library submodules of `PerniceBDC`.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace PerniceBDC.Audit

-- ============================================================================
-- 1. Headline Theorems & Concrete Non-Vacuity Controls
-- ============================================================================

#print axioms PerniceBDC.pernice_conjecture_IV_3
#print axioms PerniceBDC.pernice_orbit_card_four_of_ge_three
#print axioms PerniceBDC.pernice_orbit_card_small
#print axioms PerniceBDC.bdc_orbit_count_burnside
#print axioms PerniceBDC.bdc_channelGroup_eq_V4
#print axioms PerniceBDC.bdc_unrestrictedChannelGroup_eq_V4
#print axioms PerniceBDC.bdc_channelGroup_card
#print axioms PerniceBDC.bdc_witness_unique_and_involution
#print axioms PerniceBDC.bdc_fixedLengthChannelGroup_eq_V4
#print axioms PerniceBDC.bdc_fixedLength_card_zero
#print axioms PerniceBDC.bdc_fixedLength_card_one
#print axioms PerniceBDC.bdc_fixedLength_card_ge_two
#print axioms PerniceBDC.fixedLengthChannelGroup_eq_fixedLengthLe

#print axioms PerniceBDC.qary_channelGroup_iff
#print axioms PerniceBDC.qary_unrestrictedChannelGroup_iff
#print axioms PerniceBDC.qary_channelGroup_eq_unrestricted
#print axioms PerniceBDC.qary_witness_unique
#print axioms PerniceBDC.qary_channelGroup_card
#print axioms PerniceBDC.qary_fixedLengthChannelGroup_iff_ge_three
#print axioms PerniceBDC.qary_fixedLengthChannelGroup_card_ge_three
#print axioms PerniceBDC.qary_fixedLengthChannelGroup_card_two

#print axioms PerniceBDC.control1_dcProb_concrete
#print axioms PerniceBDC.control2_boundary_d_zero_and_one
#print axioms PerniceBDC.control3_del1Set_n2_collision
#print axioms PerniceBDC.control4_qary_n2_strict_enlargement
#print axioms PerniceBDC.control5_concrete_orbits_and_burnside

-- ============================================================================
-- 2. Core Supporting Lemmas Across Submodules
-- ============================================================================

-- Basic
#print axioms PerniceBDC.dcProb_eq_subseqCount_mul
#print axioms PerniceBDC.dcProb_pos_iff_sublist
#print axioms PerniceBDC.dcProb_nonneg
#print axioms PerniceBDC.dcProb_sum_eq_one
#print axioms PerniceBDC.dcProb_map_perm
#print axioms PerniceBDC.dcProb_reverse
#print axioms PerniceBDC.qaryCanonical_mem_channelGroup
#print axioms PerniceBDC.bdcCanonical_mem_channelGroup

-- Reconstruction
#print axioms PerniceBDC.mem_del1Set_iff_eraseIdx
#print axioms PerniceBDC.eq_replicate_of_del1Set_subsingleton
#print axioms PerniceBDC.del1Set_injective

-- SubwordPoset
#print axioms PerniceBDC.isSublistAut_length
#print axioms PerniceBDC.isTruncSublistAut_length
#print axioms PerniceBDC.exists_not_sublist_append_replicate
#print axioms PerniceBDC.sublist_iff_upperSet_subset
#print axioms PerniceBDC.card_upperSet_eq
#print axioms PerniceBDC.isTruncSublistAut_bool_classification
#print axioms PerniceBDC.isTruncSublistAut_classification
#print axioms PerniceBDC.isSublistAut_classification

-- MainTheorem bridges
#print axioms PerniceBDC.supportSymmetry_forces_sublistAut_and_witness
#print axioms PerniceBDC.fixedLengthSupportSymmetry_forces_truncSublistAut

-- ============================================================================
-- 3. Explicit Verbatim Headline Signature Checks
-- ============================================================================

/-- Exact signature check: Pernice (2022) Conjecture IV.3 (both all-length and fixed-length). -/
example {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (n : ℕ) (x : Word Bool n) :
    bdcOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    bdcFixedOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    (v4OrbitFinset n x).card ≤ 4 :=
  pernice_conjecture_IV_3 hd0 hd1 n x

/-- Exact signature check: Exact `V_4` classification of Pernice's all-length channel group. -/
example {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (g : Equiv.Perm (List Bool)) :
    g ∈ ChannelGroup d ↔ ∃ f r : Bool, g = bdcCanonical f r :=
  bdc_channelGroup_eq_V4 hd0 hd1 g

/-- Exact signature check: Exact `V_4` classification of fixed-blocklength BDC symmetries. -/
example {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (n : ℕ) (g : Equiv.Perm (Word Bool n)) :
    g ∈ FixedLengthChannelGroup d n ↔ ∃ f r : Bool, g = bdcCanonicalRestrict n f r :=
  bdc_fixedLengthChannelGroup_eq_V4 hd0 hd1 n g

/-- Exact signature check: Exact Burnside orbit count on `{0, 1}^n` for all `n ≥ 1`. -/
example {n : ℕ} (hn : 1 ≤ n) [DecidableRel (v4Setoid n).r] :
    4 * Fintype.card (Quotient (v4Setoid n)) =
      2 ^ n + 2 ^ ((n + 1) / 2) + if Even n then 2 ^ (n / 2) else 0 :=
  bdc_orbit_count_burnside hn

/-- Exact signature check: Set-level 1-deletion reconstructibility for all `n ≥ 3`. -/
example {α : Type*} {x y : List α} (hlen : x.length = y.length) (h3 : 3 ≤ x.length)
    (hdel : del1Set x = del1Set y) : x = y :=
  del1Set_injective hlen h3 hdel

/-- Exact signature check: `q`-ary fixed-blocklength phase transition (`n = 2` vs `n ≥ 3`). -/
example {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) {n : ℕ} (hn : 3 ≤ n)
    [Fintype (FixedLengthChannelGroup (α := α) d 2)]
    [Fintype (FixedLengthChannelGroup (α := α) d n)] :
    Fintype.card (FixedLengthChannelGroup (α := α) d 2) =
      (Fintype.card α).factorial * 2 ^ (Fintype.card α).choose 2 ∧
    Fintype.card (FixedLengthChannelGroup (α := α) d n) =
      2 * (Fintype.card α).factorial :=
  ⟨qary_fixedLengthChannelGroup_card_two hd0 hd1,
   qary_fixedLengthChannelGroup_card_ge_three hd0 hd1 hn⟩

end PerniceBDC.Audit
