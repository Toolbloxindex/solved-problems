module

public import PerniceBDC

/-!
# Exact Symmetry Groups of the Binary and q-ary Deletion Channels

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.25074934,
delegating to the `PerniceBDC` library.
-/

@[expose] public section

open PerniceBDC

/-- Pernice (2022) Conjecture IV.3: exact `V_4`-orbit equality and `|orbit| ≤ 4`. -/
theorem pernice_conjecture_IV_3_resolved {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (n : ℕ) (x : Word Bool n) :
    bdcOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    bdcFixedOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    (v4OrbitFinset n x).card ≤ 4 :=
  pernice_conjecture_IV_3 hd0 hd1 n x

/-- Theorem 4(a): Exact `V_4` classification of `ChannelGroup d` and `UnrestrictedChannelGroup d`. -/
theorem pernice_bdc_channelGroup_eq_V4 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (g : Equiv.Perm (List Bool)) :
    (g ∈ ChannelGroup d ↔ ∃ f r : Bool, g = bdcCanonical f r) ∧
    (g ∈ UnrestrictedChannelGroup d ↔ ∃ f r : Bool, g = bdcCanonical f r) :=
  ⟨bdc_channelGroup_eq_V4 hd0 hd1 g, bdc_unrestrictedChannelGroup_eq_V4 hd0 hd1 g⟩

/-- Theorem 4(b): Exact `V_4` classification of `FixedLengthChannelGroup d n` for all `n`. -/
theorem pernice_bdc_fixedLengthChannelGroup_eq_V4 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (n : ℕ) (g : Equiv.Perm (Word Bool n)) :
    g ∈ FixedLengthChannelGroup d n ↔ ∃ f r : Bool, g = bdcCanonicalRestrict n f r :=
  bdc_fixedLengthChannelGroup_eq_V4 hd0 hd1 n g

/-- Exact Burnside orbit count on `{0, 1}^n` for all `n ≥ 1`. -/
theorem pernice_bdc_orbit_count_burnside {n : ℕ} (hn : 1 ≤ n)
    [DecidableRel (v4Setoid n).r] :
    4 * Fintype.card (Quotient (v4Setoid n)) =
      2 ^ n + 2 ^ ((n + 1) / 2) + if Even n then 2 ^ (n / 2) else 0 :=
  bdc_orbit_count_burnside hn

/-- Theorem 5: `q`-ary phase transition (`2 * q!` for all-length and `n ≥ 3`, vs `q! * 2^C(q,2)` at `n = 2`). -/
theorem pernice_qary_phase_transition {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    [Fintype (ChannelGroup (α := α) d)]
    [Fintype (FixedLengthChannelGroup (α := α) d 2)] :
    Fintype.card (ChannelGroup (α := α) d) = 2 * (Fintype.card α).factorial ∧
    (∀ {n : ℕ}, 3 ≤ n → ∀ [Fintype (FixedLengthChannelGroup (α := α) d n)],
      Fintype.card (FixedLengthChannelGroup (α := α) d n) = 2 * (Fintype.card α).factorial) ∧
    Fintype.card (FixedLengthChannelGroup (α := α) d 2) =
      (Fintype.card α).factorial * 2 ^ (Fintype.card α).choose 2 :=
  ⟨qary_channelGroup_card hd0 hd1,
   fun hn => qary_fixedLengthChannelGroup_card_ge_three hd0 hd1 hn,
   qary_fixedLengthChannelGroup_card_two hd0 hd1⟩

#print axioms pernice_conjecture_IV_3_resolved
#print axioms pernice_bdc_channelGroup_eq_V4
#print axioms pernice_bdc_fixedLengthChannelGroup_eq_V4
#print axioms pernice_bdc_orbit_count_burnside
#print axioms pernice_qary_phase_transition
