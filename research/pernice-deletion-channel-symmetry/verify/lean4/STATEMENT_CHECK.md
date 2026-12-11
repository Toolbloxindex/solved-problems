# Statement Check: Pernice (2022) Conjecture IV.3

Target: Conjecture IV.3 (Section IV.B; 15th numbered theorem-like item) of Francisco Pernice, *"On the Symmetries of the Deletion Channel"*, *58th Annual Allerton Conference on Communication, Control, and Computing* (2022), pp. 1-6 (`doi:10.1109/Allerton49937.2022.9929324`, `arXiv:2202.03633v2`), asking whether every orbit of `{0, 1}^n` under the channel group of the Binary Deletion Channel (BDC) has cardinality at most `4`, independently of `n`. Proved for every deletion probability `d ∈ (0, 1)` by Tomás Correia (2026), *"Exact symmetry groups of the binary and q-ary deletion channels"*, together with exact `V_4` classification of both the all-length group (Pernice Definition II.6), Polyanskiy's unrestricted all-length group, and the independent fixed-blocklength group `G_{BDC_d, n}` for every `n`, exact Burnside orbit counts, and the `q`-ary phase transition (`n = 2` vs `n ≥ 3`).

## Verbatim Lean 4 Declarations (`PerniceBDC`, standard axioms only)

```lean
abbrev Word (α : Type*) (n : ℕ) := {x : List α // x.length = n}
abbrev WordLe (α : Type*) (n : ℕ) := {x : List α // x.length ≤ n}
def deleteBy {α : Type*} (x : List α) (ω : Fin x.length → Bool) : List α :=
  ((List.finRange x.length).filter (fun i => !ω i)).map (fun i => x.get i)
noncomputable def dcProb {α : Type*} [DecidableEq α] (d : ℝ) (x y : List α) : ℝ :=
  ∑ ω : Fin x.length → Bool, if deleteBy x ω = y then maskProb d ω else 0

def IsChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ) (g : Equiv.Perm (List α)) : Prop :=
  (∀ x : List α, (g x).length = x.length) ∧
  ∃ h : Equiv.Perm (List α), ∀ x y : List α, dcProb d (g x) (h.symm y) = dcProb d x y
def IsUnrestrictedChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ) (g : Equiv.Perm (List α)) : Prop :=
  ∃ h : Equiv.Perm (List α), ∀ x y : List α, dcProb d (g x) (h.symm y) = dcProb d x y
def IsFixedLengthChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ) (n : ℕ) (g : Equiv.Perm (Word α n)) : Prop :=
  ∃ h : Equiv.Perm (List α), ∀ (x : Word α n) (y : List α), dcProb d (g x).1 (h.symm y) = dcProb d x.1 y

def bdcOrbit (d : ℝ) (n : ℕ) (x : Word Bool n) : Set (Word Bool n) := {y | ∃ g ∈ ChannelGroup d, g x.1 = y.1}
def bdcFixedOrbit (d : ℝ) (n : ℕ) (x : Word Bool n) : Set (Word Bool n) := {y | ∃ g ∈ FixedLengthChannelGroup d n, g x = y}
def v4OrbitFinset (n : ℕ) (x : Word Bool n) : Finset (Word Bool n) :=
  Finset.univ.image (fun p : Bool × Bool => bdcCanonicalRestrict n p.1 p.2 x)

theorem pernice_conjecture_IV_3 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (n : ℕ) (x : Word Bool n) :
    bdcOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    bdcFixedOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    (v4OrbitFinset n x).card ≤ 4

theorem bdc_channelGroup_eq_V4 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (g : Equiv.Perm (List Bool)) :
    g ∈ ChannelGroup d ↔ ∃ f r : Bool, g = bdcCanonical f r

theorem bdc_fixedLengthChannelGroup_eq_V4 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (n : ℕ) (g : Equiv.Perm (Word Bool n)) :
    g ∈ FixedLengthChannelGroup d n ↔ ∃ f r : Bool, g = bdcCanonicalRestrict n f r

theorem bdc_orbit_count_burnside {n : ℕ} (hn : 1 ≤ n) [DecidableRel (v4Setoid n).r] :
    4 * Fintype.card (Quotient (v4Setoid n)) = 2 ^ n + 2 ^ ((n + 1) / 2) + if Even n then 2 ^ (n / 2) else 0

theorem qary_fixedLengthChannelGroup_card_two {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) [Fintype (FixedLengthChannelGroup (α := α) d 2)] :
    Fintype.card (FixedLengthChannelGroup (α := α) d 2) = (Fintype.card α).factorial * 2 ^ (Fintype.card α).choose 2
```

## Fidelity Map to Published Conjecture & Manuscript

- **Channel law & groups (`Basic.lean`):** `dcProb` sums exact Bernoulli(`d`) deletion-mask weights over `ω : Fin x.length → Bool`, matching Pernice Definition II.3 verbatim (`dcProb_sum_eq_one`, `dcProb_eq_subseqCount_mul`, `dcProb_pos_iff_sublist`). `ChannelGroup d` matches Pernice Definition II.6 (with Lemma II.9 group structure); `UnrestrictedChannelGroup d` drops length preservation on `g`; `FixedLengthChannelGroup d n` and `FixedLengthLeChannelGroup d n` capture single-blocklength symmetries without coupling across lengths or assuming output-length preservation.
- **Theorem 1 (`Reconstruction.lean`):** `del1Set_injective` proves set-level 1-deletion reconstructibility over any alphabet `α` for all `n ≥ 3`.
- **Theorems 2-3 (`SubwordPoset.lean`, `MainTheorem.lean`):** `exists_not_sublist_append_replicate` and `sublist_iff_upperSet_subset` prove the upper-set characterization (`card_upperSet_eq` gives the exact binomial cardinality); `supportSymmetry_forces_sublistAut_and_witness` and `fixedLengthSupportSymmetry_forces_truncSublistAut` reduce all-length and fixed-blocklength support symmetries to `IsSublistAut` and `IsTruncSublistAut`, forcing automatic length preservation and `h = g.symm`.
- **Theorems 4-5 & non-vacuity (`MainTheorem.lean`, `NonVacuity.lean`):** `pernice_conjecture_IV_3`, `pernice_orbit_card_four_of_ge_three`, `pernice_orbit_card_small`, `bdc_orbit_count_burnside`, `qary_channelGroup_card`, `qary_fixedLengthChannelGroup_card_ge_three`, and `qary_fixedLengthChannelGroup_card_two` settle the binary and `q`-ary classifications completely. Five controls verify exact `dcProb (1/2)` values, boundary failure at `d = 0, 1`, `n = 2` deletion collision, strict `(q = 3, n = 2)` enlargement (`48 > 12`), and concrete Burnside counts (`1, 2, 3, 6`).
