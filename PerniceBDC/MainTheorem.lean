module

public import PerniceBDC.Basic
public import PerniceBDC.Reconstruction
public import PerniceBDC.SubwordPoset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic

/-!
# Main Theorems: Resolution of Pernice (2022) Conjecture IV.3 and Fixed-Blocklength / `q`-ary Classification

This file proves:
1. **Support-to-poset rigidity bridges:**
   - All-length support symmetry forces `IsSublistAut g`, automatic length preservation
     `(g x).length = x.length`, and unique witnessing output automorphism `h = g.symm`.
   - Fixed-blocklength support symmetry at any single blocklength `n` forces `h` to preserve
     `WordLe α n`, restricts `h.symm` to `IsTruncSublistAut n`, forces `(h y).length = y.length`
     for all `|y| ≤ n`, and forces `g(x) = h.symm(x)` for all `x ∈ α^n`.
2. **Binary Deletion Channel (Theorem 4 & Pernice Conjecture IV.3):**
   - For EVERY `d ∈ (0, 1)`:
     - `ChannelGroup d = UnrestrictedChannelGroup d = V_4` (exact order `4`, parameter-independent,
       with unique witness `h = g.symm = g`).
     - For EVERY `n : ℕ`, `FixedLengthChannelGroup d n = FixedLengthLeChannelGroup d n = restrict(ChannelGroup d)`
       (exact order `1` for `n = 0`, `2` for `n = 1`, `4` for all `n ≥ 2`).
     - **Conjecture IV.3 (`pernice_conjecture_IV_3`):** Every orbit of `{0,1}^n` under
       `ChannelGroup d` (and under `FixedLengthChannelGroup d n`) equals its `V_4`-orbit and
       has cardinality `≤ 4`, with sharp maximum `1` (`n = 0`), `2` (`n = 1, 2`), and `4`
       (all `n ≥ 3`, witnessed by `0^{n-1} 1`).
     - **Exact Burnside orbit count (`bdc_orbit_count_burnside`):**
       `4 * |{0,1}^n / G_{BDC_d}| = 2^n + 2^((n + 1)/2) + (if Even n then 2^(n/2) else 0)` for `n ≥ 1`.
3. **`q`-ary Deletion Channel (Theorem 5):**
   - All-length group `ChannelGroup d = UnrestrictedChannelGroup d ≃ Sym(α) × Bool` (order `2 * q!`).
   - Fixed-blocklength group `FixedLengthChannelGroup d n ≃ Sym(α) × Bool` (order `2 * q!`) for all `n ≥ 3`.
   - Exact `n = 2` enlargement: `FixedLengthChannelGroup d 2 ≃ Equiv.Perm α × ({p : Sym2 α // ¬ p.IsDiag} → Bool)`,
     of exact order `q! * 2^(q.choose 2)` (strictly exceeding `2 * q!` for every `q ≥ 3`).
-/

@[expose] public section

namespace PerniceBDC

open scoped BigOperators

/-! ### Part 1: Support-to-Poset Rigidity Bridges (Theorem 3) -/

lemma support_of_dcProb_eq {α : Type*} [DecidableEq α] {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) {x x' y y' : List α}
    (h : dcProb d x' y' = dcProb d x y) :
    List.Sublist y x ↔ List.Sublist y' x' := by
  rw [← dcProb_pos_iff_sublist hd0 hd1 x y, ← dcProb_pos_iff_sublist hd0 hd1 x' y', h]

lemma isUnrestrictedChannelSymmetry_imp_support {α : Type*} [DecidableEq α] {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) {g : Equiv.Perm (List α)}
    (hg : IsUnrestrictedChannelSymmetry d g) : IsSupportSymmetry g := by
  rcases hg with ⟨h, hh⟩
  exact ⟨h, fun x y => support_of_dcProb_eq hd0 hd1 (hh x y)⟩

lemma isFixedLengthChannelSymmetry_imp_support {α : Type*} [DecidableEq α] {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) {n : ℕ} {g : Equiv.Perm (Word α n)}
    (hg : IsFixedLengthChannelSymmetry d n g) : IsFixedLengthSupportSymmetry n g := by
  rcases hg with ⟨h, hh⟩
  exact ⟨h, fun x y => support_of_dcProb_eq hd0 hd1 (hh x y)⟩

/-- Extend a permutation `h : Equiv.Perm (WordLe α n)` by the identity on words of length `> n`. -/
def extendWordLePerm {α : Type*} (n : ℕ) (h : Equiv.Perm (WordLe α n)) :
    Equiv.Perm (List α) where
  toFun y := if hy : y.length ≤ n then (h ⟨y, hy⟩).1 else y
  invFun y := if hy : y.length ≤ n then (h.symm ⟨y, hy⟩).1 else y
  left_inv y := by
    by_cases hy : y.length ≤ n
    · have h1 : (h ⟨y, hy⟩).1.length ≤ n := (h ⟨y, hy⟩).2
      simp only [dite_eq_left hy, dite_eq_left h1]
      exact congrArg Subtype.val (h.symm_apply_apply ⟨y, hy⟩)
    · simp only [dite_eq_right hy]
  right_inv y := by
    by_cases hy : y.length ≤ n
    · have h1 : (h.symm ⟨y, hy⟩).1.length ≤ n := (h.symm ⟨y, hy⟩).2
      simp only [dite_eq_left hy, dite_eq_left h1]
      exact congrArg Subtype.val (h.apply_symm_apply ⟨y, hy⟩)
    · simp only [dite_eq_right hy]

lemma isFixedLengthLeChannelSymmetry_imp_fixedLength {α : Type*} [DecidableEq α]
    (d : ℝ) (n : ℕ) {g : Equiv.Perm (Word α n)}
    (hg : IsFixedLengthLeChannelSymmetry d n g) :
    IsFixedLengthChannelSymmetry d n g := by
  rcases hg with ⟨h, hh⟩
  refine ⟨extendWordLePerm n h, fun x y => ?_⟩
  by_cases hy : y.length ≤ n
  · have hsymm : (extendWordLePerm n h).symm y = (h.symm ⟨y, hy⟩).1 := by
      change (if h' : y.length ≤ n then (h.symm ⟨y, h'⟩).1 else y) = _
      simp [hy]
    rw [hsymm]
    exact hh x ⟨y, hy⟩
  · have hsymm : (extendWordLePerm n h).symm y = y := by
      change (if h' : y.length ≤ n then (h.symm ⟨y, h'⟩).1 else y) = y
      simp [hy]
    rw [hsymm]
    have hnot1 : ¬ List.Sublist y (g x).1 := fun hs => hy (by have := hs.length_le; rw [(g x).2] at this; exact this)
    have hnot2 : ¬ List.Sublist y x.1 := fun hs => hy (by have := hs.length_le; rw [x.2] at this; exact this)
    rw [dcProb_eq_zero_of_not_sublist d hnot1, dcProb_eq_zero_of_not_sublist d hnot2]

/-- **All-Length Support Rigidity:** Any pair `(g, h)` of bijections of `List α` satisfying
`y <+ x ↔ h.symm y <+ g x` forces `g` to be a subsequence-poset automorphism (`IsSublistAut g`),
to preserve all word lengths, and forces `h = g.symm` uniquely. -/
theorem supportSymmetry_forces_sublistAut_and_witness {α : Type*}
    {g h : Equiv.Perm (List α)}
    (hgh : ∀ x y : List α, List.Sublist y x ↔ List.Sublist (h.symm y) (g x)) :
    IsSublistAut g ∧ (∀ x : List α, (g x).length = x.length) ∧ h = g.symm := by
  have hg_aut : IsSublistAut g := by
    intro y x
    have hdown : ∀ a b : List α, List.Sublist a b ↔ ∀ z : List α, List.Sublist z a → List.Sublist z b :=
      fun a b => ⟨fun hab z hza => List.Sublist.trans hza hab, fun hz => hz a (List.Sublist.refl a)⟩
    rw [hdown y x, hdown (g y) (g x)]
    constructor
    · intro hall u huy
      have hu' : List.Sublist (h u) y := (hgh y (h u)).mpr (by simpa using huy)
      have hux : List.Sublist (h u) x := hall (h u) hu'
      simpa using (hgh x (h u)).mp hux
    · intro hall z hzy
      have hz' : List.Sublist (h.symm z) (g y) := (hgh y z).mp hzy
      have hzx : List.Sublist (h.symm z) (g x) := hall (h.symm z) hz'
      exact (hgh x z).mpr hzx
  have hlen : ∀ x : List α, (g x).length = x.length := isSublistAut_length hg_aut
  have hh_eq : h = g.symm := by
    have hsame : ∀ y w : List α, List.Sublist (h.symm y) w ↔ List.Sublist (g y) w := by
      intro y w
      have h1 := hgh (g.symm w) y
      have h2 := hg_aut y (g.symm w)
      simp only [Equiv.apply_symm_apply] at h1 h2
      exact h1.symm.trans h2
    have hsymm_eq : ∀ y : List α, h.symm y = g y := fun y =>
      List.Sublist.antisymm ((hsame y (g y)).mpr (List.Sublist.refl _))
        ((hsame y (h.symm y)).mp (List.Sublist.refl _))
    exact Equiv.ext fun x => by
      have := hsymm_eq (g.symm x)
      rw [Equiv.apply_symm_apply] at this
      exact ((Equiv.symm_apply_eq h).mp this).symm
  exact ⟨hg_aut, hlen, hh_eq⟩

/-- **Theorem 3(c) (Fixed-Blocklength Support Rigidity):** Over any nontrivial alphabet `α`
and for any single fixed blocklength `n : ℕ`, if `g ∈ Aut(α^n)` and `h ∈ Aut(α*)` satisfy
`y <+ x ↔ h.symm y <+ g x` for all `x ∈ α^n, y ∈ α*`, then:
1. `h` and `h.symm` map `WordLe α n` onto `WordLe α n`;
2. `k := h.symm|_{WordLe α n}` is an order automorphism of `(WordLe α n, List.Sublist)`;
3. `(h y).length = y.length` for every `y` of length `≤ n`;
4. `(g x).1 = (k x.toLe).1 = h.symm x.1` for every `x ∈ α^n`. -/
theorem fixedLengthSupportSymmetry_forces_truncSublistAut {α : Type*} [Nontrivial α]
    {n : ℕ} {g : Equiv.Perm (Word α n)} {h : Equiv.Perm (List α)}
    (hgh : ∀ (x : Word α n) (y : List α), List.Sublist y x.1 ↔ List.Sublist (h.symm y) (g x).1) :
    ∃ k : Equiv.Perm (WordLe α n),
      IsTruncSublistAut n k ∧
      (∀ y : WordLe α n, (k y).1 = h.symm y.1) ∧
      (∀ y : WordLe α n, (h y.1).length = y.1.length) ∧
      (∀ x : Word α n, (g x).1 = (k x.toLe).1) := by
  obtain ⟨a₀, _⟩ := exists_pair_ne α
  -- Step 1: `h.symm` and `h` preserve `length ≤ n`
  have hsymm_le : ∀ y : List α, y.length ≤ n → (h.symm y).length ≤ n := by
    intro y hy
    let x : Word α n := ⟨y ++ List.replicate (n - y.length) a₀, by simp; omega⟩
    have hyx : List.Sublist y x.1 := List.sublist_append_left y _
    have hsub : List.Sublist (h.symm y) (g x).1 := (hgh x y).mp hyx
    have := hsub.length_le
    rw [(g x).2] at this
    exact this
  have h_le : ∀ z : List α, z.length ≤ n → (h z).length ≤ n := by
    intro z hz
    let w : Word α n := ⟨z ++ List.replicate (n - z.length) a₀, by simp; omega⟩
    have hzw : List.Sublist z w.1 := List.sublist_append_left z _
    have hsub : List.Sublist (h z) (g.symm w).1 :=
      (hgh (g.symm w) (h z)).mpr (by simpa using hzw)
    have := hsub.length_le
    rw [(g.symm w).2] at this
    exact this
  let k : Equiv.Perm (WordLe α n) :=
    { toFun := fun y => ⟨h.symm y.1, hsymm_le y.1 y.2⟩
      invFun := fun z => ⟨h z.1, h_le z.1 z.2⟩
      left_inv := fun y => Subtype.ext (h.apply_symm_apply y.1)
      right_inv := fun z => Subtype.ext (h.symm_apply_apply z.1) }
  -- Step 2: `k` is an order automorphism of `(WordLe α n, List.Sublist)` via upper-set characterization
  have hk_aut : IsTruncSublistAut n k := by
    intro y z
    rw [sublist_iff_upperSet_subset n y z, sublist_iff_upperSet_subset n (k y) (k z)]
    constructor
    · intro hU w hkw
      have hzw : List.Sublist z.1 (g.symm w).1 := (hgh (g.symm w) z.1).mpr (by simpa [k] using hkw)
      have hyw : List.Sublist y.1 (g.symm w).1 := hU (g.symm w) hzw
      simpa [k] using (hgh (g.symm w) y.1).mp hyw
    · intro hU x hzx
      have hkzx : List.Sublist (k z).1 (g x).1 := (hgh x z.1).mp hzx
      have hkyx : List.Sublist (k y).1 (g x).1 := hU (g x) hkzx
      exact (hgh x y.1).mpr hkyx
  -- Step 3: `h` preserves length on `WordLe α n`
  have hh_len : ∀ y : WordLe α n, (h y.1).length = y.1.length := by
    intro y
    exact isTruncSublistAut_length (isTruncSublistAut_symm hk_aut) y
  -- Step 4: `(g x).1 = (k x.toLe).1` for every `x : Word α n`
  have hgx : ∀ x : Word α n, (g x).1 = (k x.toLe).1 := by
    intro x
    have hsub : List.Sublist (k x.toLe).1 (g x).1 := (hgh x x.1).mp (List.Sublist.refl x.1)
    have hlen : (k x.toLe).1.length = (g x).1.length := by
      rw [isTruncSublistAut_length hk_aut x.toLe, (g x).2]
      exact x.2
    exact (hsub.eq_of_length hlen).symm
  exact ⟨k, hk_aut, fun _ => rfl, hh_len, hgx⟩

lemma fixedLengthChannelGroup_eq_fixedLengthLe {α : Type*} [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (n : ℕ) :
    FixedLengthChannelGroup (α := α) d n = FixedLengthLeChannelGroup (α := α) d n := by
  ext g
  constructor
  · intro hg
    rcases hg with ⟨h, hh⟩
    have hsupp : ∀ (x : Word α n) (y : List α), List.Sublist y x.1 ↔ List.Sublist (h.symm y) (g x).1 :=
      fun x y => support_of_dcProb_eq hd0 hd1 (hh x y)
    rcases fixedLengthSupportSymmetry_forces_truncSublistAut hsupp with ⟨k, _, hk_eq, _, _⟩
    refine ⟨k.symm, fun x y => ?_⟩
    have h1 : (k.symm.symm y).1 = h.symm y.1 := hk_eq y
    rw [h1]
    exact hh x y.1
  · exact isFixedLengthLeChannelSymmetry_imp_fixedLength d n

/-! ### Part 2: Complete `q`-ary Classification (Theorem 5) -/

/-- **Theorem 5(a) (All-length `q`-ary classification):** For any nontrivial alphabet `α`
and any `d ∈ (0, 1)`, `ChannelGroup d = UnrestrictedChannelGroup d` and consists precisely
of the canonical symmetries `qaryCanonical σ r` (`σ ∈ Equiv.Perm α`, `r : Bool`). -/
theorem qary_unrestrictedChannelGroup_iff {α : Type*} [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (g : Equiv.Perm (List α)) :
    g ∈ UnrestrictedChannelGroup d ↔ ∃ (σ : Equiv.Perm α) (r : Bool), g = qaryCanonical σ r := by
  constructor
  · intro hg
    rcases isUnrestrictedChannelSymmetry_imp_support hd0 hd1 hg with ⟨h, hgh⟩
    rcases supportSymmetry_forces_sublistAut_and_witness hgh with ⟨haut, _, _⟩
    exact isSublistAut_classification haut
  · rintro ⟨σ, r, rfl⟩
    exact channelGroup_le_unrestricted d (qaryCanonical_mem_channelGroup d σ r)

theorem qary_channelGroup_iff {α : Type*} [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (g : Equiv.Perm (List α)) :
    g ∈ ChannelGroup d ↔ ∃ (σ : Equiv.Perm α) (r : Bool), g = qaryCanonical σ r := by
  constructor
  · intro hg
    exact (qary_unrestrictedChannelGroup_iff hd0 hd1 g).mp (channelGroup_le_unrestricted d hg)
  · rintro ⟨σ, r, rfl⟩
    exact qaryCanonical_mem_channelGroup d σ r

theorem qary_channelGroup_eq_unrestricted {α : Type*} [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ChannelGroup (α := α) d = UnrestrictedChannelGroup (α := α) d := by
  ext g
  rw [qary_channelGroup_iff hd0 hd1, qary_unrestrictedChannelGroup_iff hd0 hd1]

theorem qary_witness_unique {α : Type*} [DecidableEq α] {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) {g h : Equiv.Perm (List α)}
    (hgh : ∀ x y : List α, dcProb d (g x) (h.symm y) = dcProb d x y) :
    h = g.symm :=
  (supportSymmetry_forces_sublistAut_and_witness
    (fun x y => support_of_dcProb_eq hd0 hd1 (hgh x y))).2.2

/-- Explicit equivalence `Equiv.Perm α × Bool ≃ ChannelGroup d` for `d ∈ (0, 1)`. -/
noncomputable def qaryChannelGroupEquiv {α : Type*} [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    (Equiv.Perm α × Bool) ≃ ChannelGroup (α := α) d :=
  Equiv.ofBijective
    (fun p => ⟨qaryCanonical p.1 p.2, qaryCanonical_mem_channelGroup d p.1 p.2⟩)
    ⟨fun _ _ h => qaryCanonical_injective (congrArg Subtype.val h),
     fun ⟨g, hg⟩ => by
       rcases (qary_channelGroup_iff hd0 hd1 g).mp hg with ⟨σ, r, rfl⟩
       exact ⟨(σ, r), rfl⟩⟩

theorem qary_channelGroup_card {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) [Fintype (ChannelGroup (α := α) d)] :
    Fintype.card (ChannelGroup (α := α) d) = 2 * (Fintype.card α).factorial := by
  rw [← Fintype.card_congr (qaryChannelGroupEquiv hd0 hd1), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_bool, mul_comm]

/-- **Theorem 5(a) (Fixed-blocklength `q`-ary classification, `n ≥ 3`):** For any nontrivial
alphabet `α`, any `d ∈ (0, 1)`, and any `n ≥ 3`, `FixedLengthChannelGroup d n` coincides
with the canonical `qaryCanonicalRestrict n σ r` of exact order `2 * q!`. -/
theorem qary_fixedLengthChannelGroup_iff_ge_three {α : Type*} [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) {n : ℕ} (hn : 3 ≤ n) (g : Equiv.Perm (Word α n)) :
    g ∈ FixedLengthChannelGroup d n ↔
      ∃ (σ : Equiv.Perm α) (r : Bool), g = qaryCanonicalRestrict n σ r := by
  constructor
  · intro hg
    rcases isFixedLengthChannelSymmetry_imp_support hd0 hd1 hg with ⟨h, hgh⟩
    rcases fixedLengthSupportSymmetry_forces_truncSublistAut hgh with ⟨k, hk_aut, _, _, hgx⟩
    rcases isTruncSublistAut_classification hn hk_aut with ⟨σ, r, rfl⟩
    refine ⟨σ, r, Equiv.ext fun x => Subtype.ext ?_⟩
    exact hgx x
  · rintro ⟨σ, r, rfl⟩
    exact qaryCanonicalRestrict_mem_fixedLengthChannelGroup d n σ r

noncomputable def qaryFixedLengthEquivGeThree {α : Type*} [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) {n : ℕ} (hn : 3 ≤ n) :
    (Equiv.Perm α × Bool) ≃ FixedLengthChannelGroup (α := α) d n :=
  Equiv.ofBijective
    (fun p => ⟨qaryCanonicalRestrict n p.1 p.2,
      qaryCanonicalRestrict_mem_fixedLengthChannelGroup d n p.1 p.2⟩)
    ⟨fun _ _ h => qaryCanonicalRestrict_injective (by omega) (congrArg Subtype.val h),
     fun ⟨g, hg⟩ => by
       rcases (qary_fixedLengthChannelGroup_iff_ge_three hd0 hd1 hn g).mp hg with ⟨σ, r, rfl⟩
       exact ⟨(σ, r), rfl⟩⟩

theorem qary_fixedLengthChannelGroup_card_ge_three {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) {n : ℕ} (hn : 3 ≤ n)
    [Fintype (FixedLengthChannelGroup (α := α) d n)] :
    Fintype.card (FixedLengthChannelGroup (α := α) d n) = 2 * (Fintype.card α).factorial := by
  rw [← Fintype.card_congr (qaryFixedLengthEquivGeThree hd0 hd1 hn), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_bool, mul_comm]

/-! ### Part 2b: Exact `n = 2` Enlargement for `q`-ary Deletion Channel (`q! * 2^(C(q, 2))`) -/

/-- Off-diagonal unordered pairs `{a, b}` (`a ≠ b`) in `Sym2 α`. -/
abbrev OffDiagPair (α : Type*) := {p : Sym2 α // ¬ p.IsDiag}

/-- Action on `WordLe α 2` indexed by `σ : Equiv.Perm α` and an independent orientation choice
`s : OffDiagPair α → Bool` for each unordered pair `{a, b}` (`a ≠ b`). -/
def qaryLen2LeFun {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (s : OffDiagPair α → Bool) (x : WordLe α 2) : WordLe α 2 :=
  match hx : x.1 with
  | [] => ⟨[], by simp⟩
  | [a] => ⟨[σ a], by simp⟩
  | [a, b] =>
    if hab : a = b then ⟨[σ a, σ a], by simp⟩
    else if s ⟨s(a, b), by simp [hab]⟩ then
      ⟨[σ b, σ a], by simp⟩
    else
      ⟨[σ a, σ b], by simp⟩
  | _ :: _ :: _ :: _ =>
    absurd (by have := x.2; rw [hx] at this; simp at this : False) False.elim

lemma qaryLen2LeFun_nil {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (s : OffDiagPair α → Bool) (h : ([] : List α).length ≤ 2) :
    qaryLen2LeFun σ s ⟨[], h⟩ = ⟨[], by simp⟩ := rfl

lemma qaryLen2LeFun_singleton {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (s : OffDiagPair α → Bool) (a : α) (h : ([a] : List α).length ≤ 2) :
    qaryLen2LeFun σ s ⟨[a], h⟩ = ⟨[σ a], by simp⟩ := rfl

lemma qaryLen2LeFun_pair_eq {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (s : OffDiagPair α → Bool) (a : α) (h : ([a, a] : List α).length ≤ 2) :
    qaryLen2LeFun σ s ⟨[a, a], h⟩ = ⟨[σ a, σ a], by simp⟩ := by
  unfold qaryLen2LeFun
  simp

lemma qaryLen2LeFun_pair_ne {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (s : OffDiagPair α → Bool) {a b : α} (hab : a ≠ b)
    (h : ([a, b] : List α).length ≤ 2) :
    qaryLen2LeFun σ s ⟨[a, b], h⟩ =
      if s ⟨s(a, b), by simp [hab]⟩ then ⟨[σ b, σ a], by simp⟩ else ⟨[σ a, σ b], by simp⟩ := by
  unfold qaryLen2LeFun
  dsimp only
  rw [dite_eq_right hab]

lemma qaryLen2LeFun_len {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (s : OffDiagPair α → Bool) (x : WordLe α 2) :
    (qaryLen2LeFun σ s x).1.length = x.1.length := by
  rcases x with ⟨l, hl⟩
  cases l with
  | nil => rfl
  | cons a lr =>
    cases lr with
    | nil => rfl
    | cons b lr2 =>
      cases lr2 with
      | cons _ _ => simp at hl
      | nil =>
        by_cases hab : a = b
        · subst hab; rw [qaryLen2LeFun_pair_eq]; rfl
        · rw [qaryLen2LeFun_pair_ne σ s hab]; split_ifs <;> rfl

/-- The bijection on `WordLe α 2` parameterized by `(σ, s)`. -/
def qaryLen2LePerm {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (s : OffDiagPair α → Bool) : Equiv.Perm (WordLe α 2) where
  toFun := qaryLen2LeFun σ s
  invFun := qaryLen2LeFun σ.symm (fun p =>
    s ⟨Sym2.map σ.symm p.1, by
      rcases p with ⟨q, hq⟩
      induction q using Sym2.ind with
      | _ u v =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hq ⊢
        intro heq; exact hq (σ.symm.injective heq)⟩)
  left_inv := fun ⟨l, hl⟩ => by
    cases l with
    | nil => rfl
    | cons a lr =>
      cases lr with
      | nil =>
        rw [qaryLen2LeFun_singleton, qaryLen2LeFun_singleton]
        apply Subtype.ext; simp
      | cons b lr2 =>
        cases lr2 with
        | cons _ _ => simp at hl
        | nil =>
          by_cases hab : a = b
          · subst hab
            rw [qaryLen2LeFun_pair_eq, qaryLen2LeFun_pair_eq]
            apply Subtype.ext; simp
          · have hσab : σ a ≠ σ b := fun h => hab (σ.injective h)
            have hσba : σ b ≠ σ a := Ne.symm hσab
            have hmap1 : Sym2.map σ.symm s(σ a, σ b) = s(a, b) := by simp
            have hmap2 : Sym2.map σ.symm s(σ b, σ a) = s(a, b) := by
              rw [Sym2.map_mk, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Sym2.eq_swap]
            rw [qaryLen2LeFun_pair_ne σ s hab]
            cases hs : s ⟨s(a, b), by simp [hab]⟩ with
            | true =>
              simp only [ite_true]
              rw [qaryLen2LeFun_pair_ne σ.symm _ hσba]
              have harg : (⟨Sym2.map σ.symm s(σ b, σ a), by
                  simp [Sym2.map_mk, Ne.symm hab]⟩ : OffDiagPair α) =
                  ⟨s(a, b), by simp [hab]⟩ := Subtype.ext hmap2
              simp only [harg, hs, ite_true]
              apply Subtype.ext; simp
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              rw [qaryLen2LeFun_pair_ne σ.symm _ hσab]
              have harg : (⟨Sym2.map σ.symm s(σ a, σ b), by
                  simp [Sym2.map_mk, hab]⟩ : OffDiagPair α) =
                  ⟨s(a, b), by simp [hab]⟩ := Subtype.ext hmap1
              simp only [harg, hs, Bool.false_eq_true, ite_false]
              apply Subtype.ext; simp
  right_inv := fun ⟨l, hl⟩ => by
    cases l with
    | nil => rfl
    | cons a lr =>
      cases lr with
      | nil =>
        rw [qaryLen2LeFun_singleton, qaryLen2LeFun_singleton]
        apply Subtype.ext; simp
      | cons b lr2 =>
        cases lr2 with
        | cons _ _ => simp at hl
        | nil =>
          by_cases hab : a = b
          · subst hab
            rw [qaryLen2LeFun_pair_eq, qaryLen2LeFun_pair_eq]
            apply Subtype.ext; simp
          · have hσab : σ.symm a ≠ σ.symm b := fun h => hab (σ.symm.injective h)
            have hσba : σ.symm b ≠ σ.symm a := Ne.symm hσab
            have hmap_ab : Sym2.map σ.symm s(a, b) = s(σ.symm a, σ.symm b) := rfl
            have hmap_ba : s(σ.symm b, σ.symm a) = Sym2.map σ.symm s(a, b) := by
              rw [hmap_ab, Sym2.eq_swap]
            rw [qaryLen2LeFun_pair_ne σ.symm _ hab]
            cases hs : s ⟨Sym2.map σ.symm s(a, b), by simp [Sym2.map_mk, hσab]⟩ with
            | true =>
              simp only [ite_true]
              rw [qaryLen2LeFun_pair_ne σ s hσba]
              have harg : (⟨s(σ.symm b, σ.symm a), by simp [hσba]⟩ : OffDiagPair α) =
                  ⟨Sym2.map σ.symm s(a, b), by simp [Sym2.map_mk, hσab]⟩ := Subtype.ext hmap_ba
              simp only [harg, hs, ite_true]
              apply Subtype.ext; simp
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              rw [qaryLen2LeFun_pair_ne σ s hσab]
              have harg : (⟨s(σ.symm a, σ.symm b), by simp [hσab]⟩ : OffDiagPair α) =
                  ⟨Sym2.map σ.symm s(a, b), by simp [Sym2.map_mk, hσab]⟩ := Subtype.ext hmap_ab.symm
              simp only [harg, hs, Bool.false_eq_true, ite_false]
              apply Subtype.ext; simp

/-- Restriction of `qaryLen2LePerm σ s` to `Word α 2`. -/
def qaryLen2Perm {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (s : OffDiagPair α → Bool) : Equiv.Perm (Word α 2) where
  toFun x := ⟨(qaryLen2LePerm σ s x.toLe).1,
    (qaryLen2LeFun_len σ s x.toLe).trans x.2⟩
  invFun x := ⟨((qaryLen2LePerm σ s).symm x.toLe).1,
    (qaryLen2LeFun_len σ.symm _ x.toLe).trans x.2⟩
  left_inv x := Subtype.ext (by
    have h := congrArg Subtype.val ((qaryLen2LePerm σ s).symm_apply_apply x.toLe)
    exact h)
  right_inv x := Subtype.ext (by
    have h := congrArg Subtype.val ((qaryLen2LePerm σ s).apply_symm_apply x.toLe)
    exact h)

lemma qaryLen2Perm_mem_fixedLengthChannelGroup {α : Type*} [DecidableEq α]
    (d : ℝ) (σ : Equiv.Perm α) (s : OffDiagPair α → Bool) :
    qaryLen2Perm σ s ∈ FixedLengthChannelGroup d 2 := by
  apply isFixedLengthLeChannelSymmetry_imp_fixedLength d 2
  refine ⟨(qaryLen2LePerm σ s).symm, fun x y => ?_⟩
  simp only [Equiv.symm_symm]
  have hxlen : (qaryLen2Perm σ s x).1.length = x.1.length := by rw [(qaryLen2Perm σ s x).2, x.2]
  have hylen : (qaryLen2LePerm σ s y).1.length = y.1.length := qaryLen2LeFun_len σ s y
  rw [dcProb_eq_subseqCount_mul, dcProb_eq_subseqCount_mul, hxlen, hylen]
  congr 2
  norm_cast
  rcases x with ⟨xl, hxl⟩
  cases xl with
  | nil => simp at hxl
  | cons a xr =>
    cases xr with
    | nil => simp at hxl
    | cons b xr2 =>
      cases xr2 with
      | cons _ _ => simp at hxl
      | nil =>
        rcases y with ⟨yl, hyl⟩
        cases yl with
        | nil =>
          simp [qaryLen2LePerm, qaryLen2LeFun, subseqCount_nil_right]
        | cons c yr =>
          cases yr with
          | nil =>
            change subseqCount (qaryLen2LeFun σ s ⟨[a, b], by simp⟩).1 [σ c] =
              subseqCount [a, b] [c]
            by_cases hab : a = b
            · subst hab
              rw [qaryLen2LeFun_pair_eq]
              simp [subseqCount, σ.injective.eq_iff]
            · rw [qaryLen2LeFun_pair_ne σ s hab]
              cases s ⟨s(a, b), by simp [hab]⟩
              · simp [subseqCount, σ.injective.eq_iff]
              · simp [subseqCount, σ.injective.eq_iff]; omega
          | cons e yr2 =>
            cases yr2 with
            | cons _ _ => simp at hyl
            | nil =>
              have hsc2 : ∀ u₁ u₂ v₁ v₂ : α,
                  subseqCount [u₁, u₂] [v₁, v₂] = if [u₁, u₂] = [v₁, v₂] then 1 else 0 := by
                intro u₁ u₂ v₁ v₂
                simp only [subseqCount, List.cons.injEq, and_true]
                by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [h1, h2]
              have hx_eq : (qaryLen2Perm σ s ⟨[a, b], hxl⟩).1 =
                  (qaryLen2LePerm σ s ⟨[a, b], by simp⟩).1 := rfl
              rw [hx_eq]
              have hlen1 : (qaryLen2LePerm σ s ⟨[a, b], by simp⟩).1.length = 2 :=
                qaryLen2LeFun_len σ s ⟨[a, b], by simp⟩
              have hlen2 : (qaryLen2LePerm σ s ⟨[c, e], hyl⟩).1.length = 2 :=
                qaryLen2LeFun_len σ s ⟨[c, e], hyl⟩
              cases hl1 : (qaryLen2LePerm σ s ⟨[a, b], by simp⟩).1 with
              | nil => rw [hl1] at hlen1; simp at hlen1
              | cons u₁ ur =>
                cases ur with
                | nil => rw [hl1] at hlen1; simp at hlen1
                | cons u₂ ur2 =>
                  cases ur2 with
                  | cons _ _ => rw [hl1] at hlen1; simp at hlen1
                  | nil =>
                    cases hl2 : (qaryLen2LePerm σ s ⟨[c, e], hyl⟩).1 with
                    | nil => rw [hl2] at hlen2; simp at hlen2
                    | cons v₁ vr =>
                      cases vr with
                      | nil => rw [hl2] at hlen2; simp at hlen2
                      | cons v₂ vr2 =>
                        cases vr2 with
                        | cons _ _ => rw [hl2] at hlen2; simp at hlen2
                        | nil =>
                          rw [hsc2, hsc2]
                          have hiff : ([u₁, u₂] = [v₁, v₂]) ↔ ([a, b] = [c, e]) := by
                            rw [← hl1, ← hl2]
                            constructor
                            · intro h
                              have := (qaryLen2LePerm σ s).injective (Subtype.ext h)
                              exact congrArg Subtype.val this
                            · intro h
                              have : (⟨[a, b], by simp⟩ : WordLe α 2) = ⟨[c, e], hyl⟩ := Subtype.ext h
                              exact congrArg (fun z => (qaryLen2LePerm σ s z).1) this
                          simp [hiff]

lemma qaryLen2Perm_injective {α : Type*} [DecidableEq α] :
    Function.Injective (fun p : Equiv.Perm α × (OffDiagPair α → Bool) => qaryLen2Perm p.1 p.2) := by
  rintro ⟨σ₁, s₁⟩ ⟨σ₂, s₂⟩ heq
  have hσ : σ₁ = σ₂ := by
    ext a
    have hw := congrArg (fun f : Equiv.Perm (Word α 2) => (f ⟨[a, a], rfl⟩).1) heq
    change (qaryLen2LeFun σ₁ s₁ ⟨[a, a], _⟩).1 = (qaryLen2LeFun σ₂ s₂ ⟨[a, a], _⟩).1 at hw
    rw [qaryLen2LeFun_pair_eq, qaryLen2LeFun_pair_eq] at hw
    simp only [List.cons.injEq, and_true] at hw
    exact hw.1
  subst hσ
  have hs : s₁ = s₂ := by
    funext ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hp
      have hw := congrArg (fun f : Equiv.Perm (Word α 2) => (f ⟨[a, b], rfl⟩).1) heq
      change (qaryLen2LeFun σ₁ s₁ ⟨[a, b], _⟩).1 = (qaryLen2LeFun σ₁ s₂ ⟨[a, b], _⟩).1 at hw
      rw [qaryLen2LeFun_pair_ne σ₁ s₁ hab, qaryLen2LeFun_pair_ne σ₁ s₂ hab] at hw
      cases h1 : s₁ ⟨s(a, b), hp⟩ <;> cases h2 : s₂ ⟨s(a, b), hp⟩
      · rfl
      · simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, List.cons.injEq, and_true] at hw
        exact absurd (σ₁.injective hw.1) hab
      · simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, List.cons.injEq, and_true] at hw
        exact absurd (σ₁.injective hw.1.symm) hab
      · rfl
  simp [hs]

/-- Exact equivalence for `n = 2` over any nontrivial alphabet `α` (`d ∈ (0, 1)`):
`FixedLengthChannelGroup d 2 ≃ Equiv.Perm α × (OffDiagPair α → Bool)`. -/
noncomputable def qaryFixedLengthTwoEquiv {α : Type*} [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    (Equiv.Perm α × (OffDiagPair α → Bool)) ≃ FixedLengthChannelGroup (α := α) d 2 :=
  Equiv.ofBijective
    (fun p => ⟨qaryLen2Perm p.1 p.2, qaryLen2Perm_mem_fixedLengthChannelGroup d p.1 p.2⟩)
    ⟨fun _ _ h => qaryLen2Perm_injective (congrArg Subtype.val h),
     fun ⟨g, hg⟩ => by
       rcases isFixedLengthChannelSymmetry_imp_support hd0 hd1 hg with ⟨h, hgh⟩
       rcases fixedLengthSupportSymmetry_forces_truncSublistAut hgh with ⟨k, hk_aut, _, _, hgx⟩
       let σ : Equiv.Perm α := truncAutLetterPerm (by omega) k hk_aut
       let k₁ : Equiv.Perm (WordLe α 2) := (qaryCanonicalLe 2 σ false).symm * k
       have hk₁ : IsTruncSublistAut 2 k₁ :=
         isTruncSublistAut_mul (isTruncSublistAut_symm (isTruncSublistAut_qaryCanonicalLe 2 σ false))
           hk_aut
       have hfix1 : ∀ a : α, (k₁ ⟨[a], by simp⟩).1 = [a] := by
         intro a
         change ((k ⟨[a], by simp⟩).1.map σ.symm) = [a]
         rw [truncAutLetterPerm_spec (by omega) hk_aut a]
         simp [σ]
       -- Determine the orientation choice `s : OffDiagPair α → Bool` on each unordered pair `{a, b}`
       have hlen2 : ∀ a b : α, (k₁ ⟨[a, b], by simp⟩).1 = [a, b] ∨
           (k₁ ⟨[a, b], by simp⟩).1 = [b, a] := by
         -- Deduce from `isTruncSublistAut_length` and `del1Set` preservation on length-2 words
         intro a b
         have hsub_a : List.Sublist [a] (k₁ ⟨[a, b], by simp⟩).1 := by
           have := (hk₁ ⟨[a], by simp⟩ ⟨[a, b], by simp⟩).mp (by simp)
           rwa [hfix1 a] at this
         have hsub_b : List.Sublist [b] (k₁ ⟨[a, b], by simp⟩).1 := by
           have := (hk₁ ⟨[b], by simp⟩ ⟨[a, b], by simp⟩).mp (by simp)
           rwa [hfix1 b] at this
         have hlen := isTruncSublistAut_length hk₁ ⟨[a, b], by simp⟩
         simp only [List.length_cons, List.length_nil] at hlen
         cases hw : (k₁ ⟨[a, b], by simp⟩).1 with
         | nil => rw [hw] at hlen; simp at hlen
         | cons u₁ ur =>
           cases ur with
           | nil => rw [hw] at hlen; simp at hlen
           | cons u₂ ur2 =>
             cases ur2 with
             | cons _ _ => rw [hw] at hlen; simp at hlen
             | nil =>
               rw [hw] at hsub_a hsub_b
               have hmem_a : a ∈ [u₁, u₂] := hsub_a.subset (by simp)
               have hmem_b : b ∈ [u₁, u₂] := hsub_b.subset (by simp)
               -- Also any `u ∈ [u₁, u₂]` lies in `[a, b]`
               have hsub_u1 : List.Sublist [u₁] [a, b] := by
                 have h1 : List.Sublist (k₁ ⟨[u₁], by simp⟩).1 (k₁ ⟨[a, b], by simp⟩).1 := by
                   rw [hfix1 u₁, hw]; simp
                 exact (hk₁ ⟨[u₁], by simp⟩ ⟨[a, b], by simp⟩).mpr h1
               have hsub_u2 : List.Sublist [u₂] [a, b] := by
                 have h2 : List.Sublist (k₁ ⟨[u₂], by simp⟩).1 (k₁ ⟨[a, b], by simp⟩).1 := by
                   rw [hfix1 u₂, hw]; simp
                 exact (hk₁ ⟨[u₂], by simp⟩ ⟨[a, b], by simp⟩).mpr h2
               have hu1 : u₁ = a ∨ u₁ = b := by simpa using hsub_u1.subset (by simp)
               have hu2 : u₂ = a ∨ u₂ = b := by simpa using hsub_u2.subset (by simp)
               have ha : a = u₁ ∨ a = u₂ := by simpa using hmem_a
               have hb : b = u₁ ∨ b = u₂ := by simpa using hmem_b
               rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
               · rcases hb with rfl | rfl <;> left <;> rfl
               · left; rfl
               · right; rfl
               · rcases ha with rfl | rfl <;> left <;> rfl
       have hsymm_pair : ∀ a b : α, a ≠ b →
           ((k₁ ⟨[a, b], by simp⟩).1 = [b, a] ↔ (k₁ ⟨[b, a], by simp⟩).1 = [a, b]) := by
         intro a b hab
         constructor
         · intro h
           rcases hlen2 b a with hfix | hflip
           · exfalso
             have heq : (⟨[b, a], by simp⟩ : WordLe α 2) = ⟨[a, b], by simp⟩ :=
               k₁.injective (Subtype.ext (hfix.trans h.symm))
             have hv := congrArg Subtype.val heq
             simp only [List.cons.injEq, and_true] at hv
             exact hab hv.1.symm
           · exact hflip
         · intro h
           rcases hlen2 a b with hfix | hflip
           · exfalso
             have heq : (⟨[a, b], by simp⟩ : WordLe α 2) = ⟨[b, a], by simp⟩ :=
               k₁.injective (Subtype.ext (hfix.trans h.symm))
             have hv := congrArg Subtype.val heq
             simp only [List.cons.injEq, and_true] at hv
             exact hab hv.1
           · exact hflip
       let sFun : α → α → Bool := fun a b => decide ((k₁ ⟨[a, b], by simp⟩).1 = [b, a])
       have hsSymm : ∀ a b : α, sFun a b = sFun b a := by
         intro a b
         by_cases hab : a = b
         · subst hab; rfl
         · simp only [sFun, decide_eq_decide]
           exact hsymm_pair a b hab
       let s : OffDiagPair α → Bool := fun p => Sym2.lift ⟨sFun, hsSymm⟩ p.1
       refine ⟨(σ, s), Subtype.ext (Equiv.ext fun x => Subtype.ext ?_)⟩
       rcases x with ⟨xl, hxl⟩
       cases xl with
       | nil => simp at hxl
       | cons a xr =>
         cases xr with
         | nil => simp at hxl
         | cons b xr2 =>
           cases xr2 with
           | cons _ _ => simp at hxl
           | nil =>
             rw [hgx ⟨[a, b], hxl⟩]
             have hk_eq : (k ⟨[a, b], by simp⟩).1 = ((k₁ ⟨[a, b], by simp⟩).1).map σ := by
               have : k = qaryCanonicalLe 2 σ false * k₁ := Equiv.ext fun z => by simp [k₁]
               rw [this]
               rfl
             change (qaryLen2LeFun σ s ⟨[a, b], by simp⟩).1 = (k ⟨[a, b], by simp⟩).1
             rw [hk_eq]
             unfold qaryLen2LeFun
             by_cases hab : a = b
             · subst hab
               simp only [dite_true]
               rcases hlen2 a a with h | h <;> rw [h] <;> rfl
             · dsimp only
               rw [dite_eq_right hab]
               have hs_val : s ⟨s(a, b), by simp [hab]⟩ =
                   decide ((k₁ ⟨[a, b], by simp⟩).1 = [b, a]) := rfl
               rw [hs_val]
               rcases hlen2 a b with hfix | hflip
               · have hne : [a, b] ≠ [b, a] := by simp [hab]
                 simp [hfix, hne]
               · simp [hflip]⟩

theorem qary_fixedLengthChannelGroup_card_two {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    [Fintype (FixedLengthChannelGroup (α := α) d 2)] :
    Fintype.card (FixedLengthChannelGroup (α := α) d 2) =
      (Fintype.card α).factorial * 2 ^ (Fintype.card α).choose 2 := by
  rw [← Fintype.card_congr (qaryFixedLengthTwoEquiv hd0 hd1), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fun, Fintype.card_bool]
  congr 2
  -- Compute `Fintype.card (OffDiagPair α) = (Fintype.card α).choose 2` via `Finset.powersetCard 2`
  have hcard_offdiag : Fintype.card (OffDiagPair α) = (Fintype.card α).choose 2 := by
    let toPairSet : OffDiagPair α → {S : Finset α // S ∈ Finset.powersetCard 2 (Finset.univ : Finset α)} :=
      fun ⟨p, hp⟩ =>
        ⟨p.toFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          induction p using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hp
            simpa [Sym2.toFinset_mk_eq] using Finset.card_pair hab⟩⟩
    have hbij : Function.Bijective toPairSet := by
      constructor
      · rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
        apply Subtype.ext
        have hfs : p₁.toFinset = p₂.toFinset := congrArg Subtype.val heq
        induction p₁ using Sym2.ind with
        | _ a b =>
          induction p₂ using Sym2.ind with
          | _ c d =>
            have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hp₁
            have hcd : c ≠ d := by simpa [Sym2.mk_isDiag_iff] using hp₂
            have hpair : ({a, b} : Finset α) = {c, d} := by
              simpa [Sym2.toFinset_mk_eq] using hfs
            have ha : a ∈ ({c, d} : Finset α) := by rw [← hpair]; simp
            have hb : b ∈ ({c, d} : Finset α) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rw [Sym2.eq_iff]
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hab
      · rintro ⟨S, hS⟩
        have hcard2 : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
        rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, rfl⟩
        refine ⟨⟨s(a, b), by simp [hab]⟩, Subtype.ext ?_⟩
        simp [toPairSet, Sym2.toFinset_mk_eq]
    rw [Fintype.card_congr (Equiv.ofBijective toPairSet hbij), Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ]
  exact hcard_offdiag

/-! ### Part 3: Complete Resolution of Pernice (2022) Conjecture IV.3 (Theorem 4) -/

/-- **Theorem 4(a) (Pernice Definition II.6 & Polyanskiy unrestricted):** For EVERY `d ∈ (0, 1)`,
the all-length channel group `ChannelGroup d` (and `UnrestrictedChannelGroup d`) of the BDC
is precisely the Klein four-group `V_4 = {id, flip, rev, flip ∘ rev}` of exact order `4`. -/
theorem bdc_channelGroup_eq_V4 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (g : Equiv.Perm (List Bool)) :
    g ∈ ChannelGroup d ↔ ∃ f r : Bool, g = bdcCanonical f r := by
  rw [qary_channelGroup_iff hd0 hd1]
  constructor
  · rintro ⟨σ, r, rfl⟩
    have hσ : σ = 1 ∨ σ = boolFlip := by
      cases h0 : σ false with
      | false =>
        left; ext b; cases b
        · exact h0
        · cases h1 : σ true with
          | true => rfl
          | false => exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      | true =>
        right; ext b; cases b
        · exact h0
        · cases h1 : σ true with
          | false => rfl
          | true => exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
    rcases hσ with rfl | rfl
    · exact ⟨false, r, rfl⟩
    · exact ⟨true, r, rfl⟩
  · rintro ⟨f, r, rfl⟩
    exact ⟨if f then boolFlip else 1, r, rfl⟩

theorem bdc_unrestrictedChannelGroup_eq_V4 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (g : Equiv.Perm (List Bool)) :
    g ∈ UnrestrictedChannelGroup d ↔ ∃ f r : Bool, g = bdcCanonical f r := by
  rw [← qary_channelGroup_eq_unrestricted hd0 hd1]
  exact bdc_channelGroup_eq_V4 hd0 hd1 g

theorem bdc_channelGroup_card {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    [Fintype (ChannelGroup (α := Bool) d)] :
    Fintype.card (ChannelGroup (α := Bool) d) = 4 := by
  rw [qary_channelGroup_card hd0 hd1]
  decide

/-- Every element of `ChannelGroup d` for the BDC is an involution (`g.symm = g`) and its
witnessing output automorphism is uniquely `h = g`. -/
theorem bdc_witness_unique_and_involution {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {g h : Equiv.Perm (List Bool)}
    (hgh : ∀ x y : List Bool, dcProb d (g x) (h.symm y) = dcProb d x y) :
    h = g.symm ∧ g.symm = g := by
  have hh := qary_witness_unique hd0 hd1 hgh
  have hg : g ∈ UnrestrictedChannelGroup d := ⟨h, hgh⟩
  rcases (bdc_unrestrictedChannelGroup_eq_V4 hd0 hd1 g).mp hg with ⟨f, r, rfl⟩
  have hnotnot : ((fun x : Bool => !x) ∘ (fun x : Bool => !x)) = id := by
    funext b; cases b <;> rfl
  refine ⟨hh, Equiv.ext fun x => ?_⟩
  rw [Equiv.symm_apply_eq]
  cases f <;> cases r <;>
    simp [bdcCanonical, qaryCanonical_apply, boolFlip, List.map_reverse, hnotnot]

/-- **Theorem 4(b) (Fixed-blocklength BDC classification for ALL `n : ℕ`):** For EVERY `d ∈ (0, 1)`
and EVERY blocklength `n : ℕ` (`n = 0, 1, 2, 3, ...`), the fixed-blocklength channel group
`FixedLengthChannelGroup d n` consists precisely of the `V_4`-restrictions `bdcCanonicalRestrict n f r`. -/
theorem bdc_fixedLengthChannelGroup_eq_V4 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (n : ℕ) (g : Equiv.Perm (Word Bool n)) :
    g ∈ FixedLengthChannelGroup d n ↔ ∃ f r : Bool, g = bdcCanonicalRestrict n f r := by
  constructor
  · intro hg
    match n with
    | 0 =>
      refine ⟨false, false, Equiv.ext fun x => Subtype.ext ?_⟩
      have h1 : (g x).1 = [] := List.eq_nil_of_length_eq_zero (g x).2
      have h2 : x.1 = [] := List.eq_nil_of_length_eq_zero x.2
      simp [bdcCanonicalRestrict, restrictPerm, bdcCanonical, qaryCanonical_apply, h1, h2]
    | 1 =>
      have hlen1 : ∀ w : Word Bool 1, w.1 = [false] ∨ w.1 = [true] := by
        rintro ⟨l, hl⟩
        cases l with
        | nil => simp at hl
        | cons b lr =>
          cases lr with
          | cons _ _ => simp at hl
          | nil => cases b <;> simp
      rcases hlen1 (g ⟨[false], rfl⟩) with h0 | h0
      · refine ⟨false, false, Equiv.ext fun x => Subtype.ext ?_⟩
        rcases hlen1 x with hx | hx
        · have hx' : x = ⟨[false], rfl⟩ := Subtype.ext hx
          rw [hx', h0]; rfl
        · have hx' : x = ⟨[true], rfl⟩ := Subtype.ext hx
          rw [hx']
          rcases hlen1 (g ⟨[true], rfl⟩) with h1 | h1
          · exfalso
            have := g.injective (Subtype.ext (h1.trans h0.symm))
            have := congrArg Subtype.val this
            simp at this
          · rw [h1]; rfl
      · refine ⟨true, false, Equiv.ext fun x => Subtype.ext ?_⟩
        rcases hlen1 x with hx | hx
        · have hx' : x = ⟨[false], rfl⟩ := Subtype.ext hx
          rw [hx', h0]; rfl
        · have hx' : x = ⟨[true], rfl⟩ := Subtype.ext hx
          rw [hx']
          rcases hlen1 (g ⟨[true], rfl⟩) with h1 | h1
          · rw [h1]; rfl
          · exfalso
            have := g.injective (Subtype.ext (h1.trans h0.symm))
            have := congrArg Subtype.val this
            simp at this
    | n + 2 =>
      rcases isFixedLengthChannelSymmetry_imp_support hd0 hd1 hg with ⟨h, hgh⟩
      rcases fixedLengthSupportSymmetry_forces_truncSublistAut hgh with ⟨k, hk_aut, _, _, hgx⟩
      rcases isTruncSublistAut_bool_classification (by omega : 2 ≤ n + 2) hk_aut with ⟨f, r, rfl⟩
      refine ⟨f, r, Equiv.ext fun x => Subtype.ext ?_⟩
      exact hgx x
  · rintro ⟨f, r, rfl⟩
    exact bdcCanonicalRestrict_mem_fixedLengthChannelGroup d n f r

theorem bdc_fixedLength_card_zero {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    [Fintype (FixedLengthChannelGroup (α := Bool) d 0)] :
    Fintype.card (FixedLengthChannelGroup (α := Bool) d 0) = 1 := by
  have heq : Fintype.card (FixedLengthChannelGroup (α := Bool) d 0) = Fintype.card Unit := by
    refine Fintype.card_congr
      { toFun := fun _ => ()
        invFun := fun _ => ⟨1, (FixedLengthChannelGroup d 0).one_mem⟩
        left_inv := fun ⟨g, hg⟩ => by
          apply Subtype.ext
          rcases (bdc_fixedLengthChannelGroup_eq_V4 hd0 hd1 0 g).mp hg with ⟨f, r, rfl⟩
          exact Equiv.ext fun x => Subtype.ext (by
            have h1 := List.eq_nil_of_length_eq_zero (bdcCanonicalRestrict 0 f r x).2
            have h2 := List.eq_nil_of_length_eq_zero x.2
            simp [h1, h2])
        right_inv := fun () => rfl }
  simpa using heq

theorem bdc_fixedLength_card_one {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    [Fintype (FixedLengthChannelGroup (α := Bool) d 1)] :
    Fintype.card (FixedLengthChannelGroup (α := Bool) d 1) = 2 := by
  have heq : Fintype.card (FixedLengthChannelGroup (α := Bool) d 1) = Fintype.card Bool := by
    refine Fintype.card_congr
      { toFun := fun g => ((g.1 ⟨[false], rfl⟩).1 == [true])
        invFun := fun f => ⟨bdcCanonicalRestrict 1 f false,
          bdcCanonicalRestrict_mem_fixedLengthChannelGroup d 1 f false⟩
        left_inv := fun ⟨g, hg⟩ => by
          apply Subtype.ext
          rcases (bdc_fixedLengthChannelGroup_eq_V4 hd0 hd1 1 g).mp hg with ⟨f, r, rfl⟩
          exact Equiv.ext fun ⟨l, hl⟩ => Subtype.ext (by
            cases l with
            | nil => simp at hl
            | cons b lr =>
              cases lr with
              | cons _ _ => simp at hl
              | nil => cases f <;> cases r <;> cases b <;> rfl)
        right_inv := fun f => by cases f <;> rfl }
  simpa using heq

theorem bdc_fixedLength_card_ge_two {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) {n : ℕ} (hn : 2 ≤ n)
    [Fintype (FixedLengthChannelGroup (α := Bool) d n)] :
    Fintype.card (FixedLengthChannelGroup (α := Bool) d n) = 4 := by
  have heq : Fintype.card (FixedLengthChannelGroup (α := Bool) d n) = Fintype.card (Bool × Bool) := by
    refine Fintype.card_congr (Equiv.ofBijective
      (fun p : Bool × Bool => ⟨bdcCanonicalRestrict n p.1 p.2,
        bdcCanonicalRestrict_mem_fixedLengthChannelGroup d n p.1 p.2⟩)
      ⟨fun _ _ h => bdcCanonicalRestrict_injective hn (congrArg Subtype.val h),
       fun ⟨g, hg⟩ => by
         rcases (bdc_fixedLengthChannelGroup_eq_V4 hd0 hd1 n g).mp hg with ⟨f, r, rfl⟩
         exact ⟨(f, r), rfl⟩⟩).symm
  simpa using heq

/-! ### Part 3b: Orbits, Conjecture IV.3, Sharpness, and Exact Burnside Count -/

/-- The `V_4`-orbit of `x ∈ {0, 1}^n` as an explicit `Finset (Word Bool n)`. -/
def v4OrbitFinset (n : ℕ) (x : Word Bool n) : Finset (Word Bool n) :=
  Finset.univ.image (fun p : Bool × Bool => bdcCanonicalRestrict n p.1 p.2 x)

/-- The orbit of `x ∈ {0, 1}^n` under Pernice's all-length channel group `ChannelGroup d`. -/
def bdcOrbit (d : ℝ) (n : ℕ) (x : Word Bool n) : Set (Word Bool n) :=
  {y | ∃ g ∈ ChannelGroup d, g x.1 = y.1}

/-- The orbit of `x ∈ {0, 1}^n` under the fixed-blocklength channel group
`FixedLengthChannelGroup d n`. -/
def bdcFixedOrbit (d : ℝ) (n : ℕ) (x : Word Bool n) : Set (Word Bool n) :=
  {y | ∃ g ∈ FixedLengthChannelGroup d n, g x = y}

theorem bdcOrbit_eq_v4Orbit {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (n : ℕ) (x : Word Bool n) :
    bdcOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) := by
  ext y
  simp only [bdcOrbit, Set.mem_ofPred_eq, Finset.mem_coe, v4OrbitFinset, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨g, hg, hgx⟩
    rcases (bdc_channelGroup_eq_V4 hd0 hd1 g).mp hg with ⟨f, r, rfl⟩
    exact ⟨f, r, Subtype.ext hgx⟩
  · rintro ⟨f, r, hxy⟩
    exact ⟨bdcCanonical f r, bdcCanonical_mem_channelGroup d f r, congrArg Subtype.val hxy⟩

theorem bdcFixedOrbit_eq_v4Orbit {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (n : ℕ) (x : Word Bool n) :
    bdcFixedOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) := by
  ext y
  simp only [bdcFixedOrbit, Set.mem_ofPred_eq, Finset.mem_coe, v4OrbitFinset, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨g, hg, hgx⟩
    rcases (bdc_fixedLengthChannelGroup_eq_V4 hd0 hd1 n g).mp hg with ⟨f, r, rfl⟩
    exact ⟨f, r, hgx⟩
  · rintro ⟨f, r, hxy⟩
    exact ⟨bdcCanonicalRestrict n f r, bdcCanonicalRestrict_mem_fixedLengthChannelGroup d n f r, hxy⟩

lemma v4OrbitFinset_card_le_four (n : ℕ) (x : Word Bool n) :
    (v4OrbitFinset n x).card ≤ 4 := by
  calc (v4OrbitFinset n x).card
      ≤ (Finset.univ : Finset (Bool × Bool)).card := Finset.card_image_le
    _ = 4 := by decide

/-- **Resolution of Pernice (2022) Conjecture IV.3:** For EVERY deletion probability `d ∈ (0, 1)`,
EVERY blocklength `n : ℕ`, and EVERY binary string `x ∈ {0, 1}^n`:
1. The orbit of `x` under Pernice's all-length channel group `ChannelGroup d` equals the
   `V_4`-orbit `v4OrbitFinset n x` and has cardinality at most `4`;
2. The orbit of `x` under the stronger fixed-blocklength channel group `FixedLengthChannelGroup d n`
   also equals `v4OrbitFinset n x` and has cardinality at most `4`. -/
theorem pernice_conjecture_IV_3 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (n : ℕ) (x : Word Bool n) :
    bdcOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    bdcFixedOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    (v4OrbitFinset n x).card ≤ 4 :=
  ⟨bdcOrbit_eq_v4Orbit hd0 hd1 n x,
   bdcFixedOrbit_eq_v4Orbit hd0 hd1 n x,
   v4OrbitFinset_card_le_four n x⟩

/-- **Sharpness of Conjecture IV.3:** For every `n ≥ 3`, the word `0^{n-1} 1` has a `V_4`-orbit
(hence `ChannelGroup d` and `FixedLengthChannelGroup d n` orbit) of exact cardinality `4`. -/
theorem pernice_orbit_card_four_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : Word Bool n, (v4OrbitFinset n x).card = 4 := by
  let x : Word Bool n := ⟨List.replicate (n - 1) false ++ [true], by simp; omega⟩
  refine ⟨x, ?_⟩
  unfold v4OrbitFinset
  rw [Finset.card_image_of_injective _ ?_]
  · decide
  · intro p₁ p₂ heq
    have hval := congrArg Subtype.val heq
    have hcount : ∀ f r : Bool,
        ((bdcCanonicalRestrict n f r x).1).count true = if f then n - 1 else 1 := by
      intro f r
      have hx : x.1 = List.replicate (n - 1) false ++ [true] := rfl
      cases f <;> cases r <;>
        simp [bdcCanonicalRestrict, restrictPerm, bdcCanonical, qaryCanonical_apply,
          boolFlip, hx, List.count_replicate]
    have hc1 := hcount p₁.1 p₁.2
    have hc2 := hcount p₂.1 p₂.2
    rw [hval] at hc1
    have hce : (if p₁.1 = true then n - 1 else 1) = (if p₂.1 = true then n - 1 else 1) :=
      hc1.symm.trans hc2
    have hf : p₁.1 = p₂.1 := by
      cases hp1 : p₁.1 <;> cases hp2 : p₂.1
      · rfl
      · rw [hp1, hp2] at hce; simp at hce; omega
      · rw [hp1, hp2] at hce; simp at hce; omega
      · rfl
    rcases p₁ with ⟨f₁, r₁⟩
    rcases p₂ with ⟨f₂, r₂⟩
    dsimp only at hf
    subst hf
    have hr : r₁ = r₂ := by
      cases r₁ <;> cases r₂
      · rfl
      · exfalso
        have hhead : (bdcCanonicalRestrict n f₁ false x).1.head? =
            (bdcCanonicalRestrict n f₁ true x).1.head? := congrArg List.head? hval
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
        cases f₁ <;>
          simp [bdcCanonicalRestrict, restrictPerm, bdcCanonical, qaryCanonical_apply,
            boolFlip, x, hm, List.replicate_succ] at hhead
      · exfalso
        have hhead : (bdcCanonicalRestrict n f₁ true x).1.head? =
            (bdcCanonicalRestrict n f₁ false x).1.head? := congrArg List.head? hval
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
        cases f₁ <;>
          simp [bdcCanonicalRestrict, restrictPerm, bdcCanonical, qaryCanonical_apply,
            boolFlip, x, hm, List.replicate_succ] at hhead
      · rfl
    simp [hr]

/-- For `n = 1` and `n = 2`, every `V_4`-orbit has exact cardinality `2`. -/
theorem pernice_orbit_card_small :
    (∀ x : Word Bool 0, (v4OrbitFinset 0 x).card = 1) ∧
    (∀ x : Word Bool 1, (v4OrbitFinset 1 x).card = 2) ∧
    (∀ x : Word Bool 2, (v4OrbitFinset 2 x).card = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, hl⟩
    cases l with
    | nil => exact (by decide : (v4OrbitFinset 0 ⟨[], rfl⟩).card = 1)
    | cons _ _ => simp at hl
  · rintro ⟨l, hl⟩
    cases l with
    | nil => simp at hl
    | cons a lr =>
      cases lr with
      | cons _ _ => simp at hl
      | nil =>
        cases a
        · exact (by decide : (v4OrbitFinset 1 ⟨[false], rfl⟩).card = 2)
        · exact (by decide : (v4OrbitFinset 1 ⟨[true], rfl⟩).card = 2)
  · rintro ⟨l, hl⟩
    cases l with
    | nil => simp at hl
    | cons a lr =>
      cases lr with
      | nil => simp at hl
      | cons b lr2 =>
        cases lr2 with
        | cons _ _ => simp at hl
        | nil =>
          cases a <;> cases b
          · exact (by decide : (v4OrbitFinset 2 ⟨[false, false], rfl⟩).card = 2)
          · exact (by decide : (v4OrbitFinset 2 ⟨[false, true], rfl⟩).card = 2)
          · exact (by decide : (v4OrbitFinset 2 ⟨[true, false], rfl⟩).card = 2)
          · exact (by decide : (v4OrbitFinset 2 ⟨[true, true], rfl⟩).card = 2)

/-! ### Part 3c: Exact Burnside Orbit Count on `{0, 1}^n` -/

lemma bdcCanonicalRestrict_ff (n : ℕ) (x : Word Bool n) :
    (bdcCanonicalRestrict n false false x).1 = x.1 := by
  simp [bdcCanonicalRestrict, restrictPerm, bdcCanonical, qaryCanonical_apply]

lemma bdcCanonicalRestrict_tf (n : ℕ) (x : Word Bool n) :
    (bdcCanonicalRestrict n true false x).1 = x.1.map (!·) := by
  simp [bdcCanonicalRestrict, restrictPerm, bdcCanonical, qaryCanonical_apply, boolFlip]

lemma bdcCanonicalRestrict_ft (n : ℕ) (x : Word Bool n) :
    (bdcCanonicalRestrict n false true x).1 = x.1.reverse := by
  simp [bdcCanonicalRestrict, restrictPerm, bdcCanonical, qaryCanonical_apply]

lemma bdcCanonicalRestrict_tt (n : ℕ) (x : Word Bool n) :
    (bdcCanonicalRestrict n true true x).1 = (x.1.map (!·)).reverse := by
  simp [bdcCanonicalRestrict, restrictPerm, bdcCanonical, qaryCanonical_apply, boolFlip]

lemma bdcCanonical_comp (f₁ r₁ f₂ r₂ : Bool) (l : List Bool) :
    bdcCanonical f₂ r₂ (bdcCanonical f₁ r₁ l) = bdcCanonical (xor f₁ f₂) (xor r₁ r₂) l :=
  Bool.casesOn (motive := fun f₁ => bdcCanonical f₂ r₂ (bdcCanonical f₁ r₁ l) = bdcCanonical (xor f₁ f₂) (xor r₁ r₂) l) f₁
    (Bool.casesOn (motive := fun r₁ => bdcCanonical f₂ r₂ (bdcCanonical false r₁ l) = bdcCanonical (xor false f₂) (xor r₁ r₂) l) r₁
      (Bool.casesOn (motive := fun f₂ => bdcCanonical f₂ r₂ (bdcCanonical false false l) = bdcCanonical (xor false f₂) (xor false r₂) l) f₂
        (Bool.casesOn (motive := fun r₂ => bdcCanonical false r₂ (bdcCanonical false false l) = bdcCanonical (xor false false) (xor false r₂) l) r₂
          ((List.map_id _).trans (List.map_id l) |>.trans (List.map_id l).symm)
          (congrArg List.reverse ((List.map_id _).trans (List.map_id l)) |>.trans (congrArg List.reverse (List.map_id l).symm)))
        (Bool.casesOn (motive := fun r₂ => bdcCanonical true r₂ (bdcCanonical false false l) = bdcCanonical (xor false true) (xor false r₂) l) r₂
          (congrArg (List.map (!·)) (List.map_id l))
          (congrArg List.reverse (congrArg (List.map (!·)) (List.map_id l)))))
      (Bool.casesOn (motive := fun f₂ => bdcCanonical f₂ r₂ (bdcCanonical false true l) = bdcCanonical (xor false f₂) (xor true r₂) l) f₂
        (Bool.casesOn (motive := fun r₂ => bdcCanonical false r₂ (bdcCanonical false true l) = bdcCanonical (xor false false) (xor true r₂) l) r₂
          (List.map_id _)
          ((congrArg List.reverse (List.map_id _)).trans (List.reverse_reverse _)))
        (Bool.casesOn (motive := fun r₂ => bdcCanonical true r₂ (bdcCanonical false true l) = bdcCanonical (xor false true) (xor true r₂) l) r₂
          (List.map_reverse.trans (congrArg List.reverse (congrArg (List.map (!·)) (List.map_id l))))
          ((congrArg List.reverse (List.map_reverse.trans (congrArg List.reverse (congrArg (List.map (!·)) (List.map_id l))))).trans (List.reverse_reverse _)))))
    (Bool.casesOn (motive := fun r₁ => bdcCanonical f₂ r₂ (bdcCanonical true r₁ l) = bdcCanonical (xor true f₂) (xor r₁ r₂) l) r₁
      (Bool.casesOn (motive := fun f₂ => bdcCanonical f₂ r₂ (bdcCanonical true false l) = bdcCanonical (xor true f₂) (xor false r₂) l) f₂
        (Bool.casesOn (motive := fun r₂ => bdcCanonical false r₂ (bdcCanonical true false l) = bdcCanonical (xor true false) (xor false r₂) l) r₂
          (List.map_id _)
          (congrArg List.reverse (List.map_id _)))
        (Bool.casesOn (motive := fun r₂ => bdcCanonical true r₂ (bdcCanonical true false l) = bdcCanonical (xor true true) (xor false r₂) l) r₂
          (List.map_map.trans ((List.map_congr_left fun b _ => Bool.not_not b).trans ((List.map_id l).trans (List.map_id l).symm)))
          (congrArg List.reverse (List.map_map.trans ((List.map_congr_left fun b _ => Bool.not_not b).trans ((List.map_id l).trans (List.map_id l).symm))))))
      (Bool.casesOn (motive := fun f₂ => bdcCanonical f₂ r₂ (bdcCanonical true true l) = bdcCanonical (xor true f₂) (xor true r₂) l) f₂
        (Bool.casesOn (motive := fun r₂ => bdcCanonical false r₂ (bdcCanonical true true l) = bdcCanonical (xor true false) (xor true r₂) l) r₂
          (List.map_id _)
          ((congrArg List.reverse (List.map_id _)).trans (List.reverse_reverse _)))
        (Bool.casesOn (motive := fun r₂ => bdcCanonical true r₂ (bdcCanonical true true l) = bdcCanonical (xor true true) (xor true r₂) l) r₂
          (List.map_reverse.trans (congrArg List.reverse (List.map_map.trans ((List.map_congr_left fun b _ => Bool.not_not b).trans ((List.map_id l).trans (List.map_id l).symm)))))
          ((congrArg List.reverse (List.map_reverse.trans (congrArg List.reverse (List.map_map.trans ((List.map_congr_left fun b _ => Bool.not_not b).trans ((List.map_id l).trans (List.map_id l).symm)))))).trans (List.reverse_reverse _)))))

lemma bdcCanonical_invol (f r : Bool) (l : List Bool) :
    bdcCanonical f r (bdcCanonical f r l) = l :=
  (bdcCanonical_comp f r f r l).trans
    (Bool.casesOn (motive := fun f => bdcCanonical (xor f f) (xor r r) l = l) f
      (Bool.casesOn (motive := fun r => bdcCanonical (xor false false) (xor r r) l = l) r
        (List.map_id l) (List.map_id l))
      (Bool.casesOn (motive := fun r => bdcCanonical (xor true true) (xor r r) l = l) r
        (List.map_id l) (List.map_id l)))

/-- The `V_4`-equivalence relation on `Word Bool n` (which equals `ChannelGroup d`-equivalence
and `FixedLengthChannelGroup d n`-equivalence for every `d ∈ (0, 1)`). -/
def v4Setoid (n : ℕ) : Setoid (Word Bool n) where
  r x y := y ∈ v4OrbitFinset n x
  iseqv :=
    { refl := fun x =>
        Finset.mem_image.mpr ⟨(false, false), Finset.mem_univ _, Subtype.ext (List.map_id x.1)⟩
      symm := fun {x _} hxy =>
        Exists.elim (Finset.mem_image.mp hxy) fun p hp =>
          Finset.mem_image.mpr ⟨p, Finset.mem_univ _,
            hp.2 ▸ Subtype.ext (bdcCanonical_invol p.1 p.2 x.1)⟩
      trans := fun {x _ _} hxy hyz =>
        Exists.elim (Finset.mem_image.mp hxy) fun p₁ hp₁ =>
          Exists.elim (Finset.mem_image.mp hyz) fun p₂ hp₂ =>
            Finset.mem_image.mpr ⟨(xor p₁.1 p₂.1, xor p₁.2 p₂.2), Finset.mem_univ _,
              hp₂.2 ▸ hp₁.2 ▸ Subtype.ext (bdcCanonical_comp p₁.1 p₁.2 p₂.1 p₂.2 x.1).symm⟩ }

private lemma bdc_flip_ne_self {n : ℕ} (hn : 1 ≤ n) (x : Word Bool n) :
    bdcCanonicalRestrict n true false x ≠ x := by
  intro h
  have hval := congrArg Subtype.val h
  rw [bdcCanonicalRestrict_tf] at hval
  rcases x with ⟨l, hl⟩
  cases l with
  | nil => simp at hl; omega
  | cons a lr =>
    simp at hval

private lemma card_palindromes (n : ℕ) :
    (Finset.univ.filter (fun x : Word Bool n => bdcCanonicalRestrict n false true x = x)).card =
      2 ^ ((n + 1) / 2) := by
  have hiff : ∀ x : Word Bool n, bdcCanonicalRestrict n false true x = x ↔
      ∀ i : Fin n, x.1.get (i.cast x.2.symm) = x.1.get (i.rev.cast x.2.symm) := by
    intro x
    constructor
    · intro h i
      have hval : x.1.reverse = x.1 := by
        simpa [bdcCanonicalRestrict_ft] using congrArg Subtype.val h
      have hget := congrArg (fun l : List Bool => l[i.1]?) hval
      have hi : i.1 < x.1.length := by rw [x.2]; exact i.2
      have hrev_i : x.1.length - 1 - i.1 < x.1.length := by omega
      rw [List.getElem?_reverse hi, List.getElem?_eq_getElem hrev_i, List.getElem?_eq_getElem hi] at hget
      simp only [Option.some.injEq] at hget
      have hidx : x.1.length - 1 - i.1 = n - (i.1 + 1) := by rw [x.2]; omega
      simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_rev]
      have heq_idx : x.1[x.1.length - 1 - i.1]'hrev_i = x.1[n - (i.1 + 1)]'(by rw [x.2]; omega) := by
        congr 1
      rw [← heq_idx]
      exact hget.symm
    · intro h
      apply Subtype.ext
      rw [bdcCanonicalRestrict_ft]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        rw [List.getElem_reverse]
        have hi : i < n := by rw [← x.2]; exact h2
        have hpi := h ⟨i, hi⟩
        simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_rev] at hpi
        have hidx : x.1.length - 1 - i = n - (i + 1) := by rw [x.2]; omega
        have heq_idx : x.1[x.1.length - 1 - i]'(by omega) = x.1[n - (i + 1)]'(by rw [x.2]; omega) := by
          congr 1
        rw [heq_idx, ← hpi]
  let e : {x : Word Bool n // bdcCanonicalRestrict n false true x = x} ≃
      (Fin ((n + 1) / 2) → Bool) :=
    { toFun := fun x i => x.1.1.get ⟨i.1, by have := x.1.2; omega⟩
      invFun := fun f =>
        ⟨⟨List.ofFn (fun i : Fin n =>
            if h : i.1 < (n + 1) / 2 then f ⟨i.1, h⟩
            else f ⟨n - (i.1 + 1), by omega⟩), List.length_ofFn⟩,
         (hiff _).mpr fun i => by
           simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast, Fin.val_rev]
           by_cases h1 : i.1 < (n + 1) / 2
           · rw [dite_eq_left h1]
             by_cases h2 : n - (i.1 + 1) < (n + 1) / 2
             · rw [dite_eq_left h2]
               congr 1; ext; dsimp only; omega
             · rw [dite_eq_right h2]
               congr 1; ext; dsimp only; omega
           · rw [dite_eq_right h1]
             have h2 : n - (i.1 + 1) < (n + 1) / 2 := by omega
             rw [dite_eq_left h2]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; apply Subtype.ext
        apply List.ext_getElem
        · simp [x.2]
        · intro i h1 h2
          simp only [List.getElem_ofFn]
          split_ifs with hlt
          · simp
          · have hi : i < n := by rw [← x.2]; exact h2
            have hpal := (hiff x).mp hx ⟨i, hi⟩
            simpa [Fin.rev, x.2] using hpal.symm
      right_inv := fun f => by
        ext i
        simp [i.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private lemma card_antipalindromes (n : ℕ) :
    (Finset.univ.filter (fun x : Word Bool n => bdcCanonicalRestrict n true true x = x)).card =
      if Even n then 2 ^ (n / 2) else 0 := by
  have hiff : ∀ x : Word Bool n, bdcCanonicalRestrict n true true x = x ↔
      ∀ i : Fin n, x.1.get (i.cast x.2.symm) = !(x.1.get (i.rev.cast x.2.symm)) := by
    intro x
    constructor
    · intro h i
      have hval : (x.1.map (!·)).reverse = x.1 := by
        simpa [bdcCanonicalRestrict_tt] using congrArg Subtype.val h
      have hget := congrArg (fun l : List Bool => l[i.1]?) hval
      have hi : i.1 < x.1.length := by rw [x.2]; exact i.2
      have hrev_i : x.1.length - 1 - i.1 < x.1.length := by omega
      rw [List.getElem?_reverse (by simpa using hi), List.getElem?_map,
        List.getElem?_eq_getElem (by simpa using hrev_i), List.getElem?_eq_getElem hi] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      have hidx : (x.1.map (!·)).length - 1 - i.1 = n - (i.1 + 1) := by simp [x.2]; omega
      simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_rev]
      have heq_idx : x.1[(x.1.map (!·)).length - 1 - i.1]'(by simp; omega) =
          x.1[n - (i.1 + 1)]'(by rw [x.2]; omega) := by
        congr 1
      rw [← heq_idx]
      exact hget.symm
    · intro h
      apply Subtype.ext
      rw [bdcCanonicalRestrict_tt]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        rw [List.getElem_reverse, List.getElem_map]
        have hi : i < n := by rw [← x.2]; exact h2
        have hpi := h ⟨i, hi⟩
        simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_rev] at hpi
        have hidx : (x.1.map (!·)).length - 1 - i = n - (i + 1) := by simp [x.2]; omega
        rw [hpi]
        congr 2
  by_cases heven : Even n
  · rw [ite_eq_left heven]
    rcases heven with ⟨k, rfl⟩
    have hk : (k + k) / 2 = k := by omega
    rw [hk]
    let e : {x : Word Bool (k + k) // bdcCanonicalRestrict (k + k) true true x = x} ≃
        (Fin k → Bool) :=
      { toFun := fun x i => x.1.1.get ⟨i.1, by have := x.1.2; omega⟩
        invFun := fun f =>
          ⟨⟨List.ofFn (fun i : Fin (k + k) =>
              if h : i.1 < k then f ⟨i.1, h⟩ else !(f ⟨k + k - (i.1 + 1), by omega⟩)),
            List.length_ofFn⟩,
           (hiff _).mpr fun i => by
             simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast, Fin.val_rev]
             by_cases h1 : i.1 < k
             · have h2 : ¬ (k + k - (i.1 + 1) < k) := by omega
               rw [dite_eq_left h1, dite_eq_right h2, Bool.not_not]
               congr 1; ext; dsimp only; omega
             · have h2 : k + k - (i.1 + 1) < k := by omega
               rw [dite_eq_right h1, dite_eq_left h2]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; apply Subtype.ext
          apply List.ext_getElem
          · simp [x.2]
          · intro i h1 h2
            simp only [List.getElem_ofFn]
            split_ifs with hlt
            · simp
            · have hi : i < k + k := by rw [← x.2]; exact h2
              have hanti := (hiff x).mp hx ⟨i, hi⟩
              simpa [Fin.rev, x.2] using hanti.symm
        right_inv := fun f => by
          ext i
          simp [i.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  · rw [ite_eq_right heven]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hodd : n % 2 = 1 := by
      rw [Nat.even_iff] at heven
      omega
    let mid : Fin n := ⟨n / 2, by omega⟩
    have hmid := (hiff x).mp hx mid
    have hrev_mid : mid.rev = mid := by
      ext; simp [mid, Fin.rev]; omega
    rw [hrev_mid] at hmid
    cases h : x.1.get (mid.cast x.2.symm) <;> rw [h] at hmid <;> cases hmid

/-- **Exact Burnside Orbit Count:** For every blocklength `n ≥ 1`, the number of equivalence
classes (orbits) of `{0, 1}^n` under `V_4` (equivalently under `ChannelGroup d` or
`FixedLengthChannelGroup d n` for every `d ∈ (0, 1)`) satisfies
`4 * |{0, 1}^n / G_{BDC_d}| = 2^n + 2^((n + 1)/2) + (if Even n then 2^(n/2) else 0)`. -/
theorem bdc_orbit_count_burnside {n : ℕ} (hn : 1 ≤ n)
    [DecidableRel (v4Setoid n).r] :
    4 * Fintype.card (Quotient (v4Setoid n)) =
      2 ^ n + 2 ^ ((n + 1) / 2) + if Even n then 2 ^ (n / 2) else 0 := by
  let stab (x : Word Bool n) : Finset (Bool × Bool) :=
    Finset.univ.filter (fun p : Bool × Bool => bdcCanonicalRestrict n p.1 p.2 x = x)
  have horbit_stab : ∀ x : Word Bool n, (v4OrbitFinset n x).card * (stab x).card = 4 := by
    intro x
    let a := bdcCanonicalRestrict n false false x
    let b := bdcCanonicalRestrict n true false x
    let c := bdcCanonicalRestrict n false true x
    let d := bdcCanonicalRestrict n true true x
    have ha_eq : a = x := Subtype.ext (bdcCanonicalRestrict_ff n x)
    have hb_ne_x : b ≠ x := bdc_flip_ne_self hn x
    have hb_ne_a : b ≠ a := by rw [ha_eq]; exact hb_ne_x
    have hd_ne_c : d ≠ c := by
      have hc_flip : bdcCanonicalRestrict n true false c = d := Subtype.ext (by
        rw [bdcCanonicalRestrict_tf, bdcCanonicalRestrict_ft, bdcCanonicalRestrict_tt, List.map_reverse])
      rw [← hc_flip]
      exact bdc_flip_ne_self hn c
    have hnotnot : ((fun u : Bool => !u) ∘ (fun u : Bool => !u)) = id := by
      funext u; cases u <;> rfl
    have hca_iff_db : c = a ↔ d = b := by
      constructor <;> intro h
      · apply Subtype.ext
        have hv : x.1.reverse = x.1 := by
          simpa [c, a, bdcCanonicalRestrict_ft, bdcCanonicalRestrict_ff] using congrArg Subtype.val h
        rw [bdcCanonicalRestrict_tt, bdcCanonicalRestrict_tf, ← List.map_reverse, hv]
      · apply Subtype.ext
        have hv : (x.1.map (!·)).reverse = x.1.map (!·) := by
          simpa [d, b, bdcCanonicalRestrict_tt, bdcCanonicalRestrict_tf] using congrArg Subtype.val h
        rw [bdcCanonicalRestrict_ft, bdcCanonicalRestrict_ff]
        have hv2 := congrArg (List.map (!·)) hv
        simpa [List.map_reverse, List.map_map, hnotnot] using hv2
    have hda_iff_cb : d = a ↔ c = b := by
      constructor <;> intro h
      · apply Subtype.ext
        have hv : (x.1.map (!·)).reverse = x.1 := by
          simpa [d, a, bdcCanonicalRestrict_tt, bdcCanonicalRestrict_ff] using congrArg Subtype.val h
        rw [bdcCanonicalRestrict_ft, bdcCanonicalRestrict_tf]
        have hv2 := congrArg (List.map (!·)) hv
        simpa [List.map_reverse, List.map_map, hnotnot] using hv2
      · apply Subtype.ext
        have hv : x.1.reverse = x.1.map (!·) := by
          simpa [c, b, bdcCanonicalRestrict_ft, bdcCanonicalRestrict_tf] using congrArg Subtype.val h
        rw [bdcCanonicalRestrict_tt, bdcCanonicalRestrict_ff]
        have hv2 := congrArg List.reverse hv
        simpa using hv2.symm
    have horb_eq : v4OrbitFinset n x = {a, b, c, d} := by
      ext y
      simp only [v4OrbitFinset, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨f, r, rfl⟩
        cases f <;> cases r
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨false, false, rfl⟩
        · exact ⟨true, false, rfl⟩
        · exact ⟨false, true, rfl⟩
        · exact ⟨true, true, rfl⟩
    rw [horb_eq]
    by_cases hca : c = a
    · have hdb : d = b := hca_iff_db.mp hca
      have hda : d ≠ a := by rw [hdb]; exact hb_ne_a
      have horb2 : ({a, b, c, d} : Finset (Word Bool n)) = {a, b} := by
        rw [hca, hdb]; ext y; simp [or_comm]
      have hstab2 : stab x = {(false, false), (false, true)} := by
        ext ⟨f, r⟩
        simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        cases f <;> cases r
        · simp; exact ha_eq
        · simp; exact hca.trans ha_eq
        · simp; exact hb_ne_x
        · simp; exact fun h => hda (h.trans ha_eq.symm)
      rw [horb2, hstab2, Finset.card_pair hb_ne_a.symm, Finset.card_pair (by decide)]
    · by_cases hda : d = a
      · have hcb : c = b := hda_iff_cb.mp hda
        have horb2 : ({a, b, c, d} : Finset (Word Bool n)) = {a, b} := by
          rw [hcb, hda]; ext y; simp [or_comm]
        have hstab2 : stab x = {(false, false), (true, true)} := by
          ext ⟨f, r⟩
          simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          cases f <;> cases r
          · simp; exact ha_eq
          · simp; exact fun h => hca (h.trans ha_eq.symm)
          · simp; exact hb_ne_x
          · simp; exact hda.trans ha_eq
        rw [horb2, hstab2, Finset.card_pair hb_ne_a.symm, Finset.card_pair (by decide)]
      · have hcb : c ≠ b := fun h => hda (hda_iff_cb.mpr h)
        have hdb : d ≠ b := fun h => hca (hca_iff_db.mpr h)
        have horb4 : ({a, b, c, d} : Finset (Word Bool n)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hd_ne_c.symm]
          · simp [hcb.symm, hdb.symm]
          · simp [hb_ne_a.symm, Ne.symm hca, Ne.symm hda]
        have hstab1 : stab x = {(false, false)} := by
          ext ⟨f, r⟩
          simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq]
          cases f <;> cases r
          · simp; exact ha_eq
          · simp; exact fun h => hca (h.trans ha_eq.symm)
          · simp; exact hb_ne_x
          · simp; exact fun h => hda (h.trans ha_eq.symm)
        rw [horb4, hstab1, Finset.card_singleton]
  have hfiber_sum : ∀ q : Quotient (v4Setoid n),
      (∑ x ∈ Finset.univ.filter (fun x : Word Bool n => Quotient.mk (v4Setoid n) x = q),
        (stab x).card) = 4 := by
    intro q
    refine Quotient.inductionOn q fun x₀ => ?_
    have hfiber_eq :
        Finset.univ.filter (fun x : Word Bool n => Quotient.mk (v4Setoid n) x = Quotient.mk (v4Setoid n) x₀) =
        v4OrbitFinset n x₀ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
      exact ⟨fun h => (v4Setoid n).symm h, fun h => (v4Setoid n).symm h⟩
    rw [hfiber_eq]
    have hconst : ∀ x ∈ v4OrbitFinset n x₀, (stab x).card = (stab x₀).card := by
      intro x hx
      have hsame_orb : v4OrbitFinset n x = v4OrbitFinset n x₀ := by
        ext y
        exact ⟨fun hy => (v4Setoid n).trans hx hy,
               fun hy => (v4Setoid n).trans ((v4Setoid n).symm hx) hy⟩
      have h1 := horbit_stab x
      have h2 := horbit_stab x₀
      rw [hsame_orb] at h1
      have hpos : 0 < (v4OrbitFinset n x₀).card := Finset.card_pos.mpr ⟨x, hx⟩
      exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    exact horbit_stab x₀
  have hburnside : 4 * Fintype.card (Quotient (v4Setoid n)) =
      ∑ x : Word Bool n, (stab x).card := by
    have h1 : 4 * Fintype.card (Quotient (v4Setoid n)) =
        ∑ _q : Quotient (v4Setoid n), (4 : ℕ) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [h1]
    have h2 : (∑ _q : Quotient (v4Setoid n), (4 : ℕ)) =
        ∑ q : Quotient (v4Setoid n),
          ∑ x ∈ Finset.univ.filter (fun x : Word Bool n => Quotient.mk (v4Setoid n) x = q),
            (stab x).card :=
      Finset.sum_congr rfl (fun q _ => (hfiber_sum q).symm)
    rw [h2]
    exact Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (v4Setoid n))
      (fun _ _ => Finset.mem_univ _) (fun x => (stab x).card)
  rw [hburnside]
  have hswap : (∑ x : Word Bool n, (stab x).card) =
      ∑ p : Bool × Bool,
        (Finset.univ.filter (fun x : Word Bool n => bdcCanonicalRestrict n p.1 p.2 x = x)).card := by
    simp only [stab, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hid : (Finset.univ.filter (fun x : Word Bool n =>
      bdcCanonicalRestrict n false false x = x)).card = 2 ^ n := by
    have huniv : Finset.univ.filter (fun x : Word Bool n =>
        bdcCanonicalRestrict n false false x = x) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Subtype.ext (bdcCanonicalRestrict_ff n x)
    rw [huniv, Finset.card_univ, Fintype.card_congr (wordEquivFinFun Bool n),
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hflip : (Finset.univ.filter (fun x : Word Bool n =>
      bdcCanonicalRestrict n true false x = x)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    exact bdc_flip_ne_self hn x
  rw [hid, hflip, card_palindromes n, card_antipalindromes n]
  omega

end PerniceBDC
