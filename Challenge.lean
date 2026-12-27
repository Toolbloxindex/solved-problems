module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Exact Symmetry Groups of the Binary and q-ary Deletion Channels

This module states Theorems 4 and 5 (including Pernice 2022 Conjecture IV.3, the all-length
and fixed-blocklength Klein four-group classifications, exact Burnside orbit count, and the
q-ary n = 2 vs n >= 3 phase transition) of
[the manuscript](https://doi.org/10.5281/zenodo.25074934).
-/

@[expose] public section

namespace PerniceBDC

open scoped BigOperators

/-- Fixed-length words of length `n` over an alphabet `α`. -/
abbrev Word (α : Type*) (n : ℕ) := {x : List α // x.length = n}

/-- Apply a deletion mask `ω` to `x`: coordinate `i` is deleted when `ω i = true` and
retained when `ω i = false` (matching Pernice 2022, Definition II.3). -/
def deleteBy {α : Type*} (x : List α) (ω : Fin x.length → Bool) : List α :=
  ((List.finRange x.length).filter (fun i => !ω i)).map (fun i => x.get i)

/-- Hamming weight of a deletion mask (number of deleted positions). -/
def maskWeight {n : ℕ} (ω : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ω i = true)).card

/-- Number of retained positions of a deletion mask. -/
def maskRetained {n : ℕ} (ω : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ω i = false)).card

/-- Bernoulli(`d`) probability of a deletion mask `ω : Fin n → Bool`. -/
def maskProb (d : ℝ) {n : ℕ} (ω : Fin n → Bool) : ℝ :=
  d ^ maskWeight ω * (1 - d) ^ maskRetained ω

/-- Exact output transition probability `Pr(DC_d(x) = y)` of the i.i.d. deletion channel
with deletion probability `d` on input `x` and output `y`. -/
noncomputable def dcProb {α : Type*} [DecidableEq α] (d : ℝ) (x y : List α) : ℝ :=
  ∑ ω : Fin x.length → Bool, if deleteBy x ω = y then maskProb d ω else 0

/-- Pernice (2022) Definition II.6: the all-length channel group predicate for `DC_d`,
requiring `g ∈ Aut(α*)` to preserve string lengths and possess `h ∈ Aut(α*)` with
`(h ∘ DC_d ∘ g)(x) =^d DC_d(x)` for all `x ∈ α*`. -/
def IsChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ)
    (g : Equiv.Perm (List α)) : Prop :=
  (∀ x : List α, (g x).length = x.length) ∧
  ∃ h : Equiv.Perm (List α), ∀ x y : List α, dcProb d (g x) (h.symm y) = dcProb d x y

/-- Polyanskiy's unrestricted all-length channel symmetry predicate for `DC_d`:
same as `IsChannelSymmetry`, without assuming length preservation on `g`. -/
def IsUnrestrictedChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ)
    (g : Equiv.Perm (List α)) : Prop :=
  ∃ h : Equiv.Perm (List α), ∀ x y : List α, dcProb d (g x) (h.symm y) = dcProb d x y

/-- Fixed-blocklength channel symmetry predicate at blocklength `n` with output automorphism
`h ∈ Aut(α*)` (not assumed to preserve output lengths). -/
def IsFixedLengthChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ) (n : ℕ)
    (g : Equiv.Perm (Word α n)) : Prop :=
  ∃ h : Equiv.Perm (List α), ∀ (x : Word α n) (y : List α),
    dcProb d (g x).1 (h.symm y) = dcProb d x.1 y

/-- Pernice (2022) Lemma II.9: the all-length channel group `G_{DC_d}` as a subgroup of
`Equiv.Perm (List α)`. -/
def ChannelGroup {α : Type*} [DecidableEq α] (d : ℝ) :
    Subgroup (Equiv.Perm (List α)) where
  carrier := {g | IsChannelSymmetry d g}
  one_mem' := ⟨fun _ => rfl, ⟨1, fun _ _ => rfl⟩⟩
  mul_mem' {_g₁ g₂} := fun ⟨hlen₁, h₁, hh₁⟩ ⟨hlen₂, h₂, hh₂⟩ =>
    ⟨fun x => (hlen₁ (g₂ x)).trans (hlen₂ x),
      ⟨h₂ * h₁, fun x y => (hh₁ (g₂ x) (h₂.symm y)).trans (hh₂ x y)⟩⟩
  inv_mem' {g} := fun ⟨hlen, h, hh⟩ =>
    ⟨fun x => (hlen (g.symm x)).symm.trans (congrArg List.length (g.apply_symm_apply x)),
      ⟨h.symm, fun x y =>
        (hh (g.symm x) (h y)).symm.trans
          (congr (congrArg (dcProb d) (g.apply_symm_apply x)) (h.symm_apply_apply y))⟩⟩

/-- Polyanskiy's unrestricted all-length channel group `G^{Poly}_{DC_d}` as a subgroup of
`Equiv.Perm (List α)`. -/
def UnrestrictedChannelGroup {α : Type*} [DecidableEq α] (d : ℝ) :
    Subgroup (Equiv.Perm (List α)) where
  carrier := {g | IsUnrestrictedChannelSymmetry d g}
  one_mem' := ⟨1, fun _ _ => rfl⟩
  mul_mem' {_g₁ g₂} := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ =>
    ⟨h₂ * h₁, fun x y => (hh₁ (g₂ x) (h₂.symm y)).trans (hh₂ x y)⟩
  inv_mem' {g} := fun ⟨h, hh⟩ =>
    ⟨h.symm, fun x y =>
      (hh (g.symm x) (h y)).symm.trans
        (congr (congrArg (dcProb d) (g.apply_symm_apply x)) (h.symm_apply_apply y))⟩

/-- Fixed-blocklength channel group `G_{DC_d, n}` as a subgroup of `Equiv.Perm (Word α n)`. -/
def FixedLengthChannelGroup {α : Type*} [DecidableEq α] (d : ℝ) (n : ℕ) :
    Subgroup (Equiv.Perm (Word α n)) where
  carrier := {g | IsFixedLengthChannelSymmetry d n g}
  one_mem' := ⟨1, fun _ _ => rfl⟩
  mul_mem' {_g₁ g₂} := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ =>
    ⟨h₂ * h₁, fun x y => (hh₁ (g₂ x) (h₂.symm y)).trans (hh₂ x y)⟩
  inv_mem' {g} := fun ⟨h, hh⟩ =>
    ⟨h.symm, fun x y =>
      (hh (g.symm x) (h y)).symm.trans
        (congr (congrArg (fun z : Word α n => dcProb d z.1) (g.apply_symm_apply x))
          (h.symm_apply_apply y))⟩

/-- Restriction of a length-preserving permutation `g ∈ Equiv.Perm (List α)` to `Word α n`
(Pernice 2022, Definition II.8). -/
def restrictPerm {α : Type*} (n : ℕ) (g : Equiv.Perm (List α))
    (hlen : ∀ x, (g x).length = x.length) : Equiv.Perm (Word α n) where
  toFun x := ⟨g x.1, (hlen x.1).trans x.2⟩
  invFun x := ⟨g.symm x.1,
    (hlen (g.symm x.1)).symm.trans ((congrArg List.length (g.apply_symm_apply x.1)).trans x.2)⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv x := Subtype.ext (g.apply_symm_apply x.1)

/-- Letterwise permutation `x ↦ x.map σ` on `List α`. -/
def mapWordPerm {α : Type*} (σ : Equiv.Perm α) : Equiv.Perm (List α) where
  toFun x := x.map σ
  invFun x := x.map σ.symm
  left_inv x := (List.map_map).trans
    ((List.map_congr_left fun a _ => σ.symm_apply_apply a).trans (List.map_id x))
  right_inv x := (List.map_map).trans
    ((List.map_congr_left fun a _ => σ.apply_symm_apply a).trans (List.map_id x))

/-- Word reversal `x ↦ x.reverse` on `List α`. -/
def revWordPerm {α : Type*} : Equiv.Perm (List α) where
  toFun := List.reverse
  invFun := List.reverse
  left_inv := List.reverse_reverse
  right_inv := List.reverse_reverse

/-- Canonical `q`-ary symmetry indexed by `(σ, r) ∈ Equiv.Perm α × Bool`:
letterwise `σ`, optionally followed by reversal when `r = true`. -/
def qaryCanonical {α : Type*} (σ : Equiv.Perm α) (r : Bool) : Equiv.Perm (List α) :=
  if r then revWordPerm * mapWordPerm σ else mapWordPerm σ

lemma qaryCanonical_length {α : Type*} (σ : Equiv.Perm α) (r : Bool) (x : List α) :
    (qaryCanonical σ r x).length = x.length :=
  Bool.casesOn (motive := fun r => (qaryCanonical σ r x).length = x.length) r
    (List.length_map _)
    ((List.length_reverse).trans (List.length_map _))

/-- Bit flip permutation on `Bool`. -/
def boolFlip : Equiv.Perm Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- Canonical binary symmetry indexed by `(f, r) ∈ Bool × Bool` (Klein four-group `V_4`):
bit-flip if `f = true`, reversal if `r = true`. -/
def bdcCanonical (f r : Bool) : Equiv.Perm (List Bool) :=
  qaryCanonical (if f then boolFlip else 1) r

lemma bdcCanonical_length (f r : Bool) (x : List Bool) :
    (bdcCanonical f r x).length = x.length :=
  qaryCanonical_length _ r x

/-- Restriction of `bdcCanonical f r` to `Word Bool n`. -/
def bdcCanonicalRestrict (n : ℕ) (f r : Bool) : Equiv.Perm (Word Bool n) :=
  restrictPerm n (bdcCanonical f r) (bdcCanonical_length f r)

/-- `Fintype` equivalence `Word α n ≃ (Fin n → α)`. -/
def wordEquivFinFun (α : Type*) (n : ℕ) : Word α n ≃ (Fin n → α) where
  toFun x := fun i => x.1.get (i.cast x.2.symm)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv x := Subtype.ext
    (List.ext_getElem (List.length_ofFn.trans x.2.symm) fun _ h1 _ => List.getElem_ofFn h1)
  right_inv f := funext fun i => List.getElem_ofFn (i := i.1) (f := f) (List.length_ofFn.symm ▸ i.2)

instance instFintypeWord (α : Type*) [Fintype α] (n : ℕ) : Fintype (Word α n) :=
  Fintype.ofEquiv (Fin n → α) (wordEquivFinFun α n).symm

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

end PerniceBDC

open PerniceBDC

set_option warn.sorry false

/-- Pernice (2022) Conjecture IV.3: for every deletion probability `d ∈ (0, 1)`, every
blocklength `n : ℕ`, and every binary string `x ∈ {0, 1}^n`, both the all-length orbit
and the fixed-blocklength orbit equal the `V_4`-orbit and have cardinality at most `4`. -/
theorem pernice_conjecture_IV_3_resolved {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (n : ℕ) (x : Word Bool n) :
    bdcOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    bdcFixedOrbit d n x = (v4OrbitFinset n x : Set (Word Bool n)) ∧
    (v4OrbitFinset n x).card ≤ 4 := by
  sorry

/-- Theorem 4(a): For every `d ∈ (0, 1)`, both Pernice's all-length channel group
`ChannelGroup d` and Polyanskiy's unrestricted group `UnrestrictedChannelGroup d` of the BDC
equal the Klein four-group `V_4 = {id, flip, rev, flip ∘ rev}`. -/
theorem pernice_bdc_channelGroup_eq_V4 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (g : Equiv.Perm (List Bool)) :
    (g ∈ ChannelGroup d ↔ ∃ f r : Bool, g = bdcCanonical f r) ∧
    (g ∈ UnrestrictedChannelGroup d ↔ ∃ f r : Bool, g = bdcCanonical f r) := by
  sorry

/-- Theorem 4(b): For every `d ∈ (0, 1)` and every blocklength `n : ℕ`, the fixed-blocklength
BDC channel group `FixedLengthChannelGroup d n` equals the `V_4`-restriction group. -/
theorem pernice_bdc_fixedLengthChannelGroup_eq_V4 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (n : ℕ) (g : Equiv.Perm (Word Bool n)) :
    g ∈ FixedLengthChannelGroup d n ↔ ∃ f r : Bool, g = bdcCanonicalRestrict n f r := by
  sorry

/-- Exact Burnside orbit count: for every blocklength `n ≥ 1`,
`4 * |{0, 1}^n / V_4| = 2^n + 2^((n + 1)/2) + (if Even n then 2^(n/2) else 0)`. -/
theorem pernice_bdc_orbit_count_burnside {n : ℕ} (hn : 1 ≤ n)
    [DecidableRel (v4Setoid n).r] :
    4 * Fintype.card (Quotient (v4Setoid n)) =
      2 ^ n + 2 ^ ((n + 1) / 2) + if Even n then 2 ^ (n / 2) else 0 := by
  sorry

/-- Theorem 5 (`q`-ary phase transition): for any nontrivial finite alphabet `α` of size `q`
and any `d ∈ (0, 1)`, the all-length group and every fixed-blocklength group at `n ≥ 3` have
order `2 * q!`, whereas at `n = 2` the fixed-blocklength group enlarges to
`q! * 2 ^ (q.choose 2)`. -/
theorem pernice_qary_phase_transition {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    [Fintype (ChannelGroup (α := α) d)]
    [Fintype (FixedLengthChannelGroup (α := α) d 2)] :
    Fintype.card (ChannelGroup (α := α) d) = 2 * (Fintype.card α).factorial ∧
    (∀ {n : ℕ}, 3 ≤ n → ∀ [Fintype (FixedLengthChannelGroup (α := α) d n)],
      Fintype.card (FixedLengthChannelGroup (α := α) d n) = 2 * (Fintype.card α).factorial) ∧
    Fintype.card (FixedLengthChannelGroup (α := α) d 2) =
      (Fintype.card α).factorial * 2 ^ (Fintype.card α).choose 2 := by
  sorry
