module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace EGZBelow4

open Finset

/-!
# Core Definitions for Reduced-Nilpotency EGZ Bounds

This module defines:
- Zero-sum sequence predicates and exact constants `s_L(G)`, `s(G)`, `eta(G)`, `g(G)`, `w(G)`,
  and weighted `s_W(F_p^n)`.
- Exponent formulas for finite product groups `Pi i : Fin n, ZMod (m i)`.
- Reduced monomial counts `boxCount` (`B(d)`), `layerCount` (`A(d)`), `MCount` (`M_q(n, D)`),
  `Dp`, `bp`, `largestPrimeFactor` (`P^+(m)`), and the exponential base `Gamma q L`.
- Basic foundational inequalities (`eta(G) <= s(G) - m + 1`, `g(G) - 1 <= s(G) - 1`,
  `(m - 1) * w(G) <= s(G) - 1`, generating function identity for `M_q(n, D)`).
-/

section ZeroSumConstants

/-- Every finite additive group has positive exponent. -/
lemma addMonoidExponent_pos {G : Type*} [AddCommGroup G] [Fintype G] :
    0 < AddMonoid.exponent G :=
  AddMonoid.exponent_pos_of_exists (Fintype.card G) Fintype.card_pos fun g => by
    have hdvd : addOrderOf g ∣ Fintype.card G := addOrderOf_dvd_card (x := g)
    rcases hdvd with ⟨k, hk⟩
    rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]

/-- A finite abelian group `G` has a zero-sum subsequence of exact length `L` in every
sequence of length `N`. -/
def HasZeroSumLen (G : Type*) [AddCommGroup G] (L N : ℕ) : Prop :=
  ∀ a : Fin N → G, ∃ I : Finset (Fin N), I.card = L ∧ ∑ i ∈ I, a i = 0

/-- A finite abelian group `G` has a nonempty zero-sum subsequence of length at most `m` in every
sequence of length `N`. -/
def HasShortZeroSum (G : Type*) [AddCommGroup G] (m N : ℕ) : Prop :=
  ∀ a : Fin N → G, ∃ I : Finset (Fin N), I.Nonempty ∧ I.card ≤ m ∧ ∑ i ∈ I, a i = 0

/-- A subset `A ⊆ G` avoids `m` pairwise distinct elements summing to `0`. -/
def IsZeroSumFreeSet (G : Type*) [AddCommGroup G] (m : ℕ) (A : Finset G) : Prop :=
  ∀ I ⊆ A, I.card = m → ∑ x ∈ I, x ≠ 0

/-- A subset `A ⊆ G` is `m`-hollow: every `m`-tuple from `A` (with repetitions allowed)
summing to `0` is constant. -/
def IsHollowSet (G : Type*) [AddCommGroup G] (m : ℕ) (A : Finset G) : Prop :=
  ∀ f : Fin m → G, (∀ i, f i ∈ A) → (∑ i, f i = 0) → ∀ i j, f i = f j

/-- Weighted zero-sum predicate on `F_p^n`: every sequence of length `N` has `p` distinct
positions with independent weights in `W` whose weighted sum is `0`. -/
def HasWeightedZeroSum (p n : ℕ) (W : Finset (ZMod p)) (N : ℕ) : Prop :=
  ∀ a : Fin N → (Fin n → ZMod p),
    ∃ (I : Finset (Fin N)) (w : Fin N → ZMod p),
      I.card = p ∧ (∀ i ∈ I, w i ∈ W) ∧ ∑ i ∈ I, (w i) • (a i) = 0

lemma hasWeightedZeroSum_iff_emb (p n : ℕ) (W : Finset (ZMod p)) (N : ℕ) :
    HasWeightedZeroSum p n W N ↔
      ∀ a : Fin N → (Fin n → ZMod p),
        ∃ (idx : Fin p ↪ Fin N) (w : Fin p → ZMod p),
          (∀ r, w r ∈ W) ∧ ∑ r : Fin p, (w r) • a (idx r) = 0 := by
  constructor
  · intro h a
    rcases h a with ⟨I, w, hcard, hw, hsum⟩
    have e : Fin p ≃ I := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    refine ⟨⟨fun r => (e r).1, fun r₁ r₂ hEq => e.injective (Subtype.ext hEq)⟩,
      fun r => w (e r).1, fun r => hw _ (e r).2, ?_⟩
    rw [← hsum]
    rw [← Finset.sum_attach (s := I) (f := fun i => w i • a i)]
    exact Fintype.sum_equiv e (fun r => w (e r).1 • a (e r).1)
      (fun x : I => w x.1 • a x.1) (fun _ => rfl)
  · intro h a
    rcases h a with ⟨idx, w, hw, hsum⟩
    classical
    let wExt : Fin N → ZMod p := fun i =>
      if hi : ∃ r : Fin p, idx r = i then w (Classical.choose hi) else 0
    refine ⟨Finset.univ.image idx, wExt, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ idx.injective, Finset.card_fin]
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      have hex : ∃ r' : Fin p, idx r' = idx r := ⟨r, rfl⟩
      simp only [wExt, dite_eq_left hex]
      exact hw _
    · rw [Finset.sum_image (fun r₁ _ r₂ _ hEq => idx.injective hEq)]
      rw [← hsum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hex : ∃ r' : Fin p, idx r' = idx r := ⟨r, rfl⟩
      simp only [wExt, dite_eq_left hex]
      have hEq : Classical.choose hex = r := idx.injective (Classical.choose_spec hex)
      rw [hEq]

lemma hasZeroSumLen_mono {G : Type*} [AddCommGroup G] {L N₁ N₂ : ℕ}
    (h : HasZeroSumLen G L N₁) (hN : N₁ ≤ N₂) : HasZeroSumLen G L N₂ := by
  intro a
  rcases h (fun i : Fin N₁ => a (Fin.castLE hN i)) with ⟨I, hcard, hsum⟩
  refine ⟨I.map (Fin.castLEEmb hN), by simp [hcard], ?_⟩
  simpa [Finset.sum_map] using hsum

lemma hasShortZeroSum_mono {G : Type*} [AddCommGroup G] {m N₁ N₂ : ℕ}
    (h : HasShortZeroSum G m N₁) (hN : N₁ ≤ N₂) : HasShortZeroSum G m N₂ := by
  intro a
  rcases h (fun i : Fin N₁ => a (Fin.castLE hN i)) with ⟨I, hne, hcard, hsum⟩
  refine ⟨I.map (Fin.castLEEmb hN), hne.map, by simpa using hcard, ?_⟩
  simpa [Finset.sum_map] using hsum

lemma hasWeightedZeroSum_mono {p n : ℕ} {W : Finset (ZMod p)} {N₁ N₂ : ℕ}
    (h : HasWeightedZeroSum p n W N₁) (hN : N₁ ≤ N₂) : HasWeightedZeroSum p n W N₂ := by
  intro a
  rcases h (fun i : Fin N₁ => a (Fin.castLE hN i)) with ⟨I, w, hcard, hw, hsum⟩
  classical
  refine ⟨I.map (Fin.castLEEmb hN),
    fun i => if hi : i.val < N₁ then w ⟨i.val, hi⟩ else 0,
    by simp [hcard], ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    simp [j.isLt, hw j hj]
  · rw [Finset.sum_map]
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]

/-- Pigeonhole existence of a length-`L` zero-sum bound whenever `exponent G ∣ L`. -/
lemma exists_hasZeroSumLen {G : Type*} [AddCommGroup G] [Fintype G] {L : ℕ}
    (hL : 0 < L) (hdvd : AddMonoid.exponent G ∣ L) :
    HasZeroSumLen G L ((L - 1) * Fintype.card G + 1) := by
  classical
  intro a
  have hsum_card :
      ∑ g : G, (Finset.univ.filter (fun i : Fin ((L - 1) * Fintype.card G + 1) => a i = g)).card =
        (L - 1) * Fintype.card G + 1 := by
    rw [← Finset.card_biUnion]
    · convert Finset.card_fin ((L - 1) * Fintype.card G + 1)
      ext i
      simp
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hix hiy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
      exact hxy (hix.symm.trans hiy)
  have hex : ∃ g : G,
      L ≤ (Finset.univ.filter (fun i : Fin ((L - 1) * Fintype.card G + 1) => a i = g)).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ g : G,
        (Finset.univ.filter (fun i : Fin ((L - 1) * Fintype.card G + 1) => a i = g)).card ≤
          ∑ _g : G, (L - 1) := by
      refine Finset.sum_le_sum fun g _ => ?_
      have := hall g
      omega
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    rw [hsum_card, mul_comm] at hle
    omega
  rcases hex with ⟨g, hg⟩
  rcases Finset.exists_subset_card_eq hg with ⟨I, hIsub, hIcard⟩
  refine ⟨I, hIcard, ?_⟩
  have hconst : ∀ i ∈ I, a i = g := fun i hi => (Finset.mem_filter.mp (hIsub hi)).2
  calc
    ∑ i ∈ I, a i = ∑ _i ∈ I, g := Finset.sum_congr rfl hconst
    _ = L • g := by simp [hIcard]
    _ = 0 := by
      rcases hdvd with ⟨k, rfl⟩
      rw [mul_nsmul, AddMonoid.exponent_nsmul_eq_zero, smul_zero]

/-- Exact prescribed-length zero-sum constant `s_L(G)`. -/
noncomputable def sLenConst (G : Type*) [AddCommGroup G] [Fintype G] (L : ℕ) : ℕ :=
  open Classical in
  if h : ∃ N, HasZeroSumLen G L N then Nat.find h else 0

/-- Exact Erdos-Ginzburg-Ziv constant `s(G) = s_{exp(G)}(G)`. -/
noncomputable def egzConst (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sLenConst G (AddMonoid.exponent G)

/-- Exact short zero-sum constant `eta(G)`. -/
noncomputable def etaConst (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  open Classical in
  if h : ∃ N, HasShortZeroSum G (AddMonoid.exponent G) N then Nat.find h else 0

/-- Distinct zero-sum-free subset constant `g(G)`, where `g(G) - 1` is the maximum size of a
subset avoiding `exp(G)` pairwise distinct elements summing to `0`. -/
noncomputable def gConst (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  open Classical in
  (Finset.univ.filter (IsZeroSumFreeSet G (AddMonoid.exponent G))).sup Finset.card + 1

/-- Maximum size `w(G)` of an `exp(G)`-hollow subset of `G`. -/
noncomputable def wConst (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  open Classical in
  (Finset.univ.filter (IsHollowSet G (AddMonoid.exponent G))).sup Finset.card

/-- Exact weighted zero-sum constant `s_W(F_p^n)`. -/
noncomputable def sWeightedConst (p n : ℕ) (W : Finset (ZMod p)) : ℕ :=
  open Classical in
  if h : ∃ N, HasWeightedZeroSum p n W N then Nat.find h else 0

lemma hasZeroSumLen_sLenConst {G : Type*} [AddCommGroup G] [Fintype G] {L : ℕ}
    (hL : 0 < L) (hdvd : AddMonoid.exponent G ∣ L) :
    HasZeroSumLen G L (sLenConst G L) := by
  classical
  have hex : ∃ N, HasZeroSumLen G L N := ⟨_, exists_hasZeroSumLen hL hdvd⟩
  unfold sLenConst
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

lemma sLenConst_le {G : Type*} [AddCommGroup G] [Fintype G] {L N : ℕ}
    (h : HasZeroSumLen G L N) : sLenConst G L ≤ N := by
  classical
  have hex : ∃ M, HasZeroSumLen G L M := ⟨N, h⟩
  unfold sLenConst
  rw [dite_eq_left hex]
  exact Nat.find_min' hex h

lemma lt_sLenConst_of_not_hasZeroSumLen {G : Type*} [AddCommGroup G] [Fintype G] {L N : ℕ}
    (hL : 0 < L) (hdvd : AddMonoid.exponent G ∣ L) (hnot : ¬ HasZeroSumLen G L N) :
    N < sLenConst G L := by
  by_contra hle
  push Not at hle
  exact hnot (hasZeroSumLen_mono (hasZeroSumLen_sLenConst hL hdvd) hle)

lemma le_sLenConst_self {G : Type*} [AddCommGroup G] [Fintype G] {L : ℕ}
    (hL : 0 < L) (hdvd : AddMonoid.exponent G ∣ L) :
    L ≤ sLenConst G L := by
  have h := hasZeroSumLen_sLenConst hL hdvd
  rcases h (fun _ => (0 : G)) with ⟨I, hcard, _⟩
  have hle : I.card ≤ Fintype.card (Fin (sLenConst G L)) := Finset.card_le_univ I
  simpa [hcard] using hle

lemma hasZeroSumLen_egzConst {G : Type*} [AddCommGroup G] [Fintype G] :
    HasZeroSumLen G (AddMonoid.exponent G) (egzConst G) :=
  hasZeroSumLen_sLenConst addMonoidExponent_pos dvd_rfl

lemma egzConst_le {G : Type*} [AddCommGroup G] [Fintype G] {N : ℕ}
    (h : HasZeroSumLen G (AddMonoid.exponent G) N) : egzConst G ≤ N :=
  sLenConst_le h

lemma exponent_le_egzConst {G : Type*} [AddCommGroup G] [Fintype G] :
    AddMonoid.exponent G ≤ egzConst G :=
  le_sLenConst_self addMonoidExponent_pos dvd_rfl

lemma hasZeroSumLen_iff_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (L N : ℕ) :
    HasZeroSumLen G L N ↔ HasZeroSumLen H L N := by
  constructor
  · intro h a
    rcases h (fun i => e.symm (a i)) with ⟨I, hcard, hsum⟩
    refine ⟨I, hcard, ?_⟩
    have hmap : e (∑ i ∈ I, e.symm (a i)) = e 0 := congrArg e hsum
    simpa [map_sum] using hmap
  · intro h a
    rcases h (fun i => e (a i)) with ⟨I, hcard, hsum⟩
    refine ⟨I, hcard, ?_⟩
    have hmap : e.symm (∑ i ∈ I, e (a i)) = e.symm 0 := congrArg e.symm hsum
    simpa [map_sum] using hmap

lemma sLenConst_eq_of_addEquiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) (L : ℕ) :
    sLenConst G L = sLenConst H L := by
  classical
  unfold sLenConst
  have hiff : ∀ N, HasZeroSumLen G L N ↔ HasZeroSumLen H L N :=
    hasZeroSumLen_iff_of_addEquiv e L
  by_cases hG : ∃ N, HasZeroSumLen G L N
  · have hH : ∃ N, HasZeroSumLen H L N := hG.imp (fun _ h => (hiff _).mp h)
    rw [dite_eq_left hG, dite_eq_left hH]
    exact le_antisymm
      (Nat.find_min' hG ((hiff _).mpr (Nat.find_spec hH)))
      (Nat.find_min' hH ((hiff _).mp (Nat.find_spec hG)))
  · have hH : ¬ ∃ N, HasZeroSumLen H L N := fun ⟨N, h⟩ => hG ⟨N, (hiff N).mpr h⟩
    rw [dite_eq_right hG, dite_eq_right hH]

lemma addMonoidExponent_eq_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) :
    AddMonoid.exponent G = AddMonoid.exponent H := by
  apply Nat.dvd_antisymm
  · rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    intro g
    have h := AddMonoid.exponent_nsmul_eq_zero (g := e g)
    rw [← map_nsmul] at h
    exact e.injective (by simpa using h)
  · rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    intro y
    have h := AddMonoid.exponent_nsmul_eq_zero (g := e.symm y)
    rw [← map_nsmul] at h
    exact e.symm.injective (by simpa using h)

lemma egzConst_eq_of_addEquiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) :
    egzConst G = egzConst H := by
  unfold egzConst
  rw [addMonoidExponent_eq_of_addEquiv e]
  exact sLenConst_eq_of_addEquiv e _

/-- Short zero-sum bound `eta(G) <= s(G) - exp(G) + 1` via appending `exp(G) - 1` zeros. -/
theorem etaConst_le_egzConst_sub {G : Type*} [AddCommGroup G] [Fintype G] :
    etaConst G ≤ egzConst G - AddMonoid.exponent G + 1 := by
  classical
  set m := AddMonoid.exponent G
  set s := egzConst G
  have hm : 0 < m := addMonoidExponent_pos
  have hms : m ≤ s := exponent_le_egzConst
  set N := s - m + 1
  have hshort : HasShortZeroSum G m N := by
    intro a
    let a' : Fin s → G := fun i =>
      if hi : i.val < N then a ⟨i.val, hi⟩ else 0
    rcases hasZeroSumLen_egzConst a' with ⟨I, hIcard, hIsum⟩
    let I0 : Finset (Fin s) := I.filter (fun i => i.val < N)
    let I1 : Finset (Fin s) := I.filter (fun i => ¬ i.val < N)
    have hI1_sub : I1 ⊆ Finset.univ.filter (fun i : Fin s => ¬ i.val < N) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hbad_card : (Finset.univ.filter (fun i : Fin s => ¬ i.val < N)).card = m - 1 := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin s))) (p := fun i : Fin s => i.val < N)
      have hgood : (Finset.univ.filter (fun i : Fin s => i.val < N)).card = N := by
        have hNs : N ≤ s := by omega
        have heq : Finset.univ.filter (fun i : Fin s => i.val < N) =
            Finset.univ.map (Fin.castLEEmb hNs) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castLEEmb_apply]
          constructor
          · intro hi
            exact ⟨⟨i.val, hi⟩, rfl⟩
          · rintro ⟨j, rfl⟩
            exact j.isLt
        rw [heq, Finset.card_map, Finset.card_fin]
      rw [hgood, Finset.card_fin] at hpart
      omega
    have hI1_le : I1.card ≤ m - 1 := (Finset.card_le_card hI1_sub).trans hbad_card.le
    have hI0_add_I1 : I0.card + I1.card = m := by
      rw [Finset.card_filter_add_card_filter_not, hIcard]
    have hI0_pos : 0 < I0.card := by omega
    have hI0_sub_card : I0.card ≤ m := by omega
    let fJ : {i : Fin s // i ∈ I0} → Fin N := fun x => ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
    have hinj : Function.Injective fJ := by
      intro x y hxy
      exact Subtype.ext (Fin.ext (by simpa [fJ] using congrArg Fin.val hxy))
    let J : Finset (Fin N) := I0.attach.image fJ
    have hJcard : J.card = I0.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    refine ⟨J, Finset.card_pos.mp (hJcard.symm ▸ hI0_pos), hJcard.le.trans hI0_sub_card, ?_⟩
    rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
    have hsum0 : ∑ x ∈ I0.attach, a (fJ x) = ∑ i ∈ I0, a' i := by
      rw [← Finset.sum_attach (s := I0) (f := a')]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : x.1.val < N := (Finset.mem_filter.mp x.2).2
      simp [a', fJ, hx]
    rw [hsum0]
    have hsum1 : ∑ i ∈ I1, a' i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : ¬ i.val < N := (Finset.mem_filter.mp hi).2
      simp [a', hi']
    have hsplit : ∑ i ∈ I0, a' i + ∑ i ∈ I1, a' i = ∑ i ∈ I, a' i :=
      Finset.sum_filter_add_sum_filter_not I (fun i : Fin s => i.val < N) a'
    rw [hsum1, add_zero, hIsum] at hsplit
    exact hsplit
  have hex : ∃ k, HasShortZeroSum G m k := ⟨N, hshort⟩
  unfold etaConst
  rw [dite_eq_left hex]
  exact Nat.find_min' hex hshort

lemma card_le_gConst_sub_one {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}
    (hA : IsZeroSumFreeSet G (AddMonoid.exponent G) A) :
    A.card ≤ gConst G - 1 := by
  classical
  unfold gConst
  simp only [Nat.add_sub_cancel]
  exact Finset.le_sup (f := Finset.card) (by simp [hA])

lemma gConst_sub_one_le_egzConst_sub_one {G : Type*} [AddCommGroup G] [Fintype G] :
    gConst G - 1 ≤ egzConst G - 1 := by
  classical
  unfold gConst
  simp only [Nat.add_sub_cancel]
  refine Finset.sup_le fun A hA => ?_
  have hfree : IsZeroSumFreeSet G (AddMonoid.exponent G) A := (Finset.mem_filter.mp hA).2
  have hnot : ¬ HasZeroSumLen G (AddMonoid.exponent G) A.card := by
    intro hhas
    have e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
    rcases hhas (fun i => (e i).1) with ⟨I, hcard, hsum⟩
    have hinj : Function.Injective (fun i : Fin A.card => (e i).1) :=
      fun i j h => e.injective (Subtype.ext h)
    let J : Finset G := I.image (fun i => (e i).1)
    have hJsub : J ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (e i).2
    have hJcard : J.card = AddMonoid.exponent G := by
      rw [Finset.card_image_of_injective _ hinj, hcard]
    have hJsum : ∑ x ∈ J, x = 0 := by
      rw [Finset.sum_image (fun i _ j _ h => hinj h)]
      exact hsum
    exact hfree J hJsub hJcard hJsum
  have hlt : A.card < egzConst G :=
    lt_sLenConst_of_not_hasZeroSumLen addMonoidExponent_pos dvd_rfl hnot
  omega

lemma card_le_wConst {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}
    (hA : IsHollowSet G (AddMonoid.exponent G) A) :
    A.card ≤ wConst G := by
  classical
  unfold wConst
  exact Finset.le_sup (f := Finset.card) (by simp [hA])

lemma mul_wConst_le_egzConst_sub_one {G : Type*} [AddCommGroup G] [Fintype G]
    (hm : 2 ≤ AddMonoid.exponent G) :
    (AddMonoid.exponent G - 1) * wConst G ≤ egzConst G - 1 := by
  classical
  set m := AddMonoid.exponent G with hm_def
  have hcard_bound : ∀ A : Finset G, IsHollowSet G m A → (m - 1) * A.card < egzConst G := by
    intro A hA
    apply lt_sLenConst_of_not_hasZeroSumLen addMonoidExponent_pos dvd_rfl
    intro hhas
    have eProd : Fin ((m - 1) * A.card) ≃ Fin (m - 1) × A :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let seq : Fin ((m - 1) * A.card) → G := fun i => (eProd i).2.1
    rcases hhas seq with ⟨I, hIcard, hIsum⟩
    have eI : Fin m ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard, hm_def])).symm
    let f : Fin m → G := fun r => seq (eI r).1
    have hfA : ∀ r, f r ∈ A := fun r => (eProd (eI r).1).2.2
    have hfsum : ∑ r : Fin m, f r = 0 := by
      rw [← hIsum, ← Finset.sum_attach (s := I) (f := seq)]
      exact Fintype.sum_equiv eI f (fun x : I => seq x.1) (fun _ => rfl)
    have hconst := hA f hfA hfsum
    let r0 : Fin m := ⟨0, by omega⟩
    let x0 : A := (eProd (eI r0).1).2
    have hall : ∀ i ∈ I, (eProd i).2 = x0 := by
      intro i hi
      let r := eI.symm ⟨i, hi⟩
      have hr : f r = f r0 := hconst r r0
      have hseq : seq i = x0.1 := by
        simpa [f, r] using hr
      exact Subtype.ext hseq
    let proj : I → Fin (m - 1) := fun i => (eProd i.1).1
    have hproj_inj : Function.Injective proj := by
      intro i j hij
      apply Subtype.ext
      apply eProd.injective
      exact Prod.ext hij ((hall i.1 i.2).trans (hall j.1 j.2).symm)
    have hle := Fintype.card_le_of_injective proj hproj_inj
    simp only [Fintype.card_coe, hIcard, Fintype.card_fin] at hle
    omega
  unfold wConst
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter (IsHollowSet G m)) with hempty | hne
  · rw [← hm_def, hempty]
    simp
  · rcases Finset.exists_mem_eq_sup _ hne Finset.card with ⟨A, hAmem, hAsup⟩
    rw [← hm_def, hAsup]
    have hlt := hcard_bound A (Finset.mem_filter.mp hAmem).2
    omega

lemma sWeightedConst_le {p n : ℕ} {W : Finset (ZMod p)} {N : ℕ}
    (h : HasWeightedZeroSum p n W N) : sWeightedConst p n W ≤ N := by
  classical
  have hex : ∃ M, HasWeightedZeroSum p n W M := ⟨N, h⟩
  unfold sWeightedConst
  rw [dite_eq_left hex]
  exact Nat.find_min' hex h

end ZeroSumConstants

section Exponents

/-- Exponent of a finite direct product `Pi i : Fin n, ZMod (m i)` equals `lcm_i m_i`. -/
lemma addMonoidExponent_pi_zmod {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    AddMonoid.exponent (∀ i : Fin n, ZMod (m i)) = Finset.univ.lcm m := by
  have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  apply Nat.dvd_antisymm
  · rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    intro x
    ext i
    have hdvd : m i ∣ Finset.univ.lcm m := Finset.dvd_lcm (Finset.mem_univ i)
    rcases hdvd with ⟨k, hk⟩
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, hk, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  · refine Finset.lcm_dvd fun i _ => ?_
    have hzero := AddMonoid.exponent_nsmul_eq_zero
      (g := (Pi.single i (1 : ZMod (m i)) : ∀ j : Fin n, ZMod (m j)))
    have hi := congrFun hzero i
    simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, nsmul_eq_mul, mul_one] at hi
    exact (ZMod.natCast_eq_zero_iff _ _).mp hi

lemma addMonoidExponent_fin_zmod {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    AddMonoid.exponent (Fin n → ZMod m) = m := by
  rw [addMonoidExponent_pi_zmod (fun _ => m) (fun _ => hm)]
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun _ _ => dvd_rfl
  · exact Finset.dvd_lcm (Finset.mem_univ (⟨0, hn⟩ : Fin n))

/-- For a mixed `p`-group `q i = p ^ (e i)` with `n >= 1`, the exponent is `max_i q i`. -/
lemma addMonoidExponent_mixed_pgroup {p n : ℕ} (e : Fin n → ℕ) (hn : 0 < n) (hp : 0 < p) :
    AddMonoid.exponent (∀ i : Fin n, ZMod (p ^ e i)) =
      Finset.univ.sup (fun i => p ^ e i) := by
  have hpos : ∀ i, 0 < p ^ e i := fun i => pow_pos hp (e i)
  rw [addMonoidExponent_pi_zmod (fun i => p ^ e i) hpos]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup Finset.univ hne (fun i => p ^ e i) with ⟨i0, _, hi0⟩
  rw [hi0]
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i _ => ?_
    have hle : p ^ e i ≤ p ^ e i0 := by
      rw [← hi0]
      exact Finset.le_sup (f := fun j => p ^ e j) (Finset.mem_univ i)
    by_cases hp1 : p = 1
    · simp [hp1]
    · have hp2 : 1 < p := by omega
      have hele : e i ≤ e i0 := (Nat.pow_le_pow_iff_right hp2).mp hle
      exact Nat.pow_dvd_pow p hele
  · exact Finset.dvd_lcm (Finset.mem_univ i0)

lemma hasWeightedZeroSum_of_hasZeroSumLen {p n : ℕ}
    {W : Finset (ZMod p)} (hW : W.Nonempty) {N : ℕ}
    (h : HasZeroSumLen (Fin n → ZMod p) p N) :
    HasWeightedZeroSum p n W N := by
  rcases hW with ⟨w0, hw0⟩
  intro a
  rcases h a with ⟨I, hcard, hsum⟩
  refine ⟨I, fun _ => w0, hcard, fun _ _ => hw0, ?_⟩
  rw [← Finset.smul_sum, hsum, smul_zero]

lemma exists_hasWeightedZeroSum {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    {W : Finset (ZMod p)} (hW : W.Nonempty) :
    ∃ N, HasWeightedZeroSum p n W N := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hexp : AddMonoid.exponent (Fin n → ZMod p) = p :=
    addMonoidExponent_fin_zmod hn hp.pos
  have hdvd : AddMonoid.exponent (Fin n → ZMod p) ∣ p := by rw [hexp]
  exact ⟨_, hasWeightedZeroSum_of_hasZeroSumLen hW (exists_hasZeroSumLen hp.pos hdvd)⟩

end Exponents

section ReducedMonomials

/-- The box of reduced exponent vectors `{alpha : Fin n -> N | forall i, alpha i < q i}`. -/
def redExpBox {n : ℕ} (q : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (q i))

lemma mem_redExpBox {n : ℕ} {q : Fin n → ℕ} {α : Fin n → ℕ} :
    α ∈ redExpBox q ↔ ∀ i, α i < q i := by
  simp [redExpBox]

lemma card_redExpBox {n : ℕ} (q : Fin n → ℕ) :
    (redExpBox q).card = ∏ i : Fin n, q i := by
  simp [redExpBox]

/-- Total degree `|alpha| = sum_i alpha_i`. -/
def expDeg {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, α i

/-- Olson capacity `S = sum_i (q_i - 1)`. -/
def olsonCap {n : ℕ} (q : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (q i - 1)

lemma expDeg_le_olsonCap {n : ℕ} {q : Fin n → ℕ} {α : Fin n → ℕ}
    (hα : α ∈ redExpBox q) : expDeg α ≤ olsonCap q := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : α i < q i := (mem_redExpBox.mp hα) i
  omega

/-- Reduced monomial count `B(d) = #{alpha in redExpBox q | |alpha| <= d}`. -/
def boxCount {n : ℕ} (q : Fin n → ℕ) (d : ℕ) : ℕ :=
  ((redExpBox q).filter (fun α => expDeg α ≤ d)).card

/-- Exact degree-`d` reduced monomial count `A(d) = #{alpha in redExpBox q | |alpha| = d}`. -/
def layerCount {n : ℕ} (q : Fin n → ℕ) (d : ℕ) : ℕ :=
  ((redExpBox q).filter (fun α => expDeg α = d)).card

lemma boxCount_zero {n : ℕ} {q : Fin n → ℕ} (hq : ∀ i, 0 < q i) :
    boxCount q 0 = 1 := by
  unfold boxCount
  have heq : (redExpBox q).filter (fun α => expDeg α ≤ 0) = {fun _ => 0} := by
    refine Finset.ext fun α => ?_
    rw [Finset.mem_filter, mem_redExpBox, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hdeg⟩
      have h0 : ∑ i : Fin n, α i = 0 := Nat.eq_zero_of_le_zero hdeg
      ext i
      exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    · rintro rfl
      exact ⟨hq, by simp [expDeg]⟩
  rw [heq, Finset.card_singleton]

lemma layerCount_zero {n : ℕ} {q : Fin n → ℕ} (hq : ∀ i, 0 < q i) :
    layerCount q 0 = 1 := by
  have heq : (redExpBox q).filter (fun α => expDeg α = 0) =
      (redExpBox q).filter (fun α => expDeg α ≤ 0) := by
    refine Finset.ext fun α => ?_
    simp
  unfold layerCount
  rw [heq]
  exact boxCount_zero hq

lemma boxCount_succ {n : ℕ} (q : Fin n → ℕ) (d : ℕ) :
    boxCount q (d + 1) = boxCount q d + layerCount q (d + 1) := by
  unfold boxCount layerCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    refine Finset.ext fun α => ?_
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hα, hle⟩
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · exact Or.inr ⟨hα, heq⟩
      · exact Or.inl ⟨hα, Nat.lt_succ_iff.mp hlt⟩
    · rintro (⟨hα, hle⟩ | ⟨hα, heq⟩)
      · exact ⟨hα, Nat.le_succ_of_le hle⟩
      · exact ⟨hα, heq.le⟩
  · rw [Finset.disjoint_left]
    intro α h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

lemma boxCount_mono {n : ℕ} (q : Fin n → ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    boxCount q d₁ ≤ boxCount q d₂ :=
  Finset.card_le_card fun _ h => by
    rcases Finset.mem_filter.mp h with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨h1, h2.trans hd⟩

lemma layerCount_eq_boxCount_sub {n : ℕ} (q : Fin n → ℕ) {d : ℕ} (hd : 1 ≤ d) :
    layerCount q d = boxCount q d - boxCount q (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  change layerCount q (k + 1) = boxCount q (k + 1) - boxCount q k
  rw [boxCount_succ]
  omega

lemma boxCount_eq_sum_layerCount {n : ℕ} (q : Fin n → ℕ) (d : ℕ) :
    boxCount q d = ∑ j ∈ Finset.range (d + 1), layerCount q j := by
  induction d with
  | zero =>
    unfold boxCount layerCount
    simp [Finset.range_one]
  | succ d ih =>
    rw [boxCount_succ, ih, ← Finset.sum_range_succ]

lemma boxCount_of_ge_olsonCap {n : ℕ} (q : Fin n → ℕ) {d : ℕ} (hd : olsonCap q ≤ d) :
    boxCount q d = ∏ i : Fin n, q i := by
  unfold boxCount
  have heq : (redExpBox q).filter (fun α => expDeg α ≤ d) = redExpBox q := by
    rw [Finset.filter_eq_self]
    intro α hα
    exact (expDeg_le_olsonCap hα).trans hd
  rw [heq, card_redExpBox]

/-- Uniform reduced-monomial count `M_q(n, D)`. -/
def MCount (q n D : ℕ) : ℕ :=
  boxCount (fun _ : Fin n => q) D

/-- Integer-degree version `M_q(n, D)` equal to `0` for `D < 0`. -/
def MCountInt (q n : ℕ) (D : ℤ) : ℕ :=
  if D < 0 then 0 else MCount q n D.toNat

/-- Uniform layer count `A_q(n, d)`. -/
def ALayer (q n d : ℕ) : ℕ :=
  layerCount (fun _ : Fin n => q) d

/-- Sharp degree cutoff `D_p(n) = floor(n(p - 1)/p)`. -/
def Dp (p n : ℕ) : ℕ :=
  n * (p - 1) / p

/-- Main reduced-monomial count `b_p(n) = M_p(n, D_p(n))`. -/
def bp (p n : ℕ) : ℕ :=
  MCount p n (Dp p n)

/-- Polynomial `N_q(X) = sum_{j=0}^{q-1} X^j` in `Nat[X]`. -/
noncomputable def NPolyNat (q : ℕ) : Polynomial ℕ :=
  ∑ j ∈ Finset.range q, Polynomial.X ^ j

lemma coeff_NPolyNat_pow (q n d : ℕ) :
    ((NPolyNat q) ^ n).coeff d = ALayer q n d := by
  induction n generalizing d with
  | zero =>
    unfold ALayer layerCount
    simp only [pow_zero, Polynomial.coeff_one]
    by_cases hd : d = 0
    · subst hd
      have heq : (redExpBox (fun _ : Fin 0 => q)).filter (fun α => expDeg α = 0) =
          {Fin.elim0} := by
        refine Finset.ext fun α => ?_
        rw [Finset.mem_filter, mem_redExpBox, Finset.mem_singleton]
        constructor
        · intro _
          ext i
          exact Fin.elim0 i
        · rintro rfl
          exact ⟨fun i => Fin.elim0 i, by simp [expDeg]⟩
      rw [heq, Finset.card_singleton]
      simp
    · rw [ite_eq_right (fun h => (hd h).elim)]
      have heq : (redExpBox (fun _ : Fin 0 => q)).filter (fun α => expDeg α = d) = ∅ := by
        refine Finset.ext fun α => ?_
        rw [Finset.mem_filter]
        simp only [expDeg, Finset.notMem_empty, iff_false, not_and]
        intro _
        simp [Ne.symm hd]
      rw [heq, Finset.card_empty]
  | succ n ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    have hcoeff_N : ∀ k, (NPolyNat q).coeff k = if k < q then 1 else 0 := by
      intro k
      unfold NPolyNat
      change Polynomial.lcoeff ℕ k (∑ j ∈ Finset.range q, Polynomial.X ^ j) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      by_cases hk : k < q
      · rw [ite_eq_left hk, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [hjk.symm]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hk)).elim
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjq : j < q := Finset.mem_range.mp hj
        have hne : k ≠ j := fun h => hk (h ▸ hjq)
        simp [hne]
    calc
      ∑ x ∈ Finset.antidiagonal d, ((NPolyNat q) ^ n).coeff x.1 * (NPolyNat q).coeff x.2
          = ∑ x ∈ (Finset.antidiagonal d).filter (fun x => x.2 < q), ALayer q n x.1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ih x.1, hcoeff_N x.2]
        split_ifs <;> simp
      _ = ALayer q (n + 1) d := by
        unfold ALayer layerCount
        symm
        let f : (Fin (n + 1) → ℕ) → ℕ × ℕ :=
          fun α => (expDeg (fun i : Fin n => α i.castSucc), α (Fin.last n))
        rw [Finset.card_eq_sum_card_fiberwise (f := f)
          (t := (Finset.antidiagonal d).filter (fun x => x.2 < q))]
        · refine Finset.sum_congr rfl fun x hx => ?_
          rcases Finset.mem_filter.mp hx with ⟨hxanti, hxq⟩
          have hxsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hxanti
          let e : (Fin n → ℕ) → (Fin (n + 1) → ℕ) := fun β => Fin.snoc β x.2
          have heq :
              ((redExpBox (fun _ : Fin (n + 1) => q)).filter (fun α => expDeg α = d)).filter
                (fun α => f α = x) =
              ((redExpBox (fun _ : Fin n => q)).filter (fun β => expDeg β = x.1)).image e := by
            refine Finset.ext fun α => ?_
            simp only [Finset.mem_filter, mem_redExpBox, Finset.mem_image]
            constructor
            · rintro ⟨⟨hαbox, hαdeg⟩, hfx⟩
              refine ⟨fun i : Fin n => α i.castSucc, ⟨fun i => hαbox i.castSucc, ?_⟩, ?_⟩
              · exact congrArg Prod.fst hfx
              · ext j
                refine Fin.lastCases ?_ ?_ j
                · simp only [e, Fin.snoc_last]
                  exact (congrArg Prod.snd hfx).symm
                · intro i
                  simp [e]
            · rintro ⟨β, ⟨hβbox, hβdeg⟩, rfl⟩
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · intro j
                refine Fin.lastCases ?_ ?_ j
                · simpa [e] using hxq
                · intro i
                  simpa [e] using hβbox i
              · unfold expDeg
                rw [Fin.sum_univ_castSucc]
                simp only [e, Fin.snoc_castSucc, Fin.snoc_last]
                exact (congrArg (· + x.2) hβdeg).trans hxsum
              · ext
                · simp only [f, e, Fin.snoc_castSucc]
                  exact hβdeg
                · simp [f, e]
          rw [heq, Finset.card_image_of_injective]
          intro β₁ β₂ hβ
          ext i
          have := congrFun hβ i.castSucc
          simpa [e] using this
        · intro α hα
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hα) with ⟨hαbox, hαdeg⟩
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal]
          refine ⟨?_, (mem_redExpBox.mp hαbox) (Fin.last n)⟩
          have hsum : expDeg α =
              expDeg (fun i : Fin n => α i.castSucc) + α (Fin.last n) := by
            unfold expDeg
            rw [Fin.sum_univ_castSucc]
          dsimp only [f]
          omega

/-- Generating function identity `M_q(n, D) = sum_{j=0}^D [t^j] N_q(t)^n`. -/
theorem MCount_eq_sum_coeff_NPolyNat (q n D : ℕ) :
    MCount q n D = ∑ j ∈ Finset.range (D + 1), ((NPolyNat q) ^ n).coeff j := by
  unfold MCount
  rw [boxCount_eq_sum_layerCount]
  refine Finset.sum_congr rfl fun j _ => (coeff_NPolyNat_pow q n j).symm

lemma MCount_mono_q {q₁ q₂ n D : ℕ} (hq : q₁ ≤ q₂) :
    MCount q₁ n D ≤ MCount q₂ n D := by
  refine Finset.card_le_card fun α hα => ?_
  rcases Finset.mem_filter.mp hα with ⟨hbox, hdeg⟩
  exact Finset.mem_filter.mpr ⟨mem_redExpBox.mpr fun i => (mem_redExpBox.mp hbox i).trans_le hq, hdeg⟩

lemma MCount_mono_D {q n D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    MCount q n D₁ ≤ MCount q n D₂ :=
  boxCount_mono _ hD

lemma Dp_mono {q₁ q₂ n : ℕ} (hq1 : 0 < q₁) (hq : q₁ ≤ q₂) :
    Dp q₁ n ≤ Dp q₂ n := by
  unfold Dp
  rw [Nat.le_div_iff_mul_le (hq1.trans_le hq)]
  have h1 : n * (q₁ - 1) / q₁ * q₁ ≤ n * (q₁ - 1) := Nat.div_mul_le_self _ _
  have h2 : (n * (q₁ - 1) / q₁ * q₂) * q₁ ≤ (n * (q₂ - 1)) * q₁ := by
    have hmul : n * (q₁ - 1) * q₂ ≤ n * (q₂ - 1) * q₁ := by
      have hsub : (q₁ - 1) * q₂ ≤ (q₂ - 1) * q₁ := by
        zify [show 1 ≤ q₁ by omega, show 1 ≤ q₂ by omega]
        nlinarith
      calc
        n * (q₁ - 1) * q₂ = n * ((q₁ - 1) * q₂) := by ring
        _ ≤ n * ((q₂ - 1) * q₁) := Nat.mul_le_mul_left n hsub
        _ = n * (q₂ - 1) * q₁ := by ring
    calc
      n * (q₁ - 1) / q₁ * q₂ * q₁ = n * (q₁ - 1) / q₁ * q₁ * q₂ := by ring
      _ ≤ n * (q₁ - 1) * q₂ := Nat.mul_le_mul_right q₂ h1
      _ ≤ n * (q₂ - 1) * q₁ := hmul
  exact Nat.le_of_mul_le_mul_right h2 hq1

/-- Monotonicity `b_q(n) <= b_P(n)` for `1 <= q <= P`. -/
lemma bp_mono_q {q P n : ℕ} (hq : 0 < q) (h : q ≤ P) :
    bp q n ≤ bp P n :=
  (MCount_mono_q h).trans (MCount_mono_D (Dp_mono hq h))

/-- Monotonicity of `b_q(n)` in `n`. -/
lemma bp_mono_n {q n₁ n₂ : ℕ} (hq : 1 ≤ q) (hn : n₁ ≤ n₂) :
    bp q n₁ ≤ bp q n₂ := by
  induction hn with
  | refl => exact le_rfl
  | @step n _ ih =>
    refine ih.trans ?_
    unfold bp MCount boxCount
    have hDle : Dp q n ≤ Dp q (n + 1) := by
      unfold Dp
      exact Nat.div_le_div_right (Nat.mul_le_mul_right (q - 1) (Nat.le_succ n))
    let inj : (Fin n → ℕ) → (Fin (n + 1) → ℕ) := fun α => Fin.snoc α 0
    have hinj : Function.Injective inj := by
      intro α₁ α₂ h
      ext i
      have := congrFun h i.castSucc
      simpa [inj] using this
    let S1 := (redExpBox (fun _ : Fin n => q)).filter (fun α => expDeg α ≤ Dp q n)
    let S2 := (redExpBox (fun _ : Fin (n + 1) => q)).filter (fun α => expDeg α ≤ Dp q (n + 1))
    rw [← Finset.card_image_of_injective S1 hinj]
    refine Finset.card_le_card fun β hβ => ?_
    rcases Finset.mem_image.mp hβ with ⟨α, hα, rfl⟩
    rcases Finset.mem_filter.mp hα with ⟨hbox, hdeg⟩
    rw [Finset.mem_filter, mem_redExpBox]
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [inj]; omega
      · intro i; simpa [inj] using mem_redExpBox.mp hbox i
    · have : expDeg (inj α) = expDeg α := by
        unfold expDeg inj
        rw [Fin.sum_univ_castSucc]
        simp
      rw [this]
      exact hdeg.trans hDle

/-- Strict monotonicity of `b_q(r)` in the rank `r >= 1` for `q >= 2`. -/
lemma bp_strictMono_n_pos {q n₁ n₂ : ℕ} (hq : 2 ≤ q) (hn1 : 1 ≤ n₁) (h : n₁ < n₂) :
    bp q n₁ < bp q n₂ := by
  have hstep : ∀ n, 1 ≤ n → bp q n < bp q (n + 1) := by
    intro n hn
    unfold bp MCount boxCount
    have hDle : Dp q n ≤ Dp q (n + 1) := by
      unfold Dp
      exact Nat.div_le_div_right (Nat.mul_le_mul_right (q - 1) (Nat.le_succ n))
    have hDpos : 1 ≤ Dp q (n + 1) := by
      unfold Dp
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : 2 * (q - 1) ≤ (n + 1) * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
      omega
    let inj : (Fin n → ℕ) → (Fin (n + 1) → ℕ) := fun α => Fin.snoc α 0
    have hinj : Function.Injective inj := by
      intro α₁ α₂ h
      ext i
      have := congrFun h i.castSucc
      simpa [inj] using this
    let S1 := (redExpBox (fun _ : Fin n => q)).filter (fun α => expDeg α ≤ Dp q n)
    let S2 := (redExpBox (fun _ : Fin (n + 1) => q)).filter (fun α => expDeg α ≤ Dp q (n + 1))
    have himg_sub : S1.image inj ⊆ S2 := by
      intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨α, hα, rfl⟩
      rcases Finset.mem_filter.mp hα with ⟨hbox, hdeg⟩
      rw [Finset.mem_filter, mem_redExpBox]
      refine ⟨?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [inj]; omega
        · intro i; simpa [inj] using mem_redExpBox.mp hbox i
      · have : expDeg (inj α) = expDeg α := by
          unfold expDeg inj
          rw [Fin.sum_univ_castSucc]
          simp
        rw [this]
        exact hdeg.trans hDle
    let eLast : Fin (n + 1) → ℕ := Fin.snoc (fun _ => 0) 1
    have heLast_mem : eLast ∈ S2 := by
      rw [Finset.mem_filter, mem_redExpBox]
      refine ⟨?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [eLast]; omega
        · intro i; simp [eLast]; omega
      · have : expDeg eLast = 1 := by
          unfold expDeg eLast
          rw [Fin.sum_univ_castSucc]
          simp
        rw [this]
        exact hDpos
    have heLast_not : eLast ∉ S1.image inj := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨α, _, hα⟩
      have hlast := congrFun hα (Fin.last n)
      simp [inj, eLast] at hlast
    have hss : S1.image inj ⊂ S2 :=
      Finset.ssubset_iff_subset_ne.mpr ⟨himg_sub, fun heq => heLast_not (heq ▸ heLast_mem)⟩
    rw [← Finset.card_image_of_injective S1 hinj]
    exact Finset.card_lt_card hss
  exact (hstep n₁ hn1).trans_le (bp_mono_n (by omega) h)

/-- Largest prime divisor `P^+(m)` of a natural number `m` (`0` for `m <= 1`). -/
def largestPrimeFactor (m : ℕ) : ℕ :=
  if h : m.primeFactors.Nonempty then m.primeFactors.max' h else 0

lemma primeFactors_nonempty_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    m.primeFactors.Nonempty := by
  rcases Nat.exists_prime_and_dvd (by omega : m ≠ 1) with ⟨p, hp, hdvd⟩
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩

lemma largestPrimeFactor_prime {m : ℕ} (hm : 2 ≤ m) :
    (largestPrimeFactor m).Prime := by
  have hne := primeFactors_nonempty_of_two_le hm
  unfold largestPrimeFactor
  rw [dite_eq_left hne]
  exact Nat.prime_of_mem_primeFactors (Finset.max'_mem _ hne)

lemma largestPrimeFactor_dvd {m : ℕ} (hm : 2 ≤ m) :
    largestPrimeFactor m ∣ m := by
  have hne := primeFactors_nonempty_of_two_le hm
  unfold largestPrimeFactor
  rw [dite_eq_left hne]
  exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ hne)

lemma le_largestPrimeFactor {m p : ℕ} (hp : p.Prime) (hdvd : p ∣ m) (hm : m ≠ 0) :
    p ≤ largestPrimeFactor m := by
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm⟩
  have hne : m.primeFactors.Nonempty := ⟨p, hmem⟩
  unfold largestPrimeFactor
  rw [dite_eq_left hne]
  exact Finset.le_max' _ p hmem

lemma largestPrimeFactor_of_prime {p : ℕ} (hp : p.Prime) :
    largestPrimeFactor p = p := by
  apply le_antisymm
  · exact Nat.le_of_dvd hp.pos (largestPrimeFactor_dvd hp.two_le)
  · exact le_largestPrimeFactor hp dvd_rfl hp.ne_zero

lemma largestPrimeFactor_le_of_dvd {m₁ m₂ : ℕ} (hm1 : 2 ≤ m₁) (hdvd : m₁ ∣ m₂) (hm2 : m₂ ≠ 0) :
    largestPrimeFactor m₁ ≤ largestPrimeFactor m₂ :=
  le_largestPrimeFactor (largestPrimeFactor_prime hm1)
    ((largestPrimeFactor_dvd hm1).trans hdvd) hm2

/-- Real polynomial `N_q(t) = sum_{j=0}^{q-1} t^j`. -/
noncomputable def NPoly (q : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range q, t ^ j

/-- Objective function `N_q(t) / t^((q - 1) / L)` defining `Gamma_{q, L}`. -/
noncomputable def gammaObj (q L : ℕ) (t : ℝ) : ℝ :=
  NPoly q t / t ^ (((q - 1 : ℕ) : ℝ) / (L : ℝ))

/-- Exponential base `Gamma_{q, L} = inf_{0 < t <= 1} N_q(t) / t^((q - 1) / L)`. -/
noncomputable def Gamma (q L : ℕ) : ℝ :=
  sInf (gammaObj q L '' Set.Ioc (0 : ℝ) 1)

lemma NPoly_pos {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    0 < NPoly q t := by
  unfold NPoly
  have h0 : 0 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hle : (1 : ℝ) ≤ ∑ j ∈ Finset.range q, t ^ j := by
    calc
      (1 : ℝ) = t ^ 0 := by simp
      _ ≤ ∑ j ∈ Finset.range q, t ^ j :=
        Finset.single_le_sum (f := fun j => t ^ j) (fun j _ => pow_nonneg ht j) h0
  linarith

lemma gammaObj_pos {q L : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    0 < gammaObj q L t :=
  div_pos (NPoly_pos hq ht.le) (Real.rpow_pos_of_pos ht _)

lemma bddBelow_gammaObj_image (q L : ℕ) (hq : 1 ≤ q) :
    BddBelow (gammaObj q L '' Set.Ioc (0 : ℝ) 1) := by
  refine ⟨0, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  exact (gammaObj_pos hq ht.1).le

lemma gammaObj_image_nonempty (q L : ℕ) :
    (gammaObj q L '' Set.Ioc (0 : ℝ) 1).Nonempty :=
  ⟨gammaObj q L 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

lemma Gamma_le_gammaObj {q L : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Gamma q L ≤ gammaObj q L t :=
  csInf_le (bddBelow_gammaObj_image q L hq) ⟨t, ht, rfl⟩

lemma le_Gamma_of_forall {q L : ℕ} {c : ℝ}
    (hc : ∀ t ∈ Set.Ioc (0 : ℝ) 1, c ≤ gammaObj q L t) :
    c ≤ Gamma q L := by
  refine le_csInf (gammaObj_image_nonempty q L) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hc t ht

end ReducedMonomials

end EGZBelow4
