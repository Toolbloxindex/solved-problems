module

public import EGZBelow4.Peeling
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace EGZBelow4

open Finset

/-!
# Generalized Submultiplicativity, Composite EGZ Bounds, and Han-Zhang Crossover

This module proves:
- **Generalized submultiplicativity**: For any finite abelian group `G`, subgroup `H`, and
  positive `A, B` with `exp(G / H) ∣ A` and `exp(H) ∣ B`,
  `s_{A * B}(G) - 1 <= (s_A(G / H) - 1) + A * (s_B(H) - 1)`,
  specializing to eq. (2.4) `s(G) - 1 <= s(G / H) - 1 + exp(G / H) * (s(H) - 1)`.
- **Coordinatewise `q`-scaling exact sequence**: For `G = Pi i : Fin n, ZMod (m i)` and `q >= 1`,
  `G / (q • G) ≃+ Pi i, ZMod (gcd (m i) q)` and `q • G ≃+ Pi i, ZMod (m i / gcd (m i) q)`.
- **Composite EGZ bound (Theorem 1)**:
  `s((ZMod m)^n) <= 1 + 2 * (m - 1) * b_{P^+(m)}(n)` for all `m >= 2, n >= 1`.
- **Han-Zhang crossover comparison (Theorem 1)**:
  `2 * b_P(n) = choose (2n) n` for `1 <= n <= P`, and
  `2 * b_P(n) <= 2 * choose (2n - 2) n < choose (2n - 1) n < choose (2n) n` for `n > P`.
-/

section Submultiplicativity

/-- Helper: extract `k` pairwise disjoint `A`-subsets whose sums lie in `H` from a sequence
of length `N >= s_A(G / H) + A * (k - 1)` (for `k >= 1`). -/
lemma extract_disjoint_into_subgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype (G ⧸ H)] {A : ℕ} (hA : 0 < A)
    (hdvdA : AddMonoid.exponent (G ⧸ H) ∣ A) {N : ℕ} (a : Fin N → G) :
    ∀ k : ℕ, (k = 0 ∨ sLenConst (G ⧸ H) A + A * (k - 1) ≤ N) →
      ∃ blocks : Fin k → Finset (Fin N),
        (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (blocks r₁) (blocks r₂)) ∧
        (∀ r, (blocks r).card = A) ∧
        (∀ r, ∑ i ∈ blocks r, a i ∈ H) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  | succ k ih =>
    intro hN
    have hN' : sLenConst (G ⧸ H) A + A * k ≤ N := by
      rcases hN with h0 | hle
      · omega
      · simpa using hle
    have hprev : k = 0 ∨ sLenConst (G ⧸ H) A + A * (k - 1) ≤ N := by
      by_cases hk : k = 0
      · exact Or.inl hk
      · right
        have : A * (k - 1) ≤ A * k := Nat.mul_le_mul_left A (Nat.sub_le k 1)
        omega
    rcases ih hprev with ⟨blocks0, hdisj0, hcard0, hmem0⟩
    let used : Finset (Fin N) := Finset.univ.biUnion blocks0
    have hused_card : used.card = k * A := by
      unfold used
      rw [Finset.card_biUnion]
      · simp [hcard0]
      · intro r₁ _ r₂ _ hne
        exact hdisj0 r₁ r₂ hne
    let rem : Finset (Fin N) := Finset.univ \ used
    have hrem_card : rem.card = N - k * A := by
      unfold rem
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hused_card]
    have hsA_le : sLenConst (G ⧸ H) A ≤ rem.card := by
      have : k * A = A * k := mul_comm k A
      omega
    have eRem : Fin rem.card ≃ rem := (Fintype.equivFinOfCardEq (by simp)).symm
    let seqQ : Fin rem.card → G ⧸ H := fun idx => QuotientAddGroup.mk (a (eRem idx).1)
    have hhas : HasZeroSumLen (G ⧸ H) A rem.card :=
      hasZeroSumLen_mono (hasZeroSumLen_sLenConst hA hdvdA) hsA_le
    rcases hhas seqQ with ⟨I, hIcard, hIsum⟩
    let newBlock : Finset (Fin N) := I.image (fun idx => (eRem idx).1)
    have hinj : Function.Injective (fun idx : Fin rem.card => (eRem idx).1) :=
      fun x y h => eRem.injective (Subtype.ext h)
    have hnew_card : newBlock.card = A := by
      rw [Finset.card_image_of_injective _ hinj, hIcard]
    have hnew_sub_rem : newBlock ⊆ rem := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨idx, _, rfl⟩
      exact (eRem idx).2
    have hnew_disj : ∀ r : Fin k, Disjoint (blocks0 r) newBlock := by
      intro r
      rw [Finset.disjoint_left]
      intro i hir hinew
      have hused_i : i ∈ used := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hir⟩
      have hrem_i : i ∈ rem := hnew_sub_rem hinew
      exact (Finset.mem_sdiff.mp hrem_i).2 hused_i
    have hnew_mem : ∑ i ∈ newBlock, a i ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff]
      have hmap : (QuotientAddGroup.mk (s := H)) (∑ i ∈ newBlock, a i) =
          ∑ i ∈ newBlock, QuotientAddGroup.mk (s := H) (a i) :=
        map_sum (QuotientAddGroup.mk' H) a newBlock
      rw [hmap]
      unfold newBlock
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      exact hIsum
    refine ⟨Fin.snoc blocks0 newBlock, ?_, ?_, ?_⟩
    · intro r₁ r₂ hne
      revert hne
      refine Fin.lastCases ?_ ?_ r₁
      · refine Fin.lastCases ?_ ?_ r₂
        · intro h; exact (h rfl).elim
        · intro j _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hnew_disj j).symm
      · intro j₁
        refine Fin.lastCases ?_ ?_ r₂
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact hnew_disj j₁
        · intro j₂ hne
          simp only [Fin.snoc_castSucc]
          exact hdisj0 j₁ j₂ (fun h => hne (congrArg Fin.castSucc h))
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simpa using hnew_card
      · intro j; simpa using hcard0 j
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simpa using hnew_mem
      · intro j; simpa using hmem0 j

/-- **Generalized submultiplicativity (Theorem 1 / Theorem 4(c))**:
For any finite abelian group `G`, subgroup `H`, and positive integers `A, B` with
`exp(G / H) ∣ A` and `exp(H) ∣ B`,
`s_{A * B}(G) - 1 <= s_A(G / H) - 1 + A * (s_B(H) - 1)`. -/
theorem sLenConst_submult {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype (G ⧸ H)] [Fintype H] {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hdvdA : AddMonoid.exponent (G ⧸ H) ∣ A) (hdvdB : AddMonoid.exponent H ∣ B) :
    sLenConst G (A * B) - 1 ≤ sLenConst (G ⧸ H) A - 1 + A * (sLenConst H B - 1) := by
  classical
  have hsA_ge : 1 ≤ sLenConst (G ⧸ H) A :=
    hA.trans_le (le_sLenConst_self hA hdvdA)
  have hsB_ge : 1 ≤ sLenConst H B :=
    hB.trans_le (le_sLenConst_self hB hdvdB)
  set N := sLenConst (G ⧸ H) A + A * (sLenConst H B - 1)
  have hhas : HasZeroSumLen G (A * B) N := by
    intro a
    rcases extract_disjoint_into_subgroup H hA hdvdA a (sLenConst H B) (Or.inr le_rfl) with
      ⟨blocks, hdisj, hcard, hmem⟩
    let hseq : Fin (sLenConst H B) → H := fun r => ⟨∑ i ∈ blocks r, a i, hmem r⟩
    rcases hasZeroSumLen_sLenConst hB hdvdB hseq with ⟨J, hJcard, hJsum⟩
    let I : Finset (Fin N) := J.biUnion blocks
    refine ⟨I, ?_, ?_⟩
    · unfold I
      rw [Finset.card_biUnion]
      · simp [hcard, hJcard, mul_comm]
      · intro r₁ _ r₂ _ hne
        exact hdisj r₁ r₂ hne
    · unfold I
      rw [Finset.sum_biUnion]
      · have hval : (∑ r ∈ J, hseq r : H).1 = 0 := congrArg Subtype.val hJsum
        simpa [hseq] using hval
      · intro r₁ _ r₂ _ hne
        exact hdisj r₁ r₂ hne
  have hle := sLenConst_le hhas
  omega

/-- Standard EGZ submultiplicativity (eq. (2.4) of Theorem 1):
when `exp(G) = exp(G / H) * exp(H)`,
`s(G) - 1 <= s(G / H) - 1 + exp(G / H) * (s(H) - 1)`. -/
theorem egzConst_submult {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype (G ⧸ H)] [Fintype H]
    (hexp : AddMonoid.exponent G = AddMonoid.exponent (G ⧸ H) * AddMonoid.exponent H) :
    egzConst G - 1 ≤
      egzConst (G ⧸ H) - 1 + AddMonoid.exponent (G ⧸ H) * (egzConst H - 1) := by
  unfold egzConst
  rw [hexp]
  exact sLenConst_submult H addMonoidExponent_pos addMonoidExponent_pos dvd_rfl dvd_rfl

/-- Repeated extraction of `k` disjoint `L`-zero-sums:
`s_{k * L}(G) <= s_L(G) + (k - 1) * L` for `k >= 1`, `L >= 1`, `exp(G) ∣ L`. -/
theorem sLenConst_mul_le {G : Type*} [AddCommGroup G] [Fintype G] {L k : ℕ}
    (hL : 0 < L) (_hk : 1 ≤ k) (hdvd : AddMonoid.exponent G ∣ L) :
    sLenConst G (k * L) ≤ sLenConst G L + (k - 1) * L := by
  classical
  set N := sLenConst G L + (k - 1) * L
  have hhas : HasZeroSumLen G (k * L) N := by
    intro a
    have eQ : G ⧸ (⊥ : AddSubgroup G) ≃+ G := QuotientAddGroup.quotientBot
    have : Fintype (G ⧸ (⊥ : AddSubgroup G)) := Fintype.ofEquiv G eQ.symm.toEquiv
    have hdvdQ : AddMonoid.exponent (G ⧸ (⊥ : AddSubgroup G)) ∣ L := by
      rwa [addMonoidExponent_eq_of_addEquiv eQ]
    have hsEq : sLenConst (G ⧸ (⊥ : AddSubgroup G)) L = sLenConst G L :=
      sLenConst_eq_of_addEquiv eQ L
    have hN' : sLenConst (G ⧸ (⊥ : AddSubgroup G)) L + L * (k - 1) ≤ N := by
      rw [hsEq, mul_comm]
    rcases extract_disjoint_into_subgroup (⊥ : AddSubgroup G) hL hdvdQ a k (Or.inr hN') with
      ⟨blocks, hdisj, hcard, hmem⟩
    refine ⟨Finset.univ.biUnion blocks, ?_, ?_⟩
    · rw [Finset.card_biUnion]
      · simp [hcard]
      · intro r₁ _ r₂ _ hne
        exact hdisj r₁ r₂ hne
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_eq_zero fun r _ => ?_
        exact (AddSubgroup.mem_bot).mp (hmem r)
      · intro r₁ _ r₂ _ hne
        exact hdisj r₁ r₂ hne
  exact sLenConst_le hhas

end Submultiplicativity

section CoordinateScaling

/-- The subgroup `q • G = range (x ↦ q • x)` of an additive commutative group `G`. -/
def nsmulSubgroup (G : Type*) [AddCommGroup G] (q : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom q : G →+ G).range

lemma mem_nsmulSubgroup {G : Type*} [AddCommGroup G] {q : ℕ} {x : G} :
    x ∈ nsmulSubgroup G q ↔ ∃ y : G, q • y = x := Iff.rfl

/-- For `m >= 1, q >= 1`, `ZMod m / (q • ZMod m) ≃+ ZMod (gcd m q)`. -/
noncomputable def zmodQuotNsmulEquiv {m q : ℕ} (hm : 0 < m) (_hq : 0 < q) :
    (ZMod m ⧸ nsmulSubgroup (ZMod m) q) ≃+ ZMod (Nat.gcd m q) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hd_pos : 0 < Nat.gcd m q := Nat.gcd_pos_of_pos_left q hm
  have : NeZero (Nat.gcd m q) := ⟨hd_pos.ne'⟩
  let d := Nat.gcd m q
  let ψ : ZMod m →+ ZMod d := (ZMod.castHom (Nat.gcd_dvd_left m q) (ZMod d)).toAddMonoidHom
  have hsurj : Function.Surjective ψ := by
    intro y
    refine ⟨(y.val : ZMod m), ?_⟩
    change (ZMod.castHom (Nat.gcd_dvd_left m q) (ZMod d)) (y.val : ZMod m) = y
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hker : ψ.ker = nsmulSubgroup (ZMod m) q := by
    apply le_antisymm
    · intro x hx
      rw [AddMonoidHom.mem_ker] at hx
      have hcast : ((x.val : ℕ) : ZMod d) = 0 := by
        have h1 : ψ x = ((x.val : ℕ) : ZMod d) := by
          change (ZMod.castHom (Nat.gcd_dvd_left m q) (ZMod d)) x = _
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          rw [map_natCast]
        rw [← h1]
        exact hx
      have hdvd : d ∣ x.val := (ZMod.natCast_eq_zero_iff x.val d).mp hcast
      rcases hdvd with ⟨k, hk⟩
      have hbez : (d : ℤ) = (m : ℤ) * Nat.gcdA m q + (q : ℤ) * Nat.gcdB m q :=
        Nat.gcd_eq_gcd_ab m q
      let y : ZMod m := ((Nat.gcdB m q * (k : ℤ)) : ℤ)
      refine ⟨y, ?_⟩
      have hx_eq : x = (((d : ℤ) * (k : ℤ) : ℤ) : ZMod m) := by
        rw [← ZMod.natCast_zmod_val x, hk]
        push_cast
        rfl
      rw [hx_eq, hbez]
      simp only [y, nsmulAddMonoidHom_apply, nsmul_eq_mul]
      push_cast
      rw [ZMod.natCast_self]
      ring
    · rintro _ ⟨y, rfl⟩
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul]
      rcases Nat.gcd_dvd_right m q with ⟨t, ht⟩
      rw [ht, mul_comm, mul_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

/-- For `m >= 1, q >= 1`, `q • ZMod m ≃+ ZMod (m / gcd m q)`. -/
noncomputable def zmodNsmulEquiv {m q : ℕ} (hm : 0 < m) (_hq : 0 < q) :
    nsmulSubgroup (ZMod m) q ≃+ ZMod (m / Nat.gcd m q) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hd_pos : 0 < Nat.gcd m q := Nat.gcd_pos_of_pos_left q hm
  have hm'_pos : 0 < m / Nat.gcd m q := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m q)) hd_pos
  have : NeZero (m / Nat.gcd m q) := ⟨hm'_pos.ne'⟩
  have hdvd_m' : m / Nat.gcd m q ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m q)
  let φ : ZMod m →+ ZMod (m / Nat.gcd m q) :=
    (ZMod.castHom hdvd_m' (ZMod (m / Nat.gcd m q))).toAddMonoidHom
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨(y.val : ZMod m), ?_⟩
    change (ZMod.castHom hdvd_m' (ZMod (m / Nat.gcd m q))) (y.val : ZMod m) = y
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hker : (nsmulAddMonoidHom q : ZMod m →+ ZMod m).ker = φ.ker := by
    ext x
    simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul]
    have h1 : (q : ZMod m) * x = 0 ↔ m ∣ q * x.val := by
      have hx : (q : ZMod m) * x = ((q * x.val : ℕ) : ZMod m) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hx, ZMod.natCast_eq_zero_iff]
    have h2 : φ x = 0 ↔ (m / Nat.gcd m q) ∣ x.val := by
      have hx : φ x = ((x.val : ℕ) : ZMod (m / Nat.gcd m q)) := by
        change (ZMod.castHom hdvd_m' (ZMod (m / Nat.gcd m q))) x = _
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        rw [map_natCast]
      rw [hx, ZMod.natCast_eq_zero_iff]
    rw [h1, h2]
    set v := x.val
    have hm_eq : m = Nat.gcd m q * (m / Nat.gcd m q) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left m q)).symm
    have hq_eq : q = Nat.gcd m q * (q / Nat.gcd m q) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right m q)).symm
    have hcop : Nat.Coprime (m / Nat.gcd m q) (q / Nat.gcd m q) :=
      Nat.coprime_div_gcd_div_gcd hd_pos
    have hdiv_iff :
        Nat.gcd m q * (m / Nat.gcd m q) ∣ Nat.gcd m q * ((q / Nat.gcd m q) * v) ↔
        (m / Nat.gcd m q) ∣ (q / Nat.gcd m q) * v :=
      mul_dvd_mul_iff_left hd_pos.ne'
    have hqmul : q * v = Nat.gcd m q * ((q / Nat.gcd m q) * v) := by
      conv_lhs => rw [hq_eq]
      ring
    have hstep : m ∣ q * v ↔ (m / Nat.gcd m q) ∣ (q / Nat.gcd m q) * v := by
      have hl : m ∣ q * v ↔ Nat.gcd m q * (m / Nat.gcd m q) ∣ Nat.gcd m q * ((q / Nat.gcd m q) * v) := by
        rw [← hm_eq, ← hqmul]
      exact hl.trans hdiv_iff
    rw [hstep]
    constructor
    · intro h
      exact hcop.dvd_of_dvd_mul_left h
    · intro h
      exact dvd_mul_of_dvd_right h _
  exact (QuotientAddGroup.quotientKerEquivRange (nsmulAddMonoidHom q : ZMod m →+ ZMod m)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj))

/-- Coordinatewise quotient isomorphism for `G = Pi i : Fin n, ZMod (m i)`:
`G / (q • G) ≃+ Pi i : Fin n, ZMod (gcd (m i) q)`. -/
noncomputable def piZModQuotNsmulEquiv {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    {q : ℕ} (hq : 0 < q) :
    ((∀ i : Fin n, ZMod (m i)) ⧸ nsmulSubgroup (∀ i : Fin n, ZMod (m i)) q) ≃+
      ∀ i : Fin n, ZMod (Nat.gcd (m i) q) := by
  let ψ : (∀ i : Fin n, ZMod (m i)) →+ (∀ i : Fin n, ZMod (Nat.gcd (m i) q)) :=
    { toFun := fun x i => zmodQuotNsmulEquiv (hm i) hq (QuotientAddGroup.mk (x i))
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hsurj : Function.Surjective ψ := by
    intro y
    have hex : ∀ i, ∃ x : ZMod (m i),
        zmodQuotNsmulEquiv (hm i) hq (QuotientAddGroup.mk x) = y i := by
      intro i
      rcases QuotientAddGroup.mk_surjective ((zmodQuotNsmulEquiv (hm i) hq).symm (y i)) with
        ⟨x, hx⟩
      exact ⟨x, by simp [hx]⟩
    refine ⟨fun i => Classical.choose (hex i), ?_⟩
    ext i
    exact Classical.choose_spec (hex i)
  have hker : ψ.ker = nsmulSubgroup (∀ i : Fin n, ZMod (m i)) q := by
    ext x
    simp only [AddMonoidHom.mem_ker, mem_nsmulSubgroup]
    constructor
    · intro hx
      have hcoord : ∀ i, ∃ y : ZMod (m i), q • y = x i := by
        intro i
        have hi : zmodQuotNsmulEquiv (hm i) hq (QuotientAddGroup.mk (x i)) = 0 := congrFun hx i
        have hq0 : (QuotientAddGroup.mk (x i) : ZMod (m i) ⧸ nsmulSubgroup (ZMod (m i)) q) = 0 :=
          (zmodQuotNsmulEquiv (hm i) hq).injective (by simpa using hi)
        exact (QuotientAddGroup.eq_zero_iff (x i)).mp hq0
      exact ⟨fun i => Classical.choose (hcoord i), funext fun i => Classical.choose_spec (hcoord i)⟩
    · rintro ⟨y, rfl⟩
      ext i
      have hmem : q • y i ∈ nsmulSubgroup (ZMod (m i)) q := ⟨y i, rfl⟩
      have hq0 : (QuotientAddGroup.mk (q • y i) : ZMod (m i) ⧸ nsmulSubgroup (ZMod (m i)) q) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr hmem
      change zmodQuotNsmulEquiv (hm i) hq (QuotientAddGroup.mk (q • y i)) = 0
      rw [hq0, map_zero]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

/-- Coordinatewise subgroup isomorphism for `G = Pi i : Fin n, ZMod (m i)`:
`q • G ≃+ Pi i : Fin n, ZMod (m i / gcd (m i) q)`. -/
noncomputable def piZModNsmulEquiv {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    {q : ℕ} (hq : 0 < q) :
    nsmulSubgroup (∀ i : Fin n, ZMod (m i)) q ≃+
      ∀ i : Fin n, ZMod (m i / Nat.gcd (m i) q) := by
  let e1 : nsmulSubgroup (∀ i : Fin n, ZMod (m i)) q ≃+
      ∀ i : Fin n, nsmulSubgroup (ZMod (m i)) q :=
    { toFun := fun x i => ⟨x.1 i, by
        rcases x.2 with ⟨y, hy⟩
        exact ⟨y i, congrFun hy i⟩⟩
      invFun := fun x => ⟨fun i => (x i).1, by
        refine ⟨fun i => Classical.choose (x i).2, ?_⟩
        ext i
        exact Classical.choose_spec (x i).2⟩
      left_inv := fun x => by ext i; rfl
      right_inv := fun x => by ext i; rfl
      map_add' := fun x y => by ext i; rfl }
  exact e1.trans (AddEquiv.piCongrRight fun i => zmodNsmulEquiv (hm i) hq)

end CoordinateScaling

section CompositeEGZ

/-- **Theorem 1 (composite modulus bound)**:
For every integer `m >= 2` and `n >= 1`,
`s(C_m^n) <= 1 + 2 * (m - 1) * b_{P^+(m)}(n)`. -/
theorem egzConst_fin_zmod_composite_le {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) :
    have : NeZero m := ⟨by omega⟩
    egzConst (Fin n → ZMod m) ≤ 1 + 2 * (m - 1) * bp (largestPrimeFactor m) n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have : NeZero m := ⟨by omega⟩
    by_cases hprime : m.Prime
    · have : Fact m.Prime := ⟨hprime⟩
      rw [largestPrimeFactor_of_prime hprime]
      exact egzConst_fin_zmod_prime_le hn
    · rcases Nat.exists_prime_and_dvd (by omega : m ≠ 1) with ⟨q, hq_prime, hq_dvd⟩
      rcases hq_dvd with ⟨m', hm_eq⟩
      have hm'_ge2 : 2 ≤ m' := by
        by_contra hlt
        have hm'1 : m' = 1 := by
          have : m' ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hm_eq
            omega
          omega
        rw [hm'1, mul_one] at hm_eq
        exact hprime (hm_eq ▸ hq_prime)
      have hm'_lt : m' < m := by
        have hq2 : 2 ≤ q := hq_prime.two_le
        nlinarith
      have : NeZero q := ⟨hq_prime.ne_zero⟩
      have : NeZero m' := ⟨by omega⟩
      have : Fact q.Prime := ⟨hq_prime⟩
      let H := nsmulSubgroup (Fin n → ZMod m) q
      have hgcd : Nat.gcd m q = q := by
        rw [hm_eq, mul_comm, Nat.gcd_comm]
        exact Nat.gcd_mul_left_right m' q
      have hdiv : m / Nat.gcd m q = m' := by
        rw [hgcd, hm_eq, Nat.mul_div_cancel_left _ hq_prime.pos]
      have eQ : ((Fin n → ZMod m) ⧸ H) ≃+ (Fin n → ZMod q) :=
        (piZModQuotNsmulEquiv (fun _ : Fin n => m) (fun _ => by omega) hq_prime.pos).trans
          (AddEquiv.piCongrRight fun _ => (ZMod.ringEquivCongr hgcd).toAddEquiv)
      have eH : H ≃+ (Fin n → ZMod m') :=
        (piZModNsmulEquiv (fun _ : Fin n => m) (fun _ => by omega) hq_prime.pos).trans
          (AddEquiv.piCongrRight fun _ => (ZMod.ringEquivCongr hdiv).toAddEquiv)
      have : Fintype ((Fin n → ZMod m) ⧸ H) := Fintype.ofEquiv _ eQ.symm.toEquiv
      have : Fintype H := Fintype.ofEquiv _ eH.symm.toEquiv
      have hexpG : AddMonoid.exponent (Fin n → ZMod m) = m :=
        addMonoidExponent_fin_zmod hn (by omega)
      have hexpQ : AddMonoid.exponent ((Fin n → ZMod m) ⧸ H) = q := by
        rw [addMonoidExponent_eq_of_addEquiv eQ]
        exact addMonoidExponent_fin_zmod hn hq_prime.pos
      have hexpH : AddMonoid.exponent H = m' := by
        rw [addMonoidExponent_eq_of_addEquiv eH]
        exact addMonoidExponent_fin_zmod hn (by omega)
      have hsub := egzConst_submult H (by rw [hexpG, hexpQ, hexpH, hm_eq])
      rw [egzConst_eq_of_addEquiv eQ, egzConst_eq_of_addEquiv eH, hexpQ] at hsub
      have hq_bound := egzConst_fin_zmod_prime_le (p := q) hn
      have hm'_bound : egzConst (Fin n → ZMod m') ≤ 1 + 2 * (m' - 1) * bp (largestPrimeFactor m') n :=
        ih m' hm'_lt hm'_ge2
      have hq_le_P : q ≤ largestPrimeFactor m :=
        le_largestPrimeFactor hq_prime (hm_eq ▸ dvd_mul_right q m') (by omega)
      have hPm'_le_P : largestPrimeFactor m' ≤ largestPrimeFactor m :=
        largestPrimeFactor_le_of_dvd hm'_ge2 (hm_eq ▸ dvd_mul_left m' q) (by omega)
      have hbp_q : bp q n ≤ bp (largestPrimeFactor m) n :=
        bp_mono_q hq_prime.pos hq_le_P
      have hbp_m' : bp (largestPrimeFactor m') n ≤ bp (largestPrimeFactor m) n :=
        bp_mono_q (largestPrimeFactor_prime hm'_ge2).pos hPm'_le_P
      have hcomb : egzConst (Fin n → ZMod m) - 1 ≤ 2 * (m - 1) * bp (largestPrimeFactor m) n := by
        calc
          egzConst (Fin n → ZMod m) - 1
              ≤ (egzConst (Fin n → ZMod q) - 1) + q * (egzConst (Fin n → ZMod m') - 1) := hsub
          _ ≤ 2 * (q - 1) * bp q n + q * (2 * (m' - 1) * bp (largestPrimeFactor m') n) := by
            have h1 : egzConst (Fin n → ZMod q) - 1 ≤ 2 * (q - 1) * bp q n := by omega
            have h2 : egzConst (Fin n → ZMod m') - 1 ≤ 2 * (m' - 1) * bp (largestPrimeFactor m') n := by
              omega
            exact Nat.add_le_add h1 (Nat.mul_le_mul_left q h2)
          _ ≤ 2 * (q - 1) * bp (largestPrimeFactor m) n +
              q * (2 * (m' - 1) * bp (largestPrimeFactor m) n) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hbp_q)
              (Nat.mul_le_mul_left q (Nat.mul_le_mul_left _ hbp_m'))
          _ = 2 * (m - 1) * bp (largestPrimeFactor m) n := by
            have hq1 : 1 ≤ q := hq_prime.one_lt.le
            have hlin : (q - 1) + q * (m' - 1) = m - 1 := by
              zify [hq1, show 1 ≤ m' by omega, show 1 ≤ m by omega]
              have hmZ : (m : ℤ) = (q : ℤ) * (m' : ℤ) := by exact_mod_cast hm_eq
              nlinarith
            calc
              2 * (q - 1) * bp (largestPrimeFactor m) n +
                  q * (2 * (m' - 1) * bp (largestPrimeFactor m) n)
                  = 2 * ((q - 1) + q * (m' - 1)) * bp (largestPrimeFactor m) n := by ring
              _ = 2 * (m - 1) * bp (largestPrimeFactor m) n := by rw [hlin]
      omega

end CompositeEGZ

section HanZhangCrossover

private lemma MCount_succ_self (n d : ℕ) :
    MCount (d + 1) n d = (d + n).choose n := by
  induction n generalizing d with
  | zero =>
    unfold MCount boxCount
    have heq : (redExpBox (fun _ : Fin 0 => d + 1)).filter (fun α => expDeg α ≤ d) = {Fin.elim0} := by
      refine Finset.ext fun α => ?_
      rw [Finset.mem_filter, mem_redExpBox, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; exact ⟨fun i => Fin.elim0 i, by simp [expDeg]⟩
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | succ n ihn =>
    induction d with
    | zero =>
      unfold MCount
      rw [boxCount_zero (fun _ => Nat.zero_lt_one)]
      simp
    | succ d ihd =>
      let S := (redExpBox (fun _ : Fin (n + 1) => d + 2)).filter (fun α => expDeg α ≤ d + 1)
      let S0 := S.filter (fun α => α (Fin.last n) = 0)
      let S1 := S.filter (fun α => ¬ α (Fin.last n) = 0)
      have hpart : S0.card + S1.card = S.card :=
        Finset.card_filter_add_card_filter_not (s := S) (p := fun α => α (Fin.last n) = 0)
      have hS0 : S0.card = MCount (d + 2) n (d + 1) := by
        unfold MCount boxCount
        let f : (Fin n → ℕ) → (Fin (n + 1) → ℕ) := fun β => Fin.snoc β 0
        have hinj : Function.Injective f := by
          intro β₁ β₂ h
          ext i
          have := congrFun h i.castSucc
          simpa [f] using this
        have heq : S0 = ((redExpBox (fun _ : Fin n => d + 2)).filter (fun β => expDeg β ≤ d + 1)).image f := by
          refine Finset.ext fun α => ?_
          simp only [S0, S, Finset.mem_filter, mem_redExpBox, Finset.mem_image]
          constructor
          · rintro ⟨⟨hαbox, hαdeg⟩, hlast⟩
            refine ⟨fun i : Fin n => α i.castSucc, ⟨fun i => hαbox i.castSucc, ?_⟩, ?_⟩
            · have : expDeg α = expDeg (fun i : Fin n => α i.castSucc) + α (Fin.last n) := by
                unfold expDeg; exact Fin.sum_univ_castSucc α
              omega
            · ext j
              refine Fin.lastCases ?_ ?_ j
              · simp [f, hlast]
              · intro i; simp [f]
          · rintro ⟨β, ⟨hβbox, hβdeg⟩, rfl⟩
            refine ⟨⟨?_, ?_⟩, by simp [f]⟩
            · intro j
              refine Fin.lastCases ?_ ?_ j
              · simp [f]
              · intro i; simpa [f] using hβbox i
            · unfold expDeg f
              rw [Fin.sum_univ_castSucc]
              simpa [expDeg] using hβdeg
        rw [heq, Finset.card_image_of_injective _ hinj]
      have hS1 : S1.card = MCount (d + 1) (n + 1) d := by
        unfold MCount boxCount
        let g : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) :=
          fun β j => if j = Fin.last n then β j + 1 else β j
        have hinj : Function.Injective g := by
          intro β₁ β₂ h
          ext j
          have hj := congrFun h j
          dsimp only [g] at hj
          split_ifs at hj <;> omega
        have heq : S1 = ((redExpBox (fun _ : Fin (n + 1) => d + 1)).filter (fun β => expDeg β ≤ d)).image g := by
          refine Finset.ext fun α => ?_
          simp only [S1, S, Finset.mem_filter, mem_redExpBox, Finset.mem_image]
          constructor
          · rintro ⟨⟨hαbox, hαdeg⟩, hlast⟩
            let β : Fin (n + 1) → ℕ := fun j => if j = Fin.last n then α j - 1 else α j
            refine ⟨β, ⟨?_, ?_⟩, ?_⟩
            · intro j
              dsimp only [β]
              split_ifs with hjl
              · subst hjl
                have hjle : α (Fin.last n) ≤ expDeg α :=
                  Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                omega
              · have hsum_split : α j + α (Fin.last n) ≤ expDeg α := by
                  unfold expDeg
                  have hpair : ({j, Fin.last n} : Finset (Fin (n + 1))) ⊆ Finset.univ :=
                    Finset.subset_univ _
                  have := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hpair (fun _ _ _ => Nat.zero_le _)
                  rwa [Finset.sum_pair hjl] at this
                omega
            · have hdeg_eq : expDeg β + 1 = expDeg α := by
                unfold expDeg β
                rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
                have hcast : ∑ i : Fin n, (if i.castSucc = Fin.last n then α i.castSucc - 1 else α i.castSucc) =
                    ∑ i : Fin n, α i.castSucc := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp [Fin.castSucc_ne_last]
                rw [hcast]
                simp only [↓reduceIte]
                omega
              omega
            · ext j
              dsimp only [g, β]
              split_ifs with hjl
              · subst hjl; omega
              · rfl
          · rintro ⟨β, ⟨hβbox, hβdeg⟩, rfl⟩
            have hdeg_eq : expDeg (g β) = expDeg β + 1 := by
              unfold expDeg g
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              have hcast : ∑ i : Fin n, (if i.castSucc = Fin.last n then β i.castSucc + 1 else β i.castSucc) =
                  ∑ i : Fin n, β i.castSucc := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [Fin.castSucc_ne_last]
              rw [hcast]
              simp only [↓reduceIte]
              omega
            refine ⟨⟨?_, by omega⟩, by simp [g]⟩
            intro j
            dsimp only [g]
            have := hβbox j
            split_ifs <;> omega
        rw [heq, Finset.card_image_of_injective _ hinj]
      change S.card = (d + 1 + (n + 1)).choose (n + 1)
      rw [← hpart, hS0, hS1, ihn (d + 1), ihd]
      have heq1 : d + 1 + (n + 1) = (d + n + 1) + 1 := by omega
      have heq2 : d + 1 + n = d + n + 1 := by omega
      have heq3 : d + (n + 1) = d + n + 1 := by omega
      rw [heq1, heq2, heq3]
      exact (Nat.choose_succ_succ (d + n + 1) n).symm

/-- Stars and bars: when the box bound `q > d` is inactive, `M_q(n, d) = choose (d + n) n`. -/
theorem MCount_eq_choose_of_lt {q n d : ℕ} (hdq : d < q) :
    MCount q n d = (d + n).choose n := by
  have htrunc : MCount q n d = MCount (d + 1) n d := by
    unfold MCount boxCount
    congr 1
    refine Finset.ext fun α => ?_
    simp only [Finset.mem_filter, mem_redExpBox]
    constructor
    · rintro ⟨_, hdeg⟩
      refine ⟨fun i => ?_, hdeg⟩
      have hi : α i ≤ expDeg α :=
        Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · rintro ⟨hbox, hdeg⟩
      exact ⟨fun i => (hbox i).trans_le hdq, hdeg⟩
  rw [htrunc, MCount_succ_self]

lemma two_mul_choose_pred_eq_centralBinom {n : ℕ} (hn : 1 ≤ n) :
    2 * (2 * n - 1).choose n = (2 * n).choose n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  change 2 * (2 * (k + 1) - 1).choose (k + 1) = (2 * (k + 1)).choose (k + 1)
  rw [h2]
  conv_rhs => rw [h1, Nat.choose_succ_succ]
  have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
    congr 1
    omega
  rw [hsym]
  ring

/-- **Theorem 1 (Han-Zhang crossover, equality regime)**:
For `P >= 2` and `1 <= n <= P`, `2 * b_P(n) = choose (2n) n`. -/
theorem two_mul_bp_eq_centralBinom {P n : ℕ} (hP : 2 ≤ P) (hn : 1 ≤ n) (hnP : n ≤ P) :
    2 * bp P n = (2 * n).choose n := by
  have hDp : Dp P n = n - 1 := by
    unfold Dp
    have hsplit : n * (P - 1) = P * (n - 1) + (P - n) := by
      zify [hn, show 1 ≤ P by omega, hnP]
      ring
    rw [hsplit, Nat.mul_add_div (by omega : 0 < P), Nat.div_eq_of_lt (by omega : P - n < P), add_zero]
  unfold bp
  rw [hDp, MCount_eq_choose_of_lt (by omega : n - 1 < P)]
  have hsum : n - 1 + n = 2 * n - 1 := by omega
  rw [hsum]
  exact two_mul_choose_pred_eq_centralBinom hn

/-- **Theorem 1 (Han-Zhang crossover, strict improvement regime)**:
For `P >= 2` and `n > P`,
`2 * b_P(n) <= 2 * choose (2n - 2) n < choose (2n - 1) n < choose (2n) n`. -/
theorem two_mul_bp_lt_han_zhang {P n : ℕ} (hP : 2 ≤ P) (hPn : P < n) :
    2 * bp P n ≤ 2 * (2 * n - 2).choose n ∧
      2 * (2 * n - 2).choose n < (2 * n - 1).choose n ∧
      (2 * n - 1).choose n < (2 * n).choose n := by
  have hn3 : 3 ≤ n := by omega
  have hDp_le : Dp P n ≤ n - 2 := by
    unfold Dp
    have hlt : n * (P - 1) < (n - 1) * P := by
      zify [show 1 ≤ P by omega, show 1 ≤ n by omega]
      nlinarith
    have hdiv_lt : n * (P - 1) / P < n - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    omega
  have hbp_le : bp P n ≤ (2 * n - 2).choose n := by
    unfold bp
    calc
      MCount P n (Dp P n) ≤ MCount P n (n - 2) := MCount_mono_D hDp_le
      _ ≤ MCount (max P (n - 1)) n (n - 2) := MCount_mono_q (le_max_left _ _)
      _ = (n - 2 + n).choose n := MCount_eq_choose_of_lt (by omega)
      _ = (2 * n - 2).choose n := by congr 1; omega
  have hpos_mid : 0 < (2 * n - 1).choose n := Nat.choose_pos (by omega)
  have hrel : (2 * n - 1) * (2 * n - 2).choose n = (n - 1) * (2 * n - 1).choose n := by
    have hsym1 : (2 * n - 2).choose n = (2 * n - 2).choose (n - 2) := by
      rw [← Nat.choose_symm (by omega : n ≤ 2 * n - 2)]
      congr 1; omega
    have hsym2 : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
      rw [← Nat.choose_symm (by omega : n ≤ 2 * n - 1)]
      congr 1; omega
    rw [hsym1, hsym2]
    have hsucc1 : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    have hsucc2 : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [hsucc1]
    conv_rhs => rw [hsucc1, hsucc2]
    rw [Nat.add_one_mul_choose_eq (2 * n - 2) (n - 2), mul_comm]
  have hlt1 : 2 * (2 * n - 2).choose n < (2 * n - 1).choose n := by
    have hmul : (2 * n - 1) * (2 * (2 * n - 2).choose n) < (2 * n - 1) * (2 * n - 1).choose n := by
      calc
        (2 * n - 1) * (2 * (2 * n - 2).choose n)
            = 2 * ((2 * n - 1) * (2 * n - 2).choose n) := by ring
        _ = (2 * (n - 1)) * (2 * n - 1).choose n := by rw [hrel]; ring
        _ < (2 * n - 1) * (2 * n - 1).choose n :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos_mid
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hlt2 : (2 * n - 1).choose n < (2 * n).choose n := by
    rw [← two_mul_choose_pred_eq_centralBinom (by omega : 1 ≤ n)]
    omega
  exact ⟨Nat.mul_le_mul_left 2 hbp_le, hlt1, hlt2⟩

end HanZhangCrossover

end EGZBelow4
