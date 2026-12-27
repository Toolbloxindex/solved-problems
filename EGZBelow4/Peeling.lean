module

public import EGZBelow4.GroupRing
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace EGZBelow4

open Finset

/-!
# Nested Basis Peeling and Unequal-Subspace Extraction Engine

This module proves:
- **Theorem 2(a) (`unequal_subspace_extraction`)**: General unequal error-space extraction in
  `F_p[G]` for any `Q = p^k` and `2Q - 2` subspaces `I_1, ..., I_{2Q - 2}` whose `Q`-fold
  products vanish.
- **Mixed `p`-group EGZ and `Q_0`-length bounds**:
  `s_{Q_0}(G) <= 1 + 2(Q_0 - 1) B(floor(S / Q_0))` for any `p`-power `Q_0` divisible by `exp(G)`,
  specializing to `s(G) <= 1 + 2(Q - 1) B(floor(S / Q))` and `s(F_p^n) <= 1 + 2(p - 1) b_p(n)`.
- **Immediate prime-field corollaries of Theorem 1**:
  `g(F_p^n) - 1 <= 2(p - 1) b_p(n)` and `w(F_p^n) <= 2 b_p(n)`.
-/

section BasisPeeling

/-- From any finite subset `rem` of indices and vectors `v : Fin N -> V`, we can peel a block
`B ⊆ rem` of size at most `finrank(span (range v))` spanning all `{v i | i ∈ rem}`. -/
lemma exists_basis_block {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : ℕ} (v : Fin N → V) (rem : Finset (Fin N)) :
    ∃ B : Finset (Fin N),
      B ⊆ rem ∧
      B.card ≤ Module.finrank F (Submodule.span F (Set.range v)) ∧
      ∀ i ∈ rem, v i ∈ Submodule.span F (v '' (B : Set (Fin N))) := by
  classical
  rcases exists_linearIndependent F (v '' (rem : Set (Fin N))) with ⟨s, hs_sub, hs_span, hs_li⟩
  have hs_fin : s.Finite := ((rem.finite_toSet).image v).subset hs_sub
  let sFin : Finset V := hs_fin.toFinset
  have hpick : ∀ x : V, x ∈ sFin → ∃ i ∈ rem, v i = x := by
    intro x hx
    have hxs : x ∈ s := hs_fin.mem_toFinset.mp hx
    rcases hs_sub hxs with ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  let pick : sFin → Fin N := fun x => Classical.choose (hpick x.1 x.2)
  have hpick_mem : ∀ x : sFin, pick x ∈ rem := fun x => (Classical.choose_spec (hpick x.1 x.2)).1
  have hpick_val : ∀ x : sFin, v (pick x) = x.1 := fun x => (Classical.choose_spec (hpick x.1 x.2)).2
  let B : Finset (Fin N) := sFin.attach.image pick
  have hB_sub : B ⊆ rem := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
    exact hpick_mem x
  have hvB_eq : v '' (B : Set (Fin N)) = s := by
    ext y
    simp only [B, Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hpick_val ⟨x, hx⟩]
      exact hs_fin.mem_toFinset.mp hx
    · intro hy
      have hy' : y ∈ sFin := hs_fin.mem_toFinset.mpr hy
      exact ⟨pick ⟨y, hy'⟩, ⟨y, hy', rfl⟩, hpick_val ⟨y, hy'⟩⟩
  have hB_card : B.card ≤ Module.finrank F (Submodule.span F (Set.range v)) := by
    have h1 : B.card ≤ sFin.card := by
      calc
        B.card = (sFin.attach.image pick).card := rfl
        _ ≤ sFin.attach.card := Finset.card_image_le
        _ = sFin.card := Finset.card_attach
    have h2 : sFin.card = Module.finrank F (Submodule.span F s) := by
      have : Fintype s := hs_fin.fintype
      have hcard : sFin.card = Fintype.card s := by
        simp [sFin, Set.toFinset_card]
      rw [hcard]
      have hfr := finrank_span_eq_card hs_li
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at hfr
      exact hfr.symm
    have h3 : Module.finrank F (Submodule.span F s) ≤
        Module.finrank F (Submodule.span F (Set.range v)) := by
      apply Submodule.finrank_mono
      rw [hs_span]
      exact Submodule.span_mono (Set.image_subset_range v _)
    omega
  refine ⟨B, hB_sub, hB_card, ?_⟩
  intro i hi
  rw [hvB_eq, hs_span]
  exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- Iterative peeling of `m` pairwise disjoint blocks for possibly unequal subspaces `I_0, ..., I_{m-1}`. -/
lemma peel_disjoint_blocks {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    [FiniteDimensional F R] {N K : ℕ} (Y : Fin N → R)
    (I : Fin K → Submodule F R) (b : Fin K → ℕ)
    (hb : ∀ j, Module.finrank F
      (Submodule.span F (Set.range fun i : Fin N => Submodule.Quotient.mk (p := I j) (Y i))) ≤ b j) :
    ∀ m (hm : m ≤ K),
      ∃ (B : Fin m → Finset (Fin N)) (rem : Finset (Fin N)),
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
        (∀ j, Disjoint (B j) rem) ∧
        (∀ j, ∀ i ∈ rem,
          Submodule.Quotient.mk (p := I (Fin.castLE hm j)) (Y i) ∈
            Submodule.span F
              ((fun idx => Submodule.Quotient.mk (p := I (Fin.castLE hm j)) (Y idx)) ''
                (B j : Set (Fin N)))) ∧
        N ≤ rem.card + ∑ j : Fin m, b (Fin.castLE hm j) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨Fin.elim0, Finset.univ, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j, by simp⟩
  | succ m ih =>
    intro hm
    have hm' : m ≤ K := Nat.le_of_succ_le hm
    rcases ih hm' with ⟨B0, rem0, hdisj0, hrem0, hspan0, hcard0⟩
    let jLast : Fin K := ⟨m, hm⟩
    let vLast : Fin N → R ⧸ I jLast := fun i => Submodule.Quotient.mk (p := I jLast) (Y i)
    rcases exists_basis_block (F := F) vLast rem0 with ⟨Blast, hBlast_sub, hBlast_card, hBlast_span⟩
    have hBlast_le : Blast.card ≤ b jLast := hBlast_card.trans (hb jLast)
    let rem1 : Finset (Fin N) := rem0 \ Blast
    let B1 : Fin (m + 1) → Finset (Fin N) := Fin.snoc B0 Blast
    have hrem1_sub : rem1 ⊆ rem0 := Finset.sdiff_subset
    refine ⟨B1, rem1, ?_, ?_, ?_, ?_⟩
    · intro j₁ j₂ hne
      revert hne
      refine Fin.lastCases ?_ ?_ j₁
      · refine Fin.lastCases ?_ ?_ j₂
        · intro hne; exact (hne rfl).elim
        · intro k _
          simp only [B1, Fin.snoc_last, Fin.snoc_castSucc]
          exact (hrem0 k).symm.mono_left hBlast_sub
      · intro k₁
        refine Fin.lastCases ?_ ?_ j₂
        · intro _
          simp only [B1, Fin.snoc_last, Fin.snoc_castSucc]
          exact (hrem0 k₁).mono_right hBlast_sub
        · intro k₂ hne
          simp only [B1, Fin.snoc_castSucc]
          exact hdisj0 k₁ k₂ (fun h => hne (congrArg Fin.castSucc h))
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [B1, Fin.snoc_last, rem1]
        exact Finset.disjoint_sdiff
      · intro k
        simp only [B1, Fin.snoc_castSucc]
        exact (hrem0 k).mono_right hrem1_sub
    · intro j i hi
      refine Fin.lastCases ?_ ?_ j
      · simp only [B1, Fin.snoc_last]
        exact hBlast_span i (hrem1_sub hi)
      · intro k
        simp only [B1, Fin.snoc_castSucc]
        exact hspan0 k i (hrem1_sub hi)
    · have hrem_eq : rem1.card + Blast.card = rem0.card :=
        Finset.card_sdiff_add_card_eq_card hBlast_sub
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ k : Fin m, Fin.castLE hm (Fin.castSucc k) = Fin.castLE hm' k := fun _ => rfl
      have hlast : Fin.castLE hm (Fin.last m) = jLast := rfl
      simp_rw [hcast, hlast]
      omega

end BasisPeeling

section SupportExtraction

lemma coeff_finset_sum_apply {p : ℕ} {G ι : Type*} [AddCommGroup G]
    (s : Finset ι) (f : ι → GroupRing p G) (t : G) :
    (∑ i ∈ s, f i).coeff t = ∑ i ∈ s, (f i).coeff t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp

/-- If a product of elements of `F_p[G]` has nonzero coefficient at `0 : G`, then there is a
choice of one group element from each factor's support summing to `0`. -/
lemma exists_support_sum_zero_of_prod_coeff_zero_ne {p : ℕ} {G ι : Type*} [AddCommGroup G]
    (s : Finset ι) (f : ι → GroupRing p G)
    (hne : (∏ j ∈ s, f j).coeff 0 ≠ 0) :
    ∃ g : ι → G, (∀ j ∈ s, g j ∈ (f j).coeff.support) ∧ ∑ j ∈ s, g j = 0 := by
  classical
  suffices hgen : ∀ (s : Finset ι) (t : G),
      (∏ j ∈ s, f j).coeff t ≠ 0 →
      ∃ g : ι → G, (∀ j ∈ s, g j ∈ (f j).coeff.support) ∧ ∑ j ∈ s, g j = t by
    exact hgen s 0 hne
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro t ht
    simp only [Finset.prod_empty] at ht
    have ht0 : t = 0 := by
      by_contra hne0
      apply ht
      change (AddMonoidAlgebra.single (0 : G) (1 : ZMod p)).coeff t = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hne0)]
    exact ⟨fun _ => 0, fun j hj => (Finset.notMem_empty j hj).elim, by simp [ht0]⟩
  | @insert a s ha ih =>
    intro t ht
    rw [Finset.prod_insert ha] at ht
    have hexp : f a * ∏ j ∈ s, f j =
        ∑ x ∈ (f a).coeff.support, (f a).coeff x • (Xbasis x * ∏ j ∈ s, f j) := by
      conv_lhs => rw [eq_sum_Xbasis (f a)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by rw [smul_mul_assoc]
    rw [hexp, coeff_finset_sum_apply] at ht
    rcases Finset.exists_ne_zero_of_sum_ne_zero ht with ⟨x, hxsupp, hxne⟩
    have hprod_ne : (Xbasis x * ∏ j ∈ s, f j).coeff t ≠ 0 := by
      have : ((f a).coeff x • (Xbasis x * ∏ j ∈ s, f j)).coeff t =
          (f a).coeff x * (Xbasis x * ∏ j ∈ s, f j).coeff t := by simp
      rw [this] at hxne
      exact right_ne_zero_of_mul hxne
    have hshift : (Xbasis x * ∏ j ∈ s, f j).coeff t = (∏ j ∈ s, f j).coeff (t - x) := by
      unfold Xbasis
      rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := t - x)]
      · simp
      · intro m' _
        constructor
        · intro h; rw [← h, add_sub_cancel_left]
        · intro h; rw [h, add_sub_cancel]
    rw [hshift] at hprod_ne
    rcases ih (t - x) hprod_ne with ⟨g0, hg0_supp, hg0_sum⟩
    refine ⟨Function.update g0 a x, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa using hxsupp
      · have hja : j ≠ a := fun h => ha (h ▸ hjs)
        simpa [Function.update_of_ne hja] using hg0_supp j hjs
    · rw [Finset.sum_insert ha, Function.update_self]
      have hcongr : ∑ j ∈ s, Function.update g0 a x j = ∑ j ∈ s, g0 j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        exact Function.update_of_ne hja x g0
      rw [hcongr, hg0_sum, add_sub_cancel]

/-- If a product of linear combinations `F_j = sum_{i in B_j} lam_j i • Y i` has nonzero
coefficient at `0`, then there is a choice `c j in B_j` with `(prod_j Y (c j)).coeff 0 != 0`. -/
lemma exists_choice_of_prod_sum_coeff_zero_ne {p : ℕ} {G ι α : Type*} [AddCommGroup G]
    [Nonempty α] (s : Finset ι) (B : ι → Finset α) (lam : ι → α → ZMod p)
    (Y : α → GroupRing p G)
    (hne : (∏ j ∈ s, ∑ i ∈ B j, lam j i • Y i).coeff 0 ≠ 0) :
    ∃ c : ι → α, (∀ j ∈ s, c j ∈ B j) ∧ (∏ j ∈ s, Y (c j)).coeff 0 ≠ 0 := by
  classical
  suffices hgen : ∀ (s : Finset ι) (rest : GroupRing p G),
      ((∏ j ∈ s, ∑ i ∈ B j, lam j i • Y i) * rest).coeff 0 ≠ 0 →
      ∃ c : ι → α, (∀ j ∈ s, c j ∈ B j) ∧ ((∏ j ∈ s, Y (c j)) * rest).coeff 0 ≠ 0 by
    rcases hgen s 1 (by simpa using hne) with ⟨c, hcB, hcne⟩
    exact ⟨c, hcB, by simpa using hcne⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro rest hrest
    exact ⟨fun _ => Classical.arbitrary α, fun j hj => (Finset.notMem_empty j hj).elim, hrest⟩
  | @insert a s ha ih =>
    intro rest hrest
    rw [Finset.prod_insert ha, mul_assoc] at hrest
    have hsum : (∑ i ∈ B a, lam a i • Y i) * ((∏ j ∈ s, ∑ i ∈ B j, lam j i • Y i) * rest) =
        ∑ i ∈ B a, lam a i • (Y i * ((∏ j ∈ s, ∑ j' ∈ B j, lam j j' • Y j') * rest)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc]
    rw [hsum, coeff_finset_sum_apply] at hrest
    rcases Finset.exists_ne_zero_of_sum_ne_zero hrest with ⟨i0, hi0B, hi0ne⟩
    have hprod_ne : ((∏ j ∈ s, ∑ j' ∈ B j, lam j j' • Y j') * (Y i0 * rest)).coeff 0 ≠ 0 := by
      have hsm : (lam a i0 • (Y i0 * ((∏ j ∈ s, ∑ j' ∈ B j, lam j j' • Y j') * rest))).coeff 0 =
          lam a i0 * (Y i0 * ((∏ j ∈ s, ∑ j' ∈ B j, lam j j' • Y j') * rest)).coeff 0 := by simp
      rw [hsm] at hi0ne
      have hcomm : (∏ j ∈ s, ∑ j' ∈ B j, lam j j' • Y j') * (Y i0 * rest) =
          Y i0 * ((∏ j ∈ s, ∑ j' ∈ B j, lam j j' • Y j') * rest) := by ring
      rw [hcomm]
      exact right_ne_zero_of_mul hi0ne
    rcases ih (Y i0 * rest) hprod_ne with ⟨c0, hc0B, hc0ne⟩
    refine ⟨Function.update c0 a i0, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa using hi0B
      · have hja : j ≠ a := fun h => ha (h ▸ hjs)
        simpa [Function.update_of_ne hja] using hc0B j hjs
    · rw [Finset.prod_insert ha, Function.update_self]
      have hcongr : ∏ j ∈ s, Y (Function.update c0 a i0 j) = ∏ j ∈ s, Y (c0 j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        rw [Function.update_of_ne hja]
      rw [hcongr]
      have hcomm : Y i0 * (∏ j ∈ s, Y (c0 j)) * rest = (∏ j ∈ s, Y (c0 j)) * (Y i0 * rest) := by
        ring
      rw [hcomm]
      exact hc0ne

end SupportExtraction

section UnequalSubspaceEngine

/-- **Theorem 2(a) (`thm:flex`(a))**: General unequal error-space extraction engine in `F_p[G]`.
If `Q = p^k`, each `Y_i in F_p[G]` has augmentation `1` and `Q`-torsion support, and
`I_1, ..., I_{2Q - 2}` are subspaces whose `Q`-fold products vanish with
`dim span{Y_i mod I_j} <= b_j`, then any sequence of length `N >= 1 + sum_j b_j` admits
a `Q`-subset of positions with a permitted zero-sum selection from the supports of `Y_i`. -/
theorem unequal_subspace_extraction {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    [Fintype G] {k N : ℕ} (Y : Fin N → GroupRing p G)
    (haug : ∀ i, augHom p G (Y i) = 1)
    (htors : ∀ i, ∀ g ∈ (Y i).coeff.support, (p ^ k) • g = 0)
    (I : Fin (2 * p ^ k - 2) → Submodule (ZMod p) (GroupRing p G))
    (hprod : ∀ E : Finset (Fin (2 * p ^ k - 2)), E.card = p ^ k →
      ∀ y : Fin (2 * p ^ k - 2) → GroupRing p G,
        (∀ j ∈ E, y j ∈ I j) → ∏ j ∈ E, y j = 0)
    (b : Fin (2 * p ^ k - 2) → ℕ)
    (hb : ∀ j, Module.finrank (ZMod p)
      (Submodule.span (ZMod p)
        (Set.range fun i : Fin N => Submodule.Quotient.mk (p := I j) (Y i))) ≤ b j)
    (hN : 1 + ∑ j : Fin (2 * p ^ k - 2), b j ≤ N) :
    ∃ (S : Finset (Fin N)) (g : Fin N → G),
      S.card = p ^ k ∧ (∀ i ∈ S, g i ∈ (Y i).coeff.support) ∧ ∑ i ∈ S, g i = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hQ : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hNpos : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have : FiniteDimensional (ZMod p) (GroupRing p G) :=
    Module.Finite.of_basis (Xbasis_basis p G)
  rcases peel_disjoint_blocks Y I b hb (2 * p ^ k - 2) le_rfl with
    ⟨B, rem, hB_disj, hB_rem, hB_span, hrem_card⟩
  have hrem_pos : 0 < rem.card := by
    have hsum_eq : ∑ j : Fin (2 * p ^ k - 2), b (Fin.castLE le_rfl j) =
        ∑ j : Fin (2 * p ^ k - 2), b j := rfl
    omega
  rcases Finset.card_pos.mp hrem_pos with ⟨iStar, hiStar_rem⟩
  let u : GroupRing p G := Y iStar
  have hex_lam : ∀ j : Fin (2 * p ^ k - 2),
      ∃ lam : Fin N → ZMod p,
        (∑ i ∈ B j, lam i • Y i) - u ∈ I j := by
    intro j
    have hmem := hB_span j iStar hiStar_rem
    have hcast : Fin.castLE le_rfl j = j := rfl
    rw [hcast] at hmem
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    rcases hmem with ⟨l, hl_supp, hl_eq⟩
    refine ⟨fun i => l i, ?_⟩
    have hl_sub : l.support ⊆ B j := by
      intro i hi
      exact Finset.mem_coe.mp (hl_supp (Finset.mem_coe.mpr hi))
    have hmk_eq : (I j).mkQ (∑ i ∈ B j, l i • Y i) = (I j).mkQ u := by
      rw [map_sum]
      simp_rw [map_smul]
      change ∑ i ∈ B j, l i • Submodule.Quotient.mk (p := I j) (Y i) =
        Submodule.Quotient.mk (p := I j) (Y iStar)
      rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      exact (Finset.sum_subset hl_sub (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul])).symm
    exact (Submodule.Quotient.eq (I j)).mp hmk_eq
  let lam0 : Fin (2 * p ^ k - 2) → Fin N → ZMod p := fun j => Classical.choose (hex_lam j)
  have hlam0_spec : ∀ j : Fin (2 * p ^ k - 2),
      (∑ i ∈ B j, lam0 j i • Y i) - u ∈ I j := fun j => Classical.choose_spec (hex_lam j)
  have hM_eq : (2 * p ^ k - 2) + 1 = 2 * p ^ k - 1 := by omega
  let eM : Fin (2 * p ^ k - 1) ≃ Fin ((2 * p ^ k - 2) + 1) := finCongr hM_eq.symm
  let blocks : Fin (2 * p ^ k - 1) → Finset (Fin N) := fun j =>
    Fin.lastCases {iStar} B (eM j)
  let lam : Fin (2 * p ^ k - 1) → Fin N → ZMod p := fun j =>
    Fin.lastCases (fun _ => 1) lam0 (eM j)
  let F : Fin (2 * p ^ k - 1) → GroupRing p G := fun j =>
    ∑ i ∈ blocks j, lam j i • Y i
  let y : Fin (2 * p ^ k - 1) → GroupRing p G := fun j => F j - u
  have hblocks_disj : ∀ j₁ j₂ : Fin (2 * p ^ k - 1), j₁ ≠ j₂ → Disjoint (blocks j₁) (blocks j₂) := by
    intro j₁ j₂ hne
    have hne' : eM j₁ ≠ eM j₂ := fun h => hne (eM.injective h)
    dsimp only [blocks]
    generalize eM j₁ = a₁ at hne' ⊢
    generalize eM j₂ = a₂ at hne' ⊢
    revert hne'
    refine Fin.lastCases ?_ ?_ a₁
    · refine Fin.lastCases ?_ ?_ a₂
      · intro h; exact (h rfl).elim
      · intro k₂ _
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [Finset.disjoint_singleton_left]
        exact Finset.disjoint_right.mp (hB_rem k₂) hiStar_rem
    · intro k₁
      refine Fin.lastCases ?_ ?_ a₂
      · intro _
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [Finset.disjoint_singleton_right]
        exact Finset.disjoint_right.mp (hB_rem k₁) hiStar_rem
      · intro k₂ hne'
        simp only [Fin.lastCases_castSucc]
        exact hB_disj k₁ k₂ (fun h => hne' (congrArg Fin.castSucc h))
  have hF_eq : ∀ j, F j = u + y j := fun j => by
    dsimp only [y]
    abel
  have heSymm_y : elemSymm (p ^ k) y = 0 := by
    unfold elemSymm
    refine Finset.sum_eq_zero fun E hE => ?_
    have hEcard : E.card = p ^ k := (Finset.mem_powersetCard.mp hE).2
    let jLast : Fin (2 * p ^ k - 1) := eM.symm (Fin.last (2 * p ^ k - 2))
    by_cases hlast : jLast ∈ E
    · have hylast : y jLast = 0 := by
        dsimp only [y, F, blocks, lam, jLast]
        simp [u]
      exact Finset.prod_eq_zero hlast hylast
    · have hcast_ex : ∀ j ∈ E, ∃ j' : Fin (2 * p ^ k - 2), eM j = Fin.castSucc j' := by
        intro j hj
        have hne : eM j ≠ Fin.last (2 * p ^ k - 2) := by
          intro h
          apply hlast
          have : j = jLast := eM.injective (by simp [jLast, h])
          exact this ▸ hj
        exact ⟨⟨(eM j).1, by
            have := (eM j).isLt
            have : (eM j).1 ≠ 2 * p ^ k - 2 := fun h => hne (Fin.ext h)
            omega⟩,
          Fin.ext rfl⟩
      let toPrev : Fin (2 * p ^ k - 1) → Fin (2 * p ^ k - 2) := fun j =>
        if hj : j ∈ E then Classical.choose (hcast_ex j hj) else ⟨0, by
          have : 0 < 2 * p ^ k - 2 := by
            by_contra h0
            have hQ1 : p ^ k = 1 := by omega
            have hEsub : E ⊆ {jLast} := by
              intro x _
              rw [Finset.mem_singleton]
              apply Fin.ext
              have := x.isLt
              have := jLast.isLt
              omega
            have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
            rcases hEne with ⟨x, hx⟩
            exact hlast ((Finset.mem_singleton.mp (hEsub hx)) ▸ hx)
          exact this⟩
      have htoPrev_eq : ∀ j (hj : j ∈ E), eM j = Fin.castSucc (toPrev j) := by
        intro j hj
        simp only [toPrev, dite_eq_left hj]
        exact Classical.choose_spec (hcast_ex j hj)
      have htoPrev_inj : Set.InjOn toPrev E := by
        intro j₁ hj₁ j₂ hj₂ hEq
        apply eM.injective
        rw [htoPrev_eq j₁ hj₁, htoPrev_eq j₂ hj₂, hEq]
      let E' : Finset (Fin (2 * p ^ k - 2)) := E.image toPrev
      have hE'card : E'.card = p ^ k := by
        rw [Finset.card_image_of_injOn htoPrev_inj, hEcard]
      let y0 : Fin (2 * p ^ k - 2) → GroupRing p G := fun j' => y (eM.symm (Fin.castSucc j'))
      have hy0_mem : ∀ j' ∈ E', y0 j' ∈ I j' := by
        intro j' _
        dsimp only [y0, y, F, blocks, lam]
        simp only [Equiv.apply_symm_apply, Fin.lastCases_castSucc]
        exact hlam0_spec j'
      have hprod_eq : ∏ j ∈ E, y j = ∏ j' ∈ E', y0 j' := by
        rw [Finset.prod_image htoPrev_inj]
        refine Finset.prod_congr rfl fun j hj => ?_
        dsimp only [y0]
        rw [← htoPrev_eq j hj, Equiv.symm_apply_apply]
      rw [hprod_eq]
      exact hprod E' hE'card y0 hy0_mem
  have hu_pow : u ^ (p ^ k) = 1 :=
    groupRing_pow_eq_one_of_aug_one k u (haug iStar) (htors iStar)
  have heSymm_F : elemSymm (p ^ k) F = 1 := by
    have hfun : F = fun j => u + y j := funext hF_eq
    rw [hfun, elemSymm_han_zhang_cancel k u y, hu_pow, heSymm_y, add_zero]
  have hcoeff1 : (elemSymm (p ^ k) F).coeff 0 ≠ 0 := by
    rw [heSymm_F]
    change (AddMonoidAlgebra.single (0 : G) (1 : ZMod p)).coeff 0 ≠ 0
    simp
  unfold elemSymm at hcoeff1
  rw [coeff_finset_sum_apply] at hcoeff1
  rcases Finset.exists_ne_zero_of_sum_ne_zero hcoeff1 with ⟨E, hE, hEne⟩
  have hEcard : E.card = p ^ k := (Finset.mem_powersetCard.mp hE).2
  rcases exists_choice_of_prod_sum_coeff_zero_ne E blocks lam Y hEne with ⟨c, hc_mem, hc_ne⟩
  rcases exists_support_sum_zero_of_prod_coeff_zero_ne E (fun j => Y (c j)) hc_ne with
    ⟨g0, hg0_supp, hg0_sum⟩
  have hc_inj : Set.InjOn c E := by
    intro j₁ hj₁ j₂ hj₂ hEq
    by_contra hne
    have hdisj := hblocks_disj j₁ j₂ hne
    exact Finset.disjoint_left.mp hdisj (hc_mem j₁ hj₁) (hEq ▸ hc_mem j₂ hj₂)
  let S : Finset (Fin N) := E.image c
  have hScard : S.card = p ^ k := by
    rw [Finset.card_image_of_injOn hc_inj, hEcard]
  let g : Fin N → G := fun i =>
    if hi : ∃ j ∈ E, c j = i then g0 (Classical.choose hi) else 0
  refine ⟨S, g, hScard, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hjE, rfl⟩
    have hex : ∃ j' ∈ E, c j' = c j := ⟨j, hjE, rfl⟩
    simp only [g, dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have hEq : Classical.choose hex = j := hc_inj hspec.1 hjE hspec.2
    rw [hEq]
    exact hg0_supp j hjE
  · rw [Finset.sum_image hc_inj, ← hg0_sum]
    refine Finset.sum_congr rfl fun j hjE => ?_
    have hex : ∃ j' ∈ E, c j' = c j := ⟨j, hjE, rfl⟩
    simp only [g, dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have hEq : Classical.choose hex = j := hc_inj hspec.1 hjE hspec.2
    rw [hEq]

end UnequalSubspaceEngine

section MixedPGroupBounds

/-- Unconditional `p`-power length bound for any mixed `p`-group `G = Pi i : Fin n, ZMod (p^(e_i))`
and any `k` with `forall i, e i <= k` (i.e. `exp(G) ∣ p^k`):
`s_{p^k}(G) <= 1 + 2 * (p^k - 1) * B(floor(S / p^k))`. -/
theorem sLenConst_mixed_pgroup_primePow_le {p n k : ℕ} [Fact p.Prime] (e : Fin n → ℕ)
    (hek : ∀ i, e i ≤ k) :
    have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
    sLenConst (PGroup p e) (p ^ k) ≤
      1 + 2 * (p ^ k - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / p ^ k) := by
  have hp : p.Prime := Fact.out
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp.pos (e i)).ne'⟩
  have hQpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  set d := olsonCap (qOf p e) / p ^ k + 1 with hd_def
  have hd_pos : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  apply sLenConst_le
  intro a
  let Y : Fin (1 + 2 * (p ^ k - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / p ^ k)) →
      GroupRing p (PGroup p e) := fun i => Xbasis (a i)
  let I : Fin (2 * p ^ k - 2) → Submodule (ZMod p) (GroupRing p (PGroup p e)) :=
    fun _ => (augIdeal p e ^ d).restrictScalars (ZMod p)
  have hI_prod : ∀ E : Finset (Fin (2 * p ^ k - 2)), E.card = p ^ k →
      ∀ y : Fin (2 * p ^ k - 2) → GroupRing p (PGroup p e),
        (∀ j ∈ E, y j ∈ I j) → ∏ j ∈ E, y j = 0 := by
    intro E hEcard y hy
    have hmem : ∏ j ∈ E, y j ∈ (augIdeal p e ^ d) ^ (p ^ k) := by
      have haux : ∀ s : Finset (Fin (2 * p ^ k - 2)),
          (∀ j ∈ s, y j ∈ augIdeal p e ^ d) → ∏ j ∈ s, y j ∈ (augIdeal p e ^ d) ^ s.card := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert j s hj ih =>
          intro hys
          rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
          exact Ideal.mul_mem_mul (hys j (Finset.mem_insert_self j s))
            (ih fun j' hj' => hys j' (Finset.mem_insert_of_mem hj'))
      have := haux E hy
      rwa [hEcard] at this
    have hbot : (augIdeal p e ^ d) ^ (p ^ k) = ⊥ :=
      (augIdeal_pow_pow_eq_bot_iff e hQpos d).mpr (by rw [hd_def])
    rw [hbot] at hmem
    exact hmem
  have hb : ∀ j : Fin (2 * p ^ k - 2),
      Module.finrank (ZMod p)
        (Submodule.span (ZMod p)
          (Set.range fun i => Submodule.Quotient.mk (p := I j) (Y i))) ≤
        boxCount (qOf p e) (olsonCap (qOf p e) / p ^ k) := by
    intro j
    have hfr := finrank_quot_augIdeal_pow (p := p) e hd_pos
    have hd_sub : d - 1 = olsonCap (qOf p e) / p ^ k := by omega
    rw [hd_sub] at hfr
    exact (Submodule.finrank_le _).trans hfr.le
  have haug : ∀ i, augHom p (PGroup p e) (Y i) = 1 := fun i => augHom_Xbasis (a i)
  have htors : ∀ i, ∀ g ∈ (Y i).coeff.support, (p ^ k) • g = 0 := by
    intro i g _
    ext r
    have hdvd : p ^ e r ∣ p ^ k := Nat.pow_dvd_pow p (hek r)
    rcases hdvd with ⟨m, hm⟩
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, hm, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  have hN : 1 + ∑ _j : Fin (2 * p ^ k - 2), boxCount (qOf p e) (olsonCap (qOf p e) / p ^ k) ≤
      1 + 2 * (p ^ k - 1) * boxCount (qOf p e) (olsonCap (qOf p e) / p ^ k) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : 2 * p ^ k - 2 = 2 * (p ^ k - 1) := by omega
    rw [this]
  rcases unequal_subspace_extraction Y haug htors I hI_prod _ hb hN with
    ⟨S, g, hScard, hg_supp, hg_sum⟩
  refine ⟨S, hScard, ?_⟩
  rw [← hg_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hmem := hg_supp i hi
  simp only [Y, Xbasis, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
    Finsupp.single_apply] at hmem
  by_contra hne
  have : (if a i = g i then (1 : ZMod p) else 0) = 0 := ite_eq_right hne
  exact hmem this

/-- Mixed `p`-group EGZ bound (eq. (2.3) of Theorem 1):
`s(G) <= 1 + 2 * (Q - 1) * B(floor(S / Q))` where `Q = exp(G) = max_i p^(e_i)`. -/
theorem egzConst_mixed_pgroup_le {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (e : Fin n → ℕ) :
    have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
    egzConst (PGroup p e) ≤
      1 + 2 * (Finset.univ.sup (qOf p e) - 1) *
        boxCount (qOf p e) (olsonCap (qOf p e) / Finset.univ.sup (qOf p e)) := by
  have hp : p.Prime := Fact.out
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp.pos (e i)).ne'⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup Finset.univ hne e with ⟨i0, _, hi0⟩
  have hsup : Finset.univ.sup (qOf p e) = p ^ e i0 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      have hi : e i ≤ e i0 := hi0 ▸ Finset.le_sup (f := e) (Finset.mem_univ i)
      exact Nat.pow_le_pow_right hp.pos hi
    · exact Finset.le_sup (f := qOf p e) (Finset.mem_univ i0)
  have hexp : AddMonoid.exponent (PGroup p e) = p ^ e i0 := by
    rw [addMonoidExponent_mixed_pgroup e hn hp.pos]
    exact hsup
  unfold egzConst
  rw [hexp, hsup]
  exact sLenConst_mixed_pgroup_primePow_le e fun i =>
    hi0 ▸ Finset.le_sup (f := e) (Finset.mem_univ i)

/-- Canonical isomorphism `(Fin n -> ZMod p) ≃+ PGroup p (fun _ => 1)`. -/
def finZModEquivPGroupOne (p n : ℕ) : (Fin n → ZMod p) ≃+ PGroup p (fun _ : Fin n => 1) :=
  AddEquiv.piCongrRight fun _ =>
    (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv

/-- Prime-field EGZ bound (Theorem 1): `s(F_p^n) <= 1 + 2 * (p - 1) * b_p(n)`. -/
theorem egzConst_fin_zmod_prime_le {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    egzConst (Fin n → ZMod p) ≤ 1 + 2 * (p - 1) * bp p n := by
  have hq : qOf p (fun _ : Fin n => 1) = fun _ : Fin n => p := by
    ext i; simp [qOf]
  have hsup : Finset.univ.sup (qOf p (fun _ : Fin n => 1)) = p := by
    rw [hq]
    apply le_antisymm
    · exact Finset.sup_le fun _ _ => le_rfl
    · exact Finset.le_sup (f := fun _ : Fin n => p) (Finset.mem_univ ⟨0, hn⟩)
  have hS : olsonCap (qOf p (fun _ : Fin n => 1)) = n * (p - 1) := by
    rw [hq]
    simp [olsonCap]
  have hbound := egzConst_mixed_pgroup_le (p := p) hn (fun _ : Fin n => 1)
  rw [hsup, hS, hq] at hbound
  rw [egzConst_eq_of_addEquiv (finZModEquivPGroupOne p n)]
  simpa [bp, MCount, Dp] using hbound

/-- Prime-field distinct zero-sum-free subset bound (Theorem 1):
`g(F_p^n) - 1 <= 2 * (p - 1) * b_p(n)`. -/
theorem gConst_fin_zmod_prime_le {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    gConst (Fin n → ZMod p) - 1 ≤ 2 * (p - 1) * bp p n := by
  have h1 := gConst_sub_one_le_egzConst_sub_one (G := Fin n → ZMod p)
  have h2 := egzConst_fin_zmod_prime_le (p := p) hn
  omega

/-- Prime-field `p`-hollow subset bound (Theorem 1):
`w(F_p^n) <= 2 * b_p(n)`. -/
theorem wConst_fin_zmod_prime_le {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    wConst (Fin n → ZMod p) ≤ 2 * bp p n := by
  have hp : p.Prime := Fact.out
  have hexp : AddMonoid.exponent (Fin n → ZMod p) = p :=
    addMonoidExponent_fin_zmod hn hp.pos
  have h2exp : 2 ≤ AddMonoid.exponent (Fin n → ZMod p) := by
    rw [hexp]
    exact hp.two_le
  have h1 := mul_wConst_le_egzConst_sub_one (G := Fin n → ZMod p) h2exp
  have h2 := egzConst_fin_zmod_prime_le (p := p) hn
  rw [hexp] at h1
  have hmul : (p - 1) * wConst (Fin n → ZMod p) ≤ (p - 1) * (2 * bp p n) := by
    have : (p - 1) * (2 * bp p n) = 2 * (p - 1) * bp p n := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by have := hp.two_le; omega)

end MixedPGroupBounds

end EGZBelow4
