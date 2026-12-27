module

public import DavenportIncidence.Hamming
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Complete Rank-Four Hierarchy for C_2^4 and Sharp Davenport Bounds (Theorem 4 & Corollary 4.1)

This module formalizes Section 6 (**Theorem 4**, `thm:c24`, and **Corollary 4.1**, `cor:c24`) of
*Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness,
and Exact Thresholds for Elementary Abelian 2-Groups*:

- **Theorem 4(1)**: Every indexed sequence of length `L_4(0) = 5` or `L_4(t) = 2t + 6` (`t ≥ 1`)
  over `C_2^4` admits an integral `I_t`-identity.
- **Theorem 4(2)**: Complete determination of `kappa_t(C_2^4; K)` for all `t ≥ 0` and all fields `K`:
  `kappa_0(C_2^4; K) = 5`, `kappa_t(C_2^4; K) = 2t + 6` when `char(K) ≠ 2` and `t ≥ 1`, and
  `kappa_t(C_2^4; K) = t + 5` when `char(K) = 2`.
- **Corollary 4.1(1)**: `D(C_2^4 × H) ≤ 2 D(H) + 4` for every nontrivial finite abelian odd
  `p`-group `H`.
- **Corollary 4.1(2)**: For every odd prime `p` and `0 ≤ a ≤ b ≤ c ≤ d` with `d ≥ 1`,
  `G = C_{2p^a} × C_{2p^b} × C_{2p^c} × C_{2p^d}` satisfies
  `D^*(G) ≤ D(G) ≤ 2(p^a + p^b + p^c + p^d) - 2 = D^*(G) + 1`,
  yielding `8p^a - 3 ≤ D(C_{2p^a}^4) ≤ 8p^a - 2` (in particular `21 ≤ D(C_6^4) ≤ 22` and
  `37 ≤ D(C_{10}^4) ≤ 38`), and `D^*(C_2^4 × H) ≤ D(C_2^4 × H) ≤ D^*(C_2^4 × H) + 1`
  whenever `H` is a nontrivial odd `p`-group of rank at most `4`.
-/

@[expose] public section

namespace DavenportIncidence

open Finset

section ShortZeroFreeHelper

/-- Every sequence `U : Fin N → C_2^r` is either injective (in particular has no repeated terms)
with all nonzero terms, or contains a nonempty zero-sum subset `B ∈ Z(U)` of cardinality at most `2`. -/
theorem elemTwo_shortZero_or_injective {r N : ℕ} (U : Fin N → (Fin r → ZMod 2)) :
    (∃ B : Finset (Fin N), B ∈ zeroSets U ∧ B.card ≤ 2) ∨ Function.Injective U := by
  by_cases h0 : ∃ j : Fin N, U j = 0
  · left
    obtain ⟨j, hj⟩ := h0
    refine ⟨{j}, (mem_zeroSets U {j}).mpr ⟨Finset.singleton_nonempty j, by simp [hj]⟩, by simp⟩
  · by_cases hinj : Function.Injective U
    · exact Or.inr hinj
    · left
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      refine ⟨{i, j}, (mem_zeroSets U {i, j}).mpr ⟨Finset.insert_nonempty i {j}, ?_⟩, ?_⟩
      · rw [Finset.sum_pair hne, heq]
        funext k
        simp only [Pi.add_apply, Pi.zero_apply]
        rcases zmod2_eq_zero_or_one (U j k) with h | h
        · rw [h, add_zero]
        · rw [h]; exact ZMod.val_injective 2 rfl
      · rw [Finset.card_pair hne]

/-- If `B ⊆ Fin N` has `B.card ≤ 2` and `M ≤ N - 2`, there is an embedding `Fin M ↪ Fin N`
whose image is disjoint from `B`. -/
theorem exists_emb_disjoint_of_card_le_two {M N : ℕ} {B : Finset (Fin N)}
    (hB : B.card ≤ 2) (hMN : M + 2 ≤ N) :
    ∃ ι : Fin M ↪ Fin N, ∀ i : Fin M, ι i ∉ B := by
  classical
  let rest : Finset (Fin N) := Finset.univ \ B
  have hcard : M ≤ rest.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let eRest : Fin rest.card ≃ {j : Fin N // j ∈ rest} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe rest)).symm
  let ι : Fin M ↪ Fin N :=
    ⟨fun i => (eRest (Fin.castLE hcard i)).1,
     fun a b hab => Fin.castLE_injective hcard (eRest.injective (Subtype.ext hab))⟩
  refine ⟨ι, fun i => ?_⟩
  exact (Finset.mem_sdiff.mp (eRest (Fin.castLE hcard i)).2).2

end ShortZeroFreeHelper

section TheoremRankFour

/-- Exact integral threshold length function for `C_2^4`: `L_4(0) = 5` and `L_4(t) = 2t + 6`
for all `t ≥ 1`. -/
def L4 (t : ℕ) : ℕ :=
  if t = 0 then 5 else 2 * t + 6

/-- **Theorem 4(1) (`thm:c24`)**: Every indexed sequence of length `L_4(t)` over `C_2^4`
admits an integral `I_t`-identity. -/
theorem c24_integral_hierarchy (t : ℕ) :
    ∀ U : Fin (L4 t) → (Fin 4 → ZMod 2), HasIncidenceIdentity ℤ U t := by
  induction t with
  | zero =>
    intro U
    obtain ⟨c, _⟩ := sphere_packing_binary_pm_one (r := 4) (N := L4 0) (t := 0) (by decide) U
    exact ⟨c⟩
  | succ t ih =>
    match t with
    | 0 =>
      intro U
      obtain ⟨c, _⟩ := sphere_packing_binary_pm_one (r := 4) (N := L4 1) (t := 1) (by decide) U
      exact ⟨c⟩
    | 1 =>
      intro U
      obtain ⟨c, _⟩ := sphere_packing_binary_pm_one (r := 4) (N := L4 2) (t := 2) (by decide) U
      exact ⟨c⟩
    | t' + 2 =>
      intro U
      rcases elemTwo_shortZero_or_injective U with ⟨B, hB, hBcard⟩ | hinj
      · have hlen : L4 (t' + 2) + 2 ≤ L4 (t' + 3) := by simp [L4]; omega
        obtain ⟨ι, hdisj⟩ := exists_emb_disjoint_of_card_le_two hBcard hlen
        exact short_zero_lifting (t := t' + 3) (by omega) hB ι hdisj (ih (U ∘ ι))
      · have hN : 2 ^ (4 - 1) + (t' + 3) + 1 ≤ L4 (t' + 3) := by simp [L4]; omega
        exact ⟨hyperplaneFourierIdentity U hinj hN⟩

/-- **Theorem 4(2) (`thm:c24`)**: Complete determination of `kappa_t(C_2^4; K)` for every
field `K` and every integer `t ≥ 0`. -/
theorem kappa_c24_exact (K : Type*) [Field K] (t : ℕ) :
    kappa (Fin 4 → ZMod 2) K 0 = 5 ∧
    (ringChar K ≠ 2 → 1 ≤ t → kappa (Fin 4 → ZMod 2) K t = 2 * t + 6) ∧
    (ringChar K = 2 → kappa (Fin 4 → ZMod 2) K t = t + 5) := by
  have hD4 : davenportConst (Fin 4 → ZMod 2) = 5 := by
    rw [davenportConst_elemAbelian_two 4]
  refine ⟨?_, ?_, ?_⟩
  · rw [kappa_zero_eq_davenportConst, hD4]
  · intro hchar ht
    apply le_antisymm
    · have hL4 : L4 t = 2 * t + 6 := by simp [L4, show t ≠ 0 by omega]
      apply kappa_le_of_forall (by omega)
      intro U
      have hU : HasIncidenceIdentity ℤ (U ∘ Fin.castOrderIso hL4) t :=
        c24_integral_hierarchy t (U ∘ Fin.castOrderIso hL4)
      have hU' : HasIncidenceIdentity ℤ U t :=
        hasIncidenceIdentity_of_emb (Fin.castOrderIso hL4).toEquiv.toEmbedding hU
      exact hU'.ofInt
    · have hlb := hamming_simplex_lower_bound (m := 3) (r := 4) (t := t)
        (by omega) (by norm_num) ht K hchar
      omega
  · intro hchar2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : CharP K 2 := by
      have hc := ringChar.charP K
      rwa [hchar2] at hc
    have hpg : IsPGroup 2 (Multiplicative (Fin 4 → ZMod 2)) := by
      intro x
      refine ⟨1, ?_⟩
      change (2 ^ 1) • (Multiplicative.toAdd x) = 0
      funext i
      rw [pow_one, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rfl
    rw [kappa_pgroup_charP_eq 2 t (Fin 4 → ZMod 2) hpg K, hD4]
    omega

end TheoremRankFour

section CorollaryRankFour

/-- **Corollary 4.1(1) (`cor:c24`)**: For every odd prime `p` and every nontrivial finite abelian
`p`-group `H`, `D(C_2^4 × H) ≤ 2 D(H) + 4`. -/
theorem cor_c24_davenport_prod {p : ℕ} [Fact p.Prime] (_hp_odd : p ≠ 2)
    (H : Type*) [AddCommGroup H] [Fintype H] [Nontrivial H]
    (hH : IsPGroup p (Multiplicative H)) :
    davenportConst ((Fin 4 → ZMod 2) × H) ≤ 2 * davenportConst H + 4 := by
  have hDge2 : 2 ≤ davenportConst H := two_le_davenportConst_of_nontrivial H
  have hL4 : L4 (davenportConst H - 1) = 2 * davenportConst H + 4 := by
    simp only [L4]
    have hne : davenportConst H - 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega
  apply prt_transfer_int_davenport_le hH (by omega)
  intro u
  have hu : HasIncidenceIdentity ℤ (u ∘ Fin.castOrderIso hL4) (davenportConst H - 1) :=
    c24_integral_hierarchy (davenportConst H - 1) (u ∘ Fin.castOrderIso hL4)
  exact hasIncidenceIdentity_of_emb (Fin.castOrderIso hL4).toEquiv.toEmbedding hu

/-- Chinese remainder isomorphism `(Fin 4 → ZMod 2) × (∀ i : Fin 4, ZMod (p ^ e i)) ≃+
∀ i : Fin 4, ZMod (2 * p ^ e i)` for every odd prime `p`. -/
lemma crt_c24_prod_pgroup {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (e : Fin 4 → ℕ) :
    Nonempty (((Fin 4 → ZMod 2) × (∀ i : Fin 4, ZMod (p ^ e i))) ≃+
      ∀ i : Fin 4, ZMod (2 * p ^ e i)) := by
  have hcop : ∀ i : Fin 4, Nat.Coprime 2 (p ^ e i) := fun i =>
    ((Nat.coprime_primes Nat.prime_two Fact.out).mpr hp_odd.symm).pow_right (e i)
  let crt : ∀ i : Fin 4, ZMod (2 * p ^ e i) ≃+ ZMod 2 × ZMod (p ^ e i) := fun i =>
    (ZMod.chineseRemainder (hcop i)).toAddEquiv
  let eSplit : (∀ i : Fin 4, ZMod (2 * p ^ e i)) ≃+
      ((Fin 4 → ZMod 2) × (∀ i : Fin 4, ZMod (p ^ e i))) :=
    (AddEquiv.piCongrRight crt).trans
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun pq i => (pq.1 i, pq.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  exact ⟨eSplit.symm⟩

/-- **Corollary 4.1(2) (`cor:c24`)**: For every odd prime `p` and integers `0 ≤ a ≤ b ≤ c ≤ d`
with `d ≥ 1`, putting `G := C_{2p^a} × C_{2p^b} × C_{2p^c} × C_{2p^d}`,
`D^*(G) ≤ D(G) ≤ 2(p^a + p^b + p^c + p^d) - 2 = D^*(G) + 1`. -/
theorem cor_c24_rank_four_bound {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : 1 ≤ d) :
    have : NeZero (2 * p ^ a) := ⟨(Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos a)).ne'⟩
    have : NeZero (2 * p ^ b) := ⟨(Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos b)).ne'⟩
    have : NeZero (2 * p ^ c) := ⟨(Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos c)).ne'⟩
    have : NeZero (2 * p ^ d) := ⟨(Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos d)).ne'⟩
    let G := ZMod (2 * p ^ a) × ZMod (2 * p ^ b) × ZMod (2 * p ^ c) × ZMod (2 * p ^ d)
    davenportStar G ≤ davenportConst G ∧
      davenportConst G ≤ 2 * (p ^ a + p ^ b + p ^ c + p ^ d) - 2 ∧
      2 * (p ^ a + p ^ b + p ^ c + p ^ d) - 2 = davenportStar G + 1 := by
  intro hNa hNb hNc hNd G
  let e : Fin 4 → ℕ := ![a, b, c, d]
  have he_mono : ∀ i j : Fin 4, i ≤ j → e i ≤ e j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢ <;> omega
  have : ∀ i : Fin 4, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  have : ∀ i : Fin 4, NeZero (2 * p ^ e i) := fun i =>
    ⟨(Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos _)).ne'⟩
  let Gpi := ∀ i : Fin 4, ZMod (2 * p ^ e i)
  let isoG : G ≃+ Gpi :=
    { toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x.1
        | ⟨1, _⟩ => x.2.1
        | ⟨2, _⟩ => x.2.2.1
        | ⟨3, _⟩ => x.2.2.2
      invFun := fun f => (f 0, f 1, f 2, f 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by funext i; fin_cases i <;> rfl }
  -- Compute `D^*(G)`.
  have hDstarG : davenportStar G = 2 * (p ^ a + p ^ b + p ^ c + p ^ d) - 3 := by
    rw [davenportStar_eq_of_divChain (fun i : Fin 4 => 2 * p ^ e i)
      (fun i => Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos _))
      (fun i j hij => Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (he_mono i j hij)))
      isoG]
    simp only [Fin.sum_univ_four, e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hp1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hp2 : 1 ≤ p ^ b := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hp3 : 1 ≤ p ^ c := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hp4 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    omega
  -- Compute `D(H)` for `H = ∀ i : Fin 4, ZMod (p ^ e i)`.
  let H := ∀ i : Fin 4, ZMod (p ^ e i)
  have hH_pg : IsPGroup p (Multiplicative H) := by
    intro x
    refine ⟨d, ?_⟩
    change (p ^ d) • (Multiplicative.toAdd x) = 0
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]
    have hdvd : p ^ e i ∣ p ^ d := Nat.pow_dvd_pow p (by fin_cases i <;> simp [e] <;> omega)
    have h0 : ((p ^ d : ℕ) : ZMod (p ^ e i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [h0, zero_mul]
    rfl
  have hH_nt : Nontrivial H := by
    have hpd : 1 < p ^ d := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
    have hne : (1 : ZMod (p ^ e 3)) ≠ 0 := by
      have : Fact (1 < p ^ e 3) := ⟨by simpa [e] using hpd⟩
      exact one_ne_zero
    exact ⟨⟨Pi.single 3 1, 0, fun h => by
      have h3 := congrFun h 3
      simp only [Pi.single_eq_same] at h3
      exact hne h3⟩⟩
  have hDH : davenportConst H = p ^ a + p ^ b + p ^ c + p ^ d - 3 := by
    rw [davenportConst_eq_davenportStar_of_isPGroup H hH_pg,
        davenportStar_eq_of_divChain (fun i : Fin 4 => p ^ e i)
          (fun i => pow_pos (Fact.out : p.Prime).pos _)
          (fun i j hij => Nat.pow_dvd_pow p (he_mono i j hij))
          (AddEquiv.refl H)]
    simp only [Fin.sum_univ_four, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hp1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hp2 : 1 ≤ p ^ b := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hp3 : 1 ≤ p ^ c := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hp4 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    omega
  obtain ⟨isoCRT⟩ := crt_c24_prod_pgroup hp_odd e
  have hDG_le : davenportConst G ≤ 2 * davenportConst H + 4 := by
    rw [davenportConst_eq_of_addEquiv (isoG.trans isoCRT.symm)]
    exact cor_c24_davenport_prod hp_odd H hH_pg
  have hpa : 1 ≤ p ^ a := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hpb : 1 ≤ p ^ b := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hpc : 1 ≤ p ^ c := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hpd : 3 ≤ p ^ d := by
    have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd
  refine ⟨davenportStar_le_davenportConst G, ?_, ?_⟩
  · omega
  · omega

/-- General rank-at-most-4 formulation of Corollary 4.1: for every odd prime `p` and every
nontrivial finite abelian `p`-group `H` of rank `≤ 4` (represented by `H ≃+ ∀ i : Fin 4, ZMod (p ^ e i)`),
`G = C_2^4 × H` satisfies `D^*(G) ≤ D(G) ≤ D^*(G) + 1`. -/
theorem cor_c24_rank_le_four {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (H : Type*) [AddCommGroup H] [Fintype H] [Nontrivial H]
    (e : Fin 4 → ℕ) (he : ∀ i j : Fin 4, i ≤ j → e i ≤ e j)
    (isoH : H ≃+ ∀ i : Fin 4, ZMod (p ^ e i)) :
    davenportStar ((Fin 4 → ZMod 2) × H) ≤ davenportConst ((Fin 4 → ZMod 2) × H) ∧
      davenportConst ((Fin 4 → ZMod 2) × H) ≤ davenportStar ((Fin 4 → ZMod 2) × H) + 1 := by
  have : ∀ i : Fin 4, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  have : ∀ i : Fin 4, NeZero (2 * p ^ e i) := fun i =>
    ⟨(Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos _)).ne'⟩
  have hH_pg : IsPGroup p (Multiplicative H) := by
    intro x
    refine ⟨e 3, ?_⟩
    change (p ^ e 3) • (Multiplicative.toAdd x) = 0
    apply isoH.injective
    rw [map_nsmul, map_zero]
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]
    have hdvd : p ^ e i ∣ p ^ e 3 := Nat.pow_dvd_pow p (he i 3 (by fin_cases i <;> decide))
    have h0 : ((p ^ e 3 : ℕ) : ZMod (p ^ e i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [h0, zero_mul]
    rfl
  obtain ⟨isoCRT⟩ := crt_c24_prod_pgroup hp_odd e
  have hiso : ((Fin 4 → ZMod 2) × H) ≃+ ∀ i : Fin 4, ZMod (2 * p ^ e i) :=
    ((AddEquiv.refl _).prodCongr isoH).trans isoCRT
  have hDstarG : davenportStar ((Fin 4 → ZMod 2) × H) = 1 + ∑ i : Fin 4, (2 * p ^ e i - 1) :=
    davenportStar_eq_of_divChain (fun i => 2 * p ^ e i)
      (fun i => Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos _))
      (fun i j hij => Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (he i j hij)))
      hiso
  have hDH : davenportConst H = 1 + ∑ i : Fin 4, (p ^ e i - 1) := by
    rw [davenportConst_eq_davenportStar_of_isPGroup H hH_pg]
    exact davenportStar_eq_of_divChain (fun i => p ^ e i)
      (fun i => pow_pos (Fact.out : p.Prime).pos _)
      (fun i j hij => Nat.pow_dvd_pow p (he i j hij))
      isoH
  have hrel : 2 * davenportConst H + 4 = davenportStar ((Fin 4 → ZMod 2) × H) + 1 := by
    rw [hDH, hDstarG]
    simp only [Fin.sum_univ_four]
    have h0 : 1 ≤ p ^ e 0 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have h1 : 1 ≤ p ^ e 1 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have h2 : 1 ≤ p ^ e 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have h3 : 1 ≤ p ^ e 3 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    omega
  refine ⟨davenportStar_le_davenportConst _, ?_⟩
  rw [← hrel]
  exact cor_c24_davenport_prod hp_odd H hH_pg

/-- Particular case of Corollary 4.1(2): `8 p^a - 3 ≤ D(C_{2p^a}^4) ≤ 8 p^a - 2`
for every odd prime `p` and `a ≥ 1`. -/
theorem cor_c24_homocyclic {p a : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (ha : 1 ≤ a) :
    have : NeZero (2 * p ^ a) := ⟨(Nat.mul_pos (by omega) (pow_pos (Fact.out : p.Prime).pos a)).ne'⟩
    8 * p ^ a - 3 ≤ davenportConst (Fin 4 → ZMod (2 * p ^ a)) ∧
      davenportConst (Fin 4 → ZMod (2 * p ^ a)) ≤ 8 * p ^ a - 2 := by
  intro hN
  have h := cor_c24_rank_four_bound (p := p) hp_odd (a := a) (b := a) (c := a) (d := a)
    le_rfl le_rfl le_rfl ha
  let G := ZMod (2 * p ^ a) × ZMod (2 * p ^ a) × ZMod (2 * p ^ a) × ZMod (2 * p ^ a)
  let iso : G ≃+ (Fin 4 → ZMod (2 * p ^ a)) :=
    { toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x.1
        | ⟨1, _⟩ => x.2.1
        | ⟨2, _⟩ => x.2.2.1
        | ⟨3, _⟩ => x.2.2.2
      invFun := fun f => (f 0, f 1, f 2, f 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by funext i; fin_cases i <;> rfl }
  have hD_eq : davenportConst G = davenportConst (Fin 4 → ZMod (2 * p ^ a)) :=
    davenportConst_eq_of_addEquiv iso
  have hDstar_eq : davenportStar G = 8 * p ^ a - 3 := by
    rw [davenportStar_eq_of_addEquiv iso, davenportStar_elemAbelian 4 (2 * p ^ a)]
    have hp1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    omega
  rw [← hD_eq]
  change davenportStar G ≤ davenportConst G ∧
      davenportConst G ≤ 2 * (p ^ a + p ^ a + p ^ a + p ^ a) - 2 ∧
      2 * (p ^ a + p ^ a + p ^ a + p ^ a) - 2 = davenportStar G + 1 at h
  omega

/-- Concrete examples from Corollary 4.1(2): `21 ≤ D(C_6^4) ≤ 22` and `37 ≤ D(C_{10}^4) ≤ 38`. -/
theorem cor_c24_concrete_examples :
    (21 ≤ davenportConst (Fin 4 → ZMod 6) ∧ davenportConst (Fin 4 → ZMod 6) ≤ 22) ∧
    (37 ≤ davenportConst (Fin 4 → ZMod 10) ∧ davenportConst (Fin 4 → ZMod 10) ≤ 38) := by
  have h6 : 21 ≤ davenportConst (Fin 4 → ZMod 6) ∧ davenportConst (Fin 4 → ZMod 6) ≤ 22 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    simpa using cor_c24_homocyclic (p := 3) (a := 1) (by omega) le_rfl
  have h10 : 37 ≤ davenportConst (Fin 4 → ZMod 10) ∧ davenportConst (Fin 4 → ZMod 10) ≤ 38 := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    simpa using cor_c24_homocyclic (p := 5) (a := 1) (by omega) le_rfl
  exact ⟨h6, h10⟩

end CorollaryRankFour

end DavenportIncidence
