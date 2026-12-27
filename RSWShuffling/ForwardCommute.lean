module

public import RSWShuffling.Basic

@[expose] public section

/-!
# Forward Commutativity Theorems (RSW14 Theorems 1.1 and 1.6)

This module gives completely self-contained, elementary proofs of both forward commutativity
families in Theorem 1, plus the universal hook intertwining identity used in `HookSpectrum.lean`:
1. `hook_factor_tn` and `hook_intertwine_tn`: the exact algebraic identities in `R[S_n]`
   relating `R_{n, k} = nu_{(n-k, 1^k)}`, `t_n = sum_i c_i^{(n)}`, and the Jucys-Murphy element `J_n`.
2. `hooks_commute` (RSW14 Theorem 1.1): 15-line induction on `n` via self-adjointness of `t_n M t_n^*`.
3. `matchings_commute` (RSW14 Theorem 1.6): orthogonal signed-matching decomposition `E_r * E_s = 0`
   (`r ≠ s`) via connected-component order-reversal involution.
-/

namespace RSWShuffling

open Finset BigOperators

/-! ### Anti-involution (`w ↦ w⁻¹`) on `MonoidAlgebra R (Equiv.Perm (Fin n))` -/

/-- The anti-involution `(∑ c_w w)^* = ∑ c_w w⁻¹` on `R[S_n]`. -/
noncomputable def starAlg {R : Type*} [Semiring R] {n : ℕ}
    (x : MonoidAlgebra R (Equiv.Perm (Fin n))) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ w : Equiv.Perm (Fin n), MonoidAlgebra.single w⁻¹ (x.coeff w)

lemma starAlg_coeff {R : Type*} [Semiring R] {n : ℕ}
    (x : MonoidAlgebra R (Equiv.Perm (Fin n))) (w : Equiv.Perm (Fin n)) :
    (starAlg x).coeff w = x.coeff w⁻¹ := by
  classical
  unfold starAlg
  rw [MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single w⁻¹]
  · simp
  · intro u _ hu
    have hne : u⁻¹ ≠ w := fun h => hu (by rw [← h, inv_inv])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma starAlg_involutive {R : Type*} [Semiring R] {n : ℕ}
    (x : MonoidAlgebra R (Equiv.Perm (Fin n))) : starAlg (starAlg x) = x := by
  ext w; simp [starAlg_coeff]

lemma starAlg_add {R : Type*} [Semiring R] {n : ℕ}
    (x y : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    starAlg (x + y) = starAlg x + starAlg y := by
  ext w; simp [starAlg_coeff]

lemma starAlg_smul {R : Type*} [CommSemiring R] {n : ℕ} (c : R)
    (x : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    starAlg (c • x) = c • starAlg x := by
  ext w; simp [starAlg_coeff]

lemma starAlg_one {R : Type*} [Semiring R] {n : ℕ} :
    starAlg (1 : MonoidAlgebra R (Equiv.Perm (Fin n))) = 1 := by
  ext w
  rw [starAlg_coeff, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases hw : (1 : Equiv.Perm (Fin n)) = w
  · subst hw; simp
  · have hw' : (1 : Equiv.Perm (Fin n)) ≠ w⁻¹ := fun h => hw (by rw [← inv_inv w, ← h, inv_one])
    simp [hw, hw']

lemma starAlg_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (x y : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    starAlg (x * y) = starAlg y * starAlg x := by
  ext w
  rw [starAlg_coeff, monoidAlgebra_coeff_mul_univ, monoidAlgebra_coeff_mul_univ]
  simp_rw [starAlg_coeff]
  refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ ?_
  intro a
  simp only [Equiv.coe_mulLeft, mul_comm (x.coeff a)]
  congr 2
  group

lemma starAlg_nu {R : Type*} [Semiring R] {n : ℕ} (lam : Nat.Partition n) :
    starAlg (nu R lam) = nu R lam := by
  ext w
  rw [starAlg_coeff, nu_coeff, nu_coeff, noninv_inv]

/-! ### Subset characterization of hooks and `R_{n, k}` -/

/-- A subset `S ⊆ Fin n` is increasing under `w`. -/
def isSubsetIncreasing {n : ℕ} (S : Finset (Fin n)) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → w i < w j

instance {n : ℕ} (S : Finset (Fin n)) (w : Equiv.Perm (Fin n)) :
    Decidable (isSubsetIncreasing S w) := by
  unfold isSubsetIncreasing
  infer_instance

/-- The number of `(n - k)`-element subsets of `Fin n` on which `w` is strictly increasing. -/
def hookCount (n k : ℕ) (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S.card = n - k ∧ isSubsetIncreasing S w)).card

/-- The hook element `R_{n, k} = ∑_w hookCount(n, k, w) • w` in `R[S_n]`.
For `k < n - 1` (i.e. `a = n - k ≥ 2`), this equals `nu R (hookPartition n (n - k))`.
For `k = 0`, `R_{n, 0} = 1`; for `k > n`, `R_{n, k}` counts empty sets if `n - k = 0`. -/
noncomputable def R_hook (R : Type*) [Semiring R] (n k : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  if k ≤ n then
    ∑ w : Equiv.Perm (Fin n), MonoidAlgebra.single w (hookCount n k w : R)
  else 0

lemma R_hook_coeff {R : Type*} [Semiring R] (n k : ℕ) (w : Equiv.Perm (Fin n)) :
    (R_hook R n k).coeff w = if k ≤ n then (hookCount n k w : R) else 0 := by
  classical
  unfold R_hook
  split_ifs
  · simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
  · simp

lemma R_hook_zero {R : Type*} [Semiring R] (n : ℕ) :
    R_hook R n 0 = 1 := by
  ext w
  rw [R_hook_coeff, ite_eq_left (Nat.zero_le n), MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  unfold hookCount
  simp only [Nat.sub_zero]
  by_cases hw : (1 : Equiv.Perm (Fin n)) = w
  · subst hw
    rw [ite_eq_left rfl]
    have hEq : (Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => S.card = n ∧ isSubsetIncreasing S 1) = {Finset.univ} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        exact Finset.eq_univ_of_card S (by simpa using h.1)
      · rintro rfl
        exact ⟨by simp, fun i _ j _ hij => hij⟩
    rw [hEq, Finset.card_singleton, Nat.cast_one]
  · rw [ite_eq_right hw]
    have hEq : (Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => S.card = n ∧ isSubsetIncreasing S w) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hcard, hinc⟩
      have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      subst hS
      have hsm : StrictMono w := fun i j hij => hinc i (Finset.mem_univ _) j (Finset.mem_univ _) hij
      let e : Fin n ≃o Fin n := ⟨w, by intro a b; exact hsm.le_iff_le⟩
      have hord : e = OrderIso.refl (Fin n) := Subsingleton.elim _ _
      apply hw
      ext i
      have hi : (e i).val = i.val := congrArg Fin.val (congrFun (OrderIso.ext_iff.mp hord) i)
      exact hi.symm
    rw [hEq, Finset.card_empty, Nat.cast_zero]

lemma hookCount_inv {n k : ℕ} (w : Equiv.Perm (Fin n)) :
    hookCount n k w⁻¹ = hookCount n k w := by
  unfold hookCount
  refine Finset.card_bij (fun S _ => S.map w⁻¹.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    refine ⟨by rw [Finset.card_map, hS.1], ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hwi : w (w⁻¹ i) = i := w.apply_symm_apply i
    have hwj : w (w⁻¹ j) = j := w.apply_symm_apply j
    rw [hwi, hwj]
    by_contra hle
    have hlt : j < i := lt_of_le_of_ne (not_lt.mp hle) (fun heq => (ne_of_lt hxy) (congrArg (fun z => w⁻¹ z) heq.symm))
    exact not_lt_of_gt hxy (hS.2 j hj i hi hlt)
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective _ h
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨T.map w.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [Finset.card_map, hT.1], ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
      simp only [Equiv.toEmbedding_apply] at hxy ⊢
      have hwi : w⁻¹ (w i) = i := w.symm_apply_apply i
      have hwj : w⁻¹ (w j) = j := w.symm_apply_apply j
      rw [hwi, hwj]
      by_contra hle
      have hlt : j < i := lt_of_le_of_ne (not_lt.mp hle) (fun heq => (ne_of_lt hxy) (congrArg w heq.symm))
      exact not_lt_of_gt hxy (hT.2 j hj i hi hlt)
    · ext x
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨w x, ⟨x, hx, rfl⟩, by simp⟩

lemma starAlg_R_hook {R : Type*} [Semiring R] (n k : ℕ) :
    starAlg (R_hook R n k) = R_hook R n k := by
  ext w
  rw [starAlg_coeff, R_hook_coeff, R_hook_coeff]
  split_ifs <;> simp [hookCount_inv]

/-- The set partition of `Fin n` with one block `S` (size `≥ 2`) and all other elements singletons. -/
def subsetToSetPartition {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) : SetPartition n where
  parts := insert S ((Finset.univ \ S).image (fun x => ({x} : Finset (Fin n))))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    change Disjoint A B
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact absurd rfl hAB
      · rcases Finset.mem_image.mp hB' with ⟨y, hy, rfl⟩
        exact Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hy).2
    · rcases Finset.mem_image.mp hA' with ⟨x, hx, rfl⟩
      rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hx).2
      · rcases Finset.mem_image.mp hB' with ⟨y, hy, rfl⟩
        exact Finset.disjoint_singleton.mpr (fun h => hAB (by simp [h]))
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and, iff_true]
    by_cases hx : x ∈ S
    · exact ⟨S, Or.inl rfl, hx⟩
    · exact ⟨{x}, Or.inr ⟨x, hx, rfl⟩, Finset.mem_singleton_self x⟩
  bot_notMem := by
    intro h
    rcases Finset.mem_insert.mp h with hS0 | h'
    · have : S.card = 0 := by rw [← hS0]; rfl
      omega
    · rcases Finset.mem_image.mp h' with ⟨x, _, hx⟩
      have : ({x} : Finset (Fin n)).card = 0 := by rw [hx]; rfl
      simp at this

/-- For `2 ≤ a ≤ n`, `nu R (hookPartition n a) = R_hook R n (n - a)`. -/
lemma nu_hook_eq_R_hook (R : Type*) [Semiring R] {n a : ℕ} (ha2 : 2 ≤ a) (han : a ≤ n) :
    nu R (hookPartition n a (by omega) han) = R_hook R n (n - a) := by
  ext w
  rw [nu_coeff, R_hook_coeff, ite_eq_left (Nat.sub_le n a)]
  congr 1
  unfold noninv hookCount
  have hsub : n - (n - a) = a := by omega
  rw [hsub]
  have hrep : Multiset.filter (1 < ·) (Multiset.replicate (n - a) 1) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro b hb; rw [Multiset.mem_replicate] at hb; omega
  have hha : 1 < a := by omega
  have hcard_big : ∀ P : SetPartition n,
      blockType P = (hookPartition n a (by omega) han).parts →
      ∃ S ∈ P.parts, S.card = a ∧ ∀ B ∈ P.parts, B ≠ S → B.card = 1 := by
    intro P hbt
    have hbig : (P.parts.filter (fun B => 1 < B.card)).card = 1 := by
      have h1 : (blockType P).filter (1 < ·) =
          (hookPartition n a (by omega) han).parts.filter (1 < ·) := by rw [hbt]
      have h2 : ((hookPartition n a (by omega) han).parts.filter (1 < ·)).card = 1 := by
        unfold hookPartition
        simp only [Multiset.filter_cons, hha, ite_true, hrep]
        exact Multiset.card_singleton a
      have h3 : ((blockType P).filter (1 < ·)).card =
          (P.parts.filter (fun B => 1 < B.card)).card := by
        unfold blockType
        rw [Multiset.filter_map, Multiset.card_map]
        rfl
      rw [← h3, h1, h2]
    rcases Finset.card_eq_one.mp hbig with ⟨S, hS⟩
    have hS_in : S ∈ P.parts.filter (fun B => 1 < B.card) := by rw [hS]; simp
    have hS_parts : S ∈ P.parts := (Finset.mem_filter.mp hS_in).1
    have hS_gt : 1 < S.card := (Finset.mem_filter.mp hS_in).2
    have hSa : S.card = a := by
      have hmem : S.card ∈ (blockType P).filter (1 < ·) :=
        Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨S, hS_parts, rfl⟩, hS_gt⟩
      rw [hbt] at hmem
      unfold hookPartition at hmem
      simp only [Multiset.filter_cons, hha, ite_true, hrep, add_zero, Multiset.mem_singleton] at hmem
      exact hmem
    refine ⟨S, hS_parts, hSa, fun B hB hne => ?_⟩
    have hpos : 0 < B.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
    by_contra hne1
    have hgt1 : 1 < B.card := by omega
    have hB_in : B ∈ P.parts.filter (fun C => 1 < C.card) := Finset.mem_filter.mpr ⟨hB, hgt1⟩
    rw [hS, Finset.mem_singleton] at hB_in
    exact hne hB_in
  have huniq : ∀ P : SetPartition n,
      blockType P = (hookPartition n a (by omega) han).parts →
      ∀ S ∈ P.parts, (hSa : S.card = a) → P = subsetToSetPartition S (by omega) := by
    intro P hbt S hS hSa
    rcases hcard_big P hbt with ⟨S', hS', _, hrest⟩
    have hSS' : S = S' := by
      by_contra hne
      have hS1 := hrest S hS hne
      rw [hSa] at hS1
      omega
    subst hSS'
    ext B
    simp only [subsetToSetPartition, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    constructor
    · intro hB
      by_cases hBS : B = S
      · exact Or.inl hBS
      · right
        rcases Finset.card_eq_one.mp (hrest B hB hBS) with ⟨x, rfl⟩
        refine ⟨x, fun hxS => ?_, rfl⟩
        have hdisj := P.supIndep.pairwiseDisjoint hB hS hBS
        change Disjoint {x} S at hdisj
        exact (Finset.disjoint_singleton_left.mp hdisj) hxS
    · rintro (rfl | ⟨x, hxS, rfl⟩)
      · exact hS
      · have hx : x ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ x
        rw [← P.sup_parts, Finset.mem_sup] at hx
        rcases hx with ⟨C, hC, hxC⟩
        have hCS : C ≠ S := fun h => hxS (h ▸ hxC)
        rcases Finset.card_eq_one.mp (hrest C hC hCS) with ⟨y, rfl⟩
        exact (Finset.mem_singleton.mp hxC) ▸ hC
  refine Finset.card_bij
    (fun P _ =>
      let big := P.parts.filter (fun B => 1 < B.card)
      if h : big.Nonempty then h.choose else ∅) ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    rcases hcard_big P hP.1 with ⟨S, hS, hSa, hrest⟩
    have hne : (P.parts.filter (fun B => 1 < B.card)).Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨hS, by omega⟩⟩
    rw [dite_eq_left hne]
    have hch : hne.choose = S := by
      have hm := hne.choose_spec
      by_contra hne'
      have := hrest hne.choose (Finset.mem_filter.mp hm).1 hne'
      have := (Finset.mem_filter.mp hm).2
      omega
    rw [hch]
    exact ⟨hSa, hP.2 S hS⟩
  · intro P₁ hP₁ P₂ hP₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
    rcases hcard_big P₁ hP₁.1 with ⟨S₁, hS₁, hS₁a, hrest₁⟩
    rcases hcard_big P₂ hP₂.1 with ⟨S₂, hS₂, hS₂a, hrest₂⟩
    have hne₁ : (P₁.parts.filter (fun B => 1 < B.card)).Nonempty :=
      ⟨S₁, Finset.mem_filter.mpr ⟨hS₁, by omega⟩⟩
    have hne₂ : (P₂.parts.filter (fun B => 1 < B.card)).Nonempty :=
      ⟨S₂, Finset.mem_filter.mpr ⟨hS₂, by omega⟩⟩
    rw [dite_eq_left hne₁, dite_eq_left hne₂] at heq
    have hc₁ : hne₁.choose = S₁ := by
      have hm := hne₁.choose_spec
      by_contra hne; have := hrest₁ _ (Finset.mem_filter.mp hm).1 hne
      have := (Finset.mem_filter.mp hm).2; omega
    have hc₂ : hne₂.choose = S₂ := by
      have hm := hne₂.choose_spec
      by_contra hne; have := hrest₂ _ (Finset.mem_filter.mp hm).1 hne
      have := (Finset.mem_filter.mp hm).2; omega
    have hS12 : S₁ = S₂ := by rw [← hc₁, ← hc₂, heq]
    rw [huniq P₁ hP₁.1 S₁ hS₁ hS₁a, huniq P₂ hP₂.1 S₂ hS₂ hS₂a]
    simp [hS12]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    let P := subsetToSetPartition S (by omega)
    have hS_not_img : S ∉ (Finset.univ \ S).image (fun x => ({x} : Finset (Fin n))) := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      have : S.card = 1 := by rw [← hx]; simp
      omega
    have hbt : blockType P = (hookPartition n a (by omega) han).parts := by
      unfold blockType P subsetToSetPartition hookPartition
      simp only [Finset.insert_val_of_notMem hS_not_img, Multiset.map_cons, hS.1]
      congr 1
      have hinj : Function.Injective (fun x : Fin n => ({x} : Finset (Fin n))) :=
        fun x y h => Finset.singleton_injective h
      rw [Finset.image_val_of_injOn (fun x _ y _ h => hinj h), Multiset.map_map]
      have hfun : (Finset.card ∘ fun x : Fin n => ({x} : Finset (Fin n))) = fun _ => 1 := by
        ext x; simp
      rw [hfun, Multiset.map_const', ← Finset.card_def, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hS.1]
    have hinc : isBlockIncreasing P w := by
      intro B hB i hi j hj hij
      simp only [P, subsetToSetPartition, Finset.mem_insert, Finset.mem_image] at hB
      rcases hB with rfl | ⟨x, _, rfl⟩
      · exact hS.2 i hi j hj hij
      · have hi' := Finset.mem_singleton.mp hi
        have hj' := Finset.mem_singleton.mp hj
        omega
    have hfilt : P.parts.filter (fun B => 1 < B.card) = {S} := by
      ext B
      simp only [P, subsetToSetPartition, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨x, _, rfl⟩, hgt⟩
        · rfl
        · simp at hgt
      · rintro rfl; exact ⟨Or.inl rfl, by omega⟩
    refine ⟨P, by simp [hbt, hinc], ?_⟩
    have hne : (P.parts.filter (fun B => 1 < B.card)).Nonempty := by rw [hfilt]; simp
    rw [dite_eq_left hne]
    have hm : hne.choose ∈ P.parts.filter (fun B => 1 < B.card) := hne.choose_spec
    have hm' : hne.choose ∈ ({S} : Finset (Finset (Fin n))) := hfilt ▸ hm
    exact Finset.mem_singleton.mp hm'

/-! ### Universal Hook Intertwining Identity in `R[S_n]` -/

/-- The permutation `c_i^{(m+1)} ∈ S_{m+1}` that sends `Fin m` increasingly to `Fin (m+1) \ {i}`
via `i.succAbove` and sends `Fin.last m` to `i`. -/
noncomputable def cPerm {m : ℕ} (i : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective
    (fun x : Fin (m + 1) =>
      if h : x.val < m then i.succAbove ⟨x.val, h⟩ else i)
    (Finite.injective_iff_bijective.mp fun x y hxy => by
      by_cases hx : x.val < m <;> by_cases hy : y.val < m
      · rw [dite_eq_left hx, dite_eq_left hy] at hxy
        have h1 : (⟨x.val, hx⟩ : Fin m) = ⟨y.val, hy⟩ := i.succAbove_right_injective hxy
        exact Fin.ext (Fin.mk.inj h1)
      · rw [dite_eq_left hx, dite_eq_right hy] at hxy
        exact absurd hxy (i.succAbove_ne _)
      · rw [dite_eq_right hx, dite_eq_left hy] at hxy
        exact absurd hxy.symm (i.succAbove_ne _)
      · ext; omega)

lemma cPerm_castSucc {m : ℕ} (i : Fin (m + 1)) (x : Fin m) :
    cPerm i x.castSucc = i.succAbove x := by
  simp [cPerm, x.isLt]

lemma cPerm_last {m : ℕ} (i : Fin (m + 1)) :
    cPerm i (Fin.last m) = i := by
  simp [cPerm]

lemma cPerm_strictMono_lt {m : ℕ} (i : Fin (m + 1)) (x y : Fin m) (hxy : x < y) :
    cPerm i x.castSucc < cPerm i y.castSucc := by
  rw [cPerm_castSucc, cPerm_castSucc]
  exact Fin.strictMono_succAbove i hxy

/-- Standard embedding `S_m ↪ S_{m+1}` fixing `Fin.last m`. -/
noncomputable def embedPerm {m : ℕ} (v : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective
    (fun x : Fin (m + 1) =>
      if h : x.val < m then (v ⟨x.val, h⟩).castSucc else Fin.last m)
    (Finite.injective_iff_bijective.mp fun x y hxy => by
      by_cases hx : x.val < m <;> by_cases hy : y.val < m
      · rw [dite_eq_left hx, dite_eq_left hy] at hxy
        have h1 : (⟨x.val, hx⟩ : Fin m) = ⟨y.val, hy⟩ := v.injective (Fin.castSucc_injective m hxy)
        exact Fin.ext (Fin.mk.inj h1)
      · rw [dite_eq_left hx, dite_eq_right hy] at hxy
        exact absurd (congrArg Fin.val hxy) (by simp; omega)
      · rw [dite_eq_right hx, dite_eq_left hy] at hxy
        exact absurd (congrArg Fin.val hxy) (by simp; omega)
      · ext; omega)

lemma embedPerm_castSucc {m : ℕ} (v : Equiv.Perm (Fin m)) (x : Fin m) :
    embedPerm v x.castSucc = (v x).castSucc := by
  simp [embedPerm, x.isLt]

lemma embedPerm_last {m : ℕ} (v : Equiv.Perm (Fin m)) :
    embedPerm v (Fin.last m) = Fin.last m := by
  simp [embedPerm]

lemma embedPerm_mul {m : ℕ} (u v : Equiv.Perm (Fin m)) :
    embedPerm (u * v) = embedPerm u * embedPerm v := by
  ext x
  by_cases hx : x.val < m
  · have hxeq : x = (⟨x.val, hx⟩ : Fin m).castSucc := Fin.ext rfl
    rw [hxeq]
    simp only [Equiv.Perm.mul_apply, embedPerm_castSucc]
  · have hxeq : x = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [hxeq]
    simp only [Equiv.Perm.mul_apply, embedPerm_last]

lemma embedPerm_one {m : ℕ} : embedPerm (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x
  by_cases hx : x.val < m
  · have hxeq : x = (⟨x.val, hx⟩ : Fin m).castSucc := Fin.ext rfl
    rw [hxeq]
    simp only [embedPerm_castSucc, Equiv.Perm.one_apply]
  · have hxeq : x = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [hxeq]
    simp only [embedPerm_last, Equiv.Perm.one_apply]

lemma embedPerm_inv {m : ℕ} (v : Equiv.Perm (Fin m)) :
    embedPerm v⁻¹ = (embedPerm v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← embedPerm_mul, inv_mul_cancel, embedPerm_one]

lemma embedPerm_injective {m : ℕ} : Function.Injective (@embedPerm m) := by
  intro u v h
  ext x
  have hx := congrArg (fun p : Equiv.Perm (Fin (m + 1)) => (p x.castSucc).val) h
  simpa [embedPerm_castSucc] using hx

/-- Every `w ∈ S_{m+1}` factors uniquely as `cPerm (w (Fin.last m)) * embedPerm v`. -/
lemma perm_factor_cPerm {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) :
    ∃! p : Fin (m + 1) × Equiv.Perm (Fin m), w = cPerm p.1 * embedPerm p.2 := by
  let i : Fin (m + 1) := w (Fin.last m)
  let u : Equiv.Perm (Fin (m + 1)) := (cPerm i)⁻¹ * w
  have hu_last : u (Fin.last m) = Fin.last m := by
    simp only [u, Equiv.Perm.mul_apply]
    have : w (Fin.last m) = cPerm i (Fin.last m) := (cPerm_last i).symm
    rw [this]
    exact (cPerm i).symm_apply_apply (Fin.last m)
  have hu_lt : ∀ x : Fin m, (u x.castSucc).val < m := by
    intro x
    have hne : u x.castSucc ≠ Fin.last m := by
      rw [← hu_last]
      intro h
      have := u.injective h
      exact Fin.castSucc_ne_last x this
    have hlt := (u x.castSucc).isLt
    have hval : (u x.castSucc).val ≠ m := fun h => hne (Fin.ext h)
    omega
  let f : Fin m → Fin m := fun x => ⟨(u x.castSucc).val, hu_lt x⟩
  have hfinj : Function.Injective f := by
    intro x y h
    have hval : (u x.castSucc).val = (u y.castSucc).val := Fin.mk.inj h
    have h1 : u x.castSucc = u y.castSucc := Fin.ext hval
    exact Fin.castSucc_injective m (u.injective h1)
  let v : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have huv : embedPerm v = u := by
    ext x
    by_cases hx : x.val < m
    · have hxeq : x = (⟨x.val, hx⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hxeq, embedPerm_castSucc]
      simp [v, f]
    · have hxeq : x = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hxeq, embedPerm_last, hu_last]
  have hcu : cPerm i * u = w := mul_inv_cancel_left (cPerm i) w
  refine ⟨(i, v), ?_, ?_⟩
  · simpa [huv] using hcu.symm
  · rintro ⟨j, v'⟩ hw
    have hij : j = i := by
      dsimp only [i]
      rw [hw, Equiv.Perm.mul_apply, embedPerm_last, cPerm_last]
    have hv' : embedPerm v' = embedPerm v := by
      have : cPerm i * embedPerm v' = cPerm i * embedPerm v := by
        rw [← hij, ← hw, hij, huv, hcu]
      exact mul_left_cancel this
    exact Prod.ext hij (embedPerm_injective hv')

/-- Group algebra embedding `ι : R[S_m] → R[S_{m+1}]`. -/
noncomputable def embedAlg (R : Type*) [Semiring R] {m : ℕ}
    (x : MonoidAlgebra R (Equiv.Perm (Fin m))) : MonoidAlgebra R (Equiv.Perm (Fin (m + 1))) :=
  ∑ v : Equiv.Perm (Fin m), MonoidAlgebra.single (embedPerm v) (x.coeff v)

lemma embedAlg_mul (R : Type*) [CommSemiring R] {m : ℕ}
    (x y : MonoidAlgebra R (Equiv.Perm (Fin m))) :
    embedAlg R (x * y) = embedAlg R x * embedAlg R y := by
  classical
  have hcoeff : ∀ (z : MonoidAlgebra R (Equiv.Perm (Fin m))) (w : Equiv.Perm (Fin (m + 1))),
      (embedAlg R z).coeff w = if h : ∃ u, embedPerm u = w then z.coeff h.choose else 0 := by
    intro z w
    unfold embedAlg
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single h.choose]
      · simp [h.choose_spec]
      · intro c _ hc
        have hne : embedPerm c ≠ w := fun heq => hc (embedPerm_injective (heq.trans h.choose_spec.symm))
        simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · exact Finset.sum_eq_zero fun c _ => ite_eq_right (fun heq => h ⟨c, heq⟩)
  have hcoeff_emb : ∀ (z : MonoidAlgebra R (Equiv.Perm (Fin m))) (u : Equiv.Perm (Fin m)),
      (embedAlg R z).coeff (embedPerm u) = z.coeff u := by
    intro z u
    rw [hcoeff]
    have hex : ∃ c, embedPerm c = embedPerm u := ⟨u, rfl⟩
    rw [dite_eq_left hex, embedPerm_injective hex.choose_spec]
  ext w
  rw [monoidAlgebra_coeff_mul_univ]
  by_cases hw : ∃ v : Equiv.Perm (Fin m), embedPerm v = w
  · rcases hw with ⟨v, rfl⟩
    rw [hcoeff_emb, monoidAlgebra_coeff_mul_univ]
    symm
    have hsub : (∑ a : Equiv.Perm (Fin (m + 1)),
        (embedAlg R x).coeff a * (embedAlg R y).coeff (a⁻¹ * embedPerm v)) =
        ∑ a ∈ Finset.univ.image (@embedPerm m),
          (embedAlg R x).coeff a * (embedAlg R y).coeff (a⁻¹ * embedPerm v) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hnot : ¬ ∃ u, embedPerm u = a := fun ⟨u, hu⟩ => ha (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
      rw [hcoeff x a, dite_eq_right hnot, zero_mul]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => embedPerm_injective h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← embedPerm_inv, ← embedPerm_mul, hcoeff_emb, hcoeff_emb]
  · rw [hcoeff _ w, dite_eq_right hw]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : ∃ u : Equiv.Perm (Fin m), embedPerm u = a
    · rcases ha with ⟨u, rfl⟩
      have hnot : ¬ ∃ c, embedPerm c = (embedPerm u)⁻¹ * w := by
        rintro ⟨c, hc⟩
        apply hw
        refine ⟨u * c, ?_⟩
        rw [embedPerm_mul, hc, mul_inv_cancel_left]
      rw [hcoeff y, dite_eq_right hnot, mul_zero]
    · rw [hcoeff x a, dite_eq_right ha, zero_mul]

lemma starAlg_embedAlg {R : Type*} [Semiring R] {m : ℕ}
    (x : MonoidAlgebra R (Equiv.Perm (Fin m))) :
    starAlg (embedAlg R x) = embedAlg R (starAlg x) := by
  ext w
  rw [starAlg_coeff]
  unfold embedAlg
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply, starAlg_coeff]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun v => ?_
  simp only [Equiv.inv_apply, embedPerm_inv]
  have hiff : embedPerm v = w⁻¹ ↔ (embedPerm v)⁻¹ = w := by
    constructor <;> intro h
    · rw [← inv_inv w, ← h]
    · rw [← h, inv_inv]
  simp [hiff]

/-- The bottom-to-random element `t_{m+1} = ∑_{i : Fin (m+1)} cPerm i ∈ R[S_{m+1}]`. -/
noncomputable def tElem (R : Type*) [Semiring R] (m : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin (m + 1))) :=
  ∑ i : Fin (m + 1), MonoidAlgebra.single (cPerm i) (1 : R)

/-- The Jucys-Murphy element `J_{m+1} = ∑_{i : Fin m} swap(i, last) ∈ R[S_{m+1}]`. -/
noncomputable def jmElem (R : Type*) [Semiring R] (m : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin (m + 1))) :=
  ∑ i : Fin m, MonoidAlgebra.single (Equiv.swap i.castSucc (Fin.last m)) (1 : R)

lemma starAlg_jmElem (R : Type*) [Semiring R] (m : ℕ) :
    starAlg (jmElem R m) = jmElem R m := by
  ext w
  rw [starAlg_coeff]
  unfold jmElem
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : Equiv.swap i.castSucc (Fin.last m) = w⁻¹ ↔
      Equiv.swap i.castSucc (Fin.last m) = w := by
    constructor <;> intro h
    · rw [← inv_inv w, ← h, Equiv.Perm.inv_def, Equiv.symm_swap]
    · rw [← h, Equiv.Perm.inv_def, Equiv.symm_swap]
  simp [hiff]

/-- `J_{m+1}` commutes with every element of `embedAlg R (R[S_m])`. -/
lemma jmElem_comm_embedAlg (R : Type*) [CommSemiring R] {m : ℕ}
    (x : MonoidAlgebra R (Equiv.Perm (Fin m))) :
    jmElem R m * embedAlg R x = embedAlg R x * jmElem R m := by
  classical
  have hconj : ∀ (v : Equiv.Perm (Fin m)) (i : Fin m),
      Equiv.swap i.castSucc (Fin.last m) * embedPerm v =
      embedPerm v * Equiv.swap (v⁻¹ i).castSucc (Fin.last m) := by
    intro v i
    ext y
    by_cases hy : y.val < m
    · have hyeq : y = (⟨y.val, hy⟩ : Fin m).castSucc := Fin.ext rfl
      set z : Fin m := ⟨y.val, hy⟩
      rw [hyeq]
      simp only [Equiv.Perm.mul_apply, embedPerm_castSucc]
      by_cases hzi : z = v⁻¹ i
      · rw [hzi]
        have hv : v (v⁻¹ i) = i := v.apply_symm_apply i
        rw [hv, Equiv.swap_apply_left, Equiv.swap_apply_left, embedPerm_last]
      · have hvzi : v z ≠ i := fun h => hzi (by rw [← h]; exact (v.symm_apply_apply z).symm)
        have h1 : (v z).castSucc ≠ i.castSucc := fun h => hvzi (Fin.castSucc_injective m h)
        have h2 : (v z).castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
        have h3 : z.castSucc ≠ (v⁻¹ i).castSucc := fun h => hzi (Fin.castSucc_injective m h)
        have h4 : z.castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4,
          embedPerm_castSucc]
    · have hyeq : y = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hyeq]
      simp [embedPerm_last, embedPerm_castSucc]
  unfold jmElem embedAlg
  rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Fintype.sum_equiv v.symm _ _ fun i => ?_
  change MonoidAlgebra.single (Equiv.swap i.castSucc (Fin.last m) * embedPerm v) (x.coeff v) =
    MonoidAlgebra.single (embedPerm v * Equiv.swap (v⁻¹ i).castSucc (Fin.last m)) (x.coeff v)
  rw [hconj v i]

/-- Coefficient formula for `tElem R m * embedAlg R x`. -/
lemma tElem_mul_embedAlg_coeff (R : Type*) [CommSemiring R] {m : ℕ}
    (x : MonoidAlgebra R (Equiv.Perm (Fin m))) (i : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    (tElem R m * embedAlg R x).coeff (cPerm i * embedPerm v) = x.coeff v := by
  classical
  unfold tElem embedAlg
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro u _ hu
      have hne : cPerm i * embedPerm u ≠ cPerm i * embedPerm v :=
        fun h => hu (embedPerm_injective (mul_left_cancel h))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : cPerm j * embedPerm u ≠ cPerm i * embedPerm v := by
      intro h
      have hlast := congrArg (fun p : Equiv.Perm (Fin (m + 1)) => p (Fin.last m)) h
      simp only [Equiv.Perm.mul_apply, embedPerm_last, cPerm_last] at hlast
      exact hj hlast
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Identity 1 (`hook_factor_tn`):**
For every `m : ℕ` and `1 ≤ k ≤ m + 1`,
`k • R_{m+1, k} = t_{m+1} * ι(R_{m, k-1}) * t_{m+1}^*` in `R[S_{m+1}]`. -/
theorem hook_factor_tn (R : Type*) [CommSemiring R] (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    (k : R) • R_hook R (m + 1) k =
      tElem R m * embedAlg R (R_hook R m (k - 1)) * starAlg (tElem R m) := by
  classical
  ext w
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, R_hook_coeff, ite_eq_left hkm]
  rw [monoidAlgebra_coeff_mul_univ]
  have hstar_t : ∀ u : Equiv.Perm (Fin (m + 1)),
      (starAlg (tElem R m)).coeff u = ∑ j : Fin (m + 1), if (cPerm j)⁻¹ = u then (1 : R) else 0 := by
    intro u
    rw [starAlg_coeff]
    unfold tElem
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.single_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : cPerm j = u⁻¹ ↔ (cPerm j)⁻¹ = u := by
      constructor <;> intro h
      · rw [← inv_inv u, ← h]
      · rw [← h, inv_inv]
    simp [hiff]
  simp_rw [hstar_t, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (m + 1),
      (∑ a : Equiv.Perm (Fin (m + 1)),
        (tElem R m * embedAlg R (R_hook R m (k - 1))).coeff a *
          if (cPerm j)⁻¹ = a⁻¹ * w then (1 : R) else 0) =
      (tElem R m * embedAlg R (R_hook R m (k - 1))).coeff (w * cPerm j) := by
    intro j
    rw [Finset.sum_eq_single (w * cPerm j)]
    · have heq : (cPerm j)⁻¹ = (w * cPerm j)⁻¹ * w := by group
      rw [ite_eq_left heq, mul_one]
    · intro a _ ha
      have hne : (cPerm j)⁻¹ ≠ a⁻¹ * w := by
        intro h
        apply ha
        calc a = w * ((a⁻¹ * w)⁻¹) := by group
          _ = w * cPerm j := by rw [← h, inv_inv]
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  -- Evaluate each summand (tElem * embedAlg R_{m, k-1}).coeff (w * cPerm j)
  have hterm : ∀ j : Fin (m + 1),
      (tElem R m * embedAlg R (R_hook R m (k - 1))).coeff (w * cPerm j) =
      (((Finset.univ : Finset (Finset (Fin (m + 1)))).filter
        (fun S => S.card = m + 1 - k ∧ isSubsetIncreasing S w ∧ j ∉ S)).card : R) := by
    intro j
    rcases (perm_factor_cPerm (w * cPerm j)).exists with ⟨⟨i, v⟩, hfac⟩
    rw [hfac, tElem_mul_embedAlg_coeff, R_hook_coeff, ite_eq_left (by omega)]
    congr 1
    unfold hookCount
    have hsub : m - (k - 1) = m + 1 - k := by omega
    rw [hsub]
    -- Bijection between subsets T ⊆ Fin m (card = m+1-k, v inc on T) and S ⊆ Fin (m+1) (card = m+1-k, w inc on S, j ∉ S)
    -- via T ↦ T.map j.succAboveEmb!
    refine Finset.card_bij (fun T _ => T.map j.succAboveEmb) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      refine ⟨by rw [Finset.card_map, hT.1], ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
        have hab : a < b := (Fin.strictMono_succAbove j).lt_iff_lt.mp hxy
        have hvab : v a < v b := hT.2 a ha b hb hab
        have h1 : ∀ z : Fin m, w (j.succAbove z) = cPerm i (v z).castSucc := by
          intro z
          have hz := congrArg (fun p : Equiv.Perm (Fin (m + 1)) => p z.castSucc) hfac
          simpa [Equiv.Perm.mul_apply, cPerm_castSucc, embedPerm_castSucc] using hz
        simp only [Fin.succAboveEmb_apply, h1]
        exact cPerm_strictMono_lt i (v a) (v b) hvab
      · intro hmem
        rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩
        exact j.succAbove_ne a ha
    · intro T₁ _ T₂ _ h
      exact Finset.map_injective _ h
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      let T : Finset (Fin m) := Finset.univ.filter (fun a => j.succAbove a ∈ S)
      have hmapT : T.map j.succAboveEmb = S := by
        ext x
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.succAboveEmb_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hx
          have hne : x ≠ j := fun h => hS.2.2 (h ▸ hx)
          rcases Fin.exists_succAbove_eq hne with ⟨a, rfl⟩
          exact ⟨a, hx, rfl⟩
      refine ⟨T, ?_, hmapT⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [← Finset.card_map j.succAboveEmb, hmapT, hS.1], ?_⟩
      intro a ha b hb hab
      have haS : j.succAbove a ∈ S := (Finset.mem_filter.mp ha).2
      have hbS : j.succAbove b ∈ S := (Finset.mem_filter.mp hb).2
      have hltS : w (j.succAbove a) < w (j.succAbove b) :=
        hS.2.1 _ haS _ hbS (Fin.strictMono_succAbove j hab)
      have h1 : ∀ z : Fin m, w (j.succAbove z) = cPerm i (v z).castSucc := by
        intro z
        have hz := congrArg (fun p : Equiv.Perm (Fin (m + 1)) => p z.castSucc) hfac
        simpa [Equiv.Perm.mul_apply, cPerm_castSucc, embedPerm_castSucc] using hz
      rw [h1 a, h1 b] at hltS
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
      · exact (ne_of_lt hab) (v.injective heq.symm)
      · exact not_lt_of_gt hltS (cPerm_strictMono_lt i (v b) (v a) hgt)
  simp_rw [hterm]
  rw [← Nat.cast_sum]
  norm_cast
  -- Double count pairs (j, S) with S.card = m+1-k, w inc on S, j ∉ S: each S has exactly k elements j ∉ S!
  set Good := (Finset.univ : Finset (Finset (Fin (m + 1)))).filter
    (fun S => S.card = m + 1 - k ∧ isSubsetIncreasing S w)
  have hdouble :
      (∑ j : Fin (m + 1), ((Finset.univ : Finset (Finset (Fin (m + 1)))).filter
        (fun S => S.card = m + 1 - k ∧ isSubsetIncreasing S w ∧ j ∉ S)).card) =
      ∑ S ∈ Good, (Finset.univ.filter (fun j : Fin (m + 1) => j ∉ S)).card := by
    have hL : ∀ j : Fin (m + 1),
        ((Finset.univ : Finset (Finset (Fin (m + 1)))).filter
          (fun S => S.card = m + 1 - k ∧ isSubsetIncreasing S w ∧ j ∉ S)).card =
        ∑ S ∈ Good, if j ∉ S then 1 else 0 := by
      intro j
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1
      ext S
      simp [Good, and_assoc]
    simp_rw [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hdouble]
  have hconst : ∀ S ∈ Good, (Finset.univ.filter (fun j : Fin (m + 1) => j ∉ S)).card = k := by
    intro S hS
    have hSc : S.card = m + 1 - k := (Finset.mem_filter.mp hS).2.1
    have hEq : Finset.univ.filter (fun j : Fin (m + 1) => j ∉ S) = Finset.univ \ S := by
      ext j; simp
    rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hSc]
    omega
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- **Identity 2 (`hook_intertwine_tn`):**
For every `m : ℕ` and `1 ≤ k ≤ m + 1`,
`R_{m+1, k} * t_{m+1} = t_{m+1} * (ι(R_{m, k}) + ((m + 2 - k) + J_{m+1}) * ι(R_{m, k-1}))`
in `R[S_{m+1}]`. -/
theorem hook_intertwine_tn (R : Type*) [CommSemiring R] (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    R_hook R (m + 1) k * tElem R m =
      tElem R m *
        (embedAlg R (R_hook R m k) +
          (((m + 2 - k : ℕ) : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin (m + 1)))) + jmElem R m) *
            embedAlg R (R_hook R m (k - 1))) := by
  classical
  -- Prove the Nat coefficient identity at every w ∈ S_{m+1}
  -- First factor w = cPerm j0 * embedPerm v!
  ext w
  rcases (perm_factor_cPerm w).exists with ⟨⟨j0, v⟩, hw⟩
  -- Rewrite LHS coeff
  have hLHS : (R_hook R (m + 1) k * tElem R m).coeff w =
      ∑ i : Fin (m + 1), (hookCount (m + 1) k (w * (cPerm i)⁻¹) : R) := by
    rw [monoidAlgebra_coeff_mul_univ]
    unfold tElem
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.single_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (w * (cPerm i)⁻¹)]
    · have h1 : cPerm i = (w * (cPerm i)⁻¹)⁻¹ * w := by group
      rw [ite_eq_left h1, mul_one, R_hook_coeff, ite_eq_left hkm]
    · intro a _ ha
      have hne : cPerm i ≠ a⁻¹ * w := by
        intro h; apply ha
        calc a = w * (a⁻¹ * w)⁻¹ := by group
          _ = w * (cPerm i)⁻¹ := by rw [← h]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite RHS coeff
  have hRHS :
      (tElem R m *
        (embedAlg R (R_hook R m k) +
          (((m + 2 - k : ℕ) : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin (m + 1)))) + jmElem R m) *
            embedAlg R (R_hook R m (k - 1)))).coeff w =
      (if k ≤ m then (hookCount m k v : R) else 0) +
      ((m + 2 - k : ℕ) : R) * (hookCount m (k - 1) v : R) +
      ∑ y : Fin m, (hookCount m (k - 1)
        (perm_factor_cPerm (w * Equiv.swap y.castSucc (Fin.last m))).exists.choose.2 : R) := by
    -- Distribute multiplication on RHS
    rw [mul_add, add_mul, mul_add, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm]
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.coe_add,
      Finsupp.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← add_assoc]
    congr 1
    · rw [hw, tElem_mul_embedAlg_coeff, tElem_mul_embedAlg_coeff, R_hook_coeff, R_hook_coeff,
        ite_eq_left (by omega : k - 1 ≤ m)]
    · -- Last term: (tElem * (jmElem * embedAlg R_{m, k-1})).coeff w
      rw [jmElem_comm_embedAlg, ← mul_assoc, monoidAlgebra_coeff_mul_univ]
      unfold jmElem
      simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.single_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (w * Equiv.swap y.castSucc (Fin.last m))]
      · have h1 : Equiv.swap y.castSucc (Fin.last m) =
            (w * Equiv.swap y.castSucc (Fin.last m))⁻¹ * w := by
          rw [mul_inv_rev, mul_assoc, Equiv.Perm.inv_def, Equiv.symm_swap]
          group
        rw [ite_eq_left h1, mul_one]
        have hfac := (perm_factor_cPerm (w * Equiv.swap y.castSucc (Fin.last m))).exists.choose_spec
        set p := (perm_factor_cPerm (w * Equiv.swap y.castSucc (Fin.last m))).exists.choose
        rw [hfac, tElem_mul_embedAlg_coeff, R_hook_coeff, ite_eq_left (by omega)]
      · intro a _ ha
        have hne : Equiv.swap y.castSucc (Fin.last m) ≠ a⁻¹ * w := by
          intro h; apply ha
          calc a = w * (a⁻¹ * w)⁻¹ := by group
            _ = w * (Equiv.swap y.castSucc (Fin.last m))⁻¹ := by rw [← h]
            _ = w * Equiv.swap y.castSucc (Fin.last m) := by
              rw [Equiv.Perm.inv_def, Equiv.symm_swap]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS, hRHS]
  -- Now prove the pure Nat identity!
  suffices hnat :
      ∑ i : Fin (m + 1), hookCount (m + 1) k (w * (cPerm i)⁻¹) =
      (if k ≤ m then hookCount m k v else 0) +
      (m + 2 - k) * hookCount m (k - 1) v +
      ∑ y : Fin m, hookCount m (k - 1)
        (perm_factor_cPerm (w * Equiv.swap y.castSucc (Fin.last m))).exists.choose.2 by
    have hcast := congrArg (fun n : ℕ => (n : R)) hnat
    simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, apply_ite (Nat.cast (R := R))] using hcast
  -- Step 1: Note that for any p = cPerm j * embedPerm u, u is increasing on T ⊆ Fin m iff
  -- p is increasing on T.map Fin.castSuccEmb!
  have hinc_embed : ∀ (j : Fin (m + 1)) (u : Equiv.Perm (Fin m)) (T : Finset (Fin m)),
      isSubsetIncreasing T u ↔
      isSubsetIncreasing (T.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) (cPerm j * embedPerm u) := by
    intro j u T
    constructor
    · intro h x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      simp only [Function.Embedding.coeFn_mk, Equiv.Perm.mul_apply, embedPerm_castSucc] at hxy ⊢
      exact cPerm_strictMono_lt j (u a) (u b) (h a ha b hb (Fin.castSucc_lt_castSucc_iff.mp hxy))
    · intro h a ha b hb hab
      have hlt := h a.castSucc (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        b.castSucc (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (Fin.castSucc_lt_castSucc_iff.mpr hab)
      simp only [Equiv.Perm.mul_apply, embedPerm_castSucc] at hlt
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
      · exact (ne_of_lt hab) (u.injective heq.symm)
      · exact not_lt_of_gt hlt (cPerm_strictMono_lt j (u b) (u a) hgt)
  -- Step 2: Split LHS over i : Fin (m+1) into Case A (last ∉ S') and Case B (last ∈ S'),
  -- where S' = (cPerm i)⁻¹(S)!
  -- Note: w * (cPerm i)⁻¹ is increasing on S iff for all x, y ∈ S', cPerm i x < cPerm i y → w x < w y!
  have hLHS_split :
      (∑ i : Fin (m + 1), hookCount (m + 1) k (w * (cPerm i)⁻¹)) =
      (m + 1) * hookCount m (k - 1) v +
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin m))).filter
          (fun T => T.card = m - k ∧ isSubsetIncreasing T v),
        if k ≤ m then
          (Finset.univ.filter (fun i : Fin (m + 1) =>
            ∀ x ∈ T, (i.succAbove x < i ↔ w x.castSucc < w (Fin.last m)))).card
        else 0 := by
    have hterm : ∀ i : Fin (m + 1),
        hookCount (m + 1) k (w * (cPerm i)⁻¹) =
        hookCount m (k - 1) v +
        (if k ≤ m then
          ((Finset.univ : Finset (Finset (Fin m))).filter
            (fun T => T.card = m - k ∧ isSubsetIncreasing T v ∧
              ∀ x ∈ T, (i.succAbove x < i ↔ w x.castSucc < w (Fin.last m)))).card
        else 0) := by
      intro i
      unfold hookCount
      -- Map S ↦ S' = S.map (cPerm i)⁻¹.toEmbedding
      have hbij1 :
          ((Finset.univ : Finset (Finset (Fin (m + 1)))).filter
            (fun S => S.card = m + 1 - k ∧ isSubsetIncreasing S (w * (cPerm i)⁻¹))).card =
          ((Finset.univ : Finset (Finset (Fin (m + 1)))).filter
            (fun S' => S'.card = m + 1 - k ∧
              ∀ a ∈ S', ∀ b ∈ S', cPerm i a < cPerm i b → w a < w b)).card := by
        refine Finset.card_bij (fun S _ => S.map (cPerm i)⁻¹.toEmbedding) ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          refine ⟨by rw [Finset.card_map, hS.1], ?_⟩
          intro a ha b hb hab
          rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
          rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
          simp only [Equiv.toEmbedding_apply] at hab ⊢
          have h1 : (cPerm i) ((cPerm i)⁻¹ x) = x := (cPerm i).apply_symm_apply x
          have h2 : (cPerm i) ((cPerm i)⁻¹ y) = y := (cPerm i).apply_symm_apply y
          rw [h1, h2] at hab
          simpa [Equiv.Perm.mul_apply] using hS.2 x hx y hy hab
        · intro S₁ _ S₂ _ h; exact Finset.map_injective _ h
        · intro S' hS'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
          refine ⟨S'.map (cPerm i).toEmbedding, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by rw [Finset.card_map, hS'.1], ?_⟩
            intro x hx y hy hxy
            rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
            rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
            simp only [Equiv.toEmbedding_apply, Equiv.Perm.mul_apply] at hxy ⊢
            have h1 : (cPerm i)⁻¹ ((cPerm i) a) = a := (cPerm i).symm_apply_apply a
            have h2 : (cPerm i)⁻¹ ((cPerm i) b) = b := (cPerm i).symm_apply_apply b
            rw [h1, h2]
            exact hS'.2 a ha b hb hxy
          · ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
            · intro hx; exact ⟨cPerm i x, ⟨x, hx, rfl⟩, by simp⟩
      rw [hbij1]
      -- Split into Fin.last m ∉ S' (Case A) and Fin.last m ∈ S' (Case B)
      set All := (Finset.univ : Finset (Finset (Fin (m + 1)))).filter
        (fun S' => S'.card = m + 1 - k ∧
          ∀ a ∈ S', ∀ b ∈ S', cPerm i a < cPerm i b → w a < w b)
      rw [← Finset.card_filter_add_card_filter_not (s := All) (p := fun S' => Fin.last m ∉ S')]
      congr 1
      · -- Case A: Fin.last m ∉ S' corresponds to T ⊆ Fin m of card m - (k - 1) = m + 1 - k with v inc on T!
        have hsub : m - (k - 1) = m + 1 - k := by omega
        rw [hsub]
        refine Finset.card_bij (fun S' _ => Finset.univ.filter (fun a : Fin m => a.castSucc ∈ S')) ?_ ?_ ?_
        · intro S' hS'
          simp only [All, Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
          have hmap : (Finset.univ.filter (fun a : Fin m => a.castSucc ∈ S')).map
              ⟨Fin.castSucc, Fin.castSucc_injective m⟩ = S' := by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hx
              have hne : x ≠ Fin.last m := fun h => hS'.2 (h ▸ hx)
              have hlt : x.val < m := by
                have := x.isLt
                have : x.val ≠ m := fun h => hne (Fin.ext h)
                omega
              exact ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩
          refine ⟨by rw [← Finset.card_map ⟨Fin.castSucc, Fin.castSucc_injective m⟩, hmap, hS'.1.1], ?_⟩
          rw [hinc_embed j0 v, ← hw, hmap]
          intro x hx y hy hxy
          have hxlt : x.val < m := by
            have hne : x ≠ Fin.last m := fun h => hS'.2 (h ▸ hx)
            have := x.isLt; have : x.val ≠ m := fun h => hne (Fin.ext h); omega
          have hylt : y.val < m := by
            have hne : y ≠ Fin.last m := fun h => hS'.2 (h ▸ hy)
            have := y.isLt; have : y.val ≠ m := fun h => hne (Fin.ext h); omega
          have hxeq : x = (⟨x.val, hxlt⟩ : Fin m).castSucc := Fin.ext rfl
          have hyeq : y = (⟨y.val, hylt⟩ : Fin m).castSucc := Fin.ext rfl
          have hci : cPerm i x < cPerm i y := by
            rw [hxeq, hyeq]
            exact cPerm_strictMono_lt i _ _ hxy
          exact hS'.1.2 x hx y hy hci
        · intro S₁ hS₁ S₂ hS₂ h
          simp only [All, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
          ext x
          by_cases hx : x = Fin.last m
          · subst hx; simp [hS₁.2, hS₂.2]
          · have hlt : x.val < m := by
              have := x.isLt; have : x.val ≠ m := fun h' => hx (Fin.ext h'); omega
            have hmem := Finset.ext_iff.mp h ⟨x.val, hlt⟩
            simpa using hmem
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          let S' := T.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩
          refine ⟨S', ?_, ?_⟩
          · simp only [All, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨by rw [Finset.card_map, hT.1], ?_⟩, ?_⟩
            · intro a ha b hb hab
              rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
              rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
              simp only [Function.Embedding.coeFn_mk] at hab ⊢
              have hxy : x < y := by
                rw [cPerm_castSucc, cPerm_castSucc] at hab
                exact (Fin.strictMono_succAbove i).lt_iff_lt.mp hab
              have hvxy := hT.2 x hx y hy hxy
              have hinc := (hinc_embed j0 v T).mp hT.2
              rw [← hw] at hinc
              exact hinc x.castSucc (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
                y.castSucc (Finset.mem_map.mpr ⟨y, hy, rfl⟩) (Fin.castSucc_lt_castSucc_iff.mpr hxy)
            · intro hmem
              rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
              exact Fin.castSucc_ne_last x hx
          · ext x
            simp [S']
      · -- Case B: Fin.last m ∈ S' (impossible when k = m + 1 since |S'| = 0!)
        by_cases hkm' : k ≤ m
        · rw [ite_eq_left hkm']
          refine Finset.card_bij (fun S' _ => Finset.univ.filter (fun a : Fin m => a.castSucc ∈ S')) ?_ ?_ ?_
          · intro S' hS'
            simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS' ⊢
            have hmap : insert (Fin.last m) ((Finset.univ.filter (fun a : Fin m => a.castSucc ∈ S')).map
                ⟨Fin.castSucc, Fin.castSucc_injective m⟩) = S' := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and, Function.Embedding.coeFn_mk]
              constructor
              · rintro (rfl | ⟨a, ha, rfl⟩)
                · exact hS'.2
                · exact ha
              · intro hx
                by_cases hlast : x = Fin.last m
                · exact Or.inl hlast
                · right
                  have hlt : x.val < m := by
                    have := x.isLt; have : x.val ≠ m := fun h => hlast (Fin.ext h); omega
                  exact ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩
            have hnotlast : Fin.last m ∉ (Finset.univ.filter (fun a : Fin m => a.castSucc ∈ S')).map
                ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
              intro hm; rcases Finset.mem_map.mp hm with ⟨a, _, ha⟩
              exact Fin.castSucc_ne_last a ha
            have hTcard : (Finset.univ.filter (fun a : Fin m => a.castSucc ∈ S')).card = m - k := by
              have := congrArg Finset.card hmap
              rw [Finset.card_insert_of_notMem hnotlast, Finset.card_map, hS'.1.1] at this
              omega
            refine ⟨hTcard, ?_, ?_⟩
            · rw [hinc_embed j0 v, ← hw]
              intro x hx y hy hxy
              rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
              rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
              simp only [Function.Embedding.coeFn_mk] at hxy ⊢
              exact hS'.1.2 a.castSucc (Finset.mem_filter.mp ha).2
                b.castSucc (Finset.mem_filter.mp hb).2
                (cPerm_strictMono_lt i a b (Fin.castSucc_lt_castSucc_iff.mp hxy))
            · intro x hx
              have hxS : x.castSucc ∈ S' := hx
              constructor
              · intro hlt
                have hci : cPerm i x.castSucc < cPerm i (Fin.last m) := by
                  rw [cPerm_castSucc, cPerm_last]; exact hlt
                exact hS'.1.2 x.castSucc hxS (Fin.last m) hS'.2 hci
              · intro hlt
                by_contra hge
                have hgt : i < i.succAbove x := lt_of_le_of_ne (not_lt.mp hge) (i.succAbove_ne x).symm
                have hci : cPerm i (Fin.last m) < cPerm i x.castSucc := by
                  rw [cPerm_castSucc, cPerm_last]; exact hgt
                exact not_lt_of_gt hlt (hS'.1.2 (Fin.last m) hS'.2 x.castSucc hxS hci)
          · intro S₁ hS₁ S₂ hS₂ h
            simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS₁ hS₂
            ext x
            by_cases hx : x = Fin.last m
            · subst hx; simp [hS₁.2, hS₂.2]
            · have hlt : x.val < m := by
                have := x.isLt; have : x.val ≠ m := fun h' => hx (Fin.ext h'); omega
              have hmem := Finset.ext_iff.mp h ⟨x.val, hlt⟩
              simpa using hmem
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            let S' := insert (Fin.last m) (T.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
            have hnotlast : Fin.last m ∉ T.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
              intro hm; rcases Finset.mem_map.mp hm with ⟨a, _, ha⟩
              exact Fin.castSucc_ne_last a ha
            refine ⟨S', ?_, ?_⟩
            · simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
              refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
              · rw [Finset.card_insert_of_notMem hnotlast, Finset.card_map, hT.1]; omega
              · intro a ha b hb hab
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact absurd hab (lt_irrefl _)
                · rcases Finset.mem_map.mp hb' with ⟨y, hy, rfl⟩
                  simp only [Function.Embedding.coeFn_mk, cPerm_last, cPerm_castSucc] at hab ⊢
                  have hnot : ¬ (i.succAbove y < i) := not_lt_of_gt hab
                  have hnotw : ¬ (w y.castSucc < w (Fin.last m)) := mt (hT.2.2 y hy).mpr hnot
                  have hne : w (Fin.last m) ≠ w y.castSucc :=
                    fun h => Fin.castSucc_ne_last y (w.injective h.symm)
                  exact lt_of_le_of_ne (not_lt.mp hnotw) hne
                · rcases Finset.mem_map.mp ha' with ⟨x, hx, rfl⟩
                  simp only [Function.Embedding.coeFn_mk, cPerm_last, cPerm_castSucc] at hab ⊢
                  exact (hT.2.2 x hx).mp hab
                · rcases Finset.mem_map.mp ha' with ⟨x, hx, rfl⟩
                  rcases Finset.mem_map.mp hb' with ⟨y, hy, rfl⟩
                  simp only [Function.Embedding.coeFn_mk, cPerm_castSucc] at hab ⊢
                  have hxy : x < y := (Fin.strictMono_succAbove i).lt_iff_lt.mp hab
                  have hinc := (hinc_embed j0 v T).mp hT.2.1
                  rw [← hw] at hinc
                  exact hinc x.castSucc (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
                    y.castSucc (Finset.mem_map.mpr ⟨y, hy, rfl⟩) (Fin.castSucc_lt_castSucc_iff.mpr hxy)
            · ext x
              simp [S', Fin.castSucc_ne_last]
        · rw [ite_eq_right hkm']
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro S' hS'
          simp only [All, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
          have h0 : S'.card = 0 := by omega
          rw [Finset.card_eq_zero.mp h0]
          simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    congr 1
    by_cases hkm' : k ≤ m
    · simp only [ite_eq_left hkm']
      have h1 : ∀ i : Fin (m + 1),
          ((Finset.univ : Finset (Finset (Fin m))).filter
            (fun T => T.card = m - k ∧ isSubsetIncreasing T v ∧
              ∀ x ∈ T, (i.succAbove x < i ↔ w x.castSucc < w (Fin.last m)))).card =
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin m))).filter
              (fun T => T.card = m - k ∧ isSubsetIncreasing T v),
            if (∀ x ∈ T, (i.succAbove x < i ↔ w x.castSucc < w (Fin.last m))) then 1 else 0 := by
        intro i
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext T; simp [and_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    · simp [ite_eq_right hkm']
  -- Step 3: For each T ⊆ Fin m (with v inc on T), count valid i : Fin (m+1):
  -- Notice i.succAbove x < i ↔ x.val < i.val!
  -- And let g = #{x ∈ T : w x.castSucc < w (Fin.last m)}!
  -- Then i satisfies (∀ x ∈ T, x.val < i.val ↔ w x.castSucc < w (Fin.last m)) iff
  --   #{x ∈ T : x.val < i.val} = g (equivalently i lies in the unique gap between the (g-1)-th and g-th elements of T)!
  -- The number of such i ∈ Fin (m+1) equals 1 + #{y ∈ Fin m \ T : ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m)}!
  have hgap_count : ∀ T : Finset (Fin m), isSubsetIncreasing T v →
      (Finset.univ.filter (fun i : Fin (m + 1) =>
        ∀ x ∈ T, (i.succAbove x < i ↔ w x.castSucc < w (Fin.last m)))).card =
      1 + (Finset.univ.filter (fun y : Fin m =>
        y ∉ T ∧ ∀ x ∈ T, (x < y ↔ w x.castSucc < w (Fin.last m)))).card := by
    intro T hT
    -- Note: i.succAbove x < i ↔ x.castSucc < i!
    have hsucc_iff : ∀ (i : Fin (m + 1)) (x : Fin m), i.succAbove x < i ↔ x.castSucc < i := by
      intro i x
      unfold Fin.succAbove
      split_ifs with hlt
      · simp [hlt]
      · constructor
        · intro h
          have hle : i ≤ x.castSucc := not_lt.mp hlt
          have h1 : i.val ≤ x.val := hle
          have h2 : x.val + 1 < i.val := h
          omega
        · intro h; exact absurd h hlt
    -- Split the set of valid i into:
    --   - the unique minimum valid i_min (specifically i_min = 0 if T_lt is empty, else (T_lt.max' + 1)), and
    --   - all strictly larger valid i, which are in bijection with valid y ∈ Fin m \ T via i ↦ (i - 1)!
    -- Actually even simpler: valid i are EXACTLY those i such that:
    --   (∀ x ∈ T_lt, x.castSucc < i) ∧ (∀ x ∈ T_gt, i ≤ x.castSucc)
    -- where T_lt = T.filter (fun x => w x.castSucc < w (Fin.last m)) and T_gt = T \ T_lt!
    let Tlt := T.filter (fun x => w x.castSucc < w (Fin.last m))
    let Tgt := T.filter (fun x => ¬ (w x.castSucc < w (Fin.last m)))
    -- Every x ∈ Tlt is strictly less than every z ∈ Tgt (since w is increasing on T)!
    have hlt_gt : ∀ x ∈ Tlt, ∀ z ∈ Tgt, x < z := by
      intro x hx z hz
      have hxT := (Finset.mem_filter.mp hx).1
      have hxw := (Finset.mem_filter.mp hx).2
      have hzT := (Finset.mem_filter.mp hz).1
      have hzw := (Finset.mem_filter.mp hz).2
      have hwxz : w x.castSucc < w z.castSucc := by
        have hne : w (Fin.last m) ≠ w z.castSucc :=
          fun h => Fin.castSucc_ne_last z (w.injective h.symm)
        exact lt_trans hxw (lt_of_le_of_ne (not_lt.mp hzw) hne)
      have hinc := (hinc_embed j0 v T).mp hT
      rw [← hw] at hinc
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
      · exact hzw hxw
      · exact not_lt_of_gt hwxz (hinc z.castSucc (Finset.mem_map.mpr ⟨z, hzT, rfl⟩)
          x.castSucc (Finset.mem_map.mpr ⟨x, hxT, rfl⟩) (Fin.castSucc_lt_castSucc_iff.mpr hgt))
    -- Define lo = if h : Tlt.Nonempty then (Tlt.max' h).val + 1 else 0
    -- and hi = if h : Tgt.Nonempty then (Tgt.min' h).val else m!
    let lo : ℕ := if h : Tlt.Nonempty then (Tlt.max' h).val + 1 else 0
    let hi : ℕ := if h : Tgt.Nonempty then (Tgt.min' h).val else m
    have hlo_le_hi : lo ≤ hi := by
      dsimp only [lo, hi]
      split_ifs with h1 h2
      · have hlt := hlt_gt (Tlt.max' h1) (Finset.max'_mem Tlt h1)
          (Tgt.min' h2) (Finset.min'_mem Tgt h2)
        exact hlt
      · exact (Tlt.max' h1).isLt
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have hhi_le_m : hi ≤ m := by
      dsimp only [hi]
      split_ifs with h2
      · exact le_of_lt (Tgt.min' h2).isLt
      · exact le_refl m
    -- Characterize valid i : Fin (m + 1) as lo ≤ i.val ≤ hi!
    have hi_iff : ∀ i : Fin (m + 1),
        (∀ x ∈ T, i.succAbove x < i ↔ w x.castSucc < w (Fin.last m)) ↔ lo ≤ i.val ∧ i.val ≤ hi := by
      intro i
      simp_rw [hsucc_iff]
      constructor
      · intro h
        constructor
        · dsimp only [lo]
          split_ifs with h1
          · have hmem := Finset.max'_mem Tlt h1
            have := (h (Tlt.max' h1) (Finset.mem_filter.mp hmem).1).mpr (Finset.mem_filter.mp hmem).2
            exact this
          · exact Nat.zero_le _
        · dsimp only [hi]
          split_ifs with h2
          · have hmem := Finset.min'_mem Tgt h2
            have hnot : ¬ (Tgt.min' h2).castSucc < i :=
              mt (h (Tgt.min' h2) (Finset.mem_filter.mp hmem).1).mp (Finset.mem_filter.mp hmem).2
            exact not_lt.mp hnot
          · exact Nat.lt_succ_iff.mp i.isLt
      · rintro ⟨hlo, hhi⟩ x hx
        constructor
        · intro hlt
          by_contra hnotw
          have hxgt : x ∈ Tgt := Finset.mem_filter.mpr ⟨hx, hnotw⟩
          have h2 : Tgt.Nonempty := ⟨x, hxgt⟩
          have hmin : (Tgt.min' h2).val ≤ x.val := Finset.min'_le Tgt x hxgt
          have hhi' : i.val ≤ (Tgt.min' h2).val := by simpa [hi, h2] using hhi
          have : x.val < i.val := hlt
          omega
        · intro hwlt
          have hxlt : x ∈ Tlt := Finset.mem_filter.mpr ⟨hx, hwlt⟩
          have h1 : Tlt.Nonempty := ⟨x, hxlt⟩
          have hmax : x.val ≤ (Tlt.max' h1).val := Finset.le_max' Tlt x hxlt
          have hlo' : (Tlt.max' h1).val + 1 ≤ i.val := by simpa [lo, h1] using hlo
          change x.val < i.val
          omega
    -- Characterize valid y : Fin m as lo ≤ y.val < hi!
    have hy_iff : ∀ y : Fin m,
        (y ∉ T ∧ ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m)) ↔ lo ≤ y.val ∧ y.val < hi := by
      intro y
      constructor
      · rintro ⟨hyT, h⟩
        constructor
        · dsimp only [lo]
          split_ifs with h1
          · have hmem := Finset.max'_mem Tlt h1
            have := (h (Tlt.max' h1) (Finset.mem_filter.mp hmem).1).mpr (Finset.mem_filter.mp hmem).2
            exact this
          · exact Nat.zero_le _
        · dsimp only [hi]
          split_ifs with h2
          · have hmem := Finset.min'_mem Tgt h2
            have hnot : ¬ Tgt.min' h2 < y :=
              mt (h (Tgt.min' h2) (Finset.mem_filter.mp hmem).1).mp (Finset.mem_filter.mp hmem).2
            have hne : y ≠ Tgt.min' h2 := fun heq => hyT (heq ▸ (Finset.mem_filter.mp hmem).1)
            have hle : y.val ≤ (Tgt.min' h2).val := not_lt.mp hnot
            have hnev : y.val ≠ (Tgt.min' h2).val := fun hv => hne (Fin.ext hv)
            omega
          · exact y.isLt
      · rintro ⟨hlo, hhi⟩
        refine ⟨?_, ?_⟩
        · intro hyT
          by_cases hwlt : w y.castSucc < w (Fin.last m)
          · have hylt : y ∈ Tlt := Finset.mem_filter.mpr ⟨hyT, hwlt⟩
            have h1 : Tlt.Nonempty := ⟨y, hylt⟩
            have hmax : y.val ≤ (Tlt.max' h1).val := Finset.le_max' Tlt y hylt
            have hlo' : (Tlt.max' h1).val + 1 ≤ y.val := by simpa [lo, h1] using hlo
            omega
          · have hygt : y ∈ Tgt := Finset.mem_filter.mpr ⟨hyT, hwlt⟩
            have h2 : Tgt.Nonempty := ⟨y, hygt⟩
            have hmin : (Tgt.min' h2).val ≤ y.val := Finset.min'_le Tgt y hygt
            have hhi' : y.val < (Tgt.min' h2).val := by simpa [hi, h2] using hhi
            omega
        · intro x hx
          constructor
          · intro hlt
            by_contra hnotw
            have hxgt : x ∈ Tgt := Finset.mem_filter.mpr ⟨hx, hnotw⟩
            have h2 : Tgt.Nonempty := ⟨x, hxgt⟩
            have hmin : (Tgt.min' h2).val ≤ x.val := Finset.min'_le Tgt x hxgt
            have hhi' : y.val < (Tgt.min' h2).val := by simpa [hi, h2] using hhi
            have : x.val < y.val := hlt
            omega
          · intro hwlt
            have hxlt : x ∈ Tlt := Finset.mem_filter.mpr ⟨hx, hwlt⟩
            have h1 : Tlt.Nonempty := ⟨x, hxlt⟩
            have hmax : x.val ≤ (Tlt.max' h1).val := Finset.le_max' Tlt x hxlt
            have hlo' : (Tlt.max' h1).val + 1 ≤ y.val := by simpa [lo, h1] using hlo
            change x.val < y.val
            omega
    -- Count: #{i : Fin (m+1) | lo ≤ i ≤ hi} = hi - lo + 1, and #{y : Fin m | lo ≤ y < hi} = hi - lo!
    have hcard_i : (Finset.univ.filter (fun i : Fin (m + 1) =>
        ∀ x ∈ T, i.succAbove x < i ↔ w x.castSucc < w (Fin.last m))).card = hi + 1 - lo := by
      have h1 : (Finset.univ.filter (fun i : Fin (m + 1) =>
          ∀ x ∈ T, i.succAbove x < i ↔ w x.castSucc < w (Fin.last m))).card =
          (Finset.Ico lo (hi + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi'
          have h := (hi_iff i).mp (Finset.mem_filter.mp hi').2
          rw [Finset.mem_Ico]; omega
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro a ha
          rw [Finset.mem_Ico] at ha
          refine ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hi_iff ⟨a, by omega⟩).mpr ⟨ha.1, Nat.le_of_lt_succ ha.2⟩⟩, rfl⟩
      rw [h1, Nat.card_Ico]
    have hcard_y : (Finset.univ.filter (fun y : Fin m =>
        y ∉ T ∧ ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m))).card = hi - lo := by
      have h1 : (Finset.univ.filter (fun y : Fin m =>
          y ∉ T ∧ ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m))).card =
          (Finset.Ico lo hi).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy'
          have h := (hy_iff y).mp (Finset.mem_filter.mp hy').2
          rw [Finset.mem_Ico]; omega
        · intro y₁ _ y₂ _ h; exact Fin.ext h
        · intro a ha
          rw [Finset.mem_Ico] at ha
          refine ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hy_iff ⟨a, by omega⟩).mpr ⟨ha.1, ha.2⟩⟩, rfl⟩
      rw [h1, Nat.card_Ico]
    rw [hcard_i, hcard_y]
    omega
  -- Step 4: Connect ∑_y hookCount m (k-1) (v_y) to Case B extra sum + (k-1) * hookCount m (k-1) v!
  have hJM_sum :
      (∑ y : Fin m, hookCount m (k - 1)
        (perm_factor_cPerm (w * Equiv.swap y.castSucc (Fin.last m))).exists.choose.2) =
      (k - 1) * hookCount m (k - 1) v +
      (if k ≤ m then
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin m))).filter
            (fun T => T.card = m - k ∧ isSubsetIncreasing T v),
          (Finset.univ.filter (fun y : Fin m =>
            y ∉ T ∧ ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m))).card
      else 0) := by
    -- For each y : Fin m, split U ⊆ Fin m (card = m - (k-1)) into y ∉ U and y ∈ U!
    have hsplit_y : ∀ y : Fin m,
        hookCount m (k - 1)
          (perm_factor_cPerm (w * Equiv.swap y.castSucc (Fin.last m))).exists.choose.2 =
        ((Finset.univ : Finset (Finset (Fin m))).filter
          (fun U => U.card = m - (k - 1) ∧ isSubsetIncreasing U v ∧ y ∉ U)).card +
        (if k ≤ m then
          ((Finset.univ : Finset (Finset (Fin m))).filter
            (fun T => T.card = m - k ∧ isSubsetIncreasing T v ∧ y ∉ T ∧
              ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m))).card
        else 0) := by
      intro y
      set p := (perm_factor_cPerm (w * Equiv.swap y.castSucc (Fin.last m))).exists.choose
      have hpfac : w * Equiv.swap y.castSucc (Fin.last m) = cPerm p.1 * embedPerm p.2 :=
        (perm_factor_cPerm (w * Equiv.swap y.castSucc (Fin.last m))).exists.choose_spec
      -- p.2 is increasing on U iff w * swap(y, last) is increasing on U.map castSucc!
      have hinc_p2 : ∀ U : Finset (Fin m),
          isSubsetIncreasing U p.2 ↔
          ∀ a ∈ U, ∀ b ∈ U, a < b →
            (w * Equiv.swap y.castSucc (Fin.last m)) a.castSucc <
            (w * Equiv.swap y.castSucc (Fin.last m)) b.castSucc := by
        intro U
        rw [hinc_embed p.1 p.2 U, ← hpfac]
        constructor
        · intro h a ha b hb hab
          exact h a.castSucc (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
            b.castSucc (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (Fin.castSucc_lt_castSucc_iff.mpr hab)
        · intro h x hx y' hy' hxy
          rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp hy' with ⟨b, hb, rfl⟩
          exact h a ha b hb (Fin.castSucc_lt_castSucc_iff.mp hxy)
      have hinc_v : ∀ U : Finset (Fin m),
          isSubsetIncreasing U v ↔
          ∀ a ∈ U, ∀ b ∈ U, a < b → w a.castSucc < w b.castSucc := by
        intro U
        rw [hinc_embed j0 v U, ← hw]
        constructor
        · intro h a ha b hb hab
          exact h a.castSucc (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
            b.castSucc (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (Fin.castSucc_lt_castSucc_iff.mpr hab)
        · intro h x hx y' hy' hxy
          rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp hy' with ⟨b, hb, rfl⟩
          exact h a ha b hb (Fin.castSucc_lt_castSucc_iff.mp hxy)
      unfold hookCount
      set AllU := (Finset.univ : Finset (Finset (Fin m))).filter
        (fun U => U.card = m - (k - 1) ∧ isSubsetIncreasing U p.2)
      rw [← Finset.card_filter_add_card_filter_not (s := AllU) (p := fun U => y ∉ U)]
      congr 1
      · -- y ∉ U: swap(y, last) fixes U.map castSucc, so p.2 inc on U ↔ v inc on U!
        congr 1
        ext U
        simp only [AllU, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hc, hinc⟩, hyU⟩
          refine ⟨hc, ?_, hyU⟩
          rw [hinc_v]
          rw [hinc_p2] at hinc
          intro a ha b hb hab
          have hay : a.castSucc ≠ y.castSucc := fun h => hyU (Fin.castSucc_injective m h ▸ ha)
          have hby : b.castSucc ≠ y.castSucc := fun h => hyU (Fin.castSucc_injective m h ▸ hb)
          have h1 := hinc a ha b hb hab
          simp only [Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hay (Fin.castSucc_ne_last a),
            Equiv.swap_apply_of_ne_of_ne hby (Fin.castSucc_ne_last b)] at h1
          exact h1
        · rintro ⟨hc, hinc, hyU⟩
          refine ⟨⟨hc, ?_⟩, hyU⟩
          rw [hinc_p2]
          rw [hinc_v] at hinc
          intro a ha b hb hab
          have hay : a.castSucc ≠ y.castSucc := fun h => hyU (Fin.castSucc_injective m h ▸ ha)
          have hby : b.castSucc ≠ y.castSucc := fun h => hyU (Fin.castSucc_injective m h ▸ hb)
          simp only [Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hay (Fin.castSucc_ne_last a),
            Equiv.swap_apply_of_ne_of_ne hby (Fin.castSucc_ne_last b)]
          exact hinc a ha b hb hab
      · -- y ∈ U: impossible when k = m + 1 (since |U| = 0); otherwise T = U.erase y!
        by_cases hkm' : k ≤ m
        · rw [ite_eq_left hkm']
          refine Finset.card_bij (fun U _ => U.erase y) ?_ ?_ ?_
          · intro U hU
            simp only [AllU, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hU ⊢
            rw [hinc_p2] at hU
            refine ⟨by rw [Finset.card_erase_of_mem hU.2, hU.1.1]; omega, ?_,
              Finset.notMem_erase y U, ?_⟩
            · rw [hinc_v]
              intro a ha b hb hab
              have haU := Finset.mem_of_mem_erase ha
              have hbU := Finset.mem_of_mem_erase hb
              have hay : a.castSucc ≠ y.castSucc :=
                fun h => (Finset.ne_of_mem_erase ha) (Fin.castSucc_injective m h)
              have hby : b.castSucc ≠ y.castSucc :=
                fun h => (Finset.ne_of_mem_erase hb) (Fin.castSucc_injective m h)
              have h1 := hU.1.2 a haU b hbU hab
              simp only [Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hay (Fin.castSucc_ne_last a),
                Equiv.swap_apply_of_ne_of_ne hby (Fin.castSucc_ne_last b)] at h1
              exact h1
            · intro x hx
              have hxU := Finset.mem_of_mem_erase hx
              have hxy : x ≠ y := Finset.ne_of_mem_erase hx
              have hxyc : x.castSucc ≠ y.castSucc := fun h => hxy (Fin.castSucc_injective m h)
              constructor
              · intro hlt
                have h1 := hU.1.2 x hxU y hU.2 hlt
                simp only [Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne hxyc (Fin.castSucc_ne_last x),
                  Equiv.swap_apply_left] at h1
                exact h1
              · intro hwlt
                by_contra hge
                have hgt : y < x := lt_of_le_of_ne (not_lt.mp hge) hxy.symm
                have h1 := hU.1.2 y hU.2 x hxU hgt
                simp only [Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne hxyc (Fin.castSucc_ne_last x),
                  Equiv.swap_apply_left] at h1
                exact not_lt_of_gt hwlt h1
          · intro U₁ hU₁ U₂ hU₂ heq
            simp only [AllU, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hU₁ hU₂
            rw [← Finset.insert_erase hU₁.2, ← Finset.insert_erase hU₂.2, heq]
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            refine ⟨insert y T, ?_, Finset.erase_insert hT.2.2.1⟩
            simp only [AllU, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            refine ⟨⟨by rw [Finset.card_insert_of_notMem hT.2.2.1, hT.1]; omega, ?_⟩,
              Finset.mem_insert_self y T⟩
            rw [hinc_p2]
            have hTv := (hinc_v T).mp hT.2.1
            intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with ha_eq | haT <;>
            rcases Finset.mem_insert.mp hb with hb_eq | hbT
            · exact absurd (ha_eq.trans hb_eq.symm ▸ hab) (lt_irrefl _)
            · rw [ha_eq]
              have hby : b.castSucc ≠ y.castSucc :=
                fun h => hT.2.2.1 (Fin.castSucc_injective m h ▸ hbT)
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hby (Fin.castSucc_ne_last b)]
              have hnot : ¬ (w b.castSucc < w (Fin.last m)) :=
                mt (hT.2.2.2 b hbT).mpr (not_lt_of_gt (ha_eq ▸ hab))
              have hne : w (Fin.last m) ≠ w b.castSucc :=
                fun h => Fin.castSucc_ne_last b (w.injective h.symm)
              exact lt_of_le_of_ne (not_lt.mp hnot) hne
            · rw [hb_eq]
              have hay : a.castSucc ≠ y.castSucc :=
                fun h => hT.2.2.1 (Fin.castSucc_injective m h ▸ haT)
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hay (Fin.castSucc_ne_last a)]
              exact (hT.2.2.2 a haT).mp (hb_eq ▸ hab)
            · have hay : a.castSucc ≠ y.castSucc :=
                fun h => hT.2.2.1 (Fin.castSucc_injective m h ▸ haT)
              have hby : b.castSucc ≠ y.castSucc :=
                fun h => hT.2.2.1 (Fin.castSucc_injective m h ▸ hbT)
              simp only [Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hay (Fin.castSucc_ne_last a),
                Equiv.swap_apply_of_ne_of_ne hby (Fin.castSucc_ne_last b)]
              exact hTv a haT b hbT hab
        · rw [ite_eq_right hkm', Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro U hU
          simp only [AllU, Finset.mem_filter, Finset.mem_univ, true_and] at hU
          have h0 : U.card = 0 := by omega
          rw [Finset.card_eq_zero.mp h0]
          simp
    simp_rw [hsplit_y, Finset.sum_add_distrib]
    congr 1
    · -- ∑_y #{U : |U| = m-(k-1), v inc on U, y ∉ U} = (k-1) * hookCount m (k-1) v
      set GoodU := (Finset.univ : Finset (Finset (Fin m))).filter
        (fun U => U.card = m - (k - 1) ∧ isSubsetIncreasing U v)
      have hL : ∀ y : Fin m,
          ((Finset.univ : Finset (Finset (Fin m))).filter
            (fun U => U.card = m - (k - 1) ∧ isSubsetIncreasing U v ∧ y ∉ U)).card =
          ∑ U ∈ GoodU, if y ∉ U then 1 else 0 := by
        intro y
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext U; simp [GoodU, and_assoc]
      simp_rw [hL]
      rw [Finset.sum_comm]
      have hconst : ∀ U ∈ GoodU, (∑ y : Fin m, if y ∉ U then 1 else 0) = k - 1 := by
        intro U hU
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hEq : Finset.univ.filter (fun y : Fin m => y ∉ U) = Finset.univ \ U := by
          ext y; simp
        rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
          (Finset.mem_filter.mp hU).2.1]
        omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    · by_cases hkm' : k ≤ m
      · simp only [ite_eq_left hkm']
        have h1 : ∀ y : Fin m,
            ((Finset.univ : Finset (Finset (Fin m))).filter
              (fun T => T.card = m - k ∧ isSubsetIncreasing T v ∧ y ∉ T ∧
                ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m))).card =
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin m))).filter
                (fun T => T.card = m - k ∧ isSubsetIncreasing T v),
              if (y ∉ T ∧ ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m)) then 1 else 0 := by
          intro y
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1; ext T; simp [and_assoc]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      · simp [ite_eq_right hkm']
  -- Combine Step 2, Step 3, and Step 4!
  rw [hLHS_split, hJM_sum]
  by_cases hkm' : k ≤ m
  · simp only [ite_eq_left hkm']
    have hsum_gap :
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin m))).filter
            (fun T => T.card = m - k ∧ isSubsetIncreasing T v),
          (Finset.univ.filter (fun i : Fin (m + 1) =>
            ∀ x ∈ T, i.succAbove x < i ↔ w x.castSucc < w (Fin.last m))).card) =
        hookCount m k v +
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin m))).filter
            (fun T => T.card = m - k ∧ isSubsetIncreasing T v),
          (Finset.univ.filter (fun y : Fin m =>
            y ∉ T ∧ ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m))).card := by
      have hcongr : ∀ T ∈ (Finset.univ : Finset (Finset (Fin m))).filter
          (fun T => T.card = m - k ∧ isSubsetIncreasing T v),
          (Finset.univ.filter (fun i : Fin (m + 1) =>
            ∀ x ∈ T, i.succAbove x < i ↔ w x.castSucc < w (Fin.last m))).card =
          1 + (Finset.univ.filter (fun y : Fin m =>
            y ∉ T ∧ ∀ x ∈ T, x < y ↔ w x.castSucc < w (Fin.last m))).card :=
        fun T hT => hgap_count T (Finset.mem_filter.mp hT).2.2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      rfl
    rw [hsum_gap]
    have hcoeff : m + 1 = (m + 2 - k) + (k - 1) := by omega
    have hmul : (m + 1) * hookCount m (k - 1) v =
        (m + 2 - k) * hookCount m (k - 1) v + (k - 1) * hookCount m (k - 1) v := by
      rw [← add_mul, ← hcoeff]
    omega
  · simp only [ite_eq_right hkm', Finset.sum_const_zero, add_zero, zero_add]
    have hkeq : k = m + 1 := by omega
    subst hkeq
    have h1 : m + 2 - (m + 1) = 1 := by omega
    have h2 : m + 1 - 1 = m := by omega
    rw [h1, h2]
    ring

/-- All `R_hook ℚ n k` commute pairwise in `ℚ[S_n]`. -/
theorem R_hook_comm_rat (n k l : ℕ) :
    R_hook ℚ n k * R_hook ℚ n l = R_hook ℚ n l * R_hook ℚ n k := by
  induction n generalizing k l with
  | zero =>
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro w
    rw [monoidAlgebra_coeff_mul_univ, monoidAlgebra_coeff_mul_univ]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : a = 1 := Subsingleton.elim a 1
    have hw : w = 1 := Subsingleton.elim w 1
    subst ha hw
    simp [mul_comm]
  | succ m ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [R_hook_zero]
    by_cases hl0 : l = 0
    · subst hl0; simp [R_hook_zero]
    by_cases hkm : m + 1 < k
    · have : R_hook ℚ (m + 1) k = 0 := by unfold R_hook; rw [ite_eq_right (by omega)]
      simp [this]
    by_cases hlm : m + 1 < l
    · have : R_hook ℚ (m + 1) l = 0 := by unfold R_hook; rw [ite_eq_right (by omega)]
      simp [this]
    have hk1 : 1 ≤ k := by omega
    have hl1 : 1 ≤ l := by omega
    have hkle : k ≤ m + 1 := by omega
    have hlle : l ≤ m + 1 := by omega
    set M : MonoidAlgebra ℚ (Equiv.Perm (Fin (m + 1))) :=
      (embedAlg ℚ (R_hook ℚ m k) +
        (((m + 2 - k : ℕ) : ℚ) • (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin (m + 1)))) + jmElem ℚ m) *
          embedAlg ℚ (R_hook ℚ m (k - 1))) *
      embedAlg ℚ (R_hook ℚ m (l - 1))
    have hM_star : starAlg M = M := by
      have hcomm1 : embedAlg ℚ (R_hook ℚ m k) * embedAlg ℚ (R_hook ℚ m (l - 1)) =
          embedAlg ℚ (R_hook ℚ m (l - 1)) * embedAlg ℚ (R_hook ℚ m k) := by
        rw [← embedAlg_mul, ← embedAlg_mul, ih k (l - 1)]
      have hcomm2 : embedAlg ℚ (R_hook ℚ m (k - 1)) * embedAlg ℚ (R_hook ℚ m (l - 1)) =
          embedAlg ℚ (R_hook ℚ m (l - 1)) * embedAlg ℚ (R_hook ℚ m (k - 1)) := by
        rw [← embedAlg_mul, ← embedAlg_mul, ih (k - 1) (l - 1)]
      dsimp only [M]
      rw [starAlg_mul, starAlg_add, starAlg_mul, starAlg_add, starAlg_smul, starAlg_one,
        starAlg_jmElem, starAlg_embedAlg, starAlg_embedAlg, starAlg_embedAlg,
        starAlg_R_hook, starAlg_R_hook, starAlg_R_hook]
      rw [mul_add, add_mul, hcomm1]
      congr 1
      have hcommJ1 : (((m + 2 - k : ℕ) : ℚ) • (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin (m + 1)))) + jmElem ℚ m) *
          embedAlg ℚ (R_hook ℚ m (k - 1)) =
          embedAlg ℚ (R_hook ℚ m (k - 1)) *
            (((m + 2 - k : ℕ) : ℚ) • (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin (m + 1)))) + jmElem ℚ m) := by
        rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
          jmElem_comm_embedAlg]
      have hcommJ2 : (((m + 2 - k : ℕ) : ℚ) • (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin (m + 1)))) + jmElem ℚ m) *
          embedAlg ℚ (R_hook ℚ m (l - 1)) =
          embedAlg ℚ (R_hook ℚ m (l - 1)) *
            (((m + 2 - k : ℕ) : ℚ) • (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin (m + 1)))) + jmElem ℚ m) := by
        rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
          jmElem_comm_embedAlg]
      calc embedAlg ℚ (R_hook ℚ m (l - 1)) *
            (embedAlg ℚ (R_hook ℚ m (k - 1)) *
              (((m + 2 - k : ℕ) : ℚ) • 1 + jmElem ℚ m))
          = (embedAlg ℚ (R_hook ℚ m (l - 1)) * embedAlg ℚ (R_hook ℚ m (k - 1))) *
              (((m + 2 - k : ℕ) : ℚ) • 1 + jmElem ℚ m) := by rw [mul_assoc]
        _ = (embedAlg ℚ (R_hook ℚ m (k - 1)) * embedAlg ℚ (R_hook ℚ m (l - 1))) *
              (((m + 2 - k : ℕ) : ℚ) • 1 + jmElem ℚ m) := by rw [hcomm2]
        _ = embedAlg ℚ (R_hook ℚ m (k - 1)) *
              (embedAlg ℚ (R_hook ℚ m (l - 1)) *
                (((m + 2 - k : ℕ) : ℚ) • 1 + jmElem ℚ m)) := by rw [mul_assoc]
        _ = embedAlg ℚ (R_hook ℚ m (k - 1)) *
              ((((m + 2 - k : ℕ) : ℚ) • 1 + jmElem ℚ m) *
                embedAlg ℚ (R_hook ℚ m (l - 1))) := by rw [hcommJ2]
        _ = (embedAlg ℚ (R_hook ℚ m (k - 1)) *
              (((m + 2 - k : ℕ) : ℚ) • 1 + jmElem ℚ m)) *
              embedAlg ℚ (R_hook ℚ m (l - 1)) := by rw [mul_assoc]
        _ = ((((m + 2 - k : ℕ) : ℚ) • 1 + jmElem ℚ m) *
              embedAlg ℚ (R_hook ℚ m (k - 1))) *
              embedAlg ℚ (R_hook ℚ m (l - 1)) := by rw [hcommJ1]
    have hprod : (l : ℚ) • (R_hook ℚ (m + 1) k * R_hook ℚ (m + 1) l) =
        tElem ℚ m * M * starAlg (tElem ℚ m) := by
      rw [← Algebra.mul_smul_comm, hook_factor_tn ℚ m l hl1 hlle, ← mul_assoc, ← mul_assoc,
        hook_intertwine_tn ℚ m k hk1 hkle]
      dsimp only [M]
      simp only [← mul_assoc]
    have hself : starAlg ((l : ℚ) • (R_hook ℚ (m + 1) k * R_hook ℚ (m + 1) l)) =
        (l : ℚ) • (R_hook ℚ (m + 1) k * R_hook ℚ (m + 1) l) := by
      rw [hprod, starAlg_mul, starAlg_mul, starAlg_involutive, hM_star, ← mul_assoc]
    rw [starAlg_smul, starAlg_mul, starAlg_R_hook, starAlg_R_hook] at hself
    ext w
    have hw := congrArg (fun f : MonoidAlgebra ℚ (Equiv.Perm (Fin (m + 1))) => f.coeff w) hself
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hw
    have hlne : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_left_cancel₀ hlne hw).symm

/-- **RSW14 Theorem 1.1 (`hooks_commute`):**
Any two hook operators `nu R lam` and `nu R gam` commute in `R[S_n]`. -/
theorem hooks_commute (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (lam gam : Nat.Partition n) (hlam : IsHook lam) (hgam : IsHook gam) :
    nu R lam * nu R gam = nu R gam * nu R lam := by
  rw [nu_comm_iff_nat lam gam R, ← nu_comm_iff_nat lam gam ℚ]
  by_cases hn : n = 0
  · subst hn
    have h1 : lam = gam := Subsingleton.elim lam gam
    rw [h1]
  have hn1 : 1 ≤ n := by omega
  rcases (isHook_iff_exists hn1 lam).mp hlam with ⟨a, ha1, han, rfl⟩
  rcases (isHook_iff_exists hn1 gam).mp hgam with ⟨b, hb1, hbn, rfl⟩
  have hcentral_one : ∀ (x : MonoidAlgebra ℚ (Equiv.Perm (Fin n))),
      nu ℚ (hookPartition n 1 (le_refl 1) hn1) * x = x * nu ℚ (hookPartition n 1 (le_refl 1) hn1) := by
    intro x
    have hconst : ∀ w : Equiv.Perm (Fin n), noninv (hookPartition n 1 (le_refl 1) hn1) w = 1 := by
      intro w
      unfold noninv
      have hpart : hookPartition n 1 (le_refl 1) hn1 = discretePartition n := by
        ext : 1
        change 1 ::ₘ Multiset.replicate (n - 1) 1 = Multiset.replicate n 1
        have hn' : n - 1 + 1 = n := by omega
        conv_rhs => rw [← hn', Multiset.replicate_succ]
      rw [hpart]
      have hEq : (Finset.univ : Finset (SetPartition n)).filter
          (fun P => blockType P = (discretePartition n).parts ∧ isBlockIncreasing P w) = {⊥} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hbt, _⟩
          have hall1 : ∀ B ∈ P.parts, B.card = 1 := by
            intro B hB
            have hmem : B.card ∈ (discretePartition n).parts := by
              rw [← hbt]; exact Multiset.mem_map.mpr ⟨B, hB, rfl⟩
            exact (Multiset.mem_replicate.mp hmem).2
          ext B
          rw [Finpartition.parts_bot, Finset.mem_map]
          constructor
          · intro hB
            rcases Finset.card_eq_one.mp (hall1 B hB) with ⟨x, rfl⟩
            exact ⟨x, Finset.mem_univ x, rfl⟩
          · rintro ⟨x, _, rfl⟩
            have hx : x ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ x
            rw [← P.sup_parts, Finset.mem_sup] at hx
            rcases hx with ⟨C, hC, hxC⟩
            rcases Finset.card_eq_one.mp (hall1 C hC) with ⟨y, rfl⟩
            exact (Finset.mem_singleton.mp hxC) ▸ hC
        · rintro rfl
          refine ⟨?_, ?_⟩
          · unfold blockType discretePartition
            rw [Finpartition.parts_bot]
            simp only [Finset.map_val, Multiset.map_map]
            have hfun : (Finset.card ∘ (⟨fun x : Fin n => ({x} : Finset (Fin n)),
                Finset.singleton_injective⟩ : Fin n ↪ Finset (Fin n))) = fun _ => 1 := by
              ext x; simp
            change (Finset.univ.val.map (Finset.card ∘ (⟨fun x : Fin n => ({x} : Finset (Fin n)),
                Finset.singleton_injective⟩ : Fin n ↪ Finset (Fin n)))) = Multiset.replicate n 1
            rw [hfun, Multiset.map_const', ← Finset.card_def, Finset.card_univ, Fintype.card_fin]
          · intro B hB i hi j hj hij
            rw [Finpartition.parts_bot, Finset.mem_map] at hB
            rcases hB with ⟨x, _, rfl⟩
            have hi' := Finset.mem_singleton.mp hi
            have hj' := Finset.mem_singleton.mp hj
            omega
      rw [hEq, Finset.card_singleton]
    ext w
    rw [monoidAlgebra_coeff_mul_univ, monoidAlgebra_coeff_mul_univ]
    simp_rw [nu_coeff, hconst, Nat.cast_one, one_mul, mul_one]
    exact Fintype.sum_equiv ((Equiv.inv (Equiv.Perm (Fin n))).trans (Equiv.mulRight w)) _ _
      (fun a => by simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight])
  by_cases ha : a = 1
  · subst ha; exact hcentral_one _
  by_cases hb : b = 1
  · subst hb; exact (hcentral_one _).symm
  rw [nu_hook_eq_R_hook ℚ (by omega) han, nu_hook_eq_R_hook ℚ (by omega) hbn]
  exact R_hook_comm_rat n (n - a) (n - b)

/-! ### Part 2: All Matchings Commute (Orthogonal Signed-Matching Basis) -/

/-- A `k`-matching on `Fin n` is a set of `k` pairwise-disjoint 2-element subsets of `Fin n`. -/
def isMatching {n : ℕ} (M : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ M, e.card = 2) ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂

instance {n : ℕ} (M : Finset (Finset (Fin n))) : Decidable (isMatching M) := by
  unfold isMatching
  infer_instance

lemma isMatching_pairwiseDisjoint {n : ℕ} {M : Finset (Finset (Fin n))} (hM : isMatching M) :
    (M : Set (Finset (Fin n))).PairwiseDisjoint id :=
  fun e₁ h1 e₂ h2 hne => hM.2 e₁ h1 e₂ h2 hne

/-- The finset of all `r`-matchings on `Fin n`. -/
def matchingsOfCard (n r : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (fun M => isMatching M ∧ M.card = r)

/-- Sign of a 2-element subset `e = {a < b}` under permutation `w`: `+1` if `w a < w b`, `-1` else. -/
def edgeSign {n : ℕ} (e : Finset (Fin n)) (w : Equiv.Perm (Fin n)) : ℤ :=
  if ∀ i ∈ e, ∀ j ∈ e, i < j → w i < w j then 1 else -1

/-- Signed weight of a matching `M` under permutation `w`. -/
def matchSign {n : ℕ} (M : Finset (Finset (Fin n))) (w : Equiv.Perm (Fin n)) : ℤ :=
  ∏ e ∈ M, edgeSign e w

/-- The `r`-th signed-matching operator `E_r ∈ ℚ[S_n]`. -/
noncomputable def E_match (n r : ℕ) : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  ∑ w : Equiv.Perm (Fin n),
    MonoidAlgebra.single w ((∑ M ∈ matchingsOfCard n r, matchSign M w : ℤ) : ℚ)

lemma edgeSign_sq {n : ℕ} (e : Finset (Fin n)) (w : Equiv.Perm (Fin n)) :
    edgeSign e w * edgeSign e w = 1 := by
  unfold edgeSign
  split_ifs <;> norm_num

/-- `edgeSign (e.map v) (w * v⁻¹) = edgeSign e w * edgeSign e v` for every 2-element subset `e`. -/
lemma edgeSign_map_mul_inv {n : ℕ} (e : Finset (Fin n)) (he : e.card = 2)
    (w v : Equiv.Perm (Fin n)) :
    edgeSign (e.map v.toEmbedding) (w * v⁻¹) = edgeSign e w * edgeSign e v := by
  rcases Finset.card_eq_two.mp he with ⟨a, b, hab, rfl⟩
  have hcases : a < b ∨ b < a := lt_or_gt_of_ne hab
  -- Reduce to assuming a < b by symmetry of {a, b}
  suffices h : ∀ x y : Fin n, x < y →
      edgeSign (({x, y} : Finset (Fin n)).map v.toEmbedding) (w * v⁻¹) =
      edgeSign ({x, y} : Finset (Fin n)) w * edgeSign ({x, y} : Finset (Fin n)) v by
    rcases hcases with hlt | hgt
    · exact h a b hlt
    · rw [Finset.pair_comm]; exact h b a hgt
  intro x y hxy
  have he_iff : ∀ u : Equiv.Perm (Fin n),
      (∀ i ∈ ({x, y} : Finset (Fin n)), ∀ j ∈ ({x, y} : Finset (Fin n)), i < j → u i < u j) ↔
      u x < u y := by
    intro u
    constructor
    · intro h; exact h x (by simp) y (by simp) hxy
    · intro h i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd hij (lt_irrefl _)
      · exact h
      · exact absurd (lt_trans hxy hij) (lt_irrefl _)
      · exact absurd hij (lt_irrefl _)
  have hmap : ({x, y} : Finset (Fin n)).map v.toEmbedding = {v x, v y} := by
    ext z; simp
  rw [hmap]
  have hvne : v x ≠ v y := fun h => (ne_of_lt hxy) (v.injective h)
  have hwne : w x ≠ w y := fun h => (ne_of_lt hxy) (w.injective h)
  unfold edgeSign
  simp only [he_iff]
  rcases lt_or_gt_of_ne hvne with hvlt | hvgt <;> rcases lt_or_gt_of_ne hwne with hwlt | hwgt
  · have h1 : ∀ i ∈ ({v x, v y} : Finset (Fin n)), ∀ j ∈ ({v x, v y} : Finset (Fin n)),
        i < j → (w * v⁻¹) i < (w * v⁻¹) j := by
      intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd hij (lt_irrefl _)
      · simpa [Equiv.Perm.mul_apply] using hwlt
      · exact absurd (lt_trans hvlt hij) (lt_irrefl _)
      · exact absurd hij (lt_irrefl _)
    rw [ite_eq_left h1, ite_eq_left hwlt, ite_eq_left hvlt]; norm_num
  · have h1 : ¬ (∀ i ∈ ({v x, v y} : Finset (Fin n)), ∀ j ∈ ({v x, v y} : Finset (Fin n)),
        i < j → (w * v⁻¹) i < (w * v⁻¹) j) := by
      intro h
      have hlt := h (v x) (by simp) (v y) (by simp) hvlt
      simp only [Equiv.Perm.mul_apply] at hlt
      have hx' : v⁻¹ (v x) = x := v.symm_apply_apply x
      have hy' : v⁻¹ (v y) = y := v.symm_apply_apply y
      rw [hx', hy'] at hlt
      exact not_lt_of_gt hwgt hlt
    rw [ite_eq_right h1, ite_eq_right (not_lt_of_gt hwgt), ite_eq_left hvlt]; norm_num
  · have h1 : ¬ (∀ i ∈ ({v x, v y} : Finset (Fin n)), ∀ j ∈ ({v x, v y} : Finset (Fin n)),
        i < j → (w * v⁻¹) i < (w * v⁻¹) j) := by
      intro h
      have hlt := h (v y) (by simp) (v x) (by simp) hvgt
      simp only [Equiv.Perm.mul_apply] at hlt
      have hx' : v⁻¹ (v x) = x := v.symm_apply_apply x
      have hy' : v⁻¹ (v y) = y := v.symm_apply_apply y
      rw [hx', hy'] at hlt
      exact not_lt_of_gt hwlt hlt
    rw [ite_eq_right h1, ite_eq_left hwlt, ite_eq_right (not_lt_of_gt hvgt)]; norm_num
  · have h1 : ∀ i ∈ ({v x, v y} : Finset (Fin n)), ∀ j ∈ ({v x, v y} : Finset (Fin n)),
        i < j → (w * v⁻¹) i < (w * v⁻¹) j := by
      intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd hij (lt_irrefl _)
      · exact absurd (lt_trans hvgt hij) (lt_irrefl _)
      · simpa [Equiv.Perm.mul_apply] using hwgt
      · exact absurd hij (lt_irrefl _)
    rw [ite_eq_left h1, ite_eq_right (not_lt_of_gt hwgt), ite_eq_right (not_lt_of_gt hvgt)]; norm_num

/-- **Component-Reversal Key Lemma:**
For any two matchings `A, B` on `Fin n` with `A.card ≠ B.card`, there exists a subset `C ⊆ Fin n`
that is a union of connected components of `A ∆ B` (every edge `e ∈ A ∆ B` lies either completely
inside `C` or completely outside `C`) such that the number of edges of `A ∆ B` inside `C` is odd. -/
lemma exists_odd_component_of_card_ne {n : ℕ} (A B : Finset (Finset (Fin n)))
    (hA : isMatching A) (hB : isMatching B) (hne : A.card ≠ B.card) :
    ∃ C : Finset (Fin n),
      (∀ e ∈ symmDiff A B, e ⊆ C ∨ Disjoint e C) ∧
      Odd ((symmDiff A B).filter (fun e => e ⊆ C)).card := by
  classical
  set A' := A \ B
  set B' := B \ A
  have hsd : symmDiff A B = A' ∪ B' := by
    ext e; simp [symmDiff, A', B']
  have hdisjAB' : Disjoint A' B' := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hne' : A'.card ≠ B'.card := by
    intro heq
    apply hne
    have h1 : A.card = A'.card + (A ∩ B).card := (Finset.card_sdiff_add_card_inter A B).symm
    have h2 : B.card = B'.card + (B ∩ A).card := (Finset.card_sdiff_add_card_inter B A).symm
    rw [Finset.inter_comm] at h2
    omega
  have hA'match : isMatching A' :=
    ⟨fun e he => hA.1 e (Finset.mem_sdiff.mp he).1,
      fun e₁ h1 e₂ h2 hne => hA.2 e₁ (Finset.mem_sdiff.mp h1).1 e₂ (Finset.mem_sdiff.mp h2).1 hne⟩
  have hB'match : isMatching B' :=
    ⟨fun e he => hB.1 e (Finset.mem_sdiff.mp he).1,
      fun e₁ h1 e₂ h2 hne => hB.2 e₁ (Finset.mem_sdiff.mp h1).1 e₂ (Finset.mem_sdiff.mp h2).1 hne⟩
  -- Define adjacency in G = A' ∪ B' and connected components via reachability!
  let adj (x y : Fin n) : Prop := ∃ e ∈ A' ∪ B', x ∈ e ∧ y ∈ e
  let reach := Relation.ReflTransGen adj
  have hreach_refl : ∀ x, reach x x := fun _ => Relation.ReflTransGen.refl
  have hreach_symm : ∀ x y, reach x y → reach y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨e, he, hx, hy⟩
      exact Relation.ReflTransGen.head ⟨e, he, hy, hx⟩ ih
  have hreach_trans : ∀ x y z, reach x y → reach y z → reach x z :=
    fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2
  let comp (x : Fin n) : Finset (Fin n) := Finset.univ.filter (fun y => reach x y)
  have hcomp_closed : ∀ x, ∀ e ∈ A' ∪ B', e ⊆ comp x ∨ Disjoint e (comp x) := by
    intro x e he
    by_cases hhit : ∃ u ∈ e, u ∈ comp x
    · left
      rcases hhit with ⟨u, hue, hux⟩
      intro v hve
      rw [Finset.mem_filter] at hux ⊢
      exact ⟨Finset.mem_univ v, hreach_trans x u v hux.2 (Relation.ReflTransGen.single ⟨e, he, hue, hve⟩)⟩
    · right
      rw [Finset.disjoint_left]
      intro u hue hux
      exact hhit ⟨u, hue, hux⟩
  -- Key graph bound: for every x, |comp x| ≤ |(A' ∪ B') inside comp x| + 1!
  -- Proof by induction on reachable set size using BFS / growing tree:
  have hconn_edges : ∀ x : Fin n,
      (comp x).card ≤ ((A' ∪ B').filter (fun e => e ⊆ comp x)).card + 1 := by
    intro x
    set C := comp x
    set E := (A' ∪ B').filter (fun e => e ⊆ C)
    -- Prove for every nonempty S ⊆ C with |S| < |C|, there exists an edge in E crossing (S, C \ S)!
    -- Therefore growing S one vertex at a time from {x} to C picks |C| - 1 distinct edges in E!
    suffices hgrow : ∀ k : ℕ, 1 ≤ k → k ≤ C.card →
        ∃ (S : Finset (Fin n)) (F : Finset (Finset (Fin n))),
          S ⊆ C ∧ F ⊆ E ∧ S.card = k ∧ F.card + 1 = k ∧ ∀ e ∈ F, e ⊆ S by
      have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hreach_refl x⟩
      have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hxC⟩
      rcases hgrow C.card hCpos (le_refl _) with ⟨_, F, _, hFE, _, hFc, _⟩
      have hle := Finset.card_le_card hFE
      omega
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        refine ⟨{x}, ∅, ?_, Finset.empty_subset _, by simp, by simp, fun e he => absurd he (Finset.notMem_empty _)⟩
        intro z hz
        rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hreach_refl x⟩
      · rcases ih (by omega) (by omega) with ⟨S, F, hSC, hFE, hSc, hFc, hFS⟩
        -- Since S ⊂ C, pick y ∈ C \ S; along a path from x (or any s ∈ S) to y, find a crossing edge!
        have hlt : S.card < C.card := by omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨y, hyC, hyS⟩
        have hSnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hSnonempty with ⟨s0, hs0⟩
        have hs0C : s0 ∈ C := hSC hs0
        have hpath : reach s0 y :=
          hreach_trans s0 x y (hreach_symm x s0 (Finset.mem_filter.mp hs0C).2)
            (Finset.mem_filter.mp hyC).2
        -- Walk along hpath to find an edge e ∈ E with one endpoint in S and one in C \ S
        have hcross : ∀ u v : Fin n, reach u v → u ∈ S → v ∉ S →
            ∃ e ∈ E, ∃ a ∈ S, ∃ b ∉ S, a ∈ e ∧ b ∈ e := by
          intro u v hp
          induction hp with
          | refl => intro hu hv; exact absurd hu hv
          | @tail b c _ hstep ihp =>
            intro hu hc
            by_cases hb : b ∈ S
            · rcases hstep with ⟨e, he, hbe, hce⟩
              have heC : e ⊆ C := by
                rcases hcomp_closed x e he with hsub | hdisj
                · exact hsub
                · exfalso; exact Finset.disjoint_left.mp hdisj hbe (hSC hb)
              exact ⟨e, Finset.mem_filter.mpr ⟨he, heC⟩, b, hb, c, hc, hbe, hce⟩
            · exact ihp hu hb
        rcases hcross s0 y hpath hs0 hyS with ⟨e, heE, a, haS, b, hbS, hae, hbe⟩
        have he_not_F : e ∉ F := fun heF => hbS (hFS e heF hbe)
        have he_card2 : e.card = 2 := by
          have heAB := (Finset.mem_filter.mp heE).1
          rcases Finset.mem_union.mp heAB with h1 | h2
          · exact hA'match.1 e h1
          · exact hB'match.1 e h2
        have he_pair : e = {a, b} := by
          have hab : a ≠ b := fun h => hbS (h ▸ haS)
          have hsub : {a, b} ⊆ e := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hae
            · rw [Finset.mem_singleton.mp hz']; exact hbe
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [he_card2, Finset.card_pair hab])).symm
        have hbC : b ∈ C := (Finset.mem_filter.mp heE).2 hbe
        refine ⟨insert b S, insert e F, Finset.insert_subset hbC hSC,
          Finset.insert_subset heE hFE,
          by rw [Finset.card_insert_of_notMem hbS, hSc],
          by rw [Finset.card_insert_of_notMem he_not_F]; omega, ?_⟩
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'F
        · rw [he_pair]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_insert_of_mem haS
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_self b S
        · exact (hFS e' he'F).trans (Finset.subset_insert b S)
  -- Matching bound: for any matching M and any C, 2 * |M inside C| ≤ |C|!
  have hmatch_le : ∀ (M : Finset (Finset (Fin n))) (hM : isMatching M) (C : Finset (Fin n)),
      2 * (M.filter (fun e => e ⊆ C)).card ≤ C.card := by
    intro M hM C
    have hsub : (M.filter (fun e => e ⊆ C)).biUnion id ⊆ C := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨e, he, hze⟩
      exact (Finset.mem_filter.mp he).2 hze
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion] at hle
    · have h2 : ∀ e ∈ M.filter (fun e => e ⊆ C), (id e).card = 2 :=
        fun e he => hM.1 e (Finset.mem_filter.mp he).1
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm] at hle
      exact hle
    · exact (isMatching_pairwiseDisjoint hM).subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  -- Now prove by contradiction: if every comp x had |(A' ∩ comp x)| = |(B' ∩ comp x)|,
  -- summing over distinct components gives |A'| = |B'|, contradiction!
  have hexists_unbal : ∃ x : Fin n,
      (A'.filter (fun e => e ⊆ comp x)).card ≠ (B'.filter (fun e => e ⊆ comp x)).card := by
    by_contra hall
    push Not at hall
    apply hne'
    -- Partition A' and B' over the finset of distinct components `Comps = univ.image comp`
    let Comps : Finset (Finset (Fin n)) := Finset.univ.image comp
    have hdisjC : (Comps : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hneC
      rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
      change Disjoint (comp x₁) (comp x₂)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      apply hneC
      ext y
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂ ⊢
      exact ⟨fun h => hreach_trans x₂ z y (hreach_trans x₂ z z hz₂ (hreach_refl z) |> fun _ => hz₂)
          (hreach_trans z x₁ y (hreach_symm x₁ z hz₁) h),
        fun h => hreach_trans x₁ z y hz₁ (hreach_trans z x₂ y (hreach_symm x₂ z hz₂) h)⟩
    have hsum_eq : ∀ M : Finset (Finset (Fin n)), M ⊆ A' ∪ B' → isMatching M →
        M.card = ∑ C ∈ Comps, (M.filter (fun e => e ⊆ C)).card := by
      intro M hMsub hMmatch
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro heM
          have hne_e : e.Nonempty := Finset.card_pos.mp (by rw [hMmatch.1 e heM]; omega)
          rcases hne_e with ⟨z, hze⟩
          refine ⟨comp z, Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩, heM, ?_⟩
          rcases hcomp_closed z e (hMsub heM) with hsub | hdisj
          · exact hsub
          · exfalso
            exact Finset.disjoint_left.mp hdisj hze
              (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hreach_refl z⟩)
        · rintro ⟨_, _, heM, _⟩; exact heM
      · intro C₁ hC₁ C₂ hC₂ hneC
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        have heM := (Finset.mem_filter.mp he₁).1
        have hne_e : e.Nonempty := Finset.card_pos.mp (by rw [hMmatch.1 e heM]; omega)
        rcases hne_e with ⟨z, hze⟩
        exact Finset.disjoint_left.mp (hdisjC hC₁ hC₂ hneC)
          ((Finset.mem_filter.mp he₁).2 hze) ((Finset.mem_filter.mp he₂).2 hze)
    rw [hsum_eq A' Finset.subset_union_left hA'match, hsum_eq B' Finset.subset_union_right hB'match]
    refine Finset.sum_congr rfl fun C hC => ?_
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    exact hall x
  -- Pick x with a ≠ b! By our 3-line omega argument: 2a ≤ c, 2b ≤ c, c ≤ a + b + 1 ⟹ Odd (a + b)!
  rcases hexists_unbal with ⟨x, hne_ab⟩
  refine ⟨comp x, ?_, ?_⟩
  · rw [hsd]; exact hcomp_closed x
  · rw [hsd, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjAB')]
    have ha2 := hmatch_le A' hA'match (comp x)
    have hb2 := hmatch_le B' hB'match (comp x)
    have hc := hconn_edges x
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjAB')] at hc
    set a := (A'.filter (fun e => e ⊆ comp x)).card
    set b := (B'.filter (fun e => e ⊆ comp x)).card
    have hdiff : a + 1 = b ∨ b + 1 = a := by omega
    rcases hdiff with h | h
    · exact ⟨a, by omega⟩
    · exact ⟨b, by omega⟩

/-- **Orthogonality of Signed-Matching Operators:**
For `r ≠ s`, `E_match n r * E_match n s = 0` in `ℚ[S_n]`. -/
theorem E_match_mul_eq_zero (n r s : ℕ) (hrs : r ≠ s) :
    E_match n r * E_match n s = 0 := by
  classical
  ext w
  rw [monoidAlgebra_coeff_mul_univ]
  simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  -- Rewrite LHS as sum over v of (E_r).coeff (w * v⁻¹) * (E_s).coeff v
  have h1 : (∑ a : Equiv.Perm (Fin n), (E_match n r).coeff a * (E_match n s).coeff (a⁻¹ * w)) =
      ∑ v : Equiv.Perm (Fin n), (E_match n r).coeff (w * v⁻¹) * (E_match n s).coeff v := by
    refine Fintype.sum_equiv (Equiv.mulLeft w⁻¹ |>.trans (Equiv.inv (Equiv.Perm (Fin n)))) _ _ fun a => ?_
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.inv_apply]
    congr 2; group
  rw [h1]
  have hEcoeff : ∀ k u, (E_match n k).coeff u =
      ((∑ M ∈ matchingsOfCard n k, matchSign M u : ℤ) : ℚ) := by
    intro k u
    unfold E_match
    simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
  simp_rw [hEcoeff]
  suffices hZ : (∑ v : Equiv.Perm (Fin n),
      (∑ R ∈ matchingsOfCard n r, matchSign R (w * v⁻¹)) *
      (∑ S ∈ matchingsOfCard n s, matchSign S v)) = (0 : ℤ) by
    have := congrArg (Int.cast (R := ℚ)) hZ
    simpa [Int.cast_sum, Int.cast_mul] using this
  -- For each v, substitute R ↦ R' = R.map v⁻¹ in the first sum!
  have hsubR : ∀ v : Equiv.Perm (Fin n),
      (∑ R ∈ matchingsOfCard n r, matchSign R (w * v⁻¹)) =
      ∑ R' ∈ matchingsOfCard n r, matchSign R' w * matchSign R' v := by
    intro v
    refine Finset.sum_bij (fun R _ => R.map ⟨Finset.map v⁻¹.toEmbedding, Finset.map_injective _⟩) ?_ ?_ ?_ ?_
    · intro R hR
      simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
      refine ⟨⟨?_, ?_⟩, by rw [Finset.card_map, hR.2]⟩
      · intro e he
        rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        simp [hR.1.1 e₀ he₀]
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_map.mp he₁ with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h => hne (by simp [h])
        have hdisj : Disjoint a b := hR.1.2 a ha b hb hab
        rw [Finset.disjoint_left] at hdisj ⊢
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨y, hy, huy⟩
        exact hdisj hu ((v⁻¹.injective huy.symm) ▸ hy)
    · intro R₁ _ R₂ _ h
      exact Finset.map_injective _ h
    · intro R' hR'
      simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hR'
      refine ⟨R'.map ⟨Finset.map v.toEmbedding, Finset.map_injective _⟩, ?_, ?_⟩
      · simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, by rw [Finset.card_map, hR'.2]⟩
        · intro e he
          rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
          simp [hR'.1.1 e₀ he₀]
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_map.mp he₁ with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp he₂ with ⟨b, hb, rfl⟩
          have hab : a ≠ b := fun h => hne (by simp [h])
          have hdisj : Disjoint a b := hR'.1.2 a ha b hb hab
          rw [Finset.disjoint_left] at hdisj ⊢
          intro x hx1 hx2
          rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
          rcases Finset.mem_map.mp hx2 with ⟨y, hy, huy⟩
          exact hdisj hu ((v.injective huy.symm) ▸ hy)
      · ext e
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨e₁, ⟨e₀, he₀, rfl⟩, rfl⟩
          have heq : (e₀.map v.toEmbedding).map v⁻¹.toEmbedding = e₀ := by
            ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
            exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by simpa [← h] using hz,
              fun hx => ⟨v x, ⟨x, hx, rfl⟩, by simp⟩⟩
          rwa [heq]
        · intro he
          refine ⟨e.map v.toEmbedding, ⟨e, he, rfl⟩, ?_⟩
          ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by simpa [← h] using hz,
            fun hx => ⟨v x, ⟨x, hx, rfl⟩, by simp⟩⟩
    · intro R hR
      simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hR
      unfold matchSign
      rw [Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he => ?_
      simp only [Function.Embedding.coeFn_mk]
      have hcard : (e.map v⁻¹.toEmbedding).card = 2 := by rw [Finset.card_map, hR.1.1 e he]
      have hback : (e.map v⁻¹.toEmbedding).map v.toEmbedding = e := by
        ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by simpa [← h] using hz,
          fun hx => ⟨v⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩⟩
      have := edgeSign_map_mul_inv (e.map v⁻¹.toEmbedding) hcard w v
      rwa [hback] at this
  simp_rw [hsubR, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun R' hR' => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S hS => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  suffices hzero : (∑ v : Equiv.Perm (Fin n), matchSign R' v * matchSign S v) = 0 by
    rw [hzero, mul_zero]
  -- Simplify matchSign R' v * matchSign S v = ∏ e ∈ symmDiff R' S, edgeSign e v!
  have hsd_prod : ∀ v : Equiv.Perm (Fin n),
      matchSign R' v * matchSign S v = ∏ e ∈ symmDiff R' S, edgeSign e v := by
    intro v
    unfold matchSign
    have hRsplit : (∏ e ∈ R', edgeSign e v) =
        (∏ e ∈ R' \ S, edgeSign e v) * (∏ e ∈ R' ∩ S, edgeSign e v) := by
      have h1 := (Finset.prod_sdiff (s₁ := R' ∩ S) (s₂ := R') Finset.inter_subset_left
        (f := fun e => edgeSign e v)).symm
      have h2 : R' \ (R' ∩ S) = R' \ S := by ext e; simp
      rw [h2] at h1
      exact h1
    have hSsplit : (∏ e ∈ S, edgeSign e v) =
        (∏ e ∈ S \ R', edgeSign e v) * (∏ e ∈ S ∩ R', edgeSign e v) := by
      have h1 := (Finset.prod_sdiff (s₁ := S ∩ R') (s₂ := S) Finset.inter_subset_left
        (f := fun e => edgeSign e v)).symm
      have h2 : S \ (S ∩ R') = S \ R' := by ext e; simp
      rw [h2] at h1
      exact h1
    have hsq : (∏ e ∈ R' ∩ S, edgeSign e v) * (∏ e ∈ S ∩ R', edgeSign e v) = 1 := by
      rw [Finset.inter_comm S R', ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun e _ => edgeSign_sq e v
    have hdisj : Disjoint (R' \ S) (S \ R') := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hunion : symmDiff R' S = (R' \ S) ∪ (S \ R') := by ext e; simp [symmDiff]
    rw [hRsplit, hSsplit, hunion, Finset.prod_union hdisj]
    calc (∏ e ∈ R' \ S, edgeSign e v) * (∏ e ∈ R' ∩ S, edgeSign e v) *
          ((∏ e ∈ S \ R', edgeSign e v) * (∏ e ∈ S ∩ R', edgeSign e v))
        = (∏ e ∈ R' \ S, edgeSign e v) * (∏ e ∈ S \ R', edgeSign e v) *
          ((∏ e ∈ R' ∩ S, edgeSign e v) * (∏ e ∈ S ∩ R', edgeSign e v)) := by ring
      _ = (∏ e ∈ R' \ S, edgeSign e v) * (∏ e ∈ S \ R', edgeSign e v) := by rw [hsq, mul_one]
  simp_rw [hsd_prod]
  -- Obtain a component C of symmDiff R' S with an ODD number of edges!
  simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hR' hS
  rcases exists_odd_component_of_card_ne R' S hR'.1 hS.1 (by omega) with ⟨C, hCclosed, hCodd⟩
  -- Define the sign-reversing involution Φ on S_n: reverse the sorted values of v on C, fix outside C!
  let revC (v : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
    let V := C.map v.toEmbedding
    let isoV : Fin C.card ≃o V := Finset.orderIsoOfFin V (Finset.card_map _)
    let f : Fin n → Fin n := fun x =>
      if hx : x ∈ C then (isoV (Fin.rev (isoV.symm ⟨v x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩))).1
      else v x
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun x y hxy => by
      dsimp only [f] at hxy
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · rw [dite_eq_left hx, dite_eq_left hy] at hxy
        have h1 := isoV.symm.injective (Fin.rev_injective (isoV.injective (Subtype.ext hxy)))
        exact v.injective (congrArg Subtype.val h1)
      · rw [dite_eq_left hx, dite_eq_right hy] at hxy
        have hmem := (isoV (Fin.rev (isoV.symm ⟨v x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩))).2
        rw [hxy] at hmem
        rcases Finset.mem_map.mp hmem with ⟨z, hz, hzy⟩
        exact absurd ((v.injective hzy) ▸ hz) hy
      · rw [dite_eq_right hx, dite_eq_left hy] at hxy
        have hmem := (isoV (Fin.rev (isoV.symm ⟨v y, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩))).2
        rw [← hxy] at hmem
        rcases Finset.mem_map.mp hmem with ⟨z, hz, hzx⟩
        exact absurd ((v.injective hzx) ▸ hz) hx
      · rw [dite_eq_right hx, dite_eq_right hy] at hxy
        exact v.injective hxy)
  have hrev_apply_mem : ∀ (v : Equiv.Perm (Fin n)) (x : Fin n) (hx : x ∈ C),
      revC v x =
        ((Finset.orderIsoOfFin (C.map v.toEmbedding) (Finset.card_map _))
          (Fin.rev ((Finset.orderIsoOfFin (C.map v.toEmbedding) (Finset.card_map _)).symm
            ⟨v x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩))).1 := by
    intro v x hx
    simp only [revC, Equiv.ofBijective_apply, dite_eq_left hx]
  have hrev_apply_notMem : ∀ (v : Equiv.Perm (Fin n)) (x : Fin n) (hx : x ∉ C),
      revC v x = v x := by
    intro v x hx
    simp only [revC, Equiv.ofBijective_apply, dite_eq_right hx]
  -- revC is an involution!
  have hrev_inv : ∀ v : Equiv.Perm (Fin n), revC (revC v) = v := by
    intro v
    have hVeq : C.map (revC v).toEmbedding = C.map v.toEmbedding := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        simp only [Equiv.toEmbedding_apply, hrev_apply_mem v x hx]
        exact ((Finset.orderIsoOfFin (C.map v.toEmbedding) (Finset.card_map _)) _).2
      · intro hy
        let isoV : Fin C.card ≃o C.map v.toEmbedding :=
          Finset.orderIsoOfFin (C.map v.toEmbedding) (Finset.card_map _)
        have hmem := (isoV (Fin.rev (isoV.symm ⟨y, hy⟩))).2
        rcases Finset.mem_map.mp hmem with ⟨x, hx, hxv⟩
        refine Finset.mem_map.mpr ⟨x, hx, ?_⟩
        simp only [Equiv.toEmbedding_apply, hrev_apply_mem v x hx]
        have hsub : (⟨v x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩ : C.map v.toEmbedding) =
            isoV (Fin.rev (isoV.symm ⟨y, hy⟩)) := Subtype.ext hxv
        change (isoV (Fin.rev (isoV.symm ⟨v x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩))).1 = y
        rw [hsub]
        simp [isoV]
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ C
    · have h1 : ∀ (V₁ V₂ : Finset (Fin n)) (h1 : V₁.card = C.card) (h2 : V₂.card = C.card)
          (heq : V₁ = V₂) (y : Fin n) (hy₁ : y ∈ V₁) (hy₂ : y ∈ V₂),
          ((Finset.orderIsoOfFin V₁ h1) (Fin.rev ((Finset.orderIsoOfFin V₁ h1).symm ⟨y, hy₁⟩))).1 =
          ((Finset.orderIsoOfFin V₂ h2) (Fin.rev ((Finset.orderIsoOfFin V₂ h2).symm ⟨y, hy₂⟩))).1 := by
        intro V₁ V₂ h1 h2 heq; subst heq; intros; rfl
      rw [hrev_apply_mem (revC v) x hx]
      have hrvx : revC v x ∈ C.map v.toEmbedding := by
        rw [← hVeq]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      rw [h1 _ (C.map v.toEmbedding) (Finset.card_map _) (Finset.card_map _) hVeq (revC v x) _ hrvx]
      have hrv_val : (⟨revC v x, hrvx⟩ : C.map v.toEmbedding) =
          Finset.orderIsoOfFin (C.map v.toEmbedding) (Finset.card_map _)
            (Fin.rev ((Finset.orderIsoOfFin (C.map v.toEmbedding) (Finset.card_map _)).symm
              ⟨v x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩)) := Subtype.ext (hrev_apply_mem v x hx)
      rw [hrv_val]
      simp
    · rw [hrev_apply_notMem (revC v) x hx, hrev_apply_notMem v x hx]
  -- revC negates edgeSign e on edges e ⊆ C and preserves edgeSign e on edges disjoint from C!
  have hrev_sign : ∀ (v : Equiv.Perm (Fin n)) (e : Finset (Fin n)),
      e ∈ symmDiff R' S →
      edgeSign e (revC v) = if e ⊆ C then -edgeSign e v else edgeSign e v := by
    intro v e he
    have he2 : e.card = 2 := by
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hR'.1.1 e h1
      · exact hS.1.1 e h2
    rcases Finset.card_eq_two.mp he2 with ⟨a, b, hab, rfl⟩
    suffices h : ∀ x y : Fin n, x < y → ({x, y} : Finset (Fin n)) ∈ symmDiff R' S →
        edgeSign ({x, y} : Finset (Fin n)) (revC v) =
        if ({x, y} : Finset (Fin n)) ⊆ C then -edgeSign ({x, y} : Finset (Fin n)) v
        else edgeSign ({x, y} : Finset (Fin n)) v by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact h a b hlt he
      · rw [Finset.pair_comm]; exact h b a hgt (by rwa [Finset.pair_comm])
    intro x y hxy hxy_in
    have he_iff : ∀ u : Equiv.Perm (Fin n),
        (∀ i ∈ ({x, y} : Finset (Fin n)), ∀ j ∈ ({x, y} : Finset (Fin n)), i < j → u i < u j) ↔
        u x < u y := by
      intro u; constructor
      · intro h; exact h x (by simp) y (by simp) hxy
      · intro h i hi j hj hij
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd hij (lt_irrefl _)
        · exact h
        · exact absurd (lt_trans hxy hij) (lt_irrefl _)
        · exact absurd hij (lt_irrefl _)
    unfold edgeSign
    simp only [he_iff]
    rcases hCclosed _ hxy_in with hsub | hdisj
    · rw [ite_eq_left hsub]
      have hxC : x ∈ C := hsub (by simp)
      have hyC : y ∈ C := hsub (by simp)
      let isoV : Fin C.card ≃o C.map v.toEmbedding :=
        Finset.orderIsoOfFin (C.map v.toEmbedding) (Finset.card_map _)
      have hrv_iff : revC v x < revC v y ↔ v y < v x := by
        rw [hrev_apply_mem v x hxC, hrev_apply_mem v y hyC]
        change (isoV (Fin.rev (isoV.symm ⟨v x, Finset.mem_map.mpr ⟨x, hxC, rfl⟩⟩))).1 <
            (isoV (Fin.rev (isoV.symm ⟨v y, Finset.mem_map.mpr ⟨y, hyC, rfl⟩⟩))).1 ↔ _
        have hlt1 : (isoV (Fin.rev (isoV.symm ⟨v x, Finset.mem_map.mpr ⟨x, hxC, rfl⟩⟩))).1 <
            (isoV (Fin.rev (isoV.symm ⟨v y, Finset.mem_map.mpr ⟨y, hyC, rfl⟩⟩))).1 ↔
            Fin.rev (isoV.symm ⟨v x, Finset.mem_map.mpr ⟨x, hxC, rfl⟩⟩) <
            Fin.rev (isoV.symm ⟨v y, Finset.mem_map.mpr ⟨y, hyC, rfl⟩⟩) :=
          isoV.strictMono.lt_iff_lt
        rw [hlt1, Fin.rev_lt_rev]
        exact isoV.symm.strictMono.lt_iff_lt
      have hne : v x ≠ v y := fun h => (ne_of_lt hxy) (v.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬ revC v x < revC v y := mt hrv_iff.mp (not_lt_of_gt hlt)
        rw [ite_eq_right hnot, ite_eq_left hlt]
      · have hpos : revC v x < revC v y := hrv_iff.mpr hgt
        rw [ite_eq_left hpos, ite_eq_right (not_lt_of_gt hgt)]; norm_num
    · have hnsub : ¬ ({x, y} : Finset (Fin n)) ⊆ C := fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x {y}) (h (Finset.mem_insert_self x {y}))
      rw [ite_eq_right hnsub]
      have hxC : x ∉ C := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x {y})
      have hyC : y ∉ C := Finset.disjoint_left.mp hdisj
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rw [hrev_apply_notMem v x hxC, hrev_apply_notMem v y hyC]
  -- Hence ∏ e ∈ symmDiff R' S, edgeSign e (revC v) = -(∏ e ∈ symmDiff R' S, edgeSign e v)!
  have hneg : ∀ v : Equiv.Perm (Fin n),
      (∏ e ∈ symmDiff R' S, edgeSign e (revC v)) = -(∏ e ∈ symmDiff R' S, edgeSign e v) := by
    intro v
    have hcongr := Finset.prod_congr rfl fun e he => hrev_sign v e he
    rw [hcongr]
    rw [← Finset.prod_filter_mul_prod_filter_not (symmDiff R' S) (fun e => e ⊆ C)]
    have hL : (∏ e ∈ (symmDiff R' S).filter (fun e => e ⊆ C),
        if e ⊆ C then -edgeSign e v else edgeSign e v) =
        (-1 : ℤ) ^ ((symmDiff R' S).filter (fun e => e ⊆ C)).card *
        ∏ e ∈ (symmDiff R' S).filter (fun e => e ⊆ C), edgeSign e v := by
      have h1 : ∀ e ∈ (symmDiff R' S).filter (fun e => e ⊆ C),
          (if e ⊆ C then -edgeSign e v else edgeSign e v) = (-1 : ℤ) * edgeSign e v := by
        intro e he; rw [ite_eq_left (Finset.mem_filter.mp he).2]; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
    have hR : (∏ e ∈ (symmDiff R' S).filter (fun e => ¬ e ⊆ C),
        if e ⊆ C then -edgeSign e v else edgeSign e v) =
        ∏ e ∈ (symmDiff R' S).filter (fun e => ¬ e ⊆ C), edgeSign e v :=
      Finset.prod_congr rfl fun e he => ite_eq_right (Finset.mem_filter.mp he).2
    rw [hL, hR, Odd.neg_one_pow hCodd, mul_assoc,
      Finset.prod_filter_mul_prod_filter_not (symmDiff R' S) (fun e => e ⊆ C)]
    ring
  -- Sum over v equals its own negation via the involution revC, hence 0!
  set S_tot : ℤ := ∑ v : Equiv.Perm (Fin n), ∏ e ∈ symmDiff R' S, edgeSign e v
  have hS_eq : S_tot = -S_tot := by
    dsimp only [S_tot]
    rw [← Finset.sum_neg_distrib]
    let hequiv : Equiv.Perm (Equiv.Perm (Fin n)) :=
      { toFun := revC, invFun := revC, left_inv := hrev_inv, right_inv := hrev_inv }
    refine Fintype.sum_equiv hequiv _ _ fun v => ?_
    change (∏ e ∈ symmDiff R' S, edgeSign e v) = -(∏ e ∈ symmDiff R' S, edgeSign e (revC v))
    rw [hneg v, neg_neg]
  omega

/-- Number of `k`-matchings on `Fin n` containing a fixed `r`-matching `R` depends only on `n, k, r`. -/
lemma card_matchings_containing (n k r : ℕ) (R : Finset (Finset (Fin n)))
    (hR : R ∈ matchingsOfCard n r) :
    ((matchingsOfCard n k).filter (fun M => R ⊆ M)).card =
      (matchingsOfCard (n - 2 * r) (k - r)).card * (if r ≤ k then 1 else 0) := by
  classical
  simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hR
  by_cases hrk : r ≤ k
  · rw [ite_eq_left hrk, mul_one]
    -- The remaining vertices outside R.biUnion id have cardinality n - 2r!
    let used : Finset (Fin n) := R.biUnion id
    have hused_card : used.card = 2 * r := by
      dsimp only [used]
      rw [Finset.card_biUnion (isMatching_pairwiseDisjoint hR.1)]
      have h2 : ∀ e ∈ R, (id e).card = 2 := fun e he => hR.1.1 e he
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hR.2, mul_comm]
    have hrem_card : (Finset.univ \ used).card = n - 2 * r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin, hused_card]
    let iso : (Finset.univ \ used : Finset (Fin n)) ≃o Fin (n - 2 * r) :=
      (Finset.orderIsoOfFin (Finset.univ \ used) hrem_card).symm
    let toRem (e : Finset (Fin n)) : Finset (Fin (n - 2 * r)) :=
      Finset.univ.filter (fun i => (iso.symm i).1 ∈ e)
    let fromRem (e : Finset (Fin (n - 2 * r))) : Finset (Fin n) :=
      e.image (fun i => (iso.symm i).1)
    have hfrom_inj : Function.Injective fromRem := by
      intro e₁ e₂ h
      ext i
      have hm := Finset.ext_iff.mp h (iso.symm i).1
      simp only [fromRem, Finset.mem_image] at hm
      constructor
      · intro hi
        rcases hm.mp ⟨i, hi, rfl⟩ with ⟨j, hj, hji⟩
        exact (iso.symm.injective (Subtype.ext hji)) ▸ hj
      · intro hi
        rcases hm.mpr ⟨i, hi, rfl⟩ with ⟨j, hj, hji⟩
        exact (iso.symm.injective (Subtype.ext hji)) ▸ hj
    have hfrom_card : ∀ e, (fromRem e).card = e.card := fun e =>
      Finset.card_image_of_injective e (fun i j h => iso.symm.injective (Subtype.ext h))
    have hto_from : ∀ e, toRem (fromRem e) = e := by
      intro e; ext i
      simp only [toRem, fromRem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨j, hj, hji⟩ => (iso.symm.injective (Subtype.ext hji)) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    have hfrom_to : ∀ e : Finset (Fin n), Disjoint e used → fromRem (toRem e) = e := by
      intro e hdisj; ext x
      simp only [fromRem, toRem, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hxrem : x ∈ Finset.univ \ used :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
        exact ⟨iso ⟨x, hxrem⟩, by simpa using hx, by simp⟩
    refine Finset.card_bij (fun M _ => (M \ R).image toRem) ?_ ?_ ?_
    · intro M hM
      simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      have hdisj_e : ∀ e ∈ M \ R, Disjoint e used := by
        intro e he
        rw [Finset.mem_sdiff] at he
        rw [Finset.disjoint_left]
        intro x hxe hxused
        rcases Finset.mem_biUnion.mp hxused with ⟨e', he', hxe'⟩
        have hne : e ≠ e' := fun h => he.2 (h ▸ he')
        exact Finset.disjoint_left.mp (hM.1.1.2 e he.1 e' (hM.2 he') hne) hxe hxe'
      have hinj_on : Set.InjOn toRem (M \ R : Finset (Finset (Fin n))) := by
        intro e₁ he₁ e₂ he₂ heq
        rw [← hfrom_to e₁ (hdisj_e e₁ (Finset.mem_coe.mp he₁)),
            ← hfrom_to e₂ (hdisj_e e₂ (Finset.mem_coe.mp he₂)), heq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [← hfrom_card, hfrom_to e (hdisj_e e he), hM.1.1.1 e (Finset.mem_sdiff.mp he).1]
      · intro e₁' he₁' e₂' he₂' hne
        rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
        have hne0 : e₁ ≠ e₂ := fun h => hne (by simp [h])
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        exact Finset.disjoint_left.mp (hM.1.1.2 e₁ (Finset.mem_sdiff.mp he₁).1
          e₂ (Finset.mem_sdiff.mp he₂).1 hne0)
          (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
      · rw [Finset.card_image_of_injOn hinj_on, Finset.card_sdiff_of_subset hM.2, hM.1.2, hR.2]
    · intro M₁ hM₁ M₂ hM₂ heq
      simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hM₁ hM₂
      have hback : ∀ M : Finset (Finset (Fin n)), isMatching M → R ⊆ M →
          ((M \ R).image toRem).image fromRem = M \ R := by
        intro M hMm hRM
        ext e
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨e', ⟨e₀, he₀, rfl⟩, rfl⟩
          have hdisj : Disjoint e₀ used := by
            rw [Finset.mem_sdiff] at he₀
            rw [Finset.disjoint_left]
            intro x hxe hxused
            rcases Finset.mem_biUnion.mp hxused with ⟨e'', he'', hxe''⟩
            exact Finset.disjoint_left.mp (hMm.2 e₀ he₀.1 e'' (hRM he'') (fun h => he₀.2 (h ▸ he''))) hxe hxe''
          rwa [hfrom_to e₀ hdisj]
        · intro he
          have hdisj : Disjoint e used := by
            rw [Finset.mem_sdiff] at he
            rw [Finset.disjoint_left]
            intro x hxe hxused
            rcases Finset.mem_biUnion.mp hxused with ⟨e'', he'', hxe''⟩
            exact Finset.disjoint_left.mp (hMm.2 e he.1 e'' (hRM he'') (fun h => he.2 (h ▸ he''))) hxe hxe''
          exact ⟨toRem e, ⟨e, he, rfl⟩, hfrom_to e hdisj⟩
      have hsdiff : M₁ \ R = M₂ \ R := by
        rw [← hback M₁ hM₁.1.1 hM₁.2, ← hback M₂ hM₂.1.1 hM₂.2, heq]
      rw [← Finset.sdiff_union_of_subset hM₁.2, ← Finset.sdiff_union_of_subset hM₂.2, hsdiff]
    · intro N hN
      simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hN
      let N' := N.image fromRem
      have hdisjRN' : Disjoint R N' := by
        rw [Finset.disjoint_left]
        intro e heR heN'
        rcases Finset.mem_image.mp heN' with ⟨e', he', rfl⟩
        have hne : e'.Nonempty := Finset.card_pos.mp (by rw [hN.1.1 e' he']; omega)
        rcases hne with ⟨i, hi⟩
        have hx1 : (iso.symm i).1 ∈ fromRem e' := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        have hx2 : (iso.symm i).1 ∈ used := Finset.mem_biUnion.mpr ⟨fromRem e', heR, hx1⟩
        exact (Finset.mem_sdiff.mp (iso.symm i).2).2 hx2
      refine ⟨R ∪ N', ?_, ?_⟩
      · simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.subset_union_left⟩
        · intro e he
          rcases Finset.mem_union.mp he with h1 | h2
          · exact hR.1.1 e h1
          · rcases Finset.mem_image.mp h2 with ⟨e', he', rfl⟩
            rw [hfrom_card, hN.1.1 e' he']
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
          rcases Finset.mem_union.mp he₂ with h2 | h2
          · exact hR.1.2 e₁ h1 e₂ h2 hne
          · rcases Finset.mem_image.mp h2 with ⟨e', he', rfl⟩
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
            exact (Finset.mem_sdiff.mp (iso.symm i).2).2 (Finset.mem_biUnion.mpr ⟨e₁, h1, hx1⟩)
          · rcases Finset.mem_image.mp h1 with ⟨e', he', rfl⟩
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
            exact (Finset.mem_sdiff.mp (iso.symm i).2).2 (Finset.mem_biUnion.mpr ⟨e₂, h2, hx2⟩)
          · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩
            have hab : a ≠ b := fun h => hne (by simp [h])
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨j, hj, hji⟩
            have hij : i = j := iso.symm.injective (Subtype.ext hji.symm)
            exact Finset.disjoint_left.mp (hN.1.2 a ha b hb hab) hi (hij ▸ hj)
        · rw [Finset.card_union_of_disjoint hdisjRN', Finset.card_image_of_injective _ hfrom_inj,
            hR.2, hN.2]
          omega
      · rw [Finset.union_sdiff_cancel_left hdisjRN', Finset.image_image]
        have hcomp : toRem ∘ fromRem = id := funext hto_from
        rw [hcomp, Finset.image_id]
  · rw [ite_eq_right hrk, mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M hM hRM
    simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    have hle := Finset.card_le_card hRM
    omega

/-- Expansion of `nu ℚ (matchingPartition n k hk)` in the orthogonal signed-matching basis `E_match`. -/
lemma nu_matching_eq_sum_E_match {n k : ℕ} (hk : 2 * k ≤ n) :
    ((2 ^ k : ℕ) : ℚ) • nu ℚ (matchingPartition n k hk) =
      ∑ r ∈ Finset.range (k + 1),
        ((matchingsOfCard (n - 2 * r) (k - r)).card : ℚ) • E_match n r := by
  classical
  -- Step 1: noninv (matchingPartition n k hk) w = #{M ∈ matchingsOfCard n k | ∀ e ∈ M, edgeSign e w = 1}!
  have hnoninv : ∀ w : Equiv.Perm (Fin n),
      noninv (matchingPartition n k hk) w =
      ((matchingsOfCard n k).filter (fun M => ∀ e ∈ M, edgeSign e w = 1)).card := by
    intro w
    unfold noninv
    -- Bijection between SetPartitions of type (2^k, 1^{n-2k}) and k-matchings M (via filtering card = 2)!
    refine Finset.card_bij (fun P _ => P.parts.filter (fun B => B.card = 2)) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hcard2 : (P.parts.filter (fun B => B.card = 2)).card = k := by
        have h1 : (blockType P).count 2 = (matchingPartition n k hk).parts.count 2 := by rw [hP.1]
        have h2 : (matchingPartition n k hk).parts.count 2 = k := by
          unfold matchingPartition
          simp [Multiset.count_add, Multiset.count_replicate]
        have h3 : (blockType P).count 2 = (P.parts.filter (fun B => B.card = 2)).card := by
          unfold blockType
          rw [Multiset.count_map, Finset.card_def]
          congr 1
          change Multiset.filter (fun a => 2 = a.card) P.parts.val =
            Multiset.filter (fun B => B.card = 2) P.parts.val
          congr 1; ext B; exact eq_comm
        omega
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun e he => (Finset.mem_filter.mp he).2,
        fun e₁ h1 e₂ h2 hne =>
          P.supIndep.pairwiseDisjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne⟩,
        hcard2⟩, fun e he => ?_⟩
      unfold edgeSign
      rw [ite_eq_left (hP.2 e (Finset.mem_filter.mp he).1)]
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
      have hall_le2 : ∀ P : SetPartition n, blockType P = (matchingPartition n k hk).parts →
          ∀ B ∈ P.parts, B.card = 1 ∨ B.card = 2 := by
        intro P hbt B hB
        have hmem : B.card ∈ (matchingPartition n k hk).parts := by
          rw [← hbt]; exact Multiset.mem_map.mpr ⟨B, hB, rfl⟩
        rcases Multiset.mem_add.mp hmem with h2 | h1
        · exact Or.inr (Multiset.mem_replicate.mp h2).2
        · exact Or.inl (Multiset.mem_replicate.mp h1).2
      have huniq : ∀ P : SetPartition n, blockType P = (matchingPartition n k hk).parts →
          ∀ B, B ∈ P.parts ↔ B ∈ P.parts.filter (fun C => C.card = 2) ∨
            ∃ x ∉ (P.parts.filter (fun C => C.card = 2)).biUnion id, B = {x} := by
        intro P hbt B
        constructor
        · intro hB
          rcases hall_le2 P hbt B hB with h1 | h2
          · right
            rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
            refine ⟨x, fun hx => ?_, rfl⟩
            rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
            have hCP := (Finset.mem_filter.mp hC).1
            have hne : ({x} : Finset (Fin n)) ≠ C := by
              intro h; have := (Finset.mem_filter.mp hC).2; rw [← h] at this; simp at this
            exact Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hB hCP hne)
              (Finset.mem_singleton_self x) hxC
          · exact Or.inl (Finset.mem_filter.mpr ⟨hB, h2⟩)
        · rintro (h2 | ⟨x, hxnot, rfl⟩)
          · exact (Finset.mem_filter.mp h2).1
          · have hx : x ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ x
            rw [← P.sup_parts, Finset.mem_sup] at hx
            rcases hx with ⟨C, hC, hxC⟩
            rcases hall_le2 P hbt C hC with h1 | h2
            · rcases Finset.card_eq_one.mp h1 with ⟨y, rfl⟩
              exact (Finset.mem_singleton.mp hxC) ▸ hC
            · exfalso
              exact hxnot (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, h2⟩, hxC⟩)
      ext B
      rw [huniq P₁ hP₁.1 B, huniq P₂ hP₂.1 B, heq]
    · intro M hM
      simp only [matchingsOfCard, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      let used : Finset (Fin n) := M.biUnion id
      let P : SetPartition n :=
        { parts := M ∪ (Finset.univ \ used).image (fun x => ({x} : Finset (Fin n)))
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A hA B hB hAB
            change Disjoint A B
            rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
            rcases Finset.mem_union.mp hB with hB1 | hB2
            · exact hM.1.1.2 A hA1 B hB1 hAB
            · rcases Finset.mem_image.mp hB2 with ⟨y, hy, rfl⟩
              exact Finset.disjoint_singleton_right.mpr
                (fun hyA => (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨A, hA1, hyA⟩))
            · rcases Finset.mem_image.mp hA2 with ⟨x, hx, rfl⟩
              exact Finset.disjoint_singleton_left.mpr
                (fun hxB => (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨B, hB1, hxB⟩))
            · rcases Finset.mem_image.mp hA2 with ⟨x, _, rfl⟩
              rcases Finset.mem_image.mp hB2 with ⟨y, _, rfl⟩
              exact Finset.disjoint_singleton.mpr (fun h => hAB (by simp [h]))
          sup_parts := by
            ext x
            simp only [Finset.mem_sup, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
              Finset.mem_univ, true_and, iff_true]
            by_cases hx : x ∈ used
            · rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
              exact ⟨e, Or.inl he, hxe⟩
            · exact ⟨{x}, Or.inr ⟨x, hx, rfl⟩, Finset.mem_singleton_self x⟩
          bot_notMem := by
            intro h
            rcases Finset.mem_union.mp h with h1 | h2
            · have := hM.1.1.1 ⊥ h1; simp at this
            · rcases Finset.mem_image.mp h2 with ⟨x, _, hx⟩
              have : ({x} : Finset (Fin n)).card = 0 := by rw [hx]; rfl
              simp at this }
      have hdisjP : Disjoint M ((Finset.univ \ used).image (fun x => ({x} : Finset (Fin n)))) := by
        rw [Finset.disjoint_left]
        intro e heM heS
        rcases Finset.mem_image.mp heS with ⟨x, _, rfl⟩
        have := hM.1.1.1 {x} heM; simp at this
      have hused_card : used.card = 2 * k := by
        dsimp only [used]
        rw [Finset.card_biUnion (isMatching_pairwiseDisjoint hM.1.1)]
        have h2 : ∀ e ∈ M, (id e).card = 2 := fun e he => hM.1.1.1 e he
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hM.1.2, mul_comm]
      have hbt : blockType P = (matchingPartition n k hk).parts := by
        change (M ∪ (Finset.univ \ used).image (fun x => ({x} : Finset (Fin n)))).val.map Finset.card =
          Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1
        rw [← Finset.disjUnion_eq_union _ _ hdisjP, Finset.disjUnion_val, Multiset.map_add]
        congr 1
        · have h1 : M.val.map Finset.card = M.val.map (fun _ => 2) :=
            Multiset.map_congr rfl fun e he => hM.1.1.1 e he
          rw [h1, Multiset.map_const', ← Finset.card_def, hM.1.2]
        · have hinj : Function.Injective (fun x : Fin n => ({x} : Finset (Fin n))) :=
            fun x y h => Finset.singleton_injective h
          rw [Finset.image_val_of_injOn (fun x _ y _ h => hinj h), Multiset.map_map]
          have hfun : (Finset.card ∘ fun x : Fin n => ({x} : Finset (Fin n))) = fun _ => 1 := by
            ext x; simp
          rw [hfun, Multiset.map_const', ← Finset.card_def,
            Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin,
            hused_card]
      have hinc : isBlockIncreasing P w := by
        intro B hB i hi j hj hij
        rcases Finset.mem_union.mp hB with h1 | h2
        · have hs := hM.2 B h1
          unfold edgeSign at hs
          split_ifs at hs with hgood
          exact hgood i hi j hj hij
        · rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩
          have hi' := Finset.mem_singleton.mp hi
          have hj' := Finset.mem_singleton.mp hj
          omega
      refine ⟨P, by simp [hbt, hinc], ?_⟩
      ext B
      simp only [P, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨h1 | ⟨x, _, rfl⟩, hc⟩
        · exact h1
        · simp at hc
      · intro hB; exact ⟨Or.inl hB, hM.1.1.1 B hB⟩
  -- Step 2: Expand 2^k * noninv = ∑ M ∈ matchingsOfCard n k, ∏ e ∈ M, (1 + edgeSign e w)
  --         = ∑ r ≤ k, card(matchingsOfCard (n - 2r) (k - r)) * ∑ R ∈ matchingsOfCard n r, matchSign R w!
  ext w
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, nu_coeff, hnoninv]
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  have hEcoeff : ∀ r, (E_match n r).coeff w =
      ((∑ R ∈ matchingsOfCard n r, matchSign R w : ℤ) : ℚ) := by
    intro r; unfold E_match; simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
  simp_rw [hEcoeff]
  suffices hZ :
      ((2 : ℤ) ^ k) * (((matchingsOfCard n k).filter (fun M => ∀ e ∈ M, edgeSign e w = 1)).card : ℤ) =
      ∑ r ∈ Finset.range (k + 1),
        ((matchingsOfCard (n - 2 * r) (k - r)).card : ℤ) *
          (∑ R ∈ matchingsOfCard n r, matchSign R w) by
    have := congrArg (Int.cast (R := ℚ)) hZ
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow] using this
  -- Rewrite LHS as ∑ M ∈ matchingsOfCard n k, ∏ e ∈ M, (1 + edgeSign e w)
  have hLHS :
      ((2 : ℤ) ^ k) * (((matchingsOfCard n k).filter (fun M => ∀ e ∈ M, edgeSign e w = 1)).card : ℤ) =
      ∑ M ∈ matchingsOfCard n k, ∏ e ∈ M, (1 + edgeSign e w) := by
    have hprod_val : ∀ M ∈ matchingsOfCard n k,
        (∏ e ∈ M, (1 + edgeSign e w)) =
        if ∀ e ∈ M, edgeSign e w = 1 then (2 : ℤ) ^ k else 0 := by
      intro M hM
      have hMc : M.card = k := (Finset.mem_filter.mp hM).2.2
      by_cases hall : ∀ e ∈ M, edgeSign e w = 1
      · rw [ite_eq_left hall]
        have h2 : ∀ e ∈ M, (1 + edgeSign e w) = 2 := fun e he => by rw [hall e he]; norm_num
        rw [Finset.prod_congr rfl h2, Finset.prod_const, hMc]
      · rw [ite_eq_right hall]
        push Not at hall
        rcases hall with ⟨e, he, hne⟩
        have h0 : 1 + edgeSign e w = 0 := by
          unfold edgeSign at hne ⊢
          split_ifs at hne ⊢ <;> omega
        exact Finset.prod_eq_zero he h0
    rw [Finset.sum_congr rfl hprod_val, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [hLHS]
  -- Expand ∏ e ∈ M, (1 + edgeSign e w) = ∑ R ∈ M.powerset, matchSign R w!
  have hexp : ∀ M ∈ matchingsOfCard n k,
      (∏ e ∈ M, (1 + edgeSign e w)) = ∑ R ∈ M.powerset, matchSign R w := by
    intro M _
    have h1 := Finset.prod_add (fun _ => (1 : ℤ)) (fun e => edgeSign e w) M
    simp only [Finset.prod_const_one, one_mul] at h1
    rw [h1]
    refine Finset.sum_bij (fun S _ => M \ S) ?_ ?_ ?_ ?_
    · intro S hS; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₁)
      have h2 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₂)
      rw [← h1, ← h2, h]
    · intro R hR
      refine ⟨M \ R, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hR)⟩
    · intro S _; rfl
  rw [Finset.sum_congr rfl hexp]
  -- Swap sum over M and R, grouping R by its cardinality r ∈ range (k + 1)!
  have hgroup :
      (∑ M ∈ matchingsOfCard n k, ∑ R ∈ M.powerset, matchSign R w) =
      ∑ r ∈ Finset.range (k + 1),
        ∑ R ∈ matchingsOfCard n r,
          (((matchingsOfCard n k).filter (fun M => R ⊆ M)).card : ℤ) * matchSign R w := by
    have hinner : ∀ M ∈ matchingsOfCard n k,
        (∑ R ∈ M.powerset, matchSign R w) =
        ∑ r ∈ Finset.range (k + 1), ∑ R ∈ matchingsOfCard n r,
          if R ⊆ M then matchSign R w else 0 := by
      intro M hM
      have hMm := (Finset.mem_filter.mp hM).2.1
      have hMc := (Finset.mem_filter.mp hM).2.2
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext R
        simp only [Finset.mem_filter, Finset.mem_powerset, matchingsOfCard, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hRM, rfl⟩
          exact ⟨⟨⟨fun e he => hMm.1 e (hRM he),
            fun e₁ h1 e₂ h2 hne => hMm.2 e₁ (hRM h1) e₂ (hRM h2) hne⟩, rfl⟩, hRM⟩
        · rintro ⟨⟨_, rfl⟩, hRM⟩
          exact ⟨hRM, rfl⟩
      · intro R hR
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hMc ▸ Finset.card_le_card (Finset.mem_powerset.mp hR)))
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [card_matchings_containing n k r R hR, ite_eq_left hrk, mul_one]

/-- **RSW14 Theorem 1.6 (`matchings_commute`):**
Any two partitions with all parts at most `2` yield commuting operators in `R[S_n]`. -/
theorem matchings_commute (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (lam gam : Nat.Partition n) (hlam : HasPartsLeTwo lam) (hgam : HasPartsLeTwo gam) :
    nu R lam * nu R gam = nu R gam * nu R lam := by
  rw [nu_comm_iff_nat lam gam R, ← nu_comm_iff_nat lam gam ℚ]
  rcases (hasPartsLeTwo_iff_exists lam).mp hlam with ⟨k, hk, rfl⟩
  rcases (hasPartsLeTwo_iff_exists gam).mp hgam with ⟨l, hl, rfl⟩
  -- Multiply both sides by 2^k * 2^l ≠ 0
  have h2k : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
  have h2l : ((2 ^ l : ℕ) : ℚ) ≠ 0 := by positivity
  suffices hmul :
      (((2 ^ k : ℕ) : ℚ) • nu ℚ (matchingPartition n k hk)) *
      (((2 ^ l : ℕ) : ℚ) • nu ℚ (matchingPartition n l hl)) =
      (((2 ^ l : ℕ) : ℚ) • nu ℚ (matchingPartition n l hl)) *
      (((2 ^ k : ℕ) : ℚ) • nu ℚ (matchingPartition n k hk)) by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm ((2 ^ l : ℕ) : ℚ)] at hmul
    ext w
    have hw := congrArg (fun f : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) => f.coeff w) hmul
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hw
    exact mul_left_cancel₀ (mul_ne_zero h2k h2l) hw
  rw [nu_matching_eq_sum_E_match hk, nu_matching_eq_sum_E_match hl]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hrs : r = s
  · subst hrs; rw [mul_comm]
  · rw [E_match_mul_eq_zero n r s hrs, E_match_mul_eq_zero n s r (Ne.symm hrs),
      smul_zero, smul_zero]

end RSWShuffling
