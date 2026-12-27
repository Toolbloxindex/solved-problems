module

public import DAdderioDyck.PermStats
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Degree-n Quasisymmetric Functions, Type-1 Power Sums, and Alexandersson-Sulzgruber

This module builds the complete, self-contained theory of degree-`n` quasisymmetric and symmetric
functions inside `MvPowerSeries ℕ R` (for any `[CommRing R] [Algebra ℚ R]`, covering both `ℚ`
and `Polynomial ℚ`):
- Monomial quasisymmetric basis `M_basis`, Gessel fundamental basis `L_basis`, type-1
  quasisymmetric power sums `Psi_basis`, power-sum symmetric functions `p_basis` (defined via
  actual `MvPowerSeries` multiplication), and monomial symmetric functions `m_basis`;
- Self-contained proof of the **Alexandersson-Sulzgruber expansion** (Theorem 2.1):
  `L_{n, T} = ∑_{α : T ∈ U_α} (-1)^{|T \ cset α|} (1 / z_α) Ψ_α`;
- Self-contained proof of the **power-sum refinement identity** (Equation (2.3)):
  `p_λ = ∑_{λ(α) = λ} Ψ_α`;
- Linear independence of `{M_β}` and `{Ψ_α}`, and spanning of `Sym_n` by `{p_λ}`;
- The involution `omegaQSym` satisfying `ω(L_{n, S}) = L_{n, n - ([n-1] \ S)}`,
  `ω(Ψ_α) = (-1)^{n - ℓ(α)} Ψ_{α^r}`, `ω(p_λ) = (-1)^{n - ℓ(λ)} p_λ`, and `IsSym → IsSym ∘ ω`.
-/

@[expose] public section

namespace DAdderioDyck

noncomputable section

/-! ## Generic List-Permutation Index Bijection Helper -/

/-- If `a.map fa` is a permutation of `b.map fb`, there exists an index bijection
`σ : Fin a.length ≃ Fin b.length` such that `fa a[i] = fb b[σ i]` for all `i`. -/
lemma list_map_perm_exists_equiv {α β γ : Type*} (a : List α) (b : List β)
    (fa : α → γ) (fb : β → γ) (hperm : (a.map fa).Perm (b.map fb)) :
    ∃ σ : Fin a.length ≃ Fin b.length, ∀ i : Fin a.length, fa a[i.val] = fb b[(σ i).val] := by
  induction a generalizing b with
  | nil =>
    have hbn : b = [] := List.eq_nil_of_length_eq_zero (by simpa using hperm.length_eq.symm)
    subst hbn
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | cons x xs ih =>
    have hmem : fa x ∈ b.map fb := hperm.subset (by simp)
    rw [List.mem_map] at hmem
    obtain ⟨y, hy_mem, hy_eq⟩ := hmem
    obtain ⟨k, hk, hbk⟩ := List.getElem_of_mem hy_mem
    let b' := b.eraseIdx k
    have hb_perm : b.Perm (y :: b') := by
      simpa [b', hbk] using (List.getElem_cons_eraseIdx_perm hk).symm
    have hmap_perm : (xs.map fa).Perm (b'.map fb) := by
      have h1 : (fa x :: xs.map fa).Perm (fb y :: b'.map fb) := hperm.trans (hb_perm.map fb)
      rw [← hy_eq] at h1
      exact (List.perm_cons (fb y)).mp h1
    obtain ⟨σ', hσ'⟩ := ih b' hmap_perm
    have hb'_len : b'.length = b.length - 1 := List.length_eraseIdx_of_lt hk
    let kFin : Fin b.length := ⟨k, hk⟩
    let insFn : Fin (b.length - 1) → Fin b.length := fun j =>
      ⟨if j.val < k then j.val else j.val + 1, by have := j.isLt; split_ifs <;> omega⟩
    let insInv : { j : Fin b.length // j ≠ kFin } → Fin (b.length - 1) := fun ⟨j, hj⟩ =>
      ⟨if j.val < k then j.val else j.val - 1, by
        have hne : j.val ≠ k := fun h => hj (Fin.ext h)
        have := j.isLt; split_ifs <;> omega⟩
    have hinsFn_ne : ∀ j : Fin (b.length - 1), insFn j ≠ kFin := fun j heq => by
      have h := congrArg Fin.val heq
      dsimp only [insFn, kFin] at h
      split_ifs at h <;> omega
    let ins : Fin b'.length ≃ { j : Fin b.length // j ≠ kFin } :=
      (finCongr hb'_len).trans
        { toFun := fun j => ⟨insFn j, hinsFn_ne j⟩
          invFun := insInv
          left_inv := fun j => by
            ext; dsimp only [insFn, insInv]; split_ifs <;> omega
          right_inv := fun ⟨j, hj⟩ => by
            ext; dsimp only [insFn, insInv]
            have hne : j.val ≠ k := fun h => hj (Fin.ext h)
            split_ifs <;> omega }
    let toF : Fin (x :: xs).length → Fin b.length := fun i =>
      if hi : i.val = 0 then kFin
      else (ins (σ' ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩)).1
    let invF : Fin b.length → Fin (x :: xs).length := fun j =>
      if hj : j = kFin then ⟨0, Nat.zero_lt_succ _⟩
      else ⟨(σ'.symm (ins.symm ⟨j, hj⟩)).val + 1,
        Nat.succ_lt_succ (σ'.symm (ins.symm ⟨j, hj⟩)).isLt⟩
    have htoF_zero : ∀ i : Fin (x :: xs).length, i.val = 0 → toF i = kFin := fun i hi => by
      dsimp only [toF]; rw [dite_eq_left hi]
    have htoF_pos : ∀ (i : Fin (x :: xs).length) (hi : i.val ≠ 0),
        toF i = (ins (σ' ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩)).1 := fun i hi => by
      dsimp only [toF]; rw [dite_eq_right hi]
    have hinvF_k : invF kFin = ⟨0, Nat.zero_lt_succ _⟩ := by simp [invF]
    have hinvF_ne : ∀ (j : Fin b.length) (hj : j ≠ kFin),
        invF j = ⟨(σ'.symm (ins.symm ⟨j, hj⟩)).val + 1,
          Nat.succ_lt_succ (σ'.symm (ins.symm ⟨j, hj⟩)).isLt⟩ := fun j hj => by
      dsimp only [invF]; rw [dite_eq_right hj]
    let σ : Fin (x :: xs).length ≃ Fin b.length :=
      { toFun := toF
        invFun := invF
        left_inv := fun i => by
          by_cases hi : i.val = 0
          · rw [htoF_zero i hi, hinvF_k]; exact Fin.ext hi.symm
          · rw [htoF_pos i hi]
            set r := ins (σ' ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩)
            rw [hinvF_ne r.1 r.2]
            have hr : ins.symm ⟨r.1, r.2⟩ = σ' ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩ :=
              ins.symm_apply_apply _
            rw [hr, Equiv.symm_apply_apply]
            exact Fin.ext (by dsimp only; omega)
        right_inv := fun j => by
          by_cases hj : j = kFin
          · subst hj; rw [hinvF_k, htoF_zero _ rfl]
          · rw [hinvF_ne j hj, htoF_pos _ (Nat.succ_ne_zero _)]
            have hsub : (⟨(σ'.symm (ins.symm ⟨j, hj⟩)).val + 1 - 1,
                by have := (σ'.symm (ins.symm ⟨j, hj⟩)).isLt; omega⟩ : Fin xs.length) =
                σ'.symm (ins.symm ⟨j, hj⟩) := Fin.ext (Nat.add_sub_cancel _ _)
            rw [hsub, Equiv.apply_symm_apply]
            exact congrArg Subtype.val (ins.apply_symm_apply ⟨j, hj⟩) }
    refine ⟨σ, fun i => ?_⟩
    by_cases hi : i.val = 0
    · have hσi : (σ i).val = k := congrArg Fin.val (htoF_zero i hi)
      have hxi : (x :: xs)[i.val] = x := by simp [hi]
      simp only [hxi, hσi, hbk]
      exact hy_eq.symm
    · have hσi : (σ i).val = (ins (σ' ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩)).1.val :=
        congrArg Fin.val (htoF_pos i hi)
      have hxi : (x :: xs)[i.val] = xs[i.val - 1]'(by have := i.isLt; simp at this; omega) := by
        obtain ⟨m, hm⟩ := i
        cases m with
        | zero => exact absurd rfl hi
        | succ m => simp
      rw [hxi, hσ' ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩]
      simp only [hσi]
      set r := σ' ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩
      have hget : b'[r.val] = b[(ins r).1.val]'(ins r).1.isLt := by
        have h1 := List.getElem_eraseIdx (l := b) (i := k) (j := r.val) (h := r.isLt)
        dsimp only [b']
        rw [h1]
        have hidx : (ins r).1.val = if r.val < k then r.val else r.val + 1 := by
          simp [ins, insFn]
        simp only [hidx]
        split_ifs <;> rfl
      rw [hget]

/-! ## Monomial Composition and Canonical Monomials -/

/-- The composition of nonzero exponents of a monomial `e : ℕ →₀ ℕ` read in increasing variable order. -/
def compOfMonomial (e : ℕ →₀ ℕ) : List ℕ :=
  (e.support.sort (· ≤ ·)).map e

lemma compOfMonomial_pos (e : ℕ →₀ ℕ) : ∀ a ∈ compOfMonomial e, 0 < a := by
  intro a ha
  simp only [compOfMonomial, List.mem_map, Finset.mem_sort, Finsupp.mem_support_iff] at ha
  rcases ha with ⟨i, hi, rfl⟩
  exact Nat.pos_of_ne_zero hi

lemma compOfMonomial_sum (e : ℕ →₀ ℕ) : (compOfMonomial e).sum = e.sum (fun _ v => v) := by
  unfold compOfMonomial
  rw [Finsupp.sum]
  have hnd : (e.support.sort (· ≤ ·)).Nodup := e.support.sort_nodup (· ≤ ·)
  have h1 : (e.support.sort (· ≤ ·)).toFinset = e.support := by
    ext x; simp
  rw [← h1]
  have h2 := List.sum_toFinset (f := fun i => e i) (l := e.support.sort (· ≤ ·)) hnd
  simpa using h2.symm

lemma finsupp_sum_finsetSum_single {ι : Type*} (s : Finset ι) (f : ι → ℕ) (a : ι → ℕ) :
    (∑ i ∈ s, Finsupp.single (f i) (a i)).sum (fun _ v => v) = ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, ih]

/-- Canonical monomial `x_0^{α_0} x_1^{α_1} ⋯ x_{k-1}^{α_{k-1}}` associated to `α : Composition n`. -/
def canonMonomial {n : ℕ} (α : Composition n) : ℕ →₀ ℕ :=
  ∑ i : Fin α.parts.length, Finsupp.single i.val (α.parts[i.val]'(α.part_idx_lt i))

lemma canonMonomial_apply {n : ℕ} (α : Composition n) (j : ℕ) :
    canonMonomial α j = if h : j < α.parts.length then α.parts[j] else 0 := by
  unfold canonMonomial
  rw [Finsupp.finsetSum_apply]
  by_cases h : j < α.parts.length
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨j, h⟩ : Fin α.parts.length)]
    · simp
    · intro i _ hne
      have : i.val ≠ j := fun heq => hne (Fin.ext heq)
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    have : i.val ≠ j := fun heq => h (heq ▸ i.isLt)
    simp [this]

lemma canonMonomial_support {n : ℕ} (α : Composition n) :
    (canonMonomial α).support = Finset.range α.parts.length := by
  ext j
  rw [Finsupp.mem_support_iff, canonMonomial_apply, Finset.mem_range]
  by_cases h : j < α.parts.length
  · rw [dite_eq_left h]
    have hpos := α.pos α.parts[j] (List.getElem_mem h)
    exact ⟨fun _ => h, fun _ => Nat.ne_of_gt hpos⟩
  · rw [dite_eq_right h]
    simp [h]

lemma compOfMonomial_canonMonomial {n : ℕ} (α : Composition n) :
    compOfMonomial (canonMonomial α) = α.parts := by
  unfold compOfMonomial
  rw [canonMonomial_support]
  have hsort : (Finset.range α.parts.length).sort (· ≤ ·) = List.range α.parts.length := by
    have hp1 : ((Finset.range α.parts.length).sort (· ≤ ·)).Pairwise (· < ·) :=
      Composition.sort_pairwise_lt _
    have hp2 : (List.range α.parts.length).Pairwise (· < ·) := List.pairwise_lt_range
    have hperm : ((Finset.range α.parts.length).sort (· ≤ ·)).Perm (List.range α.parts.length) :=
      (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) List.nodup_range).mpr (fun x => by
        simp [List.mem_range])
    exact List.Perm.eq_of_pairwise' hp1 hp2 hperm
  rw [hsort]
  refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
  simp only [List.getElem_map, List.getElem_range]
  rw [canonMonomial_apply, dite_eq_left hi2]

/-! ## Quasisymmetric and Symmetric Spaces in `MvPowerSeries ℕ R` -/

/-- A degree-`n` quasisymmetric function in `MvPowerSeries ℕ R`. -/
def IsQSym {R : Type*} [CommRing R] (n : ℕ) (F : MvPowerSeries ℕ R) : Prop :=
  (∀ e : ℕ →₀ ℕ, (compOfMonomial e).sum ≠ n → MvPowerSeries.coeff e F = 0) ∧
  (∀ e1 e2 : ℕ →₀ ℕ, compOfMonomial e1 = compOfMonomial e2 →
    MvPowerSeries.coeff e1 F = MvPowerSeries.coeff e2 F)

/-- A degree-`n` symmetric function in `MvPowerSeries ℕ R`: homogeneous of degree `n` and
invariant under all variable permutations `Equiv.Perm ℕ`. -/
def IsSym {R : Type*} [CommRing R] (n : ℕ) (F : MvPowerSeries ℕ R) : Prop :=
  (∀ e : ℕ →₀ ℕ, (compOfMonomial e).sum ≠ n → MvPowerSeries.coeff e F = 0) ∧
  (∀ π : Equiv.Perm ℕ, ∀ e : ℕ →₀ ℕ, MvPowerSeries.coeff (e.mapDomain π) F = MvPowerSeries.coeff e F)

/-- Any bijection between two finsets `S, T : Finset ℕ` of the same cardinality extends to an
`Equiv.Perm ℕ` (fixing everything outside `S ∪ T`). -/
lemma exists_perm_of_finset_equiv {S T : Finset ℕ} (f : S ≃ T) :
    ∃ π : Equiv.Perm ℕ, ∀ x : S, π x.val = (f x).val := by
  classical
  set U := S ∪ T
  have hS : S ⊆ U := Finset.subset_union_left
  have hT : T ⊆ U := Finset.subset_union_right
  have hcard_ST : S.card = T.card := by
    rw [← Fintype.card_coe S, ← Fintype.card_coe T]
    exact Fintype.card_eq.mpr ⟨f⟩
  have hcard_compl : Fintype.card (U \ S : Finset ℕ) = Fintype.card (U \ T : Finset ℕ) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hS, Finset.inter_eq_left.mpr hT, hcard_ST]
  obtain ⟨g⟩ := Fintype.card_eq.mp hcard_compl
  let toU : ℕ → ℕ := fun x =>
    if hx : x ∈ S then (f ⟨x, hx⟩).val
    else if hx' : x ∈ U \ S then (g ⟨x, hx'⟩).val
    else x
  let invU : ℕ → ℕ := fun y =>
    if hy : y ∈ T then (f.symm ⟨y, hy⟩).val
    else if hy' : y ∈ U \ T then (g.symm ⟨y, hy'⟩).val
    else y
  refine ⟨⟨toU, invU, ?_, ?_⟩, ?_⟩
  · intro x
    dsimp only [toU, invU]
    by_cases hx : x ∈ S
    · rw [dite_eq_left hx, dite_eq_left (f ⟨x, hx⟩).2]
      simp
    · rw [dite_eq_right hx]
      by_cases hx' : x ∈ U \ S
      · rw [dite_eq_left hx']
        have hnotT : (g ⟨x, hx'⟩).val ∉ T := (Finset.mem_sdiff.mp (g ⟨x, hx'⟩).2).2
        rw [dite_eq_right hnotT, dite_eq_left (g ⟨x, hx'⟩).2]
        simp
      · rw [dite_eq_right hx']
        have hnotU : x ∉ U := fun hU => hx' (Finset.mem_sdiff.mpr ⟨hU, hx⟩)
        have hnotT : x ∉ T := fun h => hnotU (hT h)
        have hnotUT : x ∉ U \ T := fun h => hnotU (Finset.mem_sdiff.mp h).1
        rw [dite_eq_right hnotT, dite_eq_right hnotUT]
  · intro y
    dsimp only [toU, invU]
    by_cases hy : y ∈ T
    · rw [dite_eq_left hy, dite_eq_left (f.symm ⟨y, hy⟩).2]
      simp
    · rw [dite_eq_right hy]
      by_cases hy' : y ∈ U \ T
      · rw [dite_eq_left hy']
        have hnotS : (g.symm ⟨y, hy'⟩).val ∉ S := (Finset.mem_sdiff.mp (g.symm ⟨y, hy'⟩).2).2
        rw [dite_eq_right hnotS, dite_eq_left (g.symm ⟨y, hy'⟩).2]
        simp
      · rw [dite_eq_right hy']
        have hnotU : y ∉ U := fun hU => hy' (Finset.mem_sdiff.mpr ⟨hU, hy⟩)
        have hnotS : y ∉ S := fun h => hnotU (hS h)
        have hnotUS : y ∉ U \ S := fun h => hnotU (Finset.mem_sdiff.mp h).1
        rw [dite_eq_right hnotS, dite_eq_right hnotUS]
  · intro x
    change toU x.1 = (f x).1
    dsimp only [toU]
    rw [dite_eq_left x.2]

/-- If `(compOfMonomial e1).Perm (compOfMonomial e2)`, then there exists a variable permutation
`π : Equiv.Perm ℕ` such that `e1.mapDomain π = e2`. -/
lemma exists_perm_mapDomain_of_comp_perm {e1 e2 : ℕ →₀ ℕ}
    (hp : (compOfMonomial e1).Perm (compOfMonomial e2)) :
    ∃ π : Equiv.Perm ℕ, e1.mapDomain π = e2 := by
  classical
  set l1 := e1.support.sort (· ≤ ·)
  set l2 := e2.support.sort (· ≤ ·)
  obtain ⟨σ, hσ⟩ := list_map_perm_exists_equiv l1 l2 (fun x => e1 x) (fun x => e2 x) hp
  have hnd1 : l1.Nodup := e1.support.sort_nodup (· ≤ ·)
  have hnd2 : l2.Nodup := e2.support.sort_nodup (· ≤ ·)
  let g1 : Fin l1.length ≃ e1.support :=
    Equiv.ofBijective (fun i => ⟨l1[i.val], (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)⟩)
      ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd1).mp (congrArg Subtype.val hij)),
       fun ⟨x, hx⟩ => by
         obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
         exact ⟨⟨k, hk⟩, Subtype.ext hkx⟩⟩
  let g2 : Fin l2.length ≃ e2.support :=
    Equiv.ofBijective (fun i => ⟨l2[i.val], (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)⟩)
      ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd2).mp (congrArg Subtype.val hij)),
       fun ⟨x, hx⟩ => by
         obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
         exact ⟨⟨k, hk⟩, Subtype.ext hkx⟩⟩
  let f : e1.support ≃ e2.support := g1.symm.trans (σ.trans g2)
  obtain ⟨π, hπ⟩ := exists_perm_of_finset_equiv f
  refine ⟨π, ?_⟩
  ext y
  rw [Finsupp.mapDomain_equiv_apply]
  by_cases hy : y ∈ e2.support
  · have hpre : π.symm y = (f.symm ⟨y, hy⟩).val := by
      apply π.injective
      rw [Equiv.apply_symm_apply, hπ]
      simp
    rw [hpre]
    set i : Fin l1.length := g1.symm (f.symm ⟨y, hy⟩)
    have hi1 : (f.symm ⟨y, hy⟩).val = l1[i.val] := by
      have : g1 i = f.symm ⟨y, hy⟩ := Equiv.apply_symm_apply g1 _
      exact (congrArg Subtype.val this).symm
    have hi2 : l2[(σ i).val] = y := by
      have h1 : f (g1 i) = ⟨y, hy⟩ := by simp [i]
      have h2 : f (g1 i) = g2 (σ i) := by simp [f]
      exact congrArg Subtype.val (h2.symm.trans h1)
    rw [hi1, hσ i, hi2]
  · have hnot : π.symm y ∉ e1.support := by
      intro hin
      have h1 := hπ ⟨π.symm y, hin⟩
      rw [Equiv.apply_symm_apply] at h1
      exact hy (h1 ▸ (f ⟨π.symm y, hin⟩).2)
    rw [Finsupp.notMem_support_iff.mp hy, Finsupp.notMem_support_iff.mp hnot]

lemma IsSym.toQSym {R : Type*} [CommRing R] {n : ℕ} {F : MvPowerSeries ℕ R}
    (hF : IsSym n F) : IsQSym n F := by
  refine ⟨hF.1, fun e1 e2 heq => ?_⟩
  have hp : (compOfMonomial e1).Perm (compOfMonomial e2) := by rw [heq]
  obtain ⟨π, hπ⟩ := exists_perm_mapDomain_of_comp_perm hp
  rw [← hπ, hF.2 π e1]

lemma IsSym.coeff_eq_of_perm {R : Type*} [CommRing R] {n : ℕ} {F : MvPowerSeries ℕ R}
    (hF : IsSym n F) {e1 e2 : ℕ →₀ ℕ} (hp : (compOfMonomial e1).Perm (compOfMonomial e2)) :
    MvPowerSeries.coeff e1 F = MvPowerSeries.coeff e2 F := by
  obtain ⟨π, hπ⟩ := exists_perm_mapDomain_of_comp_perm hp
  rw [← hπ, hF.2 π e1]

/-! ## Monomial Basis `M_β` and Fundamental Basis `L_{n, T}` -/

/-- Monomial quasisymmetric function `M_α ∈ MvPowerSeries ℕ R`. -/
def M_basis (R : Type*) [CommRing R] {n : ℕ} (α : Composition n) : MvPowerSeries ℕ R :=
  fun e => if compOfMonomial e = α.parts then 1 else 0

lemma coeff_M_basis {R : Type*} [CommRing R] {n : ℕ} (α : Composition n) (e : ℕ →₀ ℕ) :
    MvPowerSeries.coeff e (M_basis R α) = if compOfMonomial e = α.parts then 1 else 0 := rfl

lemma coeff_canonMonomial_M_basis {R : Type*} [CommRing R] {n : ℕ} (α β : Composition n) :
    MvPowerSeries.coeff (canonMonomial β) (M_basis R α) = if β = α then 1 else 0 := by
  rw [coeff_M_basis, compOfMonomial_canonMonomial]
  by_cases h : β = α
  · subst h; simp
  · have hne : β.parts ≠ α.parts := fun hp => h (Composition.ext hp)
    simp [h, hne]

lemma M_basis_isQSym {R : Type*} [CommRing R] {n : ℕ} (α : Composition n) :
    IsQSym n (M_basis R α) := by
  refine ⟨fun e hne => ?_, fun e1 e2 heq => ?_⟩
  · rw [coeff_M_basis, ite_eq_right]
    intro h; exact hne (h ▸ α.sum_eq)
  · simp [coeff_M_basis, heq]

/-- Every degree-`n` quasisymmetric function expands uniquely in the monomial basis `M_β`. -/
lemma qsym_eq_sum_M {R : Type*} [CommRing R] {n : ℕ} {F : MvPowerSeries ℕ R} (hF : IsQSym n F) :
    F = ∑ β : Composition n, (MvPowerSeries.coeff (canonMonomial β) F) • M_basis R β := by
  ext e
  rw [map_sum]
  by_cases hsum : (compOfMonomial e).sum = n
  · let β0 : Composition n := ⟨compOfMonomial e, compOfMonomial_pos e, hsum⟩
    rw [Finset.sum_eq_single β0]
    · simp only [LinearMap.map_smul, coeff_M_basis, β0, ite_true, smul_eq_mul, mul_one]
      exact hF.2 e (canonMonomial β0) (compOfMonomial_canonMonomial β0).symm
    · intro β _ hne
      have hp : compOfMonomial e ≠ β.parts := fun h => hne (Composition.ext h.symm)
      simp [coeff_M_basis, hp]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [hF.1 e hsum]
    symm
    apply Finset.sum_eq_zero
    intro β _
    have hp : compOfMonomial e ≠ β.parts := fun h => hsum (h ▸ β.sum_eq)
    simp [coeff_M_basis, hp]

lemma coeff_canonMonomial_sum_M {R : Type*} [CommRing R] {n : ℕ} (c : Composition n → R)
    (β : Composition n) :
    MvPowerSeries.coeff (canonMonomial β) (∑ α : Composition n, c α • M_basis R α) = c β := by
  rw [map_sum, Finset.sum_eq_single β]
  · simp [coeff_canonMonomial_M_basis]
  · intro α _ hne
    simp [coeff_canonMonomial_M_basis, hne.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma sum_M_ext_iff {R : Type*} [CommRing R] {n : ℕ} {c1 c2 : Composition n → R} :
    (∑ α : Composition n, c1 α • M_basis R α = ∑ α : Composition n, c2 α • M_basis R α) ↔
      ∀ α, c1 α = c2 α := by
  constructor
  · intro h α
    have h1 := congrArg (MvPowerSeries.coeff (canonMonomial α)) h
    rw [coeff_canonMonomial_sum_M, coeff_canonMonomial_sum_M] at h1
    exact h1
  · intro h
    apply Finset.sum_congr rfl
    intro α _; rw [h α]

/-- Gessel's fundamental quasisymmetric function `L_{n, T} = ∑_{β : T ⊆ cset β} M_β`. -/
def L_basis (R : Type*) [CommRing R] (n : ℕ) (T : Finset (Fin (n - 1))) : MvPowerSeries ℕ R :=
  ∑ β ∈ Finset.univ.filter (fun β : Composition n => T ⊆ β.cset), M_basis R β

lemma L_basis_isQSym {R : Type*} [CommRing R] (n : ℕ) (T : Finset (Fin (n - 1))) :
    IsQSym n (L_basis R n T) := by
  refine ⟨fun e hne => ?_, fun e1 e2 heq => ?_⟩
  · unfold L_basis; rw [map_sum]
    exact Finset.sum_eq_zero fun β _ => (M_basis_isQSym β).1 e hne
  · unfold L_basis; rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun β _ => (M_basis_isQSym β).2 e1 e2 heq

lemma coeff_canonMonomial_L_basis {R : Type*} [CommRing R] {n : ℕ}
    (T : Finset (Fin (n - 1))) (β : Composition n) :
    MvPowerSeries.coeff (canonMonomial β) (L_basis R n T) = if T ⊆ β.cset then 1 else 0 := by
  unfold L_basis
  rw [map_sum]
  by_cases h : T ⊆ β.cset
  · rw [ite_eq_left h, Finset.sum_eq_single β]
    · simp [coeff_canonMonomial_M_basis]
    · intro α _ hne; simp [coeff_canonMonomial_M_basis, hne.symm]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ β, h⟩) hnot
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro α hα
    have hne : β ≠ α := fun heq => h (heq ▸ (Finset.mem_filter.mp hα).2)
    simp [coeff_canonMonomial_M_basis, hne]

/-! ## Prefix-Sum Products `π(γ)` and Type-1 Quasisymmetric Power Sums `Ψ_α` -/

/-- Auxiliary accumulator for `π(γ) = ∏_{i=1}^m (γ_1 + ⋯ + γ_i)`. -/
def piListAcc (acc : ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: rest => (acc + a) * piListAcc (acc + a) rest

/-- Product of prefix sums `π(γ) = ∏_{i=1}^m (γ_1 + ⋯ + γ_i)` of a list `γ`. -/
def piList (l : List ℕ) : ℕ := piListAcc 0 l

lemma piListAcc_pos (acc : ℕ) (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a) : 0 < piListAcc acc l := by
  induction l generalizing acc with
  | nil => simp [piListAcc]
  | cons a rest ih =>
    simp only [piListAcc]
    have ha : 0 < a := hpos a (by simp)
    exact Nat.mul_pos (by omega) (ih (acc + a) (fun x hx => hpos x (by simp [hx])))

lemma piList_pos {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) : 0 < piList l :=
  piListAcc_pos 0 l hpos

lemma piListAcc_append_singleton (acc : ℕ) (l : List ℕ) (a : ℕ) :
    piListAcc acc (l ++ [a]) = piListAcc acc l * (acc + l.sum + a) := by
  induction l generalizing acc with
  | nil => simp [piListAcc]
  | cons x rest ih =>
    simp only [List.cons_append, piListAcc, List.sum_cons]
    rw [ih (acc + x)]
    ring

/-- Last-part recurrence: `π(l ++ [a]) = π(l) · (l.sum + a)`. -/
lemma piList_append_singleton (l : List ℕ) (a : ℕ) :
    piList (l ++ [a]) = piList l * (l.sum + a) := by
  simpa [piList] using piListAcc_append_singleton 0 l a

lemma piList_singleton (a : ℕ) : piList [a] = a := by
  simp [piList, piListAcc]

/-- Given `α, β : Composition n` and a block index `t : Fin β.parts.length`, the sublist of parts
of `α` whose blocks lie inside the `t`-th block of `β`. -/
def subCompParts {n : ℕ} (α β : Composition n) (t : Fin β.parts.length) : List ℕ :=
  ((List.finRange α.parts.length).filter (fun u =>
    decide (β.blockStart t.val ≤ α.blockStart u.val ∧ α.blockEnd u.val ≤ β.blockEnd t.val))).map
      (fun u => α.parts[u.val]'(α.part_idx_lt u))

lemma subCompParts_pos {n : ℕ} (α β : Composition n) (t : Fin β.parts.length) :
    ∀ a ∈ subCompParts α β t, 0 < a := by
  intro a ha
  simp only [subCompParts, List.mem_map] at ha
  rcases ha with ⟨u, _, rfl⟩
  exact α.pos _ (List.getElem_mem u.isLt)

/-- Reusable slice lemma: if `α.blockStart p = β.blockStart t` and `α.blockStart q = β.blockEnd t`
with `p ≤ q ≤ α.parts.length`, then `subCompParts α β t = (α.parts.drop p).take (q - p)`. -/
lemma subCompParts_eq_slice {n : ℕ} (α β : Composition n) (t : Fin β.parts.length)
    {p q : ℕ} (hp_le : p ≤ α.parts.length) (hq_le : q ≤ α.parts.length) (hpq : p ≤ q)
    (hp_eq : α.blockStart p = β.blockStart t.val) (hq_eq : α.blockStart q = β.blockEnd t.val) :
    subCompParts α β t = (α.parts.drop p).take (q - p) := by
  have hpred : ∀ u : Fin α.parts.length,
      (β.blockStart t.val ≤ α.blockStart u.val ∧ α.blockEnd u.val ≤ β.blockEnd t.val) ↔
      (p ≤ u.val ∧ u.val < q) := by
    intro u; rw [← hp_eq, ← hq_eq]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hlt
        have hle := α.blockStart_mono (show u.val + 1 ≤ p by omega)
        have hlt2 := α.blockStart_lt_blockEnd u.isLt
        rw [α.blockStart_succ] at hle; omega
      · by_contra hge
        have hle := α.blockStart_mono (show q ≤ u.val by omega)
        have hlt2 := α.blockStart_lt_blockEnd u.isLt; omega
    · rintro ⟨h1, h2⟩
      exact ⟨α.blockStart_mono h1, by rw [← α.blockStart_succ]; exact α.blockStart_mono h2⟩
  unfold subCompParts
  have hf1 : (List.finRange α.parts.length).filter (fun u =>
      decide (β.blockStart t.val ≤ α.blockStart u.val ∧ α.blockEnd u.val ≤ β.blockEnd t.val)) =
      (List.finRange α.parts.length).filter (fun u => decide (p ≤ u.val ∧ u.val < q)) :=
    List.filter_congr fun u _ => by simp [hpred u]
  rw [hf1]
  have hidx : ((List.finRange α.parts.length).filter (fun u => decide (p ≤ u.val ∧ u.val < q))).map
      Fin.val = ((List.range α.parts.length).drop p).take (q - p) := by
    have hp1 : (((List.finRange α.parts.length).filter
        (fun u => decide (p ≤ u.val ∧ u.val < q))).map Fin.val).Pairwise (· < ·) :=
      ((List.pairwise_lt_finRange _).filter _).map _ (fun _ _ h => h)
    have hp2 : (((List.range α.parts.length).drop p).take (q - p)).Pairwise (· < ·) :=
      List.Pairwise.take (List.Pairwise.drop List.pairwise_lt_range)
    have hperm : (((List.finRange α.parts.length).filter
        (fun u => decide (p ≤ u.val ∧ u.val < q))).map Fin.val).Perm
        (((List.range α.parts.length).drop p).take (q - p)) := by
      refine (List.perm_ext_iff_of_nodup (hp1.imp ne_of_lt) (hp2.imp ne_of_lt)).mpr (fun x => ?_)
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
        rw [List.mem_iff_getElem]
        refine ⟨u.val - p, by simp; omega, ?_⟩
        simp only [List.getElem_take, List.getElem_drop, List.getElem_range]; omega
      · intro hx
        rw [List.mem_iff_getElem] at hx
        rcases hx with ⟨j, hj, hjeq⟩
        simp only [List.length_take, List.length_drop, List.length_range] at hj
        simp only [List.getElem_take, List.getElem_drop, List.getElem_range] at hjeq
        refine ⟨⟨x, by omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
    exact List.Perm.eq_of_pairwise' hp1 hp2 hperm
  have hlen_eq : ((List.finRange α.parts.length).filter (fun u => decide (p ≤ u.val ∧ u.val < q))).length =
      ((α.parts.drop p).take (q - p)).length := by
    have := congrArg List.length hidx
    simp only [List.length_map, List.length_take, List.length_drop, List.length_range] at this ⊢
    exact this
  refine List.ext_getElem (by simpa using hlen_eq) (fun j hj1 hj2 => ?_)
  have hj_idx := congrArg (fun l => l[j]?) hidx
  have hj1' : j < ((List.finRange α.parts.length).filter (fun u => decide (p ≤ u.val ∧ u.val < q))).length := by
    simpa using hj1
  have hj2' : j < (((List.range α.parts.length).drop p).take (q - p)).length := by
    simp only [List.length_take, List.length_drop, List.length_range]
    simp only [List.length_take, List.length_drop] at hj2; exact hj2
  rw [List.getElem?_eq_getElem (by simpa using hj1'), List.getElem?_eq_getElem hj2',
      Option.some.injEq] at hj_idx
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range] at hj_idx ⊢
  congr 1

/-- Reusable cut-index lemma: if `β.cset ⊆ α.cset`, every block boundary `β.blockStart k`
(`k ≤ β.parts.length`) equals `α.blockStart p` for some `p ≤ α.parts.length`. -/
lemma exists_blockStart_of_cset_subset {n : ℕ} {α β : Composition n} (hsub : β.cset ⊆ α.cset)
    (k : ℕ) (hk : k ≤ β.parts.length) :
    ∃ p : ℕ, p ≤ α.parts.length ∧ α.blockStart p = β.blockStart k := by
  by_cases hk0 : k = 0
  · exact ⟨0, Nat.zero_le _, by rw [hk0, α.blockStart_zero, β.blockStart_zero]⟩
  · by_cases hkl : k = β.parts.length
    · exact ⟨α.parts.length, le_rfl, by rw [hkl, α.blockStart_length, β.blockStart_length]⟩
    · have hklt : k - 1 < β.parts.length := by omega
      have hlt_n : β.blockEnd (k - 1) < n := β.blockEnd_lt_of_lt_last (by omega)
      have hpos : 0 < β.blockEnd (k - 1) :=
        lt_of_le_of_lt (Nat.zero_le _) (β.blockStart_lt_blockEnd hklt)
      let i : Fin (n - 1) := ⟨β.blockEnd (k - 1) - 1, by omega⟩
      have hiβ : i ∈ β.cset := (β.mem_cset_iff i).mpr ⟨⟨k - 1, hklt⟩, by dsimp [i]; omega⟩
      obtain ⟨u, hu⟩ := (α.mem_cset_iff i).mp (hsub hiβ)
      refine ⟨u.val + 1, u.isLt, ?_⟩
      rw [α.blockStart_succ, hu]
      have hks : β.blockStart k = β.blockEnd (k - 1) := by
        rw [← β.blockStart_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [hks]; dsimp [i]; omega

/-- The coarsening weight `π(α, β) = ∏_{t=1}^{ℓ(β)} π(α^{(t)})`. -/
def piCoarsen {n : ℕ} (α β : Composition n) : ℕ :=
  ∏ t : Fin β.parts.length, piList (subCompParts α β t)

lemma piCoarsen_pos {n : ℕ} (α β : Composition n) : 0 < piCoarsen α β :=
  Finset.prod_pos (fun t _ => piList_pos (subCompParts_pos α β t))

lemma subCompParts_self {n : ℕ} (α : Composition n) (t : Fin α.parts.length) :
    subCompParts α α t = [α.parts[t.val]] := by
  have h := subCompParts_eq_slice α α t (le_of_lt t.isLt) t.isLt (Nat.le_succ _) rfl (α.blockStart_succ t.val)
  rw [h, show t.val.succ - t.val = 1 by omega]
  refine List.ext_getElem (by simp; omega) (fun i hi1 hi2 => ?_)
  simp only [List.length_singleton] at hi2
  have hi0 : i = 0 := by omega
  subst hi0
  simp

lemma piCoarsen_self {n : ℕ} (α : Composition n) :
    piCoarsen α α = α.parts.prod := by
  unfold piCoarsen
  simp only [subCompParts_self, piList_singleton]
  rw [← List.prod_ofFn]
  congr 1
  exact List.ofFn_getElem

/-- Type-1 quasisymmetric power sum `Ψ_α = z_α ∑_{β ≥ α} (1 / π(α, β)) M_β` (BDHMN 2020). -/
def Psi_basis (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (α : Composition n) :
    MvPowerSeries ℕ R :=
  ∑ β ∈ Finset.univ.filter (fun β : Composition n => β.cset ⊆ α.cset),
    (algebraMap ℚ R ((α.zComp : ℚ) / (piCoarsen α β : ℚ))) • M_basis R β

lemma Psi_basis_isQSym {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (α : Composition n) :
    IsQSym n (Psi_basis R α) := by
  refine ⟨fun e hne => ?_, fun e1 e2 heq => ?_⟩
  · unfold Psi_basis; rw [map_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [LinearMap.map_smul, (M_basis_isQSym β).1 e hne, smul_zero]
  · unfold Psi_basis; rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun β _ => by
      rw [LinearMap.map_smul, LinearMap.map_smul, (M_basis_isQSym β).2 e1 e2 heq]

lemma coeff_canonMonomial_Psi_basis {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (α β : Composition n) :
    MvPowerSeries.coeff (canonMonomial β) (Psi_basis R α) =
      if β.cset ⊆ α.cset then algebraMap ℚ R ((α.zComp : ℚ) / (piCoarsen α β : ℚ)) else 0 := by
  unfold Psi_basis
  rw [map_sum]
  by_cases h : β.cset ⊆ α.cset
  · rw [ite_eq_left h, Finset.sum_eq_single β]
    · simp only [LinearMap.map_smul, coeff_canonMonomial_M_basis, ite_true, smul_eq_mul, mul_one]
    · intro γ _ hne; simp [coeff_canonMonomial_M_basis, hne.symm]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ β, h⟩) hnot
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro γ hγ
    have hne : β ≠ γ := fun heq => h (heq ▸ (Finset.mem_filter.mp hγ).2)
    simp [coeff_canonMonomial_M_basis, hne]

/-- Linear independence of `{Ψ_α}` over ANY `[CommRing R] [Algebra ℚ R]`, proved by
triangular elimination on decreasing `α.cset.card`. -/
theorem Psi_sum_ext_iff {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {c1 c2 : Composition n → R} :
    (∑ α : Composition n, c1 α • Psi_basis R α = ∑ α : Composition n, c2 α • Psi_basis R α) ↔
      ∀ α, c1 α = c2 α := by
  constructor
  · intro heq
    suffices h : ∀ d : ℕ, ∀ α : Composition n, n - α.cset.card = d → c1 α = c2 α by
      intro α; exact h (n - α.cset.card) α rfl
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro α hd
      have hcoeff := congrArg (MvPowerSeries.coeff (canonMonomial α)) heq
      simp only [map_sum, LinearMap.map_smul, coeff_canonMonomial_Psi_basis, smul_eq_mul] at hcoeff
      have h1 : ∀ γ : Composition n, γ ≠ α →
          c1 γ * (if α.cset ⊆ γ.cset then algebraMap ℚ R ((γ.zComp : ℚ) / (piCoarsen γ α : ℚ)) else 0) =
          c2 γ * (if α.cset ⊆ γ.cset then algebraMap ℚ R ((γ.zComp : ℚ) / (piCoarsen γ α : ℚ)) else 0) := by
        intro γ hne
        by_cases hsub : α.cset ⊆ γ.cset
        · have hssub : α.cset ⊂ γ.cset :=
            lt_of_le_of_ne hsub (fun h => hne (Composition.cset_injective h.symm))
          have hcard : α.cset.card < γ.cset.card := Finset.card_lt_card hssub
          have hle_n : γ.cset.card ≤ n := by
            calc γ.cset.card ≤ (Finset.univ : Finset (Fin (n - 1))).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = n - 1 := by simp
              _ ≤ n := Nat.sub_le n 1
          have hlt : n - γ.cset.card < d := by omega
          rw [ih (n - γ.cset.card) hlt γ rfl]
        · simp [hsub]
      have hdiff : c1 α * algebraMap ℚ R ((α.zComp : ℚ) / (piCoarsen α α : ℚ)) =
          c2 α * algebraMap ℚ R ((α.zComp : ℚ) / (piCoarsen α α : ℚ)) := by
        have hsum1 := Finset.add_sum_erase Finset.univ
          (fun γ : Composition n => c1 γ *
            (if α.cset ⊆ γ.cset then algebraMap ℚ R ((γ.zComp : ℚ) / (piCoarsen γ α : ℚ)) else 0))
          (Finset.mem_univ α)
        have hsum2 := Finset.add_sum_erase Finset.univ
          (fun γ : Composition n => c2 γ *
            (if α.cset ⊆ γ.cset then algebraMap ℚ R ((γ.zComp : ℚ) / (piCoarsen γ α : ℚ)) else 0))
          (Finset.mem_univ α)
        have herase : ∑ γ ∈ Finset.univ.erase α,
            c1 γ * (if α.cset ⊆ γ.cset then algebraMap ℚ R ((γ.zComp : ℚ) / (piCoarsen γ α : ℚ)) else 0) =
            ∑ γ ∈ Finset.univ.erase α,
            c2 γ * (if α.cset ⊆ γ.cset then algebraMap ℚ R ((γ.zComp : ℚ) / (piCoarsen γ α : ℚ)) else 0) :=
          Finset.sum_congr rfl fun γ hγ => h1 γ (Finset.mem_erase.mp hγ).1
        rw [← hsum1, ← hsum2, herase, ite_eq_left Finset.Subset.rfl] at hcoeff
        exact add_right_cancel hcoeff
      set q : ℚ := (α.zComp : ℚ) / (piCoarsen α α : ℚ)
      have hq_ne : q ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt α.zComp_pos))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (piCoarsen_pos α α)))
      have hmul := congrArg (· * algebraMap ℚ R q⁻¹) hdiff
      simp only [mul_assoc, ← map_mul, mul_inv_cancel₀ hq_ne, map_one, mul_one] at hmul
      exact hmul
  · intro h
    exact Finset.sum_congr rfl fun α _ => by rw [h α]

/-! ## Proof of Theorem 2.1 (Alexandersson-Sulzgruber Expansion) -/

/-- Helper: restrict a gap set `T : Finset (Fin (m - 1))` to the prefix `[0, c - 2]` (`c ≤ m`). -/
def restrictPrefix (m c : ℕ) (hc : c ≤ m) (T : Finset (Fin (m - 1))) : Finset (Fin (c - 1)) :=
  Finset.univ.filter (fun i : Fin (c - 1) => (⟨i.val, by omega⟩ : Fin (m - 1)) ∈ T)

/-- Helper: internal gaps of the last block `[c, m - 1]`. -/
def lastBlockGaps (m c : ℕ) (T : Finset (Fin (m - 1))) : Finset (Fin (m - 1)) :=
  T.filter (fun i => c ≤ i.val)

/-- Predicate: `T ∩ [c, m - 2]` is a prefix of `[c, m - 2]`. -/
def IsPrefixFrom (m c : ℕ) (T : Finset (Fin (m - 1))) : Prop :=
  ∀ i j : Fin (m - 1), c ≤ i.val → i.val < j.val → j ∈ T → i ∈ T

instance instDecidableIsPrefixFrom (m c : ℕ) (T : Finset (Fin (m - 1))) :
    Decidable (IsPrefixFrom m c T) := by
  unfold IsPrefixFrom
  infer_instance

/-- **Single-part Alexandersson-Sulzgruber identity** (inductive proof on `m`):
For every `m ≥ 1` and `T : Finset (Fin (m - 1))`,
`∑_{α ⊨ m, T ∈ U_α} (-1)^{|T \ cset α|} / π(α) = [T = ∅]`. -/
theorem single_part_AS : ∀ (m : ℕ), 0 < m → ∀ (T : Finset (Fin (m - 1))),
    ∑ α ∈ Finset.univ.filter (fun α : Composition m => α.IsUnimodalSet T),
      ((-1 : ℚ) ^ (T \ α.cset).card) / (piList α.parts : ℚ) =
      if T = ∅ then 1 else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm T
    have hne_parts : ∀ α : Composition m, α.parts ≠ [] := fun α hemp => by
      have := α.sum_eq; simp [hemp] at this; omega
    let cutOf : Composition m → Fin m := fun α =>
      ⟨m - α.parts.getLast (hne_parts α), by
        have hpos := α.pos _ (List.getLast_mem (hne_parts α))
        omega⟩
    have hgroup :
        ∑ α ∈ Finset.univ.filter (fun α : Composition m => α.IsUnimodalSet T),
          ((-1 : ℚ) ^ (T \ α.cset).card) / (piList α.parts : ℚ) =
        ∑ c : Fin m,
          ∑ α ∈ (Finset.univ.filter (fun α : Composition m => α.IsUnimodalSet T)).filter
              (fun α => cutOf α = c),
            ((-1 : ℚ) ^ (T \ α.cset).card) / (piList α.parts : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cutOf) (fun _ _ => Finset.mem_univ _)]
    rw [hgroup]
    have hfiber : ∀ c : Fin m,
        ∑ α ∈ (Finset.univ.filter (fun α : Composition m => α.IsUnimodalSet T)).filter
            (fun α => cutOf α = c),
          ((-1 : ℚ) ^ (T \ α.cset).card) / (piList α.parts : ℚ) =
        (if IsPrefixFrom m c.val T ∧ restrictPrefix m c.val (le_of_lt c.isLt) T = ∅ then
          ((-1 : ℚ) ^ (lastBlockGaps m c.val T).card) / (m : ℚ)
        else 0) := by
      intro c
      by_cases hc0 : c.val = 0
      · have hsingle : ∀ α : Composition m, cutOf α = c ↔ α = Composition.single hm := by
          intro α
          constructor
          · intro hcut
            have hlast : α.parts.getLast (hne_parts α) = m := by
              have hval := congrArg Fin.val hcut
              dsimp only [cutOf] at hval
              have hle : α.parts.getLast (hne_parts α) ≤ m := by
                have h1 := List.dropLast_append_getLast (hne_parts α)
                have hsum := congrArg List.sum h1
                rw [List.sum_append, List.sum_singleton, α.sum_eq] at hsum; omega
              omega
            have hdrop : α.parts.dropLast = [] := by
              have h1 := List.dropLast_append_getLast (hne_parts α)
              have hsum := congrArg List.sum h1
              rw [List.sum_append, List.sum_singleton, α.sum_eq, hlast] at hsum
              cases hd : α.parts.dropLast with
              | nil => rfl
              | cons x xs =>
                have hx := α.pos x (List.dropLast_subset _ (by simp [hd]))
                simp [hd] at hsum; omega
            apply Composition.ext
            have h1 := List.dropLast_append_getLast (hne_parts α)
            rw [hdrop, hlast, List.nil_append] at h1
            exact h1.symm
          · rintro rfl
            ext; simp [cutOf, Composition.single, hc0]
        have hU_single : (Composition.single hm).IsUnimodalSet T ↔ IsPrefixFrom m c.val T := by
          unfold Composition.IsUnimodalSet IsPrefixFrom
          constructor
          · intro h i j _ hij hj
            exact h ⟨0, by simp [Composition.single]⟩ i j
              (by simp [Composition.single, Composition.blockStart]) hij
              (by simp [Composition.single, Composition.blockEnd]; omega) hj
          · intro h _ i j _ hij _ hj
            exact h i j (by omega) hij hj
        have hcset_single : (Composition.single hm).cset = ∅ := by
          ext i; simp only [Composition.mem_cset_iff, Finset.notMem_empty, iff_false, not_exists]
          intro t ht
          have ht0 : t.val = 0 := by have := t.isLt; simp [Composition.single] at this; omega
          simp [ht0, Composition.single, Composition.blockEnd] at ht
          omega
        have hpref_empty : restrictPrefix m c.val (le_of_lt c.isLt) T = ∅ := by
          ext i; have := i.isLt; omega
        have hlast_eq : lastBlockGaps m c.val T = T := by
          ext i; simp [lastBlockGaps, hc0]
        have hpi_single : piList (Composition.single hm).parts = m := piList_singleton m
        by_cases hP : IsPrefixFrom m c.val T
        · have hmem : Composition.single hm ∈
              (Finset.univ.filter (fun α : Composition m => α.IsUnimodalSet T)).filter
                (fun α => cutOf α = c) := by
            simp [hU_single, hP, hsingle]
          rw [Finset.sum_eq_single (Composition.single hm)]
          · simp [hP, hpref_empty, hcset_single, hlast_eq, hpi_single]
          · intro α hα hne
            have := (Finset.mem_filter.mp hα).2
            exact absurd ((hsingle α).mp this) hne
          · intro hnot; exact absurd hmem hnot
        · have hemp : (Finset.univ.filter (fun α : Composition m => α.IsUnimodalSet T)).filter
              (fun α => cutOf α = c) = ∅ := by
            ext α
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨hU, hcut⟩
            rw [(hsingle α).mp hcut, hU_single] at hU
            exact hP hU
          rw [hemp, Finset.sum_empty, ite_eq_right (fun h => hP h.1)]
      · have hc_pos : 0 < c.val := Nat.pos_of_ne_zero hc0
        have ha_pos : 0 < m - c.val := by omega
        have hsum_ca : c.val + (m - c.val) = m := Nat.add_sub_cancel' (le_of_lt c.isLt)
        let liftComp : Composition c.val → Composition m := fun α' =>
          { parts := α'.parts ++ [m - c.val]
            pos := fun x hx => by
              rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with h | rfl
              · exact α'.pos x h
              · exact ha_pos
            sum_eq := by rw [List.sum_append, List.sum_singleton, α'.sum_eq, hsum_ca] }
        have hlift_cset : ∀ (α' : Composition c.val) (i : Fin (m - 1)),
            i ∈ (liftComp α').cset ↔
              i.val + 1 = c.val ∨
              ∃ hi : i.val < c.val - 1, (⟨i.val, hi⟩ : Fin (c.val - 1)) ∈ α'.cset := by
          intro α' i
          rw [Composition.mem_cset_iff]
          constructor
          · rintro ⟨t, ht⟩
            have hlt : t.val < α'.parts.length + 1 := by simpa [liftComp] using t.isLt
            by_cases ht_last : t.val = α'.parts.length
            · have : (liftComp α').blockEnd t.val = m := by
                simp [Composition.blockEnd, liftComp, ht_last, α'.sum_eq, hsum_ca]
              omega
            · have ht' : t.val < α'.parts.length := by omega
              have hbe : (liftComp α').blockEnd t.val = α'.blockEnd t.val := by
                simp only [Composition.blockEnd, liftComp]
                rw [List.take_append_of_le_length (by omega)]
              rw [hbe] at ht
              have hle_c : α'.blockEnd t.val ≤ c.val := α'.blockEnd_le_n t.val
              rcases eq_or_lt_of_le hle_c with heq | hltc
              · exact Or.inl (ht.symm.trans heq)
              · refine Or.inr ⟨by omega, ?_⟩
                rw [Composition.mem_cset_iff]
                exact ⟨⟨t.val, ht'⟩, ht⟩
          · rintro (heq | ⟨hi, hmem⟩)
            · have hlen' : 0 < α'.parts.length := by
                by_contra h0
                have hnil : α'.parts = [] := List.eq_nil_of_length_eq_zero (by omega)
                have := α'.sum_eq; simp [hnil] at this; omega
              refine ⟨⟨α'.parts.length - 1, by simp only [liftComp, List.length_append, List.length_singleton]; omega⟩, ?_⟩
              simp only [Composition.blockEnd, liftComp]
              rw [Nat.sub_add_cancel hlen', List.take_append_of_le_length le_rfl,
                  List.take_length, α'.sum_eq, heq]
            · obtain ⟨t, ht⟩ := (α'.mem_cset_iff ⟨i.val, hi⟩).mp hmem
              refine ⟨⟨t.val, by simp only [liftComp, List.length_append, List.length_singleton]; omega⟩, ?_⟩
              simp only [Composition.blockEnd, liftComp]
              rw [List.take_append_of_le_length (by omega)]
              exact ht
        have hlift_U : ∀ α' : Composition c.val,
            (liftComp α').IsUnimodalSet T ↔
              α'.IsUnimodalSet (restrictPrefix m c.val (le_of_lt c.isLt) T) ∧
              IsPrefixFrom m c.val T := by
          intro α'
          constructor
          · intro hU
            refine ⟨?_, ?_⟩
            · intro t i j hi hij hjend hj
              have hmem := (Finset.mem_filter.mp hj).2
              have h1 := hU ⟨t.val, by simp only [liftComp, List.length_append, List.length_singleton]; omega⟩
                ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
                (by simp only [Composition.blockStart, liftComp]; rw [List.take_append_of_le_length (by omega)]; exact hi)
                hij
                (by simp only [Composition.blockEnd, liftComp]; rw [List.take_append_of_le_length (by omega)]; exact hjend)
                hmem
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · intro i j hi hij hj
              exact hU ⟨α'.parts.length, by simp [liftComp]⟩ i j
                (by simp [Composition.blockStart, liftComp, α'.sum_eq, hi])
                hij
                (by simp [Composition.blockEnd, liftComp, α'.sum_eq, hsum_ca]; omega)
                hj
          · rintro ⟨hU', hP⟩ t i j hi hij hjend hj
            have hlt : t.val < α'.parts.length + 1 := by simpa [liftComp] using t.isLt
            by_cases ht_last : t.val = α'.parts.length
            · have hbs : (liftComp α').blockStart t.val = c.val := by
                simp [Composition.blockStart, liftComp, ht_last, α'.sum_eq]
              exact hP i j (hbs ▸ hi) hij hj
            · have ht' : t.val < α'.parts.length := by omega
              have hbs : (liftComp α').blockStart t.val = α'.blockStart t.val := by
                simp only [Composition.blockStart, liftComp]
                rw [List.take_append_of_le_length (by omega)]
              have hbe : (liftComp α').blockEnd t.val = α'.blockEnd t.val := by
                simp only [Composition.blockEnd, liftComp]
                rw [List.take_append_of_le_length (by omega)]
              rw [hbs] at hi; rw [hbe] at hjend
              have hle_c : α'.blockEnd t.val ≤ c.val := α'.blockEnd_le_n t.val
              have hj_lt : j.val < c.val - 1 := by omega
              have hi_lt : i.val < c.val - 1 := by omega
              have hres := hU' ⟨t.val, ht'⟩ ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hi hij hjend
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
              exact (Finset.mem_filter.mp hres).2
        have hlift_card : ∀ α' : Composition c.val,
            (T \ (liftComp α').cset).card =
              (restrictPrefix m c.val (le_of_lt c.isLt) T \ α'.cset).card +
              (lastBlockGaps m c.val T).card := by
          intro α'
          have hdisj : Disjoint
              ((T \ (liftComp α').cset).filter (fun i => i.val < c.val - 1))
              (lastBlockGaps m c.val T) := by
            rw [Finset.disjoint_left]
            intro i h1 h2
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
          have hunion : T \ (liftComp α').cset =
              ((T \ (liftComp α').cset).filter (fun i => i.val < c.val - 1)) ∪
              lastBlockGaps m c.val T := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, lastBlockGaps,
              hlift_cset]
            constructor
            · rintro ⟨hiT, hnot⟩
              by_cases hlt : i.val < c.val - 1
              · exact Or.inl ⟨⟨hiT, hnot⟩, hlt⟩
              · right
                have hne : i.val + 1 ≠ c.val := fun h => hnot (Or.inl h)
                exact ⟨hiT, by omega⟩
            · rintro (⟨⟨hiT, hnot⟩, _⟩ | ⟨hiT, hge⟩)
              · exact ⟨hiT, hnot⟩
              · refine ⟨hiT, ?_⟩
                rintro (heq | ⟨hlt, _⟩) <;> omega
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          congr 1
          refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (c.val - 1))) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_sdiff, hlift_cset] at hi
            simp only [Finset.mem_sdiff, restrictPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hi.1.1, fun hmem => hi.1.2 (Or.inr ⟨hi.2, hmem⟩)⟩
          · intro i1 _ i2 _ heq
            exact Fin.ext (Fin.mk.inj heq)
          · intro j hj
            simp only [Finset.mem_sdiff, restrictPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_sdiff, hlift_cset]
            refine ⟨⟨hj.1, ?_⟩, j.isLt⟩
            rintro (heq | ⟨_, hmem⟩)
            · have := j.isLt; omega
            · exact hj.2 hmem
        have hlift_pi : ∀ α' : Composition c.val,
            piList (liftComp α').parts = piList α'.parts * m := by
          intro α'
          dsimp only [liftComp]
          rw [piList_append_singleton, α'.sum_eq, hsum_ca]
        by_cases hP : IsPrefixFrom m c.val T
        · have hbij :
              ∑ α ∈ (Finset.univ.filter (fun α : Composition m => α.IsUnimodalSet T)).filter
                  (fun α => cutOf α = c),
                ((-1 : ℚ) ^ (T \ α.cset).card) / (piList α.parts : ℚ) =
              ∑ α' ∈ Finset.univ.filter (fun α' : Composition c.val =>
                  α'.IsUnimodalSet (restrictPrefix m c.val (le_of_lt c.isLt) T)),
                ((-1 : ℚ) ^ (T \ (liftComp α').cset).card) / (piList (liftComp α').parts : ℚ) := by
            symm
            refine Finset.sum_bij (fun α' _ => liftComp α') ?_ ?_ ?_ (fun _ _ => rfl)
            · intro α' hα'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα' ⊢
              refine ⟨(hlift_U α').mpr ⟨hα', hP⟩, ?_⟩
              ext
              simp only [cutOf, liftComp, List.getLast_append_singleton]
              omega
            · intro a1 _ a2 _ heq
              apply Composition.ext
              have := congrArg Composition.parts heq
              simpa [liftComp] using this
            · intro α hα
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
              have hlast : α.parts.getLast (hne_parts α) = m - c.val := by
                have hval := congrArg Fin.val hα.2
                dsimp only [cutOf] at hval
                have hle : α.parts.getLast (hne_parts α) ≤ m := by
                  have h1 := List.dropLast_append_getLast (hne_parts α)
                  have hsum := congrArg List.sum h1
                  rw [List.sum_append, List.sum_singleton, α.sum_eq] at hsum; omega
                omega
              let α' : Composition c.val :=
                { parts := α.parts.dropLast
                  pos := fun x hx => α.pos x (List.dropLast_subset _ hx)
                  sum_eq := by
                    have h1 := List.dropLast_append_getLast (hne_parts α)
                    have hsum := congrArg List.sum h1
                    rw [List.sum_append, List.sum_singleton, α.sum_eq, hlast] at hsum; omega }
              have hα_eq : liftComp α' = α := by
                apply Composition.ext
                dsimp only [liftComp, α']
                rw [← hlast]
                exact List.dropLast_append_getLast (hne_parts α)
              refine ⟨α', ?_, hα_eq⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ((hlift_U α').mp (hα_eq.symm ▸ hα.1)).1
          rw [hbij]
          have hfact :
              ∑ α' ∈ Finset.univ.filter (fun α' : Composition c.val =>
                  α'.IsUnimodalSet (restrictPrefix m c.val (le_of_lt c.isLt) T)),
                ((-1 : ℚ) ^ (T \ (liftComp α').cset).card) / (piList (liftComp α').parts : ℚ) =
              (((-1 : ℚ) ^ (lastBlockGaps m c.val T).card) / (m : ℚ)) *
              ∑ α' ∈ Finset.univ.filter (fun α' : Composition c.val =>
                  α'.IsUnimodalSet (restrictPrefix m c.val (le_of_lt c.isLt) T)),
                ((-1 : ℚ) ^ (restrictPrefix m c.val (le_of_lt c.isLt) T \ α'.cset).card) /
                  (piList α'.parts : ℚ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro α' _
            rw [hlift_card, hlift_pi, pow_add, Nat.cast_mul]
            ring
          rw [hfact, ih c.val c.isLt hc_pos (restrictPrefix m c.val (le_of_lt c.isLt) T)]
          split_ifs with h1 h2 h2 <;> simp_all
        · have hemp : (Finset.univ.filter (fun α : Composition m => α.IsUnimodalSet T)).filter
              (fun α => cutOf α = c) = ∅ := by
            ext α
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨hU, hcut⟩
            have hlast : α.parts.getLast (hne_parts α) = m - c.val := by
              have hval := congrArg Fin.val hcut
              dsimp only [cutOf] at hval
              have hle : α.parts.getLast (hne_parts α) ≤ m := by
                have h1 := List.dropLast_append_getLast (hne_parts α)
                have hsum := congrArg List.sum h1
                rw [List.sum_append, List.sum_singleton, α.sum_eq] at hsum; omega
              omega
            let α' : Composition c.val :=
              { parts := α.parts.dropLast
                pos := fun x hx => α.pos x (List.dropLast_subset _ hx)
                sum_eq := by
                  have h1 := List.dropLast_append_getLast (hne_parts α)
                  have hsum := congrArg List.sum h1
                  rw [List.sum_append, List.sum_singleton, α.sum_eq, hlast] at hsum; omega }
            have hα_eq : liftComp α' = α := by
              apply Composition.ext
              dsimp only [liftComp, α']
              rw [← hlast]
              exact List.dropLast_append_getLast (hne_parts α)
            exact hP ((hlift_U α').mp (hα_eq.symm ▸ hU)).2
          rw [hemp, Finset.sum_empty, ite_eq_right (fun h => hP h.1)]
    rw [Finset.sum_congr rfl (fun c _ => hfiber c)]
    by_cases hT : T = ∅
    · subst hT
      have hall : ∀ c : Fin m,
          IsPrefixFrom m c.val ∅ ∧ restrictPrefix m c.val (le_of_lt c.isLt) ∅ = ∅ := by
        intro c
        refine ⟨fun _ _ _ _ h => absurd h (Finset.notMem_empty _), ?_⟩
        ext i; simp [restrictPrefix]
      have hlg : ∀ c : Fin m, lastBlockGaps m c.val ∅ = ∅ := fun c => by
        ext i; simp [lastBlockGaps]
      have hsum_eq : ∑ c : Fin m,
          (if IsPrefixFrom m c.val ∅ ∧ restrictPrefix m c.val (le_of_lt c.isLt) ∅ = ∅ then
            ((-1 : ℚ) ^ (lastBlockGaps m c.val ∅).card) / (m : ℚ)
          else 0) = ∑ _c : Fin m, (1 : ℚ) / (m : ℚ) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [ite_eq_left (hall c), hlg c, Finset.card_empty, pow_zero]
      rw [hsum_eq, ite_eq_left rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      field_simp [hm_ne]
    · rw [ite_eq_right hT]
      have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hT
      set t0Fin : Fin (m - 1) := T.min' hTne
      have ht0_mem : t0Fin ∈ T := Finset.min'_mem T hTne
      have ht0_min : ∀ x ∈ T, t0Fin.val ≤ x.val := fun x hx => Finset.min'_le T x hx
      let c0 : Fin m := ⟨t0Fin.val, by omega⟩
      let c1 : Fin m := ⟨t0Fin.val + 1, by omega⟩
      have hc0_ne_c1 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
      have hzero_other : ∀ c : Fin m, c ≠ c0 → c ≠ c1 →
          ¬ (IsPrefixFrom m c.val T ∧ restrictPrefix m c.val (le_of_lt c.isLt) T = ∅) := by
        intro c hne0 hne1 ⟨hP, hremp⟩
        have hcv_ne0 : c.val ≠ t0Fin.val := fun h => hne0 (Fin.ext h)
        have hcv_ne1 : c.val ≠ t0Fin.val + 1 := fun h => hne1 (Fin.ext h)
        by_cases hlt : c.val < t0Fin.val
        · have hc_in : (⟨c.val, by omega⟩ : Fin (m - 1)) ∈ T :=
            hP ⟨c.val, by omega⟩ t0Fin le_rfl hlt ht0_mem
          have := ht0_min _ hc_in
          dsimp only at this; omega
        · have hmem : (⟨t0Fin.val, by omega⟩ : Fin (c.val - 1)) ∈
              restrictPrefix m c.val (le_of_lt c.isLt) T := by
            simp only [restrictPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ht0_mem
          rw [hremp] at hmem
          exact Finset.notMem_empty _ hmem
      have hsum_pair :
          ∑ c : Fin m,
            (if IsPrefixFrom m c.val T ∧ restrictPrefix m c.val (le_of_lt c.isLt) T = ∅ then
              ((-1 : ℚ) ^ (lastBlockGaps m c.val T).card) / (m : ℚ)
            else 0) =
          (if IsPrefixFrom m c0.val T ∧ restrictPrefix m c0.val (le_of_lt c0.isLt) T = ∅ then
            ((-1 : ℚ) ^ (lastBlockGaps m c0.val T).card) / (m : ℚ)
          else 0) +
          (if IsPrefixFrom m c1.val T ∧ restrictPrefix m c1.val (le_of_lt c1.isLt) T = ∅ then
            ((-1 : ℚ) ^ (lastBlockGaps m c1.val T).card) / (m : ℚ)
          else 0) := by
        have hsub : ({c0, c1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hc0_ne_c1]
        · intro c _ hc_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
          rw [ite_eq_right (hzero_other c hc_not.1 hc_not.2)]
      rw [hsum_pair]
      have hremp0 : restrictPrefix m c0.val (le_of_lt c0.isLt) T = ∅ := by
        ext i; simp only [restrictPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hmem
        have h1 := ht0_min ⟨i.val, by omega⟩ hmem
        have h2 := i.isLt
        dsimp only [c0] at h1 h2; omega
      have hremp1 : restrictPrefix m c1.val (le_of_lt c1.isLt) T = ∅ := by
        ext i; simp only [restrictPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hmem
        have h1 := ht0_min ⟨i.val, by omega⟩ hmem
        have h2 := i.isLt
        dsimp only [c1] at h1 h2; omega
      have hP_iff : IsPrefixFrom m c0.val T ↔ IsPrefixFrom m c1.val T := by
        constructor
        · intro hP i j hi hij hj
          exact hP i j (by dsimp [c0, c1] at hi ⊢; omega) hij hj
        · intro hP i j hi hij hj
          by_cases hi0 : i.val = t0Fin.val
          · have : i = t0Fin := Fin.ext hi0; exact this ▸ ht0_mem
          · exact hP i j (by dsimp [c0, c1] at hi ⊢; omega) hij hj
      have hcard_lg : (lastBlockGaps m c0.val T).card = (lastBlockGaps m c1.val T).card + 1 := by
        have hins : lastBlockGaps m c0.val T = insert t0Fin (lastBlockGaps m c1.val T) := by
          ext i
          simp only [lastBlockGaps, Finset.mem_insert, Finset.mem_filter, c0, c1]
          constructor
          · rintro ⟨hiT, hge⟩
            rcases eq_or_lt_of_le hge with heq | hgt
            · exact Or.inl (Fin.ext heq.symm)
            · exact Or.inr ⟨hiT, hgt⟩
          · rintro (rfl | ⟨hiT, hgt⟩)
            · exact ⟨ht0_mem, le_rfl⟩
            · exact ⟨hiT, by omega⟩
        have hnot : t0Fin ∉ lastBlockGaps m c1.val T := by
          simp [lastBlockGaps, c1]
        rw [hins, Finset.card_insert_of_notMem hnot]
      by_cases hP : IsPrefixFrom m c1.val T
      · rw [ite_eq_left ⟨hP_iff.mpr hP, hremp0⟩, ite_eq_left ⟨hP, hremp1⟩, hcard_lg, pow_succ]
        ring
      · rw [ite_eq_right (fun h => hP (hP_iff.mp h.1)), ite_eq_right (fun h => hP h.1), add_zero]

/-! ## Block Factorization of Refinements and Full Alexandersson-Sulzgruber Theorem -/

/-- Flatten a family of block compositions `(γ t : Composition β.parts[t])` into a refinement
`α : Composition n` of `β`. -/
def flattenComp {n : ℕ} (β : Composition n)
    (γ : ∀ t : Fin β.parts.length, Composition β.parts[t.val]) : Composition n where
  parts := (List.ofFn (fun t : Fin β.parts.length => (γ t).parts)).flatten
  pos a ha := by
    rw [List.mem_flatten] at ha
    rcases ha with ⟨l, hl, hal⟩
    rw [List.mem_ofFn] at hl
    rcases hl with ⟨t, rfl⟩
    exact (γ t).pos a hal
  sum_eq := by
    rw [List.sum_flatten, List.map_ofFn]
    have hfn : (List.sum ∘ fun t : Fin β.parts.length => (γ t).parts) =
        fun t : Fin β.parts.length => β.parts[t.val] := by
      funext t; exact (γ t).sum_eq
    rw [hfn, List.ofFn_getElem, β.sum_eq]

/-- Restrict a gap set `T : Finset (Fin (n - 1))` to the internal gaps of block `t` of `β`. -/
def restrictBlock {n : ℕ} (β : Composition n) (T : Finset (Fin (n - 1)))
    (t : Fin β.parts.length) : Finset (Fin (β.parts[t.val] - 1)) :=
  Finset.univ.filter (fun j : Fin (β.parts[t.val] - 1) =>
    (⟨β.blockStart t.val + j.val, by
      have := β.blockEnd_eq_add t.isLt
      have := β.blockEnd_le_n t.val
      omega⟩ : Fin (n - 1)) ∈ T)

lemma mem_cset_flattenComp {n : ℕ} (β : Composition n)
    (γ : ∀ t : Fin β.parts.length, Composition β.parts[t.val]) (i : Fin (n - 1)) :
    i ∈ (flattenComp β γ).cset ↔
      i ∈ β.cset ∨ ∃ t : Fin β.parts.length,
        ∃ (h1 : β.blockStart t.val ≤ i.val) (h2 : i.val + 1 < β.blockEnd t.val),
          ⟨i.val - β.blockStart t.val, by
            have := β.blockEnd_eq_add t.isLt; omega⟩ ∈ (γ t).cset := by
  have hpref : ∀ (L : List (List ℕ)) (k : ℕ), k ≤ L.flatten.length →
      ∃ t : ℕ, ∃ u : ℕ, t ≤ L.length ∧
        (∀ ht : t < L.length, u ≤ (L[t]'ht).length) ∧
        (t = L.length → u = 0) ∧
        (L.flatten.take k).sum = (L.take t).flatten.sum +
          (if ht : t < L.length then ((L[t]'ht).take u).sum else 0) := by
    intro L
    induction L with
    | nil =>
      intro k hk; simp at hk; subst hk
      exact ⟨0, 0, le_rfl, fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl, by simp⟩
    | cons a rest ih =>
      intro k hk
      simp only [List.flatten_cons, List.length_append] at hk ⊢
      by_cases hka : k ≤ a.length
      · refine ⟨0, k, Nat.zero_le _, fun _ => hka, fun h => by simp at h, ?_⟩
        rw [List.take_append_of_le_length hka]
        simp
      · have hk' : k - a.length ≤ rest.flatten.length := by omega
        obtain ⟨t, u, ht, hu1, hu2, hsum⟩ := ih (k - a.length) hk'
        refine ⟨t + 1, u, Nat.succ_le_succ ht, fun h => hu1 (Nat.lt_of_succ_lt_succ h),
          fun h => hu2 (Nat.succ.inj h), ?_⟩
        rw [List.take_append, List.take_of_length_le (by omega : a.length ≤ k),
            List.sum_append, hsum, List.take_succ_cons, List.flatten_cons, List.sum_append]
        have hlt_iff : t + 1 < (a :: rest).length ↔ t < rest.length := by simp
        by_cases htr : t < rest.length
        · rw [dite_eq_left (hlt_iff.mpr htr), dite_eq_left htr]
          simp [Nat.add_assoc]
        · rw [dite_eq_right (fun h => htr (hlt_iff.mp h)), dite_eq_right htr]
          omega
  have htake_sum : ∀ (L : List (List ℕ)) (t : ℕ) (ht : t < L.length) (u : ℕ) (hu : u ≤ (L[t]'ht).length),
      ∃ k : ℕ, k ≤ L.flatten.length ∧
        (L.flatten.take k).sum = (L.take t).flatten.sum + ((L[t]'ht).take u).sum := by
    intro L
    induction L with
    | nil => intro t ht; simp at ht
    | cons a rest ih =>
      intro t ht u hu
      cases t with
      | zero =>
        refine ⟨u, by simp only [List.flatten_cons, List.length_append]; simp at hu; omega, ?_⟩
        simp only [List.flatten_cons, List.take_zero, List.flatten_nil, List.sum_nil, zero_add,
          List.getElem_cons_zero]
        rw [List.take_append_of_le_length (by simpa using hu)]
      | succ t' =>
        have ht' : t' < rest.length := Nat.lt_of_succ_lt_succ ht
        obtain ⟨k, hk, hsum⟩ := ih t' ht' u hu
        refine ⟨a.length + k, by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
        simp only [List.flatten_cons, List.take_succ_cons, List.sum_append, List.getElem_cons_succ]
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right a.length k),
            Nat.add_sub_cancel_left, List.sum_append, hsum, Nat.add_assoc]
  set L := List.ofFn (fun t : Fin β.parts.length => (γ t).parts)
  have hL_len : L.length = β.parts.length := List.length_ofFn
  have hL_take_sum : ∀ t : ℕ, (L.take t).flatten.sum = β.blockStart t := by
    intro t
    rw [List.sum_flatten, Composition.blockStart]
    congr 1
    refine List.ext_getElem (by simp [L]) (fun j hj1 hj2 => ?_)
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn, L]
    exact (γ ⟨j, by simp at hj2; omega⟩).sum_eq
  rw [Composition.mem_cset_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hle : u.val + 1 ≤ L.flatten.length := u.isLt
    obtain ⟨t, v, ht, hv1, hv2, hsum⟩ := hpref L (u.val + 1) hle
    have heq_i : (L.take t).flatten.sum + (if ht' : t < L.length then ((L[t]'ht').take v).sum else 0) =
        i.val + 1 := hsum.symm.trans hu
    rw [hL_take_sum] at heq_i
    by_cases ht' : t < L.length
    · rw [dite_eq_left ht'] at heq_i
      have htβ : t < β.parts.length := hL_len ▸ ht'
      have hLt : L[t]'ht' = (γ ⟨t, htβ⟩).parts := by simp [L]
      rw [hLt] at heq_i
      have hv_le : v ≤ (γ ⟨t, htβ⟩).parts.length := by simpa [hLt] using hv1 ht'
      by_cases hv0 : v = 0
      · simp only [hv0, List.take_zero, List.sum_nil, add_zero] at heq_i
        have ht_pos : 0 < t := by
          by_contra h0; have : t = 0 := by omega
          rw [this, β.blockStart_zero] at heq_i; omega
        left
        rw [Composition.mem_cset_iff]
        refine ⟨⟨t - 1, by omega⟩, ?_⟩
        rw [← β.blockStart_succ, Nat.sub_add_cancel ht_pos]
        exact heq_i
      · by_cases hv_end : v = (γ ⟨t, htβ⟩).parts.length
        · rw [hv_end, List.take_length, (γ ⟨t, htβ⟩).sum_eq, ← β.blockEnd_eq_add htβ] at heq_i
          left
          rw [Composition.mem_cset_iff]
          exact ⟨⟨t, htβ⟩, heq_i⟩
        · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv0
          have hv_lt : v < (γ ⟨t, htβ⟩).parts.length := lt_of_le_of_ne hv_le hv_end
          have hsub_pos : 0 < ((γ ⟨t, htβ⟩).parts.take v).sum := by
            have h01 := (γ ⟨t, htβ⟩).blockStart_lt_blockEnd (t := 0) (by omega)
            have hmono := (γ ⟨t, htβ⟩).blockStart_mono (show 1 ≤ v by omega)
            simp only [Composition.blockStart, Composition.blockEnd, List.take_zero, List.sum_nil,
              zero_add] at h01 hmono
            omega
          have hsub_lt : ((γ ⟨t, htβ⟩).parts.take v).sum < β.parts[t] := by
            have := (γ ⟨t, htβ⟩).blockEnd_lt_of_lt_last (t := v - 1) (by omega)
            simp only [Composition.blockEnd, Nat.sub_add_cancel hv_pos] at this
            exact this
          have hbe := β.blockEnd_eq_add htβ
          right
          refine ⟨⟨t, htβ⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          rw [Composition.mem_cset_iff]
          refine ⟨⟨v - 1, by omega⟩, ?_⟩
          simp only [Composition.blockEnd, Nat.sub_add_cancel hv_pos]
          omega
    · rw [dite_eq_right ht', add_zero] at heq_i
      have hteq : t = β.parts.length := by omega
      rw [hteq, β.blockStart_length] at heq_i
      omega
  · rintro (hi_β | ⟨t, h1, h2, hi_γ⟩)
    · obtain ⟨t, ht⟩ := (β.mem_cset_iff i).mp hi_β
      have ht' : t.val < L.length := hL_len.symm ▸ t.isLt
      obtain ⟨k, hk_le, hksum⟩ := htake_sum L t.val ht' (L[t.val]'ht').length le_rfl
      have hLt : L[t.val]'ht' = (γ t).parts := by simp [L]
      rw [hL_take_sum, hLt, List.take_length, (γ t).sum_eq, ← β.blockEnd_eq_add t.isLt, ht] at hksum
      have hk_pos : 0 < k := by
        by_contra h0; have : k = 0 := by omega
        simp [this] at hksum
      have hflen : (flattenComp β γ).parts.length = L.flatten.length := rfl
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      simp only [Composition.blockEnd, flattenComp, Nat.sub_add_cancel hk_pos]
      exact hksum
    · obtain ⟨v, hv⟩ := ((γ t).mem_cset_iff _).mp hi_γ
      have ht' : t.val < L.length := hL_len.symm ▸ t.isLt
      have hLt : L[t.val]'ht' = (γ t).parts := by simp [L]
      obtain ⟨k, hk_le, hksum⟩ := htake_sum L t.val ht' (v.val + 1) (by rw [hLt]; exact v.isLt)
      rw [hL_take_sum, hLt] at hksum
      have hveq : ((γ t).parts.take (v.val + 1)).sum = i.val - β.blockStart t.val + 1 := hv
      rw [hveq] at hksum
      have hk_pos : 0 < k := by
        by_contra h0; have : k = 0 := by omega
        simp [this] at hksum
      have hflen : (flattenComp β γ).parts.length = L.flatten.length := rfl
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      simp only [Composition.blockEnd, flattenComp, Nat.sub_add_cancel hk_pos]
      change (L.flatten.take k).sum = i.val + 1
      omega

lemma refinement_subComp_sum {n : ℕ} {α β : Composition n} (hsub : β.cset ⊆ α.cset)
    (t : Fin β.parts.length) : (subCompParts α β t).sum = β.parts[t.val] := by
  obtain ⟨p, hp_le, hp_eq⟩ := exists_blockStart_of_cset_subset hsub t.val (le_of_lt t.isLt)
  obtain ⟨q, hq_le, hq_eq⟩ := exists_blockStart_of_cset_subset hsub (t.val + 1) t.isLt
  rw [β.blockStart_succ] at hq_eq
  have hpq : p ≤ q := by
    by_contra hgt
    have := α.blockStart_mono (le_of_lt (lt_of_not_ge hgt))
    have := β.blockStart_lt_blockEnd t.isLt; omega
  rw [subCompParts_eq_slice α β t hp_le hq_le hpq hp_eq hq_eq]
  have hsplit : α.parts.take q = α.parts.take p ++ (α.parts.drop p).take (q - p) := by
    rw [← List.take_add, Nat.add_sub_cancel' hpq]
  have hsum := congrArg List.sum hsplit
  rw [List.sum_append] at hsum
  have h1 : (α.parts.take q).sum = β.blockEnd t.val := hq_eq
  have h2 : (α.parts.take p).sum = β.blockStart t.val := hp_eq
  have h3 := β.blockEnd_eq_add t.isLt
  omega

/-- Bijection between `{α : Composition n // β.cset ⊆ α.cset}` and
`∀ t : Fin β.parts.length, Composition β.parts[t.val]`. -/
def refinementEquiv {n : ℕ} (β : Composition n) :
    { α : Composition n // β.cset ⊆ α.cset } ≃
      (∀ t : Fin β.parts.length, Composition β.parts[t.val]) where
  toFun α := fun t => ⟨subCompParts α.1 β t, subCompParts_pos α.1 β t, refinement_subComp_sum α.2 t⟩
  invFun γ := ⟨flattenComp β γ, fun i hi => (mem_cset_flattenComp β γ i).mpr (Or.inl hi)⟩
  left_inv α := by
    apply Subtype.ext
    apply Composition.cset_injective
    ext i
    rw [mem_cset_flattenComp]
    by_cases hiβ : i ∈ β.cset
    · exact ⟨fun _ => α.2 hiβ, fun _ => Or.inl hiβ⟩
    · simp only [hiβ, false_or]
      obtain ⟨t, ht1, ht2⟩ := (β.not_mem_cset_iff_in_block i).mp hiβ
      have hiff : ∀ (t' : Fin β.parts.length) (h1 : β.blockStart t'.val ≤ i.val)
          (h2 : i.val + 1 < β.blockEnd t'.val),
          ((⟨i.val - β.blockStart t'.val, by have := β.blockEnd_eq_add t'.isLt; omega⟩ :
              Fin (β.parts[t'.val] - 1)) ∈
            (⟨subCompParts α.1 β t', subCompParts_pos α.1 β t', refinement_subComp_sum α.2 t'⟩ :
              Composition β.parts[t'.val]).cset ↔ i ∈ α.1.cset) := by
        intro t' h1 h2
        obtain ⟨p, hp_le, hp_eq⟩ := exists_blockStart_of_cset_subset α.2 t'.val (le_of_lt t'.isLt)
        obtain ⟨q, hq_le, hq_eq⟩ := exists_blockStart_of_cset_subset α.2 (t'.val + 1) t'.isLt
        rw [β.blockStart_succ] at hq_eq
        have hpq : p ≤ q := by
          by_contra hgt
          have := α.1.blockStart_mono (le_of_lt (lt_of_not_ge hgt))
          have := β.blockStart_lt_blockEnd t'.isLt; omega
        have hsub_eq := subCompParts_eq_slice α.1 β t' hp_le hq_le hpq hp_eq hq_eq
        rw [Composition.mem_cset_iff, Composition.mem_cset_iff]
        have hlen_sub : (subCompParts α.1 β t').length = q - p := by
          rw [hsub_eq, List.length_take, List.length_drop]; omega
        constructor
        · rintro ⟨v, hv⟩
          have hvlt : v.val < q - p := hlen_sub ▸ v.isLt
          refine ⟨⟨p + v.val, by omega⟩, ?_⟩
          have htake1 : α.1.parts.take (p + v.val + 1) =
              α.1.parts.take p ++ (α.1.parts.drop p).take (v.val + 1) := by
            rw [← List.take_add, Nat.add_assoc]
          have htake2 : ∀ k ≤ q - p, (subCompParts α.1 β t').take k = (α.1.parts.drop p).take k := by
            intro k hk
            rw [hsub_eq, List.take_take, Nat.min_eq_left hk]
          have hsum := congrArg List.sum htake1
          rw [List.sum_append, ← htake2 (v.val + 1) (by omega)] at hsum
          simp only [Composition.blockEnd] at hv ⊢
          rw [hsum, show (α.1.parts.take p).sum = β.blockStart t'.val from hp_eq]
          omega
        · rintro ⟨u, hu⟩
          have hup : p ≤ u.val := by
            by_contra hlt
            have hle := α.1.blockStart_mono (show u.val + 1 ≤ p by omega)
            rw [α.1.blockStart_succ] at hle; omega
          have huq : u.val < q := by
            by_contra hge
            have hle := α.1.blockStart_mono (show q ≤ u.val by omega)
            have hlt2 := α.1.blockStart_lt_blockEnd u.isLt; omega
          refine ⟨⟨u.val - p, by rw [hlen_sub]; omega⟩, ?_⟩
          have htake : α.1.parts.take (u.val + 1) =
              α.1.parts.take p ++ ((α.1.parts.drop p).take (q - p)).take (u.val - p + 1) := by
            rw [List.take_take, Nat.min_eq_left (by omega), ← List.take_add]
            congr 1; omega
          have hsum := congrArg List.sum htake
          rw [List.sum_append] at hsum
          simp only [Composition.blockEnd] at hu ⊢
          rw [hsub_eq]
          rw [hsum, show (α.1.parts.take p).sum = β.blockStart t'.val from hp_eq] at hu
          omega
      constructor
      · rintro ⟨t', h1, h2, hmem⟩
        exact (hiff t' h1 h2).mp hmem
      · intro hiα
        exact ⟨t, ht1, ht2, (hiff t ht1 ht2).mpr hiα⟩
  right_inv γ := by
    funext t
    apply Composition.ext
    set L := List.ofFn (fun u : Fin β.parts.length => (γ u).parts)
    set p := (L.take t.val).flatten.length
    set q := (L.take (t.val + 1)).flatten.length
    have hL_len : L.length = β.parts.length := List.length_ofFn
    have hL_take : ∀ k : ℕ, (L.take k).flatten.sum = β.blockStart k := by
      intro k
      rw [List.sum_flatten, Composition.blockStart]
      congr 1
      refine List.ext_getElem (by simp [L]) (fun r hr1 hr2 => ?_)
      simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn, L]
      exact (γ ⟨r, by simp at hr2; omega⟩).sum_eq
    have hflat_take : ∀ k : ℕ, L.flatten.take (L.take k).flatten.length = (L.take k).flatten := by
      intro k
      have hsplit : L.flatten = (L.take k).flatten ++ (L.drop k).flatten := by
        rw [← List.flatten_append, List.take_append_drop]
      rw [hsplit, List.take_left]
    have hp_eq : (flattenComp β γ).blockStart p = β.blockStart t.val := by
      rw [Composition.blockStart, show (flattenComp β γ).parts = L.flatten from rfl, hflat_take, hL_take]
    have hq_eq : (flattenComp β γ).blockStart q = β.blockEnd t.val := by
      rw [Composition.blockStart, show (flattenComp β γ).parts = L.flatten from rfl, hflat_take, hL_take,
          β.blockStart_succ]
    have h1' : (L.take (t.val + 1)).flatten = (L.take t.val).flatten ++ (γ t).parts := by
      rw [List.take_add_one, List.getElem?_eq_getElem (hL_len.symm ▸ t.isLt),
          Option.toList_some, List.flatten_append, List.flatten_singleton]
      simp [L]
    have hq_eq' : q = p + (γ t).parts.length := by
      dsimp only [p, q]; rw [h1', List.length_append]
    have hq_le : q ≤ (flattenComp β γ).parts.length := by
      change (L.take (t.val + 1)).flatten.length ≤ L.flatten.length
      conv_rhs => rw [← List.take_append_drop (t.val + 1) L, List.flatten_append, List.length_append]
      exact Nat.le_add_right _ _
    have hp_le : p ≤ (flattenComp β γ).parts.length := by omega
    have hpq : p ≤ q := by omega
    change subCompParts (flattenComp β γ) β t = (γ t).parts
    rw [subCompParts_eq_slice (flattenComp β γ) β t hp_le hq_le hpq hp_eq hq_eq]
    change (L.flatten.drop p).take (q - p) = (γ t).parts
    conv_lhs => rw [← List.take_append_drop t.val L, List.flatten_append]
    rw [List.drop_left, show q - p = (γ t).parts.length by omega]
    have hdrop : L.drop t.val = (γ t).parts :: L.drop (t.val + 1) := by
      rw [List.drop_eq_getElem_cons (hL_len.symm ▸ t.isLt)]
      simp [L]
    rw [hdrop, List.flatten_cons, List.take_left]

lemma refinementEquiv_piCoarsen {n : ℕ} (β : Composition n)
    (α : { α : Composition n // β.cset ⊆ α.cset }) :
    piCoarsen α.1 β = ∏ t : Fin β.parts.length, piList (refinementEquiv β α t).parts := rfl

lemma isUnimodalSet_flattenComp_iff {n : ℕ} (β : Composition n)
    (γ : ∀ t : Fin β.parts.length, Composition β.parts[t.val])
    (T : Finset (Fin (n - 1))) :
    (flattenComp β γ).IsUnimodalSet T ↔
      ∀ t : Fin β.parts.length, (γ t).IsUnimodalSet (restrictBlock β T t) := by
  have hchar : ∀ {m : ℕ} (α : Composition m) (S : Finset (Fin (m - 1))),
      α.IsUnimodalSet S ↔
        ∀ i j : Fin (m - 1), i.val < j.val →
          (∀ k : Fin (m - 1), i.val ≤ k.val → k.val ≤ j.val → k ∉ α.cset) →
          j ∈ S → i ∈ S := by
    intro m α S
    constructor
    · intro hU i j hij hnocut hj
      have hi_not : i ∉ α.cset := hnocut i le_rfl (le_of_lt hij)
      obtain ⟨t, ht1, ht2⟩ := (α.not_mem_cset_iff_in_block i).mp hi_not
      have hj_end : j.val + 1 < α.blockEnd t.val := by
        by_contra hge
        have hcut_in : (⟨α.blockEnd t.val - 1, by omega⟩ : Fin (m - 1)) ∈ α.cset := by
          rw [Composition.mem_cset_iff]
          exact ⟨t, by dsimp only; omega⟩
        exact hnocut ⟨α.blockEnd t.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hcut_in
      exact hU t i j ht1 hij hj_end hj
    · intro h t i j ht1 hij ht2 hj
      refine h i j hij (fun k hk1 hk2 hmem => ?_) hj
      have hnot : k ∉ α.cset := (α.not_mem_cset_iff_in_block k).mpr ⟨t, by omega, by omega⟩
      exact hnot hmem
  rw [hchar]
  simp only [hchar]
  constructor
  · intro h t i j hij hnocut hj
    have hbe := β.blockEnd_eq_add t.isLt
    have hbn := β.blockEnd_le_n t.val
    let fi : Fin (n - 1) := ⟨β.blockStart t.val + i.val, by omega⟩
    let fj : Fin (n - 1) := ⟨β.blockStart t.val + j.val, by omega⟩
    have hfj : fj ∈ T := (Finset.mem_filter.mp hj).2
    have hfi : fi ∈ T := by
      refine h fi fj (by simp [fi, fj]; omega) (fun k hk1 hk2 hkmem => ?_) hfj
      rw [mem_cset_flattenComp] at hkmem
      rcases hkmem with hkβ | ⟨t', ht'1, ht'2, hkγ⟩
      · have hnot : k ∉ β.cset :=
          (β.not_mem_cset_iff_in_block k).mpr ⟨t, by simp [fi] at hk1; omega, by simp [fj] at hk2; omega⟩
        exact hnot hkβ
      · obtain ⟨u, _, huniq⟩ := β.exists_unique_block (show k.val < n by omega)
        have htt' : t' = t :=
          (huniq t' ⟨ht'1, by omega⟩).trans
            (huniq t ⟨by simp [fi] at hk1; omega, by simp [fj] at hk2; omega⟩).symm
        subst htt'
        exact hnocut ⟨k.val - β.blockStart t'.val, by omega⟩
          (by dsimp only; simp [fi] at hk1; omega)
          (by dsimp only; simp [fj] at hk2; omega) hkγ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
  · intro h i j hij hnocut hj
    have hi_notβ : i ∉ β.cset := fun hmem =>
      hnocut i le_rfl (le_of_lt hij) ((mem_cset_flattenComp β γ i).mpr (Or.inl hmem))
    obtain ⟨t, ht1, ht2⟩ := (β.not_mem_cset_iff_in_block i).mp hi_notβ
    have hj_end : j.val + 1 < β.blockEnd t.val := by
      by_contra hge
      have hcut_in : (⟨β.blockEnd t.val - 1, by omega⟩ : Fin (n - 1)) ∈ β.cset := by
        rw [Composition.mem_cset_iff]
        exact ⟨t, by dsimp only; omega⟩
      exact hnocut ⟨β.blockEnd t.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        ((mem_cset_flattenComp β γ _).mpr (Or.inl hcut_in))
    have hbe := β.blockEnd_eq_add t.isLt
    let li : Fin (β.parts[t.val] - 1) := ⟨i.val - β.blockStart t.val, by omega⟩
    let lj : Fin (β.parts[t.val] - 1) := ⟨j.val - β.blockStart t.val, by omega⟩
    have hlj : lj ∈ restrictBlock β T t := by
      simp only [restrictBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (⟨β.blockStart t.val + lj.val, by have := β.blockEnd_le_n t.val; omega⟩ : Fin (n - 1)) = j :=
        Fin.ext (by simp [lj]; omega)
      rwa [this]
    have hli : li ∈ restrictBlock β T t := by
      refine h t li lj (by simp [li, lj]; omega) (fun k hk1 hk2 hkmem => ?_) hlj
      let fk : Fin (n - 1) := ⟨β.blockStart t.val + k.val, by have := β.blockEnd_le_n t.val; omega⟩
      have hfk_in : fk ∈ (flattenComp β γ).cset := by
        rw [mem_cset_flattenComp]
        right
        refine ⟨t, by simp [fk], by simp [fk]; omega, ?_⟩
        have : (⟨fk.val - β.blockStart t.val, by dsimp [fk]; omega⟩ : Fin (β.parts[t.val] - 1)) = k :=
          Fin.ext (by simp [fk])
        rwa [this]
      exact hnocut fk (by simp [fk, li] at hk1 ⊢; omega) (by simp [fk, lj] at hk2 ⊢; omega) hfk_in
    have hli' := (Finset.mem_filter.mp hli).2
    have : (⟨β.blockStart t.val + li.val, by have := β.blockEnd_le_n t.val; omega⟩ : Fin (n - 1)) = i :=
      Fin.ext (by simp [li]; omega)
    rwa [this] at hli'

lemma card_sdiff_flattenComp {n : ℕ} (β : Composition n)
    (γ : ∀ t : Fin β.parts.length, Composition β.parts[t.val])
    (T : Finset (Fin (n - 1))) :
    (T \ (flattenComp β γ).cset).card =
      ∑ t : Fin β.parts.length, (restrictBlock β T t \ (γ t).cset).card := by
  have hcard : (T \ (flattenComp β γ).cset).card =
      (Finset.univ.sigma (fun t : Fin β.parts.length =>
        restrictBlock β T t \ (γ t).cset)).card := by
    let blockOf : ∀ i : Fin (n - 1), i ∉ β.cset → Fin β.parts.length :=
      fun i hi => Classical.choose ((β.not_mem_cset_iff_in_block i).mp hi)
    have hblockOf_spec : ∀ (i : Fin (n - 1)) (hi : i ∉ β.cset),
        β.blockStart (blockOf i hi).val ≤ i.val ∧ i.val + 1 < β.blockEnd (blockOf i hi).val :=
      fun i hi => Classical.choose_spec ((β.not_mem_cset_iff_in_block i).mp hi)
    have hnotβ : ∀ i ∈ T \ (flattenComp β γ).cset, i ∉ β.cset := fun i hi hmem =>
      (Finset.mem_sdiff.mp hi).2 ((mem_cset_flattenComp β γ i).mpr (Or.inl hmem))
    refine Finset.card_bij
      (fun i hi =>
        let t := blockOf i (hnotβ i hi)
        (⟨t, ⟨i.val - β.blockStart t.val, by
          have := hblockOf_spec i (hnotβ i hi)
          have := β.blockEnd_eq_add t.isLt
          dsimp only [t] at *; omega⟩⟩ : Σ t : Fin β.parts.length, Fin (β.parts[t.val] - 1)))
      ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_sdiff]
      set t := blockOf i (hnotβ i hi)
      have ht : β.blockStart t.val ≤ i.val ∧ i.val + 1 < β.blockEnd t.val :=
        hblockOf_spec i (hnotβ i hi)
      constructor
      · simp only [restrictBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨β.blockStart t.val + (i.val - β.blockStart t.val), by
            have := β.blockEnd_le_n t.val; omega⟩ : Fin (n - 1)) = i := Fin.ext (by dsimp only; omega)
        rw [heq]
        exact (Finset.mem_sdiff.mp hi).1
      · intro hmem
        exact (Finset.mem_sdiff.mp hi).2
          ((mem_cset_flattenComp β γ i).mpr (Or.inr ⟨t, ht.1, ht.2, hmem⟩))
    · intro i1 hi1 i2 hi2 heq
      set t1 := blockOf i1 (hnotβ i1 hi1)
      set t2 := blockOf i2 (hnotβ i2 hi2)
      have ht1 : β.blockStart t1.val ≤ i1.val ∧ i1.val + 1 < β.blockEnd t1.val :=
        hblockOf_spec i1 (hnotβ i1 hi1)
      have ht2 : β.blockStart t2.val ≤ i2.val ∧ i2.val + 1 < β.blockEnd t2.val :=
        hblockOf_spec i2 (hnotβ i2 hi2)
      have ht_eq : t1 = t2 := congrArg Sigma.fst heq
      have hval : i1.val - β.blockStart t1.val = i2.val - β.blockStart t2.val := by
        have hfun : ∀ (a b : Fin β.parts.length) (x : Fin (β.parts[a.val] - 1))
            (y : Fin (β.parts[b.val] - 1)), (⟨a, x⟩ : Σ t : Fin β.parts.length, Fin (β.parts[t.val] - 1)) =
              ⟨b, y⟩ → x.val = y.val := by
          intro a b x y h; cases h; rfl
        exact hfun t1 t2 _ _ heq
      rw [ht_eq] at hval ht1
      exact Fin.ext (by omega)
    · rintro ⟨t, j⟩ hj
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_sdiff,
        restrictBlock, Finset.mem_filter] at hj
      have hbe := β.blockEnd_eq_add t.isLt
      have hbn := β.blockEnd_le_n t.val
      let i : Fin (n - 1) := ⟨β.blockStart t.val + j.val, by omega⟩
      have hi_in : i ∈ T \ (flattenComp β γ).cset := by
        rw [Finset.mem_sdiff]
        refine ⟨hj.1, ?_⟩
        rw [mem_cset_flattenComp]
        rintro (hβ | ⟨t', ht'1, ht'2, hγ⟩)
        · exact ((β.not_mem_cset_iff_in_block i).mpr ⟨t, by simp [i], by simp [i]; omega⟩) hβ
        · obtain ⟨u, _, huniq⟩ := β.exists_unique_block (show i.val < n by simp [i]; omega)
          have htt' : t' = t :=
            (huniq t' ⟨ht'1, by omega⟩).trans (huniq t ⟨by simp [i], by simp [i]; omega⟩).symm
          subst htt'
          have hjeq : (⟨i.val - β.blockStart t'.val, by omega⟩ : Fin (β.parts[t'.val] - 1)) = j :=
            Fin.ext (by simp [i])
          exact hj.2 (hjeq ▸ hγ)
      refine ⟨i, hi_in, ?_⟩
      set t' := blockOf i (hnotβ i hi_in)
      have ht' : β.blockStart t'.val ≤ i.val ∧ i.val + 1 < β.blockEnd t'.val :=
        hblockOf_spec i (hnotβ i hi_in)
      obtain ⟨u, _, huniq⟩ := β.exists_unique_block (show i.val < n by simp [i]; omega)
      have ht_eq : t' = t :=
        (huniq t' ⟨ht'.1, by omega⟩).trans (huniq t ⟨by simp [i], by simp [i]; omega⟩).symm
      refine Sigma.ext ht_eq ?_
      have hfin : ∀ (a b : Fin β.parts.length) (hab : a = b) (x : Fin (β.parts[a.val] - 1))
          (y : Fin (β.parts[b.val] - 1)), x.val = y.val → HEq x y := by
        rintro a _ rfl x y hxy; exact heq_of_eq (Fin.ext hxy)
      exact hfin t' t ht_eq _ j (by dsimp only; rw [congrArg Fin.val ht_eq]; simp [i])
  rw [hcard, Finset.card_sigma]

/-- **Theorem 2.1 (Alexandersson and Sulzgruber, 2021)**, proved completely from first principles:
`L_{n, T} = ∑_{α ⊨ n, T ∈ U_α} (-1)^{|T \ cset(α)|} (1 / z_α) Ψ_α`. -/
theorem alexandersson_sulzgruber (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (T : Finset (Fin (n - 1))) :
    L_basis R n T =
      ∑ α ∈ Finset.univ.filter (fun α : Composition n => α.IsUnimodalSet T),
        (algebraMap ℚ R (((-1 : ℚ) ^ (T \ α.cset).card) / (α.zComp : ℚ))) • Psi_basis R α := by
  have hL_q : IsQSym n (L_basis R n T) := L_basis_isQSym n T
  have hR_q : IsQSym n (∑ α ∈ Finset.univ.filter (fun α : Composition n => α.IsUnimodalSet T),
      (algebraMap ℚ R (((-1 : ℚ) ^ (T \ α.cset).card) / (α.zComp : ℚ))) • Psi_basis R α) := by
    refine ⟨fun e hne => ?_, fun e1 e2 heq => ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun α _ => by
        rw [LinearMap.map_smul, (Psi_basis_isQSym α).1 e hne, smul_zero]
    · rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun α _ => by
        rw [LinearMap.map_smul, LinearMap.map_smul, (Psi_basis_isQSym α).2 e1 e2 heq]
  rw [qsym_eq_sum_M hL_q, qsym_eq_sum_M hR_q, sum_M_ext_iff]
  intro β
  rw [coeff_canonMonomial_L_basis, map_sum]
  simp only [LinearMap.map_smul, coeff_canonMonomial_Psi_basis, smul_eq_mul]
  have hsimp :
      ∑ α ∈ Finset.univ.filter (fun α : Composition n => α.IsUnimodalSet T),
        algebraMap ℚ R (((-1 : ℚ) ^ (T \ α.cset).card) / (α.zComp : ℚ)) *
          (if β.cset ⊆ α.cset then algebraMap ℚ R ((α.zComp : ℚ) / (piCoarsen α β : ℚ)) else 0) =
      algebraMap ℚ R
        (∑ α ∈ Finset.univ.filter (fun α : Composition n => β.cset ⊆ α.cset ∧ α.IsUnimodalSet T),
          ((-1 : ℚ) ^ (T \ α.cset).card) / (piCoarsen α β : ℚ)) := by
    rw [map_sum]
    have hmul_ite : ∀ α : Composition n,
        algebraMap ℚ R (((-1 : ℚ) ^ (T \ α.cset).card) / (α.zComp : ℚ)) *
          (if β.cset ⊆ α.cset then algebraMap ℚ R ((α.zComp : ℚ) / (piCoarsen α β : ℚ)) else 0) =
        if β.cset ⊆ α.cset then
          algebraMap ℚ R (((-1 : ℚ) ^ (T \ α.cset).card) / (piCoarsen α β : ℚ))
        else 0 := by
      intro α
      by_cases hsub : β.cset ⊆ α.cset
      · rw [ite_eq_left hsub, ite_eq_left hsub, ← map_mul]
        congr 1
        have hz : (α.zComp : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt α.zComp_pos)
        field_simp [hz]
      · simp [hsub]
    simp only [hmul_ite, ← Finset.sum_filter]
    congr 1
    ext α; simp [and_comm]
  rw [hsimp]
  suffices hQ :
      ∑ α ∈ Finset.univ.filter (fun α : Composition n => β.cset ⊆ α.cset ∧ α.IsUnimodalSet T),
        ((-1 : ℚ) ^ (T \ α.cset).card) / (piCoarsen α β : ℚ) =
      if T ⊆ β.cset then 1 else 0 by
    rw [hQ]
    split_ifs <;> simp
  have hbij :
      ∑ α ∈ Finset.univ.filter (fun α : Composition n => β.cset ⊆ α.cset ∧ α.IsUnimodalSet T),
        ((-1 : ℚ) ^ (T \ α.cset).card) / (piCoarsen α β : ℚ) =
      ∑ γ ∈ Finset.univ.filter (fun γ : ∀ t : Fin β.parts.length, Composition β.parts[t.val] =>
          ∀ t, (γ t).IsUnimodalSet (restrictBlock β T t)),
        ∏ t : Fin β.parts.length,
          ((-1 : ℚ) ^ (restrictBlock β T t \ (γ t).cset).card) / (piList (γ t).parts : ℚ) := by
    symm
    refine Finset.sum_bij (fun γ _ => flattenComp β γ) ?_ ?_ ?_ ?_
    · intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      exact ⟨fun i hi => (mem_cset_flattenComp β γ i).mpr (Or.inl hi),
        (isUnimodalSet_flattenComp_iff β γ T).mpr hγ⟩
    · intro γ1 _ γ2 _ heq
      have h1 : (refinementEquiv β).symm γ1 = (refinementEquiv β).symm γ2 := Subtype.ext heq
      exact (refinementEquiv β).symm.injective h1
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      refine ⟨refinementEquiv β ⟨α, hα.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfl : flattenComp β (refinementEquiv β ⟨α, hα.1⟩) = α :=
          congrArg Subtype.val ((refinementEquiv β).symm_apply_apply ⟨α, hα.1⟩)
        exact (isUnimodalSet_flattenComp_iff β _ T).mp (hfl.symm ▸ hα.2)
      · exact congrArg Subtype.val ((refinementEquiv β).symm_apply_apply ⟨α, hα.1⟩)
    · intro γ _
      rw [card_sdiff_flattenComp]
      have hpi : piCoarsen (flattenComp β γ) β = ∏ t : Fin β.parts.length, piList (γ t).parts := by
        have hsub : ∀ t : Fin β.parts.length, subCompParts (flattenComp β γ) β t = (γ t).parts :=
          fun t => congrArg Composition.parts (congrFun ((refinementEquiv β).apply_symm_apply γ) t)
        simp only [piCoarsen, hsub]
      rw [hpi, Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum, Nat.cast_prod]
  rw [hbij]
  have hprod :
      ∑ γ ∈ Finset.univ.filter (fun γ : ∀ t : Fin β.parts.length, Composition β.parts[t.val] =>
          ∀ t, (γ t).IsUnimodalSet (restrictBlock β T t)),
        ∏ t : Fin β.parts.length,
          ((-1 : ℚ) ^ (restrictBlock β T t \ (γ t).cset).card) / (piList (γ t).parts : ℚ) =
      ∏ t : Fin β.parts.length,
        ∑ γt ∈ Finset.univ.filter (fun γt : Composition β.parts[t.val] =>
            γt.IsUnimodalSet (restrictBlock β T t)),
          ((-1 : ℚ) ^ (restrictBlock β T t \ γt.cset).card) / (piList γt.parts : ℚ) := by
    let SubT (t : Fin β.parts.length) :=
      { γt : Composition β.parts[t.val] // γt.IsUnimodalSet (restrictBlock β T t) }
    have hstep1 :
        ∑ γ ∈ Finset.univ.filter (fun γ : ∀ t : Fin β.parts.length, Composition β.parts[t.val] =>
            ∀ t, (γ t).IsUnimodalSet (restrictBlock β T t)),
          ∏ t : Fin β.parts.length,
            ((-1 : ℚ) ^ (restrictBlock β T t \ (γ t).cset).card) / (piList (γ t).parts : ℚ) =
        ∑ γ : (∀ t : Fin β.parts.length, SubT t),
          ∏ t : Fin β.parts.length,
            ((-1 : ℚ) ^ (restrictBlock β T t \ (γ t).1.cset).card) / (piList (γ t).1.parts : ℚ) := by
      symm
      refine Finset.sum_bij (fun γ _ => fun t => (γ t).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro γ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun t => (γ t).2
      · intro γ1 _ γ2 _ heq
        funext t
        exact Subtype.ext (congrFun heq t)
      · intro γ hγ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
        exact ⟨fun t => ⟨γ t, hγ t⟩, Finset.mem_univ _, rfl⟩
    rw [hstep1, ← Fintype.prod_sum (f := fun (t : Fin β.parts.length) (γt : SubT t) =>
      ((-1 : ℚ) ^ (restrictBlock β T t \ γt.1.cset).card) / (piList γt.1.parts : ℚ))]
    apply Finset.prod_congr rfl
    intro t _
    symm
    refine Finset.sum_bij (fun γt hγt => (⟨γt, (Finset.mem_filter.mp hγt).2⟩ : SubT t))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun γt _ => ⟨γt.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, γt.2⟩, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hprod]
  have heval : ∀ t : Fin β.parts.length,
      ∑ γt ∈ Finset.univ.filter (fun γt : Composition β.parts[t.val] =>
          γt.IsUnimodalSet (restrictBlock β T t)),
        ((-1 : ℚ) ^ (restrictBlock β T t \ γt.cset).card) / (piList γt.parts : ℚ) =
      if restrictBlock β T t = ∅ then 1 else 0 := fun t =>
    single_part_AS β.parts[t.val] (β.pos _ (List.getElem_mem t.isLt)) (restrictBlock β T t)
  simp only [heval]
  have hall_iff : (∀ t : Fin β.parts.length, restrictBlock β T t = ∅) ↔ T ⊆ β.cset := by
    constructor
    · intro hall i hiT
      by_contra hnot
      obtain ⟨t, ht1, ht2⟩ := (β.not_mem_cset_iff_in_block i).mp hnot
      have hbe := β.blockEnd_eq_add t.isLt
      have hmem : (⟨i.val - β.blockStart t.val, by omega⟩ : Fin (β.parts[t.val] - 1)) ∈
          restrictBlock β T t := by
        simp only [restrictBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨β.blockStart t.val + (i.val - β.blockStart t.val), by
            have := β.blockEnd_le_n t.val; omega⟩ : Fin (n - 1)) = i := Fin.ext (by dsimp only; omega)
        rwa [heq]
      rw [hall t] at hmem
      exact Finset.notMem_empty _ hmem
    · intro hsub t
      ext j
      simp only [restrictBlock, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hmem
      have hbe := β.blockEnd_eq_add t.isLt
      have hnot : (⟨β.blockStart t.val + j.val, by have := β.blockEnd_le_n t.val; omega⟩ : Fin (n - 1)) ∉
          β.cset := (β.not_mem_cset_iff_in_block _).mpr ⟨t, by dsimp only; omega, by dsimp only; omega⟩
      exact hnot (hsub hmem)
  by_cases hsub : T ⊆ β.cset
  · rw [ite_eq_left hsub]
    have hall := hall_iff.mpr hsub
    simp [hall]
  · rw [ite_eq_right hsub]
    have hex : ∃ t : Fin β.parts.length, restrictBlock β T t ≠ ∅ := by
      by_contra h
      push Not at h
      exact hsub (hall_iff.mp h)
    obtain ⟨t0, ht0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ t0) (ite_eq_right ht0)

/-! ## Power-Sum Symmetric Functions `p_λ`, Refinement Identity `p_λ = ∑ Ψ_α`, and Spanning of `Sym_n` -/

/-- Power-sum symmetric function `p_m = ∑_{i ∈ ℕ} x_i^m` in `MvPowerSeries ℕ R`. -/
def pPow (R : Type*) [CommRing R] (m : ℕ) : MvPowerSeries ℕ R :=
  open Classical in
  fun e => if ∃ i : ℕ, e = Finsupp.single i m then 1 else 0

/-- Power-sum symmetric function `p_λ = ∏_{i=1}^{ℓ(λ)} p_{λ_i}` using actual `MvPowerSeries` multiplication. -/
def p_basis (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) : MvPowerSeries ℕ R :=
  ∏ i : Fin lam.toComp.parts.length, pPow R (lam.toComp.parts[i.val]'(lam.toComp.part_idx_lt i))

/-- Monomial symmetric function `m_λ = ∑_{λ(β) = λ} M_β`. -/
def m_basis (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) : MvPowerSeries ℕ R :=
  ∑ β ∈ Finset.univ.filter (fun β : Composition n => β.toPartition = lam), M_basis R β

/-- Combinatorial coefficient `C(λ, e)`: number of assignments `f : Fin k → e.support` with
`∑ i, Finsupp.single (f i) λ_i = e`. -/
def assignCount {k : ℕ} (parts : Fin k → ℕ) (e : ℕ →₀ ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin k → e.support =>
    ∑ i : Fin k, Finsupp.single (f i).val (parts i) = e)).card

lemma coeff_p_basis {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n) (e : ℕ →₀ ℕ) :
    MvPowerSeries.coeff e (p_basis R lam) =
      (assignCount (fun i : Fin lam.toComp.parts.length => lam.toComp.parts[i.val]) e : R) := by
  classical
  unfold p_basis
  rw [MvPowerSeries.coeff_prod]
  set parts : Fin lam.toComp.parts.length → ℕ := fun i => lam.toComp.parts[i.val]
  have hparts_pos : ∀ i, 0 < parts i := fun i => lam.toComp.pos _ (List.getElem_mem i.isLt)
  have hprod_val : ∀ l : Fin lam.toComp.parts.length → (ℕ →₀ ℕ),
      (∏ i : Fin lam.toComp.parts.length, MvPowerSeries.coeff (l i) (pPow R (parts i))) =
      if ∀ i, ∃ c : ℕ, l i = Finsupp.single c (parts i) then 1 else 0 := by
    intro l
    by_cases h : ∀ i, ∃ c : ℕ, l i = Finsupp.single c (parts i)
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i _ => by
        show (if ∃ c : ℕ, l i = Finsupp.single c (parts i) then (1 : R) else 0) = 1
        rw [ite_eq_left (h i)]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i0, hi0⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by
        show (if ∃ c : ℕ, l i0 = Finsupp.single c (parts i0) then (1 : R) else 0) = 0
        rw [ite_eq_right (not_exists.mpr hi0)])
  dsimp only [parts] at hprod_val
  simp only [hprod_val]
  rw [Finset.sum_boole]
  congr 1
  unfold assignCount
  symm
  have heqF : ∀ (g : Fin lam.toComp.parts.length → (ℕ →₀ ℕ)) (i : Fin lam.toComp.parts.length),
      Finsupp.equivFunOnFinite.symm g i = g i := fun _ _ => rfl
  refine Finset.card_bij
    (fun f _ => Finsupp.equivFunOnFinite.symm (fun i => Finsupp.single (f i).val (parts i))) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, heqF]
    exact ⟨⟨hf, fun i _ => Finset.mem_univ i⟩, fun i => ⟨(f i).val, rfl⟩⟩
  · intro f1 _ f2 _ heq
    funext i
    have hi : Finsupp.single (f1 i).val (parts i) = Finsupp.single (f2 i).val (parts i) := by
      simpa [heqF] using congrArg (fun g : Fin lam.toComp.parts.length →₀ (ℕ →₀ ℕ) => g i) heq
    have h1 := congrArg (fun g : ℕ →₀ ℕ => g (f1 i).val) hi
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_cases hfeq : (f2 i).val = (f1 i).val
    · exact Subtype.ext hfeq.symm
    · rw [ite_eq_right hfeq] at h1
      exact absurd h1 (Nat.ne_of_gt (hparts_pos i))
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    obtain ⟨⟨hsum, _⟩, hex⟩ := hl
    let f : Fin lam.toComp.parts.length → e.support := fun i =>
      ⟨Classical.choose (hex i), by
        rw [Finsupp.mem_support_iff, ← hsum, Finsupp.finsetSum_apply]
        set c := Classical.choose (hex i)
        have hi_eq : l i = Finsupp.single c (parts i) := Classical.choose_spec (hex i)
        have hpos_i : 0 < l i c := by
          rw [hi_eq, Finsupp.single_eq_same]; exact hparts_pos i
        have hle := Finset.single_le_sum (f := fun j => l j c)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩
    refine ⟨f, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.sum_congr rfl fun i _ => (Classical.choose_spec (hex i)).symm).trans hsum
    · ext i c
      rw [heqF]
      exact congrArg (fun g : ℕ →₀ ℕ => g c) (Classical.choose_spec (hex i)).symm

lemma p_basis_isSym {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n) :
    IsSym n (p_basis R lam) := by
  refine ⟨fun e hne => ?_, fun π e => ?_⟩
  · rw [coeff_p_basis]
    suffices h0 : assignCount (fun i : Fin lam.toComp.parts.length => lam.toComp.parts[i.val]) e = 0 by
      simp [h0]
    unfold assignCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hsum_e : (compOfMonomial e).sum = n := by
      rw [compOfMonomial_sum, ← hf, finsupp_sum_finsetSum_single,
          ← List.sum_ofFn, List.ofFn_getElem, lam.toComp.sum_eq]
    exact hne hsum_e
  · rw [coeff_p_basis, coeff_p_basis]
    congr 1
    unfold assignCount
    refine Finset.card_bij
      (fun f _ => fun i => ⟨π.symm (f i).val, by
        have hmem := (f i).2
        rw [Finsupp.mem_support_iff, Finsupp.mapDomain_equiv_apply] at hmem
        exact Finsupp.mem_support_iff.mpr hmem⟩) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hmap := congrArg (Finsupp.mapDomain.addMonoidHom (α := ℕ) (β := ℕ) (M := ℕ) π.symm) hf
      rw [map_sum] at hmap
      have hcancel : (e.mapDomain π).mapDomain π.symm = e := by
        ext x; rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
        simp
      change ∑ x, Finsupp.mapDomain π.symm (Finsupp.single (f x).val lam.toComp.parts[x.val]) =
        (e.mapDomain π).mapDomain π.symm at hmap
      rw [hcancel] at hmap
      simpa [Finsupp.mapDomain_single] using hmap
    · intro f1 _ f2 _ heq
      funext i
      have := congrArg Subtype.val (congrFun heq i)
      exact Subtype.ext (π.symm.injective this)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      let f : Fin lam.toComp.parts.length → (e.mapDomain π).support := fun i =>
        ⟨π (g i).val, by
          rw [Finsupp.mem_support_iff, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
          exact Finsupp.mem_support_iff.mp (g i).2⟩
      refine ⟨f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmap := congrArg (Finsupp.mapDomain.addMonoidHom (α := ℕ) (β := ℕ) (M := ℕ) π) hg
        rw [map_sum] at hmap
        change ∑ x, Finsupp.mapDomain π (Finsupp.single (g x).val lam.toComp.parts[x.val]) =
          e.mapDomain π at hmap
        simpa [f, Finsupp.mapDomain_single] using hmap
      · funext i; exact Subtype.ext (by simp [f])

/-- The 5-line prefix-product permutation sum identity:
for any `k` positive numbers `a : Fin k → ℕ`,
`∑_{σ ∈ S_k} (∏_i a_i) / π(a_{σ(0)}, ..., a_{σ(k-1)}) = 1`. -/
lemma sum_inv_piList_perm : ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) →
    ∑ σ : Equiv.Perm (Fin k),
      ((∏ i : Fin k, (a i : ℚ)) / (piList (List.ofFn (fun i => a (σ i))) : ℚ)) = 1 := by
  intro k
  induction k with
  | zero =>
    intro a _
    simp [piList, piListAcc]
  | succ k ih =>
    intro a ha
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (k + 1)) => σ (Fin.last k))
      (fun _ _ => Finset.mem_univ _)]
    set A : ℕ := ∑ i : Fin (k + 1), a i
    have hA_pos : 0 < A := by
      have h0 : 0 < a 0 := ha 0
      have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      omega
    have hfiber : ∀ u : Fin (k + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => σ (Fin.last k) = u),
          ((∏ i : Fin (k + 1), (a i : ℚ)) / (piList (List.ofFn (fun i => a (σ i))) : ℚ)) =
        (a u : ℚ) / (A : ℚ) := by
      intro u
      let a' : Fin k → ℕ := fun j => a (u.succAbove j)
      have ha' : ∀ j, 0 < a' j := fun j => ha _
      let liftTo (τ : Equiv.Perm (Fin k)) (i : Fin (k + 1)) : Fin (k + 1) :=
        if hi : i.val < k then u.succAbove (τ ⟨i.val, hi⟩) else u
      let liftInv (τ : Equiv.Perm (Fin k)) (y : Fin (k + 1)) : Fin (k + 1) :=
        if hy : y = u then Fin.last k
        else
          let j : Fin k := ⟨if y.val < u.val then y.val else y.val - 1, by
            have hne : y.val ≠ u.val := fun h => hy (Fin.ext h)
            have := y.isLt; have := u.isLt; split_ifs <;> omega⟩
          (τ.symm j).castSucc
      let liftPerm (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
        { toFun := liftTo τ
          invFun := liftInv τ
          left_inv := fun i => by
            by_cases hi : i.val < k
            · have h1 : liftTo τ i = u.succAbove (τ ⟨i.val, hi⟩) := by simp [liftTo, hi]
              rw [h1]
              have hne := Fin.succAbove_ne u (τ ⟨i.val, hi⟩)
              simp only [liftInv, dite_eq_right hne]
              set r := τ ⟨i.val, hi⟩
              have hr_val : (⟨if (u.succAbove r).val < u.val then (u.succAbove r).val
                  else (u.succAbove r).val - 1, by
                    have hne' := Fin.val_ne_of_ne (Fin.succAbove_ne u r)
                    have := (u.succAbove r).isLt; have := u.isLt; split_ifs <;> omega⟩ : Fin k) = r := by
                ext; dsimp only [Fin.succAbove]
                split_ifs with h1 h2 h2
                · rfl
                · exfalso; simp [Fin.lt_def] at h1 h2; omega
                · exfalso; simp [Fin.lt_def] at h1 h2; omega
                · simp
              rw [hr_val, Equiv.symm_apply_apply]
              exact Fin.ext rfl
            · have h1 : liftTo τ i = u := by simp [liftTo, hi]
              rw [h1]
              simp only [liftInv, dite_eq_left rfl]
              ext; have := i.isLt; simp [Fin.last]; omega
          right_inv := fun y => by
            by_cases hy : y = u
            · subst hy; simp [liftInv, liftTo, Fin.last]
            · simp only [liftInv, dite_eq_right hy, liftTo, Fin.val_castSucc, Fin.isLt, dite_true]
              set j : Fin k := ⟨if y.val < u.val then y.val else y.val - 1, by
                have hne : y.val ≠ u.val := fun h => hy (Fin.ext h)
                have := y.isLt; have := u.isLt; split_ifs <;> omega⟩
              have hfin : (⟨(τ.symm j).val, (τ.symm j).isLt⟩ : Fin k) = τ.symm j := Fin.ext rfl
              rw [hfin, Equiv.apply_symm_apply]
              ext
              have hne : y.val ≠ u.val := fun h => hy (Fin.ext h)
              by_cases hlt : y.val < u.val
              · have hjv : j.val = y.val := by simp [j, hlt]
                rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hjv, hlt]), Fin.val_castSucc, hjv]
              · have hjv : j.val = y.val - 1 := by simp [j, hlt]
                rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hjv]; omega), Fin.val_succ, hjv]
                omega }
      have hbij :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => σ (Fin.last k) = u),
            ((∏ i : Fin (k + 1), (a i : ℚ)) / (piList (List.ofFn (fun i => a (σ i))) : ℚ)) =
          ∑ τ : Equiv.Perm (Fin k),
            ((∏ i : Fin (k + 1), (a i : ℚ)) / (piList (List.ofFn (fun i => a (liftPerm τ i))) : ℚ)) := by
        symm
        refine Finset.sum_bij (fun τ _ => liftPerm τ) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro τ _
          simp [liftPerm, liftTo, Fin.last]
        · intro τ1 _ τ2 _ heq
          ext j
          have := congrArg (fun f : Equiv.Perm (Fin (k + 1)) => f j.castSucc) heq
          simp only [liftPerm, Equiv.coe_fn_mk, liftTo, Fin.val_castSucc, j.isLt, dite_true] at this
          exact congrArg Fin.val (Fin.succAbove_right_injective this)
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          have hne_u : ∀ j : Fin k, σ j.castSucc ≠ u := fun j heq => by
            have := σ.injective (heq.trans hσ.symm)
            have := congrArg Fin.val this
            simp [Fin.last] at this; omega
          let toK : Fin k → Fin k := fun j =>
            ⟨if (σ j.castSucc).val < u.val then (σ j.castSucc).val else (σ j.castSucc).val - 1, by
              have hne := Fin.val_ne_of_ne (hne_u j)
              have := (σ j.castSucc).isLt; have := u.isLt; split_ifs <;> omega⟩
          let invK : Fin k → Fin k := fun j =>
            ⟨(σ.symm (u.succAbove j)).val, by
              have hne : σ.symm (u.succAbove j) ≠ Fin.last k := fun heq => by
                have := congrArg σ heq
                rw [Equiv.apply_symm_apply, hσ] at this
                exact Fin.succAbove_ne u j this
              have := (σ.symm (u.succAbove j)).isLt
              have hnv : (σ.symm (u.succAbove j)).val ≠ k := fun h => hne (Fin.ext h)
              omega⟩
          have hsucc_toK : ∀ j : Fin k, u.succAbove (toK j) = σ j.castSucc := fun j => by
            ext
            have hne := Fin.val_ne_of_ne (hne_u j)
            by_cases hlt : (σ j.castSucc).val < u.val
            · have hv : (toK j).val = (σ j.castSucc).val := by simp [toK, hlt]
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hv, hlt]), Fin.val_castSucc, hv]
            · have hv : (toK j).val = (σ j.castSucc).val - 1 := by simp [toK, hlt]
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hv]; omega), Fin.val_succ, hv]
              omega
          let τ : Equiv.Perm (Fin k) :=
            { toFun := toK
              invFun := invK
              left_inv := fun j => by
                ext; dsimp only [invK]
                rw [hsucc_toK, Equiv.symm_apply_apply]; rfl
              right_inv := fun j => by
                apply Fin.succAbove_right_injective (p := u)
                rw [hsucc_toK]
                have : (invK j).castSucc = σ.symm (u.succAbove j) := Fin.ext rfl
                rw [this, Equiv.apply_symm_apply] }
          refine ⟨τ, Finset.mem_univ _, ?_⟩
          ext i
          dsimp only [liftPerm, Equiv.coe_fn_mk, liftTo]
          by_cases hi : i.val < k
          · rw [dite_eq_left hi]
            exact congrArg Fin.val (hsucc_toK ⟨i.val, hi⟩)
          · rw [dite_eq_right hi]
            have hi_eq : i = Fin.last k := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
            rw [hi_eq, hσ]
      rw [hbij]
      have hprod_a : ∏ i : Fin (k + 1), (a i : ℚ) = (a u : ℚ) * ∏ j : Fin k, (a' j : ℚ) := by
        rw [Fin.prod_univ_succAbove _ u]
      have hsum_a : (∑ j : Fin k, a' j) + a u = A := by
        have := Fin.sum_univ_succAbove a u
        dsimp only [A, a']
        omega
      have hterm : ∀ τ : Equiv.Perm (Fin k),
          ((∏ i : Fin (k + 1), (a i : ℚ)) / (piList (List.ofFn (fun i => a (liftPerm τ i))) : ℚ)) =
          ((a u : ℚ) / (A : ℚ)) *
            ((∏ j : Fin k, (a' j : ℚ)) / (piList (List.ofFn (fun j => a' (τ j))) : ℚ)) := by
        intro τ
        have hlist : List.ofFn (fun i : Fin (k + 1) => a (liftPerm τ i)) =
            List.ofFn (fun j : Fin k => a' (τ j)) ++ [a u] := by
          refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
          simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi2
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [hik])]
            simp only [List.getElem_ofFn, liftPerm, Equiv.coe_fn_mk, liftTo, a', hik, dite_true]
          · have hieq : i = k := by omega
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_ofFn, List.length_ofFn, hieq, Nat.sub_self,
              List.getElem_singleton, liftPerm, Equiv.coe_fn_mk, liftTo, lt_irrefl, dite_false]
        have hsum_τ : (List.ofFn (fun j : Fin k => a' (τ j))).sum = ∑ j : Fin k, a' j := by
          rw [List.sum_ofFn]
          exact Equiv.sum_comp τ a'
        rw [hlist, piList_append_singleton, hsum_τ, hsum_a, hprod_a, Nat.cast_mul]
        ring
      simp only [hterm, ← Finset.mul_sum, ih a' ha', mul_one]
    simp only [hfiber]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    have hsum_cast : (∑ u : Fin (k + 1), (a u : ℚ)) = (A : ℚ) := by
      dsimp only [A]; rw [Nat.cast_sum]
    rw [hsum_cast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA_pos))]

/-- Cardinality of the fiber `{σ : Equiv.Perm (Fin l1.length) | List.ofFn (l1 ∘ σ) = l2}`
equals `∏ x ∈ l1.toFinset, (l1.count x).factorial` whenever `l1.Perm l2`. -/
lemma card_perm_of_list_perm (l1 l2 : List ℕ) (hperm : l1.Perm l2) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin l1.length) =>
      List.ofFn (fun i : Fin l1.length => l1[(σ i).val]) = l2)).card =
    ∏ x ∈ l1.toFinset, (l1.count x).factorial := by
  have h1 : ∃ σ0 : Equiv.Perm (Fin l1.length), List.ofFn (fun i => l1[(σ0 i).val]) = l2 := by
    have hlen : l1.length = l2.length := hperm.length_eq
    have hp : (l1.map id).Perm (l2.map id) := by simpa using hperm
    obtain ⟨e, he⟩ := list_map_perm_exists_equiv l1 l2 id id hp
    let σ0 : Equiv.Perm (Fin l1.length) := (finCongr hlen).trans e.symm
    refine ⟨σ0, List.ext_getElem (by simp [hlen]) (fun i hi1 hi2 => ?_)⟩
    simp only [List.getElem_ofFn, σ0, Equiv.trans_apply, finCongr_apply]
    have h' := he (e.symm ⟨i, hi2⟩)
    simpa using h'
  obtain ⟨σ0, hσ0⟩ := h1
  have hstab :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin l1.length) =>
        List.ofFn (fun i : Fin l1.length => l1[(σ i).val]) = l2)).card =
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin l1.length) =>
        ∀ i : Fin l1.length, l1[(τ i).val] = l1[i.val])).card := by
    refine Finset.card_bij (fun σ _ => σ * σ0.symm) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro i
      have h1' := congrArg (fun l => l[(σ0.symm i).val]?) (hσ.trans hσ0.symm)
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
          Option.some.injEq, List.getElem_ofFn, List.getElem_ofFn] at h1'
      simpa [Equiv.Perm.mul_apply] using h1'
    · intro a _ b _ hab; exact mul_right_cancel hab
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨τ * σ0, ?_, mul_inv_cancel_right τ σ0⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hσ0]
      refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
      simp only [List.getElem_ofFn, Equiv.Perm.mul_apply]
      exact hτ (σ0 ⟨i, by simpa using hi1⟩)
  rw [hstab]
  let Fiber (x : ℕ) := { i : Fin l1.length // l1[i.val] = x }
  have hcard_fiber : ∀ x : ℕ, Fintype.card (Fiber x) = l1.count x := by
    intro x
    rw [Fintype.card_subtype]
    have h1' : (Finset.univ.filter (fun i : Fin l1.length => l1[i.val] = x)).card =
        ((List.finRange l1.length).filter (fun i => decide (l1[i.val] = x))).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    rw [h1', ← List.countP_eq_length_filter, List.count_eq_countP]
    have hmap : l1 = (List.finRange l1.length).map (fun i => l1[i.val]) := by
      refine List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)
    conv_rhs => rw [hmap, List.countP_map]
    rfl
  let equivPi :
      { τ : Equiv.Perm (Fin l1.length) // ∀ i : Fin l1.length, l1[(τ i).val] = l1[i.val] } ≃
      (∀ x : l1.toFinset, Equiv.Perm (Fiber x.1)) :=
    { toFun := fun ⟨τ, hτ⟩ x =>
        { toFun := fun ⟨i, hi⟩ => ⟨τ i, (hτ i).trans hi⟩
          invFun := fun ⟨i, hi⟩ => ⟨τ.symm i, by
            have h1' := hτ (τ.symm i)
            have hval : (τ (τ.symm i)).val = i.val := congrArg Fin.val (Equiv.apply_symm_apply τ i)
            simp only [hval] at h1'
            exact h1'.symm.trans hi⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (Equiv.symm_apply_apply τ i)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (Equiv.apply_symm_apply τ i) }
      invFun := fun g =>
        ⟨{ toFun := fun i => (g ⟨l1[i.val], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩ ⟨i, rfl⟩).1
           invFun := fun i => ((g ⟨l1[i.val], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩).symm ⟨i, rfl⟩).1
           left_inv := fun i => by
             set x : l1.toFinset := ⟨l1[i.val], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩
             set j := g x ⟨i, rfl⟩
             have hj : l1[j.1.val] = x.1 := j.2
             have hx_eq : (⟨l1[j.1.val], List.mem_toFinset.mpr (List.getElem_mem j.1.isLt)⟩ : l1.toFinset) = x :=
               Subtype.ext hj
             dsimp only
             have hcast : ∀ (y : l1.toFinset) (_ : y = x) (h : l1[j.1.val] = y.1),
                 ((g y).symm ⟨j.1, h⟩).1 = ((g x).symm j).1 := by
               rintro _ rfl h; rfl
             rw [hcast _ hx_eq rfl]
             exact congrArg Subtype.val ((g x).symm_apply_apply ⟨i, rfl⟩)
           right_inv := fun i => by
             set x : l1.toFinset := ⟨l1[i.val], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩
             set j := (g x).symm ⟨i, rfl⟩
             have hj : l1[j.1.val] = x.1 := j.2
             have hx_eq : (⟨l1[j.1.val], List.mem_toFinset.mpr (List.getElem_mem j.1.isLt)⟩ : l1.toFinset) = x :=
               Subtype.ext hj
             dsimp only
             have hcast : ∀ (y : l1.toFinset) (_ : y = x) (h : l1[j.1.val] = y.1),
                 (g y ⟨j.1, h⟩).1 = (g x j).1 := by
               rintro _ rfl h; rfl
             rw [hcast _ hx_eq rfl]
             exact congrArg Subtype.val ((g x).apply_symm_apply ⟨i, rfl⟩) },
         fun i => (g ⟨l1[i.val], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩ ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ => by apply Subtype.ext; ext i; rfl
      right_inv := fun g => by
        funext x; ext ⟨i, hi⟩
        dsimp only
        have hx_eq : (⟨l1[i.val], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩ : l1.toFinset) = x :=
          Subtype.ext hi
        have hcast : ∀ (y : l1.toFinset) (_ : y = x) (h : l1[i.val] = y.1),
            (g y ⟨i, h⟩).1.val = (g x ⟨i, hi⟩).1.val := by
          rintro _ rfl h; rfl
        exact hcast _ hx_eq rfl }
  have hcard_eq :
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin l1.length) =>
        ∀ i : Fin l1.length, l1[(τ i).val] = l1[i.val])).card =
      Fintype.card (∀ x : l1.toFinset, Equiv.Perm (Fiber x.1)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr equivPi
  rw [hcard_eq, Fintype.card_pi]
  simp only [Fintype.card_perm, hcard_fiber]
  exact Finset.prod_coe_sort l1.toFinset (fun x => (l1.count x).factorial)

lemma zList_eq_mul_prod (l : List ℕ) :
    Composition.zList l = (∏ x ∈ l.toFinset, (l.count x).factorial) * l.prod := by
  unfold Composition.zList
  rw [Finset.prod_mul_distrib]
  congr 1
  induction l with
  | nil => simp
  | cons a rest ih =>
    by_cases ha : a ∈ rest
    · have hfs : (a :: rest).toFinset = rest.toFinset := by
        ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun h => h.elim (fun heq => heq ▸ ha) id, Or.inr⟩
      rw [hfs, List.prod_cons, ← ih]
      have h1 := Finset.mul_prod_erase rest.toFinset (fun x => x ^ ((a :: rest).count x))
        (List.mem_toFinset.mpr ha)
      have h2 := Finset.mul_prod_erase rest.toFinset (fun x => x ^ (rest.count x))
        (List.mem_toFinset.mpr ha)
      have herase : ∏ x ∈ rest.toFinset.erase a, x ^ ((a :: rest).count x) =
          ∏ x ∈ rest.toFinset.erase a, x ^ (rest.count x) := by
        apply Finset.prod_congr rfl
        intro x hx
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        rw [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm]; simp
      rw [← h1, ← h2, herase, List.count_cons_self, pow_succ]
      ring
    · have hnot : a ∉ rest.toFinset := by simp [ha]
      rw [List.toFinset_cons, Finset.prod_insert hnot, List.prod_cons, ← ih]
      have hcnt : (a :: rest).count a = 1 := by
        rw [List.count_cons_self, List.count_eq_zero.mpr ha]
      have herase : ∏ x ∈ rest.toFinset, x ^ ((a :: rest).count x) =
          ∏ x ∈ rest.toFinset, x ^ (rest.count x) := by
        apply Finset.prod_congr rfl
        intro x hx
        have hne : x ≠ a := fun h => ha (h ▸ List.mem_toFinset.mp hx)
        rw [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm]; simp
      rw [hcnt, pow_one, herase]

/-- **Equation (2.3) (Power-sum refinement identity)**:
`p_λ = ∑_{λ(α) = λ} Ψ_α`, proved completely from first principles. -/
theorem p_eq_sum_Psi (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (lam : Partition n) :
    p_basis R lam =
      ∑ α ∈ Finset.univ.filter (fun α : Composition n => α.toPartition = lam), Psi_basis R α := by
  have hp_q : IsQSym n (p_basis R lam) := (p_basis_isSym lam).toQSym
  have hR_q : IsQSym n (∑ α ∈ Finset.univ.filter (fun α : Composition n => α.toPartition = lam),
      Psi_basis R α) := by
    refine ⟨fun e hne => ?_, fun e1 e2 heq => ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun α _ => (Psi_basis_isQSym α).1 e hne
    · rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun α _ => (Psi_basis_isQSym α).2 e1 e2 heq
  rw [qsym_eq_sum_M hp_q, qsym_eq_sum_M hR_q, sum_M_ext_iff]
  intro β
  rw [coeff_p_basis, map_sum]
  simp only [coeff_canonMonomial_Psi_basis]
  rw [← Finset.sum_filter (p := fun α : Composition n => β.cset ⊆ α.cset)]
  have hcast :
      (assignCount (fun i : Fin lam.toComp.parts.length => lam.toComp.parts[i.val])
        (canonMonomial β) : R) =
      algebraMap ℚ R
        ((assignCount (fun i : Fin lam.toComp.parts.length => lam.toComp.parts[i.val])
          (canonMonomial β) : ℕ) : ℚ) := by
    simp
  rw [hcast, ← map_sum]
  congr 1
  set k := lam.toComp.parts.length
  set l := lam.toComp.parts
  set multFact : ℕ := ∏ x ∈ l.toFinset, (l.count x).factorial
  have hz_eq : ∀ α : Composition n, α.toPartition = lam →
      α.zComp = multFact * l.prod := by
    intro α hα
    have hperm : α.parts.Perm l := by
      have h1 : α.lambdaOf = lam.toComp := congrArg Partition.toComp hα
      have h2 := α.lambdaOf_perm
      rw [h1] at h2; exact h2.symm
    rw [Composition.zComp, Composition.zList_perm hperm, zList_eq_mul_prod]
  let compOfPerm (σ : Equiv.Perm (Fin k)) : Composition n :=
    { parts := List.ofFn (fun i : Fin k => l[(σ i).val])
      pos := fun x hx => by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
        exact lam.toComp.pos _ (List.getElem_mem (σ i).isLt)
      sum_eq := by
        rw [List.sum_ofFn, Equiv.sum_comp σ (fun i : Fin k => l[i.val]),
            ← List.sum_ofFn, List.ofFn_getElem, lam.toComp.sum_eq] }
  have hcomp_perm : ∀ σ : Equiv.Perm (Fin k), (compOfPerm σ).parts.Perm l := by
    intro σ
    rw [List.perm_iff_count]
    intro x
    have h1 : (List.ofFn (fun i : Fin k => l[(σ i).val])).count x =
        (Finset.univ.filter (fun i : Fin k => l[(σ i).val] = x)).card := by
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      have h2 : (List.ofFn (fun i : Fin k => l[(σ i).val])).filter (fun a => a == x) =
          ((List.finRange k).filter (fun i => l[(σ i).val] == x)).map (fun i => l[(σ i).val]) := by
        rw [List.ofFn_eq_map, List.filter_map]; rfl
      rw [h2, List.length_map,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    have h2 : l.count x = (Finset.univ.filter (fun i : Fin k => l[i.val] = x)).card := by
      have hl : l = List.ofFn (fun i : Fin k => l[i.val]) := (List.ofFn_getElem (xs := l)).symm
      conv_lhs => rw [hl]
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      have h3 : (List.ofFn (fun i : Fin k => l[i.val])).filter (fun a => a == x) =
          ((List.finRange k).filter (fun i => l[i.val] == x)).map (fun i => l[i.val]) := by
        rw [List.ofFn_eq_map, List.filter_map]; rfl
      rw [h3, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    rw [h1, h2]
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro a _ b _ h; exact σ.injective h
    · intro j hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
  have hcomp_part : ∀ σ : Equiv.Perm (Fin k), (compOfPerm σ).toPartition = lam := by
    intro σ
    apply Partition.ext
    have h1 := Composition.lambdaOf_eq_of_perm (hcomp_perm σ)
    have h2 : lam.toComp.lambdaOf = lam.toComp :=
      Composition.ext (List.Perm.eq_of_pairwise' lam.toComp.lambdaOf_sorted lam.sorted lam.toComp.lambdaOf_perm)
    exact h1.trans h2
  have hrhs_perm :
      ∑ α ∈ (Finset.univ.filter (fun α : Composition n => α.toPartition = lam)).filter
          (fun α => β.cset ⊆ α.cset),
        (α.zComp : ℚ) / (piCoarsen α β : ℚ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => β.cset ⊆ (compOfPerm σ).cset),
        (l.prod : ℚ) / (piCoarsen (compOfPerm σ) β : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := compOfPerm)
      (t := (Finset.univ.filter (fun α : Composition n => α.toPartition = lam)).filter
        (fun α => β.cset ⊆ α.cset))
      (fun σ hσ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact ⟨hcomp_part σ, hσ⟩)]
    apply Finset.sum_congr rfl
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    have hperm_lα : l.Perm α.parts := by
      have h1 : α.lambdaOf = lam.toComp := congrArg Partition.toComp hα.1
      have h2 := α.lambdaOf_perm
      rw [h1] at h2; exact h2
    have hfib :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => β.cset ⊆ (compOfPerm σ).cset)).filter
          (fun σ => compOfPerm σ = α) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
          List.ofFn (fun i : Fin k => l[(σ i).val]) = α.parts) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · intro hparts
        have hcomp_eq : compOfPerm σ = α := Composition.ext hparts
        exact ⟨hcomp_eq.symm ▸ hα.2, hcomp_eq⟩
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
    rw [hfib, Finset.sum_const, card_perm_of_list_perm l α.parts hperm_lα, nsmul_eq_mul]
    rw [hz_eq α hα.1, Nat.cast_mul]
    ring
  rw [hrhs_perm]
  set validF := Finset.univ.filter (fun f : Fin k → (canonMonomial β).support =>
    ∑ i : Fin k, Finsupp.single (f i).val l[i.val] = canonMonomial β)
  let fiberSet (f : Fin k → (canonMonomial β).support) (t : Fin β.parts.length) : Finset (Fin k) :=
    Finset.univ.filter (fun i : Fin k => (f i).val = t.val)
  have hfiber_sum : ∀ f ∈ validF, ∀ t : Fin β.parts.length,
      ∑ i ∈ fiberSet f t, l[i.val] = β.parts[t.val] := by
    intro f hf t
    have hsum := congrArg (fun g : ℕ →₀ ℕ => g t.val) (Finset.mem_filter.mp hf).2
    rw [canonMonomial_apply, dite_eq_left t.isLt, Finsupp.finsetSum_apply] at hsum
    rw [← hsum]
    simp only [Finsupp.single_apply, fiberSet]
    rw [Finset.sum_filter]
  have hfiber_card_sum : ∀ f : Fin k → (canonMonomial β).support,
      ∑ t : Fin β.parts.length, (fiberSet f t).card = k := by
    intro f
    have hcard_eq := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin β.parts.length)))
      (f := fun i => (⟨(f i).val, Finset.mem_range.mp (canonMonomial_support β ▸ (f i).2)⟩ :
        Fin β.parts.length))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hcard_eq
    refine (Finset.sum_congr rfl fun t _ => ?_).trans hcard_eq.symm
    congr 1
  let blockOfPos (σ : Equiv.Perm (Fin k)) (j : Fin k) : Fin β.parts.length :=
    Classical.choose (β.exists_unique_block (lt_of_lt_of_le
      ((compOfPerm σ).blockStart_lt_blockEnd (by simp [compOfPerm]))
      ((compOfPerm σ).blockEnd_le_n j.val)))
  have hblockOfPos_spec : ∀ (σ : Equiv.Perm (Fin k)) (j : Fin k),
      β.blockStart (blockOfPos σ j).val ≤ (compOfPerm σ).blockStart j.val ∧
      (compOfPerm σ).blockStart j.val < β.blockEnd (blockOfPos σ j).val :=
    fun σ j => (Classical.choose_spec (β.exists_unique_block (lt_of_lt_of_le
      ((compOfPerm σ).blockStart_lt_blockEnd (by simp [compOfPerm]))
      ((compOfPerm σ).blockEnd_le_n j.val)))).1
  have hblockOfPos_end : ∀ (σ : Equiv.Perm (Fin k)), β.cset ⊆ (compOfPerm σ).cset → ∀ j : Fin k,
      (compOfPerm σ).blockEnd j.val ≤ β.blockEnd (blockOfPos σ j).val := by
    intro σ hsub j
    have hsp := hblockOfPos_spec σ j
    by_contra hgt
    have hlt_n : β.blockEnd (blockOfPos σ j).val < n :=
      lt_of_lt_of_le (lt_of_not_ge hgt) ((compOfPerm σ).blockEnd_le_n j.val)
    have hpos : 0 < β.blockEnd (blockOfPos σ j).val := by omega
    let cut : Fin (n - 1) := ⟨β.blockEnd (blockOfPos σ j).val - 1, by omega⟩
    have hcut_in : cut ∈ (compOfPerm σ).cset :=
      hsub ((β.mem_cset_iff cut).mpr ⟨blockOfPos σ j, by dsimp [cut]; omega⟩)
    obtain ⟨u, hu⟩ := ((compOfPerm σ).mem_cset_iff cut).mp hcut_in
    have hu_val : (compOfPerm σ).blockEnd u.val = β.blockEnd (blockOfPos σ j).val := by
      dsimp [cut] at hu; omega
    rcases lt_trichotomy u.val j.val with hlt | heq | hgt'
    · have hle := (compOfPerm σ).blockStart_mono (Nat.succ_le_of_lt hlt)
      rw [Composition.blockStart_succ] at hle; omega
    · rw [heq] at hu_val; omega
    · have hle := (compOfPerm σ).blockStart_mono (show j.val + 1 ≤ u.val by omega)
      have hlt2 := (compOfPerm σ).blockStart_lt_blockEnd u.isLt
      rw [Composition.blockStart_succ] at hle; omega
  let assignOf (σ : Equiv.Perm (Fin k)) : Fin k → (canonMonomial β).support :=
    fun i => ⟨(blockOfPos σ (σ.symm i)).val, by
      rw [canonMonomial_support, Finset.mem_range]; exact (blockOfPos σ (σ.symm i)).isLt⟩
  have hassign_mem : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => β.cset ⊆ (compOfPerm σ).cset),
      assignOf σ ∈ validF := by
    intro σ hσ_mem
    have hsub : β.cset ⊆ (compOfPerm σ).cset := (Finset.mem_filter.mp hσ_mem).2
    simp only [validF, Finset.mem_filter, Finset.mem_univ, true_and]
    ext c
    rw [Finsupp.finsetSum_apply, canonMonomial_apply]
    by_cases hc : c < β.parts.length
    · rw [dite_eq_left hc]
      have hsub_sum := refinement_subComp_sum hsub ⟨c, hc⟩
      rw [← hsub_sum]
      unfold subCompParts
      have hlen_c : (compOfPerm σ).parts.length = k := by simp [compOfPerm]
      have hsum_list : ∀ (P : Fin (compOfPerm σ).parts.length → Bool),
          (((List.finRange (compOfPerm σ).parts.length).filter P).map
            (fun u => (compOfPerm σ).parts[u.val])).sum =
          ∑ u ∈ Finset.univ.filter (fun u : Fin (compOfPerm σ).parts.length => P u = true),
            (compOfPerm σ).parts[u.val] := by
        intro P
        rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
        congr 1; ext u; simp
      rw [hsum_list]
      simp only [Finsupp.single_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun i _ => ⟨(σ.symm i).val, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
        have hbt : blockOfPos σ (σ.symm i) = ⟨c, hc⟩ := Fin.ext hi
        have h1 := hblockOfPos_spec σ (σ.symm i)
        have h2 := hblockOfPos_end σ hsub (σ.symm i)
        rw [hbt] at h1 h2
        exact ⟨h1.1, h2⟩
      · intro a _ b _ hab
        exact σ.symm.injective (Fin.ext (Fin.mk.inj hab))
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu
        let j : Fin k := ⟨u.val, by omega⟩
        refine ⟨σ j, ?_, by ext; simp [j]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, assignOf, Equiv.symm_apply_apply]
        obtain ⟨_, _, huniq⟩ := β.exists_unique_block (lt_of_lt_of_le
          ((compOfPerm σ).blockStart_lt_blockEnd (by simp [compOfPerm]))
          ((compOfPerm σ).blockEnd_le_n j.val))
        have h1 := hblockOfPos_spec σ j
        have h2 : β.blockStart c ≤ (compOfPerm σ).blockStart j.val ∧
            (compOfPerm σ).blockStart j.val < β.blockEnd c :=
          ⟨hu.1, lt_of_lt_of_le ((compOfPerm σ).blockStart_lt_blockEnd
            (by simp [compOfPerm])) hu.2⟩
        have heq := (huniq (blockOfPos σ j) h1).trans (huniq ⟨c, hc⟩ h2).symm
        exact congrArg Fin.val heq
      · intro i _
        simp [compOfPerm]
    · rw [dite_eq_right hc]
      apply Finset.sum_eq_zero
      intro i _
      have hne : (assignOf σ i).val ≠ c := by
        have hlt := (blockOfPos σ (σ.symm i)).isLt
        dsimp only [assignOf]
        omega
      simp [hne]
  rw [← Finset.sum_fiberwise_of_maps_to (g := assignOf) (t := validF) hassign_mem]
  have hone_fiber : ∀ f ∈ validF,
      ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => β.cset ⊆ (compOfPerm σ).cset)).filter
          (fun σ => assignOf σ = f),
        (l.prod : ℚ) / (piCoarsen (compOfPerm σ) β : ℚ) = 1 := by
    intro f hf
    let m (t : Fin β.parts.length) : ℕ := (fiberSet f t).card
    let enum (t : Fin β.parts.length) : Fin (m t) ↪o Fin k := (fiberSet f t).orderEmbOfFin rfl
    let slotStart (t : ℕ) : ℕ := ((List.ofFn m).take t).sum
    have hslot_total : slotStart β.parts.length = k := by
      simp only [slotStart, List.take_of_length_le (by simp : (List.ofFn m).length ≤ β.parts.length),
        List.sum_ofFn]
      exact hfiber_card_sum f
    have hslot_add : ∀ t : Fin β.parts.length, slotStart (t.val + 1) = slotStart t.val + m t := by
      intro t
      simp only [slotStart, List.take_add_one, List.getElem?_eq_getElem (by simp : t.val < (List.ofFn m).length),
        Option.toList_some, List.sum_append, List.sum_singleton, List.getElem_ofFn]
    have hslot_mono : Monotone slotStart := by
      intro a b hab
      simp only [slotStart]
      have h1 : (List.ofFn m).take b = (List.ofFn m).take a ++ ((List.ofFn m).drop a).take (b - a) := by
        rw [← List.take_add, Nat.add_sub_cancel' hab]
      rw [h1, List.sum_append]; omega
    have hslot_uniq : ∀ j : Fin k, ∃! p : Σ t : Fin β.parts.length, Fin (m t),
        slotStart p.1.val + p.2.val = j.val := by
      intro j
      suffices hex : ∀ (L : List ℕ) (x : ℕ), x < L.sum →
          ∃ t : Fin L.length, (L.take t.val).sum ≤ x ∧ x < (L.take (t.val + 1)).sum by
        obtain ⟨t0, h1, h2⟩ := hex (List.ofFn m) j.val (by rw [List.sum_ofFn, hfiber_card_sum]; exact j.isLt)
        let t : Fin β.parts.length := ⟨t0.val, by simpa using t0.isLt⟩
        have ht1 : slotStart t.val ≤ j.val := h1
        have ht2 : j.val < slotStart t.val + m t := by rw [← hslot_add t]; exact h2
        refine ⟨⟨t, ⟨j.val - slotStart t.val, by omega⟩⟩, by dsimp only; omega, ?_⟩
        rintro ⟨t', r'⟩ hreq
        dsimp only at hreq
        have htt' : t' = t := by
          ext; by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle := hslot_mono (Nat.succ_le_of_lt hlt)
            rw [hslot_add t'] at hle; have := r'.isLt; omega
          · have hle := hslot_mono (Nat.succ_le_of_lt hgt)
            rw [hslot_add t] at hle; have := r'.isLt; omega
        subst htt'
        refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      intro L
      induction L with
      | nil => intro x hx; simp at hx
      | cons a rest ih =>
        intro x hx
        by_cases hxa : x < a
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, by simp [hxa]⟩
        · have hx' : x - a < rest.sum := by simp only [List.sum_cons] at hx; omega
          obtain ⟨t, ht1, ht2⟩ := ih (x - a) hx'
          refine ⟨⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩, ?_, ?_⟩
          · simp only [List.take_succ_cons, List.sum_cons]; omega
          · simp only [List.take_succ_cons, List.sum_cons]; omega
    let slotEquiv : (Σ t : Fin β.parts.length, Fin (m t)) ≃ Fin k :=
      Equiv.ofBijective
        (fun p => ⟨slotStart p.1.val + p.2.val, by
          have h1 := hslot_add p.1
          have h2 := hslot_mono (show p.1.val + 1 ≤ β.parts.length from p.1.isLt)
          rw [hslot_total] at h2
          have := p.2.isLt; omega⟩)
        ⟨fun p1 p2 heq => by
          have hval : slotStart p1.1.val + p1.2.val = slotStart p2.1.val + p2.2.val :=
            congrArg Fin.val heq
          obtain ⟨q, _, huniq⟩ := hslot_uniq ⟨slotStart p2.1.val + p2.2.val, by
            have h1 := hslot_add p2.1
            have h2 := hslot_mono (show p2.1.val + 1 ≤ β.parts.length from p2.1.isLt)
            rw [hslot_total] at h2; have := p2.2.isLt; omega⟩
          exact (huniq p1 hval).trans (huniq p2 rfl).symm,
         fun j => by
           obtain ⟨p, hp, _⟩ := hslot_uniq j
           exact ⟨p, Fin.ext hp⟩⟩
    let elemEquiv : (Σ t : Fin β.parts.length, Fin (m t)) ≃ Fin k :=
      Equiv.ofBijective (fun p => enum p.1 p.2)
        ⟨fun p1 p2 heq => by
          have hmem1 : enum p1.1 p1.2 ∈ fiberSet f p1.1 := Finset.orderEmbOfFin_mem _ rfl p1.2
          have hmem2 : enum p2.1 p2.2 ∈ fiberSet f p2.1 := Finset.orderEmbOfFin_mem _ rfl p2.2
          dsimp only at heq
          rw [heq] at hmem1
          have ht_eq : p1.1 = p2.1 := Fin.ext
            ((Finset.mem_filter.mp hmem1).2.symm.trans (Finset.mem_filter.mp hmem2).2)
          cases p1 with
          | mk t1 r1 =>
            cases p2 with
            | mk t2 r2 =>
              dsimp only at ht_eq heq
              subst ht_eq
              exact Sigma.ext rfl (heq_of_eq ((enum t1).injective heq))
         , fun i => by
           let t : Fin β.parts.length := ⟨(f i).val, Finset.mem_range.mp (canonMonomial_support β ▸ (f i).2)⟩
           have himem : i ∈ fiberSet f t := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
           have hrange : i ∈ Set.range (enum t) := by
             rw [Finset.range_orderEmbOfFin]; exact himem
           rcases hrange with ⟨r, hr⟩
           exact ⟨⟨t, r⟩, hr⟩⟩
    have hslotEquiv_val : ∀ p : Σ t : Fin β.parts.length, Fin (m t),
        (slotEquiv p).val = slotStart p.1.val + p.2.val := fun _ => rfl
    have helemEquiv_apply : ∀ p : Σ t : Fin β.parts.length, Fin (m t),
        elemEquiv p = enum p.1 p.2 := fun _ => rfl
    let permOfTuple (τ : ∀ t : Fin β.parts.length, Equiv.Perm (Fin (m t))) : Equiv.Perm (Fin k) :=
      slotEquiv.symm.trans ((Equiv.sigmaCongrRight τ).trans elemEquiv)
    have hpermOfTuple_apply : ∀ (τ : ∀ t, Equiv.Perm (Fin (m t))) (t : Fin β.parts.length)
        (r : Fin (m t)),
        permOfTuple τ (slotEquiv ⟨t, r⟩) = enum t (τ t r) := by
      intro τ t r
      simp only [permOfTuple, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
      exact helemEquiv_apply ⟨t, τ t r⟩
    have hpermOfTuple_blockStart : ∀ (τ : ∀ t, Equiv.Perm (Fin (m t))) (t : ℕ)
        (ht : t ≤ β.parts.length),
        (compOfPerm (permOfTuple τ)).blockStart (slotStart t) = β.blockStart t := by
      intro τ t
      induction t with
      | zero => intro _; simp [slotStart, Composition.blockStart]
      | succ t ih =>
        intro ht
        have hlt : t < β.parts.length := Nat.lt_of_succ_le ht
        let tFin : Fin β.parts.length := ⟨t, hlt⟩
        have htake : (compOfPerm (permOfTuple τ)).parts.take (slotStart (t + 1)) =
            (compOfPerm (permOfTuple τ)).parts.take (slotStart t) ++
            List.ofFn (fun r : Fin (m tFin) => l[(enum tFin (τ tFin r)).val]) := by
          have hadd : slotStart (t + 1) = slotStart t + m tFin := hslot_add tFin
          have hle_k : slotStart (t + 1) ≤ k := by
            have := hslot_mono ht; rwa [hslot_total] at this
          have hle_k0 : slotStart t ≤ k := by omega
          refine List.ext_getElem (by
            simp only [List.length_take, List.length_append, List.length_ofFn, compOfPerm,
              min_eq_left hle_k, min_eq_left hle_k0]; omega) (fun j hj1 hj2 => ?_)
          simp only [List.length_take, compOfPerm, List.length_ofFn, min_eq_left hle_k] at hj1
          by_cases hjt : j < slotStart t
          · rw [List.getElem_append_left (by simp only [List.length_take, List.length_ofFn, compOfPerm, min_eq_left hle_k0]; omega)]
            simp [compOfPerm]
          · rw [List.getElem_append_right (by simp only [List.length_take, List.length_ofFn, compOfPerm, min_eq_left hle_k0]; omega)]
            have hj_r : j - slotStart t < m tFin := by omega
            have hslot_eq : slotEquiv ⟨tFin, ⟨j - slotStart t, hj_r⟩⟩ = ⟨j, by omega⟩ := by
              ext; rw [hslotEquiv_val]; dsimp only [tFin]; omega
            simp only [List.getElem_take, List.getElem_ofFn, compOfPerm]
            have h1 := hpermOfTuple_apply τ tFin ⟨j - slotStart t, hj_r⟩
            rw [hslot_eq] at h1
            have hsub_len : ((List.ofFn (fun i : Fin k => l[(permOfTuple τ i).val])).take (slotStart t)).length =
                slotStart t := by simp; omega
            simp only [hsub_len]
            have h1v := congrArg Fin.val h1
            simp only [h1v]
        have hslice_sum : (List.ofFn (fun r : Fin (m tFin) => l[(enum tFin (τ tFin r)).val])).sum =
            β.parts[t] := by
          rw [List.sum_ofFn, Equiv.sum_comp (τ tFin) (fun r : Fin (m tFin) => l[(enum tFin r).val])]
          rw [← hfiber_sum f hf tFin]
          refine Finset.sum_bij (fun r _ => enum tFin r) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro r _; exact Finset.orderEmbOfFin_mem _ rfl r
          · intro r1 _ r2 _ h; exact (enum tFin).injective h
          · intro i hi
            have hrange : i ∈ Set.range (enum tFin) := by rw [Finset.range_orderEmbOfFin]; exact hi
            rcases hrange with ⟨r, hr⟩; exact ⟨r, Finset.mem_univ r, hr⟩
        simp only [Composition.blockStart]
        rw [htake, List.sum_append, hslice_sum]
        have hprev := ih (le_of_lt hlt)
        simp only [Composition.blockStart] at hprev
        rw [hprev]
        have hbe := β.blockEnd_eq_add hlt
        simp only [Composition.blockStart, Composition.blockEnd] at hbe
        rw [← hbe]
    have hpermOfTuple_sub : ∀ τ : ∀ t, Equiv.Perm (Fin (m t)),
        β.cset ⊆ (compOfPerm (permOfTuple τ)).cset := by
      intro τ i hi
      obtain ⟨t, ht⟩ := (β.mem_cset_iff i).mp hi
      have hstart := hpermOfTuple_blockStart τ (t.val + 1) t.isLt
      rw [β.blockStart_succ, ht] at hstart
      have hpos : 0 < slotStart (t.val + 1) := by
        by_contra h0; have : slotStart (t.val + 1) = 0 := by omega
        rw [this, Composition.blockStart_zero] at hstart; omega
      have hle_k : slotStart (t.val + 1) ≤ k := by
        have := hslot_mono t.isLt; rwa [hslot_total] at this
      rw [Composition.mem_cset_iff]
      refine ⟨⟨slotStart (t.val + 1) - 1, by simp [compOfPerm]; omega⟩, ?_⟩
      rw [← Composition.blockStart_succ, Nat.sub_add_cancel hpos]
      exact hstart
    have hpermOfTuple_assign : ∀ τ : ∀ t, Equiv.Perm (Fin (m t)),
        assignOf (permOfTuple τ) = f := by
      intro τ
      funext i
      apply Subtype.ext
      set p := elemEquiv.symm i
      have hp_eq : enum p.1 p.2 = i := elemEquiv.apply_symm_apply i
      have hfi_val : (f i).val = p.1.val := by
        have hmem : i ∈ fiberSet f p.1 := hp_eq ▸ Finset.orderEmbOfFin_mem _ rfl p.2
        exact (Finset.mem_filter.mp hmem).2
      have hsymm : (permOfTuple τ).symm i = slotEquiv ⟨p.1, (τ p.1).symm p.2⟩ := by
        apply (permOfTuple τ).injective
        rw [Equiv.apply_symm_apply, hpermOfTuple_apply, Equiv.apply_symm_apply, hp_eq]
      dsimp only [assignOf]
      rw [hsymm, hfi_val]
      set j := slotEquiv ⟨p.1, (τ p.1).symm p.2⟩
      have hj_lo : slotStart p.1.val ≤ j.val := by
        dsimp only [j]; rw [hslotEquiv_val]; dsimp only; omega
      have hj_hi : j.val + 1 ≤ slotStart (p.1.val + 1) := by
        rw [hslot_add p.1]; dsimp only [j]; rw [hslotEquiv_val]; dsimp only
        have := ((τ p.1).symm p.2).isLt; omega
      have hst1 : β.blockStart p.1.val ≤ (compOfPerm (permOfTuple τ)).blockStart j.val := by
        rw [← hpermOfTuple_blockStart τ p.1.val (le_of_lt p.1.isLt)]
        exact (compOfPerm (permOfTuple τ)).blockStart_mono hj_lo
      have hst2 : (compOfPerm (permOfTuple τ)).blockStart j.val < β.blockEnd p.1.val := by
        rw [← β.blockStart_succ, ← hpermOfTuple_blockStart τ (p.1.val + 1) p.1.isLt]
        exact lt_of_lt_of_le
          ((compOfPerm (permOfTuple τ)).blockStart_lt_blockEnd (by simp [compOfPerm]))
          ((compOfPerm (permOfTuple τ)).blockStart_mono hj_hi)
      obtain ⟨_, _, huniq⟩ := β.exists_unique_block (lt_of_lt_of_le
        ((compOfPerm (permOfTuple τ)).blockStart_lt_blockEnd (by simp [compOfPerm]))
        ((compOfPerm (permOfTuple τ)).blockEnd_le_n j.val))
      have heq := (huniq (blockOfPos (permOfTuple τ) j) (hblockOfPos_spec _ j)).trans
        (huniq p.1 ⟨hst1, hst2⟩).symm
      exact congrArg Fin.val heq
    have hpermOfTuple_subComp : ∀ (τ : ∀ t, Equiv.Perm (Fin (m t))) (t : Fin β.parts.length),
        subCompParts (compOfPerm (permOfTuple τ)) β t =
          List.ofFn (fun r : Fin (m t) => l[(enum t (τ t r)).val]) := by
      intro τ t
      set α := compOfPerm (permOfTuple τ)
      have hlo := hpermOfTuple_blockStart τ t.val (le_of_lt t.isLt)
      have hhi := hpermOfTuple_blockStart τ (t.val + 1) t.isLt
      rw [β.blockStart_succ] at hhi
      have hα_len : α.parts.length = k := by simp [α, compOfPerm]
      have hle_k : slotStart (t.val + 1) ≤ k := by
        have := hslot_mono t.isLt; rwa [hslot_total] at this
      have hp_le : slotStart t.val ≤ α.parts.length := by
        rw [hα_len]; exact le_trans (hslot_mono (Nat.le_succ _)) hle_k
      have hq_le : slotStart (t.val + 1) ≤ α.parts.length := hα_len ▸ hle_k
      rw [subCompParts_eq_slice α β t hp_le hq_le (hslot_mono (Nat.le_succ _)) hlo hhi]
      have hadd := hslot_add t
      refine List.ext_getElem (by simp [hα_len]; omega) (fun r hr1 hr2 => ?_)
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, α, compOfPerm]
      have hr_m : r < m t := by simpa using hr2
      have hslot_eq : slotEquiv ⟨t, ⟨r, hr_m⟩⟩ = ⟨slotStart t.val + r, by omega⟩ := Fin.ext rfl
      have h1 := hpermOfTuple_apply τ t ⟨r, hr_m⟩
      rw [hslot_eq] at h1
      have h1v := congrArg Fin.val h1
      simp only [h1v]
    have hbij_fib :
        ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => β.cset ⊆ (compOfPerm σ).cset)).filter
            (fun σ => assignOf σ = f),
          (l.prod : ℚ) / (piCoarsen (compOfPerm σ) β : ℚ) =
        ∑ τ : ∀ t : Fin β.parts.length, Equiv.Perm (Fin (m t)),
          (l.prod : ℚ) / (piCoarsen (compOfPerm (permOfTuple τ)) β : ℚ) := by
      symm
      refine Finset.sum_bij (fun τ _ => permOfTuple τ) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro τ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hpermOfTuple_sub τ, hpermOfTuple_assign τ⟩
      · intro τ1 _ τ2 _ heq
        funext t
        ext r
        have h1 := congrArg (fun σ : Equiv.Perm (Fin k) => σ (slotEquiv ⟨t, r⟩)) heq
        rw [hpermOfTuple_apply, hpermOfTuple_apply] at h1
        exact congrArg Fin.val ((enum t).injective h1)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        obtain ⟨hsub_σ, hassign_σ⟩ := hσ
        have hmono_b : Monotone (blockOfPos σ) := by
          intro j1 j2 hj
          by_contra hgt
          have hlt : blockOfPos σ j2 < blockOfPos σ j1 := lt_of_not_ge hgt
          have h1 := hblockOfPos_spec σ j1
          have h2 := hblockOfPos_spec σ j2
          have hle_s := (compOfPerm σ).blockStart_mono hj
          have hle_b := β.blockStart_mono (Nat.succ_le_of_lt hlt)
          rw [β.blockStart_succ] at hle_b
          omega
        have hcard_pre : ∀ t : Fin β.parts.length,
            (Finset.univ.filter (fun j : Fin k => blockOfPos σ j = t)).card = m t := by
          intro t
          refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := congrArg (fun g => (g (σ j)).val) hassign_σ.symm
            dsimp only [assignOf] at h1
            rw [Equiv.symm_apply_apply, hj] at h1
            exact h1
          · intro a _ b _ h; exact σ.injective h
          · intro i hi
            simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨σ.symm i, ?_, Equiv.apply_symm_apply σ i⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := congrArg (fun g => (g i).val) hassign_σ
            dsimp only [assignOf] at h1
            exact Fin.ext (h1.trans hi)
        have hpre_lt : ∀ t : ℕ, t ≤ β.parts.length →
            (Finset.univ.filter (fun j : Fin k => (blockOfPos σ j).val < t)).card = slotStart t := by
          intro t
          induction t with
          | zero => intro _; simp [slotStart]
          | succ t ih =>
            intro ht
            have hlt : t < β.parts.length := Nat.lt_of_succ_le ht
            have hdisj : Disjoint
                (Finset.univ.filter (fun j : Fin k => (blockOfPos σ j).val < t))
                (Finset.univ.filter (fun j : Fin k => blockOfPos σ j = ⟨t, hlt⟩)) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              have := (Finset.mem_filter.mp h1).2
              have := congrArg Fin.val (Finset.mem_filter.mp h2).2
              dsimp only at this; omega
            have hunion : Finset.univ.filter (fun j : Fin k => (blockOfPos σ j).val < t + 1) =
                Finset.univ.filter (fun j : Fin k => (blockOfPos σ j).val < t) ∪
                Finset.univ.filter (fun j : Fin k => blockOfPos σ j = ⟨t, hlt⟩) := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
              omega
            rw [hunion, Finset.card_union_of_disjoint hdisj, ih (le_of_lt hlt), hcard_pre ⟨t, hlt⟩,
                hslot_add ⟨t, hlt⟩]
        have hblock_iff : ∀ (t : Fin β.parts.length) (j : Fin k),
            blockOfPos σ j = t ↔ slotStart t.val ≤ j.val ∧ j.val < slotStart (t.val + 1) := by
          have hlt_iff : ∀ (t : ℕ) (ht : t ≤ β.parts.length) (j : Fin k),
              (blockOfPos σ j).val < t ↔ j.val < slotStart t := by
            intro t ht
            set S := Finset.univ.filter (fun j : Fin k => (blockOfPos σ j).val < t)
            have hdown : ∀ a b : Fin k, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb => by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact lt_of_le_of_lt (hmono_b hab) hb
            have hSeq : S = Finset.univ.filter (fun j : Fin k => j.val < slotStart t) := by
              have hcard_S : S.card = slotStart t := hpre_lt t ht
              have hcard_I : (Finset.univ.filter (fun j : Fin k => j.val < slotStart t)).card = slotStart t := by
                have hle_k : slotStart t ≤ k := by have := hslot_mono ht; rwa [hslot_total] at this
                trans (Finset.range (slotStart t)).card
                · refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
                  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                    exact Finset.mem_range.mpr hj
                  · intro a _ b _ h; exact Fin.ext h
                  · intro x hx
                    have hx' := Finset.mem_range.mp hx
                    exact ⟨⟨x, by omega⟩, by simp [hx'], rfl⟩
                · exact Finset.card_range _
              apply Finset.eq_of_subset_of_card_le _ (by rw [hcard_S, hcard_I])
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_contra hge
              have hsub : Finset.univ.filter (fun a : Fin k => a.val ≤ j.val) ⊆ S :=
                fun a ha => hdown a j (Finset.mem_filter.mp ha).2 hj
              have hle := Finset.card_le_card hsub
              have hcard_le : (Finset.univ.filter (fun a : Fin k => a.val ≤ j.val)).card = j.val + 1 := by
                trans (Finset.range (j.val + 1)).card
                · refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
                  · intro a ha; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)
                  · intro a _ b _ h; exact Fin.ext h
                  · intro x hx
                    have hx' := Finset.mem_range.mp hx
                    exact ⟨⟨x, by have := j.isLt; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
                · exact Finset.card_range _
              omega
            intro j
            have : j ∈ S ↔ j ∈ Finset.univ.filter (fun j : Fin k => j.val < slotStart t) := by rw [hSeq]
            simpa [S] using this
          intro t j
          have h1 := hlt_iff t.val (le_of_lt t.isLt) j
          have h2 := hlt_iff (t.val + 1) t.isLt j
          rw [Fin.ext_iff]
          omega
        have hrange_τ : ∀ (t : Fin β.parts.length) (r : Fin (m t)),
            σ (slotEquiv ⟨t, r⟩) ∈ Set.range (enum t) := by
          intro t r
          rw [Finset.range_orderEmbOfFin]
          simp only [Finset.mem_coe, fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := congrArg (fun g => (g (σ (slotEquiv ⟨t, r⟩))).val) hassign_σ.symm
          dsimp only [assignOf] at h1
          rw [Equiv.symm_apply_apply] at h1
          have hb : blockOfPos σ (slotEquiv ⟨t, r⟩) = t := by
            rw [hblock_iff, hslot_add t, hslotEquiv_val]
            have := r.isLt; dsimp only; omega
          rw [hb] at h1
          exact h1
        let τ : ∀ t : Fin β.parts.length, Equiv.Perm (Fin (m t)) := fun t =>
          Equiv.ofBijective
            (fun r => Classical.choose (hrange_τ t r))
            ⟨fun r1 r2 heq => by
              dsimp only at heq
              have hspec1 : enum t (Classical.choose (hrange_τ t r1)) = σ (slotEquiv ⟨t, r1⟩) :=
                Classical.choose_spec (hrange_τ t r1)
              have hspec2 : enum t (Classical.choose (hrange_τ t r2)) = σ (slotEquiv ⟨t, r2⟩) :=
                Classical.choose_spec (hrange_τ t r2)
              have hσeq : σ (slotEquiv ⟨t, r1⟩) = σ (slotEquiv ⟨t, r2⟩) := by
                rw [← hspec1, ← hspec2, heq]
              have hpeq := slotEquiv.injective (σ.injective hσeq)
              exact eq_of_heq (Sigma.mk.inj hpeq).2,
             fun s => by
               have hmem : enum t s ∈ fiberSet f t := Finset.orderEmbOfFin_mem _ rfl s
               have hbf : blockOfPos σ (σ.symm (enum t s)) = t := by
                 have h1 := congrArg (fun g => (g (enum t s)).val) hassign_σ
                 dsimp only [assignOf] at h1
                 exact Fin.ext (h1.trans (Finset.mem_filter.mp hmem).2)
               have hbd := (hblock_iff t (σ.symm (enum t s))).mp hbf
               rw [hslot_add t] at hbd
               let r : Fin (m t) := ⟨(σ.symm (enum t s)).val - slotStart t.val, by omega⟩
               have hslot_r : slotEquiv ⟨t, r⟩ = σ.symm (enum t s) :=
                 Fin.ext (by rw [hslotEquiv_val]; dsimp only [r]; omega)
               refine ⟨r, (enum t).injective ?_⟩
               have hspec : enum t (Classical.choose (hrange_τ t r)) = σ (slotEquiv ⟨t, r⟩) :=
                 Classical.choose_spec (hrange_τ t r)
               rw [hspec, hslot_r, Equiv.apply_symm_apply]⟩
        refine ⟨τ, Finset.mem_univ _, ?_⟩
        ext j
        obtain ⟨⟨t, r⟩, rfl⟩ := slotEquiv.surjective j
        rw [hpermOfTuple_apply]
        have hspec : enum t (τ t r) = σ (slotEquiv ⟨t, r⟩) := Classical.choose_spec (hrange_τ t r)
        exact congrArg Fin.val hspec
    rw [hbij_fib]
    have hl_prod : (l.prod : ℚ) =
        ∏ t : Fin β.parts.length, ∏ r : Fin (m t), (l[(enum t r).val] : ℚ) := by
      have h1 : (l.prod : ℚ) = ∏ i : Fin k, (l[i.val] : ℚ) := by
        rw [← Nat.cast_prod, ← List.prod_ofFn, List.ofFn_getElem]
      rw [h1, ← Equiv.prod_comp elemEquiv (fun i : Fin k => (l[i.val] : ℚ))]
      exact Fintype.prod_sigma (fun p : Σ t : Fin β.parts.length, Fin (m t) => (l[(elemEquiv p).val] : ℚ))
    have hterm_prod : ∀ τ : ∀ t : Fin β.parts.length, Equiv.Perm (Fin (m t)),
        (l.prod : ℚ) / (piCoarsen (compOfPerm (permOfTuple τ)) β : ℚ) =
        ∏ t : Fin β.parts.length,
          ((∏ r : Fin (m t), (l[(enum t r).val] : ℚ)) /
            (piList (List.ofFn (fun r : Fin (m t) => l[(enum t (τ t r)).val])) : ℚ)) := by
      intro τ
      rw [hl_prod, piCoarsen, Nat.cast_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro t _
      rw [hpermOfTuple_subComp τ t]
    simp only [hterm_prod]
    rw [← Fintype.prod_sum (f := fun (t : Fin β.parts.length) (τt : Equiv.Perm (Fin (m t))) =>
      (∏ r : Fin (m t), (l[(enum t r).val] : ℚ)) /
        (piList (List.ofFn (fun r : Fin (m t) => l[(enum t (τt r)).val])) : ℚ))]
    apply Finset.prod_eq_one
    intro t _
    exact sum_inv_piList_perm (m t) (fun r => l[(enum t r).val])
      (fun r => lam.toComp.pos _ (List.getElem_mem (enum t r).isLt))
  rw [Finset.sum_congr rfl hone_fiber, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- Every symmetric function `F` of degree `n` is a linear combination of the power-sum basis
`{p_λ | λ ⊢ n}` over ANY `[CommRing R] [Algebra ℚ R]`. -/
theorem sym_eq_sum_p {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {F : MvPowerSeries ℕ R} (hF : IsSym n F) :
    ∃ c : Partition n → R, F = ∑ lam : Partition n, c lam • p_basis R lam := by
  have hp_len : ∀ (lam : Partition n) (β : Composition n),
      lam.toComp.parts.length < β.parts.length →
      MvPowerSeries.coeff (canonMonomial β) (p_basis R lam) = 0 := by
    intro lam β hlt
    rw [coeff_p_basis]
    suffices h0 : assignCount (fun i : Fin lam.toComp.parts.length => lam.toComp.parts[i.val])
        (canonMonomial β) = 0 by simp [h0]
    unfold assignCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hsurj : Function.Surjective f := by
      intro ⟨c, hc⟩
      have hpos : 0 < canonMonomial β c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
      rw [← hf, Finsupp.finsetSum_apply] at hpos
      have hex : ∃ i ∈ (Finset.univ : Finset (Fin lam.toComp.parts.length)),
          Finsupp.single (f i).val lam.toComp.parts[i.val] c ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i : Fin lam.toComp.parts.length,
            Finsupp.single (f i).val lam.toComp.parts[i.val] c = 0 := Finset.sum_eq_zero hall
        omega
      rcases hex with ⟨i, _, hi⟩
      refine ⟨i, Subtype.ext ?_⟩
      by_contra hne
      rw [Finsupp.single_apply, ite_eq_right hne] at hi
      exact hi rfl
    have hcard_le : Fintype.card (canonMonomial β).support ≤ Fintype.card (Fin lam.toComp.parts.length) :=
      Fintype.card_le_of_surjective f hsurj
    rw [Fintype.card_coe, canonMonomial_support, Finset.card_range, Fintype.card_fin] at hcard_le
    omega
  have hp_same_len : ∀ (lam : Partition n) (β : Composition n),
      lam.toComp.parts.length = β.parts.length →
      MvPowerSeries.coeff (canonMonomial β) (p_basis R lam) =
        if β.toPartition = lam then
          ((∏ x ∈ lam.toComp.parts.toFinset, (lam.toComp.parts.count x).factorial : ℕ) : R)
        else 0 := by
    intro lam β hlen
    rw [coeff_p_basis]
    set k := lam.toComp.parts.length
    have hsurj_iff : ∀ f : Fin k → (canonMonomial β).support,
        ∑ i : Fin k, Finsupp.single (f i).val lam.toComp.parts[i.val] = canonMonomial β →
        Function.Bijective f := by
      intro f hf
      have hcard_eq : Fintype.card (Fin k) = Fintype.card (canonMonomial β).support := by
        rw [Fintype.card_fin, Fintype.card_coe, canonMonomial_support, Finset.card_range, hlen]
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨?_, hcard_eq⟩
      intro ⟨c, hc⟩
      have hpos : 0 < canonMonomial β c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
      rw [← hf, Finsupp.finsetSum_apply] at hpos
      have hex : ∃ i ∈ (Finset.univ : Finset (Fin k)),
          Finsupp.single (f i).val lam.toComp.parts[i.val] c ≠ 0 := by
        by_contra hall; push Not at hall
        have := Finset.sum_eq_zero hall; omega
      rcases hex with ⟨i, _, hi⟩
      refine ⟨i, Subtype.ext ?_⟩
      by_contra hne; rw [Finsupp.single_apply, ite_eq_right hne] at hi; exact hi rfl
    have hcount_eq : assignCount (fun i : Fin k => lam.toComp.parts[i.val]) (canonMonomial β) =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
          List.ofFn (fun i : Fin k => lam.toComp.parts[(σ i).val]) = β.parts)).card := by
      unfold assignCount
      symm
      refine Finset.card_bij
        (fun σ _ => fun i => ⟨(σ.symm i).val, by
          rw [canonMonomial_support, Finset.mem_range]; omega⟩) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        ext c
        rw [Finsupp.finsetSum_apply, canonMonomial_apply]
        by_cases hc : c < β.parts.length
        · rw [dite_eq_left hc]
          have hck : c < k := hlen.symm ▸ hc
          rw [Finset.sum_eq_single (σ ⟨c, hck⟩)]
          · simp only [Equiv.symm_apply_apply, Finsupp.single_eq_same]
            have := congrArg (fun l => l[c]?) hσ
            rw [List.getElem?_eq_getElem (by simp [hck]), List.getElem?_eq_getElem hc,
                Option.some.injEq, List.getElem_ofFn] at this
            exact this
          · intro i _ hne
            have hne' : (σ.symm i).val ≠ c := fun h => hne (by
              have : σ.symm i = ⟨c, hck⟩ := Fin.ext h
              have := congrArg σ this; simpa using this)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hc]
          apply Finset.sum_eq_zero
          intro i _
          have hne : (σ.symm i).val ≠ c := by have := (σ.symm i).isLt; omega
          simp [hne]
      · intro σ1 _ σ2 _ heq
        apply Equiv.symm_bijective.injective
        ext i
        exact congrArg Subtype.val (congrFun heq i)
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hbij := hsurj_iff f hf
        let e : Fin k ≃ (canonMonomial β).support := Equiv.ofBijective f hbij
        let eSup : (canonMonomial β).support ≃ Fin k :=
          { toFun := fun ⟨c, hc⟩ => ⟨c, by rw [canonMonomial_support, Finset.mem_range] at hc; omega⟩
            invFun := fun i => ⟨i.val, by rw [canonMonomial_support, Finset.mem_range]; omega⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        let σ : Equiv.Perm (Fin k) := (e.trans eSup).symm
        refine ⟨σ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine List.ext_getElem (by simp [k, hlen]) (fun j hj1 hj2 => ?_)
          simp only [List.getElem_ofFn]
          have hval := congrArg (fun g : ℕ →₀ ℕ => g j) hf
          rw [canonMonomial_apply, dite_eq_left hj2, Finsupp.finsetSum_apply] at hval
          have hσj : (f (σ ⟨j, by omega⟩)).val = j := by
            have := (e.trans eSup).apply_symm_apply ⟨j, by omega⟩
            exact congrArg Fin.val this
          rw [Finset.sum_eq_single (σ ⟨j, by omega⟩)] at hval
          · simpa [hσj] using hval
          · intro i _ hne
            have hne' : (f i).val ≠ j := fun h => hne (by
              have h1 : (e.trans eSup) i = ⟨j, by omega⟩ := Fin.ext h
              have := congrArg (e.trans eSup).symm h1
              simpa [σ] using this)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · funext i
          apply Subtype.ext
          simp only [σ, Equiv.symm_symm, Equiv.trans_apply, e, eSup, Equiv.ofBijective_apply,
            Equiv.coe_fn_mk]
    rw [hcount_eq]
    by_cases hpart : β.toPartition = lam
    · rw [ite_eq_left hpart]
      have hperm : lam.toComp.parts.Perm β.parts := by
        have h1 : β.lambdaOf = lam.toComp := congrArg Partition.toComp hpart
        have h2 := β.lambdaOf_perm
        rw [h1] at h2; exact h2
      rw [card_perm_of_list_perm lam.toComp.parts β.parts hperm]
    · rw [ite_eq_right hpart]
      suffices h0 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
          List.ofFn (fun i : Fin k => lam.toComp.parts[(σ i).val]) = β.parts)).card = 0 by
        simp [h0]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hperm : β.parts.Perm lam.toComp.parts := by
        rw [← hσ, List.perm_iff_count]
        intro x
        have h1 : (List.ofFn (fun i : Fin k => lam.toComp.parts[(σ i).val])).count x =
            (Finset.univ.filter (fun i : Fin k => lam.toComp.parts[(σ i).val] = x)).card := by
          rw [List.count_eq_countP, List.countP_eq_length_filter]
          have h2 : (List.ofFn (fun i : Fin k => lam.toComp.parts[(σ i).val])).filter (fun a => a == x) =
              ((List.finRange k).filter (fun i => lam.toComp.parts[(σ i).val] == x)).map
                (fun i => lam.toComp.parts[(σ i).val]) := by
            rw [List.ofFn_eq_map, List.filter_map]; rfl
          rw [h2, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          congr 1; ext i; simp
        have h2 : lam.toComp.parts.count x =
            (Finset.univ.filter (fun i : Fin k => lam.toComp.parts[i.val] = x)).card := by
          have hl : lam.toComp.parts = List.ofFn (fun i : Fin k => lam.toComp.parts[i.val]) :=
            (List.ofFn_getElem (xs := lam.toComp.parts)).symm
          conv_lhs => rw [hl]
          rw [List.count_eq_countP, List.countP_eq_length_filter]
          have h3 : (List.ofFn (fun i : Fin k => lam.toComp.parts[i.val])).filter (fun a => a == x) =
              ((List.finRange k).filter (fun i => lam.toComp.parts[i.val] == x)).map
                (fun i => lam.toComp.parts[i.val]) := by
            rw [List.ofFn_eq_map, List.filter_map]; rfl
          rw [h3, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          congr 1; ext i; simp
        rw [h1, h2]
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro a _ b _ h; exact σ.injective h
        · intro j hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
      have heq : β.toPartition = lam := by
        apply Partition.ext
        have := Composition.lambdaOf_eq_of_perm hperm
        have hlam : lam.toComp.lambdaOf = lam.toComp :=
          Composition.ext (List.Perm.eq_of_pairwise' lam.toComp.lambdaOf_sorted lam.sorted lam.toComp.lambdaOf_perm)
        exact this.trans hlam
      exact hpart heq
  suffices ind : ∀ (M : ℕ) (G : MvPowerSeries ℕ R), IsSym n G →
      (∀ β : Composition n, M < β.parts.length → MvPowerSeries.coeff (canonMonomial β) G = 0) →
      ∃ c : Partition n → R, G = ∑ lam : Partition n, c lam • p_basis R lam by
    apply ind n F hF
    intro β hgt
    have hle : β.parts.length ≤ n := by
      have h1 : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → l.length ≤ l.sum := by
        intro l
        induction l with
        | nil => simp
        | cons a rest ih =>
          intro hpos
          have ha := hpos a (by simp)
          have hr := ih (fun x hx => hpos x (by simp [hx]))
          simp; omega
      calc β.parts.length ≤ β.parts.sum := h1 β.parts β.pos
        _ = n := β.sum_eq
    omega
  intro M
  induction M with
  | zero =>
    intro G hG hzero
    by_cases hn : n = 0
    · subst hn
      let lam0 : Partition 0 := ⟨⟨[], by simp, by simp⟩, List.Pairwise.nil⟩
      refine ⟨fun _ => MvPowerSeries.coeff (canonMonomial lam0.toComp) G, ?_⟩
      conv_lhs => rw [qsym_eq_sum_M hG.toQSym]
      have huniq : ∀ α : Composition 0, α = lam0.toComp := fun α => by
        apply Composition.ext
        cases hp : α.parts with
        | nil => rfl
        | cons a rest =>
          have := α.pos a (by simp [hp]); have := α.sum_eq; simp [hp] at this; omega
      have huniqP : ∀ lam : Partition 0, lam = lam0 := fun lam => Partition.ext (huniq lam.toComp)
      have hp0 : p_basis R lam0 = M_basis R lam0.toComp := by
        rw [qsym_eq_sum_M (p_basis_isSym lam0).toQSym]
        rw [Finset.sum_eq_single lam0.toComp]
        · have hcoeff := hp_same_len lam0 lam0.toComp rfl
          rw [ite_eq_left (huniqP _)] at hcoeff
          have h1 : MvPowerSeries.coeff (canonMonomial lam0.toComp) (p_basis R lam0) = 1 := by
            simpa [lam0] using hcoeff
          rw [h1, one_smul]
        · intro α _ hne; exact absurd (huniq α) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_eq_single lam0.toComp]
      · rw [Finset.sum_eq_single lam0]
        · rw [hp0]
        · intro lam _ hne; exact absurd (huniqP lam) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro α _ hne; exact absurd (huniq α) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine ⟨fun _ => 0, ?_⟩
      simp only [zero_smul, Finset.sum_const_zero]
      rw [qsym_eq_sum_M hG.toQSym]
      apply Finset.sum_eq_zero
      intro β _
      have hpos : 0 < β.parts.length := by
        by_contra h0
        have hlen0 : β.parts.length = 0 := by omega
        have hnil := List.eq_nil_of_length_eq_zero hlen0
        have hsum := β.sum_eq; simp [hnil] at hsum; exact hn hsum.symm
      rw [hzero β hpos, zero_smul]
  | succ M ih =>
    intro G hG hzero
    let topC : Partition n → R := fun lam =>
      if lam.toComp.parts.length = M + 1 then
        (algebraMap ℚ R ((∏ x ∈ lam.toComp.parts.toFinset, (lam.toComp.parts.count x).factorial : ℕ) : ℚ)⁻¹) *
          MvPowerSeries.coeff (canonMonomial lam.toComp) G
      else 0
    let G' : MvPowerSeries ℕ R := G - ∑ lam : Partition n, topC lam • p_basis R lam
    have hG'_sym : IsSym n G' := by
      refine ⟨fun e hne => ?_, fun π e => ?_⟩
      · simp only [G', map_sub, map_sum, LinearMap.map_smul, smul_eq_mul]
        rw [hG.1 e hne, Finset.sum_eq_zero (fun lam _ => by rw [(p_basis_isSym lam).1 e hne, mul_zero]), sub_zero]
      · simp only [G', map_sub, map_sum, LinearMap.map_smul, smul_eq_mul]
        rw [hG.2 π e]
        congr 1
        exact Finset.sum_congr rfl fun lam _ => by rw [(p_basis_isSym lam).2 π e]
    have hG'_zero : ∀ β : Composition n, M < β.parts.length →
        MvPowerSeries.coeff (canonMonomial β) G' = 0 := by
      intro β hgt
      simp only [G', map_sub, map_sum, LinearMap.map_smul, smul_eq_mul]
      by_cases hlen : β.parts.length = M + 1
      · rw [Finset.sum_eq_single β.toPartition]
        · have hlam_len : β.toPartition.toComp.parts.length = M + 1 := by
            rw [← hlen]; exact β.lambdaOf_perm.length_eq
          dsimp only [topC]
          rw [ite_eq_left hlam_len, hp_same_len β.toPartition β (hlam_len.trans hlen.symm), ite_eq_left rfl]
          set mf : ℕ := ∏ x ∈ β.toPartition.toComp.parts.toFinset,
            (β.toPartition.toComp.parts.count x).factorial
          have hmf_pos : 0 < mf := Finset.prod_pos fun _ _ => Nat.factorial_pos _
          have hmf_ne : (mf : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmf_pos)
          have hcast_mf : (mf : R) = algebraMap ℚ R (mf : ℚ) := by simp
          rw [hcast_mf, mul_comm _ (algebraMap ℚ R (mf : ℚ)), ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ hmf_ne, map_one, one_mul]
          have hperm_c : (compOfMonomial (canonMonomial β)).Perm
              (compOfMonomial (canonMonomial β.toPartition.toComp)) := by
            rw [compOfMonomial_canonMonomial, compOfMonomial_canonMonomial]
            exact β.lambdaOf_perm.symm
          rw [hG.coeff_eq_of_perm hperm_c, sub_self]
        · intro lam _ hne
          by_cases hll : lam.toComp.parts.length = M + 1
          · rw [hp_same_len lam β (hll.trans hlen.symm), ite_eq_right (Ne.symm hne), mul_zero]
          · dsimp only [topC]; rw [ite_eq_right hll, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt' : M + 1 < β.parts.length := by omega
        rw [hzero β hgt', Finset.sum_eq_zero, sub_zero]
        intro lam _
        by_cases hll : lam.toComp.parts.length = M + 1
        · rw [hp_len lam β (by omega), mul_zero]
        · dsimp only [topC]; rw [ite_eq_right hll, zero_mul]
    obtain ⟨c', hc'⟩ := ih G' hG'_sym hG'_zero
    refine ⟨fun lam => c' lam + topC lam, ?_⟩
    have hsum_add : ∑ lam : Partition n, (c' lam + topC lam) • p_basis R lam =
        (∑ lam : Partition n, c' lam • p_basis R lam) +
        ∑ lam : Partition n, topC lam • p_basis R lam := by
      simp only [add_smul, Finset.sum_add_distrib]
    rw [hsum_add, ← hc']
    simp [G']

/-! ## The Involution `omegaQSym` on `QSym_n` -/

/-- The subset involution `S ↦ n - ([n - 1] \ S)` (0-indexed: `i ∈ omegaSet n S ↔ Fin.rev i ∉ S`). -/
def omegaSet (n : ℕ) (S : Finset (Fin (n - 1))) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun i : Fin (n - 1) => Fin.rev i ∉ S)

lemma mem_omegaSet_iff (n : ℕ) (S : Finset (Fin (n - 1))) (i : Fin (n - 1)) :
    i ∈ omegaSet n S ↔ Fin.rev i ∉ S := by
  simp [omegaSet]

@[simp]
lemma omegaSet_omegaSet (n : ℕ) (S : Finset (Fin (n - 1))) :
    omegaSet n (omegaSet n S) = S := by
  ext i
  simp [omegaSet]

/-- Boolean Möbius inversion: for any finsets `S ⊆ T`,
`∑_{U : S ⊆ U ⊆ T} (-1)^{|T \ U|} = if S = T then 1 else 0`. -/
lemma sum_neg_one_pow_sdiff_Icc {α : Type*} [Fintype α] [DecidableEq α] (S T : Finset α) (hST : S ⊆ T) :
    ∑ U ∈ Finset.univ.filter (fun U : Finset α => S ⊆ U ∧ U ⊆ T),
      ((-1 : ℚ) ^ (T \ U).card) = if S = T then 1 else 0 := by
  by_cases hEq : S = T
  · subst hEq
    rw [ite_eq_left rfl, Finset.sum_eq_single S]
    · simp
    · intro U hU hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      exact absurd (Finset.Subset.antisymm hU.2 hU.1) hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.Subset.rfl, Finset.Subset.rfl⟩) hnot
  · rw [ite_eq_right hEq]
    have hss : S ⊂ T := lt_of_le_of_ne hST hEq
    obtain ⟨x, hxT, hxS⟩ := Finset.exists_of_ssubset hss
    let A := Finset.univ.filter (fun U : Finset α => S ⊆ U ∧ U ⊆ T)
    let f : Finset α → Finset α := fun U => if x ∈ U then U.erase x else insert x U
    have hclosed : ∀ U ∈ A, f U ∈ A := by
      intro U hU
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
      dsimp only [f]
      split_ifs with hxU
      · refine ⟨fun y hy => Finset.mem_erase.mpr ⟨fun h => hxS (h ▸ hy), hU.1 hy⟩,
          Finset.Subset.trans (Finset.erase_subset _ _) hU.2⟩
      · refine ⟨Finset.Subset.trans hU.1 (Finset.subset_insert _ _),
          Finset.insert_subset_iff.mpr ⟨hxT, hU.2⟩⟩
    have hinv : ∀ U ∈ A, f (f U) = U := by
      intro U _
      dsimp only [f]
      split_ifs with h1 h2 h2
      · exfalso; exact Finset.notMem_erase x U h2
      · exact Finset.insert_erase h1
      · exact Finset.erase_insert h1
      · exfalso; exact h2 (Finset.mem_insert_self x U)
    have hneg : ∀ U ∈ A, ((-1 : ℚ) ^ (T \ f U).card) = - ((-1 : ℚ) ^ (T \ U).card) := by
      intro U _
      dsimp only [f]
      split_ifs with hxU
      · have hsd : T \ U.erase x = insert x (T \ U) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hy : y = x
          · subst hy; simp [hxT, hxU]
          · simp [hy]
        have hnot : x ∉ T \ U := by simp [hxU]
        rw [hsd, Finset.card_insert_of_notMem hnot, pow_succ]; ring
      · have hsd : T \ U = insert x (T \ insert x U) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hy : y = x
          · subst hy; simp [hxT, hxU]
          · simp [hy]
        have hnot : x ∉ T \ insert x U := by simp
        rw [hsd, Finset.card_insert_of_notMem hnot, pow_succ]; ring
    have hsum_eq : ∑ U ∈ A, (-1 : ℚ) ^ (T \ f U).card = ∑ U ∈ A, (-1 : ℚ) ^ (T \ U).card := by
      refine Finset.sum_bij (fun U _ => f U) hclosed ?_ ?_ (fun _ _ => rfl)
      · intro a ha b hb hab; rw [← hinv a ha, ← hinv b hb, hab]
      · intro y hy; exact ⟨f y, hclosed y hy, hinv y hy⟩
    have hsum_neg : ∑ U ∈ A, (-1 : ℚ) ^ (T \ f U).card = - ∑ U ∈ A, (-1 : ℚ) ^ (T \ U).card := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hneg
    linarith

/-- The linear involution `ω` on degree-`n` quasisymmetric functions `QSym_n ⊆ MvPowerSeries ℕ R`,
defined via Möbius inversion of `M_β` into `L_{n, T}` and `ω(L_{n, T}) = L_{n, omegaSet n T}`. -/
def omegaQSym (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    (F : MvPowerSeries ℕ R) : MvPowerSeries ℕ R :=
  ∑ β : Composition n,
    (MvPowerSeries.coeff (canonMonomial β) F) •
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T),
        (algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card)) • L_basis R n (omegaSet n T))

lemma omegaQSym_add (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    (F G : MvPowerSeries ℕ R) :
    omegaQSym R n (F + G) = omegaQSym R n F + omegaQSym R n G := by
  unfold omegaQSym
  simp only [map_add, add_smul, Finset.sum_add_distrib]

lemma omegaQSym_smul (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    (c : R) (F : MvPowerSeries ℕ R) :
    omegaQSym R n (c • F) = c • omegaQSym R n F := by
  unfold omegaQSym
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [LinearMap.map_smul, smul_eq_mul, mul_smul]

lemma omegaQSym_sum {ι : Type*} (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    (s : Finset ι) (f : ι → MvPowerSeries ℕ R) :
    omegaQSym R n (∑ i ∈ s, f i) = ∑ i ∈ s, omegaQSym R n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omegaQSym]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, omegaQSym_add, ih, Finset.sum_insert ha]

/-- **Equation (2.2)**: `ω(L_{n, S}) = L_{n, n - ([n-1] \ S)}` for every `n ≥ 1` and `S ⊆ Fin (n - 1)`. -/
theorem omegaQSym_L_basis (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin (n - 1))) :
    omegaQSym R n (L_basis R n S) = L_basis R n (omegaSet n S) := by
  unfold omegaQSym
  simp only [coeff_canonMonomial_L_basis]
  have hswap :
      ∑ β : Composition n,
        (if S ⊆ β.cset then (1 : R) else 0) •
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T),
            (algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card)) • L_basis R n (omegaSet n T)) =
      ∑ T : Finset (Fin (n - 1)),
        (∑ β ∈ Finset.univ.filter (fun β : Composition n => S ⊆ β.cset ∧ β.cset ⊆ T),
          algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card)) • L_basis R n (omegaSet n T) := by
    have hstep :
        ∑ β : Composition n,
          (if S ⊆ β.cset then (1 : R) else 0) •
            (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T),
              (algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card)) • L_basis R n (omegaSet n T)) =
        ∑ β : Composition n, ∑ T : Finset (Fin (n - 1)),
          (if S ⊆ β.cset ∧ β.cset ⊆ T then algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card) else 0) •
            L_basis R n (omegaSet n T) := by
      apply Finset.sum_congr rfl
      intro β _
      by_cases hS : S ⊆ β.cset
      · rw [ite_eq_left hS, one_smul, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro T _; by_cases hT : β.cset ⊆ T <;> simp [hS, hT]
      · rw [ite_eq_right hS, zero_smul]
        symm; apply Finset.sum_eq_zero; intro T _; simp [hS]
    rw [hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.sum_smul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro β _; split_ifs <;> simp
  rw [hswap]
  have hinner : ∀ T : Finset (Fin (n - 1)),
      ∑ β ∈ Finset.univ.filter (fun β : Composition n => S ⊆ β.cset ∧ β.cset ⊆ T),
        algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card) =
      if S = T then 1 else 0 := by
    intro T
    rw [← map_sum]
    by_cases hST : S ⊆ T
    · have hbij :
          ∑ β ∈ Finset.univ.filter (fun β : Composition n => S ⊆ β.cset ∧ β.cset ⊆ T),
            ((-1 : ℚ) ^ (T \ β.cset).card) =
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (n - 1)) => S ⊆ U ∧ U ⊆ T),
            ((-1 : ℚ) ^ (T \ U).card) := by
        refine Finset.sum_bij (fun β _ => β.cset) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro β hβ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢; exact hβ
        · intro a _ b _ h; exact Composition.cset_injective h
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
          exact ⟨Composition.ofSet hn U, by simp [Composition.cset_ofSet, hU], Composition.cset_ofSet hn U⟩
      rw [hbij, sum_neg_one_pow_sdiff_Icc S T hST]
      split_ifs <;> simp
    · have hemp : Finset.univ.filter (fun β : Composition n => S ⊆ β.cset ∧ β.cset ⊆ T) = ∅ := by
        ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩; exact hST (Finset.Subset.trans h1 h2)
      have hne : S ≠ T := fun h => hST (h ▸ Finset.Subset.rfl)
      rw [hemp, Finset.sum_empty, map_zero, ite_eq_right hne]
  simp only [hinner]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `ω` on `Ψ_α`: `ω(Ψ_α) = (-1)^{n - ℓ(α)} Ψ_{α^r}`, deduced directly from
Alexandersson-Sulzgruber! -/
theorem omegaQSym_Psi_basis (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 0 < n)
    (α : Composition n) :
    omegaQSym R n (Psi_basis R α) = ((-1 : R) ^ (n - α.length)) • Psi_basis R α.rev := by
  have hblock_rev : ∀ (γ : Composition n) (t : Fin γ.parts.length),
      γ.rev.blockStart (γ.parts.length - 1 - t.val) = n - γ.blockEnd t.val ∧
      γ.rev.blockEnd (γ.parts.length - 1 - t.val) = n - γ.blockStart t.val := by
    intro γ t
    have hrev_take : ∀ k : ℕ, k ≤ γ.parts.length →
        (γ.parts.reverse.take k).sum = n - (γ.parts.take (γ.parts.length - k)).sum := by
      intro k hk
      have h1 : γ.parts.reverse.take k = (γ.parts.drop (γ.parts.length - k)).reverse := by
        rw [List.take_reverse]
      rw [h1, List.sum_reverse]
      have h2 := congrArg List.sum (List.take_append_drop (γ.parts.length - k) γ.parts)
      rw [List.sum_append, γ.sum_eq] at h2
      omega
    have hlen := t.isLt
    constructor
    · simp only [Composition.blockStart, Composition.blockEnd, Composition.rev_parts]
      rw [hrev_take (γ.parts.length - 1 - t.val) (by omega)]
      have : γ.parts.length - (γ.parts.length - 1 - t.val) = t.val + 1 := by omega
      rw [this]
    · simp only [Composition.blockStart, Composition.blockEnd, Composition.rev_parts]
      rw [hrev_take (γ.parts.length - 1 - t.val + 1) (by omega)]
      have : γ.parts.length - (γ.parts.length - 1 - t.val + 1) = t.val := by omega
      rw [this]
  have hcset_rev : ∀ (γ : Composition n) (i : Fin (n - 1)),
      i ∈ γ.rev.cset ↔ Fin.rev i ∈ γ.cset := by
    intro γ i
    rw [Composition.mem_cset_iff, Composition.mem_cset_iff]
    constructor
    · rintro ⟨t, ht⟩
      have ht_lt : t.val < γ.parts.length := by simpa [Composition.rev] using t.isLt
      let t' : Fin γ.parts.length := ⟨γ.parts.length - 1 - t.val, by omega⟩
      have hbe := (hblock_rev γ t').2
      have hidx : γ.parts.length - 1 - t'.val = t.val := by dsimp [t']; omega
      rw [hidx] at hbe
      have hlt_n : γ.rev.blockEnd t.val < n := by omega
      have ht'_pos : 0 < t'.val := by
        by_contra h0; have : t'.val = 0 := by omega
        rw [this, γ.blockStart_zero] at hbe; omega
      refine ⟨⟨t'.val - 1, by omega⟩, ?_⟩
      rw [← γ.blockStart_succ, Nat.sub_add_cancel ht'_pos]
      have hrev_val : (Fin.rev i).val = n - 1 - 1 - i.val := by simp [Fin.rev]; omega
      omega
    · rintro ⟨t, ht⟩
      have ht_lt : t.val + 1 < γ.parts.length := by
        by_contra hge
        have hteq : t.val = γ.parts.length - 1 := by have := t.isLt; omega
        have hlast := γ.blockEnd_last (by have := t.isLt; omega)
        rw [← hteq] at hlast; omega
      let t' : Fin γ.rev.parts.length := ⟨γ.parts.length - 1 - (t.val + 1), by simp; omega⟩
      have hbe := (hblock_rev γ ⟨t.val + 1, ht_lt⟩).2
      rw [γ.blockStart_succ, ht] at hbe
      refine ⟨t', ?_⟩
      change γ.rev.blockEnd (γ.parts.length - 1 - (t.val + 1)) = i.val + 1
      rw [hbe]
      have hrev_val : (Fin.rev i).val = n - 1 - 1 - i.val := by simp [Fin.rev]; omega
      omega
  have hunimodal_rev : ∀ (γ : Composition n) (T : Finset (Fin (n - 1))),
      γ.rev.IsUnimodalSet (omegaSet n T) ↔ γ.IsUnimodalSet T := by
    intro γ T
    constructor
    · intro hU t i j h1 hij h2 hj
      by_contra hi
      let t' : Fin γ.rev.parts.length := ⟨γ.parts.length - 1 - t.val, by simp; omega⟩
      have hbr := hblock_rev γ t
      have hri_val : (Fin.rev i).val = n - 2 - i.val := by simp [Fin.rev]; omega
      have hrj_val : (Fin.rev j).val = n - 2 - j.val := by simp [Fin.rev]; omega
      have hrj_in := hU t' (Fin.rev j) (Fin.rev i)
        (by dsimp [t']; rw [hbr.1]; omega)
        (by omega)
        (by dsimp [t']; rw [hbr.2]; omega)
        ((mem_omegaSet_iff n T (Fin.rev i)).mpr (by simpa using hi))
      rw [mem_omegaSet_iff, Fin.rev_rev] at hrj_in
      exact hrj_in hj
    · intro hU t' i j h1 hij h2 hj
      by_contra hi
      have hlen_t' : t'.val < γ.parts.length := by simpa using t'.isLt
      let t : Fin γ.parts.length := ⟨γ.parts.length - 1 - t'.val, by omega⟩
      have hbr := hblock_rev γ t
      have hidx : γ.parts.length - 1 - t.val = t'.val := by dsimp [t]; omega
      rw [hidx] at hbr
      have hri_val : (Fin.rev i).val = n - 2 - i.val := by simp [Fin.rev]; omega
      have hrj_val : (Fin.rev j).val = n - 2 - j.val := by simp [Fin.rev]; omega
      rw [mem_omegaSet_iff] at hi hj
      push Not at hi
      have hrj_in := hU t (Fin.rev j) (Fin.rev i)
        (by omega) (by omega) (by omega) hi
      exact hj hrj_in
  have hcard_rev : ∀ (γ : Composition n) (T : Finset (Fin (n - 1))),
      (omegaSet n T \ γ.rev.cset).card + (T \ γ.cset).card = n - γ.length := by
    intro γ T
    have hbij : (omegaSet n T \ γ.rev.cset).card = ((Finset.univ \ T) \ γ.cset).card := by
      refine Finset.card_bij (fun i _ => Fin.rev i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_sdiff, mem_omegaSet_iff, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi.1, fun h => hi.2 ((hcset_rev γ i).mpr h)⟩
      · intro a _ b _ h; exact Fin.rev_injective h
      · intro j hj
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
        refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
        simp only [Finset.mem_sdiff, mem_omegaSet_iff, Fin.rev_rev]
        exact ⟨hj.1, fun h => hj.2 (by simpa using (hcset_rev γ (Fin.rev j)).mp h)⟩
    have hdisj : Disjoint ((Finset.univ \ T) \ γ.cset) (T \ γ.cset) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2 (Finset.mem_sdiff.mp h2).1
    have hunion : ((Finset.univ \ T) \ γ.cset) ∪ (T \ γ.cset) = Finset.univ \ γ.cset := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [hbij, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hcset_card : γ.cset.card = γ.length - 1 := by
      have hlen_pos : 0 < γ.parts.length := by
        by_contra h0
        have hlen0 : γ.parts.length = 0 := by omega
        have hnil := List.eq_nil_of_length_eq_zero hlen0
        have := γ.sum_eq; simp [hnil] at this; omega
      have hbij_c : γ.cset.card = (Finset.range (γ.parts.length - 1)).card := by
        symm
        refine Finset.card_bij
          (fun t ht => ⟨γ.blockEnd t - 1, by
            have ht' := Finset.mem_range.mp ht
            have h1 := γ.blockEnd_lt_of_lt_last (t := t) (by omega)
            have h2 := γ.blockStart_lt_blockEnd (t := t) (by omega)
            omega⟩) ?_ ?_ ?_
        · intro t ht
          have ht' := Finset.mem_range.mp ht
          have h2 := γ.blockStart_lt_blockEnd (t := t) (by omega)
          rw [Composition.mem_cset_iff]
          exact ⟨⟨t, by omega⟩, by dsimp only; omega⟩
        · intro t1 ht1 t2 ht2 heq
          have ht1' := Finset.mem_range.mp ht1
          have ht2' := Finset.mem_range.mp ht2
          have h1 := γ.blockStart_lt_blockEnd (t := t1) (by omega)
          have h2 := γ.blockStart_lt_blockEnd (t := t2) (by omega)
          have hval : γ.blockEnd t1 = γ.blockEnd t2 := by
            have := congrArg Fin.val heq; dsimp only at this; omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd hval (ne_of_lt (γ.blockEnd_strictMono_lt hlt (by omega)))
          · exact absurd hval.symm (ne_of_lt (γ.blockEnd_strictMono_lt hgt (by omega)))
        · intro i hi
          obtain ⟨t, ht⟩ := (γ.mem_cset_iff i).mp hi
          have ht_lt : t.val < γ.parts.length - 1 := by
            by_contra hge
            have hteq : t.val = γ.parts.length - 1 := by have := t.isLt; omega
            have hlast := γ.blockEnd_last hlen_pos
            rw [← hteq] at hlast; omega
          exact ⟨t.val, Finset.mem_range.mpr ht_lt, Fin.ext (by dsimp only; omega)⟩
      rw [hbij_c, Finset.card_range]
      rfl
    have hle_len : γ.length ≤ n := by
      have h1 : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → l.length ≤ l.sum := by
        intro l
        induction l with
        | nil => simp
        | cons a rest ih =>
          intro hpos
          have ha := hpos a (by simp)
          have hr := ih (fun x hx => hpos x (by simp [hx]))
          simp; omega
      change γ.parts.length ≤ n
      calc γ.parts.length ≤ γ.parts.sum := h1 γ.parts γ.pos
        _ = n := γ.sum_eq
    have hlen_pos : 1 ≤ γ.length := by
      by_contra h0
      have hlen0 : γ.parts.length = 0 := by dsimp only [Composition.length] at h0; omega
      have hnil := List.eq_nil_of_length_eq_zero hlen0
      have := γ.sum_eq; simp [hnil] at this; omega
    rw [hcset_card]
    omega
  have hL_match : ∀ T : Finset (Fin (n - 1)),
      ∑ γ ∈ Finset.univ.filter (fun γ : Composition n => γ.IsUnimodalSet T),
        (algebraMap ℚ R (((-1 : ℚ) ^ (T \ γ.cset).card) / (γ.zComp : ℚ))) •
          omegaQSym R n (Psi_basis R γ) =
      ∑ γ ∈ Finset.univ.filter (fun γ : Composition n => γ.IsUnimodalSet T),
        (algebraMap ℚ R (((-1 : ℚ) ^ (T \ γ.cset).card) / (γ.zComp : ℚ))) •
          (((-1 : R) ^ (n - γ.length)) • Psi_basis R γ.rev) := by
    intro T
    have hLHS :
        ∑ γ ∈ Finset.univ.filter (fun γ : Composition n => γ.IsUnimodalSet T),
          (algebraMap ℚ R (((-1 : ℚ) ^ (T \ γ.cset).card) / (γ.zComp : ℚ))) •
            omegaQSym R n (Psi_basis R γ) =
        L_basis R n (omegaSet n T) := by
      rw [← omegaQSym_L_basis R hn T]
      conv_rhs => rw [alexandersson_sulzgruber R T]
      rw [omegaQSym_sum]
      exact Finset.sum_congr rfl fun γ _ => (omegaQSym_smul R n _ _).symm
    rw [hLHS, alexandersson_sulzgruber R (omegaSet n T)]
    symm
    refine Finset.sum_bij (fun γ _ => γ.rev) ?_ ?_ ?_ ?_
    · intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      exact (hunimodal_rev γ T).mpr hγ
    · intro a _ b _ h; rw [← a.rev_rev, ← b.rev_rev, h]
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ
      refine ⟨δ.rev, ?_, δ.rev_rev⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hunimodal_rev δ.rev T).mp (by simpa using hδ)
    · intro γ _
      rw [smul_smul, γ.zComp_rev]
      congr 1
      have hcast_neg : ((-1 : R) ^ (n - γ.length)) = algebraMap ℚ R ((-1 : ℚ) ^ (n - γ.length)) := by
        simp
      rw [hcast_neg, ← map_mul]
      congr 1
      have hsum := hcard_rev γ T
      have hpow : (-1 : ℚ) ^ (T \ γ.cset).card * (-1 : ℚ) ^ (n - γ.length) =
          (-1 : ℚ) ^ (omegaSet n T \ γ.rev.cset).card := by
        rw [← hsum, ← pow_add]
        have heven : (T \ γ.cset).card + ((omegaSet n T \ γ.rev.cset).card + (T \ γ.cset).card) =
            (omegaSet n T \ γ.rev.cset).card + 2 * (T \ γ.cset).card := by omega
        rw [heven, pow_add, pow_mul]
        norm_num
      rw [div_mul_eq_mul_div, hpow]
  have hM_eq_L : ∀ β : Composition n,
      M_basis R β =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T),
          (algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card)) • L_basis R n T := by
    intro β
    have hR_q : IsQSym n (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T),
        (algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card)) • L_basis R n T) := by
      refine ⟨fun e hne => ?_, fun e1 e2 heq => ?_⟩
      · rw [map_sum]
        exact Finset.sum_eq_zero fun T _ => by
          rw [LinearMap.map_smul, (L_basis_isQSym n T).1 e hne, smul_zero]
      · rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun T _ => by
          rw [LinearMap.map_smul, LinearMap.map_smul, (L_basis_isQSym n T).2 e1 e2 heq]
    rw [qsym_eq_sum_M (M_basis_isQSym β), qsym_eq_sum_M hR_q, sum_M_ext_iff]
    intro γ
    rw [coeff_canonMonomial_M_basis, map_sum]
    simp only [LinearMap.map_smul, coeff_canonMonomial_L_basis, smul_eq_mul]
    have hmul_ite : ∀ T : Finset (Fin (n - 1)),
        algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card) * (if T ⊆ γ.cset then (1 : R) else 0) =
        if T ⊆ γ.cset then algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card) else 0 := fun T => by
      split_ifs <;> simp
    simp only [hmul_ite, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T)).filter
        (fun T => T ⊆ γ.cset) =
        Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T ∧ T ⊆ γ.cset) := by
      ext T; simp
    rw [hfilt]
    by_cases hsub : β.cset ⊆ γ.cset
    · have hpow_shift : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T ∧ T ⊆ γ.cset),
          ((-1 : ℚ) ^ (T \ β.cset).card) =
            ((-1 : ℚ) ^ (γ.cset \ β.cset).card) * ((-1 : ℚ) ^ (γ.cset \ T).card) := by
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hdisj : Disjoint (T \ β.cset) (γ.cset \ T) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
        have hunion : (T \ β.cset) ∪ (γ.cset \ T) = γ.cset \ β.cset := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨hxT, hxβ⟩ | ⟨hxγ, hxT⟩)
            · exact ⟨hT.2 hxT, hxβ⟩
            · exact ⟨hxγ, fun h => hxT (hT.1 h)⟩
          · rintro ⟨hxγ, hxβ⟩
            by_cases hxT : x ∈ T
            · exact Or.inl ⟨hxT, hxβ⟩
            · exact Or.inr ⟨hxγ, hxT⟩
        have hcard : (T \ β.cset).card + (γ.cset \ T).card = (γ.cset \ β.cset).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        rw [← hcard, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      rw [← map_sum]
      have hq :
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T ∧ T ⊆ γ.cset),
            ((-1 : ℚ) ^ (T \ β.cset).card) =
          if β.cset = γ.cset then 1 else 0 := by
        rw [Finset.sum_congr rfl hpow_shift, ← Finset.mul_sum,
            sum_neg_one_pow_sdiff_Icc β.cset γ.cset hsub]
        split_ifs with heq
        · rw [heq, Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one]
        · ring
      rw [hq]
      by_cases heq : γ = β
      · subst heq; simp
      · have hne : β.cset ≠ γ.cset := fun h => heq (Composition.cset_injective h.symm)
        simp [heq, hne]
    · have hemp : Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T ∧ T ⊆ γ.cset) = ∅ := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩; exact hsub (Finset.Subset.trans h1 h2)
      have hne : γ ≠ β := fun h => hsub (h ▸ Finset.Subset.rfl)
      rw [hemp, Finset.sum_empty, ite_eq_right hne]
  let coeffL (α : Composition n) (T : Finset (Fin (n - 1))) : R :=
    ∑ β ∈ Finset.univ.filter (fun β : Composition n => β.cset ⊆ α.cset ∧ β.cset ⊆ T),
      algebraMap ℚ R (((α.zComp : ℚ) / (piCoarsen α β : ℚ)) * ((-1 : ℚ) ^ (T \ β.cset).card))
  have hPsi_eq_sum_L : Psi_basis R α = ∑ T : Finset (Fin (n - 1)), coeffL α T • L_basis R n T := by
    unfold Psi_basis
    simp_rw [hM_eq_L, Finset.smul_sum, smul_smul, ← map_mul]
    have h1 :
        ∑ β ∈ Finset.univ.filter (fun β : Composition n => β.cset ⊆ α.cset),
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T),
            algebraMap ℚ R (((α.zComp : ℚ) / (piCoarsen α β : ℚ)) * ((-1 : ℚ) ^ (T \ β.cset).card)) •
              L_basis R n T =
        ∑ β : Composition n, ∑ T : Finset (Fin (n - 1)),
          (if β.cset ⊆ α.cset ∧ β.cset ⊆ T then
            algebraMap ℚ R (((α.zComp : ℚ) / (piCoarsen α β : ℚ)) * ((-1 : ℚ) ^ (T \ β.cset).card))
          else 0) • L_basis R n T := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro β _
      by_cases hα : β.cset ⊆ α.cset
      · rw [ite_eq_left hα, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro T _; by_cases hT : β.cset ⊆ T <;> simp [hα, hT]
      · rw [ite_eq_right hα]
        symm; apply Finset.sum_eq_zero; intro T _; simp [hα]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    dsimp only [coeffL]
    rw [Finset.sum_smul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro β _; split_ifs <;> simp
  let kronecker (γ : Composition n) : R :=
    ∑ T : Finset (Fin (n - 1)),
      if γ.IsUnimodalSet T then
        coeffL α T * algebraMap ℚ R (((-1 : ℚ) ^ (T \ γ.cset).card) / (γ.zComp : ℚ))
      else 0
  have hPsi_kron : Psi_basis R α = ∑ γ : Composition n, kronecker γ • Psi_basis R γ := by
    rw [hPsi_eq_sum_L]
    conv_lhs =>
      arg 2; ext T
      rw [alexandersson_sulzgruber R T, Finset.smul_sum]
    have h1 :
        ∑ T : Finset (Fin (n - 1)),
          ∑ γ ∈ Finset.univ.filter (fun γ : Composition n => γ.IsUnimodalSet T),
            coeffL α T • (algebraMap ℚ R (((-1 : ℚ) ^ (T \ γ.cset).card) / (γ.zComp : ℚ)) • Psi_basis R γ) =
        ∑ T : Finset (Fin (n - 1)), ∑ γ : Composition n,
          (if γ.IsUnimodalSet T then
            coeffL α T * algebraMap ℚ R (((-1 : ℚ) ^ (T \ γ.cset).card) / (γ.zComp : ℚ))
          else 0) • Psi_basis R γ := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro γ _; by_cases hU : γ.IsUnimodalSet T
      · rw [ite_eq_left hU, ite_eq_left hU, smul_smul]
      · rw [ite_eq_right hU, ite_eq_right hU, zero_smul]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro γ _
    rw [Finset.sum_smul]
  have hkron_eq : ∀ γ : Composition n, kronecker γ = if γ = α then 1 else 0 := by
    have hsum : ∑ γ : Composition n, kronecker γ • Psi_basis R γ =
        ∑ γ : Composition n, (if γ = α then (1 : R) else 0) • Psi_basis R γ := by
      rw [← hPsi_kron, Finset.sum_eq_single α]
      · simp
      · intro γ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (Psi_sum_ext_iff).mp hsum
  calc omegaQSym R n (Psi_basis R α)
      = ∑ T : Finset (Fin (n - 1)), coeffL α T • omegaQSym R n (L_basis R n T) := by
        rw [hPsi_eq_sum_L, omegaQSym_sum]
        exact Finset.sum_congr rfl fun T _ => omegaQSym_smul R n _ _
    _ = ∑ T : Finset (Fin (n - 1)), coeffL α T •
          (∑ γ ∈ Finset.univ.filter (fun γ : Composition n => γ.IsUnimodalSet T),
            (algebraMap ℚ R (((-1 : ℚ) ^ (T \ γ.cset).card) / (γ.zComp : ℚ))) •
              (((-1 : R) ^ (n - γ.length)) • Psi_basis R γ.rev)) := by
        apply Finset.sum_congr rfl
        intro T _
        congr 1
        rw [← hL_match T, alexandersson_sulzgruber R T, omegaQSym_sum]
        exact Finset.sum_congr rfl fun γ _ => omegaQSym_smul R n _ _
    _ = ∑ γ : Composition n, kronecker γ • (((-1 : R) ^ (n - γ.length)) • Psi_basis R γ.rev) := by
        have h1 :
            ∑ T : Finset (Fin (n - 1)), coeffL α T •
              (∑ γ ∈ Finset.univ.filter (fun γ : Composition n => γ.IsUnimodalSet T),
                (algebraMap ℚ R (((-1 : ℚ) ^ (T \ γ.cset).card) / (γ.zComp : ℚ))) •
                  (((-1 : R) ^ (n - γ.length)) • Psi_basis R γ.rev)) =
            ∑ T : Finset (Fin (n - 1)), ∑ γ : Composition n,
              (if γ.IsUnimodalSet T then
                coeffL α T * algebraMap ℚ R (((-1 : ℚ) ^ (T \ γ.cset).card) / (γ.zComp : ℚ))
              else 0) • (((-1 : R) ^ (n - γ.length)) • Psi_basis R γ.rev) := by
          apply Finset.sum_congr rfl
          intro T _
          rw [Finset.smul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro γ _; by_cases hU : γ.IsUnimodalSet T
          · rw [ite_eq_left hU, ite_eq_left hU, smul_smul, smul_smul, mul_assoc]
          · rw [ite_eq_right hU, ite_eq_right hU, zero_smul]
        rw [h1, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro γ _
        rw [Finset.sum_smul]
    _ = ((-1 : R) ^ (n - α.length)) • Psi_basis R α.rev := by
        simp only [hkron_eq]
        rw [Finset.sum_eq_single α]
        · simp
        · intro γ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `ω` on power-sum symmetric functions: `ω(p_λ) = (-1)^{n - ℓ(λ)} p_λ`. -/
theorem omegaQSym_p_basis (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 0 < n)
    (lam : Partition n) :
    omegaQSym R n (p_basis R lam) = ((-1 : R) ^ (n - lam.toComp.length)) • p_basis R lam := by
  rw [p_eq_sum_Psi R lam, omegaQSym_sum, Finset.smul_sum]
  have h1 :
      ∑ α ∈ Finset.univ.filter (fun α : Composition n => α.toPartition = lam),
        omegaQSym R n (Psi_basis R α) =
      ∑ α ∈ Finset.univ.filter (fun α : Composition n => α.toPartition = lam),
        ((-1 : R) ^ (n - lam.toComp.length)) • Psi_basis R α.rev := by
    apply Finset.sum_congr rfl
    intro α hα
    rw [omegaQSym_Psi_basis R hn α]
    have hlen : α.length = lam.toComp.length := by
      have h1' : α.lambdaOf = lam.toComp := congrArg Partition.toComp (Finset.mem_filter.mp hα).2
      have h2' := α.lambdaOf_perm.length_eq
      rw [h1'] at h2'; exact h2'.symm
    rw [hlen]
  rw [h1]
  refine Finset.sum_bij (fun α _ => α.rev) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    exact (Partition.ext α.lambdaOf_rev).trans hα
  · intro a _ b _ h; rw [← a.rev_rev, ← b.rev_rev, h]
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    exact ⟨β.rev, (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Partition.ext β.lambdaOf_rev).trans hβ), β.rev_rev⟩

/-- `ω` maps symmetric functions of degree `n` into symmetric functions of degree `n`
with an explicit `p_λ`-expansion. -/
theorem omegaQSym_isSym {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 0 < n)
    {F : MvPowerSeries ℕ R} (hF : IsSym n F) :
    ∃ d : Partition n → R, omegaQSym R n F = ∑ lam : Partition n, d lam • p_basis R lam := by
  obtain ⟨c, hc⟩ := sym_eq_sum_p hF
  refine ⟨fun lam => c lam * (-1 : R) ^ (n - lam.toComp.length), ?_⟩
  rw [hc, omegaQSym_sum]
  apply Finset.sum_congr rfl
  intro lam _
  rw [omegaQSym_smul, omegaQSym_p_basis R hn lam, smul_smul]

end

end DAdderioDyck
