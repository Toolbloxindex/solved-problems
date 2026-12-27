module

public import AyyerGlauber.MarkovModel
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Triangular Pfaffian Kernel, Collision Involution, and Exterior Power Identity

Defines the skew-symmetric kernel `Ω_{i,j}` via the exact triangular recurrence Eq. (3),
the canonical matching Pfaffian `Pf(Ω_T)`, proves the exact Pfaffian Collision Involution
(unpaired adjacent-collision swap reverses sign; paired adjacent-edge deletion preserves sign),
deduces `W(S) = Pf(Ω_T)` for every subset `S ⊆ Fin L`, and proves the exact exterior-algebra
top-coefficient identity `topCoeff ((bivector A)^m) = m! * pfaffian m A`.
-/

@[expose] public section

namespace AyyerGlauber

noncomputable section

-- ============================================================================
-- 1. Extended Rate Arrays and Triangular Skew-Symmetric Kernel Ω_{i,j}
-- ============================================================================

/-- Extended sum rates `s_0 = 0`, `s_i = α_i + β_i` for `1 ≤ i ≤ L`. -/
def sExt (L : ℕ) (i : ℕ) : RateField L :=
  if h : 0 < i ∧ i ≤ L then sFrac L ⟨i - 1, by omega⟩ else 0

/-- Extended difference rates `d_0 = 0`, `d_i = α_i - β_i` for `1 ≤ i ≤ L`. -/
def dExt (L : ℕ) (i : ℕ) : RateField L :=
  if h : 0 < i ∧ i ≤ L then dFrac L ⟨i - 1, by omega⟩ else 0

lemma sExt_zero (L : ℕ) : sExt L 0 = 0 := by simp [sExt]
lemma dExt_zero (L : ℕ) : dExt L 0 = 0 := by simp [dExt]

lemma sExt_succ (L : ℕ) (i : Fin L) : sExt L (i.val + 1) = sFrac L i := by
  have h : 0 < i.val + 1 ∧ i.val + 1 ≤ L := ⟨by omega, by omega⟩
  simp [sExt, h]

lemma dExt_succ (L : ℕ) (i : Fin L) : dExt L (i.val + 1) = dFrac L i := by
  have h : 0 < i.val + 1 ∧ i.val + 1 ≤ L := ⟨by omega, by omega⟩
  simp [dExt, h]

lemma sExt_add_ne_zero (L : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ L) :
    sExt L i + sExt L j ≠ 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [sExt_zero, zero_add]
    have h : 0 < j ∧ j ≤ L := ⟨by omega, hj⟩
    simp only [sExt, dite_eq_left h]
    have hS : sSumFrac L {⟨j - 1, by omega⟩} = sFrac L ⟨j - 1, by omega⟩ := by
      simp [sSumFrac_eq]
    rw [← hS]
    exact sSumFrac_ne_zero L (Finset.singleton_nonempty _)
  · have hi' : 0 < i ∧ i ≤ L := ⟨by omega, by omega⟩
    have hj' : 0 < j ∧ j ≤ L := ⟨by omega, hj⟩
    simp only [sExt, dite_eq_left hi', dite_eq_left hj']
    have hne : (⟨i - 1, by omega⟩ : Fin L) ≠ ⟨j - 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hS : sSumFrac L ({⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩} : Finset (Fin L)) =
        sFrac L ⟨i - 1, by omega⟩ + sFrac L ⟨j - 1, by omega⟩ := by
      simp [sSumFrac_eq, Finset.sum_pair hne]
    rw [← hS]
    exact sSumFrac_ne_zero L (by simp)

/-- Upper-triangular kernel `Ω_{i,j}` (`0 ≤ i < j ≤ L`) defined by well-founded recursion
on `i + j` using Eq. (3). -/
def omegaUpper (L : ℕ) (i j : ℕ) : RateField L :=
  if i < j ∧ j ≤ L then
    (sExt L i + sExt L j)⁻¹ *
      (dExt L i * (if i = 0 then 0 else omegaUpper L (i - 1) j) +
       dExt L j * (if i = j - 1 then 1 else omegaUpper L i (j - 1)))
  else 0
termination_by i + j
decreasing_by
  · omega
  · omega

/-- Full skew-symmetric kernel `Ω_{i,j}` on `0, ..., L`. -/
def omega (L : ℕ) (i j : ℕ) : RateField L :=
  if i < j then omegaUpper L i j
  else if j < i then - omegaUpper L j i
  else 0

/-- Upper-triangular kernel with diagonal boundary value `U_{i,i} = 1`. -/
def omegaU (L : ℕ) (i j : ℕ) : RateField L :=
  if i = j then 1 else omega L i j

lemma omega_of_lt (L : ℕ) {i j : ℕ} (h : i < j) : omega L i j = omegaUpper L i j := by
  simp [omega, h]

lemma omega_diag (L : ℕ) (i : ℕ) : omega L i i = 0 := by
  simp [omega]

lemma omega_skew (L : ℕ) (i j : ℕ) : omega L j i = - omega L i j := by
  unfold omega
  by_cases h1 : i < j
  · have h2 : ¬ j < i := by omega
    simp [h1, h2]
  · by_cases h2 : j < i
    · simp [h1, h2]
    · simp [h1, h2]

lemma omegaU_diag (L : ℕ) (i : ℕ) : omegaU L i i = 1 := by
  simp [omegaU]

lemma omegaU_of_lt (L : ℕ) {i j : ℕ} (h : i < j) : omegaU L i j = omega L i j := by
  have hne : i ≠ j := by omega
  simp [omegaU, hne]

/-- Exact triangular recurrence Eq. (3) for `Ω_{i,j}` (`0 ≤ i < j ≤ L`). -/
theorem omega_recurrence (L : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ L) :
    (sExt L i + sExt L j) * omega L i j =
      dExt L i * omega L (i - 1) j + dExt L j * omegaU L i (j - 1) := by
  rw [omega_of_lt L hij]
  conv_lhs => rw [omegaUpper]
  rw [ite_eq_left ⟨hij, hj⟩, ← mul_assoc, mul_inv_cancel₀ (sExt_add_ne_zero L hij hj), one_mul]
  congr 1
  · by_cases hi : i = 0
    · subst hi; simp [dExt_zero]
    · rw [ite_eq_right hi, omega_of_lt L (by omega)]
  · by_cases he : i = j - 1
    · rw [ite_eq_left he, ← he, omegaU_diag]
    · rw [ite_eq_right he, omegaU_of_lt L (by omega), omega_of_lt L (by omega)]

-- ============================================================================
-- 2. Canonical Matchings, Block Permutations, and Pfaffian
-- ============================================================================

/-- Left endpoint slot `2k` in `Fin (2 * m)`. -/
def evenIdx {m : ℕ} (k : Fin m) : Fin (2 * m) := ⟨2 * k.val, by omega⟩

lemma perm_apply_inv {α : Type*} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x :=
  π.apply_symm_apply x

lemma perm_inv_apply {α : Type*} (π : Equiv.Perm α) (x : α) : π⁻¹ (π x) = x :=
  π.symm_apply_apply x

/-- Right endpoint slot `2k + 1` in `Fin (2 * m)`. -/
def oddIdx {m : ℕ} (k : Fin m) : Fin (2 * m) := ⟨2 * k.val + 1, by omega⟩

lemma evenIdx_injective (m : ℕ) : Function.Injective (@evenIdx m) := by
  intro i j h
  have hv : (evenIdx i).val = (evenIdx j).val := congrArg Fin.val h
  dsimp [evenIdx] at hv
  exact Fin.ext (by omega)

lemma oddIdx_injective (m : ℕ) : Function.Injective (@oddIdx m) := by
  intro i j h
  have hv : (oddIdx i).val = (oddIdx j).val := congrArg Fin.val h
  dsimp [oddIdx] at hv
  exact Fin.ext (by omega)

lemma evenIdx_ne_oddIdx {m : ℕ} (i j : Fin m) : evenIdx i ≠ oddIdx j := by
  intro h
  have hv : (evenIdx i).val = (oddIdx j).val := congrArg Fin.val h
  dsimp [evenIdx, oddIdx] at hv
  omega

/-- A permutation `σ` of `Fin (2 * m)` is edge-ordered if `σ(2k) < σ(2k + 1)` for all `k`. -/
def IsEdgeOrdered {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Prop :=
  ∀ k : Fin m, σ (evenIdx k) < σ (oddIdx k)

/-- A canonical matching is an edge-ordered permutation with strictly increasing left endpoints. -/
def IsCanonicalMatching {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Prop :=
  IsEdgeOrdered σ ∧ StrictMono (fun k : Fin m => σ (evenIdx k))

instance instDecidablePredIsEdgeOrdered (m : ℕ) :
    DecidablePred (@IsEdgeOrdered m) := by
  intro σ; unfold IsEdgeOrdered; infer_instance

instance instDecidablePredIsCanonicalMatching (m : ℕ) :
    DecidablePred (@IsCanonicalMatching m) := by
  intro σ
  unfold IsCanonicalMatching
  haveI : Decidable (StrictMono (fun k : Fin m => σ (evenIdx k))) :=
    decidable_of_iff (∀ i j : Fin m, i < j → σ (evenIdx i) < σ (evenIdx j)) Iff.rfl
  infer_instance

/-- Finite set of all canonical matchings on `Fin (2 * m)`. -/
def canonicalMatchings (m : ℕ) : Finset (Equiv.Perm (Fin (2 * m))) :=
  Finset.univ.filter IsCanonicalMatching

/-- Product of matrix entries along the `m` edges of `σ`. -/
def edgeProd {R : Type*} [CommRing R] (m : ℕ)
    (A : Fin (2 * m) → Fin (2 * m) → R) (σ : Equiv.Perm (Fin (2 * m))) : R :=
  ∏ k : Fin m, A (σ (evenIdx k)) (σ (oddIdx k))

/-- Canonical matching Pfaffian `Pf(A) = ∑_{σ ∈ M_m} sgn(σ) ∏_{k} A_{σ(2k), σ(2k+1)}`. -/
def pfaffian {R : Type*} [CommRing R] (m : ℕ)
    (A : Fin (2 * m) → Fin (2 * m) → R) : R :=
  ∑ σ ∈ canonicalMatchings m, (Equiv.Perm.sign σ : R) * edgeProd m A σ

lemma pfaffian_zero {R : Type*} [CommRing R] (A : Fin 0 → Fin 0 → R) :
    pfaffian 0 A = 1 := by
  have h1 : canonicalMatchings 0 = {1} := by
    ext σ
    simp only [canonicalMatchings, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro _; exact Equiv.ext fun x => x.elim0
    · intro h; subst h; exact ⟨fun k => k.elim0, fun i => i.elim0⟩
  simp [pfaffian, h1, edgeProd]

lemma pfaffian_one {R : Type*} [CommRing R] (A : Fin 2 → Fin 2 → R) :
    pfaffian 1 A = A 0 1 := by
  have h1 : canonicalMatchings 1 = {1} := by
    ext σ
    simp only [canonicalMatchings, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro ⟨hord, _⟩
      have h01 : σ 0 < σ 1 := hord ⟨0, by omega⟩
      have hv0 : (σ 0).val < (σ 1).val := h01
      have hlt0 : (σ 0).val < 2 := (σ 0).isLt
      have hlt1 : (σ 1).val < 2 := (σ 1).isLt
      refine Equiv.ext fun x => ?_
      fin_cases x
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
    · intro h; subst h
      refine ⟨fun k => ?_, fun i j hij => ?_⟩
      · fin_cases k; decide
      · fin_cases i; fin_cases j; exact absurd hij (by decide)
  simp [pfaffian, h1, edgeProd, evenIdx, oddIdx]

/-- Block permutation lifting `π : Perm (Fin m)` to `Perm (Fin (2 * m))` by permuting pairs
`(2k, 2k+1)`. -/
def blockPermFun {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin (2 * m)) : Fin (2 * m) :=
  if x.val % 2 = 0 then evenIdx (π ⟨x.val / 2, by omega⟩)
  else oddIdx (π ⟨x.val / 2, by omega⟩)

lemma blockPermFun_even {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    blockPermFun π (evenIdx k) = evenIdx (π k) := by
  unfold blockPermFun evenIdx
  have hmod : (2 * k.val) % 2 = 0 := by omega
  have hdiv : (2 * k.val) / 2 = k.val := by omega
  simp [hmod, hdiv]

lemma blockPermFun_odd {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    blockPermFun π (oddIdx k) = oddIdx (π k) := by
  unfold blockPermFun oddIdx
  have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
  simp [hdiv]

lemma blockPermFun_comp {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) (x : Fin (2 * m)) :
    blockPermFun (π₁ * π₂) x = blockPermFun π₁ (blockPermFun π₂ x) := by
  rcases Nat.even_or_odd' x.val with ⟨k, hk | hk⟩
  · have hx : x = evenIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [evenIdx]; omega)
    rw [hx]
    simp [blockPermFun_even]
  · have hx : x = oddIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [oddIdx]; omega)
    rw [hx]
    simp [blockPermFun_odd]

lemma blockPermFun_one {m : ℕ} (x : Fin (2 * m)) :
    blockPermFun (1 : Equiv.Perm (Fin m)) x = x := by
  rcases Nat.even_or_odd' x.val with ⟨k, hk | hk⟩
  · have hx : x = evenIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [evenIdx]; omega)
    rw [hx]; simp [blockPermFun_even]
  · have hx : x = oddIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [oddIdx]; omega)
    rw [hx]; simp [blockPermFun_odd]

/-- Group homomorphism `blockPerm : Perm (Fin m) →* Perm (Fin (2 * m))`. -/
def blockPerm {m : ℕ} : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (2 * m)) where
  toFun π :=
    ⟨blockPermFun π, blockPermFun π⁻¹,
      fun x => by rw [← blockPermFun_comp, inv_mul_cancel, blockPermFun_one],
      fun x => by rw [← blockPermFun_comp, mul_inv_cancel, blockPermFun_one]⟩
  map_one' := Equiv.ext fun x => blockPermFun_one x
  map_mul' π₁ π₂ := Equiv.ext fun x => blockPermFun_comp π₁ π₂ x

lemma blockPerm_even {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    blockPerm π (evenIdx k) = evenIdx (π k) := blockPermFun_even π k

lemma blockPerm_odd {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    blockPerm π (oddIdx k) = oddIdx (π k) := blockPermFun_odd π k

lemma blockPerm_swap {m : ℕ} (i j : Fin m) :
    blockPerm (Equiv.swap i j) =
      Equiv.swap (evenIdx i) (evenIdx j) * Equiv.swap (oddIdx i) (oddIdx j) := by
  refine Equiv.ext fun x => ?_
  rcases Nat.even_or_odd' x.val with ⟨k, hk | hk⟩
  · have hx : x = evenIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [evenIdx]; omega)
    rw [hx, blockPerm_even]
    have hne1 : evenIdx ⟨k, by omega⟩ ≠ oddIdx i := evenIdx_ne_oddIdx _ _
    have hne2 : evenIdx ⟨k, by omega⟩ ≠ oddIdx j := evenIdx_ne_oddIdx _ _
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    by_cases hki : (⟨k, by omega⟩ : Fin m) = i
    · subst hki; simp
    · by_cases hkj : (⟨k, by omega⟩ : Fin m) = j
      · subst hkj; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => hki (evenIdx_injective m h))
          (fun h => hkj (evenIdx_injective m h))]
  · have hx : x = oddIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [oddIdx]; omega)
    rw [hx, blockPerm_odd, Equiv.Perm.mul_apply]
    by_cases hki : (⟨k, by omega⟩ : Fin m) = i
    · rw [hki, Equiv.swap_apply_left, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx i j).symm
        (evenIdx_ne_oddIdx j j).symm]
    · by_cases hkj : (⟨k, by omega⟩ : Fin m) = j
      · rw [hkj, Equiv.swap_apply_right, Equiv.swap_apply_right]
        rw [Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx i i).symm
          (evenIdx_ne_oddIdx j i).symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => hki (oddIdx_injective m h))
          (fun h => hkj (oddIdx_injective m h))]
        rw [Equiv.swap_apply_of_ne_of_ne (evenIdx_ne_oddIdx i _).symm
          (evenIdx_ne_oddIdx j _).symm]

/-- Every permutation of `m` pairs is an even permutation on `Fin (2 * m)`. -/
theorem sign_blockPerm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (blockPerm π) = 1 := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [map_mul, map_mul, ih, mul_one, blockPerm_swap, map_mul]
    have h1 : evenIdx x ≠ evenIdx y := fun h => hxy (evenIdx_injective m h)
    have h2 : oddIdx x ≠ oddIdx y := fun h => hxy (oddIdx_injective m h)
    rw [Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]
    rfl

lemma edgeProd_mul_blockPerm {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin (2 * m) → Fin (2 * m) → R)
    (σ : Equiv.Perm (Fin (2 * m))) (π : Equiv.Perm (Fin m)) :
    edgeProd m A (σ * blockPerm π) = edgeProd m A σ := by
  unfold edgeProd
  refine Fintype.prod_equiv π _ _ ?_
  intro k
  simp [Equiv.Perm.mul_apply, blockPerm_even, blockPerm_odd]

/-- Unique edge-sorting permutation making `k ↦ σ (evenIdx (sortPerm σ k))` strictly increasing. -/
def sortPerm {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin m) :=
  let f : Fin m → Fin (2 * m) := fun k => σ (evenIdx k)
  have hf : Function.Injective f := σ.injective.comp (evenIdx_injective m)
  let S : Finset (Fin (2 * m)) := Finset.univ.image f
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let eOrd : Fin m ≃o S := S.orderIsoOfFin hcard
  let eImg : Fin m ≃ S := Equiv.ofBijective (fun k => ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by
       obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
       exact ⟨k, rfl⟩⟩
  eOrd.toEquiv.trans eImg.symm

lemma sortPerm_strictMono {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    StrictMono (fun k : Fin m => σ (evenIdx (sortPerm σ k))) := by
  intro i j hij
  unfold sortPerm
  dsimp only [Equiv.trans_apply]
  set f : Fin m → Fin (2 * m) := fun k => σ (evenIdx k)
  have hf : Function.Injective f := σ.injective.comp (evenIdx_injective m)
  set S : Finset (Fin (2 * m)) := Finset.univ.image f
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  set eOrd : Fin m ≃o S := S.orderIsoOfFin hcard
  set eImg : Fin m ≃ S := Equiv.ofBijective
    (fun k => ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by
       obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
       exact ⟨k, rfl⟩⟩
  have heq : ∀ k : Fin m, f (eImg.symm (eOrd k)) = (eOrd k).val := fun k =>
    congrArg Subtype.val (eImg.apply_symm_apply (eOrd k))
  change f (eImg.symm (eOrd i)) < f (eImg.symm (eOrd j))
  rw [heq i, heq j]
  exact eOrd.strictMono hij

/-- Canonicalize an edge-ordered permutation by sorting its edges by left endpoints. -/
def canon {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin (2 * m)) :=
  σ * blockPerm (sortPerm σ)

lemma sign_canon {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm.sign (canon σ) = Equiv.Perm.sign σ := by
  rw [canon, map_mul, sign_blockPerm, mul_one]

lemma edgeProd_canon {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin (2 * m) → Fin (2 * m) → R) (σ : Equiv.Perm (Fin (2 * m))) :
    edgeProd m A (canon σ) = edgeProd m A σ :=
  edgeProd_mul_blockPerm A σ (sortPerm σ)

lemma isCanonicalMatching_canon {m : ℕ} {σ : Equiv.Perm (Fin (2 * m))}
    (hord : IsEdgeOrdered σ) : IsCanonicalMatching (canon σ) := by
  refine ⟨?_, ?_⟩
  · intro k
    simp only [canon, Equiv.Perm.mul_apply, blockPerm_even, blockPerm_odd]
    exact hord (sortPerm σ k)
  · intro i j hij
    simp only [canon, Equiv.Perm.mul_apply, blockPerm_even]
    exact sortPerm_strictMono σ hij

lemma strictMono_perm_eq_one {n : ℕ} {π : Equiv.Perm (Fin n)} (h : StrictMono π) :
    π = 1 := by
  have hle : ∀ (f : Fin n → Fin n), StrictMono f → ∀ k : Fin n, k.val ≤ (f k).val := by
    intro f hf k
    rcases k with ⟨v, hv⟩
    induction v with
    | zero => exact Nat.zero_le _
    | succ v ih =>
      have h1 : v ≤ (f ⟨v, by omega⟩).val := ih (by omega)
      have h2 : (f ⟨v, by omega⟩).val < (f ⟨v + 1, hv⟩).val :=
        hf (show (⟨v, by omega⟩ : Fin n) < ⟨v + 1, hv⟩ by simp)
      show v + 1 ≤ (f ⟨v + 1, hv⟩).val
      omega
  have hinv : StrictMono (fun k => π⁻¹ k) := by
    intro a b hab
    by_contra hnot
    have hle' : π⁻¹ b ≤ π⁻¹ a := le_of_not_gt hnot
    have hba : b ≤ a := by
      have := h.monotone hle'
      rwa [perm_apply_inv, perm_apply_inv] at this
    exact not_le_of_gt hab hba
  refine Equiv.ext fun k => Fin.ext ?_
  have h1 : k.val ≤ (π k).val := hle π h k
  have h2 : (π k).val ≤ (π⁻¹ (π k)).val := hle (fun x => π⁻¹ x) hinv (π k)
  rw [perm_inv_apply] at h2
  exact le_antisymm h2 h1

lemma canonicalMatching_eq_of_mul_blockPerm {m : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin (2 * m))}
    (h1 : IsCanonicalMatching σ₁) (h2 : IsCanonicalMatching σ₂)
    {π : Equiv.Perm (Fin m)} (heq : σ₁ = σ₂ * blockPerm π) :
    σ₁ = σ₂ := by
  have hπ : π = 1 := by
    have hmono1 : StrictMono (fun k : Fin m => σ₂ (evenIdx (π k))) := by
      intro i j hij
      have := h1.2 hij
      simpa [heq, Equiv.Perm.mul_apply, blockPerm_even] using this
    have hπmono : StrictMono π := by
      intro i j hij
      exact h2.2.lt_iff_lt.mp (hmono1 hij)
    exact strictMono_perm_eq_one hπmono
  rw [heq, hπ, map_one, mul_one]

lemma canon_eq_self_of_canonical {m : ℕ} {σ : Equiv.Perm (Fin (2 * m))}
    (h : IsCanonicalMatching σ) : canon σ = σ :=
  canonicalMatching_eq_of_mul_blockPerm (isCanonicalMatching_canon h.1) h rfl

lemma canon_mul_blockPerm {m : ℕ} {σ : Equiv.Perm (Fin (2 * m))}
    (hord : IsEdgeOrdered σ) (π : Equiv.Perm (Fin m)) :
    canon (σ * blockPerm π) = canon σ := by
  have hord' : IsEdgeOrdered (σ * blockPerm π) := by
    intro k
    simp only [Equiv.Perm.mul_apply, blockPerm_even, blockPerm_odd]
    exact hord (π k)
  refine canonicalMatching_eq_of_mul_blockPerm
    (isCanonicalMatching_canon hord') (isCanonicalMatching_canon hord)
    (π := (sortPerm σ)⁻¹ * π * sortPerm (σ * blockPerm π)) ?_
  simp only [canon, map_mul, map_inv, mul_assoc]
  rw [← mul_assoc (blockPerm (sortPerm σ)), mul_inv_cancel, one_mul]

/-- Unique edge-ordered factorization: every edge-ordered permutation uniquely factors as
`τ * blockPerm π` with `τ ∈ canonicalMatchings m` and `π : Perm (Fin m)`. -/
def edgeOrderedEquiv (m : ℕ) :
    { σ : Equiv.Perm (Fin (2 * m)) // IsEdgeOrdered σ } ≃
      { τ : Equiv.Perm (Fin (2 * m)) // IsCanonicalMatching τ } × Equiv.Perm (Fin m) where
  toFun σ := (⟨canon σ.1, isCanonicalMatching_canon σ.2⟩, (sortPerm σ.1)⁻¹)
  invFun p :=
    ⟨p.1.1 * blockPerm p.2, fun k => by
      simp only [Equiv.Perm.mul_apply, blockPerm_even, blockPerm_odd]
      exact p.1.2.1 (p.2 k)⟩
  left_inv σ := by
    apply Subtype.ext
    simp [canon, mul_assoc]
  right_inv p := by
    rcases p with ⟨⟨τ, hτ⟩, π⟩
    have hcan : canon (τ * blockPerm π) = τ := by
      rw [canon_mul_blockPerm hτ.1, canon_eq_self_of_canonical hτ]
    have hsp : sortPerm (τ * blockPerm π) = π⁻¹ := by
      have hmul : τ * blockPerm π * blockPerm (sortPerm (τ * blockPerm π)) = τ := hcan
      have hbp : blockPerm (π * sortPerm (τ * blockPerm π)) = 1 := by
        rw [map_mul]
        apply mul_left_cancel (a := τ)
        rw [← mul_assoc, hmul, mul_one]
      have hid : π * sortPerm (τ * blockPerm π) = 1 := by
        refine Equiv.ext fun k => ?_
        have := congrArg (fun e : Equiv.Perm (Fin (2 * m)) => e (evenIdx k)) hbp
        simp only [blockPerm_even, Equiv.Perm.one_apply] at this
        exact evenIdx_injective m this
      exact eq_inv_of_mul_eq_one_right hid
    apply Prod.ext
    · exact Subtype.ext hcan
    · simp [hsp]

-- ============================================================================
-- 3. Exact Pfaffian Collision Involution
-- ============================================================================

/-- Edge product with the unique edge containing vertex `a` lowered via Eq. (3). -/
def loweredEdgeProd {K : Type*} [CommRing K] {m : ℕ}
    (Ω U : ℕ → ℕ → K) (T : Fin (2 * m) → ℕ)
    (σ : Equiv.Perm (Fin (2 * m))) (a : Fin (2 * m)) : K :=
  ∏ k : Fin m,
    if σ (evenIdx k) = a then Ω (T a - 1) (T (σ (oddIdx k)))
    else if σ (oddIdx k) = a then U (T (σ (evenIdx k))) (T a - 1)
    else Ω (T (σ (evenIdx k))) (T (σ (oddIdx k)))

lemma loweredEdgeProd_mul_blockPerm {K : Type*} [CommRing K] {m : ℕ}
    (Ω U : ℕ → ℕ → K) (T : Fin (2 * m) → ℕ)
    (σ : Equiv.Perm (Fin (2 * m))) (π : Equiv.Perm (Fin m)) (a : Fin (2 * m)) :
    loweredEdgeProd Ω U T (σ * blockPerm π) a = loweredEdgeProd Ω U T σ a := by
  unfold loweredEdgeProd
  refine Fintype.prod_equiv π _ _ ?_
  intro k
  simp [Equiv.Perm.mul_apply, blockPerm_even, blockPerm_odd]

lemma loweredEdgeProd_canon {K : Type*} [CommRing K] {m : ℕ}
    (Ω U : ℕ → ℕ → K) (T : Fin (2 * m) → ℕ)
    (σ : Equiv.Perm (Fin (2 * m))) (a : Fin (2 * m)) :
    loweredEdgeProd Ω U T (canon σ) a = loweredEdgeProd Ω U T σ a :=
  loweredEdgeProd_mul_blockPerm Ω U T σ (sortPerm σ) a

/-- Step 3.1: Distributing `∑_a s(T a)` over edges of every canonical matching via Eq. (3). -/
lemma sum_s_mul_pfaffian {K : Type*} [CommRing K] {m L : ℕ}
    (s d : ℕ → K) (Ω U : ℕ → ℕ → K)
    (hrec : ∀ i j, i < j → j ≤ L →
      (s i + s j) * Ω i j = d i * Ω (i - 1) j + d j * U i (j - 1))
    (T : Fin (2 * m) → ℕ) (hT : StrictMono T) (hTle : ∀ a, T a ≤ L) :
    (∑ a : Fin (2 * m), s (T a)) * pfaffian m (fun u v => Ω (T u) (T v)) =
      ∑ a : Fin (2 * m), d (T a) *
        ∑ σ ∈ canonicalMatchings m,
          (Equiv.Perm.sign σ : K) * loweredEdgeProd Ω U T σ a := by
  unfold pfaffian
  rw [Finset.mul_sum]
  have hsingle : ∀ σ ∈ canonicalMatchings m,
      (∑ a : Fin (2 * m), s (T a)) *
        ((Equiv.Perm.sign σ : K) * edgeProd m (fun u v => Ω (T u) (T v)) σ) =
      ∑ a : Fin (2 * m),
        d (T a) * ((Equiv.Perm.sign σ : K) * loweredEdgeProd Ω U T σ a) := by
    intro σ hσ
    have hord : IsEdgeOrdered σ := (Finset.mem_filter.mp hσ).2.1
    have hsum_edges :
        (∑ a : Fin (2 * m), s (T a)) =
          ∑ k : Fin m, (s (T (σ (evenIdx k))) + s (T (σ (oddIdx k)))) := by
      rw [← Fintype.sum_equiv σ (fun x => s (T (σ x))) (fun a => s (T a)) (fun _ => rfl)]
      let eSplit : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
        { toFun := fun x => match x with | Sum.inl k => evenIdx k | Sum.inr k => oddIdx k
          invFun := fun x =>
            if x.val % 2 = 0 then Sum.inl ⟨x.val / 2, by omega⟩
            else Sum.inr ⟨x.val / 2, by omega⟩
          left_inv := fun x => by
            cases x with
            | inl k => simp [evenIdx]
            | inr k =>
              have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
              simp [oddIdx, hdiv]
          right_inv := fun x => by
            rcases Nat.even_or_odd' x.val with ⟨k, hk | hk⟩
            · have hmod : x.val % 2 = 0 := by omega
              simp only [hmod, ↓reduceIte, evenIdx]
              exact Fin.ext (by dsimp; omega)
            · have hmod : x.val % 2 ≠ 0 := by omega
              simp only [hmod, ↓reduceIte, oddIdx]
              exact Fin.ext (by dsimp; omega) }
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_sum_type,
        ← Finset.sum_add_distrib]
      rfl
    have hprod_split :
        (∑ k : Fin m, (s (T (σ (evenIdx k))) + s (T (σ (oddIdx k))))) *
          edgeProd m (fun u v => Ω (T u) (T v)) σ =
        ∑ k : Fin m,
          (d (T (σ (evenIdx k))) * loweredEdgeProd Ω U T σ (σ (evenIdx k)) +
           d (T (σ (oddIdx k))) * loweredEdgeProd Ω U T σ (σ (oddIdx k))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k _
      unfold edgeProd
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ← mul_assoc]
      have hlt : T (σ (evenIdx k)) < T (σ (oddIdx k)) := hT (hord k)
      rw [hrec _ _ hlt (hTle _), add_mul]
      have hleft :
          d (T (σ (evenIdx k))) * Ω (T (σ (evenIdx k)) - 1) (T (σ (oddIdx k))) *
            ∏ j ∈ Finset.univ.erase k, Ω (T (σ (evenIdx j))) (T (σ (oddIdx j))) =
          d (T (σ (evenIdx k))) * loweredEdgeProd Ω U T σ (σ (evenIdx k)) := by
        rw [mul_assoc]; congr 1
        unfold loweredEdgeProd
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        have hne1 : σ (evenIdx j) ≠ σ (evenIdx k) :=
          fun h => hjk (evenIdx_injective m (σ.injective h))
        have hne2 : σ (oddIdx j) ≠ σ (evenIdx k) :=
          fun h => (evenIdx_ne_oddIdx k j) (σ.injective h).symm
        simp [hne1, hne2]
      have hright :
          d (T (σ (oddIdx k))) * U (T (σ (evenIdx k))) (T (σ (oddIdx k)) - 1) *
            ∏ j ∈ Finset.univ.erase k, Ω (T (σ (evenIdx j))) (T (σ (oddIdx j))) =
          d (T (σ (oddIdx k))) * loweredEdgeProd Ω U T σ (σ (oddIdx k)) := by
        rw [mul_assoc]; congr 1
        unfold loweredEdgeProd
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        have hne0 : σ (evenIdx k) ≠ σ (oddIdx k) :=
          fun h => (evenIdx_ne_oddIdx k k) (σ.injective h)
        simp only [hne0, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        have hne1 : σ (evenIdx j) ≠ σ (oddIdx k) :=
          fun h => (evenIdx_ne_oddIdx j k) (σ.injective h)
        have hne2 : σ (oddIdx j) ≠ σ (oddIdx k) :=
          fun h => hjk (oddIdx_injective m (σ.injective h))
        simp [hne1, hne2]
      rw [hleft, hright]
    have hsum_back :
        (∑ a : Fin (2 * m), d (T a) * loweredEdgeProd Ω U T σ a) =
          ∑ k : Fin m,
            (d (T (σ (evenIdx k))) * loweredEdgeProd Ω U T σ (σ (evenIdx k)) +
             d (T (σ (oddIdx k))) * loweredEdgeProd Ω U T σ (σ (oddIdx k))) := by
      rw [← Fintype.sum_equiv σ (fun x => d (T (σ x)) * loweredEdgeProd Ω U T σ (σ x))
        (fun a => d (T a) * loweredEdgeProd Ω U T σ a) (fun _ => rfl)]
      let eSplit : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
        { toFun := fun x => match x with | Sum.inl k => evenIdx k | Sum.inr k => oddIdx k
          invFun := fun x =>
            if x.val % 2 = 0 then Sum.inl ⟨x.val / 2, by omega⟩
            else Sum.inr ⟨x.val / 2, by omega⟩
          left_inv := fun x => by
            cases x with
            | inl k => simp [evenIdx]
            | inr k =>
              have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
              simp [oddIdx, hdiv]
          right_inv := fun x => by
            rcases Nat.even_or_odd' x.val with ⟨k, hk | hk⟩
            · have hmod : x.val % 2 = 0 := by omega
              simp only [hmod, ↓reduceIte, evenIdx]; exact Fin.ext (by dsimp; omega)
            · have hmod : x.val % 2 ≠ 0 := by omega
              simp only [hmod, ↓reduceIte, oddIdx]; exact Fin.ext (by dsimp; omega) }
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_sum_type,
        ← Finset.sum_add_distrib]
      rfl
    calc
      (∑ a : Fin (2 * m), s (T a)) *
          ((Equiv.Perm.sign σ : K) * edgeProd m (fun u v => Ω (T u) (T v)) σ)
          = (Equiv.Perm.sign σ : K) *
              ((∑ k : Fin m, (s (T (σ (evenIdx k))) + s (T (σ (oddIdx k))))) *
                edgeProd m (fun u v => Ω (T u) (T v)) σ) := by
            rw [hsum_edges]; ring
      _ = (Equiv.Perm.sign σ : K) *
            ∑ a : Fin (2 * m), d (T a) * loweredEdgeProd Ω U T σ a := by
            rw [hprod_split, ← hsum_back]
      _ = ∑ a : Fin (2 * m),
            d (T a) * ((Equiv.Perm.sign σ : K) * loweredEdgeProd Ω U T σ a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro a _; ring
  rw [Finset.sum_congr rfl hsingle, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]

/-- Step 3.2 (No Collision): if `T a - 1` is absent from `T`, lowering `a` updates `T` in place. -/
lemma no_collision_sum {K : Type*} [CommRing K] {m : ℕ}
    (Ω U : ℕ → ℕ → K) (hU : ∀ i j, i < j → U i j = Ω i j)
    (T : Fin (2 * m) → ℕ) (a : Fin (2 * m))
    (hnocoll : ∀ b : Fin (2 * m), b < a → T b < T a - 1) :
    (∑ σ ∈ canonicalMatchings m,
      (Equiv.Perm.sign σ : K) * loweredEdgeProd Ω U T σ a) =
      pfaffian m (fun u v => Ω (Function.update T a (T a - 1) u)
        (Function.update T a (T a - 1) v)) := by
  unfold pfaffian
  refine Finset.sum_congr rfl ?_
  intro σ hσ
  congr 1
  have hord : IsEdgeOrdered σ := (Finset.mem_filter.mp hσ).2.1
  unfold loweredEdgeProd edgeProd
  refine Finset.prod_congr rfl ?_
  intro k _
  by_cases h1 : σ (evenIdx k) = a
  · have h2 : σ (oddIdx k) ≠ a := by
      intro h; exact (ne_of_lt (hord k)) (h1.trans h.symm)
    simp [h1, h2, Function.update]
  · by_cases h2 : σ (oddIdx k) = a
    · have hlt : σ (evenIdx k) < a := h2 ▸ hord k
      rw [ite_eq_right h1, ite_eq_left h2, hU _ _ (hnocoll _ hlt)]
      simp [h1, h2, Function.update]
    · simp [h1, h2, Function.update]

/-- Predicate that a matching pairs adjacent slots `a'` and `a` together as an edge. -/
def pairsAdj {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (a' a : Fin (2 * m)) : Prop :=
  ∃ k : Fin m, σ (evenIdx k) = a' ∧ σ (oddIdx k) = a

instance instDecidablePairsAdj {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (a' a : Fin (2 * m)) :
    Decidable (pairsAdj σ a' a) := by
  unfold pairsAdj; infer_instance

/-- Step 3.3 (Collision, Unpaired Matchings): swapping adjacent collision sites `a'` and `a`
gives a fixed-point-free sign-reversing involution on unpaired canonical matchings that preserves
the lowered edge product, hence the unpaired sum vanishes identically. -/
theorem unpaired_collision_sum_zero {K : Type*} [CommRing K] {m : ℕ}
    (Ω U : ℕ → ℕ → K) (hU : ∀ i j, i < j → U i j = Ω i j)
    (T : Fin (2 * m) → ℕ) (hT : StrictMono T)
    (a' a : Fin (2 * m)) (hadj : a'.val + 1 = a.val) (hTadj : T a' = T a - 1) :
    (∑ σ ∈ (canonicalMatchings m).filter (fun σ => ¬ pairsAdj σ a' a),
      (Equiv.Perm.sign σ : K) * loweredEdgeProd Ω U T σ a) = 0 := by
  have hne_aa : a' ≠ a := by intro h; have := congrArg Fin.val h; omega
  have hswap_ord : ∀ σ, IsCanonicalMatching σ → ¬ pairsAdj σ a' a →
      IsEdgeOrdered (Equiv.swap a' a * σ) := by
    intro σ hσ hnp k
    have hlt : σ (evenIdx k) < σ (oddIdx k) := hσ.1 k
    change Equiv.swap a' a (σ (evenIdx k)) < Equiv.swap a' a (σ (oddIdx k))
    have hnotboth : ¬ (σ (evenIdx k) = a' ∧ σ (oddIdx k) = a) :=
      fun h => hnp ⟨k, h.1, h.2⟩
    have h1 : (σ (evenIdx k)).val < (σ (oddIdx k)).val := hlt
    by_cases he1 : σ (evenIdx k) = a'
    · have ho1 : σ (oddIdx k) ≠ a := fun h => hnotboth ⟨he1, h⟩
      have ho2 : σ (oddIdx k) ≠ a' := ne_of_gt (he1 ▸ hlt)
      rw [he1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ho2 ho1]
      have hne_val : (σ (oddIdx k)).val ≠ a.val := fun h => ho1 (Fin.ext h)
      have hv1 : a'.val < (σ (oddIdx k)).val := he1 ▸ h1
      exact show a.val < (σ (oddIdx k)).val by omega
    · by_cases he2 : σ (evenIdx k) = a
      · have ho1 : σ (oddIdx k) ≠ a' := by
          intro h; have := congrArg Fin.val (he2.symm); have := congrArg Fin.val h; omega
        have ho2 : σ (oddIdx k) ≠ a := ne_of_gt (he2 ▸ hlt)
        rw [he2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ho1 ho2]
        have hv1 : a.val < (σ (oddIdx k)).val := he2 ▸ h1
        exact show a'.val < (σ (oddIdx k)).val by omega
      · rw [Equiv.swap_apply_of_ne_of_ne he1 he2]
        by_cases ho1 : σ (oddIdx k) = a'
        · rw [ho1, Equiv.swap_apply_left]
          have hv1 : (σ (evenIdx k)).val < a'.val := ho1 ▸ h1
          exact show (σ (evenIdx k)).val < a.val by omega
        · by_cases ho2 : σ (oddIdx k) = a
          · rw [ho2, Equiv.swap_apply_right]
            have hne_val : (σ (evenIdx k)).val ≠ a'.val := fun h => he1 (Fin.ext h)
            have hv1 : (σ (evenIdx k)).val < a.val := ho2 ▸ h1
            exact show (σ (evenIdx k)).val < a'.val by omega
          · rw [Equiv.swap_apply_of_ne_of_ne ho1 ho2]
            exact hlt
  let g : Equiv.Perm (Fin (2 * m)) → Equiv.Perm (Fin (2 * m)) :=
    fun σ => canon (Equiv.swap a' a * σ)
  have hmem : ∀ σ ∈ (canonicalMatchings m).filter (fun σ => ¬ pairsAdj σ a' a),
      g σ ∈ (canonicalMatchings m).filter (fun σ => ¬ pairsAdj σ a' a) := by
    intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hcan, hnp⟩
    have hcm : IsCanonicalMatching σ := (Finset.mem_filter.mp hcan).2
    have hord := hswap_ord σ hcm hnp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isCanonicalMatching_canon hord⟩, ?_⟩
    rintro ⟨k, hk1, hk2⟩
    simp only [g, canon, Equiv.Perm.mul_apply, blockPerm_even, blockPerm_odd] at hk1 hk2
    have he : σ (evenIdx (sortPerm (Equiv.swap a' a * σ) k)) = a := by
      have := congrArg (Equiv.swap a' a) hk1
      simpa using this
    have ho : σ (oddIdx (sortPerm (Equiv.swap a' a * σ) k)) = a' := by
      have := congrArg (Equiv.swap a' a) hk2
      simpa using this
    have hlt := hcm.1 (sortPerm (Equiv.swap a' a * σ) k)
    rw [he, ho] at hlt
    have hv : a.val < a'.val := hlt
    omega
  have hsign : ∀ σ, Equiv.Perm.sign (g σ) = - Equiv.Perm.sign σ := by
    intro σ
    rw [sign_canon, map_mul, Equiv.Perm.sign_swap hne_aa]
    simp
  have hprod : ∀ σ ∈ (canonicalMatchings m).filter (fun σ => ¬ pairsAdj σ a' a),
      loweredEdgeProd Ω U T (g σ) a = loweredEdgeProd Ω U T σ a := by
    intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hcan, hnp⟩
    have hcm : IsCanonicalMatching σ := (Finset.mem_filter.mp hcan).2
    rw [loweredEdgeProd_canon]
    unfold loweredEdgeProd
    refine Finset.prod_congr rfl ?_
    intro k _
    have hlt : σ (evenIdx k) < σ (oddIdx k) := hcm.1 k
    have hnotboth : ¬ (σ (evenIdx k) = a' ∧ σ (oddIdx k) = a) :=
      fun h => hnp ⟨k, h.1, h.2⟩
    change (if Equiv.swap a' a (σ (evenIdx k)) = a then
        Ω (T a - 1) (T (Equiv.swap a' a (σ (oddIdx k))))
      else if Equiv.swap a' a (σ (oddIdx k)) = a then
        U (T (Equiv.swap a' a (σ (evenIdx k)))) (T a - 1)
      else Ω (T (Equiv.swap a' a (σ (evenIdx k)))) (T (Equiv.swap a' a (σ (oddIdx k))))) =
      (if σ (evenIdx k) = a then Ω (T a - 1) (T (σ (oddIdx k)))
      else if σ (oddIdx k) = a then U (T (σ (evenIdx k))) (T a - 1)
      else Ω (T (σ (evenIdx k))) (T (σ (oddIdx k))))
    by_cases he1 : σ (evenIdx k) = a'
    · have ho1 : σ (oddIdx k) ≠ a := fun h => hnotboth ⟨he1, h⟩
      have ho2 : σ (oddIdx k) ≠ a' := ne_of_gt (he1 ▸ hlt)
      rw [he1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ho2 ho1]
      simp [hne_aa, ho1, hTadj]
    · by_cases he2 : σ (evenIdx k) = a
      · have ho1 : σ (oddIdx k) ≠ a' := by
          intro h; have := congrArg Fin.val he2; have := congrArg Fin.val h;
          have : (σ (evenIdx k)).val < (σ (oddIdx k)).val := hlt; omega
        have ho2 : σ (oddIdx k) ≠ a := ne_of_gt (he2 ▸ hlt)
        rw [he2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ho1 ho2]
        simp [hne_aa, ho2, hTadj]
      · rw [Equiv.swap_apply_of_ne_of_ne he1 he2]
        by_cases ho1 : σ (oddIdx k) = a'
        · rw [ho1, Equiv.swap_apply_left]
          have hlt' : σ (evenIdx k) < a' := ho1 ▸ hlt
          rw [ite_eq_right he2, ite_eq_left rfl, ite_eq_right he2, ite_eq_right hne_aa, ← hTadj, hU _ _ (hT hlt')]
        · by_cases ho2 : σ (oddIdx k) = a
          · rw [ho2, Equiv.swap_apply_right]
            have hlt' : σ (evenIdx k) < a' := by
              have hne_val : (σ (evenIdx k)).val ≠ a'.val := fun h => he1 (Fin.ext h)
              have hv : (σ (evenIdx k)).val < a.val := ho2 ▸ hlt
              exact show (σ (evenIdx k)).val < a'.val by omega
            rw [ite_eq_right he2, ite_eq_right hne_aa, ite_eq_right he2, ite_eq_left rfl,
              hU _ _ (hTadj ▸ hT hlt'), hTadj]
          · rw [Equiv.swap_apply_of_ne_of_ne ho1 ho2]
  refine Finset.sum_involution (fun σ _ => g σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [hsign σ, hprod σ hσ]
    simp
  · intro σ _ _ heq
    have hs := hsign σ
    rw [heq] at hs
    have := congrArg (fun u : ℤˣ => (Equiv.Perm.sign σ)⁻¹ * u) hs
    simp at this
  · intro σ hσ; exact hmem σ hσ
  · intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hcan, hnp⟩
    have hcm : IsCanonicalMatching σ := (Finset.mem_filter.mp hcan).2
    have hord := hswap_ord σ hcm hnp
    show canon (Equiv.swap a' a * (Equiv.swap a' a * σ * blockPerm (sortPerm (Equiv.swap a' a * σ)))) = σ
    rw [← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul,
      canon_mul_blockPerm hcm.1, canon_eq_self_of_canonical hcm]

-- ============================================================================
-- 4. Collision, Paired Matchings: Adjacent Edge Deletion Bijection
-- ============================================================================

/-- Order embedding `Fin (2 * m') ↪o Fin (2 * (m' + 1))` skipping adjacent positions `a'` and `a' + 1`. -/
def skipAdj {m' : ℕ} (a' : Fin (2 * (m' + 1))) :
    Fin (2 * m') ↪o Fin (2 * (m' + 1)) :=
  OrderEmbedding.ofStrictMono
    (fun x => if x.val < a'.val then ⟨x.val, by omega⟩ else ⟨x.val + 2, by omega⟩)
    (fun x y hxy => by
      change (if x.val < a'.val then (⟨x.val, by omega⟩ : Fin (2 * (m' + 1)))
        else ⟨x.val + 2, by omega⟩).val <
        (if y.val < a'.val then (⟨y.val, by omega⟩ : Fin (2 * (m' + 1)))
        else ⟨y.val + 2, by omega⟩).val
      have hv : x.val < y.val := hxy
      split_ifs <;> dsimp <;> omega)

lemma skipAdj_ne_left {m' : ℕ} (a' : Fin (2 * (m' + 1)))
    (x : Fin (2 * m')) : skipAdj a' x ≠ a' := by
  intro h
  have hv := congrArg Fin.val h
  change (if x.val < a'.val then (⟨x.val, by omega⟩ : Fin (2 * (m' + 1)))
    else ⟨x.val + 2, by omega⟩).val = a'.val at hv
  by_cases hlt : x.val < a'.val
  · simp only [ite_eq_left hlt] at hv; omega
  · simp only [ite_eq_right hlt] at hv; omega

lemma skipAdj_ne_right {m' : ℕ} (a' a : Fin (2 * (m' + 1))) (hadj : a'.val + 1 = a.val)
    (x : Fin (2 * m')) : skipAdj a' x ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  change (if x.val < a'.val then (⟨x.val, by omega⟩ : Fin (2 * (m' + 1)))
    else ⟨x.val + 2, by omega⟩).val = a.val at hv
  by_cases hlt : x.val < a'.val
  · simp only [ite_eq_left hlt] at hv; omega
  · simp only [ite_eq_right hlt] at hv; omega

/-- Embed `ρ : Perm (Fin (2 * m'))` into `Perm (Fin (2 * (m' + 1)))`, fixing the last two slots. -/
def embedLastFun {m' : ℕ} (ρ : Equiv.Perm (Fin (2 * m'))) (x : Fin (2 * (m' + 1))) :
    Fin (2 * (m' + 1)) :=
  if h : x.val < 2 * m' then ⟨(ρ ⟨x.val, h⟩).val, by omega⟩ else x

lemma embedLastFun_lt {m' : ℕ} (ρ : Equiv.Perm (Fin (2 * m'))) (x : Fin (2 * m')) :
    embedLastFun ρ ⟨x.val, by omega⟩ = ⟨(ρ x).val, by omega⟩ := by
  simp [embedLastFun, x.isLt]

lemma embedLastFun_ge {m' : ℕ} (ρ : Equiv.Perm (Fin (2 * m'))) (x : Fin (2 * (m' + 1)))
    (hx : ¬ x.val < 2 * m') : embedLastFun ρ x = x := by
  simp [embedLastFun, hx]

def embedLast {m' : ℕ} : Equiv.Perm (Fin (2 * m')) →* Equiv.Perm (Fin (2 * (m' + 1))) where
  toFun ρ :=
    ⟨embedLastFun ρ, embedLastFun ρ⁻¹,
      fun x => by
        by_cases h : x.val < 2 * m'
        · have hx : x = ⟨(⟨x.val, h⟩ : Fin (2 * m')).val, by omega⟩ := rfl
          rw [hx, embedLastFun_lt, embedLastFun_lt]; ext; simp
        · rw [embedLastFun_ge _ _ h, embedLastFun_ge _ _ h],
      fun x => by
        by_cases h : x.val < 2 * m'
        · have hx : x = ⟨(⟨x.val, h⟩ : Fin (2 * m')).val, by omega⟩ := rfl
          rw [hx, embedLastFun_lt, embedLastFun_lt]; ext; simp
        · rw [embedLastFun_ge _ _ h, embedLastFun_ge _ _ h]⟩
  map_one' := by
    ext x
    by_cases h : x.val < 2 * m' <;> simp [embedLastFun, h]
  map_mul' ρ₁ ρ₂ := by
    ext x
    by_cases h : x.val < 2 * m'
    · simp [embedLastFun, h]
    · simp [embedLastFun, h]

lemma embedLast_swap {m' : ℕ} (x y : Fin (2 * m')) :
    embedLast (Equiv.swap x y) =
      Equiv.swap (⟨x.val, by omega⟩ : Fin (2 * (m' + 1))) ⟨y.val, by omega⟩ := by
  refine Equiv.ext fun z => Fin.ext ?_
  change (embedLastFun (Equiv.swap x y) z).val = _
  by_cases h : z.val < 2 * m'
  · simp only [embedLastFun, dite_eq_left h]
    by_cases hzx : (⟨z.val, h⟩ : Fin (2 * m')) = x
    · have hz : z = ⟨x.val, by omega⟩ := Fin.ext (by have := congrArg Fin.val hzx; exact this)
      rw [hzx, Equiv.swap_apply_left, hz, Equiv.swap_apply_left]
    · by_cases hzy : (⟨z.val, h⟩ : Fin (2 * m')) = y
      · have hz : z = ⟨y.val, by omega⟩ := Fin.ext (by have := congrArg Fin.val hzy; exact this)
        rw [hzy, Equiv.swap_apply_right, hz, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
        have h1 : z ≠ ⟨x.val, by omega⟩ := fun he => hzx (Fin.ext (by have := congrArg Fin.val he; exact this))
        have h2 : z ≠ ⟨y.val, by omega⟩ := fun he => hzy (Fin.ext (by have := congrArg Fin.val he; exact this))
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [embedLastFun_ge _ _ h]
    have h1 : z ≠ ⟨x.val, by omega⟩ := fun he => h (by have hv := congrArg Fin.val he; dsimp at hv; omega)
    have h2 : z ≠ ⟨y.val, by omega⟩ := fun he => h (by have hv := congrArg Fin.val he; dsimp at hv; omega)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma sign_embedLast {m' : ℕ} (ρ : Equiv.Perm (Fin (2 * m'))) :
    Equiv.Perm.sign (embedLast ρ) = Equiv.Perm.sign ρ := by
  induction ρ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [map_mul, map_mul, map_mul, ih, embedLast_swap]
    have hne : (⟨x.val, by omega⟩ : Fin (2 * (m' + 1))) ≠ ⟨y.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; exact hxy (Fin.ext hv)
    rw [Equiv.Perm.sign_swap hne, Equiv.Perm.sign_swap hxy]

/-- Permutation moving the last pair `(2*m', 2*m' + 1)` left to `(p, p + 1)` while shifting
`[p, 2*m')` right by `2`. -/
def shiftPairs {m' : ℕ} (p : ℕ) (hp : p ≤ 2 * m') : Equiv.Perm (Fin (2 * (m' + 1))) where
  toFun x :=
    if x.val < p then x
    else if h2 : x.val < 2 * m' then ⟨x.val + 2, by omega⟩
    else if x.val = 2 * m' then ⟨p, by omega⟩
    else ⟨p + 1, by omega⟩
  invFun y :=
    if y.val < p then y
    else if y.val = p then ⟨2 * m', by omega⟩
    else if y.val = p + 1 then ⟨2 * m' + 1, by omega⟩
    else ⟨y.val - 2, by omega⟩
  left_inv x := by
    have hx := x.isLt
    refine Fin.ext ?_; dsimp only
    by_cases h1 : x.val < p
    · simp only [ite_eq_left h1]
    · by_cases h2 : x.val < 2 * m'
      · have h2a : ¬ (x.val + 2 < p) := by omega
        have h2b : x.val + 2 ≠ p := by omega
        have h2c : x.val + 2 ≠ p + 1 := by omega
        simp only [ite_eq_right h1, dite_eq_left h2, h2a, h2b, h2c, ↓reduceIte]
        omega
      · by_cases h3 : x.val = 2 * m'
        · have h3a : ¬ (p < p) := by omega
          simp only [ite_eq_right h1, dite_eq_right h2, ite_eq_left h3, h3a, ↓reduceIte]
          omega
        · have h4a : ¬ (p + 1 < p) := by omega
          have h4b : p + 1 ≠ p := by omega
          simp only [ite_eq_right h1, dite_eq_right h2, ite_eq_right h3, h4a, h4b, ↓reduceIte]
          omega
  right_inv y := by
    have hy := y.isLt
    refine Fin.ext ?_; dsimp only
    by_cases h1 : y.val < p
    · simp only [ite_eq_left h1]
    · by_cases h2 : y.val = p
      · have h2a : ¬ (2 * m' < p) := by omega
        have h2b : ¬ (2 * m' < 2 * m') := by omega
        simp only [ite_eq_right h1, ite_eq_left h2, h2a, dite_eq_right h2b, ↓reduceIte]
        omega
      · by_cases h3 : y.val = p + 1
        · have h3a : ¬ (2 * m' + 1 < p) := by omega
          have h3b : ¬ (2 * m' + 1 < 2 * m') := by omega
          have h3c : 2 * m' + 1 ≠ 2 * m' := by omega
          simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h3a, dite_eq_right h3b, h3c, ↓reduceIte]
          omega
        · have h4a : ¬ (y.val - 2 < p) := by omega
          have h4b : y.val - 2 < 2 * m' := by omega
          simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, h4a, dite_eq_left h4b, ↓reduceIte]
          omega

lemma shiftPairs_apply_lt {m' : ℕ} (p : ℕ) (hp : p ≤ 2 * m') (x : Fin (2 * m')) :
    shiftPairs p hp ⟨x.val, by omega⟩ = skipAdj ⟨p, by omega⟩ x := by
  refine Fin.ext ?_
  change (if x.val < p then (⟨x.val, by omega⟩ : Fin (2 * (m' + 1)))
    else if h2 : x.val < 2 * m' then ⟨x.val + 2, by omega⟩
    else if x.val = 2 * m' then ⟨p, by omega⟩
    else ⟨p + 1, by omega⟩).val =
    (if x.val < p then (⟨x.val, by omega⟩ : Fin (2 * (m' + 1))) else ⟨x.val + 2, by omega⟩).val
  have hx : x.val < 2 * m' := x.isLt
  by_cases h1 : x.val < p
  · simp [h1]
  · simp [h1, hx]

lemma shiftPairs_apply_even_last {m' : ℕ} (p : ℕ) (hp : p ≤ 2 * m') :
    shiftPairs p hp ⟨2 * m', by omega⟩ = ⟨p, by omega⟩ := by
  refine Fin.ext ?_
  change (if 2 * m' < p then (⟨2 * m', by omega⟩ : Fin (2 * (m' + 1)))
    else if h2 : 2 * m' < 2 * m' then ⟨2 * m' + 2, by omega⟩
    else if 2 * m' = 2 * m' then ⟨p, by omega⟩
    else ⟨p + 1, by omega⟩).val = p
  have h1 : ¬ (2 * m' < p) := by omega
  simp [h1]

lemma shiftPairs_apply_odd_last {m' : ℕ} (p : ℕ) (hp : p ≤ 2 * m') :
    shiftPairs p hp ⟨2 * m' + 1, by omega⟩ = ⟨p + 1, by omega⟩ := by
  refine Fin.ext ?_
  change (if 2 * m' + 1 < p then (⟨2 * m' + 1, by omega⟩ : Fin (2 * (m' + 1)))
    else if h2 : 2 * m' + 1 < 2 * m' then ⟨2 * m' + 1 + 2, by omega⟩
    else if 2 * m' + 1 = 2 * m' then ⟨p, by omega⟩
    else ⟨p + 1, by omega⟩).val = p + 1
  have h1 : ¬ (2 * m' + 1 < p) := by omega
  have h2 : ¬ (2 * m' + 1 < 2 * m') := by omega
  simp [h1, h2]

/-- Shifting an adjacent pair left by any distance is an even permutation (`sign = 1`). -/
theorem sign_shiftPairs {m' : ℕ} (p : ℕ) (hp : p ≤ 2 * m') :
    Equiv.Perm.sign (shiftPairs p hp) = 1 := by
  suffices h : ∀ d : ℕ, ∀ (p : ℕ) (hp : p ≤ 2 * m'), 2 * m' - p = d →
      Equiv.Perm.sign (shiftPairs p hp) = 1 by
    exact h (2 * m' - p) p hp rfl
  intro d
  induction d with
  | zero =>
    intro p hp hd
    have hp_eq : p = 2 * m' := by omega
    have h1 : shiftPairs p hp = 1 := by
      refine Equiv.ext fun x => Fin.ext ?_
      have hx := x.isLt
      simp only [shiftPairs, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
      split_ifs <;> dsimp <;> omega
    rw [h1, map_one]
  | succ d ih =>
    intro p hp hd
    have hp1 : p + 1 ≤ 2 * m' := by omega
    let x0 : Fin (2 * (m' + 1)) := ⟨p, by omega⟩
    let x1 : Fin (2 * (m' + 1)) := ⟨p + 1, by omega⟩
    let x2 : Fin (2 * (m' + 1)) := ⟨p + 2, by omega⟩
    have hstep : shiftPairs p hp =
        Equiv.swap x1 x2 * Equiv.swap x0 x1 * shiftPairs (p + 1) hp1 := by
      refine Equiv.ext fun z => ?_
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      simp only [shiftPairs, Equiv.coe_fn_mk]
      by_cases h1 : z.val < p
      · have h1' : z.val < p + 1 := by omega
        have hne0 : z ≠ x0 := fun h => by have := congrArg Fin.val h; dsimp [x0] at this; omega
        have hne1 : z ≠ x1 := fun h => by have := congrArg Fin.val h; dsimp [x1] at this; omega
        have hne2 : z ≠ x2 := fun h => by have := congrArg Fin.val h; dsimp [x2] at this; omega
        rw [ite_eq_left h1, ite_eq_left h1', Equiv.swap_apply_of_ne_of_ne hne0 hne1,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases h2 : z.val = p
        · have h2' : z.val < p + 1 := by omega
          have h2lt : z.val < 2 * m' := by omega
          have hzx0 : z = x0 := Fin.ext (by dsimp [x0]; exact h2)
          rw [ite_eq_right h1, dite_eq_left h2lt, ite_eq_left h2']
          refine Fin.ext ?_
          change z.val + 2 = (Equiv.swap x1 x2 (Equiv.swap x0 x1 z)).val
          rw [hzx0, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases h3 : z.val < 2 * m'
          · have h3' : ¬ z.val < p + 1 := by omega
            have hne0 : (⟨z.val + 2, by omega⟩ : Fin (2 * (m' + 1))) ≠ x0 :=
              fun h => by have := congrArg Fin.val h; dsimp [x0] at this; omega
            have hne1 : (⟨z.val + 2, by omega⟩ : Fin (2 * (m' + 1))) ≠ x1 :=
              fun h => by have := congrArg Fin.val h; dsimp [x1] at this; omega
            have hne2 : (⟨z.val + 2, by omega⟩ : Fin (2 * (m' + 1))) ≠ x2 :=
              fun h => by have := congrArg Fin.val h; dsimp [x2] at this; omega
            rw [ite_eq_right h1, dite_eq_left h3, ite_eq_right h3', dite_eq_left h3,
              Equiv.swap_apply_of_ne_of_ne hne0 hne1,
              Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · by_cases h4 : z.val = 2 * m'
            · have h4' : ¬ z.val < p + 1 := by omega
              rw [ite_eq_right h1, dite_eq_right h3, ite_eq_left h4, ite_eq_right h4', dite_eq_right h3, ite_eq_left h4]
              change x0 = Equiv.swap x1 x2 (Equiv.swap x0 x1 x1)
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
                (by intro h; have := congrArg Fin.val h; dsimp [x0, x1] at this; omega)
                (by intro h; have := congrArg Fin.val h; dsimp [x0, x2] at this; omega)]
            · have h4' : ¬ z.val < p + 1 := by omega
              rw [ite_eq_right h1, dite_eq_right h3, ite_eq_right h4, ite_eq_right h4', dite_eq_right h3, ite_eq_right h4]
              change x1 = Equiv.swap x1 x2 (Equiv.swap x0 x1 x2)
              have hne20 : x2 ≠ x0 := by intro h; have := congrArg Fin.val h; dsimp [x0, x2] at this; omega
              have hne21 : x2 ≠ x1 := by intro h; have := congrArg Fin.val h; dsimp [x1, x2] at this; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne20 hne21, Equiv.swap_apply_right]
    rw [hstep, map_mul, map_mul, ih (p + 1) hp1 (by omega), mul_one]
    have hne01 : x0 ≠ x1 := fun h => by have := congrArg Fin.val h; dsimp [x0, x1] at this; omega
    have hne12 : x1 ≠ x2 := fun h => by have := congrArg Fin.val h; dsimp [x1, x2] at this; omega
    rw [Equiv.Perm.sign_swap hne12, Equiv.Perm.sign_swap hne01]
    rfl

/-- Step 3.4 (Collision, Paired Matchings): deleting an adjacent edge `(a', a)` is a
sign-preserving bijection onto canonical matchings of size `m'`. -/
theorem paired_collision_sum {K : Type*} [CommRing K] {m' : ℕ}
    (Ω U : ℕ → ℕ → K) (hUdiag : ∀ i, U i i = 1)
    (T : Fin (2 * (m' + 1)) → ℕ)
    (a' a : Fin (2 * (m' + 1))) (hadj : a'.val + 1 = a.val) (hTadj : T a' = T a - 1) :
    (∑ σ ∈ (canonicalMatchings (m' + 1)).filter (fun σ => pairsAdj σ a' a),
      (Equiv.Perm.sign σ : K) * loweredEdgeProd Ω U T σ a) =
      pfaffian m' (fun u v => Ω (T (skipAdj a' u)) (T (skipAdj a' v))) := by
  have hp : a'.val ≤ 2 * m' := by have := a.isLt; omega
  let ins : Equiv.Perm (Fin (2 * m')) → Equiv.Perm (Fin (2 * (m' + 1))) :=
    fun ρ => canon (shiftPairs a'.val hp * embedLast ρ)
  have hord_ins : ∀ ρ, IsEdgeOrdered ρ → IsEdgeOrdered (shiftPairs a'.val hp * embedLast ρ) := by
    intro ρ hρ k
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hk : k.val < m'
    · let k' : Fin m' := ⟨k.val, hk⟩
      have he : evenIdx k = ⟨(evenIdx k').val, by omega⟩ := rfl
      have ho : oddIdx k = ⟨(oddIdx k').val, by omega⟩ := rfl
      rw [he, ho]
      change shiftPairs a'.val hp (embedLastFun ρ ⟨(evenIdx k').val, by omega⟩) <
        shiftPairs a'.val hp (embedLastFun ρ ⟨(oddIdx k').val, by omega⟩)
      rw [embedLastFun_lt, embedLastFun_lt, shiftPairs_apply_lt, shiftPairs_apply_lt]
      exact (skipAdj ⟨a'.val, by omega⟩).strictMono (hρ k')
    · have hkm : k.val = m' := by omega
      have he : evenIdx k = ⟨2 * m', by omega⟩ := Fin.ext (by dsimp [evenIdx]; omega)
      have ho : oddIdx k = ⟨2 * m' + 1, by omega⟩ := Fin.ext (by dsimp [oddIdx]; omega)
      rw [he, ho]
      change shiftPairs a'.val hp (embedLastFun ρ ⟨2 * m', by omega⟩) <
        shiftPairs a'.val hp (embedLastFun ρ ⟨2 * m' + 1, by omega⟩)
      rw [embedLastFun_ge _ _ (by dsimp; omega), embedLastFun_ge _ _ (by dsimp; omega),
        shiftPairs_apply_even_last, shiftPairs_apply_odd_last]
      exact show a'.val < a'.val + 1 by omega
  have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin (2 * (m' + 1))) = a := Fin.ext hadj
  have hmem_ins : ∀ ρ ∈ canonicalMatchings m',
      ins ρ ∈ (canonicalMatchings (m' + 1)).filter (fun σ => pairsAdj σ a' a) := by
    intro ρ hρ
    have hcm : IsCanonicalMatching ρ := (Finset.mem_filter.mp hρ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isCanonicalMatching_canon (hord_ins ρ hcm.1)⟩, ?_⟩
    let kLast : Fin (m' + 1) := ⟨m', by omega⟩
    let k0 := (sortPerm (shiftPairs a'.val hp * embedLast ρ))⁻¹ kLast
    refine ⟨k0, ?_, ?_⟩
    · simp only [ins, canon, Equiv.Perm.mul_apply, blockPerm_even, k0]
      rw [perm_apply_inv]
      have he : evenIdx kLast = ⟨2 * m', by omega⟩ := Fin.ext (by dsimp [evenIdx, kLast])
      rw [he]
      change shiftPairs a'.val hp (embedLastFun ρ ⟨2 * m', by omega⟩) = a'
      rw [embedLastFun_ge _ _ (by dsimp; omega), shiftPairs_apply_even_last]
    · simp only [ins, canon, Equiv.Perm.mul_apply, blockPerm_odd, k0]
      rw [perm_apply_inv]
      have ho : oddIdx kLast = ⟨2 * m' + 1, by omega⟩ := Fin.ext (by dsimp [oddIdx, kLast])
      rw [ho]
      change shiftPairs a'.val hp (embedLastFun ρ ⟨2 * m' + 1, by omega⟩) = a
      rw [embedLastFun_ge _ _ (by dsimp; omega), shiftPairs_apply_odd_last, ha_eq]
  have hsign_ins : ∀ ρ, Equiv.Perm.sign (ins ρ) = Equiv.Perm.sign ρ := by
    intro ρ
    rw [sign_canon, map_mul, sign_shiftPairs, one_mul, sign_embedLast]
  have hprod_ins : ∀ ρ ∈ canonicalMatchings m',
      loweredEdgeProd Ω U T (ins ρ) a =
        edgeProd m' (fun u v => Ω (T (skipAdj a' u)) (T (skipAdj a' v))) ρ := by
    intro ρ _
    rw [loweredEdgeProd_canon]
    unfold loweredEdgeProd edgeProd
    rw [Fin.prod_univ_castSucc]
    have hlast :
        (if (shiftPairs a'.val hp * embedLast ρ) (evenIdx (Fin.last m')) = a then
            Ω (T a - 1) (T ((shiftPairs a'.val hp * embedLast ρ) (oddIdx (Fin.last m'))))
          else if (shiftPairs a'.val hp * embedLast ρ) (oddIdx (Fin.last m')) = a then
            U (T ((shiftPairs a'.val hp * embedLast ρ) (evenIdx (Fin.last m')))) (T a - 1)
          else
            Ω (T ((shiftPairs a'.val hp * embedLast ρ) (evenIdx (Fin.last m'))))
              (T ((shiftPairs a'.val hp * embedLast ρ) (oddIdx (Fin.last m'))))) = 1 := by
      have he : (shiftPairs a'.val hp * embedLast ρ) (evenIdx (Fin.last m')) = a' := by
        have h1 : evenIdx (Fin.last m') = ⟨2 * m', by omega⟩ :=
          Fin.ext (by dsimp [evenIdx, Fin.last])
        rw [Equiv.Perm.mul_apply, h1]
        change shiftPairs a'.val hp (embedLastFun ρ ⟨2 * m', by omega⟩) = a'
        rw [embedLastFun_ge _ _ (by dsimp; omega), shiftPairs_apply_even_last]
      have ho : (shiftPairs a'.val hp * embedLast ρ) (oddIdx (Fin.last m')) = a := by
        have h1 : oddIdx (Fin.last m') = ⟨2 * m' + 1, by omega⟩ :=
          Fin.ext (by dsimp [oddIdx, Fin.last])
        rw [Equiv.Perm.mul_apply, h1]
        change shiftPairs a'.val hp (embedLastFun ρ ⟨2 * m' + 1, by omega⟩) = a
        rw [embedLastFun_ge _ _ (by dsimp; omega), shiftPairs_apply_odd_last, ha_eq]
      have hne : a' ≠ a := fun h => by have := congrArg Fin.val h; omega
      rw [he, ho, ite_eq_right hne, ite_eq_left rfl, ← hTadj, hUdiag]
    rw [hlast, mul_one]
    refine Finset.prod_congr rfl ?_
    intro k _
    have he : (shiftPairs a'.val hp * embedLast ρ) (evenIdx k.castSucc) =
        skipAdj a' (ρ (evenIdx k)) := by
      have h1 : evenIdx k.castSucc = ⟨(evenIdx k).val, by omega⟩ := rfl
      rw [Equiv.Perm.mul_apply, h1]
      change shiftPairs a'.val hp (embedLastFun ρ ⟨(evenIdx k).val, by omega⟩) = _
      rw [embedLastFun_lt, shiftPairs_apply_lt]
    have ho : (shiftPairs a'.val hp * embedLast ρ) (oddIdx k.castSucc) =
        skipAdj a' (ρ (oddIdx k)) := by
      have h1 : oddIdx k.castSucc = ⟨(oddIdx k).val, by omega⟩ := rfl
      rw [Equiv.Perm.mul_apply, h1]
      change shiftPairs a'.val hp (embedLastFun ρ ⟨(oddIdx k).val, by omega⟩) = _
      rw [embedLastFun_lt, shiftPairs_apply_lt]
    rw [he, ho, ite_eq_right (skipAdj_ne_right a' a hadj _), ite_eq_right (skipAdj_ne_right a' a hadj _)]
  have hinj : ∀ ρ₁ ∈ canonicalMatchings m', ∀ ρ₂ ∈ canonicalMatchings m',
      ins ρ₁ = ins ρ₂ → ρ₁ = ρ₂ := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    have hcm1 : IsCanonicalMatching ρ₁ := (Finset.mem_filter.mp hρ₁).2
    have hcm2 : IsCanonicalMatching ρ₂ := (Finset.mem_filter.mp hρ₂).2
    have hrel : ∃ π : Equiv.Perm (Fin (m' + 1)),
        shiftPairs a'.val hp * embedLast ρ₁ = shiftPairs a'.val hp * embedLast ρ₂ * blockPerm π := by
      refine ⟨sortPerm (shiftPairs a'.val hp * embedLast ρ₂) *
        (sortPerm (shiftPairs a'.val hp * embedLast ρ₁))⁻¹, ?_⟩
      simp only [map_mul, map_inv]
      have h1 : shiftPairs a'.val hp * embedLast ρ₁ *
          blockPerm (sortPerm (shiftPairs a'.val hp * embedLast ρ₁)) =
        shiftPairs a'.val hp * embedLast ρ₂ *
          blockPerm (sortPerm (shiftPairs a'.val hp * embedLast ρ₂)) := heq
      rw [← mul_assoc (shiftPairs a'.val hp * embedLast ρ₂), ← h1, mul_assoc,
        mul_inv_cancel, mul_one]
    obtain ⟨π, hπ⟩ := hrel
    have hemb : embedLast ρ₁ = embedLast ρ₂ * blockPerm π := by
      apply mul_left_cancel (a := shiftPairs a'.val hp)
      simpa [mul_assoc] using hπ
    have hπlast : π (Fin.last m') = Fin.last m' := by
      have hval := congrArg (fun e : Equiv.Perm (Fin (2 * (m' + 1))) => e (evenIdx (Fin.last m'))) hemb
      simp only [Equiv.Perm.mul_apply, blockPerm_even] at hval
      have hl : embedLast ρ₁ (evenIdx (Fin.last m')) = ⟨2 * m', by omega⟩ := by
        have h1 : evenIdx (Fin.last m') = ⟨2 * m', by omega⟩ :=
          Fin.ext (by dsimp [evenIdx, Fin.last])
        rw [h1]; exact embedLastFun_ge ρ₁ _ (by dsimp; omega)
      rw [hl] at hval
      by_contra hne
      have hlt : (π (Fin.last m')).val < m' := by
        have := (π (Fin.last m')).isLt
        have : (π (Fin.last m')).val ≠ m' := fun h => hne (Fin.ext h)
        omega
      let k' : Fin m' := ⟨(π (Fin.last m')).val, hlt⟩
      have h2 : evenIdx (π (Fin.last m')) = ⟨(evenIdx k').val, by omega⟩ := rfl
      rw [h2] at hval
      have hr : embedLast ρ₂ ⟨(evenIdx k').val, by omega⟩ =
          ⟨(ρ₂ (evenIdx k')).val, by omega⟩ := embedLastFun_lt ρ₂ (evenIdx k')
      rw [hr] at hval
      have hv := congrArg Fin.val hval
      dsimp at hv
      have := (ρ₂ (evenIdx k')).isLt
      omega
    have hπlt : ∀ k : Fin m', (π k.castSucc).val < m' := by
      intro k
      have hne : π k.castSucc ≠ Fin.last m' := by
        rw [← hπlast]
        intro h
        have := π.injective h
        have hv := congrArg Fin.val this
        dsimp [Fin.last] at hv
        omega
      have := (π k.castSucc).isLt
      have : (π k.castSucc).val ≠ m' := fun h => hne (Fin.ext h)
      omega
    have hπinvlt : ∀ k : Fin m', (π⁻¹ k.castSucc).val < m' := by
      intro k
      have hne : π⁻¹ k.castSucc ≠ Fin.last m' := by
        intro h
        have := congrArg π h
        rw [perm_apply_inv, hπlast] at this
        have hv := congrArg Fin.val this
        dsimp [Fin.last] at hv
        omega
      have := (π⁻¹ k.castSucc).isLt
      have : (π⁻¹ k.castSucc).val ≠ m' := fun h => hne (Fin.ext h)
      omega
    let π' : Equiv.Perm (Fin m') :=
      ⟨fun k => ⟨(π k.castSucc).val, hπlt k⟩,
       fun k => ⟨(π⁻¹ k.castSucc).val, hπinvlt k⟩,
       fun k => Fin.ext (by
         change (π⁻¹ (π k.castSucc)).val = k.val
         rw [perm_inv_apply]; rfl),
       fun k => Fin.ext (by
         change (π (π⁻¹ k.castSucc)).val = k.val
         rw [perm_apply_inv]; rfl)⟩
    have hρeq : ρ₁ = ρ₂ * blockPerm π' := by
      refine Equiv.ext fun x => Fin.ext ?_
      rcases Nat.even_or_odd' x.val with ⟨k, hk | hk⟩
      · have hx : x = evenIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [evenIdx]; omega)
        rw [hx]
        let k' : Fin m' := ⟨k, by omega⟩
        have hval := congrArg (fun e : Equiv.Perm (Fin (2 * (m' + 1))) => e (evenIdx k'.castSucc)) hemb
        simp only [Equiv.Perm.mul_apply, blockPerm_even] at hval
        have h1 : evenIdx k'.castSucc = ⟨(evenIdx k').val, by omega⟩ := rfl
        have h2 : evenIdx (π k'.castSucc) = ⟨(evenIdx (π' k')).val, by omega⟩ := rfl
        rw [h1, h2] at hval
        change (ρ₁ (evenIdx k')).val = ((ρ₂ * blockPerm π') (evenIdx k')).val
        rw [Equiv.Perm.mul_apply, blockPerm_even]
        have hl : embedLast ρ₁ ⟨(evenIdx k').val, by omega⟩ =
            ⟨(ρ₁ (evenIdx k')).val, by omega⟩ := embedLastFun_lt ρ₁ (evenIdx k')
        have hr : embedLast ρ₂ ⟨(evenIdx (π' k')).val, by omega⟩ =
            ⟨(ρ₂ (evenIdx (π' k'))).val, by omega⟩ := embedLastFun_lt ρ₂ (evenIdx (π' k'))
        rw [hl, hr] at hval
        have hv := congrArg Fin.val hval
        exact hv
      · have hx : x = oddIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [oddIdx]; omega)
        rw [hx]
        let k' : Fin m' := ⟨k, by omega⟩
        have hval := congrArg (fun e : Equiv.Perm (Fin (2 * (m' + 1))) => e (oddIdx k'.castSucc)) hemb
        simp only [Equiv.Perm.mul_apply, blockPerm_odd] at hval
        have h1 : oddIdx k'.castSucc = ⟨(oddIdx k').val, by omega⟩ := rfl
        have h2 : oddIdx (π k'.castSucc) = ⟨(oddIdx (π' k')).val, by omega⟩ := rfl
        rw [h1, h2] at hval
        change (ρ₁ (oddIdx k')).val = ((ρ₂ * blockPerm π') (oddIdx k')).val
        rw [Equiv.Perm.mul_apply, blockPerm_odd]
        have hl : embedLast ρ₁ ⟨(oddIdx k').val, by omega⟩ =
            ⟨(ρ₁ (oddIdx k')).val, by omega⟩ := embedLastFun_lt ρ₁ (oddIdx k')
        have hr : embedLast ρ₂ ⟨(oddIdx (π' k')).val, by omega⟩ =
            ⟨(ρ₂ (oddIdx (π' k'))).val, by omega⟩ := embedLastFun_lt ρ₂ (oddIdx (π' k'))
        rw [hl, hr] at hval
        have hv := congrArg Fin.val hval
        exact hv
    exact canonicalMatching_eq_of_mul_blockPerm hcm1 hcm2 hρeq
  have hsurj : ∀ σ ∈ (canonicalMatchings (m' + 1)).filter (fun σ => pairsAdj σ a' a),
      ∃ ρ ∈ canonicalMatchings m', ins ρ = σ := by
    intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hcan, ⟨k0, hk1, hk2⟩⟩
    have hcm : IsCanonicalMatching σ := (Finset.mem_filter.mp hcan).2
    let τ : Equiv.Perm (Fin (2 * (m' + 1))) :=
      (shiftPairs a'.val hp)⁻¹ * (σ * blockPerm (Equiv.swap k0 (Fin.last m')))
    have hτeven : τ ⟨2 * m', by omega⟩ = ⟨2 * m', by omega⟩ := by
      have h1 : (⟨2 * m', by omega⟩ : Fin (2 * (m' + 1))) = evenIdx (Fin.last m') :=
        Fin.ext (by dsimp [evenIdx, Fin.last])
      rw [h1]
      simp only [τ, Equiv.Perm.mul_apply, blockPerm_even, Equiv.swap_apply_right, hk1]
      apply (shiftPairs a'.val hp).injective
      rw [perm_apply_inv, ← h1, shiftPairs_apply_even_last]
    have hτodd : τ ⟨2 * m' + 1, by omega⟩ = ⟨2 * m' + 1, by omega⟩ := by
      have h1 : (⟨2 * m' + 1, by omega⟩ : Fin (2 * (m' + 1))) = oddIdx (Fin.last m') :=
        Fin.ext (by dsimp [oddIdx, Fin.last])
      rw [h1]
      simp only [τ, Equiv.Perm.mul_apply, blockPerm_odd, Equiv.swap_apply_right, hk2]
      apply (shiftPairs a'.val hp).injective
      rw [perm_apply_inv, ← h1, shiftPairs_apply_odd_last, ha_eq]
    have hτlt : ∀ x : Fin (2 * m'), (τ ⟨x.val, by omega⟩).val < 2 * m' := by
      intro x
      have hne1 : τ ⟨x.val, by omega⟩ ≠ ⟨2 * m', by omega⟩ := by
        rw [← hτeven]
        intro h
        have := congrArg Fin.val (τ.injective h)
        dsimp at this; omega
      have hne2 : τ ⟨x.val, by omega⟩ ≠ ⟨2 * m' + 1, by omega⟩ := by
        rw [← hτodd]
        intro h
        have := congrArg Fin.val (τ.injective h)
        dsimp at this; omega
      have hlt := (τ ⟨x.val, by omega⟩).isLt
      have hv1 : (τ ⟨x.val, by omega⟩).val ≠ 2 * m' := fun h => hne1 (Fin.ext h)
      have hv2 : (τ ⟨x.val, by omega⟩).val ≠ 2 * m' + 1 := fun h => hne2 (Fin.ext h)
      omega
    have hτinvlt : ∀ x : Fin (2 * m'), (τ⁻¹ ⟨x.val, by omega⟩).val < 2 * m' := by
      intro x
      have hne1 : τ⁻¹ ⟨x.val, by omega⟩ ≠ ⟨2 * m', by omega⟩ := by
        intro h
        have := congrArg τ h
        rw [perm_apply_inv, hτeven] at this
        have hv := congrArg Fin.val this; dsimp at hv; omega
      have hne2 : τ⁻¹ ⟨x.val, by omega⟩ ≠ ⟨2 * m' + 1, by omega⟩ := by
        intro h
        have := congrArg τ h
        rw [perm_apply_inv, hτodd] at this
        have hv := congrArg Fin.val this; dsimp at hv; omega
      have hlt := (τ⁻¹ ⟨x.val, by omega⟩).isLt
      have hv1 : (τ⁻¹ ⟨x.val, by omega⟩).val ≠ 2 * m' := fun h => hne1 (Fin.ext h)
      have hv2 : (τ⁻¹ ⟨x.val, by omega⟩).val ≠ 2 * m' + 1 := fun h => hne2 (Fin.ext h)
      omega
    let ρ₀ : Equiv.Perm (Fin (2 * m')) :=
      ⟨fun x => ⟨(τ ⟨x.val, by omega⟩).val, hτlt x⟩,
       fun x => ⟨(τ⁻¹ ⟨x.val, by omega⟩).val, hτinvlt x⟩,
       fun x => Fin.ext (by
         change (τ⁻¹ (τ ⟨x.val, by omega⟩)).val = x.val
         rw [perm_inv_apply]),
       fun x => Fin.ext (by
         change (τ (τ⁻¹ ⟨x.val, by omega⟩)).val = x.val
         rw [perm_apply_inv])⟩
    have hemb_eq : embedLast ρ₀ = τ := by
      refine Equiv.ext fun z => ?_
      by_cases hz : z.val < 2 * m'
      · change embedLastFun ρ₀ z = τ z
        simp only [embedLastFun, dite_eq_left hz, ρ₀, Equiv.coe_fn_mk]
      · have hcases : z = ⟨2 * m', by omega⟩ ∨ z = ⟨2 * m' + 1, by omega⟩ := by
          have hzlt := z.isLt
          by_cases h1 : z.val = 2 * m'
          · left; exact Fin.ext h1
          · right; exact Fin.ext (by dsimp; omega)
        change embedLastFun ρ₀ z = τ z
        rw [embedLastFun_ge _ _ hz]
        rcases hcases with hz1 | hz2
        · rw [hz1]; exact hτeven.symm
        · rw [hz2]; exact hτodd.symm
    have hρ₀ord : IsEdgeOrdered ρ₀ := by
      intro k
      have h1 : (skipAdj ⟨a'.val, by omega⟩) (ρ₀ (evenIdx k)) <
          (skipAdj ⟨a'.val, by omega⟩) (ρ₀ (oddIdx k)) := by
        rw [← shiftPairs_apply_lt a'.val hp, ← shiftPairs_apply_lt a'.val hp]
        have he : (⟨(ρ₀ (evenIdx k)).val, by omega⟩ : Fin (2 * (m' + 1))) =
            τ (evenIdx k.castSucc) := rfl
        have ho : (⟨(ρ₀ (oddIdx k)).val, by omega⟩ : Fin (2 * (m' + 1))) =
            τ (oddIdx k.castSucc) := rfl
        rw [he, ho]
        simp only [τ, Equiv.Perm.mul_apply, blockPerm_even, blockPerm_odd]
        rw [perm_apply_inv, perm_apply_inv]
        exact hcm.1 (Equiv.swap k0 (Fin.last m') k.castSucc)
      exact (skipAdj ⟨a'.val, by omega⟩).lt_iff_lt.mp h1
    refine ⟨canon ρ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCanonicalMatching_canon hρ₀ord⟩, ?_⟩
    have hstep : shiftPairs a'.val hp * embedLast (canon ρ₀) =
        σ * blockPerm (Equiv.swap k0 (Fin.last m')) *
          embedLast (blockPerm (sortPerm ρ₀)) := by
      rw [canon, map_mul, ← mul_assoc, hemb_eq]
      simp [τ, mul_assoc]
    have hemb_bp : ∃ π₁ : Equiv.Perm (Fin (m' + 1)),
        embedLast (blockPerm (sortPerm ρ₀)) = blockPerm π₁ := by
      let π₀ := sortPerm ρ₀
      let π₁ : Equiv.Perm (Fin (m' + 1)) :=
        ⟨fun k => if h : k.val < m' then (π₀ ⟨k.val, h⟩).castSucc else k,
         fun k => if h : k.val < m' then (π₀⁻¹ ⟨k.val, h⟩).castSucc else k,
         fun k => by
           by_cases h : k.val < m'
           · simp only [dite_eq_left h, Fin.val_castSucc, Fin.is_lt, dite_eq_left]
             exact Fin.ext (by change (π₀⁻¹ (π₀ ⟨k.val, h⟩)).val = k.val; rw [perm_inv_apply])
           · simp [h],
         fun k => by
           by_cases h : k.val < m'
           · simp only [dite_eq_left h, Fin.val_castSucc, Fin.is_lt, dite_eq_left]
             exact Fin.ext (by change (π₀ (π₀⁻¹ ⟨k.val, h⟩)).val = k.val; rw [perm_apply_inv])
           · simp [h]⟩
      refine ⟨π₁, ?_⟩
      refine Equiv.ext fun z => Fin.ext ?_
      rcases Nat.even_or_odd' z.val with ⟨k, hk | hk⟩
      · have hz : z = evenIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [evenIdx]; omega)
        rw [hz, blockPerm_even]
        by_cases hkm : k < m'
        · let k' : Fin m' := ⟨k, hkm⟩
          have h1 : evenIdx (⟨k, by omega⟩ : Fin (m' + 1)) = ⟨(evenIdx k').val, by omega⟩ := rfl
          rw [h1]
          change (embedLastFun (blockPerm π₀) ⟨(evenIdx k').val, by omega⟩).val = _
          rw [embedLastFun_lt]
          have hbe : (blockPerm π₀ (evenIdx k')).val = (evenIdx (π₀ k')).val :=
            congrArg Fin.val (blockPerm_even π₀ k')
          exact hbe.trans (by simp [evenIdx, π₁, hkm, k'])
        · change (embedLastFun (blockPerm π₀) (evenIdx ⟨k, by omega⟩)).val = _
          rw [embedLastFun_ge _ _ (by dsimp [evenIdx]; omega)]
          simp [evenIdx, π₁, hkm]
      · have hz : z = oddIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [oddIdx]; omega)
        rw [hz, blockPerm_odd]
        by_cases hkm : k < m'
        · let k' : Fin m' := ⟨k, hkm⟩
          have h1 : oddIdx (⟨k, by omega⟩ : Fin (m' + 1)) = ⟨(oddIdx k').val, by omega⟩ := rfl
          rw [h1]
          change (embedLastFun (blockPerm π₀) ⟨(oddIdx k').val, by omega⟩).val = _
          rw [embedLastFun_lt]
          have hbo : (blockPerm π₀ (oddIdx k')).val = (oddIdx (π₀ k')).val :=
            congrArg Fin.val (blockPerm_odd π₀ k')
          exact hbo.trans (by simp [oddIdx, π₁, hkm, k'])
        · change (embedLastFun (blockPerm π₀) (oddIdx ⟨k, by omega⟩)).val = _
          rw [embedLastFun_ge _ _ (by dsimp [oddIdx]; omega)]
          simp [oddIdx, π₁, hkm]
    obtain ⟨π₁, hπ₁⟩ := hemb_bp
    show canon (shiftPairs a'.val hp * embedLast (canon ρ₀)) = σ
    rw [hstep, hπ₁, mul_assoc, ← map_mul, canon_mul_blockPerm hcm.1,
      canon_eq_self_of_canonical hcm]
  symm
  unfold pfaffian
  refine Finset.sum_nbij ins hmem_ins hinj ?_ ?_
  · intro σ hσ
    obtain ⟨ρ, hρ, rfl⟩ := hsurj σ hσ
    exact ⟨ρ, hρ, rfl⟩
  · intro ρ hρ
    rw [hsign_ins, hprod_ins ρ hρ]

-- ============================================================================
-- 5. Padded Subsets and Pfaffian Representation of Spin Moments: W(S) = Pf(Ω_T)
-- ============================================================================

/-- Padded 1-based site set in `{0, ..., L}` for `S ⊆ Fin L`:
maps `i ↦ i + 1` and prepends virtual site `0` when `|S|` is odd. -/
def paddedSet {L : ℕ} (S : Finset (Fin L)) : Finset ℕ :=
  let S1 := S.image (fun i : Fin L => i.val + 1)
  if S.card % 2 = 0 then S1 else insert 0 S1

lemma zero_notMem_image_succ {L : ℕ} (S : Finset (Fin L)) :
    (0 : ℕ) ∉ S.image (fun i : Fin L => i.val + 1) := by
  simp

lemma card_image_succ {L : ℕ} (S : Finset (Fin L)) :
    (S.image (fun i : Fin L => i.val + 1)).card = S.card := by
  refine Finset.card_image_of_injective S ?_
  intro a b h; dsimp at h; exact Fin.ext (by omega)

lemma paddedSet_card_even {L : ℕ} (S : Finset (Fin L)) :
    (paddedSet S).card % 2 = 0 := by
  unfold paddedSet
  split_ifs with h
  · rw [card_image_succ]; exact h
  · rw [Finset.card_insert_of_notMem (zero_notMem_image_succ S), card_image_succ]; omega

/-- Half-cardinality `m` of `paddedSet S`, satisfying `2 * m = (paddedSet S).card`. -/
def halfCard {L : ℕ} (S : Finset (Fin L)) : ℕ := (paddedSet S).card / 2

lemma two_mul_halfCard {L : ℕ} (S : Finset (Fin L)) :
    2 * halfCard S = (paddedSet S).card := by
  have he := paddedSet_card_even S
  unfold halfCard
  omega

/-- Strictly increasing enumeration `T_S : Fin (2 * m) ↪o ℕ` of `paddedSet S`. -/
def paddedEnum {L : ℕ} (S : Finset (Fin L)) : Fin (2 * halfCard S) ↪o ℕ :=
  (paddedSet S).orderEmbOfFin (two_mul_halfCard S).symm

lemma paddedEnum_mem {L : ℕ} (S : Finset (Fin L)) (a : Fin (2 * halfCard S)) :
    paddedEnum S a ∈ paddedSet S :=
  Finset.orderEmbOfFin_mem (paddedSet S) (two_mul_halfCard S).symm a

lemma paddedEnum_le {L : ℕ} (S : Finset (Fin L)) (a : Fin (2 * halfCard S)) :
    paddedEnum S a ≤ L := by
  have hm := paddedEnum_mem S a
  unfold paddedSet at hm
  split_ifs at hm
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    omega
  · rcases Finset.mem_insert.mp hm with h0 | hm'
    · omega
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm'
      omega

/-- Pfaffian candidate for spin moment `W(S)`. -/
def pfaffianSpinMoment (L : ℕ) (S : Finset (Fin L)) : RateField L :=
  pfaffian (halfCard S) (fun u v => omega L (paddedEnum S u) (paddedEnum S v))

lemma pfaffian_congr_set {R : Type*} [CommRing R] (Ω : ℕ → ℕ → R)
    {m₁ m₂ : ℕ} (T₁ : Fin (2 * m₁) ↪o ℕ) (T₂ : Fin (2 * m₂) ↪o ℕ)
    (hset : Finset.univ.image T₁ = Finset.univ.image T₂) :
    pfaffian m₁ (fun u v => Ω (T₁ u) (T₁ v)) = pfaffian m₂ (fun u v => Ω (T₂ u) (T₂ v)) := by
  have hcard : 2 * m₁ = 2 * m₂ := by
    have h1 : (Finset.univ.image T₁).card = 2 * m₁ := by
      rw [Finset.card_image_of_injective _ T₁.injective, Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.image T₂).card = 2 * m₂ := by
      rw [Finset.card_image_of_injective _ T₂.injective, Finset.card_univ, Fintype.card_fin]
    rw [← h1, hset, h2]
  have hm : m₁ = m₂ := by omega
  subst hm
  have hTeq : T₁ = T₂ := by
    have h1 := Finset.orderEmbOfFin_unique' (s := Finset.univ.image T₁) (by
      rw [Finset.card_image_of_injective _ T₁.injective, Finset.card_univ, Fintype.card_fin])
      (fun a => Finset.mem_image_of_mem T₁ (Finset.mem_univ a))
    have h2 := Finset.orderEmbOfFin_unique' (s := Finset.univ.image T₁) (by
      rw [Finset.card_image_of_injective _ T₁.injective, Finset.card_univ, Fintype.card_fin])
      (fun a => hset ▸ Finset.mem_image_of_mem T₂ (Finset.mem_univ a))
    exact h1.trans h2.symm
  subst hTeq
  rfl

lemma image_paddedEnum {L : ℕ} (S : Finset (Fin L)) :
    Finset.univ.image (paddedEnum S) = paddedSet S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; exact paddedEnum_mem S a
  · intro hx
    have hrange := Finset.range_orderEmbOfFin (paddedSet S) (two_mul_halfCard S).symm
    have hx' : x ∈ Set.range (paddedEnum S) := hrange.symm ▸ hx
    exact hx'

lemma paddedSet_empty (L : ℕ) : paddedSet (∅ : Finset (Fin L)) = ∅ := by
  simp [paddedSet]

lemma pfaffianSpinMoment_empty (L : ℕ) : pfaffianSpinMoment L ∅ = 1 := by
  unfold pfaffianSpinMoment
  let T0 : Fin (2 * 0) ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun x : Fin 0 => x.elim0) (fun x => x.elim0)
  have h1 := pfaffian_congr_set (omega L) (paddedEnum (∅ : Finset (Fin L))) T0 (by
    rw [image_paddedEnum, paddedSet_empty]
    ext x
    simp only [Finset.notMem_empty, Finset.mem_image, Finset.mem_univ, true_and, false_iff,
      not_exists]
    intro a; exact a.elim0)
  rw [h1, pfaffian_zero]

lemma paddedSet_lowerSubset_no_collision {L : ℕ} {S : Finset (Fin L)} {i : Fin L}
    (hi : i ∈ S) (hnot : i.val ∉ paddedSet S) :
    paddedSet (lowerSubset S i) = insert i.val ((paddedSet S).erase (i.val + 1)) := by
  have hi_ne_not : i.val + 1 ≠ i.val := by omega
  by_cases h0 : i.val = 0
  · have heven : S.card % 2 = 0 := by
      by_contra hodd
      apply hnot
      simp [paddedSet, hodd, h0]
    have herase_odd : (S.erase i).card % 2 ≠ 0 := by
      have := Finset.card_erase_add_one hi
      omega
    have hlow : lowerSubset S i = S.erase i := by simp [lowerSubset, h0]
    rw [hlow]
    unfold paddedSet
    rw [ite_eq_right herase_odd, ite_eq_left heven, h0]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨j, ⟨hne, hj⟩, rfl⟩)
      · left; rfl
      · right
        exact ⟨by intro h; exact hne (Fin.ext (by omega)), j, hj, rfl⟩
    · rintro (rfl | ⟨hne, j, hj, rfl⟩)
      · left; rfl
      · right
        have hji : j ≠ i := fun h => hne (by subst h; omega)
        exact ⟨j, ⟨hji, hj⟩, rfl⟩
  · let pred : Fin L := ⟨i.val - 1, by omega⟩
    have hpred_not : pred ∉ S := by
      intro hmem
      apply hnot
      have h1 : i.val ∈ S.image (fun j : Fin L => j.val + 1) :=
        Finset.mem_image.mpr ⟨pred, hmem, by dsimp [pred]; omega⟩
      unfold paddedSet
      split_ifs
      · exact h1
      · exact Finset.mem_insert_of_mem h1
    have hlow : lowerSubset S i = insert pred (S.erase i) := by
      unfold lowerSubset
      rw [dite_eq_right h0]
      change (if pred ∈ S then (S.erase i).erase pred else insert pred (S.erase i)) = _
      rw [ite_eq_right hpred_not]
    have hcard : (insert pred (S.erase i)).card = S.card := by
      have hnot' : pred ∉ S.erase i := fun h => hpred_not (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot', Finset.card_erase_add_one hi]
    rw [hlow]
    unfold paddedSet
    rw [hcard]
    have himg : (insert pred (S.erase i)).image (fun j : Fin L => j.val + 1) =
        insert i.val ((S.image (fun j : Fin L => j.val + 1)).erase (i.val + 1)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨j, rfl | ⟨hne, hj⟩, rfl⟩
        · left; dsimp [pred]; omega
        · right
          exact ⟨by intro h; exact hne (Fin.ext (by omega)), j, hj, rfl⟩
      · rintro (rfl | ⟨hne, j, hj, rfl⟩)
        · exact ⟨pred, Or.inl rfl, by dsimp [pred]; omega⟩
        · have hji : j ≠ i := fun h => hne (by subst h; rfl)
          exact ⟨j, Or.inr ⟨hji, hj⟩, rfl⟩
    rw [himg]
    split_ifs
    · rfl
    · ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · simp [hx0]

lemma paddedSet_lowerSubset_collision {L : ℕ} {S : Finset (Fin L)} {i : Fin L}
    (hi : i ∈ S) (hcoll : i.val ∈ paddedSet S) :
    paddedSet (lowerSubset S i) = ((paddedSet S).erase (i.val + 1)).erase i.val := by
  by_cases h0 : i.val = 0
  · have hodd : S.card % 2 ≠ 0 := by
      intro heven
      unfold paddedSet at hcoll
      rw [ite_eq_left heven, h0] at hcoll
      exact zero_notMem_image_succ S hcoll
    have herase_even : (S.erase i).card % 2 = 0 := by
      have := Finset.card_erase_add_one hi
      omega
    have hlow : lowerSubset S i = S.erase i := by simp [lowerSubset, h0]
    rw [hlow]
    unfold paddedSet
    rw [ite_eq_left herase_even, ite_eq_right hodd, h0]
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨j, ⟨hji, hj⟩, rfl⟩
      exact ⟨by omega, by intro h; exact hji (Fin.ext (by omega)), Or.inr ⟨j, hj, rfl⟩⟩
    · rintro ⟨hx0, hx1, rfl | ⟨j, hj, rfl⟩⟩
      · exact absurd rfl hx0
      · have hji : j ≠ i := fun h => hx1 (by subst h; omega)
        exact ⟨j, ⟨hji, hj⟩, rfl⟩
  · let pred : Fin L := ⟨i.val - 1, by omega⟩
    have hpred : pred ∈ S := by
      unfold paddedSet at hcoll
      have hm : i.val ∈ S.image (fun j : Fin L => j.val + 1) := by
        split_ifs at hcoll
        · exact hcoll
        · rcases Finset.mem_insert.mp hcoll with hzero | hm'
          · omega
          · exact hm'
      obtain ⟨j, hj, hjval⟩ := Finset.mem_image.mp hm
      have hjeq : j = pred := Fin.ext (by dsimp [pred]; omega)
      exact hjeq ▸ hj
    have hlow : lowerSubset S i = (S.erase i).erase pred := by
      unfold lowerSubset
      rw [dite_eq_right h0]
      change (if pred ∈ S then (S.erase i).erase pred else insert pred (S.erase i)) = _
      rw [ite_eq_left hpred]
    have hpred_ne : pred ≠ i := fun h => by have := congrArg Fin.val h; dsimp [pred] at this; omega
    have hpred_mem : pred ∈ S.erase i := Finset.mem_erase.mpr ⟨hpred_ne, hpred⟩
    have hcard : ((S.erase i).erase pred).card + 2 = S.card := by
      have h1 := Finset.card_erase_add_one hpred_mem
      have h2 := Finset.card_erase_add_one hi
      omega
    have hpar : ((S.erase i).erase pred).card % 2 = S.card % 2 := by omega
    rw [hlow]
    unfold paddedSet
    rw [hpar]
    have himg : ((S.erase i).erase pred).image (fun j : Fin L => j.val + 1) =
        ((S.image (fun j : Fin L => j.val + 1)).erase (i.val + 1)).erase i.val := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨j, ⟨hjp, hji, hjS⟩, rfl⟩
        exact ⟨by intro h; exact hjp (Fin.ext (by dsimp [pred]; omega)),
               by intro h; exact hji (Fin.ext (by omega)),
               j, hjS, rfl⟩
      · rintro ⟨hx1, hx2, j, hjS, rfl⟩
        have hjp : j ≠ pred := fun h => hx1 (by subst h; dsimp [pred]; omega)
        have hji : j ≠ i := fun h => hx2 (by subst h; rfl)
        exact ⟨j, ⟨hjp, hji, hjS⟩, rfl⟩
    rw [himg]
    split_ifs
    · rfl
    · ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hx0 : x = 0
      · subst hx0
        have hne2 : (0 : ℕ) ≠ i.val := by omega
        simp [hne2]
      · simp [hx0]

/-- Pfaffians satisfy the exact spin-moment stationarity recurrence Eq. (1). -/
theorem pfaffianSpinMoment_recurrence (L : ℕ) :
    SpinRecurrence L (pfaffianSpinMoment L) := by
  intro S
  unfold pfaffianSpinMoment
  have hs_eq : sSumFrac L S = ∑ a : Fin (2 * halfCard S), sExt L (paddedEnum S a) := by
    rw [sSumFrac_eq]
    have hsum1 : ∑ i ∈ S, sFrac L i = ∑ i ∈ S, sExt L (i.val + 1) :=
      Finset.sum_congr rfl (fun i _ => (sExt_succ L i).symm)
    rw [hsum1]
    rw [← Finset.sum_image (f := fun x => sExt L x) (g := fun i : Fin L => i.val + 1)
      (fun a _ b _ h => by dsimp at h; exact Fin.ext (by omega))]
    have hsum_pad : ∑ x ∈ paddedSet S, sExt L x =
        ∑ x ∈ S.image (fun i : Fin L => i.val + 1), sExt L x := by
      unfold paddedSet
      split_ifs
      · rfl
      · rw [Finset.sum_insert (zero_notMem_image_succ S), sExt_zero, zero_add]
    rw [← hsum_pad, ← image_paddedEnum S, Finset.sum_image (fun _ _ _ _ h => (paddedEnum S).injective h)]
  rw [hs_eq]
  rw [sum_s_mul_pfaffian (sExt L) (dExt L) (omega L) (omegaU L)
    (fun i j hij hj => omega_recurrence L hij hj) (paddedEnum S) (paddedEnum S).strictMono
    (paddedEnum_le S)]
  -- Evaluate each lowered term `a : Fin (2 * halfCard S)` using no-collision vs collision.
  have hterm_eval : ∀ a : Fin (2 * halfCard S),
      dExt L (paddedEnum S a) *
        ∑ σ ∈ canonicalMatchings (halfCard S),
          (Equiv.Perm.sign σ : RateField L) * loweredEdgeProd (omega L) (omegaU L) (paddedEnum S) σ a =
      if h : 0 < paddedEnum S a then
        dExt L (paddedEnum S a) *
          pfaffianSpinMoment L (lowerSubset S ⟨paddedEnum S a - 1, by
            have := paddedEnum_le S a; omega⟩)
      else 0 := by
    intro a
    by_cases hpos : 0 < paddedEnum S a
    · rw [dite_eq_left hpos]
      congr 1
      let i : Fin L := ⟨paddedEnum S a - 1, by have := paddedEnum_le S a; omega⟩
      have hi_val : i.val + 1 = paddedEnum S a := by dsimp [i]; omega
      have hi_mem : i ∈ S := by
        have hm := paddedEnum_mem S a
        unfold paddedSet at hm
        have hm' : paddedEnum S a ∈ S.image (fun j : Fin L => j.val + 1) := by
          split_ifs at hm
          · exact hm
          · rcases Finset.mem_insert.mp hm with h0 | hm1
            · omega
            · exact hm1
        obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp hm'
        have hji : j = i := Fin.ext (by omega)
        exact hji ▸ hj
      by_cases hcoll : i.val ∈ paddedSet S
      · -- Collision case: `i.val` is present in `paddedSet S`, necessarily at position `a - 1`.
        have ha_pos : 0 < a.val := by
          by_contra h0
          have ha0 : a = ⟨0, by have := a.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          have hmem0 : i.val ∈ Finset.univ.image (paddedEnum S) := (image_paddedEnum S).symm ▸ hcoll
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem0
          have hlt : paddedEnum S b < paddedEnum S a := by omega
          have hba : b < a := (paddedEnum S).lt_iff_lt.mp hlt
          rw [ha0] at hba
          exact Nat.not_lt_zero b.val hba
        let a' : Fin (2 * halfCard S) := ⟨a.val - 1, by omega⟩
        have hadj : a'.val + 1 = a.val := by dsimp [a']; omega
        have hTadj : paddedEnum S a' = paddedEnum S a - 1 := by
          have hmem0 : i.val ∈ Finset.univ.image (paddedEnum S) := (image_paddedEnum S).symm ▸ hcoll
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem0
          have hlt : paddedEnum S b < paddedEnum S a := by omega
          have hba : b < a := (paddedEnum S).lt_iff_lt.mp hlt
          have hle : b ≤ a' := show b.val ≤ a.val - 1 by have : b.val < a.val := hba; omega
          have h1 : paddedEnum S b ≤ paddedEnum S a' := (paddedEnum S).monotone hle
          have h2 : paddedEnum S a' < paddedEnum S a :=
            (paddedEnum S).strictMono (show a' < a by dsimp [a']; omega)
          omega
        rw [← Finset.sum_filter_add_sum_filter_not (canonicalMatchings (halfCard S))
          (fun σ => pairsAdj σ a' a)]
        rw [unpaired_collision_sum_zero (omega L) (omegaU L) (fun u v h => omegaU_of_lt L h)
          (paddedEnum S) (paddedEnum S).strictMono a' a hadj hTadj, add_zero]
        have hm_pos : 0 < halfCard S := by have := a.isLt; omega
        obtain ⟨m', hm⟩ : ∃ m', halfCard S = m' + 1 := ⟨halfCard S - 1, by omega⟩
        have hsub : ∀ (T : Fin (2 * (m' + 1)) ↪o ℕ) (b' b : Fin (2 * (m' + 1)))
            (hbadj : b'.val + 1 = b.val) (hTb : T b' = T b - 1)
            (himgT : Finset.univ.image T = paddedSet S) (hTbi : T b = i.val + 1),
            (∑ σ ∈ (canonicalMatchings (m' + 1)).filter (fun σ => pairsAdj σ b' b),
              (Equiv.Perm.sign σ : RateField L) * loweredEdgeProd (omega L) (omegaU L) T σ b) =
            pfaffianSpinMoment L (lowerSubset S i) := by
          intro T b' b hbadj hTb himgT hTbi
          rw [paired_collision_sum (omega L) (omegaU L) (omegaU_diag L) T b' b hbadj hTb]
          unfold pfaffianSpinMoment
          refine pfaffian_congr_set (omega L)
            ((skipAdj b').trans T) (paddedEnum (lowerSubset S i)) ?_
          rw [image_paddedEnum, paddedSet_lowerSubset_collision hi_mem hcoll]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, RelEmbedding.trans_apply,
            Finset.mem_erase]
          constructor
          · rintro ⟨u, rfl⟩
            have hne1 : skipAdj b' u ≠ b' := skipAdj_ne_left b' u
            have hne2 : skipAdj b' u ≠ b := skipAdj_ne_right b' b hbadj u
            refine ⟨fun h => hne1 (T.injective (by omega)),
                    fun h => hne2 (T.injective (by omega)),
                    himgT ▸ Finset.mem_image_of_mem T (Finset.mem_univ _)⟩
          · rintro ⟨hx1, hx2, hxS⟩
            have hx' : x ∈ Finset.univ.image T := himgT.symm ▸ hxS
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx'
            have hne1 : v ≠ b' := fun h => hx1 (by subst h; omega)
            have hne2 : v ≠ b := fun h => hx2 (by subst h; exact hTbi)
            have hv_ne1 : v.val ≠ b'.val := fun h => hne1 (Fin.ext h)
            have hv_ne2 : v.val ≠ b'.val + 1 := fun h => hne2 (Fin.ext (by omega))
            by_cases hvlt : v.val < b'.val
            · refine ⟨⟨v.val, by omega⟩, ?_⟩
              congr 1
              refine Fin.ext ?_
              change (if v.val < b'.val then (⟨v.val, by omega⟩ : Fin (2 * (m' + 1)))
                else ⟨v.val + 2, by omega⟩).val = v.val
              simp [hvlt]
            · refine ⟨⟨v.val - 2, by omega⟩, ?_⟩
              congr 1
              have hgt : ¬ (v.val - 2 < b'.val) := by omega
              refine Fin.ext ?_
              change (if v.val - 2 < b'.val then (⟨v.val - 2, by omega⟩ : Fin (2 * (m' + 1)))
                else ⟨v.val - 2 + 2, by omega⟩).val = v.val
              simp [hgt]; omega
        let eCast : Fin (2 * (m' + 1)) ≃o Fin (2 * halfCard S) :=
          Fin.castOrderIso (by rw [hm])
        let T' : Fin (2 * (m' + 1)) ↪o ℕ := eCast.toOrderEmbedding.trans (paddedEnum S)
        let b' : Fin (2 * (m' + 1)) := eCast.symm a'
        let b : Fin (2 * (m' + 1)) := eCast.symm a
        have hbadj : b'.val + 1 = b.val := by
          simpa [b', b, eCast] using hadj
        have hTb : T' b' = T' b - 1 := by
          simpa [T', b', b] using hTadj
        have himgT : Finset.univ.image T' = paddedSet S := by
          rw [← image_paddedEnum S]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, T', RelEmbedding.trans_apply]
          constructor
          · rintro ⟨u, rfl⟩; exact ⟨eCast u, rfl⟩
          · rintro ⟨u, rfl⟩; exact ⟨eCast.symm u, by simp⟩
        have hTbi : T' b = i.val + 1 := by
          simpa [T', b] using hi_val.symm
        have hcast_sum :
            ∀ (n : ℕ) (hn : n = m' + 1) (f : Fin (2 * n) ↪o ℕ) (u' u : Fin (2 * n)),
              let eC : Fin (2 * (m' + 1)) ≃o Fin (2 * n) := Fin.castOrderIso (by rw [hn])
              (∑ σ ∈ (canonicalMatchings n).filter (fun σ => pairsAdj σ u' u),
                (Equiv.Perm.sign σ : RateField L) * loweredEdgeProd (omega L) (omegaU L) f σ u) =
              (∑ σ ∈ (canonicalMatchings (m' + 1)).filter (fun σ => pairsAdj σ (eC.symm u') (eC.symm u)),
                (Equiv.Perm.sign σ : RateField L) *
                  loweredEdgeProd (omega L) (omegaU L) (eC.toOrderEmbedding.trans f) σ (eC.symm u)) := by
          intro n hn
          subst hn
          intro f u' u
          rfl
        rw [hcast_sum (halfCard S) hm (paddedEnum S) a' a]
        exact hsub T' b' b hbadj hTb himgT hTbi
      · have hnocoll : ∀ b : Fin (2 * halfCard S), b < a →
            paddedEnum S b < paddedEnum S a - 1 := by
          intro b hba
          have hlt : paddedEnum S b < paddedEnum S a := (paddedEnum S).strictMono hba
          have hne : paddedEnum S b ≠ i.val := fun h => hcoll (h ▸ paddedEnum_mem S b)
          omega
        rw [no_collision_sum (omega L) (omegaU L) (fun u v h => omegaU_of_lt L h)
          (paddedEnum S) a hnocoll]
        have hmono' : StrictMono (Function.update (paddedEnum S) a (paddedEnum S a - 1)) := by
          intro u v huv
          by_cases hu : u = a
          · subst hu
            have hv : v ≠ u := ne_of_gt huv
            rw [Function.update_self, Function.update_of_ne hv]
            have := (paddedEnum S).strictMono huv
            omega
          · by_cases hv : v = a
            · subst hv
              rw [Function.update_of_ne hu, Function.update_self]
              exact hnocoll u huv
            · rw [Function.update_of_ne hu, Function.update_of_ne hv]
              exact (paddedEnum S).strictMono huv
        let T' : Fin (2 * halfCard S) ↪o ℕ := OrderEmbedding.ofStrictMono _ hmono'
        unfold pfaffianSpinMoment
        refine pfaffian_congr_set (omega L) T' (paddedEnum (lowerSubset S i)) ?_
        rw [image_paddedEnum, paddedSet_lowerSubset_no_collision hi_mem hcoll]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, T', OrderEmbedding.coe_ofStrictMono,
          Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨u, rfl⟩
          by_cases hu : u = a
          · subst hu; left; rw [Function.update_self]
          · right
            rw [Function.update_of_ne hu]
            exact ⟨fun h => hu ((paddedEnum S).injective (by omega)), paddedEnum_mem S u⟩
        · rintro (rfl | ⟨hne, hxS⟩)
          · refine ⟨a, ?_⟩; rw [Function.update_self]
          · have hx' : x ∈ Finset.univ.image (paddedEnum S) := (image_paddedEnum S).symm ▸ hxS
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx'
            have hu : u ≠ a := fun h => hne (by subst h; exact hi_val.symm)
            refine ⟨u, ?_⟩
            rw [Function.update_of_ne hu]
    · rw [dite_eq_right hpos]
      have h0 : paddedEnum S a = 0 := by omega
      rw [h0, dExt_zero, zero_mul]
  rw [Finset.sum_congr rfl (fun a _ => hterm_eval a)]
  -- Match the nonzero terms (`paddedEnum S a > 0`) bijectively with `i ∈ S`.
  have hsum_img :
      (∑ a : Fin (2 * halfCard S),
        if h : 0 < paddedEnum S a then
          dExt L (paddedEnum S a) *
            pfaffianSpinMoment L (lowerSubset S ⟨paddedEnum S a - 1, by
              have := paddedEnum_le S a; omega⟩)
        else 0) =
      ∑ x ∈ paddedSet S,
        if h : 0 < x ∧ x ≤ L then
          dExt L x * pfaffianSpinMoment L (lowerSubset S ⟨x - 1, by omega⟩)
        else 0 := by
    rw [← image_paddedEnum S, Finset.sum_image (fun _ _ _ _ h => (paddedEnum S).injective h)]
    refine Finset.sum_congr rfl ?_
    intro a _
    have hle := paddedEnum_le S a
    by_cases hpos : 0 < paddedEnum S a
    · rw [dite_eq_left hpos, dite_eq_left ⟨hpos, hle⟩]
    · rw [dite_eq_right hpos, dite_eq_right (fun h => hpos h.1)]
  rw [hsum_img]
  have hdrop0 :
      (∑ x ∈ paddedSet S,
        if h : 0 < x ∧ x ≤ L then
          dExt L x * pfaffianSpinMoment L (lowerSubset S ⟨x - 1, by omega⟩)
        else 0) =
      ∑ x ∈ S.image (fun i : Fin L => i.val + 1),
        if h : 0 < x ∧ x ≤ L then
          dExt L x * pfaffianSpinMoment L (lowerSubset S ⟨x - 1, by omega⟩)
        else 0 := by
    unfold paddedSet
    split_ifs
    · rfl
    · rw [Finset.sum_insert (zero_notMem_image_succ S)]
      simp
  rw [hdrop0, Finset.sum_image (fun a _ b _ h => Fin.ext (by omega))]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hcond : 0 < i.val + 1 ∧ i.val + 1 ≤ L := ⟨by omega, by omega⟩
  rw [dite_eq_left hcond, dExt_succ]
  congr 2

/-- Main Pfaffian theorem: every stationary spin moment equals the canonical matching Pfaffian
of the triangular skew-symmetric kernel `Ω` on the padded site list `T_S`. -/
theorem stationarySpinMoment_eq_pfaffian (L : ℕ) (S : Finset (Fin L)) :
    stationarySpinMoment L S = pfaffianSpinMoment L S := by
  have heq : stationarySpinMoment L = pfaffianSpinMoment L :=
    spinRecurrence_unique L (stationarySpinMoment_recurrence L) (pfaffianSpinMoment_recurrence L)
      (by rw [stationarySpinMoment_empty, pfaffianSpinMoment_empty])
  exact congrFun heq S

/-- One-site spin moment equals `Ω_{0, k+1}`. -/
theorem stationarySpinMoment_singleton (L : ℕ) (k : Fin L) :
    stationarySpinMoment L {k} = omega L 0 (k.val + 1) := by
  rw [stationarySpinMoment_eq_pfaffian]
  unfold pfaffianSpinMoment
  let T2 : Fin (2 * 1) ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun x : Fin 2 => if x = 0 then 0 else k.val + 1) (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢)
  have hT20 : T2 0 = 0 := rfl
  have hT21 : T2 1 = k.val + 1 := rfl
  have hset : Finset.univ.image (paddedEnum ({k} : Finset (Fin L))) = Finset.univ.image T2 := by
    rw [image_paddedEnum]
    unfold paddedSet
    simp only [Finset.card_singleton, Nat.one_mod, one_ne_zero, ↓reduceIte, Finset.image_singleton]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, hT20⟩
      · exact ⟨1, hT21⟩
    · rintro ⟨a, rfl⟩
      fin_cases a
      · exact Or.inl hT20
      · exact Or.inr hT21
  rw [pfaffian_congr_set (omega L) (paddedEnum {k}) T2 hset, pfaffian_one, hT20, hT21]

/-- Two-site spin moment equals `Ω_{p+1, q+1}` for `p < q`. -/
theorem stationarySpinMoment_pair (L : ℕ) {p q : Fin L} (hpq : p < q) :
    stationarySpinMoment L {p, q} = omega L (p.val + 1) (q.val + 1) := by
  rw [stationarySpinMoment_eq_pfaffian]
  unfold pfaffianSpinMoment
  have hne : p ≠ q := ne_of_lt hpq
  let T2 : Fin (2 * 1) ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun x : Fin 2 => if x = 0 then p.val + 1 else q.val + 1) (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
      exact hpq)
  have hT20 : T2 0 = p.val + 1 := rfl
  have hT21 : T2 1 = q.val + 1 := rfl
  have hset : Finset.univ.image (paddedEnum ({p, q} : Finset (Fin L))) = Finset.univ.image T2 := by
    rw [image_paddedEnum]
    unfold paddedSet
    have hcard : ({p, q} : Finset (Fin L)).card = 2 := Finset.card_pair hne
    rw [hcard]
    simp only [Nat.mod_self, ↓reduceIte, Finset.image_insert, Finset.image_singleton]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, hT20⟩
      · exact ⟨1, hT21⟩
    · rintro ⟨a, rfl⟩
      fin_cases a
      · exact Or.inl hT20
      · exact Or.inr hT21
  rw [pfaffian_congr_set (omega L) (paddedEnum {p, q}) T2 hset, pfaffian_one, hT20, hT21]

-- ============================================================================
-- 6. Exterior Algebra Link: `topCoeff ((bivector A)^m) = m! * pfaffian m A`
-- ============================================================================

/-- Standard basis vector `e_p` in `Fin n → R`. -/
def stdBasis {R : Type*} [CommRing R] {n : ℕ} (p : Fin n) : Fin n → R :=
  Pi.single p 1

/-- Strictly upper-triangular pairs `(p, q)` with `p < q` in `Fin n`. -/
def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.1 < e.2)

/-- Two-form (bivector) `∑_{p < q} A_{p,q} e_p ∧ e_q` in `ExteriorAlgebra R (Fin n → R)`. -/
def bivector (R : Type*) [CommRing R] (n : ℕ) (A : Fin n → Fin n → R) :
    ExteriorAlgebra R (Fin n → R) :=
  ∑ e ∈ upperPairs n, A e.1 e.2 •
    (ExteriorAlgebra.ι R (stdBasis (R := R) e.1) * ExteriorAlgebra.ι R (stdBasis (R := R) e.2))

lemma bivector_add (R : Type*) [CommRing R] (n : ℕ) (A B : Fin n → Fin n → R) :
    bivector R n (fun i j => A i j + B i j) = bivector R n A + bivector R n B := by
  simp [bivector, add_smul, Finset.sum_add_distrib]

lemma bivector_smul (R : Type*) [CommRing R] (n : ℕ) (c : R) (A : Fin n → Fin n → R) :
    bivector R n (fun i j => c * A i j) = c • bivector R n A := by
  simp [bivector, mul_smul, Finset.smul_sum]

/-- Decomposable bivector identity: `ι u * ι v = bivector (u ∧ v)`. -/
theorem bivector_wedge (R : Type*) [CommRing R] (n : ℕ) (u v : Fin n → R) :
    bivector R n (fun i j => u i * v j - v i * u j) =
      ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v := by
  have hdecomp : ∀ w : Fin n → R,
      ExteriorAlgebra.ι R w = ∑ i : Fin n, w i • ExteriorAlgebra.ι R (stdBasis (R := R) i) := by
    intro w
    have hw : w = ∑ i : Fin n, w i • stdBasis (R := R) i := by
      ext j
      simp [stdBasis, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul]
  rw [hdecomp u, hdecomp v, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  -- Partition `Fin n × Fin n` into `<`, `=`, `>`.
  have hpart :
      (∑ e : Fin n × Fin n, (u e.1 * v e.2) •
        (ExteriorAlgebra.ι R (stdBasis (R := R) e.1) *
          ExteriorAlgebra.ι R (stdBasis (R := R) e.2))) =
      (∑ e ∈ upperPairs n, (u e.1 * v e.2) •
        (ExteriorAlgebra.ι R (stdBasis (R := R) e.1) *
          ExteriorAlgebra.ι R (stdBasis (R := R) e.2))) +
      (∑ e ∈ (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.2 < e.1),
        (u e.1 * v e.2) •
        (ExteriorAlgebra.ι R (stdBasis (R := R) e.1) *
          ExteriorAlgebra.ι R (stdBasis (R := R) e.2))) := by
    have hunion :
        (Finset.univ : Finset (Fin n × Fin n)) =
          upperPairs n ∪
            (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.2 < e.1) ∪
            (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.1 = e.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, upperPairs, Finset.mem_filter,
        Finset.mem_product, true_and, true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hdisj1 : Disjoint (upperPairs n)
        ((Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.2 < e.1)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact lt_asymm ‹_› ‹_›
    have hdisj2 : Disjoint
        (upperPairs n ∪ (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.2 < e.1))
        ((Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.1 = e.2)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hlt | hgt
      · exact ne_of_lt (Finset.mem_filter.mp hlt).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp hgt).2 heq
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hdiag :
        (∑ e ∈ (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.1 = e.2),
          (u e.1 * v e.2) •
          (ExteriorAlgebra.ι R (stdBasis (R := R) e.1) *
            ExteriorAlgebra.ι R (stdBasis (R := R) e.2))) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro e he
      have h1 : e.1 = e.2 := (Finset.mem_filter.mp he).2
      rw [h1, ExteriorAlgebra.ι_sq_zero, smul_zero]
    rw [hdiag, add_zero]
  rw [hpart]
  have hlower :
      (∑ e ∈ (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.2 < e.1),
        (u e.1 * v e.2) •
        (ExteriorAlgebra.ι R (stdBasis (R := R) e.1) *
          ExteriorAlgebra.ι R (stdBasis (R := R) e.2))) =
      ∑ e ∈ upperPairs n, (-(v e.1 * u e.2)) •
        (ExteriorAlgebra.ι R (stdBasis (R := R) e.1) *
          ExteriorAlgebra.ι R (stdBasis (R := R) e.2)) := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ h
      simp only [upperPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and] at h ⊢
      exact h
    · intro a _ b _ h; exact Prod.swap_injective h
    · intro ⟨i, j⟩ h
      refine ⟨(j, i), ?_, rfl⟩
      simp only [Finset.mem_coe, upperPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and] at h ⊢
      exact h
    · intro ⟨i, j⟩ _
      dsimp [Prod.swap]
      have hswap :
          ExteriorAlgebra.ι R (stdBasis (R := R) i) * ExteriorAlgebra.ι R (stdBasis (R := R) j) =
            -(ExteriorAlgebra.ι R (stdBasis (R := R) j) *
              ExteriorAlgebra.ι R (stdBasis (R := R) i)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) _ _)
      rw [hswap, smul_neg, ← neg_smul, mul_comm (u i) (v j)]
  rw [hlower, ← Finset.sum_add_distrib, bivector]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [← add_smul, sub_eq_add_neg]

/-- Top-degree volume form functional `ExteriorAlgebra R (Fin n → R) →ₗ[R] R` built from
`Matrix.detRowAlternating` via `ExteriorAlgebra.liftAlternating`. -/
def topCoeff (R : Type*) [CommRing R] (n : ℕ) :
    ExteriorAlgebra R (Fin n → R) →ₗ[R] R :=
  ExteriorAlgebra.liftAlternating (R := R) (M := Fin n → R) (N := R)
    (fun i =>
      if h : i = n then
        (Matrix.detRowAlternating (n := Fin n) (R := R)).domDomCongr (Fin.castOrderIso h.symm).toEquiv
      else 0)

lemma topCoeff_ιMulti (R : Type*) [CommRing R] (n : ℕ) (v : Fin n → Fin n → R) :
    topCoeff R n (ExteriorAlgebra.ιMulti R n v) = Matrix.det (Matrix.of v) := by
  unfold topCoeff
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp only [↓reduceDIte]
  rfl

/-- Flatten `k` ordered pairs into a sequence of `2 * k` indices in `Fin n`. -/
def flattenPairs {k n : ℕ} (v : Fin k → Fin n × Fin n) (idx : Fin (2 * k)) : Fin n :=
  if idx.val % 2 = 0 then (v ⟨idx.val / 2, by omega⟩).1
  else (v ⟨idx.val / 2, by omega⟩).2

lemma flattenPairs_even {k n : ℕ} (v : Fin k → Fin n × Fin n) (r : Fin k) :
    flattenPairs v (evenIdx r) = (v r).1 := by
  unfold flattenPairs evenIdx
  have hmod : (2 * r.val) % 2 = 0 := by omega
  have hdiv : (2 * r.val) / 2 = r.val := by omega
  simp [hmod, hdiv]

lemma flattenPairs_odd {k n : ℕ} (v : Fin k → Fin n × Fin n) (r : Fin k) :
    flattenPairs v (oddIdx r) = (v r).2 := by
  unfold flattenPairs oddIdx
  have hdiv : (2 * r.val + 1) / 2 = r.val := by omega
  simp [hdiv]

lemma list_prod_pairs_eq_ιMulti (R : Type*) [CommRing R] {n : ℕ} :
    ∀ (k : ℕ) (v : Fin k → Fin n × Fin n),
      (List.ofFn (fun r : Fin k =>
        ExteriorAlgebra.ι R (stdBasis (R := R) (v r).1) *
          ExteriorAlgebra.ι R (stdBasis (R := R) (v r).2))).prod =
      ExteriorAlgebra.ιMulti R (2 * k) (fun idx => stdBasis (R := R) (flattenPairs v idx))
  | 0, v => by simp [ExteriorAlgebra.ιMulti_zero_apply]
  | k + 1, v => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_pairs_eq_ιMulti R k (fun r => v r.succ)]
    rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply]
    have hofFn :
        List.ofFn (fun idx : Fin (2 * (k + 1)) =>
          ExteriorAlgebra.ι R (stdBasis (R := R) (flattenPairs v idx))) =
        ExteriorAlgebra.ι R (stdBasis (R := R) (v 0).1) ::
        ExteriorAlgebra.ι R (stdBasis (R := R) (v 0).2) ::
        List.ofFn (fun idx : Fin (2 * k) =>
          ExteriorAlgebra.ι R (stdBasis (R := R) (flattenPairs (fun r => v r.succ) idx))) := by
      refine List.ext_getElem ?_ ?_
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          have h0 : (⟨0, by omega⟩ : Fin (2 * (k + 1))) = evenIdx (0 : Fin (k + 1)) := rfl
          rw [h0, flattenPairs_even]
        | succ i' =>
          cases i' with
          | zero =>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            have h1' : (⟨1, by omega⟩ : Fin (2 * (k + 1))) = oddIdx (0 : Fin (k + 1)) := rfl
            rw [h1', flattenPairs_odd]
          | succ i'' =>
            simp only [List.getElem_cons_succ, List.getElem_ofFn]
            congr 2
            unfold flattenPairs
            have hmod : (i'' + 2) % 2 = i'' % 2 := by omega
            have hdiv : (i'' + 2) / 2 = i'' / 2 + 1 := by omega
            simp only [hmod, hdiv]
            split_ifs <;> rfl
    rw [hofFn, List.prod_cons, List.prod_cons, mul_assoc]

lemma list_prod_bivector_expand (R : Type*) [CommRing R] (n : ℕ) :
    ∀ (k : ℕ) (A : Fin k → Fin n → Fin n → R),
      (List.ofFn (fun r : Fin k => bivector R n (A r))).prod =
        ∑ v : Fin k → upperPairs n,
          (∏ r : Fin k, A r (v r).1.1 (v r).1.2) •
            ExteriorAlgebra.ιMulti R (2 * k)
              (fun idx => stdBasis (R := R) (flattenPairs (fun r => (v r).1) idx))
  | 0, A => by
    simp [ExteriorAlgebra.ιMulti_zero_apply]
  | k + 1, A => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_bivector_expand R n k (fun r => A r.succ)]
    unfold bivector
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
    let eEquiv : (upperPairs n × (Fin k → upperPairs n)) ≃ (Fin (k + 1) → upperPairs n) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun r => w r.succ)
        left_inv := fun ⟨e, v⟩ => by ext <;> simp
        right_inv := fun w => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have hsum1 :
        (∑ e ∈ upperPairs n, ∑ v : Fin k → upperPairs n,
          (A 0 e.1 e.2 * ∏ r : Fin k, A r.succ (v r).1.1 (v r).1.2) •
            ((ExteriorAlgebra.ι R (stdBasis (R := R) e.1) *
              ExteriorAlgebra.ι R (stdBasis (R := R) e.2)) *
              ExteriorAlgebra.ιMulti R (2 * k)
                (fun idx => stdBasis (R := R) (flattenPairs (fun r => (v r).1) idx)))) =
        ∑ p : upperPairs n × (Fin k → upperPairs n),
          (A 0 p.1.1.1 p.1.1.2 * ∏ r : Fin k, A r.succ (p.2 r).1.1 (p.2 r).1.2) •
            ((ExteriorAlgebra.ι R (stdBasis (R := R) p.1.1.1) *
              ExteriorAlgebra.ι R (stdBasis (R := R) p.1.1.2)) *
              ExteriorAlgebra.ιMulti R (2 * k)
                (fun idx => stdBasis (R := R) (flattenPairs (fun r => (p.2 r).1) idx))) := by
      rw [Fintype.sum_prod_type]
      rw [← Finset.sum_attach (upperPairs n)]
      rfl
    rw [hsum1]
    refine Fintype.sum_equiv eEquiv _ _ ?_
    intro ⟨e, v⟩
    dsimp [eEquiv]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1
    rw [← list_prod_pairs_eq_ιMulti R k (fun r => (v r).1)]
    have hcons :
        (ExteriorAlgebra.ι R (stdBasis (R := R) e.1.1) *
          ExteriorAlgebra.ι R (stdBasis (R := R) e.1.2)) *
        (List.ofFn (fun r : Fin k =>
          ExteriorAlgebra.ι R (stdBasis (R := R) (v r).1.1) *
            ExteriorAlgebra.ι R (stdBasis (R := R) (v r).1.2))).prod =
        (List.ofFn (fun r : Fin (k + 1) =>
          ExteriorAlgebra.ι R (stdBasis (R := R) (Fin.cons (α := fun _ => upperPairs n) e v r).1.1) *
            ExteriorAlgebra.ι R (stdBasis (R := R) (Fin.cons (α := fun _ => upperPairs n) e v r).1.2))).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      simp
    rw [hcons, list_prod_pairs_eq_ιMulti R (k + 1) (fun r => (Fin.cons (α := fun _ => upperPairs n) e v r).1)]

lemma bivector_pow_eq_list_prod (R : Type*) [CommRing R] (n m : ℕ)
    (A : Fin n → Fin n → R) :
    (bivector R n A) ^ m = (List.ofFn (fun _ : Fin m => bivector R n A)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, List.ofFn_succ, List.prod_cons]

lemma det_stdBasis_eq {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → Fin n) :
    Matrix.det (Matrix.of (fun i : Fin n => stdBasis (R := R) (f i))) =
      if h : Function.Injective f then (Equiv.Perm.sign (Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)) : R)
      else 0 := by
  by_cases h : Function.Injective f
  · rw [dite_eq_left h]
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)
    have hM : Matrix.of (fun i : Fin n => stdBasis (R := R) (f i)) =
        (1 : Matrix (Fin n) (Fin n) R).submatrix σ id := by
      ext i j
      simp [stdBasis, Pi.single_apply, Matrix.one_apply, σ, eq_comm]
    rw [hM, Matrix.det_permute, Matrix.det_one, mul_one]
  · rw [dite_eq_right h]
    have hex : ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
      by_contra hall
      push Not at hall
      apply h
      intro i j hij
      by_contra hne
      exact hall i j hne hij
    obtain ⟨i, j, hij, hfeq⟩ := hex
    exact Matrix.det_zero_of_row_eq hij (by ext k; simp [stdBasis, hfeq])

/-- Exact exterior-algebra Pfaffian identity: `topCoeff ((bivector A)^m) = m! * pfaffian m A`. -/
theorem topCoeff_bivector_pow (R : Type*) [CommRing R] (m : ℕ)
    (A : Fin (2 * m) → Fin (2 * m) → R) :
    topCoeff R (2 * m) ((bivector R (2 * m) A) ^ m) =
      (m.factorial : R) * pfaffian m A := by
  classical
  rw [bivector_pow_eq_list_prod, list_prod_bivector_expand, map_sum]
  simp_rw [map_smul, smul_eq_mul, topCoeff_ιMulti, det_stdBasis_eq]
  let P : (Fin m → upperPairs (2 * m)) → Prop :=
    fun v => Function.Injective (flattenPairs (fun r => (v r).1))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero :
      (∑ v ∈ Finset.univ.filter (fun v => ¬ P v),
        (∏ r : Fin m, A (v r).1.1 (v r).1.2) *
          if h : Function.Injective (flattenPairs (fun r => (v r).1)) then
            (Equiv.Perm.sign (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)) : R)
          else 0) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro v hv
    have hnot : ¬ Function.Injective (flattenPairs (fun r => (v r).1)) :=
      (Finset.mem_filter.mp hv).2
    rw [dite_eq_right hnot, mul_zero]
  rw [hzero, add_zero]
  -- Biject `{ v // P v }` with `{ σ : Perm (Fin (2 * m)) // IsEdgeOrdered σ }`.
  let toPerm : { v : Fin m → upperPairs (2 * m) // P v } →
      { σ : Equiv.Perm (Fin (2 * m)) // IsEdgeOrdered σ } :=
    fun ⟨v, hv⟩ =>
      ⟨Equiv.ofBijective (flattenPairs (fun r => (v r).1)) (Finite.injective_iff_bijective.mp hv),
        fun k => by
          change flattenPairs (fun r => (v r).1) (evenIdx k) <
            flattenPairs (fun r => (v r).1) (oddIdx k)
          rw [flattenPairs_even, flattenPairs_odd]
          exact (Finset.mem_filter.mp (v k).2).2⟩
  let fromPerm : { σ : Equiv.Perm (Fin (2 * m)) // IsEdgeOrdered σ } →
      { v : Fin m → upperPairs (2 * m) // P v } :=
    fun ⟨σ, hσ⟩ =>
      ⟨fun r => ⟨(σ (evenIdx r), σ (oddIdx r)),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hσ r⟩⟩,
        by
          have hfeq : flattenPairs (fun r => (σ (evenIdx r), σ (oddIdx r))) = σ := by
            funext idx
            rcases Nat.even_or_odd' idx.val with ⟨k, hk | hk⟩
            · have hidx : idx = evenIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [evenIdx]; omega)
              rw [hidx]; exact flattenPairs_even _ _
            · have hidx : idx = oddIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [oddIdx]; omega)
              rw [hidx]; exact flattenPairs_odd _ _
          show Function.Injective (flattenPairs (fun r => (σ (evenIdx r), σ (oddIdx r))))
          rw [hfeq]; exact σ.injective⟩
  let ePerm : { v : Fin m → upperPairs (2 * m) // P v } ≃
      { σ : Equiv.Perm (Fin (2 * m)) // IsEdgeOrdered σ } :=
    { toFun := toPerm
      invFun := fromPerm
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext; funext r; apply Subtype.ext; apply Prod.ext
        · exact flattenPairs_even (fun r => (v r).1) r
        · exact flattenPairs_odd (fun r => (v r).1) r
      right_inv := fun ⟨σ, hσ⟩ => by
        refine Subtype.ext (Equiv.ext fun idx => ?_)
        rcases Nat.even_or_odd' idx.val with ⟨k, hk | hk⟩
        · have hidx : idx = evenIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [evenIdx]; omega)
          rw [hidx]; exact flattenPairs_even (fun r => (σ (evenIdx r), σ (oddIdx r))) _
        · have hidx : idx = oddIdx ⟨k, by omega⟩ := Fin.ext (by dsimp [oddIdx]; omega)
          rw [hidx]; exact flattenPairs_odd (fun r => (σ (evenIdx r), σ (oddIdx r))) _ }
  have hsum_sub :
      (∑ v ∈ Finset.univ.filter P,
        (∏ r : Fin m, A (v r).1.1 (v r).1.2) *
          if h : Function.Injective (flattenPairs (fun r => (v r).1)) then
            (Equiv.Perm.sign (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)) : R)
          else 0) =
      ∑ v : { v : Fin m → upperPairs (2 * m) // P v },
        (Equiv.Perm.sign (toPerm v).1 : R) * edgeProd m A (toPerm v).1 := by
    rw [Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun x => by simp)]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [dite_eq_left v.2, mul_comm]
    congr 1
    unfold edgeProd
    refine Finset.prod_congr rfl ?_
    intro r _
    change A (v.1 r).1.1 (v.1 r).1.2 =
      A (flattenPairs (fun r => (v.1 r).1) (evenIdx r))
        (flattenPairs (fun r => (v.1 r).1) (oddIdx r))
    rw [flattenPairs_even, flattenPairs_odd]
  rw [hsum_sub]
  rw [Fintype.sum_equiv (ePerm.trans (edgeOrderedEquiv m)) _
    (fun p => (Equiv.Perm.sign p.1.1 : R) * edgeProd m A p.1.1) ?_]
  · rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    unfold pfaffian
    rw [Finset.sum_subtype (canonicalMatchings m) (p := IsCanonicalMatching)
      (fun x => by simp [canonicalMatchings])]
  · intro v
    change (Equiv.Perm.sign (toPerm v).1 : R) * edgeProd m A (toPerm v).1 =
      (Equiv.Perm.sign (canon (toPerm v).1) : R) * edgeProd m A (canon (toPerm v).1)
    rw [sign_canon, edgeProd_canon]

/-- Any product of `m` bivectors with entries in a subring `S ⊆ K` has `topCoeff` in `S`. -/
theorem topCoeff_list_prod_bivector_mem_subring {K : Type*} [CommRing K]
    (S : Subring K) (m : ℕ) (A : Fin m → Fin (2 * m) → Fin (2 * m) → K)
    (hA : ∀ r p q, p < q → A r p q ∈ S) :
    topCoeff K (2 * m) (List.ofFn (fun r : Fin m => bivector K (2 * m) (A r))).prod ∈ S := by
  rw [list_prod_bivector_expand, map_sum]
  refine S.sum_mem ?_
  intro v _
  rw [map_smul, smul_eq_mul, topCoeff_ιMulti, det_stdBasis_eq]
  refine S.mul_mem ?_ ?_
  · refine S.prod_mem ?_
    intro r _
    exact hA r (v r).1.1 (v r).1.2 (Finset.mem_filter.mp (v r).2).2
  · split_ifs with h
    · exact intCast_mem S _
    · exact S.zero_mem

end

end AyyerGlauber
