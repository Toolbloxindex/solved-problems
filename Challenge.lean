module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RepresentationTheory.Basic

/-!
# The first-row criterion for full support and Steinberg vanishing in unipotent tensor squares

Statements of the main results from
[the manuscript](https://doi.org/10.5281/zenodo.24988303), settling Conjectures 1.2 and 4.1
of Letellier and Nam (Algebraic Combinatorics 8(4), 2025) for unipotent characters of
`GL_n(F_q)`.
-/

@[expose] public section

set_option warn.sorry false

namespace LetellierNam

/-- Ceiling of `n / 2`, i.e., `⌈n / 2⌉` in `ℕ`. -/
def ceilHalf (n : ℕ) : ℕ := (n + 1) / 2

lemma card_transpose_eq (d : YoungDiagram) : d.transpose.card = d.card := by
  change ((Equiv.prodComm ℕ ℕ).finsetCongr d.cells).card = d.cells.card
  simp

/-- A partition of `n`, represented by its Young diagram of `n` cells. -/
@[ext]
structure Part (n : ℕ) where
  diag : YoungDiagram
  card_eq : diag.card = n

namespace Part

variable {n : ℕ}

lemma part_eq_of_diag {μ ν : Part n} (h : μ.diag = ν.diag) : μ = ν :=
  Part.casesOn μ (fun d₁ c₁ =>
    Part.casesOn ν (fun d₂ c₂ (h' : d₁ = d₂) =>
      Eq.ndrec (motive := fun d => ∀ c, Part.mk d₁ c₁ = Part.mk d c)
        (fun _ => rfl) h' c₂)) h

instance instDecidableEqPart (n : ℕ) : DecidableEq (Part n) :=
  fun μ ν => decidable_of_iff (μ.diag.cells = ν.diag.cells)
    ⟨fun h => part_eq_of_diag (YoungDiagram.ext h), fun h => congrArg (fun x : Part n => x.diag.cells) h⟩

/-- Length of row `i` (0-indexed). -/
def rowLen (μ : Part n) (i : ℕ) : ℕ := μ.diag.rowLen i

/-- Length of column `j` (0-indexed). -/
def colLen (μ : Part n) (j : ℕ) : ℕ := μ.diag.colLen j

/-- First row length `μ₁ = μ.rowLen 0`. -/
def firstRow (μ : Part n) : ℕ := μ.rowLen 0

/-- Conjugate (transposed) partition `μ'`. -/
def conj (μ : Part n) : Part n where
  diag := μ.diag.transpose
  card_eq := (card_transpose_eq μ.diag).trans μ.card_eq

lemma rowLen_le_card (d : YoungDiagram) (i : ℕ) : d.rowLen i ≤ d.card := by
  rw [d.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma colLen_le_card (d : YoungDiagram) (j : ℕ) : d.colLen j ≤ d.card := by
  rw [d.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma mem_cells_lt_card {d : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ d.cells) :
    c.1 < d.card ∧ c.2 < d.card := by
  have h1 : c.1 < d.colLen c.2 := d.mem_iff_lt_colLen.mp hc
  have h2 : c.2 < d.rowLen c.1 := d.mem_iff_lt_rowLen.mp hc
  exact ⟨h1.trans_le (colLen_le_card d c.2), h2.trans_le (rowLen_le_card d c.1)⟩

lemma cells_subset_range_sq (μ : Part n) :
    μ.diag.cells ⊆ Finset.range n ×ˢ Finset.range n := by
  intro c hc
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  have h := mem_cells_lt_card hc
  rw [μ.card_eq] at h
  exact h

/-- `Part n` is finite since every diagram of size `n` fits inside `[0, n) × [0, n)`. -/
noncomputable instance instFintypePart (n : ℕ) : Fintype (Part n) :=
  Fintype.ofInjective
    (fun μ : Part n => (⟨μ.diag.cells, Finset.mem_powerset.mpr μ.cells_subset_range_sq⟩ :
      {s : Finset (ℕ × ℕ) // s ∈ (Finset.range n ×ˢ Finset.range n).powerset}))
    (fun _ _ h => part_eq_of_diag (YoungDiagram.ext (congrArg Subtype.val h)))

/-- Single-row partition `(n)`. -/
def rowPart (n : ℕ) : Part n where
  diag :=
    { cells := ({0} : Finset ℕ) ×ˢ Finset.range n
      isLowerSet := fun _ _ hle h =>
        Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr (Nat.eq_zero_of_le_zero
            (hle.1.trans_eq (Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_coe.mp h)).1))),
           Finset.mem_range.mpr (lt_of_le_of_lt hle.2
            (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h)).2))⟩) }
  card_eq :=
    (Finset.card_product {0} (Finset.range n)).trans
      ((congrArg (· * (Finset.range n).card) (Finset.card_singleton 0)).trans
        ((Nat.one_mul (Finset.range n).card).trans (Finset.card_range n)))

/-- Single-column partition `(1^n)`. -/
def colPart (n : ℕ) : Part n := (rowPart n).conj

/-- Number of odd-height columns of `τ`. -/
def oddColCount (τ : Part n) : ℕ :=
  ((Finset.range n).filter (fun j => τ.colLen j % 2 = 1)).card

/-- Total number of two-box vertical pairs in `τ`. -/
def evenPairCount (τ : Part n) : ℕ :=
  ∑ j ∈ Finset.range n, τ.colLen j / 2

instance instFintypeYoungDiagramCells (d : YoungDiagram) : Fintype {c : ℕ × ℕ // c ∈ d} :=
  Finset.fintypeCoeSort d.cells

/-- A semistandard Young tableau of shape `ρ` and content `lam` (`ρ, lam ⊢ n`). -/
@[ext]
structure SSYT {n : ℕ} (ρ lam : Part n) where
  entry : {c : ℕ × ℕ // c ∈ ρ.diag} → Fin n
  row_weak : ∀ {i j₁ j₂} (h₁ : (i, j₁) ∈ ρ.diag) (h₂ : (i, j₂) ∈ ρ.diag),
    j₁ ≤ j₂ → entry ⟨(i, j₁), h₁⟩ ≤ entry ⟨(i, j₂), h₂⟩
  col_strict : ∀ {i₁ i₂ j} (h₁ : (i₁, j) ∈ ρ.diag) (h₂ : (i₂, j) ∈ ρ.diag),
    i₁ < i₂ → entry ⟨(i₁, j), h₁⟩ < entry ⟨(i₂, j), h₂⟩
  content : ∀ k : Fin n, (Finset.univ.filter (fun c => entry c = k)).card = lam.rowLen k.1

lemma ssyt_injective {n : ℕ} {ρ lam : Part n} :
    Function.Injective (fun T : SSYT ρ lam => T.entry) := by
  intro T₁ T₂ h
  cases T₁; cases T₂; cases h; rfl

noncomputable instance instFintypeSSYT {n : ℕ} (ρ lam : Part n) : Fintype (SSYT ρ lam) :=
  Fintype.ofInjective (fun T : SSYT ρ lam => T.entry) ssyt_injective

/-- The Kostka number `K_{ρ, lam} = |SSYT(ρ, lam)|`. -/
noncomputable def kostka {n : ℕ} (ρ lam : Part n) : ℕ := Fintype.card (SSYT ρ lam)

end Part

section ClassicalDefs

open scoped BigOperators Classical TensorProduct

/-- The base group `B = (S_2)^r`. -/
abbrev GroupB (r : ℕ) := Fin r → Equiv.Perm (Fin 2)

/-- The Weyl/normalizer factor `W = S_r × S_s`. -/
abbrev GroupW (r s : ℕ) := Equiv.Perm (Fin r) × Equiv.Perm (Fin s)

/-- Conjugation action of `W = S_r × S_s` on `B = (S_2)^r`: `(w · b)_m = b_{w₁⁻¹ m}`. -/
def conjB {r s : ℕ} (w : GroupW r s) (b : GroupB r) : GroupB r :=
  fun m => b (w.1⁻¹ m)

/-- Bijection `(Fin r × Fin 2) ⊕ Fin s ≃ Fin n` for `2r + s = n`. -/
def splitEquiv {n : ℕ} (r s : ℕ) (hrs : 2 * r + s = n) :
    (Fin r × Fin 2) ⊕ Fin s ≃ Fin n where
  toFun
    | Sum.inl (m, a) =>
        ⟨2 * m.1 + a.1,
          Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.2 (2 * m.1)) (Nat.mul_le_mul_left 2 m.2))
            (hrs ▸ Nat.le_add_right (2 * r) s)⟩
    | Sum.inr j => ⟨2 * r + j.1, hrs ▸ Nat.add_lt_add_left j.2 (2 * r)⟩
  invFun x :=
    if h : x.1 < 2 * r then
      Sum.inl (⟨x.1 / 2, Nat.div_lt_of_lt_mul h⟩, ⟨x.1 % 2, Nat.mod_lt x.1 Nat.two_pos⟩)
    else
      Sum.inr ⟨x.1 - 2 * r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (hrs.symm ▸ x.2)⟩
  left_inv y := by
    cases y with
    | inl ma =>
      cases ma with
      | mk m a =>
        have hlt : 2 * m.1 + a.1 < 2 * r :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.2 (2 * m.1)) (Nat.mul_le_mul_left 2 m.2)
        dsimp only
        rw [dite_eq_left hlt]
        exact congrArg Sum.inl (Prod.ext
          (Fin.ext ((Nat.mul_add_div Nat.two_pos m.1 a.1).trans
            ((congrArg (m.1 + ·) (Nat.div_eq_of_lt a.2)).trans (Nat.add_zero m.1))))
          (Fin.ext ((Nat.mul_add_mod 2 m.1 a.1).trans (Nat.mod_eq_of_lt a.2))))
    | inr j =>
      have hnlt : ¬ 2 * r + j.1 < 2 * r := Nat.not_lt_of_ge (Nat.le_add_right (2 * r) j.1)
      dsimp only
      rw [dite_eq_right hnlt]
      exact congrArg Sum.inr (Fin.ext (Nat.add_sub_cancel_left (2 * r) j.1))
  right_inv x := by
    dsimp only
    cases Nat.decLt x.1 (2 * r) with
    | isFalse hlt =>
      rw [dite_eq_right hlt]
      exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt))
    | isTrue hlt =>
      rw [dite_eq_left hlt]
      exact Fin.ext (Nat.div_add_mod x.1 2)

/-- Action of `b ∈ B = (S_2)^r` on `(Fin r × Fin 2) ⊕ Fin s`. -/
def actSumB {r s : ℕ} (b : GroupB r) : Equiv.Perm ((Fin r × Fin 2) ⊕ Fin s) :=
  Equiv.sumCongr
    { toFun := fun p => (p.1, b p.1 p.2)
      invFun := fun p => (p.1, (b p.1)⁻¹ p.2)
      left_inv := fun ⟨m, a⟩ => by simp
      right_inv := fun ⟨m, a⟩ => by simp }
    (Equiv.refl (Fin s))

/-- Action of `w ∈ W = S_r × S_s` on `(Fin r × Fin 2) ⊕ Fin s`. -/
def actSumW {r s : ℕ} (w : GroupW r s) : Equiv.Perm ((Fin r × Fin 2) ⊕ Fin s) :=
  Equiv.sumCongr (Equiv.prodCongr w.1 (Equiv.refl (Fin 2))) w.2

/-- Embedding `B = (S_2)^r ↪ S_n`. -/
def embedB {n : ℕ} (r s : ℕ) (hrs : 2 * r + s = n) : GroupB r →* Equiv.Perm (Fin n) where
  toFun b := (splitEquiv r s hrs).permCongr (actSumB b)
  map_one' := by
    ext x
    change ((splitEquiv r s hrs) (actSumB (1 : GroupB r) ((splitEquiv r s hrs).symm x))).1 = x.1
    have h1 : actSumB (s := s) (1 : GroupB r) = 1 := by
      ext u; rcases u with ⟨m, a⟩ | j <;> rfl
    rw [h1, Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  map_mul' b₁ b₂ := by
    ext x
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    congr 1
    cases (splitEquiv r s hrs).symm x <;> rfl

/-- Embedding `W = S_r × S_s ↪ S_n`. -/
def embedW {n : ℕ} (r s : ℕ) (hrs : 2 * r + s = n) : GroupW r s →* Equiv.Perm (Fin n) where
  toFun w := (splitEquiv r s hrs).permCongr (actSumW w)
  map_one' := by
    ext x
    change ((splitEquiv r s hrs) (actSumW (1 : GroupW r s) ((splitEquiv r s hrs).symm x))).1 = x.1
    have h1 : actSumW (1 : GroupW r s) = 1 := by
      ext u; rcases u with ⟨m, a⟩ | j <;> rfl
    rw [h1, Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  map_mul' w₁ w₂ := by
    ext x
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    congr 1
    cases (splitEquiv r s hrs).symm x <;> rfl

lemma embedW_conj_embedB {n : ℕ} (r s : ℕ) (hrs : 2 * r + s = n)
    (w : GroupW r s) (b : GroupB r) :
    embedW r s hrs w * embedB r s hrs b * (embedW r s hrs w)⁻¹ =
      embedB r s hrs (conjB w b) := by
  have hinv : (embedW r s hrs w)⁻¹ = embedW r s hrs w⁻¹ := (map_inv (embedW r s hrs) w).symm
  rw [hinv]
  ext x
  simp only [embedW, embedB, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  congr 1
  rcases (splitEquiv r s hrs).symm x with ⟨m, a⟩ | j
  · simp [actSumW, actSumB, conjB]
  · simp [actSumW, actSumB]

/-- The sign character `ε = sgn^{⊠ r} : B → ℤˣ`. -/
def epsChar (r : ℕ) : GroupB r →* ℤˣ where
  toFun b := ∏ m : Fin r, Equiv.Perm.sign (b m)
  map_one' := by simp
  map_mul' b₁ b₂ := by
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

lemma epsChar_conjB {r s : ℕ} (w : GroupW r s) (b : GroupB r) :
    epsChar r (conjB w b) = epsChar r b := by
  unfold epsChar conjB
  exact Equiv.prod_comp w.1⁻¹ (fun m => Equiv.Perm.sign (b m))

/-- Cells of a partition `η ⊢ n`. -/
abbrev Cells {n : ℕ} (η : Part n) := {c : ℕ × ℕ // c ∈ η.diag}

/-- Canonical bijection between the cells of `η ⊢ n` and `Fin n`. -/
noncomputable def cellEquiv {n : ℕ} (η : Part n) : Cells η ≃ Fin n :=
  Fintype.equivFinOfCardEq (by
    change Fintype.card {c : ℕ × ℕ // c ∈ η.diag.cells} = n
    rw [Fintype.card_coe, ← YoungDiagram.card, η.card_eq])

/-- Row stabilizer `R_η ≤ Perm (Cells η)`. -/
def rowStab {n : ℕ} (η : Part n) : Subgroup (Equiv.Perm (Cells η)) where
  carrier := {p | ∀ c : Cells η, (p c).1.1 = c.1.1}
  mul_mem' {p₁ p₂} h₁ h₂ c := by rw [Equiv.Perm.mul_apply, h₁, h₂]
  one_mem' _ := rfl
  inv_mem' {p} h c := by
    have := h (p⁻¹ c)
    simpa using this.symm

/-- Column stabilizer `C_η ≤ Perm (Cells η)`. -/
def colStab {n : ℕ} (η : Part n) : Subgroup (Equiv.Perm (Cells η)) where
  carrier := {q | ∀ c : Cells η, (q c).1.2 = c.1.2}
  mul_mem' {q₁ q₂} h₁ h₂ c := by rw [Equiv.Perm.mul_apply, h₁, h₂]
  one_mem' _ := rfl
  inv_mem' {q} h c := by
    have := h (q⁻¹ c)
    simpa using this.symm

/-- Group algebra `ℂ[S_n]`. -/
abbrev AlgSn (n : ℕ) := MonoidAlgebra ℂ (Equiv.Perm (Fin n))

/-- Transporting `Perm (Cells η) ≃* Perm (Fin n)`. -/
noncomputable def permCellEquiv {n : ℕ} (η : Part n) :
    Equiv.Perm (Cells η) ≃* Equiv.Perm (Fin n) where
  toEquiv := (cellEquiv η).permCongr
  map_mul' a b := by
    ext i
    simp [Equiv.permCongr_apply]

/-- Row stabilizer in `S_n`. -/
noncomputable def rowStabFin {n : ℕ} (η : Part n) : Subgroup (Equiv.Perm (Fin n)) :=
  (rowStab η).map (permCellEquiv η).toMonoidHom

/-- Column stabilizer in `S_n`. -/
noncomputable def colStabFin {n : ℕ} (η : Part n) : Subgroup (Equiv.Perm (Fin n)) :=
  (colStab η).map (permCellEquiv η).toMonoidHom

/-- Row symmetrizer `a_η = ∑_{p ∈ R_η} p` in `ℂ[S_n]`. -/
noncomputable def aElem {n : ℕ} (η : Part n) : AlgSn n :=
  ∑ p : rowStabFin η, MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) p.1

/-- Column antisymmetrizer `b_η = ∑_{q ∈ C_η} sgn(q) q` in `ℂ[S_n]`. -/
noncomputable def bElem {n : ℕ} (η : Part n) : AlgSn n :=
  ∑ q : colStabFin η, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) •
    MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) q.1

/-- Young symmetrizer `c_η = b_η · a_η` in `ℂ[S_n]`. -/
noncomputable def cElem {n : ℕ} (η : Part n) : AlgSn n :=
  bElem η * aElem η

/-- The complex Specht module `S^η = ℂ[S_n] · c_η` as a subspace of `ℂ[S_n]`. -/
noncomputable def SpechtModule {n : ℕ} (η : Part n) : Submodule ℂ (AlgSn n) :=
  LinearMap.range (LinearMap.mulRight ℂ (cElem η))

/-- Left `S_n`-representation on the Specht module `S^η`. -/
noncomputable def spechtRep {n : ℕ} (η : Part n) :
    Representation ℂ (Equiv.Perm (Fin n)) (SpechtModule η) where
  toFun g :=
    { toFun := fun v =>
        ⟨MonoidAlgebra.of ℂ _ g * v.1, by
          rcases v.2 with ⟨x, hx⟩
          exact ⟨MonoidAlgebra.of ℂ _ g * x, by
            change (MonoidAlgebra.of ℂ _ g * x) * cElem η = MonoidAlgebra.of ℂ _ g * v.1
            rw [mul_assoc]; exact congrArg (MonoidAlgebra.of ℂ _ g * ·) hx⟩⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) }
  map_one' := by
    ext v : 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, one_mul]
    rfl
  map_mul' g₁ g₂ := by
    ext v : 1
    apply Subtype.ext
    change MonoidAlgebra.of ℂ _ (g₁ * g₂) * v.1 =
      MonoidAlgebra.of ℂ _ g₁ * (MonoidAlgebra.of ℂ _ g₂ * v.1)
    rw [map_mul, mul_assoc]

lemma M_space_add_mem {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n)
    {u v : SpechtModule η}
    (hu : ∀ b : GroupB r, spechtRep η (embedB r s hrs b) u = ((epsChar r b : ℤ) : ℂ) • u)
    (hv : ∀ b : GroupB r, spechtRep η (embedB r s hrs b) v = ((epsChar r b : ℤ) : ℂ) • v) :
    ∀ b : GroupB r, spechtRep η (embedB r s hrs b) (u + v) = ((epsChar r b : ℤ) : ℂ) • (u + v) := by
  intro b; rw [map_add, hu b, hv b, smul_add]

lemma M_space_zero_mem {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    ∀ b : GroupB r, spechtRep η (embedB r s hrs b) 0 = ((epsChar r b : ℤ) : ℂ) • (0 : SpechtModule η) := by
  intro b; simp

lemma M_space_smul_mem {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n)
    (c : ℂ) {v : SpechtModule η}
    (hv : ∀ b : GroupB r, spechtRep η (embedB r s hrs b) v = ((epsChar r b : ℤ) : ℂ) • v) :
    ∀ b : GroupB r, spechtRep η (embedB r s hrs b) (c • v) = ((epsChar r b : ℤ) : ℂ) • (c • v) := by
  intro b; rw [map_smul, hv b, smul_comm]

/-- The multiplicity space `M_η(r, s) = {v ∈ S^η | ∀ b ∈ B, b · v = ε(b) v} ≅ Hom_B(ε, S^η)`. -/
noncomputable def M_space {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    Submodule ℂ (SpechtModule η) where
  carrier := {v | ∀ b : GroupB r,
    spechtRep η (embedB r s hrs b) v = ((epsChar r b : ℤ) : ℂ) • v}
  add_mem' := M_space_add_mem η r s hrs
  zero_mem' := M_space_zero_mem η r s hrs
  smul_mem' := M_space_smul_mem η r s hrs

lemma wAction_mem {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n)
    (w : GroupW r s) (v : M_space η r s hrs) :
    spechtRep η (embedW r s hrs w) v.1 ∈ M_space η r s hrs := by
  intro b
  have hconj : embedB r s hrs b * embedW r s hrs w =
      embedW r s hrs w * embedB r s hrs (conjB w⁻¹ b) := by
    have := embedW_conj_embedB r s hrs w⁻¹ b
    have h1 : embedW r s hrs w *
        (embedW r s hrs w⁻¹ * embedB r s hrs b * (embedW r s hrs w⁻¹)⁻¹) =
        embedW r s hrs w * embedB r s hrs (conjB w⁻¹ b) :=
      congrArg (embedW r s hrs w * ·) this
    rw [map_inv (embedW r s hrs), inv_inv] at h1
    simpa [mul_assoc] using h1
  have hact : spechtRep η (embedB r s hrs b) (spechtRep η (embedW r s hrs w) v.1) =
      spechtRep η (embedW r s hrs w) (spechtRep η (embedB r s hrs (conjB w⁻¹ b)) v.1) := by
    rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
  rw [hact, v.2 (conjB w⁻¹ b), map_smul, epsChar_conjB]

lemma wAction_map_add {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n)
    (w : GroupW r s) (u v : M_space η r s hrs) :
    (⟨spechtRep η (embedW r s hrs w) (u + v).1, wAction_mem η r s hrs w (u + v)⟩ : M_space η r s hrs) =
    ⟨spechtRep η (embedW r s hrs w) u.1, wAction_mem η r s hrs w u⟩ +
    ⟨spechtRep η (embedW r s hrs w) v.1, wAction_mem η r s hrs w v⟩ :=
  Subtype.ext (map_add _ _ _)

lemma wAction_map_smul {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n)
    (w : GroupW r s) (c : ℂ) (v : M_space η r s hrs) :
    (⟨spechtRep η (embedW r s hrs w) (c • v).1, wAction_mem η r s hrs w (c • v)⟩ : M_space η r s hrs) =
    c • ⟨spechtRep η (embedW r s hrs w) v.1, wAction_mem η r s hrs w v⟩ :=
  Subtype.ext (map_smul _ _ _)

noncomputable def wActionLin {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n)
    (w : GroupW r s) : Module.End ℂ (M_space η r s hrs) where
  toFun v := ⟨spechtRep η (embedW r s hrs w) v.1, wAction_mem η r s hrs w v⟩
  map_add' := wAction_map_add η r s hrs w
  map_smul' := wAction_map_smul η r s hrs w

lemma wAction_map_one {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    wActionLin η r s hrs 1 = 1 := by
  ext v : 1
  simp only [wActionLin, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_apply_eq_self]

lemma wAction_map_mul {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n)
    (w₁ w₂ : GroupW r s) :
    wActionLin η r s hrs (w₁ * w₂) = wActionLin η r s hrs w₁ * wActionLin η r s hrs w₂ := by
  ext v : 1
  apply Subtype.ext
  change spechtRep η (embedW r s hrs (w₁ * w₂)) v.1 =
    spechtRep η (embedW r s hrs w₁) (spechtRep η (embedW r s hrs w₂) v.1)
  rw [map_mul, map_mul, mul_apply_eq_comp]

/-- The `W = S_r × S_s` representation on `M_η(r, s)`. -/
noncomputable def wAction {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    Representation ℂ (GroupW r s) (M_space η r s hrs) where
  toFun := wActionLin η r s hrs
  map_one' := wAction_map_one η r s hrs
  map_mul' := wAction_map_mul η r s hrs

/-- Tensor product of two complex representations of a group `G`. -/
noncomputable def tensorRep {G V₁ V₂ : Type*} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) :
    Representation ℂ G (V₁ ⊗[ℂ] V₂) where
  toFun g := TensorProduct.map (ρ₁ g) (ρ₂ g)
  map_one' := by simp [TensorProduct.map_one]
  map_mul' g₁ g₂ := by
    ext v₁ v₂
    simp [map_mul]

/-- `G`-invariant subspace `U^G` of a complex representation `ρ : G → End(U)`. -/
noncomputable def RepInvariants {G U : Type*} [Group G] [AddCommMonoid U] [Module ℂ U]
    (ρ : Representation ℂ G U) : Submodule ℂ U where
  carrier := {u | ∀ g : G, ρ g u = u}
  add_mem' {u v} hu hv g := by rw [map_add, hu g, hv g]
  zero_mem' g := by simp
  smul_mem' c {u} hu g := by rw [map_smul, hu g]

/-- The `W = S_r × S_s` representation on the triple tensor product
`M_μ(r, s) ⊗ M_μ(r, s) ⊗ M_τ(r, s)`. -/
noncomputable def TripleRep {n : ℕ} (μ τ : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    Representation ℂ (GroupW r s)
      ((M_space μ r s hrs ⊗[ℂ] M_space μ r s hrs) ⊗[ℂ] M_space τ r s hrs) :=
  tensorRep (tensorRep (wAction μ r s hrs) (wAction μ r s hrs)) (wAction τ r s hrs)

/-- The `W`-invariant subspace `(M_μ(r, s) ⊗ M_μ(r, s) ⊗ M_τ(r, s))^W`. -/
noncomputable def TripleWInv {n : ℕ} (μ τ : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    Submodule ℂ ((M_space μ r s hrs ⊗[ℂ] M_space μ r s hrs) ⊗[ℂ] M_space τ r s hrs) :=
  RepInvariants (TripleRep μ τ r s hrs)

/-- Ambient `n`-dimensional vector space `F^n`. -/
abbrev Vec (F : Type*) (n : ℕ) := Fin n → F

/-- The finite general linear group `GL_n(F)` as linear automorphisms of `F^n`. -/
abbrev GLn (F : Type*) [Field F] (n : ℕ) := Vec F n ≃ₗ[F] Vec F n

noncomputable instance instFintypeGLn (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (GLn F n) :=
  Fintype.ofInjective (fun g : GLn F n => (g : Vec F n → Vec F n)) DFunLike.coe_injective

noncomputable instance instFintypeSubmoduleVec (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (Submodule F (Vec F n)) :=
  Fintype.ofInjective (fun U : Submodule F (Vec F n) => (U : Set (Vec F n)))
    SetLike.coe_injective

/-- Standard inner product of complex-valued functions on a finite group `G`. -/
noncomputable def charInner {G : Type*} [Group G] [Fintype G] (χ ψ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, χ g * star (ψ g)

/-- A flag of type `lam ⊢ n` in `F^n`: a monotone chain `0 = V_0 ⊆ V_1 ⊆ ⋯ ⊆ V_n = F^n`
with `dim V_k = ∑_{i < k} lam_i`. -/
@[ext]
structure FlagOfType (F : Type*) [Field F] (n : ℕ) (lam : Part n) where
  step : Fin (n + 1) → Submodule F (Vec F n)
  mono : Monotone step
  dim_eq : ∀ k : Fin (n + 1), Module.finrank F (step k) = ∑ i ∈ Finset.range k.1, lam.rowLen i

lemma flagOfType_injective {F : Type*} [Field F] {n : ℕ} {lam : Part n} :
    Function.Injective (fun fl : FlagOfType F n lam => fl.step) :=
  fun f₁ => FlagOfType.casesOn f₁ fun s₁ m₁ d₁ f₂ =>
    FlagOfType.casesOn f₂ fun s₂ m₂ d₂ (h : s₁ = s₂) =>
      Eq.ndrec (motive := fun s => ∀ m d, FlagOfType.mk s₁ m₁ d₁ = FlagOfType.mk s m d)
        (fun _ _ => rfl) h m₂ d₂

noncomputable instance instFintypeFlagOfType (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (lam : Part n) : Fintype (FlagOfType F n lam) :=
  Fintype.ofInjective (fun fl : FlagOfType F n lam => fl.step) flagOfType_injective

/-- Left action of `GL_n(F)` on `FlagOfType F n lam`. -/
def flagAct {F : Type*} [Field F] {n : ℕ} {lam : Part n}
    (g : GLn F n) (fl : FlagOfType F n lam) : FlagOfType F n lam where
  step k := (fl.step k).map g.toLinearMap
  mono _ _ h := Submodule.map_mono (fl.mono h)
  dim_eq k := by rw [LinearEquiv.finrank_map_eq, fl.dim_eq k]

/-- Parabolic permutation character `π_lam = Ind_{P_lam}^G(1)` counted via fixed flags of type `lam`. -/
noncomputable def permCharFlag (F : Type*) [Field F] [Fintype F] (n : ℕ) (lam : Part n)
    (g : GLn F n) : ℂ :=
  ((Finset.univ.filter (fun fl : FlagOfType F n lam => flagAct g fl = fl)).card : ℂ)

/-- A partial flag of dimension set `S ⊆ {1, …, n - 1}` (0-indexed via `Fin (n - 1)`). -/
@[ext]
structure PartialFlag (F : Type*) [Field F] (n : ℕ) (S : Finset (Fin (n - 1))) where
  sub : S → Submodule F (Vec F n)
  mono : ∀ a b : S, a.1 ≤ b.1 → sub a ≤ sub b
  dim_eq : ∀ a : S, Module.finrank F (sub a) = a.1.1 + 1

lemma partialFlag_injective {F : Type*} [Field F] {n : ℕ} {S : Finset (Fin (n - 1))} :
    Function.Injective (fun fl : PartialFlag F n S => fl.sub) :=
  fun f₁ => PartialFlag.casesOn f₁ fun s₁ m₁ d₁ f₂ =>
    PartialFlag.casesOn f₂ fun s₂ m₂ d₂ (h : s₁ = s₂) =>
      Eq.ndrec (motive := fun s => ∀ m d, PartialFlag.mk s₁ m₁ d₁ = PartialFlag.mk s m d)
        (fun _ _ => rfl) h m₂ d₂

noncomputable instance instFintypePartialFlag (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (S : Finset (Fin (n - 1))) : Fintype (PartialFlag F n S) :=
  Fintype.ofInjective (fun fl : PartialFlag F n S => fl.sub) partialFlag_injective

/-- Left action of `GL_n(F)` on `PartialFlag F n S`. -/
def partialFlagAct {F : Type*} [Field F] {n : ℕ} {S : Finset (Fin (n - 1))}
    (g : GLn F n) (fl : PartialFlag F n S) : PartialFlag F n S where
  sub a := (fl.sub a).map g.toLinearMap
  mono a b h := Submodule.map_mono (fl.mono a b h)
  dim_eq a := by rw [LinearEquiv.finrank_map_eq, fl.dim_eq a]

/-- Parabolic permutation character `π_S = Ind_{P_S}^G(1)` for standard parabolic `P_S`. -/
noncomputable def permCharPartial (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (S : Finset (Fin (n - 1))) (g : GLn F n) : ℂ :=
  ((Finset.univ.filter (fun fl : PartialFlag F n S => partialFlagAct g fl = fl)).card : ℂ)

/-- The Steinberg character `St_G = ∑_{S ⊆ {1,…,n-1}} (-1)^{n - 1 - |S|} π_S`
(Digne-Michel Definition 9.1). -/
noncomputable def steinbergChar (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (g : GLn F n) : ℂ :=
  ∑ S : Finset (Fin (n - 1)),
    (-1 : ℂ) ^ ((n - 1) - S.card) * permCharPartial F n S g

/-- A unipotent character system for `GL_n(F)` packaging Green-Macdonald's Young rule
and Letellier-Nam Theorem 2.10 for the `(D_4)^r × (A_1)^s` root multiset. -/
structure UnipotentSystem (F : Type*) [Field F] [Fintype F] (n : ℕ) where
  /-- Unipotent irreducible characters `U^μ` of `GL_n(F)` indexed by `μ ⊢ n`. -/
  U : Part n → GLn F n → ℂ
  /-- Green-Macdonald Young rule: `π_lam = ∑_ρ K_{ρ, lam} U^ρ`. -/
  young_rule : ∀ (lam : Part n) (g : GLn F n),
    permCharFlag F n lam g = ∑ ρ : Part n, (Part.kostka ρ lam : ℂ) * U ρ g
  /-- The Steinberg character is `U^{(1^n)}`. -/
  steinberg_eq : U (Part.colPart n) = steinbergChar F n
  /-- Letellier-Nam Theorem 2.10 for the `(D_4)^r × (A_1)^s` root multiset. -/
  letellier_nam_thm_2_10 :
    ∀ {r s : ℕ} (hrs : 2 * r + s = n) (μ τ : Part n),
      Nontrivial (TripleWInv μ τ r s hrs) →
      0 < (charInner (fun g => U μ g * U μ g) (U τ)).re

end ClassicalDefs

end LetellierNam

open LetellierNam

/-- Unconditional root-multiplicity positivity criterion: for every `μ, τ ⊢ n` with
`μ₁ ≤ ⌈n/2⌉`, setting `r = τ.evenPairCount` and `s = τ.oddColCount` satisfies `2r + s = n`
and makes `(M_μ(r, s) ⊗ M_μ(r, s) ⊗ M_τ(r, s))^W` nontrivial. -/
theorem letellier_nam_root_criterion {n : ℕ} (μ τ : Part n) (hμ : μ.firstRow ≤ ceilHalf n) :
    ∃ hrs : 2 * τ.evenPairCount + τ.oddColCount = n,
      Nontrivial (TripleWInv μ τ τ.evenPairCount τ.oddColCount hrs) := by
  sorry

/-- Unconditional parabolic Steinberg vanishing: for every finite field `F` and partitions
`lam, ν ⊢ n` with `lam₁ + ν₁ ≥ n + 2`, `⟨π_lam · π_ν, St_G⟩_G = 0`. -/
theorem letellier_nam_parabolic_steinberg_vanishing {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (lam ν : Part n) (hsum : n + 2 ≤ lam.firstRow + ν.firstRow) :
    charInner (fun g => permCharFlag F n lam g * permCharFlag F n ν g)
      (steinbergChar F n) = 0 := by
  sorry

/-- Steinberg vanishing for unipotent tensor squares: if `μ₁ > ⌈n/2⌉`, then
`⟨U^μ ⊗ U^μ, St_G⟩_G = 0`. -/
theorem letellier_nam_steinberg_vanishing {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (sys : UnipotentSystem F n) (μ : Part n) (hμ : ceilHalf n < μ.firstRow) :
    charInner (fun g => sys.U μ g * sys.U μ g) (sys.U (Part.colPart n)) = 0 := by
  sorry

/-- Letellier-Nam Conjectures 1.2 and 4.1: for every finite field `F`, `n`, unipotent character
system `sys`, and `μ ⊢ n`, `U^μ ⊗ U^μ` contains every unipotent character if and only if
`μ₁ ≤ ⌈n/2⌉`. -/
theorem letellier_nam_conjectures_1_2_and_4_1 {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (sys : UnipotentSystem F n) (μ : Part n) :
    μ.firstRow ≤ ceilHalf n ↔
      ∀ τ : Part n, 0 < (charInner (fun g => sys.U μ g * sys.U μ g) (sys.U τ)).re := by
  sorry

/-- Unconditional non-vacuity witness: every finite field `F` admits an explicit
`UnipotentSystem F 2`. -/
theorem letellier_nam_unipotent_system_nonempty_two (F : Type*) [Field F] [Fintype F] :
    Nonempty (UnipotentSystem F 2) := by
  sorry
