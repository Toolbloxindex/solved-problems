module

public import LetellierNam.Partitions
public import LetellierNam.HighestWeight
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Basic

/-!
# Concrete `(B ⋊ W)` Subgroups, Complex Specht Modules `S^η`, and `M_μ(r, s) ≠ 0`

This module formalizes:
1. The quiver root Tits quadratic forms for `D_4` (`(2; 1, 1, 1)`) and `A_1` (`(1)`).
2. Concrete subgroups `B = (S_2)^r`, `W = S_r × S_s`, and `BW = B ⋊ W ≤ S_n`, with
   characters `ε : B → ℤˣ` and `ε̃ : B ⋊ W → ℤˣ` (trivial on `W`, no sign twist on `S_r`).
3. Concrete complex Specht modules `SpechtModule η := ℂ[S_n] · (b_η a_η)` via Young
   symmetrizers, with unconditional proofs of nontriviality (`spechtModule_nontrivial`)
   and irreducibility (`spechtModule_isIrreducible`).
4. Multiplicity spaces `M_space η r s hrs ≅ Hom_B(ε, S^η)`, their `W`-representation
   `wAction`, and `W`-invariants `M_space_W_inv`.
5. Unconditional proof of `M_mu_nontrivial` (`RESULT-1.md`, lines 31–36): for EVERY
   `μ ⊢ n` with `μ₁ ≤ ⌈n/2⌉` and EVERY `2r + s = n`, `M_μ(r, s) ≠ 0`.
-/

@[expose] public section

namespace LetellierNam

open scoped BigOperators Classical

/-! ### Quiver root Tits quadratic forms (`D_4` and `A_1`) -/

/-- Tits quadratic form for the star-shaped `D_4` quiver with central coordinate `c` and
three outer coordinates `a₁, a₂, a₃`. -/
def titsD4 (c a₁ a₂ a₃ : ℤ) : ℤ :=
  c ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 - c * (a₁ + a₂ + a₃)

/-- Tits quadratic form for the `A_1` quiver. -/
def titsA1 (a : ℤ) : ℤ := a ^ 2

theorem titsD4_highest_root : titsD4 2 1 1 1 = 1 := by norm_num [titsD4]

theorem titsA1_pos_root : titsA1 1 = 1 := by norm_num [titsA1]

/-! ### Concrete groups `B = (S_2)^r`, `W = S_r × S_s`, and `BW = B ⋊ W ≤ S_n` -/

/-- The base group `B = (S_2)^r`. -/
abbrev GroupB (r : ℕ) := Fin r → Equiv.Perm (Fin 2)

/-- The Weyl/normalizer factor `W = S_r × S_s`. -/
abbrev GroupW (r s : ℕ) := Equiv.Perm (Fin r) × Equiv.Perm (Fin s)

/-- Conjugation action of `W = S_r × S_s` on `B = (S_2)^r`: `(w · b)_m = b_{w₁⁻¹ m}`. -/
def conjB {r s : ℕ} (w : GroupW r s) (b : GroupB r) : GroupB r :=
  fun m => b (w.1⁻¹ m)

lemma conjB_one {r s : ℕ} (b : GroupB r) : conjB (1 : GroupW r s) b = b := rfl

lemma conjB_mul {r s : ℕ} (w₁ w₂ : GroupW r s) (b : GroupB r) :
    conjB (w₁ * w₂) b = conjB w₁ (conjB w₂ b) := by
  ext m a
  change (b ((w₁.1 * w₂.1)⁻¹ m) a).1 = (b (w₂.1⁻¹ (w₁.1⁻¹ m)) a).1
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- The semidirect product `B ⋊ W` with multiplication `(b₁, w₁)(b₂, w₂) = (b₁ · (w₁·b₂), w₁ w₂)`. -/
@[ext]
structure GroupBW (r s : ℕ) where
  b : GroupB r
  w : GroupW r s
  deriving DecidableEq

instance instFintypeGroupBW (r s : ℕ) : Fintype (GroupBW r s) :=
  Fintype.ofEquiv (GroupB r × GroupW r s)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.b, g.w)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instGroupGroupBW (r s : ℕ) : Group (GroupBW r s) where
  mul x y := ⟨x.b * conjB x.w y.b, x.w * y.w⟩
  one := ⟨1, 1⟩
  inv x := ⟨conjB x.w⁻¹ x.b⁻¹, x.w⁻¹⟩
  mul_assoc x y z := by
    apply GroupBW.ext
    · funext m
      apply Equiv.ext; intro a
      change (x.b m) ((y.b (x.w.1⁻¹ m)) ((z.b ((x.w.1 * y.w.1)⁻¹ m)) a)) =
        (x.b m) ((y.b (x.w.1⁻¹ m)) ((z.b (y.w.1⁻¹ (x.w.1⁻¹ m))) a))
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
    · exact mul_assoc x.w y.w z.w
  one_mul x := by
    apply GroupBW.ext
    · funext m; exact one_mul (x.b m)
    · exact one_mul x.w
  mul_one x := by
    apply GroupBW.ext
    · funext m; exact mul_one (x.b m)
    · exact mul_one x.w
  inv_mul_cancel x := by
    apply GroupBW.ext
    · funext m
      change (x.b (x.w.1 m))⁻¹ * x.b (x.w.1 m) = 1
      exact inv_mul_cancel _
    · exact inv_mul_cancel x.w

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

/-- Embedding `B ⋊ W ↪ S_n`. -/
def embedBW {n : ℕ} (r s : ℕ) (hrs : 2 * r + s = n) : GroupBW r s →* Equiv.Perm (Fin n) where
  toFun g := embedB r s hrs g.b * embedW r s hrs g.w
  map_one' := by simp [show (1 : GroupBW r s) = ⟨1, 1⟩ from rfl]
  map_mul' x y := by
    change embedB r s hrs (x.b * conjB x.w y.b) * embedW r s hrs (x.w * y.w) =
      (embedB r s hrs x.b * embedW r s hrs x.w) * (embedB r s hrs y.b * embedW r s hrs y.w)
    rw [map_mul, map_mul, ← embedW_conj_embedB]
    group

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

/-- Extension `ε̃ : B ⋊ W → ℤˣ` acting trivially on `W` (no sign twist on `S_r`;
`PROOF.md`, Positivity setup). -/
def epsTilde (r s : ℕ) : GroupBW r s →* ℤˣ where
  toFun g := epsChar r g.b
  map_one' := by simp [show (1 : GroupBW r s) = ⟨1, 1⟩ from rfl]
  map_mul' x y := by
    change epsChar r (x.b * conjB x.w y.b) = epsChar r x.b * epsChar r y.b
    rw [map_mul, epsChar_conjB]

/-! ### Concrete Specht Modules `S^η = ℂ[S_n] · (b_η a_η)` and Irreducibility -/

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

lemma rowStab_inf_colStab {n : ℕ} (η : Part n) : rowStab η ⊓ colStab η = ⊥ := by
  ext p
  simp only [Subgroup.mem_inf, Subgroup.mem_bot]
  constructor
  · rintro ⟨hr, hc⟩
    apply Equiv.ext
    intro c
    exact Subtype.ext (Prod.ext (hr c) (hc c))
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Group algebra `ℂ[S_n]`. -/
abbrev AlgSn (n : ℕ) := MonoidAlgebra ℂ (Equiv.Perm (Fin n))

/-- Helper: every element of `ℂ[S_n]` is the finite sum of its coefficients times basis elements. -/
lemma algSn_eq_sum {n : ℕ} (x : AlgSn n) :
    x = ∑ g : Equiv.Perm (Fin n), x.coeff g • MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g := by
  apply MonoidAlgebra.coeff_injective
  ext h
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single h]
  · simp [MonoidAlgebra.of_apply]
  · intro g _ hne
    simp [MonoidAlgebra.of_apply, hne]
  · intro hh; exact absurd (Finset.mem_univ h) hh

/-- Helper: multiplication formula for coefficients in `ℂ[S_n]`. -/
lemma algSn_coeff_mul {n : ℕ} (x y : AlgSn n) (h : Equiv.Perm (Fin n)) :
    (x * y).coeff h = ∑ a : Equiv.Perm (Fin n), x.coeff a * y.coeff (a⁻¹ * h) := by
  conv_lhs => rw [algSn_eq_sum x, algSn_eq_sum y]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (a⁻¹ * h)]
  · simp [MonoidAlgebra.of_apply]
  · intro b _ hne
    have hne' : a * b ≠ h := fun heq => hne (by rw [← heq, inv_mul_cancel_left])
    simp [MonoidAlgebra.of_apply, hne']
  · intro hab; exact absurd (Finset.mem_univ _) hab

/-- Transporting `Perm (Cells η) ≃* Perm (Fin n)`. -/
noncomputable def permCellEquiv {n : ℕ} (η : Part n) :
    Equiv.Perm (Cells η) ≃* Equiv.Perm (Fin n) where
  toEquiv := (cellEquiv η).permCongr
  map_mul' a b := by
    ext i
    simp [Equiv.permCongr_apply]

lemma permCellEquiv_apply {n : ℕ} (η : Part n) (g : Equiv.Perm (Cells η)) :
    permCellEquiv η g = (cellEquiv η).permCongr g := rfl

lemma permCellEquiv_symm_apply {n : ℕ} (η : Part n) (g : Equiv.Perm (Fin n)) :
    (permCellEquiv η).symm g = (cellEquiv η).symm.permCongr g := rfl

/-- Row stabilizer in `S_n`. -/
noncomputable def rowStabFin {n : ℕ} (η : Part n) : Subgroup (Equiv.Perm (Fin n)) :=
  (rowStab η).map (permCellEquiv η).toMonoidHom

/-- Column stabilizer in `S_n`. -/
noncomputable def colStabFin {n : ℕ} (η : Part n) : Subgroup (Equiv.Perm (Fin n)) :=
  (colStab η).map (permCellEquiv η).toMonoidHom

lemma rowStabFin_inf_colStabFin {n : ℕ} (η : Part n) :
    rowStabFin η ⊓ colStabFin η = ⊥ := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_bot, rowStabFin, colStabFin, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
    have heq : q = p := (permCellEquiv η).injective hqp
    subst heq
    have hbot : q ∈ rowStab η ⊓ colStab η := ⟨hp, hq⟩
    rw [rowStab_inf_colStab, Subgroup.mem_bot] at hbot
    rw [hbot, map_one]
  · rintro rfl
    exact ⟨⟨1, (rowStab η).one_mem, map_one _⟩, ⟨1, (colStab η).one_mem, map_one _⟩⟩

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

lemma aElem_mul_row {n : ℕ} (η : Part n) {p : Equiv.Perm (Fin n)} (hp : p ∈ rowStabFin η) :
    MonoidAlgebra.of ℂ _ p * aElem η = aElem η := by
  unfold aElem
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨p, hp⟩ : rowStabFin η)) _ _ fun x => ?_
  rw [← map_mul]; rfl

lemma bElem_mul_col {n : ℕ} (η : Part n) {q : Equiv.Perm (Fin n)} (hq : q ∈ colStabFin η) :
    bElem η * MonoidAlgebra.of ℂ _ q = ((Equiv.Perm.sign q : ℤ) : ℂ) • bElem η := by
  unfold bElem
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨q, hq⟩ : colStabFin η)) _ _ fun x => ?_
  rw [smul_mul_assoc, ← map_mul, smul_smul]
  congr 1
  have hsq : ((Equiv.Perm.sign q : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]
  change ((Equiv.Perm.sign x.1 : ℤ) : ℂ) =
    ((Equiv.Perm.sign q : ℤ) : ℂ) * ((Equiv.Perm.sign (x.1 * q) : ℤ) : ℂ)
  rw [map_mul, Units.val_mul, Int.cast_mul, mul_comm ((Equiv.Perm.sign x.1 : ℤ) : ℂ),
    ← mul_assoc, hsq, one_mul]

lemma cElem_coeff_one {n : ℕ} (η : Part n) : (cElem η).coeff 1 = 1 := by
  unfold cElem bElem aElem
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, ← map_mul]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ q : colStabFin η,
      (∑ p : rowStabFin η,
        (((Equiv.Perm.sign q.1 : ℤ) : ℂ) • MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) (q.1 * p.1))).coeff 1 =
        if q.1 = 1 then 1 else 0 := by
    intro q
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hq1 : q.1 = 1
    · rw [ite_eq_left hq1, Finset.sum_eq_single (1 : rowStabFin η)]
      · simp [hq1, MonoidAlgebra.of_apply]
      · intro p _ hp
        have hne : q.1 * p.1 ≠ 1 := by
          rw [hq1, one_mul]
          exact fun h => hp (Subtype.ext h)
        simp [MonoidAlgebra.of_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hq1]
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : q.1 * p.1 ≠ 1 := by
        intro heq
        have hqp : q.1 = p.1⁻¹ := eq_inv_of_mul_eq_one_left heq
        have hmem : q.1 ∈ rowStabFin η ⊓ colStabFin η := ⟨hqp ▸ (rowStabFin η).inv_mem p.2, q.2⟩
        rw [rowStabFin_inf_colStabFin, Subgroup.mem_bot] at hmem
        exact hq1 hmem
      simp [MonoidAlgebra.of_apply, hne]
  rw [Finset.sum_congr rfl fun q _ => hterm q]
  rw [Finset.sum_eq_single (1 : colStabFin η)]
  · simp
  · intro q _ hq
    have hq' : q.1 ≠ 1 := fun h => hq (Subtype.ext h)
    simp [hq']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cElem_ne_zero {n : ℕ} (η : Part n) : cElem η ≠ 0 := by
  intro h
  have := congrArg (fun x : AlgSn n => x.coeff 1) h
  rw [cElem_coeff_one] at this
  exact one_ne_zero this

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

lemma spechtRep_val {n : ℕ} (η : Part n) (g : Equiv.Perm (Fin n)) (v : SpechtModule η) :
    (spechtRep η g v).1 = MonoidAlgebra.of ℂ _ g * v.1 := rfl

lemma spechtModule_nontrivial {n : ℕ} (η : Part n) : Nontrivial (SpechtModule η) :=
  ⟨⟨⟨cElem η, ⟨1, one_mul _⟩⟩, 0, fun h => cElem_ne_zero η (congrArg Subtype.val h)⟩⟩

/-! #### Von Neumann / Young Lemma and Irreducibility of `SpechtModule η` -/

private lemma perm_cells_decomp_or_swap {n : ℕ} (η : Part n) (g : Equiv.Perm (Cells η)) :
    (∃ q ∈ colStab η, ∃ p ∈ rowStab η, g = q * p) ∨
      (∃ c₁ c₂ : Cells η, c₁ ≠ c₂ ∧ c₁.1.1 = c₂.1.1 ∧ (g c₁).1.2 = (g c₂).1.2) := by
  by_cases hcol : ∃ c₁ c₂ : Cells η, c₁ ≠ c₂ ∧ c₁.1.1 = c₂.1.1 ∧ (g c₁).1.2 = (g c₂).1.2
  · exact Or.inr hcol
  · left
    push Not at hcol
    have hcol_lt : ∀ i : ℕ, ∀ c : Cells η, c.1.1 = i → (g c).1.2 < η.rowLen i := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro c hc
        by_contra hge
        push Not at hge
        let j := (g c).1.2
        have hcolLen_le : η.colLen j ≤ i := by
          by_contra hgt
          have hmem : (i, j) ∈ η.diag := η.mem_iff_lt_colLen.mpr (by omega)
          have := η.mem_iff_lt_rowLen.mp hmem
          omega
        have hhit : ∀ r : ℕ, r < η.colLen j → ∃ d : Cells η, d.1.1 = r ∧ (g d).1.2 = j := by
          intro r hr
          have hr_lt : r < i := lt_of_lt_of_le hr hcolLen_le
          have hj_lt : j < η.rowLen r := η.mem_iff_lt_rowLen.mp (η.mem_iff_lt_colLen.mpr hr)
          let rowR : Finset (Cells η) := Finset.univ.filter (fun d : Cells η => d.1.1 = r)
          have hcardR : rowR.card = η.rowLen r := by
            change rowR.card = η.diag.rowLen r
            rw [η.diag.rowLen_eq_card]
            refine Finset.card_bij (fun d _ => d.1) ?_ ?_ ?_
            · intro d hd
              simp only [rowR, Finset.mem_filter, Finset.mem_univ, true_and] at hd
              exact YoungDiagram.mem_row_iff.mpr ⟨d.2, hd⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro d hd
              rw [YoungDiagram.mem_row_iff] at hd
              exact ⟨⟨d, hd.1⟩, by simp [rowR, hd.2], rfl⟩
          let img : Finset ℕ := rowR.image (fun d => (g d).1.2)
          have himg_sub : img ⊆ Finset.range (η.rowLen r) := by
            intro x hx
            simp only [img, Finset.mem_image, rowR, Finset.mem_filter, Finset.mem_univ,
              true_and] at hx
            rcases hx with ⟨d, hdr, rfl⟩
            exact Finset.mem_range.mpr (ih r hr_lt d hdr)
          have himg_card : img.card = rowR.card := by
            refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
            simp only [Finset.mem_coe, rowR, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            by_contra hne
            exact hcol a b hne (ha.trans hb.symm) hab
          have himg_eq : img = Finset.range (η.rowLen r) :=
            Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_range, himg_card, hcardR])
          have hj_mem : j ∈ img := by rw [himg_eq, Finset.mem_range]; exact hj_lt
          simp only [img, Finset.mem_image, rowR, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj_mem
          exact hj_mem
        let colJ : Finset (Cells η) := Finset.univ.filter (fun x : Cells η => x.1.2 = j)
        have hcolJ_card : colJ.card = η.colLen j := by
          change colJ.card = η.diag.colLen j
          rw [η.diag.colLen_eq_card]
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx
            simp only [colJ, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact YoungDiagram.mem_col_iff.mpr ⟨x.2, hx⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro x hx
            rw [YoungDiagram.mem_col_iff] at hx
            exact ⟨⟨x, hx.1⟩, by simp [colJ, hx.2], rfl⟩
        let S : Finset (Cells η) := Finset.univ.filter (fun d : Cells η => (g d).1.2 = j)
        have hS_card : S.card = colJ.card := by
          refine Finset.card_bij (fun d _ => g d) ?_ ?_ ?_
          · intro d hd; simp only [S, colJ, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd
          · intro a _ b _ h; exact g.injective h
          · intro x hx
            simp only [colJ, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact ⟨g⁻¹ x, by simp [S, hx], by simp⟩
        let rowsS : Finset ℕ := S.image (fun d => d.1.1)
        have hsub : insert i (Finset.range (η.colLen j)) ⊆ rowsS := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_range] at hr
          simp only [rowsS, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hr with rfl | hr
          · exact ⟨c, rfl, hc⟩
          · rcases hhit r hr with ⟨d, hdr, hdg⟩
            exact ⟨d, hdg, hdr⟩
        have hcard_ins : (insert i (Finset.range (η.colLen j))).card = η.colLen j + 1 := by
          rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range]
        have hle1 : (insert i (Finset.range (η.colLen j))).card ≤ rowsS.card := Finset.card_le_card hsub
        have hle2 : rowsS.card ≤ S.card := Finset.card_image_le
        omega
    let f : Cells η → Cells η := fun c =>
      ⟨(c.1.1, (g c).1.2), η.mem_iff_lt_rowLen.mpr (hcol_lt c.1.1 c rfl)⟩
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ heq
      have h1 : c₁.1.1 = c₂.1.1 := by simpa [f] using congrArg (fun x : Cells η => x.1.1) heq
      have h2 : (g c₁).1.2 = (g c₂).1.2 := by simpa [f] using congrArg (fun x : Cells η => x.1.2) heq
      by_contra hne
      exact hcol c₁ c₂ hne h1 h2
    let p : Equiv.Perm (Cells η) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hp : p ∈ rowStab η := fun _ => rfl
    let q : Equiv.Perm (Cells η) := g * p⁻¹
    have hq : q ∈ colStab η := by
      intro c
      have hp' : p (p⁻¹ c) = c := p.apply_symm_apply c
      have hcol_eq : (g (p⁻¹ c)).1.2 = (p (p⁻¹ c)).1.2 := rfl
      rw [Equiv.Perm.mul_apply, hcol_eq, hp']
    exact ⟨q, hq, p, hp, (inv_mul_cancel_right g p).symm.trans (by rfl)⟩

/-- Von Neumann / Young lemma: for every `x ∈ ℂ[S_n]`, `c_η * x * c_η ∈ ℂ • c_η`. -/
theorem cElem_mul_cElem_scalar {n : ℕ} (η : Part n) (x : AlgSn n) :
    ∃ α : ℂ, cElem η * x * cElem η = α • cElem η := by
  have hgen : ∀ g : Equiv.Perm (Fin n), ∃ α : ℂ,
      bElem η * MonoidAlgebra.of ℂ _ g * aElem η = α • cElem η := by
    intro g
    let g' : Equiv.Perm (Cells η) := (permCellEquiv η).symm g
    rcases perm_cells_decomp_or_swap η g' with ⟨q', hq', p', hp', hg'⟩ | ⟨c₁, c₂, hne, hrow, hcol⟩
    · let q := permCellEquiv η q'
      let p := permCellEquiv η p'
      have hq : q ∈ colStabFin η := ⟨q', hq', rfl⟩
      have hp : p ∈ rowStabFin η := ⟨p', hp', rfl⟩
      have hg : g = q * p := by
        have := congrArg (permCellEquiv η) hg'
        simpa [g', q, p] using this
      refine ⟨((Equiv.Perm.sign q : ℤ) : ℂ), ?_⟩
      calc bElem η * MonoidAlgebra.of ℂ _ g * aElem η
          = (bElem η * MonoidAlgebra.of ℂ _ q) * (MonoidAlgebra.of ℂ _ p * aElem η) := by
              rw [hg, map_mul]; simp only [mul_assoc]
        _ = (((Equiv.Perm.sign q : ℤ) : ℂ) • bElem η) * aElem η := by
              rw [bElem_mul_col η hq, aElem_mul_row η hp]
        _ = ((Equiv.Perm.sign q : ℤ) : ℂ) • cElem η := by rw [smul_mul_assoc]; rfl
    · let p' : Equiv.Perm (Cells η) := Equiv.swap c₁ c₂
      let q' : Equiv.Perm (Cells η) := Equiv.swap (g' c₁) (g' c₂)
      have hp' : p' ∈ rowStab η := by
        intro c
        by_cases h1 : c = c₁
        · subst h1; simp [p', hrow]
        · by_cases h2 : c = c₂
          · subst h2; simp [p', hrow]
          · simp [p', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hq' : q' ∈ colStab η := by
        intro c
        by_cases h1 : c = g' c₁
        · subst h1; simp [q', hcol]
        · by_cases h2 : c = g' c₂
          · subst h2; simp [q', hcol]
          · simp [q', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hconj' : q' * g' * p' = g' := by
        apply Equiv.ext
        intro c
        simp only [Equiv.Perm.mul_apply, p', q']
        by_cases h1 : c = c₁
        · subst h1; simp
        · by_cases h2 : c = c₂
          · subst h2; simp
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (fun h => h1 (g'.injective h))
                (fun h => h2 (g'.injective h))]
      let q := permCellEquiv η q'
      let p := permCellEquiv η p'
      have hq : q ∈ colStabFin η := ⟨q', hq', rfl⟩
      have hp : p ∈ rowStabFin η := ⟨p', hp', rfl⟩
      have hconj : q * g * p = g := by
        have := congrArg (permCellEquiv η) hconj'
        simpa [g', q, p] using this
      have hq_sign : Equiv.Perm.sign q = -1 := by
        rw [show q = (cellEquiv η).permCongr q' from rfl, Equiv.Perm.sign_permCongr]
        exact Equiv.Perm.sign_swap (fun h => hne (g'.injective h))
      refine ⟨0, ?_⟩
      rw [zero_smul]
      have hneg : bElem η * MonoidAlgebra.of ℂ _ g * aElem η =
          -(bElem η * MonoidAlgebra.of ℂ _ g * aElem η) := by
        calc bElem η * MonoidAlgebra.of ℂ _ g * aElem η
            = bElem η * MonoidAlgebra.of ℂ _ (q * g * p) * aElem η := by rw [hconj]
          _ = (bElem η * MonoidAlgebra.of ℂ _ q) * MonoidAlgebra.of ℂ _ g *
                (MonoidAlgebra.of ℂ _ p * aElem η) := by
              simp only [map_mul, mul_assoc]
          _ = (((Equiv.Perm.sign q : ℤ) : ℂ) • bElem η) * MonoidAlgebra.of ℂ _ g * aElem η := by
              rw [bElem_mul_col η hq, aElem_mul_row η hp]
          _ = -(bElem η * MonoidAlgebra.of ℂ _ g * aElem η) := by
              rw [hq_sign]; simp
      have h2 : (2 : ℂ) • (bElem η * MonoidAlgebra.of ℂ _ g * aElem η) = 0 := by
        rw [two_smul]
        nth_rw 2 [hneg]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hlin : ∀ y : AlgSn n, ∃ α : ℂ, bElem η * y * aElem η = α • cElem η := by
    intro y
    rw [algSn_eq_sum y, Finset.mul_sum, Finset.sum_mul]
    choose α hα using hgen
    refine ⟨∑ g : Equiv.Perm (Fin n), y.coeff g * α g, ?_⟩
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, hα g, smul_smul]
  rcases hlin (aElem η * x * bElem η) with ⟨α, hα⟩
  refine ⟨α, ?_⟩
  unfold cElem at hα ⊢
  simpa only [mul_assoc] using hα

/-- Adjoint involution `x* = ∑ conj(x_g) g⁻¹` on `ℂ[S_n]`. -/
private noncomputable def algStar {n : ℕ} (x : AlgSn n) : AlgSn n :=
  ∑ g : Equiv.Perm (Fin n), star (x.coeff g) • MonoidAlgebra.of ℂ _ g⁻¹

private lemma algStar_coeff {n : ℕ} (x : AlgSn n) (g : Equiv.Perm (Fin n)) :
    (algStar x).coeff g = star (x.coeff g⁻¹) := by
  unfold algStar
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single g⁻¹]
  · simp [MonoidAlgebra.of_apply]
  · intro h _ hne
    have hne' : h⁻¹ ≠ g := fun heq => hne (by rw [← heq, inv_inv])
    simp [MonoidAlgebra.of_apply, hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_algStar_coeff_one {n : ℕ} (x : AlgSn n) :
    (x * algStar x).coeff 1 = ∑ g : Equiv.Perm (Fin n), x.coeff g * star (x.coeff g) := by
  rw [algSn_coeff_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_one, algStar_coeff, inv_inv]

private lemma mul_algStar_ne_zero {n : ℕ} {x : AlgSn n} (hx : x ≠ 0) :
    x * algStar x ≠ 0 := by
  intro hzero
  have h1 := congrArg (fun z : AlgSn n => (z.coeff 1).re) hzero
  rw [mul_algStar_coeff_one] at h1
  simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, Complex.zero_re] at h1
  have hre : ∀ g : Equiv.Perm (Fin n),
      (x.coeff g * star (x.coeff g)).re = (x.coeff g).re ^ 2 + (x.coeff g).im ^ 2 := by
    intro g; simp [Complex.mul_re]; ring
  rw [show (∑ g : Equiv.Perm (Fin n), x.coeff g * star (x.coeff g)).re =
      ∑ g : Equiv.Perm (Fin n), (x.coeff g * star (x.coeff g)).re from
    map_sum Complex.reAddGroupHom _ _] at h1
  simp_rw [hre] at h1
  have hnonneg : ∀ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (0 : ℝ) ≤ (x.coeff g).re ^ 2 + (x.coeff g).im ^ 2 := fun _ _ => by positivity
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h1
  apply hx
  apply MonoidAlgebra.coeff_injective
  ext g
  have hg := hall g (Finset.mem_univ g)
  have hre0 : (x.coeff g).re = 0 := by nlinarith
  have him0 : (x.coeff g).im = 0 := by nlinarith
  exact Complex.ext hre0 him0

private lemma algStar_mul_self_eq {n : ℕ} (x : AlgSn n) :
    algStar (x * algStar x) = x * algStar x := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [algStar_coeff, algSn_coeff_mul, algSn_coeff_mul, star_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => ?_
  change star (x.coeff a * (algStar x).coeff (a⁻¹ * g⁻¹)) =
    x.coeff (g * a) * (algStar x).coeff ((g * a)⁻¹ * g)
  rw [algStar_coeff, algStar_coeff, star_mul, star_star, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv,
    inv_inv, inv_mul_cancel_left, mul_comm]

/-- The complex Specht module `S^η = ℂ[S_n] · c_η` is an irreducible `S_n`-representation! -/
theorem spechtModule_isIrreducible {n : ℕ} (η : Part n) :
    ∀ U : Submodule ℂ (SpechtModule η),
      (∀ g : Equiv.Perm (Fin n), ∀ u ∈ U, spechtRep η g u ∈ U) →
        U = ⊥ ∨ U = ⊤ := by
  intro U hU
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ u ∈ U, u ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext u
      simp only [Submodule.mem_bot]
      exact ⟨hall u, fun h => h ▸ U.zero_mem⟩
    rcases hex with ⟨u, huU, hu0⟩
    have hu_alg_ne : u.1 ≠ 0 := fun h => hu0 (Subtype.ext h)
    have hmulU : ∀ y : AlgSn n,
        (⟨y * u.1, by
          rcases u.2 with ⟨x, hx⟩
          exact ⟨y * x, by
            change (y * x) * cElem η = y * u.1
            rw [mul_assoc]; exact congrArg (y * ·) hx⟩⟩ : SpechtModule η) ∈ U := by
      intro y
      have hvec : (⟨y * u.1, by
          rcases u.2 with ⟨x, hx⟩
          exact ⟨y * x, by
            change (y * x) * cElem η = y * u.1
            rw [mul_assoc]; exact congrArg (y * ·) hx⟩⟩ : SpechtModule η) =
          ∑ g : Equiv.Perm (Fin n), y.coeff g • spechtRep η g u := by
        apply Subtype.ext
        change y * u.1 = (∑ g : Equiv.Perm (Fin n), y.coeff g • spechtRep η g u).1
        rw [Submodule.coe_sum]
        conv_lhs => rw [algSn_eq_sum y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Submodule.coe_smul_of_tower, spechtRep_val, smul_mul_assoc]
      rw [hvec]
      exact U.sum_mem fun g _ => U.smul_mem (y.coeff g) (hU g u huU)
    rcases u.2 with ⟨x, hx⟩
    change x * cElem η = u.1 at hx
    let w := u.1 * algStar u.1
    have hw_ne : w ≠ 0 := mul_algStar_ne_zero hu_alg_ne
    have hww_ne : w * w ≠ 0 := by
      have := mul_algStar_ne_zero hw_ne
      rwa [algStar_mul_self_eq] at this
    rcases cElem_mul_cElem_scalar η (algStar u.1 * x) with ⟨α, hα⟩
    have hα_ne : α ≠ 0 := by
      intro hα0
      apply hww_ne
      calc w * w
          = (x * cElem η) * algStar u.1 * (x * cElem η) * algStar u.1 := by
              simp only [w, hx, mul_assoc]
        _ = x * (cElem η * (algStar u.1 * x) * cElem η) * algStar u.1 := by
              simp only [mul_assoc]
        _ = 0 := by rw [hα, hα0, zero_smul, mul_zero, zero_mul]
    have hmem_c : (⟨cElem η, ⟨1, one_mul _⟩⟩ : SpechtModule η) ∈ U := by
      have hmem_eq : ∀ {v w : SpechtModule η}, v.1 = w.1 → v ∈ U → w ∈ U :=
        fun h hv => Subtype.ext h ▸ hv
      have h1 := hmulU (cElem η * algStar u.1)
      have h1' : α • (⟨cElem η, ⟨1, one_mul _⟩⟩ : SpechtModule η) ∈ U := by
        refine hmem_eq ?_ h1
        change (cElem η * algStar u.1) * u.1 = α • cElem η
        calc (cElem η * algStar u.1) * u.1
            = (cElem η * algStar u.1) * (x * cElem η) :=
                congrArg ((cElem η * algStar u.1) * ·) hx.symm
          _ = cElem η * (algStar u.1 * x) * cElem η := by simp only [mul_assoc]
          _ = α • cElem η := hα
      have h2 := U.smul_mem α⁻¹ h1'
      rwa [inv_smul_smul₀ hα_ne] at h2
    rw [eq_top_iff]
    intro v _
    rcases v.2 with ⟨y, hy⟩
    change y * cElem η = v.1 at hy
    have hmul_c : ∀ z : AlgSn n,
        (⟨z * cElem η, ⟨z, rfl⟩⟩ : SpechtModule η) ∈ U := by
      intro z
      have hvec : (⟨z * cElem η, ⟨z, rfl⟩⟩ : SpechtModule η) =
          ∑ g : Equiv.Perm (Fin n), z.coeff g • spechtRep η g ⟨cElem η, ⟨1, one_mul _⟩⟩ := by
        apply Subtype.ext
        change z * cElem η = (∑ g : Equiv.Perm (Fin n), z.coeff g • spechtRep η g ⟨cElem η, ⟨1, one_mul _⟩⟩).1
        rw [Submodule.coe_sum]
        conv_lhs => rw [algSn_eq_sum z, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Submodule.coe_smul_of_tower, spechtRep_val, smul_mul_assoc]
      rw [hvec]
      exact U.sum_mem fun g _ => U.smul_mem (z.coeff g) (hU g _ hmem_c)
    have hv_eq : v = ⟨y * cElem η, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
    rw [hv_eq]
    exact hmul_c y

/-! ### Multiplicity Space `M_η(r, s) = Hom_B(ε, S^η)` and its `W`-Action -/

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

/-- The multiplicity space `M_η(r, s) = {v ∈ S^η | ∀ b ∈ B, b · v = ε(b) v} ≅ Hom_B(ε, S^η)`
(`RESULT-1.md`, line 21). -/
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

/-- The `W = S_r × S_s` representation on `M_η(r, s)` induced by the trivial extension `ε̃`
(`RESULT-1.md`, line 22). -/
noncomputable def wAction {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    Representation ℂ (GroupW r s) (M_space η r s hrs) where
  toFun := wActionLin η r s hrs
  map_one' := wAction_map_one η r s hrs
  map_mul' := wAction_map_mul η r s hrs

/-- The `W`-invariant subspace `M_η(r, s)^W ≅ Hom_{B ⋊ W}(ε̃, S^η)`. -/
noncomputable def M_space_W_inv {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    Submodule ℂ (M_space η r s hrs) where
  carrier := {v | ∀ w : GroupW r s, wAction η r s hrs w v = v}
  add_mem' {u v} hu hv w := by rw [map_add, hu w, hv w]
  zero_mem' w := by simp
  smul_mem' c {v} hv w := by rw [map_smul, hv w]

lemma mem_M_space_W_inv_iff {n : ℕ} (η : Part n) (r s : ℕ) (hrs : 2 * r + s = n)
    (v : M_space η r s hrs) :
    v ∈ M_space_W_inv η r s hrs ↔
      ∀ g : GroupBW r s,
        spechtRep η (embedBW r s hrs g) v.1 = ((epsTilde r s g : ℤ) : ℂ) • v.1 := by
  constructor
  · intro hv ⟨b, w⟩
    change spechtRep η (embedB r s hrs b * embedW r s hrs w) v.1 = ((epsChar r b : ℤ) : ℂ) • v.1
    rw [map_mul, mul_apply_eq_comp]
    have hw : spechtRep η (embedW r s hrs w) v.1 = v.1 := congrArg Subtype.val (hv w)
    rw [hw, v.2 b]
  · intro hv w
    apply Subtype.ext
    change spechtRep η (embedW r s hrs w) v.1 = v.1
    have := hv ⟨1, w⟩
    simpa [embedBW, epsTilde] using this

/-! ### Part 1A (Unconditional): `M_μ(r, s) ≠ 0` for `μ₁ ≤ ⌈n/2⌉` -/

/-- Helper extracting `r` pairs `(x_m, y_m)` and `s` singletons `z_j` from a `PairFilling`. -/
private lemma pairFilling_coords {n r s : ℕ} {μ : Part n} (F : Part.PairFilling μ.diag r s) :
    ∃ (x y : Fin r → Cells μ) (z : Fin s → Cells μ),
      (∀ m, (x m).1.1 < (y m).1.1 ∧ (y m).1.2 ≤ (x m).1.2 ∧
            F.lab (x m).1 = m.1 ∧ F.lab (y m).1 = m.1) ∧
      (∀ j, F.lab (z j).1 = r + j.1) ∧
      Function.Bijective (fun u : (Fin r × Fin 2) ⊕ Fin s =>
        match u with
        | Sum.inl (m, ⟨0, _⟩) => x m
        | Sum.inl (m, ⟨1, _⟩) => y m
        | Sum.inr j => z j) := by
  have hpair : ∀ m : Fin r, ∃ a b : Cells μ,
      a.1.1 < b.1.1 ∧ b.1.2 ≤ a.1.2 ∧ F.lab a.1 = m.1 ∧ F.lab b.1 = m.1 := by
    intro m
    have hcard : (μ.diag.cells.filter (fun c => F.lab c = m.1)).card = 2 :=
      F.count_pair m.1 m.2
    rcases Finset.card_eq_two.mp hcard with ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hne, hset⟩
    have hc₁ : (i₁, j₁) ∈ μ.diag ∧ F.lab (i₁, j₁) = m.1 := by
      have : (i₁, j₁) ∈ μ.diag.cells.filter (fun c => F.lab c = m.1) := by rw [hset]; simp
      exact Finset.mem_filter.mp this
    have hc₂ : (i₂, j₂) ∈ μ.diag ∧ F.lab (i₂, j₂) = m.1 := by
      have : (i₂, j₂) ∈ μ.diag.cells.filter (fun c => F.lab c = m.1) := by rw [hset]; simp
      exact Finset.mem_filter.mp this
    have hrow_ne : i₁ ≠ i₂ := by
      intro heq
      subst heq
      rcases lt_trichotomy j₁ j₂ with hlt | heq2 | hlt
      · have := F.row_strict hc₁.1 hc₂.1 hlt; omega
      · exact hne (Prod.ext rfl heq2)
      · have := F.row_strict hc₂.1 hc₁.1 hlt; omega
    have hcol_le : ∀ {pi pj qi qj : ℕ}, (pi, pj) ∈ μ.diag → (qi, qj) ∈ μ.diag →
        F.lab (pi, pj) = m.1 → F.lab (qi, qj) = m.1 → pi < qi → qj ≤ pj := by
      intro pi pj qi qj hp hq hlp hlq hlt
      by_contra hgt
      push Not at hgt
      have hmid : (pi, qj) ∈ μ.diag := μ.diag.up_left_mem (le_of_lt hlt) le_rfl hq
      have h1 := F.row_strict hp hmid hgt
      have h2 := F.col_weak hmid hq (le_of_lt hlt)
      omega
    rcases lt_or_gt_of_ne hrow_ne with hlt | hlt
    · exact ⟨⟨(i₁, j₁), hc₁.1⟩, ⟨(i₂, j₂), hc₂.1⟩, hlt,
        hcol_le hc₁.1 hc₂.1 hc₁.2 hc₂.2 hlt, hc₁.2, hc₂.2⟩
    · exact ⟨⟨(i₂, j₂), hc₂.1⟩, ⟨(i₁, j₁), hc₁.1⟩, hlt,
        hcol_le hc₂.1 hc₁.1 hc₂.2 hc₁.2 hlt, hc₂.2, hc₁.2⟩
  choose x y hxy using hpair
  have hsingle : ∀ j : Fin s, ∃ c : Cells μ, F.lab c.1 = r + j.1 := by
    intro j
    have hcard : (μ.diag.cells.filter (fun c => F.lab c = r + j.1)).card = 1 :=
      F.count_single j.1 j.2
    rcases Finset.card_eq_one.mp hcard with ⟨c, hset⟩
    have hc : c ∈ μ.diag ∧ F.lab c = r + j.1 := by
      have : c ∈ μ.diag.cells.filter (fun c => F.lab c = r + j.1) := by rw [hset]; simp
      exact Finset.mem_filter.mp this
    exact ⟨⟨c, hc.1⟩, hc.2⟩
  choose z hz using hsingle
  refine ⟨x, y, z, hxy, hz, ?_⟩
  let φ : (Fin r × Fin 2) ⊕ Fin s → Cells μ := fun u =>
    match u with
    | Sum.inl (m, ⟨0, _⟩) => x m
    | Sum.inl (m, ⟨1, _⟩) => y m
    | Sum.inr j => z j
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    have hlab : F.lab (φ u₁).1 = F.lab (φ u₂).1 := congrArg (fun c : Cells μ => F.lab c.1) heq
    rcases u₁ with ⟨m₁, ⟨a₁, ha₁⟩⟩ | j₁ <;> rcases u₂ with ⟨m₂, ⟨a₂, ha₂⟩⟩ | j₂
    · interval_cases a₁ <;> interval_cases a₂
      · simp only [φ] at hlab; rw [(hxy m₁).2.2.1, (hxy m₂).2.2.1] at hlab
        congr 1; exact Prod.ext (Fin.ext hlab) rfl
      · simp only [φ] at heq hlab; rw [(hxy m₁).2.2.1, (hxy m₂).2.2.2] at hlab
        have hm : m₁ = m₂ := Fin.ext hlab; subst hm
        have := congrArg (fun c : Cells μ => c.1.1) heq
        have := (hxy m₁).1; omega
      · simp only [φ] at heq hlab; rw [(hxy m₁).2.2.2, (hxy m₂).2.2.1] at hlab
        have hm : m₁ = m₂ := Fin.ext hlab; subst hm
        have := congrArg (fun c : Cells μ => c.1.1) heq
        have := (hxy m₁).1; omega
      · simp only [φ] at hlab; rw [(hxy m₁).2.2.2, (hxy m₂).2.2.2] at hlab
        congr 1; exact Prod.ext (Fin.ext hlab) rfl
    · interval_cases a₁ <;> (simp only [φ] at hlab; rw [hz j₂] at hlab)
      · rw [(hxy m₁).2.2.1] at hlab; omega
      · rw [(hxy m₁).2.2.2] at hlab; omega
    · interval_cases a₂ <;> (simp only [φ] at hlab; rw [hz j₁] at hlab)
      · rw [(hxy m₂).2.2.1] at hlab; omega
      · rw [(hxy m₂).2.2.2] at hlab; omega
    · simp only [φ] at hlab; rw [hz j₁, hz j₂] at hlab
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hcard_eq : Fintype.card ((Fin r × Fin 2) ⊕ Fin s) = Fintype.card (Cells μ) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    change r * 2 + s = Fintype.card {c : ℕ × ℕ // c ∈ μ.diag.cells}
    rw [Fintype.card_coe, ← YoungDiagram.card]
    have htot : μ.diag.cells = (Finset.range (r + s)).biUnion
        (fun k => μ.diag.cells.filter (fun c => F.lab c = k)) := by
      ext c
      simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hc => ⟨F.lab c, F.lt_bound c hc, hc, rfl⟩, fun ⟨_, _, hc, _⟩ => hc⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (r + s) : Set ℕ)
        (fun k => μ.diag.cells.filter (fun c => F.lab c = k)) := by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
    rw [YoungDiagram.card, htot, Finset.card_biUnion hdisj, Finset.sum_range_add]
    have h1 : ∑ k ∈ Finset.range r, (μ.diag.cells.filter (fun c => F.lab c = k)).card = r * 2 := by
      rw [Finset.sum_congr rfl fun k hk => F.count_pair k (Finset.mem_range.mp hk)]
      simp
    have h2 : ∑ j ∈ Finset.range s, (μ.diag.cells.filter (fun c => F.lab c = r + j)).card = s := by
      rw [Finset.sum_congr rfl fun j hj => F.count_single j (Finset.mem_range.mp hj)]
      simp
    omega
  exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩

private def pairMatch (u v a b : ℕ) : ℂ :=
  if u = a ∧ v = b then 1
  else if u = b ∧ v = a then -1
  else 0

private lemma pairMatch_swap {a b : ℕ} (hab : a < b) (u v : ℕ) :
    pairMatch v u a b = - pairMatch u v a b := by
  unfold pairMatch
  by_cases h1 : u = a ∧ v = b
  · rcases h1 with ⟨rfl, rfl⟩
    rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
  · by_cases h2 : u = b ∧ v = a
    · rcases h2 with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, neg_neg]
    · have h1' : ¬ (v = a ∧ u = b) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬ (v = b ∧ u = a) := fun h => h1 ⟨h.2, h.1⟩
      rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1, ite_eq_right h2, neg_zero]

private lemma perm_fin2_eq_one_or_swap (p : Equiv.Perm (Fin 2)) :
    p = 1 ∨ p = Equiv.swap 0 1 := by
  by_cases h0 : p 0 = 0
  · left
    ext a; fin_cases a
    · exact congrArg Fin.val h0
    · have hne : p 1 ≠ 0 := by rw [← h0]; exact p.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
      have hlt := (p 1).2; have hne0 : (p 1).1 ≠ 0 := fun h => hne (Fin.ext h)
      change (p 1).1 = 1; omega
  · right
    have h01 : p 0 = 1 := by
      have hlt := (p 0).2; have hne0 : (p 0).1 ≠ 0 := fun h => h0 (Fin.ext h)
      exact Fin.ext (by omega)
    ext a; fin_cases a
    · exact congrArg Fin.val h01
    · have hne : p 1 ≠ p 0 := p.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
      rw [h01] at hne
      have hlt := (p 1).2; have hne1 : (p 1).1 ≠ 1 := fun h => hne (Fin.ext h)
      change (p 1).1 = 0; omega

private lemma sign_actSumB {r s : ℕ} (b : GroupB r) :
    Equiv.Perm.sign (actSumB (s := s) b) = epsChar r b := by
  let f : Fin r → Equiv.Perm ((Fin r × Fin 2) ⊕ Fin s) := fun m =>
    actSumB (Function.update (1 : GroupB r) m (b m))
  have hf_sign : ∀ m : Fin r, Equiv.Perm.sign (f m) = Equiv.Perm.sign (b m) := by
    intro m
    rcases perm_fin2_eq_one_or_swap (b m) with h1 | hsw
    · have hf1 : f m = 1 := by
        apply Equiv.ext; intro u; rcases u with ⟨m', a⟩ | j
        · change Sum.inl (m', Function.update (1 : GroupB r) m (b m) m' a) = Sum.inl (m', a)
          by_cases hm : m' = m
          · subst hm; simp [Function.update, h1]
          · simp [Function.update, hm]
        · rfl
      rw [hf1, h1, map_one, map_one]
    · have hf_sw : f m = Equiv.swap (Sum.inl (m, 0)) (Sum.inl (m, 1)) := by
        apply Equiv.ext; intro u; rcases u with ⟨m', a⟩ | j
        · by_cases hm : m' = m
          · subst hm; fin_cases a <;> simp [f, actSumB, hsw]
          · simp [f, actSumB, hm, Equiv.swap_apply_of_ne_of_ne]
        · simp [f, actSumB, Equiv.swap_apply_of_ne_of_ne]
      rw [hf_sw, hsw, Equiv.Perm.sign_swap (show Sum.inl (m, (0 : Fin 2)) ≠ Sum.inl (m, 1) by simp),
        Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]
  have hsign_S : ∀ S : Finset (Fin r),
      Equiv.Perm.sign (actSumB (s := s) (fun m => if m ∈ S then b m else 1)) =
        ∏ m ∈ S, Equiv.Perm.sign (b m) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : actSumB (r := r) (s := s) (fun _ : Fin r => (1 : Equiv.Perm (Fin 2))) = 1 := by
        apply Equiv.ext; intro u; rcases u with ⟨m', a⟩ | j <;> simp [actSumB]
      simp [h1]
    | insert a S ha ih =>
      have hmul : actSumB (s := s) (fun m => if m ∈ insert a S then b m else 1) =
          f a * actSumB (s := s) (fun m => if m ∈ S then b m else 1) := by
        apply Equiv.ext; intro u; rcases u with ⟨m', a'⟩ | j
        · by_cases hm : m' = a
          · subst hm; simp [f, actSumB, ha]
          · simp [f, actSumB, hm]
        · rfl
      rw [hmul, map_mul, hf_sign a, ih, Finset.prod_insert ha]
  simpa [epsChar] using hsign_S Finset.univ

/-- Unconditional positivity (`RESULT-1.md`, lines 31–36): for EVERY `μ ⊢ n` with
`μ₁ ≤ ⌈n/2⌉` and EVERY `2r + s = n`, the multiplicity space `M_μ(r, s)` is nontrivial. -/
theorem M_mu_nontrivial {n r s : ℕ} (μ : Part n) (hμ : μ.firstRow ≤ ceilHalf n)
    (hrs : 2 * r + s = n) : Nontrivial (M_space μ r s hrs) := by
  obtain ⟨F⟩ := Part.exists_pairFilling s r μ.diag (by rw [μ.card_eq, hrs]) (by rw [hrs]; exact hμ)
  obtain ⟨x, y, z, hxy, hz, hbij⟩ := pairFilling_coords F
  let tabEquiv : (Fin r × Fin 2) ⊕ Fin s ≃ Cells μ := Equiv.ofBijective _ hbij
  have htab_x : ∀ m : Fin r, tabEquiv (Sum.inl (m, 0)) = x m := fun _ => rfl
  have htab_y : ∀ m : Fin r, tabEquiv (Sum.inl (m, 1)) = y m := fun _ => rfl
  have htab_z : ∀ j : Fin s, tabEquiv (Sum.inr j) = z j := fun _ => rfl
  let g₀ : Equiv.Perm (Fin n) := (splitEquiv r s hrs).symm.trans (tabEquiv.trans (cellEquiv μ))
  let eB : AlgSn n := ∑ b : GroupB r, ((epsChar r b : ℤ) : ℂ) •
    MonoidAlgebra.of ℂ _ (embedB r s hrs b)
  let v₀_alg : AlgSn n := (eB * MonoidAlgebra.of ℂ _ g₀⁻¹) * cElem μ
  have hv₀_B : ∀ b : GroupB r,
      MonoidAlgebra.of ℂ _ (embedB r s hrs b) * v₀_alg = ((epsChar r b : ℤ) : ℂ) • v₀_alg := by
    intro b
    have heB : MonoidAlgebra.of ℂ _ (embedB r s hrs b) * eB = ((epsChar r b : ℤ) : ℂ) • eB := by
      unfold eB
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun b' => ?_
      rw [mul_smul_comm, ← map_mul, ← map_mul, smul_smul]
      congr 1
      have hsq : ((epsChar r b : ℤ) : ℂ) * ((epsChar r b : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (epsChar r b) with h | h <;> simp [h]
      change ((epsChar r b' : ℤ) : ℂ) =
        ((epsChar r b : ℤ) : ℂ) * ((epsChar r (b * b') : ℤ) : ℂ)
      rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, hsq, one_mul]
    calc MonoidAlgebra.of ℂ _ (embedB r s hrs b) * v₀_alg
        = (MonoidAlgebra.of ℂ _ (embedB r s hrs b) * eB) *
            MonoidAlgebra.of ℂ _ g₀⁻¹ * cElem μ := by simp only [v₀_alg, mul_assoc]
      _ = ((epsChar r b : ℤ) : ℂ) • v₀_alg := by
            rw [heB]; simp only [v₀_alg, smul_mul_assoc]
  let φ_cell : Equiv.Perm (Cells μ) → ℂ := fun σ =>
    (∏ m : Fin r, pairMatch (σ⁻¹ (x m)).1.1 (σ⁻¹ (y m)).1.1 (x m).1.1 (y m).1.1) *
      (∏ j : Fin s, if (σ⁻¹ (z j)).1.1 = (z j).1.1 then (1 : ℂ) else 0)
  let φ : AlgSn n →ₗ[ℂ] ℂ :=
    (Finsupp.linearCombination ℂ (fun σ : Equiv.Perm (Fin n) =>
      φ_cell ((permCellEquiv μ).symm (g₀ * σ)))).comp
        (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  have hφ_row : ∀ (σ : Equiv.Perm (Cells μ)) {p : Equiv.Perm (Cells μ)},
      p ∈ rowStab μ → φ_cell (σ * p) = φ_cell σ := by
    intro σ p hp
    have hinv : ∀ c : Cells μ, ((σ * p)⁻¹ c).1.1 = (σ⁻¹ c).1.1 := fun c => by
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
      exact (rowStab μ).inv_mem hp (σ⁻¹ c)
    simp only [φ_cell, hinv]
  have hφ_B : ∀ (b : GroupB r) (σ : Equiv.Perm (Cells μ)),
      φ_cell (tabEquiv.permCongr (actSumB b) * σ) = ((epsChar r b : ℤ) : ℂ) * φ_cell σ := by
    intro b σ
    have hmul_inv : ∀ c : Cells μ, (tabEquiv.permCongr (actSumB b) * σ)⁻¹ c =
        σ⁻¹ ((tabEquiv.permCongr (actSumB b))⁻¹ c) := fun c => by
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
    have hpair_eq : ∀ m : Fin r,
        pairMatch ((tabEquiv.permCongr (actSumB b) * σ)⁻¹ (x m)).1.1
                  ((tabEquiv.permCongr (actSumB b) * σ)⁻¹ (y m)).1.1
                  (x m).1.1 (y m).1.1 =
          ((Equiv.Perm.sign (b m) : ℤ) : ℂ) *
            pairMatch (σ⁻¹ (x m)).1.1 (σ⁻¹ (y m)).1.1 (x m).1.1 (y m).1.1 := by
      intro m
      rw [hmul_inv, hmul_inv]
      have hxm : (tabEquiv.permCongr (actSumB b))⁻¹ (x m) =
          tabEquiv (Sum.inl (m, (b m)⁻¹ 0)) := by
        rw [← htab_x m]
        change tabEquiv ((actSumB b).symm (tabEquiv.symm (tabEquiv (Sum.inl (m, 0))))) = _
        rw [Equiv.symm_apply_apply]; rfl
      have hym : (tabEquiv.permCongr (actSumB b))⁻¹ (y m) =
          tabEquiv (Sum.inl (m, (b m)⁻¹ 1)) := by
        rw [← htab_y m]
        change tabEquiv ((actSumB b).symm (tabEquiv.symm (tabEquiv (Sum.inl (m, 1))))) = _
        rw [Equiv.symm_apply_apply]; rfl
      rw [hxm, hym]
      rcases perm_fin2_eq_one_or_swap (b m) with h1 | hswap
      · simp [h1, htab_x, htab_y]
      · rw [hswap, show (Equiv.swap (0 : Fin 2) 1)⁻¹ = Equiv.swap 0 1 from Equiv.symm_swap 0 1,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          htab_x, htab_y, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
          pairMatch_swap (hxy m).1]
        simp
    have hsingle_eq : ∀ j : Fin s,
        (tabEquiv.permCongr (actSumB b) * σ)⁻¹ (z j) = σ⁻¹ (z j) := by
      intro j
      rw [hmul_inv, ← htab_z j]
      congr 1
      change tabEquiv ((actSumB b).symm (tabEquiv.symm (tabEquiv (Sum.inr j)))) = tabEquiv (Sum.inr j)
      rw [Equiv.symm_apply_apply]; rfl
    simp only [φ_cell]
    simp_rw [hpair_eq, hsingle_eq]
    rw [Finset.prod_mul_distrib, mul_assoc]
    congr 1
    simp [epsChar]
  have hcol_pos : ∀ q ∈ colStab μ, φ_cell q ≠ 0 →
      ((Equiv.Perm.sign q : ℤ) : ℂ) * φ_cell q = 1 := by
    intro q hq hne
    have hpair_ne : ∀ m : Fin r,
        ((q⁻¹ (x m)).1.1 = (x m).1.1 ∧ (q⁻¹ (y m)).1.1 = (y m).1.1) ∨
        ((q⁻¹ (x m)).1.1 = (y m).1.1 ∧ (q⁻¹ (y m)).1.1 = (x m).1.1) := by
      intro m
      by_contra hnot
      push Not at hnot
      have hm0 : pairMatch (q⁻¹ (x m)).1.1 (q⁻¹ (y m)).1.1 (x m).1.1 (y m).1.1 = 0 := by
        unfold pairMatch
        rw [ite_eq_right (fun h => hnot.1 h.1 h.2), ite_eq_right (fun h => hnot.2 h.1 h.2)]
      apply hne
      simp only [φ_cell]
      rw [Finset.prod_eq_zero (Finset.mem_univ m) hm0, zero_mul]
    have hsingle_fix : ∀ j : Fin s, q⁻¹ (z j) = z j := by
      intro j
      have hrow : (q⁻¹ (z j)).1.1 = (z j).1.1 := by
        by_contra hnot
        apply hne
        simp only [φ_cell]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hnot), mul_zero]
      have hcol : (q⁻¹ (z j)).1.2 = (z j).1.2 := (colStab μ).inv_mem hq (z j)
      exact Subtype.ext (Prod.ext hrow hcol)
    have hback : ∀ d : ℕ, ∀ c : Cells μ, r + s - d ≤ F.lab c.1 →
        (∃ j : Fin s, c = z j ∧ q⁻¹ c = c) ∨
        (∃ m : Fin r, (c = x m ∨ c = y m) ∧
          (((x m).1.2 = (y m).1.2 ∧ (q⁻¹ c = x m ∨ q⁻¹ c = y m)) ∨
           ((x m).1.2 ≠ (y m).1.2 ∧ q⁻¹ c = c))) := by
      intro d
      induction d with
      | zero =>
        intro c hc
        have := F.lt_bound c.1 c.2
        omega
      | succ d ih =>
        intro c hc
        have hgt_same : ∀ u : Cells μ, r + s - d ≤ F.lab u.1 → F.lab (q⁻¹ u).1 = F.lab u.1 := by
          intro u hu
          rcases ih u hu with ⟨j, rfl, hfix⟩ | ⟨m, hmem, hcase⟩
          · rw [hfix]
          · rcases hcase with ⟨_, hq_xy⟩ | ⟨_, hfix⟩
            · rcases hmem with rfl | rfl <;> rcases hq_xy with hq_xy | hq_xy <;>
                simp [hq_xy, (hxy m).2.2.1, (hxy m).2.2.2]
            · rw [hfix]
        have hle_stab : ∀ u : Cells μ, F.lab u.1 < r + s - d → F.lab (q⁻¹ u).1 < r + s - d := by
          intro u hu
          by_contra hge
          push Not at hge
          let S_hi : Finset (Cells μ) := Finset.univ.filter (fun v : Cells μ => r + s - d ≤ F.lab v.1)
          have himg_sub : S_hi.image (fun v => q⁻¹ v) ⊆ S_hi := by
            intro v hv
            simp only [Finset.mem_image, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            rcases hv with ⟨w, hw, rfl⟩
            rw [hgt_same w hw]; exact hw
          have himg_eq : S_hi.image (fun v => q⁻¹ v) = S_hi :=
            Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective _ q⁻¹.injective])
          have hqu_mem : q⁻¹ u ∈ S_hi.image (fun v => q⁻¹ v) := by
            rw [himg_eq]
            simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hge
          simp only [Finset.mem_image, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hqu_mem
          rcases hqu_mem with ⟨w, hw, hweq⟩
          have huw : w = u := q⁻¹.injective hweq
          subst huw; omega
        by_cases hgt : r + s - d ≤ F.lab c.1
        · exact ih c hgt
        · have hlab_lt : F.lab c.1 < r + s - d := by omega
          rcases tabEquiv.surjective c with ⟨u, hcu⟩
          rcases u with ⟨m, ⟨a, ha⟩⟩ | j
          · have hc_xy : c = x m ∨ c = y m := by
              interval_cases a
              · left; exact hcu.symm
              · right; exact hcu.symm
            have hm_lt : m.1 < r + s - d := by
              rcases hc_xy with rfl | rfl
              · rw [← (hxy m).2.2.1]; exact hlab_lt
              · rw [← (hxy m).2.2.2]; exact hlab_lt
            right
            refine ⟨m, hc_xy, ?_⟩
            by_cases hvert : (x m).1.2 = (y m).1.2
            · left
              refine ⟨hvert, ?_⟩
              have hcolx : (q⁻¹ (x m)).1.2 = (x m).1.2 := (colStab μ).inv_mem hq (x m)
              have hcoly : (q⁻¹ (y m)).1.2 = (y m).1.2 := (colStab μ).inv_mem hq (y m)
              rcases hpair_ne m with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
              · rcases hc_xy with rfl | rfl
                · left; exact Subtype.ext (Prod.ext hx' hcolx)
                · right; exact Subtype.ext (Prod.ext hy' hcoly)
              · rcases hc_xy with rfl | rfl
                · right; exact Subtype.ext (Prod.ext hx' (hcolx.trans hvert))
                · left; exact Subtype.ext (Prod.ext hy' (hcoly.trans hvert.symm))
            · right
              refine ⟨hvert, ?_⟩
              have hcol_gt : (y m).1.2 < (x m).1.2 := lt_of_le_of_ne (hxy m).2.1 (Ne.symm hvert)
              have hx_fix : (q⁻¹ (x m)).1.1 = (x m).1.1 := by
                rcases hpair_ne m with ⟨hx', _⟩ | ⟨hx', _⟩
                · exact hx'
                · exfalso
                  have hcolx : (q⁻¹ (x m)).1.2 = (x m).1.2 := (colStab μ).inv_mem hq (x m)
                  have hcoords : (q⁻¹ (x m)).1 = ((y m).1.1, (x m).1.2) := Prod.ext hx' hcolx
                  have hlab_gt : F.lab (y m).1 < F.lab (q⁻¹ (x m)).1 := by
                    rw [hcoords]
                    exact F.row_strict (y m).2 (hcoords ▸ (q⁻¹ (x m)).2) hcol_gt
                  have hlab_le : F.lab (q⁻¹ (x m)).1 < r + s - d :=
                    hle_stab (x m) (by rw [(hxy m).2.2.1]; exact hm_lt)
                  have hlab_eq : F.lab c.1 = m.1 := by
                    rcases hc_xy with rfl | rfl
                    · exact (hxy m).2.2.1
                    · exact (hxy m).2.2.2
                  rw [(hxy m).2.2.2] at hlab_gt
                  omega
              have hy_fix : (q⁻¹ (y m)).1.1 = (y m).1.1 := by
                rcases hpair_ne m with ⟨_, hy'⟩ | ⟨hx', _⟩
                · exact hy'
                · have := (hxy m).1; omega
              rcases hc_xy with rfl | rfl
              · exact Subtype.ext (Prod.ext hx_fix ((colStab μ).inv_mem hq (x m)))
              · exact Subtype.ext (Prod.ext hy_fix ((colStab μ).inv_mem hq (y m)))
          · left
            have hc_z : c = z j := hcu.symm
            exact ⟨j, hc_z, hc_z ▸ hsingle_fix j⟩
    let b_q : GroupB r := fun m => if q⁻¹ (x m) = y m then Equiv.swap 0 1 else 1
    have hq_inv_eq : q⁻¹ = tabEquiv.permCongr (actSumB b_q) := by
      apply Equiv.ext
      intro c
      rcases tabEquiv.surjective c with ⟨u, rfl⟩
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rcases u with ⟨m, ⟨a, ha⟩⟩ | j
      · have hback_x := hback (r + s) (x m) (by omega)
        have hback_y := hback (r + s) (y m) (by omega)
        have hx_mem : q⁻¹ (x m) = x m ∨ q⁻¹ (x m) = y m := by
          rcases hback_x with ⟨j, heq, _⟩ | ⟨m', hmem, hcase⟩
          · have h1 := hz j; have h2 := (hxy m).2.2.1; rw [heq] at h2; omega
          · have hm' : m' = m := by
              rcases hmem with heq | heq
              · exact Fin.ext (by rw [← (hxy m').2.2.1, ← (hxy m).2.2.1, heq])
              · exact Fin.ext (by rw [← (hxy m').2.2.2, ← (hxy m).2.2.1, heq])
            subst hm'
            rcases hcase with ⟨_, hqxy⟩ | ⟨_, hfix⟩
            · exact hqxy
            · exact Or.inl hfix
        have hy_mem : q⁻¹ (y m) = x m ∨ q⁻¹ (y m) = y m := by
          rcases hback_y with ⟨j, heq, _⟩ | ⟨m', hmem, hcase⟩
          · have h1 := hz j; have h2 := (hxy m).2.2.2; rw [heq] at h2; omega
          · have hm' : m' = m := by
              rcases hmem with heq | heq
              · exact Fin.ext (by rw [← (hxy m').2.2.1, ← (hxy m).2.2.2, heq])
              · exact Fin.ext (by rw [← (hxy m').2.2.2, ← (hxy m).2.2.2, heq])
            subst hm'
            rcases hcase with ⟨_, hqxy⟩ | ⟨_, hfix⟩
            · exact hqxy
            · exact Or.inr hfix
        have hne_xy : x m ≠ y m := fun h =>
          ne_of_lt (hxy m).1 (congrArg (fun u : Cells μ => u.1.1) h)
        interval_cases a
        · change q⁻¹ (x m) = tabEquiv (Sum.inl (m, b_q m 0))
          dsimp only [b_q]
          by_cases hsw : q⁻¹ (x m) = y m
          · rw [ite_eq_left hsw, hsw, Equiv.swap_apply_left, htab_y]
          · have hfx : q⁻¹ (x m) = x m := hx_mem.resolve_right hsw
            rw [ite_eq_right hsw, hfx, Equiv.Perm.one_apply, htab_x]
        · change q⁻¹ (y m) = tabEquiv (Sum.inl (m, b_q m 1))
          dsimp only [b_q]
          by_cases hsw : q⁻¹ (x m) = y m
          · have hfy : q⁻¹ (y m) = x m :=
              hy_mem.resolve_right (fun hyy => hne_xy (q⁻¹.injective (hsw.trans hyy.symm)))
            rw [ite_eq_left hsw, hfy, Equiv.swap_apply_right, htab_x]
          · have hfx : q⁻¹ (x m) = x m := hx_mem.resolve_right hsw
            have hfy : q⁻¹ (y m) = y m :=
              hy_mem.resolve_left (fun hyx => hne_xy (q⁻¹.injective (hfx.trans hyx.symm)))
            rw [ite_eq_right hsw, hfy, Equiv.Perm.one_apply, htab_y]
      · change q⁻¹ (z j) = tabEquiv (Sum.inr j)
        rw [htab_z, hsingle_fix j]
    have hbq_inv : b_q⁻¹ = b_q := by
      funext m
      apply Equiv.ext; intro a
      change (b_q m)⁻¹ a = b_q m a
      dsimp only [b_q]
      by_cases hsw : q⁻¹ (x m) = y m
      · rw [ite_eq_left hsw]; exact congrFun (congrArg DFunLike.coe (Equiv.symm_swap (0 : Fin 2) 1)) a
      · rw [ite_eq_right hsw]; rfl
    have hq_eq : q = tabEquiv.permCongr (actSumB b_q) := by
      have hact_inv : (actSumB (s := s) b_q)⁻¹ = actSumB b_q := by
        apply Equiv.ext; intro u; rcases u with ⟨m, a⟩ | j
        · have h1 : (b_q m)⁻¹ a = b_q m a := congrFun (congrArg (fun f : Equiv.Perm (Fin 2) => (f : Fin 2 → Fin 2)) (congrFun hbq_inv m)) a
          change Sum.inl (m, (b_q m)⁻¹ a) = Sum.inl (m, b_q m a)
          rw [h1]
        · rfl
      have h1 := congrArg Inv.inv hq_inv_eq
      rw [inv_inv] at h1
      rw [h1]
      apply Equiv.ext; intro c
      change tabEquiv ((actSumB b_q)⁻¹ (tabEquiv.symm c)) = tabEquiv (actSumB b_q (tabEquiv.symm c))
      rw [hact_inv]
    have hsign_q : Equiv.Perm.sign q = epsChar r b_q := by
      rw [hq_eq, Equiv.Perm.sign_permCongr, sign_actSumB]
    have hφ_1 : φ_cell 1 = 1 := by
      have hinv1 : ∀ c : Cells μ, (1 : Equiv.Perm (Cells μ))⁻¹ c = c := fun _ => rfl
      simp only [φ_cell, hinv1, pairMatch, and_self, ↓reduceIte, Finset.prod_const_one, mul_one]
    have hφ_q : φ_cell q = ((epsChar r b_q : ℤ) : ℂ) := by
      have := hφ_B b_q 1
      rw [mul_one, ← hq_eq, hφ_1, mul_one] at this
      exact this
    rw [hsign_q, hφ_q]
    rcases Int.units_eq_one_or (epsChar r b_q) with h | h <;> simp [h]
  have hφ_apply_single : ∀ σ : Equiv.Perm (Fin n),
      φ (MonoidAlgebra.of ℂ _ σ) = φ_cell ((permCellEquiv μ).symm (g₀ * σ)) := by
    intro σ
    simp [φ, MonoidAlgebra.of_apply, Finsupp.linearCombination_single]
  have hconj_B : ∀ b : GroupB r,
      (permCellEquiv μ).symm (g₀ * embedB r s hrs b * g₀⁻¹) = tabEquiv.permCongr (actSumB b) := by
    intro b
    have hg₀_inv : ∀ c : Cells μ, g₀⁻¹ (cellEquiv μ c) = splitEquiv r s hrs (tabEquiv.symm c) := by
      intro c
      change g₀.symm (cellEquiv μ c) = splitEquiv r s hrs (tabEquiv.symm c)
      rw [Equiv.symm_apply_eq]
      simp [g₀]
    apply Equiv.ext; intro c
    change (cellEquiv μ).symm (g₀ (embedB r s hrs b (g₀⁻¹ (cellEquiv μ c)))) =
      tabEquiv (actSumB b (tabEquiv.symm c))
    rw [hg₀_inv c]
    simp [g₀, embedB, Equiv.permCongr_apply]
  have hφ_eval : φ v₀_alg =
      ((Fintype.card (GroupB r) : ℂ) * (Fintype.card (rowStabFin μ) : ℂ)) *
        ∑ q : colStab μ, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) * φ_cell q.1 := by
    have hexpand : v₀_alg =
        ∑ b : GroupB r, ∑ q : colStabFin μ, ∑ p : rowStabFin μ,
          (((epsChar r b : ℤ) : ℂ) * ((Equiv.Perm.sign q.1 : ℤ) : ℂ)) •
            MonoidAlgebra.of ℂ _ (embedB r s hrs b * g₀⁻¹ * q.1 * p.1) := by
      dsimp only [v₀_alg, eB, cElem, bElem, aElem]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [← map_mul, mul_assoc]
    rw [hexpand, map_sum]
    simp_rw [map_sum, map_smul, hφ_apply_single]
    have hterm : ∀ (b : GroupB r) (q : colStabFin μ) (p : rowStabFin μ),
        (((epsChar r b : ℤ) : ℂ) * ((Equiv.Perm.sign q.1 : ℤ) : ℂ)) *
          φ_cell ((permCellEquiv μ).symm (g₀ * (embedB r s hrs b * g₀⁻¹ * q.1 * p.1))) =
          ((Equiv.Perm.sign ((permCellEquiv μ).symm q.1) : ℤ) : ℂ) *
            φ_cell ((permCellEquiv μ).symm q.1) := by
      intro b q p
      have hsplit : g₀ * (embedB r s hrs b * g₀⁻¹ * q.1 * p.1) =
          (g₀ * embedB r s hrs b * g₀⁻¹) * q.1 * p.1 := by group
      rw [hsplit, map_mul, map_mul, hconj_B b]
      have hp_mem : (permCellEquiv μ).symm p.1 ∈ rowStab μ := by
        rcases p.2 with ⟨p', hp', hpeq⟩
        have : (permCellEquiv μ).symm p.1 = p' := by
          rw [← hpeq]; exact (permCellEquiv μ).symm_apply_apply p'
        rwa [this]
      rw [hφ_row _ hp_mem, hφ_B b]
      have hsign_eq : Equiv.Perm.sign q.1 = Equiv.Perm.sign ((permCellEquiv μ).symm q.1) := by
        rw [permCellEquiv_symm_apply, Equiv.Perm.sign_permCongr]
      rw [hsign_eq]
      have hsq : ((epsChar r b : ℤ) : ℂ) * ((epsChar r b : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (epsChar r b) with h | h <;> simp [h]
      ring_nf
      rw [show ((epsChar r b : ℤ) : ℂ) ^ 2 = 1 by rw [sq]; exact hsq]
      ring
    simp_rw [smul_eq_mul, hterm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hbij_col : ∑ q : colStabFin μ,
        ((Equiv.Perm.sign ((permCellEquiv μ).symm q.1) : ℤ) : ℂ) *
          φ_cell ((permCellEquiv μ).symm q.1) =
        ∑ q : colStab μ, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) * φ_cell q.1 := by
      let eCol : colStab μ ≃ colStabFin μ :=
        (Subgroup.equivMapOfInjective (colStab μ) (permCellEquiv μ).toMonoidHom
          (permCellEquiv μ).injective).toEquiv
      symm
      refine Fintype.sum_equiv eCol _ _ fun q => ?_
      have he : (permCellEquiv μ).symm (eCol q).1 = q.1 :=
        (permCellEquiv μ).symm_apply_apply q.1
      rw [he]
    rw [hbij_col]
    ring
  have hsum_pos : (∑ q : colStab μ, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) * φ_cell q.1).re ≥ 1 := by
    rw [show (∑ q : colStab μ, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) * φ_cell q.1).re =
        ∑ q : colStab μ, (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * φ_cell q.1).re from
      map_sum Complex.reAddGroupHom _ _]
    have hterm_ge : ∀ q : colStab μ,
        (0 : ℝ) ≤ (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * φ_cell q.1).re := by
      intro q
      by_cases h0 : φ_cell q.1 = 0
      · simp [h0]
      · rw [hcol_pos q.1 q.2 h0]; simp
    have h1 : (((Equiv.Perm.sign (1 : colStab μ).1 : ℤ) : ℂ) * φ_cell (1 : colStab μ).1).re = 1 := by
      have hinv1 : ∀ c : Cells μ, (1 : Equiv.Perm (Cells μ))⁻¹ c = c := fun _ => rfl
      have hφ1 : φ_cell 1 = 1 := by
        simp only [φ_cell, hinv1, pairMatch, and_self, ↓reduceIte, Finset.prod_const_one, mul_one]
      change (((Equiv.Perm.sign (1 : Equiv.Perm (Cells μ)) : ℤ) : ℂ) * φ_cell 1).re = 1
      rw [map_one, hφ1]; simp
    calc (1 : ℝ)
        = (((Equiv.Perm.sign (1 : colStab μ).1 : ℤ) : ℂ) * φ_cell (1 : colStab μ).1).re := h1.symm
      _ ≤ ∑ q : colStab μ, (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * φ_cell q.1).re :=
          Finset.single_le_sum (fun q _ => hterm_ge q) (Finset.mem_univ (1 : colStab μ))
  have hv₀_ne : v₀_alg ≠ 0 := by
    intro hzero
    have h0 := congrArg φ hzero
    rw [map_zero, hφ_eval] at h0
    have hB_ne : (Fintype.card (GroupB r) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hR_ne : (Fintype.card (rowStabFin μ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hS_ne : (∑ q : colStab μ, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) * φ_cell q.1) ≠ 0 := by
      intro hs
      have := congrArg Complex.re hs
      simp only [Complex.zero_re] at this
      linarith
    exact mul_ne_zero (mul_ne_zero hB_ne hR_ne) hS_ne h0
  let v₀_specht : SpechtModule μ := ⟨v₀_alg, ⟨eB * MonoidAlgebra.of ℂ _ g₀⁻¹, rfl⟩⟩
  let v₀_M : M_space μ r s hrs := ⟨v₀_specht, fun b => Subtype.ext (hv₀_B b)⟩
  exact ⟨⟨v₀_M, 0, fun h => hv₀_ne (congrArg (fun u : M_space μ r s hrs => u.1.1) h)⟩⟩

end LetellierNam
