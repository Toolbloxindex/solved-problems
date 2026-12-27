module

public import MoretoPicky.Defs
public import MoretoPicky.Groups
public import MoretoPicky.LinearHelpers

/-!
# Irreducible Complex Characters of the Cyclic 3-Wreath Product `Wreath3 J = J^3 ⋊ C_3`

Given any finite group `J` together with a complete orthonormal family of matrix
representations `M : ∀ a : ι, J →* Matrix (α a) (α a) ℂ` (satisfying `∑ a, |α a|^2 = |J|`),
this module explicitly constructs a complete orthonormal family of matrix representations
of `Wreath3 J = (ZMod 3 → J) ⋊ C_3`:
- For each `(a, ζ) ∈ ι × ZMod 3`, the tensor-power extension `extMatHom M a ζ` of degree
  `|α a|^3` twisted by `c ↦ ω^(ζ * toAdd c)`.
- For each `C_3`-orbit `o : NonConstOrbit ι` of nonconstant triples `t : ZMod 3 → ι`, the
  induced representation `indMatHom M (Quotient.out o).1` of degree
  `3 * |α (t 0)| * |α (t 1)| * |α (t 2)|`.

We verify exact orthonormality and `∑ d^2 = 3 * |J|^3 = |Wreath3 J|`, invoke the Master
Character Completeness Engine (`card_IrrX_of_complete_orthonormal`), and derive the exact
quotient-free base-support counting formula `three_mul_card_IrrX_wreath3_base`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace MoretoPicky

section WreathOrbits

variable {ι : Type*}

/-- Nonconstant triples `(t 0, t 1, t 2) ∈ ι^3`. -/
abbrev NonConstTriple (ι : Type*) := {t : ZMod 3 → ι // ¬ (t 0 = t 1 ∧ t 1 = t 2)}

/-- Cyclic rotation action of `C_3` on `NonConstTriple ι`. -/
instance : MulAction C3 (NonConstTriple ι) where
  smul c t :=
    ⟨fun r => t.1 (r + Multiplicative.toAdd c), by
      intro ⟨h01, h12⟩
      apply t.2
      rcases zmod3_cases (Multiplicative.toAdd c) with hk | hk | hk <;>
        rw [hk] at h01 h12
      · simpa using And.intro h01 h12
      · have h1 : t.1 1 = t.1 2 := by simpa [show (0 : ZMod 3) + 1 = 1 by decide,
            show (1 : ZMod 3) + 1 = 2 by decide] using h01
        have h2 : t.1 2 = t.1 0 := by simpa [show (1 : ZMod 3) + 1 = 2 by decide,
            show (2 : ZMod 3) + 1 = 0 by decide] using h12
        exact ⟨(h1.trans h2).symm, h1⟩
      · have h1 : t.1 2 = t.1 0 := by simpa [show (0 : ZMod 3) + 2 = 2 by decide,
            show (1 : ZMod 3) + 2 = 0 by decide] using h01
        have h2 : t.1 0 = t.1 1 := by simpa [show (1 : ZMod 3) + 2 = 0 by decide,
            show (2 : ZMod 3) + 2 = 1 by decide] using h12
        exact ⟨h2, h2.symm.trans h1.symm⟩⟩
  one_smul t := by
    apply Subtype.ext; funext r
    change t.1 (r + Multiplicative.toAdd (1 : C3)) = t.1 r
    simp
  mul_smul c₁ c₂ t := by
    apply Subtype.ext; funext r
    change t.1 (r + Multiplicative.toAdd (c₁ * c₂)) =
      t.1 (r + Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂)
    rw [toAdd_mul, add_assoc]

@[simp]
theorem smul_nonConstTriple_val (c : C3) (t : NonConstTriple ι) (r : ZMod 3) :
    (c • t).1 r = t.1 (r + Multiplicative.toAdd c) := rfl

/-- The `C_3`-action on `NonConstTriple ι` is free. -/
theorem c3_smul_nonConstTriple_eq_self_iff (c : C3) (t : NonConstTriple ι) :
    c • t = t ↔ c = 1 := by
  constructor
  · intro h
    have hval : ∀ r : ZMod 3, t.1 (r + Multiplicative.toAdd c) = t.1 r :=
      fun r => congrArg (fun x : NonConstTriple ι => x.1 r) h
    rcases zmod3_cases (Multiplicative.toAdd c) with hk | hk | hk
    · exact Multiplicative.toAdd.injective hk
    · exfalso; apply t.2
      have h0 := hval 0
      have h1 := hval 1
      rw [hk] at h0 h1
      have h01 : t.1 0 = t.1 1 := (by simpa using h0 : t.1 1 = t.1 0).symm
      have h12 : t.1 1 = t.1 2 :=
        (by simpa [show (1 : ZMod 3) + 1 = 2 by decide] using h1 : t.1 2 = t.1 1).symm
      exact ⟨h01, h12⟩
    · exfalso; apply t.2
      have h0 := hval 0
      have h1 := hval 1
      rw [hk] at h0 h1
      have h20 : t.1 2 = t.1 0 := by simpa using h0
      have h01 : t.1 0 = t.1 1 := by simpa [show (1 : ZMod 3) + 2 = 0 by decide] using h1
      exact ⟨h01, h01.symm.trans h20.symm⟩
  · rintro rfl; exact one_smul _ _

/-- `C_3`-orbits of nonconstant triples in `ι^3`. -/
abbrev NonConstOrbit (ι : Type*) :=
  Quotient (MulAction.orbitRel C3 (NonConstTriple ι))

/-- Explicit bijection `C_3 × NonConstOrbit ι ≃ NonConstTriple ι`, witnessing that every
nonconstant orbit has size 3. -/
def c3ProdOrbitEquiv (ι : Type*) :
    C3 × NonConstOrbit ι ≃ NonConstTriple ι :=
  Equiv.ofBijective (fun p => p.1 • Quotient.out p.2)
    ⟨by
      rintro ⟨c₁, o₁⟩ ⟨c₂, o₂⟩ h
      dsimp only at h
      have hrel : (MulAction.orbitRel C3 (NonConstTriple ι)).r (Quotient.out o₁) (Quotient.out o₂) := by
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        refine ⟨c₁⁻¹ * c₂, ?_⟩
        rw [mul_smul, ← h, inv_smul_smul]
      have ho : o₁ = o₂ := by
        rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
        exact Quotient.sound hrel
      subst ho
      have hc : (c₂⁻¹ * c₁) • Quotient.out o₁ = Quotient.out o₁ := by
        rw [mul_smul, h, inv_smul_smul]
      rw [c3_smul_nonConstTriple_eq_self_iff] at hc
      exact Prod.ext (inv_mul_eq_one.mp hc).symm rfl,
     by
      intro t
      let o : NonConstOrbit ι := Quotient.mk _ t
      have hrel : (MulAction.orbitRel C3 (NonConstTriple ι)).r t (Quotient.out o) :=
        Quotient.exact (Quotient.out_eq o).symm
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
      rcases hrel with ⟨c, hc⟩
      exact ⟨(c, o), hc⟩⟩

theorem three_mul_sum_orbit [Fintype ι] [Fintype (NonConstOrbit ι)] (F : NonConstTriple ι → ℕ)
    (hinv : ∀ (c : C3) (t : NonConstTriple ι), F (c • t) = F t) :
    3 * ∑ o : NonConstOrbit ι, F (Quotient.out o) = ∑ t : NonConstTriple ι, F t := by
  have h1 : ∑ t : NonConstTriple ι, F t =
      ∑ p : C3 × NonConstOrbit ι, F (c3ProdOrbitEquiv ι p) :=
    (Fintype.sum_equiv (c3ProdOrbitEquiv ι) _ _ (fun _ => rfl)).symm
  rw [h1, Fintype.sum_prod_type]
  have h2 : ∀ c : C3, ∑ o : NonConstOrbit ι, F (c3ProdOrbitEquiv ι (c, o)) =
      ∑ o : NonConstOrbit ι, F (Quotient.out o) := by
    intro c
    refine Finset.sum_congr rfl fun o _ => ?_
    exact hinv c (Quotient.out o)
  simp_rw [h2, Finset.sum_const, Finset.card_univ, card_C3, smul_eq_mul]

theorem three_mul_card_orbit_subtype [Fintype ι] (P : NonConstTriple ι → Prop)
    (hinv : ∀ (c : C3) (t : NonConstTriple ι), P (c • t) ↔ P t) :
    3 * Nat.card {o : NonConstOrbit ι // P (Quotient.out o)} =
      Nat.card {t : NonConstTriple ι // P t} := by
  let e : C3 × {o : NonConstOrbit ι // P (Quotient.out o)} ≃ {t : NonConstTriple ι // P t} :=
    { toFun := fun p => ⟨c3ProdOrbitEquiv ι (p.1, p.2.1), (hinv p.1 (Quotient.out p.2.1)).mpr p.2.2⟩
      invFun := fun t =>
        let p := (c3ProdOrbitEquiv ι).symm t.1
        ⟨p.1, ⟨p.2, by
          have hp : p.1 • Quotient.out p.2 = t.1 := (c3ProdOrbitEquiv ι).apply_symm_apply t.1
          exact (hinv p.1 (Quotient.out p.2)).mp (hp.symm ▸ t.2)⟩⟩
      left_inv := fun ⟨c, ⟨o, _⟩⟩ => by
        have h := (c3ProdOrbitEquiv ι).symm_apply_apply (c, o)
        ext
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      right_inv := fun ⟨t, _⟩ => by
        apply Subtype.ext
        exact (c3ProdOrbitEquiv ι).apply_symm_apply t }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := C3), card_C3]

end WreathOrbits

/-! ### 2. Explicit Matrix Representations `extMatHom` and `indMatHom` of `Wreath3 J` -/

section WreathReps

variable {J : Type*} [Group J] [Fintype J]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
variable (M : ∀ i, J →* Matrix (α i) (α i) ℂ)

/-- Helper equivalence `(ZMod 3 → β) ≃ β × β × β`. -/
def zmod3FunEquiv (β : Type*) : (ZMod 3 → β) ≃ β × β × β where
  toFun f := (f 0, f 1, f 2)
  invFun t r := if r = 0 then t.1 else if r = 1 then t.2.1 else t.2.2
  left_inv f := by
    funext r
    rcases zmod3_cases r with rfl | rfl | rfl
    · simp
    · have h10 : (1 : ZMod 3) ≠ 0 := by decide
      simp [h10]
    · have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have h21 : (2 : ZMod 3) ≠ 1 := by decide
      simp [h20, h21]
  right_inv := by
    rintro ⟨b₀, b₁, b₂⟩
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp [h10, h20, h21]

private theorem zmod3_prod (f : ZMod 3 → ℂ) : ∏ r : ZMod 3, f r = f 0 * f 1 * f 2 :=
  Fin.prod_univ_three f

/-- Tensor-power extension representation of `Wreath3 J` for a constant triple `(a, a, a)`,
twisted by the linear character `c ↦ ω^(ζ * toAdd c)` of `C_3`. -/
def extMatHom (a : ι) (ζ : ZMod 3) :
    Wreath3 J →* Matrix (ZMod 3 → α a) (ZMod 3 → α a) ℂ where
  toFun g := fun y x =>
    ω3Pow (ζ * Multiplicative.toAdd g.right) *
      ∏ r : ZMod 3, M a (g.left r) (y r) (x (r + Multiplicative.toAdd g.right))
  map_one' := by
    ext y x
    simp only [SemidirectProduct.one_left, SemidirectProduct.one_right, toAdd_one, mul_zero,
      ω3Pow_zero, one_mul, Pi.one_apply, map_one, add_zero, Matrix.one_apply]
    by_cases h : y = x
    · subst h; simp
    · have hex : ∃ r : ZMod 3, y r ≠ x r := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨r, hr⟩
      simp only [h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  map_mul' g₁ g₂ := by
    ext y x
    set k₁ := Multiplicative.toAdd g₁.right
    set k₂ := Multiplicative.toAdd g₂.right
    change ω3Pow (ζ * (k₁ + k₂)) *
        ∏ r : ZMod 3, M a (g₁.left r * g₂.left (r + k₁)) (y r) (x (r + (k₁ + k₂))) =
      ∑ z : ZMod 3 → α a,
        (ω3Pow (ζ * k₁) * ∏ r : ZMod 3, M a (g₁.left r) (y r) (z (r + k₁))) *
        (ω3Pow (ζ * k₂) * ∏ r : ZMod 3, M a (g₂.left r) (z r) (x (r + k₂)))
    rw [mul_add, ω3Pow_add]
    have hpull : ∀ z : ZMod 3 → α a,
        (ω3Pow (ζ * k₁) * ∏ r : ZMod 3, M a (g₁.left r) (y r) (z (r + k₁))) *
          (ω3Pow (ζ * k₂) * ∏ r : ZMod 3, M a (g₂.left r) (z r) (x (r + k₂))) =
        (ω3Pow (ζ * k₁) * ω3Pow (ζ * k₂)) *
          ((∏ r : ZMod 3, M a (g₁.left r) (y r) (z (r + k₁))) *
           (∏ r : ZMod 3, M a (g₂.left r) (z r) (x (r + k₂)))) := fun _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    have hshift : ∀ z : ZMod 3 → α a,
        ∏ r : ZMod 3, M a (g₂.left r) (z r) (x (r + k₂)) =
        ∏ r : ZMod 3, M a (g₂.left (r + k₁)) (z (r + k₁)) (x (r + (k₁ + k₂))) := by
      intro z
      refine (Fintype.prod_equiv (Equiv.addRight k₁) _ _ (fun r => ?_)).symm
      simp [add_assoc]
    simp_rw [hshift, ← Finset.prod_mul_distrib]
    have hsum_eq : ∑ z : ZMod 3 → α a,
          ∏ r : ZMod 3, M a (g₁.left r) (y r) (z (r + k₁)) *
            M a (g₂.left (r + k₁)) (z (r + k₁)) (x (r + (k₁ + k₂))) =
        ∑ w : ZMod 3 → α a,
          ∏ r : ZMod 3, M a (g₁.left r) (y r) (w r) *
            M a (g₂.left (r + k₁)) (w r) (x (r + (k₁ + k₂))) := by
      refine Fintype.sum_equiv
        { toFun := fun z r => z (r + k₁)
          invFun := fun w r => w (r - k₁)
          left_inv := fun z => by funext r; simp
          right_inv := fun w => by funext r; simp } _ _ (fun _ => rfl)
    rw [hsum_eq]
    have hps : ∏ r : ZMod 3, ∑ w : α a,
          M a (g₁.left r) (y r) w * M a (g₂.left (r + k₁)) w (x (r + (k₁ + k₂))) =
        ∑ w : ZMod 3 → α a, ∏ r : ZMod 3,
          M a (g₁.left r) (y r) (w r) * M a (g₂.left (r + k₁)) (w r) (x (r + (k₁ + k₂))) :=
      Fintype.prod_sum (fun r w =>
        M a (g₁.left r) (y r) w * M a (g₂.left (r + k₁)) w (x (r + (k₁ + k₂))))
    rw [← hps]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [map_mul, Matrix.mul_apply]

private theorem triple_sum_mul {R α β γ : Type*} [Semiring R] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → R) (g : β → R) (h : γ → R) :
    (∑ a : α, f a) * (∑ b : β, g b) * (∑ c : γ, h c) =
      ∑ a : α, ∑ b : β, ∑ c : γ, f a * g b * h c := by
  rw [Finset.sum_mul (s := Finset.univ) (f := f), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum (s := Finset.univ) (f := g), Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
/-- Trace of `extMatHom M a ζ` on base elements (`g.right = 1`). -/
theorem trace_extMatHom_of_right_eq_one (a : ι) (ζ : ZMod 3) (g : Wreath3 J) (hg : g.right = 1) :
    Matrix.trace (extMatHom M a ζ g) =
      Matrix.trace (M a (g.left 0)) * Matrix.trace (M a (g.left 1)) *
        Matrix.trace (M a (g.left 2)) := by
  change ∑ x : ZMod 3 → α a,
      ω3Pow (ζ * Multiplicative.toAdd g.right) *
        ∏ r : ZMod 3, M a (g.left r) (x r) (x (r + Multiplicative.toAdd g.right)) = _
  simp only [hg, toAdd_one, mul_zero, ω3Pow_zero, one_mul, add_zero]
  have hps : ∏ r : ZMod 3, ∑ x : α a, M a (g.left r) x x =
      ∑ x : ZMod 3 → α a, ∏ r : ZMod 3, M a (g.left r) (x r) (x r) :=
    Fintype.prod_sum (fun r x => M a (g.left r) x x)
  rw [← hps, zmod3_prod]
  rfl

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
/-- Trace of `extMatHom M a ζ` when `toAdd g.right = 1`. -/
theorem trace_extMatHom_of_toAdd_eq_one (a : ι) (ζ : ZMod 3) (g : Wreath3 J)
    (hg : Multiplicative.toAdd g.right = 1) :
    Matrix.trace (extMatHom M a ζ g) =
      ω3Pow ζ * Matrix.trace (M a (g.left 0 * g.left 1 * g.left 2)) := by
  change ∑ x : ZMod 3 → α a,
      ω3Pow (ζ * Multiplicative.toAdd g.right) *
        ∏ r : ZMod 3, M a (g.left r) (x r) (x (r + Multiplicative.toAdd g.right)) = _
  simp only [hg, mul_one, ← Finset.mul_sum]
  congr 1
  have heq : ∑ x : ZMod 3 → α a, ∏ r : ZMod 3, M a (g.left r) (x r) (x (r + 1)) =
      ∑ p : α a × α a × α a,
        M a (g.left 0) p.1 p.2.1 * M a (g.left 1) p.2.1 p.2.2 * M a (g.left 2) p.2.2 p.1 :=
    Fintype.sum_equiv (zmod3FunEquiv (α a)) _ _ (fun x => by
      rw [zmod3_prod]
      simp [zmod3FunEquiv, show (0 : ZMod 3) + 1 = 1 by decide,
        show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide])
  rw [heq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [map_mul, map_mul]
  change ∑ x₀ : α a, ∑ x₁ : α a, ∑ x₂ : α a,
      M a (g.left 0) x₀ x₁ * M a (g.left 1) x₁ x₂ * M a (g.left 2) x₂ x₀ =
    ∑ x₀ : α a, (M a (g.left 0) * M a (g.left 1) * M a (g.left 2)) x₀ x₀
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  simp only [Matrix.mul_apply]
  calc ∑ x₁ : α a, ∑ x₂ : α a,
        M a (g.left 0) x₀ x₁ * M a (g.left 1) x₁ x₂ * M a (g.left 2) x₂ x₀
      = ∑ x₂ : α a, ∑ x₁ : α a,
        M a (g.left 0) x₀ x₁ * M a (g.left 1) x₁ x₂ * M a (g.left 2) x₂ x₀ :=
        Finset.sum_comm
    _ = ∑ x₂ : α a, (∑ x₁ : α a, M a (g.left 0) x₀ x₁ * M a (g.left 1) x₁ x₂) *
          M a (g.left 2) x₂ x₀ :=
        Finset.sum_congr rfl fun x₂ _ => (Finset.sum_mul ..).symm

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
/-- Trace of `extMatHom M a ζ` when `toAdd g.right = 2`. -/
theorem trace_extMatHom_of_toAdd_eq_two (a : ι) (ζ : ZMod 3) (g : Wreath3 J)
    (hg : Multiplicative.toAdd g.right = 2) :
    Matrix.trace (extMatHom M a ζ g) =
      ω3Pow (ζ * 2) * Matrix.trace (M a (g.left 0 * g.left 2 * g.left 1)) := by
  change ∑ x : ZMod 3 → α a,
      ω3Pow (ζ * Multiplicative.toAdd g.right) *
        ∏ r : ZMod 3, M a (g.left r) (x r) (x (r + Multiplicative.toAdd g.right)) = _
  simp only [hg, ← Finset.mul_sum]
  congr 1
  have heq : ∑ x : ZMod 3 → α a, ∏ r : ZMod 3, M a (g.left r) (x r) (x (r + 2)) =
      ∑ p : α a × α a × α a,
        M a (g.left 0) p.1 p.2.2 * M a (g.left 1) p.2.1 p.1 * M a (g.left 2) p.2.2 p.2.1 :=
    Fintype.sum_equiv (zmod3FunEquiv (α a)) _ _ (fun x => by
      rw [zmod3_prod]
      simp [zmod3FunEquiv, show (0 : ZMod 3) + 2 = 2 by decide,
        show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide])
  rw [heq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [map_mul, map_mul]
  change ∑ x₀ : α a, ∑ x₁ : α a, ∑ x₂ : α a,
      M a (g.left 0) x₀ x₂ * M a (g.left 1) x₁ x₀ * M a (g.left 2) x₂ x₁ =
    ∑ x₀ : α a, (M a (g.left 0) * M a (g.left 2) * M a (g.left 1)) x₀ x₀
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₂ _ => by ring

/-- Induced representation of `Wreath3 J` from the outer tensor product `M (t 0) ⊗ M (t 1) ⊗ M (t 2)`
on the base `J^3`. -/
def indMatHom (t : ZMod 3 → ι) :
    Wreath3 J →* Matrix (ZMod 3 × (α (t 0) × α (t 1) × α (t 2)))
      (ZMod 3 × (α (t 0) × α (t 1) × α (t 2))) ℂ where
  toFun g := fun p q =>
    if p.1 = q.1 + Multiplicative.toAdd g.right then
      M (t 0) (g.left (0 - p.1)) p.2.1 q.2.1 *
      M (t 1) (g.left (1 - p.1)) p.2.2.1 q.2.2.1 *
      M (t 2) (g.left (2 - p.1)) p.2.2.2 q.2.2.2
    else 0
  map_one' := by
    ext ⟨s₁, y₀, y₁, y₂⟩ ⟨s₂, x₀, x₁, x₂⟩
    simp only [SemidirectProduct.one_left, SemidirectProduct.one_right, toAdd_one, add_zero,
      Pi.one_apply, map_one, Matrix.one_apply, Prod.mk.injEq]
    by_cases hs : s₁ = s₂ <;> by_cases h0 : y₀ = x₀ <;>
      by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂ <;>
      simp [hs, h0, h1, h2]
  map_mul' g₁ g₂ := by
    ext ⟨s₁, y₀, y₁, y₂⟩ ⟨s₂, x₀, x₁, x₂⟩
    set k₁ := Multiplicative.toAdd g₁.right
    set k₂ := Multiplicative.toAdd g₂.right
    change (if s₁ = s₂ + (k₁ + k₂) then
        M (t 0) (g₁.left (0 - s₁) * g₂.left (0 - s₁ + k₁)) y₀ x₀ *
        M (t 1) (g₁.left (1 - s₁) * g₂.left (1 - s₁ + k₁)) y₁ x₁ *
        M (t 2) (g₁.left (2 - s₁) * g₂.left (2 - s₁ + k₁)) y₂ x₂
      else 0) =
      ∑ p : ZMod 3 × (α (t 0) × α (t 1) × α (t 2)),
        (if s₁ = p.1 + k₁ then
          M (t 0) (g₁.left (0 - s₁)) y₀ p.2.1 *
          M (t 1) (g₁.left (1 - s₁)) y₁ p.2.2.1 *
          M (t 2) (g₁.left (2 - s₁)) y₂ p.2.2.2
        else 0) *
        (if p.1 = s₂ + k₂ then
          M (t 0) (g₂.left (0 - p.1)) p.2.1 x₀ *
          M (t 1) (g₂.left (1 - p.1)) p.2.2.1 x₁ *
          M (t 2) (g₂.left (2 - p.1)) p.2.2.2 x₂
        else 0)
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (s₁ - k₁)]
    · have hs1 : s₁ - k₁ + k₁ = s₁ := sub_add_cancel s₁ k₁
      have hiff : (s₁ - k₁ = s₂ + k₂) ↔ (s₁ = s₂ + (k₁ + k₂)) := by
        constructor
        · intro h; rw [← hs1, h]; ring
        · intro h; rw [h]; ring
      dsimp only
      by_cases hcond : s₁ = s₂ + (k₁ + k₂)
      · have hcond' : s₁ - k₁ = s₂ + k₂ := hiff.mpr hcond
        have heq0 : (0 : ZMod 3) - (s₁ - k₁) = (0 - s₁) + k₁ := by ring
        have heq1 : (1 : ZMod 3) - (s₁ - k₁) = (1 - s₁) + k₁ := by ring
        have heq2 : (2 : ZMod 3) - (s₁ - k₁) = (2 - s₁) + k₁ := by ring
        rw [ite_eq_left hcond]
        simp only [hs1, heq0, heq1, heq2, ↓reduceIte, map_mul, Fintype.sum_prod_type]
        simp only [hcond', ↓reduceIte, Matrix.mul_apply]
        rw [triple_sum_mul]
        refine Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun z₁ _ =>
          Finset.sum_congr rfl fun z₂ _ => by ring
      · have hcond' : s₁ - k₁ ≠ s₂ + k₂ := fun h => hcond (hiff.mp h)
        simp only [hcond, hcond', ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · intro s _ hs
      have hne : s₁ ≠ s + k₁ := fun h => hs (by rw [h]; ring)
      simp only [hne, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
/-- Exact trace formula for `indMatHom M t`. -/
theorem trace_indMatHom (t : ZMod 3 → ι) (g : Wreath3 J) :
    Matrix.trace (indMatHom M t g) =
      if g.right = 1 then
        ∑ s : ZMod 3,
          Matrix.trace (M (t 0) (g.left (0 - s))) *
          Matrix.trace (M (t 1) (g.left (1 - s))) *
          Matrix.trace (M (t 2) (g.left (2 - s)))
      else 0 := by
  change ∑ p : ZMod 3 × (α (t 0) × α (t 1) × α (t 2)),
      (if p.1 = p.1 + Multiplicative.toAdd g.right then
        M (t 0) (g.left (0 - p.1)) p.2.1 p.2.1 *
        M (t 1) (g.left (1 - p.1)) p.2.2.1 p.2.2.1 *
        M (t 2) (g.left (2 - p.1)) p.2.2.2 p.2.2.2
      else 0) = _
  rw [Fintype.sum_prod_type]
  by_cases hg : g.right = 1
  · simp only [hg, toAdd_one, add_zero, ↓reduceIte]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply]
    exact (triple_sum_mul _ _ _).symm
  · simp only [hg, ↓reduceIte]
    have hk : Multiplicative.toAdd g.right ≠ 0 := fun h =>
      hg (Multiplicative.toAdd.injective (by simpa using h))
    have hne : ∀ s : ZMod 3, s ≠ s + Multiplicative.toAdd g.right := fun s h =>
      hk (by have := eq_sub_of_add_eq' h.symm; simpa using this)
    simp [hne]

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
/-- Helper: cyclic rotation of the three factors inside a product over `ZMod 3`. -/
private theorem triple_prod_rotate (t : ZMod 3 → ι) (f : ZMod 3 → J) (k : ZMod 3) :
    Matrix.trace (M (t (0 + k)) (f 0)) *
      Matrix.trace (M (t (1 + k)) (f 1)) *
      Matrix.trace (M (t (2 + k)) (f 2)) =
    Matrix.trace (M (t 0) (f (0 - k))) *
      Matrix.trace (M (t 1) (f (1 - k))) *
      Matrix.trace (M (t 2) (f (2 - k))) := by
  rcases zmod3_cases k with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) + 0 = 0 by decide, show (1 : ZMod 3) + 0 = 1 by decide,
      show (2 : ZMod 3) + 0 = 2 by decide, show (0 : ZMod 3) - 0 = 0 by decide,
      show (1 : ZMod 3) - 0 = 1 by decide, show (2 : ZMod 3) - 0 = 2 by decide]
  · rw [show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide,
      show (1 : ZMod 3) - 1 = 0 by decide, show (2 : ZMod 3) - 1 = 1 by decide]
    ring
  · rw [show (0 : ZMod 3) + 2 = 2 by decide, show (1 : ZMod 3) + 2 = 0 by decide,
      show (2 : ZMod 3) + 2 = 1 by decide, show (0 : ZMod 3) - 2 = 1 by decide,
      show (1 : ZMod 3) - 2 = 2 by decide, show (2 : ZMod 3) - 2 = 0 by decide]
    ring

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
/-- The base trace sum of `indMatHom M t` is invariant under cyclic rotation of `t`. -/
theorem indBaseTrace_smul (c : C3) (t : NonConstTriple ι) (f : ZMod 3 → J) :
    (∑ s : ZMod 3,
      Matrix.trace (M ((c • t).1 0) (f (0 - s))) *
      Matrix.trace (M ((c • t).1 1) (f (1 - s))) *
      Matrix.trace (M ((c • t).1 2) (f (2 - s)))) =
    ∑ s : ZMod 3,
      Matrix.trace (M (t.1 0) (f (0 - s))) *
      Matrix.trace (M (t.1 1) (f (1 - s))) *
      Matrix.trace (M (t.1 2) (f (2 - s))) := by
  set k := Multiplicative.toAdd c
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ (fun s => ?_)
  change Matrix.trace (M (t.1 (0 + k)) (f (0 - s))) *
      Matrix.trace (M (t.1 (1 + k)) (f (1 - s))) *
      Matrix.trace (M (t.1 (2 + k)) (f (2 - s))) =
    Matrix.trace (M (t.1 0) (f (0 - (s + k)))) *
      Matrix.trace (M (t.1 1) (f (1 - (s + k)))) *
      Matrix.trace (M (t.1 2) (f (2 - (s + k))))
  have hrot := triple_prod_rotate M t.1 (fun r => f (r - s)) k
  have h0 : (0 : ZMod 3) - k - s = 0 - (s + k) := by ring
  have h1 : (1 : ZMod 3) - k - s = 1 - (s + k) := by ring
  have h2 : (2 : ZMod 3) - k - s = 2 - (s + k) := by ring
  simpa only [h0, h1, h2] using hrot

/-! ### 3. Complete Orthonormal Family and Base-Support Counting Formula for `Wreath3 J` -/

/-- Index type for all irreducible characters of `Wreath3 J`. -/
abbrev WreathIdx (ι : Type*) := (ι × ZMod 3) ⊕ NonConstOrbit ι

/-- Basis type for the `idx`-th irreducible representation of `Wreath3 J`. -/
abbrev WreathBasis (α : ι → Type) : WreathIdx ι → Type
  | Sum.inl (a, _) => ZMod 3 → α a
  | Sum.inr o =>
      ZMod 3 × (α ((Quotient.out o).1 0) × α ((Quotient.out o).1 1) × α ((Quotient.out o).1 2))

instance instFintypeWreathBasis (idx : WreathIdx ι) : Fintype (WreathBasis α idx) :=
  match idx with
  | Sum.inl (a, _) => inferInstanceAs (Fintype (ZMod 3 → α a))
  | Sum.inr o =>
      inferInstanceAs (Fintype (ZMod 3 ×
        (α ((Quotient.out o).1 0) × α ((Quotient.out o).1 1) × α ((Quotient.out o).1 2))))

instance instDecidableEqWreathBasis (idx : WreathIdx ι) : DecidableEq (WreathBasis α idx) :=
  match idx with
  | Sum.inl (a, _) => inferInstanceAs (DecidableEq (ZMod 3 → α a))
  | Sum.inr o =>
      inferInstanceAs (DecidableEq (ZMod 3 ×
        (α ((Quotient.out o).1 0) × α ((Quotient.out o).1 1) × α ((Quotient.out o).1 2))))

/-- The combined complete family of matrix representations of `Wreath3 J`. -/
def wreathMatHom (idx : WreathIdx ι) :
    Wreath3 J →* Matrix (WreathBasis α idx) (WreathBasis α idx) ℂ :=
  match idx with
  | Sum.inl (a, ζ) => extMatHom M a ζ
  | Sum.inr o => indMatHom M (Quotient.out o).1

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
theorem trace_wreathMatHom_inl (a : ι) (ζ : ZMod 3) (g : Wreath3 J) :
    Matrix.trace (wreathMatHom M (Sum.inl (a, ζ)) g) = Matrix.trace (extMatHom M a ζ g) := rfl

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
theorem trace_wreathMatHom_inr (o : NonConstOrbit ι) (g : Wreath3 J) :
    Matrix.trace (wreathMatHom M (Sum.inr o) g) = Matrix.trace (indMatHom M (Quotient.out o).1 g) := rfl

section Orthonormality

variable {M}

omit [Fintype ι] in
private theorem sum_mul_inv_eq
    (horth : ∀ i j : ι,
      charInner (fun x => Matrix.trace (M i x)) (fun x => Matrix.trace (M j x)) =
        if i = j then 1 else 0)
    (i j : ι) :
    ∑ x : J, Matrix.trace (M i x) * Matrix.trace (M j x⁻¹) =
      if i = j then (Fintype.card J : ℂ) else 0 := by
  have h := horth i j
  simp only [charInner, Nat.card_eq_fintype_card] at h
  have hne : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul := congrArg ((Fintype.card J : ℂ) * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
  simpa using hmul

omit [Fintype ι] in
private theorem sum_base_triple
    (horth : ∀ i j : ι,
      charInner (fun x => Matrix.trace (M i x)) (fun x => Matrix.trace (M j x)) =
        if i = j then 1 else 0)
    (a₀ a₁ a₂ b₀ b₁ b₂ : ι) :
    ∑ f : ZMod 3 → J,
      (Matrix.trace (M a₀ (f 0)) * Matrix.trace (M a₁ (f 1)) * Matrix.trace (M a₂ (f 2))) *
      (Matrix.trace (M b₀ (f 0)⁻¹) * Matrix.trace (M b₁ (f 1)⁻¹) * Matrix.trace (M b₂ (f 2)⁻¹)) =
    (if a₀ = b₀ then (Fintype.card J : ℂ) else 0) *
    (if a₁ = b₁ then (Fintype.card J : ℂ) else 0) *
    (if a₂ = b₂ then (Fintype.card J : ℂ) else 0) := by
  have heq : ∑ f : ZMod 3 → J,
        (Matrix.trace (M a₀ (f 0)) * Matrix.trace (M a₁ (f 1)) * Matrix.trace (M a₂ (f 2))) *
        (Matrix.trace (M b₀ (f 0)⁻¹) * Matrix.trace (M b₁ (f 1)⁻¹) * Matrix.trace (M b₂ (f 2)⁻¹)) =
      ∑ p : J × J × J,
        (Matrix.trace (M a₀ p.1) * Matrix.trace (M a₁ p.2.1) * Matrix.trace (M a₂ p.2.2)) *
        (Matrix.trace (M b₀ p.1⁻¹) * Matrix.trace (M b₁ p.2.1⁻¹) * Matrix.trace (M b₂ p.2.2⁻¹)) :=
    Fintype.sum_equiv (zmod3FunEquiv J) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [← sum_mul_inv_eq horth a₀ b₀, ← sum_mul_inv_eq horth a₁ b₁, ← sum_mul_inv_eq horth a₂ b₂]
  rw [triple_sum_mul]
  refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ =>
    Finset.sum_congr rfl fun x₂ _ => by ring

/-- Split a sum over `Wreath3 J` into `k : ZMod 3` and `f : ZMod 3 → J`. -/
private theorem sum_wreath3 (F : Wreath3 J → ℂ) :
    ∑ g : Wreath3 J, F g =
      ∑ k : ZMod 3, ∑ f : ZMod 3 → J, F ⟨f, Multiplicative.ofAdd k⟩ := by
  let e : Wreath3 J ≃ ZMod 3 × (ZMod 3 → J) :=
    { toFun := fun g => (Multiplicative.toAdd g.right, g.left)
      invFun := fun p => ⟨p.2, Multiplicative.ofAdd p.1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h := Fintype.sum_equiv e F (fun p => F ⟨p.2, Multiplicative.ofAdd p.1⟩) (fun ⟨_, _⟩ => rfl)
  rw [h, Fintype.sum_prod_type]

omit [Fintype J] in
private theorem wreath3_inv_zero (f : ZMod 3 → J) :
    (⟨f, Multiplicative.ofAdd 0⟩ : Wreath3 J)⁻¹ = ⟨fun r => (f r)⁻¹, 1⟩ := by
  apply SemidirectProduct.ext
  · funext r
    change (f (r + Multiplicative.toAdd (Multiplicative.ofAdd (0 : ZMod 3))⁻¹))⁻¹ = (f r)⁻¹
    simp
  · simp

omit [Fintype J] in
private theorem wreath3_inv_one (f : ZMod 3 → J) :
    (⟨f, Multiplicative.ofAdd 1⟩ : Wreath3 J)⁻¹ =
      ⟨fun r => (f (r + 2))⁻¹, Multiplicative.ofAdd 2⟩ := by
  apply SemidirectProduct.ext
  · funext r
    change (f (r + Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))⁻¹))⁻¹ =
      (f (r + 2))⁻¹
    rw [toAdd_inv, toAdd_ofAdd, show -(1 : ZMod 3) = 2 by decide]
  · change (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 2
    apply Multiplicative.toAdd.injective
    rw [toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
    decide

omit [Fintype J] in
private theorem wreath3_inv_two (f : ZMod 3 → J) :
    (⟨f, Multiplicative.ofAdd 2⟩ : Wreath3 J)⁻¹ =
      ⟨fun r => (f (r + 1))⁻¹, Multiplicative.ofAdd 1⟩ := by
  apply SemidirectProduct.ext
  · funext r
    change (f (r + Multiplicative.toAdd (Multiplicative.ofAdd (2 : ZMod 3))⁻¹))⁻¹ =
      (f (r + 1))⁻¹
    rw [toAdd_inv, toAdd_ofAdd, show -(2 : ZMod 3) = 1 by decide]
  · change (Multiplicative.ofAdd (2 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1
    apply Multiplicative.toAdd.injective
    rw [toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
    decide

omit [Fintype ι] in
private theorem charInner_ext_ext
    (horth : ∀ i j : ι,
      charInner (fun x => Matrix.trace (M i x)) (fun x => Matrix.trace (M j x)) =
        if i = j then 1 else 0)
    (a₁ a₂ : ι) (ζ₁ ζ₂ : ZMod 3) :
    charInner (fun g => Matrix.trace (extMatHom M a₁ ζ₁ g))
      (fun g => Matrix.trace (extMatHom M a₂ ζ₂ g)) =
      if (a₁, ζ₁) = (a₂, ζ₂) then 1 else 0 := by
  simp only [charInner, Nat.card_eq_fintype_card, card_wreath3, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow]
  rw [sum_wreath3]
  have h3sum : ∀ F : ZMod 3 → ℂ, ∑ k : ZMod 3, F k = F 0 + F 1 + F 2 := fun F =>
    Fin.sum_univ_three F
  rw [h3sum]
  have hterm0 : ∑ f : ZMod 3 → J,
      Matrix.trace (extMatHom M a₁ ζ₁ ⟨f, Multiplicative.ofAdd 0⟩) *
      Matrix.trace (extMatHom M a₂ ζ₂ ⟨f, Multiplicative.ofAdd 0⟩⁻¹) =
      if a₁ = a₂ then (Fintype.card J : ℂ) ^ 3 else 0 := by
    have htr : ∀ f : ZMod 3 → J,
        Matrix.trace (extMatHom M a₁ ζ₁ ⟨f, Multiplicative.ofAdd 0⟩) *
        Matrix.trace (extMatHom M a₂ ζ₂ ⟨f, Multiplicative.ofAdd 0⟩⁻¹) =
        (Matrix.trace (M a₁ (f 0)) * Matrix.trace (M a₁ (f 1)) * Matrix.trace (M a₁ (f 2))) *
        (Matrix.trace (M a₂ (f 0)⁻¹) * Matrix.trace (M a₂ (f 1)⁻¹) * Matrix.trace (M a₂ (f 2)⁻¹)) := by
      intro f
      rw [wreath3_inv_zero f, trace_extMatHom_of_right_eq_one M a₁ ζ₁ _ rfl,
        trace_extMatHom_of_right_eq_one M a₂ ζ₂ _ rfl]
    simp_rw [htr]
    rw [sum_base_triple horth a₁ a₁ a₁ a₂ a₂ a₂]
    split_ifs <;> ring
  have hterm1 : ∑ f : ZMod 3 → J,
      Matrix.trace (extMatHom M a₁ ζ₁ ⟨f, Multiplicative.ofAdd 1⟩) *
      Matrix.trace (extMatHom M a₂ ζ₂ ⟨f, Multiplicative.ofAdd 1⟩⁻¹) =
      ω3Pow (ζ₁ - ζ₂) * (if a₁ = a₂ then (Fintype.card J : ℂ) ^ 3 else 0) := by
    have htr : ∀ f : ZMod 3 → J,
        Matrix.trace (extMatHom M a₁ ζ₁ ⟨f, Multiplicative.ofAdd 1⟩) *
        Matrix.trace (extMatHom M a₂ ζ₂ ⟨f, Multiplicative.ofAdd 1⟩⁻¹) =
        ω3Pow (ζ₁ - ζ₂) *
          (Matrix.trace (M a₁ (f 0 * f 1 * f 2)) *
           Matrix.trace (M a₂ (f 0 * f 1 * f 2)⁻¹)) := by
      intro f
      rw [wreath3_inv_one f, trace_extMatHom_of_toAdd_eq_one M a₁ ζ₁ _ rfl,
        trace_extMatHom_of_toAdd_eq_two M a₂ ζ₂ _ rfl]
      have hprod : (f (0 + 2))⁻¹ * (f (2 + 2))⁻¹ * (f (1 + 2))⁻¹ = (f 0 * f 1 * f 2)⁻¹ := by
        rw [show (0 : ZMod 3) + 2 = 2 by decide, show (2 : ZMod 3) + 2 = 1 by decide,
          show (1 : ZMod 3) + 2 = 0 by decide]
        group
      have hω : ω3Pow ζ₁ * ω3Pow (ζ₂ * 2) = ω3Pow (ζ₁ - ζ₂) := by
        rw [← ω3Pow_add]
        congr 1
        rw [show (2 : ZMod 3) = -1 by decide]
        ring
      change (ω3Pow ζ₁ * Matrix.trace (M a₁ (f 0 * f 1 * f 2))) *
          (ω3Pow (ζ₂ * 2) * Matrix.trace (M a₂ ((f (0 + 2))⁻¹ * (f (2 + 2))⁻¹ * (f (1 + 2))⁻¹))) = _
      rw [hprod]
      linear_combination (Matrix.trace (M a₁ (f 0 * f 1 * f 2)) *
        Matrix.trace (M a₂ (f 0 * f 1 * f 2)⁻¹)) * hω
    simp_rw [htr, ← Finset.mul_sum]
    congr 1
    have heq : ∑ f : ZMod 3 → J,
          Matrix.trace (M a₁ (f 0 * f 1 * f 2)) * Matrix.trace (M a₂ (f 0 * f 1 * f 2)⁻¹) =
        ∑ p : J × J × J,
          Matrix.trace (M a₁ (p.1 * p.2.1 * p.2.2)) * Matrix.trace (M a₂ (p.1 * p.2.1 * p.2.2)⁻¹) :=
      Fintype.sum_equiv (zmod3FunEquiv J) _ _ (fun _ => rfl)
    rw [heq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ x₀ x₁ : J,
        ∑ x₂ : J, Matrix.trace (M a₁ (x₀ * x₁ * x₂)) * Matrix.trace (M a₂ (x₀ * x₁ * x₂)⁻¹) =
        if a₁ = a₂ then (Fintype.card J : ℂ) else 0 := by
      intro x₀ x₁
      have heq2 : ∑ x₂ : J,
            Matrix.trace (M a₁ (x₀ * x₁ * x₂)) * Matrix.trace (M a₂ (x₀ * x₁ * x₂)⁻¹) =
          ∑ h : J, Matrix.trace (M a₁ h) * Matrix.trace (M a₂ h⁻¹) :=
        Fintype.sum_equiv (Equiv.mulLeft (x₀ * x₁)) _ _ (fun _ => rfl)
      rw [heq2]
      exact sum_mul_inv_eq horth a₁ a₂
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split_ifs <;> ring
  have hterm2 : ∑ f : ZMod 3 → J,
      Matrix.trace (extMatHom M a₁ ζ₁ ⟨f, Multiplicative.ofAdd 2⟩) *
      Matrix.trace (extMatHom M a₂ ζ₂ ⟨f, Multiplicative.ofAdd 2⟩⁻¹) =
      ω3Pow ((ζ₁ - ζ₂) * 2) * (if a₁ = a₂ then (Fintype.card J : ℂ) ^ 3 else 0) := by
    have htr : ∀ f : ZMod 3 → J,
        Matrix.trace (extMatHom M a₁ ζ₁ ⟨f, Multiplicative.ofAdd 2⟩) *
        Matrix.trace (extMatHom M a₂ ζ₂ ⟨f, Multiplicative.ofAdd 2⟩⁻¹) =
        ω3Pow ((ζ₁ - ζ₂) * 2) *
          (Matrix.trace (M a₁ (f 0 * f 2 * f 1)) *
           Matrix.trace (M a₂ (f 0 * f 2 * f 1)⁻¹)) := by
      intro f
      rw [wreath3_inv_two f, trace_extMatHom_of_toAdd_eq_two M a₁ ζ₁ _ rfl,
        trace_extMatHom_of_toAdd_eq_one M a₂ ζ₂ _ rfl]
      have hprod : (f (0 + 1))⁻¹ * (f (1 + 1))⁻¹ * (f (2 + 1))⁻¹ = (f 0 * f 2 * f 1)⁻¹ := by
        rw [show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
          show (2 : ZMod 3) + 1 = 0 by decide]
        group
      have hω : ω3Pow (ζ₁ * 2) * ω3Pow ζ₂ = ω3Pow ((ζ₁ - ζ₂) * 2) := by
        rw [← ω3Pow_add]
        congr 1
        rw [show (2 : ZMod 3) = -1 by decide]
        ring
      change (ω3Pow (ζ₁ * 2) * Matrix.trace (M a₁ (f 0 * f 2 * f 1))) *
          (ω3Pow ζ₂ * Matrix.trace (M a₂ ((f (0 + 1))⁻¹ * (f (1 + 1))⁻¹ * (f (2 + 1))⁻¹))) = _
      rw [hprod]
      linear_combination (Matrix.trace (M a₁ (f 0 * f 2 * f 1)) *
        Matrix.trace (M a₂ (f 0 * f 2 * f 1)⁻¹)) * hω
    simp_rw [htr, ← Finset.mul_sum]
    congr 1
    have heq : ∑ f : ZMod 3 → J,
          Matrix.trace (M a₁ (f 0 * f 2 * f 1)) * Matrix.trace (M a₂ (f 0 * f 2 * f 1)⁻¹) =
        ∑ p : J × J × J,
          Matrix.trace (M a₁ (p.1 * p.2.2 * p.2.1)) * Matrix.trace (M a₂ (p.1 * p.2.2 * p.2.1)⁻¹) :=
      Fintype.sum_equiv (zmod3FunEquiv J) _ _ (fun _ => rfl)
    rw [heq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hswap : ∑ x₀ : J, ∑ x₁ : J, ∑ x₂ : J,
          Matrix.trace (M a₁ (x₀ * x₂ * x₁)) * Matrix.trace (M a₂ (x₀ * x₂ * x₁)⁻¹) =
        ∑ x₀ : J, ∑ x₂ : J, ∑ x₁ : J,
          Matrix.trace (M a₁ (x₀ * x₂ * x₁)) * Matrix.trace (M a₂ (x₀ * x₂ * x₁)⁻¹) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ x₀ x₂ : J,
        ∑ x₁ : J, Matrix.trace (M a₁ (x₀ * x₂ * x₁)) * Matrix.trace (M a₂ (x₀ * x₂ * x₁)⁻¹) =
        if a₁ = a₂ then (Fintype.card J : ℂ) else 0 := by
      intro x₀ x₂
      have heq2 : ∑ x₁ : J,
            Matrix.trace (M a₁ (x₀ * x₂ * x₁)) * Matrix.trace (M a₂ (x₀ * x₂ * x₁)⁻¹) =
          ∑ h : J, Matrix.trace (M a₁ h) * Matrix.trace (M a₂ h⁻¹) :=
        Fintype.sum_equiv (Equiv.mulLeft (x₀ * x₂)) _ _ (fun _ => rfl)
      rw [heq2]
      exact sum_mul_inv_eq horth a₁ a₂
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split_ifs <;> ring
  rw [hterm0, hterm1, hterm2]
  have hsumω : (1 : ℂ) + ω3Pow (ζ₁ - ζ₂) + ω3Pow ((ζ₁ - ζ₂) * 2) =
      if ζ₁ = ζ₂ then 3 else 0 := by
    have h := sum_ω3Pow (ζ₁ - ζ₂)
    rw [h3sum] at h
    simp only [mul_zero, ω3Pow_zero, mul_one, sub_eq_zero] at h
    exact h
  have hfac :
      (if a₁ = a₂ then (Fintype.card J : ℂ) ^ 3 else 0) +
        ω3Pow (ζ₁ - ζ₂) * (if a₁ = a₂ then (Fintype.card J : ℂ) ^ 3 else 0) +
        ω3Pow ((ζ₁ - ζ₂) * 2) * (if a₁ = a₂ then (Fintype.card J : ℂ) ^ 3 else 0) =
      (1 + ω3Pow (ζ₁ - ζ₂) + ω3Pow ((ζ₁ - ζ₂) * 2)) *
        (if a₁ = a₂ then (Fintype.card J : ℂ) ^ 3 else 0) := by ring
  rw [hfac, hsumω]
  have hJ : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases ha : a₁ = a₂ <;> by_cases hζ : ζ₁ = ζ₂
  · subst ha; subst hζ
    simp only [↓reduceIte]
    have hne : (3 : ℂ) * (Fintype.card J : ℂ) ^ 3 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 3 hJ)
    exact inv_mul_cancel₀ hne
  · simp [ha, hζ]
  · simp [ha, hζ]
  · simp [ha, hζ]

omit [Fintype ι] in
private theorem charInner_ext_ind
    (horth : ∀ i j : ι,
      charInner (fun x => Matrix.trace (M i x)) (fun x => Matrix.trace (M j x)) =
        if i = j then 1 else 0)
    (a : ι) (ζ : ZMod 3) (t : NonConstTriple ι) :
    charInner (fun g => Matrix.trace (extMatHom M a ζ g))
      (fun g => Matrix.trace (indMatHom M t.1 g)) = 0 := by
  simp only [charInner]
  rw [sum_wreath3]
  have hzero : ∀ k : ZMod 3, k ≠ 0 →
      ∑ f : ZMod 3 → J,
        Matrix.trace (extMatHom M a ζ ⟨f, Multiplicative.ofAdd k⟩) *
        Matrix.trace (indMatHom M t.1 ⟨f, Multiplicative.ofAdd k⟩⁻¹) = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [trace_indMatHom]
    have hne : (⟨f, Multiplicative.ofAdd k⟩ : Wreath3 J)⁻¹.right ≠ 1 := by
      change (Multiplicative.ofAdd k)⁻¹ ≠ 1
      intro h
      exact hk (Multiplicative.ofAdd.injective (inv_eq_one.mp h))
    rw [ite_eq_right hne, mul_zero]
  rw [Finset.sum_eq_single (0 : ZMod 3) (fun k _ hk => hzero k hk) (fun h => (h (Finset.mem_univ _)).elim)]
  have hbase : ∑ f : ZMod 3 → J,
      Matrix.trace (extMatHom M a ζ ⟨f, Multiplicative.ofAdd 0⟩) *
      Matrix.trace (indMatHom M t.1 ⟨f, Multiplicative.ofAdd 0⟩⁻¹) = 0 := by
    have htr : ∀ f : ZMod 3 → J,
        Matrix.trace (extMatHom M a ζ ⟨f, Multiplicative.ofAdd 0⟩) *
        Matrix.trace (indMatHom M t.1 ⟨f, Multiplicative.ofAdd 0⟩⁻¹) =
        ∑ s : ZMod 3,
          (Matrix.trace (M a (f 0)) * Matrix.trace (M a (f 1)) * Matrix.trace (M a (f 2))) *
          (Matrix.trace (M (t.1 (0 + s)) (f 0)⁻¹) *
           Matrix.trace (M (t.1 (1 + s)) (f 1)⁻¹) *
           Matrix.trace (M (t.1 (2 + s)) (f 2)⁻¹)) := by
      intro f
      rw [wreath3_inv_zero f, trace_extMatHom_of_right_eq_one M a ζ _ rfl, trace_indMatHom]
      simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      exact (triple_prod_rotate M t.1 (fun r => (f r)⁻¹) s).symm
    simp_rw [htr]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [sum_base_triple horth a a a (t.1 (0 + s)) (t.1 (1 + s)) (t.1 (2 + s))]
    by_cases h0 : a = t.1 (0 + s)
    · by_cases h1 : a = t.1 (1 + s)
      · by_cases h2 : a = t.1 (2 + s)
        · exfalso
          have hc : (Multiplicative.ofAdd s • t).1 0 = (Multiplicative.ofAdd s • t).1 1 ∧
              (Multiplicative.ofAdd s • t).1 1 = (Multiplicative.ofAdd s • t).1 2 :=
            ⟨h0.symm.trans h1, h1.symm.trans h2⟩
          exact (Multiplicative.ofAdd s • t).2 hc
        · simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, mul_zero, zero_mul]
    · simp only [h0, ↓reduceIte, zero_mul]
  rw [hbase, mul_zero]

omit [Fintype ι] in
private theorem charInner_ind_ind
    (horth : ∀ i j : ι,
      charInner (fun x => Matrix.trace (M i x)) (fun x => Matrix.trace (M j x)) =
        if i = j then 1 else 0)
    (o₁ o₂ : NonConstOrbit ι) :
    charInner (fun g => Matrix.trace (indMatHom M (Quotient.out o₁).1 g))
      (fun g => Matrix.trace (indMatHom M (Quotient.out o₂).1 g)) =
      if o₁ = o₂ then 1 else 0 := by
  set t₁ := Quotient.out o₁
  set t₂ := Quotient.out o₂
  simp only [charInner, Nat.card_eq_fintype_card, card_wreath3, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow]
  rw [sum_wreath3]
  have hzero : ∀ k : ZMod 3, k ≠ 0 →
      ∑ f : ZMod 3 → J,
        Matrix.trace (indMatHom M t₁.1 ⟨f, Multiplicative.ofAdd k⟩) *
        Matrix.trace (indMatHom M t₂.1 ⟨f, Multiplicative.ofAdd k⟩⁻¹) = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [trace_indMatHom]
    have hne : (⟨f, Multiplicative.ofAdd k⟩ : Wreath3 J).right ≠ 1 := fun h =>
      hk (Multiplicative.ofAdd.injective h)
    simp [hne]
  rw [Finset.sum_eq_single (0 : ZMod 3) (fun k _ hk => hzero k hk) (fun h => (h (Finset.mem_univ _)).elim)]
  have htr : ∀ f : ZMod 3 → J,
      Matrix.trace (indMatHom M t₁.1 ⟨f, Multiplicative.ofAdd 0⟩) *
      Matrix.trace (indMatHom M t₂.1 ⟨f, Multiplicative.ofAdd 0⟩⁻¹) =
      ∑ s₁ : ZMod 3, ∑ s₂ : ZMod 3,
        (Matrix.trace (M (t₁.1 (0 + s₁)) (f 0)) *
         Matrix.trace (M (t₁.1 (1 + s₁)) (f 1)) *
         Matrix.trace (M (t₁.1 (2 + s₁)) (f 2))) *
        (Matrix.trace (M (t₂.1 (0 + s₂)) (f 0)⁻¹) *
         Matrix.trace (M (t₂.1 (1 + s₂)) (f 1)⁻¹) *
         Matrix.trace (M (t₂.1 (2 + s₂)) (f 2)⁻¹)) := by
    intro f
    rw [wreath3_inv_zero f, trace_indMatHom, trace_indMatHom]
    simp only [ofAdd_zero, ↓reduceIte]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    change (Matrix.trace (M (t₁.1 0) (f (0 - s₁))) *
        Matrix.trace (M (t₁.1 1) (f (1 - s₁))) *
        Matrix.trace (M (t₁.1 2) (f (2 - s₁)))) *
      (Matrix.trace (M (t₂.1 0) (f (0 - s₂))⁻¹) *
        Matrix.trace (M (t₂.1 1) (f (1 - s₂))⁻¹) *
        Matrix.trace (M (t₂.1 2) (f (2 - s₂))⁻¹)) = _
    rw [← triple_prod_rotate M t₁.1 f s₁, ← triple_prod_rotate M t₂.1 (fun r => (f r)⁻¹) s₂]
  simp_rw [htr]
  rw [Finset.sum_comm]
  have hswap : ∀ s₁ : ZMod 3,
      (∑ f : ZMod 3 → J, ∑ s₂ : ZMod 3,
        (Matrix.trace (M (t₁.1 (0 + s₁)) (f 0)) *
         Matrix.trace (M (t₁.1 (1 + s₁)) (f 1)) *
         Matrix.trace (M (t₁.1 (2 + s₁)) (f 2))) *
        (Matrix.trace (M (t₂.1 (0 + s₂)) (f 0)⁻¹) *
         Matrix.trace (M (t₂.1 (1 + s₂)) (f 1)⁻¹) *
         Matrix.trace (M (t₂.1 (2 + s₂)) (f 2)⁻¹))) =
      ∑ s₂ : ZMod 3,
        if Multiplicative.ofAdd s₁ • t₁ = Multiplicative.ofAdd s₂ • t₂ then
          (Fintype.card J : ℂ) ^ 3
        else 0 := by
    intro s₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [sum_base_triple horth (t₁.1 (0 + s₁)) (t₁.1 (1 + s₁)) (t₁.1 (2 + s₁))
      (t₂.1 (0 + s₂)) (t₂.1 (1 + s₂)) (t₂.1 (2 + s₂))]
    have hiff : (Multiplicative.ofAdd s₁ • t₁ = Multiplicative.ofAdd s₂ • t₂) ↔
        (t₁.1 (0 + s₁) = t₂.1 (0 + s₂) ∧ t₁.1 (1 + s₁) = t₂.1 (1 + s₂) ∧
          t₁.1 (2 + s₁) = t₂.1 (2 + s₂)) := by
      constructor
      · intro h
        exact ⟨congrArg (fun x : NonConstTriple ι => x.1 0) h,
          congrArg (fun x : NonConstTriple ι => x.1 1) h,
          congrArg (fun x : NonConstTriple ι => x.1 2) h⟩
      · rintro ⟨h0, h1, h2⟩
        apply Subtype.ext
        funext r
        rcases zmod3_cases r with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2
    by_cases h : Multiplicative.ofAdd s₁ • t₁ = Multiplicative.ofAdd s₂ • t₂
    · obtain ⟨h0, h1, h2⟩ := hiff.mp h
      simp only [h, h0, h1, h2, ↓reduceIte]
      ring
    · simp only [h, ↓reduceIte]
      by_cases h0 : t₁.1 (0 + s₁) = t₂.1 (0 + s₂)
      · by_cases h1 : t₁.1 (1 + s₁) = t₂.1 (1 + s₂)
        · have h2 : t₁.1 (2 + s₁) ≠ t₂.1 (2 + s₂) := fun h2 => h (hiff.mpr ⟨h0, h1, h2⟩)
          simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, mul_zero, zero_mul]
      · simp only [h0, ↓reduceIte, zero_mul]
  simp_rw [hswap]
  by_cases ho : o₁ = o₂
  · subst ho
    simp only [↓reduceIte]
    rw [show t₂ = t₁ from rfl]
    have hdiag : ∀ s₁ s₂ : ZMod 3,
        (Multiplicative.ofAdd s₁ • t₁ = Multiplicative.ofAdd s₂ • t₁) ↔ s₁ = s₂ := by
      intro s₁ s₂
      constructor
      · intro h
        have h1 : ((Multiplicative.ofAdd s₂)⁻¹ * Multiplicative.ofAdd s₁) • t₁ = t₁ := by
          rw [mul_smul, h, inv_smul_smul]
        rw [c3_smul_nonConstTriple_eq_self_iff] at h1
        exact Multiplicative.ofAdd.injective (inv_mul_eq_one.mp h1).symm
      · rintro rfl; rfl
    simp_rw [hdiag]
    have hsum : ∑ s₁ : ZMod 3, ∑ s₂ : ZMod 3,
        (if s₁ = s₂ then (Fintype.card J : ℂ) ^ 3 else 0) =
        3 * (Fintype.card J : ℂ) ^ 3 := by
      simp [Finset.sum_ite_eq, Finset.sum_const, ZMod.card]
    rw [hsum]
    have hJ : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hne : (3 : ℂ) * (Fintype.card J : ℂ) ^ 3 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 3 hJ)
    exact inv_mul_cancel₀ hne
  · simp only [ho, ↓reduceIte]
    have hnone : ∀ s₁ s₂ : ZMod 3,
        Multiplicative.ofAdd s₁ • t₁ ≠ Multiplicative.ofAdd s₂ • t₂ := by
      intro s₁ s₂ h
      apply ho
      have hrel : (MulAction.orbitRel C3 (NonConstTriple ι)).r t₁ t₂ := by
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        refine ⟨(Multiplicative.ofAdd s₁)⁻¹ * Multiplicative.ofAdd s₂, ?_⟩
        rw [mul_smul, ← h, inv_smul_smul]
      rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
      exact Quotient.sound hrel
    simp [hnone]

omit [Fintype ι] in
/-- Combined orthonormality of `wreathMatHom M` on `Wreath3 J`. -/
theorem wreathMatHom_orthonormal
    (horth : ∀ i j : ι,
      charInner (fun x => Matrix.trace (M i x)) (fun x => Matrix.trace (M j x)) =
        if i = j then 1 else 0)
    (idx₁ idx₂ : WreathIdx ι) :
    charInner (fun g => Matrix.trace (wreathMatHom M idx₁ g))
      (fun g => Matrix.trace (wreathMatHom M idx₂ g)) =
      if idx₁ = idx₂ then 1 else 0 := by
  cases idx₁ with
  | inl p₁ =>
    cases idx₂ with
    | inl p₂ =>
      rcases p₁ with ⟨a₁, ζ₁⟩
      rcases p₂ with ⟨a₂, ζ₂⟩
      simp only [Sum.inl.injEq]
      exact charInner_ext_ext horth a₁ a₂ ζ₁ ζ₂
    | inr o₂ =>
      rcases p₁ with ⟨a₁, ζ₁⟩
      simp only [reduceCtorEq, ↓reduceIte]
      exact charInner_ext_ind horth a₁ ζ₁ (Quotient.out o₂)
  | inr o₁ =>
    cases idx₂ with
    | inl p₂ =>
      rcases p₂ with ⟨a₂, ζ₂⟩
      rw [charInner_symm]
      simp only [reduceCtorEq, ↓reduceIte]
      exact charInner_ext_ind horth a₂ ζ₂ (Quotient.out o₁)
    | inr o₂ =>
      simp only [Sum.inr.injEq]
      exact charInner_ind_ind horth o₁ o₂

end Orthonormality

omit [Fintype ι] [DecidableEq ι] in
private theorem nat_triple_rotate (d : ι → ℕ) (t : ZMod 3 → ι) (k : ZMod 3) :
    d (t (0 + k)) * d (t (1 + k)) * d (t (2 + k)) = d (t 0) * d (t 1) * d (t 2) := by
  rcases zmod3_cases k with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) + 0 = 0 by decide, show (1 : ZMod 3) + 0 = 1 by decide,
      show (2 : ZMod 3) + 0 = 2 by decide]
  · rw [show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide]; ring
  · rw [show (0 : ZMod 3) + 2 = 2 by decide, show (1 : ZMod 3) + 2 = 0 by decide,
      show (2 : ZMod 3) + 2 = 1 by decide]; ring

omit [∀ i, DecidableEq (α i)] in
/-- Sum-of-squares identity `∑ idx, |WreathBasis α idx|^2 = |Wreath3 J|`. -/
theorem sum_sq_card_wreathBasis [Fintype (NonConstOrbit ι)]
    (hsum : ∑ a : ι, (Fintype.card (α a)) ^ 2 = Fintype.card J) :
    ∑ idx : WreathIdx ι, (Fintype.card (WreathBasis α idx)) ^ 2 = Fintype.card (Wreath3 J) := by
  rw [Fintype.sum_sum_type, card_wreath3]
  let d : ι → ℕ := fun a => (Fintype.card (α a)) ^ 2
  have hleft : ∑ p : ι × ZMod 3, (Fintype.card (WreathBasis α (Sum.inl p))) ^ 2 =
      3 * ∑ a : ι, (Fintype.card (α a)) ^ 6 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : ι,
        ∑ _ζ : ZMod 3, (Fintype.card (WreathBasis α (Sum.inl (a, _ζ)))) ^ 2 =
          3 * (Fintype.card (α a)) ^ 6 := by
      intro a
      have h1 : ∀ ζ : ZMod 3,
          (Fintype.card (WreathBasis α (Sum.inl (a, ζ)))) ^ 2 = (Fintype.card (α a)) ^ 6 := by
        intro ζ
        change (Fintype.card (ZMod 3 → α a)) ^ 2 = _
        rw [Fintype.card_fun, ZMod.card]; ring
      simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  have hright : ∑ o : NonConstOrbit ι, (Fintype.card (WreathBasis α (Sum.inr o))) ^ 2 =
      3 * ∑ t : NonConstTriple ι, d (t.1 0) * d (t.1 1) * d (t.1 2) := by
    let F : NonConstTriple ι → ℕ := fun t => d (t.1 0) * d (t.1 1) * d (t.1 2)
    have hFinv : ∀ (c : C3) (t : NonConstTriple ι), F (c • t) = F t :=
      fun c t => nat_triple_rotate d t.1 (Multiplicative.toAdd c)
    have hcard : ∀ o : NonConstOrbit ι,
        (Fintype.card (WreathBasis α (Sum.inr o))) ^ 2 = 9 * F (Quotient.out o) := by
      intro o
      set t := (Quotient.out o).1
      change (Fintype.card (ZMod 3 × (α (t 0) × α (t 1) × α (t 2)))) ^ 2 = _
      simp only [Fintype.card_prod, ZMod.card, F, d]
      ring
    simp_rw [hcard, ← Finset.mul_sum]
    have h3 := three_mul_sum_orbit F hFinv
    change 9 * ∑ o : NonConstOrbit ι, F (Quotient.out o) = 3 * ∑ t : NonConstTriple ι, F t
    rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_assoc, h3]
    exact congrArg (3 * ·)
      (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl)
  have hall : (∑ t : ZMod 3 → ι, d (t 0) * d (t 1) * d (t 2)) = (Fintype.card J) ^ 3 := by
    have heq : ∑ t : ZMod 3 → ι, d (t 0) * d (t 1) * d (t 2) =
        ∑ p : ι × ι × ι, d p.1 * d p.2.1 * d p.2.2 :=
      Fintype.sum_equiv (zmod3FunEquiv ι) _ _ (fun _ => rfl)
    rw [heq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hdsum : ∑ a : ι, d a = Fintype.card J := hsum
    rw [← hdsum]
    calc ∑ a₀ : ι, ∑ a₁ : ι, ∑ a₂ : ι, d a₀ * d a₁ * d a₂
        = (∑ a₀ : ι, d a₀) * (∑ a₁ : ι, d a₁) * (∑ a₂ : ι, d a₂) :=
          (triple_sum_mul d d d).symm
      _ = (∑ a : ι, d a) ^ 3 := by ring
  have hsplit : (∑ t : ZMod 3 → ι, d (t 0) * d (t 1) * d (t 2)) =
      (∑ a : ι, (Fintype.card (α a)) ^ 6) +
      (∑ t : NonConstTriple ι, d (t.1 0) * d (t.1 1) * d (t.1 2)) := by
    let P : (ZMod 3 → ι) → Prop := fun t => t 0 = t 1 ∧ t 1 = t 2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    congr 1
    · refine Finset.sum_bij (fun t _ => t 0)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ h0 => by
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          funext r
          rcases zmod3_cases r with rfl | rfl | rfl
          · exact h0
          · rw [← h1.1, ← h2.1, h0]
          · rw [← h1.2, ← h1.1, ← h2.2, ← h2.1, h0])
        (fun a _ => ⟨fun _ => a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩, rfl⟩)
        (fun t ht => by
          have h := (Finset.mem_filter.mp ht).2
          simp only [d, ← h.2, ← h.1]; ring)
    · exact Finset.sum_subtype (Finset.univ.filter fun t : ZMod 3 → ι => ¬ P t)
        (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun t => d (t 0) * d (t 1) * d (t 2))
  rw [hleft, hright]
  linarith

/-- **Quotient-Free Wreath Base-Support Counting Theorem**:
For any subset `S ⊆ ZMod 3 → J` embedded into the base of `Wreath3 J`,
`3 * |Irr_X(Wreath3 J)| = 9 * |constant active| + |nonconstant active triples|`. -/
theorem three_mul_card_IrrX_wreath3_base
    (horth : ∀ i j : ι,
      charInner (fun x => Matrix.trace (M i x)) (fun x => Matrix.trace (M j x)) =
        if i = j then 1 else 0)
    (hsum : ∑ a : ι, (Fintype.card (α a)) ^ 2 = Fintype.card J)
    (S : Set (ZMod 3 → J)) :
    3 * Nat.card (IrrX (Wreath3 J) {g : Wreath3 J | g.right = 1 ∧ g.left ∈ S}) =
      9 * Nat.card {a : ι // ∃ f ∈ S,
        Matrix.trace (M a (f 0)) * Matrix.trace (M a (f 1)) * Matrix.trace (M a (f 2)) ≠ 0} +
      Nat.card {t : NonConstTriple ι // ∃ f ∈ S,
        ∑ s : ZMod 3,
          Matrix.trace (M (t.1 0) (f (0 - s))) *
          Matrix.trace (M (t.1 1) (f (1 - s))) *
          Matrix.trace (M (t.1 2) (f (2 - s))) ≠ 0} := by
  let X : Set (Wreath3 J) := {g : Wreath3 J | g.right = 1 ∧ g.left ∈ S}
  have hmain := card_IrrX_of_complete_orthonormal (G := Wreath3 J) (WreathBasis α)
    (wreathMatHom M) (wreathMatHom_orthonormal horth) (sum_sq_card_wreathBasis hsum) X
  rw [hmain.2.2]
  let PConst : ι → Prop := fun a =>
    ∃ f ∈ S, Matrix.trace (M a (f 0)) * Matrix.trace (M a (f 1)) * Matrix.trace (M a (f 2)) ≠ 0
  let PNonConst : NonConstTriple ι → Prop := fun t =>
    ∃ f ∈ S, ∑ s : ZMod 3,
      Matrix.trace (M (t.1 0) (f (0 - s))) *
      Matrix.trace (M (t.1 1) (f (1 - s))) *
      Matrix.trace (M (t.1 2) (f (2 - s))) ≠ 0
  have hL : ∀ (a : ι) (ζ : ZMod 3),
      (∃ x ∈ X, Matrix.trace (wreathMatHom M (Sum.inl (a, ζ)) x) ≠ 0) ↔ PConst a := by
    intro a ζ
    constructor
    · rintro ⟨g, ⟨hg1, hgS⟩, hne⟩
      refine ⟨g.left, hgS, ?_⟩
      rw [trace_wreathMatHom_inl, trace_extMatHom_of_right_eq_one M a ζ g hg1] at hne
      exact hne
    · rintro ⟨f, hfS, hne⟩
      refine ⟨⟨f, 1⟩, ⟨rfl, hfS⟩, ?_⟩
      rw [trace_wreathMatHom_inl, trace_extMatHom_of_right_eq_one M a ζ ⟨f, 1⟩ rfl]
      exact hne
  have hR : ∀ o : NonConstOrbit ι,
      (∃ x ∈ X, Matrix.trace (wreathMatHom M (Sum.inr o) x) ≠ 0) ↔
        PNonConst (Quotient.out o) := by
    intro o
    constructor
    · rintro ⟨g, ⟨hg1, hgS⟩, hne⟩
      refine ⟨g.left, hgS, ?_⟩
      rw [trace_wreathMatHom_inr, trace_indMatHom, ite_eq_left hg1] at hne
      exact hne
    · rintro ⟨f, hfS, hne⟩
      refine ⟨⟨f, 1⟩, ⟨rfl, hfS⟩, ?_⟩
      rw [trace_wreathMatHom_inr, trace_indMatHom, ite_eq_left rfl]
      exact hne
  let eSplit :
      {idx : WreathIdx ι // ∃ x ∈ X, Matrix.trace (wreathMatHom M idx x) ≠ 0} ≃
      ({a : ι // PConst a} × ZMod 3) ⊕ {o : NonConstOrbit ι // PNonConst (Quotient.out o)} :=
    { toFun := fun
        | ⟨Sum.inl (a, ζ), h⟩ => Sum.inl (⟨a, (hL a ζ).mp h⟩, ζ)
        | ⟨Sum.inr o, h⟩ => Sum.inr ⟨o, (hR o).mp h⟩
      invFun := fun
        | Sum.inl (⟨a, ha⟩, ζ) => ⟨Sum.inl (a, ζ), (hL a ζ).mpr ha⟩
        | Sum.inr ⟨o, ho⟩ => ⟨Sum.inr o, (hR o).mpr ho⟩
      left_inv := fun
        | ⟨Sum.inl (_, _), _⟩ => rfl
        | ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun
        | Sum.inl (⟨_, _⟩, _) => rfl
        | Sum.inr ⟨_, _⟩ => rfl }
  rw [Nat.card_congr eSplit, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod 3),
    ZMod.card]
  have hPinv : ∀ (c : C3) (t : NonConstTriple ι), PNonConst (c • t) ↔ PNonConst t := by
    intro c t
    simp only [PNonConst, indBaseTrace_smul]
  have h3orb := three_mul_card_orbit_subtype PNonConst hPinv
  linarith

end WreathReps

end MoretoPicky
