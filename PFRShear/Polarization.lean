module

public import PFRShear.Extremal
public import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Shear Polarization, Symmetric Mask, and Affine Torsion Caps

This module formalizes Sections 4.2 and 4.3 of *Polarizing the Shear in
Bounded-Torsion PFR*:

- Canonical initial shear-invariant pair `initialShearPair` and marginal
  `initialShearA`, their shear invariances, signed gap bound, and projection
  bounds for `Delta_0` and `j_0`.
- Symmetric mask bound (Section 4.2, eq. (4.2)): `thetaBound L b`, doubling
  recurrence for `N_v`, binary-digit masking with diminishing returns, and
  group-division-free Ruzsa binary reduction, plus the asymptotic `b = 6L`
  mask estimate `< 19 / 20`.
- Shear polarization states (`ShearState`), `plusChild` / `minusChild`, depth-`i`
  averages `polarAvg`, and exact polarization laws eqs. (4.3) to (4.5).
- General contradiction theorems `shear_polarization_large_step_contradiction`
  and `shear_polarization_interval_contradiction`.
- Proposition 4.2: affine pair caps `48L`, `16L + 120`, `12L + 300`,
  `10L + 1500` for every `m >= 5`, and the eventual `6L` pair cap.
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators

/-! ## Section 1: Convolution, Product-Law, Conditioning, and Torsion Helpers -/

section Helpers

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

lemma finLaw_convAdd_assoc (X Y Z : FinLaw G) :
    (X.convAdd Y).convAdd Z = X.convAdd (Y.convAdd Z) := by
  let Ω := (X.prod Y).prod Z
  have h1 : (X.convAdd Y).convAdd Z = Ω.map (fun t => t.1.1 + t.1.2 + t.2) := by
    have hp : Ω.map (fun t => (t.1.1 + t.1.2, t.2)) = (X.convAdd Y).prod Z := by
      have h := FinLaw.map_prod_map (X.prod Y) Z (fun p : G × G => p.1 + p.2) id
      rwa [FinLaw.map_id] at h
    change ((X.convAdd Y).prod Z).map (fun p => p.1 + p.2) = _
    rw [← hp, FinLaw.map_comp]
    rfl
  have h2 : X.convAdd (Y.convAdd Z) = Ω.map (fun t => t.1.1 + (t.1.2 + t.2)) := by
    let e : (G × G) × G ≃ G × (G × G) := Equiv.prodAssoc G G G
    have he : Ω.map e = X.prod (Y.prod Z) := by
      ext ⟨x, y, z⟩
      rw [FinLaw.map_p_of_equiv]
      change X.p x * Y.p y * Z.p z = X.p x * (Y.p y * Z.p z)
      ring
    have hp : (Ω.map e).map (Prod.map id (fun p : G × G => p.1 + p.2)) =
        X.prod (Y.convAdd Z) := by
      rw [he, FinLaw.map_prod_map, FinLaw.map_id]
      rfl
    change (X.prod (Y.convAdd Z)).map (fun p => p.1 + p.2) = _
    rw [← hp, FinLaw.map_comp, FinLaw.map_comp]
    rfl
  rw [h1, h2]
  congr 1; funext t; abel

lemma finLaw_convAdd_neg (X Y : FinLaw G) :
    (X.convAdd Y).neg = X.neg.convAdd Y.neg := by
  unfold FinLaw.neg FinLaw.convAdd
  rw [FinLaw.map_comp, ← FinLaw.map_prod_map, FinLaw.map_comp]
  congr 1; funext ⟨x, y⟩; dsimp only [Function.comp_apply, Prod.map]; abel

lemma finLaw_convAdd_dirac_zero (X : FinLaw G) :
    X.convAdd (FinLaw.dirac 0) = X := by
  classical
  ext z
  rw [FinLaw.convAdd_p]
  have h0 : ∀ y : G, (FinLaw.dirac (0 : G)).p y = if y = 0 then 1 else 0 := by
    intro y; unfold FinLaw.dirac; simp
  simp_rw [h0]
  simp

lemma finLaw_dirac_zero_convAdd (X : FinLaw G) :
    (FinLaw.dirac 0).convAdd X = X := by
  rw [FinLaw.convAdd_comm, finLaw_convAdd_dirac_zero]

lemma finLaw_map_convAdd (f : G →+ H) (X Y : FinLaw G) :
    (X.convAdd Y).map f = (X.map f).convAdd (Y.map f) := by
  unfold FinLaw.convAdd
  rw [FinLaw.map_comp, ← FinLaw.map_prod_map, FinLaw.map_comp]
  congr 1; funext ⟨x, y⟩; simp [map_add]

lemma finLaw_map_neg (f : G →+ H) (X : FinLaw G) :
    X.neg.map f = (X.map f).neg := by
  unfold FinLaw.neg
  rw [FinLaw.map_comp, FinLaw.map_comp]
  congr 1; funext x; simp [map_neg]

lemma finLaw_pi_map_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {α : Type*} [Fintype α]
    (X : ι₂ → FinLaw α) (e : ι₁ ≃ ι₂) :
    (FinLaw.pi (fun i => X (e i))).map (fun f j => f (e.symm j)) = FinLaw.pi X := by
  let eFn : (ι₁ → α) ≃ (ι₂ → α) :=
    { toFun := fun f j => f (e.symm j)
      invFun := fun g i => g (e i)
      left_inv := fun f => funext (fun i => by simp)
      right_inv := fun g => funext (fun j => by simp) }
  ext g
  change ((FinLaw.pi (fun i => X (e i))).map eFn).p g = (FinLaw.pi X).p g
  rw [FinLaw.map_p_of_equiv]
  change ∏ i : ι₁, (X (e i)).p (g (e i)) = ∏ j : ι₂, (X j).p (g j)
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

lemma finLaw_pi_const_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] (X : FinLaw α) (σ : ι ≃ ι) :
    (FinLaw.pi (fun _ : ι => X)).map (fun f i => f (σ i)) = FinLaw.pi (fun _ : ι => X) := by
  simpa using finLaw_pi_map_equiv (fun _ : ι => X) σ.symm

lemma finLaw_pi_prod_map_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (colX colY : ι → FinLaw G) :
    ((FinLaw.pi colX).prod (FinLaw.pi colY)).map (fun xy i => xy.1 i + xy.2 i) =
      FinLaw.pi (fun i => (colX i).convAdd (colY i)) := by
  classical
  ext qvec
  rw [FinLaw.map_p]
  change ∑ xy ∈ Finset.univ.filter (fun xy : (ι → G) × (ι → G) =>
        (fun i => xy.1 i + xy.2 i) = qvec),
      ((∏ i : ι, (colX i).p (xy.1 i)) * (∏ i : ι, (colY i).p (xy.2 i))) =
    ∏ i : ι, ((colX i).convAdd (colY i)).p (qvec i)
  have hfilt : Finset.univ.filter (fun xy : (ι → G) × (ι → G) =>
        (fun i => xy.1 i + xy.2 i) = qvec) =
      Finset.univ.image (fun y : ι → G => (fun i => qvec i - y i, y)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨y, Prod.ext (funext fun i => ?_) rfl⟩
      have hi := congrFun h i
      change qvec i - y i = x i
      rw [← hi]; abel
    · rintro ⟨y', h⟩
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      subst hy; subst hx
      funext i; exact sub_add_cancel (qvec i) (y' i)
  rw [hfilt, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
  simp_rw [← Finset.prod_mul_distrib, FinLaw.convAdd_p]
  exact (Fintype.prod_sum (fun i : ι => fun y : G =>
    (colX i).p (qvec i - y) * (colY i).p y)).symm

lemma finLaw_pi_prod_equiv_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {α : Type*} [Fintype α]
    (X₁ : ι₁ → FinLaw α) (X₂ : ι₂ → FinLaw α) :
    ((FinLaw.pi X₁).prod (FinLaw.pi X₂)).map (fun p => Sum.elim p.1 p.2) =
      FinLaw.pi (Sum.elim X₁ X₂) := by
  let e : (ι₁ → α) × (ι₂ → α) ≃ (ι₁ ⊕ ι₂ → α) :=
    { toFun := fun p => Sum.elim p.1 p.2
      invFun := fun f => (fun i => f (Sum.inl i), fun j => f (Sum.inr j))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext (fun x => by cases x <;> rfl) }
  ext f
  change (((FinLaw.pi X₁).prod (FinLaw.pi X₂)).map e).p f = (FinLaw.pi (Sum.elim X₁ X₂)).p f
  rw [FinLaw.map_p_of_equiv]
  change (∏ i : ι₁, (X₁ i).p (f (Sum.inl i))) * (∏ j : ι₂, (X₂ j).p (f (Sum.inr j))) =
    ∏ x : ι₁ ⊕ ι₂, (Sum.elim X₁ X₂ x).p (f x)
  rw [Fintype.prod_sum_type]
  rfl

lemma finLaw_pi_split_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] (X : ι → FinLaw α) (s : Finset ι) :
    let X₁ : {i // i ∈ s} → FinLaw α := fun i => X i.1
    let X₂ : {i // i ∉ s} → FinLaw α := fun i => X i.1
    let combine : ({i // i ∈ s} → α) × ({i // i ∉ s} → α) → (ι → α) :=
      fun p i => if h : i ∈ s then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
    ((FinLaw.pi X₁).prod (FinLaw.pi X₂)).map combine = FinLaw.pi X := by
  intro X₁ X₂ combine
  let eIdx : {i // i ∈ s} ⊕ {i // i ∉ s} ≃ ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i => if h : i ∈ s then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, h⟩
      left_inv := fun x => by cases x with
        | inl a => simp [a.2]
        | inr b => simp [b.2]
      right_inv := fun i => by by_cases h : i ∈ s <;> simp [h] }
  have h1 := finLaw_pi_prod_equiv_sum X₁ X₂
  have h2 := finLaw_pi_map_equiv X eIdx
  have hXeq : (fun x : {i // i ∈ s} ⊕ {i // i ∉ s} => X (eIdx x)) = Sum.elim X₁ X₂ := by
    funext x; cases x <;> rfl
  rw [hXeq] at h2
  rw [← h2, ← h1, FinLaw.map_comp]
  congr 1; funext p; funext i
  dsimp only [Function.comp_apply, combine, eIdx]
  by_cases h : i ∈ s <;> simp [h]

lemma finLaw_pi_sum_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] (X : ι → FinLaw α) (s : Finset ι) (f : ι → α → G) :
    (FinLaw.pi X).map (fun q => ∑ i : ι, f i (q i)) =
      ((FinLaw.pi (fun i : {i // i ∈ s} => X i.1)).map
          (fun q => ∑ i : {i // i ∈ s}, f i.1 (q i))).convAdd
        ((FinLaw.pi (fun i : {i // i ∉ s} => X i.1)).map
          (fun q => ∑ i : {i // i ∉ s}, f i.1 (q i))) := by
  have hsp := finLaw_pi_split_finset X s
  dsimp only at hsp
  rw [← hsp, FinLaw.map_comp]
  unfold FinLaw.convAdd
  rw [← FinLaw.map_prod_map, FinLaw.map_comp]
  congr 1; funext ⟨q₁, q₂⟩
  dsimp only [Function.comp_apply, Prod.map]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => i ∈ s)]
  congr 1
  · refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun a ha => by simp [(Finset.mem_filter.mp ha).2])
  · refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun a ha => by simp [(Finset.mem_filter.mp ha).2])

lemma finLaw_pi_sum_split_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] (X : ι → FinLaw α) (i₀ : ι) (f : ι → α → G) :
    (FinLaw.pi X).map (fun q => ∑ i : ι, f i (q i)) =
      ((X i₀).map (f i₀)).convAdd
        ((FinLaw.pi (fun i : {i // i ∉ ({i₀} : Finset ι)} => X i.1)).map
          (fun q => ∑ i : {i // i ∉ ({i₀} : Finset ι)}, f i.1 (q i))) := by
  rw [finLaw_pi_sum_split X {i₀} f]
  congr 1
  let e : ({i // i ∈ ({i₀} : Finset ι)} → α) ≃ α :=
    { toFun := fun q => q ⟨i₀, Finset.mem_singleton_self i₀⟩
      invFun := fun a i => a
      left_inv := fun q => funext (fun ⟨j, hj⟩ => by
        have hji : j = i₀ := Finset.mem_singleton.mp hj
        subst hji; rfl)
      right_inv := fun _ => rfl }
  have he : (FinLaw.pi (fun i : {i // i ∈ ({i₀} : Finset ι)} => X i.1)).map e = X i₀ := by
    ext a
    rw [FinLaw.map_p_of_equiv]
    change ∏ i : {i // i ∈ ({i₀} : Finset ι)}, (X i.1).p a = (X i₀).p a
    have huniv : (Finset.univ : Finset {i // i ∈ ({i₀} : Finset ι)}) =
        {⟨i₀, Finset.mem_singleton_self i₀⟩} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hj
    rw [huniv, Finset.prod_singleton]
  rw [← he, FinLaw.map_comp]
  congr 1; funext q
  have huniv : (Finset.univ : Finset {i // i ∈ ({i₀} : Finset ι)}) =
      {⟨i₀, Finset.mem_singleton_self i₀⟩} := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp hj
  rw [huniv, Finset.sum_singleton]
  rfl

lemma condH_map_snd_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : FinLaw (α × β)) (e : β ≃ γ) :
    condH (J.map (fun ab => (ab.1, e ab.2))) = condH J := by
  rw [condH_eq_sub, condH_eq_sub]
  have h1 : shannonH (J.map (fun ab => (ab.1, e ab.2))) = shannonH J :=
    shannonH_map_equiv J (Equiv.prodCongr (Equiv.refl α) e)
  have h2 : shannonH ((J.map (fun ab => (ab.1, e ab.2))).snd) = shannonH J.snd := by
    unfold FinLaw.snd
    rw [FinLaw.map_comp]
    have hcomp : (Prod.snd ∘ fun ab : α × β => (ab.1, e ab.2)) = e ∘ Prod.snd := rfl
    rw [hcomp, ← FinLaw.map_comp]
    exact shannonH_map_equiv (J.map Prod.snd) e
  rw [h1, h2]

lemma condMutInfo_symm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : FinLaw ((α × β) × γ)) :
    condMutInfo (J.map (fun t => ((t.1.2, t.1.1), t.2))) = condMutInfo J := by
  unfold condMutInfo
  have h1 : (J.map (fun t => ((t.1.2, t.1.1), t.2))).map (fun t => (t.1.1, t.2)) =
      J.map (fun t => (t.1.2, t.2)) := by rw [FinLaw.map_comp]; rfl
  have h2 : (J.map (fun t => ((t.1.2, t.1.1), t.2))).map (fun t => (t.1.2, t.2)) =
      J.map (fun t => (t.1.1, t.2)) := by rw [FinLaw.map_comp]; rfl
  have h3 : (J.map (fun t => ((t.1.2, t.1.1), t.2))).map Prod.snd = J.map Prod.snd := by
    rw [FinLaw.map_comp]; rfl
  have h4 : shannonH (J.map (fun t => ((t.1.2, t.1.1), t.2))) = shannonH J :=
    shannonH_map_equiv J (Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ))
  rw [h1, h2, h3, h4]
  ring

lemma condMutInfo_map_trd_equiv {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (J : FinLaw ((α × β) × γ)) (e : γ ≃ δ) :
    condMutInfo (J.map (fun t => (t.1, e t.2))) = condMutInfo J := by
  unfold condMutInfo
  have h1 : shannonH ((J.map (fun t => (t.1, e t.2))).map (fun t => (t.1.1, t.2))) =
      shannonH (J.map (fun t => (t.1.1, t.2))) := by
    rw [FinLaw.map_comp]
    have hcomp : ((fun t : (α × β) × δ => (t.1.1, t.2)) ∘ fun t : (α × β) × γ => (t.1, e t.2)) =
        (Equiv.prodCongr (Equiv.refl α) e) ∘ (fun t : (α × β) × γ => (t.1.1, t.2)) := rfl
    rw [hcomp, ← FinLaw.map_comp]
    exact shannonH_map_equiv _ _
  have h2 : shannonH ((J.map (fun t => (t.1, e t.2))).map (fun t => (t.1.2, t.2))) =
      shannonH (J.map (fun t => (t.1.2, t.2))) := by
    rw [FinLaw.map_comp]
    have hcomp : ((fun t : (α × β) × δ => (t.1.2, t.2)) ∘ fun t : (α × β) × γ => (t.1, e t.2)) =
        (Equiv.prodCongr (Equiv.refl β) e) ∘ (fun t : (α × β) × γ => (t.1.2, t.2)) := rfl
    rw [hcomp, ← FinLaw.map_comp]
    exact shannonH_map_equiv _ _
  have h3 : shannonH ((J.map (fun t => (t.1, e t.2))).map Prod.snd) =
      shannonH (J.map Prod.snd) := by
    rw [FinLaw.map_comp]
    have hcomp : (Prod.snd ∘ fun t : (α × β) × γ => (t.1, e t.2)) = e ∘ Prod.snd := rfl
    rw [hcomp, ← FinLaw.map_comp]
    exact shannonH_map_equiv _ _
  have h4 : shannonH (J.map (fun t => (t.1, e t.2))) = shannonH J :=
    shannonH_map_equiv J (Equiv.prodCongr (Equiv.refl (α × β)) e)
  rw [h1, h2, h3, h4]

omit [Fintype G] in
lemma nsmul_mod_eq_of_isTorsion {m : ℕ} (hG : IsTorsion m G) (n : ℕ) (x : G) :
    (n % m) • x = n • x := by
  have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
  calc (n % m) • x
      = (n / m) • (m • x) + (n % m) • x := by rw [hG x, smul_zero, zero_add]
    _ = (m * (n / m) + n % m) • x := by rw [add_nsmul, mul_nsmul]
    _ = n • x := by rw [hdiv]

omit [Fintype G] in
lemma nsmul_fin_add_of_isTorsion {m : ℕ} [NeZero m] (hG : IsTorsion m G)
    (i j : Fin m) (x : G) :
    (i + j).val • x = i.val • x + j.val • x := by
  rw [Fin.val_add, nsmul_mod_eq_of_isTorsion hG, add_nsmul]

omit [Fintype G] in
lemma nsmul_fin_neg_of_isTorsion {m : ℕ} [NeZero m] (hG : IsTorsion m G)
    (i : Fin m) (x : G) :
    (-i).val • x = -(i.val • x) := by
  have hadd : (-i).val • x + i.val • x = 0 := by
    rw [← nsmul_fin_add_of_isTorsion hG (-i) i x, neg_add_cancel]
    simp
  exact eq_neg_of_add_eq_zero_left hadd

end Helpers

/-! ## Section 2: Canonical Initial Shear-Invariant Law -/

section InitialShear

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Canonical initial shear-invariant pair law `(A, B)` on `G × G`:
    `A = ∑_{i,j} i • Q_{i,j}`, `B = ∑_{i,j} j • Q_{i,j}` for i.i.d. `Q_{i,j} ~ X + Y`. -/
noncomputable def initialShearPair {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) (m : ℕ) : FinLaw (G × G) :=
  (FinLaw.pi (fun _ : Fin m × Fin m => ctx.X.convAdd ctx.Y)).map
    (fun q => (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p))

/-- First marginal `A` of `initialShearPair ctx m`. -/
noncomputable def initialShearA {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) (m : ℕ) : FinLaw G :=
  (initialShearPair ctx m).fst

lemma initialShearA_eq_map {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) (m : ℕ) :
    initialShearA ctx m =
      (FinLaw.pi (fun _ : Fin m × Fin m => ctx.X.convAdd ctx.Y)).map
        (fun q => ∑ p : Fin m × Fin m, p.1.val • q p) := by
  unfold initialShearA initialShearPair FinLaw.fst
  rw [FinLaw.map_comp]
  rfl

/-- General shear invariances for `((∑ i • W_{i,j}), (∑ j • W_{i,j}))` for any i.i.d. law `W`. -/
lemma gridLinearPair_inv_swap (W : FinLaw G) (m : ℕ) :
    let P := (FinLaw.pi (fun _ : Fin m × Fin m => W)).map
      (fun q => (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p))
    P.map (fun ab => (ab.2, ab.1)) = P := by
  intro P
  let σ : Fin m × Fin m ≃ Fin m × Fin m := Equiv.prodComm (Fin m) (Fin m)
  have hre := finLaw_pi_const_reindex W σ
  have hcomp : P = ((FinLaw.pi (fun _ : Fin m × Fin m => W)).map (fun q p => q (σ p))).map
      (fun q => (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p)) := by
    rw [hre]
  conv_rhs => rw [hcomp]
  unfold P
  rw [FinLaw.map_comp, FinLaw.map_comp]
  congr 1; funext q
  dsimp only [Function.comp_apply]
  refine Prod.ext ?_ ?_
  · exact (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm
  · exact (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm

lemma gridLinearPair_inv_shear (W : FinLaw G) {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) :
    let P := (FinLaw.pi (fun _ : Fin m × Fin m => W)).map
      (fun q => (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p))
    P.map (fun ab => (ab.1, ab.2 + ab.1)) = P := by
  have : NeZero m := ⟨by omega⟩
  intro P
  let σ : Fin m × Fin m ≃ Fin m × Fin m :=
    { toFun := fun p => (p.1, p.2 - p.1)
      invFun := fun p => (p.1, p.2 + p.1)
      left_inv := fun ⟨i, j⟩ => Prod.ext rfl (sub_add_cancel j i)
      right_inv := fun ⟨i, j⟩ => Prod.ext rfl (add_sub_cancel_right j i) }
  have hre := finLaw_pi_const_reindex W σ
  have hcomp : P = ((FinLaw.pi (fun _ : Fin m × Fin m => W)).map (fun q p => q (σ p))).map
      (fun q => (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p)) := by
    rw [hre]
  conv_rhs => rw [hcomp]
  unfold P
  rw [FinLaw.map_comp, FinLaw.map_comp]
  congr 1; funext q
  dsimp only [Function.comp_apply]
  refine Prod.ext ?_ ?_
  · exact (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm
  · rw [← Finset.sum_add_distrib]
    refine (Fintype.sum_equiv σ _ _ (fun p => ?_)).symm
    dsimp only [σ, Equiv.coe_fn_mk]
    have hadd : p.2.val • q (p.1, p.2 - p.1) =
        (p.2 - p.1).val • q (p.1, p.2 - p.1) + p.1.val • q (p.1, p.2 - p.1) := by
      rw [← nsmul_fin_add_of_isTorsion hG (p.2 - p.1) p.1, sub_add_cancel]
    exact hadd

lemma gridLinearPair_inv_neg (W : FinLaw G) {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) :
    let P := (FinLaw.pi (fun _ : Fin m × Fin m => W)).map
      (fun q => (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p))
    P.map (fun ab => (-ab.1, ab.2)) = P := by
  have : NeZero m := ⟨by omega⟩
  intro P
  let σ : Fin m × Fin m ≃ Fin m × Fin m :=
    { toFun := fun p => (-p.1, p.2)
      invFun := fun p => (-p.1, p.2)
      left_inv := fun ⟨i, j⟩ => Prod.ext (neg_neg i) rfl
      right_inv := fun ⟨i, j⟩ => Prod.ext (neg_neg i) rfl }
  have hre := finLaw_pi_const_reindex W σ
  have hcomp : P = ((FinLaw.pi (fun _ : Fin m × Fin m => W)).map (fun q p => q (σ p))).map
      (fun q => (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p)) := by
    rw [hre]
  conv_rhs => rw [hcomp]
  unfold P
  rw [FinLaw.map_comp, FinLaw.map_comp]
  congr 1; funext q
  dsimp only [Function.comp_apply]
  refine Prod.ext ?_ ?_
  · rw [← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv σ _ _ (fun p => ?_)).symm
    dsimp only [σ, Equiv.coe_fn_mk]
    have hneg : p.1.val • q (-p.1, p.2) = -((-p.1).val • q (-p.1, p.2)) := by
      rw [nsmul_fin_neg_of_isTorsion hG, neg_neg]
    exact hneg
  · exact (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm

lemma initialShearPair_inv_swap {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) (m : ℕ) :
    (initialShearPair ctx m).map (fun ab => (ab.2, ab.1)) = initialShearPair ctx m :=
  gridLinearPair_inv_swap (ctx.X.convAdd ctx.Y) m

lemma initialShearPair_inv_shear {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) :
    (initialShearPair ctx m).map (fun ab => (ab.1, ab.2 + ab.1)) = initialShearPair ctx m :=
  gridLinearPair_inv_shear (ctx.X.convAdd ctx.Y) hm hG

lemma initialShearPair_inv_neg {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) :
    (initialShearPair ctx m).map (fun ab => (-ab.1, ab.2)) = initialShearPair ctx m :=
  gridLinearPair_inv_neg (ctx.X.convAdd ctx.Y) hm hG

lemma initialShearPair_snd_eq_fst {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) (m : ℕ) :
    (initialShearPair ctx m).snd = initialShearA ctx m := by
  unfold initialShearA FinLaw.snd FinLaw.fst
  conv_lhs => rw [← initialShearPair_inv_swap ctx m]
  rw [FinLaw.map_comp]
  rfl

lemma initialShearA_neg {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) :
    (initialShearA ctx m).neg = initialShearA ctx m := by
  unfold initialShearA FinLaw.neg FinLaw.fst
  rw [FinLaw.map_comp]
  have h := congrArg (fun L : FinLaw (G × G) => L.map Prod.fst) (initialShearPair_inv_neg ctx hm hG)
  rw [FinLaw.map_comp] at h
  exact h

/-- `initialShearA ctx m` decomposes as `(X + Y) + R` for an independent remainder `R`. -/
lemma initialShearA_eq_convAdd_Q {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) :
    ∃ R : FinLaw G, initialShearA ctx m = (ctx.X.convAdd ctx.Y).convAdd R := by
  let p₀ : Fin m × Fin m := (⟨1, by omega⟩, ⟨0, by omega⟩)
  rw [initialShearA_eq_map]
  have hsp := finLaw_pi_sum_split_singleton
    (fun _ : Fin m × Fin m => ctx.X.convAdd ctx.Y) p₀ (fun p x => p.1.val • x)
  have hid : (fun x : G => p₀.1.val • x) = id := by
    funext x; simp [p₀]
  rw [hid, FinLaw.map_id] at hsp
  exact ⟨_, hsp⟩

lemma initialShearA_entropy_ge {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) :
    ctx.h ≤ shannonH (initialShearA ctx m) := by
  obtain ⟨R, hR⟩ := initialShearA_eq_convAdd_Q ctx hm
  have hX : shannonH ctx.X ≤ shannonH (initialShearA ctx m) := by
    rw [hR, finLaw_convAdd_assoc]
    exact shannonH_le_convAdd_left ctx.X (ctx.Y.convAdd R)
  have hY : shannonH ctx.Y ≤ shannonH (initialShearA ctx m) := by
    rw [hR, FinLaw.convAdd_comm ctx.X ctx.Y, finLaw_convAdd_assoc]
    exact shannonH_le_convAdd_left ctx.Y (ctx.X.convAdd R)
  unfold ExtremalCtx.h
  linarith

/-- Fixed-sign penalty gap lower bound `gapSign F eps A >= gStar - t` for both signs. -/
lemma initialShearA_gapSign_ge {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) (eps : Bool) :
    ctx.gStar - (shannonH (initialShearA ctx m) - ctx.h) ≤ gapSign F eps (initialShearA ctx m) := by
  set A := initialShearA ctx m
  have hAneg : A.neg = A := initialShearA_neg ctx hm hG
  have hgap_eq : gapSign F eps A = penMinSubgroup F - F.val A := by
    unfold gapSign; cases eps <;> simp [hAneg]
  rw [hgap_eq]
  obtain ⟨R, hR⟩ := initialShearA_eq_convAdd_Q ctx hm
  have hAX : A = ctx.X.convAdd (ctx.Y.convAdd R) := by
    rw [show A = initialShearA ctx m from rfl, hR, finLaw_convAdd_assoc]
  have hAY : A = ctx.Y.convAdd (ctx.X.convAdd R) := by
    rw [show A = initialShearA ctx m from rfl, hR, FinLaw.convAdd_comm ctx.X ctx.Y,
      finLaw_convAdd_assoc]
  -- Bounds against F(X), F(-X), F(Y), F(-Y) using admissible_convAdd and A.neg = A
  have hX1 : F.val A - F.val ctx.X ≤ shannonH A - shannonH ctx.X := by
    rw [hAX]; exact (abs_le.mp (F.admissible_convAdd ctx.X (ctx.Y.convAdd R))).2
  have hX2 : F.val A - F.val ctx.X.neg ≤ shannonH A - shannonH ctx.X := by
    have h1 := (abs_le.mp (F.admissible_convAdd ctx.X.neg (ctx.Y.convAdd R).neg)).2
    rw [← finLaw_convAdd_neg, ← hAX, hAneg, shannonH_neg] at h1
    exact h1
  have hY1 : F.val A - F.val ctx.Y ≤ shannonH A - shannonH ctx.Y := by
    rw [hAY]; exact (abs_le.mp (F.admissible_convAdd ctx.Y (ctx.X.convAdd R))).2
  have hY2 : F.val A - F.val ctx.Y.neg ≤ shannonH A - shannonH ctx.Y := by
    have h1 := (abs_le.mp (F.admissible_convAdd ctx.Y.neg (ctx.X.convAdd R).neg)).2
    rw [← finLaw_convAdd_neg, ← hAY, hAneg, shannonH_neg] at h1
    exact h1
  have hgX : gapSym F ctx.X - (shannonH A - shannonH ctx.X) ≤ penMinSubgroup F - F.val A := by
    unfold gapSym
    have : max (penMinSubgroup F - F.val ctx.X) (penMinSubgroup F - F.val ctx.X.neg) ≤
        (penMinSubgroup F - F.val A) + (shannonH A - shannonH ctx.X) :=
      max_le (by linarith) (by linarith)
    linarith
  have hgY : gapSym F ctx.Y - (shannonH A - shannonH ctx.Y) ≤ penMinSubgroup F - F.val A := by
    unfold gapSym
    have : max (penMinSubgroup F - F.val ctx.Y) (penMinSubgroup F - F.val ctx.Y.neg) ≤
        (penMinSubgroup F - F.val A) + (shannonH A - shannonH ctx.Y) :=
      max_le (by linarith) (by linarith)
    linarith
  unfold ExtremalCtx.gStar ExtremalCtx.h
  linarith

/-- Projection bound for `Delta_0` on `initialShearPair ctx m`:
    `Delta_0 <= 2 * D + (2 * t - j_0) / b`. -/
theorem initialShearPair_delta_le_sharp {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) :
    let P := initialShearPair ctx m
    let t := shannonH (initialShearA ctx m) - ctx.h
    let j₀ := mutInfo P
    shannonH (P.convAdd P) - shannonH P ≤ 2 * ctx.D + (2 * t - j₀) / b := by
  intro P t j₀
  -- Two opposite-assignment blocks indexed by Bool × (Fin m × Fin m)
  let eBool2 : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then 1 else 0
      invFun := fun i => decide (i = 1)
      left_inv := fun b => by cases b <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  let eIdx : (Bool × (Fin m × Fin m)) ≃ Fin (2 * (m * m)) :=
    (Equiv.prodCongr eBool2 finProdFinEquiv).trans finProdFinEquiv
  let assign : Fin (2 * (m * m)) → Bool := fun k => !(eIdx.symm k).1
  let M : Fin 2 → Fin (2 * (m * m)) → ℤ := fun row k =>
    if row = 0 then ((eIdx.symm k).2.1.val : ℤ) else ((eIdx.symm k).2.2.val : ℤ)
  let p0 : Fin m × Fin m := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p1 : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hp01 : p0 ≠ p1 := by
    intro h
    have := congrArg (fun p : Fin m × Fin m => p.1.val) h
    simp [p0, p1] at this
  let piv : Fin 2 ↪ Fin (2 * (m * m)) :=
    ⟨fun r => if r = 0 then eIdx (false, p0) else eIdx (false, p1), by
      intro r₁ r₂ h
      fin_cases r₁ <;> fin_cases r₂
      · rfl
      · exfalso
        have := eIdx.injective h
        exact hp01 (congrArg Prod.snd this)
      · exfalso
        have := eIdx.injective h
        exact hp01 (congrArg Prod.snd this).symm
      · rfl⟩
  have hpiv : ∀ j k : Fin 2, M j (piv k) = if j = k then 1 else 0 := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [M, piv, p0, p1]
  have hproj := projection_estimate ctx assign M piv hpiv
  dsimp only at hproj
  set colX : Fin (2 * (m * m)) → FinLaw G := fun i => if assign i then ctx.X else ctx.Y
  set colY : Fin (2 * (m * m)) → FinLaw G := fun i => if assign i then ctx.Y else ctx.X
  set Ω := (FinLaw.pi colX).prod (FinLaw.pi colY)
  -- Identify the law of P_vec (from colX) and P'_vec (from colY) as P via Fin 2 → G ≃ G × G
  let ePair : (Fin 2 → G) ≃ G × G :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun ab r => if r = 0 then ab.1 else ab.2
      left_inv := fun f => funext (fun r => by fin_cases r <;> rfl)
      right_inv := fun ⟨_, _⟩ => rfl }
  have hlin_pair : ∀ (v : Fin (2 * (m * m)) → G),
      ePair (fun r => linComb (M r) v) =
        (∑ p : Fin m × Fin m, p.1.val • (v (eIdx (false, p)) + v (eIdx (true, p))),
         ∑ p : Fin m × Fin m, p.2.val • (v (eIdx (false, p)) + v (eIdx (true, p)))) := by
    intro v
    refine Prod.ext ?_ ?_
    · change ∑ k : Fin (2 * (m * m)), M 0 k • v k = _
      rw [← Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
      simp only [M, ↓reduceIte, Equiv.symm_apply_apply, natCast_zsmul]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [smul_add, add_comm]
    · change ∑ k : Fin (2 * (m * m)), M 1 k • v k = _
      rw [← Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [M, h10, ↓reduceIte, Equiv.symm_apply_apply, natCast_zsmul]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [smul_add, add_comm]
  -- Helper showing (FinLaw.pi col).map (fun v p => v (eIdx (false, p)) + v (eIdx (true, p))) = pi Q
  have hblock_law : ∀ (flag : Bool),
      let col : Fin (2 * (m * m)) → FinLaw G :=
        fun k => if (eIdx.symm k).1 == flag then ctx.Y else ctx.X
      (FinLaw.pi col).map (fun v p => v (eIdx (false, p)) + v (eIdx (true, p))) =
        FinLaw.pi (fun _ : Fin m × Fin m => ctx.X.convAdd ctx.Y) := by
    intro flag col
    let eBool : (Fin m × Fin m) ⊕ (Fin m × Fin m) ≃ Fin (2 * (m * m)) :=
      { toFun := Sum.elim (fun p => eIdx (false, p)) (fun p => eIdx (true, p))
        invFun := fun k =>
          if (eIdx.symm k).1 then Sum.inr (eIdx.symm k).2 else Sum.inl (eIdx.symm k).2
        left_inv := fun x => by cases x <;> simp
        right_inv := fun k => by
          rcases h : eIdx.symm k with ⟨b, p⟩
          have hk : eIdx (b, p) = k := by rw [← h]; exact eIdx.apply_symm_apply k
          cases b <;> simp [h, hk] }
    let cF : Fin m × Fin m → FinLaw G := fun p => col (eIdx (false, p))
    let cT : Fin m × Fin m → FinLaw G := fun p => col (eIdx (true, p))
    have hpi : ((FinLaw.pi cF).prod (FinLaw.pi cT)).map
        (fun xy k => (Sum.elim xy.1 xy.2) (eBool.symm k)) = FinLaw.pi col := by
      have h1 := finLaw_pi_prod_equiv_sum cF cT
      have h2 := finLaw_pi_map_equiv col eBool
      have heq : (fun x => col (eBool x)) = Sum.elim cF cT := by
        funext x; cases x <;> rfl
      rw [heq] at h2
      rw [← h2, ← h1, FinLaw.map_comp]
      rfl
    rw [← hpi, FinLaw.map_comp]
    have hsimp : ((fun v p => v (eIdx (false, p)) + v (eIdx (true, p))) ∘
          fun xy k => (Sum.elim xy.1 xy.2) (eBool.symm k)) =
        (fun xy : (Fin m × Fin m → G) × (Fin m × Fin m → G) => fun p => xy.1 p + xy.2 p) := by
      funext ⟨x, y⟩; funext p
      dsimp only [Function.comp_apply, eBool]
      simp
    rw [hsimp, finLaw_pi_prod_map_add]
    congr 1; funext p
    dsimp only [cF, cT, col]
    cases flag <;> simp [FinLaw.convAdd_comm]
  have hcolX_eq : colX = fun k => if (eIdx.symm k).1 == true then ctx.Y else ctx.X := by
    funext k; dsimp only [colX, assign]; by_cases h : (eIdx.symm k).1 <;> simp [h]
  have hcolY_eq : colY = fun k => if (eIdx.symm k).1 == false then ctx.Y else ctx.X := by
    funext k; dsimp only [colY, assign]; by_cases h : (eIdx.symm k).1 <;> simp [h]
  have hP1 : (Ω.map (fun xy j => linComb (M j) xy.1)).map ePair = P := by
    rw [FinLaw.map_comp]
    have hfst : Ω.map (fun xy => ePair (fun j => linComb (M j) xy.1)) =
        (FinLaw.pi colX).map (fun v => ePair (fun j => linComb (M j) v)) := by
      change ((FinLaw.pi colX).prod (FinLaw.pi colY)).map
        ((fun v => ePair (fun j => linComb (M j) v)) ∘ Prod.fst) = _
      rw [← FinLaw.map_comp]
      change ((FinLaw.pi colX).prod (FinLaw.pi colY)).fst.map _ = _
      rw [FinLaw.prod_fst]
    change Ω.map (fun xy => ePair (fun j => linComb (M j) xy.1)) = P
    rw [hfst]
    have hfun : (fun v => ePair (fun j => linComb (M j) v)) =
        (fun q : Fin m × Fin m → G =>
          (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p)) ∘
        (fun v p => v (eIdx (false, p)) + v (eIdx (true, p))) := by
      funext v; exact hlin_pair v
    rw [hfun, ← FinLaw.map_comp, hcolX_eq, hblock_law true]
    rfl
  have hP2 : (Ω.map (fun xy j => linComb (M j) xy.2)).map ePair = P := by
    rw [FinLaw.map_comp]
    have hsnd : Ω.map (fun xy => ePair (fun j => linComb (M j) xy.2)) =
        (FinLaw.pi colY).map (fun v => ePair (fun j => linComb (M j) v)) := by
      change ((FinLaw.pi colX).prod (FinLaw.pi colY)).map
        ((fun v => ePair (fun j => linComb (M j) v)) ∘ Prod.snd) = _
      rw [← FinLaw.map_comp]
      change ((FinLaw.pi colX).prod (FinLaw.pi colY)).snd.map _ = _
      rw [FinLaw.prod_snd]
    change Ω.map (fun xy => ePair (fun j => linComb (M j) xy.2)) = P
    rw [hsnd]
    have hfun : (fun v => ePair (fun j => linComb (M j) v)) =
        (fun q : Fin m × Fin m → G =>
          (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p)) ∘
        (fun v p => v (eIdx (false, p)) + v (eIdx (true, p))) := by
      funext v; exact hlin_pair v
    rw [hfun, ← FinLaw.map_comp, hcolY_eq, hblock_law false]
    rfl
  have hPsum : (Ω.map (fun xy => (fun j => linComb (M j) xy.1) +
        (fun j => linComb (M j) xy.2))).map ePair = P.convAdd P := by
    rw [FinLaw.map_comp]
    have h1 : Ω.map (ePair ∘ fun xy => (fun j => linComb (M j) xy.1) +
          (fun j => linComb (M j) xy.2)) =
        (Ω.map (fun xy => (ePair (fun j => linComb (M j) xy.1),
                           ePair (fun j => linComb (M j) xy.2)))).map (fun ab => ab.1 + ab.2) := by
      rw [FinLaw.map_comp]; congr 1
    rw [h1]
    have hprod : Ω.map (fun xy => (ePair (fun j => linComb (M j) xy.1),
                                   ePair (fun j => linComb (M j) xy.2))) = P.prod P := by
      have hm := FinLaw.map_prod_map (FinLaw.pi colX) (FinLaw.pi colY)
        (fun v => ePair (fun j => linComb (M j) v))
        (fun v => ePair (fun j => linComb (M j) v))
      have hfst : (FinLaw.pi colX).map (fun v => ePair (fun j => linComb (M j) v)) = P := by
        rw [← hP1, FinLaw.map_comp, ← FinLaw.prod_fst (FinLaw.pi colX) (FinLaw.pi colY)]
        unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
      have hsnd : (FinLaw.pi colY).map (fun v => ePair (fun j => linComb (M j) v)) = P := by
        rw [← hP2, FinLaw.map_comp, ← FinLaw.prod_snd (FinLaw.pi colX) (FinLaw.pi colY)]
        unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hfst, hsnd] at hm
      exact hm
    rw [hprod]; rfl
  have hHP1 : shannonH (Ω.map (fun xy j => linComb (M j) xy.1)) = shannonH P := by
    rw [← shannonH_map_equiv _ ePair, hP1]
  have hHP2 : shannonH (Ω.map (fun xy j => linComb (M j) xy.2)) = shannonH P := by
    rw [← shannonH_map_equiv _ ePair, hP2]
  have hHPsum : shannonH (Ω.map (fun xy => (fun j => linComb (M j) xy.1) +
        (fun j => linComb (M j) xy.2))) = shannonH (P.convAdd P) := by
    rw [← shannonH_map_equiv _ ePair, hPsum]
  have hI0 : 0 ≤ condMutInfo (Ω.map (fun xy =>
      (((fun j => linComb (M j) xy.1, fun j => linComb (M j) xy.2),
        fun i => xy.1 i + xy.2 i),
       (fun j => linComb (M j) xy.1) + (fun j => linComb (M j) xy.2)))) :=
    condMutInfo_nonneg _
  rw [hHP1, hHP2, hHPsum] at hproj
  have hHP_eq : shannonH P = 2 * shannonH (initialShearA ctx m) - j₀ := by
    unfold j₀ mutInfo
    rw [initialShearPair_snd_eq_fst ctx m]
    change shannonH P = 2 * shannonH P.fst - (shannonH P.fst + shannonH P.fst - shannonH P)
    ring
  have hnorm : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hnorm] at hproj
  have hsub : (shannonH P + shannonH P) / 2 - 2 * ctx.h = 2 * t - j₀ := by
    dsimp only [t]; linarith
  rw [hsub] at hproj
  linarith

theorem initialShearPair_delta_le {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) :
    let P := initialShearPair ctx m
    let t := shannonH (initialShearA ctx m) - ctx.h
    shannonH (P.convAdd P) - shannonH P ≤ 2 * ctx.D + 2 * t / b := by
  intro P t
  have h1 := initialShearPair_delta_le_sharp ctx hm
  have hj0 : 0 ≤ mutInfo P := mutInfo_nonneg P
  have hbpos := ctx.b_pos
  have hdiv : (2 * t - mutInfo P) / b ≤ 2 * t / b :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hbpos)
  linarith

/-- Projection bound for `j_0 = I(A : B)` on `initialShearPair ctx m`:
    `j_0 <= 2 * D + 2 * t / b`. -/
theorem initialShearPair_mutInfo_le {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) :
    let P := initialShearPair ctx m
    let t := shannonH (initialShearA ctx m) - ctx.h
    mutInfo P ≤ 2 * ctx.D + 2 * t / b := by
  intro P t
  let eIdx : (Fin m × Fin m) ≃ Fin (m * m) := finProdFinEquiv
  let assign : Fin (m * m) → Bool := fun _ => true
  let M : Fin 1 → Fin (m * m) → ℤ := fun _ k => ((eIdx.symm k).1.val : ℤ)
  let piv : Fin 1 ↪ Fin (m * m) :=
    ⟨fun _ => eIdx (⟨1, by omega⟩, ⟨0, by omega⟩), fun a b _ => Subsingleton.elim a b⟩
  have hpiv : ∀ j k : Fin 1, M j (piv k) = if j = k then 1 else 0 := by
    intro j k
    fin_cases j; fin_cases k
    change ((eIdx.symm (eIdx (⟨1, by omega⟩, ⟨0, by omega⟩))).1.val : ℤ) = 1
    simp
  have hproj := projection_estimate ctx assign M piv hpiv
  dsimp only at hproj
  set Ω := (FinLaw.pi (fun _ : Fin (m * m) => ctx.X)).prod
    (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y))
  let P_fn : ((Fin (m * m) → G) × (Fin (m * m) → G)) → G :=
    fun xy => ∑ p : Fin m × Fin m, p.1.val • xy.1 (eIdx p)
  let P'_fn : ((Fin (m * m) → G) × (Fin (m * m) → G)) → G :=
    fun xy => ∑ p : Fin m × Fin m, p.1.val • xy.2 (eIdx p)
  let R_fn : ((Fin (m * m) → G) × (Fin (m * m) → G)) → G :=
    fun xy => ∑ p : Fin m × Fin m, p.2.val • xy.1 (eIdx p)
  let R'_fn : ((Fin (m * m) → G) × (Fin (m * m) → G)) → G :=
    fun xy => ∑ p : Fin m × Fin m, p.2.val • xy.2 (eIdx p)
  let Q_fn : ((Fin (m * m) → G) × (Fin (m * m) → G)) → (Fin (m * m) → G) :=
    fun xy i => xy.1 i + xy.2 i
  let A_fn : ((Fin (m * m) → G) × (Fin (m * m) → G)) → G := fun xy => P_fn xy + P'_fn xy
  let B_fn : ((Fin (m * m) → G) × (Fin (m * m) → G)) → G := fun xy => R_fn xy + R'_fn xy
  -- Link linComb (M 0) to P_fn / P'_fn
  have hlin1 : ∀ xy : (Fin (m * m) → G) × (Fin (m * m) → G), linComb (M 0) xy.1 = P_fn xy := by
    intro xy; unfold linComb M P_fn
    rw [← Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
    simp [natCast_zsmul]
  have hlin2 : ∀ xy : (Fin (m * m) → G) × (Fin (m * m) → G), linComb (M 0) xy.2 = P'_fn xy := by
    intro xy; unfold linComb M P'_fn
    rw [← Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
    simp [natCast_zsmul]
  have hB_of_Q : ∀ xy, B_fn xy = ∑ p : Fin m × Fin m, p.2.val • Q_fn xy (eIdx p) := by
    intro xy; unfold B_fn R_fn R'_fn Q_fn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => (smul_add _ _ _).symm)
  have hA_of_Q : ∀ xy, A_fn xy = ∑ p : Fin m × Fin m, p.1.val • Q_fn xy (eIdx p) := by
    intro xy; unfold A_fn P_fn P'_fn Q_fn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => (smul_add _ _ _).symm)
  -- Identify Ω.map (A_fn, B_fn) = P and Ω.map A_fn = initialShearA ctx m
  have hAB_law : Ω.map (fun xy => (A_fn xy, B_fn xy)) = P := by
    have hQ : Ω.map (fun xy p => Q_fn xy (eIdx p)) =
        FinLaw.pi (fun _ : Fin m × Fin m => ctx.X.convAdd ctx.Y) := by
      have h1 : Ω.map Q_fn = FinLaw.pi (fun _ : Fin (m * m) => ctx.X.convAdd ctx.Y) :=
        finLaw_pi_prod_map_add _ _
      have h2 : Ω.map (fun xy p => Q_fn xy (eIdx p)) =
          (Ω.map Q_fn).map (fun q p => q (eIdx p)) := by rw [FinLaw.map_comp]; rfl
      rw [h2, h1]
      simpa using finLaw_pi_map_equiv (fun _ : Fin m × Fin m => ctx.X.convAdd ctx.Y) eIdx.symm
    unfold P initialShearPair
    rw [← hQ, FinLaw.map_comp]
    congr 1; funext xy; exact Prod.ext (hA_of_Q xy) (hB_of_Q xy)
  have hA_law : Ω.map A_fn = initialShearA ctx m := by
    have : Ω.map A_fn = (Ω.map (fun xy => (A_fn xy, B_fn xy))).fst := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    rw [this, hAB_law]; rfl
  -- (P_fn, P'_fn) are independent, so H(P_fn, P'_fn) = H(P_fn) + H(P'_fn) and H(P_fn), H(P'_fn) <= H(A_fn)
  have hPP'_prod : Ω.map (fun xy => (P_fn xy, P'_fn xy)) = (Ω.map P_fn).prod (Ω.map P'_fn) := by
    have hm := FinLaw.map_prod_map (FinLaw.pi (fun _ : Fin (m * m) => ctx.X))
      (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y))
      (fun x => ∑ p : Fin m × Fin m, p.1.val • x (eIdx p))
      (fun y => ∑ p : Fin m × Fin m, p.1.val • y (eIdx p))
    have h1 : (FinLaw.pi (fun _ : Fin (m * m) => ctx.X)).map
          (fun x => ∑ p : Fin m × Fin m, p.1.val • x (eIdx p)) = Ω.map P_fn := by
      change _ = ((FinLaw.pi (fun _ : Fin (m * m) => ctx.X)).prod
        (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y))).map
        ((fun x => ∑ p : Fin m × Fin m, p.1.val • x (eIdx p)) ∘ Prod.fst)
      rw [← FinLaw.map_comp]
      change _ = ((FinLaw.pi (fun _ : Fin (m * m) => ctx.X)).prod
        (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y))).fst.map _
      rw [FinLaw.prod_fst]
    have h2 : (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y)).map
          (fun y => ∑ p : Fin m × Fin m, p.1.val • y (eIdx p)) = Ω.map P'_fn := by
      change _ = ((FinLaw.pi (fun _ : Fin (m * m) => ctx.X)).prod
        (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y))).map
        ((fun y => ∑ p : Fin m × Fin m, p.1.val • y (eIdx p)) ∘ Prod.snd)
      rw [← FinLaw.map_comp]
      change _ = ((FinLaw.pi (fun _ : Fin (m * m) => ctx.X)).prod
        (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y))).snd.map _
      rw [FinLaw.prod_snd]
    rw [h1, h2] at hm
    exact hm
  have hA_conv : Ω.map A_fn = (Ω.map P_fn).convAdd (Ω.map P'_fn) := by
    unfold FinLaw.convAdd
    rw [← hPP'_prod, FinLaw.map_comp]; rfl
  have hHP_le : shannonH (Ω.map P_fn) ≤ shannonH (initialShearA ctx m) := by
    rw [← hA_law, hA_conv]; exact shannonH_le_convAdd_left _ _
  have hHP'_le : shannonH (Ω.map P'_fn) ≤ shannonH (initialShearA ctx m) := by
    rw [← hA_law, hA_conv]; exact shannonH_le_convAdd_right _ _
  -- Step 1: Shear invariance of (P'_fn, R'_fn) gives (A_fn, B_fn + P'_fn) ~ (A_fn, B_fn)
  have hshear_Y : Ω.map (fun xy => (A_fn xy, B_fn xy + P'_fn xy)) = P := by
    -- Express both via ((P_fn, R_fn), (P'_fn, R'_fn)) = (lawX).prod (lawY)
    let lawX := (FinLaw.pi (fun _ : Fin m × Fin m => ctx.X)).map
      (fun q => (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p))
    let lawY := (FinLaw.pi (fun _ : Fin m × Fin m => ctx.Y)).map
      (fun q => (∑ p : Fin m × Fin m, p.1.val • q p, ∑ p : Fin m × Fin m, p.2.val • q p))
    have hPR_prod : Ω.map (fun xy => ((P_fn xy, R_fn xy), (P'_fn xy, R'_fn xy))) =
        lawX.prod lawY := by
      unfold Ω
      have hX : (FinLaw.pi (fun _ : Fin (m * m) => ctx.X)).map
            (fun x => (∑ p : Fin m × Fin m, p.1.val • x (eIdx p),
                       ∑ p : Fin m × Fin m, p.2.val • x (eIdx p))) = lawX := by
        have hre : (FinLaw.pi (fun _ : Fin (m * m) => ctx.X)).map (fun x p => x (eIdx p)) =
            FinLaw.pi (fun _ : Fin m × Fin m => ctx.X) := by
          simpa using finLaw_pi_map_equiv (fun _ : Fin m × Fin m => ctx.X) eIdx.symm
        unfold lawX; rw [← hre, FinLaw.map_comp]; rfl
      have hY : (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y)).map
            (fun y => (∑ p : Fin m × Fin m, p.1.val • y (eIdx p),
                       ∑ p : Fin m × Fin m, p.2.val • y (eIdx p))) = lawY := by
        have hre : (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y)).map (fun y p => y (eIdx p)) =
            FinLaw.pi (fun _ : Fin m × Fin m => ctx.Y) := by
          simpa using finLaw_pi_map_equiv (fun _ : Fin m × Fin m => ctx.Y) eIdx.symm
        unfold lawY; rw [← hre, FinLaw.map_comp]; rfl
      have hm := FinLaw.map_prod_map (FinLaw.pi (fun _ : Fin (m * m) => ctx.X))
        (FinLaw.pi (fun _ : Fin (m * m) => ctx.Y))
        (fun x => (∑ p : Fin m × Fin m, p.1.val • x (eIdx p),
                   ∑ p : Fin m × Fin m, p.2.val • x (eIdx p)))
        (fun y => (∑ p : Fin m × Fin m, p.1.val • y (eIdx p),
                   ∑ p : Fin m × Fin m, p.2.val • y (eIdx p)))
      rw [hX, hY] at hm
      exact hm
    have h1 : Ω.map (fun xy => (A_fn xy, B_fn xy + P'_fn xy)) =
        (lawX.prod (lawY.map (fun ab => (ab.1, ab.2 + ab.1)))).map
          (fun uv => (uv.1.1 + uv.2.1, uv.1.2 + uv.2.2)) := by
      have hprod' : lawX.prod (lawY.map (fun ab => (ab.1, ab.2 + ab.1))) =
          (lawX.prod lawY).map (Prod.map id (fun ab => (ab.1, ab.2 + ab.1))) := by
        rw [FinLaw.map_prod_map, FinLaw.map_id]
      rw [hprod', ← hPR_prod, FinLaw.map_comp, FinLaw.map_comp]
      congr 1; funext xy
      exact Prod.ext rfl (by dsimp only [Function.comp_apply, Prod.map, id_eq, B_fn]; abel)
    rw [h1, gridLinearPair_inv_shear ctx.Y hm hG, ← hPR_prod, FinLaw.map_comp]
    exact hAB_law
  -- Step 2: Submodularity on (B, B + P', A) gives H(P, P', B) + H(A) <= 2 H(A, B)
  have hsubmod : shannonH (Ω.map (fun xy => ((P_fn xy, P'_fn xy), B_fn xy))) +
      shannonH (initialShearA ctx m) ≤ 2 * shannonH P := by
    have hsm := shannonH_submod Ω B_fn (fun xy => B_fn xy + P'_fn xy) A_fn
    have h1 : shannonH (Ω.map (fun xy => ((B_fn xy, B_fn xy + P'_fn xy), A_fn xy))) =
        shannonH (Ω.map (fun xy => ((P_fn xy, P'_fn xy), B_fn xy))) :=
      shannonH_map_eq_of_bij Ω _ _
        (fun t => ((t.2 - (t.1.2 - t.1.1), t.1.2 - t.1.1), t.1.1))
        (fun s => ((s.2, s.2 + s.1.2), s.1.1 + s.1.2))
        (fun xy => Prod.ext (Prod.ext (by dsimp only [A_fn]; abel) (by dsimp only; abel)) rfl)
        (fun xy => Prod.ext (Prod.ext rfl rfl) rfl)
    have h2 : shannonH (Ω.map (fun xy => (B_fn xy, A_fn xy))) = shannonH P := by
      have hmap : (Ω.map (fun xy => (A_fn xy, B_fn xy))).swap =
          Ω.map (fun xy => (B_fn xy, A_fn xy)) := by
        unfold FinLaw.swap; rw [FinLaw.map_comp]; rfl
      rw [← hmap, hAB_law, shannonH_swap]
    have h3 : shannonH (Ω.map (fun xy => (B_fn xy + P'_fn xy, A_fn xy))) = shannonH P := by
      have hmap : (Ω.map (fun xy => (A_fn xy, B_fn xy + P'_fn xy))).swap =
          Ω.map (fun xy => (B_fn xy + P'_fn xy, A_fn xy)) := by
        unfold FinLaw.swap; rw [FinLaw.map_comp]; rfl
      rw [← hmap, hshear_Y, shannonH_swap]
    rw [h1, h2, h3, hA_law] at hsm
    linarith
  -- Step 3: Evaluate I((P, P') : B | A) >= H(P) + H(P') - H(A, B)
  have hI_B_ge : shannonH (Ω.map P_fn) + shannonH (Ω.map P'_fn) - shannonH P ≤
      condMutInfo (Ω.map (fun xy => (((P_fn xy, P'_fn xy), B_fn xy), A_fn xy))) := by
    unfold condMutInfo
    have h1 : shannonH ((Ω.map (fun xy => (((P_fn xy, P'_fn xy), B_fn xy), A_fn xy))).map
          (fun t => (t.1.1, t.2))) =
        shannonH (Ω.map P_fn) + shannonH (Ω.map P'_fn) := by
      rw [FinLaw.map_comp]
      change shannonH (Ω.map (fun xy => ((P_fn xy, P'_fn xy), A_fn xy))) = _
      have hbij : shannonH (Ω.map (fun xy => ((P_fn xy, P'_fn xy), A_fn xy))) =
          shannonH (Ω.map (fun xy => (P_fn xy, P'_fn xy))) :=
        shannonH_pair_self_map Ω (fun xy => (P_fn xy, P'_fn xy)) (fun ab => ab.1 + ab.2)
      rw [hbij, hPP'_prod, shannonH_prod]
    have h2 : shannonH ((Ω.map (fun xy => (((P_fn xy, P'_fn xy), B_fn xy), A_fn xy))).map
          (fun t => (t.1.2, t.2))) = shannonH P := by
      rw [FinLaw.map_comp]
      change shannonH (Ω.map (fun xy => (B_fn xy, A_fn xy))) = shannonH P
      have hmap : (Ω.map (fun xy => (A_fn xy, B_fn xy))).swap =
          Ω.map (fun xy => (B_fn xy, A_fn xy)) := by
        unfold FinLaw.swap; rw [FinLaw.map_comp]; rfl
      rw [← hmap, hAB_law, shannonH_swap]
    have h3 : (Ω.map (fun xy => (((P_fn xy, P'_fn xy), B_fn xy), A_fn xy))).map Prod.snd =
        initialShearA ctx m := by
      rw [FinLaw.map_comp]; exact hA_law
    have h4 : shannonH (Ω.map (fun xy => (((P_fn xy, P'_fn xy), B_fn xy), A_fn xy))) =
        shannonH (Ω.map (fun xy => ((P_fn xy, P'_fn xy), B_fn xy))) :=
      shannonH_map_eq_of_bij Ω _ _ Prod.fst (fun s => (s, s.1.1 + s.1.2))
        (fun _ => rfl) (fun _ => rfl)
    rw [h1, h2, h3, h4]
    linarith
  -- Step 4: Data processing I((P, P') : B | A) <= I((P, P') : Q | A)
  have hI_dp : condMutInfo (Ω.map (fun xy => (((P_fn xy, P'_fn xy), B_fn xy), A_fn xy))) ≤
      condMutInfo (Ω.map (fun xy => (((P_fn xy, P'_fn xy), Q_fn xy), A_fn xy))) := by
    have hdp := condMutInfo_map_fst_le Ω Q_fn (fun xy => (P_fn xy, P'_fn xy)) A_fn
      (fun q => ∑ p : Fin m × Fin m, p.2.val • q (eIdx p))
    have hleft : Ω.map (fun xy => ((∑ p : Fin m × Fin m, p.2.val • Q_fn xy (eIdx p),
        (P_fn xy, P'_fn xy)), A_fn xy)) =
        (Ω.map (fun xy => (((P_fn xy, P'_fn xy), B_fn xy), A_fn xy))).map
          (fun t => ((t.1.2, t.1.1), t.2)) := by
      rw [FinLaw.map_comp]
      congr 1; funext xy
      exact Prod.ext (Prod.ext (hB_of_Q xy).symm rfl) rfl
    have hright : Ω.map (fun xy => ((Q_fn xy, (P_fn xy, P'_fn xy)), A_fn xy)) =
        (Ω.map (fun xy => (((P_fn xy, P'_fn xy), Q_fn xy), A_fn xy))).map
          (fun t => ((t.1.2, t.1.1), t.2)) := by
      rw [FinLaw.map_comp]; rfl
    rw [hleft, hright, condMutInfo_symm, condMutInfo_symm] at hdp
    exact hdp
  -- Step 5: Match hproj (which uses Fin 1 → G) with P_fn, P'_fn, A_fn, Q_fn
  let e1 : (Fin 1 → G) ≃ G :=
    { toFun := fun f => f 0
      invFun := fun g _ => g
      left_inv := fun f => funext (fun i => by fin_cases i; rfl)
      right_inv := fun _ => rfl }
  have hHP1_eq : shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.1)) =
      shannonH (Ω.map P_fn) := by
    rw [← shannonH_map_equiv _ e1, FinLaw.map_comp]
    congr 2; funext xy; exact hlin1 xy
  have hHP2_eq : shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.2)) =
      shannonH (Ω.map P'_fn) := by
    rw [← shannonH_map_equiv _ e1, FinLaw.map_comp]
    congr 2; funext xy; exact hlin2 xy
  have hHA_eq : shannonH (Ω.map (fun xy => (fun j : Fin 1 => linComb (M j) xy.1) +
        (fun j : Fin 1 => linComb (M j) xy.2))) = shannonH (initialShearA ctx m) := by
    rw [← shannonH_map_equiv _ e1, FinLaw.map_comp, ← hA_law]
    congr 2; funext xy
    change linComb (M 0) xy.1 + linComb (M 0) xy.2 = P_fn xy + P'_fn xy
    rw [hlin1 xy, hlin2 xy]
  have hI_eq : condMutInfo (Ω.map (fun xy =>
        (((fun j : Fin 1 => linComb (M j) xy.1, fun j : Fin 1 => linComb (M j) xy.2),
          fun i => xy.1 i + xy.2 i),
         (fun j : Fin 1 => linComb (M j) xy.1) + (fun j : Fin 1 => linComb (M j) xy.2)))) =
      condMutInfo (Ω.map (fun xy => (((P_fn xy, P'_fn xy), Q_fn xy), A_fn xy))) := by
    let eT : (((Fin 1 → G) × (Fin 1 → G)) × (Fin (m * m) → G)) × (Fin 1 → G) ≃
        ((G × G) × (Fin (m * m) → G)) × G :=
      Equiv.prodCongr (Equiv.prodCongr (Equiv.prodCongr e1 e1) (Equiv.refl _)) e1
    set L0 := Ω.map (fun xy =>
        (((fun j : Fin 1 => linComb (M j) xy.1, fun j : Fin 1 => linComb (M j) xy.2),
          fun i => xy.1 i + xy.2 i),
         (fun j : Fin 1 => linComb (M j) xy.1) + (fun j : Fin 1 => linComb (M j) xy.2)))
    have hmap : L0.map eT =
        Ω.map (fun xy => (((P_fn xy, P'_fn xy), Q_fn xy), A_fn xy)) := by
      unfold L0
      rw [FinLaw.map_comp]; congr 1; funext xy
      refine Prod.ext (Prod.ext (Prod.ext (hlin1 xy) (hlin2 xy)) rfl) ?_
      change linComb (M 0) xy.1 + linComb (M 0) xy.2 = P_fn xy + P'_fn xy
      rw [hlin1 xy, hlin2 xy]
    rw [← hmap]
    unfold condMutInfo
    have ha : (L0.map eT).map (fun t => (t.1.1, t.2)) =
        (L0.map (fun t => (t.1.1, t.2))).map (Equiv.prodCongr (Equiv.prodCongr e1 e1) e1) := by
      rw [FinLaw.map_comp L0, FinLaw.map_comp L0]; rfl
    have hb : (L0.map eT).map (fun t => (t.1.2, t.2)) =
        (L0.map (fun t => (t.1.2, t.2))).map (Equiv.prodCongr (Equiv.refl _) e1) := by
      rw [FinLaw.map_comp L0, FinLaw.map_comp L0]; rfl
    have hc : (L0.map eT).map Prod.snd = (L0.map Prod.snd).map e1 := by
      rw [FinLaw.map_comp L0, FinLaw.map_comp L0]; rfl
    rw [ha, hb, hc, shannonH_map_equiv, shannonH_map_equiv, shannonH_map_equiv, shannonH_map_equiv]
  change shannonH (Ω.map (fun xy => (fun j : Fin 1 => linComb (M j) xy.1) +
        (fun j : Fin 1 => linComb (M j) xy.2))) -
      (shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.1)) +
       shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.2))) / 2 +
      condMutInfo (Ω.map (fun xy =>
        (((fun j : Fin 1 => linComb (M j) xy.1, fun j : Fin 1 => linComb (M j) xy.2),
          fun i => xy.1 i + xy.2 i),
         (fun j : Fin 1 => linComb (M j) xy.1) + (fun j : Fin 1 => linComb (M j) xy.2)))) ≤
    ((1 : ℕ) : ℝ) * ctx.D +
      ((shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.1)) +
        shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.2))) / 2 -
       ((1 : ℕ) : ℝ) * ctx.h) / b at hproj
  rw [hHA_eq, hHP1_eq, hHP2_eq, hI_eq] at hproj
  have hI_nn : 0 ≤ condMutInfo (Ω.map (fun xy => (((P_fn xy, P'_fn xy), Q_fn xy), A_fn xy))) :=
    condMutInfo_nonneg _
  have hmut : mutInfo P = 2 * shannonH (initialShearA ctx m) - shannonH P := by
    unfold mutInfo
    rw [initialShearPair_snd_eq_fst ctx m]
    change shannonH (initialShearA ctx m) + shannonH (initialShearA ctx m) - shannonH P = _
    ring
  have hz_le : ((shannonH (Ω.map P_fn) + shannonH (Ω.map P'_fn)) / 2 - ctx.h) / b ≤ t / b :=
    div_le_div_of_nonneg_right (by dsimp only [t]; linarith) (le_of_lt ctx.b_pos)
  have h2t : 2 * (t / b) = 2 * t / b := by ring
  simp only [Nat.cast_one, one_mul] at hproj
  linarith

end InitialShear

/-! ## Section 3: Symmetric Mask Bound (Section 4.2, eq. (4.2) and Asymptotic 6L) -/

section SymmetricMask

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Mask bound ratio `theta(L, b) = (34 L + 17) / (8 (b - 3 L) - 25)` from eq. (4.2). -/
noncomputable def thetaBound (L : ℕ) (b : ℝ) : ℝ :=
  (34 * (L : ℝ) + 17) / (8 * (b - 3 * (L : ℝ)) - 25)

lemma ruzsaSum_self_avg_ge {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) :
    ctx.D ≤ (ruzsaSum ctx.X ctx.X + ruzsaSum ctx.Y ctx.Y) / 2 := by
  have hX := ctx.trial_pair ctx.X ctx.X
  have hY := ctx.trial_pair ctx.Y ctx.Y
  rw [add_self_div_two] at hX hY
  have hg : (ctx.gStar - gapSym F ctx.X) / b + (ctx.gStar - gapSym F ctx.Y) / b = 0 := by
    rw [← add_div]
    have hnum : ctx.gStar - gapSym F ctx.X + (ctx.gStar - gapSym F ctx.Y) = 0 := by
      unfold ExtremalCtx.gStar; ring
    rw [hnum, zero_div]
  linarith

lemma ruzsaDiff_self_avg_ge {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) :
    ctx.D ≤ (ruzsaDiff ctx.X ctx.X + ruzsaDiff ctx.Y ctx.Y) / 2 := by
  have hX := ctx.trial_pair_diff ctx.X ctx.X
  have hY := ctx.trial_pair_diff ctx.Y ctx.Y
  rw [add_self_div_two] at hX hY
  have hg : (ctx.gStar - gapSym F ctx.X) / b + (ctx.gStar - gapSym F ctx.Y) / b = 0 := by
    rw [← add_div]
    have hnum : ctx.gStar - gapSym F ctx.X + (ctx.gStar - gapSym F ctx.Y) = 0 := by
      unfold ExtremalCtx.gStar; ring
    rw [hnum, zero_div]
  linarith

/-- Self-difference bound `d = (d(X, X) + d(Y, Y)) / 2 <= (b + 1) / (b - 1) * D`. -/
theorem ruzsaDiff_self_avg_le {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) :
    (ruzsaDiff ctx.X ctx.X + ruzsaDiff ctx.Y ctx.Y) / 2 ≤ (b + 1) / (b - 1) * ctx.D := by
  set a := (ruzsaSum ctx.X ctx.X + ruzsaSum ctx.Y ctx.Y) / 2
  set d := (ruzsaDiff ctx.X ctx.X + ruzsaDiff ctx.Y ctx.Y) / 2
  set Q := ctx.X.convAdd ctx.Y
  -- Four independent variables (X1, Y1, X2, Y2)
  let Ω : FinLaw ((G × G) × (G × G)) := (ctx.X.prod ctx.Y).prod (ctx.X.prod ctx.Y)
  let Q1 : ((G × G) × (G × G)) → G := fun w => w.1.1 + w.1.2
  let Q2 : ((G × G) × (G × G)) → G := fun w => w.2.1 + w.2.2
  let R1 : ((G × G) × (G × G)) → G := fun w => w.1.1 + w.2.2
  let R2 : ((G × G) × (G × G)) → G := fun w => w.2.1 + w.1.2
  have hQ_H : shannonH Q = ctx.h + ctx.D := by
    unfold Q ExtremalCtx.h ExtremalCtx.D ruzsaSum; ring
  -- Part 1: K_+ = H(Q1 + Q2) - h >= D + (1 - 1/b) * a
  have hKp : ctx.D + (1 - 1 / b) * a ≤ shannonH (Q.convAdd Q) - ctx.h := by
    set S := ctx.X.convAdd ctx.X
    set T := ctx.Y.convAdd ctx.Y
    have hST_eq : S.convAdd T = Q.convAdd Q := by
      have h1 : S.convAdd T = Ω.map (fun w => (w.1.1 + w.2.1) + (w.1.2 + w.2.2)) := by
        let e : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
          { toFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
            invFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have he : Ω.map e = (ctx.X.prod ctx.X).prod (ctx.Y.prod ctx.Y) := by
          ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
          rw [FinLaw.map_p_of_equiv]
          change (ctx.X.p x₁ * ctx.Y.p y₁) * (ctx.X.p x₂ * ctx.Y.p y₂) =
            (ctx.X.p x₁ * ctx.X.p x₂) * (ctx.Y.p y₁ * ctx.Y.p y₂)
          ring
        have hST : ((ctx.X.prod ctx.X).prod (ctx.Y.prod ctx.Y)).map
              (Prod.map (fun p : G × G => p.1 + p.2) (fun p : G × G => p.1 + p.2)) = S.prod T :=
          FinLaw.map_prod_map _ _ _ _
        unfold FinLaw.convAdd
        rw [← hST, ← he, FinLaw.map_comp, FinLaw.map_comp]
        rfl
      have h2 : Q.convAdd Q = Ω.map (fun w => (w.1.1 + w.1.2) + (w.2.1 + w.2.2)) := by
        have hQQ : Ω.map (Prod.map (fun p : G × G => p.1 + p.2) (fun p : G × G => p.1 + p.2)) =
            Q.prod Q := FinLaw.map_prod_map _ _ _ _
        unfold FinLaw.convAdd
        rw [← hQQ, FinLaw.map_comp]
        rfl
      rw [h1, h2]
      congr 1; funext w; abel
    have hgapS : gapSym F ctx.X - ruzsaSum ctx.X ctx.X ≤ gapSym F S := by
      have h1 := (abs_le.mp (F.admissible_convAdd ctx.X ctx.X)).2
      have h2 := (abs_le.mp (F.admissible_convAdd ctx.X.neg ctx.X.neg)).2
      rw [← finLaw_convAdd_neg, shannonH_neg, shannonH_neg] at h2
      unfold gapSym ruzsaSum
      have hmax : max (penMinSubgroup F - F.val ctx.X) (penMinSubgroup F - F.val ctx.X.neg) ≤
          max (penMinSubgroup F - F.val S) (penMinSubgroup F - F.val S.neg) +
            (shannonH S - (shannonH ctx.X + shannonH ctx.X) / 2) :=
        max_le (by linarith [le_max_left (penMinSubgroup F - F.val S) (penMinSubgroup F - F.val S.neg)])
          (by linarith [le_max_right (penMinSubgroup F - F.val S) (penMinSubgroup F - F.val S.neg)])
      linarith
    have hgapT : gapSym F ctx.Y - ruzsaSum ctx.Y ctx.Y ≤ gapSym F T := by
      have h1 := (abs_le.mp (F.admissible_convAdd ctx.Y ctx.Y)).2
      have h2 := (abs_le.mp (F.admissible_convAdd ctx.Y.neg ctx.Y.neg)).2
      rw [← finLaw_convAdd_neg, shannonH_neg, shannonH_neg] at h2
      unfold gapSym ruzsaSum
      have hmax : max (penMinSubgroup F - F.val ctx.Y) (penMinSubgroup F - F.val ctx.Y.neg) ≤
          max (penMinSubgroup F - F.val T) (penMinSubgroup F - F.val T.neg) +
            (shannonH T - (shannonH ctx.Y + shannonH ctx.Y) / 2) :=
        max_le (by linarith [le_max_left (penMinSubgroup F - F.val T) (penMinSubgroup F - F.val T.neg)])
          (by linarith [le_max_right (penMinSubgroup F - F.val T) (penMinSubgroup F - F.val T.neg)])
      linarith
    have htr := ctx.trial_pair S T
    unfold ruzsaSum at htr
    rw [hST_eq] at htr
    have hH_avg : (shannonH S + shannonH T) / 2 = ctx.h + a := by
      dsimp only [a, S, T, ExtremalCtx.h, ruzsaSum]; ring
    have hg_div : (ctx.gStar - (gapSym F S + gapSym F T) / 2) / b ≤ a / b :=
      div_le_div_of_nonneg_right (by unfold ExtremalCtx.gStar; dsimp only [a]; linarith)
        (le_of_lt ctx.b_pos)
    have hmul : (1 - 1 / b) * a = a - a / b := by ring
    linarith
  -- Part 2: K_- = H(Q1, Q2, R1) - 3 * h >= D + (1 - 1/b) * d
  have hKm : ctx.D + (1 - 1 / b) * d ≤
      shannonH (Ω.map (fun w => ((Q1 w, Q2 w), R1 w))) - 3 * ctx.h := by
    let JX : FinLaw (G × G) := (ctx.X.prod ctx.X).map (fun xx => (xx.1, xx.2 - xx.1))
    let JY : FinLaw (G × G) := (ctx.Y.prod ctx.Y).map (fun yy => (yy.2, yy.1 - yy.2))
    have hJX_fst : JX.fst = ctx.X := by
      unfold JX FinLaw.fst; rw [FinLaw.map_comp]; exact FinLaw.prod_fst ctx.X ctx.X
    have hJY_fst : JY.fst = ctx.Y := by
      unfold JY FinLaw.fst; rw [FinLaw.map_comp]; exact FinLaw.prod_snd ctx.Y ctx.Y
    have hJX_snd : JX.snd = ctx.X.convSub ctx.X := by
      unfold JX FinLaw.snd FinLaw.convSub
      rw [FinLaw.map_comp]
      have hsw : (ctx.X.prod ctx.X).swap = ctx.X.prod ctx.X := by
        ext ⟨a, b⟩; rw [FinLaw.swap_p]; change ctx.X.p b * ctx.X.p a = ctx.X.p a * ctx.X.p b; ring
      conv_rhs => rw [← hsw]
      unfold FinLaw.swap; rw [FinLaw.map_comp]; rfl
    have hJY_snd : JY.snd = ctx.Y.convSub ctx.Y := by
      unfold JY FinLaw.snd FinLaw.convSub; rw [FinLaw.map_comp]; rfl
    have hJX_H : shannonH JX = 2 * shannonH ctx.X := by
      unfold JX
      have hbij : shannonH ((ctx.X.prod ctx.X).map (fun xx => (xx.1, xx.2 - xx.1))) =
          shannonH (ctx.X.prod ctx.X) :=
        shannonH_map_eq_self_of_bij (ctx.X.prod ctx.X) _ (fun p => (p.1, p.2 + p.1))
          (fun xx => Prod.ext rfl (by dsimp only; abel))
      rw [hbij, shannonH_prod]; ring
    have hJY_H : shannonH JY = 2 * shannonH ctx.Y := by
      unfold JY
      have hbij : shannonH ((ctx.Y.prod ctx.Y).map (fun yy => (yy.2, yy.1 - yy.2))) =
          shannonH (ctx.Y.prod ctx.Y) :=
        shannonH_map_eq_self_of_bij (ctx.Y.prod ctx.Y) _ (fun p => (p.2 + p.1, p.1))
          (fun yy => Prod.ext (by dsimp only; abel) rfl)
      rw [hbij, shannonH_prod]; ring
    have hIX : mutInfo JX = ruzsaDiff ctx.X ctx.X := by
      unfold mutInfo ruzsaDiff; rw [hJX_fst, hJX_snd, hJX_H]; ring
    have hIY : mutInfo JY = ruzsaDiff ctx.Y ctx.Y := by
      unfold mutInfo ruzsaDiff; rw [hJY_fst, hJY_snd, hJY_H]; ring
    have hcondX : condH JX = shannonH ctx.X - ruzsaDiff ctx.X ctx.X := by
      rw [condH_eq_sub, hJX_H, hJX_snd]; unfold ruzsaDiff; ring
    have hcondY : condH JY = shannonH ctx.Y - ruzsaDiff ctx.Y ctx.Y := by
      rw [condH_eq_sub, hJY_H, hJY_snd]; unfold ruzsaDiff; ring
    have hgX : gapSym F ctx.X - ruzsaDiff ctx.X ctx.X ≤ condGapSym F JX := by
      have h := condGapSym_ge_gapSym_sub_mutInfo F JX
      rwa [hJX_fst, hIX] at h
    have hgY : gapSym F ctx.Y - ruzsaDiff ctx.Y ctx.Y ≤ condGapSym F JY := by
      have h := condGapSym_ge_gapSym_sub_mutInfo F JY
      rwa [hJY_fst, hIY] at h
    -- Sum trial_pair over independent conditionings (c1, c2) of JX and JY
    have hsum_trial :
        ctx.D - d / b ≤
        ∑ c₁ : G, ∑ c₂ : G, JX.snd.p c₁ * JY.snd.p c₂ * ruzsaSum (JX.condSnd c₁) (JY.condSnd c₂) := by
      have hpt : ∑ c₁ : G, ∑ c₂ : G, JX.snd.p c₁ * JY.snd.p c₂ *
            (ctx.D - (ctx.gStar - (gapSym F (JX.condSnd c₁) + gapSym F (JY.condSnd c₂)) / 2) / b) ≤
          ∑ c₁ : G, ∑ c₂ : G, JX.snd.p c₁ * JY.snd.p c₂ * ruzsaSum (JX.condSnd c₁) (JY.condSnd c₂) :=
        Finset.sum_le_sum (fun c₁ _ => Finset.sum_le_sum (fun c₂ _ =>
          mul_le_mul_of_nonneg_left (ctx.trial_pair (JX.condSnd c₁) (JY.condSnd c₂))
            (mul_nonneg (JX.snd.nonneg c₁) (JY.snd.nonneg c₂))))
      have hlhs : ∑ c₁ : G, ∑ c₂ : G, JX.snd.p c₁ * JY.snd.p c₂ *
            (ctx.D - (ctx.gStar - (gapSym F (JX.condSnd c₁) + gapSym F (JY.condSnd c₂)) / 2) / b) =
          ctx.D - (ctx.gStar - (condGapSym F JX + condGapSym F JY) / 2) / b := by
        have hsp : ∀ c₁ c₂ : G, JX.snd.p c₁ * JY.snd.p c₂ *
              (ctx.D - (ctx.gStar - (gapSym F (JX.condSnd c₁) + gapSym F (JY.condSnd c₂)) / 2) / b) =
            JX.snd.p c₁ * (JY.snd.p c₂ * (ctx.D - ctx.gStar / b)) +
            (1 / (2 * b)) * (JY.snd.p c₂ * (JX.snd.p c₁ * gapSym F (JX.condSnd c₁))) +
            (1 / (2 * b)) * (JX.snd.p c₁ * (JY.snd.p c₂ * gapSym F (JY.condSnd c₂))) := by
          intro _ _; ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ c₁ : G, JX.snd.p c₁ * ∑ c₂ : G, JY.snd.p c₂ * (ctx.D - ctx.gStar / b) =
            ctx.D - ctx.gStar / b := by
          have hin : ∀ c₁ : G, JX.snd.p c₁ * ∑ c₂ : G, JY.snd.p c₂ * (ctx.D - ctx.gStar / b) =
              JX.snd.p c₁ * (ctx.D - ctx.gStar / b) := fun c₁ => by
            rw [← Finset.sum_mul, JY.snd.sum_eq_one, one_mul]
          simp_rw [hin]; rw [← Finset.sum_mul, JX.snd.sum_eq_one, one_mul]
        have h2 : ∑ c₁ : G, ∑ c₂ : G, JY.snd.p c₂ * (JX.snd.p c₁ * gapSym F (JX.condSnd c₁)) =
            condGapSym F JX := by
          have hin : ∀ c₁ : G, ∑ c₂ : G, JY.snd.p c₂ * (JX.snd.p c₁ * gapSym F (JX.condSnd c₁)) =
              JX.snd.p c₁ * gapSym F (JX.condSnd c₁) := fun c₁ => by
            rw [← Finset.sum_mul, JY.snd.sum_eq_one, one_mul]
          simp_rw [hin]; rfl
        have h3 : ∑ c₁ : G, JX.snd.p c₁ * ∑ c₂ : G, JY.snd.p c₂ * gapSym F (JY.condSnd c₂) =
            condGapSym F JY := by
          rw [← Finset.sum_mul, JX.snd.sum_eq_one, one_mul]; rfl
        rw [h1, h2, h3]; ring
      rw [hlhs] at hpt
      have hdiv : (ctx.gStar - (condGapSym F JX + condGapSym F JY) / 2) / b ≤ d / b :=
        div_le_div_of_nonneg_right (by unfold ExtremalCtx.gStar; dsimp only [d]; linarith)
          (le_of_lt ctx.b_pos)
      linarith
    -- Identify the conditional sum law with (R1 | (X2 - X1, Y1 - Y2))
    let Jsum : FinLaw (G × (G × G)) :=
      (JX.prod JY).map (fun p => (p.1.1 + p.2.1, (p.1.2, p.2.2)))
    have hJsum_snd : Jsum.snd = JX.snd.prod JY.snd := by
      unfold Jsum FinLaw.snd
      rw [FinLaw.map_comp]
      exact FinLaw.map_prod_map JX JY Prod.snd Prod.snd
    have hJsum_cond : ∀ c₁ c₂ : G, 0 < JX.snd.p c₁ → 0 < JY.snd.p c₂ →
        Jsum.condSnd (c₁, c₂) = (JX.condSnd c₁).convAdd (JY.condSnd c₂) := by
      classical
      intro c₁ c₂ hc₁ hc₂
      have hpos : 0 < Jsum.snd.p (c₁, c₂) := by rw [hJsum_snd]; exact mul_pos hc₁ hc₂
      ext z
      rw [Jsum.condSnd_p_of_pos hpos, hJsum_snd, FinLaw.convAdd_p]
      change Jsum.p (z, (c₁, c₂)) / (JX.snd.p c₁ * JY.snd.p c₂) = _
      have hJp : Jsum.p (z, (c₁, c₂)) = ∑ y : G, JX.p (z - y, c₁) * JY.p (y, c₂) := by
        unfold Jsum; rw [FinLaw.map_p]
        have hfilt : Finset.univ.filter (fun p : (G × G) × (G × G) =>
              (p.1.1 + p.2.1, (p.1.2, p.2.2)) = (z, (c₁, c₂))) =
            Finset.univ.image (fun y : G => ((z - y, c₁), (y, c₂))) := by
          ext ⟨⟨a, d₁⟩, ⟨b, d₂⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
          constructor
          · rintro ⟨hab, rfl, rfl⟩; exact ⟨b, ⟨by rw [← hab]; abel, rfl⟩, rfl, rfl⟩
          · rintro ⟨y, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨sub_add_cancel z y, rfl, rfl⟩
        rw [hfilt, Finset.sum_image (fun y₁ _ y₂ _ h => by
          simp only [Prod.mk.injEq] at h; exact h.2.1)]
        rfl
      rw [hJp, Finset.sum_div]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [JX.condSnd_p_of_pos hc₁, JY.condSnd_p_of_pos hc₂]
      ring
    have hsum_ruzsa : ∑ c₁ : G, ∑ c₂ : G,
          JX.snd.p c₁ * JY.snd.p c₂ * ruzsaSum (JX.condSnd c₁) (JY.condSnd c₂) =
        condH Jsum - (condH JX + condH JY) / 2 := by
      unfold ruzsaSum
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ c₁ : G, ∑ c₂ : G,
            JX.snd.p c₁ * JY.snd.p c₂ * shannonH ((JX.condSnd c₁).convAdd (JY.condSnd c₂)) =
          condH Jsum := by
        unfold condH
        rw [hJsum_snd]
        rw [show ∑ p : G × G, (JX.snd.prod JY.snd).p p * shannonH (Jsum.condSnd p) =
            ∑ c₁ : G, ∑ c₂ : G, (JX.snd.prod JY.snd).p (c₁, c₂) * shannonH (Jsum.condSnd (c₁, c₂))
            from Fintype.sum_prod_type _]
        refine Finset.sum_congr rfl (fun c₁ _ => Finset.sum_congr rfl (fun c₂ _ => ?_))
        change JX.snd.p c₁ * JY.snd.p c₂ * _ = JX.snd.p c₁ * JY.snd.p c₂ * _
        rcases eq_or_lt_of_le (JX.snd.nonneg c₁) with h10 | h1pos
        · simp [← h10]
        · rcases eq_or_lt_of_le (JY.snd.nonneg c₂) with h20 | h2pos
          · simp [← h20]
          · rw [hJsum_cond c₁ c₂ h1pos h2pos]
      have h2 : ∑ c₁ : G, ∑ c₂ : G,
            JX.snd.p c₁ * JY.snd.p c₂ * ((shannonH (JX.condSnd c₁) + shannonH (JY.condSnd c₂)) / 2) =
          (condH JX + condH JY) / 2 := by
        have hsp : ∀ c₁ c₂ : G, JX.snd.p c₁ * JY.snd.p c₂ *
              ((shannonH (JX.condSnd c₁) + shannonH (JY.condSnd c₂)) / 2) =
            (1 / 2) * (JY.snd.p c₂ * (JX.snd.p c₁ * shannonH (JX.condSnd c₁))) +
            (1 / 2) * (JX.snd.p c₁ * (JY.snd.p c₂ * shannonH (JY.condSnd c₂))) := by
          intro _ _; ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        have ha : ∑ c₁ : G, ∑ c₂ : G, JY.snd.p c₂ * (JX.snd.p c₁ * shannonH (JX.condSnd c₁)) =
            condH JX := by
          have hin : ∀ c₁ : G, ∑ c₂ : G, JY.snd.p c₂ * (JX.snd.p c₁ * shannonH (JX.condSnd c₁)) =
              JX.snd.p c₁ * shannonH (JX.condSnd c₁) := fun c₁ => by
            rw [← Finset.sum_mul, JY.snd.sum_eq_one, one_mul]
          simp_rw [hin]; rfl
        have hb' : ∑ c₁ : G, JX.snd.p c₁ * ∑ c₂ : G, JY.snd.p c₂ * shannonH (JY.condSnd c₂) =
            condH JY := by
          rw [← Finset.sum_mul, JX.snd.sum_eq_one, one_mul]; rfl
        rw [ha, hb']; ring
      rw [h1, h2]
    -- Identify shannonH Jsum = shannonH (Ω.map (fun w => ((Q1 w, Q2 w), R1 w)))!
    have hJsum_H : shannonH Jsum = shannonH (Ω.map (fun w => ((Q1 w, Q2 w), R1 w))) := by
      let eSwap : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
        { toFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
          invFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have he : Ω.map eSwap = (ctx.X.prod ctx.X).prod (ctx.Y.prod ctx.Y) := by
        ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
        rw [FinLaw.map_p_of_equiv]
        change (ctx.X.p x₁ * ctx.Y.p y₁) * (ctx.X.p x₂ * ctx.Y.p y₂) =
          (ctx.X.p x₁ * ctx.X.p x₂) * (ctx.Y.p y₁ * ctx.Y.p y₂)
        ring
      have hJprod : (Ω.map eSwap).map (Prod.map (fun xx : G × G => (xx.1, xx.2 - xx.1))
            (fun yy : G × G => (yy.2, yy.1 - yy.2))) = JX.prod JY := by
        rw [he, FinLaw.map_prod_map]
      have hJsum_eq : Jsum = Ω.map (fun w => (R1 w, (Q2 w - R1 w, Q1 w - R1 w))) := by
        unfold Jsum
        rw [← hJprod, FinLaw.map_comp, FinLaw.map_comp]
        congr 1; funext w
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · dsimp only [Function.comp_apply, Prod.map, eSwap, Q1, Q2, R1]; abel
        · dsimp only [Function.comp_apply, Prod.map, eSwap, Q1, Q2, R1]; abel
      rw [hJsum_eq]
      exact shannonH_map_eq_of_bij Ω _ _
        (fun p => ((p.2.2 + p.1, p.2.1 + p.1), p.1))
        (fun q => (q.2, (q.1.2 - q.2, q.1.1 - q.2)))
        (fun w => Prod.ext (Prod.ext (by dsimp only; abel) (by dsimp only; abel)) rfl)
        (fun w => Prod.ext rfl (Prod.ext rfl rfl))
    have hchain := chain_rule Jsum
    rw [hJsum_H, hJsum_snd, shannonH_prod, hJX_snd, hJY_snd] at hchain
    have hH_diff_sum : shannonH (ctx.X.convSub ctx.X) + shannonH (ctx.Y.convSub ctx.Y) =
        2 * ctx.h + 2 * d := by
      dsimp only [d, ExtremalCtx.h, ruzsaDiff]; ring
    have hcond_avg : (condH JX + condH JY) / 2 = ctx.h - d := by
      rw [hcondX, hcondY]; dsimp only [d, ExtremalCtx.h]; ring
    have hmul : (1 - 1 / b) * d = d - d / b := by ring
    linarith
  -- Part 3: K_+ + K_- <= 4 * D via common_function_submod on (Q1, Q2), (R1, R2), Q1 + Q2 = R1 + R2
  have hsum_ub : shannonH (Q.convAdd Q) + shannonH (Ω.map (fun w => ((Q1 w, Q2 w), R1 w))) ≤
      4 * (ctx.h + ctx.D) := by
    have hsm := common_function_submod Ω (fun w => (Q1 w, Q2 w)) (fun w => (R1 w, R2 w))
      (fun w => Q1 w + Q2 w)
      (fun p => p.1 + p.2) (fun p => p.1 + p.2)
      (fun _ => rfl) (fun w => by dsimp only [Q1, Q2, R1, R2]; abel)
    have h1 : shannonH (Ω.map (fun w => ((Q1 w, Q2 w), (R1 w, R2 w)))) =
        shannonH (Ω.map (fun w => ((Q1 w, Q2 w), R1 w))) :=
      shannonH_map_eq_of_bij Ω _ _
        (fun p => (p.1, p.2.1))
        (fun q => (q.1, (q.2, q.1.1 + q.1.2 - q.2)))
        (fun _ => rfl)
        (fun w => Prod.ext rfl (Prod.ext rfl (by dsimp only [Q1, Q2, R1, R2]; abel)))
    have h2 : Ω.map (fun w => Q1 w + Q2 w) = Q.convAdd Q := by
      have hQQ : Ω.map (Prod.map (fun p : G × G => p.1 + p.2) (fun p : G × G => p.1 + p.2)) =
          Q.prod Q := FinLaw.map_prod_map _ _ _ _
      unfold FinLaw.convAdd
      rw [← hQQ, FinLaw.map_comp]; rfl
    have h3 : Ω.map (fun w => (Q1 w, Q2 w)) = Q.prod Q :=
      FinLaw.map_prod_map (ctx.X.prod ctx.Y) (ctx.X.prod ctx.Y)
        (fun p => p.1 + p.2) (fun p => p.1 + p.2)
    have h4 : Ω.map (fun w => (R1 w, R2 w)) = Q.prod Q := by
      let eR : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
        { toFun := fun w => ((w.1.1, w.2.2), (w.2.1, w.1.2))
          invFun := fun w => ((w.1.1, w.2.2), (w.2.1, w.1.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heR : Ω.map eR = Ω := by
        ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
        rw [FinLaw.map_p_of_equiv]
        change (ctx.X.p x₁ * ctx.Y.p y₂) * (ctx.X.p x₂ * ctx.Y.p y₁) =
          (ctx.X.p x₁ * ctx.Y.p y₁) * (ctx.X.p x₂ * ctx.Y.p y₂)
        ring
      have hmap : (Ω.map eR).map (Prod.map (fun p : G × G => p.1 + p.2)
            (fun p : G × G => p.1 + p.2)) = Q.prod Q := by
        rw [heR]; exact FinLaw.map_prod_map _ _ _ _
      rw [← hmap, FinLaw.map_comp]; rfl
    rw [h1, h2, h3, h4, shannonH_prod, hQ_H] at hsm
    linarith
  -- Combine Parts 1, 2, 3 with a >= D
  have ha_ge : ctx.D ≤ a := ruzsaSum_self_avg_ge ctx
  have hb1 : 0 < b - 1 := by linarith [ctx.hb]
  have hw0 : 0 ≤ 1 - 1 / b := by
    have : 1 / b ≤ 1 := by rw [div_le_one ctx.b_pos]; exact le_of_lt ctx.hb
    linarith
  have ha_mul : (1 - 1 / b) * ctx.D ≤ (1 - 1 / b) * a := mul_le_mul_of_nonneg_left ha_ge hw0
  have hcomb : (1 - 1 / b) * d ≤ (1 + 1 / b) * ctx.D := by linarith
  have hrew : (1 - 1 / b) * d = ((b - 1) / b) * d := by
    field_simp [ne_of_gt ctx.b_pos]
  have hrew2 : (1 + 1 / b) * ctx.D = ((b + 1) / b) * ctx.D := by
    field_simp [ne_of_gt ctx.b_pos]
  rw [hrew, hrew2] at hcomb
  have hmul_b : (b - 1) * d ≤ (b + 1) * ctx.D := by
    have := mul_le_mul_of_nonneg_left hcomb (le_of_lt ctx.b_pos)
    have hl : b * ((b - 1) / b * d) = (b - 1) * d := by field_simp [ne_of_gt ctx.b_pos]
    have hr : b * ((b + 1) / b * ctx.D) = (b + 1) * ctx.D := by field_simp [ne_of_gt ctx.b_pos]
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hb1]
  linarith

/-- Projection bound for `Q_1 - Q_2`:
    `H(Q_1 - Q_2) - h <= D + (1 + 1/b) * d <= (17 / 8) * D` for `b >= 27`. -/
theorem shannonH_Q_sub_Q_le {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (hb27 : 27 ≤ b) :
    shannonH ((ctx.X.convAdd ctx.Y).convSub (ctx.X.convAdd ctx.Y)) - ctx.h ≤ (17 / 8) * ctx.D := by
  let assign : Fin 2 → Bool := fun _ => true
  let M : Fin 1 → Fin 2 → ℤ := fun _ i => if i = 0 then 1 else -1
  let piv : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  have hpiv : ∀ j k : Fin 1, M j (piv k) = if j = k then 1 else 0 := by
    intro j k; fin_cases j; fin_cases k; rfl
  have hproj := projection_estimate ctx assign M piv hpiv
  dsimp only at hproj
  set Ω := (FinLaw.pi (fun _ : Fin 2 => ctx.X)).prod (FinLaw.pi (fun _ : Fin 2 => ctx.Y))
  let e1 : (Fin 1 → G) ≃ G :=
    { toFun := fun f => f 0
      invFun := fun g _ => g
      left_inv := fun f => funext (fun i => by fin_cases i; rfl)
      right_inv := fun _ => rfl }
  have hlin : ∀ v : Fin 2 → G, linComb (M 0) v = v 0 - v 1 := by
    intro v; unfold linComb M
    rw [Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  have hpi2 : ∀ L : FinLaw G,
      (FinLaw.pi (fun _ : Fin 2 => L)).map (fun v => v 0 - v 1) = L.convSub L := by
    intro L
    let e2 : (Fin 2 → G) ≃ G × G :=
      { toFun := fun v => (v 0, v 1)
        invFun := fun ab i => if i = 0 then ab.1 else ab.2
        left_inv := fun v => funext (fun i => by fin_cases i <;> rfl)
        right_inv := fun ⟨_, _⟩ => rfl }
    have he2 : (FinLaw.pi (fun _ : Fin 2 => L)).map e2 = L.prod L := by
      ext ⟨a, b⟩
      rw [FinLaw.map_p_of_equiv]
      change ∏ i : Fin 2, L.p (if i = 0 then a else b) = L.p a * L.p b
      rw [Fin.prod_univ_two]; rfl
    unfold FinLaw.convSub
    rw [← he2, FinLaw.map_comp]; rfl
  have hHP1 : shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.1)) =
      shannonH (ctx.X.convSub ctx.X) := by
    rw [← shannonH_map_equiv _ e1, FinLaw.map_comp]
    have h1 : Ω.map (e1 ∘ fun xy (j : Fin 1) => linComb (M j) xy.1) =
        (FinLaw.pi (fun _ : Fin 2 => ctx.X)).map (fun v => v 0 - v 1) := by
      change ((FinLaw.pi (fun _ : Fin 2 => ctx.X)).prod (FinLaw.pi (fun _ : Fin 2 => ctx.Y))).map
        ((fun v => linComb (M 0) v) ∘ Prod.fst) = _
      rw [← FinLaw.map_comp]
      change ((FinLaw.pi (fun _ : Fin 2 => ctx.X)).prod (FinLaw.pi (fun _ : Fin 2 => ctx.Y))).fst.map
        (fun v => linComb (M 0) v) = _
      rw [FinLaw.prod_fst]
      congr 1; funext v; exact hlin v
    rw [h1, hpi2]
  have hHP2 : shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.2)) =
      shannonH (ctx.Y.convSub ctx.Y) := by
    rw [← shannonH_map_equiv _ e1, FinLaw.map_comp]
    have h1 : Ω.map (e1 ∘ fun xy (j : Fin 1) => linComb (M j) xy.2) =
        (FinLaw.pi (fun _ : Fin 2 => ctx.Y)).map (fun v => v 0 - v 1) := by
      change ((FinLaw.pi (fun _ : Fin 2 => ctx.X)).prod (FinLaw.pi (fun _ : Fin 2 => ctx.Y))).map
        ((fun v => linComb (M 0) v) ∘ Prod.snd) = _
      rw [← FinLaw.map_comp]
      change ((FinLaw.pi (fun _ : Fin 2 => ctx.X)).prod (FinLaw.pi (fun _ : Fin 2 => ctx.Y))).snd.map
        (fun v => linComb (M 0) v) = _
      rw [FinLaw.prod_snd]
      congr 1; funext v; exact hlin v
    rw [h1, hpi2]
  have hHsum : shannonH (Ω.map (fun xy => (fun j : Fin 1 => linComb (M j) xy.1) +
        (fun j : Fin 1 => linComb (M j) xy.2))) =
      shannonH ((ctx.X.convAdd ctx.Y).convSub (ctx.X.convAdd ctx.Y)) := by
    rw [← shannonH_map_equiv _ e1, FinLaw.map_comp]
    have hQ := finLaw_pi_prod_map_add (fun _ : Fin 2 => ctx.X) (fun _ : Fin 2 => ctx.Y)
    have h1 : Ω.map (e1 ∘ fun xy => (fun j : Fin 1 => linComb (M j) xy.1) +
          (fun j : Fin 1 => linComb (M j) xy.2)) =
        (Ω.map (fun xy i => xy.1 i + xy.2 i)).map (fun q => q 0 - q 1) := by
      rw [FinLaw.map_comp]
      congr 1; funext xy
      change linComb (M 0) xy.1 + linComb (M 0) xy.2 = (xy.1 0 + xy.2 0) - (xy.1 1 + xy.2 1)
      rw [hlin xy.1, hlin xy.2]; abel
    rw [h1, hQ, hpi2]
  have hI0 : 0 ≤ condMutInfo (Ω.map (fun xy =>
      (((fun j : Fin 1 => linComb (M j) xy.1, fun j : Fin 1 => linComb (M j) xy.2),
        fun i => xy.1 i + xy.2 i),
       (fun j : Fin 1 => linComb (M j) xy.1) + (fun j : Fin 1 => linComb (M j) xy.2)))) :=
    condMutInfo_nonneg _
  change shannonH (Ω.map (fun xy => (fun j : Fin 1 => linComb (M j) xy.1) +
        (fun j : Fin 1 => linComb (M j) xy.2))) -
      (shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.1)) +
       shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.2))) / 2 +
      condMutInfo (Ω.map (fun xy =>
        (((fun j : Fin 1 => linComb (M j) xy.1, fun j : Fin 1 => linComb (M j) xy.2),
          fun i => xy.1 i + xy.2 i),
         (fun j : Fin 1 => linComb (M j) xy.1) + (fun j : Fin 1 => linComb (M j) xy.2)))) ≤
    ((1 : ℕ) : ℝ) * ctx.D +
      ((shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.1)) +
        shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.2))) / 2 -
       ((1 : ℕ) : ℝ) * ctx.h) / b at hproj
  rw [hHsum, hHP1, hHP2] at hproj
  simp only [Nat.cast_one, one_mul] at hproj
  set d := (ruzsaDiff ctx.X ctx.X + ruzsaDiff ctx.Y ctx.Y) / 2
  have havg : (shannonH (ctx.X.convSub ctx.X) + shannonH (ctx.Y.convSub ctx.Y)) / 2 = ctx.h + d := by
    dsimp only [d, ExtremalCtx.h, ruzsaDiff]; ring
  rw [havg] at hproj
  have hstep : shannonH ((ctx.X.convAdd ctx.Y).convSub (ctx.X.convAdd ctx.Y)) - ctx.h ≤
      ctx.D + (1 + 1 / b) * d := by
    have hrew1 : ctx.h + d - ctx.h = d := by ring
    rw [hrew1] at hproj
    have : (1 + 1 / b) * d = d + d / b := by ring
    linarith
  have hd_le := ruzsaDiff_self_avg_le ctx
  have h1pb_nn : 0 ≤ 1 + 1 / b := by positivity
  have hmul : (1 + 1 / b) * d ≤ (1 + 1 / b) * ((b + 1) / (b - 1) * ctx.D) :=
    mul_le_mul_of_nonneg_left hd_le h1pb_nn
  have hnum_bound : 1 + (1 + 1 / b) * ((b + 1) / (b - 1)) ≤ 17 / 8 := by
    have hbpos : 0 < b := ctx.b_pos
    have hb1pos : 0 < b - 1 := by linarith
    have hden : 0 < 8 * b * (b - 1) := by positivity
    rw [← sub_nonneg]
    have hident : 17 / 8 - (1 + (1 + 1 / b) * ((b + 1) / (b - 1))) =
        ((b - 27) ^ 2 + 29 * (b - 27) + 46) / (8 * b * (b - 1)) := by
      field_simp [ne_of_gt hbpos, ne_of_gt hb1pos]
      ring
    rw [hident]
    exact div_nonneg (by nlinarith) (le_of_lt hden)
  have hD_mul := mul_le_mul_of_nonneg_right hnum_bound (le_of_lt ctx.D_pos)
  have hassoc : (1 + 1 / b) * ((b + 1) / (b - 1) * ctx.D) =
      (1 + 1 / b) * ((b + 1) / (b - 1)) * ctx.D := by ring
  linarith

/-- Positive `r`-fold i.i.d. sum of `Q`. -/
noncomputable def posSumQ (Q : FinLaw G) (r : ℕ) : FinLaw G :=
  (FinLaw.pi (fun _ : Fin r => Q)).map (fun f => ∑ i : Fin r, f i)

/-- Symmetrized sum `N_{2k}`: sum of `k` independent copies of `Q_1 - Q_2`. -/
noncomputable def symSumQ (Q : FinLaw G) (k : ℕ) : FinLaw G :=
  posSumQ (Q.convSub Q) k

lemma posSumQ_zero (Q : FinLaw G) : posSumQ Q 0 = FinLaw.dirac 0 := by
  classical
  ext x
  unfold posSumQ FinLaw.dirac
  rw [FinLaw.map_p]
  have h0 : ∀ f : Fin 0 → G, (∑ i : Fin 0, f i) = 0 := fun _ => Finset.sum_empty
  simp_rw [h0]
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, Finset.filter_true]
    exact (FinLaw.pi (fun _ : Fin 0 => Q)).sum_eq_one
  · have hne : (0 : G) ≠ x := Ne.symm hx
    simp [hne, hx]

lemma posSumQ_one (Q : FinLaw G) : posSumQ Q 1 = Q := by
  unfold posSumQ
  let e1 : (Fin 1 → G) ≃ G :=
    { toFun := fun f => f 0
      invFun := fun x _ => x
      left_inv := fun f => funext (fun i => by fin_cases i; rfl)
      right_inv := fun _ => rfl }
  have hfun : (fun f : Fin 1 → G => ∑ i : Fin 1, f i) = e1 := by
    funext f; exact Fin.sum_univ_one f
  rw [hfun]
  ext x
  rw [FinLaw.map_p_of_equiv]
  change ∏ i : Fin 1, Q.p x = Q.p x
  exact Fin.prod_univ_one _

lemma posSumQ_add (Q : FinLaw G) (a b : ℕ) :
    posSumQ Q (a + b) = (posSumQ Q a).convAdd (posSumQ Q b) := by
  unfold posSumQ
  let eSum : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  have h1 := finLaw_pi_prod_equiv_sum (fun _ : Fin a => Q) (fun _ : Fin b => Q)
  have h2 := finLaw_pi_map_equiv (fun _ : Fin (a + b) => Q) eSum
  have hpi : ((FinLaw.pi (fun _ : Fin a => Q)).prod (FinLaw.pi (fun _ : Fin b => Q))).map
      (fun p k => (Sum.elim p.1 p.2) (eSum.symm k)) = FinLaw.pi (fun _ : Fin (a + b) => Q) := by
    have heq : (fun _ : Fin a ⊕ Fin b => Q) = Sum.elim (fun _ : Fin a => Q) (fun _ : Fin b => Q) := by
      funext x; cases x <;> rfl
    rw [heq] at h2
    rw [← h2, ← h1, FinLaw.map_comp]; rfl
  rw [← hpi, FinLaw.map_comp]
  unfold FinLaw.convAdd
  rw [← FinLaw.map_prod_map, FinLaw.map_comp]
  congr 1; funext ⟨f, g⟩
  dsimp only [Function.comp_apply, Prod.map]
  rw [← Fintype.sum_equiv eSum _ _ (fun _ => rfl)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

lemma posSumQ_mul (Q : FinLaw G) (r k : ℕ) :
    posSumQ (posSumQ Q r) k = posSumQ Q (k * r) := by
  induction k with
  | zero => simp [posSumQ_zero]
  | succ k ih =>
    rw [posSumQ_add, ih, posSumQ_one, Nat.succ_mul, posSumQ_add]

lemma posSumQ_neg (Q : FinLaw G) (r : ℕ) :
    (posSumQ Q r).neg = posSumQ Q.neg r := by
  induction r with
  | zero =>
    rw [posSumQ_zero, posSumQ_zero]
    classical
    ext x; rw [FinLaw.neg_p]; unfold FinLaw.dirac; simp
  | succ r ih =>
    rw [posSumQ_add, finLaw_convAdd_neg, ih, posSumQ_one, posSumQ_add, posSumQ_one]

lemma convSub_self_neg (Q : FinLaw G) : (Q.convSub Q).neg = Q.convSub Q := by
  rw [FinLaw.convSub_eq_convAdd_neg, finLaw_convAdd_neg, FinLaw.neg_neg, FinLaw.convAdd_comm]

lemma symSumQ_zero (Q : FinLaw G) : symSumQ Q 0 = FinLaw.dirac 0 := posSumQ_zero _
lemma symSumQ_one (Q : FinLaw G) : symSumQ Q 1 = Q.convSub Q := posSumQ_one _
lemma symSumQ_add (Q : FinLaw G) (a b : ℕ) :
    symSumQ Q (a + b) = (symSumQ Q a).convAdd (symSumQ Q b) := posSumQ_add _ a b
lemma symSumQ_neg (Q : FinLaw G) (k : ℕ) : (symSumQ Q k).neg = symSumQ Q k := by
  unfold symSumQ; rw [posSumQ_neg, convSub_self_neg]

lemma symSumQ_eq_posSumQ_convSub (Q : FinLaw G) (k : ℕ) :
    symSumQ Q k = (posSumQ Q k).convAdd (posSumQ Q k).neg := by
  induction k with
  | zero =>
    rw [symSumQ_zero, posSumQ_zero]
    have hneg : (FinLaw.dirac (0 : G)).neg = FinLaw.dirac 0 := by
      classical ext x; rw [FinLaw.neg_p]; unfold FinLaw.dirac; simp
    rw [hneg, finLaw_convAdd_dirac_zero]
  | succ k ih =>
    rw [symSumQ_add, ih, symSumQ_one, FinLaw.convSub_eq_convAdd_neg,
      posSumQ_add, posSumQ_one, finLaw_convAdd_neg]
    calc ((posSumQ Q k).convAdd (posSumQ Q k).neg).convAdd (Q.convAdd Q.neg)
        = (posSumQ Q k).convAdd ((posSumQ Q k).neg.convAdd (Q.convAdd Q.neg)) :=
          finLaw_convAdd_assoc _ _ _
      _ = (posSumQ Q k).convAdd (Q.convAdd ((posSumQ Q k).neg.convAdd Q.neg)) := by
          congr 1
          rw [← finLaw_convAdd_assoc, FinLaw.convAdd_comm (posSumQ Q k).neg Q, finLaw_convAdd_assoc]
      _ = ((posSumQ Q k).convAdd Q).convAdd ((posSumQ Q k).neg.convAdd Q.neg) :=
          (finLaw_convAdd_assoc _ _ _).symm

lemma symSumQ_mono_shannonH (Q : FinLaw G) {a b : ℕ} (hab : a ≤ b) :
    shannonH (symSumQ Q a) ≤ shannonH (symSumQ Q b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [symSumQ_add]
  exact shannonH_le_convAdd_left _ _

/-- Doubling step for `N_{2k}` via Lemma 4.1 (`projection_estimate`):
    `H(N_{4k}) - H(N_{2k}) <= D + (H(N_{2k}) - h) / b` for every `k >= 1`. -/
theorem symSumQ_double_step {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {k : ℕ} (hk : 1 ≤ k) :
    let Q := ctx.X.convAdd ctx.Y
    shannonH (symSumQ Q (2 * k)) - shannonH (symSumQ Q k) ≤
      ctx.D + (shannonH (symSumQ Q k) - ctx.h) / b := by
  intro Q
  -- 4k columns indexed by (Bool × Bool) × Fin k:
  -- first Bool = sign (false -> +1, true -> -1), second Bool = block (false -> (X,Y), true -> (Y,X))
  let eBool2 : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then 1 else 0
      invFun := fun i => decide (i = 1)
      left_inv := fun b => by cases b <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  let eIdx : ((Bool × Bool) × Fin k) ≃ Fin ((2 * 2) * k) :=
    (Equiv.prodCongr ((Equiv.prodCongr eBool2 eBool2).trans finProdFinEquiv) (Equiv.refl _)).trans
      finProdFinEquiv
  let assign : Fin ((2 * 2) * k) → Bool := fun idx => !(eIdx.symm idx).1.2
  let M : Fin 1 → Fin ((2 * 2) * k) → ℤ := fun _ idx =>
    if (eIdx.symm idx).1.1 then -1 else 1
  let piv : Fin 1 ↪ Fin ((2 * 2) * k) :=
    ⟨fun _ => eIdx ((false, false), ⟨0, by omega⟩), fun a c _ => Subsingleton.elim a c⟩
  have hpiv : ∀ j l : Fin 1, M j (piv l) = if j = l then 1 else 0 := by
    intro j l; fin_cases j; fin_cases l
    change (if (eIdx.symm (eIdx ((false, false), ⟨0, by omega⟩))).1.1 then (-1 : ℤ) else 1) = 1
    simp
  have hproj := projection_estimate ctx assign M piv hpiv
  dsimp only at hproj
  set colX : Fin ((2 * 2) * k) → FinLaw G := fun i => if assign i then ctx.X else ctx.Y
  set colY : Fin ((2 * 2) * k) → FinLaw G := fun i => if assign i then ctx.Y else ctx.X
  set Ω := (FinLaw.pi colX).prod (FinLaw.pi colY)
  let e1 : (Fin 1 → G) ≃ G :=
    { toFun := fun f => f 0
      invFun := fun g _ => g
      left_inv := fun f => funext (fun i => by fin_cases i; rfl)
      right_inv := fun _ => rfl }
  have hlin : ∀ v : Fin ((2 * 2) * k) → G,
      linComb (M 0) v =
        ∑ j : Fin k, ((v (eIdx ((false, false), j)) + v (eIdx ((false, true), j))) -
                      (v (eIdx ((true, false), j)) + v (eIdx ((true, true), j)))) := by
    intro v; unfold linComb M
    rw [← Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, neg_smul, one_smul]
    abel
  have hblock : ∀ (flag : Bool),
      let col : Fin ((2 * 2) * k) → FinLaw G :=
        fun idx => if (eIdx.symm idx).1.2 == flag then ctx.Y else ctx.X
      (FinLaw.pi col).map (fun v => linComb (M 0) v) = symSumQ Q k := by
    intro flag col
    -- Split by the second Bool (block) into false-block and true-block, each indexed by Bool × Fin k
    let eSplit : (Bool × Fin k) ⊕ (Bool × Fin k) ≃ Fin ((2 * 2) * k) :=
      { toFun := Sum.elim (fun p => eIdx ((p.1, false), p.2)) (fun p => eIdx ((p.1, true), p.2))
        invFun := fun idx =>
          if (eIdx.symm idx).1.2 then Sum.inr ((eIdx.symm idx).1.1, (eIdx.symm idx).2)
          else Sum.inl ((eIdx.symm idx).1.1, (eIdx.symm idx).2)
        left_inv := fun x => by cases x <;> simp
        right_inv := fun idx => by
          rcases h : eIdx.symm idx with ⟨⟨s, bl⟩, j⟩
          have hk' : eIdx ((s, bl), j) = idx := by rw [← h]; exact eIdx.apply_symm_apply idx
          cases bl <;> simp [h, hk'] }
    let cF : Bool × Fin k → FinLaw G := fun p => col (eIdx ((p.1, false), p.2))
    let cT : Bool × Fin k → FinLaw G := fun p => col (eIdx ((p.1, true), p.2))
    have hpi1 : ((FinLaw.pi cF).prod (FinLaw.pi cT)).map
        (fun xy idx => (Sum.elim xy.1 xy.2) (eSplit.symm idx)) = FinLaw.pi col := by
      have h1 := finLaw_pi_prod_equiv_sum cF cT
      have h2 := finLaw_pi_map_equiv col eSplit
      have heq : (fun x => col (eSplit x)) = Sum.elim cF cT := by
        funext x; cases x <;> rfl
      rw [heq] at h2
      rw [← h2, ← h1, FinLaw.map_comp]; rfl
    have hsumQ : (FinLaw.pi col).map (fun v (p : Bool × Fin k) =>
          v (eIdx ((p.1, false), p.2)) + v (eIdx ((p.1, true), p.2))) =
        FinLaw.pi (fun _ : Bool × Fin k => Q) := by
      rw [← hpi1, FinLaw.map_comp]
      have hsimp : ((fun v (p : Bool × Fin k) =>
            v (eIdx ((p.1, false), p.2)) + v (eIdx ((p.1, true), p.2))) ∘
            fun xy idx => (Sum.elim xy.1 xy.2) (eSplit.symm idx)) =
          (fun xy : (Bool × Fin k → G) × (Bool × Fin k → G) => fun p => xy.1 p + xy.2 p) := by
        funext ⟨x, y⟩; funext p; dsimp only [Function.comp_apply, eSplit]; simp
      rw [hsimp, finLaw_pi_prod_map_add]
      congr 1; funext p; dsimp only [cF, cT, col, Q]
      cases flag <;> simp [FinLaw.convAdd_comm]
    -- Now split Bool × Fin k by the first Bool into (Fin k) ⊕ (Fin k) to get Q.convSub Q
    have hsubQ : (FinLaw.pi (fun _ : Bool × Fin k => Q)).map
        (fun q (j : Fin k) => q (false, j) - q (true, j)) =
        FinLaw.pi (fun _ : Fin k => Q.convSub Q) := by
      let eSign : Fin k ⊕ Fin k ≃ Bool × Fin k :=
        { toFun := Sum.elim (fun j => (false, j)) (fun j => (true, j))
          invFun := fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun ⟨b, j⟩ => by cases b <;> rfl }
      have h1 := finLaw_pi_prod_equiv_sum (fun _ : Fin k => Q) (fun _ : Fin k => Q)
      have h2 := finLaw_pi_map_equiv (fun _ : Bool × Fin k => Q) eSign
      have hpi2 : ((FinLaw.pi (fun _ : Fin k => Q)).prod (FinLaw.pi (fun _ : Fin k => Q))).map
          (fun xy p => (Sum.elim xy.1 xy.2) (eSign.symm p)) =
          FinLaw.pi (fun _ : Bool × Fin k => Q) := by
        have heq : (fun _ : Fin k ⊕ Fin k => Q) = Sum.elim (fun _ : Fin k => Q) (fun _ : Fin k => Q) := by
          funext x; cases x <;> rfl
        rw [heq] at h2
        rw [← h2, ← h1, FinLaw.map_comp]; rfl
      rw [← hpi2, FinLaw.map_comp]
      have hneg : ((FinLaw.pi (fun _ : Fin k => Q)).prod (FinLaw.pi (fun _ : Fin k => Q))).map
          (Prod.map id (fun y j => -y j)) =
          (FinLaw.pi (fun _ : Fin k => Q)).prod (FinLaw.pi (fun _ : Fin k => Q.neg)) := by
        rw [FinLaw.map_prod_map, FinLaw.map_id]
        congr 1
        let eNeg : (Fin k → G) ≃ (Fin k → G) :=
          { toFun := fun y j => -y j
            invFun := fun y j => -y j
            left_inv := fun y => funext (fun j => neg_neg (y j))
            right_inv := fun y => funext (fun j => neg_neg (y j)) }
        ext f
        change ((FinLaw.pi (fun _ : Fin k => Q)).map eNeg).p f = _
        rw [FinLaw.map_p_of_equiv]
        change ∏ j : Fin k, Q.p (-f j) = ∏ j : Fin k, Q.neg.p (f j)
        exact Finset.prod_congr rfl (fun j _ => (FinLaw.neg_p Q (f j)).symm)
      have hcomp2 : ((fun q (j : Fin k) => q (false, j) - q (true, j)) ∘
            fun xy p => (Sum.elim xy.1 xy.2) (eSign.symm p)) =
          (fun xy : (Fin k → G) × (Fin k → G) => fun j => xy.1 j + xy.2 j) ∘
            Prod.map id (fun y j => -y j) := by
        funext ⟨x, y⟩; funext j
        simp only [Function.comp_apply, Prod.map, id_eq, eSign, sub_eq_add_neg]; rfl
      rw [hcomp2, ← FinLaw.map_comp, hneg, finLaw_pi_prod_map_add]
      congr 1; funext j; exact (FinLaw.convSub_eq_convAdd_neg Q Q).symm
    have hfun : (fun v => linComb (M 0) v) =
        (fun f : Fin k → G => ∑ j : Fin k, f j) ∘
        ((fun q (j : Fin k) => q (false, j) - q (true, j)) ∘
          (fun v (p : Bool × Fin k) => v (eIdx ((p.1, false), p.2)) + v (eIdx ((p.1, true), p.2)))) := by
      funext v; exact hlin v
    rw [hfun, ← FinLaw.map_comp, ← FinLaw.map_comp, hsumQ, hsubQ]; rfl
  have hcolX_eq : colX = fun idx => if (eIdx.symm idx).1.2 == true then ctx.Y else ctx.X := by
    funext idx; dsimp only [colX, assign]; by_cases h : (eIdx.symm idx).1.2 <;> simp [h]
  have hcolY_eq : colY = fun idx => if (eIdx.symm idx).1.2 == false then ctx.Y else ctx.X := by
    funext idx; dsimp only [colY, assign]; by_cases h : (eIdx.symm idx).1.2 <;> simp [h]
  have hP1 : (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.1)).map e1 = symSumQ Q k := by
    rw [FinLaw.map_comp]
    change ((FinLaw.pi colX).prod (FinLaw.pi colY)).map
      ((fun v => linComb (M 0) v) ∘ Prod.fst) = _
    rw [← FinLaw.map_comp]
    change ((FinLaw.pi colX).prod (FinLaw.pi colY)).fst.map (fun v => linComb (M 0) v) = _
    rw [FinLaw.prod_fst, hcolX_eq, hblock true]
  have hP2 : (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.2)).map e1 = symSumQ Q k := by
    rw [FinLaw.map_comp]
    change ((FinLaw.pi colX).prod (FinLaw.pi colY)).map
      ((fun v => linComb (M 0) v) ∘ Prod.snd) = _
    rw [← FinLaw.map_comp]
    change ((FinLaw.pi colX).prod (FinLaw.pi colY)).snd.map (fun v => linComb (M 0) v) = _
    rw [FinLaw.prod_snd, hcolY_eq, hblock false]
  have hPsum : (Ω.map (fun xy => (fun j : Fin 1 => linComb (M j) xy.1) +
        (fun j : Fin 1 => linComb (M j) xy.2))).map e1 = symSumQ Q (2 * k) := by
    rw [FinLaw.map_comp]
    have h2k : symSumQ Q (2 * k) = (symSumQ Q k).convAdd (symSumQ Q k) := by
      rw [two_mul, symSumQ_add]
    rw [h2k]
    have hprod : Ω.map (fun xy => (linComb (M 0) xy.1, linComb (M 0) xy.2)) =
        (symSumQ Q k).prod (symSumQ Q k) := by
      have hm := FinLaw.map_prod_map (FinLaw.pi colX) (FinLaw.pi colY)
        (fun v => linComb (M 0) v) (fun v => linComb (M 0) v)
      have hx : (FinLaw.pi colX).map (fun v => linComb (M 0) v) = symSumQ Q k := by
        rw [hcolX_eq, hblock true]
      have hy : (FinLaw.pi colY).map (fun v => linComb (M 0) v) = symSumQ Q k := by
        rw [hcolY_eq, hblock false]
      rw [hx, hy] at hm; exact hm
    unfold FinLaw.convAdd
    rw [← hprod, FinLaw.map_comp]; rfl
  have hHP1 : shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.1)) =
      shannonH (symSumQ Q k) := by rw [← shannonH_map_equiv _ e1, hP1]
  have hHP2 : shannonH (Ω.map (fun xy (j : Fin 1) => linComb (M j) xy.2)) =
      shannonH (symSumQ Q k) := by rw [← shannonH_map_equiv _ e1, hP2]
  have hHPsum : shannonH (Ω.map (fun xy => (fun j : Fin 1 => linComb (M j) xy.1) +
        (fun j : Fin 1 => linComb (M j) xy.2))) = shannonH (symSumQ Q (2 * k)) := by
    rw [← shannonH_map_equiv _ e1, hPsum]
  have hI0 : 0 ≤ condMutInfo (Ω.map (fun xy =>
      (((fun j : Fin 1 => linComb (M j) xy.1, fun j : Fin 1 => linComb (M j) xy.2),
        fun i => xy.1 i + xy.2 i),
       (fun j : Fin 1 => linComb (M j) xy.1) + (fun j : Fin 1 => linComb (M j) xy.2)))) :=
    condMutInfo_nonneg _
  rw [hHP1, hHP2, hHPsum] at hproj
  simp only [Nat.cast_one, one_mul, add_self_div_two] at hproj
  linarith

/-- Rational linear-recurrence bound for `t_{2^S}` and doubling increments `t_{2v} - t_v`. -/
lemma symSumQ_pow_rational_bound {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (hb27 : 27 ≤ b) {S : ℕ} (hS : 1 ≤ S)
    (hR : (S : ℝ) + 9 / 8 < b) :
    let Q := ctx.X.convAdd ctx.Y
    let R₀ : ℝ := (S : ℝ) + 9 / 8
    let K₀ : ℝ := b / (b - R₀)
    (shannonH (symSumQ Q (2 ^ (S - 1))) - ctx.h ≤ R₀ * K₀ * ctx.D) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (S - 1) →
      shannonH (symSumQ Q (2 * k)) - shannonH (symSumQ Q k) ≤ K₀ * ctx.D) := by
  intro Q R₀ K₀
  have hden : 0 < b - R₀ := by dsimp only [R₀]; linarith
  have hK₀_ge1 : 1 ≤ K₀ := by
    dsimp only [K₀]; rw [one_le_div hden]; dsimp only [R₀]; linarith
  have hK₀_id : 1 + R₀ * K₀ / b = K₀ := by
    dsimp only [K₀]; field_simp [ne_of_gt ctx.b_pos, ne_of_gt hden]; ring
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ S →
      shannonH (symSumQ Q (2 ^ (j - 1))) - ctx.h ≤ ((j : ℝ) + 9 / 8) * K₀ * ctx.D := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjS
      by_cases hj0 : j = 0
      · subst hj0
        simp only [zero_add, Nat.sub_self, pow_zero, symSumQ_one]
        have hbase := shannonH_Q_sub_Q_le ctx hb27
        have h17 : ((1 : ℝ) + 9 / 8) = 17 / 8 := by norm_num
        have hcast1 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
        have : (17 / 8) * ctx.D ≤ (17 / 8) * K₀ * ctx.D := by nlinarith [ctx.D_pos]
        linarith
      · have hj1 : 1 ≤ j := by omega
        have hjS' : j ≤ S := by omega
        have hprev := ih hj1 hjS'
        have hpow_pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
        have hstep := symSumQ_double_step ctx hpow_pos
        have hexp : 2 * 2 ^ (j - 1) = 2 ^ j := by
          have : j = (j - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ, mul_comm]
        rw [hexp] at hstep
        simp only [Nat.add_sub_cancel]
        have hj_le_R : ((j : ℝ) + 9 / 8) ≤ R₀ := by
          dsimp only [R₀]
          have : (j : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hjS'
          linarith
        have hdiv : (shannonH (symSumQ Q (2 ^ (j - 1))) - ctx.h) / b ≤
            R₀ * K₀ * ctx.D / b := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt ctx.b_pos)
          have hKpos : 0 ≤ K₀ * ctx.D := mul_nonneg (by linarith) (le_of_lt ctx.D_pos)
          calc shannonH (symSumQ Q (2 ^ (j - 1))) - ctx.h
              ≤ ((j : ℝ) + 9 / 8) * K₀ * ctx.D := hprev
            _ ≤ R₀ * (K₀ * ctx.D) := by nlinarith
            _ = R₀ * K₀ * ctx.D := by ring
        have hcomb : ctx.D + R₀ * K₀ * ctx.D / b = K₀ * ctx.D := by
          calc ctx.D + R₀ * K₀ * ctx.D / b = (1 + R₀ * K₀ / b) * ctx.D := by ring
            _ = K₀ * ctx.D := by rw [hK₀_id]
        push_cast
        linarith
  have htop : shannonH (symSumQ Q (2 ^ (S - 1))) - ctx.h ≤ R₀ * K₀ * ctx.D := hind S hS (le_refl S)
  refine ⟨htop, ?_⟩
  intro k hk hkle
  have hstep := symSumQ_double_step ctx hk
  have hmono := symSumQ_mono_shannonH Q hkle
  have hdiv : (shannonH (symSumQ Q k) - ctx.h) / b ≤ R₀ * K₀ * ctx.D / b :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt ctx.b_pos)
  have hcomb : ctx.D + R₀ * K₀ * ctx.D / b = K₀ * ctx.D := by
    calc ctx.D + R₀ * K₀ * ctx.D / b = (1 + R₀ * K₀ / b) * ctx.D := by ring
      _ = K₀ * ctx.D := by rw [hK₀_id]
  linarith

/-- Exponential linear-recurrence bound for `t_{2^S}` and doubling increments `t_{2v} - t_v`. -/
lemma symSumQ_pow_exp_bound {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (hb27 : 27 ≤ b) {S : ℕ} (hS : 1 ≤ S) :
    let Q := ctx.X.convAdd ctx.Y
    let M := (1 + 1 / b) ^ (S - 1) * (1 + 17 / (8 * b))
    (shannonH (symSumQ Q (2 ^ (S - 1))) - ctx.h ≤ (M - 1) * b * ctx.D) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (S - 1) →
      shannonH (symSumQ Q (2 * k)) - shannonH (symSumQ Q k) ≤ M * ctx.D) := by
  intro Q M
  have hbpos := ctx.b_pos
  have hbase : shannonH (symSumQ Q (2 ^ (S - 1))) - ctx.h + b * ctx.D ≤
      (1 + 1 / b) ^ (S - 1) * ((17 / 8) * ctx.D + b * ctx.D) := by
    have hind : ∀ j : ℕ, 1 ≤ j →
        shannonH (symSumQ Q (2 ^ (j - 1))) - ctx.h + b * ctx.D ≤
        (1 + 1 / b) ^ (j - 1) * ((17 / 8) * ctx.D + b * ctx.D) := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hj0 : j = 0
        · subst hj0
          simp only [zero_add, Nat.sub_self, pow_zero, one_mul, symSumQ_one]
          linarith [shannonH_Q_sub_Q_le ctx hb27]
        · have hj1 : 1 ≤ j := by omega
          have hprev := ih hj1
          have hpow_pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
          have hstep := symSumQ_double_step ctx hpow_pos
          have hexp : 2 * 2 ^ (j - 1) = 2 ^ j := by
            have : j = (j - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ, mul_comm]
          rw [hexp] at hstep
          simp only [Nat.add_sub_cancel]
          have hrec : shannonH (symSumQ Q (2 ^ j)) - ctx.h + b * ctx.D ≤
              (1 + 1 / b) * (shannonH (symSumQ Q (2 ^ (j - 1))) - ctx.h + b * ctx.D) := by
            have hrew : (1 + 1 / b) * (shannonH (symSumQ Q (2 ^ (j - 1))) - ctx.h + b * ctx.D) =
                (shannonH (symSumQ Q (2 ^ (j - 1))) - ctx.h) +
                (shannonH (symSumQ Q (2 ^ (j - 1))) - ctx.h) / b + ctx.D + b * ctx.D := by
              field_simp [ne_of_gt hbpos]; ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 1 + 1 / b by positivity)
          have hexp2 : (1 + 1 / b) * (1 + 1 / b) ^ (j - 1) = (1 + 1 / b) ^ j := by
            have : j = (j - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ']
          calc shannonH (symSumQ Q (2 ^ j)) - ctx.h + b * ctx.D
              ≤ (1 + 1 / b) * ((1 + 1 / b) ^ (j - 1) * ((17 / 8) * ctx.D + b * ctx.D)) :=
                hrec.trans hmul
            _ = (1 + 1 / b) ^ j * ((17 / 8) * ctx.D + b * ctx.D) := by
                rw [← mul_assoc, hexp2]
    exact hind S hS
  have hM_eq : (1 + 1 / b) ^ (S - 1) * ((17 / 8) * ctx.D + b * ctx.D) = M * b * ctx.D := by
    dsimp only [M]; field_simp [ne_of_gt hbpos]; ring
  rw [hM_eq] at hbase
  have htop : shannonH (symSumQ Q (2 ^ (S - 1))) - ctx.h ≤ (M - 1) * b * ctx.D := by linarith
  refine ⟨htop, ?_⟩
  intro k hk hkle
  have hstep := symSumQ_double_step ctx hk
  have hmono := symSumQ_mono_shannonH Q hkle
  have hdiv : (shannonH (symSumQ Q k) - ctx.h) / b ≤ (M - 1) * ctx.D := by
    rw [div_le_iff₀ hbpos]
    have : (M - 1) * ctx.D * b = (M - 1) * b * ctx.D := by ring
    linarith
  linarith

/-- Binary digit count: for every `m, k`, at most `m / 2` indices `i < m` have bit `k` equal to `1`. -/
lemma card_bit_one_le (m k : ℕ) :
    2 * (Finset.univ.filter (fun i : Fin m => (i.val / 2 ^ k) % 2 = 1)).card ≤ m := by
  let S1 := Finset.univ.filter (fun i : Fin m => (i.val / 2 ^ k) % 2 = 1)
  let S0 := Finset.univ.filter (fun i : Fin m => (i.val / 2 ^ k) % 2 = 0)
  have hcard_le : S1.card ≤ S0.card := by
    refine Finset.card_le_card_of_injOn
      (fun i : Fin m => ⟨i.val - 2 ^ k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) ?_ ?_
    · intro i hi
      have hi1 : (i.val / 2 ^ k) % 2 = 1 := (Finset.mem_filter.mp hi).2
      simp only [S0, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hge : 2 ^ k ≤ i.val := by
        by_contra hlt
        have hdiv0 : i.val / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv0] at hi1; simp at hi1
      have hsub : (i.val - 2 ^ k) / 2 ^ k = i.val / 2 ^ k - 1 := by
        have h1 : (i.val - 2 ^ k) + 2 ^ k = i.val := Nat.sub_add_cancel hge
        have h2 : ((i.val - 2 ^ k) + 2 ^ k) / 2 ^ k = (i.val - 2 ^ k) / 2 ^ k + 1 :=
          Nat.add_div_right _ hpos
        rw [h1] at h2
        rw [h2, Nat.add_sub_cancel]
      rw [hsub]
      generalize i.val / 2 ^ k = q at hi1 ⊢
      omega
    · intro i hi j hj heq
      have hi1 : (i.val / 2 ^ k) % 2 = 1 := (Finset.mem_filter.mp hi).2
      have hj1 : (j.val / 2 ^ k) % 2 = 1 := (Finset.mem_filter.mp hj).2
      have hgei : 2 ^ k ≤ i.val := by
        by_contra hlt; have h0 : i.val / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
        rw [h0] at hi1; simp at hi1
      have hgej : 2 ^ k ≤ j.val := by
        by_contra hlt; have h0 : j.val / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
        rw [h0] at hj1; simp at hj1
      have hval : i.val - 2 ^ k = j.val - 2 ^ k := congrArg Fin.val heq
      exact Fin.ext (by omega)
  have hdisj : Disjoint S1 S0 := by
    rw [Finset.disjoint_left]
    intro i h1 h0
    simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0
    omega
  have hunion : (S1 ∪ S0).card ≤ m := by
    have := Finset.card_le_univ (S1 ∪ S0)
    rwa [Fintype.card_fin] at this
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  change 2 * S1.card ≤ m
  omega

/-- Iterated submodularity of convolution: adding `N` independent copies of `U` to `Z₀` gives
    `N * (H(Z_N + U) - H(Z_N)) <= H(Z_N) - H(Z₀)`. -/
lemma submodularity_convolution_iter (Z₀ U : FinLaw G) (N : ℕ) :
    let ZN := Z₀.convAdd (posSumQ U N)
    (N : ℝ) * (shannonH (ZN.convAdd U) - shannonH ZN) ≤ shannonH ZN - shannonH Z₀ := by
  intro ZN
  have hstep : ∀ j : ℕ, j < N →
      shannonH (ZN.convAdd U) - shannonH ZN ≤
      shannonH ((Z₀.convAdd (posSumQ U (j + 1)))) - shannonH (Z₀.convAdd (posSumQ U j)) := by
    intro j hj
    have hsplit : ZN = (Z₀.convAdd (posSumQ U j)).convAdd (posSumQ U (N - j)) := by
      dsimp only [ZN]
      rw [finLaw_convAdd_assoc, ← posSumQ_add, Nat.add_sub_of_le (Nat.le_of_lt hj)]
    have hsm := submodularity_convolution (Z₀.convAdd (posSumQ U j)) (posSumQ U (N - j)) U
    rw [← hsplit] at hsm
    have hnext : (Z₀.convAdd (posSumQ U j)).convAdd U = Z₀.convAdd (posSumQ U (j + 1)) := by
      rw [finLaw_convAdd_assoc, posSumQ_add U j 1, posSumQ_one]
    rwa [hnext] at hsm
  have hsum : ∑ _j ∈ Finset.range N, (shannonH (ZN.convAdd U) - shannonH ZN) ≤
      ∑ j ∈ Finset.range N,
        (shannonH (Z₀.convAdd (posSumQ U (j + 1))) - shannonH (Z₀.convAdd (posSumQ U j))) :=
    Finset.sum_le_sum (fun j hj => hstep j (Finset.mem_range.mp hj))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub
    (fun j => shannonH (Z₀.convAdd (posSumQ U j)))] at hsum
  rwa [posSumQ_zero, finLaw_convAdd_dirac_zero] at hsum

/-- Diminishing returns for masking a positive sum `V = posSumQ Q r` with `symSumQ Q k`
    when `k = 2 * kHalf` and `2 ^ (c - 1) * r <= kHalf` (`c >= 1`):
    `H(V + N_{2k}) - H(N_{2k}) <= 2^(-c) * (H(N_{2k}) - H(N_k))`. -/
lemma diminishing_returns_symSumQ (Q : FinLaw G) {r c kHalf : ℕ} (hc : 1 ≤ c)
    (hr : 2 ^ (c - 1) * r ≤ kHalf) :
    shannonH ((posSumQ Q r).convAdd (symSumQ Q (2 * kHalf))) - shannonH (symSumQ Q (2 * kHalf)) ≤
      (2 : ℝ)⁻¹ ^ c * (shannonH (symSumQ Q (2 * kHalf)) - shannonH (symSumQ Q kHalf)) := by
  set V := posSumQ Q r
  set N := 2 ^ (c - 1)
  set rem := kHalf - N * r
  have hrem_eq : N * r + rem = kHalf := Nat.add_sub_of_le hr
  -- Decompose symSumQ Q (2 * kHalf) = Z0 + posSumQ V N + posSumQ V.neg N
  set Z0 := (symSumQ Q kHalf).convAdd ((posSumQ Q rem).convAdd (posSumQ Q rem).neg)
  set Z1 := Z0.convAdd (posSumQ V N)
  set Z2 := Z1.convAdd (posSumQ V.neg N)
  have hZ2_eq : Z2 = symSumQ Q (2 * kHalf) := by
    have hpos : posSumQ Q kHalf = (posSumQ Q rem).convAdd (posSumQ V N) := by
      rw [← hrem_eq, add_comm, posSumQ_add, ← posSumQ_mul]
    have hneg : (posSumQ Q kHalf).neg = (posSumQ Q rem).neg.convAdd (posSumQ V.neg N) := by
      rw [hpos, finLaw_convAdd_neg, posSumQ_neg V N]
    have hhalf : symSumQ Q kHalf = ((posSumQ Q rem).convAdd (posSumQ Q rem).neg).convAdd
        ((posSumQ V N).convAdd (posSumQ V.neg N)) := by
      rw [symSumQ_eq_posSumQ_convSub, hneg, hpos]
      calc ((posSumQ Q rem).convAdd (posSumQ V N)).convAdd
              ((posSumQ Q rem).neg.convAdd (posSumQ V.neg N))
          = (posSumQ Q rem).convAdd ((posSumQ V N).convAdd
              ((posSumQ Q rem).neg.convAdd (posSumQ V.neg N))) := finLaw_convAdd_assoc _ _ _
        _ = (posSumQ Q rem).convAdd ((posSumQ Q rem).neg.convAdd
              ((posSumQ V N).convAdd (posSumQ V.neg N))) := by
            congr 1
            rw [← finLaw_convAdd_assoc, FinLaw.convAdd_comm (posSumQ V N) (posSumQ Q rem).neg,
              finLaw_convAdd_assoc]
        _ = _ := (finLaw_convAdd_assoc _ _ _).symm
    rw [two_mul, symSumQ_add]
    conv_rhs => rhs; rw [hhalf]
    dsimp only [Z2, Z1, Z0]
    rw [finLaw_convAdd_assoc, finLaw_convAdd_assoc, finLaw_convAdd_assoc]
  have h1 := submodularity_convolution_iter Z0 V N
  have h2 := submodularity_convolution_iter Z1 V.neg N
  dsimp only at h1 h2
  change (N : ℝ) * (shannonH (Z1.convAdd V) - shannonH Z1) ≤ shannonH Z1 - shannonH Z0 at h1
  change (N : ℝ) * (shannonH (Z2.convAdd V.neg) - shannonH Z2) ≤ shannonH Z2 - shannonH Z1 at h2
  have hsm1 : shannonH (Z2.convAdd V) - shannonH Z2 ≤ shannonH (Z1.convAdd V) - shannonH Z1 :=
    submodularity_convolution Z1 (posSumQ V.neg N) V
  have hZ2_neg : Z2.neg = Z2 := by rw [hZ2_eq, symSumQ_neg]
  have hsym : shannonH (Z2.convAdd V.neg) = shannonH (Z2.convAdd V) := by
    rw [← shannonH_neg (Z2.convAdd V.neg), finLaw_convAdd_neg, FinLaw.neg_neg, hZ2_neg]
  have hZ0_ge : shannonH (symSumQ Q kHalf) ≤ shannonH Z0 :=
    shannonH_le_convAdd_left _ _
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hmul1 : (N : ℝ) * (shannonH (Z2.convAdd V) - shannonH Z2) ≤ shannonH Z1 - shannonH Z0 :=
    (mul_le_mul_of_nonneg_left hsm1 hN_nn).trans h1
  have hmul2 : (N : ℝ) * (shannonH (Z2.convAdd V) - shannonH Z2) ≤ shannonH Z2 - shannonH Z1 := by
    rwa [hsym] at h2
  have htot : (2 * (N : ℝ)) * (shannonH (Z2.convAdd V) - shannonH Z2) ≤
      shannonH Z2 - shannonH (symSumQ Q kHalf) := by linarith
  have h2N : (2 * (N : ℝ)) = (2 : ℝ) ^ c := by
    dsimp only [N]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have : c = (c - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  rw [h2N, hZ2_eq, FinLaw.convAdd_comm (symSumQ Q (2 * kHalf)) V] at htot
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have hinv : (2 : ℝ)⁻¹ ^ c = ((2 : ℝ) ^ c)⁻¹ := inv_pow 2 c
  rw [hinv, inv_mul_eq_div, le_div_iff₀' hpow_pos]
  exact htot

/-- Group-division-free Ruzsa binary reduction inequality:
    for any symmetric `S` (`S.neg = S`), any `P`, and `i >= 1`,
    `H(P + 2^i S) <= H(P + 2^(i-1) (S + S')) + (H(S + S') - H(S))`. -/
theorem ruzsa_binary_reduce (P S : FinLaw G) (hSneg : S.neg = S) {i : ℕ} (hi : 1 ≤ i) :
    shannonH (P.convAdd (S.map (fun x => (2 ^ i) • x))) ≤
      shannonH (P.convAdd ((S.convAdd S).map (fun x => (2 ^ (i - 1)) • x))) +
        (shannonH (S.convAdd S) - shannonH S) := by
  let φ : G →+ G :=
    { toFun := fun x => (2 ^ (i - 1)) • x
      map_zero' := smul_zero _
      map_add' := fun x y => smul_add _ x y }
  let J : FinLaw (G × G) := (P.prod S).map (fun ps => (ps.1 + φ ps.2, -(φ ps.2)))
  let E : FinLaw G := (S.map φ).neg
  have hrt := ruzsa_triangle J E
  -- Term 1: J.map (ab.1 - ab.2) = P + 2^i • S
  have h1 : J.map (fun ab => ab.1 - ab.2) = P.convAdd (S.map (fun x => (2 ^ i) • x)) := by
    unfold J FinLaw.convAdd
    have hprod : (P.prod S).map (Prod.map id (fun x => (2 ^ i) • x)) =
        P.prod (S.map (fun x => (2 ^ i) • x)) := by
      rw [FinLaw.map_prod_map, FinLaw.map_id]
    rw [← hprod, FinLaw.map_comp, FinLaw.map_comp]
    congr 1; funext ⟨p, s⟩
    dsimp only [Function.comp_apply, Prod.map, id_eq, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have h2 : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
      have : i = (i - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_two]
    rw [h2, add_nsmul, sub_neg_eq_add, add_assoc]
  -- Term 2: H(E) = H(S.map φ)
  have h2 : shannonH E = shannonH (S.map φ) := shannonH_neg (S.map φ)
  -- Term 3: J.fst.convSub E = P + φ(S + S')
  have h3 : J.fst.convSub E = P.convAdd ((S.convAdd S).map φ) := by
    have hJfst : J.fst = P.convAdd (S.map φ) := by
      unfold J FinLaw.fst FinLaw.convAdd
      have hprod : (P.prod S).map (Prod.map id φ) = P.prod (S.map φ) := by
        rw [FinLaw.map_prod_map, FinLaw.map_id]
      rw [← hprod, FinLaw.map_comp, FinLaw.map_comp]; rfl
    rw [FinLaw.convSub_eq_convAdd_neg, hJfst]
    dsimp only [E]
    rw [FinLaw.neg_neg, finLaw_convAdd_assoc, finLaw_map_convAdd]
  -- Term 4: J.snd.convSub E = (S + S').map φ
  have h4 : J.snd.convSub E = (S.convAdd S).map φ := by
    have hJsnd : J.snd = (S.map φ).neg := by
      unfold J FinLaw.snd FinLaw.neg
      rw [FinLaw.map_comp, FinLaw.map_comp]
      change (P.prod S).map ((fun x => -(φ x)) ∘ Prod.snd) = _
      rw [← FinLaw.map_comp]
      change (P.prod S).snd.map _ = _
      rw [FinLaw.prod_snd]; rfl
    rw [FinLaw.convSub_eq_convAdd_neg, hJsnd]
    dsimp only [E]
    rw [FinLaw.neg_neg, ← finLaw_map_neg φ S, hSneg, finLaw_map_convAdd]
  rw [h1, h2, h3, h4] at hrt
  have hdp := shannonH_map_convAdd_sub_le φ S S
  change shannonH (P.convAdd (S.map (fun x => (2 ^ i) • x))) ≤
    shannonH (P.convAdd ((S.convAdd S).map φ)) + (shannonH (S.convAdd S) - shannonH S)
  linarith

/-- Entropy of a finite tuple of random variables is at most the sum of coordinate entropies. -/
lemma shannonH_pi_le_sum {ω α : Type*} [Fintype ω] [Fintype α]
    (Ω : FinLaw ω) : ∀ (k : ℕ) (f : Fin k → ω → α),
    shannonH (Ω.map (fun w i => f i w)) ≤ ∑ i : Fin k, shannonH (Ω.map (f i)) := by
  intro k
  induction k with
  | zero =>
    intro f
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hdir : Ω.map (fun w (i : Fin 0) => f i w) = FinLaw.dirac Fin.elim0 := by
      classical
      ext g
      rw [FinLaw.map_p]
      have huniq : g = Fin.elim0 := funext (fun i => Fin.elim0 i)
      subst huniq
      have hfilt : Finset.univ.filter (fun w : ω => (fun i : Fin 0 => f i w) = Fin.elim0) =
          Finset.univ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        funext i; exact Fin.elim0 i
      rw [hfilt, Ω.sum_eq_one]
      unfold FinLaw.dirac; simp
    rw [hdir, shannonH_dirac]
  | succ k ih =>
    intro f
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => funext (fun i => by refine Fin.cases ?_ ?_ i <;> simp)
        right_inv := fun ⟨a, v⟩ => Prod.ext rfl (funext (fun _ => rfl)) }
    have h1 : shannonH (Ω.map (fun w i => f i w)) =
        shannonH (Ω.map (fun w => (f 0 w, fun i : Fin k => f i.succ w))) := by
      rw [← shannonH_map_equiv _ e, FinLaw.map_comp]; rfl
    have h2 := shannonH_le_add_marginals (Ω.map (fun w => (f 0 w, fun i : Fin k => f i.succ w)))
    have hfst : (Ω.map (fun w => (f 0 w, fun i : Fin k => f i.succ w))).fst = Ω.map (f 0) := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hsnd : (Ω.map (fun w => (f 0 w, fun i : Fin k => f i.succ w))).snd =
        Ω.map (fun w (i : Fin k) => f i.succ w) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hfst, hsnd] at h2
    rw [h1, Fin.sum_univ_succ]
    linarith [ih (fun i => f i.succ)]

/-- Dyadic sum `∑_{k < r} 2^k • M_k` for i.i.d. `M_k ~ M₀`. -/
noncomputable def dyadicSum (M₀ : FinLaw G) (r : ℕ) : FinLaw G :=
  (FinLaw.pi (fun _ : Fin r => M₀)).map (fun f => ∑ k : Fin r, (2 ^ k.val) • f k)

lemma dyadicSum_zero (M₀ : FinLaw G) : dyadicSum M₀ 0 = FinLaw.dirac 0 := by
  classical
  ext x
  unfold dyadicSum FinLaw.dirac
  rw [FinLaw.map_p]
  have h0 : ∀ f : Fin 0 → G, (∑ k : Fin 0, (2 ^ k.val) • f k) = 0 := fun _ => Finset.sum_empty
  simp_rw [h0]
  by_cases hx : x = 0
  · subst hx; simp only [↓reduceIte, Finset.filter_true]; exact (FinLaw.pi _).sum_eq_one
  · have hne : (0 : G) ≠ x := Ne.symm hx; simp [hne, hx]

lemma dyadicSum_succ (M₀ : FinLaw G) (r : ℕ) :
    dyadicSum M₀ (r + 1) = (dyadicSum M₀ r).convAdd (M₀.map (fun x => (2 ^ r) • x)) := by
  unfold dyadicSum
  let e : Fin r ⊕ Unit ≃ Fin (r + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last r)
      invFun := fun i => if h : i.val < r then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.2]
        | inr u => cases u; simp
      right_inv := fun i => by
        by_cases h : i.val < r
        · simp [h]
        · have hi : i.val = r := by omega
          simp [Fin.ext_iff, hi] }
  have h1 := finLaw_pi_prod_equiv_sum (fun _ : Fin r => M₀) (fun _ : Unit => M₀)
  have h2 := finLaw_pi_map_equiv (fun _ : Fin (r + 1) => M₀) e
  have hpi : ((FinLaw.pi (fun _ : Fin r => M₀)).prod (FinLaw.pi (fun _ : Unit => M₀))).map
      (fun p i => (Sum.elim p.1 p.2) (e.symm i)) = FinLaw.pi (fun _ : Fin (r + 1) => M₀) := by
    have heq : (fun _ : Fin r ⊕ Unit => M₀) = Sum.elim (fun _ : Fin r => M₀) (fun _ : Unit => M₀) := by
      funext x; cases x <;> rfl
    rw [heq] at h2
    rw [← h2, ← h1, FinLaw.map_comp]; rfl
  have hunit : (FinLaw.pi (fun _ : Unit => M₀)).map (fun g => (2 ^ r) • g ()) =
      M₀.map (fun x => (2 ^ r) • x) := by
    let eU : (Unit → G) ≃ G :=
      { toFun := fun g => g ()
        invFun := fun x _ => x
        left_inv := fun g => funext (fun u => by cases u; rfl)
        right_inv := fun _ => rfl }
    have heU : (FinLaw.pi (fun _ : Unit => M₀)).map eU = M₀ := by
      ext x; rw [FinLaw.map_p_of_equiv]
      change ∏ _u : Unit, M₀.p x = M₀.p x; simp
    conv_rhs => rw [← heU]
    rw [FinLaw.map_comp]; rfl
  rw [← hpi, FinLaw.map_comp]
  unfold FinLaw.convAdd
  rw [← hunit, ← FinLaw.map_prod_map, FinLaw.map_comp]
  congr 1; funext ⟨f, g⟩
  dsimp only [Function.comp_apply, Prod.map]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [e]
  · simp [e]

/-- Inductive Ruzsa reduction of `dyadicSum (symSumQ Q m₀) r + 2^r • symSumQ Q (a * m₀)`. -/
lemma dyadicSum_ruzsa_reduce (Q : FinLaw G) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (Mstep : ℝ) :
    ∀ (r a : ℕ), 1 ≤ a →
      (∀ s : ℕ, 1 ≤ s → s ≤ 2 ^ r * (a + 1) * m₀ →
        shannonH (symSumQ Q (2 * s)) - shannonH (symSumQ Q s) ≤ Mstep) →
      shannonH ((dyadicSum (symSumQ Q m₀) r).convAdd
          ((symSumQ Q (a * m₀)).map (fun x => (2 ^ r) • x))) ≤
        shannonH (symSumQ Q ((2 ^ r * (a + 1) - 1) * m₀)) + (r : ℝ) * Mstep := by
  intro r
  induction r with
  | zero =>
    intro a _ _
    simp only [dyadicSum_zero, finLaw_dirac_zero_convAdd, pow_zero, one_mul,
      Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero]
    have hid : (fun x : G => (1 : ℕ) • x) = id := funext (fun x => one_nsmul x)
    rw [hid, FinLaw.map_id]
  | succ r ih =>
    intro a ha hbound
    have hstep := ruzsa_binary_reduce (dyadicSum (symSumQ Q m₀) (r + 1)) (symSumQ Q (a * m₀))
      (symSumQ_neg Q (a * m₀)) (i := r + 1) (by omega)
    have hsub1 : r + 1 - 1 = r := Nat.add_sub_cancel r 1
    rw [hsub1] at hstep
    have h2a_conv : (symSumQ Q (a * m₀)).convAdd (symSumQ Q (a * m₀)) =
        symSumQ Q ((2 * a) * m₀) := by
      rw [← symSumQ_add, two_mul, add_mul]
    rw [h2a_conv] at hstep
    have hcomb : (dyadicSum (symSumQ Q m₀) (r + 1)).convAdd
          ((symSumQ Q ((2 * a) * m₀)).map (fun x => (2 ^ r) • x)) =
        (dyadicSum (symSumQ Q m₀) r).convAdd
          ((symSumQ Q ((2 * a + 1) * m₀)).map (fun x => (2 ^ r) • x)) := by
      rw [dyadicSum_succ, finLaw_convAdd_assoc]
      congr 1
      let φ : G →+ G :=
        { toFun := fun x => (2 ^ r) • x
          map_zero' := smul_zero _
          map_add' := fun x y => smul_add _ x y }
      change ((symSumQ Q m₀).map φ).convAdd ((symSumQ Q ((2 * a) * m₀)).map φ) =
        (symSumQ Q ((2 * a + 1) * m₀)).map φ
      rw [← finLaw_map_convAdd, ← symSumQ_add]
      congr 2; ring
    rw [hcomb] at hstep
    have hinv : 2 ^ r * ((2 * a + 1) + 1) = 2 ^ (r + 1) * (a + 1) := by
      rw [pow_succ]; ring
    have hih := ih (2 * a + 1) (by omega) (fun s hs hle => hbound s hs (by rwa [← hinv]))
    rw [hinv] at hih
    have hs_le : a * m₀ ≤ 2 ^ (r + 1) * (a + 1) * m₀ := by
      have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact Nat.mul_le_mul_right m₀ (by nlinarith)
    have hcost : shannonH (symSumQ Q ((2 * a) * m₀)) - shannonH (symSumQ Q (a * m₀)) ≤ Mstep := by
      have hmul_eq : 2 * (a * m₀) = (2 * a) * m₀ := by ring
      rw [← hmul_eq]
      exact hbound (a * m₀) (by nlinarith) hs_le
    push_cast
    linarith

/-- General symmetric mask bound for any `c >= 2` and `m >= 2` (`L = logCeil m`):
    given an upper bound `Mstep` on all doubling increments `t_{2v} - t_v` up to `2^(3L + c)`,
    `H(A) - h <= (H(N_{2^(3L + c)}) - h) + (L * 2^(-c) + (L - 1)) * Mstep`. -/
theorem initialShearA_general_mask_bound {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m c : ℕ} (hm : 2 ≤ m) (hc : 2 ≤ c)
    {Mstep : ℝ}
    (hstep : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (3 * logCeil m + c - 1) →
      shannonH (symSumQ (ctx.X.convAdd ctx.Y) (2 * k)) -
        shannonH (symSumQ (ctx.X.convAdd ctx.Y) k) ≤ Mstep) :
    let Q := ctx.X.convAdd ctx.Y
    let L := logCeil m
    shannonH (initialShearA ctx m) - ctx.h ≤
      (shannonH (symSumQ Q (2 ^ (3 * L + c - 1))) - ctx.h) +
        ((L : ℝ) * (2 : ℝ)⁻¹ ^ c + ((L : ℝ) - 1)) * Mstep := by
  intro Q L
  have hL : 1 ≤ L := logCeil_pos hm
  have hm_le : m ≤ 2 ^ L := le_two_pow_logCeil
  set m₀ : ℕ := 2 ^ (2 * L + c - 1)
  set M₀ : FinLaw G := symSumQ Q m₀
  -- Joint space of Q-grid and L independent masks M_k ~ M₀
  let ΩQ := FinLaw.pi (fun _ : Fin m × Fin m => Q)
  let ΩM := FinLaw.pi (fun _ : Fin L => M₀)
  let Ω := ΩQ.prod ΩM
  let Vfn : Fin L → (Fin m × Fin m → G) → G := fun k q =>
    ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => (p.1.val / 2 ^ k.val) % 2 = 1), q p
  let Afn : (Fin m × Fin m → G) → G := fun q => ∑ p : Fin m × Fin m, p.1.val • q p
  let Mfn : (Fin L → G) → G := fun f => ∑ k : Fin L, (2 ^ k.val) • f k
  let Tfn : ((Fin m × Fin m → G) × (Fin L → G)) → (Fin L → G) := fun qf k => Vfn k qf.1 + qf.2 k
  -- Binary expansion: Afn q = ∑ k : Fin L, (2^k) • Vfn k q
  have hbin : ∀ q : Fin m × Fin m → G, Afn q = ∑ k : Fin L, (2 ^ k.val) • Vfn k q := by
    intro q
    -- Helper: for any n < 2^L, n = ∑ k : Fin L, 2^k * ((n / 2^k) % 2)
    have hnat_bin : ∀ (r n : ℕ), n < 2 ^ r →
        n = ∑ k : Fin r, 2 ^ k.val * ((n / 2 ^ k.val) % 2) := by
      intro r
      induction r with
      | zero =>
        intro n hn
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        simp only [pow_zero] at hn; omega
      | succ r ih =>
        intro n hn
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, Nat.div_one, Fin.val_succ]
        have hlt : n / 2 < 2 ^ r := by
          rw [pow_succ'] at hn; omega
        have hrec := ih (n / 2) hlt
        have hsum : ∑ k : Fin r, 2 ^ (k.val + 1) * ((n / 2 ^ (k.val + 1)) % 2) =
            2 * ∑ k : Fin r, 2 ^ k.val * (((n / 2) / 2 ^ k.val) % 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [pow_succ', Nat.div_div_eq_div_mul, mul_assoc]
        rw [hsum, ← hrec]
        omega
    unfold Afn Vfn
    simp_rw [Finset.smul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hp_lt : p.1.val < 2 ^ L := lt_of_lt_of_le p.1.2 hm_le
    have hnum := hnat_bin L p.1.val hp_lt
    conv_lhs => rw [hnum]
    let gHom : ℕ →+ G :=
      { toFun := fun n => n • q p
        map_zero' := zero_nsmul _
        map_add' := fun a b => add_nsmul (q p) a b }
    change gHom (∑ k : Fin L, 2 ^ k.val * ((p.1.val / 2 ^ k.val) % 2)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [gHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hb : (p.1.val / 2 ^ k.val) % 2 = 1
    · simp [hb]
    · have hb0 : (p.1.val / 2 ^ k.val) % 2 = 0 := by omega
      simp [hb0]
  -- Step 1: H(A) <= H(M) + I(A : T)
  have hHA_le : shannonH (initialShearA ctx m) ≤
      shannonH (dyadicSum M₀ L) + mutInfo (Ω.map (fun qf => (Afn qf.1, Tfn qf))) := by
    have hA_law : (Ω.map (fun qf => (Afn qf.1, Tfn qf))).fst = initialShearA ctx m := by
      unfold FinLaw.fst Ω
      rw [FinLaw.map_comp, initialShearA_eq_map]
      change (ΩQ.prod ΩM).map (Afn ∘ Prod.fst) = ΩQ.map Afn
      rw [← FinLaw.map_comp]
      change (ΩQ.prod ΩM).fst.map Afn = ΩQ.map Afn
      rw [FinLaw.prod_fst]
    have hM_law : Ω.map (fun qf => Mfn qf.2) = dyadicSum M₀ L := by
      unfold Ω dyadicSum
      change (ΩQ.prod ΩM).map (Mfn ∘ Prod.snd) = ΩM.map Mfn
      rw [← FinLaw.map_comp]
      change (ΩQ.prod ΩM).snd.map Mfn = ΩM.map Mfn
      rw [FinLaw.prod_snd]
    have hAM_eq : ∀ qf : (Fin m × Fin m → G) × (Fin L → G),
        Afn qf.1 + Mfn qf.2 = ∑ k : Fin L, (2 ^ k.val) • Tfn qf k := by
      intro qf
      rw [hbin qf.1]; unfold Mfn Tfn
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => (smul_add _ _ _).symm)
    have hAT_MT : shannonH (Ω.map (fun qf => (Afn qf.1, Tfn qf))) =
        shannonH (Ω.map (fun qf => (Mfn qf.2, Tfn qf))) :=
      shannonH_map_eq_of_bij Ω _ _
        (fun p => ((∑ k : Fin L, (2 ^ k.val) • p.2 k) - p.1, p.2))
        (fun p => ((∑ k : Fin L, (2 ^ k.val) • p.2 k) - p.1, p.2))
        (fun qf => Prod.ext (by dsimp only; rw [← hAM_eq qf]; abel) rfl)
        (fun qf => Prod.ext (by dsimp only; rw [← hAM_eq qf]; abel) rfl)
    have hI_MT : 0 ≤ mutInfo (Ω.map (fun qf => (Mfn qf.2, Tfn qf))) := mutInfo_nonneg _
    unfold mutInfo at hI_MT ⊢
    have hMT_fst : (Ω.map (fun qf => (Mfn qf.2, Tfn qf))).fst = dyadicSum M₀ L := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; exact hM_law
    have hMT_snd : (Ω.map (fun qf => (Mfn qf.2, Tfn qf))).snd =
        (Ω.map (fun qf => (Afn qf.1, Tfn qf))).snd := by
      unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    rw [hA_law]
    rw [hMT_fst, hMT_snd, ← hAT_MT] at hI_MT
    linarith
  -- Step 2: Diminishing returns bound I(A : T) <= L * 2^(-c) * Mstep
  have hI_AT_le : mutInfo (Ω.map (fun qf => (Afn qf.1, Tfn qf))) ≤
      (L : ℝ) * (2 : ℝ)⁻¹ ^ c * Mstep := by
    -- Data processing: I(A : T) <= I(Q : T)
    have hdp : mutInfo (Ω.map (fun qf => (Afn qf.1, Tfn qf))) ≤
        mutInfo (Ω.map (fun qf => (qf.1, Tfn qf))) := by
      have h := mutInfo_map_fst_le (Ω.map (fun qf => (qf.1, Tfn qf))) Afn
      rw [FinLaw.map_comp] at h
      exact h
    -- Compute I(Q : T) = H(T) - L * H(M₀)
    have hI_QT : mutInfo (Ω.map (fun qf => (qf.1, Tfn qf))) =
        shannonH (Ω.map Tfn) - (L : ℝ) * shannonH M₀ := by
      unfold mutInfo
      have hfst : (Ω.map (fun qf => (qf.1, Tfn qf))).fst = ΩQ := by
        unfold FinLaw.fst Ω; rw [FinLaw.map_comp]; exact FinLaw.prod_fst ΩQ ΩM
      have hsnd : (Ω.map (fun qf => (qf.1, Tfn qf))).snd = Ω.map Tfn := by
        unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      have hbij : shannonH (Ω.map (fun qf => (qf.1, Tfn qf))) = shannonH Ω :=
        shannonH_map_eq_self_of_bij Ω _
          (fun qt => (qt.1, fun k => qt.2 k - Vfn k qt.1))
          (fun qf => Prod.ext rfl (funext (fun k => by dsimp only [Tfn]; abel)))
      have hΩ_H : shannonH Ω = shannonH ΩQ + (L : ℝ) * shannonH M₀ := by
        unfold Ω
        rw [shannonH_prod]
        congr 1
        unfold ΩM
        rw [shannonH_pi]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hfst, hsnd, hbij, hΩ_H]; ring
    -- Subadditivity: H(T) <= ∑ k : Fin L, H(T_k)
    have hT_sub := shannonH_pi_le_sum Ω L (fun k qf => Tfn qf k)
    -- For each k, identify Ω.map (Tfn · k) = (posSumQ Q r_k).convAdd M₀
    have hTk_bound : ∀ k : Fin L,
        shannonH (Ω.map (fun qf => Tfn qf k)) - shannonH M₀ ≤ (2 : ℝ)⁻¹ ^ c * Mstep := by
      intro k
      let S_k := Finset.univ.filter (fun p : Fin m × Fin m => (p.1.val / 2 ^ k.val) % 2 = 1)
      have hV_law : ΩQ.map (Vfn k) = posSumQ Q S_k.card := by
        -- Split ΩQ into S_k and S_kᶜ, sum over S_k is posSumQ Q S_k.card!
        have hsp := finLaw_pi_split_finset (fun _ : Fin m × Fin m => Q) S_k
        dsimp only at hsp
        unfold Vfn
        have hfun : (fun q : Fin m × Fin m → G => ∑ p ∈ S_k, q p) ∘
              (fun (p : ({i // i ∈ S_k} → G) × ({i // i ∉ S_k} → G)) (i : Fin m × Fin m) =>
                if h : i ∈ S_k then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩) =
            (fun q₁ : {i // i ∈ S_k} → G => ∑ i : {i // i ∈ S_k}, q₁ i) ∘ Prod.fst := by
          funext ⟨q₁, q₂⟩
          dsimp only [Function.comp_apply]
          refine Finset.sum_bij (fun i hi => ⟨i, hi⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => congrArg Subtype.val h)
            (fun b _ => ⟨b.1, b.2, rfl⟩)
            (fun a ha => by simp [ha])
        unfold ΩQ
        rw [← hsp, FinLaw.map_comp, hfun, ← FinLaw.map_comp]
        change ((FinLaw.pi (fun _ : {i // i ∈ S_k} => Q)).prod _).fst.map _ = _
        rw [FinLaw.prod_fst]
        let eCard : {i // i ∈ S_k} ≃ Fin S_k.card :=
          Fintype.equivFinOfCardEq (Fintype.card_coe S_k)
        have hre := finLaw_pi_map_equiv (fun _ : Fin S_k.card => Q) eCard
        unfold posSumQ
        rw [← hre, FinLaw.map_comp]
        congr 1; funext q₁
        dsimp only [Function.comp_apply]
        exact Fintype.sum_equiv eCard _ _ (fun i => by simp)
      have hTk_law : Ω.map (fun qf => Tfn qf k) = (posSumQ Q S_k.card).convAdd M₀ := by
        have hMk : ΩM.map (fun f => f k) = M₀ := by
          let s : Finset (Fin L) := {k}
          have hsp := finLaw_pi_split_finset (fun _ : Fin L => M₀) s
          dsimp only at hsp
          unfold ΩM
          rw [← hsp, FinLaw.map_comp]
          have hfun : ((fun f : Fin L → G => f k) ∘
                fun (p : ({i // i ∈ s} → G) × ({i // i ∉ s} → G)) i =>
                  if h : i ∈ s then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩) =
              (fun q₁ : {i // i ∈ s} → G => q₁ ⟨k, Finset.mem_singleton_self k⟩) ∘ Prod.fst := by
            funext ⟨q₁, q₂⟩; simp [s]
          rw [hfun, ← FinLaw.map_comp]
          change ((FinLaw.pi (fun _ : {i // i ∈ s} => M₀)).prod _).fst.map _ = _
          rw [FinLaw.prod_fst]
          let eS : ({i // i ∈ s} → G) ≃ G :=
            { toFun := fun q => q ⟨k, Finset.mem_singleton_self k⟩
              invFun := fun x _ => x
              left_inv := fun q => funext (fun ⟨j, hj⟩ => by
                have hjk : j = k := Finset.mem_singleton.mp hj
                subst hjk; rfl)
              right_inv := fun _ => rfl }
          ext x
          change ((FinLaw.pi (fun _ : {i // i ∈ s} => M₀)).map eS).p x = M₀.p x
          rw [FinLaw.map_p_of_equiv]
          change ∏ _i : {i // i ∈ s}, M₀.p x = M₀.p x
          have huniv : (Finset.univ : Finset {i // i ∈ s}) =
              {⟨k, Finset.mem_singleton_self k⟩} := by
            ext ⟨j, hj⟩
            simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
            exact Finset.mem_singleton.mp hj
          rw [huniv, Finset.prod_singleton]
        have hprod : Ω.map (fun qf => (Vfn k qf.1, qf.2 k)) =
            (posSumQ Q S_k.card).prod M₀ := by
          have hm := FinLaw.map_prod_map ΩQ ΩM (Vfn k) (fun f => f k)
          rw [hV_law, hMk] at hm; exact hm
        unfold FinLaw.convAdd
        rw [← hprod, FinLaw.map_comp]; rfl
      rw [hTk_law]
      -- Bound S_k.card <= 2^(2L - 1), so 2^(c - 1) * S_k.card <= 2^(2L + c - 2) = m₀ / 2
      have hSk_card : S_k.card ≤ 2 ^ (2 * L - 1) := by
        have hprod_eq : S_k = (Finset.univ.filter (fun i : Fin m => (i.val / 2 ^ k.val) % 2 = 1)) ×ˢ
            (Finset.univ : Finset (Fin m)) := by
          ext ⟨i, j⟩; simp [S_k]
        rw [hprod_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        have hbit := card_bit_one_le m k.val
        have h2mul : 2 * ((Finset.univ.filter (fun i : Fin m =>
            (i.val / 2 ^ k.val) % 2 = 1)).card * m) ≤ 2 * 2 ^ (2 * L - 1) := by
          have hpow2 : 2 * 2 ^ (2 * L - 1) = 2 ^ (2 * L) := by
            have : 2 * L = (2 * L - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ']
          have hsq : m * m ≤ 2 ^ (2 * L) := by
            rw [two_mul, pow_add]; exact Nat.mul_le_mul hm_le hm_le
          nlinarith
        omega
      set kHalf := 2 ^ (2 * L + c - 2)
      have hm0_eq : m₀ = 2 * kHalf := by
        dsimp only [m₀, kHalf]
        have : 2 * L + c - 1 = (2 * L + c - 2) + 1 := by omega
        rw [this, pow_succ']
      have hr_le : 2 ^ (c - 1) * S_k.card ≤ kHalf := by
        dsimp only [kHalf]
        calc 2 ^ (c - 1) * S_k.card
            ≤ 2 ^ (c - 1) * 2 ^ (2 * L - 1) := Nat.mul_le_mul_left _ hSk_card
          _ = 2 ^ ((c - 1) + (2 * L - 1)) := (pow_add 2 _ _).symm
          _ = 2 ^ (2 * L + c - 2) := by congr 1; omega
      have hdim := diminishing_returns_symSumQ Q (by omega : 1 ≤ c) hr_le
      have hdiff_le : shannonH (symSumQ Q (2 * kHalf)) - shannonH (symSumQ Q kHalf) ≤ Mstep := by
        refine hstep kHalf (Nat.one_le_pow _ _ (by norm_num)) ?_
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hM0_eq : M₀ = symSumQ Q (2 * kHalf) := by rw [← hm0_eq]
      rw [hM0_eq]
      exact hdim.trans (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
    have hsum_Tk : ∑ k : Fin L, (shannonH (Ω.map (fun qf => Tfn qf k)) - shannonH M₀) ≤
        (L : ℝ) * (2 : ℝ)⁻¹ ^ c * Mstep := by
      calc ∑ k : Fin L, (shannonH (Ω.map (fun qf => Tfn qf k)) - shannonH M₀)
          ≤ ∑ _k : Fin L, (2 : ℝ)⁻¹ ^ c * Mstep := Finset.sum_le_sum (fun k _ => hTk_bound k)
        _ = (L : ℝ) * (2 : ℝ)⁻¹ ^ c * Mstep := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_Tk
    linarith
  -- Step 3: Ruzsa reduction of H(dyadicSum M₀ L) <= H(N_{2^(3L + c)}) + (L - 1) * Mstep
  have hHM_le : shannonH (dyadicSum M₀ L) ≤
      shannonH (symSumQ Q (2 ^ (3 * L + c - 1))) + ((L : ℝ) - 1) * Mstep := by
    have hL_eq : L = (L - 1) + 1 := by omega
    have hdy : dyadicSum M₀ L =
        (dyadicSum (symSumQ Q m₀) (L - 1)).convAdd
          ((symSumQ Q (1 * m₀)).map (fun x => (2 ^ (L - 1)) • x)) := by
      conv_lhs => rw [hL_eq, dyadicSum_succ]
      simp [M₀]
    rw [hdy]
    have hred := dyadicSum_ruzsa_reduce Q (Nat.one_le_pow (2 * L + c - 1) 2 (by norm_num))
      Mstep (L - 1) 1 (le_refl 1) ?_
    · have h2L : 2 ^ (L - 1) * (1 + 1) = 2 ^ L := by
        conv_rhs => rw [hL_eq, pow_succ]
      rw [h2L] at hred
      have hmono : shannonH (symSumQ Q ((2 ^ L - 1) * m₀)) ≤
          shannonH (symSumQ Q (2 ^ (3 * L + c - 1))) := by
        refine symSumQ_mono_shannonH Q ?_
        have hmul : 2 ^ L * m₀ = 2 ^ (3 * L + c - 1) := by
          dsimp only [m₀]; rw [← pow_add]; congr 1; omega
        rw [← hmul]
        exact Nat.mul_le_mul_right m₀ (Nat.sub_le _ _)
      have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL]; norm_num
      rw [hcast] at hred
      linarith
    · intro s hs hsle
      refine hstep s hs ?_
      have h2L : 2 ^ (L - 1) * (1 + 1) * m₀ = 2 ^ (3 * L + c - 1) := by
        dsimp only [m₀]
        have h1 : 2 ^ (L - 1) * (1 + 1) = 2 ^ L := by conv_rhs => rw [hL_eq, pow_succ]
        rw [h1, ← pow_add]; congr 1; omega
      rwa [← h2L]
  linarith

/-- Equation (4.2): at `c = 2`, `t / (b * D) <= thetaBound L b` whenever `b >= 27`
    and `8 * (b - 3 * L) > 25`. -/
theorem initialShearA_thetaBound {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m)
    (hb27 : 27 ≤ b) (hden : 25 < 8 * (b - 3 * (logCeil m : ℝ))) :
    (shannonH (initialShearA ctx m) - ctx.h) / (b * ctx.D) ≤ thetaBound (logCeil m) b := by
  set L := logCeil m
  have hL : 1 ≤ L := logCeil_pos hm
  set S := 3 * L + 2
  have hS : 1 ≤ S := by omega
  have hR_lt : (S : ℝ) + 9 / 8 < b := by
    dsimp only [S]; push_cast; linarith
  have hrat := symSumQ_pow_rational_bound ctx hb27 hS hR_lt
  set R₀ : ℝ := (S : ℝ) + 9 / 8
  set K₀ : ℝ := b / (b - R₀)
  have hmask := initialShearA_general_mask_bound ctx hm (le_refl 2) hrat.2
  have hcomb : shannonH (initialShearA ctx m) - ctx.h ≤
      (R₀ + ((L : ℝ) * (2 : ℝ)⁻¹ ^ 2 + ((L : ℝ) - 1))) * K₀ * ctx.D := by
    have h1 := hrat.1
    linarith
  have hnum_eq : R₀ + ((L : ℝ) * (2 : ℝ)⁻¹ ^ 2 + ((L : ℝ) - 1)) = (34 * (L : ℝ) + 17) / 8 := by
    dsimp only [R₀, S]; push_cast; ring
  have hden_eq : b - R₀ = (8 * (b - 3 * (L : ℝ)) - 25) / 8 := by
    dsimp only [R₀, S]; push_cast; ring
  have hbD : 0 < b * ctx.D := mul_pos ctx.b_pos ctx.D_pos
  rw [div_le_iff₀ hbD]
  have hrhs : thetaBound L b * (b * ctx.D) =
      (R₀ + ((L : ℝ) * (2 : ℝ)⁻¹ ^ 2 + ((L : ℝ) - 1))) * K₀ * ctx.D := by
    rw [hnum_eq]
    unfold thetaBound
    dsimp only [K₀]
    rw [hden_eq]
    have hdne : 8 * (b - 3 * (L : ℝ)) - 25 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hdne]
  linarith

/-- Asymptotic `b = 6 * L` mask bound: for `L = logCeil m >= 10000` and `b = 6 * L`,
    using `c = Nat.sqrt L + 1`, we have `t / (b * D) < 19 / 20`. -/
theorem initialShearA_asymptotic_six_L {F : AdmissiblePenalty G} {m : ℕ}
    (hm : 2 ≤ m) (hL : 10000 ≤ logCeil m)
    (ctx : ExtremalCtx F (6 * (logCeil m : ℝ))) :
    (shannonH (initialShearA ctx m) - ctx.h) / ((6 * (logCeil m : ℝ)) * ctx.D) < 19 / 20 := by
  let L := logCeil m
  let b : ℝ := 6 * (L : ℝ)
  let c : ℕ := Nat.sqrt L + 1
  have hL_r : (10000 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hb27 : 27 ≤ b := by dsimp only [b]; linarith
  have hc_ge : 101 ≤ c := by
    have hsq : 100 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by omega)
    omega
  have hc2 : 2 ≤ c := by omega
  have hc_le : 100 * c ≤ L + 100 := by
    -- Nat.sqrt L <= L / 100 since 10000 <= L implies 100 * Nat.sqrt L <= L
    have h1 : Nat.sqrt L * Nat.sqrt L ≤ L := Nat.sqrt_le L
    have h2 : 100 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by omega)
    have h3 : 100 * Nat.sqrt L ≤ L := by nlinarith
    omega
  set S := 3 * L + c
  have hS : 1 ≤ S := by omega
  have hexp := symSumQ_pow_exp_bound ctx hb27 hS
  set M := (1 + 1 / b) ^ (S - 1) * (1 + 17 / (8 * b))
  have hmask := initialShearA_general_mask_bound ctx hm hc2 hexp.2
  have hbD : 0 < b * ctx.D := mul_pos ctx.b_pos ctx.D_pos
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  -- Bound (t / (b * D)) <= (M - 1) + ((L * 2^(-c) + (L - 1)) / b) * M
  have hdiv_bound : (shannonH (initialShearA ctx m) - ctx.h) / (b * ctx.D) ≤
      (M - 1) + ((L : ℝ) * (2 : ℝ)⁻¹ ^ c + ((L : ℝ) - 1)) / b * M := by
    rw [div_le_iff₀ hbD]
    have h1 := hexp.1
    have hrew : ((M - 1) + ((L : ℝ) * (2 : ℝ)⁻¹ ^ c + ((L : ℝ) - 1)) / b * M) * (b * ctx.D) =
        (M - 1) * b * ctx.D + ((L : ℝ) * (2 : ℝ)⁻¹ ^ c + ((L : ℝ) - 1)) * (M * ctx.D) := by
      field_simp [ne_of_gt ctx.b_pos]
    linarith
  -- Bound (1 + 1/b)^(S - 1) <= exp ((S - 1) / b) <= exp (1/2 + 1/500)
  have hpow_exp : (1 + 1 / b) ^ (S - 1) ≤ Real.exp (((S - 1 : ℕ) : ℝ) / b) := by
    have h1 : 1 + 1 / b ≤ Real.exp (1 / b) := by linarith [Real.add_one_le_exp (1 / b)]
    calc (1 + 1 / b) ^ (S - 1)
        ≤ (Real.exp (1 / b)) ^ (S - 1) := pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (((S - 1 : ℕ) : ℝ) * (1 / b)) := (Real.exp_natCast_mul (S - 1) (1 / b)).symm
      _ = Real.exp (((S - 1 : ℕ) : ℝ) / b) := by rw [mul_one_div]
  have harg_le : ((S - 1 : ℕ) : ℝ) / b ≤ 1 / 2 + 1 / 500 := by
    rw [div_le_iff₀ ctx.b_pos]
    have hcast : ((S - 1 : ℕ) : ℝ) = 3 * (L : ℝ) + (c : ℝ) - 1 := by
      rw [Nat.cast_sub hS]; dsimp only [S]; push_cast; ring
    have hc_r : 100 * (c : ℝ) ≤ (L : ℝ) + 100 := by exact_mod_cast hc_le
    linarith
  -- Numeric upper bound on Real.exp (1/2 + 1/500) < 1.66
  have hexp_half : Real.exp (1 / 2) < 165 / 100 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have he1 : Real.exp 1 < 2718281829 / 1000000000 := by
      linarith [Real.exp_one_lt_d9]
    have hpos : 0 ≤ Real.exp (1 / 2) := le_of_lt (Real.exp_pos _)
    nlinarith
  have hexp_small : Real.exp (1 / 500) ≤ 500 / 499 := by
    have hneg := Real.add_one_le_exp (-(1 / 500 : ℝ))
    have hprod : Real.exp (1 / 500) * Real.exp (-(1 / 500)) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (1 / 500) := Real.exp_pos _
    nlinarith
  have hexp_tot : Real.exp (((S - 1 : ℕ) : ℝ) / b) < 166 / 100 := by
    have h1 := Real.exp_le_exp.mpr harg_le
    rw [Real.exp_add] at h1
    have hpos2 : 0 < Real.exp (1 / 500) := Real.exp_pos _
    have hpos1 : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have h17_le : 1 + 17 / (8 * b) ≤ 1001 / 1000 := by
    have : 17 / (8 * b) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      dsimp only [b]; linarith
    linarith
  have hM_lt : M < 167 / 100 := by
    dsimp only [M]
    have hp1 : 0 ≤ (1 + 1 / b) ^ (S - 1) := by positivity
    have hp2 : 0 ≤ 1 + 17 / (8 * b) := by positivity
    have hlt1 : (1 + 1 / b) ^ (S - 1) < 166 / 100 := lt_of_le_of_lt hpow_exp hexp_tot
    nlinarith
  -- Bound (L * 2^(-c) + (L - 1)) / b <= 1/6 + 1/6000
  have hpow2c : (2 : ℝ)⁻¹ ^ c ≤ 1 / 1000 := by
    have h10 : 10 ≤ c := by omega
    have hle1 : (2 : ℝ)⁻¹ ^ c ≤ (2 : ℝ)⁻¹ ^ 10 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h10
    norm_num at hle1
    linarith
  have hcoef_le : ((L : ℝ) * (2 : ℝ)⁻¹ ^ c + ((L : ℝ) - 1)) / b ≤ 1 / 6 + 1 / 6000 := by
    rw [div_le_iff₀ ctx.b_pos]
    nlinarith
  change (shannonH (initialShearA ctx m) - ctx.h) / (b * ctx.D) < 19 / 20
  nlinarith

end SymmetricMask

/-! ## Section 4: Shear Polarization Tree and Exact Laws (Section 4.3, eqs. (4.3)-(4.5)) -/

section ShearPolarization

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A finite-label shear-invariant state `(A, B | C)` with label type `Fin n`. -/
structure ShearState (G : Type*) [AddCommGroup G] [Fintype G] where
  n : ℕ
  J : FinLaw ((G × G) × Fin n)
  inv_swap : ∃ σ : Fin n ≃ Fin n,
    J.map (fun t => ((t.1.2, t.1.1), σ t.2)) = J
  inv_shear : ∃ σ : Fin n ≃ Fin n,
    J.map (fun t => ((t.1.1, t.1.2 + t.1.1), σ t.2)) = J
  inv_neg : ∃ σ : Fin n ≃ Fin n,
    J.map (fun t => ((-t.1.1, t.1.2), σ t.2)) = J

/-- Canonical initial shear state (trivial label `Fin 1`) built from `initialShearPair ctx m`. -/
noncomputable def initialShearState {F : AdmissiblePenalty G} {b : ℝ}
    (ctx : ExtremalCtx F b) {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) : ShearState G where
  n := 1
  J := (initialShearPair ctx m).map (fun ab => (ab, (0 : Fin 1)))
  inv_swap := ⟨Equiv.refl (Fin 1), by
    rw [FinLaw.map_comp]
    have hcomp : ((fun t : (G × G) × Fin 1 => ((t.1.2, t.1.1), Equiv.refl (Fin 1) t.2)) ∘
        fun ab : G × G => (ab, (0 : Fin 1))) =
        (fun ab : G × G => (ab, (0 : Fin 1))) ∘ (fun ab : G × G => (ab.2, ab.1)) := rfl
    rw [hcomp, ← FinLaw.map_comp, initialShearPair_inv_swap ctx m]⟩
  inv_shear := ⟨Equiv.refl (Fin 1), by
    rw [FinLaw.map_comp]
    have hcomp : ((fun t : (G × G) × Fin 1 => ((t.1.1, t.1.2 + t.1.1), Equiv.refl (Fin 1) t.2)) ∘
        fun ab : G × G => (ab, (0 : Fin 1))) =
        (fun ab : G × G => (ab, (0 : Fin 1))) ∘ (fun ab : G × G => (ab.1, ab.2 + ab.1)) := rfl
    rw [hcomp, ← FinLaw.map_comp, initialShearPair_inv_shear ctx hm hG]⟩
  inv_neg := ⟨Equiv.refl (Fin 1), by
    rw [FinLaw.map_comp]
    have hcomp : ((fun t : (G × G) × Fin 1 => ((-t.1.1, t.1.2), Equiv.refl (Fin 1) t.2)) ∘
        fun ab : G × G => (ab, (0 : Fin 1))) =
        (fun ab : G × G => (ab, (0 : Fin 1))) ∘ (fun ab : G × G => (-ab.1, ab.2)) := rfl
    rw [hcomp, ← FinLaw.map_comp, initialShearPair_inv_neg ctx hm hG]⟩

/-- Conditional entropy `H_A = H(A | C)` of a shear state. -/
noncomputable def stateHA (S : ShearState G) : ℝ :=
  condH (S.J.map (fun t => (t.1.1, t.2)))

/-- Conditional joint entropy `H(A, B | C)` of a shear state. -/
noncomputable def stateHAB (S : ShearState G) : ℝ :=
  condH S.J

/-- Conditional mutual information `j = I(A : B | C)` of a shear state. -/
noncomputable def stateJ (S : ShearState G) : ℝ :=
  condMutInfo (S.J.map (fun t => ((t.1.1, t.1.2), t.2)))

/-- Marginal doubling `d = H(A + A' | C, C') - H_A` of a shear state. -/
noncomputable def stateD (S : ShearState G) : ℝ :=
  condH ((S.J.prod S.J).map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))) - stateHA S

/-- Pair doubling `Delta = H(A + A', B + B' | C, C') - H(A, B | C)` of a shear state. -/
noncomputable def stateDelta (S : ShearState G) : ℝ :=
  condH ((S.J.prod S.J).map (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))) -
    stateHAB S

/-- Polarization drop `e = I(A : B + B' | A + A', C, C')` of a shear state. -/
noncomputable def stateE (S : ShearState G) : ℝ :=
  condMutInfo ((S.J.prod S.J).map
    (fun w => ((w.1.1.1, w.1.1.2 + w.2.1.2), (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))

/-- Fixed-sign penalty gap cost `q = gStar - g_+(A | C)` of a shear state. -/
noncomputable def stateQ {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) : ℝ :=
  ctx.gStar - condGapSign F (fun _ => true) (S.J.map (fun t => (t.1.1, t.2)))

/-- Canonical reindexing equivalence for the label space of `minusChild`. -/
noncomputable def minusChildEquiv (G : Type*) [Fintype G] (n : ℕ) :
    (Fin n × Fin n) × (G × G) ≃ Fin ((n * n) * (Fintype.card G * Fintype.card G)) :=
  (Equiv.prodCongr finProdFinEquiv
    ((Equiv.prodCongr (Fintype.equivFin G) (Fintype.equivFin G)).trans finProdFinEquiv)).trans
    finProdFinEquiv

/-- Plus child `(A + A', B + B' | C, C')` of a shear state. -/
noncomputable def plusChild (S : ShearState G) : ShearState G where
  n := S.n * S.n
  J := (S.J.prod S.J).map
    (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), finProdFinEquiv (w.1.2, w.2.2)))
  inv_swap := by
    obtain ⟨σ, hσ⟩ := S.inv_swap
    let τ : Fin (S.n * S.n) ≃ Fin (S.n * S.n) :=
      finProdFinEquiv.symm.trans ((Equiv.prodCongr σ σ).trans finProdFinEquiv)
    refine ⟨τ, ?_⟩
    rw [FinLaw.map_comp]
    have hprod : (S.J.prod S.J).map
        (Prod.map (fun t => ((t.1.2, t.1.1), σ t.2)) (fun t => ((t.1.2, t.1.1), σ t.2))) =
        S.J.prod S.J := by
      rw [FinLaw.map_prod_map, hσ]
    conv_rhs => rw [← hprod]
    rw [FinLaw.map_comp]
    congr 1; funext ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a', b'⟩, c'⟩⟩
    refine Prod.ext rfl ?_
    dsimp only [Function.comp_apply, Prod.map, τ, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]; rfl
  inv_shear := by
    obtain ⟨σ, hσ⟩ := S.inv_shear
    let τ : Fin (S.n * S.n) ≃ Fin (S.n * S.n) :=
      finProdFinEquiv.symm.trans ((Equiv.prodCongr σ σ).trans finProdFinEquiv)
    refine ⟨τ, ?_⟩
    rw [FinLaw.map_comp]
    have hprod : (S.J.prod S.J).map
        (Prod.map (fun t => ((t.1.1, t.1.2 + t.1.1), σ t.2))
                  (fun t => ((t.1.1, t.1.2 + t.1.1), σ t.2))) = S.J.prod S.J := by
      rw [FinLaw.map_prod_map, hσ]
    conv_rhs => rw [← hprod]
    rw [FinLaw.map_comp]
    congr 1; funext ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a', b'⟩, c'⟩⟩
    refine Prod.ext (Prod.ext rfl (by dsimp only [Function.comp_apply, Prod.map]; abel)) ?_
    dsimp only [Function.comp_apply, Prod.map, τ, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]; rfl
  inv_neg := by
    obtain ⟨σ, hσ⟩ := S.inv_neg
    let τ : Fin (S.n * S.n) ≃ Fin (S.n * S.n) :=
      finProdFinEquiv.symm.trans ((Equiv.prodCongr σ σ).trans finProdFinEquiv)
    refine ⟨τ, ?_⟩
    rw [FinLaw.map_comp]
    have hprod : (S.J.prod S.J).map
        (Prod.map (fun t => ((-t.1.1, t.1.2), σ t.2))
                  (fun t => ((-t.1.1, t.1.2), σ t.2))) = S.J.prod S.J := by
      rw [FinLaw.map_prod_map, hσ]
    conv_rhs => rw [← hprod]
    rw [FinLaw.map_comp]
    congr 1; funext ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a', b'⟩, c'⟩⟩
    refine Prod.ext (Prod.ext (by dsimp only [Function.comp_apply, Prod.map]; abel) rfl) ?_
    dsimp only [Function.comp_apply, Prod.map, τ, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]; rfl

/-- Minus child `(A, B | C, C', A + A', B + B')` of a shear state. -/
noncomputable def minusChild (S : ShearState G) : ShearState G where
  n := (S.n * S.n) * (Fintype.card G * Fintype.card G)
  J := (S.J.prod S.J).map
    (fun w => ((w.1.1.1, w.1.1.2),
      minusChildEquiv G S.n ((w.1.2, w.2.2), (w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2))))
  inv_swap := by
    obtain ⟨σ, hσ⟩ := S.inv_swap
    let eMid : (Fin S.n × Fin S.n) × (G × G) ≃ (Fin S.n × Fin S.n) × (G × G) :=
      Equiv.prodCongr (Equiv.prodCongr σ σ) (Equiv.prodComm G G)
    let τ := (minusChildEquiv G S.n).symm.trans (eMid.trans (minusChildEquiv G S.n))
    refine ⟨τ, ?_⟩
    rw [FinLaw.map_comp]
    have hprod : (S.J.prod S.J).map
        (Prod.map (fun t => ((t.1.2, t.1.1), σ t.2)) (fun t => ((t.1.2, t.1.1), σ t.2))) =
        S.J.prod S.J := by
      rw [FinLaw.map_prod_map, hσ]
    conv_rhs => rw [← hprod]
    rw [FinLaw.map_comp]
    congr 1; funext ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a', b'⟩, c'⟩⟩
    simp [τ, eMid]
  inv_shear := by
    obtain ⟨σ, hσ⟩ := S.inv_shear
    let eSh : G × G ≃ G × G :=
      { toFun := fun wz => (wz.1, wz.2 + wz.1)
        invFun := fun wz => (wz.1, wz.2 - wz.1)
        left_inv := fun ⟨w, z⟩ => Prod.ext rfl (add_sub_cancel_right z w)
        right_inv := fun ⟨w, z⟩ => Prod.ext rfl (sub_add_cancel z w) }
    let eMid : (Fin S.n × Fin S.n) × (G × G) ≃ (Fin S.n × Fin S.n) × (G × G) :=
      Equiv.prodCongr (Equiv.prodCongr σ σ) eSh
    let τ := (minusChildEquiv G S.n).symm.trans (eMid.trans (minusChildEquiv G S.n))
    refine ⟨τ, ?_⟩
    rw [FinLaw.map_comp]
    have hprod : (S.J.prod S.J).map
        (Prod.map (fun t => ((t.1.1, t.1.2 + t.1.1), σ t.2))
                  (fun t => ((t.1.1, t.1.2 + t.1.1), σ t.2))) = S.J.prod S.J := by
      rw [FinLaw.map_prod_map, hσ]
    conv_rhs => rw [← hprod]
    rw [FinLaw.map_comp]
    congr 1; funext ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a', b'⟩, c'⟩⟩
    refine Prod.ext rfl ?_
    dsimp only [Function.comp_apply, Prod.map, τ, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    change minusChildEquiv G S.n ((σ c, σ c'), (a + a', (b + b') + (a + a'))) =
      minusChildEquiv G S.n ((σ c, σ c'), (a + a', (b + a) + (b' + a')))
    congr 1; refine Prod.ext rfl (Prod.ext rfl (add_add_add_comm b b' a a'))
  inv_neg := by
    obtain ⟨σ, hσ⟩ := S.inv_neg
    let eNg : G × G ≃ G × G :=
      { toFun := fun wz => (-wz.1, wz.2)
        invFun := fun wz => (-wz.1, wz.2)
        left_inv := fun ⟨w, z⟩ => Prod.ext (neg_neg w) rfl
        right_inv := fun ⟨w, z⟩ => Prod.ext (neg_neg w) rfl }
    let eMid : (Fin S.n × Fin S.n) × (G × G) ≃ (Fin S.n × Fin S.n) × (G × G) :=
      Equiv.prodCongr (Equiv.prodCongr σ σ) eNg
    let τ := (minusChildEquiv G S.n).symm.trans (eMid.trans (minusChildEquiv G S.n))
    refine ⟨τ, ?_⟩
    rw [FinLaw.map_comp]
    have hprod : (S.J.prod S.J).map
        (Prod.map (fun t => ((-t.1.1, t.1.2), σ t.2))
                  (fun t => ((-t.1.1, t.1.2), σ t.2))) = S.J.prod S.J := by
      rw [FinLaw.map_prod_map, hσ]
    conv_rhs => rw [← hprod]
    rw [FinLaw.map_comp]
    congr 1; funext ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a', b'⟩, c'⟩⟩
    refine Prod.ext rfl ?_
    dsimp only [Function.comp_apply, Prod.map, τ, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    change minusChildEquiv G S.n ((σ c, σ c'), (-(a + a'), b + b')) =
      minusChildEquiv G S.n ((σ c, σ c'), (-a + -a', b + b'))
    congr 1; refine Prod.ext rfl (Prod.ext (neg_add a a') rfl)

/-! ### Auxiliary Conditional Entropy & Penalty Lemmas for Product States -/

lemma condH_prod_pair {α₁ α₂ γ₁ γ₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂]
    (J₁ : FinLaw (α₁ × γ₁)) (J₂ : FinLaw (α₂ × γ₂)) :
    condH ((J₁.prod J₂).map (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2)))) = condH J₁ + condH J₂ := by
  rw [condH_eq_sub, condH_eq_sub, condH_eq_sub]
  have h1 : shannonH ((J₁.prod J₂).map (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2)))) =
      shannonH J₁ + shannonH J₂ := by
    have hbij : shannonH ((J₁.prod J₂).map (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2)))) =
        shannonH (J₁.prod J₂) :=
      shannonH_map_eq_self_of_bij (J₁.prod J₂) _
        (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun _ => rfl)
    rw [hbij, shannonH_prod]
  have h2 : ((J₁.prod J₂).map (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2)))).snd =
      J₁.snd.prod J₂.snd := by
    unfold FinLaw.snd
    rw [FinLaw.map_comp]
    exact FinLaw.map_prod_map J₁ J₂ Prod.snd Prod.snd
  rw [h1, h2, shannonH_prod]; ring

lemma condH_prod_indep_extra {α γ δ : Type*} [Fintype α] [Fintype γ] [Fintype δ]
    (J : FinLaw (α × γ)) (L : FinLaw δ) :
    condH ((J.prod L).map (fun w => (w.1.1, (w.1.2, w.2)))) = condH J := by
  rw [condH_eq_sub, condH_eq_sub]
  have h1 : shannonH ((J.prod L).map (fun w => (w.1.1, (w.1.2, w.2)))) =
      shannonH J + shannonH L := by
    have hbij : shannonH ((J.prod L).map (fun w => (w.1.1, (w.1.2, w.2)))) =
        shannonH (J.prod L) :=
      shannonH_map_eq_self_of_bij (J.prod L) _ (fun p => ((p.1, p.2.1), p.2.2)) (fun _ => rfl)
    rw [hbij, shannonH_prod]
  have h2 : ((J.prod L).map (fun w => (w.1.1, (w.1.2, w.2)))).snd = J.snd.prod L := by
    unfold FinLaw.snd
    rw [FinLaw.map_comp]
    have hm := FinLaw.map_prod_map J L Prod.snd id
    rwa [FinLaw.map_id] at hm
  rw [h1, h2, shannonH_prod]; ring

lemma condGapSign_prod_indep_extra {γ δ : Type*} [Fintype γ] [Fintype δ]
    (F : AdmissiblePenalty G) (eps : γ → Bool) (J : FinLaw (G × γ)) (L : FinLaw δ) :
    condGapSign F (fun p => eps p.1) ((J.prod L).map (fun w => (w.1.1, (w.1.2, w.2)))) =
      condGapSign F eps J := by
  let Big : FinLaw ((G × δ) × γ) := (J.prod L).map (fun w => ((w.1.1, w.2), w.1.2))
  have hadm := condGapSign_admissible_cond F eps Big
  have hI0 : condMutInfo Big = 0 := by
    unfold condMutInfo Big
    have h1 : shannonH ((Big.map (fun t => (t.1.1, t.2)))) = shannonH J := by
      unfold Big; rw [FinLaw.map_comp]
      change shannonH ((J.prod L).map Prod.fst) = shannonH J
      rw [show (J.prod L).map Prod.fst = (J.prod L).fst from rfl, FinLaw.prod_fst]
    have h2 : shannonH ((Big.map (fun t => (t.1.2, t.2)))) = shannonH L + shannonH J.snd := by
      unfold Big; rw [FinLaw.map_comp]
      change shannonH ((J.prod L).map (fun w => (w.2, w.1.2))) = _
      have hsw : shannonH ((J.prod L).map (fun w => (w.2, w.1.2))) =
          shannonH ((J.prod L).map (fun w => (w.1.2, w.2))) :=
        shannonH_map_eq_of_bij (J.prod L) _ _ Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
      have hm : (J.prod L).map (fun w => (w.1.2, w.2)) = J.snd.prod L := by
        have h := FinLaw.map_prod_map J L Prod.snd id
        rwa [FinLaw.map_id] at h
      rw [hsw, hm, shannonH_prod]; ring
    have h3 : Big.map Prod.snd = J.snd := by
      unfold Big FinLaw.snd; rw [FinLaw.map_comp]
      change (J.prod L).map (Prod.snd ∘ Prod.fst) = J.snd
      rw [← FinLaw.map_comp]
      change (J.prod L).fst.map Prod.snd = J.snd
      rw [FinLaw.prod_fst]; rfl
    have h4 : shannonH Big = shannonH J + shannonH L := by
      unfold Big
      have hbij : shannonH ((J.prod L).map (fun w => ((w.1.1, w.2), w.1.2))) =
          shannonH (J.prod L) :=
        shannonH_map_eq_self_of_bij (J.prod L) _ (fun p => ((p.1.1, p.2), p.1.2)) (fun _ => rfl)
      rw [hbij, shannonH_prod]
    change shannonH (Big.map (fun t => (t.1.1, t.2))) + shannonH (Big.map (fun t => (t.1.2, t.2))) -
      shannonH Big - shannonH (Big.map Prod.snd) = 0
    rw [h1, h2, h3, h4]; ring
  rw [hI0, abs_nonpos_iff, sub_eq_zero] at hadm
  have hA : Big.map (fun t => (t.1.1, t.2)) = J := by
    unfold Big; rw [FinLaw.map_comp]
    change (J.prod L).fst = J; exact FinLaw.prod_fst J L
  have hB : condGapSign F (fun p => eps p.1) ((J.prod L).map (fun w => (w.1.1, (w.1.2, w.2)))) =
      condGapSign F (fun bc => eps bc.2) (Big.map (fun t => (t.1.1, (t.1.2, t.2)))) := by
    have hsw := condGapSign_map_snd_equiv F (fun bc : δ × γ => eps bc.2)
      ((J.prod L).map (fun w => (w.1.1, (w.1.2, w.2)))) (Equiv.prodComm γ δ)
    have hmap : ((J.prod L).map (fun w => (w.1.1, (w.1.2, w.2)))).map
        (fun xb => (xb.1, Equiv.prodComm γ δ xb.2)) =
        Big.map (fun t => (t.1.1, (t.1.2, t.2))) := by
      unfold Big; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    rw [hmap] at hsw
    exact hsw.symm
  rw [hB, hadm, hA]

/-- Conditioned `admissible_convAdd` for independent labeled variables:
    `g_+(X_1 + X_2 | C_1, C_2) >= g_+(X_1 | C_1) - (H(X_1 + X_2 | C_1, C_2) - H(X_1 | C_1))`. -/
lemma condGapSign_convAdd_indep_ge {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (F : AdmissiblePenalty G) (J₁ : FinLaw (G × γ₁)) (J₂ : FinLaw (G × γ₂)) :
    let Jsum : FinLaw (G × (γ₁ × γ₂)) :=
      (J₁.prod J₂).map (fun w => (w.1.1 + w.2.1, (w.1.2, w.2.2)))
    condGapSign F (fun _ => true) J₁ - (condH Jsum - condH J₁) ≤
      condGapSign F (fun _ => true) Jsum := by
  classical
  intro Jsum
  have hsnd : Jsum.snd = J₁.snd.prod J₂.snd := by
    unfold Jsum FinLaw.snd; rw [FinLaw.map_comp]
    exact FinLaw.map_prod_map J₁ J₂ Prod.snd Prod.snd
  have hcond : ∀ c₁ c₂, 0 < J₁.snd.p c₁ → 0 < J₂.snd.p c₂ →
      Jsum.condSnd (c₁, c₂) = (J₁.condSnd c₁).convAdd (J₂.condSnd c₂) := by
    intro c₁ c₂ hc₁ hc₂
    have hpos : 0 < Jsum.snd.p (c₁, c₂) := by rw [hsnd]; exact mul_pos hc₁ hc₂
    ext z
    rw [Jsum.condSnd_p_of_pos hpos, hsnd, FinLaw.convAdd_p]
    change Jsum.p (z, (c₁, c₂)) / (J₁.snd.p c₁ * J₂.snd.p c₂) = _
    have hJp : Jsum.p (z, (c₁, c₂)) = ∑ y : G, J₁.p (z - y, c₁) * J₂.p (y, c₂) := by
      unfold Jsum; rw [FinLaw.map_p]
      have hfilt : Finset.univ.filter (fun p : (G × γ₁) × (G × γ₂) =>
            (p.1.1 + p.2.1, (p.1.2, p.2.2)) = (z, (c₁, c₂))) =
          Finset.univ.image (fun y : G => ((z - y, c₁), (y, c₂))) := by
        ext ⟨⟨a, d₁⟩, ⟨b, d₂⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
        constructor
        · rintro ⟨hab, rfl, rfl⟩; exact ⟨b, ⟨by rw [← hab]; abel, rfl⟩, rfl, rfl⟩
        · rintro ⟨y, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨sub_add_cancel z y, rfl, rfl⟩
      rw [hfilt, Finset.sum_image (fun y₁ _ y₂ _ h => by
        simp only [Prod.mk.injEq] at h; exact h.2.1)]
      rfl
    rw [hJp, Finset.sum_div]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [J₁.condSnd_p_of_pos hc₁, J₂.condSnd_p_of_pos hc₂]
    ring
  rw [condGapSign_const_true, condGapSign_const_true]
  suffices hF : F.condVal Jsum - F.condVal J₁ ≤ condH Jsum - condH J₁ by linarith
  unfold AdmissiblePenalty.condVal condH
  rw [hsnd]
  have hsum_F1 : F.condVal J₁ = ∑ c₁ : γ₁, ∑ c₂ : γ₂,
      J₁.snd.p c₁ * J₂.snd.p c₂ * F.val (J₁.condSnd c₁) := by
    unfold AdmissiblePenalty.condVal
    refine Finset.sum_congr rfl (fun c₁ _ => ?_)
    have : ∑ c₂ : γ₂, J₁.snd.p c₁ * J₂.snd.p c₂ * F.val (J₁.condSnd c₁) =
        (∑ c₂ : γ₂, J₂.snd.p c₂) * (J₁.snd.p c₁ * F.val (J₁.condSnd c₁)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun c₂ _ => by ring)
    rw [this, J₂.snd.sum_eq_one, one_mul]
  have hsum_H1 : condH J₁ = ∑ c₁ : γ₁, ∑ c₂ : γ₂,
      J₁.snd.p c₁ * J₂.snd.p c₂ * shannonH (J₁.condSnd c₁) := by
    unfold condH
    refine Finset.sum_congr rfl (fun c₁ _ => ?_)
    have : ∑ c₂ : γ₂, J₁.snd.p c₁ * J₂.snd.p c₂ * shannonH (J₁.condSnd c₁) =
        (∑ c₂ : γ₂, J₂.snd.p c₂) * (J₁.snd.p c₁ * shannonH (J₁.condSnd c₁)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun c₂ _ => by ring)
    rw [this, J₂.snd.sum_eq_one, one_mul]
  change ∑ p : γ₁ × γ₂, (J₁.snd.prod J₂.snd).p p * F.val (Jsum.condSnd p) - F.condVal J₁ ≤
    ∑ p : γ₁ × γ₂, (J₁.snd.prod J₂.snd).p p * shannonH (Jsum.condSnd p) - condH J₁
  rw [hsum_F1, hsum_H1, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun c₁ _ => ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun c₂ _ => ?_)
  change J₁.snd.p c₁ * J₂.snd.p c₂ * F.val (Jsum.condSnd (c₁, c₂)) -
      J₁.snd.p c₁ * J₂.snd.p c₂ * F.val (J₁.condSnd c₁) ≤
    J₁.snd.p c₁ * J₂.snd.p c₂ * shannonH (Jsum.condSnd (c₁, c₂)) -
      J₁.snd.p c₁ * J₂.snd.p c₂ * shannonH (J₁.condSnd c₁)
  rcases eq_or_lt_of_le (J₁.snd.nonneg c₁) with h10 | h1pos
  · simp [← h10]
  · rcases eq_or_lt_of_le (J₂.snd.nonneg c₂) with h20 | h2pos
    · simp [← h20]
    · rw [hcond c₁ c₂ h1pos h2pos, ← mul_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left
        ((abs_le.mp (F.admissible_convAdd (J₁.condSnd c₁) (J₂.condSnd c₂))).2)
        (mul_nonneg (le_of_lt h1pos) (le_of_lt h2pos))

/-! ### Single-State Shear Polarization Laws (eqs. (4.3)-(4.5)) -/

lemma stateHB_eq_stateHA (S : ShearState G) :
    condH (S.J.map (fun t => (t.1.2, t.2))) = stateHA S := by
  obtain ⟨σ, hσ⟩ := S.inv_swap
  unfold stateHA
  conv_rhs => rw [← hσ]
  rw [FinLaw.map_comp]
  have h := condH_map_snd_equiv (S.J.map (fun t => (t.1.2, t.2))) σ
  rw [FinLaw.map_comp] at h
  exact h.symm

lemma stateH_add_eq_stateHA (S : ShearState G) :
    condH (S.J.map (fun t => (t.1.2 + t.1.1, t.2))) = stateHA S := by
  obtain ⟨σ, hσ⟩ := S.inv_shear
  rw [← stateHB_eq_stateHA S]
  conv_rhs => rw [← hσ]
  rw [FinLaw.map_comp]
  have h := condH_map_snd_equiv (S.J.map (fun t => (t.1.2 + t.1.1, t.2))) σ
  rw [FinLaw.map_comp] at h
  exact h.symm

lemma stateJ_eq (S : ShearState G) :
    stateJ S = 2 * stateHA S - stateHAB S := by
  unfold stateJ condMutInfo stateHAB
  have h1 : (S.J.map (fun t => ((t.1.1, t.1.2), t.2))).map (fun t => (t.1.1, t.2)) =
      S.J.map (fun t => (t.1.1, t.2)) := by rw [FinLaw.map_comp]; rfl
  have h2 : (S.J.map (fun t => ((t.1.1, t.1.2), t.2))).map (fun t => (t.1.2, t.2)) =
      S.J.map (fun t => (t.1.2, t.2)) := by rw [FinLaw.map_comp]; rfl
  have h3 : (S.J.map (fun t => ((t.1.1, t.1.2), t.2))).map Prod.snd = S.J.snd := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  have h4 : S.J.map (fun t => ((t.1.1, t.1.2), t.2)) = S.J := by
    have : (fun t : (G × G) × Fin S.n => ((t.1.1, t.1.2), t.2)) = id := rfl
    rw [this, FinLaw.map_id]
  rw [h1, h2, h3, h4, condH_eq_sub S.J]
  have hA := condH_eq_sub (S.J.map (fun t => (t.1.1, t.2)))
  have hB := condH_eq_sub (S.J.map (fun t => (t.1.2, t.2)))
  have hsA : (S.J.map (fun t => (t.1.1, t.2))).snd = S.J.snd := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  have hsB : (S.J.map (fun t => (t.1.2, t.2))).snd = S.J.snd := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  rw [hsA] at hA
  rw [hsB, stateHB_eq_stateHA S] at hB
  change shannonH (S.J.map (fun t => (t.1.1, t.2))) + shannonH (S.J.map (fun t => (t.1.2, t.2))) -
    shannonH S.J - shannonH S.J.snd = 2 * stateHA S - (shannonH S.J - shannonH S.J.snd)
  unfold stateHA at hB ⊢
  linarith

lemma stateJ_nonneg (S : ShearState G) : 0 ≤ stateJ S := condMutInfo_nonneg _
lemma stateE_nonneg (S : ShearState G) : 0 ≤ stateE S := condMutInfo_nonneg _

lemma stateHA_plusChild (S : ShearState G) :
    stateHA (plusChild S) = stateHA S + stateD S := by
  have hrew : stateHA (plusChild S) =
      condH ((S.J.prod S.J).map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))) := by
    unfold stateHA plusChild
    rw [FinLaw.map_comp]
    have h := condH_map_snd_equiv
      ((S.J.prod S.J).map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))) finProdFinEquiv
    rw [FinLaw.map_comp] at h; exact h
  rw [hrew]; unfold stateD; ring

lemma stateHAB_plusChild (S : ShearState G) :
    stateHAB (plusChild S) = stateHAB S + stateDelta S := by
  have hrew : stateHAB (plusChild S) =
      condH ((S.J.prod S.J).map
        (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))) := by
    unfold stateHAB plusChild
    have h := condH_map_snd_equiv
      ((S.J.prod S.J).map (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2))))
      finProdFinEquiv
    rw [FinLaw.map_comp] at h; exact h
  rw [hrew]; unfold stateDelta; ring

lemma stateJ_plusChild (S : ShearState G) :
    stateJ (plusChild S) = stateJ S + 2 * stateD S - stateDelta S := by
  rw [stateJ_eq, stateHA_plusChild, stateHAB_plusChild, stateJ_eq]; ring

lemma stateHA_minusChild (S : ShearState G) :
    stateHA (minusChild S) = stateHA S - stateD S - stateE S := by
  set Ω := S.J.prod S.J
  -- Unwrap minusChildEquiv via condH_map_snd_equiv
  have h1 : stateHA (minusChild S) =
      condH (Ω.map (fun w => (w.1.1.1, ((w.1.2, w.2.2), (w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2))))) := by
    unfold stateHA minusChild
    rw [FinLaw.map_comp]
    have h := condH_map_snd_equiv
      (Ω.map (fun w => (w.1.1.1, ((w.1.2, w.2.2), (w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2)))))
      (minusChildEquiv G S.n)
    rw [FinLaw.map_comp] at h; exact h
  -- Reorder conditioning to (Z, (W, (C, C')))
  let eOrd : (Fin S.n × Fin S.n) × (G × G) ≃ G × (G × (Fin S.n × Fin S.n)) :=
    { toFun := fun p => (p.2.2, (p.2.1, p.1))
      invFun := fun q => (q.2.2, (q.2.1, q.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : stateHA (minusChild S) =
      condH (Ω.map (fun w => (w.1.1.1, (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))) := by
    rw [h1]
    have h := condH_map_snd_equiv
      (Ω.map (fun w => (w.1.1.1, ((w.1.2, w.2.2), (w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2))))) eOrd
    rw [FinLaw.map_comp] at h; exact h.symm
  -- Compute stateE = H(A | W, C, C') - H(A | Z, W, C, C')
  have he_eq : stateE S =
      condH (Ω.map (fun w => (w.1.1.1, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))) -
        stateHA (minusChild S) := by
    rw [h2]
    unfold stateE condMutInfo
    rw [condH_eq_sub, condH_eq_sub]
    have ha : (Ω.map (fun w => ((w.1.1.1, w.1.1.2 + w.2.1.2), (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))).map
        (fun t => (t.1.1, t.2)) =
        Ω.map (fun w => (w.1.1.1, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))) := by
      rw [FinLaw.map_comp]; rfl
    have hb : (Ω.map (fun w => ((w.1.1.1, w.1.1.2 + w.2.1.2), (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))).map
        (fun t => (t.1.2, t.2)) =
        (Ω.map (fun w => (w.1.1.1, (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))).snd := by
      unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    have hc : (Ω.map (fun w => ((w.1.1.1, w.1.1.2 + w.2.1.2), (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))).map
        Prod.snd =
        (Ω.map (fun w => (w.1.1.1, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))).snd := by
      unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    have hd : shannonH (Ω.map (fun w => ((w.1.1.1, w.1.1.2 + w.2.1.2), (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))) =
        shannonH (Ω.map (fun w => (w.1.1.1, (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))) :=
      shannonH_map_eq_of_bij Ω _ _
        (fun p => (p.1.1, (p.1.2, p.2))) (fun q => ((q.1, q.2.1), q.2.2))
        (fun _ => rfl) (fun _ => rfl)
    rw [ha, hb, hc, hd]; ring
  -- Compute H(A | W, C, C') = H_A - d
  have hAW_eq : condH (Ω.map (fun w => (w.1.1.1, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))) =
      stateHA S - stateD S := by
    unfold stateD
    rw [condH_eq_sub, condH_eq_sub]
    have hpair : condH (Ω.map (fun w => ((w.1.1.1, w.2.1.1), (w.1.2, w.2.2)))) = 2 * stateHA S := by
      let JA := S.J.map (fun t => (t.1.1, t.2))
      have hmap : Ω.map (fun w => ((w.1.1.1, w.2.1.1), (w.1.2, w.2.2))) =
          (JA.prod JA).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) := by
        unfold Ω JA
        rw [← FinLaw.map_prod_map, FinLaw.map_comp]; rfl
      rw [hmap, condH_prod_pair]; unfold stateHA; ring
    rw [condH_eq_sub] at hpair
    have hbij : shannonH (Ω.map (fun w => (w.1.1.1, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))) =
        shannonH (Ω.map (fun w => ((w.1.1.1, w.2.1.1), (w.1.2, w.2.2)))) :=
      shannonH_map_eq_of_bij Ω _ _
        (fun p => ((p.1, p.2.1 - p.1), p.2.2)) (fun q => (q.1.1, (q.1.1 + q.1.2, q.2)))
        (fun w => Prod.ext (Prod.ext rfl (by dsimp only; abel)) rfl)
        (fun _ => rfl)
    have hs1 : (Ω.map (fun w => (w.1.1.1, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))).snd =
        Ω.map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have hs2 : (Ω.map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))).snd =
        (Ω.map (fun w => ((w.1.1.1, w.2.1.1), (w.1.2, w.2.2)))).snd := by
      unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    rw [hbij, hs1, hs2]
    linarith
  linarith

lemma stateHAB_minusChild (S : ShearState G) :
    stateHAB (minusChild S) = stateHAB S - stateDelta S := by
  set Ω := S.J.prod S.J
  have h1 : stateHAB (minusChild S) =
      condH (Ω.map (fun w => ((w.1.1.1, w.1.1.2),
        ((w.1.2, w.2.2), (w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2))))) := by
    unfold stateHAB minusChild
    have h := condH_map_snd_equiv
      (Ω.map (fun w => ((w.1.1.1, w.1.1.2),
        ((w.1.2, w.2.2), (w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2)))))
      (minusChildEquiv G S.n)
    rw [FinLaw.map_comp] at h; exact h
  rw [h1]
  unfold stateDelta
  rw [condH_eq_sub, condH_eq_sub]
  have hpair := condH_prod_pair S.J S.J
  rw [condH_eq_sub] at hpair
  have hbij : shannonH (Ω.map (fun w => ((w.1.1.1, w.1.1.2),
        ((w.1.2, w.2.2), (w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2))))) =
      shannonH (Ω.map (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2)))) :=
    shannonH_map_eq_of_bij Ω _ _
      (fun p => ((p.1, (p.2.2.1 - p.1.1, p.2.2.2 - p.1.2)), p.2.1))
      (fun q => (q.1.1, (q.2, (q.1.1.1 + q.1.2.1, q.1.1.2 + q.1.2.2))))
      (fun w => Prod.ext (Prod.ext rfl (Prod.ext (by dsimp only; abel) (by dsimp only; abel))) rfl)
      (fun _ => rfl)
  have hs1 : shannonH ((Ω.map (fun w => ((w.1.1.1, w.1.1.2),
        ((w.1.2, w.2.2), (w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2))))).snd) =
      shannonH (Ω.map (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))) := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]
    exact shannonH_map_eq_of_bij Ω _ _ Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
  have hs2 : (Ω.map (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))).snd =
      (Ω.map (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2)))).snd := by
    unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
  rw [hbij, hs1, hs2]
  unfold stateHAB
  linarith

lemma stateJ_minusChild (S : ShearState G) :
    stateJ (minusChild S) = stateJ S + stateDelta S - 2 * stateD S - 2 * stateE S := by
  rw [stateJ_eq, stateHA_minusChild, stateHAB_minusChild, stateJ_eq]; ring

lemma stateJ_children_avg (S : ShearState G) :
    (stateJ (plusChild S) + stateJ (minusChild S)) / 2 = stateJ S - stateE S := by
  rw [stateJ_plusChild, stateJ_minusChild]; ring

/-- Four-copy submodularity bound `(Delta_+ + Delta_-) / 2 <= Delta`. -/
lemma stateDelta_children_avg_le (S : ShearState G) :
    (stateDelta (plusChild S) + stateDelta (minusChild S)) / 2 ≤ stateDelta S := by
  -- Four independent copies (P1, C1), (P2, C2), (P3, C3), (P4, C4) of S.J
  let Ω2 := S.J.prod S.J
  let Ω4 := Ω2.prod Ω2
  let T4 := (((G × G) × Fin S.n) × ((G × G) × Fin S.n)) ×
    (((G × G) × Fin S.n) × ((G × G) × Fin S.n))
  let P1 : T4 → G × G := fun w => w.1.1.1
  let P2 : T4 → G × G := fun w => w.1.2.1
  let P3 : T4 → G × G := fun w => w.2.1.1
  let P4 : T4 → G × G := fun w => w.2.2.1
  let Call : T4 → (Fin S.n × Fin S.n) × (Fin S.n × Fin S.n) :=
    fun w => ((w.1.1.2, w.1.2.2), (w.2.1.2, w.2.2.2))
  -- Identify Delta_+ = H(P1+P2+P3+P4 | Call) - (H_AB + Delta)
  have hDp : stateDelta (plusChild S) =
      condH (Ω4.map (fun w => (P1 w + P2 w + (P3 w + P4 w), Call w))) -
        (stateHAB S + stateDelta S) := by
    rw [← stateHAB_plusChild S]
    unfold stateDelta
    congr 1
    have hprod : ((plusChild S).J.prod (plusChild S).J).map
        (fun u => ((u.1.1.1 + u.2.1.1, u.1.1.2 + u.2.1.2), (u.1.2, u.2.2))) =
        (Ω4.map (fun w => (P1 w + P2 w + (P3 w + P4 w), Call w))).map
          (fun p => (p.1, (Equiv.prodCongr finProdFinEquiv finProdFinEquiv) p.2)) := by
      unfold plusChild Ω4 Ω2
      rw [← FinLaw.map_prod_map, FinLaw.map_comp, FinLaw.map_comp]
      rfl
    rw [hprod]
    exact condH_map_snd_equiv _ _
  -- Identify Delta_- = H(P1+P3 | (P1+P2, P3+P4), Call) - (H_AB - Delta)
  have hDm : stateDelta (minusChild S) =
      condH (Ω4.map (fun w => (P1 w + P3 w, ((P1 w + P2 w, P3 w + P4 w), Call w)))) -
        (stateHAB S - stateDelta S) := by
    rw [← stateHAB_minusChild S]
    unfold stateDelta
    congr 1
    let eMid : ((G × G) × (G × G)) × ((Fin S.n × Fin S.n) × (Fin S.n × Fin S.n)) ≃
        ((Fin S.n × Fin S.n) × (G × G)) × ((Fin S.n × Fin S.n) × (G × G)) :=
      { toFun := fun p => ((p.2.1, p.1.1), (p.2.2, p.1.2))
        invFun := fun q => ((q.1.2, q.2.2), (q.1.1, q.2.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eAll := eMid.trans (Equiv.prodCongr (minusChildEquiv G S.n) (minusChildEquiv G S.n))
    have hprod : ((minusChild S).J.prod (minusChild S).J).map
        (fun u => ((u.1.1.1 + u.2.1.1, u.1.1.2 + u.2.1.2), (u.1.2, u.2.2))) =
        (Ω4.map (fun w => (P1 w + P3 w, ((P1 w + P2 w, P3 w + P4 w), Call w)))).map
          (fun p => (p.1, eAll p.2)) := by
      unfold minusChild Ω4 Ω2
      rw [← FinLaw.map_prod_map, FinLaw.map_comp, FinLaw.map_comp]
      rfl
    rw [hprod]
    exact condH_map_snd_equiv _ _
  -- Dropping extra conditioning: H(P1+P3 | (P1+P2, P3+P4), Call) <= H(P1+P3 | P1+P2+P3+P4, Call)
  have hdrop : condH (Ω4.map (fun w => (P1 w + P3 w, ((P1 w + P2 w, P3 w + P4 w), Call w)))) ≤
      condH (Ω4.map (fun w => (P1 w + P3 w, (P1 w + P2 w + (P3 w + P4 w), Call w)))) := by
    have hmore := condH_pair_le Ω4 (fun w => P1 w + P3 w) (fun w => (P1 w + P2 w, P3 w + P4 w))
      (fun w => (P1 w + P2 w + (P3 w + P4 w), Call w))
    have hbij : condH (Ω4.map (fun w => (P1 w + P3 w,
          ((P1 w + P2 w, P3 w + P4 w), (P1 w + P2 w + (P3 w + P4 w), Call w))))) =
        condH (Ω4.map (fun w => (P1 w + P3 w, ((P1 w + P2 w, P3 w + P4 w), Call w)))) := by
      rw [condH_eq_sub, condH_eq_sub]
      have ha : shannonH (Ω4.map (fun w => (P1 w + P3 w,
            ((P1 w + P2 w, P3 w + P4 w), (P1 w + P2 w + (P3 w + P4 w), Call w))))) =
          shannonH (Ω4.map (fun w => (P1 w + P3 w, ((P1 w + P2 w, P3 w + P4 w), Call w)))) :=
        shannonH_map_eq_of_bij Ω4 _ _
          (fun p => (p.1, (p.2.1, p.2.2.2)))
          (fun q => (q.1, (q.2.1, (q.2.1.1 + q.2.1.2, q.2.2))))
          (fun _ => rfl) (fun _ => rfl)
      have hb : shannonH ((Ω4.map (fun w => (P1 w + P3 w,
            ((P1 w + P2 w, P3 w + P4 w), (P1 w + P2 w + (P3 w + P4 w), Call w))))).snd) =
          shannonH ((Ω4.map (fun w => (P1 w + P3 w, ((P1 w + P2 w, P3 w + P4 w), Call w)))).snd) := by
        unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]
        exact shannonH_map_eq_of_bij Ω4 _ _
          (fun p => (p.1, p.2.2)) (fun q => (q.1, (q.1.1 + q.1.2, q.2)))
          (fun _ => rfl) (fun _ => rfl)
      rw [ha, hb]
    linarith
  -- Chain rule + bijection: H(S+T | Call) + H(R | S+T, Call) = H(P1+P3, P2+P4 | Call) = 2(H_AB + Delta)
  have hcomb : condH (Ω4.map (fun w => (P1 w + P2 w + (P3 w + P4 w), Call w))) +
      condH (Ω4.map (fun w => (P1 w + P3 w, (P1 w + P2 w + (P3 w + P4 w), Call w)))) =
      2 * (stateHAB S + stateDelta S) := by
    rw [condH_eq_sub, condH_eq_sub]
    have hsnd : (Ω4.map (fun w => (P1 w + P3 w, (P1 w + P2 w + (P3 w + P4 w), Call w)))).snd =
        Ω4.map (fun w => (P1 w + P2 w + (P3 w + P4 w), Call w)) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hsnd]
    -- Reorder Ω4 by swapping copy 2 and copy 3 to make (P1+P3, C1, C3) independent of (P2+P4, C2, C4)
    let e23 : (((G × G) × Fin S.n) × ((G × G) × Fin S.n)) ×
        (((G × G) × Fin S.n) × ((G × G) × Fin S.n)) ≃
        (((G × G) × Fin S.n) × ((G × G) × Fin S.n)) ×
        (((G × G) × Fin S.n) × ((G × G) × Fin S.n)) :=
      { toFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
        invFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he23 : Ω4.map e23 = Ω4 := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      rw [FinLaw.map_p_of_equiv]
      change (S.J.p a * S.J.p c) * (S.J.p b * S.J.p d) =
        (S.J.p a * S.J.p b) * (S.J.p c * S.J.p d)
      ring
    let Jsum2 : FinLaw ((G × G) × (Fin S.n × Fin S.n)) :=
      Ω2.map (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))
    have hJsum2_H : condH Jsum2 = stateHAB S + stateDelta S := by
      unfold stateDelta Jsum2 Ω2; ring
    have hpair2 := condH_prod_pair Jsum2 Jsum2
    rw [hJsum2_H, condH_eq_sub] at hpair2
    have hbij1 : shannonH (Ω4.map (fun w => (P1 w + P3 w, (P1 w + P2 w + (P3 w + P4 w), Call w)))) =
        shannonH ((Jsum2.prod Jsum2).map (fun u => ((u.1.1, u.2.1), (u.1.2, u.2.2)))) := by
      have hsub1 : shannonH (Ω4.map (fun w => (P1 w + P3 w, (P1 w + P2 w + (P3 w + P4 w), Call w)))) =
          shannonH (Ω4.map (fun w => ((P1 w + P3 w, P2 w + P4 w),
            ((w.1.1.2, w.2.1.2), (w.1.2.2, w.2.2.2))))) :=
        shannonH_map_eq_of_bij Ω4 _ _
          (fun p => ((p.1, p.2.1 - p.1), ((p.2.2.1.1, p.2.2.2.1), (p.2.2.1.2, p.2.2.2.2))))
          (fun q => (q.1.1, (q.1.1 + q.1.2, ((q.2.1.1, q.2.2.1), (q.2.1.2, q.2.2.2)))))
          (fun w => Prod.ext (Prod.ext rfl (by dsimp only [P1, P2, P3, P4]; abel)) rfl)
          (fun w => Prod.ext rfl (Prod.ext (by dsimp only [P1, P2, P3, P4]; abel) rfl))
      have hsub2 : (Jsum2.prod Jsum2).map (fun u => ((u.1.1, u.2.1), (u.1.2, u.2.2))) =
          Ω4.map (fun w => ((P1 w + P3 w, P2 w + P4 w),
            ((w.1.1.2, w.2.1.2), (w.1.2.2, w.2.2.2)))) := by
        unfold Jsum2
        rw [← FinLaw.map_prod_map, FinLaw.map_comp]
        change Ω4.map _ = _
        conv_lhs => rw [← he23]
        rw [FinLaw.map_comp]; rfl
      rw [hsub1, hsub2]
    have hbij2 : shannonH ((Ω4.map (fun w => (P1 w + P2 w + (P3 w + P4 w), Call w))).snd) =
        shannonH (((Jsum2.prod Jsum2).map (fun u => ((u.1.1, u.2.1), (u.1.2, u.2.2)))).snd) := by
      unfold FinLaw.snd
      rw [FinLaw.map_comp, FinLaw.map_comp]
      have hsub2 : (Jsum2.prod Jsum2).map (fun u => (u.1.2, u.2.2)) =
          Ω4.map (fun w => ((w.1.1.2, w.2.1.2), (w.1.2.2, w.2.2.2))) := by
        unfold Jsum2
        rw [← FinLaw.map_prod_map, FinLaw.map_comp]
        change Ω4.map _ = _
        conv_lhs => rw [← he23]
        rw [FinLaw.map_comp]; rfl
      change shannonH (Ω4.map Call) = shannonH ((Jsum2.prod Jsum2).map (fun u => (u.1.2, u.2.2)))
      rw [hsub2]
      exact shannonH_map_eq_of_bij Ω4 _ _
        (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
        (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        (fun _ => rfl) (fun _ => rfl)
    rw [hbij1, hbij2]; linarith
  linarith

lemma stateQ_plusChild_le {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) :
    stateQ ctx (plusChild S) ≤ stateQ ctx S + stateD S := by
  let JA : FinLaw (G × Fin S.n) := S.J.map (fun t => (t.1.1, t.2))
  have hconv := condGapSign_convAdd_indep_ge F JA JA
  dsimp only at hconv
  have hmap : (JA.prod JA).map (fun w => (w.1.1 + w.2.1, (w.1.2, w.2.2))) =
      (S.J.prod S.J).map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))) := by
    unfold JA; rw [← FinLaw.map_prod_map, FinLaw.map_comp]; rfl
  rw [hmap] at hconv
  have hplus_gap : condGapSign F (fun _ => true) ((plusChild S).J.map (fun t => (t.1.1, t.2))) =
      condGapSign F (fun _ => true)
        ((S.J.prod S.J).map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))) := by
    unfold plusChild; rw [FinLaw.map_comp]
    have h := condGapSign_map_snd_equiv F (fun _ : Fin (S.n * S.n) => true)
      ((S.J.prod S.J).map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))) finProdFinEquiv
    rw [FinLaw.map_comp] at h; exact h
  unfold stateQ stateD stateHA
  rw [hplus_gap]
  linarith

lemma stateQ_minusChild_le {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) :
    stateQ ctx (minusChild S) ≤ stateQ ctx S + stateD S + stateE S := by
  set Ω := S.J.prod S.J
  -- Step 1: A | (C, C') has the same condGapSign as A | C
  let JA : FinLaw (G × Fin S.n) := S.J.map (fun t => (t.1.1, t.2))
  have hstep1 : condGapSign F (fun _ => true) (Ω.map (fun w => (w.1.1.1, (w.1.2, w.2.2)))) =
      condGapSign F (fun _ => true) JA := by
    have h := condGapSign_prod_indep_extra F (fun _ => true) JA S.J.snd
    have hmap : (JA.prod S.J.snd).map (fun w => (w.1.1, (w.1.2, w.2))) =
        Ω.map (fun w => (w.1.1.1, (w.1.2, w.2.2))) := by
      unfold JA FinLaw.snd Ω; rw [← FinLaw.map_prod_map, FinLaw.map_comp]; rfl
    rwa [hmap] at h
  -- Step 2: Adding W = A + A' drops condGapSign by at most I(A : W | C, C') = stateD S
  let Big1 : FinLaw ((G × G) × (Fin S.n × Fin S.n)) :=
    Ω.map (fun w => ((w.1.1.1, w.1.1.1 + w.2.1.1), (w.1.2, w.2.2)))
  have hadm1 := (abs_le.mp (condGapSign_admissible_cond F (fun _ => true) Big1)).1
  have hI1 : condMutInfo Big1 = stateD S := by
    unfold Big1 condMutInfo stateD
    have h1 : Big1.map (fun t => (t.1.1, t.2)) =
        Ω.map (fun w => (w.1.1.1, (w.1.2, w.2.2))) := by rw [FinLaw.map_comp]; rfl
    have h2 : Big1.map (fun t => (t.1.2, t.2)) =
        Ω.map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))) := by rw [FinLaw.map_comp]; rfl
    have h3 : Big1.map Prod.snd = Ω.map (fun w => (w.1.2, w.2.2)) := by
      rw [FinLaw.map_comp]; rfl
    have h4 : shannonH Big1 = shannonH (Ω.map (fun w => ((w.1.1.1, w.2.1.1), (w.1.2, w.2.2)))) :=
      shannonH_map_eq_of_bij Ω _ _
        (fun p => ((p.1.1, p.1.2 - p.1.1), p.2))
        (fun q => ((q.1.1, q.1.1 + q.1.2), q.2))
        (fun w => Prod.ext (Prod.ext rfl (by dsimp only; abel)) rfl)
        (fun _ => rfl)
    have hA_cc : condH (Ω.map (fun w => (w.1.1.1, (w.1.2, w.2.2)))) = stateHA S := by
      have h := condH_prod_indep_extra JA S.J.snd
      have hmap : (JA.prod S.J.snd).map (fun w => (w.1.1, (w.1.2, w.2))) =
          Ω.map (fun w => (w.1.1.1, (w.1.2, w.2.2))) := by
        unfold JA FinLaw.snd Ω; rw [← FinLaw.map_prod_map, FinLaw.map_comp]; rfl
      rwa [hmap] at h
    have hAA_cc : condH (Ω.map (fun w => ((w.1.1.1, w.2.1.1), (w.1.2, w.2.2)))) = 2 * stateHA S := by
      have hmap : Ω.map (fun w => ((w.1.1.1, w.2.1.1), (w.1.2, w.2.2))) =
          (JA.prod JA).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) := by
        unfold Ω JA; rw [← FinLaw.map_prod_map, FinLaw.map_comp]; rfl
      rw [hmap, condH_prod_pair]; unfold stateHA; ring
    rw [condH_eq_sub] at hA_cc hAA_cc ⊢
    have hs1 : (Ω.map (fun w => (w.1.1.1, (w.1.2, w.2.2)))).snd = Ω.map (fun w => (w.1.2, w.2.2)) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have hs2 : (Ω.map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))).snd =
        Ω.map (fun w => (w.1.2, w.2.2)) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have hs3 : (Ω.map (fun w => ((w.1.1.1, w.2.1.1), (w.1.2, w.2.2)))).snd =
        Ω.map (fun w => (w.1.2, w.2.2)) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hs1] at hA_cc; rw [hs3] at hAA_cc
    change shannonH (Big1.map (fun t => (t.1.1, t.2))) + shannonH (Big1.map (fun t => (t.1.2, t.2))) -
      shannonH Big1 - shannonH (Big1.map Prod.snd) = _
    rw [h1, h2, h3, h4, hs2]; linarith
  -- Step 3: Adding Z = B + B' drops condGapSign by at most I(A : Z | W, C, C') = stateE S
  let Big2 : FinLaw ((G × G) × (G × (Fin S.n × Fin S.n))) :=
    Ω.map (fun w => ((w.1.1.1, w.1.1.2 + w.2.1.2), (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))
  have hadm2 := (abs_le.mp (condGapSign_admissible_cond F (fun _ => true) Big2)).1
  have hminus_gap : condGapSign F (fun _ => true) ((minusChild S).J.map (fun t => (t.1.1, t.2))) =
      condGapSign F (fun _ => true) (Big2.map (fun t => (t.1.1, (t.1.2, t.2)))) := by
    let eOrd : G × (G × (Fin S.n × Fin S.n)) ≃ (Fin S.n × Fin S.n) × (G × G) :=
      { toFun := fun q => (q.2.2, (q.2.1, q.1))
        invFun := fun p => (p.2.2, (p.2.1, p.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := condGapSign_map_snd_equiv F (fun _ : Fin (minusChild S).n => true)
      (Big2.map (fun t => (t.1.1, (t.1.2, t.2)))) (eOrd.trans (minusChildEquiv G S.n))
    have hmap : (Big2.map (fun t => (t.1.1, (t.1.2, t.2)))).map
        (fun xb => (xb.1, (eOrd.trans (minusChildEquiv G S.n)) xb.2)) =
        (minusChild S).J.map (fun t => (t.1.1, t.2)) := by
      unfold Big2 minusChild; rw [FinLaw.map_comp, FinLaw.map_comp, FinLaw.map_comp]; rfl
    rw [← hmap]; exact h
  have hB1_1 : Big1.map (fun t => (t.1.1, t.2)) = Ω.map (fun w => (w.1.1.1, (w.1.2, w.2.2))) := by
    unfold Big1; rw [FinLaw.map_comp]; rfl
  have hB1_2 : Big1.map (fun t => (t.1.1, (t.1.2, t.2))) = Big2.map (fun t => (t.1.1, t.2)) := by
    unfold Big1 Big2; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
  rw [hB1_1, hB1_2, hI1, hstep1] at hadm1
  change -(stateE S) ≤ _ at hadm2
  unfold stateQ
  rw [hminus_gap]
  change ctx.gStar - condGapSign F (fun _ => true) (Big2.map (fun t => (t.1.1, (t.1.2, t.2)))) ≤
    ctx.gStar - condGapSign F (fun _ => true) JA + stateD S + stateE S
  linarith

lemma stateQ_minusChild_le_half {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) :
    stateQ ctx (minusChild S) ≤ stateQ ctx S + (stateDelta S + stateJ S) / 2 := by
  have h1 := stateQ_minusChild_le ctx S
  have h2 := stateJ_nonneg (minusChild S)
  rw [stateJ_minusChild S] at h2
  linarith

lemma stateQ_children_avg_le {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) :
    (stateQ ctx (plusChild S) + stateQ ctx (minusChild S)) / 2 ≤
      stateQ ctx S + (stateDelta S + (stateJ S - stateE S)) / 2 := by
  have h1 := stateQ_plusChild_le ctx S
  have h2 := stateQ_minusChild_le ctx S
  have h3 := stateJ_nonneg (minusChild S)
  rw [stateJ_minusChild S] at h3
  linarith

/-- Endpoint lower bound on `j(S)` via Lemma 2.1(i) (`s = 0`) applied to `(B, B + A | C)`:
    `D - q(S) / b <= (3 + 1 / b) * j(S)`. -/
theorem stateJ_lower_bound {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) :
    ctx.D - stateQ ctx S / b ≤ (3 + 1 / b) * stateJ S := by
  let Jep : FinLaw ((G × G) × Fin S.n) := S.J.map (fun t => ((t.1.2, t.1.2 + t.1.1), t.2))
  have heqH : condH (Jep.map (fun t => (t.1.1, t.2))) =
      condH (Jep.map (fun t => (t.1.2, t.2))) := by
    unfold Jep; rw [FinLaw.map_comp, FinLaw.map_comp]
    change condH (S.J.map (fun t => (t.1.2, t.2))) = condH (S.J.map (fun t => (t.1.2 + t.1.1, t.2)))
    rw [stateHB_eq_stateHA S, stateH_add_eq_stateHA S]
  have hgap : ctx.gStar - (stateQ ctx S + stateJ S) ≤
      condGapSym F (Jep.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) := by
    have hrew : Jep.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2))) =
        S.J.map (fun t => (t.1.1, (t.1.2, t.2))) := by
      unfold Jep; rw [FinLaw.map_comp]
      congr 1; funext t; exact Prod.ext (by dsimp only [Function.comp_apply]; abel) rfl
    rw [hrew]
    have hadm := condGapSym_ge_sub_condMutInfo F (S.J.map (fun t => ((t.1.1, t.1.2), t.2)))
    have h1 : (S.J.map (fun t => ((t.1.1, t.1.2), t.2))).map (fun t => (t.1.1, t.2)) =
        S.J.map (fun t => (t.1.1, t.2)) := by rw [FinLaw.map_comp]; rfl
    have h2 : (S.J.map (fun t => ((t.1.1, t.1.2), t.2))).map (fun t => (t.1.1, (t.1.2, t.2))) =
        S.J.map (fun t => (t.1.1, (t.1.2, t.2))) := by rw [FinLaw.map_comp]; rfl
    rw [h1, h2] at hadm
    have hsign := condGapSign_le_condGapSym F (fun _ => true) (S.J.map (fun t => (t.1.1, t.2)))
    unfold stateQ stateJ
    linarith
  have hep := endpoint_two_step ctx Jep heqH hgap
    (P := stateQ ctx S) (by
      unfold Jep; rw [FinLaw.map_comp]
      obtain ⟨σ, hσ⟩ := S.inv_shear
      have hA_eq : condGapSym F (S.J.map (fun t => (t.1.2 + t.1.1, t.2))) =
          condGapSym F (S.J.map (fun t => (t.1.1, t.2))) := by
        have h1 : condGapSym F (S.J.map (fun t => (t.1.2 + t.1.1, t.2))) =
            condGapSym F (S.J.map (fun t => (t.1.2, t.2))) := by
          conv_rhs => rw [← hσ]
          rw [FinLaw.map_comp]
          have h := condGapSym_map_snd_equiv F (S.J.map (fun t => (t.1.2 + t.1.1, t.2))) σ
          rw [FinLaw.map_comp] at h; exact h.symm
        obtain ⟨τ, hτ⟩ := S.inv_swap
        have h2 : condGapSym F (S.J.map (fun t => (t.1.2, t.2))) =
            condGapSym F (S.J.map (fun t => (t.1.1, t.2))) := by
          conv_rhs => rw [← hτ]
          rw [FinLaw.map_comp]
          have h := condGapSym_map_snd_equiv F (S.J.map (fun t => (t.1.2, t.2))) τ
          rw [FinLaw.map_comp] at h; exact h.symm
        rw [h1, h2]
      change ctx.gStar - stateQ ctx S ≤ condGapSym F (S.J.map (fun t => (t.1.2 + t.1.1, t.2)))
      rw [hA_eq]; unfold stateQ
      linarith [condGapSign_le_condGapSym F (fun _ => true) (S.J.map (fun t => (t.1.1, t.2)))])
    (Or.inl rfl)
  dsimp only at hep
  have hHstar : condH (Jep.map (fun t => (t.1.2, t.2))) = stateHA S := by
    unfold Jep; rw [FinLaw.map_comp]; exact stateH_add_eq_stateHA S
  have hh0 : condH (Jep.map (fun t => (t.1.2, (t.1.1, t.2)))) = stateHAB S - stateHA S := by
    unfold Jep; rw [FinLaw.map_comp, condH_eq_sub]
    change shannonH (S.J.map (fun t => (t.1.2 + t.1.1, (t.1.2, t.2)))) -
      shannonH ((S.J.map (fun t => (t.1.2 + t.1.1, (t.1.2, t.2)))).snd) = _
    have hbij : shannonH (S.J.map (fun t => (t.1.2 + t.1.1, (t.1.2, t.2)))) = shannonH S.J :=
      shannonH_map_eq_self_of_bij S.J _ (fun p => ((p.1 - p.2.1, p.2.1), p.2.2))
        (fun t => Prod.ext (Prod.ext (by dsimp only; abel) rfl) rfl)
    have hsnd : (S.J.map (fun t => (t.1.2 + t.1.1, (t.1.2, t.2)))).snd =
        S.J.map (fun t => (t.1.2, t.2)) := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hbij, hsnd]
    have hHB := stateHB_eq_stateHA S
    rw [condH_eq_sub] at hHB
    have hsB : (S.J.map (fun t => (t.1.2, t.2))).snd = S.J.snd := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hsB] at hHB
    unfold stateHAB; rw [condH_eq_sub]
    linarith
  have he : condMutInfo (Jep.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))) = stateJ S := by
    unfold Jep stateJ; rw [FinLaw.map_comp]
    congr 2; funext t; exact Prod.ext (Prod.ext (by dsimp only [Function.comp_apply]; abel) rfl) rfl
  rw [hHstar, hh0, he] at hep
  simp only [add_zero, one_mul, mul_zero, zero_mul] at hep
  have hj_eq := stateJ_eq S
  have hdiv : (stateQ ctx S + stateJ S) / b = stateQ ctx S / b + stateJ S / b := add_div _ _ _
  have hmul : (3 + 1 / b) * stateJ S = 3 * stateJ S + stateJ S / b := by ring
  linarith

/-- Iterated fixed-sign endpoint lower bound on `e(S)` (eq. (4.5)) via Lemma 2.1(ii)
    applied conditional on `(W, C, C')` to `(Z, Z + A)`:
    `A_k(b) * (D - (q + (Delta + j) / 2) / b) - Delta + j <= (1 + Z_k(b)) * e`. -/
theorem stateE_lower_bound {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) (k : ℕ) :
    A_coeff b k * (ctx.D - (stateQ ctx S + (stateDelta S + stateJ S) / 2) / b) -
      stateDelta S + stateJ S ≤ (1 + Z_coeff b k) * stateE S := by
  set Ω := S.J.prod S.J
  let Jep : FinLaw ((G × G) × (G × (Fin S.n × Fin S.n))) :=
    Ω.map (fun w => ((w.1.1.2 + w.2.1.2, w.1.1.2 + w.2.1.2 + w.1.1.1),
      (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))
  -- Equal averaged entropies H(Z | W, C, C') = H(Z + A | W, C, C') by shearing copy 1 alone!
  have heqH : condH (Jep.map (fun t => (t.1.1, t.2))) =
      condH (Jep.map (fun t => (t.1.2, t.2))) := by
    obtain ⟨σ, hσ⟩ := S.inv_shear
    have hprod : Ω.map (Prod.map (fun t => ((t.1.1, t.1.2 + t.1.1), σ t.2)) id) = Ω := by
      unfold Ω; rw [FinLaw.map_prod_map, FinLaw.map_id, hσ]
    unfold Jep; rw [FinLaw.map_comp, FinLaw.map_comp]
    let eSh : G × (Fin S.n × Fin S.n) ≃ G × (Fin S.n × Fin S.n) :=
      Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr σ (Equiv.refl (Fin S.n)))
    have hmap : (Ω.map (fun w => (w.1.1.2 + w.2.1.2 + w.1.1.1, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))).map
        (fun xb => (xb.1, eSh xb.2)) =
        Ω.map (fun w => (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))) := by
      conv_rhs => rw [← hprod]
      rw [FinLaw.map_comp, FinLaw.map_comp]
      congr 1; funext w
      exact Prod.ext (by dsimp only [Function.comp_apply, Prod.map, id_eq]; abel) rfl
    change condH (Ω.map (fun w => (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))) =
      condH (Ω.map (fun w => (w.1.1.2 + w.2.1.2 + w.1.1.1, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))
    rw [← hmap, condH_map_snd_equiv]
  -- Fixed-sign gap for (V - U | U, label) = (A | Z, W, C, C')
  have hgap : ctx.gStar - (stateQ ctx S + (stateDelta S + stateJ S) / 2) ≤
      condGapSign F (fun _ => true) (Jep.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) := by
    have hminus_eq : condGapSign F (fun _ => true)
          (Jep.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) =
        condGapSign F (fun _ => true) ((minusChild S).J.map (fun t => (t.1.1, t.2))) := by
      let eOrd : G × (G × (Fin S.n × Fin S.n)) ≃ (Fin S.n × Fin S.n) × (G × G) :=
        { toFun := fun q => (q.2.2, (q.2.1, q.1))
          invFun := fun p => (p.2.2, (p.2.1, p.1))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h := condGapSign_map_snd_equiv F (fun _ : Fin (minusChild S).n => true)
        (Jep.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) (eOrd.trans (minusChildEquiv G S.n))
      have hmap : (Jep.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))).map
          (fun xb => (xb.1, (eOrd.trans (minusChildEquiv G S.n)) xb.2)) =
          (minusChild S).J.map (fun t => (t.1.1, t.2)) := by
        unfold Jep minusChild; rw [FinLaw.map_comp, FinLaw.map_comp, FinLaw.map_comp]
        congr 1; funext w
        exact Prod.ext (by dsimp only [Function.comp_apply]; abel) rfl
      rw [← hmap]; exact h.symm
    rw [hminus_eq]
    have hq := stateQ_minusChild_le_half ctx S
    unfold stateQ at hq ⊢
    linarith
  have hep := endpoint_fixed_sign_iter ctx Jep heqH (fun _ => true) hgap k
  dsimp only at hep
  -- Identify Hstar = H(Z | W, C, C') = H_A - j + Delta - d
  have hHstar : condH (Jep.map (fun t => (t.1.2, t.2))) =
      stateHA S - stateJ S + stateDelta S - stateD S := by
    rw [← heqH]
    unfold Jep; rw [FinLaw.map_comp, condH_eq_sub]
    change shannonH (Ω.map (fun w => (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))) -
      shannonH ((Ω.map (fun w => (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))).snd) = _
    have hbij : shannonH (Ω.map (fun w => (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))) =
        shannonH (Ω.map (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))) :=
      shannonH_map_eq_of_bij Ω _ _
        (fun p => ((p.2.1, p.1), p.2.2)) (fun q => (q.1.2, (q.1.1, q.2)))
        (fun _ => rfl) (fun _ => rfl)
    have hsnd : (Ω.map (fun w => (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))).snd =
        Ω.map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hbij, hsnd]
    have hDelta_eq : stateDelta S =
        shannonH (Ω.map (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))) -
        shannonH (Ω.map (fun w => (w.1.2, w.2.2))) - stateHAB S := by
      unfold stateDelta; rw [condH_eq_sub]
      have hs : (Ω.map (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))).snd =
          Ω.map (fun w => (w.1.2, w.2.2)) := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hs]
    have hD_eq : stateD S =
        shannonH (Ω.map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))) -
        shannonH (Ω.map (fun w => (w.1.2, w.2.2))) - stateHA S := by
      unfold stateD; rw [condH_eq_sub]
      have hs : (Ω.map (fun w => (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))).snd =
          Ω.map (fun w => (w.1.2, w.2.2)) := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hs]
    have hj_eq := stateJ_eq S
    linarith
  -- Identify h₀ = H(Z + A | Z, W, C, C') = H(A | Z, W, C, C') = H_A - d - e
  have hh0 : condH (Jep.map (fun t => (t.1.2, (t.1.1, t.2)))) =
      stateHA S - stateD S - stateE S := by
    rw [← stateHA_minusChild S]
    unfold Jep; rw [FinLaw.map_comp]
    change condH (Ω.map (fun w => (w.1.1.2 + w.2.1.2 + w.1.1.1,
        (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))) = _
    have hbij : condH (Ω.map (fun w => (w.1.1.2 + w.2.1.2 + w.1.1.1,
          (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))) =
        condH (Ω.map (fun w => (w.1.1.1,
          (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))) := by
      rw [condH_eq_sub, condH_eq_sub]
      have h1 : shannonH (Ω.map (fun w => (w.1.1.2 + w.2.1.2 + w.1.1.1,
            (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))) =
          shannonH (Ω.map (fun w => (w.1.1.1,
            (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))) :=
        shannonH_map_eq_of_bij Ω _ _
          (fun p => (p.1 - p.2.1, p.2)) (fun q => (q.2.1 + q.1, q.2))
          (fun w => Prod.ext (by dsimp only; abel) rfl) (fun _ => rfl)
      have hs : (Ω.map (fun w => (w.1.1.2 + w.2.1.2 + w.1.1.1,
            (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))).snd =
          (Ω.map (fun w => (w.1.1.1,
            (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2)))))).snd := by
        unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      rw [h1, hs]
    rw [hbij]
    let eOrd : G × (G × (Fin S.n × Fin S.n)) ≃ (Fin S.n × Fin S.n) × (G × G) :=
      { toFun := fun q => (q.2.2, (q.2.1, q.1))
        invFun := fun p => (p.2.2, (p.2.1, p.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := condH_map_snd_equiv
      (Ω.map (fun w => (w.1.1.1, (w.1.1.2 + w.2.1.2, (w.1.1.1 + w.2.1.1, (w.1.2, w.2.2))))))
      (eOrd.trans (minusChildEquiv G S.n))
    unfold stateHA minusChild
    rw [FinLaw.map_comp] at h ⊢
    exact h.symm
  -- Identify e = I(A : Z | W, C, C') = stateE S
  have he : condMutInfo (Jep.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))) = stateE S := by
    unfold Jep stateE; rw [FinLaw.map_comp]
    congr 2; funext w; exact Prod.ext (Prod.ext (by dsimp only [Function.comp_apply]; abel) rfl) rfl
  rw [hHstar, hh0, he] at hep
  linarith

/-! ### Initial State Evaluation -/

lemma stateJ_initial {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) :
    stateJ (initialShearState ctx hm hG) = mutInfo (initialShearPair ctx m) := by
  set P := initialShearPair ctx m
  unfold stateJ initialShearState condMutInfo mutInfo
  have h1 : shannonH (P.map (fun ab => (ab.1, (0 : Fin 1)))) = shannonH P.fst := by
    have h : P.map (fun ab => (ab.1, (0 : Fin 1))) = P.fst.map (fun a => (a, (0 : Fin 1))) := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    rw [h]
    exact shannonH_map_eq_self_of_bij P.fst _ Prod.fst (fun _ => rfl)
  have h2 : shannonH (P.map (fun ab => (ab.2, (0 : Fin 1)))) = shannonH P.snd := by
    have h : P.map (fun ab => (ab.2, (0 : Fin 1))) = P.snd.map (fun a => (a, (0 : Fin 1))) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [h]
    exact shannonH_map_eq_self_of_bij P.snd _ Prod.fst (fun _ => rfl)
  have h3 : shannonH (P.map (fun _ => (0 : Fin 1))) = 0 := by
    have hdir : P.map (fun _ => (0 : Fin 1)) = FinLaw.dirac (0 : Fin 1) := by
      classical
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      rw [FinLaw.map_p]
      simp only [Finset.filter_true, P.sum_eq_one]
      unfold FinLaw.dirac; simp
    rw [hdir, shannonH_dirac]
  have h4 : shannonH (P.map (fun ab => ((ab.1, ab.2), (0 : Fin 1)))) = shannonH P :=
    shannonH_map_eq_self_of_bij P _ Prod.fst (fun _ => rfl)
  simp only [FinLaw.map_comp]
  change shannonH (P.map (fun ab => (ab.1, (0 : Fin 1)))) +
    shannonH (P.map (fun ab => (ab.2, (0 : Fin 1)))) -
    shannonH (P.map (fun ab => ((ab.1, ab.2), (0 : Fin 1)))) -
    shannonH (P.map (fun _ => (0 : Fin 1))) = _
  rw [h1, h2, h3, h4]; ring

lemma stateDelta_initial {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) :
    stateDelta (initialShearState ctx hm hG) =
      shannonH ((initialShearPair ctx m).convAdd (initialShearPair ctx m)) -
        shannonH (initialShearPair ctx m) := by
  set P := initialShearPair ctx m
  unfold stateDelta stateHAB initialShearState
  rw [condH_eq_sub, condH_eq_sub]
  have h0_1 : shannonH ((P.map (fun ab => (ab, (0 : Fin 1)))).snd) = 0 := by
    have hdir : (P.map (fun ab => (ab, (0 : Fin 1)))).snd = FinLaw.dirac (0 : Fin 1) := by
      classical
      unfold FinLaw.snd; rw [FinLaw.map_comp]
      ext x; have hx : x = 0 := Subsingleton.elim x 0; subst hx
      rw [FinLaw.map_p]
      dsimp only [Function.comp_apply]
      simp only [Finset.filter_true, P.sum_eq_one]
      unfold FinLaw.dirac; simp
    rw [hdir, shannonH_dirac]
  have h0_2 : shannonH ((((P.map (fun ab => (ab, (0 : Fin 1)))).prod
      (P.map (fun ab => (ab, (0 : Fin 1))))).map
      (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))).snd) = 0 := by
    have hdir : (((P.map (fun ab => (ab, (0 : Fin 1)))).prod
        (P.map (fun ab => (ab, (0 : Fin 1))))).map
        (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))).snd =
        FinLaw.dirac ((0 : Fin 1), (0 : Fin 1)) := by
      classical
      unfold FinLaw.snd; rw [FinLaw.map_comp]
      ext x; have hx : x = (0, 0) := Prod.ext (Subsingleton.elim x.1 0) (Subsingleton.elim x.2 0)
      subst hx
      rw [FinLaw.map_p]
      dsimp only [Function.comp_apply]
      have hfilt : Finset.univ.filter (fun w : ((G × G) × Fin 1) × ((G × G) × Fin 1) =>
          (w.1.2, w.2.2) = (0, 0)) = Finset.univ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      rw [hfilt, FinLaw.sum_eq_one]
      unfold FinLaw.dirac; simp
    rw [hdir, shannonH_dirac]
  have hH1 : shannonH (P.map (fun ab => (ab, (0 : Fin 1)))) = shannonH P :=
    shannonH_map_eq_self_of_bij P _ Prod.fst (fun _ => rfl)
  have hH2 : shannonH (((P.map (fun ab => (ab, (0 : Fin 1)))).prod
        (P.map (fun ab => (ab, (0 : Fin 1))))).map
        (fun w => ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2)))) =
      shannonH (P.convAdd P) := by
    rw [← FinLaw.map_prod_map, FinLaw.map_comp]
    have hmap : (P.prod P).map ((fun w : ((G × G) × Fin 1) × ((G × G) × Fin 1) =>
          ((w.1.1.1 + w.2.1.1, w.1.1.2 + w.2.1.2), (w.1.2, w.2.2))) ∘
          Prod.map (fun ab => (ab, (0 : Fin 1))) (fun ab => (ab, (0 : Fin 1)))) =
        (P.convAdd P).map (fun ab => (ab, ((0 : Fin 1), (0 : Fin 1)))) := by
      unfold FinLaw.convAdd; rw [FinLaw.map_comp]; rfl
    rw [hmap]
    exact shannonH_map_eq_self_of_bij (P.convAdd P) _ Prod.fst (fun _ => rfl)
  rw [h0_1, h0_2, hH1, hH2]; ring

lemma stateQ_initial_le {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G) :
    stateQ ctx (initialShearState ctx hm hG) ≤ shannonH (initialShearA ctx m) - ctx.h := by
  have hgap := initialShearA_gapSign_ge ctx hm hG true
  unfold stateQ initialShearState
  have hcond_eq : condGapSign F (fun _ => true)
      (((initialShearPair ctx m).map (fun ab => (ab, (0 : Fin 1)))).map (fun t => (t.1.1, t.2))) =
      gapSign F true (initialShearA ctx m) := by
    rw [FinLaw.map_comp]
    set J0 := (initialShearPair ctx m).map (fun ab => (ab.1, (0 : Fin 1)))
    change condGapSign F (fun _ => true) J0 = gapSign F true (initialShearA ctx m)
    unfold condGapSign
    rw [Fin.sum_univ_one]
    have hsnd : J0.snd.p 0 = 1 := by
      have h := J0.snd.sum_eq_one
      rwa [Fin.sum_univ_one] at h
    have hc0 : J0.condSnd 0 = initialShearA ctx m := by
      have hpos : 0 < J0.snd.p 0 := by rw [hsnd]; norm_num
      ext x
      rw [J0.condSnd_p_of_pos hpos, hsnd, div_one]
      have hrew : J0 = (initialShearA ctx m).map (fun a => (a, (0 : Fin 1))) := by
        unfold J0 initialShearA FinLaw.fst; rw [FinLaw.map_comp]; rfl
      rw [hrew]
      let e0 : G ≃ G × Fin 1 :=
        { toFun := fun a => (a, 0)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun ⟨a, i⟩ => Prod.ext rfl (Subsingleton.elim _ _) }
      exact FinLaw.map_p_of_equiv (initialShearA ctx m) e0 (x, 0)
    rw [hsnd, one_mul, hc0]
  rw [hcond_eq]
  linarith

/-! ### Depth-`i` Polarization Tree Averages (`polarAvg`) -/

/-- Uniform average of a real observable `f` over the `2^i` shear states at depth `i`. -/
noncomputable def polarAvg (f : ShearState G → ℝ) : ℕ → ShearState G → ℝ
  | 0, S => f S
  | i + 1, S => (polarAvg f i (plusChild S) + polarAvg f i (minusChild S)) / 2

lemma polarAvg_succ_right (f : ShearState G → ℝ) (i : ℕ) (S : ShearState G) :
    polarAvg f (i + 1) S =
      polarAvg (fun T => (f (plusChild T) + f (minusChild T)) / 2) i S := by
  induction i generalizing S with
  | zero => rfl
  | succ i ih =>
    unfold polarAvg
    rw [ih (plusChild S), ih (minusChild S)]

lemma polarAvg_const (c : ℝ) (i : ℕ) (S : ShearState G) :
    polarAvg (fun _ => c) i S = c := by
  induction i generalizing S with
  | zero => rfl
  | succ i ih => unfold polarAvg; rw [ih, ih]; ring

lemma polarAvg_add (f g : ShearState G → ℝ) (i : ℕ) (S : ShearState G) :
    polarAvg (fun T => f T + g T) i S = polarAvg f i S + polarAvg g i S := by
  induction i generalizing S with
  | zero => rfl
  | succ i ih => unfold polarAvg; rw [ih, ih]; ring

lemma polarAvg_sub (f g : ShearState G → ℝ) (i : ℕ) (S : ShearState G) :
    polarAvg (fun T => f T - g T) i S = polarAvg f i S - polarAvg g i S := by
  induction i generalizing S with
  | zero => rfl
  | succ i ih => unfold polarAvg; rw [ih, ih]; ring

lemma polarAvg_const_mul (c : ℝ) (f : ShearState G → ℝ) (i : ℕ) (S : ShearState G) :
    polarAvg (fun T => c * f T) i S = c * polarAvg f i S := by
  induction i generalizing S with
  | zero => rfl
  | succ i ih => unfold polarAvg; rw [ih, ih]; ring

lemma polarAvg_mono {f g : ShearState G → ℝ} (h : ∀ T : ShearState G, f T ≤ g T)
    (i : ℕ) (S : ShearState G) :
    polarAvg f i S ≤ polarAvg g i S := by
  induction i generalizing S with
  | zero => exact h S
  | succ i ih =>
    unfold polarAvg
    linarith [ih (plusChild S), ih (minusChild S)]

noncomputable def polarJ (S : ShearState G) (i : ℕ) : ℝ := polarAvg stateJ i S
noncomputable def polarDelta (S : ShearState G) (i : ℕ) : ℝ := polarAvg stateDelta i S
noncomputable def polarE (S : ShearState G) (i : ℕ) : ℝ := polarAvg stateE i S
noncomputable def polarQ {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) (i : ℕ) : ℝ := polarAvg (stateQ ctx) i S

lemma polarJ_nonneg (S : ShearState G) (i : ℕ) : 0 ≤ polarJ S i := by
  simpa [polarJ, polarAvg_const] using polarAvg_mono (fun T => stateJ_nonneg T) i S

lemma polarE_nonneg (S : ShearState G) (i : ℕ) : 0 ≤ polarE S i := by
  simpa [polarE, polarAvg_const] using polarAvg_mono (fun T => stateE_nonneg T) i S

/-- Equation (4.4a): exact mutual-information budget `j_{i+1} = j_i - e_i`. -/
lemma polarJ_succ (S : ShearState G) (i : ℕ) :
    polarJ S (i + 1) = polarJ S i - polarE S i := by
  unfold polarJ polarE
  rw [polarAvg_succ_right]
  have heq : (fun T : ShearState G => (stateJ (plusChild T) + stateJ (minusChild T)) / 2) =
      (fun T => stateJ T - stateE T) := funext stateJ_children_avg
  rw [heq, polarAvg_sub]

/-- Equation (4.4b): monotone doubling `Delta_{i+1} <= Delta_i`, hence `Delta_i <= Delta_0`. -/
lemma polarDelta_succ_le (S : ShearState G) (i : ℕ) :
    polarDelta S (i + 1) ≤ polarDelta S i := by
  unfold polarDelta
  rw [polarAvg_succ_right]
  exact polarAvg_mono stateDelta_children_avg_le i S

lemma polarDelta_le_zero (S : ShearState G) (i : ℕ) :
    polarDelta S i ≤ stateDelta S := by
  induction i with
  | zero => exact le_refl _
  | succ i ih => exact (polarDelta_succ_le S i).trans ih

/-- Equation (4.4c): fixed-sign cost update `q_{i+1} <= q_i + (Delta_0 + j_{i+1}) / 2`. -/
lemma polarQ_succ_le {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) (i : ℕ) :
    polarQ ctx S (i + 1) ≤ polarQ ctx S i + (stateDelta S + polarJ S (i + 1)) / 2 := by
  unfold polarQ
  rw [polarAvg_succ_right]
  have h1 := polarAvg_mono (stateQ_children_avg_le ctx) i S
  have hrew : polarAvg (fun T => stateQ ctx T + (stateDelta T + (stateJ T - stateE T)) / 2) i S =
      polarQ ctx S i + (polarDelta S i + (polarJ S i - polarE S i)) / 2 := by
    have hfun : (fun T : ShearState G => stateQ ctx T + (stateDelta T + (stateJ T - stateE T)) / 2) =
        (fun T => stateQ ctx T + (1 / 2) * (stateDelta T + (stateJ T - stateE T))) :=
      funext (fun _ => by ring)
    rw [hfun, polarAvg_add, polarAvg_const_mul, polarAvg_add, polarAvg_sub]
    unfold polarQ polarDelta polarJ polarE; ring
  rw [hrew, ← polarJ_succ S i] at h1
  change polarAvg (fun T => (stateQ ctx (plusChild T) + stateQ ctx (minusChild T)) / 2) i S ≤
    polarQ ctx S i + (stateDelta S + polarJ S (i + 1)) / 2
  linarith [polarDelta_le_zero S i]

/-- Depth-`i` averaged lower bound `(3 + 1/b) * j_i >= D - q_i / b`. -/
lemma polarJ_lower_bound {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) (i : ℕ) :
    ctx.D - polarQ ctx S i / b ≤ (3 + 1 / b) * polarJ S i := by
  have h := polarAvg_mono (stateJ_lower_bound ctx) i S
  have hlhs : polarAvg (fun T => ctx.D - stateQ ctx T / b) i S = ctx.D - polarQ ctx S i / b := by
    have hfun : (fun T : ShearState G => ctx.D - stateQ ctx T / b) =
        (fun T => ctx.D - (1 / b) * stateQ ctx T) := funext (fun _ => by ring)
    rw [hfun, polarAvg_sub, polarAvg_const, polarAvg_const_mul]
    unfold polarQ; ring
  have hrhs : polarAvg (fun T => (3 + 1 / b) * stateJ T) i S = (3 + 1 / b) * polarJ S i :=
    polarAvg_const_mul _ _ i S
  rw [hlhs, hrhs] at h
  exact h

/-- Equation (4.5): depth-`i` averaged drop lower bound for every `k : ℕ`:
    `A_k(b) * (D - (q_i + (Delta_0 + j_i) / 2) / b) - Delta_0 + j_i <= (1 + Z_k(b)) * e_i`. -/
theorem polarE_lower_bound {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (S : ShearState G) (i k : ℕ) :
    A_coeff b k * (ctx.D - (polarQ ctx S i + (stateDelta S + polarJ S i) / 2) / b) -
      stateDelta S + polarJ S i ≤ (1 + Z_coeff b k) * polarE S i := by
  have h := polarAvg_mono (fun T => stateE_lower_bound ctx T k) i S
  have hrhs : polarAvg (fun T => (1 + Z_coeff b k) * stateE T) i S =
      (1 + Z_coeff b k) * polarE S i := polarAvg_const_mul _ _ i S
  have hlhs : polarAvg (fun T =>
      A_coeff b k * (ctx.D - (stateQ ctx T + (stateDelta T + stateJ T) / 2) / b) -
        stateDelta T + stateJ T) i S =
      A_coeff b k * (ctx.D - (polarQ ctx S i + (polarDelta S i + polarJ S i) / 2) / b) -
        polarDelta S i + polarJ S i := by
    have hfun : (fun T : ShearState G =>
        A_coeff b k * (ctx.D - (stateQ ctx T + (stateDelta T + stateJ T) / 2) / b) -
          stateDelta T + stateJ T) =
        (fun T => A_coeff b k * ctx.D +
          ((-A_coeff b k / b) * stateQ ctx T +
          ((-A_coeff b k / (2 * b) - 1) * stateDelta T +
          ((-A_coeff b k / (2 * b) + 1) * stateJ T)))) :=
      funext (fun _ => by ring)
    rw [hfun, polarAvg_add, polarAvg_const, polarAvg_add, polarAvg_add,
      polarAvg_const_mul, polarAvg_const_mul, polarAvg_const_mul]
    unfold polarQ polarDelta polarJ
    ring
  rw [hlhs, hrhs] at h
  have hD_le := polarDelta_le_zero S i
  have hA_nn : 0 ≤ A_coeff b k := A_coeff_nonneg ctx.hb k
  have hdiff : A_coeff b k * (ctx.D - (polarQ ctx S i + (stateDelta S + polarJ S i) / 2) / b) -
      stateDelta S + polarJ S i ≤
      A_coeff b k * (ctx.D - (polarQ ctx S i + (polarDelta S i + polarJ S i) / 2) / b) -
      polarDelta S i + polarJ S i := by
    have hdiv : (polarQ ctx S i + (polarDelta S i + polarJ S i) / 2) / b ≤
        (polarQ ctx S i + (stateDelta S + polarJ S i) / 2) / b :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt ctx.b_pos)
    have hmul : A_coeff b k * (ctx.D - (polarQ ctx S i + (stateDelta S + polarJ S i) / 2) / b) ≤
        A_coeff b k * (ctx.D - (polarQ ctx S i + (polarDelta S i + polarJ S i) / 2) / b) :=
      mul_le_mul_of_nonneg_left (by linarith) hA_nn
    linarith
  exact hdiff.trans h

end ShearPolarization

/-! ## Section 5: Contradiction Lemmas and Proposition 4.2 (Affine Bounds and Eventual 6L) -/

section Contradictions

/-- Large-step shear-polarization contradiction: if `t / (b * D) <= t₀ < 1` and there exist
    `T >= 1, k >= 1` with `A_k(b) * (1 - t₀ - 4 * (T + 1) / b) > 4 + (2^(k+1) - 1) * (4 / T)`,
    then no `ExtremalCtx F b` can exist on any `m`-torsion group (`m >= 2`). -/
theorem shear_polarization_large_step_contradiction
    {G : Type*} [AddCommGroup G] [Fintype G]
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G)
    {t₀ : ℝ} (ht₀_lt : t₀ < 1)
    (ht_le : shannonH (initialShearA ctx m) - ctx.h ≤ t₀ * b * ctx.D)
    {T k : ℕ} (hT : 1 ≤ T) (_hk : 1 ≤ k)
    (hstrict : A_coeff b k * (1 - t₀ - 4 * ((T : ℝ) + 1) / b) >
      4 + ((2 : ℝ) ^ (k + 1) - 1) * (4 / (T : ℝ))) :
    False := by
  set S₀ := initialShearState ctx hm hG
  set t := shannonH (initialShearA ctx m) - ctx.h
  have hbpos := ctx.b_pos
  have hDpos := ctx.D_pos
  have ht_div : t / b ≤ t₀ * ctx.D := by
    rw [div_le_iff₀ hbpos]; linarith
  have hDelta0_le : stateDelta S₀ ≤ 4 * ctx.D := by
    rw [stateDelta_initial]
    have h1 := initialShearPair_delta_le ctx hm
    change shannonH ((initialShearPair ctx m).convAdd (initialShearPair ctx m)) -
      shannonH (initialShearPair ctx m) ≤ 2 * ctx.D + 2 * t / b at h1
    have h2 : 2 * t / b = 2 * (t / b) := by ring
    nlinarith
  have hj0_le : polarJ S₀ 0 ≤ 4 * ctx.D := by
    change stateJ S₀ ≤ 4 * ctx.D
    rw [stateJ_initial]
    have h1 := initialShearPair_mutInfo_le ctx hm hG
    change mutInfo (initialShearPair ctx m) ≤ 2 * ctx.D + 2 * t / b at h1
    have h2 : 2 * t / b = 2 * (t / b) := by ring
    nlinarith
  have hq0_le : polarQ ctx S₀ 0 ≤ t₀ * b * ctx.D := by
    change stateQ ctx S₀ ≤ t₀ * b * ctx.D
    exact (stateQ_initial_le ctx hm hG).trans ht_le
  have hj_le : ∀ i : ℕ, polarJ S₀ i ≤ 4 * ctx.D := by
    intro i
    induction i with
    | zero => exact hj0_le
    | succ i ih =>
      rw [polarJ_succ]
      linarith [polarE_nonneg S₀ i]
  have hq_le : ∀ i : ℕ, polarQ ctx S₀ i ≤ (t₀ * b + 4 * (i : ℝ)) * ctx.D := by
    intro i
    induction i with
    | zero => simpa using hq0_le
    | succ i ih =>
      have h1 := polarQ_succ_le ctx S₀ i
      have h2 := hj_le (i + 1)
      push_cast
      linarith
  -- Telescoping sum ∑_{i < T} e_i = j_0 - j_T <= 4 * D
  have hsum_e : ∑ i ∈ Finset.range T, polarE S₀ i ≤ 4 * ctx.D := by
    have htel : ∑ i ∈ Finset.range T, polarE S₀ i = polarJ S₀ 0 - polarJ S₀ T := by
      have heq : ∀ i, polarE S₀ i = -(polarJ S₀ (i + 1) - polarJ S₀ i) := by
        intro i; rw [polarJ_succ]; ring
      simp_rw [heq, Finset.sum_neg_distrib, Finset.sum_range_sub (polarJ S₀)]
      ring
    rw [htel]
    linarith [polarJ_nonneg S₀ T]
  -- Pick some i < T with polarE S₀ i <= 4 * D / T
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hex : ∃ i ∈ Finset.range T, polarE S₀ i ≤ 4 * ctx.D / (T : ℝ) := by
    by_contra hall
    push Not at hall
    have hgt : ∑ _i ∈ Finset.range T, (4 * ctx.D / (T : ℝ)) <
        ∑ i ∈ Finset.range T, polarE S₀ i :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hTpos)] at hgt
    linarith
  obtain ⟨i, hi_mem, hi_e⟩ := hex
  have hi_lt : i < T := Finset.mem_range.mp hi_mem
  have hdrop := polarE_lower_bound ctx S₀ i k
  have hZ_le : 1 + Z_coeff b k ≤ (2 : ℝ) ^ (k + 1) - 1 := by
    linarith [Z_coeff_le ctx.hb k]
  have hA_nn : 0 ≤ A_coeff b k := A_coeff_nonneg ctx.hb k
  have hq_pad : polarQ ctx S₀ i + (stateDelta S₀ + polarJ S₀ i) / 2 ≤
      (t₀ * b + 4 * ((T : ℝ) + 1)) * ctx.D := by
    have h1 := hq_le i
    have h2 := hj_le i
    have hi_r : (i : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hi_lt)
    nlinarith
  have harg : (1 - t₀ - 4 * ((T : ℝ) + 1) / b) * ctx.D ≤
      ctx.D - (polarQ ctx S₀ i + (stateDelta S₀ + polarJ S₀ i) / 2) / b := by
    have hdiv : (polarQ ctx S₀ i + (stateDelta S₀ + polarJ S₀ i) / 2) / b ≤
        (t₀ + 4 * ((T : ℝ) + 1) / b) * ctx.D := by
      rw [div_le_iff₀ hbpos]
      have hr : (t₀ + 4 * ((T : ℝ) + 1) / b) * ctx.D * b =
          (t₀ * b + 4 * ((T : ℝ) + 1)) * ctx.D := by
        field_simp [ne_of_gt hbpos]
      linarith
    linarith
  have hlhs_ge : (A_coeff b k * (1 - t₀ - 4 * ((T : ℝ) + 1) / b) - 4) * ctx.D ≤
      (1 + Z_coeff b k) * polarE S₀ i := by
    have hmul := mul_le_mul_of_nonneg_left harg hA_nn
    have hj_nn := polarJ_nonneg S₀ i
    have hrew : A_coeff b k * ((1 - t₀ - 4 * ((T : ℝ) + 1) / b) * ctx.D) =
        A_coeff b k * (1 - t₀ - 4 * ((T : ℝ) + 1) / b) * ctx.D := by ring
    linarith
  have hrhs_le : (1 + Z_coeff b k) * polarE S₀ i ≤
      ((2 : ℝ) ^ (k + 1) - 1) * (4 / (T : ℝ)) * ctx.D := by
    have hpow_ge : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      linarith
    have h1 : (1 + Z_coeff b k) * polarE S₀ i ≤ ((2 : ℝ) ^ (k + 1) - 1) * polarE S₀ i :=
      mul_le_mul_of_nonneg_right hZ_le (polarE_nonneg S₀ i)
    have h2 : ((2 : ℝ) ^ (k + 1) - 1) * polarE S₀ i ≤
        ((2 : ℝ) ^ (k + 1) - 1) * (4 * ctx.D / (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hi_e hpow_ge
    have hrew : ((2 : ℝ) ^ (k + 1) - 1) * (4 * ctx.D / (T : ℝ)) =
        ((2 : ℝ) ^ (k + 1) - 1) * (4 / (T : ℝ)) * ctx.D := by ring
    linarith
  have hfinal : (A_coeff b k * (1 - t₀ - 4 * ((T : ℝ) + 1) / b) - 4) * ctx.D ≤
      ((2 : ℝ) ^ (k + 1) - 1) * (4 / (T : ℝ)) * ctx.D := hlhs_ge.trans hrhs_le
  have hcancel := le_of_mul_le_mul_right hfinal hDpos
  linarith

/-! ### Exact Outward-Rounded Integer Polarization Checker -/

def polarScale : ℕ := 1000000000000

def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b

structure PolarCoeffs where
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ
  a7 : ℕ
  a8 : ℕ
  a9 : ℕ
  a10 : ℕ
  a11 : ℕ
  a12 : ℕ

def nextA (bNum bDen aPrev : ℕ) : ℕ :=
  polarScale + ((bNum - bDen) * aPrev) / bNum

def mkPolarCoeffs (bNum bDen : ℕ) : PolarCoeffs :=
  let a1 := nextA bNum bDen 0
  let a2 := nextA bNum bDen a1
  let a3 := nextA bNum bDen a2
  let a4 := nextA bNum bDen a3
  let a5 := nextA bNum bDen a4
  let a6 := nextA bNum bDen a5
  let a7 := nextA bNum bDen a6
  let a8 := nextA bNum bDen a7
  let a9 := nextA bNum bDen a8
  let a10 := nextA bNum bDen a9
  let a11 := nextA bNum bDen a10
  let a12 := nextA bNum bDen a11
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

def getCoeff (c : PolarCoeffs) : ℕ → ℕ × ℕ
  | 1 => (c.a1, 3)
  | 2 => (c.a2, 7)
  | 3 => (c.a3, 15)
  | 4 => (c.a4, 31)
  | 5 => (c.a5, 63)
  | 6 => (c.a6, 127)
  | 7 => (c.a7, 255)
  | 8 => (c.a8, 511)
  | 9 => (c.a9, 1023)
  | 10 => (c.a10, 2047)
  | 11 => (c.a11, 4095)
  | 12 => (c.a12, 8191)
  | _ => (0, 1)

def evalCand (c : PolarCoeffs) (twoD jNat rem k : ℕ) : ℕ :=
  let pair := getCoeff c k
  let pos := (pair.1 * rem) / polarScale + jNat
  if twoD ≤ pos then (pos - twoD) / pair.2 else 0

inductive PolarRes where
  | closed
  | failed
  | cont (jNat qNat kCur : ℕ)
  deriving DecidableEq

def polarBestUp (c : PolarCoeffs) (twoD jNat rem d0 kCur : ℕ) : ℕ × ℕ :=
  if kCur < 12 then
    let dp := evalCand c twoD jNat rem (kCur + 1)
    if d0 < dp then (dp, kCur + 1) else (d0, kCur)
  else (d0, kCur)

def polarBestDown (c : PolarCoeffs) (twoD jNat rem drop1 k1 : ℕ) : ℕ × ℕ :=
  if 1 < k1 then
    let dm := evalCand c twoD jNat rem (k1 - 1)
    if drop1 < dm then (dm, k1 - 1) else (drop1, k1)
  else (drop1, k1)

def polarStepOne (bNum bDen twoB twoD b3p1 bScale : ℕ) (c : PolarCoeffs)
    (jNat qNat kCur : ℕ) : PolarRes :=
  if b3p1 * jNat + bNum * qNat < bScale then
    .closed
  else
    let padHi := ceilDivNat ((twoD + jNat) * bDen) twoB
    if polarScale < qNat + padHi then
      .failed
    else
      let rem := polarScale - (qNat + padHi)
      let d0 := evalCand c twoD jNat rem kCur
      match polarBestUp c twoD jNat rem d0 kCur with
      | (drop1, k1) =>
        match polarBestDown c twoD jNat rem drop1 k1 with
        | (drop, kNext) =>
          if jNat < drop then
            .closed
          else
            let jNext := jNat - drop
            let qNext := qNat + ceilDivNat ((twoD + jNext) * bDen) twoB
            .cont jNext qNext kNext

def polarRunPow (bNum bDen twoB twoD b3p1 bScale : ℕ) (c : PolarCoeffs) :
    ℕ → PolarRes → PolarRes
  | 0, .cont jNat qNat kCur => polarStepOne bNum bDen twoB twoD b3p1 bScale c jNat qNat kCur
  | 0, r => r
  | k + 1, r =>
    match polarRunPow bNum bDen twoB twoD b3p1 bScale c k r with
    | .cont jNat qNat kCur =>
      polarRunPow bNum bDen twoB twoD b3p1 bScale c k (.cont jNat qNat kCur)
    | res => res

def polarCheck (bNum bDen tNum tDen logSteps : ℕ) : Bool :=
  if bDen == 0 || tDen == 0 || bNum ≤ bDen then
    false
  else
    let tHi := ceilDivNat (polarScale * tNum) tDen
    if polarScale ≤ tHi then
      false
    else
      let twoD := 2 * (polarScale + tHi)
      let c := mkPolarCoeffs bNum bDen
      match polarRunPow bNum bDen (2 * bNum) twoD (3 * bNum + bDen) (polarScale * bNum) c
        logSteps (.cont twoD tHi 1) with
      | .closed => true
      | _ => false

lemma ceilDivNat_sound {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb_r]
  unfold ceilDivNat
  have hnat : a ≤ (a + b - 1) / b * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hdiv
    omega
  exact_mod_cast hnat

lemma floorDivNat_sound {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hb_r]
  exact_mod_cast Nat.div_mul_le_self a b

lemma nextA_sound {bNum bDen aPrev k : ℕ} {b : ℝ}
    (hbDen : 0 < bDen) (hblt : bDen < bNum) (hb_le : (bNum : ℝ) / (bDen : ℝ) ≤ b)
    (hprev : (aPrev : ℝ) / (polarScale : ℝ) ≤ A_coeff b k) :
    (nextA bNum bDen aPrev : ℝ) / (polarScale : ℝ) ≤ A_coeff b (k + 1) := by
  have hS : (0 : ℝ) < (polarScale : ℝ) := by unfold polarScale; norm_num
  have hbNum : 0 < bNum := by omega
  have hbNum_r : (0 : ℝ) < (bNum : ℝ) := Nat.cast_pos.mpr hbNum
  have hbDen_r : (0 : ℝ) < (bDen : ℝ) := Nat.cast_pos.mpr hbDen
  have hb_pos : 0 < b := lt_of_lt_of_le (div_pos hbNum_r hbDen_r) hb_le
  have hz_le : 1 / b ≤ (bDen : ℝ) / (bNum : ℝ) := by
    rw [div_le_div_iff₀ hb_pos hbNum_r]
    have := (div_le_iff₀ hbDen_r).mp hb_le
    linarith
  have h1m : 1 - (bDen : ℝ) / (bNum : ℝ) ≤ 1 - 1 / b := by linarith
  have h1m_nn : 0 ≤ 1 - (bDen : ℝ) / (bNum : ℝ) := by
    have : (bDen : ℝ) ≤ (bNum : ℝ) := Nat.cast_le.mpr (le_of_lt hblt)
    rw [sub_nonneg, div_le_one hbNum_r]; exact this
  have hfl : ((((bNum - bDen) * aPrev) / bNum : ℕ) : ℝ) ≤
      (((bNum - bDen : ℕ) : ℝ) * (aPrev : ℝ)) / (bNum : ℝ) := by
    have h := floorDivNat_sound (a := (bNum - bDen) * aPrev) hbNum
    push_cast at h ⊢
    exact h
  have hsub : ((bNum - bDen : ℕ) : ℝ) / (bNum : ℝ) = 1 - (bDen : ℝ) / (bNum : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hblt), sub_div, div_self (ne_of_gt hbNum_r)]
  rw [A_coeff_succ]
  unfold nextA
  rw [Nat.cast_add, add_div, div_self (ne_of_gt hS)]
  have hterm : ((((bNum - bDen) * aPrev) / bNum : ℕ) : ℝ) / (polarScale : ℝ) ≤
      (1 - 1 / b) * A_coeff b k := by
    calc ((((bNum - bDen) * aPrev) / bNum : ℕ) : ℝ) / (polarScale : ℝ)
        ≤ ((((bNum - bDen : ℕ) : ℝ) * (aPrev : ℝ)) / (bNum : ℝ)) / (polarScale : ℝ) :=
          div_le_div_of_nonneg_right hfl (le_of_lt hS)
      _ = (((bNum - bDen : ℕ) : ℝ) / (bNum : ℝ)) * ((aPrev : ℝ) / (polarScale : ℝ)) := by ring
      _ = (1 - (bDen : ℝ) / (bNum : ℝ)) * ((aPrev : ℝ) / (polarScale : ℝ)) := by rw [hsub]
      _ ≤ (1 - (bDen : ℝ) / (bNum : ℝ)) * A_coeff b k :=
          mul_le_mul_of_nonneg_left hprev h1m_nn
      _ ≤ (1 - 1 / b) * A_coeff b k := by
          have hA_nn : 0 ≤ A_coeff b k := A_coeff_nonneg (by
            have : (1 : ℝ) < (bNum : ℝ) / (bDen : ℝ) := by
              rw [one_lt_div hbDen_r]; exact Nat.cast_lt.mpr hblt
            linarith) k
          exact mul_le_mul_of_nonneg_right h1m hA_nn
  linarith

lemma getCoeff_sound {bNum bDen k : ℕ} {b : ℝ}
    (hbDen : 0 < bDen) (hblt : bDen < bNum) (hb_le : (bNum : ℝ) / (bDen : ℝ) ≤ b)
    (hk1 : 1 ≤ k) (hk12 : k ≤ 12) :
    let c := mkPolarCoeffs bNum bDen
    ((getCoeff c k).1 : ℝ) / (polarScale : ℝ) ≤ A_coeff b k ∧
    ((getCoeff c k).2 : ℝ) = (2 : ℝ) ^ (k + 1) - 1 := by
  intro c
  have h0 : ((0 : ℕ) : ℝ) / (polarScale : ℝ) ≤ A_coeff b 0 := by simp [A_coeff_zero]
  have h1 : (c.a1 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 1 := nextA_sound hbDen hblt hb_le h0
  have h2 : (c.a2 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 2 := nextA_sound hbDen hblt hb_le h1
  have h3 : (c.a3 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 3 := nextA_sound hbDen hblt hb_le h2
  have h4 : (c.a4 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 4 := nextA_sound hbDen hblt hb_le h3
  have h5 : (c.a5 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 5 := nextA_sound hbDen hblt hb_le h4
  have h6 : (c.a6 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 6 := nextA_sound hbDen hblt hb_le h5
  have h7 : (c.a7 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 7 := nextA_sound hbDen hblt hb_le h6
  have h8 : (c.a8 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 8 := nextA_sound hbDen hblt hb_le h7
  have h9 : (c.a9 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 9 := nextA_sound hbDen hblt hb_le h8
  have h10 : (c.a10 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 10 := nextA_sound hbDen hblt hb_le h9
  have h11 : (c.a11 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 11 := nextA_sound hbDen hblt hb_le h10
  have h12 : (c.a12 : ℝ) / (polarScale : ℝ) ≤ A_coeff b 12 := nextA_sound hbDen hblt hb_le h11
  interval_cases k
  · exact ⟨h1, by norm_num [getCoeff]⟩
  · exact ⟨h2, by norm_num [getCoeff]⟩
  · exact ⟨h3, by norm_num [getCoeff]⟩
  · exact ⟨h4, by norm_num [getCoeff]⟩
  · exact ⟨h5, by norm_num [getCoeff]⟩
  · exact ⟨h6, by norm_num [getCoeff]⟩
  · exact ⟨h7, by norm_num [getCoeff]⟩
  · exact ⟨h8, by norm_num [getCoeff]⟩
  · exact ⟨h9, by norm_num [getCoeff]⟩
  · exact ⟨h10, by norm_num [getCoeff]⟩
  · exact ⟨h11, by norm_num [getCoeff]⟩
  · exact ⟨h12, by norm_num [getCoeff]⟩

/-- Single-candidate soundness for `evalCand` in normalized `(J/D, Q/(bD), E/D)` coordinates. -/
lemma polarEvalCand_sound {b : ℝ} {bNum bDen twoD jNat qNat rem k : ℕ}
    {c : PolarCoeffs} {DeltaR Ji Qi Ei Jnext : ℝ}
    (hb : 1 < b) (hz_le : 1 / b ≤ (bDen : ℝ) / (bNum : ℝ))
    (hc : ((getCoeff c k).1 : ℝ) / (polarScale : ℝ) ≤ A_coeff b k ∧
          ((getCoeff c k).2 : ℝ) = (2 : ℝ) ^ (k + 1) - 1)
    (hk1 : 1 ≤ k)
    (hDelta : DeltaR ≤ (twoD : ℝ) / (polarScale : ℝ))
    (hJ_nn : 0 ≤ Ji) (hE_nn : 0 ≤ Ei) (hJ_succ : Jnext = Ji - Ei)
    (hJi : Ji ≤ (jNat : ℝ) / (polarScale : ℝ))
    (hQi : Qi ≤ (qNat : ℝ) / (polarScale : ℝ))
    (hrem : (rem : ℝ) / (polarScale : ℝ) ≤
      1 - (qNat : ℝ) / (polarScale : ℝ) -
        (((twoD : ℝ) / (polarScale : ℝ) + (jNat : ℝ) / (polarScale : ℝ)) / 2) *
          ((bDen : ℝ) / (bNum : ℝ)))
    (hdrop : A_coeff b k * (1 - Qi - (DeltaR + Ji) / (2 * b)) - DeltaR + Ji ≤
      (1 + Z_coeff b k) * Ei) :
    Jnext ≤ ((jNat : ℝ) - (evalCand c twoD jNat rem k : ℝ)) / (polarScale : ℝ) := by
  have hS_pos : (0 : ℝ) < (polarScale : ℝ) := by unfold polarScale; norm_num
  have hbpos : 0 < b := by linarith only [hb]
  dsimp only [evalCand]
  set aLo := (getCoeff c k).1
  set den := (getCoeff c k).2
  set pos := (aLo * rem) / polarScale + jNat
  by_cases hpos : twoD ≤ pos
  · simp only [hpos, ↓reduceIte]
    obtain ⟨haLo, hden_eq⟩ := hc
    change (aLo : ℝ) / (polarScale : ℝ) ≤ A_coeff b k at haLo
    change (den : ℝ) = (2 : ℝ) ^ (k + 1) - 1 at hden_eq
    have hden_ge3 : (3 : ℝ) ≤ (den : ℝ) := by
      rw [hden_eq]
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at this; exact this
      linarith only [h4]
    have hden_pos : (0 : ℝ) < (den : ℝ) := by linarith only [hden_ge3]
    have hdrop_norm : A_coeff b k * (1 - Qi - (DeltaR + Ji) / (2 * b)) - DeltaR + Ji ≤
        (den : ℝ) * Ei := by
      have hZ : 1 + Z_coeff b k ≤ (den : ℝ) := by
        rw [hden_eq]; linarith only [Z_coeff_le hb k]
      have h1 : (1 + Z_coeff b k) * Ei ≤ (den : ℝ) * Ei := mul_le_mul_of_nonneg_right hZ hE_nn
      exact hdrop.trans h1
    set aR : ℝ := (aLo : ℝ) / (polarScale : ℝ)
    set zB : ℝ := (bDen : ℝ) / (bNum : ℝ)
    set twoDR : ℝ := (twoD : ℝ) / (polarScale : ℝ)
    set jR : ℝ := (jNat : ℝ) / (polarScale : ℝ)
    set qR : ℝ := (qNat : ℝ) / (polarScale : ℝ)
    have haR_nn : 0 ≤ aR := by dsimp only [aR]; positivity
    have hzB_nn : 0 ≤ zB := by dsimp only [zB]; positivity
    have htwoDR_nn : 0 ≤ twoDR := by dsimp only [twoDR]; positivity
    have hinner1 : 1 - qR - ((twoDR + Ji) / 2) * zB ≤ 1 - Qi - (DeltaR + Ji) / (2 * b) := by
      have hrew : (DeltaR + Ji) / (2 * b) = ((DeltaR + Ji) / 2) * (1 / b) := by ring
      rw [hrew]
      have hle2 : ((DeltaR + Ji) / 2) * (1 / b) ≤ ((twoDR + Ji) / 2) * (1 / b) :=
        mul_le_mul_of_nonneg_right (by linarith only [hDelta]) (by positivity)
      have hle3 : ((twoDR + Ji) / 2) * (1 / b) ≤ ((twoDR + Ji) / 2) * zB :=
        mul_le_mul_of_nonneg_left hz_le (by linarith only [htwoDR_nn, hJ_nn])
      linarith only [hQi, hle2, hle3]
    have hinner_nn : 0 ≤ 1 - Qi - (DeltaR + Ji) / (2 * b) := by
      have h1 : ((twoDR + Ji) / 2) * zB ≤ ((twoDR + jR) / 2) * zB :=
        mul_le_mul_of_nonneg_right (by linarith only [hJi]) hzB_nn
      have hrem_nn : (0 : ℝ) ≤ (rem : ℝ) / (polarScale : ℝ) := by positivity
      linarith only [hinner1, h1, hrem, hrem_nn]
    have hdrop2 : aR * (1 - qR - ((twoDR + Ji) / 2) * zB) - twoDR + Ji ≤ (den : ℝ) * Ei := by
      have hA_rep := mul_le_mul_of_nonneg_right haLo hinner_nn
      have hin_rep := mul_le_mul_of_nonneg_left hinner1 haR_nn
      linarith only [hdrop_norm, hA_rep, hin_rep, hDelta]
    have hcoef_pos : 0 ≤ (den : ℝ) - 1 + aR * zB / 2 := by
      have : 0 ≤ aR * zB / 2 := by positivity
      linarith only [hden_ge3, this]
    have hJnext_den : (den : ℝ) * Jnext ≤
        (den : ℝ) * jR - (aR * (1 - qR - ((twoDR + jR) / 2) * zB) - twoDR + jR) := by
      have hstep1 : (den : ℝ) * Jnext ≤
          ((den : ℝ) - 1 + aR * zB / 2) * Ji - (aR * (1 - qR - twoDR / 2 * zB) - twoDR) := by
        rw [hJ_succ]
        have hrew : aR * (1 - qR - (twoDR + Ji) / 2 * zB) =
            aR * (1 - qR - twoDR / 2 * zB) - (aR * zB / 2) * Ji := by ring
        linarith only [hdrop2, hrew]
      have hmono := mul_le_mul_of_nonneg_left hJi hcoef_pos
      have hrew2 : ((den : ℝ) - 1 + aR * zB / 2) * jR - (aR * (1 - qR - twoDR / 2 * zB) - twoDR) =
          (den : ℝ) * jR - (aR * (1 - qR - ((twoDR + jR) / 2) * zB) - twoDR + jR) := by ring
      linarith only [hstep1, hmono, hrew2]
    have hrem_mul := mul_le_mul_of_nonneg_left hrem haR_nn
    have hfl1 : ((((aLo * rem) / polarScale : ℕ) : ℝ)) / (polarScale : ℝ) ≤
        aR * ((rem : ℝ) / (polarScale : ℝ)) := by
      have h := floorDivNat_sound (a := aLo * rem) (b := polarScale) (by unfold polarScale; omega)
      have hdiv := div_le_div_of_nonneg_right h (le_of_lt hS_pos)
      have hrew : ((aLo * rem : ℕ) : ℝ) / (polarScale : ℝ) / (polarScale : ℝ) =
          aR * ((rem : ℝ) / (polarScale : ℝ)) := by
        dsimp only [aR]; push_cast; ring
      linarith only [hdiv, hrew]
    have hfl2 : (den : ℝ) * ((((pos - twoD) / den : ℕ) : ℝ) / (polarScale : ℝ)) ≤
        ((pos - twoD : ℕ) : ℝ) / (polarScale : ℝ) := by
      have h1 : (den : ℝ) * (((pos - twoD) / den : ℕ) : ℝ) ≤ ((pos - twoD : ℕ) : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.div_mul_le_self (pos - twoD) den)
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hS_pos)
      rw [mul_div_assoc] at hdiv
      exact hdiv
    have hpos_sub : ((pos - twoD : ℕ) : ℝ) / (polarScale : ℝ) =
        ((((aLo * rem) / polarScale : ℕ) : ℝ)) / (polarScale : ℝ) + jR - twoDR := by
      rw [Nat.cast_sub hpos]
      dsimp only [pos, jR, twoDR]; push_cast; ring
    have hJnext_final : (den : ℝ) * Jnext ≤
        (den : ℝ) * (((jNat : ℝ) - (((pos - twoD) / den : ℕ) : ℝ)) / (polarScale : ℝ)) := by
      have hr : (den : ℝ) * (((jNat : ℝ) - (((pos - twoD) / den : ℕ) : ℝ)) / (polarScale : ℝ)) =
          (den : ℝ) * jR - (den : ℝ) * ((((pos - twoD) / den : ℕ) : ℝ) / (polarScale : ℝ)) := by
        dsimp only [jR]; ring
      linarith only [hJnext_den, hrem_mul, hfl1, hfl2, hpos_sub, hr]
    exact le_of_mul_le_mul_left hJnext_final hden_pos
  · simp only [hpos, ↓reduceIte, Nat.cast_zero, sub_zero]
    linarith only [hJ_succ, hJi, hE_nn]

/-- Single-step soundness for `polarStepOne` at depth `i`. -/
lemma polarStepOne_sound {G : Type*} [AddCommGroup G] [Fintype G]
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) (S₀ : ShearState G)
    {bNum bDen twoD : ℕ} {c : PolarCoeffs}
    (hbNum : 0 < bNum)
    (hz_le : 1 / b ≤ (bDen : ℝ) / (bNum : ℝ))
    (hc_sound : ∀ k, 1 ≤ k → k ≤ 12 →
      ((getCoeff c k).1 : ℝ) / (polarScale : ℝ) ≤ A_coeff b k ∧
      ((getCoeff c k).2 : ℝ) = (2 : ℝ) ^ (k + 1) - 1)
    (hDelta_norm : stateDelta S₀ / ctx.D ≤ (twoD : ℝ) / (polarScale : ℝ))
    (i jNat qNat kCur : ℕ) (hk1 : 1 ≤ kCur) (hk12 : kCur ≤ 12)
    (hJi : polarJ S₀ i / ctx.D ≤ (jNat : ℝ) / (polarScale : ℝ))
    (hQi : polarQ ctx S₀ i / (b * ctx.D) ≤ (qNat : ℝ) / (polarScale : ℝ)) :
    match polarStepOne bNum bDen (2 * bNum) twoD (3 * bNum + bDen) (polarScale * bNum) c
      jNat qNat kCur with
    | .closed => False
    | .failed => True
    | .cont jNext qNext kNext =>
      1 ≤ kNext ∧ kNext ≤ 12 ∧
      polarJ S₀ (i + 1) / ctx.D ≤ (jNext : ℝ) / (polarScale : ℝ) ∧
      polarQ ctx S₀ (i + 1) / (b * ctx.D) ≤ (qNext : ℝ) / (polarScale : ℝ) := by
  have hS_pos : (0 : ℝ) < (polarScale : ℝ) := by unfold polarScale; norm_num
  have hbNum_r : (0 : ℝ) < (bNum : ℝ) := Nat.cast_pos.mpr hbNum
  have hbpos := ctx.b_pos
  have hDpos := ctx.D_pos
  have hJ_nn : 0 ≤ polarJ S₀ i / ctx.D := div_nonneg (polarJ_nonneg S₀ i) (le_of_lt hDpos)
  have hE_nn : 0 ≤ polarE S₀ i / ctx.D := div_nonneg (polarE_nonneg S₀ i) (le_of_lt hDpos)
  have hJ_succ : polarJ S₀ (i + 1) / ctx.D = polarJ S₀ i / ctx.D - polarE S₀ i / ctx.D := by
    rw [polarJ_succ, sub_div]
  unfold polarStepOne
  by_cases hterm : (3 * bNum + bDen) * jNat + bNum * qNat < polarScale * bNum
  · simp only [hterm, ↓reduceIte]
    have hlow := polarJ_lower_bound ctx S₀ i
    have hlow_norm : 1 - polarQ ctx S₀ i / (b * ctx.D) ≤ (3 + 1 / b) * (polarJ S₀ i / ctx.D) := by
      have hdiv := div_le_div_of_nonneg_right hlow (le_of_lt hDpos)
      have hl : (ctx.D - polarQ ctx S₀ i / b) / ctx.D = 1 - polarQ ctx S₀ i / (b * ctx.D) := by
        field_simp [ne_of_gt hbpos, ne_of_gt hDpos]
      have hr : ((3 + 1 / b) * polarJ S₀ i) / ctx.D = (3 + 1 / b) * (polarJ S₀ i / ctx.D) := by ring
      linarith only [hdiv, hl, hr]
    have h1 : (3 + 1 / b) * (polarJ S₀ i / ctx.D) ≤
        (3 + (bDen : ℝ) / (bNum : ℝ)) * ((jNat : ℝ) / (polarScale : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_right
        (by linarith only [hz_le] : 3 + 1 / b ≤ 3 + (bDen : ℝ) / (bNum : ℝ)) hJ_nn
      have hb' := mul_le_mul_of_nonneg_left hJi (by positivity : (0 : ℝ) ≤ 3 + (bDen : ℝ) / (bNum : ℝ))
      exact ha.trans hb'
    have hterm_r : ((3 * bNum + bDen : ℕ) : ℝ) * (jNat : ℝ) + (bNum : ℝ) * (qNat : ℝ) <
        (polarScale : ℝ) * (bNum : ℝ) := by
      have : (((3 * bNum + bDen) * jNat + bNum * qNat : ℕ) : ℝ) <
          ((polarScale * bNum : ℕ) : ℝ) := Nat.cast_lt.mpr hterm
      push_cast at this ⊢; exact this
    have hterm_div : (3 + (bDen : ℝ) / (bNum : ℝ)) * ((jNat : ℝ) / (polarScale : ℝ)) +
        (qNat : ℝ) / (polarScale : ℝ) < 1 := by
      have hdiv := (div_lt_one (mul_pos hS_pos hbNum_r)).mpr hterm_r
      have hrew : (((3 * bNum + bDen : ℕ) : ℝ) * (jNat : ℝ) + (bNum : ℝ) * (qNat : ℝ)) /
          ((polarScale : ℝ) * (bNum : ℝ)) =
          (3 + (bDen : ℝ) / (bNum : ℝ)) * ((jNat : ℝ) / (polarScale : ℝ)) +
            (qNat : ℝ) / (polarScale : ℝ) := by
        push_cast; field_simp [ne_of_gt hbNum_r, ne_of_gt hS_pos]
      linarith only [hdiv, hrew]
    linarith only [hlow_norm, h1, hQi, hterm_div]
  · simp only [hterm, ↓reduceIte]
    set padHi := ceilDivNat ((twoD + jNat) * bDen) (2 * bNum)
    by_cases hfail : polarScale < qNat + padHi
    · simp only [hfail, ↓reduceIte]
    · simp only [hfail, ↓reduceIte]
      set rem := polarScale - (qNat + padHi)
      have hrem_sound : (rem : ℝ) / (polarScale : ℝ) ≤
          1 - (qNat : ℝ) / (polarScale : ℝ) -
            (((twoD : ℝ) / (polarScale : ℝ) + (jNat : ℝ) / (polarScale : ℝ)) / 2) *
              ((bDen : ℝ) / (bNum : ℝ)) := by
        have hpad_sound : (((twoD : ℝ) / (polarScale : ℝ) + (jNat : ℝ) / (polarScale : ℝ)) / 2) *
            ((bDen : ℝ) / (bNum : ℝ)) ≤ (padHi : ℝ) / (polarScale : ℝ) := by
          have hc := ceilDivNat_sound (a := (twoD + jNat) * bDen) (b := 2 * bNum) (by omega)
          have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hS_pos)
          have hl : (((twoD + jNat) * bDen : ℕ) : ℝ) / ((2 * bNum : ℕ) : ℝ) / (polarScale : ℝ) =
              (((twoD : ℝ) / (polarScale : ℝ) + (jNat : ℝ) / (polarScale : ℝ)) / 2) *
                ((bDen : ℝ) / (bNum : ℝ)) := by
            push_cast; field_simp [ne_of_gt hbNum_r, ne_of_gt hS_pos]
          linarith only [hdiv, hl]
        have hle : qNat + padHi ≤ polarScale := by omega
        have hcast : (rem : ℝ) = (polarScale : ℝ) - ((qNat : ℝ) + (padHi : ℝ)) := by
          dsimp only [rem]; rw [Nat.cast_sub hle]; push_cast; ring
        rw [hcast, sub_div, add_div, div_self (ne_of_gt hS_pos)]
        linarith only [hpad_sound]
      have heval : ∀ k : ℕ, 1 ≤ k → k ≤ 12 →
          polarJ S₀ (i + 1) / ctx.D ≤ ((jNat : ℝ) - (evalCand c twoD jNat rem k : ℝ)) /
            (polarScale : ℝ) := by
        intro k hk1' hk12'
        have hdrop := polarE_lower_bound ctx S₀ i k
        have hdrop_norm :
            A_coeff b k * (1 - polarQ ctx S₀ i / (b * ctx.D) -
              (stateDelta S₀ / ctx.D + polarJ S₀ i / ctx.D) / (2 * b)) -
              stateDelta S₀ / ctx.D + polarJ S₀ i / ctx.D ≤
            (1 + Z_coeff b k) * (polarE S₀ i / ctx.D) := by
          have hdiv := div_le_div_of_nonneg_right hdrop (le_of_lt hDpos)
          have hl : (A_coeff b k * (ctx.D - (polarQ ctx S₀ i + (stateDelta S₀ + polarJ S₀ i) / 2) / b) -
              stateDelta S₀ + polarJ S₀ i) / ctx.D =
              A_coeff b k * (1 - polarQ ctx S₀ i / (b * ctx.D) -
                (stateDelta S₀ / ctx.D + polarJ S₀ i / ctx.D) / (2 * b)) -
                stateDelta S₀ / ctx.D + polarJ S₀ i / ctx.D := by
            field_simp [ne_of_gt hbpos, ne_of_gt hDpos]; ring
          have hr : ((1 + Z_coeff b k) * polarE S₀ i) / ctx.D =
              (1 + Z_coeff b k) * (polarE S₀ i / ctx.D) := by ring
          linarith only [hdiv, hl, hr]
        exact polarEvalCand_sound ctx.hb hz_le (hc_sound k hk1' hk12') hk1'
          hDelta_norm hJ_nn hE_nn hJ_succ hJi hQi hrem_sound hdrop_norm
      have hd0 := heval kCur hk1 hk12
      have h1_inv :
          1 ≤ (polarBestUp c twoD jNat rem (evalCand c twoD jNat rem kCur) kCur).2 ∧
          (polarBestUp c twoD jNat rem (evalCand c twoD jNat rem kCur) kCur).2 ≤ 12 ∧
          polarJ S₀ (i + 1) / ctx.D ≤
            ((jNat : ℝ) - ((polarBestUp c twoD jNat rem (evalCand c twoD jNat rem kCur) kCur).1 : ℝ)) /
              (polarScale : ℝ) := by
        unfold polarBestUp
        by_cases hlt : kCur < 12
        · simp only [hlt, ↓reduceIte]
          by_cases hdp : evalCand c twoD jNat rem kCur < evalCand c twoD jNat rem (kCur + 1)
          · simp only [hdp, ↓reduceIte]
            exact ⟨by omega, by omega, heval (kCur + 1) (by omega) (by omega)⟩
          · simp only [hdp, ↓reduceIte]
            exact ⟨hk1, hk12, hd0⟩
        · simp only [hlt, ↓reduceIte]
          exact ⟨hk1, hk12, hd0⟩
      generalize polarBestUp c twoD jNat rem (evalCand c twoD jNat rem kCur) kCur = p1 at h1_inv ⊢
      rcases p1 with ⟨drop1, k1⟩
      obtain ⟨hp1_1, hp1_12, hp1_J⟩ := h1_inv
      have h2_inv :
          1 ≤ (polarBestDown c twoD jNat rem drop1 k1).2 ∧
          (polarBestDown c twoD jNat rem drop1 k1).2 ≤ 12 ∧
          polarJ S₀ (i + 1) / ctx.D ≤
            ((jNat : ℝ) - ((polarBestDown c twoD jNat rem drop1 k1).1 : ℝ)) /
              (polarScale : ℝ) := by
        unfold polarBestDown
        by_cases hgt : 1 < k1
        · simp only [hgt, ↓reduceIte]
          by_cases hdm : drop1 < evalCand c twoD jNat rem (k1 - 1)
          · simp only [hdm, ↓reduceIte]
            exact ⟨by omega, by omega, heval (k1 - 1) (by omega) (by omega)⟩
          · simp only [hdm, ↓reduceIte]
            exact ⟨hp1_1, hp1_12, hp1_J⟩
        · simp only [hgt, ↓reduceIte]
          exact ⟨hp1_1, hp1_12, hp1_J⟩
      generalize polarBestDown c twoD jNat rem drop1 k1 = p2 at h2_inv ⊢
      rcases p2 with ⟨drop, kNext⟩
      obtain ⟨hp2_1, hp2_12, hp2_J⟩ := h2_inv
      have hJ1_nn : 0 ≤ polarJ S₀ (i + 1) / ctx.D :=
        div_nonneg (polarJ_nonneg S₀ (i + 1)) (le_of_lt hDpos)
      by_cases hdrop_gt : jNat < drop
      · simp only [hdrop_gt, ↓reduceIte]
        have hlt_r : (jNat : ℝ) < (drop : ℝ) := Nat.cast_lt.mpr hdrop_gt
        have hneg : ((jNat : ℝ) - (drop : ℝ)) / (polarScale : ℝ) < 0 :=
          div_neg_of_neg_of_pos (by linarith only [hlt_r]) hS_pos
        linarith only [hJ1_nn, hp2_J, hneg]
      · simp only [hdrop_gt, ↓reduceIte]
        have hdrop_le : drop ≤ jNat := by omega
        have hJ_next : polarJ S₀ (i + 1) / ctx.D ≤ ((jNat - drop : ℕ) : ℝ) / (polarScale : ℝ) := by
          rw [Nat.cast_sub hdrop_le]; exact hp2_J
        have hQ_next : polarQ ctx S₀ (i + 1) / (b * ctx.D) ≤
            ((qNat + ceilDivNat ((twoD + (jNat - drop)) * bDen) (2 * bNum) : ℕ) : ℝ) /
              (polarScale : ℝ) := by
          have hqstep := polarQ_succ_le ctx S₀ i
          have hqnorm : polarQ ctx S₀ (i + 1) / (b * ctx.D) ≤
              polarQ ctx S₀ i / (b * ctx.D) +
                ((stateDelta S₀ / ctx.D + polarJ S₀ (i + 1) / ctx.D) / 2) * (1 / b) := by
            have hdiv := div_le_div_of_nonneg_right hqstep (le_of_lt (mul_pos hbpos hDpos))
            have hr : (polarQ ctx S₀ i + (stateDelta S₀ + polarJ S₀ (i + 1)) / 2) / (b * ctx.D) =
                polarQ ctx S₀ i / (b * ctx.D) +
                  ((stateDelta S₀ / ctx.D + polarJ S₀ (i + 1) / ctx.D) / 2) * (1 / b) := by
              field_simp [ne_of_gt hbpos, ne_of_gt hDpos]
            linarith only [hdiv, hr]
          have hpad2 : (((twoD : ℝ) / (polarScale : ℝ) +
              ((jNat - drop : ℕ) : ℝ) / (polarScale : ℝ)) / 2) *
              ((bDen : ℝ) / (bNum : ℝ)) ≤
              (ceilDivNat ((twoD + (jNat - drop)) * bDen) (2 * bNum) : ℝ) / (polarScale : ℝ) := by
            have hc := ceilDivNat_sound (a := (twoD + (jNat - drop)) * bDen) (b := 2 * bNum)
              (by omega)
            have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hS_pos)
            have hl : (((twoD + (jNat - drop)) * bDen : ℕ) : ℝ) / ((2 * bNum : ℕ) : ℝ) /
                (polarScale : ℝ) =
                (((twoD : ℝ) / (polarScale : ℝ) + ((jNat - drop : ℕ) : ℝ) / (polarScale : ℝ)) / 2) *
                  ((bDen : ℝ) / (bNum : ℝ)) := by
              push_cast; field_simp [ne_of_gt hbNum_r, ne_of_gt hS_pos]
            linarith only [hdiv, hl]
          have h1 : ((stateDelta S₀ / ctx.D + polarJ S₀ (i + 1) / ctx.D) / 2) * (1 / b) ≤
              (((twoD : ℝ) / (polarScale : ℝ) + ((jNat - drop : ℕ) : ℝ) / (polarScale : ℝ)) / 2) *
                ((bDen : ℝ) / (bNum : ℝ)) := by
            have ha := mul_le_mul_of_nonneg_right
              (by linarith only [hDelta_norm, hJ_next] :
                (stateDelta S₀ / ctx.D + polarJ S₀ (i + 1) / ctx.D) / 2 ≤
                  ((twoD : ℝ) / (polarScale : ℝ) + ((jNat - drop : ℕ) : ℝ) / (polarScale : ℝ)) / 2)
              (by positivity : (0 : ℝ) ≤ 1 / b)
            have hb' := mul_le_mul_of_nonneg_left hz_le
              (by positivity : (0 : ℝ) ≤ ((twoD : ℝ) / (polarScale : ℝ) +
                ((jNat - drop : ℕ) : ℝ) / (polarScale : ℝ)) / 2)
            exact ha.trans hb'
          rw [Nat.cast_add, add_div]
          linarith only [hqnorm, hQi, h1, hpad2]
        exact ⟨hp2_1, hp2_12, hJ_next, hQ_next⟩

/-- Soundness of the exact outward-rounded integer polarization checker `polarCheck`. -/
theorem shear_polarization_interval_contradiction
    {G : Type*} [AddCommGroup G] [Fintype G]
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G)
    {bNum bDen tNum tDen logSteps : ℕ}
    (hbDen : 0 < bDen) (htDen : 0 < tDen)
    (hb_le : (bNum : ℝ) / (bDen : ℝ) ≤ b)
    (ht_le : (shannonH (initialShearA ctx m) - ctx.h) / (b * ctx.D) ≤ (tNum : ℝ) / (tDen : ℝ))
    (hcheck : polarCheck bNum bDen tNum tDen logSteps = true) :
    False := by
  unfold polarCheck at hcheck
  have hblt : bDen < bNum := by
    by_contra hle
    have hcond : (bDen == 0 || tDen == 0 || bNum ≤ bDen) = true := by
      have : decide (bNum ≤ bDen) = true := decide_eq_true (by omega)
      simp [this]
    simp [hcond] at hcheck
  have hcond_false : (bDen == 0 || tDen == 0 || bNum ≤ bDen) = false := by
    have h1 : (bDen == 0) = false := beq_false_of_ne (by omega)
    have h2 : (tDen == 0) = false := beq_false_of_ne (by omega)
    have h3 : decide (bNum ≤ bDen) = false := decide_eq_false (by omega)
    simp [h1, h2, h3]
  simp only [hcond_false, Bool.false_eq_true, ↓reduceIte] at hcheck
  set tHi := ceilDivNat (polarScale * tNum) tDen
  have hnot_ge : ¬ (polarScale ≤ tHi) := by
    intro hge
    simp [hge] at hcheck
  simp only [hnot_ge, ↓reduceIte] at hcheck
  set twoD := 2 * (polarScale + tHi)
  have hc_sound : ∀ k, 1 ≤ k → k ≤ 12 →
      ((getCoeff (mkPolarCoeffs bNum bDen) k).1 : ℝ) / (polarScale : ℝ) ≤ A_coeff b k ∧
      ((getCoeff (mkPolarCoeffs bNum bDen) k).2 : ℝ) = (2 : ℝ) ^ (k + 1) - 1 :=
    fun k hk1 hk12 => getCoeff_sound hbDen hblt hb_le hk1 hk12
  generalize mkPolarCoeffs bNum bDen = c at hcheck hc_sound
  set S₀ := initialShearState ctx hm hG
  have hS_pos : (0 : ℝ) < (polarScale : ℝ) := by unfold polarScale; norm_num
  have hbNum : 0 < bNum := by omega
  have hbNum_r : (0 : ℝ) < (bNum : ℝ) := Nat.cast_pos.mpr hbNum
  have hbDen_r : (0 : ℝ) < (bDen : ℝ) := Nat.cast_pos.mpr hbDen
  have hbpos := ctx.b_pos
  have hDpos := ctx.D_pos
  have hz_le : 1 / b ≤ (bDen : ℝ) / (bNum : ℝ) := by
    rw [div_le_div_iff₀ hbpos hbNum_r]
    have := (div_le_iff₀ hbDen_r).mp hb_le
    linarith only [this]
  have ht_hi : (shannonH (initialShearA ctx m) - ctx.h) / (b * ctx.D) ≤
      (tHi : ℝ) / (polarScale : ℝ) := by
    have hceil := ceilDivNat_sound (a := polarScale * tNum) htDen
    have ht_eq : (tNum : ℝ) / (tDen : ℝ) = ((polarScale * tNum : ℕ) : ℝ) / (tDen : ℝ) /
        (polarScale : ℝ) := by
      push_cast; field_simp [ne_of_gt hS_pos]
    exact ht_le.trans (by rw [ht_eq]; exact div_le_div_of_nonneg_right hceil (le_of_lt hS_pos))
  have htwoD : (twoD : ℝ) / (polarScale : ℝ) = 2 + 2 * ((tHi : ℝ) / (polarScale : ℝ)) := by
    dsimp only [twoD]; push_cast; field_simp [ne_of_gt hS_pos]
  have hDelta_norm : stateDelta S₀ / ctx.D ≤ (twoD : ℝ) / (polarScale : ℝ) := by
    rw [stateDelta_initial]
    have h1 := initialShearPair_delta_le ctx hm
    have hdiv : (shannonH ((initialShearPair ctx m).convAdd (initialShearPair ctx m)) -
        shannonH (initialShearPair ctx m)) / ctx.D ≤
        2 + 2 * ((shannonH (initialShearA ctx m) - ctx.h) / (b * ctx.D)) := by
      rw [div_le_iff₀ hDpos]
      have hr : (2 + 2 * ((shannonH (initialShearA ctx m) - ctx.h) / (b * ctx.D))) * ctx.D =
          2 * ctx.D + 2 * (shannonH (initialShearA ctx m) - ctx.h) / b := by
        field_simp [ne_of_gt hbpos, ne_of_gt hDpos]
      linarith only [h1, hr]
    linarith only [hdiv, ht_hi, htwoD]
  have hJ0 : polarJ S₀ 0 / ctx.D ≤ (twoD : ℝ) / (polarScale : ℝ) := by
    change stateJ S₀ / ctx.D ≤ _
    rw [stateJ_initial]
    have h1 := initialShearPair_mutInfo_le ctx hm hG
    have hdiv : mutInfo (initialShearPair ctx m) / ctx.D ≤
        2 + 2 * ((shannonH (initialShearA ctx m) - ctx.h) / (b * ctx.D)) := by
      rw [div_le_iff₀ hDpos]
      have hr : (2 + 2 * ((shannonH (initialShearA ctx m) - ctx.h) / (b * ctx.D))) * ctx.D =
          2 * ctx.D + 2 * (shannonH (initialShearA ctx m) - ctx.h) / b := by
        field_simp [ne_of_gt hbpos, ne_of_gt hDpos]
      linarith only [h1, hr]
    linarith only [hdiv, ht_hi, htwoD]
  have hQ0 : polarQ ctx S₀ 0 / (b * ctx.D) ≤ (tHi : ℝ) / (polarScale : ℝ) := by
    change stateQ ctx S₀ / (b * ctx.D) ≤ _
    have h1 := div_le_div_of_nonneg_right (stateQ_initial_le ctx hm hG)
      (le_of_lt (mul_pos hbpos hDpos))
    exact h1.trans ht_hi
  have hrun_sound : ∀ (d i jNat qNat kCur : ℕ),
      1 ≤ kCur → kCur ≤ 12 →
      polarJ S₀ i / ctx.D ≤ (jNat : ℝ) / (polarScale : ℝ) →
      polarQ ctx S₀ i / (b * ctx.D) ≤ (qNat : ℝ) / (polarScale : ℝ) →
      match polarRunPow bNum bDen (2 * bNum) twoD (3 * bNum + bDen) (polarScale * bNum) c
        d (.cont jNat qNat kCur) with
      | .closed => False
      | .failed => True
      | .cont j' q' k' =>
        ∃ i' : ℕ, 1 ≤ k' ∧ k' ≤ 12 ∧
          polarJ S₀ i' / ctx.D ≤ (j' : ℝ) / (polarScale : ℝ) ∧
          polarQ ctx S₀ i' / (b * ctx.D) ≤ (q' : ℝ) / (polarScale : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro i jNat qNat kCur hk1 hk12 hJi hQi
      unfold polarRunPow
      have h := polarStepOne_sound ctx S₀ hbNum hz_le hc_sound hDelta_norm
        i jNat qNat kCur hk1 hk12 hJi hQi
      cases hres : polarStepOne bNum bDen (2 * bNum) twoD (3 * bNum + bDen)
        (polarScale * bNum) c jNat qNat kCur with
      | closed => rw [hres] at h; exact h
      | failed => trivial
      | cont j' q' k' => rw [hres] at h; exact ⟨i + 1, h⟩
    | succ d ih =>
      intro i jNat qNat kCur hk1 hk12 hJi hQi
      unfold polarRunPow
      have h1 := ih i jNat qNat kCur hk1 hk12 hJi hQi
      cases hres1 : polarRunPow bNum bDen (2 * bNum) twoD (3 * bNum + bDen)
        (polarScale * bNum) c d (.cont jNat qNat kCur) with
      | closed => rw [hres1] at h1; exact h1
      | failed => trivial
      | cont j1 q1 k1 =>
        rw [hres1] at h1
        obtain ⟨i1, hk1', hk12', hJi1, hQi1⟩ := h1
        exact ih i1 j1 q1 k1 hk1' hk12' hJi1 hQi1
  have hfinal := hrun_sound logSteps 0 twoD tHi 1 (le_refl 1) (by omega) hJ0 hQ0
  cases hres : polarRunPow bNum bDen (2 * bNum) twoD (3 * bNum + bDen) (polarScale * bNum) c
    logSteps (.cont twoD tHi 1) with
  | closed => rw [hres] at hfinal; exact hfinal
  | failed => rw [hres] at hcheck; simp at hcheck
  | cont _ _ _ => rw [hres] at hcheck; simp at hcheck

/-! ### Proposition 4.2: Affine Torsion Bounds (`48L, 16L+120, 12L+300, 10L+1500`) and Eventual `6L` -/

lemma thetaBound_mono_le {a c l L : ℕ} (ha : 4 ≤ a)
    (hdet : 34 * (8 * c) ≤ 34 * 25 + 17 * 8 * (a - 3))
    (_hl : 3 ≤ l) (hlL : l ≤ L) (hden_l : 25 < 8 * ((a - 3) * l + c)) :
    thetaBound L ((a * L + c : ℕ) : ℝ) ≤
      ((34 * l + 17 : ℕ) : ℝ) / ((8 * ((a - 3) * l + c) - 25 : ℕ) : ℝ) := by
  unfold thetaBound
  have hden_L : 25 < 8 * ((a - 3) * L + c) := by
    have : (a - 3) * l ≤ (a - 3) * L := Nat.mul_le_mul_left _ hlL
    omega
  have hDl_eq : ((8 * ((a - 3) * l + c) - 25 : ℕ) : ℝ) =
      8 * (((a - 3 : ℕ) : ℝ) * (l : ℝ) + (c : ℝ)) - 25 := by
    rw [Nat.cast_sub (le_of_lt hden_l)]; push_cast; ring
  have hDL_eq : 8 * (((a * L + c : ℕ) : ℝ) - 3 * (L : ℝ)) - 25 =
      8 * (((a - 3 : ℕ) : ℝ) * (L : ℝ) + (c : ℝ)) - 25 := by
    have ha3 : ((a - 3 : ℕ) : ℝ) = (a : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [ha3]; push_cast; ring
  have hDl_pos : 0 < ((8 * ((a - 3) * l + c) - 25 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hDL_pos : 0 < 8 * (((a * L + c : ℕ) : ℝ) - 3 * (L : ℝ)) - 25 := by
    rw [hDL_eq]
    have : (25 : ℝ) < ((8 * ((a - 3) * L + c) : ℕ) : ℝ) := Nat.cast_lt.mpr hden_L
    push_cast at this; linarith
  rw [div_le_div_iff₀ hDL_pos hDl_pos, hDl_eq, hDL_eq]
  have hdet_r : 34 * (8 * (c : ℝ) - 25) - 17 * 8 * ((a - 3 : ℕ) : ℝ) ≤ 0 := by
    have : ((34 * (8 * c) : ℕ) : ℝ) ≤ ((34 * 25 + 17 * 8 * (a - 3) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdet
    push_cast at this; linarith
  have hL_ge : (l : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hlL
  have hdiff : ((34 * l + 17 : ℕ) : ℝ) * (8 * (((a - 3 : ℕ) : ℝ) * (L : ℝ) + (c : ℝ)) - 25) -
      (34 * (L : ℝ) + 17) * (8 * (((a - 3 : ℕ) : ℝ) * (l : ℝ) + (c : ℝ)) - 25) =
      -((L : ℝ) - (l : ℝ)) * (34 * (8 * (c : ℝ) - 25) - 17 * 8 * ((a - 3 : ℕ) : ℝ)) := by
    push_cast; ring
  have hnn : 0 ≤ -((L : ℝ) - (l : ℝ)) * (34 * (8 * (c : ℝ) - 25) - 17 * 8 * ((a - 3 : ℕ) : ℝ)) := by
    nlinarith
  linarith

lemma thetaBound_mono_ge_fin {a c L r : ℕ} (ha : 4 ≤ a)
    (hdet : 34 * 25 + 17 * 8 * (a - 3) ≤ 34 * (8 * c))
    (hLr : L ≤ r) (hden_L : 25 < 8 * ((a - 3) * L + c)) :
    thetaBound L ((a * L + c : ℕ) : ℝ) ≤
      ((34 * r + 17 : ℕ) : ℝ) / ((8 * ((a - 3) * r + c) - 25 : ℕ) : ℝ) := by
  unfold thetaBound
  have hden_r : 25 < 8 * ((a - 3) * r + c) := by
    have : (a - 3) * L ≤ (a - 3) * r := Nat.mul_le_mul_left _ hLr
    omega
  have hDr_eq : ((8 * ((a - 3) * r + c) - 25 : ℕ) : ℝ) =
      8 * (((a - 3 : ℕ) : ℝ) * (r : ℝ) + (c : ℝ)) - 25 := by
    rw [Nat.cast_sub (le_of_lt hden_r)]; push_cast; ring
  have hDL_eq : 8 * (((a * L + c : ℕ) : ℝ) - 3 * (L : ℝ)) - 25 =
      8 * (((a - 3 : ℕ) : ℝ) * (L : ℝ) + (c : ℝ)) - 25 := by
    have ha3 : ((a - 3 : ℕ) : ℝ) = (a : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [ha3]; push_cast; ring
  have hDr_pos : 0 < ((8 * ((a - 3) * r + c) - 25 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hDL_pos : 0 < 8 * (((a * L + c : ℕ) : ℝ) - 3 * (L : ℝ)) - 25 := by
    rw [hDL_eq]
    have : (25 : ℝ) < ((8 * ((a - 3) * L + c) : ℕ) : ℝ) := Nat.cast_lt.mpr hden_L
    push_cast at this; linarith
  rw [div_le_div_iff₀ hDL_pos hDr_pos, hDr_eq, hDL_eq]
  have hdet_r : 0 ≤ 34 * (8 * (c : ℝ) - 25) - 17 * 8 * ((a - 3 : ℕ) : ℝ) := by
    have : ((34 * 25 + 17 * 8 * (a - 3) : ℕ) : ℝ) ≤ ((34 * (8 * c) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdet
    push_cast at this; linarith
  have hLr_r : (L : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hLr
  have hdiff : ((34 * r + 17 : ℕ) : ℝ) * (8 * (((a - 3 : ℕ) : ℝ) * (L : ℝ) + (c : ℝ)) - 25) -
      (34 * (L : ℝ) + 17) * (8 * (((a - 3 : ℕ) : ℝ) * (r : ℝ) + (c : ℝ)) - 25) =
      ((r : ℝ) - (L : ℝ)) * (34 * (8 * (c : ℝ) - 25) - 17 * 8 * ((a - 3 : ℕ) : ℝ)) := by
    push_cast; ring
  nlinarith

lemma thetaBound_mono_ge_tail {a c L : ℕ} (ha : 4 ≤ a)
    (hdet : 34 * 25 + 17 * 8 * (a - 3) ≤ 34 * (8 * c))
    (hden_L : 25 < 8 * ((a - 3) * L + c)) :
    thetaBound L ((a * L + c : ℕ) : ℝ) ≤
      (17 : ℝ) / ((4 * (a - 3) : ℕ) : ℝ) := by
  unfold thetaBound
  have hDL_eq : 8 * (((a * L + c : ℕ) : ℝ) - 3 * (L : ℝ)) - 25 =
      8 * (((a - 3 : ℕ) : ℝ) * (L : ℝ) + (c : ℝ)) - 25 := by
    have ha3 : ((a - 3 : ℕ) : ℝ) = (a : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [ha3]; push_cast; ring
  have hDL_pos : 0 < 8 * (((a * L + c : ℕ) : ℝ) - 3 * (L : ℝ)) - 25 := by
    rw [hDL_eq]
    have : (25 : ℝ) < ((8 * ((a - 3) * L + c) : ℕ) : ℝ) := Nat.cast_lt.mpr hden_L
    push_cast at this; linarith
  have h4a_pos : (0 : ℝ) < ((4 * (a - 3) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hDL_pos h4a_pos, hDL_eq]
  have hdet_r : 0 ≤ 34 * (8 * (c : ℝ) - 25) - 17 * 8 * ((a - 3 : ℕ) : ℝ) := by
    have : ((34 * 25 + 17 * 8 * (a - 3) : ℕ) : ℝ) ≤ ((34 * (8 * c) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdet
    push_cast at this; linarith
  have hdiff : (17 : ℝ) * (8 * (((a - 3 : ℕ) : ℝ) * (L : ℝ) + (c : ℝ)) - 25) -
      (34 * (L : ℝ) + 17) * ((4 * (a - 3) : ℕ) : ℝ) =
      (34 * (8 * (c : ℝ) - 25) - 17 * 8 * ((a - 3 : ℕ) : ℝ)) / 2 := by
    push_cast; ring
  linarith

def checkFamily (a c : ℕ) (starts : List ℕ) (logSteps : ℕ) : Bool :=
  let rec go : List ℕ → Bool
    | [] => true
    | [l] =>
      let bNum := a * l + c
      if 34 * (8 * c) ≤ 34 * 25 + 17 * 8 * (a - 3) then
        polarCheck bNum 1 (34 * l + 17) (8 * ((a - 3) * l + c) - 25) logSteps
      else
        polarCheck bNum 1 17 (4 * (a - 3)) logSteps
    | l :: r :: rest =>
      let bNum := a * l + c
      let m := if 34 * (8 * c) ≤ 34 * 25 + 17 * 8 * (a - 3) then l else r - 1
      polarCheck bNum 1 (34 * m + 17) (8 * ((a - 3) * m + c) - 25) logSteps &&
        go (r :: rest)
  go starts

def checkFinIntervals (a c : ℕ) (starts : List ℕ) (logSteps : ℕ) : Bool :=
  let rec go : List ℕ → Bool
    | [] => true
    | [_] => true
    | l :: r :: rest =>
      let bNum := a * l + c
      let m := if 34 * (8 * c) ≤ 34 * 25 + 17 * 8 * (a - 3) then l else r - 1
      polarCheck bNum 1 (34 * m + 17) (8 * ((a - 3) * m + c) - 25) logSteps &&
        go (r :: rest)
  go starts

/-- Soundness of `checkFamily`: if `checkFamily a c starts logSteps = true` and `l <= L`
    for `starts = l :: rest`, then no `ExtremalCtx F (a * L + c)` exists. -/
lemma no_extremalCtx_of_checkFamily
    {G : Type*} [AddCommGroup G] [Fintype G]
    {a c logSteps m : ℕ} (ha : 4 ≤ a) (hm : 5 ≤ m) (hG : IsTorsion m G)
    (h27 : 27 ≤ a * 3 + c) (hden3 : 25 < 8 * ((a - 3) * 3 + c))
    {F : AdmissiblePenalty G}
    (ctx : ExtremalCtx F (((a * logCeil m + c : ℕ) : ℝ))) :
    ∀ (starts : List ℕ) (l : ℕ), starts.head? = some l →
      starts.Pairwise (· < ·) →
      3 ≤ l → l ≤ logCeil m →
      checkFamily a c starts logSteps = true → False := by
  intro starts
  induction starts with
  | nil => intro l h; simp at h
  | cons s rest ih =>
    intro l hhead hpw hl3 hlL hchk
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    set L := logCeil m
    have hm2 : 2 ≤ m := by omega
    have hb27 : (27 : ℝ) ≤ ((a * L + c : ℕ) : ℝ) := by
      have : 27 ≤ a * L + c := by
        have : a * 3 ≤ a * L := Nat.mul_le_mul_left a (by omega)
        omega
      exact_mod_cast this
    have hden_L_nat : 25 < 8 * ((a - 3) * L + c) := by
      have : (a - 3) * 3 ≤ (a - 3) * L := Nat.mul_le_mul_left _ (by omega)
      omega
    have hden_L : (25 : ℝ) < 8 * (((a * L + c : ℕ) : ℝ) - 3 * (L : ℝ)) := by
      have ha3 : ((a - 3 : ℕ) : ℝ) = (a : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
      have h1 : (25 : ℝ) < ((8 * ((a - 3) * L + c) : ℕ) : ℝ) := Nat.cast_lt.mpr hden_L_nat
      push_cast at h1 ⊢; rw [ha3] at h1; linarith
    have htheta := initialShearA_thetaBound ctx hm2 hb27 hden_L
    have hb_le : ((a * s + c : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ ((a * L + c : ℕ) : ℝ) := by
      simp only [Nat.cast_one, div_one]
      exact_mod_cast (show a * s + c ≤ a * L + c by
        have := Nat.mul_le_mul_left a hlL; omega)
    cases rest with
    | nil =>
      unfold checkFamily checkFamily.go at hchk
      by_cases hdet : 34 * (8 * c) ≤ 34 * 25 + 17 * 8 * (a - 3)
      · simp only [hdet, ↓reduceIte] at hchk
        have hden_s : 25 < 8 * ((a - 3) * s + c) := by
          have := Nat.mul_le_mul_left (a - 3) hl3; omega
        have ht_le := htheta.trans (thetaBound_mono_le ha hdet hl3 hlL hden_s)
        exact shear_polarization_interval_contradiction ctx hm2 hG
          (by omega) (by omega) hb_le ht_le hchk
      · simp only [hdet, ↓reduceIte] at hchk
        have ht_le := htheta.trans (thetaBound_mono_ge_tail ha (by omega) hden_L_nat)
        exact shear_polarization_interval_contradiction ctx hm2 hG
          (by omega) (by omega) hb_le ht_le hchk
    | cons r rest' =>
      rw [List.pairwise_cons] at hpw
      have hsr : s < r := hpw.1 r List.mem_cons_self
      unfold checkFamily checkFamily.go at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hLr : L < r
      · by_cases hdet : 34 * (8 * c) ≤ 34 * 25 + 17 * 8 * (a - 3)
        · simp only [hdet, ↓reduceIte] at hchk
          have hden_s : 25 < 8 * ((a - 3) * s + c) := by
            have := Nat.mul_le_mul_left (a - 3) hl3; omega
          have ht_le := htheta.trans (thetaBound_mono_le ha hdet hl3 hlL hden_s)
          exact shear_polarization_interval_contradiction ctx hm2 hG
            (by omega) (by omega) hb_le ht_le hchk.1
        · simp only [hdet, ↓reduceIte] at hchk
          have hL_le : L ≤ r - 1 := by omega
          have hden_r : 25 < 8 * ((a - 3) * (r - 1) + c) := by
            have := Nat.mul_le_mul_left (a - 3) hL_le; omega
          have ht_le := htheta.trans (thetaBound_mono_ge_fin ha (by omega) hL_le hden_L_nat)
          exact shear_polarization_interval_contradiction ctx hm2 hG
            (by omega) (by omega) hb_le ht_le hchk.1
      · have hrL : r ≤ L := by omega
        have hr3 : 3 ≤ r := by omega
        exact ih r rfl hpw.2 hr3 hrL hchk.2

/-- Soundness of `checkFinIntervals` on `[s, last)`. -/
lemma no_extremalCtx_of_checkFinIntervals
    {G : Type*} [AddCommGroup G] [Fintype G]
    {a c logSteps m : ℕ} (ha : 4 ≤ a) (hm : 5 ≤ m) (hG : IsTorsion m G)
    (h27 : 27 ≤ a * 3 + c) (hden3 : 25 < 8 * ((a - 3) * 3 + c))
    {F : AdmissiblePenalty G}
    (ctx : ExtremalCtx F (((a * logCeil m + c : ℕ) : ℝ))) :
    ∀ (starts : List ℕ) (l u : ℕ),
      starts.head? = some l → starts.getLast? = some u →
      starts.Pairwise (· < ·) →
      3 ≤ l → l ≤ logCeil m → logCeil m < u →
      checkFinIntervals a c starts logSteps = true → False := by
  intro starts
  induction starts with
  | nil => intro l u h; simp at h
  | cons s rest ih =>
    intro l u hhead hlast hpw hl3 hlL hLu hchk
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    set L := logCeil m
    have hm2 : 2 ≤ m := by omega
    have hb27 : (27 : ℝ) ≤ ((a * L + c : ℕ) : ℝ) := by
      have : 27 ≤ a * L + c := by
        have := Nat.mul_le_mul_left a (show 3 ≤ L by omega); omega
      exact_mod_cast this
    have hden_L_nat : 25 < 8 * ((a - 3) * L + c) := by
      have := Nat.mul_le_mul_left (a - 3) (show 3 ≤ L by omega); omega
    have hden_L : (25 : ℝ) < 8 * (((a * L + c : ℕ) : ℝ) - 3 * (L : ℝ)) := by
      have ha3 : ((a - 3 : ℕ) : ℝ) = (a : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
      have h1 : (25 : ℝ) < ((8 * ((a - 3) * L + c) : ℕ) : ℝ) := Nat.cast_lt.mpr hden_L_nat
      push_cast at h1 ⊢; rw [ha3] at h1; linarith
    have htheta := initialShearA_thetaBound ctx hm2 hb27 hden_L
    have hb_le : ((a * s + c : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ ((a * L + c : ℕ) : ℝ) := by
      simp only [Nat.cast_one, div_one]
      exact_mod_cast (show a * s + c ≤ a * L + c by
        have := Nat.mul_le_mul_left a hlL; omega)
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      omega
    | cons r rest' =>
      rw [List.pairwise_cons] at hpw
      have hsr : s < r := hpw.1 r (List.mem_cons_self)
      unfold checkFinIntervals checkFinIntervals.go at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hLr : L < r
      · by_cases hdet : 34 * (8 * c) ≤ 34 * 25 + 17 * 8 * (a - 3)
        · simp only [hdet, ↓reduceIte] at hchk
          have hden_s : 25 < 8 * ((a - 3) * s + c) := by
            have := Nat.mul_le_mul_left (a - 3) hl3; omega
          have ht_le := htheta.trans (thetaBound_mono_le ha hdet hl3 hlL hden_s)
          exact shear_polarization_interval_contradiction ctx hm2 hG
            (by omega) (by omega) hb_le ht_le hchk.1
        · simp only [hdet, ↓reduceIte] at hchk
          have hL_le : L ≤ r - 1 := by omega
          have hden_r : 25 < 8 * ((a - 3) * (r - 1) + c) := by
            have := Nat.mul_le_mul_left (a - 3) hL_le; omega
          have ht_le := htheta.trans (thetaBound_mono_ge_fin ha (by omega) hL_le hden_L_nat)
          exact shear_polarization_interval_contradiction ctx hm2 hG
            (by omega) (by omega) hb_le ht_le hchk.1
      · have hrL : r ≤ L := by omega
        have hr3 : 3 ≤ r := by omega
        have hlast' : (r :: rest').getLast? = some u := by
          simpa using hlast
        exact ih r u rfl hlast' hpw.2 hr3 hrL hLu hchk.2

-- Kernel-verified polarization certificates for all 4 affine families (pure kernel decide)
theorem polar_check_48L : checkFamily 48 0 [3] 6 = true := by decide

theorem polar_check_16L_120 :
    checkFamily 16 120 [3, 6, 9, 12, 16, 22, 35, 108] 8 = true := by decide

theorem polar_check_12L_300 :
    checkFamily 12 300 [3, 15, 42, 69, 97, 130, 177, 269, 679] 10 = true := by decide

theorem polar_check_10L_1500_part1 :
    checkFinIntervals 10 1500 [3, 15, 75, 375, 800, 1238] 11 = true := by decide

theorem polar_check_10L_1500_part2 :
    checkFinIntervals 10 1500 [1238, 1722, 2352] 11 = true := by decide

theorem polar_check_10L_1500_part3 :
    polarCheck (10 * 2352 + 1500) 1 (34 * 3432 + 17) (8 * (7 * 3432 + 1500) - 25) 12 = true := by
  decide

theorem polar_check_10L_1500_part4 :
    checkFamily 10 1500 [3433, 5000, 7000, 10000] 11 = true := by decide

/-- Proposition 4.2(i): pair cap `48 L` for all `m >= 5`. -/
theorem pairCap_48L {m : ℕ} (hm : 5 ≤ m) : IsPairCap m (48 * (logCeil m : ℝ)) := by
  have hL3 : 3 ≤ logCeil m := logCeil_ge_three_of_ge_five hm
  have hb_eq : (48 * (logCeil m : ℝ)) = ((48 * logCeil m + 0 : ℕ) : ℝ) := by push_cast; ring
  rw [hb_eq]
  refine isPairCap_of_no_extremalCtx (by
    have : 1 < 48 * logCeil m + 0 := by omega
    exact_mod_cast this) (fun G _ _ hG F ctx => ?_)
  exact no_extremalCtx_of_checkFamily (a := 48) (c := 0) (logSteps := 6)
    (by omega) hm hG (by omega) (by omega) ctx [3] 3 rfl (by decide) (le_refl 3) hL3
    polar_check_48L

/-- Proposition 4.2(ii): pair cap `16 L + 120` for all `m >= 5`. -/
theorem pairCap_16L_120 {m : ℕ} (hm : 5 ≤ m) : IsPairCap m (16 * (logCeil m : ℝ) + 120) := by
  have hL3 : 3 ≤ logCeil m := logCeil_ge_three_of_ge_five hm
  have hb_eq : (16 * (logCeil m : ℝ) + 120) = ((16 * logCeil m + 120 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hb_eq]
  refine isPairCap_of_no_extremalCtx (by
    have : 1 < 16 * logCeil m + 120 := by omega
    exact_mod_cast this) (fun G _ _ hG F ctx => ?_)
  exact no_extremalCtx_of_checkFamily (a := 16) (c := 120) (logSteps := 8)
    (by omega) hm hG (by omega) (by omega) ctx [3, 6, 9, 12, 16, 22, 35, 108] 3 rfl
    (by decide) (le_refl 3) hL3 polar_check_16L_120

/-- Proposition 4.2(iii): pair cap `12 L + 300` for all `m >= 5`. -/
theorem pairCap_12L_300 {m : ℕ} (hm : 5 ≤ m) : IsPairCap m (12 * (logCeil m : ℝ) + 300) := by
  have hL3 : 3 ≤ logCeil m := logCeil_ge_three_of_ge_five hm
  have hb_eq : (12 * (logCeil m : ℝ) + 300) = ((12 * logCeil m + 300 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hb_eq]
  refine isPairCap_of_no_extremalCtx (by
    have : 1 < 12 * logCeil m + 300 := by omega
    exact_mod_cast this) (fun G _ _ hG F ctx => ?_)
  exact no_extremalCtx_of_checkFamily (a := 12) (c := 300) (logSteps := 10)
    (by omega) hm hG (by omega) (by omega) ctx [3, 15, 42, 69, 97, 130, 177, 269, 679] 3 rfl
    (by decide) (le_refl 3) hL3 polar_check_12L_300

/-- Proposition 4.2(iv): pair cap `10 L + 1500` for all `m >= 5`. -/
theorem pairCap_10L_1500 {m : ℕ} (hm : 5 ≤ m) : IsPairCap m (10 * (logCeil m : ℝ) + 1500) := by
  have hL3 : 3 ≤ logCeil m := logCeil_ge_three_of_ge_five hm
  have hb_eq : (10 * (logCeil m : ℝ) + 1500) = ((10 * logCeil m + 1500 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hb_eq]
  refine isPairCap_of_no_extremalCtx (by
    have : 1 < 10 * logCeil m + 1500 := by omega
    exact_mod_cast this) (fun G _ _ hG F ctx => ?_)
  set L := logCeil m
  by_cases h1 : L < 1238
  · exact no_extremalCtx_of_checkFinIntervals (a := 10) (c := 1500) (logSteps := 11)
      (by omega) hm hG (by omega) (by omega) ctx [3, 15, 75, 375, 800, 1238] 3 1238
      rfl rfl (by decide) (le_refl 3) hL3 h1 polar_check_10L_1500_part1
  · by_cases h2 : L < 2352
    · exact no_extremalCtx_of_checkFinIntervals (a := 10) (c := 1500) (logSteps := 11)
        (by omega) hm hG (by omega) (by omega) ctx [1238, 1722, 2352] 1238 2352
        rfl rfl (by decide) (by omega) (by omega) h2 polar_check_10L_1500_part2
    · by_cases h3 : L < 3433
      · have hm2 : 2 ≤ m := by omega
        have hb27 : (27 : ℝ) ≤ ((10 * L + 1500 : ℕ) : ℝ) := by
          have : 27 ≤ 10 * L + 1500 := by omega
          exact_mod_cast this
        have hden_L_nat : 25 < 8 * (7 * L + 1500) := by omega
        have hden_L : (25 : ℝ) < 8 * (((10 * L + 1500 : ℕ) : ℝ) - 3 * (L : ℝ)) := by
          have h : (25 : ℝ) < ((8 * (7 * L + 1500) : ℕ) : ℝ) := Nat.cast_lt.mpr hden_L_nat
          push_cast at h ⊢; linarith
        have htheta := initialShearA_thetaBound ctx hm2 hb27 hden_L
        have htb := thetaBound_mono_ge_fin (a := 10) (c := 1500) (L := L) (r := 3432)
          (by omega) (by omega) (by omega) hden_L_nat
        have hb_le : ((10 * 2352 + 1500 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤
            ((10 * L + 1500 : ℕ) : ℝ) := by
          simp only [Nat.cast_one, div_one]
          exact_mod_cast (show 10 * 2352 + 1500 ≤ 10 * L + 1500 by omega)
        exact shear_polarization_interval_contradiction ctx hm2 hG (by omega) (by omega)
          hb_le (htheta.trans htb) polar_check_10L_1500_part3
      · exact no_extremalCtx_of_checkFamily (a := 10) (c := 1500) (logSteps := 11)
          (by omega) hm hG (by omega) (by omega) ctx [3433, 5000, 7000, 10000] 3433 rfl
          (by decide) (by omega) (by omega) polar_check_10L_1500_part4

lemma exists_logCeil_ge (N : ℕ) : ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → N ≤ logCeil m := by
  refine ⟨2 ^ N, fun m hm => ?_⟩
  unfold logCeil
  calc N = Nat.clog 2 (2 ^ N) := (Nat.clog_pow 2 N (by norm_num)).symm
    _ ≤ Nat.clog 2 m := Nat.clog_mono_right 2 hm

/-- Proposition 4.2(v): eventual `6 L` pair cap for all sufficiently large `m`. -/
theorem eventual_six_L :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → IsPairCap m (6 * (logCeil m : ℝ)) := by
  obtain ⟨M₀, hM₀⟩ := exists_logCeil_ge (2 ^ 141)
  refine ⟨max M₀ 2, fun m hm => ?_⟩
  have hL_ge : 2 ^ 141 ≤ logCeil m := hM₀ m (le_trans (le_max_left _ _) hm)
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hL_10k : 10000 ≤ logCeil m := le_trans (by norm_num) hL_ge
  refine isPairCap_of_no_extremalCtx (by
    have hL_r : (10000 : ℝ) ≤ (logCeil m : ℝ) := Nat.cast_le.mpr hL_10k
    linarith) (fun G _ _ hG F ctx => ?_)
  let b : ℝ := 6 * (logCeil m : ℝ)
  have hmask := initialShearA_asymptotic_six_L hm2 hL_10k ctx
  have hbD : 0 < b * ctx.D := mul_pos ctx.b_pos ctx.D_pos
  have ht_le : shannonH (initialShearA ctx m) - ctx.h ≤ (19 / 20 : ℝ) * b * ctx.D := by
    have h1 := le_of_lt ((div_lt_iff₀ hbD).mp hmask)
    linarith [show (19 / 20 : ℝ) * (b * ctx.D) = (19 / 20 : ℝ) * b * ctx.D by ring]
  -- Apply shear_polarization_large_step_contradiction at k = 128, T = 2 ^ 132
  have hb_big : (6 : ℝ) * (2 : ℝ) ^ 141 ≤ b := by
    have h1 : ((2 ^ 141 : ℕ) : ℝ) ≤ (logCeil m : ℝ) := Nat.cast_le.mpr hL_ge
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1
    dsimp only [b]; linarith
  have hA_ge : (127 : ℝ) ≤ A_coeff b 128 := by
    have h1 := A_coeff_ge ctx.hb 128
    have h2 : ((128 * (128 - 1) : ℕ) : ℝ) / (2 * b) ≤ 1 := by
      rw [div_le_one (by linarith [ctx.b_pos])]
      have hpow : (16384 : ℝ) ≤ (2 : ℝ) ^ 141 := by norm_num
      norm_num; linarith
    norm_num at h1 ⊢
    linarith
  have hT_term : 4 * (((2 ^ 132 : ℕ) : ℝ) + 1) / b ≤ 1 / 100 := by
    rw [div_le_iff₀ ctx.b_pos]
    have hpow : (2 : ℝ) ^ 141 = (2 : ℝ) ^ 9 * (2 : ℝ) ^ 132 := by
      rw [← pow_add]
    have hpow132 : (1 : ℝ) ≤ (2 : ℝ) ^ 132 := one_le_pow₀ (by norm_num)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    norm_num at hpow ⊢
    linarith
  have hrhs_lt : 4 + ((2 : ℝ) ^ (128 + 1) - 1) * (4 / ((2 ^ 132 : ℕ) : ℝ)) < 5 := by
    have hpow : ((2 ^ 132 : ℕ) : ℝ) = 8 * (2 : ℝ) ^ 129 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (132 : ℕ) = 3 + 129 by rfl, pow_add]; norm_num
    have hpos129 : (0 : ℝ) < (2 : ℝ) ^ 129 := by positivity
    rw [hpow]
    have : ((2 : ℝ) ^ (128 + 1) - 1) * (4 / (8 * (2 : ℝ) ^ 129)) < 1 / 2 := by
      have heq : ((2 : ℝ) ^ (128 + 1) - 1) * (4 / (8 * (2 : ℝ) ^ 129)) =
          1 / 2 - 1 / (2 * (2 : ℝ) ^ 129) := by
        field_simp [ne_of_gt hpos129]; ring
      rw [heq]
      have : 0 < 1 / (2 * (2 : ℝ) ^ 129) := by positivity
      linarith
    linarith
  have hstrict : A_coeff b 128 * (1 - (19 / 20 : ℝ) - 4 * (((2 ^ 132 : ℕ) : ℝ) + 1) / b) >
      4 + ((2 : ℝ) ^ (128 + 1) - 1) * (4 / ((2 ^ 132 : ℕ) : ℝ)) := by
    have h1 : (1 / 25 : ℝ) ≤ 1 - (19 / 20 : ℝ) - 4 * (((2 ^ 132 : ℕ) : ℝ) + 1) / b := by linarith
    have h2 : (127 : ℝ) * (1 / 25 : ℝ) ≤
        A_coeff b 128 * (1 - (19 / 20 : ℝ) - 4 * (((2 ^ 132 : ℕ) : ℝ) + 1) / b) :=
      mul_le_mul hA_ge h1 (by norm_num) (A_coeff_nonneg ctx.hb 128)
    linarith
  exact shear_polarization_large_step_contradiction ctx hm2 hG
    (t₀ := 19 / 20) (by norm_num) ht_le
    (T := 2 ^ 132) (k := 128) (Nat.one_le_pow _ _ (by norm_num)) (by norm_num) hstrict

end Contradictions

end PFRShear
