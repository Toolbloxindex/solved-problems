module

public import HeningerRainsSloane.PowerSeriesRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.FinCases

/-!
# Binary Reed-Muller Codes, Orthogonality, and Weight-Enumerator Congruence

Formalizes:
1. Hamming weight and integer formal weight enumerator `weightSeries`.
2. Concrete Reed-Muller codes `RM r m` spanned by squarefree monomials of degree at most `r`
   on `Fin m → ZMod 2`, and coordinate-free `reedMuller V r` on any `ZMod 2`-vector space `V`,
   together with their equality `RM r m = reedMuller (Fin m → ZMod 2) r`.
3. Linear independence and basis property of all `2^m` squarefree monomials.
4. Affine and translation invariance of `RM r m` and `reedMuller V r`.
5. Orthogonality `RM (k - 1) m ⊥ RM (m - k) m` (sum over `V` of any Boolean function of
   degree `< m` vanishes in `ZMod 2`).
6. Weighted Burnside fixed-word congruence and the Heninger-Rains-Sloane Reed-Muller
   congruence `W_{RM(r,m)}(X) ≡ (1 + X^{2^{m-r}})^{2^r} (mod 2^{r+1})` for all `0 ≤ r ≤ m`.
-/

@[expose] public section

namespace HeningerRainsSloane

open PowerSeries
open scoped BigOperators

/-! ## Section 1: Hamming Weight and Weight Enumerators -/

/-- Hamming weight of a binary word as the number of nonzero coordinates. -/
noncomputable def hammingWeight {V : Type*} [Fintype V] (c : V → ZMod 2) : ℕ := by
  classical
  exact (Finset.univ.filter fun z => c z ≠ 0).card

theorem hammingWeight_eq_zero_iff {V : Type*} [Fintype V] (c : V → ZMod 2) :
    hammingWeight c = 0 ↔ c = 0 := by
  classical
  simp [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]

theorem hammingWeight_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (c : W → ZMod 2) :
    hammingWeight (fun x => c (e x)) = hammingWeight c := by
  classical
  unfold hammingWeight
  exact Finset.card_equiv e (fun x => by simp)

theorem hammingWeight_translate {V : Type*} [AddGroup V] [Fintype V]
    (a : V) (c : V → ZMod 2) :
    hammingWeight (fun x => c (x + a)) = hammingWeight c :=
  hammingWeight_comp_equiv (Equiv.addRight a) c

/-- The integer formal power series whose `w`-th coefficient counts words of Hamming
weight `w` in `S`. -/
noncomputable def weightSeries {V : Type*} [Fintype V] (S : Set (V → ZMod 2)) :
    PowerSeries ℤ :=
  PowerSeries.mk fun i => Int.ofNat (Nat.card {c : V → ZMod 2 // c ∈ S ∧ hammingWeight c = i})

theorem weightSeries_coeff {V : Type*} [Fintype V] (S : Set (V → ZMod 2)) (w : ℕ) :
    PowerSeries.coeff w (weightSeries S) =
      (Nat.card {c : V → ZMod 2 // c ∈ S ∧ hammingWeight c = w} : ℤ) := by
  unfold weightSeries
  rw [PowerSeries.coeff_mk]
  rfl

theorem weightSeries_constantCoeff {V : Type*} [Fintype V]
    (S : Set (V → ZMod 2)) (h0 : 0 ∈ S) :
    PowerSeries.constantCoeff (weightSeries S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, weightSeries_coeff]
  let e : {c : V → ZMod 2 // c ∈ S ∧ hammingWeight c = 0} ≃ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨0, h0, (hammingWeight_eq_zero_iff _).2 rfl⟩
      left_inv := fun c => Subtype.ext ((hammingWeight_eq_zero_iff _).1 c.property.2).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_punit]
  rfl

theorem weightSeries_congr_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (S : Set (V → ZMod 2)) (T : Set (W → ZMod 2))
    (hST : ∀ c : W → ZMod 2, (fun x => c (e x)) ∈ S ↔ c ∈ T) :
    weightSeries S = weightSeries T := by
  ext w
  rw [weightSeries_coeff, weightSeries_coeff]
  congr 1
  let φ : {c : V → ZMod 2 // c ∈ S ∧ hammingWeight c = w} ≃
      {c : W → ZMod 2 // c ∈ T ∧ hammingWeight c = w} :=
    { toFun := fun c =>
        ⟨fun y => c.val (e.symm y),
          ⟨(hST _).mp (by simpa using c.property.1),
            by rw [hammingWeight_comp_equiv e.symm c.val, c.property.2]⟩⟩
      invFun := fun c =>
        ⟨fun x => c.val (e x),
          ⟨(hST c.val).mpr c.property.1,
            by rw [hammingWeight_comp_equiv e c.val, c.property.2]⟩⟩
      left_inv := fun c => Subtype.ext (funext fun x => by simp)
      right_inv := fun c => Subtype.ext (funext fun y => by simp) }
  exact Nat.card_congr φ

/-! ## Section 2: Squarefree Monomials and Reed-Muller Codes -/

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- The squarefree Boolean monomial `x ↦ ∏ i ∈ S, x i` on `Fin m → ZMod 2`. -/
def sqfreeMonomial (m : ℕ) (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x => ∏ i ∈ S, x i

theorem sqfreeMonomial_empty (m : ℕ) : sqfreeMonomial m ∅ = 1 := by
  funext x
  simp [sqfreeMonomial]

theorem sqfreeMonomial_singleton (m : ℕ) (i : Fin m) :
    sqfreeMonomial m {i} = fun x => x i := by
  funext x
  simp [sqfreeMonomial]

theorem sqfreeMonomial_mul (m : ℕ) (S T : Finset (Fin m)) :
    sqfreeMonomial m S * sqfreeMonomial m T = sqfreeMonomial m (S ∪ T) := by
  funext x
  change (∏ i ∈ S, x i) * (∏ i ∈ T, x i) = ∏ i ∈ S ∪ T, x i
  by_cases h : ∃ i ∈ S ∪ T, x i = 0
  · obtain ⟨i, hi, hxi⟩ := h
    rw [Finset.prod_eq_zero hi hxi]
    rcases Finset.mem_union.mp hi with hiS | hiT
    · rw [Finset.prod_eq_zero hiS hxi, zero_mul]
    · rw [Finset.prod_eq_zero hiT hxi, mul_zero]
  · push Not at h
    have h1 : ∀ i ∈ S ∪ T, x i = 1 := fun i hi => zmod2_eq_one_of_ne_zero (h i hi)
    have hS : ∏ i ∈ S, x i = 1 :=
      Finset.prod_eq_one fun i hi => h1 i (Finset.mem_union_left T hi)
    have hT : ∏ i ∈ T, x i = 1 :=
      Finset.prod_eq_one fun i hi => h1 i (Finset.mem_union_right S hi)
    have hU : ∏ i ∈ S ∪ T, x i = 1 := Finset.prod_eq_one h1
    rw [hS, hT, hU, mul_one]

/-- The binary Reed-Muller code `RM r m` on `Fin m → ZMod 2`, defined as the `ZMod 2`-span
of all squarefree monomials of degree at most `r`. -/
def RM (r m : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) { c | ∃ S : Finset (Fin m), S.card ≤ r ∧ c = sqfreeMonomial m S }

theorem sqfreeMonomial_mem_RM {r m : ℕ} {S : Finset (Fin m)} (hS : S.card ≤ r) :
    sqfreeMonomial m S ∈ RM r m :=
  Submodule.subset_span ⟨S, hS, rfl⟩

theorem RM_mono {r₁ r₂ m : ℕ} (h : r₁ ≤ r₂) : RM r₁ m ≤ RM r₂ m := by
  apply Submodule.span_mono
  rintro c ⟨S, hS, rfl⟩
  exact ⟨S, hS.trans h, rfl⟩

theorem RM_mul_mem {r₁ r₂ m : ℕ} {f g : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ RM r₁ m) (hg : g ∈ RM r₂ m) :
    f * g ∈ RM (r₁ + r₂) m := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, hT, rfl⟩ := hg
      rw [sqfreeMonomial_mul]
      exact sqfreeMonomial_mem_RM ((Finset.card_union_le S T).trans (Nat.add_le_add hS hT))
    | zero =>
      simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact (RM (r₁ + r₂) m).add_mem ih₁ ih₂
    | smul a g _ ih =>
      rw [mul_smul_comm]
      exact (RM (r₁ + r₂) m).smul_mem a ih
  | zero =>
    simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact (RM (r₁ + r₂) m).add_mem ih₁ ih₂
  | smul a f _ ih =>
    rw [smul_mul_assoc]
    exact (RM (r₁ + r₂) m).smul_mem a ih

/-- Indicator vector of a subset `S ⊆ Fin m`. -/
private def indicatorVec (m : ℕ) (S : Finset (Fin m)) : Fin m → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

private theorem sqfreeMonomial_eval_indicatorVec (m : ℕ) (S T : Finset (Fin m)) :
    sqfreeMonomial m T (indicatorVec m S) = if T ⊆ S then 1 else 0 := by
  unfold sqfreeMonomial indicatorVec
  by_cases hTS : T ⊆ S
  · rw [ite_eq_left hTS]
    exact Finset.prod_eq_one fun i hi => ite_eq_left (hTS hi)
  · rw [ite_eq_right hTS]
    rw [Finset.not_subset] at hTS
    obtain ⟨i, hiT, hiS⟩ := hTS
    exact Finset.prod_eq_zero hiT (ite_eq_right hiS)

/-- All `2^m` squarefree monomials on `Fin m → ZMod 2` are linearly independent over `ZMod 2`. -/
theorem sqfreeMonomial_linearIndependent (m : ℕ) :
    LinearIndependent (ZMod 2) (sqfreeMonomial m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hstrong : ∀ n : ℕ, ∀ S : Finset (Fin m), S.card = n → c S = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard
      have heval : (∑ T : Finset (Fin m), c T • sqfreeMonomial m T) (indicatorVec m S) = 0 := by
        rw [hc]
        rfl
      rw [Finset.sum_apply] at heval
      have hsingle : ∑ T : Finset (Fin m), (c T • sqfreeMonomial m T) (indicatorVec m S) = c S := by
        rw [Finset.sum_eq_single S]
        · simp [sqfreeMonomial_eval_indicatorVec]
        · intro T _ hTS
          simp only [Pi.smul_apply, smul_eq_mul, sqfreeMonomial_eval_indicatorVec]
          by_cases hsub : T ⊆ S
          · have hlt : T.card < n := by
              rw [← hcard]
              exact Finset.card_lt_card (lt_of_le_of_ne hsub hTS)
            rw [ite_eq_left hsub, mul_one, ih T.card hlt T rfl]
          · rw [ite_eq_right hsub, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ S) hmem
      rw [hsingle] at heval
      exact heval
  intro S
  exact hstrong S.card S rfl

/-- The `2^m` squarefree monomials span the full space of Boolean functions on `Fin m → ZMod 2`. -/
theorem sqfreeMonomial_span_eq_top (m : ℕ) :
    Submodule.span (ZMod 2) (Set.range (sqfreeMonomial m)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (sqfreeMonomial_linearIndependent m)]
  rw [Module.finrank_pi_fintype (R := ZMod 2)]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [Fintype.card_finset, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ZMod.card]

theorem RM_eq_top_of_le {r m : ℕ} (h : m ≤ r) : RM r m = ⊤ := by
  rw [eq_top_iff, ← sqfreeMonomial_span_eq_top m]
  apply Submodule.span_mono
  rintro c ⟨S, rfl⟩
  exact ⟨S, (Finset.card_le_univ S).trans (by simpa using h), rfl⟩

/-- Coordinate-free Reed-Muller code on an arbitrary `ZMod 2`-vector space `V`,
defined as the span of products of at most `r` affine linear forms. -/
def reedMuller (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (r : ℕ) :
    Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) { c | ∃ d ≤ r,
    ∃ (l : Fin d → (V →ₗ[ZMod 2] ZMod 2)) (b : Fin d → ZMod 2),
      c = fun x => ∏ i, (l i x + b i) }

section CoordinateFreeRM

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

theorem reedMuller_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    reedMuller V r₁ ≤ reedMuller V r₂ := by
  apply Submodule.span_mono
  rintro c ⟨d, hd, l, b, rfl⟩
  exact ⟨d, hd.trans h, l, b, rfl⟩

theorem const_mem_reedMuller (r : ℕ) (a : ZMod 2) :
    (fun _ : V => a) ∈ reedMuller V r := by
  have h1 : (fun _ : V => (1 : ZMod 2)) ∈ reedMuller V r := by
    apply Submodule.subset_span
    exact ⟨0, Nat.zero_le r, Fin.elim0, Fin.elim0, funext fun _ => by simp⟩
  have ha := (reedMuller V r).smul_mem a h1
  convert ha using 1
  funext x
  simp

theorem linearMap_mem_reedMuller {r : ℕ} (hr : 1 ≤ r) (l : V →ₗ[ZMod 2] ZMod 2) :
    (fun x : V => l x) ∈ reedMuller V r := by
  apply Submodule.subset_span
  refine ⟨1, hr, fun _ => l, fun _ => 0, funext fun x => by simp⟩

theorem reedMuller_mul_mem {r₁ r₂ : ℕ} {f g : V → ZMod 2}
    (hf : f ∈ reedMuller V r₁) (hg : g ∈ reedMuller V r₂) :
    f * g ∈ reedMuller V (r₁ + r₂) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨d₁, hd₁, l₁, b₁, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨d₂, hd₂, l₂, b₂, rfl⟩ := hg
      apply Submodule.subset_span
      let l : Fin (d₁ + d₂) → (V →ₗ[ZMod 2] ZMod 2) :=
        Fin.addCases (motive := fun _ => V →ₗ[ZMod 2] ZMod 2) l₁ l₂
      let b : Fin (d₁ + d₂) → ZMod 2 :=
        Fin.addCases (motive := fun _ => ZMod 2) b₁ b₂
      refine ⟨d₁ + d₂, Nat.add_le_add hd₁ hd₂, l, b, ?_⟩
      funext x
      change (∏ i : Fin d₁, (l₁ i x + b₁ i)) * (∏ j : Fin d₂, (l₂ j x + b₂ j)) =
        ∏ k : Fin (d₁ + d₂), (l k x + b k)
      rw [Fin.prod_univ_add]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        simp [l, b]
      · apply Finset.prod_congr rfl
        intro j _
        simp [l, b]
    | zero =>
      simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact (reedMuller V (r₁ + r₂)).add_mem ih₁ ih₂
    | smul a g _ ih =>
      rw [mul_smul_comm]
      exact (reedMuller V (r₁ + r₂)).smul_mem a ih
  | zero =>
    simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact (reedMuller V (r₁ + r₂)).add_mem ih₁ ih₂
  | smul a f _ ih =>
    rw [smul_mul_assoc]
    exact (reedMuller V (r₁ + r₂)).smul_mem a ih

/-- Affine invariance of coordinate-free Reed-Muller codes. -/
theorem reedMuller_comp_affine {r : ℕ} (T : W →ₗ[ZMod 2] V) (a : V)
    {c : V → ZMod 2} (hc : c ∈ reedMuller V r) :
    (fun x => c (T x + a)) ∈ reedMuller W r := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨d, hd, l, b, rfl⟩ := hc
    apply Submodule.subset_span
    refine ⟨d, hd, fun i => (l i).comp T, fun i => l i a + b i, ?_⟩
    funext x
    simp [map_add, add_assoc]
  | zero => exact (reedMuller W r).zero_mem
  | add c₁ c₂ _ _ ih₁ ih₂ => exact (reedMuller W r).add_mem ih₁ ih₂
  | smul α c _ ih => exact (reedMuller W r).smul_mem α ih

theorem reedMuller_comp_linearMap {r : ℕ} (T : W →ₗ[ZMod 2] V)
    {c : V → ZMod 2} (hc : c ∈ reedMuller V r) :
    (fun x => c (T x)) ∈ reedMuller W r := by
  simpa using reedMuller_comp_affine T 0 hc

theorem reedMuller_translate {r : ℕ} (a : V)
    {c : V → ZMod 2} (hc : c ∈ reedMuller V r) :
    (fun x => c (x + a)) ∈ reedMuller V r :=
  reedMuller_comp_affine LinearMap.id a hc

theorem reedMuller_comp_linearEquiv_iff {r : ℕ} (e : W ≃ₗ[ZMod 2] V)
    (c : V → ZMod 2) :
    (fun x => c (e x)) ∈ reedMuller W r ↔ c ∈ reedMuller V r := by
  constructor
  · intro h
    have h' := reedMuller_comp_linearMap e.symm.toLinearMap h
    simpa using h'
  · intro h
    exact reedMuller_comp_linearMap e.toLinearMap h

end CoordinateFreeRM

/-- On `Fin m → ZMod 2`, the monomial-basis code `RM r m` coincides with the
coordinate-free affine-form code `reedMuller (Fin m → ZMod 2) r`. -/
theorem RM_eq_reedMuller (r m : ℕ) :
    RM r m = reedMuller (Fin m → ZMod 2) r := by
  apply le_antisymm
  · rw [RM, Submodule.span_le]
    rintro c ⟨S, hS, rfl⟩
    apply Submodule.subset_span
    let e : Fin S.card ≃ S := S.equivFin.symm
    refine ⟨S.card, hS, fun i => LinearMap.proj (e i).val, fun _ => 0, ?_⟩
    funext x
    simp only [LinearMap.proj_apply, add_zero, sqfreeMonomial]
    rw [← Finset.prod_coe_sort S (fun s => x s)]
    exact (Equiv.prod_comp e (fun s : S => x s.val)).symm
  · rw [reedMuller, Submodule.span_le]
    rintro c ⟨d, hd, l, b, rfl⟩
    have haff : ∀ (φ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) (β : ZMod 2),
        (fun x => φ x + β) ∈ RM 1 m := by
      intro φ β
      have hlin : (fun x : Fin m → ZMod 2 => φ x) ∈ RM 1 m := by
        have hdecomp : (fun x : Fin m → ZMod 2 => φ x) =
            ∑ i : Fin m, φ (Pi.single i 1) • sqfreeMonomial m {i} := by
          funext x
          rw [Finset.sum_apply]
          have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ZMod 2) := by
            funext j
            rw [Finset.sum_apply]
            simp [Pi.single_apply]
          conv_lhs => rw [hx, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [sqfreeMonomial_singleton, map_smul, smul_eq_mul, mul_comm]
        rw [hdecomp]
        apply Submodule.sum_mem
        intro i _
        apply Submodule.smul_mem
        exact sqfreeMonomial_mem_RM (by simp)
      have hconst : (fun _ : Fin m → ZMod 2 => β) ∈ RM 1 m := by
        have h0 : sqfreeMonomial m ∅ ∈ RM 1 m := sqfreeMonomial_mem_RM (by simp)
        have hβ := (RM 1 m).smul_mem β h0
        convert hβ using 1
        funext x
        simp [sqfreeMonomial_empty]
      exact (RM 1 m).add_mem hlin hconst
    have hprod : ∀ n (l' : Fin n → ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2))
        (b' : Fin n → ZMod 2), (fun x => ∏ i, (l' i x + b' i)) ∈ RM n m := by
      intro n
      induction n with
      | zero =>
        intro l' b'
        have : (fun x : Fin m → ZMod 2 => ∏ i : Fin 0, (l' i x + b' i)) = sqfreeMonomial m ∅ := by
          funext x
          simp [sqfreeMonomial]
        rw [this]
        exact sqfreeMonomial_mem_RM (by simp)
      | succ n ih =>
        intro l' b'
        have hsplit : (fun x => ∏ i : Fin (n + 1), (l' i x + b' i)) =
            (fun x => ∏ i : Fin n, (l' i.castSucc x + b' i.castSucc)) *
            (fun x => l' (Fin.last n) x + b' (Fin.last n)) := by
          funext x
          exact Fin.prod_univ_castSucc (fun i => l' i x + b' i)
        rw [hsplit]
        exact RM_mul_mem (ih (fun i => l' i.castSucc) (fun i => b' i.castSucc))
          (haff (l' (Fin.last n)) (b' (Fin.last n)))
    exact RM_mono hd (hprod d l b)

theorem RM_comp_affine {r m n : ℕ}
    (T : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (a : Fin m → ZMod 2)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ RM r m) :
    (fun x => c (T x + a)) ∈ RM r n := by
  rw [RM_eq_reedMuller] at hc ⊢
  exact reedMuller_comp_affine T a hc

theorem RM_comp_linearMap {r m n : ℕ}
    (T : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ RM r m) :
    (fun x => c (T x)) ∈ RM r n := by
  simpa using RM_comp_affine T 0 hc

theorem RM_translate {r m : ℕ} (a : Fin m → ZMod 2)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ RM r m) :
    (fun x => c (x + a)) ∈ RM r m := by
  rw [RM_eq_reedMuller] at hc ⊢
  exact reedMuller_translate a hc

/-! ## Section 3: Orthogonality of Reed-Muller Codes -/

/-- The sum over `Fin m → ZMod 2` of any squarefree monomial of degree strictly less than `m`
vanishes in `ZMod 2`. -/
theorem sqfreeMonomial_sum_eq_zero {m : ℕ} {S : Finset (Fin m)} (hS : S.card < m) :
    ∑ x : Fin m → ZMod 2, sqfreeMonomial m S x = 0 := by
  have hne : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hS
    exact Nat.lt_irrefl m hS
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, i₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  let s0 : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun x => x i₀ = 0)
  let s1 : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun x => x i₀ = 1)
  have hunion : s0 ∪ s1 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s0, s1]
    exact zmod2_cases (x i₀)
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s0, s1] at hx0 hx1
    rw [hx0] at hx1
    exact zero_ne_one hx1
  have hinv : ∀ x : Fin m → ZMod 2,
      sqfreeMonomial m S (x + Pi.single i₀ 1) = sqfreeMonomial m S x := by
    intro x
    unfold sqfreeMonomial
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
    simp [Pi.single_eq_of_ne hji]
  have hmatch : ∑ x ∈ s1, sqfreeMonomial m S x = ∑ x ∈ s0, sqfreeMonomial m S x := by
    symm
    apply Finset.sum_nbij (fun x => x + Pi.single i₀ 1)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s0, s1] at hx ⊢
      simp [hx]
    · intro x₁ _ x₂ _ heq
      exact add_right_cancel heq
    · intro y hy
      refine ⟨y + Pi.single i₀ 1, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, s0, s1] at hy ⊢
        simp [hy, zmod2_add_self]
      · funext j
        simp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero]
    · intro x _
      exact (hinv x).symm
  rw [← hunion, Finset.sum_union hdisj, hmatch, zmod2_add_self]

/-- The sum over `Fin m → ZMod 2` of any codeword in `RM r m` with `r < m` is `0`. -/
theorem RM_sum_eq_zero {r m : ℕ} (hrm : r < m)
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ RM r m) :
    ∑ x : Fin m → ZMod 2, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨S, hS, rfl⟩ := hc
    exact sqfreeMonomial_sum_eq_zero (lt_of_le_of_lt hS hrm)
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    simp [Finset.sum_add_distrib, ih₁, ih₂]
  | smul a f _ ih =>
    simp [← Finset.mul_sum, ih]

/-- General orthogonality of Reed-Muller codes on `Fin m → ZMod 2`. -/
theorem RM_orthogonal {r₁ r₂ m : ℕ} (h : r₁ + r₂ < m)
    {f g : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ RM r₁ m) (hg : g ∈ RM r₂ m) :
    ∑ x : Fin m → ZMod 2, f x * g x = 0 :=
  RM_sum_eq_zero h (RM_mul_mem hf hg)

/-- Complementary-order orthogonality `RM (k - 1) m ⊥ RM (m - k) m` for `1 ≤ k ≤ m`. -/
theorem RM_orthogonal_compl {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {f g : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ RM (k - 1) m) (hg : g ∈ RM (m - k) m) :
    ∑ x : Fin m → ZMod 2, f x * g x = 0 :=
  RM_orthogonal (by omega) hf hg

/-- Coordinate-free sum vanishing for `reedMuller V r` when `r < finrank (ZMod 2) V`. -/
theorem reedMuller_sum_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Module.Finite (ZMod 2) V]
    {r : ℕ} (hr : r < Module.finrank (ZMod 2) V)
    {f : V → ZMod 2} (hf : f ∈ reedMuller V r) :
    ∑ v : V, f v = 0 := by
  let m := Module.finrank (ZMod 2) V
  let e : V ≃ₗ[ZMod 2] (Fin m → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
  have hf' : (fun x : Fin m → ZMod 2 => f (e.symm x)) ∈ RM r m := by
    rw [RM_eq_reedMuller]
    exact reedMuller_comp_linearMap e.symm.toLinearMap hf
  have hsum : ∑ v : V, f v = ∑ x : Fin m → ZMod 2, f (e.symm x) := by
    symm
    exact Fintype.sum_equiv e.symm.toEquiv _ _ (fun _ => rfl)
  rw [hsum]
  exact RM_sum_eq_zero hr hf'

/-- Coordinate-free orthogonality `reedMuller V r₁ ⊥ reedMuller V r₂` for `r₁ + r₂ < finrank V`. -/
theorem reedMuller_orthogonal {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Module.Finite (ZMod 2) V]
    {r₁ r₂ : ℕ} (h : r₁ + r₂ < Module.finrank (ZMod 2) V)
    {f g : V → ZMod 2} (hf : f ∈ reedMuller V r₁) (hg : g ∈ reedMuller V r₂) :
    ∑ v : V, f v * g v = 0 :=
  reedMuller_sum_eq_zero h (reedMuller_mul_mem hf hg)

/-! ## Section 4: Weighted Burnside Induction and Reed-Muller Congruence -/

/-- Weighted Burnside congruence: if every nonidentity group element has the same number `B`
of fixed points in `X`, then `B ≡ |X| (mod |G|)`. -/
theorem card_modEq_common_fixed_count {G X : Type*}
    [AddGroup G] [AddAction G X] [Fintype G] [Fintype X] (B : ℕ)
    (hB : ∀ a : G, a ≠ 0 → Nat.card (AddAction.fixedBy X a) = B) :
    Nat.ModEq (Fintype.card G) B (Fintype.card X) := by
  classical
  let (a : G) : Fintype (AddAction.fixedBy X a) := Fintype.ofFinite _
  let : Fintype (AddAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (G := G) (X := X)
  have h0 : Fintype.card (AddAction.fixedBy X (0 : G)) = Fintype.card X :=
    Fintype.card_congr
      { toFun := Subtype.val
        invFun := fun x => ⟨x, zero_vadd G x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : G)), h0] at h
  have he : ∑ a ∈ Finset.univ.erase (0 : G), Fintype.card (AddAction.fixedBy X a) =
      (Fintype.card G - 1) * B := by
    rw [Finset.sum_congr rfl (g := fun _ => B) (fun a ha => by
      rw [← Nat.card_eq_fintype_card]
      exact hB a (Finset.ne_of_mem_erase ha))]
    simp
  rw [he] at h
  have hG : 1 ≤ Fintype.card G :=
    Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨(0 : G)⟩)
  have hsplit : (Fintype.card G - 1) * B + B = Fintype.card G * B := by
    conv_lhs => rhs; rw [← one_mul B]
    rw [← Nat.add_mul, Nat.sub_add_cancel hG]
  apply Nat.ModEq.add_left_cancel' ((Fintype.card G - 1) * B)
  rw [h, hsplit]
  simp [Nat.ModEq]

/-- Explicit linear automorphism of `Fin (m + 1) → ZMod 2` mapping `e₀ = Pi.single 0 1`
to any prescribed nonzero vector `a`. -/
private theorem exists_linearEquiv_single_zero (m : ℕ) (a : Fin (m + 1) → ZMod 2)
    (ha : a ≠ 0) :
    ∃ T : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2),
      T (Pi.single 0 1) = a := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), a i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (funext hall)
  have hi₀1 : a i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let P : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ
  let a' : Fin (m + 1) → ZMod 2 := P a
  have ha'0 : a' 0 = 1 := by
    change a (σ 0) = 1
    simp [σ, hi₀1]
  let e0 : Fin (m + 1) → ZMod 2 := Pi.single 0 1
  let d : Fin (m + 1) → ZMod 2 := a' + e0
  have hd0 : d 0 = 0 := by
    change a' 0 + e0 0 = 0
    simp [e0, ha'0, zmod2_add_self]
  let Qfun : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2) :=
    fun x => x + x 0 • d
  have hQ0 : ∀ x, Qfun x 0 = x 0 := by
    intro x
    change x 0 + x 0 * d 0 = x 0
    simp [hd0]
  have hQinv : ∀ x, Qfun (Qfun x) = x := by
    intro x
    funext j
    change (x j + x 0 * d j) + Qfun x 0 * d j = x j
    rw [hQ0, add_assoc, zmod2_add_self, add_zero]
  let Q : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    { toFun := Qfun
      invFun := Qfun
      left_inv := hQinv
      right_inv := hQinv
      map_add' := fun x y => by
        funext j
        change (x j + y j) + (x 0 + y 0) * d j = (x j + x 0 * d j) + (y j + y 0 * d j)
        ring
      map_smul' := fun α x => by
        funext j
        change α * x j + (α * x 0) * d j = α * (x j + x 0 * d j)
        ring }
  refine ⟨Q.trans P.symm, ?_⟩
  change P.symm (Q e0) = a
  have hQe0 : Q e0 = a' := by
    funext j
    change e0 j + e0 0 * (a' j + e0 j) = a' j
    have he00 : e0 0 = 1 := by simp [e0]
    rw [he00, one_mul, add_comm (a' j), ← add_assoc, zmod2_add_self, zero_add]
  rw [hQe0]
  exact P.symm_apply_apply a

private theorem hammingWeight_comp_tail (m : ℕ) (c' : (Fin m → ZMod 2) → ZMod 2) :
    hammingWeight (fun x : Fin (m + 1) → ZMod 2 => c' (Fin.tail x)) =
      2 * hammingWeight c' := by
  classical
  unfold hammingWeight
  let s : Finset (Fin m → ZMod 2) := Finset.univ.filter fun y => c' y ≠ 0
  let t : Finset (Fin (m + 1) → ZMod 2) := Finset.univ.filter fun x => c' (Fin.tail x) ≠ 0
  let φ : (ZMod 2 × (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun p => by ext <;> simp
      right_inv := fun x => by simp }
  have hcard : t.card = ((Finset.univ : Finset (ZMod 2)) ×ˢ s).card := by
    symm
    apply Finset.card_equiv φ
    intro p
    simp [t, s, φ]
  rw [hcard, Finset.card_product, Finset.card_univ, ZMod.card]

private theorem card_RM_fixed_by_single_zero (r m w : ℕ) :
    Nat.card {c : (Fin (m + 1) → ZMod 2) → ZMod 2 //
      (c ∈ RM r (m + 1) ∧ hammingWeight c = w) ∧ ∀ x, c (x + Pi.single 0 1) = c x} =
      if 2 ∣ w then
        Nat.card {c' : (Fin m → ZMod 2) → ZMod 2 // c' ∈ RM r m ∧ hammingWeight c' = w / 2}
      else 0 := by
  let proj : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := Fin.tail
      map_add' := fun x y => by funext i; rfl
      map_smul' := fun a x => by funext i; rfl }
  let incl : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    { toFun := fun y => Fin.cons (0 : ZMod 2) y
      map_add' := fun x y => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun a x => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  have hfactor : ∀ (c : (Fin (m + 1) → ZMod 2) → ZMod 2),
      (∀ x, c (x + Pi.single 0 1) = c x) →
      ∀ x, c (incl (proj x)) = c x := by
    intro c hfix x
    rcases zmod2_cases (x 0) with hx0 | hx1
    · have hxeq : incl (proj x) = x := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [incl, hx0]
        · intro j; rfl
      rw [hxeq]
    · have hxeq : incl (proj x) + Pi.single 0 1 = x := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [incl, hx1]
        · intro j
          change x j.succ + (Pi.single 0 (1 : ZMod 2) : Fin (m + 1) → ZMod 2) j.succ = x j.succ
          rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]
      rw [← hfix (incl (proj x)), hxeq]
  by_cases h2w : 2 ∣ w
  · rw [ite_eq_left h2w]
    let e : {c : (Fin (m + 1) → ZMod 2) → ZMod 2 //
        (c ∈ RM r (m + 1) ∧ hammingWeight c = w) ∧ ∀ x, c (x + Pi.single 0 1) = c x} ≃
        {c' : (Fin m → ZMod 2) → ZMod 2 // c' ∈ RM r m ∧ hammingWeight c' = w / 2} :=
      { toFun := fun c =>
          ⟨fun y => c.val (incl y), by
            refine ⟨?_, ?_⟩
            · exact RM_comp_linearMap incl c.property.1.1
            · have hceq : (fun x => c.val (incl (proj x))) = c.val :=
                funext (hfactor c.val c.property.2)
              have hw : 2 * hammingWeight (fun y => c.val (incl y)) = w := by
                rw [← hammingWeight_comp_tail m (fun y => c.val (incl y))]
                change hammingWeight (fun x => c.val (incl (proj x))) = w
                rw [hceq, c.property.1.2]
              omega⟩
        invFun := fun c' =>
          ⟨fun x => c'.val (proj x), by
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · exact RM_comp_linearMap proj c'.property.1
            · change hammingWeight (fun x : Fin (m + 1) → ZMod 2 => c'.val (Fin.tail x)) = w
              rw [hammingWeight_comp_tail, c'.property.2]
              exact Nat.mul_div_cancel' h2w
            · intro x
              have htail : proj (x + Pi.single 0 1) = proj x := by
                funext i
                change x i.succ + (Pi.single 0 (1 : ZMod 2) : Fin (m + 1) → ZMod 2) i.succ = x i.succ
                rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
              dsimp only
              rw [htail]⟩
        left_inv := fun c => Subtype.ext (funext (hfactor c.val c.property.2))
        right_inv := fun c' => Subtype.ext (funext fun y => by
          change c'.val (proj (incl y)) = c'.val y
          simp [proj, incl]) }
    exact Nat.card_congr e
  · rw [ite_eq_right h2w]
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun c => ?_⟩
    have hceq : (fun x => c.val (incl (proj x))) = c.val :=
      funext (hfactor c.val c.property.2)
    have hw : 2 * hammingWeight (fun y => c.val (incl y)) = w := by
      rw [← hammingWeight_comp_tail m (fun y => c.val (incl y))]
      change hammingWeight (fun x => c.val (incl (proj x))) = w
      rw [hceq, c.property.1.2]
    exact h2w ⟨hammingWeight (fun y => c.val (incl y)), hw.symm⟩

/-- Every nonzero translation `a` in `Fin (m + 1) → ZMod 2` fixes the exact same number of
weight-`w` codewords in `RM r (m + 1)`. -/
theorem card_RM_fixed_by_nonzero (r m w : ℕ) (a : Fin (m + 1) → ZMod 2) (ha : a ≠ 0) :
    Nat.card {c : (Fin (m + 1) → ZMod 2) → ZMod 2 //
      (c ∈ RM r (m + 1) ∧ hammingWeight c = w) ∧ ∀ x, c (x + a) = c x} =
      if 2 ∣ w then
        Nat.card {c' : (Fin m → ZMod 2) → ZMod 2 // c' ∈ RM r m ∧ hammingWeight c' = w / 2}
      else 0 := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_single_zero m a ha
  rw [← card_RM_fixed_by_single_zero r m w]
  let e : {c : (Fin (m + 1) → ZMod 2) → ZMod 2 //
        (c ∈ RM r (m + 1) ∧ hammingWeight c = w) ∧ ∀ x, c (x + a) = c x} ≃
      {c : (Fin (m + 1) → ZMod 2) → ZMod 2 //
        (c ∈ RM r (m + 1) ∧ hammingWeight c = w) ∧ ∀ x, c (x + Pi.single 0 1) = c x} :=
    { toFun := fun c =>
        ⟨fun x => c.val (T x), by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · exact RM_comp_linearMap T.toLinearMap c.property.1.1
          · change hammingWeight (fun x => c.val (T.toEquiv x)) = w
            rw [hammingWeight_comp_equiv T.toEquiv, c.property.1.2]
          · intro x
            dsimp only
            rw [map_add, hT, c.property.2]⟩
      invFun := fun c =>
        ⟨fun x => c.val (T.symm x), by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · exact RM_comp_linearMap T.symm.toLinearMap c.property.1.1
          · change hammingWeight (fun x => c.val (T.symm.toEquiv x)) = w
            rw [hammingWeight_comp_equiv T.symm.toEquiv, c.property.1.2]
          · intro x
            have hTinv : T.symm a = Pi.single 0 1 := by
              rw [← hT, T.symm_apply_apply]
            dsimp only
            rw [map_add, hTinv, c.property.2]⟩
      left_inv := fun c => Subtype.ext (funext fun x => by simp)
      right_inv := fun c => Subtype.ext (funext fun x => by simp) }
  exact Nat.card_congr e

/-- One-step Burnside congruence `W_{RM(r, m+1)}(X) ≡ W_{RM(r, m)}(X^2) (mod 2^(m+1))`
expressed coefficientwise. -/
theorem RM_weight_class_step (r m w : ℕ) :
    Nat.ModEq (2 ^ (m + 1))
      (if 2 ∣ w then
        Nat.card {c' : (Fin m → ZMod 2) → ZMod 2 // c' ∈ RM r m ∧ hammingWeight c' = w / 2}
      else 0)
      (Nat.card {c : (Fin (m + 1) → ZMod 2) → ZMod 2 // c ∈ RM r (m + 1) ∧ hammingWeight c = w}) := by
  classical
  let Xw := {c : (Fin (m + 1) → ZMod 2) → ZMod 2 // c ∈ RM r (m + 1) ∧ hammingWeight c = w}
  let : AddAction (Fin (m + 1) → ZMod 2) Xw :=
    { vadd := fun a c =>
        ⟨fun x => c.val (x + a),
          ⟨RM_translate a c.property.1,
            (hammingWeight_translate a c.val).trans c.property.2⟩⟩
      zero_vadd := fun c => Subtype.ext (funext fun x => by
        change c.val (x + 0) = c.val x
        rw [add_zero])
      add_vadd := fun a b c => Subtype.ext (funext fun x => by
        change c.val (x + (a + b)) = c.val ((x + a) + b)
        rw [add_assoc]) }
  have hcardG : Fintype.card (Fin (m + 1) → ZMod 2) = 2 ^ (m + 1) := by
    simp [ZMod.card]
  have hcardX : Nat.card Xw = Fintype.card Xw := Nat.card_eq_fintype_card
  change Nat.ModEq (2 ^ (m + 1)) _ (Nat.card Xw)
  rw [← hcardG, hcardX]
  apply card_modEq_common_fixed_count (G := Fin (m + 1) → ZMod 2) (X := Xw)
  intro a ha
  let e : AddAction.fixedBy Xw a ≃
      {c : (Fin (m + 1) → ZMod 2) → ZMod 2 //
        (c ∈ RM r (m + 1) ∧ hammingWeight c = w) ∧ ∀ x, c (x + a) = c x} :=
    { toFun := fun c => ⟨c.val.val, c.val.property, fun x => congrFun (congrArg Subtype.val c.property) x⟩
      invFun := fun c => ⟨⟨c.val, c.property.1⟩, Subtype.ext (funext c.property.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact card_RM_fixed_by_nonzero r m w a ha

/-- Base case `m = r`: `RM r r` is the full space of functions on `Fin r → ZMod 2`,
so the weight-`w` count is exactly `(2^r).choose w`. -/
theorem RM_weight_class_base (r w : ℕ) :
    Nat.card {c : (Fin r → ZMod 2) → ZMod 2 // c ∈ RM r r ∧ hammingWeight c = w} =
      (2 ^ r).choose w := by
  classical
  have htop : RM r r = ⊤ := RM_eq_top_of_le (le_refl r)
  let e : {c : (Fin r → ZMod 2) → ZMod 2 // c ∈ RM r r ∧ hammingWeight c = w} ≃
      Finset.powersetCard w (Finset.univ : Finset (Fin r → ZMod 2)) :=
    { toFun := fun c =>
        ⟨Finset.univ.filter fun x => c.val x ≠ 0,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.property.2⟩⟩
      invFun := fun S =>
        ⟨fun x => if x ∈ S.val then 1 else 0, by
          refine ⟨by rw [htop]; trivial, ?_⟩
          unfold hammingWeight
          have hfilt : Finset.univ.filter (fun x => (if x ∈ S.val then (1 : ZMod 2) else 0) ≠ 0) =
              S.val := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx : x ∈ S.val
            · simp [hx]
            · simp [hx]
          rw [hfilt]
          exact (Finset.mem_powersetCard.mp S.property).2⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : c.val x = 0
        · simp [hx]
        · simp [zmod2_eq_one_of_ne_zero hx]
      right_inv := fun S => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ S.val
        · simp [hx]
        · simp [hx] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  simp [ZMod.card]

/-- Heninger-Rains-Sloane Reed-Muller weight-class congruence (Theorems 11-12):
for all `0 ≤ r ≤ m` and every weight `w`, the weight-`w` count of `RM r m` agrees
modulo `2^(r+1)` with the `w`-th coefficient of `(1 + X^{2^{m-r}})^{2^r}`. -/
theorem RM_weight_class_modEq (r m : ℕ) (hrm : r ≤ m) (w : ℕ) :
    Nat.ModEq (2 ^ (r + 1))
      (Nat.card {c : (Fin m → ZMod 2) → ZMod 2 // c ∈ RM r m ∧ hammingWeight c = w})
      (if 2 ^ (m - r) ∣ w then (2 ^ r).choose (w / 2 ^ (m - r)) else 0) := by
  induction m generalizing w with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hrm
    subst hr0
    simp [RM_weight_class_base]
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hrm with rfl | hlt
    · simp [RM_weight_class_base]
      rfl
    · have hle : r ≤ m := Nat.le_of_lt_succ hlt
      have hdvd_mod : 2 ^ (r + 1) ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (Nat.succ_le_succ hle)
      have hstep := (RM_weight_class_step r m w).of_dvd hdvd_mod
      have hexp : m + 1 - r = (m - r) + 1 := by omega
      have hpow : 2 ^ (m + 1 - r) = 2 * 2 ^ (m - r) := by
        rw [hexp, pow_succ']
      by_cases h2w : 2 ∣ w
      · rw [ite_eq_left h2w] at hstep
        have hih := ih hle (w / 2)
        have hiff : 2 ^ (m - r) ∣ w / 2 ↔ 2 ^ (m + 1 - r) ∣ w := by
          rw [hpow]
          constructor
          · rintro ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hw2 : 2 * (w / 2) = w := Nat.mul_div_cancel' h2w
            calc w = 2 * (w / 2) := hw2.symm
              _ = 2 * (2 ^ (m - r) * q) := by rw [hq]
              _ = 2 * 2 ^ (m - r) * q := by ring
          · rintro ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hq' : w = 2 * (2 ^ (m - r) * q) := by rw [hq]; ring
            rw [hq', Nat.mul_div_cancel_left _ (by decide)]
        have hdiv : (w / 2) / 2 ^ (m - r) = w / 2 ^ (m + 1 - r) := by
          rw [Nat.div_div_eq_div_mul, hpow]
        have hrhs : (if 2 ^ (m - r) ∣ w / 2 then (2 ^ r).choose ((w / 2) / 2 ^ (m - r)) else 0) =
            (if 2 ^ (m + 1 - r) ∣ w then (2 ^ r).choose (w / 2 ^ (m + 1 - r)) else 0) := by
          by_cases hdiv' : 2 ^ (m + 1 - r) ∣ w
          · rw [ite_eq_left (hiff.mpr hdiv'), ite_eq_left hdiv', hdiv]
          · rw [ite_eq_right (mt hiff.mp hdiv'), ite_eq_right hdiv']
        rw [hrhs] at hih
        exact hstep.symm.trans hih
      · rw [ite_eq_right h2w] at hstep
        have hndvd : ¬ 2 ^ (m + 1 - r) ∣ w := by
          intro h
          rw [hpow] at h
          exact h2w (dvd_trans (dvd_mul_right 2 _) h)
        rw [ite_eq_right hndvd]
        exact hstep.symm

/-- Coefficientwise Reed-Muller congruence `W_{RM(r,m)}(X) ≡ (1 + X^{2^{m-r}})^{2^r} (mod 2^{r+1})`. -/
theorem RM_weightSeries_coeff_congruence (r m : ℕ) (hrm : r ≤ m) (w : ℕ) :
    (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries (RM r m : Set ((Fin m → ZMod 2) → ZMod 2)) -
          (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) := by
  rw [map_sub, weightSeries_coeff, coeff_one_add_X_pow_pow (Nat.one_le_two_pow)]
  have hmod := RM_weight_class_modEq r m hrm w
  have hdvd := Nat.modEq_iff_dvd.mp hmod.symm
  rw [Nat.cast_pow, Nat.cast_ofNat] at hdvd
  split_ifs at hdvd ⊢
  · exact hdvd
  · simpa using hdvd

/-- Power-series divisibility form of the Reed-Muller congruence. -/
theorem RM_weightSeries_congruence (r m : ℕ) (hrm : r ≤ m) :
    (2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries (RM r m : Set ((Fin m → ZMod 2) → ZMod 2)) -
        (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r) :=
  (two_pow_dvd_iff_coeff (r + 1) _).mpr (RM_weightSeries_coeff_congruence r m hrm)

/-- The weight enumerator of `RM r m` lies in `P_{2^r}`. -/
theorem RM_isIntegralPowerSeriesRoot (r m : ℕ) (hrm : r ≤ m) :
    IsIntegralPowerSeriesRoot (2 ^ r)
      (weightSeries (RM r m : Set ((Fin m → ZMod 2) → ZMod 2))) := by
  apply power_of_two_root_of_coeff_congruence r _ (1 + PowerSeries.X ^ (2 ^ (m - r)))
  · exact weightSeries_constantCoeff _ (RM r m).zero_mem
  · simp
  · exact RM_weightSeries_coeff_congruence r m hrm

/-- Transfer of the Reed-Muller weight enumerator to any finite-dimensional `ZMod 2`-vector
space `V` of dimension `m`. -/
theorem reedMuller_weightSeries_eq_RM {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Module.Finite (ZMod 2) V]
    (r m : ℕ) (hm : Module.finrank (ZMod 2) V = m) :
    weightSeries (reedMuller V r : Set (V → ZMod 2)) =
      weightSeries (RM r m : Set ((Fin m → ZMod 2) → ZMod 2)) := by
  let e : V ≃ₗ[ZMod 2] (Fin m → ZMod 2) := (Module.finBasisOfFinrankEq (ZMod 2) V hm).equivFun
  apply weightSeries_congr_equiv e.toEquiv
  intro c
  change (fun x => c (e x)) ∈ reedMuller V r ↔ c ∈ RM r m
  rw [RM_eq_reedMuller]
  exact reedMuller_comp_linearEquiv_iff e c

theorem reedMuller_weightSeries_coeff_congruence {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Module.Finite (ZMod 2) V]
    (r m : ℕ) (hm : Module.finrank (ZMod 2) V = m) (hrm : r ≤ m) (w : ℕ) :
    (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries (reedMuller V r : Set (V → ZMod 2)) -
          (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) := by
  rw [reedMuller_weightSeries_eq_RM r m hm]
  exact RM_weightSeries_coeff_congruence r m hrm w

theorem reedMuller_weightSeries_congruence {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Module.Finite (ZMod 2) V]
    (r m : ℕ) (hm : Module.finrank (ZMod 2) V = m) (hrm : r ≤ m) :
    (2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries (reedMuller V r : Set (V → ZMod 2)) -
        (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r) :=
  (two_pow_dvd_iff_coeff (r + 1) _).mpr (reedMuller_weightSeries_coeff_congruence r m hm hrm)

theorem reedMuller_isIntegralPowerSeriesRoot {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Module.Finite (ZMod 2) V]
    (r m : ℕ) (hm : Module.finrank (ZMod 2) V = m) (hrm : r ≤ m) :
    IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries (reedMuller V r : Set (V → ZMod 2))) := by
  rw [reedMuller_weightSeries_eq_RM r m hm]
  exact RM_isIntegralPowerSeriesRoot r m hrm

end HeningerRainsSloane
