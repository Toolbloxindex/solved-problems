import OMAStatements.S_mo_477448
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.GroupTheory.Commutator.Basic

open OMA.S_mo_477448
open scoped commutatorElement

namespace OMA.Mo477448

section Regular

variable {ι κ V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def regularSpace (ι V : Type) [AddCommGroup V] [Module ℝ V] :
    Submodule ℝ ((ι → ℝ) → V) :=
  Submodule.span ℝ (Set.range fun pv : MvPolynomial ι ℝ × V =>
    fun x => MvPolynomial.eval x pv.1 • pv.2)

abbrev Regular (f : (ι → ℝ) → V) : Prop := f ∈ regularSpace ι V

lemma regular_atom (p : MvPolynomial ι ℝ) (v : V) :
    Regular (fun x => MvPolynomial.eval x p • v) :=
  Submodule.subset_span ⟨(p, v), rfl⟩

lemma regular_const (v : V) : Regular (fun _ : ι → ℝ => v) := by
  simpa using regular_atom (MvPolynomial.C 1 : MvPolynomial ι ℝ) v

lemma regular_linear (L : V →ₗ[ℝ] W) {f : (ι → ℝ) → V} (hf : Regular f) :
    Regular (fun x => L (f x)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨p, v⟩, rfl⟩ := hf
    simpa only [map_smul] using regular_atom p (L v)
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    convert (regularSpace ι W).zero_mem using 1 <;> rfl
  | add f g hf hg pf pg =>
    simp only [Pi.add_apply, map_add]
    convert (regularSpace ι W).add_mem pf pg using 1 <;> rfl
  | smul a f hf pf =>
    simp only [Pi.smul_apply, map_smul]
    convert (regularSpace ι W).smul_mem a pf using 1 <;> rfl

lemma regular_mul_poly (p : MvPolynomial ι ℝ) {f : (ι → ℝ) → V} (hf : Regular f) :
    Regular (fun x => MvPolynomial.eval x p • f x) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨q, v⟩, rfl⟩ := hf
    simpa only [map_mul, mul_smul] using regular_atom (p * q) v
  | zero =>
    simp only [Pi.zero_apply, smul_zero]
    convert (regularSpace ι V).zero_mem using 1 <;> rfl
  | add f g hf hg pf pg =>
    simp only [Pi.add_apply, smul_add]
    convert (regularSpace ι V).add_mem pf pg using 1 <;> rfl
  | smul a f hf pf =>
    simp only [Pi.smul_apply]
    convert (regularSpace ι V).smul_mem a pf using 1
    funext x
    exact smul_comm (MvPolynomial.eval x p) a (f x)

lemma regular_comp {f : (κ → ℝ) → V} (hf : Regular f) {g : (ι → ℝ) → κ → ℝ}
    (hg : ∀ i, ∃ p : MvPolynomial ι ℝ, ∀ x, MvPolynomial.eval x p = g x i) :
    Regular (fun x => f (g x)) := by
  choose q hq using hg
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨p, v⟩, rfl⟩ := hf
    have h : ∀ x, MvPolynomial.eval x (MvPolynomial.eval₂Hom MvPolynomial.C q p) =
        MvPolynomial.eval (g x) p := by
      intro x
      change MvPolynomial.eval x (MvPolynomial.eval₂ MvPolynomial.C q p) = _
      rw [MvPolynomial.eval₂_comp_left]
      have hc : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℝ := by
        ext a
        simp
      rw [hc, show (MvPolynomial.eval x) ∘ q = g x from funext (fun i => hq i x)]
      rfl
    simpa only [h] using regular_atom (MvPolynomial.eval₂Hom MvPolynomial.C q p) v
  | zero => exact (regularSpace ι V).zero_mem
  | add f g hf hg pf pg => exact (regularSpace ι V).add_mem pf pg
  | smul a f hf pf => exact (regularSpace ι V).smul_mem a pf

lemma regular_scalar {f : (ι → ℝ) → ℝ} (hf : Regular f) :
    ∃ p : MvPolynomial ι ℝ, ∀ x, MvPolynomial.eval x p = f x := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨p, v⟩, rfl⟩ := hf
    exact ⟨p * MvPolynomial.C v, by simp [smul_eq_mul]⟩
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg pf pg =>
    obtain ⟨p, hp⟩ := pf
    obtain ⟨q, hq⟩ := pg
    exact ⟨p + q, by simp [hp, hq]⟩
  | smul a f hf pf =>
    obtain ⟨p, hp⟩ := pf
    exact ⟨MvPolynomial.C a * p, by simp [hp, smul_eq_mul]⟩

lemma regular_curry (p : MvPolynomial (ι ⊕ κ) ℝ) :
    Regular (fun (y : κ → ℝ) (x : ι → ℝ) => MvPolynomial.eval (Sum.elim x y) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using regular_const (ι := κ) (fun _ : ι → ℝ => a)
  | add p q hp hq =>
    simp only [map_add]
    convert (regularSpace κ ((ι → ℝ) → ℝ)).add_mem hp hq using 1 <;> rfl
  | mul_X p i hp =>
    cases i with
    | inl i =>
      let L : ((ι → ℝ) → ℝ) →ₗ[ℝ] ((ι → ℝ) → ℝ) :=
        { toFun := fun f x => f x * x i
          map_add' := by intro f g; ext x; exact add_mul _ _ _
          map_smul' := by intro c f; ext x; exact mul_assoc _ _ _ }
      simp only [map_mul, MvPolynomial.eval_X, Sum.elim_inl]
      convert regular_linear L hp using 1 <;> rfl
    | inr i =>
      simp only [map_mul, MvPolynomial.eval_X, Sum.elim_inr]
      convert regular_mul_poly (MvPolynomial.X i) hp using 1
      funext y x
      simp [smul_eq_mul, mul_comm]

lemma regular_range_finite {f : (ι → ℝ) → V} (hf : Regular f) :
    ∃ s : Finset V, ∀ x, f x ∈ Submodule.span ℝ (s : Set V) := by
  classical
  obtain ⟨T, hsub, hT⟩ := Submodule.mem_span_finite_of_mem_span hf
  have hex : ∀ t : T, ∃ pv : MvPolynomial ι ℝ × V,
      (fun x => MvPolynomial.eval x pv.1 • pv.2) = t.val :=
    fun t => hsub t.property
  choose pv hpv using hex
  refine ⟨T.attach.image (fun t => (pv t).2), fun x => ?_⟩
  clear hf
  induction hT using Submodule.span_induction with
  | mem t ht =>
    have h := congrFun (hpv ⟨t, ht⟩) x
    change _ = t x at h
    rw [← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩))
  | zero => exact Submodule.zero_mem _
  | add a b ha hb pa pb => exact Submodule.add_mem _ pa pb
  | smul c a ha pa => exact Submodule.smul_mem _ c pa

end Regular

section PolynomialCurve

variable {A : Type} [Ring A] [Algebra ℝ A]

noncomputable def curveEval (t : ℝ) : Polynomial A →+* A :=
  Polynomial.eval₂RingHom' (RingHom.id _) (algebraMap ℝ A t)
    (fun a => (Algebra.commutes t a).symm)

lemma curveEval_C (t : ℝ) (a : A) : curveEval t (Polynomial.C a) = a := by
  exact Polynomial.eval₂_C _ _

lemma curveEval_lift (t : ℝ) (p : Polynomial ℝ) :
    curveEval (A := A) t (p.map (algebraMap ℝ A)) = algebraMap ℝ A (p.eval t) := by
  change Polynomial.eval₂ (RingHom.id A) (algebraMap ℝ A t) _ = _
  rw [Polynomial.eval₂_map, RingHom.id_comp, Polynomial.eval₂_at_apply]

lemma curveEval_scalar (p : Polynomial A) (L : A →ₗ[ℝ] ℝ) :
    ∃ q : Polynomial ℝ, (∀ k, q.coeff k = L (p.coeff k)) ∧
      (∀ t, q.eval t = L (curveEval t p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp₁, hp₂⟩ := hp
    obtain ⟨q', hq₁, hq₂⟩ := hq
    exact ⟨p' + q', by simp [hp₁, hq₁], by simp [hp₂, hq₂]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial n (L a), ?_, fun t => ?_⟩
    · intro k
      by_cases h : n = k <;> simp [Polynomial.coeff_monomial, h]
    · change _ = L (Polynomial.eval₂ (RingHom.id A) (algebraMap ℝ A t)
          (Polynomial.monomial n a))
      rw [Polynomial.eval_monomial, Polynomial.eval₂_monomial]
      simp only [RingHom.id_apply, ← map_pow]
      rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma curveEval_ext {p q : Polynomial A} (h : ∀ t : ℝ, curveEval t p = curveEval t q) :
    p = q := by
  ext k
  classical
  let b := Module.Basis.ofVectorSpace ℝ A
  apply b.repr.injective
  ext i
  obtain ⟨p', hp, hp'⟩ := curveEval_scalar p (b.coord i)
  obtain ⟨q', hq, hq'⟩ := curveEval_scalar q (b.coord i)
  have he : p' = q' := Polynomial.funext (fun t => by rw [hp', hq', h t])
  exact (hp k).symm.trans (he ▸ hq k)

lemma regular_line {ι : Type} {f : (ι → ℝ) → A} (hf : Regular f)
    (u w : ι → ℝ) :
    ∃ p : Polynomial A, ∀ t : ℝ, curveEval t p = f (fun i => u i + t * (w i - u i)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨q, a⟩, rfl⟩ := hf
    let q' : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (w i - u i)) q
    refine ⟨q'.map (algebraMap ℝ A) * Polynomial.C a, fun t => ?_⟩
    rw [map_mul, curveEval_lift, curveEval_C, ← Algebra.smul_def]
    congr 1
    change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C _ q) = _
    rw [MvPolynomial.eval₂_comp_left]
    have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
      ext c
      simp
    rw [hc]
    change MvPolynomial.eval ((Polynomial.evalRingHom t) ∘ _) q = _
    rw [show (Polynomial.evalRingHom t) ∘ (fun i =>
      Polynomial.C (u i) + Polynomial.X * Polynomial.C (w i - u i)) =
      (fun i => u i + t * (w i - u i)) by funext i; simp]
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg pf pg =>
    obtain ⟨p, hp⟩ := pf
    obtain ⟨q, hq⟩ := pg
    exact ⟨p + q, by simp [hp, hq]⟩
  | smul a f hf pf =>
    obtain ⟨p, hp⟩ := pf
    exact ⟨Polynomial.C (algebraMap ℝ A a) * p, by
      simp [hp, curveEval_C, Algebra.smul_def]⟩

end PolynomialCurve

section Representations

variable {n : ℕ}

-- The type synonym keeps group operations tied to the supplied group law.
def Points (n : ℕ) := Fin n → ℝ

def PolyMap (f : Points n → Points n) : Prop :=
  ∀ i, ∃ p : MvPolynomial (Fin n) ℝ, ∀ x, MvPolynomial.eval x p = f x i

lemma poly_const (a : Points n) : PolyMap (fun _ => a) :=
  fun i => ⟨MvPolynomial.C (a i), by simp⟩

lemma poly_id : PolyMap (fun x : Points n => x) :=
  fun i => ⟨MvPolynomial.X i, by simp⟩

variable [Group (Points n)]

lemma poly_mul {p : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hp : ∀ (x y : Points n) i, MvPolynomial.eval (Sum.elim x y) (p i) = (x * y) i)
    {f g : Points n → Points n} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun x => f x * g x) := by
  intro i
  apply regular_scalar
  have hr : Regular (fun z : (Fin n ⊕ Fin n) → ℝ => MvPolynomial.eval z (p i)) := by
    simpa using regular_atom (p i) (1 : ℝ)
  have hc := regular_comp hr (g := fun x => Sum.elim (f x) (g x))
    (fun j => Sum.recOn j hf hg)
  simpa only [hp] using hc

lemma poly_inv {p : Fin n → MvPolynomial (Fin n) ℝ}
    (hp : ∀ (x : Points n) i, MvPolynomial.eval x (p i) = x⁻¹ i)
    {f : Points n → Points n} (hf : PolyMap f) :
    PolyMap (fun x => (f x)⁻¹) := by
  intro i
  apply regular_scalar
  have hr : Regular (fun z : Fin n → ℝ => MvPolynomial.eval z (p i)) := by
    simpa using regular_atom (p i) (1 : ℝ)
  simpa only [hp] using regular_comp hr hf

variable {V : Type} [AddCommGroup V] [Module ℝ V]

abbrev Representation (n : ℕ) [Group (Points n)] (V : Type)
    [AddCommGroup V] [Module ℝ V] := Points n →* Module.End ℝ V

def RegularRep (ρ : Representation n V) : Prop :=
  ∀ v, Regular (fun g => ρ g v)

def Invariant (ρ : Representation n V) (W : Submodule ℝ V) : Prop :=
  ∀ g v, v ∈ W → ρ g v ∈ W

def Irreducible (ρ : Representation n V) : Prop :=
  ∀ W, Invariant ρ W → W = ⊥ ∨ W = ⊤

lemma regular_sum {ι : Type} {κ : Type} (s : Finset κ)
    (f : κ → (ι → ℝ) → V) (h : ∀ i ∈ s, Regular (f i)) :
    Regular (fun x => ∑ i ∈ s, f i x) := by
  convert Submodule.sum_mem (regularSpace ι V) h using 1
  funext x
  rw [Finset.sum_apply]

lemma regular_end [Module.Finite ℝ V] (ρ : Representation n V) (hρ : RegularRep ρ) :
    Regular (fun g => ρ g) := by
  classical
  let b := Module.finBasis ℝ V
  have he : ∀ g, ρ g = ∑ j, (b.coord j).smulRight (ρ g (b j)) := by
    intro g
    ext v
    simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul, ← map_sum,
      Module.Basis.coord_apply]
      using congrArg (ρ g) (b.sum_repr v).symm
  have hf : ∀ j : Fin (Module.finrank ℝ V),
      Regular (fun g => (b.coord j).smulRight (ρ g (b j))) := by
    intro j
    let L : V →ₗ[ℝ] Module.End ℝ V :=
      { toFun := (b.coord j).smulRight
        map_add' := by intro x y; ext z; simp [smul_add]
        map_smul' := by
          intro c x
          ext z
          change (b.coord j) z • (c • x) = c • ((b.coord j) z • x)
          exact smul_comm ((b.coord j) z) c x }
    exact regular_linear L (hρ (b j))
  convert regular_sum Finset.univ _ (fun j _ => hf j) using 1
  funext g
  exact he g

lemma unit_of_commuting [Module.Finite ℝ V] {ρ : Representation n V} (hs : Irreducible ρ)
    {a : Module.End ℝ V} (ha : a ≠ 0) (hc : ∀ g, Commute a (ρ g)) :
    IsUnit a := by
  have hi : Invariant ρ a.ker := by
    intro g v hv
    change a v = 0 at hv
    change a (ρ g v) = 0
    have h := LinearMap.congr_fun (hc g).eq v
    change a (ρ g v) = ρ g (a v) at h
    simpa only [hv, map_zero] using h
  have hk : a.ker = ⊥ := (hs a.ker hi).resolve_right (fun h => ha (LinearMap.ker_eq_top.mp h))
  have hj := LinearMap.ker_eq_bot.mp hk
  exact (Module.End.isUnit_iff a).mpr ⟨hj, LinearMap.injective_iff_surjective.mp hj⟩

lemma coeff_commuting {p : Polynomial (Module.End ℝ V)} {a : Module.End ℝ V}
    (hc : ∀ t : ℝ, Commute (curveEval t p) a) (k : ℕ) :
    Commute (p.coeff k) a := by
  have h : p * Polynomial.C a = Polynomial.C a * p := by
    apply curveEval_ext
    intro t
    simpa only [map_mul, curveEval_C] using (hc t).eq
  change p.coeff k * a = a * p.coeff k
  simpa only [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul] using
    congrArg (fun q : Polynomial (Module.End ℝ V) => q.coeff k) h

-- Along a line, invertibility of a nonzero leading coefficient forces degree zero.
lemma regular_commutant_const [Module.Finite ℝ V] [Nontrivial V]
    {ρ : Representation n V} (hs : Irreducible ρ)
    {f h : Points n → Module.End ℝ V} (hf : Regular f) (hh : Regular h)
    (hc : ∀ x g, Commute (f x) (ρ g)) (hm : ∀ x, f x * h x = 1) (u w : Points n) :
    f u = f w := by
  obtain ⟨p, hp⟩ := regular_line hf u w
  obtain ⟨q, hq⟩ := regular_line hh u w
  have hpq : p * q = 1 := by
    apply curveEval_ext
    intro t
    simpa only [map_mul, map_one, hp, hq] using hm (fun i => u i + t * (w i - u i))
  have hp0 : p ≠ 0 := by
    intro h
    simpa [h] using hpq
  have hq0 : q ≠ 0 := by
    intro h
    simpa [h] using hpq
  have hu : IsUnit p.leadingCoeff :=
    unit_of_commuting hs (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      (fun g => coeff_commuting (fun t => by rw [hp]; exact hc _ g) p.natDegree)
  have hneq : p.leadingCoeff * q.leadingCoeff ≠ 0 := by
    intro h
    apply Polynomial.leadingCoeff_ne_zero.mpr hq0
    apply hu.mul_left_cancel (b := q.leadingCoeff) (c := 0)
    simpa only [mul_zero] using h
  have hd := Polynomial.natDegree_mul' hneq
  rw [hpq, Polynomial.natDegree_one] at hd
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp (by omega : p.natDegree = 0)
  rw [← ha] at hp
  have h0 := hp 0
  have h1 := hp 1
  simp only [curveEval_C, zero_mul, add_zero] at h0
  rw [curveEval_C, show (fun i => u i + (1 : ℝ) * (w i - u i)) = w by
    funext i
    ring] at h1
  exact h0.symm.trans h1

end Representations

section InvariantSpaces

variable {n : ℕ} [Group (Points n)]
variable {V : Type} [AddCommGroup V] [Module ℝ V]

lemma irreducible_trivial [Module.Finite ℝ V] [Nontrivial V]
    [Group.IsNilpotent (Points n)]
    {ρ : Representation n V} (hs : Irreducible ρ) (hr : RegularRep ρ)
    (pm : ∀ {f g : Points n → Points n}, PolyMap f → PolyMap g →
      PolyMap (fun x => f x * g x))
    (pi : ∀ {f : Points n → Points n}, PolyMap f → PolyMap (fun x => (f x)⁻¹)) :
    ∀ x, ρ x = 1 := by
  have he := regular_end ρ hr
  -- Each upper central term acts in the commutant. The commutator with a fixed
  -- element of the next term varies polynomially and hence is constant.
  have hstep : ∀ k (a : Points n), a ∈ Subgroup.upperCentralSeries (Points n) k →
      ∀ g, Commute (ρ a) (ρ g) := by
    intro k
    induction k with
    | zero =>
      intro a ha g
      have ha' : a = 1 := by simpa [Subgroup.upperCentralSeries_zero] using ha
      simp [ha', Commute.one_left]
    | succ k ih =>
      intro a ha g
      let f : Points n → Points n := fun x => ⁅a, x⁆
      have hf : PolyMap f := by
        simpa only [f, commutatorElement_def] using
          pm (pm (pm (poly_const a) poly_id) (poly_const a⁻¹)) (pi poly_id)
      have hc : ∀ x y, Commute (ρ (f x)) (ρ y) := by
        intro x y
        apply ih _ _ y
        rw [Subgroup.upperCentralSeries, Subgroup.upperCentralSeriesAux.eq_2] at ha
        change ∀ y : Points n, ⁅a, y⁆ ∈ Subgroup.upperCentralSeries (Points n) k at ha
        exact ha x
      have hm : ∀ x, ρ (f x) * ρ ((f x)⁻¹) = 1 := by
        intro x
        rw [← map_mul, mul_inv_cancel, map_one]
      have h := regular_commutant_const hs (regular_comp he hf)
        (regular_comp he (pi hf)) hc hm g 1
      have h' : ρ ⁅a, g⁆ = 1 := by
        simpa [f, commutatorElement_def] using h
      show ρ a * ρ g = ρ g * ρ a
      rw [← map_mul, ← map_mul]
      calc
        ρ (a * g) = ρ (⁅a, g⁆ * (g * a)) := by
          congr 1
          simp [commutatorElement_def, mul_assoc]
        _ = ρ (g * a) := by simp [h']
  obtain ⟨k, hk⟩ := Group.IsNilpotent.nilpotent (G := Points n)
  have hc : ∀ x g, Commute (ρ x) (ρ g) :=
    fun x => hstep k x (by rw [hk]; trivial)
  intro x
  have hm : ∀ x : Points n, ρ x * ρ x⁻¹ = 1 := by
    intro x
    rw [← map_mul, mul_inv_cancel, map_one]
  simpa only [map_one] using
    regular_commutant_const hs he (regular_comp he (pi poly_id)) hc hm x 1

def restrictRep (ρ : Representation n V) (W : Submodule ℝ V) (hW : Invariant ρ W) :
    Representation n W where
  toFun g := (ρ g).restrict (hW g)
  map_one' := by
    ext v
    exact LinearMap.congr_fun (map_one ρ) v
  map_mul' x y := by
    ext v
    exact LinearMap.congr_fun (map_mul ρ x y) v

lemma restrict_regular (ρ : Representation n V) (hr : RegularRep ρ)
    (W : Submodule ℝ V) (hW : Invariant ρ W) : RegularRep (restrictRep ρ W hW) := by
  obtain ⟨U, hU⟩ := W.exists_isCompl
  intro v
  have h := regular_linear (W.projectionOnto U hU) (hr v.val)
  convert h using 1
  funext g
  exact (Submodule.projectionOnto_apply_left hU (restrictRep ρ W hW g v)).symm

def quotientRep (ρ : Representation n V) (W : Submodule ℝ V) (hW : Invariant ρ W) :
    Representation n (V ⧸ W) where
  toFun g := W.mapQ W (ρ g) (fun v hv => hW g v hv)
  map_one' := by
    apply LinearMap.ext
    intro q
    obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    change W.mkQ (ρ 1 v) = W.mkQ v
    rw [map_one]
    rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro q
    obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    change W.mkQ (ρ (x * y) v) = W.mkQ (ρ x (ρ y v))
    rw [map_mul]
    rfl

lemma quotient_regular (ρ : Representation n V) (hr : RegularRep ρ)
    (W : Submodule ℝ V) (hW : Invariant ρ W) : RegularRep (quotientRep ρ W hW) := by
  intro q
  obtain ⟨v, rfl⟩ := W.mkQ_surjective q
  exact regular_linear W.mkQ (hr v)

lemma fixed_vector [Module.Finite ℝ V] [Nontrivial V] [Group.IsNilpotent (Points n)]
    (ρ : Representation n V) (hr : RegularRep ρ)
    (pm : ∀ {f g : Points n → Points n}, PolyMap f → PolyMap g →
      PolyMap (fun x => f x * g x))
    (pi : ∀ {f : Points n → Points n}, PolyMap f → PolyMap (fun x => (f x)⁻¹)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  classical
  let P (k : ℕ) := ∃ S : Submodule ℝ V, Invariant ρ S ∧ S ≠ ⊥ ∧ Module.finrank ℝ S = k
  have hex : ∃ k, P k := ⟨_, ⊤, fun _ _ _ => trivial, top_ne_bot, rfl⟩
  obtain ⟨S, hS, hSb, hSd⟩ := Nat.find_spec hex
  let τ := restrictRep ρ S hS
  have hs : Irreducible τ := by
    intro U hU
    by_contra! h
    obtain ⟨hUb, hUt⟩ := h
    let T := U.map S.subtype
    have hmap : ∀ u : S, (u : V) ∈ T ↔ u ∈ U := by
      intro u
      constructor
      · rintro ⟨v, hv, he⟩
        exact (Subtype.ext he : v = u) ▸ hv
      · exact fun hu => ⟨u, hu, rfl⟩
    have hTb : T ≠ ⊥ := by
      intro ht
      apply hUb
      apply le_antisymm _ bot_le
      intro u hu
      have hu' := (hmap u).mpr hu
      rw [ht, Submodule.mem_bot] at hu'
      exact (Submodule.mem_bot ℝ).mpr (Subtype.ext hu')
    have hTlt : T < S := by
      apply lt_of_le_of_ne
      · rintro v ⟨u, hu, rfl⟩
        exact u.property
      · intro ht
        apply hUt
        apply top_unique
        intro u hu
        have hu' : (u : V) ∈ T := by rw [ht]; exact u.property
        exact (hmap u).mp hu'
    have hTi : Invariant ρ T := by
      intro g v hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact (hmap (τ g u)).mpr (hU g u hu)
    have hle : Nat.find hex ≤ Module.finrank ℝ T :=
      Nat.find_min' hex (show P (Module.finrank ℝ T) from ⟨T, hTi, hTb, rfl⟩)
    have hlt : Module.finrank ℝ T < Module.finrank ℝ S :=
      Submodule.finrank_lt_finrank_of_lt hTlt
    omega
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hSb
  have ht := irreducible_trivial hs (restrict_regular ρ hr S hS) pm pi
  obtain ⟨v, hv⟩ := exists_ne (0 : S)
  refine ⟨v.val, fun h => hv (Subtype.ext h), fun g => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun (ht g) v)

end InvariantSpaces

section OrderedBasis

variable {n : ℕ} [Group (Points n)] [Group.IsNilpotent (Points n)]
set_option maxHeartbeats 600000 in
lemma ordered_basis
    (pm : ∀ {f g : Points n → Points n}, PolyMap f → PolyMap g → PolyMap (fun x => f x * g x))
    (pi : ∀ {f : Points n → Points n}, PolyMap f → PolyMap (fun x => (f x)⁻¹))
    (k : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V],
    Module.finrank ℝ V = k → ∀ ρ : Representation n V, RegularRep ρ →
      ∃ (m : ℕ) (b : Module.Basis (Fin m) ℝ V), ∀ (x : Points n) (i j : Fin m),
        j ≤ i → b.repr (ρ x (b j)) i = b.repr (b j) i := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ _ hk ρ hr
    by_cases hz : k = 0
    · let b := (Module.finBasis ℝ V).reindex (finCongr (hk.trans hz))
      exact ⟨0, b, fun _ i => i.elim0⟩
    haveI : Nontrivial V := by
      by_contra! h
      exact hz (hk.symm.trans (Module.finrank_zero_iff.mpr h))
    obtain ⟨v, hv, hfix⟩ := fixed_vector ρ hr pm pi
    let W : Submodule ℝ V := ℝ ∙ v
    have hvW : v ∈ W := Submodule.subset_span (by simp)
    have hW : Invariant ρ W := by
      intro g z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [map_smul, hfix]
      exact W.smul_mem c hvW
    have hW0 : W ≠ ⊥ := by
      intro h
      exact hv ((Submodule.mem_bot ℝ).mp (h ▸ hvW))
    have hW' : 0 < Module.finrank ℝ W := Nat.pos_of_ne_zero
      (fun h => hW0 (Submodule.finrank_eq_zero.mp h))
    have hq : Module.finrank ℝ (V ⧸ W) < k := by
      have := Submodule.finrank_quotient_add_finrank W
      omega
    let τ := quotientRep ρ W hW
    obtain ⟨m, b, hb⟩ := ih _ hq (V ⧸ W) rfl τ (quotient_regular ρ hr W hW)
    choose w hw using (fun i : Fin m => W.mkQ_surjective (b i))
    let s : (V ⧸ W) →ₗ[ℝ] V := b.constr ℝ w
    have hs (q : V ⧸ W) : W.mkQ (s q) = q := by
      have he : W.mkQ.comp s = LinearMap.id := by
        apply b.ext
        intro i
        simp [s, hw]
      exact LinearMap.congr_fun he q
    let F : (ℝ × (V ⧸ W)) →ₗ[ℝ] V :=
      { toFun := fun p => p.1 • v + s p.2
        map_add' := by intro x y; simp [add_smul]; abel
        map_smul' := by intro c x; simp [smul_add, smul_smul] }
    have hQF (p : ℝ × (V ⧸ W)) : W.mkQ (F p) = p.2 := by
      change W.mkQ (p.1 • v + s p.2) = p.2
      have h := (Submodule.Quotient.mk_eq_zero W).mpr hvW
      simp only [map_add, map_smul, hs, show W.mkQ v = 0 from h, smul_zero, zero_add]
    let E : (ℝ × (V ⧸ W)) ≃ₗ[ℝ] V := LinearEquiv.ofBijective F
      ⟨by
        intro x y he
        have hxy : x.2 = y.2 := by simpa only [hQF] using congrArg W.mkQ he
        have h' : x.1 • v + s x.2 = y.1 • v + s y.2 := he
        rw [hxy, add_left_inj] at h'
        apply Prod.ext _ hxy
        by_contra hne
        have hz' : (x.1 - y.1) • v = 0 := by rw [sub_smul, h', sub_self]
        exact (smul_ne_zero (sub_ne_zero.mpr hne) hv) hz',
       by
        intro z
        have hz' : z - s (W.mkQ z) ∈ W := by
          apply (Submodule.Quotient.mk_eq_zero W).mp
          change W.mkQ (z - s (W.mkQ z)) = 0
          rw [map_sub, hs, sub_self]
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz'
        refine ⟨(c, W.mkQ z), ?_⟩
        change c • v + s (W.mkQ z) = z
        rw [hc, sub_add_cancel]⟩
    let I : Fin 1 ⊕ Fin m ≃ Fin (1 + m) := finSumFinEquiv
    let B : Module.Basis (Fin (1 + m)) ℝ V :=
      (((Module.Basis.singleton (Fin 1) ℝ).prod b).map E).reindex I
    have hL (i : Fin 1) : B (I (Sum.inl i)) = v := by
      simp only [B, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, Module.Basis.singleton_apply,
        LinearMap.inl_apply]
      change (1 : ℝ) • v + s 0 = v
      simp
    have hR (i : Fin m) : W.mkQ (B (I (Sum.inr i))) = b i := by
      simp only [B, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
      exact hQF (0, b i)
    have hcoord (i : Fin m) (z : V) :
        B.repr z (I (Sum.inr i)) = b.repr (W.mkQ z) i := by
      have he : B.coord (I (Sum.inr i)) = (b.coord i).comp W.mkQ := by
        apply B.ext
        intro j
        obtain ⟨j, rfl⟩ := I.surjective j
        cases j with
        | inl j =>
          have hvq : W.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hvW
          change B.repr (B (I (Sum.inl j))) (I (Sum.inr i)) =
            b.repr (W.mkQ (B (I (Sum.inl j)))) i
          rw [Module.Basis.repr_self, Finsupp.single_apply, hL, hvq, map_zero]
          simp [I.injective.eq_iff]
        | inr j =>
          simp [Module.Basis.coord_apply, hR, Finsupp.single_apply, I.injective.eq_iff]
      exact LinearMap.congr_fun he z
    refine ⟨1 + m, B, fun x i j hij => ?_⟩
    obtain ⟨j, rfl⟩ := I.surjective j
    cases j with
    | inl j => rw [hL, hfix]
    | inr j =>
      obtain ⟨i, rfl⟩ := I.surjective i
      cases i with
      | inl i =>
        change finSumFinEquiv (Sum.inr j) ≤ finSumFinEquiv (Sum.inl i) at hij
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hij
        have h : (1 + (j : ℕ)) ≤ (i : ℕ) := hij
        omega
      | inr i =>
        have hij' : j ≤ i := by
          change finSumFinEquiv (Sum.inr j) ≤ finSumFinEquiv (Sum.inr i) at hij
          rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right] at hij
          have h : (1 + (j : ℕ)) ≤ (1 + (i : ℕ)) := hij
          exact Nat.le_of_add_le_add_left h
        rw [hcoord, hcoord]
        have h : W.mkQ (ρ x (B (I (Sum.inr j)))) = τ x (b j) := by
          rw [← hR j]
          rfl
        rw [h, hR]
        exact hb x i j hij'

end OrderedBasis

section Translation

variable (n : ℕ) [Group (Points n)]

def translate (g : Points n) : (Points n → ℝ) →ₗ[ℝ] (Points n → ℝ) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinateTranslate (i : Fin n) (g : Points n) : Points n → ℝ :=
  fun x => (x * g) i

def translationSpace : Submodule ℝ (Points n → ℝ) :=
  Submodule.span ℝ ({1} ∪ Set.range fun ig : Fin n × Points n =>
    coordinateTranslate n ig.1 ig.2)

lemma const_mem_translation : (1 : Points n → ℝ) ∈ translationSpace n :=
  Submodule.subset_span (Or.inl rfl)

lemma coordinate_mem_translation (i : Fin n) (g : Points n) :
    coordinateTranslate n i g ∈ translationSpace n :=
  Submodule.subset_span (Or.inr ⟨(i, g), rfl⟩)

lemma translate_mem (g : Points n) {f : Points n → ℝ} (hf : f ∈ translationSpace n) :
    translate n g f ∈ translationSpace n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with (h | ⟨⟨i, h⟩, rfl⟩)
    · obtain rfl : f = 1 := h
      exact const_mem_translation n
    · convert coordinate_mem_translation n i (g * h) using 1
      funext x
      exact congrArg (fun y : Points n => y i) (mul_assoc x g h)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f₁ f₂ h₁ h₂ p₁ p₂ => rw [map_add]; exact Submodule.add_mem _ p₁ p₂
  | smul a f hf pf => rw [map_smul]; exact Submodule.smul_mem _ _ pf

def translationRep : Representation n (translationSpace n) where
  toFun g := (translate n g).restrict (fun _ => translate_mem n g)
  map_one' := by
    ext f x
    change f.val (x * 1) = f.val x
    rw [mul_one]
  map_mul' g h := by
    ext f x
    change f.val (x * (g * h)) = f.val ((x * g) * h)
    rw [mul_assoc]

variable {n}

lemma translation_curry
    {p : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hp : ∀ (x y : Points n) i, MvPolynomial.eval (Sum.elim x y) (p i) = (x * y) i)
    (i : Fin n) : Regular (coordinateTranslate n i) := by
  have h : (coordinateTranslate n i : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) =
      (fun y x => MvPolynomial.eval (Sum.elim x y) (p i)) := by
    funext y x
    exact (hp x y i).symm
  exact (congrArg (fun f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ => Regular f) h).mpr
    (regular_curry (p i))

lemma translation_finite
    {p : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hp : ∀ (x y : Points n) i, MvPolynomial.eval (Sum.elim x y) (p i) = (x * y) i) :
    Module.Finite ℝ (translationSpace n) := by
  classical
  choose s hs using fun i => regular_range_finite (translation_curry hp i)
  let t : Finset (Points n → ℝ) := insert 1 (Finset.univ.biUnion s)
  let U := Submodule.span ℝ (t : Set (Points n → ℝ))
  haveI : Module.Finite ℝ U := Module.Finite.span_of_finite ℝ t.finite_toSet
  have hle : translationSpace n ≤ U := by
    apply Submodule.span_le.mpr
    rintro f (h | ⟨⟨i, g⟩, rfl⟩)
    · obtain rfl : f = 1 := h
      exact Submodule.subset_span (by simp [t])
    · apply Submodule.span_mono _ (hs i g)
      intro a ha
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

lemma translation_regular
    {p : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hp : ∀ (x y : Points n) i, MvPolynomial.eval (Sum.elim x y) (p i) = (x * y) i) :
    RegularRep (translationRep n) := by
  have hfun (f : Points n → ℝ) (hf : f ∈ translationSpace n) :
      Regular (fun g => translate n g f) := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (h | ⟨⟨i, h⟩, rfl⟩)
      · obtain rfl : f = 1 := h
        convert regular_const (ι := Fin n) (1 : Points n → ℝ) using 1 <;> rfl
      · have hc := regular_comp (translation_curry hp i) (poly_mul hp poly_id (poly_const h))
        convert hc using 1
        funext g x
        exact congrArg (fun y : Points n => y i) (mul_assoc x g h)
    | zero =>
      simp only [map_zero]
      convert (regularSpace (Fin n) (Points n → ℝ)).zero_mem using 1 <;> rfl
    | add f₁ f₂ h₁ h₂ p₁ p₂ =>
      simp only [map_add]
      convert (regularSpace (Fin n) (Points n → ℝ)).add_mem p₁ p₂ using 1 <;> rfl
    | smul a f hf pf =>
      simp only [map_smul]
      convert (regularSpace (Fin n) (Points n → ℝ)).smul_mem a pf using 1 <;> rfl
  obtain ⟨U, hU⟩ := (translationSpace n).exists_isCompl
  intro v
  have h := regular_linear ((translationSpace n).projectionOnto U hU) (hfun v.val v.property)
  convert h using 1
  funext g
  exact (Submodule.projectionOnto_apply_left hU (translationRep n g v)).symm

lemma translation_nontrivial : Nontrivial (translationSpace n) := by
  refine ⟨⟨⟨1, const_mem_translation n⟩, 0, ?_⟩⟩
  intro h
  have h' := congrArg (fun v : translationSpace n => v.val (1 : Points n)) h
  exact one_ne_zero (show (1 : ℝ) = 0 from h')

end Translation

section MatrixEntries

variable {n m : ℕ} [Group (Points n)]

set_option maxHeartbeats 600000 in
lemma embedding_of_basis (b : Module.Basis (Fin m) ℝ (translationSpace n))
    (hr : RegularRep (translationRep n))
    (hb : ∀ (x : Points n) (i j : Fin m), j ≤ i →
      b.repr (translationRep n x (b j)) i = b.repr (b j) i) :
    HasUnitriangularEmbedding n m (inferInstance : Group (Points n)) := by
  classical
  let ρ := translationRep n
  let A (x : Points n) := LinearMap.toMatrix b b (ρ x)
  have he : ∀ i j, ∃ p : MvPolynomial (Fin n) ℝ, ∀ x, MvPolynomial.eval x p = A x i j := by
    intro i j
    apply regular_scalar
    simpa only [A, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
      regular_linear (b.coord i) (hr (b j))
  choose entry hentry using he
  have hA (x : Fin n → ℝ) : matrixMap entry x = A x := by
    ext i j
    exact hentry i j x
  let L : translationSpace n →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (1 : Points n)).comp (translationSpace n).subtype
  let c (i : Fin n) : translationSpace n :=
    ⟨coordinateTranslate n i 1, coordinate_mem_translation n i 1⟩
  have hrec (x : Points n) (i : Fin n) : L (ρ x (c i)) = x i := by
    change (((1 : Points n) * x) * 1) i = x i
    rw [one_mul, mul_one]
  -- Recover a coordinate by evaluating its translated function at the group identity.
  let recover (i : Fin n) : MvPolynomial (Fin m × Fin m) ℝ :=
    ∑ j, MvPolynomial.C (b.repr (c i) j) *
      ∑ k, MvPolynomial.C (L (b k)) * MvPolynomial.X (k, j)
  refine ⟨entry, recover, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hA]
    constructor
    · intro i j hij
      change j < i at hij
      rw [show A x i j = b.repr (ρ x (b j)) i from LinearMap.toMatrix_apply ..,
        hb x i j hij.le, Module.Basis.repr_self, Finsupp.single_apply]
      simp [hij.ne]
    · intro i
      rw [show A x i i = b.repr (ρ x (b i)) i from LinearMap.toMatrix_apply ..,
        hb x i i le_rfl, Module.Basis.repr_self, Finsupp.single_apply]
      simp
  · calc
      matrixMap entry _ = A (1 : Points n) := hA (1 : Points n)
      _ = 1 := by
        change LinearMap.toMatrix b b (ρ 1) = 1
        rw [map_one]
        exact LinearMap.toMatrix_one b
  · intro x y
    let u : Points n := x
    let v : Points n := y
    let w : Points n := u * v
    calc
      matrixMap entry _ = A w := hA w
      _ = A x * A y := by
        change LinearMap.toMatrix b b (ρ (u * v)) = A u * A v
        rw [map_mul, LinearMap.toMatrix_mul]
      _ = matrixMap entry x * matrixMap entry y :=
        congrArg₂ (· * ·) (hA x).symm (hA y).symm
  · intro x i
    simp only [recover, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hA]
    have hinner (j : Fin m) : ∑ k, L (b k) * A x k j = L (ρ x (b j)) := by
      rw [← b.sum_repr (ρ x (b j)), map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, smul_eq_mul, mul_comm]
      simp only [A, LinearMap.toMatrix_apply]
    simp only [hinner]
    calc
      _ = L (ρ x (∑ j, b.repr (c i) j • b j)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = x i := by rw [b.sum_repr]; exact hrec x i

end MatrixEntries
end OMA.Mo477448

open OMA.Mo477448

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_477448.main := by
  intro n groupLaw hp hn
  letI : Group (Points n) := groupLaw
  letI : Group.IsNilpotent (Points n) := hn
  obtain ⟨p, q, hp, hq⟩ := hp
  letI : Module.Finite ℝ (translationSpace n) := translation_finite hp
  letI : Nontrivial (translationSpace n) := translation_nontrivial
  have hr := translation_regular hp
  obtain ⟨m, b, hb⟩ := ordered_basis (poly_mul hp) (poly_inv hq) _
    (translationSpace n) rfl (translationRep n) hr
  have hm : 0 < m := by
    have h := Module.finrank_pos (R := ℝ) (M := translationSpace n)
    rwa [Module.finrank_eq_card_basis b, Fintype.card_fin] at h
  exact ⟨m, hm, embedding_of_basis b hr hb⟩
