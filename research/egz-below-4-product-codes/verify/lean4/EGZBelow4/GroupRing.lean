module

public import EGZBelow4.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace EGZBelow4

open Finset

/-!
# Group-Ring Nilpotency (Lemma 2.1) and Elementary-Symmetric Cancellation (Lemma 2.2)

This module proves:
- **Lemma 2.1 (`lem:ring`)**: For a finite abelian `p`-group `G = Pi i : Fin n, ZMod (p ^ e i)`:
  (a) `T_i^{q_i} = 0`, inducing the exact `F_p`-algebra isomorphism
      `F_p[G] ≃ₐ[F_p] F_p[T_1, ..., T_n] / (T_1^{q_1}, ..., T_n^{q_n})`
      with reduced basis `{T^alpha : 0 <= alpha_i < q_i}`.
  (b) Binomial expansion `X^a = sum_alpha B_alpha(a) T^alpha` with
      `B_alpha(a) = prod_i choose(a_i, alpha_i) mod p`.
  (c) Exact basis of `J^d`, `finrank(R / J^d) = B(d - 1)`, sharp nilpotency `J^S != 0`,
      `J^{S + 1} = 0`, minimal `d = floor(S / L) + 1` for `(J^d)^L = 0`, and tightness via
      explicit degree-`(d - 1)` reduced monomials.
- **Lemma 2.2 (`lem:hz`)**: Han-Zhang elementary-symmetric shift identity
  `e_L(u + y_1, ..., u + y_M) = sum_{j=0}^L choose(M - j, L - j) u^{L - j} e_j(y_1, ..., y_M)`
  in any commutative semiring, plus the exact modulo-`p` evaluation at `L = Q = p^e`, `M = 2Q - 1`.
-/

section GroupRingGeneral

/-- The group ring `F_p[G] = AddMonoidAlgebra (ZMod p) G`. -/
abbrev GroupRing (p : ℕ) (G : Type*) := AddMonoidAlgebra (ZMod p) G

/-- Group basis element `X^a = single a 1` in `F_p[G]`. -/
noncomputable def Xbasis {p : ℕ} {G : Type*} [AddCommGroup G] (a : G) : GroupRing p G :=
  AddMonoidAlgebra.single a 1

lemma Xbasis_zero {p : ℕ} {G : Type*} [AddCommGroup G] :
    (Xbasis (0 : G) : GroupRing p G) = 1 := rfl

lemma Xbasis_add {p : ℕ} {G : Type*} [AddCommGroup G] (a b : G) :
    (Xbasis (a + b) : GroupRing p G) = Xbasis a * Xbasis b := by
  simp [Xbasis]

lemma Xbasis_nsmul {p : ℕ} {G : Type*} [AddCommGroup G] (k : ℕ) (a : G) :
    (Xbasis (k • a) : GroupRing p G) = (Xbasis a) ^ k := by
  simp [Xbasis, AddMonoidAlgebra.single_pow]

lemma Xbasis_sum {p : ℕ} {G ι : Type*} [AddCommGroup G] (s : Finset ι) (f : ι → G) :
    (Xbasis (∑ i ∈ s, f i) : GroupRing p G) = ∏ i ∈ s, Xbasis (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Xbasis_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Xbasis_add, ih]

lemma eq_sum_Xbasis {p : ℕ} {G : Type*} [AddCommGroup G] (x : GroupRing p G) :
    x = ∑ g ∈ x.coeff.support, x.coeff g • Xbasis g := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  unfold Finsupp.sum Xbasis
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Augmentation algebra homomorphism `F_p[G] →ₐ[F_p] F_p` sending `X^a ↦ 1`. -/
noncomputable def augHom (p : ℕ) (G : Type*) [AddCommGroup G] :
    GroupRing p G →ₐ[ZMod p] ZMod p :=
  AddMonoidAlgebra.lift (ZMod p) (ZMod p) G 1

@[simp]
lemma augHom_Xbasis {p : ℕ} {G : Type*} [AddCommGroup G] (a : G) :
    augHom p G (Xbasis a) = 1 := by
  simp [augHom, Xbasis]

lemma augHom_apply {p : ℕ} {G : Type*} [AddCommGroup G] (x : GroupRing p G) :
    augHom p G x = ∑ g ∈ x.coeff.support, x.coeff g := by
  conv_lhs => rw [eq_sum_Xbasis x]
  simp [map_sum]

/-- Characteristic-`p` instance on `F_p[G]`. -/
instance charP_groupRing (p : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G] :
    CharP (GroupRing p G) p :=
  charP_of_injective_ringHom (f := algebraMap (ZMod p) (GroupRing p G))
    (fun a b h => by
      have := congrArg (augHom p G) h
      simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using this) p

/-- Frobenius power of an element supported on `Q`-torsion elements equals `(aug x)^Q • 1`. -/
lemma groupRing_pow_eq_aug_pow {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    (e : ℕ) (x : GroupRing p G) (htors : ∀ g ∈ x.coeff.support, (p ^ e) • g = 0) :
    x ^ (p ^ e) = ((augHom p G x) ^ (p ^ e)) • (1 : GroupRing p G) := by
  conv_lhs => rw [eq_sum_Xbasis x]
  rw [sum_pow_char_pow (p := p)]
  have hterm : ∀ g ∈ x.coeff.support,
      (x.coeff g • Xbasis g) ^ (p ^ e) = (x.coeff g ^ (p ^ e)) • (1 : GroupRing p G) := by
    intro g hg
    rw [smul_pow, ← Xbasis_nsmul, htors g hg, Xbasis_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  rw [augHom_apply, sum_pow_char_pow (p := p)]

lemma groupRing_pow_eq_one_of_aug_one {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    (e : ℕ) (x : GroupRing p G) (haug : augHom p G x = 1)
    (htors : ∀ g ∈ x.coeff.support, (p ^ e) • g = 0) :
    x ^ (p ^ e) = 1 := by
  rw [groupRing_pow_eq_aug_pow e x htors, haug, one_pow, one_smul]

/-- Standard `ZMod p`-basis `{X^a : a in G}` of `F_p[G]`. -/
noncomputable def Xbasis_basis (p : ℕ) (G : Type*) [AddCommGroup G] :
    Module.Basis G (ZMod p) (GroupRing p G) :=
  AddMonoidAlgebra.basis G (ZMod p)

lemma finrank_groupRing (p : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G] [Fintype G] :
    Module.finrank (ZMod p) (GroupRing p G) = Fintype.card G := by
  rw [Module.finrank_eq_card_basis (Xbasis_basis p G)]

end GroupRingGeneral

section MixedPGroup

variable {p n : ℕ}

/-- Coordinate orders `q_i = p^(e_i)` for a mixed `p`-group. -/
def qOf (p : ℕ) {n : ℕ} (e : Fin n → ℕ) : Fin n → ℕ :=
  fun i => p ^ e i

/-- Mixed abelian `p`-group `Pi i : Fin n, ZMod (p^(e_i))`. -/
abbrev PGroup (p : ℕ) {n : ℕ} (e : Fin n → ℕ) :=
  ∀ i : Fin n, ZMod (p ^ e i)

lemma qOf_pos (hp : 0 < p) (e : Fin n → ℕ) (i : Fin n) : 0 < qOf p e i :=
  pow_pos hp (e i)

lemma card_PGroup (hp : 0 < p) (e : Fin n → ℕ) :
    have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp (e i)).ne'⟩
    Fintype.card (PGroup p e) = ∏ i : Fin n, qOf p e i := by
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp (e i)).ne'⟩
  simp [PGroup, qOf, ZMod.card]

/-- Coordinate group generator `X_i = X^(e_i)` in `F_p[PGroup p e]`. -/
noncomputable def Xgen (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i : Fin n) :
    GroupRing p (PGroup p e) :=
  Xbasis (Pi.single i (1 : ZMod (p ^ e i)))

/-- Augmentation generator `T_i = X_i - 1` in `F_p[PGroup p e]`. -/
noncomputable def Tgen (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i : Fin n) :
    GroupRing p (PGroup p e) :=
  Xgen p e i - 1

/-- Monomial `T^alpha = prod_i T_i^(alpha_i)` in `F_p[PGroup p e]`. -/
noncomputable def Tmonom (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (α : Fin n → ℕ) :
    GroupRing p (PGroup p e) :=
  ∏ i : Fin n, (Tgen p e i) ^ (α i)

/-- Augmentation ideal `J = (T_1, ..., T_n)` of `F_p[PGroup p e]`. -/
noncomputable def augIdeal (p : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    Ideal (GroupRing p (PGroup p e)) :=
  Ideal.span (Set.range (Tgen p e))

/-- Binomial expansion coefficient `B_alpha(a) = prod_i choose(a_i, alpha_i) mod p`. -/
def Bcoeff (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (a : PGroup p e) (α : Fin n → ℕ) : ZMod p :=
  ∏ i : Fin n, (((a i).val.choose (α i) : ℕ) : ZMod p)

/-- Relations ideal `(T_1^{q_1}, ..., T_n^{q_n})` in `F_p[T_1, ..., T_n]`. -/
noncomputable def relIdeal (p : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    Ideal (MvPolynomial (Fin n) (ZMod p)) :=
  Ideal.span (Set.range fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e i))

/-- Lemma 2.1(a), nilpotency of generators: `T_i^{q_i} = 0`. -/
theorem Tgen_pow_eq_zero [Fact p.Prime] (e : Fin n → ℕ) (i : Fin n) :
    (Tgen p e i) ^ (p ^ e i) = 0 := by
  unfold Tgen
  rw [sub_pow_char_pow (p := p), one_pow]
  have hX : (Xgen p e i) ^ (p ^ e i) = 1 := by
    unfold Xgen
    rw [← Xbasis_nsmul]
    have h0 : (p ^ e i) • (Pi.single i (1 : ZMod (p ^ e i)) : PGroup p e) = 0 := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp
      · simp [Pi.single_eq_of_ne hji]
    rw [h0, Xbasis_zero]
  rw [hX, sub_self]

lemma Tmonom_eq_zero_of_not_mem [Fact p.Prime] (e : Fin n → ℕ) {α : Fin n → ℕ}
    (hα : α ∉ redExpBox (qOf p e)) :
    Tmonom p e α = 0 := by
  rw [mem_redExpBox] at hα
  push Not at hα
  rcases hα with ⟨i, hi⟩
  unfold Tmonom
  have hzero : (Tgen p e i) ^ (α i) = 0 := by
    have hsplit : α i = p ^ e i + (α i - p ^ e i) := by
      unfold qOf at hi
      omega
    rw [hsplit, pow_add, Tgen_pow_eq_zero, zero_mul]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

lemma Tmonom_mul [Fact p.Prime] (e : Fin n → ℕ) (α β : Fin n → ℕ) :
    Tmonom p e α * Tmonom p e β = Tmonom p e (fun i => α i + β i) := by
  unfold Tmonom
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add]

lemma Tmonom_zero (e : Fin n → ℕ) :
    Tmonom p e (fun _ => 0) = 1 := by
  simp [Tmonom]

lemma Tmonom_single (e : Fin n → ℕ) (i : Fin n) :
    Tmonom p e (Pi.single i 1) = Tgen p e i := by
  unfold Tmonom
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro h
    exact (h (Finset.mem_univ i)).elim

lemma Xbasis_eq_prod_Xgen [Fact p.Prime] (e : Fin n → ℕ) (a : PGroup p e) :
    (Xbasis a : GroupRing p (PGroup p e)) = ∏ i : Fin n, (Xgen p e i) ^ (a i).val := by
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
  have hsum : a = ∑ i : Fin n, (a i).val • (Pi.single i (1 : ZMod (p ^ e i)) : PGroup p e) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  conv_lhs => rw [hsum]
  rw [Xbasis_sum]
  refine Finset.prod_congr rfl fun i _ => Xbasis_nsmul (a i).val _

lemma prod_smul_alg {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (s : Finset ι) (c : ι → R) (x : ι → A) :
    ∏ i ∈ s, c i • x i = (∏ i ∈ s, c i) • ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih,
      smul_mul_smul_comm]

/-- Lemma 2.1(b): Exact binomial expansion `X^a = sum_{alpha in redExpBox} B_alpha(a) • T^alpha`. -/
theorem Xbasis_eq_sum_Tmonom [Fact p.Prime] (e : Fin n → ℕ) (a : PGroup p e) :
    (Xbasis a : GroupRing p (PGroup p e)) =
      ∑ α ∈ redExpBox (qOf p e), Bcoeff p e a α • Tmonom p e α := by
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
  rw [Xbasis_eq_prod_Xgen]
  have hfactor : ∀ i : Fin n,
      (Xgen p e i) ^ (a i).val =
        ∑ k ∈ Finset.range (qOf p e i),
          (((a i).val.choose k : ℕ) : ZMod p) • (Tgen p e i) ^ k := by
    intro i
    have hXT : Xgen p e i = Tgen p e i + 1 := by
      unfold Tgen
      ring
    rw [hXT, add_pow]
    have hlt : (a i).val < qOf p e i := ZMod.val_lt (a i)
    have hsub : Finset.range ((a i).val + 1) ⊆ Finset.range (qOf p e i) :=
      Finset.range_mono (Nat.succ_le_of_lt hlt)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Algebra.smul_def, mul_comm]
    · intro k _ hk
      have hgt : (a i).val < k := by
        simp only [Finset.mem_range] at hk
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  calc
    ∏ i : Fin n, (Xgen p e i) ^ (a i).val
        = ∏ i : Fin n, ∑ k ∈ Finset.range (qOf p e i),
            (((a i).val.choose k : ℕ) : ZMod p) • (Tgen p e i) ^ k :=
      Finset.prod_congr rfl fun i _ => hfactor i
    _ = ∑ α ∈ redExpBox (qOf p e),
          ∏ i : Fin n, (((a i).val.choose (α i) : ℕ) : ZMod p) • (Tgen p e i) ^ (α i) := by
      unfold redExpBox
      exact Finset.prod_univ_sum (t := fun i => Finset.range (qOf p e i))
        (f := fun i k => (((a i).val.choose k : ℕ) : ZMod p) • (Tgen p e i) ^ k)
    _ = ∑ α ∈ redExpBox (qOf p e), Bcoeff p e a α • Tmonom p e α := by
      refine Finset.sum_congr rfl fun α _ => ?_
      unfold Bcoeff Tmonom
      exact prod_smul_alg Finset.univ _ _

/-- Lemma 2.1(a): Exact `F_p`-algebra isomorphism
`F_p[G] ≃ₐ[F_p] F_p[T_1, ..., T_n] / (T_1^{q_1}, ..., T_n^{q_n})`. -/
noncomputable def groupRingEquiv [Fact p.Prime] (e : Fin n → ℕ) :
    GroupRing p (PGroup p e) ≃ₐ[ZMod p]
      MvPolynomial (Fin n) (ZMod p) ⧸ relIdeal p e := by
  have hp : p.Prime := Fact.out
  haveI : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp.pos (e i)).ne'⟩
  let Q := MvPolynomial (Fin n) (ZMod p) ⧸ relIdeal p e
  let mkQ : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] Q := Ideal.Quotient.mkₐ (ZMod p) (relIdeal p e)
  let t : Fin n → Q := fun i => mkQ (MvPolynomial.X i)
  have ht_pow : ∀ i, t i ^ (p ^ e i) = 0 := by
    intro i
    change mkQ (MvPolynomial.X i ^ (p ^ e i)) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hQ_nontriv : Nontrivial Q := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h01
    have h1 : (1 : MvPolynomial (Fin n) (ZMod p)) ∈ relIdeal p e := by
      have : mkQ 1 = mkQ 0 := h01.symm
      rw [map_zero] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have hker : relIdeal p e ≤ RingHom.ker (MvPolynomial.eval (0 : Fin n → ZMod p)) := by
      rw [relIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, zero_pow (pow_pos hp.pos (e i)).ne']
    have := hker h1
    simp [RingHom.mem_ker] at this
  haveI : Nontrivial Q := hQ_nontriv
  haveI : CharP Q p := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod p) Q)) p
  have hu_pow : ∀ i, (1 + t i) ^ (p ^ e i) = 1 := by
    intro i
    rw [add_pow_char_pow (p := p), one_pow, ht_pow i, add_zero]
  have hu_mod : ∀ (i : Fin n) (a b : ℕ), a ≡ b [MOD p ^ e i] → (1 + t i) ^ a = (1 + t i) ^ b := by
    intro i a b hab
    have hrem : ∀ k : ℕ, (1 + t i) ^ k = (1 + t i) ^ (k % p ^ e i) := by
      intro k
      conv_lhs => rw [← Nat.mod_add_div k (p ^ e i)]
      rw [pow_add, pow_mul, hu_pow i, one_pow, mul_one]
    rw [hrem a, hrem b, hab]
  let psiMon : Multiplicative (PGroup p e) →* Q :=
    { toFun := fun g => ∏ i : Fin n, (1 + t i) ^ (Multiplicative.toAdd g i).val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add]
        apply hu_mod i
        change (Multiplicative.toAdd x i + Multiplicative.toAdd y i).val ≡
          (Multiplicative.toAdd x i).val + (Multiplicative.toAdd y i).val [MOD p ^ e i]
        rw [ZMod.val_add]
        exact Nat.mod_modEq _ _ }
  let psi : GroupRing p (PGroup p e) →ₐ[ZMod p] Q := AddMonoidAlgebra.lift (ZMod p) Q (PGroup p e) psiMon
  let phi0 : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] GroupRing p (PGroup p e) :=
    MvPolynomial.aeval (Tgen p e)
  have hphi0_ker : ∀ f ∈ relIdeal p e, phi0 f = 0 := by
    intro f hf
    have hle : relIdeal p e ≤ RingHom.ker phi0.toRingHom := by
      rw [relIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, phi0, Tgen_pow_eq_zero]
    exact hle hf
  let phi : Q →ₐ[ZMod p] GroupRing p (PGroup p e) :=
    Ideal.Quotient.liftₐ (relIdeal p e) phi0 hphi0_ker
  have hphi_t : ∀ i, phi (t i) = Tgen p e i := fun i => by
    change phi0 (MvPolynomial.X i) = Tgen p e i
    simp [phi0]
  have hpsi_X : ∀ i, psi (Xgen p e i) = 1 + t i := by
    intro i
    unfold Xgen Xbasis psi
    rw [AddMonoidAlgebra.lift_single, one_smul]
    change ∏ j : Fin n, (1 + t j) ^ ((Pi.single i (1 : ZMod (p ^ e i)) : PGroup p e) j).val = 1 + t i
    rw [Finset.prod_eq_single i]
    · simp only [Pi.single_eq_same]
      by_cases he : e i = 0
      · have h1 : p ^ e i = 1 := by simp [he]
        have hti0 : t i = 0 := by
          have := ht_pow i
          simpa [h1] using this
        simp [hti0]
      · have hgt : 1 < p ^ e i := one_lt_pow₀ hp.one_lt he
        have : Fact (1 < p ^ e i) := ⟨hgt⟩
        simp [ZMod.val_one]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  refine AlgEquiv.ofAlgHom psi phi ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change psi (phi (t i)) = t i
    rw [hphi_t i, Tgen, map_sub, map_one, hpsi_X i, add_sub_cancel_left]
  · apply AlgHom.ext
    intro x
    change phi (psi x) = x
    rw [eq_sum_Xbasis x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul]
    congr 1
    rw [Xbasis_eq_prod_Xgen, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, hpsi_X i, map_add, map_one, hphi_t i, Tgen]
    congr 1
    ring

/-- Lemma 2.1(a): Reduced monomials `{T^alpha : alpha in redExpBox (qOf p e)}` form a
`ZMod p`-basis of `F_p[PGroup p e]`. -/
noncomputable def TmonomBasis [Fact p.Prime] (e : Fin n → ℕ) :
    Module.Basis {α // α ∈ redExpBox (qOf p e)} (ZMod p) (GroupRing p (PGroup p e)) := by
  have hp : p.Prime := Fact.out
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp.pos (e i)).ne'⟩
  refine basisOfTopLeSpanOfCardEqFinrank
    (fun α : {α // α ∈ redExpBox (qOf p e)} => Tmonom p e α.1) ?_ ?_
  · rw [top_le_iff]
    refine eq_top_iff.mpr fun x _ => ?_
    rw [eq_sum_Xbasis x]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    rw [Xbasis_eq_sum_Tmonom]
    refine Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  · rw [Fintype.card_coe, card_redExpBox, finrank_groupRing, card_PGroup hp.pos e]

@[simp]
lemma TmonomBasis_apply [Fact p.Prime] (e : Fin n → ℕ)
    (α : {α // α ∈ redExpBox (qOf p e)}) :
    TmonomBasis (p := p) e α = Tmonom p e α.1 := by
  unfold TmonomBasis
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

lemma linearIndependent_Tmonom [Fact p.Prime] (e : Fin n → ℕ) :
    LinearIndependent (ZMod p) (fun α : {α // α ∈ redExpBox (qOf p e)} => Tmonom p e α.1) := by
  have hfun : (fun α : {α // α ∈ redExpBox (qOf p e)} => Tmonom p e α.1) = ⇑(TmonomBasis (p := p) e) :=
    funext fun α => (TmonomBasis_apply e α).symm
  rw [hfun]
  exact (TmonomBasis (p := p) e).linearIndependent

/-- Lemma 2.1(c): `J^d` is the `F_p`-span of reduced monomials of degree `>= d`. -/
theorem augIdeal_pow_eq_span [Fact p.Prime] (e : Fin n → ℕ) (d : ℕ) :
    (augIdeal p e ^ d).restrictScalars (ZMod p) =
      Submodule.span (ZMod p)
        (Tmonom p e '' {α : Fin n → ℕ | α ∈ redExpBox (qOf p e) ∧ d ≤ expDeg α}) := by
  apply le_antisymm
  · induction d with
    | zero =>
      rw [pow_zero]
      intro x _
      rw [← (TmonomBasis (p := p) e).sum_repr x]
      refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
      rw [TmonomBasis_apply]
      exact Submodule.subset_span ⟨α.1, ⟨α.2, Nat.zero_le _⟩, rfl⟩
    | succ d ih =>
      -- Helper: multiplying any span element by any reduced monomial preserves the span
      have hmul_span : ∀ (k : ℕ) (r : GroupRing p (PGroup p e)) (u : GroupRing p (PGroup p e)),
          u ∈ Submodule.span (ZMod p)
            (Tmonom p e '' {α : Fin n → ℕ | α ∈ redExpBox (qOf p e) ∧ k ≤ expDeg α}) →
          r * u ∈ Submodule.span (ZMod p)
            (Tmonom p e '' {α : Fin n → ℕ | α ∈ redExpBox (qOf p e) ∧ k ≤ expDeg α}) := by
        intro k r u hu
        rw [← (TmonomBasis (p := p) e).sum_repr r, Finset.sum_mul]
        refine Submodule.sum_mem _ fun β _ => ?_
        rw [smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        rw [TmonomBasis_apply]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨α, ⟨_, hαdeg⟩, rfl⟩
          rw [Tmonom_mul]
          by_cases hmem : (fun j => β.1 j + α j) ∈ redExpBox (qOf p e)
          · refine Submodule.subset_span ⟨_, ⟨hmem, ?_⟩, rfl⟩
            unfold expDeg at hαdeg ⊢
            rw [Finset.sum_add_distrib]
            omega
          · rw [Tmonom_eq_zero_of_not_mem e hmem]
            exact Submodule.zero_mem _
        · simp
        · intro a b _ _ ha hb
          rw [mul_add]
          exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ c ha
      have hmul_gen : ∀ (i : Fin n) (x0 : GroupRing p (PGroup p e)),
          x0 ∈ Submodule.span (ZMod p)
            (Tmonom p e '' {α : Fin n → ℕ | α ∈ redExpBox (qOf p e) ∧ d ≤ expDeg α}) →
          x0 * Tgen p e i ∈ Submodule.span (ZMod p)
            (Tmonom p e '' {α : Fin n → ℕ | α ∈ redExpBox (qOf p e) ∧ d + 1 ≤ expDeg α}) := by
        intro i x0 hx0
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx0
        · rintro _ ⟨α, ⟨_, hαdeg⟩, rfl⟩
          rw [← Tmonom_single (p := p) e i, Tmonom_mul]
          by_cases hmem : (fun j => α j + (Pi.single i 1 : Fin n → ℕ) j) ∈ redExpBox (qOf p e)
          · refine Submodule.subset_span ⟨_, ⟨hmem, ?_⟩, rfl⟩
            unfold expDeg at hαdeg ⊢
            rw [Finset.sum_add_distrib]
            have h1 : ∑ j : Fin n, (Pi.single i 1 : Fin n → ℕ) j = 1 := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Pi.single_eq_of_ne hji]
              · intro h; exact (h (Finset.mem_univ i)).elim
            omega
          · rw [Tmonom_eq_zero_of_not_mem e hmem]
            exact Submodule.zero_mem _
        · simp
        · intro u v _ _ hu hv
          rw [add_mul]
          exact Submodule.add_mem _ hu hv
        · intro c u _ hu
          rw [smul_mul_assoc]
          exact Submodule.smul_mem _ c hu
      intro z hz
      change z ∈ augIdeal p e ^ (d + 1) at hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        have hx' := ih hx
        have hy' : y ∈ Ideal.span (Set.range (Tgen p e)) := hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy'
        · rintro _ ⟨i, rfl⟩
          exact hmul_gen i x hx'
        · simp
        · intro u v _ _ hu hv
          rw [mul_add]
          exact Submodule.add_mem _ hu hv
        · intro r u _ hu
          have : x * (r • u) = r * (x * u) := by
            change x * (r * u) = r * (x * u)
            ring
          rw [this]
          exact hmul_span (d + 1) r (x * u) hu
      · intro a b ha hb
        exact Submodule.add_mem _ ha hb
  · rw [Submodule.span_le]
    rintro _ ⟨α, ⟨_, hαdeg⟩, rfl⟩
    change Tmonom p e α ∈ augIdeal p e ^ d
    have hmem_deg : Tmonom p e α ∈ augIdeal p e ^ (expDeg α) := by
      have haux : ∀ s : Finset (Fin n),
          ∏ i ∈ s, (Tgen p e i) ^ (α i) ∈ augIdeal p e ^ (∑ i ∈ s, α i) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ihs =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
          exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (α i)) ihs
      exact haux Finset.univ
    exact Ideal.pow_le_pow_right hαdeg hmem_deg

lemma augIdeal_eq_ker_augHom [Fact p.Prime] (e : Fin n → ℕ) :
    augIdeal p e = RingHom.ker (augHom p (PGroup p e)).toRingHom := by
  apply le_antisymm
  · rw [augIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker, Tgen, Xgen]
  · intro x hx
    have haug0 : augHom p (PGroup p e) x = 0 := hx
    have h1 : x = ∑ a ∈ x.coeff.support, x.coeff a • (Xbasis a - 1) := by
      calc
        x = ∑ a ∈ x.coeff.support, x.coeff a • Xbasis a := eq_sum_Xbasis x
        _ = (∑ a ∈ x.coeff.support, x.coeff a • Xbasis a) - (augHom p (PGroup p e) x) • 1 := by
          rw [haug0, zero_smul, sub_zero]
        _ = (∑ a ∈ x.coeff.support, x.coeff a • Xbasis a) -
            ∑ a ∈ x.coeff.support, x.coeff a • (1 : GroupRing p (PGroup p e)) := by
          rw [augHom_apply, Finset.sum_smul]
        _ = ∑ a ∈ x.coeff.support, x.coeff a • (Xbasis a - 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by rw [smul_sub]
    rw [h1]
    refine Ideal.sum_mem _ fun a _ => ?_
    have hXa : Xbasis a - 1 ∈ augIdeal p e := by
      rw [Xbasis_eq_sum_Tmonom]
      have h0mem : (fun _ : Fin n => 0) ∈ redExpBox (qOf p e) :=
        mem_redExpBox.mpr fun i => qOf_pos (Fact.out : p.Prime).pos e i
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hB0 : Bcoeff p e a (fun _ => 0) = 1 := by simp [Bcoeff]
      rw [hB0, Tmonom_zero, one_smul, add_sub_cancel_left]
      refine Ideal.sum_mem _ fun α hα => ?_
      have hne0 : α ≠ fun _ => 0 := (Finset.mem_erase.mp hα).1
      have hdeg1 : 1 ≤ expDeg α := by
        by_contra h0
        apply hne0
        ext i
        have hsum0 : ∑ j : Fin n, α j = 0 := by
          unfold expDeg at h0
          omega
        exact (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
      have hmem1 : Tmonom p e α ∈ augIdeal p e ^ 1 := by
        change Tmonom p e α ∈ (augIdeal p e ^ 1).restrictScalars (ZMod p)
        rw [augIdeal_pow_eq_span]
        exact Submodule.subset_span ⟨α, ⟨(Finset.mem_erase.mp hα).2, hdeg1⟩, rfl⟩
      rw [pow_one] at hmem1
      have hsm : Bcoeff p e a α • Tmonom p e α =
          algebraMap (ZMod p) (GroupRing p (PGroup p e)) (Bcoeff p e a α) * Tmonom p e α :=
        Algebra.smul_def _ _
      rw [hsm]
      exact Ideal.mul_mem_left _ _ hmem1
    have hsmul : x.coeff a • (Xbasis a - 1) =
        algebraMap (ZMod p) (GroupRing p (PGroup p e)) (x.coeff a) * (Xbasis a - 1) :=
      Algebra.smul_def _ _
    rw [hsmul]
    exact Ideal.mul_mem_left _ _ hXa

lemma finrank_augIdeal_pow [Fact p.Prime] (e : Fin n → ℕ) (d : ℕ) :
    Module.finrank (ZMod p) ((augIdeal p e ^ d).restrictScalars (ZMod p)) =
      ((redExpBox (qOf p e)).filter (fun α => d ≤ expDeg α)).card := by
  rw [augIdeal_pow_eq_span]
  let S : Finset {α // α ∈ redExpBox (qOf p e)} :=
    Finset.univ.filter (fun α => d ≤ expDeg α.1)
  have hImg : (Tmonom p e '' {α : Fin n → ℕ | α ∈ redExpBox (qOf p e) ∧ d ≤ expDeg α}) =
      Set.range (fun α : S => Tmonom p e α.1.1) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨α, ⟨hαbox, hαdeg⟩, rfl⟩
      exact ⟨⟨⟨α, hαbox⟩, by simp [S, hαdeg]⟩, rfl⟩
    · rintro ⟨⟨⟨α, hαbox⟩, hmem⟩, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨α, ⟨hαbox, hmem⟩, rfl⟩
  rw [hImg]
  have hli : LinearIndependent (ZMod p) (fun α : S => Tmonom p e α.1.1) :=
    (linearIndependent_Tmonom (p := p) e).comp (fun α : S => α.1) Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_coe]
  rw [← Finset.card_image_of_injective S Subtype.val_injective]
  congr 1
  refine Finset.ext fun α => ?_
  simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨β, hβ⟩, hdeg, rfl⟩
    exact ⟨hβ, hdeg⟩
  · rintro ⟨hα, hdeg⟩
    exact ⟨⟨α, hα⟩, hdeg, rfl⟩

/-- Lemma 2.1(c): `dim_{F_p} (R / J^d) = B(d - 1)` for `d >= 1`. -/
theorem finrank_quot_augIdeal_pow [Fact p.Prime] (e : Fin n → ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank (ZMod p)
      (GroupRing p (PGroup p e) ⧸ (augIdeal p e ^ d).restrictScalars (ZMod p)) =
        boxCount (qOf p e) (d - 1) := by
  have hp : p.Prime := Fact.out
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp.pos (e i)).ne'⟩
  have hadd := Submodule.finrank_quotient_add_finrank ((augIdeal p e ^ d).restrictScalars (ZMod p))
  have htot : Module.finrank (ZMod p) (GroupRing p (PGroup p e)) = (redExpBox (qOf p e)).card := by
    rw [finrank_groupRing, card_PGroup hp.pos e, card_redExpBox]
  have hpart := Finset.card_filter_add_card_filter_not (s := redExpBox (qOf p e))
    (p := fun α => d ≤ expDeg α)
  have hnot : ((redExpBox (qOf p e)).filter (fun α => ¬ d ≤ expDeg α)).card =
      boxCount (qOf p e) (d - 1) := by
    unfold boxCount
    congr 1
    refine Finset.ext fun α => ?_
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hsub := finrank_augIdeal_pow (p := p) e d
  omega

/-- Lemma 2.1(c): Sharp nilpotency `J^S != 0`. -/
theorem augIdeal_pow_olsonCap_ne_bot [Fact p.Prime] (e : Fin n → ℕ) :
    augIdeal p e ^ (olsonCap (qOf p e)) ≠ ⊥ := by
  have hp : p.Prime := Fact.out
  let topExp : Fin n → ℕ := fun i => qOf p e i - 1
  have hbox : topExp ∈ redExpBox (qOf p e) := mem_redExpBox.mpr fun i => by
    have := qOf_pos hp.pos e i
    dsimp only [topExp]
    omega
  have hdeg : expDeg topExp = olsonCap (qOf p e) := rfl
  have hmem : Tmonom p e topExp ∈ augIdeal p e ^ (olsonCap (qOf p e)) := by
    change Tmonom p e topExp ∈ (augIdeal p e ^ olsonCap (qOf p e)).restrictScalars (ZMod p)
    rw [augIdeal_pow_eq_span]
    exact Submodule.subset_span ⟨topExp, ⟨hbox, hdeg.ge⟩, rfl⟩
  have hne : Tmonom p e topExp ≠ 0 :=
    (linearIndependent_Tmonom (p := p) e).ne_zero ⟨topExp, hbox⟩
  intro hbot
  rw [hbot] at hmem
  exact hne hmem

/-- Lemma 2.1(c): Sharp nilpotency `J^{S + 1} = 0`. -/
theorem augIdeal_pow_olsonCap_succ_eq_bot [Fact p.Prime] (e : Fin n → ℕ) :
    augIdeal p e ^ (olsonCap (qOf p e) + 1) = ⊥ := by
  apply Ideal.ext
  intro x
  simp only [Submodule.mem_bot]
  constructor
  · intro hx
    have hx' : x ∈ Submodule.span (ZMod p)
        (Tmonom p e '' {α : Fin n → ℕ | α ∈ redExpBox (qOf p e) ∧ olsonCap (qOf p e) + 1 ≤ expDeg α}) := by
      rw [← augIdeal_pow_eq_span]
      exact hx
    have hempty : {α : Fin n → ℕ | α ∈ redExpBox (qOf p e) ∧ olsonCap (qOf p e) + 1 ≤ expDeg α} = ∅ := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hα
      have := expDeg_le_olsonCap hα
      omega
    rw [hempty, Set.image_empty, Submodule.span_empty] at hx'
    exact hx'
  · rintro rfl
    exact Ideal.zero_mem _

/-- Lemma 2.1(c): Minimal `d` for `(J^d)^L = 0` is `floor(S / L) + 1`. -/
theorem augIdeal_pow_pow_eq_bot_iff [Fact p.Prime] (e : Fin n → ℕ) {L : ℕ} (hL : 1 ≤ L) (d : ℕ) :
    (augIdeal p e ^ d) ^ L = ⊥ ↔ olsonCap (qOf p e) / L + 1 ≤ d := by
  rw [← pow_mul]
  have hiff : olsonCap (qOf p e) / L + 1 ≤ d ↔ olsonCap (qOf p e) + 1 ≤ d * L := by
    constructor
    · intro h
      have hmul : (olsonCap (qOf p e) / L + 1) * L ≤ d * L := Nat.mul_le_mul_right L h
      have hdiv := Nat.lt_div_mul_add (a := olsonCap (qOf p e)) (b := L) (by omega)
      linarith
    · intro h
      have : olsonCap (qOf p e) / L < d := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        omega
      omega
  rw [hiff]
  constructor
  · intro hbot
    by_contra hlt
    push Not at hlt
    have hle : d * L ≤ olsonCap (qOf p e) := by omega
    have hsub : augIdeal p e ^ olsonCap (qOf p e) ≤ augIdeal p e ^ (d * L) :=
      Ideal.pow_le_pow_right hle
    rw [hbot, le_bot_iff] at hsub
    exact augIdeal_pow_olsonCap_ne_bot e hsub
  · intro hge
    have hsub : augIdeal p e ^ (d * L) ≤ augIdeal p e ^ (olsonCap (qOf p e) + 1) :=
      Ideal.pow_le_pow_right hge
    rw [augIdeal_pow_olsonCap_succ_eq_bot, le_bot_iff] at hsub
    exact hsub

private lemma sum_univ_eq_list_sum_finRange {m : ℕ} (f : Fin m → ℕ) :
    ∑ i : Fin m, f i = ((List.finRange m).map f).sum := by
  rw [Fin.sum_univ_def]

/-- Lemma 2.1(c) tightness: whenever `L * (d - 1) <= S`, there exist `L` reduced
monomials of exact degree `d - 1` whose product is nonzero. -/
theorem augIdeal_pow_tight [Fact p.Prime] (e : Fin n → ℕ) {L d : ℕ}
    (hLd : L * (d - 1) ≤ olsonCap (qOf p e)) :
    ∃ α : Fin L → (Fin n → ℕ),
      (∀ r, α r ∈ redExpBox (qOf p e) ∧ expDeg (α r) = d - 1) ∧
      ∏ r : Fin L, Tmonom p e (α r) ≠ 0 := by
  have hp : p.Prime := Fact.out
  let cap : Fin n → ℕ := fun i => qOf p e i - 1
  let slots : List (Fin n) :=
    (List.finRange n).flatMap (fun i => List.replicate (cap i) i)
  have hslots_len : slots.length = olsonCap (qOf p e) := by
    unfold slots olsonCap cap
    rw [List.length_flatMap, sum_univ_eq_list_sum_finRange]
    congr 1
    simp
  have hslots_count : ∀ i : Fin n, slots.count i = cap i := by
    intro i
    unfold slots
    rw [List.count_flatMap]
    have hmap : ((List.finRange n).map (List.count i ∘ fun j => List.replicate (cap j) j)).sum =
        ∑ j : Fin n, (List.replicate (cap j) j).count i := by
      rw [sum_univ_eq_list_sum_finRange]
      rfl
    rw [hmap, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [List.count_replicate, hji]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  let k := d - 1
  let chunk : Fin L → List (Fin n) := fun r => (slots.drop (r.1 * k)).take k
  have hchunk_len : ∀ r : Fin L, (chunk r).length = k := by
    intro r
    unfold chunk
    rw [List.length_take, List.length_drop, hslots_len]
    have hbound : (r.1 + 1) * k ≤ olsonCap (qOf p e) :=
      (Nat.mul_le_mul_right k r.isLt).trans hLd
    have : r.1 * k + k ≤ olsonCap (qOf p e) := by linarith
    omega
  have hchunks_flatten :
      ((List.finRange L).flatMap chunk) = slots.take (L * k) := by
    have haux : ∀ m : ℕ, m ≤ L →
        ((List.finRange m).flatMap (fun r => (slots.drop (r.1 * k)).take k)) =
          slots.take (m * k) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
          List.flatMap_singleton]
        have hcast : ((List.finRange m).flatMap
            (fun r : Fin m => (slots.drop ((Fin.castSucc r).1 * k)).take k)) =
              slots.take (m * k) := ih (Nat.le_of_succ_le hm)
        rw [hcast]
        simp only [Fin.val_last]
        rw [Nat.succ_mul, List.take_add]
    exact haux L le_rfl
  let α : Fin L → (Fin n → ℕ) := fun r i => (chunk r).count i
  have hsum_count : ∀ i : Fin n, ∑ r : Fin L, α r i ≤ cap i := by
    intro i
    have h1 : ∑ r : Fin L, (chunk r).count i = ((List.finRange L).flatMap chunk).count i := by
      rw [List.count_flatMap, sum_univ_eq_list_sum_finRange]
      rfl
    rw [h1, hchunks_flatten]
    have hsub : List.Sublist (slots.take (L * k)) slots := List.take_sublist _ _
    exact (hsub.count_le i).trans (hslots_count i).le
  refine ⟨α, ?_, ?_⟩
  · intro r
    refine ⟨mem_redExpBox.mpr fun i => ?_, ?_⟩
    · have hle : α r i ≤ ∑ r' : Fin L, α r' i :=
        Finset.single_le_sum (f := fun r' => α r' i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have hcap := hsum_count i
      have hpos := qOf_pos hp.pos e i
      unfold cap at hcap
      omega
    · unfold expDeg α
      have hsum_c : ∑ i : Fin n, (chunk r).count i = (chunk r).length := by
        have hlist : ∀ l : List (Fin n), ∑ i : Fin n, l.count i = l.length := by
          intro l
          induction l with
          | nil => simp
          | cons a t iht =>
            simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, iht]
            have : ∑ i : Fin n, (if a == i then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro i _ hia
                have hne : (a == i) = false := beq_false_of_ne (Ne.symm hia)
                simp [hne]
              · intro h; exact (h (Finset.mem_univ a)).elim
            omega
        exact hlist (chunk r)
      rw [hsum_c, hchunk_len r]
  · have hprod : ∏ r : Fin L, Tmonom p e (α r) = Tmonom p e (fun i => ∑ r : Fin L, α r i) := by
      have haux : ∀ s : Finset (Fin L),
          ∏ r ∈ s, Tmonom p e (α r) = Tmonom p e (fun i => ∑ r ∈ s, α r i) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [Tmonom_zero]
        | insert r s hr ih =>
          rw [Finset.prod_insert hr, ih, Tmonom_mul]
          congr 1
          ext i
          rw [Finset.sum_insert hr]
      exact haux Finset.univ
    rw [hprod]
    have hbox : (fun i => ∑ r : Fin L, α r i) ∈ redExpBox (qOf p e) :=
      mem_redExpBox.mpr fun i => by
        have hcap := hsum_count i
        have hpos := qOf_pos hp.pos e i
        unfold cap at hcap
        omega
    exact (linearIndependent_Tmonom (p := p) e).ne_zero ⟨_, hbox⟩

end MixedPGroup

section ElementarySymmetric

/-- Elementary symmetric sum `e_L(x_1, ..., x_M) = sum_{|I| = L} prod_{i in I} x_i`. -/
def elemSymm {R : Type*} [CommSemiring R] {M : ℕ} (L : ℕ) (x : Fin M → R) : R :=
  ∑ I ∈ Finset.powersetCard L (Finset.univ : Finset (Fin M)), ∏ i ∈ I, x i

@[simp]
lemma elemSymm_zero {R : Type*} [CommSemiring R] {M : ℕ} (x : Fin M → R) :
    elemSymm 0 x = 1 := by
  simp [elemSymm]

/-- Lemma 2.2(a): Elementary-symmetric shift identity in any commutative semiring:
`e_L(u + y_1, ..., u + y_M) = sum_{j=0}^L choose(M - j, L - j) u^{L - j} e_j(y_1, ..., y_M)`. -/
theorem elemSymm_add_const {R : Type*} [CommSemiring R] {M L : ℕ} (_hLM : L ≤ M)
    (u : R) (y : Fin M → R) :
    elemSymm L (fun i => u + y i) =
      ∑ j ∈ Finset.range (L + 1),
        (((M - j).choose (L - j) : ℕ) : R) * u ^ (L - j) * elemSymm j y := by
  classical
  unfold elemSymm
  have hexpand : ∀ I : Finset (Fin M),
      ∏ i ∈ I, (u + y i) =
        ∑ J ∈ I.powerset, u ^ (I.card - J.card) * ∏ i ∈ J, y i := by
    intro I
    have hcomm : ∏ i ∈ I, (u + y i) = ∏ i ∈ I, (y i + u) :=
      Finset.prod_congr rfl fun i _ => add_comm u (y i)
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJsub : J ⊆ I := Finset.mem_powerset.mp hJ
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hJsub, mul_comm]
  simp_rw [hexpand]
  calc
    ∑ I ∈ Finset.powersetCard L (Finset.univ : Finset (Fin M)),
        ∑ J ∈ I.powerset, u ^ (I.card - J.card) * ∏ i ∈ J, y i
        = ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun J => J.card ≤ L),
            ∑ I ∈ (Finset.powersetCard L (Finset.univ : Finset (Fin M))).filter (fun I => J ⊆ I),
              u ^ (L - J.card) * ∏ i ∈ J, y i := by
      have hlhs :
          ∑ I ∈ Finset.powersetCard L (Finset.univ : Finset (Fin M)),
              ∑ J ∈ I.powerset, u ^ (I.card - J.card) * ∏ i ∈ J, y i =
          ∑ I ∈ Finset.powersetCard L (Finset.univ : Finset (Fin M)),
              ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun J => J.card ≤ L),
                if J ⊆ I then u ^ (L - J.card) * ∏ i ∈ J, y i else 0 := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have hIL : I.card = L := (Finset.mem_powersetCard.mp hI).2
        rw [← Finset.sum_filter]
        have hfeq : ((Finset.univ : Finset (Fin M)).powerset.filter (fun J => J.card ≤ L)).filter
            (fun J => J ⊆ I) = I.powerset := by
          refine Finset.ext fun J => ?_
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Finset.card_le_card h).trans hIL.le, h⟩⟩
        rw [hfeq]
        refine Finset.sum_congr rfl fun J _ => by rw [hIL]
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_filter]
    _ = ∑ J ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun J => J.card ≤ L),
          (((M - J.card).choose (L - J.card) : ℕ) : R) * (u ^ (L - J.card) * ∏ i ∈ J, y i) := by
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 2
      have hJL : J.card ≤ L := (Finset.mem_filter.mp hJ).2
      let f : Finset (Fin M) → Finset (Fin M) := fun K => J ∪ K
      have heq : (Finset.powersetCard L (Finset.univ : Finset (Fin M))).filter (fun I => J ⊆ I) =
          (Finset.powersetCard (L - J.card) ((Finset.univ : Finset (Fin M)) \ J)).image f := by
        refine Finset.ext fun I => ?_
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hIL, hJI⟩
          refine ⟨I \ J, ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
            exact hx.2
          · rw [Finset.card_sdiff_of_subset hJI, hIL]
          · exact Finset.union_sdiff_of_subset hJI
        · rintro ⟨K, ⟨hKsub, hKcard⟩, rfl⟩
          have hdisj : Disjoint J K := by
            rw [Finset.disjoint_left]
            intro x hxJ hxK
            exact (Finset.mem_sdiff.mp (hKsub hxK)).2 hxJ
          refine ⟨?_, Finset.subset_union_left⟩
          rw [Finset.card_union_of_disjoint hdisj, hKcard]
          omega
      rw [heq, Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ J),
          Finset.card_univ, Fintype.card_fin]
      · intro K₁ hK₁ K₂ hK₂ hEq
        have hK₁' := (Finset.mem_powersetCard.mp hK₁).1
        have hK₂' := (Finset.mem_powersetCard.mp hK₂).1
        have hd1 : Disjoint J K₁ := Finset.disjoint_left.mpr fun x hxJ hxK =>
          (Finset.mem_sdiff.mp (hK₁' hxK)).2 hxJ
        have hd2 : Disjoint J K₂ := Finset.disjoint_left.mpr fun x hxJ hxK =>
          (Finset.mem_sdiff.mp (hK₂' hxK)).2 hxJ
        have h1 : (J ∪ K₁) \ J = K₁ := Finset.union_sdiff_cancel_left hd1
        have h2 : (J ∪ K₂) \ J = K₂ := Finset.union_sdiff_cancel_left hd2
        rw [← h1, ← h2]
        exact congrArg (· \ J) hEq
    _ = ∑ j ∈ Finset.range (L + 1),
          (((M - j).choose (L - j) : ℕ) : R) * u ^ (L - j) *
            ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin M)), ∏ i ∈ J, y i := by
      have hbiUnion :
          (Finset.univ : Finset (Fin M)).powerset.filter (fun J => J.card ≤ L) =
            (Finset.range (L + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin M))) := by
        refine Finset.ext fun J => ?_
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · intro h
          exact ⟨J.card, Nat.lt_succ_of_le h, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact Nat.lt_succ_iff.mp hj
      rw [hbiUnion, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hJj : J.card = j := (Finset.mem_powersetCard.mp hJ).2
        rw [hJj, mul_assoc]
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro J h1 h2
        exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

private lemma coeff_X_add_one_pow {R : Type*} [CommSemiring R] (N k : ℕ) :
    ((Polynomial.X + 1 : Polynomial R) ^ N).coeff k = (N.choose k : R) := by
  rw [add_pow]
  change Polynomial.lcoeff R k _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, one_pow, mul_one, Polynomial.coeff_mul_natCast,
    Polynomial.coeff_X_pow]
  by_cases hk : k ≤ N
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : k ≠ j := hjk.symm
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : k ≠ j := by omega
    simp [hne]

/-- Lemma 2.2(b): Exact modulo-`p` evaluation of Han-Zhang coefficients at `L = Q = p^e`,
`M = 2Q - 1`. -/
theorem han_zhang_coeff_mod_p {p : ℕ} [Fact p.Prime] (e j : ℕ) (hj : j ≤ p ^ e) :
    (((2 * p ^ e - 1 - j).choose (p ^ e - j) : ℕ) : ZMod p) =
      if j = 0 ∨ j = p ^ e then 1 else 0 := by
  have hp : p.Prime := Fact.out
  set Q := p ^ e
  have hQ : 1 ≤ Q := Nat.one_le_pow e p hp.pos
  have hsym : (2 * Q - 1 - j).choose (Q - j) = (2 * Q - 1 - j).choose (Q - 1) := by
    have hsub : 2 * Q - 1 - j - (Q - j) = Q - 1 := by omega
    rw [← Nat.choose_symm (by omega : Q - j ≤ 2 * Q - 1 - j), hsub]
  rw [hsym]
  by_cases hjQ : j = Q
  · subst hjQ
    have h1 : 2 * Q - 1 - Q = Q - 1 := by omega
    rw [h1, Nat.choose_self, Nat.cast_one]
    simp
  · have hlt : j < Q := Nat.lt_of_le_of_ne hj hjQ
    rw [← coeff_X_add_one_pow (R := ZMod p) (2 * Q - 1 - j) (Q - 1)]
    have hsplit : 2 * Q - 1 - j = Q + (Q - 1 - j) := by omega
    rw [hsplit, pow_add, add_pow_char_pow (p := p), one_pow, add_mul, one_mul,
      Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    have hlt1 : ¬ Q ≤ Q - 1 := by omega
    rw [ite_eq_right hlt1, zero_add]
    rw [coeff_X_add_one_pow]
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.sub_zero, Nat.choose_self, Nat.cast_one, ite_eq_left (Or.inl rfl)]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, ite_eq_right (by tauto)]

/-- Lemma 2.2 combined: in any commutative `F_p`-algebra `R`, for `Q = p^e`,
`e_Q(u + y_1, ..., u + y_{2Q - 1}) = u^Q + e_Q(y_1, ..., y_{2Q - 1})`. -/
theorem elemSymm_han_zhang_cancel {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (e : ℕ) (u : R) (y : Fin (2 * p ^ e - 1) → R) :
    elemSymm (p ^ e) (fun i => u + y i) = u ^ (p ^ e) + elemSymm (p ^ e) y := by
  have hp : p.Prime := Fact.out
  have hQ : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  rw [elemSymm_add_const (by omega : p ^ e ≤ 2 * p ^ e - 1) u y]
  have hcast : ∀ j ∈ Finset.range (p ^ e + 1),
      (((2 * p ^ e - 1 - j).choose (p ^ e - j) : ℕ) : R) =
        if j = 0 ∨ j = p ^ e then 1 else 0 := by
    intro j hj
    have hjle : j ≤ p ^ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hZ := han_zhang_coeff_mod_p (p := p) e j hjle
    have := congrArg (algebraMap (ZMod p) R) hZ
    simpa [map_natCast, apply_ite] using this
  calc
    ∑ j ∈ Finset.range (p ^ e + 1),
        (((2 * p ^ e - 1 - j).choose (p ^ e - j) : ℕ) : R) * u ^ (p ^ e - j) * elemSymm j y
        = ∑ j ∈ Finset.range (p ^ e + 1),
            (if j = 0 ∨ j = p ^ e then (1 : R) else 0) * u ^ (p ^ e - j) * elemSymm j y := by
      refine Finset.sum_congr rfl fun j hj => by rw [hcast j hj]
    _ = u ^ (p ^ e) + elemSymm (p ^ e) y := by
      by_cases hQ1 : p ^ e = 1
      · simp [hQ1, Finset.sum_range_succ]
      · have h0neQ : (0 : ℕ) ≠ p ^ e := by omega
        have hsub : ({0, p ^ e} : Finset ℕ) ⊆ Finset.range (p ^ e + 1) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rw [Finset.mem_range]
          omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair h0neQ]
          simp
        · intro j _ hjnot
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjnot
          rw [ite_eq_right hjnot]
          simp

end ElementarySymmetric

end EGZBelow4
