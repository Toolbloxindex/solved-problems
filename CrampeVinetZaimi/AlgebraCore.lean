module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

/-!
# AlgebraCore: Reusable Finite-Dimensional Algebra Primitives

This module collects general, problem-independent algebraic primitives over a field `K`
(or commutative ring `R`):

1. **Two-sided ideal quotients & dimension bounds:** lifting `AlgHom`s from spans,
   kernel identification from quotient bijectivity, and `finrank` bounds from finite spanning sets.
2. **Split square-free polynomials and Lagrange spectral idempotents:** orthogonal idempotents
   in any associative `K`-algebra from a split square-free annihilating polynomial, including
   centrality preservation and root-refinement annihilation.
3. **Peirce corners and central block decomposition:** the corner `K`-algebra `e A e` of an
   idempotent `e`, and the `AlgEquiv` splitting an algebra across complete orthogonal central
   idempotents.
4. **Matrix units and the Wedderburn-Peirce corner isomorphism:** `A ≃ₐ[K] Matrix (Fin m) (Fin m) (e₀ A e₀)`.
5. **Monotone path algebras with central backtracks:** closure of monotone paths (with an optional
   vertex-0 corner generator `δ`) under multiplication, yielding finite-dimensionality and
   explicit matrix units when backtracks are invertible scalars.
6. **Dual-number idempotent trace lemma:** every idempotent matrix over `DualNumber K` (and hence
   every matrix annihilated by a split square-free polynomial over `K`) has zero first-order trace,
   forcing nilpotent corner perturbations `δ` with `δ^2 = 0` to vanish.
7. **Tridiagonal matrix primitives and character obstruction:** Darboux characteristic-polynomial
   factorization, diagonal similarity of tridiagonal matrices, surjectivity from distinct diagonal
   plus nonvanishing off-diagonals, distinct-eigenvalue trace characterization, and surjectivity of
   `(φ, χ)` onto a matrix algebra times `K`.
-/

namespace CrampeVinetZaimi.AlgebraCore

open Polynomial

/-! ## 1. Two-Sided Ideal Quotients and Dimension Helpers -/

section QuotientsAndDimension

variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

/-- Any `K`-algebra homomorphism vanishing on a generating set `S` vanishes on
`TwoSidedIdeal.span S`. -/
theorem map_eq_zero_of_mem_span (f : A →ₐ[K] B) {S : Set A} (hS : ∀ x ∈ S, f x = 0)
    {a : A} (ha : a ∈ (TwoSidedIdeal.span S).asIdeal) : f a = 0 := by
  have hle : TwoSidedIdeal.span S ≤ TwoSidedIdeal.ker f := by
    rw [TwoSidedIdeal.span_le]
    intro x hx
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    exact hS x hx
  have hmem : a ∈ TwoSidedIdeal.ker f := hle (TwoSidedIdeal.mem_asIdeal.mp ha)
  exact (TwoSidedIdeal.mem_ker f).mp hmem

/-- Lift a `K`-algebra homomorphism `f : A →ₐ[K] B` across the quotient by
`TwoSidedIdeal.span S` once `f` vanishes on `S`. -/
def liftAlgHomSpan (f : A →ₐ[K] B) {S : Set A} (hS : ∀ x ∈ S, f x = 0) :
    (A ⧸ (TwoSidedIdeal.span S).asIdeal) →ₐ[K] B :=
  Ideal.Quotient.liftₐ (TwoSidedIdeal.span S).asIdeal f (fun _ ha => map_eq_zero_of_mem_span f hS ha)

@[simp]
theorem liftAlgHomSpan_mk (f : A →ₐ[K] B) {S : Set A} (hS : ∀ x ∈ S, f x = 0) (a : A) :
    liftAlgHomSpan f hS (Ideal.Quotient.mkₐ K (TwoSidedIdeal.span S).asIdeal a) = f a :=
  rfl

/-- If `f : A →ₐ[K] B` is surjective between finite-dimensional `K`-algebras with
`finrank K A ≤ finrank K B`, then `f` is bijective. -/
theorem bijective_of_surjective_of_finrank_le [Module.Finite K A] [Module.Finite K B]
    (f : A →ₐ[K] B) (hsurj : Function.Surjective f)
    (hle : Module.finrank K A ≤ Module.finrank K B) : Function.Bijective f := by
  have hlin_surj : Function.Surjective f.toLinearMap := hsurj
  have hge : Module.finrank K B ≤ Module.finrank K A :=
    LinearMap.finrank_le_finrank_of_surjective hlin_surj
  have heq : Module.finrank K A = Module.finrank K B := le_antisymm hle hge
  have hinj : Function.Injective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hlin_surj
  exact ⟨hinj, hsurj⟩

/-- If `I ≤ TwoSidedIdeal.ker f` and the induced quotient map `A ⧸ I.asIdeal →ₐ[K] B` is
injective, then `TwoSidedIdeal.ker f = I` and `RingHom.ker f.toRingHom = I.asIdeal`. -/
theorem ker_eq_of_quotient_injective (f : A →ₐ[K] B) (I : TwoSidedIdeal A)
    (hI : ∀ a ∈ I.asIdeal, f a = 0)
    (hinj : Function.Injective (Ideal.Quotient.liftₐ I.asIdeal f hI)) :
    TwoSidedIdeal.ker f = I ∧ RingHom.ker f.toRingHom = I.asIdeal := by
  have h1 : TwoSidedIdeal.ker f = I := by
    ext x
    rw [TwoSidedIdeal.mem_ker]
    constructor
    · intro hfx
      have hq : Ideal.Quotient.liftₐ I.asIdeal f hI (Ideal.Quotient.mk I.asIdeal x) =
          Ideal.Quotient.liftₐ I.asIdeal f hI (Ideal.Quotient.mk I.asIdeal 0) := by
        change f x = f 0
        rw [hfx, map_zero]
      have hmk : Ideal.Quotient.mk I.asIdeal x = Ideal.Quotient.mk I.asIdeal 0 := hinj hq
      have hmem : x ∈ I.asIdeal := by
        rwa [map_zero, Ideal.Quotient.eq_zero_iff_mem] at hmk
      exact TwoSidedIdeal.mem_asIdeal.mp hmem
    · intro hx
      exact hI x (TwoSidedIdeal.mem_asIdeal.mpr hx)
  refine ⟨h1, ?_⟩
  ext x
  rw [RingHom.mem_ker, TwoSidedIdeal.mem_asIdeal]
  change f x = 0 ↔ x ∈ I
  rw [← TwoSidedIdeal.mem_ker f, h1]

/-- If a `Finset` spans `⊤` as a `K`-submodule of `V`, then `V` is finite-dimensional with
`finrank K V ≤ s.card`. -/
theorem finite_and_finrank_le_of_finset_span {V : Type*} [AddCommGroup V] [Module K V]
    (s : Finset V) (hspan : Submodule.span K (s : Set V) = ⊤) :
    Module.Finite K V ∧ Module.finrank K V ≤ s.card := by
  have : Module.Finite K V := Module.Finite.of_fg_top ⟨s, hspan⟩
  refine ⟨inferInstance, ?_⟩
  calc
    Module.finrank K V = Module.finrank K (⊤ : Submodule K V) := (finrank_top K V).symm
    _ = Module.finrank K (Submodule.span K (s : Set V)) := by rw [hspan]
    _ ≤ (s : Set V).toFinset.card := finrank_span_le_card (s : Set V)
    _ = s.card := by simp

/-- Dimension of a finite product of square matrix algebras over `K`. -/
theorem finrank_pi_matrix {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    Module.finrank K (∀ i : ι, Matrix (Fin (m i)) (Fin (m i)) K) = ∑ i : ι, m i * m i := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin]

/-- Dimension lower bound from a surjective `K`-algebra homomorphism out of a finite-dimensional
algebra. -/
theorem finrank_le_of_surjective [Module.Finite K A] [Module.Finite K B]
    (f : A →ₐ[K] B) (hsurj : Function.Surjective f) :
    Module.finrank K B ≤ Module.finrank K A :=
  LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) hsurj

end QuotientsAndDimension

/-! ## 2. Split Square-Free Polynomials and Lagrange Spectral Idempotents -/

section SpectralIdempotents

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If `v` is injective on `s : Finset ι` and a polynomial `f : K[X]` vanishes at every `v i`
for `i ∈ s`, then `∏ i ∈ s, (X - C (v i))` divides `f`. -/
theorem prod_X_sub_C_dvd_of_eval_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → K) (hvs : Set.InjOn v s) (f : K[X])
    (hf : ∀ i ∈ s, f.eval (v i) = 0) :
    (∏ i ∈ s, (X - C (v i))) ∣ f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hvs' : Set.InjOn v s := hvs.mono (Finset.subset_insert a s)
    have hf_s : ∀ i ∈ s, f.eval (v i) = 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hdvd_s : (∏ i ∈ s, (X - C (v i))) ∣ f := ih hvs' hf_s
    have hdvd_a : (X - C (v a)) ∣ f :=
      Polynomial.dvd_iff_isRoot.mpr (hf a (Finset.mem_insert_self a s))
    have hcop : IsCoprime (X - C (v a)) (∏ i ∈ s, (X - C (v i))) := by
      refine IsCoprime.prod_right fun i hi => ?_
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      refine IsUnit.mk0 _ (sub_ne_zero.mpr ?_)
      intro heq
      exact ha (hvs (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq ▸ hi)
    exact hcop.mul_dvd hdvd_a hdvd_s

/-- The split square-free polynomial with roots `v i` for `i ∈ s`. -/
noncomputable def splitPoly {ι : Type*} (s : Finset ι) (v : ι → K) : K[X] :=
  ∏ i ∈ s, (X - C (v i))

/-- The `i`-th Lagrange spectral idempotent of `a : A` with respect to nodes `v` on `s`. -/
noncomputable def lagrangeIdem {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → K) (a : A) (i : ι) : A :=
  Polynomial.aeval a (Lagrange.basis s v i)

section Properties

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → K} {a : A}

theorem sum_lagrangeIdem (hvs : Set.InjOn v s) (hs : s.Nonempty) :
    ∑ i ∈ s, lagrangeIdem s v a i = 1 := by
  simp only [lagrangeIdem, ← map_sum, Lagrange.sum_basis hvs hs, map_one]

theorem aeval_mul_lagrangeIdem (hvs : Set.InjOn v s)
    (hP : Polynomial.aeval a (splitPoly s v) = 0) (f : K[X]) {i : ι} :
    Polynomial.aeval a f * lagrangeIdem s v a i = f.eval (v i) • lagrangeIdem s v a i := by
  have hdvd : splitPoly s v ∣ (f - C (f.eval (v i))) * Lagrange.basis s v i := by
    apply prod_X_sub_C_dvd_of_eval_zero s v hvs
    intro j hj
    rw [eval_mul, eval_sub, eval_C]
    by_cases hji : i = j
    · subst hji; simp
    · rw [Lagrange.eval_basis_of_ne hji hj, mul_zero]
  rcases hdvd with ⟨q, hq⟩
  have hzero : Polynomial.aeval a ((f - C (f.eval (v i))) * Lagrange.basis s v i) = 0 := by
    rw [hq, map_mul, hP, zero_mul]
  rw [map_mul, map_sub, aeval_C, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, sub_eq_zero] at hzero
  exact hzero

theorem lagrangeIdem_mul_aeval (hvs : Set.InjOn v s)
    (hP : Polynomial.aeval a (splitPoly s v) = 0) (f : K[X]) {i : ι} :
    lagrangeIdem s v a i * Polynomial.aeval a f = f.eval (v i) • lagrangeIdem s v a i := by
  have hcomm : lagrangeIdem s v a i * Polynomial.aeval a f =
      Polynomial.aeval a f * lagrangeIdem s v a i := by
    simp only [lagrangeIdem, ← map_mul, mul_comm]
  rw [hcomm]
  exact aeval_mul_lagrangeIdem hvs hP f

theorem mul_lagrangeIdem (hvs : Set.InjOn v s)
    (hP : Polynomial.aeval a (splitPoly s v) = 0) {i : ι} :
    a * lagrangeIdem s v a i = v i • lagrangeIdem s v a i := by
  simpa using aeval_mul_lagrangeIdem hvs hP X (i := i)

theorem lagrangeIdem_mul (hvs : Set.InjOn v s)
    (hP : Polynomial.aeval a (splitPoly s v) = 0) {i : ι} :
    lagrangeIdem s v a i * a = v i • lagrangeIdem s v a i := by
  simpa using lagrangeIdem_mul_aeval hvs hP X (i := i)

theorem lagrangeIdem_mul_self (hvs : Set.InjOn v s)
    (hP : Polynomial.aeval a (splitPoly s v) = 0) {i : ι} (hi : i ∈ s) :
    lagrangeIdem s v a i * lagrangeIdem s v a i = lagrangeIdem s v a i := by
  have h := aeval_mul_lagrangeIdem hvs hP (Lagrange.basis s v i) (i := i)
  rwa [Lagrange.eval_basis_self hvs hi, one_smul] at h

theorem lagrangeIdem_mul_of_ne (hvs : Set.InjOn v s)
    (hP : Polynomial.aeval a (splitPoly s v) = 0) {i j : ι} (hj : j ∈ s) (hij : i ≠ j) :
    lagrangeIdem s v a i * lagrangeIdem s v a j = 0 := by
  have h := aeval_mul_lagrangeIdem hvs hP (Lagrange.basis s v i) (i := j)
  rwa [Lagrange.eval_basis_of_ne hij hj, zero_smul] at h

theorem lagrangeIdem_mul_eq (hvs : Set.InjOn v s)
    (hP : Polynomial.aeval a (splitPoly s v) = 0) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    lagrangeIdem s v a i * lagrangeIdem s v a j = if i = j then lagrangeIdem s v a i else 0 := by
  split_ifs with h
  · subst h; exact lagrangeIdem_mul_self hvs hP hi
  · exact lagrangeIdem_mul_of_ne hvs hP hj h

theorem eq_sum_smul_lagrangeIdem (hvs : Set.InjOn v s) (hs : s.Nonempty)
    (hP : Polynomial.aeval a (splitPoly s v) = 0) :
    a = ∑ i ∈ s, v i • lagrangeIdem s v a i := by
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * ∑ i ∈ s, lagrangeIdem s v a i := by rw [sum_lagrangeIdem hvs hs]
    _ = ∑ i ∈ s, a * lagrangeIdem s v a i := Finset.mul_sum _ _ _
    _ = ∑ i ∈ s, v i • lagrangeIdem s v a i :=
      Finset.sum_congr rfl fun i _ => mul_lagrangeIdem hvs hP

/-- If a polynomial `Q` also annihilates `a` and `Q.eval (v i) ≠ 0`, then the `i`-th Lagrange
idempotent vanishes. -/
theorem lagrangeIdem_eq_zero_of_aeval_zero (hvs : Set.InjOn v s)
    (hP : Polynomial.aeval a (splitPoly s v) = 0) (Q : K[X])
    (hQ : Polynomial.aeval a Q = 0) {i : ι} (hne : Q.eval (v i) ≠ 0) :
    lagrangeIdem s v a i = 0 := by
  have h := aeval_mul_lagrangeIdem hvs hP Q (i := i)
  rw [hQ, zero_mul] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hne

/-- Polynomials in a central element commute with every element of `A`. -/
theorem aeval_comm_of_comm (hcomm : ∀ x : A, a * x = x * a) (p : K[X]) (x : A) :
    Polynomial.aeval a p * x = x * Polynomial.aeval a p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, one_mul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hcomm x, ← mul_assoc, ih, mul_assoc]

theorem lagrangeIdem_comm (hcomm : ∀ x : A, a * x = x * a) (i : ι) (x : A) :
    lagrangeIdem s v a i * x = x * lagrangeIdem s v a i :=
  aeval_comm_of_comm hcomm _ x

end Properties

end SpectralIdempotents

/-! ## 3. Peirce Corners and Central Block Decomposition -/

section PeirceCorner

variable {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]

/-- The Peirce corner `e A e` of an idempotent `e : A`, equipped with its canonical
unital `K`-algebra structure having identity `e`. -/
@[ext]
structure PeirceCorner {A : Type*} [Ring A] (e : A) (he : e * e = e) where
  val : A
  left_mul : e * val = val
  right_mul : val * e = val

namespace PeirceCorner

variable {e : A} {he : e * e = e}

instance : Zero (PeirceCorner e he) where
  zero := ⟨0, mul_zero e, zero_mul e⟩

instance : One (PeirceCorner e he) where
  one := ⟨e, he, he⟩

instance : Add (PeirceCorner e he) where
  add x y := ⟨x.val + y.val,
    by rw [mul_add, x.left_mul, y.left_mul],
    by rw [add_mul, x.right_mul, y.right_mul]⟩

instance : Neg (PeirceCorner e he) where
  neg x := ⟨-x.val, by rw [mul_neg, x.left_mul], by rw [neg_mul, x.right_mul]⟩

instance : Sub (PeirceCorner e he) where
  sub x y := ⟨x.val - y.val,
    by rw [mul_sub, x.left_mul, y.left_mul],
    by rw [sub_mul, x.right_mul, y.right_mul]⟩

instance : Mul (PeirceCorner e he) where
  mul x y := ⟨x.val * y.val,
    by rw [← mul_assoc, x.left_mul],
    by rw [mul_assoc, y.right_mul]⟩

instance : SMul K (PeirceCorner e he) where
  smul c x := ⟨c • x.val,
    by rw [mul_smul_comm, x.left_mul],
    by rw [smul_mul_assoc, x.right_mul]⟩

@[simp] theorem val_zero : (0 : PeirceCorner e he).val = 0 := rfl
@[simp] theorem val_one : (1 : PeirceCorner e he).val = e := rfl
@[simp] theorem val_add (x y : PeirceCorner e he) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : PeirceCorner e he) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : PeirceCorner e he) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_mul (x y : PeirceCorner e he) : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_smul (c : K) (x : PeirceCorner e he) : (c • x).val = c • x.val := rfl

instance : Ring (PeirceCorner e he) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  mul_assoc a b c := by ext; exact mul_assoc _ _ _
  zero_mul a := by ext; exact zero_mul _
  mul_zero a := by ext; exact mul_zero _
  one_mul a := by ext; exact a.left_mul
  mul_one a := by ext; exact a.right_mul
  left_distrib a b c := by ext; exact mul_add _ _ _
  right_distrib a b c := by ext; exact add_mul _ _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

instance : Algebra K (PeirceCorner e he) where
  algebraMap :=
    { toFun := fun c => ⟨c • e, by rw [mul_smul_comm, he], by rw [smul_mul_assoc, he]⟩
      map_one' := by ext; simp
      map_mul' := fun c d => by
        ext
        show (c * d) • e = (c • e) * (d • e)
        rw [smul_mul_assoc, mul_smul_comm, he, mul_smul]
      map_zero' := by ext; simp
      map_add' := fun c d => by ext; simp [add_smul] }
  commutes' c x := by
    ext
    show (c • e) * x.val = x.val * (c • e)
    rw [smul_mul_assoc, mul_smul_comm, x.left_mul, x.right_mul]
  smul_def' c x := by
    ext
    show c • x.val = (c • e) * x.val
    rw [smul_mul_assoc, x.left_mul]

@[simp]
theorem val_algebraMap (c : K) : (algebraMap K (PeirceCorner e he) c).val = c • e := rfl

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → PeirceCorner e he) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]

/-- Project any `x : A` into the Peirce corner `e A e` via `e * x * e`. -/
def compress (x : A) : PeirceCorner e he :=
  ⟨e * x * e,
    by rw [← mul_assoc, ← mul_assoc, he],
    by rw [mul_assoc, he]⟩

@[simp]
theorem val_compress (x : A) : (compress (he := he) x).val = e * x * e := rfl

/-- For a central idempotent `e`, multiplication by `e` is a surjective `K`-algebra homomorphism
`A →ₐ[K] PeirceCorner e he`. -/
def centralProj (hcomm : ∀ x : A, e * x = x * e) : A →ₐ[K] PeirceCorner e he where
  toFun x := ⟨e * x, by rw [← mul_assoc, he], by rw [mul_assoc, ← hcomm x, ← mul_assoc, he]⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    show e * (x * y) = (e * x) * (e * y)
    calc
      e * (x * y) = (e * e) * (x * y) := by rw [he]
      _ = e * ((e * x) * y) := by simp [mul_assoc]
      _ = e * ((x * e) * y) := by rw [hcomm x]
      _ = (e * x) * (e * y) := by simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' x y := by ext; exact mul_add e x y
  commutes' c := by
    ext
    show e * algebraMap K A c = c • e
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

@[simp]
theorem val_centralProj (hcomm : ∀ x : A, e * x = x * e) (x : A) :
    (centralProj (K := K) (he := he) hcomm x).val = e * x := rfl

theorem centralProj_surjective (hcomm : ∀ x : A, e * x = x * e) :
    Function.Surjective (centralProj (K := K) (he := he) hcomm) := by
  intro y
  exact ⟨y.val, by ext; exact y.left_mul⟩

/-- A complete family of orthogonal central idempotents splits `A` as a direct product of its
central corner algebras. -/
noncomputable def centralBlockEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → A)
    (hidem : ∀ i, c i * c i = c i)
    (horth : ∀ i j, i ≠ j → c i * c j = 0)
    (hsum : ∑ i : ι, c i = 1)
    (hcomm : ∀ i x, c i * x = x * c i) :
    A ≃ₐ[K] (∀ i : ι, PeirceCorner (c i) (hidem i)) :=
  AlgEquiv.ofBijective (AlgHom.pi fun i => centralProj (K := K) (he := hidem i) (hcomm i))
    ⟨by
      intro x y hxy
      have h1 : ∀ i, c i * x = c i * y := fun i =>
        congrArg PeirceCorner.val (congrFun hxy i)
      calc
        x = 1 * x := (one_mul x).symm
        _ = (∑ i : ι, c i) * x := by rw [hsum]
        _ = ∑ i : ι, c i * x := Finset.sum_mul _ _ _
        _ = ∑ i : ι, c i * y := Finset.sum_congr rfl fun i _ => h1 i
        _ = (∑ i : ι, c i) * y := (Finset.sum_mul _ _ _).symm
        _ = 1 * y := by rw [hsum]
        _ = y := one_mul y,
    by
      intro f
      refine ⟨∑ j : ι, (f j).val, ?_⟩
      funext i
      ext
      simp only [AlgHom.pi_apply, val_centralProj, Finset.mul_sum]
      rw [Finset.sum_eq_single i]
      · exact (f i).left_mul
      · intro j _ hji
        rw [← (f j).left_mul, ← mul_assoc, horth i j hji.symm, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim⟩

end PeirceCorner

end PeirceCorner

/-! ## 4. Matrix Units and the Wedderburn-Peirce Corner Isomorphism -/

section MatrixUnits

variable {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]

/-- A full `m × m` system of matrix units in a `K`-algebra `A`. -/
structure MatrixUnits (A : Type*) [Ring A] (m : ℕ) where
  E : Fin m → Fin m → A
  mul_eq : ∀ i j k l, E i j * E k l = if j = k then E i l else 0
  sum_diag : ∑ i : Fin m, E i i = 1

namespace MatrixUnits

variable {m : ℕ} (U : MatrixUnits A m)

theorem diag_idem (i : Fin m) : U.E i i * U.E i i = U.E i i := by
  simpa using U.mul_eq i i i i

/-- Wedderburn-Peirce isomorphism: an algebra with an `m × m` system of matrix units (`m > 0`)
is isomorphic as a `K`-algebra to `Matrix (Fin m) (Fin m) (PeirceCorner (E 0 0))`. -/
noncomputable def cornerMatrixEquiv (hm : 0 < m) :
    A ≃ₐ[K] Matrix (Fin m) (Fin m) (PeirceCorner (U.E ⟨0, hm⟩ ⟨0, hm⟩) (U.diag_idem ⟨0, hm⟩)) := by
  let i0 : Fin m := ⟨0, hm⟩
  let R0 := PeirceCorner (U.E i0 i0) (U.diag_idem i0)
  let entry (a : A) (i j : Fin m) : R0 :=
    ⟨U.E i0 i * a * U.E j i0,
      by rw [← mul_assoc, ← mul_assoc, U.mul_eq]; simp,
      by rw [mul_assoc, U.mul_eq]; simp⟩
  let toM : A →ₐ[K] Matrix (Fin m) (Fin m) R0 :=
    { toFun := fun a => Matrix.of fun i j => entry a i j
      map_one' := by
        refine Matrix.ext fun i j => PeirceCorner.ext ?_
        simp only [Matrix.of_apply, entry, mul_one, U.mul_eq, Matrix.one_apply]
        split_ifs <;> rfl
      map_mul' := fun a b => by
        refine Matrix.ext fun i j => PeirceCorner.ext ?_
        show (entry (a * b) i j).val =
          (∑ k : Fin m, entry a i k * entry b k j).val
        rw [PeirceCorner.val_sum]
        simp only [entry]
        calc
          U.E i0 i * (a * b) * U.E j i0
              = U.E i0 i * a * 1 * b * U.E j i0 := by simp [mul_assoc]
          _ = U.E i0 i * a * (∑ k : Fin m, U.E k k) * b * U.E j i0 := by rw [U.sum_diag]
          _ = ∑ k : Fin m, U.E i0 i * a * U.E k k * b * U.E j i0 := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          _ = ∑ k : Fin m, (U.E i0 i * a * U.E k i0) * (U.E i0 k * b * U.E j i0) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              calc
                U.E i0 i * a * U.E k k * b * U.E j i0
                    = U.E i0 i * a * (U.E k i0 * U.E i0 k) * b * U.E j i0 := by
                      rw [U.mul_eq]; simp
                _ = (U.E i0 i * a * U.E k i0) * (U.E i0 k * b * U.E j i0) := by
                      simp [mul_assoc]
      map_zero' := by
        refine Matrix.ext fun i j => PeirceCorner.ext ?_
        simp [entry]
      map_add' := fun a b => by
        refine Matrix.ext fun i j => PeirceCorner.ext ?_
        show (entry (a + b) i j).val = (entry a i j).val + (entry b i j).val
        simp only [entry, mul_add, add_mul]
      commutes' := fun c => by
        refine Matrix.ext fun i j => PeirceCorner.ext ?_
        simp only [Matrix.of_apply, entry, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
          Matrix.one_apply]
        rw [mul_smul_comm, smul_mul_assoc, mul_one, U.mul_eq]
        split_ifs with h
        · subst h; rfl
        · simp }
  let ofM : Matrix (Fin m) (Fin m) R0 → A := fun M =>
    ∑ i : Fin m, ∑ j : Fin m, U.E i i0 * (M i j).val * U.E i0 j
  refine AlgEquiv.ofBijective toM ⟨?_, ?_⟩
  · intro a b hab
    have hrec : ∀ x : A, ofM (toM x) = x := fun x => by
      dsimp only [ofM, toM, entry]
      calc
        ∑ i : Fin m, ∑ j : Fin m, U.E i i0 * (U.E i0 i * x * U.E j i0) * U.E i0 j
            = ∑ i : Fin m, ∑ j : Fin m, (U.E i i0 * U.E i0 i) * x * (U.E j i0 * U.E i0 j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp [mul_assoc]
        _ = ∑ i : Fin m, ∑ j : Fin m, U.E i i * x * U.E j j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [U.mul_eq, U.mul_eq]; simp
        _ = (∑ i : Fin m, U.E i i) * x * (∑ j : Fin m, U.E j j) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
        _ = x := by rw [U.sum_diag, one_mul, mul_one]
    rw [← hrec a, ← hrec b, hab]
  · intro M
    refine ⟨ofM M, ?_⟩
    refine Matrix.ext fun i j => PeirceCorner.ext ?_
    change U.E i0 i * (∑ a : Fin m, ∑ b : Fin m, U.E a i0 * (M a b).val * U.E i0 b) * U.E j i0 =
      (M i j).val
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single j]
      · calc
          U.E i0 i * (U.E i i0 * (M i j).val * U.E i0 j) * U.E j i0
              = (U.E i0 i * U.E i i0) * (M i j).val * (U.E i0 j * U.E j i0) := by
                simp [mul_assoc]
          _ = U.E i0 i0 * (M i j).val * U.E i0 i0 := by rw [U.mul_eq, U.mul_eq]; simp
          _ = (M i j).val := by rw [(M i j).left_mul, (M i j).right_mul]
      · intro b _ hbj
        calc
          U.E i0 i * (U.E i i0 * (M i b).val * U.E i0 b) * U.E j i0
              = U.E i0 i * U.E i i0 * (M i b).val * (U.E i0 b * U.E j i0) := by
                simp [mul_assoc]
          _ = 0 := by rw [U.mul_eq i0 b j i0, ite_eq_right hbj, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro a _ hai
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun b _ => ?_
      calc
        U.E i0 i * (U.E a i0 * (M a b).val * U.E i0 b) * U.E j i0
            = (U.E i0 i * U.E a i0) * (M a b).val * U.E i0 b * U.E j i0 := by
              simp [mul_assoc]
        _ = 0 := by rw [U.mul_eq, ite_eq_right hai.symm, zero_mul, zero_mul, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp]
theorem cornerMatrixEquiv_apply_val (hm : 0 < m) (a : A) (i j : Fin m) :
    (U.cornerMatrixEquiv (K := K) hm a i j).val = U.E ⟨0, hm⟩ i * a * U.E j ⟨0, hm⟩ :=
  rfl

end MatrixUnits

end MatrixUnits

/-! ## 5. Monotone Path Algebras with Central Backtracks -/

section PathAlgebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Data of a path of `m` orthogonal idempotents (indexed over `ℕ`, vanishing outside `Fin m`)
connected by forward/backward arrows `p, q : ℕ → A` whose backtracks are affine-linear in a
central element `d`. -/
structure PathData (K A : Type*) [Field K] [Ring A] [Algebra K A] (m : ℕ) where
  e : ℕ → A
  e_mul : ∀ i j, e i * e j = if i = j then e i else 0
  sum_e : ∑ i : Fin m, e i.val = 1
  p : ℕ → A
  q : ℕ → A
  e_mul_p : ∀ i, i + 1 < m → e i * p i = p i
  p_mul_e : ∀ i, i + 1 < m → p i * e (i + 1) = p i
  e_mul_q : ∀ i, i + 1 < m → e (i + 1) * q i = q i
  q_mul_e : ∀ i, i + 1 < m → q i * e i = q i
  d : A
  d_comm : ∀ x : A, d * x = x * d
  s : ℕ → K
  pq_eq : ∀ i, i + 1 < m → p i * q i = (s i • (1 : A) - d) * e i
  qp_eq : ∀ i, i + 1 < m → q i * p i = (s i • (1 : A) - d) * e (i + 1)

namespace PathData

variable {m : ℕ} (P : PathData K A m)

/-- Product of `k` upward steps starting at `i`: `p i * p (i+1) * ... * p (i+k-1)`. -/
def upPath (P : PathData K A m) (i : ℕ) : ℕ → A
  | 0 => P.e i
  | k + 1 => upPath P i k * P.p (i + k)

/-- Product of `k` downward steps ending at `j`: `q (j+k-1) * ... * q j`. -/
def downPath (P : PathData K A m) (j : ℕ) : ℕ → A
  | 0 => P.e j
  | k + 1 => P.q (j + k) * downPath P j k

theorem e_mul_upPath (i k : ℕ) : P.e i * P.upPath i k = P.upPath i k := by
  induction k with
  | zero => simpa [upPath] using P.e_mul i i
  | succ k ih => rw [upPath, ← mul_assoc, ih]

theorem upPath_mul_e (i k : ℕ) (h : i + k < m) : P.upPath i k * P.e (i + k) = P.upPath i k := by
  induction k with
  | zero => simpa [upPath] using P.e_mul i i
  | succ k _ =>
    rw [upPath, mul_assoc, show i + (k + 1) = i + k + 1 by omega]
    rw [P.p_mul_e (i + k) (by omega)]

theorem e_mul_downPath (j k : ℕ) (h : j + k < m) :
    P.e (j + k) * P.downPath j k = P.downPath j k := by
  induction k with
  | zero => simpa [downPath] using P.e_mul j j
  | succ k _ =>
    rw [downPath, ← mul_assoc, show j + (k + 1) = j + k + 1 by omega]
    rw [P.e_mul_q (j + k) (by omega)]

theorem downPath_mul_e (j k : ℕ) : P.downPath j k * P.e j = P.downPath j k := by
  induction k with
  | zero => simpa [downPath] using P.e_mul j j
  | succ k ih => rw [downPath, mul_assoc, ih]

theorem upPath_add (i k₁ k₂ : ℕ) (h : i + (k₁ + k₂) < m) :
    P.upPath i k₁ * P.upPath (i + k₁) k₂ = P.upPath i (k₁ + k₂) := by
  induction k₂ with
  | zero =>
    simpa [upPath] using P.upPath_mul_e i k₁ (by omega)
  | succ k₂ ih =>
    calc
      P.upPath i k₁ * P.upPath (i + k₁) (k₂ + 1)
          = (P.upPath i k₁ * P.upPath (i + k₁) k₂) * P.p (i + k₁ + k₂) := by
            rw [upPath, mul_assoc]
      _ = P.upPath i (k₁ + k₂) * P.p (i + (k₁ + k₂)) := by
            rw [ih (by omega), Nat.add_assoc]
      _ = P.upPath i (k₁ + (k₂ + 1)) := rfl

theorem downPath_add (j k₁ k₂ : ℕ) (h : j + (k₁ + k₂) < m) :
    P.downPath (j + k₁) k₂ * P.downPath j k₁ = P.downPath j (k₁ + k₂) := by
  induction k₂ with
  | zero =>
    simpa [downPath] using P.e_mul_downPath j k₁ (by omega)
  | succ k₂ ih =>
    calc
      P.downPath (j + k₁) (k₂ + 1) * P.downPath j k₁
          = P.q (j + k₁ + k₂) * (P.downPath (j + k₁) k₂ * P.downPath j k₁) := by
            rw [downPath, mul_assoc]
      _ = P.q (j + (k₁ + k₂)) * P.downPath j (k₁ + k₂) := by
            rw [ih (by omega), Nat.add_assoc]
      _ = P.downPath j (k₁ + (k₂ + 1)) := rfl

/-- The monotone path from `i` to `j`. -/
def monoPath (i j : ℕ) : A :=
  if i ≤ j then P.upPath i (j - i) else P.downPath j (i - j)

theorem monoPath_self (i : ℕ) : P.monoPath i i = P.e i := by
  simp [monoPath, upPath]

theorem e_mul_monoPath {i j : ℕ} (hi : i < m) : P.e i * P.monoPath i j = P.monoPath i j := by
  unfold monoPath
  split_ifs with h
  · exact P.e_mul_upPath i (j - i)
  · have heq : j + (i - j) = i := by omega
    simpa [heq] using P.e_mul_downPath j (i - j) (by omega)

theorem monoPath_mul_e {i j : ℕ} (hj : j < m) : P.monoPath i j * P.e j = P.monoPath i j := by
  unfold monoPath
  split_ifs with h
  · have heq : i + (j - i) = j := by omega
    simpa [heq] using P.upPath_mul_e i (j - i) (by omega)
  · exact P.downPath_mul_e j (i - j)

theorem monoPath_mul_of_ne {i j k l : ℕ} (hj : j < m) (hk : k < m) (hjk : j ≠ k) :
    P.monoPath i j * P.monoPath k l = 0 := by
  rw [← P.monoPath_mul_e hj, ← P.e_mul_monoPath hk, mul_assoc, ← mul_assoc (P.e j),
    P.e_mul j k, ite_eq_right hjk, zero_mul, mul_zero]

theorem monoPath_step_up (i : ℕ) (h : i + 1 < m) : P.monoPath i (i + 1) = P.p i := by
  simp only [monoPath, Nat.le_succ, ↓reduceIte, Nat.add_sub_cancel_left, upPath, Nat.add_zero]
  exact P.e_mul_p i h

theorem monoPath_step_down (i : ℕ) (h : i + 1 < m) : P.monoPath (i + 1) i = P.q i := by
  have hnot : ¬ (i + 1 ≤ i) := by omega
  simp only [monoPath, hnot, ↓reduceIte, Nat.add_sub_cancel_left, downPath, Nat.add_zero]
  exact P.q_mul_e i h

/-- Up-then-down backtrack reduction: `upPath i k * downPath j l` is a polynomial in `d`
times `monoPath i j`, with the polynomial evaluating to `1` at `0` whenever `∀ r, P.s r = 1`. -/
theorem upPath_mul_downPath (i k j l : ℕ) (hik : i + k < m) (hjl : j + l < m)
    (heq : i + k = j + l) :
    ∃ f : K[X], ((∀ r, P.s r = 1) → f.eval 0 = 1) ∧
      P.upPath i k * P.downPath j l = Polynomial.aeval P.d f * P.monoPath i j := by
  induction k generalizing l with
  | zero =>
    refine ⟨1, fun _ => by simp, ?_⟩
    rw [map_one, one_mul, upPath]
    by_cases hjei : j = i
    · subst hjei
      have hl0 : l = 0 := by omega
      subst hl0
      simp [downPath, monoPath, upPath, P.e_mul]
    · have hnot : ¬ (i ≤ j) := by omega
      have hl : i - j = l := by omega
      simp only [monoPath, hnot, ↓reduceIte, hl]
      rw [show i = j + l by omega]
      exact P.e_mul_downPath j l hjl
  | succ k ih =>
    cases l with
    | zero =>
      refine ⟨1, fun _ => by simp, ?_⟩
      rw [map_one, one_mul, downPath]
      have hij : i ≤ j := by omega
      have hk : j - i = k + 1 := by omega
      simp only [monoPath, hij, ↓reduceIte, hk]
      rw [show j = i + (k + 1) by omega]
      exact P.upPath_mul_e i (k + 1) hik
    | succ l =>
      have heq' : i + k = j + l := by omega
      obtain ⟨f, hf0, hf⟩ := ih l (by omega) (by omega) heq'
      refine ⟨(C (P.s (i + k)) - X) * f, ?_, ?_⟩
      · intro hs
        rw [eval_mul, eval_sub, eval_C, eval_X, sub_zero, hs (i + k), hf0 hs, mul_one]
      · have hlin : Polynomial.aeval P.d (C (P.s (i + k)) - X) =
            P.s (i + k) • (1 : A) - P.d := by
          simp [Algebra.algebraMap_eq_smul_one]
        have hstep : P.p (i + k) * P.q (j + l) =
            Polynomial.aeval P.d (C (P.s (i + k)) - X) * P.e (i + k) := by
          rw [← heq', P.pq_eq (i + k) (by omega), hlin]
        calc
          P.upPath i (k + 1) * P.downPath j (l + 1)
              = P.upPath i k * (P.p (i + k) * P.q (j + l)) * P.downPath j l := by
                simp only [upPath, downPath, mul_assoc]
          _ = P.upPath i k * (Polynomial.aeval P.d (C (P.s (i + k)) - X) * P.e (i + k)) *
                P.downPath j l := by rw [hstep]
          _ = (P.upPath i k * Polynomial.aeval P.d (C (P.s (i + k)) - X)) *
                P.e (i + k) * P.downPath j l := by simp only [mul_assoc]
          _ = (Polynomial.aeval P.d (C (P.s (i + k)) - X) * P.upPath i k) *
                P.e (i + k) * P.downPath j l := by
                rw [← aeval_comm_of_comm P.d_comm]
          _ = Polynomial.aeval P.d (C (P.s (i + k)) - X) *
                ((P.upPath i k * P.e (i + k)) * P.downPath j l) := by simp only [mul_assoc]
          _ = Polynomial.aeval P.d (C (P.s (i + k)) - X) *
                (P.upPath i k * P.downPath j l) := by rw [P.upPath_mul_e i k (by omega)]
          _ = Polynomial.aeval P.d ((C (P.s (i + k)) - X) * f) * P.monoPath i j := by
                rw [hf, map_mul, mul_assoc]

/-- Down-then-up backtrack reduction: `downPath j k * upPath j l` is a polynomial in `d`
times `monoPath (j + k) (j + l)`, evaluating to `1` at `0` whenever `∀ r, P.s r = 1`. -/
theorem downPath_mul_upPath (j k l : ℕ) (hjk : j + k < m) (hjl : j + l < m) :
    ∃ f : K[X], ((∀ r, P.s r = 1) → f.eval 0 = 1) ∧
      P.downPath j k * P.upPath j l = Polynomial.aeval P.d f * P.monoPath (j + k) (j + l) := by
  induction k generalizing j l with
  | zero =>
    refine ⟨1, fun _ => by simp, ?_⟩
    rw [map_one, one_mul, downPath]
    simp only [monoPath, Nat.add_zero]
    rw [ite_eq_left (Nat.le_add_right j l), Nat.add_sub_cancel_left]
    exact P.e_mul_upPath j l
  | succ k ih =>
    cases l with
    | zero =>
      refine ⟨1, fun _ => by simp, ?_⟩
      rw [map_one, one_mul, upPath]
      simp only [monoPath, Nat.add_zero]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact P.downPath_mul_e j (k + 1)
    | succ l =>
      have hdn_split : P.downPath j (k + 1) = P.downPath (j + 1) k * P.q j := by
        have h := P.downPath_add j 1 k (by omega)
        have h1 : P.downPath j 1 = P.q j := by
          simpa [downPath] using P.q_mul_e j (by omega)
        rw [show k + 1 = 1 + k by omega, ← h, h1]
      have hup_split : P.upPath j (l + 1) = P.p j * P.upPath (j + 1) l := by
        have h := P.upPath_add j 1 l (by omega)
        have h1 : P.upPath j 1 = P.p j := by
          simpa [upPath] using P.e_mul_p j (by omega)
        rw [show l + 1 = 1 + l by omega, ← h, h1]
      obtain ⟨f, hf0, hf⟩ := ih (j + 1) l (by omega) (by omega)
      refine ⟨(C (P.s j) - X) * f, ?_, ?_⟩
      · intro hs
        rw [eval_mul, eval_sub, eval_C, eval_X, sub_zero, hs j, hf0 hs, mul_one]
      · have hlin : Polynomial.aeval P.d (C (P.s j) - X) = P.s j • (1 : A) - P.d := by
          simp [Algebra.algebraMap_eq_smul_one]
        have hstep : P.q j * P.p j = Polynomial.aeval P.d (C (P.s j) - X) * P.e (j + 1) := by
          rw [P.qp_eq j (by omega), hlin]
        have hm_eq : P.monoPath (j + 1 + k) (j + 1 + l) = P.monoPath (j + (k + 1)) (j + (l + 1)) := by
          congr 1 <;> omega
        calc
          P.downPath j (k + 1) * P.upPath j (l + 1)
              = P.downPath (j + 1) k * (P.q j * P.p j) * P.upPath (j + 1) l := by
                rw [hdn_split, hup_split]; simp only [mul_assoc]
          _ = P.downPath (j + 1) k * (Polynomial.aeval P.d (C (P.s j) - X) * P.e (j + 1)) *
                P.upPath (j + 1) l := by rw [hstep]
          _ = (P.downPath (j + 1) k * Polynomial.aeval P.d (C (P.s j) - X)) *
                P.e (j + 1) * P.upPath (j + 1) l := by simp only [mul_assoc]
          _ = (Polynomial.aeval P.d (C (P.s j) - X) * P.downPath (j + 1) k) *
                P.e (j + 1) * P.upPath (j + 1) l := by
                rw [← aeval_comm_of_comm P.d_comm]
          _ = Polynomial.aeval P.d (C (P.s j) - X) *
                (P.downPath (j + 1) k * (P.e (j + 1) * P.upPath (j + 1) l)) := by
                simp only [mul_assoc]
          _ = Polynomial.aeval P.d (C (P.s j) - X) *
                (P.downPath (j + 1) k * P.upPath (j + 1) l) := by
                rw [P.e_mul_upPath (j + 1) l]
          _ = Polynomial.aeval P.d ((C (P.s j) - X) * f) *
                P.monoPath (j + (k + 1)) (j + (l + 1)) := by
                rw [hf, hm_eq, map_mul, mul_assoc]

/-- Master monotone-path multiplication theorem: for any `i, j, l < m`, the product
`monoPath i j * monoPath j l` is a polynomial in `d` times `monoPath i l`. -/
theorem monoPath_mul_monoPath {i j l : ℕ} (hi : i < m) (hj : j < m) (hl : l < m) :
    ∃ f : K[X], ((∀ r, P.s r = 1) → f.eval 0 = 1) ∧
      P.monoPath i j * P.monoPath j l = Polynomial.aeval P.d f * P.monoPath i l := by
  by_cases hij : i ≤ j
  · by_cases hjl : j ≤ l
    · refine ⟨1, fun _ => by simp, ?_⟩
      rw [map_one, one_mul]
      have hil : i ≤ l := le_trans hij hjl
      simp only [monoPath, hij, hjl, hil, ↓reduceIte]
      have hadd := P.upPath_add i (j - i) (l - j) (by omega)
      rw [show i + (j - i) = j by omega, show j - i + (l - j) = l - i by omega] at hadd
      exact hadd
    · simp only [monoPath, hij, hjl, ↓reduceIte]
      exact P.upPath_mul_downPath i (j - i) l (j - l) (by omega) (by omega) (by omega)
  · by_cases hjl : j ≤ l
    · simp only [monoPath, hij, hjl, ↓reduceIte]
      obtain ⟨f, hf0, hf⟩ := P.downPath_mul_upPath j (i - j) (l - j) (by omega) (by omega)
      refine ⟨f, hf0, ?_⟩
      rw [show j + (i - j) = i by omega, show j + (l - j) = l by omega] at hf
      exact hf
    · refine ⟨1, fun _ => by simp, ?_⟩
      rw [map_one, one_mul]
      have hil : ¬ (i ≤ l) := by omega
      simp only [monoPath, hij, hjl, hil, ↓reduceIte]
      have hadd := P.downPath_add l (j - l) (i - j) (by omega)
      rw [show l + (j - l) = j by omega, show j - l + (i - j) = i - l by omega] at hadd
      exact hadd

/-- When `d = c • 1` is a scalar and every `s i ≠ c` (`i + 1 < m`), rescaling `q i` by
`(s i - c)⁻¹` yields a full `m × m` system of matrix units with `E i i = e i` and
`E i (i+1) = p i`. -/
def toMatrixUnits (c : K) (hd : P.d = c • 1)
    (hne : ∀ i, i + 1 < m → P.s i ≠ c) : MatrixUnits A m := by
  let P' : PathData K A m :=
    { e := P.e
      e_mul := P.e_mul
      sum_e := P.sum_e
      p := P.p
      q := fun i => (P.s i - c)⁻¹ • P.q i
      e_mul_p := P.e_mul_p
      p_mul_e := P.p_mul_e
      e_mul_q := fun i h => by rw [mul_smul_comm, P.e_mul_q i h]
      q_mul_e := fun i h => by rw [smul_mul_assoc, P.q_mul_e i h]
      d := 0
      d_comm := fun _ => by simp
      s := fun _ => 1
      pq_eq := fun i h => by
        have hne' : P.s i - c ≠ 0 := sub_ne_zero.mpr (hne i h)
        rw [mul_smul_comm, P.pq_eq i h, hd, ← sub_smul, smul_mul_assoc, one_mul,
          smul_smul, inv_mul_cancel₀ hne', one_smul, one_smul, sub_zero, one_mul]
      qp_eq := fun i h => by
        have hne' : P.s i - c ≠ 0 := sub_ne_zero.mpr (hne i h)
        rw [smul_mul_assoc, P.qp_eq i h, hd, ← sub_smul, smul_mul_assoc, one_mul,
          smul_smul, inv_mul_cancel₀ hne', one_smul, one_smul, sub_zero, one_mul] }
  exact
    { E := fun i j => P'.monoPath i.val j.val
      mul_eq := fun i j k l => by
        split_ifs with hjk
        · subst hjk
          obtain ⟨f, hf0, hf⟩ := P'.monoPath_mul_monoPath i.isLt j.isLt l.isLt
          have heval : Polynomial.aeval (0 : A) f = 1 := by
            have h1 : f.coeff 0 = 1 := by
              rw [Polynomial.coeff_zero_eq_eval_zero]
              exact hf0 (fun _ => rfl)
            rw [Polynomial.aeval_eq_sum_range, Finset.sum_eq_single 0]
            · simp [h1]
            · intro k _ hk0
              rw [zero_pow hk0, smul_zero]
            · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
          rw [hf]
          change Polynomial.aeval (0 : A) f * P'.monoPath i.val l.val = P'.monoPath i.val l.val
          rw [heval, one_mul]
        · exact P'.monoPath_mul_of_ne j.isLt k.isLt (Fin.val_ne_of_ne hjk)
      sum_diag := by
        simp only [P'.monoPath_self]
        exact P.sum_e }

theorem toMatrixUnits_diag (c : K) (hd : P.d = c • 1)
    (hne : ∀ i, i + 1 < m → P.s i ≠ c) (i : Fin m) :
    (P.toMatrixUnits c hd hne).E i i = P.e i.val := by
  simp [toMatrixUnits, monoPath, upPath]

theorem toMatrixUnits_step_up (c : K) (hd : P.d = c • 1)
    (hne : ∀ i, i + 1 < m → P.s i ≠ c) (i : ℕ) (h : i + 1 < m) :
    (P.toMatrixUnits c hd hne).E ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ = P.p i := by
  dsimp only [toMatrixUnits]
  exact PathData.monoPath_step_up _ i h

theorem toMatrixUnits_step_down (c : K) (hd : P.d = c • 1)
    (hne : ∀ i, i + 1 < m → P.s i ≠ c) (i : ℕ) (h : i + 1 < m) :
    (P.toMatrixUnits c hd hne).E ⟨i + 1, h⟩ ⟨i, Nat.lt_of_succ_lt h⟩ =
      (P.s i - c)⁻¹ • P.q i := by
  dsimp only [toMatrixUnits]
  exact PathData.monoPath_step_down _ i h

/-- If `d` is annihilated by a monic polynomial of degree `D`, then every `aeval d f`
lies in the `K`-span of `{ d^k | k < D }`. -/
theorem aeval_mem_span_powers {D : ℕ} {P_ann : K[X]} (hmon : P_ann.Monic)
    (hdeg : P_ann.natDegree = D) (hann : Polynomial.aeval P.d P_ann = 0) (f : K[X]) :
    Polynomial.aeval P.d f ∈ Submodule.span K (Set.range fun k : Fin D => P.d ^ k.val) := by
  by_cases hP1 : P_ann = 1
  · subst hP1
    rw [map_one] at hann
    have hzero : Polynomial.aeval P.d f = 0 := by
      rw [← mul_one (Polynomial.aeval P.d f), hann, mul_zero]
    rw [hzero]
    exact Submodule.zero_mem _
  · have hdiv : f = P_ann * (f /ₘ P_ann) + (f %ₘ P_ann) := by
      rw [add_comm, Polynomial.modByMonic_add_div f P_ann]
    have hr : Polynomial.aeval P.d f = Polynomial.aeval P.d (f %ₘ P_ann) := by
      conv_lhs => rw [hdiv]
      rw [map_add, map_mul, hann, zero_mul, zero_add]
    rw [hr]
    by_cases hzero : f %ₘ P_ann = 0
    · rw [hzero, map_zero]; exact Submodule.zero_mem _
    · have hlt : (f %ₘ P_ann).natDegree < D := by
        rw [← hdeg]
        exact Polynomial.natDegree_modByMonic_lt f hmon hP1
      rw [Polynomial.aeval_eq_sum_range]
      refine Submodule.sum_mem _ fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hkD : k < D := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hk) hlt
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hkD⟩, rfl⟩)

/-- The `K`-submodule spanned by `{ d^k * monoPath i j }` together with (when `m > 0`)
`{ d^k * monoPath i 0 * δ * monoPath 0 j }` is closed under multiplication and contains `1`
whenever `d` is annihilated by a monic polynomial of degree `D` and `δ` lies in the `0`-corner
with `δ * δ = aeval d Q_δ * e 0`. -/
theorem pathSpan_isSubalgebra (hm : 0 < m) {D : ℕ} {P_ann : K[X]}
    (hmon : P_ann.Monic) (hdeg : P_ann.natDegree = D) (hann : Polynomial.aeval P.d P_ann = 0)
    (δ : A) (hδR : δ * P.e 0 = δ)
    (Qδ : K[X]) (hδ2 : δ * δ = Polynomial.aeval P.d Qδ * P.e 0) :
    let S : Submodule K A :=
      Submodule.span K
        (Set.range (fun t : Fin D × Fin m × Fin m =>
            P.d ^ t.1.val * P.monoPath t.2.1.val t.2.2.val) ∪
         Set.range (fun t : Fin D × Fin m × Fin m =>
            P.d ^ t.1.val * (P.monoPath t.2.1.val 0 * δ * P.monoPath 0 t.2.2.val)))
    (1 : A) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
  intro S
  have hpoly_mono : ∀ (f : K[X]) (i j : Fin m),
      Polynomial.aeval P.d f * P.monoPath i.val j.val ∈ S := by
    intro f i j
    have hmem := P.aeval_mem_span_powers hmon hdeg hann f
    generalize Polynomial.aeval P.d f = z at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      exact Submodule.subset_span (Or.inl ⟨(k, i, j), rfl⟩)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  have hpoly_delta : ∀ (f : K[X]) (i j : Fin m),
      Polynomial.aeval P.d f * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val) ∈ S := by
    intro f i j
    have hmem := P.aeval_mem_span_powers hmon hdeg hann f
    generalize Polynomial.aeval P.d f = z at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      exact Submodule.subset_span (Or.inr ⟨(k, i, j), rfl⟩)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  refine ⟨?_, ?_⟩
  · rw [← P.sum_e]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h1 := hpoly_mono 1 i i
    simpa [P.monoPath_self] using h1
  · intro x hx y hy
    induction hx using Submodule.span_induction generalizing y with
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ (ha y hy) (hb y hy)
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (ha y hy)
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add b₁ b₂ _ _ hb₁ hb₂ => rw [mul_add]; exact Submodule.add_mem _ hb₁ hb₂
      | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
      | mem b hb =>
        have hpow_comm : ∀ (k : ℕ) (z : A), P.d ^ k * z = z * P.d ^ k := fun k z => by
          simpa using aeval_comm_of_comm P.d_comm (X ^ k : K[X]) z
        rcases ha with ⟨⟨k₁, i, j⟩, rfl⟩ | ⟨⟨k₁, i, j⟩, rfl⟩ <;>
        rcases hb with ⟨⟨k₂, u, v⟩, rfl⟩ | ⟨⟨k₂, u, v⟩, rfl⟩
        · by_cases hju : j = u
          · subst hju
            obtain ⟨f, _, hf⟩ := P.monoPath_mul_monoPath i.isLt j.isLt v.isLt
            have heq : (P.d ^ k₁.val * P.monoPath i.val j.val) *
                (P.d ^ k₂.val * P.monoPath j.val v.val) =
                Polynomial.aeval P.d (X ^ k₁.val * X ^ k₂.val * f) * P.monoPath i.val v.val := by
              calc
                (P.d ^ k₁.val * P.monoPath i.val j.val) * (P.d ^ k₂.val * P.monoPath j.val v.val)
                    = P.d ^ k₁.val * (P.monoPath i.val j.val * P.d ^ k₂.val) *
                        P.monoPath j.val v.val := by simp only [mul_assoc]
                _ = P.d ^ k₁.val * (P.d ^ k₂.val * P.monoPath i.val j.val) *
                        P.monoPath j.val v.val := by rw [← hpow_comm k₂.val]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                        (P.monoPath i.val j.val * P.monoPath j.val v.val) := by simp only [mul_assoc]
                _ = Polynomial.aeval P.d (X ^ k₁.val * X ^ k₂.val * f) *
                        P.monoPath i.val v.val := by rw [hf]; simp [map_mul, mul_assoc]
            rw [heq]
            exact hpoly_mono _ i v
          · have h0 : (P.d ^ k₁.val * P.monoPath i.val j.val) *
                (P.d ^ k₂.val * P.monoPath u.val v.val) = 0 := by
              calc
                (P.d ^ k₁.val * P.monoPath i.val j.val) * (P.d ^ k₂.val * P.monoPath u.val v.val)
                    = P.d ^ k₁.val * (P.monoPath i.val j.val * P.d ^ k₂.val) *
                        P.monoPath u.val v.val := by simp only [mul_assoc]
                _ = P.d ^ k₁.val * (P.d ^ k₂.val * P.monoPath i.val j.val) *
                        P.monoPath u.val v.val := by rw [← hpow_comm k₂.val]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                        (P.monoPath i.val j.val * P.monoPath u.val v.val) := by simp only [mul_assoc]
                _ = 0 := by rw [P.monoPath_mul_of_ne j.isLt u.isLt (Fin.val_ne_of_ne hju), mul_zero]
            rw [h0]; exact Submodule.zero_mem _
        · by_cases hju : j = u
          · subst hju
            obtain ⟨f, _, hf⟩ := P.monoPath_mul_monoPath i.isLt j.isLt hm
            have heq : (P.d ^ k₁.val * P.monoPath i.val j.val) *
                (P.d ^ k₂.val * (P.monoPath j.val 0 * δ * P.monoPath 0 v.val)) =
                Polynomial.aeval P.d (X ^ k₁.val * X ^ k₂.val * f) *
                  (P.monoPath i.val 0 * δ * P.monoPath 0 v.val) := by
              calc
                (P.d ^ k₁.val * P.monoPath i.val j.val) *
                    (P.d ^ k₂.val * (P.monoPath j.val 0 * δ * P.monoPath 0 v.val))
                    = (P.d ^ k₁.val * P.d ^ k₂.val) *
                        ((P.monoPath i.val j.val * P.monoPath j.val 0) * δ *
                          P.monoPath 0 v.val) := by
                      rw [mul_assoc, ← mul_assoc (P.monoPath i.val j.val), ← hpow_comm k₂.val]
                      simp only [mul_assoc]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                      ((Polynomial.aeval P.d f * P.monoPath i.val 0) * δ *
                        P.monoPath 0 v.val) := by rw [hf]
                _ = Polynomial.aeval P.d (X ^ k₁.val * X ^ k₂.val * f) *
                      (P.monoPath i.val 0 * δ * P.monoPath 0 v.val) := by
                      simp [map_mul, mul_assoc]
            rw [heq]
            exact hpoly_delta _ i v
          · have h0 : (P.d ^ k₁.val * P.monoPath i.val j.val) *
                (P.d ^ k₂.val * (P.monoPath u.val 0 * δ * P.monoPath 0 v.val)) = 0 := by
              rw [mul_assoc, ← mul_assoc (P.monoPath i.val j.val), ← hpow_comm k₂.val]
              have hz : P.monoPath i.val j.val * (P.monoPath u.val 0 * δ * P.monoPath 0 v.val) = 0 := by
                rw [← mul_assoc, ← mul_assoc,
                  P.monoPath_mul_of_ne j.isLt u.isLt (Fin.val_ne_of_ne hju), zero_mul, zero_mul]
              rw [mul_assoc (P.d ^ k₂.val), hz, mul_zero, mul_zero]
            rw [h0]; exact Submodule.zero_mem _
        · by_cases hju : j = u
          · subst hju
            obtain ⟨f, _, hf⟩ := P.monoPath_mul_monoPath hm j.isLt v.isLt
            have heq : (P.d ^ k₁.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                (P.d ^ k₂.val * P.monoPath j.val v.val) =
                Polynomial.aeval P.d (X ^ k₁.val * X ^ k₂.val * f) *
                  (P.monoPath i.val 0 * δ * P.monoPath 0 v.val) := by
              calc
                (P.d ^ k₁.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                    (P.d ^ k₂.val * P.monoPath j.val v.val)
                    = (P.d ^ k₁.val * P.d ^ k₂.val) *
                        (P.monoPath i.val 0 * δ *
                          (P.monoPath 0 j.val * P.monoPath j.val v.val)) := by
                      rw [mul_assoc, ← mul_assoc (P.monoPath i.val 0 * δ * P.monoPath 0 j.val),
                        ← hpow_comm k₂.val]
                      simp only [mul_assoc]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                      (P.monoPath i.val 0 * δ *
                        (Polynomial.aeval P.d f * P.monoPath 0 v.val)) := by rw [hf]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                      ((P.monoPath i.val 0 * δ * Polynomial.aeval P.d f) *
                        P.monoPath 0 v.val) := by simp only [mul_assoc]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                      ((Polynomial.aeval P.d f * (P.monoPath i.val 0 * δ)) *
                        P.monoPath 0 v.val) := by
                      rw [← aeval_comm_of_comm P.d_comm f (P.monoPath i.val 0 * δ)]
                _ = Polynomial.aeval P.d (X ^ k₁.val * X ^ k₂.val * f) *
                      (P.monoPath i.val 0 * δ * P.monoPath 0 v.val) := by
                      simp [map_mul, mul_assoc]
            rw [heq]
            exact hpoly_delta _ i v
          · have h0 : (P.d ^ k₁.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                (P.d ^ k₂.val * P.monoPath u.val v.val) = 0 := by
              calc
                (P.d ^ k₁.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                    (P.d ^ k₂.val * P.monoPath u.val v.val)
                    = P.d ^ k₁.val * ((P.monoPath i.val 0 * δ * P.monoPath 0 j.val) * P.d ^ k₂.val) *
                        P.monoPath u.val v.val := by simp only [mul_assoc]
                _ = P.d ^ k₁.val * (P.d ^ k₂.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                        P.monoPath u.val v.val := by rw [← hpow_comm k₂.val]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val * P.monoPath i.val 0 * δ) *
                        (P.monoPath 0 j.val * P.monoPath u.val v.val) := by simp only [mul_assoc]
                _ = 0 := by
                      rw [P.monoPath_mul_of_ne j.isLt u.isLt (Fin.val_ne_of_ne hju), mul_zero]
            rw [h0]; exact Submodule.zero_mem _
        · by_cases hju : j = u
          · subst hju
            obtain ⟨f₁, _, hf₁⟩ := P.monoPath_mul_monoPath hm j.isLt hm
            obtain ⟨f₂, _, hf₂⟩ := P.monoPath_mul_monoPath i.isLt hm v.isLt
            have heq : (P.d ^ k₁.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                (P.d ^ k₂.val * (P.monoPath j.val 0 * δ * P.monoPath 0 v.val)) =
                Polynomial.aeval P.d (X ^ k₁.val * X ^ k₂.val * f₁ * Qδ * f₂) *
                  P.monoPath i.val v.val := by
              have hmid : δ * (P.monoPath 0 j.val * P.monoPath j.val 0) * δ =
                  Polynomial.aeval P.d (f₁ * Qδ) * P.e 0 := by
                rw [hf₁, P.monoPath_self]
                calc
                  δ * (Polynomial.aeval P.d f₁ * P.e 0) * δ
                      = (δ * Polynomial.aeval P.d f₁) * P.e 0 * δ := by simp only [mul_assoc]
                  _ = (Polynomial.aeval P.d f₁ * δ) * P.e 0 * δ := by
                      rw [← aeval_comm_of_comm P.d_comm f₁ δ]
                  _ = Polynomial.aeval P.d f₁ * ((δ * P.e 0) * δ) := by simp only [mul_assoc]
                  _ = Polynomial.aeval P.d f₁ * (δ * δ) := by rw [hδR]
                  _ = Polynomial.aeval P.d (f₁ * Qδ) * P.e 0 := by
                      rw [hδ2, map_mul, mul_assoc]
              calc
                (P.d ^ k₁.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                    (P.d ^ k₂.val * (P.monoPath j.val 0 * δ * P.monoPath 0 v.val))
                    = (P.d ^ k₁.val * P.d ^ k₂.val) *
                        (P.monoPath i.val 0 *
                          (δ * (P.monoPath 0 j.val * P.monoPath j.val 0) * δ) *
                          P.monoPath 0 v.val) := by
                      rw [mul_assoc, ← mul_assoc (P.monoPath i.val 0 * δ * P.monoPath 0 j.val),
                        ← hpow_comm k₂.val]
                      simp only [mul_assoc]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                      (P.monoPath i.val 0 * (Polynomial.aeval P.d (f₁ * Qδ) * P.e 0) *
                        P.monoPath 0 v.val) := by rw [hmid]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                      ((P.monoPath i.val 0 * Polynomial.aeval P.d (f₁ * Qδ)) *
                        P.e 0 * P.monoPath 0 v.val) := by simp only [mul_assoc]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                      ((Polynomial.aeval P.d (f₁ * Qδ) * P.monoPath i.val 0) *
                        P.e 0 * P.monoPath 0 v.val) := by
                      rw [← aeval_comm_of_comm P.d_comm (f₁ * Qδ) (P.monoPath i.val 0)]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                      (Polynomial.aeval P.d (f₁ * Qδ) *
                        ((P.monoPath i.val 0 * P.e 0) * P.monoPath 0 v.val)) := by
                      simp only [mul_assoc]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val) *
                      (Polynomial.aeval P.d (f₁ * Qδ) *
                        (Polynomial.aeval P.d f₂ * P.monoPath i.val v.val)) := by
                      rw [P.monoPath_mul_e hm, hf₂]
                _ = Polynomial.aeval P.d (X ^ k₁.val * X ^ k₂.val * f₁ * Qδ * f₂) *
                      P.monoPath i.val v.val := by
                      simp [map_mul, mul_assoc]
            rw [heq]
            exact hpoly_mono _ i v
          · have h0 : (P.d ^ k₁.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                (P.d ^ k₂.val * (P.monoPath u.val 0 * δ * P.monoPath 0 v.val)) = 0 := by
              calc
                (P.d ^ k₁.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                    (P.d ^ k₂.val * (P.monoPath u.val 0 * δ * P.monoPath 0 v.val))
                    = P.d ^ k₁.val * ((P.monoPath i.val 0 * δ * P.monoPath 0 j.val) * P.d ^ k₂.val) *
                        (P.monoPath u.val 0 * δ * P.monoPath 0 v.val) := by simp only [mul_assoc]
                _ = P.d ^ k₁.val * (P.d ^ k₂.val * (P.monoPath i.val 0 * δ * P.monoPath 0 j.val)) *
                        (P.monoPath u.val 0 * δ * P.monoPath 0 v.val) := by rw [← hpow_comm k₂.val]
                _ = (P.d ^ k₁.val * P.d ^ k₂.val * P.monoPath i.val 0 * δ) *
                        (P.monoPath 0 j.val * P.monoPath u.val 0) * (δ * P.monoPath 0 v.val) := by
                      simp only [mul_assoc]
                _ = 0 := by
                      rw [P.monoPath_mul_of_ne j.isLt u.isLt (Fin.val_ne_of_ne hju),
                        mul_zero, zero_mul]
            rw [h0]; exact Submodule.zero_mem _

end PathData

end PathAlgebra

/-! ## 6. Dual-Number Idempotent Trace Lemma -/

section DualNumberTrace

/-- Over any commutative ring `R`, if `E₀, E₁ : Matrix n n R` represent an idempotent over
the dual numbers (`E₀ * E₀ = E₀` and `E₀ * E₁ + E₁ * E₀ = E₁`), then `trace E₁ = 0`. -/
theorem trace_first_order_eq_zero_of_idempotent {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {E₀ E₁ : Matrix n n R}
    (h0 : E₀ * E₀ = E₀) (h1 : E₀ * E₁ + E₁ * E₀ = E₁) :
    Matrix.trace E₁ = 0 := by
  have hmid : E₀ * E₁ * E₀ = 0 := by
    have hmul := congrArg (E₀ * ·) h1
    rw [mul_add, ← Matrix.mul_assoc, h0, ← Matrix.mul_assoc] at hmul
    have hcancel : E₀ * E₁ + E₀ * E₁ * E₀ = E₀ * E₁ + 0 := by rw [add_zero]; exact hmul
    exact add_left_cancel hcancel
  have htr01 : Matrix.trace (E₀ * E₁) = 0 := by
    calc
      Matrix.trace (E₀ * E₁) = Matrix.trace ((E₀ * E₀) * E₁) := by rw [h0]
      _ = Matrix.trace (E₀ * (E₀ * E₁)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((E₀ * E₁) * E₀) := Matrix.trace_mul_comm E₀ (E₀ * E₁)
      _ = Matrix.trace (0 : Matrix n n R) := by rw [hmid]
      _ = 0 := Matrix.trace_zero n R
  have htr10 : Matrix.trace (E₁ * E₀) = 0 := by
    rw [Matrix.trace_mul_comm, htr01]
  rw [← h1, Matrix.trace_add, htr01, htr10, add_zero]

/-- Any idempotent matrix over `DualNumber K` has zero first-order (`snd`) trace. -/
theorem dualNumber_trace_snd_eq_zero_of_idempotent {K n : Type*} [CommRing K] [Fintype n]
    [DecidableEq n] (E : Matrix n n (DualNumber K)) (hE : E * E = E) :
    (Matrix.trace E).snd = 0 := by
  let E₀ : Matrix n n K := E.map TrivSqZeroExt.fst
  let E₁ : Matrix n n K := E.map TrivSqZeroExt.snd
  have h0 : E₀ * E₀ = E₀ := by
    ext i j
    have hij := congrArg TrivSqZeroExt.fst (congrFun (congrFun hE i) j)
    simpa [E₀, Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul] using hij
  have h1 : E₀ * E₁ + E₁ * E₀ = E₁ := by
    ext i j
    have hij := congrArg TrivSqZeroExt.snd (congrFun (congrFun hE i) j)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, E₀, E₁] at hij ⊢
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k : n,
        (E i k).fst * (E k j).snd + (E i k).snd * (E k j).fst = (E i k * E k j).snd := fun k => by
      simp [TrivSqZeroExt.snd_mul, add_comm]
    simp_rw [hterm]
    simpa [TrivSqZeroExt.snd_sum] using hij
  have htr : (Matrix.trace E).snd = Matrix.trace E₁ := by
    simp [Matrix.trace, Matrix.diag, E₁, TrivSqZeroExt.snd_sum]
  rw [htr]
  exact trace_first_order_eq_zero_of_idempotent h0 h1

/-- Any matrix over `DualNumber K` annihilated by a split square-free polynomial over `K`
has zero first-order (`snd`) trace. -/
theorem dualNumber_trace_snd_eq_zero_of_splitPoly {K n ι : Type*} [Field K] [Fintype n]
    [DecidableEq n] [DecidableEq ι] (s : Finset ι) (v : ι → K)
    (hvs : Set.InjOn v s) (hs : s.Nonempty)
    (M : Matrix n n (DualNumber K))
    (hM : Polynomial.aeval M (splitPoly s v) = 0) :
    (Matrix.trace M).snd = 0 := by
  have hdecomp := eq_sum_smul_lagrangeIdem hvs hs hM
  rw [hdecomp, Matrix.trace_sum, TrivSqZeroExt.snd_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have htr_smul : Matrix.trace (v i • lagrangeIdem s v M i) =
      v i • Matrix.trace (lagrangeIdem s v M i) := by
    simp [Matrix.trace, Matrix.diag, Finset.smul_sum]
  rw [htr_smul, TrivSqZeroExt.snd_smul,
    dualNumber_trace_snd_eq_zero_of_idempotent _ (lagrangeIdem_mul_self hvs hM hi), smul_zero]

/-- If `R₀` is a `K`-algebra spanned by `{1, δ}` with `δ * δ = 0`, and a matrix `M` over `R₀`
is annihilated by a split square-free polynomial over `K` while its trace equals
`algebraMap K R₀ c + δ`, then `δ = 0`. -/
theorem eq_zero_of_sq_zero_of_matrix_splitPoly {K R₀ n ι : Type*} [Field K] [Ring R₀]
    [Algebra K R₀] [Fintype n] [DecidableEq n] [DecidableEq ι]
    (δ : R₀) (hδ2 : δ * δ = 0)
    (hspan : ∀ r : R₀, ∃ a b : K, r = a • (1 : R₀) + b • δ)
    (s : Finset ι) (v : ι → K) (hvs : Set.InjOn v s) (hs : s.Nonempty)
    (M : Matrix n n R₀) (hM : Polynomial.aeval M (splitPoly s v) = 0)
    (c : K) (htr : Matrix.trace M = algebraMap K R₀ c + δ) :
    δ = 0 := by
  by_contra hδ_ne
  have hindep : ∀ a b : K, a • (1 : R₀) + b • δ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hmul : (a • (1 : R₀) + b • δ) * δ = 0 := by rw [hab, zero_mul]
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hδ2, smul_zero, add_zero] at hmul
    have ha : a = 0 := (smul_eq_zero.mp hmul).resolve_right hδ_ne
    rw [ha, zero_smul, zero_add] at hab
    have hb : b = 0 := (smul_eq_zero.mp hab).resolve_right hδ_ne
    exact ⟨ha, hb⟩
  let φ : DualNumber K →ₐ[K] R₀ :=
    { toFun := fun z => z.fst • (1 : R₀) + z.snd • δ
      map_one' := by simp
      map_mul' := fun z w => by
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul]
        rw [add_mul, mul_add, mul_add]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hδ2, smul_zero, add_zero,
          smul_smul, add_smul]
        rw [mul_comm (TrivSqZeroExt.fst z) (TrivSqZeroExt.fst w),
          mul_comm (TrivSqZeroExt.fst z) (TrivSqZeroExt.snd w),
          mul_comm (TrivSqZeroExt.snd z) (TrivSqZeroExt.fst w)]
        abel
      map_zero' := by simp
      map_add' := fun z w => by
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, add_smul]
        abel
      commutes' := fun k => by
        simp [Algebra.algebraMap_eq_smul_one] }
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro z w hzw
      have hdiff : (z.fst - w.fst) • (1 : R₀) + (z.snd - w.snd) • δ = 0 := by
        have h : φ z - φ w = 0 := sub_eq_zero.mpr hzw
        dsimp only [φ] at h
        rw [sub_smul, sub_smul]
        calc
          z.fst • (1 : R₀) - w.fst • (1 : R₀) + (z.snd • δ - w.snd • δ)
              = (z.fst • (1 : R₀) + z.snd • δ) - (w.fst • (1 : R₀) + w.snd • δ) := by abel
          _ = 0 := h
      obtain ⟨h1, h2⟩ := hindep _ _ hdiff
      ext
      · exact sub_eq_zero.mp h1
      · exact sub_eq_zero.mp h2
    · intro r
      obtain ⟨a, b, rfl⟩ := hspan r
      exact ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr b, by simp [φ]⟩
  let e : R₀ ≃ₐ[K] DualNumber K := (AlgEquiv.ofBijective φ hbij).symm
  let mapM : Matrix n n R₀ →ₐ[K] Matrix n n (DualNumber K) :=
    { toFun := fun A => A.map e
      map_one' := by
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.map_apply, Matrix.one_apply]
        split_ifs <;> simp
      map_mul' := fun A B => by
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      map_zero' := by
        refine Matrix.ext fun i j => ?_
        simp
      map_add' := fun A B => by
        refine Matrix.ext fun i j => ?_
        simp
      commutes' := fun k => by
        refine Matrix.ext fun i j => ?_
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.map_apply, Matrix.smul_apply,
          Matrix.one_apply, map_smul]
        split_ifs <;> simp }
  have hM' : Polynomial.aeval (mapM M) (splitPoly s v) = 0 := by
    rw [Polynomial.aeval_algHom_apply, hM, map_zero]
  have hsnd0 : (Matrix.trace (mapM M)).snd = 0 :=
    dualNumber_trace_snd_eq_zero_of_splitPoly s v hvs hs (mapM M) hM'
  have htr_map : Matrix.trace (mapM M) = e (Matrix.trace M) := by
    simp [Matrix.trace, Matrix.diag, mapM, map_sum]
  have he_tr : e (algebraMap K R₀ c + δ) = TrivSqZeroExt.inl c + TrivSqZeroExt.inr 1 := by
    apply (AlgEquiv.ofBijective φ hbij).injective
    simp only [e, AlgEquiv.apply_symm_apply]
    show algebraMap K R₀ c + δ = φ (TrivSqZeroExt.inl c + TrivSqZeroExt.inr 1)
    simp [φ, Algebra.algebraMap_eq_smul_one]
  rw [htr_map, htr, he_tr] at hsnd0
  simp at hsnd0

end DualNumberTrace

/-! ## 7. Tridiagonal Matrix Primitives and Character Obstruction -/

section TridiagAndCharacters

variable {K : Type*} [Field K]

private theorem single_mul_single_eq_zero {m : ℕ} {a b c d : Fin m} (hbc : b ≠ c) (x y : K) :
    Matrix.single a b x * Matrix.single c d y = 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkb : b = k
  · subst hkb; simp [hbc.symm]
  · simp [hkb]

/-- Every matrix unit `Matrix.single a b 1` in `Matrix (Fin m) (Fin m) K` (`2 ≤ m`) is the image
under a surjective `K`-algebra hom `φ` of an element in `ker χ` for any character `χ : A →ₐ[K] K`. -/
theorem exists_mem_ker_map_single {A : Type*} [Ring A] [Algebra K A]
    {m : ℕ} (hm : 2 ≤ m) (φ : A →ₐ[K] Matrix (Fin m) (Fin m) K) (hsurj : Function.Surjective φ)
    (χ : A →ₐ[K] K) (a b : Fin m) :
    ∃ w : A, φ w = Matrix.single a b 1 ∧ χ w = 0 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  obtain ⟨p, hp⟩ := hsurj (Matrix.single a i0 1)
  obtain ⟨q, hq⟩ := hsurj (Matrix.single i0 i1 1)
  obtain ⟨r, hr⟩ := hsurj (Matrix.single i1 b 1)
  obtain ⟨s, hs⟩ := hsurj (Matrix.single i0 i0 1)
  refine ⟨p * (s * q - q * s) * r, ?_, ?_⟩
  · rw [map_mul, map_mul, map_sub, map_mul, map_mul, hp, hq, hr, hs]
    rw [Matrix.single_mul_single_same, single_mul_single_eq_zero h01.symm,
      sub_zero, one_mul, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
      one_mul, one_mul]
  · rw [map_mul, map_mul, map_sub, map_mul, map_mul, mul_comm (χ s) (χ q), sub_self,
      mul_zero, zero_mul]

/-- If `φ : A →ₐ[K] Matrix (Fin m) (Fin m) K` is surjective with `2 ≤ m` and `χ : A →ₐ[K] K` is
a unital character, then `AlgHom.prod φ χ` is surjective, `φ` is not injective, and (when `A` is
finite-dimensional) `m * m + 1 ≤ Module.finrank K A`. -/
theorem prod_surjective_of_matrix_character {A : Type*} [Ring A] [Algebra K A]
    {m : ℕ} (hm : 2 ≤ m) (φ : A →ₐ[K] Matrix (Fin m) (Fin m) K) (hsurj : Function.Surjective φ)
    (χ : A →ₐ[K] K) :
    Function.Surjective (AlgHom.prod φ χ) ∧ ¬ Function.Injective φ ∧ ¬ Function.Bijective φ := by
  have hit_one : ∃ z : A, φ z = 1 ∧ χ z = 0 := by
    have hdiag : ∀ i : Fin m, ∃ w : A, φ w = Matrix.single i i 1 ∧ χ w = 0 :=
      fun i => exists_mem_ker_map_single hm φ hsurj χ i i
    choose w hwφ hwχ using hdiag
    refine ⟨∑ i : Fin m, w i, ?_, ?_⟩
    · rw [map_sum]
      ext i j
      simp only [Matrix.sum_apply, hwφ, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => hwχ i
  obtain ⟨z₁, hz₁φ, hz₁χ⟩ := hit_one
  have hprod : Function.Surjective (AlgHom.prod φ χ) := by
    intro ⟨M, c⟩
    obtain ⟨x, hx⟩ := hsurj M
    refine ⟨x + (c - χ x) • (1 - z₁), ?_⟩
    apply Prod.ext
    · change φ (x + (c - χ x) • (1 - z₁)) = M
      rw [map_add, map_smul, map_sub, map_one, hz₁φ, sub_self, smul_zero, add_zero, hx]
    · change χ (x + (c - χ x) • (1 - z₁)) = c
      rw [map_add, map_smul, map_sub, map_one, hz₁χ, sub_zero, smul_eq_mul, mul_one]
      ring
  have hninj : ¬ Function.Injective φ := by
    intro hinj
    have h0 : φ (1 - z₁) = φ 0 := by rw [map_sub, map_one, hz₁φ, sub_self, map_zero]
    have h1 : (1 : A) - z₁ = 0 := hinj h0
    have hχ : χ (1 - z₁) = 0 := by rw [h1, map_zero]
    rw [map_sub, map_one, hz₁χ, sub_zero] at hχ
    exact one_ne_zero hχ
  exact ⟨hprod, hninj, fun hbij => hninj hbij.1⟩

/-- Dimension lower bound from a surjective matrix representation (`m ≥ 2`) and a character. -/
theorem finrank_matrix_add_one_le_of_character {A : Type*} [Ring A] [Algebra K A]
    [Module.Finite K A] {m : ℕ} (hm : 2 ≤ m)
    (φ : A →ₐ[K] Matrix (Fin m) (Fin m) K) (hsurj : Function.Surjective φ)
    (χ : A →ₐ[K] K) :
    m * m + 1 ≤ Module.finrank K A := by
  have hprod := (prod_surjective_of_matrix_character hm φ hsurj χ).1
  have hle := finrank_le_of_surjective (AlgHom.prod φ χ) hprod
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one,
    Fintype.card_fin] at hle
  exact hle

/-- Multi-block version: if `φ : A →ₐ[K] ∀ k : ι, Matrix (Fin (m k)) (Fin (m k)) K` is surjective,
`k₀ : ι` has `2 ≤ m k₀`, and `e : A` projects onto block `k₀` under `φ` while `χ e = 1`, then
`AlgHom.prod φ χ` is surjective and `φ` is not injective. -/
theorem prod_surjective_of_pi_matrix_character {A ι : Type*} [Ring A] [Algebra K A]
    [DecidableEq ι] {m : ι → ℕ}
    (φ : A →ₐ[K] (∀ k : ι, Matrix (Fin (m k)) (Fin (m k)) K)) (hsurj : Function.Surjective φ)
    (χ : A →ₐ[K] K) (k₀ : ι) (hm : 2 ≤ m k₀)
    (e : A) (heφ : φ e = fun k => if k = k₀ then 1 else 0) (heχ : χ e = 1) :
    Function.Surjective (AlgHom.prod φ χ) ∧ ¬ Function.Injective φ ∧ ¬ Function.Bijective φ := by
  let blockMat (M : Matrix (Fin (m k₀)) (Fin (m k₀)) K) :
      ∀ k : ι, Matrix (Fin (m k)) (Fin (m k)) K :=
    fun k => if h : k = k₀ then h ▸ M else 0
  have hsingle : ∀ a b : Fin (m k₀), ∃ w : A, φ w = blockMat (Matrix.single a b 1) ∧ χ w = 0 := by
    intro a b
    let i0 : Fin (m k₀) := ⟨0, by omega⟩
    let i1 : Fin (m k₀) := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h; have hv := congrArg Fin.val h; simp [i0, i1] at hv
    obtain ⟨p, hp⟩ := hsurj (blockMat (Matrix.single a i0 1))
    obtain ⟨q, hq⟩ := hsurj (blockMat (Matrix.single i0 i1 1))
    obtain ⟨r, hr⟩ := hsurj (blockMat (Matrix.single i1 b 1))
    obtain ⟨s, hs⟩ := hsurj (blockMat (Matrix.single i0 i0 1))
    refine ⟨p * (s * q - q * s) * r, ?_, ?_⟩
    · funext k
      have hk : φ (p * (s * q - q * s) * r) k =
          φ p k * (φ s k * φ q k - φ q k * φ s k) * φ r k := by
        simp [map_mul, map_sub]
      rw [hk, hp, hq, hr, hs]
      by_cases h : k = k₀
      · subst h
        simp only [blockMat, ↓reduceDIte]
        rw [Matrix.single_mul_single_same, single_mul_single_eq_zero h01.symm,
          sub_zero, one_mul, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
          one_mul, one_mul]
      · simp [blockMat, h]
    · rw [map_mul, map_mul, map_sub, map_mul, map_mul, mul_comm (χ s) (χ q), sub_self,
        mul_zero, zero_mul]
  choose w hwφ hwχ using fun i : Fin (m k₀) => hsingle i i
  let z₀ : A := ∑ i : Fin (m k₀), w i
  have hz₀φ : φ z₀ = fun k => if k = k₀ then 1 else 0 := by
    funext k
    have hmap : φ z₀ = ∑ i : Fin (m k₀), φ (w i) := map_sum φ w _
    rw [hmap, Finset.sum_apply]
    by_cases h : k = k₀
    · subst h
      simp only [↓reduceIte, hwφ, blockMat, ↓reduceDIte]
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [hri]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · simp [h, hwφ, blockMat]
  have hz₀χ : χ z₀ = 0 := by
    change χ (∑ i : Fin (m k₀), w i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hwχ i
  have hprod : Function.Surjective (AlgHom.prod φ χ) := by
    intro ⟨M, c⟩
    obtain ⟨x, hx⟩ := hsurj M
    refine ⟨x + (c - χ x) • (e - z₀), ?_⟩
    apply Prod.ext
    · change φ (x + (c - χ x) • (e - z₀)) = M
      rw [map_add, map_smul, map_sub, heφ, hz₀φ, sub_self, smul_zero, add_zero, hx]
    · change χ (x + (c - χ x) • (e - z₀)) = c
      rw [map_add, map_smul, map_sub, heχ, hz₀χ, sub_zero, smul_eq_mul, mul_one]
      ring
  have hninj : ¬ Function.Injective φ := by
    intro hinj
    have h0 : φ (e - z₀) = φ 0 := by rw [map_sub, heφ, hz₀φ, sub_self, map_zero]
    have h1 : e - z₀ = 0 := hinj h0
    have hχ : χ (e - z₀) = 0 := by rw [h1, map_zero]
    rw [map_sub, heχ, hz₀χ, sub_zero] at hχ
    exact one_ne_zero hχ
  exact ⟨hprod, hninj, fun hbij => hninj hbij.1⟩

/-- Standard `m × m` tridiagonal matrix with diagonal `d`, superdiagonal `sup`, and subdiagonal
`sub`. -/
def tridiagMatrix {m : ℕ} (d : ℕ → K) (sup sub : ℕ → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j =>
    if i.val = j.val then d i.val
    else if i.val + 1 = j.val then sup i.val
    else if j.val + 1 = i.val then sub j.val
    else 0

theorem tridiagMatrix_apply_diag {m : ℕ} (d sup sub : ℕ → K) (i : Fin m) :
    tridiagMatrix d sup sub i i = d i.val := by
  simp [tridiagMatrix]

theorem tridiagMatrix_apply_sup {m : ℕ} (d sup sub : ℕ → K) (i j : Fin m) (h : i.val + 1 = j.val) :
    tridiagMatrix d sup sub i j = sup i.val := by
  have hne : i.val ≠ j.val := by omega
  simp [tridiagMatrix, hne, h]

theorem tridiagMatrix_apply_sub {m : ℕ} (d sup sub : ℕ → K) (i j : Fin m) (h : j.val + 1 = i.val) :
    tridiagMatrix d sup sub i j = sub j.val := by
  have hne1 : i.val ≠ j.val := by omega
  have hne2 : i.val + 1 ≠ j.val := by omega
  simp [tridiagMatrix, hne1, hne2, h]

theorem tridiagMatrix_apply_zero {m : ℕ} (d sup sub : ℕ → K) (i j : Fin m)
    (h0 : i.val ≠ j.val) (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    tridiagMatrix d sup sub i j = 0 := by
  simp [tridiagMatrix, h0, h1, h2]

/-- Shift of characteristic polynomial under scalar translation:
`(M - c • 1).charpoly = M.charpoly.comp (X + C c)`. -/
theorem charpoly_sub_smul_one {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (c : K) :
    (M - c • (1 : Matrix (Fin m) (Fin m) K)).charpoly = M.charpoly.comp (X + C c) := by
  have hcomp : M.charpoly.comp (X + C c) =
      (Matrix.charmatrix M).det.comp (X + C c) := rfl
  rw [hcomp, Matrix.charpoly]
  let f : K[X] →+* K[X] := Polynomial.eval₂RingHom C (X + C c)
  have hf_comp : ∀ p : K[X], f p = p.comp (X + C c) := fun _ => rfl
  rw [← hf_comp, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, map_sub]
  split_ifs with h
  · subst h
    have hX : f X = X + C c := Polynomial.eval₂_X C (X + C c)
    have hC : f (C (M i i)) = C (M i i) := Polynomial.eval₂_C C (X + C c)
    rw [hX, hC]
    ring
  · have h0 : f 0 = 0 := map_zero f
    have hC : f (C (M i j)) = C (M i j) := Polynomial.eval₂_C C (X + C c)
    rw [h0, hC, map_zero, sub_zero]

/-- Darboux characteristic-polynomial step: if `M - λ • 1 = L * U` and `U * L = M' - λ • 1`
for rectangular factors `L : Matrix (Fin (n + 1)) (Fin n) K` and `U : Matrix (Fin n) (Fin (n + 1)) K`,
then `M.charpoly = (X - C λ) * M'.charpoly`. -/
theorem charpoly_of_darboux_factorization {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (M' : Matrix (Fin n) (Fin n) K)
    (L : Matrix (Fin (n + 1)) (Fin n) K) (U : Matrix (Fin n) (Fin (n + 1)) K) (lam : K)
    (hLU : M - lam • 1 = L * U) (hUL : U * L = M' - lam • 1) :
    M.charpoly = (X - C lam) * M'.charpoly := by
  have h1 : (L * U).charpoly = X * (U * L).charpoly := by
    have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin (n + 1)) := by simp
    have h := Matrix.charpoly_mul_comm_of_le L U hle
    simpa [Fintype.card_fin] using h
  rw [← hLU, hUL, charpoly_sub_smul_one, charpoly_sub_smul_one] at h1
  have h2 := congrArg (fun p : K[X] => p.comp (X - C lam)) h1
  have hcancel : (X + C lam).comp (X - C lam) = X := by
    simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
  simp only [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc, hcancel,
    Polynomial.comp_X] at h2
  exact h2

/-- Two tridiagonal matrices with identical diagonal and identical off-diagonal products
`sup₁ i * sub₁ i = sup₂ i * sub₂ i` (with nonzero `sup₁ i` and `sup₂ i` for `i + 1 < m`) are
diagonally conjugate, hence have equal characteristic polynomials. -/
theorem tridiag_charpoly_eq_of_prod_eq {m : ℕ} (d sup₁ sub₁ sup₂ sub₂ : ℕ → K)
    (hprod : ∀ i, i + 1 < m → sup₁ i * sub₁ i = sup₂ i * sub₂ i)
    (hsup₁ : ∀ i, i + 1 < m → sup₁ i ≠ 0)
    (hsup₂ : ∀ i, i + 1 < m → sup₂ i ≠ 0) :
    (tridiagMatrix (m := m) d sup₁ sub₁).charpoly =
      (tridiagMatrix (m := m) d sup₂ sub₂).charpoly := by
  let scale : ℕ → K := Nat.rec 1 (fun i prev => prev * (sup₁ i * (sup₂ i)⁻¹))
  have hscale_ne : ∀ i, i < m → scale i ≠ 0 := by
    intro i hi
    induction i with
    | zero => exact one_ne_zero
    | succ i ih =>
      exact mul_ne_zero (ih (by omega)) (mul_ne_zero (hsup₁ i hi) (inv_ne_zero (hsup₂ i hi)))
  let Dmat : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i => scale i.val
  let Dinv : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i => (scale i.val)⁻¹
  have hDDinv : Dmat * Dinv = 1 := by
    ext i j
    simp only [Dmat, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hscale_ne i.val i.isLt)
    · rfl
  have hDinvD : Dinv * Dmat = 1 := by
    ext i j
    simp only [Dmat, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (hscale_ne i.val i.isLt)
    · rfl
  have hconj : Dmat * tridiagMatrix (m := m) d sup₁ sub₁ * Dinv =
      tridiagMatrix (m := m) d sup₂ sub₂ := by
    ext i j
    simp only [Dmat, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hsi : scale i.val ≠ 0 := hscale_ne i.val i.isLt
    have hsj : scale j.val ≠ 0 := hscale_ne j.val j.isLt
    by_cases h0 : i.val = j.val
    · have hij : i = j := Fin.ext h0
      subst hij
      rw [tridiagMatrix_apply_diag, tridiagMatrix_apply_diag]
      field_simp [hsi]
    · by_cases h1 : i.val + 1 = j.val
      · rw [tridiagMatrix_apply_sup _ _ _ i j h1, tridiagMatrix_apply_sup _ _ _ i j h1]
        have hstep : scale j.val = scale i.val * (sup₁ i.val * (sup₂ i.val)⁻¹) := by
          rw [← h1]
        have hs1 : sup₁ i.val ≠ 0 := hsup₁ i.val (by omega)
        have hs2 : sup₂ i.val ≠ 0 := hsup₂ i.val (by omega)
        rw [hstep]
        field_simp [hsi, hs1, hs2]
      · by_cases h2 : j.val + 1 = i.val
        · rw [tridiagMatrix_apply_sub _ _ _ i j h2, tridiagMatrix_apply_sub _ _ _ i j h2]
          have hstep : scale i.val = scale j.val * (sup₁ j.val * (sup₂ j.val)⁻¹) := by
            rw [← h2]
          have hs2 : sup₂ j.val ≠ 0 := hsup₂ j.val (by omega)
          have hp := hprod j.val (by omega)
          rw [hstep]
          calc
            scale j.val * (sup₁ j.val * (sup₂ j.val)⁻¹) * sub₁ j.val * (scale j.val)⁻¹
                = (sup₁ j.val * sub₁ j.val) * (sup₂ j.val)⁻¹ := by field_simp [hsj, hs2]
            _ = (sup₂ j.val * sub₂ j.val) * (sup₂ j.val)⁻¹ := by rw [hp]
            _ = sub₂ j.val := by field_simp [hs2]
        · rw [tridiagMatrix_apply_zero _ _ _ i j h0 h1 h2,
            tridiagMatrix_apply_zero _ _ _ i j h0 h1 h2]
          simp
  calc
    (tridiagMatrix (m := m) d sup₁ sub₁).charpoly
        = ((Dinv * Dmat) * tridiagMatrix (m := m) d sup₁ sub₁).charpoly := by rw [hDinvD, one_mul]
    _ = (Dinv * (Dmat * tridiagMatrix (m := m) d sup₁ sub₁)).charpoly := by rw [Matrix.mul_assoc]
    _ = (Dmat * tridiagMatrix (m := m) d sup₁ sub₁ * Dinv).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (tridiagMatrix (m := m) d sup₂ sub₂).charpoly := by rw [hconj]

/-- If a `K`-algebra hom `φ : R →ₐ[K] Matrix (Fin m) (Fin m) K` hits a diagonal matrix with
distinct diagonal entries `diagA` and a tridiagonal matrix with nonvanishing superdiagonal and
subdiagonal entries, then `φ` is surjective. -/
theorem tridiag_surjective_of_distinct_diag {R : Type*} [Ring R] [Algebra K R] {m : ℕ}
    (φ : R →ₐ[K] Matrix (Fin m) (Fin m) K)
    (diagA : Fin m → K) (hinj : Function.Injective diagA)
    (dB supB subB : ℕ → K)
    (hsup : ∀ i, i + 1 < m → supB i ≠ 0) (hsub : ∀ i, i + 1 < m → subB i ≠ 0)
    (hA : ∃ a : R, φ a = Matrix.diagonal diagA)
    (hB : ∃ b : R, φ b = tridiagMatrix (m := m) dB supB subB) :
    Function.Surjective φ := by
  by_cases hm : m = 0
  · subst hm
    intro M
    refine ⟨0, ?_⟩
    ext i; exact Fin.elim0 i
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have hdiag_hit : ∀ i : Fin m, ∃ x : R, φ x = Matrix.single i i 1 := by
      intro i
      refine ⟨Polynomial.aeval a (Lagrange.basis Finset.univ diagA i), ?_⟩
      rw [← Polynomial.aeval_algHom_apply, ha]
      have hdiag_eval : ∀ (p : K[X]),
          Polynomial.aeval (Matrix.diagonal diagA) p = Matrix.diagonal (fun j => p.eval (diagA j)) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, hp, hq]
          ext r c
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Polynomial.eval_add]
          split_ifs <;> simp
        | monomial n c =>
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
          ext r c
          simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
            Matrix.diagonal_pow, Matrix.diagonal_apply, Polynomial.eval_monomial, smul_eq_mul]
          by_cases hrc : r = c
          · subst hrc
            rw [Finset.sum_eq_single r]
            · simp
            · intro k _ hkr; simp [hkr.symm]
            · intro hr; exact (hr (Finset.mem_univ r)).elim
          · simp only [hrc, ↓reduceIte]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hrk : r = k
            · subst hrk; simp [hrc]
            · simp [hrk]
      rw [hdiag_eval]
      ext r c
      simp only [Matrix.diagonal_apply, Matrix.single_apply]
      by_cases hrc : r = c
      · subst hrc
        by_cases hri : i = r
        · subst hri
          simp [Lagrange.eval_basis_self (Set.injOn_of_injective hinj) (Finset.mem_univ i)]
        · simp [hri, Lagrange.eval_basis_of_ne hri (Finset.mem_univ r)]
      · simp only [hrc, ↓reduceIte]
        by_cases hri : i = r
        · subst hri; simp [hrc]
        · simp [hri]
    have hstep_up : ∀ (i : ℕ) (hi : i + 1 < m),
        ∃ x : R, φ x = Matrix.single ⟨i, by omega⟩ ⟨i + 1, hi⟩ 1 := by
      intro i hi
      obtain ⟨e1, he1⟩ := hdiag_hit ⟨i, by omega⟩
      obtain ⟨e2, he2⟩ := hdiag_hit ⟨i + 1, hi⟩
      refine ⟨(supB i)⁻¹ • (e1 * b * e2), ?_⟩
      rw [map_smul, map_mul, map_mul, he1, hb, he2]
      ext r c
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hrc : (⟨i, by omega⟩ : Fin m) = r ∧ (⟨i + 1, hi⟩ : Fin m) = c
      · rcases hrc with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨i + 1, hi⟩]
        · rw [Finset.sum_eq_single ⟨i, by omega⟩]
          · simp only [and_self, ↓reduceIte, one_mul, mul_one]
            rw [tridiagMatrix_apply_sup _ _ _ ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl]
            exact inv_mul_cancel₀ (hsup i hi)
          · intro k _ hk; simp [hk.symm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro k _ hk; simp [hk.symm]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · simp only [hrc, ↓reduceIte]
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkc : (⟨i + 1, hi⟩ : Fin m) = k ∧ (⟨i + 1, hi⟩ : Fin m) = c
        · rcases hkc with ⟨rfl, rfl⟩
          have hrne : (⟨i, by omega⟩ : Fin m) ≠ r := fun hr => hrc ⟨hr, rfl⟩
          have h0 : ∑ x : Fin m, (if (⟨i, by omega⟩ : Fin m) = r ∧ (⟨i, by omega⟩ : Fin m) = x then (1 : K) else 0) *
              tridiagMatrix (m := m) dB supB subB x ⟨i + 1, hi⟩ = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [hrne]
          rw [h0, zero_mul]
        · simp [hkc]
    have hstep_dn : ∀ (i : ℕ) (hi : i + 1 < m),
        ∃ x : R, φ x = Matrix.single ⟨i + 1, hi⟩ ⟨i, by omega⟩ 1 := by
      intro i hi
      obtain ⟨e1, he1⟩ := hdiag_hit ⟨i + 1, hi⟩
      obtain ⟨e2, he2⟩ := hdiag_hit ⟨i, by omega⟩
      refine ⟨(subB i)⁻¹ • (e1 * b * e2), ?_⟩
      rw [map_smul, map_mul, map_mul, he1, hb, he2]
      ext r c
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hrc : (⟨i + 1, hi⟩ : Fin m) = r ∧ (⟨i, by omega⟩ : Fin m) = c
      · rcases hrc with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨i, by omega⟩]
        · rw [Finset.sum_eq_single ⟨i + 1, hi⟩]
          · simp only [and_self, ↓reduceIte, one_mul, mul_one]
            rw [tridiagMatrix_apply_sub _ _ _ ⟨i + 1, hi⟩ ⟨i, by omega⟩ rfl]
            exact inv_mul_cancel₀ (hsub i hi)
          · intro k _ hk; simp [hk.symm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro k _ hk; simp [hk.symm]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · simp only [hrc, ↓reduceIte]
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkc : (⟨i, by omega⟩ : Fin m) = k ∧ (⟨i, by omega⟩ : Fin m) = c
        · rcases hkc with ⟨rfl, rfl⟩
          have hrne : (⟨i + 1, hi⟩ : Fin m) ≠ r := fun hr => hrc ⟨hr, rfl⟩
          have h0 : ∑ x : Fin m, (if (⟨i + 1, hi⟩ : Fin m) = r ∧ (⟨i + 1, hi⟩ : Fin m) = x then (1 : K) else 0) *
              tridiagMatrix (m := m) dB supB subB x ⟨i, by omega⟩ = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [hrne]
          rw [h0, zero_mul]
        · simp [hkc]
    have hup_chain : ∀ (i k : ℕ) (hik : i + k < m),
        ∃ x : R, φ x = Matrix.single ⟨i, by omega⟩ ⟨i + k, hik⟩ 1 := by
      intro i k
      induction k with
      | zero => intro hik; simpa using hdiag_hit ⟨i, hik⟩
      | succ k ih =>
        intro hik
        obtain ⟨x, hx⟩ := ih (by omega)
        obtain ⟨y, hy⟩ := hstep_up (i + k) (by omega)
        refine ⟨x * y, ?_⟩
        rw [map_mul, hx, hy]
        have heq : (⟨i + k + 1, by omega⟩ : Fin m) = ⟨i + (k + 1), hik⟩ := by
          apply Fin.ext; dsimp; omega
        rw [Matrix.single_mul_single_same, one_mul, heq]
    have hdn_chain : ∀ (j k : ℕ) (hjk : j + k < m),
        ∃ x : R, φ x = Matrix.single ⟨j + k, hjk⟩ ⟨j, by omega⟩ 1 := by
      intro j k
      induction k with
      | zero => intro hjk; simpa using hdiag_hit ⟨j, hjk⟩
      | succ k ih =>
        intro hjk
        obtain ⟨x, hx⟩ := hstep_dn (j + k) (by omega)
        obtain ⟨y, hy⟩ := ih (by omega)
        refine ⟨x * y, ?_⟩
        rw [map_mul, hx, hy]
        have heq : (⟨j + k + 1, by omega⟩ : Fin m) = ⟨j + (k + 1), hjk⟩ := by
          apply Fin.ext; dsimp; omega
        rw [Matrix.single_mul_single_same, one_mul, heq]
    have hall : ∀ i j : Fin m, ∃ x : R, φ x = Matrix.single i j 1 := by
      intro i j
      by_cases hij : i.val ≤ j.val
      · obtain ⟨x, hx⟩ := hup_chain i.val (j.val - i.val) (by omega)
        refine ⟨x, ?_⟩
        convert hx using 2
        apply Fin.ext; dsimp; omega
      · obtain ⟨x, hx⟩ := hdn_chain j.val (i.val - j.val) (by omega)
        refine ⟨x, ?_⟩
        convert hx using 2
        apply Fin.ext; dsimp; omega
    choose u hu using hall
    intro M
    refine ⟨∑ i : Fin m, ∑ j : Fin m, M i j • u i j, ?_⟩
    simp only [map_sum, map_smul, hu]
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hjc; simp [hjc]
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    · intro i _ hir
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hir]
    · intro hr; exact (hr (Finset.mem_univ r)).elim

/-- If an `m × m` tridiagonal matrix `M` over a field `K` has all superdiagonal entries nonzero
and is annihilated by a split square-free polynomial `splitPoly s v`, then its trace is the sum of
`v j` over a subset `T ⊆ s` of cardinality `m`. -/
theorem tridiag_trace_mem_subset_sum {m : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → K) (hvs : Set.InjOn v s) (hs : s.Nonempty)
    (M : Matrix (Fin m) (Fin m) K)
    (htridiag : ∀ i j : Fin m, i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → M i j = 0)
    (hsup : ∀ (i : ℕ) (hi : i + 1 < m), M ⟨i, by omega⟩ ⟨i + 1, hi⟩ ≠ 0)
    (hM : Polynomial.aeval M (splitPoly s v) = 0) :
    ∃ T : Finset ι, T ⊆ s ∧ T.card = m ∧ Matrix.trace M = ∑ j ∈ T, v j := by
  classical
  by_cases hm : m = 0
  · subst hm
    refine ⟨∅, Finset.empty_subset s, rfl, ?_⟩
    simp [Matrix.trace]
  · let E : ι → Matrix (Fin m) (Fin m) K := fun j => lagrangeIdem s v M j
    have hsumE : ∑ j ∈ s, E j = 1 := sum_lagrangeIdem hvs hs
    have hdecomp : M = ∑ j ∈ s, v j • E j := eq_sum_smul_lagrangeIdem hvs hs hM
    -- Every vector in ker (M - v j • 1) is uniquely determined by its 0-th coordinate.
    have hker_inj : ∀ (j : ι) (z : Fin m → K),
        (M - v j • (1 : Matrix (Fin m) (Fin m) K)).mulVec z = 0 →
        z ⟨0, by omega⟩ = 0 → z = 0 := by
      intro j z hz hz0
      have hcoord : ∀ k (hk : k < m), z ⟨k, hk⟩ = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          cases k with
          | zero => exact hz0
          | succ k =>
            have hrow := congrFun hz ⟨k, by omega⟩
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.sub_apply,
              Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hrow
            rw [Finset.sum_eq_single ⟨k + 1, hk⟩] at hrow
            · have hne : (⟨k, by omega⟩ : Fin m) ≠ ⟨k + 1, hk⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp only [hne, ↓reduceIte, mul_zero, sub_zero] at hrow
              exact (mul_eq_zero.mp hrow).resolve_left (hsup k hk)
            · intro r _ hrne
              by_cases hrle : r.val ≤ k
              · have hzr : z r = 0 := by
                  have h := ih r.val (by omega) r.isLt
                  simpa using h
                rw [hzr, mul_zero]
              · have hgt : k + 1 < r.val := by
                  have : r.val ≠ k + 1 := fun h => hrne (Fin.ext h)
                  omega
                have hM0 : M ⟨k, by omega⟩ r = 0 := by
                  apply htridiag ⟨k, by omega⟩ r
                  · dsimp; omega
                  · dsimp; omega
                  · dsimp; omega
                have hne : (⟨k, by omega⟩ : Fin m) ≠ r := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [hM0, hne]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      funext i
      exact hcoord i.val i.isLt
    -- Every column of E j lies in ker (M - v j • 1).
    have hE_ker : ∀ (j : ι) (x : Fin m → K),
        (M - v j • (1 : Matrix (Fin m) (Fin m) K)).mulVec ((E j).mulVec x) = 0 := by
      intro j x
      rw [Matrix.mulVec_mulVec, sub_mul, smul_mul_assoc, one_mul, mul_lagrangeIdem hvs hM,
        sub_self, Matrix.zero_mulVec]
    -- Any two vectors in range (E j).mulVecLin are proportional, so if E j ≠ 0 it has rank 1 and trace 1.
    have hE_prop : ∀ j ∈ s, ∀ (w : Fin m → K), w ≠ 0 → (E j).mulVec w = w →
        ∀ x : Fin m → K, ∃ c : K, (E j).mulVec x = c • w := by
      intro j _ w hw hEw x
      have hw0 : w ⟨0, by omega⟩ ≠ 0 := by
        intro h0
        have hker : (M - v j • 1).mulVec w = 0 := by rw [← hEw]; exact hE_ker j w
        exact hw (hker_inj j w hker h0)
      let c : K := (E j).mulVec x ⟨0, by omega⟩ * (w ⟨0, by omega⟩)⁻¹
      refine ⟨c, ?_⟩
      have hdiff_ker : (M - v j • 1).mulVec ((E j).mulVec x - c • w) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hE_ker j x, ← hEw, hE_ker j w, smul_zero, sub_zero]
      have hdiff0 : ((E j).mulVec x - c • w) ⟨0, by omega⟩ = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
        field_simp [hw0]
        ring
      exact sub_eq_zero.mp (hker_inj j _ hdiff_ker hdiff0)
    have hE_trace : ∀ j ∈ s, E j ≠ 0 → Matrix.trace (E j) = 1 ∧
        ∃ w : Fin m → K, w ≠ 0 ∧ (E j).mulVec w = w := by
      intro j hj hne
      have hex : ∃ c : Fin m, (E j).mulVec (Pi.single c 1) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        ext r c
        have h := congrFun (hall c) r
        simpa [Matrix.mulVec_single, Matrix.col] using h
      obtain ⟨c₀, hc₀⟩ := hex
      let w : Fin m → K := (E j).mulVec (Pi.single c₀ 1)
      have hEj_idem : E j * E j = E j := lagrangeIdem_mul_self hvs hM hj
      have hEw : (E j).mulVec w = w := by
        simp only [w, Matrix.mulVec_mulVec, hEj_idem]
      have hcol : ∀ k : Fin m, ∃ α : K, (E j).mulVec (Pi.single k 1) = α • w :=
        fun k => hE_prop j hj w hc₀ hEw (Pi.single k 1)
      choose α hα using hcol
      have hE_eq : ∀ r k : Fin m, E j r k = α k * w r := by
        intro r k
        have h := congrFun (hα k) r
        simpa [Matrix.mulVec_single, Matrix.col, Pi.smul_apply, smul_eq_mul] using h
      have htr_mul : Matrix.trace (E j) • E j = E j := by
        ext r k
        have h1 := congrFun (congrFun hEj_idem r) k
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag] at h1 ⊢
        calc
          (∑ t : Fin m, E j t t) * E j r k = ∑ t : Fin m, E j t t * E j r k := Finset.sum_mul _ _ _
          _ = ∑ t : Fin m, E j r t * E j t k := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [hE_eq t t, hE_eq r k, hE_eq r t, hE_eq t k]
              ring
          _ = E j r k := h1
      have htr1 : Matrix.trace (E j) = 1 := by
        have h0 : (Matrix.trace (E j) - 1) • E j = 0 := by
          rw [sub_smul, one_smul, htr_mul, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)
      exact ⟨htr1, w, hc₀, hEw⟩
    let T : Finset ι := s.filter (fun j => E j ≠ 0)
    have hTsub : T ⊆ s := Finset.filter_subset _ _
    have htrM : Matrix.trace M = ∑ j ∈ T, v j := by
      rw [hdecomp, Matrix.trace_sum]
      rw [← Finset.sum_subset hTsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
        have hjne : E j ≠ 0 := (Finset.mem_filter.mp hj).2
        have htr : Matrix.trace (v j • E j) = v j * Matrix.trace (E j) := by
          simp [Matrix.trace, Matrix.diag, Finset.mul_sum]
        rw [htr, (hE_trace j hjs hjne).1, mul_one]
      · intro j hjs hjnot
        have h0 : E j = 0 := by
          by_contra hne
          exact hjnot (Finset.mem_filter.mpr ⟨hjs, hne⟩)
        rw [h0, smul_zero, Matrix.trace_zero]
    -- Show T.card = m by exhibiting a basis of (Fin m → K) indexed by T.
    have hex_w : ∀ j : T, ∃ w : Fin m → K, w ≠ 0 ∧ (E j.val).mulVec w = w := fun j =>
      (hE_trace j.val (Finset.mem_filter.mp j.property).1 (Finset.mem_filter.mp j.property).2).2
    choose w hw_ne hEw using hex_w
    have hind : LinearIndependent K w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have hmul := congrArg (E j.val).mulVec hg
      rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hmul
      rw [Finset.sum_eq_single j] at hmul
      · rw [Matrix.mulVec_smul, hEw j] at hmul
        exact (smul_eq_zero.mp hmul).resolve_right (hw_ne j)
      · intro k _ hkj
        rw [Matrix.mulVec_smul, ← hEw k, Matrix.mulVec_mulVec,
          lagrangeIdem_mul_of_ne hvs hM (Finset.mem_filter.mp k.property).1
            (fun heq => hkj (Subtype.ext heq).symm),
          Matrix.zero_mulVec, smul_zero]
      · intro hj'; exact (hj' (Finset.mem_univ j)).elim
    have hsp : ⊤ ≤ Submodule.span K (Set.range w) := by
      intro x _
      have hx : x = ∑ j ∈ s, (E j).mulVec x := by
        calc
          x = (1 : Matrix (Fin m) (Fin m) K).mulVec x := (Matrix.one_mulVec x).symm
          _ = (∑ j ∈ s, E j).mulVec x := by rw [hsumE]
          _ = ∑ j ∈ s, (E j).mulVec x := by
            ext r
            simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
            exact Finset.sum_comm
      rw [hx]
      refine Submodule.sum_mem _ fun j hjs => ?_
      by_cases hjne : E j = 0
      · rw [hjne, Matrix.zero_mulVec]; exact Submodule.zero_mem _
      · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hjs, hjne⟩
        obtain ⟨c, hc⟩ := hE_prop j hjs (w ⟨j, hjT⟩) (hw_ne ⟨j, hjT⟩) (hEw ⟨j, hjT⟩) x
        rw [hc]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨j, hjT⟩, rfl⟩)
    let B : Module.Basis T K (Fin m → K) := Module.Basis.mk hind hsp
    have hcard : T.card = m := by
      have h1 := Module.finrank_eq_card_basis B
      rw [Module.finrank_fin_fun, Fintype.card_coe] at h1
      exact h1.symm
    exact ⟨T, hTsub, hcard, htrM⟩

end TridiagAndCharacters

end CrampeVinetZaimi.AlgebraCore
