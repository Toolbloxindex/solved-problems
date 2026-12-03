-- sprint: S125
-- model: gpt-6.2-sol
-- Adapted from the earlier factory proof attempt for this target.
import OMAStatements.S_mo_401750

namespace OMA.Mo401750
open S_mo_401750
open scoped Pointwise

universe u v
abbrev Mat (n : ℕ) (k : Type*) := Matrix (Fin n) (Fin n) k
abbrev Poly (n : ℕ) (k : Type*) [CommSemiring k] := MvPolynomial (Fin n × Fin n) k

variable {k : Type u} [CommRing k] {n : ℕ}
variable {R : Type v} [CommRing R] [Algebra k R]

noncomputable def evaluate (x : Mat n R) : Poly n k →+* R :=
  MvPolynomial.eval₂Hom (algebraMap k R) (fun ij => x ij.1 ij.2)

noncomputable def peval (x : Mat n R) (p : Mat n (Poly n k)) : Mat n R :=
  p.map (evaluate x)

noncomputable def vars : Mat n (Poly n k) :=
  Matrix.of fun i j => MvPolynomial.X (i,j)

@[simp] lemma peval_vars (x : Mat n R) : peval x (vars : Mat n (Poly n k)) = x := by
  apply Matrix.ext
  intro i j
  simp [peval, vars, evaluate]

@[simp] lemma peval_mul (x : Mat n R) (p q : Mat n (Poly n k)) :
    peval x (p*q) = peval x p * peval x q :=
  Matrix.map_mul

@[simp] lemma peval_one (x : Mat n R) : peval x (1 : Mat n (Poly n k)) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [peval, Matrix.one_apply, h]

noncomputable def subst (p q : Mat n (Poly n k)) : Mat n (Poly n k) :=
  p.map (MvPolynomial.bind₁ (fun ij => q ij.1 ij.2))

@[simp] lemma peval_subst (x : Mat n R) (p q : Mat n (Poly n k)) :
    peval x (subst p q) = peval (peval x q) p := by
  apply Matrix.ext
  intro i j
  exact MvPolynomial.eval₂Hom_bind₁ _ _ _ _

end OMA.Mo401750

namespace OMA.Mo401750
open S_mo_401750
open scoped Pointwise
variable {k : Type u} [Field k] {n : ℕ}
variable {R : Type v} [CommRing R] [Algebra k R]

lemma mem_affine_iff {S : Set (Mat n k)} {x : Mat n R} :
    x ∈ affinePoints S R ↔
      ∀ p : Poly n k, (∀ a ∈ S, evaluate a p = 0) → evaluate x p = 0 := by
  constructor
  · intro h p hp
    apply h p
    rintro _ ⟨a,ha,rfl⟩
    exact hp a ha
  · intro h p hp
    exact h p (fun a ha => hp _ ⟨a,ha,rfl⟩)

lemma evaluate_bind (p : Mat n (Poly n k)) (x : Mat n R) (f : Poly n k) :
    evaluate x (MvPolynomial.bind₁ (fun ij => p ij.1 ij.2) f) =
      evaluate (peval x p) f := by
  exact MvPolynomial.eval₂Hom_bind₁ _ _ _ _

lemma peval_preserve {S T : Set (Mat n k)} (p : Mat n (Poly n k))
    (h : ∀ a ∈ S, peval a p ∈ T) {x : Mat n R} (hx : x ∈ affinePoints S R) :
    peval x p ∈ affinePoints T R := by
  apply mem_affine_iff.mpr
  intro f hf
  rw [← evaluate_bind]
  apply mem_affine_iff.mp hx
  intro a ha
  rw [evaluate_bind]
  exact hf _ (h a ha)

lemma peval_agree {S : Set (Mat n k)} {p q : Mat n (Poly n k)}
    (h : ∀ a ∈ S, peval a p = peval a q) {x : Mat n R} (hx : x ∈ affinePoints S R) :
    peval x p = peval x q := by
  apply Matrix.ext
  intro i j
  have he := mem_affine_iff.mp hx (p i j - q i j) (fun a ha => by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun m : Mat n k => m i j) (h a ha)))
  rw [map_sub, sub_eq_zero] at he
  exact he

lemma evaluate_map_base (x : Mat n k) (p : Poly n k) :
    evaluate (x.map (algebraMap k R)) p = algebraMap k R (evaluate x p) := by
  change MvPolynomial.eval₂Hom _ _ _ = ((algebraMap k R).comp (MvPolynomial.eval₂Hom _ _)) _
  rw [MvPolynomial.comp_eval₂Hom]
  rfl

lemma scalar_extension_zero {S : Set (Mat n k)} (p : Poly n R)
    (hp : ∀ a ∈ S, evaluate (k:=R) (a.map (algebraMap k R)) p = 0)
    {x : Mat n R} (hx : x ∈ affinePoints S R) : evaluate (k:=R) x p = 0 := by
  classical
  let b := Module.Free.chooseBasis k R
  let I := p.support.biUnion (fun m => (b.repr (p.coeff m)).support)
  let q (i : Module.Free.ChooseBasisIndex k R) : Poly n k :=
    ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (p.coeff m) i)
  have he (y : Mat n R) :
      evaluate (k:=R) y p = ∑ i ∈ I, evaluate y (q i) * b i := by
    have hq (i) : evaluate y (q i) =
        ∑ m ∈ p.support, algebraMap k R (b.repr (p.coeff m) i) *
          m.prod (fun ij e => (y ij.1 ij.2)^e) := by
      simp only [q, map_sum, evaluate, MvPolynomial.eval₂Hom_monomial]
    simp only [hq, Finset.sum_mul]
    rw [Finset.sum_comm]
    change MvPolynomial.eval₂ (algebraMap R R) _ p = _
    rw [MvPolynomial.eval₂_eq]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hr : p.coeff m = ∑ i ∈ I, algebraMap k R (b.repr (p.coeff m) i) * b i := by
      calc
        _ = Finsupp.linearCombination k (⇑b) (b.repr (p.coeff m)) :=
          (b.linearCombination_repr _).symm
        _ = _ := by
          rw [Finsupp.linearCombination_apply]
          change (∑ i ∈ (b.repr (p.coeff m)).support, _ ) = _
          simp only [Algebra.smul_def]
          apply Finset.sum_subset (fun i hi => Finset.mem_biUnion.mpr ⟨m,hm,hi⟩)
          intro i hi hin
          have h0 := Finsupp.notMem_support_iff.mp hin
          simp [h0]
    conv_lhs => rw [hr, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finsupp.prod]
    ring
  rw [he]
  apply Finset.sum_eq_zero
  intro i hi
  suffices hi' : ∀ a ∈ S, evaluate a (q i) = 0 by
    rw [mem_affine_iff.mp hx (q i) hi', zero_mul]
  intro a ha
  have hh := he (a.map (algebraMap k R))
  rw [hp a ha] at hh
  simp only [evaluate_map_base, ← Algebra.smul_def] at hh
  have hh' := congrArg (b.coord i) hh
  simp only [map_zero, map_sum, map_smul] at hh'
  rw [Finset.sum_eq_single i] at hh'
  · simpa [Module.Basis.coord_apply] using hh'.symm
  · intro j hj hji
    simp [Module.Basis.coord_apply, hji, Ne.symm hji]
  · exact fun h => (h hi).elim

lemma evaluate_polynomial_matrix {S T : Type*} [CommRing S] [CommRing T]
    (c : k →+* S) (d : S →+* T) (y : Mat n T) (p : Mat n (Poly n S)) (q : Poly n k) :
    MvPolynomial.eval₂Hom d (fun ij => y ij.1 ij.2)
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp c) (fun ij => p ij.1 ij.2) q) =
      MvPolynomial.eval₂Hom (d.comp c)
        (fun ij => MvPolynomial.eval₂Hom d (fun ij' => y ij'.1 ij'.2) (p ij.1 ij.2)) q := by
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
  have hh : (MvPolynomial.eval₂Hom d (fun ij : Fin n × Fin n => y ij.1 ij.2)).comp (MvPolynomial.C.comp c) =
      d.comp c := by
    exact (RingHom.comp_assoc _ _ _).symm.trans (congrArg (fun g => g.comp c)
      (MvPolynomial.eval₂Hom_comp_C d _))
  rw [hh]

@[simp] lemma peval_coeff {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (x : Mat n B) (b : Mat n A) :
    peval x (b.map (MvPolynomial.C : A →+* Poly n A)) = b.map (algebraMap A B) := by
  apply Matrix.ext
  intro i j
  simp [peval, evaluate]

noncomputable def rightPoly (b : Mat n k) (f : Poly n k) : Poly n k :=
  let P := vars * b.map (MvPolynomial.C : k →+* Poly n k)
  MvPolynomial.bind₁ (fun ij => P ij.1 ij.2) f

lemma eval_rightPoly (a : Mat n R) (b : Mat n k) (f : Poly n k) :
    evaluate a (rightPoly b f) = evaluate (a * b.map (algebraMap k R)) f := by
  rw [rightPoly, evaluate_bind, peval_mul, peval_vars, peval_coeff]

noncomputable def extendBind (P : Mat n (Poly n R)) (f : Poly n k) : Poly n R :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k R)) (fun ij => P ij.1 ij.2) f

lemma evaluate_extendBind (P : Mat n (Poly n R)) (a : Mat n R) (f : Poly n k) :
    evaluate (k := R) a (extendBind P f) = evaluate (peval (k := R) a P) f := by
  unfold extendBind evaluate
  rw [evaluate_polynomial_matrix, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

lemma mul_mem_affine {S T : Set (Mat n k)} {x y : Mat n R}
    (hx : x ∈ affinePoints S R) (hy : y ∈ affinePoints T R) :
    x * y ∈ affinePoints (S * T) R := by
  apply mem_affine_iff.mpr
  intro f hf
  have hright (b : Mat n k) (hb : b ∈ T) :
      evaluate (x * b.map (algebraMap k R)) f = 0 := by
    rw [← eval_rightPoly]
    apply mem_affine_iff.mp hx (rightPoly b f)
    intro a ha
    rw [eval_rightPoly]
    have hb' : b.map (algebraMap k k) = b := by rw [Algebra.algebraMap_self]; rfl
    rw [hb']
    exact hf _ (Set.mul_mem_mul ha hb)
  let P := x.map (MvPolynomial.C : R →+* Poly n R) * vars
  have evP (a : Mat n R) : peval (k := R) a P = x * a := by
    dsimp only [P]
    rw [peval_mul, peval_vars]
    have h := peval_coeff (A := R) (B := R) a x
    rw [Algebra.algebraMap_self] at h
    change peval (k := R) a (x.map (MvPolynomial.C : R →+* Poly n R)) = x at h
    exact congrArg (fun z : Mat n R => z * a) h
  have hs (a : Mat n R) : evaluate (k := R) a (extendBind P f) = evaluate (x * a) f := by
    rw [evaluate_extendBind, evP]
  rw [← hs]
  apply scalar_extension_zero (extendBind P f) _ hy
  intro b hb
  rw [hs]
  exact hright b hb

variable [CharZero k]
open Polynomial

lemma polynomial_nat_ext {p q : Polynomial k}
    (h : ∀ m : ℕ, p.eval (m : k) = q.eval (m : k)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  exact Set.infinite_of_injective_forall_mem Nat.cast_injective h

noncomputable def ueval (t : k) (p : Mat n (Polynomial k)) : Mat n k := p.map (Polynomial.evalRingHom t)

@[simp] lemma ueval_mul (t : k) (p q : Mat n (Polynomial k)) :
    ueval t (p*q) = ueval t p * ueval t q := Matrix.map_mul

@[simp] lemma ueval_one (t : k) : ueval t (1 : Mat n (Polynomial k)) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [ueval, Matrix.one_apply, h]

lemma ueval_eq_of_nat (p q : Mat n (Polynomial k))
    (h : ∀ m : ℕ, ueval (m : k) p = ueval (m : k) q) (t : k) :
    ueval t p = ueval t q := by
  congr 1
  apply Matrix.ext
  intro i j
  exact polynomial_nat_ext fun m => congrArg (fun M : Mat n k => M i j) (h m)

noncomputable def falling (k : Type u) [Field k] : ℕ → Polynomial k
  | 0 => 1
  | j+1 => (X - C (j : k)) * falling k j

lemma falling_eval (m j : ℕ) :
    (falling k j).eval (m : k) = (m.descFactorial j : k) := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : j ≤ m
    · rw [Nat.cast_sub h]
    · have h0 : m.descFactorial j = 0 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
      simp [h0]

noncomputable def binom (k : Type u) [Field k] (j : ℕ) : Polynomial k :=
  falling k j * C ((j.factorial : k)⁻¹)

lemma binom_eval (m j : ℕ) : (binom k j).eval (m : k) = (m.choose j : k) := by
  rw [binom, Polynomial.eval_mul, falling_eval, Polynomial.eval_C,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]

noncomputable def powerPath (a : Mat n k) (d : ℕ) : Mat n (Polynomial k) :=
  ∑ j ∈ Finset.range d, binom k j • ((a - 1)^j).map Polynomial.C

lemma powerPath_nat (a : Mat n k) (d : ℕ) (hd : (a-1)^d = 0) (m : ℕ) :
    ueval (m : k) (powerPath a d) = a^m := by
  have ha : a = (a - 1) + 1 := by abel
  have hsum : a^m = ∑ j ∈ Finset.range (m+1), (m.choose j : k) • (a-1)^j := by
    conv_lhs => rw [ha]
    rw [(Commute.one_right (a-1)).add_pow]
    simp [Algebra.smul_def, (Nat.cast_commute _ _).eq]
  rw [hsum]
  have hev : ueval (m : k) (powerPath a d) =
      ∑ j ∈ Finset.range d, (m.choose j : k) • (a-1)^j := by
    ext i l
    simp [ueval, powerPath, Matrix.sum_apply, Matrix.smul_apply, Polynomial.eval_finsetSum, binom_eval]
  rw [hev]
  apply Finset.sum_bij_ne_zero (fun j _ _ => j)
  · intro j hj h
    apply Finset.mem_range.mpr
    by_contra! hle
    exact h (by simp [Nat.choose_eq_zero_of_lt (by omega : m < j)])
  · intro j hj h l hl h' e
    exact e
  · intro j hj h
    have hjd : j < d := by
      by_contra! hle
      have hz : (a-1)^j = 0 := by
        rw [show j = j-d+d by omega, pow_add, hd, mul_zero]
      exact h (by simp [hz])
    exact ⟨j, Finset.mem_range.mpr hjd, h, rfl⟩
  · intros
    rfl

lemma subgroup_closed_path {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : IsZariskiClosed (subgroupMatrices H))
    (p : Mat n (Polynomial k))
    (hp : ∀ m : ℕ, ueval (m : k) p ∈ subgroupMatrices H) (t : k) :
    ueval t p ∈ subgroupMatrices H := by
  rw [← hH]
  intro f hf
  let q := MvPolynomial.eval₂Hom Polynomial.C (fun ij => p ij.1 ij.2) f
  have hq (s : k) : q.eval s =
      MvPolynomial.eval₂ (algebraMap k k) (fun ij => ueval s p ij.1 ij.2) f := by
    change ((Polynomial.evalRingHom s).comp (MvPolynomial.eval₂Hom _ _)) f = _
    rw [MvPolynomial.comp_eval₂Hom]
    have hc : (Polynomial.evalRingHom s).comp Polynomial.C = algebraMap k k := by
      ext c
      simp
    rw [hc]
    rfl
  have hz : q = 0 := polynomial_nat_ext fun m => by
    rw [hq]
    rw [Polynomial.eval_zero]
    exact hf _ ⟨ueval (m : k) p, hp m, rfl⟩
  rw [← hq, hz, Polynomial.eval_zero]

section Linear
variable {S : Type*} [CommRing S] [Algebra k S]

noncomputable def matrixForm (f : Mat n k →ₗ[k] k) (p : Mat n S) : S :=
  ∑ i : Fin n, ∑ j : Fin n, algebraMap k S (f (Matrix.single i j 1)) * p i j

lemma matrixForm_eval {T : Type*} [CommRing T] [Algebra k T]
    (e : S →ₐ[k] T) (f : Mat n k →ₗ[k] k) (p : Mat n S) :
    e (matrixForm f p) = matrixForm f (p.map e) := by
  simp [matrixForm, map_sum, map_mul, AlgHom.commutes]

lemma matrixForm_self (f : Mat n k →ₗ[k] k) (p : Mat n k) :
    matrixForm f p = f p := by
  have hp : (∑ i : Fin n, ∑ j : Fin n, p i j • Matrix.single i j (1 : k)) = p := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.sum_sum_single p
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, p i j • f (Matrix.single i j 1) := by
      simp [matrixForm, mul_comm, smul_eq_mul]
    _ = f (∑ i : Fin n, ∑ j : Fin n, p i j • Matrix.single i j 1) := by
      simp only [map_sum, map_smul]
    _ = f p := congrArg f hp

lemma polynomial_form_nat (f : Mat n k →ₗ[k] k) (p : Mat n (Polynomial k))
    (q : Polynomial k)
    (h : ∀ m : ℕ, f (ueval (m : k) p) = q.eval (m : k)) (t : k) :
    f (ueval t p) = q.eval t := by
  have he (s : k) : (matrixForm f p).eval s = f (ueval s p) := by
    exact (matrixForm_eval (Polynomial.aeval s) f p).trans (matrixForm_self _ _)
  have heq : matrixForm f p = q := polynomial_nat_ext fun m => (he _).trans (h m)
  rw [← he, heq]

lemma polynomial_mem_submodule (W : Submodule k (Mat n k))
    (p : Mat n (Polynomial k)) (h : ∀ m : ℕ, ueval (m : k) p ∈ W) (t : k) :
    ueval t p ∈ W := by
  by_contra ht
  obtain ⟨f, hf, hW⟩ := Submodule.exists_le_ker_of_notMem ht
  apply hf
  simpa only [Polynomial.eval_zero] using
    polynomial_form_nat f p 0 (fun m => by
      rw [Polynomial.eval_zero]
      exact LinearMap.mem_ker.mp (hW (h m))) t

noncomputable def lineSubst (p : Mat n (Polynomial k)) (q : Poly n k) : Mat n (Poly n k) :=
  p.map (Polynomial.aeval q)

lemma peval_lineSubst (p : Mat n (Polynomial k)) (q : Poly n k) (x : Mat n k) :
    peval x (lineSubst p q) = ueval (evaluate x q) p := by
  apply Matrix.ext
  intro i j
  change evaluate x (Polynomial.aeval q (p i j)) = _
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hc : (evaluate x).comp (algebraMap k (Poly n k)) = RingHom.id k := by
    ext c
    simp [evaluate]
  rw [hc]
  rfl

@[simp] lemma ueval_sub (t : k) (p q : Mat n (Polynomial k)) :
    ueval t (p-q) = ueval t p - ueval t q := by
  apply Matrix.ext
  intro i j
  simp [ueval]

@[simp] lemma ueval_const (t : k) (x : Mat n k) :
    ueval t (x.map Polynomial.C) = x := by
  apply Matrix.ext
  intro i j
  simp [ueval]

lemma peval_matrixForm (f : Mat n k →ₗ[k] k) (p : Mat n (Poly n k)) (x : Mat n k) :
    evaluate x (matrixForm f p) = f (peval x p) := by
  let e : Poly n k →ₐ[k] k := MvPolynomial.aeval (fun ij => x ij.1 ij.2)
  exact (matrixForm_eval e f p).trans (matrixForm_self _ _)

@[simp] lemma peval_sub (x : Mat n k) (p q : Mat n (Poly n k)) :
    peval x (p-q) = peval x p - peval x q := by
  apply Matrix.ext
  intro i j
  simp [peval]

end Linear
abbrev GLMat (n : ℕ) (k : Type*) [Field k] := Matrix.GeneralLinearGroup (Fin n) k

lemma algebra_pow_mem {D : Submodule k (Mat n k)} (hD : D*D ≤ D)
    {a : Mat n k} (ha : a ∈ D) (p : Polynomial k) :
    (Polynomial.aeval a p) * a ∈ D := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul]
    exact D.add_mem hp hq
  | monomial j c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc]
    apply D.smul_mem
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      rw [pow_succ' a j, mul_assoc]
      exact hD (Submodule.mul_mem_mul ha ih)

lemma trace_ne_zero_idempotent {e : Mat n k} (he : e*e=e) (he₀ : e ≠ 0) :
    e.trace ≠ 0 := by
  classical
  let V := Fin n → k
  let b := Pi.basisFun k (Fin n)
  let f : Module.End k V := Matrix.toLinAlgEquiv b e
  have hf : f * f = f := by
    change Matrix.toLinAlgEquiv b e * Matrix.toLinAlgEquiv b e = _
    rw [← map_mul, he]
  let d := Module.finBasis k (LinearMap.range f)
  let M := LinearMap.toMatrix d b (LinearMap.range f).subtype
  let N := LinearMap.toMatrix b d f.rangeRestrict
  have hi : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    obtain ⟨y,hy⟩ := x.property
    change f x.val = x.val
    rw [← hy]
    exact DFunLike.congr_fun hf y
  have hMN : M*N = e := by
    change LinearMap.toMatrix d b _ * LinearMap.toMatrix b d _ = _
    rw [← LinearMap.toMatrix_comp]
    change LinearMap.toMatrix b b (Matrix.toLin b b e) = e
    exact LinearMap.toMatrix_toLin b b e
  have hNM : N*M = 1 := by
    change LinearMap.toMatrix b d _ * LinearMap.toMatrix d b _ = _
    rw [← LinearMap.toMatrix_comp, hi, LinearMap.toMatrix_id]
  intro hz
  have hz' : (Module.finrank k (LinearMap.range f) : k) = 0 := by
    simpa [← hMN, Matrix.trace_mul_comm M N, hNM, Matrix.trace_one] using hz
  have hfin : Module.finrank k (LinearMap.range f) = 0 := Nat.cast_eq_zero.mp hz'
  haveI : Subsingleton (LinearMap.range f) := Module.finrank_zero_iff.mp hfin
  apply he₀
  apply (Matrix.toLinAlgEquiv b).injective
  change f = Matrix.toLinAlgEquiv b 0
  rw [map_zero]
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 0)

lemma nilpotent_of_trace_submodule {D : Submodule k (Mat n k)} (hD : D*D ≤ D)
    (ht : ∀ a ∈ D, Matrix.trace a = 0) {a : Mat n k} (ha : a ∈ D) :
    IsNilpotent a := by
  classical
  by_contra hn
  let P := Matrix.charpoly a
  have hP₀ : P ≠ 0 := (Matrix.charpoly_monic a).ne_zero
  have hP : Polynomial.aeval a P = 0 := Matrix.aeval_self_charpoly a
  have hex : ∃ t : ℕ, P.coeff t ≠ 0 := by
    by_contra! h
    exact hP₀ (Polynomial.ext fun t => by simpa using h t)
  let m := Nat.find hex
  have hm : P.coeff m ≠ 0 := Nat.find_spec hex
  have hz : Polynomial.X^m ∣ P := by
    rw [Polynomial.X_pow_dvd_iff]
    intro t ht
    simpa using Nat.find_min hex ht
  obtain ⟨q,hq⟩ := hz
  have hqX : ¬ Polynomial.X ∣ q := by
    rintro ⟨q',hq'⟩
    have hh : Polynomial.X^(m+1) ∣ P := by
      refine ⟨q', ?_⟩
      rw [hq, hq', pow_succ, mul_assoc]
    exact hm ((Polynomial.X_pow_dvd_iff.mp hh) m (Nat.lt_succ_self _))
  have hco : IsCoprime ((Polynomial.X : Polynomial k)^(m+1)) q :=
    ((Polynomial.prime_X.coprime_iff_not_dvd).2 hqX).pow_left
  obtain ⟨u,v,huv⟩ := hco
  let e := Polynomial.aeval a (u * Polynomial.X^(m+1))
  let z := Polynomial.aeval a (v*q)
  have hez : e+z=1 := by
    change Polynomial.aeval a _ + Polynomial.aeval a _ = 1
    rw [← map_add, huv, map_one]
  have hcomm (p : Polynomial k) : Commute a (Polynomial.aeval a p) := by
    have hp : Commute (Polynomial.X : Polynomial k) p := mul_comm _ _
    simpa only [Polynomial.aeval_X] using hp.map (Polynomial.aeval a)
  have haz : a^(m+1)*Polynomial.aeval a q = 0 := by
    have hh := congrArg (fun M : Mat n k => M*a) hP
    rw [zero_mul, hq, map_mul, map_pow, Polynomial.aeval_X] at hh
    rw [mul_assoc, (hcomm q).symm.eq, ← mul_assoc, ← pow_succ] at hh
    exact hh
  have hze : z*e=0 := by
    dsimp [z,e]
    rw [← map_mul]
    have hpol : (v*q)*(u*Polynomial.X^(m+1)) =
        (v*u)*(Polynomial.X^(m+1)*q) := by ring
    rw [hpol, map_mul, map_mul (Polynomial.aeval a) v u,
      map_mul (Polynomial.aeval a) (Polynomial.X ^ (m+1)) q,
      Polynomial.aeval_X_pow, haz, mul_zero]
  have hee : e*e=e := by
    have hh := congrArg (fun M : Mat n k => M*e) hez
    simpa [add_mul, hze] using hh
  have he₀ : e ≠ 0 := by
    intro he
    have hh := congrArg (fun M : Mat n k => a^(m+1)*M) hez
    simp [he, z, map_mul] at hh
    have hzero : a^(m+1)*(Polynomial.aeval a v * Polynomial.aeval a q) = 0 := by
      rw [← mul_assoc, ((hcomm v).pow_left _).eq, mul_assoc, haz, mul_zero]
    exact hn ⟨m+1, hh ▸ hzero⟩
  have heD : e ∈ D := by
    dsimp [e]
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact algebra_pow_mem hD ha _
  exact trace_ne_zero_idempotent hee he₀ (ht e heD)

lemma submodule_nilpotent_of_elements {D : Submodule k (Mat n k)} (hD : D*D ≤ D)
    (hn : ∀ a ∈ D, IsNilpotent a) : ∃ N : ℕ, D^N = ⊥ := by
  let A := Mat n k
  let f : A →ₐ[k] Module.End k A := Algebra.lmul k A
  letI : LieRing (Module.End k A) := LieRing.ofAssociativeRing
  let L : LieSubalgebra k (Module.End k A) := {
    toSubmodule := D.map f.toLinearMap
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hy
      refine Submodule.mem_map.mpr ⟨a*b-b*a, D.sub_mem (hD (Submodule.mul_mem_mul ha hb))
        (hD (Submodule.mul_mem_mul hb ha)), ?_⟩
      change f (a*b-b*a) = f a * f b - f b * f a
      simp only [map_sub, map_mul] }
  have Lnil : LieModule.IsNilpotent L A := by
    apply (LieModule.isNilpotent_iff_forall (R := k)).2
    intro x
    have hx : x.val ∈ D.map f.toLinearMap := x.property
    obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hx
    change IsNilpotent x.val
    rw [← he]
    exact (hn a ha).map f
  obtain ⟨r,hr⟩ := (LieModule.isNilpotent_iff k L A).mp Lnil
  have hle (i : ℕ) : D^(i+1) ≤ (LieModule.lowerCentralSeries k L A i).toSubmodule := by
    induction i with
    | zero =>
      simp [LieModule.lowerCentralSeries]
    | succ i ih =>
      rw [pow_succ']
      apply Submodule.mul_le.mpr
      intro a ha b hb
      let x : L := ⟨f a, Submodule.mem_map.mpr ⟨a,ha,rfl⟩⟩
      have he : ⁅x, b⁆ = a*b := rfl
      rw [← he]
      change ⁅x, b⁆ ∈ LieModule.lowerCentralSeries k L A (i+1)
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (by trivial : x ∈ (⊤ : LieIdeal k L)) (ih hb)
  refine ⟨r+1, le_antisymm ?_ bot_le⟩
  simpa [hr] using hle r

noncomputable def groupDifferences (G : Subgroup (GLMat n k)) : Submodule k (Mat n k) :=
  Submodule.span k (Set.range fun g : G => g.val.val - 1)

lemma mem_groupDifferences {G : Subgroup (GLMat n k)} {a : Mat n k}
    (h : a ∈ subgroupMatrices G) : a - 1 ∈ groupDifferences G := by
  obtain ⟨g,rfl⟩ := h
  exact Submodule.subset_span ⟨g,rfl⟩

lemma groupDifferences_mul (G : Subgroup (GLMat n k)) :
    groupDifferences G * groupDifferences G ≤ groupDifferences G := by
  let D := groupDifferences G
  apply Submodule.mul_le.mpr
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨g,rfl⟩ := ha
      obtain ⟨h,rfl⟩ := hb
      have he : (g.val.val-1)*(h.val.val-1) =
          ((g*h : G).val.val-1) - (g.val.val-1) - (h.val.val-1) := by
        change (g.val.val-1)*(h.val.val-1) =
          (g.val.val*h.val.val-1) - (g.val.val-1) - (h.val.val-1)
        noncomm_ring
      rw [he]
      exact D.sub_mem (D.sub_mem (mem_groupDifferences ⟨g*h,rfl⟩)
        (mem_groupDifferences ⟨g,rfl⟩)) (mem_groupDifferences ⟨h,rfl⟩)
    | zero => simpa using (D.zero_mem)
    | add b c hb hc ihb ihc => simpa [mul_add] using D.add_mem ihb ihc
    | smul t b hb ih => simpa [mul_smul_comm] using D.smul_mem t ih
  | zero => simpa using (D.zero_mem)
  | add a c ha hc iha ihc => simpa [add_mul] using D.add_mem iha ihc
  | smul t a ha ih => simpa [smul_mul_assoc] using D.smul_mem t ih

lemma groupDifferences_nil (G : Subgroup (GLMat n k)) (hn : ∀ g : G, IsNilpotent (g.val.val-1)) :
    ∃ N : ℕ, (groupDifferences G)^N = ⊥ := by
  apply submodule_nilpotent_of_elements (groupDifferences_mul G)
  apply fun a ha => nilpotent_of_trace_submodule (groupDifferences_mul G) ?_ ha
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g,rfl⟩ := ha
    exact (Matrix.isNilpotent_trace_of_isNilpotent (hn g)).eq_zero
  | zero => exact Matrix.trace_zero _ _
  | add a b ha hb iha ihb => rw [Matrix.trace_add, iha, ihb, add_zero]
  | smul t a ha ih => rw [Matrix.trace_smul, ih, smul_zero]

lemma subgroup_mat_one (H : Subgroup (GLMat n k)) : (1 : Mat n k) ∈ subgroupMatrices H :=
  ⟨1, rfl⟩

lemma subgroup_mat_mul {H : Subgroup (GLMat n k)} {a b : Mat n k}
    (ha : a ∈ subgroupMatrices H) (hb : b ∈ subgroupMatrices H) :
    a * b ∈ subgroupMatrices H := by
  obtain ⟨h, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact ⟨h*j, rfl⟩

lemma group_paths {H : Subgroup (GLMat n k)} (hc : IsZariskiClosed (subgroupMatrices H))
    (hn : ∀ a ∈ subgroupMatrices H, IsNilpotent (a - 1))
    {a : Mat n k} (ha : a ∈ subgroupMatrices H) :
    ∃ p q : Mat n (Polynomial k),
      (∀ m : ℕ, ueval (m : k) p = a^m) ∧
      ∀ t : k, ueval t p ∈ subgroupMatrices H ∧ ueval t q ∈ subgroupMatrices H ∧
        ueval t p * ueval t q = 1 ∧ ueval t q * ueval t p = 1 := by
  obtain ⟨g, rfl⟩ := ha
  obtain ⟨d, hd⟩ := hn g.val.val ⟨g, rfl⟩
  obtain ⟨e, he⟩ := hn (g⁻¹ : H).val.val ⟨g⁻¹, rfl⟩
  let p := powerPath g.val.val d
  let q := powerPath (g⁻¹ : H).val.val e
  have hp (m : ℕ) : ueval (m : k) p = (g^m : H).val.val := by
    simpa using powerPath_nat _ _ hd m
  have hq (m : ℕ) : ueval (m : k) q = ((g⁻¹)^m : H).val.val := by
    change ueval (m : k) (powerPath (g⁻¹ : H).val.val e) = _
    exact powerPath_nat (g⁻¹ : H).val.val e he m
  refine ⟨p, q, powerPath_nat _ _ hd, fun t => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact subgroup_closed_path hc p (fun m => ⟨g^m, (hp m).symm⟩) t
  · exact subgroup_closed_path hc q (fun m => ⟨(g⁻¹)^m, (hq m).symm⟩) t
  · have hh := ueval_eq_of_nat (p*q) 1 (fun m => by
      rw [ueval_mul, ueval_one, hp, hq]
      change ((g^m * (g⁻¹)^m : H).val.val) = 1
      simp [inv_pow]) t
    simpa using hh
  · have hh := ueval_eq_of_nat (q*p) 1 (fun m => by
      rw [ueval_mul, ueval_one, hp, hq]
      change (((g⁻¹)^m * g^m : H).val.val) = 1
      simp [inv_pow]) t
    simpa using hh

lemma layer_action {D : Submodule k (Mat n k)} (hD : D * D ≤ D)
    {r : ℕ} (hr : 0 < r) {a b w : Mat n k}
    (ha : a - 1 ∈ D) (hb : b - 1 ∈ D) (hw : w ∈ D^r) :
    a*w*b-w ∈ D^(r+1) := by
  have h₁ : (a-1)*w ∈ D^(r+1) := by
    rw [pow_succ']
    exact Submodule.mul_mem_mul ha hw
  have h₂ : w*(b-1) ∈ D^(r+1) := by
    rw [pow_succ]
    exact Submodule.mul_mem_mul hw hb
  have hle : D^(r+1)*D ≤ D^(r+1) := by
    rw [pow_succ D r, mul_assoc]
    exact mul_le_mul_right hD _
  have h₃ : ((a-1)*w)*(b-1) ∈ D^(r+1) := hle (Submodule.mul_mem_mul h₁ hb)
  have he : a*w*b-w = (a-1)*w + w*(b-1) + ((a-1)*w)*(b-1) := by noncomm_ring
  rw [he]
  exact (D^(r+1)).add_mem ((D^(r+1)).add_mem h₁ h₂) h₃

lemma layer_path
    {W U : Submodule k (Mat n k)} (hUW : U ≤ W)
    {a b x : Mat n k} (hx : x-1 ∈ W) (hab : a*b-1 ∈ W)
    (hact : ∀ w ∈ W, a*w*b-w ∈ U)
    (p s : Mat n (Polynomial k))
    (hp : ∀ m : ℕ, ueval (m:k) p = a^m)
    (hs : ∀ m : ℕ, ueval (m:k) s = b^m)
    (f : Mat n k →ₗ[k] k) (hf : U ≤ f.ker) (t : k) :
    ueval t p * x * ueval t s - 1 ∈ W ∧
    f (ueval t p * x * ueval t s - 1) = f (x-1) + t * f (a*b-1) := by
  let w := x-1
  let r := a*b-1
  let y (m : ℕ) := a^m*x*b^m-1
  have hy (m : ℕ) : y m ∈ W ∧ y m - (w + (m:k) • r) ∈ U := by
    induction m with
    | zero => simpa [y, w] using hx
    | succ m ih =>
      have hd := hact (y m) ih.1
      have he : y (m+1) = r + y m + (a*y m*b-y m) := by
        dsimp [y, r]
        rw [pow_succ' a m, pow_succ b m]
        noncomm_ring
      constructor
      · rw [he]
        exact W.add_mem (W.add_mem hab ih.1) (hUW hd)
      · have he' : y (m+1) - (w + ((m+1:ℕ):k) • r) =
            (y m - (w + (m:k) • r)) + (a*y m*b-y m) := by
          rw [he, Nat.cast_succ, add_smul, one_smul]
          abel
        rw [he']
        exact U.add_mem ih.2 hd
  let P := p * x.map Polynomial.C * s - 1
  have ev (v : k) : ueval v P = ueval v p * x * ueval v s - 1 := by simp [P]
  rw [← ev]
  refine ⟨polynomial_mem_submodule W P (fun m => ?_) t, ?_⟩
  · rw [ev, hp, hs]
    exact (hy m).1
  · have he := polynomial_form_nat f P
      (Polynomial.C (f w) + Polynomial.X * Polynomial.C (f r)) (fun m => by
        rw [ev, hp, hs]
        have hz : f (y m - (w+(m:k) • r)) = 0 := hf (hy m).2
        rw [map_sub, sub_eq_zero, map_add, map_smul] at hz
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        change f (y m) = f w + (m : k) * f r
        exact hz) t
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, w, r] using he

set_option maxHeartbeats 1500000 in
lemma polynomial_factorization
    (H K : Subgroup (GLMat n k))
    (hH : IsZariskiClosed (subgroupMatrices H))
    (hK : IsZariskiClosed (subgroupMatrices K))
    (hnH : ∀ a ∈ subgroupMatrices H, IsNilpotent (a-1))
    (hnK : ∀ b ∈ subgroupMatrices K, IsNilpotent (b-1))
    (D : Submodule k (Mat n k)) (hD : D*D ≤ D) (hNil : ∃ N : ℕ, D^N = ⊥)
    (hDH : ∀ a ∈ subgroupMatrices H, a-1 ∈ D)
    (hDK : ∀ b ∈ subgroupMatrices K, b-1 ∈ D) :
    ∃ P Q : Mat n (Poly n k), ∀ x ∈ subgroupMatrices H * subgroupMatrices K,
      peval x P ∈ subgroupMatrices H ∧ peval x Q ∈ subgroupMatrices K ∧
        peval x P * peval x Q = x := by
  classical
  let A := subgroupMatrices H
  let B := subgroupMatrices K
  let Stable := fun W : Submodule k (Mat n k) =>
    ∀ a ∈ A, ∀ b ∈ B, ∀ w ∈ W, a*w*b-w ∈ W
  have hmain (m : ℕ) (W : Submodule k (Mat n k)) (hdim : Module.finrank k W = m)
      (hWD : W ≤ D) (hW : Stable W) :
      ∃ P Q : Mat n (Poly n k), ∀ x ∈ A*B, x-1 ∈ W →
        peval x P ∈ A ∧ peval x Q ∈ B ∧ peval x P * peval x Q = x := by
    induction m using Nat.strong_induction_on generalizing W with
    | h m ih =>
      by_cases Wzero : W = ⊥
      · refine ⟨1, 1, fun x _ hx => ?_⟩
        have hx' : x = 1 := sub_eq_zero.mp (by simpa [Wzero] using hx)
        simpa [hx'] using And.intro (subgroup_mat_one H) (subgroup_mat_one K)
      have hex : ∃ i : ℕ, ¬ W ≤ D^(i+1) := by
        obtain ⟨N,hN⟩ := hNil
        refine ⟨N, ?_⟩
        simpa [pow_succ, hN, Wzero, le_bot_iff]
      let r := Nat.find hex
      have hr : 0 < r := by
        by_contra! h
        have hz : r = 0 := by omega
        have hbad : ¬ W ≤ D ^ (r + 1) := Nat.find_spec hex
        exact hbad (by rw [hz, zero_add, pow_one]; exact hWD)
      have hWr : W ≤ D^r := by
        have hh := Nat.find_min hex (m := r-1) (by omega)
        push_neg at hh
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hh
      let U := W ⊓ D^(r+1)
      have hUW : U < W := by
        apply lt_of_le_of_ne inf_le_left
        intro he
        have hbad : ¬ W ≤ D ^ (r + 1) := Nat.find_spec hex
        apply hbad
        rw [← he]
        exact inf_le_right
      have hUact : ∀ a ∈ A, ∀ b ∈ B, ∀ w ∈ W, a*w*b-w ∈ U := by
        intro a ha b hb w hw
        exact ⟨hW a ha b hb w hw, layer_action hD hr (hDH _ ha) (hDK _ hb) (hWr hw)⟩
      by_cases hall : ∀ x ∈ A*B, x-1 ∈ W → x-1 ∈ U
      · have hUS : Stable U := fun a ha b hb w hw => hUact a ha b hb w (hUW.le hw)
        obtain ⟨P,Q,hPQ⟩ := ih _ ((Submodule.finrank_lt_finrank_of_lt hUW).trans_eq hdim)
          U rfl (hUW.le.trans hWD) hUS
        exact ⟨P,Q,fun x hx hw => hPQ x hx (hall x hx hw)⟩
      push_neg at hall
      obtain ⟨y,hy,hyW,hyU⟩ := hall
      obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hy
      obtain ⟨f,hfr,hf⟩ := Submodule.exists_le_ker_of_notMem hyU
      let W' := W ⊓ f.ker
      have hW' : W' < W := by
        apply lt_of_le_of_ne inf_le_left
        intro he
        exact hfr ((show W ≤ f.ker from he ▸ inf_le_right) hyW)
      have hW'S : Stable W' := by
        intro c hc d hd w hw
        have h := hUact c hc d hd w (hW'.le hw)
        exact ⟨hUW.le h, hf h⟩
      obtain ⟨P,Q,hPQ⟩ := ih _ ((Submodule.finrank_lt_finrank_of_lt hW').trans_eq hdim)
        W' rfl (hW'.le.trans hWD) hW'S
      obtain ⟨p,p',hp,hp'⟩ := group_paths hH hnH ha
      obtain ⟨s,s',hs,hs'⟩ := group_paths hK hnK hb
      let par : Poly n k := -matrixForm f (vars-1) * MvPolynomial.C ((f (a*b-1))⁻¹)
      let F := lineSubst p par * vars * lineSubst s par
      refine ⟨lineSubst p' par * subst P F, subst Q F * lineSubst s' par, ?_⟩
      intro x hx hxW
      let t := evaluate x par
      have ht : t = -f (x-1) * (f (a*b-1))⁻¹ := by
        change evaluate x (-matrixForm f (vars - 1) * MvPolynomial.C ((f (a*b-1))⁻¹)) = _
        rw [map_mul, map_neg, peval_matrixForm]
        have hsub : peval (k := k) x (vars - 1) = x - 1 := by
          apply Matrix.ext
          intro i j
          simp [peval, vars, evaluate, Matrix.one_apply]
        rw [hsub]
        simp [evaluate]
      have hFx : peval x F = ueval t p * x * ueval t s := by
        simp [F, peval_lineSubst, t]
      have hprod : peval x F ∈ A*B := by
        obtain ⟨c,hc,d,hd,rfl⟩ := Set.mem_mul.mp hx
        rw [hFx]
        rw [← mul_assoc, mul_assoc (ueval t p * c)]
        exact Set.mul_mem_mul (subgroup_mat_mul (hp' t).1 hc)
          (subgroup_mat_mul hd (hs' t).1)
      have hstep := layer_path hUW.le hxW hyW (hUact a ha b hb) p s hp hs f hf t
      have hker : f (ueval t p * x * ueval t s - 1) = 0 := by
        rw [hstep.2, ht]
        field_simp
        <;> ring
      obtain ⟨hP,hQ,hPQeq⟩ := hPQ _ hprod (by rw [hFx]; exact ⟨hstep.1,hker⟩)
      simp only [peval_mul, peval_subst, peval_lineSubst, show evaluate x par = t from rfl]
      refine ⟨subgroup_mat_mul (hp' t).2.1 hP, subgroup_mat_mul hQ (hs' t).2.1, ?_⟩
      change (ueval t p' * peval (peval x F) P) *
        (peval (peval x F) Q * ueval t s') = x
      calc
        _ = ueval t p' * (peval (peval x F) P * peval (peval x F) Q) * ueval t s' := by
          simp only [mul_assoc]
        _ = x := by
          rw [hPQeq, hFx, ← mul_assoc, ← mul_assoc, (hp' t).2.2.2, one_mul,
            mul_assoc, (hs' t).2.2.1, mul_one]
  have hStable : Stable D := by
    intro a ha b hb w hw
    apply hD
    have hw' : w ∈ D ^ (1 : ℕ) := by simpa only [pow_one] using hw
    have hh := layer_action hD (r := 1) (by omega) (hDH a ha) (hDK b hb) hw'
    change a * w * b - w ∈ D ^ (2 : ℕ) at hh
    simpa only [pow_two] using hh
  obtain ⟨P,Q,hPQ⟩ := hmain _ D rfl le_rfl hStable
  refine ⟨P,Q,fun x hx => hPQ x hx ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
  have he : a*b-1 = (a-1)*(b-1) + (a-1) + (b-1) := by noncomm_ring
  rw [he]
  exact D.add_mem (D.add_mem (hD (Submodule.mul_mem_mul (hDH a ha) (hDK b hb))) (hDH a ha)) (hDK b hb)
end OMA.Mo401750

open scoped Pointwise
open OMA.Mo401750

theorem OMA.solution : type_of% @OMA.S_mo_401750.main := by
  intro k _ _ _ n G hg hn H K hH hK hcH hcK R _ _
  have hDH : ∀ a ∈ S_mo_401750.subgroupMatrices H, a-1 ∈ groupDifferences G := by
    rintro a ⟨g,rfl⟩
    exact mem_groupDifferences ⟨⟨g.val,hH g.property⟩,rfl⟩
  have hDK : ∀ a ∈ S_mo_401750.subgroupMatrices K, a-1 ∈ groupDifferences G := by
    rintro a ⟨g,rfl⟩
    exact mem_groupDifferences ⟨⟨g.val,hK g.property⟩,rfl⟩
  have hnH : ∀ a ∈ S_mo_401750.subgroupMatrices H, IsNilpotent (a-1) := by
    rintro a ⟨g,rfl⟩
    exact hn ⟨g.val,hH g.property⟩
  have hnK : ∀ a ∈ S_mo_401750.subgroupMatrices K, IsNilpotent (a-1) := by
    rintro a ⟨g,rfl⟩
    exact hn ⟨g.val,hK g.property⟩
  obtain ⟨P,Q,hPQ⟩ :=
    polynomial_factorization H K hcH hcK hnH hnK _ (groupDifferences_mul G)
      (groupDifferences_nil G hn) hDH hDK
  apply Set.Subset.antisymm
  · intro x hx
    refine Set.mem_mul.mpr ⟨peval x P, peval_preserve P (fun a ha => (hPQ a ha).1) hx,
      peval x Q, peval_preserve Q (fun a ha => (hPQ a ha).2.1) hx, ?_⟩
    calc
      _ = peval x (P*Q) := (peval_mul x P Q).symm
      _ = peval x vars := peval_agree (fun a ha => by simpa using (hPQ a ha).2.2) hx
      _ = x := peval_vars x
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
    exact mul_mem_affine ha hb
