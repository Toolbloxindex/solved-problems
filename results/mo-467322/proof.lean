-- sprint: S125
-- model: gpt-6.2-sol
-- Adapted from the earlier factory proof attempt for this target.
import OMAStatements.S_mo_467322

noncomputable section

open Polynomial
open scoped commutatorElement
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

noncomputable def ramPoly (A : Type*) [CommRing A] : A[X] := X ^ 3 - C 3

abbrev Base := (ramPoly (Padic 3)).SplittingField
abbrev L := ULift.{u} Base
noncomputable instance padicIntegerAlgebra : Algebra (PadicInt 3) L.{u} :=
  ((algebraMap (Padic 3) L.{u}).comp PadicInt.Coe.ringHom).toAlgebra

abbrev R := ↥(integralClosure (PadicInt 3) L.{u})

noncomputable def integerMap : PadicInt 3 →+* R :=
  (algebraMap (PadicInt 3) (integralClosure (PadicInt 3) L.{u}))

set_option maxHeartbeats 400000 in
lemma ramPolyM (A : Type*) [CommRing A] [Nontrivial A] : (ramPoly A).Monic := by
  unfold ramPoly
  apply Monic.sub_of_left (monic_X.pow 3)
  exact lt_of_le_of_lt degree_C_le (by simp)

set_option maxHeartbeats 400000 in
lemma ramPoly_degree (A : Type*) [CommRing A] [Nontrivial A] :
    (ramPoly A).natDegree = 3 := by
  change (X ^ 3 - C (3 : A)).natDegree = 3
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simp

set_option maxHeartbeats 400000 in
lemma ramPoly_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (ramPoly A).map f = ramPoly B := by
  change (X ^ 3 - C (3 : A)).map f = X ^ 3 - C (3 : B)
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]

set_option maxHeartbeats 400000 in
lemma ramPoly_eval {A : Type*} [CommRing A] (a : A) :
    eval a (ramPoly A) = a ^ 3 - 3 := by
  change eval a (X ^ 3 - C (3 : A)) = _
  rw [eval_sub, eval_pow, eval_X, eval_C]

set_option maxHeartbeats 400000 in
lemma ramPoly_eval₂ {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a : B) :
    eval₂ f a (ramPoly A) = a ^ 3 - 3 := by
  change eval₂ f a (X ^ 3 - C (3 : A)) = _
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat]

set_option maxHeartbeats 400000 in
lemma cubeRoot : ∃ a : R.{u}, a ^ 3 = 3 := by
  obtain ⟨b, hb⟩ := (Polynomial.SplittingField.splits (ramPoly (Padic 3))).exists_eval_eq_zero
    (by rw [ramPoly_map, degree_eq_natDegree (ramPolyM Base).ne_zero, ramPoly_degree]; decide)
  rw [ramPoly_map, ramPoly_eval] at hb
  have h : b ^ 3 = (3 : Base) := sub_eq_zero.mp hb
  let a : L.{u} := ULift.up b
  have ha : a ^ 3 = 3 := congrArg ULift.up h
  have hi : IsIntegral (PadicInt 3) a := by
    refine ⟨ramPoly _, ramPolyM _, ?_⟩
    change eval₂ (algebraMap (PadicInt 3) L.{u}) a (ramPoly _) = 0
    rw [ramPoly_eval₂, ha, sub_self]
  exact ⟨⟨a, hi⟩, Subtype.ext ha⟩

end MO467322

open Matrix

namespace MO467322
abbrev M2 (A : Type*) := Matrix (Fin 2) (Fin 2) A

set_option maxHeartbeats 400000 in
lemma diagonal_reduction {A R : Type*} [CommRing A] [CommRing R] [IsDomain R]
    (j : A →+* R) (M : Ideal R) (hM : M.IsPrime) (a : R)
    (ha : a ^ 3 = 3) (ha0 : a ≠ 0) (haM : a ∈ M)
    (hk : ∀ x : A, j x ∈ M ↔ (3 : A) ∣ x)
    (Y : M2 A) (W : M2 R) (z v : R)
    (hprim : ∃ i j₀, Y i j₀ = 1)
    (hz : z = j Y.det * v) (hd : z * W.det = j Y.det)
    (e00 : j (Y 0 0) ^ 2 = z * W 0 0 ^ 2)
    (e01 : j (Y 0 1) ^ 2 = a ^ 2 * (z * W 0 1 ^ 2))
    (e10 : a ^ 2 * j (Y 1 0) ^ 2 = z * W 1 0 ^ 2)
    (e11 : j (Y 1 1) ^ 2 = z * W 1 1 ^ 2) :
    W 0 1 ∈ M ∧ W 1 0 ∈ M := by
  have prime_sq (x : R) (hx : x ^ 2 ∈ M) : x ∈ M := by
    rw [pow_two] at hx
    exact (hM.mem_or_mem hx).elim id id
  have h01 : j (Y 0 1) ∈ M := by
    apply prime_sq
    rw [e01]
    exact M.mul_mem_right _ (M.pow_mem_of_mem haM 2 (by decide))
  have hzM : z ∉ M := by
    intro hzM
    have hdM : j Y.det ∈ M := hd ▸ M.mul_mem_right _ hzM
    obtain ⟨q, hq⟩ := (hk _).1 hdM
    have hza : z = a ^ 3 * (j q * v) := by
      rw [hz, hq, map_mul, map_ofNat, ha, mul_assoc]
    have h00 : j (Y 0 0) ∈ M :=
      prime_sq _ (e00 ▸ M.mul_mem_right _ hzM)
    have h11 : j (Y 1 1) ∈ M :=
      prime_sq _ (e11 ▸ M.mul_mem_right _ hzM)
    have he : j (Y 1 0) ^ 2 = a * (j q * v * W 1 0 ^ 2) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ha0)
      rw [e10, hza]
      ring
    have h10 : j (Y 1 0) ∈ M := prime_sq _ (he ▸ M.mul_mem_right _ haM)
    obtain ⟨i, k, hik⟩ := hprim
    have hAll (i k : Fin 2) : j (Y i k) ∈ M := by
      fin_cases i <;> fin_cases k <;> assumption
    have hh := hAll i k
    rw [hik, map_one] at hh
    exact hM.ne_top (M.eq_top_of_isUnit_mem hh isUnit_one)
  constructor
  · obtain ⟨r, hr⟩ := (hk _).1 h01
    have he : z * W 0 1 ^ 2 = a ^ 4 * (j r ^ 2) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ha0)
      rw [← e01, hr, map_mul, map_ofNat, ← ha]
      ring
    apply prime_sq
    refine (hM.mem_or_mem ?_).resolve_left hzM
    rw [he]
    exact M.mul_mem_right _ (M.pow_mem_of_mem haM 4 (by decide))
  · apply prime_sq
    refine (hM.mem_or_mem ?_).resolve_left hzM
    rw [← e10]
    exact M.mul_mem_right _ (M.pow_mem_of_mem haM 2 (by decide))

end MO467322

open Matrix
open scoped BigOperators

namespace MO467322
set_option maxHeartbeats 400000 in
lemma prime_to_residue_kernel {A : Type*} [CommRing A] [IsDomain A]
    (M : Ideal A) [M.IsMaximal] (W : GL (Fin 2) A) (n : ℕ)
    (hn : (n : A ⧸ M) ≠ 0) (hw : W ^ n = 1)
    (hm : GeneralLinearGroup.map (Ideal.Quotient.mk M) W = 1) : W = 1 := by
  let X : M2 A := W
  let U : M2 A := ∑ i ∈ Finset.range n, X ^ i
  have hgeom (k : ℕ) :
      (X - 1) * (∑ i ∈ Finset.range k, X ^ i) = X ^ k - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
      abel
  have hpow : X ^ n = 1 := by
    exact congrArg Units.val hw
  have hzero : (X - 1) * U = 0 := by
    dsimp only [U]
    rw [hgeom, hpow, sub_self]
  let f := (Ideal.Quotient.mk M).mapMatrix (m := Fin 2)
  have hf : f X = 1 := congrArg Units.val hm
  have hu : f U = (n : A ⧸ M) • (1 : M2 (A ⧸ M)) := by
    have hh : f U = n • (1 : M2 (A ⧸ M)) := by simp [U, map_sum, hf]
    rw [hh]
    exact (Nat.cast_smul_eq_nsmul (A ⧸ M) n (1 : M2 (A ⧸ M))).symm
  have hdet : U.det ≠ 0 := by
    intro h
    have hh := congrArg Matrix.det hu
    rw [← RingHom.map_det, h, map_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hh
    exact (pow_ne_zero _ hn) hh.symm
  have hh := congrArg (fun x : M2 A => x * U.adjugate) hzero
  rw [mul_assoc, Matrix.mul_adjugate, zero_mul] at hh
  have hz : X - 1 = 0 := by
    ext i j
    have h := congrArg (fun B : M2 A => B i j) hh
    have hhij : (X - 1) i j * U.det = 0 := by
      fin_cases j <;>
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul] using h
    exact (mul_eq_zero.mp hhij).resolve_right hdet
  exact Units.ext (sub_eq_zero.mp hz)

end MO467322

open Matrix
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

abbrev Q := Padic 3
abbrev Z := PadicInt 3
abbrev rf : R.{u} →+* L.{u} := (integralClosure Z L.{u}).toSubring.subtype
abbrev qf : Q →+* L.{u} := algebraMap Q L.{u}

instance padicIntegerTower :
    @IsScalarTower Z Q L.{u}
      (inferInstance : Algebra Z Q).toSMul
      (inferInstance : Algebra Q L.{u}).toSMul
      (inferInstance : Algebra Z L.{u}).toSMul :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

set_option maxHeartbeats 400000 in
lemma rational_integer (x : R.{u}) :
    rf x ∈ Set.range qf ↔ x ∈ Set.range integerMap := by
  constructor
  · rintro ⟨q, hq⟩
    have hqint : IsIntegral Z q := by
      apply (isIntegral_algebraMap_iff qf.injective).mp
      rw [hq]
      exact x.property
    letI : IsFractionRing Z Q := PadicInt.isFractionRing
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hqint
    refine ⟨z, Subtype.ext ?_⟩
    change qf (algebraMap Z Q z) = rf x
    rw [hz, hq]
  · rintro ⟨z, rfl⟩
    exact ⟨algebraMap Z Q z, rfl⟩

noncomputable def ratM : Subring (M2 L.{u}) := (qf.mapMatrix (m := Fin 2)).range

set_option maxHeartbeats 400000 in
lemma ratM_iff (A : M2 L.{u}) :
    A ∈ ratM ↔ ∀ i j, A i j ∈ Set.range qf := by
  classical
  constructor
  · rintro ⟨B, rfl⟩ i j
    exact ⟨B i j, rfl⟩
  · intro h
    choose b hb using h
    exact ⟨Matrix.of b, Matrix.ext hb⟩

noncomputable def ratGL : Subgroup (GL (Fin 2) L.{u}) :=
  (⊤ : Subgroup (GL (Fin 2) Q)).map (GeneralLinearGroup.map qf)

set_option maxHeartbeats 400000 in
lemma ratGL_iff (A : GL (Fin 2) L.{u}) :
    A ∈ ratGL ↔ (A : M2 L.{u}) ∈ ratM := by
  constructor
  · rintro ⟨B, -, rfl⟩
    exact ⟨(B : M2 Q), rfl⟩
  · rintro ⟨B, hB⟩
    have hd : B.det ≠ 0 := by
      intro h
      have hh := congrArg Matrix.det hB
      rw [← RingHom.map_det, h, map_zero] at hh
      exact GeneralLinearGroup.det_ne_zero A hh.symm
    refine ⟨GeneralLinearGroup.mkOfDetNeZero B hd, Subgroup.mem_top _, ?_⟩
    exact Units.ext hB

noncomputable def twistUnit (a : R.{u}) (ha : a ≠ 0) : GL (Fin 2) L.{u} :=
  GeneralLinearGroup.mkOfDetNeZero !![rf a, 0; 0, 1] (by
    simpa [Matrix.det_fin_two] using (show rf a ≠ 0 from fun e => ha (Subtype.ext e)))

noncomputable def twist (a : R.{u}) (ha : a ≠ 0) :
    GL (Fin 2) R.{u} →* GL (Fin 2) L.{u} :=
  (MulAut.conj (twistUnit a ha)).toMonoidHom.comp (GeneralLinearGroup.map rf)

set_option maxHeartbeats 400000 in
lemma twist_eq (a : R.{u}) (ha : a ≠ 0) (h : GL (Fin 2) R.{u}) :
    (twist a ha h : M2 L.{u}) * !![rf a, 0; 0, 1] =
      !![rf a, 0; 0, 1] * (rf.mapMatrix (h : M2 R.{u})) := by
  have hh : twist a ha h * twistUnit a ha = twistUnit a ha * GeneralLinearGroup.map rf h := by
    change (twistUnit a ha * GeneralLinearGroup.map rf h * (twistUnit a ha)⁻¹) *
      twistUnit a ha = _
    group
  exact congrArg Units.val hh

set_option maxHeartbeats 400000 in
lemma matrix_twist_entries (a : R.{u}) (ha : a ≠ 0) (h : GL (Fin 2) R.{u}) :
    let X : M2 L.{u} := twist a ha h
    let W : M2 R.{u} := h
    X 0 0 = rf (W 0 0) ∧ X 0 1 = rf (a * W 0 1) ∧
    rf a * X 1 0 = rf (W 1 0) ∧ X 1 1 = rf (W 1 1) := by
  dsimp
  have e := twist_eq a ha h
  have e00 := congrArg (fun A : M2 L.{u} => A 0 0) e
  have e01 := congrArg (fun A : M2 L.{u} => A 0 1) e
  have e10 := congrArg (fun A : M2 L.{u} => A 1 0) e
  have e11 := congrArg (fun A : M2 L.{u} => A 1 1) e
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.of_apply, Fin.isValue, RingHom.mapMatrix_apply, Matrix.map_apply,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at e00 e01 e10 e11
  have hfa : rf a ≠ 0 := by
    intro h
    apply ha
    exact Subtype.ext h
  exact ⟨mul_right_cancel₀ hfa (e00.trans (mul_comm _ _)),
    e01.trans (map_mul rf _ _).symm,
    (mul_comm _ _).trans e10, e11⟩

end MO467322

open Matrix Polynomial Filter
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

set_option maxHeartbeats 400000 in
lemma integerMap_integral : Algebra.IsIntegral Z (integralClosure Z L.{u}) := inferInstance

set_option maxHeartbeats 400000 in
lemma integerMap_comap (M : Ideal R.{u}) (hM : M.IsMaximal) :
    M.comap integerMap = IsLocalRing.maximalIdeal Z := by
  apply IsLocalRing.eq_maximalIdeal
  change (M.comap (algebraMap Z (integralClosure Z L.{u}))).IsMaximal
  letI : M.IsMaximal := hM
  exact Ideal.IsMaximal.under Z M

set_option maxHeartbeats 400000 in
lemma integerMap_mem (M : Ideal R.{u}) (hM : M.IsMaximal) (x : Z) :
    integerMap x ∈ M ↔ (3 : Z) ∣ x := by
  change x ∈ M.comap integerMap ↔ _
  rw [integerMap_comap M hM, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  rfl

set_option maxHeartbeats 400000 in
lemma three_mem : (3 : R.{u}) ∈ (Ring.jacobson R.{u}) := by
  rw [← Ideal.jacobson_bot, ← Ideal.comap_id (⊥ : Ideal R.{u}).jacobson, Ideal.comap_jacobson]
  refine Ideal.mem_sInf.mpr ?_
  rintro I ⟨J, hJ, rfl⟩
  have hh := (integerMap_mem J hJ.2 (3 : Z)).2 (dvd_refl _)
  change (3 : R.{u}) ∈ J
  simpa only [map_ofNat] using hh

set_option maxHeartbeats 400000 in
lemma root_mem (a : R.{u}) (ha : a ^ 3 = 3) : a ∈ Ring.jacobson R.{u} := by
  rw [← Ideal.jacobson_bot, ← Ideal.comap_id (⊥ : Ideal R.{u}).jacobson, Ideal.comap_jacobson]
  refine Ideal.mem_sInf.mpr ?_
  rintro I ⟨J, hJ, rfl⟩
  change a ∈ J
  apply hJ.2.isPrime.mem_of_pow_mem 3
  rw [ha]
  simpa only [map_ofNat] using (integerMap_mem J hJ.2 (3 : Z)).2 (dvd_refl _)

set_option maxHeartbeats 400000 in
lemma integerMap_cont :
    @Continuous Z R.{u} inferInstance (Ring.jacobson R.{u}).adicTopology integerMap := by
  letI : TopologicalSpace R.{u} := (Ring.jacobson R.{u}).adicTopology
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((Ideal.hasBasis_nhds_adic (Ring.jacobson R.{u}) (integerMap x)).tendsto_right_iff).2
  intro n _
  have hp : ‖(3 : Q)‖ = 1 / 3 := by
    change ‖((3 : ℕ) : Q)‖ = 1 / ((3 : ℕ) : ℝ)
    simpa only [one_div] using (Padic.norm_p (p := 3))
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < (1 / 3) ^ n by positivity)]
      with y hy
  let q : Q := ((y : Q) - x) / (3 : Q) ^ n
  have hnorm : ‖q‖ ≤ 1 := by
    have hh : ‖(y : Q) - (x : Q)‖ < (1 / 3) ^ n := by
      have hb : dist (y : Q) (x : Q) < (1 / 3) ^ n := Metric.mem_ball.mp hy
      simpa only [dist_eq_norm] using hb
    dsimp [q]
    rw [norm_div, norm_pow, hp, div_le_one (by positivity)]
    exact hh.le
  let z : Z := ⟨q, hnorm⟩
  have hq : y - x = (3 : Z) ^ n * z := by
    apply Subtype.ext
    change (y : Q) - (x : Q) = (3 : Q) ^ n * q
    dsimp [q]
    field_simp
  have hz : integerMap (y - x) ∈ (Ring.jacobson R.{u}) ^ n := by
    rw [hq, map_mul, map_pow, map_ofNat]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (three_mem) n)
  exact ⟨integerMap (y - x), hz, by rw [map_sub]; ring⟩

end MO467322

open Matrix
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

abbrev m : Ideal R.{u} := Ring.jacobson R.{u}
abbrev K := firstCongruence m.{u}

noncomputable def emb : K.{u} →* GL (Fin 2) R.{u} :=
  SpecialLinearGroup.toGL.comp K.{u}.subtype

noncomputable def G (a : R.{u}) (ha : a ≠ 0) : Subgroup K.{u} :=
  ratGL.comap ((twist a ha).comp emb)

noncomputable def rootMatrix (a : R.{u}) (g : K.{u}) : M2 R.{u} :=
  !![a ^ 3 * (g.1 : M2 R.{u}) 0 0, a ^ 4 * (g.1 : M2 R.{u}) 0 1;
    a ^ 2 * (g.1 : M2 R.{u}) 1 0, a ^ 3 * (g.1 : M2 R.{u}) 1 1]

set_option maxHeartbeats 400000 in
lemma rootMatrix_spec (a : R.{u}) (ha : a ≠ 0) (g : K.{u}) :
    rf.mapMatrix (rootMatrix a g) = rf a ^ 3 • (twist a ha (emb g) : M2 L.{u}) := by
  let X : M2 L.{u} := twist a ha (emb g)
  let W : M2 R.{u} := g.1
  have ⟨e00, e01, e10, e11⟩ := matrix_twist_entries a ha (emb g)
  change X 0 0 = rf (W 0 0) at e00
  change X 0 1 = rf (a * W 0 1) at e01
  change rf a * X 1 0 = rf (W 1 0) at e10
  change X 1 1 = rf (W 1 1) at e11
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change rf (a ^ 3 * W 0 0) = rf a ^ 3 * X 0 0
    rw [map_mul, map_pow, e00]
  · change rf (a ^ 4 * W 0 1) = rf a ^ 3 * X 0 1
    rw [map_mul, map_pow, e01, map_mul, pow_succ, mul_assoc]
  · change rf (a ^ 2 * W 1 0) = rf a ^ 3 * X 1 0
    rw [map_mul, map_pow, ← e10]
    ring
  · change rf (a ^ 3 * W 1 1) = rf a ^ 3 * X 1 1
    rw [map_mul, map_pow, e11]

set_option maxHeartbeats 400000 in
lemma G_spec (a : R.{u}) (ha : a ≠ 0) (hCube : a ^ 3 = 3) (g : K.{u}) :
    g ∈ G a ha ↔ ∀ i j, rootMatrix a g i j ∈ Set.range integerMap := by
  have hr : rf a ^ 3 = qf (3 : Q) := by
    rw [← map_pow, hCube, map_ofNat, map_ofNat]
  have hr3 : (3 : Q) ≠ 0 := by norm_num
  have hroot (i j : Fin 2) :
      rf (rootMatrix a g i j) = qf (3 : Q) * (twist a ha (emb g) : M2 L.{u}) i j := by
    have hh := congrArg (fun A : M2 L.{u} => A i j) (rootMatrix_spec a ha g)
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hr] using hh
  change twist a ha (emb g) ∈ ratGL ↔ _
  rw [ratGL_iff, ratM_iff]
  constructor
  · intro h i j
    apply (rational_integer _).1
    obtain ⟨x, hx⟩ := h i j
    exact ⟨3 * x, by rw [map_mul, hx, hroot]⟩
  · intro h i j
    obtain ⟨x, hx⟩ := (rational_integer _).2 (h i j)
    refine ⟨x / 3, ?_⟩
    rw [map_div₀, hx, hroot, mul_comm (qf (3 : Q)), mul_div_cancel_right₀ _ ((_root_.map_ne_zero qf).2 hr3)]

lemma map_transvection {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (i j : Fin 2) (hij : i ≠ j) (t : A) :
    SpecialLinearGroup.map f (SpecialLinearGroup.transvection hij t) =
      SpecialLinearGroup.transvection hij (f t) := by
  apply Subtype.ext
  change f.mapMatrix (1 + Matrix.single i j t) = 1 + Matrix.single i j (f t)
  rw [map_add, map_one]
  change 1 + (Matrix.single i j t).map f = _
  rw [Matrix.map_single]

set_option maxHeartbeats 400000 in
noncomputable def axisK (a : R.{u}) (haM : a ∈ m.{u})
    (i j : Fin 2) (hij : i ≠ j) (x : Z) : K.{u} := by
  let t : R.{u} := if i = 0 then a ^ 2 * integerMap x else a * (3 * integerMap x)
  have ht : t ∈ m.{u} := by
    dsimp [t]
    split
    · exact m.{u}.mul_mem_right _ (m.{u}.pow_mem_of_mem haM 2 (by decide))
    · exact m.{u}.mul_mem_right _ haM
  let sl := SpecialLinearGroup.transvection hij t
  refine ⟨sl, ?_⟩
  change SpecialLinearGroup.map (R := R.{u}) (S := R.{u} ⧸ m.{u})
    (Ideal.Quotient.mk m.{u}) sl = 1
  change SpecialLinearGroup.map (R := R.{u}) (S := R.{u} ⧸ m.{u})
    (Ideal.Quotient.mk m.{u}) (SpecialLinearGroup.transvection hij t) = 1
  rw [map_transvection, (Ideal.Quotient.eq_zero_iff_mem).2 ht,
    SpecialLinearGroup.transvection_coeff_zero]

set_option maxHeartbeats 400000 in
lemma axis_twist (a : R.{u}) (ha : a ≠ 0) (haM : a ∈ m.{u}) (hCube : a ^ 3 = 3)
    (i j : Fin 2) (hij : i ≠ j) (x : Z) :
    twist a ha (emb (axisK a haM i j hij x)) =
      GeneralLinearGroup.map qf
        (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij (3 * (x : Q)))) := by
  let t : R.{u} := if i = 0 then a ^ 2 * integerMap x else a * (3 * integerMap x)
  let v : L.{u} := qf (3 * (x : Q))
  let d : Fin 2 → L.{u} := ![rf a, 1]
  let T := twistUnit a ha
  have hv : v = rf a ^ 3 * rf (integerMap x) := by
    change qf (3 * (x : Q)) = _
    rw [← map_pow, hCube, map_mul, map_ofNat, map_ofNat]
    rfl
  have hD : (!![rf a, 0; 0, 1] : M2 L.{u}) = diagonal d := by
    apply Matrix.ext
    intro k l
    fin_cases k <;> fin_cases l <;> rfl
  have he : v * d j = d i * rf t := by
    fin_cases i <;> fin_cases j <;> try contradiction
    · change v * 1 = rf a * rf (a ^ 2 * integerMap x)
      rw [mul_one, hv, map_mul, map_pow]
      ring
    · change v * rf a = 1 * rf (a * (3 * integerMap x))
      rw [one_mul, hv, ← hCube, map_mul, map_mul, map_pow]
      ring
  have hm : (1 + Matrix.single i j v) * diagonal d =
      diagonal d * (1 + Matrix.single i j (rf t)) := by
    rw [add_mul, mul_add, one_mul, mul_one]
    congr 1
    apply Matrix.ext
    intro k l
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
    by_cases h : i = k ∧ j = l
    · rcases h with ⟨rfl, rfl⟩
      simpa only [and_self, if_true] using he
    · simp [h]
  let g := emb (axisK a haM i j hij x)
  let U := GeneralLinearGroup.map qf.{u}
    (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij (3 * (x : Q))))
  have hg : rf.mapMatrix (g : M2 R.{u}) = 1 + Matrix.single i j (rf t) := by
    change rf.mapMatrix (1 + Matrix.single i j t) = _
    rw [map_add, map_one]
    change 1 + (Matrix.single i j t).map rf = _
    rw [Matrix.map_single]
  have hU : (U : M2 L.{u}) = 1 + Matrix.single i j v := by
    change qf.{u}.mapMatrix (1 + Matrix.single i j (3 * (x : Q))) = _
    rw [map_add, map_one]
    change 1 + (Matrix.single i j (3 * (x : Q))).map qf.{u} = _
    rw [Matrix.map_single]
  change twist a ha g = U
  refine mul_right_cancel (b := T) ?_
  apply Units.ext
  change (twist a ha g : M2 L.{u}) * !![rf a, 0; 0, 1] =
    (U : M2 L.{u}) * !![rf a, 0; 0, 1]
  rw [twist_eq, hD, hg, hU]
  exact hm.symm

noncomputable def axis (a : R.{u}) (ha : a ≠ 0) (haM : a ∈ m.{u}) (hCube : a ^ 3 = 3)
    (i j : Fin 2) (hij : i ≠ j) (x : Z) : G a ha :=
  ⟨axisK a haM i j hij x, by
    change twist a ha (emb _) ∈ ratGL
    rw [axis_twist a ha haM hCube]
    exact ⟨_, Subgroup.mem_top _, rfl⟩⟩

end MO467322

open Matrix
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

set_option maxHeartbeats 400000 in
lemma rat_smul (t : Q) {X : M2 L.{u}} (h : X ∈ ratM) : qf.{u} t • X ∈ ratM := by
  rw [ratM_iff] at h ⊢
  intro i j
  obtain ⟨z, hz⟩ := h i j
  refine ⟨t * z, ?_⟩
  change qf (t * z) = qf t * X i j
  rw [map_mul, hz]

set_option maxHeartbeats 400000 in
lemma rat_single (X U : GL (Fin 2) L.{u}) (i j : Fin 2) (t : Q) (ht : t ≠ 0)
    (hu : (U : M2 L.{u}) = 1 + qf.{u} t • single i j 1)
    (h : X * U * X⁻¹ ∈ ratGL) :
    (X : M2 L.{u}) * single i j 1 * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) ∈ ratM := by
  have hh := ratM.sub_mem ((ratGL_iff _).1 h) ratM.one_mem
  change (X : M2 L.{u}) * (U : M2 L.{u}) * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) - 1 ∈ ratM at hh
  have hi : (X : M2 L.{u}) * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) = 1 :=
    congrArg Units.val (mul_inv_cancel X)
  rw [hu, mul_add, add_mul, mul_one, hi, add_sub_cancel_left,
    Matrix.mul_smul, Matrix.smul_mul] at hh
  have hscale := rat_smul t⁻¹ hh
  have he : qf t⁻¹ * qf t = 1 := by rw [← map_mul, inv_mul_cancel₀ ht, map_one]
  rw [smul_smul, he, one_smul] at hscale
  exact hscale

set_option maxHeartbeats 400000 in
lemma matrixUnit_mul (i j k : Fin 2) :
    (single i j 1 : M2 L.{u}) * single j k 1 = single i k 1 := by
  simpa using (Matrix.single_mul_single_same i j k (1 : L.{u}))

set_option maxHeartbeats 400000 in
lemma all_units_rat (X : GL (Fin 2) L.{u})
    (h01 : (X : M2 L.{u}) * single 0 1 1 * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) ∈ ratM)
    (h10 : (X : M2 L.{u}) * single 1 0 1 * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) ∈ ratM) :
    ∀ i j : Fin 2, (X : M2 L.{u}) * single i j 1 * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) ∈ ratM := by
  have hi : ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) * (X : M2 L.{u}) = 1 :=
    congrArg Units.val (inv_mul_cancel X)
  have hc (A B : M2 L.{u}) :
      ((X : M2 L.{u}) * A * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u})) *
        ((X : M2 L.{u}) * B * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u})) =
      (X : M2 L.{u}) * (A * B) * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) := by
    calc
      _ = (X : M2 L.{u}) * A * (((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) * (X : M2 L.{u})) * B *
          ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) := by noncomm_ring
      _ = _ := by rw [hi, mul_one]; noncomm_ring
  have h00 := ratM.mul_mem h01 h10
  have h11 := ratM.mul_mem h10 h01
  rw [hc, matrixUnit_mul] at h00 h11
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

set_option maxHeartbeats 400000 in
lemma primitive_rational (X : GL (Fin 2) L.{u})
    (h : ∀ i j : Fin 2, (X : M2 L.{u}) * single i j 1 *
      ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) ∈ ratM) :
    ∃ (Y : M2 Z) (c : L.{u}), (∃ i j, Y i j = 1) ∧ c ≠ 0 ∧
      ∀ i j, rf (integerMap (Y i j)) = c * (X : M2 L.{u}) i j := by
  classical
  let V : M2 L.{u} := ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u})
  have hv : V ≠ 0 := by
    intro hv
    have hh : V * (X : M2 L.{u}) = 1 := congrArg Units.val (inv_mul_cancel X)
    rw [hv, zero_mul] at hh
    exact zero_ne_one hh
  obtain ⟨k, l, hkl⟩ : ∃ k l, V k l ≠ 0 := by
    by_contra!
    apply hv
    exact Matrix.ext (by assumption)
  have hh (i j : Fin 2) :
      (X : M2 L.{u}) i j * V k l ∈ Set.range qf := by
    have h₀ := (ratM_iff _).1 (h j k) i l
    convert h₀ using 1
    fin_cases j <;> fin_cases k <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
  choose b hb using hh
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p : Fin 2 × Fin 2 => ‖b p.1 p.2‖)
  have hb0 : b p.1 p.2 ≠ 0 := by
    intro hz
    have hz' (i j : Fin 2) : b i j = 0 := by
      exact norm_eq_zero.mp (le_antisymm (by simpa [hz] using hp (i, j)) (norm_nonneg _))
    apply (show (X : M2 L.{u}) ≠ 0 from Units.ne_zero X)
    apply Matrix.ext
    intro i j
    have h' := hb i j
    rw [hz', map_zero, eq_comm, mul_eq_zero] at h'
    exact h'.resolve_right hkl
  let Y : M2 Z := fun i j =>
    ⟨b i j / b p.1 p.2, by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hb0)]
      exact hp (i,j)⟩
  refine ⟨Y, V k l / qf (b p.1 p.2), ⟨p.1, p.2, ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    exact div_self hb0
  · exact div_ne_zero hkl ((_root_.map_ne_zero qf).2 hb0)
  · intro i j
    change qf (b i j / b p.1 p.2) = _
    rw [map_div₀, hb]
    ring

end MO467322

open Matrix

namespace MO467322
local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev u5 : SpecialLinearGroup (Fin 2) (ZMod 5) :=
  SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 3

abbrev l5 : SpecialLinearGroup (Fin 2) (ZMod 5) :=
  SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) 3

set_option maxHeartbeats 400000 in
lemma nonsolvable_witness {D : Type*} [Group D]
    (f : D →* SpecialLinearGroup (Fin 2) (ZMod 5)) (u l : D)
    (hu : f u = u5) (hl : f l = l5) : ¬ Group.IsSolvable D := by
  intro hs
  have wu : (⁅u5 ^ 2 * l5 ^ 2 * u5 ^ 4 * l5, u5⁆) ^ 2 = u5 := by
    rw [commutatorElement_def]
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | decide
      | norm_num [u5, l5, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two, Matrix.mul_fin_two, SpecialLinearGroup.transvection,
          Matrix.transvection, Matrix.single, pow_succ]
  have wl : (⁅u5 ^ 2 * l5 ^ 2 * u5 ^ 4 * l5, l5⁆) ^ 2 = l5 := by
    rw [commutatorElement_def]
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | decide
      | norm_num [u5, l5, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two, Matrix.mul_fin_two, SpecialLinearGroup.transvection,
          Matrix.transvection, Matrix.single, pow_succ]
  have hn : ∀ n, ∃ x ∈ derivedSeries D n,
      ∃ y ∈ derivedSeries D n, f x = u5 ∧ f y = l5 := by
    intro n
    induction n with
    | zero =>
      exact ⟨u, by simp [derivedSeries_zero], l, by simp [derivedSeries_zero], hu, hl⟩
    | succ n ih =>
      obtain ⟨x, hx, y, hy, fx, fy⟩ := ih
      let d := x ^ 2 * y ^ 2 * x ^ 4 * y
      have hd : d ∈ derivedSeries D n := by
        exact (derivedSeries D n).mul_mem
          ((derivedSeries D n).mul_mem
            ((derivedSeries D n).mul_mem
              ((derivedSeries D n).pow_mem hx 2) ((derivedSeries D n).pow_mem hy 2))
            ((derivedSeries D n).pow_mem hx 4)) hy
      rw [derivedSeries_succ]
      refine ⟨⁅d, x⁆ ^ 2, Subgroup.pow_mem _ (Subgroup.commutator_mem_commutator hd hx) 2,
        ⁅d, y⁆ ^ 2, Subgroup.pow_mem _ (Subgroup.commutator_mem_commutator hd hy) 2, ?_, ?_⟩
      · simpa only [d, commutatorElement_def, map_pow, map_mul, map_inv, fx, fy] using wu
      · simpa only [d, commutatorElement_def, map_pow, map_mul, map_inv, fx, fy] using wl
  obtain ⟨n, hn₀⟩ := hs.solvable
  obtain ⟨x, hx, _, _, fx, _⟩ := hn n
  rw [hn₀, Subgroup.mem_bot] at hx
  have hc : u5 ≠ 1 := by
    intro h
    have he := congrArg (fun q : SpecialLinearGroup (Fin 2) (ZMod 5) => q.1 0 1) h
    norm_num [u5, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single] at he
    exact (by decide : (3 : ZMod 5) ≠ 0) he
  exact hc (by simpa [hx] using fx.symm)

end MO467322

open Matrix
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

set_option maxHeartbeats 400000 in
lemma G_nonsolvable (a : R.{u}) (ha : a ≠ 0) (haM : a ∈ m) (hCube : a ^ 3 = 3) :
    ¬ Group.IsSolvable (G a ha) := by
  intro hs
  letI : CharZero L.{u} := charZero_of_injective_ringHom qf.{u}.injective
  let ρ := (twist a ha).comp (emb.comp (G a ha).subtype)
  let ψ : SpecialLinearGroup (Fin 2) ℤ →* GL (Fin 2) L.{u} :=
    (GeneralLinearGroup.map (Int.castRingHom L.{u})).comp SpecialLinearGroup.toGL
  let D := ρ.range.comap ψ
  let d : D →* ρ.range :=
    { toFun := fun x => ⟨ψ x.1, x.2⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun x y => Subtype.ext (map_mul ψ x.1 y.1) }
  have hd : Function.Injective d := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    have hh := congrArg (fun w : ρ.range => (w.1 : M2 L.{u}) i j) he
    exact Int.cast_injective hh
  letI : Group.IsSolvable (G a ha) := hs
  letI : Group.IsSolvable ρ.range :=
    solvable_of_surjective ρ.rangeRestrict_surjective
  have hD : Group.IsSolvable D := solvable_of_solvable_injective hd
  let u₀ := SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (3 : ℤ)
  let l₀ := SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (3 : ℤ)
  have axis_mem (i j : Fin 2) (hij : i ≠ j) :
      SpecialLinearGroup.transvection hij (3 : ℤ) ∈ D := by
    change ψ (SpecialLinearGroup.transvection hij 3) ∈ ρ.range
    refine ⟨axis a ha haM hCube i j hij 1, ?_⟩
    change twist a ha (emb (axisK a haM i j hij 1)) = _
    rw [axis_twist a ha haM hCube]
    apply Units.ext
    change qf.{u}.mapMatrix (1 + Matrix.single i j (3 * ((1 : Z) : Q))) =
      (Int.castRingHom L.{u}).mapMatrix (1 + Matrix.single i j (3 : ℤ))
    rw [map_add, map_add, map_one, map_one]
    change 1 + (Matrix.single i j (3 * ((1 : Z) : Q))).map qf.{u} =
      1 + (Matrix.single i j (3 : ℤ)).map (Int.castRingHom L.{u})
    rw [Matrix.map_single, Matrix.map_single]
    have h1 : (((1 : Z) : Q)) = 1 := map_one PadicInt.Coe.ringHom
    rw [h1, mul_one, map_ofNat, map_ofNat]
  let f : D →* SpecialLinearGroup (Fin 2) (ZMod 5) :=
    (SpecialLinearGroup.map (Int.castRingHom (ZMod 5))).comp D.subtype
  apply nonsolvable_witness f ⟨u₀, axis_mem _ _ _⟩ ⟨l₀, axis_mem _ _ _⟩ _ _ hD
  · change SpecialLinearGroup.map (Int.castRingHom (ZMod 5)) u₀ = u5
    dsimp only [u₀]
    rw [map_transvection] <;> rfl
  · change SpecialLinearGroup.map (Int.castRingHom (ZMod 5)) l₀ = l5
    dsimp only [l₀]
    rw [map_transvection] <;> rfl

end MO467322

open Matrix Filter
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

set_option maxHeartbeats 400000 in
lemma G_closed (a : R.{u}) (ha : a ≠ 0) (hCube : a ^ 3 = 3) :
    letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
    ∀ [IsTopologicalRing R.{u}] [T2Space R.{u}], IsClosed (G a ha : Set K) := by
  letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
  intro _ _
  have hC : IsClosed (Set.range (integerMap : Z →+* R.{u})) :=
    (isCompact_range integerMap_cont).isClosed
  have hval : Continuous (fun g : K.{u} => (g.1 : M2 R.{u})) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc (i j : Fin 2) : Continuous (fun g : K.{u} => rootMatrix a g i j) := by
    have hh (i j : Fin 2) : Continuous (fun g : K.{u} => (g.1 : M2 R.{u}) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hval)
    fin_cases i <;> fin_cases j
    · exact continuous_const.mul (hh 0 0)
    · exact continuous_const.mul (hh 0 1)
    · exact continuous_const.mul (hh 1 0)
    · exact continuous_const.mul (hh 1 1)
  have he : (G a ha : Set K) = ⋂ i : Fin 2, ⋂ j : Fin 2,
      (fun g : K.{u} => rootMatrix a g i j) ⁻¹' Set.range integerMap := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, G_spec a ha hCube]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => hC.preimage (hc i j)

set_option maxHeartbeats 400000 in
lemma axis_zero (a : R.{u}) (ha : a ≠ 0) (haM : a ∈ m) (hCube : a ^ 3 = 3)
    (i j : Fin 2) (hij : i ≠ j) : axis a ha haM hCube i j hij 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext k l
  simp [axis, axisK, SpecialLinearGroup.transvection, Matrix.transvection]

set_option maxHeartbeats 400000 in
lemma axis_continuous (a : R.{u}) (ha : a ≠ 0) (haM : a ∈ m) (hCube : a ^ 3 = 3)
    (i j : Fin 2) (hij : i ≠ j) :
    letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
    ∀ [IsTopologicalRing R.{u}], Continuous (axis a ha haM hCube i j hij) := by
  letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
  intro _
  have hC : Continuous (integerMap : Z →+* R.{u}) := integerMap_cont
  have ht : Continuous (fun x : Z => if i = 0 then a ^ 2 * integerMap x
      else a * (3 * integerMap x)) := by
    by_cases h : i = 0 <;> simp only [h, if_true, if_false]
    · exact continuous_const.mul hC
    · exact continuous_const.mul (continuous_const.mul hC)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  refine continuous_pi fun k => continuous_pi fun l => ?_
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split
  · exact continuous_const.add ht
  · exact continuous_const

set_option maxHeartbeats 400000 in
lemma axis_eventually (a : R.{u}) (ha : a ≠ 0) (haM : a ∈ m) (hCube : a ^ 3 = 3)
    (i j : Fin 2) (hij : i ≠ j) :
    letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
    ∀ [IsTopologicalRing R.{u}] (J : Subgroup (G a ha)), IsOpen (J : Set (G a ha)) →
      ∃ n : ℕ, axis a ha haM hCube i j hij ((3 : Z) ^ n) ∈ J := by
  letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
  intro _ J hJ
  have hn : ‖(3 : Z)‖ < 1 := by
    change ‖((3 : ℕ) : Q)‖ < 1
    exact Padic.norm_p_lt_one (p := 3)
  have hP := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  have hC : Continuous (axis a ha haM hCube i j hij) := axis_continuous a ha haM hCube i j hij
  have hh := hC.continuousAt (x := 0) |>.tendsto.comp hP
  rw [axis_zero a ha haM hCube i j hij] at hh
  exact (hh.eventually_mem (hJ.mem_nhds J.one_mem)).exists

set_option maxHeartbeats 400000 in
lemma conj_rat_of_mem (a : R.{u}) (ha : a ≠ 0) (H : Subgroup (GL (Fin 2) R.{u}))
    (h : H) (g : G a ha)
    (hg : g ∈ (conjugateIntersection ((G a ha).map emb) H).comap
      (emb.comp (G a ha).subtype)) :
    twist a ha h.1 * twist a ha (emb g.1) * (twist a ha h.1)⁻¹ ∈ ratGL := by
  have hh : emb g.1 ∈ conjugateIntersection ((G a ha).map emb) H := hg
  rw [conjugateIntersection, Subgroup.mem_iInf] at hh
  obtain ⟨k, ⟨x, hx, rfl⟩, hk⟩ := hh h⁻¹
  change h.1⁻¹ * emb x * (h.1⁻¹)⁻¹ = emb g.1 at hk
  have he : h.1 * emb g.1 * h.1⁻¹ = emb x := by rw [← hk]; group
  rw [← map_inv, ← map_mul, ← map_mul, he]
  exact hx

end MO467322

open Matrix
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

set_option maxHeartbeats 400000 in
lemma normalizer_diagonal (a : R.{u}) (ha : a ≠ 0) (hCube : a ^ 3 = 3)
    (M : Ideal R.{u}) (hM : M.IsMaximal) (haM : a ∈ M)
    (w : GL (Fin 2) R.{u})
    (h : ∀ i j : Fin 2, (twist a ha w : M2 L.{u}) * single i j 1 *
      (((twist a ha w)⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) ∈ ratM) :
    (w : M2 R.{u}) 0 1 ∈ M ∧ (w : M2 R.{u}) 1 0 ∈ M := by
  let W : M2 R.{u} := w
  let X : M2 L.{u} := twist a ha w
  obtain ⟨Y, c, hp, hc, e⟩ := primitive_rational (twist a ha w) h
  change ∀ i j, rf (integerMap (Y i j)) = c * X i j at e
  have ⟨e00, e01, e10, e11⟩ := matrix_twist_entries a ha w
  change X 0 0 = rf (W 0 0) at e00
  change X 0 1 = rf (a * W 0 1) at e01
  change rf a * X 1 0 = rf (W 1 0) at e10
  change X 1 1 = rf (W 1 1) at e11
  have ex : X 0 1 * X 1 0 = rf (W 0 1) * rf (W 1 0) := by
    rw [e01, map_mul, mul_comm (rf a), mul_assoc, e10]
  have ey : rf (integerMap Y.det) = c ^ 2 * rf W.det := by
    simp only [Matrix.det_fin_two, map_sub, map_mul, e]
    calc
      c * X 0 0 * (c * X 1 1) - c * X 0 1 * (c * X 1 0) =
          c ^ 2 * (X 0 0 * X 1 1 - X 0 1 * X 1 0) := by ring
      _ = _ := by rw [e00, e11, ex]
  let v : R.{u} := (GeneralLinearGroup.det w⁻¹).val
  have hv : W.det * v = 1 := congrArg Units.val (by
    rw [← map_mul, mul_inv_cancel, map_one] :
      GeneralLinearGroup.det w * GeneralLinearGroup.det w⁻¹ = 1)
  let z : R.{u} := integerMap Y.det * v
  have ez : rf z = c ^ 2 := by
    dsimp only [z]
    rw [map_mul, ey, mul_assoc, ← map_mul, hv, map_one, mul_one]
  have hd : z * W.det = integerMap Y.det := by
    dsimp only [z]
    rw [mul_assoc, mul_comm v, hv, mul_one]
  have hinj : Function.Injective (rf : R.{u} → L.{u}) := Subtype.val_injective
  apply diagonal_reduction integerMap M hM.isPrime a hCube ha haM
    (integerMap_mem M hM) Y W z v hp rfl hd
  · apply hinj
    rw [map_pow, map_mul, ez, map_pow, e, e00]
    ring
  · apply hinj
    rw [map_pow, map_mul, map_pow, map_mul, ez, map_pow, e, e01, map_mul]
    ring
  · apply hinj
    simp only [map_mul, map_pow, ez, e]
    rw [show rf a ^ 2 * (c * X 1 0) ^ 2 = c ^ 2 * (rf a * X 1 0) ^ 2 by ring, e10]
  · apply hinj
    rw [map_pow, map_mul, ez, map_pow, e, e11]
    ring

end MO467322

open Matrix
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

lemma card_prime_to_three (M : Ideal R.{u}) [hM : M.IsMaximal]
    (n : ℕ) (hcp : n.Coprime 3) : (n : R.{u} ⧸ M) ≠ 0 := by
  intro hn
  have hh : integerMap (n : Z) ∈ M := by
    apply (Ideal.Quotient.eq_zero_iff_mem).1
    simpa only [map_natCast] using hn
  obtain ⟨q, hq⟩ := (integerMap_mem M hM _).1 hh
  have hz : (n : ZMod 3) = 0 := by
    have hh := congrArg PadicInt.toZMod hq
    have hthree : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    simpa only [map_mul, map_natCast, map_ofNat, hthree, zero_mul] using hh
  exact ((Fact.out : Nat.Prime 3).coprime_iff_not_dvd.mp hcp.symm)
    ((ZMod.natCast_eq_zero_iff n 3).mp hz)

set_option maxHeartbeats 400000 in
lemma finite_diagonal_commutative {A : Type*} [CommRing A] [IsDomain A]
    (M : Ideal A) [M.IsMaximal] (H : Subgroup (GL (Fin 2) A)) [Finite H]
    (hn : (Nat.card H : A ⧸ M) ≠ 0)
    (hdiag : ∀ h : H, ((h.1 : GL (Fin 2) A) : M2 A) 0 1 ∈ M ∧
      ((h.1 : GL (Fin 2) A) : M2 A) 1 0 ∈ M) : IsMulCommutative H := by
  classical
  let f : H →* GL (Fin 2) (A ⧸ M) :=
    (GeneralLinearGroup.map (Ideal.Quotient.mk M)).comp H.subtype
  let n := Nat.card H
  have hKer (x : H) (hx : f x = 1) : x = 1 := by
    letI := Fintype.ofFinite H
    have hpow : x ^ n = 1 := by
      simpa only [n, Nat.card_eq_fintype_card] using (pow_card_eq_one (x := x))
    have hpow' : (x.1 : GL (Fin 2) A) ^ n = 1 := congrArg Subtype.val hpow
    apply Subtype.ext
    exact prime_to_residue_kernel M x.1 n hn hpow' hx
  have hinj : Function.Injective f := by
    intro x y he
    have heq : f (x * y⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    calc
      x = (x * y⁻¹) * y := by group
      _ = y := by rw [hKer _ heq, one_mul]
  constructor
  constructor
  intro x y
  apply hinj
  rw [map_mul, map_mul]
  have hzeros (x : H) :
      (f x : M2 (A ⧸ M)) 0 1 = 0 ∧ (f x : M2 (A ⧸ M)) 1 0 = 0 :=
    ⟨(Ideal.Quotient.eq_zero_iff_mem).2 (hdiag x).1,
      (Ideal.Quotient.eq_zero_iff_mem).2 (hdiag x).2⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, (hzeros x).1, (hzeros x).2,
      (hzeros y).1, (hzeros y).2, mul_comm]

end MO467322

open Matrix
open OMA.S_mo_467322

namespace MO467322
universe u
variable [Fact (Nat.Prime 3)]

set_option maxHeartbeats 400000 in
lemma axis_matrix (a : R.{u}) (ha : a ≠ 0) (haM : a ∈ m) (hCube : a ^ 3 = 3)
    (i j : Fin 2) (hij : i ≠ j) (x : Z) :
    (twist a ha (emb (axis a ha haM hCube i j hij x).1) : M2 L.{u}) =
      1 + qf.{u} (3 * (x : Q)) • single i j 1 := by
  change (twist a ha (emb (axisK a haM i j hij x)) : M2 L.{u}) = _
  rw [axis_twist a ha haM hCube]
  change qf.{u}.mapMatrix (1 + Matrix.single i j (3 * (x : Q))) = _
  rw [map_add, map_one]
  change 1 + (Matrix.single i j (3 * (x : Q))).map qf.{u} = _
  rw [Matrix.map_single, Matrix.smul_single, smul_eq_mul, mul_one]

set_option maxHeartbeats 400000 in
lemma open_intersection_diagonal (a : R.{u}) (ha : a ≠ 0) (haM : a ∈ m)
    (hCube : a ^ 3 = 3) (M : Ideal R.{u}) (hM : M.IsMaximal) (haM' : a ∈ M)
    (H : Subgroup (GL (Fin 2) R.{u})) :
    letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
    ∀ [IsTopologicalRing R.{u}],
    IsOpen (↑((conjugateIntersection ((G a ha).map emb) H).comap
      (emb.comp (G a ha).subtype)) : Set (G a ha)) →
    ∀ h : H, (h.1 : M2 R.{u}) 0 1 ∈ M ∧ (h.1 : M2 R.{u}) 1 0 ∈ M := by
  letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
  intro _ hopen h
  let J := (conjugateIntersection ((G a ha).map emb) H).comap
    (emb.comp (G a ha).subtype)
  let X := twist a ha h.1
  have hh (i j : Fin 2) (hij : i ≠ j) :
      (X : M2 L.{u}) * single i j 1 * ((X⁻¹ : GL (Fin 2) L.{u}) : M2 L.{u}) ∈ ratM := by
    obtain ⟨n, hn⟩ := axis_eventually a ha haM hCube i j hij J hopen
    let x := (3 : Z) ^ n
    let g := axis a ha haM hCube i j hij x
    have h3 : (3 : Q) ≠ 0 := by norm_num
    have hx : (x : Q) ≠ 0 := pow_ne_zero _ h3
    exact rat_single X (twist a ha (emb g.1)) i j (3 * (x : Q)) (mul_ne_zero h3 hx)
      (axis_matrix a ha haM hCube i j hij x) (conj_rat_of_mem a ha H h g hn)
  exact normalizer_diagonal a ha hCube M hM haM' h.1
    (all_units_rat X (hh 0 1 (by decide)) (hh 1 0 (by decide)))

end MO467322

open Filter Matrix
namespace MO467322
set_option maxHeartbeats 400000 in
lemma adic_separated {A : Type*} [CommRing A] (I : Ideal A)
    (hsep : (⨅ n : ℕ, I ^ n) = ⊥) : @T2Space A I.adicTopology := by
  letI : TopologicalSpace A := I.adicTopology
  apply t2Space_iff_nhds.mpr
  intro x y hxy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x - y ∉ I ^ n := by
    by_contra! h
    have hh : x - y ∈ ⨅ n : ℕ, I ^ n := by simpa only [Submodule.mem_iInf] using h
    rw [hsep, Submodule.mem_bot] at hh
    exact hxy (sub_eq_zero.mp hh)
  refine ⟨(fun z => x + z) '' ↑(I ^ n),
    (Ideal.hasBasis_nhds_adic I x).mem_of_mem (by trivial : True),
    (fun z => y + z) '' ↑(I ^ n),
    (Ideal.hasBasis_nhds_adic I y).mem_of_mem (by trivial : True), ?_⟩
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  apply hn
  have hh : x - y = t - s := by linear_combination -he
  rw [hh]
  exact (I ^ n).sub_mem ht hs

set_option maxHeartbeats 400000 in
lemma adic_powers_separate {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (I P : Ideal A) [hP : P.IsPrime] (hIP : I ≤ P) :
    (⨅ n : ℕ, I ^ n) = ⊥ := by
  let S := Localization.AtPrime P
  let f : A →+* S := algebraMap A S
  let J := I.map f
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have hJ : J ≠ ⊤ := by
    have hh : J ≤ IsLocalRing.maximalIdeal S := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P S]
      exact Ideal.map_mono hIP
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top hh
  have hs := Ideal.iInf_pow_eq_bot_of_isLocalRing J hJ
  apply le_antisymm _ bot_le
  intro x hx
  have hxmap : f x ∈ ⨅ n : ℕ, J ^ n := by
    rw [Submodule.mem_iInf] at hx ⊢
    intro n
    change f x ∈ (I.map f) ^ n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f (hx n)
  rw [hs, Submodule.mem_bot] at hxmap
  have hle : P.primeCompl ≤ nonZeroDivisors A := by
    intro z hz
    exact mem_nonZeroDivisors_of_ne_zero (fun he => hz (he.symm ▸ P.zero_mem))
  simpa only [Submodule.mem_bot] using ((IsLocalization.injective S hle) (hxmap.trans (map_zero f).symm))

end MO467322

open Matrix
open OMA.S_mo_467322
open MO467322

universe u

set_option maxHeartbeats 400000 in
lemma MO467322.contradicts_conclusion [Fact (Nat.Prime 3)]
    (claim :
      letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
      ∀ g : Subgroup K.{u}, IsClosed (g : Set K) → ¬ Group.IsSolvable g →
        ∃ H : Subgroup (GL (Fin 2) R.{u}), Finite H ∧
          (Nat.card H).Coprime 3 ∧ ¬ IsMulCommutative H ∧
          IsOpen (↑((conjugateIntersection (g.map emb) H).comap
            (emb.comp g.subtype)) : Set g)) : False := by
  obtain ⟨a, ha⟩ := (cubeRoot : ∃ a : R.{u}, a ^ 3 = 3)
  have h3 : (3 : R.{u}) ≠ 0 := by
    intro h
    have hQ : (3 : Q) ≠ 0 := by norm_num
    apply hQ
    apply qf.injective
    simpa only [map_ofNat, map_zero] using congrArg rf h
  have ha0 : a ≠ 0 := by
    intro h
    apply h3
    simpa [h] using ha.symm
  letI : TopologicalSpace R.{u} := (m : Ideal R.{u}).adicTopology
  let g := G a ha0
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R.{u}) bot_ne_top
  letI : M.IsMaximal := hM
  letI : M.IsPrime := hM.isPrime
  have hmM : m ≤ M := by
    intro x hx
    change x ∈ Ring.jacobson R.{u} at hx
    rw [← Ideal.jacobson_bot, ← Ideal.comap_id (⊥ : Ideal R.{u}).jacobson,
      Ideal.comap_jacobson] at hx
    exact (Ideal.mem_sInf.mp hx) (show Ideal.comap (RingHom.id R.{u}) M ∈ _ from
      ⟨M, ⟨bot_le, hM⟩, rfl⟩)
  letI : IsTopologicalRing R.{u} := by infer_instance
  letI : T2Space R.{u} := by
    letI : IsFractionRing Z Q := PadicInt.isFractionRing
    letI : IsNoetherianRing R.{u} :=
      IsIntegralClosure.isNoetherianRing Z Q L.{u} (integralClosure Z L.{u})
    exact adic_separated m (adic_powers_separate m M hmM)
  have haM : a ∈ m := root_mem a ha
  have gc : IsClosed (g : Set K) := G_closed a ha0 ha
  have gs : ¬ Group.IsSolvable g := G_nonsolvable a ha0 haM ha
  obtain ⟨H, hfin, hcp, hncomm, hopen⟩ := claim g gc gs
  letI : Finite H := hfin
  have haM' : a ∈ M := by
    apply hM.isPrime.mem_of_pow_mem 3
    rw [ha]
    simpa only [map_ofNat] using (integerMap_mem M hM (3 : Z)).2 (dvd_refl _)
  apply hncomm
  exact finite_diagonal_commutative M H (card_prime_to_three M _ hcp)
    (open_intersection_diagonal a ha0 haM ha M hM haM' H hopen)


set_option maxHeartbeats 400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467322.main) := by
  intro claim
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have oddThree : Odd (3 : ℕ) := ⟨1, by decide⟩
  exact MO467322.contradicts_conclusion (claim 3 oddThree MO467322.L)
