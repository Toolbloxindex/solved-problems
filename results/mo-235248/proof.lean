import OMAStatements.S_mo_235248

open OMA.S_mo_235248 AddMonoidAlgebra

namespace MO235248

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- The fixed point c = 1 + u c² gives the square root 1 - 2 u c.
-- At stage k the iteration stabilizes because u^k vanishes.
def approximant {R : Type*} [CommRing R] (u : R) : ℕ → R
  | 0 => 0
  | n + 1 => 1 + u * approximant u n ^ 2

lemma approximant_dvd {R : Type*} [CommRing R] (u : R) (n : ℕ) :
    u ^ n ∣ approximant u (n + 1) - approximant u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (approximant u (n + 1) + approximant u n), ?_⟩
    rw [pow_succ]
    change (1 + u * approximant u (n + 1) ^ 2) -
      (1 + u * approximant u n ^ 2) = _
    calc
      _ = u * ((approximant u (n + 1) - approximant u n) *
        (approximant u (n + 1) + approximant u n)) := by ring
      _ = _ := by rw [hc]; ring

lemma approximant_fixed {R : Type*} [CommRing R] {u : R} {n : ℕ} (h : u ^ n = 0) :
    approximant u n = 1 + u * approximant u n ^ 2 := by
  obtain ⟨c, hc⟩ := approximant_dvd u n
  rw [h, zero_mul, sub_eq_zero] at hc
  exact hc.symm

lemma map_approximant {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (u : R) (n : ℕ) : g (approximant u n) = approximant (g u) n := by
  induction n with
  | zero => exact map_zero g
  | succ n ih => simp only [approximant, map_add, map_one, map_mul, map_pow, ih]

variable (R : Type*) [CommRing R]

noncomputable def u : AddMonoidAlgebra R ℤ :=
  3 * (single 1 1 + single (-1) 1 - 12)

noncomputable def q : AddMonoidAlgebra R ℤ := 1 - 4 * u R

lemma map_u {S : Type*} [CommRing S] (g : R →+* S) :
    mapRingHom ℤ g (u R) = u S := by
  simp only [u, map_mul, map_add, map_sub, map_ofNat, mapRingHom_single, map_one]

lemma map_q {S : Type*} [CommRing S] (g : R →+* S) :
    mapRingHom ℤ g (q R) = q S := by simp [q, map_u, map_ofNat]

lemma stage_u_pow (k : ℕ) : u (ZMod (3 ^ k)) ^ k = 0 := by
  have h : (3 : ZMod (3 ^ k)) ^ k = 0 := by
    exact_mod_cast ZMod.natCast_self (3 ^ k)
  have hc : (3 : AddMonoidAlgebra (ZMod (3 ^ k)) ℤ) ^ k = 0 := by
    simpa only [map_pow, map_ofNat, map_zero] using
      congrArg (singleZeroRingHom (M := ℤ) (R := ZMod (3 ^ k))) h
  simp only [u, mul_pow, hc, zero_mul]

noncomputable def f : TateStages 3 ℤ :=
  fun k => 1 - 2 * u (ZMod (3 ^ k)) * approximant (u (ZMod (3 ^ k))) k

lemma f_compatible : IsCompatible f := by
  intro k
  simp only [f, map_sub, map_one, map_mul, map_ofNat, map_u, map_approximant]
  rw [show approximant (u (ZMod (3 ^ k))) (k + 1) =
    approximant (u (ZMod (3 ^ k))) k from (approximant_fixed (stage_u_pow k)).symm]

lemma f_sq (k : ℕ) : f k ^ 2 = q (ZMod (3 ^ k)) := by
  have h := approximant_fixed (stage_u_pow k)
  dsimp only [f, q]
  linear_combination (-4 * u (ZMod (3 ^ k))) * h

lemma f_mod : f 1 = 1 := by
  have h := stage_u_pow 1
  simp only [pow_one] at h
  change 1 - 2 * u (ZMod (3 ^ 1)) * _ = 1
  rw [h, mul_zero, zero_mul, sub_zero]

lemma f_integral : InHenselization f := by
  letI : Algebra (AddMonoidAlgebra ℤ_[3] ℤ) (TateStages 3 ℤ) := (reduce 3 ℤ).toAlgebra
  refine ⟨f_compatible, f, 1, f_compatible, ?_, ?_, isIntegral_one, rfl, one_mul _⟩
  · intro k
    exact map_one _
  · refine ⟨Polynomial.X ^ 2 - Polynomial.C (q ℤ_[3]), ?_, ?_⟩
    · monicity; norm_num
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      funext k
      change f k ^ 2 - mapRingHom ℤ (PadicInt.toZModPow k) (q ℤ_[3]) = 0
      rw [map_q, f_sq, sub_self]

end MO235248

namespace MO235248

section Laurent

-- Euler differentiation on finite Laurent series works over every stage ring.
variable {R : Type*} [CommRing R]

lemma laurent_induction {P : LaurentPolynomial R → Prop} (f : LaurentPolynomial R)
    (hs : ∀ (n : ℤ) (a : R), P (single n a))
    (ha : ∀ x y, P x → P y → P (x + y)) : P f := by
  refine LaurentPolynomial.induction_on' f ha ?_
  intro n a
  change P (single 0 a * single n 1)
  simpa only [single_mul_single, zero_add, mul_one] using hs n a

noncomputable def euler (h : LaurentPolynomial R) : LaurentPolynomial R :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset h.coeff.support (fun n => (n : R) * h.coeff n)
    (fun n hn => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hn)))

@[simp] lemma coeff_euler (h : LaurentPolynomial R) (n : ℤ) :
    (euler h).coeff n = (n : R) * h.coeff n := rfl

lemma laurent_euler_add (x y : LaurentPolynomial R) :
    euler (x + y) = euler x + euler y := by
  ext n
  simp [mul_add]

lemma laurent_euler_single (n : ℤ) (a : R) :
    euler (single n a) = single n ((n : R) * a) := by
  ext m
  by_cases h : n = m
  · subst m
    simp only [coeff_euler, coeff_single, Finsupp.single_eq_same]
  · simp only [coeff_euler, coeff_single, Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]

lemma laurent_euler_mul (x y : LaurentPolynomial R) :
    euler (x * y) = euler x * y + x * euler y := by
  induction x using laurent_induction with
  | hs n a =>
    induction y using laurent_induction with
    | hs m b =>
      simp only [single_mul_single, laurent_euler_single, Int.cast_add, ← single_add]
      congr 1
      ring
    | ha x y hx hy =>
      simp only [mul_add, laurent_euler_add, hx, hy]
      abel
  | ha x z hx hz =>
    simp only [add_mul, laurent_euler_add, hx, hz]
    abel

lemma coeff_single_mul_laurent (n m : ℤ) (a : R) (x : LaurentPolynomial R) :
    (single n a * x).coeff m = a * x.coeff (m - n) := by
  induction x using laurent_induction with
  | hs k b =>
    simp only [single_mul_single, coeff_single, Finsupp.single_apply]
    by_cases h : n + k = m
    · have h' : k = m - n := by omega
      simp [h, h']
    · have h' : k ≠ m - n := by omega
      simp [h, h']
  | ha x y hx hy =>
    simp only [mul_add, coeff_add, Finsupp.add_apply, hx, hy]

lemma laurent_natCast (n : ℕ) : (n : LaurentPolynomial R) = single 0 (n : R) :=
  (map_natCast (singleZeroRingHom (R := R) (M := ℤ)) n).symm

lemma q_expansion : q R = single 0 145 - single 1 12 - single (-1) 12 := by
  change 1 - 4 * (3 * (single 1 1 + single (-1) 1 - 12)) = _
  rw [← mul_assoc, show (4 : LaurentPolynomial R) * 3 = 12 by norm_num]
  rw [show (1 : LaurentPolynomial R) = single 0 1 from by
    simpa only [Nat.cast_one] using (laurent_natCast (R := R) 1),
    show (12 : LaurentPolynomial R) = single 0 12 from by
    simpa only [Nat.cast_ofNat] using (laurent_natCast (R := R) 12)]
  simp only [ mul_sub, mul_add, single_mul_single, zero_add, mul_one]
  rw [show (12 : R) * 12 = 144 by norm_num, show (145 : R) = 1 + 144 by norm_num,
    single_add]
  abel

lemma euler_q : euler (q R) = single (-1) 12 - single 1 12 := by
  rw [q_expansion]
  have hsub (x y : LaurentPolynomial R) : euler (x - y) = euler x - euler y := by
    have h := laurent_euler_add (x - y) y
    rw [sub_add_cancel] at h
    exact (eq_sub_of_add_eq h.symm)
  simp only [hsub, laurent_euler_single, Int.cast_zero, Int.cast_one, Int.cast_neg,
    zero_mul, one_mul, neg_mul, single_zero, zero_sub]
  simp only [single_neg, sub_neg_eq_add]
  abel

lemma trunc_coeff (x : LaurentPolynomial R) (n : ℕ) :
    (LaurentPolynomial.trunc x).coeff n = x.coeff (n : ℤ) := by
  induction x using laurent_induction with
  | hs i a =>
    have heq : single i a = LaurentPolynomial.C a * LaurentPolynomial.T i := by
      change single i a = single 0 a * single i 1
      simp [single_mul_single]
    rw [heq, LaurentPolynomial.trunc_C_mul_T, ← heq]
    by_cases hi : 0 ≤ i
    · rw [if_pos hi]
      change ((Polynomial.monomial i.toNat) a).coeff n =
        (single i a : LaurentPolynomial R).coeff (n : ℤ)
      simp only [Polynomial.coeff_monomial, coeff_single, Finsupp.single_apply]
      have h : i.toNat = n ↔ i = (n : ℤ) := by omega
      simp [h, eq_comm]
    · rw [if_neg hi]
      change Polynomial.coeff 0 n = (single i a : LaurentPolynomial R).coeff (n : ℤ)
      have h : i ≠ (n : ℤ) := by omega
      simp only [Polynomial.coeff_zero, coeff_single, Finsupp.single_eq_of_ne (Ne.symm h)]
  | ha x y hx hy =>
    simp only [map_add, Polynomial.coeff_add, coeff_add, Finsupp.add_apply, hx, hy]

end Laurent

lemma stage_euler (k : ℕ) :
    2 * (q (ZMod (3 ^ k)) * euler (f k)) = euler (q (ZMod (3 ^ k))) * f k := by
  have h := congrArg euler (f_sq k)
  rw [pow_two, laurent_euler_mul] at h
  rw [← h, ← f_sq, pow_two]
  ring

lemma stage_recurrence (k n : ℕ) :
    let a := fun i : ℕ => (f k).coeff (i : ℤ);
    -12 * ((2 : ZMod (3 ^ k)) * (n + 2 : ℕ) + 1) * a (n + 2) +
      290 * (n + 1 : ℕ) * a (n + 1) +
      12 * (1 - 2 * (n : ZMod (3 ^ k))) * a n = 0 := by
  dsimp only
  have h := congrArg (fun x : LaurentPolynomial (ZMod (3 ^ k)) => x.coeff ((n : ℤ) + 1))
    (stage_euler k)
  rw [euler_q, q_expansion] at h
  rw [show (2 : LaurentPolynomial (ZMod (3 ^ k))) = single 0 2 from by
    simpa only [Nat.cast_ofNat] using (laurent_natCast (R := ZMod (3 ^ k)) 2)] at h
  simp only [sub_mul, coeff_sub, Finsupp.sub_apply, coeff_single_mul_laurent, coeff_euler,
    sub_zero] at h
  rw [show (n : ℤ) + 1 - 1 = n by omega,
    show (n : ℤ) + 1 - (-1) = ((n + 2 : ℕ) : ℤ) by omega,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega] at h
  push_cast at h ⊢
  linear_combination h

end MO235248

namespace MO235248

-- A compatible family of finite series determines an ordinary power series
-- by lifting each coefficient to the p-adic integers.
noncomputable def compatRing : Subring (TateStages 3 ℕ) where
  carrier := {x | IsCompatible x}
  zero_mem' := fun _ => map_zero _
  one_mem' := fun _ => map_one _
  add_mem' := fun hx hy k => by
    change mapRingHom ℕ _ (_ + _) = _ + _
    rw [map_add, hx k, hy k]
  mul_mem' := fun hx hy k => by
    change mapRingHom ℕ _ (_ * _) = _ * _
    rw [map_mul, hx k, hy k]
  neg_mem' := fun hx k => by
    change mapRingHom ℕ _ (-_) = -_
    rw [map_neg, hx k]

noncomputable def compatEval (k : ℕ) : compatRing →+* AddMonoidAlgebra (ZMod (3 ^ k)) ℕ :=
  (Pi.evalRingHom _ k).comp compatRing.subtype

noncomputable def compatibleReduction : AddMonoidAlgebra ℤ_[3] ℕ →+* compatRing :=
  (reduce 3 ℕ).codRestrict compatRing (by
    intro x k
    ext n
    change (mapRingHom ℕ _ (mapRingHom ℕ (PadicInt.toZModPow (k + 1)) x)).coeff n =
      (mapRingHom ℕ (PadicInt.toZModPow k) x).coeff n
    simp only [coeff_mapRingHom]
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow k (k + 1) (Nat.le_succ k)) (x.coeff n))

lemma all_cast {z : (k : ℕ) → ZMod (3 ^ k)}
    (hz : ∀ k, ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) _ (z (k + 1)) = z k)
    (i j : ℕ) (h : i ≤ j) :
    ZMod.castHom (Nat.pow_dvd_pow 3 h) _ (z j) = z i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [← hz j] at ih
    simpa only [← RingHom.comp_apply, ZMod.castHom_comp] using ih

noncomputable def padicLift (z : (k : ℕ) → ZMod (3 ^ k))
    (hz : ∀ k, ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) _ (z (k + 1)) = z k) :
    ℤ_[3] :=
  let g (k : ℕ) := Polynomial.eval₂RingHom (Int.castRingHom _) (z k)
  PadicInt.lift (f := g) (fun i j h => by
    apply Polynomial.ringHom_ext
    · intro a
      simp [g]
    · simpa [g] using all_cast hz i j h) Polynomial.X

lemma padicLift_reduce (z : (k : ℕ) → ZMod (3 ^ k))
    (hz : ∀ k, ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) _ (z (k + 1)) = z k)
    (k : ℕ) : PadicInt.toZModPow k (padicLift z hz) = z k := by
  unfold padicLift
  rw [← RingHom.comp_apply, PadicInt.lift_spec]
  simp

noncomputable def stagedSeries {R : Type*} [CommRing R] :
    AddMonoidAlgebra R ℕ →+* PowerSeries R :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.toFinsuppIso R).symm.toRingHom

lemma stagedSeries_coeff {R : Type*} [CommRing R]
    (x : AddMonoidAlgebra R ℕ) (n : ℕ) :
    PowerSeries.coeff n (stagedSeries x) = x.coeff n := by
  obtain ⟨P, rfl⟩ := (Polynomial.toFinsuppIso R).surjective x
  change PowerSeries.coeff n (((Polynomial.toFinsuppIso R).symm
    ((Polynomial.toFinsuppIso R) P)) : PowerSeries R) = _
  rw [RingEquiv.symm_apply_apply, Polynomial.coeff_coe]
  rfl

lemma compatCoeff (x : compatRing) (n k : ℕ) :
    ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) _ ((x.val (k + 1)).coeff n) =
      (x.val k).coeff n := by
  have h := congrArg (fun y : AddMonoidAlgebra (ZMod (3 ^ k)) ℕ => y.coeff n) (x.prop k)
  simpa only [coeff_mapRingHom] using h

noncomputable def asSeries (x : compatRing) : PowerSeries ℤ_[3] :=
  PowerSeries.mk (fun n => padicLift (fun k => (x.val k).coeff n) (compatCoeff x n))

lemma asSeries_stage (x : compatRing) (k : ℕ) :
    PowerSeries.map (PadicInt.toZModPow k) (asSeries x) = stagedSeries (compatEval k x) := by
  ext n
  simp only [PowerSeries.coeff_map, asSeries, PowerSeries.coeff_mk, padicLift_reduce,
    stagedSeries_coeff]
  rfl

lemma series_ext_padic {x y : PowerSeries ℤ_[3]}
    (h : ∀ k, PowerSeries.map (PadicInt.toZModPow k) x =
      PowerSeries.map (PadicInt.toZModPow k) y) : x = y := by
  ext n
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) (h k)

noncomputable def seriesHom : compatRing →+* PowerSeries ℤ_[3] where
  toFun := asSeries
  map_zero' := by
    apply series_ext_padic
    intro k
    simp only [asSeries_stage, map_zero]
  map_one' := by
    apply series_ext_padic
    intro k
    simp only [asSeries_stage, map_one]
  map_add' x y := by
    apply series_ext_padic
    intro k
    simp only [asSeries_stage, map_add]
  map_mul' x y := by
    apply series_ext_padic
    intro k
    simp only [asSeries_stage, map_mul]

lemma seriesHom_reduction (x : AddMonoidAlgebra ℤ_[3] ℕ) :
    seriesHom (compatibleReduction x) = stagedSeries x := by
  apply series_ext_padic
  intro k
  change PowerSeries.map (PadicInt.toZModPow k) (asSeries (compatibleReduction x)) = _
  rw [asSeries_stage]
  ext n
  simp only [stagedSeries_coeff, PowerSeries.coeff_map]
  exact coeff_mapRingHom _ x n

abbrev K := AlgebraicClosure ℚ_[3]

noncomputable def iK : ℤ_[3] →+* K :=
  (algebraMap ℚ_[3] K).comp (algebraMap ℤ_[3] ℚ_[3])

noncomputable def seriesK : compatRing →+* PowerSeries K :=
  (PowerSeries.map iK).comp seriesHom

noncomputable def polyK : AddMonoidAlgebra ℤ_[3] ℕ →+* Polynomial K :=
  (Polynomial.mapRingHom iK).comp (Polynomial.toFinsuppIso ℤ_[3]).symm.toRingHom

lemma seriesK_reduction (x : AddMonoidAlgebra ℤ_[3] ℕ) :
    seriesK (compatibleReduction x) = (polyK x : PowerSeries K) := by
  change PowerSeries.map iK (seriesHom (compatibleReduction x)) = _
  rw [seriesHom_reduction]
  ext n
  simp only [PowerSeries.coeff_map, stagedSeries_coeff, Polynomial.coeff_coe]
  change iK (x.coeff n) = ((Polynomial.toFinsuppIso ℤ_[3]).symm x |>.map iK).coeff n
  rw [Polynomial.coeff_map]
  rfl

lemma integral_seriesK (x : compatRing)
    (hx : letI : Algebra (AddMonoidAlgebra ℤ_[3] ℕ) (TateStages 3 ℕ) :=
      (reduce 3 ℕ).toAlgebra
      IsIntegral (AddMonoidAlgebra ℤ_[3] ℕ) x.val) :
    letI : Algebra (Polynomial K) (PowerSeries K) := Polynomial.coeToPowerSeries.ringHom.toAlgebra
    IsIntegral (Polynomial K) (seriesK x) := by
  letI : Algebra (Polynomial K) (PowerSeries K) := Polynomial.coeToPowerSeries.ringHom.toAlgebra
  letI : Algebra (AddMonoidAlgebra ℤ_[3] ℕ) compatRing := compatibleReduction.toAlgebra
  have hx' : IsIntegral (AddMonoidAlgebra ℤ_[3] ℕ) x := by
    obtain ⟨P, hP, h⟩ := hx
    refine ⟨P, hP, Subtype.ext ?_⟩
    change compatRing.subtype (P.eval₂ compatibleReduction x) = 0
    rw [Polynomial.hom_eval₂]
    exact h
  obtain ⟨P, hP, h⟩ := hx'
  refine ⟨P.map polyK, hP.map _, ?_⟩
  change (P.map polyK).eval₂ Polynomial.coeToPowerSeries.ringHom (seriesK x) = 0
  rw [Polynomial.eval₂_map]
  have he : Polynomial.coeToPowerSeries.ringHom.comp polyK = seriesK.comp compatibleReduction :=
    RingHom.ext fun x => (seriesK_reduction x).symm
  change P.eval₂ compatibleReduction x = 0 at h
  rw [he, ← Polynomial.hom_eval₂, h, map_zero]

lemma algebraic_positive (h : InHenselization (positivePart f)) :
    letI : Algebra (Polynomial K) (PowerSeries K) := Polynomial.coeToPowerSeries.ringHom.toAlgebra
    IsAlgebraic (Polynomial K) (seriesK ⟨positivePart f, h.1⟩) := by
  letI : Algebra (Polynomial K) (PowerSeries K) := Polynomial.coeToPowerSeries.ringHom.toAlgebra
  obtain ⟨hc, b, s, hb, hs, hib, his, hs1, he⟩ := h
  have hs' : seriesK ⟨s, hs⟩ ≠ 0 := by
    intro hz
    have hi : Function.Injective iK :=
      (algebraMap ℚ_[3] K).injective.comp (show Function.Injective
        (fun x : ℤ_[3] => (x : ℚ_[3])) from Subtype.val_injective)
    have hz' : asSeries ⟨s, hs⟩ = 0 :=
      PowerSeries.map_injective iK hi (hz.trans (map_zero _).symm)
    have h1 := asSeries_stage ⟨s, hs⟩ 1
    rw [hz', map_zero] at h1
    change 0 = stagedSeries (s 1) at h1
    rw [hs1, map_one] at h1
    have hn : (0 : ZMod 3) ≠ 1 := by decide
    apply hn
    simpa only [map_zero, PowerSeries.coeff_one, if_true] using
      congrArg (PowerSeries.coeff 0) h1
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hs')
    (integral_seriesK ⟨s, hs⟩ his).isAlgebraic
  rw [← map_mul]
  rw [show (⟨s, hs⟩ : compatRing) * ⟨positivePart f, hc⟩ = ⟨b, hb⟩ from Subtype.ext he]
  exact (integral_seriesK ⟨b, hb⟩ hib).isAlgebraic

end MO235248

namespace MO235248

section Differential

open Polynomial

variable {F : Type*} [Field F] [CharZero F]

noncomputable def polyCoeffDerivative (P : Polynomial (Polynomial F)) :
    Polynomial (Polynomial F) :=
  (Polynomial.toFinsuppIso _).symm
    (AddMonoidAlgebra.ofCoeff (Finsupp.mapRange Polynomial.derivative (map_zero _) P.toFinsupp.coeff))

@[simp] lemma polyCoeffDerivative_coeff (P : Polynomial (Polynomial F)) (n : ℕ) :
    (polyCoeffDerivative P).coeff n = Polynomial.derivative (P.coeff n) := rfl

lemma polyCoeffDerivative_add (P Q : Polynomial (Polynomial F)) :
    polyCoeffDerivative (P + Q) = polyCoeffDerivative P + polyCoeffDerivative Q := by
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_add, polyCoeffDerivative_coeff, map_add]

lemma polyCoeffDerivative_monomial (n : ℕ) (a : Polynomial F) :
    polyCoeffDerivative (monomial n a) = monomial n (Polynomial.derivative a) := by
  apply Polynomial.ext
  intro i
  by_cases h : n = i <;> simp [coeff_monomial, h]

lemma eval_differential (g : PowerSeries F) (P : Polynomial (Polynomial F)) :
    PowerSeries.derivative F (P.eval₂ Polynomial.coeToPowerSeries.ringHom g) =
      (polyCoeffDerivative P).eval₂ Polynomial.coeToPowerSeries.ringHom g +
      P.derivative.eval₂ Polynomial.coeToPowerSeries.ringHom g * PowerSeries.derivative F g := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [eval₂_add, map_add, polyCoeffDerivative_add, hp, hq, add_mul]
    abel
  | monomial n a =>
    simp only [eval₂_monomial, polyCoeffDerivative_monomial, derivative_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_mul, map_natCast, Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.derivative_coe]
    push_cast
    ring

noncomputable def differentialPoly (A B R : Polynomial F) (P : Polynomial (Polynomial F)) :
    Polynomial (Polynomial F) :=
  C A * polyCoeffDerivative P + (C R + C B * X) * P.derivative

lemma differentialPoly_coeff (A B R : Polynomial F) (P : Polynomial (Polynomial F)) (n : ℕ) :
    (differentialPoly A B R P).coeff n =
      A * (P.coeff n).derivative + R * (P.coeff (n + 1) * (n + 1 : ℕ)) +
        B * (P.coeff n * (n : ℕ)) := by
  have hx : (X * P.derivative).coeff n = P.coeff n * (n : ℕ) := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  simp only [differentialPoly, add_mul, mul_assoc, Polynomial.coeff_add, coeff_C_mul,
    polyCoeffDerivative_coeff, coeff_derivative, hx]
  push_cast
  ring

-- Differentiate a relation of least degree and compare the two highest coefficients.
-- Their ratio yields a rational particular solution with numerator U and denominator V.
lemma rational_solution_of_algebraic
    (g : PowerSeries F) (A B R : Polynomial F)
    (halg : ∃ P : Polynomial (Polynomial F), P ≠ 0 ∧
      P.eval₂ Polynomial.coeToPowerSeries.ringHom g = 0)
    (hg : (A : PowerSeries F) * PowerSeries.derivative F g =
      (B : PowerSeries F) * g + (R : PowerSeries F)) :
    ∃ U V : Polynomial F, V ≠ 0 ∧
      A * (U.derivative * V - U * V.derivative) = B * U * V + R * V ^ 2 := by
  classical
  have hex : ∃ d : ℕ, ∃ P : Polynomial (Polynomial F),
      P ≠ 0 ∧ P.natDegree = d ∧ P.eval₂ Polynomial.coeToPowerSeries.ringHom g = 0 := by
    obtain ⟨P, hp, he⟩ := halg
    exact ⟨P.natDegree, P, hp, rfl, he⟩
  let d := Nat.find hex
  obtain ⟨P, hp, hd, he⟩ := Nat.find_spec hex
  change P.natDegree = d at hd
  have hdpos : 0 < d := by
    by_contra! h
    have hc := eq_C_of_natDegree_eq_zero (hd.trans (Nat.eq_zero_of_le_zero h))
    rw [hc, eval₂_C] at he
    have hzero : P.coeff 0 = 0 := by
      apply Polynomial.ext
      intro n
      simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero, map_zero] using congrArg (PowerSeries.coeff n) he
    exact hp (by rw [hc, hzero, C_0])
  let T := differentialPoly A B R P
  have hte : T.eval₂ Polynomial.coeToPowerSeries.ringHom g = 0 := by
    have hD := eval_differential g P
    rw [he, map_zero] at hD
    simp only [T, differentialPoly, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
    change (A : PowerSeries F) * _ + ((R : PowerSeries F) + (B : PowerSeries F) * g) * _ = 0
    rw [add_comm (R : PowerSeries F), ← hg]
    linear_combination -(A : PowerSeries F) * hD
  have hdegT (n : ℕ) (hn : d < n) : T.coeff n = 0 := by
    rw [differentialPoly_coeff, coeff_eq_zero_of_natDegree_lt (hd ▸ hn),
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < n + 1 by omega)]
    simp
  let V := P.coeff d
  let W := T.coeff d
  let H := C V * T - C W * P
  have hH (n : ℕ) : H.coeff n = V * T.coeff n - W * P.coeff n := by
    simp only [H, Polynomial.coeff_sub, coeff_C_mul]
  have hHz (n : ℕ) (hn : d ≤ n) : H.coeff n = 0 := by
    rw [hH]
    rcases hn.eq_or_lt with rfl | hn
    · exact sub_eq_zero.mpr (mul_comm _ _)
    · rw [hdegT _ hn, coeff_eq_zero_of_natDegree_lt (hd ▸ hn)]
      simp
  have hH0 : H = 0 := by
    by_contra hn
    have hlt : H.natDegree < d := by
      by_contra! hge
      exact (leadingCoeff_ne_zero.mpr hn) ((coeff_natDegree (p := H)).symm.trans (hHz _ hge))
    have hHe : H.eval₂ Polynomial.coeToPowerSeries.ringHom g = 0 := by
      simp only [H, eval₂_sub, eval₂_mul, he, hte, mul_zero, sub_zero]
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨H, hn, rfl, hHe⟩)) hlt
  let j := d - 1
  have hj : j + 1 = d := by dsimp [j]; omega
  have h := hH j
  rw [hH0, Polynomial.coeff_zero, differentialPoly_coeff, hj] at h
  have hW : W = A * V.derivative + B * (V * (d : ℕ)) := by
    dsimp only [W]
    rw [differentialPoly_coeff, coeff_eq_zero_of_natDegree_lt (show P.natDegree < d + 1 by omega)]
    simp [V]
  rw [hW] at h
  change 0 = V * (A * (P.coeff j).derivative + R * (V * (d : ℕ)) +
    B * (P.coeff j * (j : ℕ))) - (A * V.derivative + B * (V * (d : ℕ))) * P.coeff j at h
  have hj' : (d : Polynomial F) = (j : Polynomial F) + 1 := by exact_mod_cast hj.symm
  have hV : V ≠ 0 := by
    dsimp [V]
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  refine ⟨-P.coeff j, (d : Polynomial F) * V,
    mul_ne_zero (Nat.cast_ne_zero.mpr hdpos.ne') hV, ?_⟩
  have hD : Polynomial.derivative ((d : Polynomial F) * V) =
      (d : Polynomial F) * V.derivative := by simp [derivative_mul]
  rw [map_neg, hD]
  linear_combination (norm := (rw [hj']; ring)) (d : Polynomial F) * h

end Differential

end MO235248

namespace MO235248

section Rational

open Polynomial

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

noncomputable def odeA : Polynomial F :=
  C 2 * X * (X - C 12) * (1 - C 12 * X)

noncomputable def odeB : Polynomial F :=
  C 12 - C 12 * X ^ 2

lemma odeA_expansion : (odeA : Polynomial F) =
    -(C 24 * X ^ 3) + C 290 * X ^ 2 - C 24 * X := by
  unfold odeA
  norm_num [map_ofNat] <;> ring

lemma ode_no_residue (a : F) (m : ℕ) (ha : (odeA : Polynomial F).eval a = 0) :
    -(m : F) * (odeA : Polynomial F).derivative.eval a ≠ (odeB : Polynomial F).eval a := by
  intro h
  have ha' : 2 * a * (a - 12) * (1 - 12 * a) = 0 := by
    simpa [odeA] using ha
  have hcases : a = 0 ∨ a = 12 ∨ a = (12 : F)⁻¹ := by
    rcases mul_eq_zero.mp ha' with h0 | h1
    · rcases mul_eq_zero.mp h0 with h2 | h3
      · exact Or.inl ((mul_eq_zero.mp h2).resolve_left (by norm_num))
      · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · right; right
      have h12 : (12 : F) ≠ 0 := by norm_num
      calc
        a = (12 : F)⁻¹ * (12 * a) := by rw [← mul_assoc, inv_mul_cancel₀ h12, one_mul]
        _ = _ := by rw [← sub_eq_zero.mp h1, mul_one]
  have he : -(m : F) * (-24 * (3 * a ^ 2) + 290 * (2 * a) - 24) =
    12 - 12 * a ^ 2 := by
    simpa [odeA_expansion, odeB, derivative_mul, derivative_pow] using h
  rcases hcases with rfl | rfl | rfl
  · have hh : (2 : F) * m = 1 := by
      norm_num at he
      linear_combination he / 12
    exact (by omega : 2 * m ≠ 1) (by exact_mod_cast hh)
  · have hh : (2 : F) * m + 1 = 0 := by
      norm_num at he
      linear_combination he / 1716
    exact (by omega : 2 * m + 1 ≠ 0) (by exact_mod_cast hh)
  · have hh : (2 : F) * m + 1 = 0 := by
      norm_num at he
      linear_combination -he * (12 / 143 : F)
    exact (by omega : 2 * m + 1 ≠ 0) (by exact_mod_cast hh)

-- A pole at a would force -m A'(a) = B(a) for its positive order m.
-- Once the denominator is constant, the leading term rules out a solution.
lemma ode_no_rational (R : Polynomial F) (hR : R ≠ 0) (hdeg : R.natDegree ≤ 1) :
    ¬ ∃ U V : Polynomial F, V ≠ 0 ∧
      odeA * (U.derivative * V - U * V.derivative) = odeB * U * V + R * V ^ 2 := by
  classical
  intro hex
  have hex' : ∃ d : ℕ, ∃ U V : Polynomial F, V ≠ 0 ∧ V.natDegree = d ∧
      odeA * (U.derivative * V - U * V.derivative) = odeB * U * V + R * V ^ 2 := by
    obtain ⟨U, V, hv, h⟩ := hex
    exact ⟨V.natDegree, U, V, hv, rfl, h⟩
  let d := Nat.find hex'
  obtain ⟨U, V, hv, hd, he⟩ := Nat.find_spec hex'
  change V.natDegree = d at hd
  have hV : V.natDegree = 0 := by
    by_contra hvdeg
    have hvdeg' : V.degree ≠ 0 := fun h => hvdeg
      (natDegree_eq_zero_iff_degree_le_zero.mpr h.le)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root V hvdeg'
    let L : Polynomial F := X - C a
    have hl : L ≠ 0 := X_sub_C_ne_zero a
    have hlD : L.derivative = 1 := derivative_X_sub_C a
    have hlE : L.eval a = 0 := by simp [L]
    have hu : U.eval a ≠ 0 := by
      intro hu
      obtain ⟨u, hU⟩ := dvd_iff_isRoot.mpr (show U.IsRoot a from hu)
      obtain ⟨v, hV⟩ := dvd_iff_isRoot.mpr ha
      change U = L * u at hU
      change V = L * v at hV
      have hv' : v ≠ 0 := right_ne_zero_of_mul (hV ▸ hv)
      have hd' : v.natDegree < d := by
        rw [← hd, hV, natDegree_mul hl hv', show L.natDegree = 1 from natDegree_X_sub_C a]
        omega
      have h' : odeA * (u.derivative * v - u * v.derivative) =
          odeB * u * v + R * v ^ 2 := by
        rw [hU, hV, derivative_mul, derivative_mul] at he
        apply mul_left_cancel₀ (pow_ne_zero 2 hl)
        linear_combination he
      exact (Nat.not_lt_of_ge (Nat.find_min' hex' ⟨u, v, hv', rfl, h'⟩)) hd'
    let m := V.rootMultiplicity a
    have hm : 0 < m := (rootMultiplicity_pos hv).mpr ha
    obtain ⟨w, hw⟩ := pow_rootMultiplicity_dvd V a
    change V = L ^ m * w at hw
    have hwE : w.eval a ≠ 0 := by
      intro hw0
      obtain ⟨w', hw'⟩ := dvd_iff_isRoot.mpr (show w.IsRoot a from hw0)
      change w = L * w' at hw'
      have hdiv : L ^ (m + 1) ∣ V := ⟨w', by rw [hw, hw', pow_succ, mul_assoc]⟩
      exact (rootMultiplicity_le_iff hv a m).mp (le_refl m) hdiv
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hVf : V = L ^ (k + 1) * w := by rwa [hk] at hw
    rw [hVf, derivative_mul, derivative_pow, hlD, Nat.add_sub_cancel] at he
    have hred : odeA * (L * (U.derivative * w - U * w.derivative) - U * C (↑(k + 1) : F) * w) =
        L * (odeB * U * w + R * L ^ (k + 1) * w ^ 2) := by
      apply mul_left_cancel₀ (pow_ne_zero k hl)
      rw [pow_succ] at he ⊢
      linear_combination he
    have hev := congrArg (eval a) hred
    simp only [eval_mul, eval_sub, eval_add, eval_C, hlE, zero_mul, zero_sub] at hev
    have hne : (↑(k + 1) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have haz : (odeA : Polynomial F).eval a = 0 := by
      apply (mul_eq_zero.mp hev).resolve_right
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hu hne) hwE)
    obtain ⟨z, hz⟩ := dvd_iff_isRoot.mpr (show (odeA : Polynomial F).IsRoot a from haz)
    change odeA = L * z at hz
    rw [hz] at hred
    have hz' := mul_left_cancel₀ hl (by simpa only [mul_assoc] using hred)
    have hze := congrArg (eval a) hz'
    have hzD : (odeA : Polynomial F).derivative.eval a = z.eval a := by
      rw [hz, derivative_mul, hlD]
      simp [hlE]
    simp only [eval_mul, eval_sub, eval_add, eval_C, eval_pow, hlE, zero_pow (Nat.succ_ne_zero k),
      zero_mul, mul_zero, zero_sub, add_zero] at hze
    apply ode_no_residue a (k + 1) haz
    rw [hzD]
    apply mul_right_cancel₀ (mul_ne_zero hu hwE)
    linear_combination hze
  have he' : odeA * U.derivative - odeB * U = R * V := by
    have hvD : V.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hV, derivative_C]
    rw [hvD] at he
    apply mul_right_cancel₀ hv
    linear_combination he
  have hu : U ≠ 0 := by
    intro hz
    rw [hz] at he'
    simp only [map_zero, mul_zero, sub_zero] at he'
    exact (mul_ne_zero hR hv) he'.symm
  let n := U.natDegree
  have hn : U.natDegree = n := rfl
  clear_value n
  have hc : U.coeff n ≠ 0 := by
    rw [← hn, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hu
  have hhigh (j : ℕ) (hj : n < j) : U.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (hn.symm ▸ hj)
  have hdRV : (R * V).natDegree ≤ 1 := by rw [natDegree_mul hR hv, hV, add_zero]; exact hdeg
  have hcoef := congrArg (fun P : Polynomial F => P.coeff (n + 2)) he'
  have hR0 : (R * V).coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hR0] at hcoef
  have hlead : (12 - 24 * (n : F)) * U.coeff n = 0 := by
    cases n with
    | zero =>
      simp only [odeA_expansion, odeB, sub_mul, add_mul, neg_mul, mul_assoc, Polynomial.coeff_sub,
        Polynomial.coeff_add, Polynomial.coeff_neg, coeff_C_mul] at hcoef
      have hD : U.derivative = 0 := by
        rw [eq_C_of_natDegree_eq_zero hn, derivative_C]
      simp only [hD, mul_zero, Polynomial.coeff_zero, coeff_X_pow_mul U 2 0,
        hhigh 2 (by omega), zero_mul, add_zero, sub_zero, neg_zero, zero_sub] at hcoef
      simpa using hcoef
    | succ n =>
      simp only [odeA_expansion, odeB, sub_mul, add_mul, neg_mul, mul_assoc, Polynomial.coeff_sub,
        Polynomial.coeff_add, Polynomial.coeff_neg, coeff_C_mul] at hcoef
      rw [coeff_X_pow_mul U.derivative 3 n, coeff_X_pow_mul U.derivative 2 (n + 1),
        coeff_X_pow_mul U 2 (n + 1), coeff_X_mul U.derivative (n + 2)] at hcoef
      simp only [coeff_derivative, hhigh _ (by omega : n + 1 < n + 1 + 1),
        hhigh _ (by omega : n + 1 < n + 1 + 2), mul_zero, zero_mul, add_zero,
        sub_zero, zero_sub] at hcoef
      push_cast at hcoef ⊢
      linear_combination hcoef
  have heq : (2 : F) * n = 1 := by
    have h := (mul_eq_zero.mp hlead).resolve_right hc
    linear_combination -h / 12
  exact (by omega : 2 * n ≠ 1) (by exact_mod_cast heq)

end Rational

end MO235248

namespace MO235248

open Polynomial

lemma positive_coeff_stage (h : IsCompatible (positivePart f)) (n k : ℕ) :
    PadicInt.toZModPow k (PowerSeries.coeff n (asSeries ⟨positivePart f, h⟩)) =
      (f k).coeff (n : ℤ) := by
  simp only [asSeries, PowerSeries.coeff_mk, padicLift_reduce]
  change (LaurentPolynomial.trunc (f k)).coeff n = _
  exact trunc_coeff _ _

lemma positive_recurrence (h : IsCompatible (positivePart f)) (n : ℕ) :
    let a := fun i => PowerSeries.coeff i (seriesK ⟨positivePart f, h⟩);
    -12 * ((2 : K) * (n + 2 : ℕ) + 1) * a (n + 2) +
      290 * (n + 1 : ℕ) * a (n + 1) + 12 * (1 - 2 * (n : K)) * a n = 0 := by
  let a := fun i => PowerSeries.coeff i (asSeries ⟨positivePart f, h⟩)
  have he : -12 * ((2 : ℤ_[3]) * (n + 2 : ℕ) + 1) * a (n + 2) +
      290 * (n + 1 : ℕ) * a (n + 1) + 12 * (1 - 2 * (n : ℤ_[3])) * a n = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    simp only [a, map_add, map_mul, map_sub, map_neg, map_zero, map_one, map_ofNat,
      map_natCast, positive_coeff_stage]
    exact stage_recurrence k n
  have hmap (x : compatRing) : seriesK x = PowerSeries.map iK (asSeries x) := rfl
  simp only [hmap, PowerSeries.coeff_map]
  simpa only [a, map_add, map_mul, map_sub, map_neg, map_zero, map_one, map_ofNat, map_natCast]
    using congrArg iK he

lemma positive_constant (h : IsCompatible (positivePart f)) :
    PowerSeries.coeff 0 (seriesK ⟨positivePart f, h⟩) ≠ 0 := by
  intro hz
  change PowerSeries.coeff 0 (PowerSeries.map iK (asSeries ⟨positivePart f, h⟩)) = 0 at hz
  rw [PowerSeries.coeff_map] at hz
  have hi : Function.Injective iK :=
    (algebraMap ℚ_[3] K).injective.comp (show Function.Injective
      (fun x : ℤ_[3] => (x : ℚ_[3])) from Subtype.val_injective)
  have hz' := hi (hz.trans (map_zero iK).symm)
  have he := positive_coeff_stage h 0 1
  rw [hz', map_zero, f_mod] at he
  have hn : (0 : ZMod 3) ≠ 1 := by decide
  apply hn
  rw [show (1 : LaurentPolynomial (ZMod (3 ^ 1))) = single 0 1 from by
    simpa only [Nat.cast_one] using (laurent_natCast (R := ZMod (3 ^ 1)) 1)] at he
  change (0 : ZMod (3 ^ 1)) = (single 0 1 : LaurentPolynomial (ZMod (3 ^ 1))).coeff 0 at he
  simpa only [coeff_single, Finsupp.single_eq_same] using he

-- Truncation leaves the differential equation intact in degrees at least two.
lemma positive_ode (h : IsCompatible (positivePart f)) :
    let g := seriesK ⟨positivePart f, h⟩;
    ∃ R : Polynomial K, R ≠ 0 ∧ R.natDegree ≤ 1 ∧
      (odeA : Polynomial K).toPowerSeries * PowerSeries.derivative K g =
        (odeB : Polynomial K).toPowerSeries * g + R.toPowerSeries := by
  let g := seriesK ⟨positivePart f, h⟩
  let L := (odeA : Polynomial K).toPowerSeries * PowerSeries.derivative K g -
    (odeB : Polynomial K).toPowerSeries * g
  let R : Polynomial K := C (PowerSeries.coeff 0 L) + C (PowerSeries.coeff 1 L) * X
  have hhigh (n : ℕ) : PowerSeries.coeff (n + 2) L = 0 := by
    let D := PowerSeries.derivative K g
    have h3 : PowerSeries.coeff (n + 2) (PowerSeries.X ^ 3 * D) =
        (n : K) * PowerSeries.coeff n g := by
      cases n with
      | zero => simp [PowerSeries.coeff_X_pow_mul']
      | succ n =>
        rw [show n + 1 + 2 = n + 3 by omega, PowerSeries.coeff_X_pow_mul]
        dsimp only [D]
        rw [PowerSeries.coeff_derivative]
        push_cast
        ring
    have h1 : PowerSeries.coeff (n + 2) (PowerSeries.X * D) =
        PowerSeries.coeff (n + 1) D := by
      simpa only [pow_one] using (PowerSeries.coeff_X_pow_mul D 1 (n + 1))
    have hg := positive_recurrence h n
    change PowerSeries.coeff (n + 2)
      ((odeA : Polynomial K).toPowerSeries * D - (odeB : Polynomial K).toPowerSeries * g) = 0
    simp only [odeA_expansion, odeB, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_neg,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, sub_mul, add_mul,
      neg_mul, mul_assoc, map_add, map_sub, map_neg, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul D 2 n, PowerSeries.coeff_X_pow_mul g 2 n, h1, h3]
    dsimp only [D]
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    change -12 * ((2 : K) * (n + 2 : ℕ) + 1) * PowerSeries.coeff (n + 2) g +
      290 * (n + 1 : ℕ) * PowerSeries.coeff (n + 1) g +
      12 * (1 - 2 * (n : K)) * PowerSeries.coeff n g = 0 at hg
    push_cast at hg ⊢
    linear_combination hg
  have hL : L = (R : PowerSeries K) := by
    ext n
    rw [Polynomial.coeff_coe]
    cases n with
    | zero => simp [R]
    | succ n =>
      cases n with
      | zero => simp [R, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      | succ n =>
        rw [hhigh n]
        simp [R, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  have hL0 : PowerSeries.coeff 0 L = -12 * PowerSeries.coeff 0 g := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [L, odeA, odeB]
  have hr : R ≠ 0 := by
    intro hz
    rw [hz, Polynomial.coe_zero] at hL
    have he := congrArg (PowerSeries.coeff 0) hL
    rw [hL0, map_zero] at he
    exact (mul_ne_zero (by norm_num) (positive_constant h)) he
  refine ⟨R, hr, ?_, ?_⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp [R, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      show n ≠ 0 by omega, show n ≠ 1 by omega, show 1 ≠ n by omega]
  · exact (sub_eq_iff_eq_add.mp hL).trans (add_comm _ _)

end MO235248

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235248.main) := by
  intro h
  have hf := h 3 MO235248.f MO235248.f_integral
  have ha := MO235248.algebraic_positive hf
  obtain ⟨R, hR, hdeg, hode⟩ := MO235248.positive_ode hf.1
  exact MO235248.ode_no_rational R hR hdeg
    (MO235248.rational_solution_of_algebraic _ _ _ _ ha hode)
