module

public import OriginalClaim

@[expose] public section

namespace OMA.Mo81205
variable {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
variable (e : ℝ →+*o H)

theorem embedding_strict : StrictMono e := by
  intro a b hab
  exact lt_of_le_of_ne (e.monotone' hab.le) (fun h => hab.ne (e.toRingHom.injective h))

def RealNear (x : H) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → |x - e r| < e ε

def realFinite : Subring H where
  carrier := {x | ∃ C : ℝ, |x| ≤ e C}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨A + B, (abs_add_le a b).trans (by simpa only [map_add] using add_le_add hA hB)⟩
  neg_mem' := by
    rintro a ⟨A, hA⟩
    exact ⟨A, by simpa only [abs_neg] using hA⟩
  mul_mem' := by
    rintro a b ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨A * B, by
      rw [abs_mul, map_mul]
      exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)⟩

theorem realNear_self (r : ℝ) : RealNear e (e r) r := by
  intro ε hε
  simpa using (embedding_strict e) hε

theorem realNear_unique {x : H} {r s : ℝ} (hr : RealNear e x r)
    (hs : RealNear e x s) : r = s := by
  have oneSide : ∀ {a b : ℝ}, RealNear e x a → RealNear e x b → a ≤ b := by
    intro a b ha hb
    by_contra! h
    let d := (a - b) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    have he : e d + e d = e a - e b := by
      rw [← map_add, ← map_sub]
      congr 1
      dsimp [d]
      ring
    have h₁ := (abs_lt.mp (ha d hd)).1
    have h₂ := (abs_lt.mp (hb d hd)).2
    linarith
  exact le_antisymm (oneSide hr hs) (oneSide hs hr)

theorem realNear_exists {x : H} (hx : x ∈ realFinite e) :
    ∃ r : ℝ, RealNear e x r := by
  obtain ⟨C, hC⟩ := hx
  let S : Set ℝ := {r | e r ≤ x}
  have hS : S.Nonempty := ⟨-C, by
    change e (-C) ≤ x
    rw [map_neg]
    exact (abs_le.mp hC).1⟩
  have hb : BddAbove S := ⟨C, fun r hr =>
    (embedding_strict e).le_iff_le.mp ((show e r ≤ x from hr).trans (abs_le.mp hC).2)⟩
  obtain ⟨r, hr⟩ := Real.exists_isLUB hS hb
  refine ⟨r, fun ε hε => abs_lt.mpr ⟨?_, ?_⟩⟩
  · have hnot : ¬ ∀ a ∈ S, a ≤ r - ε := by
      intro hall
      exact (not_le_of_gt (sub_lt_self _ hε)) (hr.2 hall)
    push Not at hnot
    obtain ⟨a, ha, hal⟩ := hnot
    have ht := (embedding_strict e) hal
    rw [map_sub] at ht
    have hax : e a ≤ x := ha
    linarith
  · have hnot : r + ε ∉ S := fun ha => (not_le_of_gt (lt_add_of_pos_right _ hε)) (hr.1 ha)
    have ht : x < e (r + ε) := lt_of_not_ge hnot
    rw [map_add] at ht
    linarith


theorem map_real_abs (r : ℝ) : |e r| = e |r| := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr, abs_of_nonneg]
    simpa using (embedding_strict e).monotone hr
  · rw [abs_of_neg (lt_of_not_ge hr), map_neg, abs_of_neg]
    simpa using (embedding_strict e) (lt_of_not_ge hr)

theorem realNear_add {x y : H} {r s : ℝ} (hx : RealNear e x r)
    (hy : RealNear e y s) : RealNear e (x + y) (r + s) := by
  intro ε hε
  have hd : 0 < ε / 2 := half_pos hε
  have heq : x + y - e (r + s) = (x - e r) + (y - e s) := by
    rw [map_add]
    ring
  calc
    |x + y - e (r + s)| ≤ |x - e r| + |y - e s| := by rw [heq]; exact abs_add_le _ _
    _ < e (ε / 2) + e (ε / 2) := add_lt_add (hx _ hd) (hy _ hd)
    _ = e ε := by rw [← map_add, add_halves]

theorem realNear_mul {x y : H} {r s : ℝ} (hx : RealNear e x r)
    (hy : RealNear e y s) (hyf : y ∈ realFinite e) :
    RealNear e (x * y) (r * s) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hyf
  have hC₀ : 0 ≤ C := by
    apply (embedding_strict e).le_iff_le.mp
    simpa using (abs_nonneg y).trans hC
  let M := C + |r| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := ε / M
  have hδ : 0 < δ := div_pos hε hM
  have hδe : 0 ≤ e δ := by simpa using (embedding_strict e).monotone hδ.le
  have hde : δ * C + |r| * δ < ε := calc
    _ = δ * (C + |r|) := by ring
    _ < δ * M := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ hM.ne'
  have heq : x * y - e (r * s) = (x - e r) * y + e r * (y - e s) := by
    rw [map_mul]
    ring
  calc
    |x * y - e (r * s)| ≤ |x - e r| * |y| + |e r| * |y - e s| := by
      rw [heq, ← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ e δ * e C + e |r| * e δ := by
      rw [map_real_abs]
      exact add_le_add (mul_le_mul (hx _ hδ).le hC (abs_nonneg _) hδe)
        (mul_le_mul_of_nonneg_left (hy _ hδ).le ((abs_nonneg _).trans_eq (map_real_abs e r)))
    _ = e (δ * C + |r| * δ) := by rw [map_add, map_mul, map_mul]
    _ < e ε := (embedding_strict e) hde

noncomputable def realSt (x : realFinite e) : ℝ :=
  Classical.choose (realNear_exists e x.property)

theorem realSt_near (x : realFinite e) : RealNear e x.val (realSt e x) :=
  Classical.choose_spec (realNear_exists e x.property)

noncomputable def realResidue : realFinite e →+* ℝ where
  toFun := realSt e
  map_zero' := realNear_unique e (realSt_near e 0) (by simpa using realNear_self e 0)
  map_one' := realNear_unique e (realSt_near e 1) (by simpa using realNear_self e 1)
  map_add' x y := realNear_unique e (realSt_near e (x + y))
    (realNear_add e (realSt_near e x) (realSt_near e y))
  map_mul' x y := realNear_unique e (realSt_near e (x * y))
    (realNear_mul e (realSt_near e x) (realSt_near e y) y.property)

theorem realNear_finite {x : H} {r : ℝ} (h : RealNear e x r) : x ∈ realFinite e := by
  refine ⟨|r| + 1, ?_⟩
  have h₁ := (h 1 zero_lt_one).le
  calc
    |x| = |(x - e r) + e r| := by rw [sub_add_cancel]
    _ ≤ |x - e r| + |e r| := abs_add_le _ _
    _ ≤ e 1 + e |r| := add_le_add h₁ (map_real_abs e r).le
    _ = e (|r| + 1) := by rw [map_add, add_comm]

theorem realResidue_eq {x : H} {r : ℝ} (h : RealNear e x r) :
    realResidue e ⟨x, realNear_finite e h⟩ = r :=
  realNear_unique e (realSt_near e _) h

end OMA.Mo81205

open OMA.S_mo_81205

namespace OMA.Mo81205

theorem finite_equations {n : ℕ} (S : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hS : ∀ q ∈ S, ∃ d : ℕ, q.IsHomogeneous d) :
    IsProjectiveZeroLocus
      {p : ProjectiveSpace ℂ n | ∀ q ∈ S, q.eval p.rep = 0} := by
  classical
  have hfg := IsNoetherian.noetherian
    (Ideal.span S : Submodule (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (n + 1)) ℂ))
  obtain ⟨T, hTS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  let k := Fintype.card T
  let u : Fin k ≃ T := (Fintype.equivFin T).symm
  refine ⟨k, fun j => (u j).val, fun j => hS _ (hTS (u j).property), ?_⟩
  intro p
  change (∀ q ∈ S, MvPolynomial.eval p.rep q = 0) ↔ _
  constructor
  · intro hp j
    exact hp _ (hTS (u j).property)
  · intro hp q hq
    have hker : Ideal.span (↑T : Set (MvPolynomial _ ℂ)) ≤ RingHom.ker (MvPolynomial.eval p.rep) := by
      apply Ideal.span_le.mpr
      intro q' hq'
      exact RingHom.mem_ker.mpr (by simpa using hp (u.symm ⟨q', hq'⟩))
    have hmem : q ∈ Ideal.span S := Ideal.subset_span hq
    rw [show Ideal.span S = Ideal.span (↑T : Set (MvPolynomial _ ℂ)) from hspan] at hmem
    exact RingHom.mem_ker.mp (hker hmem)

def reducedEquations {K B : Type*} [Field K] [CommRing B] {n : ℕ}
    (ι : B →+* K) (ρ : B →+* ℂ) (V : Set (ProjectiveSpace K n)) :
    Set (MvPolynomial (Fin (n + 1)) ℂ) :=
  {q | ∃ (f : MvPolynomial (Fin (n + 1)) B) (d : ℕ),
      f.IsHomogeneous d ∧ q = MvPolynomial.map ρ f ∧
        ∀ p ∈ V, (MvPolynomial.map ι f).eval p.rep = 0}

theorem reduced_equations_projective {K B : Type*} [Field K] [CommRing B] {n : ℕ}
    (ι : B →+* K) (ρ : B →+* ℂ) (V : Set (ProjectiveSpace K n)) :
    IsProjectiveZeroLocus
      {p : ProjectiveSpace ℂ n | ∀ q ∈ reducedEquations ι ρ V, q.eval p.rep = 0} :=
  finite_equations _ (by
    rintro q ⟨f, d, hf, rfl, _⟩
    exact ⟨d, hf.map ρ⟩)

end OMA.Mo81205

open OMA.S_mo_81205

namespace OMA.Mo81205

variable {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
variable (e : ℝ →+*o H)

abbrev finiteComplex := QuadraticAlgebra (realFinite e) (-1) 0

theorem imaginaryUnit_sq : imaginaryUnit H ^ 2 = -1 :=
  Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure H) (Nat.zero_lt_succ 1))

noncomputable def genericBase : realFinite e →+* AlgebraicClosure H :=
  (algebraMap H (AlgebraicClosure H)).comp (realFinite e).subtype

noncomputable def residueBase : realFinite e →+* ℂ :=
  Complex.ofRealHom.comp (realResidue e)

noncomputable def genericMap : finiteComplex e →+* AlgebraicClosure H := by
  letI : Algebra (realFinite e) (AlgebraicClosure H) := (genericBase e).toAlgebra
  refine (QuadraticAlgebra.lift ⟨imaginaryUnit H, ?_⟩).toRingHom
  simp [← pow_two, imaginaryUnit_sq, Algebra.smul_def]

noncomputable def residueMap : finiteComplex e →+* ℂ := by
  letI : Algebra (realFinite e) ℂ := (residueBase e).toAlgebra
  refine (QuadraticAlgebra.lift ⟨Complex.I, ?_⟩).toRingHom
  simp [← pow_two, Complex.I_sq, Algebra.smul_def]

theorem genericMap_apply (x : finiteComplex e) :
    genericMap e x = algebraMap H (AlgebraicClosure H) x.re.val +
      algebraMap H (AlgebraicClosure H) x.im.val * imaginaryUnit H := by
  simp only [genericMap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    QuadraticAlgebra.lift_apply_apply]
  rw [@Algebra.smul_def _ _ _ _ (genericBase e).toAlgebra,
    @Algebra.smul_def _ _ _ _ (genericBase e).toAlgebra, mul_one]
  rfl

theorem residueMap_apply (x : finiteComplex e) :
    residueMap e x = ↑(realResidue e x.re) + ↑(realResidue e x.im) * Complex.I := by
  letI : Algebra (realFinite e) ℂ := (residueBase e).toAlgebra
  simp only [residueMap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    QuadraticAlgebra.lift_apply_apply]
  change x.re • (1 : ℂ) + x.im • Complex.I = _
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl


theorem generic_coordinates_zero {a b : H}
    (h : algebraMap H (AlgebraicClosure H) a +
      algebraMap H (AlgebraicClosure H) b * imaginaryUnit H = 0) :
    a = 0 ∧ b = 0 := by
  let i := imaginaryUnit H
  let f := algebraMap H (AlgebraicClosure H)
  by_cases hb : b = 0
  · have ha : f a = 0 := by simpa [f, hb] using h
    exact ⟨f.injective (by simpa using ha), hb⟩
  · have hbn : f b ≠ 0 := fun hh => hb (f.injective (by simpa using hh))
    have hi : i = -f a / f b := by
      apply (eq_div_iff hbn).2
      change f a + f b * i = 0 at h
      linear_combination h
    have him : f (-a / b) = i := by
      rw [map_div₀, map_neg, hi]
    have hs : (-a / b) ^ 2 = -1 := f.injective (by
      rw [map_pow, him, map_neg, map_one]
      exact imaginaryUnit_sq)
    linarith [sq_nonneg (-a / b)]

theorem genericMap_injective : Function.Injective (genericMap e) := by
  intro x y hxy
  have h : genericMap e (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [genericMap_apply] at h
  obtain ⟨hr, hi⟩ := generic_coordinates_zero h
  apply sub_eq_zero.mp
  exact QuadraticAlgebra.ext (Subtype.ext hr) (Subtype.ext hi)

theorem near_iff_finiteComplex {z : ℂ} {w : AlgebraicClosure H} :
    InfinitesimallyClose e z w ↔
      ∃ x : finiteComplex e, genericMap e x = w ∧ residueMap e x = z := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    have ha : RealNear e a z.re := fun ε hε => (h ε hε).1
    have hb : RealNear e b z.im := fun ε hε => (h ε hε).2
    let x : finiteComplex e := ⟨⟨a, realNear_finite e ha⟩, ⟨b, realNear_finite e hb⟩⟩
    refine ⟨x, ?_, ?_⟩
    · simpa only [genericMap_apply] using hab.symm
    · rw [residueMap_apply]
      change (↑(realResidue e ⟨a, realNear_finite e ha⟩) : ℂ) +
        ↑(realResidue e ⟨b, realNear_finite e hb⟩) * Complex.I = z
      rw [realResidue_eq e ha, realResidue_eq e hb]
      apply Complex.ext <;> simp
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨x.re.val, x.im.val, genericMap_apply e x, ?_⟩
    intro ε hε
    rw [residueMap_apply]
    simpa [realResidue] using And.intro (realSt_near e x.re ε hε) (realSt_near e x.im ε hε)

end OMA.Mo81205

open OMA.S_mo_81205

namespace OMA.Mo81205

theorem hom_eval_smul {K : Type*} [Field K] {σ : Type*}
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d)
    (a : K) (z : σ → K) : f.eval (a • z) = a ^ d * f.eval z := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hf.degree_eq_sum_deg_support hs]
  ring

theorem hom_eval_mk_iff {K : Type*} [Field K] {σ : Type*}
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d)
    (z : σ → K) (hz : z ≠ 0) :
    f.eval (Projectivization.mk K z hz).rep = 0 ↔ f.eval z = 0 := by
  let p := Projectivization.mk K z hz
  change f.eval p.rep = 0 ↔ f.eval z = 0
  have hr := Projectivization.rep_nonzero p
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K p.rep z hr hz).1 (Projectivization.mk_rep p)
  change (↑a : K) • z = p.rep at ha
  rw [← ha, hom_eval_smul hf]
  simp [pow_ne_zero _ a.ne_zero]

theorem eval_map_coords {R S σ : Type*} [CommRing R] [CommRing S]
    (h : R →+* S) (x : σ → R) (f : MvPolynomial σ R) :
    (MvPolynomial.map h f).eval (fun i => h (x i)) = h (f.eval x) := by
  rw [MvPolynomial.eval_map]
  have hh := MvPolynomial.eval₂_comp_left h (RingHom.id R) x f
  have hEval : MvPolynomial.eval₂ (RingHom.id R) x f = f.eval x := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval₂_eq]
    rfl
  simpa only [RingHom.comp_id, Function.comp_def, hEval] using hh.symm

theorem shadow_in_reduced_zero_locus {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {n : ℕ} (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) :
    shadow e V ⊆ {p : ProjectiveSpace ℂ n |
      ∀ q ∈ reducedEquations (genericMap e) (residueMap e) V, q.eval p.rep = 0} := by
  classical
  intro p hp
  rcases hp with ⟨z, hz, rfl, w, hw, hwV, hclose⟩
  intro q hq
  rcases hq with ⟨f, d, hf, rfl, hvan⟩
  choose x hgen hres using fun i => (near_iff_finiteComplex e).1 (hclose i)
  have hw_eq : (fun i => genericMap e (x i)) = w := funext hgen
  have hz_eq : (fun i => residueMap e (x i)) = z := funext hres
  have hfw : (MvPolynomial.map (genericMap e) f).eval w = 0 :=
    (hom_eval_mk_iff (hf.map _) w hw).1 (hvan _ hwV)
  have hfx : f.eval x = 0 := (genericMap_injective e) (by
    rw [← eval_map_coords, hw_eq, hfw, map_zero])
  apply (hom_eval_mk_iff (hf.map _) z hz).2
  rw [← hz_eq, eval_map_coords, hfx, map_zero]

end OMA.Mo81205

namespace OMA.Mo81205

variable {H : Type*} [Field H] [IsRealClosed H]

theorem odd_extension_trivial {F : Type*} [Field F] [Algebra H F] [FiniteDimensional H F]
    (hodd : Odd (Module.finrank H F)) : Module.finrank H F = 1 := by
  have hsurj : Function.Surjective (algebraMap H F) := by
    intro x
    have hx : IsIntegral H x := Algebra.IsIntegral.isIntegral x
    have hdiv := minpoly.degree_dvd hx
    have hn : Odd (minpoly H x).natDegree := by
      rw [← Nat.not_even_iff_odd]
      intro heven
      have ht : 2 ∣ Module.finrank H F := (even_iff_two_dvd.mp heven).trans hdiv
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr ht)
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hn
    have hp : minpoly H x = Polynomial.X - Polynomial.C r := by
      have h := (minpoly.eq_iff_aeval_minpoly_eq_zero (A := H) (C := H) hx (c := r)).2
        (by simpa using hr)
      have hr' := minpoly.eq_X_sub_C H r
      simpa using h.trans (by simpa using hr')
    have hroot := minpoly.aeval H x
    rw [hp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    exact ⟨r, (sub_eq_zero.mp hroot).symm⟩
  let l := AlgEquiv.ofBijective (Algebra.ofId H F) ⟨(algebraMap H F).injective, hsurj⟩
  simpa using l.toLinearEquiv.finrank_eq.symm

theorem galois_finrank_two_pow {F : Type*} [Field F] [Algebra H F]
    [FiniteDimensional H F] [IsGalois H F] : ∃ n : ℕ, Module.finrank H F = 2 ^ n := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Gal(F/H) := Classical.choice inferInstance
  let E := IntermediateField.fixedField (P : Subgroup Gal(F/H))
  have hbase := Module.finrank_mul_finrank H E F
  rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank H F] at hbase
  have hidx := Subgroup.index_mul_card (P : Subgroup Gal(F/H))
  have hpos : 0 < Nat.card (P : Subgroup Gal(F/H)) := Nat.card_pos
  have hidx' : Module.finrank H E = (P : Subgroup Gal(F/H)).index :=
    Nat.eq_of_mul_eq_mul_right hpos (hbase.trans hidx.symm)
  have heOdd : Odd (Module.finrank H E) := by
    rw [hidx', ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact P.not_dvd_index
  have hE := odd_extension_trivial heOdd
  have hcard : Module.finrank H F = Nat.card (P : Subgroup Gal(F/H)) := by
    rw [← IsGalois.card_aut_eq_finrank H F, ← hbase, hE, one_mul]
  rw [hcard]
  exact IsPGroup.iff_card.mp P.isPGroup'

end OMA.Mo81205

namespace OMA.Mo81205

variable {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H] [IsRealClosed H]

theorem complex_square_coordinates (a b : H) :
    ∃ c d : H, c ^ 2 - d ^ 2 = a ∧ 2 * c * d = b := by
  obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.mp
    (by positivity : 0 ≤ a ^ 2 + b ^ 2)
  let r := |s|
  have hr₀ : 0 ≤ r := abs_nonneg _
  have hr : r ^ 2 = a ^ 2 + b ^ 2 := by
    dsimp [r]
    rw [sq_abs, pow_two]
    exact hs.symm
  have ha : |a| ≤ r := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < |a| + r by linarith)
    nlinarith [sq_abs a, sq_nonneg b]
  have hplus : 0 ≤ (r + a) / 2 := by
    have := (neg_abs_le a).trans' (neg_le_neg ha)
    linarith
  obtain ⟨c, hc⟩ := IsRealClosed.nonneg_iff_isSquare.mp hplus
  have hc' : c ^ 2 = (r + a) / 2 := by rw [pow_two, ← hc]
  by_cases h : c = 0
  · have hre : r = -a := by simp [h] at hc'; linarith
    have hb' : b ^ 2 = 0 := by rw [hre, neg_sq] at hr; linarith
    have hb : b = 0 := by
      rw [pow_two, mul_eq_zero] at hb'
      exact hb'.elim id id
    obtain ⟨d, hd⟩ := IsRealClosed.nonneg_iff_isSquare.mp
      (show 0 ≤ -a by rwa [← hre])
    refine ⟨0, d, ?_, by simp [hb]⟩
    rw [zero_pow (by decide : 2 ≠ 0), zero_sub, pow_two, ← hd, neg_neg]
  · have h2c : (2 : H) * c ≠ 0 := mul_ne_zero (by norm_num) h
    let d := b / (2 * c)
    have hd : 2 * c * d = b := mul_div_cancel₀ _ h2c
    have hdsq : d ^ 2 = (r - a) / 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 h2c)
      calc
        (2 * c) ^ 2 * d ^ 2 = b ^ 2 := by rw [← mul_pow, hd]
        _ = (r + a) * (r - a) := by nlinarith
        _ = (2 * c) ^ 2 * ((r - a) / 2) := by
          have hc₂ : 2 * c ^ 2 = r + a := by linarith
          rw [← hc₂]
          ring
    exact ⟨c, d, by rw [hc', hdsq]; ring, hd⟩

end OMA.Mo81205

namespace OMA.Mo81205

theorem degree_two_impossible {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (hsquare : ∀ a : F, IsSquare a) :
    Module.finrank F E ≠ 2 := by
  intro hdim
  have hsurj : Function.Surjective (algebraMap F E) := by
    intro x
    have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    let p := minpoly F x
    have hdvd : p.natDegree ∣ 2 := hdim ▸ minpoly.degree_dvd hx
    have hd : p.natDegree = 1 ∨ p.natDegree = 2 := by
      obtain ⟨n, hn, hval⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
        (show p.natDegree ∣ 2 ^ 1 from hdvd)
      interval_cases n <;> simp_all
    rcases hd with hd | hd
    · have h₁ : Module.finrank F ↥(IntermediateField.adjoin F {x}) = 1 := (IntermediateField.adjoin.finrank hx).trans hd
      exact IntermediateField.mem_bot.mp (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h₁)
    · let b := p.coeff 1
      let c := p.coeff 0
      have hpmonic : p.Monic := minpoly.monic hx
      have hlead : p.coeff 2 = 1 := by
        simpa only [← hd] using (show p.coeff p.natDegree = 1 from hpmonic)
      have hp : p = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
        ext i
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X]
        by_cases hi2 : i = 2
        · subst i
          simp [hlead]
        · by_cases hi1 : i = 1
          · subst i
            simp [b]
          · by_cases hi0 : i = 0
            · subst i
              simp [c]
            · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt
                (show p.natDegree < i by omega)
              simp [hi0, Ne.symm hi1, hi2, hz, Polynomial.coeff_C]
      have hpoly : x ^ 2 + algebraMap F E b * x + algebraMap F E c = 0 := by
        simpa [hp] using (show (Polynomial.aeval x) p = 0 from minpoly.aeval F x)
      obtain ⟨s, hs⟩ := hsquare (b ^ 2 - 4 * c)
      let k := algebraMap F E
      have hsq : (2 * x + k b) ^ 2 = (k s) ^ 2 := by
        rw [← map_pow, pow_two s, ← hs, map_sub, map_pow, map_mul, map_ofNat]
        linear_combination 4 * hpoly
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · refine ⟨(s - b) / 2, ?_⟩
        rw [map_div₀, map_sub, map_ofNat]
        have hne : (2 : E) ≠ 0 := by
          have ht : k (2 : F) ≠ 0 := (map_ne_zero k).2 (by norm_num)
          simpa only [map_ofNat] using ht
        apply (div_eq_iff hne).2
        linear_combination -h
      · refine ⟨(-s - b) / 2, ?_⟩
        rw [map_div₀, map_sub, map_neg, map_ofNat]
        have hne : (2 : E) ≠ 0 := by
          have ht : k (2 : F) ≠ 0 := (map_ne_zero k).2 (by norm_num)
          simpa only [map_ofNat] using ht
        apply (div_eq_iff hne).2
        linear_combination -h
  let l := AlgEquiv.ofBijective (Algebra.ofId F E) ⟨(algebraMap F E).injective, hsurj⟩
  have hd : Module.finrank F E = 1 := by simpa using l.toLinearEquiv.finrank_eq.symm
  omega

end OMA.Mo81205

open OMA.S_mo_81205

namespace OMA.Mo81205

theorem finite_galois_complex_coordinates {H F : Type*}
    [Field H] [LinearOrder H] [IsStrictOrderedRing H] [IsRealClosed H]
    [Field F] [CharZero F] [Algebra H F] [FiniteDimensional H F] [IsGalois H F]
    (i : F) (hi : i ^ 2 = -1) (x : F) :
    ∃ a b : H, x = algebraMap H F a + algebraMap H F b * i := by
  classical
  letI : Fact (∀ r : H, r ^ 2 ≠ (-1 : H) + 0 * r) := ⟨by
    intro r hr
    simp at hr
    linarith [sq_nonneg r]⟩
  let e : QuadraticAlgebra H (-1) 0 →ₐ[H] F :=
    QuadraticAlgebra.lift ⟨i, by simp [← pow_two, hi, Algebra.smul_def]⟩
  let L := e.fieldRange
  have hsq (a : L) : IsSquare a := by
    rcases a with ⟨a, ha⟩
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨c, d, hcd, hmul⟩ := complex_square_coordinates u.re u.im
    let s : QuadraticAlgebra H (-1) 0 := ⟨c, d⟩
    refine ⟨⟨e s, ⟨s, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change e u = e s * e s
    rw [← map_mul]
    congr 1
    apply QuadraticAlgebra.ext
    · simp [s]
      linear_combination -hcd
    · simp [s]
      linear_combination -hmul
  obtain ⟨m, hm⟩ := galois_finrank_two_pow (H := H) (F := F)
  have hdvd : Module.finrank L F ∣ Module.finrank H F :=
    ⟨Module.finrank H L, by rw [← Module.finrank_mul_finrank H L F, Nat.mul_comm]⟩
  obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (hm ▸ hdvd)
  have htop : L = ⊤ := by
    cases n with
    | zero =>
      apply IntermediateField.finrank_eq_one_iff_eq_top.mp
      simpa using hn
    | succ n =>
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hD : 2 ^ n ∣ Nat.card Gal(F/L) := by
        rw [IsGalois.card_aut_eq_finrank L F, hn, pow_succ]
        exact dvd_mul_right _ _
      obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime 2 hD
      let T := IntermediateField.fixedField S
      have hprod := Module.finrank_mul_finrank L T F
      rw [IntermediateField.finrank_fixedField_eq_card, hS, hn, pow_succ] at hprod
      have hdim : Module.finrank L T = 2 :=
        Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) _) (hprod.trans (Nat.mul_comm _ _))
      exact (degree_two_impossible hsq hdim).elim
  have hx : x ∈ L := by simp [htop]
  obtain ⟨u, hu⟩ := hx
  refine ⟨u.re, u.im, hu.symm.trans ?_⟩
  simp [e, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]

end OMA.Mo81205

open OMA.S_mo_81205

namespace OMA.Mo81205

theorem algebraic_closure_coordinates {H : Type*}
    [Field H] [LinearOrder H] [IsStrictOrderedRing H] [IsRealClosed H]
    (w : AlgebraicClosure H) :
    ∃ a b : H, w = algebraMap H (AlgebraicClosure H) a +
      algebraMap H (AlgebraicClosure H) b * imaginaryUnit H := by
  classical
  let K := AlgebraicClosure H
  letI : CharZero K := ⟨by
    intro m n h
    have hm : (algebraMap H K) (m : H) = (algebraMap H K) (n : H) := by simpa using h
    exact Nat.cast_injective ((algebraMap H K).injective hm)⟩
  let S : Set K := {w, imaginaryUnit H}
  let E := IntermediateField.adjoin H S
  letI : Finite S := ((Set.finite_singleton (imaginaryUnit H)).insert w).to_subtype
  letI : FiniteDimensional H E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let L := IntermediateField.normalClosure H E K
  letI : FiniteDimensional H L := by infer_instance
  letI : IsGalois H L := IsGalois.normalClosure H E K
  have hEL : E ≤ L := IntermediateField.le_normalClosure E
  let wi : L := ⟨w, hEL (IntermediateField.subset_adjoin H S (by simp [S]))⟩
  let ii : L := ⟨imaginaryUnit H, hEL (IntermediateField.subset_adjoin H S (by simp [S]))⟩
  have hii : ii ^ 2 = -1 := by
    apply Subtype.ext
    simpa [ii] using (imaginaryUnit_sq (H := H))
  obtain ⟨a, b, hab⟩ := finite_galois_complex_coordinates (H := H) ii hii wi
  exact ⟨a, b, congrArg Subtype.val hab⟩

end OMA.Mo81205


open OMA.S_mo_81205

namespace OMA.Mo81205

variable {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
variable (e : ℝ →+*o H)

theorem residueMap_surjective : Function.Surjective (residueMap e) := by
  intro z
  have ha := realNear_self e z.re
  have hb := realNear_self e z.im
  let x : finiteComplex e :=
    ⟨⟨e z.re, realNear_finite e ha⟩, ⟨e z.im, realNear_finite e hb⟩⟩
  refine ⟨x, ?_⟩
  rw [residueMap_apply]
  change (↑(realResidue e ⟨e z.re, realNear_finite e ha⟩) : ℂ) +
    ↑(realResidue e ⟨e z.im, realNear_finite e hb⟩) * Complex.I = z
  rw [realResidue_eq e ha, realResidue_eq e hb]
  apply Complex.ext <;> simp

theorem bounded_complex_or_inverse {w : AlgebraicClosure H} {a b : H}
    (hw : w = algebraMap H (AlgebraicClosure H) a +
      algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) :
    w ∈ (genericMap e).range ∨ w⁻¹ ∈ (genericMap e).range := by
  by_cases hab : a ∈ realFinite e ∧ b ∈ realFinite e
  · left
    exact ⟨⟨⟨a, hab.1⟩, ⟨b, hab.2⟩⟩, (genericMap_apply e _).trans hw.symm⟩
  · right
    let D : H := a ^ 2 + b ^ 2
    have hlarge : 1 ≤ |a| ∨ 1 ≤ |b| := by
      by_contra! h
      exact hab ⟨⟨1, by simpa using h.1.le⟩, ⟨1, by simpa using h.2.le⟩⟩
    have hD₁ : 1 ≤ D := by
      rcases hlarge with ha | hb
      · have : (1 : H) ≤ |a| ^ 2 := by
          simpa using (pow_le_pow_left₀ (by norm_num : (0 : H) ≤ 1) ha 2)
        rw [sq_abs] at this
        dsimp [D]
        linarith [sq_nonneg b]
      · have : (1 : H) ≤ |b| ^ 2 := by
          simpa using (pow_le_pow_left₀ (by norm_num : (0 : H) ≤ 1) hb 2)
        rw [sq_abs] at this
        dsimp [D]
        linarith [sq_nonneg a]
    have hD : 0 < D := zero_lt_one.trans_le hD₁
    have hratio (r : H) (hr : r ^ 2 ≤ D) : |r / D| ≤ 1 := by
      rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, one_mul]
      by_cases h : |r| ≤ 1
      · exact h.trans hD₁
      · have hh : |r| ≤ |r| ^ 2 := by
          have hr₁ : 1 ≤ |r| := le_of_lt (lt_of_not_ge h)
          simpa [pow_two] using (mul_le_mul_of_nonneg_left hr₁ (abs_nonneg r))
        rw [sq_abs] at hh
        exact hh.trans hr
    have ha : a / D ∈ realFinite e := ⟨1, by
      simpa using hratio a (by dsimp [D]; linarith [sq_nonneg b])⟩
    have hb : -b / D ∈ realFinite e := ⟨1, by
      simpa using hratio (-b) (by dsimp [D]; linarith [sq_nonneg a])⟩
    let x : finiteComplex e := ⟨⟨a / D, ha⟩, ⟨-b / D, hb⟩⟩
    refine ⟨x, ?_⟩
    rw [genericMap_apply]
    let k := algebraMap H (AlgebraicClosure H)
    change k (a / D) + k (-b / D) * imaginaryUnit H = w⁻¹
    have hDn : k D ≠ 0 := (map_ne_zero k).2 hD.ne'
    have hprod :
        (k (a / D) + k (-b / D) * imaginaryUnit H) * w = 1 := by
      rw [hw, map_div₀, map_div₀, map_neg]
      change (k a / k D + -k b / k D * imaginaryUnit H) *
        (k a + k b * imaginaryUnit H) = 1
      have hkD : k D = k a ^ 2 + k b ^ 2 := by simp [D]
      calc
        _ = (k a ^ 2 - k b ^ 2 * imaginaryUnit H ^ 2) / k D := by
          field_simp
          <;> ring
        _ = 1 := by rw [imaginaryUnit_sq, mul_neg_one, sub_neg_eq_add, ← hkD, div_self hDn]
    have hwn : w ≠ 0 := by
      intro hh
      simp [hh] at hprod
    rw [← one_div]
    exact (eq_div_iff hwn).2 hprod

noncomputable def finiteValuationRing
    (hs : ∀ w : AlgebraicClosure H, ∃ a b : H,
      w = algebraMap H (AlgebraicClosure H) a +
        algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) :
    ValuationSubring (AlgebraicClosure H) :=
  ValuationSubring.ofSubring (genericMap e).range
    (fun w => by obtain ⟨a, b, hab⟩ := hs w; exact bounded_complex_or_inverse e hab)

end OMA.Mo81205

namespace OMA.Mo81205

variable {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H] [IsRealClosed H]
variable (e : ℝ →+*o H)

noncomputable abbrev complexValuation := finiteValuationRing e algebraic_closure_coordinates

noncomputable def finiteComplexEquiv : finiteComplex e ≃+* complexValuation e :=
  RingEquiv.ofBijective ((genericMap e).rangeRestrict)
    ⟨fun _ _ h => (genericMap_injective e) (congrArg Subtype.val h), by
      rintro ⟨w, a, rfl⟩
      exact ⟨a, Subtype.ext rfl⟩⟩

noncomputable def valResidue : complexValuation e →+* ℂ :=
  (residueMap e).comp (finiteComplexEquiv e).symm.toRingHom

theorem valResidue_surjective : Function.Surjective (valResidue e) :=
  (residueMap_surjective e).comp (finiteComplexEquiv e).symm.surjective

theorem val_generic_eq (x : complexValuation e) :
    genericMap e ((finiteComplexEquiv e).symm x) = (x : AlgebraicClosure H) :=
  congrArg Subtype.val ((finiteComplexEquiv e).apply_symm_apply x)

end OMA.Mo81205

namespace OMA.Mo81205

theorem scalar_of_monic_split {R D : Type*} [CommRing R] [CommRing D] [IsDomain D]
    (k : R →+* D) (b : D) (f : Polynomial R)
    (hfactor : ∃ s : Multiset R, f = (s.map (fun r => Polynomial.X - Polynomial.C r)).prod)
    (hroot : Polynomial.eval₂ k b f = 0) : ∃ r, k r = b := by
  obtain ⟨s, rfl⟩ := hfactor
  change Polynomial.eval₂RingHom k b _ = 0 at hroot
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot
  obtain ⟨g, hg, hz⟩ := hroot
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hg
  refine ⟨r, ?_⟩
  have : b - k r = 0 := by simpa using hz
  exact (sub_eq_zero.mp this).symm

theorem monic_factors {R K : Type*} [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K]
    [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K]
    (f : Polynomial R) (hf : f.Monic) :
    ∃ s : Multiset R, f = (s.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
  classical
  let k := algebraMap R K
  let g := f.map k
  have hmonic : g.Monic := hf.map k
  have hroot (x : K) (hx : x ∈ g.roots) : ∃ r : R, k r = x := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine ⟨f, hf, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots hmonic.ne_zero).mp hx
  let liftRoot (x : {x // x ∈ g.roots}) : R := Classical.choose (hroot x.val x.property)
  let s := g.roots.attach.map liftRoot
  refine ⟨s, ?_⟩
  apply Polynomial.map_injective k (IsFractionRing.injective R K)
  change g = ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).map k
  have hg : g = (g.roots.map (fun x => Polynomial.X - Polynomial.C x)).prod := by
    nth_rw 1 [(IsAlgClosed.splits g).eq_prod_roots]
    rw [hmonic, Polynomial.C_1, one_mul]
  nth_rw 1 [hg]
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  unfold s
  rw [Multiset.map_map]
  congr 1
  have ha := congrArg (Multiset.map (fun x : K => Polynomial.X - Polynomial.C x))
    (Multiset.attach_map_val g.roots)
  rw [Multiset.map_map] at ha
  rw [← ha]
  apply Multiset.map_congr rfl
  intro x hx
  have hr : k (liftRoot x) = x.val := Classical.choose_spec (hroot x.val x.property)
  simp [Function.comp_def, hr]

theorem lift_integral_with_retraction {R A B k K : Type*}
    [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [Field k] [Field K] [IsAlgClosed K]
    [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K]
    (t : R →+* A) (s : A →+* R) (hsec : ∀ r, s (t r) = r)
    (i : A →+* B) (hi : Function.Injective i)
    (ρ : R →+* k) (x : B →+* k) (hcompat : ∀ a, x (i a) = ρ (s a))
    (hI : ∀ b, ∃ f : Polynomial A, f.Monic ∧ Polynomial.eval₂ i b f = 0) :
    ∃ g : B →+* R, (∀ a, g (i a) = s a) ∧ ∀ b, ρ (g b) = x b := by
  classical
  letI : Algebra A B := i.toAlgebra
  have hiAlg : algebraMap A B = i := rfl
  letI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hi
  letI : Algebra.IsIntegral A B := Algebra.isIntegral_def.mpr (fun b => by
    change ∃ f : Polynomial A, f.Monic ∧ Polynomial.eval₂ i b f = 0
    exact hI b)
  let Q := RingHom.ker x
  let q := RingHom.ker s
  haveI : Q.IsPrime := RingHom.ker_isPrime x
  haveI : q.IsPrime := RingHom.ker_isPrime s
  have hq : q ≤ Ideal.under A Q := by
    intro a ha
    change x (i a) = 0
    rw [hcompat, show s a = 0 from ha, map_zero]
  have hP : ∃ P ≤ Q, P.IsPrime ∧ P.LiesOver q := by
    rcases lt_or_eq_of_le hq with hlt | heq
    · exact Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt Q hlt
    · exact ⟨Q, le_rfl, inferInstance, (Ideal.liesOver_iff Q q).2 heq⟩
  obtain ⟨P, hPQ, hPrime, hOver⟩ := hP
  letI : P.IsPrime := hPrime
  have heq : q = Ideal.comap i P := (Ideal.liesOver_iff P q).1 hOver
  let mk := Ideal.Quotient.mk P
  let j : R →+* (B ⧸ P) := mk.comp (i.comp t)
  have hc : mk.comp i = j.comp s := by
    ext a
    change mk (i a) = mk (i (t (s a)))
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
    rw [← map_sub]
    change a - t (s a) ∈ Ideal.comap i P
    rw [← heq]
    exact RingHom.mem_ker.mpr (by rw [map_sub, hsec, sub_self])
  have hj : Function.Injective j := by
    intro r r' hrr'
    have hz : mk (i (t r)) = mk (i (t r')) := hrr'
    have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hz
    rw [← map_sub] at hm
    change t r - t r' ∈ Ideal.comap i P at hm
    rw [← heq] at hm
    have hr : s (t r - t r') = 0 := hm
    rw [map_sub, hsec, hsec] at hr
    exact sub_eq_zero.mp hr
  have hj' : Function.Surjective j := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f, hmonic, hroot⟩ := hI b
    have hz : Polynomial.eval₂ j (mk b) (f.map s) = 0 := by
      rw [Polynomial.eval₂_map, ← hc, ← Polynomial.hom_eval₂, hroot, map_zero]
    exact scalar_of_monic_split j _ _ (monic_factors (K := K) _ (hmonic.map s)) hz
  let eqv := RingEquiv.ofBijective j ⟨hj, hj'⟩
  let g : B →+* R := eqv.symm.toRingHom.comp mk
  have hg (b : B) : j (g b) = mk b := eqv.apply_symm_apply _
  have hgi (a : A) : g (i a) = s a := by
    apply hj
    rw [hg]
    exact DFunLike.congr_fun hc a
  refine ⟨g, hgi, fun b => ?_⟩
  have hab : mk (i (t (g b))) = mk b := hg b
  have hmem : i (t (g b)) - b ∈ P :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hab
  have hzero : x (i (t (g b)) - b) = 0 := hPQ hmem
  rw [map_sub, hcompat, hsec] at hzero
  exact sub_eq_zero.mp hzero

end OMA.Mo81205

namespace OMA.Mo81205

theorem finite_divisor {K : Type*} [Field K] (R : Subring K)
    (hval : ∀ a : K, a ∈ R ∨ a⁻¹ ∈ R) (S : Finset K)
    (hS : ∃ a ∈ S, a ≠ 0) :
    ∃ b ∈ S, b ≠ 0 ∧ ∀ a ∈ S, a / b ∈ R := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | insert x S hx ih =>
    by_cases h : ∃ a ∈ S, a ≠ 0
    · obtain ⟨b, hb, hb₀, hdiv⟩ := ih h
      by_cases hxb : x / b ∈ R
      · refine ⟨b, Finset.mem_insert_of_mem hb, hb₀, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hxb
        · exact hdiv _ ha
      · have hb_x : b / x ∈ R := by
          simpa only [inv_div] using (hval (x / b)).resolve_left hxb
        have hx₀ : x ≠ 0 := by
          intro h
          apply hxb
          simp [h]
        refine ⟨x, Finset.mem_insert_self _ _, hx₀, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simpa [hx₀] using R.one_mem
        · have heq : a / x = (a / b) * (b / x) := by
            field_simp
          rw [heq]
          exact R.mul_mem (hdiv _ ha) hb_x
    · have hzs : ∀ a ∈ S, a = 0 := fun a ha => by
        by_contra hn
        exact h ⟨a, ha, hn⟩
      have hx₀ : x ≠ 0 := by
        obtain ⟨a, ha, hz⟩ := hS
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hz
        · exact (hz (hzs _ ha)).elim
      refine ⟨x, Finset.mem_insert_self _ _, hx₀, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simpa [hx₀] using R.one_mem
      · simpa [hzs _ ha] using R.zero_mem

theorem primitive_scaled_polynomial {K σ : Type*} [Field K] (R : Subring K)
    (hval : ∀ a : K, a ∈ R ∨ a⁻¹ ∈ R)
    (f : MvPolynomial σ K) (hf : f ≠ 0) :
    ∃ (b : K) (g : MvPolynomial σ R) (d : σ →₀ ℕ),
      b ≠ 0 ∧ MvPolynomial.map R.subtype g = MvPolynomial.C b⁻¹ * f ∧ g.coeff d = 1 := by
  classical
  have hn : f.support.Nonempty := by
    by_contra h
    apply hf
    ext d
    have hm : d ∉ f.support := fun hm => h ⟨d, hm⟩
    simpa using MvPolynomial.notMem_support_iff.mp hm
  let S := f.support.image (fun d => f.coeff d)
  have hS : ∃ a ∈ S, a ≠ 0 := by
    obtain ⟨d, hd⟩ := hn
    exact ⟨f.coeff d, Finset.mem_image_of_mem _ hd, MvPolynomial.mem_support_iff.mp hd⟩
  obtain ⟨b, hb, hb₀, hdiv⟩ := finite_divisor R hval S hS
  obtain ⟨d, hd, hdb⟩ := Finset.mem_image.mp hb
  have hc : ∀ s, f.coeff s / b ∈ R := by
    intro s
    by_cases hs : s ∈ f.support
    · exact hdiv _ (Finset.mem_image_of_mem _ hs)
    · rw [MvPolynomial.notMem_support_iff.mp hs, zero_div]
      exact R.zero_mem
  let a (s : σ →₀ ℕ) : R := ⟨f.coeff s / b, hc s⟩
  let g : MvPolynomial σ R := ∑ d ∈ f.support, MvPolynomial.monomial d (a d)
  have hg (s : σ →₀ ℕ) : g.coeff s = a s := by
    dsimp only [g]
    rw [MvPolynomial.coeff_sum]
    by_cases hs : s ∈ f.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro t ht hne
        simp [MvPolynomial.coeff_monomial, hne, Ne.symm hne]
      · exact fun hn => (hn hs).elim
    · have haz : a s = 0 := by
        apply Subtype.ext
        change f.coeff s / b = 0
        rw [MvPolynomial.notMem_support_iff.mp hs, zero_div]
      rw [haz]
      apply Finset.sum_eq_zero
      intro t ht
      have hne : t ≠ s := fun h => hs (h ▸ ht)
      simp [MvPolynomial.coeff_monomial, hne, Ne.symm hne]
  refine ⟨b, g, d, hb₀, ?_, ?_⟩
  · ext s
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, hg]
    change f.coeff s / b = _
    rw [div_eq_mul_inv, mul_comm]
  · rw [hg]
    apply Subtype.ext
    change f.coeff d / b = 1
    rw [hdb, div_self hb₀]

end OMA.Mo81205

namespace OMA.Mo81205

theorem mv_integrally_closed {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | n + 1 => by
    letI := mv_integrally_closed (R := R) n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

noncomputable def coefficientQuotient {K σ : Type*} [Field K] (R : ValuationSubring K)
    (P : Ideal (MvPolynomial σ K)) : MvPolynomial σ R →+* (MvPolynomial σ K ⧸ P) :=
  (Ideal.Quotient.mk P).comp (MvPolynomial.map R.toSubring.subtype)

def HasIntegralCoordinates {R B : Type*} [CommRing R] [CommRing B]
    (a : R →+* B) : Prop :=
  ∃ (d : ℕ) (u : MvPolynomial (Fin d) R →+* B), Function.Injective u ∧
    (∀ r, u (MvPolynomial.C r) = a r) ∧
    ∀ b, ∃ f : Polynomial (MvPolynomial (Fin d) R),
      f.Monic ∧ Polynomial.eval₂ u b f = 0

theorem lift_affine_prime_of_integral_coordinates {K k σ : Type*}
    [Field K] [Field k] [IsAlgClosed K] (R : ValuationSubring K)
    (ρ : R →+* k) (hρ : Function.Surjective ρ)
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime] (z : σ → k)
    (hz : Ideal.comap (MvPolynomial.map R.toSubring.subtype) P ≤
      RingHom.ker ((MvPolynomial.eval z).comp (MvPolynomial.map ρ)))
    (hnorm : HasIntegralCoordinates ((coefficientQuotient R P).rangeRestrict.comp MvPolynomial.C)) :
    ∃ w : σ → R, (fun i => ρ (w i)) = z ∧
      ∀ f ∈ P, (MvPolynomial.eval (fun i => (w i : K))) f = 0 := by
  classical
  let μ := coefficientQuotient R P
  let B := μ.range
  let γ := μ.rangeRestrict
  have hγ : Function.Surjective γ := by
    rintro ⟨b, f, rfl⟩
    exact ⟨f, Subtype.ext rfl⟩
  let E := (MvPolynomial.eval z).comp (MvPolynomial.map ρ)
  have he : RingHom.ker γ ≤ RingHom.ker E := by
    intro f hf
    apply hz
    have hh : μ f = 0 := congrArg Subtype.val (RingHom.mem_ker.mp hf)
    change MvPolynomial.map R.toSubring.subtype f ∈ P
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh
  let x := RingHom.liftOfSurjective γ hγ ⟨E, he⟩
  have hx (f : MvPolynomial σ R) : x (γ f) = E f := by
    have hh := (RingHom.liftOfSurjective γ hγ).symm_apply_apply
      (⟨E, he⟩ : {g // RingHom.ker γ ≤ RingHom.ker g})
    exact DFunLike.congr_fun (congrArg Subtype.val hh) f
  obtain ⟨d, u, hu, huc, hint⟩ := hnorm
  choose v hv using fun j : Fin d => hρ (x (u (MvPolynomial.X j)))
  have hcomp (f : MvPolynomial (Fin d) R) : x (u f) = ρ (f.eval v) := by
    induction f using MvPolynomial.induction_on with
    | C r =>
      rw [huc, RingHom.comp_apply, hx]
      simp [E]
    | add f g hf hg => simp only [u.map_add, x.map_add, MvPolynomial.eval_add, ρ.map_add, hf, hg]
    | mul_X f j hf => simp only [map_mul, hf, MvPolynomial.eval_X, hv]
  letI : IsIntegrallyClosed (MvPolynomial (Fin d) R) := mv_integrally_closed d
  obtain ⟨g, hgu, hres⟩ := lift_integral_with_retraction (K := K) MvPolynomial.C
    (MvPolynomial.eval v) MvPolynomial.eval_C u hu ρ x hcomp hint
  let w (j : σ) : R := g (γ (MvPolynomial.X j))
  refine ⟨w, funext fun j => ?_, fun f hf => ?_⟩
  · rw [show ρ (w j) = ρ (g (γ (MvPolynomial.X j))) from rfl, hres, hx]
    simp [E]
  · have heval (a : MvPolynomial σ R) : a.eval w = g (γ a) := by
      induction a using MvPolynomial.induction_on with
      | C r =>
        have hconst : γ (MvPolynomial.C r) = u (MvPolynomial.C r) := (huc r).symm
        rw [MvPolynomial.eval_C, hconst, hgu, MvPolynomial.eval_C]
      | add f b hf hb => simp only [MvPolynomial.eval_add, γ.map_add, g.map_add, hf, hb]
      | mul_X f j hf => simp only [map_mul, hf, MvPolynomial.eval_X, w]
    by_cases hzero : f = 0
    · simp [hzero]
    obtain ⟨b, a, s, hb, ha, _⟩ := primitive_scaled_polynomial R.toSubring
      (fun a => R.mem_or_inv_mem a) f hzero
    have hP : MvPolynomial.map R.toSubring.subtype a ∈ P := by
      rw [ha]
      exact Ideal.mul_mem_left _ _ hf
    have hza : γ a = 0 := Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 hP)
    have hE := heval a
    rw [hza, map_zero] at hE
    have hmap := eval_map_coords R.toSubring.subtype w a
    rw [ha, map_mul, MvPolynomial.eval_C, hE, map_zero] at hmap
    exact (mul_eq_zero.mp hmap).resolve_left (inv_ne_zero hb)

end OMA.Mo81205

namespace OMA.Mo81205

noncomputable instance gradedMvPolynomial {R σ : Type*} [CommSemiring R] :
    GradedRing (MvPolynomial.homogeneousSubmodule σ R) :=
  @MvPolynomial.gradedAlgebra σ R _

theorem map_homogeneous_component {R K σ : Type*} [CommRing R] [CommRing K]
    (i : R →+* K) (f : MvPolynomial σ R) (d : ℕ) :
    MvPolynomial.map i (MvPolynomial.homogeneousComponent d f) =
      MvPolynomial.homogeneousComponent d (MvPolynomial.map i f) := by
  ext s
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
  split <;> simp only [map_zero]

theorem homogeneous_prime_of_reduction {R K k σ : Type*}
    [CommRing R] [Field K] [Field k]
    (i : R →+* K) (ρ : R →+* k) (z : σ → k)
    (J : Ideal (MvPolynomial σ K))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K))
    (hz : ∀ (f : MvPolynomial σ R) (d : ℕ), f.IsHomogeneous d →
      MvPolynomial.map i f ∈ J → (MvPolynomial.map ρ f).eval z = 0) :
    ∃ P : Ideal (MvPolynomial σ K), P.IsPrime ∧
      P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K) ∧ J ≤ P ∧
        Ideal.comap (MvPolynomial.map i) P ≤
          RingHom.ker ((MvPolynomial.eval z).comp (MvPolynomial.map ρ)) := by
  classical
  let E := (MvPolynomial.eval z).comp (MvPolynomial.map ρ)
  let Q := RingHom.ker E
  letI : Q.IsPrime := RingHom.ker_isPrime E
  have hJQ : Ideal.comap (MvPolynomial.map i) J ≤ Q := by
    intro f hf
    have hc (d : ℕ) : MvPolynomial.homogeneousComponent d f ∈ Q := by
      apply RingHom.mem_ker.mpr
      apply hz _ d (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
      rw [map_homogeneous_component]
      exact (MvPolynomial.mem_iff_homogeneousComponent_mem hJ _).1 hf d
    nth_rw 1 [← MvPolynomial.finsum_weightedHomogeneousComponent (fun _ : σ => (1 : ℕ)) f]
    let F (d : ℕ) := MvPolynomial.homogeneousComponent d f
    change (∑ᶠ d : ℕ, F d) ∈ Q
    by_cases hh : (Function.support F).Finite
    · rw [finsum_eq_sum_of_support_subset F (fun d hd => hh.mem_toFinset.mpr hd)]
      exact Q.sum_mem fun d _ => hc d
    · rw [finsum_of_infinite_support hh]
      exact Q.zero_mem
  let S := Q.primeCompl.map (MvPolynomial.map i).toMonoidHom
  have hs : Disjoint (J : Set (MvPolynomial σ K)) (S : Set (MvPolynomial σ K)) := by
    refine Set.disjoint_left.mpr ?_
    intro a ha hb
    rcases hb with ⟨b, hb, rfl⟩
    exact hb (hJQ ha)
  obtain ⟨P', hP', hJP', hdis⟩ := Ideal.exists_le_prime_disjoint J S hs
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  let P := (Ideal.homogeneousCore 𝒜 P').toIdeal
  have hPP' : P ≤ P' := Ideal.toIdeal_homogeneousCore_le 𝒜 P'
  refine ⟨P, hP'.homogeneousCore, (Ideal.homogeneousCore 𝒜 P').isHomogeneous, ?_, ?_⟩
  · have hM := Ideal.homogeneousCore_mono (𝒜 := 𝒜) hJP'
    change (Ideal.homogeneousCore 𝒜 J).toIdeal ≤ P at hM
    have hcore : (Ideal.homogeneousCore 𝒜 J).toIdeal = J :=
      hJ.toIdeal_homogeneousCore_eq_self
    exact hcore ▸ hM
  · intro f hf
    by_contra hb
    have hm : MvPolynomial.map i f ∈ S := ⟨f, hb, rfl⟩
    exact (Set.disjoint_left.mp hdis) (hPP' hf) hm

end OMA.Mo81205
namespace OMA.Mo81205
open MvPolynomial

def TopCoeff {A : Type*} [CommSemiring A] (p : Polynomial A) (d : ℕ) (c : A) : Prop :=
  p.natDegree ≤ d ∧ p.coeff d = c

theorem topCoeff_mul {A : Type*} [CommSemiring A] {p q : Polynomial A}
    {m n : ℕ} {a b : A} (hp : TopCoeff p m a) (hq : TopCoeff q n b) :
    TopCoeff (p * q) (m + n) (a * b) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · rw [hp.2, hq.2]
  · rintro ⟨i, j⟩ hij hne
    have hij' : i + j = m + n := by simpa using hij
    by_cases hi : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hi), zero_mul]
    · have hj : n < j := by
        by_contra! h
        have h₁ : i = m := by omega
        have h₂ : j = n := by omega
        exact hne (Prod.ext h₁ h₂)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt hj), mul_zero]
  · intro hn
    exact (hn (by simp)).elim

theorem topCoeff_pow {A : Type*} [CommSemiring A] {p : Polynomial A} {a : A}
    (hp : TopCoeff p 1 a) (n : ℕ) :
    TopCoeff (p ^ n) n (a ^ n) := by
  induction n with
  | zero => simp [TopCoeff]
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_eq_add_one] using topCoeff_mul ih hp

theorem topCoeff_prod {A σ : Type*} [CommSemiring A]
    (s : Finset σ) (p : σ → Polynomial A) (d : σ → ℕ) (a : σ → A)
    (h : ∀ i ∈ s, TopCoeff (p i) (d i) (a i)) :
    TopCoeff (∏ i ∈ s, p i) (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TopCoeff]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact topCoeff_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem topCoeff_sum {A σ : Type*} [CommSemiring A]
    (s : Finset σ) (p : σ → Polynomial A) (a : σ → A) (d : ℕ)
    (h : ∀ i ∈ s, TopCoeff (p i) d (a i)) :
    TopCoeff (∑ i ∈ s, p i) d (∑ i ∈ s, a i) := by
  classical
  refine ⟨?_, by rw [Polynomial.finsetSum_coeff]; exact Finset.sum_congr rfl fun i hi => (h i hi).2⟩
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1

theorem topCoeff_eval₂ {R A σ : Type*} [CommSemiring R] [CommSemiring A]
    (t : R →+* A) (p : σ → Polynomial A) (a : σ → A)
    (hp : ∀ i, TopCoeff (p i) 1 (a i))
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) :
    TopCoeff (f.eval₂ (Polynomial.C.comp t) p) d (f.eval₂ t a) := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  apply topCoeff_sum
  intro m hm
  have hd : m.sum (fun _ n => n) = d := (hf.degree_eq_sum_deg_support hm).symm
  rw [← hd]
  have h := topCoeff_prod m.support (fun i => p i ^ m i) (fun i => m i)
    (fun i => a i ^ m i) (fun i _ => topCoeff_pow (hp i) (m i))
  have hc : TopCoeff (Polynomial.C (t (f.coeff m))) 0 (t (f.coeff m)) := by
    simp [TopCoeff]
  simpa only [zero_add, Finsupp.prod, Finsupp.sum, RingHom.comp_apply] using topCoeff_mul hc h

end OMA.Mo81205

namespace OMA.Mo81205
open MvPolynomial

-- Subtract the contribution of the first coordinate in the chosen direction.
noncomputable def directionalCoords {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.X j.succ - MvPolynomial.C (a j) * MvPolynomial.X 0)

theorem directional_relation {R B : Type*} [CommRing R] [Nontrivial R] [CommRing B]
    {n d : ℕ} (a : Fin n → R) (γ : MvPolynomial (Fin (n + 1)) R →+* B)
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d)
    (hz : γ f = 0) (hunit : IsUnit (f.eval (Fin.cases 1 a))) :
    ∃ p : Polynomial (MvPolynomial (Fin n) R),
      p.Monic ∧ Polynomial.eval₂ (γ.comp (directionalCoords a)) (γ (MvPolynomial.X 0)) p = 0 := by
  let c : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) R) :=
    Fin.cases Polynomial.X
      (fun j => Polynomial.C (MvPolynomial.X j) +
        Polynomial.C (MvPolynomial.C (a j)) * Polynomial.X)
  let F := MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) c
  have hc : ∀ i, TopCoeff (c i) 1 (MvPolynomial.C (Fin.cases (1 : R) a i)) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [c, TopCoeff]
    · refine ⟨?_, by simp [c]⟩
      change (Polynomial.C (MvPolynomial.X j) +
        Polynomial.C (MvPolynomial.C (a j)) * Polynomial.X).natDegree ≤ 1
      apply Polynomial.natDegree_add_le_of_le (m := 1) (n := 1)
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
  have heval : MvPolynomial.eval₂Hom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
      (fun i => MvPolynomial.C (Fin.cases (1 : R) a i)) =
      MvPolynomial.C.comp (MvPolynomial.eval (Fin.cases 1 a)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp
  have htop : TopCoeff (F f) d (MvPolynomial.C (f.eval (Fin.cases 1 a))) := by
    have hh := topCoeff_eval₂ MvPolynomial.C c _ hc hf
    change TopCoeff (F f) d ((MvPolynomial.eval₂Hom MvPolynomial.C _) f) at hh
    rwa [heval] at hh
  let E := Polynomial.eval₂RingHom (γ.comp (directionalCoords a)) (γ (MvPolynomial.X 0))
  have hEF : E.comp F = γ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [E, F, directionalCoords]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [E, F, c]
      · simp [E, F, c, directionalCoords]
  have hF : E (F f) = 0 := (DFunLike.congr_fun hEF f).trans hz
  obtain ⟨u, hu⟩ := hunit
  let r : MvPolynomial (Fin n) R := MvPolynomial.C (↑(u⁻¹) : R)
  let p := Polynomial.C r * F f
  have hp : TopCoeff p d 1 := by
    have hr : TopCoeff (Polynomial.C r) 0 r := by simp [TopCoeff]
    have hmul : r * MvPolynomial.C (f.eval (Fin.cases 1 a)) = 1 := by
      rw [← hu]
      change MvPolynomial.C (↑(u⁻¹) : R) * MvPolynomial.C (↑u : R) = 1
      rw [← map_mul]
      simp
    simpa only [p, zero_add, hmul] using topCoeff_mul hr htop
  exact ⟨p, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hp.1 hp.2, by
    change E p = 0
    simp [p, hF]⟩

end OMA.Mo81205

namespace OMA.Mo81205
open MvPolynomial

theorem directionalCoords_homogeneous {R : Type*} [CommRing R] {n d : ℕ}
    (a : Fin n → R) {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous d) :
    (directionalCoords a f).IsHomogeneous d := by
  change (f.eval₂ MvPolynomial.C _).IsHomogeneous d
  simpa only [one_mul] using
    (hf.eval₂ MvPolynomial.C
      (fun j => MvPolynomial.X j.succ - MvPolynomial.C (a j) * MvPolynomial.X 0)
      (isHomogeneous_C _) (fun j => (isHomogeneous_X R j.succ).sub
        (by simpa only [zero_add] using
          (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R (0 : Fin (n + 1))))))

theorem directionalCoords_component {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) (d : ℕ) :
    homogeneousComponent d (directionalCoords a f) =
      directionalCoords a (homogeneousComponent d f) := by
  classical
  let F (j : ℕ) := homogeneousComponent j f
  let S := Finset.range (f.totalDegree + 1)
  have hz (j : ℕ) (hj : j ∉ S) : F j = 0 := by
    apply homogeneousComponent_eq_zero
    exact Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))
  have hs : (∑ j ∈ S, F j) = f := MvPolynomial.sum_homogeneousComponent f
  calc
    homogeneousComponent d (directionalCoords a f) =
        ∑ j ∈ S, homogeneousComponent d (directionalCoords a (F j)) := by
      rw [← map_sum, ← map_sum, hs]
    _ = ∑ j ∈ S, if d = j then directionalCoords a (F j) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      exact homogeneousComponent_of_mem
        (directionalCoords_homogeneous a (homogeneousComponent_isHomogeneous _ _))
    _ = directionalCoords a (F d) := by
      rw [Finset.sum_ite_eq]
      by_cases hd : d ∈ S
      · simp [hd]
      · simp [hd, hz d hd]

theorem directionalCoords_map {R K : Type*} [CommRing R] [CommRing K] {n : ℕ}
    (i : R →+* K) (a : Fin n → R) :
    (MvPolynomial.map i).comp (directionalCoords a) =
      (directionalCoords (fun j => i (a j))).comp (MvPolynomial.map i) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [directionalCoords]
  · intro j
    simp [directionalCoords]

theorem directional_integral {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    {n : ℕ} (a : Fin n → R) (γ : MvPolynomial (Fin (n + 1)) R →+* B)
    (hγ : Function.Surjective γ) (u : A →+* B) (v : MvPolynomial (Fin n) R →+* A)
    (huv : u.comp v = γ.comp (directionalCoords a))
    (hrel : ∃ p : Polynomial (MvPolynomial (Fin n) R),
      p.Monic ∧ Polynomial.eval₂ (γ.comp (directionalCoords a)) (γ (MvPolynomial.X 0)) p = 0) :
    u.IsIntegral := by
  letI : Algebra A B := u.toAlgebra
  change ∀ b : B, IsIntegral A b
  have hi (x : A) : IsIntegral A (u x) := isIntegral_algebraMap
  have hb : IsIntegral A (γ (MvPolynomial.X 0)) := by
    obtain ⟨p, hp, hz⟩ := hrel
    refine ⟨p.map v, hp.map v, ?_⟩
    change Polynomial.eval₂ u (γ (MvPolynomial.X 0)) (p.map v) = 0
    rw [Polynomial.eval₂_map, huv]
    exact hz
  have hC (r : R) : u (v (MvPolynomial.C r)) = γ (MvPolynomial.C r) := by
    simpa [directionalCoords] using DFunLike.congr_fun huv (MvPolynomial.C r)
  have hX (i : Fin (n + 1)) : IsIntegral A (γ (MvPolynomial.X i)) := by
    refine Fin.cases hb (fun j => ?_) i
    have hj : u (v (MvPolynomial.X j)) =
        γ (MvPolynomial.X j.succ - MvPolynomial.C (a j) * MvPolynomial.X 0) := by
      simpa [directionalCoords] using DFunLike.congr_fun huv (MvPolynomial.X j)
    have he : γ (MvPolynomial.X j.succ) =
        u (v (MvPolynomial.X j)) + u (v (MvPolynomial.C (a j))) * γ (MvPolynomial.X 0) := by
      rw [hj, hC, map_sub, map_mul, sub_add_cancel]
    rw [he]
    exact (hi _).add ((hi _).mul hb)
  intro b
  obtain ⟨f, rfl⟩ := hγ b
  induction f using MvPolynomial.induction_on with
  | C r => rw [← hC]; exact hi _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)

end OMA.Mo81205

namespace OMA.Mo81205
open MvPolynomial

-- Find a direction with unit evaluation by first working over the residue field.
theorem primitive_direction {K k : Type*} [Field K] [Field k] [Infinite k]
    (R : ValuationSubring K) (ρ : R →+* k) (hρ : Function.Surjective ρ)
    {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d)
    (hprim : ∃ m : Fin (n + 1) →₀ ℕ, f.coeff m = 1) :
    ∃ a : Fin n → R, IsUnit (f.eval (Fin.cases 1 a)) := by
  let F := MvPolynomial.map ρ f
  obtain ⟨m, hm⟩ := hprim
  have hF : F ≠ 0 := by
    intro h
    simpa [F, MvPolynomial.coeff_map, hm] using congrArg (fun p : MvPolynomial (Fin (n + 1)) k => p.coeff m) h
  have hne : F * MvPolynomial.X 0 ≠ 0 := mul_ne_zero hF (MvPolynomial.X_ne_zero _)
  have he : ∃ v : Fin (n + 1) → k, (F * MvPolynomial.X 0).eval v ≠ 0 := by
    by_contra! h
    apply hne
    exact MvPolynomial.funext fun v => (h v).trans (map_zero _).symm
  obtain ⟨v, hv⟩ := he
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hv
  obtain ⟨hvF, hv0⟩ := hv
  choose a ha using fun i : Fin n => hρ ((v 0)⁻¹ * v i.succ)
  have ha' : (fun i => ρ (Fin.cases (1 : R) a i)) = (v 0)⁻¹ • v := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [hv0, smul_eq_mul]
    · simpa only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul] using ha i
  refine ⟨a, ?_⟩
  letI : IsLocalRing R := R.isLocalRing
  have hmax := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  by_contra hnu
  have hm' : f.eval (Fin.cases 1 a) ∈ RingHom.ker ρ := by
    rw [hmax, IsLocalRing.mem_maximalIdeal]
    exact hnu
  have hzero := RingHom.mem_ker.mp hm'
  rw [← eval_map_coords, ha', hom_eval_smul (hf.map ρ)] at hzero
  exact (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hv0)) hvF) hzero

theorem integralCoordinates_of_injective {R D : Type*} [CommRing R] [CommRing D]
    {n : ℕ} (γ : MvPolynomial (Fin n) R →+* D) (hγ : Function.Injective γ) :
    HasIntegralCoordinates (γ.rangeRestrict.comp MvPolynomial.C) := by
  refine ⟨n, γ.rangeRestrict, fun x y h => hγ (congrArg Subtype.val h), fun _ => rfl, ?_⟩
  intro b
  obtain ⟨f, rfl⟩ := γ.rangeRestrict_surjective b
  refine ⟨Polynomial.X - Polynomial.C f, Polynomial.monic_X_sub_C _, ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]

theorem normalization_of_homogeneous_kernel {K k D : Type*}
    [Field K] [Field k] [Infinite k] [CommRing D] [Nontrivial D]
    (R : ValuationSubring K) (ρ : R →+* k) (hρ : Function.Surjective ρ)
    (n : ℕ) (g : MvPolynomial (Fin n) K →+* D)
    (hgr : ∀ f d, g f = 0 → g (homogeneousComponent d f) = 0) :
    HasIntegralCoordinates ((g.comp (MvPolynomial.map R.toSubring.subtype)).rangeRestrict.comp
      MvPolynomial.C) := by
  classical
  let ι := R.toSubring.subtype
  induction n with
  | zero =>
    apply integralCoordinates_of_injective
    apply Function.Injective.comp _ (MvPolynomial.map_injective ι Subtype.val_injective)
    intro x y h
    obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective (R := K) (Fin 0) x
    obtain ⟨b, rfl⟩ := MvPolynomial.C_surjective (R := K) (Fin 0) y
    exact congrArg MvPolynomial.C ((g.comp MvPolynomial.C).injective h)
  | succ n ih =>
    let γ := g.comp (MvPolynomial.map ι)
    change HasIntegralCoordinates (γ.rangeRestrict.comp MvPolynomial.C)
    by_cases hg : Function.Injective g
    · exact integralCoordinates_of_injective γ
        (hg.comp (MvPolynomial.map_injective ι Subtype.val_injective))
    have hbad : ∃ F, g F = 0 ∧ F ≠ 0 := by
      by_contra! h
      apply hg
      intro x y he
      apply sub_eq_zero.mp
      apply h
      rw [map_sub, he, sub_self]
    obtain ⟨F, hF, hnF⟩ := hbad
    have hex : ∃ d : ℕ, homogeneousComponent d F ≠ 0 := by
      by_contra! h
      apply hnF
      ext m
      simpa [MvPolynomial.coeff_homogeneousComponent] using
        congrArg (fun p : MvPolynomial (Fin (n + 1)) K => p.coeff m) (h (Finsupp.degree m))
    obtain ⟨d, hd⟩ := hex
    obtain ⟨b, f, m, _, hmap, hm⟩ := primitive_scaled_polynomial R.toSubring
      R.mem_or_inv_mem (homogeneousComponent d F) hd
    have hfmap : (MvPolynomial.map ι f).IsHomogeneous d := by
      rw [hmap]
      simpa only [zero_add] using
        (isHomogeneous_C _ b⁻¹).mul (homogeneousComponent_isHomogeneous d F)
    have hf : f.IsHomogeneous d := by
      have hh : homogeneousComponent d f = f := by
        apply MvPolynomial.map_injective ι Subtype.val_injective
        rw [map_homogeneous_component, homogeneousComponent_of_mem hfmap, if_pos rfl]
      rw [← hh]
      exact homogeneousComponent_isHomogeneous _ _
    have hfzero : γ f = 0 := by
      change g (MvPolynomial.map ι f) = 0
      rw [hmap, map_mul, hgr F d hF, mul_zero]
    obtain ⟨a, ha⟩ := primitive_direction R ρ hρ hf ⟨m, hm⟩
    -- Apply the induction hypothesis to the remaining coordinates after the change.
    let aK : Fin n → K := fun j => ι (a j)
    let g' := g.comp (directionalCoords aK)
    have hgr' (p : MvPolynomial (Fin n) K) (j : ℕ) (hp : g' p = 0) :
        g' (homogeneousComponent j p) = 0 := by
      change g (directionalCoords aK (homogeneousComponent j p)) = 0
      rw [← directionalCoords_component]
      exact hgr _ _ hp
    obtain ⟨t, u, hu, huc, hui⟩ := ih g' hgr'
    let γ' := g'.comp (MvPolynomial.map ι)
    have hmap' (p : MvPolynomial (Fin n) R) :
        γ (directionalCoords a p) = γ' p := by
      exact congrArg g (DFunLike.congr_fun (directionalCoords_map ι a) p)
    have hsub : γ'.range ≤ γ.range := by
      intro x hx
      obtain ⟨p, rfl⟩ := RingHom.mem_range.mp hx
      exact RingHom.mem_range.mpr ⟨directionalCoords a p, hmap' p⟩
    let j := Subring.inclusion hsub
    have hj : Function.Injective j := by
      intro x y he
      exact Subtype.ext (congrArg (fun z : γ.range => (z : D)) he)
    have hcomp : j.comp γ'.rangeRestrict = γ.rangeRestrict.comp (directionalCoords a) := by
      apply RingHom.ext
      intro p
      exact Subtype.ext (hmap' p).symm
    have hjI : j.IsIntegral := directional_integral a γ.rangeRestrict γ.rangeRestrict_surjective
      j γ'.rangeRestrict hcomp (directional_relation a γ.rangeRestrict hf (Subtype.ext hfzero) ha)
    refine ⟨t, j.comp u, hj.comp hu, ?_, ?_⟩
    · intro r
      change j (u (MvPolynomial.C r)) = γ.rangeRestrict (MvPolynomial.C r)
      rw [huc]
      simpa [directionalCoords] using DFunLike.congr_fun hcomp (MvPolynomial.C r)
    · exact RingHom.IsIntegral.trans u j hui hjI

theorem valuation_polynomial_normalization {K k : Type*}
    [Field K] [Field k] [Infinite k] {n : ℕ} (R : ValuationSubring K) (ρ : R →+* k)
    (hρ : Function.Surjective ρ) (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    HasIntegralCoordinates ((coefficientQuotient R P).rangeRestrict.comp MvPolynomial.C) := by
  apply normalization_of_homogeneous_kernel R ρ hρ n (Ideal.Quotient.mk P)
  intro f d hf
  exact Ideal.Quotient.eq_zero_iff_mem.2
    ((mem_iff_homogeneousComponent_mem hP f).1 (Ideal.Quotient.eq_zero_iff_mem.1 hf) d)

end OMA.Mo81205

open OMA.S_mo_81205 OMA.Mo81205

theorem OMA.solution : @OMA.S_mo_81205.claim := by
  intro H _ _ _ _ e he n V hV
  let W : Set (ProjectiveSpace ℂ n) :=
    {p | ∀ q ∈ reducedEquations (genericMap e) (residueMap e) V, q.eval p.rep = 0}
  have hforward : shadow e V ⊆ W := shadow_in_reduced_zero_locus e V
  have hreverse : W ⊆ shadow e V := by
    intro p hp
    obtain ⟨m, f, hf, hV⟩ := hV
    suffices h : ∃ x : Fin (n + 1) → finiteComplex e,
        (fun i => residueMap e (x i)) = p.rep ∧
          ∀ j, (f j).eval (fun i => genericMap e (x i)) = 0 by
      obtain ⟨x, hx, hfx⟩ := h
      let w := fun i => genericMap e (x i)
      have hw : w ≠ 0 := by
        intro h
        apply Projectivization.rep_nonzero p
        rw [← hx]
        funext i
        have hgen : genericMap e (x i) = 0 := congrFun h i
        have hxi : x i = 0 := (genericMap_injective e) (hgen.trans (map_zero _).symm)
        rw [hxi, map_zero]
        rfl
      refine ⟨p.rep, Projectivization.rep_nonzero p, Projectivization.mk_rep p, w, hw, ?_, ?_⟩
      · apply (hV _).2
        intro j
        obtain ⟨d, hd⟩ := hf j
        exact (hom_eval_mk_iff hd w hw).2 (hfx j)
      · intro i
        exact (near_iff_finiteComplex e).2 ⟨x i, rfl, congrFun hx i⟩
    let R := complexValuation e
    let ι := R.toSubring.subtype
    let ρ := valResidue e
    let J := Ideal.span (Set.range f)
    have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (AlgebraicClosure H)) := by
      apply Ideal.homogeneous_span
      rintro _ ⟨j, rfl⟩
      obtain ⟨d, hd⟩ := hf j
      exact ⟨d, hd⟩
    have hz (g : MvPolynomial (Fin (n + 1)) R) (d : ℕ) (hg : g.IsHomogeneous d)
        (hj : MvPolynomial.map ι g ∈ J) : (MvPolynomial.map ρ g).eval p.rep = 0 := by
      let u := (finiteComplexEquiv e).symm.toRingHom
      have hcomp : (genericMap e).comp u = ι := RingHom.ext (val_generic_eq e)
      have hrep : MvPolynomial.map ρ g ∈ reducedEquations (genericMap e) (residueMap e) V := by
        refine ⟨MvPolynomial.map u g, d, hg.map _, ?_, ?_⟩
        · rw [MvPolynomial.map_map]
          rfl
        · intro q hq
          rw [MvPolynomial.map_map, hcomp]
          have hker : J ≤ RingHom.ker (MvPolynomial.eval q.rep) := by
            apply Ideal.span_le.mpr
            rintro _ ⟨j, rfl⟩
            exact RingHom.mem_ker.mpr ((hV q).1 hq j)
          exact RingHom.mem_ker.mp (hker hj)
      exact hp _ hrep
    obtain ⟨P, hP, hPH, hJP, hred⟩ := homogeneous_prime_of_reduction ι ρ p.rep J hJ hz
    letI : P.IsPrime := hP
    have hnorm : HasIntegralCoordinates ((coefficientQuotient R P).rangeRestrict.comp MvPolynomial.C) :=
      valuation_polynomial_normalization R ρ (valResidue_surjective e) P hPH
    obtain ⟨w, hw, hwP⟩ := lift_affine_prime_of_integral_coordinates R ρ
      (valResidue_surjective e) P p.rep hred hnorm
    refine ⟨fun i => (finiteComplexEquiv e).symm (w i), hw, fun j => ?_⟩
    simpa only [val_generic_eq] using hwP (f j) (hJP (Ideal.subset_span (Set.mem_range_self j)))
  rw [Set.Subset.antisymm hforward hreverse]
  exact reduced_equations_projective (genericMap e) (residueMap e) V
