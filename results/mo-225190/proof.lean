import OMAStatements.S_mo_225190

namespace MO225190
open OMA.S_mo_225190
open MvPolynomial

-- The cylinder has coordinate ring ℂ[x, x⁻¹, s].
abbrev A := MvPolynomial (Fin 4) ℂ
abbrev Q := MvPolynomial Bool ℂ
noncomputable abbrev q : Q := X false
abbrev B := Localization.Away q

noncomputable def ax : B := algebraMap Q B q
noncomputable def ai : B := IsLocalization.Away.invSelf q
noncomputable def ay : B := algebraMap ℂ B 2 + ai
noncomputable def az : B := ai * ay ^ 2
noncomputable def as_ : B := algebraMap Q B (X true)

lemma ax_ai : ax * ai = 1 := IsLocalization.Away.mul_invSelf q

noncomputable def cylinderMap : A →ₐ[ℂ] B := aeval ![ax, ay, az, as_]

noncomputable abbrev I : Ideal A := RingHom.ker cylinderMap

noncomputable def baseMap : Q →ₐ[ℂ] A := aeval (fun i => if i then X 3 else X 0)

lemma cylinderMap_base (p : Q) : cylinderMap (baseMap p) = algebraMap Q B p := by
  have h : cylinderMap.toRingHom.comp baseMap.toRingHom = algebraMap Q B := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change cylinderMap (baseMap (C r)) = _
      simp [IsScalarTower.algebraMap_apply ℂ Q B]
    · intro i
      cases i <;> simp [baseMap, cylinderMap, ax, as_]
  exact DFunLike.congr_fun h p

lemma cylinderMap_inverse : cylinderMap (X 1 - C 2) = ai := by
  norm_num [cylinderMap, ay]

lemma cylinderMap_surj : Function.Surjective cylinderMap := by
  intro u
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj q u
  refine ⟨baseMap a * (X 1 - C 2)^n, ?_⟩
  rw [map_mul, map_pow, cylinderMap_base, cylinderMap_inverse, ← ha]
  change u * ax ^ n * ai ^ n = u
  rw [mul_assoc, ← mul_pow, ax_ai, one_pow, mul_one]

lemma cylinder_prime : I.IsPrime := by
  letI : IsDomain B := by
    apply IsLocalization.isDomain_of_le_nonZeroDivisors (R := Q) (M := Submonoid.powers q) B
    rintro z ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (MvPolynomial.X_ne_zero false))
  exact RingHom.ker_isPrime cylinderMap

lemma cylinder_smooth : Algebra.Smooth ℂ (A ⧸ I) := by
  letI : Algebra.Smooth ℂ B := by
    letI : Algebra.Smooth ℂ Q := by
      exact ⟨inferInstance, inferInstance⟩
    letI : Algebra.Smooth Q B := Algebra.Smooth.of_isLocalization_Away q
    exact Algebra.Smooth.comp ℂ Q B
  exact Algebra.Smooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective cylinderMap_surj).symm

lemma cylinder_mem (v : Fin 4 → ℂ) :
    v ∈ zeroLocus ℂ I ↔ v 0 * (v 1 - 2) = 1 ∧ v 0 * v 2 = v 1 ^ 2 := by
  rw [mem_zeroLocus_iff]
  constructor
  · intro h
    have h₁ : X 0 * (X 1 - C 2) - 1 ∈ I := by
      change cylinderMap (X 0 * (X 1 - C 2) - 1) = 0
      rw [map_sub, map_mul, cylinderMap_inverse, map_one]
      simp only [cylinderMap, aeval_X, Matrix.cons_val_zero]
      change ax * ai - 1 = 0
      rw [ax_ai, sub_self]
    have h₂ : X 0 * X 2 - X 1 ^ 2 ∈ I := by
      change cylinderMap (X 0 * X 2 - X 1 ^ 2) = 0
      simp only [map_sub, map_mul, map_pow, cylinderMap, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      change ax * (ai * ay ^ 2) - ay ^ 2 = 0
      rw [← mul_assoc, ax_ai, one_mul, sub_self]
    exact ⟨sub_eq_zero.mp (by simpa using h _ h₁), sub_eq_zero.mp (by simpa using h _ h₂)⟩
  · rintro ⟨h₁, h₂⟩ p hp
    let g : Q →+* ℂ := MvPolynomial.eval fun i => if i then v 3 else v 0
    have hx : v 0 ≠ 0 := by
      intro h
      simp [h] at h₁
    have hg : IsUnit (g q) := isUnit_iff_ne_zero.mpr (by simpa [g] using hx)
    let f : B →+* ℂ := IsLocalization.Away.lift q hg
    have f_ax : f ax = v 0 := by
      change f (algebraMap Q B q) = _
      rw [IsLocalization.Away.lift_eq]
      simp [g]
    have f_ai : f ai = v 1 - 2 := by
      apply mul_left_cancel₀ hx
      rw [← f_ax, ← map_mul, ax_ai, map_one, f_ax, h₁]
    have f_base (r : ℂ) : f (algebraMap ℂ B r) = r := by
      rw [IsScalarTower.algebraMap_apply ℂ Q B]
      change f (algebraMap Q B (C r)) = r
      rw [IsLocalization.Away.lift_eq]
      simp [g]
    have f_ay : f ay = v 1 := by simp [ay, f_ai, f_base]
    have f_az : f az = v 2 := by
      apply mul_left_cancel₀ hx
      rw [← f_ax, ← map_mul, az, ← mul_assoc, ax_ai, one_mul, map_pow, f_ay, f_ax, h₂]
    have hf : f.comp cylinderMap.toRingHom = MvPolynomial.eval v := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change f (cylinderMap (C r)) = _
        simpa [cylinderMap] using f_base r
      · intro i
        change f (cylinderMap (X i)) = _
        have f_as : f as_ = v 3 := by
          change f (algebraMap Q B (X true)) = v 3
          rw [IsLocalization.Away.lift_eq]
          simp [g]
        fin_cases i <;>
          first
          | simpa [cylinderMap] using f_ax
          | simpa [cylinderMap] using f_ay
          | simpa [cylinderMap] using f_az
          | simpa [cylinderMap] using f_as
    change cylinderMap p = 0 at hp
    change MvPolynomial.eval v p = 0
    rw [← DFunLike.congr_fun hf p]
    change f (cylinderMap p) = 0
    rw [hp, map_zero]

noncomputable def pointPrime {ι : Type*} (x : ι → ℂ) : PrimeSpectrum (MvPolynomial ι ℂ) :=
  ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime (MvPolynomial.eval x)⟩

lemma open_nonvanishing {ι : Type*} (p : MvPolynomial ι ℂ) :
    @IsOpen _ (affineZariski ι) {x | MvPolynomial.eval x p ≠ 0} := by
  apply isOpen_induced_iff.mpr
  refine ⟨PrimeSpectrum.basicOpen p, PrimeSpectrum.isOpen_basicOpen, ?_⟩
  ext x
  exact PrimeSpectrum.mem_basicOpen p (pointPrime x)

lemma closed_vanishing {ι : Type*} (p : MvPolynomial ι ℂ) :
    @IsClosed _ (affineZariski ι) {x | MvPolynomial.eval x p = 0} := by
  letI : TopologicalSpace (ι → ℂ) := affineZariski ι
  have h := (open_nonvanishing p).isClosed_compl
  simpa only [Set.compl_ofPred, not_not] using h

-- Every prime above the vanishing ideal of a finite set is an evaluation kernel.
lemma finite_dim_lt (S : Set (Fin 4 → ℂ)) (hS : S.Finite) :
    ¬ 1 ≤ algebraicDimension S := by
  classical
  let J := vanishingIdeal ℂ S
  let m := Ideal.Quotient.mk J
  have hmax (P : PrimeSpectrum (A ⧸ J)) : (Ideal.comap m P.asIdeal).IsMaximal := by
    let K := Ideal.comap m P.asIdeal
    haveI : P.asIdeal.IsPrime := P.isPrime
    haveI : K.IsPrime := Ideal.comap_isPrime m P.asIdeal
    have hJK : J ≤ K := by
      intro p hp
      change m p ∈ P.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact P.asIdeal.zero_mem
    have hx : ∃ x ∈ S, RingHom.ker (MvPolynomial.eval x) ≤ K := by
      by_contra hn
      push Not at hn
      have hh : ∀ x : S, ∃ p : A, p ∈ RingHom.ker (MvPolynomial.eval x.val) ∧ p ∉ K := by
        intro x
        exact SetLike.not_le_iff_exists.mp (hn x.val x.property)
      choose p hp hnp using hh
      letI : Fintype S := hS.fintype
      have hprod : (∏ x, p x) ∈ J := by
        apply mem_vanishingIdeal_iff.mpr
        intro x hxS
        rw [map_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ (⟨x, hxS⟩ : S))
        exact hp ⟨x, hxS⟩
      obtain ⟨x, _, hxp⟩ := Ideal.IsPrime.prod_mem_iff.mp (hJK hprod)
      exact hnp x hxp
    obtain ⟨x, _, hx⟩ := hx
    have hsurj : Function.Surjective (MvPolynomial.eval x) := by
      intro z
      exact ⟨C z, eval_C z⟩
    have hm := RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval x) hsurj
    change K.IsMaximal
    rw [← hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hx]
    exact hm
  intro hd
  obtain ⟨P, R, hPR⟩ := Order.one_le_krullDim_iff.mp hd
  have hle : Ideal.comap m P.asIdeal ≤ Ideal.comap m R.asIdeal :=
    fun p hp => hPR.le hp
  haveI : R.asIdeal.IsPrime := R.isPrime
  haveI : (Ideal.comap m R.asIdeal).IsPrime := Ideal.comap_isPrime m R.asIdeal
  have heq := (hmax P).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
  have he := Ideal.comap_injective_of_surjective m Ideal.Quotient.mk_surjective heq
  exact hPR.ne (PrimeSpectrum.ext he)

def line (a b c : ℂ) : Set (Fin 4 → ℂ) := Set.range fun t : ℂ => ![a,b,c,t]

noncomputable def lineMap (a b c : ℂ) : A →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C ![Polynomial.C a, Polynomial.C b, Polynomial.C c, Polynomial.X]

lemma line_eval (a b c t : ℂ) (p : A) :
    (Polynomial.evalRingHom t) (lineMap a b c p) = MvPolynomial.eval ![a,b,c,t] p := by
  have h : (Polynomial.evalRingHom t).comp (lineMap a b c) =
      MvPolynomial.eval ![a,b,c,t] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [lineMap]
    · intro i
      fin_cases i <;> simp [lineMap]
  exact DFunLike.congr_fun h p

lemma line_open_finite (a b c : ℂ) (U : Set (Fin 4 → ℂ))
    (hU : @IsOpen _ (affineZariski _) U) (hne : (line a b c ∩ U).Nonempty) :
    {t : ℂ | ![a,b,c,t] ∉ U}.Finite := by
  letI : TopologicalSpace (Fin 4 → ℂ) := affineZariski _
  obtain ⟨x, ⟨t, rfl⟩, hx⟩ := hne
  obtain ⟨F, hF, hFU⟩ := isClosed_induced_iff.mp hU.isClosed_compl
  obtain ⟨ps, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus F).mp hF
  change pointPrime ⁻¹' PrimeSpectrum.zeroLocus ps = Uᶜ at hFU
  have ht : pointPrime ![a,b,c,t] ∉ PrimeSpectrum.zeroLocus ps := by
    intro ht
    change ![a,b,c,t] ∈ pointPrime ⁻¹' PrimeSpectrum.zeroLocus ps at ht
    rw [hFU] at ht
    exact ht hx
  rw [PrimeSpectrum.mem_zeroLocus] at ht
  obtain ⟨p, hp, hpt⟩ := Set.not_subset.mp ht
  change MvPolynomial.eval ![a,b,c,t] p ≠ 0 at hpt
  have hp0 : lineMap a b c p ≠ 0 := by
    intro he
    apply hpt
    rw [← line_eval, he, map_zero]
  apply (Polynomial.finite_setOfPred_isRoot hp0).subset
  intro s hs
  have hmem : pointPrime ![a,b,c,s] ∈ PrimeSpectrum.zeroLocus ps := by
    change ![a,b,c,s] ∈ pointPrime ⁻¹' PrimeSpectrum.zeroLocus ps
    rw [hFU]
    exact hs
  have he : MvPolynomial.eval ![a,b,c,s] p = 0 :=
    (PrimeSpectrum.mem_zeroLocus _ _).mp hmem hp
  change (Polynomial.evalRingHom s) (lineMap a b c p) = 0
  rwa [line_eval]

lemma line_irreducible (a b c : ℂ) : @IsIrreducible _ (affineZariski _) (line a b c) := by
  letI : TopologicalSpace (Fin 4 → ℂ) := affineZariski _
  refine ⟨⟨![a,b,c,0], ⟨0, rfl⟩⟩, ?_⟩
  intro U V hU hV hUn hVn
  have hfin := (line_open_finite a b c U hU hUn).union (line_open_finite a b c V hV hVn)
  have hinf : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
  obtain ⟨t, _, ht⟩ := (hinf.sdiff hfin).nonempty
  exact ⟨![a,b,c,t], ⟨t, rfl⟩,
    not_not.mp (fun h => ht (Or.inl h)), not_not.mp (fun h => ht (Or.inr h))⟩

-- Restriction to a line and evaluation at its origin give a strict chain of primes.
lemma line_positive {S : Set (Fin 4 → ℂ)} {a b c : ℂ} (hS : line a b c ⊆ S) :
    1 ≤ algebraicDimension S := by
  let J := vanishingIdeal ℂ S
  have hf : ∀ p ∈ J, lineMap a b c p = 0 := by
    intro p hp
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_univ.mono
    intro t _
    change (Polynomial.evalRingHom t) (lineMap a b c p) = 0
    rw [line_eval]
    exact mem_vanishingIdeal_iff.mp hp _ (hS ⟨t, rfl⟩)
  let f := Ideal.Quotient.lift J (lineMap a b c) hf
  let g := (Polynomial.evalRingHom (0 : ℂ)).comp f
  let P : PrimeSpectrum (A ⧸ J) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  let R : PrimeSpectrum (A ⧸ J) := ⟨RingHom.ker g, RingHom.ker_isPrime g⟩
  apply Order.one_le_krullDim_iff.mpr
  refine ⟨P, R, lt_of_le_of_ne ?_ ?_⟩
  · intro p hp
    change f p = 0 at hp
    change Polynomial.evalRingHom 0 (f p) = 0
    rw [hp, map_zero]
  · intro h
    let p : A ⧸ J := Ideal.Quotient.mk J (X 3)
    have hR : p ∈ R.asIdeal := by
      change Polynomial.evalRingHom 0 (f p) = 0
      simp [f, p, lineMap]
    have hP : p ∈ P.asIdeal := h ▸ hR
    change f p = 0 at hP
    exact (Polynomial.X_ne_zero (R := ℂ)) (by simpa [f, p, lineMap] using hP)

abbrev V := Fin 4 → ℂ

noncomputable def projection (u v : ℂ) : V →ₗ[ℂ] ℂ × ℂ where
  toFun w := (u * w 0 + v * w 1, w 3)
  map_add' w w' := by
    apply Prod.ext
    · change u * (w 0 + w' 0) + v * (w 1 + w' 1) = _
      change _ = (u * w 0 + v * w 1) + (u * w' 0 + v * w' 1)
      ring
    · rfl
  map_smul' t w := by
    apply Prod.ext
    · change u * (t * w 0) + v * (t * w 1) = t * (u * w 0 + v * w 1)
      ring
    · rfl

def surjProj (u v : ℂ) (L : Gr 2 4) : Prop :=
  Function.Surjective ((projection u v).comp L.val.subtype)

noncomputable def minorPoly (u v : ℂ) : MvPolynomial (Fin 2 × Fin 4) ℂ :=
  (C u * X (0,0) + C v * X (0,1)) * X (1,3) -
    (C u * X (1,0) + C v * X (1,1)) * X (0,3)

-- The projection is surjective exactly when its minor on a row frame is nonzero.
lemma frame_chart (u v : ℂ) (a : Fin 2 × Fin 4 → ℂ) (ha : Module.finrank ℂ (rowSpan a) = 2) :
    surjProj u v ⟨rowSpan a, ha⟩ ↔ MvPolynomial.eval a (minorPoly u v) ≠ 0 := by
  let row : Fin 2 → V := fun i j => a (i,j)
  have heq : rowSpan a = Submodule.span ℂ {row 0, row 1} := by
    unfold rowSpan
    congr 1
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [row]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  let f := projection u v
  have hf : surjProj u v ⟨rowSpan a, ha⟩ ↔
      ∀ p : ℂ × ℂ, ∃ s t : ℂ, s • f (row 0) + t • f (row 1) = p := by
    constructor
    · intro h p
      obtain ⟨⟨w,hw⟩, hp⟩ := h p
      change w ∈ rowSpan a at hw
      rw [heq, Submodule.mem_span_pair] at hw
      obtain ⟨s,t,rfl⟩ := hw
      refine ⟨s,t,?_⟩
      change f (s • row 0 + t • row 1) = p at hp
      simpa only [map_add, map_smul] using hp
    · intro h p
      obtain ⟨s,t,hst⟩ := h p
      refine ⟨⟨s • row 0 + t • row 1, ?_⟩, ?_⟩
      · change s • row 0 + t • row 1 ∈ rowSpan a
        rw [heq, Submodule.mem_span_pair]
        exact ⟨s,t,rfl⟩
      · change f (s • row 0 + t • row 1) = p
        simpa only [map_add, map_smul] using hst
  let x := (f (row 0)).1
  let y := (f (row 1)).1
  let s := (f (row 0)).2
  let t := (f (row 1)).2
  have hp : MvPolynomial.eval a (minorPoly u v) = x*t-y*s := by
    simp [minorPoly]
    rfl
  rw [hf, hp]
  constructor
  · intro h hdet
    obtain ⟨i,j,hij⟩ := h (1,0)
    obtain ⟨k,l,hkl⟩ := h (0,1)
    have h₁ : i*x+j*y = 1 := congrArg Prod.fst hij
    have h₂ : i*s+j*t = 0 := congrArg Prod.snd hij
    have h₃ : k*x+l*y = 0 := congrArg Prod.fst hkl
    have h₄ : k*s+l*t = 1 := congrArg Prod.snd hkl
    have hh : (i*x+j*y)*(k*s+l*t) - (k*x+l*y)*(i*s+j*t) = 1 := by
      rw [h₁,h₂,h₃,h₄]
      ring
    have he : (i*x+j*y)*(k*s+l*t) - (k*x+l*y)*(i*s+j*t) = (i*l-j*k)*(x*t-y*s) := by
      ring
    rw [he,hdet,mul_zero] at hh
    exact zero_ne_one hh
  · intro hdet ⟨p,q⟩
    refine ⟨(p*t-y*q)/(x*t-y*s), (x*q-p*s)/(x*t-y*s), ?_⟩
    apply Prod.ext
    · change (p*t-y*q)/(x*t-y*s)*x + (x*q-p*s)/(x*t-y*s)*y = p
      calc
        _ = ((p*t-y*q)*x + (x*q-p*s)*y)/(x*t-y*s) := by
          simp only [div_eq_mul_inv]
          ring
        _ = p := (div_eq_iff hdet).mpr (by ring)
    · change (p*t-y*q)/(x*t-y*s)*s + (x*q-p*s)/(x*t-y*s)*t = q
      calc
        _ = ((p*t-y*q)*s + (x*q-p*s)*t)/(x*t-y*s) := by
          simp only [div_eq_mul_inv]
          ring
        _ = q := (div_eq_iff hdet).mpr (by ring)

noncomputable def planeMap (b c d e : ℂ) : ℂ × ℂ →ₗ[ℂ] V where
  toFun p := ![p.1, b * p.1 + d * p.2, c * p.1 + e * p.2, p.2]
  map_add' p q := by
    funext j
    fin_cases j <;> simp <;> ring
  map_smul' t p := by
    funext j
    fin_cases j <;> simp <;> ring

lemma planeMap_inj (b c d e : ℂ) : Function.Injective (planeMap b c d e) := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 3)

noncomputable def plane (b c d e : ℂ) : Gr 2 4 :=
  ⟨(planeMap b c d e).range, by
    rw [LinearMap.finrank_range_of_inj (planeMap_inj b c d e), Module.finrank_prod]
    simp⟩

lemma mem_plane (b c d e : ℂ) (w : V) :
    w ∈ (plane b c d e).val ↔
      w 1 = b * w 0 + d * w 3 ∧ w 2 = c * w 0 + e * w 3 := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨(w 0, w 3), ?_⟩
    funext j
    fin_cases j
    · rfl
    · exact h₁.symm
    · exact h₂.symm
    · rfl

lemma surjProj_plane (u v b c d e : ℂ) :
    surjProj u v (plane b c d e) ↔ u + v*b ≠ 0 := by
  constructor
  · intro h hz
    obtain ⟨⟨w,hw⟩, hp⟩ := h (1,0)
    change (u*w 0+v*w 1, w 3) = ((1 : ℂ), (0 : ℂ)) at hp
    have hp₁ : u*w 0+v*w 1 = 1 := congrArg Prod.fst hp
    have hp₂ : w 3 = 0 := congrArg Prod.snd hp
    rw [(mem_plane _ _ _ _ _).mp hw |>.1, hp₂, mul_zero, add_zero] at hp₁
    have he : u*w 0+v*(b*w 0) = (u+v*b)*w 0 := by ring
    rw [he,hz,zero_mul] at hp₁
    exact zero_ne_one hp₁
  · intro hz p
    let x := (p.1-v*d*p.2)/(u+v*b)
    let w := planeMap b c d e (x,p.2)
    refine ⟨⟨w, ⟨(x,p.2),rfl⟩⟩, ?_⟩
    apply Prod.ext
    · change u*x+v*(b*x+d*p.2) = p.1
      have he : (u+v*b)*x = p.1-v*d*p.2 := by
        dsimp [x]
        field_simp
      linear_combination he
    · rfl

lemma chart_plane (L : Gr 2 4) (h : surjProj 1 0 L) :
    ∃ b c d e : ℂ, L = plane b c d e := by
  let f := (projection 1 0).comp L.val.subtype
  have hf (w : L.val) : f w = (w.val 0, w.val 3) := by
    change (1 * w.val 0 + 0 * w.val 1, w.val 3) = _
    simp
  have hinj : Function.Injective f := by
    have he : Module.finrank ℂ L.val = Module.finrank ℂ (ℂ × ℂ) := by
      rw [L.property, Module.finrank_prod]
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr h
  obtain ⟨r, hr⟩ := h (1,0)
  obtain ⟨s, hs⟩ := h (0,1)
  change f r = (1,0) at hr
  change f s = (0,1) at hs
  have hr₀ : r.val 0 = 1 := congrArg Prod.fst (hf r ▸ hr)
  have hr₃ : r.val 3 = 0 := congrArg Prod.snd (hf r ▸ hr)
  have hs₀ : s.val 0 = 0 := congrArg Prod.fst (hf s ▸ hs)
  have hs₃ : s.val 3 = 1 := congrArg Prod.snd (hf s ▸ hs)
  refine ⟨r.val 1,r.val 2,s.val 1,s.val 2,Subtype.ext ?_⟩
  ext w
  rw [mem_plane]
  have hlin (x z : ℂ) : f (x • r + z • s) = (x,z) := by
    rw [map_add, map_smul, map_smul, hr, hs]
    apply Prod.ext <;> simp
  constructor
  · intro hw
    let a : L.val := ⟨w,hw⟩
    have hwa : w 0 • r + w 3 • s = a := hinj ((hlin _ _).trans (hf a).symm)
    have hwa' (j : Fin 4) : w 0 * r.val j + w 3 * s.val j = w j :=
      congrFun (congrArg Subtype.val hwa) j
    exact ⟨by linear_combination -(hwa' 1), by linear_combination -(hwa' 2)⟩
  · rintro ⟨h₁,h₂⟩
    let a : L.val := w 0 • r + w 3 • s
    have hwa : a.val = w := by
      funext j
      change w 0 * r.val j + w 3 * s.val j = w j
      fin_cases j
      · change w 0 * r.val 0 + w 3 * s.val 0 = w 0
        simp [hr₀,hs₀]
      · change w 0 * r.val 1 + w 3 * s.val 1 = w 1
        linear_combination -h₁
      · change w 0 * r.val 2 + w 3 * s.val 2 = w 2
        linear_combination -h₂
      · change w 0 * r.val 3 + w 3 * s.val 3 = w 3
        simp [hr₃,hs₃]
    exact hwa ▸ a.property

abbrev sectionOf (L : Gr 2 4) : Set V := linearSection (zeroLocus ℂ I) L

lemma section_mem (b c d e : ℂ) (w : V) :
    w ∈ sectionOf (plane b c d e) ↔
      w 1 = b*w 0+d*w 3 ∧ w 2 = c*w 0+e*w 3 ∧
        w 0*(w 1-2) = 1 ∧ w 0*w 2 = w 1^2 := by
  change (w ∈ (plane b c d e).val ∧ w ∈ zeroLocus ℂ I) ↔ _
  rw [mem_plane, cylinder_mem]
  tauto

lemma quadratic_finite (a b c : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    {t : ℂ | a*t^2+b*t+c = 0}.Finite := by
  let p : Polynomial ℂ :=
    Polynomial.C a * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp : p ≠ 0 := by
    intro hz
    rcases h with ha | hb
    · have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff 2) hz
      apply ha
      simpa [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C] using hcoeff
    · have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff 1) hz
      apply hb
      simpa [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C] using hcoeff
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro t ht
  simpa [Polynomial.IsRoot, p] using ht

-- When d or e is nonzero, s/x takes finitely many values, each with a finite fiber.
lemma finite_nonvertical (b c d e : ℂ) (hde : d ≠ 0 ∨ e ≠ 0) :
    (sectionOf (plane b c d e)).Finite := by
  let S := sectionOf (plane b c d e)
  let r : V → ℂ := fun w => w 3 / w 0
  have hx (w : V) (hw : w ∈ S) : w 0 ≠ 0 := by
    have hh := ((section_mem _ _ _ _ _).mp hw).2.2.1
    intro hz
    simp [hz] at hh
  have hy (w : V) (hw : w ∈ S) (t : ℂ) (ht : r w = t) :
      w 1 = (b+d*t)*w 0 := by
    have hz : w 3 = t * w 0 := (div_eq_iff (hx w hw)).mp ht
    rw [((section_mem _ _ _ _ _).mp hw).1,hz]
    ring
  have hz (w : V) (hw : w ∈ S) (t : ℂ) (ht : r w = t) :
      w 2 = (c+e*t)*w 0 := by
    have h₃ : w 3 = t * w 0 := (div_eq_iff (hx w hw)).mp ht
    rw [((section_mem _ _ _ _ _).mp hw).2.1,h₃]
    ring
  apply Set.Finite.of_finite_fibers r
  · have hcoeff : d^2 ≠ 0 ∨ 2*b*d-e ≠ 0 := by
      by_cases hd : d = 0
      · right
        simpa [hd] using hde.resolve_left (not_not_intro hd)
      · exact Or.inl (pow_ne_zero 2 hd)
    apply (quadratic_finite (d^2) (2*b*d-e) (b^2-c) hcoeff).subset
    rintro t ⟨w,hw,ht⟩
    have h := ((section_mem _ _ _ _ _).mp hw).2.2.2
    rw [hy w hw t ht,hz w hw t ht] at h
    have hzero : (w 0)^2 * (d^2*t^2+(2*b*d-e)*t+(b^2-c)) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 (hx w hw))
  · intro t _
    apply Set.Finite.of_finite_image (f := fun w : V => w 0)
    · apply (quadratic_finite (b+d*t) (-2) (-1) (Or.inr (by norm_num))).subset
      rintro x ⟨w,⟨hw,ht⟩,rfl⟩
      change r w = t at ht
      have h := ((section_mem _ _ _ _ _).mp hw).2.2.1
      rw [hy w hw t ht] at h
      change (b+d*t)*(w 0)^2 + (-2)*w 0 + (-1) = 0
      linear_combination h
    · intro w hw w' hw' h₀
      have ht : r w = t := hw.2
      have ht' : r w' = t := hw'.2
      have h₃ : w 3 = t * w 0 := (div_eq_iff (hx w hw.1)).mp ht
      have h₃' : w' 3 = t * w' 0 := (div_eq_iff (hx w' hw'.1)).mp ht'
      change w 0 = w' 0 at h₀
      funext j
      fin_cases j
      · exact h₀
      · exact (hy w hw.1 t ht).trans (h₀ ▸ (hy w' hw'.1 t ht')).symm
      · exact (hz w hw.1 t ht).trans (h₀ ▸ (hz w' hw'.1 t ht')).symm
      · exact h₃.trans (h₀ ▸ h₃').symm

lemma vertical_of_positive (b c d e : ℂ)
    (h : 1 ≤ algebraicDimension (sectionOf (plane b c d e))) :
    d = 0 ∧ e = 0 ∧ c = b^2 := by
  have hde : ¬ (d ≠ 0 ∨ e ≠ 0) := fun hn =>
    finite_dim_lt _ (finite_nonvertical b c d e hn) h
  have hd : d = 0 := not_not.mp (fun h => hde (Or.inl h))
  have he : e = 0 := not_not.mp (fun h => hde (Or.inr h))
  refine ⟨hd,he,?_⟩
  have hne : (sectionOf (plane b c d e)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    exact finite_dim_lt _ (hn.symm ▸ Set.finite_empty) h
  obtain ⟨w,hw⟩ := hne
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (section_mem _ _ _ _ _).mp hw
  have h₀ : w 0 ≠ 0 := by
    intro hz
    simp [hz] at h₃
  simp only [hd,he,zero_mul,add_zero] at h₁ h₂
  rw [h₁,h₂] at h₄
  have hzero : (w 0)^2 * (c-b^2) = 0 := by linear_combination h₄
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 h₀))

lemma line_in_vertical (b a : ℂ) (h : a*(b*a-2)=1) :
    line a (b*a) (b^2*a) ⊆ sectionOf (plane b (b^2) 0 0) := by
  rintro w ⟨t,rfl⟩
  apply (section_mem _ _ _ _ _).mpr
  change b*a = b*a+0*t ∧ b^2*a = b^2*a+0*t ∧ a*(b*a-2)=1 ∧ a*(b^2*a)=(b*a)^2
  exact ⟨by ring, by ring, h, by ring⟩

lemma good_section : sectionOf (plane (-1) ((-1 : ℂ)^2) 0 0) = line (-1) 1 (-1) := by
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨h₁,h₂,h₃,-⟩ := (section_mem _ _ _ _ _).mp hw
    simp only [zero_mul,add_zero] at h₁ h₂
    rw [h₁] at h₃
    have hh : (w 0 + 1)*(w 0 + 1) = 0 := by linear_combination -h₃
    have h₀ : w 0 = -1 := by
      have hz := (mul_eq_zero.mp hh).elim id id
      linear_combination hz
    refine ⟨w 3, ?_⟩
    funext j
    fin_cases j
    · exact h₀.symm
    · change 1 = w 1
      rw [h₁,h₀]
      norm_num
    · change -1 = w 2
      rw [h₂,h₀]
      norm_num
    · rfl
  · have h := line_in_vertical (-1) (-1) (by norm_num)
    simpa using h

-- Away from b = 0 and b = -1 the two roots give disjoint vertical lines.
lemma bad_section (b : ℂ) (hb : b ≠ 0) (hb' : 1+b ≠ 0) :
    ¬ @IsIrreducible _ (affineZariski _) (sectionOf (plane b (b^2) 0 0)) := by
  letI : TopologicalSpace V := affineZariski _
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (b+1) (n := 2) (by decide)
  have hz₀ : z ≠ 0 := by
    intro he
    apply hb'
    rw [add_comm]
    simpa [he] using hz.symm
  let a := (1+z)/b
  let a' := (1-z)/b
  have ha : b*a = 1+z := by dsimp [a]; field_simp
  have ha' : b*a' = 1-z := by dsimp [a']; field_simp
  have hr : a*(b*a-2) = 1 := by
    apply mul_left_cancel₀ hb
    rw [← mul_assoc,ha,mul_one]
    linear_combination hz
  have hr' : a'*(b*a'-2) = 1 := by
    apply mul_left_cancel₀ hb
    rw [← mul_assoc,ha',mul_one]
    linear_combination hz
  have hneq : a ≠ a' := by
    intro he
    rw [he,ha'] at ha
    apply hz₀
    linear_combination -(1/2 : ℂ)*ha
  let U : Set V := {w | MvPolynomial.eval w (X 0-C a) ≠ 0}
  let T : Set V := {w | MvPolynomial.eval w (X 0-C a') ≠ 0}
  have hU : IsOpen U := open_nonvanishing _
  have hT : IsOpen T := open_nonvanishing _
  have hUn : (sectionOf (plane b (b^2) 0 0) ∩ U).Nonempty := by
    refine ⟨![a',b*a',b^2*a',0], line_in_vertical b a' hr' ⟨0,rfl⟩, ?_⟩
    change MvPolynomial.eval ![a',b*a',b^2*a',0] (X 0-C a) ≠ 0
    simpa [sub_ne_zero] using hneq.symm
  have hTn : (sectionOf (plane b (b^2) 0 0) ∩ T).Nonempty := by
    refine ⟨![a,b*a,b^2*a,0], line_in_vertical b a hr ⟨0,rfl⟩, ?_⟩
    change MvPolynomial.eval ![a,b*a,b^2*a,0] (X 0-C a') ≠ 0
    simpa [sub_ne_zero] using hneq
  intro hirr
  obtain ⟨w,hw,hwU,hwT⟩ := hirr.2 U T hU hT hUn hTn
  obtain ⟨h₁,-,h₃,-⟩ := (section_mem _ _ _ _ _).mp hw
  simp only [zero_mul,add_zero] at h₁
  rw [h₁] at h₃
  have hprod : (b*w 0-(1+z))*(b*w 0-(1-z)) = 0 := by
    linear_combination b*h₃-hz
  rcases mul_eq_zero.mp hprod with hp | hp
  · have hwa : w 0 = a := by
      apply mul_left_cancel₀ hb
      rw [ha]
      exact sub_eq_zero.mp hp
    apply hwU
    simp [hwa]
  · have hwa : w 0 = a' := by
      apply mul_left_cancel₀ hb
      rw [ha']
      exact sub_eq_zero.mp hp
    apply hwT
    simp [hwa]

def badOpen : Set (Gr 2 4) :=
  {L | surjProj 1 0 L ∧ surjProj 0 1 L ∧ surjProj 1 1 L}

lemma surjProj_open (u v : ℂ) :
    @IsOpen _ (grassmannianZariski 2 4) {L | surjProj u v L} := by
  letI : TopologicalSpace (Fin 2 × Fin 4 → ℂ) := affineZariski _
  apply isOpen_coinduced.mpr
  convert (open_nonvanishing (minorPoly u v)).preimage continuous_subtype_val using 1
  ext a
  exact frame_chart u v a.val a.property

lemma badOpen_open : @IsOpen _ (grassmannianZariski 2 4) badOpen := by
  letI : TopologicalSpace (Gr 2 4) := grassmannianZariski 2 4
  exact (surjProj_open 1 0).inter ((surjProj_open 0 1).inter (surjProj_open 1 1))

lemma badOpen_bad {L : Gr 2 4} (hL : L ∈ badOpen)
    (hd : 1 ≤ algebraicDimension (sectionOf L)) :
    ¬ @IsIrreducible _ (affineZariski _) (sectionOf L) := by
  obtain ⟨h₀,h₁,h₂⟩ := hL
  obtain ⟨b,c,d,e,rfl⟩ := chart_plane L h₀
  obtain ⟨rfl,rfl,rfl⟩ := vertical_of_positive b c d e hd
  apply bad_section
  · simpa using (surjProj_plane 0 1 b (b^2) 0 0).mp h₁
  · simpa using (surjProj_plane 1 1 b (b^2) 0 0).mp h₂

end MO225190

open OMA.S_mo_225190 MO225190

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225190.main) := by
  intro h
  have gh := h 2 4 I cylinder_prime cylinder_smooth
  letI : TopologicalSpace MO225190.V := affineZariski _
  letI : TopologicalSpace (Gr 2 4) := grassmannianZariski 2 4
  let Z : Set (Gr 2 4) := {L | 1 ≤ algebraicDimension (MO225190.sectionOf L)}
  have hgood : ∃ L : Z, IsIrreducible (MO225190.sectionOf L.val) := by
    let L := MO225190.plane (-1) ((-1 : ℂ)^2) 0 0
    have hd : 1 ≤ algebraicDimension (MO225190.sectionOf L) := by
      change 1 ≤ algebraicDimension (MO225190.sectionOf (MO225190.plane (-1) ((-1 : ℂ)^2) 0 0))
      rw [MO225190.good_section]
      exact MO225190.line_positive (fun _ hw => hw)
    refine ⟨⟨L,hd⟩, ?_⟩
    change IsIrreducible (MO225190.sectionOf (MO225190.plane (-1) ((-1 : ℂ)^2) 0 0))
    rw [MO225190.good_section]
    exact MO225190.line_irreducible _ _ _
  obtain ⟨U, _, hU, hgoodU⟩ := gh hgood
  let T : Set Z := Subtype.val ⁻¹' MO225190.badOpen
  have hT : IsOpen T := MO225190.badOpen_open.preimage continuous_subtype_val
  have hTne : T.Nonempty := by
    have hd : 1 ≤ algebraicDimension (MO225190.sectionOf (MO225190.plane 3 (3^2) 0 0)) :=
      MO225190.line_positive (MO225190.line_in_vertical 3 1 (by norm_num))
    refine ⟨⟨MO225190.plane 3 (3^2) 0 0, hd⟩, ?_⟩
    change surjProj 1 0 _ ∧ surjProj 0 1 _ ∧ surjProj 1 1 _
    refine ⟨(MO225190.surjProj_plane _ _ _ _ _ _).mpr (by norm_num),
      (MO225190.surjProj_plane _ _ _ _ _ _).mpr (by norm_num),
      (MO225190.surjProj_plane _ _ _ _ _ _).mpr (by norm_num)⟩
  obtain ⟨L, hLU, hLT⟩ := hU.exists_mem_open hT hTne
  exact MO225190.badOpen_bad hLT L.property (hgoodU L hLU)
