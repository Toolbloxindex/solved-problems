module

public import OriginalClaim

@[expose] public section

namespace OMA.Mo300755

noncomputable section
lemma regularLocal_from_away {D : Type*} [CommRing D] (a : D)
    [IsRegularRing (Localization.Away a)] (p : Ideal D) [p.IsPrime] (ha : a ∉ p) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  let S := Localization.Away a
  let q := Ideal.map (algebraMap D S) p
  have hd : Disjoint (↑(Submonoid.powers a) : Set D) (↑p : Set D) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨n, rfl⟩ hn
    exact ha (Ideal.IsPrime.mem_of_pow_mem inferInstance n hn)
  have hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) S p inferInstance hd
  letI := hq
  have hqp : Ideal.comap (algebraMap D S) q = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) S inferInstance hd
  let T := Localization.AtPrime q
  letI : IsLocalization.AtPrime T p := by
    have hc : (Ideal.comap (algebraMap D S) q).primeCompl = p.primeCompl := by
      ext x
      change (x ∉ Ideal.comap (algebraMap D S) q) ↔ x ∉ p
      rw [hqp]
    change IsLocalization p.primeCompl T
    rw [← hc]
    exact IsLocalization.isLocalization_atPrime_localization_atPrime (Submonoid.powers a) q
  letI : IsRegularLocalRing T := IsRegularRing.isRegularLocalRing_localization q
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv p.primeCompl T
    (Localization.AtPrime p)).toRingEquiv

lemma regular_away {D : Type*} [CommRing D] [IsRegularRing D] (a : D) :
    IsRegularRing (Localization.Away a) := by
  refine ⟨?_⟩
  intro p hp
  let S := Localization.Away a
  let q := Ideal.comap (algebraMap D S) p
  letI : q.IsPrime := Ideal.comap_isPrime (algebraMap D S) p
  letI : IsLocalization.AtPrime (Localization.AtPrime p) q :=
    IsLocalization.isLocalization_atPrime_localization_atPrime (Submonoid.powers a) p
  letI : IsRegularLocalRing (Localization.AtPrime q) :=
    IsRegularRing.isRegularLocalRing_localization q
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime q) (Localization.AtPrime p)).toRingEquiv

abbrev R := MvPolynomial (Fin 3) ℝ

def coord (i : Fin 3) : R := MvPolynomial.X i

def divisor : R := coord 0 ^ 2 + coord 1 ^ 2 + coord 2 ^ 2 - coord 0

def J : Ideal R := Ideal.span {divisor}

abbrev D := R ⧸ J
def dq (i : Fin 3) : D := Ideal.Quotient.mk J (coord i)

lemma dq_rel : dq 0 ^ 2 + dq 1 ^ 2 + dq 2 ^ 2 = dq 0 := by
  have h : Ideal.Quotient.mk J divisor = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa [divisor, dq, sub_eq_zero] using h

abbrev U := MvPolynomial (Fin 2) ℝ

def uv (i : Fin 2) : U := MvPolynomial.X i

def denom : U := 1 + uv 0 ^ 2 + uv 1 ^ 2

abbrev L := Localization.Away denom

def k : L := IsLocalization.Away.invSelf denom

lemma k_spec : (algebraMap U L) denom * k = 1 :=
  IsLocalization.Away.mul_invSelf denom

def qx (flip : Bool) : D := if flip then 1 - dq 0 else dq 0

lemma qx_rel (flip : Bool) : qx flip ^ 2 + dq 1 ^ 2 + dq 2 ^ 2 = qx flip := by
  cases flip
  · exact dq_rel
  · simp only [qx, ↓reduceIte]
    linear_combination dq_rel

def toL0 (flip : Bool) : R →+* L :=
  MvPolynomial.eval₂Hom ((algebraMap U L).comp MvPolynomial.C)
    (![if flip then 1 - k else k, (algebraMap U L) (uv 0) * k, (algebraMap U L) (uv 1) * k])

lemma toL0_divisor (flip : Bool) : toL0 flip divisor = 0 := by
  have h := k_spec
  simp only [denom, map_add, map_one, map_pow] at h
  cases flip <;>
    simp [toL0, divisor, coord] <;> linear_combination k * h

def toL (flip : Bool) : D →+* L :=
  Ideal.Quotient.lift J (toL0 flip) (by
    intro x hx
    apply Ideal.mem_span_singleton.mp at hx
    obtain ⟨a, rfl⟩ := hx
    simp [toL0_divisor])

lemma toL_dq0 (flip : Bool) : toL flip (dq 0) = if flip then 1 - k else k := by
  simp [toL, dq, toL0, coord]

lemma toL_dq1 (flip : Bool) : toL flip (dq 1) = (algebraMap U L) (uv 0) * k := by
  simp [toL, dq, toL0, coord]

lemma toL_dq2 (flip : Bool) : toL flip (dq 2) = (algebraMap U L) (uv 1) * k := by
  simp [toL, dq, toL0, coord]

lemma toL_qx (flip : Bool) : toL flip (qx flip) = k := by
  cases flip <;> simp [qx, toL_dq0]

abbrev Chart (flip : Bool) := Localization.Away (qx flip)

def chartMap (flip : Bool) : Chart flip →+* L :=
  IsLocalization.Away.lift (qx flip) (g := toL flip) (by
    rw [toL_qx]
    exact IsUnit.of_mul_eq_one_right _ k_spec)

def fromU (flip : Bool) : U →+* Chart flip :=
  MvPolynomial.eval₂Hom ((algebraMap D (Chart flip)).comp ((Ideal.Quotient.mk J).comp MvPolynomial.C))
    (![algebraMap D (Chart flip) (dq 1) * IsLocalization.Away.invSelf (qx flip),
       algebraMap D (Chart flip) (dq 2) * IsLocalization.Away.invSelf (qx flip)])

lemma fromU_denom (flip : Bool) : fromU flip denom * algebraMap D (Chart flip) (qx flip) = 1 := by
  let g := algebraMap D (Chart flip)
  let x := g (qx flip)
  let i : Chart flip := IsLocalization.Away.invSelf (qx flip)
  have hi : x * i = 1 := IsLocalization.Away.mul_invSelf _
  have hx : x ^ 2 + g (dq 1) ^ 2 + g (dq 2) ^ 2 = x := by
    simpa only [map_add, map_pow] using congrArg g (qx_rel flip)
  change fromU flip denom * x = 1
  simp [fromU, denom, uv]
  change (1 + (g (dq 1) * i) ^ 2 + (g (dq 2) * i) ^ 2) * x = 1
  calc
    _ = (x ^ 2 + g (dq 1) ^ 2 + g (dq 2) ^ 2) * i := by
      linear_combination ((g (dq 1) ^ 2 + g (dq 2) ^ 2) * i - x) * hi
    _ = 1 := by rw [hx, hi]

def invChart (flip : Bool) : L →+* Chart flip :=
  IsLocalization.Away.lift denom (g := fromU flip) (IsUnit.of_mul_eq_one _ (fromU_denom flip))

lemma map_invSelf {F S T : Type*} [CommRing F] [CommRing S] [CommRing T] [Algebra F S]
    (x : F) [IsLocalization.Away x S] (g : S →+* T) (y : T)
    (hy : g (algebraMap F S x) * y = 1) :
    g (IsLocalization.Away.invSelf x) = y := by
  have h : g (algebraMap F S x) * g (IsLocalization.Away.invSelf x) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  calc
    _ = (g (algebraMap F S x) * y) * g (IsLocalization.Away.invSelf x) := by rw [hy, one_mul]
    _ = (g (algebraMap F S x) * g (IsLocalization.Away.invSelf x)) * y := by ring
    _ = y := by rw [h, one_mul]

lemma invChart_k (flip : Bool) : invChart flip k = algebraMap D (Chart flip) (qx flip) := by
  apply map_invSelf
  rw [invChart, IsLocalization.Away.lift_eq]
  exact fromU_denom flip

lemma chartMap_inv (flip : Bool) :
    chartMap flip (IsLocalization.Away.invSelf (qx flip)) = algebraMap U L denom := by
  apply map_invSelf
  rw [chartMap, IsLocalization.Away.lift_eq, toL_qx, mul_comm]
  exact k_spec

lemma chart_right (flip : Bool) : (chartMap flip).comp (invChart flip) = RingHom.id L := by
  apply IsLocalization.ringHom_ext (Submonoid.powers denom)
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [invChart, chartMap, fromU, toL, toL0]
  · intro i
    change chartMap flip (invChart flip (algebraMap U L (uv i))) = algebraMap U L (uv i)
    simp only [invChart, IsLocalization.Away.lift_eq]
    fin_cases i
    · change chartMap flip (fromU flip (uv 0)) = algebraMap U L (uv 0)
      have h : fromU flip (uv 0) = algebraMap D (Chart flip) (dq 1) *
          IsLocalization.Away.invSelf (qx flip) := by simp [fromU, uv]
      rw [h, map_mul, chartMap_inv]
      rw [show chartMap flip (algebraMap D (Chart flip) (dq 1)) = toL flip (dq 1) from
        IsLocalization.Away.lift_eq _ _ _]
      rw [toL_dq1, mul_assoc, mul_comm k, k_spec, mul_one]
    · change chartMap flip (fromU flip (uv 1)) = algebraMap U L (uv 1)
      have h : fromU flip (uv 1) = algebraMap D (Chart flip) (dq 2) *
          IsLocalization.Away.invSelf (qx flip) := by simp [fromU, uv]
      rw [h, map_mul, chartMap_inv]
      rw [show chartMap flip (algebraMap D (Chart flip) (dq 2)) = toL flip (dq 2) from
        IsLocalization.Away.lift_eq _ _ _]
      rw [toL_dq2, mul_assoc, mul_comm k, k_spec, mul_one]

lemma chart_left (flip : Bool) : (invChart flip).comp (chartMap flip) = RingHom.id (Chart flip) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (qx flip))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [chartMap, toL, toL0, invChart, fromU]
  · intro i
    change invChart flip (chartMap flip (algebraMap D (Chart flip) (dq i))) =
      algebraMap D (Chart flip) (dq i)
    simp only [chartMap, IsLocalization.Away.lift_eq]
    fin_cases i
    · cases flip <;> simp [toL_dq0, invChart_k, qx]
    · change invChart flip (toL flip (dq 1)) = algebraMap D (Chart flip) (dq 1)
      rw [toL_dq1, map_mul, invChart_k]
      have h : invChart flip (algebraMap U L (uv 0)) = algebraMap D (Chart flip) (dq 1) *
          IsLocalization.Away.invSelf (qx flip) := by simp [invChart, fromU, uv]
      rw [h]
      rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
        IsLocalization.Away.mul_invSelf, mul_one]
    · change invChart flip (toL flip (dq 2)) = algebraMap D (Chart flip) (dq 2)
      rw [toL_dq2, map_mul, invChart_k]
      have h : invChart flip (algebraMap U L (uv 1)) = algebraMap D (Chart flip) (dq 2) *
          IsLocalization.Away.invSelf (qx flip) := by simp [invChart, fromU, uv]
      rw [h]
      rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
        IsLocalization.Away.mul_invSelf, mul_one]

lemma chart_regular (flip : Bool) : IsRegularRing (Chart flip) := by
  letI : IsRegularRing L := regular_away denom
  let e : Chart flip ≃+* L :=
    RingEquiv.ofRingHom (chartMap flip) (invChart flip) (chart_right flip) (chart_left flip)
  exact IsRegularRing.of_ringEquiv e.symm

lemma divisor_regular : IsRegularRing D := by
  refine ⟨?_⟩
  intro p hp
  by_cases hx : dq 0 ∈ p
  · letI := chart_regular true
    apply regularLocal_from_away (qx true) p
    intro h
    change 1 - dq 0 ∈ p at h
    have h1 := p.add_mem h hx
    rw [sub_add_cancel] at h1
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)
  · letI := chart_regular false
    exact regularLocal_from_away (qx false) p hx

abbrev Sphere := {p : ℂ × ℝ // Complex.normSq p.1 + p.2 ^ 2 = 1}

def diskPoint (z : ℂ) : ℂ × ℝ :=
  (2 * z / (1 + Complex.normSq z : ℝ), (1 - Complex.normSq z) / (1 + Complex.normSq z))

lemma diskPoint_norm (z : ℂ) :
    Complex.normSq (diskPoint z).1 + (diskPoint z).2 ^ 2 = 1 := by
  have hn := Complex.normSq_nonneg z
  have h : 1 + Complex.normSq z ≠ 0 := by positivity
  change Complex.normSq (2 * z / ((1 + Complex.normSq z : ℝ) : ℂ)) +
      ((1 - Complex.normSq z) / (1 + Complex.normSq z)) ^ 2 = 1
  rw [map_div₀, map_mul, Complex.normSq_ofReal]
  norm_num [Complex.normSq]
  <;> field_simp
  <;> ring

def chart (neg : Bool) (z : ℂ) : Sphere :=
  ⟨((diskPoint z).1, if neg then -(diskPoint z).2 else (diskPoint z).2), by
    cases neg <;> simpa using diskPoint_norm z⟩

lemma continuous_chart (neg : Bool) : Continuous (chart neg) := by
  have h (z : ℂ) : 0 < 1 + Complex.normSq z := by
    have := Complex.normSq_nonneg z
    positivity
  have h₁ : Continuous (fun z : ℂ => (diskPoint z).1) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro z
    exact Complex.ofReal_ne_zero.mpr (h z).ne'
  have h₂ : Continuous (fun z : ℂ => (diskPoint z).2) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun z => (h z).ne'
  apply Continuous.subtype_mk
  apply h₁.prodMk
  cases neg
  · exact h₂
  · exact h₂.neg

def tangentPair (p v : ℂ × ℝ) : Prop :=
  p.1.re * v.1.re + p.1.im * v.1.im + p.2 * v.2 = 0

def frame (neg : Bool) (v : Sphere → ℂ × ℝ) (z : ℂ) : ℂ :=
  let p := chart neg z
  let c : ℝ := if neg then -(v p).2 else (v p).2
  (v p).1 - ((c / (1 + (diskPoint z).2) : ℝ) : ℂ) * p.val.1

lemma diskPoint_denom (z : ℂ) : 0 < 1 + (diskPoint z).2 := by
  change 0 < 1 + (1 - Complex.normSq z) / (1 + Complex.normSq z)
  have hn := Complex.normSq_nonneg z
  have h : 0 < 1 + Complex.normSq z := by positivity
  have he : 1 + (1 - Complex.normSq z) / (1 + Complex.normSq z) =
      2 / (1 + Complex.normSq z) := by
    field_simp
    ring
  rw [he]
  positivity

lemma continuous_frame (neg : Bool) (v : Sphere → ℂ × ℝ) (hv : Continuous v) :
    Continuous (frame neg v) := by
  have hp := continuous_chart neg
  have h1 : Continuous (fun z => (chart neg z).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp hp)
  have h2 : Continuous (fun z => (diskPoint z).2) := by
    change Continuous (fun z : ℂ => (1 - Complex.normSq z) / (1 + Complex.normSq z))
    exact Continuous.div (by fun_prop) (by fun_prop) (fun z => by have := Complex.normSq_nonneg z; positivity)
  have h3 : Continuous (fun z => (v (chart neg z)).1) := continuous_fst.comp (hv.comp hp)
  have h4 : Continuous (fun z => (v (chart neg z)).2) := continuous_snd.comp (hv.comp hp)
  unfold frame
  apply h3.sub
  refine (Complex.continuous_ofReal.comp (Continuous.div ?_ (continuous_const.add h2)
    (fun z => (diskPoint_denom z).ne'))).mul h1
  cases neg
  · exact h4
  · exact h4.neg

lemma frame_ne_zero (neg : Bool) (v : Sphere → ℂ × ℝ)
    (hv : ∀ p, v p ≠ 0) (ht : ∀ p, tangentPair p.val (v p)) (z : ℂ) :
    frame neg v z ≠ 0 := by
  intro hz
  let p := chart neg z
  let c : ℝ := if neg then -(v p).2 else (v p).2
  let d := (diskPoint z).2
  have hden : 1 + d ≠ 0 := (diskPoint_denom z).ne'
  have he : (v p).1 = ((c / (1 + d) : ℝ) : ℂ) * p.val.1 := sub_eq_zero.mp hz
  have ht' : p.val.1.re * (v p).1.re + p.val.1.im * (v p).1.im + d * c = 0 := by
    have hh := ht p
    cases neg <;> simpa [tangentPair, p, chart, c, d] using hh
  rw [he] at ht'
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, zero_add] at ht'
  have hh : p.val.1.re * p.val.1.re + p.val.1.im * p.val.1.im + d ^ 2 = 1 :=
    diskPoint_norm z
  have hc : c = 0 := by
    field_simp [hden] at ht'
    have heq : p.val.1.re ^ 2 + p.val.1.im ^ 2 + d * (1 + d) = 1 + d := by
      linear_combination hh
    rw [heq, mul_zero] at ht'
    exact (mul_eq_zero.mp ht').resolve_right hden
  have hv2 : (v p).2 = 0 := by
    cases neg <;> simpa [c] using hc
  have hv1 : (v p).1 = 0 := by rw [he, hc]; simp
  exact hv p (Prod.ext hv1 hv2)


lemma diskPoint_equator (z : ℂ) (hz : Complex.normSq z = 1) : diskPoint z = (z, 0) := by
  apply Prod.ext
  · change 2 * z / ((1 + Complex.normSq z : ℝ) : ℂ) = z
    rw [hz]
    norm_num
  · change (1 - Complex.normSq z) / (1 + Complex.normSq z) = 0
    simp [hz]

lemma frame_equator (v : Sphere → ℂ × ℝ) (ht : ∀ p, tangentPair p.val (v p))
    (z : ℂ) (hz : Complex.normSq z = 1) :
    frame false v z = -(z ^ 2) * (starRingEnd ℂ) (frame true v z) := by
  have hchart : chart true z = chart false z := by
    apply Subtype.ext
    simp [chart, diskPoint_equator z hz]
  let w := (v (chart false z)).1
  let c := (v (chart false z)).2
  have hw : z.re * w.re + z.im * w.im = 0 := by
    simpa [tangentPair, chart, w, diskPoint_equator z hz] using ht (chart false z)
  have he : w * (starRingEnd ℂ) z + z * (starRingEnd ℂ) w = 0 := by
    apply Complex.ext
    · simp [Complex.mul_re]
      linarith
    · simp [Complex.mul_im]
      ring
  have hz' : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
  have hw' : w + z ^ 2 * (starRingEnd ℂ) w = 0 := by
    calc
      w + z ^ 2 * (starRingEnd ℂ) w = z * (w * (starRingEnd ℂ) z + z * (starRingEnd ℂ) w) := by
        linear_combination -w * hz'
      _ = 0 := by rw [he, mul_zero]
  have hf : frame false v z = w - (c : ℂ) * z := by
    simp [frame, chart, w, c, diskPoint_equator z hz]
  have hg : frame true v z = w + (c : ℂ) * z := by
    unfold frame
    rw [hchart]
    simp [chart, w, c, diskPoint_equator z hz, sub_eq_add_neg]
  rw [hf, hg, map_add, map_mul, Complex.conj_ofReal]
  linear_combination hw' + c * z * hz'

lemma exists_continuous_log (g : ℂ → ℂ) (hg : Continuous g) (hn : ∀ z, g z ≠ 0) :
    ∃ G : C(ℂ, ℂ), ∀ z, Complex.exp (G z) = g z := by
  let f : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨g z, hn z⟩, hg.subtype_mk _⟩
  have he : (⟨Complex.exp (Complex.log (g 0)), Complex.exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) = f 0 := Subtype.ext (Complex.exp_log (hn 0))
  obtain ⟨G, ⟨_, hG⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 (Complex.log (g 0)) he
  exact ⟨G, fun z => congrArg Subtype.val (congrFun hG z)⟩

lemma no_tangent_field (v : Sphere → ℂ × ℝ) (hc : Continuous v)
    (hn : ∀ p, v p ≠ 0) (ht : ∀ p, tangentPair p.val (v p)) : False := by
  obtain ⟨F, hF⟩ := exists_continuous_log _ (continuous_frame false v hc) (frame_ne_zero false v hn ht)
  obtain ⟨G, hG⟩ := exists_continuous_log _ (continuous_frame true v hc) (frame_ne_zero true v hn ht)
  let q (t : ℝ) : ℂ := Circle.exp t
  have hq : Continuous q := continuous_subtype_val.comp Circle.exp.continuous
  let L (t : ℝ) : ℂ := F (q t) - (starRingEnd ℂ) (G (q t)) - (2 * (t : ℂ)) * Complex.I
  have hL : Continuous L :=
    ((F.continuous.comp hq).sub (Complex.continuous_conj.comp (G.continuous.comp hq))).sub
      (by fun_prop)
  have hqnorm (t : ℝ) : Complex.normSq (q t) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have h := (Circle.exp t).property
    change dist (q t) 0 = 1 at h
    rw [dist_zero_right] at h
    simp [h]
  have hqexp (t : ℝ) : Complex.exp ((2 * (t : ℂ)) * Complex.I) = q t ^ 2 := by
    rw [show (2 * (t : ℂ)) * Complex.I = (t : ℂ) * Complex.I + (t : ℂ) * Complex.I by ring]
    rw [Complex.exp_add, ← Circle.coe_exp, pow_two]
  have hconst (t : ℝ) : Complex.exp (L t) = -1 := by
    simp only [L, Complex.exp_sub, Complex.exp_conj, hF, hG, hqexp]
    rw [frame_equator v ht (q t) (hqnorm t)]
    have hi : (starRingEnd ℂ) (frame true v (q t)) ≠ 0 := by
      exact (map_ne_zero (starRingEnd ℂ)).2 (frame_ne_zero true v hn ht (q t))
    have hj : q t ≠ 0 := by
      intro hh
      simpa [hh] using hqnorm t
    field_simp
  have h := Complex.isCoveringMap_exp.const_of_comp hL
    (fun t s => Subtype.ext ((hconst t).trans (hconst s).symm)) 0 (2 * Real.pi)
  have hqp : q (2 * Real.pi) = q 0 := by
    change (↑(Circle.exp (2 * Real.pi)) : ℂ) = ↑(Circle.exp 0)
    rw [Circle.exp_two_pi, Circle.exp_zero]
  change F (q 0) - _ - _ = F (q (2 * Real.pi)) - _ - _ at h
  rw [hqp] at h
  have hi := congrArg Complex.im h
  simp [Complex.sub_im, Complex.mul_im] at hi
  linarith [Real.pi_pos]

abbrev B := Localization.Away divisor

def row : (Fin 3 → B) →ₗ[B] B :=
  ∑ i : Fin 3, (algebraMap R B (coord i)) • LinearMap.proj i

def coefficients : Fin 3 → B :=
  fun i => algebraMap R B (coord i - if i = 0 then 1 else 0)

lemma row_coefficients : row coefficients = algebraMap R B divisor := by
  simp [row, coefficients, Fin.sum_univ_three, divisor, map_sub, map_pow, Algebra.smul_def]
  ring

def splitVector : Fin 3 → B :=
  IsLocalization.Away.invSelf (S := B) divisor • coefficients

lemma row_splitVector : row splitVector = 1 := by
  rw [splitVector, map_smul, row_coefficients, smul_eq_mul, mul_comm]
  exact IsLocalization.Away.mul_invSelf divisor

def tangent := LinearMap.ker row

def projection : (Fin 3 → B) →ₗ[B] tangent :=
  (LinearMap.id - row.smulRight splitVector).codRestrict tangent (by
    intro w
    change row (w - row w • splitVector) = 0
    simp [row_splitVector])

lemma projection_split : projection ∘ₗ tangent.subtype = LinearMap.id := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  have hw : row w = 0 := w.property
  change (w : Fin 3 → B) - row w • splitVector = w
  simp [hw]

instance : Module.Finite B tangent := Module.Finite.of_surjective projection
  (fun w => ⟨w, LinearMap.congr_fun projection_split w⟩)

instance : Module.Projective B tangent :=
  Module.Projective.of_split tangent.subtype projection projection_split

def projMatrix : Matrix (Fin 3) (Fin 3) B :=
  LinearMap.toMatrix' (tangent.subtype ∘ₗ projection)

lemma projMatrix_entries (i j : Fin 3) :
    projMatrix i j = (Pi.single j (1 : B) : Fin 3 → B) i -
      algebraMap R B (coord j) * splitVector i := by
  rw [projMatrix, LinearMap.toMatrix'_apply]
  change (Pi.single j (1 : B) : Fin 3 → B) i - row (Pi.single j 1) * splitVector i = _
  congr 2
  simp [row, LinearMap.sum_apply, smul_eq_mul, Pi.single_apply, Finset.sum_ite_eq', Algebra.smul_def]

lemma row_projMatrix (j : Fin 3) :
    ∑ i, algebraMap R B (coord i) * projMatrix i j = 0 := by
  change row (projMatrix.col j) = 0
  have h : projMatrix.col j = (tangent.subtype ∘ₗ projection) (Pi.single j 1) := by
    funext i
    change projMatrix i j = (tangent.subtype ∘ₗ projection) (Pi.single j 1) i
    exact LinearMap.toMatrix'_apply (tangent.subtype ∘ₗ projection) i j
  rw [h]
  exact (projection (Pi.single j 1)).property

lemma transport_projection {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
    (E : ℝ × X → Matrix (Fin n) (Fin n) ℝ) (hc : Continuous E)
    (hi : ∀ s, E s * E s = E s)
    (p₀ : X) (hn : E (1, p₀) ≠ 0)
    (he : ∀ p : X, E (0, p) = E (0, p₀)) :
    ∃ v : X → (Fin n → ℝ), Continuous v ∧ (∀ p, v p ≠ 0) ∧
      ∀ p, (E (1, p)).mulVec (v p) = v p := by
  let T (s t : ℝ) (p : X) :=
    E (t, p) * E (s, p) + (1 - E (t, p)) * (1 - E (s, p))
  have hT : Continuous (fun q : ℝ × ℝ × X => T q.1 q.2.1 q.2.2) := by
    have hs : Continuous (fun q : ℝ × ℝ × X => E (q.1, q.2.2)) :=
      hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have ht : Continuous (fun q : ℝ × ℝ × X => E (q.2.1, q.2.2)) := hc.comp continuous_snd
    exact (ht.mul hs).add ((continuous_const.sub ht).mul (continuous_const.sub hs))
  have hTT (s : ℝ) (p : X) : T s s p = 1 := by
    dsimp [T]
    simp only [sub_mul, one_mul, mul_sub, mul_one, hi]
    abel
  have hcomm (s t : ℝ) (p : X) : E (t, p) * T s t p = T s t p * E (s, p) := by
    let F := E (t, p)
    let G := E (s, p)
    have hF : F * F = F := hi _
    have hG : G * G = G := hi _
    have h₁ : F * (1 - F) = 0 := by rw [mul_sub, mul_one, hF, sub_self]
    have h₂ : (1 - G) * G = 0 := by rw [sub_mul, one_mul, hG, sub_self]
    change F * (F * G + (1 - F) * (1 - G)) = (F * G + (1 - F) * (1 - G)) * G
    rw [mul_add, add_mul, ← mul_assoc F F G, hF, ← mul_assoc F (1 - F) (1 - G),
      h₁, zero_mul, add_zero, mul_assoc F G G, hG, mul_assoc (1 - F) (1 - G) G,
      h₂, mul_zero, add_zero]
  let K : Set (ℝ × ℝ × X) := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  have hu := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hT.matrix_det.continuousOn)
  obtain ⟨δ, hδ, hdist⟩ := hu (1 / 2) (by norm_num)
  have hun (s t : ℝ) (p : X) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (ht : t ∈ Set.Icc (0 : ℝ) 1) (hst : |t - s| < δ) : IsUnit (T s t p) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    have h := hdist (s, t, p) ⟨hs, ht, Set.mem_univ _⟩ (s, s, p) ⟨hs, hs, Set.mem_univ _⟩ (by
        simpa [Prod.dist_eq, Real.dist_eq, abs_nonneg] using hst)
    change dist (T s t p).det (T s s p).det < 1 / 2 at h
    rw [hTT, Matrix.det_one] at h
    intro hz
    norm_num [hz, Real.dist_eq] at h
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 : ℝ) (1 / δ))
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) (lt_of_le_of_lt (le_max_left _ _) hm)
  have hmδ : 1 / (m : ℝ) < δ := by
    apply (div_lt_iff₀ hm0).2
    have h := (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_max_right _ _) hm)
    simpa [mul_comm] using h
  let time (k : ℕ) : ℝ := (k : ℝ) / m
  have htime (k : ℕ) (hk : k ≤ m) : time k ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by dsimp [time]; positivity, (div_le_one hm0).2 (by exact_mod_cast hk)⟩
  have ht0 : time 0 = 0 := by simp [time]
  have ht1 : time m = 1 := div_self hm0.ne'
  have htstep (k : ℕ) : |time (k + 1) - time k| < δ := by
    have h : time (k + 1) - time k = 1 / (m : ℝ) := by
      simp only [time, Nat.cast_add, Nat.cast_one, add_div]
      ring
    rw [h, abs_of_nonneg (by positivity)]
    exact hmδ
  let V (p : X) : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    Nat.rec 1 (fun k a => T (time k) (time (k + 1)) p * a)
  have hvC (k : ℕ) : Continuous (fun p => V p k) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      exact (hT.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul ih
  have hvU (p : X) (k : ℕ) (hk : k ≤ m) : IsUnit (V p k) := by
    induction k with
    | zero => exact isUnit_one
    | succ k ih =>
      exact (hun _ _ p (htime k (by omega)) (htime (k + 1) hk) (htstep k)).mul
        (ih (by omega))
  have hvE (p : X) (k : ℕ) : E (time k, p) * V p k = V p k * E (0, p) := by
    induction k with
    | zero => simp [V, ht0]
    | succ k ih =>
      change E (time (k + 1), p) * (T (time k) (time (k + 1)) p * V p k) =
        (T (time k) (time (k + 1)) p * V p k) * E (0, p)
      rw [← mul_assoc, hcomm, mul_assoc, ih, mul_assoc]
  have hvE' (p : X) : E (1, p) * V p m = V p m * E (0, p₀) := by
    simpa [ht1, he p] using hvE p m
  have hz : E (0, p₀) ≠ 0 := by
    intro hz
    have h := hvE' p₀
    rw [hz, mul_zero] at h
    obtain ⟨U, hU⟩ := hvU p₀ m le_rfl
    apply hn
    rw [← hU] at h
    calc
      E (1, p₀) = (E (1, p₀) * (U : Matrix (Fin n) (Fin n) ℝ)) * ↑U⁻¹ := by simp [mul_assoc]
      _ = 0 := by rw [h, zero_mul]
  have hcol : ∃ j : Fin n, (E (0, p₀)).col j ≠ 0 := by
    by_contra! h
    apply hz
    ext i j
    exact congrFun (h j) i
  obtain ⟨j, hj⟩ := hcol
  let w := (E (0, p₀)).mulVec (Pi.single j 1)
  have hw : w ≠ 0 := by simpa [w, Matrix.mulVec_single] using hj
  have hEw : (E (0, p₀)).mulVec w = w := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hi]
  refine ⟨fun p => (V p m).mulVec w, ?_, ?_, ?_⟩
  · exact (hvC m).matrix_mulVec continuous_const
  · intro p h
    apply hw
    exact Matrix.mulVec_injective_of_isUnit (hvU p m le_rfl) (by simpa using h)
  · intro p
    rw [Matrix.mulVec_mulVec, hvE', ← Matrix.mulVec_mulVec, hEw]

def point (t : ℝ) (p : Sphere) : Fin 3 → ℝ :=
  ![2 * t * p.val.1.re, 2 * t * p.val.1.im, 2 * t * p.val.2]

lemma continuous_point : Continuous (fun q : ℝ × Sphere => point q.1 q.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · have h : Continuous (fun q : ℝ × Sphere => q.2.val.1.re) :=
      Complex.continuous_re.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    exact (continuous_const.mul continuous_fst).mul h
  · have h : Continuous (fun q : ℝ × Sphere => q.2.val.1.im) :=
      Complex.continuous_im.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    exact (continuous_const.mul continuous_fst).mul h
  · have h : Continuous (fun q : ℝ × Sphere => q.2.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact (continuous_const.mul continuous_fst).mul h

def evalR (t : ℝ) (p : Sphere) : R →+* ℝ := MvPolynomial.eval (point t p)

lemma evalR_divisor_pos (p : Sphere) : 0 < evalR 1 p divisor := by
  have h : p.val.1.re * p.val.1.re + p.val.1.im * p.val.1.im + p.val.2 ^ 2 = 1 := p.property
  have hle : p.val.1.re ≤ 1 := by nlinarith [sq_nonneg p.val.1.im, sq_nonneg p.val.2]
  simp [evalR, divisor, coord, point]
  nlinarith

lemma continuous_evalR (a : R) : Continuous (fun q : ℝ × Sphere => evalR q.1 q.2 a) :=
  (MvPolynomial.continuous_eval a).comp continuous_point

def evalAt (p : Sphere) : C(Sphere, ℝ) →+* ℝ where
  toFun f := f p
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def evalC : R →+* C(Sphere, ℝ) :=
  MvPolynomial.eval₂Hom (ContinuousMap.C (R := ℝ))
    (fun i => ⟨fun p => point 1 p i, (continuous_pi_iff.mp continuous_point i).comp
      (continuous_const.prodMk continuous_id)⟩)

lemma evalAt_comp (p : Sphere) : (evalAt p).comp evalC = evalR 1 p := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evalAt, evalC, evalR]
  · intro i
    simp [evalAt, evalC, evalR]
    rfl

lemma evalC_unit : IsUnit (evalC divisor) := by
  have h (p : Sphere) : evalC divisor p ≠ 0 := by
    change ((evalAt p).comp evalC) divisor ≠ 0
    rw [evalAt_comp]
    exact (evalR_divisor_pos p).ne'
  let r : C(Sphere, ℝ) := ⟨fun p => (evalC divisor p)⁻¹, (evalC divisor).continuous.inv₀ h⟩
  apply IsUnit.of_mul_eq_one r
  ext p
  exact mul_inv_cancel₀ (h p)

def evalC' : B →+* C(Sphere, ℝ) := IsLocalization.Away.lift divisor evalC_unit
def evalB (p : Sphere) : B →+* ℝ := (evalAt p).comp evalC'

lemma evalB_map (p : Sphere) : (evalB p).comp (algebraMap R B) = evalR 1 p := by
  rw [evalB, RingHom.comp_assoc, evalC', IsLocalization.Away.lift_comp, evalAt_comp]

def north : Sphere := ⟨(1, 0), by simp⟩

lemma north_matrix_ne_zero : projMatrix.map (evalB north) ≠ 0 := by
  intro h
  have he := congrFun (congrFun h 1) 1
  change evalB north (projMatrix 1 1) = 0 at he
  rw [projMatrix_entries, map_sub, map_mul]
    at he
  have hm := RingHom.congr_fun (evalB_map north) (coord 1)
  change evalB north (algebraMap R B (coord 1)) = _ at hm
  rw [hm] at he
  simp [evalR, north, coord, point] at he

lemma sphere_compact : CompactSpace Sphere := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : ℂ × ℝ) 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro p hp
    change Complex.normSq p.1 + p.2 ^ 2 = 1 at hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have h₁ := Complex.normSq_nonneg p.1
    have h₂ : ‖p.1‖ ^ 2 = Complex.normSq p.1 := Complex.sq_norm _
    constructor
    · nlinarith [sq_nonneg p.2, norm_nonneg p.1]
    · rw [Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> nlinarith

lemma no_extension_matrices {n : ℕ} (E : Matrix (Fin n) (Fin n) R)
    (P : Matrix (Fin 3) (Fin n) B) (Q : Matrix (Fin n) (Fin 3) B)
    (hE : E * E = E) (hQP : Q * P = E.map (algebraMap R B))
    (hPQ : P * Q = projMatrix) (hPE : P * E.map (algebraMap R B) = P) : False := by
  letI : CompactSpace Sphere := sphere_compact
  let Er (p : ℝ × Sphere) := E.map (evalR p.1 p.2)
  let Pr (p : Sphere) := P.map (evalB p)
  let Qr (p : Sphere) := Q.map (evalB p)
  have hec : Continuous Er := by
    change Continuous (fun (p : ℝ × Sphere) (i j : Fin n) => evalR p.1 p.2 (E i j))
    exact continuous_pi (fun i => continuous_pi (fun j => continuous_evalR (E i j)))
  have hpc : Continuous Pr := by
    change Continuous (fun (p : Sphere) (i : Fin 3) (j : Fin n) => evalC' (P i j) p)
    exact continuous_pi (fun i => continuous_pi (fun j => (evalC' (P i j)).continuous))
  have hid (p : ℝ × Sphere) : Er p * Er p = Er p := by
    rw [← Matrix.map_mul (f := evalR p.1 p.2), hE]
  have hmap (p : Sphere) : (E.map (algebraMap R B)).map (evalB p) = Er (1, p) := by
    ext i j
    exact RingHom.congr_fun (evalB_map p) (E i j)
  have hqp (p : Sphere) : Qr p * Pr p = Er (1, p) := by
    calc
      _ = (Q * P).map (evalB p) := (Matrix.map_mul (f := evalB p)).symm
      _ = _ := by rw [hQP, hmap]
  have hpq (p : Sphere) : Pr p * Qr p = projMatrix.map (evalB p) := by
    exact (Matrix.map_mul (f := evalB p)).symm.trans (congrArg (Matrix.map · (evalB p)) hPQ)
  have hpe (p : Sphere) : Pr p * Er (1, p) = Pr p := by
    rw [← hmap]
    exact (Matrix.map_mul (f := evalB p)).symm.trans (congrArg (Matrix.map · (evalB p)) hPE)
  have hen : Er (1, north) ≠ 0 := by
    intro h
    have he := hpe north
    rw [h, Matrix.mul_zero] at he
    have hh := hpq north
    rw [← he, Matrix.zero_mul] at hh
    exact north_matrix_ne_zero hh.symm
  have he0 (p : Sphere) : Er (0, p) = Er (0, north) := by
    have hpoint : point 0 p = point 0 north := by
      funext i
      fin_cases i <;> simp [point]
    simp [Er, evalR, hpoint]
  obtain ⟨v, hvc, hvn, hvE⟩ := transport_projection Er hec hid north hen he0
  let w (p : Sphere) := (Pr p).mulVec (v p)
  have hwc : Continuous w := hpc.matrix_mulVec hvc
  have hwn (p : Sphere) : w p ≠ 0 := by
    intro hw
    apply hvn p
    have h := congrArg (Qr p).mulVec hw
    rw [Matrix.mulVec_zero] at h
    simpa [w, Matrix.mulVec_mulVec, hqp, hvE] using h
  have hwK (p : Sphere) : (projMatrix.map (evalB p)).mulVec (w p) = w p := by
    change (projMatrix.map (evalB p)).mulVec ((Pr p).mulVec (v p)) = (Pr p).mulVec (v p)
    rw [← hpq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (v p), hqp, hvE]
  have htan (p : Sphere) : ∑ i, point 1 p i * w p i = 0 := by
    let K : Matrix (Fin 3) (Fin 3) ℝ := projMatrix.map (evalB p)
    have hrow (j : Fin 3) : ∑ i, point 1 p i * K i j = 0 := by
      have hh := congrArg (evalB p) (row_projMatrix j)
      have hcoord (i : Fin 3) : evalB p (algebraMap R B (coord i)) = point 1 p i :=
        (RingHom.congr_fun (evalB_map p) (coord i)).trans (MvPolynomial.eval_X i)
      simpa only [map_sum, map_mul, map_zero, Matrix.map_apply, K, hcoord] using hh
    calc
      ∑ i, point 1 p i * w p i = ∑ i, point 1 p i * (K.mulVec (w p)) i := by
        rw [show K.mulVec (w p) = w p from hwK p]
      _ = ∑ j, (∑ i, point 1 p i * K i j) * w p j := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [hrow]
  let field (p : Sphere) : ℂ × ℝ := (⟨w p 0, w p 1⟩, w p 2)
  apply no_tangent_field field
  · have h (i : Fin 3) : Continuous (fun p => w p i) := continuous_pi_iff.mp hwc i
    have hc₁ : Continuous (fun p => (⟨w p 0, w p 1⟩ : ℂ)) := by
      have he : (fun p => (⟨w p 0, w p 1⟩ : ℂ)) =
          fun p => (w p 0 : ℂ) + (w p 1 : ℂ) * Complex.I := by
        funext p
        apply Complex.ext <;> simp
      rw [he]
      exact (Complex.continuous_ofReal.comp (h 0)).add
        ((Complex.continuous_ofReal.comp (h 1)).mul continuous_const)
    exact hc₁.prodMk (h 2)
  · intro p hp
    apply hwn p
    have h₀ := congrArg (fun z : ℂ × ℝ => z.1.re) hp
    have h₁ := congrArg (fun z : ℂ × ℝ => z.1.im) hp
    have h₂ := congrArg Prod.snd hp
    funext i
    fin_cases i <;> assumption
  · intro p
    have h := htan p
    simp [Fin.sum_univ_three, point] at h
    change p.val.1.re * w p 0 + p.val.1.im * w p 1 + p.val.2 * w p 2 = 0
    linear_combination h / 2

open scoped TensorProduct

lemma matrices_of_extension {A S M N : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M]
    [AddCommGroup N] [Module S N] (i : N →ₗ[S] (Fin 3 → S)) (r : (Fin 3 → S) →ₗ[S] N)
    (hir : r ∘ₗ i = LinearMap.id) (e : S ⊗[A] M ≃ₗ[S] N) :
    ∃ (n : ℕ) (E : Matrix (Fin n) (Fin n) A)
      (P : Matrix (Fin 3) (Fin n) S) (Q : Matrix (Fin n) (Fin 3) S),
      E * E = E ∧ Q * P = E.map (algebraMap A S) ∧
        P * Q = LinearMap.toMatrix' (i ∘ₗ r) ∧ P * E.map (algebraMap A S) = P := by
  classical
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let F := f.baseChange S
  let G := g.baseChange S
  have hFG : F ∘ₗ G = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_id]
  have hgf : (g ∘ₗ f) ∘ₗ (g ∘ₗ f) = g ∘ₗ f := by
    apply LinearMap.ext
    intro x
    change g (f (g (f x))) = g (f x)
    rw [show f (g (f x)) = f x from LinearMap.congr_fun hfg _]
  let p := i ∘ₗ e.toLinearMap ∘ₗ F
  let q := G ∘ₗ e.symm.toLinearMap ∘ₗ r
  let b := Pi.basisFun A (Fin n)
  let c := Algebra.TensorProduct.basis S b
  let d := Pi.basisFun S (Fin 3)
  let E := LinearMap.toMatrix b b (g ∘ₗ f)
  let P := LinearMap.toMatrix c d p
  let Q := LinearMap.toMatrix d c q
  have hE : E.map (algebraMap A S) = LinearMap.toMatrix c c (G ∘ₗ F) := by
    rw [← LinearMap.baseChange_comp]
    exact (LinearMap.toMatrix_baseChange S (g ∘ₗ f) b b).symm
  have hl (x : N) : r (i x) = x := LinearMap.congr_fun hir x
  have hs (x : S ⊗[A] M) : F (G x) = x := LinearMap.congr_fun hFG x
  refine ⟨n, E, P, Q, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp]
    exact congrArg (LinearMap.toMatrix b b) hgf
  · rw [hE, ← LinearMap.toMatrix_comp]
    congr 1
    apply LinearMap.ext
    intro x
    simp [p, q, hl]
  · rw [← LinearMap.toMatrix_comp]
    have h : p ∘ₗ q = i ∘ₗ r := by
      apply LinearMap.ext
      intro x
      simp [p, q, hs]
    rw [h]
    ext a b
    simp [d, LinearMap.toMatrix_apply, LinearMap.toMatrix'_apply, Pi.basisFun_apply]
  · rw [hE, ← LinearMap.toMatrix_comp]
    congr 1
    apply LinearMap.ext
    intro x
    simp [p, hs]

universe u v

abbrev ExtensionOver {A : Type u} [CommRing A] (a : A)
    (N : ModuleCat.{v} (Localization.Away a)) : Prop :=
  ∃ M : ModuleCat.{max u v} A, Module.Finite A M ∧ Module.Projective A M ∧
    Nonempty ((Localization.Away a ⊗[A] M) ≃ₗ[Localization.Away a] N)

lemma map_single {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (j k : Fin 3) : f ((Pi.single j (1 : A) : Fin 3 → A) k) =
      (Pi.single j (1 : B) : Fin 3 → B) k := by
  by_cases h : k = j <;> simp [Pi.single_apply, h]

set_option maxHeartbeats 1000000 in
lemma no_universal_extension
    (extend : ∀ [IsRegularRing (ULift.{u} R)] (a : ULift.{u} R)
      [IsRegularRing (ULift.{u} R ⧸ Ideal.span ({a} : Set (ULift.{u} R)))]
      (N : ModuleCat.{v} (Localization.Away a))
      [Module.Finite (Localization.Away a) N] [Module.Projective (Localization.Away a) N],
      ExtensionOver a N) : False := by
  let A := ULift.{u} R
  let a : A := ULift.up divisor
  let S := Localization.Away a
  let eA : A ≃+* R := ULift.ringEquiv
  have hpow : Submonoid.map eA.toMonoidHom (Submonoid.powers a) =
      Submonoid.powers divisor := Submonoid.map_powers eA.toMonoidHom a
  let eS : S ≃+* B := IsLocalization.ringEquivOfRingEquiv S B eA hpow
  have he (x : A) : eS (algebraMap A S x) = algebraMap R B (eA x) :=
    IsLocalization.ringEquivOfRingEquiv_eq hpow x
  letI : IsRegularRing A := IsRegularRing.of_ringEquiv eA.symm
  let eD : (A ⧸ Ideal.span ({a} : Set A)) ≃+* D :=
    Ideal.quotientEquiv _ _ eA (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  letI : IsRegularRing D := divisor_regular
  letI : IsRegularRing (A ⧸ Ideal.span ({a} : Set A)) := IsRegularRing.of_ringEquiv eD.symm
  let N := ULift.{v} tangent
  letI : Module S N := Module.compHom N eS.toRingHom
  let j : (Fin 3 → S) →ₛₗ[eS.toRingHom] (Fin 3 → B) :=
    { toFun := fun x k => eS (x k)
      map_add' := by intro x y; funext k; exact map_add eS _ _
      map_smul' := by intro c x; funext k; exact map_mul eS _ _ }
  let i : N →ₗ[S] (Fin 3 → S) :=
    { toFun := fun x k => eS.symm (x.down.val k)
      map_add' := by intro x y; funext k; exact map_add eS.symm _ _
      map_smul' := by
        intro c x
        funext k
        change eS.symm (eS c * x.down.val k) = c * eS.symm (x.down.val k)
        simp }
  let r : (Fin 3 → S) →ₗ[S] N :=
    { toFun := fun x => ULift.up (projection (j x))
      map_add' := by
        intro x y
        apply ULift.down_injective
        change projection (j (x + y)) = projection (j x) + projection (j y)
        rw [j.map_add, projection.map_add]
      map_smul' := by
        intro c x
        change ULift.up (projection (j (c • x))) = ULift.up (eS c • projection (j x))
        rw [j.map_smulₛₗ, map_smul]
        rfl }
  have hir : r ∘ₗ i = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have h : j (i x) = x.down.val := by
      funext k
      exact eS.apply_symm_apply _
    change ULift.up (projection (j (i x))) = x
    rw [h]
    exact congrArg ULift.up (LinearMap.congr_fun projection_split x.down)
  letI : Module.Finite S N := Module.Finite.of_surjective r
    (fun x => ⟨i x, LinearMap.congr_fun hir x⟩)
  letI : Module.Projective S N := Module.Projective.of_split i r hir
  obtain ⟨M, hM, hp, ⟨e⟩⟩ := extend a (ModuleCat.of S N)
  letI := hM
  letI := hp
  obtain ⟨n, E, P, Q, hid, hqp, hpq, hpe⟩ :=
    matrices_of_extension (A := A) (S := S) (M := M) i r hir e
  have hmap : (E.map (algebraMap A S)).map eS = (E.map eA).map (algebraMap R B) := by
    ext k l
    exact he _
  have hk : (LinearMap.toMatrix' (i ∘ₗ r)).map eS = projMatrix := by
    ext k l
    simp only [Matrix.map_apply, projMatrix, LinearMap.toMatrix'_apply]
    change eS (eS.symm ((projection (j (Pi.single l 1))).val k)) =
      (projection (Pi.single l 1)).val k
    rw [eS.apply_symm_apply]
    have hj : j (Pi.single l 1) = Pi.single l 1 := by
      funext t
      exact map_single eS.toRingHom l t
    rw [hj]
  refine no_extension_matrices (E.map eA) (P.map eS) (Q.map eS) ?_ ?_ ?_ ?_
  · rw [← Matrix.map_mul (f := eA), hid]
  · rw [← Matrix.map_mul (f := eS), hqp, hmap]
  · rw [← Matrix.map_mul (f := eS), hpq, hk]
  · rw [← hmap, ← Matrix.map_mul (f := eS), hpe]

end
end OMA.Mo300755

theorem OMA.disproof : ¬ (@OMA.S_mo_300755.claim) := by
  intro extend
  refine OMA.Mo300755.no_universal_extension ?_
  intro hA a hD N hN hP
  exact extend _ a N
